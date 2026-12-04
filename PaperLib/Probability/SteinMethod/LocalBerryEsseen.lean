module

public import PaperLib.Probability.Concentration.MDependent
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.SteinMethod.NormalEquation.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Variance

/-!
# Stein's Method: Berry–Esseen Bounds for `m`-Dependent Sums

This module develops Stein's method of normal approximation for finite sums of `m`-dependent
bounded real random variables on a probability space `(Ω, P)`:

1. **Variance upper bound for `m`-dependent bounded sums**:
   `ProbabilityTheory.IsMDependent.variance_sum_le` and
   `ProbabilityTheory.IsMDependent.variance_sum_le_half` prove that if `X : Fin n → Ω → ℝ` is
   `m`-dependent and a.e. valued in `[a i, a i + B]` (`0 ≤ B`), then
   `Var[∑ i, X i; P] ≤ n * (2 * m + 1) * B ^ 2 / 4 ≤ n * (m + 1) * B ^ 2 / 2`.
2. **Quantitative Stein Berry–Esseen theorem for `m`-dependent bounded sums**:
   `ProbabilityTheory.IsMDependent.sSup_abs_measureReal_sum_sub_div_le_cdf_gaussianReal` and its
   pointwise form `ProbabilityTheory.IsMDependent.abs_measureReal_sum_sub_div_le_cdf_gaussianReal`
   establish `sup_w |P((∑ i (X i - E[X i])) / σ ≤ w) - Φ(w)|` is at most
   `45 * n * (m + 1) ^ 2 * B ^ 3 / σ ^ 3`.
3. **Nontrivial positive witnesses and sharpness counterexamples**:
   `ProbabilityTheory.exists_stein_mDependent_zero_bernoulli_witness`,
   `ProbabilityTheory.exists_stein_mDependent_one_movingSum_witness`,
   `ProbabilityTheory.exists_stein_mDependent_zero_variance_counterexample`, and
   `ProbabilityTheory.exists_stein_mDependent_identical_counterexample`.

## Main declarations

* `ProbabilityTheory.IsMDependent.variance_sum_le`,
  `ProbabilityTheory.IsMDependent.variance_sum_le_half`
* `ProbabilityTheory.IsMDependent.abs_measureReal_sum_sub_div_le_cdf_gaussianReal`,
  `ProbabilityTheory.IsMDependent.sSup_abs_measureReal_sum_sub_div_le_cdf_gaussianReal`
* `ProbabilityTheory.exists_stein_mDependent_zero_bernoulli_witness`,
  `ProbabilityTheory.exists_stein_mDependent_one_movingSum_witness`,
  `ProbabilityTheory.exists_stein_mDependent_zero_variance_counterexample`,
  `ProbabilityTheory.exists_stein_mDependent_identical_counterexample`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Variance Upper Bound for `m`-Dependent Bounded Random Variables -/

section VarianceBound

private lemma card_filter_natAbs_sub_le (n k : ℕ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ ((i : ℤ) - (j : ℤ)).natAbs ≤ k).card ≤ 2 * k + 1 := by
  have hcard : (Finset.univ.filter fun j : Fin n ↦ ((i : ℤ) - (j : ℤ)).natAbs ≤ k).card ≤
      (Finset.Icc ((i : ℤ) - k) ((i : ℤ) + k)).card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin n ↦ (j : ℤ)) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (Int.ofNat.inj h))
    have hnat : (((i : ℤ) - (j : ℤ)).natAbs : ℤ) ≤ (k : ℤ) :=
      Int.ofNat_le.mpr (Finset.mem_filter.mp hj).2
    have h1 : (i : ℤ) - (j : ℤ) ≤ (((i : ℤ) - (j : ℤ)).natAbs : ℤ) := Int.le_natAbs
    have h2 : -((i : ℤ) - (j : ℤ)) ≤ (((i : ℤ) - (j : ℤ)).natAbs : ℤ) := by
      rw [← Int.natAbs_neg]; exact Int.le_natAbs
    rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨by linarith, by linarith⟩
  exact hcard.trans_eq (by rw [Int.card_Icc]; omega)

private lemma memLp_two_of_ae_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {a B : ℝ}
    (hbnd : ∀ᵐ ω ∂P, a ≤ X ω ∧ X ω ≤ a + B) : MemLp X 2 P :=
  memLp_of_bounded hbnd hX.aestronglyMeasurable 2

private lemma abs_covariance_le_sq_div_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {a b B : ℝ} (hXa : ∀ᵐ ω ∂P, a ≤ X ω ∧ X ω ≤ a + B)
    (hYb : ∀ᵐ ω ∂P, b ≤ Y ω ∧ Y ω ≤ b + B) : |cov[X, Y; P]| ≤ B ^ 2 / 4 := by
  have hXc : MemLp (fun ω ↦ X ω - P[X]) 2 P := (memLp_two_of_ae_Icc hX hXa).sub (memLp_const _)
  have hYc : MemLp (fun ω ↦ Y ω - P[Y]) 2 P := (memLp_two_of_ae_Icc hY hYb).sub (memLp_const _)
  have hvarX : Var[X; P] ≤ B ^ 2 / 4 := (variance_le_sq_of_bounded hXa hX).trans_eq (by ring)
  have hvarY : Var[Y; P] ≤ B ^ 2 / 4 := (variance_le_sq_of_bounded hYb hY).trans_eq (by ring)
  have hpt (ω : Ω) : |(X ω - P[X]) * (Y ω - P[Y])| ≤
      ((X ω - P[X]) ^ 2 + (Y ω - P[Y]) ^ 2) / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|X ω - P[X]| - |Y ω - P[Y]|),
      sq_abs (X ω - P[X]), sq_abs (Y ω - P[Y])]
  calc |cov[X, Y; P]|
      ≤ ∫ ω, |(X ω - P[X]) * (Y ω - P[Y])| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((X ω - P[X]) ^ 2 + (Y ω - P[Y]) ^ 2) / 2 ∂P := integral_mono
        (hXc.integrable_mul hYc).abs ((hXc.integrable_sq.add hYc.integrable_sq).div_const 2) hpt
    _ = (Var[X; P] + Var[Y; P]) / 2 := by
        rw [integral_div, integral_add hXc.integrable_sq hYc.integrable_sq,
          variance_eq_integral hX, variance_eq_integral hY]
    _ ≤ B ^ 2 / 4 := by linarith

/-- **Variance upper bound for `m`-dependent bounded sums**: if `X : Fin n → Ω → ℝ` is
`m`-dependent under a probability measure `P`, a.e. measurable, and each `X i` takes values a.e.
in `[a i, a i + B]` (`0 ≤ B`), then
`Var[fun ω ↦ ∑ i : Fin n, X i ω; P] ≤ (n : ℝ) * (2 * (m : ℝ) + 1) * B ^ 2 / 4`. -/
theorem IsMDependent.variance_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hdep : IsMDependent P m X)
    (a : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbnd : ∀ i, ∀ᵐ ω ∂P, a i ≤ X i ω ∧ X i ω ≤ a i + B) :
    Var[fun ω ↦ ∑ i : Fin n, X i ω; P] ≤ (n : ℝ) * (2 * (m : ℝ) + 1) * B ^ 2 / 4 := by
  have hmem : ∀ i, MemLp (X i) 2 P := fun i ↦ memLp_two_of_ae_Icc (hX_meas i) (hbnd i)
  have hB2 : 0 ≤ B * B := mul_nonneg hB hB
  rw [variance_fun_sum hmem]
  have hrow (i : Fin n) : ∑ j : Fin n, cov[X i, X j; P] ≤ (2 * (m : ℝ) + 1) * (B ^ 2 / 4) := by
    let N : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ((i : ℤ) - (j : ℤ)).natAbs ≤ m
    rw [← Finset.sum_add_sum_compl N fun j ↦ cov[X i, X j; P]]
    have hcompl : ∑ j ∈ Nᶜ, cov[X i, X j; P] = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hgt : m < ((i : ℤ) - (j : ℤ)).natAbs := by
        have hnot : ¬ ((i : ℤ) - (j : ℤ)).natAbs ≤ m := fun hle ↦
          (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
        omega
      exact (hdep.indepFun hgt).covariance_eq_zero (hmem i) (hmem j)
    have hnear : ∑ j ∈ N, cov[X i, X j; P] ≤ (N.card : ℝ) * (B ^ 2 / 4) :=
      (Finset.sum_le_sum (s := N) fun j _ ↦ (le_abs_self _).trans
        (abs_covariance_le_sq_div_four (hX_meas i) (hX_meas j) (hbnd i) (hbnd j))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard : (N.card : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      dsimp only [N]; exact_mod_cast card_filter_natAbs_sub_le n m i
    rw [hcompl, add_zero]
    exact hnear.trans (mul_le_mul_of_nonneg_right hcard (div_nonneg (by rw [sq]; exact hB2)
      (by norm_num)))
  refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Simplified variance upper bound for `m`-dependent bounded sums**: under the hypotheses of
`ProbabilityTheory.IsMDependent.variance_sum_le`,
`Var[fun ω ↦ ∑ i : Fin n, X i ω; P] ≤ (n : ℝ) * ((m : ℝ) + 1) * B ^ 2 / 2`. -/
theorem IsMDependent.variance_sum_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hdep : IsMDependent P m X)
    (a : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbnd : ∀ i, ∀ᵐ ω ∂P, a i ≤ X i ω ∧ X i ω ≤ a i + B) :
    Var[fun ω ↦ ∑ i : Fin n, X i ω; P] ≤ (n : ℝ) * ((m : ℝ) + 1) * B ^ 2 / 2 := by
  refine (hdep.variance_sum_le hX_meas a hB hbnd).trans ?_
  have hnn : 0 ≤ (n : ℝ) * B ^ 2 := by positivity
  nlinarith [mul_nonneg hnn (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end VarianceBound

/-! ### 2. Smoothed Indicators, Stein Decomposition, and Berry–Esseen Theorem -/

section SteinBerryEsseen

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)

private lemma abs_measureReal_sub_cdf_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) (w : ℝ) :
    |P.real s - cdf (gaussianReal 0 1) w| ≤ 1 := by
  have hP1 : P.real s ≤ 1 := (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  exact abs_le.mpr ⟨by linarith [hP1, cdf_nonneg (gaussianReal 0 1) w,
      measureReal_nonneg (μ := P) (s := s), cdf_le_one (gaussianReal 0 1) w],
    by linarith [hP1, cdf_nonneg (gaussianReal 0 1) w,
      measureReal_nonneg (μ := P) (s := s), cdf_le_one (gaussianReal 0 1) w]⟩

private lemma bddAbove_abs_measureReal_sub_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ) :
    BddAbove (Set.range fun w : ℝ ↦ |P.real {ω | W ω ≤ w} - cdf (gaussianReal 0 1) w|) :=
  ⟨1, by rintro _ ⟨w, rfl⟩; exact abs_measureReal_sub_cdf_le_one P _ w⟩

private lemma cdf_gaussianReal_sub_le {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤ (b - a) / √(2 * π) := by
  have hdiff : Differentiable ℝ (cdf (gaussianReal 0 1)) := fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt
  have hderiv_le (x : ℝ) : deriv (cdf (gaussianReal 0 1)) x ≤ (√(2 * π))⁻¹ := by
    rw [(TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  simpa [div_eq_mul_inv, mul_comm] using Convex.image_sub_le_mul_sub_of_deriv_le convex_univ
    hdiff.continuous.continuousOn hdiff.differentiableOn (fun x _ ↦ hderiv_le x)
    a (Set.mem_univ a) b (Set.mem_univ b) hab

private def smoothInd (w lam x : ℝ) : ℝ := max 0 (min 1 (1 - (x - w) / lam))

private lemma smoothInd_continuous (w lam : ℝ) : Continuous (smoothInd w lam) := by
  rw [show smoothInd w lam = fun x ↦ max 0 (min 1 (1 - (x - w) / lam)) from rfl]; fun_prop

private lemma smoothInd_mem_Icc (w lam x : ℝ) : 0 ≤ smoothInd w lam x ∧ smoothInd w lam x ≤ 1 := by
  rw [smoothInd]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma smoothInd_eq_one_of_le {w lam x : ℝ} (hlam : 0 < lam) (hx : x ≤ w) :
    smoothInd w lam x = 1 := by
  have h1 : 1 ≤ 1 - (x - w) / lam := by
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hlam.le]
  rw [smoothInd, min_eq_left h1, max_eq_right zero_le_one]

private lemma smoothInd_eq_zero_of_le {w lam x : ℝ} (hlam : 0 < lam) (hx : w + lam ≤ x) :
    smoothInd w lam x = 0 := by
  have h0 : 1 - (x - w) / lam ≤ 0 := by
    linarith [(one_le_div hlam).mpr (by linarith : lam ≤ x - w)]
  rw [smoothInd, min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma abs_smoothInd_sub_le {w lam : ℝ} (hlam : 0 < lam) (u v : ℝ) :
    |smoothInd w lam u - smoothInd w lam v| ≤ |u - v| / lam := by
  have hclamp (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
    have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
      rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
        simp only [min_eq_right, min_eq_left, ha, hb] <;>
        rw [abs_le] <;> constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb]
    · exact hmin
    · rw [sub_zero, abs_of_nonneg ha]
      exact (by linarith : min 1 a ≤ min 1 a - min 1 b).trans ((le_abs_self _).trans hmin)
    · rw [zero_sub, abs_neg, abs_of_nonneg hb]
      have hsub : min 1 b - min 1 a ≤ |min 1 a - min 1 b| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact (by linarith : min 1 b ≤ min 1 b - min 1 a).trans (hsub.trans hmin)
    · simp [abs_nonneg]
  refine (hclamp _ _).trans_eq ?_
  rw [show (1 - (u - w) / lam) - (1 - (v - w) / lam) = -(u - v) / lam by ring, abs_div, abs_neg,
    abs_of_pos hlam]

private lemma integrable_smoothInd_gaussianReal (w lam : ℝ) :
    Integrable (smoothInd w lam) (gaussianReal 0 1) :=
  integrable_of_abs_le (gaussianReal 0 1) (smoothInd_continuous w lam).measurable fun x ↦ by
    rw [abs_of_nonneg (smoothInd_mem_Icc w lam x).1]; exact (smoothInd_mem_Icc w lam x).2

private lemma cdf_le_integral_smoothInd_gaussianReal (w : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    cdf (gaussianReal 0 1) w ≤ ∫ z, smoothInd w lam z ∂gaussianReal 0 1 := by
  calc cdf (gaussianReal 0 1) w = (gaussianReal 0 1).real (Set.Iic w) := cdf_eq_real _ _
    _ = ∫ z, (Set.Iic w).indicator (fun _ ↦ (1 : ℝ)) z ∂gaussianReal 0 1 := by
        rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
    _ ≤ ∫ z, smoothInd w lam z ∂gaussianReal 0 1 := integral_mono
        ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        (integrable_smoothInd_gaussianReal w lam) fun z ↦ by
          by_cases hz : z ≤ w
          · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hz), smoothInd_eq_one_of_le hlam hz]
          · rw [Set.indicator_of_notMem (by simpa using hz)]; exact (smoothInd_mem_Icc w lam z).1

private lemma integral_smoothInd_gaussianReal_le_cdf (w : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ z, smoothInd w lam z ∂gaussianReal 0 1 ≤ cdf (gaussianReal 0 1) (w + lam) := by
  calc ∫ z, smoothInd w lam z ∂gaussianReal 0 1
      ≤ ∫ z, (Set.Iic (w + lam)).indicator (fun _ ↦ (1 : ℝ)) z ∂gaussianReal 0 1 := integral_mono
        (integrable_smoothInd_gaussianReal w lam)
        ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) fun z ↦ by
          by_cases hz : z ≤ w + lam
          · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hz)]; exact (smoothInd_mem_Icc w lam z).2
          · push Not at hz; rw [Set.indicator_of_notMem (by simpa using hz.not_ge),
              smoothInd_eq_zero_of_le hlam hz.le]
    _ = (gaussianReal 0 1).real (Set.Iic (w + lam)) := by
        rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
    _ = cdf (gaussianReal 0 1) (w + lam) := (cdf_eq_real _ _).symm

private lemma abs_deriv_normalSteinSol_smoothInd_sub_le {w lam δ u v : ℝ} (hlam : 0 < lam)
    (hδ : 0 ≤ δ) (huv : |u - v| ≤ 4 * δ) :
    |deriv (normalSteinSol (smoothInd w lam)) u - deriv (normalSteinSol (smoothInd w lam)) v| ≤
      (√(π / 2) + 2 * |v| + 8 * δ) * (4 * δ) +
        (4 * δ / lam) *
          (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator (fun _ ↦ (1 : ℝ)) v := by
  let h := smoothInd w lam; let f := normalSteinSol h
  have hcont : Continuous h := smoothInd_continuous w lam
  have hint : Integrable h (gaussianReal 0 1) := integrable_smoothInd_gaussianReal w lam
  have hIcc : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := smoothInd_mem_Icc w lam
  have hf_bdd : ∀ x, |f x| ≤ √(π / 2) := fun x ↦ by
    simpa only [sub_zero, mul_one] using abs_normalSteinSol_le_of_mem_Icc hcont hIcc x
  have hdf_bdd : ∀ x, |deriv f x| ≤ 2 := fun x ↦ by
    simpa only [sub_zero, mul_one] using abs_deriv_normalSteinSol_le_of_mem_Icc hcont hIcc x
  have hode (x : ℝ) : deriv f x = x * f x + (h x - ∫ z, h z ∂gaussianReal 0 1) :=
    deriv_normalSteinSol hcont hint x
  let g : ℝ → ℝ := fun x ↦ x * f x
  have hg_deriv_bnd : ∀ x ∈ Set.Icc (v - 4 * δ) (v + 4 * δ),
      ‖deriv g x‖ ≤ √(π / 2) + 2 * |v| + 8 * δ := fun x hx ↦ by
    have hdx : HasDerivAt g (1 * f x + x * deriv f x) x :=
      (hasDerivAt_id' x).mul (differentiable_normalSteinSol hcont hint x).hasDerivAt
    rw [Real.norm_eq_abs, hdx.deriv, one_mul]
    have hx_abs : |x| ≤ |v| + 4 * δ := by
      have hxv : |x - v| ≤ 4 * δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      linarith [abs_sub_abs_le_abs_sub x v]
    have hmul : |x| * |deriv f x| ≤ (|v| + 4 * δ) * 2 :=
      mul_le_mul hx_abs (hdf_bdd x) (abs_nonneg _) (by positivity)
    linarith [abs_add_le (f x) (x * deriv f x), abs_mul x (deriv f x), hf_bdd x]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (x := v) (y := u)
    (fun x _ ↦ differentiableAt_id.mul (differentiable_normalSteinSol hcont hint x))
    hg_deriv_bnd (convex_Icc (v - 4 * δ) (v + 4 * δ))
    ⟨by linarith, by linarith⟩ ⟨by linarith [(abs_le.mp huv).1], by linarith [(abs_le.mp huv).2]⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hsmooth_bnd : |u * f u - v * f v| ≤ (√(π / 2) + 2 * |v| + 8 * δ) * (4 * δ) :=
    hmv.trans (mul_le_mul_of_nonneg_left huv (by positivity))
  have hns_bnd : |h u - h v| ≤
      (4 * δ / lam) * (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator (fun _ ↦ (1 : ℝ)) v := by
    by_cases hv_mem : v ∈ Set.Icc (w - 4 * δ) (w + lam + 4 * δ)
    · rw [Set.indicator_of_mem hv_mem, mul_one]
      exact (abs_smoothInd_sub_le hlam u v).trans (div_le_div_of_nonneg_right huv hlam.le)
    · rw [Set.indicator_of_notMem hv_mem, mul_zero]; rw [Set.mem_Icc, not_and_or, not_le, not_le]
        at hv_mem
      have hzero : h u = h v := by
        dsimp only [h]; rcases hv_mem with hv_lo | hv_hi
        · rw [smoothInd_eq_one_of_le (w := w) hlam (by linarith [(abs_le.mp huv).2]),
            smoothInd_eq_one_of_le (w := w) hlam (by linarith)]
        · rw [smoothInd_eq_zero_of_le (w := w) hlam (by linarith [(abs_le.mp huv).1]),
            smoothInd_eq_zero_of_le (w := w) hlam (by linarith)]
      rw [hzero, sub_self, abs_zero]
  rw [show deriv f u - deriv f v = (u * f u - v * f v) + (h u - h v) by rw [hode u, hode v]; ring]
  exact (abs_add_le _ _).trans (add_le_add hsmooth_bnd hns_bnd)

private lemma intervalIntegral_deriv_comp_add_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    f (a + b) - f a = b * ∫ t in (0 : ℝ)..1, deriv f (a + t * b) := by
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ f (a + s * b)) (b * deriv f (a + t * b)) t :=
    ((hf.differentiable_one (a + t * b)).hasDerivAt.comp t
      (by simpa using ((hasDerivAt_id' t).mul_const b).const_add a)).congr_deriv (by ring)
  have hc : Continuous (fun t : ℝ ↦ b * deriv f (a + t * b)) :=
    continuous_const.mul ((hf.continuous_deriv le_rfl).comp (by fun_prop))
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable 0 1)]; simp

private lemma indepFun_local_neighborhoods {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {X : Fin n → Ω → ℝ} (hdep : IsMDependent P m X)
    (Y : Fin n → Ω → ℝ) (hY : ∃ (φ : Fin n → ℝ → ℝ), (∀ i, Measurable (φ i)) ∧
      ∀ i ω, Y i ω = φ i (X i ω)) (i : Fin n) :
    let N : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ((i : ℤ) - (j : ℤ)).natAbs ≤ m
    let M : Finset (Fin n) :=
      Finset.univ.filter fun r : Fin n ↦ ((i : ℤ) - (r : ℤ)).natAbs ≤ 2 * m
    IndepFun (Y i) (fun ω ↦ ∑ j ∈ Nᶜ, Y j ω) P ∧
      IndepFun (fun ω ↦ (Y i ω, ∑ j ∈ N, Y j ω)) (fun ω ↦ ∑ r ∈ Mᶜ, Y r ω) P ∧
      ∀ j, j ∉ N → IndepFun (Y i) (Y j) P := by
  classical
  rcases hY with ⟨φ, hφ, hYeq⟩
  have hYdep : IsMDependent P m Y := by
    simpa only [show (fun i ω ↦ φ i (X i ω)) = Y from funext₂ fun i ω ↦ (hYeq i ω).symm]
      using hdep.comp hφ
  intro N M
  have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp⟩
  have hind1 : IndepFun (Y i) (fun ω ↦ ∑ j ∈ Nᶜ, Y j ω) P := by
    have hsep : ∀ a ∈ ({i} : Finset (Fin n)), ∀ b ∈ Nᶜ, m < ((a : ℤ) - (b : ℤ)).natAbs := by
      intro a ha b hb; rw [Finset.mem_singleton.mp ha]
      have hnot : ¬ ((i : ℤ) - (b : ℤ)).natAbs ≤ m := fun hle ↦
        (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hle⟩)
      omega
    exact ((hYdep.indepFun_finset hsep).comp
      (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset (Fin n))))
      (Finset.measurable_sum Finset.univ fun b _ ↦ measurable_pi_apply b)).congr
      .rfl (.of_forall fun ω ↦ Finset.sum_coe_sort Nᶜ (fun j ↦ Y j ω))
  have hind2 : IndepFun (fun ω ↦ (Y i ω, ∑ j ∈ N, Y j ω)) (fun ω ↦ ∑ r ∈ Mᶜ, Y r ω) P := by
    have hsep : ∀ a ∈ N, ∀ b ∈ Mᶜ, m < ((a : ℤ) - (b : ℤ)).natAbs := by
      intro a ha b hb; have ha_le : ((i : ℤ) - (a : ℤ)).natAbs ≤ m := (Finset.mem_filter.mp ha).2
      have hb_gt : 2 * m < ((i : ℤ) - (b : ℤ)).natAbs := by
        have hnot : ¬ ((i : ℤ) - (b : ℤ)).natAbs ≤ 2 * m := fun hle ↦
          (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hle⟩)
        omega
      omega
    have hm1 : Measurable (fun g : ↥N → ℝ ↦ (g ⟨i, hiN⟩, ∑ j : ↥N, g j)) :=
      (measurable_pi_apply (⟨i, hiN⟩ : ↥N)).prodMk
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    refine ((hYdep.indepFun_finset hsep).comp hm1
      (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r)).congr
      (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ Finset.sum_coe_sort Mᶜ (fun r ↦ Y r ω))
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    exact Finset.sum_coe_sort N (fun j ↦ Y j ω)
  refine ⟨hind1, hind2, fun j hj ↦ hYdep.indepFun ?_⟩
  have hnot : ¬ ((i : ℤ) - (j : ℤ)).natAbs ≤ m := fun hle ↦
    hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
  omega

private lemma sum_integral_Y_mul_Z_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ} {N : Fin n → Finset (Fin n)}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_bnd : ∀ i, ∃ C, ∀ ω, |Y i ω| ≤ C)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0) (hind_pair : ∀ i j, j ∉ N i → IndepFun (Y i) (Y j) P)
    (hW_sq : ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P = 1) :
    ∑ i : Fin n, ∫ ω, Y i ω * (∑ j ∈ N i, Y j ω) ∂P = 1 := by
  have hint_prod (i j : Fin n) : Integrable (fun ω ↦ Y i ω * Y j ω) P := by
    obtain ⟨Ci, hCi⟩ := hY_bnd i; obtain ⟨Cj, hCj⟩ := hY_bnd j
    exact integrable_of_abs_le P ((hY_meas i).mul (hY_meas j) :
        Measurable fun ω ↦ Y i ω * Y j ω) (C := max Ci 0 * max Cj 0) fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul ((hCi ω).trans (le_max_left Ci 0))
        ((hCj ω).trans (le_max_left Cj 0)) (abs_nonneg _) (le_max_right Ci 0)
  have hterm (i : Fin n) :
      ∫ ω, Y i ω * (∑ j ∈ N i, Y j ω) ∂P = ∑ j : Fin n, ∫ ω, Y i ω * Y j ω ∂P := by
    simp_rw [Finset.mul_sum]; rw [integral_finsetSum (N i) fun j _ ↦ hint_prod i j,
      ← Finset.sum_add_sum_compl (N i) fun j ↦ ∫ ω, Y i ω * Y j ω ∂P]
    have hcompl : ∑ j ∈ (N i)ᶜ, ∫ ω, Y i ω * Y j ω ∂P = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [(hind_pair i j (Finset.mem_compl.mp hj)).integral_fun_mul_eq_mul_integral
        (hY_meas i).aestronglyMeasurable (hY_meas j).aestronglyMeasurable, hY_mean i, zero_mul]
    rw [hcompl, add_zero]
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hint_prod _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
  calc ∫ ω, ∑ i : Fin n, ∑ j : Fin n, Y i ω * Y j ω ∂P
      = ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P := integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum])
    _ = 1 := hW_sq

private lemma sum_integral_abs_Y_mul_Z_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {Y : Fin n → Ω → ℝ} {N : Fin n → Finset (Fin n)}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_bnd : ∀ i, ∃ C, ∀ ω, |Y i ω| ≤ C)
    (hN_card : ∀ i, (N i).card ≤ 2 * (m + 1)) {σ : ℝ}
    (hY_sq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P ≤ 1 / (4 * σ ^ 2)) :
    ∑ i : Fin n, ∫ ω, |Y i ω * (∑ j ∈ N i, Y j ω)| ∂P ≤
      (n : ℝ) * ((m : ℝ) + 1) / (2 * σ ^ 2) := by
  have hint_sq (k : Fin n) : Integrable (fun ω ↦ Y k ω ^ 2) P := by
    obtain ⟨C, hC⟩ := hY_bnd k
    exact integrable_of_abs_le P ((hY_meas k).pow_const 2) (C := C ^ 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2
  have hpt_YZ (i : Fin n) (ω : Ω) :
      |Y i ω * (∑ j ∈ N i, Y j ω)| ≤ ∑ j ∈ N i, ((Y i ω ^ 2 + Y j ω ^ 2) / 2) := by
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (abs_nonneg _)).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (|Y i ω| - |Y j ω|), sq_abs (Y i ω), sq_abs (Y j ω)]
  have hterm (i : Fin n) :
      ∫ ω, |Y i ω * (∑ j ∈ N i, Y j ω)| ∂P ≤ ((m : ℝ) + 1) / (2 * σ ^ 2) := by
    have hZ : Measurable (fun ω ↦ ∑ j ∈ N i, Y j ω) :=
      Finset.measurable_sum (N i) fun j _ ↦ hY_meas j
    have h_ij (j : Fin n) : Integrable (fun ω ↦ (Y i ω ^ 2 + Y j ω ^ 2) / 2) P :=
      ((hint_sq i).add (hint_sq j)).div_const 2
    have hint_sum : Integrable (fun ω ↦ ∑ j ∈ N i, ((Y i ω ^ 2 + Y j ω ^ 2) / 2)) P :=
      integrable_finsetSum (N i) fun j _ ↦ h_ij j
    have hint_abs : Integrable (fun ω ↦ |Y i ω * (∑ j ∈ N i, Y j ω)|) P :=
      hint_sum.mono' (continuous_abs.measurable.comp ((hY_meas i).mul hZ)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt_YZ i ω)
    refine (integral_mono hint_abs hint_sum (hpt_YZ i)).trans ?_
    rw [integral_finsetSum (N i) fun j _ ↦ h_ij j]
    have hj_bnd (j : Fin n) : ∫ ω, (Y i ω ^ 2 + Y j ω ^ 2) / 2 ∂P ≤ 1 / (4 * σ ^ 2) := by
      have hadd : ∫ ω, (Y i ω ^ 2 + Y j ω ^ 2) ∂P =
          ∫ ω, Y i ω ^ 2 ∂P + ∫ ω, Y j ω ^ 2 ∂P := integral_add (hint_sq i) (hint_sq j)
      rw [integral_div, hadd]; linarith [hY_sq i, hY_sq j]
    refine (Finset.sum_le_sum fun j _ ↦ hj_bnd j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((N i).card : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast hN_card i
    calc ((N i).card : ℝ) * (1 / (4 * σ ^ 2))
        ≤ (2 * ((m : ℝ) + 1)) * (1 / (4 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((m : ℝ) + 1) / (2 * σ ^ 2) := by ring
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma measureReal_mem_Icc_le_kolmogorov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W) {a b : ℝ} (hab : a ≤ b) :
    let Θ : ℝ := sSup (Set.range fun u : ℝ ↦ |P.real {ω | W ω ≤ u} - cdf (gaussianReal 0 1) u|)
    P.real {ω | W ω ∈ Set.Icc a b} ≤ (b - a) / √(2 * π) + 2 * Θ := by
  intro Θ
  have hΘ (u : ℝ) : |P.real {ω | W ω ≤ u} - cdf (gaussianReal 0 1) u| ≤ Θ :=
    le_csSup (bddAbove_abs_measureReal_sub_cdf P W) ⟨u, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsub : {ω | W ω ∈ Set.Icc a b} ⊆ {ω | W ω ≤ b} \ {ω | W ω ≤ a - ε} := fun ω hω ↦
    ⟨hω.2, fun hle ↦ by simp only [Set.mem_ofPred_eq] at hω hle; linarith [hω.1]⟩
  have hinc : {ω | W ω ≤ a - ε} ⊆ {ω | W ω ≤ b} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have h1 := (measureReal_mono hsub).trans_eq
    (measureReal_sdiff (μ := P) hinc (hW measurableSet_Iic))
  have hb_le : P.real {ω | W ω ≤ b} ≤ cdf (gaussianReal 0 1) b + Θ := by
    linarith [(abs_le.mp (hΘ b)).2]
  have ha_ge : cdf (gaussianReal 0 1) (a - ε) - Θ ≤ P.real {ω | W ω ≤ a - ε} := by
    linarith [(abs_le.mp (hΘ (a - ε))).1]
  have hcdf := cdf_gaussianReal_sub_le (a := a - ε) (b := b) (by linarith)
  have hdiv_le : ε / √(2 * π) ≤ ε :=
    div_le_self hε.le (Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three]))
  calc P.real {ω | W ω ∈ Set.Icc a b}
      ≤ (b - (a - ε)) / √(2 * π) + 2 * Θ := by linarith
    _ = (b - a) / √(2 * π) + 2 * Θ + ε / √(2 * π) := by ring
    _ ≤ (b - a) / √(2 * π) + 2 * Θ + ε := by linarith

private lemma stein_expectation_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ} {W : Ω → ℝ}
    {Z Wout Wstar : Fin n → Ω → ℝ}
    (hW_eq : ∀ ω, W ω = ∑ i : Fin n, Y i ω) (hsplit1 : ∀ i ω, W ω = Wout i ω + Z i ω)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_bnd : ∀ i, ∃ C, ∀ ω, |Y i ω| ≤ C)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_bnd : ∀ i, ∃ C, ∀ ω, |Z i ω| ≤ C)
    (hWout_meas : ∀ i, Measurable (Wout i)) (hWstar_meas : ∀ i, Measurable (Wstar i))
    (hW_meas : Measurable W) (hind_out : ∀ i, IndepFun (Y i) (Wout i) P)
    (hind_star : ∀ i, IndepFun (fun ω ↦ (Y i ω, Z i ω)) (Wstar i) P)
    (hYZ_sum : ∑ i : Fin n, ∫ ω, Y i ω * Z i ω ∂P = 1)
    {f : ℝ → ℝ} (hf_c1 : ContDiff ℝ 1 f) (hf_bdd : ∀ x, |f x| ≤ √(π / 2))
    (hdf_bdd : ∀ x, |deriv f x| ≤ 2) :
    (∀ i, Integrable (fun ω ↦ Y i ω * Z i ω *
        (∫ t in (0 : ℝ)..1, (deriv f (Wout i ω + t * Z i ω) - deriv f (Wstar i ω)))) P) ∧
      ∫ ω, deriv f (W ω) ∂P - ∫ ω, W ω * f (W ω) ∂P =
        ∑ i : Fin n, (∫ ω, Y i ω * Z i ω ∂P) *
            (∫ ω, deriv f (W ω) ∂P - ∫ ω, deriv f (Wstar i ω) ∂P) -
          ∑ i : Fin n, ∫ ω, Y i ω * Z i ω *
            (∫ t in (0 : ℝ)..1, (deriv f (Wout i ω + t * Z i ω) - deriv f (Wstar i ω))) ∂P := by
  have hf_meas : Measurable f := hf_c1.continuous.measurable
  have hdf_cont : Continuous (deriv f) := hf_c1.continuous_deriv le_rfl
  have hdf_meas : Measurable (deriv f) := hdf_cont.measurable
  have hint_Y_f {g : Ω → ℝ} (i : Fin n) (hg : Measurable g) :
      Integrable (fun ω ↦ Y i ω * f (g ω)) P := by
    obtain ⟨Ci, hCi⟩ := hY_bnd i
    exact integrable_of_abs_le P ((hY_meas i).mul (hf_meas.comp hg))
      (C := max Ci 0 * √(π / 2)) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul ((hCi ω).trans (le_max_left Ci 0)) (hf_bdd _)
          (abs_nonneg _) (le_max_right Ci 0)
  have hint_YZ_df (i : Fin n) :
      Integrable (fun ω ↦ Y i ω * Z i ω * deriv f (Wstar i ω)) P := by
    obtain ⟨Ci, hCi⟩ := hY_bnd i; obtain ⟨CZ, hCZ⟩ := hZ_bnd i
    exact integrable_of_abs_le P (((hY_meas i).mul (hZ_meas i)).mul
      (hdf_meas.comp (hWstar_meas i))) (C := max Ci 0 * max CZ 0 * 2) fun ω ↦ by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul ((hCi ω).trans (le_max_left Ci 0))
          ((hCZ ω).trans (le_max_left CZ 0)) (abs_nonneg _) (le_max_right Ci 0)) (hdf_bdd _)
          (abs_nonneg _) (mul_nonneg (le_max_right Ci 0) (le_max_right CZ 0))
  let I (i : Fin n) (ω : Ω) : ℝ :=
    ∫ t in (0 : ℝ)..1, (deriv f (Wout i ω + t * Z i ω) - deriv f (Wstar i ω))
  have hI_split (i : Fin n) (ω : Ω) :
      Y i ω * Z i ω * I i ω =
        Y i ω * (f (W ω) - f (Wout i ω)) - Y i ω * Z i ω * deriv f (Wstar i ω) := by
    have hftc := intervalIntegral_deriv_comp_add_mul hf_c1 (Wout i ω) (Z i ω)
    rw [← hsplit1 i ω] at hftc
    have hc1 : IntervalIntegrable (fun t : ℝ ↦ deriv f (Wout i ω + t * Z i ω)) volume 0 1 :=
      (hdf_cont.comp (by fun_prop)).intervalIntegrable 0 1
    have hsub : I i ω = (∫ t in (0 : ℝ)..1, deriv f (Wout i ω + t * Z i ω)) -
        deriv f (Wstar i ω) := by
      dsimp only [I]
      rw [intervalIntegral.integral_sub hc1 (continuous_const.intervalIntegrable 0 1),
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hsub, mul_sub, mul_assoc (Y i ω) (Z i ω), ← hftc]
  have hint_YZ_I (i : Fin n) : Integrable (fun ω ↦ Y i ω * Z i ω * I i ω) P := by
    simp_rw [hI_split i, mul_sub]
    exact ((hint_Y_f i hW_meas).sub (hint_Y_f i (hWout_meas i))).sub (hint_YZ_df i)
  have hterm_Y_f (i : Fin n) :
      ∫ ω, Y i ω * f (W ω) ∂P =
        (∫ ω, Y i ω * Z i ω ∂P) * (∫ ω, deriv f (Wstar i ω) ∂P) +
          ∫ ω, Y i ω * Z i ω * I i ω ∂P := by
    have hzero : ∫ ω, Y i ω * f (Wout i ω) ∂P = 0 := by
      have hm := (hind_out i).integral_fun_comp_mul_comp (hY_meas i).aemeasurable
        (hWout_meas i).aemeasurable aestronglyMeasurable_id hf_meas.aestronglyMeasurable
      simpa only [Function.comp_def, id_eq, hY_mean i, zero_mul] using hm
    have h1 : ∫ ω, Y i ω * f (W ω) ∂P = ∫ ω, Y i ω * (f (W ω) - f (Wout i ω)) ∂P := by
      simp_rw [mul_sub]
      rw [integral_sub (hint_Y_f i hW_meas) (hint_Y_f i (hWout_meas i)), hzero, sub_zero]
    have h2 : ∫ ω, Y i ω * (f (W ω) - f (Wout i ω)) ∂P =
        ∫ ω, Y i ω * Z i ω * deriv f (Wstar i ω) ∂P + ∫ ω, Y i ω * Z i ω * I i ω ∂P := by
      have hadd : ∫ ω, (Y i ω * Z i ω * deriv f (Wstar i ω) + Y i ω * Z i ω * I i ω) ∂P =
          ∫ ω, Y i ω * Z i ω * deriv f (Wstar i ω) ∂P + ∫ ω, Y i ω * Z i ω * I i ω ∂P :=
        integral_add (hint_YZ_df i) (hint_YZ_I i)
      rw [← hadd]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hI_split i ω]; ring)
    have h3 : ∫ ω, Y i ω * Z i ω * deriv f (Wstar i ω) ∂P =
        (∫ ω, Y i ω * Z i ω ∂P) * (∫ ω, deriv f (Wstar i ω) ∂P) :=
      ((hind_star i).comp (measurable_fst.mul measurable_snd)
        hdf_meas).integral_fun_mul_eq_mul_integral
        ((hY_meas i).mul (hZ_meas i)).aestronglyMeasurable
        (hdf_meas.comp (hWstar_meas i)).aestronglyMeasurable
    rw [h1, h2, h3]
  refine ⟨hint_YZ_I, ?_⟩
  have hsum_Wf : ∫ ω, W ω * f (W ω) ∂P = ∑ i : Fin n, ∫ ω, Y i ω * f (W ω) ∂P := by
    simp_rw [show ∀ ω, W ω * f (W ω) = ∑ i : Fin n, Y i ω * f (W ω) from fun ω ↦ by
      rw [hW_eq ω, Finset.sum_mul]]
    exact integral_finsetSum Finset.univ fun i _ ↦ hint_Y_f i hW_meas
  calc ∫ ω, deriv f (W ω) ∂P - ∫ ω, W ω * f (W ω) ∂P
      = (∑ i : Fin n, (∫ ω, Y i ω * Z i ω ∂P) * ∫ ω, deriv f (W ω) ∂P) -
          ∑ i : Fin n, ((∫ ω, Y i ω * Z i ω ∂P) * ∫ ω, deriv f (Wstar i ω) ∂P +
            ∫ ω, Y i ω * Z i ω * I i ω ∂P) := by
        rw [← Finset.sum_mul, hYZ_sum, one_mul, hsum_Wf]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ hterm_Y_f i
    _ = ∑ i : Fin n, (∫ ω, Y i ω * Z i ω ∂P) *
            (∫ ω, deriv f (W ω) ∂P - ∫ ω, deriv f (Wstar i ω) ∂P) -
          ∑ i : Fin n, ∫ ω, Y i ω * Z i ω * I i ω ∂P := by
        rw [Finset.sum_add_distrib, ← sub_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm

private lemma stein_neighborhood_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ} {W : Ω → ℝ}
    {Z Wout Wstar : Fin n → Ω → ℝ}
    (hW_eq : ∀ ω, W ω = ∑ i : Fin n, Y i ω) (hsplit1 : ∀ i ω, W ω = Wout i ω + Z i ω)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_bnd : ∀ i, ∃ C, ∀ ω, |Y i ω| ≤ C)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_bnd : ∀ i, ∃ C, ∀ ω, |Z i ω| ≤ C)
    (hWout_meas : ∀ i, Measurable (Wout i)) (hWstar_meas : ∀ i, Measurable (Wstar i))
    (hW_meas : Measurable W) (hW_bnd : ∃ C, ∀ ω, |W ω| ≤ C)
    (hind_out : ∀ i, IndepFun (Y i) (Wout i) P)
    (hind_star : ∀ i, IndepFun (fun ω ↦ (Y i ω, Z i ω)) (Wstar i) P)
    (hYZ_sum : ∑ i : Fin n, ∫ ω, Y i ω * Z i ω ∂P = 1)
    {w lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hdist_W : ∀ i ω, |W ω - Wstar i ω| ≤ 4 * δ)
    (hdist_interp : ∀ i ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(Wout i ω + t * Z i ω) - Wstar i ω| ≤ 4 * δ) :
    let B : Fin n → Ω → ℝ := fun i ω ↦
      (√(π / 2) + 2 * |Wstar i ω| + 8 * δ) * (4 * δ) +
        (4 * δ / lam) *
          (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator (fun _ ↦ (1 : ℝ)) (Wstar i ω)
    |∫ ω, smoothInd w lam (W ω) ∂P - ∫ z, smoothInd w lam z ∂gaussianReal 0 1| ≤
      2 * ∑ i : Fin n, (∫ ω, |Y i ω * Z i ω| ∂P) * (∫ ω, B i ω ∂P) := by
  intro B
  let h := smoothInd w lam; let f := normalSteinSol h
  have hcont : Continuous h := smoothInd_continuous w lam
  have hint_h : Integrable h (gaussianReal 0 1) := integrable_smoothInd_gaussianReal w lam
  have hIcc : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := smoothInd_mem_Icc w lam
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol hcont hint_h
  have hf_bdd : ∀ x, |f x| ≤ √(π / 2) := fun x ↦ by
    simpa only [sub_zero, mul_one] using abs_normalSteinSol_le_of_mem_Icc hcont hIcc x
  have hdf_bdd : ∀ x, |deriv f x| ≤ 2 := fun x ↦ by
    simpa only [sub_zero, mul_one] using abs_deriv_normalSteinSol_le_of_mem_Icc hcont hIcc x
  have hdf_meas : Measurable (deriv f) := (hf_c1.continuous_deriv le_rfl).measurable
  obtain ⟨CW, hCW⟩ := hW_bnd
  have hint_df {g : Ω → ℝ} (hg : Measurable g) : Integrable (fun ω ↦ deriv f (g ω)) P :=
    integrable_of_abs_le P (hdf_meas.comp hg) (C := 2) fun ω ↦ hdf_bdd (g ω)
  have hode_eq : ∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1 =
      ∫ ω, deriv f (W ω) ∂P - ∫ ω, W ω * f (W ω) ∂P := by
    have hint_hW : Integrable (fun ω ↦ h (W ω)) P := integrable_of_abs_le P
      (hcont.measurable.comp hW_meas) (C := 1) fun ω ↦ by
        rw [abs_of_nonneg (hIcc (W ω)).1]; exact (hIcc (W ω)).2
    have hint_Wf : Integrable (fun ω ↦ W ω * f (W ω)) P := integrable_of_abs_le P
      (hW_meas.mul (hf_c1.continuous.measurable.comp hW_meas) : Measurable fun ω ↦ W ω * f (W ω))
      (C := max CW 0 * √(π / 2)) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul ((hCW ω).trans (le_max_left CW 0)) (hf_bdd _)
          (abs_nonneg _) (le_max_right CW 0)
    calc ∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1
        = ∫ ω, (h (W ω) - ∫ z, h z ∂gaussianReal 0 1) ∂P := by
          rw [integral_sub hint_hW (integrable_const _), integral_const, probReal_univ, one_smul]
      _ = ∫ ω, normalSteinOp f (W ω) ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ (normalSteinOp_normalSteinSol hcont hint_h _).symm)
      _ = ∫ ω, deriv f (W ω) ∂P - ∫ ω, W ω * f (W ω) ∂P := by
          simp_rw [normalSteinOp_apply]; exact integral_sub (hint_df hW_meas) hint_Wf
  obtain ⟨hint_YZ_I, hstein_id⟩ := stein_expectation_decomp hW_eq hsplit1 hY_meas hY_bnd hY_mean
    hZ_meas hZ_bnd hWout_meas hWstar_meas hW_meas hind_out hind_star hYZ_sum hf_c1 hf_bdd hdf_bdd
  let φB : ℝ → ℝ := fun v ↦ (√(π / 2) + 2 * |v| + 8 * δ) * (4 * δ) +
    (4 * δ / lam) * (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator (fun _ ↦ (1 : ℝ)) v
  have hφB_meas : Measurable φB :=
    (((measurable_const.add (measurable_const.mul continuous_abs.measurable)).add
      measurable_const).mul measurable_const).add
      (measurable_const.mul (measurable_const.indicator measurableSet_Icc))
  have hB_meas (i : Fin n) : Measurable (B i) := hφB_meas.comp (hWstar_meas i)
  have hB_bnd (i : Fin n) : ∃ C, ∀ ω, |B i ω| ≤ C := by
    refine ⟨(√(π / 2) + 2 * (max CW 0 + 4 * δ) + 8 * δ) * (4 * δ) + 4 * δ / lam, fun ω ↦ ?_⟩
    have hstar : |Wstar i ω| ≤ max CW 0 + 4 * δ := by
      have h1 := hdist_W i ω
      linarith [abs_sub_abs_le_abs_sub (Wstar i ω) (W ω), abs_sub_comm (W ω) (Wstar i ω),
        hCW ω, le_max_left CW 0]
    have hB_nn : 0 ≤ B i ω := add_nonneg (by positivity) (mul_nonneg (by positivity) (by
      by_cases hmem : Wstar i ω ∈ Set.Icc (w - 4 * δ) (w + lam + 4 * δ) <;> simp [hmem]))
    rw [abs_of_nonneg hB_nn]; dsimp only [B]
    refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (mul_le_of_le_one_right (by positivity) ?_)
    by_cases hmem : Wstar i ω ∈ Set.Icc (w - 4 * δ) (w + lam + 4 * δ) <;> simp [hmem]
  have hB_int (i : Fin n) : Integrable (B i) P :=
    let ⟨C, hC⟩ := hB_bnd i; integrable_of_abs_le P (hB_meas i) hC
  have htermA (i : Fin n) :
      |(∫ ω, Y i ω * Z i ω ∂P) * (∫ ω, deriv f (W ω) ∂P - ∫ ω, deriv f (Wstar i ω) ∂P)| ≤
        (∫ ω, |Y i ω * Z i ω| ∂P) * (∫ ω, B i ω ∂P) := by
    rw [abs_mul, ← integral_sub (hint_df hW_meas) (hint_df (hWstar_meas i))]
    exact mul_le_mul abs_integral_le_integral_abs (abs_integral_le_integral_abs.trans
      (integral_mono ((hint_df hW_meas).sub (hint_df (hWstar_meas i))).abs (hB_int i)
        fun ω ↦ abs_deriv_normalSteinSol_smoothInd_sub_le hlam hδ (hdist_W i ω)))
      (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have htermB (i : Fin n) :
      |∫ ω, Y i ω * Z i ω *
          (∫ t in (0 : ℝ)..1, (deriv f (Wout i ω + t * Z i ω) - deriv f (Wstar i ω))) ∂P| ≤
        (∫ ω, |Y i ω * Z i ω| ∂P) * (∫ ω, B i ω ∂P) := by
    have hI_le (ω : Ω) :
        |∫ t in (0 : ℝ)..1, (deriv f (Wout i ω + t * Z i ω) - deriv f (Wstar i ω))| ≤ B i ω := by
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖deriv f (Wout i ω + t * Z i ω) - deriv f (Wstar i ω)‖ ≤ B i ω := fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
        exact abs_deriv_normalSteinSol_smoothInd_sub_le hlam hδ (hdist_interp i ω t ⟨ht.1.le, ht.2⟩)
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hint_prodB : Integrable (fun ω ↦ |Y i ω * Z i ω| * B i ω) P := by
      obtain ⟨Ci, hCi⟩ := hY_bnd i; obtain ⟨CZ, hCZ⟩ := hZ_bnd i; obtain ⟨CB, hCB⟩ := hB_bnd i
      exact integrable_of_abs_le P ((continuous_abs.measurable.comp
        ((hY_meas i).mul (hZ_meas i))).mul (hB_meas i))
        (C := max Ci 0 * max CZ 0 * max CB 0) fun ω ↦ by
          have hYZω : |Y i ω * Z i ω| ≤ max Ci 0 * max CZ 0 := by
            rw [abs_mul]; exact mul_le_mul ((hCi ω).trans (le_max_left Ci 0))
              ((hCZ ω).trans (le_max_left CZ 0)) (abs_nonneg _) (le_max_right Ci 0)
          rw [abs_mul, abs_abs]
          exact mul_le_mul hYZω ((hCB ω).trans (le_max_left CB 0)) (abs_nonneg _)
            (mul_nonneg (le_max_right Ci 0) (le_max_right CZ 0))
    refine (abs_integral_le_integral_abs.trans (integral_mono (hint_YZ_I i).abs hint_prodB
      fun ω ↦ by
        dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hI_le ω)
          (abs_nonneg _))).trans_eq ?_
    exact ((hind_star i).comp (continuous_abs.measurable.comp (measurable_fst.mul measurable_snd))
      hφB_meas).integral_fun_mul_eq_mul_integral
      (continuous_abs.measurable.comp ((hY_meas i).mul (hZ_meas i))).aestronglyMeasurable
      (hB_meas i).aestronglyMeasurable
  rw [hode_eq, hstein_id]
  refine (abs_sub _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  rw [two_mul]; exact add_le_add (Finset.sum_le_sum fun i _ ↦ htermA i)
    (Finset.sum_le_sum fun i _ ↦ htermB i)

private lemma abs_measureReal_sub_cdf_le_of_smoothInd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    {lam C : ℝ} (hlam : 0 < lam)
    (hsm : ∀ w : ℝ, |∫ ω, smoothInd w lam (W ω) ∂P - ∫ z, smoothInd w lam z ∂gaussianReal 0 1| ≤ C)
    (w : ℝ) : |P.real {ω | W ω ≤ w} - cdf (gaussianReal 0 1) w| ≤ lam / √(2 * π) + C := by
  have hm_le : MeasurableSet {ω | W ω ≤ w} := hW measurableSet_Iic
  have h_int_ind : Integrable ({ω | W ω ≤ w}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hm_le
  have hint_sm (u : ℝ) : Integrable (fun ω ↦ smoothInd u lam (W ω)) P :=
    integrable_of_abs_le P ((smoothInd_continuous u lam).measurable.comp hW) (C := 1) fun ω ↦ by
      rw [abs_of_nonneg (smoothInd_mem_Icc u lam _).1]; exact (smoothInd_mem_Icc u lam _).2
  have hind_eq :
      P.real {ω | W ω ≤ w} = ∫ ω, {ω | W ω ≤ w}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [integral_indicator_const (1 : ℝ) hm_le, smul_eq_mul, mul_one]
  have h1 : P.real {ω | W ω ≤ w} ≤ ∫ ω, smoothInd w lam (W ω) ∂P := by
    rw [hind_eq]; refine integral_mono h_int_ind (hint_sm w) fun ω ↦ ?_
    by_cases hω : W ω ≤ w
    · rw [Set.indicator_of_mem hω, smoothInd_eq_one_of_le hlam hω]
    · rw [Set.indicator_of_notMem hω]; exact (smoothInd_mem_Icc w lam _).1
  have h2 : ∫ ω, smoothInd (w - lam) lam (W ω) ∂P ≤ P.real {ω | W ω ≤ w} := by
    rw [hind_eq]; refine integral_mono (hint_sm (w - lam)) h_int_ind fun ω ↦ ?_
    by_cases hω : W ω ≤ w
    · rw [Set.indicator_of_mem hω]; exact (smoothInd_mem_Icc _ lam _).2
    · push Not at hω
      rw [Set.indicator_of_notMem (by simpa using hω.not_ge),
        smoothInd_eq_zero_of_le hlam (by linarith)]
  have hZ_up : ∫ z, smoothInd w lam z ∂gaussianReal 0 1 - cdf (gaussianReal 0 1) w ≤
      lam / √(2 * π) := by
    have hcdf := (cdf_gaussianReal_sub_le (a := w) (b := w + lam) (by linarith)).trans_eq
      (by ring : (w + lam - w) / √(2 * π) = lam / √(2 * π))
    linarith [integral_smoothInd_gaussianReal_le_cdf w hlam]
  have hZ_lo : cdf (gaussianReal 0 1) w - ∫ z, smoothInd (w - lam) lam z ∂gaussianReal 0 1 ≤
      lam / √(2 * π) := by
    have hcdf := (cdf_gaussianReal_sub_le (a := w - lam) (b := w) (by linarith)).trans_eq
      (by ring : (w - (w - lam)) / √(2 * π) = lam / √(2 * π))
    linarith [cdf_le_integral_smoothInd_gaussianReal (w - lam) hlam]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hsm (w - lam))).1],
    by linarith [(abs_le.mp (hsm w)).2]⟩

private lemma integral_B_le_kolmogorov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W Wstar : Ω → ℝ} (hW_meas : Measurable W)
    (hWstar_meas : Measurable Wstar) (hW_bnd : ∃ C, ∀ ω, |W ω| ≤ C)
    (hW_abs : ∫ ω, |W ω| ∂P ≤ 1) {w lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hdist : ∀ ω, |W ω - Wstar ω| ≤ 4 * δ) :
    let Θ : ℝ := sSup (Set.range fun u : ℝ ↦ |P.real {ω | W ω ≤ u} - cdf (gaussianReal 0 1) u|)
    ∫ ω, ((√(π / 2) + 2 * |Wstar ω| + 8 * δ) * (4 * δ) + (4 * δ / lam) *
        (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator (fun _ ↦ (1 : ℝ)) (Wstar ω)) ∂P ≤
      (√(π / 2) + 2 + 16 * δ) * (4 * δ) +
        (4 * δ / lam) * ((lam + 16 * δ) / √(2 * π) + 2 * Θ) := by
  intro Θ; obtain ⟨CW, hCW⟩ := hW_bnd
  have hW_int := integrable_of_abs_le P hW_meas hCW
  have hWstar_abs_int : Integrable (fun ω ↦ |Wstar ω|) P :=
    integrable_of_abs_le P (continuous_abs.measurable.comp hWstar_meas) (C := CW + 4 * δ) fun ω ↦ by
      rw [abs_abs]; linarith [abs_sub_abs_le_abs_sub (Wstar ω) (W ω),
        abs_sub_comm (W ω) (Wstar ω), hCW ω, hdist ω]
  have hWstar_abs_le : ∫ ω, |Wstar ω| ∂P ≤ 1 + 4 * δ := by
    calc ∫ ω, |Wstar ω| ∂P ≤ ∫ ω, (|W ω| + 4 * δ) ∂P :=
          integral_mono hWstar_abs_int (hW_int.abs.add (integrable_const _)) fun ω ↦ by
            linarith [abs_sub_abs_le_abs_sub (Wstar ω) (W ω), abs_sub_comm (W ω) (Wstar ω), hdist ω]
      _ = ∫ ω, |W ω| ∂P + 4 * δ := by
          rw [integral_add hW_int.abs (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ 1 + 4 * δ := add_le_add hW_abs le_rfl
  have h1 : Integrable (fun ω ↦ (√(π / 2) + 2 * |Wstar ω| + 8 * δ) * (4 * δ)) P :=
    ((integrable_const _).add (hWstar_abs_int.const_mul 2) |>.add
      (integrable_const _)).mul_const (4 * δ)
  have hS_meas : MeasurableSet {ω | Wstar ω ∈ Set.Icc (w - 4 * δ) (w + lam + 4 * δ)} :=
    hWstar_meas measurableSet_Icc
  have h2 : Integrable (fun ω ↦ (4 * δ / lam) *
      (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator (fun _ ↦ (1 : ℝ)) (Wstar ω)) P :=
    (((integrable_const (1 : ℝ)).indicator hS_meas).congr
      (ae_of_all _ fun ω ↦ by simp [Set.indicator_apply])).const_mul (4 * δ / lam)
  have hind_eq : ∫ ω, (4 * δ / lam) * (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator
      (fun _ ↦ (1 : ℝ)) (Wstar ω) ∂P =
      (4 * δ / lam) * P.real {ω | Wstar ω ∈ Set.Icc (w - 4 * δ) (w + lam + 4 * δ)} := by
    rw [integral_const_mul, show (fun ω ↦ (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator
        (fun _ ↦ (1 : ℝ)) (Wstar ω)) = {ω | Wstar ω ∈ Set.Icc (w - 4 * δ)
        (w + lam + 4 * δ)}.indicator (fun _ ↦ (1 : ℝ)) from funext fun ω ↦ by
        simp [Set.indicator_apply], integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
  have hlin_int : ∫ ω, (√(π / 2) + 2 * |Wstar ω| + 8 * δ) * (4 * δ) ∂P =
      (√(π / 2) + 2 * ∫ ω, |Wstar ω| ∂P + 8 * δ) * (4 * δ) := by
    rw [integral_mul_const]
    have ha : ∫ ω, (√(π / 2) + 2 * |Wstar ω| + 8 * δ) ∂P =
        ∫ ω, (√(π / 2) + 2 * |Wstar ω|) ∂P + ∫ _, (8 * δ) ∂P := integral_add
      ((integrable_const (√(π / 2))).add (hWstar_abs_int.const_mul 2)) (integrable_const _)
    have hb : ∫ ω, (√(π / 2) + 2 * |Wstar ω|) ∂P =
        ∫ _, √(π / 2) ∂P + ∫ ω, 2 * |Wstar ω| ∂P :=
      integral_add (integrable_const _) (hWstar_abs_int.const_mul 2)
    rw [ha, hb, integral_const_mul, integral_const, integral_const, probReal_univ,
      smul_eq_mul, smul_eq_mul, one_mul, one_mul]
  rw [integral_add h1 h2, hlin_int, hind_eq]
  have hprob_sub : P.real {ω | Wstar ω ∈ Set.Icc (w - 4 * δ) (w + lam + 4 * δ)} ≤
      P.real {ω | W ω ∈ Set.Icc (w - 8 * δ) (w + lam + 8 * δ)} := measureReal_mono fun ω hω ↦
    ⟨by linarith [hω.1, (abs_le.mp (hdist ω)).1], by linarith [hω.2, (abs_le.mp (hdist ω)).2]⟩
  have hprob_le := (measureReal_mem_Icc_le_kolmogorov hW_meas
    (a := w - 8 * δ) (b := w + lam + 8 * δ) (by linarith)).trans_eq
    (by ring : (w + lam + 8 * δ - (w - 8 * δ)) / √(2 * π) + 2 * Θ =
      (lam + 16 * δ) / √(2 * π) + 2 * Θ)
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_left (hprob_sub.trans hprob_le) (by positivity))

private lemma unit_sum_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_bnd : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_sq : σ ^ 2 = Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) :
    let W : Ω → ℝ := fun ω ↦ (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) / σ
    let Y : Fin n → Ω → ℝ := fun i ω ↦ (X i ω - ∫ ω', X i ω' ∂P) / σ
    (∀ ω, W ω = ∑ i : Fin n, Y i ω) ∧ (∀ i, Measurable (Y i)) ∧
      (∀ i ω, |Y i ω| ≤ 1 / σ) ∧ (∀ i, ∫ ω, Y i ω ∂P = 0) ∧
      (∀ i, ∫ ω, Y i ω ^ 2 ∂P ≤ 1 / (4 * σ ^ 2)) ∧ Measurable W ∧
      (∃ C, ∀ ω, |W ω| ≤ C) ∧ ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P = 1 ∧ ∫ ω, |W ω| ∂P ≤ 1 := by
  intro W Y
  have hW_eq (ω : Ω) : W ω = ∑ i : Fin n, Y i ω := by dsimp only [W, Y]; rw [Finset.sum_div]
  have hY_meas (i : Fin n) : Measurable (Y i) := ((hX_meas i).sub measurable_const).div_const σ
  have hX_int (i : Fin n) : Integrable (X i) P := integrable_of_abs_le P (hX_meas i) (C := 1)
    fun ω ↦ by rw [abs_of_nonneg (hX_bnd i ω).1]; exact (hX_bnd i ω).2
  have hX_mean_Icc (i : Fin n) : 0 ≤ ∫ ω', X i ω' ∂P ∧ ∫ ω', X i ω' ∂P ≤ 1 :=
    ⟨integral_nonneg fun ω ↦ (hX_bnd i ω).1, by
      simpa using integral_mono (hX_int i) (integrable_const (1 : ℝ)) fun ω ↦ (hX_bnd i ω).2⟩
  have hY_bnd (i : Fin n) (ω : Ω) : |Y i ω| ≤ 1 / σ := by
    dsimp only [Y]; rw [abs_div, abs_of_pos hσ_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [(hX_bnd i ω).1, (hX_mean_Icc i).2],
      by linarith [(hX_bnd i ω).2, (hX_mean_Icc i).1]⟩) hσ_pos.le
  have hY_mean (i : Fin n) : ∫ ω, Y i ω ∂P = 0 := by
    dsimp only [Y]; rw [integral_div, integral_sub (hX_int i) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, zero_div]
  have hY_sq (i : Fin n) : ∫ ω, Y i ω ^ 2 ∂P ≤ 1 / (4 * σ ^ 2) := by
    have hvar_Xi : Var[X i; P] ≤ 1 / 4 := (variance_le_sq_of_bounded
      (ae_of_all _ fun ω ↦ hX_bnd i ω) (hX_meas i).aemeasurable).trans_eq (by norm_num)
    have hvar_Yi : Var[Y i; P] = Var[X i; P] / σ ^ 2 := by
      dsimp only [Y]; rw [show (fun ω ↦ (X i ω - ∫ ω', X i ω' ∂P) / σ) =
          fun ω ↦ σ⁻¹ * (X i ω - ∫ ω', X i ω' ∂P) from funext fun _ ↦ by ring,
        variance_const_mul, variance_sub_const (hX_meas i).aestronglyMeasurable]; ring
    rw [← variance_of_integral_eq_zero (hY_meas i).aemeasurable (hY_mean i), hvar_Yi]
    exact (div_le_div_of_nonneg_right hvar_Xi (by positivity)).trans_eq (by ring)
  have hW_meas : Measurable W := (Finset.measurable_sum Finset.univ
    fun i _ ↦ (hX_meas i).sub measurable_const).div_const σ
  have hW_bnd : ∃ C, ∀ ω, |W ω| ≤ C := ⟨(n : ℝ) / σ, fun ω ↦ by
    rw [hW_eq ω]; refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hY_bnd i ω).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring⟩
  have hW_mean : ∫ ω, W ω ∂P = 0 := by
    simp_rw [hW_eq]; rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_of_abs_le P (hY_meas i) (C := 1 / σ) (hY_bnd i)]
    simp_rw [hY_mean]; exact Finset.sum_const_zero
  have hW_sq : ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P = 1 := by
    simp_rw [← hW_eq, ← variance_of_integral_eq_zero hW_meas.aemeasurable hW_mean]
    have hXsum_meas : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i).aestronglyMeasurable
    rw [show W = fun ω ↦ σ⁻¹ * ((∑ i : Fin n, X i ω) - ∑ i : Fin n, ∫ ω', X i ω' ∂P) from
        funext fun ω ↦ by dsimp only [W]; rw [Finset.sum_sub_distrib]; ring,
      variance_const_mul, variance_sub_const hXsum_meas, ← hσ_sq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
  have hW_abs : ∫ ω, |W ω| ∂P ≤ 1 := by
    have hW_mem2 : MemLp W 2 P := memLp_of_bounded
      (ae_of_all _ fun ω ↦ abs_le.mp (hW_bnd.choose_spec ω)) hW_meas.aestronglyMeasurable 2
    have hle : ∫ ω, |W ω| ∂P ≤ √(∫ ω, W ω ^ 2 ∂P) := by
      simpa only [Pi.abs_apply, sq_abs] using MeasureTheory.integral_le_sqrt_integral_sq hW_mem2.abs
    have hsq' : ∫ ω, W ω ^ 2 ∂P = 1 := by simpa only [← hW_eq] using hW_sq
    rw [hsq', Real.sqrt_one] at hle; exact hle
  exact ⟨hW_eq, hY_meas, hY_bnd, hY_mean, hY_sq, hW_meas, hW_bnd, hW_sq, hW_abs⟩

private theorem sSup_abs_measureReal_sum_sub_div_le_cdf_gaussianReal_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hdep : IsMDependent P m X) (hX_bnd : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (hσ : 0 < √Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) :
    sSup (Set.range fun w : ℝ ↦
      |P.real {ω | (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) /
        √Var[fun ω' ↦ ∑ i : Fin n, X i ω'; P] ≤ w} - cdf (gaussianReal 0 1) w|) ≤
      45 * ((n : ℝ) * ((m : ℝ) + 1) ^ 2 /
        (√Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) ^ 3) := by
  let σ : ℝ := √Var[fun ω ↦ ∑ i : Fin n, X i ω; P]
  have hσ_pos : 0 < σ := hσ
  have hvar_pos : 0 < Var[fun ω ↦ ∑ i : Fin n, X i ω; P] := Real.sqrt_pos.mp hσ
  have hσ_sq : σ ^ 2 = Var[fun ω ↦ ∑ i : Fin n, X i ω; P] := Real.sq_sqrt hvar_pos.le
  let R : ℝ := (n : ℝ) * ((m : ℝ) + 1) ^ 2 / σ ^ 3
  let W : Ω → ℝ := fun ω ↦ (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) / σ
  let Θ : ℝ := sSup (Set.range fun w : ℝ ↦ |P.real {ω | W ω ≤ w} - cdf (gaussianReal 0 1) w|)
  change Θ ≤ 45 * R
  by_cases hR_big : 1 / 45 ≤ R
  · have hΘ_le_one : Θ ≤ 1 := csSup_le (Set.range_nonempty _) fun _ hb ↦ by
      rcases hb with ⟨w, rfl⟩; exact abs_measureReal_sub_cdf_le_one P _ w
    linarith
  push Not at hR_big
  have hR_pos : 0 < R := by
    have hn0 : n ≠ 0 := by
      rintro rfl
      have h0 : Var[fun ω ↦ ∑ i : Fin 0, X i ω; P] = 0 := by
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, variance_zero]
      linarith
    have : 0 < n := Nat.pos_of_ne_zero hn0
    positivity
  have hvar_le : σ ^ 2 ≤ (n : ℝ) * ((m : ℝ) + 1) / 2 := by
    rw [hσ_sq]; simpa only [one_pow, mul_one] using hdep.variance_sum_le_half
      (fun i ↦ (hX_meas i).aemeasurable) (fun _ ↦ 0) zero_le_one
      (fun i ↦ ae_of_all _ fun ω ↦ by simpa using hX_bnd i ω)
  let δ : ℝ := ((m : ℝ) + 1) / σ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half_R : δ ≤ R / 2 := by
    have hmul : 2 * σ ^ 2 * ((m : ℝ) + 1) ≤ (n : ℝ) * ((m : ℝ) + 1) ^ 2 := by
      nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]
    have hdiv : 2 * ((m : ℝ) + 1) / σ ≤ R := by
      rw [div_le_iff₀ hσ_pos]
      calc 2 * ((m : ℝ) + 1) = 2 * σ ^ 2 * ((m : ℝ) + 1) / σ ^ 2 := by field_simp [hσ_pos.ne']
        _ ≤ ((n : ℝ) * ((m : ℝ) + 1) ^ 2) / σ ^ 2 := div_le_div_of_nonneg_right hmul (by positivity)
        _ = R * σ := by dsimp [R]; field_simp [hσ_pos.ne']
    rw [show 2 * ((m : ℝ) + 1) / σ = 2 * δ by dsimp [δ]; ring] at hdiv; linarith
  have hδ_lt : δ < 1 / 90 := by linarith
  let lam : ℝ := 20 * R
  have hlam_pos : 0 < lam := by positivity
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (X i ω - ∫ ω', X i ω' ∂P) / σ
  obtain ⟨hW_eq, hY_meas, hY_bnd, hY_mean, hY_sq, hW_meas, hW_bnd, hW_sq, hW_abs⟩ :=
    unit_sum_moments hX_meas hX_bnd hσ_pos hσ_sq
  let N (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ ((i : ℤ) - (j : ℤ)).natAbs ≤ m
  let M (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun r : Fin n ↦ ((i : ℤ) - (r : ℤ)).natAbs ≤ 2 * m
  let Z (i : Fin n) (ω : Ω) : ℝ := ∑ j ∈ N i, Y j ω
  let Wout (i : Fin n) (ω : Ω) : ℝ := ∑ j ∈ (N i)ᶜ, Y j ω
  let T (i : Fin n) (ω : Ω) : ℝ := ∑ r ∈ M i, Y r ω
  let Wstar (i : Fin n) (ω : Ω) : ℝ := ∑ r ∈ (M i)ᶜ, Y r ω
  have hW_eq' (ω : Ω) : W ω = ∑ i : Fin n, Y i ω := hW_eq ω
  have hsplit1 (i : Fin n) (ω : Ω) : W ω = Wout i ω + Z i ω := by
    rw [hW_eq' ω, add_comm]; exact (Finset.sum_add_sum_compl (N i) (fun j ↦ Y j ω)).symm
  have hsplit2 (i : Fin n) (ω : Ω) : W ω = Wstar i ω + T i ω := by
    rw [hW_eq' ω, add_comm]; exact (Finset.sum_add_sum_compl (M i) (fun r ↦ Y r ω)).symm
  have hN_sub_M (i : Fin n) : N i ⊆ M i := fun r hr ↦ by
    rw [Finset.mem_filter] at hr ⊢; exact ⟨Finset.mem_univ r, by omega⟩
  have hN_card (i : Fin n) : (N i).card ≤ 2 * (m + 1) :=
    (card_filter_natAbs_sub_le n m i).trans (by omega)
  have hM_card (i : Fin n) : (M i).card ≤ 4 * (m + 1) :=
    (card_filter_natAbs_sub_le n (2 * m) i).trans (by omega)
  have hdist_W (i : Fin n) (ω : Ω) : |W ω - Wstar i ω| ≤ 4 * δ := by
    rw [show W ω - Wstar i ω = T i ω by linarith [hsplit2 i ω]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ hY_bnd r ω).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((M i).card : ℝ) ≤ 4 * ((m : ℝ) + 1) := by exact_mod_cast hM_card i
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by dsimp [δ]; ring)
  have hdist_interp (i : Fin n) (ω : Ω) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |(Wout i ω + t * Z i ω) - Wstar i ω| ≤ 4 * δ := by
    have hWout_sub : Wout i ω - Wstar i ω = ∑ r ∈ M i \ N i, Y r ω := by
      have hsdiff : (N i)ᶜ \ (M i)ᶜ = M i \ N i := by
        ext r; simp only [Finset.mem_sdiff, Finset.mem_compl]; tauto
      dsimp only [Wout, Wstar]
      rw [← Finset.sum_sdiff (Finset.compl_subset_compl.mpr (hN_sub_M i)), hsdiff,
        add_sub_cancel_right]
    rw [show (Wout i ω + t * Z i ω) - Wstar i ω =
        (Wout i ω - Wstar i ω) + t * Z i ω by ring, hWout_sub]
    calc |∑ r ∈ M i \ N i, Y r ω + t * ∑ j ∈ N i, Y j ω|
        ≤ (∑ r ∈ M i \ N i, |Y r ω|) + |t| * ∑ j ∈ N i, |Y j ω| := by
          refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ ((M i \ N i).card : ℝ) * (1 / σ) + 1 * (((N i).card : ℝ) * (1 / σ)) := add_le_add
          ((Finset.sum_le_sum fun r _ ↦ hY_bnd r ω).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul]))
          (mul_le_mul (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
            ((Finset.sum_le_sum fun j _ ↦ hY_bnd j ω).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul]))
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one)
      _ = ((M i).card : ℝ) * (1 / σ) := by
          have hc : ((M i \ N i).card : ℝ) + ((N i).card : ℝ) = ((M i).card : ℝ) := by
            exact_mod_cast Finset.card_sdiff_add_card_eq_card (hN_sub_M i)
          rw [one_mul, ← add_mul, hc]
      _ ≤ 4 * δ := by
          have hcard : ((M i).card : ℝ) ≤ 4 * ((m : ℝ) + 1) := by exact_mod_cast hM_card i
          exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by dsimp [δ]; ring)
  have hZ_meas (i : Fin n) : Measurable (Z i) := Finset.measurable_sum (N i) fun j _ ↦ hY_meas j
  have hZ_bnd (i : Fin n) : ∃ C, ∀ ω, |Z i ω| ≤ C := ⟨((N i).card : ℝ) * (1 / σ), fun ω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hY_bnd j ω).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))⟩
  have hWout_meas (i : Fin n) : Measurable (Wout i) :=
    Finset.measurable_sum (N i)ᶜ fun j _ ↦ hY_meas j
  have hWstar_meas (i : Fin n) : Measurable (Wstar i) :=
    Finset.measurable_sum (M i)ᶜ fun r _ ↦ hY_meas r
  have hind_all (i : Fin n) := indepFun_local_neighborhoods hdep Y
    ⟨fun k x ↦ (x - ∫ ω', X k ω' ∂P) / σ, fun k ↦ (measurable_id.sub_const _).div_const σ,
      fun _ _ ↦ rfl⟩ i
  have hYZ_sum := sum_integral_Y_mul_Z_eq_one hY_meas (fun i ↦ ⟨1 / σ, hY_bnd i⟩) hY_mean
    (fun i j hj ↦ (hind_all i).2.2 j hj) hW_sq
  have hYZ_abs_sum := sum_integral_abs_Y_mul_Z_le hY_meas (fun i ↦ ⟨1 / σ, hY_bnd i⟩) hN_card hY_sq
  have hsmooth_eval (w : ℝ) :
      |∫ ω, smoothInd w lam (W ω) ∂P - ∫ z, smoothInd w lam z ∂gaussianReal 0 1| ≤
        (√(π / 2) + 2 + 16 * δ) * (4 * R) +
          (1 / 5 : ℝ) * ((lam + 16 * δ) / √(2 * π) + 2 * Θ) := by
    have hstein := stein_neighborhood_bound hW_eq hsplit1 hY_meas (fun i ↦ ⟨1 / σ, hY_bnd i⟩)
      hY_mean hZ_meas hZ_bnd hWout_meas hWstar_meas hW_meas hW_bnd (fun i ↦ (hind_all i).1)
      (fun i ↦ (hind_all i).2.1) hYZ_sum (w := w) hlam_pos hδ_pos.le hdist_W hdist_interp
    let K : ℝ := (√(π / 2) + 2 + 16 * δ) * (4 * δ) +
      (4 * δ / lam) * ((lam + 16 * δ) / √(2 * π) + 2 * Θ)
    have hK_nn : 0 ≤ K := by
      have hΘ_nn : 0 ≤ Θ := le_csSup_of_le (bddAbove_abs_measureReal_sub_cdf P W)
        (Set.mem_range_self (0 : ℝ)) (abs_nonneg _)
      dsimp only [K]; positivity
    let B : Fin n → Ω → ℝ := fun i ω ↦ (√(π / 2) + 2 * |Wstar i ω| + 8 * δ) * (4 * δ) +
      (4 * δ / lam) *
        (Set.Icc (w - 4 * δ) (w + lam + 4 * δ)).indicator (fun _ ↦ (1 : ℝ)) (Wstar i ω)
    have h1 : ∑ i : Fin n, (∫ ω, |Y i ω * Z i ω| ∂P) * (∫ ω, B i ω ∂P) ≤
        (∑ i : Fin n, ∫ ω, |Y i ω * Z i ω| ∂P) * K := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (integral_B_le_kolmogorov hW_meas (hWstar_meas i) hW_bnd hW_abs
          (w := w) hlam_pos hδ_pos.le (hdist_W i)) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hsum_step : 2 * ∑ i : Fin n, (∫ ω, |Y i ω * Z i ω| ∂P) * (∫ ω, B i ω ∂P) ≤
        (2 * ((n : ℝ) * ((m : ℝ) + 1) / (2 * σ ^ 2))) * K :=
      (mul_le_mul_of_nonneg_left h1 zero_le_two).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYZ_abs_sum hK_nn)
          zero_le_two)
    have hR_eq : (2 * ((n : ℝ) * ((m : ℝ) + 1) / (2 * σ ^ 2))) * (4 * δ) = 4 * R := by
      dsimp only [δ, R]; field_simp [hσ_pos.ne']
    have hlam_eq : (2 * ((n : ℝ) * ((m : ℝ) + 1) / (2 * σ ^ 2))) * (4 * δ / lam) = 1 / 5 := by
      rw [← mul_div_assoc, hR_eq]; dsimp only [lam]; field_simp [hR_pos.ne']; ring
    have hident : (2 * ((n : ℝ) * ((m : ℝ) + 1) / (2 * σ ^ 2))) * K =
        (√(π / 2) + 2 + 16 * δ) * (4 * R) +
          (1 / 5 : ℝ) * ((lam + 16 * δ) / √(2 * π) + 2 * Θ) := by
      dsimp only [K]; rw [← hR_eq, ← hlam_eq]; ring
    exact hstein.trans (hsum_step.trans_eq hident)
  have hΘ_ineq : Θ ≤ lam / √(2 * π) + ((√(π / 2) + 2 + 16 * δ) * (4 * R) +
      (1 / 5 : ℝ) * ((lam + 16 * δ) / √(2 * π) + 2 * Θ)) :=
    csSup_le (Set.range_nonempty _) fun _ hb ↦ by
      rcases hb with ⟨w, rfl⟩
      exact abs_measureReal_sub_cdf_le_of_smoothInd hW_meas hlam_pos hsmooth_eval w
  have hpi_lo : 2.5 < √(2 * π) := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d2])
  have hpi_hi : √(π / 2) < 1.3 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hnum1 : lam / √(2 * π) ≤ 8 * R :=
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi_lo.le).trans_eq
      (by dsimp [lam]; ring)
  have hnum2 : (√(π / 2) + 2 + 16 * δ) * (4 * R) ≤ (13.2 + 32 / 45) * R :=
    (mul_le_mul_of_nonneg_right (by linarith : √(π / 2) + 2 + 16 * δ ≤ 1.3 + 2 + 16 * (1 / 90))
      (by positivity)).trans_eq (by ring)
  have h3_le : (lam + 16 * δ) / √(2 * π) ≤ (28 * R) / 2.5 :=
    div_le_div₀ (by positivity) (by dsimp [lam]; linarith) (by norm_num) hpi_lo.le
  have hnum3 : (1 / 5 : ℝ) * ((lam + 16 * δ) / √(2 * π)) ≤ (56 / 25) * R :=
    (mul_le_mul_of_nonneg_left h3_le (by positivity)).trans_eq (by ring)
  rw [mul_add (1 / 5 : ℝ)] at hΘ_ineq; linarith

/-- **Quantitative Stein Berry–Esseen theorem for `m`-dependent bounded sums (pointwise)**:
for `m`-dependent a.e. measurable random variables `X : Fin n → Ω → ℝ` taking values a.e. in
`[a i, a i + B]` (`0 < B`) with positive sum standard deviation `σ = √Var[∑ i, X i; P] > 0`, every
`w : ℝ` satisfies
`|P.real {ω | (∑ i, (X i ω - ∫ ω', X i ω' ∂P)) / σ ≤ w} - Φ(w)| ≤
45 * n * (m + 1) ^ 2 * B ^ 3 / σ ^ 3`. -/
theorem IsMDependent.abs_measureReal_sum_sub_div_le_cdf_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hdep : IsMDependent P m X) (a : Fin n → ℝ) {B : ℝ} (hB : 0 < B)
    (hbnd : ∀ i, ∀ᵐ ω ∂P, a i ≤ X i ω ∧ X i ω ≤ a i + B)
    (hσ : 0 < √Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) (w : ℝ) :
    |P.real {ω | (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) /
        √Var[fun ω' ↦ ∑ i : Fin n, X i ω'; P] ≤ w} - cdf (gaussianReal 0 1) w| ≤
      45 * ((n : ℝ) * ((m : ℝ) + 1) ^ 2 * B ^ 3 /
        (√Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) ^ 3) := by
  let X0 : Fin n → Ω → ℝ := fun i ↦ (hX_meas i).mk (X i)
  let X' : Fin n → Ω → ℝ := fun i ω ↦ min 1 (max 0 ((X0 i ω - a i) / B))
  have hX'_meas (i : Fin n) : Measurable (X' i) := measurable_const.min
    (measurable_const.max (((hX_meas i).measurable_mk.sub_const _).div_const B))
  have hX'_bnd (i : Fin n) (ω : Ω) : 0 ≤ X' i ω ∧ X' i ω ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hX'_ae (i : Fin n) : X' i =ᵐ[P] fun ω ↦ (X i ω - a i) / B := by
    filter_upwards [(hX_meas i).ae_eq_mk, hbnd i] with ω hmk hb
    dsimp only [X', X0]
    have h0 : 0 ≤ ((hX_meas i).mk (X i) ω - a i) / B := by
      rw [← hmk]; exact div_nonneg (by linarith [hb.1]) hB.le
    have h1 : ((hX_meas i).mk (X i) ω - a i) / B ≤ 1 := by
      rw [← hmk]; exact (div_le_one hB).mpr (by linarith [hb.2])
    rw [max_eq_right h0, min_eq_right h1, ← hmk]
  have hX'_dep : IsMDependent P m X' := (hdep.congr fun i ↦ (hX_meas i).ae_eq_mk).comp
    (f := fun i x ↦ min 1 (max 0 ((x - a i) / B))) (fun _ ↦ by fun_prop)
  have hX_ae (i : Fin n) : X i =ᵐ[P] fun ω ↦ a i + B * X' i ω :=
    (hX'_ae i).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; field_simp [hB.ne']; ring
  have hmean_eq (i : Fin n) : ∫ ω', X i ω' ∂P = a i + B * ∫ ω', X' i ω' ∂P := by
    have hX'_int : Integrable (X' i) P := integrable_of_abs_le P (hX'_meas i) (C := 1)
      fun ω ↦ by rw [abs_of_nonneg (hX'_bnd i ω).1]; exact (hX'_bnd i ω).2
    rw [integral_congr_ae (hX_ae i), integral_add (integrable_const (a i))
        (hX'_int.const_mul B), integral_const, probReal_univ, one_smul, integral_const_mul]
  have hsum_ae : (fun ω ↦ ∑ i : Fin n, X i ω) =ᵐ[P]
      fun ω ↦ (∑ i : Fin n, a i) + B * ∑ i : Fin n, X' i ω :=
    (ae_all_iff.mpr hX_ae).mono fun ω hω ↦ by simp only [hω, Finset.sum_add_distrib, Finset.mul_sum]
  have hvar_eq :
      Var[fun ω ↦ ∑ i : Fin n, X i ω; P] = B ^ 2 * Var[fun ω ↦ ∑ i : Fin n, X' i ω; P] := by
    have hsum'_meas : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin n, X' i ω) P :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hX'_meas i).aestronglyMeasurable
    rw [variance_congr hsum_ae, variance_const_add (hsum'_meas.const_mul B) _, variance_const_mul]
  have hσ_eq :
      √Var[fun ω ↦ ∑ i : Fin n, X i ω; P] = B * √Var[fun ω ↦ ∑ i : Fin n, X' i ω; P] := by
    rw [hvar_eq, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le]
  have hσ' : 0 < √Var[fun ω ↦ ∑ i : Fin n, X' i ω; P] := by nlinarith [hσ_eq]
  have hnorm_ae :
      (fun ω ↦ (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) /
          √Var[fun ω' ↦ ∑ i : Fin n, X i ω'; P]) =ᵐ[P]
        fun ω ↦ (∑ i : Fin n, (X' i ω - ∫ ω', X' i ω' ∂P)) /
          √Var[fun ω' ↦ ∑ i : Fin n, X' i ω'; P] := by
    filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
    have hnum : ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P) =
        B * ∑ i : Fin n, (X' i ω - ∫ ω', X' i ω' ∂P) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hω i, hmean_eq i]; ring
    rw [hnum, hσ_eq]; field_simp [hB.ne', hσ'.ne']
  have hset_ae :
      ({ω | (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) /
          √Var[fun ω' ↦ ∑ i : Fin n, X i ω'; P] ≤ w} : Set Ω) =ᵐ[P]
        {ω | (∑ i : Fin n, (X' i ω - ∫ ω', X' i ω' ∂P)) /
          √Var[fun ω' ↦ ∑ i : Fin n, X' i ω'; P] ≤ w} :=
    hnorm_ae.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  have hpt := (le_csSup (bddAbove_abs_measureReal_sub_cdf P fun ω ↦
      (∑ i : Fin n, (X' i ω - ∫ ω', X' i ω' ∂P)) / √Var[fun ω' ↦ ∑ i : Fin n, X' i ω'; P])
    ⟨w, rfl⟩).trans (sSup_abs_measureReal_sum_sub_div_le_cdf_gaussianReal_unit hX'_meas hX'_dep
    hX'_bnd hσ')
  rw [measureReal_congr hset_ae]; refine hpt.trans_eq ?_; rw [hσ_eq, mul_pow]
  field_simp [hB.ne', hσ'.ne']

/-- **Quantitative Stein Berry–Esseen theorem for `m`-dependent bounded sums (Kolmogorov `sSup`)**:
under the hypotheses of
`ProbabilityTheory.IsMDependent.abs_measureReal_sum_sub_div_le_cdf_gaussianReal`,
the supremum Kolmogorov distance between the standardized sum and `gaussianReal 0 1` is at most
`45 * ((n : ℝ) * ((m : ℝ) + 1) ^ 2 * B ^ 3 / (√Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) ^ 3)`. -/
theorem IsMDependent.sSup_abs_measureReal_sum_sub_div_le_cdf_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hdep : IsMDependent P m X) (a : Fin n → ℝ) {B : ℝ} (hB : 0 < B)
    (hbnd : ∀ i, ∀ᵐ ω ∂P, a i ≤ X i ω ∧ X i ω ≤ a i + B)
    (hσ : 0 < √Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) :
    sSup (Set.range fun w : ℝ ↦
      |P.real {ω | (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) /
        √Var[fun ω' ↦ ∑ i : Fin n, X i ω'; P] ≤ w} - cdf (gaussianReal 0 1) w|) ≤
      45 * ((n : ℝ) * ((m : ℝ) + 1) ^ 2 * B ^ 3 /
        (√Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) ^ 3) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨w, rfl⟩
    exact hdep.abs_measureReal_sum_sub_div_le_cdf_gaussianReal hX_meas a hB hbnd hσ w

end SteinBerryEsseen

/-! ### 3. Nontrivial Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by rw [fairBoolMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩

private lemma fairBoolMeasure_true : fairBoolMeasure {true} = (1 / 2 : ℝ≥0∞) := by
  rw [fairBoolMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true)]; simp

private lemma integral_bool_ind_fairBoolMeasure :
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂fairBoolMeasure = 1 / 2 := by
  have hP := isProbabilityMeasure_fairBoolMeasure
  have hi (x : Bool) : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac x) := (Integrable.of_finite).smul_measure (by norm_num)
  rw [fairBoolMeasure, integral_add_measure (hi true) (hi false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; norm_num

private lemma variance_bool_ind_fairBoolMeasure :
    Var[fun b : Bool ↦ if b then (1 : ℝ) else 0; fairBoolMeasure] = 1 / 4 := by
  have hP := isProbabilityMeasure_fairBoolMeasure
  have hi (x : Bool) : Integrable (fun b : Bool ↦ ((if b then (1 : ℝ) else 0) - 1 / 2) ^ 2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac x) := (Integrable.of_finite).smul_measure (by norm_num)
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
    integral_bool_ind_fairBoolMeasure, fairBoolMeasure, integral_add_measure (hi true) (hi false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; norm_num

/-- **Positive nontrivial witness (`m = 0`, independent fair Bernoulli sum)**: for every `n ≥ 1`,
on `Fin n → Bool` with independent fair Bernoulli coordinates, the indicator projections
`X i ω = if ω i then 1 else 0` satisfy `IsMDependent P 0 X`, have variance `n / 4`, and obey
the quantitative `O(n ^ (-1/2))` Stein Berry–Esseen bound `≤ 360 / √n`. -/
theorem exists_stein_mDependent_zero_bernoulli_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ IsMDependent P 0 X ∧ (∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) ∧
      Var[fun ω ↦ ∑ i : Fin n, X i ω; P] = (n : ℝ) / 4 ∧
      sSup (Set.range fun w : ℝ ↦
        |P.real {ω | (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) /
          √Var[fun ω' ↦ ∑ i : Fin n, X i ω'; P] ≤ w} - cdf (gaussianReal 0 1) w|) ≤
        360 / √(n : ℝ) := by
  have hP_fair := isProbabilityMeasure_fairBoolMeasure
  let P : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ fairBoolMeasure
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : Fin n → (Fin n → Bool) → ℝ := fun i ω ↦ φ (ω i)
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hX_meas (i : Fin n) : Measurable (X i) := hφ_meas.comp (measurable_pi_apply i)
  have hind : iIndepFun X P := (iIndepFun_pi (μ := fun _ : Fin n ↦ fairBoolMeasure)
    (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ φ) fun _ ↦ hφ_meas
  have hmdep : IsMDependent P 0 X := IsMDependent.of_iIndepFun hind fun i ↦ (hX_meas i).aemeasurable
  have hbnd (i : Fin n) (ω : Fin n → Bool) : 0 ≤ X i ω ∧ X i ω ≤ 1 := by
    change 0 ≤ φ (ω i) ∧ φ (ω i) ≤ 1; cases ω i <;> simp [φ]
  have hmem (i : Fin n) : MemLp (X i) 2 P := memLp_two_of_ae_Icc (a := 0) (B := 1)
    (hX_meas i).aemeasurable (ae_of_all _ fun ω ↦ by simpa using hbnd i ω)
  have hvar_i (i : Fin n) : Var[X i; P] = 1 / 4 := by
    change Var[fun ω : Fin n → Bool ↦ φ (ω i); P] = 1 / 4
    rw [(measurePreserving_eval (fun _ : Fin n ↦ fairBoolMeasure) i).variance_fun_comp
      hφ_meas.aemeasurable]; exact variance_bool_ind_fairBoolMeasure
  have hvar_sum : Var[fun ω ↦ ∑ i : Fin n, X i ω; P] = (n : ℝ) / 4 := by
    rw [show (fun ω ↦ ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i from funext fun _ ↦ by simp,
      IndepFun.variance_sum (fun i _ ↦ hmem i) (fun i _ j _ hij ↦ hind.indepFun hij)]
    simp_rw [hvar_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < √Var[fun ω ↦ ∑ i : Fin n, X i ω; P] := by rw [hvar_sum]; positivity
  have hnt : Nontrivial (Fin n → Bool) := ⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩; simp at h0⟩⟩
  have hbe := hmdep.sSup_abs_measureReal_sum_sub_div_le_cdf_gaussianReal
    (fun i ↦ (hX_meas i).aemeasurable) (fun _ ↦ 0) zero_lt_one
    (fun i ↦ ae_of_all _ fun ω ↦ by simpa using hbnd i ω) hσ_pos
  have hrhs : 45 * ((n : ℝ) * (((0 : ℕ) : ℝ) + 1) ^ 2 * 1 ^ 3 /
      (√Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) ^ 3) = 360 / √(n : ℝ) := by
    rw [hvar_sum, Real.sqrt_div hn_pos.le, show √(4 : ℝ) = √(2 ^ 2) by norm_num,
      Real.sqrt_sq zero_le_two, div_pow, show (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) by
        rw [pow_succ, Real.sq_sqrt hn_pos.le]]
    simp only [Nat.cast_zero]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']; norm_num
  exact ⟨Fin n → Bool, inferInstance, hnt, P, inferInstance, X, hX_meas, hmdep, hbnd, hvar_sum,
    hbe.trans_eq hrhs⟩

private lemma isMDependent_one_movingSum (m : ℕ) :
    let P : Measure (Fin (m + 1) → Bool) := Measure.pi fun _ ↦ fairBoolMeasure
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    let X : Fin (m + 1) → (Fin (m + 1) → Bool) → ℝ := fun i ω ↦
      φ (ω i) + if h : i.1 + 1 < m + 1 then φ (ω ⟨i.1 + 1, h⟩) else 0
    IsMDependent P 1 X := by
  classical
  have hP_fair := isProbabilityMeasure_fairBoolMeasure
  intro P φ X
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hind_coord : iIndepFun (fun (i : Fin (m + 1)) (ω : Fin (m + 1) → Bool) ↦ ω i) P :=
    iIndepFun_pi (μ := fun _ : Fin (m + 1) ↦ fairBoolMeasure) (X := fun _ b ↦ b)
      fun _ ↦ measurable_id.aemeasurable
  refine isMDependent_iff.mpr fun A B hsep ↦ ?_
  let supp (S : Finset (Fin (m + 1))) : Finset (Fin (m + 1)) :=
    S.biUnion fun i ↦ if h : i.1 + 1 < m + 1 then
      ({i, (⟨i.1 + 1, h⟩ : Fin (m + 1))} : Finset (Fin (m + 1))) else {i}
  have hdisj : Disjoint (supp A) (supp B) := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    rcases Finset.mem_biUnion.mp hkA with ⟨a, ha, hka⟩
    rcases Finset.mem_biUnion.mp hkB with ⟨b, hb, hkb⟩
    have hab := hsep a ha b hb
    have h_bnd (i : Fin (m + 1)) (hk : k ∈ if h : i.1 + 1 < m + 1 then
        ({i, (⟨i.1 + 1, h⟩ : Fin (m + 1))} : Finset (Fin (m + 1))) else {i}) :
        i.1 ≤ k.1 ∧ k.1 ≤ i.1 + 1 := by
      split_ifs at hk
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact ⟨le_rfl, Nat.le_succ _⟩
        · rw [Finset.mem_singleton.mp hk']; exact ⟨Nat.le_succ _, le_rfl⟩
      · rw [Finset.mem_singleton.mp hk]; exact ⟨le_rfl, Nat.le_succ _⟩
    have ha_bnd := h_bnd a hka; have hb_bnd := h_bnd b hkb; omega
  let fA : (supp A → Bool) → (A → ℝ) := fun g a ↦
    φ (g ⟨a.1, Finset.mem_biUnion.mpr ⟨a.1, a.2, by split_ifs <;> simp⟩⟩) +
      if ha' : a.1.1 + 1 < m + 1 then
        φ (g ⟨⟨a.1.1 + 1, ha'⟩, Finset.mem_biUnion.mpr ⟨a.1, a.2, by simp [ha']⟩⟩) else 0
  let fB : (supp B → Bool) → (B → ℝ) := fun g b ↦
    φ (g ⟨b.1, Finset.mem_biUnion.mpr ⟨b.1, b.2, by split_ifs <;> simp⟩⟩) +
      if hb' : b.1.1 + 1 < m + 1 then
        φ (g ⟨⟨b.1.1 + 1, hb'⟩, Finset.mem_biUnion.mpr ⟨b.1, b.2, by simp [hb']⟩⟩) else 0
  have hfA : Measurable fA := Measurable.of_eval fun a ↦ by
    dsimp only [fA]; split_ifs
    · exact (hφ_meas.comp (measurable_pi_apply _)).add (hφ_meas.comp (measurable_pi_apply _))
    · exact (hφ_meas.comp (measurable_pi_apply _)).add measurable_const
  have hfB : Measurable fB := Measurable.of_eval fun b ↦ by
    dsimp only [fB]; split_ifs
    · exact (hφ_meas.comp (measurable_pi_apply _)).add (hφ_meas.comp (measurable_pi_apply _))
    · exact (hφ_meas.comp (measurable_pi_apply _)).add measurable_const
  exact ((hind_coord.indepFun_finset₀ (supp A) (supp B) hdisj fun i ↦
    (measurable_pi_apply i).aemeasurable).comp hfA hfB).congr (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ rfl)

/-- **Positive nontrivial witness (`m = 1`, `1`-dependent moving Bernoulli sum)**: for every
`n ≥ 2`, on `Fin n → Bool` with independent fair Bernoulli coordinates and
`R i ω = if ω i then 1 else 0`, the moving sum
`X i ω = R i ω + (if i + 1 < n then R (i + 1) ω else 0)` satisfies `IsMDependent P 1 X`,
fails `IsMDependent P 0 X`, has variance `n - 3 / 4`, and obeys the quantitative `O(n ^ (-1/2))`
Stein Berry–Esseen bound. -/
theorem exists_stein_mDependent_one_movingSum_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ IsMDependent P 1 X ∧ ¬ IsMDependent P 0 X ∧
      (∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 2) ∧
      Var[fun ω ↦ ∑ i : Fin n, X i ω; P] = (n : ℝ) - 3 / 4 ∧
      sSup (Set.range fun w : ℝ ↦
        |P.real {ω | (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) /
          √Var[fun ω' ↦ ∑ i : Fin n, X i ω'; P] ≤ w} - cdf (gaussianReal 0 1) w|) ≤
        1440 * (n : ℝ) / (√((n : ℝ) - 3 / 4)) ^ 3 := by
  classical
  have hP_fair := isProbabilityMeasure_fairBoolMeasure
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let P : Measure (Fin (m + 1) → Bool) := Measure.pi fun _ : Fin (m + 1) ↦ fairBoolMeasure
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let R : Fin (m + 1) → (Fin (m + 1) → Bool) → ℝ := fun i ω ↦ φ (ω i)
  let X : Fin (m + 1) → (Fin (m + 1) → Bool) → ℝ := fun i ω ↦
    R i ω + if h : i.1 + 1 < m + 1 then R ⟨i.1 + 1, h⟩ ω else 0
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hR_meas (i : Fin (m + 1)) : Measurable (R i) := hφ_meas.comp (measurable_pi_apply i)
  have hX_meas (i : Fin (m + 1)) : Measurable (X i) := by
    dsimp only [X]; split_ifs
    · exact (hR_meas i).add (hR_meas _)
    · exact (hR_meas i).add measurable_const
  have hind_R : iIndepFun R P :=
    (iIndepFun_pi (μ := fun _ : Fin (m + 1) ↦ fairBoolMeasure) (X := fun _ b ↦ b)
      fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ φ) fun _ ↦ hφ_meas
  have hdep1 : IsMDependent P 1 X := isMDependent_one_movingSum m
  have hbnd_R (i : Fin (m + 1)) (ω : Fin (m + 1) → Bool) : 0 ≤ R i ω ∧ R i ω ≤ 1 := by
    change 0 ≤ φ (ω i) ∧ φ (ω i) ≤ 1; cases ω i <;> simp [φ]
  have hbnd (i : Fin (m + 1)) (ω : Fin (m + 1) → Bool) : 0 ≤ X i ω ∧ X i ω ≤ 2 := by
    dsimp only [X]; split_ifs with h
    · exact ⟨by linarith [(hbnd_R i ω).1, (hbnd_R ⟨i.1 + 1, h⟩ ω).1],
        by linarith [(hbnd_R i ω).2, (hbnd_R ⟨i.1 + 1, h⟩ ω).2]⟩
    · exact ⟨by linarith [(hbnd_R i ω).1], by linarith [(hbnd_R i ω).2]⟩
  have hmem_R (i : Fin (m + 1)) : MemLp (R i) 2 P := memLp_two_of_ae_Icc (a := 0) (B := 1)
    (hR_meas i).aemeasurable (ae_of_all _ fun ω ↦ by simpa using hbnd_R i ω)
  have hvar_R (i : Fin (m + 1)) : Var[R i; P] = 1 / 4 := by
    change Var[fun ω : Fin (m + 1) → Bool ↦ φ (ω i); P] = 1 / 4
    rw [(measurePreserving_eval _ i).variance_fun_comp hφ_meas.aemeasurable]
    exact variance_bool_ind_fairBoolMeasure
  have hnot0 : ¬ IsMDependent P 0 X := fun h0 ↦ by
    let i0 : Fin (m + 1) := ⟨0, by omega⟩; let i1 : Fin (m + 1) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
    have hmemX (i : Fin (m + 1)) : MemLp (X i) 2 P := memLp_two_of_ae_Icc (a := 0) (B := 2)
      (hX_meas i).aemeasurable (ae_of_all _ fun ω ↦ by simpa using hbnd i ω)
    have hcov0 : cov[X i0, X i1; P] = 0 :=
      (h0.indepFun (by simp [i0, i1])).covariance_eq_zero (hmemX i0) (hmemX i1)
    have hX0_eq : X i0 = R i0 + R i1 := by
      ext ω; dsimp only [X, i0, i1, Pi.add_apply]; simp [show (0 : ℕ) + 1 < m + 1 by omega]
    have hX1_eq : cov[X i0, X i1; P] = 1 / 4 := by
      rw [hX0_eq, covariance_add_left (hmem_R i0) (hmem_R i1) (hmemX i1)]
      by_cases hm2 : 2 < m + 1
      · have hX1_val : X i1 = R i1 + R ⟨2, hm2⟩ := by
          ext ω; dsimp only [X, i1, Pi.add_apply]; simp [hm2]
        rw [hX1_val, covariance_add_right (hmem_R i0) (hmem_R i1) (hmem_R ⟨2, hm2⟩),
          covariance_add_right (hmem_R i1) (hmem_R i1) (hmem_R ⟨2, hm2⟩),
          (hind_R.indepFun hi01).covariance_eq_zero (hmem_R i0) (hmem_R i1),
          (hind_R.indepFun (by simp [Fin.ext_iff, i0] : i0 ≠ ⟨2, hm2⟩)).covariance_eq_zero
            (hmem_R i0) (hmem_R ⟨2, hm2⟩), covariance_self (hR_meas i1).aemeasurable,
          (hind_R.indepFun (by simp [Fin.ext_iff, i1] : i1 ≠ ⟨2, hm2⟩)).covariance_eq_zero
            (hmem_R i1) (hmem_R ⟨2, hm2⟩), hvar_R i1]; norm_num
      · have hX1_val : X i1 = R i1 := by ext ω; dsimp only [X, i1]; simp [hm2]
        rw [hX1_val, (hind_R.indepFun hi01).covariance_eq_zero (hmem_R i0) (hmem_R i1),
          covariance_self (hR_meas i1).aemeasurable, hvar_R i1]; norm_num
    linarith
  have hnt : Nontrivial (Fin (m + 1) → Bool) := ⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by
    simpa using congrFun h ⟨0, by omega⟩⟩⟩
  let c (k : Fin (m + 1)) : ℝ := if k.1 = 0 then 1 else 2
  have hsum_rew (ω : Fin (m + 1) → Bool) :
      ∑ i : Fin (m + 1), X i ω = ∑ k : Fin (m + 1), c k * R k ω := by
    have h1 : (∑ i : Fin (m + 1), (if h : i.1 + 1 < m + 1 then R ⟨i.1 + 1, h⟩ ω else 0)) =
        ∑ i : Fin m, R i.succ ω := by
      rw [Fin.sum_univ_castSucc, Fin.val_last,
        dite_eq_right (fun h ↦ (lt_irrefl (m + 1) h).elim), add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_castSucc]; split_ifs with h <;> [rfl; omega]
    have h2 : (∑ k : Fin (m + 1), (if k.1 = 0 then (0 : ℝ) else R k ω)) =
        ∑ k : Fin m, R k.succ ω := by rw [Fin.sum_univ_succ]; simp
    dsimp only [X]; rw [Finset.sum_add_distrib, h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]; by_cases hk : k.1 = 0 <;> simp [hk]; ring
  have hvar_sum : Var[fun ω ↦ ∑ i : Fin (m + 1), X i ω; P] = ((m + 1 : ℕ) : ℝ) - 3 / 4 := by
    have hfun : (fun ω ↦ ∑ i : Fin (m + 1), X i ω) = ∑ k : Fin (m + 1), (fun ω ↦ c k * R k ω) :=
      funext fun ω ↦ by rw [Finset.sum_apply]; exact hsum_rew ω
    rw [hfun, IndepFun.variance_sum (fun k _ ↦ (hmem_R k).const_mul (c k))
      (fun i _ j _ hij ↦ (hind_R.indepFun hij).comp (measurable_const_mul _)
        (measurable_const_mul _))]
    simp_rw [variance_const_mul, hvar_R]; rw [Fin.sum_univ_succ]
    simp only [c, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, one_pow, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]; ring
  have hσ_pos : 0 < √Var[fun ω ↦ ∑ i : Fin (m + 1), X i ω; P] := by
    rw [hvar_sum]; refine Real.sqrt_pos.mpr ?_
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega); push_cast; linarith
  have hbe := hdep1.sSup_abs_measureReal_sum_sub_div_le_cdf_gaussianReal
    (fun i ↦ (hX_meas i).aemeasurable) (fun _ ↦ 0) (by norm_num : (0 : ℝ) < 2)
    (fun i ↦ ae_of_all _ fun ω ↦ by simpa using hbnd i ω) hσ_pos
  have hrhs : 45 * (((m + 1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 3 /
      (√Var[fun ω ↦ ∑ i : Fin (m + 1), X i ω; P]) ^ 3) =
      1440 * ((m + 1 : ℕ) : ℝ) / (√(((m + 1 : ℕ) : ℝ) - 3 / 4)) ^ 3 := by
    rw [hvar_sum]; simp only [Nat.cast_one]; ring
  exact ⟨Fin (m + 1) → Bool, inferInstance, hnt, P, inferInstance, X, hX_meas, hdep1, hnot0,
    hbnd, hvar_sum, hbe.trans_eq hrhs⟩

/-- **Sharpness counterexample (zero variance)**: constant random variables `X i ≡ 0` on
`(Bool, fairBoolMeasure)` are `0`-dependent and `[0, 1]`-bounded yet have `Var[∑ X i; P] = 0`,
and the conclusion of
`ProbabilityTheory.IsMDependent.sSup_abs_measureReal_sum_sub_div_le_cdf_gaussianReal` fails strictly
(`1 / 2 ≤ 0` fails). -/
theorem exists_stein_mDependent_zero_variance_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin 1 → Ω → ℝ),
      IsMDependent P 0 X ∧ (∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) ∧
      Var[fun ω ↦ ∑ i : Fin 1, X i ω; P] = 0 ∧
      ¬ (sSup (Set.range fun w : ℝ ↦
          |P.real {ω | (∑ i : Fin 1, (X i ω - ∫ ω', X i ω' ∂P)) /
            √Var[fun ω' ↦ ∑ i : Fin 1, X i ω'; P] ≤ w} - cdf (gaussianReal 0 1) w|) ≤
        45 * ((1 : ℝ) * ((0 : ℝ) + 1) ^ 2 * (1 : ℝ) ^ 3 /
          (√Var[fun ω ↦ ∑ i : Fin 1, X i ω; P]) ^ 3)) := by
  have hP_fair := isProbabilityMeasure_fairBoolMeasure
  let P : Measure Bool := fairBoolMeasure; let X : Fin 1 → Bool → ℝ := fun _ _ ↦ 0
  have hmdep : IsMDependent P 0 X :=
    isMDependent_iff.mpr fun A _ _ ↦ indepFun_const_left (fun _ : A ↦ (0 : ℝ)) _
  have hvar0 : Var[fun ω ↦ ∑ i : Fin 1, X i ω; P] = 0 := by
    rw [show (fun ω : Bool ↦ ∑ i : Fin 1, X i ω) = 0 from funext fun _ ↦ by simp [X],
      variance_zero]
  refine ⟨Bool, inferInstance, inferInstance, P, inferInstance, X, hmdep,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, hvar0, fun hle ↦ ?_⟩
  have h0 := (le_csSup (bddAbove_abs_measureReal_sub_cdf P fun ω ↦
      (∑ i : Fin 1, (X i ω - ∫ ω', X i ω' ∂P)) / √Var[fun ω' ↦ ∑ i : Fin 1, X i ω'; P])
    ⟨(0 : ℝ), rfl⟩).trans hle
  have huniv : {ω : Bool | (∑ i : Fin 1, (X i ω - ∫ ω', X i ω' ∂P)) /
      √Var[fun ω' ↦ ∑ i : Fin 1, X i ω'; P] ≤ 0} = Set.univ := by ext ω; simp [X]
  dsimp only at h0
  rw [huniv, probReal_univ, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
    hvar0, Real.sqrt_zero, zero_pow three_ne_zero, div_zero, mul_zero] at h0; norm_num at h0

/-- **Sharpness counterexample (failure of `IsMDependent`)**: for every `m : ℕ`, there exists
`n ≥ 2` and bounded random variables `X : Fin n → Bool → ℝ` (`0 ≤ X i ≤ 1`, identical fair
Bernoulli copies `X i = X 0`) with positive standard deviation `σ = n / 2 > 0` such that
`¬ IsMDependent P m X` and the Berry–Esseen inequality fails strictly. -/
theorem exists_stein_mDependent_identical_counterexample (m : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (n : ℕ) (_ : 2 ≤ n) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ ¬ IsMDependent P m X ∧ (∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) ∧
      0 < √Var[fun ω ↦ ∑ i : Fin n, X i ω; P] ∧
      ¬ (sSup (Set.range fun w : ℝ ↦
          |P.real {ω | (∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) /
            √Var[fun ω' ↦ ∑ i : Fin n, X i ω'; P] ≤ w} - cdf (gaussianReal 0 1) w|) ≤
        45 * ((n : ℝ) * ((m : ℝ) + 1) ^ 2 * (1 : ℝ) ^ 3 /
          (√Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) ^ 3)) := by
  have hP_fair := isProbabilityMeasure_fairBoolMeasure; let P : Measure Bool := fairBoolMeasure
  let δ₀ : ℝ := 1 - cdf (gaussianReal 0 1) 1
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (360 * ((m : ℝ) + 1) ^ 2 / δ₀ + (m : ℝ) + 2)
  have hn2 : 2 ≤ n := Nat.succ_le_of_lt (Nat.cast_lt.mp (by
    have : (0 : ℝ) ≤ 360 * ((m : ℝ) + 1) ^ 2 / δ₀ + (m : ℝ) := by positivity
    push_cast; linarith : ((1 : ℕ) : ℝ) < (n : ℝ)))
  have hmn : m + 1 < n := Nat.cast_lt.mp (by
    have : (0 : ℝ) ≤ 360 * ((m : ℝ) + 1) ^ 2 / δ₀ := by positivity
    push_cast; linarith : ((m + 1 : ℕ) : ℝ) < (n : ℝ))
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0; let X : Fin n → Bool → ℝ := fun _ b ↦ φ b
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hnot_dep : ¬ IsMDependent P m X := fun hdep ↦ by
    let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨m + 1, hmn⟩
    have hsep : m < ((i0 : ℤ) - (i1 : ℤ)).natAbs := by simp [i0, i1]; omega
    have hmul := (hdep.indepFun hsep).measure_inter_preimage_eq_mul
      ({1} : Set ℝ) ({1} : Set ℝ) (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hpre (k : Fin n) : X k ⁻¹' ({1} : Set ℝ) = {true} := by ext b; cases b <;> simp [X, φ]
    rw [hpre i0, Set.inter_self, fairBoolMeasure_true] at hmul
    have hreal := congrArg ENNReal.toReal hmul; norm_num at hreal
  have hvar_sum : Var[fun b ↦ ∑ i : Fin n, X i b; P] = ((n : ℝ) / 2) ^ 2 := by
    rw [show (fun b ↦ ∑ i : Fin n, X i b) = fun b ↦ (n : ℝ) * φ b from funext fun b ↦ by
        simp [X, Finset.sum_const, nsmul_eq_mul], variance_const_mul,
      variance_bool_ind_fairBoolMeasure]; ring
  have hσ_eq : √Var[fun b ↦ ∑ i : Fin n, X i b; P] = (n : ℝ) / 2 := by
    rw [hvar_sum, Real.sqrt_sq (by positivity)]
  have hσ_pos : 0 < √Var[fun b ↦ ∑ i : Fin n, X i b; P] := by rw [hσ_eq]; positivity
  refine ⟨Bool, inferInstance, inferInstance, P, inferInstance, n, hn2, X, fun _ ↦ hφ_meas,
    hnot_dep, (fun _ b ↦ by cases b <;> simp [X, φ]), hσ_pos, fun hle ↦ ?_⟩
  have h1 := (le_csSup (bddAbove_abs_measureReal_sub_cdf P fun b ↦
      (∑ i : Fin n, (X i b - ∫ b', X i b' ∂P)) / √Var[fun b' ↦ ∑ i : Fin n, X i b'; P])
    ⟨(1 : ℝ), rfl⟩).trans hle
  have huniv : {b | (∑ i : Fin n, (X i b - ∫ b', X i b' ∂P)) /
      √Var[fun b' ↦ ∑ i : Fin n, X i b'; P] ≤ 1} = Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hmean : ∀ i : Fin n, ∫ b', X i b' ∂P = 1 / 2 := fun _ ↦ integral_bool_ind_fairBoolMeasure
    rw [hσ_eq]; simp_rw [hmean, X, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [show (n : ℝ) * (φ b - 1 / 2) / ((n : ℝ) / 2) = 2 * φ b - 1 by field_simp [hn_ne]]
    cases b <;> norm_num [φ]
  dsimp only at h1; rw [huniv, probReal_univ] at h1
  have hrhs_eq : 45 * ((n : ℝ) * ((m : ℝ) + 1) ^ 2 * (1 : ℝ) ^ 3 /
      (√Var[fun ω ↦ ∑ i : Fin n, X i ω; P]) ^ 3) = 360 * ((m : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hσ_eq]; field_simp [hn_ne]; norm_num
  rw [hrhs_eq] at h1
  have hnsq : 360 * ((m : ℝ) + 1) ^ 2 / δ₀ < (n : ℝ) ^ 2 := by
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_lt : 360 * ((m : ℝ) + 1) ^ 2 / δ₀ < (n : ℝ) := by linarith
    nlinarith
  have hlt : 360 * ((m : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 < δ₀ := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hδ₀_pos] at hnsq; linarith
  linarith [le_abs_self (1 - cdf (gaussianReal 0 1) 1)]

end Witnesses
end ProbabilityTheory
