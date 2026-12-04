module

public import PaperLib.Statistics.HighDimensional.LugosiMendelsonCenter
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Lugosi–Mendelson Sub-Gaussian High-Dimensional Mean Estimator

The sample-only Lugosi–Mendelson sub-Gaussian mean estimator
`ProbabilityTheory.subgaussianMeanEstimator` on `EuclideanSpace ℝ (Fin n)` under only a finite
second moment, its dimension-free sub-Gaussian rate theorem via Ginè–Zinn symmetrization,
Ledoux–Talagrand contraction, and McDiarmid's bounded-differences inequality, a one-sample
impossibility counterexample, and a two-dimensional standard-Gaussian witness.

## Main declarations

- `ProbabilityTheory.subgaussianMeanBucketCount`, `ProbabilityTheory.subgaussianMeanBuckets`,
  `ProbabilityTheory.subgaussianMeanEstimator`,
  `ProbabilityTheory.measurable_subgaussianMeanEstimator`: sample-only measurable estimator.
- `ProbabilityTheory.subgaussianMeanEstimator_rate`,
  `ProbabilityTheory.subgaussianMeanEstimator_rate_iIndepFun`: dimension-free estimation rate
  $100(\sqrt{\mathrm{tr}(\Sigma)/m} + \sqrt{\|\Sigma\|_{\mathrm{op}}\log(1/\delta)/m})$
  under `MemLp id 2 P`.
- `ProbabilityTheory.not_subgaussianMeanEstimator_one_sample`,
  `ProbabilityTheory.exists_delta_not_subgaussianMeanEstimator_one_sample`,
  `ProbabilityTheory.exists_subgaussianMeanEstimator_stdGaussian_witness`: one-sample impossibility
  and 2D standard-Gaussian positive witness.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace
  Matrix.Norms.L2Operator Topology

namespace ProbabilityTheory

private lemma nonempty_sphere_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩

private lemma orderStatistic_const_real {k : ℕ} (r : Fin k) (c : ℝ) :
    TauCeti.orderStatistic r (fun _ : Fin k ↦ c) = c := by
  rw [TauCeti.orderStatistic_def]

/-! ### Explicit Sub-Gaussian High-Dimensional Mean Estimator -/

section EstimatorDefinition

/-- Number of median-of-means buckets used by `ProbabilityTheory.subgaussianMeanEstimator` at
confidence level `δ`. -/
noncomputable def subgaussianMeanBucketCount (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (32 * Real.log (1 / δ)))

/-- Unfolding lemma for `ProbabilityTheory.subgaussianMeanBucketCount`. -/
lemma subgaussianMeanBucketCount_def (δ : ℝ) :
    subgaussianMeanBucketCount δ = max 1 (Nat.ceil (32 * Real.log (1 / δ))) := by
  rfl

/-- `ProbabilityTheory.subgaussianMeanBucketCount δ` is always at least `1`. -/
theorem one_le_subgaussianMeanBucketCount (δ : ℝ) : 1 ≤ subgaussianMeanBucketCount δ := by
  rw [subgaussianMeanBucketCount_def]
  exact le_max_left 1 _

/-- Partition the first `k * b` coordinates of a sample `x : Fin m → EuclideanSpace ℝ (Fin n)` into
`k` disjoint blocks of size `b` and return the `k` empirical block means. -/
noncomputable def subgaussianMeanBuckets {n m k b : ℕ} (hkb : k * b ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) : Fin k → EuclideanSpace ℝ (Fin n) :=
  fun j ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, x ⟨j.1 * b + i.1, by
    have hj : j.1 < k := j.2
    have hi : i.1 < b := i.2
    have hmul : (j.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj
    nlinarith⟩

/-- Unfolding lemma for `ProbabilityTheory.subgaussianMeanBuckets`. -/
lemma subgaussianMeanBuckets_def {n m k b : ℕ} (hkb : k * b ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    subgaussianMeanBuckets hkb x j = (b : ℝ)⁻¹ • ∑ i : Fin b, x ⟨j.1 * b + i.1, by
      have hj : j.1 < k := j.2
      have hi : i.1 < b := i.2
      have hmul : (j.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj
      nlinarith⟩ := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.subgaussianMeanBuckets`. -/
lemma subgaussianMeanBuckets_apply {n m k b : ℕ} (hkb : k * b ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    subgaussianMeanBuckets hkb x j = (b : ℝ)⁻¹ • ∑ i : Fin b, x ⟨j.1 * b + i.1, by
      have hj : j.1 < k := j.2
      have hi : i.1 < b := i.2
      have hmul : (j.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj
      nlinarith⟩ := by
  rfl

private lemma continuous_subgaussianMeanBuckets {n m k b : ℕ} (hkb : k * b ≤ m) :
    Continuous (subgaussianMeanBuckets (n := n) (m := m) (k := k) (b := b) hkb) := by
  refine continuous_pi fun j ↦ ?_
  have h : (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦ subgaussianMeanBuckets hkb x j) =
      fun x ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, x ⟨j.1 * b + i.1, by
        have hj : j.1 < k := j.2
        have hi : i.1 < b := i.2
        have hmul : (j.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj
        nlinarith⟩ :=
    funext fun x ↦ subgaussianMeanBuckets_def hkb x j
  rw [h]
  fun_prop

/-- **Lugosi–Mendelson sub-Gaussian high-dimensional mean estimator** on
`EuclideanSpace ℝ (Fin n)`.

Given sample size `m`, target failure probability `δ`, and samples
`x : Fin m → EuclideanSpace ℝ (Fin n)` (depending only on `(n, m, δ, x)`):
- returns `0` when `n = 0` or `m = 0`;
- returns the empirical sample mean when `1 / 2 < δ` or `m < subgaussianMeanBucketCount δ`;
- otherwise splits the first `k * ⌊m / k⌋` samples into `k = subgaussianMeanBucketCount δ`
  blocks of size `b = ⌊m / k⌋` and returns `ProbabilityTheory.lugosiMendelsonCenter`. -/
noncomputable def subgaussianMeanEstimator (n m : ℕ) (δ : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if hn : 1 ≤ n then
    if 1 ≤ m then
      if δ ≤ 1 / 2 then
        if subgaussianMeanBucketCount δ ≤ m then
          lugosiMendelsonCenter hn (one_le_subgaussianMeanBucketCount δ)
            (subgaussianMeanBuckets (Nat.mul_div_le m (subgaussianMeanBucketCount δ)) x)
        else
          (m : ℝ)⁻¹ • ∑ i : Fin m, x i
      else
        (m : ℝ)⁻¹ • ∑ i : Fin m, x i
    else
      0
  else
    0

/-- Unfolding lemma for `ProbabilityTheory.subgaussianMeanEstimator`. -/
lemma subgaussianMeanEstimator_def (n m : ℕ) (δ : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    subgaussianMeanEstimator n m δ x =
      if hn : 1 ≤ n then
        if 1 ≤ m then
          if δ ≤ 1 / 2 then
            if subgaussianMeanBucketCount δ ≤ m then
              lugosiMendelsonCenter hn (one_le_subgaussianMeanBucketCount δ)
                (subgaussianMeanBuckets (Nat.mul_div_le m (subgaussianMeanBucketCount δ)) x)
            else
              (m : ℝ)⁻¹ • ∑ i : Fin m, x i
          else
            (m : ℝ)⁻¹ • ∑ i : Fin m, x i
        else
          0
      else
        0 := by
  rfl

/-- Borel measurability of `ProbabilityTheory.subgaussianMeanEstimator` in the sample tuple. -/
theorem measurable_subgaussianMeanEstimator (n m : ℕ) (δ : ℝ) :
    Measurable (subgaussianMeanEstimator n m δ) := by
  have hcont_mean : Continuous (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦
      (m : ℝ)⁻¹ • ∑ i : Fin m, x i) := by fun_prop
  have hmean := hcont_mean.measurable
  rw [show subgaussianMeanEstimator n m δ = fun x ↦
      if hn : 1 ≤ n then if 1 ≤ m then if δ ≤ 1 / 2 then
        if subgaussianMeanBucketCount δ ≤ m then
          lugosiMendelsonCenter hn (one_le_subgaussianMeanBucketCount δ)
            (subgaussianMeanBuckets (Nat.mul_div_le m (subgaussianMeanBucketCount δ)) x)
        else (m : ℝ)⁻¹ • ∑ i : Fin m, x i
      else (m : ℝ)⁻¹ • ∑ i : Fin m, x i else 0 else 0
    from funext (subgaussianMeanEstimator_def n m δ)]
  by_cases hn : 1 ≤ n
  · simp only [hn, dite_true]
    by_cases hm : 1 ≤ m
    · simp only [hm, ite_true]
      by_cases hδ : δ ≤ 1 / 2
      · simp only [hδ, ite_true]
        by_cases hkm : subgaussianMeanBucketCount δ ≤ m
        · simp only [hkm, ite_true]
          exact (measurable_lugosiMendelsonCenter hn (one_le_subgaussianMeanBucketCount δ)).comp
            (continuous_subgaussianMeanBuckets (Nat.mul_div_le m _)).measurable
        · simp only [hkm, ite_false]; exact hmean
      · simp only [hδ, ite_false]; exact hmean
    · simp only [hm, ite_false]; exact measurable_const
  · simp only [hn, dite_false]; exact measurable_const

/-- On a constant sample `fun _ ↦ μ` with `1 ≤ m`, `ProbabilityTheory.subgaussianMeanEstimator`
returns `μ` exactly. -/
theorem subgaussianMeanEstimator_const {n m : ℕ} (hm : 1 ≤ m) (δ : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    subgaussianMeanEstimator n m δ (fun _ ↦ μ) = μ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have havg : (m : ℝ)⁻¹ • ∑ _i : Fin m, μ = μ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  rw [subgaussianMeanEstimator_def]
  by_cases hn : 1 ≤ n
  · simp only [hn, dite_true, hm, ite_true]
    by_cases hδ : δ ≤ 1 / 2
    · simp only [hδ, ite_true]
      by_cases hkm : subgaussianMeanBucketCount δ ≤ m
      · simp only [hkm, ite_true]
        set k := subgaussianMeanBucketCount δ
        set b := m / k
        have hk := one_le_subgaussianMeanBucketCount δ
        have hb : 1 ≤ b := Nat.div_pos hkm (by omega)
        have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hZ : subgaussianMeanBuckets (Nat.mul_div_le m k) (fun _ : Fin m ↦ μ) =
            fun _ ↦ μ := by
          ext j
          rw [subgaussianMeanBuckets_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
        rw [hZ]
        have hscore_μ : lugosiMendelsonScore hk (fun _ : Fin k ↦ μ) μ ≤ 0 := by
          have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
            nonempty_sphere_euclideanSpace hn
          rw [lugosiMendelsonScore_def]
          refine ciSup_le fun u ↦ ?_
          simp [orderStatistic_const_real]
        have hscore_c := (lugosiMendelsonCenter_isMin hn hk _ μ).trans hscore_μ
        have hzero := norm_sub_le_two_mul_of_lugosiMendelsonScore_le hn hk hscore_μ hscore_c
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
      · simp only [hkm, ite_false]; exact havg
    · simp only [hδ, ite_false]; exact havg
  · simp only [hn, dite_false]
    have : n = 0 := by omega
    subst this; ext i; exact Fin.elim0 i

end EstimatorDefinition

/-! ### High-Probability Sub-Gaussian Mean Estimation Rate -/

section RateTheorem

private lemma integral_comp_of_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)]

private lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, f x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  set c := ∫ x, f x ∂μ
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
    ext x; ring
  have hfsub : Integrable (fun x ↦ f x ^ 2 - 2 * c * f x) μ := hf2.sub (hf1.const_mul (2 * c))
  rw [heq, integral_add hfsub (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const] at hnn
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, c] at hnn
  exact Real.le_sqrt_of_sq_le (by nlinarith)

private lemma integral_inner_indep_eq_zero {n k : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    (hQ1 : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Q)
    (hQ0 : ∫ y, y ∂Q = 0) {j l : Fin k} (hjl : j ≠ l) :
    ∫ Y, ⟪Y j, Y l⟫ ∂(Measure.pi fun _ : Fin k ↦ Q) = 0 := by
  let π := Measure.pi fun _ : Fin k ↦ Q
  have hcoord : ∀ r : Fin n, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      EuclideanSpace.proj r y) Q := fun r ↦
    (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp hQ1
  have hzero : ∀ r : Fin n, ∫ y, EuclideanSpace.proj r y ∂Q = 0 := fun r ↦ by
    have h0 : ∫ y, y r ∂Q = 0 := by rw [← eval_integral_piLp (q := 2) hcoord r, hQ0]; rfl
    simpa [EuclideanSpace.coe_proj] using h0
  have hinner : (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦ ⟪Y j, Y l⟫) =
      fun Y ↦ ∑ r : Fin n, EuclideanSpace.proj r (Y l) * EuclideanSpace.proj r (Y j) := by
    ext Y; simp [PiLp.inner_apply]
  rw [hinner, integral_finsetSum Finset.univ]
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hind : IndepFun (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.proj r (Y l))
        (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.proj r (Y j)) π :=
      ((iIndepFun_pi (μ := fun _ : Fin k ↦ Q) (X := fun _ ↦ id)
        (fun _ ↦ measurable_id.aemeasurable)).indepFun hjl.symm).comp
        (EuclideanSpace.proj r).continuous.measurable
        (EuclideanSpace.proj r).continuous.measurable
    have hm1 : AEStronglyMeasurable (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦
        EuclideanSpace.proj r (Y l)) π :=
      ((EuclideanSpace.proj r).continuous.comp (continuous_apply l)).measurable.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦
        EuclideanSpace.proj r (Y j)) π :=
      ((EuclideanSpace.proj r).continuous.comp (continuous_apply j)).measurable.aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2,
      integral_comp_of_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ Q) l)
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.proj r y)
        (EuclideanSpace.proj r).continuous.measurable.aestronglyMeasurable,
      hzero r, zero_mul]
  · intro r _
    have hind : IndepFun (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.proj r (Y l))
        (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.proj r (Y j)) π :=
      ((iIndepFun_pi (μ := fun _ : Fin k ↦ Q) (X := fun _ ↦ id)
        (fun _ ↦ measurable_id.aemeasurable)).indepFun hjl.symm).comp
        (EuclideanSpace.proj r).continuous.measurable
        (EuclideanSpace.proj r).continuous.measurable
    exact hind.integrable_mul
      ((measurePreserving_eval (fun _ : Fin k ↦ Q) l).integrable_comp_of_integrable (hcoord r))
      ((measurePreserving_eval (fun _ : Fin k ↦ Q) j).integrable_comp_of_integrable (hcoord r))

private lemma integral_norm_sum_smul_sq {n k : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    (hQ2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 Q)
    (hQ0 : ∫ y, y ∂Q = 0) (c : Fin k → ℝ) :
    ∫ Y, ‖∑ j : Fin k, c j • Y j‖ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ Q) =
      (∑ j : Fin k, c j ^ 2) * ∫ y, ‖y‖ ^ 2 ∂Q := by
  let π := Measure.pi fun _ : Fin k ↦ Q
  have hQ1 := hQ2.integrable one_le_two
  have hint_pair : ∀ j l : Fin k,
      Integrable (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦ (c j * c l) * ⟪Y j, Y l⟫) π := by
    intro j l
    have hj := (hQ2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ Q) j)).norm
    have hl := (hQ2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ Q) l)).norm
    refine ((hj.integrable_mul hl).const_mul |c j * c l|).mono' ?_ (ae_of_all π fun Y ↦ ?_)
    · have hcont : Continuous (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦
          (c j * c l) * ⟪Y j, Y l⟫) := by fun_prop
      exact hcont.measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have hexp : (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦ ‖∑ j : Fin k, c j • Y j‖ ^ 2) =
      fun Y ↦ ∑ j : Fin k, ∑ l : Fin k, (c j * c l) * ⟪Y j, Y l⟫ := by
    ext Y
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
  rw [hexp, integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
    hint_pair j l]
  have hrow : ∀ j : Fin k,
      (∫ Y, ∑ l : Fin k, (c j * c l) * ⟪Y j, Y l⟫ ∂π) = c j ^ 2 * ∫ y, ‖y‖ ^ 2 ∂Q := fun j ↦ by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_pair j l, Finset.sum_eq_single j]
    · rw [integral_const_mul, ← sq]
      congr 1
      rw [show (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦ ⟪Y j, Y j⟫) =
          fun Y ↦ ‖Y j‖ ^ 2 from funext fun Y ↦ real_inner_self_eq_norm_sq (Y j)]
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by fun_prop
      exact integral_comp_of_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ Q) j)
        hcont.measurable.aestronglyMeasurable
    · intro l _ hlj
      rw [integral_const_mul, integral_inner_indep_eq_zero hQ1 hQ0 hlj.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  simp_rw [hrow, ← Finset.sum_mul]

private noncomputable def centeredAvg {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (b : ℕ)
    (x : Fin b → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, (x i - ∫ y, y ∂P)

private lemma continuous_centeredAvg {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (b : ℕ) :
    Continuous (centeredAvg P b) := by
  unfold centeredAvg; fun_prop

private lemma memLp_centeredAvg {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P) (b : ℕ) :
    MemLp (centeredAvg P b) 2 (Measure.pi fun _ : Fin b ↦ P) := by
  unfold centeredAvg
  refine (memLp_finsetSum Finset.univ fun i _ ↦ ?_).const_smul (b : ℝ)⁻¹
  exact (hP2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin b ↦ P) i)).sub
    (memLp_const _)

private lemma integral_centeredAvg {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P) (b : ℕ) :
    ∫ x, centeredAvg P b x ∂(Measure.pi fun _ : Fin b ↦ P) = 0 := by
  let π := Measure.pi fun _ : Fin b ↦ P
  have hP1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ y) P := hP2.integrable one_le_two
  have hi : ∀ i : Fin b, Integrable (fun x : Fin b → EuclideanSpace ℝ (Fin n) ↦
      x i - ∫ y, y ∂P) π := fun i ↦
    ((measurePreserving_eval (fun _ : Fin b ↦ P) i).integrable_comp_of_integrable hP1).sub
      (integrable_const _)
  simp_rw [centeredAvg]
  rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hi i]
  have hterm : ∀ i : Fin b, ∫ x, (x i - ∫ y, y ∂P) ∂π = 0 := fun i ↦ by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y - ∫ z, z ∂P) := by fun_prop
    rw [integral_comp_of_measurePreserving (measurePreserving_eval (fun _ : Fin b ↦ P) i)
      (g := fun y : EuclideanSpace ℝ (Fin n) ↦ y - ∫ z, z ∂P)
      hcont.measurable.aestronglyMeasurable,
      integral_sub hP1 (integrable_const _), integral_const]
    simp
  simp [hterm]

private lemma integral_norm_sq_centeredAvg {n b : ℕ} (hb : 1 ≤ b)
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P) :
    ∫ x, ‖centeredAvg P b x‖ ^ 2 ∂(Measure.pi fun _ : Fin b ↦ P) =
      (TauCeti.covMatrix P).trace / (b : ℝ) := by
  set μ := ∫ y, y ∂P
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ y - μ
  have hg_meas : Measurable g := (continuous_id.sub continuous_const).measurable
  let P₀ : Measure (EuclideanSpace ℝ (Fin n)) := P.map g
  have : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hP₀2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hg_meas.aemeasurable).mpr
      (hP2.sub (memLp_const μ))
  have hP₀0 : ∫ y, y ∂P₀ = 0 := by
    dsimp only [P₀]
    have hmeas_id : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ y) (P.map g) :=
      aestronglyMeasurable_id
    have hP1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ y) P := hP2.integrable one_le_two
    rw [integral_map hg_meas.aemeasurable hmeas_id]
    dsimp only [g]
    rw [integral_sub hP1 (integrable_const μ), integral_const]
    simp [μ]
  have hmp : MeasurePreserving (fun x : Fin b → EuclideanSpace ℝ (Fin n) ↦ fun i ↦ g (x i))
      (Measure.pi fun _ : Fin b ↦ P) (Measure.pi fun _ : Fin b ↦ P₀) :=
    measurePreserving_pi _ _ (fun _ ↦ ⟨hg_meas, rfl⟩)
  have hrew : (fun x : Fin b → EuclideanSpace ℝ (Fin n) ↦ ‖centeredAvg P b x‖ ^ 2) =
      fun x ↦ ‖∑ i : Fin b, ((b : ℝ)⁻¹) • g (x i)‖ ^ 2 := by
    ext x; simp only [centeredAvg, g, μ, Finset.smul_sum]
  have hcont_sum : Continuous (fun Y : Fin b → EuclideanSpace ℝ (Fin n) ↦
      ‖∑ i : Fin b, ((b : ℝ)⁻¹) • Y i‖ ^ 2) := by fun_prop
  rw [hrew, integral_comp_of_measurePreserving hmp
    (g := fun Y : Fin b → EuclideanSpace ℝ (Fin n) ↦ ‖∑ i : Fin b, ((b : ℝ)⁻¹) • Y i‖ ^ 2)
    hcont_sum.measurable.aestronglyMeasurable,
    integral_norm_sum_smul_sq hP₀2 hP₀0 (fun _ ↦ (b : ℝ)⁻¹)]
  have htr : ∫ y, ‖y‖ ^ 2 ∂P₀ = (TauCeti.covMatrix P).trace := by
    dsimp only [P₀]
    have hcont_sq : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by fun_prop
    rw [integral_map hg_meas.aemeasurable hcont_sq.measurable.aestronglyMeasurable,
      trace_covMatrix_eq hP2]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma integral_inner_sq_centeredAvg_le {n b : ℕ} (hb : 1 ≤ b)
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∫ x, ⟪centeredAvg P b x, u⟫ ^ 2 ∂(Measure.pi fun _ : Fin b ↦ P) ≤
      covOpNorm P / (b : ℝ) := by
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪u, y⟫
  have hf_mem : MemLp f 2 P :=
    (innerSL ℝ u : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp' hP2
  have hf1 : Integrable f P := hf_mem.integrable one_le_two
  have hmean : ∫ y, f y ∂P = ⟪u, ∫ y, y ∂P⟫ := by
    simpa [f] using (innerSL ℝ u).integral_comp_comm (hP2.integrable one_le_two)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEq : (fun x : Fin b → EuclideanSpace ℝ (Fin n) ↦ ⟪centeredAvg P b x, u⟫ ^ 2) =
      fun x ↦ (empiricalExpectation x f - ∫ y, f y ∂P) ^ 2 := by
    ext x
    have h1 : ⟪centeredAvg P b x, u⟫ =
        (b : ℝ)⁻¹ * ∑ i : Fin b, (f (x i) - ∫ y, f y ∂P) := by
      simp only [centeredAvg, inner_smul_left, conj_trivial, sum_inner, f, hmean]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sub_left, real_inner_comm (x i) u, real_inner_comm (∫ y, y ∂P) u]
    have h2 : (b : ℝ)⁻¹ * ∑ i : Fin b, (f (x i) - ∫ y, f y ∂P) =
        empiricalExpectation x f - ∫ y, f y ∂P := by
      rw [empiricalExpectation_def, Fintype.card_fin, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
      field_simp
    rw [h1, h2]
  rw [hEq]
  have hvar_eq : ∫ x, (empiricalExpectation x f - ∫ y, f y ∂P) ^ 2
      ∂(Measure.pi fun _ : Fin b ↦ P) =
      Var[fun x : Fin b → EuclideanSpace ℝ (Fin n) ↦ empiricalExpectation x f;
        Measure.pi fun _ : Fin b ↦ P] := by
    rw [variance_eq_integral, integral_empiricalExpectation_pi (κ := Fin b) hf1]
    have hcont : Continuous (fun x : Fin b → EuclideanSpace ℝ (Fin n) ↦
        empiricalExpectation x f) := by
      rw [show (fun x : Fin b → EuclideanSpace ℝ (Fin n) ↦ empiricalExpectation x f) =
          fun x ↦ (b : ℝ)⁻¹ * ∑ i : Fin b, ⟪u, x i⟫ from
        funext fun x ↦ by simp [empiricalExpectation_def, f]]
      fun_prop
    exact hcont.measurable.aemeasurable
  rw [hvar_eq, variance_empiricalExpectation_pi (κ := Fin b) hf_mem, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (variance_inner_le_of_norm_eq_one hP2 hu) (Nat.cast_nonneg b)

private lemma measurePreserving_centeredBuckets {n m k b : ℕ} (hb : 1 ≤ b) (hkb : k * b ≤ m)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] :
    MeasurePreserving
      (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦ fun j : Fin k ↦
        subgaussianMeanBuckets hkb x j - ∫ y, y ∂P)
      (Measure.pi fun _ : Fin m ↦ P)
      (Measure.pi fun _ : Fin k ↦ (Measure.pi fun _ : Fin b ↦ P).map (centeredAvg P b)) := by
  let e : (Σ _ : Fin k, Fin b) ↪ Fin m :=
    ⟨fun p ↦ ⟨p.1.1 * b + p.2.1, by
      have hj := p.1.2; have hi := p.2.2
      have hmul : (p.1.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b hj
      nlinarith⟩, by
      rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      have hval : j₁.1 * b + i₁.1 = j₂.1 * b + i₂.1 := congrArg Fin.val heq
      have hj : j₁.1 = j₂.1 := by
        rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq' | hgt
        · have : (j₁.1 + 1) * b ≤ j₂.1 * b := Nat.mul_le_mul_right b hlt
          nlinarith [i₁.2, i₂.2]
        · exact heq'
        · have : (j₂.1 + 1) * b ≤ j₁.1 * b := Nat.mul_le_mul_right b hgt
          nlinarith [i₁.2, i₂.2]
      exact Sigma.ext (Fin.ext hj) (heq_of_eq (Fin.ext (by nlinarith)))⟩
  have h1 := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ P) e
  have h2 := TauCeti.measurePreserving_piCurry (fun _ : Fin k ↦ fun _ : Fin b ↦ P)
  have havg_meas := (continuous_centeredAvg P b).measurable
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin b ↦ P).map (centeredAvg P b)) :=
    (Measure.isProbabilityMeasure_map_iff havg_meas.aemeasurable).mpr inferInstance
  have h3 : MeasurePreserving
      (fun w : Fin k → Fin b → EuclideanSpace ℝ (Fin n) ↦ fun j ↦ centeredAvg P b (w j))
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin b ↦ P)
      (Measure.pi fun _ : Fin k ↦ (Measure.pi fun _ : Fin b ↦ P).map (centeredAvg P b)) :=
    measurePreserving_pi _ _ (fun _ ↦ ⟨havg_meas, rfl⟩)
  have hcomp := h3.comp (h2.comp h1)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦ fun j : Fin k ↦
        subgaussianMeanBuckets hkb x j - ∫ y, y ∂P) =
      (fun w : Fin k → Fin b → EuclideanSpace ℝ (Fin n) ↦ fun j ↦ centeredAvg P b (w j)) ∘
        (MeasurableEquiv.piCurry (fun (_ : Fin k) (_ : Fin b) ↦ EuclideanSpace ℝ (Fin n)) ∘
          fun x p ↦ x (e p)) := by
    ext x j
    simp only [Function.comp_apply, MeasurableEquiv.piCurry_apply, centeredAvg,
      subgaussianMeanBuckets_def, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
      smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
    rfl
  rwa [hfun]

private def lmRamp (t : ℝ) : ℝ :=
  min 1 (max 0 (2 * t - 1))

private lemma lmRamp_nonneg (t : ℝ) : 0 ≤ lmRamp t :=
  le_min zero_le_one (le_max_left 0 _)

private lemma lmRamp_le_one (t : ℝ) : lmRamp t ≤ 1 :=
  min_le_left 1 _

private lemma lmRamp_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : lmRamp t = 1 := by
  simp only [lmRamp, min_eq_left_iff, le_max_iff]; right; linarith

private lemma lmRamp_le_four_mul_sq (t : ℝ) : lmRamp t ≤ 4 * t ^ 2 := by
  by_cases h : 1 / 2 ≤ t
  · exact (lmRamp_le_one t).trans (by nlinarith)
  · simp only [lmRamp, max_eq_left (by linarith : 2 * t - 1 ≤ 0), min_eq_right zero_le_one]
    positivity

private lemma abs_lmRamp_sub_le (a b : ℝ) : |lmRamp a - lmRamp b| ≤ 2 * |a - b| := by
  have h1 : ∀ x y : ℝ, lmRamp x - lmRamp y ≤ 2 * |x - y| := fun x y ↦ by
    have hmax : max 0 (2 * x - 1) ≤ max 0 (2 * y - 1) + 2 * |x - y| := by
      refine max_le (by linarith [le_max_left 0 (2 * y - 1), abs_nonneg (x - y)]) ?_
      linarith [le_max_right 0 (2 * y - 1), le_abs_self (x - y)]
    have hmin : min 1 (max 0 (2 * x - 1)) ≤ min 1 (max 0 (2 * y - 1)) + 2 * |x - y| := by
      rw [← sub_le_iff_le_add]
      refine le_min (by linarith [min_le_left 1 (max 0 (2 * x - 1)), abs_nonneg (x - y)]) ?_
      exact sub_le_iff_le_add.mpr ((min_le_right 1 _).trans hmax)
    simp only [lmRamp]; linarith
  rw [abs_le]
  refine ⟨?_, h1 a b⟩
  have h2 := h1 b a; rw [abs_sub_comm] at h2; linarith

private lemma continuous_lmRamp : Continuous lmRamp := by
  unfold lmRamp; fun_prop

private lemma lugosiMendelsonScore_prob_bound {n k b : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : 1 ≤ b)
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P)
    (htr_pos : 0 < (TauCeti.covMatrix P).trace) :
    let Q := (Measure.pi fun _ : Fin b ↦ P).map (centeredAvg P b)
    let r := 16 * Real.sqrt ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ))) +
      6 * Real.sqrt (covOpNorm P / (b : ℝ))
    (Measure.pi fun _ : Fin k ↦ Q).real {Y | ¬ lugosiMendelsonScore hk Y 0 ≤ r} ≤
      Real.exp (-(k : ℝ) / 32) := by
  intro Q r
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have havg_meas := (continuous_centeredAvg P b).measurable
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff havg_meas.aemeasurable).mpr inferInstance
  let πkQ := Measure.pi fun _ : Fin k ↦ Q
  have hQ2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 Q :=
    (memLp_map_measure_iff aestronglyMeasurable_id havg_meas.aemeasurable).mpr
      (memLp_centeredAvg hP2 b)
  have hQ0 : ∫ y, y ∂Q = 0 := by
    dsimp only [Q]
    have hmeas_id : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ y)
        ((Measure.pi fun _ : Fin b ↦ P).map (centeredAvg P b)) := aestronglyMeasurable_id
    rw [integral_map havg_meas.aemeasurable hmeas_id]
    exact integral_centeredAvg hP2 b
  have hQ_sq : ∫ y, ‖y‖ ^ 2 ∂Q = (TauCeti.covMatrix P).trace / (b : ℝ) := by
    dsimp only [Q]
    have hcont_sq : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by fun_prop
    rw [integral_map havg_meas.aemeasurable hcont_sq.measurable.aestronglyMeasurable]
    exact integral_norm_sq_centeredAvg hb hP2
  have hr_pos : 0 < r := by
    have h1 : 0 < Real.sqrt ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    linarith [Real.sqrt_nonneg (covOpNorm P / (b : ℝ))]
  obtain ⟨D, hD_sub, hD_count, hS_sub⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_countable_dense_subset
  have hD_ne : D.Nonempty := by
    obtain ⟨u₀⟩ := nonempty_sphere_euclideanSpace hn
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem : (u₀ : EuclideanSpace ℝ (Fin n)) ∈ closure D := hS_sub u₀.2
    rw [hemp, closure_empty] at hmem; exact hmem
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u y ↦ lmRamp (⟪y, u⟫ / r)
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u y ↦ ⟪y, u⟫ / r
  let ℱ : Set (EuclideanSpace ℝ (Fin n) → ℝ) := φ '' D
  let 𝒢 : Set (EuclideanSpace ℝ (Fin n) → ℝ) := ψ '' D
  have hℱ_count : ℱ.Countable := hD_count.image φ
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨u, _, rfl⟩
    exact (continuous_lmRamp.comp ((continuous_id.inner continuous_const).div_const r)).measurable
  have hℱ_bdd : ∀ f ∈ ℱ, ∀ y, |f y| ≤ 1 := by
    rintro _ ⟨u, _, rfl⟩ y; rw [abs_of_nonneg (lmRamp_nonneg _)]; exact lmRamp_le_one _
  have hℱ_osc : ∀ f ∈ ℱ, ∀ y₁ y₂, |f y₁ - f y₂| ≤ 1 := by
    rintro _ ⟨u, _, rfl⟩ y₁ y₂; rw [abs_le]
    constructor <;> linarith [lmRamp_nonneg (⟪y₁, u⟫ / r), lmRamp_le_one (⟪y₁, u⟫ / r),
      lmRamp_nonneg (⟪y₂, u⟫ / r), lmRamp_le_one (⟪y₂, u⟫ / r)]
  have hℱ_int : ∀ f ∈ ℱ, Integrable f Q := fun f hf ↦
    Integrable.of_bound (hℱ_meas f hf).aestronglyMeasurable 1
      (ae_of_all Q fun y ↦ (Real.norm_eq_abs _).trans_le (hℱ_bdd f hf y))
  have hℱ_eq : ℱ = (fun g y ↦ lmRamp (g y)) '' 𝒢 := by
    ext f; simp only [ℱ, 𝒢, Set.mem_image]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨ψ u, ⟨u, hu, rfl⟩, h⟩, fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h⟩⟩
  have hrad_pt : ∀ Y : Fin k → EuclideanSpace ℝ (Fin n),
      empiricalRademacherComplexity ℱ Y ≤
        (2 / ((k : ℝ) * r)) * 𝔼 ε : Fin k → ℤˣ, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖ := fun Y ↦ by
    have h𝒢_bdd : ∃ C, ∀ g ∈ 𝒢, ∀ j : Fin k, |g (Y j)| ≤ C := by
      refine ⟨‖Y‖ / r, ?_⟩
      rintro _ ⟨u, hu, rfl⟩ j
      have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hD_sub hu
      rw [abs_div, abs_of_pos hr_pos]
      refine div_le_div_of_nonneg_right ?_ hr_pos.le
      calc
        |⟪Y j, u⟫| ≤ ‖Y j‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = ‖Y j‖ := by rw [hu1, mul_one]
        _ ≤ ‖Y‖ := norm_le_pi_norm Y j
    have hcontr : empiricalRademacherComplexity ℱ Y ≤ 2 * empiricalRademacherComplexity 𝒢 Y := by
      rw [hℱ_eq]
      exact empiricalRademacherComplexity_comp_lipschitz_le h𝒢_bdd zero_le_two lmRamp
        abs_lmRamp_sub_le
    have h𝒢_le : empiricalRademacherComplexity 𝒢 Y ≤
        ((k : ℝ) * r)⁻¹ * 𝔼 ε : Fin k → ℤˣ, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖ := by
      rw [empiricalRademacherComplexity_def, Finset.mul_expect]
      have hsub : ∀ {s₁ s₂ : Finset (Fin k → ℤˣ)} {f g : (Fin k → ℤˣ) → ℝ},
          s₁ = s₂ → (∀ ε ∈ s₂, f ε ≤ g ε) →
          𝔼 ε ∈ s₁, f ε ≤ 𝔼 ε ∈ s₂, g ε := fun hs hfg ↦ by
        subst hs; exact Finset.expect_le_expect hfg
      refine hsub (by ext ε; simp) fun ε _ ↦ ?_
      refine csSup_le ?_ ?_
      · obtain ⟨u₀, hu₀⟩ := hD_ne; exact ⟨_, ⟨ψ u₀, ⟨u₀, hu₀, rfl⟩, rfl⟩⟩
      · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hD_sub hu
        have hlin : ((Fintype.card (Fin k) : ℝ)⁻¹ * ∑ j : Fin k, ((ε j : ℤ) : ℝ) * (⟪Y j, u⟫ / r)) =
            ((k : ℝ) * r)⁻¹ * ⟪∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j, u⟫ := by
          rw [Fintype.card_fin, sum_inner]; simp only [inner_smul_left, conj_trivial]
          simp_rw [← mul_div_assoc]
          rw [← Finset.sum_div, mul_inv]; ring
        dsimp only [ψ]
        rw [hlin]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          ⟪∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j, u⟫
            ≤ ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖ * ‖u‖ := real_inner_le_norm _ _
          _ = ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖ := by rw [hu1, mul_one]
    calc
      empiricalRademacherComplexity ℱ Y ≤ 2 * empiricalRademacherComplexity 𝒢 Y := hcontr
      _ ≤ 2 * (((k : ℝ) * r)⁻¹ * 𝔼 ε : Fin k → ℤˣ, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖) :=
        mul_le_mul_of_nonneg_left h𝒢_le zero_le_two
      _ = (2 / ((k : ℝ) * r)) * 𝔼 ε : Fin k → ℤˣ, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖ := by ring
  have hpop_le : populationRademacherComplexity (Fin k) Q ℱ ≤
      (2 / ((k : ℝ) * r)) * Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ))) := by
    classical
    rw [populationRademacherComplexity_def]
    have hint_lhs := integrable_empiricalRademacherComplexity_of_bdd (κ := Fin k) Q
      hℱ_count hℱ_meas zero_le_one hℱ_bdd
    have hmem_eps : ∀ ε : Fin k → ℤˣ, MemLp (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦
          ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖) 2 πkQ := fun ε ↦
      (memLp_finsetSum Finset.univ fun j _ ↦
        (hQ2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ Q) j)).const_smul
          ((ε j : ℤ) : ℝ)).norm
    have hint_rhs : Integrable (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦
        (2 / ((k : ℝ) * r)) * 𝔼 ε : Fin k → ℤˣ, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖) πkQ := by
      refine Integrable.const_mul ?_ _
      rw [show (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦
            𝔼 ε : Fin k → ℤˣ, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖) =
          fun Y ↦ ((Fintype.card (Fin k → ℤˣ) : ℝ)⁻¹) *
            ∑ ε : Fin k → ℤˣ, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖ from
        funext fun Y ↦ by rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]]
      exact (integrable_finsetSum Finset.univ fun ε _ ↦
        (hmem_eps ε).integrable one_le_two).const_mul _
    calc
      ∫ Y, empiricalRademacherComplexity ℱ Y ∂πkQ
        ≤ ∫ Y, (2 / ((k : ℝ) * r)) *
            𝔼 ε : Fin k → ℤˣ, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖ ∂πkQ :=
          integral_mono hint_lhs hint_rhs hrad_pt
      _ = (2 / ((k : ℝ) * r)) *
            𝔼 ε : Fin k → ℤˣ, ∫ Y, ‖∑ j : Fin k, ((ε j : ℤ) : ℝ) • Y j‖ ∂πkQ := by
          rw [integral_const_mul]; congr 1
          simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
          rw [integral_const_mul,
            integral_finsetSum Finset.univ fun ε _ ↦ (hmem_eps ε).integrable one_le_two]
      _ ≤ (2 / ((k : ℝ) * r)) *
            𝔼 _ε : Fin k → ℤˣ, Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun ε _ ↦ ?_) (by positivity)
          refine (integral_le_sqrt_integral_sq (hmem_eps ε)).trans_eq ?_
          rw [integral_norm_sum_smul_sq hQ2 hQ0 (fun j ↦ ((ε j : ℤ) : ℝ)), hQ_sq]
          have hsq1 : ∀ j : Fin k, (((ε j : ℤ) : ℝ)) ^ 2 = 1 := fun j ↦ by
            rcases Int.units_eq_one_or (ε j) with h1 | h1 <;> simp [h1]
          simp [hsq1]
      _ = (2 / ((k : ℝ) * r)) * Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ))) := by
          rw [Finset.expect_const Finset.univ_nonempty]
  have hexcess_int_le : ∫ Y, empiricalSupExcess Q ℱ Y ∂πkQ ≤ 1 / 4 := by
    have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin k) Q hℱ_count hℱ_meas
      zero_le_one hℱ_bdd
    have hr1 : 16 * Real.sqrt ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ))) ≤ r := by
      linarith [Real.sqrt_nonneg (covOpNorm P / (b : ℝ))]
    have hsqrt_eq : Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ))) / (k : ℝ) =
        Real.sqrt ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ))) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      calc
        Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ))) / (k : ℝ)
          = Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ))) /
              Real.sqrt ((k : ℝ) ^ 2) := by
              rw [Real.sqrt_sq hk_pos.le]
        _ = Real.sqrt (((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ))) / (k : ℝ) ^ 2) := by
              rw [← Real.sqrt_div (by positivity)]
        _ = Real.sqrt ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ))) := by
              congr 1; field_simp
    have hbound : 2 * ((2 / ((k : ℝ) * r)) *
        Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ)))) ≤ 1 / 4 := by
      rw [show 2 * ((2 / ((k : ℝ) * r)) *
          Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ)))) =
          (4 * (Real.sqrt ((k : ℝ) * ((TauCeti.covMatrix P).trace / (b : ℝ))) / (k : ℝ))) /
            r by ring,
        hsqrt_eq, div_le_iff₀ hr_pos]
      linarith
    linarith [hsym, hpop_le]
  have hmean_le : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ y, φ u y ∂Q ≤ 1 / 9 := fun u ↦ by
    have hu1 := norm_eq_of_mem_sphere u
    have hphi_int : Integrable (φ u) Q := Integrable.of_bound
      ((continuous_lmRamp.comp ((continuous_id.inner continuous_const).div_const r)).measurable
        |>.aestronglyMeasurable) 1
      (ae_of_all Q fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lmRamp_nonneg _)]
        exact lmRamp_le_one _)
    have hmem_in : MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦
        ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫) 2 Q := by
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫) =
          (innerSL ℝ (u : EuclideanSpace ℝ (Fin n))) ∘ id from
        funext fun y ↦ real_inner_comm (u : EuclideanSpace ℝ (Fin n)) y]
      exact (innerSL ℝ (u : EuclideanSpace ℝ (Fin n))).comp_memLp' hQ2
    have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        4 / r ^ 2 * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ ^ 2) Q :=
      ((memLp_two_iff_integrable_sq_norm hmem_in.aestronglyMeasurable).mp hmem_in |>.congr
        (ae_of_all Q fun y ↦ by simp [Real.norm_eq_abs, sq_abs]) |>.const_mul (4 / r ^ 2))
    have hpt_le : ∀ y : EuclideanSpace ℝ (Fin n),
        φ u y ≤ 4 / r ^ 2 * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ ^ 2 := fun y ↦ by
      have h1 := lmRamp_le_four_mul_sq (⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ / r)
      have h2 : 4 * (⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ / r) ^ 2 =
          4 / r ^ 2 * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ ^ 2 := by ring
      linarith
    have hint_in : ∫ y, ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ ^ 2 ∂Q ≤ covOpNorm P / (b : ℝ) := by
      dsimp only [Q]
      have hcont_in : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
          ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ ^ 2) := by fun_prop
      rw [integral_map havg_meas.aemeasurable hcont_in.measurable.aestronglyMeasurable]
      exact integral_inner_sq_centeredAvg_le hb hP2 hu1
    have hr2 : 36 * (covOpNorm P / (b : ℝ)) ≤ r ^ 2 := by
      have h6 : 6 * Real.sqrt (covOpNorm P / (b : ℝ)) ≤ r := by
        linarith [Real.sqrt_nonneg ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ)))]
      have hsq6 := pow_le_pow_left₀ (by positivity) h6 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg (covOpNorm_nonneg P) (Nat.cast_nonneg b))] at hsq6
      linarith
    calc
      ∫ y, φ u y ∂Q ≤ ∫ y, 4 / r ^ 2 * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ ^ 2 ∂Q :=
        integral_mono hphi_int hsq_int hpt_le
      _ = 4 / r ^ 2 * ∫ y, ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫ ^ 2 ∂Q := integral_const_mul _ _
      _ ≤ 4 / r ^ 2 * (covOpNorm P / (b : ℝ)) := mul_le_mul_of_nonneg_left hint_in (by positivity)
      _ ≤ 1 / 9 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
  have hsub_event : {Y : Fin k → EuclideanSpace ℝ (Fin n) | ¬ lugosiMendelsonScore hk Y 0 ≤ r} ⊆
      {Y : Fin k → EuclideanSpace ℝ (Fin n) |
        (1 / 8 : ℝ) ≤ empiricalSupExcess Q ℱ Y - ∫ Y', empiricalSupExcess Q ℱ Y' ∂πkQ} := by
    intro Y hY
    by_contra hlt
    simp only [mem_ofPred_eq, not_le] at hlt
    have hexcess_lt : empiricalSupExcess Q ℱ Y < 3 / 8 := by linarith
    refine hY ?_
    have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      nonempty_sphere_euclideanSpace hn
    rw [lugosiMendelsonScore_def]
    refine ciSup_le fun u ↦ ?_
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (hS_sub u.2)
    have hlim_emp : Tendsto (fun l ↦ empiricalExpectation Y (φ (seq l))) atTop
        (𝓝 (empiricalExpectation Y (φ u))) := by
      have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
          empiricalExpectation Y (φ v)) := by
        rw [show (fun v : EuclideanSpace ℝ (Fin n) ↦ empiricalExpectation Y (φ v)) =
            fun v ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, lmRamp (⟪Y j, v⟫ / r) from
          funext fun v ↦ by simp [empiricalExpectation_def, φ]]
        have hlm : Continuous lmRamp := continuous_lmRamp
        fun_prop
      exact (hcont.tendsto u).comp hseq_lim
    have hlim_int : Tendsto (fun l ↦ ∫ y, φ (seq l) y ∂Q) atTop (𝓝 (∫ y, φ u y ∂Q)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun l ↦ (hℱ_meas _ ⟨seq l, hseq_mem l, rfl⟩).aestronglyMeasurable) (integrable_const 1)
        (fun l ↦ ae_of_all Q fun y ↦ (Real.norm_eq_abs _).trans_le
          (hℱ_bdd _ ⟨seq l, hseq_mem l, rfl⟩ y))
        (ae_of_all Q fun y ↦ (continuous_lmRamp.tendsto _).comp
          (((tendsto_const_nhds (x := y)).inner hseq_lim).div_const r))
    have hdiff_le : empiricalExpectation Y (φ u) - ∫ y, φ u y ∂Q ≤ empiricalSupExcess Q ℱ Y :=
      le_of_tendsto (hlim_emp.sub hlim_int) (Eventually.of_forall fun l ↦
        le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_osc Q hℱ_int hℱ_osc Y)
          ⟨seq l, hseq_mem l, rfl⟩)
    have hemp_lt : empiricalExpectation Y (φ u) < 1 / 2 := by linarith [hmean_le u]
    let Bad := Finset.univ.filter fun j : Fin k ↦ r < ⟪Y j, (u : EuclideanSpace ℝ (Fin n))⟫
    let Good := Finset.univ.filter fun j : Fin k ↦ ⟪Y j, (u : EuclideanSpace ℝ (Fin n))⟫ ≤ r
    have hBad_le : (Bad.card : ℝ) ≤ ∑ j : Fin k, φ u (Y j) := by
      calc
        (Bad.card : ℝ) = ∑ _j ∈ Bad, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ Bad, φ u (Y j) := Finset.sum_le_sum fun j hj ↦ by
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [show φ u (Y j) = 1 from lmRamp_eq_one_of_one_le ((one_le_div hr_pos).mpr hj.le)]
        _ ≤ ∑ j : Fin k, φ u (Y j) := Finset.sum_le_univ_sum_of_nonneg fun j ↦ lmRamp_nonneg _
    have hBad_real : (Bad.card : ℝ) < (k : ℝ) / 2 := by
      rw [empiricalExpectation_def, Fintype.card_fin] at hemp_lt
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left hemp_lt hk_pos
      rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul, mul_one_div] at hmul
      linarith
    have hBad_nat : 2 * Bad.card < k :=
      (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)
    have hpart : Good.card + Bad.card = k := by
      rw [show Good = Finset.univ.filter fun j : Fin k ↦
          ¬ r < ⟪Y j, (u : EuclideanSpace ℝ (Fin n))⟫ from by ext j; simp [Good, not_lt]]
      simpa [Fintype.card_fin, add_comm] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun j : Fin k ↦ r < ⟪Y j, (u : EuclideanSpace ℝ (Fin n))⟫)
    have hGood_gt : k / 2 < Good.card := by omega
    simpa only [sub_zero] using (TauCeti.orderStatistic_le_iff ⟨k / 2, by omega⟩
      (fun j ↦ ⟪Y j, (u : EuclideanSpace ℝ (Fin n))⟫) r).mpr hGood_gt
  have hmcd := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin k) Q hℱ_count hℱ_meas
    hℱ_int zero_lt_one hℱ_osc (t := (1 / 8 : ℝ)) (by positivity)
  rw [Fintype.card_fin, show -2 * (k : ℝ) * (1 / 8 : ℝ) ^ 2 / 1 ^ 2 = -(k : ℝ) / 32 by ring] at hmcd
  exact (measureReal_mono hsub_event).trans hmcd

/-- **Lugosi–Mendelson sub-Gaussian high-dimensional mean estimation rate**.
Under only a finite second moment (`MemLp id 2 P`) on `EuclideanSpace ℝ (Fin n)`, for any
`δ ∈ (0, 1)` and sample size `m ≥ 64 * Real.log (1 / δ) + 2`, the measurable estimator
`ProbabilityTheory.subgaussianMeanEstimator n m δ` satisfies
`‖μ - subgaussianMeanEstimator n m δ x‖ ≤ 100 * (√(tr(Σ) / m) + √(‖Σ‖_op * log(1 / δ) / m))`
with `Measure.pi (fun _ : Fin m ↦ P)`-probability at least `1 - δ`. -/
theorem subgaussianMeanEstimator_rate {n m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 64 * Real.log (1 / δ) + 2 ≤ (m : ℝ))
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P) :
    (Measure.pi fun _ : Fin m ↦ P).real
      {x | 100 * (Real.sqrt ((TauCeti.covMatrix P).trace / (m : ℝ)) +
            Real.sqrt (covOpNorm P * Real.log (1 / δ) / (m : ℝ))) <
          ‖(∫ y, y ∂P) - subgaussianMeanEstimator n m δ x‖} ≤ δ := by
  set μ := ∫ y, y ∂P
  set R := 100 * (Real.sqrt ((TauCeti.covMatrix P).trace / (m : ℝ)) +
    Real.sqrt (covOpNorm P * Real.log (1 / δ) / (m : ℝ)))
  let πm := Measure.pi fun _ : Fin m ↦ P
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hm_ge2 : 2 ≤ m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ))
  have hm1 : 1 ≤ m := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEmpty : {x : Fin m → EuclideanSpace ℝ (Fin 0) |
        R < ‖μ - subgaussianMeanEstimator 0 m δ x‖} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [show μ = subgaussianMeanEstimator 0 m δ x from by ext i; exact Fin.elim0 i,
        sub_self, norm_zero]
      exact mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [hEmpty, measureReal_empty]; exact hδ0.le
  have htr_nn : 0 ≤ (TauCeti.covMatrix P).trace := by
    rw [trace_covMatrix_eq hP2]; exact integral_nonneg fun _ ↦ sq_nonneg _
  rcases htr_nn.eq_or_lt with htr0 | htr_pos
  · have hsq_int := (memLp_two_iff_integrable_sq_norm
      (hP2.sub (memLp_const μ)).aestronglyMeasurable).mp (hP2.sub (memLp_const μ))
    have hae_y : ∀ᵐ y ∂P, y = μ := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun y ↦ sq_nonneg ‖y - μ‖)
        hsq_int).mp (by rw [← trace_covMatrix_eq hP2, ← htr0])] with y hy
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy))
    have hae_all : ∀ᵐ x ∂πm, ∀ i : Fin m, x i = μ := ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin m ↦ P) i).quasiMeasurePreserving.ae hae_y
    have hzero_meas : πm {x | R < ‖μ - subgaussianMeanEstimator n m δ x‖} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_all)
      intro x hx hall
      simp only [mem_ofPred_eq] at hx
      rw [show x = fun _ ↦ μ from funext hall, subgaussianMeanEstimator_const hm1 δ μ,
        sub_self, norm_zero] at hx
      have hR_nn : 0 ≤ R :=
        mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      linarith
    rw [Measure.real, hzero_meas, ENNReal.toReal_zero]; exact hδ0.le
  by_cases hδ_half : δ ≤ 1 / 2
  · set k := subgaussianMeanBucketCount δ
    have hk1 := one_le_subgaussianMeanBucketCount δ
    have hlog2 : Real.log 2 ≤ Real.log (1 / δ) :=
      Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hδ0]; linarith)
    have hlog_gt_half : (1 / 2 : ℝ) < Real.log (1 / δ) :=
      lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hlog2
    have h32_le_k : 32 * Real.log (1 / δ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hk_lt : (k : ℝ) < 32 * Real.log (1 / δ) + 1 := by
      have h1 : 1 ≤ Nat.ceil (32 * Real.log (1 / δ)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      rw [show k = Nat.ceil (32 * Real.log (1 / δ)) from max_eq_right h1]
      exact Nat.ceil_lt_add_one (by positivity)
    have hk_le_34 : (k : ℝ) ≤ 34 * Real.log (1 / δ) := by linarith
    have h2k_le_m : 2 * k ≤ m := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
    have hkm : k ≤ m := by omega
    set b := m / k
    have hb2 : 2 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hb1 : 1 ≤ b := by omega
    have hkb : k * b ≤ m := Nat.mul_div_le m k
    have hm_le_2kb : m ≤ 2 * (k * b) := by
      have hdiv : k * b + m % k = m := Nat.div_add_mod m k
      have hmod := Nat.mod_lt m (by omega : 0 < k)
      omega
    set r := 16 * Real.sqrt ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ))) +
      6 * Real.sqrt (covOpNorm P / (b : ℝ))
    have h2r_le_R : 2 * r ≤ R := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hkb_pos : (0 : ℝ) < (k : ℝ) * (b : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hm_le_real : (m : ℝ) ≤ 2 * ((k : ℝ) * (b : ℝ)) := by exact_mod_cast hm_le_2kb
      have hterm1 : 32 * Real.sqrt ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ))) ≤
          100 * Real.sqrt ((TauCeti.covMatrix P).trace / (m : ℝ)) := by
        have hdiv : (TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ)) ≤
            2 * ((TauCeti.covMatrix P).trace / (m : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hkb_pos hm_pos]; nlinarith
        have hsq : Real.sqrt ((TauCeti.covMatrix P).trace / ((k : ℝ) * (b : ℝ))) ≤
            Real.sqrt 2 * Real.sqrt ((TauCeti.covMatrix P).trace / (m : ℝ)) := by
          rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hdiv
        have h32 : 32 * Real.sqrt 2 ≤ 100 := by
          linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.sqrt 2 ≤ 2)]
        nlinarith [Real.sqrt_nonneg ((TauCeti.covMatrix P).trace / (m : ℝ))]
      have hterm2 : 12 * Real.sqrt (covOpNorm P / (b : ℝ)) ≤
          100 * Real.sqrt (covOpNorm P * Real.log (1 / δ) / (m : ℝ)) := by
        have hdiv : covOpNorm P / (b : ℝ) ≤
            68 * (covOpNorm P * Real.log (1 / δ) / (m : ℝ)) := by
          have hop_nn := covOpNorm_nonneg P
          have hm_le_68 : (m : ℝ) ≤ 68 * Real.log (1 / δ) * (b : ℝ) := by nlinarith
          rw [mul_div_assoc', div_le_div_iff₀ hb_pos hm_pos]
          nlinarith
        have hsq : Real.sqrt (covOpNorm P / (b : ℝ)) ≤
            Real.sqrt 68 * Real.sqrt (covOpNorm P * Real.log (1 / δ) / (m : ℝ)) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 68)]; exact Real.sqrt_le_sqrt hdiv
        have h12 : 12 * Real.sqrt 68 ≤ 100 := by
          linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.sqrt 68 ≤ 100 / 12)]
        nlinarith [Real.sqrt_nonneg (covOpNorm P * Real.log (1 / δ) / (m : ℝ))]
      simp only [r, R]; linarith
    let Q := (Measure.pi fun _ : Fin b ↦ P).map (centeredAvg P b)
    have : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_centeredAvg P b).measurable.aemeasurable).mpr inferInstance
    let g : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin k → EuclideanSpace ℝ (Fin n)) :=
      fun x j ↦ subgaussianMeanBuckets hkb x j - μ
    have hmp := measurePreserving_centeredBuckets hb1 hkb P
    have hn1 : 1 ≤ n := hn
    have hsub : {x : Fin m → EuclideanSpace ℝ (Fin n) |
          R < ‖μ - subgaussianMeanEstimator n m δ x‖} ⊆
        g ⁻¹' {Y | ¬ lugosiMendelsonScore hk1 Y 0 ≤ r} := by
      intro x hx hle
      simp only [mem_ofPred_eq] at hx
      have hsc_μ : lugosiMendelsonScore hk1 (subgaussianMeanBuckets hkb x) μ ≤ r := by
        rwa [show lugosiMendelsonScore hk1 (subgaussianMeanBuckets hkb x) μ =
            lugosiMendelsonScore hk1 (g x) 0 by simp only [lugosiMendelsonScore_def, g, sub_zero]]
      have hest : subgaussianMeanEstimator n m δ x =
          lugosiMendelsonCenter hn1 hk1 (subgaussianMeanBuckets hkb x) := by
        have hkm' : subgaussianMeanBucketCount δ ≤ m := hkm
        simp only [subgaussianMeanEstimator_def, hn1, dite_true, hm1, hδ_half, hkm', ite_true]
      have hdist := norm_sub_le_two_mul_of_lugosiMendelsonScore_le hn1 hk1 hsc_μ
        (hest ▸ (lugosiMendelsonCenter_isMin hn1 hk1 _ μ).trans hsc_μ)
      rw [norm_sub_rev] at hdist; linarith
    have hmeas_bad : MeasurableSet
        {Y : Fin k → EuclideanSpace ℝ (Fin n) | ¬ lugosiMendelsonScore hk1 Y 0 ≤ r} := by
      have hcont_score : Continuous (fun Y : Fin k → EuclideanSpace ℝ (Fin n) ↦
          lugosiMendelsonScore hk1 Y 0) := by
        rw [Metric.continuous_iff]
        intro Z ε hε
        refine ⟨ε, hε, fun Z' hZ' ↦ ?_⟩
        rw [Real.dist_eq]; rw [dist_eq_norm] at hZ'
        have h := abs_lugosiMendelsonScore_sub_le hn1 hk1 Z' Z 0 0
        rw [sub_self, norm_zero, add_zero] at h; exact h.trans_lt hZ'
      exact (isClosed_le hcont_score continuous_const).measurableSet.compl
    have hexp_le : Real.exp (-(k : ℝ) / 32) ≤ δ :=
      calc
        Real.exp (-(k : ℝ) / 32) ≤ Real.exp (-Real.log (1 / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    calc
      πm.real {x | R < ‖μ - subgaussianMeanEstimator n m δ x‖}
        ≤ πm.real (g ⁻¹' {Y | ¬ lugosiMendelsonScore hk1 Y 0 ≤ r}) := measureReal_mono hsub
      _ = (Measure.pi fun _ : Fin k ↦ Q).real {Y | ¬ lugosiMendelsonScore hk1 Y 0 ≤ r} :=
        hmp.measureReal_preimage hmeas_bad.nullMeasurableSet
      _ ≤ Real.exp (-(k : ℝ) / 32) := lugosiMendelsonScore_prob_bound hn1 hk1 hb1 hP2 htr_pos
      _ ≤ δ := hexp_le
  · have hn1 : 1 ≤ n := hn
    have hest : ∀ x : Fin m → EuclideanSpace ℝ (Fin n),
        subgaussianMeanEstimator n m δ x - μ = centeredAvg P m x := fun x ↦ by
      simp only [subgaussianMeanEstimator_def, hn1, dite_true, hm1, ite_true, hδ_half, ite_false]
      simp [centeredAvg, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_sub, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0), μ]
    have hR_ge : 100 * Real.sqrt ((TauCeti.covMatrix P).trace / (m : ℝ)) ≤ R := by
      simp only [R]; linarith [Real.sqrt_nonneg (covOpNorm P * Real.log (1 / δ) / (m : ℝ))]
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
    have hR_sq : 10000 * ((TauCeti.covMatrix P).trace / (m : ℝ)) ≤ R ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hR_ge 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
    have hsub : {x : Fin m → EuclideanSpace ℝ (Fin n) |
          R < ‖μ - subgaussianMeanEstimator n m δ x‖} ⊆
        {x : Fin m → EuclideanSpace ℝ (Fin n) | R ^ 2 ≤ ‖centeredAvg P m x‖ ^ 2} := fun x hx ↦ by
      simp only [mem_ofPred_eq] at hx ⊢
      rw [norm_sub_rev, hest x] at hx
      exact pow_le_pow_left₀ hR_pos.le hx.le 2
    have hint : Integrable (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦
        ‖centeredAvg P m x‖ ^ 2) πm :=
      (memLp_two_iff_integrable_sq_norm
        (continuous_centeredAvg P m).measurable.aestronglyMeasurable).mp (memLp_centeredAvg hP2 m)
    have hmarkov :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all πm fun _ ↦ sq_nonneg _) hint (R ^ 2)
    rw [integral_norm_sq_centeredAvg hm1 hP2] at hmarkov
    have htr_div_nn : 0 ≤ (TauCeti.covMatrix P).trace / (m : ℝ) := by positivity
    have hle_half : πm.real {x | R ^ 2 ≤ ‖centeredAvg P m x‖ ^ 2} ≤ 1 / 2 :=
      ((le_div_iff₀' (sq_pos_of_pos hR_pos)).mpr hmarkov).trans
        ((div_le_iff₀ (sq_pos_of_pos hR_pos)).mpr (by linarith))
    exact ((measureReal_mono hsub).trans hle_half).trans (by linarith)

/-- Wrapper of `ProbabilityTheory.subgaussianMeanEstimator_rate` for an i.i.d. family
`X : Fin m → Ω → EuclideanSpace ℝ (Fin n)` with common law `P` on an arbitrary probability space
`(Ω, Q)`. -/
theorem subgaussianMeanEstimator_rate_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {n m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 64 * Real.log (1 / δ) + 2 ≤ (m : ℝ))
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)} (hIndep : iIndepFun X Q)
    (hLaw : ∀ i : Fin m, HasLaw (X i) P Q) :
    Q.real {ω | 100 * (Real.sqrt ((TauCeti.covMatrix P).trace / (m : ℝ)) +
          Real.sqrt (covOpNorm P * Real.log (1 / δ) / (m : ℝ))) <
        ‖(∫ y, y ∂P) - subgaussianMeanEstimator n m δ (fun i ↦ X i ω)‖} ≤ δ := by
  have hmap : Q.map (fun ω (i : Fin m) ↦ X i ω) = Measure.pi fun _ : Fin m ↦ P := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hLaw i).aemeasurable)).mp hIndep]
    congr 1; funext i; exact (hLaw i).map_eq
  have hmeas_X : AEMeasurable (fun ω (i : Fin m) ↦ X i ω) Q :=
    AEMeasurable.of_eval fun i ↦ (hLaw i).aemeasurable
  let S : Set (Fin m → EuclideanSpace ℝ (Fin n)) :=
    {x | 100 * (Real.sqrt ((TauCeti.covMatrix P).trace / (m : ℝ)) +
        Real.sqrt (covOpNorm P * Real.log (1 / δ) / (m : ℝ))) <
      ‖(∫ y, y ∂P) - subgaussianMeanEstimator n m δ x‖}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    ((continuous_const.sub continuous_id).norm.measurable.comp
      (measurable_subgaussianMeanEstimator n m δ))
  have hEq : Q.real {ω | 100 * (Real.sqrt ((TauCeti.covMatrix P).trace / (m : ℝ)) +
        Real.sqrt (covOpNorm P * Real.log (1 / δ) / (m : ℝ))) <
      ‖(∫ y, y ∂P) - subgaussianMeanEstimator n m δ (fun i ↦ X i ω)‖} =
      (Measure.pi fun _ : Fin m ↦ P).real S := by
    rw [← hmap, Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hmeas_X hS_meas]; rfl
  rw [hEq]
  exact subgaussianMeanEstimator_rate hδ0 hδ1 hm hP2

end RateTheorem

/-! ### One-Sample Impossibility Counterexample and Standard-Gaussian Witness -/

section SharpnessAndWitness

/-- **One-sample impossibility (sharpness of sample-size dependence on `log (1 / δ)`)**.
For every dimension `n ≥ 1`, constant `C ≥ 0`, and failure probability `δ ∈ (0, 1 / 4)` satisfying
`C * (√(2 * δ) + √(2 * δ * log (1 / δ))) < 1 - 2 * δ`, no estimator
`L : (Fin 1 → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)` can achieve the sub-Gaussian
mean-estimation error bound uniformly over all finite-second-moment Borel probability measures on
`EuclideanSpace ℝ (Fin n)` from a single sample (`m = 1`). -/
theorem not_subgaussianMeanEstimator_one_sample {n : ℕ} (hn : 1 ≤ n) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hsmall : C * (Real.sqrt (2 * δ) + Real.sqrt (2 * δ * Real.log (1 / δ))) < 1 - 2 * δ)
    (L : (Fin 1 → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)) :
    ¬ ∀ (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P],
      MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P →
      (Measure.pi fun _ : Fin 1 ↦ P).real
        {x | C * (Real.sqrt ((TauCeti.covMatrix P).trace / ((1 : ℕ) : ℝ)) +
            Real.sqrt (covOpNorm P * Real.log (1 / δ) / ((1 : ℕ) : ℝ))) <
          ‖(∫ y, y ∂P) - L x‖} ≤ δ := by
  intro hL
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  let P₀ : Measure (EuclideanSpace ℝ (Fin n)) := Measure.dirac 0
  have hP₀_mem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P₀ :=
    MemLp.of_bound aestronglyMeasurable_id 0 (by simp [P₀])
  have hP₀_mean : ∫ y, y ∂P₀ = 0 := by simp [P₀]
  have hP₀_tr : (TauCeti.covMatrix P₀).trace = 0 := by
    rw [trace_covMatrix_eq hP₀_mem, hP₀_mean]; simp [P₀]
  have hP₀_op : covOpNorm P₀ = 0 :=
    le_antisymm ((covOpNorm_le_trace_covMatrix hP₀_mem).trans_eq hP₀_tr) (covOpNorm_nonneg P₀)
  have hL0 : L (fun _ ↦ 0) = 0 := by
    by_contra hne
    have h0_in : (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n))) ∈
        {x | C * (Real.sqrt ((TauCeti.covMatrix P₀).trace / ((1 : ℕ) : ℝ)) +
          Real.sqrt (covOpNorm P₀ * Real.log (1 / δ) / ((1 : ℕ) : ℝ))) <
        ‖(∫ y, y ∂P₀) - L x‖} := by
      simp only [mem_ofPred_eq, hP₀_tr, hP₀_op, hP₀_mean, zero_div, zero_mul, Real.sqrt_zero,
        add_zero, mul_zero, zero_sub, norm_neg, norm_pos_iff]
      exact hne
    have hset : ({(fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n)))} :
        Set (Fin 1 → EuclideanSpace ℝ (Fin n))) =
        Set.univ.pi (fun _ ↦ {(0 : EuclideanSpace ℝ (Fin n))}) := by
      ext x; simp [funext_iff]
    have hpi0 : (Measure.pi fun _ : Fin 1 ↦ P₀).real
        {(fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n)))} = 1 := by
      rw [Measure.real, hset, Measure.pi_pi]; simp [P₀]
    linarith [hpi0 ▸ (measureReal_mono (Set.singleton_subset_iff.mpr h0_in)).trans (hL P₀ hP₀_mem)]
  let P₁ : Measure (EuclideanSpace ℝ (Fin n)) :=
    ENNReal.ofReal (2 * δ) • Measure.dirac 0 + ENNReal.ofReal (1 - 2 * δ) • Measure.dirac e₀
  have hP₁_prob : IsProbabilityMeasure P₁ := ⟨by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
      mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    norm_num⟩
  have hP₁_mem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P₁ := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    rw [ae_iff]
    have hnull : P₁ ({(0 : EuclideanSpace ℝ (Fin n)), e₀}ᶜ) = 0 := by simp [P₁]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx ⊢
    exact ⟨fun h ↦ by subst h; simp at hx, fun h ↦ by subst h; simp [he₀_norm] at hx⟩
  have hP₁_mean : ∫ y, y ∂P₁ = (1 - 2 * δ) • e₀ := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - 2 * δ)]
  have hP₁_tr : (TauCeti.covMatrix P₁).trace ≤ 2 * δ := by
    rw [trace_covMatrix_eq hP₁_mem, hP₁_mean,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * δ),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - 2 * δ)]
    have hn1 : ‖(0 : EuclideanSpace ℝ (Fin n)) - (1 - 2 * δ) • e₀‖ = 1 - 2 * δ := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
    have hn2 : ‖e₀ - (1 - 2 * δ) • e₀‖ = 2 * δ := by
      rw [show e₀ - (1 - 2 * δ) • e₀ = (2 * δ) • e₀ by rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
    rw [hn1, hn2, smul_eq_mul, smul_eq_mul]; nlinarith
  have hP₁_op : covOpNorm P₁ ≤ 2 * δ := (covOpNorm_le_trace_covMatrix hP₁_mem).trans hP₁_tr
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have h0_in1 : (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n))) ∈
      {x | C * (Real.sqrt ((TauCeti.covMatrix P₁).trace / ((1 : ℕ) : ℝ)) +
        Real.sqrt (covOpNorm P₁ * Real.log (1 / δ) / ((1 : ℕ) : ℝ))) <
      ‖(∫ y, y ∂P₁) - L x‖} := by
    simp only [mem_ofPred_eq, Nat.cast_one, div_one, hP₁_mean, hL0, sub_zero, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - 2 * δ), he₀_norm, mul_one]
    have h1 := Real.sqrt_le_sqrt hP₁_tr
    have h2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hP₁_op hlog_nn)
    linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC]
  have hset1 : ({(fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n)))} :
      Set (Fin 1 → EuclideanSpace ℝ (Fin n))) =
      Set.univ.pi (fun _ ↦ {(0 : EuclideanSpace ℝ (Fin n))}) := by
    ext x; simp [funext_iff]
  have hpi1 : (Measure.pi fun _ : Fin 1 ↦ P₁).real
      {(fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n)))} = 2 * δ := by
    rw [Measure.real, hset1, Measure.pi_pi]
    simp [P₁, he₀_ne.symm]
    linarith
  linarith [hpi1 ▸ (measureReal_mono (Set.singleton_subset_iff.mpr h0_in1)).trans (hL P₁ hP₁_mem)]

/-- For every dimension `n ≥ 1` and constant `C ≥ 0`, there exists an explicit confidence level
`δ ∈ (0, 1 / 4)` where no one-sample estimator achieves the sub-Gaussian mean-estimation bound
with constant `C` uniformly over all finite-second-moment Borel probability measures. -/
theorem exists_delta_not_subgaussianMeanEstimator_one_sample {n : ℕ} (hn : 1 ≤ n)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ L : (Fin 1 → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n),
        ¬ ∀ (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P],
          MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 P →
          (Measure.pi fun _ : Fin 1 ↦ P).real
            {x | C * (Real.sqrt ((TauCeti.covMatrix P).trace / ((1 : ℕ) : ℝ)) +
                Real.sqrt (covOpNorm P * Real.log (1 / δ) / ((1 : ℕ) : ℝ))) <
              ‖(∫ y, y ∂P) - L x‖} ≤ δ := by
  let t : ℝ := max 2 (16 * C + 4)
  have ht2 : 2 ≤ t := le_max_left _ _
  have htC : 16 * C + 4 ≤ t := le_max_right _ _
  have ht_pos : 0 < t := by linarith
  have ht_sq : 4 ≤ t ^ 2 := by nlinarith
  let δ : ℝ := (t ^ 4)⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ < 1 / 4 := by
    have ht4 : (4 : ℝ) < t ^ 4 := by nlinarith
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) ht4
  have hlog : Real.log (1 / δ) ≤ 4 * t := by
    rw [show 1 / δ = t ^ 4 by simp [δ], Real.log_pow]
    have hlt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    push_cast; linarith
  have hsq1 : Real.sqrt (2 * δ) ≤ 2 / t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, show 2 * δ = 2 / t ^ 4 by simp [δ, div_eq_mul_inv],
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsq2 : Real.sqrt (2 * δ * Real.log (1 / δ)) ≤ 3 / t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hprod : 2 * δ * Real.log (1 / δ) ≤ 8 / t ^ 3 :=
      (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
        (by simp only [δ]; field_simp; ring)
    refine hprod.trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsmall : C * (Real.sqrt (2 * δ) + Real.sqrt (2 * δ * Real.log (1 / δ))) < 1 - 2 * δ := by
    have h5 : C * (Real.sqrt (2 * δ) + Real.sqrt (2 * δ * Real.log (1 / δ))) ≤ 5 * C / t := by
      rw [← show C * (2 / t + 3 / t) = 5 * C / t by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2) hC
    have h5lt : 5 * C / t < 1 / 2 := (div_lt_iff₀ ht_pos).mpr (by linarith)
    linarith
  exact ⟨δ, ⟨hδ0, hδ4⟩, fun L ↦ not_subgaussianMeanEstimator_one_sample hn hC hδ0 hδ4 hsmall L⟩

/-- **Nontrivial standard-Gaussian witness** in dimension `n = 2` with confidence level `δ = 1 / 4`
(exercising the Lugosi–Mendelson tournament branch) and sample size `m = 100`: the standard
Gaussian measure on `EuclideanSpace ℝ (Fin 2)` has mean `0`, covariance trace `2`, spectral norm
`1`, and satisfies the explicit high-probability rate bound. -/
theorem exists_subgaussianMeanEstimator_stdGaussian_witness :
    let P := stdGaussian (EuclideanSpace ℝ (Fin 2))
    (∫ y, y ∂P = 0) ∧
    (TauCeti.covMatrix P).trace = 2 ∧
    covOpNorm P = 1 ∧
    (Measure.pi fun _ : Fin 100 ↦ P).real
      {x | 100 * (Real.sqrt ((2 : ℝ) / 100) + Real.sqrt (Real.log 4 / 100)) <
        ‖subgaussianMeanEstimator 2 100 (1 / 4) x‖} ≤ 1 / 4 := by
  intro P
  have hgauss : HasGaussianLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) P :=
    IsGaussian.hasGaussianLaw_id
  have hP2 : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 P :=
    hgauss.memLp_two
  have hmean : ∫ y, y ∂P = 0 := integral_id_stdGaussian
  have hvar : ∀ v : EuclideanSpace ℝ (Fin 2), Var[fun x ↦ ⟪v, x⟫; P] = ‖v‖ ^ 2 := fun v ↦ by
    have hmean_v : ∫ x, ⟪v, x⟫ ∂P = 0 := by
      simpa [id_eq, hmean] using (innerSL ℝ v).integral_comp_comm (hP2.integrable one_le_two)
    have hae : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, x⟫) P :=
      (continuous_const.inner continuous_id).measurable.aemeasurable
    rw [variance_eq_integral hae, hmean_v]
    simpa only [sub_zero] using TauCeti.Probability.integral_sq_inner_stdGaussian v
  have hop : covOpNorm P = 1 := by
    rw [covOpNorm_eq_iSup_sphere (by omega) hP2]
    have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      nonempty_sphere_euclideanSpace (by omega)
    rw [show (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          Var[fun x ↦ ⟪(v : EuclideanSpace ℝ (Fin 2)), x⟫; P]) = fun _ ↦ (1 : ℝ) from
        funext fun v ↦ by rw [hvar v, norm_eq_of_mem_sphere v, one_pow], ciSup_const]
  have htr : (TauCeti.covMatrix P).trace = 2 := by
    rw [trace_covMatrix_eq hP2, hmean]
    simp_rw [sub_zero, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [integral_finsetSum Finset.univ]
    · have hcoord : ∀ i : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 2), (x i) ^ 2 ∂P = 1 := fun i ↦ by
        have h1 := TauCeti.Probability.integral_sq_inner_stdGaussian
          (EuclideanSpace.single i (1 : ℝ))
        rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
            ⟪EuclideanSpace.single i (1 : ℝ), x⟫ ^ 2) = fun x ↦ (x i) ^ 2 from
          funext fun x ↦ by simp [EuclideanSpace.inner_single_left]] at h1
        simpa using h1
      simp [hcoord]
    · intro i _
      have hmem_i := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp_memLp' hP2
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hmem_i.aestronglyMeasurable).mp hmem_i
  have hm : 64 * Real.log (1 / (1 / 4 : ℝ)) + 2 ≤ ((100 : ℕ) : ℝ) := by
    rw [show (1 / (1 / 4 : ℝ)) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hrate := subgaussianMeanEstimator_rate (n := 2) (m := 100) (δ := 1 / 4)
    (by norm_num) (by norm_num) hm hP2
  rw [htr, hop, hmean, show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num, one_mul] at hrate
  simp only [Nat.cast_ofNat, zero_sub, norm_neg] at hrate
  exact ⟨hmean, htr, hop, hrate⟩

end SharpnessAndWitness

end ProbabilityTheory
