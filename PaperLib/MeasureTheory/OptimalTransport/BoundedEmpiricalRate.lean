module

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.MeasureTheory.OptimalTransport.DyadicMultiscale
import PaperLib.Probability.Concentration.BoundedDifferences
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Bounded-Support Empirical $W_1$ Convergence Rates and Concentration

Non-asymptotic expectation and sub-Gaussian concentration bounds for the empirical $1$-Wasserstein
distance `TauCeti.wassersteinEDist 1 μ (empiricalMeasureOfFintype x)` of Borel probability laws `μ`
supported on a measurable set `S` of diameter at most `D`:

1. **Disjoint-partition Cauchy--Schwarz empirical $\ell^1$ bound**: variance-sensitive binomial
   $L^1$ deviation bound and total-variation/$\ell^1$ sum bound `√(card κ / card ι)`.
2. **McDiarmid sub-Gaussian concentration on Polish spaces**: integrability of empirical $W_1$,
   one-sided/two-sided McDiarmid tail inequalities, and `(0, 1]`-quantile bounds (`D ≥ 0`).
3. **Multiscale Fournier--Guillin rates on `EuclideanSpace ℝ (Fin d)`**: explicit dimension
   rate factor/constant, expected empirical $W_1$ rates (`d ≥ 3`, `d = 2`, `d = 1`), and
   high-probability sample complexity bounds.
4. **Non-vacuity and diameter-sharpness witnesses**: symmetric two-atom lower bound `D / 2` and
   a concrete `d = 3, N = 4, D = 2, δ = 1/4` joint concentration witness.

## Main declarations

- `MeasureTheory.integral_abs_empiricalFreq_sub_measureReal_le_sqrt`,
  `MeasureTheory.integral_sum_abs_empiricalFreq_sub_measureReal_le`,
  `MeasureTheory.integral_sum_abs_measure_toReal_sub_empiricalMeasureOfFintype_le`
- `MeasureTheory.integrable_wassersteinEDist_one_empirical_of_support_diam_le`,
  `MeasureTheory.measureReal_wassersteinEDist_one_empirical_ge_integral_add_le`,
  `MeasureTheory.measureReal_abs_wassersteinEDist_one_empirical_sub_integral_ge_le`,
  `MeasureTheory.measureReal_wassersteinEDist_one_empirical_gt_integral_add_le`,
  `MeasureTheory.measureReal_wassersteinEDist_one_empirical_gt_integral_add_sqrt_div_le`
- `MeasureTheory.empiricalWassersteinRateFactor`, `MeasureTheory.empiricalWassersteinRateConst`,
  `MeasureTheory.integral_wassersteinEDist_one_empirical_le_all_dim`,
  `MeasureTheory.integral_wassersteinEDist_one_empirical_le_of_ge_three`,
  `MeasureTheory.integral_wassersteinEDist_one_empirical_le_of_eq_two`,
  `MeasureTheory.integral_wassersteinEDist_one_empirical_le_of_eq_one`,
  `MeasureTheory.measureReal_wassersteinEDist_one_empirical_gt_const_le_all_dim`,
  `MeasureTheory.measureReal_wassersteinEDist_one_empirical_gt_le_of_ge_three`,
  `MeasureTheory.measureReal_wassersteinEDist_one_empirical_gt_sqrt_div_le_of_ge_three`,
  `MeasureTheory.measureReal_wassersteinEDist_one_empirical_gt_le_all_dim`,
  `MeasureTheory.measureReal_wassersteinEDist_one_empirical_gt_sqrt_div_le_all_dim`
- `MeasureTheory.exists_twoPoint_empirical_w1_diameter_lower_bound`,
  `MeasureTheory.exists_bounded_empirical_w1_concentration_witness`
-/

public section

noncomputable section

open Function Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Disjoint-partition Cauchy--Schwarz empirical $\ell^1$ bound -/

section DisjointPartitionL1

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Integrable (fun ω ↦ g ω ^ 2) P)
    (hg1 : Integrable g P) : ∫ ω, |g ω| ∂P ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let m : ℝ := ∫ ω, |g ω| ∂P
  have h0 : 0 ≤ ∫ ω, (|g ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ ω, (|g ω| - m) ^ 2 = (g ω ^ 2 - 2 * m * |g ω|) + m ^ 2 := fun ω ↦ by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hpt] at h0
  have hsub : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * |g ω|) P := hg.sub (hg1.abs.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _), integral_sub hg (hg1.abs.const_mul (2 * m)),
    integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul] at h0
  exact Real.le_sqrt_of_sq_le (by dsimp only [m] at h0 ⊢; linarith)

private lemma sum_sqrt_le_sqrt_card_mul_sum {κ : Type*} [Fintype κ] {a : κ → ℝ}
    (ha : ∀ k, 0 ≤ a k) :
    ∑ k : κ, Real.sqrt (a k) ≤ Real.sqrt ((Fintype.card κ : ℝ) * ∑ k : κ, a k) := by
  let b : κ → ℝ := fun k ↦ Real.sqrt (a k)
  have hdiff : 0 ≤ ∑ j : κ, ∑ k : κ, (b j - b k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpt : ∀ j k : κ, (b j - b k) ^ 2 = b j ^ 2 - 2 * (b j * b k) + b k ^ 2 := fun _ _ ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hdiff
  have hcross : (∑ j : κ, b j * ∑ k : κ, b k) = (∑ k : κ, b k) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  have hsq : ∀ k : κ, b k ^ 2 = a k := fun k ↦ Real.sq_sqrt (ha k)
  simp_rw [hcross, hsq] at hdiff
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma integrable_abs_empiricalFreq_sub {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Set X} (hA : MeasurableSet A) :
    Integrable (fun x : ι → X ↦
      |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, A.indicator 1 (x j)) - μ.real A|)
      (Measure.pi fun _ : ι ↦ μ) := by
  have hm : Measurable fun x : ι → X ↦
      |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, A.indicator 1 (x j)) - μ.real A| :=
    continuous_abs.measurable.comp (((Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator hA).comp (measurable_pi_apply j)).const_mul _).sub
      measurable_const)
  refine (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  have hp1 : μ.real A ≤ 1 := by
    simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
      measureReal_mono (μ := μ) (subset_univ A)
  have hf0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, A.indicator (1 : X → ℝ) (x j) :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ by by_cases h : x j ∈ A <;> simp [h])
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hf1 : (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, A.indicator (1 : X → ℝ) (x j) ≤ 1 := by
    have hs : ∑ j : ι, A.indicator (1 : X → ℝ) (x j) ≤ Fintype.card ι :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
        by_cases h : x j ∈ A <;> simp [h]).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hn.le)).trans_eq (inv_mul_cancel₀ hn.ne')
  exact ⟨by linarith [@measureReal_nonneg _ _ μ A], by linarith [@measureReal_nonneg _ _ μ A]⟩

/-- **Variance-sensitive binomial $L^1$ bound.** For any measurable set `A`, the expected absolute
deviation of the empirical frequency of `A` from `μ.real A` under `Measure.pi (fun _ : ι ↦ μ)` is
at most `√(μ.real A * (1 - μ.real A) / card ι)`. -/
private theorem integral_abs_empiricalFreq_sub_measureReal_le_sqrt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Set X} (hA : MeasurableSet A) :
    ∫ x : ι → X, |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, A.indicator 1 (x j)) - μ.real A|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      Real.sqrt (μ.real A * (1 - μ.real A) / (Fintype.card ι : ℝ)) := by
  classical
  let P : Measure (ι → X) := Measure.pi fun _ : ι ↦ μ
  let p : ℝ := μ.real A
  let f : X → ℝ := fun y ↦ A.indicator 1 y - p
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    simpa only [p, Measure.real_def, measure_univ, ENNReal.toReal_one] using
      measureReal_mono (μ := μ) (subset_univ A)
  have hf_meas : Measurable f := (measurable_const.indicator hA).sub measurable_const
  have hf_bd : ∀ y, |f y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ A
    · simp only [f, indicator_of_mem hy, Pi.one_apply, abs_le]; exact ⟨by linarith, by linarith⟩
    · simpa only [f, indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hp0] using hp1
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bd y)
  have hf_sq_int : Integrable (fun y ↦ f y ^ 2) μ :=
    (integrable_const (1 : ℝ)).mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf_bd y) 2)
  have hind_int : Integrable (A.indicator (1 : X → ℝ)) μ :=
    (integrable_indicator_iff hA).2 (integrableOn_const (hs := measure_ne_top μ A))
  have hf_mean : ∫ y, f y ∂μ = 0 := by
    rw [integral_sub hind_int (integrable_const p), integral_indicator_one hA, integral_const]
    simp [Measure.real_def, p]
  have hf_var : ∫ y, f y ^ 2 ∂μ = p * (1 - p) := by
    have hpt : ∀ y, f y ^ 2 = (1 - 2 * p) * A.indicator 1 y + p ^ 2 := fun y ↦ by
      by_cases hy : y ∈ A <;> simp [f, hy]; ring
    simp_rw [hpt]
    rw [integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one hA, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, p]; ring
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  let g : (ι → X) → ℝ := fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, f (x j)
  have hg_eq : ∀ x : ι → X,
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, A.indicator 1 (x j)) - μ.real A = g x := fun x ↦ by
    simp only [g, f, p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  simp_rw [hg_eq]
  have hg_int : Integrable g P :=
    (integrable_finsetSum _ fun j _ ↦ integrable_comp_eval hf_int).const_mul _
  have hprod_int : ∀ j k : ι, Integrable (fun x : ι → X ↦ f (x j) * f (x k)) P := fun j k ↦
    (integrable_const (1 : ℝ)).mono' (((hf_meas.comp (measurable_pi_apply j)).mul
      (hf_meas.comp (measurable_pi_apply k))).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [mul_one] using
          mul_le_mul (hf_bd (x j)) (hf_bd (x k)) (abs_nonneg _) zero_le_one)
  have hg_sq_eq : ∀ x : ι → X,
      g x ^ 2 = ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ j : ι, ∑ k : ι, f (x j) * f (x k) := fun x ↦ by
    dsimp only [g]; rw [mul_pow, sq, sq]; congr 1; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  have hg_sq_int : Integrable (fun x : ι → X ↦ g x ^ 2) P := by
    simp_rw [hg_sq_eq]
    exact (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k).const_mul _
  have hcross : ∀ j k : ι, j ≠ k → ∫ x : ι → X, f (x j) * f (x k) ∂P = 0 := fun j k hjk ↦ by
    let h : ι → X → ℝ := fun i y ↦ if i = j then f y else if i = k then f y else 1
    have hpt : ∀ x : ι → X, f (x j) * f (x k) = ∏ i : ι, h i (x i) := fun x ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _
          (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]
      have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, h i (x i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          simp [h, (Finset.mem_erase.1 hi).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1]
      simp [h, hjk.symm, hrest]
    simp_rw [hpt, P, integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h, hf_mean])
  have hg_var : ∫ x : ι → X, g x ^ 2 ∂P = p * (1 - p) / (Fintype.card ι : ℝ) := by
    simp_rw [hg_sq_eq]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k]
    have hsum : ∑ j : ι, ∫ x : ι → X, ∑ k : ι, f (x j) * f (x k) ∂P =
        ∑ _j : ι, ∫ y, f y ^ 2 ∂μ := Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_finsetSum _ fun k _ ↦ hprod_int j k,
        Finset.sum_eq_single j (fun k _ hkj ↦ hcross j k hkj.symm) (by simp)]
      simp_rw [← sq]
      exact integral_comp_eval (μ := fun _ : ι ↦ μ) hf_sq_int.aestronglyMeasurable
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf_var]; field_simp [hn_pos.ne']
  exact (integral_abs_le_sqrt_integral_sq P hg_sq_int hg_int).trans_eq (by rw [hg_var])

/-- **Disjoint-partition Cauchy--Schwarz empirical $\ell^1$ bound.** Over any finite pairwise
disjoint measurable family `Q : κ → Set X`, the expected $\ell^1$ deviation of empirical cell
frequencies from `μ.real (Q k)` under `Measure.pi (fun _ : ι ↦ μ)` is bounded by
`√(card κ / card ι)`. -/
theorem integral_sum_abs_empiricalFreq_sub_measureReal_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {Q : κ → Set X} (hQ_meas : ∀ k, MeasurableSet (Q k)) (hQ_disj : Pairwise (Disjoint on Q)) :
    ∫ x : ι → X,
        ∑ k : κ, |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (Q k).indicator 1 (x j)) - μ.real (Q k)|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card ι : ℝ)) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [integral_finsetSum _ fun k _ ↦ integrable_abs_empiricalFreq_sub μ (hQ_meas k)]
  have hcell : ∀ k : κ,
      ∫ x : ι → X, |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (Q k).indicator 1 (x j)) - μ.real (Q k)|
        ∂(Measure.pi fun _ : ι ↦ μ) ≤
        Real.sqrt (μ.real (Q k)) / Real.sqrt (Fintype.card ι : ℝ) := fun k ↦ by
    have hp_le : μ.real (Q k) * (1 - μ.real (Q k)) ≤ μ.real (Q k) := by
      nlinarith [sq_nonneg (μ.real (Q k))]
    refine (integral_abs_empiricalFreq_sub_measureReal_le_sqrt μ (hQ_meas k)).trans ?_
    exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hp_le hn_pos.le)).trans_eq
      (Real.sqrt_div measureReal_nonneg _)
  have hsum_prob : ∑ k : κ, μ.real (Q k) ≤ 1 := by
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ (Q k)),
      ← measure_biUnion_finset (fun i _ j _ hij ↦ hQ_disj hij) (fun k _ ↦ hQ_meas k)]
    exact (ENNReal.toReal_mono (measure_ne_top μ univ)
      (measure_mono (subset_univ _))).trans_eq (by simp)
  calc ∑ k : κ, ∫ x : ι → X,
        |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (Q k).indicator 1 (x j)) - μ.real (Q k)|
          ∂(Measure.pi fun _ : ι ↦ μ)
      ≤ (∑ k : κ, Real.sqrt (μ.real (Q k))) / Real.sqrt (Fintype.card ι : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_le_sum fun k _ ↦ hcell k
    _ ≤ Real.sqrt ((Fintype.card κ : ℝ) * ∑ k : κ, μ.real (Q k)) /
          Real.sqrt (Fintype.card ι : ℝ) :=
        div_le_div_of_nonneg_right (sum_sqrt_le_sqrt_card_mul_sum fun _ ↦ measureReal_nonneg)
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((Fintype.card κ : ℝ) * 1) / Real.sqrt (Fintype.card ι : ℝ) :=
        div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_prob (Nat.cast_nonneg _)))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card ι : ℝ)) := by
        rw [mul_one, ← Real.sqrt_div (Nat.cast_nonneg _)]

/-- Empirical-measure cell-discrepancy form of
`MeasureTheory.integral_sum_abs_empiricalFreq_sub_measureReal_le`. -/
theorem integral_sum_abs_measure_toReal_sub_empiricalMeasureOfFintype_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {Q : κ → Set X}
    (hQ_meas : ∀ k, MeasurableSet (Q k)) (hQ_disj : Pairwise (Disjoint on Q)) :
    ∫ x : ι → X, ∑ k : κ, |(μ (Q k)).toReal -
        ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) (Q k)).toReal|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card ι : ℝ)) := by
  have hpt : ∀ (x : ι → X) (k : κ),
      |(μ (Q k)).toReal -
          ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) (Q k)).toReal| =
        |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (Q k).indicator (1 : X → ℝ) (x j)) - μ.real (Q k)| :=
    fun x k ↦ by
      rw [abs_sub_comm, TauCeti.Probability.empiricalMeasureOfFintype_apply (hQ_meas k),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun j _ ↦ by by_cases hx : x j ∈ Q k <;> simp [hx]), Measure.real_def]
      have hs : ∑ j : ι, ((Q k).indicator (1 : X → ℝ≥0∞) (x j)).toReal =
          ∑ j : ι, (Q k).indicator (1 : X → ℝ) (x j) :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hx : x j ∈ Q k <;> simp [hx]
      rw [hs]
  simp_rw [hpt]
  exact integral_sum_abs_empiricalFreq_sub_measureReal_le μ hQ_meas hQ_disj

end DisjointPartitionL1

/-! ### 2. McDiarmid sub-Gaussian concentration for empirical $W_1$ on bounded support -/

section McDiarmidEmpiricalW1

private def supportClamp {X : Type*} (S : Set X) (x₀ x : X) : X :=
  have := Classical.propDecidable (x ∈ S)
  if x ∈ S then x else x₀

private lemma measurable_supportClamp {X : Type*} [MeasurableSpace X] {S : Set X}
    (hS_meas : MeasurableSet S) (x₀ : X) : Measurable (supportClamp S x₀) := by
  classical
  have heq : supportClamp S x₀ = fun x ↦ if x ∈ S then x else x₀ := rfl
  rw [heq]; exact Measurable.ite hS_meas measurable_id measurable_const

private lemma supportClamp_mem {X : Type*} {S : Set X} {x₀ : X} (hx₀ : x₀ ∈ S) (x : X) :
    supportClamp S x₀ x ∈ S := by
  classical dsimp only [supportClamp]; split_ifs with hx; exacts [hx, hx₀]

private lemma supportClamp_of_mem {X : Type*} {S : Set X} {x₀ x : X} (hx : x ∈ S) :
    supportClamp S x₀ x = x := by
  classical dsimp only [supportClamp]; simp [hx]

private lemma ae_forall_mem_of_compl_null {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (ι : Type*) [Fintype ι] {S : Set X} (hS_meas : MeasurableSet S)
    (hsupp : μ Sᶜ = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ μ), ∀ i : ι, x i ∈ S := by
  rw [ae_iff]
  have hset : {x : ι → X | ¬∀ i : ι, x i ∈ S} = ⋃ i : ι, (fun x : ι → X ↦ x i) ⁻¹' Sᶜ := by
    ext x; simp [not_forall]
  rw [hset]; refine measure_iUnion_null fun i ↦ ?_
  rwa [(measurePreserving_eval (fun _ : ι ↦ μ) i).measure_preimage hS_meas.compl.nullMeasurableSet]

section PolishSupport

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma wassersteinEDist_one_empiricalMeasureOfFintype_le_sum
    {ι : Type*} [Fintype ι] [Nonempty ι] (y y' : ι → X) :
    TauCeti.wassersteinEDist 1 (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)
      (TauCeti.Probability.empiricalMeasureOfFintype y' : Measure X) ≤
      ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : ι, edist (y j) (y' j) := by
  let z : ι → X × X := fun j ↦ (y j, y' j)
  let π : Measure (X × X) := (TauCeti.Probability.empiricalMeasureOfFintype z : Measure (X × X))
  have hπ : TauCeti.IsCoupling π (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)
      (TauCeti.Probability.empiricalMeasureOfFintype y' : Measure X) :=
    ⟨by change π.map Prod.fst = _; rw [← ProbabilityMeasure.toMeasure_map,
          TauCeti.Probability.map_empiricalMeasureOfFintype measurable_fst z]; rfl,
     by change π.map Prod.snd = _; rw [← ProbabilityMeasure.toMeasure_map,
          TauCeti.Probability.map_empiricalMeasureOfFintype measurable_snd z]; rfl⟩
  refine (TauCeti.wassersteinEDist_le hπ 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  exact (TauCeti.Probability.lintegral_empiricalMeasureOfFintype measurable_edist).le

private lemma wassersteinEDist_one_dirac_le_of_support_diam (μ : Measure X)
    [IsProbabilityMeasure μ] {S : Set X} (hsupp : μ Sᶜ = 0) {x₀ : X} (hx₀ : x₀ ∈ S) {D : ℝ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    TauCeti.wassersteinEDist 1 μ (Measure.dirac x₀) ≤ ENNReal.ofReal D := by
  have hm : Measurable fun x : X ↦ edist x x₀ :=
    measurable_edist.comp (measurable_id.prodMk measurable_const)
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 1 μ x₀,
    eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  have hmem : ∀ᵐ y ∂μ, y ∈ S := ae_iff.2 hsupp
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal D) (hmem.mono fun y hy ↦ ?_)).trans_eq
    (by simp)
  rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hD y hy x₀ hx₀)

private lemma wassersteinEDist_one_clamped_ne_top (μ : Measure X) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X} (hsupp : μ Sᶜ = 0) {x₀ : X} (hx₀ : x₀ ∈ S)
    {D : ℝ} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (x : ι → X) :
    TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (supportClamp S x₀ ∘ x) : Measure X) ≠ ∞ := by
  have h1 := wassersteinEDist_one_dirac_le_of_support_diam μ hsupp hx₀ hD
  have hm : Measurable fun y : X ↦ edist x₀ y :=
    measurable_edist.comp (measurable_const.prodMk measurable_id)
  have h2 : TauCeti.wassersteinEDist 1 (Measure.dirac x₀)
      (TauCeti.Probability.empiricalMeasureOfFintype (supportClamp S x₀ ∘ x) : Measure X) ≤
      ENNReal.ofReal D := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1 x₀,
      eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype hm]
    have hs : ∑ j : ι, edist x₀ (supportClamp S x₀ (x j)) ≤ ∑ _j : ι, ENNReal.ofReal D :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hD x₀ hx₀ _ (supportClamp_mem hx₀ (x j)))
    refine (mul_le_mul_right hs _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  exact (((TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ (Measure.dirac x₀) _).trans
    (add_le_add h1 h2)).trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne

private lemma hasBoundedDifferences_clamped_wassersteinEDist_one (μ : Measure X)
    [IsProbabilityMeasure μ] (ι : Type*) [Fintype ι] [Nonempty ι] {S : Set X} (hsupp : μ Sᶜ = 0)
    {x₀ : X} (hx₀ : x₀ ∈ S) {D : ℝ} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ProbabilityTheory.HasBoundedDifferences
      (fun x : ι → X ↦ (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (supportClamp S x₀ ∘ x) : Measure X)).toReal)
      (fun _ : ι ↦ D / (Fintype.card ι : ℝ)) := by
  classical
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD x₀ hx₀ x₀ hx₀)
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [ProbabilityTheory.hasBoundedDifferences_iff]; intro i x x' hxx'
  have hstep : ∀ (u u' : ι → X), (∀ j, j ≠ i → u j = u' j) →
      TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasureOfFintype (supportClamp S x₀ ∘ u) : Measure X)
        (TauCeti.Probability.empiricalMeasureOfFintype (supportClamp S x₀ ∘ u') : Measure X) ≤
        ENNReal.ofReal (D / (Fintype.card ι : ℝ)) := fun u u' huu' ↦ by
    refine (wassersteinEDist_one_empiricalMeasureOfFintype_le_sum _ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Function.comp_apply, huu' j hji]) (by simp)]
    have hed : edist (supportClamp S x₀ (u i)) (supportClamp S x₀ (u' i)) ≤ ENNReal.ofReal D := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (hD _ (supportClamp_mem hx₀ (u i)) _ (supportClamp_mem hx₀ (u' i)))
    refine (mul_le_mul_right hed _).trans_eq ?_
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hn_pos.le),
      ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
  have hhalf : ∀ (ρ₁ ρ₂ : Measure X) [IsFiniteMeasure ρ₁],
      TauCeti.wassersteinEDist 1 μ ρ₁ ≠ ∞ →
      TauCeti.wassersteinEDist 1 ρ₁ ρ₂ ≤ ENNReal.ofReal (D / (Fintype.card ι : ℝ)) →
      (TauCeti.wassersteinEDist 1 μ ρ₂).toReal - (TauCeti.wassersteinEDist 1 μ ρ₁).toReal ≤
        D / (Fintype.card ι : ℝ) := fun ρ₁ ρ₂ _ hf₁ h₁₂ ↦ by
    have htri := (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ ρ₁ ρ₂).trans
      (add_le_add le_rfl h₁₂)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf₁, ENNReal.ofReal_ne_top⟩) htri
    rw [ENNReal.toReal_add hf₁ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg hD0 hn_pos.le)] at htr; linarith
  exact abs_sub_le_iff.2
    ⟨hhalf _ _ (wassersteinEDist_one_clamped_ne_top μ hsupp hx₀ hD x')
      (hstep x' x fun j hj ↦ (hxx' j hj).symm),
     hhalf _ _ (wassersteinEDist_one_clamped_ne_top μ hsupp hx₀ hD x) (hstep x x' hxx')⟩

private lemma measurable_clamped_wassersteinEDist_one (μ : Measure X) [IsProbabilityMeasure μ]
    (ι : Type*) [Fintype ι] [Nonempty ι] {S : Set X} (hS_meas : MeasurableSet S) (x₀ : X) :
    Measurable fun x : ι → X ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (supportClamp S x₀ ∘ x) : Measure X)).toReal :=
  (measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 μ).comp
    (measurable_pi_iff.2 fun i ↦ (measurable_supportClamp hS_meas x₀).comp (measurable_pi_apply i))

omit [PolishSpace X] [BorelSpace X] in
private lemma clamped_wassersteinEDist_one_ae_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (ι : Type*) [Fintype ι] [Nonempty ι] {S : Set X} (hS_meas : MeasurableSet S)
    (hsupp : μ Sᶜ = 0) (x₀ : X) :
    (fun x : ι → X ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype
        (supportClamp S x₀ ∘ x) : Measure X)).toReal) =ᵐ[Measure.pi fun _ : ι ↦ μ]
    (fun x : ι → X ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal) := by
  filter_upwards [ae_forall_mem_of_compl_null μ ι hS_meas hsupp] with x hx
  rw [show supportClamp S x₀ ∘ x = x from funext fun i ↦ supportClamp_of_mem (hx i)]

/-- Integrability of `(wassersteinEDist 1 μ (empiricalMeasureOfFintype x)).toReal` under
`Measure.pi (fun _ : ι ↦ μ)` when `μ` is supported on a measurable set `S` of finite diameter. -/
theorem integrable_wassersteinEDist_one_empirical_of_support_diam_le (μ : Measure X)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X}
    (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty) (hsupp : μ Sᶜ = 0) {D : ℝ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    Integrable (fun x : ι → X ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal)
      (Measure.pi fun _ : ι ↦ μ) := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  exact ((hasBoundedDifferences_clamped_wassersteinEDist_one μ ι hsupp hx₀ hD).integrable
    (fun _ : ι ↦ μ) (measurable_clamped_wassersteinEDist_one μ ι hS_meas x₀)).congr
    (clamped_wassersteinEDist_one_ae_eq μ ι hS_meas hsupp x₀)

private lemma exp_arg_clamped_eq {ι : Type*} [Fintype ι] [Nonempty ι] {D : ℝ} (hD_pos : 0 < D)
    (ε : ℝ) :
    -2 * ε ^ 2 / (∑ _i : ι, (D / (Fintype.card ι : ℝ)) ^ 2) =
      -2 * (Fintype.card ι : ℝ) * ε ^ 2 / D ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hD_pos.ne', hn]

/-- **One-sided McDiarmid sub-Gaussian tail bound for empirical $W_1$ on bounded support.** -/
theorem measureReal_wassersteinEDist_one_empirical_ge_integral_add_le (μ : Measure X)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X}
    (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty) (hsupp : μ Sᶜ = 0) {D : ℝ} (hD_pos : 0 < D)
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι ↦ μ).real
      {x : ι → X | (∫ y : ι → X, (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal
        ∂(Measure.pi fun _ : ι ↦ μ)) + ε ≤
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2 / D ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let P : Measure (ι → X) := Measure.pi fun _ : ι ↦ μ
  let f : (ι → X) → ℝ := fun x ↦ (TauCeti.wassersteinEDist 1 μ
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal
  let fc : (ι → X) → ℝ := fun x ↦ (TauCeti.wassersteinEDist 1 μ
    (TauCeti.Probability.empiricalMeasureOfFintype (supportClamp S x₀ ∘ x) : Measure X)).toReal
  have hae : fc =ᵐ[P] f := clamped_wassersteinEDist_one_ae_eq μ ι hS_meas hsupp x₀
  have hint : ∫ y, fc y ∂P = ∫ y, f y ∂P := integral_congr_ae hae
  have hset : ({x : ι → X | (∫ y, f y ∂P) + ε ≤ f x} : Set (ι → X)) =ᵐ[P]
      {x : ι → X | ε ≤ fc x - ∫ y, fc y ∂P} := by
    filter_upwards [hae] with x hx
    rw [← hx, hint]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Measure.real_def, measure_congr hset, ← Measure.real_def]
  exact ((hasBoundedDifferences_clamped_wassersteinEDist_one μ ι hsupp hx₀
    hD).measureReal_sub_integral_ge_le (fun _ : ι ↦ μ)
    (measurable_clamped_wassersteinEDist_one μ ι hS_meas x₀) hε).trans_eq
    (by rw [exp_arg_clamped_eq hD_pos ε])

/-- **Two-sided McDiarmid sub-Gaussian tail bound for empirical $W_1$ on bounded support.** -/
theorem measureReal_abs_wassersteinEDist_one_empirical_sub_integral_ge_le (μ : Measure X)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X}
    (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty) (hsupp : μ Sᶜ = 0) {D : ℝ} (hD_pos : 0 < D)
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι ↦ μ).real
      {x : ι → X | ε ≤ |(TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal -
        ∫ y : ι → X, (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal
        ∂(Measure.pi fun _ : ι ↦ μ)|} ≤
      2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2 / D ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let P : Measure (ι → X) := Measure.pi fun _ : ι ↦ μ
  let f : (ι → X) → ℝ := fun x ↦ (TauCeti.wassersteinEDist 1 μ
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal
  let fc : (ι → X) → ℝ := fun x ↦ (TauCeti.wassersteinEDist 1 μ
    (TauCeti.Probability.empiricalMeasureOfFintype (supportClamp S x₀ ∘ x) : Measure X)).toReal
  have hae : fc =ᵐ[P] f := clamped_wassersteinEDist_one_ae_eq μ ι hS_meas hsupp x₀
  have hint : ∫ y, fc y ∂P = ∫ y, f y ∂P := integral_congr_ae hae
  have hset : ({x : ι → X | ε ≤ |f x - ∫ y, f y ∂P|} : Set (ι → X)) =ᵐ[P]
      {x : ι → X | ε ≤ |fc x - ∫ y, fc y ∂P|} := by
    filter_upwards [hae] with x hx
    rw [← hx, hint]
  rw [Measure.real_def, measure_congr hset, ← Measure.real_def]
  exact ((hasBoundedDifferences_clamped_wassersteinEDist_one μ ι hsupp hx₀
    hD).measureReal_abs_sub_integral_ge_le (fun _ : ι ↦ μ)
    (measurable_clamped_wassersteinEDist_one μ ι hS_meas x₀) hε).trans_eq
    (by rw [exp_arg_clamped_eq hD_pos ε])

private lemma wassersteinEDist_one_empirical_ae_zero_of_diam_zero (μ : Measure X)
    [IsProbabilityMeasure μ] (ι : Type*) [Fintype ι] [Nonempty ι] {S : Set X}
    (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty) (hsupp : μ Sᶜ = 0)
    (hD0 : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ μ), (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal = 0 := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hμ0 : TauCeti.wassersteinEDist 1 μ (Measure.dirac x₀) = 0 :=
    nonpos_iff_eq_zero.1 ((wassersteinEDist_one_dirac_le_of_support_diam μ hsupp hx₀
      hD0).trans_eq ENNReal.ofReal_zero)
  have hm : Measurable fun y : X ↦ edist x₀ y :=
    measurable_edist.comp (measurable_const.prodMk measurable_id)
  filter_upwards [ae_forall_mem_of_compl_null μ ι hS_meas hsupp] with x hx
  have hemp0 : TauCeti.wassersteinEDist 1 (Measure.dirac x₀)
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) = 0 := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1 x₀,
      eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype hm]
    have hsum0 : ∑ j : ι, edist x₀ (x j) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [edist_dist, le_antisymm (hD0 x₀ hx₀ (x j) (hx j)) dist_nonneg, ENNReal.ofReal_zero]
    rw [hsum0, mul_zero]
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ (Measure.dirac x₀)
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)
  rw [hμ0, hemp0, add_zero] at htri; rw [nonpos_iff_eq_zero.1 htri, ENNReal.toReal_zero]

/-- **Sharp McDiarmid `(0, 1]`-quantile bound for empirical $W_1$ (`0 ≤ D`).** -/
theorem measureReal_wassersteinEDist_one_empirical_gt_integral_add_le (μ : Measure X)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X}
    (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty) (hsupp : μ Sᶜ = 0) {D : ℝ}
    (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) :
    (Measure.pi fun _ : ι ↦ μ).real
      {x : ι → X | (∫ y : ι → X, (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal
        ∂(Measure.pi fun _ : ι ↦ μ)) +
        D * Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) <
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal} ≤ δ := by
  rcases eq_or_lt_of_le hD_nonneg with rfl | hD_pos
  · have hae0 := wassersteinEDist_one_empirical_ae_zero_of_diam_zero μ ι hS_meas hS_ne hsupp hD
    have hint0 : ∫ y : ι → X, (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal
        ∂(Measure.pi fun _ : ι ↦ μ) = 0 := by simpa using integral_congr_ae hae0
    have hnull : (Measure.pi fun _ : ι ↦ μ)
        {x : ι → X | (∫ y : ι → X, (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal
          ∂(Measure.pi fun _ : ι ↦ μ)) +
          0 * Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) <
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae0)
      rw [Set.mem_ofPred_eq, hint0, zero_mul, add_zero] at hx; exact hx.ne'
    rw [Measure.real_def, hnull, ENNReal.toReal_zero]; exact hδ_pos.le
  · have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    have hquot_nonneg : 0 ≤ Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)) :=
      div_nonneg (Real.log_nonneg (one_le_div hδ_pos |>.2 hδ_le)) (by positivity)
    let r : ℝ := D * Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))
    have hmono : (Measure.pi fun _ : ι ↦ μ).real
        {x : ι → X | (∫ y : ι → X, (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal
          ∂(Measure.pi fun _ : ι ↦ μ)) + r <
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal} ≤
        (Measure.pi fun _ : ι ↦ μ).real
        {x : ι → X | (∫ y : ι → X, (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal
          ∂(Measure.pi fun _ : ι ↦ μ)) + r ≤
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal} :=
      measureReal_mono fun _ hx ↦ by rw [Set.mem_ofPred_eq] at hx ⊢; exact hx.le
    refine hmono.trans ((measureReal_wassersteinEDist_one_empirical_ge_integral_add_le
      μ hS_meas hS_ne hsupp hD_pos hD (mul_nonneg hD_pos.le (Real.sqrt_nonneg _))).trans_eq ?_)
    have hexp : -2 * (Fintype.card ι : ℝ) * r ^ 2 / D ^ 2 = -Real.log (1 / δ) := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt hquot_nonneg]; field_simp [hD_pos.ne', hn_pos.ne']
    rw [hexp, one_div, Real.log_inv, neg_neg, Real.exp_log hδ_pos]

private lemma fluc_radius_two_le {D δ n : ℝ} (hD : 0 ≤ D) (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    D * Real.sqrt (Real.log (1 / δ) / (2 * n)) ≤ D * Real.sqrt (Real.log (1 / δ) / n) :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
    (Real.log_nonneg (one_le_div hδ0 |>.2 hδ1)) hn (by linarith))) hD

/-- Convenient `(0, 1]`-quantile bound for empirical $W_1$ with fluctuation radius
`D * √(log (1 / δ) / N)` (`0 ≤ D`). -/
theorem measureReal_wassersteinEDist_one_empirical_gt_integral_add_sqrt_div_le (μ : Measure X)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X}
    (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty) (hsupp : μ Sᶜ = 0) {D : ℝ}
    (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) :
    (Measure.pi fun _ : ι ↦ μ).real
      {x : ι → X | (∫ y : ι → X, (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal
        ∂(Measure.pi fun _ : ι ↦ μ)) + D * Real.sqrt (Real.log (1 / δ) / (Fintype.card ι : ℝ)) <
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal} ≤ δ := by
  have hr := fluc_radius_two_le hD_nonneg (Nat.cast_pos.2 (Fintype.card_pos (α := ι))) hδ_pos hδ_le
  refine (measureReal_mono fun x hx ↦ ?_).trans
    (measureReal_wassersteinEDist_one_empirical_gt_integral_add_le μ hS_meas hS_ne hsupp
      hD_nonneg hD hδ_pos hδ_le)
  rw [Set.mem_ofPred_eq] at hx ⊢; linarith

end PolishSupport

end McDiarmidEmpiricalW1

/-! ### 3. Quantitative multiscale expected empirical $W_1$ rates on `EuclideanSpace ℝ (Fin d)` -/

section MultiscaleEuclideanRate

/-- Dimension-dependent Fournier--Guillin empirical $1$-Wasserstein rate factor for sample size `N`
in ambient dimension `d`: `0` (`d = 0`), `1 / √N` (`d = 1`), `(1 + log N) / √N` (`d = 2`), and
`N ^ (-1 / d)` (`3 ≤ d`). -/
def empiricalWassersteinRateFactor (d N : ℕ) : ℝ :=
  if d = 0 then 0
  else if d = 1 then 1 / Real.sqrt N
  else if d = 2 then (1 + Real.log N) / Real.sqrt N
  else (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))

/-- Definitional equation for `MeasureTheory.empiricalWassersteinRateFactor`. -/
theorem empiricalWassersteinRateFactor_def (d N : ℕ) :
    empiricalWassersteinRateFactor d N =
      if d = 0 then 0 else if d = 1 then 1 / Real.sqrt N
      else if d = 2 then (1 + Real.log N) / Real.sqrt N
      else (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by rfl

@[simp, grind =]
theorem empiricalWassersteinRateFactor_zero (N : ℕ) :
    empiricalWassersteinRateFactor 0 N = 0 := by rfl

@[simp, grind =]
theorem empiricalWassersteinRateFactor_one (N : ℕ) :
    empiricalWassersteinRateFactor 1 N = 1 / Real.sqrt N := by rfl

@[simp, grind =]
theorem empiricalWassersteinRateFactor_two (N : ℕ) :
    empiricalWassersteinRateFactor 2 N = (1 + Real.log N) / Real.sqrt N := by rfl

theorem empiricalWassersteinRateFactor_of_eq_one {d : ℕ} (hd : d = 1) (N : ℕ) :
    empiricalWassersteinRateFactor d N = 1 / Real.sqrt N := by subst hd; rfl

theorem empiricalWassersteinRateFactor_of_eq_two {d : ℕ} (hd : d = 2) (N : ℕ) :
    empiricalWassersteinRateFactor d N = (1 + Real.log N) / Real.sqrt N := by subst hd; rfl

theorem empiricalWassersteinRateFactor_of_ge_three {d : ℕ} (hd : 3 ≤ d) (N : ℕ) :
    empiricalWassersteinRateFactor d N = (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  rw [empiricalWassersteinRateFactor_def]; split_ifs <;> first | omega | rfl

/-- For `N ≥ 1`, `MeasureTheory.empiricalWassersteinRateFactor d N` is nonnegative. -/
theorem empiricalWassersteinRateFactor_nonneg (d N : ℕ) [NeZero N] :
    0 ≤ empiricalWassersteinRateFactor d N := by
  rw [empiricalWassersteinRateFactor_def]
  split_ifs
  · exact le_rfl
  · positivity
  · exact div_nonneg (by linarith [Real.log_nonneg (Nat.one_le_cast.2
      (Nat.pos_of_ne_zero (NeZero.ne N)) : (1 : ℝ) ≤ N)]) (Real.sqrt_nonneg _)
  · exact Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- Explicit dimension-only constant prefactor for the bounded-support expected empirical $W_1$
bound on `EuclideanSpace ℝ (Fin d)`. -/
def empiricalWassersteinRateConst (d : ℕ) : ℝ :=
  if d = 0 then 1 else if d = 1 then 8 else if d = 2 then 9
  else 4 * Real.sqrt d +
    Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / (Real.sqrt ((2 : ℝ) ^ d) / 2 - 1)

/-- Definitional equation for `MeasureTheory.empiricalWassersteinRateConst`. -/
theorem empiricalWassersteinRateConst_def (d : ℕ) :
    empiricalWassersteinRateConst d =
      if d = 0 then 1 else if d = 1 then 8 else if d = 2 then 9
      else 4 * Real.sqrt d +
        Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / (Real.sqrt ((2 : ℝ) ^ d) / 2 - 1) := by rfl

/-- For every dimension `d : ℕ`, `MeasureTheory.empiricalWassersteinRateConst d` is strictly
positive. -/
theorem empiricalWassersteinRateConst_pos (d : ℕ) : 0 < empiricalWassersteinRateConst d := by
  rw [empiricalWassersteinRateConst_def]
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ d := (by norm_num : (8 : ℝ) = (2 : ℝ) ^ 3).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ d))
    have hgt : (2 : ℝ) < Real.sqrt ((2 : ℝ) ^ d) :=
      Real.lt_sqrt_of_sq_lt (by linarith : (2 : ℝ) ^ 2 < (2 : ℝ) ^ d)
    exact add_pos (by positivity)
      (div_pos (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)))
        (by linarith))

private def closedCube (d : ℕ) (a : Fin d → ℝ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x.ofLp j ∈ Set.Icc (a j) (a j + L)}

private lemma measurableSet_closedCube (d : ℕ) (a : Fin d → ℝ) (L : ℝ) :
    MeasurableSet (closedCube d a L) := by
  have heq : closedCube d a L =
      ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) ⁻¹' Set.Icc (a j) (a j + L) := by
    ext x; simp [closedCube]
  rw [heq]; exact MeasurableSet.iInter fun j ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj j).continuous.measurable

private lemma subset_closedCube_of_dist_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ S) {D : ℝ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    S ⊆ closedCube d (fun j ↦ x₀.ofLp j - D) (2 * D) := fun x hx j ↦ by
  have hc : |x.ofLp j - x₀.ofLp j| ≤ D := by
    calc |x.ofLp j - x₀.ofLp j| = ‖(x - x₀).ofLp j‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) j
      _ ≤ D := (dist_eq_norm x x₀).symm.trans_le (hD x hx x₀ hx₀)
  rw [abs_sub_le_iff] at hc; exact ⟨by linarith, by linarith⟩

private def cubeRetract {d : ℕ} (a : Fin d → ℝ) (L : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ closedCube d a L) (x : EuclideanSpace ℝ (Fin d)) : closedCube d a L :=
  ⟨supportClamp (closedCube d a L) x₀ x, supportClamp_mem hx₀ x⟩

private lemma measurable_cubeRetract {d : ℕ} (a : Fin d → ℝ) (L : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ closedCube d a L) :
    Measurable (cubeRetract a L hx₀) :=
  (measurable_supportClamp (measurableSet_closedCube d a L) x₀).subtype_mk

private def dyadicInterval1D (a₀ L : ℝ) (k : ℕ) (m : Fin (2 ^ k)) : Set ℝ :=
  if (m : ℕ) + 1 < 2 ^ k then
    Set.Ico (a₀ + (m : ℝ) * (L / (2 ^ k : ℝ))) (a₀ + ((m : ℕ) + 1 : ℝ) * (L / (2 ^ k : ℝ)))
  else
    Set.Icc (a₀ + (m : ℝ) * (L / (2 ^ k : ℝ))) (a₀ + ((m : ℕ) + 1 : ℝ) * (L / (2 ^ k : ℝ)))

private lemma measurableSet_dyadicInterval1D (a₀ L : ℝ) (k : ℕ) (m : Fin (2 ^ k)) :
    MeasurableSet (dyadicInterval1D a₀ L k m) := by
  dsimp only [dyadicInterval1D]; split_ifs; exacts [measurableSet_Ico, measurableSet_Icc]

private lemma dyadicInterval1D_subset_Icc (a₀ L : ℝ) (k : ℕ) (m : Fin (2 ^ k)) :
    dyadicInterval1D a₀ L k m ⊆ Set.Icc (a₀ + (m : ℝ) * (L / (2 ^ k : ℝ)))
      (a₀ + ((m : ℕ) + 1 : ℝ) * (L / (2 ^ k : ℝ))) := by
  dsimp only [dyadicInterval1D]; split_ifs; exacts [Ico_subset_Icc_self, Subset.rfl]

private lemma abs_sub_le_of_mem_dyadicInterval1D {a₀ L : ℝ} {k : ℕ} {m : Fin (2 ^ k)} {t s : ℝ}
    (ht : t ∈ dyadicInterval1D a₀ L k m) (hs : s ∈ dyadicInterval1D a₀ L k m) :
    |t - s| ≤ L / (2 ^ k : ℝ) := by
  have ht' := dyadicInterval1D_subset_Icc a₀ L k m ht
  have hs' := dyadicInterval1D_subset_Icc a₀ L k m hs
  exact abs_sub_le_iff.2 ⟨by linarith [ht'.2, hs'.1], by linarith [hs'.2, ht'.1]⟩

private lemma pairwise_disjoint_dyadicInterval1D (a₀ : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    Pairwise (Disjoint on dyadicInterval1D a₀ L k) := by
  have hstep : 0 < L / (2 ^ k : ℝ) := div_pos hL (by positivity)
  have hlt : ∀ (m₁ m₂ : Fin (2 ^ k)), (m₁ : ℕ) < (m₂ : ℕ) →
      Disjoint (dyadicInterval1D a₀ L k m₁) (dyadicInterval1D a₀ L k m₂) := fun m₁ m₂ h12 ↦ by
    rw [Set.disjoint_left]; intro t ht1 ht2
    have hm1 : (m₁ : ℕ) + 1 < 2 ^ k := by omega
    simp only [dyadicInterval1D, hm1, ↓reduceIte, mem_Ico] at ht1
    have ht2' := dyadicInterval1D_subset_Icc a₀ L k m₂ ht2
    have hle : ((m₁ : ℕ) + 1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : (m₁ : ℕ) + 1 ≤ m₂)
    nlinarith [ht1.2, ht2'.1, mul_le_mul_of_nonneg_right hle hstep.le]
  intro m₁ m₂ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  exacts [hlt m₁ m₂ h, (hlt m₂ m₁ h).symm]

private lemma iUnion_dyadicInterval1D_eq_Icc (a₀ : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (⋃ m : Fin (2 ^ k), dyadicInterval1D a₀ L k m) = Set.Icc a₀ (a₀ + L) := by
  have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hstep : 0 < L / (2 ^ k : ℝ) := div_pos hL hpow
  ext t; simp only [mem_iUnion, mem_Icc]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
  · have hm' := dyadicInterval1D_subset_Icc a₀ L k m hm
    have hm_le : ((m : ℕ) + 1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast m.2
    have hmul := mul_le_mul_of_nonneg_right hm_le hstep.le
    rw [mul_div_cancel₀ _ hpow.ne'] at hmul
    exact ⟨by nlinarith [hm'.1, (Nat.cast_nonneg (α := ℝ) (m : ℕ))], by linarith [hm'.2]⟩
  · rcases eq_or_lt_of_le ht2 with rfl | ht_lt
    · refine ⟨⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩, ?_⟩
      have hlast : ¬((2 ^ k - 1 : ℕ) + 1 < 2 ^ k) := by
        have := Nat.one_le_two_pow (n := k); omega
      simp only [dyadicInterval1D, hlast, ↓reduceIte, mem_Icc]
      have hcast : ((2 ^ k - 1 : ℕ) : ℝ) + 1 = (2 ^ k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow
      have hle : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have hmul := mul_le_mul_of_nonneg_right hle hstep.le
      rw [mul_div_cancel₀ _ hpow.ne'] at hmul
      exact ⟨by linarith, by rw [hcast, mul_div_cancel₀ _ hpow.ne']⟩
    · let u : ℝ := (t - a₀) / (L / (2 ^ k : ℝ))
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 ht1) hstep.le
      have hu_lt : u < (2 ^ k : ℝ) := by
        dsimp only [u]; rw [div_lt_iff₀ hstep, mul_div_cancel₀ _ hpow.ne']; linarith
      have hu_lt' : u < ((2 ^ k : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hu_lt
      refine ⟨⟨⌊u⌋₊, (Nat.floor_lt hu0).2 hu_lt'⟩, ?_⟩
      have hleft : (⌊u⌋₊ : ℝ) * (L / (2 ^ k : ℝ)) ≤ t - a₀ :=
        (le_div_iff₀ hstep).1 (Nat.floor_le hu0)
      have hright : t - a₀ < ((⌊u⌋₊ : ℝ) + 1) * (L / (2 ^ k : ℝ)) :=
        (div_lt_iff₀ hstep).1 (Nat.lt_floor_add_one u)
      dsimp only [dyadicInterval1D]; split_ifs
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩

private lemma half_index_lt {k : ℕ} (m : Fin (2 ^ (k + 1))) : (m : ℕ) / 2 < 2 ^ k :=
  Nat.div_lt_of_lt_mul (m.2.trans_eq (pow_succ' 2 k))

private lemma dyadicInterval1D_succ_subset (a₀ : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ)
    (m : Fin (2 ^ (k + 1))) :
    dyadicInterval1D a₀ L (k + 1) m ⊆ dyadicInterval1D a₀ L k ⟨(m : ℕ) / 2, half_index_lt m⟩ := by
  let q : ℕ := (m : ℕ) / 2
  have hstep1 : 0 < L / (2 ^ (k + 1) : ℝ) := div_pos hL (by positivity)
  have hscale : ∀ r : ℝ, r * (L / (2 ^ k : ℝ)) = (2 * r) * (L / (2 ^ (k + 1) : ℝ)) := fun r ↦ by
    rw [pow_succ']; ring
  have h2q : (2 * q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * q ≤ (m : ℕ))
  have hm2q : ((m : ℕ) + 1 : ℝ) ≤ 2 * ((q : ℝ) + 1) := by
    exact_mod_cast (by omega : (m : ℕ) + 1 ≤ 2 * (q + 1))
  intro t ht
  have ht_icc := dyadicInterval1D_subset_Icc a₀ L (k + 1) m ht
  have hleft : a₀ + (q : ℝ) * (L / (2 ^ k : ℝ)) ≤ t := by
    rw [hscale (q : ℝ)]; nlinarith [ht_icc.1, mul_le_mul_of_nonneg_right h2q hstep1.le]
  dsimp only [dyadicInterval1D]
  split_ifs with hq_last
  · have hm_lt : (m : ℕ) + 1 < 2 ^ (k + 1) := by
      have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega
    simp only [dyadicInterval1D, hm_lt, ↓reduceIte, mem_Ico] at ht
    refine ⟨hleft, ?_⟩
    rw [hscale ((q : ℝ) + 1)]
    nlinarith [ht.2, mul_le_mul_of_nonneg_right hm2q hstep1.le]
  · refine ⟨hleft, ?_⟩
    rw [hscale ((q : ℝ) + 1)]
    nlinarith [ht_icc.2, mul_le_mul_of_nonneg_right hm2q hstep1.le]

private def cubeCell {d : ℕ} {a : Fin d → ℝ} {L : ℝ} (k : ℕ)
    (i : Fin d → Fin (2 ^ k)) : Set (closedCube d a L) :=
  {x : closedCube d a L | ∀ j : Fin d, x.1.ofLp j ∈ dyadicInterval1D (a j) L k (i j)}

private lemma measurableSet_cubeCell {d : ℕ} {a : Fin d → ℝ} {L : ℝ} (k : ℕ)
    (i : Fin d → Fin (2 ^ k)) : MeasurableSet (cubeCell (d := d) (a := a) (L := L) k i) := by
  have heq : (cubeCell k i : Set (closedCube d a L)) =
      ⋂ j : Fin d, (fun x : closedCube d a L ↦ x.1.ofLp j) ⁻¹'
        dyadicInterval1D (a j) L k (i j) := by ext x; simp [cubeCell]
  rw [heq]; exact MeasurableSet.iInter fun j ↦
    (measurableSet_dyadicInterval1D (a j) L k (i j)).preimage
      ((EuclideanSpace.proj j).continuous.measurable.comp measurable_subtype_coe)

private lemma isMultiscalePartition_closedCube (d : ℕ) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (kStar : ℕ) :
    IsMultiscalePartition (X := closedCube d a L) kStar (fun k ↦ Fin d → Fin (2 ^ k))
      cubeCell (fun k ↦ Real.sqrt d * L * (2⁻¹ : ℝ) ^ k) where
  measurable_cell k _ i := measurableSet_cubeCell k i
  pairwise_disjoint k _ i₁ i₂ hne := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    rw [onFun, Set.disjoint_left]
    exact fun x hx1 hx2 ↦ (pairwise_disjoint_dyadicInterval1D (a j) hL k hj).le_bot ⟨hx1 j, hx2 j⟩
  iUnion_eq_univ k _ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    have hex : ∀ j : Fin d, ∃ m : Fin (2 ^ k), x.1.ofLp j ∈ dyadicInterval1D (a j) L k m :=
      fun j ↦ mem_iUnion.1 ((iUnion_dyadicInterval1D_eq_Icc (a j) hL k).symm ▸ x.2 j)
    exact ⟨fun j ↦ Classical.choose (hex j), fun j ↦ Classical.choose_spec (hex j)⟩
  level_zero_unique := Fintype.card_eq_one_iff_nonempty_unique.1 (by simp)
  r_nonneg k _ := by positivity
  diam_le k _ i := Metric.ediam_le fun x hx y hy ↦ by
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    have hsq : dist x y ^ 2 ≤ (Real.sqrt d * L * (2⁻¹ : ℝ) ^ k) ^ 2 := by
      change dist x.1 y.1 ^ 2 ≤ _
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin d, ‖(x.1 - y.1).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin d, (L / (2 ^ k : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_sub_le_of_mem_dyadicInterval1D (hx j) (hy j)) 2
        _ = (Real.sqrt d * L * (2⁻¹ : ℝ) ^ k) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_eq_mul_inv, inv_pow]; ring
    exact le_of_sq_le_sq hsq (by positivity)
  nested k _ i p := by
    classical
    let p₀ : Fin d → Fin (2 ^ k) := fun j ↦ ⟨(i j : ℕ) / 2, half_index_lt (i j)⟩
    have hsub : (cubeCell (a := a) (L := L) (k + 1) i) ⊆ cubeCell k p₀ :=
      fun x hx j ↦ dyadicInterval1D_succ_subset (a j) hL k (i j) (hx j)
    by_cases hp : p = p₀
    · exact Or.inl (hp ▸ hsub)
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 (Ne.symm hp)
      exact Or.inr (Set.disjoint_left.2 fun x hx1 hx2 ↦
        (pairwise_disjoint_dyadicInterval1D (a j) hL k hj).le_bot ⟨(hsub hx1) j, hx2 j⟩)

private lemma cell_discrepancy_map_retract {d N : ℕ} [NeZero N]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {a : Fin d → ℝ} {L : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ closedCube d a L)
    {S : Set (closedCube d a L)} (hS : MeasurableSet S) (ω : Fin N → EuclideanSpace ℝ (Fin d)) :
    |((μ.map (cubeRetract a L hx₀)) S).toReal -
        ((TauCeti.Probability.empiricalMeasureOfFintype
          (cubeRetract a L hx₀ ∘ ω) : Measure (closedCube d a L)) S).toReal| =
      |((N : ℝ)⁻¹ * ∑ j : Fin N, (cubeRetract a L hx₀ ⁻¹' S).indicator 1 (ω j)) -
        μ.real (cubeRetract a L hx₀ ⁻¹' S)| := by
  have hret := measurable_cubeRetract a L hx₀
  rw [abs_sub_comm, Measure.map_apply hret hS,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hS, ← Measure.real_def,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
    ENNReal.toReal_sum (fun j _ ↦ by
      by_cases h : cubeRetract a L hx₀ (ω j) ∈ S <;> simp [h])]
  have hs : ∑ j : Fin N, (S.indicator (1 : closedCube d a L → ℝ≥0∞)
        (cubeRetract a L hx₀ (ω j))).toReal =
      ∑ j : Fin N, (cubeRetract a L hx₀ ⁻¹' S).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
        (ω j) :=
    Finset.sum_congr rfl fun j _ ↦ by by_cases h : cubeRetract a L hx₀ (ω j) ∈ S <;> simp [h]
  simp only [Function.comp_apply]
  rw [hs]

private lemma pointwise_wassersteinEDist_le_cube_multiscale {d N : ℕ} [NeZero N]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {a : Fin d → ℝ} {L : ℝ} (hL : 0 < L) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ closedCube d a L) (hμB : μ (closedCube d a L)ᶜ = 0) (kStar : ℕ)
    {ω : Fin N → EuclideanSpace ℝ (Fin d)} (hω : ∀ j, ω j ∈ closedCube d a L) :
    (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
      Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
      Real.sqrt d * L * (2⁻¹ : ℝ) ^ kStar +
        2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar, (Real.sqrt d * L * (2⁻¹ : ℝ) ^ (k - 1)) *
          ∑ i : Fin d → Fin (2 ^ k),
            |((N : ℝ)⁻¹ * ∑ j : Fin N,
                (cubeRetract a L hx₀ ⁻¹' cubeCell k i).indicator 1 (ω j)) -
              μ.real (cubeRetract a L hx₀ ⁻¹' cubeCell k i)| := by
  have hret_meas := measurable_cubeRetract a L hx₀
  have hmap_val : (μ.map (cubeRetract a L hx₀)).map Subtype.val = μ := by
    rw [Measure.map_map measurable_subtype_coe hret_meas]
    have hae : Subtype.val ∘ cubeRetract a L hx₀ =ᵐ[μ] id :=
      (ae_iff.2 hμB).mono fun x hx ↦ supportClamp_of_mem hx
    rw [Measure.map_congr hae, Measure.map_id]
  have hemp_val : ((TauCeti.Probability.empiricalMeasureOfFintype
      (cubeRetract a L hx₀ ∘ ω) : Measure (closedCube d a L))).map Subtype.val =
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [← ProbabilityMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalMeasureOfFintype measurable_subtype_coe _,
      show Subtype.val ∘ cubeRetract a L hx₀ ∘ ω = ω from funext fun j ↦ supportClamp_of_mem (hω j)]
  have hle_w : TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (EuclideanSpace ℝ (Fin d))) ≤
      TauCeti.wassersteinEDist 1 (μ.map (cubeRetract a L hx₀))
        (TauCeti.Probability.empiricalMeasureOfFintype (cubeRetract a L hx₀ ∘ ω) :
          Measure (closedCube d a L)) := by
    conv_lhs => rw [← hmap_val, ← hemp_val]
    simpa using TauCeti.wassersteinEDist_map_le_mul measurable_edist measurable_subtype_coe
      isometry_subtype_coe.lipschitzWith (μ.map (cubeRetract a L hx₀))
      (TauCeti.Probability.empiricalMeasureOfFintype (cubeRetract a L hx₀ ∘ ω) :
        Measure (closedCube d a L)) (p := 1)
  have hP := isMultiscalePartition_closedCube d a hL kStar
  have hmass := (measure_univ (μ := μ.map (cubeRetract a L hx₀))).trans
    (measure_univ (μ := (TauCeti.Probability.empiricalMeasureOfFintype
      (cubeRetract a L hx₀ ∘ ω) : Measure (closedCube d a L)))).symm
  have hfinB := wassersteinEDist_ne_top_of_isMultiscalePartition measurable_edist
    one_ne_zero ENNReal.one_ne_top hmass hP
  have hmulti := wassersteinDist_rpow_le_of_isMultiscalePartition measurable_edist
    zero_lt_one hmass hP
  simp only [ENNReal.ofReal_one, Real.rpow_one, measure_univ, ENNReal.toReal_one, mul_one] at hmulti
  refine (ENNReal.toReal_mono hfinB hle_w).trans (hmulti.trans_eq ?_)
  congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact cell_discrepancy_map_retract μ hx₀ (hP.measurable_cell k (Finset.mem_Icc.1 hk).2 i) ω

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

private lemma multiscale_sum_algebra (d N kStar : ℕ) (D : ℝ) :
    Real.sqrt d * (2 * D) * (2⁻¹ : ℝ) ^ kStar +
      2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
        (Real.sqrt d * (2 * D) * (2⁻¹ : ℝ) ^ (k - 1)) * Real.sqrt (((2 ^ k) ^ d : ℕ) / (N : ℝ)) =
      (2 * Real.sqrt d * (2⁻¹ : ℝ) ^ kStar +
        (Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / Real.sqrt N) *
          ∑ m ∈ Finset.range kStar, (Real.sqrt ((2 : ℝ) ^ d) / 2) ^ m) * D := by
  have hIcc_eq : Finset.Icc 1 kStar = (Finset.range kStar).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨m, hm, hmk⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc_eq, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  have hterm : ∑ m ∈ Finset.range kStar,
      (Real.sqrt d * (2 * D) * (2⁻¹ : ℝ) ^ (m + 1 - 1)) *
        Real.sqrt (((2 ^ (m + 1)) ^ d : ℕ) / (N : ℝ)) =
      (2 * D) * (Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / Real.sqrt N) *
        ∑ m ∈ Finset.range kStar, (Real.sqrt ((2 : ℝ) ^ d) / 2) ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcard : (((2 ^ (m + 1)) ^ d : ℕ) : ℝ) = ((2 : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ m := by
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1) d, mul_add, mul_one, pow_add, mul_comm]
    have hs1 : Real.sqrt (((2 : ℝ) ^ d) ^ m) = Real.sqrt ((2 : ℝ) ^ d) ^ m :=
      sqrt_pow_nonneg (by positivity) m
    rw [Nat.add_sub_cancel, hcard, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      hs1, div_pow, inv_pow]; ring
  rw [hterm]; ring

private lemma integrable_cubeCell_term {d N : ℕ} [NeZero N]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {a : Fin d → ℝ} {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ closedCube d a L) (k : ℕ) :
    Integrable (fun ω : Fin N → EuclideanSpace ℝ (Fin d) ↦
      (Real.sqrt d * L * (2⁻¹ : ℝ) ^ (k - 1)) * ∑ i : Fin d → Fin (2 ^ k),
        |((N : ℝ)⁻¹ * ∑ j : Fin N,
          (cubeRetract a L hx₀ ⁻¹' cubeCell k i).indicator 1 (ω j)) -
          μ.real (cubeRetract a L hx₀ ⁻¹' cubeCell k i)|)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
  simpa only [Fintype.card_fin] using integrable_abs_empiricalFreq_sub (ι := Fin N) μ
    ((measurableSet_cubeCell k i).preimage (measurable_cubeRetract a L hx₀))

private lemma integral_cubeCell_term_le {d N : ℕ} [NeZero N]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {a : Fin d → ℝ} {L : ℝ} (hL : 0 < L) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ closedCube d a L) (kStar : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 kStar) :
    ∫ ω : Fin N → EuclideanSpace ℝ (Fin d),
      (Real.sqrt d * L * (2⁻¹ : ℝ) ^ (k - 1)) * ∑ i : Fin d → Fin (2 ^ k),
        |((N : ℝ)⁻¹ * ∑ j : Fin N,
          (cubeRetract a L hx₀ ⁻¹' cubeCell k i).indicator 1 (ω j)) -
          μ.real (cubeRetract a L hx₀ ⁻¹' cubeCell k i)| ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      (Real.sqrt d * L * (2⁻¹ : ℝ) ^ (k - 1)) * Real.sqrt (((2 ^ k) ^ d : ℕ) / (N : ℝ)) := by
  rw [integral_const_mul]
  have hP := isMultiscalePartition_closedCube d a hL kStar
  have hret := measurable_cubeRetract a L hx₀
  have hl1 := integral_sum_abs_empiricalFreq_sub_measureReal_le μ
    (fun i ↦ (hP.measurable_cell k (Finset.mem_Icc.1 hk).2 i).preimage hret)
    (fun i₁ i₂ hij ↦ (hP.pairwise_disjoint k (Finset.mem_Icc.1 hk).2 hij).preimage _) (ι := Fin N)
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hl1
  exact mul_le_mul_of_nonneg_left hl1 (by positivity)

private lemma integral_wassersteinEDist_one_empirical_le_multiscale_sum {d : ℕ}
    (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty)
    (hsupp : μ Sᶜ = 0) {D : ℝ} (hD_pos : 0 < D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (kStar : ℕ) :
    ∫ ω : Fin N → EuclideanSpace ℝ (Fin d), (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      (2 * Real.sqrt d * (2⁻¹ : ℝ) ^ kStar +
        (Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / Real.sqrt N) *
          ∑ m ∈ Finset.range kStar, (Real.sqrt ((2 : ℝ) ^ d) / 2) ^ m) * D := by
  have hx₀ : hS_ne.some ∈ S := hS_ne.some_mem
  have hL : 0 < 2 * D := by positivity
  have hSB := subset_closedCube_of_dist_le hx₀ hD
  have hx₀B : hS_ne.some ∈ closedCube d (fun j ↦ hS_ne.some.ofLp j - D) (2 * D) := hSB hx₀
  have hμB : μ (closedCube d (fun j ↦ hS_ne.some.ofLp j - D) (2 * D))ᶜ = 0 :=
    nonpos_iff_eq_zero.1 ((measure_mono (compl_subset_compl.2 hSB)).trans_eq hsupp)
  have hae := (ae_forall_mem_of_compl_null μ (Fin N) hS_meas hsupp).mono fun ω hω ↦
    pointwise_wassersteinEDist_le_cube_multiscale μ hL hx₀B hμB kStar fun j ↦ hSB (hω j)
  have hint_lhs := integrable_wassersteinEDist_one_empirical_of_support_diam_le
    μ hS_meas hS_ne hsupp hD (ι := Fin N)
  have hint_k : ∀ k ∈ Finset.Icc 1 kStar, _ :=
    fun k _ ↦ integrable_cubeCell_term (N := N) μ hx₀B k
  have hrhs_int := (integrable_const (Real.sqrt d * (2 * D) * (2⁻¹ : ℝ) ^ kStar)).add
    ((integrable_finsetSum _ hint_k).const_mul (2⁻¹ : ℝ))
  refine (integral_mono_ae hint_lhs hrhs_int hae).trans ?_
  dsimp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ hint_k).const_mul _),
    integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, integral_finsetSum _ hint_k]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k hk ↦ integral_cubeCell_term_le μ hL hx₀B kStar hk)
    (by norm_num))).trans_eq (multiscale_sum_algebra d N kStar D)

private lemma exists_kStar_multiscale_factor_le (d N : ℕ) [NeZero N] (hd : 1 ≤ d) :
    ∃ kStar : ℕ, 2 * Real.sqrt d * (2⁻¹ : ℝ) ^ kStar +
      (Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / Real.sqrt N) *
        ∑ m ∈ Finset.range kStar, (Real.sqrt ((2 : ℝ) ^ d) / 2) ^ m ≤
      empiricalWassersteinRateConst d * empiricalWassersteinRateFactor d N := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_pos : (0 : ℝ) < N := by linarith
  have hsqrt_le_N : Real.sqrt N ≤ N := Real.sqrt_le_iff.2 ⟨hN_pos.le, by nlinarith⟩
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
  by_cases hd1 : d = 1
  · subst hd1; refine ⟨N, ?_⟩
    rw [empiricalWassersteinRateFactor_one, show empiricalWassersteinRateConst 1 = 8 by rfl,
      Nat.cast_one, Real.sqrt_one, pow_one]
    have hinv : (2⁻¹ : ℝ) ^ N ≤ 1 / Real.sqrt N := by
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hN_pos)
        (hsqrt_le_N.trans (by exact_mod_cast Nat.lt_two_pow_self.le))
    have hgeom : ∑ m ∈ Finset.range N, (Real.sqrt 2 / 2) ^ m ≤ 4 := by
      refine (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by positivity)
        (by linarith : Real.sqrt 2 / 2 ≤ 3 / 4) m).trans ?_
      linarith [geom_sum_mul (3 / 4 : ℝ) N, show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N by positivity]
    have ht2 : (1 * Real.sqrt 2 / Real.sqrt N) * ∑ m ∈ Finset.range N, (Real.sqrt 2 / 2) ^ m ≤
        6 * (1 / Real.sqrt N) :=
      (mul_le_mul (div_le_div_of_nonneg_right (show 1 * Real.sqrt 2 ≤ 3 / 2 by linarith)
        (Real.sqrt_nonneg N)) hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by positivity)).trans_eq (by ring)
    nlinarith
  · by_cases hd2 : d = 2
    · subst hd2; let kStar : ℕ := Nat.log 2 N + 1; refine ⟨kStar, ?_⟩
      have hsq2 : Real.sqrt ((2 : ℝ) ^ (2 : ℕ)) = 2 := Real.sqrt_sq (by norm_num)
      rw [empiricalWassersteinRateFactor_two, show empiricalWassersteinRateConst 2 = 9 by rfl,
        Nat.cast_ofNat, hsq2, div_self two_ne_zero]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hinv : (2⁻¹ : ℝ) ^ kStar ≤ 1 / Real.sqrt N := by
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hN_pos)
          (hsqrt_le_N.trans (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le))
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hle2 : Real.exp (1 / 2) ≤ 2 := by
          have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.add_one_le_exp (-1 / 2 : ℝ), Real.exp_pos (1 / 2 : ℝ)]
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle2
      have hk_le : (kStar : ℝ) ≤ 2 * (1 + Real.log N) := by
        have hlog := Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne N) :
            ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N)
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
        dsimp only [kStar]; push_cast
        nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (Nat.log 2 N))]
      have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
      have ht1 : 2 * Real.sqrt 2 * (2⁻¹ : ℝ) ^ kStar ≤ 3 * ((1 + Real.log N) / Real.sqrt N) :=
        (mul_le_mul (by linarith) hinv (by positivity) (by norm_num)).trans
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg N)) (by norm_num))
      have ht2 : (Real.sqrt 2 * 2 / Real.sqrt N) * (kStar : ℝ) ≤
          6 * ((1 + Real.log N) / Real.sqrt N) :=
        (mul_le_mul (div_le_div_of_nonneg_right (show Real.sqrt 2 * 2 ≤ 3 by linarith)
          (Real.sqrt_nonneg N)) hk_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
      linarith
    · have hd3 : 3 ≤ d := by omega
      let kStar : ℕ := Nat.log (2 ^ d) N; refine ⟨kStar, ?_⟩
      let q : ℝ := Real.sqrt ((2 : ℝ) ^ d) / 2
      have hq_gt : 1 < q := by
        have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ d :=
          (show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hd3)
        have hgt : (2 : ℝ) < Real.sqrt ((2 : ℝ) ^ d) :=
          Real.lt_sqrt_of_sq_lt (by linarith : (2 : ℝ) ^ 2 < (2 : ℝ) ^ d)
        dsimp only [q]; linarith
      have hgeom : ∑ m ∈ Finset.range kStar, q ^ m ≤ q ^ kStar / (q - 1) := by
        rw [le_div_iff₀ (sub_pos.2 hq_gt), geom_sum_mul]; linarith
      let u : ℝ := (2 : ℝ) ^ kStar
      have hu_pos : 0 < u := by positivity
      have hd_pos : (0 : ℝ) < d := by positivity
      have hud_le : u ^ d ≤ (N : ℝ) := by
        have hcast : (((2 ^ d) ^ kStar : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self (2 ^ d) (NeZero.ne N)
        simpa only [u, Nat.cast_pow, Nat.cast_ofNat, pow_right_comm] using hcast
      have hN_le : (N : ℝ) ≤ (2 * u) ^ d := by
        have hb : 1 < 2 ^ d :=
          (by norm_num : 1 < 2 ^ 3).trans_le (Nat.pow_le_pow_right (by omega) hd3)
        have hcast : (N : ℝ) ≤ (((2 ^ d) ^ (kStar + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self hb N).le
        refine hcast.trans_eq ?_
        simp only [u, Nat.cast_pow, Nat.cast_ofNat]
        rw [pow_succ', mul_pow, pow_right_comm ((2 : ℝ)) d kStar]
      have hinv_u : (2⁻¹ : ℝ) ^ kStar ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
        have hrp := Real.rpow_le_rpow hN_pos.le hN_le (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
        rw [← Real.rpow_natCast (2 * u) d, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrp
        have hNp : 0 < (N : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hN_pos _
        rw [inv_pow, ← one_div, show (2 : ℝ) ^ kStar = u from rfl, div_le_iff₀ hu_pos,
          show -(1 : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) by ring, Real.rpow_neg hN_pos.le]
        have hdiv : (N : ℝ) ^ (1 / (d : ℝ)) / (N : ℝ) ^ (1 / (d : ℝ)) ≤
            (2 * u) / (N : ℝ) ^ (1 / (d : ℝ)) := div_le_div_of_nonneg_right hrp hNp.le
        rw [div_self hNp.ne'] at hdiv
        linarith [show 2 * ((N : ℝ) ^ (1 / (d : ℝ)))⁻¹ * u = (2 * u) / (N : ℝ) ^ (1 / (d : ℝ))
          by ring]
      have hqk_le : q ^ kStar / Real.sqrt N ≤ (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
        have hu_rp : (u ^ d) ^ (1 / (d : ℝ)) = u := by
          rw [← Real.rpow_natCast u d, ← Real.rpow_mul hu_pos.le,
            mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        have hqk_eq : q ^ kStar = (u ^ d) ^ ((1 : ℝ) / 2 - 1 / (d : ℝ)) := by
          dsimp only [q]
          rw [div_pow, ← sqrt_pow_nonneg (by positivity), pow_right_comm ((2 : ℝ)) d kStar,
            show (2 : ℝ) ^ kStar = u from rfl, Real.sqrt_eq_rpow]
          conv_lhs => arg 2; rw [← hu_rp]
          rw [← Real.rpow_sub (pow_pos hu_pos d)]
        have hexp0 : 0 ≤ (1 : ℝ) / 2 - 1 / (d : ℝ) :=
          sub_nonneg.2 (one_div_le_one_div_of_le zero_lt_two
            (by exact_mod_cast (by omega : 2 ≤ d)))
        rw [hqk_eq, Real.sqrt_eq_rpow]
        refine (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hud_le hexp0) (by positivity)).trans_eq ?_
        rw [← Real.rpow_sub hN_pos]; congr 1; ring
      have hc_eq : empiricalWassersteinRateConst d =
          4 * Real.sqrt d + Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / (q - 1) := by
        rw [empiricalWassersteinRateConst_def]; split_ifs <;> first | omega | rfl
      rw [hc_eq, empiricalWassersteinRateFactor_of_ge_three hd3]
      have ht1 := mul_le_mul_of_nonneg_left hinv_u (by positivity : 0 ≤ 2 * Real.sqrt d)
      have ht2 : (Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / Real.sqrt N) *
          ∑ m ∈ Finset.range kStar, q ^ m ≤
          (Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / (q - 1)) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
        have hm1 := mul_le_mul_of_nonneg_left hgeom
          (by positivity : 0 ≤ Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / Real.sqrt N)
        rw [show (Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / Real.sqrt N) * (q ^ kStar / (q - 1)) =
            (Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) / (q - 1)) * (q ^ kStar / Real.sqrt N) by
          ring] at hm1
        exact hm1.trans (mul_le_mul_of_nonneg_left hqk_le
          (div_nonneg (by positivity) (sub_nonneg.2 hq_gt.le)))
      linarith

/-- **Unified multiscale expected empirical $W_1$ bound on `EuclideanSpace ℝ (Fin d)` across all
dimensions `d : ℕ`.** -/
theorem integral_wassersteinEDist_one_empirical_le_all_dim (d N : ℕ) [NeZero N]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty)
    (hsupp : μ Sᶜ = 0) {D : ℝ} (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∫ ω : Fin N → EuclideanSpace ℝ (Fin d), (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      empiricalWassersteinRateConst d * D * empiricalWassersteinRateFactor d N := by
  by_cases hd0 : d = 0
  · subst hd0
    have hae0 := wassersteinEDist_one_empirical_ae_zero_of_diam_zero μ (Fin N) hS_meas hS_ne hsupp
      fun x _ y _ ↦ by rw [Subsingleton.elim x y, dist_self]
    rw [integral_congr_ae hae0, empiricalWassersteinRateFactor_zero]; simp
  · rcases eq_or_lt_of_le hD_nonneg with rfl | hD_pos
    · rw [integral_congr_ae (wassersteinEDist_one_empirical_ae_zero_of_diam_zero μ (Fin N)
        hS_meas hS_ne hsupp hD)]; simp
    · obtain ⟨kStar, hk⟩ := exists_kStar_multiscale_factor_le d N (by omega)
      exact (integral_wassersteinEDist_one_empirical_le_multiscale_sum N μ hS_meas hS_ne hsupp
        hD_pos hD kStar).trans ((mul_le_mul_of_nonneg_right hk hD_pos.le).trans_eq (by ring))

/-- **Multiscale expected empirical $W_1$ bound on `EuclideanSpace ℝ (Fin d)` for `3 ≤ d`.** -/
theorem integral_wassersteinEDist_one_empirical_le_of_ge_three {d : ℕ} (hd : 3 ≤ d)
    (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty)
    (hsupp : μ Sᶜ = 0) {D : ℝ} (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∫ ω : Fin N → EuclideanSpace ℝ (Fin d), (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      empiricalWassersteinRateConst d * D * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  simpa only [empiricalWassersteinRateFactor_of_ge_three hd] using
    integral_wassersteinEDist_one_empirical_le_all_dim d N μ hS_meas hS_ne hsupp hD_nonneg hD

/-- **Multiscale expected empirical $W_1$ bound on `EuclideanSpace ℝ (Fin d)` for `d = 2`.** -/
theorem integral_wassersteinEDist_one_empirical_le_of_eq_two {d : ℕ} (hd : d = 2)
    (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty)
    (hsupp : μ Sᶜ = 0) {D : ℝ} (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∫ ω : Fin N → EuclideanSpace ℝ (Fin d), (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      empiricalWassersteinRateConst 2 * D * (1 + Real.log N) / Real.sqrt N := by
  subst hd; simpa only [empiricalWassersteinRateFactor_two, mul_div_assoc] using
    integral_wassersteinEDist_one_empirical_le_all_dim 2 N μ hS_meas hS_ne hsupp hD_nonneg hD

/-- **Multiscale expected empirical $W_1$ bound on `EuclideanSpace ℝ (Fin d)` for `d = 1`.** -/
theorem integral_wassersteinEDist_one_empirical_le_of_eq_one {d : ℕ} (hd : d = 1)
    (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty)
    (hsupp : μ Sᶜ = 0) {D : ℝ} (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∫ ω : Fin N → EuclideanSpace ℝ (Fin d), (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      empiricalWassersteinRateConst 1 * D / Real.sqrt N := by
  subst hd; simpa only [empiricalWassersteinRateFactor_one, mul_one_div] using
    integral_wassersteinEDist_one_empirical_le_all_dim 1 N μ hS_meas hS_ne hsupp hD_nonneg hD

/-- **Explicit high-probability Fournier--Guillin sample complexity bound across all
dimensions.** -/
theorem measureReal_wassersteinEDist_one_empirical_gt_const_le_all_dim (d N : ℕ) [NeZero N]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S) (hS_ne : S.Nonempty)
    (hsupp : μ Sᶜ = 0) {D : ℝ} (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ μ).real
      {ω : Fin N → EuclideanSpace ℝ (Fin d) |
        empiricalWassersteinRateConst d * D * empiricalWassersteinRateFactor d N +
          D * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ))) <
        (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal} ≤ δ := by
  have hexp := integral_wassersteinEDist_one_empirical_le_all_dim d N μ hS_meas hS_ne hsupp
    hD_nonneg hD
  have hconc := measureReal_wassersteinEDist_one_empirical_gt_integral_add_le
    μ hS_meas hS_ne hsupp hD_nonneg hD hδ_pos hδ_le (ι := Fin N)
  simp only [Fintype.card_fin] at hconc
  refine (measureReal_mono fun ω hω ↦ ?_).trans hconc
  rw [Set.mem_ofPred_eq] at hω ⊢; linarith

/-- **High-probability Fournier--Guillin empirical $W_1$ concentration for `3 ≤ d` (`2 * N`
fluctuation denominator).** -/
theorem measureReal_wassersteinEDist_one_empirical_gt_le_of_ge_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] {S : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → S.Nonempty → μ Sᶜ = 0 →
      ∀ {D : ℝ}, 0 ≤ D → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ω : Fin N → EuclideanSpace ℝ (Fin d) |
          C * D * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) +
            D * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ))) <
          (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal} ≤ δ :=
  ⟨empiricalWassersteinRateConst d, empiricalWassersteinRateConst_pos d,
    fun N _ μ _ _ hS_meas hS_ne hsupp _ hD_nonneg hD _ hδ_pos hδ_le ↦ by
      simpa only [empiricalWassersteinRateFactor_of_ge_three hd] using
        measureReal_wassersteinEDist_one_empirical_gt_const_le_all_dim d N μ hS_meas hS_ne hsupp
          hD_nonneg hD hδ_pos hδ_le⟩

/-- **High-probability Fournier--Guillin empirical $W_1$ concentration for `3 ≤ d` (`N` fluctuation
denominator).** -/
theorem measureReal_wassersteinEDist_one_empirical_gt_sqrt_div_le_of_ge_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] {S : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → S.Nonempty → μ Sᶜ = 0 →
      ∀ {D : ℝ}, 0 ≤ D → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ω : Fin N → EuclideanSpace ℝ (Fin d) |
          C * D * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) + D * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) <
          (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal} ≤ δ := by
  obtain ⟨C, hC_pos, hC⟩ := measureReal_wassersteinEDist_one_empirical_gt_le_of_ge_three hd
  refine ⟨C, hC_pos, fun N _ μ _ S hS_meas hS_ne hsupp D hD_nonneg hD δ hδ_pos hδ_le ↦ ?_⟩
  have hr := fluc_radius_two_le hD_nonneg
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) hδ_pos hδ_le
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hC N μ hS_meas hS_ne hsupp hD_nonneg hD hδ_pos hδ_le)
  rw [Set.mem_ofPred_eq] at hω ⊢; linarith

/-- **Unified high-probability Fournier--Guillin empirical $W_1$ concentration for all `1 ≤ d`
(`2 * N` fluctuation denominator).** -/
theorem measureReal_wassersteinEDist_one_empirical_gt_le_all_dim {d : ℕ} (_hd : 1 ≤ d) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] {S : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → S.Nonempty → μ Sᶜ = 0 →
      ∀ {D : ℝ}, 0 ≤ D → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ω : Fin N → EuclideanSpace ℝ (Fin d) |
          C * D * empiricalWassersteinRateFactor d N +
            D * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ))) <
          (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal} ≤ δ :=
  ⟨empiricalWassersteinRateConst d, empiricalWassersteinRateConst_pos d,
    fun N _ μ _ _ hS_meas hS_ne hsupp _ hD_nonneg hD _ hδ_pos hδ_le ↦
      measureReal_wassersteinEDist_one_empirical_gt_const_le_all_dim d N μ hS_meas hS_ne hsupp
        hD_nonneg hD hδ_pos hδ_le⟩

/-- **Unified high-probability Fournier--Guillin empirical $W_1$ concentration for all `1 ≤ d`
(`N` fluctuation denominator).** -/
theorem measureReal_wassersteinEDist_one_empirical_gt_sqrt_div_le_all_dim {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] {S : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → S.Nonempty → μ Sᶜ = 0 →
      ∀ {D : ℝ}, 0 ≤ D → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ω : Fin N → EuclideanSpace ℝ (Fin d) |
          C * D * empiricalWassersteinRateFactor d N +
            D * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) <
          (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal} ≤ δ := by
  obtain ⟨C, hC_pos, hC⟩ := measureReal_wassersteinEDist_one_empirical_gt_le_all_dim hd
  refine ⟨C, hC_pos, fun N _ μ _ S hS_meas hS_ne hsupp D hD_nonneg hD δ hδ_pos hδ_le ↦ ?_⟩
  have hr := fluc_radius_two_le hD_nonneg
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) hδ_pos hδ_le
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hC N μ hS_meas hS_ne hsupp hD_nonneg hD hδ_pos hδ_le)
  rw [Set.mem_ofPred_eq] at hω ⊢; linarith

end MultiscaleEuclideanRate

/-! ### 4. Non-vacuity and diameter-sharpness witnesses -/

section Witnesses

/-- **Two-atom diameter-scaling sharpness witness on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`).** -/
theorem exists_twoPoint_empirical_w1_diameter_lower_bound {d : ℕ} (hd : 1 ≤ d) {D : ℝ}
    (hD : 0 < D) (N : ℕ) [NeZero N] :
    ∃ (pMinus pPlus : EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d)))
      (μ : Measure (EuclideanSpace ℝ (Fin d))),
      S = {pMinus, pPlus} ∧ MeasurableSet S ∧ S.Nonempty ∧ dist pMinus pPlus = D ∧
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) ∧ IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ω : Fin N → EuclideanSpace ℝ (Fin d) | ∀ m : Fin N, ω m = pPlus} = (1 / 2 : ℝ) ^ N ∧
      ∀ ω : Fin N → EuclideanSpace ℝ (Fin d), (∀ m : Fin N, ω m = pPlus) →
        (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal = D / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let pPlus : EuclideanSpace ℝ (Fin d) := (D / 2) • e₀
  let pMinus : EuclideanSpace ℝ (Fin d) := -(D / 2) • e₀
  let S : Set (EuclideanSpace ℝ (Fin d)) := {pMinus, pPlus}
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac pMinus + (1 / 2 : ℝ≥0∞) • Measure.dirac pPlus
  have hdist : dist pMinus pPlus = D := by
    rw [dist_eq_norm, show pMinus - pPlus = (-D) • e₀ by dsimp only [pMinus, pPlus]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hD, show ‖e₀‖ = 1 by simp [e₀], mul_one]
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton pMinus).union (measurableSet_singleton pPlus)
  have hS_diam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D := by
    rintro x (rfl | rfl) y (rfl | rfl) <;>
      first | simp [hD.le] | exact hdist.le | (rw [dist_comm]; exact hdist.le)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hsupp : μ Sᶜ = 0 := by
    simp [μ, Measure.dirac_apply' _ hS_meas.compl, show pMinus ∉ Sᶜ from fun h ↦ h (Or.inl rfl),
      show pPlus ∉ Sᶜ from fun h ↦ h (Or.inr rfl)]
  have hp_ne : pMinus ≠ pPlus := fun heq ↦ by
    have h0 : dist pMinus pPlus = 0 := by rw [heq, dist_self]
    linarith
  have hμ_pPlus : μ {pPlus} = (1 / 2 : ℝ≥0∞) := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton pPlus), hp_ne]
  have hevent_prob : (Measure.pi fun _ : Fin N ↦ μ).real
      {ω : Fin N → EuclideanSpace ℝ (Fin d) | ∀ m : Fin N, ω m = pPlus} = (1 / 2 : ℝ) ^ N := by
    have hset : {ω : Fin N → EuclideanSpace ℝ (Fin d) | ∀ m : Fin N, ω m = pPlus} =
        Set.univ.pi fun _ : Fin N ↦ ({pPlus} : Set (EuclideanSpace ℝ (Fin d))) := by ext ω; simp
    rw [hset, Measure.real_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hμ_pPlus, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
  refine ⟨pMinus, pPlus, S, μ, rfl, hS_meas, ⟨pMinus, Or.inl rfl⟩, hdist, hS_diam, hprob, hsupp,
    hevent_prob, fun ω hω ↦ ?_⟩
  have hemp_eq : (TauCeti.Probability.empiricalMeasureOfFintype ω :
      Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac pPlus := by
    rw [funext hω, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ← Finset.sum_smul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N),
      one_smul]
  have hf_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ edist x pPlus :=
    measurable_edist.comp (measurable_id.prodMk measurable_const)
  rw [hemp_eq, @TauCeti.wassersteinEDist_dirac_right _ _ _ _ measurable_edist 1 μ hprob pPlus,
    eLpNorm_one_eq_lintegral_eNorm hf_meas.aestronglyMeasurable]
  simp only [eNorm_eq_self, μ]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf_meas, lintegral_dirac' _ hf_meas, edist_self, smul_zero, add_zero,
    smul_eq_mul, edist_dist, hdist, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hD.le]; ring

/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`.** -/
theorem exists_bounded_empirical_w1_concentration_witness :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 3))) (μ : Measure (EuclideanSpace ℝ (Fin 3))) (D : ℝ),
      0 < D ∧ MeasurableSet S ∧ S.Nonempty ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) ∧
      IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧
      (∃ ω₀ : Fin 4 → EuclideanSpace ℝ (Fin 3),
        (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω₀ :
          Measure (EuclideanSpace ℝ (Fin 3)))).toReal = 1) ∧
      ∫ ω : Fin 4 → EuclideanSpace ℝ (Fin 3), (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (EuclideanSpace ℝ (Fin 3)))).toReal ∂(Measure.pi fun _ : Fin 4 ↦ μ) ≤
        empiricalWassersteinRateConst 3 * D * (4 : ℝ) ^ (-(1 : ℝ) / 3) ∧
      (Measure.pi fun _ : Fin 4 ↦ μ).real
        {ω : Fin 4 → EuclideanSpace ℝ (Fin 3) |
          empiricalWassersteinRateConst 3 * D * (4 : ℝ) ^ (-(1 : ℝ) / 3) +
            D * Real.sqrt (Real.log 4 / 8) <
          (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (EuclideanSpace ℝ (Fin 3)))).toReal} ≤ (1 / 4 : ℝ) := by
  obtain ⟨_, pPlus, S, μ, _, hS_meas, hS_ne, _, hS_diam, hprob, hsupp, _, hval⟩ :=
    exists_twoPoint_empirical_w1_diameter_lower_bound (d := 3) (by omega) (D := 2) zero_lt_two 4
  have hpt : (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype
      (fun _ : Fin 4 ↦ pPlus) : Measure (EuclideanSpace ℝ (Fin 3)))).toReal = 1 := by
    simpa using hval (fun _ ↦ pPlus) fun _ ↦ rfl
  have hint := integral_wassersteinEDist_one_empirical_le_of_ge_three (d := 3) (by omega) 4 μ
    hS_meas hS_ne hsupp (D := 2) (by norm_num) hS_diam
  have hconc := measureReal_wassersteinEDist_one_empirical_gt_const_le_all_dim 3 4 μ
    hS_meas hS_ne hsupp (D := 2) (by norm_num) hS_diam (δ := 1 / 4) (by norm_num) (by norm_num)
  rw [empiricalWassersteinRateFactor_of_ge_three (by omega)] at hconc
  refine ⟨S, μ, 2, zero_lt_two, hS_meas, hS_ne, hS_diam, hprob, hsupp, ⟨fun _ ↦ pPlus, hpt⟩,
    ?_, ?_⟩
  · simpa using hint
  · simpa [show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num,
      show 2 * (4 : ℝ) = 8 by norm_num] using hconc

end Witnesses

end MeasureTheory
