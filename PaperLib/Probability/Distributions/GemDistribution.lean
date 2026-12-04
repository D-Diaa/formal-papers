module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The Griffiths--Engen--McCloskey Residual Allocation Distribution

This module develops the Griffiths--Engen--McCloskey residual allocation distribution
`GEM(θ)` (`θ > 0`) on `ℕ → ℝ`, constructed from an independent sequence of `Beta(1, θ)`
stick-breaking fractions via `MeasureTheory.Measure.infinitePi`:
1. Residual allocation weights (`gemWeight`), telescoping partial sums, and unit-interval bounds.
2. The product law `gemMeasure θ` and almost-sure normalization `∑' n, gemWeight y n = 1`.
3. Exact raw, residual, and mixed second-order moments of `Beta(1, θ)`.
4. Exact `GEM(θ)` coincidence sums `∑' k, ∫ gemWeight y k ^ n dGEM(θ)` and off-diagonal squared
   sums `2 * ∑' k, ∑' l, ∫ gemWeight y k ^ 2 * gemWeight y (k + l + 1) ^ 2 dGEM(θ)`.
5. Absolute convergence and exact confluent hypergeometric power series at `θ = 3 / 2` for the
   three-state exponential product characteristic functional `gemNematicCharFun`.

## Main declarations

- `ProbabilityTheory.gemWeight`, `ProbabilityTheory.gemWeight_def`,
  `ProbabilityTheory.gemWeight_zero`, `ProbabilityTheory.gemWeight_succ`,
  `ProbabilityTheory.gemWeight_nonneg`, `ProbabilityTheory.sum_range_gemWeight`,
  `ProbabilityTheory.gemWeight_le_one`, `ProbabilityTheory.summable_gemWeight`,
  `ProbabilityTheory.tsum_gemWeight_le_one`, `ProbabilityTheory.measurable_gemWeight`.
- `ProbabilityTheory.gemMeasure`, `ProbabilityTheory.gemMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_gemMeasure`,
  `ProbabilityTheory.ae_mem_Ioo_gemMeasure`, `ProbabilityTheory.ae_mem_Icc_gemMeasure`,
  `ProbabilityTheory.tsum_gemWeight_ae_eq_one`.
- `ProbabilityTheory.integral_pow_betaMeasure_one`,
  `ProbabilityTheory.integral_one_sub_pow_betaMeasure_one`,
  `ProbabilityTheory.integral_sq_mul_one_sub_sq_betaMeasure_one`.
- `ProbabilityTheory.tsum_integral_gemWeight_pow`,
  `ProbabilityTheory.tsum_integral_gemWeight_sq_mul_sq`.
- `ProbabilityTheory.gemNematicCharFun`, `ProbabilityTheory.gemNematicCharFun_def`,
  `ProbabilityTheory.multipliable_gemNematicFactor`, `ProbabilityTheory.gemNematicCharFun_zero`,
  `ProbabilityTheory.gemNematicCharFun_three_halves`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Residual allocation weights -/

/-- The `n`-th residual allocation (stick-breaking) weight associated with a sequence
`y : ℕ → ℝ` of break fractions. -/
@[expose] def gemWeight (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (1 - y j)) * y n

/-- Definitional unfolding of `ProbabilityTheory.gemWeight`. -/
theorem gemWeight_def (y : ℕ → ℝ) (n : ℕ) :
    gemWeight y n = (∏ j ∈ Finset.range n, (1 - y j)) * y n := rfl

@[simp, grind =]
theorem gemWeight_zero (y : ℕ → ℝ) : gemWeight y 0 = y 0 := by simp [gemWeight_def]

theorem gemWeight_succ (y : ℕ → ℝ) (n : ℕ) :
    gemWeight y (n + 1) = (∏ j ∈ Finset.range (n + 1), (1 - y j)) * y (n + 1) := rfl

/-- Non-negativity of `gemWeight y n` when all stick-breaking fractions lie in `[0, 1]`. -/
theorem gemWeight_nonneg {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ gemWeight y n :=
  mul_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hy j).2) (hy n).1

/-- Telescoping identity for the finite partial sums of residual allocation weights. -/
theorem sum_range_gemWeight (y : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, gemWeight y n = 1 - ∏ j ∈ Finset.range N, (1 - y j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, gemWeight_def, Finset.prod_range_succ]; ring

/-- Every residual allocation weight is bounded above by `1` when `y j ∈ [0, 1]` for all `j`. -/
theorem gemWeight_le_one {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    gemWeight y n ≤ 1 := by
  have hle : gemWeight y n ≤ ∑ k ∈ Finset.range (n + 1), gemWeight y k :=
    Finset.single_le_sum (fun k _ ↦ gemWeight_nonneg hy k)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [sum_range_gemWeight] at hle
  linarith [Finset.prod_nonneg (s := Finset.range (n + 1)) fun j _ ↦ sub_nonneg.mpr (hy j).2]

/-- Summability of residual allocation weights when `y j ∈ [0, 1]` for all `j`. -/
theorem summable_gemWeight {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    Summable (gemWeight y) := by
  refine summable_of_sum_range_le (c := 1) (fun n ↦ gemWeight_nonneg hy n) fun N ↦ ?_
  rw [sum_range_gemWeight]
  linarith [Finset.prod_nonneg (s := Finset.range N) fun j _ ↦ sub_nonneg.mpr (hy j).2]

/-- The total mass of residual allocation weights is at most `1` on `[0, 1]^ℕ`. -/
theorem tsum_gemWeight_le_one {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    ∑' n : ℕ, gemWeight y n ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le (fun n ↦ gemWeight_nonneg hy n) fun N ↦ ?_
  rw [sum_range_gemWeight]
  linarith [Finset.prod_nonneg (s := Finset.range N) fun j _ ↦ sub_nonneg.mpr (hy j).2]

/-- Measurability of the `n`-th residual allocation weight on `ℕ → ℝ`. -/
theorem measurable_gemWeight (n : ℕ) : Measurable fun y : ℕ → ℝ ↦ gemWeight y n := by
  unfold gemWeight; fun_prop

/-! ### 2. The GEM(θ) product law and stick-breaking invariance -/

/-- The Griffiths--Engen--McCloskey distribution `GEM(θ)` on `ℕ → ℝ`, realized as the
infinite product of i.i.d. `Beta(1, θ)` stick-breaking distributions. -/
@[expose] def gemMeasure (θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ betaMeasure 1 θ)

/-- Definitional unfolding of `ProbabilityTheory.gemMeasure`. -/
theorem gemMeasure_def (θ : ℝ) :
    gemMeasure θ = Measure.infinitePi (fun _ : ℕ ↦ betaMeasure 1 θ) := rfl

/-- For `0 < θ`, `gemMeasure θ` is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_gemMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (gemMeasure θ) := by
  have : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta zero_lt_one hθ
  rw [gemMeasure_def]; infer_instance

/-- Almost surely under `gemMeasure θ`, every break fraction lies in `(0, 1)`. -/
theorem ae_mem_Ioo_gemMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ y ∂gemMeasure θ, ∀ j : ℕ, y j ∈ Set.Ioo (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta zero_lt_one hθ
  rw [gemMeasure_def, ae_all_iff]
  exact fun j ↦ (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ betaMeasure 1 θ) j).quasiMeasurePreserving.ae (ae_mem_Ioo_betaMeasure 1 θ)

/-- Almost surely under `gemMeasure θ`, every break fraction lies in `[0, 1]`. -/
theorem ae_mem_Icc_gemMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ y ∂gemMeasure θ, ∀ j : ℕ, y j ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_mem_Ioo_gemMeasure hθ] with y hy j
  exact Set.Ioo_subset_Icc_self (hy j)

private def streamCons (x : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => y n

private lemma gemWeight_streamCons_zero (x : ℝ) (y : ℕ → ℝ) :
    gemWeight (streamCons x y) 0 = x := by simp [gemWeight_def, streamCons]

private lemma gemWeight_streamCons_succ (x : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    gemWeight (streamCons x y) (n + 1) = (1 - x) * gemWeight y n := by
  simp [gemWeight_def, streamCons, Finset.prod_range_succ']; ring

private lemma measurable_streamCons :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦ streamCons p.1 p.2 :=
  measurable_pi_iff.mpr fun n ↦ by cases n <;> dsimp [streamCons] <;> fun_prop

private lemma map_streamCons_gemMeasure {θ : ℝ} (hθ : 0 < θ) :
    ((betaMeasure 1 θ).prod (gemMeasure θ)).map
      (fun p : ℝ × (ℕ → ℝ) ↦ streamCons p.1 p.2) = gemMeasure θ := by
  have : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta zero_lt_one hθ
  have : IsProbabilityMeasure (gemMeasure θ) := isProbabilityMeasure_gemMeasure hθ
  rw [gemMeasure_def]
  refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ betaMeasure 1 θ) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_streamCons
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have hpre : (fun p : ℝ × (ℕ → ℝ) ↦ streamCons p.1 p.2) ⁻¹' (Set.pi s t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi s' (fun n ↦ t (n + 1)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s', Finset.mem_preimage]
    refine ⟨fun h ↦ ⟨?_, fun n hn ↦ h (n + 1) hn⟩, fun ⟨h0, hs'⟩ i hi ↦ ?_⟩
    · split_ifs with h0
      · exact h 0 h0
      · trivial
    · cases i with
      | zero => simp only [hi, ↓reduceIte] at h0; exact h0
      | succ n => exact hs' n hi
  rw [hpre, Measure.prod_prod]
  conv_lhs =>
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ betaMeasure 1 θ) (fun n _ ↦ ht (n + 1))]
  by_cases h0 : 0 ∈ s
  · simp only [h0, ↓reduceIte]
    have himg : s'.image Nat.succ = s.erase 0 := by
      ext i; simp only [s', Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
      cases i <;> simp
    rw [← Finset.insert_erase h0, Finset.prod_insert (Finset.notMem_erase 0 s), ← himg,
      Finset.prod_image Nat.succ_injective.injOn]
  · simp only [h0, ↓reduceIte, measure_univ, one_mul]
    have himg : s'.image Nat.succ = s := by
      ext i; simp only [s', Finset.mem_image, Finset.mem_preimage]; cases i <;> simp [h0]
    conv_rhs => rw [← himg, Finset.prod_image Nat.succ_injective.injOn]

/-! ### 3. Exact Beta(1, θ) moments and almost-sure normalization -/

/-- Exact `n`-th raw moment of `Beta(1, θ)` for `0 < θ`. -/
theorem integral_pow_betaMeasure_one {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∫ x, x ^ n ∂betaMeasure 1 θ =
      Real.Gamma (1 + θ) * Real.Gamma (n + 1) / Real.Gamma (n + 1 + θ) := by
  rw [TauCeti.Probability.integral_pow_betaMeasure zero_lt_one hθ n, Real.Gamma_one, one_mul,
    mul_comm (Real.Gamma ((1 : ℝ) + (n : ℝ))),
    show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring,
    show (1 : ℝ) + θ + (n : ℝ) = (n : ℝ) + 1 + θ by ring]

/-- Exact `n`-th residual moment `∫ (1 - x)^n dBeta(1, θ) = θ / (n + θ)` for `0 < θ`. -/
theorem integral_one_sub_pow_betaMeasure_one {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∫ x, (1 - x) ^ n ∂betaMeasure 1 θ = θ / (n + θ) := by
  have hcongr : (fun x : ℝ ↦ (1 - x) ^ n) =ᵐ[betaMeasure 1 θ]
      fun x : ℝ ↦ x ^ (0 : ℝ) * (1 - x) ^ (n : ℝ) := by
    filter_upwards [ae_mem_Ioo_betaMeasure 1 θ] with x _
    rw [Real.rpow_zero, one_mul, Real.rpow_natCast]
  rw [integral_congr_ae hcongr,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure zero_lt_one hθ
      (by positivity) (by positivity),
    add_zero, ProbabilityTheory.beta_one_left (by positivity), ProbabilityTheory.beta_one_left hθ]
  field_simp [hθ.ne', (by positivity : (θ + (n : ℝ)) ≠ 0)]; ring

/-- Exact mixed second moment `∫ x^2 (1 - x)^2 dBeta(1, θ)` for `0 < θ`. -/
theorem integral_sq_mul_one_sub_sq_betaMeasure_one {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, x ^ 2 * (1 - x) ^ 2 ∂betaMeasure 1 θ = 2 * θ / ((θ + 2) * (θ + 3) * (θ + 4)) := by
  have hcongr : (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2) =ᵐ[betaMeasure 1 θ]
      fun x : ℝ ↦ x ^ (2 : ℝ) * (1 - x) ^ (2 : ℝ) := by
    filter_upwards [ae_mem_Ioo_betaMeasure 1 θ] with x _; norm_cast
  rw [integral_congr_ae hcongr,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure zero_lt_one hθ
      (by positivity) (by positivity),
    show (1 : ℝ) + 2 = (1 + 1) + 1 by norm_num,
    ProbabilityTheory.beta_add_one_left (by norm_num) (by positivity),
    ProbabilityTheory.beta_add_one_left (by norm_num) (by positivity),
    ProbabilityTheory.beta_one_left (by positivity), ProbabilityTheory.beta_one_left hθ]
  field_simp [hθ.ne', (by positivity : θ + 2 ≠ 0),
    (by positivity : θ + 3 ≠ 0), (by positivity : θ + 4 ≠ 0)]; ring

/-- Almost surely under `gemMeasure θ` (`0 < θ`), the stick-breaking weights sum to `1`. -/
theorem tsum_gemWeight_ae_eq_one {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ y ∂gemMeasure θ, ∑' n : ℕ, gemWeight y n = 1 := by
  have : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta zero_lt_one hθ
  have : IsProbabilityMeasure (gemMeasure θ) := isProbabilityMeasure_gemMeasure hθ
  let P : ℕ → (ℕ → ℝ) → ℝ := fun N y ↦ ∏ j ∈ Finset.range N, (1 - y j)
  have hP_meas : ∀ N, Measurable (P N) := fun N ↦ by dsimp [P]; fun_prop
  have hP_bound : ∀ N, ∀ᵐ y ∂gemMeasure θ, ‖P N y‖ ≤ (1 : ℝ) := by
    intro N; filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hy j).2)]
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.prod_range_succ]
        exact (mul_le_mul ih (sub_le_self 1 (hy N).1) (sub_nonneg.mpr (hy N).2)
          zero_le_one).trans (mul_one 1).le
  have hP_lim : ∀ᵐ y ∂gemMeasure θ,
      Tendsto (fun N ↦ P N y) atTop (𝓝 (1 - ∑' n : ℕ, gemWeight y n)) := by
    filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
    refine (tendsto_const_nhds.sub (summable_gemWeight hy).hasSum.tendsto_sum_nat).congr fun N ↦ ?_
    rw [sum_range_gemWeight]; ring
  have hInt_P : ∀ N, ∫ y, P N y ∂gemMeasure θ = (θ / (1 + θ)) ^ N := by
    intro N; induction N with
    | zero => simp [P, integral_const]
    | succ N ih =>
        conv_lhs => rw [← map_streamCons_gemMeasure hθ]
        rw [integral_map measurable_streamCons.aemeasurable
          (by rw [map_streamCons_gemMeasure hθ]; exact (hP_meas (N + 1)).aestronglyMeasurable)]
        have hrew : ∀ p : ℝ × (ℕ → ℝ),
            P (N + 1) (streamCons p.1 p.2) = (1 - p.1) * P N p.2 := fun ⟨x, y'⟩ ↦ by
          simp [P, streamCons, Finset.prod_range_succ']; ring
        simp_rw [hrew]
        rw [MeasureTheory.integral_prod_mul (fun x : ℝ ↦ 1 - x) (fun y' : ℕ → ℝ ↦ P N y'), ih,
          show ∫ x, (1 - x) ∂betaMeasure 1 θ = θ / (1 + θ) by
            simpa using integral_one_sub_pow_betaMeasure_one hθ 1, pow_succ']
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (hP_meas N).aestronglyMeasurable) (integrable_const 1) hP_bound hP_lim
  have hlim_zero : Tendsto (fun N ↦ ∫ y, P N y ∂gemMeasure θ) atTop (𝓝 0) := by
    simp_rw [hInt_P]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith))
  have hnonneg : 0 ≤ᵐ[gemMeasure θ] fun y ↦ 1 - ∑' n : ℕ, gemWeight y n := by
    filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
    exact sub_nonneg.mpr (tsum_gemWeight_le_one hy)
  have hint_pos : Integrable (fun y ↦ 1 - ∑' n : ℕ, gemWeight y n) (gemMeasure θ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (AEStronglyMeasurable.sub aestronglyMeasurable_const
        (Measurable.tsum fun n ↦ measurable_gemWeight n).aestronglyMeasurable) ?_
    filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (tsum_gemWeight_le_one hy))]
    linarith [(summable_gemWeight hy).hasSum.nonneg fun n ↦ gemWeight_nonneg hy n]
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_pos).mp
    (tendsto_nhds_unique hdct hlim_zero)
  filter_upwards [hae_zero] with y hy; exact (sub_eq_zero.mp hy).symm

/-! ### 4. Exact GEM(θ) coincidence and size-biased moment sums -/

/-- Exact `n`-th coincidence moment sum `∑' k, ∫ gemWeight y k ^ n dGEM(θ)` for `0 < θ` and
`1 ≤ n`. -/
theorem tsum_integral_gemWeight_pow {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, ∫ y, gemWeight y k ^ n ∂gemMeasure θ =
      Real.Gamma (1 + θ) * Real.Gamma n / Real.Gamma (n + θ) := by
  have : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta zero_lt_one hθ
  have : IsProbabilityMeasure (gemMeasure θ) := isProbabilityMeasure_gemMeasure hθ
  have hint_k : ∀ k : ℕ, ∫ y, gemWeight y k ^ n ∂gemMeasure θ =
      (θ / (n + θ)) ^ k *
        (Real.Gamma (1 + θ) * Real.Gamma (n + 1) / Real.Gamma (n + 1 + θ)) := by
    intro k; induction k with
    | zero =>
        conv_lhs => rw [← map_streamCons_gemMeasure hθ]
        rw [integral_map measurable_streamCons.aemeasurable
          (by rw [map_streamCons_gemMeasure hθ]
              exact ((measurable_gemWeight 0).pow_const n).aestronglyMeasurable)]
        have hrew : ∀ p : ℝ × (ℕ → ℝ), gemWeight (streamCons p.1 p.2) 0 ^ n = p.1 ^ n :=
          fun p ↦ by rw [gemWeight_streamCons_zero]
        simp_rw [hrew]
        rw [MeasureTheory.integral_fun_fst (fun x : ℝ ↦ x ^ n), probReal_univ, one_smul,
          integral_pow_betaMeasure_one hθ n, pow_zero, one_mul]
    | succ k ih =>
        conv_lhs => rw [← map_streamCons_gemMeasure hθ]
        rw [integral_map measurable_streamCons.aemeasurable
          (by rw [map_streamCons_gemMeasure hθ]
              exact ((measurable_gemWeight (k + 1)).pow_const n).aestronglyMeasurable)]
        have hrew : ∀ p : ℝ × (ℕ → ℝ),
            gemWeight (streamCons p.1 p.2) (k + 1) ^ n =
              (1 - p.1) ^ n * gemWeight p.2 k ^ n := fun ⟨x, y'⟩ ↦ by
          rw [gemWeight_streamCons_succ, mul_pow]
        simp_rw [hrew]
        rw [MeasureTheory.integral_prod_mul (fun x : ℝ ↦ (1 - x) ^ n)
            (fun y' : ℕ → ℝ ↦ gemWeight y' k ^ n),
          integral_one_sub_pow_betaMeasure_one hθ n, ih, pow_succ', mul_assoc]
  simp_rw [hint_k, tsum_mul_right]
  have hlt : θ / ((n : ℝ) + θ) < 1 :=
    (div_lt_one (by positivity)).mpr (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
  rw [tsum_geometric_of_lt_one (by positivity) hlt]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : 1 - θ / ((n : ℝ) + θ) = (n : ℝ) / ((n : ℝ) + θ) := by
    field_simp [(by positivity : (n : ℝ) + θ ≠ 0)]; ring
  rw [hsub, inv_div, Real.Gamma_add_one hn_pos.ne',
    show (n : ℝ) + 1 + θ = ((n : ℝ) + θ) + 1 by ring, Real.Gamma_add_one (by positivity)]
  field_simp [hn_pos.ne', (by positivity : (n : ℝ) + θ ≠ 0),
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + θ)).ne']

/-- Exact double off-diagonal squared-weight sum under `GEM(θ)` for `0 < θ`. -/
theorem tsum_integral_gemWeight_sq_mul_sq {θ : ℝ} (hθ : 0 < θ) :
    2 * ∑' k : ℕ, ∑' l : ℕ,
      ∫ y, gemWeight y k ^ 2 * gemWeight y (k + l + 1) ^ 2 ∂gemMeasure θ =
        θ * Real.Gamma (1 + θ) / Real.Gamma (4 + θ) := by
  have : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta zero_lt_one hθ
  have : IsProbabilityMeasure (gemMeasure θ) := isProbabilityMeasure_gemMeasure hθ
  have hmeas : ∀ a b : ℕ,
      AEStronglyMeasurable (fun y ↦ gemWeight y a ^ 2 * gemWeight y b ^ 2) (gemMeasure θ) :=
    fun a b ↦ (((measurable_gemWeight a).pow_const 2).mul
      ((measurable_gemWeight b).pow_const 2)).aestronglyMeasurable
  have hzero : ∀ l : ℕ,
      ∫ y, gemWeight y 0 ^ 2 * gemWeight y (l + 1) ^ 2 ∂gemMeasure θ =
        (2 * θ / ((θ + 2) * (θ + 3) * (θ + 4))) * ∫ y, gemWeight y l ^ 2 ∂gemMeasure θ := by
    intro l
    conv_lhs => rw [← map_streamCons_gemMeasure hθ]
    rw [integral_map measurable_streamCons.aemeasurable
      (by rw [map_streamCons_gemMeasure hθ]; exact hmeas 0 (l + 1))]
    have hrew : ∀ p : ℝ × (ℕ → ℝ),
        gemWeight (streamCons p.1 p.2) 0 ^ 2 * gemWeight (streamCons p.1 p.2) (l + 1) ^ 2 =
          (p.1 ^ 2 * (1 - p.1) ^ 2) * gemWeight p.2 l ^ 2 := fun ⟨x, y'⟩ ↦ by
      rw [gemWeight_streamCons_zero, gemWeight_streamCons_succ]; ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_prod_mul (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2)
        (fun y' : ℕ → ℝ ↦ gemWeight y' l ^ 2), integral_sq_mul_one_sub_sq_betaMeasure_one hθ]
  have hsucc : ∀ k l : ℕ,
      ∫ y, gemWeight y (k + 1) ^ 2 * gemWeight y (k + 1 + l + 1) ^ 2 ∂gemMeasure θ =
        (θ / (4 + θ)) * ∫ y, gemWeight y k ^ 2 * gemWeight y (k + l + 1) ^ 2 ∂gemMeasure θ := by
    intro k l
    conv_lhs => rw [← map_streamCons_gemMeasure hθ]
    rw [integral_map measurable_streamCons.aemeasurable
      (by rw [map_streamCons_gemMeasure hθ]; exact hmeas (k + 1) (k + 1 + l + 1))]
    have hrew : ∀ p : ℝ × (ℕ → ℝ),
        gemWeight (streamCons p.1 p.2) (k + 1) ^ 2 *
          gemWeight (streamCons p.1 p.2) (k + 1 + l + 1) ^ 2 =
            (1 - p.1) ^ 4 * (gemWeight p.2 k ^ 2 * gemWeight p.2 (k + l + 1) ^ 2) :=
      fun p ↦ by
        rw [gemWeight_streamCons_succ p.1 p.2 k, gemWeight_streamCons_succ p.1 p.2 (k + 1 + l),
          Nat.add_right_comm k 1 l]; ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_prod_mul (fun x : ℝ ↦ (1 - x) ^ 4)
        (fun y' : ℕ → ℝ ↦ gemWeight y' k ^ 2 * gemWeight y' (k + l + 1) ^ 2),
      show ∫ x, (1 - x) ^ 4 ∂betaMeasure 1 θ = θ / (4 + θ) by
        simpa using integral_one_sub_pow_betaMeasure_one hθ 4]
  have hinner : ∀ k : ℕ,
      (∑' l : ℕ, ∫ y, gemWeight y k ^ 2 * gemWeight y (k + l + 1) ^ 2 ∂gemMeasure θ) =
        (θ / (4 + θ)) ^ k * ((2 * θ / ((θ + 2) * (θ + 3) * (θ + 4))) *
          (Real.Gamma (1 + θ) * Real.Gamma 2 / Real.Gamma (2 + θ))) := by
    intro k; induction k with
    | zero =>
        simp_rw [zero_add, hzero, tsum_mul_left]
        rw [tsum_integral_gemWeight_pow hθ (by norm_num : 1 ≤ 2), pow_zero, one_mul]; norm_num
    | succ k ih => simp_rw [hsucc, tsum_mul_left, ih]; rw [pow_succ']; ring
  simp_rw [hinner, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)),
    show 1 - θ / ((4 : ℝ) + θ) = 4 / ((4 : ℝ) + θ) by
      field_simp [(by positivity : (4 : ℝ) + θ ≠ 0)]; ring, inv_div,
    show (4 : ℝ) + θ = (θ + 3) + 1 by ring, Real.Gamma_add_one (by positivity),
    show θ + 3 = (θ + 2) + 1 by ring, Real.Gamma_add_one (by positivity),
    show θ + 2 = (2 : ℝ) + θ by ring, Real.Gamma_two]
  field_simp [hθ.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < 2 + θ)).ne',
    (by positivity : 2 + θ ≠ 0), (by positivity : 2 + θ + 1 ≠ 0),
    (by positivity : 2 + θ + 1 + 1 ≠ 0), (by positivity : (4 : ℝ) + θ ≠ 0)]; ring

/-! ### 5. Exact GEM(3 / 2) exponential product characteristic functional -/

/-- Characteristic functional
`∫ y, exp (-(2 / 3) * z) * ∏' j, (1 / 3 + (2 / 3) * exp (z * gemWeight y j)) dGEM(θ)`
associated with a three-state isotropic nematic mixture on residual allocation weights. -/
@[expose] def gemNematicCharFun (θ : ℝ) (z : ℂ) : ℂ :=
  ∫ y, Complex.exp (-(2 / 3 : ℂ) * z) *
    ∏' j : ℕ, ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j)) ∂gemMeasure θ

/-- Definitional unfolding of `ProbabilityTheory.gemNematicCharFun`. -/
theorem gemNematicCharFun_def (θ : ℝ) (z : ℂ) :
    gemNematicCharFun θ z =
      ∫ y, Complex.exp (-(2 / 3 : ℂ) * z) *
        ∏' j : ℕ, ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j)) ∂gemMeasure θ :=
  rfl

private lemma norm_gemNematicFactor_sub_one_le {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (z : ℂ) (j : ℕ) :
    ‖((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j)) - 1‖ ≤
      (2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖ * gemWeight y j := by
  rw [show ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j)) - 1 =
      (2 / 3 : ℂ) * (Complex.exp (z * gemWeight y j) - 1) by ring,
    norm_mul, show ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num]
  have hw0 : 0 ≤ gemWeight y j := gemWeight_nonneg hy j
  have hw1 : gemWeight y j ≤ 1 := gemWeight_le_one hy j
  have hexp : ‖Complex.exp (z * gemWeight y j) - 1‖ ≤
      ‖z * gemWeight y j‖ * Real.exp ‖z * gemWeight y j‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (z * gemWeight y j) 1
  have hnorm_w : ‖z * (gemWeight y j : ℂ)‖ = ‖z‖ * gemWeight y j := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hexp_mono : Real.exp (‖z‖ * gemWeight y j) ≤ Real.exp ‖z‖ :=
    Real.exp_le_exp_of_le (mul_le_of_le_one_right (norm_nonneg z) hw1)
  calc
    (2 / 3 : ℝ) * ‖Complex.exp (z * gemWeight y j) - 1‖
      ≤ (2 / 3 : ℝ) * (‖z * gemWeight y j‖ * Real.exp ‖z * gemWeight y j‖) := by gcongr
    _ ≤ (2 / 3 : ℝ) * (‖z‖ * gemWeight y j * Real.exp ‖z‖) := by
        rw [hnorm_w]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_mono (by positivity)) (by positivity)
    _ = (2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖ * gemWeight y j := by ring

private lemma norm_finset_prod_gemNematicFactor_le {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (z : ℂ) (s : Finset ℕ) :
    ‖∏ j ∈ s, ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j))‖ ≤
      Real.exp ((2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖) := by
  classical
  let a : ℕ → ℂ := fun j ↦ ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j)) - 1
  have hsub : ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx,
          show (1 + a x) * (∏ i ∈ s, (1 + a i)) - 1 =
            a x * ((∏ i ∈ s, (1 + a i)) - 1) + a x + ((∏ i ∈ s, (1 + a i)) - 1) by ring]
        calc
          ‖a x * ((∏ i ∈ s, (1 + a i)) - 1) + a x + ((∏ i ∈ s, (1 + a i)) - 1)‖
            ≤ ‖a x * ((∏ i ∈ s, (1 + a i)) - 1) + a x‖ + ‖(∏ i ∈ s, (1 + a i)) - 1‖ :=
                norm_add_le _ _
          _ ≤ (‖a x * ((∏ i ∈ s, (1 + a i)) - 1)‖ + ‖a x‖) + ‖(∏ i ∈ s, (1 + a i)) - 1‖ :=
                add_le_add_left (norm_add_le _ _) _
          _ ≤ ‖a x‖ * ((∏ i ∈ s, (1 + ‖a i‖)) - 1) + ‖a x‖ + ((∏ i ∈ s, (1 + ‖a i‖)) - 1) := by
                rw [norm_mul]; gcongr
          _ = (1 + ‖a x‖) * (∏ i ∈ s, (1 + ‖a i‖)) - 1 := by ring
  have hprod_exp : ∏ i ∈ s, (1 + ‖a i‖) ≤ Real.exp (∑ i ∈ s, ‖a i‖) := by
    clear hsub; rw [Real.exp_sum]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact mul_le_mul (by linarith [Real.add_one_le_exp ‖a x‖]) ih
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_nonneg _)
  have hsum : ∑ j ∈ s, ‖a j‖ ≤ (2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖ := by
    calc
      ∑ j ∈ s, ‖a j‖ ≤ ∑ j ∈ s, (2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖ * gemWeight y j :=
        Finset.sum_le_sum fun j _ ↦ norm_gemNematicFactor_sub_one_le hy z j
      _ = (2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖ * ∑ j ∈ s, gemWeight y j :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖ * 1 := by
          gcongr
          exact (Summable.sum_le_tsum s (fun j _ ↦ gemWeight_nonneg hy j)
            (summable_gemWeight hy)).trans (tsum_gemWeight_le_one hy)
      _ = (2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖ := mul_one _
  have hrew : (∏ j ∈ s, ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j))) =
      ((∏ j ∈ s, (1 + a j)) - 1) + 1 := by
    simp_rw [show ∀ j, (1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j) = 1 + a j from
      fun j ↦ by dsimp [a]; ring]; ring
  rw [hrew]
  calc
    ‖((∏ j ∈ s, (1 + a j)) - 1) + 1‖ ≤ ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ Real.exp (∑ j ∈ s, ‖a j‖) := by rw [norm_one]; linarith
    _ ≤ Real.exp ((2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖) := Real.exp_le_exp_of_le hsum

/-- Absolute convergence (`Multipliable`) of the infinite product in `gemNematicCharFun`
whenever all stick-breaking fractions lie in `[0, 1]`. -/
theorem multipliable_gemNematicFactor {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    Multipliable fun j : ℕ ↦ (1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j) := by
  let f : ℕ → ℂ := fun j ↦ (1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j)
  let C : ℝ := (2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖
  have hsumC : Summable fun j : ℕ ↦ C * gemWeight y j := (summable_gemWeight hy).mul_left C
  have hev : ∀ᶠ j in cofinite, ‖f j - 1‖ ≤ 1 / 2 := by
    filter_upwards [hsumC.tendsto_cofinite_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
    exact (norm_gemNematicFactor_sub_one_le hy z j).trans hj
  have hlog_sum : Summable fun j : ℕ ↦ Complex.log (f j) := by
    refine Summable.of_norm_bounded_eventually (hsumC.mul_left (3 / 2)) ?_
    filter_upwards [hev] with j hj
    rw [show Complex.log (f j) = Complex.log (1 + (f j - 1)) by ring_nf]
    exact (Complex.norm_log_one_add_half_le_self hj).trans
      (mul_le_mul_of_nonneg_left (norm_gemNematicFactor_sub_one_le hy z j) (by norm_num))
  have hexp_prod : Multipliable fun j : ℕ ↦ Complex.exp (Complex.log (f j)) :=
    ⟨_, by simpa only [Function.comp_def, ← Complex.exp_eq_exp_ℂ] using hlog_sum.hasSum.exp⟩
  refine hexp_prod.congr_cofinite₀ (fun j ↦ Complex.exp_ne_zero _) ?_
  filter_upwards [hev] with j hj
  refine Complex.exp_log fun hfz ↦ ?_
  rw [hfz, zero_sub, norm_neg, norm_one] at hj; linarith

/-- Normalization of `gemNematicCharFun θ` at `z = 0` for `0 < θ`. -/
theorem gemNematicCharFun_zero (θ : ℝ) (hθ : 0 < θ) : gemNematicCharFun θ 0 = 1 := by
  have : IsProbabilityMeasure (gemMeasure θ) := isProbabilityMeasure_gemMeasure hθ
  rw [gemNematicCharFun_def]
  have h0 : ∀ y : ℕ → ℝ, Complex.exp (-(2 / 3 : ℂ) * 0) *
      ∏' j : ℕ, ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (0 * gemWeight y j)) = 1 := fun y ↦ by
    simp [show (3 : ℂ)⁻¹ + 2 / 3 = 1 by norm_num]
  simp_rw [h0, integral_const, probReal_univ, one_smul]

private noncomputable def finProdCoeff : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, r, _ => if r = 0 then 1 else 0
  | N + 1, r, w =>
      ∑ m ∈ Finset.range (r + 1),
        (if m = 0 then 1 else (2 / 3 : ℝ) * w 0 ^ m / m.factorial) *
          finProdCoeff N (r - m) (fun n ↦ w (n + 1))

private lemma finProdCoeff_zero_right (N : ℕ) (w : ℕ → ℝ) : finProdCoeff N 0 w = 1 := by
  induction N generalizing w with
  | zero => simp [finProdCoeff]
  | succ N ih => simp [finProdCoeff, ih]

private lemma finProdCoeff_nonneg (N r : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    0 ≤ finProdCoeff N r w := by
  induction N generalizing r w with
  | zero => simp only [finProdCoeff]; split_ifs <;> norm_num
  | succ N ih =>
      simp only [finProdCoeff]
      refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (ih (r - m) fun n ↦ hw (n + 1))
      split_ifs
      · norm_num
      · exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hw 0) _)) (Nat.cast_nonneg _)

private lemma finProdCoeff_le_pow_div_factorial (N r : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    finProdCoeff N r w ≤ (∑ j ∈ Finset.range N, w j) ^ r / r.factorial := by
  induction N generalizing r w with
  | zero => simp only [finProdCoeff]; split_ifs with hr <;> simp [hr]
  | succ N ih =>
      simp only [finProdCoeff]
      calc
        ∑ m ∈ Finset.range (r + 1),
            (if m = 0 then 1 else (2 / 3 : ℝ) * w 0 ^ m / m.factorial) *
              finProdCoeff N (r - m) (fun n ↦ w (n + 1))
          ≤ ∑ m ∈ Finset.range (r + 1),
              (w 0 ^ m / m.factorial) *
                ((∑ j ∈ Finset.range N, w (j + 1)) ^ (r - m) / (r - m).factorial) := by
            refine Finset.sum_le_sum fun m _ ↦ mul_le_mul ?_
              (ih (r - m) fun n ↦ hw (n + 1)) (finProdCoeff_nonneg N (r - m) fun n ↦ hw (n + 1))
              (div_nonneg (pow_nonneg (hw 0) m) (Nat.cast_nonneg _))
            split_ifs with hm
            · subst hm; simp
            · gcongr; exact mul_le_of_le_one_left (pow_nonneg (hw 0) m) (by norm_num)
        _ = (w 0 + ∑ j ∈ Finset.range N, w (j + 1)) ^ r / r.factorial := by
            rw [add_pow, Finset.sum_div]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hle : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [Nat.choose_eq_factorial_div_factorial hle,
              Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle) (by positivity),
              Nat.cast_mul]
            field_simp [(by positivity : (m.factorial : ℝ) ≠ 0),
              (by positivity : ((r - m).factorial : ℝ) ≠ 0),
              (by positivity : (r.factorial : ℝ) ≠ 0)]
        _ = (∑ j ∈ Finset.range (N + 1), w j) ^ r / r.factorial := by
            rw [Finset.sum_range_succ']; ring

private lemma finProdCoeff_gemWeight_le {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (N r : ℕ) : finProdCoeff N r (gemWeight y) ≤ 1 / r.factorial :=
  (finProdCoeff_le_pow_div_factorial N r fun j ↦ gemWeight_nonneg hy j).trans (by
    rw [← one_pow r]; gcongr
    · exact Finset.sum_nonneg fun j _ ↦ gemWeight_nonneg hy j
    · exact (Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ gemWeight_nonneg hy j)
        (summable_gemWeight hy)).trans (tsum_gemWeight_le_one hy))

private lemma finProdCoeff_scale (N r : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    finProdCoeff N r (fun n ↦ c * w n) = c ^ r * finProdCoeff N r w := by
  induction N generalizing r w with
  | zero => simp only [finProdCoeff]; split_ifs with hr <;> simp [hr]
  | succ N ih =>
      simp only [finProdCoeff]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [ih (r - m) (fun n ↦ w (n + 1))]
      split_ifs with hm0
      · subst hm0; simp
      · have hpow : c ^ m * c ^ (r - m) = c ^ r := by rw [← pow_add, Nat.add_sub_of_le hle]
        rw [mul_pow, ← hpow]; ring

private lemma finProdCoeff_mono_left (N r : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    finProdCoeff N r w ≤ finProdCoeff (N + 1) r w := by
  induction N generalizing r w with
  | zero =>
      simp only [finProdCoeff]; split_ifs with hr
      · subst hr; simp
      · refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ ?_
        · split_ifs
          · norm_num
          · exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hw 0) _)) (Nat.cast_nonneg _)
        · split_ifs <;> norm_num
  | succ N ih =>
      simp only [finProdCoeff]
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
        (ih (r - m) fun n ↦ hw (n + 1)) ?_
      split_ifs
      · norm_num
      · exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hw 0) _)) (Nat.cast_nonneg _)

private lemma measurable_finProdCoeff (N r : ℕ) :
    Measurable fun y : ℕ → ℝ ↦ finProdCoeff N r (gemWeight y) := by
  induction N generalizing r with
  | zero => simp only [finProdCoeff]; split_ifs <;> fun_prop
  | succ N ih =>
      have hstep : ∀ y : ℕ → ℝ,
          finProdCoeff (N + 1) r (gemWeight y) =
            ∑ m ∈ Finset.range (r + 1),
              (if m = 0 then 1 else (2 / 3 : ℝ) * y 0 ^ m / m.factorial) *
                (1 - y 0) ^ (r - m) * finProdCoeff N (r - m) (gemWeight fun n ↦ y (n + 1)) := by
        intro y; simp only [finProdCoeff]
        have hy_eq : streamCons (y 0) (fun i ↦ y (i + 1)) = y :=
          funext fun n ↦ by cases n <;> rfl
        have hw_s : (fun n ↦ gemWeight y (n + 1)) =
            fun n ↦ (1 - y 0) * gemWeight (fun i ↦ y (i + 1)) n :=
          funext fun n ↦ by
            conv_lhs => rw [← hy_eq]
            exact gemWeight_streamCons_succ (y 0) (fun i ↦ y (i + 1)) n
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [gemWeight_zero, hw_s, finProdCoeff_scale]; ring
      simp_rw [hstep]
      refine Finset.measurable_sum _ fun m _ ↦ Measurable.mul ?_
        ((ih (r - m)).comp (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)))
      split_ifs <;> fun_prop

private lemma integrable_finProdCoeff {θ : ℝ} (hθ : 0 < θ) (N r : ℕ) :
    Integrable (fun y ↦ finProdCoeff N r (gemWeight y)) (gemMeasure θ) := by
  have : IsProbabilityMeasure (gemMeasure θ) := isProbabilityMeasure_gemMeasure hθ
  refine Integrable.mono' (integrable_const (1 / (r.factorial : ℝ)))
    (measurable_finProdCoeff N r).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (finProdCoeff_nonneg N r fun j ↦ gemWeight_nonneg hy j)]
  exact finProdCoeff_gemWeight_le hy N r

private lemma hasSum_finProdCoeff (N : ℕ) {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (z : ℂ) :
    HasSum (fun r : ℕ ↦ (finProdCoeff N r w : ℂ) * z ^ r)
      (∏ j ∈ Finset.range N, ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * w j))) := by
  induction N generalizing w with
  | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      have h0 : HasSum (fun r : ℕ ↦ (finProdCoeff 0 r w : ℂ) * z ^ r)
          ((finProdCoeff 0 0 w : ℂ) * z ^ 0) :=
        hasSum_single 0 fun r hr ↦ by simp [finProdCoeff, hr]
      simpa [finProdCoeff] using h0
  | succ N ih =>
      rw [Finset.prod_range_succ']
      let c₀ : ℕ → ℂ := fun m ↦
        ((if m = 0 then 1 else (2 / 3 : ℝ) * w 0 ^ m / m.factorial : ℝ) : ℂ) * z ^ m
      have hc₀_sum : HasSum c₀ ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * w 0)) := by
        have hexp : HasSum (fun m : ℕ ↦ (z * w 0) ^ m / m.factorial) (Complex.exp (z * w 0)) := by
          rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
          have hsumm : Summable fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • (z * w 0) ^ m := by
            refine Summable.of_norm ?_
            simp only [norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
            exact (Real.summable_pow_div_factorial ‖z * w 0‖).congr fun m ↦ by ring
          exact hsumm.hasSum.congr_fun fun m ↦ by
            simp only [smul_eq_mul, inv_mul_eq_div, div_eq_mul_inv]
        have h13 : HasSum (fun m : ℕ ↦ if m = 0 then (1 / 3 : ℂ) else 0) (1 / 3 : ℂ) :=
          hasSum_single 0 (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm)
        convert h13.add (hexp.mul_left (2 / 3 : ℂ)) using 1
        ext m; dsimp [c₀]
        by_cases hm0 : m = 0
        · subst hm0; norm_num
        · simp only [hm0, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_natCast]; ring
      have hc₀_norm : Summable fun m : ℕ ↦ ‖c₀ m‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (Real.summable_pow_div_factorial ‖z‖)
        dsimp [c₀]
        rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (by
          split_ifs
          · norm_num
          · exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hw0 0) _)) (Nat.cast_nonneg _))]
        split_ifs with hm0
        · subst hm0; simp
        · calc
            (2 / 3 : ℝ) * w 0 ^ m / m.factorial * ‖z‖ ^ m
              ≤ 1 * 1 / m.factorial * ‖z‖ ^ m := by
                gcongr
                · exact pow_nonneg (hw0 0) m
                · norm_num
                · exact pow_le_one₀ (hw0 0) (hw1 0)
            _ = ‖z‖ ^ m / m.factorial := by ring
      let c₁ : ℕ → ℂ := fun k ↦ (finProdCoeff N k (fun n ↦ w (n + 1)) : ℂ) * z ^ k
      have hc₁_norm : Summable fun k : ℕ ↦ ‖c₁ k‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          ((Real.summable_pow_div_factorial (N * ‖z‖)).mul_left 1)
        dsimp [c₁]
        rw [norm_mul, Complex.norm_real, norm_pow,
          Real.norm_of_nonneg (finProdCoeff_nonneg N k fun n ↦ hw0 (n + 1))]
        have hsum_le : ∑ j ∈ Finset.range N, w (j + 1) ≤ N :=
          (Finset.sum_le_sum fun j _ ↦ hw1 (j + 1)).trans (by simp)
        calc
          finProdCoeff N k (fun n ↦ w (n + 1)) * ‖z‖ ^ k
            ≤ ((∑ j ∈ Finset.range N, w (j + 1)) ^ k / k.factorial) * ‖z‖ ^ k := by
              gcongr; exact finProdCoeff_le_pow_div_factorial N k (fun n ↦ hw0 (n + 1))
          _ ≤ ((N : ℝ) ^ k / k.factorial) * ‖z‖ ^ k := by
              gcongr; exact Finset.sum_nonneg fun j _ ↦ hw0 (j + 1)
          _ = 1 * ((N * ‖z‖) ^ k / k.factorial) := by rw [mul_pow]; ring
      have hcauchy := hasSum_sum_range_mul_of_summable_norm hc₀_norm hc₁_norm
      rw [hc₀_sum.tsum_eq, (ih (fun n ↦ hw0 (n + 1)) (fun n ↦ hw1 (n + 1))).tsum_eq,
        mul_comm] at hcauchy
      convert hcauchy using 1
      ext r; dsimp [finProdCoeff, c₀, c₁]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpow : z ^ m * z ^ (r - m) = z ^ r := by rw [← pow_add, Nat.add_sub_of_le hle]
      rw [← hpow]; ring

private lemma tendsto_integral_finProdCoeff_three_halves (r : ℕ) :
    Tendsto (fun N : ℕ ↦ ∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2)) atTop
      (𝓝 (Real.Gamma (3 / 2 : ℝ) / Real.Gamma (r + (3 / 2 : ℝ)))) := by
  have hθ : (0 : ℝ) < 3 / 2 := by norm_num
  have : IsProbabilityMeasure (betaMeasure 1 (3 / 2)) := isProbabilityMeasureBeta zero_lt_one hθ
  have : IsProbabilityMeasure (gemMeasure (3 / 2)) := isProbabilityMeasure_gemMeasure hθ
  have hlim_exists : ∀ k : ℕ, ∃ L : ℝ,
      Tendsto (fun N ↦ ∫ y, finProdCoeff N k (gemWeight y) ∂gemMeasure (3 / 2)) atTop (𝓝 L) := by
    intro k
    refine ⟨⨆ N, ∫ y, finProdCoeff N k (gemWeight y) ∂gemMeasure (3 / 2),
      tendsto_atTop_ciSup ?_ ⟨1 / (k.factorial : ℝ), ?_⟩⟩
    · intro N₁ N₂ hle
      induction hle with
      | refl => exact le_rfl
      | step _ ih =>
          refine ih.trans (integral_mono_ae (integrable_finProdCoeff hθ _ k)
            (integrable_finProdCoeff hθ _ k) ?_)
          filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
          exact finProdCoeff_mono_left _ k fun j ↦ gemWeight_nonneg hy j
    · rintro _ ⟨N, rfl⟩
      calc
        ∫ y, finProdCoeff N k (gemWeight y) ∂gemMeasure (3 / 2)
          ≤ ∫ _, (1 / (k.factorial : ℝ)) ∂gemMeasure (3 / 2) := by
            refine integral_mono_ae (integrable_finProdCoeff hθ N k) (integrable_const _) ?_
            filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
            exact finProdCoeff_gemWeight_le hy N k
        _ = 1 / (k.factorial : ℝ) := by simp [integral_const]
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      rcases eq_or_ne r 0 with rfl | hr0
      · simp_rw [finProdCoeff_zero_right, integral_const, probReal_univ, one_smul]
        simp [div_self (Real.Gamma_pos_of_pos hθ).ne']
      · rcases hlim_exists r with ⟨L, hL⟩
        have hrec : ∀ N : ℕ,
            ∫ y, finProdCoeff (N + 1) r (gemWeight y) ∂gemMeasure (3 / 2) =
              ((3 / 2 : ℝ) / (r + (3 / 2 : ℝ))) *
                ∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2) +
              (Real.Gamma (3 / 2 : ℝ) / ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) +
              ∑ m ∈ Finset.Ico 1 r,
                (Real.Gamma (r - m + (3 / 2 : ℝ)) /
                  ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) *
                  ∫ y, finProdCoeff N (r - m) (gemWeight y) ∂gemMeasure (3 / 2) := by
          intro N
          conv_lhs => rw [← map_streamCons_gemMeasure hθ]
          rw [integral_map measurable_streamCons.aemeasurable
            (by rw [map_streamCons_gemMeasure hθ]
                exact (integrable_finProdCoeff hθ (N + 1) r).aestronglyMeasurable)]
          let term : ℕ → ℝ × (ℕ → ℝ) → ℝ := fun m p ↦
            ((if m = 0 then 1 else (2 / 3 : ℝ) * p.1 ^ m / m.factorial) *
              (1 - p.1) ^ (r - m)) * finProdCoeff N (r - m) (gemWeight p.2)
          have hexpand : ∀ p : ℝ × (ℕ → ℝ),
              finProdCoeff (N + 1) r (gemWeight (streamCons p.1 p.2)) =
                ∑ m ∈ Finset.range (r + 1), term m p := fun ⟨x, y'⟩ ↦ by
            dsimp [finProdCoeff, term]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [gemWeight_streamCons_zero,
              show (fun n ↦ gemWeight (streamCons x y') (n + 1)) =
                fun n ↦ (1 - x) * gemWeight y' n from funext (gemWeight_streamCons_succ x y'),
              finProdCoeff_scale]; ring
          have hint_term : ∀ m : ℕ,
              Integrable (term m) ((betaMeasure 1 (3 / 2)).prod (gemMeasure (3 / 2))) := by
            intro m
            refine Integrable.mul_prod
              (f := fun x : ℝ ↦ (if m = 0 then 1 else (2 / 3 : ℝ) * x ^ m / m.factorial) *
                (1 - x) ^ (r - m))
              (g := fun y' : ℕ → ℝ ↦ finProdCoeff N (r - m) (gemWeight y'))
              ?_ (integrable_finProdCoeff hθ N (r - m))
            refine Integrable.mono'
              (integrable_const (1 : ℝ) : Integrable _ (betaMeasure 1 (3 / 2)))
              (by split_ifs <;> fun_prop) ?_
            filter_upwards [ae_mem_Icc_betaMeasure 1 (3 / 2)] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by
              split_ifs
              · norm_num
              · exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx.1 _)) (Nat.cast_nonneg _))
              (pow_nonneg (sub_nonneg.mpr hx.2) (r - m)))]
            have h1 : (if m = 0 then (1 : ℝ) else (2 / 3 : ℝ) * x ^ m / m.factorial) ≤ 1 := by
              split_ifs with hm0
              · exact le_rfl
              · calc
                  (2 / 3 : ℝ) * x ^ m / m.factorial ≤ 1 * 1 / 1 := by
                    gcongr
                    · exact pow_nonneg hx.1 m
                    · norm_num
                    · exact pow_le_one₀ hx.1 hx.2
                    · exact Nat.one_le_cast.mpr (Nat.factorial_pos m)
                  _ = 1 := by norm_num
            exact (mul_le_mul h1 (pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1))
              (pow_nonneg (sub_nonneg.mpr hx.2) (r - m)) zero_le_one).trans (mul_one 1).le
          have hsum_int : ∀ s : Finset ℕ,
              ∫ p, (∑ m ∈ s, term m p) ∂((betaMeasure 1 (3 / 2)).prod (gemMeasure (3 / 2))) =
                ∑ m ∈ s, ∫ p, term m p ∂((betaMeasure 1 (3 / 2)).prod (gemMeasure (3 / 2))) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ihs =>
                have hint_s : Integrable (fun p ↦ ∑ m ∈ s, term m p)
                    ((betaMeasure 1 (3 / 2)).prod (gemMeasure (3 / 2))) := by
                  clear ha ihs; induction s using Finset.induction_on with
                  | empty =>
                      exact integrable_zero (ℝ × (ℕ → ℝ)) ℝ
                        ((betaMeasure 1 (3 / 2)).prod (gemMeasure (3 / 2)))
                  | @insert b s hb ihb =>
                      simp_rw [Finset.sum_insert hb]; exact (hint_term b).add ihb
                simp_rw [Finset.sum_insert ha]; rw [integral_add (hint_term a) hint_s, ihs]
          simp_rw [hexpand]; rw [hsum_int]; dsimp only [term]
          have hprod_int : ∀ m : ℕ,
              ∫ p : ℝ × (ℕ → ℝ),
                ((if m = 0 then 1 else (2 / 3 : ℝ) * p.1 ^ m / m.factorial) *
                  (1 - p.1) ^ (r - m)) * finProdCoeff N (r - m) (gemWeight p.2)
                ∂((betaMeasure 1 (3 / 2)).prod (gemMeasure (3 / 2))) =
              (∫ x : ℝ, (if m = 0 then 1 else (2 / 3 : ℝ) * x ^ m / m.factorial) *
                (1 - x) ^ (r - m) ∂betaMeasure 1 (3 / 2)) *
              (∫ y' : ℕ → ℝ, finProdCoeff N (r - m) (gemWeight y') ∂gemMeasure (3 / 2)) :=
            fun m ↦ MeasureTheory.integral_prod_mul
              (fun x : ℝ ↦ (if m = 0 then 1 else (2 / 3 : ℝ) * x ^ m / m.factorial) *
                (1 - x) ^ (r - m))
              (fun y' : ℕ → ℝ ↦ finProdCoeff N (r - m) (gemWeight y'))
          simp_rw [hprod_int]
          have hrange : Finset.range (r + 1) = insert 0 (insert r (Finset.Ico 1 r)) := by
            ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrange, Finset.sum_insert, Finset.sum_insert]
          · have hm0 : (∫ x, (1 : ℝ) * (1 - x) ^ (r - 0) ∂betaMeasure 1 (3 / 2)) *
                  ∫ y', finProdCoeff N (r - 0) (gemWeight y') ∂gemMeasure (3 / 2) =
                ((3 / 2 : ℝ) / (r + (3 / 2 : ℝ))) *
                  ∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2) := by
              simp [integral_one_sub_pow_betaMeasure_one hθ r]
            have hmr : (∫ x, ((2 / 3 : ℝ) * x ^ r / r.factorial) * (1 - x) ^ (r - r)
                ∂betaMeasure 1 (3 / 2)) *
                  ∫ y', finProdCoeff N (r - r) (gemWeight y') ∂gemMeasure (3 / 2) =
                Real.Gamma (3 / 2 : ℝ) /
                  ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ))) := by
              simp only [Nat.sub_self, pow_zero, mul_one, finProdCoeff_zero_right, integral_const,
                probReal_univ, one_smul]
              have hrew_r : ∀ x : ℝ,
                  (2 / 3 : ℝ) * x ^ r / r.factorial = ((2 / 3 : ℝ) / r.factorial) * x ^ r :=
                fun x ↦ by ring
              simp_rw [hrew_r]
              rw [integral_const_mul, integral_pow_betaMeasure_one hθ r,
                Real.Gamma_nat_eq_factorial r,
                show (1 : ℝ) + 3 / 2 = 3 / 2 + 1 by ring, Real.Gamma_add_one hθ.ne',
                show (r : ℝ) + 1 + 3 / 2 = ((r : ℝ) + 3 / 2) + 1 by ring,
                Real.Gamma_add_one (by positivity)]
              field_simp [(by positivity : (r.factorial : ℝ) ≠ 0),
                (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 3 / 2)).ne',
                (by positivity : (r : ℝ) + 3 / 2 ≠ 0)]
            have hm_mid : ∀ m ∈ Finset.Ico 1 r,
                (∫ x, ((if m = 0 then 1 else (2 / 3 : ℝ) * x ^ m / m.factorial) *
                  (1 - x) ^ (r - m)) ∂betaMeasure 1 (3 / 2)) *
                  ∫ y', finProdCoeff N (r - m) (gemWeight y') ∂gemMeasure (3 / 2) =
                (Real.Gamma (r - m + (3 / 2 : ℝ)) /
                  ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) *
                  ∫ y, finProdCoeff N (r - m) (gemWeight y) ∂gemMeasure (3 / 2) := by
              intro m hm; rcases Finset.mem_Ico.mp hm with ⟨hm1, hmr_lt⟩
              have hm0' : m ≠ 0 := by omega
              simp only [hm0', ↓reduceIte]; congr 1
              have hcongr : (fun x : ℝ ↦
                  ((2 / 3 : ℝ) * x ^ m / m.factorial) * (1 - x) ^ (r - m)) =ᵐ[
                    betaMeasure 1 (3 / 2)]
                  fun x : ℝ ↦ ((2 / 3 : ℝ) / m.factorial) *
                    (x ^ (m : ℝ) * (1 - x) ^ ((r - m : ℕ) : ℝ)) := by
                filter_upwards [ae_mem_Ioo_betaMeasure 1 (3 / 2)] with x _
                rw [Real.rpow_natCast, Real.rpow_natCast]; ring
              rw [integral_congr_ae hcongr, integral_const_mul,
                TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure zero_lt_one hθ
                  (by positivity) (by positivity), ProbabilityTheory.beta_one_left hθ]
              have hbeta_eq : ProbabilityTheory.beta (1 + (m : ℝ)) (3 / 2 + ((r - m : ℕ) : ℝ)) =
                  Real.Gamma ((m : ℝ) + 1) * Real.Gamma (((r - m : ℕ) : ℝ) + 3 / 2) /
                    Real.Gamma (((r : ℝ) + 3 / 2) + 1) := by
                change Real.Gamma (1 + (m : ℝ)) * Real.Gamma (3 / 2 + ((r - m : ℕ) : ℝ)) /
                  Real.Gamma ((1 + (m : ℝ)) + (3 / 2 + ((r - m : ℕ) : ℝ))) = _
                rw [show (1 : ℝ) + (m : ℝ) = (m : ℝ) + 1 by ring,
                  show (3 / 2 : ℝ) + ((r - m : ℕ) : ℝ) = ((r - m : ℕ) : ℝ) + 3 / 2 by ring]
                congr 2; rw [Nat.cast_sub hmr_lt.le]; ring
              rw [hbeta_eq, Real.Gamma_nat_eq_factorial m, Real.Gamma_add_one (by positivity),
                Nat.cast_sub hmr_lt.le]
              field_simp [(by positivity : (m.factorial : ℝ) ≠ 0),
                (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 3 / 2)).ne',
                (by positivity : (r : ℝ) + 3 / 2 ≠ 0)]
            simp only [↓reduceIte, hr0]; rw [hm0, hmr, Finset.sum_congr rfl hm_mid]; ring
          · simp [Finset.mem_Ico]
          · simp [Finset.mem_Ico, hr0.symm]
        have hsum_lim : Tendsto (fun N ↦ ∑ m ∈ Finset.Ico 1 r,
              (Real.Gamma (r - m + (3 / 2 : ℝ)) /
                ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) *
                ∫ y, finProdCoeff N (r - m) (gemWeight y) ∂gemMeasure (3 / 2))
            atTop
            (𝓝 (∑ m ∈ Finset.Ico 1 r,
              (Real.Gamma (r - m + (3 / 2 : ℝ)) /
                ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) *
                (Real.Gamma (3 / 2 : ℝ) / Real.Gamma ((r - m : ℕ) + (3 / 2 : ℝ))))) := by
          have hgen : ∀ s : Finset ℕ, (∀ m ∈ s, m ∈ Finset.Ico 1 r) →
              Tendsto (fun N ↦ ∑ m ∈ s,
                (Real.Gamma (r - m + (3 / 2 : ℝ)) /
                  ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) *
                  ∫ y, finProdCoeff N (r - m) (gemWeight y) ∂gemMeasure (3 / 2))
                atTop
                (𝓝 (∑ m ∈ s,
                  (Real.Gamma (r - m + (3 / 2 : ℝ)) /
                    ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) *
                    (Real.Gamma (3 / 2 : ℝ) / Real.Gamma ((r - m : ℕ) + (3 / 2 : ℝ))))) := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ihs =>
                intro hs; simp_rw [Finset.sum_insert ha]
                rcases Finset.mem_Ico.mp (hs a (Finset.mem_insert_self a s)) with ⟨_, har⟩
                exact (tendsto_const_nhds.mul (ih (r - a) (by omega))).add
                  (ihs fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
          exact hgen (Finset.Ico 1 r) fun _ hm ↦ hm
        have hL_eq := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hL)
          ((((tendsto_const_nhds.mul hL).add tendsto_const_nhds).add hsum_lim).congr
            fun N ↦ (hrec N).symm)
        have hsum_simp : ∑ m ∈ Finset.Ico 1 r,
            (Real.Gamma (r - m + (3 / 2 : ℝ)) /
              ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) *
              (Real.Gamma (3 / 2 : ℝ) / Real.Gamma ((r - m : ℕ) + (3 / 2 : ℝ))) =
            ((r : ℝ) - 1) * (Real.Gamma (3 / 2 : ℝ) /
              ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) := by
          have hterm : ∀ m ∈ Finset.Ico 1 r,
              (Real.Gamma (r - m + (3 / 2 : ℝ)) /
                ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ)))) *
                (Real.Gamma (3 / 2 : ℝ) / Real.Gamma ((r - m : ℕ) + (3 / 2 : ℝ))) =
              Real.Gamma (3 / 2 : ℝ) /
                ((r + (3 / 2 : ℝ)) * Real.Gamma (r + (3 / 2 : ℝ))) := by
            intro m hm; rcases Finset.mem_Ico.mp hm with ⟨_, hmr_lt⟩
            rw [show ((r - m : ℕ) : ℝ) + 3 / 2 = (r : ℝ) - (m : ℝ) + 3 / 2 by
              rw [Nat.cast_sub hmr_lt.le]]
            have hg_pos : 0 < Real.Gamma ((r : ℝ) - (m : ℝ) + 3 / 2) :=
              Real.Gamma_pos_of_pos (by
                have : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hmr_lt.le; linarith)
            field_simp [hg_pos.ne', (by positivity : (r : ℝ) + 3 / 2 ≠ 0),
              (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 3 / 2)).ne']
            exact div_self (Real.Gamma_pos_of_pos (by
              have : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hmr_lt.le; linarith)).ne'
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hr0), Nat.cast_one]
        rw [hsum_simp] at hL_eq
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        have hsol : L = Real.Gamma (3 / 2 : ℝ) / Real.Gamma ((r : ℝ) + 3 / 2) := by
          field_simp [hr_ne,
            (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 3 / 2)).ne',
            (by positivity : (r : ℝ) + 3 / 2 ≠ 0)] at hL_eq ⊢
          have hzero_prod : (L * Real.Gamma ((2 * (r : ℝ) + 3) / 2) - Real.Gamma (3 / 2 : ℝ)) *
              (2 * (r : ℝ)) = 0 := by linarith
          rcases mul_eq_zero.mp hzero_prod with h1 | h2
          · exact sub_eq_zero.mp h1
          · exact absurd h2 (mul_ne_zero two_ne_zero hr_ne)
        rwa [hsol] at hL

/-- Exact evaluation of `gemNematicCharFun (3 / 2) z` as a confluent hypergeometric power
series for every `z : ℂ`. -/
theorem gemNematicCharFun_three_halves (z : ℂ) :
    gemNematicCharFun (3 / 2) z =
      Complex.exp (-(2 / 3 : ℂ) * z) *
        ∑' r : ℕ, ((Real.Gamma (3 / 2 : ℝ) / Real.Gamma (r + (3 / 2 : ℝ)) : ℝ) : ℂ) * z ^ r := by
  have hθ : (0 : ℝ) < 3 / 2 := by norm_num
  have : IsProbabilityMeasure (gemMeasure (3 / 2)) := isProbabilityMeasure_gemMeasure hθ
  rw [gemNematicCharFun_def, integral_const_mul]; congr 1
  let F : ℕ → (ℕ → ℝ) → ℂ := fun N y ↦
    ∏ j ∈ Finset.range N, ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j))
  let F_inf : (ℕ → ℝ) → ℂ := fun y ↦
    ∏' j : ℕ, ((1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (z * gemWeight y j))
  let C : ℝ := Real.exp ((2 / 3 : ℝ) * ‖z‖ * Real.exp ‖z‖)
  have hF_meas : ∀ N, Measurable (F N) := fun N ↦ Finset.measurable_prod _ fun j _ ↦
    measurable_const.add (measurable_const.mul (Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_gemWeight j)))))
  have h1 : Tendsto (fun N ↦ ∫ y, F N y ∂gemMeasure (3 / 2)) atTop
      (𝓝 (∫ y, F_inf y ∂gemMeasure (3 / 2))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun N ↦ (hF_meas N).aestronglyMeasurable) (integrable_const C) (fun N ↦ ?_) ?_
    · filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
      exact norm_finset_prod_gemNematicFactor_le hy z (Finset.range N)
    · filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
      exact (multipliable_gemNematicFactor hy z).hasProd.tendsto_prod_nat
  have hInt_F : ∀ N : ℕ, ∫ y, F N y ∂gemMeasure (3 / 2) =
      ∑' r : ℕ, ((∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2) : ℝ) : ℂ) * z ^ r := by
    intro N
    have hae_eq : F N =ᵐ[gemMeasure (3 / 2)]
        fun y ↦ ∑' r : ℕ, (finProdCoeff N r (gemWeight y) : ℂ) * z ^ r := by
      filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
      exact ((hasSum_finProdCoeff N (fun j ↦ gemWeight_nonneg hy j)
        (fun j ↦ gemWeight_le_one hy j) z).tsum_eq).symm
    rw [integral_congr_ae hae_eq, integral_tsum]
    · congr 1 with r; rw [integral_mul_const, integral_complex_ofReal]
    · intro r
      exact ((Complex.ofRealCLM.integrable_comp
        (integrable_finProdCoeff hθ N r)).mul_const (z ^ r)).aestronglyMeasurable
    · rw [← lt_top_iff_ne_top]
      have hdom : ∑' r : ℕ, ∫⁻ y, ‖(finProdCoeff N r (gemWeight y) : ℂ) * z ^ r‖ₑ
          ∂gemMeasure (3 / 2) ≤ ∑' r : ℕ, ENNReal.ofReal (‖z‖ ^ r / r.factorial) := by
        refine tsum_le_tsum fun r ↦ ?_
        have hae_r : ∀ᵐ y ∂gemMeasure (3 / 2),
            ‖(finProdCoeff N r (gemWeight y) : ℂ) * z ^ r‖ₑ ≤
              ENNReal.ofReal (‖z‖ ^ r / r.factorial) := by
          filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
          rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), norm_mul,
            Complex.norm_real, norm_pow,
            Real.norm_of_nonneg (finProdCoeff_nonneg N r fun j ↦ gemWeight_nonneg hy j)]
          calc
            finProdCoeff N r (gemWeight y) * ‖z‖ ^ r ≤ (1 / r.factorial) * ‖z‖ ^ r := by
              gcongr; exact finProdCoeff_gemWeight_le hy N r
            _ = ‖z‖ ^ r / r.factorial := by ring
        exact (lintegral_mono_ae hae_r).trans (by simp)
      refine hdom.trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (Real.summable_pow_div_factorial ‖z‖)]
      exact ENNReal.ofReal_lt_top
  let a : ℕ → ℕ → ℂ := fun N r ↦
    ((∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2) : ℝ) : ℂ) * z ^ r
  let b : ℕ → ℂ := fun r ↦
    ((Real.Gamma (3 / 2 : ℝ) / Real.Gamma (r + (3 / 2 : ℝ)) : ℝ) : ℂ) * z ^ r
  have ha_le : ∀ N r, ‖a N r‖ ≤ ‖z‖ ^ r / r.factorial := by
    intro N r; dsimp [a]; rw [norm_mul, Complex.norm_real, norm_pow]
    have hnn : 0 ≤ ∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
      exact finProdCoeff_nonneg N r fun j ↦ gemWeight_nonneg hy j
    have hle : ∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2) ≤ 1 / r.factorial := by
      calc
        ∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2)
          ≤ ∫ _, (1 / (r.factorial : ℝ)) ∂gemMeasure (3 / 2) := by
            refine integral_mono_ae (integrable_finProdCoeff hθ N r) (integrable_const _) ?_
            filter_upwards [ae_mem_Icc_gemMeasure hθ] with y hy
            exact finProdCoeff_gemWeight_le hy N r
        _ = 1 / (r.factorial : ℝ) := by simp [integral_const]
    rw [Real.norm_of_nonneg hnn]
    calc
      (∫ y, finProdCoeff N r (gemWeight y) ∂gemMeasure (3 / 2)) * ‖z‖ ^ r
        ≤ (1 / r.factorial) * ‖z‖ ^ r := by gcongr
      _ = ‖z‖ ^ r / r.factorial := by ring
  have hb_le : ∀ r, ‖b r‖ ≤ ‖z‖ ^ r / r.factorial := fun r ↦
    le_of_tendsto (tendsto_norm.comp ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_integral_finProdCoeff_three_halves r) |>.mul tendsto_const_nhds))
      (Eventually.of_forall fun N ↦ ha_le N r)
  have h2 : Tendsto (fun N : ℕ ↦ ∑' r : ℕ, a N r) atTop (𝓝 (∑' r : ℕ, b r)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let u : ℕ → ℝ := fun r ↦ ‖z‖ ^ r / r.factorial
    have hu : Summable u := Real.summable_pow_div_factorial ‖z‖
    rcases Metric.tendsto_atTop.mp hu.hasSum.tendsto_sum_nat (ε / 3) (by positivity) with ⟨R, hR0⟩
    have htail_lt : ∑' k : ℕ, u (k + R) < ε / 3 := by
      rw [← hu.sum_add_tsum_nat_add R] at hR0
      have hdist := hR0 R le_rfl
      rw [Real.dist_eq, abs_of_nonpos (by
        have hnn : 0 ≤ ∑' k : ℕ, u (k + R) :=
          ((summable_nat_add_iff R).mpr hu).hasSum.nonneg fun _ ↦ by dsimp [u]; positivity
        linarith)] at hdist; linarith
    have hfin : ∀ s : Finset ℕ, Tendsto (fun N ↦ ∑ r ∈ s, a N r) atTop (𝓝 (∑ r ∈ s, b r)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ihs =>
          simp_rw [Finset.sum_insert hx]
          exact ((Complex.continuous_ofReal.tendsto _).comp
            (tendsto_integral_finProdCoeff_three_halves x) |>.mul tendsto_const_nhds).add ihs
    rcases Metric.tendsto_atTop.mp (hfin (Finset.range R)) (ε / 3) (by positivity) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [← (Summable.of_norm_bounded hu (ha_le N)).sum_add_tsum_nat_add R,
      ← (Summable.of_norm_bounded hu hb_le).sum_add_tsum_nat_add R, dist_eq_norm,
      show (∑ r ∈ Finset.range R, a N r) + (∑' k : ℕ, a N (k + R)) -
          ((∑ r ∈ Finset.range R, b r) + ∑' k : ℕ, b (k + R)) =
            ((∑ r ∈ Finset.range R, a N r) - ∑ r ∈ Finset.range R, b r) +
              (∑' k : ℕ, a N (k + R)) - ∑' k : ℕ, b (k + R) by ring]
    have h1' : ‖(∑ r ∈ Finset.range R, a N r) - ∑ r ∈ Finset.range R, b r‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₀ N hN
    have hu_shift : Summable (fun k : ℕ ↦ u (k + R)) := (summable_nat_add_iff R).mpr hu
    have h2' : ‖∑' k : ℕ, a N (k + R)‖ ≤ ∑' k : ℕ, u (k + R) :=
      tsum_of_norm_bounded hu_shift.hasSum fun k ↦ ha_le N (k + R)
    have h3' : ‖∑' k : ℕ, b (k + R)‖ ≤ ∑' k : ℕ, u (k + R) :=
      tsum_of_norm_bounded hu_shift.hasSum fun k ↦ hb_le (k + R)
    calc
      ‖((∑ r ∈ Finset.range R, a N r) - ∑ r ∈ Finset.range R, b r) +
          (∑' k : ℕ, a N (k + R)) - ∑' k : ℕ, b (k + R)‖
        ≤ ‖((∑ r ∈ Finset.range R, a N r) - ∑ r ∈ Finset.range R, b r) +
            (∑' k : ℕ, a N (k + R))‖ + ‖∑' k : ℕ, b (k + R)‖ := norm_sub_le _ _
      _ ≤ ‖(∑ r ∈ Finset.range R, a N r) - ∑ r ∈ Finset.range R, b r‖ +
            ‖∑' k : ℕ, a N (k + R)‖ + ‖∑' k : ℕ, b (k + R)‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  exact tendsto_nhds_unique h1 (h2.congr fun N ↦ (hInt_F N).symm)

end ProbabilityTheory
