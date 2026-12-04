module

public import PaperLib.Probability.LargeDeviations.ModerateDeviation
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Azuma

/-!
# Reversed-Filtration Azuma–Hoeffding, CGF Stability, and $\varepsilon$-Tilted Moderate Deviations

This module extends `ModerateDeviation` and `TauCeti.Probability.Moments.Azuma` along three
directions needed for dependent and dynamically shifted partial sums:

1. **Antitone / reversed-filtration Azuma–Hoeffding inequality**: comap iterate filtrations
   `MeasurableSpace.comap (T^[k]) mΩ`, sub-Gaussianity and tail/CGF bounds for finite sums
   adapted to an antitone sequence `𝒢` with `μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0`.
2. **Non-asymptotic Chernoff CGF bounds and bounded-perturbation stability**: upper, lower, and
   two-sided Chernoff bounds from CGF inequalities, exponential integrability preservation, and
   `|cgf (S + R) μ t - cgf S μ t| ≤ |t| * B`.
3. **$\varepsilon$-tilted and quartic-error moderate deviation theorems**: quantitative tilted-slab
   lower bounds (`slab_lower_bound_of_eps_cgf_bounds`), upper/lower/two-sided logarithmic and
   multiplicative moderate deviation asymptotics when two-sided CGF bounds with cubic, quartic,
   quadratic, linear, and constant errors hold for every `ε ∈ (0, 1)`, and stability under a.e.
   uniformly bounded perturbations `S n + R n`.
4. **`[Nontrivial]` separation and sharpness witnesses**: a reversed-filtration Rademacher walk, a
   perturbed non-uniform Bernoulli information sum at the iterated-logarithm scale, a constant
   zero-variance failure witness, and a rescaled Rademacher wrong-variance sharpness witness.

## Main declarations

- `MeasurableSpace.comap_iterate_antitone`, `MeasurableSpace.comap_iterate_le`,
  `MeasureTheory.stronglyMeasurable_comp_iterate_comap`.
- `ProbabilityTheory.hasSubgaussianMGF_sum_range_of_mem_Icc_antitone`,
  `ProbabilityTheory.measureReal_sum_range_ge_le_of_mem_Icc_antitone`,
  `ProbabilityTheory.hasSubgaussianMGF_sum_range_of_antitone_bounded`,
  `ProbabilityTheory.measureReal_sum_range_ge_le_of_antitone_bounded`,
  `ProbabilityTheory.measureReal_abs_sum_range_ge_le_of_antitone_bounded`,
  `ProbabilityTheory.cgf_sum_range_le_of_antitone_bounded`.
- `ProbabilityTheory.measureReal_ge_le_of_cgf_le`, `ProbabilityTheory.measureReal_le_le_of_cgf_le`,
  `ProbabilityTheory.measureReal_abs_ge_le_of_cgf_bounds`,
  `ProbabilityTheory.integrable_exp_mul_add_of_ae_abs_le`,
  `ProbabilityTheory.abs_cgf_add_sub_cgf_le_of_abs_le`.
- `ProbabilityTheory.slab_lower_bound_of_eps_cgf_bounds`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_ge_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.exists_tendsto_zero_prob_ge_eq_exp_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_le_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.exists_tendsto_zero_prob_le_eq_exp_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_abs_ge_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.exists_tendsto_zero_prob_abs_ge_eq_exp_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_add_ge_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.exists_tendsto_zero_prob_add_ge_eq_exp_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_add_le_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.exists_tendsto_zero_prob_add_le_eq_exp_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_add_abs_ge_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.exists_tendsto_zero_prob_add_abs_ge_eq_exp_of_forall_eps_cgf_bounds`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_ge_of_cgf_quartic_error`.
- `ProbabilityTheory.rademacher_antitone_filtration_tail_witness`,
  `ProbabilityTheory.nonuniform_bernoulli_perturbed_lil_witness`,
  `ProbabilityTheory.bounded_zero_variance_tail_zero_witness`,
  `ProbabilityTheory.rescaled_rademacher_wrong_variance_rate_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators ProbabilityTheory

/-! ### 1. Comap iterate filtrations and antitone Azuma–Hoeffding inequality -/

namespace MeasurableSpace

/-- Pullback σ-algebras along iterates of a measurable self-map `T` form an antitone sequence. -/
theorem comap_iterate_antitone {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : Ω → Ω}
    (hT : Measurable T) : Antitone (fun k ↦ MeasurableSpace.comap (T^[k]) mΩ) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hT.comap_le

/-- Every iterate pullback σ-algebra `MeasurableSpace.comap (T^[k]) mΩ` is contained in `mΩ`. -/
theorem comap_iterate_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : Ω → Ω}
    (hT : Measurable T) (k : ℕ) : MeasurableSpace.comap (T^[k]) mΩ ≤ mΩ :=
  (hT.iterate k).comap_le

end MeasurableSpace

namespace MeasureTheory

/-- Any strongly measurable map composed with `T^[k]` is `comap (T^[k]) mΩ`-strongly measurable. -/
theorem stronglyMeasurable_comp_iterate_comap {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace E] {T : Ω → Ω} {f : Ω → E} (hf : StronglyMeasurable f) (k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (T^[k]) mΩ] (fun ω ↦ f (T^[k] ω)) :=
  hf.comp_measurable (Measurable.of_comap_le le_rfl)

end MeasureTheory

namespace ProbabilityTheory

section AntitoneAzuma

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **Sub-Gaussianity for antitone martingale differences (interval-bounded form)**. -/
theorem hasSubgaussianMGF_sum_range_of_mem_Icc_antitone [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝒢) (h_le : ∀ k, 𝒢 k ≤ mΩ)
    {Y : ℕ → Ω → ℝ} {a c : ℕ → ℝ} (n : ℕ)
    (h_adapted : ∀ i < n, StronglyMeasurable[𝒢 i] (Y i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (c i))
    (hmean : ∀ i < n, μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, (‖c i - a i‖₊ / 2) ^ 2) μ := by
  cases n with
  | zero => simp
  | succ m =>
    let ℱ : Filtration ℕ mΩ :=
      { seq := fun j ↦ if j ≤ m then 𝒢 (m - j) else mΩ
        mono' := fun i j hij ↦ by
          by_cases hj : j ≤ m
          · have hi := hij.trans hj
            simp only [hi, hj, ↓reduceIte]; exact h_anti (by omega)
          · by_cases hi : i ≤ m
            · simp only [hi, hj, ↓reduceIte]; exact h_le _
            · simp [hi, hj]
        le' := fun j ↦ by by_cases hj : j ≤ m <;> simp [hj, h_le] }
    let Z : ℕ → Ω → ℝ := fun j ω ↦ if j ≤ m then Y (m - j) ω else 0
    let a' : ℕ → ℝ := fun j ↦ if j ≤ m then a (m - j) else 0
    let c' : ℕ → ℝ := fun j ↦ if j ≤ m then c (m - j) else 0
    have hℱ_eq (j : ℕ) (hj : j ≤ m) : ℱ j = 𝒢 (m - j) := by dsimp only [ℱ]; simp [hj]
    have hZ_eq (j : ℕ) (hj : j ≤ m) : Z j = Y (m - j) := by ext ω; simp [Z, hj]
    have hZ_adapted : StronglyAdapted ℱ Z := fun j ↦ by
      by_cases hj : j ≤ m
      · rw [hℱ_eq j hj, hZ_eq j hj]; exact h_adapted (m - j) (by omega)
      · rw [show Z j = 0 by ext ω; simp [Z, hj]]; exact stronglyMeasurable_const
    have hZ_bound : ∀ j < m + 1, ∀ᵐ ω ∂μ, Z j ω ∈ Set.Icc (a' j) (c' j) := fun j hj ↦ by
      simpa only [Z, a', c', Nat.lt_succ_iff.mp hj, ↓reduceIte] using
        hbound (m - j) (by omega)
    have hZ_mean0 : ∫ ω, Z 0 ω ∂μ = 0 := by
      rw [hZ_eq 0 (Nat.zero_le m), Nat.sub_zero, ← integral_condExp (h_le (m + 1)),
        integral_congr_ae (hmean m (Nat.lt_succ_self m))]; simp
    have hZ_mean : ∀ j < (m + 1) - 1, μ[Z (j + 1) | ℱ j] =ᵐ[μ] 0 := fun j hj ↦ by
      rw [hZ_eq (j + 1) (by omega), hℱ_eq j (by omega), show m - j = m - (j + 1) + 1 by omega]
      exact hmean (m - (j + 1)) (by omega)
    have hsub := TauCeti.Probability.hasSubgaussianMGF_sum_range_of_mem_Icc
      hZ_adapted (m + 1) hZ_bound hZ_mean0 hZ_mean
    have hsum_Z : (fun ω ↦ ∑ j ∈ Finset.range (m + 1), Z j ω) =
        fun ω ↦ ∑ i ∈ Finset.range (m + 1), Y i ω := by
      ext ω
      calc ∑ j ∈ Finset.range (m + 1), Z j ω
        _ = ∑ j ∈ Finset.range (m + 1), Y (m - j) ω := Finset.sum_congr rfl fun j hj ↦ by
            simp [Z, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
        _ = ∑ i ∈ Finset.range (m + 1), Y i ω := Finset.sum_range_reflect (fun i ↦ Y i ω) _
    have hsum_proxy : ∑ j ∈ Finset.range (m + 1), (‖c' j - a' j‖₊ / 2) ^ 2 =
        ∑ i ∈ Finset.range (m + 1), (‖c i - a i‖₊ / 2) ^ 2 := by
      calc ∑ j ∈ Finset.range (m + 1), (‖c' j - a' j‖₊ / 2) ^ 2
        _ = ∑ j ∈ Finset.range (m + 1), (‖c (m - j) - a (m - j)‖₊ / 2) ^ 2 :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [a', c', Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
        _ = ∑ i ∈ Finset.range (m + 1), (‖c i - a i‖₊ / 2) ^ 2 :=
            Finset.sum_range_reflect (fun i ↦ (‖c i - a i‖₊ / 2) ^ 2) _
    simpa only [hsum_Z, hsum_proxy] using hsub

/-- **One-sided antitone Azuma–Hoeffding inequality (interval-bounded form)**. -/
theorem measureReal_sum_range_ge_le_of_mem_Icc_antitone [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝒢) (h_le : ∀ k, 𝒢 k ≤ mΩ)
    {Y : ℕ → Ω → ℝ} {a c : ℕ → ℝ} (n : ℕ)
    (h_adapted : ∀ i < n, StronglyMeasurable[𝒢 i] (Y i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (c i))
    (hmean : ∀ i < n, μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, ((‖c i - a i‖₊ / 2) ^ 2 : ℝ))) := by
  simpa using (hasSubgaussianMGF_sum_range_of_mem_Icc_antitone h_anti h_le n
    h_adapted hbound hmean).measure_ge_le hε

/-- **Sub-Gaussianity for antitone martingale differences (`|Y i| ≤ b i` form)**. -/
theorem hasSubgaussianMGF_sum_range_of_antitone_bounded [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝒢) (h_le : ∀ k, 𝒢 k ≤ mΩ)
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0} (n : ℕ)
    (h_adapted : ∀ i < n, StronglyMeasurable[𝒢 i] (Y i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean : ∀ i < n, μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, b i ^ 2) μ := by
  have hIcc : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-(b i : ℝ)) (b i : ℝ) :=
    fun i hi ↦ (hbound i hi).mono fun _ hω ↦ abs_le.mp hω
  have hterm (i : ℕ) : (‖(b i : ℝ) - -(b i : ℝ)‖₊ / 2) ^ 2 = b i ^ 2 := by
    ext; push_cast; rw [sub_neg_eq_add, Real.norm_of_nonneg (by positivity)]; ring
  simpa only [hterm] using hasSubgaussianMGF_sum_range_of_mem_Icc_antitone h_anti h_le n
    h_adapted hIcc hmean

/-- **One-sided antitone Azuma–Hoeffding inequality (`|Y i| ≤ b i` form)**. -/
theorem measureReal_sum_range_ge_le_of_antitone_bounded [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝒢) (h_le : ∀ k, 𝒢 k ≤ mΩ)
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0} (n : ℕ)
    (h_adapted : ∀ i < n, StronglyMeasurable[𝒢 i] (Y i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean : ∀ i < n, μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2)) := by
  simpa using (hasSubgaussianMGF_sum_range_of_antitone_bounded h_anti h_le n
    h_adapted hbound hmean).measure_ge_le hε

/-- **Two-sided antitone Azuma–Hoeffding inequality (`|Y i| ≤ b i` form)**. -/
theorem measureReal_abs_sum_range_ge_le_of_antitone_bounded [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝒢) (h_le : ∀ k, 𝒢 k ≤ mΩ)
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0} (n : ℕ)
    (h_adapted : ∀ i < n, StronglyMeasurable[𝒢 i] (Y i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean : ∀ i < n, μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2)) := by
  have hup := measureReal_sum_range_ge_le_of_antitone_bounded h_anti h_le n
    h_adapted hbound hmean hε
  have hlo := measureReal_sum_range_ge_le_of_antitone_bounded h_anti h_le n
    (fun i hi ↦ (h_adapted i hi).neg)
    (fun i hi ↦ (hbound i hi).mono fun _ hω ↦ by simpa only [Pi.neg_apply, abs_neg] using hω)
    (fun i hi ↦ (condExp_neg (Y i) (𝒢 (i + 1))).trans (by simpa using (hmean i hi).neg)) hε
  have hneg_sum (ω : Ω) : (∑ i ∈ Finset.range n, (-Y i) ω) = -∑ i ∈ Finset.range n, Y i ω := by
    simp
  simp_rw [hneg_sum] at hlo
  calc μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|}
    _ ≤ μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} +
          μ.real {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} := TauCeti.measureReal_le_abs_le_add
    _ ≤ _ := (add_le_add hup hlo).trans (le_of_eq (by ring))

/-- **CGF upper bound for antitone martingale differences**. -/
theorem cgf_sum_range_le_of_antitone_bounded [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h_anti : Antitone 𝒢) (h_le : ∀ k, 𝒢 k ≤ mΩ)
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0} (n : ℕ)
    (h_adapted : ∀ i < n, StronglyMeasurable[𝒢 i] (Y i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean : ∀ i < n, μ[Y i | 𝒢 (i + 1)] =ᵐ[μ] 0) (t : ℝ) :
    cgf (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) μ t ≤
      (∑ i ∈ Finset.range n, (b i : ℝ) ^ 2) * t ^ 2 / 2 := by
  simpa using (hasSubgaussianMGF_sum_range_of_antitone_bounded h_anti h_le n
    h_adapted hbound hmean).cgf_le t

end AntitoneAzuma

/-! ### 2. Chernoff CGF tail bounds and bounded-perturbation CGF stability -/

section ChernoffAndStability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Upper-tail Chernoff bound from a CGF upper bound**. -/
theorem measureReal_ge_le_of_cgf_le [IsFiniteMeasure μ] {X : Ω → ℝ} (ε : ℝ) {t K : ℝ}
    (ht : 0 ≤ t) (hint : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) (hcgf : cgf X μ t ≤ K) :
    μ.real {ω | ε ≤ X ω} ≤ Real.exp (-t * ε + K) :=
  (measure_ge_le_exp_cgf ε ht hint).trans (Real.exp_le_exp.mpr (add_le_add_right hcgf (-t * ε)))

/-- **Lower-tail Chernoff bound from a CGF upper bound at a nonpositive parameter**. -/
theorem measureReal_le_le_of_cgf_le [IsFiniteMeasure μ] {X : Ω → ℝ} (ε : ℝ) {t K : ℝ}
    (ht : t ≤ 0) (hint : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) (hcgf : cgf X μ t ≤ K) :
    μ.real {ω | X ω ≤ ε} ≤ Real.exp (-t * ε + K) :=
  (measure_le_le_exp_cgf ε ht hint).trans (Real.exp_le_exp.mpr (add_le_add_right hcgf (-t * ε)))

/-- **Two-sided Chernoff bound from symmetric CGF upper bounds at `±t`**. -/
theorem measureReal_abs_ge_le_of_cgf_bounds [IsFiniteMeasure μ] {X : Ω → ℝ} (ε : ℝ) {t K : ℝ}
    (ht : 0 ≤ t) (hint_pos : Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hint_neg : Integrable (fun ω ↦ Real.exp (-t * X ω)) μ)
    (hcgf_pos : cgf X μ t ≤ K) (hcgf_neg : cgf X μ (-t) ≤ K) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * Real.exp (-t * ε + K) := by
  have hsub : {ω | ε ≤ |X ω|} ⊆ {ω | ε ≤ X ω} ∪ {ω | X ω ≤ -ε} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact (le_abs.mp hω).imp id fun h ↦ by linarith
  have hup := measureReal_ge_le_of_cgf_le ε ht hint_pos hcgf_pos
  have hlo : μ.real {ω | X ω ≤ -ε} ≤ Real.exp (-t * ε + K) := by
    simpa [neg_mul, mul_neg, neg_neg] using
      measureReal_le_le_of_cgf_le (-ε) (neg_nonpos.mpr ht) hint_neg hcgf_neg
  calc μ.real {ω | ε ≤ |X ω|}
    _ ≤ μ.real ({ω | ε ≤ X ω} ∪ {ω | X ω ≤ -ε}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | X ω ≤ -ε} := measureReal_union_le _ _
    _ ≤ Real.exp (-t * ε + K) + Real.exp (-t * ε + K) := add_le_add hup hlo
    _ = 2 * Real.exp (-t * ε + K) := by ring

/-- Adding an a.e.-measurable, a.e.-bounded perturbation `R` preserves exponential integrability. -/
theorem integrable_exp_mul_add_of_ae_abs_le {S R : Ω → ℝ} {t B : ℝ}
    (hS : Integrable (fun ω ↦ Real.exp (t * S ω)) μ) (hR : AEMeasurable R μ)
    (hB : ∀ᵐ ω ∂μ, |R ω| ≤ B) :
    Integrable (fun ω ↦ Real.exp (t * (S ω + R ω))) μ := by
  rw [show (fun ω ↦ Real.exp (t * (S ω + R ω))) =
      fun ω ↦ Real.exp (t * S ω) * Real.exp (t * R ω) by ext ω; rw [mul_add, Real.exp_add]]
  refine hS.mul_bdd (c := Real.exp (|t| * B)) (hR.const_mul t).exp.aestronglyMeasurable ?_
  filter_upwards [hB] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul t (R ω)).symm ▸ mul_le_mul_of_nonneg_left hω (abs_nonneg t))

/-- **Bounded-perturbation CGF stability**: `|cgf (S + R) μ t - cgf S μ t| ≤ |t| * B`. -/
theorem abs_cgf_add_sub_cgf_le_of_abs_le {S R : Ω → ℝ} {t B : ℝ}
    (hS : Integrable (fun ω ↦ Real.exp (t * S ω)) μ) (hR : AEMeasurable R μ)
    (hB0 : 0 ≤ B) (hB : ∀ᵐ ω ∂μ, |R ω| ≤ B) :
    |cgf (fun ω ↦ S ω + R ω) μ t - cgf S μ t| ≤ |t| * B := by
  by_cases hμ : μ = 0
  · simp only [hμ, cgf_zero_measure, sub_self, abs_zero]; positivity
  have hSR := integrable_exp_mul_add_of_ae_abs_le hS hR hB
  have hmgf_S : 0 < mgf S μ t := mgf_pos' hμ hS
  have hmgf_SR : 0 < mgf (fun ω ↦ S ω + R ω) μ t := mgf_pos' hμ hSR
  have hhi : mgf (fun ω ↦ S ω + R ω) μ t ≤ Real.exp (|t| * B) * mgf S μ t := by
    rw [mgf, mgf, ← integral_const_mul]
    refine integral_mono_ae hSR (hS.const_mul _) (hB.mono fun ω hω ↦ ?_)
    have hbd : t * R ω ≤ |t| * B := (le_abs_self _).trans
      ((abs_mul t (R ω)).symm ▸ mul_le_mul_of_nonneg_left hω (abs_nonneg t))
    dsimp only
    rw [← Real.exp_add, Real.exp_le_exp, mul_add]; linarith
  have hlo : Real.exp (-(|t| * B)) * mgf S μ t ≤ mgf (fun ω ↦ S ω + R ω) μ t := by
    rw [mgf, mgf, ← integral_const_mul]
    refine integral_mono_ae (hS.const_mul _) hSR (hB.mono fun ω hω ↦ ?_)
    have habs : |t * R ω| ≤ |t| * B :=
      (abs_mul t (R ω)).symm ▸ mul_le_mul_of_nonneg_left hω (abs_nonneg t)
    dsimp only
    rw [← Real.exp_add, Real.exp_le_exp, mul_add]; linarith [(abs_le.mp habs).1]
  have hlog_hi : cgf (fun ω ↦ S ω + R ω) μ t ≤ cgf S μ t + |t| * B := by
    have h1 := Real.log_le_log hmgf_SR hhi
    rwa [Real.log_mul (Real.exp_pos _).ne' hmgf_S.ne', Real.log_exp, add_comm] at h1
  have hlog_lo : cgf S μ t - |t| * B ≤ cgf (fun ω ↦ S ω + R ω) μ t := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hmgf_S) hlo
    rw [Real.log_mul (Real.exp_pos _).ne' hmgf_S.ne', Real.log_exp] at h1
    change Real.log (mgf S μ t) - |t| * B ≤ Real.log (mgf (fun ω ↦ S ω + R ω) μ t)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ChernoffAndStability

/-! ### 3. $\varepsilon$-tilted and quartic-error moderate deviation theorems -/

section EpsModerateDeviations

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def quarticErr (C₃ C₄ C₁ C₀ Cc : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc

private def scaledQuarticErr (C₃ C₄ C₁ C₀ Cc σSq : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (C₃ / (σSq * Real.sqrt σSq)) * (u n / Real.sqrt (n : ℝ)) +
    (C₄ / σSq ^ 2) * (u n / Real.sqrt (n : ℝ)) ^ 2 +
    C₁ / (σSq * (n : ℝ)) + C₀ / (u n * Real.sqrt (σSq * (n : ℝ))) + Cc / (u n) ^ 2

private lemma tendsto_scaledQuarticErr_zero {C₃ C₄ C₁ C₀ Cc σSq : ℝ} {u : ℕ → ℝ}
    (hvar : 0 < σSq) (hu_top : Tendsto u atTop atTop)
    (hu_sqrt : Tendsto (fun n : ℕ ↦ u n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (scaledQuarticErr C₃ C₄ C₁ C₀ Cc σSq u) atTop (𝓝 0) := by
  have hu2 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hu_top
  have husqrt_top := hu_top.atTop_mul_atTop₀
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hvar))
  have h3 : Tendsto (fun n : ℕ ↦ (C₃ / (σSq * Real.sqrt σSq)) * (u n / Real.sqrt (n : ℝ)))
      atTop (𝓝 0) := by simpa using hu_sqrt.const_mul (C₃ / (σSq * Real.sqrt σSq))
  have h4 : Tendsto (fun n : ℕ ↦ (C₄ / σSq ^ 2) * (u n / Real.sqrt (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by simpa using (hu_sqrt.pow 2).const_mul (C₄ / σSq ^ 2)
  have h1 : Tendsto (fun n : ℕ ↦ C₁ / (σSq * (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop.const_mul_atTop hvar).inv_tendsto_atTop.const_mul C₁
  have h0 : Tendsto (fun n : ℕ ↦ C₀ / (u n * Real.sqrt (σSq * (n : ℝ)))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using husqrt_top.inv_tendsto_atTop.const_mul C₀
  have hc : Tendsto (fun n : ℕ ↦ Cc / (u n) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hu2.inv_tendsto_atTop.const_mul Cc
  have hsum := (((h3.add h4).add h1).add h0).add hc
  rw [add_zero, add_zero, add_zero, add_zero] at hsum
  exact hsum

private lemma scaling_quarticErr_le {C₃ C₄ C₁ C₀ Cc σSq c : ℝ} {u : ℕ → ℝ} {n : ℕ}
    (hvar : 0 < σSq) (hn_pos : 0 < (n : ℝ)) (hu_pos : 0 < u n) (hc0 : 0 ≤ c)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hCc : 0 ≤ Cc) :
    quarticErr C₃ C₄ C₁ C₀ Cc n (c * (u n / Real.sqrt (σSq * (n : ℝ)))) ≤
      max 1 (c ^ 4) * (scaledQuarticErr C₃ C₄ C₁ C₀ Cc σSq u n * (u n) ^ 2) := by
  set s : ℝ := u n / Real.sqrt (σSq * (n : ℝ))
  have hσ_pos := Real.sqrt_pos.mpr hvar
  have hn_sqrt_pos := Real.sqrt_pos.mpr hn_pos
  have hsq_pos := Real.sqrt_pos.mpr (mul_pos hvar hn_pos)
  have hsq_sn : Real.sqrt (σSq * (n : ℝ)) ^ 2 = σSq * (n : ℝ) :=
    Real.sq_sqrt (mul_nonneg hvar.le hn_pos.le)
  have hs_abs : |c * s| = c * s := abs_of_nonneg (mul_nonneg hc0 (div_pos hu_pos hsq_pos).le)
  let t₃ := (C₃ / (σSq * Real.sqrt σSq)) * (u n / Real.sqrt (n : ℝ)) * (u n) ^ 2
  let t₄ := (C₄ / σSq ^ 2) * (u n / Real.sqrt (n : ℝ)) ^ 2 * (u n) ^ 2
  let t₁ := (C₁ / (σSq * (n : ℝ))) * (u n) ^ 2
  let t₀ := (C₀ / (u n * Real.sqrt (σSq * (n : ℝ)))) * (u n) ^ 2
  let tc := (Cc / (u n) ^ 2) * (u n) ^ 2
  have h3_id : C₃ * (n : ℝ) * |c * s| ^ 3 = c ^ 3 * t₃ := by
    rw [hs_abs, show s = u n / (Real.sqrt σSq * Real.sqrt (n : ℝ)) by
      dsimp only [s]; rw [Real.sqrt_mul hvar.le]]
    calc C₃ * (n : ℝ) * (c * (u n / (Real.sqrt σSq * Real.sqrt (n : ℝ)))) ^ 3
      _ = C₃ * c ^ 3 * (u n) ^ 3 * (n : ℝ) /
            ((Real.sqrt σSq ^ 2 * Real.sqrt σSq) * (Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) :=
          by ring
      _ = C₃ * c ^ 3 * (u n) ^ 3 * (n : ℝ) /
            ((σSq * Real.sqrt σSq) * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          rw [Real.sq_sqrt hvar.le, Real.sq_sqrt hn_pos.le]
      _ = c ^ 3 * t₃ := by
          dsimp only [t₃]; field_simp [hvar.ne', hn_pos.ne', hσ_pos.ne', hn_sqrt_pos.ne']
  have h4_id : C₄ * (n : ℝ) * (c * s) ^ 4 = c ^ 4 * t₄ := by
    have hs4 : s ^ 4 = (u n) ^ 4 / (σSq ^ 2 * (n : ℝ) ^ 2) := by
      dsimp only [s]; rw [div_pow, show (Real.sqrt (σSq * (n : ℝ))) ^ 4 =
        ((Real.sqrt (σSq * (n : ℝ))) ^ 2) ^ 2 by ring, hsq_sn]; ring
    rw [mul_pow, show C₄ * (n : ℝ) * (c ^ 4 * s ^ 4) = c ^ 4 * (C₄ * (n : ℝ) * s ^ 4) by ring,
      hs4]
    dsimp only [t₄]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hvar.ne', hn_pos.ne']
  have h1_id : C₁ * (c * s) ^ 2 = c ^ 2 * t₁ := by
    rw [mul_pow, show s ^ 2 = (u n) ^ 2 / (σSq * (n : ℝ)) by dsimp only [s]; rw [div_pow, hsq_sn]]
    dsimp only [t₁]; field_simp [hvar.ne', hn_pos.ne']
  have h0_id : C₀ * |c * s| = c * t₀ := by
    rw [hs_abs]; dsimp only [s, t₀]; field_simp [hu_pos.ne', hsq_pos.ne']
  have hcc_id : Cc = tc := by dsimp only [tc]; field_simp [hu_pos.ne']
  set M : ℝ := max 1 (c ^ 4)
  have hM_mono : ∀ k : ℕ, k ≤ 4 → c ^ k ≤ M := fun k hk ↦ by
    rcases le_total c 1 with hc1 | hc1
    · exact (pow_le_one₀ hc0 hc1).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ hc1 hk).trans (le_max_right _ _)
  have ht3_nn : 0 ≤ t₃ := by dsimp only [t₃]; positivity
  have ht4_nn : 0 ≤ t₄ := by dsimp only [t₄]; positivity
  have ht1_nn : 0 ≤ t₁ := by dsimp only [t₁]; positivity
  have ht0_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
  have htc_nn : 0 ≤ tc := by dsimp only [tc]; positivity
  dsimp only [quarticErr]; rw [h3_id, h4_id, h1_id, h0_id]; conv_lhs => arg 2; rw [hcc_id]
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hM_mono 3 (by omega)) ht3_nn)
    (mul_le_mul_of_nonneg_right (hM_mono 4 (by omega)) ht4_nn))
    (mul_le_mul_of_nonneg_right (hM_mono 2 (by omega)) ht1_nn))
    (mul_le_mul_of_nonneg_right (by simpa using hM_mono 1 (by omega)) ht0_nn))
    (le_mul_of_one_le_left htc_nn (le_max_left 1 (c ^ 4)))).trans_eq ?_
  dsimp only [scaledQuarticErr, t₃, t₄, t₁, t₀, tc]; ring

private lemma setIntegral_exp_mul_le_exp_add_cgf [NeZero μ] {S : Ω → ℝ} {A : Set Ω}
    (hA : NullMeasurableSet A μ) {s : ℝ} (K : ℝ) {u : ℝ}
    (hs : Integrable (fun ω ↦ Real.exp (s * S ω)) μ)
    (hu : Integrable (fun ω ↦ Real.exp (u * S ω)) μ)
    (hpt : ∀ ω ∈ A, s * S ω ≤ K + u * S ω) :
    ∫ ω in A, Real.exp (s * S ω) ∂μ ≤ Real.exp (K + cgf S μ u) := by
  calc ∫ ω in A, Real.exp (s * S ω) ∂μ
    _ ≤ ∫ ω in A, Real.exp K * Real.exp (u * S ω) ∂μ :=
        setIntegral_mono_on₀ hs.integrableOn (hu.const_mul _).integrableOn hA fun ω hω ↦ by
          rw [← Real.exp_add, Real.exp_le_exp]; exact hpt ω hω
    _ ≤ Real.exp K * ∫ ω, Real.exp (u * S ω) ∂μ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hu (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = Real.exp (K + cgf S μ u) := by rw [← mgf, ← exp_cgf hu, ← Real.exp_add]

private lemma slab_side_integral_le [NeZero μ] {S : Ω → ℝ} {A : Set Ω}
    (hA : NullMeasurableSet A μ) {σSq η ε C₃ C₄ C₁ C₀ Cc c : ℝ} {u : ℕ → ℝ} {n : ℕ}
    (hvar : 0 < σSq) (hn_pos : 0 < (n : ℝ)) (hu_pos : 0 < u n) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hCc : 0 ≤ Cc)
    {K : ℝ} (hK : K + (1 + ε) * c ^ 2 / 2 * (u n) ^ 2 ≤
      (1 / 2 - η ^ 2 / 2 + (1 + η) ^ 2 / 2 * ε) * (u n) ^ 2)
    (hs : Integrable (fun ω ↦ Real.exp ((u n / Real.sqrt (σSq * (n : ℝ))) * S ω)) μ)
    (hu : Integrable (fun ω ↦ Real.exp ((c * (u n / Real.sqrt (σSq * (n : ℝ)))) * S ω)) μ)
    (hcgf : cgf S μ (c * (u n / Real.sqrt (σSq * (n : ℝ)))) ≤
      (1 + ε) * (n : ℝ) * σSq * (c * (u n / Real.sqrt (σSq * (n : ℝ)))) ^ 2 / 2 +
        quarticErr C₃ C₄ C₁ C₀ Cc n (c * (u n / Real.sqrt (σSq * (n : ℝ)))))
    (hpt : ∀ ω ∈ A, (u n / Real.sqrt (σSq * (n : ℝ))) * S ω ≤
      K + (c * (u n / Real.sqrt (σSq * (n : ℝ)))) * S ω) :
    ∫ ω in A, Real.exp ((u n / Real.sqrt (σSq * (n : ℝ))) * S ω) ∂μ ≤
      Real.exp ((1 / 2 - η ^ 2 / 2 + (1 + η) ^ 2 / 2 * ε +
        16 * scaledQuarticErr C₃ C₄ C₁ C₀ Cc σSq u n) * (u n) ^ 2) := by
  set s := u n / Real.sqrt (σSq * (n : ℝ))
  have hs_id : σSq * (n : ℝ) * s ^ 2 = (u n) ^ 2 := by
    dsimp only [s]; rw [div_pow, Real.sq_sqrt (mul_nonneg hvar.le hn_pos.le)]
    field_simp [(mul_pos hvar hn_pos).ne']
  have herr_sc := scaling_quarticErr_le (u := u) (c := c) hvar hn_pos hu_pos hc0
    hC₃ hC₄ hC₁ hC₀ hCc
  have hsc_nn : 0 ≤ scaledQuarticErr C₃ C₄ C₁ C₀ Cc σSq u n := by
    dsimp only [scaledQuarticErr]; positivity
  have hmax16 : max (1 : ℝ) (c ^ 4) ≤ 16 :=
    max_le (by norm_num) ((pow_le_pow_left₀ hc0 hc2 4).trans_eq (by norm_num))
  have herr_16 : quarticErr C₃ C₄ C₁ C₀ Cc n (c * s) ≤
      16 * scaledQuarticErr C₃ C₄ C₁ C₀ Cc σSq u n * (u n) ^ 2 :=
    herr_sc.trans ((mul_le_mul_of_nonneg_right hmax16 (mul_nonneg hsc_nn (sq_nonneg _))).trans_eq
      (by ring))
  have hquad : (1 + ε) * (n : ℝ) * σSq * (c * s) ^ 2 / 2 = (1 + ε) * c ^ 2 / 2 * (u n) ^ 2 := by
    linear_combination ((1 + ε) * c ^ 2 / 2) * hs_id
  refine (setIntegral_exp_mul_le_exp_add_cgf hA K hs hu hpt).trans (Real.exp_le_exp.mpr ?_)
  linarith

private lemma exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log {p a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop) (hp_pos : ∀ᶠ n in atTop, 0 < p n)
    (hp_lim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (p n)) atTop (𝓝 (-(1 / 2 : ℝ)))) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, p n = Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) := by
  let ζ : ℕ → ℝ := fun n ↦ -2 * ((1 / (a n) ^ 2) * Real.log (p n)) - 1
  refine ⟨ζ, by simpa [ζ] using (hp_lim.const_mul (-2)).sub_const 1, ?_⟩
  filter_upwards [hp_pos, ha_top.eventually_gt_atTop 0] with n hpn han
  have hlog : -(a n) ^ 2 * (1 + ζ n) / 2 = Real.log (p n) := by
    dsimp only [ζ]; field_simp [han.ne']; ring
  rw [hlog, Real.exp_log hpn]

private lemma tendsto_inv_sq_mul_log_union_of_sides {p₁ p₂ p_tot a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop)
    (hlo : ∀ n, p₁ n ≤ p_tot n) (hhi : ∀ n, p_tot n ≤ p₁ n + p₂ n)
    (hp1_pos : ∀ᶠ n in atTop, 0 < p₁ n) (hp2_pos : ∀ᶠ n in atTop, 0 < p₂ n)
    (hp1_lim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (p₁ n)) atTop (𝓝 (-(1 / 2 : ℝ))))
    (hp2_lim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (p₂ n)) atTop (𝓝 (-(1 / 2 : ℝ)))) :
    (∀ᶠ n : ℕ in atTop, 0 < p_tot n) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (p_tot n)) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  have hpt_pos : ∀ᶠ n : ℕ in atTop, 0 < p_tot n := hp1_pos.mono fun n hn ↦ lt_of_lt_of_le hn (hlo n)
  refine ⟨hpt_pos, ?_⟩
  have hlog2_zero : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log 2) atTop (𝓝 0) := by
    simpa [one_div] using
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ha_top).inv_tendsto_atTop.mul_const
        (Real.log 2)
  have hmax_lim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log 2 +
      max ((1 / (a n) ^ 2) * Real.log (p₁ n)) ((1 / (a n) ^ 2) * Real.log (p₂ n)))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by simpa using hlog2_zero.add (hp1_lim.max hp2_lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp1_lim hmax_lim
    (hp1_pos.mono fun n hn ↦ mul_le_mul_of_nonneg_left (Real.log_le_log hn (hlo n)) (by positivity))
    ?_
  filter_upwards [hpt_pos, hp1_pos, hp2_pos] with n hnt hn1 hn2
  have hsum_le : p_tot n ≤ 2 * max (p₁ n) (p₂ n) :=
    (hhi n).trans (two_mul (max (p₁ n) (p₂ n)) ▸ add_le_add (le_max_left _ _) (le_max_right _ _))
  have hlog_le : Real.log (p_tot n) ≤ Real.log 2 + max (Real.log (p₁ n)) (Real.log (p₂ n)) := by
    have h1 := Real.log_le_log hnt hsum_le
    rw [Real.log_mul (by norm_num) (lt_of_lt_of_le hn1 (le_max_left _ _)).ne'] at h1
    rcases le_total (p₁ n) (p₂ n) with h12 | h21
    · rw [max_eq_right h12] at h1; rwa [max_eq_right (Real.log_le_log hn1 h12)]
    · rw [max_eq_left h21] at h1; rwa [max_eq_left (Real.log_le_log hn2 h21)]
  have hmul : (1 / (a n) ^ 2) * Real.log (p_tot n) ≤
      (1 / (a n) ^ 2) * (Real.log 2 + max (Real.log (p₁ n)) (Real.log (p₂ n))) :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  rwa [mul_add, mul_max_of_nonneg _ _ (by positivity)] at hmul

/-- **Quantitative $\varepsilon$-tilted slab lower bound under two-sided quartic-error CGF bounds**.
-/
theorem slab_lower_bound_of_eps_cgf_bounds [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ}
    (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq η ε δ C₃ C₄ C₁ C₀ Cc : ℝ}
    (hvar : 0 < σSq) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hε0 : 0 < ε) (hεη : ε ≤ η ^ 2 / 10) (hδ : 0 < δ)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hCc : 0 ≤ Cc)
    (hcgf : ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
      (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
        cgf (S n) μ t ∧
      cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    let err : ℕ → ℝ := fun n ↦
      (C₃ / (σSq * Real.sqrt σSq)) * ((a n / (1 - η)) / Real.sqrt (n : ℝ)) +
        (C₄ / σSq ^ 2) * ((a n / (1 - η)) / Real.sqrt (n : ℝ)) ^ 2 +
        C₁ / (σSq * (n : ℝ)) + C₀ / ((a n / (1 - η)) * Real.sqrt (σSq * (n : ℝ))) +
        Cc / (a n / (1 - η)) ^ 2
    Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.exp (-((1 / 2 + η + ε / 2 + err n) / (1 - η) ^ 2) * (a n) ^ 2) ≤
        μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω} := by
  intro err
  let b : ℕ → ℝ := fun n ↦ a n / (1 - η)
  let s : ℕ → ℝ := fun n ↦ b n / Real.sqrt (σSq * (n : ℝ))
  let scErr : ℕ → ℝ := scaledQuarticErr C₃ C₄ C₁ C₀ Cc σSq b
  have h1mη : 0 < 1 - η := by linarith
  have h1pη : 0 < 1 + η := by linarith
  have hb_top := ha_top.atTop_div_const h1mη
  have hb2_top := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hb_top
  have hb_sqrt : Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [b, div_right_comm, zero_div] using ha_sqrt.div_const (1 - η)
  have hs_zero : Tendsto s atTop (𝓝 0) := by
    simpa only [s, Real.sqrt_mul hvar.le, ← div_div, div_right_comm, zero_div] using
      hb_sqrt.div_const (Real.sqrt σSq)
  have hsc_zero : Tendsto scErr atTop (𝓝 0) := tendsto_scaledQuarticErr_zero hvar hb_top hb_sqrt
  refine ⟨(rfl : err = scErr) ▸ hsc_zero, ?_⟩
  have herr_small : ∀ᶠ n : ℕ in atTop, 17 * scErr n ≤ η ^ 2 / 8 :=
    ((tendsto_order.mp (by simpa using hsc_zero.const_mul 17)).2 (η ^ 2 / 8)
      (by positivity)).mono fun _ ↦ le_of_lt
  have h14_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp ((-(η ^ 2 / 4) + 17 * scErr n) * (b n) ^ 2) ≤ 1 / 4 := by
    filter_upwards [herr_small, hb2_top.eventually_ge_atTop ((8 * Real.log 4) / η ^ 2)]
      with n herrn hbn2
    change 8 * Real.log 4 / η ^ 2 ≤ (b n) ^ 2 at hbn2
    have h1 := mul_le_mul_of_nonneg_right (by linarith : -(η ^ 2 / 4) + 17 * scErr n ≤ -(η ^ 2 / 8))
      (sq_nonneg (b n))
    have h2 := (div_le_iff₀ (show (0 : ℝ) < η ^ 2 by positivity)).mp hbn2
    exact (Real.exp_le_exp.mpr
      (by linarith : (-(η ^ 2 / 4) + 17 * scErr n) * (b n) ^ 2 ≤ -Real.log 4)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
  have hs_le : ∀ᶠ n : ℕ in atTop, |(1 + η) * s n| ≤ δ :=
    ((tendsto_order.mp (by simpa using (hs_zero.const_mul (1 + η)).abs)).2 δ hδ).mono fun _ ↦
      le_of_lt
  filter_upwards [eventually_ge_atTop 1, ha_top.eventually_gt_atTop 0, hs_le, h14_ev]
    with n hn1 han hsn_delta hexp14
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbn_pos : 0 < b n := div_pos han h1mη
  have hsn_pos : 0 < s n := div_pos hbn_pos (Real.sqrt_pos.mpr (mul_pos hvar hn_pos))
  have h1pη_abs : |(1 + η) * s n| = (1 + η) * |s n| := by rw [abs_mul, abs_of_pos h1pη]
  have hu1_delta : |(1 - η) * s n| ≤ δ := by
    rw [abs_mul, abs_of_pos h1mη]
    exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans (h1pη_abs ▸ hsn_delta)
  have hs_delta : |s n| ≤ δ :=
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith)).trans (h1pη_abs ▸ hsn_delta)
  have hs_id : σSq * (n : ℝ) * (s n) ^ 2 = (b n) ^ 2 := by
    dsimp only [s]; rw [div_pow, Real.sq_sqrt (mul_nonneg hvar.le hn_pos.le)]
    field_simp [(mul_pos hvar hn_pos).ne']
  have hc_id : (1 - η) * σSq * s n * (n : ℝ) = a n * Real.sqrt (σSq * (n : ℝ)) := by
    have hsq : Real.sqrt (σSq * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hvar hn_pos)).ne'
    dsimp only [s, b]; field_simp [h1mη.ne', hsq]; rw [Real.sq_sqrt (mul_nonneg hvar.le hn_pos.le)]
  obtain ⟨hint_s, hcgf_s_lo, _⟩ := hcgf n (s n) hs_delta
  obtain ⟨hint_u1, _, hcgf_u1_hi⟩ := hcgf n ((1 - η) * s n) hu1_delta
  obtain ⟨hint_u3, _, hcgf_u3_hi⟩ := hcgf n ((1 + η) * s n) hsn_delta
  have herr_s : quarticErr C₃ C₄ C₁ C₀ Cc n (s n) ≤ scErr n * (b n) ^ 2 := by
    simpa [s, scErr] using scaling_quarticErr_le (u := b) hvar hn_pos hbn_pos zero_le_one
      hC₃ hC₄ hC₁ hC₀ hCc
  have hI_lower :
      Real.exp ((1 / 2 - ε / 2 - scErr n) * (b n) ^ 2) ≤ ∫ ω, Real.exp (s n * S n ω) ∂μ := by
    have hquad : (1 - ε) * (n : ℝ) * σSq * (s n) ^ 2 / 2 = (1 / 2 - ε / 2) * (b n) ^ 2 := by
      linear_combination ((1 - ε) / 2) * hs_id
    change (1 - ε) * (n : ℝ) * σSq * (s n) ^ 2 / 2 -
        quarticErr C₃ C₄ C₁ C₀ Cc n (s n) ≤ cgf (S n) μ (s n) at hcgf_s_lo
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (exp_cgf hint_s)
  let c₁ : ℝ := (1 - η) * σSq * s n * (n : ℝ)
  let c₂ : ℝ := (1 + η) * σSq * s n * (n : ℝ)
  let A₁ : Set Ω := {ω | S n ω < c₁}
  let A₂ : Set Ω := {ω | c₁ ≤ S n ω ∧ S n ω ≤ c₂}
  let A₃ : Set Ω := {ω | c₂ < S n ω}
  have hA1_nm : NullMeasurableSet A₁ μ := (hmeas n).nullMeasurable measurableSet_Iio
  have hA2_nm : NullMeasurableSet A₂ μ := (hmeas n).nullMeasurable measurableSet_Icc
  have hA3_nm : NullMeasurableSet A₃ μ := (hmeas n).nullMeasurable measurableSet_Ioi
  have hI_A1 : ∫ ω in A₁, Real.exp (s n * S n ω) ∂μ ≤
      Real.exp ((1 / 2 - η ^ 2 / 2 + (1 + η) ^ 2 / 2 * ε + 16 * scErr n) * (b n) ^ 2) := by
    refine slab_side_integral_le (K := η * (1 - η) * (b n) ^ 2) hA1_nm hvar hn_pos hbn_pos h1mη.le
      (by linarith) hC₃ hC₄ hC₁ hC₀ hCc ?_ hint_s hint_u1 hcgf_u1_hi fun ω hω ↦ ?_
    · have hcoef : (1 - η) ^ 2 / 2 * ε ≤ (1 + η) ^ 2 / 2 * ε :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ h1mη.le (by linarith) 2) (by norm_num)) hε0.le
      linarith [show η * (1 - η) * (b n) ^ 2 + (1 + ε) * (1 - η) ^ 2 / 2 * (b n) ^ 2 =
        (1 / 2 - η ^ 2 / 2 + (1 - η) ^ 2 / 2 * ε) * (b n) ^ 2 by ring,
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg (b n))]
    · have hbd := mul_le_mul_of_nonneg_left (le_of_lt hω) (by positivity : 0 ≤ η * s n)
      linarith [show s n * S n ω - (1 - η) * s n * S n ω = (η * s n) * S n ω by ring,
        show (η * s n) * c₁ = η * (1 - η) * (b n) ^ 2 by
          dsimp only [c₁]; linear_combination η * (1 - η) * hs_id]
  have hI_A3 : ∫ ω in A₃, Real.exp (s n * S n ω) ∂μ ≤
      Real.exp ((1 / 2 - η ^ 2 / 2 + (1 + η) ^ 2 / 2 * ε + 16 * scErr n) * (b n) ^ 2) := by
    refine slab_side_integral_le (K := -(η * (1 + η) * (b n) ^ 2)) hA3_nm hvar hn_pos hbn_pos
      h1pη.le (by linarith) hC₃ hC₄ hC₁ hC₀ hCc (le_of_eq (by ring)) hint_s hint_u3 hcgf_u3_hi
      fun ω hω ↦ ?_
    have hbd := mul_le_mul_of_nonneg_left (le_of_lt hω) (by positivity : 0 ≤ η * s n)
    linarith [show (1 + η) * s n * S n ω - s n * S n ω = (η * s n) * S n ω by ring,
      show (η * s n) * c₂ = η * (1 + η) * (b n) ^ 2 by
        dsimp only [c₂]; linear_combination (η * (1 + η)) * hs_id]
  have heps_quad : ((1 + η) ^ 2 + 1) / 2 * ε ≤ η ^ 2 / 4 := by
    have hup : ((1 + η) ^ 2 + 1) / 2 ≤ 5 / 2 := by
      have hsq : (1 + η) ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ h1pη.le (by linarith : 1 + η ≤ 2) 2).trans_eq (by norm_num)
      linarith
    calc ((1 + η) ^ 2 + 1) / 2 * ε ≤ (5 / 2) * ε := mul_le_mul_of_nonneg_right hup hε0.le
      _ ≤ (5 / 2) * (η ^ 2 / 10) := mul_le_mul_of_nonneg_left hεη (by norm_num)
      _ = η ^ 2 / 4 := by ring
  have hexp_bound :
      Real.exp ((1 / 2 - η ^ 2 / 2 + (1 + η) ^ 2 / 2 * ε + 16 * scErr n) * (b n) ^ 2) ≤
      (1 / 4 : ℝ) * ∫ ω, Real.exp (s n * S n ω) ∂μ := by
    have hdiff : 1 / 2 - η ^ 2 / 2 + (1 + η) ^ 2 / 2 * ε + 16 * scErr n ≤
        -(η ^ 2 / 4) + 17 * scErr n + (1 / 2 - ε / 2 - scErr n) := by
      linarith [show 1 / 2 - η ^ 2 / 2 + (1 + η) ^ 2 / 2 * ε + 16 * scErr n -
        (-(η ^ 2 / 4) + 17 * scErr n + (1 / 2 - ε / 2 - scErr n)) =
        ((1 + η) ^ 2 + 1) / 2 * ε - η ^ 2 / 4 by ring]
    calc Real.exp ((1 / 2 - η ^ 2 / 2 + (1 + η) ^ 2 / 2 * ε + 16 * scErr n) * (b n) ^ 2)
      _ ≤ Real.exp (((-(η ^ 2 / 4) + 17 * scErr n) * (b n) ^ 2) +
            (1 / 2 - ε / 2 - scErr n) * (b n) ^ 2) :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hdiff (sq_nonneg (b n))).trans_eq
            (by ring))
      _ = Real.exp ((-(η ^ 2 / 4) + 17 * scErr n) * (b n) ^ 2) *
            Real.exp ((1 / 2 - ε / 2 - scErr n) * (b n) ^ 2) := Real.exp_add _ _
      _ ≤ (1 / 4 : ℝ) * ∫ ω, Real.exp (s n * S n ω) ∂μ :=
          mul_le_mul hexp14 hI_lower (Real.exp_pos _).le (by norm_num)
  have hA1_frac := hI_A1.trans hexp_bound
  have hA3_frac := hI_A3.trans hexp_bound
  have hc1_le_c2 : c₁ ≤ c₂ := by dsimp only [c₁, c₂]; gcongr; linarith
  have hsplit : ∫ ω, Real.exp (s n * S n ω) ∂μ =
      (∫ ω in A₁, Real.exp (s n * S n ω) ∂μ) + (∫ ω in A₂, Real.exp (s n * S n ω) ∂μ) +
        (∫ ω in A₃, Real.exp (s n * S n ω) ∂μ) := by
    have huniv : A₁ ∪ A₂ ∪ A₃ = Set.univ := by
      ext ω; simp only [A₁, A₂, A₃, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (lt_or_ge (S n ω) c₁).elim (Or.inl ∘ Or.inl) fun h ↦
        (le_or_gt (S n ω) c₂).imp (fun h' ↦ Or.inr ⟨h, h'⟩) id
    have hd12 : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
    have hd123 : Disjoint (A₁ ∪ A₂) A₃ := Set.disjoint_left.mpr fun _ h12 h3 ↦
      h12.elim (fun h1 ↦ not_lt_of_ge (h1.le.trans hc1_le_c2) h3) (fun h2 ↦ not_lt_of_ge h2.2 h3)
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union₀ hd123.aedisjoint hA3_nm hint_s.integrableOn hint_s.integrableOn,
      setIntegral_union₀ hd12.aedisjoint hA2_nm hint_s.integrableOn hint_s.integrableOn]
  have hA2_ge : (1 / 2 : ℝ) * Real.exp ((1 / 2 - ε / 2 - scErr n) * (b n) ^ 2) ≤
      ∫ ω in A₂, Real.exp (s n * S n ω) ∂μ :=
    (mul_le_mul_of_nonneg_left hI_lower (by norm_num)).trans (by linarith)
  have hA2_le : ∫ ω in A₂, Real.exp (s n * S n ω) ∂μ ≤
      Real.exp ((1 + η) * (b n) ^ 2) * μ.real A₂ := by
    calc ∫ ω in A₂, Real.exp (s n * S n ω) ∂μ
      _ ≤ ∫ _ in A₂, Real.exp ((1 + η) * (b n) ^ 2) ∂μ :=
          setIntegral_mono_on₀ hint_s.integrableOn
            (integrableOn_const (hs := measure_ne_top μ A₂)) hA2_nm fun ω hω ↦
            Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hω.2 hsn_pos.le).trans_eq
              (by dsimp only [c₂]; linear_combination (1 + η) * hs_id))
      _ = Real.exp ((1 + η) * (b n) ^ 2) * μ.real A₂ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hA2_prob :
      (1 / 2 : ℝ) * Real.exp (-((1 / 2 + η + ε / 2 + scErr n) / (1 - η) ^ 2) * (a n) ^ 2) ≤
        μ.real A₂ := by
    have hdiv : ((1 / 2 : ℝ) * Real.exp ((1 / 2 - ε / 2 - scErr n) * (b n) ^ 2)) /
        Real.exp ((1 + η) * (b n) ^ 2) ≤ μ.real A₂ :=
      (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    refine le_of_eq_of_le ?_ hdiv
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; dsimp only [b]; field_simp [h1mη.ne']; ring
  exact hA2_prob.trans (measureReal_mono fun ω hω ↦ hc_id ▸ hω.1)

/-- **Upper-tail logarithmic moderate deviation theorem under `∀ ε` quartic-error CGF bounds**. -/
theorem tendsto_inv_sq_mul_log_prob_ge_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq : ℝ} (hvar : 0 < σSq)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  let p : ℕ → ℝ := fun n ↦ μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}
  obtain ⟨δ₀, hδ₀, C₃₀, C₄₀, C₁₀, C₀₀, Cc₀, hC₃₀, hC₄₀, hC₁₀, hC₀₀, hCc₀, hcgf₀⟩ :=
    hcgf (1 / 1000 : ℝ) ⟨by norm_num, by norm_num⟩
  have hp_pos : ∀ᶠ n : ℕ in atTop, 0 < p n :=
    ((slab_lower_bound_of_eps_cgf_bounds hmeas hvar (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by norm_num) (by norm_num) hδ₀
      hC₃₀ hC₄₀ hC₁₀ hC₀₀ hCc₀ hcgf₀ ha_top ha_sqrt).2).mono fun _ hn ↦
      lt_of_lt_of_le (by positivity) hn
  refine ⟨hp_pos, Metric.tendsto_nhds.mpr fun γ hγ ↦ ?_⟩
  have hη_cont : ContinuousAt (fun η : ℝ ↦ (1 / 2 + η) / (1 - η) ^ 2) 0 :=
    (continuousAt_const.add continuousAt_id).div
      ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)
  obtain ⟨r, hr, hr_spec⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_order.mp hη_cont).2 (1 / 2 + γ / 4) (by norm_num; linarith))
  let η : ℝ := min (1 / 8) (r / 2)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_val : (1 / 2 + η) / (1 - η) ^ 2 < 1 / 2 + γ / 4 :=
    hr_spec (by rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
                exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr))
  have h1mη_pos : 0 < 1 - η := by linarith
  let ε : ℝ := min (η ^ 2 / 10) (min (1 / 2) (γ / 4))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hεη : ε ≤ η ^ 2 / 10 := min_le_left _ _
  have hε_γ : ε ≤ γ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, C₃, C₄, C₁, C₀, Cc, hC₃, hC₄, hC₁, hC₀, hCc, hcgf_ε⟩ := hcgf ε ⟨hε0, hε1⟩
  have hslab := slab_lower_bound_of_eps_cgf_bounds hmeas hvar hη0 hη1 hε0 hεη hδ
    hC₃ hC₄ hC₁ hC₀ hCc hcgf_ε ha_top ha_sqrt
  let err_u : ℕ → ℝ := scaledQuarticErr C₃ C₄ C₁ C₀ Cc σSq a
  have herr_u_zero := tendsto_scaledQuarticErr_zero (C₃ := C₃) (C₄ := C₄) (C₁ := C₁) (C₀ := C₀)
    (Cc := Cc) hvar ha_top ha_sqrt
  have ha2 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ha_top
  have ht_zero : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (σSq * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_mul hvar.le, ← div_div, div_right_comm, zero_div] using
      ha_sqrt.div_const (Real.sqrt σSq)
  have hlog2_zero : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (1 / 2)) atTop (𝓝 0) := by
    simpa [one_div] using ha2.inv_tendsto_atTop.mul_const (Real.log (1 / 2))
  have ht_delta : ∀ᶠ n : ℕ in atTop, |a n / Real.sqrt (σSq * (n : ℝ))| ≤ δ :=
    ((tendsto_order.mp (by simpa using ht_zero.abs)).2 δ hδ).mono fun _ ↦ le_of_lt
  filter_upwards [hp_pos, eventually_ge_atTop 1, ha_top.eventually_gt_atTop 0, ht_delta,
    Metric.tendsto_nhds.mp herr_u_zero (γ / 2) (by positivity),
    Metric.tendsto_nhds.mp hslab.1 (γ / 4 * (1 - η) ^ 2) (by positivity),
    Metric.tendsto_nhds.mp hlog2_zero (γ / 4) (by positivity), hslab.2]
    with n hpn hn1 han htn_delta herru herrl hlog2 hslab_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have ha2_pos : 0 < (a n) ^ 2 := sq_pos_of_pos han
  have hupper : (1 / (a n) ^ 2) * Real.log (p n) < -(1 / 2 : ℝ) + γ := by
    let tn : ℝ := a n / Real.sqrt (σSq * (n : ℝ))
    have htn_pos : 0 < tn := div_pos han (Real.sqrt_pos.mpr (mul_pos hvar hn_pos))
    obtain ⟨hint_tn, _, hcgf_tn⟩ := hcgf_ε n tn htn_delta
    have htn_lin : tn * (a n * Real.sqrt (σSq * (n : ℝ))) = (a n) ^ 2 := by
      dsimp only [tn]; field_simp [(Real.sqrt_pos.mpr (mul_pos hvar hn_pos)).ne']
    have htn_quad : (n : ℝ) * σSq * tn ^ 2 / 2 = (a n) ^ 2 / 2 := by
      dsimp only [tn]; rw [div_pow, Real.sq_sqrt (mul_nonneg hvar.le hn_pos.le)]
      field_simp [(mul_pos hvar hn_pos).ne']
    have herr_tn : quarticErr C₃ C₄ C₁ C₀ Cc n tn ≤ err_u n * (a n) ^ 2 := by
      simpa [tn, err_u] using scaling_quarticErr_le (u := a) hvar hn_pos han zero_le_one
        hC₃ hC₄ hC₁ hC₀ hCc
    change cgf (S n) μ tn ≤
        (1 + ε) * (n : ℝ) * σSq * tn ^ 2 / 2 + quarticErr C₃ C₄ C₁ C₀ Cc n tn at hcgf_tn
    have hcgf_bound : cgf (S n) μ tn ≤ (1 / 2 + ε / 2 + err_u n) * (a n) ^ 2 := by
      linarith [show (1 + ε) * (n : ℝ) * σSq * tn ^ 2 / 2 = (1 + ε) * ((a n) ^ 2 / 2) by
          linear_combination (1 + ε) / 2 * (by linarith : (n : ℝ) * σSq * tn ^ 2 = (a n) ^ 2),
        show (1 + ε) * ((a n) ^ 2 / 2) + err_u n * (a n) ^ 2 =
          (1 / 2 + ε / 2 + err_u n) * (a n) ^ 2 by ring]
    have hchern := measureReal_ge_le_of_cgf_le (a n * Real.sqrt (σSq * (n : ℝ)))
      htn_pos.le hint_tn hcgf_bound
    have hlog_p : Real.log (p n) ≤ (-(1 / 2 : ℝ) + ε / 2 + err_u n) * (a n) ^ 2 := by
      have h1 := (Real.log_le_log hpn hchern).trans_eq (Real.log_exp _)
      linarith [show -tn * (a n * Real.sqrt (σSq * (n : ℝ))) +
        (1 / 2 + ε / 2 + err_u n) * (a n) ^ 2 =
        (-(1 / 2 : ℝ) + ε / 2 + err_u n) * (a n) ^ 2 by linarith]
    have hdiv_p : (1 / (a n) ^ 2) * Real.log (p n) ≤ -(1 / 2 : ℝ) + ε / 2 + err_u n :=
      (mul_le_mul_of_nonneg_left hlog_p (by positivity)).trans_eq (by field_simp [ha2_pos.ne'])
    rw [Real.dist_eq, sub_zero] at herru; linarith [(abs_lt.mp herru).2]
  have hlower : -(1 / 2 : ℝ) - γ < (1 / (a n) ^ 2) * Real.log (p n) := by
    let err_l_n := (C₃ / (σSq * Real.sqrt σSq)) * ((a n / (1 - η)) / Real.sqrt (n : ℝ)) +
        (C₄ / σSq ^ 2) * ((a n / (1 - η)) / Real.sqrt (n : ℝ)) ^ 2 +
        C₁ / (σSq * (n : ℝ)) + C₀ / ((a n / (1 - η)) * Real.sqrt (σSq * (n : ℝ))) +
        Cc / (a n / (1 - η)) ^ 2
    have hlog_p : Real.log (1 / 2) - ((1 / 2 + η + ε / 2 + err_l_n) / (1 - η) ^ 2) *
        (a n) ^ 2 ≤ Real.log (p n) := by
      have h1 := Real.log_le_log (by positivity) hslab_n
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      exact h1.trans' (le_of_eq (by dsimp only [err_l_n]; ring))
    have hdiv_p : (1 / (a n) ^ 2) * Real.log (1 / 2) -
        (1 / 2 + η + ε / 2 + err_l_n) / (1 - η) ^ 2 ≤ (1 / (a n) ^ 2) * Real.log (p n) :=
      (mul_le_mul_of_nonneg_left hlog_p (by positivity)).trans'
        (le_of_eq (by field_simp [ha2_pos.ne']))
    rw [Real.dist_eq, sub_zero] at herrl hlog2
    have herrl_bd : err_l_n / (1 - η) ^ 2 < γ / 4 :=
      (div_lt_iff₀ (sq_pos_of_pos h1mη_pos)).mpr (abs_lt.mp herrl).2
    have heps_bd : (ε / 2) / (1 - η) ^ 2 < γ / 4 := by
      have hsq : (1 / 2 : ℝ) < (1 - η) ^ 2 := by
        have h34 : (3 / 4 : ℝ) ^ 2 < (1 - η) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
        linarith [show (1 / 2 : ℝ) < (3 / 4 : ℝ) ^ 2 by norm_num]
      calc (ε / 2) / (1 - η) ^ 2 < (ε / 2) / (1 / 2) :=
            div_lt_div_of_pos_left (by positivity) (by norm_num) hsq
        _ = ε := by ring
        _ ≤ γ / 4 := hε_γ
    linarith [(abs_lt.mp hlog2).1,
      show (1 / 2 + η + ε / 2 + err_l_n) / (1 - η) ^ 2 =
        (1 / 2 + η) / (1 - η) ^ 2 + (ε / 2) / (1 - η) ^ 2 + err_l_n / (1 - η) ^ 2 by ring]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Upper-tail multiplicative moderate deviation theorem under `∀ ε` quartic-error CGF bounds**.
-/
theorem exists_tendsto_zero_prob_ge_eq_exp_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq : ℝ} (hvar : 0 < σSq)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω} =
        Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_ge_of_forall_eps_cgf_bounds hmeas hvar hcgf ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

/-- **Lower-tail logarithmic moderate deviation theorem under `∀ ε` quartic-error CGF bounds**. -/
theorem tendsto_inv_sq_mul_log_prob_le_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq : ℝ} (hvar : 0 < σSq)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | S n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | S n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  have hneg_cgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * (-S n ω))) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (fun ω ↦ -S n ω) μ t ∧ cgf (fun ω ↦ -S n ω) μ t ≤
          (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) := by
    intro ε hε
    obtain ⟨δ, hδ, C₃, C₄, C₁, C₀, Cc, hC₃, hC₄, hC₁, hC₀, hCc, hbound⟩ := hcgf ε hε
    refine ⟨δ, hδ, C₃, C₄, C₁, C₀, Cc, hC₃, hC₄, hC₁, hC₀, hCc, fun n t ht ↦ ?_⟩
    obtain ⟨hint, hlo, hhi⟩ := hbound n (-t) (by simpa [abs_neg] using ht)
    have hcgf_eq : cgf (fun ω ↦ -S n ω) μ t = cgf (S n) μ (-t) := cgf_neg
    refine ⟨by simpa only [mul_neg, neg_mul] using hint,
      by simpa [hcgf_eq, abs_neg, show (-t) ^ 4 = t ^ 4 by ring] using hlo,
      by simpa [hcgf_eq, abs_neg, show (-t) ^ 4 = t ^ 4 by ring] using hhi⟩
  have hset (n : ℕ) : {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ -S n ω} =
      {ω | S n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))} := by
    ext ω; simp only [Set.mem_ofPred_eq, neg_mul]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simpa only [hset] using tendsto_inv_sq_mul_log_prob_ge_of_forall_eps_cgf_bounds
    (S := fun n ω ↦ -S n ω) (fun n ↦ (hmeas n).neg) hvar hneg_cgf ha_top ha_sqrt

/-- **Lower-tail multiplicative moderate deviation theorem under `∀ ε` quartic-error CGF bounds**.
-/
theorem exists_tendsto_zero_prob_le_eq_exp_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq : ℝ} (hvar : 0 < σSq)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      μ.real {ω | S n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))} =
        Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_le_of_forall_eps_cgf_bounds hmeas hvar hcgf ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

/-- **Two-sided logarithmic moderate deviation theorem under `∀ ε` quartic-error CGF bounds**. -/
theorem tendsto_inv_sq_mul_log_prob_abs_ge_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq : ℝ} (hvar : 0 < σSq)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ |S n ω|}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ |S n ω|}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  obtain ⟨hp1_pos, hp1_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_ge_of_forall_eps_cgf_bounds hmeas hvar hcgf ha_top ha_sqrt
  obtain ⟨hp2_pos, hp2_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_le_of_forall_eps_cgf_bounds hmeas hvar hcgf ha_top ha_sqrt
  refine tendsto_inv_sq_mul_log_union_of_sides
    (p₁ := fun n ↦ μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω})
    (p₂ := fun n ↦ μ.real {ω | S n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))})
    ha_top (fun n ↦ measureReal_mono fun ω (hω : a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω) ↦
      hω.trans (le_abs_self _))
    (fun n ↦ ?_) hp1_pos hp2_pos hp1_lim hp2_lim
  let U := {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω} ∪
    {ω | S n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))}
  have hsub : {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ |S n ω|} ⊆ U := fun ω hω ↦ by
    simp only [U, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact (le_abs.mp hω).imp id fun h ↦ by linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Two-sided multiplicative moderate deviation theorem under `∀ ε` quartic-error CGF bounds**.
-/
theorem exists_tendsto_zero_prob_abs_ge_eq_exp_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq : ℝ} (hvar : 0 < σSq)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ |S n ω|} =
        Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_abs_ge_of_forall_eps_cgf_bounds hmeas hvar hcgf ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

private lemma forall_eps_cgf_bounds_add {S R : ℕ → Ω → ℝ} {σSq B : ℝ}
    (hR_meas : ∀ n, AEMeasurable (R n) μ) (hB0 : 0 ≤ B) (hR_bd : ∀ n, ∀ᵐ ω ∂μ, |R n ω| ≤ B)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc)) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * (S n ω + R n ω))) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (fun ω ↦ S n ω + R n ω) μ t ∧ cgf (fun ω ↦ S n ω + R n ω) μ t ≤
          (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) := by
  intro ε hε
  obtain ⟨δ, hδ, C₃, C₄, C₁, C₀, Cc, hC₃, hC₄, hC₁, hC₀, hCc, hbound⟩ := hcgf ε hε
  refine ⟨δ, hδ, C₃, C₄, C₁, C₀ + B, Cc, hC₃, hC₄, hC₁, add_nonneg hC₀ hB0, hCc, fun n t ht ↦ ?_⟩
  obtain ⟨hS_int, hlo, hhi⟩ := hbound n t ht
  have hstab :=
    abs_sub_le_iff.mp (abs_cgf_add_sub_cgf_le_of_abs_le hS_int (hR_meas n) hB0 (hR_bd n))
  refine ⟨integrable_exp_mul_add_of_ae_abs_le hS_int (hR_meas n) (hR_bd n), ?_, ?_⟩
  · linarith [show (C₀ + B) * |t| = C₀ * |t| + B * |t| by ring, mul_comm |t| B]
  · linarith [show (C₀ + B) * |t| = C₀ * |t| + B * |t| by ring, mul_comm |t| B]

/-- **Upper-tail logarithmic moderate deviations under bounded perturbations**. -/
theorem tendsto_inv_sq_mul_log_prob_add_ge_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S R : ℕ → Ω → ℝ} (hS_meas : ∀ n, AEMeasurable (S n) μ)
    (hR_meas : ∀ n, AEMeasurable (R n) μ) {σSq B : ℝ} (hvar : 0 < σSq) (hB0 : 0 ≤ B)
    (hR_bd : ∀ n, ∀ᵐ ω ∂μ, |R n ω| ≤ B)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω + R n ω}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω + R n ω}))
      atTop (𝓝 (-(1 / 2 : ℝ))) :=
  tendsto_inv_sq_mul_log_prob_ge_of_forall_eps_cgf_bounds (fun n ↦ (hS_meas n).add (hR_meas n))
    hvar (forall_eps_cgf_bounds_add hR_meas hB0 hR_bd hcgf) ha_top ha_sqrt

/-- **Upper-tail multiplicative moderate deviations under bounded perturbations**. -/
theorem exists_tendsto_zero_prob_add_ge_eq_exp_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S R : ℕ → Ω → ℝ} (hS_meas : ∀ n, AEMeasurable (S n) μ)
    (hR_meas : ∀ n, AEMeasurable (R n) μ) {σSq B : ℝ} (hvar : 0 < σSq) (hB0 : 0 ≤ B)
    (hR_bd : ∀ n, ∀ᵐ ω ∂μ, |R n ω| ≤ B)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω + R n ω} =
        Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  exists_tendsto_zero_prob_ge_eq_exp_of_forall_eps_cgf_bounds (fun n ↦ (hS_meas n).add (hR_meas n))
    hvar (forall_eps_cgf_bounds_add hR_meas hB0 hR_bd hcgf) ha_top ha_sqrt

/-- **Lower-tail logarithmic moderate deviations under bounded perturbations**. -/
theorem tendsto_inv_sq_mul_log_prob_add_le_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S R : ℕ → Ω → ℝ} (hS_meas : ∀ n, AEMeasurable (S n) μ)
    (hR_meas : ∀ n, AEMeasurable (R n) μ) {σSq B : ℝ} (hvar : 0 < σSq) (hB0 : 0 ≤ B)
    (hR_bd : ∀ n, ∀ᵐ ω ∂μ, |R n ω| ≤ B)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | S n ω + R n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | S n ω + R n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))}))
      atTop (𝓝 (-(1 / 2 : ℝ))) :=
  tendsto_inv_sq_mul_log_prob_le_of_forall_eps_cgf_bounds (fun n ↦ (hS_meas n).add (hR_meas n))
    hvar (forall_eps_cgf_bounds_add hR_meas hB0 hR_bd hcgf) ha_top ha_sqrt

/-- **Lower-tail multiplicative moderate deviations under bounded perturbations**. -/
theorem exists_tendsto_zero_prob_add_le_eq_exp_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S R : ℕ → Ω → ℝ} (hS_meas : ∀ n, AEMeasurable (S n) μ)
    (hR_meas : ∀ n, AEMeasurable (R n) μ) {σSq B : ℝ} (hvar : 0 < σSq) (hB0 : 0 ≤ B)
    (hR_bd : ∀ n, ∀ᵐ ω ∂μ, |R n ω| ≤ B)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      μ.real {ω | S n ω + R n ω ≤ -a n * Real.sqrt (σSq * (n : ℝ))} =
        Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  exists_tendsto_zero_prob_le_eq_exp_of_forall_eps_cgf_bounds (fun n ↦ (hS_meas n).add (hR_meas n))
    hvar (forall_eps_cgf_bounds_add hR_meas hB0 hR_bd hcgf) ha_top ha_sqrt

/-- **Two-sided logarithmic moderate deviations under bounded perturbations**. -/
theorem tendsto_inv_sq_mul_log_prob_add_abs_ge_of_forall_eps_cgf_bounds [IsProbabilityMeasure μ]
    {S R : ℕ → Ω → ℝ} (hS_meas : ∀ n, AEMeasurable (S n) μ)
    (hR_meas : ∀ n, AEMeasurable (R n) μ) {σSq B : ℝ} (hvar : 0 < σSq) (hB0 : 0 ≤ B)
    (hR_bd : ∀ n, ∀ᵐ ω ∂μ, |R n ω| ≤ B)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ |S n ω + R n ω|}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ |S n ω + R n ω|}))
      atTop (𝓝 (-(1 / 2 : ℝ))) :=
  tendsto_inv_sq_mul_log_prob_abs_ge_of_forall_eps_cgf_bounds (fun n ↦ (hS_meas n).add (hR_meas n))
    hvar (forall_eps_cgf_bounds_add hR_meas hB0 hR_bd hcgf) ha_top ha_sqrt

/-- **Two-sided multiplicative moderate deviations under bounded perturbations**. -/
theorem exists_tendsto_zero_prob_add_abs_ge_eq_exp_of_forall_eps_cgf_bounds
    [IsProbabilityMeasure μ] {S R : ℕ → Ω → ℝ} (hS_meas : ∀ n, AEMeasurable (S n) μ)
    (hR_meas : ∀ n, AEMeasurable (R n) μ) {σSq B : ℝ} (hvar : 0 < σSq) (hB0 : 0 ≤ B)
    (hR_bd : ∀ n, ∀ᵐ ω ∂μ, |R n ω| ≤ B)
    (hcgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
        (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) μ t ∧ cgf (S n) μ t ≤ (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ |S n ω + R n ω|} =
        Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  exists_tendsto_zero_prob_abs_ge_eq_exp_of_forall_eps_cgf_bounds
    (fun n ↦ (hS_meas n).add (hR_meas n)) hvar
    (forall_eps_cgf_bounds_add hR_meas hB0 hR_bd hcgf) ha_top ha_sqrt

/-- **Quartic-error upper-tail moderate deviation corollary**. -/
theorem tendsto_inv_sq_mul_log_prob_ge_of_cgf_quartic_error [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq δ C₃ C₄ C₁ C₀ Cc : ℝ}
    (hvar : 0 < σSq) (hδ : 0 < δ)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hCc : 0 ≤ Cc)
    (hcgf : ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
      |cgf (S n) μ t - (n : ℝ) * σSq * t ^ 2 / 2| ≤
        C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  refine tendsto_inv_sq_mul_log_prob_ge_of_forall_eps_cgf_bounds hmeas hvar
    (fun ε hε ↦ ⟨δ, hδ, C₃, C₄, C₁, C₀, Cc, hC₃, hC₄, hC₁, hC₀, hCc, fun n t ht ↦ ?_⟩)
    ha_top ha_sqrt
  obtain ⟨hint, habs⟩ := hcgf n t ht
  obtain ⟨hup, hlo⟩ := abs_sub_le_iff.mp habs
  have hq : 0 ≤ ε * ((n : ℝ) * σSq * t ^ 2 / 2) := by have hε0 := hε.1.le; positivity
  refine ⟨hint,
    by linarith [show (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 =
      (n : ℝ) * σSq * t ^ 2 / 2 - ε * ((n : ℝ) * σSq * t ^ 2 / 2) by ring],
    by linarith [show (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 =
      (n : ℝ) * σSq * t ^ 2 / 2 + ε * ((n : ℝ) * σSq * t ^ 2 / 2) by ring]⟩

end EpsModerateDeviations

/-! ### 4. `[Nontrivial]` separation and hypothesis-sharpness witnesses -/

section Witnesses

private lemma shift_iterate_apply (i j : ℕ) (ω : ℕ → Bool) :
    ((fun η : ℕ → Bool ↦ fun k ↦ η (k + 1))^[i] ω) j = ω (j + i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih (j + 1)]; congr 1; omega

private lemma integral_eval_zero_infinitePi {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → ℝ) :
    ∫ ω : ℕ → ι, g (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = ∫ i, g i ∂ν := by
  have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ ν)
    (φ := Function.eval 0) (measurable_pi_apply 0).aemeasurable
    (f := g) (measurable_of_finite g).aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at h1; exact h1.symm

/-- **Positive witness 1 (reversed-filtration Rademacher walk)** on `ℕ → Bool`. -/
theorem rademacher_antitone_filtration_tail_witness :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let σ : (ℕ → Bool) → (ℕ → Bool) := fun ω k ↦ ω (k + 1)
    let 𝒢 : ℕ → MeasurableSpace (ℕ → Bool) :=
      fun k ↦ MeasurableSpace.comap (σ^[k]) (inferInstance : MeasurableSpace (ℕ → Bool))
    let Y : ℕ → (ℕ → Bool) → ℝ := fun i ω ↦ if ω i then 1 else -1
    Antitone 𝒢 ∧ (∀ k, 𝒢 k ≤ (inferInstance : MeasurableSpace (ℕ → Bool))) ∧
    (∀ (n : ℕ) {ε : ℝ}, 0 ≤ ε →
      P.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤ Real.exp (-ε ^ 2 / (2 * (n : ℝ)))) ∧
    P.real {ω | (1 : ℝ) ≤ ∑ i ∈ Finset.range 1, Y i ω} = 1 / 2 := by
  intro p P σ 𝒢 Y
  have hp0 : ∀ b : Bool, 0 ≤ p b := fun _ ↦ by norm_num
  have hp1 : ∑ b : Bool, p b = 1 := by rw [Fintype.sum_bool]; norm_num
  have hν := isProbabilityMeasure_bernoulliAlphabetMeasure hp0 hp1
  have hP : IsProbabilityMeasure P := inferInstance
  have hσ_meas : Measurable σ := Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
  have hanti : Antitone 𝒢 := MeasurableSpace.comap_iterate_antitone hσ_meas
  have hle : ∀ k, 𝒢 k ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
    MeasurableSpace.comap_iterate_le hσ_meas
  have hadapt : ∀ i, StronglyMeasurable[𝒢 i] (Y i) := fun i ↦ by
    let g : (ℕ → Bool) → ℝ := fun η ↦ if η 0 then 1 else -1
    have hg : StronglyMeasurable g := ((measurable_of_finite
      fun b : Bool ↦ if b then (1 : ℝ) else -1).comp (measurable_pi_apply 0)).stronglyMeasurable
    rw [show Y i = fun ω ↦ g (σ^[i] ω) by
      ext ω; dsimp only [Y, g, σ]; rw [shift_iterate_apply, zero_add]]
    exact stronglyMeasurable_comp_iterate_comap hg i
  have hbd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ ((1 : ℝ≥0) : ℝ) := fun i ↦
    ae_of_all _ fun ω ↦ by dsimp only [Y]; split_ifs <;> norm_num
  have hmean : ∀ i, P[Y i | 𝒢 (i + 1)] =ᵐ[P] 0 := fun i ↦ by
    let S : Set ℕ := {i}; let T : Set ℕ := Set.Ici (i + 1)
    have hST : Disjoint S T := Set.disjoint_singleton_left.mpr fun h ↦ by
      dsimp only [T] at h; rw [Set.mem_Ici] at h; omega
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ bernoulliAlphabetMeasure p) hST
    let fS : (↥S → Bool) → ℝ := fun x ↦ if x ⟨i, rfl⟩ then 1 else -1
    let mS : MeasurableSpace (ℕ → Bool) := MeasurableSpace.comap S.domRestrict inferInstance
    let mT : MeasurableSpace (ℕ → Bool) := MeasurableSpace.comap T.domRestrict inferInstance
    have hY_mS : StronglyMeasurable[mS] (Y i) := by
      rw [show Y i = fun ω ↦ fS (S.domRestrict ω) from rfl]
      exact ((measurable_of_finite fS).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have h𝒢_le_mT : 𝒢 (i + 1) ≤ mT := by
      let ψ : (↥T → Bool) → (ℕ → Bool) := fun y j ↦ y ⟨j + (i + 1), by simp [T]⟩
      have hσ_eq : σ^[i + 1] = fun ω ↦ ψ (T.domRestrict ω) := by
        ext ω j; exact shift_iterate_apply (i + 1) j ω
      dsimp only [𝒢]
      rw [hσ_eq]
      have hψ : @Measurable (↥T → Bool) (ℕ → Bool) MeasurableSpace.pi MeasurableSpace.pi ψ :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j + (i + 1), by simp [T]⟩ : ↥T)
      have hres : @Measurable (ℕ → Bool) (↥T → Bool) mT MeasurableSpace.pi T.domRestrict :=
        Measurable.of_comap_le le_rfl
      exact (hψ.comp hres).comap_le
    have hce := condExp_indep_eq (Set.measurable_restrict S).comap_le (hle (i + 1)) hY_mS
      (indep_of_indep_of_le_right hind h𝒢_le_mT)
    have hint0 : ∫ ω, Y i ω ∂P = 0 := by
      let f0 : Bool → ℝ := fun b ↦ if b then 1 else -1
      have h1 := integral_map (μ := P) (φ := Function.eval i) (measurable_pi_apply i).aemeasurable
        (f := f0) (measurable_of_finite f0).aestronglyMeasurable
      rw [Measure.infinitePi_map_eval] at h1
      rw [show (∫ ω, Y i ω ∂P) = ∫ b, f0 b ∂bernoulliAlphabetMeasure p from h1.symm,
        integral_bernoulliAlphabetMeasure hp0 hp1, Fintype.sum_bool]
      norm_num [f0, p]
    filter_upwards [hce] with ω hω
    change P[Y i | 𝒢 (i + 1)] ω = ∫ ω', Y i ω' ∂P at hω
    rw [hω, hint0]; rfl
  refine ⟨hanti, hle, fun n ε hε ↦ ?_, ?_⟩
  · simpa using measureReal_sum_range_ge_le_of_antitone_bounded
      hanti hle (b := fun _ ↦ (1 : ℝ≥0)) n (fun i _ ↦ hadapt i) (fun i _ ↦ hbd i)
      (fun i _ ↦ hmean i) hε
  · have hset : {ω : ℕ → Bool | (1 : ℝ) ≤ ∑ i ∈ Finset.range 1, Y i ω} =
        {ω : ℕ → Bool | ∀ k ∈ Finset.range 1, ω k = true} := by
      ext ω; simp only [Finset.sum_range_one, Finset.mem_range, Nat.lt_one_iff, forall_eq,
        Set.mem_ofPred_eq, Y]; cases ω 0 <;> norm_num
    rw [hset]; simpa [P, p] using infinitePi_bernoulliAlphabetMeasure_real_cylinder hp0 hp1
      (fun _ ↦ true) 1

private lemma one_lt_log_add_sixteen (n : ℕ) : 1 < Real.log ((n : ℝ) + 16) := by
  have h1 : Real.log (16 : ℝ) ≤ Real.log ((n : ℝ) + 16) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : (1 : ℝ) < Real.log (16 : ℝ) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  linarith

private lemma tendsto_lilModDevScale_atTop : Tendsto lilModDevScale atTop atTop := by
  rw [show lilModDevScale = fun n : ℕ ↦ Real.sqrt (Real.log (Real.log ((n : ℝ) + 16))) from
    funext lilModDevScale_def]
  exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))

private lemma tendsto_lilModDevScale_div_sqrt :
    Tendsto (fun n : ℕ ↦ lilModDevScale n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 16) / ((n : ℝ) + 16)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 16) / (n : ℝ)) atTop (𝓝 1) := by
    have hlim1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 16 * ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul 16)
    refine Tendsto.congr' ?_ hlim1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_eq_mul_inv, add_mul, hn0]
  have hhi : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 16) / (n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 16) / ((n : ℝ) + 16)) *
        (((n : ℝ) + 16) / (n : ℝ))) atTop (𝓝 0) := by simpa using hlog_div.mul hratio
    exact hmul.congr fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 16 := by positivity
      field_simp [hpos.ne']
  have hsq : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) + 16)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      ((eventually_ge_atTop 1).mono fun n _ ↦
        div_nonneg (Real.log_nonneg (one_lt_log_add_sixteen n).le) (Nat.cast_nonneg n))
      ((eventually_ge_atTop 1).mono fun n _ ↦ div_le_div_of_nonneg_right
        ((Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (one_lt_log_add_sixteen n))).trans
          (by linarith)) (Nat.cast_nonneg n))
  have heq : (fun n : ℕ ↦ lilModDevScale n / Real.sqrt (n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ Real.sqrt (Real.log (Real.log ((n : ℝ) + 16)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [lilModDevScale_def, Real.sqrt_div (Real.log_nonneg (one_lt_log_add_sixteen n).le)]
  rw [tendsto_congr' heq]; simpa using hsq.sqrt

private lemma bool_infinitePi_iid_cubic_cgf (p : Bool → ℝ) (hp0 : ∀ b, 0 ≤ p b)
    (hp1 : ∑ b, p b = 1) (f : Bool → ℝ) (hf_mean : ∑ b, p b * f b = 0) :
    let ν := bernoulliAlphabetMeasure p
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let X : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ f (ω k)
    let σSq : ℝ := ∑ b, p b * (f b) ^ 2
    IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ n, IdentDistrib (X n) (X 0) P P) ∧
    (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, (X 0 ω) ^ 2 ∂P = σSq) ∧
    (∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) P) ∧
    (∃ δ > 0, ∃ C ≥ 0, ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range n, X k ω)) P ∧
      |cgf (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) P t - (n : ℝ) * σSq * t ^ 2 / 2| ≤
        C * (n : ℝ) * |t| ^ 3) := by
  intro ν P X σSq
  have hν := isProbabilityMeasure_bernoulliAlphabetMeasure hp0 hp1
  have hP : IsProbabilityMeasure P := inferInstance
  have hf : Measurable f := measurable_of_finite f
  have hindep : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp (fun _ ↦ f) (fun _ ↦ hf)
  have hident : ∀ n, IdentDistrib (X n) (X 0) P P :=
    fun n ↦ (ν.identDistrib_eval_infinitePi n 0).comp hf
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [integral_eval_zero_infinitePi ν f, integral_bernoulliAlphabetMeasure hp0 hp1]
    simpa [smul_eq_mul] using hf_mean
  have hvar : ∫ ω, (X 0 ω) ^ 2 ∂P = σSq := by
    rw [integral_eval_zero_infinitePi ν (fun b ↦ (f b) ^ 2),
      integral_bernoulliAlphabetMeasure hp0 hp1]
  have hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) P :=
    ⟨1, zero_lt_one, integrable_exp_mul_abs_of_finite (μ := P)
      (Z := fun ω : ℕ → Bool ↦ ω 0) (measurable_pi_apply 0).aemeasurable f 1⟩
  obtain ⟨δ, hδ, C, hC, hquad⟩ :=
    exists_mgf_cgf_quadratic_error (hident 0).aemeasurable_fst hmean hexp
  refine ⟨hP, hindep, hident, hmean, hvar, hexp, δ, hδ, C, hC, fun n t ht ↦ ?_⟩
  have hsum_fn : (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) = ∑ k ∈ Finset.range n, X k := by ext ω; simp
  have hint_k : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (t * X k ω)) P := fun k _ ↦ by
    rw [← mgf_pos_iff, mgf_congr_of_identDistrib (X k) (X 0) (hident k) t]; exact (hquad t ht).2.1
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range n, X k ω)) P := by
    rw [← mgf_pos_iff, hsum_fn, hindep.mgf_sum₀ (fun k ↦ (hident k).aemeasurable_fst)]
    exact Finset.prod_pos fun k hk ↦ mgf_pos (hint_k k hk)
  have hcgf_sum : cgf (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) P t = (n : ℝ) * cgf (X 0) P t := by
    rw [cgf, hsum_fn, hindep.mgf_sum₀ (fun k ↦ (hident k).aemeasurable_fst),
      Finset.prod_congr rfl fun k _ ↦ mgf_congr_of_identDistrib (X k) (X 0) (hident k) t,
      Finset.prod_const, Finset.card_range, Real.log_pow, cgf]
  have hq0 := (hquad t ht).2.2
  rw [hvar] at hq0; refine ⟨hint_sum, ?_⟩
  rw [hcgf_sum, show (n : ℝ) * cgf (X 0) P t - (n : ℝ) * σSq * t ^ 2 / 2 =
      (n : ℝ) * (cgf (X 0) P t - σSq * t ^ 2 / 2) by ring, abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left hq0 (Nat.cast_nonneg n)).trans_eq (by ring)

/-- **Positive witness 2 (perturbed non-uniform Bernoulli partial sums at the LIL scale)**. -/
theorem nonuniform_bernoulli_perturbed_lil_witness :
    let p := nonuniformBoolWeights
    let ν := bernoulliAlphabetMeasure p
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let h := bernoulliEntropy p
    let ρ := bernoulliInfoVariance p
    let S : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (Real.log (p (ω k)) + h)
    (0 < ρ) ∧ (∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      P.real {ω | lilModDevScale n * Real.sqrt (ρ * (n : ℝ)) ≤ S n ω + 1} =
        Real.exp (-(lilModDevScale n) ^ 2 * (1 + ζ n) / 2)) := by
  intro p ν P h ρ S
  have hp0 : ∀ b : Bool, 0 < p b := by
    rintro (_ | _) <;> simp only [p, nonuniformBoolWeights_true, nonuniformBoolWeights_false] <;>
      norm_num
  have hp1 : ∑ b : Bool, p b = 1 := by
    rw [Fintype.sum_bool]; simp only [p, nonuniformBoolWeights_true, nonuniformBoolWeights_false]
    norm_num
  have hρ : 0 < ρ := (bernoulliInfoVariance_pos_iff hp0 hp1).mpr ⟨true, false, by
    simp only [p, nonuniformBoolWeights_true, nonuniformBoolWeights_false]; norm_num⟩
  let f : Bool → ℝ := fun b ↦ Real.log (p b) + h
  have hf_mean : ∑ b : Bool, p b * f b = 0 := by
    simp_rw [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul,
      h, bernoulliEntropy_def]; ring
  obtain ⟨hP, _, hident, _, _, _, δ, hδ, C, hC, hS_quad⟩ :=
    bool_infinitePi_iid_cubic_cgf p (fun b ↦ (hp0 b).le) hp1 f hf_mean
  have hvar_eq : ∑ b : Bool, p b * (f b) ^ 2 = ρ := by
    rw [show ρ = bernoulliInfoVariance p from rfl, bernoulliInfoVariance_eq_sum_sub_sq hp1]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [f, h]; ring
  have hS_meas : ∀ n, AEMeasurable (S n) P := fun n ↦
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst
  rw [hvar_eq] at hS_quad
  have hS_cgf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun ω ↦ Real.exp (t * S n ω)) P ∧
        (1 - ε) * (n : ℝ) * ρ * t ^ 2 / 2 -
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (S n) P t ∧ cgf (S n) P t ≤ (1 + ε) * (n : ℝ) * ρ * t ^ 2 / 2 +
          (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) := by
    intro ε hε
    refine ⟨δ, hδ, C, 0, 0, 0, 0, hC, le_rfl, le_rfl, le_rfl, le_rfl, fun n t ht ↦ ?_⟩
    obtain ⟨hint, habs⟩ := hS_quad n t ht; obtain ⟨hup, hlo⟩ := abs_sub_le_iff.mp habs
    have hq : 0 ≤ ε * ((n : ℝ) * ρ * t ^ 2 / 2) := by have hε0 := hε.1.le; positivity
    refine ⟨hint, by simp only [zero_mul, add_zero]; linarith,
      by simp only [zero_mul, add_zero]; linarith⟩
  have hS1_cgf := forall_eps_cgf_bounds_add (S := S) (R := fun _ _ ↦ (1 : ℝ))
    (fun _ ↦ aemeasurable_const) zero_le_one (fun _ ↦ ae_of_all _ fun _ ↦ by norm_num) hS_cgf
  refine ⟨hρ, exists_tendsto_zero_prob_ge_eq_exp_of_forall_eps_cgf_bounds
    (S := fun n ω ↦ S n ω + 1) (fun n ↦ (hS_meas n).add aemeasurable_const) hρ hS1_cgf
    tendsto_lilModDevScale_atTop tendsto_lilModDevScale_div_sqrt⟩

/-- **Negative / sharpness witness 1 (`σSq = 0` variance collapse)**. -/
theorem bounded_zero_variance_tail_zero_witness :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure nonuniformBoolWeights
    let S : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1
    (∀ (n : ℕ) (t : ℝ), cgf (S n) P t = t) ∧
    (∀ {σSq : ℝ}, 0 < σSq →
      (∀ᶠ n : ℕ in atTop,
        P.real {ω | lilModDevScale n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω} = 0) ∧
      ¬ (∀ᶠ n : ℕ in atTop,
        0 < P.real {ω | lilModDevScale n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}) ∧
      ¬ Tendsto (fun n : ℕ ↦ (1 / (lilModDevScale n) ^ 2) *
        Real.log (P.real {ω | lilModDevScale n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}))
        atTop (𝓝 (-(1 / 2 : ℝ)))) := by
  intro P S
  have hp0 : ∀ b : Bool, 0 ≤ nonuniformBoolWeights b := by
    rintro (_ | _) <;> simp only [nonuniformBoolWeights_true, nonuniformBoolWeights_false] <;>
      norm_num
  have hp1 : ∑ b : Bool, nonuniformBoolWeights b = 1 := by
    rw [Fintype.sum_bool]; simp only [nonuniformBoolWeights_true, nonuniformBoolWeights_false]
    norm_num
  have hν := isProbabilityMeasure_bernoulliAlphabetMeasure hp0 hp1
  have hP : IsProbabilityMeasure P := inferInstance
  refine ⟨fun n t ↦ by simp [S], fun {σSq} hvar ↦ ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop,
      P.real {ω | lilModDevScale n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω} = 0 := by
    have hprod := tendsto_lilModDevScale_atTop.atTop_mul_atTop₀
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hvar))
    filter_upwards [hprod.eventually_gt_atTop (1 : ℝ)] with n hn
    have hempty : {ω : ℕ → Bool | lilModDevScale n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, S]; exact hn
    rw [hempty, measureReal_empty]
  refine ⟨hev, fun hpos ↦ ?_, fun hlim ↦ ?_⟩
  · obtain ⟨n, h0, hp⟩ := (hev.and hpos).exists; linarith
  · have hlim0 : Tendsto (fun n : ℕ ↦ (1 / (lilModDevScale n) ^ 2) *
        Real.log (P.real {ω | lilModDevScale n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by simp only [hn, Real.log_zero, mul_zero])
    have heq := tendsto_nhds_unique hlim0 hlim; norm_num at heq

/-- **Negative / sharpness witness 2 (non-vanishing quadratic shift `c = 3 > 0`)**. -/
theorem rescaled_rademacher_wrong_variance_rate_witness :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let S : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (if ω k then (2 : ℝ) else -2)
    (∃ δ > 0, ∃ C ≥ 0, ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * S n ω)) P ∧
      (1 - (3 : ℝ)) * (n : ℝ) * (1 : ℝ) * t ^ 2 / 2 - C * (n : ℝ) * |t| ^ 3 ≤ cgf (S n) P t ∧
      cgf (S n) P t ≤ (1 + (3 : ℝ)) * (n : ℝ) * (1 : ℝ) * t ^ 2 / 2 + C * (n : ℝ) * |t| ^ 3) ∧
    Tendsto (fun n : ℕ ↦ (1 / (lilModDevScale n) ^ 2) *
      Real.log (P.real {ω | lilModDevScale n * Real.sqrt ((1 : ℝ) * (n : ℝ)) ≤ S n ω}))
      atTop (𝓝 (-(1 / 8 : ℝ))) ∧
    ¬ Tendsto (fun n : ℕ ↦ (1 / (lilModDevScale n) ^ 2) *
      Real.log (P.real {ω | lilModDevScale n * Real.sqrt ((1 : ℝ) * (n : ℝ)) ≤ S n ω}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  intro p P S
  have hp0 : ∀ b : Bool, 0 ≤ p b := fun _ ↦ by norm_num
  have hp1 : ∑ b : Bool, p b = 1 := by rw [Fintype.sum_bool]; norm_num
  let f : Bool → ℝ := fun b ↦ if b then 2 else -2
  have hf_mean : ∑ b : Bool, p b * f b = 0 := by rw [Fintype.sum_bool]; norm_num [f, p]
  have hf_var : ∑ b : Bool, p b * (f b) ^ 2 = 4 := by rw [Fintype.sum_bool]; norm_num [f, p]
  obtain ⟨hP, hindep, hident, hmean, hvar_eq, hexp, δ, hδ, C, hC, hcgf_quad⟩ :=
    bool_infinitePi_iid_cubic_cgf p hp0 hp1 f hf_mean
  have hvar4 : ∫ ω, ((fun k ω ↦ f (ω k)) 0 ω) ^ 2 ∂P = 4 := hvar_eq.trans hf_var
  have hcgf_eps3 : ∃ δ > 0, ∃ C ≥ 0, ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * S n ω)) P ∧
      (1 - (3 : ℝ)) * (n : ℝ) * (1 : ℝ) * t ^ 2 / 2 - C * (n : ℝ) * |t| ^ 3 ≤ cgf (S n) P t ∧
      cgf (S n) P t ≤ (1 + (3 : ℝ)) * (n : ℝ) * (1 : ℝ) * t ^ 2 / 2 +
        C * (n : ℝ) * |t| ^ 3 := by
    refine ⟨δ, hδ, C, hC, fun n t ht ↦ ?_⟩
    obtain ⟨hint, habs⟩ := hcgf_quad n t ht; rw [hf_var] at habs
    obtain ⟨hup, hlo⟩ := abs_sub_le_iff.mp habs
    have hq_nn : 0 ≤ (n : ℝ) * t ^ 2 / 2 := by positivity
    exact ⟨hint, by linarith, by linarith⟩
  let a' : ℕ → ℝ := fun n ↦ lilModDevScale n / 2
  have ha'_top := tendsto_lilModDevScale_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have ha'_sqrt : Tendsto (fun n : ℕ ↦ a' n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa [a', div_right_comm] using tendsto_lilModDevScale_div_sqrt.div_const 2
  have hmod := tendsto_inv_sq_mul_log_prob_ge_moderate hindep hident hmean
    (by rw [hvar4]; norm_num) hexp ha'_top ha'_sqrt
  have hset (n : ℕ) :
      {ω | lilModDevScale n * Real.sqrt ((1 : ℝ) * (n : ℝ)) ≤ S n ω} =
      {ω | a' n * Real.sqrt ((∫ ω', (f (ω' 0)) ^ 2 ∂P) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, f (ω k)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hvar4, one_mul]
    rw [show (4 : ℝ) * (n : ℝ) = (2 : ℝ) ^ 2 * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      show a' n * (2 * Real.sqrt (n : ℝ)) = lilModDevScale n * Real.sqrt (n : ℝ) by
        dsimp only [a']; ring]
  have hlim : Tendsto (fun n : ℕ ↦ (1 / (lilModDevScale n) ^ 2) *
      Real.log (P.real {ω | lilModDevScale n * Real.sqrt ((1 : ℝ) * (n : ℝ)) ≤ S n ω}))
      atTop (𝓝 (-(1 / 8 : ℝ))) := by
    have hscale := hmod.2.const_mul (1 / 4 : ℝ)
    rw [show (1 / 4 : ℝ) * (-(1 / 2 : ℝ)) = -(1 / 8 : ℝ) by ring] at hscale
    refine hscale.congr fun n ↦ ?_; rw [hset n]; dsimp only [a']; ring
  refine ⟨hcgf_eps3, hlim, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hbad; norm_num at heq
end Witnesses
end ProbabilityTheory
