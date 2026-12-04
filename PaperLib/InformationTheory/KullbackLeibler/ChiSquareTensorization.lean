module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Hellinger

/-!
# Data Processing, Product Tensorization, and Total-Variation Bounds for Pearson Chi-Squared

This module establishes data-processing monotonicity, measurable-equivalence invariance, binary and
$n$-fold i.i.d. product tensorization identities, exponential tensorization upper bounds, normalized
total-variation attenuation estimates, and finite-space point-mass formulas for the Pearson
$\chi^2$-divergence `InformationTheory.chiSqDiv`.

## Main declarations

* `InformationTheory.chiSqDiv_map_le`, `InformationTheory.chiSqDiv_map_measurableEquiv`:
  data-processing inequality under measurable maps and invariance under measurable equivalences.
* `InformationTheory.chiSqDiv_prod_add_one`, `InformationTheory.chiSqDiv_pi_const_add_one`,
  `InformationTheory.chiSqDiv_pi_const_le_exp_sub_one`: multiplicative tensorization of $1 + \chi^2$
  across binary and $n$-fold product probability measures and the resulting $\exp(n c) - 1$ bound.
* `InformationTheory.probTvDist_le_half_sqrt_chiSqDiv`,
  `InformationTheory.one_sub_probTvDist_ge_half_of_chiSqDiv_le_one`,
  `InformationTheory.one_sub_probTvDist_pi_const_ge_half`: Cauchy–Schwarz total-variation bounds and
  $n$-sample testing affinity lower bounds `1 / 2 ≤ 1 - probTvDist`.
* `InformationTheory.chiSqDiv_eq_ofReal_sum_of_fintype`,
  `InformationTheory.exists_bernoulliMeasure_chiSqDiv_pi_const_witness`: closed-form atomic
  summation formula on finite spaces and non-degenerate two-sample Bernoulli witness.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

section DataProcessingAndTensorization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Data-processing inequality for Pearson $\chi^2$-divergence under measurable maps. -/
theorem chiSqDiv_map_le (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    chiSqDiv (μ.map f) (ν.map f) ≤ chiSqDiv μ ν := by
  let _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hmap := hellingerIntegral_map_le (μ := μ) (ν := ν) (α := 2) one_lt_two hf
  rw [hellingerIntegral_two_eq_chiSqDiv_add_one,
    hellingerIntegral_two_eq_chiSqDiv_add_one] at hmap
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hmap

/-- Invariance of Pearson $\chi^2$-divergence under measurable equivalences. -/
theorem chiSqDiv_map_measurableEquiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    chiSqDiv (μ.map e) (ν.map e) = chiSqDiv μ ν := by
  refine le_antisymm (chiSqDiv_map_le μ ν e.measurable) ?_
  let _ : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
    chiSqDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- Multiplicative tensorization of $1 + \chi^2$ on binary product probability spaces. -/
theorem chiSqDiv_prod_add_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (μ' ν' : Measure β) [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    chiSqDiv (μ.prod μ') (ν.prod ν') + 1 = (chiSqDiv μ ν + 1) * (chiSqDiv μ' ν' + 1) := by
  rw [← hellingerIntegral_two_eq_chiSqDiv_add_one, ← hellingerIntegral_two_eq_chiSqDiv_add_one,
    ← hellingerIntegral_two_eq_chiSqDiv_add_one]
  exact hellingerIntegral_prod_of_one_lt one_lt_two
    (IsProbabilityMeasure.ne_zero μ) (IsProbabilityMeasure.ne_zero μ')

/-- Multiplicative tensorization of $1 + \chi^2$ for $n$-fold product probability measures. -/
theorem chiSqDiv_pi_const_add_one (n : ℕ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chiSqDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) + 1 =
      (chiSqDiv μ ν + 1) ^ n := by
  induction n with
  | zero =>
    have heq : (Measure.pi fun _ : Fin 0 ↦ μ) = Measure.pi fun _ : Fin 0 ↦ ν := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [heq, chiSqDiv_self, zero_add, pow_zero]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).map_eq
    have hν := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).map_eq
    rw [← chiSqDiv_map_measurableEquiv _ _ e, hμ, hν, chiSqDiv_prod_add_one, ih, pow_succ']

/-- Exponential $n$-sample tensorization bound for Pearson $\chi^2$-divergence. -/
theorem chiSqDiv_pi_const_le_exp_sub_one (n : ℕ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) (hχ : chiSqDiv μ ν ≤ ENNReal.ofReal c) :
    chiSqDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * c) - 1) := by
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp ?_
  rw [chiSqDiv_pi_const_add_one]
  have hc1 : ENNReal.ofReal c + 1 = ENNReal.ofReal (c + 1) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_add hc zero_le_one]
  have hexp_ge : 1 ≤ Real.exp ((n : ℝ) * c) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hc)
  have hrhs : ENNReal.ofReal (Real.exp ((n : ℝ) * c) - 1) + 1 =
      ENNReal.ofReal (Real.exp ((n : ℝ) * c)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hexp_ge) zero_le_one,
      sub_add_cancel]
  rw [hrhs]
  calc (chiSqDiv μ ν + 1) ^ n
      ≤ (ENNReal.ofReal c + 1) ^ n := pow_le_pow_left' (add_le_add_left hχ 1) n
    _ = ENNReal.ofReal ((c + 1) ^ n) := by rw [hc1, ENNReal.ofReal_pow (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * c)) := ENNReal.ofReal_le_ofReal <|
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp c) n).trans_eq
          (Real.exp_nat_mul c n).symm

/-- Cauchy–Schwarz bound on normalized total-variation distance via Pearson $\chi^2$-divergence. -/
theorem probTvDist_le_half_sqrt_chiSqDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ⊤) :
    probTvDist μ ν ≤ (1 / 2 : ℝ) * Real.sqrt (chiSqDiv μ ν).toReal := by
  have hsq : tvDist μ ν ^ 2 ≤ (chiSqDiv μ ν).toReal := by
    have hetv := ENNReal.toReal_mono hχ (etvDist_sq_le_chiSqDiv (μ := μ) (ν := ν))
    rwa [ENNReal.toReal_pow] at hetv
  rw [probTvDist_def]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_sq tvDist_nonneg ▸ Real.sqrt_le_sqrt hsq) (by norm_num)

/-- When $\chi^2(\mu \Vert \nu) \le 1$, the normalized total-variation distance is at most $1 / 2$
and the testing affinity `1 - probTvDist μ ν` is at least $1 / 2$. -/
theorem one_sub_probTvDist_ge_half_of_chiSqDiv_le_one (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≤ ENNReal.ofReal 1) :
    probTvDist μ ν ≤ 1 / 2 ∧ 1 / 2 ≤ 1 - probTvDist μ ν := by
  have hfin : chiSqDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hχ
  have htr : (chiSqDiv μ ν).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hχ
  have htv : probTvDist μ ν ≤ 1 / 2 := (probTvDist_le_half_sqrt_chiSqDiv μ ν hfin).trans <|
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htr) (by positivity)).trans_eq (by simp)
  exact ⟨htv, by linarith⟩

/-- Product-measure total-variation attenuation under bounded single-sample $\chi^2$-divergence. -/
theorem one_sub_probTvDist_pi_const_ge_half (n : ℕ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) (hχ : chiSqDiv μ ν ≤ ENNReal.ofReal c)
    (hnc : (n : ℝ) * c ≤ Real.log 2) :
    probTvDist (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≤ 1 / 2 ∧
      1 / 2 ≤ 1 - probTvDist (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) := by
  refine one_sub_probTvDist_ge_half_of_chiSqDiv_le_one _ _
    ((chiSqDiv_pi_const_le_exp_sub_one n μ ν hc hχ).trans (ENNReal.ofReal_le_ofReal ?_))
  linarith [(Real.exp_le_exp.mpr hnc).trans_eq (Real.exp_log zero_lt_two)]

end DataProcessingAndTensorization

section FiniteSpaceFormula

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Exact finite-space Pearson $\chi^2$-divergence formula for finite measures `μ` and `ν`. -/
theorem chiSqDiv_eq_ofReal_sum_of_fintype (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    chiSqDiv μ ν = ENNReal.ofReal (∑ x : α, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) := by
  have hac_meas : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ by
    rw [← lintegral_indicator_one hs, lintegral_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxs : x ∈ s
    · have hνx : ν {x} = 0 :=
        le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hxs)).trans_eq hνs) zero_le
      simp [Set.indicator_of_mem hxs, hac x hνx]
    · simp [Set.indicator_of_notMem hxs]
  rw [chiSqDiv_of_ac hac_meas, lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_ne (ν {x}) 0 with hν0 | hν0
  · simp [measureReal_def, hν0, hac x hν0]
  · have hνtop : ν {x} ≠ ⊤ := measure_ne_top ν {x}
    have hνpos : 0 < ν.real {x} := ENNReal.toReal_pos hν0 hνtop
    have hrn : (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hν0 hνtop,
        ← ofReal_measureReal (measure_ne_top μ {x}), ← ofReal_measureReal hνtop,
        ← ENNReal.ofReal_div_of_pos hνpos,
        ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hνpos.le)]
    rw [hrn, (ofReal_measureReal hνtop).symm, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp [hνpos.ne']

end FiniteSpaceFormula

section Witness

/-- Concrete non-degenerate witness on `Bool`: for `μ = Ber(3/4)` and `ν = Ber(1/2)`, the
single-sample Pearson $\chi^2$-divergence equals `1 / 4 > 0`, the two-sample product divergence
satisfies `chiSqDiv (μ^⊗2) (ν^⊗2) + 1 = (5 / 4) ^ 2`, and `1 / 2 ≤ 1 - probTvDist (μ^⊗2) (ν^⊗2)`.
-/
theorem exists_bernoulliMeasure_chiSqDiv_pi_const_witness :
    ∃ (μ ν : Measure Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      chiSqDiv μ ν = ENNReal.ofReal (1 / 4) ∧
      chiSqDiv (Measure.pi fun _ : Fin 2 ↦ μ) (Measure.pi fun _ : Fin 2 ↦ ν) + 1 =
        (ENNReal.ofReal (1 / 4) + 1) ^ 2 ∧
      1 / 2 ≤ 1 - probTvDist (Measure.pi fun _ : Fin 2 ↦ μ) (Measure.pi fun _ : Fin 2 ↦ ν) := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ := bernoulliMeasure true false p
  let ν := bernoulliMeasure true false q
  have hμt : μ.real {true} = 3 / 4 := by
    have h := bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) p
      (measurableSet_singleton true) rfl (by simp)
    norm_num [μ, p] at h ⊢
  have hμf : μ.real {false} = 1 / 4 := by
    have h := bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) p
      (measurableSet_singleton false) (by simp) rfl
    norm_num [μ, p] at h ⊢
  have hνt : ν.real {true} = 1 / 2 := by
    have h := bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) q
      (measurableSet_singleton true) rfl (by simp)
    norm_num [ν, q] at h ⊢
  have hνf : ν.real {false} = 1 / 2 := by
    have h := bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) q
      (measurableSet_singleton false) (by simp) rfl
    norm_num [ν, q] at h ⊢
  have hχ : chiSqDiv μ ν = ENNReal.ofReal (1 / 4) := by
    rw [chiSqDiv_eq_ofReal_sum_of_fintype μ ν (fun b hb ↦ by
      exfalso
      cases b
      · simp [measureReal_def, hb] at hνf
      · simp [measureReal_def, hb] at hνt)]
    rw [Fintype.sum_bool, hμt, hμf, hνt, hνf]
    norm_num
  have hlog2 : (2 : ℝ) * (1 / 4 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  refine ⟨μ, ν, inferInstance, inferInstance, hχ, ?_, ?_⟩
  · rw [chiSqDiv_pi_const_add_one 2 μ ν, hχ]
  · exact (one_sub_probTvDist_pi_const_ge_half 2 μ ν (by norm_num : (0 : ℝ) ≤ 1 / 4) hχ.le hlog2).2

end Witness

end InformationTheory
