module

public import PaperLib.Statistics.SurveySampling.CentralLimit
public import PaperLib.Statistics.SurveySampling.DesignCovariance

/-!
# Moments, Conditional Inclusion, and Quartic Bounds under Uniform Subset Sampling

Exact subset-inclusion probabilities, higher-order indicator moments, covariances, conditional
expectations given sampled units, and linear-form moment bounds for simple random sampling without
replacement (SRSWOR) under `ProbabilityTheory.uniformSubsetMeasure`:

1. **SRSWOR indicator and general subset inclusion** (`ProbabilityTheory.uniformSubsetIndicator`,
   `ProbabilityTheory.measureReal_subset_uniformSubsetMeasure`,
   `ProbabilityTheory.integral_prod_uniformSubsetIndicator`,
   `ProbabilityTheory.integral_prod_uniformSubsetIndicator_eq_descFactorial`):
   canonical real-valued membership indicators $Z_i(S) = \mathbf{1}_{i \in S}$, exact finite-subset
   inclusion probabilities $\binom{N - |T|}{m - |T|} / \binom{N}{m}$, and falling-factorial product
   expectations $\mathbb{E}[\prod_{i \in T} Z_i] = m^{(|T|)} / N^{(|T|)}$.
2. **Exact moments, covariances, and conditional expectations**:
   first- through fourth-order indicator expectations for distinct units, negative off-diagonal
   covariance $-(m / N)(1 - m / N) / (N - 1)$, diagonal variance $(m / N)(1 - m / N)$, and exact
   conditional expectations given one or two sampled elements.
3. **Linear forms and zero-sum fourth-moment bound**:
   identities $\sum_i v_i Z_i(S) = \sum_{i \in S} v_i$, expectation and variance of SRSWOR linear
   forms, exact zero-sum quartic moment expansion, and the universal fourth-moment bound
   $\mathbb{E}[(\sum_k v_k Z_k)^4] \le 14 (\sum_k v_k^2)^2$ whenever $\sum_k v_k = 0$.
4. **Non-vacuity witness** (`ProbabilityTheory.exists_uniformSubsetMeasure_fin4_moment_witness`):
   concrete `Fin 4`, $m = 2$ verification of pair inclusion $1 / 6$, covariance $-1 / 12$,
   conditional expectation $1 / 3$, exact fourth moment $16 / 3$, and the quartic bound on
   $v = (1, -1, 1, -1)$.

## Main declarations

* `ProbabilityTheory.uniformSubsetIndicator`, `ProbabilityTheory.uniformSubsetIndicator_def`,
  `ProbabilityTheory.uniformSubsetIndicator_apply`,
  `ProbabilityTheory.uniformSubsetIndicator_of_mem`,
  `ProbabilityTheory.uniformSubsetIndicator_of_notMem`,
  `ProbabilityTheory.uniformSubsetIndicator_zero_or_one`,
  `ProbabilityTheory.uniformSubsetIndicator_nonneg`,
  `ProbabilityTheory.uniformSubsetIndicator_le_one`,
  `ProbabilityTheory.uniformSubsetIndicator_sq`,
  `ProbabilityTheory.sum_uniformSubsetIndicator_eq_card`,
  `ProbabilityTheory.prod_uniformSubsetIndicator`.
* `ProbabilityTheory.measureReal_subset_uniformSubsetMeasure`,
  `ProbabilityTheory.integral_prod_uniformSubsetIndicator`,
  `ProbabilityTheory.integral_prod_uniformSubsetIndicator_eq_descFactorial`.
* `ProbabilityTheory.integral_uniformSubsetIndicator`,
  `ProbabilityTheory.integral_uniformSubsetIndicator_mul_ne`,
  `ProbabilityTheory.covariance_uniformSubsetIndicator_ne`,
  `ProbabilityTheory.covariance_uniformSubsetIndicator_self`,
  `ProbabilityTheory.integral_uniformSubsetIndicator_mul_three`,
  `ProbabilityTheory.integral_uniformSubsetIndicator_mul_four`.
* `ProbabilityTheory.condIntegral_prod_uniformSubsetIndicator`,
  `ProbabilityTheory.condIntegral_uniformSubsetIndicator_mem`,
  `ProbabilityTheory.condIntegral_uniformSubsetIndicator_mul_mem`,
  `ProbabilityTheory.condIntegral_uniformSubsetIndicator_mem_pair`,
  `ProbabilityTheory.condIntegral_uniformSubsetIndicator_mul_mem_pair`.
* `ProbabilityTheory.sum_mul_uniformSubsetIndicator_eq`,
  `ProbabilityTheory.integral_sum_mul_uniformSubsetIndicator`,
  `ProbabilityTheory.variance_sum_mul_uniformSubsetIndicator`,
  `ProbabilityTheory.integral_pow_four_sum_mul_uniformSubsetIndicator_eq`,
  `ProbabilityTheory.integral_pow_four_sum_mul_uniformSubsetIndicator_le_of_sum_eq_zero`,
  `ProbabilityTheory.exists_uniformSubsetMeasure_fin4_moment_witness`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. SRSWOR indicator and general subset inclusion -/

section IndicatorAndInclusion

/-- Real-valued membership indicator `1_{i ∈ S}` for a sampled finite subset `S : Finset U` and
unit `i : U`. -/
def uniformSubsetIndicator {U : Type*} (S : Finset U) (i : U) : ℝ := by
  classical exact if i ∈ S then 1 else 0

/-- Function-level unfolding of `ProbabilityTheory.uniformSubsetIndicator`. -/
theorem uniformSubsetIndicator_def {U : Type*} (S : Finset U) :
    uniformSubsetIndicator S = fun i ↦ by classical exact if i ∈ S then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.uniformSubsetIndicator` under any decidable
membership instance. -/
@[simp, grind =]
theorem uniformSubsetIndicator_apply {U : Type*} (S : Finset U) (i : U)
    [Decidable (i ∈ S)] :
    uniformSubsetIndicator S i = if i ∈ S then 1 else 0 := by
  classical
  rw [uniformSubsetIndicator_def]
  dsimp only
  split_ifs <;> rfl

/-- `ProbabilityTheory.uniformSubsetIndicator S i` equals `1` when `i ∈ S`. -/
theorem uniformSubsetIndicator_of_mem {U : Type*} {S : Finset U} {i : U} (hi : i ∈ S) :
    uniformSubsetIndicator S i = 1 := by
  classical
  rw [uniformSubsetIndicator_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- `ProbabilityTheory.uniformSubsetIndicator S i` equals `0` when `i ∉ S`. -/
theorem uniformSubsetIndicator_of_notMem {U : Type*} {S : Finset U} {i : U} (hi : i ∉ S) :
    uniformSubsetIndicator S i = 0 := by
  classical
  rw [uniformSubsetIndicator_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- Every SRSWOR indicator value is either `0` or `1`. -/
theorem uniformSubsetIndicator_zero_or_one {U : Type*} (S : Finset U) (i : U) :
    uniformSubsetIndicator S i = 0 ∨ uniformSubsetIndicator S i = 1 := by
  classical
  by_cases hi : i ∈ S
  · exact Or.inr (uniformSubsetIndicator_of_mem hi)
  · exact Or.inl (uniformSubsetIndicator_of_notMem hi)

/-- SRSWOR indicators are nonnegative. -/
theorem uniformSubsetIndicator_nonneg {U : Type*} (S : Finset U) (i : U) :
    0 ≤ uniformSubsetIndicator S i := by
  rcases uniformSubsetIndicator_zero_or_one S i with h | h
  · rw [h]
  · rw [h]; norm_num

/-- SRSWOR indicators are bounded above by `1`. -/
theorem uniformSubsetIndicator_le_one {U : Type*} (S : Finset U) (i : U) :
    uniformSubsetIndicator S i ≤ 1 := by
  rcases uniformSubsetIndicator_zero_or_one S i with h | h
  · rw [h]; norm_num
  · rw [h]

/-- Idempotence of SRSWOR indicators: `(uniformSubsetIndicator S i) ^ 2 = ...`. -/
theorem uniformSubsetIndicator_sq {U : Type*} (S : Finset U) (i : U) :
    uniformSubsetIndicator S i ^ 2 = uniformSubsetIndicator S i := by
  rcases uniformSubsetIndicator_zero_or_one S i with h | h <;> (rw [h]; norm_num)

/-- Summing `uniformSubsetIndicator S i` over the finite universe `U` gives `S.card`. -/
theorem sum_uniformSubsetIndicator_eq_card {U : Type*} [Fintype U] (S : Finset U) :
    ∑ i : U, uniformSubsetIndicator S i = (S.card : ℝ) := by
  classical
  have hsub : S = Finset.univ.filter (fun i : U ↦ i ∈ S) := by ext i; simp
  calc ∑ i : U, uniformSubsetIndicator S i
      = ∑ i : U, if i ∈ S then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [uniformSubsetIndicator_apply]
    _ = ∑ _i ∈ Finset.univ.filter (fun i : U ↦ i ∈ S), (1 : ℝ) := by rw [Finset.sum_filter]
    _ = (S.card : ℝ) := by rw [← hsub, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Product of `uniformSubsetIndicator S i` over `i ∈ T` equals `1` if `T ⊆ S` and `0`
otherwise. -/
theorem prod_uniformSubsetIndicator {U : Type*} (T S : Finset U) [Decidable (T ⊆ S)] :
    ∏ i ∈ T, uniformSubsetIndicator S i = if T ⊆ S then 1 else 0 := by
  classical
  by_cases hTS : T ⊆ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hTS h]
    exact Finset.prod_eq_one fun i hi ↦ uniformSubsetIndicator_of_mem (hTS hi)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTS]
    rw [Finset.not_subset] at hTS
    obtain ⟨i, hiT, hiS⟩ := hTS
    exact Finset.prod_eq_zero hiT (uniformSubsetIndicator_of_notMem hiS)

/-- **Subset inclusion probability under uniform `m`-subset sampling**: for `m ≤ Fintype.card U`
and any finite subset `T : Finset U`, `(uniformSubsetMeasure U m).real {S | T ⊆ S}` equals
`Nat.choose (N - T.card) (m - T.card) / Nat.choose N m` when `T.card ≤ m`, and `0` otherwise. -/
theorem measureReal_subset_uniformSubsetMeasure {U : Type*} [Fintype U] {m : ℕ}
    (T : Finset U) (hm : m ≤ Fintype.card U) :
    (uniformSubsetMeasure U m).real {S : Finset U | T ⊆ S} =
      if T.card ≤ m then
        (Nat.choose (Fintype.card U - T.card) (m - T.card) : ℝ) /
          (Nat.choose (Fintype.card U) m : ℝ)
      else 0 := by
  classical
  have hch_ne : ((Fintype.card U).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  have hset : {S : Finset U | T ⊆ S} =
      ((Finset.univ.filter (fun S : Finset U ↦ T ⊆ S) : Finset (Finset U)) :
        Set (Finset U)) := by
    ext S; simp
  have hinter : ((Finset.univ : Finset U).powersetCard m) ∩
      Finset.univ.filter (fun S : Finset U ↦ T ⊆ S) =
      ((Finset.univ : Finset U).powersetCard m).filter (T ⊆ ·) := by
    ext S; simp
  rw [uniformSubsetMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, Finset.card_powersetCard,
    Finset.card_univ]
  by_cases hTm : T.card ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hTm h]
    refine eq_div_of_mul_eq hch_ne ?_
    rw [div_mul_cancel₀ _ hch_ne,
      Finset.card_filter_powersetCard_subset T Finset.univ m (Finset.subset_univ T) hTm,
      Finset.card_univ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTm]
    have hemp : ((Finset.univ : Finset U).powersetCard m).filter (T ⊆ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hTS
      exact hTm ((Finset.card_le_card hTS).trans (Finset.mem_powersetCard.mp hS).2.le)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Product-indicator expectation identity**: for every `T : Finset U` and `m : ℕ`,
`∫ S, (∏ i ∈ T, uniformSubsetIndicator S i) ∂(uniformSubsetMeasure U m)` equals
`(uniformSubsetMeasure U m).real {S | T ⊆ S}`. -/
theorem integral_prod_uniformSubsetIndicator {U : Type*} [Fintype U] {m : ℕ} (T : Finset U) :
    ∫ S, (∏ i ∈ T, uniformSubsetIndicator S i) ∂(uniformSubsetMeasure U m) =
      (uniformSubsetMeasure U m).real {S : Finset U | T ⊆ S} := by
  classical
  have hfun : (fun S : Finset U ↦ ∏ i ∈ T, uniformSubsetIndicator S i) =
      {S : Finset U | T ⊆ S}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext S
    rw [prod_uniformSubsetIndicator]
    by_cases hTS : T ⊆ S <;> simp [Set.indicator, hTS]
  have hmeas : MeasurableSet {S : Finset U | T ⊆ S} := (Set.toFinite _).measurableSet
  rw [hfun, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]

private lemma choose_div_choose_eq_descFactorial_div (a b s : ℕ) :
    (a.choose s : ℝ) / (b.choose s : ℝ) =
      (Nat.descFactorial a s : ℝ) / (Nat.descFactorial b s : ℝ) := by
  have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos s).ne'
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hsf]

/-- **Falling-factorial formula for SRSWOR product indicators**: for `m ≤ Fintype.card U` and any
`T : Finset U`, `∫ S, (∏ i ∈ T, uniformSubsetIndicator S i) ∂(uniformSubsetMeasure U m)` equals
`m^{(T.card)} / N^{(T.card)}`. -/
theorem integral_prod_uniformSubsetIndicator_eq_descFactorial {U : Type*} [Fintype U] {m : ℕ}
    (hm : m ≤ Fintype.card U) (T : Finset U) :
    ∫ S, (∏ i ∈ T, uniformSubsetIndicator S i) ∂(uniformSubsetMeasure U m) =
      (Nat.descFactorial m T.card : ℝ) / (Nat.descFactorial (Fintype.card U) T.card : ℝ) := by
  rw [integral_prod_uniformSubsetIndicator, measureReal_subset_uniformSubsetMeasure T hm]
  by_cases hTm : T.card ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hTm h, ← choose_div_choose_eq_descFactorial_div]
    have hchN_ne : ((Fintype.card U).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
    have hchs_ne : ((Fintype.card U).choose T.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (T.card_le_univ)).ne'
    rw [div_eq_div_iff hchN_ne hchs_ne]
    exact_mod_cast (by
      have h := Nat.choose_mul (n := Fintype.card U) hTm
      linarith :
        (Fintype.card U - T.card).choose (m - T.card) * (Fintype.card U).choose T.card =
          m.choose T.card * (Fintype.card U).choose m)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTm,
      Nat.descFactorial_of_lt (lt_of_not_ge hTm), Nat.cast_zero, zero_div]

end IndicatorAndInclusion

/-! ### 2. Exact first- through fourth-order moments, covariances, and conditional moments -/

section MomentsAndConditional

private lemma cast_descFactorial_one (a : ℕ) :
    (Nat.descFactorial a 1 : ℝ) = (a : ℝ) := by
  simp

private lemma cast_descFactorial_two (a : ℕ) :
    (Nat.descFactorial a 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
  rcases a with _ | n
  · simp
  · simp [Nat.descFactorial_succ]; ring

/-- First-order SRSWOR indicator expectation (`1 ≤ m ≤ Fintype.card U`): `E[Z_i] = m / N`. -/
theorem integral_uniformSubsetIndicator {U : Type*} [Fintype U] {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card U) (i : U) :
    ∫ S, uniformSubsetIndicator S i ∂(uniformSubsetMeasure U m) =
      (m : ℝ) / (Fintype.card U : ℝ) := by
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S i) =
      fun S ↦ ∏ u ∈ ({i} : Finset U), uniformSubsetIndicator S u := by
    ext S; simp
  have hset : {S : Finset U | ({i} : Finset U) ⊆ S} = {S : Finset U | i ∈ S} := by
    ext S; simp
  rw [hprod, integral_prod_uniformSubsetIndicator, hset, ← inclusionProb_def]
  exact inclusionProb_uniformSubsetMeasure hm1 hmN i

private lemma integral_uniformSubsetIndicator_mul_ne_of_le {U : Type*} [Fintype U] {m : ℕ}
    (hmN : m ≤ Fintype.card U) {i j : U} (hij : i ≠ j) :
    ∫ S, uniformSubsetIndicator S i * uniformSubsetIndicator S j ∂(uniformSubsetMeasure U m) =
      ((m : ℝ) * ((m : ℝ) - 1)) /
        ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  classical
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S i * uniformSubsetIndicator S j) =
      fun S ↦ ∏ u ∈ ({i, j} : Finset U), uniformSubsetIndicator S u := by
    ext S; rw [Finset.prod_pair hij]
  rw [hprod, integral_prod_uniformSubsetIndicator_eq_descFactorial hmN {i, j},
    Finset.card_pair hij, cast_descFactorial_two, cast_descFactorial_two]

/-- Second-order mixed SRSWOR indicator expectation for distinct units `i ≠ j`
(`2 ≤ m ≤ Fintype.card U`): `E[Z_i Z_j] = m (m - 1) / (N (N - 1))`. -/
theorem integral_uniformSubsetIndicator_mul_ne {U : Type*} [Fintype U] {m : ℕ}
    (hm2 : 2 ≤ m) (hmN : m ≤ Fintype.card U) {i j : U} (hij : i ≠ j) :
    ∫ S, uniformSubsetIndicator S i * uniformSubsetIndicator S j ∂(uniformSubsetMeasure U m) =
      ((m : ℝ) * ((m : ℝ) - 1)) /
        ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  classical
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S i * uniformSubsetIndicator S j) =
      fun S ↦ ∏ u ∈ ({i, j} : Finset U), uniformSubsetIndicator S u := by
    ext S; rw [Finset.prod_pair hij]
  have hset : {S : Finset U | ({i, j} : Finset U) ⊆ S} = {S : Finset U | i ∈ S ∧ j ∈ S} := by
    ext S; simp [Finset.insert_subset_iff]
  rw [hprod, integral_prod_uniformSubsetIndicator, hset, ← secondOrderInclusionProb_apply]
  exact secondOrderInclusionProb_uniformSubsetMeasure_ne hm2 hmN hij

/-- **Off-diagonal SRSWOR indicator covariance**: for `2 ≤ Fintype.card U`,
`1 ≤ m ≤ Fintype.card U`, and `i ≠ j`, `cov[Z_i, Z_j] = - ((m / N) * (1 - m / N)) / (N - 1)`. -/
theorem covariance_uniformSubsetIndicator_ne {U : Type*} [Fintype U] {m : ℕ}
    (hU : 2 ≤ Fintype.card U) (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card U)
    {i j : U} (hij : i ≠ j) :
    cov[fun S : Finset U ↦ uniformSubsetIndicator S i,
        fun S : Finset U ↦ uniformSubsetIndicator S j; uniformSubsetMeasure U m] =
      -(((m : ℝ) / (Fintype.card U : ℝ)) * (1 - (m : ℝ) / (Fintype.card U : ℝ))) /
        ((Fintype.card U : ℝ) - 1) := by
  have : IsProbabilityMeasure (uniformSubsetMeasure U m) :=
    isProbabilityMeasure_uniformSubsetMeasure hmN
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  change (∫ S, uniformSubsetIndicator S i * uniformSubsetIndicator S j
      ∂(uniformSubsetMeasure U m)) -
    (∫ S, uniformSubsetIndicator S i ∂(uniformSubsetMeasure U m)) *
      (∫ S, uniformSubsetIndicator S j ∂(uniformSubsetMeasure U m)) = _
  rw [integral_uniformSubsetIndicator_mul_ne_of_le hmN hij,
    integral_uniformSubsetIndicator hm1 hmN i, integral_uniformSubsetIndicator hm1 hmN j]
  field_simp [hN_ne, hN1_ne]
  ring

/-- **Diagonal SRSWOR indicator variance**: for `1 ≤ m ≤ Fintype.card U` and any `i : U`,
`cov[Z_i, Z_i] = (m / N) * (1 - m / N)`. -/
theorem covariance_uniformSubsetIndicator_self {U : Type*} [Fintype U] {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card U) (i : U) :
    cov[fun S : Finset U ↦ uniformSubsetIndicator S i,
        fun S : Finset U ↦ uniformSubsetIndicator S i; uniformSubsetMeasure U m] =
      ((m : ℝ) / (Fintype.card U : ℝ)) * (1 - (m : ℝ) / (Fintype.card U : ℝ)) := by
  have : IsProbabilityMeasure (uniformSubsetMeasure U m) :=
    isProbabilityMeasure_uniformSubsetMeasure hmN
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  have hmul : (fun S : Finset U ↦ uniformSubsetIndicator S i * uniformSubsetIndicator S i) =
      fun S ↦ uniformSubsetIndicator S i := by
    ext S
    rw [← sq, uniformSubsetIndicator_sq]
  change (∫ S, uniformSubsetIndicator S i * uniformSubsetIndicator S i
      ∂(uniformSubsetMeasure U m)) -
    (∫ S, uniformSubsetIndicator S i ∂(uniformSubsetMeasure U m)) *
      (∫ S, uniformSubsetIndicator S i ∂(uniformSubsetMeasure U m)) = _
  rw [hmul, integral_uniformSubsetIndicator hm1 hmN i]
  ring

/-- Third-order mixed SRSWOR indicator expectation for pairwise distinct units `i, j, k`
(`3 ≤ m ≤ Fintype.card U`): `E[Z_i Z_j Z_k] = m (m - 1) (m - 2) / (N (N - 1) (N - 2))`. -/
theorem integral_uniformSubsetIndicator_mul_three {U : Type*} [Fintype U] {m : ℕ}
    (hm3 : 3 ≤ m) (hmN : m ≤ Fintype.card U) {i j k : U}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ S, uniformSubsetIndicator S i * uniformSubsetIndicator S j *
        uniformSubsetIndicator S k ∂(uniformSubsetMeasure U m) =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
        ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) * ((Fintype.card U : ℝ) - 2)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hN1 : 1 ≤ Fintype.card U := hm1.trans hmN
  have hN2 : 2 ≤ Fintype.card U := hm2.trans hmN
  have hi_not : i ∉ ({j, k} : Finset U) := by simp [hij, hik]
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S i * uniformSubsetIndicator S j *
        uniformSubsetIndicator S k) =
      fun S ↦ ∏ u ∈ ({i, j, k} : Finset U), uniformSubsetIndicator S u := by
    ext S
    rw [Finset.prod_insert hi_not, Finset.prod_pair hjk, mul_assoc]
  have hcard : ({i, j, k} : Finset U).card = 3 := by
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjk]
  have hdm : (Nat.descFactorial m 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm2, Nat.cast_sub hm1]
    norm_num; ring
  have hdN : (Nat.descFactorial (Fintype.card U) 3 : ℝ) =
      (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) * ((Fintype.card U : ℝ) - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN2, Nat.cast_sub hN1]
    norm_num; ring
  rw [hprod, integral_prod_uniformSubsetIndicator_eq_descFactorial hmN {i, j, k}, hcard, hdm, hdN]

/-- Fourth-order mixed SRSWOR indicator expectation for pairwise distinct units `i, j, k, l`
(`4 ≤ m ≤ Fintype.card U`):
`E[Z_i Z_j Z_k Z_l] = m (m - 1) (m - 2) (m - 3) / (N (N - 1) (N - 2) (N - 3))`. -/
theorem integral_uniformSubsetIndicator_mul_four {U : Type*} [Fintype U] {m : ℕ}
    (hm4 : 4 ≤ m) (hmN : m ≤ Fintype.card U) {i j k l : U}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∫ S, uniformSubsetIndicator S i * uniformSubsetIndicator S j *
        uniformSubsetIndicator S k * uniformSubsetIndicator S l ∂(uniformSubsetMeasure U m) =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) /
        ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) *
          ((Fintype.card U : ℝ) - 2) * ((Fintype.card U : ℝ) - 3)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hN1 : 1 ≤ Fintype.card U := hm1.trans hmN
  have hN2 : 2 ≤ Fintype.card U := hm2.trans hmN
  have hN3 : 3 ≤ Fintype.card U := hm3.trans hmN
  have hi_not : i ∉ ({j, k, l} : Finset U) := by simp [hij, hik, hil]
  have hj_not : j ∉ ({k, l} : Finset U) := by simp [hjk, hjl]
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S i * uniformSubsetIndicator S j *
        uniformSubsetIndicator S k * uniformSubsetIndicator S l) =
      fun S ↦ ∏ u ∈ ({i, j, k, l} : Finset U), uniformSubsetIndicator S u := by
    ext S
    rw [Finset.prod_insert hi_not, Finset.prod_insert hj_not, Finset.prod_pair hkl]
    ring
  have hcard : ({i, j, k, l} : Finset U).card = 4 := by
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not,
      Finset.card_pair hkl]
  have hdm : (Nat.descFactorial m 4 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hm3, Nat.cast_sub hm2, Nat.cast_sub hm1]
    norm_num; ring
  have hdN : (Nat.descFactorial (Fintype.card U) 4 : ℝ) =
      (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) *
        ((Fintype.card U : ℝ) - 2) * ((Fintype.card U : ℝ) - 3) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hN3, Nat.cast_sub hN2, Nat.cast_sub hN1]
    norm_num; ring
  rw [hprod, integral_prod_uniformSubsetIndicator_eq_descFactorial hmN {i, j, k, l}, hcard,
    hdm, hdN]

/-- **General conditional expectation given inclusion of a subset `T₀`**: for `m ≤ Fintype.card U`,
`T₀.card ≤ m`, and `Disjoint T₀ T₁`, the conditional expectation of `∏ i ∈ T₁, Z_i` given
`T₀ ⊆ S` equals `(m - T₀.card)^{(T₁.card)} / (N - T₀.card)^{(T₁.card)}`. -/
theorem condIntegral_prod_uniformSubsetIndicator {U : Type*} [Fintype U] {m : ℕ}
    (hm : m ≤ Fintype.card U) {T₀ T₁ : Finset U} (hdisj : Disjoint T₀ T₁)
    (hT₀ : T₀.card ≤ m) :
    ((uniformSubsetMeasure U m).real {S : Finset U | T₀ ⊆ S})⁻¹ *
        ∫ S in {S : Finset U | T₀ ⊆ S}, (∏ i ∈ T₁, uniformSubsetIndicator S i)
          ∂(uniformSubsetMeasure U m) =
      (Nat.descFactorial (m - T₀.card) T₁.card : ℝ) /
        (Nat.descFactorial (Fintype.card U - T₀.card) T₁.card : ℝ) := by
  classical
  have hmeas : MeasurableSet {S : Finset U | T₀ ⊆ S} := (Set.toFinite _).measurableSet
  have hind : {S : Finset U | T₀ ⊆ S}.indicator (fun S ↦ ∏ i ∈ T₁, uniformSubsetIndicator S i) =
      fun S ↦ ∏ i ∈ T₀ ∪ T₁, uniformSubsetIndicator S i := by
    ext S
    rw [Set.indicator_apply, prod_uniformSubsetIndicator, prod_uniformSubsetIndicator]
    by_cases h0 : T₀ ⊆ S <;> by_cases h1 : T₁ ⊆ S <;> simp [Finset.union_subset_iff, h0, h1]
  rw [← integral_indicator hmeas, hind, integral_prod_uniformSubsetIndicator,
    measureReal_subset_uniformSubsetMeasure T₀ hm,
    measureReal_subset_uniformSubsetMeasure (T₀ ∪ T₁) hm,
    ite_eq_left_iff.mpr fun h ↦ absurd hT₀ h, Finset.card_union_of_disjoint hdisj]
  have hch_den_pos : 0 < (Fintype.card U - T₀.card).choose (m - T₀.card) :=
    Nat.choose_pos (Nat.sub_le_sub_right hm T₀.card)
  have hch_den_ne : ((Fintype.card U - T₀.card).choose (m - T₀.card) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hch_den_pos.ne'
  have hchN_ne : ((Fintype.card U).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  by_cases hsum : T₀.card + T₁.card ≤ m
  · have hT₁_le : T₁.card ≤ m - T₀.card := by omega
    have hT₁_le_N : T₁.card ≤ Fintype.card U - T₀.card := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
    have hsub_eq_N : Fintype.card U - (T₀.card + T₁.card) =
        (Fintype.card U - T₀.card) - T₁.card := by omega
    have hsub_eq_m : m - (T₀.card + T₁.card) = (m - T₀.card) - T₁.card := by omega
    rw [hsub_eq_N, hsub_eq_m, inv_div]
    have hmul_div :
        ((Fintype.card U).choose m : ℝ) /
            ((Fintype.card U - T₀.card).choose (m - T₀.card) : ℝ) *
          (((Fintype.card U - T₀.card - T₁.card).choose (m - T₀.card - T₁.card) : ℝ) /
            ((Fintype.card U).choose m : ℝ)) =
        ((Fintype.card U - T₀.card - T₁.card).choose (m - T₀.card - T₁.card) : ℝ) /
          ((Fintype.card U - T₀.card).choose (m - T₀.card) : ℝ) := by
      field_simp [hch_den_ne, hchN_ne]
    rw [hmul_div, ← choose_div_choose_eq_descFactorial_div]
    have hchT₁_ne : ((Fintype.card U - T₀.card).choose T₁.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hT₁_le_N).ne'
    rw [div_eq_div_iff hch_den_ne hchT₁_ne]
    exact_mod_cast (by
      have h := Nat.choose_mul (n := Fintype.card U - T₀.card) hT₁_le
      linarith :
        (Fintype.card U - T₀.card - T₁.card).choose (m - T₀.card - T₁.card) *
            (Fintype.card U - T₀.card).choose T₁.card =
          (m - T₀.card).choose T₁.card * (Fintype.card U - T₀.card).choose (m - T₀.card))
  · have hlt : m - T₀.card < T₁.card := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum, mul_zero, Nat.descFactorial_of_lt hlt,
      Nat.cast_zero, zero_div]

/-- Conditional expectation `E[Z_k | j ∈ S] = (m - 1) / (N - 1)` for `k ≠ j` and
`1 ≤ m ≤ Fintype.card U`. -/
theorem condIntegral_uniformSubsetIndicator_mem {U : Type*} [Fintype U] {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card U) {j k : U} (hkj : k ≠ j) :
    ((uniformSubsetMeasure U m).real {S : Finset U | j ∈ S})⁻¹ *
        ∫ S in {S : Finset U | j ∈ S}, uniformSubsetIndicator S k ∂(uniformSubsetMeasure U m) =
      ((m : ℝ) - 1) / ((Fintype.card U : ℝ) - 1) := by
  have hN1 : 1 ≤ Fintype.card U := hm1.trans hmN
  have hset : {S : Finset U | j ∈ S} = {S : Finset U | ({j} : Finset U) ⊆ S} := by
    ext S; simp
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S k) =
      fun S ↦ ∏ u ∈ ({k} : Finset U), uniformSubsetIndicator S u := by
    ext S; simp
  have hdisj : Disjoint ({j} : Finset U) ({k} : Finset U) :=
    Finset.disjoint_singleton.mpr hkj.symm
  rw [hset, hprod, condIntegral_prod_uniformSubsetIndicator hmN hdisj (by simpa using hm1),
    Finset.card_singleton, Finset.card_singleton, cast_descFactorial_one, cast_descFactorial_one,
    Nat.cast_sub hm1, Nat.cast_sub hN1, Nat.cast_one]

/-- Conditional second-order expectation `E[Z_k Z_l | j ∈ S] = (m - 1)(m - 2) / ((N - 1)(N - 2))`
for pairwise distinct `j, k, l` and `1 ≤ m ≤ Fintype.card U`. -/
theorem condIntegral_uniformSubsetIndicator_mul_mem {U : Type*} [Fintype U] {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card U) {j k l : U}
    (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l) :
    ((uniformSubsetMeasure U m).real {S : Finset U | j ∈ S})⁻¹ *
        ∫ S in {S : Finset U | j ∈ S}, uniformSubsetIndicator S k * uniformSubsetIndicator S l
          ∂(uniformSubsetMeasure U m) =
      (((m : ℝ) - 1) * ((m : ℝ) - 2)) /
        (((Fintype.card U : ℝ) - 1) * ((Fintype.card U : ℝ) - 2)) := by
  classical
  have hN1 : 1 ≤ Fintype.card U := hm1.trans hmN
  have hset : {S : Finset U | j ∈ S} = {S : Finset U | ({j} : Finset U) ⊆ S} := by
    ext S; simp
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S k * uniformSubsetIndicator S l) =
      fun S ↦ ∏ u ∈ ({k, l} : Finset U), uniformSubsetIndicator S u := by
    ext S; rw [Finset.prod_pair hkl]
  have hdisj : Disjoint ({j} : Finset U) ({k, l} : Finset U) := by
    rw [Finset.disjoint_singleton_left]; simp [hkj.symm, hlj.symm]
  rw [hset, hprod, condIntegral_prod_uniformSubsetIndicator hmN hdisj (by simpa using hm1),
    Finset.card_singleton, Finset.card_pair hkl, cast_descFactorial_two, cast_descFactorial_two,
    Nat.cast_sub hm1, Nat.cast_sub hN1, Nat.cast_one]
  ring

/-- Conditional expectation `E[Z_k | i ∈ S ∧ j ∈ S] = (m - 2) / (N - 2)` for pairwise distinct
`i, j, k` and `2 ≤ m ≤ Fintype.card U`. -/
theorem condIntegral_uniformSubsetIndicator_mem_pair {U : Type*} [Fintype U] {m : ℕ}
    (hm2 : 2 ≤ m) (hmN : m ≤ Fintype.card U) {i j k : U}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((uniformSubsetMeasure U m).real {S : Finset U | i ∈ S ∧ j ∈ S})⁻¹ *
        ∫ S in {S : Finset U | i ∈ S ∧ j ∈ S}, uniformSubsetIndicator S k
          ∂(uniformSubsetMeasure U m) =
      ((m : ℝ) - 2) / ((Fintype.card U : ℝ) - 2) := by
  classical
  have hN2 : 2 ≤ Fintype.card U := hm2.trans hmN
  have hset : {S : Finset U | i ∈ S ∧ j ∈ S} = {S : Finset U | ({i, j} : Finset U) ⊆ S} := by
    ext S; simp [Finset.insert_subset_iff]
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S k) =
      fun S ↦ ∏ u ∈ ({k} : Finset U), uniformSubsetIndicator S u := by
    ext S; simp
  have hdisj : Disjoint ({i, j} : Finset U) ({k} : Finset U) := by
    rw [Finset.disjoint_singleton_right]; simp [hik.symm, hjk.symm]
  rw [hset, hprod,
    condIntegral_prod_uniformSubsetIndicator hmN hdisj (by rw [Finset.card_pair hij]; exact hm2),
    Finset.card_pair hij, Finset.card_singleton, cast_descFactorial_one, cast_descFactorial_one,
    Nat.cast_sub hm2, Nat.cast_sub hN2]
  norm_num

/-- Conditional second-order expectation
`E[Z_k Z_l | i ∈ S ∧ j ∈ S] = (m - 2)(m - 3) / ((N - 2)(N - 3))` for pairwise distinct
`i, j, k, l` and `2 ≤ m ≤ Fintype.card U`. -/
theorem condIntegral_uniformSubsetIndicator_mul_mem_pair {U : Type*} [Fintype U] {m : ℕ}
    (hm2 : 2 ≤ m) (hmN : m ≤ Fintype.card U) {i j k l : U}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ((uniformSubsetMeasure U m).real {S : Finset U | i ∈ S ∧ j ∈ S})⁻¹ *
        ∫ S in {S : Finset U | i ∈ S ∧ j ∈ S},
          uniformSubsetIndicator S k * uniformSubsetIndicator S l ∂(uniformSubsetMeasure U m) =
      (((m : ℝ) - 2) * ((m : ℝ) - 3)) /
        (((Fintype.card U : ℝ) - 2) * ((Fintype.card U : ℝ) - 3)) := by
  classical
  have hN2 : 2 ≤ Fintype.card U := hm2.trans hmN
  have hset : {S : Finset U | i ∈ S ∧ j ∈ S} = {S : Finset U | ({i, j} : Finset U) ⊆ S} := by
    ext S; simp [Finset.insert_subset_iff]
  have hprod : (fun S : Finset U ↦ uniformSubsetIndicator S k * uniformSubsetIndicator S l) =
      fun S ↦ ∏ u ∈ ({k, l} : Finset U), uniformSubsetIndicator S u := by
    ext S; rw [Finset.prod_pair hkl]
  have hdisj : Disjoint ({i, j} : Finset U) ({k, l} : Finset U) := by
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp [hik, hil, hjk, hjl]
  rw [hset, hprod,
    condIntegral_prod_uniformSubsetIndicator hmN hdisj (by rw [Finset.card_pair hij]; exact hm2),
    Finset.card_pair hij, Finset.card_pair hkl, cast_descFactorial_two, cast_descFactorial_two,
    Nat.cast_sub hm2, Nat.cast_sub hN2]
  norm_num; ring

end MomentsAndConditional

/-! ### 3. SRSWOR linear forms and zero-sum fourth-moment bound -/

section LinearFormsAndFourthMoment

/-- Equivalence between indicator-weighted universe sum and subset sum:
`∑ i : U, v i * uniformSubsetIndicator S i = ∑ i ∈ S, v i`. -/
theorem sum_mul_uniformSubsetIndicator_eq {U : Type*} [Fintype U] (S : Finset U) (v : U → ℝ) :
    ∑ i : U, v i * uniformSubsetIndicator S i = ∑ i ∈ S, v i := by
  classical
  have hsub : S = Finset.univ.filter (fun i : U ↦ i ∈ S) := by ext i; simp
  calc ∑ i : U, v i * uniformSubsetIndicator S i
      = ∑ i : U, if i ∈ S then v i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [uniformSubsetIndicator_apply]
          split_ifs <;> ring
    _ = ∑ i ∈ S, v i := by rw [← Finset.sum_filter, ← hsub]

/-- Expectation of an SRSWOR linear form (`1 ≤ m ≤ Fintype.card U`):
`E[∑ i, v_i Z_i] = (m / N) * ∑ i, v_i`. -/
theorem integral_sum_mul_uniformSubsetIndicator {U : Type*} [Fintype U] {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card U) (v : U → ℝ) :
    ∫ S, (∑ i : U, v i * uniformSubsetIndicator S i) ∂(uniformSubsetMeasure U m) =
      ((m : ℝ) / (Fintype.card U : ℝ)) * ∑ i : U, v i := by
  simp_rw [sum_mul_uniformSubsetIndicator_eq]
  exact integral_sum_uniformSubsetMeasure hm1 hmN v

/-- Variance of an SRSWOR linear form (`2 ≤ Fintype.card U`, `1 ≤ m ≤ Fintype.card U`):
`Var[∑ i, v_i Z_i] = (m (N - m) / (N (N - 1))) * ∑ i, (v_i - N⁻¹ ∑ j, v_j) ^ 2`. -/
theorem variance_sum_mul_uniformSubsetIndicator {U : Type*} [Fintype U] {m : ℕ}
    (hU : 2 ≤ Fintype.card U) (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card U) (v : U → ℝ) :
    Var[fun S : Finset U ↦ ∑ i : U, v i * uniformSubsetIndicator S i;
        uniformSubsetMeasure U m] =
      ((m : ℝ) * ((Fintype.card U : ℝ) - m) /
          ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1))) *
        ∑ i : U, (v i - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, v j) ^ 2 := by
  simp_rw [sum_mul_uniformSubsetIndicator_eq]
  exact variance_sum_uniformSubsetMeasure hU hm1 hmN v

private lemma mul_four_uniformSubsetIndicator {U : Type*} [DecidableEq U]
    (S : Finset U) (a b c d : U) :
    uniformSubsetIndicator S a * uniformSubsetIndicator S b *
        uniformSubsetIndicator S c * uniformSubsetIndicator S d =
      ∏ u ∈ ({a, b, c, d} : Finset U), uniformSubsetIndicator S u := by
  classical
  rw [prod_uniformSubsetIndicator]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;>
    simp [uniformSubsetIndicator_apply, Finset.insert_subset_iff, ha, hb, hc, hd]

private lemma sum_erase_eq_neg {U : Type*} [Fintype U] [DecidableEq U] {v : U → ℝ}
    (hv : ∑ k : U, v k = 0) (a : U) :
    ∑ k ∈ Finset.univ.erase a, v k = -v a := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), hv, zero_sub]

private lemma sum_erase_erase_eq_neg {U : Type*} [Fintype U] [DecidableEq U] {v : U → ℝ}
    (hv : ∑ k : U, v k = 0) {a b : U} (hb : b ∈ Finset.univ.erase a) :
    ∑ k ∈ (Finset.univ.erase a).erase b, v k = -(v a + v b) := by
  rw [Finset.sum_erase_eq_sub hb, sum_erase_eq_neg hv a]; ring

private lemma sum_erase_erase_erase_eq_neg {U : Type*} [Fintype U] [DecidableEq U] {v : U → ℝ}
    (hv : ∑ k : U, v k = 0) {a b c : U} (hb : b ∈ Finset.univ.erase a)
    (hc : c ∈ (Finset.univ.erase a).erase b) :
    ∑ k ∈ ((Finset.univ.erase a).erase b).erase c, v k = -(v a + v b + v c) := by
  rw [Finset.sum_erase_eq_sub hc, sum_erase_erase_eq_neg hv hb]; ring

private lemma sum_erase_pow {U : Type*} [Fintype U] [DecidableEq U] (v : U → ℝ) (n : ℕ) (a : U) :
    ∑ k ∈ Finset.univ.erase a, v k ^ n = (∑ k : U, v k ^ n) - v a ^ n :=
  Finset.sum_erase_eq_sub (Finset.mem_univ a)

private lemma sum_erase_erase_pow {U : Type*} [Fintype U] [DecidableEq U] (v : U → ℝ) (n : ℕ)
    {a b : U} (hb : b ∈ Finset.univ.erase a) :
    ∑ k ∈ (Finset.univ.erase a).erase b, v k ^ n =
      (∑ k : U, v k ^ n) - v a ^ n - v b ^ n := by
  rw [Finset.sum_erase_eq_sub hb, sum_erase_pow]

private lemma card_pair_insert_self_left {U : Type*} [DecidableEq U] (a b : U) :
    ({a, b, a} : Finset U).card = ({a, b} : Finset U).card := by
  congr 1; ext x; simp [or_comm]

private lemma card_triple_insert_mem {U : Type*} [DecidableEq U] {a b c d : U}
    (hd : d = a ∨ d = b ∨ d = c) :
    ({a, b, c, d} : Finset U).card = ({a, b, c} : Finset U).card := by
  congr 1; ext x
  rcases hd with rfl | rfl | rfl <;> simp [or_comm, or_left_comm]

private lemma sum_d_one {U : Type*} [Fintype U] [DecidableEq U] {v : U → ℝ}
    (hv : ∑ k : U, v k = 0) (p : ℕ → ℝ) (a : U) :
    ∑ d : U, v d * p ({a, d} : Finset U).card = v a * (p 1 - p 2) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have h1 : ({a, a} : Finset U).card = 1 := by simp
  have h2 : ∀ d ∈ Finset.univ.erase a, ({a, d} : Finset U).card = 2 := fun d hd ↦
    Finset.card_pair (Finset.ne_of_mem_erase hd).symm
  rw [h1, Finset.sum_congr rfl fun d hd ↦ by rw [h2 d hd], ← Finset.sum_mul, sum_erase_eq_neg hv]
  ring

private lemma sum_d_two {U : Type*} [Fintype U] [DecidableEq U] {v : U → ℝ}
    (hv : ∑ k : U, v k = 0) (p : ℕ → ℝ) {x y : U} (hy : y ∈ Finset.univ.erase x) :
    ∑ d : U, v d * p ({x, y, d} : Finset U).card = (v x + v y) * (p 2 - p 3) := by
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hy]
  have hxx : ({x, y, x} : Finset U).card = 2 := by
    rw [card_pair_insert_self_left, Finset.card_pair hxy]
  have hxy_card : ({x, y, y} : Finset U).card = 2 := by
    have : ({x, y, y} : Finset U) = {x, y} := by ext z; simp
    rw [this, Finset.card_pair hxy]
  have h3 : ∀ d ∈ (Finset.univ.erase x).erase y, ({x, y, d} : Finset U).card = 3 := fun d hd ↦ by
    have hdy : d ≠ y := Finset.ne_of_mem_erase hd
    have hdx : d ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
    have hx_not : x ∉ ({y, d} : Finset U) := by simp [hxy, hdx.symm]
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_pair hdy.symm]
  rw [hxx, hxy_card, Finset.sum_congr rfl fun d hd ↦ by rw [h3 d hd], ← Finset.sum_mul,
    sum_erase_erase_eq_neg hv hy]
  ring

private lemma sum_d_three {U : Type*} [Fintype U] [DecidableEq U] {v : U → ℝ}
    (hv : ∑ k : U, v k = 0) (p : ℕ → ℝ) {a b c : U}
    (hb : b ∈ Finset.univ.erase a) (hc : c ∈ (Finset.univ.erase a).erase b) :
    ∑ d : U, v d * p ({a, b, c, d} : Finset U).card =
      (v a + v b + v c) * (p 3 - p 4) := by
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have h3_abc : ({a, b, c} : Finset U).card = 3 := by
    have ha_not : a ∉ ({b, c} : Finset U) := by simp [hab, hca.symm]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hcb.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb,
    ← Finset.add_sum_erase _ _ hc]
  have ha : ({a, b, c, a} : Finset U).card = 3 :=
    (card_triple_insert_mem (Or.inl rfl)).trans h3_abc
  have hbc : ({a, b, c, b} : Finset U).card = 3 :=
    (card_triple_insert_mem (Or.inr (Or.inl rfl))).trans h3_abc
  have hcc : ({a, b, c, c} : Finset U).card = 3 :=
    (card_triple_insert_mem (Or.inr (Or.inr rfl))).trans h3_abc
  have h4 : ∀ d ∈ ((Finset.univ.erase a).erase b).erase c,
      ({a, b, c, d} : Finset U).card = 4 := fun d hd ↦ by
    have hdc : d ≠ c := Finset.ne_of_mem_erase hd
    have hdb : d ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
    have hda : d ≠ a :=
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
    have ha_not : a ∉ ({b, c, d} : Finset U) := by simp [hab, hca.symm, hda.symm]
    have hb_not : b ∉ ({c, d} : Finset U) := by simp [hcb.symm, hdb.symm]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
      Finset.card_pair hdc.symm]
  rw [ha, hbc, hcc, Finset.sum_congr rfl fun d hd ↦ by rw [h4 d hd], ← Finset.sum_mul,
    sum_erase_erase_erase_eq_neg hv hb hc]
  ring

private lemma quad_exchangeable_sum_eq {U : Type*} [Fintype U] [DecidableEq U]
    {v : U → ℝ} (hv : ∑ k : U, v k = 0) (p : ℕ → ℝ) :
    ∑ a : U, ∑ b : U, ∑ c : U, ∑ d : U,
        v a * v b * v c * v d * p ({a, b, c, d} : Finset U).card =
      p 1 * (∑ k : U, v k ^ 4) +
        p 2 * (3 * (∑ k : U, v k ^ 2) ^ 2 - 7 * ∑ k : U, v k ^ 4) +
        p 3 * (12 * ∑ k : U, v k ^ 4 - 6 * (∑ k : U, v k ^ 2) ^ 2) +
        p 4 * (3 * (∑ k : U, v k ^ 2) ^ 2 - 6 * ∑ k : U, v k ^ 4) := by
  set S2 : ℝ := ∑ k : U, v k ^ 2
  set S3 : ℝ := ∑ k : U, v k ^ 3
  set S4 : ℝ := ∑ k : U, v k ^ 4
  have hinner_b_eq : ∀ a : U,
      ∑ c : U, ∑ d : U, v a * v a * v c * v d * p ({a, a, c, d} : Finset U).card =
        v a ^ 4 * (p 1 - p 2) + (v a ^ 2 * S2 - 2 * v a ^ 4) * (p 2 - p 3) := fun a ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hca : ∑ d : U, v a * v a * v a * v d * p ({a, a, a, d} : Finset U).card =
        v a ^ 4 * (p 1 - p 2) := by
      have hcard : ∀ d : U, ({a, a, a, d} : Finset U).card = ({a, d} : Finset U).card :=
        fun d ↦ by congr 1; ext x; simp
      simp_rw [hcard, mul_assoc (v a * v a * v a), ← Finset.mul_sum, sum_d_one hv]
      ring
    have hc_ne : ∑ c ∈ Finset.univ.erase a,
        ∑ d : U, v a * v a * v c * v d * p ({a, a, c, d} : Finset U).card =
        (v a ^ 2 * S2 - 2 * v a ^ 4) * (p 2 - p 3) := by
      have hterm : ∀ c ∈ Finset.univ.erase a,
          ∑ d : U, v a * v a * v c * v d * p ({a, a, c, d} : Finset U).card =
            (v a ^ 3 * v c + v a ^ 2 * v c ^ 2) * (p 2 - p 3) := fun c hc ↦ by
        have hcard : ∀ d : U, ({a, a, c, d} : Finset U).card = ({a, c, d} : Finset U).card :=
          fun d ↦ by congr 1; ext x; simp
        simp_rw [hcard, mul_assoc (v a * v a * v c), ← Finset.mul_sum, sum_d_two hv p hc]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_erase_eq_neg hv]
      have hpow2 : ∑ c ∈ Finset.univ.erase a, v c ^ 2 = S2 - v a ^ 2 := by
        simp [S2]
      rw [hpow2]; ring
    rw [hca, hc_ne]
  have hinner_b_ne : ∀ a : U, ∑ b ∈ Finset.univ.erase a,
      ∑ c : U, ∑ d : U, v a * v b * v c * v d * p ({a, b, c, d} : Finset U).card =
        (2 * v a ^ 2 * S2 + v a * S3 - 4 * v a ^ 4) * (p 2 - p 3) +
          (-3 * v a ^ 2 * S2 - 2 * v a * S3 + 6 * v a ^ 4) * (p 3 - p 4) := fun a ↦ by
    have hbc : ∀ b ∈ Finset.univ.erase a,
        ∑ c : U, ∑ d : U, v a * v b * v c * v d * p ({a, b, c, d} : Finset U).card =
          (v a ^ 3 * v b + 2 * v a ^ 2 * v b ^ 2 + v a * v b ^ 3) * (p 2 - p 3) +
            (v a * v b * (S2 - 2 * v a ^ 2 - 2 * v a * v b - 2 * v b ^ 2)) * (p 3 - p 4) :=
        fun b hb ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb]
      have hca : ∑ d : U, v a * v b * v a * v d * p ({a, b, a, d} : Finset U).card =
          (v a ^ 3 * v b + v a ^ 2 * v b ^ 2) * (p 2 - p 3) := by
        have hcard : ∀ d : U, ({a, b, a, d} : Finset U).card = ({a, b, d} : Finset U).card :=
          fun d ↦ by congr 1; ext x; simp [or_comm, or_left_comm]
        simp_rw [hcard, mul_assoc (v a * v b * v a), ← Finset.mul_sum, sum_d_two hv p hb]
        ring
      have hcb : ∑ d : U, v a * v b * v b * v d * p ({a, b, b, d} : Finset U).card =
          (v a ^ 2 * v b ^ 2 + v a * v b ^ 3) * (p 2 - p 3) := by
        have hcard : ∀ d : U, ({a, b, b, d} : Finset U).card = ({a, b, d} : Finset U).card :=
          fun d ↦ by congr 1; ext x; simp
        simp_rw [hcard, mul_assoc (v a * v b * v b), ← Finset.mul_sum, sum_d_two hv p hb]
        ring
      have hcc : ∑ c ∈ (Finset.univ.erase a).erase b,
          ∑ d : U, v a * v b * v c * v d * p ({a, b, c, d} : Finset U).card =
          (v a * v b * (S2 - 2 * v a ^ 2 - 2 * v a * v b - 2 * v b ^ 2)) * (p 3 - p 4) := by
        have hterm : ∀ c ∈ (Finset.univ.erase a).erase b,
            ∑ d : U, v a * v b * v c * v d * p ({a, b, c, d} : Finset U).card =
              (v a * v b * (p 3 - p 4)) * ((v a + v b) * v c + v c ^ 2) := fun c hc ↦ by
          simp_rw [mul_assoc (v a * v b * v c), ← Finset.mul_sum, sum_d_three hv p hb hc]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, sum_erase_erase_eq_neg hv hb]
        have hpow2 : ∑ c ∈ (Finset.univ.erase a).erase b, v c ^ 2 =
            S2 - v a ^ 2 - v b ^ 2 := by
          simp [S2, sum_erase_erase_pow _ _ hb]
        rw [hpow2]; ring
      rw [hca, hcb, hcc]; ring
    rw [Finset.sum_congr rfl hbc, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have h1 : ∑ b ∈ Finset.univ.erase a,
        (v a ^ 3 * v b + 2 * v a ^ 2 * v b ^ 2 + v a * v b ^ 3) =
        2 * v a ^ 2 * S2 + v a * S3 - 4 * v a ^ 4 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_erase_eq_neg hv]
      have hp2 : ∑ b ∈ Finset.univ.erase a, v b ^ 2 = S2 - v a ^ 2 := by
        simp [S2]
      have hp3 : ∑ b ∈ Finset.univ.erase a, v b ^ 3 = S3 - v a ^ 3 := by
        simp [S3]
      rw [hp2, hp3]; ring
    have h2 : ∑ b ∈ Finset.univ.erase a,
        v a * v b * (S2 - 2 * v a ^ 2 - 2 * v a * v b - 2 * v b ^ 2) =
        -3 * v a ^ 2 * S2 - 2 * v a * S3 + 6 * v a ^ 4 := by
      have hexp : ∀ b ∈ Finset.univ.erase a,
          v a * v b * (S2 - 2 * v a ^ 2 - 2 * v a * v b - 2 * v b ^ 2) =
            (v a * S2 - 2 * v a ^ 3) * v b + (-2 * v a ^ 2) * v b ^ 2 +
              (-2 * v a) * v b ^ 3 := fun b _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_erase_eq_neg hv]
      have hp2 : ∑ b ∈ Finset.univ.erase a, v b ^ 2 = S2 - v a ^ 2 := by
        simp [S2]
      have hp3 : ∑ b ∈ Finset.univ.erase a, v b ^ 3 = S3 - v a ^ 3 := by
        simp [S3]
      rw [hp2, hp3]; ring
    rw [h1, h2]
  have houter : ∀ a : U,
      ∑ b : U, ∑ c : U, ∑ d : U, v a * v b * v c * v d * p ({a, b, c, d} : Finset U).card =
        v a ^ 4 * (p 1 - p 2) + (3 * v a ^ 2 * S2 + v a * S3 - 6 * v a ^ 4) * (p 2 - p 3) +
          (-3 * v a ^ 2 * S2 - 2 * v a * S3 + 6 * v a ^ 4) * (p 3 - p 4) := fun a ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hinner_b_eq, hinner_b_ne]
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ houter a]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_vaS3 : ∑ a : U, v a * S3 = 0 := by
    rw [← Finset.sum_mul, hv, zero_mul]
  have hsum_va2S2 : ∑ a : U, v a ^ 2 * S2 = S2 ^ 2 := by
    rw [← Finset.sum_mul]; dsimp only [S2]; ring
  have hsum_c1 : ∑ a : U, (3 * v a ^ 2 * S2 + v a * S3 - 6 * v a ^ 4) =
      3 * S2 ^ 2 - 6 * S4 := by
    have hsplit : ∑ a : U, (3 * v a ^ 2 * S2 + v a * S3 - 6 * v a ^ 4) =
        3 * (∑ a : U, v a ^ 2 * S2) + (∑ a : U, v a * S3) - 6 * (∑ a : U, v a ^ 4) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ rfl) ?_
      · refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hsum_va2S2, hsum_vaS3]
    dsimp only [S4]; ring
  have hsum_c2 : ∑ a : U, (-3 * v a ^ 2 * S2 - 2 * v a * S3 + 6 * v a ^ 4) =
      -3 * S2 ^ 2 + 6 * S4 := by
    have hsplit : ∑ a : U, (-3 * v a ^ 2 * S2 - 2 * v a * S3 + 6 * v a ^ 4) =
        -3 * (∑ a : U, v a ^ 2 * S2) - 2 * (∑ a : U, v a * S3) + 6 * (∑ a : U, v a ^ 4) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) rfl
      · refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hsum_va2S2, hsum_vaS3]
    dsimp only [S4]; ring
  rw [hsum_c1, hsum_c2]
  dsimp only [S2, S4]
  ring

/-- **Exact fourth-moment formula for a zero-sum SRSWOR linear form**: for any finite universe
`U`, `m ≤ Fintype.card U`, and `v : U → ℝ` satisfying `∑ k : U, v k = 0`, the fourth moment of
`∑ k, v k * uniformSubsetIndicator S k` is an explicit linear combination of
`S₄ = ∑ k, v k ^ 4` and `S₂ ^ 2 = (∑ k, v k ^ 2) ^ 2` weighted by the falling-factorial ratios
`m^{(r)} / N^{(r)}` (`r = 1, 2, 3, 4`). -/
theorem integral_pow_four_sum_mul_uniformSubsetIndicator_eq {U : Type*} [Fintype U] {m : ℕ}
    (hm : m ≤ Fintype.card U) {v : U → ℝ} (hv : ∑ k : U, v k = 0) :
    ∫ S, (∑ k : U, v k * uniformSubsetIndicator S k) ^ 4 ∂(uniformSubsetMeasure U m) =
      ((Nat.descFactorial m 1 : ℝ) / (Nat.descFactorial (Fintype.card U) 1 : ℝ)) *
          (∑ k : U, v k ^ 4) +
        ((Nat.descFactorial m 2 : ℝ) / (Nat.descFactorial (Fintype.card U) 2 : ℝ)) *
          (3 * (∑ k : U, v k ^ 2) ^ 2 - 7 * ∑ k : U, v k ^ 4) +
        ((Nat.descFactorial m 3 : ℝ) / (Nat.descFactorial (Fintype.card U) 3 : ℝ)) *
          (12 * ∑ k : U, v k ^ 4 - 6 * (∑ k : U, v k ^ 2) ^ 2) +
        ((Nat.descFactorial m 4 : ℝ) / (Nat.descFactorial (Fintype.card U) 4 : ℝ)) *
          (3 * (∑ k : U, v k ^ 2) ^ 2 - 6 * ∑ k : U, v k ^ 4) := by
  classical
  have : IsProbabilityMeasure (uniformSubsetMeasure U m) :=
    isProbabilityMeasure_uniformSubsetMeasure hm
  set p : ℕ → ℝ := fun r ↦
    (Nat.descFactorial m r : ℝ) / (Nat.descFactorial (Fintype.card U) r : ℝ)
  have hpow4 : (fun S : Finset U ↦ (∑ k : U, v k * uniformSubsetIndicator S k) ^ 4) =
      fun S ↦ ∑ a : U, ∑ b : U, ∑ c : U, ∑ d : U,
        v a * v b * v c * v d *
          ∏ u ∈ ({a, b, c, d} : Finset U), uniformSubsetIndicator S u := by
    ext S
    calc (∑ k : U, v k * uniformSubsetIndicator S k) ^ 4
        = (∑ a : U, v a * uniformSubsetIndicator S a) *
            ((∑ b : U, v b * uniformSubsetIndicator S b) *
              ((∑ c : U, v c * uniformSubsetIndicator S c) *
                (∑ d : U, v d * uniformSubsetIndicator S d))) := by ring
      _ = ∑ a : U, ∑ b : U, ∑ c : U, ∑ d : U,
            v a * v b * v c * v d *
              ∏ u ∈ ({a, b, c, d} : Finset U), uniformSubsetIndicator S u := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← mul_four_uniformSubsetIndicator]
        ring
  rw [hpow4]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hswap1 : ∑ a : U, ∫ S, (∑ b : U, ∑ c : U, ∑ d : U, v a * v b * v c * v d *
        ∏ u ∈ ({a, b, c, d} : Finset U), uniformSubsetIndicator S u)
        ∂(uniformSubsetMeasure U m) =
      ∑ a : U, ∑ b : U, ∑ c : U, ∑ d : U,
        v a * v b * v c * v d * p ({a, b, c, d} : Finset U).card := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [integral_const_mul, integral_prod_uniformSubsetIndicator_eq_descFactorial hm]
  rw [hswap1]
  exact quad_exchangeable_sum_eq hv p

private lemma descFactorial_le_descFactorial {m N : ℕ} (hm : m ≤ N) (r : ℕ) :
    Nat.descFactorial m r ≤ Nat.descFactorial N r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hm r) ih

/-- **Zero-sum SRSWOR fourth-moment bound**: for any finite universe `U`, `m ≤ Fintype.card U`,
and `v : U → ℝ` with `∑ k : U, v k = 0`,
`∫ S, (∑ k, v k * uniformSubsetIndicator S k) ^ 4 ∂(uniformSubsetMeasure U m) ≤`
`14 * (∑ k, v k ^ 2) ^ 2`. -/
theorem integral_pow_four_sum_mul_uniformSubsetIndicator_le_of_sum_eq_zero {U : Type*}
    [Fintype U] {m : ℕ} (hm : m ≤ Fintype.card U) {v : U → ℝ} (hv : ∑ k : U, v k = 0) :
    ∫ S, (∑ k : U, v k * uniformSubsetIndicator S k) ^ 4 ∂(uniformSubsetMeasure U m) ≤
      14 * (∑ k : U, v k ^ 2) ^ 2 := by
  rw [integral_pow_four_sum_mul_uniformSubsetIndicator_eq hm hv]
  set S2 : ℝ := ∑ k : U, v k ^ 2
  set S4 : ℝ := ∑ k : U, v k ^ 4
  set p : ℕ → ℝ := fun r ↦
    (Nat.descFactorial m r : ℝ) / (Nat.descFactorial (Fintype.card U) r : ℝ)
  have hp_nn : ∀ r : ℕ, 0 ≤ p r := fun r ↦ by dsimp only [p]; positivity
  have hp_le : ∀ r : ℕ, p r ≤ 1 := fun r ↦ by
    dsimp only [p]
    rcases Nat.eq_zero_or_pos (Nat.descFactorial (Fintype.card U) r) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; exact zero_le_one
    · rw [div_le_one (Nat.cast_pos.mpr hpos)]
      exact_mod_cast descFactorial_le_descFactorial hm r
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun k _ ↦ by positivity
  have hS4_le : S4 ≤ S2 ^ 2 := by
    dsimp only [S4, S2]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show v k ^ 4 = v k ^ 2 * v k ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ k)) (sq_nonneg _)
  have h1 : p 1 * S4 ≤ 1 * S2 ^ 2 := mul_le_mul (hp_le 1) hS4_le hS4_nn zero_le_one
  have h2 : p 2 * (3 * S2 ^ 2 - 7 * S4) ≤ 3 * S2 ^ 2 := by
    calc p 2 * (3 * S2 ^ 2 - 7 * S4)
        ≤ p 2 * (3 * S2 ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (hp_nn 2)
      _ ≤ 1 * (3 * S2 ^ 2) := mul_le_mul_of_nonneg_right (hp_le 2) (by positivity)
      _ = 3 * S2 ^ 2 := one_mul _
  have h3 : p 3 * (12 * S4 - 6 * S2 ^ 2) ≤ 6 * S2 ^ 2 := by
    calc p 3 * (12 * S4 - 6 * S2 ^ 2)
        ≤ p 3 * (6 * S2 ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (hp_nn 3)
      _ ≤ 1 * (6 * S2 ^ 2) := mul_le_mul_of_nonneg_right (hp_le 3) (by positivity)
      _ = 6 * S2 ^ 2 := one_mul _
  have h4 : p 4 * (3 * S2 ^ 2 - 6 * S4) ≤ 3 * S2 ^ 2 := by
    calc p 4 * (3 * S2 ^ 2 - 6 * S4)
        ≤ p 4 * (3 * S2 ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (hp_nn 4)
      _ ≤ 1 * (3 * S2 ^ 2) := mul_le_mul_of_nonneg_right (hp_le 4) (by positivity)
      _ = 3 * S2 ^ 2 := one_mul _
  linarith

end LinearFormsAndFourthMoment

/-! ### 4. Concrete `Fin 4`, `m = 2` non-vacuity witness -/

section Witness

/-- Concrete `Fin 4`, `m = 2` SRSWOR witness on `v = ![1, -1, 1, -1]` verifying pair inclusion
probability `1 / 6`, off-diagonal indicator covariance `-1 / 12`, conditional expectation `1 / 3`,
exact fourth moment `16 / 3`, and the zero-sum quartic moment bound `16 / 3 ≤ 14 * 16`. -/
theorem exists_uniformSubsetMeasure_fin4_moment_witness :
    ∃ (v : Fin 4 → ℝ),
      (∑ k : Fin 4, v k = 0) ∧
      ((uniformSubsetMeasure (Fin 4) 2).real
          {S : Finset (Fin 4) | ({0, 1} : Finset (Fin 4)) ⊆ S} = 1 / 6) ∧
      (cov[fun S : Finset (Fin 4) ↦ uniformSubsetIndicator S 0,
          fun S : Finset (Fin 4) ↦ uniformSubsetIndicator S 1;
          uniformSubsetMeasure (Fin 4) 2] = -1 / 12) ∧
      (((uniformSubsetMeasure (Fin 4) 2).real {S : Finset (Fin 4) | (0 : Fin 4) ∈ S})⁻¹ *
          ∫ S in {S : Finset (Fin 4) | (0 : Fin 4) ∈ S},
            uniformSubsetIndicator S 1 ∂(uniformSubsetMeasure (Fin 4) 2) = 1 / 3) ∧
      (∫ S, (∑ k : Fin 4, v k * uniformSubsetIndicator S k) ^ 4
          ∂(uniformSubsetMeasure (Fin 4) 2) = 16 / 3) ∧
      (∫ S, (∑ k : Fin 4, v k * uniformSubsetIndicator S k) ^ 4
          ∂(uniformSubsetMeasure (Fin 4) 2) ≤
        14 * (∑ k : Fin 4, v k ^ 2) ^ 2) := by
  let v : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hv_sum : ∑ k : Fin 4, v k = 0 := by
    rw [Fin.sum_univ_four]
    norm_num [v]
  have hsub : (uniformSubsetMeasure (Fin 4) 2).real
      {S : Finset (Fin 4) | ({0, 1} : Finset (Fin 4)) ⊆ S} = 1 / 6 := by
    rw [measureReal_subset_uniformSubsetMeasure {0, 1} (by simp)]
    have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := Finset.card_pair (by decide)
    have h42 : Nat.choose 4 2 = 6 := by decide
    rw [hcard, Fintype.card_fin, h42]
    norm_num
  have hcov : cov[fun S : Finset (Fin 4) ↦ uniformSubsetIndicator S 0,
      fun S : Finset (Fin 4) ↦ uniformSubsetIndicator S 1;
      uniformSubsetMeasure (Fin 4) 2] = -1 / 12 := by
    rw [covariance_uniformSubsetIndicator_ne (by simp) (by norm_num) (by simp) (by decide)]
    simp only [Fintype.card_fin]
    norm_num
  have hcond : ((uniformSubsetMeasure (Fin 4) 2).real {S : Finset (Fin 4) | (0 : Fin 4) ∈ S})⁻¹ *
      ∫ S in {S : Finset (Fin 4) | (0 : Fin 4) ∈ S},
        uniformSubsetIndicator S 1 ∂(uniformSubsetMeasure (Fin 4) 2) = 1 / 3 := by
    rw [condIntegral_uniformSubsetIndicator_mem (by norm_num) (by simp) (by decide)]
    simp only [Fintype.card_fin]
    norm_num
  have hpow4_eq : ∫ S, (∑ k : Fin 4, v k * uniformSubsetIndicator S k) ^ 4
      ∂(uniformSubsetMeasure (Fin 4) 2) = 16 / 3 := by
    rw [integral_pow_four_sum_mul_uniformSubsetIndicator_eq (by simp) hv_sum]
    have hS2 : ∑ k : Fin 4, v k ^ 2 = 4 := by rw [Fin.sum_univ_four]; norm_num [v]
    have hS4 : ∑ k : Fin 4, v k ^ 4 = 4 := by rw [Fin.sum_univ_four]; norm_num [v]
    rw [hS2, hS4, Fintype.card_fin]
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_one]
  have hpow4_le := integral_pow_four_sum_mul_uniformSubsetIndicator_le_of_sum_eq_zero
    (m := 2) (by simp) hv_sum
  exact ⟨v, hv_sum, hsub, hcov, hcond, hpow4_eq, hpow4_le⟩

end Witness

end ProbabilityTheory
