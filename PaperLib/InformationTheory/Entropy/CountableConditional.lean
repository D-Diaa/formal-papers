module

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Countable-Output Conditional Entropy, MAP Decoding, and the Baladová–Tebbe–Dwyer Bound

This module extends discrete conditional Shannon entropy and maximum a posteriori (MAP) error
probability beyond `[Fintype]` to arbitrary measurable spaces, develops the finite-input
countable-output probability calculus with measurable MAP decoder attainment, and proves the sharp
Baladová / Tebbe–Dwyer linear conditional-entropy lower bound:

1. **Extended and real discrete conditional entropy and MAP error probability**:
   `InformationTheory.discreteCondEntropy`, `InformationTheory.discreteCondEntropyReal`, and
   `InformationTheory.mapErrorProb`, with unconditional nonnegativity and `@[simp]` agreement with
   `InformationTheory.condEntropyReal` on finite alphabets.
2. **Finite-input countable-output calculus and MAP decoder attainment**:
   for a joint probability measure `ρ : Measure (X × Y)` on measurable singleton spaces with
   `[Countable Y]` and `ρ.fst (↑S)ᶜ = 0` for `S : Finset X`, marginal fiber sums, unit countable
   marginal sum, finiteness `discreteCondEntropy ρ ≤ ENNReal.ofReal (Real.log S.card) < ⊤`,
   explicit `tsum`-`Finset.sum` evaluation, `mapErrorProb ρ ∈ [0, 1]`, optimality over arbitrary
   decoders, and existence of a measurable MAP decoder achieving `mapErrorProb ρ`.
3. **Sharp Baladová / Tebbe–Dwyer lower bound**:
   `InformationTheory.two_mul_log_two_mul_mapErrorProb_le_discreteCondEntropyReal` proving
   `(2 * Real.log 2) * mapErrorProb ρ ≤ discreteCondEntropyReal ρ` in nats, together with equality
   witnesses on `Bool × Unit` and `Bool × ℕ` and a strictness witness refuting the unnormalized
   bound `2 * mapErrorProb ρ ≤ discreteCondEntropyReal ρ`.

## Main declarations

- `InformationTheory.discreteCondEntropy`, `InformationTheory.discreteCondEntropy_def`,
  `InformationTheory.discreteCondEntropyReal`, `InformationTheory.discreteCondEntropyReal_def`,
  `InformationTheory.mapErrorProb`, `InformationTheory.mapErrorProb_def`.
- `InformationTheory.discreteCondEntropyReal_nonneg`,
  `InformationTheory.discreteCondEntropy_eq_ofReal_condEntropyReal`,
  `InformationTheory.discreteCondEntropyReal_eq_condEntropyReal`,
  `InformationTheory.mapErrorProb_le_one`.
- `InformationTheory.nonempty_of_fst_compl_eq_zero`,
  `InformationTheory.snd_apply_singleton_eq_sum_of_fst_compl_eq_zero`,
  `InformationTheory.snd_real_singleton_eq_sum_of_fst_compl_eq_zero`,
  `InformationTheory.summable_snd_real_singleton`,
  `InformationTheory.tsum_snd_real_singleton_eq_one`,
  `InformationTheory.discreteCondEntropy_le_ofReal_log_card`,
  `InformationTheory.discreteCondEntropy_lt_top`, `InformationTheory.discreteCondEntropy_ne_top`,
  `InformationTheory.summable_fiber_discreteCondEntropyReal`,
  `InformationTheory.discreteCondEntropyReal_eq_tsum_sum`,
  `InformationTheory.discreteCondEntropyReal_le_log_card`.
- `InformationTheory.mapErrorProb_nonneg`, `InformationTheory.mapErrorProb_eq_one_sub_tsum_sup'`,
  `InformationTheory.mapErrorProb_le_measureReal_ne`,
  `InformationTheory.exists_measurable_mapDecoder`.
- `InformationTheory.two_mul_log_two_mul_one_sub_sup'_le_sum_negMulLog`,
  `InformationTheory.two_mul_log_two_mul_mapErrorProb_le_discreteCondEntropyReal`,
  `InformationTheory.exists_bool_unit_baladova_eq_and_not_two_mul_le`,
  `InformationTheory.exists_bool_nat_baladova_eq`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set

namespace InformationTheory

/-! ### Extended conditional entropy and MAP error probability without `[Fintype]` -/

section Definitions

variable {X Y : Type*}

/-- **Extended discrete conditional Shannon entropy**
$H_{\mathrm{cond}}^{\infty}(\rho) = \sum_{y \in Y} \sum_{x \in X}
\mathrm{ofReal}\bigl(\rho_{\mathbb{R}}(\{(x, y)\}) \log(\rho_{Y,\mathbb{R}}(\{y\}) /
\rho_{\mathbb{R}}(\{(x, y)\}))\bigr) \in [0, \infty]$ of a joint measure $\rho$ on $X \times Y$. -/
@[expose] noncomputable def discreteCondEntropy [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) : ℝ≥0∞ :=
  ∑' y : Y, ∑' x : X,
    ENNReal.ofReal (ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))

/-- Definitional unfolding of `discreteCondEntropy`. -/
theorem discreteCondEntropy_def [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    discreteCondEntropy ρ = ∑' y : Y, ∑' x : X,
      ENNReal.ofReal (ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) := rfl

@[simp, grind =]
theorem discreteCondEntropy_zero [MeasurableSpace X] [MeasurableSpace Y] :
    discreteCondEntropy (0 : Measure (X × Y)) = 0 := by
  simp [discreteCondEntropy_def]

/-- **Real-valued discrete conditional Shannon entropy**
$H_{\mathrm{cond},\mathbb{R}}^{\infty}(\rho) = (H_{\mathrm{cond}}^{\infty}(\rho))_{\mathbb{R}}$
of a joint measure $\rho$ on $X \times Y$. -/
@[expose] noncomputable def discreteCondEntropyReal [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) : ℝ :=
  (discreteCondEntropy ρ).toReal

/-- Definitional unfolding of `discreteCondEntropyReal`. -/
theorem discreteCondEntropyReal_def [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) :
    discreteCondEntropyReal ρ = (discreteCondEntropy ρ).toReal := rfl

@[simp, grind =]
theorem discreteCondEntropyReal_zero [MeasurableSpace X] [MeasurableSpace Y] :
    discreteCondEntropyReal (0 : Measure (X × Y)) = 0 := by
  simp [discreteCondEntropyReal_def]

/-- Real-valued discrete conditional Shannon entropy is unconditionally nonnegative. -/
theorem discreteCondEntropyReal_nonneg [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) :
    0 ≤ discreteCondEntropyReal ρ :=
  ENNReal.toReal_nonneg

private lemma discreteCondEntropyTerm_nonneg [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (x : X) (y : Y) :
    0 ≤ ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := ρ) (s := {(x, y)})) with hxy0 | hxy_pos
  · simp [← hxy0]
  · rcases eq_or_ne (ρ.snd {y}) ⊤ with hsnd_top | hsnd_fin
    · simp [Measure.real, hsnd_top]
    · have hle_meas : ρ {(x, y)} ≤ ρ.snd {y} :=
        (measure_mono (singleton_subset_iff.2 rfl)).trans
          (Measure.le_map_apply measurable_snd.aemeasurable {y})
      have hle_real : ρ.real {(x, y)} ≤ ρ.snd.real {y} := ENNReal.toReal_mono hsnd_fin hle_meas
      exact mul_nonneg hxy_pos.le (Real.log_nonneg ((one_le_div hxy_pos).2 hle_real))

/-- On finite types $X$ and $Y$, `discreteCondEntropy ρ` equals
`ENNReal.ofReal (condEntropyReal ρ)` for any joint measure $\rho$. -/
theorem discreteCondEntropy_eq_ofReal_condEntropyReal [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    discreteCondEntropy ρ = ENNReal.ofReal (condEntropyReal ρ) := by
  rw [discreteCondEntropy_def, condEntropyReal_def, tsum_fintype]
  simp_rw [tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
    Finset.sum_nonneg fun x _ ↦ discreteCondEntropyTerm_nonneg ρ x y]
  exact Finset.sum_congr rfl fun y _ ↦
    (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ discreteCondEntropyTerm_nonneg ρ x y).symm

/-- On finite types $X$ and $Y$, `discreteCondEntropyReal ρ` agrees with `condEntropyReal ρ`. -/
@[simp, grind =]
theorem discreteCondEntropyReal_eq_condEntropyReal [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    discreteCondEntropyReal ρ = condEntropyReal ρ := by
  rw [discreteCondEntropyReal_def, discreteCondEntropy_eq_ofReal_condEntropyReal,
    condEntropyReal_def, ENNReal.toReal_ofReal (Finset.sum_nonneg fun y _ ↦
      Finset.sum_nonneg fun x _ ↦ discreteCondEntropyTerm_nonneg ρ x y)]

/-- **Maximum a posteriori (MAP) error probability**
$P_e^*(\rho) = 1 - \sum_{y \in Y} \sup_{x \in X} \rho_{\mathbb{R}}(\{(x, y)\})$
of a joint measure $\rho$ on $X \times Y$. -/
@[expose] noncomputable def mapErrorProb [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) : ℝ :=
  1 - ∑' y : Y, ⨆ x : X, ρ.real {(x, y)}

/-- Definitional unfolding of `mapErrorProb`. -/
theorem mapErrorProb_def [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    mapErrorProb ρ = 1 - ∑' y : Y, ⨆ x : X, ρ.real {(x, y)} := rfl

@[simp, grind =]
theorem mapErrorProb_zero [MeasurableSpace X] [MeasurableSpace Y] :
    mapErrorProb (0 : Measure (X × Y)) = 1 := by
  simp [mapErrorProb_def, Real.iSup_const_zero]

/-- The MAP error probability satisfies $P_e^*(\rho) \le 1$ for every measure $\rho$. -/
theorem mapErrorProb_le_one [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    mapErrorProb ρ ≤ 1 := by
  rw [mapErrorProb_def]
  exact sub_le_self 1 (tsum_nonneg fun y ↦ Real.iSup_nonneg fun x ↦ measureReal_nonneg)

end Definitions

/-! ### Finite-input-support countable-output calculus and MAP decoder attainment -/

section FiniteSupportHelpers

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- If a joint probability measure $\rho$ on $X \times Y$ has first marginal supported in a finite
set $S \subseteq X$ ($\rho_X(S^c) = 0$), then $S$ is nonempty. -/
theorem nonempty_of_fst_compl_eq_zero {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp only [Finset.coe_empty, compl_empty, measure_univ] at hS
  exact one_ne_zero hS

private lemma apply_singleton_eq_zero_of_notMem [MeasurableSingletonClass X]
    {ρ : Measure (X × Y)} {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) {x : X} (hx : x ∉ S) (y : Y) :
    ρ {(x, y)} = 0 := by
  have hpre : ρ (Prod.fst ⁻¹' (↑S : Set X)ᶜ) = 0 := by
    rwa [← Measure.fst_apply S.measurableSet.compl]
  exact measure_mono_null (singleton_subset_iff.2 (by simpa using hx)) hpre

private lemma real_singleton_eq_zero_of_notMem [MeasurableSingletonClass X]
    {ρ : Measure (X × Y)} {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) {x : X} (hx : x ∉ S) (y : Y) :
    ρ.real {(x, y)} = 0 := by
  simp [Measure.real, apply_singleton_eq_zero_of_notMem hS hx y]

private lemma tsum_snd_apply_singleton [Countable Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) :
    ∑' y : Y, ρ.snd {y} = ρ.snd Set.univ := by
  simpa using (lintegral_countable' (μ := ρ.snd) fun _ : Y ↦ (1 : ℝ≥0∞)).symm

/-- For any finite measure $\rho$ on $X \times Y$ with countable measurable-singleton $Y$, the
singleton masses $y \mapsto \rho_{Y,\mathbb{R}}(\{y\})$ are summable. -/
theorem summable_snd_real_singleton [Countable Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    Summable (fun y : Y ↦ ρ.snd.real {y}) :=
  ENNReal.summable_toReal (by rw [tsum_snd_apply_singleton]; exact measure_ne_top ρ.snd _)

/-- For any joint probability measure $\rho$ on $X \times Y$ with countable measurable-singleton
$Y$, $\sum_{y \in Y} \rho_{Y,\mathbb{R}}(\{y\}) = 1$. -/
theorem tsum_snd_real_singleton_eq_one [Countable Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    ∑' y : Y, ρ.snd.real {y} = 1 := by
  have h := ENNReal.tsum_toReal_eq (f := fun y : Y ↦ ρ.snd {y}) fun y ↦ measure_ne_top ρ.snd {y}
  simpa [Measure.real, tsum_snd_apply_singleton] using h.symm

end FiniteSupportHelpers

section FiniteInputArbitraryOutput

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]

/-- **Explicit `tsum`-`Finset.sum` formula for `discreteCondEntropyReal`** when
$\rho_X(S^c) = 0$. -/
theorem discreteCondEntropyReal_eq_tsum_sum {ρ : Measure (X × Y)}
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    discreteCondEntropyReal ρ =
      ∑' y : Y, ∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) := by
  have hfiber : ∀ y : Y,
      (∑' x : X, ENNReal.ofReal (ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))) =
        ENNReal.ofReal (∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) :=
    fun y ↦ by
      rw [tsum_eq_sum fun x hx ↦ by simp [real_singleton_eq_zero_of_notMem hS hx y],
        ENNReal.ofReal_sum_of_nonneg fun x _ ↦ discreteCondEntropyTerm_nonneg ρ x y]
  rw [discreteCondEntropyReal_def, discreteCondEntropy_def]
  simp_rw [hfiber]
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  exact tsum_congr fun y ↦
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ discreteCondEntropyTerm_nonneg ρ x y)

private lemma iSup_real_singleton_eq_sup' {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) (y : Y) :
    (⨆ x : X, ρ.real {(x, y)}) =
      S.sup' (nonempty_of_fst_compl_eq_zero hS) (fun x ↦ ρ.real {(x, y)}) := by
  let hSne : S.Nonempty := nonempty_of_fst_compl_eq_zero hS
  obtain ⟨x₀, hx₀⟩ := nonempty_of_fst_compl_eq_zero hS
  have hsup_nn : 0 ≤ S.sup' hSne (fun x ↦ ρ.real {(x, y)}) :=
    measureReal_nonneg.trans (Finset.le_sup' (fun x ↦ ρ.real {(x, y)}) hx₀)
  refine le_antisymm ?_ ?_
  · refine Real.iSup_le (fun x ↦ ?_) hsup_nn
    by_cases hxS : x ∈ S
    · exact Finset.le_sup' (fun x' ↦ ρ.real {(x', y)}) hxS
    · rw [real_singleton_eq_zero_of_notMem hS hxS y]; exact hsup_nn
  · have hbdd : BddAbove (range fun x : X ↦ ρ.real {(x, y)}) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
    exact Finset.sup'_le hSne _ fun x _ ↦ le_ciSup hbdd x

/-- **Finite-support supremum formula for `mapErrorProb`**: when $\rho_X(S^c) = 0$,
$P_e^*(\rho) = 1 - \sum_{y \in Y} \max_{x \in S} \rho_{\mathbb{R}}(\{(x, y)\})$. -/
theorem mapErrorProb_eq_one_sub_tsum_sup' {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    mapErrorProb ρ =
      1 - ∑' y : Y, S.sup' (nonempty_of_fst_compl_eq_zero hS) (fun x ↦ ρ.real {(x, y)}) := by
  rw [mapErrorProb_def]
  simp_rw [iSup_real_singleton_eq_sup' hS]

end FiniteInputArbitraryOutput

section FiniteInputCountableOutput

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Marginal fiber sum in `ℝ≥0∞`**: when $\rho_X(S^c) = 0$ for `S : Finset X`,
$\rho_Y(\{y\}) = \sum_{x \in S} \rho(\{(x, y)\})$ for every $y \in Y$. -/
theorem snd_apply_singleton_eq_sum_of_fst_compl_eq_zero {ρ : Measure (X × Y)}
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) (y : Y) :
    ρ.snd {y} = ∑ x ∈ S, ρ {(x, y)} := by
  classical
  rw [Measure.snd_apply (measurableSet_singleton y)]
  have hB : MeasurableSet (Prod.fst ⁻¹' (↑S : Set X) : Set (X × Y)) :=
    measurable_fst S.measurableSet
  have hdiff : ρ ((Prod.snd ⁻¹' ({y} : Set Y)) \ (Prod.fst ⁻¹' (↑S : Set X))) = 0 := by
    refine measure_mono_null
      (t := (Prod.fst ⁻¹' (↑S : Set X))ᶜ) (fun _ hz ↦ hz.2) ?_
    rwa [← preimage_compl, ← Measure.fst_apply S.measurableSet.compl]
  have hinter : (Prod.snd ⁻¹' ({y} : Set Y)) ∩ (Prod.fst ⁻¹' (↑S : Set X)) =
      ((S ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) := by
    ext ⟨x', y'⟩
    simp [and_comm, eq_comm]
  rw [← measure_inter_add_sdiff (Prod.snd ⁻¹' ({y} : Set Y)) hB, hdiff, add_zero, hinter,
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]

/-- **Marginal fiber sum in `ℝ`**: for a finite measure $\rho$ with $\rho_X(S^c) = 0$,
$\rho_{Y,\mathbb{R}}(\{y\}) = \sum_{x \in S} \rho_{\mathbb{R}}(\{(x, y)\})$ for every $y \in Y$. -/
theorem snd_real_singleton_eq_sum_of_fst_compl_eq_zero {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) (y : Y) :
    ρ.snd.real {y} = ∑ x ∈ S, ρ.real {(x, y)} := by
  rw [Measure.real, snd_apply_singleton_eq_sum_of_fst_compl_eq_zero hS y,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

private lemma fiber_sum_le_snd_mul_log_card {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) (y : Y) :
    ∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) ≤
      ρ.snd.real {y} * Real.log S.card := by
  have hSne : S.Nonempty := nonempty_of_fst_compl_eq_zero hS
  have hsnd : ρ.snd.real {y} = ∑ x ∈ S, ρ.real {(x, y)} :=
    snd_real_singleton_eq_sum_of_fst_compl_eq_zero hS y
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := ρ.snd) (s := {y})) with hy0 | hy_pos
  · have hx0 : ∀ x ∈ S, ρ.real {(x, y)} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).1 (hsnd.symm.trans hy0.symm)
    rw [← hy0, zero_mul, Finset.sum_eq_zero fun x hx ↦ by simp [hx0 x hx]]
  · have hlog_sum := sum_mul_log_div_le hSne (a := fun x ↦ ρ.real {(x, y)}) (b := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ zero_lt_one)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, div_one, ← hsnd] at hlog_sum
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hSne.card_pos
    have hident : (∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) +
        ∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.real {(x, y)}) =
        ρ.snd.real {y} * Real.log (ρ.snd.real {y}) := by
      have hrhs : ρ.snd.real {y} * Real.log (ρ.snd.real {y}) =
          ∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y}) := by
        rw [← Finset.sum_mul, ← hsnd]
      rw [← Finset.sum_add_distrib, hrhs]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases eq_or_ne (ρ.real {(x, y)}) 0 with h0 | hne
      · simp [h0]
      · rw [Real.log_div hy_pos.ne' hne]; ring
    rw [Real.log_div hy_pos.ne' hcard_pos.ne'] at hlog_sum
    linarith

private lemma sup'_real_singleton_le_snd {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) (y : Y) :
    S.sup' (nonempty_of_fst_compl_eq_zero hS) (fun x ↦ ρ.real {(x, y)}) ≤ ρ.snd.real {y} := by
  rw [snd_real_singleton_eq_sum_of_fst_compl_eq_zero hS y]
  exact Finset.sup'_le _ _ fun x hx ↦
    Finset.single_le_sum (f := fun x' ↦ ρ.real {(x', y)}) (fun _ _ ↦ measureReal_nonneg) hx

variable [Countable Y]

/-- **Cardinality upper bound on `discreteCondEntropy`**: when $\rho_X(S^c) = 0$ for
`S : Finset X`, $H_{\mathrm{cond}}^{\infty}(\rho) \le \mathrm{ofReal}(\log |S|)$. -/
theorem discreteCondEntropy_le_ofReal_log_card {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    discreteCondEntropy ρ ≤ ENNReal.ofReal (Real.log S.card) := by
  have hSne : S.Nonempty := nonempty_of_fst_compl_eq_zero hS
  have hlog_nn : 0 ≤ Real.log S.card := Real.log_nonneg (Nat.one_le_cast.2 hSne.card_pos)
  rw [discreteCondEntropy_def]
  have hfiber : ∀ y : Y,
      (∑' x : X, ENNReal.ofReal (ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))) =
        ENNReal.ofReal (∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) :=
    fun y ↦ by
      rw [tsum_eq_sum fun x hx ↦ by simp [real_singleton_eq_zero_of_notMem hS hx y],
        ENNReal.ofReal_sum_of_nonneg fun x _ ↦ discreteCondEntropyTerm_nonneg ρ x y]
  calc ∑' y : Y, ∑' x : X,
          ENNReal.ofReal (ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))
      ≤ ∑' y : Y, ρ.snd {y} * ENNReal.ofReal (Real.log S.card) := by
        gcongr with y
        rw [hfiber y, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (fiber_sum_le_snd_mul_log_card hS y)
    _ = ENNReal.ofReal (Real.log S.card) := by
        rw [ENNReal.tsum_mul_right, tsum_snd_apply_singleton, measure_univ, one_mul]

/-- **Finiteness of `discreteCondEntropy`** (`< ⊤`) under finite input support $\rho_X(S^c) = 0$. -/
theorem discreteCondEntropy_lt_top {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    discreteCondEntropy ρ < ⊤ :=
  (discreteCondEntropy_le_ofReal_log_card hS).trans_lt ENNReal.ofReal_lt_top

/-- Non-infinite `discreteCondEntropy` (`≠ ⊤`) under finite input support $\rho_X(S^c) = 0$. -/
theorem discreteCondEntropy_ne_top {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    discreteCondEntropy ρ ≠ ⊤ :=
  (discreteCondEntropy_lt_top hS).ne

/-- Under finite input support $\rho_X(S^c) = 0$, the fiber conditional-entropy sums over $y \in Y$
are summable in `ℝ`. -/
theorem summable_fiber_discreteCondEntropyReal {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    Summable (fun y : Y ↦ ∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) :=
  Summable.of_nonneg_of_le
    (fun y ↦ Finset.sum_nonneg fun x _ ↦ discreteCondEntropyTerm_nonneg ρ x y)
    (fun y ↦ fiber_sum_le_snd_mul_log_card hS y)
    ((summable_snd_real_singleton ρ).mul_right (Real.log S.card))

/-- **Cardinality upper bound on `discreteCondEntropyReal`**: when $\rho_X(S^c) = 0$,
$H_{\mathrm{cond},\mathbb{R}}^{\infty}(\rho) \le \log |S|$. -/
theorem discreteCondEntropyReal_le_log_card {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    discreteCondEntropyReal ρ ≤ Real.log S.card := by
  have hSne : S.Nonempty := nonempty_of_fst_compl_eq_zero hS
  have hlog_nn : 0 ≤ Real.log S.card := Real.log_nonneg (Nat.one_le_cast.2 hSne.card_pos)
  simpa only [discreteCondEntropyReal_def, ENNReal.toReal_ofReal hlog_nn] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (discreteCondEntropy_le_ofReal_log_card hS)

private lemma summable_sup'_real_singleton {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    Summable (fun y : Y ↦ S.sup' (nonempty_of_fst_compl_eq_zero hS) (fun x ↦ ρ.real {(x, y)})) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_fst_compl_eq_zero hS
  exact Summable.of_nonneg_of_le
    (fun y ↦ measureReal_nonneg.trans (Finset.le_sup' (fun x ↦ ρ.real {(x, y)}) hx₀))
    (fun y ↦ sup'_real_singleton_le_snd hS y)
    (summable_snd_real_singleton ρ)

/-- Under finite input support $\rho_X(S^c) = 0$ and countable measurable-singleton $Y$,
$0 \le P_e^*(\rho)$. -/
theorem mapErrorProb_nonneg {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    0 ≤ mapErrorProb ρ := by
  rw [mapErrorProb_eq_one_sub_tsum_sup' hS, sub_nonneg, ← tsum_snd_real_singleton_eq_one ρ]
  exact (summable_sup'_real_singleton hS).tsum_le_tsum (fun y ↦ sup'_real_singleton_le_snd hS y)
    (summable_snd_real_singleton ρ)

private lemma measureReal_ne_graph_eq_one_sub_tsum (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (f : Y → X) :
    ρ.real {p : X × Y | p.1 ≠ f p.2} = 1 - ∑' y : Y, ρ.real {(f y, y)} := by
  set G : Set (X × Y) := {p : X × Y | p.1 = f p.2}
  have hG_eq : G = ⋃ y : Y, ({(f y, y)} : Set (X × Y)) := by
    ext ⟨x, y⟩
    simp [G, eq_comm]
  have hG_meas : MeasurableSet G := by
    rw [hG_eq]
    exact MeasurableSet.iUnion fun y ↦ measurableSet_singleton (f y, y)
  have hdisj : Pairwise (Function.onFun Disjoint fun y : Y ↦ ({(f y, y)} : Set (X × Y))) := by
    intro y₁ y₂ hne
    exact disjoint_singleton.2 fun h ↦ hne (Prod.mk.inj h).2
  have hG_apply : ρ G = ∑' y : Y, ρ {(f y, y)} := by
    rw [hG_eq, measure_iUnion hdisj fun y ↦ measurableSet_singleton (f y, y)]
  have hG_real : ρ.real G = ∑' y : Y, ρ.real {(f y, y)} := by
    rw [Measure.real, hG_apply, ENNReal.tsum_toReal_eq fun y ↦ measure_ne_top ρ _]
    rfl
  have hcompl : {p : X × Y | p.1 ≠ f p.2} = Gᶜ := by ext p; simp [G]
  rw [hcompl, measureReal_compl hG_meas, probReal_univ, hG_real]

/-- **Optimality of `mapErrorProb`**: under $\rho_X(S^c) = 0$, every estimator $f : Y \to X$ has
error probability at least `mapErrorProb ρ`. -/
theorem mapErrorProb_le_measureReal_ne {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) (f : Y → X) :
    mapErrorProb ρ ≤ ρ.real {p : X × Y | p.1 ≠ f p.2} := by
  rw [mapErrorProb_eq_one_sub_tsum_sup' hS, measureReal_ne_graph_eq_one_sub_tsum ρ f]
  have hle : ∀ y : Y, ρ.real {(f y, y)} ≤
      S.sup' (nonempty_of_fst_compl_eq_zero hS) (fun x ↦ ρ.real {(x, y)}) := fun y ↦ by
    rw [← iSup_real_singleton_eq_sup' hS y]
    have hbdd : BddAbove (range fun x : X ↦ ρ.real {(x, y)}) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
    exact le_ciSup hbdd (f y)
  have hsum_f : Summable (fun y : Y ↦ ρ.real {(f y, y)}) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hle (summable_sup'_real_singleton hS)
  exact sub_le_sub_left (hsum_f.tsum_le_tsum hle (summable_sup'_real_singleton hS)) 1

/-- **Measurable MAP decoder attainment**: for a joint probability measure $\rho$ on $X \times Y$
with countable measurable-singleton $Y$ and $\rho_X(S^c) = 0$ (`S : Finset X`), there exists a
measurable decoder $\hat{X} : Y \to X$ valued in $S$ that maximizes $x \mapsto
\rho_{\mathbb{R}}(\{(x, y)\})$ on $S$ for every $y \in Y$ and achieves
$\rho_{\mathbb{R}}(\{(x, y) \mid x \ne \hat{X}(y)\}) = P_e^*(\rho)$. -/
theorem exists_measurable_mapDecoder (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    {S : Finset X} (hS : ρ.fst (↑S)ᶜ = 0) :
    ∃ hatX : Y → X, Measurable hatX ∧
      (∀ y, hatX y ∈ S ∧ ∀ x ∈ S, ρ.real {(x, y)} ≤ ρ.real {(hatX y, y)}) ∧
      ρ.real {p : X × Y | p.1 ≠ hatX p.2} = mapErrorProb ρ := by
  set hSne := nonempty_of_fst_compl_eq_zero hS
  have hex : ∀ y : Y, ∃ x₀ ∈ S, ∀ x ∈ S, ρ.real {(x, y)} ≤ ρ.real {(x₀, y)} :=
    fun y ↦ Finset.exists_max_image S (fun x ↦ ρ.real {(x, y)}) hSne
  choose hatX hmem hmax using hex
  have hmeas : Measurable hatX := fun A _ ↦ (Set.to_countable (hatX ⁻¹' A)).measurableSet
  refine ⟨hatX, hmeas, fun y ↦ ⟨hmem y, hmax y⟩, ?_⟩
  rw [measureReal_ne_graph_eq_one_sub_tsum ρ hatX, mapErrorProb_eq_one_sub_tsum_sup' hS]
  congr 1
  refine tsum_congr fun y ↦ le_antisymm ?_ ?_
  · exact Finset.le_sup' (fun x ↦ ρ.real {(x, y)}) (hmem y)
  · exact Finset.sup'_le hSne _ fun x hx ↦ hmax y x hx

end FiniteInputCountableOutput

/-! ### Sharp Baladová / Tebbe–Dwyer conditional-entropy lower bound -/

section BaladovaTebbeDwyer

variable {X Y : Type*}

private lemma two_mul_log_two_mul_le_binEntropy {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    (2 * Real.log 2) * t ≤ Real.binEntropy t := by
  have hc := Real.strictConcave_binEntropy.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (2⁻¹ : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * t by linarith) (show 0 ≤ 2 * t by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero, Real.binEntropy_two_inv] at hc
  rw [show 2 * t * 2⁻¹ = t by ring] at hc
  linarith

/-- **Finite-simplex Baladová / Tebbe–Dwyer entropy lower bound**: for any probability distribution
$(q_x)_{x \in S}$ on a nonempty finite set $S$ ($q_x \ge 0$, $\sum_{x \in S} q_x = 1$),
$(2 \log 2)\bigl(1 - \max_{x \in S} q_x\bigr) \le \sum_{x \in S} -q_x \log q_x$. -/
theorem two_mul_log_two_mul_one_sub_sup'_le_sum_negMulLog {S : Finset X} (hSne : S.Nonempty)
    {q : X → ℝ} (hq_nn : ∀ x ∈ S, 0 ≤ q x) (hq_sum : ∑ x ∈ S, q x = 1) :
    (2 * Real.log 2) * (1 - S.sup' hSne q) ≤ ∑ x ∈ S, Real.negMulLog (q x) := by
  classical
  set qStar : ℝ := S.sup' hSne q
  obtain ⟨xStar, hxStar, hqStar_eq⟩ := Finset.exists_mem_eq_sup' hSne q
  have hq_le1 : ∀ x ∈ S, q x ≤ 1 := fun x hx ↦
    (Finset.single_le_sum hq_nn hx).trans_eq hq_sum
  have hqStar_le1 : qStar ≤ 1 := by rw [show qStar = q xStar from hqStar_eq]; exact hq_le1 _ hxStar
  rcases hqStar_le1.eq_or_lt with hq1 | hq_lt1
  · rw [hq1, sub_self, mul_zero]
    exact Finset.sum_nonneg fun x hx ↦ Real.negMulLog_nonneg (hq_nn x hx) (hq_le1 x hx)
  rcases le_total qStar (1 / 2) with hq_le_half | hq_ge_half
  · have hpt : ∀ x ∈ S, (2 * Real.log 2) * (1 - qStar) * q x ≤ Real.negMulLog (q x) := by
      intro x hx
      rcases (hq_nn x hx).eq_or_lt with hqx0 | hqx_pos
      · simp [← hqx0]
      · have hqx_le : q x ≤ qStar := Finset.le_sup' q hx
        have hqx_half : q x ≤ 1 / 2 := hqx_le.trans hq_le_half
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
        have hlog_2u : Real.log 2 + Real.log (q x) ≤ 2 * q x - 1 := by
          rw [← Real.log_mul two_ne_zero hqx_pos.ne']
          exact Real.log_le_sub_one_of_pos (mul_pos two_pos hqx_pos)
        have h1_2u : 0 ≤ 1 - 2 * q x := by linarith
        have hlog_bound : (2 * Real.log 2) * (1 - q x) ≤ -Real.log (q x) := by
          have hmul : Real.log 2 * (1 - 2 * q x) ≤ 1 * (1 - 2 * q x) :=
            mul_le_mul_of_nonneg_right hlog2_le1 h1_2u
          linarith
        have hmono : (2 * Real.log 2) * (1 - qStar) ≤ (2 * Real.log 2) * (1 - q x) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hfinal := mul_le_mul_of_nonneg_right (hmono.trans hlog_bound) hqx_pos.le
        rw [Real.negMulLog]
        linarith
    calc (2 * Real.log 2) * (1 - qStar)
        = ∑ x ∈ S, (2 * Real.log 2) * (1 - qStar) * q x := by
          rw [← Finset.mul_sum, hq_sum, mul_one]
      _ ≤ ∑ x ∈ S, Real.negMulLog (q x) := Finset.sum_le_sum hpt
  · have herase_sum : ∑ x ∈ S.erase xStar, q x = 1 - qStar := by
      have hsplit := Finset.add_sum_erase S q hxStar
      rw [hq_sum, ← hqStar_eq] at hsplit
      linarith
    have h1_sub_pos : 0 < 1 - qStar := sub_pos.2 hq_lt1
    have herase_le : ∑ x ∈ S.erase xStar, Real.negMulLog (q x) ≥ Real.negMulLog (1 - qStar) := by
      have hterm : ∀ x ∈ S.erase xStar, q x * (-Real.log (1 - qStar)) ≤ Real.negMulLog (q x) := by
        intro x hx
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        rcases (hq_nn x hxS).eq_or_lt with hqx0 | hqx_pos
        · simp [← hqx0]
        · have hqx_le : q x ≤ 1 - qStar :=
            (Finset.single_le_sum (fun x' hx' ↦ hq_nn x' (Finset.mem_of_mem_erase hx')) hx).trans_eq
              herase_sum
          have hlog_le : -Real.log (1 - qStar) ≤ -Real.log (q x) :=
            neg_le_neg (Real.log_le_log hqx_pos hqx_le)
          have hmul := mul_le_mul_of_nonneg_left hlog_le hqx_pos.le
          rw [Real.negMulLog]
          linarith
      calc Real.negMulLog (1 - qStar)
          = (∑ x ∈ S.erase xStar, q x) * (-Real.log (1 - qStar)) := by
            rw [herase_sum, Real.negMulLog]; ring
        _ = ∑ x ∈ S.erase xStar, q x * (-Real.log (1 - qStar)) := Finset.sum_mul _ _ _
        _ ≤ ∑ x ∈ S.erase xStar, Real.negMulLog (q x) := Finset.sum_le_sum hterm
    have hbin_eq : Real.negMulLog qStar + Real.negMulLog (1 - qStar) =
        Real.binEntropy (1 - qStar) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel, add_comm]
    have hbin_le := two_mul_log_two_mul_le_binEntropy (t := 1 - qStar) h1_sub_pos.le (by linarith)
    rw [← Finset.add_sum_erase S (fun x ↦ Real.negMulLog (q x)) hxStar, ← hqStar_eq]
    linarith

/-- **Sharp Baladová / Tebbe–Dwyer lower bound on discrete conditional entropy**: for any joint
probability measure $\rho$ on $X \times Y$ with measurable singletons on $X$, countable measurable
singletons on $Y$, and finite input support $\rho_X(S^c) = 0$ (`S : Finset X`),
$(2 \log 2)\,P_e^*(\rho) \le H_{\mathrm{cond},\mathbb{R}}^{\infty}(\rho)$. -/
theorem two_mul_log_two_mul_mapErrorProb_le_discreteCondEntropyReal
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] {S : Finset X}
    (hS : ρ.fst (↑S)ᶜ = 0) :
    (2 * Real.log 2) * mapErrorProb ρ ≤ discreteCondEntropyReal ρ := by
  have hSne : S.Nonempty := nonempty_of_fst_compl_eq_zero hS
  have hfiber : ∀ y : Y,
      (2 * Real.log 2) *
        (ρ.snd.real {y} - S.sup' hSne (fun x ↦ ρ.real {(x, y)})) ≤
        ∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) := by
    intro y
    have hsnd : ρ.snd.real {y} = ∑ x ∈ S, ρ.real {(x, y)} :=
      snd_real_singleton_eq_sum_of_fst_compl_eq_zero hS y
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := ρ.snd) (s := {y})) with hy0 | hy_pos
    · have hx0 : ∀ x ∈ S, ρ.real {(x, y)} = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).1
          (hsnd.symm.trans hy0.symm)
      have hsup0 : S.sup' hSne (fun x ↦ ρ.real {(x, y)}) = 0 :=
        le_antisymm (Finset.sup'_le hSne _ fun x hx ↦ (hx0 x hx).le)
          (by obtain ⟨x₀, hx₀⟩ := hSne
              exact (hx0 x₀ hx₀).symm.trans_le (Finset.le_sup' (fun x ↦ ρ.real {(x, y)}) hx₀))
      rw [← hy0, hsup0, sub_self, mul_zero,
        Finset.sum_eq_zero fun x hx ↦ by simp [hx0 x hx]]
    · let q : X → ℝ := fun x ↦ ρ.real {(x, y)} / ρ.snd.real {y}
      have hq_nn : ∀ x ∈ S, 0 ≤ q x := fun x _ ↦ div_nonneg measureReal_nonneg hy_pos.le
      have hq_sum : ∑ x ∈ S, q x = 1 := by
        dsimp only [q]
        rw [← Finset.sum_div, ← hsnd, div_self hy_pos.ne']
      have hq_sup : S.sup' hSne q =
          S.sup' hSne (fun x ↦ ρ.real {(x, y)}) / ρ.snd.real {y} := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le hSne _ fun x hx ↦
            div_le_div_of_nonneg_right (Finset.le_sup' (fun x' ↦ ρ.real {(x', y)}) hx) hy_pos.le
        · rw [div_le_iff₀ hy_pos]
          exact Finset.sup'_le hSne _ fun x hx ↦ by
            have hle_q : ρ.real {(x, y)} / ρ.snd.real {y} ≤ S.sup' hSne q := Finset.le_sup' q hx
            exact (div_le_iff₀ hy_pos).1 hle_q
      have hsum_ent : ∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) =
          ρ.snd.real {y} * ∑ x ∈ S, Real.negMulLog (q x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [q]
        rcases eq_or_ne (ρ.real {(x, y)}) 0 with h0 | hne
        · simp [h0]
        · rw [Real.negMulLog, Real.log_div hne hy_pos.ne', Real.log_div hy_pos.ne' hne]
          have := hy_pos.ne'; field_simp; ring
      have hbase := mul_le_mul_of_nonneg_left
        (two_mul_log_two_mul_one_sub_sup'_le_sum_negMulLog hSne hq_nn hq_sum) hy_pos.le
      rw [← hsum_ent, hq_sup] at hbase
      have hlhs : ρ.snd.real {y} * ((2 * Real.log 2) *
          (1 - S.sup' hSne (fun x ↦ ρ.real {(x, y)}) / ρ.snd.real {y})) =
          (2 * Real.log 2) * (ρ.snd.real {y} - S.sup' hSne (fun x ↦ ρ.real {(x, y)})) := by
        have := hy_pos.ne'; field_simp
      linarith
  have hsum_diff : Summable (fun y : Y ↦ (2 * Real.log 2) *
      (ρ.snd.real {y} - S.sup' hSne (fun x ↦ ρ.real {(x, y)}))) :=
    ((summable_snd_real_singleton ρ).sub (summable_sup'_real_singleton hS)).mul_left _
  rw [discreteCondEntropyReal_eq_tsum_sum hS, mapErrorProb_eq_one_sub_tsum_sup' hS]
  calc (2 * Real.log 2) * (1 - ∑' y : Y, S.sup' hSne (fun x ↦ ρ.real {(x, y)}))
      = ∑' y : Y, (2 * Real.log 2) *
          (ρ.snd.real {y} - S.sup' hSne (fun x ↦ ρ.real {(x, y)})) := by
        rw [tsum_mul_left,
          (summable_snd_real_singleton ρ).tsum_sub (summable_sup'_real_singleton hS),
          tsum_snd_real_singleton_eq_one ρ]
    _ ≤ ∑' y : Y, ∑ x ∈ S, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) :=
        hsum_diff.tsum_le_tsum hfiber (summable_fiber_discreteCondEntropyReal hS)

end BaladovaTebbeDwyer

/-! ### Independent product formulas and sharpness / strictness witnesses -/

section ProductAndWitnesses

variable {X Y : Type*}

/-- For an independent product $\mu \otimes \nu$ of a probability measure $\mu$ on a finite
measurable singleton space $X$ and a probability measure $\nu$ on a countable measurable singleton
space $Y$, $H_{\mathrm{cond},\mathbb{R}}^{\infty}(\mu \otimes \nu) = H_{\mathbb{R}}(\mu)$. -/
@[simp]
theorem discreteCondEntropyReal_prod [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    discreteCondEntropyReal (μ.prod ν) = shannonEntropyReal μ := by
  have hS : (μ.prod ν).fst ((Finset.univ : Finset X) : Set X)ᶜ = 0 := by simp
  rw [discreteCondEntropyReal_eq_tsum_sum hS, Measure.snd_prod, shannonEntropyReal_def]
  have hterm : ∀ (y : Y) (x : X),
      (μ.prod ν).real {(x, y)} * Real.log (ν.real {y} / (μ.prod ν).real {(x, y)}) =
        ν.real {y} * Real.negMulLog (μ.real {x}) := fun y x ↦ by
    rw [Measure.real, ← singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real, ← Measure.real]
    rcases eq_or_ne (ν.real {y}) 0 with hy | hy
    · simp [hy]
    · rcases eq_or_ne (μ.real {x}) 0 with hx | hx
      · simp [hx]
      · rw [Real.log_div hy (mul_ne_zero hx hy), Real.log_mul hx hy, Real.negMulLog]; ring
  simp_rw [hterm, ← Finset.mul_sum, tsum_mul_right]
  have htsum_ν : ∑' y : Y, ν.real {y} = 1 := by
    simpa [Measure.snd_prod] using tsum_snd_real_singleton_eq_one (μ.prod ν)
  rw [htsum_ν, one_mul]

/-- For an independent product $\mu \otimes \nu$ of probability measures on a measurable space $X$
and a countable measurable singleton space $Y$,
$P_e^*(\mu \otimes \nu) = 1 - \sup_{x \in X} \mu_{\mathbb{R}}(\{x\})$. -/
@[simp]
theorem mapErrorProb_prod [MeasurableSpace X] [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mapErrorProb (μ.prod ν) = 1 - ⨆ x : X, μ.real {x} := by
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  rw [mapErrorProb_def]
  have hterm : ∀ y : Y, (⨆ x : X, (μ.prod ν).real {(x, y)}) =
      ν.real {y} * ⨆ x : X, μ.real {x} := fun y ↦ by
    have hprod : ∀ x : X, (μ.prod ν).real {(x, y)} = ν.real {y} * μ.real {x} := fun x ↦ by
      rw [Measure.real, ← singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real, ← Measure.real, mul_comm]
    simp_rw [hprod]
    exact (Real.mul_iSup_of_nonneg measureReal_nonneg _).symm
  simp_rw [hterm, tsum_mul_right]
  have htsum_ν : ∑' y : Y, ν.real {y} = 1 := by
    simpa [Measure.snd_prod] using tsum_snd_real_singleton_eq_one (μ.prod ν)
  rw [htsum_ν, one_mul]

private lemma uniform_bool_prod_stats [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    let ρ := (PMF.uniformFintype Bool).toMeasure.prod ν
    mapErrorProb ρ = 1 / 2 ∧ discreteCondEntropyReal ρ = Real.log 2 := by
  intro ρ
  have hμ_sing : ∀ x : Bool, ((PMF.uniformFintype Bool).toMeasure).real {x} = 1 / 2 := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
  refine ⟨by rw [mapErrorProb_prod]; simp_rw [hμ_sing, ciSup_const]; norm_num, ?_⟩
  rw [discreteCondEntropyReal_prod, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl, Fintype.card_bool,
    Nat.cast_ofNat]

/-- **Equality and natural-unit strictness witness on `Bool × Unit`**: the uniform distribution on
`Bool × Unit` has `mapErrorProb ρ = 1 / 2` and `discreteCondEntropyReal ρ = Real.log 2`, attaining
equality `(2 * Real.log 2) * mapErrorProb ρ = discreteCondEntropyReal ρ` while refuting the
unnormalized bound `2 * mapErrorProb ρ ≤ discreteCondEntropyReal ρ` in nats (`Real.log 2 < 1`). -/
theorem exists_bool_unit_baladova_eq_and_not_two_mul_le :
    ∃ ρ : Measure (Bool × Unit), IsProbabilityMeasure ρ ∧
      ρ.fst ((Finset.univ : Finset Bool) : Set Bool)ᶜ = 0 ∧
      mapErrorProb ρ = 1 / 2 ∧ discreteCondEntropyReal ρ = Real.log 2 ∧
      (2 * Real.log 2) * mapErrorProb ρ = discreteCondEntropyReal ρ ∧
      ¬ (2 * mapErrorProb ρ ≤ discreteCondEntropyReal ρ) := by
  let ρ : Measure (Bool × Unit) := (PMF.uniformFintype Bool).toMeasure.prod (Measure.dirac ())
  obtain ⟨hmap, hent⟩ := uniform_bool_prod_stats (Measure.dirac ())
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]; linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  refine ⟨ρ, inferInstance, by rw [Finset.coe_univ, compl_univ, measure_empty], hmap, hent,
    by rw [hmap, hent]; ring, ?_⟩
  rw [hmap, hent]; linarith

/-- **Non-finite countable-output equality witness on `Bool × ℕ`**: pairing a uniform `Bool` input
with an independent geometric probability law on `ℕ` (whose support is all of `ℕ`) achieves
`mapErrorProb ρ = 1 / 2`, `discreteCondEntropyReal ρ = Real.log 2`, and exact equality
`(2 * Real.log 2) * mapErrorProb ρ = discreteCondEntropyReal ρ`. -/
theorem exists_bool_nat_baladova_eq :
    ∃ ρ : Measure (Bool × ℕ), IsProbabilityMeasure ρ ∧
      ρ.fst ((Finset.univ : Finset Bool) : Set Bool)ᶜ = 0 ∧
      (∀ n : ℕ, 0 < ρ.snd.real {n}) ∧
      mapErrorProb ρ = 1 / 2 ∧ discreteCondEntropyReal ρ = Real.log 2 ∧
      (2 * Real.log 2) * mapErrorProb ρ = discreteCondEntropyReal ρ := by
  have hgeom : HasSum (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) 1 := by
    have h0 := ENNReal.tsum_geometric ((2 : ℝ≥0∞)⁻¹)
    rw [CompleteLattice.summable.hasSum_iff]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
      rw [← h1, ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.2 two_ne_zero)]
    calc ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)
        = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
          simp_rw [pow_succ', ENNReal.tsum_mul_left]
      _ = (2 : ℝ≥0∞)⁻¹ * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := by rw [h0]
      _ = 1 := by
          rw [hsub, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
            (ENNReal.inv_ne_top.2 two_ne_zero)]
  let pNat : PMF ℕ := ⟨fun n ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1), hgeom⟩
  let ρ : Measure (Bool × ℕ) := (PMF.uniformFintype Bool).toMeasure.prod pNat.toMeasure
  obtain ⟨hmap, hent⟩ := uniform_bool_prod_stats pNat.toMeasure
  refine ⟨ρ, inferInstance, by rw [Finset.coe_univ, compl_univ, measure_empty], fun n ↦ ?_, hmap,
    hent, by rw [hmap, hent]; ring⟩
  rw [Measure.snd_prod, Measure.real,
    PMF.toMeasure_apply_singleton pNat n (measurableSet_singleton n)]
  exact ENNReal.toReal_pos (pow_ne_zero (n + 1) (by norm_num)) (pNat.apply_ne_top n)

end ProductAndWitnesses

end InformationTheory
