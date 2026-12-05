module

public import PaperLib.InformationTheory.MutualInformation.UsableInformation.Basic

/-!
# Empirical Estimation of Generalized V-Information

This module develops finite-sample empirical estimators for conditional generalized
$\mathcal{V}$-utility and clamped conditional generalized $\mathcal{V}$-information on arbitrary
measurable spaces, together with their exact representation as population generalized
$\mathcal{V}$-quantities under the empirical sample measure.

## Main declarations

* Empirical utilities, $\mathcal{V}$-utilities, and unclamped/clamped empirical
  $\mathcal{V}$-information:
  `PaperLib.InformationTheory.empUtilityBase`, `PaperLib.InformationTheory.empUtility`,
  `PaperLib.InformationTheory.empUtility_single`,
  `PaperLib.InformationTheory.empVUtilityBase`, `PaperLib.InformationTheory.empVUtilityRaw`,
  `PaperLib.InformationTheory.empVUtility`, `PaperLib.InformationTheory.empGenVInfoRaw`,
  `PaperLib.InformationTheory.empGenVInfo`,
  `PaperLib.InformationTheory.empGenVInfo_eq_max_empGenVInfoRaw_zero`.
* Empirical sample measure and population bridge:
  `PaperLib.InformationTheory.empSampleMeasure`,
  `PaperLib.InformationTheory.empSampleMeasure_single`,
  `PaperLib.InformationTheory.isFiniteMeasure_empSampleMeasure`,
  `PaperLib.InformationTheory.isProbabilityMeasure_empSampleMeasure`,
  `PaperLib.InformationTheory.condDecoderUtilityBase_empSampleMeasure_eq`,
  `PaperLib.InformationTheory.condDecoderUtility_empSampleMeasure_eq`,
  `PaperLib.InformationTheory.condGenVUtilityBase_empSampleMeasure_eq`,
  `PaperLib.InformationTheory.condGenVUtilityRaw_empSampleMeasure_eq`,
  `PaperLib.InformationTheory.condGenVInfo_empSampleMeasure_eq`,
  `PaperLib.InformationTheory.condGenVInfo_empSampleMeasure_single_eq`,
  `PaperLib.InformationTheory.condDecoderUtilityBase_empSampleMeasure_eq_of_measurable`,
  `PaperLib.InformationTheory.condDecoderUtility_empSampleMeasure_eq_of_measurable`,
  `PaperLib.InformationTheory.condGenVUtilityBase_empSampleMeasure_eq_of_measurable`,
  `PaperLib.InformationTheory.condGenVUtilityRaw_empSampleMeasure_eq_of_measurable`,
  `PaperLib.InformationTheory.condGenVInfo_empSampleMeasure_eq_of_measurable`.
* Nonnegativity, optional-ignorance invariance, boundedness, and concrete witnesses:
  `PaperLib.InformationTheory.empGenVInfo_nonneg`,
  `PaperLib.InformationTheory.empVUtilityBase_le_raw_of_hasCondOptionalIgnorance`,
  `PaperLib.InformationTheory.empVUtility_eq_raw_of_hasCondOptionalIgnorance`,
  `PaperLib.InformationTheory.empGenVInfo_eq_raw_of_hasCondOptionalIgnorance`,
  `PaperLib.InformationTheory.empGenVInfo_eq_condGenVInfo_of_hasCondOptionalIgnorance`,
  `PaperLib.InformationTheory.empGenVInfo_eq_condGenVInfo_of_measurable`,
  `PaperLib.InformationTheory.bddAbove_empUtilityBase_of_le`,
  `PaperLib.InformationTheory.bddAbove_empUtility_of_le`,
  `PaperLib.InformationTheory.empVUtilityBase_mem_Icc`,
  `PaperLib.InformationTheory.empVUtilityRaw_mem_Icc`,
  `PaperLib.InformationTheory.empVUtility_mem_Icc`,
  `PaperLib.InformationTheory.empGenVInfoRaw_mem_Icc`,
  `PaperLib.InformationTheory.empGenVInfo_mem_Icc`,
  `PaperLib.InformationTheory.exists_empGenVInfo_pos`,
  `PaperLib.InformationTheory.exists_empVUtilityRaw_lt_base`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace PaperLib.InformationTheory

/-! ### Empirical utilities and clamped empirical generalized V-information -/

section Definitions

/-- Empirical baseline utility
$\widehat{U}^u(d; X) = \frac{1}{n} \sum_{i=1}^n u(y_i, d(x_i, \varnothing))$
of a conditional decoder `d : X × Option Z → C` without access to `Z`. -/
noncomputable def empUtilityBase {X Y Z C : Type*} {n : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (d : X × Option Z → C) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, u (y i, d (x i, none))

/-- Definitional unfolding of `empUtilityBase`. -/
theorem empUtilityBase_def {X Y Z C : Type*} {n : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (d : X × Option Z → C) :
    empUtilityBase u x y d = (1 / (n : ℝ)) * ∑ i : Fin n, u (y i, d (x i, none)) := by rfl

/-- Empirical baseline utility on an empty sample (`n = 0`) equals `0`. -/
@[simp] theorem empUtilityBase_zero {X Y Z C : Type*} (u : Y × C → ℝ) (x : Fin 0 → X)
    (y : Fin 0 → Y) (d : X × Option Z → C) : empUtilityBase u x y d = 0 := by
  simp [empUtilityBase_def]

/-- Empirical informed utility
$\widehat{U}^u(d; X, Z) = \frac{1}{n n_z} \sum_{i=1}^n \sum_{j=1}^{n_z} u(y_i, d(x_i, z_{i, j}))$
of a conditional decoder `d : X × Option Z → C` with access to `Z`. -/
noncomputable def empUtility {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (d : X × Option Z → C) : ℝ :=
  (1 / ((n : ℝ) * (n_z : ℝ))) * ∑ i : Fin n, ∑ j : Fin n_z, u (y i, d (x i, some (z i j)))

/-- Definitional unfolding of `empUtility`. -/
theorem empUtility_def {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (d : X × Option Z → C) :
    empUtility u x y z d =
      (1 / ((n : ℝ) * (n_z : ℝ))) * ∑ i : Fin n, ∑ j : Fin n_z, u (y i, d (x i, some (z i j))) := by
  rfl

/-- Empirical informed utility on an empty primary sample (`n = 0`) equals `0`. -/
@[simp] theorem empUtility_zero_left {X Y Z C : Type*} {n_z : ℕ} (u : Y × C → ℝ) (x : Fin 0 → X)
    (y : Fin 0 → Y) (z : Fin 0 → Fin n_z → Z) (d : X × Option Z → C) :
    empUtility u x y z d = 0 := by
  simp [empUtility_def]

/-- Empirical informed utility with zero auxiliary samples (`n_z = 0`) equals `0`. -/
@[simp] theorem empUtility_zero_right {X Y Z C : Type*} {n : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin 0 → Z) (d : X × Option Z → C) :
    empUtility u x y z d = 0 := by
  simp [empUtility_def]

/-- Empirical baseline generalized $\mathcal{V}$-utility
$\widehat{U}^u_{\mathcal{V}}(Y \mid X)$. -/
noncomputable def empVUtilityBase {X Y Z C : Type*} {n : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (V : Set (X × Option Z → C)) : ℝ :=
  sSup (empUtilityBase u x y '' V)

/-- Definitional unfolding of `empVUtilityBase`. -/
theorem empVUtilityBase_def {X Y Z C : Type*} {n : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (V : Set (X × Option Z → C)) :
    empVUtilityBase u x y V = sSup (empUtilityBase u x y '' V) := by rfl

/-- Unclamped empirical informed generalized $\mathcal{V}$-utility
$\widehat{U}^{*u}_{\mathcal{V}}(Y \mid X, Z)$. -/
noncomputable def empVUtilityRaw {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (V : Set (X × Option Z → C)) : ℝ :=
  sSup (empUtility u x y z '' V)

/-- Definitional unfolding of `empVUtilityRaw`. -/
theorem empVUtilityRaw_def {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (V : Set (X × Option Z → C)) :
    empVUtilityRaw u x y z V = sSup (empUtility u x y z '' V) := by rfl

/-- Clamped empirical informed generalized $\mathcal{V}$-utility
$\widehat{U}^u_{\mathcal{V}}(Y \mid X, Z) =
\max(\widehat{U}^{*u}_{\mathcal{V}}(Y \mid X, Z), \widehat{U}^u_{\mathcal{V}}(Y \mid X))$. -/
noncomputable def empVUtility {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (V : Set (X × Option Z → C)) : ℝ :=
  max (empVUtilityRaw u x y z V) (empVUtilityBase u x y V)

/-- Definitional unfolding of `empVUtility`. -/
theorem empVUtility_def {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (V : Set (X × Option Z → C)) :
    empVUtility u x y z V = max (empVUtilityRaw u x y z V) (empVUtilityBase u x y V) := by rfl

/-- Clamped empirical conditional generalized $\mathcal{V}$-information
$\widehat{I}^u_{\mathcal{V}}(Z \to Y \mid X) =
\widehat{U}^u_{\mathcal{V}}(Y \mid X, Z) - \widehat{U}^u_{\mathcal{V}}(Y \mid X)$. -/
noncomputable def empGenVInfo {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (V : Set (X × Option Z → C)) : ℝ :=
  empVUtility u x y z V - empVUtilityBase u x y V

/-- Definitional unfolding of `empGenVInfo`. -/
theorem empGenVInfo_def {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (V : Set (X × Option Z → C)) :
    empGenVInfo u x y z V = empVUtility u x y z V - empVUtilityBase u x y V := by rfl

/-- Empirical baseline generalized $\mathcal{V}$-utility of the empty family equals `0`. -/
@[simp] theorem empVUtilityBase_empty {X Y Z C : Type*} {n : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) : empVUtilityBase u x y (∅ : Set (X × Option Z → C)) = 0 := by
  simp [empVUtilityBase_def]

/-- Unclamped empirical informed generalized $\mathcal{V}$-utility of the empty family
equals `0`. -/
@[simp] theorem empVUtilityRaw_empty {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) :
    empVUtilityRaw u x y z (∅ : Set (X × Option Z → C)) = 0 := by
  simp [empVUtilityRaw_def]

/-- Clamped empirical informed generalized $\mathcal{V}$-utility of the empty family equals `0`. -/
@[simp] theorem empVUtility_empty {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) :
    empVUtility u x y z (∅ : Set (X × Option Z → C)) = 0 := by
  simp [empVUtility_def]

/-- Clamped empirical conditional generalized $\mathcal{V}$-information of the empty family
equals `0`. -/
@[simp] theorem empGenVInfo_empty {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) :
    empGenVInfo u x y z (∅ : Set (X × Option Z → C)) = 0 := by
  simp [empGenVInfo_def]

/-- Empirical baseline generalized $\mathcal{V}$-utility of a singleton `{d}`. -/
@[simp] theorem empVUtilityBase_singleton {X Y Z C : Type*} {n : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (d : X × Option Z → C) :
    empVUtilityBase u x y {d} = empUtilityBase u x y d := by
  simp [empVUtilityBase_def]

/-- Unclamped empirical informed generalized $\mathcal{V}$-utility of a singleton `{d}`. -/
@[simp] theorem empVUtilityRaw_singleton {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (d : X × Option Z → C) :
    empVUtilityRaw u x y z {d} = empUtility u x y z d := by
  simp [empVUtilityRaw_def]

/-- Clamped empirical informed generalized $\mathcal{V}$-utility of a singleton `{d}`. -/
@[simp] theorem empVUtility_singleton {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (d : X × Option Z → C) :
    empVUtility u x y z {d} = max (empUtility u x y z d) (empUtilityBase u x y d) := by
  simp [empVUtility_def]

/-- Clamped empirical conditional generalized $\mathcal{V}$-information of a singleton `{d}`. -/
@[simp] theorem empGenVInfo_singleton {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (d : X × Option Z → C) :
    empGenVInfo u x y z {d} = max (empUtility u x y z d - empUtilityBase u x y d) 0 := by
  rw [empGenVInfo_def, empVUtility_singleton, empVUtilityBase_singleton, ← max_sub_sub_right,
    sub_self]

end Definitions

/-! ### Empirical sample measure and population bridge -/

section SampleMeasureBridge

/-- Empirical sample measure
$\widehat{\mu}_{n, n_z} = \frac{1}{n n_z} \sum_{i=1}^n \sum_{j=1}^{n_z}
\delta_{(x_i, (y_i, z_{i, j}))}$ on `X × (Y × Z)`. -/
noncomputable def empSampleMeasure {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {n n_z : ℕ} (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z) :
    Measure (X × (Y × Z)) :=
  ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) * (n_z : ℝ≥0∞))) •
    ∑ i : Fin n, ∑ j : Fin n_z, Measure.dirac (x i, (y i, z i j))

/-- Definitional unfolding of `empSampleMeasure`. -/
theorem empSampleMeasure_def {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {n n_z : ℕ} (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z) :
    empSampleMeasure x y z =
      ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) * (n_z : ℝ≥0∞))) •
        ∑ i : Fin n, ∑ j : Fin n_z, Measure.dirac (x i, (y i, z i j)) := by rfl

/-- The empirical sample measure on an empty primary sample (`n = 0`) is zero. -/
@[simp]
theorem empSampleMeasure_zero_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {n_z : ℕ} (x : Fin 0 → X) (y : Fin 0 → Y) (z : Fin 0 → Fin n_z → Z) :
    empSampleMeasure x y z = 0 := by
  simp [empSampleMeasure_def]

/-- The empirical sample measure with zero auxiliary samples (`n_z = 0`) is zero. -/
@[simp]
theorem empSampleMeasure_zero_right {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin 0 → Z) :
    empSampleMeasure x y z = 0 := by
  simp [empSampleMeasure_def]

/-- When `0 < n` and `0 < n_z`, `empSampleMeasure x y z` is a probability measure on
`X × (Y × Z)`. -/
theorem isProbabilityMeasure_empSampleMeasure {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {n n_z : ℕ} (hn : 0 < n) (hnz : 0 < n_z)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z) :
    IsProbabilityMeasure (empSampleMeasure x y z) where
  measure_univ := by
    rw [empSampleMeasure_def, smul_apply, smul_eq_mul]
    simp only [sum_apply, measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hc0 : (n : ℝ≥0∞) * (n_z : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hnz.ne')
    have hctop : (n : ℝ≥0∞) * (n_z : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top n_z)
    exact ENNReal.div_mul_cancel hc0 hctop

/-- For all sample sizes `n` and `n_z`, `empSampleMeasure x y z` is a finite measure. -/
theorem isFiniteMeasure_empSampleMeasure {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {n n_z : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z) :
    IsFiniteMeasure (empSampleMeasure x y z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empSampleMeasure_zero_left]; infer_instance
  · rcases Nat.eq_zero_or_pos n_z with rfl | hnz
    · rw [empSampleMeasure_zero_right]; infer_instance
    · have : IsProbabilityMeasure (empSampleMeasure x y z) :=
        isProbabilityMeasure_empSampleMeasure hn hnz x y z
      infer_instance

attribute [instance] isFiniteMeasure_empSampleMeasure

private lemma integral_empSampleMeasure {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {n n_z : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    (f : X × (Y × Z) → ℝ) (hf : Measurable f) :
    ∫ p, f p ∂(empSampleMeasure x y z) =
      (1 / ((n : ℝ) * (n_z : ℝ))) * ∑ i : Fin n, ∑ j : Fin n_z, f (x i, (y i, z i j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empSampleMeasure_zero_left, integral_zero_measure]; simp
  · rcases Nat.eq_zero_or_pos n_z with rfl | hnz
    · rw [empSampleMeasure_zero_right, integral_zero_measure]; simp
    · have hstr : StronglyMeasurable f := hf.stronglyMeasurable
      have hint_ij : ∀ (i : Fin n) (j : Fin n_z),
          Integrable f (Measure.dirac (x i, (y i, z i j))) :=
        fun i j ↦ integrable_dirac' hstr (by simp)
      have hint_i : ∀ i : Fin n,
          Integrable f (∑ j : Fin n_z, Measure.dirac (x i, (y i, z i j))) :=
        fun i ↦ integrable_finsetSum_measure.2 fun j _ ↦ hint_ij i j
      rw [empSampleMeasure_def, integral_smul_measure,
        integral_finsetSum_measure fun i _ ↦ hint_i i]
      simp_rw [integral_finsetSum_measure fun j _ ↦ hint_ij _ j, integral_dirac' f _ hstr]
      rw [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma inv_mul_natCast_sum_const {n n_z : ℕ} (hnz : 0 < n_z) (f : Fin n → ℝ) :
    (1 / ((n : ℝ) * (n_z : ℝ))) * ∑ i : Fin n, ∑ _ : Fin n_z, f i =
      (1 / (n : ℝ)) * ∑ i : Fin n, f i := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← mul_assoc]
  congr 1
  rw [one_div, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hnz.ne'),
    mul_one]

/-- Under the empirical sample measure $\widehat{\mu}_{n, n_z}$ with `0 < n_z`, the population
conditional baseline decoder utility equals the empirical baseline decoder utility
$\widehat{U}^u(d; X)$. -/
theorem condDecoderUtilityBase_empSampleMeasure_eq {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n n_z : ℕ} (hnz : 0 < n_z) (u : Y × C → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    (d : X × Option Z → C)
    (hmeas : Measurable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, none)))) :
    condDecoderUtilityBase u (empSampleMeasure x y z) d = empUtilityBase u x y d := by
  rw [condDecoderUtilityBase_def, integral_empSampleMeasure x y z _ hmeas, empUtilityBase_def]
  exact inv_mul_natCast_sum_const hnz fun i ↦ u (y i, d (x i, none))

/-- Under the empirical sample measure $\widehat{\mu}_{n, n_z}$, the population conditional
informed decoder utility equals the empirical informed decoder utility $\widehat{U}^u(d; X, Z)$. -/
theorem condDecoderUtility_empSampleMeasure_eq {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n n_z : ℕ} (u : Y × C → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    (d : X × Option Z → C)
    (hmeas : Measurable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2)))) :
    condDecoderUtility u (empSampleMeasure x y z) d = empUtility u x y z d := by
  rw [condDecoderUtility_def, integral_empSampleMeasure x y z _ hmeas, empUtility_def]

/-- Under the empirical sample measure $\widehat{\mu}_{n, n_z}$ with `0 < n_z`, the population
conditional baseline generalized $\mathcal{V}$-utility equals
$\widehat{U}^u_{\mathcal{V}}(Y \mid X)$. -/
theorem condGenVUtilityBase_empSampleMeasure_eq {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n n_z : ℕ} (hnz : 0 < n_z) (u : Y × C → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)}
    (hmeas : ∀ d ∈ V, Measurable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, none)))) :
    condGenVUtilityBase u (empSampleMeasure x y z) V = empVUtilityBase u x y V := by
  rw [condGenVUtilityBase_def, empVUtilityBase_def]
  congr 1
  exact Set.image_congr fun d hd ↦
    condDecoderUtilityBase_empSampleMeasure_eq hnz u x y z d (hmeas d hd)

/-- Under the empirical sample measure $\widehat{\mu}_{n, n_z}$, the population conditional
informed generalized $\mathcal{V}$-utility equals the unclamped empirical $\mathcal{V}$-utility
$\widehat{U}^{*u}_{\mathcal{V}}(Y \mid X, Z)$. -/
theorem condGenVUtilityRaw_empSampleMeasure_eq {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n n_z : ℕ} (u : Y × C → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)}
    (hmeas : ∀ d ∈ V, Measurable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2)))) :
    condGenVUtility u (empSampleMeasure x y z) V = empVUtilityRaw u x y z V := by
  rw [condGenVUtility_def, empVUtilityRaw_def]
  congr 1
  exact Set.image_congr fun d hd ↦
    condDecoderUtility_empSampleMeasure_eq u x y z d (hmeas d hd)

private lemma measurable_base_integrand {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace C]
    {u : Y × C → ℝ} (hu : Measurable u) {d : X × Option Z → C} (hd : Measurable d) :
    Measurable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, none))) :=
  hu.comp ((measurable_fst.comp measurable_snd).prodMk
    (hd.comp (measurable_fst.prodMk measurable_const)))

private lemma measurable_informed_integrand {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace C]
    {u : Y × C → ℝ} (hu : Measurable u) {d : X × Option Z → C} (hd : Measurable d) :
    Measurable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2))) :=
  hu.comp ((measurable_fst.comp measurable_snd).prodMk
    (hd.comp (measurable_fst.prodMk (Option.measurable_some.comp
      (measurable_snd.comp measurable_snd)))))

/-- Measurable-`C` specialization of `condDecoderUtilityBase_empSampleMeasure_eq`. -/
theorem condDecoderUtilityBase_empSampleMeasure_eq_of_measurable {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace C]
    {n n_z : ℕ} (hnz : 0 < n_z) {u : Y × C → ℝ} (hu : Measurable u)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {d : X × Option Z → C} (hd : Measurable d) :
    condDecoderUtilityBase u (empSampleMeasure x y z) d = empUtilityBase u x y d :=
  condDecoderUtilityBase_empSampleMeasure_eq hnz u x y z d (measurable_base_integrand hu hd)

/-- Measurable-`C` specialization of `condDecoderUtility_empSampleMeasure_eq`. -/
theorem condDecoderUtility_empSampleMeasure_eq_of_measurable {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace C]
    {n n_z : ℕ} {u : Y × C → ℝ} (hu : Measurable u)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {d : X × Option Z → C} (hd : Measurable d) :
    condDecoderUtility u (empSampleMeasure x y z) d = empUtility u x y z d :=
  condDecoderUtility_empSampleMeasure_eq u x y z d (measurable_informed_integrand hu hd)

/-- Measurable-`C` specialization of `condGenVUtilityBase_empSampleMeasure_eq`. -/
theorem condGenVUtilityBase_empSampleMeasure_eq_of_measurable {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace C]
    {n n_z : ℕ} (hnz : 0 < n_z) {u : Y × C → ℝ} (hu : Measurable u)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)} (hV : ∀ d ∈ V, Measurable d) :
    condGenVUtilityBase u (empSampleMeasure x y z) V = empVUtilityBase u x y V :=
  condGenVUtilityBase_empSampleMeasure_eq hnz u x y z fun d hd ↦
    measurable_base_integrand hu (hV d hd)

/-- Measurable-`C` specialization of `condGenVUtilityRaw_empSampleMeasure_eq`. -/
theorem condGenVUtilityRaw_empSampleMeasure_eq_of_measurable {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace C]
    {n n_z : ℕ} {u : Y × C → ℝ} (hu : Measurable u)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)} (hV : ∀ d ∈ V, Measurable d) :
    condGenVUtility u (empSampleMeasure x y z) V = empVUtilityRaw u x y z V :=
  condGenVUtilityRaw_empSampleMeasure_eq u x y z fun d hd ↦
    measurable_informed_integrand hu (hV d hd)

end SampleMeasureBridge

/-! ### Nonnegativity, optional-ignorance invariance, and boundedness -/

section Properties

/-- Clamped empirical conditional generalized $\mathcal{V}$-information is unconditionally
nonnegative. -/
theorem empGenVInfo_nonneg {X Y Z C : Type*} {n n_z : ℕ} (u : Y × C → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    (V : Set (X × Option Z → C)) :
    0 ≤ empGenVInfo u x y z V := by
  rw [empGenVInfo_def, empVUtility_def]
  exact sub_nonneg.2 (le_max_right _ _)

private lemma empUtilityBase_image_subset_of_hasCondOptionalIgnorance {X Y Z C : Type*}
    {n n_z : ℕ} (hnz : 0 < n_z) (u : Y × C → ℝ) (x : Fin n → X) (y : Fin n → Y)
    (z : Fin n → Fin n_z → Z) {V : Set (X × Option Z → C)}
    (hopt : HasCondOptionalIgnorance V) :
    empUtilityBase u x y '' V ⊆ empUtility u x y z '' V := by
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨d', hd', hprop⟩ := hopt d hd none
  refine ⟨d', hd', ?_⟩
  rw [empUtility_def, empUtilityBase_def]
  have hsum : ∀ i : Fin n,
      (∑ j : Fin n_z, u (y i, d' (x i, some (z i j)))) =
        ∑ _ : Fin n_z, u (y i, d (x i, none)) := by
    intro i
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hprop (x i) (z i j)).1]
  simp_rw [hsum]
  exact inv_mul_natCast_sum_const hnz fun i ↦ u (y i, d (x i, none))

/-- Under conditional optional ignorance and `0 < n_z`, the unclamped empirical informed
$\mathcal{V}$-utility dominates the empirical baseline $\mathcal{V}$-utility. -/
theorem empVUtilityBase_le_raw_of_hasCondOptionalIgnorance {X Y Z C : Type*}
    {n n_z : ℕ} (hnz : 0 < n_z) (u : Y × C → ℝ) (x : Fin n → X) (y : Fin n → Y)
    (z : Fin n → Fin n_z → Z) {V : Set (X × Option Z → C)} (hV : V.Nonempty)
    (hopt : HasCondOptionalIgnorance V) (hbdd : BddAbove (empUtility u x y z '' V)) :
    empVUtilityBase u x y V ≤ empVUtilityRaw u x y z V :=
  csSup_le_csSup hbdd (hV.image _)
    (empUtilityBase_image_subset_of_hasCondOptionalIgnorance hnz u x y z hopt)

/-- Under conditional optional ignorance and `0 < n_z`, clamping has no effect:
$\widehat{U}^u_{\mathcal{V}}(Y \mid X, Z) = \widehat{U}^{*u}_{\mathcal{V}}(Y \mid X, Z)$. -/
theorem empVUtility_eq_raw_of_hasCondOptionalIgnorance {X Y Z C : Type*}
    {n n_z : ℕ} (hnz : 0 < n_z) (u : Y × C → ℝ) (x : Fin n → X) (y : Fin n → Y)
    (z : Fin n → Fin n_z → Z) {V : Set (X × Option Z → C)} (hV : V.Nonempty)
    (hopt : HasCondOptionalIgnorance V) (hbdd : BddAbove (empUtility u x y z '' V)) :
    empVUtility u x y z V = empVUtilityRaw u x y z V :=
  max_eq_left (empVUtilityBase_le_raw_of_hasCondOptionalIgnorance hnz u x y z hV hopt hbdd)

/-- Under conditional optional ignorance and `0 < n_z`, the clamped empirical generalized
$\mathcal{V}$-information equals the population conditional generalized $\mathcal{V}$-information
evaluated at the empirical sample measure $\widehat{\mu}_{n, n_z}$. -/
theorem empGenVInfo_eq_condGenVInfo_of_hasCondOptionalIgnorance {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n n_z : ℕ} (hnz : 0 < n_z) (u : Y × C → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) (hopt : HasCondOptionalIgnorance V)
    (hbdd : BddAbove (empUtility u x y z '' V))
    (hmeas_base : ∀ d ∈ V, Measurable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, none))))
    (hmeas : ∀ d ∈ V, Measurable (fun p : X × (Y × Z) ↦ u (p.2.1, d (p.1, some p.2.2)))) :
    empGenVInfo u x y z V = condGenVInfo u (empSampleMeasure x y z) V := by
  rw [empGenVInfo_def, empVUtility_eq_raw_of_hasCondOptionalIgnorance hnz u x y z hV hopt hbdd,
    ← condGenVUtilityRaw_empSampleMeasure_eq u x y z hmeas,
    ← condGenVUtilityBase_empSampleMeasure_eq hnz u x y z hmeas_base, condGenVInfo_def]

/-- Measurable-`C` specialization of `empGenVInfo_eq_condGenVInfo_of_hasCondOptionalIgnorance`. -/
theorem empGenVInfo_eq_condGenVInfo_of_measurable {X Y Z C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace C]
    {n n_z : ℕ} (hnz : 0 < n_z) {u : Y × C → ℝ} (hu : Measurable u)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) (hopt : HasCondOptionalIgnorance V)
    (hbdd : BddAbove (empUtility u x y z '' V)) (hV_meas : ∀ d ∈ V, Measurable d) :
    empGenVInfo u x y z V = condGenVInfo u (empSampleMeasure x y z) V :=
  empGenVInfo_eq_condGenVInfo_of_hasCondOptionalIgnorance hnz u x y z hV hopt hbdd
    (fun d hd ↦ measurable_base_integrand hu (hV_meas d hd))
    (fun d hd ↦ measurable_informed_integrand hu (hV_meas d hd))

/-- Boundedness above of empirical baseline decoder utilities under a pointwise utility upper
bound. -/
theorem bddAbove_empUtilityBase_of_le {X Y Z C : Type*} {n : ℕ} {u : Y × C → ℝ} {b : ℝ}
    (hu : ∀ y c, u (y, c) ≤ b) (x : Fin n → X) (y : Fin n → Y)
    (V : Set (X × Option Z → C)) :
    BddAbove (empUtilityBase u x y '' V) := by
  refine ⟨max b 0, ?_⟩
  rintro _ ⟨d, _, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [empUtilityBase_def]
    have hsum : ∑ i : Fin n, u (y i, d (x i, none)) ≤ (n : ℝ) * b :=
      (Finset.sum_le_sum fun i _ ↦ hu (y i) (d (x i, none))).trans_eq (by simp)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (1 / (n : ℝ)) * ∑ i : Fin n, u (y i, d (x i, none))
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * b) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = b := by field_simp [hn_pos.ne']
      _ ≤ max b 0 := le_max_left b 0

/-- Boundedness above of empirical informed decoder utilities under a pointwise utility upper
bound. -/
theorem bddAbove_empUtility_of_le {X Y Z C : Type*} {n n_z : ℕ} {u : Y × C → ℝ} {b : ℝ}
    (hu : ∀ y c, u (y, c) ≤ b) (x : Fin n → X) (y : Fin n → Y)
    (z : Fin n → Fin n_z → Z) (V : Set (X × Option Z → C)) :
    BddAbove (empUtility u x y z '' V) := by
  refine ⟨max b 0, ?_⟩
  rintro _ ⟨d, _, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos n_z with rfl | hnz
    · simp
    · rw [empUtility_def]
      have hsum_i : ∀ i : Fin n,
          ∑ j : Fin n_z, u (y i, d (x i, some (z i j))) ≤ (n_z : ℝ) * b := fun i ↦
        (Finset.sum_le_sum fun j _ ↦ hu (y i) (d (x i, some (z i j)))).trans_eq (by simp)
      have hsum : ∑ i : Fin n, ∑ j : Fin n_z, u (y i, d (x i, some (z i j))) ≤
          (n : ℝ) * ((n_z : ℝ) * b) :=
        (Finset.sum_le_sum fun i _ ↦ hsum_i i).trans_eq (by simp)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hnz_pos : (0 : ℝ) < n_z := Nat.cast_pos.mpr hnz
      calc (1 / ((n : ℝ) * (n_z : ℝ))) *
            ∑ i : Fin n, ∑ j : Fin n_z, u (y i, d (x i, some (z i j)))
          ≤ (1 / ((n : ℝ) * (n_z : ℝ))) * ((n : ℝ) * ((n_z : ℝ) * b)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = b := by field_simp [hn_pos.ne', hnz_pos.ne']
        _ ≤ max b 0 := le_max_left b 0

private lemma empUtilityBase_mem_Icc {X Y Z C : Type*} {n : ℕ} (hn : 0 < n) {u : Y × C → ℝ}
    {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b) (x : Fin n → X) (y : Fin n → Y)
    (d : X × Option Z → C) :
    empUtilityBase u x y d ∈ Set.Icc a b := by
  rw [empUtilityBase_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlow : (n : ℝ) * a ≤ ∑ i : Fin n, u (y i, d (x i, none)) :=
    (by simp : (n : ℝ) * a = ∑ _ : Fin n, a).trans_le
      (Finset.sum_le_sum fun i _ ↦ (hu (y i) (d (x i, none))).1)
  have hhigh : ∑ i : Fin n, u (y i, d (x i, none)) ≤ (n : ℝ) * b :=
    (Finset.sum_le_sum fun i _ ↦ (hu (y i) (d (x i, none))).2).trans_eq (by simp)
  refine ⟨?_, ?_⟩
  · calc a = (1 / (n : ℝ)) * ((n : ℝ) * a) := by field_simp [hn_pos.ne']
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, u (y i, d (x i, none)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · calc (1 / (n : ℝ)) * ∑ i : Fin n, u (y i, d (x i, none))
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * b) := mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = b := by field_simp [hn_pos.ne']

private lemma empUtility_mem_Icc {X Y Z C : Type*} {n n_z : ℕ} (hn : 0 < n) (hnz : 0 < n_z)
    {u : Y × C → ℝ} {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b) (x : Fin n → X)
    (y : Fin n → Y) (z : Fin n → Fin n_z → Z) (d : X × Option Z → C) :
    empUtility u x y z d ∈ Set.Icc a b := by
  rw [empUtility_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnz_pos : (0 : ℝ) < n_z := Nat.cast_pos.mpr hnz
  have hlow : (n : ℝ) * ((n_z : ℝ) * a) ≤
      ∑ i : Fin n, ∑ j : Fin n_z, u (y i, d (x i, some (z i j))) :=
    (by simp : (n : ℝ) * ((n_z : ℝ) * a) = ∑ _ : Fin n, ∑ _ : Fin n_z, a).trans_le
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (hu (y i) (d (x i, some (z i j)))).1)
  have hhigh_i : ∀ i : Fin n,
      ∑ j : Fin n_z, u (y i, d (x i, some (z i j))) ≤ (n_z : ℝ) * b := fun i ↦
    (Finset.sum_le_sum fun j _ ↦ (hu (y i) (d (x i, some (z i j)))).2).trans_eq (by simp)
  have hhigh : ∑ i : Fin n, ∑ j : Fin n_z, u (y i, d (x i, some (z i j))) ≤
      (n : ℝ) * ((n_z : ℝ) * b) :=
    (Finset.sum_le_sum fun i _ ↦ hhigh_i i).trans_eq (by simp)
  refine ⟨?_, ?_⟩
  · calc a = (1 / ((n : ℝ) * (n_z : ℝ))) * ((n : ℝ) * ((n_z : ℝ) * a)) := by
          field_simp [hn_pos.ne', hnz_pos.ne']
      _ ≤ (1 / ((n : ℝ) * (n_z : ℝ))) *
            ∑ i : Fin n, ∑ j : Fin n_z, u (y i, d (x i, some (z i j))) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · calc (1 / ((n : ℝ) * (n_z : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin n_z, u (y i, d (x i, some (z i j)))
        ≤ (1 / ((n : ℝ) * (n_z : ℝ))) * ((n : ℝ) * ((n_z : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = b := by field_simp [hn_pos.ne', hnz_pos.ne']

private lemma sSup_image_mem_Icc_of_mem_Icc {α : Type*} (F : α → ℝ) {a b : ℝ} {V : Set α}
    (hV : V.Nonempty) (hF : ∀ d ∈ V, F d ∈ Set.Icc a b) :
    sSup (F '' V) ∈ Set.Icc a b := by
  obtain ⟨d₀, hd₀⟩ := hV
  have hbdd : BddAbove (F '' V) := ⟨b, fun _ ⟨d, hd, hx⟩ ↦ hx ▸ (hF d hd).2⟩
  exact ⟨(hF d₀ hd₀).1.trans (le_csSup hbdd ⟨d₀, hd₀, rfl⟩),
    csSup_le (Set.Nonempty.image F ⟨d₀, hd₀⟩) fun _ ⟨d, hd, hx⟩ ↦ hx ▸ (hF d hd).2⟩

/-- Range bound `empVUtilityBase u x y V ∈ [a, b]` when `u` takes values in `[a, b]`,
`0 < n`, and `V` is nonempty. -/
theorem empVUtilityBase_mem_Icc {X Y Z C : Type*} {n : ℕ} (hn : 0 < n) {u : Y × C → ℝ}
    {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b) (x : Fin n → X) (y : Fin n → Y)
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) :
    empVUtilityBase u x y V ∈ Set.Icc a b :=
  sSup_image_mem_Icc_of_mem_Icc (empUtilityBase u x y) hV fun d _ ↦
    empUtilityBase_mem_Icc hn hu x y d

/-- Range bound `empVUtilityRaw u x y z V ∈ [a, b]` when `u` takes values in `[a, b]`,
`0 < n`, `0 < n_z`, and `V` is nonempty. -/
theorem empVUtilityRaw_mem_Icc {X Y Z C : Type*} {n n_z : ℕ} (hn : 0 < n) (hnz : 0 < n_z)
    {u : Y × C → ℝ} {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) :
    empVUtilityRaw u x y z V ∈ Set.Icc a b :=
  sSup_image_mem_Icc_of_mem_Icc (empUtility u x y z) hV fun d _ ↦
    empUtility_mem_Icc hn hnz hu x y z d

/-- Range bound `empVUtility u x y z V ∈ [a, b]` when `u` takes values in `[a, b]`,
`0 < n`, `0 < n_z`, and `V` is nonempty. -/
theorem empVUtility_mem_Icc {X Y Z C : Type*} {n n_z : ℕ} (hn : 0 < n) (hnz : 0 < n_z)
    {u : Y × C → ℝ} {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) :
    empVUtility u x y z V ∈ Set.Icc a b := by
  have hraw := empVUtilityRaw_mem_Icc hn hnz hu x y z hV
  have hbase := empVUtilityBase_mem_Icc hn hu x y hV
  rw [empVUtility_def]
  exact ⟨le_max_of_le_left hraw.1, max_le hraw.2 hbase.2⟩

/-- Range bound `empGenVInfo u x y z V ∈ [0, b - a]` when `u` takes values in `[a, b]`,
`0 < n`, `0 < n_z`, and `V` is nonempty. -/
theorem empGenVInfo_mem_Icc {X Y Z C : Type*} {n n_z : ℕ} (hn : 0 < n) (hnz : 0 < n_z)
    {u : Y × C → ℝ} {a b : ℝ} (hu : ∀ y c, u (y, c) ∈ Set.Icc a b)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Fin n_z → Z)
    {V : Set (X × Option Z → C)} (hV : V.Nonempty) :
    empGenVInfo u x y z V ∈ Set.Icc 0 (b - a) := by
  refine ⟨empGenVInfo_nonneg u x y z V, ?_⟩
  rw [empGenVInfo_def]
  have hup := (empVUtility_mem_Icc hn hnz hu x y z hV).2
  have hlow := (empVUtilityBase_mem_Icc hn hu x y hV).1
  linarith

/-- Non-vacuity witness: there exist positive sample sizes `n`, `n_z`, `Bool`-valued samples,
and a nonempty conditional decoder family satisfying conditional optional ignorance with strictly
positive empirical generalized $\mathcal{V}$-information under `accuracyUtility`. -/
theorem exists_empGenVInfo_pos :
    ∃ (n n_z : ℕ) (x : Fin n → Bool) (y : Fin n → Bool) (z : Fin n → Fin n_z → Bool)
      (V : Set (Bool × Option Bool → Bool)),
      0 < n ∧ 0 < n_z ∧ V.Nonempty ∧ HasCondOptionalIgnorance V ∧
        0 < empGenVInfo accuracyUtility x y z V := by
  let x : Fin 2 → Bool := fun _ ↦ false
  let y : Fin 2 → Bool := fun i ↦ decide (i.1 = 1)
  let z : Fin 2 → Fin 1 → Bool := fun i _ ↦ decide (i.1 = 1)
  let V : Set (Bool × Option Bool → Bool) := Set.univ
  refine ⟨2, 1, x, y, z, V, by norm_num, by norm_num, Set.univ_nonempty,
    hasCondOptionalIgnorance_univ Bool Bool Bool, ?_⟩
  have hbase_d : ∀ d : Bool × Option Bool → Bool, empUtilityBase accuracyUtility x y d = 1 / 2 := by
    intro d
    rw [empUtilityBase_def, Fin.sum_univ_two]
    dsimp only [x, y]
    cases hd : d (false, none) <;> simp [accuracyUtility_apply]
  have himg_base : empUtilityBase accuracyUtility x y '' V = {1 / 2} := by
    ext r; simp only [V, Set.mem_image, Set.mem_univ, true_and, hbase_d, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨fun _ ↦ false, hr.symm⟩⟩
  have hbase : empVUtilityBase accuracyUtility x y V = 1 / 2 := by
    rw [empVUtilityBase_def, himg_base, csSup_singleton]
  let d_opt : Bool × Option Bool → Bool := fun p ↦ match p.2 with | some b => b | none => false
  have hopt_val : empUtility accuracyUtility x y z d_opt = 1 := by
    rw [empUtility_def, Fin.sum_univ_two]; dsimp only [x, y, z, d_opt]
    simp [accuracyUtility_apply]; norm_num
  have hbdd : BddAbove (empUtility accuracyUtility x y z '' V) :=
    bddAbove_empUtility_of_le (b := 1)
      (fun y c ↦ by rw [accuracyUtility_apply]; split_ifs <;> norm_num) x y z V
  have hraw_ge : 1 ≤ empVUtilityRaw accuracyUtility x y z V :=
    hopt_val ▸ le_csSup hbdd ⟨d_opt, Set.mem_univ _, rfl⟩
  rw [empGenVInfo_def, empVUtility_def, hbase]
  linarith [le_max_left (empVUtilityRaw accuracyUtility x y z V) (1 / 2)]

/-- Separation witness: when conditional optional ignorance fails, the unclamped empirical
informed $\mathcal{V}$-utility can be strictly smaller than the empirical baseline
$\mathcal{V}$-utility, whereas the clamped empirical generalized $\mathcal{V}$-information
remains nonnegative. -/
theorem exists_empVUtilityRaw_lt_base :
    ∃ (n n_z : ℕ) (x : Fin n → Bool) (y : Fin n → Bool) (z : Fin n → Fin n_z → Bool)
      (V : Set (Bool × Option Bool → Bool)),
      0 < n ∧ 0 < n_z ∧ V.Nonempty ∧
        empVUtilityRaw accuracyUtility x y z V < empVUtilityBase accuracyUtility x y V ∧
        0 ≤ empGenVInfo accuracyUtility x y z V := by
  let x : Fin 1 → Bool := fun _ ↦ false
  let y : Fin 1 → Bool := fun _ ↦ false
  let z : Fin 1 → Fin 1 → Bool := fun _ _ ↦ false
  let d₀ : Bool × Option Bool → Bool := fun p ↦ match p.2 with | some b => !b | none => false
  refine ⟨1, 1, x, y, z, {d₀}, by norm_num, by norm_num, Set.singleton_nonempty d₀, ?_,
    empGenVInfo_nonneg accuracyUtility x y z {d₀}⟩
  simp only [empVUtilityRaw_singleton, empVUtilityBase_singleton, empUtility_def,
    empUtilityBase_def]
  dsimp only [x, y, z, d₀]
  simp [accuracyUtility_apply]

end Properties

end PaperLib.InformationTheory
