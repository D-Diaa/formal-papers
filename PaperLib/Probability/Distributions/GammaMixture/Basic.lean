module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.HasLaw

/-!
# Finite Gamma / Erlang Mixture Distributions

This module develops finite convex mixtures of Gamma / Erlang distributions on `(0, ∞)`
parameterized by a finite index type `ι`, nonnegative weights `weight : ι → ℝ` summing to `1`,
positive scale parameters `scale : ι → ℝ`, and positive integer shape parameters `shape : ι → ℕ`.

## Main declarations

- `ProbabilityTheory.IsGammaMixture`: validity predicate requiring nonnegative weights summing to
  `1`, strictly positive scales, and integer shapes `≥ 1`, with `isGammaMixture_def` and
  `isGammaMixture_iff`.
- `ProbabilityTheory.gammaMixturePDFReal`, `ProbabilityTheory.gammaMixturePDF`,
  `ProbabilityTheory.gammaMixtureMeasure`: real- and `ℝ≥0∞`-valued mixture densities and the
  associated Lebesgue `withDensity` Borel measure on `ℝ`, with `_def`, `_of_pos`, `_of_nonpos`, and
  `_of_not_isGammaMixture` evaluation lemmas.
- `ProbabilityTheory.gammaMixtureCDF`, `ProbabilityTheory.gammaMixtureSurvival`: closed-form
  cumulative distribution and survival functions expressed via `TauCeti.regularizedGamma` and
  `Real.regularizedUpperGamma`, with complement identity
  `gammaMixtureCDF_add_gammaMixtureSurvival` and continuity `continuous_cdf_gammaMixtureMeasure`.
- `ProbabilityTheory.isProbabilityMeasure_gammaMixtureMeasure`,
  `ProbabilityTheory.gammaMixtureMeasure_eq_withDensity`,
  `ProbabilityTheory.gammaMixtureMeasure_eq_sum`, `ProbabilityTheory.ae_pos_gammaMixtureMeasure`,
  `ProbabilityTheory.integral_gammaMixturePDFReal_eq_one`,
  `ProbabilityTheory.integral_gammaMixtureMeasure_eq`,
  `ProbabilityTheory.integral_gammaMixtureMeasure_eq_sum`,
  `ProbabilityTheory.hasPDF_of_hasLaw_gammaMixtureMeasure`,
  `ProbabilityTheory.pdf_eq_gammaMixturePDF_of_hasLaw_gammaMixtureMeasure`,
  `ProbabilityTheory.nullSingletonClass_gammaMixtureMeasure`,
  `ProbabilityTheory.cdf_gammaMixtureMeasure_eq`,
  `ProbabilityTheory.measureReal_Ioi_gammaMixtureMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_gt_of_gammaMixture`,
  `ProbabilityTheory.HasLaw.measureReal_le_of_gammaMixture`,
  `ProbabilityTheory.HasLaw.measureReal_lt_of_gammaMixture`: probabilistic and random-variable
  APIs.
- `ProbabilityTheory.witness_gammaMixture_finTwo`,
  `ProbabilityTheory.not_isGammaMixture_zero_scale`: active concrete `Fin 2` mixture witness and
  parameter-positivity sharpness witness.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section PrivateHelpers

private lemma continuousOn_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_finsetSum {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finsetSum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

end PrivateHelpers

section MixturePredicate

/-- Predicate characterizing valid finite Gamma / Erlang mixture parameters: nonnegative weights
summing to `1`, strictly positive scale parameters, and positive integer shape parameters `≥ 1`.
-/
def IsGammaMixture {ι : Type*} [Fintype ι] (weight scale : ι → ℝ) (shape : ι → ℕ) : Prop :=
  (∀ k, 0 ≤ weight k) ∧ (∑ k, weight k = 1) ∧ (∀ k, 0 < scale k) ∧ (∀ k, 1 ≤ shape k)

/-- Unfolding lemma for `ProbabilityTheory.IsGammaMixture`. -/
theorem isGammaMixture_def {ι : Type*} [Fintype ι] (weight scale : ι → ℝ) (shape : ι → ℕ) :
    IsGammaMixture weight scale shape =
      ((∀ k, 0 ≤ weight k) ∧ (∑ k, weight k = 1) ∧ (∀ k, 0 < scale k) ∧ (∀ k, 1 ≤ shape k)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsGammaMixture`. -/
@[grind =]
theorem isGammaMixture_iff {ι : Type*} [Fintype ι] {weight scale : ι → ℝ} {shape : ι → ℕ} :
    IsGammaMixture weight scale shape ↔
      (∀ k, 0 ≤ weight k) ∧ (∑ k, weight k = 1) ∧ (∀ k, 0 < scale k) ∧ (∀ k, 1 ≤ shape k) := by
  rfl

/-- Every mixture weight in a valid Gamma mixture is nonnegative. -/
theorem IsGammaMixture.nonneg {ι : Type*} [Fintype ι] {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) (k : ι) : 0 ≤ weight k := by
  exact h.1 k

/-- The weights of a valid Gamma mixture sum to `1`. -/
theorem IsGammaMixture.sum_eq_one {ι : Type*} [Fintype ι] {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) : ∑ k, weight k = 1 := by
  exact h.2.1

/-- Every component scale parameter in a valid Gamma mixture is strictly positive. -/
theorem IsGammaMixture.scale_pos {ι : Type*} [Fintype ι] {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) (k : ι) : 0 < scale k := by
  exact h.2.2.1 k

/-- Every component integer shape parameter in a valid Gamma mixture is at least `1`. -/
theorem IsGammaMixture.one_le_shape {ι : Type*} [Fintype ι] {weight scale : ι → ℝ}
    {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) (k : ι) : 1 ≤ shape k := by
  exact h.2.2.2 k

/-- Every component shape parameter in a valid Gamma mixture is positive as a real number. -/
theorem IsGammaMixture.shape_pos {ι : Type*} [Fintype ι] {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) (k : ι) : (0 : ℝ) < (shape k : ℝ) := by
  exact Nat.cast_pos.mpr (h.one_le_shape k)

/-- The index type of a valid Gamma mixture is nonempty. -/
theorem IsGammaMixture.nonempty {ι : Type*} [Fintype ι] {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) : Nonempty ι := by
  by_contra! hempty
  have hsum : ∑ k : ι, weight k = 0 := by simp
  linarith [h.sum_eq_one]

end MixturePredicate

section DensitiesAndMeasure

/-- Real-valued probability density function of a finite Gamma / Erlang mixture on `ℝ`, supported
on `(0, ∞)` and totalized to `0` outside `(0, ∞)` or when `IsGammaMixture` fails. -/
def gammaMixturePDFReal {ι : Type*} [Finite ι] (weight scale : ι → ℝ) (shape : ι → ℕ)
    (x : ℝ) : ℝ :=
  let _ : Fintype ι := Fintype.ofFinite ι
  @ite ℝ (IsGammaMixture weight scale shape ∧ 0 < x) (Classical.propDecidable _)
    (∑ k, weight k * gammaPDFReal (shape k : ℝ) (scale k)⁻¹ x) 0

/-- Unfolding lemma for `ProbabilityTheory.gammaMixturePDFReal`. -/
theorem gammaMixturePDFReal_def {ι : Type*} [Fintype ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) (x : ℝ) :
    gammaMixturePDFReal weight scale shape x =
      @ite ℝ (IsGammaMixture weight scale shape ∧ 0 < x) (Classical.propDecidable _)
        (∑ k, weight k * gammaPDFReal (shape k : ℝ) (scale k)⁻¹ x) 0 := by
  dsimp [gammaMixturePDFReal]
  have hinst : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [hinst]

/-- Evaluation of `gammaMixturePDFReal` at `x > 0` for valid mixture parameters. -/
@[simp, grind =]
theorem gammaMixturePDFReal_of_pos {ι : Type*} [Fintype ι] {weight scale : ι → ℝ}
    {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) {x : ℝ} (hx : 0 < x) :
    gammaMixturePDFReal weight scale shape x =
      ∑ k, weight k * gammaPDFReal (shape k : ℝ) (scale k)⁻¹ x := by
  rw [gammaMixturePDFReal_def, ite_eq_left ⟨h, hx⟩]

/-- Vanishing of `gammaMixturePDFReal` for `x ≤ 0`. -/
@[simp, grind =]
theorem gammaMixturePDFReal_of_nonpos {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) {x : ℝ} (hx : x ≤ 0) :
    gammaMixturePDFReal weight scale shape x = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [gammaMixturePDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hx) h.2]

/-- Vanishing of `gammaMixturePDFReal` when `IsGammaMixture` does not hold. -/
@[simp, grind =]
theorem gammaMixturePDFReal_of_not_isGammaMixture {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : ¬ IsGammaMixture weight scale shape) (x : ℝ) :
    gammaMixturePDFReal weight scale shape x = 0 := by
  rw [gammaMixturePDFReal_def, ite_eq_right fun hx ↦ h hx.1]

/-- `gammaMixturePDFReal` is nonnegative everywhere on `ℝ`. -/
theorem gammaMixturePDFReal_nonneg {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) (x : ℝ) :
    0 ≤ gammaMixturePDFReal weight scale shape x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [gammaMixturePDFReal_def]
  split_ifs with h
  · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (h.1.nonneg k)
      (gammaPDFReal_nonneg (h.1.shape_pos k) (inv_pos.mpr (h.1.scale_pos k)) x)
  · exact le_rfl

/-- `gammaMixturePDFReal` is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_gammaMixturePDFReal {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) :
    Measurable (gammaMixturePDFReal weight scale shape) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases h : IsGammaMixture weight scale shape
  · have heq : gammaMixturePDFReal weight scale shape = fun x : ℝ ↦
        if 0 < x then ∑ k, weight k * gammaPDFReal (shape k : ℝ) (scale k)⁻¹ x else 0 := by
      ext x
      by_cases hx : 0 < x
      · rw [gammaMixturePDFReal_of_pos h hx, ite_eq_left hx]
      · rw [gammaMixturePDFReal_of_nonpos weight scale shape (not_lt.mp hx), ite_eq_right hx]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_gammaPDFReal (shape k : ℝ) (scale k)⁻¹))
      measurable_const
  · rw [show gammaMixturePDFReal weight scale shape = fun _ ↦ 0 from
      funext (gammaMixturePDFReal_of_not_isGammaMixture h)]
    exact measurable_const

/-- `gammaMixturePDFReal` is continuous on `(0, ∞)` for all parameters. -/
theorem continuousOn_gammaMixturePDFReal_Ioi {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) :
    ContinuousOn (gammaMixturePDFReal weight scale shape) (Ioi 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases h : IsGammaMixture weight scale shape
  · refine ContinuousOn.congr ?_ fun x hx ↦ gammaMixturePDFReal_of_pos h (mem_Ioi.mp hx)
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (TauCeti.Probability.continuousOn_gammaPDFReal _ _)
  · refine ContinuousOn.congr continuousOn_const fun x _ ↦
      gammaMixturePDFReal_of_not_isGammaMixture h x

/-- `ℝ≥0∞`-valued density of a finite Gamma / Erlang mixture on `ℝ`. -/
def gammaMixturePDF {ι : Type*} [Finite ι] (weight scale : ι → ℝ) (shape : ι → ℕ)
    (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaMixturePDFReal weight scale shape x)

/-- Unfolding lemma for `ProbabilityTheory.gammaMixturePDF`. -/
theorem gammaMixturePDF_def {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) (x : ℝ) :
    gammaMixturePDF weight scale shape x =
      ENNReal.ofReal (gammaMixturePDFReal weight scale shape x) := by
  rfl

/-- Evaluation of `gammaMixturePDF` at `x > 0` for valid mixture parameters. -/
@[simp, grind =]
theorem gammaMixturePDF_of_pos {ι : Type*} [Fintype ι] {weight scale : ι → ℝ}
    {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) {x : ℝ} (hx : 0 < x) :
    gammaMixturePDF weight scale shape x =
      ENNReal.ofReal (∑ k, weight k * gammaPDFReal (shape k : ℝ) (scale k)⁻¹ x) := by
  rw [gammaMixturePDF_def, gammaMixturePDFReal_of_pos h hx]

/-- Vanishing of `gammaMixturePDF` for `x ≤ 0`. -/
@[simp, grind =]
theorem gammaMixturePDF_of_nonpos {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) {x : ℝ} (hx : x ≤ 0) :
    gammaMixturePDF weight scale shape x = 0 := by
  rw [gammaMixturePDF_def, gammaMixturePDFReal_of_nonpos weight scale shape hx, ENNReal.ofReal_zero]

/-- Vanishing of `gammaMixturePDF` when `IsGammaMixture` does not hold. -/
@[simp, grind =]
theorem gammaMixturePDF_of_not_isGammaMixture {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : ¬ IsGammaMixture weight scale shape) (x : ℝ) :
    gammaMixturePDF weight scale shape x = 0 := by
  rw [gammaMixturePDF_def, gammaMixturePDFReal_of_not_isGammaMixture h x, ENNReal.ofReal_zero]

/-- Real coercion of `gammaMixturePDF` recovers `gammaMixturePDFReal`. -/
@[simp]
theorem toReal_gammaMixturePDF {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) (x : ℝ) :
    (gammaMixturePDF weight scale shape x).toReal = gammaMixturePDFReal weight scale shape x := by
  exact ENNReal.toReal_ofReal (gammaMixturePDFReal_nonneg weight scale shape x)

/-- `gammaMixturePDF` is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_gammaMixturePDF {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) :
    Measurable (gammaMixturePDF weight scale shape) := by
  exact (measurable_gammaMixturePDFReal weight scale shape).ennreal_ofReal

/-- Borel measure on `ℝ` associated with a finite Gamma / Erlang mixture, totalized to `0` when
`IsGammaMixture` fails. -/
def gammaMixtureMeasure {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) : Measure ℝ :=
  volume.withDensity (gammaMixturePDF weight scale shape)

/-- Unfolding lemma for `ProbabilityTheory.gammaMixtureMeasure`. -/
theorem gammaMixtureMeasure_def {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) :
    gammaMixtureMeasure weight scale shape =
      volume.withDensity (gammaMixturePDF weight scale shape) := by
  rfl

/-- `gammaMixtureMeasure` vanishes when `IsGammaMixture` does not hold. -/
@[simp, grind =]
theorem gammaMixtureMeasure_of_not_isGammaMixture {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ} (h : ¬ IsGammaMixture weight scale shape) :
    gammaMixtureMeasure weight scale shape = 0 := by
  rw [gammaMixtureMeasure_def,
    show gammaMixturePDF weight scale shape = 0 from
      funext (gammaMixturePDF_of_not_isGammaMixture h),
    withDensity_zero]

/-- Presentation of `gammaMixtureMeasure` as Lebesgue measure weighted by
`ENNReal.ofReal ∘ gammaMixturePDFReal`. -/
theorem gammaMixtureMeasure_eq_withDensity {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) :
    gammaMixtureMeasure weight scale shape =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gammaMixturePDFReal weight scale shape x)) := by
  rfl

private lemma gammaMixturePDF_ae_eq_sum {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) :
    gammaMixturePDF weight scale shape =ᵐ[volume]
      fun x ↦ ∑ k, ENNReal.ofReal (weight k) * gammaPDF (shape k : ℝ) (scale k)⁻¹ x := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · rw [gammaMixturePDF_of_nonpos weight scale shape hx.le]
    symm
    exact Finset.sum_eq_zero fun k _ ↦ by rw [gammaPDF_of_neg hx, mul_zero]
  · rw [gammaMixturePDF_of_pos h hx,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (h.nonneg k)
        (gammaPDFReal_nonneg (h.shape_pos k) (inv_pos.mpr (h.scale_pos k)) x)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (h.nonneg k)]
    rfl

/-- Convex-combination decomposition of `gammaMixtureMeasure` into component `gammaMeasure`s. -/
theorem gammaMixtureMeasure_eq_sum {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) :
    gammaMixtureMeasure weight scale shape =
      ∑ k, ENNReal.ofReal (weight k) • gammaMeasure (shape k : ℝ) (scale k)⁻¹ := by
  ext s hs
  rw [gammaMixtureMeasure_def, withDensity_apply _ hs,
    lintegral_congr_ae (ae_restrict_of_ae (gammaMixturePDF_ae_eq_sum h)),
    lintegral_finsetSum (μ := volume.restrict s) Finset.univ
      (f := fun k x ↦ ENNReal.ofReal (weight k) * gammaPDF (shape k : ℝ) (scale k)⁻¹ x)
      (fun k _ ↦ measurable_const.mul (TauCeti.Probability.measurable_gammaPDF _ _)),
    finsetSum_measure_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, gammaMeasure, withDensity_apply _ hs,
    lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF _ _)]

/-- A valid finite Gamma / Erlang mixture measure is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gammaMixtureMeasure {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) :
    IsProbabilityMeasure (gammaMixtureMeasure weight scale shape) := by
  refine ⟨?_⟩
  rw [gammaMixtureMeasure_eq_sum h, finsetSum_measure_apply]
  have hprob : ∀ k, (gammaMeasure (shape k : ℝ) (scale k)⁻¹) univ = 1 := fun k ↦
    @measure_univ _ _ _ (isProbabilityMeasure_gammaMeasure
      (h.shape_pos k) (inv_pos.mpr (h.scale_pos k)))
  simp only [smul_apply, smul_eq_mul, hprob, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ h.nonneg k), h.sum_eq_one, ENNReal.ofReal_one]

/-- Every `gammaMixtureMeasure` is a finite measure (including the zero measure on invalid
parameters). -/
instance instIsFiniteMeasureGammaMixtureMeasure {ι : Type*} [Finite ι]
    (weight scale : ι → ℝ) (shape : ι → ℕ) :
    IsFiniteMeasure (gammaMixtureMeasure weight scale shape) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases h : IsGammaMixture weight scale shape
  · have hprob := isProbabilityMeasure_gammaMixtureMeasure h
    infer_instance
  · rw [gammaMixtureMeasure_of_not_isGammaMixture h]
    infer_instance

/-- Every `gammaMixtureMeasure` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassGammaMixtureMeasure {ι : Type*} [Finite ι]
    (weight scale : ι → ℝ) (shape : ι → ℕ) :
    NullSingletonClass (gammaMixtureMeasure weight scale shape) := by
  rw [gammaMixtureMeasure_def]
  infer_instance

/-- Explicit theorem witnessing `NullSingletonClass (gammaMixtureMeasure weight scale shape)`. -/
theorem nullSingletonClass_gammaMixtureMeasure {ι : Type*} [Finite ι]
    (weight scale : ι → ℝ) (shape : ι → ℕ) :
    NullSingletonClass (gammaMixtureMeasure weight scale shape) := by
  infer_instance

private lemma gammaMixtureMeasure_Iic_zero {ι : Type*} [Finite ι]
    (weight scale : ι → ℝ) (shape : ι → ℕ) :
    gammaMixtureMeasure weight scale shape (Iic 0) = 0 := by
  rw [gammaMixtureMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic
      (fun x hx ↦ gammaMixturePDF_of_nonpos weight scale shape hx),
    lintegral_zero]

/-- Samples from `gammaMixtureMeasure` are almost surely strictly positive. -/
theorem ae_pos_gammaMixtureMeasure {ι : Type*} [Finite ι]
    (weight scale : ι → ℝ) (shape : ι → ℕ) :
    ∀ᵐ x ∂gammaMixtureMeasure weight scale shape, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using gammaMixtureMeasure_Iic_zero weight scale shape

/-- `gammaMixtureMeasure` agrees with `volume.restrict (Ioi 0)` weighted by `gammaMixturePDF`. -/
theorem gammaMixtureMeasure_eq_withDensity_restrict_Ioi {ι : Type*} [Finite ι]
    (weight scale : ι → ℝ) (shape : ι → ℕ) :
    gammaMixtureMeasure weight scale shape =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (gammaMixturePDF weight scale shape) := by
  rw [← restrict_withDensity measurableSet_Ioi, ← gammaMixtureMeasure_def,
    Measure.restrict_eq_self_of_ae_mem (ae_pos_gammaMixtureMeasure weight scale shape)]

/-- `gammaMixturePDFReal` is Lebesgue integrable on `ℝ` for all parameters. -/
theorem integrable_gammaMixturePDFReal {ι : Type*} [Finite ι]
    (weight scale : ι → ℝ) (shape : ι → ℕ) :
    Integrable (gammaMixturePDFReal weight scale shape) := by
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (gammaMixtureMeasure_eq_withDensity weight scale shape)
    (measurable_gammaMixturePDFReal weight scale shape).aemeasurable
    (ae_of_all _ (gammaMixturePDFReal_nonneg weight scale shape))

/-- For valid mixture parameters, `gammaMixturePDFReal` integrates to `1` on `ℝ`. -/
theorem integral_gammaMixturePDFReal_eq_one {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) :
    ∫ x, gammaMixturePDFReal weight scale shape x = 1 := by
  have hprob := isProbabilityMeasure_gammaMixtureMeasure h
  have hlint : ∫⁻ x, ENNReal.ofReal (gammaMixturePDFReal weight scale shape x) = 1 := by
    have h1 := measure_univ (μ := gammaMixtureMeasure weight scale shape)
    rwa [gammaMixtureMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gammaMixturePDFReal weight scale shape)
    (ae_of_all _ (gammaMixturePDFReal_nonneg weight scale shape)), ← ENNReal.ofReal_one] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (gammaMixturePDFReal_nonneg weight scale shape)) zero_le_one).mp hlint

/-- Bochner integrability equivalence against `gammaMixtureMeasure`. -/
theorem integrable_gammaMixtureMeasure_iff {ι : Type*} [Finite ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weight scale : ι → ℝ) (shape : ι → ℕ) {g : ℝ → E} :
    Integrable g (gammaMixtureMeasure weight scale shape) ↔
      Integrable fun x ↦ gammaMixturePDFReal weight scale shape x • g x := by
  rw [gammaMixtureMeasure_eq_withDensity]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_gammaMixturePDFReal weight scale shape).aemeasurable
    (ae_of_all _ (gammaMixturePDFReal_nonneg weight scale shape))

/-- Bochner integration against `gammaMixtureMeasure` reduces to the `gammaMixturePDFReal`-weighted
Lebesgue integral. -/
theorem integral_gammaMixtureMeasure_eq {ι : Type*} [Finite ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weight scale : ι → ℝ) (shape : ι → ℕ) (g : ℝ → E) :
    ∫ x, g x ∂gammaMixtureMeasure weight scale shape =
      ∫ x, gammaMixturePDFReal weight scale shape x • g x := by
  rw [gammaMixtureMeasure_eq_withDensity]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_gammaMixturePDFReal weight scale shape).aemeasurable
    (ae_of_all _ (gammaMixturePDFReal_nonneg weight scale shape)) g

/-- Bochner integration against `gammaMixtureMeasure` as a set integral over `(0, ∞)`. -/
theorem integral_gammaMixtureMeasure_eq_integral_Ioi {ι : Type*} [Finite ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weight scale : ι → ℝ) (shape : ι → ℕ) (g : ℝ → E) :
    ∫ x, g x ∂gammaMixtureMeasure weight scale shape =
      ∫ x in Ioi 0, gammaMixturePDFReal weight scale shape x • g x := by
  rw [integral_gammaMixtureMeasure_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ by
      rw [gammaMixturePDFReal_of_nonpos weight scale shape (not_lt.mp (mem_Ioi.not.mp hx)),
        zero_smul]]

/-- Convex-combination linearity of Bochner integrals against `gammaMixtureMeasure`. -/
theorem integral_gammaMixtureMeasure_eq_sum {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {weight scale : ι → ℝ} {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) {g : ℝ → E}
    (hg : ∀ k, Integrable g (gammaMeasure (shape k : ℝ) (scale k)⁻¹)) :
    ∫ x, g x ∂gammaMixtureMeasure weight scale shape =
      ∑ k, weight k • ∫ x, g x ∂gammaMeasure (shape k : ℝ) (scale k)⁻¹ := by
  rw [integral_gammaMixtureMeasure_eq_integral_Ioi]
  have hint : ∀ k ∈ (Finset.univ : Finset ι), Integrable
      (fun x ↦ (weight k * gammaPDFReal (shape k : ℝ) (scale k)⁻¹ x) • g x)
      (volume.restrict (Ioi 0)) := by
    intro k _
    have hk := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi
      (h.shape_pos k) (inv_pos.mpr (h.scale_pos k)) g).mp (hg k)
    exact IntegrableOn.congr_fun (hk.smul (weight k)) (fun x hx ↦ by
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp hx).le, mul_smul, Pi.smul_apply])
      measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
      rw [gammaMixturePDFReal_of_pos h hx, Finset.sum_smul]),
    integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi
    (h.shape_pos k) (inv_pos.mpr (h.scale_pos k)), ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, mul_smul]

section RandomVariablePDF

variable {ι : Type*} [Finite ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
  {weight scale : ι → ℝ} {shape : ι → ℕ}

/-- A random variable distributed according to `gammaMixtureMeasure` admits a Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_gammaMixtureMeasure
    (hX : HasLaw X (gammaMixtureMeasure weight scale shape) P) :
    HasPDF X P volume := by
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_gammaMixturePDF weight scale shape).aemeasurable hX

/-- The Lebesgue PDF of a `gammaMixtureMeasure`-distributed random variable agrees almost everywhere
with `gammaMixturePDF`. -/
theorem pdf_eq_gammaMixturePDF_of_hasLaw_gammaMixtureMeasure
    (hX : HasLaw X (gammaMixtureMeasure weight scale shape) P) :
    pdf X P volume =ᵐ[volume] gammaMixturePDF weight scale shape := by
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_gammaMixturePDF weight scale shape).aemeasurable hX

end RandomVariablePDF

end DensitiesAndMeasure

section CdfAndSurvival

/-- Closed-form cumulative distribution function of a finite Gamma / Erlang mixture on `ℝ`. -/
def gammaMixtureCDF {ι : Type*} [Finite ι] (weight scale : ι → ℝ) (shape : ι → ℕ)
    (x : ℝ) : ℝ :=
  let _ : Fintype ι := Fintype.ofFinite ι
  @ite ℝ (IsGammaMixture weight scale shape ∧ 0 < x) (Classical.propDecidable _)
    (∑ k, weight k * TauCeti.regularizedGamma (shape k : ℝ) (x / scale k)) 0

/-- Unfolding lemma for `ProbabilityTheory.gammaMixtureCDF`. -/
theorem gammaMixtureCDF_def {ι : Type*} [Fintype ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) (x : ℝ) :
    gammaMixtureCDF weight scale shape x =
      @ite ℝ (IsGammaMixture weight scale shape ∧ 0 < x) (Classical.propDecidable _)
        (∑ k, weight k * TauCeti.regularizedGamma (shape k : ℝ) (x / scale k)) 0 := by
  dsimp [gammaMixtureCDF]
  have hinst : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [hinst]

/-- Evaluation of `gammaMixtureCDF` at `x > 0` for valid mixture parameters. -/
@[simp, grind =]
theorem gammaMixtureCDF_of_pos {ι : Type*} [Fintype ι] {weight scale : ι → ℝ}
    {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) {x : ℝ} (hx : 0 < x) :
    gammaMixtureCDF weight scale shape x =
      ∑ k, weight k * TauCeti.regularizedGamma (shape k : ℝ) (x / scale k) := by
  rw [gammaMixtureCDF_def, ite_eq_left ⟨h, hx⟩]

/-- Vanishing of `gammaMixtureCDF` for `x ≤ 0`. -/
@[simp, grind =]
theorem gammaMixtureCDF_of_nonpos {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) {x : ℝ} (hx : x ≤ 0) :
    gammaMixtureCDF weight scale shape x = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [gammaMixtureCDF_def, ite_eq_right fun h ↦ (not_lt.mpr hx) h.2]

/-- Vanishing of `gammaMixtureCDF` when `IsGammaMixture` does not hold. -/
@[simp, grind =]
theorem gammaMixtureCDF_of_not_isGammaMixture {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : ¬ IsGammaMixture weight scale shape) (x : ℝ) :
    gammaMixtureCDF weight scale shape x = 0 := by
  rw [gammaMixtureCDF_def, ite_eq_right fun hx ↦ h hx.1]

/-- Closed-form survival function of a finite Gamma / Erlang mixture on `ℝ`, expressed via
`Real.regularizedUpperGamma` for `x > 0` and equal to `1` for `x ≤ 0` under valid parameters. -/
def gammaMixtureSurvival {ι : Type*} [Finite ι] (weight scale : ι → ℝ) (shape : ι → ℕ)
    (x : ℝ) : ℝ :=
  let _ : Fintype ι := Fintype.ofFinite ι
  @ite ℝ (IsGammaMixture weight scale shape) (Classical.propDecidable _)
    (if 0 < x then
      ∑ k, weight k * Real.regularizedUpperGamma (shape k : ℝ) (x / scale k)
    else 1) 0

/-- Unfolding lemma for `ProbabilityTheory.gammaMixtureSurvival`. -/
theorem gammaMixtureSurvival_def {ι : Type*} [Fintype ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) (x : ℝ) :
    gammaMixtureSurvival weight scale shape x =
      @ite ℝ (IsGammaMixture weight scale shape) (Classical.propDecidable _)
        (if 0 < x then
          ∑ k, weight k * Real.regularizedUpperGamma (shape k : ℝ) (x / scale k)
        else 1) 0 := by
  dsimp [gammaMixtureSurvival]
  have hinst : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [hinst]

/-- Evaluation of `gammaMixtureSurvival` at `x > 0` for valid mixture parameters. -/
@[simp, grind =]
theorem gammaMixtureSurvival_of_pos {ι : Type*} [Fintype ι] {weight scale : ι → ℝ}
    {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) {x : ℝ} (hx : 0 < x) :
    gammaMixtureSurvival weight scale shape x =
      ∑ k, weight k * Real.regularizedUpperGamma (shape k : ℝ) (x / scale k) := by
  rw [gammaMixtureSurvival_def, ite_eq_left h, ite_eq_left hx]

/-- Evaluation of `gammaMixtureSurvival` at `x ≤ 0` for valid mixture parameters. -/
@[simp, grind =]
theorem gammaMixtureSurvival_of_nonpos {ι : Type*} [Fintype ι] {weight scale : ι → ℝ}
    {shape : ι → ℕ} (h : IsGammaMixture weight scale shape) {x : ℝ} (hx : x ≤ 0) :
    gammaMixtureSurvival weight scale shape x = 1 := by
  rw [gammaMixtureSurvival_def, ite_eq_left h, ite_eq_right (not_lt.mpr hx)]

/-- Vanishing of `gammaMixtureSurvival` when `IsGammaMixture` does not hold. -/
@[simp, grind =]
theorem gammaMixtureSurvival_of_not_isGammaMixture {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : ¬ IsGammaMixture weight scale shape) (x : ℝ) :
    gammaMixtureSurvival weight scale shape x = 0 := by
  rw [gammaMixtureSurvival_def, ite_eq_right h]

/-- Complement relation `gammaMixtureCDF + gammaMixtureSurvival = 1` for valid mixture parameters.
-/
theorem gammaMixtureCDF_add_gammaMixtureSurvival {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) (x : ℝ) :
    gammaMixtureCDF weight scale shape x + gammaMixtureSurvival weight scale shape x = 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [gammaMixtureCDF_of_nonpos weight scale shape hx, gammaMixtureSurvival_of_nonpos h hx,
      zero_add]
  · rw [gammaMixtureCDF_of_pos h hx, gammaMixtureSurvival_of_pos h hx, ← Finset.sum_add_distrib]
    simp_rw [← mul_add, Real.regularizedGamma_add_regularizedUpperGamma (h.shape_pos _), mul_one,
      h.sum_eq_one]

/-- Continuity of `gammaMixtureCDF` on `ℝ` for all parameters. -/
theorem continuous_gammaMixtureCDF {ι : Type*} [Finite ι] (weight scale : ι → ℝ)
    (shape : ι → ℕ) :
    Continuous (gammaMixtureCDF weight scale shape) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases h : IsGammaMixture weight scale shape
  · have heq : gammaMixtureCDF weight scale shape =
        fun x : ℝ ↦ ∑ k, weight k * TauCeti.regularizedGamma (shape k : ℝ) (x / scale k) := by
      ext x
      rcases le_or_gt x 0 with hx | hx
      · rw [gammaMixtureCDF_of_nonpos weight scale shape hx]
        symm
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
            (div_nonpos_of_nonpos_of_nonneg hx (h.scale_pos k).le), mul_zero]
      · exact gammaMixtureCDF_of_pos h hx
    rw [heq]
    fun_prop
  · rw [show gammaMixtureCDF weight scale shape = fun _ ↦ 0 from
      funext (gammaMixtureCDF_of_not_isGammaMixture h)]
    exact continuous_const

/-- Closed-form identification of `ProbabilityTheory.cdf (gammaMixtureMeasure weight scale shape)`
with `gammaMixtureCDF` for valid mixture parameters. -/
theorem cdf_gammaMixtureMeasure_eq {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) (x : ℝ) :
    cdf (gammaMixtureMeasure weight scale shape) x = gammaMixtureCDF weight scale shape x := by
  have hprob := isProbabilityMeasure_gammaMixtureMeasure h
  rcases le_or_gt x 0 with hx | hx
  · rw [gammaMixtureCDF_of_nonpos weight scale shape hx, cdf_eq_real, measureReal_def]
    have hzero : gammaMixtureMeasure weight scale shape (Iic x) = 0 :=
      measure_mono_null (Iic_subset_Iic.mpr hx) (gammaMixtureMeasure_Iic_zero weight scale shape)
    rw [hzero, ENNReal.toReal_zero]
  · rw [cdf_eq_real, measureReal_def, gammaMixtureMeasure_eq_sum h,
      finsetSum_measure_apply,
      ENNReal.toReal_sum fun k _ ↦ by
        have hpk := isProbabilityMeasure_gammaMeasure (h.shape_pos k) (inv_pos.mpr (h.scale_pos k))
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      gammaMixtureCDF_of_pos h hx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpk := isProbabilityMeasure_gammaMeasure (h.shape_pos k) (inv_pos.mpr (h.scale_pos k))
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.nonneg k),
      ← measureReal_def, TauCeti.Probability.measureReal_Iic_gammaMeasure
        (h.shape_pos k) (inv_pos.mpr (h.scale_pos k)), inv_mul_eq_div]

/-- Continuity of the cumulative distribution function of `gammaMixtureMeasure` for valid mixture
parameters. -/
theorem continuous_cdf_gammaMixtureMeasure {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) :
    Continuous (cdf (gammaMixtureMeasure weight scale shape)) := by
  rw [funext (cdf_gammaMixtureMeasure_eq h)]
  exact continuous_gammaMixtureCDF weight scale shape

/-- Upper-tail probability `(gammaMixtureMeasure weight scale shape).real (Set.Ioi x)` equals
`gammaMixtureSurvival weight scale shape x` for valid mixture parameters. -/
theorem measureReal_Ioi_gammaMixtureMeasure {ι : Type*} [Fintype ι]
    {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape) (x : ℝ) :
    (gammaMixtureMeasure weight scale shape).real (Ioi x) =
      gammaMixtureSurvival weight scale shape x := by
  have hprob := isProbabilityMeasure_gammaMixtureMeasure h
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_gammaMixtureMeasure_eq h]
  linarith [gammaMixtureCDF_add_gammaMixtureSurvival h x]

/-- Upper-tail probability `P.real {ω | x < X ω}` for a `gammaMixtureMeasure`-distributed random
variable `X`. -/
theorem HasLaw.measureReal_gt_of_gammaMixture {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape)
    (hX : HasLaw X (gammaMixtureMeasure weight scale shape) P) (x : ℝ) :
    P.real {ω | x < X ω} = gammaMixtureSurvival weight scale shape x := by
  have hprob := isProbabilityMeasure_gammaMixtureMeasure h
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ x < y) measurableSet_Ioi, Set.Ioi_def,
    measureReal_Ioi_gammaMixtureMeasure h]

/-- Lower-tail probability `P.real {ω | X ω ≤ x}` for a `gammaMixtureMeasure`-distributed random
variable `X`. -/
theorem HasLaw.measureReal_le_of_gammaMixture {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape)
    (hX : HasLaw X (gammaMixtureMeasure weight scale shape) P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = gammaMixtureCDF weight scale shape x := by
  have hprob := isProbabilityMeasure_gammaMixtureMeasure h
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real, cdf_gammaMixtureMeasure_eq h]

/-- Strict lower-tail probability `P.real {ω | X ω < x}` for a `gammaMixtureMeasure`-distributed
random variable `X`. -/
theorem HasLaw.measureReal_lt_of_gammaMixture {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {weight scale : ι → ℝ} {shape : ι → ℕ}
    (h : IsGammaMixture weight scale shape)
    (hX : HasLaw X (gammaMixtureMeasure weight scale shape) P) (x : ℝ) :
    P.real {ω | X ω < x} = gammaMixtureCDF weight scale shape x := by
  have hprob := isProbabilityMeasure_gammaMixtureMeasure h
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y < x) measurableSet_Iio, Set.Iio_def,
    measureReal_congr (Iio_ae_eq_Iic (μ := gammaMixtureMeasure weight scale shape)),
    ← cdf_eq_real, cdf_gammaMixtureMeasure_eq h]

end CdfAndSurvival

section Witnesses

/-- Active concrete two-component Gamma / Erlang mixture witness on `Fin 2` with distinct weights
`(1/3, 2/3)`, distinct scales `(1/2, 2)`, and distinct shapes `(1, 2)`. -/
theorem witness_gammaMixture_finTwo :
    let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let s : Fin 2 → ℝ := ![1 / 2, 2]
    let μ : Fin 2 → ℕ := ![1, 2]
    IsGammaMixture w s μ ∧
      IsProbabilityMeasure (gammaMixtureMeasure w s μ) ∧
      gammaMixtureSurvival w s μ 1 =
        (1 / 3 : ℝ) * Real.exp (-2) + Real.exp (-(1 / 2)) := by
  intro w s μ
  have hm : IsGammaMixture w s μ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_two]
    · intro k; fin_cases k <;> norm_num [s]
    · intro k; fin_cases k <;> norm_num [μ]
  refine ⟨hm, isProbabilityMeasure_gammaMixtureMeasure hm, ?_⟩
  rw [gammaMixtureSurvival_of_pos hm zero_lt_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat, w, s, μ]
  have h1 : Real.regularizedUpperGamma 1 (1 / (1 / 2 : ℝ)) = Real.exp (-2) := by
    rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num,
      Real.regularizedUpperGamma_one_left (by norm_num)]
  have h2 : Real.regularizedUpperGamma 2 (1 / 2 : ℝ) =
      Real.exp (-(1 / 2)) * (1 + 1 / 2) := by
    simpa [Finset.sum_range_succ] using
      Real.regularizedUpperGamma_natCast (n := 2) (by decide) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [h1, h2]
  ring

/-- Negative sharpness witness: a zero scale parameter violates `IsGammaMixture` even when weights
and shapes are valid. -/
theorem not_isGammaMixture_zero_scale :
    ¬ IsGammaMixture (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ 1) := by
  intro h
  exact lt_irrefl (0 : ℝ) (h.scale_pos 0)

end Witnesses

end ProbabilityTheory
