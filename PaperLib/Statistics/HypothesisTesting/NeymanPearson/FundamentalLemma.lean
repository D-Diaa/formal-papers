module

public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Statistics.ExponentialFamily.Basic
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Moments.Variance

/-!
# Neyman–Pearson Fundamental Lemma, Chernoff–Stein Bounds, and Karlin–Rubin UMP Tests

Density-based binary hypothesis testing, the Neyman–Pearson fundamental lemma (optimality,
almost-everywhere uniqueness, exact-level existence), finite-sample Chernoff and Kullback–Leibler
error bounds, Stein's asymptotic error-exponent theorem on i.i.d. product spaces, and the
Karlin–Rubin uniformly most powerful test theorem for monotone likelihood ratio and one-parameter
exponential families, proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Statistics.Testing

open MeasureTheory Set Filter ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

/-! ### Bundled randomized tests and operating characteristics -/
section BundledTests

/-- A bundled randomized hypothesis test $\varphi : X \to [0, 1]$ on a measurable space $X$. -/
@[ext]
structure RandomizedTest (X : Type*) [MeasurableSpace X] where
  /-- Underlying rejection probability function. -/
  toFun : X → ℝ
  /-- Measurability of the rejection probability function. -/
  measurable_toFun : Measurable toFun
  /-- Every rejection probability is nonnegative. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- Every rejection probability is at most one. -/
  le_one : ∀ x, toFun x ≤ 1

/-- Function-like coercion for bundled randomized tests. -/
instance instFunLikeRandomizedTest {X : Type*} [MeasurableSpace X] :
    FunLike (RandomizedTest X) X ℝ where
  coe := RandomizedTest.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

namespace RandomizedTest
variable {X : Type*} [MeasurableSpace X]
/-- Evaluation of a constructed `RandomizedTest`. -/
@[simp] lemma coe_mk (f : X → ℝ) (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (x : X) : (⟨f, hm, h0, h1⟩ : RandomizedTest X) x = f x := (rfl)
/-- Measurability of a bundled randomized test viewed as a function `X → ℝ`. -/
lemma measurable (φ : RandomizedTest X) : Measurable φ := φ.measurable_toFun
/-- Nonnegativity of `φ x` through the function coercion. -/
lemma apply_nonneg (φ : RandomizedTest X) (x : X) : 0 ≤ φ x := φ.nonneg x
/-- Upper bound `φ x ≤ 1` through the function coercion. -/
lemma apply_le_one (φ : RandomizedTest X) (x : X) : φ x ≤ 1 := φ.le_one x
/-- Coercion from a bundled `RandomizedTest` to `ProbabilityTheory.IsRandomizedTest`. -/
lemma isRandomizedTest (φ : RandomizedTest X) : ProbabilityTheory.IsRandomizedTest φ :=
  ProbabilityTheory.isRandomizedTest_iff.mpr ⟨φ.measurable, fun x ↦ ⟨φ.nonneg x, φ.le_one x⟩⟩
/-- Construct a bundled `RandomizedTest` from an unbundled `ProbabilityTheory.IsRandomizedTest`. -/
def ofIsRandomizedTest {φ : X → ℝ} (hφ : ProbabilityTheory.IsRandomizedTest φ) :
    RandomizedTest X := ⟨φ, hφ.measurable, hφ.nonneg, hφ.le_one⟩
/-- Pointwise evaluation of `RandomizedTest.ofIsRandomizedTest`. -/
@[simp, grind =] lemma ofIsRandomizedTest_apply {φ : X → ℝ}
    (hφ : ProbabilityTheory.IsRandomizedTest φ) (x : X) : ofIsRandomizedTest hφ x = φ x := (rfl)
/-- Constant randomized test with rejection probability `c ∈ [0, 1]`. -/
def const (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : RandomizedTest X :=
  ⟨fun _ ↦ c, measurable_const, fun _ ↦ hc₀, fun _ ↦ hc₁⟩
/-- Pointwise evaluation of `RandomizedTest.const`. -/
@[simp, grind =] lemma const_apply (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (x : X) :
    (const c hc₀ hc₁ : RandomizedTest X) x = c := (rfl)
/-- Nonrandomized indicator test of a measurable rejection region `s`. -/
def indicator {s : Set X} (hs : MeasurableSet s) : RandomizedTest X :=
  ofIsRandomizedTest (isRandomizedTest_indicator_one hs)
/-- Pointwise evaluation of `RandomizedTest.indicator`. -/
@[simp, grind =] lemma indicator_apply {s : Set X} (hs : MeasurableSet s) (x : X) :
    indicator hs x = s.indicator (1 : X → ℝ) x := (rfl)
/-- Complementary randomized test `1 - φ`. -/
def compl (φ : RandomizedTest X) : RandomizedTest X :=
  ⟨fun x ↦ 1 - φ x, measurable_const.sub φ.measurable,
    fun x ↦ sub_nonneg.mpr (φ.apply_le_one x), fun x ↦ sub_le_self 1 (φ.apply_nonneg x)⟩
/-- Pointwise evaluation of `RandomizedTest.compl`. -/
@[simp, grind =] lemma compl_apply (φ : RandomizedTest X) (x : X) : φ.compl x = 1 - φ x := (rfl)
/-- Double complement of a randomized test recovers the original test. -/
@[simp] lemma compl_compl (φ : RandomizedTest X) : φ.compl.compl = φ :=
  DFunLike.ext _ _ fun x ↦ by simp
/-- Every randomized test is integrable with respect to any finite measure. -/
lemma integrable (φ : RandomizedTest X) (μ : Measure X) [IsFiniteMeasure μ] : Integrable φ μ :=
  φ.isRandomizedTest.integrable μ
/-- Multiplying an integrable density by a randomized test preserves integrability. -/
lemma integrable_mul_density (φ : RandomizedTest X) {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) : Integrable (fun x ↦ φ x * f x) μ :=
  hf.bdd_mul φ.measurable.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by rw [Real.norm_of_nonneg (φ.apply_nonneg x)]; exact φ.apply_le_one x)
end RandomizedTest

variable {X : Type*} [MeasurableSpace X]
/-- Type I error probability (size) $\int_X \varphi\,dP_0$ of a randomized test under $P_0$. -/
def testSize (P₀ : Measure X) (φ : RandomizedTest X) : ℝ := ∫ x, φ x ∂P₀
/-- Definitional unfolding of `Statistics.Testing.testSize`. -/
lemma testSize_def (P₀ : Measure X) (φ : RandomizedTest X) : testSize P₀ φ = ∫ x, φ x ∂P₀ := (rfl)
/-- Power (rejection probability) $\int_X \varphi\,dP_1$ of a randomized test under $P_1$. -/
def testPower (P₁ : Measure X) (φ : RandomizedTest X) : ℝ := ∫ x, φ x ∂P₁
/-- Definitional unfolding of `Statistics.Testing.testPower`. -/
lemma testPower_def (P₁ : Measure X) (φ : RandomizedTest X) :
    testPower P₁ φ = ∫ x, φ x ∂P₁ := (rfl)
/-- Type II error probability $1 - \int_X \varphi\,dP_1$ of a randomized test under $P_1$. -/
def typeIIError (P₁ : Measure X) (φ : RandomizedTest X) : ℝ := 1 - testPower P₁ φ
/-- Definitional unfolding of `Statistics.Testing.typeIIError`. -/
lemma typeIIError_def (P₁ : Measure X) (φ : RandomizedTest X) :
    typeIIError P₁ φ = 1 - testPower P₁ φ := (rfl)
/-- Bridge from `Statistics.Testing.testSize` to `ProbabilityTheory.testPower`. -/
lemma testSize_eq_probTestPower (P₀ : Measure X) (φ : RandomizedTest X) :
    testSize P₀ φ = ProbabilityTheory.testPower φ P₀ :=
  (testSize_def P₀ φ).trans (ProbabilityTheory.testPower_def φ P₀).symm
/-- Bridge from `Statistics.Testing.testPower` to `ProbabilityTheory.testPower`. -/
lemma testPower_eq_probTestPower (P₁ : Measure X) (φ : RandomizedTest X) :
    testPower P₁ φ = ProbabilityTheory.testPower φ P₁ :=
  (testPower_def P₁ φ).trans (ProbabilityTheory.testPower_def φ P₁).symm
/-- Nonnegativity of `testSize`. -/
lemma testSize_nonneg (P₀ : Measure X) (φ : RandomizedTest X) : 0 ≤ testSize P₀ φ :=
  testSize_eq_probTestPower P₀ φ ▸ φ.isRandomizedTest.testPower_nonneg P₀
/-- Under a probability measure, `testSize` is at most one. -/
lemma testSize_le_one (P₀ : Measure X) [IsProbabilityMeasure P₀] (φ : RandomizedTest X) :
    testSize P₀ φ ≤ 1 := testSize_eq_probTestPower P₀ φ ▸ φ.isRandomizedTest.testPower_le_one P₀
/-- Nonnegativity of `testPower`. -/
lemma testPower_nonneg (P₁ : Measure X) (φ : RandomizedTest X) : 0 ≤ testPower P₁ φ :=
  testPower_eq_probTestPower P₁ φ ▸ φ.isRandomizedTest.testPower_nonneg P₁
/-- Under a probability measure, `testPower` is at most one. -/
lemma testPower_le_one (P₁ : Measure X) [IsProbabilityMeasure P₁] (φ : RandomizedTest X) :
    testPower P₁ φ ≤ 1 := testPower_eq_probTestPower P₁ φ ▸ φ.isRandomizedTest.testPower_le_one P₁
/-- Under a probability measure, `typeIIError` is nonnegative. -/
lemma typeIIError_nonneg (P₁ : Measure X) [IsProbabilityMeasure P₁] (φ : RandomizedTest X) :
    0 ≤ typeIIError P₁ φ := sub_nonneg.mpr (testPower_le_one P₁ φ)
/-- `typeIIError` is at most one. -/
lemma typeIIError_le_one (P₁ : Measure X) (φ : RandomizedTest X) : typeIIError P₁ φ ≤ 1 :=
  sub_le_self 1 (testPower_nonneg P₁ φ)
/-- Size of a constant randomized test under a measure. -/
@[simp] lemma testSize_const (P₀ : Measure X) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    testSize P₀ (RandomizedTest.const c hc₀ hc₁) = c * P₀.real univ := by
  simp only [testSize_def, RandomizedTest.const_apply, integral_const, smul_eq_mul, mul_comm]
/-- Power of a constant randomized test under a measure. -/
@[simp] lemma testPower_const (P₁ : Measure X) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    testPower P₁ (RandomizedTest.const c hc₀ hc₁) = c * P₁.real univ := by
  simp only [testPower_def, RandomizedTest.const_apply, integral_const, smul_eq_mul, mul_comm]
/-- Size of an indicator test equals the real measure of the rejection region. -/
@[simp] lemma testSize_indicator (P₀ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    testSize P₀ (RandomizedTest.indicator hs) = P₀.real s := by
  simp only [testSize_def, RandomizedTest.indicator_apply, integral_indicator_one hs]
/-- Power of an indicator test equals the real measure of the rejection region. -/
@[simp] lemma testPower_indicator (P₁ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    testPower P₁ (RandomizedTest.indicator hs) = P₁.real s := by
  simp only [testPower_def, RandomizedTest.indicator_apply, integral_indicator_one hs]
/-- Under a probability measure, `typeIIError P₁ φ` equals the size of `φ.compl`. -/
lemma typeIIError_eq_testSize_compl (P₁ : Measure X) [IsProbabilityMeasure P₁]
    (φ : RandomizedTest X) : typeIIError P₁ φ = testSize P₁ φ.compl := by
  rw [typeIIError_def, testPower_def, testSize_def,
    show ∫ x, φ.compl x ∂P₁ = (∫ _ : X, (1 : ℝ) ∂P₁) - ∫ x, φ x ∂P₁ from
      integral_sub (integrable_const 1) (φ.integrable P₁),
    integral_const, probReal_univ, smul_eq_mul, mul_one]
/-- Integral density formula for `testSize` under `μ.withDensity (ofReal ∘ f)`. -/
lemma testSize_withDensity (μ : Measure X) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (φ : RandomizedTest X) :
    testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) φ = ∫ x, φ x * f x ∂μ :=
  (testSize_eq_probTestPower _ φ).trans
    (ProbabilityTheory.testPower_withDensity_ofReal μ hf_meas hf_nn φ)
/-- Integral density formula for `testPower` under `μ.withDensity (ofReal ∘ f)`. -/
lemma testPower_withDensity (μ : Measure X) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (φ : RandomizedTest X) :
    testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) φ = ∫ x, φ x * f x ∂μ :=
  (testPower_eq_probTestPower _ φ).trans
    (ProbabilityTheory.testPower_withDensity_ofReal μ hf_meas hf_nn φ)
/-- Integral density formula for `typeIIError` under a normalized density `f`. -/
lemma typeIIError_withDensity (μ : Measure X) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) (hf_one : ∫ x, f x ∂μ = 1)
    (φ : RandomizedTest X) :
    typeIIError (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) φ = ∫ x, (1 - φ x) * f x ∂μ := by
  rw [typeIIError_def, testPower_withDensity μ hf_meas hf_nn φ]
  calc 1 - ∫ x, φ x * f x ∂μ = (∫ x, f x ∂μ) - ∫ x, φ x * f x ∂μ := by rw [hf_one]
    _ = ∫ x, (f x - φ x * f x) ∂μ := (integral_sub hf_int (φ.integrable_mul_density hf_int)).symm
    _ = ∫ x, (1 - φ x) * f x ∂μ := by congr 1 with x; ring

end BundledTests

/-! ### Private measure-theoretic helpers -/
section PrivateHelpers

private abbrev wd {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity fun x ↦ ENNReal.ofReal (f x)
private lemma isProb_wd {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) (hf_one : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (wd μ f) := ⟨by
  rw [wd, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_one, ENNReal.ofReal_one]⟩
private lemma ae_pos_wd {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) : ∀ᵐ x ∂(wd μ f), 0 < f x := by
  have hs : MeasurableSet {x : X | ¬ (0 < f x)} := (measurableSet_lt measurable_const hf_meas).compl
  rw [ae_iff, wd, withDensity_apply _ hs]
  exact (setLIntegral_eq_zero_iff' hs hf_meas.ennreal_ofReal.aemeasurable).mpr
    (ae_of_all _ fun x hx ↦ by rw [le_antisymm (not_lt.mp hx) (hf_nn x), ENNReal.ofReal_zero])
private lemma quantile_threshold_integral_eq {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {g : X → ℝ} (hg : Measurable g)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let μg := P.map g; let t := μg.quantile (1 - α)
    let γ : ℝ := if μg.real {t} = 0 then 0 else (α - μg.real (Ioi t)) / μg.real {t}
    γ ∈ Icc (0 : ℝ) 1 ∧ ∫ x, ((g ⁻¹' Ioi t).indicator (1 : X → ℝ) x +
      γ * (g ⁻¹' {t}).indicator (1 : X → ℝ) x) ∂P = α := by
  intro μg t γ
  have : IsProbabilityMeasure μg :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hIio := μg.measureReal_Iio_quantile_le (sub_pos.mpr hα.2)
  have hIic : 1 - α ≤ μg.real (Iic t) := by
    have h := μg.le_cdf_quantile (sub_lt_self 1 hα.1); rwa [cdf_eq_real] at h
  have hIoi : μg.real (Ioi t) ≤ α := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; linarith
  have hIci : α ≤ μg.real (Ioi t) + μg.real {t} := by
    have h1 : μg.real (Ici t) = 1 - μg.real (Iio t) := by
      rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    have h2 : μg.real (Ici t) = μg.real {t} + μg.real (Ioi t) := by
      rw [show Ici t = {t} ∪ Ioi t by ext y; simp [le_iff_eq_or_lt, eq_comm],
        measureReal_union (by simp) measurableSet_Ioi]
    linarith
  refine ⟨by
    dsimp only [γ]; split_ifs with ht0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hp := lt_of_le_of_ne (measureReal_nonneg (μ := μg)) (Ne.symm ht0)
      exact ⟨div_nonneg (sub_nonneg.mpr hIoi) hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
  have hm_gt := hg (measurableSet_Ioi (a := t)); have hm_eq := hg (measurableSet_singleton t)
  have hi1 : Integrable ((g ⁻¹' Ioi t).indicator (1 : X → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hm_gt
  have hi2 : Integrable ((g ⁻¹' {t}).indicator (1 : X → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hm_eq
  rw [integral_add hi1 (hi2.const_mul γ), integral_const_mul, integral_indicator_one hm_gt,
    integral_indicator_one hm_eq, ← map_measureReal_apply hg measurableSet_Ioi,
    ← map_measureReal_apply hg (measurableSet_singleton t)]
  change μg.real (Ioi t) + γ * μg.real {t} = α; dsimp only [γ]; split_ifs with ht0
  · rw [ht0] at hIci ⊢; linarith
  · rw [div_mul_cancel₀ _ ht0]; ring
private lemma pi_withDensity_ofReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ wd μ f) =
      wd (Measure.pi fun _ : Fin n ↦ μ) (fun x ↦ ∏ i : Fin n, f (x i)) := by
  have : IsFiniteMeasure (wd μ f) := ⟨by
    rw [wd, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_lt_top⟩
  refine Measure.pi_eq fun s hs ↦ ?_; have hpi := MeasurableSet.univ_pi hs
  rw [wd, withDensity_apply _ hpi, ← lintegral_indicator hpi,
    show (Set.univ.pi s).indicator (fun x : Fin n → X ↦ ENNReal.ofReal (∏ i, f (x i))) =
      fun x ↦ ENNReal.ofReal (∏ i, (s i).indicator f (x i)) from funext fun x ↦ by
        by_cases hx : x ∈ Set.univ.pi s
        · rw [indicator_of_mem hx]; exact congrArg ENNReal.ofReal
            (Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hx i (mem_univ i)) f).symm)
        · rw [indicator_of_notMem hx]; simp only [mem_univ_pi, not_forall] at hx
          obtain ⟨j, hj⟩ := hx
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj f),
            ENNReal.ofReal_zero],
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun i ↦ hf_int.indicator (hs i))
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun y _ ↦ hf_nn y) (x i)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      integral_nonneg fun y ↦ indicator_nonneg (fun z _ ↦ hf_nn z) y]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [wd, withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    show (s i).indicator (fun x ↦ ENNReal.ofReal (f x)) =
        fun x ↦ ENNReal.ofReal ((s i).indicator f x)
      from funext fun x ↦ by by_cases hx : x ∈ s i <;> simp [hx],
    ← ofReal_integral_eq_lintegral_ofReal (hf_int.indicator (hs i))
      (ae_of_all _ fun y ↦ indicator_nonneg (fun z _ ↦ hf_nn z) y)]
private lemma memLp_finset_sum_helper {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact (funext fun x ↦ Finset.sum_insert ha : (fun x ↦ ∑ i ∈ insert a s, f i x) =
      f a + fun x ↦ ∑ i ∈ s, f i x) ▸ (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_finset_sum_helper {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨(funext fun x ↦ Finset.sum_insert ha :
      (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x) ▸ h1.add h2, ?_⟩
    simp only [Finset.sum_insert ha]; exact (integral_add h1 h2).trans (congrArg _ heq)
private lemma rpow_split_mul {a : ℝ} (ha : 0 < a) (t : ℝ) : a = a ^ (1 - t) * a ^ t := by
  rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]

end PrivateHelpers

/-! ### Likelihood-ratio tests and the Neyman–Pearson fundamental lemma -/
section NeymanPearson
variable {X : Type*} [MeasurableSpace X]

/-- A randomized test `φ` is a likelihood-ratio test at threshold `k` for densities `f₀, f₁` if
`φ = 1` a.e. on `{k * f₀ < f₁}` and `φ = 0` a.e. on `{f₁ < k * f₀}`. -/
def IsLikelihoodRatioTest (μ : Measure X) (f₀ f₁ : X → ℝ) (k : ℝ) (φ : RandomizedTest X) : Prop :=
  (∀ᵐ x ∂μ, k * f₀ x < f₁ x → φ x = 1) ∧ (∀ᵐ x ∂μ, f₁ x < k * f₀ x → φ x = 0)
/-- Definitional unfolding of `Statistics.Testing.IsLikelihoodRatioTest`. -/
lemma isLikelihoodRatioTest_def (μ : Measure X) (f₀ f₁ : X → ℝ) (k : ℝ) (φ : RandomizedTest X) :
    IsLikelihoodRatioTest μ f₀ f₁ k φ =
      ((∀ᵐ x ∂μ, k * f₀ x < f₁ x → φ x = 1) ∧ (∀ᵐ x ∂μ, f₁ x < k * f₀ x → φ x = 0)) := (rfl)
/-- Equivalence characterization of `Statistics.Testing.IsLikelihoodRatioTest`. -/
@[simp, grind =] lemma isLikelihoodRatioTest_iff {μ : Measure X} {f₀ f₁ : X → ℝ} {k : ℝ}
    {φ : RandomizedTest X} :
    IsLikelihoodRatioTest μ f₀ f₁ k φ ↔
      (∀ᵐ x ∂μ, k * f₀ x < f₁ x → φ x = 1) ∧ (∀ᵐ x ∂μ, f₁ x < k * f₀ x → φ x = 0) := (Iff.rfl)
/-- Canonical likelihood-ratio randomized test with threshold `k` and tie-breaking weight `γ`. -/
def likelihoodRatioTest {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (k γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : RandomizedTest X where
  toFun x := if k * f₀ x < f₁ x then 1 else if f₁ x = k * f₀ x then γ else 0
  measurable_toFun := Measurable.ite (measurableSet_lt (measurable_const.mul hf₀) hf₁)
    measurable_const (Measurable.ite (measurableSet_eq_fun hf₁ (measurable_const.mul hf₀))
      measurable_const measurable_const)
  nonneg x := by split_ifs <;> linarith
  le_one x := by split_ifs <;> linarith
/-- Pointwise evaluation of `Statistics.Testing.likelihoodRatioTest`. -/
@[simp, grind =] lemma likelihoodRatioTest_apply {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (k γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x : X) :
    likelihoodRatioTest hf₀ hf₁ k γ hγ₀ hγ₁ x =
      if k * f₀ x < f₁ x then 1 else if f₁ x = k * f₀ x then γ else 0 := (rfl)
/-- The canonical test `likelihoodRatioTest` satisfies `IsLikelihoodRatioTest`. -/
lemma isLikelihoodRatioTest_likelihoodRatioTest (μ : Measure X) {f₀ f₁ : X → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (k γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    IsLikelihoodRatioTest μ f₀ f₁ k (likelihoodRatioTest hf₀ hf₁ k γ hγ₀ hγ₁) :=
  isLikelihoodRatioTest_iff.mpr
    ⟨ae_of_all μ fun x hx ↦ by simp [likelihoodRatioTest_apply, hx],
      ae_of_all μ fun x hx ↦ by simp [likelihoodRatioTest_apply, not_lt.mpr hx.le, hx.ne]⟩
/-- The singular-support test rejecting precisely on `{f₀ x = 0 ∧ 0 < f₁ x}`. -/
def singularRatioTest {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    RandomizedTest X where
  toFun x := if f₀ x = 0 ∧ 0 < f₁ x then 1 else 0
  measurable_toFun := Measurable.ite ((measurableSet_eq_fun hf₀ measurable_const).inter
    (measurableSet_lt measurable_const hf₁)) measurable_const measurable_const
  nonneg x := by split_ifs <;> norm_num
  le_one x := by split_ifs <;> norm_num
/-- Pointwise evaluation of `Statistics.Testing.singularRatioTest`. -/
@[simp, grind =] lemma singularRatioTest_apply {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (x : X) :
    singularRatioTest hf₀ hf₁ x = if f₀ x = 0 ∧ 0 < f₁ x then 1 else 0 := (rfl)
/-- The singular-support test has exact Type I size zero under `μ.withDensity (ofReal ∘ f₀)`. -/
lemma testSize_singularRatioTest (μ : Measure X) {f₀ f₁ : X → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) :
    testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) (singularRatioTest hf₀ hf₁) = 0 := by
  rw [testSize_withDensity μ hf₀ hf₀_nn]
  refine integral_eq_zero_of_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only [Pi.zero_apply]; rw [singularRatioTest_apply]
  split_ifs with h <;> simp [h]

private lemma lrt_pointwise_gap_nonneg {μ : Measure X} {f₀ f₁ : X → ℝ} {k : ℝ}
    {φStar : RandomizedTest X} (hLRT : IsLikelihoodRatioTest μ f₀ f₁ k φStar)
    (φ : RandomizedTest X) : ∀ᵐ x ∂μ, 0 ≤ (φStar x - φ x) * (f₁ x - k * f₀ x) := by
  rw [isLikelihoodRatioTest_iff] at hLRT
  filter_upwards [hLRT.1, hLRT.2] with x h1 h0
  rcases lt_trichotomy (k * f₀ x) (f₁ x) with hlt | heq | hgt
  · rw [h1 hlt]; exact mul_nonneg (sub_nonneg.mpr (φ.apply_le_one x)) (sub_nonneg.mpr hlt.le)
  · rw [heq, sub_self, mul_zero]
  · rw [h0 hgt, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (φ.apply_nonneg x)) (sub_nonpos.mpr hgt.le)

section NPOptimality
variable (μ : Measure X) {f₀ f₁ : X → ℝ} (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
  (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
  (hf₀_int : Integrable f₀ μ) (hf₁_int : Integrable f₁ μ)
include hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int

private lemma integral_lrt_gap_eq (k : ℝ) (φStar φ : RandomizedTest X) :
    ∫ x, (φStar x - φ x) * (f₁ x - k * f₀ x) ∂μ =
      (testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φStar -
        testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ) -
      k * (testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φStar -
        testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ) := by
  have h1s := φStar.integrable_mul_density hf₁_int; have h1φ := φ.integrable_mul_density hf₁_int
  have h0s := φStar.integrable_mul_density hf₀_int; have h0φ := φ.integrable_mul_density hf₀_int
  calc ∫ x, (φStar x - φ x) * (f₁ x - k * f₀ x) ∂μ
      = ∫ x, ((φStar x * f₁ x - φ x * f₁ x) - k * (φStar x * f₀ x - φ x * f₀ x)) ∂μ := by
          congr 1 with x; ring
    _ = (∫ x, (φStar x * f₁ x - φ x * f₁ x) ∂μ) - ∫ x, k * (φStar x * f₀ x - φ x * f₀ x) ∂μ :=
          integral_sub (h1s.sub h1φ) ((h0s.sub h0φ).const_mul k)
    _ = _ := by
          rw [integral_sub h1s h1φ, integral_const_mul, integral_sub h0s h0φ,
            testPower_withDensity μ hf₁_meas hf₁_nn φStar, testPower_withDensity μ hf₁_meas hf₁_nn,
            testSize_withDensity μ hf₀_meas hf₀_nn φStar, testSize_withDensity μ hf₀_meas hf₀_nn]

/-- **Neyman–Pearson Excess-Power Inequality**: for any LRT `φStar` at threshold `k`,
`k * (testSize P₀ φStar - testSize P₀ φ) ≤ testPower P₁ φStar - testPower P₁ φ`. -/
theorem neyman_pearson_excess_power {k : ℝ} {φStar : RandomizedTest X}
    (hLRT : IsLikelihoodRatioTest μ f₀ f₁ k φStar) (φ : RandomizedTest X) :
    k * (testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φStar -
          testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ) ≤
      testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φStar -
        testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ := by
  have hnn := integral_nonneg_of_ae (lrt_pointwise_gap_nonneg hLRT φ)
  rw [integral_lrt_gap_eq μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int k φStar φ] at hnn
  linarith
/-- **Neyman–Pearson Optimality**: an LRT `φStar` at threshold `k ≥ 0` maximizes power among all
randomized tests with size at most `testSize P₀ φStar`. -/
theorem neyman_pearson_optimality {k : ℝ} (hk : 0 ≤ k) {φStar : RandomizedTest X}
    (hLRT : IsLikelihoodRatioTest μ f₀ f₁ k φStar) {φ : RandomizedTest X}
    (hsize : testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ ≤
      testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φStar) :
    testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ ≤
      testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φStar := by
  have hex := neyman_pearson_excess_power μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int hLRT φ
  linarith [mul_nonneg hk (sub_nonneg.mpr hsize)]
/-- Level-`α` corollary of Neyman–Pearson optimality when `testSize P₀ φStar = α`. -/
theorem neyman_pearson_optimality_of_level {k α : ℝ} (hk : 0 ≤ k) {φStar : RandomizedTest X}
    (hLRT : IsLikelihoodRatioTest μ f₀ f₁ k φStar)
    (hlevel : testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φStar = α)
    {φ : RandomizedTest X}
    (hsize : testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ ≤ α) :
    testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ ≤
      testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φStar :=
  neyman_pearson_optimality μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int hk hLRT
    (hlevel.symm ▸ hsize)
/-- **Neyman–Pearson Almost-Everywhere Uniqueness**: if `k > 0`, `φStar` is an LRT at threshold
`k`, and `φ` has size `≤ testSize P₀ φStar` and equal power, then `φ` has the same size and agrees
with `φStar` `μ`-a.e. off `{f₁ = k * f₀}`. -/
theorem neyman_pearson_ae_unique {k : ℝ} (hk : 0 < k) {φStar : RandomizedTest X}
    (hLRT : IsLikelihoodRatioTest μ f₀ f₁ k φStar) {φ : RandomizedTest X}
    (hsize : testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ ≤
      testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φStar)
    (hpow : testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ =
      testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φStar) :
    testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ =
        testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φStar ∧
      ∀ᵐ x ∂μ, f₁ x ≠ k * f₀ x → φ x = φStar x := by
  let P₀ := μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  have hex := neyman_pearson_excess_power μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int hLRT φ
  have hdiff_le : testSize P₀ φStar - testSize P₀ φ ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith [hpow]) hk
  have heq₀ : testSize P₀ φ = testSize P₀ φStar := by linarith
  refine ⟨heq₀, ?_⟩
  let Δ : X → ℝ := fun x ↦ (φStar x - φ x) * (f₁ x - k * f₀ x)
  have hΔ_int : Integrable Δ μ :=
    (((φStar.integrable_mul_density hf₁_int).sub (φ.integrable_mul_density hf₁_int)).sub
      (((φStar.integrable_mul_density hf₀_int).sub (φ.integrable_mul_density hf₀_int)).const_mul
        k)).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply, Δ]; ring)
  have hΔ_zero : ∫ x, Δ x ∂μ = 0 := by
    rw [show ∫ x, Δ x ∂μ = _ from integral_lrt_gap_eq μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int
      hf₁_int k φStar φ, hpow, heq₀]; ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (lrt_pointwise_gap_nonneg hLRT φ) hΔ_int).mp
    hΔ_zero] with x hx hne
  linarith [(mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr hne)]
/-- **Neyman–Pearson Existence on `(0, 1]`**: for normalized `f₀`, integrable `f₁`, and
`α ∈ (0, 1]`, there exist `k ≥ 0`, `γ ∈ [0, 1]` such that `likelihoodRatioTest hf₀ hf₁ k γ` has
exact Type I size `α` and is most powerful at level `α`. -/
theorem neyman_pearson_exists_Ioc (hf₀_one : ∫ x, f₀ x ∂μ = 1) {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    ∃ (k γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1), 0 ≤ k ∧
      IsLikelihoodRatioTest μ f₀ f₁ k (likelihoodRatioTest hf₀_meas hf₁_meas k γ hγ₀ hγ₁) ∧
      testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        (likelihoodRatioTest hf₀_meas hf₁_meas k γ hγ₀ hγ₁) = α ∧
      ∀ φ : RandomizedTest X,
        testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ ≤ α →
        testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ ≤
          testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
            (likelihoodRatioTest hf₀_meas hf₁_meas k γ hγ₀ hγ₁) := by
  let P₀ := μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  have := isProb_wd hf₀_nn hf₀_int hf₀_one
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · have h1 : likelihoodRatioTest hf₀_meas hf₁_meas 0 1 zero_le_one le_rfl =
        RandomizedTest.const 1 zero_le_one le_rfl := DFunLike.ext _ _ fun x ↦ by
      rw [likelihoodRatioTest_apply, RandomizedTest.const_apply]; simp only [zero_mul]
      split_ifs with ha hb <;> [rfl; rfl; exact absurd (le_antisymm (not_lt.mp ha) (hf₁_nn x)) hb]
    refine ⟨0, 1, zero_le_one, le_rfl, le_rfl,
      isLikelihoodRatioTest_likelihoodRatioTest μ hf₀_meas hf₁_meas 0 1 zero_le_one le_rfl,
      by rw [h1, testSize_const, probReal_univ, mul_one], fun φ _ ↦ ?_⟩
    rw [h1, testPower_withDensity μ hf₁_meas hf₁_nn, testPower_withDensity μ hf₁_meas hf₁_nn]
    exact integral_mono (φ.integrable_mul_density hf₁_int)
      ((RandomizedTest.const 1 zero_le_one le_rfl).integrable_mul_density hf₁_int) fun x ↦ by
      rw [RandomizedTest.const_apply, one_mul]; exact mul_le_of_le_one_left (hf₁_nn x) (φ.le_one x)
  · have hα_ioo : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, hα1⟩
    let L : X → ℝ := fun x ↦ if 0 < f₀ x then f₁ x / f₀ x else 0
    have hL_meas : Measurable L := Measurable.ite (measurableSet_lt measurable_const hf₀_meas)
      (hf₁_meas.div hf₀_meas) measurable_const
    let μL := P₀.map L
    have : IsProbabilityMeasure μL :=
      (Measure.isProbabilityMeasure_map_iff hL_meas.aemeasurable).mpr inferInstance
    let k := μL.quantile (1 - α)
    have hk_nn : 0 ≤ k := ordConnected_Ici.quantile_mem
      ((ae_map_iff (p := (· ∈ Ici (0 : ℝ))) hL_meas.aemeasurable measurableSet_Ici).2
        (ae_of_all P₀ fun x ↦ by
          dsimp only [L]; split_ifs with h <;> [exact div_nonneg (hf₁_nn x) h.le; exact le_rfl]))
      (sub_pos.mpr hα_ioo.2) (sub_lt_self 1 hα_ioo.1)
    let γ : ℝ := if μL.real {k} = 0 then 0 else (α - μL.real (Ioi k)) / μL.real {k}
    obtain ⟨hγ_mem, hint_eq⟩ := quantile_threshold_integral_eq (P := P₀) hL_meas hα_ioo
    have hae : (fun x ↦ likelihoodRatioTest hf₀_meas hf₁_meas k γ hγ_mem.1 hγ_mem.2 x) =ᵐ[P₀]
        fun x ↦ (L ⁻¹' Ioi k).indicator (1 : X → ℝ) x + γ * (L ⁻¹' {k}).indicator 1 x := by
      filter_upwards [ae_pos_wd hf₀_meas hf₀_nn] with x hx0
      have hLx : L x = f₁ x / f₀ x := by simp [L, hx0]
      have hlt : k * f₀ x < f₁ x ↔ k < L x := by rw [hLx, lt_div_iff₀ hx0]
      have heq : f₁ x = k * f₀ x ↔ L x = k := by rw [hLx, div_eq_iff hx0.ne']
      rw [likelihoodRatioTest_apply]; by_cases h1 : k < L x
      · simp [hlt.mpr h1, indicator_of_mem (show x ∈ L ⁻¹' Ioi k from h1), indicator_of_notMem
          (by simpa [mem_preimage, mem_singleton_iff] using h1.ne' : x ∉ L ⁻¹' {k})]
      · by_cases h2 : L x = k
        · simp [heq.mpr h2, indicator_of_notMem (show x ∉ L ⁻¹' Ioi k from h1),
            indicator_of_mem (show x ∈ L ⁻¹' {k} from h2)]
        · simp [mt hlt.mp h1, mt heq.mp h2, indicator_of_notMem (show x ∉ L ⁻¹' Ioi k from h1),
            indicator_of_notMem (show x ∉ L ⁻¹' {k} from h2)]
    have hlevel : testSize P₀
        (likelihoodRatioTest hf₀_meas hf₁_meas k γ hγ_mem.1 hγ_mem.2) = α :=
      (testSize_def P₀ _).trans ((integral_congr_ae hae).trans hint_eq)
    have hLRT := isLikelihoodRatioTest_likelihoodRatioTest μ hf₀_meas hf₁_meas k γ hγ_mem.1 hγ_mem.2
    exact ⟨k, γ, hγ_mem.1, hγ_mem.2, hk_nn, hLRT, hlevel, fun φ hsize ↦
      neyman_pearson_optimality_of_level μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int
        hk_nn hLRT hlevel hsize⟩
/-- **Neyman–Pearson Existence Theorem**: for normalized `f₀` and every level `α ∈ [0, 1]`,
there exists a most powerful randomized test `φStar` of exact size `α`, given by an explicit
`likelihoodRatioTest` whenever `0 < α`. -/
theorem neyman_pearson_exists (hf₀_one : ∫ x, f₀ x ∂μ = 1)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ φStar : RandomizedTest X,
      testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φStar = α ∧
      (∀ φ : RandomizedTest X,
        testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ ≤ α →
        testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ ≤
          testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φStar) ∧
      (0 < α → ∃ (k γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1),
        0 ≤ k ∧ φStar = likelihoodRatioTest hf₀_meas hf₁_meas k γ hγ₀ hγ₁ ∧
        IsLikelihoodRatioTest μ f₀ f₁ k φStar) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · refine ⟨singularRatioTest hf₀_meas hf₁_meas,
      testSize_singularRatioTest μ hf₀_meas hf₁_meas hf₀_nn, fun φ hφ0 ↦ ?_,
      fun h ↦ absurd h (lt_irrefl 0)⟩
    rw [testSize_withDensity μ hf₀_meas hf₀_nn] at hφ0
    have hae0 : (fun x ↦ φ x * f₀ x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (φ.apply_nonneg x) (hf₀_nn x))
        (φ.integrable_mul_density hf₀_int)).mp
        (le_antisymm hφ0 (integral_nonneg fun x ↦ mul_nonneg (φ.apply_nonneg x) (hf₀_nn x)))
    rw [testPower_withDensity μ hf₁_meas hf₁_nn, testPower_withDensity μ hf₁_meas hf₁_nn]
    refine integral_mono_ae (φ.integrable_mul_density hf₁_int)
      ((singularRatioTest hf₀_meas hf₁_meas).integrable_mul_density hf₁_int) ?_
    filter_upwards [hae0] with x hx; dsimp only [Pi.zero_apply] at hx
    rcases eq_or_lt_of_le (hf₁_nn x) with h1 | h1
    · simp [← h1]
    · rcases eq_or_lt_of_le (hf₀_nn x) with h0 | h0
      · rw [singularRatioTest_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h0.symm, h1⟩ hn),
          one_mul]; exact mul_le_of_le_one_left h1.le (φ.apply_le_one x)
      · rw [(mul_eq_zero.mp hx).resolve_right h0.ne', zero_mul]
        exact mul_nonneg ((singularRatioTest hf₀_meas hf₁_meas).apply_nonneg x) h1.le
  · obtain ⟨k, γ, hγ₀, hγ₁, hk, hLRT, hlevel, hopt⟩ := neyman_pearson_exists_Ioc μ hf₀_meas hf₁_meas
      hf₀_nn hf₁_nn hf₀_int hf₁_int hf₀_one ⟨hα0, hα.2⟩
    exact ⟨likelihoodRatioTest hf₀_meas hf₁_meas k γ hγ₀ hγ₁, hlevel, hopt,
      fun _ ↦ ⟨k, γ, hγ₀, hγ₁, hk, rfl, hLRT⟩⟩

end NPOptimality
end NeymanPearson

/-! ### Chernoff–KL finite-sample bounds and Stein's error-exponent theorem -/
section ChernoffAndStein
variable {X : Type*} [MeasurableSpace X]

/-- The Chernoff $\alpha$-affinity integral $\int_X f_0(x)^{1 - t} f_1(x)^t\,d\mu(x)$. -/
def chernoffIntegral (μ : Measure X) (f₀ f₁ : X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (f₀ x) ^ (1 - t) * (f₁ x) ^ t ∂μ
/-- Definitional unfolding of `Statistics.Testing.chernoffIntegral`. -/
lemma chernoffIntegral_def (μ : Measure X) (f₀ f₁ : X → ℝ) (t : ℝ) :
    chernoffIntegral μ f₀ f₁ t = ∫ x, (f₀ x) ^ (1 - t) * (f₁ x) ^ t ∂μ := (rfl)
/-- Nonnegativity of `chernoffIntegral` for nonnegative densities. -/
lemma chernoffIntegral_nonneg (μ : Measure X) {f₀ f₁ : X → ℝ}
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x) (t : ℝ) :
    0 ≤ chernoffIntegral μ f₀ f₁ t :=
  integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hf₀_nn x) _) (Real.rpow_nonneg (hf₁_nn x) _)

private lemma min_le_rpow_mul {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    min a b ≤ a ^ (1 - t) * b ^ t := by
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle]; rcases eq_or_lt_of_le ha with rfl | hp
    · exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hb _)
    · exact (rpow_split_mul hp t).trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hp.le hle ht.1) (Real.rpow_nonneg hp.le _))
  · rw [min_eq_right hle]; rcases eq_or_lt_of_le hb with rfl | hp
    · exact mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg le_rfl _)
    · exact (rpow_split_mul hp t).trans_le (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hp.le hle (sub_nonneg.mpr ht.2)) (Real.rpow_nonneg hp.le _))

/-- The `n`-fold i.i.d. product density `x ↦ ∏ i : Fin n, f (x i)`. -/
def prodDensity {n : ℕ} (f : X → ℝ) (x : Fin n → X) : ℝ := ∏ i : Fin n, f (x i)
omit [MeasurableSpace X] in
/-- Definitional unfolding of `Statistics.Testing.prodDensity`. -/
lemma prodDensity_def {n : ℕ} (f : X → ℝ) :
    prodDensity (n := n) f = fun x ↦ ∏ i : Fin n, f (x i) := (rfl)
omit [MeasurableSpace X] in
/-- Pointwise evaluation of `Statistics.Testing.prodDensity`. -/
@[simp, grind =] lemma prodDensity_apply {n : ℕ} (f : X → ℝ) (x : Fin n → X) :
    prodDensity f x = ∏ i : Fin n, f (x i) := (rfl)

private lemma rpow_finset_prod_of_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (r : ℝ) : (∏ i ∈ s, a i) ^ r = ∏ i ∈ s, (a i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      Real.mul_rpow (ha j (Finset.mem_insert_self j s))
        (Finset.prod_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)]

/-- Multiplicativity of the Chernoff integral on `n`-fold i.i.d. product spaces. -/
theorem chernoffIntegral_pi (μ : Measure X) [SigmaFinite μ] {f₀ f₁ : X → ℝ}
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x) (t : ℝ) (n : ℕ) :
    chernoffIntegral (Measure.pi fun _ : Fin n ↦ μ) (prodDensity f₀) (prodDensity f₁) t =
      (chernoffIntegral μ f₀ f₁ t) ^ n := by
  rw [chernoffIntegral_def, chernoffIntegral_def,
    show (fun x : Fin n → X ↦ (prodDensity f₀ x) ^ (1 - t) * (prodDensity f₁ x) ^ t) =
      fun x : Fin n → X ↦ ∏ i : Fin n, ((f₀ (x i)) ^ (1 - t) * (f₁ (x i)) ^ t) from
      funext fun x ↦ by
        rw [prodDensity_apply, prodDensity_apply,
          rpow_finset_prod_of_nonneg _ _ (fun i _ ↦ hf₀_nn (x i)),
          rpow_finset_prod_of_nonneg _ _ (fun i _ ↦ hf₁_nn (x i)), ← Finset.prod_mul_distrib],
    integral_fintype_prod_eq_pow (f := fun y ↦ (f₀ y) ^ (1 - t) * (f₁ y) ^ t), Fintype.card_fin]

section ChernoffBounds
variable (μ : Measure X) {f₀ f₁ : X → ℝ} (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
  (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
  (hf₀_int : Integrable f₀ μ) (hf₁_int : Integrable f₁ μ)
include hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int

private lemma integrable_chernoffIntegrand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x ↦ (f₀ x) ^ (1 - t) * (f₁ x) ^ t) μ :=
  Integrable.mono' ((hf₀_int.const_mul (1 - t)).add (hf₁_int.const_mul t))
    ((hf₀_meas.pow_const (1 - t)).mul (hf₁_meas.pow_const t)).aestronglyMeasurable
    (ae_of_all μ fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf₀_nn x) _)
        (Real.rpow_nonneg (hf₁_nn x) _))]
      exact Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht.2) ht.1
        (hf₀_nn x) (hf₁_nn x) (by ring))

/-- **Chernoff Type I Error Bound**: for `k > 0`, `t ∈ [0, 1]`, and a likelihood-ratio test `φ`
at threshold `k`, `testSize P₀ φ ≤ k ^ (-t) * chernoffIntegral μ f₀ f₁ t`. -/
theorem chernoff_typeI_bound {k t : ℝ} (hk : 0 < k) (ht : t ∈ Icc (0 : ℝ) 1)
    {φ : RandomizedTest X} (hLRT : IsLikelihoodRatioTest μ f₀ f₁ k φ) :
    testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ ≤
      k ^ (-t) * chernoffIntegral μ f₀ f₁ t := by
  rw [testSize_withDensity μ hf₀_meas hf₀_nn, chernoffIntegral_def, ← integral_const_mul]
  refine integral_mono_ae (φ.integrable_mul_density hf₀_int)
    ((integrable_chernoffIntegrand μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int ht).const_mul
      _) ?_
  filter_upwards [(isLikelihoodRatioTest_iff.mp hLRT).2] with x hx0
  have hnn : 0 ≤ k ^ (-t) * ((f₀ x) ^ (1 - t) * (f₁ x) ^ t) := mul_nonneg (Real.rpow_nonneg hk.le _)
    (mul_nonneg (Real.rpow_nonneg (hf₀_nn x) _) (Real.rpow_nonneg (hf₁_nn x) _))
  by_cases hlt : f₁ x < k * f₀ x
  · simpa only [hx0 hlt, zero_mul] using hnn
  · rcases eq_or_lt_of_le (hf₀_nn x) with h0 | h0
    · simpa only [← h0, mul_zero] using hnn
    · have h1 : k ^ t * (f₀ x) ^ t ≤ (f₁ x) ^ t := by
        rw [← Real.mul_rpow hk.le h0.le]
        exact Real.rpow_le_rpow (mul_nonneg hk.le h0.le) (not_lt.mp hlt) ht.1
      calc φ x * f₀ x ≤ f₀ x := mul_le_of_le_one_left h0.le (φ.apply_le_one x)
        _ = k ^ (-t) * ((f₀ x) ^ (1 - t) * (k ^ t * (f₀ x) ^ t)) := by
            rw [show k ^ (-t) * ((f₀ x) ^ (1 - t) * (k ^ t * (f₀ x) ^ t)) =
              (k ^ (-t) * k ^ t) * ((f₀ x) ^ (1 - t) * (f₀ x) ^ t) by ring,
              ← Real.rpow_add hk, neg_add_cancel, Real.rpow_zero, ← rpow_split_mul h0 t, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h0.le _)) (Real.rpow_nonneg hk.le _)
/-- **Chernoff Type II Error Bound**: for `k > 0`, `t ∈ [0, 1]`, normalized `f₁`, and an LRT `φ`
at threshold `k`, `typeIIError P₁ φ ≤ k ^ (1 - t) * chernoffIntegral μ f₀ f₁ t`. -/
theorem chernoff_typeII_bound (hf₁_one : ∫ x, f₁ x ∂μ = 1) {k t : ℝ} (hk : 0 < k)
    (ht : t ∈ Icc (0 : ℝ) 1) {φ : RandomizedTest X} (hLRT : IsLikelihoodRatioTest μ f₀ f₁ k φ) :
    typeIIError (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ ≤
      k ^ (1 - t) * chernoffIntegral μ f₀ f₁ t := by
  rw [typeIIError_withDensity μ hf₁_meas hf₁_nn hf₁_int hf₁_one φ, chernoffIntegral_def,
    ← integral_const_mul]
  refine integral_mono_ae (φ.compl.integrable_mul_density hf₁_int)
    ((integrable_chernoffIntegrand μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int ht).const_mul
      _) ?_
  filter_upwards [(isLikelihoodRatioTest_iff.mp hLRT).1] with x hx1
  have hnn : 0 ≤ k ^ (1 - t) * ((f₀ x) ^ (1 - t) * (f₁ x) ^ t) := mul_nonneg
    (Real.rpow_nonneg hk.le _) (mul_nonneg (Real.rpow_nonneg (hf₀_nn x) _)
      (Real.rpow_nonneg (hf₁_nn x) _))
  by_cases hgt : k * f₀ x < f₁ x
  · simpa only [hx1 hgt, sub_self, zero_mul] using hnn
  · rcases eq_or_lt_of_le (hf₁_nn x) with h0 | h0
    · simpa only [← h0, mul_zero] using hnn
    · have h1 : (f₁ x) ^ (1 - t) ≤ k ^ (1 - t) * (f₀ x) ^ (1 - t) := by
        rw [← Real.mul_rpow hk.le (hf₀_nn x)]
        exact Real.rpow_le_rpow h0.le (not_lt.mp hgt) (sub_nonneg.mpr ht.2)
      calc (1 - φ x) * f₁ x ≤ f₁ x :=
            mul_le_of_le_one_left h0.le (sub_le_self 1 (φ.apply_nonneg x))
        _ = (f₁ x) ^ (1 - t) * (f₁ x) ^ t := rpow_split_mul h0 t
        _ ≤ (k ^ (1 - t) * (f₀ x) ^ (1 - t)) * (f₁ x) ^ t :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h0.le _)
        _ = _ := by ring
/-- **Chernoff Bayes Error-Sum Bound**: for `t ∈ [0, 1]` and a unit-threshold LRT `φ`,
`testSize P₀ φ + typeIIError P₁ φ ≤ chernoffIntegral μ f₀ f₁ t`. -/
theorem chernoff_errorSum_le (hf₁_one : ∫ x, f₁ x ∂μ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {φ : RandomizedTest X} (hLRT : IsLikelihoodRatioTest μ f₀ f₁ 1 φ) :
    testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ +
        typeIIError (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ ≤
      chernoffIntegral μ f₀ f₁ t := by
  have hint1 : Integrable (fun x ↦ (1 - φ x) * f₁ x) μ := by
    simpa only [RandomizedTest.compl_apply] using φ.compl.integrable_mul_density hf₁_int
  rw [testSize_withDensity μ hf₀_meas hf₀_nn,
    typeIIError_withDensity μ hf₁_meas hf₁_nn hf₁_int hf₁_one, chernoffIntegral_def,
    ← integral_add (φ.integrable_mul_density hf₀_int) hint1]
  refine integral_mono_ae ((φ.integrable_mul_density hf₀_int).add hint1)
    (integrable_chernoffIntegrand μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int ht) ?_
  filter_upwards [(isLikelihoodRatioTest_iff.mp hLRT).1, (isLikelihoodRatioTest_iff.mp hLRT).2]
    with x h1 h0
  suffices φ x * f₀ x + (1 - φ x) * f₁ x = min (f₀ x) (f₁ x) by
    rw [this]; exact min_le_rpow_mul (hf₀_nn x) (hf₁_nn x) ht
  rcases lt_trichotomy (f₀ x) (f₁ x) with hlt | heq | hgt
  · rw [h1 (by simpa using hlt), min_eq_left hlt.le]; ring
  · rw [heq, min_self]; ring
  · rw [h0 (by simpa using hgt), min_eq_right hgt.le]; ring
/-- **Chernoff Product Error-Sum Decay**: for `n`-fold i.i.d. product measures of `f₀, f₁`, a
unit-threshold LRT achieves Bayes error sum at most `(chernoffIntegral μ f₀ f₁ t) ^ n`. -/
theorem chernoff_product_errorSum_le [SigmaFinite μ] (hf₁_one : ∫ x, f₁ x ∂μ = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) {φ : RandomizedTest (Fin n → X)}
    (hLRT : IsLikelihoodRatioTest (Measure.pi fun _ : Fin n ↦ μ)
      (prodDensity f₀) (prodDensity f₁) 1 φ) :
    testSize (Measure.pi fun _ : Fin n ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ +
        typeIIError (Measure.pi fun _ : Fin n ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) φ ≤
      (chernoffIntegral μ f₀ f₁ t) ^ n := by
  rw [pi_withDensity_ofReal μ hf₀_nn hf₀_int n, pi_withDensity_ofReal μ hf₁_nn hf₁_int n,
    ← chernoffIntegral_pi μ hf₀_nn hf₁_nn t n]
  exact chernoff_errorSum_le (Measure.pi fun _ : Fin n ↦ μ)
    (Finset.measurable_prod _ fun i _ ↦ hf₀_meas.comp (measurable_pi_apply i))
    (Finset.measurable_prod _ fun i _ ↦ hf₁_meas.comp (measurable_pi_apply i))
    (fun x ↦ Finset.prod_nonneg fun i _ ↦ hf₀_nn (x i))
    (fun x ↦ Finset.prod_nonneg fun i _ ↦ hf₁_nn (x i))
    (Integrable.fintype_prod fun _ : Fin n ↦ hf₀_int)
    (Integrable.fintype_prod fun _ : Fin n ↦ hf₁_int)
    (by simp only [Function.comp_apply]; rw [integral_fintype_prod_eq_pow (f := f₁), hf₁_one,
      one_pow]) ht hLRT

end ChernoffBounds

/-- **Binary KL Data-Processing Inequality**: for `P₀ ≪ P₁` with integrable `llr P₀ P₁` and any
test `φ` with `0 < typeIIError P₁ φ < 1`,
`binaryKLDiv (1 - testSize P₀ φ) (typeIIError P₁ φ) ≤ (klDiv P₀ P₁).toReal`. -/
theorem binaryKLDiv_le_klDiv {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (h_ac : P₀ ≪ P₁) (h_int : Integrable (llr P₀ P₁) P₀)
    (φ : RandomizedTest X) (hβ0 : 0 < typeIIError P₁ φ) (hβ1 : typeIIError P₁ φ < 1) :
    binaryKLDiv (1 - testSize P₀ φ) (typeIIError P₁ φ) ≤ (klDiv P₀ P₁).toReal := by
  set β := typeIIError P₁ φ; set p := 1 - testSize P₀ φ; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let r : X → ℝ := fun x ↦ (P₀.rnDeriv P₁ x).toReal
  have hkl_int : Integrable (fun x ↦ klFun (r x)) P₁ := (integrable_klFun_rnDeriv_iff h_ac).2 h_int
  have hw : ∀ (ψ : RandomizedTest X) (c : ℝ), 0 < c → ∫ x, ψ x ∂P₁ = c →
      c * klFun ((∫ x, ψ x * r x ∂P₁) / c) ≤ ∫ x, ψ x * klFun (r x) ∂P₁ := by
    intro ψ c hc hψc
    let Q : Measure X := (ENNReal.ofReal c)⁻¹ • P₁.withDensity fun x ↦ ENNReal.ofReal (ψ x)
    have : IsProbabilityMeasure Q := ⟨by
      simp only [Q, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (ψ.integrable P₁) (ae_of_all _ ψ.apply_nonneg), hψc]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top⟩
    have hQi : ∀ g : X → ℝ, ∫ x, g x ∂Q = c⁻¹ * ∫ x, ψ x * g x ∂P₁ := fun g ↦ by
      simp only [Q, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le,
        smul_eq_mul]
      rw [integral_withDensity_eq_integral_toReal_smul ψ.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; congr 1 with x; rw [ENNReal.toReal_ofReal (ψ.apply_nonneg x), smul_eq_mul]
    have hQint : ∀ g : X → ℝ, Integrable g P₁ → Integrable g Q := fun g hg ↦
      Integrable.smul_measure ((integrable_withDensity_iff ψ.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr ((ψ.integrable_mul_density hg).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal (ψ.apply_nonneg x),
          mul_comm]))) (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')
    have hj := convexOn_klFun.map_integral_le continuous_klFun.continuousOn isClosed_Ici
      (ae_of_all Q fun _ ↦ ENNReal.toReal_nonneg) (hQint r Measure.integrable_toReal_rnDeriv)
      (hQint _ hkl_int)
    rw [hQi r, hQi _, ← div_eq_inv_mul] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
  have hr_eq : ∀ ψ : RandomizedTest X, ∫ x, ψ x * r x ∂P₁ = testSize P₀ ψ := fun ψ ↦
    (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)).trans
      (integral_toReal_rnDeriv_mul h_ac (f := fun x ↦ ψ x))
  have h1 : β * klFun (p / β) ≤ ∫ x, φ.compl x * klFun (r x) ∂P₁ := by
    have hp : testSize P₀ φ.compl = p := by
      rw [← typeIIError_eq_testSize_compl P₀ φ, typeIIError_def, testPower_def, ← testSize_def]
    simpa only [hr_eq, hp] using hw φ.compl β hβ0 (typeIIError_eq_testSize_compl P₁ φ).symm
  have h2 : (1 - β) * klFun ((1 - p) / (1 - β)) ≤ ∫ x, φ x * klFun (r x) ∂P₁ := by
    have h1p : testSize P₀ φ = 1 - p := by dsimp only [p]; ring
    simpa only [hr_eq, h1p] using hw φ (1 - β) h1β
      (by dsimp only [β]; rw [typeIIError_def, testPower_def]; ring)
  rw [binaryKLDiv_eq_add_mul_klFun p ⟨hβ0, hβ1⟩, toReal_klDiv_eq_integral_klFun h_ac]
  calc _ ≤ (∫ x, φ.compl x * klFun (r x) ∂P₁) + ∫ x, φ x * klFun (r x) ∂P₁ := add_le_add h1 h2
    _ = ∫ x, (φ.compl x * klFun (r x) + φ x * klFun (r x)) ∂P₁ :=
        (integral_add (φ.compl.integrable_mul_density hkl_int)
          (φ.integrable_mul_density hkl_int)).symm
    _ = ∫ x, klFun (r x) ∂P₁ := by congr 1 with x; rw [RandomizedTest.compl_apply]; ring
/-- **Finite-Sample KL Converse Bound (Stein–Fano)**: for `P₀ ≪ P₁` with integrable `llr P₀ P₁`
and any test `φ` of size `≤ α < 1`,
`Real.exp (-((klDiv P₀ P₁).toReal + Real.log 2) / (1 - α)) ≤ typeIIError P₁ φ`. -/
theorem stein_converse_kl_bound {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (h_ac : P₀ ≪ P₁) (h_int : Integrable (llr P₀ P₁) P₀)
    {α : ℝ} (hα : α < 1) {φ : RandomizedTest X} (hsize : testSize P₀ φ ≤ α) :
    Real.exp (-((klDiv P₀ P₁).toReal + Real.log 2) / (1 - α)) ≤ typeIIError P₁ φ := by
  have hβ_pos : 0 < typeIIError P₁ φ := by
    rcases eq_or_lt_of_le (typeIIError_nonneg P₁ φ) with h0 | hpos
    · exfalso
      have h0' : testSize P₀ φ.compl = 0 := integral_eq_zero_of_ae (h_ac.ae_eq
        ((integral_eq_zero_iff_of_nonneg φ.compl.apply_nonneg (φ.compl.integrable P₁)).mp
          (by rw [← testSize_def, ← typeIIError_eq_testSize_compl P₁ φ, ← h0])))
      rw [← typeIIError_eq_testSize_compl P₀ φ, typeIIError_def, testPower_def, ← testSize_def]
        at h0'; linarith
    · exact hpos
  rcases eq_or_lt_of_le (typeIIError_le_one P₁ φ) with hβ1 | hβ1
  · rw [hβ1]
    refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.mpr hα.le))
    linarith [ENNReal.toReal_nonneg (a := klDiv P₀ P₁), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · set β := typeIIError P₁ φ; set p := 1 - testSize P₀ φ
    have hp0 : 0 ≤ p := sub_nonneg.mpr (testSize_le_one P₀ φ)
    have hp1 : p ≤ 1 := sub_le_self 1 (testSize_nonneg P₀ φ)
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    have hlog_sub : ∀ {u v : ℝ}, 0 ≤ u → 0 < v →
        u * Real.log (u / v) = u * Real.log u - u * Real.log v := fun hu hv ↦ by
      rcases eq_or_lt_of_le hu with rfl | hup
      · simp
      · rw [Real.log_div hup.ne' hv.ne']; ring
    have hdpi := binaryKLDiv_le_klDiv h_ac h_int φ hβ_pos hβ1
    rw [binaryKLDiv_def, hlog_sub hp0 hβ_pos, hlog_sub (sub_nonneg.mpr hp1) h1β] at hdpi
    have hent : -Real.log 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) := by
      have h0 : 0 ≤ binaryKLDiv p (1 / 2) := binaryKLDiv_nonneg ⟨hp0, hp1⟩ (by norm_num)
      rw [binaryKLDiv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog_sub hp0 (by norm_num),
        hlog_sub (sub_nonneg.mpr hp1) (by norm_num), Real.log_div one_ne_zero (by norm_num),
        Real.log_one, zero_sub] at h0; linarith
    have hneg_term : 0 ≤ -(1 - p) * Real.log (1 - β) := mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (sub_nonneg.mpr hp1)) (Real.log_nonpos h1β.le (sub_le_self 1 hβ_pos.le))
    have hlogβ : Real.log β ≤ 0 := Real.log_nonpos hβ_pos.le hβ1.le
    exact (Real.exp_le_exp.mpr ((div_le_iff₀ (sub_pos.mpr hα)).mpr (by nlinarith))).trans_eq
      (Real.exp_log hβ_pos)

/-- Optimal Type II error probability $\beta^*(\alpha)$ among randomized tests of size `≤ α`. -/
def optimalTypeIIError (P₀ P₁ : Measure X) (α : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ φ : RandomizedTest X, testSize P₀ φ ≤ α ∧ typeIIError P₁ φ = r}
/-- Definitional unfolding of `Statistics.Testing.optimalTypeIIError`. -/
lemma optimalTypeIIError_def (P₀ P₁ : Measure X) (α : ℝ) :
    optimalTypeIIError P₀ P₁ α =
      sInf {r : ℝ | ∃ φ : RandomizedTest X, testSize P₀ φ ≤ α ∧ typeIIError P₁ φ = r} := (rfl)

section SteinProduct
private def steinTypicalSet (f₀ f₁ : X → ℝ) (D : ℝ) (n : ℕ) (ε : ℝ) : Set (Fin n → X) :=
  {x | (∀ i : Fin n, 0 < f₀ (x i) ∧ 0 < f₁ (x i)) ∧
    |(∑ i : Fin n, Real.log (f₀ (x i) / f₁ (x i))) - (n : ℝ) * D| ≤ (n : ℝ) * ε}
private lemma measurableSet_steinTypicalSet {f₀ f₁ : X → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁) (D : ℝ) (n : ℕ) (ε : ℝ) :
    MeasurableSet (steinTypicalSet f₀ f₁ D n ε) :=
  ((show {x : Fin n → X | ∀ i : Fin n, 0 < f₀ (x i) ∧ 0 < f₁ (x i)} =
      ⋂ i : Fin n, ({x : Fin n → X | 0 < f₀ (x i)} ∩ {x : Fin n → X | 0 < f₁ (x i)}) by
        ext x; simp) ▸
    MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const (hf₀_meas.comp (measurable_pi_apply i))).inter
        (measurableSet_lt measurable_const (hf₁_meas.comp (measurable_pi_apply i)))).inter
    (measurableSet_le (continuous_abs.measurable.comp ((Finset.measurable_sum _ fun i _ ↦
      ((hf₀_meas.div hf₁_meas).log).comp (measurable_pi_apply i)).sub measurable_const))
      measurable_const)
omit [MeasurableSpace X] in
private lemma prod_div_eq_exp_sum {f₀ f₁ : X → ℝ} {n : ℕ} {x : Fin n → X}
    (hx : ∀ i : Fin n, 0 < f₀ (x i) ∧ 0 < f₁ (x i)) :
    (∏ i : Fin n, f₀ (x i) / f₁ (x i)) =
      Real.exp (∑ i : Fin n, Real.log (f₀ (x i) / f₁ (x i))) :=
  (Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (div_pos (hx i).1 (hx i).2)).symm).trans
    (Real.exp_sum _ _).symm

variable (μ : Measure X) {f₀ f₁ : X → ℝ} (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
  (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
include hf₀_meas hf₁_meas hf₀_nn hf₁_nn

omit hf₀_nn in
private lemma withDensity_div_eq_of_ac
    (h_ac : (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ≪
      (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x))) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).withDensity
        (fun x ↦ ENNReal.ofReal (f₀ x / f₁ x)) =
      μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x) := by
  have hdiv : Measurable fun x ↦ f₀ x / f₁ x := hf₀_meas.div hf₁_meas
  rw [← withDensity_mul μ hf₁_meas.ennreal_ofReal hdiv.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  have hs : MeasurableSet {x : X | f₁ x = 0} := measurableSet_eq_fun hf₁_meas measurable_const
  have hnull0 := h_ac (by
    rw [withDensity_apply _ hs]
    exact (setLIntegral_eq_zero_iff' hs hf₁_meas.ennreal_ofReal.aemeasurable).mpr
      (ae_of_all _ fun x hx ↦ by rw [hx, ENNReal.ofReal_zero]))
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs
    hf₀_meas.ennreal_ofReal.aemeasurable] at hnull0
  filter_upwards [hnull0] with x hx; dsimp only [Pi.mul_apply]
  rcases eq_or_lt_of_le (hf₁_nn x) with h1 | h1
  · rw [← h1, ENNReal.ofReal_zero, zero_mul, hx h1.symm]
  · rw [← ENNReal.ofReal_mul h1.le, mul_div_cancel₀ _ h1.ne']

variable (hf₀_int : Integrable f₀ μ) (hf₁_int : Integrable f₁ μ)
  (hf₀_one : ∫ x, f₀ x ∂μ = 1) (hf₁_one : ∫ x, f₁ x ∂μ = 1)
  (h_ac : (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ≪
    (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))
include hf₀_int hf₁_int hf₀_one hf₁_one h_ac

private lemma llr_ae_eq_log_div :
    llr (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) =ᵐ[
      μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)] fun x ↦ Real.log (f₀ x / f₁ x) := by
  have := isProb_wd hf₀_nn hf₀_int hf₀_one
  have := isProb_wd hf₁_nn hf₁_int hf₁_one
  have hrn : (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)).rnDeriv
      (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) =ᵐ[
        μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)] fun x ↦ ENNReal.ofReal (f₀ x / f₁ x) := by
    rw [← withDensity_div_eq_of_ac μ hf₀_meas hf₁_meas hf₁_nn h_ac]
    exact Measure.rnDeriv_withDensity _ (hf₀_meas.div hf₁_meas).ennreal_ofReal
  filter_upwards [h_ac.ae_eq hrn] with x hx
  rw [llr_def]; dsimp only; rw [hx, ENNReal.toReal_ofReal (div_nonneg (hf₀_nn x) (hf₁_nn x))]
omit hf₁_int hf₁_one in
private lemma integrable_div_of_ac :
    Integrable (fun x ↦ f₀ x / f₁ x) (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) := by
  have := isProb_wd hf₀_nn hf₀_int hf₀_one
  refine ⟨(hf₀_meas.div hf₁_meas).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun x ↦ Real.eNorm_eq_ofReal
      (div_nonneg (hf₀_nn x) (hf₁_nn x)), ← setLIntegral_univ, ← withDensity_apply _ .univ,
    withDensity_div_eq_of_ac μ hf₀_meas hf₁_meas hf₁_nn h_ac]
  exact measure_lt_top _ univ
private lemma setIntegral_pi_withDensity_div {n : ℕ} {B : Set (Fin n → X)} (hB : MeasurableSet B)
    (ψ : RandomizedTest (Fin n → X)) :
    ∫ x in B, ψ x ∂(Measure.pi fun _ : Fin n ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) =
      ∫ x in B, ψ x * (∏ i : Fin n, f₀ (x i) / f₁ (x i))
        ∂(Measure.pi fun _ : Fin n ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) := by
  have := isProb_wd hf₁_nn hf₁_int hf₁_one
  let P₁n := Measure.pi fun _ : Fin n ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  let G : (Fin n → X) → ℝ := fun x ↦ ∏ i : Fin n, f₀ (x i) / f₁ (x i)
  have hpi_div : Measure.pi (fun _ : Fin n ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) =
      P₁n.withDensity (fun x ↦ ENNReal.ofReal (G x)) := by
    simpa only [P₁n, G, withDensity_div_eq_of_ac μ hf₀_meas hf₁_meas hf₁_nn h_ac] using
      pi_withDensity_ofReal (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (f := fun x ↦ f₀ x / f₁ x) (fun x ↦ div_nonneg (hf₀_nn x) (hf₁_nn x))
        (integrable_div_of_ac μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₀_one h_ac) n
  let χ : RandomizedTest (Fin n → X) := ⟨B.indicator ψ, ψ.measurable.indicator hB,
    fun x ↦ indicator_nonneg (fun y _ ↦ ψ.apply_nonneg y) x,
    fun x ↦ by by_cases hx : x ∈ B <;> simp [hx, ψ.apply_le_one x]⟩
  have h1 := testSize_withDensity P₁n (f := G)
    (Finset.measurable_prod Finset.univ fun i _ ↦ (hf₀_meas.div hf₁_meas).comp
      (measurable_pi_apply i))
    (fun x ↦ Finset.prod_nonneg fun i _ ↦ div_nonneg (hf₀_nn (x i)) (hf₁_nn (x i))) χ
  rw [← hpi_div, testSize_def] at h1; rw [← integral_indicator hB, ← integral_indicator hB]
  refine h1.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  by_cases hx : x ∈ B <;> simp only [χ, RandomizedTest.coe_mk, hx, not_false_eq_true,
    indicator_of_mem, indicator_of_notMem, zero_mul, G]

variable (hℓ_lp : MemLp (fun x ↦ Real.log (f₀ x / f₁ x)) 2
  (μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)))
include hℓ_lp

private lemma stein_typical_compl_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let P₀ := μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
    let ℓ : X → ℝ := fun x ↦ Real.log (f₀ x / f₁ x)
    let D := ∫ x, ℓ x ∂P₀; let σsq := ∫ x, (ℓ x - D) ^ 2 ∂P₀
    (Measure.pi fun _ : Fin n ↦ P₀).real (steinTypicalSet f₀ f₁ D n ε)ᶜ ≤
      σsq / ((n : ℝ) * ε ^ 2) := by
  intro P₀ ℓ D σsq
  have := isProb_wd hf₀_nn hf₀_int hf₀_one
  have := isProb_wd hf₁_nn hf₁_int hf₁_one
  let P₀n := Measure.pi fun _ : Fin n ↦ P₀
  have hℓ_meas : Measurable ℓ := (hf₀_meas.div hf₁_meas).log
  have hpos_all : ∀ᵐ x ∂P₀n, ∀ i : Fin n, 0 < f₀ (x i) ∧ 0 < f₁ (x i) := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ P₀) i).quasiMeasurePreserving.ae
      ((ae_pos_wd hf₀_meas hf₀_nn).and
        (h_ac.ae_le (ae_pos_wd hf₁_meas hf₁_nn)))
  let S : (Fin n → X) → ℝ := fun x ↦ ∑ i : Fin n, ℓ (x i)
  have hS_lp : MemLp S 2 P₀n := memLp_finset_sum_helper Finset.univ fun i _ ↦
    hℓ_lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P₀) i)
  have hS_mean : ∫ x, S x ∂P₀n = (n : ℝ) * D := by
    rw [(integral_finset_sum_helper Finset.univ fun i _ ↦
      integrable_comp_eval (μ := fun _ : Fin n ↦ P₀) (hℓ_lp.integrable one_le_two)).2]
    have hi : ∀ i : Fin n, ∫ x, ℓ (x i) ∂P₀n = D := fun i ↦
      integral_comp_eval (μ := fun _ : Fin n ↦ P₀) hℓ_meas.aestronglyMeasurable
    change (∑ i : Fin n, ∫ x, ℓ (x i) ∂P₀n) = (n : ℝ) * D; simp [hi]
  have hS_var : variance S P₀n = (n : ℝ) * σsq := by
    rw [show S = ∑ i : Fin n, fun x : Fin n → X ↦ ℓ (x i) from funext fun x ↦ by simp [S],
      variance_sum_pi (μ := fun _ : Fin n ↦ P₀) (X := fun _ : Fin n ↦ ℓ) (fun _ ↦ hℓ_lp),
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, variance_eq_integral hℓ_meas.aemeasurable]
  have hsub_ae : (steinTypicalSet f₀ f₁ D n ε)ᶜ ≤ᵐ[P₀n]
      {x | (n : ℝ) * ε ≤ |S x - ∫ y, S y ∂P₀n|} := by
    filter_upwards [hpos_all] with x hpos hx
    simp only [mem_compl_iff, steinTypicalSet, mem_ofPred_eq, not_and_or, not_le] at hx
    exact hx.elim (absurd hpos) fun hgt ↦ by simpa only [hS_mean] using hgt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono_ae hsub_ae).trans
    ((meas_ge_le_variance_div_sq hS_lp (mul_pos hn_pos hε)).trans (by
      rw [hS_var]; exact ENNReal.ofReal_le_ofReal (le_of_eq (by
        field_simp [hn_pos.ne', hε.ne'])))))).trans_eq (ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg hn_pos.le (sq_nonneg _))))

/-- **Stein Achievability Finite-Sample Bound**: for `n ≥ 1`, `ε > 0`, and square-integrable
log-likelihood ratio under `P₀`, there exists `φ_n` with `testSize (P₀^⊗n) φ_n ≤ σ² / (n * ε²)`
and `typeIIError (P₁^⊗n) φ_n ≤ exp (-n * (D - ε))`. -/
theorem stein_achievability_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let P₀ := μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
    let P₁ := μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
    let ℓ : X → ℝ := fun x ↦ Real.log (f₀ x / f₁ x)
    let D := ∫ x, ℓ x ∂P₀; let σsq := ∫ x, (ℓ x - D) ^ 2 ∂P₀
    ∃ φ : RandomizedTest (Fin n → X),
      testSize (Measure.pi fun _ : Fin n ↦ P₀) φ ≤ σsq / ((n : ℝ) * ε ^ 2) ∧
      typeIIError (Measure.pi fun _ : Fin n ↦ P₁) φ ≤ Real.exp (-(n : ℝ) * (D - ε)) := by
  intro P₀ P₁ ℓ D σsq
  have := isProb_wd hf₀_nn hf₀_int hf₀_one
  have := isProb_wd hf₁_nn hf₁_int hf₁_one
  let P₀n := Measure.pi fun _ : Fin n ↦ P₀; let P₁n := Measure.pi fun _ : Fin n ↦ P₁
  let B := steinTypicalSet f₀ f₁ D n ε
  have hB_meas := measurableSet_steinTypicalSet hf₀_meas hf₁_meas D n ε
  refine ⟨RandomizedTest.indicator hB_meas.compl, by
    rw [testSize_indicator P₀n hB_meas.compl]
    exact stein_typical_compl_le μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int hf₀_one hf₁_one
      h_ac hℓ_lp hn hε, ?_⟩
  rw [typeIIError_def, testPower_indicator P₁n hB_meas.compl, probReal_compl_eq_one_sub hB_meas,
    sub_sub_cancel]
  have hG_int : Integrable (fun x : Fin n → X ↦ ∏ i : Fin n, f₀ (x i) / f₁ (x i)) P₁n :=
    Integrable.fintype_prod fun _ : Fin n ↦
      integrable_div_of_ac μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₀_one h_ac
  have hP₀n_B : P₀n.real B = ∫ x in B, (∏ i : Fin n, f₀ (x i) / f₁ (x i)) ∂P₁n := by
    simpa [P₀n, P₁n, P₀, P₁, setIntegral_const] using setIntegral_pi_withDensity_div μ hf₀_meas
      hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int hf₀_one hf₁_one h_ac hB_meas
      (RandomizedTest.const 1 zero_le_one le_rfl)
  calc P₁n.real B = ∫ _ in B, (1 : ℝ) ∂P₁n := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x in B, Real.exp (-(n : ℝ) * (D - ε)) * (∏ i : Fin n, f₀ (x i) / f₁ (x i)) ∂P₁n :=
        setIntegral_mono_on integrableOn_const (hG_int.integrableOn.const_mul _) hB_meas fun x hx ↦
          by rw [prod_div_eq_exp_sum hx.1, ← Real.exp_add]
             exact Real.one_le_exp (by linarith [(abs_le.mp hx.2).1])
    _ = Real.exp (-(n : ℝ) * (D - ε)) * P₀n.real B := by rw [integral_const_mul, hP₀n_B]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left measureReal_le_one (Real.exp_pos _).le

/-- **Stein Sharp Finite-Sample Converse**: for `n ≥ 1`, `ε > 0`, and any test `φ` on `Fin n → X`
of size `≤ α`, `((1 - α) - σ² / (n * ε²)) * exp (-n * (D + ε)) ≤ typeIIError (P₁^⊗n) φ`. -/
theorem stein_converse_sharp_bound {n : ℕ} (hn : 1 ≤ n) {ε α : ℝ} (hε : 0 < ε)
    {φ : RandomizedTest (Fin n → X)}
    (hsize : testSize (Measure.pi fun _ : Fin n ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) φ
      ≤ α) :
    let P₀ := μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
    let P₁ := μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
    let ℓ : X → ℝ := fun x ↦ Real.log (f₀ x / f₁ x)
    let D := ∫ x, ℓ x ∂P₀; let σsq := ∫ x, (ℓ x - D) ^ 2 ∂P₀
    ((1 - α) - σsq / ((n : ℝ) * ε ^ 2)) * Real.exp (-(n : ℝ) * (D + ε)) ≤
      typeIIError (Measure.pi fun _ : Fin n ↦ P₁) φ := by
  intro P₀ P₁ ℓ D σsq
  have := isProb_wd hf₀_nn hf₀_int hf₀_one
  have := isProb_wd hf₁_nn hf₁_int hf₁_one
  let P₀n := Measure.pi fun _ : Fin n ↦ P₀; let P₁n := Measure.pi fun _ : Fin n ↦ P₁
  let B := steinTypicalSet f₀ f₁ D n ε
  have hB_meas := measurableSet_steinTypicalSet hf₀_meas hf₁_meas D n ε
  have hG_int : Integrable (fun x : Fin n → X ↦ ∏ i : Fin n, f₀ (x i) / f₁ (x i)) P₁n :=
    Integrable.fintype_prod fun _ : Fin n ↦
      integrable_div_of_ac μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₀_one h_ac
  have h1 : Real.exp (-(n : ℝ) * (D + ε)) * ∫ x in B, φ.compl x ∂P₀n ≤ typeIIError P₁n φ := by
    rw [setIntegral_pi_withDensity_div μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int hf₀_one
        hf₁_one h_ac hB_meas φ.compl, ← integral_const_mul, typeIIError_eq_testSize_compl P₁n φ,
      testSize_def]
    refine (setIntegral_mono_on ((φ.compl.integrable_mul_density hG_int).integrableOn.const_mul _)
      (φ.compl.integrable P₁n).integrableOn hB_meas fun x hx ↦ ?_).trans
      (setIntegral_le_integral (φ.compl.integrable P₁n) (ae_of_all _ φ.compl.apply_nonneg))
    rw [prod_div_eq_exp_sum hx.1, show Real.exp (-(n : ℝ) * (D + ε)) * (φ.compl x * Real.exp _) =
      φ.compl x * Real.exp (-(n : ℝ) * (D + ε) + ∑ i : Fin n, ℓ (x i)) by rw [Real.exp_add]; ring]
    exact mul_le_of_le_one_right (φ.compl.apply_nonneg x)
      (Real.exp_le_one_iff.mpr (by linarith [(abs_le.mp hx.2).2]))
  have h2 : (1 - α) - σsq / ((n : ℝ) * ε ^ 2) ≤ ∫ x in B, φ.compl x ∂P₀n := by
    have hsplit : ∫ x, φ.compl x ∂P₀n = (∫ x in B, φ.compl x ∂P₀n) + ∫ x in Bᶜ, φ.compl x ∂P₀n := by
      rw [← setIntegral_union disjoint_compl_right hB_meas.compl
        (φ.compl.integrable P₀n).integrableOn (φ.compl.integrable P₀n).integrableOn,
        union_compl_self, Measure.restrict_univ]
    have hBc : ∫ x in Bᶜ, φ.compl x ∂P₀n ≤ P₀n.real Bᶜ := (setIntegral_mono_on
      (φ.compl.integrable P₀n).integrableOn integrableOn_const hB_meas.compl fun x _ ↦
        φ.compl.apply_le_one x).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_one])
    have htot : 1 - α ≤ ∫ x, φ.compl x ∂P₀n := by
      rw [← testSize_def, ← typeIIError_eq_testSize_compl P₀n φ, typeIIError_def, testPower_def,
        ← testSize_def]; linarith
    linarith [stein_typical_compl_le μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int
      hf₀_one hf₁_one h_ac hℓ_lp hn hε]
  exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h1)

/-- **Chernoff–Stein Lemma**: for `α ∈ (0, 1)`, normalized `f₀, f₁` with `P₀ ≪ P₁`, and
square-integrable log-likelihood ratio under `P₀`,
$-\frac{1}{n} \log \beta_n^*(\alpha) \to D_{\mathrm{KL}}(P_0 \| P_1)$ as $n \to \infty$. -/
theorem stein_lemma_tendsto {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let P₀ := μ.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
    let P₁ := μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
    Tendsto
      (fun n : ℕ ↦ -Real.log (optimalTypeIIError
        (Measure.pi fun _ : Fin n ↦ P₀) (Measure.pi fun _ : Fin n ↦ P₁) α) / (n : ℝ))
      atTop (nhds (klDiv P₀ P₁).toReal) := by
  intro P₀ P₁
  have := isProb_wd hf₀_nn hf₀_int hf₀_one
  have := isProb_wd hf₁_nn hf₁_int hf₁_one
  let ℓ : X → ℝ := fun x ↦ Real.log (f₀ x / f₁ x)
  let D := ∫ x, ℓ x ∂P₀; let σsq := ∫ x, (ℓ x - D) ^ 2 ∂P₀
  have hD_eq : (klDiv P₀ P₁).toReal = D := by
    rw [toReal_klDiv_of_measure_eq h_ac (by rw [measure_univ, measure_univ]),
      integral_congr_ae (llr_ae_eq_log_div μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int
        hf₀_one hf₁_one h_ac)]
  rw [hD_eq, Metric.tendsto_atTop]; intro δ hδ
  set ε := δ / 2 with hε_eq; have hε : 0 < ε := half_pos hδ
  have h1α : 0 < (1 - α) / 2 := half_pos (sub_pos.mpr hα.2)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (σsq / (α * ε ^ 2))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (σsq / (((1 - α) / 2) * ε ^ 2))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (-Real.log ((1 - α) / 2) / ε)
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₃ 1) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hdiv : ∀ {a b : ℝ} {N : ℕ}, 0 < b → a / b < N → N ≤ n → a / (n : ℝ) < b :=
    fun hb hN hNn ↦ (div_lt_iff₀ hn_pos).mpr (by
      have := hN.trans_le (Nat.cast_le.mpr hNn); nlinarith [(div_lt_iff₀ hb).mp this])
  have hσ : ∀ {c : ℝ} {N : ℕ}, 0 < c → σsq / (c * ε ^ 2) < N → N ≤ n →
      σsq / ((n : ℝ) * ε ^ 2) ≤ c := fun hc hN hNn ↦ (div_le_iff₀
    (mul_pos hn_pos (sq_pos_of_pos hε))).mpr (by
      nlinarith [(div_lt_iff₀ hn_pos).mp (hdiv (mul_pos hc (sq_pos_of_pos hε)) hN hNn)])
  have hN₁n := hσ hα.1 hN₁ (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ _) hn))
  have hN₂n := hσ h1α hN₂ (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hn))
  have hN₃n := hdiv hε hN₃ (le_trans (le_max_left N₃ 1) (le_trans (le_max_right _ _) hn))
  let P₀n := Measure.pi fun _ : Fin n ↦ P₀; let P₁n := Measure.pi fun _ : Fin n ↦ P₁
  set Sset : Set ℝ := {r : ℝ | ∃ φ : RandomizedTest (Fin n → X),
    testSize P₀n φ ≤ α ∧ typeIIError P₁n φ = r}
  have hS_ne : Sset.Nonempty := ⟨_, RandomizedTest.const 0 le_rfl zero_le_one,
    by rw [testSize_const, zero_mul]; exact hα.1.le, rfl⟩
  have hS_lb : ∀ r ∈ Sset, ((1 - α) / 2) * Real.exp (-(n : ℝ) * (D + ε)) ≤ r := by
    rintro r ⟨φ, hφ, rfl⟩
    exact (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans
      (stein_converse_sharp_bound μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_int hf₁_int
        hf₀_one hf₁_one h_ac hℓ_lp hn1 hε hφ)
  have hβ_lb := le_csInf hS_ne hS_lb
  have hβ_pos : 0 < optimalTypeIIError P₀n P₁n α :=
    lt_of_lt_of_le (mul_pos h1α (Real.exp_pos _)) hβ_lb
  obtain ⟨φn, hφn_size, hφn_err⟩ := stein_achievability_bound μ hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_int hf₁_int hf₀_one hf₁_one h_ac hℓ_lp hn1 hε
  have hlog_ub : Real.log (optimalTypeIIError P₀n P₁n α) ≤ -(n : ℝ) * (D - ε) :=
    (Real.log_le_log hβ_pos ((csInf_le ⟨_, hS_lb⟩ ⟨φn, hφn_size.trans hN₁n, rfl⟩).trans
      hφn_err)).trans_eq (Real.log_exp _)
  have hlog_lb : Real.log ((1 - α) / 2) + -(n : ℝ) * (D + ε) ≤
      Real.log (optimalTypeIIError P₀n P₁n α) := by
    rw [← Real.log_exp (-(n : ℝ) * (D + ε)), ← Real.log_mul h1α.ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (mul_pos h1α (Real.exp_pos _)) hβ_lb
  have hlow : D - ε ≤ -Real.log (optimalTypeIIError P₀n P₁n α) / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr (by linarith)
  have hhigh : -Real.log (optimalTypeIIError P₀n P₁n α) / (n : ℝ) ≤
      D + ε + -Real.log ((1 - α) / 2) / (n : ℝ) := (div_le_iff₀ hn_pos).mpr (by
    have hmul : (D + ε + -Real.log ((1 - α) / 2) / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * (D + ε) - Real.log ((1 - α) / 2) := by field_simp [hn_pos.ne']; ring
    linarith)
  change dist (-Real.log (optimalTypeIIError P₀n P₁n α) / (n : ℝ)) D < δ
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end SteinProduct
end ChernoffAndStein

/-! ### Monotone likelihood ratio, exponential families, and Karlin–Rubin UMP -/
section KarlinRubin

/-- Monotone likelihood ratio (MLR) of `f : Θ → X → ℝ` in statistic `T : X → ℝ` wrt `μ`. -/
def HasMonotoneLikelihoodRatio {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]
    (μ : Measure X) (T : X → ℝ) (f : Θ → X → ℝ) : Prop :=
  ProbabilityTheory.HasMonotoneLikelihoodRatio μ T f
/-- Definitional unfolding of `Statistics.Testing.HasMonotoneLikelihoodRatio`. -/
lemma hasMonotoneLikelihoodRatio_def {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]
    (μ : Measure X) (T : X → ℝ) (f : Θ → X → ℝ) :
    HasMonotoneLikelihoodRatio μ T f = ProbabilityTheory.HasMonotoneLikelihoodRatio μ T f := (rfl)
/-- Equivalence characterization of `Statistics.Testing.HasMonotoneLikelihoodRatio`. -/
@[simp, grind =] lemma hasMonotoneLikelihoodRatio_iff {Θ X : Type*} [Preorder Θ]
    [MeasurableSpace X] {μ : Measure X} {T : X → ℝ} {f : Θ → X → ℝ} :
    HasMonotoneLikelihoodRatio μ T f ↔
      ∀ ⦃θ₀ θ₁ : Θ⦄, θ₀ ≤ θ₁ →
        ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ f θ₁ =ᵐ[μ] fun x ↦ g (T x) * f θ₀ x :=
  ProbabilityTheory.hasMonotoneLikelihoodRatio_iff
/-- Every one-parameter canonical exponential family has monotone likelihood ratio in `T`. -/
theorem hasMonotoneLikelihoodRatio_expFamily {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a T : X → ℝ) :
    HasMonotoneLikelihoodRatio μ T
      (fun η : {η : ℝ // (fun _ : Fin 1 ↦ η) ∈ naturalParamDomain μ a (fun x _ ↦ T x)} ↦
        expFamilyPDFReal μ a (fun x (_ : Fin 1) ↦ T x) (fun _ ↦ η.1)) := by
  rw [hasMonotoneLikelihoodRatio_iff]; intro η₀ η₁ hη
  let A₀ := logPartition μ a (fun x (_ : Fin 1) ↦ T x) (fun _ ↦ η₀.1)
  let A₁ := logPartition μ a (fun x (_ : Fin 1) ↦ T x) (fun _ ↦ η₁.1)
  refine ⟨fun u ↦ Real.exp (A₀ - A₁) * Real.exp ((η₁.1 - η₀.1) * u),
    fun u v huv ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr hη)))
      (Real.exp_pos _).le,
    fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, ae_of_all μ fun x ↦ ?_⟩
  simp only [expFamilyPDFReal_apply, Fin.sum_univ_one]
  change a x * Real.exp (η₁.1 * T x - A₁) =
    Real.exp (A₀ - A₁) * Real.exp ((η₁.1 - η₀.1) * T x) * (a x * Real.exp (η₀.1 * T x - A₀))
  have hrhs : Real.exp (A₀ - A₁) * Real.exp ((η₁.1 - η₀.1) * T x) *
      (a x * Real.exp (η₀.1 * T x - A₀)) =
      a x * Real.exp ((A₀ - A₁) + (η₁.1 - η₀.1) * T x + (η₀.1 * T x - A₀)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [hrhs]; congr 2; ring
/-- Bundled one-sided statistic threshold test rejecting for `T x > t` with weight `γ` on `= t`. -/
def statThresholdTest {X : Type*} [MeasurableSpace X] {T : X → ℝ} (hT : Measurable T)
    (t γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : RandomizedTest X :=
  RandomizedTest.ofIsRandomizedTest
    (ProbabilityTheory.isRandomizedTest_statThresholdTest hT t (γ := γ) ⟨hγ₀, hγ₁⟩)
/-- Pointwise evaluation of `Statistics.Testing.statThresholdTest`. -/
@[simp, grind =] lemma statThresholdTest_apply {X : Type*} [MeasurableSpace X] {T : X → ℝ}
    (hT : Measurable T) (t γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x : X) :
    statThresholdTest hT t γ hγ₀ hγ₁ x = if t < T x then 1 else if T x = t then γ else 0 := by
  change ProbabilityTheory.statThresholdTest T t γ x = _
  rw [ProbabilityTheory.statThresholdTest_apply]

section KarlinRubinThms
variable {Θ X : Type*} [Preorder Θ] [MeasurableSpace X] {μ : Measure X} {T : X → ℝ}
  (hT : Measurable T) {f : Θ → X → ℝ} (hf_meas : ∀ θ, Measurable (f θ))
  (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, Integrable (f θ) μ)
  (hf_one : ∀ θ, ∫ x, f θ x ∂μ = 1) (hmlr : HasMonotoneLikelihoodRatio μ T f)
include hf_meas hf_nn hf_int hf_one hmlr

/-- **Karlin–Rubin Power Monotonicity**: under MLR in `T`, the power function of
`statThresholdTest hT t γ hγ₀ hγ₁` is monotone nondecreasing in `θ`. -/
theorem karlin_rubin_power_mono (t γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Monotone (fun θ ↦ testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x))
        (statThresholdTest hT t γ hγ₀ hγ₁)) := by
  have := fun θ ↦ isProb_wd (hf_nn θ) (hf_int θ) (hf_one θ)
  have hmono := ProbabilityTheory.monotone_testPower_statThresholdTest hT hf_nn hf_int
    (fun θ ψ _ ↦ ProbabilityTheory.testPower_withDensity_ofReal μ (hf_meas θ) (hf_nn θ) ψ)
    hmlr t ⟨hγ₀, hγ₁⟩
  intro θ₀ θ₁ hθ; dsimp only
  rw [testPower_eq_probTestPower, testPower_eq_probTestPower,
    show (statThresholdTest hT t γ hγ₀ hγ₁ : X → ℝ) = ProbabilityTheory.statThresholdTest T t γ
      from funext fun x ↦ by
        rw [statThresholdTest_apply, ProbabilityTheory.statThresholdTest_apply]]
  exact hmono hθ
/-- **Karlin–Rubin One-Sided UMP Theorem**: under MLR in `T`, a threshold test of size `α` at
`θ₀` has size `≤ α` for `θ ≤ θ₀` and maximizes power at every alternative `θ₁ ≥ θ₀`. -/
theorem karlin_rubin_ump (θ₀ : Θ) {t γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hlevel : testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₀ x))
      (statThresholdTest hT t γ hγ₀ hγ₁) = α) :
    (∀ θ, θ ≤ θ₀ → testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x))
        (statThresholdTest hT t γ hγ₀ hγ₁) ≤ α) ∧
    (∀ θ₁, θ₀ ≤ θ₁ → ∀ φ : RandomizedTest X,
      (∀ θ, θ ≤ θ₀ → testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x)) φ ≤ α) →
      testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₁ x)) φ ≤
        testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₁ x))
          (statThresholdTest hT t γ hγ₀ hγ₁)) := by
  have := fun θ ↦ isProb_wd (hf_nn θ) (hf_int θ) (hf_one θ)
  have hcoe : (statThresholdTest hT t γ hγ₀ hγ₁ : X → ℝ) =
      ProbabilityTheory.statThresholdTest T t γ := funext fun x ↦ by
    rw [statThresholdTest_apply, ProbabilityTheory.statThresholdTest_apply]
  have hump := ProbabilityTheory.isUMPTest_statThresholdTest_withDensity hT hf_meas hf_nn hf_int
    hmlr θ₀ t ⟨hγ₀, hγ₁⟩
  rw [ProbabilityTheory.isUMPTest_iff] at hump
  refine ⟨fun θ hθ ↦ ?_, fun θ₁ hθ₁ φ hsize ↦ ?_⟩
  · have h := hump.2.1 θ hθ
    rwa [← hcoe, ← testSize_eq_probTestPower, ← testSize_eq_probTestPower, hlevel] at h
  · have h := hump.2.2 φ φ.isRandomizedTest (fun θ hθ ↦ by
      rw [← hcoe, ← testSize_eq_probTestPower, ← testSize_eq_probTestPower, hlevel]
      exact hsize θ hθ) θ₁ hθ₁
    rwa [← hcoe, ← testPower_eq_probTestPower, ← testPower_eq_probTestPower] at h
/-- **Karlin–Rubin Existence on `(0, 1)`**: for `α ∈ (0, 1)`, there exist `t` and `γ ∈ [0, 1]`
such that `statThresholdTest hT t γ` has exact size `α` at `θ₀` and is UMP for `θ ≤ θ₀` vs
`θ₀ ≤ θ`. -/
theorem karlin_rubin_exists_ump_Ioo (θ₀ : Θ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ (t γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1),
      testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₀ x))
        (statThresholdTest hT t γ hγ₀ hγ₁) = α ∧
      (∀ θ, θ ≤ θ₀ → testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x))
          (statThresholdTest hT t γ hγ₀ hγ₁) ≤ α) ∧
      (∀ θ₁, θ₀ ≤ θ₁ → ∀ φ : RandomizedTest X,
        (∀ θ, θ ≤ θ₀ → testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x)) φ ≤ α) →
        testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₁ x)) φ ≤
          testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₁ x))
            (statThresholdTest hT t γ hγ₀ hγ₁)) := by
  let P₀ := μ.withDensity fun x ↦ ENNReal.ofReal (f θ₀ x)
  have : IsProbabilityMeasure P₀ :=
    isProb_wd (hf_nn θ₀) (hf_int θ₀) (hf_one θ₀)
  let μT := P₀.map T; let t := μT.quantile (1 - α)
  let γ : ℝ := if μT.real {t} = 0 then 0 else (α - μT.real (Ioi t)) / μT.real {t}
  obtain ⟨hγ_mem, hint_eq⟩ := quantile_threshold_integral_eq (P := P₀) hT hα
  have hlevel : testSize P₀ (statThresholdTest hT t γ hγ_mem.1 hγ_mem.2) = α := by
    rw [testSize_def, show (statThresholdTest hT t γ hγ_mem.1 hγ_mem.2 : X → ℝ) =
        fun x ↦ (T ⁻¹' Ioi t).indicator 1 x + γ * (T ⁻¹' {t}).indicator 1 x from funext fun x ↦ by
      rw [statThresholdTest_apply]; by_cases h1 : t < T x
      · simp [h1, indicator_of_notMem (by simpa [mem_preimage, mem_singleton_iff] using h1.ne' :
          x ∉ T ⁻¹' {t})]
      · by_cases h2 : T x = t <;> simp [h1, h2]]
    exact hint_eq
  obtain ⟨hsize, hpow⟩ :=
    karlin_rubin_ump hT hf_meas hf_nn hf_int hf_one hmlr θ₀ hγ_mem.1 hγ_mem.2 hlevel
  exact ⟨t, γ, hγ_mem.1, hγ_mem.2, hlevel, hsize, hpow⟩
/-- **Karlin–Rubin Existence Theorem**: under MLR in `T`, for every `α ∈ [0, 1]` there exists a
UMP randomized test `φStar` of exact size `α` at `θ₀` (a `statThresholdTest` for `α ∈ (0, 1)`). -/
theorem karlin_rubin_exists_ump (θ₀ : Θ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ φStar : RandomizedTest X,
      testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₀ x)) φStar = α ∧
      (∀ θ, θ ≤ θ₀ → testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x)) φStar ≤ α) ∧
      (∀ θ₁, θ₀ ≤ θ₁ → ∀ φ : RandomizedTest X,
        (∀ θ, θ ≤ θ₀ → testSize (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x)) φ ≤ α) →
        testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₁ x)) φ ≤
          testPower (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₁ x)) φStar) ∧
      (α ∈ Ioo (0 : ℝ) 1 → ∃ (t γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1),
        φStar = statThresholdTest hT t γ hγ₀ hγ₁) := by
  have := fun θ ↦ isProb_wd (hf_nn θ) (hf_int θ) (hf_one θ)
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · refine ⟨RandomizedTest.const 0 le_rfl zero_le_one,
      by rw [testSize_const, zero_mul], fun θ _ ↦ by rw [testSize_const, zero_mul],
      fun θ₁ hθ₁ φ hsize ↦ ?_, fun h ↦ absurd h.1 (lt_irrefl 0)⟩
    have h0_le := hsize θ₀ le_rfl; rw [testSize_withDensity μ (hf_meas θ₀) (hf_nn θ₀)] at h0_le
    have hae0 : (fun x ↦ φ x * f θ₀ x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (φ.apply_nonneg x) (hf_nn θ₀ x))
        (φ.integrable_mul_density (hf_int θ₀))).mp
        (le_antisymm h0_le (integral_nonneg fun x ↦ mul_nonneg (φ.apply_nonneg x) (hf_nn θ₀ x)))
    obtain ⟨g, _, _, hg_ae⟩ := (hasMonotoneLikelihoodRatio_iff.mp hmlr) hθ₁
    rw [testPower_withDensity μ (hf_meas θ₁) (hf_nn θ₁), testPower_const, zero_mul]
    exact le_of_eq (integral_eq_zero_of_ae (by
      filter_upwards [hae0, hg_ae] with x hx hgx; dsimp only [Pi.zero_apply] at hx ⊢
      rw [hgx, show φ x * (g (T x) * f θ₀ x) = g (T x) * (φ x * f θ₀ x) by ring, hx, mul_zero]))
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · refine ⟨RandomizedTest.const 1 zero_le_one le_rfl,
        by rw [testSize_const, probReal_univ, mul_one],
        fun θ _ ↦ by rw [testSize_const, probReal_univ, mul_one],
        fun θ₁ _ φ _ ↦ by rw [testPower_const, probReal_univ, mul_one]; exact testPower_le_one _ φ,
        fun h ↦ absurd h.2 (lt_irrefl 1)⟩
    · obtain ⟨t, γ, hγ₀, hγ₁, hlevel, hsize, hpow⟩ :=
        karlin_rubin_exists_ump_Ioo hT hf_meas hf_nn hf_int hf_one hmlr θ₀ ⟨hα0, hα1⟩
      exact ⟨statThresholdTest hT t γ hγ₀ hγ₁, hlevel, hsize, hpow,
        fun _ ↦ ⟨t, γ, hγ₀, hγ₁, rfl⟩⟩

end KarlinRubinThms
end KarlinRubin

/-! ### Non-vacuity and non-tautology witnesses -/
section Witnesses

private def uniformBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_uniformBool : IsProbabilityMeasure uniformBool := ⟨by
  simp [uniformBool, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_uniformBool (g : Bool → ℝ) :
    ∫ b, g b ∂uniformBool = (g false + g true) / 2 := by
  have := isProbabilityMeasure_uniformBool
  rw [integral_fintype .of_finite]
  simp [uniformBool, Measure.real]
  ring

/-- Positive witness on `Bool` for `IsLikelihoodRatioTest` with probability measure and unit
densities. -/
theorem exists_isLikelihoodRatioTest_bool :
    ∃ (μ : Measure Bool) (f₀ f₁ : Bool → ℝ) (k : ℝ) (φ : RandomizedTest Bool),
      IsProbabilityMeasure μ ∧ (∀ b, 0 ≤ f₀ b) ∧ (∀ b, 0 ≤ f₁ b) ∧
      ∫ b, f₀ b ∂μ = 1 ∧ ∫ b, f₁ b ∂μ = 1 ∧ IsLikelihoodRatioTest μ f₀ f₁ k φ := by
  let f₀ : Bool → ℝ := fun _ ↦ 1
  let f₁ : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  refine ⟨uniformBool, f₀, f₁, 1,
    likelihoodRatioTest measurable_const .of_discrete 1 0 le_rfl zero_le_one,
    isProbabilityMeasure_uniformBool, fun _ ↦ zero_le_one, fun b ↦ by cases b <;> norm_num [f₁],
    by rw [integral_uniformBool]; norm_num [f₀], by rw [integral_uniformBool]; norm_num [f₁],
    isLikelihoodRatioTest_likelihoodRatioTest uniformBool measurable_const .of_discrete
      1 0 le_rfl zero_le_one⟩
/-- Negative witness on `Bool` for `IsLikelihoodRatioTest` with probability measure and unit
densities. -/
theorem exists_not_isLikelihoodRatioTest_bool :
    ∃ (μ : Measure Bool) (f₀ f₁ : Bool → ℝ) (k : ℝ) (φ : RandomizedTest Bool),
      IsProbabilityMeasure μ ∧ (∀ b, 0 ≤ f₀ b) ∧ (∀ b, 0 ≤ f₁ b) ∧
      ∫ b, f₀ b ∂μ = 1 ∧ ∫ b, f₁ b ∂μ = 1 ∧ ¬ IsLikelihoodRatioTest μ f₀ f₁ k φ := by
  let f₀ : Bool → ℝ := fun _ ↦ 1; let f₁ : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  refine ⟨uniformBool, f₀, f₁, 1, RandomizedTest.const 0 le_rfl zero_le_one,
    isProbabilityMeasure_uniformBool, fun _ ↦ zero_le_one, fun b ↦ by cases b <;> norm_num [f₁],
    by rw [integral_uniformBool]; norm_num [f₀], by rw [integral_uniformBool]; norm_num [f₁],
    fun h ↦ ?_⟩
  rw [isLikelihoodRatioTest_iff] at h
  have heq : (RandomizedTest.const 0 le_rfl zero_le_one : RandomizedTest Bool) true = 1 := by
    by_contra hne
    exact (by simp [uniformBool] : uniformBool {true} ≠ 0) (measure_mono_null (fun b hb ↦ by
      rw [mem_singleton_iff.mp hb]; exact fun imp ↦ hne (imp (by simp [f₀, f₁]; norm_num))) h.1)
  norm_num at heq
/-- The Gaussian location family `N(θ, 1)` has MLR in `id` wrt Lebesgue measure. -/
theorem hasMonotoneLikelihoodRatio_gaussianLoc :
    HasMonotoneLikelihoodRatio (volume : Measure ℝ) id (fun θ : ℝ ↦ gaussianPDFReal θ 1) := by
  have hmlr := hasMonotoneLikelihoodRatio_expFamily (volume : Measure ℝ) gaussianLocCarrier id
  rw [hasMonotoneLikelihoodRatio_iff] at hmlr ⊢; intro θ₀ θ₁ hθ
  have hmem : ∀ θ : ℝ, (fun _ : Fin 1 ↦ θ) ∈
      naturalParamDomain volume gaussianLocCarrier (fun x _ ↦ id x) := fun θ ↦ by
    change (fun _ : Fin 1 ↦ θ) ∈ naturalParamDomain volume gaussianLocCarrier gaussianLocStat
    rw [naturalParamDomain_gaussianLoc]; exact mem_univ _
  let Dom := {η : ℝ // (fun _ : Fin 1 ↦ η) ∈
    naturalParamDomain volume gaussianLocCarrier (fun x _ ↦ id x)}
  obtain ⟨g, hg_mono, hg_nn, hg_ae⟩ := hmlr (show (⟨θ₀, hmem θ₀⟩ : Dom) ≤ ⟨θ₁, hmem θ₁⟩ from hθ)
  refine ⟨g, hg_mono, hg_nn, ?_⟩
  have hpdf : ∀ θ : ℝ, expFamilyPDFReal volume gaussianLocCarrier (fun x _ ↦ id x) (fun _ ↦ θ) =
      gaussianPDFReal θ 1 := fun θ ↦ funext fun x ↦ by
    change expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat (fun _ ↦ θ) x = _
    rw [expFamilyPDFReal_apply, logPartition_gaussianLoc, gaussianLocCarrier_apply,
      gaussianPDFReal_def]
    simp only [Fin.sum_univ_one, gaussianLocStat_apply, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simpa only [hpdf] using hg_ae
/-- Non-degenerate instantiation of `karlin_rubin_ump` on `N(θ, 1)`. -/
theorem karlin_rubin_ump_gaussianLoc (θ₀ t γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    let φStar := statThresholdTest (measurable_id : Measurable (id : ℝ → ℝ)) t γ hγ₀ hγ₁
    let α := testSize (gaussianReal θ₀ 1) φStar
    (∀ θ, θ ≤ θ₀ → testSize (gaussianReal θ 1) φStar ≤ α) ∧
    (∀ θ₁, θ₀ ≤ θ₁ → ∀ φ : RandomizedTest ℝ,
      (∀ θ, θ ≤ θ₀ → testSize (gaussianReal θ 1) φ ≤ α) →
      testPower (gaussianReal θ₁ 1) φ ≤ testPower (gaussianReal θ₁ 1) φStar) := by
  have hgauss : ∀ θ : ℝ, volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal θ 1 x)) =
      gaussianReal θ 1 := fun θ ↦ by rw [gaussianReal_of_var_ne_zero θ one_ne_zero, gaussianPDF_def]
  simpa only [hgauss] using karlin_rubin_ump (measurable_id : Measurable (id : ℝ → ℝ))
    (fun θ ↦ measurable_gaussianPDFReal θ 1) (fun θ x ↦ gaussianPDFReal_nonneg θ 1 x)
    (fun θ ↦ integrable_gaussianPDFReal θ 1)
    (fun θ ↦ integral_gaussianPDFReal_eq_one θ one_ne_zero)
    hasMonotoneLikelihoodRatio_gaussianLoc θ₀ hγ₀ hγ₁ rfl
/-- Negative witness on `Bool` for `HasMonotoneLikelihoodRatio`. -/
theorem exists_not_hasMonotoneLikelihoodRatio_bool :
    ∃ (μ : Measure Bool) (T : Bool → ℝ) (f : Bool → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Measurable T ∧ ¬ HasMonotoneLikelihoodRatio μ T f :=
  ProbabilityTheory.exists_not_hasMonotoneLikelihoodRatio_bool

end Witnesses
end Statistics.Testing
end
end
