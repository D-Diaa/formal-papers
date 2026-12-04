module

public import PaperLib.Analysis.Interpolation.SteinWeiss
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.MeasureTheory.Function.SimpleFunc

import PaperLib.Analysis.Interpolation.StripLogPoisson
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Multilinear Complex Interpolation: Submodules and Quantized Estimate

This module provides the foundational layer for weighted multilinear complex interpolation with
change of measures for normed-space-valued multilinear operators, covering all positive exponents
`0 < p₀ j, p₁ j < ∞` and `0 < P₀, P₁ < ∞` (including the quasi-Banach target regime `0 < P < 1`):

1. `ℂ`-submodules of bounded measurable functions with finite-measure support or compact support
   (`MeasureTheory.boundedFiniteSupportSubmodule`, `MeasureTheory.boundedCompactSupportSubmodule`),
   their `MemLp` inclusions, and indicator closure.
2. The unweighted-left Stein–Weiss weight reduction (`MeasureTheory.steinWeissWeight_one_left`).
3. The Step 1 quantized simple-function multilinear complex interpolation inequality
   (`MeasureTheory.eLpNorm_multilinear_quantized_le`), proved without target-space duality by
   applying `Complex.enorm_rpow_le_strip_poisson_lintegral` (`0 < r < min P₀ P₁`) to a holomorphic
   quantized exponential sum, combining Jensen's inequality on the normalized boundary Poisson
   measures with Tonelli's theorem on a `σ`-finite support set, and applying Hölder's inequality in
   the target measure.
4. The Step 2 dominated-convergence and multilinear telescoping limit theorem
   (`MeasureTheory.eLpNorm_multilinear_le_of_approx_seq`), passing from any dominated a.e.
   approximating sequence in `W j` to the exact weighted `L^P(v)` bound without target-space
   completeness.

The full multilinear weighted interpolation theorems on `boundedFiniteSupportSubmodule` and
`boundedCompactSupportSubmodule`, the countable maximal extensions, and the non-vacuity and
sharpness witnesses are built directly on top of this module in
`PaperLib.Analysis.Interpolation.MultilinearWeightedSup`.

## Main declarations

- `MeasureTheory.boundedFiniteSupportSubmodule`,
  `MeasureTheory.boundedCompactSupportSubmodule`: `ℂ`-submodules of bounded measurable functions
  with finite-measure support or compact support, with `MemLp` inclusions and indicator closure.
- `MeasureTheory.steinWeissWeight_one_left`: reduction of the Stein–Weiss interpolated weight when
  the left endpoint is unweighted (`w₀ = 1`).
- `MeasureTheory.eLpNorm_multilinear_quantized_le`: Step 1 weighted multilinear complex
  interpolation inequality on finite disjoint quantized simple-function combinations with uniform
  piecewise weight bounds.
- `MeasureTheory.eLpNorm_multilinear_le_of_approx_seq`: Step 2 telescoping `L^{P₀}(v₀)` convergence
  and subsequence Fatou passage from an approximating sequence to the exact weighted bound.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace MeasureTheory

/-! ### 1. Bounded Finite-Measure-Supported and Compactly Supported Submodules -/

section Submodules

section BoundedFiniteSupport

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- The `ℂ`-submodule of measurable bounded functions `f : α → ℂ` supported inside a measurable set
of finite `μ`-measure. -/
def boundedFiniteSupportSubmodule : Submodule ℂ (α → ℂ) where
  carrier := {f : α → ℂ | AEStronglyMeasurable f μ ∧
    (∃ E : Set α, MeasurableSet E ∧ μ E < ⊤ ∧ ∀ x, x ∉ E → f x = 0) ∧
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C}
  zero_mem' := ⟨aestronglyMeasurable_zero, ⟨∅, MeasurableSet.empty, by simp, fun _ _ ↦ rfl⟩,
    0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨hfm, ⟨Ef, hEfm, hEffin, hEf⟩, Cf, hCf⟩ ⟨hgm, ⟨Eg, hEgm, hEgfin, hEg⟩, Cg, hCg⟩
    refine ⟨hfm.add hgm, ⟨Ef ∪ Eg, hEfm.union hEgm, ?_, fun x hx ↦ ?_⟩, Cf + Cg, fun x ↦ ?_⟩
    · exact (measure_union_le Ef Eg).trans_lt (ENNReal.add_lt_top.2 ⟨hEffin, hEgfin⟩)
    · rw [mem_union, not_or] at hx
      simp [hEf x hx.1, hEg x hx.2]
    · exact (norm_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))
  smul_mem' := by
    rintro c f ⟨hfm, ⟨Ef, hEfm, hEffin, hEf⟩, Cf, hCf⟩
    refine ⟨hfm.const_smul c, ⟨Ef, hEfm, hEffin, fun x hx ↦ by simp [hEf x hx]⟩,
      ‖c‖ * max Cf 0, fun x ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left ((hCf x).trans (le_max_left _ _)) (norm_nonneg c)

theorem carrier_boundedFiniteSupportSubmodule :
    (boundedFiniteSupportSubmodule μ : Set (α → ℂ)) =
      {f : α → ℂ | AEStronglyMeasurable f μ ∧
        (∃ E : Set α, MeasurableSet E ∧ μ E < ⊤ ∧ ∀ x, x ∉ E → f x = 0) ∧
        ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C} := by
  rfl

@[simp, grind =]
theorem mem_boundedFiniteSupportSubmodule_iff {f : α → ℂ} :
    f ∈ boundedFiniteSupportSubmodule μ ↔
      AEStronglyMeasurable f μ ∧
        (∃ E : Set α, MeasurableSet E ∧ μ E < ⊤ ∧ ∀ x, x ∉ E → f x = 0) ∧
        ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  rfl

/-- Indicator multiplication preserves membership in `boundedFiniteSupportSubmodule μ`. -/
theorem indicator_mem_boundedFiniteSupportSubmodule {μ : Measure α} {f : α → ℂ}
    (hf : f ∈ boundedFiniteSupportSubmodule μ) {S : Set α} (hS : MeasurableSet S) :
    S.indicator f ∈ boundedFiniteSupportSubmodule μ := by
  obtain ⟨hfm, ⟨E, hEm, hEfin, hE⟩, C, hC⟩ := hf
  refine ⟨hfm.indicator hS, ⟨E, hEm, hEfin, fun x hx ↦ by simp [hE x hx]⟩, max C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact (hC x).trans (le_max_left C 0)
  · rw [indicator_of_notMem hx, norm_zero]
    exact le_max_right C 0

/-- A simple function supported inside a measurable set of finite measure belongs to
`boundedFiniteSupportSubmodule μ`. -/
theorem SimpleFunc.mem_boundedFiniteSupportSubmodule_of_support {μ : Measure α}
    (s : SimpleFunc α ℂ) {E : Set α} (hEm : MeasurableSet E) (hEfin : μ E < ⊤)
    (hsupp : ∀ x, x ∉ E → s x = 0) :
    (s : α → ℂ) ∈ boundedFiniteSupportSubmodule μ := by
  refine ⟨s.aestronglyMeasurable, ⟨E, hEm, hEfin, hsupp⟩,
    ∑ c ∈ s.range, ‖c‖, fun x ↦ ?_⟩
  exact Finset.single_le_sum (f := fun c : ℂ ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _) (s.mem_range_self x)

/-- Every function in `boundedFiniteSupportSubmodule μ` belongs to `L^p(μ)` for all `p ∈ (0, ∞]`. -/
theorem memLp_of_mem_boundedFiniteSupportSubmodule {μ : Measure α} {f : α → ℂ}
    (hf : f ∈ boundedFiniteSupportSubmodule μ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp f p μ := by
  obtain ⟨hfm, ⟨E, hEm, hEfin, hE⟩, C, hC⟩ := hf
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  rw [memLp_iff]
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eLpNorm_exponent_top hfm]
    exact eLpNormEssSup_lt_top_of_ae_bound
      (Eventually.of_forall fun x ↦ (hC x).trans (le_max_left C 0))
  · have hle : eLpNorm f p μ ≤ eLpNorm (E.indicator fun _ ↦ (M : ℂ)) p μ :=
      eLpNorm_mono hfm fun x ↦ by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg hM]
          exact (hC x).trans (le_max_left C 0)
        · simp [hE x hx, indicator_of_notMem hx]
    refine hle.trans_lt ?_
    rw [eLpNorm_indicator_const hEm.nullMeasurableSet hp hptop]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 ENNReal.toReal_nonneg) hEfin.ne)

end BoundedFiniteSupport

section BoundedCompactSupport

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] (μ : Measure α)

/-- The `ℂ`-submodule `L_c^∞(α, μ)` of measurable bounded compactly supported functions
`f : α → ℂ`. -/
def boundedCompactSupportSubmodule : Submodule ℂ (α → ℂ) where
  carrier := {f : α → ℂ | AEStronglyMeasurable f μ ∧ HasCompactSupport f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C}
  zero_mem' := ⟨aestronglyMeasurable_zero, HasCompactSupport.zero, 0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨hfm, hfc, Cf, hCf⟩ ⟨hgm, hgc, Cg, hCg⟩
    exact ⟨hfm.add hgm, hfc.add hgc, Cf + Cg,
      fun x ↦ (norm_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩
  smul_mem' := by
    rintro c f ⟨hfm, hfc, Cf, hCf⟩
    refine ⟨hfm.const_smul c, hfc.smul_left, ‖c‖ * max Cf 0, fun x ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left ((hCf x).trans (le_max_left _ _)) (norm_nonneg c)

theorem carrier_boundedCompactSupportSubmodule :
    (boundedCompactSupportSubmodule μ : Set (α → ℂ)) =
      {f : α → ℂ | AEStronglyMeasurable f μ ∧ HasCompactSupport f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C} := by
  rfl

@[simp, grind =]
theorem mem_boundedCompactSupportSubmodule_iff {f : α → ℂ} :
    f ∈ boundedCompactSupportSubmodule μ ↔
      AEStronglyMeasurable f μ ∧ HasCompactSupport f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  rfl

/-- Indicator multiplication by any measurable set preserves `boundedCompactSupportSubmodule μ`. -/
theorem indicator_mem_boundedCompactSupportSubmodule {μ : Measure α} {f : α → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule μ) {S : Set α} (hS : MeasurableSet S) :
    S.indicator f ∈ boundedCompactSupportSubmodule μ := by
  obtain ⟨hfm, hfc, C, hC⟩ := hf
  refine ⟨hfm.indicator hS, hfc.mono fun x hx ↦ ?_, max C 0, fun x ↦ ?_⟩
  · rw [mem_support] at hx ⊢
    intro h0
    exact hx (by simp [h0])
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (hC x).trans (le_max_left C 0)
    · rw [indicator_of_notMem hx, norm_zero]
      exact le_max_right C 0

/-- On a Borel space with a locally finite measure, every compactly supported bounded measurable
function belongs to `boundedFiniteSupportSubmodule μ` via an open finite-measure superset of its
topological support. -/
theorem boundedCompactSupportSubmodule_le_boundedFiniteSupportSubmodule
    [OpensMeasurableSpace α] [IsLocallyFiniteMeasure μ] :
    boundedCompactSupportSubmodule μ ≤ boundedFiniteSupportSubmodule μ := by
  rintro f ⟨hfm, hfc, C, hC⟩
  obtain ⟨U, hsub, hUopen, hUfin⟩ := hfc.exists_open_superset_measure_lt_top μ
  refine ⟨hfm, ⟨U, hUopen.measurableSet, hUfin, fun x hx ↦ ?_⟩, C, hC⟩
  by_contra hne
  exact hx (hsub (subset_tsupport f hne))

/-- On a Borel space with a locally finite measure, every `f ∈ boundedCompactSupportSubmodule μ`
belongs to `L^p(μ)` for all `p ∈ (0, ∞]`. -/
theorem memLp_of_mem_boundedCompactSupportSubmodule
    [OpensMeasurableSpace α] [IsLocallyFiniteMeasure μ] {f : α → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule μ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp f p μ :=
  memLp_of_mem_boundedFiniteSupportSubmodule
    (boundedCompactSupportSubmodule_le_boundedFiniteSupportSubmodule μ hf) hp

end BoundedCompactSupport

end Submodules

/-! ### 2. Weighted `L^p` Identities and Holomorphic Quantized Exponential Sums -/

section CoreEstimates

/-- When the left endpoint weight is identically `1`, the Stein–Weiss interpolated weight recovers
`w` from `w ^ (p₁ / (θ * interpExponent p₀ p₁ θ))`. -/
@[simp]
theorem steinWeissWeight_one_left {α : Type*} {p₀ p₁ θ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hθ : θ ∈ Ioo 0 1) (w : α → ℝ≥0∞) :
    steinWeissWeight p₀ p₁ θ (fun _ ↦ 1) (fun x ↦ w x ^ (p₁ / (θ * interpExponent p₀ p₁ θ))) =
      w := by
  ext x
  have hp : 0 < interpExponent p₀ p₁ θ := interpExponent_pos hp₀ hp₁ (Ioo_subset_Icc_self hθ)
  rw [steinWeissWeight_def, ENNReal.one_rpow, one_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hexp : p₁ / (θ * interpExponent p₀ p₁ θ) * (θ / p₁ * interpExponent p₀ p₁ θ) = 1 := by
    have := hp.ne'; have := hp₁.ne'; have := hθ.1.ne'; field_simp
  rw [hexp, ENNReal.rpow_one]

lemma eLpNorm_withDensity_rpow {α B : Type*} [MeasurableSpace α] [NormedAddCommGroup B]
    {μ : Measure α} {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) {P : ℝ} (hP : 0 < P) {g : α → B}
    (hg : AEStronglyMeasurable g (μ.withDensity w)) :
    eLpNorm g (ENNReal.ofReal P) (μ.withDensity w) =
      (∫⁻ y, ‖g y‖ₑ ^ P * w y ∂μ) ^ (1 / P) ∧
    ∫⁻ y, ‖g y‖ₑ ^ P * w y ∂μ =
      eLpNorm g (ENNReal.ofReal P) (μ.withDensity w) ^ P := by
  have heq : eLpNorm g (ENNReal.ofReal P) (μ.withDensity w) =
      (∫⁻ y, ‖g y‖ₑ ^ P * w y ∂μ) ^ (1 / P) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top
        hg, ENNReal.toReal_ofReal hP.le,
      lintegral_withDensity_eq_lintegral_mul₀' hw_meas (hg.eNorm.pow_const P)]
    exact congrArg (· ^ (1 / P)) (lintegral_congr fun y ↦ mul_comm _ _)
  refine ⟨heq, ?_⟩
  rw [heq, ← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one]

lemma ae_withDensity_iff_of_pos_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ⊤)
    {Q : α → Prop} : (∀ᵐ x ∂μ.withDensity w, Q x) ↔ ∀ᵐ x ∂μ, Q x := by
  rw [ae_withDensity_iff' hw_meas]
  exact ⟨fun h ↦ by filter_upwards [h, hw_pos] with x hx hp using hx hp.1.ne',
    fun h ↦ by filter_upwards [h] with x hx _ using hx⟩

private lemma continuous_finset_sum_local {X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {ι : Type*} (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_local {X : Type*} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ennreal_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def complexSignExp (c : ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  if c = 0 then 0 else (c / (‖c‖ : ℂ)) * Complex.exp ((a : ℂ) + z * (b : ℂ))

private lemma complexSignExp_zero (a b : ℝ) (z : ℂ) : complexSignExp 0 a b z = 0 := by
  simp [complexSignExp]

private lemma differentiable_complexSignExp (c : ℂ) (a b : ℝ) :
    Differentiable ℂ (complexSignExp c a b) := by
  by_cases hc : c = 0
  · rw [show complexSignExp c a b = fun _ ↦ 0 by ext z; simp [complexSignExp, hc]]
    exact differentiable_const 0
  · rw [show complexSignExp c a b =
      fun z ↦ (c / (‖c‖ : ℂ)) * Complex.exp ((a : ℂ) + z * (b : ℂ)) by
        ext z; simp [complexSignExp, hc]]
    fun_prop

private lemma norm_complexSignExp {c : ℂ} (hc : c ≠ 0) (a b : ℝ) (z : ℂ) :
    ‖complexSignExp c a b z‖ = Real.exp (a + z.re * b) := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  simp only [complexSignExp, hc, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul, Complex.norm_exp, add_re, ofReal_re,
    mul_re, ofReal_im, mul_zero, sub_zero]

private lemma norm_complexSignExp_le_on_strip (c : ℂ) (a b : ℝ) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) :
    ‖complexSignExp c a b z‖ ≤ Real.exp (|a| + |b|) := by
  by_cases hc : c = 0
  · simp [complexSignExp, hc, (Real.exp_pos _).le]
  · rw [norm_complexSignExp hc]
    refine Real.exp_le_exp.2 ?_
    have hz01 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith [hz.1], hz.2⟩
    have hmul : |z.re| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right hz01 (abs_nonneg b)
    calc a + z.re * b ≤ |a + z.re * b| := le_abs_self _
      _ ≤ |a| + |z.re * b| := abs_add_le _ _
      _ = |a| + |z.re| * |b| := by rw [abs_mul]
      _ ≤ |a| + |b| := by linarith

private lemma complexSignExp_eval_of_pos {c : ℂ} (hc : c ≠ 0) {p₀ p₁ θ w₀ w₁ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Ioo 0 1) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    let p := interpExponent p₀ p₁ θ
    let w := (w₀ ^ ((1 - θ) / p₀) * w₁ ^ (θ / p₁)) ^ p
    let L := Real.log (‖c‖ ^ p * w)
    let a := (1 / p₀) * L - (1 / p₀) * Real.log w₀
    let b := (1 / p₁ - 1 / p₀) * L + (1 / p₀) * Real.log w₀ - (1 / p₁) * Real.log w₁
    complexSignExp c a b (θ : ℂ) = c ∧
    (∀ t : ℝ, ‖complexSignExp c a b ((t : ℂ) * I)‖ ^ p₀ * w₀ = ‖c‖ ^ p * w) ∧
    (∀ t : ℝ, ‖complexSignExp c a b (1 + (t : ℂ) * I)‖ ^ p₁ * w₁ = ‖c‖ ^ p * w) := by
  intro p w L a b
  have hp : 0 < p := interpExponent_pos hp₀ hp₁ (Ioo_subset_Icc_self hθ)
  have hcp : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hw_rpow : w ^ (1 / p) = w₀ ^ ((1 - θ) / p₀) * w₁ ^ (θ / p₁) := by
    dsimp only [w]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hw₀.le _) (Real.rpow_nonneg hw₁.le _)),
      mul_one_div_cancel hp.ne', Real.rpow_one]
  have hw_pos : 0 < w := Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos hw₀ _) (Real.rpow_pos_of_pos hw₁ _)) _
  have hlog_w : (1 / p) * Real.log w =
      ((1 - θ) / p₀) * Real.log w₀ + (θ / p₁) * Real.log w₁ := by
    have h := congrArg Real.log hw_rpow
    rwa [Real.log_rpow hw_pos, Real.log_mul (Real.rpow_pos_of_pos hw₀ _).ne'
      (Real.rpow_pos_of_pos hw₁ _).ne', Real.log_rpow hw₀, Real.log_rpow hw₁] at h
  refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hab : a + θ * b = Real.log ‖c‖ := by
      have h1 : a + θ * b = (1 / p) * L - (((1 - θ) / p₀) * Real.log w₀ + (θ / p₁) * Real.log w₁) :=
        by dsimp only [a, b, p]; rw [one_div (interpExponent ..), inv_interpExponent]; ring
      rw [h1, ← hlog_w]
      dsimp only [L]
      rw [Real.log_mul (Real.rpow_pos_of_pos hcp _).ne' hw_pos.ne', Real.log_rpow hcp,
        mul_add, ← mul_assoc, one_div_mul_cancel hp.ne', one_mul]
      ring
    simp only [complexSignExp, hc, ↓reduceIte]
    rw [show (a : ℂ) + (θ : ℂ) * (b : ℂ) = ((a + θ * b : ℝ) : ℂ) by push_cast; ring,
      hab, ← ofReal_exp, Real.exp_log hcp, div_mul_cancel₀ _ (ofReal_ne_zero.2 hcp.ne')]
  · rw [norm_complexSignExp hc, show (((t : ℂ) * I).re) = 0 by simp, zero_mul, add_zero,
      ← Real.exp_mul, show a * p₀ = L - Real.log w₀ by dsimp only [a]; field_simp,
      Real.exp_sub, Real.exp_log (mul_pos (Real.rpow_pos_of_pos hcp _) hw_pos),
      Real.exp_log hw₀, div_mul_cancel₀ _ hw₀.ne']
  · rw [norm_complexSignExp hc, show ((1 + (t : ℂ) * I).re) = 1 by simp, one_mul,
      ← Real.exp_mul, show (a + b) * p₁ = L - Real.log w₁ by dsimp only [a, b]; field_simp; ring,
      Real.exp_sub, Real.exp_log (mul_pos (Real.rpow_pos_of_pos hcp _) hw_pos),
      Real.exp_log hw₁, div_mul_cancel₀ _ hw₁.ne']

private lemma sigmaFinite_restrict_pos_of_lintegral_lt_top {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {h : β → ℝ≥0∞} (hh_meas : Measurable h) (hh_fin : ∫⁻ y, h y ∂ν < ⊤) :
    SigmaFinite (ν.restrict {y | 0 < h y}) := by
  let Y : Set β := {y | 0 < h y}
  have hY_meas : MeasurableSet Y := measurableSet_lt measurable_const hh_meas
  refine ⟨⟨{ set := fun n ↦ {y | (n + 1 : ℝ≥0∞)⁻¹ ≤ h y} ∪ Yᶜ
             set_mem := fun _ ↦ trivial
             finite := fun n ↦ by
               rw [Measure.restrict_apply ((measurableSet_le measurable_const hh_meas).union
                 hY_meas.compl), union_inter_distrib_right, compl_inter_self, union_empty,
                 inter_eq_self_of_subset_left fun y hy ↦
                   lt_of_lt_of_le (ENNReal.inv_pos.2 (by simp)) hy]
               exact (meas_ge_le_lintegral_div hh_meas.aemeasurable
                 (ENNReal.inv_ne_zero.2 (by simp)) (ENNReal.inv_ne_top.2 (by simp))).trans_lt
                 (ENNReal.div_lt_top hh_fin.ne (ENNReal.inv_ne_zero.2 (by simp)))
             spanning := iUnion_eq_univ_iff.2 fun y ↦ by
               by_cases hy : y ∈ Y
               · rcases eq_or_ne (h y) ⊤ with htop | hntop
                 · exact ⟨0, Or.inl (by simp [htop])⟩
                 · have hpos : 0 < (h y).toReal :=
                     ENNReal.toReal_pos (Set.mem_ofPred.1 hy).ne' hntop
                   obtain ⟨n, hn⟩ := exists_nat_gt (h y).toReal⁻¹
                   refine ⟨n, Or.inl ?_⟩
                   change (n + 1 : ℝ≥0∞)⁻¹ ≤ h y
                   rw [← ENNReal.ofReal_toReal hntop]
                   have hle : ((n + 1 : ℝ)⁻¹) ≤ (h y).toReal := by
                     rw [inv_le_comm₀ (by positivity) hpos]; exact hn.le.trans (by linarith)
                   calc (n + 1 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
                         rw [ENNReal.ofReal_inv_of_pos (by positivity),
                           ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
                           ENNReal.ofReal_natCast, ENNReal.ofReal_one]
                     _ ≤ ENNReal.ofReal (h y).toReal := ENNReal.ofReal_le_ofReal hle
               · exact ⟨0, Or.inr hy⟩ }⟩⟩

/-- Jensen + Tonelli boundary bound for finite vector-valued linear combinations against a
normalized nonnegative kernel `K : ℝ → ℝ` (`∫ K = 1`), without requiring `SFinite ν`. -/
private lemma lintegral_rpow_poisson_le {β B : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {ν : Measure β}
    {ι : Type*} (F : Finset ι) (ψ : ι → ℝ → ℂ) (g : ι → β → B)
    (hψ : ∀ i ∈ F, Continuous (ψ i)) (hg : ∀ i ∈ F, AEStronglyMeasurable (g i) ν)
    {K : ℝ → ℝ} (hK_nn : ∀ t, 0 ≤ K t) (hK_int : Integrable K volume) (hK_mass : ∫ t, K t = 1)
    {v : β → ℝ≥0∞} (hv_meas : AEMeasurable v ν) (hv_pos : ∀ᵐ y ∂ν, 0 < v y ∧ v y < ⊤)
    {r P : ℝ} (hr : 0 < r) (hrP : r < P)
    (hg_fin : ∀ i ∈ F, ∫⁻ y, ‖g i y‖ₑ ^ P * v y ∂ν < ⊤)
    {C : ℝ≥0∞} (hC : ∀ t : ℝ, ∫⁻ y, ‖∑ i ∈ F, ψ i t • g i y‖ₑ ^ P * v y ∂ν ≤ C) :
    AEMeasurable (fun y ↦
      (∫⁻ t : ℝ, ‖∑ i ∈ F, ψ i t • g i y‖ₑ ^ r * ENNReal.ofReal (K t)) ^ (P / r) * v y) ν ∧
    ∫⁻ y, (∫⁻ t : ℝ, ‖∑ i ∈ F, ψ i t • g i y‖ₑ ^ r * ENNReal.ofReal (K t)) ^ (P / r) * v y ∂ν ≤
      C := by
  classical
  have hP : 0 < P := hr.trans hrP
  let g' : ι → β → B := fun i ↦ if hi : i ∈ F then (hg i hi).mk (g i) else 0
  have hg'_sm (i : ι) : StronglyMeasurable (g' i) := by
    by_cases hi : i ∈ F <;> simp only [g', hi, ↓reduceDIte]
    · exact (hg i hi).stronglyMeasurable_mk
    · exact stronglyMeasurable_zero
  have hg'_ae : ∀ᵐ y ∂ν, ∀ i ∈ F, g i y = g' i y := by
    rw [eventually_all_finset F]
    exact fun i hi ↦ (hg i hi).ae_eq_mk.mono fun y hy ↦ by simp [g', hi, hy]
  let v' : β → ℝ≥0∞ := hv_meas.mk v
  have hv'_meas : Measurable v' := hv_meas.measurable_mk
  have hv'_ae : v =ᵐ[ν] v' := hv_meas.ae_eq_mk
  let h : β → ℝ≥0∞ := fun y ↦ (∑ i ∈ F, ‖g' i y‖ₑ ^ P) * v' y
  have hh_meas : Measurable h :=
    (Finset.measurable_sum F fun i _ ↦ (hg'_sm i).eNorm.pow_const P).mul hv'_meas
  have hh_fin : ∫⁻ y, h y ∂ν < ⊤ := by
    have heq : h =ᵐ[ν] fun y ↦ ∑ i ∈ F, ‖g i y‖ₑ ^ P * v y := by
      filter_upwards [hg'_ae, hv'_ae] with y hy hvy
      simp only [h, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hy i hi, hvy]
    rw [lintegral_congr_ae heq, lintegral_finsetSum' F (f := fun i y ↦ ‖g i y‖ₑ ^ P * v y)
      fun i hi ↦ ((hg i hi).eNorm.pow_const P).mul hv_meas]
    exact ENNReal.sum_lt_top.2 hg_fin
  let Y : Set β := {y | 0 < h y}
  have hY_meas : MeasurableSet Y := measurableSet_lt measurable_const hh_meas
  have hY_sigma : SigmaFinite (ν.restrict Y) :=
    sigmaFinite_restrict_pos_of_lintegral_lt_top hh_meas hh_fin
  let K' : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (K t)
  have hK'_meas : AEMeasurable K' volume := hK_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let K'' : ℝ → ℝ≥0∞ := hK'_meas.mk K'
  have hK''_meas : Measurable K'' := hK'_meas.measurable_mk
  have hK''_eq : K' =ᵐ[volume] K'' := hK'_meas.ae_eq_mk
  let H : β × ℝ → B := ∑ i ∈ F, fun p ↦ (if i ∈ F then ψ i p.2 else 0) • g' i p.1
  have hH_apply (y : β) (t : ℝ) : H (y, t) = ∑ i ∈ F, (if i ∈ F then ψ i t else 0) • g' i y := by
    simp [H, Finset.sum_apply]
  have hH_sm : StronglyMeasurable H := Finset.stronglyMeasurable_sum F fun i hi ↦ by
    simp only [hi, ↓reduceIte]
    exact ((hψ i hi).stronglyMeasurable.comp_measurable measurable_snd).smul
      ((hg'_sm i).comp_measurable measurable_fst)
  let Ir : β → ℝ≥0∞ := fun y ↦ ∫⁻ t : ℝ, ‖H (y, t)‖ₑ ^ r * K'' t
  have hIr_meas : Measurable Ir :=
    ((hH_sm.eNorm.pow_const r).mul (hK''_meas.comp measurable_snd)).lintegral_prod_right'
  have hIr_ae : (fun y ↦ (∫⁻ t : ℝ, ‖∑ i ∈ F, ψ i t • g i y‖ₑ ^ r * K' t) ^ (P / r) * v y)
      =ᵐ[ν] fun y ↦ Y.indicator (fun y ↦ Ir y ^ (P / r) * v' y) y := by
    filter_upwards [hg'_ae, hv'_ae, hv_pos] with y hy hvy hvp
    have hsum_eq (t : ℝ) : (∑ i ∈ F, ψ i t • g i y) = H (y, t) := by
      rw [hH_apply]; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, hy i hi]
    rw [lintegral_congr_ae (hK''_eq.mono fun t ht ↦ by rw [hsum_eq t, ht]), hvy]
    by_cases hyY : y ∈ Y
    · rw [indicator_of_mem hyY]
    · rw [indicator_of_notMem hyY]
      have hsum0 : ∑ i ∈ F, ‖g' i y‖ₑ ^ P = 0 :=
        (mul_eq_zero.1 (le_antisymm (not_lt.1 hyY) zero_le)).resolve_right (hvy ▸ hvp.1.ne')
      have hg0 (i : ι) (hi : i ∈ F) : g' i y = 0 := by
        have h0 : ‖g' i y‖ₑ ^ P = 0 :=
          le_antisymm ((Finset.single_le_sum (fun _ _ ↦ zero_le) hi).trans hsum0.le) zero_le
        exact eNorm_eq_zero.1 (((ENNReal.rpow_eq_zero_iff.1 h0).resolve_right
          fun hc ↦ not_lt_of_gt hP hc.2).1)
      have hH0 (t : ℝ) : H (y, t) = 0 := by
        rw [hH_apply]; exact Finset.sum_eq_zero fun i hi ↦ by simp [hi, hg0 i hi]
      have hIr0 : Ir y = 0 := by simp [Ir, hH0, ENNReal.zero_rpow_of_pos hr]
      change Ir y ^ (P / r) * v' y = 0
      rw [hIr0, ENNReal.zero_rpow_of_pos (div_pos hP hr), zero_mul]
  refine ⟨((hIr_meas.pow_const _).mul hv'_meas).indicator hY_meas |>.aemeasurable.congr
      hIr_ae.symm, ?_⟩
  rw [lintegral_congr_ae hIr_ae, lintegral_indicator hY_meas]
  let πK : Measure ℝ := volume.withDensity K'
  have hπK_mass : πK univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn), hK_mass,
      ENNReal.ofReal_one]
  let q : ℝ := P / r
  have hq : 1 < q := (one_lt_div hr).2 hrP
  have hq_conj : q.HolderConjugate (q / (q - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    have : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
    have : q ≠ 0 := (zero_lt_one.trans hq).ne'
    field_simp; ring
  have hjensen (y : β) : Ir y ^ q ≤ ∫⁻ t : ℝ, ‖H (y, t)‖ₑ ^ P * K'' t := by
    have hcont_y : Continuous fun t : ℝ ↦ H (y, t) := by
      simp_rw [hH_apply]
      exact continuous_finset_sum_local F fun i hi ↦ by
        simp only [hi, ↓reduceIte]; exact (hψ i hi).smul continuous_const
    have hm_r : Measurable fun t : ℝ ↦ ‖H (y, t)‖ₑ ^ r :=
      hcont_y.stronglyMeasurable.eNorm.pow_const r
    have hIr_eq : Ir y = ∫⁻ t : ℝ, ‖H (y, t)‖ₑ ^ r ∂πK := by
      rw [lintegral_withDensity_eq_lintegral_mul₀' hK'_meas hm_r.aemeasurable]
      exact lintegral_congr_ae (hK''_eq.mono fun t ht ↦ by simp [ht, mul_comm])
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq πK hq_conj
      (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) hm_r.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hπK_mass, mul_one]
      at hholder
    rw [← hIr_eq] at hholder
    have hrpow := ENNReal.rpow_le_rpow hholder (zero_lt_one.trans hq).le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hq).ne', ENNReal.rpow_one]
      at hrpow
    refine hrpow.trans_eq ?_
    rw [lintegral_withDensity_eq_lintegral_mul₀' hK'_meas (hm_r.pow_const q).aemeasurable]
    exact lintegral_congr_ae (hK''_eq.mono fun t ht ↦ by
      simp only [Pi.mul_apply]
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ P hr.ne', ht, mul_comm])
  calc ∫⁻ y in Y, Ir y ^ q * v' y ∂ν
      ≤ ∫⁻ y in Y, (∫⁻ t : ℝ, ‖H (y, t)‖ₑ ^ P * K'' t * v' y) ∂ν :=
        lintegral_mono fun y ↦ by
          have hm : Measurable fun t : ℝ ↦ ‖H (y, t)‖ₑ ^ P * K'' t :=
            ((hH_sm.comp_measurable measurable_prodMk_left).eNorm.pow_const P).mul hK''_meas
          rw [lintegral_mul_const (v' y) hm]
          gcongr; exact hjensen y
    _ = ∫⁻ t : ℝ, (∫⁻ y in Y, ‖H (y, t)‖ₑ ^ P * v' y ∂ν) * K'' t := by
        rw [lintegral_lintegral_swap (((hH_sm.eNorm.pow_const P).mul
          (hK''_meas.comp measurable_snd)).mul (hv'_meas.comp measurable_fst)).aemeasurable]
        refine lintegral_congr fun t ↦ ?_
        have hm : Measurable fun y : β ↦ ‖H (y, t)‖ₑ ^ P * v' y :=
          ((hH_sm.comp_measurable measurable_prodMk_right).eNorm.pow_const P).mul hv'_meas
        rw [← lintegral_mul_const (K'' t) hm]
        exact lintegral_congr fun y ↦ by ring
    _ ≤ ∫⁻ t : ℝ, C * K' t := lintegral_mono_ae (hK''_eq.mono fun t ht ↦ by
        rw [← ht]
        have hle_t : (∫⁻ y in Y, ‖H (y, t)‖ₑ ^ P * v' y ∂ν) ≤ C := by
          refine (setLIntegral_le_lintegral Y _).trans ?_
          have heq_t : (fun y ↦ ‖H (y, t)‖ₑ ^ P * v' y) =ᵐ[ν]
              fun y ↦ ‖∑ i ∈ F, ψ i t • g i y‖ₑ ^ P * v y := by
            filter_upwards [hg'_ae, hv'_ae] with y hy hvy
            have hs : H (y, t) = ∑ i ∈ F, ψ i t • g i y := by
              rw [hH_apply]; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, hy i hi]
            rw [hs, hvy]
          rw [lintegral_congr_ae heq_t]
          exact hC t
        gcongr)
    _ = C := by
        rw [lintegral_const_mul'' C hK'_meas,
          ← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn), hK_mass,
          ENNReal.ofReal_one, mul_one]

private lemma eLpNorm_disjoint_indicator_sum_le {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {W : Submodule ℂ (α → ℂ)} {S : Finset κ} {A : κ → Set α}
    {hA_meas : ∀ k ∈ S, MeasurableSet (A k)}
    (hA_fin : ∀ k ∈ S, μ (A k) < ⊤) (hA_disj : (S : Set κ).PairwiseDisjoint A)
    {hA_memW : ∀ k ∈ S, (A k).indicator (1 : α → ℂ) ∈ W}
    {pe : ℝ} (hpe : 0 < pe) {we : α → ℝ≥0∞} (hwe_meas : AEMeasurable we μ)
    {ue : κ → ℝ} (hue_le : ∀ k ∈ S, ∀ x ∈ A k, we x ≤ ENNReal.ofReal (ue k))
    {a : κ → ℂ} {q : κ → ℝ}
    (hbound : ∀ k ∈ S, ‖a k‖ ^ pe * ue k ≤ q k) :
    let gW : W := ∑ k ∈ S.attach, a k.1 • (⟨(A k.1).indicator 1, hA_memW k.1 k.2⟩ : W)
    let Q : ℝ≥0∞ := ∑ k ∈ S, ENNReal.ofReal (q k) * μ (A k)
    MemLp (gW : α → ℂ) (ENNReal.ofReal pe) (μ.withDensity we) ∧
    eLpNorm (gW : α → ℂ) (ENNReal.ofReal pe) (μ.withDensity we) ≤ Q ^ (1 / pe) := by
  classical
  intro gW Q
  have hg_val (x : α) :
      (gW : α → ℂ) x = ∑ k ∈ S.attach, (A k.1).indicator (fun _ ↦ a k.1) x := by
    dsimp only [gW]; rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SetLike.val_smul, Pi.smul_apply]; by_cases hx : x ∈ A k.1 <;> simp [hx]
  have hm : AEStronglyMeasurable (gW : α → ℂ) (μ.withDensity we) := by
    rw [show (gW : α → ℂ) = fun x ↦ ∑ k ∈ S.attach, (A k.1).indicator (fun _ ↦ a k.1) x from
      funext hg_val]
    exact (Finset.measurable_sum _ fun k _ ↦
      measurable_const.indicator (hA_meas k.1 k.2)).aestronglyMeasurable
  have hpt (x : α) : ‖(gW : α → ℂ) x‖ₑ ^ pe * we x ≤
      ∑ k ∈ S.attach, (A k.1).indicator (fun _ ↦ ENNReal.ofReal (q k.1)) x := by
    rw [hg_val x]
    by_cases hex : ∃ k ∈ S.attach, x ∈ A k.1
    · obtain ⟨k, hk, hxk⟩ := hex
      have hdisj_other : ∀ k' ∈ S.attach, k' ≠ k → x ∉ A k'.1 := fun k' _ hne hx' ↦
        (hA_disj k'.2 k.2 (Subtype.coe_ne_coe.2 hne)).le_bot ⟨hx', hxk⟩
      rw [Finset.sum_eq_single k (fun k' hk' hne ↦ indicator_of_notMem (hdisj_other k' hk' hne) _)
          (fun hnot ↦ absurd hk hnot),
        Finset.sum_eq_single k (fun k' hk' hne ↦ indicator_of_notMem (hdisj_other k' hk' hne) _)
          (fun hnot ↦ absurd hk hnot),
        indicator_of_mem hxk, indicator_of_mem hxk]
      by_cases ha0 : a k.1 = 0
      · simp [ha0, ENNReal.zero_rpow_of_pos hpe]
      · calc ‖a k.1‖ₑ ^ pe * we x
            ≤ ENNReal.ofReal (‖a k.1‖ ^ pe) * ENNReal.ofReal (ue k.1) := by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpe.le]
              have hle := hue_le k.1 k.2 x hxk; gcongr
          _ = ENNReal.ofReal (‖a k.1‖ ^ pe * ue k.1) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
          _ ≤ ENNReal.ofReal (q k.1) := ENNReal.ofReal_le_ofReal (hbound k.1 k.2)
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hex k hk) _]
      simp [ENNReal.zero_rpow_of_pos hpe]
  have hlint : ∫⁻ x, ‖(gW : α → ℂ) x‖ₑ ^ pe * we x ∂μ ≤ Q := by
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hA_meas k.1 k.2)]
    simp_rw [lintegral_indicator (hA_meas _ (Subtype.prop _)), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact Finset.sum_attach S fun k ↦ ENNReal.ofReal (q k) * μ (A k)
  have hQ_fin : Q < ⊤ := ENNReal.sum_lt_top.2 fun k hk ↦
    ENNReal.mul_lt_top ENNReal.coe_lt_top (hA_fin k hk)
  have hbd : eLpNorm (gW : α → ℂ) (ENNReal.ofReal pe) (μ.withDensity we) ≤ Q ^ (1 / pe) := by
    rw [(eLpNorm_withDensity_rpow hwe_meas hpe hm).1]
    exact ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hpe.le)
  exact ⟨memLp_iff.2 (hbd.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hpe.le)
    hQ_fin.ne)), hbd⟩

private lemma strip_poisson_holder_le {β B : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {ν : Measure β}
    {P₀ P₁ θ r : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1)
    (hr : 0 < r) (hrP₀ : r < P₀) (hrP₁ : r < P₁)
    {v₀ v₁ : β → ℝ≥0∞} (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    {ι : Type*} (F : Finset ι) (ψ : ι → ℂ → ℂ) (g : ι → β → B)
    (hψ_diff : ∀ i ∈ F, Differentiable ℂ (ψ i)) (hg_meas : ∀ i ∈ F, AEStronglyMeasurable (g i) ν)
    (hψ_strip : ∀ i ∈ F, ∃ C : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖ψ i z‖ ≤ C)
    (hg_fin₀ : ∀ i ∈ F, ∫⁻ y, ‖g i y‖ₑ ^ P₀ * v₀ y ∂ν < ⊤)
    (hg_fin₁ : ∀ i ∈ F, ∫⁻ y, ‖g i y‖ₑ ^ P₁ * v₁ y ∂ν < ⊤)
    {X₀ X₁ : ℝ≥0∞}
    (hL₀ : ∀ t : ℝ, ∫⁻ y, ‖∑ i ∈ F, ψ i ((t : ℂ) * I) • g i y‖ₑ ^ P₀ * v₀ y ∂ν ≤ X₀ ^ P₀)
    (hL₁ : ∀ t : ℝ, ∫⁻ y, ‖∑ i ∈ F, ψ i (1 + (t : ℂ) * I) • g i y‖ₑ ^ P₁ * v₁ y ∂ν ≤ X₁ ^ P₁) :
    let P := interpExponent P₀ P₁ θ
    let v := steinWeissWeight P₀ P₁ θ v₀ v₁
    ∫⁻ y, ‖∑ i ∈ F, ψ i (θ : ℂ) • g i y‖ₑ ^ P * v y ∂ν ≤ (X₀ ^ (1 - θ) * X₁ ^ θ) ^ P := by
  intro P v
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hP : 0 < P := interpExponent_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  let G (z : ℂ) (y : β) : B := ∑ i ∈ F, ψ i z • g i y
  have hG_dc (y : β) : DiffContOnCl ℂ (fun z ↦ G z y) (verticalStrip 0 1) :=
    (Differentiable.fun_sum fun i hi ↦ (hψ_diff i hi).smul (differentiable_const _)).diffContOnCl
  have hG_bdd (y : β) : Bornology.IsBounded ((fun z ↦ G z y) '' verticalClosedStrip 0 1) := by
    choose C hC using fun i : {i // i ∈ F} ↦ hψ_strip i.1 i.2
    refine isBounded_iff_forall_norm_le.2 ⟨∑ i ∈ F.attach, max (C i) 0 * ‖g i.1 y‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [G]
    rw [← Finset.sum_attach F fun i ↦ ψ i z • g i y]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hC i z hz).trans (le_max_left _ _)) (norm_nonneg _)
  let K₀ : ℝ → ℝ := fun t ↦ stripPoissonKernel₀ θ t / (1 - θ)
  let K₁ : ℝ → ℝ := fun t ↦ stripPoissonKernel₁ θ t / θ
  have hP_bd₀ := lintegral_rpow_poisson_le F (fun i t ↦ ψ i ((t : ℂ) * I)) g
    (fun i hi ↦ (hψ_diff i hi).continuous.comp (by fun_prop)) hg_meas
    (fun t ↦ div_nonneg (stripPoissonKernel₀_pos hθ t).le h1θ.le)
    ((integrable_stripPoissonKernel₀ hθ).div_const (1 - θ))
    (by rw [integral_div, integral_stripPoissonKernel₀ hθ, div_self h1θ.ne'])
    hv₀_meas hv₀_pos hr hrP₀ hg_fin₀ hL₀
  have hP_bd₁ := lintegral_rpow_poisson_le F (fun i t ↦ ψ i (1 + (t : ℂ) * I)) g
    (fun i hi ↦ (hψ_diff i hi).continuous.comp (by fun_prop)) hg_meas
    (fun t ↦ div_nonneg (stripPoissonKernel₁_pos hθ t).le hθ.1.le)
    ((integrable_stripPoissonKernel₁ hθ).div_const θ)
    (by rw [integral_div, integral_stripPoissonKernel₁ hθ, div_self hθ.1.ne'])
    hv₁_meas hv₁_pos hr hrP₁ hg_fin₁ hL₁
  let q₀_w : ℝ := (1 - θ) * P / P₀
  let q₁_w : ℝ := θ * P / P₁
  have hq₀_nn : 0 ≤ q₀_w := div_nonneg (mul_nonneg h1θ.le hP.le) hP₀.le
  have hq₁_nn : 0 ≤ q₁_w := div_nonneg (mul_nonneg hθ.1.le hP.le) hP₁.le
  have hq_sum : q₀_w + q₁_w = 1 := by
    calc q₀_w + q₁_w = ((1 - θ) / P₀ + θ / P₁) * P := by dsimp only [q₀_w, q₁_w]; ring
      _ = P⁻¹ * P := by rw [← inv_interpExponent P₀ P₁ θ]
      _ = 1 := inv_mul_cancel₀ hP.ne'
  let Φ₀ : β → ℝ≥0∞ := fun y ↦
    (∫⁻ t : ℝ, ‖G ((t : ℂ) * I) y‖ₑ ^ r * ENNReal.ofReal (K₀ t)) ^ (P₀ / r) * v₀ y
  let Φ₁ : β → ℝ≥0∞ := fun y ↦
    (∫⁻ t : ℝ, ‖G (1 + (t : ℂ) * I) y‖ₑ ^ r * ENNReal.ofReal (K₁ t)) ^ (P₁ / r) * v₁ y
  have hpt_y (y : β) : ‖G (θ : ℂ) y‖ₑ ^ P * v y ≤ Φ₀ y ^ q₀_w * Φ₁ y ^ q₁_w := by
    have hsp := enorm_rpow_le_strip_poisson_lintegral (hG_dc y) (hG_bdd y) hθ hr hP
    have hv_eq : v y = v₀ y ^ q₀_w * v₁ y ^ q₁_w := by
      dsimp only [v, q₀_w, q₁_w]
      rw [steinWeissWeight_def, ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, div_mul_eq_mul_div (1 - θ), div_mul_eq_mul_div θ]
    calc ‖G (θ : ℂ) y‖ₑ ^ P * v y
        ≤ ((∫⁻ t : ℝ, ‖G ((t : ℂ) * I) y‖ₑ ^ r * ENNReal.ofReal (K₀ t)) ^ ((1 - θ) * P / r) *
            (∫⁻ t : ℝ, ‖G (1 + (t : ℂ) * I) y‖ₑ ^ r * ENNReal.ofReal (K₁ t)) ^ (θ * P / r)) *
            (v₀ y ^ q₀_w * v₁ y ^ q₁_w) := by rw [← hv_eq]; dsimp only [K₀, K₁]; gcongr
      _ = Φ₀ y ^ q₀_w * Φ₁ y ^ q₁_w := by
          dsimp only [Φ₀, Φ₁]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀_nn, ENNReal.mul_rpow_of_nonneg _ _ hq₁_nn,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show P₀ / r * q₀_w = (1 - θ) * P / r by
              dsimp only [q₀_w]; have := hP₀.ne'; have := hr.ne'; field_simp,
            show P₁ / r * q₁_w = θ * P / r by
              dsimp only [q₁_w]; have := hP₁.ne'; have := hr.ne'; field_simp]
          ring
  calc ∫⁻ y, ‖G (θ : ℂ) y‖ₑ ^ P * v y ∂ν
      ≤ ∫⁻ y, Φ₀ y ^ q₀_w * Φ₁ y ^ q₁_w ∂ν := lintegral_mono hpt_y
    _ ≤ (∫⁻ y, Φ₀ y ∂ν) ^ q₀_w * (∫⁻ y, Φ₁ y ∂ν) ^ q₁_w :=
        ENNReal.lintegral_mul_norm_pow_le hP_bd₀.1 hP_bd₁.1 hq₀_nn hq₁_nn hq_sum
    _ ≤ (X₀ ^ P₀) ^ q₀_w * (X₁ ^ P₁) ^ q₁_w :=
        mul_le_mul' (ENNReal.rpow_le_rpow hP_bd₀.2 hq₀_nn) (ENNReal.rpow_le_rpow hP_bd₁.2 hq₁_nn)
    _ = (X₀ ^ (1 - θ) * X₁ ^ θ) ^ P := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show P₀ * q₀_w = (1 - θ) * P from mul_div_cancel₀ _ hP₀.ne',
          show P₁ * q₁_w = θ * P from mul_div_cancel₀ _ hP₁.ne']

/-- **Step 1: Quantized simple-function multilinear Stein–Weiss estimate.**
Interpolates a `B`-valued `m`-linear operator `T` on finite disjoint combinations of indicator
functions whose pieces admit uniform upper bounds `w₀ j x ≤ u₀ j k` and `w₁ j x ≤ u₁ j k`. -/
theorem eLpNorm_multilinear_quantized_le
    {m : ℕ} {α : Type*} {mα : MeasurableSpace α} {β B : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {μ : Fin m → Measure α} {ν : Measure β} {W : Fin m → Submodule ℂ (α → ℂ)}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ W j) (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    (hT_meas : ∀ g : ∀ j, W j, AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₀) (ν.withDensity v₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (hbound₁ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₁) (ν.withDensity v₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity (w₁ j)))
    {κ : Fin m → Type*} (S : ∀ j, Finset (κ j))
    (A : ∀ j, κ j → Set α) (c : ∀ j, κ j → ℂ) (u₀ u₁ : ∀ j, κ j → ℝ)
    (hA_meas : ∀ j k, k ∈ S j → MeasurableSet (A j k))
    (hA_fin : ∀ j k, k ∈ S j → (μ j) (A j k) < ⊤)
    (hA_disj : ∀ j, (S j : Set (κ j)).PairwiseDisjoint (A j))
    (hu₀_pos : ∀ j k, k ∈ S j → 0 < u₀ j k) (hu₁_pos : ∀ j k, k ∈ S j → 0 < u₁ j k)
    (hu₀_le : ∀ j k, k ∈ S j → ∀ x ∈ A j k, w₀ j x ≤ ENNReal.ofReal (u₀ j k))
    (hu₁_le : ∀ j k, k ∈ S j → ∀ x ∈ A j k, w₁ j x ≤ ENNReal.ofReal (u₁ j k))
    (hA_memW : ∀ j k, k ∈ S j → (A j k).indicator (1 : α → ℂ) ∈ W j)
    (hw₀_meas : ∀ j, AEMeasurable (w₀ j) (μ j)) (hw₁_meas : ∀ j, AEMeasurable (w₁ j) (μ j)) :
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    let v : β → ℝ≥0∞ := steinWeissWeight P₀ P₁ θ v₀ v₁
    let uθ (j : Fin m) (k : κ j) : ℝ := (u₀ j k ^ ((1 - θ) / p₀ j) * u₁ j k ^ (θ / p₁ j)) ^ p j
    let sW : ∀ j : Fin m, W j := fun j ↦
      ∑ k ∈ (S j).attach, c j k.1 • (⟨(A j k.1).indicator 1, hA_memW j k.1 k.2⟩ : W j)
    eLpNorm (T sW) (ENNReal.ofReal P) (ν.withDensity v) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m,
          (∑ k ∈ S j, ENNReal.ofReal (‖c j k‖ ^ p j * uθ j k) * (μ j) (A j k)) ^ (1 / p j) := by
  classical
  intro p P v uθ sW
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hP : 0 < P := interpExponent_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hp : ∀ j, 0 < p j := fun j ↦ interpExponent_pos (hp₀ j) (hp₁ j) (Ioo_subset_Icc_self hθ)
  have hv_meas : AEMeasurable v ν := aemeasurable_steinWeissWeight hv₀_meas hv₁_meas
  let indW (j : Fin m) (k : {k // k ∈ S j}) : W j := ⟨(A j k.1).indicator 1, hA_memW j k.1 k.2⟩
  let a (j : Fin m) (k : κ j) : ℝ :=
    (1 / p₀ j) * Real.log (‖c j k‖ ^ p j * uθ j k) - (1 / p₀ j) * Real.log (u₀ j k)
  let b (j : Fin m) (k : κ j) : ℝ :=
    (1 / p₁ j - 1 / p₀ j) * Real.log (‖c j k‖ ^ p j * uθ j k) +
      (1 / p₀ j) * Real.log (u₀ j k) - (1 / p₁ j) * Real.log (u₁ j k)
  let φ (j : Fin m) (k : κ j) (z : ℂ) : ℂ := complexSignExp (c j k) (a j k) (b j k) z
  let FW (z : ℂ) : ∀ j : Fin m, W j := fun j ↦ ∑ k ∈ (S j).attach, φ j k.1 z • indW j k
  have hFW_θ : FW (θ : ℂ) = sW := funext fun j ↦ Finset.sum_congr rfl fun k _ ↦ congrArg (· • _) <|
    if hc0 : c j k.1 = 0 then by simp [φ, hc0, complexSignExp_zero]
    else (complexSignExp_eval_of_pos hc0 (hp₀ j) (hp₁ j) hθ
      (hu₀_pos j k.1 k.2) (hu₁_pos j k.1 k.2)).1
  let F_idx := Fintype.piFinset fun j ↦ (S j).attach
  have hT_exp (z : ℂ) : T (FW z) =
      ∑ idx ∈ F_idx, (∏ j : Fin m, φ j (idx j).1 z) • T (fun j ↦ indW j (idx j)) := by
    dsimp only [FW, F_idx]; rw [T.map_sum_finset]
    exact Finset.sum_congr rfl fun idx _ ↦ by
      simpa using T.map_smul_univ (fun j ↦ φ j (idx j).1 z) (fun j ↦ indW j (idx j))
  let Q (j : Fin m) : ℝ≥0∞ := ∑ k ∈ S j, ENNReal.ofReal (‖c j k‖ ^ p j * uθ j k) * (μ j) (A j k)
  have hQ_fin (j : Fin m) : Q j < ⊤ :=
    ENNReal.sum_lt_top.2 fun k hk ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top (hA_fin j k hk)
  let X₀ : ℝ≥0∞ := ENNReal.ofReal M₀ * ∏ j : Fin m, Q j ^ (1 / p₀ j)
  let X₁ : ℝ≥0∞ := ENNReal.ofReal M₁ * ∏ j : Fin m, Q j ^ (1 / p₁ j)
  have hL_bd (t : ℝ) :
      (∫⁻ y, ‖T (FW ((t : ℂ) * I)) y‖ₑ ^ P₀ * v₀ y ∂ν ≤ X₀ ^ P₀) ∧
      (∫⁻ y, ‖T (FW (1 + (t : ℂ) * I)) y‖ₑ ^ P₁ * v₁ y ∂ν ≤ X₁ ^ P₁) := by
    have h0 (j : Fin m) := eLpNorm_disjoint_indicator_sum_le (hA_meas := hA_meas j) (hA_fin j)
      (hA_disj j) (hA_memW := hA_memW j) (hp₀ j) (hw₀_meas j) (hu₀_le j)
      (a := fun k ↦ φ j k ((t : ℂ) * I)) (q := fun k ↦ ‖c j k‖ ^ p j * uθ j k) fun k hk ↦ by
        by_cases hc0 : c j k = 0
        · simp [φ, hc0, complexSignExp_zero, Real.zero_rpow (hp₀ j).ne', Real.zero_rpow (hp j).ne']
        · exact (complexSignExp_eval_of_pos hc0 (hp₀ j) (hp₁ j) hθ
            (hu₀_pos j k hk) (hu₁_pos j k hk)).2.1 t |>.le
    have h1 (j : Fin m) := eLpNorm_disjoint_indicator_sum_le (hA_meas := hA_meas j) (hA_fin j)
      (hA_disj j) (hA_memW := hA_memW j) (hp₁ j) (hw₁_meas j) (hu₁_le j)
      (a := fun k ↦ φ j k (1 + (t : ℂ) * I)) (q := fun k ↦ ‖c j k‖ ^ p j * uθ j k) fun k hk ↦ by
        by_cases hc0 : c j k = 0
        · simp [φ, hc0, complexSignExp_zero, Real.zero_rpow (hp₁ j).ne', Real.zero_rpow (hp j).ne']
        · exact (complexSignExp_eval_of_pos hc0 (hp₀ j) (hp₁ j) hθ
            (hu₀_pos j k hk) (hu₁_pos j k hk)).2.2 t |>.le
    refine ⟨?_, ?_⟩
    · rw [(eLpNorm_withDensity_rpow hv₀_meas hP₀
        ((hT_meas _).mono_ac (withDensity_absolutelyContinuous ν v₀))).2]
      refine ENNReal.rpow_le_rpow ((hbound₀ _ fun j ↦ (h0 j).1).trans ?_) hP₀.le
      dsimp only [X₀]; gcongr with j _; exact (h0 j).2
    · rw [(eLpNorm_withDensity_rpow hv₁_meas hP₁
        ((hT_meas _).mono_ac (withDensity_absolutelyContinuous ν v₁))).2]
      refine ENNReal.rpow_le_rpow ((hbound₁ _ fun j ↦ (h1 j).1).trans ?_) hP₁.le
      dsimp only [X₁]; gcongr with j _; exact (h1 j).2
  have hindW_mem (j : Fin m) (k : {k // k ∈ S j}) {pe : ℝ} (hpe : 0 < pe)
      {we : α → ℝ≥0∞} (hwe_meas : AEMeasurable we (μ j))
      {ue : κ j → ℝ} (hue_pos : ∀ k' ∈ S j, 0 < ue k')
      (hue_le : ∀ k' ∈ S j, ∀ x ∈ A j k', we x ≤ ENNReal.ofReal (ue k')) :
      MemLp (indW j k : α → ℂ) (ENNReal.ofReal pe) ((μ j).withDensity we) := by
    have h := (eLpNorm_disjoint_indicator_sum_le (hA_meas := hA_meas j) (hA_fin j) (hA_disj j)
      (hA_memW := hA_memW j) hpe hwe_meas hue_le
      (a := fun k' ↦ if k' = k.1 then 1 else 0) (q := ue) fun k' hk' ↦ by
        split_ifs <;> simp [Real.zero_rpow hpe.ne', (hue_pos k' hk').le]).1
    have heq : (∑ k' ∈ (S j).attach,
        (if k'.1 = k.1 then (1 : ℂ) else 0) • indW j k' : W j) = indW j k := by
      rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [Subtype.coe_ne_coe.2 hne])
        (fun hnot ↦ absurd (Finset.mem_attach _ k) hnot), ite_eq_left rfl, one_smul]
    rwa [heq] at h
  have hg_fin (idx : ∀ j, {k // k ∈ S j}) :
      (∫⁻ y, ‖T (fun j ↦ indW j (idx j)) y‖ₑ ^ P₀ * v₀ y ∂ν < ⊤) ∧
      (∫⁻ y, ‖T (fun j ↦ indW j (idx j)) y‖ₑ ^ P₁ * v₁ y ∂ν < ⊤) := by
    have h0 := fun j ↦ hindW_mem j (idx j) (hp₀ j) (hw₀_meas j) (hu₀_pos j) (hu₀_le j)
    have h1 := fun j ↦ hindW_mem j (idx j) (hp₁ j) (hw₁_meas j) (hu₁_pos j) (hu₁_le j)
    refine ⟨?_, ?_⟩
    · rw [(eLpNorm_withDensity_rpow hv₀_meas hP₀
        ((hT_meas _).mono_ac (withDensity_absolutelyContinuous ν v₀))).2]
      exact ENNReal.rpow_lt_top_of_nonneg hP₀.le ((hbound₀ _ h0).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.prod_lt_top fun j _ ↦ (h0 j).eLpNorm_lt_top))).ne
    · rw [(eLpNorm_withDensity_rpow hv₁_meas hP₁
        ((hT_meas _).mono_ac (withDensity_absolutelyContinuous ν v₁))).2]
      exact ENNReal.rpow_lt_top_of_nonneg hP₁.le ((hbound₁ _ h1).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.prod_lt_top fun j _ ↦ (h1 j).eLpNorm_lt_top))).ne
  have hlint_main : ∫⁻ y, ‖T sW y‖ₑ ^ P * v y ∂ν ≤ (X₀ ^ (1 - θ) * X₁ ^ θ) ^ P := by
    have hsp := strip_poisson_holder_le hP₀ hP₁ hθ (half_pos (lt_min hP₀ hP₁))
      ((half_lt_self (lt_min hP₀ hP₁)).trans_le (min_le_left P₀ P₁))
      ((half_lt_self (lt_min hP₀ hP₁)).trans_le (min_le_right P₀ P₁))
      hv₀_meas hv₁_meas hv₀_pos hv₁_pos F_idx
      (fun idx z ↦ ∏ j : Fin m, φ j (idx j).1 z) (fun idx ↦ T (fun j ↦ indW j (idx j)))
      (fun idx _ ↦ differentiable_finset_prod Finset.univ fun j _ ↦
        differentiable_complexSignExp _ _ _)
      (fun idx _ ↦ hT_meas _)
      (fun idx _ ↦ ⟨∏ j : Fin m, Real.exp (|a j (idx j).1| + |b j (idx j).1|), fun z hz ↦ by
        rw [norm_prod]; gcongr with j _; exact norm_complexSignExp_le_on_strip _ _ _ hz⟩)
      (fun idx _ ↦ (hg_fin idx).1) (fun idx _ ↦ (hg_fin idx).2)
      (fun t ↦ by simpa only [hT_exp ((t : ℂ) * I), Finset.sum_apply, Pi.smul_apply]
        using (hL_bd t).1)
      (fun t ↦ by simpa only [hT_exp (1 + (t : ℂ) * I), Finset.sum_apply, Pi.smul_apply]
        using (hL_bd t).2)
    simpa only [← hFW_θ, hT_exp (θ : ℂ), Finset.sum_apply, Pi.smul_apply] using hsp
  have hprod : (∏ j : Fin m, (Q j ^ (1 / p₀ j)) ^ (1 - θ)) *
      (∏ j : Fin m, (Q j ^ (1 / p₁ j)) ^ θ) = ∏ j : Fin m, Q j ^ (1 / p j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_eq_div (p₀ j),
      one_div_mul_eq_div (p₁ j)]
    rcases eq_or_ne (Q j) 0 with hQ0 | hQ0
    · rw [hQ0, ENNReal.zero_rpow_of_pos (div_pos h1θ (hp₀ j)),
        ENNReal.zero_rpow_of_pos (div_pos hθ.1 (hp₁ j)), zero_mul,
        ENNReal.zero_rpow_of_pos (one_div_pos.2 (hp j))]
    · rw [← ENNReal.rpow_add _ _ hQ0 (hQ_fin j).ne, ← inv_interpExponent (p₀ j) (p₁ j) θ, one_div]
  rw [(eLpNorm_withDensity_rpow hv_meas hP
    ((hT_meas sW).mono_ac (withDensity_absolutelyContinuous ν v))).1]
  calc (∫⁻ y, ‖T sW y‖ₑ ^ P * v y ∂ν) ^ (1 / P)
      ≤ ((X₀ ^ (1 - θ) * X₁ ^ θ) ^ P) ^ (1 / P) :=
        ENNReal.rpow_le_rpow hlint_main (one_div_nonneg.2 hP.le)
    _ = X₀ ^ (1 - θ) * X₁ ^ θ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one]
    _ = (ENNReal.ofReal (M₀ ^ (1 - θ)) * ENNReal.ofReal (M₁ ^ θ)) *
          ((∏ j : Fin m, (Q j ^ (1 / p₀ j)) ^ (1 - θ)) *
            (∏ j : Fin m, (Q j ^ (1 / p₁ j)) ^ θ)) := by
        dsimp only [X₀, X₁]
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ.le, ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le,
          ← ENNReal.ofReal_rpow_of_nonneg hM₀ h1θ.le, ← ENNReal.ofReal_rpow_of_nonneg hM₁ hθ.1.le,
          ennreal_prod_rpow _ _ h1θ.le, ennreal_prod_rpow _ _ hθ.1.le]
        ring
    _ = ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j : Fin m, Q j ^ (1 / p j) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM₀ _), hprod]

/-! ### 3. Telescoping Convergence and Dominated Approximation Limit -/

private lemma sum_fin_sub {G : Type*} [AddCommGroup G] :
    ∀ {m : ℕ} (g : Fin (m + 1) → G),
      ∑ r : Fin m, (g r.succ - g r.castSucc) = g (Fin.last m) - g 0
  | 0, g => by simp [Fin.last]
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc) =
        ∑ i : Fin m, (g i.succ.castSucc - g i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, sum_fin_sub (fun i : Fin (m + 1) ↦ g i.castSucc)]
    have h1 : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    have h2 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [h1, h2]; abel

private lemma multilinear_sub_eq_sum_update {m : ℕ} {E : Fin m → Type*} {F : Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)] [AddCommGroup F] [Module ℂ F]
    (T : MultilinearMap (RingHom.id ℂ) E F) (a b : ∀ j : Fin m, E j) :
    T a - T b = ∑ r : Fin m,
      T (Function.update (fun j ↦ if (j : ℕ) < r then a j else b j) r (a r - b r)) := by
  let mix (k : Fin (m + 1)) : ∀ j : Fin m, E j := fun j ↦ if (j : ℕ) < k then a j else b j
  have h0 : mix 0 = b := funext fun j ↦ by simp [mix]
  have hm : mix (Fin.last m) = a := funext fun j ↦ by simp [mix, j.isLt]
  calc T a - T b = T (mix (Fin.last m)) - T (mix 0) := by rw [hm, h0]
    _ = ∑ r : Fin m, (T (mix r.succ) - T (mix r.castSucc)) :=
        (sum_fin_sub (fun k ↦ T (mix k))).symm
    _ = ∑ r : Fin m, T (Function.update (mix r.castSucc) r (a r - b r)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h1 : mix r.succ = Function.update (mix r.castSucc) r (a r) := by
          ext j; by_cases hj : j = r
          · subst hj; simp [mix]
          · simp only [Function.update_of_ne hj, mix, Fin.val_succ, Fin.val_castSucc]
            have hne : (j : ℕ) ≠ (r : ℕ) := fun h ↦ hj (Fin.ext h)
            have hiff : (j : ℕ) < (r : ℕ) + 1 ↔ (j : ℕ) < (r : ℕ) := by omega
            simp [hiff]
        have h2 : mix r.castSucc = Function.update (mix r.castSucc) r (b r) := by
          ext j; by_cases hj : j = r
          · subst hj; simp [mix]
          · simp [Function.update_of_ne hj]
        calc T (mix r.succ) - T (mix r.castSucc)
            = T (Function.update (mix r.castSucc) r (a r)) -
                T (Function.update (mix r.castSucc) r (b r)) := by rw [← h1, ← h2]
          _ = T (Function.update (mix r.castSucc) r (a r - b r)) := (T.map_update_sub _ _ _ _).symm

private lemma enorm_fin_sum_rpow_le {m : ℕ} {B : Type*} [NormedAddCommGroup B]
    {P : ℝ} (hP : 0 < P) (u : Fin m → B) :
    ‖∑ r : Fin m, u r‖ₑ ^ P ≤ (m : ℝ≥0∞) ^ P * ∑ r : Fin m, ‖u r‖ₑ ^ P := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ENNReal.zero_rpow_of_pos hP]
  · have h1 : ‖∑ r : Fin m, u r‖ₑ ≤ ∑ r : Fin m, ‖u r‖ₑ := eNorm_sum_le _ _
    have h2 : (∑ r : Fin m, ‖u r‖ₑ) ≤ (m : ℝ≥0∞) * ⨆ r : Fin m, ‖u r‖ₑ :=
      (Finset.sum_le_sum fun r _ ↦ le_iSup (fun i : Fin m ↦ ‖u i‖ₑ) r).trans_eq (by simp)
    have h3 : (⨆ r : Fin m, ‖u r‖ₑ) ^ P ≤ ∑ r : Fin m, ‖u r‖ₑ ^ P := by
      have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      obtain ⟨r₀, hr₀⟩ := exists_eq_ciSup_of_finite (f := fun r : Fin m ↦ ‖u r‖ₑ)
      rw [← hr₀]
      exact Finset.single_le_sum (f := fun r : Fin m ↦ ‖u r‖ₑ ^ P) (fun _ _ ↦ zero_le)
        (Finset.mem_univ r₀)
    calc ‖∑ r : Fin m, u r‖ₑ ^ P
        ≤ ((m : ℝ≥0∞) * ⨆ r : Fin m, ‖u r‖ₑ) ^ P := ENNReal.rpow_le_rpow (h1.trans h2) hP.le
      _ = (m : ℝ≥0∞) ^ P * (⨆ r : Fin m, ‖u r‖ₑ) ^ P := ENNReal.mul_rpow_of_nonneg _ _ hP.le
      _ ≤ (m : ℝ≥0∞) ^ P * ∑ r : Fin m, ‖u r‖ₑ ^ P := by gcongr

private lemma exists_subseq_ae_tendsto_of_lintegral_rpow_tendsto_zero {β B : Type*}
    [MeasurableSpace β] [NormedAddCommGroup B] {ν : Measure β} {f : β → B} {g : ℕ → β → B}
    (hf : AEStronglyMeasurable f ν) (hg : ∀ n, AEStronglyMeasurable (g n) ν)
    {P : ℝ} (hP : 0 < P)
    (hlim : Tendsto (fun n ↦ ∫⁻ y, ‖f y - g n y‖ₑ ^ P ∂ν) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂ν, Tendsto (fun k ↦ ‖g (φ k) y‖ₑ) atTop (𝓝 ‖f y‖ₑ) := by
  have hex (k N : ℕ) : ∃ n > N, ∫⁻ y, ‖f y - g n y‖ₑ ^ P ∂ν ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    have hlt : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.pow_pos (ENNReal.inv_pos.2 (by simp)) k
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hlt))
    exact ⟨max M (N + 1), by omega, (hM _ (le_max_left _ _)).le⟩
  let φ : ℕ → ℕ := Nat.rec (hex 0 0).choose (fun k prev ↦ (hex (k + 1) prev).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hex (k + 1) (φ k)).choose_spec.1
  have hφ_bd (k : ℕ) : ∫⁻ y, ‖f y - g (φ k) y‖ₑ ^ P ∂ν ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    cases k with
    | zero => exact (hex 0 0).choose_spec.2
    | succ k => exact (hex (k + 1) (φ k)).choose_spec.2
  let ψ (k : ℕ) : β → ℝ≥0∞ := ((hf.sub (hg (φ k))).eNorm.pow_const P).mk _
  have hψ_meas (k : ℕ) : Measurable (ψ k) := ((hf.sub (hg (φ k))).eNorm.pow_const P).measurable_mk
  have hψ_ae (k : ℕ) : (fun y ↦ ‖f y - g (φ k) y‖ₑ ^ P) =ᵐ[ν] ψ k :=
    ((hf.sub (hg (φ k))).eNorm.pow_const P).ae_eq_mk
  have htsum_fin : ∫⁻ y, ∑' k : ℕ, ψ k y ∂ν < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hψ_meas k).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ y, ψ k y ∂ν
        = ∑' k : ℕ, ∫⁻ y, ‖f y - g (φ k) y‖ₑ ^ P ∂ν :=
          tsum_congr fun k ↦ lintegral_congr_ae (hψ_ae k).symm
      _ ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := by gcongr with k; exact hφ_bd k
      _ = (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := ENNReal.inv_lt_top.2 (tsub_pos_of_lt (by norm_num))
  have hae_all : ∀ᵐ y ∂ν, (∀ k, ‖f y - g (φ k) y‖ₑ ^ P = ψ k y) ∧ ∑' k, ψ k y < ⊤ :=
    (ae_all_iff.2 hψ_ae).and (ae_lt_top (Measurable.tsum hψ_meas) htsum_fin.ne)
  refine ⟨φ, hφ_mono, hae_all.mono fun y ⟨heq, hy⟩ ↦ ?_⟩
  have hpow0 : Tendsto (fun k ↦ ‖f y - g (φ k) y‖ₑ ^ P) atTop (𝓝 0) := by
    simp_rw [heq]; exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have hdiff0 : Tendsto (fun k ↦ ‖f y - g (φ k) y‖ₑ) atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := 1 / P)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hP)] at hc
    simpa only [Function.comp_def, ← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one]
      using hc.comp hpow0
  have hreal0 : Tendsto (fun k ↦ ‖f y - g (φ k) y‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, toReal_eNorm] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdiff0
  have hnorm : Tendsto (fun k ↦ ‖g (φ k) y‖) atTop (𝓝 ‖f y‖) := by
    rw [Metric.tendsto_atTop] at hreal0 ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hreal0 ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hkn := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hkn
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_norm_sub_norm_le (f y) (g (φ k) y)).trans_lt hkn
  simpa only [Function.comp_def, ofReal_norm] using
    (ENNReal.continuous_ofReal.tendsto ‖f y‖).comp hnorm

/-- **Step 2: Telescoping convergence and subsequence Fatou passage.**
Passes from an a.e.-convergent dominated sequence `sW : ℕ → ∀ j, W j` satisfying weighted `L^P(v)`
bounds with factors `γ n ^ (1 / p j)` (`γ n → 1`) to the exact weighted `L^P(v)` bound for `T f`,
using only endpoint-0 `L^{P₀}(v₀)` boundedness and zero completeness assumptions on `B`. -/
theorem eLpNorm_multilinear_le_of_approx_seq
    {m : ℕ} {α : Type*} [MeasurableSpace α] {β B : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {μ : Fin m → Measure α} {ν : Measure β} {W : Fin m → Submodule ℂ (α → ℂ)}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ W j) (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hw₀_meas : ∀ j, AEMeasurable (w₀ j) (μ j)) (hw₁_meas : ∀ j, AEMeasurable (w₁ j) (μ j))
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    (hT_meas : ∀ g : ∀ j, W j, AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₀) (ν.withDensity v₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (f : ∀ j, W j)
    (hf_meas : ∀ j, AEStronglyMeasurable (f j : α → ℂ) (μ j))
    (hf₀ : ∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j)))
    (hzero : ∀ j : Fin m,
      eLpNorm (f j : α → ℂ) (ENNReal.ofReal (interpExponent (p₀ j) (p₁ j) θ))
        ((μ j).withDensity (steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j))) ≠ 0)
    (sW : ℕ → ∀ j : Fin m, W j)
    (hsW_meas : ∀ n j, AEStronglyMeasurable (sW n j : α → ℂ) (μ j))
    (hsW_norm_le : ∀ n j, ∀ᵐ x ∂(μ j), ‖(sW n j : α → ℂ) x‖ ≤ ‖(f j : α → ℂ) x‖)
    (hsW_tendsto : ∀ j, ∀ᵐ x ∂(μ j),
      Tendsto (fun n ↦ (sW n j : α → ℂ) x) atTop (𝓝 ((f j : α → ℂ) x)))
    (γ : ℕ → ℝ) (hγ_tendsto : Tendsto γ atTop (𝓝 1))
    (hquant_step : ∀ n : ℕ,
      eLpNorm (T (sW n)) (ENNReal.ofReal (interpExponent P₀ P₁ θ))
          (ν.withDensity (steinWeissWeight P₀ P₁ θ v₀ v₁)) ≤
        ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
          ∏ j : Fin m, ENNReal.ofReal (γ n ^ (1 / interpExponent (p₀ j) (p₁ j) θ)) *
            eLpNorm (f j : α → ℂ) (ENNReal.ofReal (interpExponent (p₀ j) (p₁ j) θ))
              ((μ j).withDensity (steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)))) :
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    let w : Fin m → α → ℝ≥0∞ := fun j ↦ steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)
    let v : β → ℝ≥0∞ := steinWeissWeight P₀ P₁ θ v₀ v₁
    eLpNorm (T f) (ENNReal.ofReal P) (ν.withDensity v) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) := by
  intro p P w v
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hP : 0 < P := interpExponent_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hp : ∀ j, 0 < p j := fun j ↦ interpExponent_pos (hp₀ j) (hp₁ j) (Ioo_subset_Icc_self hθ)
  have hw_meas : ∀ j, AEMeasurable (w j) (μ j) := fun j ↦
    aemeasurable_steinWeissWeight (hw₀_meas j) (hw₁_meas j)
  have hv_meas : AEMeasurable v ν := aemeasurable_steinWeissWeight hv₀_meas hv₁_meas
  have hsW_memLp₀ (n : ℕ) (j : Fin m) :
      MemLp (sW n j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j)) :=
    (hf₀ j).mono ((hsW_meas n j).mono_ac (withDensity_absolutelyContinuous _ _))
      (withDensity_absolutelyContinuous _ _ (hsW_norm_le n j))
  have hsW_eLp₀_le (n : ℕ) (j : Fin m) :
      eLpNorm (sW n j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j)) ≤
        eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j)) :=
    eLpNorm_mono_ae ((hsW_meas n j).mono_ac (withDensity_absolutelyContinuous _ _))
      (withDensity_absolutelyContinuous _ _ (hsW_norm_le n j))
  have hdiff_tendsto₀ (j : Fin m) :
      Tendsto (fun n ↦ eLpNorm ((f j : α → ℂ) - (sW n j : α → ℂ))
          (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) atTop (𝓝 0) := by
    have hlint : Tendsto (fun n ↦ ∫⁻ x, ‖((f j : α → ℂ) - (sW n j : α → ℂ)) x‖ₑ ^ (p₀ j)
        ∂((μ j).withDensity (w₀ j))) atTop (𝓝 0) := by
      have hdom_fin : ∫⁻ x, (2 * ‖(f j : α → ℂ) x‖ₑ) ^ (p₀ j) ∂((μ j).withDensity (w₀ j)) ≠ ⊤ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (hp₀ j).le]
        rw [lintegral_const_mul'' _ (((hf_meas j).mono_ac
          (withDensity_absolutelyContinuous _ _)).eNorm.pow_const _)]
        refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (hp₀ j).le (by simp)) ?_
        have hlt := (hf₀ j).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (hp₀ j)).ne'
            ENNReal.ofReal_ne_top ((hf_meas j).mono_ac (withDensity_absolutelyContinuous _ _)),
          ENNReal.toReal_ofReal (hp₀ j).le] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 (hp₀ j))).1 hlt |>.ne
      have htd := tendsto_lintegral_of_dominated_convergence'
        (fun x ↦ (2 * ‖(f j : α → ℂ) x‖ₑ) ^ (p₀ j))
        (fun n ↦ (((hf_meas j).sub (hsW_meas n j)).mono_ac
          (withDensity_absolutelyContinuous _ _)).eNorm.pow_const _)
        (fun n ↦ withDensity_absolutelyContinuous _ _ ((hsW_norm_le n j).mono fun x hx ↦
          ENNReal.rpow_le_rpow
            ((eNorm_sub_le (a := (f j : α → ℂ) x) (b := (sW n j : α → ℂ) x)).trans (by
              rw [two_mul]; gcongr; rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hx))
            (hp₀ j).le))
        hdom_fin
        (withDensity_absolutelyContinuous _ _ ((hsW_tendsto j).mono fun x hx ↦ by
          have h1 : Tendsto (fun n ↦ ‖(f j : α → ℂ) x - (sW n j : α → ℂ) x‖) atTop (𝓝 0) := by
            simpa [sub_self] using (tendsto_const_nhds (x := (f j : α → ℂ) x).sub hx).norm
          have hsub : Tendsto (fun n ↦ ‖((f j : α → ℂ) - (sW n j : α → ℂ)) x‖ₑ) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Pi.sub_apply, ofReal_norm, ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).comp h1
          have hc := (ENNReal.continuous_rpow_const (y := p₀ j)).tendsto 0
          rw [ENNReal.zero_rpow_of_pos (hp₀ j)] at hc
          exact hc.comp hsub))
      rwa [lintegral_const 0, zero_mul] at htd
    have hc := (ENNReal.continuous_rpow_const (y := 1 / p₀ j)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 (hp₀ j))] at hc
    refine (hc.comp hlint).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (hp₀ j)).ne'
      ENNReal.ofReal_ne_top (((hf_meas j).sub (hsW_meas n j)).mono_ac
        (withDensity_absolutelyContinuous _ _)), ENNReal.toReal_ofReal (hp₀ j).le]
  have hT_diff_tendsto : Tendsto (fun n ↦ ∫⁻ y, ‖T f y - T (sW n) y‖ₑ ^ P₀ ∂(ν.withDensity v₀))
      atTop (𝓝 0) := by
    let term (n : ℕ) (r : Fin m) : ∀ j : Fin m, W j :=
      Function.update (fun j ↦ if (j : ℕ) < r then f j else sW n j) r (f r - sW n r)
    have hterm_tendsto (r : Fin m) :
        Tendsto (fun n ↦ ∫⁻ y, ‖T (term n r) y‖ₑ ^ P₀ ∂(ν.withDensity v₀)) atTop (𝓝 0) := by
      let Bconst : ℝ≥0∞ := ENNReal.ofReal M₀ * ∏ j ∈ Finset.univ.erase r,
        eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))
      have hBfin : Bconst ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.prod_ne_top fun j _ ↦ (hf₀ j).eLpNorm_lt_top.ne)
      have hbound_r (n : ℕ) :
          ∫⁻ y, ‖T (term n r) y‖ₑ ^ P₀ ∂(ν.withDensity v₀) ≤
            (Bconst * eLpNorm ((f r : α → ℂ) - (sW n r : α → ℂ))
              (ENNReal.ofReal (p₀ r)) ((μ r).withDensity (w₀ r))) ^ P₀ := by
        have hmem_t (j : Fin m) : MemLp (term n r j : α → ℂ) (ENNReal.ofReal (p₀ j))
            ((μ j).withDensity (w₀ j)) := by
          dsimp only [term]; by_cases hj : j = r
          · subst hj; simpa using (hf₀ j).sub (hsW_memLp₀ n j)
          · rw [Function.update_of_ne hj]; split_ifs
            · exact hf₀ j
            · exact hsW_memLp₀ n j
        have heLp_eq : ∫⁻ y, ‖T (term n r) y‖ₑ ^ P₀ ∂(ν.withDensity v₀) =
            eLpNorm (T (term n r)) (ENNReal.ofReal P₀) (ν.withDensity v₀) ^ P₀ := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hP₀).ne'
              ENNReal.ofReal_ne_top ((hT_meas _).mono_ac (withDensity_absolutelyContinuous _ _)),
            ENNReal.toReal_ofReal hP₀.le, ← ENNReal.rpow_mul, one_div_mul_cancel hP₀.ne',
            ENNReal.rpow_one]
        rw [heLp_eq]
        refine ENNReal.rpow_le_rpow ((hbound₀ (term n r) hmem_t).trans ?_) hP₀.le
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        have hprod_le : ∏ j ∈ Finset.univ.erase r,
            eLpNorm (term n r j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j)) ≤
            ∏ j ∈ Finset.univ.erase r,
              eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j)) := by
          gcongr with j hj
          have hne : j ≠ r := Finset.ne_of_mem_erase hj
          dsimp only [term]; rw [Function.update_of_ne hne]; split_ifs
          · exact le_rfl
          · exact hsW_eLp₀_le n j
        have hself_eq : eLpNorm (term n r r : α → ℂ) (ENNReal.ofReal (p₀ r))
            ((μ r).withDensity (w₀ r)) =
            eLpNorm ((f r : α → ℂ) - (sW n r : α → ℂ)) (ENNReal.ofReal (p₀ r))
              ((μ r).withDensity (w₀ r)) := by
          dsimp only [term]; rw [Function.update_self, Submodule.coe_sub]
        calc ENNReal.ofReal M₀ * (eLpNorm (term n r r : α → ℂ) (ENNReal.ofReal (p₀ r))
                ((μ r).withDensity (w₀ r)) *
              ∏ j ∈ Finset.univ.erase r, eLpNorm (term n r j : α → ℂ) (ENNReal.ofReal (p₀ j))
                ((μ j).withDensity (w₀ j)))
            = (ENNReal.ofReal M₀ * ∏ j ∈ Finset.univ.erase r,
                eLpNorm (term n r j : α → ℂ) (ENNReal.ofReal (p₀ j))
                  ((μ j).withDensity (w₀ j))) *
              eLpNorm ((f r : α → ℂ) - (sW n r : α → ℂ)) (ENNReal.ofReal (p₀ r))
                ((μ r).withDensity (w₀ r)) := by rw [hself_eq]; ring
          _ ≤ Bconst * eLpNorm ((f r : α → ℂ) - (sW n r : α → ℂ)) (ENNReal.ofReal (p₀ r))
                ((μ r).withDensity (w₀ r)) := by dsimp only [Bconst]; gcongr
      have h0 : Tendsto (fun n ↦ (Bconst * eLpNorm ((f r : α → ℂ) - (sW n r : α → ℂ))
          (ENNReal.ofReal (p₀ r)) ((μ r).withDensity (w₀ r))) ^ P₀) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ Bconst * eLpNorm ((f r : α → ℂ) - (sW n r : α → ℂ))
            (ENNReal.ofReal (p₀ r)) ((μ r).withDensity (w₀ r))) atTop (𝓝 0) := by
          simpa [mul_zero] using (ENNReal.Tendsto.const_mul (hdiff_tendsto₀ r) (Or.inr hBfin))
        have hc := (ENNReal.continuous_rpow_const (y := P₀)).tendsto 0
        rw [ENNReal.zero_rpow_of_pos hP₀] at hc
        exact hc.comp h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ zero_le) hbound_r
    have hsum_tendsto : Tendsto (fun n ↦ (m : ℝ≥0∞) ^ P₀ *
        ∑ r : Fin m, ∫⁻ y, ‖T (term n r) y‖ₑ ^ P₀ ∂(ν.withDensity v₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ∑ r : Fin m, ∫⁻ y, ‖T (term n r) y‖ₑ ^ P₀ ∂(ν.withDensity v₀))
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun r _ ↦ hterm_tendsto r
      simpa [mul_zero] using ENNReal.Tendsto.const_mul h1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hP₀.le (ENNReal.natCast_ne_top m)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hpt (y : β) : ‖T f y - T (sW n) y‖ₑ ^ P₀ ≤
        (m : ℝ≥0∞) ^ P₀ * ∑ r : Fin m, ‖T (term n r) y‖ₑ ^ P₀ := by
      have hsub : T f y - T (sW n) y = ∑ r : Fin m, T (term n r) y := by
        have h := congrFun (multilinear_sub_eq_sum_update T f (sW n)) y
        rwa [Pi.sub_apply, Finset.sum_apply] at h
      rw [hsub]; exact enorm_fin_sum_rpow_le hP₀ _
    calc ∫⁻ y, ‖T f y - T (sW n) y‖ₑ ^ P₀ ∂(ν.withDensity v₀)
        ≤ ∫⁻ y, (m : ℝ≥0∞) ^ P₀ * ∑ r : Fin m, ‖T (term n r) y‖ₑ ^ P₀ ∂(ν.withDensity v₀) :=
          lintegral_mono hpt
      _ = (m : ℝ≥0∞) ^ P₀ * ∫⁻ y, ∑ r : Fin m, ‖T (term n r) y‖ₑ ^ P₀ ∂(ν.withDensity v₀) :=
          lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun r _ ↦
            ((hT_meas _).mono_ac (withDensity_absolutelyContinuous _ _)).eNorm.pow_const _)
      _ = (m : ℝ≥0∞) ^ P₀ * ∑ r : Fin m, ∫⁻ y, ‖T (term n r) y‖ₑ ^ P₀ ∂(ν.withDensity v₀) := by
          rw [lintegral_finsetSum' _ fun r _ ↦
            ((hT_meas _).mono_ac (withDensity_absolutelyContinuous _ _)).eNorm.pow_const _]
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_subseq_ae_tendsto_of_lintegral_rpow_tendsto_zero
    ((hT_meas f).mono_ac (withDensity_absolutelyContinuous _ _))
    (fun n ↦ (hT_meas (sW n)).mono_ac (withDensity_absolutelyContinuous _ _)) hP₀ hT_diff_tendsto
  have hφ_ae_ν : ∀ᵐ y ∂ν, Tendsto (fun k ↦ ‖T (sW (φ k)) y‖ₑ ^ P * v y) atTop
      (𝓝 (‖T f y‖ₑ ^ P * v y)) := by
    filter_upwards [(ae_withDensity_iff_of_pos_lt_top hv₀_meas hv₀_pos).1 hφ_ae,
      hv₀_pos, hv₁_pos] with y hy hv0 hv1
    have hvt : v y ≠ ⊤ := by
      dsimp only [v]; rw [steinWeissWeight_def]
      exact (ENNReal.rpow_lt_top_of_nonneg hP.le
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (div_nonneg h1θ.le hP₀.le) hv0.2.ne)
          (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hθ.1.le hP₁.le) hv1.2.ne)).ne).ne
    exact ENNReal.Tendsto.mul_const (((ENNReal.continuous_rpow_const (y := P)).tendsto _).comp hy)
      (Or.inr hvt)
  have hfatou : ∫⁻ y, ‖T f y‖ₑ ^ P * v y ∂ν ≤
      liminf (fun k ↦ ∫⁻ y, ‖T (sW (φ k)) y‖ₑ ^ P * v y ∂ν) atTop := by
    calc ∫⁻ y, ‖T f y‖ₑ ^ P * v y ∂ν
        = ∫⁻ y, liminf (fun k ↦ ‖T (sW (φ k)) y‖ₑ ^ P * v y) atTop ∂ν :=
          lintegral_congr_ae (hφ_ae_ν.mono fun y hy ↦ hy.liminf_eq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ y, ‖T (sW (φ k)) y‖ₑ ^ P * v y ∂ν) atTop :=
          lintegral_liminf_le' fun k ↦ ((hT_meas _).eNorm.pow_const P).mul hv_meas
  by_cases hMzero : M₀ = 0 ∨ M₁ = 0
  · have hM0 : M₀ ^ (1 - θ) * M₁ ^ θ = 0 := by
      rcases hMzero with rfl | rfl
      · simp [Real.zero_rpow h1θ.ne']
      · simp [Real.zero_rpow hθ.1.ne']
    have hstep0 (k : ℕ) : ∫⁻ y, ‖T (sW (φ k)) y‖ₑ ^ P * v y ∂ν = 0 := by
      rw [(eLpNorm_withDensity_rpow hv_meas hP
        ((hT_meas _).mono_ac (withDensity_absolutelyContinuous _ _))).2]
      have hle := hquant_step (φ k)
      rw [hM0, ENNReal.ofReal_zero, zero_mul] at hle
      rw [le_antisymm hle zero_le, ENNReal.zero_rpow_of_pos hP]
    have h0 : ∫⁻ y, ‖T f y‖ₑ ^ P * v y ∂ν = 0 :=
      le_antisymm (hfatou.trans_eq (by simp [hstep0])) zero_le
    rw [(eLpNorm_withDensity_rpow hv_meas hP
      ((hT_meas f).mono_ac (withDensity_absolutelyContinuous _ _))).1, h0,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hP)]
    exact zero_le
  push Not at hMzero
  by_cases htop : ∃ j : Fin m,
      eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) = ⊤
  · obtain ⟨j₀, hj₀⟩ := htop
    have hprod_top : ∏ j : Fin m,
        eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) = ⊤ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hj₀]
      exact ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun j _ ↦ hzero j)
    have hMpos : 0 < M₀ ^ (1 - θ) * M₁ ^ θ :=
      mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne hM₀ (Ne.symm hMzero.1)) _)
        (Real.rpow_pos_of_pos (lt_of_le_of_ne hM₁ (Ne.symm hMzero.2)) _)
    rw [hprod_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hMpos).ne']; exact le_top
  push Not at htop
  let R : ℝ≥0∞ := ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
    ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j))
  have hγ_sub : Tendsto (fun k ↦ γ (φ k)) atTop (𝓝 1) := hγ_tendsto.comp hφ_mono.tendsto_atTop
  have hRHS_tendsto : Tendsto (fun k ↦ (ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
      ∏ j : Fin m, ENNReal.ofReal (γ (φ k) ^ (1 / p j)) *
        eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j))) ^ P)
      atTop (𝓝 (R ^ P)) := by
    have hprod_t : Tendsto (fun k ↦ ∏ j : Fin m, ENNReal.ofReal (γ (φ k) ^ (1 / p j)) *
        eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)))
        atTop (𝓝 (∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j))
          ((μ j).withDensity (w j)))) := by
      refine ENNReal.tendsto_finsetProd_of_ne_top Finset.univ (fun j _ ↦ ?_) (fun j _ ↦ htop j)
      have hr : Tendsto (fun k ↦ ENNReal.ofReal (γ (φ k) ^ (1 / p j))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k ↦ γ (φ k) ^ (1 / p j)) atTop (𝓝 ((1 : ℝ) ^ (1 / p j))) :=
          (Real.continuousAt_rpow_const 1 (1 / p j) (Or.inl one_ne_zero)).tendsto.comp hγ_sub
        rw [Real.one_rpow] at h1
        simpa only [Function.comp_def, ENNReal.ofReal_one] using
          (ENNReal.continuous_ofReal.tendsto 1).comp h1
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hr (Or.inr (htop j))
    have hmul_t := ENNReal.Tendsto.const_mul hprod_t
      (Or.inr (ENNReal.ofReal_ne_top (r := M₀ ^ (1 - θ) * M₁ ^ θ)))
    exact ((ENNReal.continuous_rpow_const (y := P)).tendsto R).comp hmul_t
  have hlint_le : ∫⁻ y, ‖T f y‖ₑ ^ P * v y ∂ν ≤ R ^ P := by
    refine hfatou.trans (le_of_le_of_eq (liminf_le_liminf (Eventually.of_forall fun k ↦ ?_))
      hRHS_tendsto.liminf_eq)
    rw [(eLpNorm_withDensity_rpow hv_meas hP
      ((hT_meas _).mono_ac (withDensity_absolutelyContinuous _ _))).2]
    exact ENNReal.rpow_le_rpow (hquant_step (φ k)) hP.le
  rw [(eLpNorm_withDensity_rpow hv_meas hP
    ((hT_meas f).mono_ac (withDensity_absolutelyContinuous _ _))).1]
  calc (∫⁻ y, ‖T f y‖ₑ ^ P * v y ∂ν) ^ (1 / P)
      ≤ (R ^ P) ^ (1 / P) := ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.2 hP.le)
    _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one]

end CoreEstimates

end MeasureTheory
