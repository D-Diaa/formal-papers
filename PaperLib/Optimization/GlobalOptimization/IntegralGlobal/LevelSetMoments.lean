module

public import PaperLib.Optimization.GlobalOptimization.IntegralGlobal.RobustSet
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Level-Set Mean, Variance, and Modified Variance Optimality

This module develops Q. Zheng's level-set moment characterization of global optimality for lower
semicontinuous, upper-robust objective functions on topological measure spaces equipped with
open-positive measures (`MeasureTheory.Measure.IsOpenPosMeasure`) and robust feasible domains
(`PaperLib.Optimization.IntegralGlobal.IsRobustSet`), building on
`PaperLib.Optimization.GlobalOptimization.IntegralGlobal.RobustSet`:

1. **Sublevel sets (`PaperLib.Optimization.IntegralGlobal.sublevelSet`)**: non-strict sublevel sets
   $H_c = \{x \in S \mid f(x) \le c\}$, their monotonicity, membership API, and inheritance of
   compactness and Borel measurability below a compact sublevel set $H_{c_{\max}}$ for lower
   semicontinuous $f$.
2. **Raw and right-limit level-set moments**: conditional expectation $M(c)$, variance $V(c)$, and
   modified variance $V_1(c)$ (`rawLevelMean`, `rawLevelVariance`, `rawLevelModifiedVariance`,
   `levelMean`, `levelVariance`, `levelModifiedVariance`) defined via right-hand limits
   $t \to c^+$ so that they remain well-defined and finite down to the global minimum level
   $c^* = \min_{x \in S} f(x)$ even when the argmin set has measure zero.
3. **Well-posedness, right-hand limits, and right-continuity**: attainment of the global minimum on
   $S$ when some $H_{c_{\max}}$ is nonempty and compact, positivity and finiteness of $\mu(H_c)$ for
   $c^* < c \le c_{\max}$, integrability of $g \circ f$ on $H_c$ for continuous $g : \mathbb{R} \to
   \mathbb{R}$, the parallel-axis identity $V_1(c) = V(c) + (c - M(c))^2$, exact evaluation of the
   right-hand limits, and right-continuity on $[c^*, c_{\max})$.
4. **Zheng's level-set optimality theorem**: for $\bar{x} \in S$ with $f(\bar{x}) < c_{\max}$,
   equivalence of global minimality $\mathrm{IsMinOn}\; f\; S\; \bar{x}$ with
   $M(f(\bar{x})) = f(\bar{x})$ and with $V_1(f(\bar{x})) = 0$, together with sufficiency of
   $V(f(\bar{x})) = 0$ when either $H_{f(\bar{x})}$ is robust and $f$ is continuous within $S$ at
   $\bar{x}$, or $S$ is connected and $f$ is continuous on $S$.
5. **Sharpness counterexample (`zheng_variance_counterexample`)**: a compact disconnected robust
   set $S = [-2, -1] \cup [1, 2] \subseteq \mathbb{R}$ and continuous function
   $f(x) = \max(0, x)^2$ where $M(1) = 0$ and $V(1) = 0$ at the non-minimizer $\bar{x} = 1$,
   whereas the modified variance $V_1(1) = 1 > 0$ correctly detects non-optimality.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

In `namespace PaperLib.Optimization.IntegralGlobal`:

- `sublevelSet`, `sublevelSet_def`, `mem_sublevelSet_iff`, `sublevelSet_mono`, `sublevelSet_subset`,
  `isCompact_sublevelSet_of_le`, `measurableSet_sublevelSet_of_le`.
- `rawLevelMean`, `rawLevelMean_def`, `rawLevelMean_apply`, `rawLevelVariance`,
  `rawLevelVariance_def`, `rawLevelVariance_apply`, `rawLevelModifiedVariance`,
  `rawLevelModifiedVariance_def`, `rawLevelModifiedVariance_apply`, `levelMean`, `levelMean_def`,
  `levelMean_apply`, `levelModifiedVariance`, `levelModifiedVariance_def`,
  `levelModifiedVariance_apply`, `levelVariance`, `levelVariance_def`, `levelVariance_apply`.
- `exists_isMinOn_of_isCompact_sublevelSet`, `measure_sublevelSet_pos_of_gt`,
  `measure_sublevelSet_lt_top_of_le`, `measureReal_sublevelSet_pos_of_gt`,
  `integrableOn_sublevelSet_of_le`, `rawLevelMean_ge_min`, `rawLevelMean_lt_of_gt`,
  `rawLevelModifiedVariance_pos_of_gt`, `rawLevelModifiedVariance_eq_rawLevelVariance_add_sq`.
- `tendsto_rawLevelMean_nhdsGT`, `levelMean_eq_rawLevelMean_of_gt`, `levelMean_eq_of_isMinOn`,
  `levelMean_ge_min`, `levelMean_lt_of_gt`, `continuousWithinAt_levelMean_Ici`,
  `tendsto_rawLevelModifiedVariance_nhdsGT`,
  `levelModifiedVariance_eq_rawLevelModifiedVariance_of_gt`,
  `levelModifiedVariance_eq_zero_of_isMinOn`, `levelModifiedVariance_pos_of_gt`,
  `levelModifiedVariance_nonneg`, `continuousWithinAt_levelModifiedVariance_Ici`,
  `tendsto_rawLevelVariance_nhdsGT`, `levelVariance_eq_rawLevelVariance_of_gt`,
  `levelVariance_eq_zero_of_isMinOn`, `levelVariance_nonneg`,
  `continuousWithinAt_levelVariance_Ici`, `levelModifiedVariance_eq_levelVariance_add_sq`.
- `isMinOn_iff_levelMean_eq`, `isMinOn_iff_levelModifiedVariance_eq_zero`,
  `isMinOn_of_levelVariance_eq_zero_of_isRobustSet_sublevelSet`,
  `isMinOn_of_levelVariance_eq_zero_of_isConnected`, `zheng_variance_counterexample`.

## References

- S. H. Chew and Q. Zheng, *Integral Global Optimization*, Lecture Notes in Economics and
  Mathematical Systems, Springer, 1988, doi:10.1007/978-3-642-46623-6.
- Q. Zheng and D. Zhuang, *Integral global minimization: Algorithms, implementations and numerical
  tests*, J. Global Optim. **7** (1995), 421–454, doi:10.1007/bf01099651.
- R. Horst and H. Tuy, *Global Optimization*, Springer, 1996, doi:10.1007/978-3-662-03199-5.
-/

public section

noncomputable section

namespace PaperLib.Optimization.IntegralGlobal

open TopologicalSpace MeasureTheory Filter Set
open scoped Topology

/-! ### Sublevel sets -/

section SublevelSets

/-- The non-strict sublevel set $\{x \in S \mid f(x) \le c\}$ of a function `f` on `S` at level
`c`. -/
@[expose] def sublevelSet {α β : Type*} [LE β] (f : α → β) (S : Set α) (c : β) : Set α :=
  {x ∈ S | f x ≤ c}

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.sublevelSet`. -/
theorem sublevelSet_def {α β : Type*} [LE β] (f : α → β) (S : Set α) (c : β) :
    sublevelSet f S c = {x ∈ S | f x ≤ c} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.IntegralGlobal.sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {α β : Type*} [LE β] {f : α → β} {S : Set α} {c : β} {x : α} :
    x ∈ sublevelSet f S c ↔ x ∈ S ∧ f x ≤ c :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Optimization.IntegralGlobal.sublevelSet` in the level parameter. -/
theorem sublevelSet_mono {α β : Type*} [Preorder β] (f : α → β) (S : Set α) {c₁ c₂ : β}
    (hc : c₁ ≤ c₂) : sublevelSet f S c₁ ⊆ sublevelSet f S c₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hc⟩

/-- Every sublevel set `sublevelSet f S c` is a subset of `S`. -/
theorem sublevelSet_subset {α β : Type*} [LE β] (f : α → β) (S : Set α) (c : β) :
    sublevelSet f S c ⊆ S :=
  fun _ hx ↦ hx.1

/-- For a lower semicontinuous function `f` on `S`, every sublevel set at level `c ≤ cMax` is
compact whenever `sublevelSet f S cMax` is compact. -/
theorem isCompact_sublevelSet_of_le {α β : Type*} [TopologicalSpace α] [LinearOrder β]
    {f : α → β} {S : Set α} (hf_lsc : LowerSemicontinuousOn f S) {cMax c : β}
    (hK_comp : IsCompact (sublevelSet f S cMax)) (hc : c ≤ cMax) :
    IsCompact (sublevelSet f S c) := by
  have heq : sublevelSet f S c = sublevelSet f S cMax ∩ f ⁻¹' Set.Iic c := by
    ext x
    simp only [mem_sublevelSet_iff, mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun ⟨hxS, hfc⟩ ↦ ⟨⟨hxS, hfc.trans hc⟩, hfc⟩, fun ⟨⟨hxS, _⟩, hfc⟩ ↦ ⟨hxS, hfc⟩⟩
  rw [heq]
  exact (hf_lsc.mono (sublevelSet_subset f S cMax)).isCompact_inter_preimage_Iic hK_comp c

/-- In a Hausdorff topological measurable space with Borel sets measurable, every sublevel set at
level `c ≤ cMax` of a lower semicontinuous function is measurable whenever `sublevelSet f S cMax`
is compact. -/
theorem measurableSet_sublevelSet_of_le {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] [LinearOrder β] {f : α → β} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) {cMax c : β}
    (hK_comp : IsCompact (sublevelSet f S cMax)) (hc : c ≤ cMax) :
    MeasurableSet (sublevelSet f S c) :=
  (isCompact_sublevelSet_of_le hf_lsc hK_comp hc).measurableSet

end SublevelSets

/-! ### Raw and right-limit level-set moments -/

section LevelMomentDefs

variable {α : Type*} [MeasurableSpace α]

/-- The raw level-set mean $(\mu(H_c))^{-1} \int_{H_c} f \, d\mu$ on $H_c = \{x \in S \mid f(x)
\le c\}$ (returning `0` when $\mu(H_c) \in \{0, \infty\}$). -/
def rawLevelMean (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) : ℝ :=
  (μ.real (sublevelSet f S c))⁻¹ * ∫ x in sublevelSet f S c, f x ∂μ

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.rawLevelMean`. -/
theorem rawLevelMean_def (μ : Measure α) (f : α → ℝ) (S : Set α) :
    rawLevelMean μ f S =
      fun c ↦ (μ.real (sublevelSet f S c))⁻¹ * ∫ x in sublevelSet f S c, f x ∂μ := by
  ext c; rw [rawLevelMean]

/-- Pointwise evaluation formula for `PaperLib.Optimization.IntegralGlobal.rawLevelMean`. -/
@[simp, grind =]
theorem rawLevelMean_apply (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) :
    rawLevelMean μ f S c =
      (μ.real (sublevelSet f S c))⁻¹ * ∫ x in sublevelSet f S c, f x ∂μ := by
  rw [rawLevelMean]

/-- The raw level-set variance $(\mu(H_c))^{-1} \int_{H_c} (f(x) - M_0(c))^2 \, d\mu(x)$ on
$H_c = \{x \in S \mid f(x) \le c\}$. -/
def rawLevelVariance (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) : ℝ :=
  (μ.real (sublevelSet f S c))⁻¹ *
    ∫ x in sublevelSet f S c, (f x - rawLevelMean μ f S c) ^ 2 ∂μ

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.rawLevelVariance`. -/
theorem rawLevelVariance_def (μ : Measure α) (f : α → ℝ) (S : Set α) :
    rawLevelVariance μ f S =
      fun c ↦ (μ.real (sublevelSet f S c))⁻¹ *
        ∫ x in sublevelSet f S c, (f x - rawLevelMean μ f S c) ^ 2 ∂μ := by
  ext c; rw [rawLevelVariance]

/-- Pointwise evaluation formula for `PaperLib.Optimization.IntegralGlobal.rawLevelVariance`. -/
@[simp, grind =]
theorem rawLevelVariance_apply (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) :
    rawLevelVariance μ f S c =
      (μ.real (sublevelSet f S c))⁻¹ *
        ∫ x in sublevelSet f S c, (f x - rawLevelMean μ f S c) ^ 2 ∂μ := by
  rw [rawLevelVariance]

/-- The raw modified level-set variance $(\mu(H_c))^{-1} \int_{H_c} (f(x) - c)^2 \, d\mu(x)$ on
$H_c = \{x \in S \mid f(x) \le c\}$. -/
def rawLevelModifiedVariance (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) : ℝ :=
  (μ.real (sublevelSet f S c))⁻¹ * ∫ x in sublevelSet f S c, (f x - c) ^ 2 ∂μ

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.rawLevelModifiedVariance`. -/
theorem rawLevelModifiedVariance_def (μ : Measure α) (f : α → ℝ) (S : Set α) :
    rawLevelModifiedVariance μ f S =
      fun c ↦ (μ.real (sublevelSet f S c))⁻¹ * ∫ x in sublevelSet f S c, (f x - c) ^ 2 ∂μ := by
  ext c; rw [rawLevelModifiedVariance]

/-- Pointwise evaluation formula for
`PaperLib.Optimization.IntegralGlobal.rawLevelModifiedVariance`. -/
@[simp, grind =]
theorem rawLevelModifiedVariance_apply (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) :
    rawLevelModifiedVariance μ f S c =
      (μ.real (sublevelSet f S c))⁻¹ * ∫ x in sublevelSet f S c, (f x - c) ^ 2 ∂μ := by
  rw [rawLevelModifiedVariance]

/-- Zheng's level-set mean $M(c) := \lim_{t \to c^+} M_0(t)$ defined as the right-hand limit along
`𝓝[>] c`. -/
def levelMean (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] c) (fun t ↦ rawLevelMean μ f S t)

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.levelMean`. -/
theorem levelMean_def (μ : Measure α) (f : α → ℝ) (S : Set α) :
    levelMean μ f S = fun c ↦ Filter.limUnder (𝓝[>] c) (fun t ↦ rawLevelMean μ f S t) := by
  ext c; rw [levelMean]

/-- Pointwise evaluation formula for `PaperLib.Optimization.IntegralGlobal.levelMean`. -/
@[simp, grind =]
theorem levelMean_apply (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) :
    levelMean μ f S c = Filter.limUnder (𝓝[>] c) (fun t ↦ rawLevelMean μ f S t) := by
  rw [levelMean]

/-- Zheng's modified level-set variance
$V_1(c) := \lim_{t \to c^+} (\mu(H_t))^{-1} \int_{H_t} (f(x) - c)^2 \, d\mu(x)$. -/
def levelModifiedVariance (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] c)
    (fun t ↦ (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - c) ^ 2 ∂μ)

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.levelModifiedVariance`. -/
theorem levelModifiedVariance_def (μ : Measure α) (f : α → ℝ) (S : Set α) :
    levelModifiedVariance μ f S =
      fun c ↦ Filter.limUnder (𝓝[>] c)
        (fun t ↦ (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - c) ^ 2 ∂μ) := by
  ext c; rw [levelModifiedVariance]

/-- Pointwise evaluation formula for
`PaperLib.Optimization.IntegralGlobal.levelModifiedVariance`. -/
@[simp, grind =]
theorem levelModifiedVariance_apply (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) :
    levelModifiedVariance μ f S c =
      Filter.limUnder (𝓝[>] c)
        (fun t ↦ (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - c) ^ 2 ∂μ) := by
  rw [levelModifiedVariance]

/-- Zheng's level-set variance
$V(c) := \lim_{t \to c^+} (\mu(H_t))^{-1} \int_{H_t} (f(x) - M(c))^2 \, d\mu(x)$. -/
def levelVariance (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] c)
    (fun t ↦ (μ.real (sublevelSet f S t))⁻¹ *
      ∫ x in sublevelSet f S t, (f x - levelMean μ f S c) ^ 2 ∂μ)

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.levelVariance`. -/
theorem levelVariance_def (μ : Measure α) (f : α → ℝ) (S : Set α) :
    levelVariance μ f S =
      fun c ↦ Filter.limUnder (𝓝[>] c)
        (fun t ↦ (μ.real (sublevelSet f S t))⁻¹ *
          ∫ x in sublevelSet f S t, (f x - levelMean μ f S c) ^ 2 ∂μ) := by
  ext c; rw [levelVariance]

/-- Pointwise evaluation formula for `PaperLib.Optimization.IntegralGlobal.levelVariance`. -/
@[simp, grind =]
theorem levelVariance_apply (μ : Measure α) (f : α → ℝ) (S : Set α) (c : ℝ) :
    levelVariance μ f S c =
      Filter.limUnder (𝓝[>] c)
        (fun t ↦ (μ.real (sublevelSet f S t))⁻¹ *
          ∫ x in sublevelSet f S t, (f x - levelMean μ f S c) ^ 2 ∂μ) := by
  rw [levelVariance]

end LevelMomentDefs

/-! ### Well-posedness, integrability, and raw moment properties -/

section WellPosedness

/-- If `f` is lower semicontinuous on `S` and `sublevelSet f S cMax` is nonempty and compact, then
`f` attains its global minimum on `S` at some `xMin ∈ S` with `f xMin ≤ cMax`. -/
theorem exists_isMinOn_of_isCompact_sublevelSet {α β : Type*} [TopologicalSpace α]
    [LinearOrder β] {f : α → β} {S : Set α} (hf_lsc : LowerSemicontinuousOn f S) {cMax : β}
    (hK_ne : (sublevelSet f S cMax).Nonempty) (hK_comp : IsCompact (sublevelSet f S cMax)) :
    ∃ xMin ∈ S, IsMinOn f S xMin ∧ f xMin ≤ cMax := by
  obtain ⟨xMin, hxMin_K, hxMin_min⟩ :=
    (hf_lsc.mono (sublevelSet_subset f S cMax)).exists_isMinOn hK_ne hK_comp
  refine ⟨xMin, hxMin_K.1, fun x hx ↦ ?_, hxMin_K.2⟩
  by_cases hxc : f x ≤ cMax
  · exact hxMin_min ⟨hx, hxc⟩
  · exact hxMin_K.2.trans (le_of_not_ge hxc)

/-- If `f` is upper-robust on `S` and `f x₀ < c` for some `x₀ ∈ S`, then `sublevelSet f S c` has
strictly positive measure with respect to any open-positive measure. -/
theorem measure_sublevelSet_pos_of_gt {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [Preorder β] {μ : Measure α} [μ.IsOpenPosMeasure] {f : α → β} {S : Set α}
    (hf_urob : IsUpperRobustOn f S) {x₀ : α} (hx₀ : x₀ ∈ S) {c : β} (hfx₀ : f x₀ < c) :
    0 < μ (sublevelSet f S c) :=
  hf_urob.measure_sublevel_pos hx₀ hfx₀

/-- If `f` is lower semicontinuous on `S` and `sublevelSet f S cMax` is compact, then every
sublevel set `sublevelSet f S c` with `c ≤ cMax` has finite measure under any measure finite on
compacts. -/
theorem measure_sublevelSet_lt_top_of_le {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [LinearOrder β] {μ : Measure α} [IsFiniteMeasureOnCompacts μ] {f : α → β} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) {cMax c : β}
    (hK_comp : IsCompact (sublevelSet f S cMax)) (hc : c ≤ cMax) :
    μ (sublevelSet f S c) < ⊤ :=
  (isCompact_sublevelSet_of_le hf_lsc hK_comp hc).measure_lt_top

/-- Under the hypotheses of `measure_sublevelSet_pos_of_gt` and `measure_sublevelSet_lt_top_of_le`,
the real measure `μ.real (sublevelSet f S c)` is strictly positive for `f x₀ < c ≤ cMax`. -/
theorem measureReal_sublevelSet_pos_of_gt {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [LinearOrder β] {μ : Measure α} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {f : α → β} {S : Set α} (hf_lsc : LowerSemicontinuousOn f S)
    (hf_urob : IsUpperRobustOn f S) {cMax c : β} (hK_comp : IsCompact (sublevelSet f S cMax))
    {x₀ : α} (hx₀ : x₀ ∈ S) (hfx₀ : f x₀ < c) (hc : c ≤ cMax) :
    0 < μ.real (sublevelSet f S c) :=
  ENNReal.toReal_pos (measure_sublevelSet_pos_of_gt hf_urob hx₀ hfx₀).ne'
    (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hc).ne

/-- For a lower semicontinuous function `f : α → ℝ` on `S` with `sublevelSet f S cMax` compact and
any continuous `g : ℝ → ℝ`, the composition `x ↦ g (f x)` is integrable on `sublevelSet f S c` for
every `c ≤ cMax`. -/
theorem integrableOn_sublevelSet_of_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} {S : Set α} (hf_lsc : LowerSemicontinuousOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) (hc : c ≤ cMax) {g : ℝ → ℝ}
    (hg : Continuous g) :
    IntegrableOn (fun x ↦ g (f x)) (sublevelSet f S c) μ := by
  let H : Set α := sublevelSet f S c
  by_cases hH_ne : H.Nonempty
  · have hH_comp : IsCompact H := isCompact_sublevelSet_of_le hf_lsc hK_comp hc
    have hH_meas : MeasurableSet H := hH_comp.measurableSet
    have hf_sub_meas : Measurable (fun x : H ↦ f x.1) := by
      refine measurable_of_Iic fun r ↦ ?_
      have hpre :
          (fun x : H ↦ f x.1) ⁻¹' Set.Iic r = Subtype.val ⁻¹' sublevelSet f S (min c r) := by
        ext ⟨x, hxH⟩
        simp only [mem_preimage, mem_Iic, mem_sublevelSet_iff, le_min_iff]
        exact ⟨fun hfr ↦ ⟨hxH.1, hxH.2, hfr⟩, fun ⟨_, _, hfr⟩ ↦ hfr⟩
      rw [hpre]
      exact (measurableSet_sublevelSet_of_le hf_lsc hK_comp
        ((min_le_left c r).trans hc)).preimage measurable_subtype_coe
    let φ : H → ℝ := fun x ↦ g (f x.1)
    have hφ_meas : Measurable φ := hg.measurable.comp hf_sub_meas
    have hgf_meas : AEStronglyMeasurable (fun x ↦ g (f x)) (μ.restrict H) := by
      refine ((MeasurableEmbedding.subtype_coe hH_meas).stronglyMeasurable_extend
        hφ_meas.stronglyMeasurable
        (stronglyMeasurable_const (b := (0 : ℝ)))).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem hH_meas] with x hxH
      exact Subtype.val_injective.extend_apply φ (fun _ ↦ (0 : ℝ)) ⟨x, hxH⟩
    have hfin_rest : IsFiniteMeasure (μ.restrict H) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hc⟩
    obtain ⟨x₀, _, hx₀_min⟩ :=
      (hf_lsc.mono (sublevelSet_subset f S c)).exists_isMinOn hH_ne hH_comp
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (f x₀) c) hg.continuousOn
    refine Integrable.of_bound hgf_meas M ?_
    filter_upwards [ae_restrict_mem hH_meas] with x hxH
    exact hM (f x) ⟨hx₀_min hxH, hxH.2⟩
  · have hH_empty : sublevelSet f S c = ∅ := Set.not_nonempty_iff_eq_empty.mp hH_ne
    rw [hH_empty]; exact integrableOn_empty

end WellPosedness

section RawMoments

private lemma sublevel_positive_gap_integral_pos {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hc : c ≤ cMax) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_nonneg : ∀ y ≤ c, 0 ≤ φ y) {mid : ℝ} (hmid_gt : f xMin < mid) (hmid_lt : mid < c)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : ∀ y ≤ mid, δ ≤ φ y) :
    0 < ∫ x in sublevelSet f S c, φ (f x) ∂μ := by
  let H : Set α := sublevelSet f S c
  let U : Set α := interior {x ∈ S | f x < mid}
  have hU_ne : U.Nonempty := (hf_urob mid).interior_nonempty ⟨xMin, hxMin, hmid_gt⟩
  have hUH : U ⊆ H := fun x hxU ↦
    ⟨(interior_subset hxU).1, ((interior_subset hxU).2.trans hmid_lt).le⟩
  have hU_fin : μ U < ⊤ :=
    (measure_mono hUH).trans_lt (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hc)
  have hU_real_pos : 0 < μ.real U :=
    ENNReal.toReal_pos (isOpen_interior.measure_pos μ hU_ne).ne' hU_fin.ne
  have hint_H : IntegrableOn (fun x ↦ φ (f x)) H μ :=
    integrableOn_sublevelSet_of_le hf_lsc hK_comp hc hφ_cont
  have hlow : 0 < ∫ x in U, φ (f x) ∂μ := by
    calc
      0 < μ.real U * δ := mul_pos hU_real_pos hδ_pos
      _ = ∫ _ in U, δ ∂μ := by simp [smul_eq_mul]
      _ ≤ ∫ x in U, φ (f x) ∂μ :=
        setIntegral_mono_on (integrableOn_const hU_fin.ne) (hint_H.mono_set hUH)
          isOpen_interior.measurableSet fun x hxU ↦ hδ_le (f x) (interior_subset hxU).2.le
  refine hlow.trans_le (setIntegral_mono_set hint_H ?_ hUH.eventuallySubset)
  filter_upwards [ae_restrict_mem (measurableSet_sublevelSet_of_le hf_lsc hK_comp hc)] with x hxH
  exact hφ_nonneg (f x) hxH.2

/-- For `f xMin < c ≤ cMax` at a global minimizer `xMin ∈ S`, the raw level-set mean is bounded
below by `f xMin`. -/
theorem rawLevelMean_ge_min {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin : f xMin < c) (hc : c ≤ cMax) :
    f xMin ≤ rawLevelMean μ f S c := by
  let H : Set α := sublevelSet f S c
  have hm_pos : 0 < μ.real H :=
    measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin hc
  have hle : μ.real H * f xMin ≤ ∫ x in H, f x ∂μ := by
    calc
      μ.real H * f xMin = ∫ _ in H, f xMin ∂μ := by simp [smul_eq_mul]
      _ ≤ ∫ x in H, f x ∂μ :=
        setIntegral_mono_on
          (integrableOn_const (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hc).ne)
          (integrableOn_sublevelSet_of_le hf_lsc hK_comp hc continuous_id)
          (measurableSet_sublevelSet_of_le hf_lsc hK_comp hc) fun x hxH ↦ hmin hxH.1
  rw [rawLevelMean_apply]
  exact (le_inv_mul_iff₀ hm_pos).mpr hle

/-- For `f xMin < c ≤ cMax` at a global minimizer `xMin ∈ S`, the raw level-set mean is strictly
less than `c`. -/
theorem rawLevelMean_lt_of_gt {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hfxMin : f xMin < c) (hc : c ≤ cMax) :
    rawLevelMean μ f S c < c := by
  let H : Set α := sublevelSet f S c
  have hm_pos : 0 < μ.real H :=
    measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin hc
  let mid : ℝ := (f xMin + c) / 2
  have hmid_def : mid = (f xMin + c) / 2 := rfl
  let δ : ℝ := (c - f xMin) / 2
  have hδ_def : δ = (c - f xMin) / 2 := rfl
  have hgap : 0 < ∫ x in H, (c - f x) ∂μ :=
    sublevel_positive_gap_integral_pos hf_lsc hf_urob hK_comp hxMin hc
      (continuous_const.sub continuous_id) (fun _ hy ↦ sub_nonneg.mpr hy)
      (mid := mid) (by linarith [hmid_def]) (by linarith [hmid_def])
      (δ := δ) (by linarith [hδ_def]) (fun _ hy ↦ by linarith [hmid_def, hδ_def])
  have hint_c : IntegrableOn (fun _ : α ↦ c) H μ :=
    integrableOn_const (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hc).ne
  have hint_f : IntegrableOn f H μ := integrableOn_sublevelSet_of_le hf_lsc hK_comp hc continuous_id
  have hsub : ∫ x in H, (c - f x) ∂μ = μ.real H * c - ∫ x in H, f x ∂μ := by
    rw [integral_sub hint_c hint_f]
    simp [smul_eq_mul]
  rw [rawLevelMean_apply]
  exact (inv_mul_lt_iff₀ hm_pos).mpr (by linarith)

/-- For `f xMin < c ≤ cMax` at a global minimizer `xMin ∈ S`, the raw modified level-set variance
is strictly positive. -/
theorem rawLevelModifiedVariance_pos_of_gt {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hfxMin : f xMin < c) (hc : c ≤ cMax) :
    0 < rawLevelModifiedVariance μ f S c := by
  have hm_pos : 0 < μ.real (sublevelSet f S c) :=
    measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin hc
  let mid : ℝ := (f xMin + c) / 2
  have hmid_def : mid = (f xMin + c) / 2 := rfl
  let δ : ℝ := ((c - f xMin) / 2) ^ 2
  have hδ_def : δ = ((c - f xMin) / 2) ^ 2 := rfl
  have hgap : 0 < ∫ x in sublevelSet f S c, (f x - c) ^ 2 ∂μ :=
    sublevel_positive_gap_integral_pos hf_lsc hf_urob hK_comp hxMin hc
      (φ := fun y : ℝ ↦ (y - c) ^ 2) (by fun_prop) (fun _ _ ↦ sq_nonneg _)
      (mid := mid) (by linarith [hmid_def]) (by linarith [hmid_def])
      (δ := δ) (by rw [hδ_def]; exact sq_pos_of_pos (by linarith))
      (fun _ hy ↦ by rw [hδ_def]; nlinarith [hmid_def])
  rw [rawLevelModifiedVariance_apply]
  exact mul_pos (inv_pos.mpr hm_pos) hgap

/-- Parallel-axis identity for raw level-set moments: for `f xMin < c ≤ cMax`,
`rawLevelModifiedVariance μ f S c = rawLevelVariance μ f S c + (c - rawLevelMean μ f S c) ^ 2`. -/
theorem rawLevelModifiedVariance_eq_rawLevelVariance_add_sq {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hfxMin : f xMin < c) (hc : c ≤ cMax) :
    rawLevelModifiedVariance μ f S c =
      rawLevelVariance μ f S c + (c - rawLevelMean μ f S c) ^ 2 := by
  let H : Set α := sublevelSet f S c
  let barF : ℝ := rawLevelMean μ f S c
  have hm_pos : 0 < μ.real H :=
    measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin hc
  have hm_ne : μ.real H ≠ 0 := hm_pos.ne'
  have hH_fin : μ H < ⊤ := measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hc
  have hint_f : IntegrableOn f H μ := integrableOn_sublevelSet_of_le hf_lsc hK_comp hc continuous_id
  have hint_sq : IntegrableOn (fun x ↦ (f x - barF) ^ 2) H μ :=
    integrableOn_sublevelSet_of_le hf_lsc hK_comp hc
      (g := fun y : ℝ ↦ (y - barF) ^ 2) (by fun_prop)
  have hint_lin : IntegrableOn (fun x ↦ 2 * (barF - c) * (f x - barF)) H μ :=
    (hint_f.sub (integrableOn_const hH_fin.ne)).const_mul (2 * (barF - c))
  have hint_c : IntegrableOn (fun _ : α ↦ (barF - c) ^ 2) H μ := integrableOn_const hH_fin.ne
  have hexpand :
      ∫ x in H, (f x - c) ^ 2 ∂μ =
        ∫ x in H, ((f x - barF) ^ 2 + 2 * (barF - c) * (f x - barF) + (barF - c) ^ 2) ∂μ :=
    setIntegral_congr_fun (measurableSet_sublevelSet_of_le hf_lsc hK_comp hc) fun _ _ ↦ by ring
  have hadd1 :
      ∫ x in H, ((f x - barF) ^ 2 + 2 * (barF - c) * (f x - barF) + (barF - c) ^ 2) ∂μ =
        (∫ x in H, ((f x - barF) ^ 2 + 2 * (barF - c) * (f x - barF)) ∂μ) +
          ∫ _ in H, (barF - c) ^ 2 ∂μ :=
    integral_add (hint_sq.add hint_lin) hint_c
  have hadd2 :
      ∫ x in H, ((f x - barF) ^ 2 + 2 * (barF - c) * (f x - barF)) ∂μ =
        (∫ x in H, (f x - barF) ^ 2 ∂μ) + ∫ x in H, 2 * (barF - c) * (f x - barF) ∂μ :=
    integral_add hint_sq hint_lin
  have hcenter : ∫ x in H, (f x - barF) ∂μ = 0 := by
    rw [integral_sub hint_f (integrableOn_const hH_fin.ne)]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
      smul_eq_mul, barF, rawLevelMean_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, sub_self]
  rw [rawLevelModifiedVariance_apply, rawLevelVariance_apply, hexpand, hadd1, hadd2,
    integral_const_mul, hcenter, mul_zero, add_zero]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    smul_eq_mul]
  have hsq_eq : (barF - c) ^ 2 = (c - barF) ^ 2 := by ring
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul, hsq_eq]

end RawMoments

/-! ### Right-hand limits and right-continuity -/

section RightLimitsAndContinuity

private lemma continuousWithinAt_Ici_of_eventuallyEq_nhdsGT {g g₀ : ℝ → ℝ} {c : ℝ}
    (hev : ∀ᶠ t in 𝓝[>] c, g t = g₀ t) (htend : Tendsto g₀ (𝓝[>] c) (𝓝 (g c))) :
    ContinuousWithinAt g (Set.Ici c) c := by
  have hIci : Set.Ici c = insert c (Set.Ioi c) := by ext x; simp [le_iff_eq_or_lt]
  rw [ContinuousWithinAt, hIci, nhdsWithin_insert]
  exact tendsto_sup.mpr ⟨tendsto_pure_nhds g c, htend.congr' (hev.mono fun _ h ↦ h.symm)⟩

private lemma tendsto_measureReal_sublevelSet_nhdsGT_of_gt {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) (hc_lt : c < cMax) :
    Tendsto (fun t ↦ μ.real (sublevelSet f S t)) (𝓝[>] c) (𝓝 (μ.real (sublevelSet f S c))) := by
  let s : ℝ → Set α := fun r ↦ sublevelSet f S (min r cMax)
  have hs_meas : ∀ r > c, NullMeasurableSet (s r) μ := fun r _ ↦
    (measurableSet_sublevelSet_of_le hf_lsc hK_comp (min_le_right r cMax)).nullMeasurableSet
  have hs_mono : ∀ i j, c < i → i ≤ j → s i ⊆ s j := fun _ _ _ hij ↦
    sublevelSet_mono f S (min_le_min_right cMax hij)
  have hs_fin : ∃ r > c, μ (s r) ≠ ⊤ := by
    refine ⟨cMax, hc_lt, ?_⟩
    have heq : s cMax = sublevelSet f S cMax := by simp [s]
    rw [heq]
    exact (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp le_rfl).ne
  have hs_inter : (⋂ r > c, s r) = sublevelSet f S c := by
    ext x
    simp only [mem_iInter, mem_sublevelSet_iff, le_min_iff, s]
    refine ⟨fun h ↦ ⟨(h cMax hc_lt).1, ?_⟩,
      fun ⟨hxS, hfc⟩ r hr ↦ ⟨hxS, hfc.trans hr.le, hfc.trans hc_lt.le⟩⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min hc_lt hlt)
    linarith [(h r hr1).2.1, (lt_min_iff.mp hr2).2]
  have hmeas_tendsto :
      Tendsto (fun t ↦ μ (s t)) (𝓝[>] c) (𝓝 (μ (sublevelSet f S c))) := by
    rw [← hs_inter]; exact tendsto_measure_biInter_gt hs_meas hs_mono hs_fin
  have hmeas_tendsto' :
      Tendsto (fun t ↦ μ (sublevelSet f S t)) (𝓝[>] c) (𝓝 (μ (sublevelSet f S c))) := by
    refine hmeas_tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc_lt] with t ht
    simp [s, min_eq_left ht.2.le]
  exact (ENNReal.tendsto_toReal
    (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hc_lt.le).ne).comp hmeas_tendsto'

private lemma tendsto_sublevelAvg_nhdsGT_of_gt {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin : f xMin < c) (hc_lt : c < cMax) {g : ℝ → ℝ}
    (hg : Continuous g) :
    Tendsto (fun t ↦ (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, g (f x) ∂μ)
      (𝓝[>] c)
      (𝓝 ((μ.real (sublevelSet f S c))⁻¹ * ∫ x in sublevelSet f S c, g (f x) ∂μ)) := by
  have hm_tendsto := tendsto_measureReal_sublevelSet_nhdsGT_of_gt (μ := μ) hf_lsc hK_comp hc_lt
  have hm_pos : 0 < μ.real (sublevelSet f S c) :=
    measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin hc_lt.le
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (f xMin) cMax) hg.continuousOn
  let M' : ℝ := max M 0
  have hHc_meas : MeasurableSet (sublevelSet f S c) :=
    measurableSet_sublevelSet_of_le hf_lsc hK_comp hc_lt.le
  have hint_tendsto :
      Tendsto (fun t ↦ ∫ x in sublevelSet f S t, g (f x) ∂μ) (𝓝[>] c)
        (𝓝 (∫ x in sublevelSet f S c, g (f x) ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((hm_tendsto.sub (tendsto_const_nhds (x := μ.real (sublevelSet f S c)))).const_mul M'
        |>.trans_eq (by simp))
    filter_upwards [Ioo_mem_nhdsGT hc_lt] with t ht
    have hsub_ct : sublevelSet f S c ⊆ sublevelSet f S t := sublevelSet_mono f S ht.1.le
    have hint_t : IntegrableOn (fun x ↦ g (f x)) (sublevelSet f S t) μ :=
      integrableOn_sublevelSet_of_le hf_lsc hK_comp ht.2.le hg
    rw [(setIntegral_sdiff hHc_meas hint_t hsub_ct).symm]
    have hbound :
        ‖∫ x in (sublevelSet f S t \ sublevelSet f S c), g (f x) ∂μ‖ ≤
          M' * μ.real (sublevelSet f S t \ sublevelSet f S c) :=
      norm_setIntegral_le_of_norm_le_const
        ((measure_mono sdiff_subset).trans_lt
          (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp ht.2.le)) fun x hx ↦
        (hM (f x) ⟨hmin hx.1.1, hx.1.2.trans ht.2.le⟩).trans (le_max_left M 0)
    have hmeas_diff :
        μ.real (sublevelSet f S t \ sublevelSet f S c) =
          μ.real (sublevelSet f S t) - μ.real (sublevelSet f S c) :=
      measureReal_sdiff hsub_ct hHc_meas
        (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp ht.2.le).ne
    rwa [hmeas_diff] at hbound
  exact (hm_tendsto.inv₀ hm_pos.ne').mul hint_tendsto

private lemma tendsto_sublevelSqAvg_sub_nhdsGT {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax)
    {a : ℝ → ℝ} {a₀ : ℝ} (ha : Tendsto a (𝓝[>] c) (𝓝 a₀)) :
    Tendsto
      (fun t ↦
        (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - a t) ^ 2 ∂μ -
        (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - a₀) ^ 2 ∂μ)
      (𝓝[>] c) (𝓝 0) := by
  let K : ℝ := 2 * |a₀| + 1 + 2 * max |f xMin| |cMax|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (((tendsto_iff_norm_sub_tendsto_zero.mp ha).mul_const K).trans_eq (by simp))
  have ha_ev : ∀ᶠ t in 𝓝[>] c, ‖a t - a₀‖ ≤ 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp ha).eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [Ioo_mem_nhdsGT hc_lt, ha_ev] with t ht hat
  have hm_pos : 0 < μ.real (sublevelSet f S t) :=
    measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin
      (hfxMin_le.trans_lt ht.1) ht.2.le
  have hH_fin : μ (sublevelSet f S t) < ⊤ :=
    measure_sublevelSet_lt_top_of_le hf_lsc hK_comp ht.2.le
  have hint1 : IntegrableOn (fun x ↦ (f x - a t) ^ 2) (sublevelSet f S t) μ :=
    integrableOn_sublevelSet_of_le hf_lsc hK_comp ht.2.le
      (g := fun y : ℝ ↦ (y - a t) ^ 2) (by fun_prop)
  have hint2 : IntegrableOn (fun x ↦ (f x - a₀) ^ 2) (sublevelSet f S t) μ :=
    integrableOn_sublevelSet_of_le hf_lsc hK_comp ht.2.le
      (g := fun y : ℝ ↦ (y - a₀) ^ 2) (by fun_prop)
  have hdiff_eq :
      (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - a t) ^ 2 ∂μ -
        (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - a₀) ^ 2 ∂μ =
        (μ.real (sublevelSet f S t))⁻¹ *
          ∫ x in sublevelSet f S t, ((f x - a t) ^ 2 - (f x - a₀) ^ 2) ∂μ := by
    rw [← mul_sub, ← integral_sub hint1 hint2]
  rw [hdiff_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
  have hbound :
      ‖∫ x in sublevelSet f S t, ((f x - a t) ^ 2 - (f x - a₀) ^ 2) ∂μ‖ ≤
        (‖a t - a₀‖ * K) * μ.real (sublevelSet f S t) := by
    refine norm_setIntegral_le_of_norm_le_const hH_fin fun x hxH ↦ ?_
    have hfx_low : f xMin ≤ f x := hmin hxH.1
    have hfx_high : f x ≤ cMax := hxH.2.trans ht.2.le
    have hfx_abs : |f x| ≤ max |f xMin| |cMax| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (f xMin), le_max_left |f xMin| |cMax|],
        by linarith [le_abs_self cMax, le_max_right |f xMin| |cMax|]⟩
    have hat_abs : |a t| ≤ |a₀| + 1 := by
      have h1 : |a t| - |a₀| ≤ |a t - a₀| := abs_sub_abs_le_abs_sub (a t) a₀
      rw [Real.norm_eq_abs] at hat; linarith
    have hfac : (f x - a t) ^ 2 - (f x - a₀) ^ 2 = (a t - a₀) * (a t + a₀ - 2 * f x) := by ring
    rw [hfac, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have htri : |a t + a₀ - 2 * f x| ≤ |a t| + |a₀| + 2 * |f x| := by
      calc
        |a t + a₀ - 2 * f x| ≤ |a t + a₀| + |2 * f x| := abs_sub _ _
        _ ≤ (|a t| + |a₀|) + 2 * |f x| := by
          rw [abs_mul, Nat.abs_ofNat]; gcongr; exact abs_add_le _ _
    linarith [htri, hat_abs, hfx_abs]
  rw [← Real.norm_eq_abs]
  calc
    (μ.real (sublevelSet f S t))⁻¹ *
        ‖∫ x in sublevelSet f S t, ((f x - a t) ^ 2 - (f x - a₀) ^ 2) ∂μ‖ ≤
      (μ.real (sublevelSet f S t))⁻¹ * ((‖a t - a₀‖ * K) * μ.real (sublevelSet f S t)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hm_pos.le)
    _ = ‖a t - a₀‖ * K := by field_simp [hm_pos.ne']

private lemma tendsto_sqAvg_at_isMinOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hmin : IsMinOn f S xBar) (hfxBar : f xBar < cMax) :
    Tendsto
      (fun t ↦
        (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - f xBar) ^ 2 ∂μ)
      (𝓝[>] (f xBar)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (((tendsto_id.mono_left inf_le_left).sub (tendsto_const_nhds (x := f xBar))).pow 2
      |>.trans_eq (by simp)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hfxBar] with t ht
    have hm_pos : 0 < μ.real (sublevelSet f S t) :=
      measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxBar ht.1 ht.2.le
    exact mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (setIntegral_nonneg (measurableSet_sublevelSet_of_le hf_lsc hK_comp ht.2.le)
        fun _ _ ↦ sq_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT hfxBar] with t ht
    have hm_pos : 0 < μ.real (sublevelSet f S t) :=
      measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxBar ht.1 ht.2.le
    have hle : ∫ x in sublevelSet f S t, (f x - f xBar) ^ 2 ∂μ ≤
        μ.real (sublevelSet f S t) * (t - f xBar) ^ 2 := by
      calc
        ∫ x in sublevelSet f S t, (f x - f xBar) ^ 2 ∂μ ≤
            ∫ _ in sublevelSet f S t, (t - f xBar) ^ 2 ∂μ :=
          setIntegral_mono_on
            (integrableOn_sublevelSet_of_le hf_lsc hK_comp ht.2.le
              (g := fun y : ℝ ↦ (y - f xBar) ^ 2) (by fun_prop))
            (integrableOn_const (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp ht.2.le).ne)
            (measurableSet_sublevelSet_of_le hf_lsc hK_comp ht.2.le) fun x hxH ↦ by
              have h1 : 0 ≤ f x - f xBar := sub_nonneg.mpr (hmin hxH.1)
              have h2 : f x - f xBar ≤ t - f xBar := sub_le_sub_right hxH.2 (f xBar)
              nlinarith
        _ = μ.real (sublevelSet f S t) * (t - f xBar) ^ 2 := by simp [smul_eq_mul]
    exact (inv_mul_le_iff₀ hm_pos).mpr hle

/-- At a global minimizer `xBar ∈ S` with `f xBar < cMax`, `levelMean μ f S (f xBar) = f xBar`. -/
theorem levelMean_eq_of_isMinOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hmin : IsMinOn f S xBar) (hfxBar : f xBar < cMax) :
    levelMean μ f S (f xBar) = f xBar := by
  have htend : Tendsto (rawLevelMean μ f S) (𝓝[>] (f xBar)) (𝓝 (f xBar)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left inf_le_left) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hfxBar] with t ht
      exact rawLevelMean_ge_min hf_lsc hf_urob hK_comp hxBar hmin ht.1 ht.2.le
    · filter_upwards [Ioo_mem_nhdsGT hfxBar] with t ht
      exact (rawLevelMean_lt_of_gt hf_lsc hf_urob hK_comp hxBar ht.1 ht.2.le).le
  exact htend.limUnder_eq

/-- Right-hand limit of `rawLevelMean μ f S t` as `t → c⁺` for every `c ∈ [f xMin, cMax)`. -/
theorem tendsto_rawLevelMean_nhdsGT {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    Tendsto (rawLevelMean μ f S) (𝓝[>] c) (𝓝 (levelMean μ f S c)) := by
  by_cases hceq : c = f xMin
  · subst hceq
    rw [levelMean_eq_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left inf_le_left) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hc_lt] with t ht
      exact rawLevelMean_ge_min hf_lsc hf_urob hK_comp hxMin hmin ht.1 ht.2.le
    · filter_upwards [Ioo_mem_nhdsGT hc_lt] with t ht
      exact (rawLevelMean_lt_of_gt hf_lsc hf_urob hK_comp hxMin ht.1 ht.2.le).le
  · have hfxMin_lt : f xMin < c := lt_of_le_of_ne hfxMin_le (Ne.symm hceq)
    have htend := tendsto_sublevelAvg_nhdsGT_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
      hfxMin_lt hc_lt continuous_id
    have hlim : levelMean μ f S c = rawLevelMean μ f S c := htend.limUnder_eq
    rwa [hlim]

/-- For `f xMin < c < cMax`, `levelMean μ f S c` coincides with `rawLevelMean μ f S c`. -/
theorem levelMean_eq_rawLevelMean_of_gt {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin : f xMin < c) (hc_lt : c < cMax) :
    levelMean μ f S c = rawLevelMean μ f S c :=
  tendsto_nhds_unique
    (tendsto_rawLevelMean_nhdsGT hf_lsc hf_urob hK_comp hxMin hmin hfxMin.le hc_lt)
    (tendsto_sublevelAvg_nhdsGT_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hfxMin hc_lt
      continuous_id)

/-- For `f xMin ≤ c < cMax` at a global minimizer `xMin ∈ S`, `f xMin ≤ levelMean μ f S c`. -/
theorem levelMean_ge_min {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    f xMin ≤ levelMean μ f S c := by
  by_cases hceq : c = f xMin
  · subst hceq; rw [levelMean_eq_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt]
  · have hfxMin_lt : f xMin < c := lt_of_le_of_ne hfxMin_le (Ne.symm hceq)
    rw [levelMean_eq_rawLevelMean_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hc_lt]
    exact rawLevelMean_ge_min hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hc_lt.le

/-- For `f xMin < c < cMax` at a global minimizer `xMin ∈ S`, `levelMean μ f S c < c`. -/
theorem levelMean_lt_of_gt {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin : f xMin < c) (hc_lt : c < cMax) :
    levelMean μ f S c < c := by
  rw [levelMean_eq_rawLevelMean_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin hc_lt]
  exact rawLevelMean_lt_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin hc_lt.le

/-- Right-continuity of `levelMean μ f S` at every `c ∈ [f xMin, cMax)`. -/
theorem continuousWithinAt_levelMean_Ici {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    ContinuousWithinAt (levelMean μ f S) (Set.Ici c) c := by
  refine continuousWithinAt_Ici_of_eventuallyEq_nhdsGT ?_
    (tendsto_rawLevelMean_nhdsGT hf_lsc hf_urob hK_comp hxMin hmin hfxMin_le hc_lt)
  filter_upwards [Ioo_mem_nhdsGT hc_lt] with t ht
  exact levelMean_eq_rawLevelMean_of_gt hf_lsc hf_urob hK_comp hxMin hmin
    (hfxMin_le.trans_lt ht.1) ht.2

private lemma tendsto_modifiedIntegrandAvg_nhdsGT {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    Tendsto
      (fun t ↦ (μ.real (sublevelSet f S t))⁻¹ * ∫ x in sublevelSet f S t, (f x - c) ^ 2 ∂μ)
      (𝓝[>] c) (𝓝 (levelModifiedVariance μ f S c)) := by
  by_cases hceq : c = f xMin
  · subst hceq
    have htend := tendsto_sqAvg_at_isMinOn (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hc_lt
    have hlim : levelModifiedVariance μ f S (f xMin) = 0 := htend.limUnder_eq
    rwa [hlim]
  · have hfxMin_lt : f xMin < c := lt_of_le_of_ne hfxMin_le (Ne.symm hceq)
    have htend := tendsto_sublevelAvg_nhdsGT_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
      hfxMin_lt hc_lt (g := fun y : ℝ ↦ (y - c) ^ 2) (by fun_prop)
    have hlim : levelModifiedVariance μ f S c = rawLevelModifiedVariance μ f S c :=
      htend.limUnder_eq
    rwa [hlim]

/-- Right-hand limit of `rawLevelModifiedVariance μ f S t` as `t → c⁺` for every
`c ∈ [f xMin, cMax)`. -/
theorem tendsto_rawLevelModifiedVariance_nhdsGT {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    Tendsto (rawLevelModifiedVariance μ f S) (𝓝[>] c)
      (𝓝 (levelModifiedVariance μ f S c)) := by
  have hdiff := tendsto_sublevelSqAvg_sub_nhdsGT (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
    hfxMin_le hc_lt (tendsto_id.mono_left inf_le_left)
  have hbase := tendsto_modifiedIntegrandAvg_nhdsGT (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
    hfxMin_le hc_lt
  simpa [rawLevelModifiedVariance_def] using hdiff.add hbase

/-- For `f xMin < c < cMax`, `levelModifiedVariance μ f S c` coincides with
`rawLevelModifiedVariance μ f S c`. -/
theorem levelModifiedVariance_eq_rawLevelModifiedVariance_of_gt {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin : f xMin < c) (hc_lt : c < cMax) :
    levelModifiedVariance μ f S c = rawLevelModifiedVariance μ f S c := by
  rw [rawLevelModifiedVariance_apply]
  exact tendsto_nhds_unique
    (tendsto_modifiedIntegrandAvg_nhdsGT (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hfxMin.le
      hc_lt)
    (tendsto_sublevelAvg_nhdsGT_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hfxMin hc_lt
      (g := fun y : ℝ ↦ (y - c) ^ 2) (by fun_prop))

/-- At a global minimizer `xBar ∈ S` with `f xBar < cMax`,
`levelModifiedVariance μ f S (f xBar) = 0`. -/
theorem levelModifiedVariance_eq_zero_of_isMinOn {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hmin : IsMinOn f S xBar) (hfxBar : f xBar < cMax) :
    levelModifiedVariance μ f S (f xBar) = 0 :=
  (tendsto_sqAvg_at_isMinOn (μ := μ) hf_lsc hf_urob hK_comp hxBar hmin hfxBar).limUnder_eq

/-- For `f xMin < c < cMax` at a global minimizer `xMin ∈ S`,
`0 < levelModifiedVariance μ f S c`. -/
theorem levelModifiedVariance_pos_of_gt {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin : f xMin < c) (hc_lt : c < cMax) :
    0 < levelModifiedVariance μ f S c := by
  rw [levelModifiedVariance_eq_rawLevelModifiedVariance_of_gt hf_lsc hf_urob hK_comp hxMin hmin
    hfxMin hc_lt]
  exact rawLevelModifiedVariance_pos_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin hc_lt.le

/-- For `f xMin ≤ c < cMax` at a global minimizer `xMin ∈ S`,
`0 ≤ levelModifiedVariance μ f S c`. -/
theorem levelModifiedVariance_nonneg {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    0 ≤ levelModifiedVariance μ f S c := by
  by_cases hceq : c = f xMin
  · subst hceq
    rw [levelModifiedVariance_eq_zero_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt]
  · have hfxMin_lt : f xMin < c := lt_of_le_of_ne hfxMin_le (Ne.symm hceq)
    exact (levelModifiedVariance_pos_of_gt hf_lsc hf_urob hK_comp hxMin hmin
      hfxMin_lt hc_lt).le

/-- Right-continuity of `levelModifiedVariance μ f S` at every `c ∈ [f xMin, cMax)`. -/
theorem continuousWithinAt_levelModifiedVariance_Ici {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    ContinuousWithinAt (levelModifiedVariance μ f S) (Set.Ici c) c := by
  refine continuousWithinAt_Ici_of_eventuallyEq_nhdsGT ?_
    (tendsto_rawLevelModifiedVariance_nhdsGT hf_lsc hf_urob hK_comp hxMin hmin hfxMin_le hc_lt)
  filter_upwards [Ioo_mem_nhdsGT hc_lt] with t ht
  exact levelModifiedVariance_eq_rawLevelModifiedVariance_of_gt hf_lsc hf_urob hK_comp hxMin hmin
    (hfxMin_le.trans_lt ht.1) ht.2

private lemma tendsto_varianceIntegrandAvg_nhdsGT {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    Tendsto
      (fun t ↦
        (μ.real (sublevelSet f S t))⁻¹ *
          ∫ x in sublevelSet f S t, (f x - levelMean μ f S c) ^ 2 ∂μ)
      (𝓝[>] c) (𝓝 (levelVariance μ f S c)) := by
  by_cases hceq : c = f xMin
  · subst hceq
    have htend :
        Tendsto
          (fun t ↦
            (μ.real (sublevelSet f S t))⁻¹ *
              ∫ x in sublevelSet f S t, (f x - levelMean μ f S (f xMin)) ^ 2 ∂μ)
          (𝓝[>] (f xMin)) (𝓝 0) := by
      rw [levelMean_eq_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt]
      exact tendsto_sqAvg_at_isMinOn (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hc_lt
    have hlim : levelVariance μ f S (f xMin) = 0 := htend.limUnder_eq
    rwa [hlim]
  · have hfxMin_lt : f xMin < c := lt_of_le_of_ne hfxMin_le (Ne.symm hceq)
    have htend :
        Tendsto
          (fun t ↦
            (μ.real (sublevelSet f S t))⁻¹ *
              ∫ x in sublevelSet f S t, (f x - levelMean μ f S c) ^ 2 ∂μ)
          (𝓝[>] c) (𝓝 (rawLevelVariance μ f S c)) := by
      rw [levelMean_eq_rawLevelMean_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hc_lt]
      exact tendsto_sublevelAvg_nhdsGT_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
        hfxMin_lt hc_lt (g := fun y : ℝ ↦ (y - rawLevelMean μ f S c) ^ 2) (by fun_prop)
    have hlim : levelVariance μ f S c = rawLevelVariance μ f S c := htend.limUnder_eq
    rwa [hlim]

/-- Right-hand limit of `rawLevelVariance μ f S t` as `t → c⁺` for every `c ∈ [f xMin, cMax)`. -/
theorem tendsto_rawLevelVariance_nhdsGT {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    Tendsto (rawLevelVariance μ f S) (𝓝[>] c) (𝓝 (levelVariance μ f S c)) := by
  have hdiff := tendsto_sublevelSqAvg_sub_nhdsGT (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
    hfxMin_le hc_lt
    (tendsto_rawLevelMean_nhdsGT (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hfxMin_le hc_lt)
  have hbase := tendsto_varianceIntegrandAvg_nhdsGT (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
    hfxMin_le hc_lt
  simpa [rawLevelVariance_def] using hdiff.add hbase

/-- For `f xMin < c < cMax`, `levelVariance μ f S c` coincides with `rawLevelVariance μ f S c`. -/
theorem levelVariance_eq_rawLevelVariance_of_gt {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin : f xMin < c) (hc_lt : c < cMax) :
    levelVariance μ f S c = rawLevelVariance μ f S c := by
  rw [levelVariance_apply,
    levelMean_eq_rawLevelMean_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin hc_lt]
  exact (tendsto_sublevelAvg_nhdsGT_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
    hfxMin hc_lt (g := fun y : ℝ ↦ (y - rawLevelMean μ f S c) ^ 2) (by fun_prop)).limUnder_eq

/-- At a global minimizer `xBar ∈ S` with `f xBar < cMax`, `levelVariance μ f S (f xBar) = 0`. -/
theorem levelVariance_eq_zero_of_isMinOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hmin : IsMinOn f S xBar) (hfxBar : f xBar < cMax) :
    levelVariance μ f S (f xBar) = 0 := by
  rw [levelVariance_apply, levelMean_eq_of_isMinOn hf_lsc hf_urob hK_comp hxBar hmin hfxBar,
    ← levelModifiedVariance_apply,
    levelModifiedVariance_eq_zero_of_isMinOn hf_lsc hf_urob hK_comp hxBar hmin hfxBar]

/-- For `f xMin ≤ c < cMax` at a global minimizer `xMin ∈ S`, `0 ≤ levelVariance μ f S c`. -/
theorem levelVariance_nonneg {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    0 ≤ levelVariance μ f S c := by
  by_cases hceq : c = f xMin
  · subst hceq; rw [levelVariance_eq_zero_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt]
  · have hfxMin_lt : f xMin < c := lt_of_le_of_ne hfxMin_le (Ne.symm hceq)
    rw [levelVariance_eq_rawLevelVariance_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hc_lt,
      rawLevelVariance_apply]
    have hm_pos : 0 < μ.real (sublevelSet f S c) :=
      measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin_lt hc_lt.le
    exact mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (setIntegral_nonneg (measurableSet_sublevelSet_of_le hf_lsc hK_comp hc_lt.le)
        fun _ _ ↦ sq_nonneg _)

/-- Right-continuity of `levelVariance μ f S` at every `c ∈ [f xMin, cMax)`. -/
theorem continuousWithinAt_levelVariance_Ici {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    ContinuousWithinAt (levelVariance μ f S) (Set.Ici c) c := by
  refine continuousWithinAt_Ici_of_eventuallyEq_nhdsGT ?_
    (tendsto_rawLevelVariance_nhdsGT hf_lsc hf_urob hK_comp hxMin hmin hfxMin_le hc_lt)
  filter_upwards [Ioo_mem_nhdsGT hc_lt] with t ht
  exact levelVariance_eq_rawLevelVariance_of_gt hf_lsc hf_urob hK_comp hxMin hmin
    (hfxMin_le.trans_lt ht.1) ht.2

/-- Parallel-axis identity for right-limit level-set moments: for `f xMin ≤ c < cMax`,
`levelModifiedVariance μ f S c = levelVariance μ f S c + (c - levelMean μ f S c) ^ 2`. -/
theorem levelModifiedVariance_eq_levelVariance_add_sq {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_le : f xMin ≤ c) (hc_lt : c < cMax) :
    levelModifiedVariance μ f S c =
      levelVariance μ f S c + (c - levelMean μ f S c) ^ 2 := by
  by_cases hceq : c = f xMin
  · subst hceq
    rw [levelModifiedVariance_eq_zero_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt,
      levelVariance_eq_zero_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt,
      levelMean_eq_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt]
    ring
  · have hfxMin_lt : f xMin < c := lt_of_le_of_ne hfxMin_le (Ne.symm hceq)
    rw [levelModifiedVariance_eq_rawLevelModifiedVariance_of_gt hf_lsc hf_urob hK_comp hxMin hmin
        hfxMin_lt hc_lt,
      levelVariance_eq_rawLevelVariance_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hc_lt,
      levelMean_eq_rawLevelMean_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hc_lt]
    exact rawLevelModifiedVariance_eq_rawLevelVariance_add_sq hf_lsc hf_urob hK_comp hxMin
      hfxMin_lt hc_lt.le

end RightLimitsAndContinuity

/-! ### Zheng's level-set optimality theorem -/

section ZhengOptimality

private lemma exists_strict_minimizer_of_not_isMinOn {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {S : Set α} (hf_lsc : LowerSemicontinuousOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hfxBar : f xBar < cMax) (hnot : ¬ IsMinOn f S xBar) :
    ∃ xMin ∈ S, IsMinOn f S xMin ∧ f xMin < f xBar := by
  have hK_ne : (sublevelSet f S cMax).Nonempty := ⟨xBar, hxBar, hfxBar.le⟩
  obtain ⟨xMin, hxMin, hmin, _⟩ :=
    exists_isMinOn_of_isCompact_sublevelSet hf_lsc hK_ne hK_comp
  have hnot_all : ¬ ∀ x ∈ S, f xBar ≤ f x := hnot
  push Not at hnot_all
  obtain ⟨x₀, hx₀, hfx₀⟩ := hnot_all
  exact ⟨xMin, hxMin, hmin, (hmin hx₀).trans_lt hfx₀⟩

private lemma sublevel_sq_integral_eq_zero_of_levelVariance_eq_zero {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α]
    {μ : Measure α} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin xBar : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hfxMin_lt : f xMin < f xBar) (hfxBar : f xBar < cMax)
    (hvar : levelVariance μ f S (f xBar) = 0) :
    ∫ x in sublevelSet f S (f xBar), (f x - levelMean μ f S (f xBar)) ^ 2 ∂μ = 0 := by
  have hvar_raw : rawLevelVariance μ f S (f xBar) = 0 := by
    rw [← levelVariance_eq_rawLevelVariance_of_gt hf_lsc hf_urob hK_comp hxMin hmin
      hfxMin_lt hfxBar]
    exact hvar
  have hm_eq_raw : levelMean μ f S (f xBar) = rawLevelMean μ f S (f xBar) :=
    levelMean_eq_rawLevelMean_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hfxBar
  have hmH_pos : 0 < μ.real (sublevelSet f S (f xBar)) :=
    measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin hfxMin_lt hfxBar.le
  rw [hm_eq_raw]
  exact (mul_eq_zero.mp hvar_raw).resolve_left (inv_ne_zero hmH_pos.ne')

/-- **Zheng's level-set mean optimality theorem**: under standing assumptions on `(α, μ, S, f)`,
a candidate point `xBar ∈ S` with `f xBar < cMax` is a global minimizer of `f` on `S` if and only
if `levelMean μ f S (f xBar) = f xBar`. -/
theorem isMinOn_iff_levelMean_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hfxBar : f xBar < cMax) :
    IsMinOn f S xBar ↔ levelMean μ f S (f xBar) = f xBar := by
  refine ⟨fun hmin ↦ levelMean_eq_of_isMinOn hf_lsc hf_urob hK_comp hxBar hmin hfxBar,
    fun hmean ↦ ?_⟩
  by_contra hnot
  obtain ⟨xMin, hxMin, hmin, hfxMin_lt⟩ :=
    exists_strict_minimizer_of_not_isMinOn hf_lsc hK_comp hxBar hfxBar hnot
  have hlt := levelMean_lt_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hfxBar
  linarith

/-- **Zheng's modified level-set variance optimality theorem**: under standing assumptions on
`(α, μ, S, f)`, a candidate point `xBar ∈ S` with `f xBar < cMax` is a global minimizer of `f` on
`S` if and only if `levelModifiedVariance μ f S (f xBar) = 0`. -/
theorem isMinOn_iff_levelModifiedVariance_eq_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hfxBar : f xBar < cMax) :
    IsMinOn f S xBar ↔ levelModifiedVariance μ f S (f xBar) = 0 := by
  refine ⟨fun hmin ↦
    levelModifiedVariance_eq_zero_of_isMinOn hf_lsc hf_urob hK_comp hxBar hmin hfxBar,
    fun hvar ↦ ?_⟩
  by_contra hnot
  obtain ⟨xMin, hxMin, hmin, hfxMin_lt⟩ :=
    exists_strict_minimizer_of_not_isMinOn hf_lsc hK_comp hxBar hfxBar hnot
  have hpos := levelModifiedVariance_pos_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
    hfxMin_lt hfxBar
  linarith

/-- **Zheng's level-set variance sufficiency under robust sublevel set**: if `sublevelSet f S
(f xBar)` is robust and `f` is continuous within `S` at `xBar`, then `levelVariance μ f S (f xBar)
= 0` implies `IsMinOn f S xBar`. -/
theorem isMinOn_of_levelVariance_eq_zero_of_isRobustSet_sublevelSet {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α]
    {μ : Measure α} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hfxBar : f xBar < cMax) (hH_rob : IsRobustSet (sublevelSet f S (f xBar)))
    (hf_cont : ContinuousWithinAt f S xBar) (hvar : levelVariance μ f S (f xBar) = 0) :
    IsMinOn f S xBar := by
  by_contra hnot
  obtain ⟨xMin, hxMin, hmin, hfxMin_lt⟩ :=
    exists_strict_minimizer_of_not_isMinOn hf_lsc hK_comp hxBar hfxBar hnot
  let c : ℝ := f xBar
  let H : Set α := sublevelSet f S c
  let m : ℝ := levelMean μ f S c
  have hm_lt : m < c := levelMean_lt_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hfxBar
  have hint_zero : ∫ x in H, (f x - m) ^ 2 ∂μ = 0 :=
    sublevel_sq_integral_eq_zero_of_levelVariance_eq_zero hf_lsc hf_urob hK_comp hxMin hmin
      hfxMin_lt hfxBar hvar
  let ε : ℝ := (c - m) / 2
  have hε_def : ε = (c - m) / 2 := rfl
  have hε_pos : 0 < ε := by linarith
  have hnhds : ∀ᶠ x in 𝓝[S] xBar, f x ∈ Set.Ioo (c - ε) (c + ε) :=
    hf_cont (Ioo_mem_nhds (by linarith) (by linarith))
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hnhds
  obtain ⟨V, hV_sub, hV_open, hxBar_V⟩ := hnhds
  have hHV_fin : μ (H ∩ V) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt
      (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hfxBar.le)
  have hHV_real_pos : 0 < μ.real (H ∩ V) :=
    ENNReal.toReal_pos
      ((hH_rob.inter_isOpen hV_open).measure_pos ⟨xBar, ⟨hxBar, le_rfl⟩, hxBar_V⟩).ne' hHV_fin.ne
  have hint_H : IntegrableOn (fun x ↦ (f x - m) ^ 2) H μ :=
    integrableOn_sublevelSet_of_le hf_lsc hK_comp hfxBar.le
      (g := fun y : ℝ ↦ (y - m) ^ 2) (by fun_prop)
  have hlow : 0 < ∫ x in H ∩ V, (f x - m) ^ 2 ∂μ := by
    calc
      0 < μ.real (H ∩ V) * ε ^ 2 := mul_pos hHV_real_pos (sq_pos_of_pos hε_pos)
      _ = ∫ _ in H ∩ V, ε ^ 2 ∂μ := by simp [smul_eq_mul]
      _ ≤ ∫ x in H ∩ V, (f x - m) ^ 2 ∂μ :=
        setIntegral_mono_on (integrableOn_const hHV_fin.ne) (hint_H.mono_set inter_subset_left)
          ((measurableSet_sublevelSet_of_le hf_lsc hK_comp hfxBar.le).inter hV_open.measurableSet)
          fun x ⟨hxH, hxV⟩ ↦ by
            have hfx_gt : c - ε < f x := (hV_sub x hxV hxH.1).1
            have hdiff : ε ≤ f x - m := by linarith
            nlinarith [hdiff, hε_pos]
  have hle_H : ∫ x in H ∩ V, (f x - m) ^ 2 ∂μ ≤ ∫ x in H, (f x - m) ^ 2 ∂μ :=
    setIntegral_mono_set hint_H (Eventually.of_forall fun _ ↦ sq_nonneg _)
      inter_subset_left.eventuallySubset
  linarith

/-- **Zheng's level-set variance sufficiency on connected robust sets**: if `S` is robust and
connected and `f` is continuous on `S`, then `levelVariance μ f S (f xBar) = 0` implies
`IsMinOn f S xBar`. -/
theorem isMinOn_of_levelVariance_eq_zero_of_isConnected {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {S : Set α} (hS_rob : IsRobustSet S)
    (hS_conn : IsConnected S) {f : α → ℝ} (hf_cont : ContinuousOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xBar : α} (hxBar : xBar ∈ S)
    (hfxBar : f xBar < cMax) (hvar : levelVariance μ f S (f xBar) = 0) :
    IsMinOn f S xBar := by
  have hf_lsc : LowerSemicontinuousOn f S := hf_cont.lowerSemicontinuousOn
  have hf_urob : IsUpperRobustOn f S := hS_rob.isUpperRobustOn_of_continuousOn hf_cont
  by_contra hnot
  obtain ⟨xMin, hxMin, hmin, hfxMin_lt⟩ :=
    exists_strict_minimizer_of_not_isMinOn hf_lsc hK_comp hxBar hfxBar hnot
  let c : ℝ := f xBar
  let H : Set α := sublevelSet f S c
  let m : ℝ := levelMean μ f S c
  have hm_lt : m < c := levelMean_lt_of_gt hf_lsc hf_urob hK_comp hxMin hmin hfxMin_lt hfxBar
  have hint_zero : ∫ x in H, (f x - m) ^ 2 ∂μ = 0 :=
    sublevel_sq_integral_eq_zero_of_levelVariance_eq_zero hf_lsc hf_urob hK_comp hxMin hmin
      hfxMin_lt hfxBar hvar
  let low : ℝ := max (f xMin) m
  have hlow_lt : low < c := max_lt hfxMin_lt hm_lt
  let y₀ : ℝ := (low + c) / 2
  have hy₀_def : y₀ = (low + c) / 2 := rfl
  obtain ⟨z, hzS, hfz⟩ := hS_conn.isPreconnected.intermediate_value hxMin hxBar hf_cont
    ⟨by linarith [le_max_left (f xMin) m], by linarith⟩
  let η : ℝ := (c - low) / 4
  have hη_def : η = (c - low) / 4 := rfl
  have hη_pos : 0 < η := by linarith
  have hnhds : ∀ᶠ x in 𝓝[S] z, f x ∈ Set.Ioo (y₀ - η) (y₀ + η) := by
    have hcont_z : Tendsto f (𝓝[S] z) (𝓝 (f z)) := hf_cont z hzS
    rw [hfz, ← hy₀_def] at hcont_z
    exact hcont_z (Ioo_mem_nhds (by linarith) (by linarith))
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hnhds
  obtain ⟨V, hV_sub, hV_open, hzV⟩ := hnhds
  have hVS_sub_H : V ∩ S ⊆ H := fun x ⟨hxV, hxS⟩ ↦ ⟨hxS, by linarith [(hV_sub x hxV hxS).2]⟩
  have hVS_meas : MeasurableSet (V ∩ S) := by
    have heq : V ∩ S = V ∩ H := by
      ext x; exact ⟨fun hx ↦ ⟨hx.1, hVS_sub_H hx⟩, fun ⟨hxV, hxH⟩ ↦ ⟨hxV, hxH.1⟩⟩
    rw [heq]
    exact hV_open.measurableSet.inter (measurableSet_sublevelSet_of_le hf_lsc hK_comp hfxBar.le)
  have hVS_fin : μ (V ∩ S) < ⊤ :=
    (measure_mono hVS_sub_H).trans_lt (measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hfxBar.le)
  have hVS_real_pos : 0 < μ.real (V ∩ S) :=
    ENNReal.toReal_pos
      ((isOpen_inter_isRobustSet hV_open hS_rob).measure_pos ⟨z, hzV, hzS⟩).ne' hVS_fin.ne
  have hint_H : IntegrableOn (fun x ↦ (f x - m) ^ 2) H μ :=
    integrableOn_sublevelSet_of_le hf_lsc hK_comp hfxBar.le
      (g := fun y : ℝ ↦ (y - m) ^ 2) (by fun_prop)
  have hlow_int : 0 < ∫ x in V ∩ S, (f x - m) ^ 2 ∂μ := by
    calc
      0 < μ.real (V ∩ S) * η ^ 2 := mul_pos hVS_real_pos (sq_pos_of_pos hη_pos)
      _ = ∫ _ in V ∩ S, η ^ 2 ∂μ := by simp [smul_eq_mul]
      _ ≤ ∫ x in V ∩ S, (f x - m) ^ 2 ∂μ :=
        setIntegral_mono_on (integrableOn_const hVS_fin.ne) (hint_H.mono_set hVS_sub_H) hVS_meas
          fun x ⟨hxV, hxS⟩ ↦ by
            have hfx_gt : y₀ - η < f x := (hV_sub x hxV hxS).1
            have hm_le : m ≤ low := le_max_right (f xMin) m
            have hdiff : η ≤ f x - m := by linarith
            nlinarith [hdiff, hη_pos]
  have hle_H : ∫ x in V ∩ S, (f x - m) ^ 2 ∂μ ≤ ∫ x in H, (f x - m) ^ 2 ∂μ :=
    setIntegral_mono_set hint_H (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hVS_sub_H.eventuallySubset
  linarith

end ZhengOptimality

/-! ### Concrete counterexample separating level variance from modified variance -/

section Witnesses

/-- **Zheng's level-set variance counterexample**: on `S := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2`
endowed with Lebesgue `volume` and `f x := max 0 x ^ 2` at `xBar = 1`, `S` is compact, closed,
and robust, `f` is continuous, `1 ∈ S`, `levelMean volume f S 1 = 0`, and
`levelVariance volume f S 1 = 0`, yet `1` is not a global minimizer on `S` (since `f (-2) = 0 < 1
= f 1`), while `levelModifiedVariance volume f S 1 = 1 > 0` detects non-optimality. -/
theorem zheng_variance_counterexample :
    let S : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2
    let f : ℝ → ℝ := fun x ↦ max 0 x ^ 2
    IsCompact S ∧ IsClosed S ∧ IsRobustSet S ∧ Continuous f ∧ (1 : ℝ) ∈ S ∧
      levelMean volume f S 1 = 0 ∧
      levelVariance volume f S 1 = 0 ∧
      levelModifiedVariance volume f S 1 = 1 ∧
      ¬ IsMinOn f S 1 := by
  intro S f
  have hS_comp : IsCompact S := isCompact_Icc.union isCompact_Icc
  have hS_closed : IsClosed S := isClosed_Icc.union isClosed_Icc
  have hS_rob : IsRobustSet S :=
    (isRobustSet_Icc (by norm_num)).union (isRobustSet_Icc (by norm_num))
  have hf_cont : Continuous f := (continuous_const.max continuous_id).pow 2
  have h1S : (1 : ℝ) ∈ S := Or.inr ⟨le_rfl, by norm_num⟩
  have hnot_min : ¬ IsMinOn f S 1 := by
    intro hmin
    have hle : f 1 ≤ f (-2) := hmin (Or.inl ⟨le_rfl, by norm_num⟩)
    have hf1 : f 1 = 1 := by simp [f]
    have hfm2 : f (-2) = 0 := by simp [f]
    linarith
  let A : Set ℝ := Set.Icc (-2 : ℝ) (-1)
  have hA_real : volume.real A = 1 := by simp [A, Real.volume_real_Icc]; norm_num
  have hsub_eq : ∀ t ∈ Set.Ioo (1 : ℝ) 4, sublevelSet f S t = A ∪ Set.Icc 1 (Real.sqrt t) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hsqrt_lt : Real.sqrt t < 2 := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h4]; exact Real.sqrt_lt_sqrt ht_pos.le ht.2
    ext x
    simp only [mem_sublevelSet_iff, mem_union, mem_Icc, S, A, f]
    constructor
    · rintro ⟨hxA | hxB, hfx⟩
      · exact Or.inl hxA
      · refine Or.inr ⟨hxB.1, ?_⟩
        have hmax : max (0 : ℝ) x = x := max_eq_right (by linarith [hxB.1])
        rw [hmax] at hfx
        exact (Real.le_sqrt (by linarith [hxB.1]) ht_pos.le).mpr hfx
    · rintro (hxA | hxB)
      · refine ⟨Or.inl hxA, ?_⟩
        have hmax : max (0 : ℝ) x = 0 := max_eq_left (by linarith [hxA.2])
        rw [hmax]; linarith
      · refine ⟨Or.inr ⟨hxB.1, hxB.2.trans hsqrt_lt.le⟩, ?_⟩
        have hmax : max (0 : ℝ) x = x := max_eq_right (by linarith [hxB.1])
        rw [hmax]; exact (Real.le_sqrt (by linarith [hxB.1]) ht_pos.le).mp hxB.2
  have hdisj : ∀ t ∈ Set.Ioo (1 : ℝ) 4, Disjoint A (Set.Icc 1 (Real.sqrt t)) := by
    intro t _; rw [Set.disjoint_left]; intro x hxA hxB; linarith [hxA.2, hxB.1]
  have hB_real :
      ∀ t ∈ Set.Ioo (1 : ℝ) 4, volume.real (Set.Icc 1 (Real.sqrt t)) = Real.sqrt t - 1 := by
    intro t ht
    have hsqrt_gt : 1 < Real.sqrt t := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ht.1
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  have hvol_eq : ∀ t ∈ Set.Ioo (1 : ℝ) 4, volume.real (sublevelSet f S t) = Real.sqrt t := by
    intro t ht
    rw [hsub_eq t ht,
      measureReal_union (hdisj t ht) measurableSet_Icc measure_Icc_lt_top.ne measure_Icc_lt_top.ne,
      hA_real, hB_real t ht]
    ring
  have hsqrt_tendsto : Tendsto Real.sqrt (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto (1 : ℝ)).mono_left
      (inf_le_left : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    rwa [Real.sqrt_one] at h
  have hvol_tendsto : Tendsto (fun t ↦ volume.real (sublevelSet f S t)) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    hsqrt_tendsto.congr' (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 4))
      fun t ht ↦ (hvol_eq t ht).symm)
  have hf_on_A : ∀ x ∈ A, f x = 0 := fun x hxA ↦ by
    have hmax : max (0 : ℝ) x = 0 := max_eq_left (by linarith [hxA.2]); simp [f, hmax]
  have hf_bound_B : ∀ t ∈ Set.Ioo (1 : ℝ) 4, ∀ x ∈ Set.Icc 1 (Real.sqrt t), 1 ≤ f x ∧ f x ≤ t := by
    intro t ht x hxB
    have hmax : max (0 : ℝ) x = x := max_eq_right (by linarith [hxB.1])
    have hsq : x ^ 2 ≤ Real.sqrt t ^ 2 := pow_le_pow_left₀ (by linarith [hxB.1]) hxB.2 2
    rw [Real.sq_sqrt (by linarith [ht.1])] at hsq; simp only [f, hmax]
    exact ⟨by nlinarith [hxB.1], hsq⟩
  have hsplit_int :
      ∀ {φ : ℝ → ℝ}, Continuous φ → ∀ (cA : ℝ), (∀ x ∈ A, φ x = cA) →
        ∀ t ∈ Set.Ioo (1 : ℝ) 4,
          ∫ x in sublevelSet f S t, φ x = cA + ∫ x in Set.Icc 1 (Real.sqrt t), φ x := by
    intro φ hφ cA hcA t ht
    have hint_A : ∫ x in A, φ x = cA := by
      rw [setIntegral_congr_fun measurableSet_Icc fun x hxA ↦ hcA x hxA]; simp; ring
    rw [hsub_eq t ht, setIntegral_union (hdisj t ht) measurableSet_Icc
      (hφ.continuousOn.integrableOn_compact isCompact_Icc)
      (hφ.continuousOn.integrableOn_compact isCompact_Icc), hint_A]
  have hB_int_le :
      ∀ {φ : ℝ → ℝ}, Continuous φ → ∀ {M : ℝ} {t : ℝ}, t ∈ Set.Ioo (1 : ℝ) 4 →
        (∀ x ∈ Set.Icc 1 (Real.sqrt t), φ x ≤ M) →
        ∫ x in Set.Icc 1 (Real.sqrt t), φ x ≤ M * (Real.sqrt t - 1) := by
    intro φ hφ M t ht hle
    calc
      ∫ x in Set.Icc 1 (Real.sqrt t), φ x ≤ ∫ _ in Set.Icc 1 (Real.sqrt t), M :=
        setIntegral_mono_on (hφ.continuousOn.integrableOn_compact isCompact_Icc)
          (integrableOn_const (by simp)) measurableSet_Icc hle
      _ = M * (Real.sqrt t - 1) := by simp [smul_eq_mul, hB_real t ht, mul_comm]
  have hnonneg_int : ∀ {φ : ℝ → ℝ} {t : ℝ}, ∫ x in sublevelSet f S t, φ x ^ 2 ≥ 0 :=
    fun {_ t} ↦ setIntegral_nonneg
      (hS_closed.measurableSet.inter (hf_cont.measurable measurableSet_Iic)) fun _ _ ↦ sq_nonneg _
  have hmean_tendsto : Tendsto (rawLevelMean volume f S) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hint_tendsto : Tendsto (fun t ↦ ∫ x in sublevelSet f S t, f x) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ hnonneg_int) ?_
        ((tendsto_id.mono_left inf_le_left).mul
          (hsqrt_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))) |>.trans_eq (by norm_num))
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 4)] with t ht
      rw [hsplit_int hf_cont 0 hf_on_A t ht, zero_add]
      exact hB_int_le hf_cont ht fun x hxB ↦ (hf_bound_B t ht x hxB).2
    simpa [rawLevelMean_def] using (hvol_tendsto.inv₀ one_ne_zero).mul hint_tendsto
  have hmean_eq : levelMean volume f S 1 = 0 := hmean_tendsto.limUnder_eq
  have hvar_tendsto :
      Tendsto
        (fun t ↦ (volume.real (sublevelSet f S t))⁻¹ *
          ∫ x in sublevelSet f S t, (f x - levelMean volume f S 1) ^ 2)
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    rw [hmean_eq]
    have hcont_sq : Continuous (fun x ↦ (f x - 0) ^ 2) := (hf_cont.sub continuous_const).pow 2
    have hint_tendsto :
        Tendsto (fun t ↦ ∫ x in sublevelSet f S t, (f x - 0) ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ hnonneg_int) ?_
        (((tendsto_id.mono_left inf_le_left).pow 2).mul
          (hsqrt_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))) |>.trans_eq (by norm_num))
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 4)] with t ht
      rw [hsplit_int hcont_sq 0 (fun x hxA ↦ by simp [hf_on_A x hxA]) t ht, zero_add]
      refine hB_int_le hcont_sq ht fun x hxB ↦ ?_
      have hb := hf_bound_B t ht x hxB
      change (f x - 0) ^ 2 ≤ t ^ 2; nlinarith [hb.1, hb.2]
    simpa using (hvol_tendsto.inv₀ one_ne_zero).mul hint_tendsto
  have hvar_eq : levelVariance volume f S 1 = 0 := hvar_tendsto.limUnder_eq
  have hmod_tendsto :
      Tendsto
        (fun t ↦ (volume.real (sublevelSet f S t))⁻¹ *
          ∫ x in sublevelSet f S t, (f x - 1) ^ 2)
        (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hcont_sq : Continuous (fun x ↦ (f x - 1) ^ 2) := (hf_cont.sub continuous_const).pow 2
    have hint_tendsto :
        Tendsto (fun t ↦ ∫ x in sublevelSet f S t, (f x - 1) ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((((tendsto_id.mono_left inf_le_left).sub
              (tendsto_const_nhds (x := (1 : ℝ)))).pow 2).mul
            (hsqrt_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))))
          |>.trans_eq (by norm_num)) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 4)] with t ht
        rw [hsplit_int hcont_sq 1 (fun x hxA ↦ by simp [hf_on_A x hxA]) t ht]
        linarith [setIntegral_nonneg (μ := volume) (s := Set.Icc 1 (Real.sqrt t))
          measurableSet_Icc fun x _ ↦ sq_nonneg (f x - 1)]
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 4)] with t ht
        rw [hsplit_int hcont_sq 1 (fun x hxA ↦ by simp [hf_on_A x hxA]) t ht]
        have hB_le : ∫ x in Set.Icc 1 (Real.sqrt t), (f x - 1) ^ 2 ≤
            (t - 1) ^ 2 * (Real.sqrt t - 1) := by
          refine hB_int_le hcont_sq ht fun x hxB ↦ ?_
          have hb := hf_bound_B t ht x hxB; nlinarith
        simpa [id_eq] using add_le_add_left hB_le 1
    simpa using (hvol_tendsto.inv₀ one_ne_zero).mul hint_tendsto
  have hmod_eq : levelModifiedVariance volume f S 1 = 1 := hmod_tendsto.limUnder_eq
  exact ⟨hS_comp, hS_closed, hS_rob, hf_cont, h1S, hmean_eq, hvar_eq, hmod_eq, hnot_min⟩

end Witnesses

end PaperLib.Optimization.IntegralGlobal
