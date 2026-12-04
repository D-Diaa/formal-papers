module

public import PaperLib.Probability.Cdf.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.StochasticOrder

/-!
# Probability Boxes, Error Bands, Interval Bounds, and Propagated Operations

This module develops the foundational theory of real probability boxes (**p-boxes**) in the sense
of Ferson, Kreinovich, Ginzburg, Myers, and Sentz, bridged directly to `ProbabilityTheory.IsCdf`
(`PaperLib.Probability.Cdf.Basic`), `ProbabilityTheory.cdf`, and first-order stochastic order:

1. **Core `PBox` structure and credal membership**: `PaperLib.ProbabilityTheory.PBox` pairs
   lower and upper cumulative distribution functions `lo, hi : ℝ → ℝ` satisfying `lo x ≤ hi x`
   everywhere; `PaperLib.ProbabilityTheory.PBox.mem` defines membership of a Borel measure
   `μ : Measure ℝ` by pointwise sandwiching `B.lo x ≤ cdf μ x ≤ B.hi x`.
2. **Degenerate CDF embedding and truncated Kolmogorov–Smirnov / $L^1$ error bands**:
   `PaperLib.ProbabilityTheory.PBox.ofCdf` embeds any `ProbabilityTheory.IsCdf` function as a
   singleton p-box; `PaperLib.ProbabilityTheory.PBox.ofErrorBand` constructs the truncated
   `[a, b]` error band around `F` of radius `r ≥ 0` (together with
   `PaperLib.ProbabilityTheory.PBox.not_isCdf_max_zero_sub_of_pos`, showing why untruncated
   `max 0 (F x - r)` fails the `+∞` limit `1` whenever `r > 0`), and
   `PaperLib.ProbabilityTheory.PBox.mem_ofErrorBand_of_intervalIntegral_abs_sub_le` establishes
   p-box enclosure from $L^1([a, b])$ density approximation (with specialization
   `PaperLib.ProbabilityTheory.PBox.mem_ofErrorBand_of_lintegral_abs_sub_le` on `[-1, 1]`).
3. **Interval probability bounds, monotone transformations, and independent convolution**:
   `PaperLib.ProbabilityTheory.PBox.measureReal_Ioc_le`,
   `PaperLib.ProbabilityTheory.PBox.le_measureReal_Ioc`,
   `PaperLib.ProbabilityTheory.PBox.measureReal_Icc_le_of_noAtoms`, and
   `PaperLib.ProbabilityTheory.PBox.le_measureReal_Icc_of_noAtoms` bound interval masses between
   `B.lo b - B.hi a` and `B.hi b - B.lo a`; `PaperLib.ProbabilityTheory.PBox.mapMonotone` and
   `PaperLib.ProbabilityTheory.PBox.conv` propagate p-boxes under monotone maps and independent
   sums (`PaperLib.ProbabilityTheory.PBox.mem_mapMonotone`,
   `PaperLib.ProbabilityTheory.PBox.mem_conv`).
4. **Non-vacuity and uniform-interval witnesses**: `PaperLib.ProbabilityTheory.PBox.exists_mem`,
   `PaperLib.ProbabilityTheory.PBox.instNontrivialPBox`, and
   `PaperLib.ProbabilityTheory.PBox.uniformInterval` provide canonical inhabited and
   non-degenerate witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.PBox`, `PaperLib.ProbabilityTheory.PBox.mem`,
  `PaperLib.ProbabilityTheory.PBox.mem_def`, `PaperLib.ProbabilityTheory.PBox.mem_iff`: bundled
  probability box and credal set membership.
* `PaperLib.ProbabilityTheory.PBox.ofCdf`, `PaperLib.ProbabilityTheory.PBox.mem_ofCdf_iff`:
  degenerate p-box from a cumulative distribution function.
* `PaperLib.ProbabilityTheory.PBox.ofErrorBand`, `PaperLib.ProbabilityTheory.PBox.mem_ofErrorBand`,
  `PaperLib.ProbabilityTheory.PBox.mem_ofErrorBand_of_intervalIntegral_abs_sub_le`,
  `PaperLib.ProbabilityTheory.PBox.mem_ofErrorBand_of_lintegral_abs_sub_le`,
  `PaperLib.ProbabilityTheory.PBox.not_isCdf_max_zero_sub_of_pos`: truncated error-band p-boxes
  and $L^1$ density approximation soundness.
* `PaperLib.ProbabilityTheory.PBox.measureReal_Ioc_le`,
  `PaperLib.ProbabilityTheory.PBox.le_measureReal_Ioc`,
  `PaperLib.ProbabilityTheory.PBox.measureReal_Icc_le_of_noAtoms`,
  `PaperLib.ProbabilityTheory.PBox.le_measureReal_Icc_of_noAtoms`: worst-case interval probability
  bounds.
* `PaperLib.ProbabilityTheory.PBox.mapMonotone`,
  `PaperLib.ProbabilityTheory.PBox.mem_mapMonotone`, `PaperLib.ProbabilityTheory.PBox.conv`,
  `PaperLib.ProbabilityTheory.PBox.mem_conv`: sound monotone image and independent convolution of
  p-boxes.
* `PaperLib.ProbabilityTheory.PBox.exists_mem`,
  `PaperLib.ProbabilityTheory.PBox.instNontrivialPBox`,
  `PaperLib.ProbabilityTheory.PBox.uniformInterval`,
  `PaperLib.ProbabilityTheory.PBox.exists_nondegenerate`: non-vacuity, nontriviality, and
  uniform-interval p-box witnesses.

## References

* Robert C. Williamson and Tom Downs (1990), "Probabilistic arithmetic. I. Numerical methods for
  calculating convolutions and dependency bounds", *International Journal of Approximate Reasoning*,
  4:89–158, doi:10.1016/0888-613x(90)90022-t.
* Sébastien Destercke, Didier Dubois, and Eric Chojnacki (2008), "Unifying practical uncertainty
  representations – I: Generalized p-boxes", *International Journal of Approximate Reasoning*,
  doi:10.1016/j.ijar.2008.07.003.
* Peter Walley (1991), *Statistical Reasoning with Imprecise Probabilities*, Chapman & Hall,
  London, doi:10.1007/978-1-4899-3472-7.
* Glenn Shafer (1976/2020), *A Mathematical Theory of Evidence*, Princeton University Press,
  doi:10.2307/j.ctv10vm1qb.
* Roger B. Nelsen (1999), *An Introduction to Copulas*, Springer, New York,
  doi:10.1007/978-1-4757-3076-0.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Core `PBox` structure and membership -/

/-- A real probability box (**p-box**) specified by lower and upper cumulative distribution
functions `lo, hi : ℝ → ℝ` with `lo x ≤ hi x` everywhere on `ℝ`. -/
@[ext]
structure PBox where
  /-- Pointwise lower bounding cumulative distribution function. -/
  lo : ℝ → ℝ
  /-- Pointwise upper bounding cumulative distribution function. -/
  hi : ℝ → ℝ
  /-- Proof that `lo` is a cumulative distribution function. -/
  isCdf_lo : IsCdf lo
  /-- Proof that `hi` is a cumulative distribution function. -/
  isCdf_hi : IsCdf hi
  /-- Pointwise ordering `lo x ≤ hi x` on `ℝ`. -/
  lo_le_hi : ∀ x, lo x ≤ hi x

namespace PBox

/-- Credal membership predicate: a Borel measure `μ` on `ℝ` belongs to `B : PBox` if its
cumulative distribution function satisfies `B.lo x ≤ cdf μ x ≤ B.hi x` for all `x : ℝ`. -/
def mem (B : PBox) (μ : Measure ℝ) : Prop :=
  ∀ x, B.lo x ≤ cdf μ x ∧ cdf μ x ≤ B.hi x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.PBox.mem`. -/
theorem mem_def (B : PBox) (μ : Measure ℝ) :
    B.mem μ ↔ ∀ x, B.lo x ≤ cdf μ x ∧ cdf μ x ≤ B.hi x :=
  Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.PBox.mem` by pointwise CDF bounds. -/
@[grind =]
theorem mem_iff (B : PBox) (μ : Measure ℝ) :
    B.mem μ ↔ ∀ x, B.lo x ≤ cdf μ x ∧ cdf μ x ≤ B.hi x :=
  Iff.rfl

/-- Lower CDF bound extracted from `B.mem μ`. -/
theorem lo_le_cdf {B : PBox} {μ : Measure ℝ} (hμ : B.mem μ) (x : ℝ) : B.lo x ≤ cdf μ x :=
  (hμ x).1

/-- Upper CDF bound extracted from `B.mem μ`. -/
theorem cdf_le_hi {B : PBox} {μ : Measure ℝ} (hμ : B.mem μ) (x : ℝ) : cdf μ x ≤ B.hi x :=
  (hμ x).2

/-- The lower bound of any `PBox` takes values in `[0, 1]`. -/
theorem lo_mem_Icc (B : PBox) (x : ℝ) : B.lo x ∈ Set.Icc 0 1 :=
  B.isCdf_lo.mem_Icc x

/-- The upper bound of any `PBox` takes values in `[0, 1]`. -/
theorem hi_mem_Icc (B : PBox) (x : ℝ) : B.hi x ∈ Set.Icc 0 1 :=
  B.isCdf_hi.mem_Icc x

/-! ### Degenerate CDF embedding -/

/-- Degenerate (precise) probability box `(F, F)` determined by a single cumulative distribution
function `F`. -/
def ofCdf (F : ℝ → ℝ) (hF : IsCdf F) : PBox where
  lo := F
  hi := F
  isCdf_lo := hF
  isCdf_hi := hF
  lo_le_hi _ := le_rfl

/-- Lower bound of `PaperLib.ProbabilityTheory.PBox.ofCdf F hF`. -/
@[simp, grind =]
theorem ofCdf_lo (F : ℝ → ℝ) (hF : IsCdf F) : (ofCdf F hF).lo = F :=
  (rfl)

/-- Upper bound of `PaperLib.ProbabilityTheory.PBox.ofCdf F hF`. -/
@[simp, grind =]
theorem ofCdf_hi (F : ℝ → ℝ) (hF : IsCdf F) : (ofCdf F hF).hi = F :=
  (rfl)

/-- A Borel measure `μ` belongs to `PaperLib.ProbabilityTheory.PBox.ofCdf F hF` if and only if
`cdf μ = F`. -/
theorem mem_ofCdf_iff (F : ℝ → ℝ) (hF : IsCdf F) (μ : Measure ℝ) :
    (ofCdf F hF).mem μ ↔ cdf μ = F := by
  rw [mem_iff]
  constructor
  · intro h
    ext x
    exact le_antisymm (h x).2 (h x).1
  · rintro rfl x
    exact ⟨le_rfl, le_rfl⟩

/-! ### Truncated Kolmogorov–Smirnov error bands and $L^1$ density approximation -/

/-- Untruncated lower shift `x ↦ max 0 (F x - r)` fails `ProbabilityTheory.IsCdf` whenever `r > 0`,
because its limit at `+∞` is `max 0 (1 - r) < 1`. -/
theorem not_isCdf_max_zero_sub_of_pos {F : ℝ → ℝ} (hF : IsCdf F) {r : ℝ} (hr : 0 < r) :
    ¬ IsCdf (fun x ↦ max 0 (F x - r)) := by
  intro h
  have hcont : Continuous (fun y : ℝ ↦ max 0 (y - r)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  have hlim : Tendsto (fun x ↦ max 0 (F x - r)) atTop (nhds (max 0 (1 - r))) :=
    (hcont.tendsto 1).comp hF.tendsto_atTop
  have heq : max 0 (1 - r) = 1 := tendsto_nhds_unique hlim h.tendsto_atTop
  rcases le_max_iff.mp heq.ge with h1 | h1 <;> linarith

/-- Untruncated upper shift `x ↦ min 1 (F x + r)` fails `ProbabilityTheory.IsCdf` whenever `r > 0`,
because its limit at `-∞` is `min 1 r > 0`. -/
theorem not_isCdf_min_one_add_of_pos {F : ℝ → ℝ} (hF : IsCdf F) {r : ℝ} (hr : 0 < r) :
    ¬ IsCdf (fun x ↦ min 1 (F x + r)) := by
  intro h
  have hcont : Continuous (fun y : ℝ ↦ min 1 (y + r)) :=
    continuous_const.min (continuous_id.add continuous_const)
  have hlim : Tendsto (fun x ↦ min 1 (F x + r)) atBot (nhds (min 1 (0 + r))) :=
    (hcont.tendsto 0).comp hF.tendsto_atBot
  have heq : min 1 (0 + r) = 0 := tendsto_nhds_unique hlim h.tendsto_atBot
  rcases min_le_iff.mp heq.le with h1 | h1 <;> linarith

/-- Truncated lower error-band function on `[a, b]`: `0` for `x < a`, `1` for `b ≤ x`, and
`max 0 (F x - r)` on `Set.Ico a b`. -/
noncomputable def truncErrorLo (F : ℝ → ℝ) (a b r x : ℝ) : ℝ :=
  if x < a then 0 else if b ≤ x then 1 else max 0 (F x - r)

/-- Definitional formula for `PaperLib.ProbabilityTheory.PBox.truncErrorLo`. -/
theorem truncErrorLo_def (F : ℝ → ℝ) (a b r x : ℝ) :
    truncErrorLo F a b r x = if x < a then 0 else if b ≤ x then 1 else max 0 (F x - r) := by
  rfl

/-- Truncated upper error-band function on `[a, b]`: `0` for `x < a`, `1` for `b ≤ x`, and
`min 1 (F x + r)` on `Set.Ico a b`. -/
noncomputable def truncErrorHi (F : ℝ → ℝ) (a b r x : ℝ) : ℝ :=
  if x < a then 0 else if b ≤ x then 1 else min 1 (F x + r)

/-- Definitional formula for `PaperLib.ProbabilityTheory.PBox.truncErrorHi`. -/
theorem truncErrorHi_def (F : ℝ → ℝ) (a b r x : ℝ) :
    truncErrorHi F a b r x = if x < a then 0 else if b ≤ x then 1 else min 1 (F x + r) := by
  rfl

/-- The truncated lower error-band function `truncErrorLo F a b r` is a cumulative distribution
function whenever `F` is a CDF, `a ≤ b`, and `0 ≤ r`. -/
theorem isCdf_truncErrorLo {F : ℝ → ℝ} (hF : IsCdf F) {a b : ℝ} (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) : IsCdf (truncErrorLo F a b r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [truncErrorLo]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le_one
      | exact le_max_left _ _
      | exact max_le zero_le_one (by linarith [hF.le_one x])
      | exact max_le_max le_rfl (sub_le_sub_right (hF.monotone hxy) r)
      | linarith
  · intro x
    by_cases hxa : x < a
    · refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hxa] with y (hy : y < a)
      rw [truncErrorLo, ite_eq_left hy]
    · by_cases hxb : b ≤ x
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with y (hy : x ≤ y)
          rw [truncErrorLo, ite_eq_right (not_lt.mpr (hab.trans (hxb.trans hy))),
            ite_eq_left (hxb.trans hy)]
        · rw [truncErrorLo, ite_eq_right hxa, ite_eq_left hxb]
      · have hcont_sub : ContinuousWithinAt (fun y ↦ max 0 (F y - r)) (Set.Ici x) x :=
          continuousWithinAt_const.max ((hF.continuousWithinAt_Ici x).sub continuousWithinAt_const)
        refine hcont_sub.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp hxb)), self_mem_nhdsWithin]
            with y hyb hyx
          rw [truncErrorLo, ite_eq_right (not_lt.mpr ((not_lt.mp hxa).trans hyx)),
            ite_eq_right (not_le.mpr hyb)]
        · rw [truncErrorLo, ite_eq_right hxa, ite_eq_right hxb]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot a] with x hx
    rw [truncErrorLo, ite_eq_left hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with x hx
    rw [truncErrorLo, ite_eq_right (not_lt.mpr (hab.trans hx)), ite_eq_left hx]

/-- The truncated upper error-band function `truncErrorHi F a b r` is a cumulative distribution
function whenever `F` is a CDF, `a ≤ b`, and `0 ≤ r`. -/
theorem isCdf_truncErrorHi {F : ℝ → ℝ} (hF : IsCdf F) {a b : ℝ} (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) : IsCdf (truncErrorHi F a b r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [truncErrorHi]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le_one
      | exact le_min zero_le_one (add_nonneg (hF.nonneg y) hr)
      | exact min_le_left _ _
      | exact min_le_min le_rfl (by linarith [hF.monotone hxy])
      | linarith
  · intro x
    by_cases hxa : x < a
    · refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hxa] with y (hy : y < a)
      rw [truncErrorHi, ite_eq_left hy]
    · by_cases hxb : b ≤ x
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with y (hy : x ≤ y)
          rw [truncErrorHi, ite_eq_right (not_lt.mpr (hab.trans (hxb.trans hy))),
            ite_eq_left (hxb.trans hy)]
        · rw [truncErrorHi, ite_eq_right hxa, ite_eq_left hxb]
      · have hcont_add : ContinuousWithinAt (fun y ↦ min 1 (F y + r)) (Set.Ici x) x :=
          continuousWithinAt_const.min ((hF.continuousWithinAt_Ici x).add continuousWithinAt_const)
        refine hcont_add.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp hxb)), self_mem_nhdsWithin]
            with y hyb hyx
          rw [truncErrorHi, ite_eq_right (not_lt.mpr ((not_lt.mp hxa).trans hyx)),
            ite_eq_right (not_le.mpr hyb)]
        · rw [truncErrorHi, ite_eq_right hxa, ite_eq_right hxb]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot a] with x hx
    rw [truncErrorHi, ite_eq_left hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with x hx
    rw [truncErrorHi, ite_eq_right (not_lt.mpr (hab.trans hx)), ite_eq_left hx]

/-- Probability box obtained by bracketing `F` within `± r` on `[a, b]` and clamping to `0` below
`a` and `1` at or above `b`. -/
noncomputable def ofErrorBand (F : ℝ → ℝ) (hF : IsCdf F) (a b : ℝ) (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) : PBox where
  lo := truncErrorLo F a b r
  hi := truncErrorHi F a b r
  isCdf_lo := isCdf_truncErrorLo hF hab hr
  isCdf_hi := isCdf_truncErrorHi hF hab hr
  lo_le_hi x := by
    unfold truncErrorLo truncErrorHi
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · refine le_min (max_le zero_le_one (by linarith [hF.le_one x]))
        (max_le (add_nonneg (hF.nonneg x) hr) (by linarith))

/-- Lower bound of `PaperLib.ProbabilityTheory.PBox.ofErrorBand`. -/
@[simp, grind =]
theorem ofErrorBand_lo (F : ℝ → ℝ) (hF : IsCdf F) (a b : ℝ) (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) : (ofErrorBand F hF a b hab hr).lo = truncErrorLo F a b r := by
  rfl

/-- Upper bound of `PaperLib.ProbabilityTheory.PBox.ofErrorBand`. -/
@[simp, grind =]
theorem ofErrorBand_hi (F : ℝ → ℝ) (hF : IsCdf F) (a b : ℝ) (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) : (ofErrorBand F hF a b hab hr).hi = truncErrorHi F a b r := by
  rfl

/-- Lower bound of `PaperLib.ProbabilityTheory.PBox.ofErrorBand` on `Set.Ico a b`. -/
theorem ofErrorBand_lo_of_mem_Ico (F : ℝ → ℝ) (hF : IsCdf F) {a b : ℝ} (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    (ofErrorBand F hF a b hab hr).lo x = max 0 (F x - r) := by
  change truncErrorLo F a b r x = max 0 (F x - r)
  rw [truncErrorLo, ite_eq_right (not_lt.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]

/-- Upper bound of `PaperLib.ProbabilityTheory.PBox.ofErrorBand` on `Set.Ico a b`. -/
theorem ofErrorBand_hi_of_mem_Ico (F : ℝ → ℝ) (hF : IsCdf F) {a b : ℝ} (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    (ofErrorBand F hF a b hab hr).hi x = min 1 (F x + r) := by
  change truncErrorHi F a b r x = min 1 (F x + r)
  rw [truncErrorHi, ite_eq_right (not_lt.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]

/-- A probability measure supported on `[a, b]` whose cumulative distribution function lies within
`r` of `F` on `Set.Ico a b` belongs to
`PaperLib.ProbabilityTheory.PBox.ofErrorBand F hF a b hab hr`. -/
theorem mem_ofErrorBand {F : ℝ → ℝ} (hF : IsCdf F) {a b : ℝ} (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc a b)ᶜ = 0) (hband : ∀ x ∈ Set.Ico a b, |cdf μ x - F x| ≤ r) :
    (ofErrorBand F hF a b hab hr).mem μ := by
  intro x
  by_cases hxa : x < a
  · have hsub : Set.Iic x ⊆ (Set.Icc a b)ᶜ := fun y hy hmem ↦ (hy.trans_lt hxa).not_ge hmem.1
    have hcdf0 : cdf μ x = 0 := by
      rw [cdf_eq_real, measureReal_def, measure_mono_null hsub hsupp, ENNReal.toReal_zero]
    change truncErrorLo F a b r x ≤ cdf μ x ∧ cdf μ x ≤ truncErrorHi F a b r x
    rw [truncErrorLo, ite_eq_left hxa, truncErrorHi, ite_eq_left hxa, hcdf0]
    exact ⟨le_rfl, le_rfl⟩
  · by_cases hxb : b ≤ x
    · have hsub : (Set.Iic x)ᶜ ⊆ (Set.Icc a b)ᶜ := by
        intro y hy hmem
        exact hy (hmem.2.trans hxb)
      have hcdf1 : cdf μ x = 1 := by
        rw [cdf_eq_real, ← compl_compl (Set.Iic x),
          probReal_compl_eq_one_sub measurableSet_Iic.compl, measureReal_def,
          measure_mono_null hsub hsupp, ENNReal.toReal_zero, sub_zero]
      change truncErrorLo F a b r x ≤ cdf μ x ∧ cdf μ x ≤ truncErrorHi F a b r x
      rw [truncErrorLo, ite_eq_right hxa, ite_eq_left hxb,
        truncErrorHi, ite_eq_right hxa, ite_eq_left hxb, hcdf1]
      exact ⟨le_rfl, le_rfl⟩
    · have hxIco : x ∈ Set.Ico a b := ⟨not_lt.mp hxa, not_le.mp hxb⟩
      rw [ofErrorBand_lo_of_mem_Ico F hF hab hr hxIco,
        ofErrorBand_hi_of_mem_Ico F hF hab hr hxIco]
      obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hband x hxIco)
      exact ⟨max_le (cdf_nonneg μ x) (by linarith), le_min (cdf_le_one μ x) (by linarith)⟩

private lemma measure_compl_Icc_eq_zero_of_withDensity {μ : Measure ℝ} {d : ℝ → ℝ} {a b : ℝ}
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (d t)))
    (hsupp : ∀ t, t ∉ Set.Icc a b → d t = 0) : μ (Set.Icc a b)ᶜ = 0 := by
  rw [hμ, withDensity_apply _ measurableSet_Icc.compl]
  have hzero : ∫⁻ t in (Set.Icc a b)ᶜ, ENNReal.ofReal (d t) ∂volume =
      ∫⁻ _ in (Set.Icc a b)ᶜ, (0 : ℝ≥0∞) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Icc.compl fun t ht ↦ ?_
    rw [hsupp t ht, ENNReal.ofReal_zero]
  rw [hzero, lintegral_zero]

private lemma cdf_withDensity_eq_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {d : ℝ → ℝ} {a b : ℝ} (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (d t)))
    (hd_nonneg : ∀ t, 0 ≤ d t) (hsupp : ∀ t, t ∉ Set.Icc a b → d t = 0)
    (hd_int : IntervalIntegrable d volume a b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    cdf μ x = ∫ t in a..x, d t := by
  have hcompl : μ (Set.Icc a b)ᶜ = 0 := measure_compl_Icc_eq_zero_of_withDensity hμ hsupp
  have hIio : μ (Set.Iio a) = 0 :=
    measure_mono_null (s := Set.Iio a) (t := (Set.Icc a b)ᶜ)
      (fun t ht hmem ↦ ht.not_ge hmem.1) hcompl
  have hsing : μ {a} = 0 := by
    rw [hμ, withDensity_apply _ (measurableSet_singleton a),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  have hIic_a : μ (Set.Iic a) = 0 := by
    rw [← Set.Iio_union_right]
    exact measure_union_null hIio hsing
  have hunion : Set.Iic x = Set.Iic a ∪ Set.Ioc a x := by
    ext t
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro htx
      rcases le_or_gt t a with hta | hat
      · exact Or.inl hta
      · exact Or.inr ⟨hat, htx⟩
    · rintro (hta | ⟨_, htx⟩)
      · exact hta.trans hx.1
      · exact htx
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a x) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.not_gt h2.1
  have hmeas_eq : μ (Set.Iic x) = μ (Set.Ioc a x) := by
    rw [hunion, measure_union hdisj measurableSet_Ioc, hIic_a, zero_add]
  have hint_on : IntegrableOn d (Set.Ioc a x) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hx.1.trans hx.2)).mp hd_int).mono_set
      (Set.Ioc_subset_Ioc_right hx.2)
  rw [cdf_eq_real, measureReal_def, hmeas_eq, hμ, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun t ↦ hd_nonneg t),
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ hd_nonneg t),
    intervalIntegral.integral_of_le hx.1]

/-- $L^1([-1, 1])$ density approximation theorem: if `μ` has density `d₁` supported on `[-1, 1]`,
`F x = ∫ t in (-1)..x, d₂ t` is a cumulative distribution function with `d₂` supported on
`[-1, 1]`, and `∫ t in (-1)..1, |d₁ t - d₂ t| ≤ r`, then `|cdf μ x - F x| ≤ r` everywhere on
`ℝ` and `μ` belongs to
`PaperLib.ProbabilityTheory.PBox.ofErrorBand F hF (-1) 1 (by norm_num) hr`. -/
theorem mem_ofErrorBand_of_lintegral_abs_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {d₁ d₂ : ℝ → ℝ} (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (d₁ t)))
    (hd₁_nonneg : ∀ t, 0 ≤ d₁ t)
    (hd₁_supp : ∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → d₁ t = 0)
    (hd₂_supp : ∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → d₂ t = 0)
    (hd₁_int : IntervalIntegrable d₁ volume (-1) 1)
    (hd₂_int : IntervalIntegrable d₂ volume (-1) 1)
    {F : ℝ → ℝ} (hF : IsCdf F) (hF_eq : ∀ x, F x = ∫ t in (-1)..x, d₂ t)
    {r : ℝ} (hr : 0 ≤ r) (hL1 : ∫ t in (-1 : ℝ)..1, |d₁ t - d₂ t| ≤ r) :
    (∀ x, |cdf μ x - F x| ≤ r) ∧
      (ofErrorBand F hF (-1) 1 (by norm_num) hr).mem μ := by
  have hcompl : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
    measure_compl_Icc_eq_zero_of_withDensity hμ hd₁_supp
  have hF_neg : ∀ x < (-1 : ℝ), F x = 0 := by
    intro x hx
    rw [hF_eq x, intervalIntegral.integral_of_ge hx.le, neg_eq_zero,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ∈ Set.Ioo x (-1)) ↦ ?_
    exact hd₂_supp t fun hmem ↦ ht.2.not_ge hmem.1
  have hF_one : ∀ x : ℝ, 1 ≤ x → F x = 1 := by
    have hconst : ∀ x : ℝ, 1 ≤ x → F x = F 1 := by
      intro x hx
      have hint_tail : IntervalIntegrable d₂ volume 1 x :=
        IntervalIntegrable.zero.congr_ae
          (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ by
            rw [Set.uIoc_of_le hx] at ht
            exact (hd₂_supp t fun hmem ↦ ht.1.not_ge hmem.2).symm)
      rw [hF_eq x, hF_eq 1, ← intervalIntegral.integral_add_adjacent_intervals hd₂_int hint_tail]
      have hzero : ∫ t in (1 : ℝ)..x, d₂ t = 0 := by
        refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht ↦ ?_)
        rw [Set.uIoc_of_le hx] at ht
        exact hd₂_supp t fun hmem ↦ ht.1.not_ge hmem.2
      rw [hzero, add_zero]
    have hlim : Tendsto F atTop (nhds (F 1)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun x hx ↦ (hconst x hx).symm)
    have hF1 : F 1 = 1 := tendsto_nhds_unique hlim hF.tendsto_atTop
    intro x hx
    rw [hconst x hx, hF1]
  have habs : ∀ x, |cdf μ x - F x| ≤ r := by
    intro x
    by_cases hx1 : x < -1
    · have hsub : Set.Iic x ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ :=
        fun y hy hmem ↦ (hy.trans_lt hx1).not_ge hmem.1
      have hcdf0 : cdf μ x = 0 := by
        rw [cdf_eq_real, measureReal_def, measure_mono_null hsub hcompl, ENNReal.toReal_zero]
      rw [hcdf0, hF_neg x hx1, sub_self, abs_zero]
      exact hr
    · by_cases hx2 : 1 ≤ x
      · have hsub : (Set.Iic x)ᶜ ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ :=
          fun y hy hmem ↦ hy (hmem.2.trans hx2)
        have hcdf1 : cdf μ x = 1 := by
          rw [cdf_eq_real, ← compl_compl (Set.Iic x),
            probReal_compl_eq_one_sub measurableSet_Iic.compl, measureReal_def,
            measure_mono_null hsub hcompl, ENNReal.toReal_zero, sub_zero]
        rw [hcdf1, hF_one x hx2, sub_self, abs_zero]
        exact hr
      · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨not_lt.mp hx1, (not_le.mp hx2).le⟩
        rw [cdf_withDensity_eq_intervalIntegral hμ hd₁_nonneg hd₁_supp hd₁_int hxIcc, hF_eq x]
        have hint1 : IntervalIntegrable d₁ volume (-1) x :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hxIcc.1).mpr
            (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hd₁_int).mono_set
              (Set.Ioc_subset_Ioc_right hxIcc.2))
        have hint2 : IntervalIntegrable d₂ volume (-1) x :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hxIcc.1).mpr
            (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hd₂_int).mono_set
              (Set.Ioc_subset_Ioc_right hxIcc.2))
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have hstep1 : |∫ t in (-1 : ℝ)..x, (d₁ t - d₂ t)| ≤
            ∫ t in (-1 : ℝ)..x, |d₁ t - d₂ t| :=
          intervalIntegral.abs_integral_le_integral_abs hxIcc.1
        have hstep2 : ∫ t in (-1 : ℝ)..x, |d₁ t - d₂ t| ≤
            ∫ t in (-1 : ℝ)..1, |d₁ t - d₂ t| :=
          intervalIntegral.integral_mono_interval (le_rfl : (-1 : ℝ) ≤ -1) hxIcc.1 hxIcc.2
            (ae_of_all _ fun _ ↦ abs_nonneg _) (hd₁_int.sub hd₂_int).abs
        exact hstep1.trans (hstep2.trans hL1)
  exact ⟨habs, mem_ofErrorBand hF (by norm_num) hr hcompl fun x _ ↦ habs x⟩

/-! ### Interval probability bounds, monotone propagation, and convolution -/

/-- Worst-case upper bound on the probability mass `μ.real (Set.Ioc a b)` for any probability
measure `μ` in `B : PBox`. -/
theorem measureReal_Ioc_le {B : PBox} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : B.mem μ)
    {a b : ℝ} (hab : a ≤ b) : μ.real (Set.Ioc a b) ≤ B.hi b - B.lo a := by
  rw [Measure.measureReal_Ioc_eq_cdf_sub μ hab]
  exact sub_le_sub (cdf_le_hi hμ b) (lo_le_cdf hμ a)

/-- Worst-case upper bound on the closed-interval probability mass `μ.real (Set.Icc a b)` for any
atomless probability measure `μ` in `B : PBox`. -/
theorem measureReal_Icc_le_of_noAtoms {B : PBox} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : B.mem μ) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) ≤ B.hi b - B.lo a := by
  rw [← measureReal_congr Ioc_ae_eq_Icc]
  exact B.measureReal_Ioc_le hμ hab

/-- Propagation of a probability box `B` along a monotone transformation `g : ℝ → ℝ`. -/
noncomputable def mapMonotone (B : PBox) {g : ℝ → ℝ} (hg : Monotone g) : PBox where
  lo := cdf (B.isCdf_lo.toStieltjesFunction.measure.map g)
  hi := cdf (B.isCdf_hi.toStieltjesFunction.measure.map g)
  isCdf_lo := isCdf_cdf _
  isCdf_hi := isCdf_cdf _
  lo_le_hi := by
    let _ : IsProbabilityMeasure B.isCdf_lo.toStieltjesFunction.measure :=
      B.isCdf_lo.isProbabilityMeasure_measure
    let _ : IsProbabilityMeasure B.isCdf_hi.toStieltjesFunction.measure :=
      B.isCdf_hi.isProbabilityMeasure_measure
    exact Measure.cdf_map_le_cdf_map_of_monotone hg fun x ↦ by
      simpa only [B.isCdf_lo.cdf_measure, B.isCdf_hi.cdf_measure] using B.lo_le_hi x

/-- Lower bound of `PaperLib.ProbabilityTheory.PBox.mapMonotone`. -/
@[simp, grind =]
theorem mapMonotone_lo (B : PBox) {g : ℝ → ℝ} (hg : Monotone g) :
    (B.mapMonotone hg).lo = cdf (B.isCdf_lo.toStieltjesFunction.measure.map g) := by
  rfl

/-- Upper bound of `PaperLib.ProbabilityTheory.PBox.mapMonotone`. -/
@[simp, grind =]
theorem mapMonotone_hi (B : PBox) {g : ℝ → ℝ} (hg : Monotone g) :
    (B.mapMonotone hg).hi = cdf (B.isCdf_hi.toStieltjesFunction.measure.map g) := by
  rfl

/-- Soundness of `PaperLib.ProbabilityTheory.PBox.mapMonotone`: if `B.mem μ` and `g` is monotone,
then `(B.mapMonotone hg).mem (μ.map g)`. -/
theorem mem_mapMonotone {B : PBox} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : B.mem μ)
    {g : ℝ → ℝ} (hg : Monotone g) : (B.mapMonotone hg).mem (μ.map g) := by
  let _ : IsProbabilityMeasure B.isCdf_lo.toStieltjesFunction.measure :=
    B.isCdf_lo.isProbabilityMeasure_measure
  let _ : IsProbabilityMeasure B.isCdf_hi.toStieltjesFunction.measure :=
    B.isCdf_hi.isProbabilityMeasure_measure
  intro x
  refine ⟨?_, ?_⟩
  · exact Measure.cdf_map_le_cdf_map_of_monotone hg (fun y ↦ by
      simpa only [B.isCdf_lo.cdf_measure] using lo_le_cdf hμ y) x
  · exact Measure.cdf_map_le_cdf_map_of_monotone hg (fun y ↦ by
      simpa only [B.isCdf_hi.cdf_measure] using cdf_le_hi hμ y) x

/-- Convolution of two independent probability boxes `B₁` and `B₂`. -/
noncomputable def conv (B₁ B₂ : PBox) : PBox where
  lo := cdf (B₁.isCdf_lo.toStieltjesFunction.measure ∗ B₂.isCdf_lo.toStieltjesFunction.measure)
  hi := cdf (B₁.isCdf_hi.toStieltjesFunction.measure ∗ B₂.isCdf_hi.toStieltjesFunction.measure)
  isCdf_lo := isCdf_cdf _
  isCdf_hi := isCdf_cdf _
  lo_le_hi := by
    let _ : IsProbabilityMeasure B₁.isCdf_lo.toStieltjesFunction.measure :=
      B₁.isCdf_lo.isProbabilityMeasure_measure
    let _ : IsProbabilityMeasure B₁.isCdf_hi.toStieltjesFunction.measure :=
      B₁.isCdf_hi.isProbabilityMeasure_measure
    let _ : IsProbabilityMeasure B₂.isCdf_lo.toStieltjesFunction.measure :=
      B₂.isCdf_lo.isProbabilityMeasure_measure
    let _ : IsProbabilityMeasure B₂.isCdf_hi.toStieltjesFunction.measure :=
      B₂.isCdf_hi.isProbabilityMeasure_measure
    exact Measure.cdf_conv_le_cdf_conv
      (fun x ↦ by simpa only [B₁.isCdf_lo.cdf_measure, B₁.isCdf_hi.cdf_measure] using
        B₁.lo_le_hi x)
      (fun x ↦ by simpa only [B₂.isCdf_lo.cdf_measure, B₂.isCdf_hi.cdf_measure] using
        B₂.lo_le_hi x)

/-- Lower bound of `PaperLib.ProbabilityTheory.PBox.conv`. -/
@[simp, grind =]
theorem conv_lo (B₁ B₂ : PBox) :
    (B₁.conv B₂).lo =
      cdf (B₁.isCdf_lo.toStieltjesFunction.measure ∗ B₂.isCdf_lo.toStieltjesFunction.measure) := by
  rfl

/-- Upper bound of `PaperLib.ProbabilityTheory.PBox.conv`. -/
@[simp, grind =]
theorem conv_hi (B₁ B₂ : PBox) :
    (B₁.conv B₂).hi =
      cdf (B₁.isCdf_hi.toStieltjesFunction.measure ∗ B₂.isCdf_hi.toStieltjesFunction.measure) := by
  rfl

/-- Soundness of `PaperLib.ProbabilityTheory.PBox.conv`: if `B₁.mem μ₁` and `B₂.mem μ₂`, then
`(B₁.conv B₂).mem (μ₁ ∗ μ₂)`. -/
theorem mem_conv {B₁ B₂ : PBox} {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hμ₁ : B₁.mem μ₁) (hμ₂ : B₂.mem μ₂) :
    (B₁.conv B₂).mem (μ₁ ∗ μ₂) := by
  let _ : IsProbabilityMeasure B₁.isCdf_lo.toStieltjesFunction.measure :=
    B₁.isCdf_lo.isProbabilityMeasure_measure
  let _ : IsProbabilityMeasure B₁.isCdf_hi.toStieltjesFunction.measure :=
    B₁.isCdf_hi.isProbabilityMeasure_measure
  let _ : IsProbabilityMeasure B₂.isCdf_lo.toStieltjesFunction.measure :=
    B₂.isCdf_lo.isProbabilityMeasure_measure
  let _ : IsProbabilityMeasure B₂.isCdf_hi.toStieltjesFunction.measure :=
    B₂.isCdf_hi.isProbabilityMeasure_measure
  intro x
  refine ⟨?_, ?_⟩
  · exact Measure.cdf_conv_le_cdf_conv
      (fun y ↦ by simpa only [B₁.isCdf_lo.cdf_measure] using lo_le_cdf hμ₁ y)
      (fun y ↦ by simpa only [B₂.isCdf_lo.cdf_measure] using lo_le_cdf hμ₂ y) x
  · exact Measure.cdf_conv_le_cdf_conv
      (fun y ↦ by simpa only [B₁.isCdf_hi.cdf_measure] using cdf_le_hi hμ₁ y)
      (fun y ↦ by simpa only [B₂.isCdf_hi.cdf_measure] using cdf_le_hi hμ₂ y) x

/-! ### Non-vacuity, nontriviality, and uniform-interval witnesses -/

/-- Every `PBox` encloses at least one Borel probability measure on `ℝ` (witnessed by the
Lebesgue–Stieltjes measure of its lower bound). -/
theorem exists_mem (B : PBox) : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ B.mem μ := by
  refine ⟨B.isCdf_lo.toStieltjesFunction.measure, B.isCdf_lo.isProbabilityMeasure_measure, ?_⟩
  intro x
  rw [B.isCdf_lo.cdf_measure]
  exact ⟨le_rfl, B.lo_le_hi x⟩

/-- `PaperLib.ProbabilityTheory.PBox` is nontrivial, witnessed by the point-mass p-boxes at `0`
and `1`. -/
noncomputable instance instNontrivialPBox : Nontrivial PBox := by
  refine ⟨⟨ofCdf (cdf (Measure.dirac 0)) (isCdf_cdf _),
    ofCdf (cdf (Measure.dirac 1)) (isCdf_cdf _), fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg lo h) 0
  simp [cdf_eq_real] at h0

/-- Uniform cumulative distribution function on `[a, b]` for `a < b`:
`x ↦ max 0 (min 1 ((x - a) / (b - a)))`. -/
noncomputable def uniformCdf (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

/-- Definitional formula for `PaperLib.ProbabilityTheory.PBox.uniformCdf`. -/
theorem uniformCdf_def (a b x : ℝ) :
    uniformCdf a b x = max 0 (min 1 ((x - a) / (b - a))) := by
  rfl

/-- For `a < b`, `uniformCdf a b` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_uniformCdf {a b : ℝ} (hab : a < b) : IsCdf (uniformCdf a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
      (sub_le_sub_right hxy a) hba.le))
  · intro x
    refine Continuous.continuousWithinAt ?_
    exact continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const (b - a)))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot a] with x hx
    rw [uniformCdf, max_eq_left (min_le_right 1 _ |>.trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hba.le))]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with x hx
    have h1 : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (sub_le_sub_right hx a)
    rw [uniformCdf, min_eq_left h1, max_eq_right zero_le_one]

/-- Uniform-interval probability box enclosing all `Uniform[a, b]` distributions with
`a ∈ [a₁, a₂]` and `b ∈ [b₁, b₂]` (`a₁ ≤ a₂ < b₁ ≤ b₂`). -/
noncomputable def uniformInterval (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ ≤ a₂) (hab : a₂ < b₁)
    (hb : b₁ ≤ b₂) : PBox where
  lo := uniformCdf a₂ b₂
  hi := uniformCdf a₁ b₁
  isCdf_lo := isCdf_uniformCdf (hab.trans_le hb)
  isCdf_hi := isCdf_uniformCdf (ha.trans_lt hab)
  lo_le_hi x := by
    unfold uniformCdf
    have hba₁ : 0 < b₁ - a₁ := sub_pos.mpr (ha.trans_lt hab)
    have hba₂ : 0 < b₂ - a₂ := sub_pos.mpr (hab.trans_le hb)
    rcases le_or_gt x a₂ with hxa₂ | ha₂x
    · rw [max_eq_left (min_le_right 1 _ |>.trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa₂) hba₂.le))]
      exact le_max_left _ _
    · rcases le_or_gt b₁ x with hb₁x | hxb₁
      · have h1 : 1 ≤ (x - a₁) / (b₁ - a₁) :=
          (one_le_div hba₁).mpr (sub_le_sub_right hb₁x a₁)
        rw [min_eq_left h1]
        exact max_le_max le_rfl (min_le_left _ _)
      · refine max_le_max le_rfl (min_le_min le_rfl ?_)
        rw [div_le_div_iff₀ hba₂ hba₁]
        nlinarith

/-- Lower bound of `PaperLib.ProbabilityTheory.PBox.uniformInterval`. -/
@[simp, grind =]
theorem uniformInterval_lo (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ ≤ a₂) (hab : a₂ < b₁) (hb : b₁ ≤ b₂) :
    (uniformInterval a₁ a₂ b₁ b₂ ha hab hb).lo = uniformCdf a₂ b₂ := by
  rfl

/-- Upper bound of `PaperLib.ProbabilityTheory.PBox.uniformInterval`. -/
@[simp, grind =]
theorem uniformInterval_hi (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ ≤ a₂) (hab : a₂ < b₁) (hb : b₁ ≤ b₂) :
    (uniformInterval a₁ a₂ b₁ b₂ ha hab hb).hi = uniformCdf a₁ b₁ := by
  rfl

/-- Every measure with uniform CDF on `[a, b]` (`a₁ ≤ a ≤ a₂ < b₁ ≤ b ≤ b₂`) belongs to
`PaperLib.ProbabilityTheory.PBox.uniformInterval a₁ a₂ b₁ b₂ ha hab hb`. -/
theorem mem_uniformInterval {a₁ a₂ b₁ b₂ a b : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ < b₁)
    (hb : b₁ ≤ b₂) (ha_mem : a ∈ Set.Icc a₁ a₂) (hb_mem : b ∈ Set.Icc b₁ b₂)
    {μ : Measure ℝ} (hμ : cdf μ = uniformCdf a b) :
    (uniformInterval a₁ a₂ b₁ b₂ ha hab hb).mem μ := by
  have h1 : ∀ x, uniformCdf a₂ b₂ x ≤ uniformCdf a b x :=
    (uniformInterval a a₂ b b₂ ha_mem.2 (hab.trans_le hb_mem.1) hb_mem.2).lo_le_hi
  have h2 : ∀ x, uniformCdf a b x ≤ uniformCdf a₁ b₁ x :=
    (uniformInterval a₁ a b₁ b ha_mem.1 (ha_mem.2.trans_lt hab) hb_mem.1).lo_le_hi
  intro x
  rw [hμ]
  exact ⟨h1 x, h2 x⟩

/-- Non-degenerate p-box witness: `uniformInterval 0 1 2 3` satisfies `lo ≠ hi`. -/
theorem exists_nondegenerate : ∃ B : PBox, B.lo ≠ B.hi := by
  refine ⟨uniformInterval 0 1 2 3 zero_le_one one_lt_two (by norm_num), fun h ↦ ?_⟩
  have h1 := congrFun h 1
  change uniformCdf 1 3 1 = uniformCdf 0 2 1 at h1
  norm_num [uniformCdf] at h1

end PBox

end PaperLib.ProbabilityTheory
