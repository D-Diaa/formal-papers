module

public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import PaperLib.Topology.Semicontinuity.GammaTopology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Sets.VietorisTopology

import PaperLib.Topology.Hyperspace.CompactLimits
import TauCeti.Data.EReal.Operations

/-!
# Large Deviation Compact Set-Maps and the Regular Set-Map Space

This module develops the compact set-map formalism connecting probability measures, lower
semicontinuous rate functionals, and $\Gamma$-convergence on the Vietoris hyperspace
`TopologicalSpace.Compacts X`:

1. **Logarithmic measure set-maps (`logMeasureSetMap`)**: for a real speed parameter
   $a \in \mathbb{R}$ and measure $\mu$ on a topological measurable space $X$,
   $l_{a,\mu}(K) := (-((a^{-1})_+ \cdot \log \mu(K)))_+ \in [0, \infty]$ for $K \in \mathfrak{K}(X)$
   (identically $0$ for $a \le 0$, matching `invSpeed`), with complete boundary, threshold,
   antitonicity, Dirac, and lower semicontinuity APIs (under `[μ.OuterRegular]` and under
   `[R1Space X] [BorelSpace X] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]`), together
   with injectivity on inner-regular probability measures on Hausdorff spaces.
2. **Infimal rate set-maps (`infRateSetMap`)**: for $I \colon X \to [0, \infty]$,
   $l_I(K) := \inf_{x \in K} I(x)$, with `@[simp]` evaluation on `⊥`, singletons, and binary
   unions, unconditional injectivity, lower semicontinuity whenever $I$ is lower semicontinuous,
   and exact identification with `logMeasureSetMap` on Dirac point masses.
3. **Regular set-map space (`RegularSetMapSpace X`)**: the bundled space
   $\mathcal{L}(X) := \{l \in \mathrm{LSC}(\mathfrak{K}(X)) \mid l \text{ antitone}\}$ equipped
   with the topology induced from Dal Maso's $\Gamma$-convergence topology on `LSCMap (Compacts X)`.
   We prove that `RegularSetMapSpace X` is unconditionally `T1Space` and `CompactSpace` for every
   topological space $X$, characterize its sequential convergence by `TauCeti.TendstoGamma` when
   `[FirstCountableTopology (Compacts X)]`, and establish the downward-closed open-neighborhood
   representation via upper Vietoris sets.

## Main declarations

- `TauCeti.Probability.logMeasureSetMap`, `TauCeti.Probability.logMeasureSetMap_def`,
  `TauCeti.Probability.logMeasureSetMap_apply`,
  `TauCeti.Probability.logMeasureSetMap_of_nonpos`, `TauCeti.Probability.logMeasureSetMap_bot`,
  `TauCeti.Probability.logMeasureSetMap_eq_ofReal`,
  `TauCeti.Probability.logMeasureSetMap_le_coe_iff`,
  `TauCeti.Probability.coe_lt_logMeasureSetMap_iff`,
  `TauCeti.Probability.logMeasureSetMap_lt_coe_iff`,
  `TauCeti.Probability.coe_le_logMeasureSetMap_iff`,
  `TauCeti.Probability.antitone_logMeasureSetMap`,
  `TauCeti.Probability.logMeasureSetMap_dirac_of_mem`,
  `TauCeti.Probability.logMeasureSetMap_dirac_of_notMem`,
  `TauCeti.Probability.lowerSemicontinuous_logMeasureSetMap`,
  `TauCeti.Probability.lowerSemicontinuous_logMeasureSetMap_of_innerRegularCompactLTTop`,
  `TauCeti.Probability.logMeasureSetMap_injective_measure`.
- `TauCeti.Probability.infRateSetMap`, `TauCeti.Probability.infRateSetMap_def`,
  `TauCeti.Probability.infRateSetMap_apply`, `TauCeti.Probability.infRateSetMap_bot`,
  `TauCeti.Probability.infRateSetMap_singleton`, `TauCeti.Probability.infRateSetMap_sup`,
  `TauCeti.Probability.antitone_infRateSetMap`, `TauCeti.Probability.infRateSetMap_injective`,
  `TauCeti.Probability.lowerSemicontinuous_infRateSetMap`,
  `TauCeti.Probability.logMeasureSetMap_dirac_eq_infRateSetMap`.
- `TauCeti.Probability.RegularSetMapSpace`, `TauCeti.Probability.RegularSetMapSpace.ext`,
  `TauCeti.Probability.RegularSetMapSpace.ofLogMeasure`,
  `TauCeti.Probability.RegularSetMapSpace.ofInfRate`,
  `TauCeti.Probability.RegularSetMapSpace.const`,
  `TauCeti.Probability.RegularSetMapSpace.instT1Space`,
  `TauCeti.Probability.RegularSetMapSpace.instCompactSpace`,
  `TauCeti.Probability.RegularSetMapSpace.tendsto_iff_tendstoGamma`,
  `TauCeti.Probability.exists_vietorisUpper_subset_of_isOpen_antitone`,
  `TauCeti.Probability.RegularSetMapSpace.exists_nontrivial_real_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Part 1: Logarithmic Measure Set-Maps -/

section LogMeasureSetMap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The scaled logarithmic measure set-map $l_{a,\mu} \colon \mathfrak{K}(X) \to [0, \infty]$
defined by $l_{a,\mu}(K) := (-((a^{-1})_+ \cdot \log \mu(K)))_+$. For $a \le 0$ this evaluates
identically to $0$ (ensuring unconditional lower semicontinuity); for $a > 0$ it equals
$-a^{-1} \log \mu(K)$ whenever $\mu(K) \le 1$, with $l_{a,\mu}(K) = \infty$ when $\mu(K) = 0$. -/
noncomputable def logMeasureSetMap (a : ℝ) (μ : Measure X) (K : Compacts X) : ℝ≥0∞ :=
  (-(((Real.toNNReal a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)))).toENNReal

/-- Definitional expansion of `logMeasureSetMap`. -/
theorem logMeasureSetMap_def (a : ℝ) (μ : Measure X) :
    logMeasureSetMap a μ =
      fun K : Compacts X ↦
        (-(((Real.toNNReal a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)))).toENNReal :=
  rfl

/-- Pointwise evaluation of `logMeasureSetMap`. -/
theorem logMeasureSetMap_apply (a : ℝ) (μ : Measure X) (K : Compacts X) :
    logMeasureSetMap a μ K =
      (-(((Real.toNNReal a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)))).toENNReal :=
  rfl

/-- Compatibility with `invSpeed`: along a sequential speed `a : ℕ → ℝ`, `logMeasureSetMap (a n)`
uses the exact inverse speed `invSpeed a n`. -/
theorem logMeasureSetMap_invSpeed (a : ℕ → ℝ) (μ : ℕ → Measure X) (n : ℕ) (K : Compacts X) :
    logMeasureSetMap (a n) (μ n) K =
      (-(((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n (K : Set X)))).toENNReal := by
  rw [logMeasureSetMap, invSpeed_def]

/-- For `a ≤ 0`, `logMeasureSetMap a μ K = 0`. -/
@[simp, grind =]
theorem logMeasureSetMap_of_nonpos {a : ℝ} (ha : a ≤ 0) (μ : Measure X) (K : Compacts X) :
    logMeasureSetMap a μ K = 0 := by
  have h0 : Real.toNNReal a⁻¹ = 0 := Real.toNNReal_eq_zero.2 (inv_nonpos.2 ha)
  simp [logMeasureSetMap, h0]

/-- At speed `a = 0`, `logMeasureSetMap 0 μ K = 0`. -/
theorem logMeasureSetMap_zero_speed (μ : Measure X) (K : Compacts X) :
    logMeasureSetMap 0 μ K = 0 :=
  logMeasureSetMap_of_nonpos le_rfl μ K

/-- For `0 < a`, `logMeasureSetMap a μ K` simplifies to `(-((a⁻¹ : ℝ) : EReal) * log (μ K))_+`. -/
theorem logMeasureSetMap_eq_of_pos {a : ℝ} (ha : 0 < a) (μ : Measure X) (K : Compacts X) :
    logMeasureSetMap a μ K =
      (-(((a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)))).toENNReal := by
  rw [logMeasureSetMap, Real.coe_toNNReal _ (inv_nonneg.2 ha.le)]

/-- For `0 < a` and a null compact set `μ K = 0`, `logMeasureSetMap a μ K = ⊤`. -/
@[simp]
theorem logMeasureSetMap_eq_top_of_measure_zero {a : ℝ} (ha : 0 < a) {μ : Measure X}
    {K : Compacts X} (hK : μ (K : Set X) = 0) :
    logMeasureSetMap a μ K = ⊤ := by
  rw [logMeasureSetMap_eq_of_pos ha, hK, ENNReal.log_zero,
    EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 ha))]
  simp

/-- For `0 < a`, `logMeasureSetMap a μ ⊥ = ⊤`. -/
@[grind =]
theorem logMeasureSetMap_bot {a : ℝ} (ha : 0 < a) (μ : Measure X) :
    logMeasureSetMap a μ ⊥ = ⊤ :=
  logMeasureSetMap_eq_top_of_measure_zero ha (by simp)

/-- Whenever `1 ≤ μ K`, `logMeasureSetMap a μ K = 0`. -/
theorem logMeasureSetMap_eq_zero_of_one_le (a : ℝ) {μ : Measure X} {K : Compacts X}
    (hK : 1 ≤ μ (K : Set X)) :
    logMeasureSetMap a μ K = 0 := by
  rw [logMeasureSetMap, EReal.toENNReal_eq_zero_iff]
  have hnonneg : (0 : EReal) ≤ ((Real.toNNReal a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X)) :=
    mul_nonneg (EReal.coe_nonneg.2 (Real.toNNReal _).2) (ENNReal.zero_le_log_iff.2 hK)
  simpa using EReal.neg_le_neg_iff.2 hnonneg

/-- Whenever `μ K = 1`, `logMeasureSetMap a μ K = 0`. -/
@[simp]
theorem logMeasureSetMap_eq_zero_of_measure_eq_one (a : ℝ) {μ : Measure X} {K : Compacts X}
    (hK : μ (K : Set X) = 1) :
    logMeasureSetMap a μ K = 0 :=
  logMeasureSetMap_eq_zero_of_one_le a hK.ge

/-- Whenever `μ K = ⊤`, `logMeasureSetMap a μ K = 0`. -/
@[simp]
theorem logMeasureSetMap_eq_zero_of_measure_eq_top (a : ℝ) {μ : Measure X} {K : Compacts X}
    (hK : μ (K : Set X) = ⊤) :
    logMeasureSetMap a μ K = 0 :=
  logMeasureSetMap_eq_zero_of_one_le a (hK ▸ le_top)

/-- For `0 < a` and `0 < μ K < ⊤`, `logMeasureSetMap a μ K` equals
`ENNReal.ofReal (-(a⁻¹ * Real.log (μ K).toReal))`. -/
theorem logMeasureSetMap_eq_ofReal {a : ℝ} (ha : 0 < a) {μ : Measure X} {K : Compacts X}
    (h0 : μ (K : Set X) ≠ 0) (htop : μ (K : Set X) ≠ ⊤) :
    logMeasureSetMap a μ K = ENNReal.ofReal (-(a⁻¹ * Real.log (μ (K : Set X)).toReal)) := by
  rw [logMeasureSetMap_eq_of_pos ha, ENNReal.log_pos_real h0 htop, ← EReal.coe_mul,
    ← EReal.coe_neg]
  rfl

/-- For `0 < a`, `logMeasureSetMap a μ K = ⊤` if and only if `μ K = 0`. -/
@[simp]
theorem logMeasureSetMap_eq_top_iff {a : ℝ} (ha : 0 < a) (μ : Measure X) (K : Compacts X) :
    logMeasureSetMap a μ K = ⊤ ↔ μ (K : Set X) = 0 := by
  refine ⟨fun h ↦ ?_, logMeasureSetMap_eq_top_of_measure_zero ha⟩
  by_contra h0
  by_cases htop : μ (K : Set X) = ⊤
  · rw [logMeasureSetMap_eq_zero_of_measure_eq_top a htop] at h
    exact ENNReal.zero_ne_top h
  · rw [logMeasureSetMap_eq_ofReal ha h0 htop] at h
    exact ENNReal.ofReal_ne_top h

/-- Coercing `logMeasureSetMap a μ K` back to `EReal` when `μ K ≤ 1` recovers
`-((Real.toNNReal a⁻¹ : ℝ) : EReal) * ENNReal.log (μ K)`. -/
theorem coe_logMeasureSetMap_of_le_one (a : ℝ) {μ : Measure X} {K : Compacts X}
    (hK : μ (K : Set X) ≤ 1) :
    (logMeasureSetMap a μ K : EReal) =
      -(((Real.toNNReal a⁻¹ : ℝ) : EReal) * ENNReal.log (μ (K : Set X))) := by
  rw [logMeasureSetMap, EReal.coe_toENNReal]
  exact EReal.neg_nonneg.2
    (mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (Real.toNNReal _).2)
      (ENNReal.log_le_zero_iff.2 hK))

/-- Upper-threshold characterization of `logMeasureSetMap`: for `0 < a` and any `c : ℝ≥0`,
`logMeasureSetMap a μ K ≤ c ↔ ENNReal.ofReal (Real.exp (-a * c)) ≤ μ K`. -/
theorem logMeasureSetMap_le_coe_iff {a : ℝ} (ha : 0 < a) (μ : Measure X) (K : Compacts X)
    (c : ℝ≥0) :
    logMeasureSetMap a μ K ≤ (c : ℝ≥0∞) ↔
      ENNReal.ofReal (Real.exp (-a * (c : ℝ))) ≤ μ (K : Set X) := by
  by_cases h0 : μ (K : Set X) = 0
  · simp [h0, ha, Real.exp_pos]
  by_cases htop : μ (K : Set X) = ⊤
  · simp [htop]
  rw [logMeasureSetMap_eq_ofReal ha h0 htop,
    ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
    ENNReal.ofReal_le_iff_le_toReal htop]
  have hr_pos : 0 < (μ (K : Set X)).toReal := ENNReal.toReal_pos h0 htop
  rw [← Real.log_le_log_iff (Real.exp_pos _) hr_pos, Real.log_exp]
  constructor <;> intro h
  · have h1 : -Real.log (μ (K : Set X)).toReal ≤ a * (c : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h ha.le
      rwa [mul_neg, mul_inv_cancel_left₀ ha.ne'] at hmul
    linarith
  · have h1 : -Real.log (μ (K : Set X)).toReal ≤ a * (c : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ha.le)
    rwa [mul_neg, inv_mul_cancel_left₀ ha.ne'] at hmul

/-- Strict lower-threshold characterization of `logMeasureSetMap`: for `0 < a` and any `c : ℝ≥0`,
`(c : ℝ≥0∞) < logMeasureSetMap a μ K ↔ μ K < ENNReal.ofReal (Real.exp (-a * c))`. -/
theorem coe_lt_logMeasureSetMap_iff {a : ℝ} (ha : 0 < a) (μ : Measure X) (K : Compacts X)
    (c : ℝ≥0) :
    (c : ℝ≥0∞) < logMeasureSetMap a μ K ↔
      μ (K : Set X) < ENNReal.ofReal (Real.exp (-a * (c : ℝ))) := by
  rw [← not_le, ← not_le, logMeasureSetMap_le_coe_iff ha]

/-- Strict upper-threshold characterization of `logMeasureSetMap`: for `0 < a` and `0 < c`,
`logMeasureSetMap a μ K < c ↔ ENNReal.ofReal (Real.exp (-a * c)) < μ K`. -/
theorem logMeasureSetMap_lt_coe_iff {a : ℝ} (ha : 0 < a) (μ : Measure X) (K : Compacts X)
    {c : ℝ≥0} (hc : 0 < c) :
    logMeasureSetMap a μ K < (c : ℝ≥0∞) ↔
      ENNReal.ofReal (Real.exp (-a * (c : ℝ))) < μ (K : Set X) := by
  by_cases h0 : μ (K : Set X) = 0
  · simp [h0, ha]
  by_cases htop : μ (K : Set X) = ⊤
  · simp [htop, ENNReal.coe_pos.2 hc, ENNReal.ofReal_lt_top]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  rw [logMeasureSetMap_eq_ofReal ha h0 htop, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff hc_pos,
    ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le htop]
  have hr_pos : 0 < (μ (K : Set X)).toReal := ENNReal.toReal_pos h0 htop
  rw [← Real.log_lt_log_iff (Real.exp_pos _) hr_pos, Real.log_exp]
  constructor <;> intro h
  · have h1 : -Real.log (μ (K : Set X)).toReal < a * (c : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left h ha
      rwa [mul_neg, mul_inv_cancel_left₀ ha.ne'] at hmul
    linarith
  · have h1 : -Real.log (μ (K : Set X)).toReal < a * (c : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.2 ha)
    rwa [mul_neg, inv_mul_cancel_left₀ ha.ne'] at hmul

/-- Lower-threshold characterization of `logMeasureSetMap`: for `0 < a` and `0 < c`,
`(c : ℝ≥0∞) ≤ logMeasureSetMap a μ K ↔ μ K ≤ ENNReal.ofReal (Real.exp (-a * c))`. -/
theorem coe_le_logMeasureSetMap_iff {a : ℝ} (ha : 0 < a) (μ : Measure X) (K : Compacts X)
    {c : ℝ≥0} (hc : 0 < c) :
    (c : ℝ≥0∞) ≤ logMeasureSetMap a μ K ↔
      μ (K : Set X) ≤ ENNReal.ofReal (Real.exp (-a * (c : ℝ))) := by
  rw [← not_lt, ← not_lt, logMeasureSetMap_lt_coe_iff ha μ K hc]

/-- `logMeasureSetMap a μ` is antitone with respect to inclusion of compact sets. -/
theorem antitone_logMeasureSetMap (a : ℝ) (μ : Measure X) :
    Antitone (logMeasureSetMap a μ) := by
  intro K₁ K₂ hle
  refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 ?_)
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hle))
    (EReal.coe_nonneg.2 (Real.toNNReal _).2)

/-- For `x ∈ K`, `logMeasureSetMap a (Measure.dirac x) K = 0`. -/
theorem logMeasureSetMap_dirac_of_mem (a : ℝ) {x : X} {K : Compacts X} (hx : x ∈ K) :
    logMeasureSetMap a (Measure.dirac x) K = 0 :=
  logMeasureSetMap_eq_zero_of_measure_eq_one a (Measure.dirac_apply_of_mem hx)

/-- On a Hausdorff space with measurable open sets, for `0 < a` and `x ∉ K`,
`logMeasureSetMap a (Measure.dirac x) K = ⊤`. -/
theorem logMeasureSetMap_dirac_of_notMem [T2Space X] [OpensMeasurableSpace X] {a : ℝ} (ha : 0 < a)
    {x : X} {K : Compacts X} (hx : x ∉ K) :
    logMeasureSetMap a (Measure.dirac x) K = ⊤ := by
  refine logMeasureSetMap_eq_top_of_measure_zero ha ?_
  rw [Measure.dirac_apply' x K.isCompact.isClosed.measurableSet, Set.indicator_of_notMem hx]

/-- On a Hausdorff space with measurable open sets, `logMeasureSetMap a (Measure.dirac x)` is
independent of `a > 0`. -/
theorem logMeasureSetMap_dirac_eq [T2Space X] [OpensMeasurableSpace X] {a a' : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (x : X) :
    logMeasureSetMap a (Measure.dirac x) = logMeasureSetMap a' (Measure.dirac x) := by
  ext K
  by_cases hx : x ∈ K
  · simp [hx]
  · simp [ha, ha', hx]

/-- **Lower semicontinuity of `logMeasureSetMap`** for any outer-regular measure `μ` (in particular,
any finite Borel measure on a pseudometrizable or Polish space). -/
theorem lowerSemicontinuous_logMeasureSetMap (a : ℝ) (μ : Measure X) [μ.OuterRegular] :
    LowerSemicontinuous (logMeasureSetMap a μ) := by
  intro K y hy
  by_cases ha : a ≤ 0
  · simp [ha] at hy
  push Not at ha
  lift y to ℝ≥0 using hy.ne_top
  have hlt : μ (K : Set X) < ENNReal.ofReal (Real.exp (-a * (y : ℝ))) :=
    (coe_lt_logMeasureSetMap_iff ha μ K y).1 hy
  obtain ⟨U, hKU, hUopen, hμU⟩ := (K : Set X).exists_isOpen_lt_of_lt _ hlt
  filter_upwards [(Compacts.isOpen_subsets_of_isOpen hUopen).mem_nhds hKU] with C hCU
  exact (coe_lt_logMeasureSetMap_iff ha μ C y).2 ((measure_mono hCU).trans_lt hμU)

/-- **Lower semicontinuity of `logMeasureSetMap`** for locally finite compact-inner-regular Borel
measures on `R1Space` (without requiring `OuterRegular`). -/
theorem lowerSemicontinuous_logMeasureSetMap_of_innerRegularCompactLTTop [R1Space X] [BorelSpace X]
    (a : ℝ) (μ : Measure X) [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] :
    LowerSemicontinuous (logMeasureSetMap a μ) := by
  intro K y hy
  by_cases ha : a ≤ 0
  · simp [ha] at hy
  push Not at ha
  lift y to ℝ≥0 using hy.ne_top
  have hlt : μ (K : Set X) < ENNReal.ofReal (Real.exp (-a * (y : ℝ))) :=
    (coe_lt_logMeasureSetMap_iff ha μ K y).1 hy
  obtain ⟨U, hKU, hUopen, hμU⟩ := K.isCompact.exists_isOpen_lt_of_lt _ hlt
  filter_upwards [(Compacts.isOpen_subsets_of_isOpen hUopen).mem_nhds hKU] with C hCU
  exact (coe_lt_logMeasureSetMap_iff ha μ C y).2 ((measure_mono hCU).trans_lt hμU)

/-- For `0 < a` and `μ K ≤ 1`, `ν C ≤ 1`, equality `logMeasureSetMap a μ K = logMeasureSetMap a ν C`
forces `μ K = ν C`. -/
theorem measure_eq_of_logMeasureSetMap_eq {a : ℝ} (ha : 0 < a) {μ ν : Measure X}
    {K C : Compacts X} (hμ : μ (K : Set X) ≤ 1) (hν : ν (C : Set X) ≤ 1)
    (h : logMeasureSetMap a μ K = logMeasureSetMap a ν C) :
    μ (K : Set X) = ν (C : Set X) := by
  have hE : (logMeasureSetMap a μ K : EReal) = (logMeasureSetMap a ν C : EReal) :=
    congrArg (fun z : ℝ≥0∞ ↦ (z : EReal)) h
  rw [coe_logMeasureSetMap_of_le_one a hμ, coe_logMeasureSetMap_of_le_one a hν, neg_inj,
    Real.coe_toNNReal _ (inv_nonneg.2 ha.le)] at hE
  have hlog : ENNReal.log (μ (K : Set X)) = ENNReal.log (ν (C : Set X)) := by
    have hmul := congrArg (fun z : EReal ↦ (a : EReal) * z) hE
    simpa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne'] using hmul
  exact ENNReal.log_injective hlog

/-- For `0 < a`, `logMeasureSetMap a` is injective on inner-regular probability measures on any
measurable topological space. -/
theorem logMeasureSetMap_injective_measure {a : ℝ}
    (ha : 0 < a) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.InnerRegular] [ν.InnerRegular]
    (h : logMeasureSetMap a μ = logMeasureSetMap a ν) :
    μ = ν := by
  ext s hs
  rw [Measure.InnerRegular.innerRegular.measure_eq_iSup hs,
    Measure.InnerRegular.innerRegular.measure_eq_iSup hs]
  refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun hK ↦ ?_
  exact measure_eq_of_logMeasureSetMap_eq ha prob_le_one prob_le_one (congrFun h ⟨K, hK⟩)

end LogMeasureSetMap

/-! ### Part 2: Infimal Rate Set-Maps -/

section InfRateSetMap

variable {X : Type*} [TopologicalSpace X]

/-- The infimal rate set-map $l_I \colon \mathfrak{K}(X) \to [0, \infty]$ associated to a rate
functional $I \colon X \to [0, \infty]$, given by $l_I(K) := \inf_{x \in K} I(x)$. -/
noncomputable def infRateSetMap (I : X → ℝ≥0∞) (K : Compacts X) : ℝ≥0∞ :=
  ⨅ x ∈ (K : Set X), I x

/-- Definitional expansion of `infRateSetMap`. -/
theorem infRateSetMap_def (I : X → ℝ≥0∞) :
    infRateSetMap I = fun K : Compacts X ↦ ⨅ x ∈ (K : Set X), I x :=
  rfl

/-- Pointwise evaluation of `infRateSetMap`. -/
theorem infRateSetMap_apply (I : X → ℝ≥0∞) (K : Compacts X) :
    infRateSetMap I K = ⨅ x ∈ (K : Set X), I x :=
  rfl

/-- On the empty compact set `⊥`, `infRateSetMap I ⊥ = ⊤`. -/
@[simp, grind =]
theorem infRateSetMap_bot (I : X → ℝ≥0∞) : infRateSetMap I ⊥ = ⊤ := by
  simp [infRateSetMap]

/-- On a singleton compact set `{x}`, `infRateSetMap I {x} = I x`. -/
@[simp, grind =]
theorem infRateSetMap_singleton (I : X → ℝ≥0∞) (x : X) : infRateSetMap I {x} = I x := by
  simp [infRateSetMap]

/-- On a binary union `K₁ ⊔ K₂`, `infRateSetMap I (K₁ ⊔ K₂) = min (infRateSetMap I K₁)
(infRateSetMap I K₂)`. -/
@[simp, grind =]
theorem infRateSetMap_sup (I : X → ℝ≥0∞) (K₁ K₂ : Compacts X) :
    infRateSetMap I (K₁ ⊔ K₂) = min (infRateSetMap I K₁) (infRateSetMap I K₂) := by
  rw [infRateSetMap, Compacts.coe_sup, iInf_union]
  rfl

/-- `infRateSetMap I` is antitone with respect to inclusion of compact sets. -/
theorem antitone_infRateSetMap (I : X → ℝ≥0∞) : Antitone (infRateSetMap I) :=
  fun _ _ hle ↦ biInf_mono hle

/-- `infRateSetMap` is monotone in the underlying functional `I`. -/
theorem monotone_infRateSetMap : Monotone (infRateSetMap (X := X)) :=
  fun _ _ hle _ ↦ iInf₂_mono fun x _ ↦ hle x

/-- `infRateSetMap` is unconditionally injective on `X → ℝ≥0∞` (recovered on singletons `{x}`). -/
theorem infRateSetMap_injective : Function.Injective (infRateSetMap (X := X)) := by
  intro I J h
  ext x
  simpa only [infRateSetMap_singleton] using congrFun h {x}

/-- If `I : X → ℝ≥0∞` is lower semicontinuous, then `infRateSetMap I : Compacts X → ℝ≥0∞` is
lower semicontinuous in the Vietoris topology. -/
theorem lowerSemicontinuous_infRateSetMap {I : X → ℝ≥0∞} (hI : LowerSemicontinuous I) :
    LowerSemicontinuous (infRateSetMap I) := by
  intro K y hy
  have hUopen : IsOpen {x : X | y < I x} := hI.isOpen_preimage y
  have hKU : (K : Set X) ⊆ {x : X | y < I x} := fun x hx ↦ hy.trans_le (iInf₂_le x hx)
  filter_upwards [(Compacts.isOpen_subsets_of_isOpen hUopen).mem_nhds hKU] with C hCU
  rcases (C : Set X).eq_empty_or_nonempty with hC0 | hCne
  · rw [Compacts.coe_eq_empty.1 hC0, infRateSetMap_bot]
    exact hy.trans_le le_top
  · obtain ⟨x₀, hx₀C, hx₀min⟩ := (hI.lowerSemicontinuousOn C).exists_isMinOn hCne C.isCompact
    have hEq : infRateSetMap I C = I x₀ :=
      le_antisymm (iInf₂_le x₀ hx₀C) (le_iInf₂ fun x hx ↦ hx₀min hx)
    rw [hEq]
    exact hCU hx₀C

/-- Evaluating `infRateSetMap` on `LSCMap.indicatorClosed hC` yields `0` when `K` meets `C`. -/
@[simp]
theorem infRateSetMap_indicatorClosed_of_nonempty {C : Set X} (hC : IsClosed C) {K : Compacts X}
    (hne : ((K : Set X) ∩ C).Nonempty) :
    infRateSetMap (LSCMap.indicatorClosed hC) K = 0 := by
  rcases hne with ⟨x, hxK, hxC⟩
  exact le_antisymm ((iInf₂_le x hxK).trans_eq (LSCMap.indicatorClosed_of_mem hC hxC)) zero_le

/-- Evaluating `infRateSetMap` on `LSCMap.indicatorClosed hC` yields `⊤` when `K` is disjoint
from `C`. -/
@[simp]
theorem infRateSetMap_indicatorClosed_of_disjoint {C : Set X} (hC : IsClosed C) {K : Compacts X}
    (hdisj : Disjoint (K : Set X) C) :
    infRateSetMap (LSCMap.indicatorClosed hC) K = ⊤ := by
  refine eq_top_iff.2 (le_iInf₂ fun x hxK ↦ ?_)
  rw [LSCMap.indicatorClosed_of_notMem hC (Set.disjoint_left.1 hdisj hxK)]

/-- On a Hausdorff space with measurable open sets, for `0 < a` and `x : X`,
`logMeasureSetMap a (Measure.dirac x)` coincides with
`infRateSetMap (LSCMap.indicatorClosed isClosed_singleton)`. -/
theorem logMeasureSetMap_dirac_eq_infRateSetMap [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {a : ℝ} (ha : 0 < a) (x : X) :
    logMeasureSetMap a (Measure.dirac x) =
      infRateSetMap (LSCMap.indicatorClosed (C := ({x} : Set X)) isClosed_singleton) := by
  ext K
  by_cases hx : x ∈ K
  · rw [logMeasureSetMap_dirac_of_mem a hx,
      infRateSetMap_indicatorClosed_of_nonempty isClosed_singleton ⟨x, hx, rfl⟩]
  · rw [logMeasureSetMap_dirac_of_notMem ha hx,
      infRateSetMap_indicatorClosed_of_disjoint isClosed_singleton
        (Set.disjoint_singleton_right.2 hx)]

/-- Equivalently, `logMeasureSetMap a (Measure.dirac x)` equals
`infRateSetMap (Set.indicator ({x}ᶜ) (fun _ ↦ ⊤))`. -/
theorem logMeasureSetMap_dirac_eq_infRateSetMap_indicator [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {a : ℝ} (ha : 0 < a) (x : X) :
    logMeasureSetMap a (Measure.dirac x) =
      infRateSetMap (Set.indicator ({x}ᶜ) (fun _ ↦ (⊤ : ℝ≥0∞))) := by
  rw [logMeasureSetMap_dirac_eq_infRateSetMap ha x]
  congr 1
  ext y
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy]

end InfRateSetMap

/-! ### Part 3: The Regular Set-Map Space $\mathcal{L}(X)$ -/

section RegularSetMapSpace

/-- The space $\mathcal{L}(X)$ of regular compact set-maps on a topological space $X$:
lower semicontinuous antitone functionals `Compacts X → ℝ≥0∞`, equipped with the topology
induced from Dal Maso's $\Gamma$-convergence topology on `LSCMap (Compacts X)`. -/
structure RegularSetMapSpace (X : Type*) [TopologicalSpace X] where
  /-- The underlying lower semicontinuous functional on `Compacts X`. -/
  toLSCMap : LSCMap (Compacts X)
  /-- Antitonicity with respect to inclusion of compact sets. -/
  antitone' : Antitone toLSCMap

namespace RegularSetMapSpace

variable {X : Type*} [TopologicalSpace X]

/-- `FunLike` instance identifying `RegularSetMapSpace X` with functions `Compacts X → ℝ≥0∞`. -/
instance instFunLike : FunLike (RegularSetMapSpace X) (Compacts X) ℝ≥0∞ where
  coe l := l.toLSCMap
  coe_injective l₁ l₂ h := by
    cases l₁
    cases l₂
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for `RegularSetMapSpace X`: two regular set-maps agree iff they coincide on
every compact set. -/
@[ext]
theorem ext {l₁ l₂ : RegularSetMapSpace X} (h : ∀ K : Compacts X, l₁ K = l₂ K) : l₁ = l₂ :=
  DFunLike.ext l₁ l₂ h

/-- Evaluation of a constructed `RegularSetMapSpace X`. -/
@[simp, grind =]
theorem coe_mk (l : LSCMap (Compacts X)) (hl : Antitone l) (K : Compacts X) :
    RegularSetMapSpace.mk l hl K = l K :=
  rfl

/-- Evaluation through `toLSCMap`. -/
@[simp, grind =]
theorem toLSCMap_apply (l : RegularSetMapSpace X) (K : Compacts X) :
    l.toLSCMap K = l K :=
  rfl

/-- `toLSCMap` is injective on `RegularSetMapSpace X`. -/
theorem toLSCMap_injective : Function.Injective (toLSCMap (X := X)) :=
  fun _ _ h ↦ ext fun K ↦ DFunLike.congr_fun h K

/-- Every element of `RegularSetMapSpace X` is lower semicontinuous on `Compacts X`. -/
theorem lowerSemicontinuous (l : RegularSetMapSpace X) : LowerSemicontinuous l :=
  l.toLSCMap.lowerSemicontinuous

/-- Every element of `RegularSetMapSpace X` is antitone on `Compacts X`. -/
theorem antitone (l : RegularSetMapSpace X) : Antitone l :=
  l.antitone'

/-- Constant regular set-map in `RegularSetMapSpace X`. -/
def const (c : ℝ≥0∞) : RegularSetMapSpace X :=
  ⟨LSCMap.const c, fun _ _ _ ↦ le_rfl⟩

/-- Evaluation of `RegularSetMapSpace.const`. -/
@[simp, grind =]
theorem const_apply (c : ℝ≥0∞) (K : Compacts X) : const c K = c :=
  rfl

/-- `RegularSetMapSpace X` is inhabited by `const 0`. -/
instance instInhabited : Inhabited (RegularSetMapSpace X) := ⟨const 0⟩

/-- `RegularSetMapSpace X` is unconditionally nontrivial (witnessed by `const 0 ≠ const 1` at
`⊥ : Compacts X`). -/
instance instNontrivial : Nontrivial (RegularSetMapSpace X) :=
  ⟨⟨const 0, const 1, fun h ↦ zero_ne_one (DFunLike.congr_fun h ⊥)⟩⟩

/-- Bundled logarithmic measure set-map in `RegularSetMapSpace X` for an outer-regular measure. -/
noncomputable def ofLogMeasure [MeasurableSpace X] (a : ℝ) (μ : Measure X) [μ.OuterRegular] :
    RegularSetMapSpace X :=
  ⟨⟨logMeasureSetMap a μ, lowerSemicontinuous_logMeasureSetMap a μ⟩,
    antitone_logMeasureSetMap a μ⟩

/-- Evaluation of `RegularSetMapSpace.ofLogMeasure`. -/
@[simp, grind =]
theorem ofLogMeasure_apply [MeasurableSpace X] (a : ℝ) (μ : Measure X) [μ.OuterRegular]
    (K : Compacts X) :
    ofLogMeasure a μ K = logMeasureSetMap a μ K :=
  rfl

/-- Bundled infimal rate set-map in `RegularSetMapSpace X` for `I : LSCMap X`. -/
noncomputable def ofInfRate (I : LSCMap X) : RegularSetMapSpace X :=
  ⟨⟨infRateSetMap I, lowerSemicontinuous_infRateSetMap I.lowerSemicontinuous⟩,
    antitone_infRateSetMap I⟩

/-- Evaluation of `RegularSetMapSpace.ofInfRate`. -/
@[simp, grind =]
theorem ofInfRate_apply (I : LSCMap X) (K : Compacts X) :
    ofInfRate I K = infRateSetMap I K :=
  rfl

/-- `ofInfRate` is injective on `LSCMap X`. -/
theorem ofInfRate_injective : Function.Injective (ofInfRate (X := X)) := by
  intro I J h
  exact DFunLike.coe_injective (infRateSetMap_injective (funext fun K ↦ DFunLike.congr_fun h K))

/-- Topology on `RegularSetMapSpace X` induced from Dal Maso's $\Gamma$-convergence topology on
`LSCMap (Compacts X)`. -/
instance instTopologicalSpace : TopologicalSpace (RegularSetMapSpace X) :=
  TopologicalSpace.induced toLSCMap inferInstance

/-- The canonical inclusion `toLSCMap : RegularSetMapSpace X → LSCMap (Compacts X)` is a
topological embedding. -/
theorem isEmbedding_toLSCMap : Topology.IsEmbedding (toLSCMap (X := X)) :=
  ⟨⟨rfl⟩, toLSCMap_injective⟩

/-- `RegularSetMapSpace X` is unconditionally `T1Space` for every topological space `X`. -/
instance instT1Space : T1Space (RegularSetMapSpace X) :=
  isEmbedding_toLSCMap.t1Space

/-- **Unconditional compactness of `RegularSetMapSpace X`** (extension of Dal Maso Theorem 10.6):
for every topological space `X`, `RegularSetMapSpace X` is compact in the $\Gamma$-convergence
topology. -/
instance instCompactSpace : CompactSpace (RegularSetMapSpace X) := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  intro F _
  let Φ : Set (Compacts X) → ℝ≥0∞ :=
    fun U ↦ (F.map fun l : RegularSetMapSpace X ↦ ⨅ C ∈ U, l C).lim
  have hΦ_tendsto : ∀ U : Set (Compacts X),
      Tendsto (fun l : RegularSetMapSpace X ↦ ⨅ C ∈ U, l C) F (𝓝 (Φ U)) :=
    fun U ↦ Ultrafilter.le_nhds_lim (F.map fun l : RegularSetMapSpace X ↦ ⨅ C ∈ U, l C)
  let f₀ : LSCMap (Compacts X) :=
    ⟨fun K ↦ ⨆ U ∈ 𝓝 K, Φ U, TauCeti.lowerSemicontinuous_iSup_nhds Φ⟩
  have hf₀_anti : Antitone f₀ := by
    intro K₁ K₂ hK
    refine iSup₂_le fun V hV ↦ ?_
    have hcont : Continuous (fun C : Compacts X ↦ C ⊔ K₂) := continuous_id.sup continuous_const
    have hU_nhds : (fun C : Compacts X ↦ C ⊔ K₂) ⁻¹' V ∈ 𝓝 K₁ := by
      have hsup : K₁ ⊔ K₂ = K₂ := sup_eq_right.2 hK
      exact hcont.continuousAt.preimage_mem_nhds (hsup.symm ▸ hV)
    refine le_iSup₂_of_le ((fun C : Compacts X ↦ C ⊔ K₂) ⁻¹' V) hU_nhds ?_
    refine le_of_tendsto_of_tendsto (hΦ_tendsto V) (hΦ_tendsto _) (Eventually.of_forall fun l ↦ ?_)
    refine le_iInf₂ fun C hCV ↦ ?_
    exact (iInf₂_le (C ⊔ K₂) hCV).trans (l.antitone le_sup_left)
  let l₀ : RegularSetMapSpace X := ⟨f₀, hf₀_anti⟩
  refine ⟨l₀, mem_univ l₀, ?_⟩
  rw [← tendsto_id', isEmbedding_toLSCMap.tendsto_nhds_iff, LSCMap.tendsto_nhds_iff]
  constructor
  · intro 𝒜 t h𝒜 ht𝒜
    have hcover : ∀ K ∈ 𝒜, ∃ U : Set (Compacts X), IsOpen U ∧ K ∈ U ∧ (t : ℝ≥0∞) < Φ U := by
      intro K hK𝒜
      have htK : (t : ℝ≥0∞) < f₀ K := ht𝒜.trans_le (iInf₂_le K hK𝒜)
      obtain ⟨s, hs⟩ := lt_iSup_iff.1 htK
      obtain ⟨hs_nhds, hts⟩ := lt_iSup_iff.1 hs
      obtain ⟨U, hUs, hUopen, hKU⟩ := mem_nhds_iff.1 hs_nhds
      have hΦle : Φ s ≤ Φ U :=
        le_of_tendsto_of_tendsto (hΦ_tendsto s) (hΦ_tendsto U)
          (Eventually.of_forall fun l ↦ le_iInf₂ fun C hCU ↦ iInf₂_le C (hUs hCU))
      exact ⟨U, hUopen, hKU, hts.trans_le hΦle⟩
    choose U hUopen hKU hUt using hcover
    classical
    let V : Compacts X → Set (Compacts X) := fun K ↦ if hK : K ∈ 𝒜 then U K hK else ∅
    obtain ⟨s, hs𝒜, hs_fin, hs_sub⟩ := h𝒜.elim_finite_subcover_image (c := V)
      (fun K hK ↦ by simp only [V, dite_eq_left hK]; exact hUopen K hK)
      (fun K hK ↦ mem_biUnion hK (by simp only [V, dite_eq_left hK]; exact hKU K hK))
    have hev : ∀ K ∈ s, ∀ᶠ l : RegularSetMapSpace X in (F : Filter (RegularSetMapSpace X)),
        (t : ℝ≥0∞) < ⨅ C ∈ V K, l C := by
      intro K hKs
      have hK𝒜 : K ∈ 𝒜 := hs𝒜 hKs
      simp only [V, dite_eq_left hK𝒜]
      exact (hΦ_tendsto (U K hK𝒜)).eventually (lt_mem_nhds (hUt K hK𝒜))
    filter_upwards [(eventually_all_finite hs_fin).2 hev] with l hl
    change (t : ℝ≥0∞) < ⨅ K ∈ 𝒜, l.toLSCMap K
    rw [LSCMap.coe_lt_biInf_iff_of_isCompact h𝒜 l.toLSCMap t]
    intro C hC𝒜
    obtain ⟨K, hKs, hCV⟩ := mem_iUnion₂.1 (hs_sub hC𝒜)
    exact (hl K hKs).trans_le (iInf₂_le C hCV)
  · intro U t hU htU
    obtain ⟨K, hK⟩ := iInf_lt_iff.1 htU
    obtain ⟨hKU, hKf⟩ := iInf_lt_iff.1 hK
    have hΦlt : Φ U < (t : ℝ≥0∞) := (le_iSup₂_of_le U (hU.mem_nhds hKU) le_rfl).trans_lt hKf
    exact (hΦ_tendsto U).eventually (gt_mem_nhds hΦlt)

/-- On any topological space `X` whose compact hyperspace `Compacts X` is first-countable (in
particular, any pseudometrizable space), sequential convergence in `RegularSetMapSpace X` is
equivalent to `TauCeti.TendstoGamma` on `Compacts X`. -/
theorem tendsto_iff_tendstoGamma [FirstCountableTopology (Compacts X)]
    {l : ℕ → RegularSetMapSpace X} {l₀ : RegularSetMapSpace X} :
    Tendsto l atTop (𝓝 l₀) ↔
      TauCeti.TendstoGamma (fun n K ↦ (l n K : EReal)) (fun K ↦ (l₀ K : EReal)) := by
  rw [isEmbedding_toLSCMap.tendsto_nhds_iff]
  exact LSCMap.tendsto_iff_tendstoGamma

/-- On any topological space `X` with `[FirstCountableTopology (Compacts X)]`, sequential
convergence in `RegularSetMapSpace X` is equivalent to equality of both `Γ`-limits. -/
theorem tendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq [FirstCountableTopology (Compacts X)]
    {l : ℕ → RegularSetMapSpace X} {l₀ : RegularSetMapSpace X} :
    Tendsto l atTop (𝓝 l₀) ↔
      TauCeti.gammaLiminf (fun n K ↦ (l n K : EReal)) = (fun K ↦ (l₀ K : EReal)) ∧
      TauCeti.gammaLimsup (fun n K ↦ (l n K : EReal)) = (fun K ↦ (l₀ K : EReal)) := by
  rw [isEmbedding_toLSCMap.tendsto_nhds_iff]
  exact LSCMap.tendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq

end RegularSetMapSpace

/-- **Downward-closed Vietoris open neighborhood lemma**: every open downward-closed subset `W` of
`Compacts X` containing a compact set `K` contains an upper Vietoris neighborhood
`{C : Compacts X | (C : Set X) ⊆ G}` for some open `G ⊇ K`. -/
theorem exists_vietorisUpper_subset_of_isOpen_antitone {X : Type*} [TopologicalSpace X]
    {W : Set (Compacts X)} (hWopen : IsOpen W)
    (hWdown : ∀ ⦃K₁ K₂ : Compacts X⦄, K₁ ≤ K₂ → K₂ ∈ W → K₁ ∈ W)
    {K : Compacts X} (hKW : K ∈ W) :
    ∃ G : Set X, IsOpen G ∧ (K : Set X) ⊆ G ∧ {C : Compacts X | (C : Set X) ⊆ G} ⊆ W := by
  obtain ⟨G, hGopen, hKG, hsand⟩ :=
    Compacts.exists_isOpen_sandwich_of_mem_nhds (hWopen.mem_nhds hKW)
  refine ⟨G, hGopen, hKG, fun C hCG ↦ ?_⟩
  have hsupW : C ⊔ K ∈ W := hsand (C ⊔ K) subset_union_right (union_subset hCG hKG)
  exact hWdown le_sup_left hsupW

/-! ### Part 4: Non-Vacuity and Separation Witnesses on `ℝ` -/

section Witnesses

/-- Non-vacuity and separation witness on `ℝ`: `ofLogMeasure 1 (Measure.dirac 0)` and
`ofLogMeasure 1 (Measure.dirac 1)` are distinct elements of `RegularSetMapSpace ℝ`, and
`ofLogMeasure 1 (Measure.dirac 0) = ofInfRate (LSCMap.indicatorClosed isClosed_singleton)`. -/
theorem RegularSetMapSpace.exists_nontrivial_real_witness :
    ∃ l₁ l₂ : RegularSetMapSpace ℝ,
      l₁ ≠ l₂ ∧
        l₁ = RegularSetMapSpace.ofLogMeasure 1 (Measure.dirac (0 : ℝ)) ∧
        l₁ = RegularSetMapSpace.ofInfRate
          (LSCMap.indicatorClosed (C := ({0} : Set ℝ)) isClosed_singleton) ∧
        l₂ = RegularSetMapSpace.ofLogMeasure 1 (Measure.dirac (1 : ℝ)) := by
  refine ⟨RegularSetMapSpace.ofLogMeasure 1 (Measure.dirac (0 : ℝ)),
    RegularSetMapSpace.ofLogMeasure 1 (Measure.dirac (1 : ℝ)), ?_, rfl, ?_, rfl⟩
  · intro h
    have h0 := DFunLike.congr_fun h ({0} : Compacts ℝ)
    simp at h0
  · ext K
    simpa only [RegularSetMapSpace.ofLogMeasure_apply, RegularSetMapSpace.ofInfRate_apply] using
      congrFun (logMeasureSetMap_dirac_eq_infRateSetMap zero_lt_one (0 : ℝ)) K

end Witnesses

end RegularSetMapSpace

end TauCeti.Probability
