module

public import PaperLib.Probability.PointProcess.CountingIntensity.Basic
public import PaperLib.Probability.PointProcess.StationaryPalm.Shift
public import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import PaperLib.Probability.PointProcess.SpecificEntropy
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Multivariate Linear and ReLU Hawkes Processes

Foundational API for multivariate point processes on the real line with finite mark space `ι`,
covering per-mark marginal measures, simple (orderly) locally finite marked point processes,
counting processes on `[0, t]`, finite-range and full-history linear Hawkes intensities, rectified
(ReLU) Hawkes intensities allowing inhibitory interaction kernels, extended-real point-process
log-likelihood and likelihood functionals, and stationary simple multivariate Hawkes predicates
coupled with Doob–Meyer stochastic intensities.

## Main declarations

- `ProbabilityTheory.markedMarginal`: per-mark marginal measure on `ℝ`, with linearity, Dirac
  evaluation, Giry measurability, and shift equivariance (`markedMarginal_markedShift`).
- `ProbabilityTheory.IsSimpleMarkedPointProcess`: almost-sure integer-valuedness, slice orderliness
  (`M ω ({t} ×ˢ Set.univ) ≤ 1`), and local finiteness on bounded time strips `[-T, T] ×ˢ Set.univ`.
- `ProbabilityTheory.markedCountProcess`: real-valued counting process on `[0, t]`.
- `ProbabilityTheory.hawkesLinearIntensity`, `ProbabilityTheory.hawkesFullLinearIntensity`,
  `ProbabilityTheory.hawkesReluIntensity`: finite-range linear, full-history linear, and rectified
  (ReLU) Hawkes conditional intensities.
- `ProbabilityTheory.pointProcessRawLogLikelihood`, `ProbabilityTheory.pointProcessLogLikelihood`,
  `ProbabilityTheory.pointProcessLikelihood`, `ProbabilityTheory.hawkesLinearLogLikelihood`,
  `ProbabilityTheory.hawkesReluLogLikelihood`: raw, `EReal`-valued, and `ℝ≥0∞`-valued
  point-process likelihood functionals on `[0, T]`.
- `ProbabilityTheory.IsMultivariateLinearHawkes`, `ProbabilityTheory.IsMultivariateReluHawkes`,
  `ProbabilityTheory.exists_isMultivariateLinearHawkes`,
  `ProbabilityTheory.not_isSimpleMarkedPointProcess_volume`,
  `ProbabilityTheory.not_isSimpleMarkedPointProcess_duplicate_marks`,
  `ProbabilityTheory.exists_hawkesLinearIntensity_lt_hawkesReluIntensity`,
  `ProbabilityTheory.exists_hawkesReluLogLikelihood_eq_bot`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

noncomputable section
public section

/-! ### Per-mark marginal measures -/

section MarkedMarginal
variable {ι : Type*} [MeasurableSpace ι]

/-- Per-mark marginal measure on `ℝ` obtained by restricting a marked measure `μ` on `ℝ × ι` to
the fiber `ℝ × {k}` and pushing forward to the time coordinate. -/
def markedMarginal (μ : Measure (ℝ × ι)) (k : ι) : Measure ℝ :=
  (μ.restrict (Set.univ ×ˢ ({k} : Set ι))).map Prod.fst

/-- Defining equation for `ProbabilityTheory.markedMarginal`. -/
theorem markedMarginal_def (μ : Measure (ℝ × ι)) (k : ι) :
    markedMarginal μ k = (μ.restrict (Set.univ ×ˢ ({k} : Set ι))).map Prod.fst := by rfl

/-- Evaluation of `markedMarginal μ k` on a measurable time set `B` equals `μ (B ×ˢ {k})`. -/
@[simp] theorem markedMarginal_apply [MeasurableSingletonClass ι] (μ : Measure (ℝ × ι)) (k : ι)
    {B : Set ℝ} (hB : MeasurableSet B) : markedMarginal μ k B = μ (B ×ˢ {k}) := by
  rw [markedMarginal_def, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply' (MeasurableSet.univ.prod (measurableSet_singleton k))]
  congr 1; ext ⟨x, i⟩; simp

/-- The per-mark marginal of the zero measure is zero. -/
@[simp] theorem markedMarginal_zero (k : ι) :
    markedMarginal (0 : Measure (ℝ × ι)) k = 0 := by simp [markedMarginal_def]

/-- `markedMarginal` is additive in the marked measure. -/
@[simp] theorem markedMarginal_add (μ ν : Measure (ℝ × ι)) (k : ι) :
    markedMarginal (μ + ν) k = markedMarginal μ k + markedMarginal ν k := by
  simp [markedMarginal_def, Measure.restrict_add, Measure.map_add _ _ measurable_fst]

/-- `markedMarginal` is positively homogeneous in the marked measure. -/
@[simp] theorem markedMarginal_smul (c : ℝ≥0∞) (μ : Measure (ℝ × ι)) (k : ι) :
    markedMarginal (c • μ) k = c • markedMarginal μ k := by
  ext B hB
  rw [markedMarginal_def, markedMarginal_def, Measure.restrict_smul,
    Measure.map_apply measurable_fst hB, smul_apply, smul_apply,
    Measure.map_apply measurable_fst hB]

/-- `markedMarginal` intertwines marked time-shifts with ordinary shifts on `ℝ`. -/
@[simp] theorem markedMarginal_markedShift [MeasurableSingletonClass ι] (s : ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) :
    markedMarginal (μ.markedShift s) k = (markedMarginal μ k).shift s := by
  ext B hB
  have hB' : MeasurableSet ((fun y : ℝ ↦ y - s) ⁻¹' B) := (measurable_id.sub measurable_const) hB
  rw [markedMarginal_apply _ k hB, Measure.shift_apply, markedMarginal_apply _ k hB',
    Measure.markedShift_apply]
  congr 1

/-- Evaluating `markedMarginal` on a Dirac mass at `(t, k)` yields the Dirac mass at `t`. -/
theorem markedMarginal_dirac_self [MeasurableSingletonClass ι] (t : ℝ) (k : ι) :
    markedMarginal (Measure.dirac (t, k)) k = Measure.dirac t := by
  ext B hB
  rw [markedMarginal_apply _ k hB, Measure.dirac_apply' _ (hB.prod (measurableSet_singleton k)),
    Measure.dirac_apply' _ hB]
  by_cases ht : t ∈ B <;> simp [ht]

/-- Evaluating `markedMarginal` at mark `k` on a Dirac mass at `(t, l)` with `l ≠ k` yields `0`. -/
theorem markedMarginal_dirac_ne [MeasurableSingletonClass ι] (t : ℝ) {l k : ι} (hlk : l ≠ k) :
    markedMarginal (Measure.dirac (t, l)) k = 0 := by
  ext B hB
  rw [markedMarginal_apply _ k hB, Measure.dirac_apply' _ (hB.prod (measurableSet_singleton k))]
  simp [hlk]

/-- Giry measurability of `μ ↦ markedMarginal μ k`. -/
@[fun_prop] theorem measurable_markedMarginal [MeasurableSingletonClass ι] (k : ι) :
    Measurable (fun μ : Measure (ℝ × ι) ↦ markedMarginal μ k) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hfun : (fun μ : Measure (ℝ × ι) ↦ markedMarginal μ k B) = fun μ ↦ μ (B ×ˢ {k}) := by
    ext μ; exact markedMarginal_apply μ k hB
  rw [hfun]; exact Measure.measurable_coe (hB.prod (measurableSet_singleton k))

/-- Each per-mark marginal of a stationary marked random measure on `ℝ × ι` is a stationary random
measure on `ℝ`. -/
theorem IsStationaryMarkedRandomMeasure.markedMarginal {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass ι] {P : Measure Ω} {M : Ω → Measure (ℝ × ι)}
    (h : IsStationaryMarkedRandomMeasure P M) (k : ι) :
    IsStationaryRandomMeasure P (fun ω ↦ markedMarginal (M ω) k) := by
  refine isStationaryRandomMeasure_iff.mpr
    ⟨h.isProbabilityMeasure, (measurable_markedMarginal k).comp h.measurable, fun s ↦ ?_⟩
  have hid := (h.identDistrib_markedShift s).comp (measurable_markedMarginal k)
  simpa [Function.comp_def, markedMarginal_markedShift] using hid
end MarkedMarginal

/-! ### Simple (orderly) locally finite marked point processes -/

section SimpleMarkedPointProcess
variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]

/-- A marked random measure `M` on `ℝ × ι` is a simple (orderly), locally finite marked point
process under `P` if `P`-almost surely `M ω` is integer-valued, assigns mass at most `1` to
every time slice `{t} × ι` (no simultaneous jumps across marks), and is finite on every bounded
time strip `[-T, T] × ι`. -/
def IsSimpleMarkedPointProcess (P : Measure Ω) (M : Ω → Measure (ℝ × ι)) : Prop :=
  ∀ᵐ ω ∂P,
    (M ω).IsIntegerValued ∧
    (∀ t : ℝ, M ω ({t} ×ˢ (Set.univ : Set ι)) ≤ 1) ∧
    (∀ T : ℝ, 0 ≤ T → M ω (Set.Icc (-T) T ×ˢ (Set.univ : Set ι)) < ∞)

/-- Defining equation for `ProbabilityTheory.IsSimpleMarkedPointProcess`. -/
theorem isSimpleMarkedPointProcess_def (P : Measure Ω) (M : Ω → Measure (ℝ × ι)) :
    IsSimpleMarkedPointProcess P M =
      (∀ᵐ ω ∂P,
        (M ω).IsIntegerValued ∧
        (∀ t : ℝ, M ω ({t} ×ˢ (Set.univ : Set ι)) ≤ 1) ∧
        (∀ T : ℝ, 0 ≤ T → M ω (Set.Icc (-T) T ×ˢ (Set.univ : Set ι)) < ∞)) := by rfl

/-- Characterization of `ProbabilityTheory.IsSimpleMarkedPointProcess`. -/
@[simp] theorem isSimpleMarkedPointProcess_iff {P : Measure Ω} {M : Ω → Measure (ℝ × ι)} :
    IsSimpleMarkedPointProcess P M ↔
      ∀ᵐ ω ∂P,
        (M ω).IsIntegerValued ∧
        (∀ t : ℝ, M ω ({t} ×ˢ (Set.univ : Set ι)) ≤ 1) ∧
        (∀ T : ℝ, 0 ≤ T → M ω (Set.Icc (-T) T ×ˢ (Set.univ : Set ι)) < ∞) := by exact Iff.rfl

/-- Extract almost-sure integer-valuedness from `IsSimpleMarkedPointProcess`. -/
theorem IsSimpleMarkedPointProcess.ae_isIntegerValued {P : Measure Ω} {M : Ω → Measure (ℝ × ι)}
    (h : IsSimpleMarkedPointProcess P M) : ∀ᵐ ω ∂P, (M ω).IsIntegerValued :=
  h.mono fun _ hω ↦ hω.1

/-- Extract almost-sure slice simplicity (`M ω ({t} ×ˢ Set.univ) ≤ 1`) from
`IsSimpleMarkedPointProcess`. -/
theorem IsSimpleMarkedPointProcess.ae_singleton_le_one {P : Measure Ω} {M : Ω → Measure (ℝ × ι)}
    (h : IsSimpleMarkedPointProcess P M) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, M ω ({t} ×ˢ (Set.univ : Set ι)) ≤ 1 :=
  h.mono fun _ hω ↦ hω.2.1

/-- Extract almost-sure local finiteness on bounded time strips from
`IsSimpleMarkedPointProcess`. -/
theorem IsSimpleMarkedPointProcess.ae_Icc_lt_top {P : Measure Ω} {M : Ω → Measure (ℝ × ι)}
    (h : IsSimpleMarkedPointProcess P M) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → M ω (Set.Icc (-T) T ×ˢ (Set.univ : Set ι)) < ∞ :=
  h.mono fun _ hω ↦ hω.2.2

/-- Each per-mark marginal of a simple marked point process is almost surely integer-valued. -/
theorem IsSimpleMarkedPointProcess.markedMarginal_ae_isIntegerValued {P : Measure Ω}
    {M : Ω → Measure (ℝ × ι)} (h : IsSimpleMarkedPointProcess P M) (k : ι) :
    ∀ᵐ ω ∂P, (markedMarginal (M ω) k).IsIntegerValued :=
  h.ae_isIntegerValued.mono fun _ hω ↦ hω.restrict.map

/-- Each per-mark marginal of a simple marked point process assigns mass at most `1` to every
singleton `{t}` almost surely. -/
theorem IsSimpleMarkedPointProcess.markedMarginal_ae_singleton_le_one [MeasurableSingletonClass ι]
    {P : Measure Ω} {M : Ω → Measure (ℝ × ι)} (h : IsSimpleMarkedPointProcess P M) (k : ι) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, markedMarginal (M ω) k {t} ≤ 1 :=
  h.ae_singleton_le_one.mono fun ω hω t ↦ by
    rw [markedMarginal_apply _ k (measurableSet_singleton t)]
    exact (measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans (hω t)
end SimpleMarkedPointProcess

/-! ### Marked counting processes -/

section MarkedCountProcess
variable {Ω ι : Type*} [MeasurableSpace ι]

/-- Real-valued counting process `N_k(t, ω) = (markedMarginal (M ω) k [0, t]).toReal` recording
the number of mark-`k` events in `[0, t]`. -/
def markedCountProcess (M : Ω → Measure (ℝ × ι)) (k : ι) (t : ℝ) (ω : Ω) : ℝ :=
  (markedMarginal (M ω) k (Set.Icc 0 t)).toReal

/-- Defining equation for `ProbabilityTheory.markedCountProcess`. -/
theorem markedCountProcess_def (M : Ω → Measure (ℝ × ι)) (k : ι) :
    markedCountProcess M k = fun t ω ↦ (markedMarginal (M ω) k (Set.Icc 0 t)).toReal := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.markedCountProcess`. -/
@[simp] theorem markedCountProcess_apply (M : Ω → Measure (ℝ × ι)) (k : ι) (t : ℝ) (ω : Ω) :
    markedCountProcess M k t ω = (markedMarginal (M ω) k (Set.Icc 0 t)).toReal := by rfl

/-- `markedCountProcess` is everywhere non-negative. -/
theorem markedCountProcess_nonneg (M : Ω → Measure (ℝ × ι)) (k : ι) (t : ℝ) (ω : Ω) :
    0 ≤ markedCountProcess M k t ω := ENNReal.toReal_nonneg

/-- For `t < 0`, `markedCountProcess` vanishes because `[0, t] = ∅`. -/
theorem markedCountProcess_eq_zero_of_lt_zero (M : Ω → Measure (ℝ × ι)) (k : ι) {t : ℝ}
    (ht : t < 0) (ω : Ω) : markedCountProcess M k t ω = 0 := by
  simp [Set.Icc_eq_empty (not_le.mpr ht)]
end MarkedCountProcess

/-! ### Linear and ReLU Hawkes intensities -/

section HawkesIntensity
variable {ι : Type*} [MeasurableSpace ι] [Fintype ι]

/-- Finite-range linear Hawkes intensity for mark `k` at time `t` with memory horizon `A`,
baseline vector `ν`, and interaction kernel matrix `h`. -/
def hawkesLinearIntensity (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) : ℝ :=
  ν k + ∑ l : ι, ∫ u in Set.Ico (t - A) t, h l k (t - u) ∂(markedMarginal μ l)

/-- Defining equation for `ProbabilityTheory.hawkesLinearIntensity`. -/
theorem hawkesLinearIntensity_def (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) :
    hawkesLinearIntensity A ν h μ k =
      fun t ↦ ν k + ∑ l : ι, ∫ u in Set.Ico (t - A) t, h l k (t - u) ∂(markedMarginal μ l) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.hawkesLinearIntensity`. -/
@[simp] theorem hawkesLinearIntensity_apply (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) :
    hawkesLinearIntensity A ν h μ k t =
      ν k + ∑ l : ι, ∫ u in Set.Ico (t - A) t, h l k (t - u) ∂(markedMarginal μ l) := by rfl

/-- Full-history linear Hawkes intensity integrating over `(-∞, t)`. -/
def hawkesFullLinearIntensity (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) : ℝ :=
  ν k + ∑ l : ι, ∫ u in Set.Iio t, h l k (t - u) ∂(markedMarginal μ l)

/-- Defining equation for `ProbabilityTheory.hawkesFullLinearIntensity`. -/
theorem hawkesFullLinearIntensity_def (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) :
    hawkesFullLinearIntensity ν h μ k =
      fun t ↦ ν k + ∑ l : ι, ∫ u in Set.Iio t, h l k (t - u) ∂(markedMarginal μ l) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.hawkesFullLinearIntensity`. -/
@[simp] theorem hawkesFullLinearIntensity_apply (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) :
    hawkesFullLinearIntensity ν h μ k t =
      ν k + ∑ l : ι, ∫ u in Set.Iio t, h l k (t - u) ∂(markedMarginal μ l) := by rfl

/-- When each kernel `h l k` is supported inside `[0, A]`, the full-history linear Hawkes
intensity agrees with the finite-range intensity over `[t - A, t)`. -/
theorem hawkesFullLinearIntensity_eq_hawkesLinearIntensity (A : ℝ) (ν : ι → ℝ)
    (h : ι → ι → ℝ → ℝ) (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ)
    (hsupp : ∀ l, Function.support (h l k) ⊆ Set.Icc 0 A) :
    hawkesFullLinearIntensity ν h μ k t = hawkesLinearIntensity A ν h μ k t := by
  simp only [hawkesFullLinearIntensity_apply, hawkesLinearIntensity_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iio.nullMeasurableSet
    (fun _ hu ↦ hu.2) (Filter.Eventually.of_forall fun u hu ↦ ?_)
  have hlt : u < t - A := by by_contra hge; exact hu.2 ⟨not_lt.mp hge, hu.1⟩
  have hnotmem : t - u ∉ Set.Icc 0 A := fun hmem ↦ by linarith [hmem.2]
  by_contra hne; exact hnotmem (hsupp l hne)

/-- Under non-negative interaction kernels, the linear Hawkes intensity is bounded below by the
background rate `ν k`. -/
theorem hawkesLinearIntensity_ge_bg (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) (hh : ∀ l x, 0 ≤ h l k x) :
    ν k ≤ hawkesLinearIntensity A ν h μ k t := by
  rw [hawkesLinearIntensity_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ integral_nonneg fun u ↦ hh l (t - u))

/-- With zero interaction kernel, `hawkesLinearIntensity` reduces to the background rate `ν k`. -/
theorem hawkesLinearIntensity_zero_kernel (A : ℝ) (ν : ι → ℝ) (μ : Measure (ℝ × ι)) (k : ι)
    (t : ℝ) : hawkesLinearIntensity A ν 0 μ k t = ν k := by simp [hawkesLinearIntensity_apply]

/-- Time-shift equivariance of `hawkesLinearIntensity` under `Measure.markedShift`. -/
theorem hawkesLinearIntensity_markedShift [MeasurableSingletonClass ι] (A : ℝ) (ν : ι → ℝ)
    (h : ι → ι → ℝ → ℝ) (s : ℝ) (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) :
    hawkesLinearIntensity A ν h (μ.markedShift s) k t =
      hawkesLinearIntensity A ν h μ k (t + s) := by
  simp only [hawkesLinearIntensity_apply, markedMarginal_markedShift]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.subRight s
  have he : ∀ v : ℝ, e v = v - s := fun _ ↦ rfl
  have hshift : (markedMarginal μ l).shift s = (markedMarginal μ l).map e := by
    rw [Measure.shift_def]; rfl
  have hpre : e ⁻¹' Set.Ico (t - A) t = Set.Ico (t + s - A) (t + s) := by
    ext v; simp only [Set.mem_preimage, he, Set.mem_Ico]
    constructor <;> intro hv <;> constructor <;> linarith [hv.1, hv.2]
  rw [hshift, Measure.restrict_map e.measurable measurableSet_Ico, hpre,
    e.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [he]; ring_nf

/-- Additivity of `hawkesLinearIntensity` in `(ν, h)` under local integrability. -/
theorem hawkesLinearIntensity_add (A : ℝ) (ν₁ ν₂ : ι → ℝ) (h₁ h₂ : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ)
    (h₁_int : ∀ l, IntegrableOn (fun u ↦ h₁ l k (t - u)) (Set.Ico (t - A) t) (markedMarginal μ l))
    (h₂_int : ∀ l, IntegrableOn (fun u ↦ h₂ l k (t - u)) (Set.Ico (t - A) t) (markedMarginal μ l)) :
    hawkesLinearIntensity A (ν₁ + ν₂) (h₁ + h₂) μ k t =
      hawkesLinearIntensity A ν₁ h₁ μ k t + hawkesLinearIntensity A ν₂ h₂ μ k t := by
  simp only [hawkesLinearIntensity_apply, Pi.add_apply]
  have hsum :
      ∑ l : ι, ∫ u in Set.Ico (t - A) t, (h₁ l k (t - u) + h₂ l k (t - u)) ∂(markedMarginal μ l) =
        (∑ l : ι, ∫ u in Set.Ico (t - A) t, h₁ l k (t - u) ∂(markedMarginal μ l)) +
        (∑ l : ι, ∫ u in Set.Ico (t - A) t, h₂ l k (t - u) ∂(markedMarginal μ l)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ integral_add (h₁_int l) (h₂_int l)
  rw [hsum]; ring

/-- Scalar homogeneity of `hawkesLinearIntensity` in `(ν, h)`. -/
theorem hawkesLinearIntensity_smul (A c : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) :
    hawkesLinearIntensity A (c • ν) (c • h) μ k t = c * hawkesLinearIntensity A ν h μ k t := by
  simp only [hawkesLinearIntensity_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    ← Finset.mul_sum]; ring

/-- Subtractivity of `hawkesLinearIntensity` in `(ν, h)` under local integrability. -/
theorem hawkesLinearIntensity_sub (A : ℝ) (ν₁ ν₂ : ι → ℝ) (h₁ h₂ : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ)
    (h₁_int : ∀ l, IntegrableOn (fun u ↦ h₁ l k (t - u)) (Set.Ico (t - A) t) (markedMarginal μ l))
    (h₂_int : ∀ l, IntegrableOn (fun u ↦ h₂ l k (t - u)) (Set.Ico (t - A) t) (markedMarginal μ l)) :
    hawkesLinearIntensity A (ν₁ - ν₂) (h₁ - h₂) μ k t =
      hawkesLinearIntensity A ν₁ h₁ μ k t - hawkesLinearIntensity A ν₂ h₂ μ k t := by
  simp only [hawkesLinearIntensity_apply, Pi.sub_apply]
  have hsum :
      ∑ l : ι, ∫ u in Set.Ico (t - A) t, (h₁ l k (t - u) - h₂ l k (t - u)) ∂(markedMarginal μ l) =
        (∑ l : ι, ∫ u in Set.Ico (t - A) t, h₁ l k (t - u) ∂(markedMarginal μ l)) -
        (∑ l : ι, ∫ u in Set.Ico (t - A) t, h₂ l k (t - u) ∂(markedMarginal μ l)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ integral_sub (h₁_int l) (h₂_int l)
  rw [hsum]; ring

/-- Rectified (ReLU) Hawkes intensity `max 0 (hawkesLinearIntensity A ν h μ k t)`, ensuring
non-negativity even when interaction kernels take negative (inhibitory) values. -/
def hawkesReluIntensity (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) : ℝ :=
  max 0 (hawkesLinearIntensity A ν h μ k t)

/-- Defining equation for `ProbabilityTheory.hawkesReluIntensity`. -/
theorem hawkesReluIntensity_def (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) :
    hawkesReluIntensity A ν h μ k = fun t ↦ max 0 (hawkesLinearIntensity A ν h μ k t) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.hawkesReluIntensity`. -/
@[simp] theorem hawkesReluIntensity_apply (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) :
    hawkesReluIntensity A ν h μ k t = max 0 (hawkesLinearIntensity A ν h μ k t) := by rfl

/-- `hawkesReluIntensity` is everywhere non-negative. -/
theorem hawkesReluIntensity_nonneg (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) : 0 ≤ hawkesReluIntensity A ν h μ k t := le_max_left 0 _

/-- For non-negative background `ν k` and non-negative kernels `h l k`, `hawkesReluIntensity`
coincides with `hawkesLinearIntensity`. -/
theorem hawkesReluIntensity_eq_linear_of_nonneg (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) (hν : 0 ≤ ν k) (hh : ∀ l x, 0 ≤ h l k x) :
    hawkesReluIntensity A ν h μ k t = hawkesLinearIntensity A ν h μ k t :=
  max_eq_right (hν.trans (hawkesLinearIntensity_ge_bg A ν h μ k t hh))

/-- With zero interaction kernel, `hawkesReluIntensity` reduces to `max 0 (ν k)`. -/
theorem hawkesReluIntensity_zero_kernel (A : ℝ) (ν : ι → ℝ) (μ : Measure (ℝ × ι)) (k : ι)
    (t : ℝ) : hawkesReluIntensity A ν 0 μ k t = max 0 (ν k) := by
  rw [hawkesReluIntensity_apply, hawkesLinearIntensity_zero_kernel]

/-- Time-shift equivariance of `hawkesReluIntensity` under `Measure.markedShift`. -/
theorem hawkesReluIntensity_markedShift [MeasurableSingletonClass ι] (A : ℝ) (ν : ι → ℝ)
    (h : ι → ι → ℝ → ℝ) (s : ℝ) (μ : Measure (ℝ × ι)) (k : ι) (t : ℝ) :
    hawkesReluIntensity A ν h (μ.markedShift s) k t = hawkesReluIntensity A ν h μ k (t + s) := by
  rw [hawkesReluIntensity_apply, hawkesLinearIntensity_markedShift, hawkesReluIntensity_apply]
end HawkesIntensity

/-! ### Point-process and Hawkes log-likelihoods and likelihoods -/

section LogLikelihood
variable {ι : Type*} [MeasurableSpace ι] [Fintype ι]

/-- Raw real-valued point-process log-likelihood integral on `[0, T]` for a mark-indexed
intensity family `lam` and a marked counting measure `μ`. -/
def pointProcessRawLogLikelihood (T : ℝ) (lam : ι → ℝ → ℝ) (μ : Measure (ℝ × ι)) : ℝ :=
  ∑ k : ι, ((∫ t in Set.Icc 0 T, Real.log (lam k t) ∂(markedMarginal μ k)) -
    ∫ t in Set.Icc 0 T, lam k t)

/-- Defining equation for `ProbabilityTheory.pointProcessRawLogLikelihood`. -/
theorem pointProcessRawLogLikelihood_def (T : ℝ) (lam : ι → ℝ → ℝ) :
    pointProcessRawLogLikelihood T lam =
      fun μ ↦ ∑ k : ι, ((∫ t in Set.Icc 0 T, Real.log (lam k t) ∂(markedMarginal μ k)) -
        ∫ t in Set.Icc 0 T, lam k t) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pointProcessRawLogLikelihood`. -/
@[simp] theorem pointProcessRawLogLikelihood_apply (T : ℝ) (lam : ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) :
    pointProcessRawLogLikelihood T lam μ =
      ∑ k : ι, ((∫ t in Set.Icc 0 T, Real.log (lam k t) ∂(markedMarginal μ k)) -
        ∫ t in Set.Icc 0 T, lam k t) := by rfl

/-- For `T < 0`, `pointProcessRawLogLikelihood` vanishes because `[0, T] = ∅`. -/
theorem pointProcessRawLogLikelihood_eq_zero_of_lt_zero {T : ℝ} (hT : T < 0) (lam : ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) : pointProcessRawLogLikelihood T lam μ = 0 := by
  simp [pointProcessRawLogLikelihood_apply, Set.Icc_eq_empty (not_le.mpr hT)]

/-- Extended-real point-process log-likelihood on `[0, T]` for a mark-indexed intensity family
`lam` and a marked counting measure `μ`, taking the value `⊥` (`-∞`) whenever some mark `k`
assigns non-zero mass to `{t ∈ [0, T] | lam k t ≤ 0}` (preventing `Real.log 0 = 0`
artifacts). -/
def pointProcessLogLikelihood (T : ℝ) (lam : ι → ℝ → ℝ) (μ : Measure (ℝ × ι)) : EReal :=
  if ∃ k : ι, markedMarginal μ k {t ∈ Set.Icc 0 T | lam k t ≤ 0} ≠ 0 then ⊥
  else (pointProcessRawLogLikelihood T lam μ : EReal)

/-- Defining equation for `ProbabilityTheory.pointProcessLogLikelihood`. -/
theorem pointProcessLogLikelihood_def (T : ℝ) (lam : ι → ℝ → ℝ) :
    pointProcessLogLikelihood T lam =
      fun μ ↦ if ∃ k : ι, markedMarginal μ k {t ∈ Set.Icc 0 T | lam k t ≤ 0} ≠ 0 then ⊥
        else (pointProcessRawLogLikelihood T lam μ : EReal) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pointProcessLogLikelihood`. -/
@[simp] theorem pointProcessLogLikelihood_apply (T : ℝ) (lam : ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) :
    pointProcessLogLikelihood T lam μ =
      if ∃ k : ι, markedMarginal μ k {t ∈ Set.Icc 0 T | lam k t ≤ 0} ≠ 0 then ⊥
      else (pointProcessRawLogLikelihood T lam μ : EReal) := by rfl

/-- `pointProcessLogLikelihood` equals `⊥` if and only if some mark `k` assigns non-zero mass
to `{t ∈ [0, T] | lam k t ≤ 0}`. -/
theorem pointProcessLogLikelihood_eq_bot_iff (T : ℝ) (lam : ι → ℝ → ℝ) (μ : Measure (ℝ × ι)) :
    pointProcessLogLikelihood T lam μ = ⊥ ↔
      ∃ k : ι, markedMarginal μ k {t ∈ Set.Icc 0 T | lam k t ≤ 0} ≠ 0 := by
  rw [pointProcessLogLikelihood_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (EReal.coe_ne_bot _) h

/-- When `lam k t > 0` for every mark `k` and every `t ∈ [0, T]`, `pointProcessLogLikelihood`
coincides with the real-valued `pointProcessRawLogLikelihood` coerced to `EReal`. -/
theorem pointProcessLogLikelihood_eq_coe_of_pos (T : ℝ) (lam : ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (hpos : ∀ k : ι, ∀ t ∈ Set.Icc 0 T, 0 < lam k t) :
    pointProcessLogLikelihood T lam μ = (pointProcessRawLogLikelihood T lam μ : EReal) := by
  rw [pointProcessLogLikelihood_apply]
  refine ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ False.elim ?_
  have hemp : {t ∈ Set.Icc 0 T | lam k t ≤ 0} = ∅ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun ht ↦ hpos k t ht
  rw [hemp, measure_empty] at hk
  exact hk rfl

/-- For `T < 0`, `pointProcessLogLikelihood` vanishes because `[0, T] = ∅`. -/
theorem pointProcessLogLikelihood_eq_zero_of_lt_zero {T : ℝ} (hT : T < 0) (lam : ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) : pointProcessLogLikelihood T lam μ = 0 := by
  have hpos : ∀ k : ι, ∀ t ∈ Set.Icc 0 T, 0 < lam k t := fun _ _ ht ↦
    False.elim (not_le.mpr hT (ht.1.trans ht.2))
  rw [pointProcessLogLikelihood_eq_coe_of_pos T lam μ hpos,
    pointProcessRawLogLikelihood_eq_zero_of_lt_zero hT, EReal.coe_zero]

/-- Non-negative extended-real point-process likelihood on `[0, T]`, taking the value `0`
whenever some mark `k` assigns non-zero mass to `{t ∈ [0, T] | lam k t ≤ 0}` and
`ENNReal.ofReal (Real.exp (pointProcessRawLogLikelihood T lam μ))` otherwise. -/
def pointProcessLikelihood (T : ℝ) (lam : ι → ℝ → ℝ) (μ : Measure (ℝ × ι)) : ℝ≥0∞ :=
  if ∃ k : ι, markedMarginal μ k {t ∈ Set.Icc 0 T | lam k t ≤ 0} ≠ 0 then 0
  else ENNReal.ofReal (Real.exp (pointProcessRawLogLikelihood T lam μ))

/-- Defining equation for `ProbabilityTheory.pointProcessLikelihood`. -/
theorem pointProcessLikelihood_def (T : ℝ) (lam : ι → ℝ → ℝ) :
    pointProcessLikelihood T lam =
      fun μ ↦ if ∃ k : ι, markedMarginal μ k {t ∈ Set.Icc 0 T | lam k t ≤ 0} ≠ 0 then 0
        else ENNReal.ofReal (Real.exp (pointProcessRawLogLikelihood T lam μ)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pointProcessLikelihood`. -/
@[simp] theorem pointProcessLikelihood_apply (T : ℝ) (lam : ι → ℝ → ℝ) (μ : Measure (ℝ × ι)) :
    pointProcessLikelihood T lam μ =
      if ∃ k : ι, markedMarginal μ k {t ∈ Set.Icc 0 T | lam k t ≤ 0} ≠ 0 then 0
      else ENNReal.ofReal (Real.exp (pointProcessRawLogLikelihood T lam μ)) := by rfl

/-- `pointProcessLikelihood` equals `0` if and only if some mark `k` assigns non-zero mass to
`{t ∈ [0, T] | lam k t ≤ 0}`. -/
theorem pointProcessLikelihood_eq_zero_iff (T : ℝ) (lam : ι → ℝ → ℝ) (μ : Measure (ℝ × ι)) :
    pointProcessLikelihood T lam μ = 0 ↔
      ∃ k : ι, markedMarginal μ k {t ∈ Set.Icc 0 T | lam k t ≤ 0} ≠ 0 := by
  rw [pointProcessLikelihood_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) h

/-- Extended-real point-process log-likelihood on `[0, T]` evaluated at the linear Hawkes
intensity. -/
def hawkesLinearLogLikelihood (T A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) : EReal :=
  pointProcessLogLikelihood T (fun k t ↦ hawkesLinearIntensity A ν h μ k t) μ

/-- Defining equation for `ProbabilityTheory.hawkesLinearLogLikelihood`. -/
theorem hawkesLinearLogLikelihood_def (T A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ) :
    hawkesLinearLogLikelihood T A ν h =
      fun μ ↦ pointProcessLogLikelihood T (fun k t ↦ hawkesLinearIntensity A ν h μ k t) μ := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.hawkesLinearLogLikelihood`. -/
@[simp] theorem hawkesLinearLogLikelihood_apply (T A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) :
    hawkesLinearLogLikelihood T A ν h μ =
      pointProcessLogLikelihood T (fun k t ↦ hawkesLinearIntensity A ν h μ k t) μ := by rfl

/-- Extended-real point-process log-likelihood on `[0, T]` evaluated at the ReLU Hawkes
intensity. -/
def hawkesReluLogLikelihood (T A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) : EReal :=
  pointProcessLogLikelihood T (fun k t ↦ hawkesReluIntensity A ν h μ k t) μ

/-- Defining equation for `ProbabilityTheory.hawkesReluLogLikelihood`. -/
theorem hawkesReluLogLikelihood_def (T A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ) :
    hawkesReluLogLikelihood T A ν h =
      fun μ ↦ pointProcessLogLikelihood T (fun k t ↦ hawkesReluIntensity A ν h μ k t) μ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.hawkesReluLogLikelihood`. -/
@[simp] theorem hawkesReluLogLikelihood_apply (T A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) :
    hawkesReluLogLikelihood T A ν h μ =
      pointProcessLogLikelihood T (fun k t ↦ hawkesReluIntensity A ν h μ k t) μ := by rfl

/-- Under non-negative baselines and non-negative interaction kernels, the ReLU and linear Hawkes
log-likelihoods coincide. -/
theorem hawkesReluLogLikelihood_eq_linear_of_nonneg (T A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (hν : ∀ k, 0 ≤ ν k) (hh : ∀ l k x, 0 ≤ h l k x) :
    hawkesReluLogLikelihood T A ν h μ = hawkesLinearLogLikelihood T A ν h μ := by
  simp only [hawkesReluLogLikelihood_apply, hawkesLinearLogLikelihood_apply]
  congr 1; ext k t
  exact hawkesReluIntensity_eq_linear_of_nonneg A ν h μ k t (hν k) (fun l x ↦ hh l k x)

/-- With strictly positive baselines and non-negative interaction kernels,
`hawkesLinearLogLikelihood` coincides with the real-valued `pointProcessRawLogLikelihood`
coerced to `EReal`. -/
theorem hawkesLinearLogLikelihood_eq_coe_of_pos (T A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ)
    (μ : Measure (ℝ × ι)) (hν : ∀ k, 0 < ν k) (hh : ∀ l k x, 0 ≤ h l k x) :
    hawkesLinearLogLikelihood T A ν h μ =
      (pointProcessRawLogLikelihood T (fun k t ↦ hawkesLinearIntensity A ν h μ k t) μ : EReal) := by
  rw [hawkesLinearLogLikelihood_apply]
  refine pointProcessLogLikelihood_eq_coe_of_pos T _ μ fun k t _ ↦ ?_
  exact (hν k).trans_le (hawkesLinearIntensity_ge_bg A ν h μ k t fun l x ↦ hh l k x)

/-- With zero interaction kernel, `0 ≤ T`, and strictly positive baselines `ν k`, the linear
Hawkes log-likelihood reduces to the homogeneous Poisson log-likelihood in `EReal`. -/
theorem hawkesLinearLogLikelihood_zero_kernel {T : ℝ} (hT : 0 ≤ T) (A : ℝ) (ν : ι → ℝ)
    (μ : Measure (ℝ × ι)) (hν : ∀ k, 0 < ν k) :
    hawkesLinearLogLikelihood T A ν 0 μ =
      (((∑ k : ι,
          ((markedMarginal μ k (Set.Icc 0 T)).toReal * Real.log (ν k) -
            T * ν k)) : ℝ) : EReal) := by
  rw [hawkesLinearLogLikelihood_eq_coe_of_pos T A ν 0 μ hν (fun _ _ _ ↦ le_rfl)]
  congr 1
  rw [pointProcessRawLogLikelihood_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : (fun t ↦ hawkesLinearIntensity A ν 0 μ k t) = fun _ ↦ ν k := by
    ext t; exact hawkesLinearIntensity_zero_kernel A ν μ k t
  simp only [hconst, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hT]
end LogLikelihood

/-! ### Stationary simple multivariate Hawkes predicates -/

section MultivariateHawkesPredicates
variable {Ω ι : Type*} {m : MeasurableSpace Ω} [MeasurableSpace ι] [Fintype ι]

/-- A marked random measure `M` on `(Ω, ℱ, P)` is a stationary multivariate linear Hawkes process
with horizon `A`, baseline `ν`, and kernel `h` if `M` is a simple (orderly) locally finite marked
point process, `M` is stationary, and for every mark `k` the linear Hawkes intensity is an
`(ℱ, P)`-stochastic intensity of `markedCountProcess M k`. -/
def IsMultivariateLinearHawkes (ℱ : Filtration ℝ m) (P : Measure Ω) (M : Ω → Measure (ℝ × ι))
    (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ) : Prop :=
  IsSimpleMarkedPointProcess P M ∧
    IsStationaryMarkedRandomMeasure P M ∧
    ∀ k : ι, IsStochasticIntensity ℱ P (markedCountProcess M k)
      (fun t ω ↦ hawkesLinearIntensity A ν h (M ω) k t)

/-- Defining equation for `ProbabilityTheory.IsMultivariateLinearHawkes`. -/
theorem isMultivariateLinearHawkes_def (ℱ : Filtration ℝ m) (P : Measure Ω)
    (M : Ω → Measure (ℝ × ι)) (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ) :
    IsMultivariateLinearHawkes ℱ P M A ν h =
      (IsSimpleMarkedPointProcess P M ∧
        IsStationaryMarkedRandomMeasure P M ∧
        ∀ k : ι, IsStochasticIntensity ℱ P (markedCountProcess M k)
          (fun t ω ↦ hawkesLinearIntensity A ν h (M ω) k t)) := by rfl
section
variable {ℱ : Filtration ℝ m} {P : Measure Ω} {M : Ω → Measure (ℝ × ι)} {A : ℝ} {ν : ι → ℝ}
  {h : ι → ι → ℝ → ℝ}
/-- Characterization of `ProbabilityTheory.IsMultivariateLinearHawkes`. -/
@[simp] theorem isMultivariateLinearHawkes_iff :
    IsMultivariateLinearHawkes ℱ P M A ν h ↔
      IsSimpleMarkedPointProcess P M ∧
        IsStationaryMarkedRandomMeasure P M ∧
        ∀ k : ι, IsStochasticIntensity ℱ P (markedCountProcess M k)
          (fun t ω ↦ hawkesLinearIntensity A ν h (M ω) k t) := by exact Iff.rfl

/-- Extract marked point-process simplicity from `IsMultivariateLinearHawkes`. -/
theorem IsMultivariateLinearHawkes.isSimpleMarkedPointProcess
    (hH : IsMultivariateLinearHawkes ℱ P M A ν h) :
    IsSimpleMarkedPointProcess P M := (isMultivariateLinearHawkes_iff.mp hH).1

/-- Extract marked stationarity from `IsMultivariateLinearHawkes`. -/
theorem IsMultivariateLinearHawkes.isStationaryMarkedRandomMeasure
    (hH : IsMultivariateLinearHawkes ℱ P M A ν h) :
    IsStationaryMarkedRandomMeasure P M := (isMultivariateLinearHawkes_iff.mp hH).2.1

/-- Extract the per-mark stochastic intensity property from `IsMultivariateLinearHawkes`. -/
theorem IsMultivariateLinearHawkes.isStochasticIntensity
    (hH : IsMultivariateLinearHawkes ℱ P M A ν h) (k : ι) :
    IsStochasticIntensity ℱ P (markedCountProcess M k)
      (fun t ω ↦ hawkesLinearIntensity A ν h (M ω) k t) :=
  (isMultivariateLinearHawkes_iff.mp hH).2.2 k
end
/-- A marked random measure `M` on `(Ω, ℱ, P)` is a stationary multivariate ReLU Hawkes process
with horizon `A`, baseline `ν`, and kernel `h` if `M` is a simple (orderly) locally finite marked
point process, `M` is stationary, and for every mark `k` the ReLU Hawkes intensity is an
`(ℱ, P)`-stochastic intensity of `markedCountProcess M k`. -/
def IsMultivariateReluHawkes (ℱ : Filtration ℝ m) (P : Measure Ω) (M : Ω → Measure (ℝ × ι))
    (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ) : Prop :=
  IsSimpleMarkedPointProcess P M ∧
    IsStationaryMarkedRandomMeasure P M ∧
    ∀ k : ι, IsStochasticIntensity ℱ P (markedCountProcess M k)
      (fun t ω ↦ hawkesReluIntensity A ν h (M ω) k t)

/-- Defining equation for `ProbabilityTheory.IsMultivariateReluHawkes`. -/
theorem isMultivariateReluHawkes_def (ℱ : Filtration ℝ m) (P : Measure Ω)
    (M : Ω → Measure (ℝ × ι)) (A : ℝ) (ν : ι → ℝ) (h : ι → ι → ℝ → ℝ) :
    IsMultivariateReluHawkes ℱ P M A ν h =
      (IsSimpleMarkedPointProcess P M ∧
        IsStationaryMarkedRandomMeasure P M ∧
        ∀ k : ι, IsStochasticIntensity ℱ P (markedCountProcess M k)
          (fun t ω ↦ hawkesReluIntensity A ν h (M ω) k t)) := by rfl
section
variable {ℱ : Filtration ℝ m} {P : Measure Ω} {M : Ω → Measure (ℝ × ι)} {A : ℝ} {ν : ι → ℝ}
  {h : ι → ι → ℝ → ℝ}
/-- Characterization of `ProbabilityTheory.IsMultivariateReluHawkes`. -/
@[simp] theorem isMultivariateReluHawkes_iff :
    IsMultivariateReluHawkes ℱ P M A ν h ↔
      IsSimpleMarkedPointProcess P M ∧
        IsStationaryMarkedRandomMeasure P M ∧
        ∀ k : ι, IsStochasticIntensity ℱ P (markedCountProcess M k)
          (fun t ω ↦ hawkesReluIntensity A ν h (M ω) k t) := by exact Iff.rfl

/-- Extract marked point-process simplicity from `IsMultivariateReluHawkes`. -/
theorem IsMultivariateReluHawkes.isSimpleMarkedPointProcess
    (hH : IsMultivariateReluHawkes ℱ P M A ν h) :
    IsSimpleMarkedPointProcess P M := (isMultivariateReluHawkes_iff.mp hH).1

/-- Extract marked stationarity from `IsMultivariateReluHawkes`. -/
theorem IsMultivariateReluHawkes.isStationaryMarkedRandomMeasure
    (hH : IsMultivariateReluHawkes ℱ P M A ν h) :
    IsStationaryMarkedRandomMeasure P M := (isMultivariateReluHawkes_iff.mp hH).2.1

/-- Extract the per-mark stochastic intensity property from `IsMultivariateReluHawkes`. -/
theorem IsMultivariateReluHawkes.isStochasticIntensity
    (hH : IsMultivariateReluHawkes ℱ P M A ν h) (k : ι) :
    IsStochasticIntensity ℱ P (markedCountProcess M k)
      (fun t ω ↦ hawkesReluIntensity A ν h (M ω) k t) :=
  (isMultivariateReluHawkes_iff.mp hH).2.2 k

/-- Every stationary multivariate linear Hawkes process with non-negative baselines and
non-negative interaction kernels is also a stationary multivariate ReLU Hawkes process. -/
theorem IsMultivariateLinearHawkes.isMultivariateReluHawkes
    (hH : IsMultivariateLinearHawkes ℱ P M A ν h) (hν : ∀ k, 0 ≤ ν k)
    (hh : ∀ l k x, 0 ≤ h l k x) : IsMultivariateReluHawkes ℱ P M A ν h := by
  refine isMultivariateReluHawkes_iff.mpr
    ⟨hH.isSimpleMarkedPointProcess, hH.isStationaryMarkedRandomMeasure, fun k ↦ ?_⟩
  have heq : (fun t ω ↦ hawkesReluIntensity A ν h (M ω) k t) =
      fun t ω ↦ hawkesLinearIntensity A ν h (M ω) k t := by
    ext t ω
    exact hawkesReluIntensity_eq_linear_of_nonneg A ν h (M ω) k t (hν k) (fun l x ↦ hh l k x)
  rw [heq]; exact hH.isStochasticIntensity k
end
end MultivariateHawkesPredicates

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
private def markedPastFiltration {ι : Type*} [MeasurableSpace ι] :
    Filtration ℝ (inferInstance : MeasurableSpace (Measure (ℝ × ι))) where
  seq t := MeasurableSpace.comap
    (fun μ : Measure (ℝ × ι) ↦ μ.restrict (Set.Iic t ×ˢ (Set.univ : Set ι))) inferInstance
  mono' s t hst := by
    dsimp only
    have hcomp :
        (fun μ : Measure (ℝ × ι) ↦ μ.restrict (Set.Iic s ×ˢ (Set.univ : Set ι))) =
          (fun ν : Measure (ℝ × ι) ↦ ν.restrict (Set.Iic s ×ˢ (Set.univ : Set ι))) ∘
            (fun μ : Measure (ℝ × ι) ↦ μ.restrict (Set.Iic t ×ˢ (Set.univ : Set ι))) := by
      ext μ
      rw [Function.comp_apply, Measure.restrict_restrict (measurableSet_Iic.prod .univ),
        Set.prod_inter_prod, Set.univ_inter, Set.Iic_inter_Iic, min_eq_left hst]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measure.measurable_restrict (measurableSet_Iic.prod .univ)).comap_le
  le' _ := (Measure.measurable_restrict (measurableSet_Iic.prod .univ)).comap_le

private lemma adapted_set_markedPastFiltration {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (k : ι) (S : ℝ → Set ℝ) (hSm : ∀ t, MeasurableSet (S t))
    (hSsub : ∀ t, S t ⊆ Set.Iic t) :
    Adapted (markedPastFiltration (ι := ι))
      (fun t (μ : Measure (ℝ × ι)) ↦ (markedMarginal μ k (S t)).toReal) := by
  intro t; dsimp only
  have hsub : S t ×ˢ ({k} : Set ι) ⊆ Set.Iic t ×ˢ Set.univ :=
    Set.prod_mono (hSsub t) (Set.subset_univ _)
  have hEq : (fun μ : Measure (ℝ × ι) ↦ (markedMarginal μ k (S t)).toReal) =
      (fun ν : Measure (ℝ × ι) ↦ (ν (S t ×ˢ {k})).toReal) ∘
        (fun μ : Measure (ℝ × ι) ↦ μ.restrict (Set.Iic t ×ˢ (Set.univ : Set ι))) := by
    ext μ
    rw [Function.comp_apply, markedMarginal_apply μ k (hSm t),
      Measure.restrict_apply ((hSm t).prod (measurableSet_singleton k)), Set.inter_eq_left.mpr hsub]
  rw [hEq]
  exact ((Measure.measurable_coe ((hSm t).prod (measurableSet_singleton k))).ennreal_toReal).comp
    (comap_measurable _)

private lemma markedMarginal_prod_volume {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ρ : Measure ι) [SFinite ρ] (k : ι) :
    markedMarginal ((volume : Measure ℝ).prod ρ) k = ρ {k} • (volume : Measure ℝ) := by
  ext B hB
  rw [markedMarginal_apply _ k hB, Measure.prod_prod, smul_apply, smul_eq_mul, mul_comm]

private lemma ae_markedMarginal_singleton_zero {P : Measure (Measure (ℝ × Bool))} {k : Bool}
    (hMargPois : TauCeti.Probability.IsPoissonRandomMeasure P
      (fun μ ↦ markedMarginal μ k) (volume : Measure ℝ)) :
    ∀ᵐ μ ∂P, markedMarginal μ k ({0} : Set ℝ) = 0 := by
  have hLaw := hMargPois.hasLaw (measurableSet_singleton (0 : ℝ)) (by simp)
  have h0 : ((volume : Measure ℝ) ({0} : Set ℝ)).toNNReal = 0 := by simp
  rw [h0] at hLaw
  have hmap : P.map (fun μ ↦ markedMarginal μ k ({0} : Set ℝ)) = Measure.dirac 0 := by
    rw [hLaw.map_eq, TauCeti.Probability.poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete]; simp
  have hmeas : Measurable (fun μ : Measure (ℝ × Bool) ↦ markedMarginal μ k ({0} : Set ℝ)) :=
    (Measure.measurable_coe (measurableSet_singleton 0)).comp (measurable_markedMarginal k)
  refine ae_iff.mpr ?_
  change P ((fun μ ↦ markedMarginal μ k ({0} : Set ℝ)) ⁻¹' ({0} : Set ℝ≥0∞)ᶜ) = 0
  rw [← Measure.map_apply hmeas (measurableSet_singleton 0).compl, hmap,
    Measure.dirac_apply' _ (measurableSet_singleton 0).compl]; simp

private lemma poissonMeasure_ge_two_le (r : ℝ≥0) :
    ProbabilityTheory.poissonMeasure r {n : ℕ | 2 ≤ n} ≤ ENNReal.ofReal ((r : ℝ) ^ 2) := by
  have hsum := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2
  have hlint := TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (fun k : ℕ ↦ Nat.cast_nonneg (k.descFactorial 2)) r hsum
  have hmarkov := mul_meas_ge_le_lintegral₀
    (f := fun k : ℕ ↦ ENNReal.ofReal (k.descFactorial 2 : ℝ))
    (Measurable.of_discrete.aemeasurable (μ := ProbabilityTheory.poissonMeasure r)) (2 : ℝ≥0∞)
  have hsub : {n : ℕ | 2 ≤ n} ⊆
      {n : ℕ | (2 : ℝ≥0∞) ≤ ENNReal.ofReal (n.descFactorial 2 : ℝ)} := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    have h2 : (2 : ℝ) ≤ (n.descFactorial 2 : ℝ) := by
      have hdesc : 2 ≤ n.descFactorial 2 := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one]
        have hn1 : 1 ≤ n - 1 := by omega
        nlinarith
      exact_mod_cast hdesc
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (n.descFactorial 2 : ℝ) := ENNReal.ofReal_le_ofReal h2
  calc ProbabilityTheory.poissonMeasure r {n : ℕ | 2 ≤ n}
      ≤ 2 * ProbabilityTheory.poissonMeasure r {n : ℕ | 2 ≤ n} :=
        le_mul_of_one_le_left bot_le (by norm_num)
    _ ≤ 2 * ProbabilityTheory.poissonMeasure r
          {n : ℕ | (2 : ℝ≥0∞) ≤ ENNReal.ofReal (n.descFactorial 2 : ℝ)} :=
        mul_le_mul_right (measure_mono hsub) 2
    _ ≤ ∫⁻ k, ENNReal.ofReal (k.descFactorial 2 : ℝ) ∂ProbabilityTheory.poissonMeasure r := hmarkov
    _ = ENNReal.ofReal ((r : ℝ) ^ 2) := hlint

private def unitSliceSubStrip (k : ℤ) (m j : ℕ) : Set (ℝ × Bool) :=
  Set.Ico ((k : ℝ) + (j : ℝ) / m) ((k : ℝ) + ((j + 1 : ℕ) : ℝ) / m) ×ˢ (Set.univ : Set Bool)

private lemma isSimpleMarkedPointProcess_poissonLaw_bool :
    IsSimpleMarkedPointProcess
      (((volume : Measure ℝ).prod (Measure.count : Measure Bool)).poissonLaw) id := by
  let Λ : Measure (ℝ × Bool) := (volume : Measure ℝ).prod (Measure.count : Measure Bool)
  let P : Measure (Measure (ℝ × Bool)) := Λ.poissonLaw
  have hPois := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hae_int : ∀ᵐ μ ∂P, μ.IsIntegerValued := hPois.ae_isIntegerValued
  have hae_Icc_nat : ∀ᵐ μ ∂P, ∀ n : ℕ, μ (Set.Icc (-(n : ℝ)) n ×ˢ (Set.univ : Set Bool)) < ∞ :=
    ae_all_iff.mpr fun n ↦ hPois.ae_lt_top (measurableSet_Icc.prod .univ) (by
      rw [Measure.prod_prod, Real.volume_Icc, Measure.count_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))
  have hae_Icc : ∀ᵐ μ ∂P, ∀ T : ℝ, 0 ≤ T → μ (Set.Icc (-T) T ×ˢ (Set.univ : Set Bool)) < ∞ :=
    hae_Icc_nat.mono fun μ hμ T _ ↦ by
      have hceil : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      have hsub : Set.Icc (-T) T ×ˢ (Set.univ : Set Bool) ⊆
          Set.Icc (-(⌈T⌉₊ : ℝ)) ⌈T⌉₊ ×ˢ (Set.univ : Set Bool) :=
        Set.prod_mono_left (Set.Icc_subset_Icc (neg_le_neg hceil) hceil)
      exact (measure_mono hsub).trans_lt (hμ ⌈T⌉₊)
  have hP_ge_two : ∀ {B : Set (ℝ × Bool)}, MeasurableSet B → Λ B < ∞ →
      P {μ : Measure (ℝ × Bool) | 2 ≤ μ B} ≤ ENNReal.ofReal (((Λ B).toNNReal : ℝ) ^ 2) := by
    intro B hB hBfin
    have hLaw := hPois.hasLaw_natFloor hB hBfin
    have hae_nat := hPois.ae_exists_eq_natCast hB hBfin
    dsimp only [id_eq] at hLaw hae_nat
    have hsub : {μ : Measure (ℝ × Bool) | 2 ≤ μ B} ⊆
        {μ : Measure (ℝ × Bool) | 2 ≤ ⌊(μ B).toNNReal⌋₊} ∪
          {μ : Measure (ℝ × Bool) | ¬ ∃ n : ℕ, μ B = n} := by
      intro μ hμ
      by_cases hex : ∃ n : ℕ, μ B = n
      · left
        rcases hex with ⟨n, hn⟩
        simp only [Set.mem_ofPred_eq, hn] at hμ ⊢
        have hn2 : 2 ≤ n := by exact_mod_cast hμ
        simpa using hn2
      · exact Or.inr hex
    calc P {μ | 2 ≤ μ B}
        ≤ P ({μ | 2 ≤ ⌊(μ B).toNNReal⌋₊} ∪ {μ | ¬ ∃ n : ℕ, μ B = n}) := measure_mono hsub
      _ ≤ P {μ | 2 ≤ ⌊(μ B).toNNReal⌋₊} + P {μ | ¬ ∃ n : ℕ, μ B = n} := measure_union_le _ _
      _ = P {μ | 2 ≤ ⌊(μ B).toNNReal⌋₊} := by rw [ae_iff.mp hae_nat, add_zero]
      _ = ProbabilityTheory.poissonMeasure (Λ B).toNNReal {n : ℕ | 2 ≤ n} := by
          rw [← hLaw.map_eq,
            Measure.map_apply_of_aemeasurable hLaw.aemeasurable MeasurableSet.of_discrete]; rfl
      _ ≤ ENNReal.ofReal (((Λ B).toNNReal : ℝ) ^ 2) := poissonMeasure_ge_two_le _
  have hunit_zero : ∀ k : ℤ,
      P {μ : Measure (ℝ × Bool) | ∃ t ∈ Set.Ico (k : ℝ) (k + 1),
        2 ≤ μ ({t} ×ˢ (Set.univ : Set Bool))} = 0 := by
    intro k
    refine le_antisymm ?_ bot_le
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (4 / (m : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine ge_of_tendsto htend ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsub : {μ : Measure (ℝ × Bool) | ∃ t ∈ Set.Ico (k : ℝ) (k + 1),
        2 ≤ μ ({t} ×ˢ (Set.univ : Set Bool))} ⊆
        ⋃ j ∈ Finset.range m, {μ : Measure (ℝ × Bool) | 2 ≤ μ (unitSliceSubStrip k m j)} := by
      intro μ ⟨t, ht, hμt⟩
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      let j : ℕ := ⌊(t - (k : ℝ)) * (m : ℝ)⌋₊
      have hj_lt : j < m := by
        refine (Nat.floor_lt (mul_nonneg (sub_nonneg.mpr ht.1) hm_pos.le)).mpr ?_
        nlinarith [ht.2]
      have hj_le : (j : ℝ) / m ≤ t - (k : ℝ) := by
        rw [div_le_iff₀ hm_pos]
        exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr ht.1) hm_pos.le)
      have hlt_j1 : t - (k : ℝ) < ((j + 1 : ℕ) : ℝ) / m := by
        rw [lt_div_iff₀ hm_pos]
        push_cast
        exact Nat.lt_floor_add_one _
      refine ⟨j, hj_lt, hμt.trans (measure_mono (Set.prod_mono_left ?_))⟩
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨by linarith, by linarith⟩
    have hterm : ∀ j ∈ Finset.range m,
        P {μ : Measure (ℝ × Bool) | 2 ≤ μ (unitSliceSubStrip k m j)} ≤
          ENNReal.ofReal ((2 / (m : ℝ)) ^ 2) := by
      intro j _
      have hΛj : Λ (unitSliceSubStrip k m j) = ENNReal.ofReal (2 / (m : ℝ)) := by
        change Λ (Set.Ico ((k : ℝ) + (j : ℝ) / m) ((k : ℝ) + ((j + 1 : ℕ) : ℝ) / m) ×ˢ
          (Set.univ : Set Bool)) = ENNReal.ofReal (2 / (m : ℝ))
        rw [Measure.prod_prod, Real.volume_Ico, Measure.count_univ]
        have hdiff : ((k : ℝ) + ((j + 1 : ℕ) : ℝ) / m) - ((k : ℝ) + (j : ℝ) / m) =
            1 / (m : ℝ) := by push_cast; ring
        rw [hdiff, show ((ENat.card Bool : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
      have hfinj : Λ (unitSliceSubStrip k m j) < ∞ := by rw [hΛj]; exact ENNReal.ofReal_lt_top
      refine (hP_ge_two (measurableSet_Ico.prod .univ) hfinj).trans ?_
      change ENNReal.ofReal (((Λ (unitSliceSubStrip k m j)).toNNReal : ℝ) ^ 2) ≤
        ENNReal.ofReal ((2 / (m : ℝ)) ^ 2)
      rw [hΛj]
      change ENNReal.ofReal (((ENNReal.ofReal (2 / (m : ℝ))).toReal) ^ 2) ≤
        ENNReal.ofReal ((2 / (m : ℝ)) ^ 2)
      rw [ENNReal.toReal_ofReal (by positivity)]
    calc P {μ | ∃ t ∈ Set.Ico (k : ℝ) (k + 1), 2 ≤ μ ({t} ×ˢ (Set.univ : Set Bool))}
        ≤ P (⋃ j ∈ Finset.range m, {μ | 2 ≤ μ (unitSliceSubStrip k m j)}) := measure_mono hsub
      _ ≤ ∑ j ∈ Finset.range m, P {μ | 2 ≤ μ (unitSliceSubStrip k m j)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range m, ENNReal.ofReal ((2 / (m : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (4 / (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
          congr 1; field_simp; ring
  have hae_lt_two : ∀ᵐ μ ∂P, ∀ k : ℤ, ∀ t ∈ Set.Ico (k : ℝ) (k + 1),
      μ ({t} ×ˢ (Set.univ : Set Bool)) < 2 := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have h0 : ∀ᵐ μ ∂P, ¬ ∃ t ∈ Set.Ico (k : ℝ) (k + 1),
        2 ≤ μ ({t} ×ˢ (Set.univ : Set Bool)) :=
      ae_iff.mpr (by simpa only [not_not] using hunit_zero k)
    refine h0.mono fun μ hμ t ht ↦ ?_
    by_contra hge
    exact hμ ⟨t, ht, not_lt.mp hge⟩
  have hae_le_one : ∀ᵐ μ ∂P, ∀ t : ℝ, μ ({t} ×ˢ (Set.univ : Set Bool)) ≤ 1 := by
    filter_upwards [hae_int, hae_lt_two] with μ hμ_int hμ_lt2 t
    have ht_mem : t ∈ Set.Ico ((⌊t⌋ : ℤ) : ℝ) ((⌊t⌋ : ℤ) + 1) :=
      ⟨Int.floor_le t, Int.lt_floor_add_one t⟩
    have hlt2 := hμ_lt2 ⌊t⌋ t ht_mem
    rcases hμ_int.exists_eq_natCast ((measurableSet_singleton t).prod .univ)
      (hlt2.trans (by norm_num)) with ⟨n, hn⟩
    rw [hn] at hlt2 ⊢
    have hn2 : n < 2 := by exact_mod_cast hlt2
    exact_mod_cast Nat.lt_succ_iff.mp hn2
  filter_upwards [hae_int, hae_le_one, hae_Icc] with μ h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A homogeneous marked Poisson random measure on `ℝ × Bool` with unit per-mark rate inhabits
both `IsMultivariateLinearHawkes` and `IsMultivariateReluHawkes` (with zero interaction kernel and
non-zero unit mean count on `[0, 1]`). -/
theorem exists_isMultivariateLinearHawkes (A : ℝ) :
    ∃ (ℱ : Filtration ℝ (inferInstance : MeasurableSpace (Measure (ℝ × Bool))))
      (P : Measure (Measure (ℝ × Bool))) (_ : IsProbabilityMeasure P),
      IsMultivariateLinearHawkes ℱ P id A (fun _ ↦ 1) 0 ∧
      IsMultivariateReluHawkes ℱ P id A (fun _ ↦ 1) 0 ∧
      ∀ k : Bool, ∫ μ, markedCountProcess (id : Measure (ℝ × Bool) → _) k 1 μ ∂P = 1 := by
  let Λ : Measure (ℝ × Bool) := (volume : Measure ℝ).prod (Measure.count : Measure Bool)
  let P : Measure (Measure (ℝ × Bool)) := Λ.poissonLaw
  let ℱ := markedPastFiltration (ι := Bool)
  have hPois := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hMargPois : ∀ k : Bool, TauCeti.Probability.IsPoissonRandomMeasure P
      (fun μ ↦ markedMarginal μ k) (volume : Measure ℝ) := fun k ↦ by
    have h1 := (hPois.restrict (MeasurableSet.univ.prod (measurableSet_singleton k))).map
      measurable_fst
    have hΛ : (Λ.restrict (Set.univ ×ˢ ({k} : Set Bool))).map Prod.fst = volume := by
      change markedMarginal Λ k = volume; rw [markedMarginal_prod_volume]; simp
    exact hΛ ▸ h1
  have hInt : ∀ k : Bool, IsStochasticIntensity ℱ P
      (markedCountProcess (id : Measure (ℝ × Bool) → _) k)
      (fun t μ ↦ hawkesLinearIntensity A (fun _ ↦ 1) 0 μ k t) := by
    intro k
    have hconst : (fun t (μ : Measure (ℝ × Bool)) ↦
        hawkesLinearIntensity A (fun _ ↦ 1) 0 μ k t) = fun _ _ ↦ (1 : ℝ) := by
      ext t μ; exact hawkesLinearIntensity_zero_kernel A (fun _ ↦ 1) μ k t
    rw [hconst]
    have hfin : ∀ t ≥ 0, (volume : Measure ℝ) (Set.Ioc 0 t) < ∞ := fun t _ ↦ by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hindep : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        Indep (MeasurableSpace.comap (fun μ : Measure (ℝ × Bool) ↦
          (markedMarginal μ k).restrict (Set.Ioc s t)) inferInstance) (ℱ s) P := by
      intro s t _ _
      have hdisj : Disjoint (Set.Ioc s t ×ˢ (Set.univ : Set Bool))
          (Set.Iic s ×ˢ (Set.univ : Set Bool)) :=
        Set.disjoint_left.mpr fun ⟨_, _⟩ hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1.1.1
      have hindRaw := hPois.indepFun_restrict (measurableSet_Ioc.prod .univ)
        (measurableSet_Iic.prod .univ) hdisj
      have hfactor : (fun μ : Measure (ℝ × Bool) ↦ (markedMarginal μ k).restrict (Set.Ioc s t)) =
          (fun ν : Measure (ℝ × Bool) ↦ (markedMarginal ν k).restrict (Set.Ioc s t)) ∘
            (fun μ : Measure (ℝ × Bool) ↦ μ.restrict (Set.Ioc s t ×ˢ (Set.univ : Set Bool))) := by
        ext μ B hB
        rw [Function.comp_apply, Measure.restrict_apply hB, Measure.restrict_apply hB,
          markedMarginal_apply _ k (hB.inter measurableSet_Ioc),
          markedMarginal_apply _ k (hB.inter measurableSet_Ioc),
          Measure.restrict_apply ((hB.inter measurableSet_Ioc).prod (measurableSet_singleton k)),
          Set.prod_inter_prod, Set.inter_univ, Set.inter_assoc, Set.inter_self]
      exact hfactor ▸ hindRaw.comp ((Measure.measurable_restrict measurableSet_Ioc).comp
        (measurable_markedMarginal k)) measurable_id
    have hMartIoc := (hMargPois k).martingale_measureReal_Ioc_sub hfin
      (adapted_set_markedPastFiltration k (Set.Ioc 0) (fun _ ↦ measurableSet_Ioc)
        (fun _ _ hx ↦ hx.2)) hindep
    have hIcc_ae : ∀ t : ℝ,
        compensatedCount (markedCountProcess (id : Measure (ℝ × Bool) → _) k)
          (fun _ _ ↦ (1 : ℝ)) t =ᵐ[P] fun μ ↦
            (markedMarginal μ k).real (Set.Ioc 0 t) - (volume : Measure ℝ).real (Set.Ioc 0 t) := by
      intro t
      filter_upwards [ae_markedMarginal_singleton_zero (hMargPois k)] with μ hμ0
      simp only [compensatedCount_apply, integratedIntensity_apply, setIntegral_const, smul_eq_mul,
        mul_one, markedCountProcess_apply, id_eq, measureReal_def]
      congr 1
      by_cases ht : t < 0
      · simp [Set.Icc_eq_empty (not_le.mpr ht), Set.Ioc_eq_empty (not_lt.mpr ht.le)]
      · push Not at ht
        have hunion : Set.Icc (0 : ℝ) t = {0} ∪ Set.Ioc 0 t := by
          ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
          exact ⟨fun ⟨h0, h1⟩ ↦ (eq_or_lt_of_le h0).imp Eq.symm (⟨·, h1⟩),
            fun h ↦ h.elim (fun hx ↦ ⟨hx ▸ le_rfl, hx ▸ ht⟩) (fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩)⟩
        rw [hunion, measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioc,
          hμ0, zero_add]
    have hIntEq : ∀ t : ℝ, integratedIntensity (fun _ (_ : Measure (ℝ × Bool)) ↦ (1 : ℝ)) t =
        fun _ ↦ (volume : Measure ℝ).real (Set.Ioc 0 t) := fun t ↦ by
      ext μ; simp [integratedIntensity_apply]
    exact isStochasticIntensity_iff.mpr
      ⟨fun _ _ _ ↦ zero_le_one,
        fun t _ _ ↦ integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne),
        fun t ↦ hIntEq t ▸ measurable_const, fun t ↦ hIntEq t ▸ integrable_const _,
        ⟨fun t ↦ (adapted_set_markedPastFiltration k (Set.Icc 0) (fun _ ↦ measurableSet_Icc)
            (fun _ _ hx ↦ hx.2) t).stronglyMeasurable.sub (hIntEq t ▸ stronglyMeasurable_const),
          fun s t hst ↦ (condExp_congr_ae (hIcc_ae t)).trans
            ((hMartIoc.condExp_ae_eq hst).trans (hIcc_ae s).symm)⟩⟩
  have hLin : IsMultivariateLinearHawkes ℱ P id A (fun _ ↦ 1) 0 :=
    isMultivariateLinearHawkes_iff.mpr
      ⟨isSimpleMarkedPointProcess_poissonLaw_bool, hPois.isStationaryMarkedRandomMeasure_prod, hInt⟩
  refine ⟨ℱ, P, inferInstance, hLin,
    hLin.isMultivariateReluHawkes (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl), fun k ↦ ?_⟩
  have hN0 : markedCountProcess (id : Measure (ℝ × Bool) → _) k 0 =ᵐ[P] 0 := by
    filter_upwards [ae_markedMarginal_singleton_zero (hMargPois k)] with μ hμ0
    simp [markedCountProcess_apply, Set.Icc_self, hμ0]
  rw [(hInt k).integral_eq_integral_setIntegral_Ioc hN0 zero_le_one]; simp

/-- Negative sharpness witness: the deterministic diffuse product measure `volume × count` on
`ℝ × Bool` is not a simple marked point process (because it is not integer-valued), and hence
cannot be a multivariate linear Hawkes process. -/
theorem not_isSimpleMarkedPointProcess_volume {m : MeasurableSpace Unit}
    (ℱ : Filtration ℝ m) (A : ℝ) (ν : Bool → ℝ) (h : Bool → Bool → ℝ → ℝ) :
    ¬ IsSimpleMarkedPointProcess (Measure.dirac ())
        (fun _ : Unit ↦ (volume : Measure ℝ).prod (Measure.count : Measure Bool)) ∧
      ¬ IsMultivariateLinearHawkes ℱ (Measure.dirac ())
        (fun _ : Unit ↦ (volume : Measure ℝ).prod (Measure.count : Measure Bool)) A ν h := by
  have hnot : ¬ IsSimpleMarkedPointProcess (Measure.dirac ())
      (fun _ : Unit ↦ (volume : Measure ℝ).prod (Measure.count : Measure Bool)) := by
    intro hsimp
    rw [isSimpleMarkedPointProcess_iff, ae_dirac_iff] at hsimp
    · let S : Set (ℝ × Bool) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ ({true} : Set Bool)
      have hSfin : ((volume : Measure ℝ).prod (Measure.count : Measure Bool)) S < ∞ := by
        dsimp only [S]
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
      rcases hsimp.1.exists_eq_natCast
        (measurableSet_Icc.prod (measurableSet_singleton true)) hSfin with ⟨n, hn⟩
      rw [Measure.prod_prod, Real.volume_Icc] at hn
      have hreal : (1 / 2 : ℝ) = (n : ℝ) := by
        have hcongr := congr_arg ENNReal.toReal hn
        simpa using hcongr
      have h0 : 0 < n := by
        by_contra hle; simp only [not_lt, nonpos_iff_eq_zero] at hle; subst hle; norm_num at hreal
      have h1 : n < 1 := by
        by_contra hge; push Not at hge
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        linarith
      omega
    · exact MeasurableSet.of_discrete
  exact ⟨hnot, fun hLin ↦ hnot hLin.isSimpleMarkedPointProcess⟩

/-- Negative sharpness witness: a deterministic marked point measure placing two simultaneous
jumps at time `0` with distinct marks `true` and `false` is not simple. -/
theorem not_isSimpleMarkedPointProcess_duplicate_marks :
    ¬ IsSimpleMarkedPointProcess (Measure.dirac ())
      (fun _ : Unit ↦
        Measure.dirac ((0 : ℝ), true) + Measure.dirac ((0 : ℝ), false)) := by
  intro hsimp
  rw [isSimpleMarkedPointProcess_iff, ae_dirac_iff] at hsimp
  · have h0 := hsimp.2.1 0
    simp only [add_apply, Measure.dirac_apply' _ ((measurableSet_singleton (0 : ℝ)).prod .univ),
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_self, Set.indicator_of_mem,
      Pi.one_apply] at h0
    norm_num at h0
  · exact MeasurableSet.of_discrete

/-- Sharpness witness for rectification: with a negative (inhibitory) interaction kernel on a
Dirac point mass, `hawkesLinearIntensity` becomes strictly negative while `hawkesReluIntensity`
rectifies it to `0`. -/
theorem exists_hawkesLinearIntensity_lt_hawkesReluIntensity :
    ∃ (A : ℝ) (ν : Bool → ℝ) (h : Bool → Bool → ℝ → ℝ) (μ : Measure (ℝ × Bool))
      (k : Bool) (t : ℝ),
      hawkesLinearIntensity A ν h μ k t < 0 ∧ hawkesReluIntensity A ν h μ k t = 0 ∧
      hawkesLinearIntensity A ν h μ k t < hawkesReluIntensity A ν h μ k t := by
  refine ⟨2, fun _ ↦ 1, fun _ _ _ ↦ -2, Measure.dirac ((0 : ℝ), true), true, 1, ?_⟩
  have hlin : hawkesLinearIntensity (2 : ℝ) (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ (-2 : ℝ))
      (Measure.dirac ((0 : ℝ), true)) true 1 = -1 := by
    rw [hawkesLinearIntensity_apply, Fintype.sum_bool,
      markedMarginal_dirac_self, markedMarginal_dirac_ne _ (by decide)]
    have hmem : (0 : ℝ) ∈ Set.Ico ((1 : ℝ) - 2) 1 := by constructor <;> norm_num
    simp [hmem]; norm_num
  rw [hawkesReluIntensity_apply, hlin]; norm_num

/-- Sharpness witness for zero-intensity degeneracy in ReLU Hawkes log-likelihoods: with an
inhibitory kernel `-(3 / 4)` on `[0, 1]` and three jumps at `1/10, 2/10, 3/10`, the ReLU
intensity vanishes at the third jump `3/10`, driving `hawkesReluLogLikelihood` to `⊥` (`-∞`)
and `pointProcessLikelihood` to `0`. -/
theorem exists_hawkesReluLogLikelihood_eq_bot :
    let ν : Unit → ℝ := fun _ ↦ 1
    let h : Unit → Unit → ℝ → ℝ := fun _ _ ↦ Set.indicator (Set.Icc 0 1) (fun _ ↦ -(3 / 4 : ℝ))
    let μ : Measure (ℝ × Unit) :=
      Measure.dirac ((1 / 10 : ℝ), ()) + Measure.dirac ((2 / 10 : ℝ), ()) +
        Measure.dirac ((3 / 10 : ℝ), ())
    hawkesReluLogLikelihood 1 1 ν h μ = ⊥ ∧
      pointProcessLikelihood 1 (fun k t ↦ hawkesReluIntensity 1 ν h μ k t) μ = 0 := by
  dsimp only
  set ν : Unit → ℝ := fun _ ↦ 1
  set h : Unit → Unit → ℝ → ℝ := fun _ _ ↦ Set.indicator (Set.Icc 0 1) (fun _ ↦ -(3 / 4 : ℝ))
  set μ : Measure (ℝ × Unit) :=
    Measure.dirac ((1 / 10 : ℝ), ()) + Measure.dirac ((2 / 10 : ℝ), ()) +
      Measure.dirac ((3 / 10 : ℝ), ())
  have hmarg : markedMarginal μ () =
      Measure.dirac (1 / 10 : ℝ) + Measure.dirac (2 / 10 : ℝ) + Measure.dirac (3 / 10 : ℝ) := by
    simp [μ, markedMarginal_dirac_self]
  have hint_dirac : ∀ (a : ℝ) (f : ℝ → ℝ),
      ∫ u in Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10), f u ∂(Measure.dirac a) =
        if a ∈ Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10) then f a else 0 := by
    intro a f
    split_ifs with ha
    · have hrest : (Measure.dirac a).restrict (Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10)) =
          Measure.dirac a := by
        ext B hB
        rw [Measure.restrict_apply hB, Measure.dirac_apply' _ (hB.inter measurableSet_Ico),
          Measure.dirac_apply' _ hB]
        by_cases haB : a ∈ B <;> simp [ha, haB]
      rw [hrest]; simp
    · have hrest : (Measure.dirac a).restrict (Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10)) = 0 := by
        ext B hB
        rw [Measure.restrict_apply hB, Measure.dirac_apply' _ (hB.inter measurableSet_Ico)]
        simp [ha]
      rw [hrest, integral_zero_measure]
  have hlin : hawkesLinearIntensity 1 ν h μ () (3 / 10) = -(1 / 2 : ℝ) := by
    rw [hawkesLinearIntensity_apply, Fintype.sum_unique, hmarg]
    have hint1 : Integrable (fun u ↦ h () () (3 / 10 - u))
        ((Measure.dirac (1 / 10 : ℝ)).restrict (Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10))) :=
      (integrable_dirac (by simp)).mono_measure Measure.restrict_le_self
    have hint2 : Integrable (fun u ↦ h () () (3 / 10 - u))
        ((Measure.dirac (2 / 10 : ℝ)).restrict (Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10))) :=
      (integrable_dirac (by simp)).mono_measure Measure.restrict_le_self
    have hint3 : Integrable (fun u ↦ h () () (3 / 10 - u))
        ((Measure.dirac (3 / 10 : ℝ)).restrict (Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10))) :=
      (integrable_dirac (by simp)).mono_measure Measure.restrict_le_self
    rw [Measure.restrict_add, Measure.restrict_add,
      integral_add_measure (hint1.add_measure hint2) hint3, integral_add_measure hint1 hint2]
    have h1 : (1 / 10 : ℝ) ∈ Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10) := by
      constructor <;> norm_num
    have h2 : (2 / 10 : ℝ) ∈ Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10) := by
      constructor <;> norm_num
    have h3 : (3 / 10 : ℝ) ∉ Set.Ico ((3 / 10 : ℝ) - 1) (3 / 10) := by simp
    simp only [hint_dirac, h1, h2, h3, ↓reduceIte, ν, h]
    have hm1 : (3 / 10 : ℝ) - 1 / 10 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hm2 : (3 / 10 : ℝ) - 2 / 10 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    simp only [Set.indicator_of_mem, hm1, hm2]
    norm_num
  have hrelu : hawkesReluIntensity 1 ν h μ () (3 / 10) ≤ 0 := by
    rw [hawkesReluIntensity_apply, hlin]
    norm_num
  have hex : ∃ k : Unit,
      markedMarginal μ k {t ∈ Set.Icc (0 : ℝ) 1 | hawkesReluIntensity 1 ν h μ k t ≤ 0} ≠ 0 := by
    refine ⟨(), fun hzero ↦ ?_⟩
    have hsub : ({(3 / 10 : ℝ)} : Set ℝ) ⊆
        {t ∈ Set.Icc (0 : ℝ) 1 | hawkesReluIntensity 1 ν h μ () t ≤ 0} := by
      intro t ht
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact ⟨⟨by norm_num, by norm_num⟩, hrelu⟩
    have hle := measure_mono (μ := markedMarginal μ ()) hsub
    rw [hzero, nonpos_iff_eq_zero, hmarg] at hle
    simp at hle
  exact ⟨(pointProcessLogLikelihood_eq_bot_iff _ _ _).mpr hex,
    (pointProcessLikelihood_eq_zero_iff _ _ _).mpr hex⟩
end Witnesses
end
end
end ProbabilityTheory
