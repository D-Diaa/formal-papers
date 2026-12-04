module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Mismatched Decoding, Generalized Mutual Information, and Gaussian Nearest-Neighbor Bounds

This module develops generalized mutual information (GMI) for arbitrary positive decoding metrics
on measurable product spaces and proves the unconditional mismatched-decoding upper bound
$I_{\mathrm{GMI}}(\rho, q) \le I(\rho)$ under standard Lean axioms.

1. **Mismatched log-rate and GMI**: defines `mismatchedLogRateNats`, `mismatchedLogRateBits`,
   parameterized suprema `mismatchedMetricGMINats` / `mismatchedMetricGMIBits` and nonnegative
   scale-parameterized suprema `mismatchedGMINats` / `mismatchedGMIBits`, together with the
   random-variable counterparts `mismatchedLogRateRVNats`, `mismatchedLogRateRVBits`,
   `mismatchedGMIRVNats`, and `mismatchedGMIRVBits`.
2. **Unconditional GMI upper bound**: proves the elementary scalar bound
   $r \log c \le \mathrm{klFun}(r) + (c - 1)$ for $r \ge 0$, $c > 0$, applies Tonelli's theorem to
   normalize $c(x, y) = q(x, y) / \int q(x', y)\,d\rho_1(x')$ over $\rho_1 \otimes \rho_2$, and
   integrates against $d\rho / d(\rho_1 \otimes \rho_2)$ to deduce
   $I_{\mathrm{GMI}}(\rho, q) \le I(\rho)$ without assuming optimality or metric structure.
3. **Gaussian nearest-neighbor metric**: defines `gaussianNNMetric` on finite complex
   constellations, establishes its explicit log-base-2 uniform-prior integral formula, proves
   `L¹` integrability of the mismatched log-likelihood ratio whenever output energy
   $\lVert Y \rVert^2$ is integrable, and derives the finite-energy GMI upper bound
   $I_{\mathrm{GMI}}^{\mathrm{NN}}(\rho) \le I(\rho) / \log 2$.
4. **Sharpness and strict-gap witnesses**: provides matched and strictly mismatched witnesses on
   `Bool × Bool` (`bscQuarterMeasure` and `diagonalBoolMeasure`) as well as a matched/mismatched
   BPSK witness on `Bool × ℂ` (`bpskChannelMeasure`).

## Main declarations

* `InformationTheory.mismatchedLogRateNats`, `InformationTheory.mismatchedLogRateBits`,
  `InformationTheory.mismatchedMetricGMINats`, `InformationTheory.mismatchedMetricGMIBits`,
  `InformationTheory.mismatchedGMINats`, `InformationTheory.mismatchedGMIBits`,
  `InformationTheory.mismatchedLogRateRVNats`, `InformationTheory.mismatchedLogRateRVBits`,
  `InformationTheory.mismatchedGMIRVNats`, `InformationTheory.mismatchedGMIRVBits`: mismatched
  decoding rates and generalized mutual information in nats and bits.
* `InformationTheory.mul_log_le_klFun_add_sub_one`,
  `InformationTheory.mismatchedLogRateNats_le_mutualInfo`,
  `InformationTheory.mismatchedLogRateBits_le_mutualInfo`,
  `InformationTheory.mismatchedMetricGMINats_le_mutualInfo`,
  `InformationTheory.mismatchedMetricGMIBits_le_mutualInfo`,
  `InformationTheory.mismatchedGMINats_le_mutualInfo`,
  `InformationTheory.mismatchedGMIBits_le_mutualInfo`,
  `InformationTheory.mismatchedLogRateRVNats_le_mutualInfoRV`,
  `InformationTheory.mismatchedLogRateRVBits_le_mutualInfoRV`,
  `InformationTheory.mismatchedGMIRVNats_le_mutualInfoRV`,
  `InformationTheory.mismatchedGMIRVBits_le_mutualInfoRV`: unconditional mismatched-decoding upper
  bounds against mutual information.
* `InformationTheory.gaussianNNMetric`, `InformationTheory.mismatchedLogRateBits_gaussianNN_eq`,
  `InformationTheory.integrable_log_gaussianNNMetric`,
  `InformationTheory.mismatchedGMINats_gaussianNN_le_mutualInfo`,
  `InformationTheory.mismatchedGMIBits_gaussianNN_le_mutualInfo`: Gaussian nearest-neighbor metric
  API, uniform-prior formula, quadratic-energy integrability, and GMI bound.
* `InformationTheory.bscQuarterMeasure`, `InformationTheory.hammingNNMetric`,
  `InformationTheory.mismatchedGMINats_bscQuarter_hammingNN_eq_mutualInfo`,
  `InformationTheory.exists_strict_mismatchedGMI_lt_mutualInfo`,
  `InformationTheory.bpskChannelMeasure`,
  `InformationTheory.bpsk_gaussianNN_matched_and_mismatched_witness`: matched sharpness and
  strict-gap witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section Definitions

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- The mismatched decoding log-rate (in nats) of a joint measure `ρ` on `α × β` under a
positive decoding metric `q : α → β → ℝ`, defined as
`∫ p, Real.log (q p.1 p.2 / ∫ x', q x' p.2 ∂ρ.fst) ∂ρ`. -/
noncomputable def mismatchedLogRateNats (ρ : Measure (α × β)) (q : α → β → ℝ) : ℝ :=
  ∫ p : α × β, Real.log (q p.1 p.2 / ∫ x' : α, q x' p.2 ∂ρ.fst) ∂ρ

/-- Definitional unfolding of `mismatchedLogRateNats`. -/
theorem mismatchedLogRateNats_def (ρ : Measure (α × β)) (q : α → β → ℝ) :
    mismatchedLogRateNats ρ q =
      ∫ p : α × β, Real.log (q p.1 p.2 / ∫ x' : α, q x' p.2 ∂ρ.fst) ∂ρ := by
  rfl

/-- The mismatched decoding log-rate (in bits) of a joint measure `ρ` on `α × β` under a
positive decoding metric `q : α → β → ℝ`, given by `mismatchedLogRateNats ρ q / Real.log 2`. -/
noncomputable def mismatchedLogRateBits (ρ : Measure (α × β)) (q : α → β → ℝ) : ℝ :=
  mismatchedLogRateNats ρ q / Real.log 2

/-- Definitional unfolding of `mismatchedLogRateBits`. -/
theorem mismatchedLogRateBits_def (ρ : Measure (α × β)) (q : α → β → ℝ) :
    mismatchedLogRateBits ρ q = mismatchedLogRateNats ρ q / Real.log 2 := by
  rfl

/-- Expresses `mismatchedLogRateBits` directly as an integral of base-2 logarithms. -/
theorem mismatchedLogRateBits_eq_integral_logb (ρ : Measure (α × β)) (q : α → β → ℝ) :
    mismatchedLogRateBits ρ q =
      ∫ p : α × β, Real.logb 2 (q p.1 p.2 / ∫ x' : α, q x' p.2 ∂ρ.fst) ∂ρ := by
  rw [mismatchedLogRateBits_def, mismatchedLogRateNats_def, ← integral_div]
  simp_rw [Real.log_div_log]

/-- The generalized mutual information (in nats) of a joint measure `ρ` optimized over a parameter
subset `S : Set ι` of decoding metrics `q : ι → α → β → ℝ`. -/
noncomputable def mismatchedMetricGMINats (ρ : Measure (α × β)) {ι : Type*} (S : Set ι)
    (q : ι → α → β → ℝ) : ℝ :=
  ⨆ s : S, mismatchedLogRateNats ρ (q s.1)

/-- Definitional unfolding of `mismatchedMetricGMINats`. -/
theorem mismatchedMetricGMINats_def (ρ : Measure (α × β)) {ι : Type*} (S : Set ι)
    (q : ι → α → β → ℝ) :
    mismatchedMetricGMINats ρ S q = ⨆ s : S, mismatchedLogRateNats ρ (q s.1) := by
  rfl

/-- The generalized mutual information (in bits) of a joint measure `ρ` optimized over a parameter
subset `S : Set ι` of decoding metrics `q : ι → α → β → ℝ`. -/
noncomputable def mismatchedMetricGMIBits (ρ : Measure (α × β)) {ι : Type*} (S : Set ι)
    (q : ι → α → β → ℝ) : ℝ :=
  mismatchedMetricGMINats ρ S q / Real.log 2

/-- Definitional unfolding of `mismatchedMetricGMIBits`. -/
theorem mismatchedMetricGMIBits_def (ρ : Measure (α × β)) {ι : Type*} (S : Set ι)
    (q : ι → α → β → ℝ) :
    mismatchedMetricGMIBits ρ S q = mismatchedMetricGMINats ρ S q / Real.log 2 := by
  rfl

/-- The generalized mutual information (in nats) of a joint measure `ρ` optimized over nonnegative
scale parameters `s ≥ 0`. -/
noncomputable def mismatchedGMINats (ρ : Measure (α × β)) (q : ℝ → α → β → ℝ) : ℝ :=
  mismatchedMetricGMINats ρ (Set.Ici (0 : ℝ)) q

/-- Definitional unfolding of `mismatchedGMINats`. -/
theorem mismatchedGMINats_def (ρ : Measure (α × β)) (q : ℝ → α → β → ℝ) :
    mismatchedGMINats ρ q = ⨆ s : Set.Ici (0 : ℝ), mismatchedLogRateNats ρ (q s.1) := by
  rfl

/-- The generalized mutual information (in bits) of a joint measure `ρ` optimized over nonnegative
scale parameters `s ≥ 0`. -/
noncomputable def mismatchedGMIBits (ρ : Measure (α × β)) (q : ℝ → α → β → ℝ) : ℝ :=
  mismatchedGMINats ρ q / Real.log 2

/-- Definitional unfolding of `mismatchedGMIBits`. -/
theorem mismatchedGMIBits_def (ρ : Measure (α × β)) (q : ℝ → α → β → ℝ) :
    mismatchedGMIBits ρ q = mismatchedGMINats ρ q / Real.log 2 := by
  rfl

/-- The mismatched decoding log-rate (in nats) of two random variables `X` and `Y` under `P`. -/
noncomputable def mismatchedLogRateRVNats (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    (q : α → β → ℝ) : ℝ :=
  mismatchedLogRateNats (P.map fun ω ↦ (X ω, Y ω)) q

/-- Definitional unfolding of `mismatchedLogRateRVNats`. -/
theorem mismatchedLogRateRVNats_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (q : α → β → ℝ) :
    mismatchedLogRateRVNats X Y P q = mismatchedLogRateNats (P.map fun ω ↦ (X ω, Y ω)) q := by
  rfl

/-- The mismatched decoding log-rate (in bits) of two random variables `X` and `Y` under `P`. -/
noncomputable def mismatchedLogRateRVBits (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    (q : α → β → ℝ) : ℝ :=
  mismatchedLogRateBits (P.map fun ω ↦ (X ω, Y ω)) q

/-- Definitional unfolding of `mismatchedLogRateRVBits`. -/
theorem mismatchedLogRateRVBits_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (q : α → β → ℝ) :
    mismatchedLogRateRVBits X Y P q = mismatchedLogRateBits (P.map fun ω ↦ (X ω, Y ω)) q := by
  rfl

/-- The generalized mutual information (in nats) of two random variables `X` and `Y` under `P`. -/
noncomputable def mismatchedGMIRVNats (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    (q : ℝ → α → β → ℝ) : ℝ :=
  mismatchedGMINats (P.map fun ω ↦ (X ω, Y ω)) q

/-- Definitional unfolding of `mismatchedGMIRVNats`. -/
theorem mismatchedGMIRVNats_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (q : ℝ → α → β → ℝ) :
    mismatchedGMIRVNats X Y P q = mismatchedGMINats (P.map fun ω ↦ (X ω, Y ω)) q := by
  rfl

/-- The generalized mutual information (in bits) of two random variables `X` and `Y` under `P`. -/
noncomputable def mismatchedGMIRVBits (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    (q : ℝ → α → β → ℝ) : ℝ :=
  mismatchedGMIBits (P.map fun ω ↦ (X ω, Y ω)) q

/-- Definitional unfolding of `mismatchedGMIRVBits`. -/
theorem mismatchedGMIRVBits_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (q : ℝ → α → β → ℝ) :
    mismatchedGMIRVBits X Y P q = mismatchedGMIBits (P.map fun ω ↦ (X ω, Y ω)) q := by
  rfl

/-- The mismatched log-rate in nats of the zero measure vanishes. -/
@[simp, grind =]
theorem mismatchedLogRateNats_zero (q : α → β → ℝ) :
    mismatchedLogRateNats (0 : Measure (α × β)) q = 0 := by
  simp [mismatchedLogRateNats]

/-- The mismatched log-rate in bits of the zero measure vanishes. -/
@[simp, grind =]
theorem mismatchedLogRateBits_zero (q : α → β → ℝ) :
    mismatchedLogRateBits (0 : Measure (α × β)) q = 0 := by
  simp [mismatchedLogRateBits]

/-- The generalized mutual information over any parameter subset vanishes for the zero measure. -/
@[simp, grind =]
theorem mismatchedMetricGMINats_zero {ι : Type*} (S : Set ι) (q : ι → α → β → ℝ) :
    mismatchedMetricGMINats (0 : Measure (α × β)) S q = 0 := by
  simp [mismatchedMetricGMINats]

/-- The generalized mutual information in bits over any parameter subset vanishes for the zero
measure. -/
@[simp, grind =]
theorem mismatchedMetricGMIBits_zero {ι : Type*} (S : Set ι) (q : ι → α → β → ℝ) :
    mismatchedMetricGMIBits (0 : Measure (α × β)) S q = 0 := by
  simp [mismatchedMetricGMIBits]

/-- The generalized mutual information in nats of the zero measure vanishes. -/
@[simp, grind =]
theorem mismatchedGMINats_zero (q : ℝ → α → β → ℝ) :
    mismatchedGMINats (0 : Measure (α × β)) q = 0 := by
  simp [mismatchedGMINats]

/-- The generalized mutual information in bits of the zero measure vanishes. -/
@[simp, grind =]
theorem mismatchedGMIBits_zero (q : ℝ → α → β → ℝ) :
    mismatchedGMIBits (0 : Measure (α × β)) q = 0 := by
  simp [mismatchedGMIBits]

/-- Each parameter `s ∈ S` gives a lower bound on `mismatchedMetricGMINats` when bounded above. -/
theorem mismatchedLogRateNats_le_metricGMI (ρ : Measure (α × β)) {ι : Type*} (S : Set ι)
    (q : ι → α → β → ℝ)
    (hbdd : BddAbove (Set.range fun s : S ↦ mismatchedLogRateNats ρ (q s.1)))
    {s : ι} (hs : s ∈ S) :
    mismatchedLogRateNats ρ (q s) ≤ mismatchedMetricGMINats ρ S q :=
  le_ciSup hbdd ⟨s, hs⟩

/-- Each nonnegative `s ≥ 0` gives a lower bound on `mismatchedGMINats` when bounded above. -/
theorem mismatchedLogRateNats_le_gmi (ρ : Measure (α × β)) (q : ℝ → α → β → ℝ)
    (hbdd : BddAbove (Set.range fun s : Set.Ici (0 : ℝ) ↦ mismatchedLogRateNats ρ (q s.1)))
    {s : ℝ} (hs : 0 ≤ s) :
    mismatchedLogRateNats ρ (q s) ≤ mismatchedGMINats ρ q :=
  le_ciSup hbdd ⟨s, hs⟩

/-- Each nonnegative `s ≥ 0` gives a lower bound on `mismatchedGMIBits` when bounded above. -/
theorem mismatchedLogRateBits_le_gmi (ρ : Measure (α × β)) (q : ℝ → α → β → ℝ)
    (hbdd : BddAbove (Set.range fun s : Set.Ici (0 : ℝ) ↦ mismatchedLogRateNats ρ (q s.1)))
    {s : ℝ} (hs : 0 ≤ s) :
    mismatchedLogRateBits ρ (q s) ≤ mismatchedGMIBits ρ q :=
  div_le_div_of_nonneg_right (mismatchedLogRateNats_le_gmi ρ q hbdd hs) (Real.log_pos one_lt_two).le

/-- When `S` is nonempty and the mismatched log-rates are bounded above,
`mismatchedMetricGMIBits` equals the supremum of the bit-rates. -/
theorem mismatchedMetricGMIBits_eq_iSup_of_bddAbove (ρ : Measure (α × β)) {ι : Type*}
    (S : Set ι) (hS : S.Nonempty) (q : ι → α → β → ℝ)
    (hbdd : BddAbove (Set.range fun s : S ↦ mismatchedLogRateNats ρ (q s.1))) :
    mismatchedMetricGMIBits ρ S q = ⨆ s : S, mismatchedLogRateBits ρ (q s.1) := by
  have : Nonempty S := hS.to_subtype
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbdd' : BddAbove (Set.range fun s : S ↦ mismatchedLogRateBits ρ (q s.1)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M / Real.log 2, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact div_le_div_of_nonneg_right (hM ⟨s, rfl⟩) hlog.le
  refine le_antisymm ?_ ?_
  · rw [mismatchedMetricGMIBits_def, div_le_iff₀ hlog]
    refine ciSup_le fun s ↦ ?_
    rw [← div_le_iff₀ hlog]
    exact le_ciSup hbdd' s
  · refine ciSup_le fun s ↦ ?_
    exact div_le_div_of_nonneg_right (le_ciSup hbdd s) hlog.le

/-- When the mismatched log-rates are bounded above on `[0, ∞)`, `mismatchedGMIBits` equals the
supremum of the bit-rates over `s ≥ 0`. -/
theorem mismatchedGMIBits_eq_iSup_of_bddAbove (ρ : Measure (α × β)) (q : ℝ → α → β → ℝ)
    (hbdd : BddAbove (Set.range fun s : Set.Ici (0 : ℝ) ↦ mismatchedLogRateNats ρ (q s.1))) :
    mismatchedGMIBits ρ q = ⨆ s : Set.Ici (0 : ℝ), mismatchedLogRateBits ρ (q s.1) :=
  mismatchedMetricGMIBits_eq_iSup_of_bddAbove ρ (Set.Ici 0) Set.nonempty_Ici q hbdd

end Definitions

section UpperBound

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- Elementary pointwise divergence inequality: for all `r ≥ 0` and `c > 0`,
`r * Real.log c ≤ klFun r + (c - 1)`, with equality when `r = c`. -/
theorem mul_log_le_klFun_add_sub_one {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) :
    r * Real.log c ≤ klFun r + (c - 1) := by
  rw [klFun_apply]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [zero_mul, sub_zero]
    linarith
  · have hlog : Real.log (c / r) ≤ c / r - 1 := Real.log_le_sub_one_of_pos (div_pos hc hrpos)
    rw [Real.log_div hc.ne' hrpos.ne'] at hlog
    have hmul : r * (Real.log c - Real.log r) ≤ r * (c / r - 1) :=
      mul_le_mul_of_nonneg_left hlog hrpos.le
    have hrdiv : r * (c / r - 1) = c - r := by
      field_simp [hrpos.ne']
    linarith

private lemma partition_pos {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {q : α → β → ℝ}
    (hq_pos : ∀ a b, 0 < q a b) (hq_int : ∀ b, Integrable (fun x' ↦ q x' b) ρ.fst) (b : β) :
    0 < ∫ x' : α, q x' b ∂ρ.fst := by
  rw [integral_pos_iff_support_of_nonneg (fun x' ↦ (hq_pos x' b).le) (hq_int b)]
  have hsupp : Function.support (fun x' ↦ q x' b) = Set.univ := by
    ext x'
    simp [(hq_pos x' b).ne']
  simp [hsupp]

private lemma measurable_partition {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {q : α → β → ℝ} (hq_meas : Measurable (Function.uncurry q)) :
    Measurable fun b : β ↦ ∫ x' : α, q x' b ∂ρ.fst :=
  (hq_meas.stronglyMeasurable.integral_prod_left).measurable

private lemma integrable_and_integral_normRatio {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {q : α → β → ℝ} (hq_meas : Measurable (Function.uncurry q)) (hq_pos : ∀ a b, 0 < q a b)
    (hq_int : ∀ b, Integrable (fun x' ↦ q x' b) ρ.fst) :
    Integrable (fun p : α × β ↦ q p.1 p.2 / ∫ x' : α, q x' p.2 ∂ρ.fst) (ρ.fst.prod ρ.snd) ∧
      ∫ p : α × β, q p.1 p.2 / ∫ x' : α, q x' p.2 ∂ρ.fst ∂(ρ.fst.prod ρ.snd) = 1 := by
  let Z : β → ℝ := fun b ↦ ∫ x' : α, q x' b ∂ρ.fst
  let c : α × β → ℝ := fun p ↦ q p.1 p.2 / Z p.2
  have hZ_pos : ∀ b, 0 < Z b := fun b ↦ partition_pos hq_pos hq_int b
  have hc_pos : ∀ p, 0 < c p := fun p ↦ div_pos (hq_pos p.1 p.2) (hZ_pos p.2)
  have hZ_meas : Measurable Z := measurable_partition hq_meas
  have hc_meas : Measurable c := hq_meas.div (hZ_meas.comp measurable_snd)
  have h_fiber : ∀ b : β, ∫⁻ a : α, ENNReal.ofReal (c (a, b)) ∂ρ.fst = 1 := by
    intro b
    have h_int_b : Integrable (fun a ↦ c (a, b)) ρ.fst := (hq_int b).div_const (Z b)
    have h_eq_one : ∫ a : α, c (a, b) ∂ρ.fst = 1 := by
      change (∫ a : α, q a b / Z b ∂ρ.fst) = 1
      rw [integral_div, div_self (hZ_pos b).ne']
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_b
      (Filter.Eventually.of_forall fun a ↦ (hc_pos (a, b)).le), h_eq_one, ENNReal.ofReal_one]
  have h_lint : ∫⁻ p : α × β, ENNReal.ofReal (c p) ∂(ρ.fst.prod ρ.snd) = 1 := by
    rw [lintegral_prod_symm' (fun p ↦ ENNReal.ofReal (c p))
      (ENNReal.measurable_ofReal.comp hc_meas)]
    simp_rw [h_fiber]
    simp
  have h_int : Integrable c (ρ.fst.prod ρ.snd) := by
    refine ⟨hc_meas.aestronglyMeasurable, ?_⟩
    have h_enorm : (fun p : α × β ↦ ‖c p‖ₑ) = fun p ↦ ENNReal.ofReal (c p) := by
      ext p
      exact Real.eNorm_of_nonneg (hc_pos p).le
    rw [HasFiniteIntegral, h_enorm, h_lint]
    exact ENNReal.one_lt_top
  refine ⟨h_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p ↦ (hc_pos p).le)
    hc_meas.aestronglyMeasurable, h_lint, ENNReal.toReal_one]

/-- **Unconditional mismatched-decoding upper bound (nats)**: for any joint probability measure `ρ`
on `α × β` with finite mutual information and any measurable strictly positive metric `q` whose
marginal expectation `∫ x', q x' b ∂ρ.fst` is finite for every `b` and whose normalized log-metric
is `ρ`-integrable, the mismatched decoding log-rate is at most `mutualInfo ρ`. -/
theorem mismatchedLogRateNats_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (q : α → β → ℝ) (hq_meas : Measurable (Function.uncurry q)) (hq_pos : ∀ a b, 0 < q a b)
    (hq_int : ∀ b, Integrable (fun x' ↦ q x' b) ρ.fst)
    (hlog_int : Integrable
      (fun p : α × β ↦ Real.log (q p.1 p.2 / ∫ x' : α, q x' p.2 ∂ρ.fst)) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    mismatchedLogRateNats ρ q ≤ (mutualInfo ρ).toReal := by
  let ν : Measure (α × β) := ρ.fst.prod ρ.snd
  have hkl : klDiv ρ ν ≠ ∞ := by
    rwa [← mutualInfo_def]
  obtain ⟨h_ac, h_llr⟩ := klDiv_ne_top_iff.mp hkl
  let Z : β → ℝ := fun b ↦ ∫ x' : α, q x' b ∂ρ.fst
  let c : α × β → ℝ := fun p ↦ q p.1 p.2 / Z p.2
  have hZ_pos : ∀ b, 0 < Z b := fun b ↦ partition_pos hq_pos hq_int b
  have hc_pos : ∀ p, 0 < c p := fun p ↦ div_pos (hq_pos p.1 p.2) (hZ_pos p.2)
  obtain ⟨hc_int, hc_integral⟩ := integrable_and_integral_normRatio hq_meas hq_pos hq_int
  have hr_log_int : Integrable
      (fun p : α × β ↦ (ρ.rnDeriv ν p).toReal * Real.log (c p)) ν :=
    (integrable_toReal_rnDeriv_mul_iff h_ac).mpr hlog_int
  have h_klFun_int : Integrable (fun p : α × β ↦ klFun (ρ.rnDeriv ν p).toReal) ν :=
    (integrable_klFun_rnDeriv_iff h_ac).mpr h_llr
  have h_sub_int : Integrable (fun p : α × β ↦ c p - 1) ν :=
    hc_int.sub (integrable_const 1)
  have h_rhs_int : Integrable (fun p : α × β ↦ klFun (ρ.rnDeriv ν p).toReal + (c p - 1)) ν :=
    h_klFun_int.add h_sub_int
  have h_ptwise : ∀ p : α × β,
      (ρ.rnDeriv ν p).toReal * Real.log (c p) ≤ klFun (ρ.rnDeriv ν p).toReal + (c p - 1) :=
    fun p ↦ mul_log_le_klFun_add_sub_one ENNReal.toReal_nonneg (hc_pos p)
  have h_mono := integral_mono hr_log_int h_rhs_int h_ptwise
  rw [integral_toReal_rnDeriv_mul h_ac] at h_mono
  rw [integral_add h_klFun_int h_sub_int, integral_sub hc_int (integrable_const 1)] at h_mono
  have h_sub_zero : ∫ p : α × β, c p ∂ν - ∫ _ : α × β, (1 : ℝ) ∂ν = 0 := by
    rw [hc_integral]
    simp [ν]
  rw [h_sub_zero, add_zero, ← toReal_klDiv_eq_integral_klFun h_ac, ← mutualInfo_def] at h_mono
  exact h_mono

/-- **Unconditional mismatched-decoding upper bound (bits)**. -/
theorem mismatchedLogRateBits_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (q : α → β → ℝ) (hq_meas : Measurable (Function.uncurry q)) (hq_pos : ∀ a b, 0 < q a b)
    (hq_int : ∀ b, Integrable (fun x' ↦ q x' b) ρ.fst)
    (hlog_int : Integrable
      (fun p : α × β ↦ Real.log (q p.1 p.2 / ∫ x' : α, q x' p.2 ∂ρ.fst)) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    mismatchedLogRateBits ρ q ≤ (mutualInfo ρ).toReal / Real.log 2 :=
  div_le_div_of_nonneg_right
    (mismatchedLogRateNats_le_mutualInfo ρ q hq_meas hq_pos hq_int hlog_int hmi)
    (Real.log_pos one_lt_two).le

/-- Boundedness above of the mismatched log-rates over a parameter subset `S` when `mutualInfo ρ`
is finite. -/
theorem bddAbove_mismatchedLogRateNats (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {ι : Type*} (S : Set ι) (q : ι → α → β → ℝ)
    (hq_meas : ∀ s ∈ S, Measurable (Function.uncurry (q s)))
    (hq_pos : ∀ s ∈ S, ∀ a b, 0 < q s a b)
    (hq_int : ∀ s ∈ S, ∀ b, Integrable (fun x' ↦ q s x' b) ρ.fst)
    (hlog_int : ∀ s ∈ S, Integrable
      (fun p : α × β ↦ Real.log (q s p.1 p.2 / ∫ x' : α, q s x' p.2 ∂ρ.fst)) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    BddAbove (Set.range fun s : S ↦ mismatchedLogRateNats ρ (q s.1)) := by
  refine ⟨(mutualInfo ρ).toReal, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact mismatchedLogRateNats_le_mutualInfo ρ (q s.1) (hq_meas s.1 s.2)
    (hq_pos s.1 s.2) (hq_int s.1 s.2) (hlog_int s.1 s.2) hmi

/-- **Unconditional GMI upper bound (nats)** over an arbitrary parameter subset `S`. -/
theorem mismatchedMetricGMINats_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {ι : Type*} (S : Set ι) (q : ι → α → β → ℝ)
    (hq_meas : ∀ s ∈ S, Measurable (Function.uncurry (q s)))
    (hq_pos : ∀ s ∈ S, ∀ a b, 0 < q s a b)
    (hq_int : ∀ s ∈ S, ∀ b, Integrable (fun x' ↦ q s x' b) ρ.fst)
    (hlog_int : ∀ s ∈ S, Integrable
      (fun p : α × β ↦ Real.log (q s p.1 p.2 / ∫ x' : α, q s x' p.2 ∂ρ.fst)) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    mismatchedMetricGMINats ρ S q ≤ (mutualInfo ρ).toReal := by
  by_cases hS : S.Nonempty
  · have : Nonempty S := hS.to_subtype
    exact ciSup_le fun s ↦ mismatchedLogRateNats_le_mutualInfo ρ (q s.1)
      (hq_meas s.1 s.2) (hq_pos s.1 s.2) (hq_int s.1 s.2) (hlog_int s.1 s.2) hmi
  · have : IsEmpty S := ⟨fun s ↦ hS ⟨s.1, s.2⟩⟩
    rw [mismatchedMetricGMINats_def, iSup_of_empty', Real.sSup_empty]
    exact ENNReal.toReal_nonneg

/-- **Unconditional GMI upper bound (bits)** over an arbitrary parameter subset `S`. -/
theorem mismatchedMetricGMIBits_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {ι : Type*} (S : Set ι) (q : ι → α → β → ℝ)
    (hq_meas : ∀ s ∈ S, Measurable (Function.uncurry (q s)))
    (hq_pos : ∀ s ∈ S, ∀ a b, 0 < q s a b)
    (hq_int : ∀ s ∈ S, ∀ b, Integrable (fun x' ↦ q s x' b) ρ.fst)
    (hlog_int : ∀ s ∈ S, Integrable
      (fun p : α × β ↦ Real.log (q s p.1 p.2 / ∫ x' : α, q s x' p.2 ∂ρ.fst)) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    mismatchedMetricGMIBits ρ S q ≤ (mutualInfo ρ).toReal / Real.log 2 :=
  div_le_div_of_nonneg_right
    (mismatchedMetricGMINats_le_mutualInfo ρ S q hq_meas hq_pos hq_int hlog_int hmi)
    (Real.log_pos one_lt_two).le

/-- **Unconditional GMI upper bound (nats)** over nonnegative scale parameters `s ≥ 0`. -/
theorem mismatchedGMINats_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (q : ℝ → α → β → ℝ)
    (hq_meas : ∀ s, 0 ≤ s → Measurable (Function.uncurry (q s)))
    (hq_pos : ∀ s, 0 ≤ s → ∀ a b, 0 < q s a b)
    (hq_int : ∀ s, 0 ≤ s → ∀ b, Integrable (fun x' ↦ q s x' b) ρ.fst)
    (hlog_int : ∀ s, 0 ≤ s → Integrable
      (fun p : α × β ↦ Real.log (q s p.1 p.2 / ∫ x' : α, q s x' p.2 ∂ρ.fst)) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    mismatchedGMINats ρ q ≤ (mutualInfo ρ).toReal :=
  mismatchedMetricGMINats_le_mutualInfo ρ (Set.Ici 0) q hq_meas hq_pos hq_int hlog_int hmi

/-- **Unconditional GMI upper bound (bits)** over nonnegative scale parameters `s ≥ 0`. -/
theorem mismatchedGMIBits_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (q : ℝ → α → β → ℝ)
    (hq_meas : ∀ s, 0 ≤ s → Measurable (Function.uncurry (q s)))
    (hq_pos : ∀ s, 0 ≤ s → ∀ a b, 0 < q s a b)
    (hq_int : ∀ s, 0 ≤ s → ∀ b, Integrable (fun x' ↦ q s x' b) ρ.fst)
    (hlog_int : ∀ s, 0 ≤ s → Integrable
      (fun p : α × β ↦ Real.log (q s p.1 p.2 / ∫ x' : α, q s x' p.2 ∂ρ.fst)) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    mismatchedGMIBits ρ q ≤ (mutualInfo ρ).toReal / Real.log 2 :=
  div_le_div_of_nonneg_right
    (mismatchedGMINats_le_mutualInfo ρ q hq_meas hq_pos hq_int hlog_int hmi)
    (Real.log_pos one_lt_two).le

/-- Unconditional mismatched log-rate upper bound (nats) for random variables `X` and `Y`. -/
theorem mismatchedLogRateRVNats_le_mutualInfoRV {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (q : α → β → ℝ)
    (hq_meas : Measurable (Function.uncurry q)) (hq_pos : ∀ a b, 0 < q a b)
    (hq_int : ∀ b, Integrable (fun x' ↦ q x' b) (P.map fun ω ↦ (X ω, Y ω)).fst)
    (hlog_int : Integrable
      (fun p : α × β ↦
        Real.log (q p.1 p.2 / ∫ x' : α, q x' p.2 ∂(P.map fun ω ↦ (X ω, Y ω)).fst))
      (P.map fun ω ↦ (X ω, Y ω)))
    (hmi : mutualInfoRV X Y P ≠ ∞) :
    mismatchedLogRateRVNats X Y P q ≤ (mutualInfoRV X Y P).toReal := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  rw [mutualInfoRV_def] at hmi ⊢
  exact mismatchedLogRateNats_le_mutualInfo (P.map fun ω ↦ (X ω, Y ω)) q
    hq_meas hq_pos hq_int hlog_int hmi

/-- Unconditional mismatched log-rate upper bound (bits) for random variables `X` and `Y`. -/
theorem mismatchedLogRateRVBits_le_mutualInfoRV {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (q : α → β → ℝ)
    (hq_meas : Measurable (Function.uncurry q)) (hq_pos : ∀ a b, 0 < q a b)
    (hq_int : ∀ b, Integrable (fun x' ↦ q x' b) (P.map fun ω ↦ (X ω, Y ω)).fst)
    (hlog_int : Integrable
      (fun p : α × β ↦
        Real.log (q p.1 p.2 / ∫ x' : α, q x' p.2 ∂(P.map fun ω ↦ (X ω, Y ω)).fst))
      (P.map fun ω ↦ (X ω, Y ω)))
    (hmi : mutualInfoRV X Y P ≠ ∞) :
    mismatchedLogRateRVBits X Y P q ≤ (mutualInfoRV X Y P).toReal / Real.log 2 :=
  div_le_div_of_nonneg_right
    (mismatchedLogRateRVNats_le_mutualInfoRV hX hY q hq_meas hq_pos hq_int hlog_int hmi)
    (Real.log_pos one_lt_two).le

/-- Unconditional GMI upper bound (nats) for random variables `X` and `Y`. -/
theorem mismatchedGMIRVNats_le_mutualInfoRV {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (q : ℝ → α → β → ℝ)
    (hq_meas : ∀ s, 0 ≤ s → Measurable (Function.uncurry (q s)))
    (hq_pos : ∀ s, 0 ≤ s → ∀ a b, 0 < q s a b)
    (hq_int : ∀ s, 0 ≤ s → ∀ b,
      Integrable (fun x' ↦ q s x' b) (P.map fun ω ↦ (X ω, Y ω)).fst)
    (hlog_int : ∀ s, 0 ≤ s → Integrable
      (fun p : α × β ↦
        Real.log (q s p.1 p.2 / ∫ x' : α, q s x' p.2 ∂(P.map fun ω ↦ (X ω, Y ω)).fst))
      (P.map fun ω ↦ (X ω, Y ω)))
    (hmi : mutualInfoRV X Y P ≠ ∞) :
    mismatchedGMIRVNats X Y P q ≤ (mutualInfoRV X Y P).toReal := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  rw [mutualInfoRV_def] at hmi ⊢
  exact mismatchedGMINats_le_mutualInfo (P.map fun ω ↦ (X ω, Y ω)) q
    hq_meas hq_pos hq_int hlog_int hmi

/-- Unconditional GMI upper bound (bits) for random variables `X` and `Y`. -/
theorem mismatchedGMIRVBits_le_mutualInfoRV {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (q : ℝ → α → β → ℝ)
    (hq_meas : ∀ s, 0 ≤ s → Measurable (Function.uncurry (q s)))
    (hq_pos : ∀ s, 0 ≤ s → ∀ a b, 0 < q s a b)
    (hq_int : ∀ s, 0 ≤ s → ∀ b,
      Integrable (fun x' ↦ q s x' b) (P.map fun ω ↦ (X ω, Y ω)).fst)
    (hlog_int : ∀ s, 0 ≤ s → Integrable
      (fun p : α × β ↦
        Real.log (q s p.1 p.2 / ∫ x' : α, q s x' p.2 ∂(P.map fun ω ↦ (X ω, Y ω)).fst))
      (P.map fun ω ↦ (X ω, Y ω)))
    (hmi : mutualInfoRV X Y P ≠ ∞) :
    mismatchedGMIRVBits X Y P q ≤ (mutualInfoRV X Y P).toReal / Real.log 2 :=
  div_le_div_of_nonneg_right
    (mismatchedGMIRVNats_le_mutualInfoRV hX hY q hq_meas hq_pos hq_int hlog_int hmi)
    (Real.log_pos one_lt_two).le

end UpperBound

section GaussianNN

variable {ι : Type*}

/-- The scaled Gaussian nearest-neighbor decoding metric on a complex constellation `x : ι → ℂ`
with complex channel gain `ρk : ℂ` and scale `s : ℝ`:
`gaussianNNMetric ρk x s i y = Real.exp (-s * Complex.normSq (y - ρk * x i))`. -/
noncomputable def gaussianNNMetric (ρk : ℂ) (x : ι → ℂ) (s : ℝ) (i : ι) (y : ℂ) : ℝ :=
  Real.exp (-s * Complex.normSq (y - ρk * x i))

/-- Definitional unfolding of `gaussianNNMetric`. -/
theorem gaussianNNMetric_def (ρk : ℂ) (x : ι → ℂ) (s : ℝ) :
    gaussianNNMetric ρk x s = fun i y ↦ Real.exp (-s * Complex.normSq (y - ρk * x i)) := by
  rfl

/-- Pointwise evaluation of `gaussianNNMetric`. -/
@[simp, grind =]
theorem gaussianNNMetric_apply (ρk : ℂ) (x : ι → ℂ) (s : ℝ) (i : ι) (y : ℂ) :
    gaussianNNMetric ρk x s i y = Real.exp (-s * Complex.normSq (y - ρk * x i)) := by
  rfl

/-- `gaussianNNMetric` is strictly positive everywhere. -/
theorem gaussianNNMetric_pos (ρk : ℂ) (x : ι → ℂ) (s : ℝ) (i : ι) (y : ℂ) :
    0 < gaussianNNMetric ρk x s i y :=
  Real.exp_pos _

/-- Joint measurability of `Function.uncurry (gaussianNNMetric ρk x s)` on `ι × ℂ`. -/
theorem measurable_gaussianNNMetric [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ρk : ℂ) (x : ι → ℂ) (s : ℝ) :
    Measurable (Function.uncurry (gaussianNNMetric ρk x s)) := by
  have hx : Measurable x := measurable_of_countable x
  have hdiff : Measurable fun p : ι × ℂ ↦ p.2 - ρk * x p.1 :=
    measurable_snd.sub (measurable_const.mul (hx.comp measurable_fst))
  exact Real.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_normSq.measurable.comp hdiff))

/-- Any finite measure on a finite type `ι` integrates `gaussianNNMetric ρk x s · y`. -/
theorem integrable_gaussianNNMetric_fst [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure ι) [IsFiniteMeasure μ] (ρk : ℂ) (x : ι → ℂ) (s : ℝ) (y : ℂ) :
    Integrable (fun i : ι ↦ gaussianNNMetric ρk x s i y) μ :=
  Integrable.of_finite

/-- Expectation of `gaussianNNMetric` under the uniform prior `(PMF.uniformFintype ι).toMeasure`. -/
theorem integral_gaussianNNMetric_uniform [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ρk : ℂ) (x : ι → ℂ) (s : ℝ) (y : ℂ) :
    ∫ i : ι, gaussianNNMetric ρk x s i y ∂(PMF.uniformFintype ι).toMeasure =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, gaussianNNMetric ρk x s i y := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformFintype_apply, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum]

/-- Explicit log-rate formula (nats) for `gaussianNNMetric` when the input marginal is uniform. -/
theorem mismatchedLogRateNats_gaussianNN_eq [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : Measure (ι × ℂ)}
    (h_fst : ρ.fst = (PMF.uniformFintype ι).toMeasure) (ρk : ℂ) (x : ι → ℂ) (s : ℝ) :
    mismatchedLogRateNats ρ (gaussianNNMetric ρk x s) =
      ∫ p : ι × ℂ,
        Real.log (Real.exp (-s * Complex.normSq (p.2 - ρk * x p.1)) /
          ((Fintype.card ι : ℝ)⁻¹ *
            ∑ j : ι, Real.exp (-s * Complex.normSq (p.2 - ρk * x j)))) ∂ρ := by
  rw [mismatchedLogRateNats_def]
  simp_rw [h_fst, integral_gaussianNNMetric_uniform, gaussianNNMetric_apply]

/-- Explicit log-rate formula (bits) for `gaussianNNMetric` when the input marginal is uniform. -/
theorem mismatchedLogRateBits_gaussianNN_eq [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : Measure (ι × ℂ)}
    (h_fst : ρ.fst = (PMF.uniformFintype ι).toMeasure) (ρk : ℂ) (x : ι → ℂ) (s : ℝ) :
    mismatchedLogRateBits ρ (gaussianNNMetric ρk x s) =
      ∫ p : ι × ℂ,
        Real.logb 2 (Real.exp (-s * Complex.normSq (p.2 - ρk * x p.1)) /
          ((Fintype.card ι : ℝ)⁻¹ *
            ∑ j : ι, Real.exp (-s * Complex.normSq (p.2 - ρk * x j)))) ∂ρ := by
  rw [mismatchedLogRateBits_eq_integral_logb]
  simp_rw [h_fst, integral_gaussianNNMetric_uniform, gaussianNNMetric_apply]

/-- Pointwise quadratic growth bound for the logarithm of the normalized Gaussian nearest-neighbor
metric. -/
theorem abs_log_gaussianNN_ratio_le [Fintype ι] [Nonempty ι] (ρk : ℂ) (x : ι → ℂ) (s : ℝ)
    (i : ι) (y : ℂ) :
    |Real.log (gaussianNNMetric ρk x s i y /
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, gaussianNNMetric ρk x s j y))| ≤
      Real.log (Fintype.card ι) +
        4 * |s| * (‖y‖ ^ 2 +
          (Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦ ‖ρk * x j‖) ^ 2) := by
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦ ‖ρk * x j‖
  let B : ℝ := |s| * (2 * (‖y‖ ^ 2 + R ^ 2))
  let num : ι → ℝ := fun j ↦ gaussianNNMetric ρk x s j y
  let Z : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, num j
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hnum_pos : ∀ j, 0 < num j := fun j ↦ gaussianNNMetric_pos ρk x s j y
  have hsum_pos : 0 < ∑ j : ι, num j :=
    Finset.sum_pos (fun j _ ↦ hnum_pos j) Finset.univ_nonempty
  have hZ_pos : 0 < Z := mul_pos (inv_pos.mpr hcard_pos) hsum_pos
  have hratio_pos : 0 < num i / Z := div_pos (hnum_pos i) hZ_pos
  have h_le_sum : num i ≤ ∑ j : ι, num j :=
    Finset.single_le_sum (fun j _ ↦ (hnum_pos j).le) (Finset.mem_univ i)
  have hratio_le_card : num i / Z ≤ (Fintype.card ι : ℝ) := by
    rw [div_le_iff₀ hZ_pos]
    calc num i ≤ ∑ j : ι, num j := h_le_sum
      _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, num j) := by
          field_simp [hcard_pos.ne']
  have hlog_upper : Real.log (num i / Z) ≤ Real.log (Fintype.card ι) :=
    Real.log_le_log hratio_pos hratio_le_card
  have hnormSq_le : ∀ j : ι, Complex.normSq (y - ρk * x j) ≤ 2 * (‖y‖ ^ 2 + R ^ 2) := by
    intro j
    rw [Complex.normSq_eq_norm_sq]
    have htri : ‖y - ρk * x j‖ ≤ ‖y‖ + R :=
      (norm_sub_le y (ρk * x j)).trans
        (add_le_add le_rfl (Finset.le_sup' (fun k : ι ↦ ‖ρk * x k‖) (Finset.mem_univ j)))
    have hsq : ‖y - ρk * x j‖ ^ 2 ≤ (‖y‖ + R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖y‖ - R)]
  have hexp_bounds : ∀ j : ι, Real.exp (-B) ≤ num j ∧ num j ≤ Real.exp B := by
    intro j
    have hns_nn : 0 ≤ Complex.normSq (y - ρk * x j) := Complex.normSq_nonneg _
    have h_abs : |-s * Complex.normSq (y - ρk * x j)| ≤ B := by
      rw [abs_mul, abs_neg, abs_of_nonneg hns_nn]
      exact mul_le_mul_of_nonneg_left (hnormSq_le j) (abs_nonneg s)
    obtain ⟨h_lo, h_hi⟩ := abs_le.mp h_abs
    exact ⟨Real.exp_le_exp.mpr h_lo, Real.exp_le_exp.mpr h_hi⟩
  have hZ_le : Z ≤ Real.exp B := by
    have hsum_le : ∑ j : ι, num j ≤ ∑ _j : ι, Real.exp B :=
      Finset.sum_le_sum fun j _ ↦ (hexp_bounds j).2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    calc Z = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, num j := rfl
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * Real.exp B) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      _ = Real.exp B := by field_simp [hcard_pos.ne']
  have hratio_lower : Real.exp (-2 * B) ≤ num i / Z := by
    have h1 : Real.exp (-B) / Real.exp B ≤ num i / Z :=
      div_le_div₀ (Real.exp_pos _).le (hexp_bounds i).1 hZ_pos hZ_le
    rwa [← Real.exp_sub, show -B - B = -2 * B by ring] at h1
  have hlog_lower : -2 * B ≤ Real.log (num i / Z) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hratio_lower
  have hlog_card_nn : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hcard_ge_one
  have hB_nn : 0 ≤ B := mul_nonneg (abs_nonneg s)
    (mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h4B : 4 * |s| * (‖y‖ ^ 2 + R ^ 2) = 2 * B := by
    dsimp [B]
    ring
  rw [h4B, abs_le]
  constructor <;> linarith

/-- Under a uniform input marginal and finite second output moment
`Integrable (fun p ↦ ‖p.2‖ ^ 2) ρ`, the normalized log-likelihood ratio of `gaussianNNMetric` is
`ρ`-integrable for every `s : ℝ`. -/
theorem integrable_log_gaussianNNMetric [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ρ : Measure (ι × ℂ)) [IsFiniteMeasure ρ]
    (h_fst : ρ.fst = (PMF.uniformFintype ι).toMeasure)
    (ρk : ℂ) (x : ι → ℂ) (s : ℝ)
    (hy2 : Integrable (fun p : ι × ℂ ↦ ‖p.2‖ ^ 2) ρ) :
    Integrable (fun p : ι × ℂ ↦
      Real.log (gaussianNNMetric ρk x s p.1 p.2 /
        ∫ j : ι, gaussianNNMetric ρk x s j p.2 ∂ρ.fst)) ρ := by
  simp_rw [h_fst, integral_gaussianNNMetric_uniform]
  have hq_meas : Measurable (Function.uncurry (gaussianNNMetric ρk x s)) :=
    measurable_gaussianNNMetric ρk x s
  have hZ_meas : Measurable fun y : ℂ ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, gaussianNNMetric ρk x s j y := by
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact hq_meas.comp (measurable_const.prodMk measurable_id)
  have hf_meas : Measurable fun p : ι × ℂ ↦
      Real.log (gaussianNNMetric ρk x s p.1 p.2 /
        ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, gaussianNNMetric ρk x s j p.2)) :=
    Real.measurable_log.comp (hq_meas.div (hZ_meas.comp measurable_snd))
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦ ‖ρk * x j‖
  have h_bound_int : Integrable (fun p : ι × ℂ ↦
      Real.log (Fintype.card ι) + 4 * |s| * (‖p.2‖ ^ 2 + R ^ 2)) ρ :=
    (integrable_const _).add ((hy2.add (integrable_const (R ^ 2))).const_mul (4 * |s|))
  refine h_bound_int.mono' hf_meas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  simpa only [Real.norm_eq_abs] using abs_log_gaussianNN_ratio_le ρk x s p.1 p.2

/-- **Unconditional Gaussian nearest-neighbor GMI upper bound (nats)**: for any joint probability
measure `ρ` on `ι × ℂ` with uniform input marginal, finite mutual information, and finite second
output moment, `mismatchedGMINats ρ (gaussianNNMetric ρk x) ≤ (mutualInfo ρ).toReal`. -/
theorem mismatchedGMINats_gaussianNN_le_mutualInfo [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ρ : Measure (ι × ℂ)) [IsProbabilityMeasure ρ]
    (h_fst : ρ.fst = (PMF.uniformFintype ι).toMeasure)
    (ρk : ℂ) (x : ι → ℂ)
    (hy2 : Integrable (fun p : ι × ℂ ↦ ‖p.2‖ ^ 2) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    mismatchedGMINats ρ (gaussianNNMetric ρk x) ≤ (mutualInfo ρ).toReal :=
  mismatchedGMINats_le_mutualInfo ρ (gaussianNNMetric ρk x)
    (fun s _ ↦ measurable_gaussianNNMetric ρk x s)
    (fun s _ i y ↦ gaussianNNMetric_pos ρk x s i y)
    (fun s _ y ↦ integrable_gaussianNNMetric_fst ρ.fst ρk x s y)
    (fun s _ ↦ integrable_log_gaussianNNMetric ρ h_fst ρk x s hy2)
    hmi

/-- **Unconditional Gaussian nearest-neighbor GMI upper bound (bits)**. -/
theorem mismatchedGMIBits_gaussianNN_le_mutualInfo [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ρ : Measure (ι × ℂ)) [IsProbabilityMeasure ρ]
    (h_fst : ρ.fst = (PMF.uniformFintype ι).toMeasure)
    (ρk : ℂ) (x : ι → ℂ)
    (hy2 : Integrable (fun p : ι × ℂ ↦ ‖p.2‖ ^ 2) ρ)
    (hmi : mutualInfo ρ ≠ ∞) :
    mismatchedGMIBits ρ (gaussianNNMetric ρk x) ≤ (mutualInfo ρ).toReal / Real.log 2 :=
  div_le_div_of_nonneg_right
    (mismatchedGMINats_gaussianNN_le_mutualInfo ρ h_fst ρk x hy2 hmi)
    (Real.log_pos one_lt_two).le

end GaussianNN

section Witnesses

/-- Binary symmetric channel joint probability measure on `Bool × Bool` with uniform input and
crossover probability `1 / 4`, assigning `3 / 8` to diagonal pairs and `1 / 8` to off-diagonal
pairs. -/
noncomputable def bscQuarterMeasure : Measure (Bool × Bool) :=
  (3 / 4 : ℝ≥0) • diagonalBoolMeasure +
    (1 / 4 : ℝ≥0) • (uniformBoolMeasure.map fun b ↦ (b, !b))

/-- Definitional unfolding of `bscQuarterMeasure`. -/
theorem bscQuarterMeasure_def :
    bscQuarterMeasure =
      (3 / 4 : ℝ≥0) • diagonalBoolMeasure +
        (1 / 4 : ℝ≥0) • (uniformBoolMeasure.map fun b ↦ (b, !b)) := by
  rfl

/-- `bscQuarterMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureBscQuarterMeasure : IsProbabilityMeasure bscQuarterMeasure where
  measure_univ := by
    rw [bscQuarterMeasure_def, add_apply, smul_apply, smul_apply, measure_univ,
      Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.coe_add, show (3 / 4 : ℝ≥0) + 1 / 4 = 1 by norm_num, ENNReal.coe_one]

/-- `bscQuarterMeasure` assigns mass `3 / 8` to diagonal singletons and `1 / 8` to off-diagonal
singletons. -/
@[simp, grind =]
theorem bscQuarterMeasure_singleton (p : Bool × Bool) :
    bscQuarterMeasure {p} = if p.1 = p.2 then (3 / 8 : ℝ≥0∞) else (1 / 8 : ℝ≥0∞) := by
  have h38 : (3 / 4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 3 / 8 := by
    rw [div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
    rw [div_eq_mul_inv]
  have h18 : (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 1 / 8 := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  rw [bscQuarterMeasure_def, add_apply, smul_apply, smul_apply, diagonalBoolMeasure_singleton,
    Measure.map_apply (by fun_prop) (measurableSet_singleton p), ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num)]
  rcases p with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · have hpre : (fun b : Bool ↦ (b, !b)) ⁻¹' {(false, false)} = ∅ := by
      ext b; cases b <;> simp
    rw [hpre, measure_empty]
    simp [h38]
  · have hpre : (fun b : Bool ↦ (b, !b)) ⁻¹' {(false, true)} = {false} := by
      ext b; cases b <;> simp
    rw [hpre, uniformBoolMeasure_singleton]
    simp [h18]
  · have hpre : (fun b : Bool ↦ (b, !b)) ⁻¹' {(true, false)} = {true} := by
      ext b; cases b <;> simp
    rw [hpre, uniformBoolMeasure_singleton]
    simp [h18]
  · have hpre : (fun b : Bool ↦ (b, !b)) ⁻¹' {(true, true)} = ∅ := by
      ext b; cases b <;> simp
    rw [hpre, measure_empty]
    simp [h38]

private lemma three_eighths_add_inv_eight : (3 / 8 : ℝ≥0∞) + 8⁻¹ = 2⁻¹ := by
  have h : ((3 / 8 + 8⁻¹ : ℝ≥0) : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    congr 1
    norm_num
  simpa [ENNReal.coe_add, ENNReal.coe_div, ENNReal.coe_inv] using h

/-- The first marginal of `bscQuarterMeasure` is `uniformBoolMeasure`. -/
@[simp, grind =]
theorem fst_bscQuarterMeasure : bscQuarterMeasure.fst = uniformBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.fst_apply (measurableSet_singleton b)]
  have hpre : Prod.fst ⁻¹' {b} = ({(b, false)} ∪ {(b, true)} : Set (Bool × Bool)) := by
    ext ⟨x, y⟩; cases x <;> cases y <;> cases b <;> simp
  rw [hpre, measure_union (by simp) (measurableSet_singleton _), bscQuarterMeasure_singleton,
    bscQuarterMeasure_singleton, uniformBoolMeasure_singleton]
  cases b
  · simp only [↓reduceIte, Bool.false_eq_true, one_div]
    exact three_eighths_add_inv_eight
  · simp only [Bool.true_eq_false, ↓reduceIte, one_div]
    rw [add_comm]
    exact three_eighths_add_inv_eight

/-- The second marginal of `bscQuarterMeasure` is `uniformBoolMeasure`. -/
@[simp, grind =]
theorem snd_bscQuarterMeasure : bscQuarterMeasure.snd = uniformBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.snd_apply (measurableSet_singleton b)]
  have hpre : Prod.snd ⁻¹' {b} = ({(false, b)} ∪ {(true, b)} : Set (Bool × Bool)) := by
    ext ⟨x, y⟩; cases x <;> cases y <;> cases b <;> simp
  rw [hpre, measure_union (by simp) (measurableSet_singleton _), bscQuarterMeasure_singleton,
    bscQuarterMeasure_singleton, uniformBoolMeasure_singleton]
  cases b
  · simp only [↓reduceIte, Bool.true_eq_false, one_div]
    exact three_eighths_add_inv_eight
  · simp only [Bool.false_eq_true, ↓reduceIte, one_div]
    rw [add_comm]
    exact three_eighths_add_inv_eight

/-- Exact mutual information of `bscQuarterMeasure`:
`(3 / 4) * Real.log (3 / 2) + (1 / 4) * Real.log (1 / 2) = (1 / 4) * Real.log (27 / 16)`. -/
@[simp, grind =]
theorem mutualInfo_bscQuarterMeasure :
    mutualInfo bscQuarterMeasure =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) := by
  rw [mutualInfo_def, fst_bscQuarterMeasure, snd_bscQuarterMeasure]
  have hprod : ∀ p : Bool × Bool,
      (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4 : ℝ≥0∞)⁻¹ := by
    rintro ⟨b₁, b₂⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hne : ∀ p : Bool × Bool, (uniformBoolMeasure.prod uniformBoolMeasure) {p} ≠ 0 := by
    intro p; rw [hprod p]; simp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
    bscQuarterMeasure_singleton, hprod, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  norm_num
  ring_nf

/-- Binary Hamming nearest-neighbor decoding metric `exp(-s * 1_{b₁ ≠ b₂})`. -/
noncomputable def hammingNNMetric (s : ℝ) (b₁ b₂ : Bool) : ℝ :=
  Real.exp (-s * if b₁ = b₂ then 0 else 1)

/-- Definitional unfolding of `hammingNNMetric`. -/
theorem hammingNNMetric_def (s : ℝ) :
    hammingNNMetric s = fun b₁ b₂ ↦ Real.exp (-s * if b₁ = b₂ then 0 else 1) := by
  rfl

/-- Pointwise evaluation of `hammingNNMetric`. -/
@[simp, grind =]
theorem hammingNNMetric_apply (s : ℝ) (b₁ b₂ : Bool) :
    hammingNNMetric s b₁ b₂ = Real.exp (-s * if b₁ = b₂ then 0 else 1) := by
  rfl

private lemma bscQuarter_mutualInfo_eq_and_pos :
    (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) =
      (1 / 4 : ℝ) * Real.log (27 / 16) ∧
      0 < (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
  have h_eq : (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) =
      (1 / 4 : ℝ) * Real.log (27 / 16) := by
    have h1 : Real.log ((3 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ)) =
        3 * Real.log (3 / 2) + Real.log (1 / 2) := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [show ((3 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ)) = 27 / 16 by norm_num] at h1
    linarith
  exact ⟨h_eq, by rw [h_eq]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩

/-- **Matched-metric sharpness witness**: on the binary symmetric channel `bscQuarterMeasure`, the
Hamming nearest-neighbor metric `hammingNNMetric` achieves equality
`mismatchedGMINats bscQuarterMeasure hammingNNMetric = (mutualInfo bscQuarterMeasure).toReal > 0`
at scale `s = Real.log 3`. -/
theorem mismatchedGMINats_bscQuarter_hammingNN_eq_mutualInfo :
    0 < mismatchedGMINats bscQuarterMeasure hammingNNMetric ∧
      mismatchedGMINats bscQuarterMeasure hammingNNMetric =
        (mutualInfo bscQuarterMeasure).toReal := by
  have hpos := bscQuarter_mutualInfo_eq_and_pos.2
  have hmi_ne_top : mutualInfo bscQuarterMeasure ≠ ∞ := by
    rw [mutualInfo_bscQuarterMeasure]; exact ENNReal.ofReal_ne_top
  have hmi_pos : 0 < (mutualInfo bscQuarterMeasure).toReal := by
    rw [mutualInfo_bscQuarterMeasure, ENNReal.toReal_ofReal hpos.le]; exact hpos
  have h_upper : mismatchedGMINats bscQuarterMeasure hammingNNMetric ≤
      (mutualInfo bscQuarterMeasure).toReal :=
    mismatchedGMINats_le_mutualInfo bscQuarterMeasure hammingNNMetric
      (fun _ _ ↦ measurable_of_countable _) (fun _ _ _ _ ↦ Real.exp_pos _)
      (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite) hmi_ne_top
  have hbdd : BddAbove (Set.range fun s : Set.Ici (0 : ℝ) ↦
      mismatchedLogRateNats bscQuarterMeasure (hammingNNMetric s.1)) :=
    bddAbove_mismatchedLogRateNats bscQuarterMeasure (Set.Ici 0) hammingNNMetric
      (fun _ _ ↦ measurable_of_countable _) (fun _ _ _ _ ↦ Real.exp_pos _)
      (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite) hmi_ne_top
  have h_eval : mismatchedLogRateNats bscQuarterMeasure (hammingNNMetric (Real.log 3)) =
      (mutualInfo bscQuarterMeasure).toReal := by
    rw [mismatchedLogRateNats_def, integral_fintype Integrable.of_finite]
    have hZ : ∀ b₂ : Bool,
        ∫ x' : Bool, hammingNNMetric (Real.log 3) x' b₂ ∂bscQuarterMeasure.fst = 2 / 3 := by
      intro b₂
      rw [fst_bscQuarterMeasure, integral_fintype Integrable.of_finite]
      cases b₂ <;> simp [Measure.real, uniformBoolMeasure_singleton, hammingNNMetric_apply,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)] <;> norm_num
    simp_rw [hZ]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
      bscQuarterMeasure_singleton, hammingNNMetric_apply, ↓reduceIte, mul_zero, Real.exp_zero,
      Bool.false_eq_true, mul_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Bool.true_eq_false, smul_eq_mul]
    rw [mutualInfo_bscQuarterMeasure, ENNReal.toReal_ofReal hpos.le]
    norm_num
    ring_nf
  have h_lower : (mutualInfo bscQuarterMeasure).toReal ≤
      mismatchedGMINats bscQuarterMeasure hammingNNMetric := by
    rw [← h_eval]
    exact mismatchedLogRateNats_le_gmi bscQuarterMeasure hammingNNMetric hbdd
      (Real.log_nonneg (by norm_num))
  have h_eq : mismatchedGMINats bscQuarterMeasure hammingNNMetric =
      (mutualInfo bscQuarterMeasure).toReal := le_antisymm h_upper h_lower
  exact ⟨h_eq.symm ▸ hmi_pos, h_eq⟩

private lemma diagBool_hamming_rate (s : ℝ) :
    mismatchedLogRateNats diagonalBoolMeasure (hammingNNMetric s) =
      Real.log (2 / (1 + Real.exp (-s))) := by
  rw [mismatchedLogRateNats_def, integral_fintype Integrable.of_finite]
  have hZ : ∀ b₂ : Bool,
      ∫ x' : Bool, hammingNNMetric s x' b₂ ∂diagonalBoolMeasure.fst = (1 + Real.exp (-s)) / 2 := by
    intro b₂
    rw [fst_diagonalBoolMeasure, integral_fintype Integrable.of_finite]
    cases b₂ <;> simp [Measure.real, uniformBoolMeasure_singleton,
      hammingNNMetric_apply] <;> ring
  simp_rw [hZ, Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
    diagonalBoolMeasure_singleton, hammingNNMetric_apply]
  have hpos : 0 < 1 + Real.exp (-s) := by positivity
  simp only [↓reduceIte, mul_zero, Real.exp_zero, Bool.false_eq_true, Bool.true_eq_false,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, ENNReal.toReal_zero, zero_mul,
    add_zero, zero_add]
  rw [show (2 : ℝ)⁻¹ * Real.log (1 / ((1 + Real.exp (-s)) / 2)) +
      (2 : ℝ)⁻¹ * Real.log (1 / ((1 + Real.exp (-s)) / 2)) =
      Real.log (1 / ((1 + Real.exp (-s)) / 2)) by ring]
  congr 1
  field_simp [hpos.ne']

/-- **Strictly mismatched positive-rate witness**: on `diagonalBoolMeasure`, the clipped Hamming
metric `s ↦ hammingNNMetric (min s (Real.log 2))` yields strictly positive GMI `Real.log (4 / 3)`
that is strictly below `mutualInfo diagonalBoolMeasure = Real.log 2`. -/
theorem exists_strict_mismatchedGMI_lt_mutualInfo :
    ∃ (ρ : Measure (Bool × Bool)) (q : ℝ → Bool → Bool → ℝ),
      IsProbabilityMeasure ρ ∧
      (∀ s, 0 ≤ s → Measurable (Function.uncurry (q s))) ∧
      (∀ s, 0 ≤ s → ∀ a b, 0 < q s a b) ∧
      mutualInfo ρ ≠ ∞ ∧
      0 < mismatchedGMINats ρ q ∧
      mismatchedGMINats ρ q < (mutualInfo ρ).toReal := by
  let q : ℝ → Bool → Bool → ℝ := fun s b₁ b₂ ↦ hammingNNMetric (min s (Real.log 2)) b₁ b₂
  refine ⟨diagonalBoolMeasure, q, inferInstance, (fun _ _ ↦ measurable_of_countable _),
    (fun _ _ _ _ ↦ Real.exp_pos _),
    (by rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top), ?_, ?_⟩
  · have hbdd : BddAbove (Set.range fun s : Set.Ici (0 : ℝ) ↦
        mismatchedLogRateNats diagonalBoolMeasure (q s.1)) :=
      bddAbove_mismatchedLogRateNats diagonalBoolMeasure (Set.Ici 0) q
        (fun _ _ ↦ measurable_of_countable _) (fun _ _ _ _ ↦ Real.exp_pos _)
        (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
        (by rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top)
    have h_at : mismatchedLogRateNats diagonalBoolMeasure (q (Real.log 2)) =
        Real.log (4 / 3) := by
      change mismatchedLogRateNats diagonalBoolMeasure
        (hammingNNMetric (min (Real.log 2) (Real.log 2))) = Real.log (4 / 3)
      rw [min_self, diagBool_hamming_rate, Real.exp_neg, Real.exp_log zero_lt_two]
      norm_num
    refine lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)) ?_
    rw [← h_at]
    exact mismatchedLogRateNats_le_gmi diagonalBoolMeasure q hbdd (Real.log_nonneg one_le_two)
  · have h_le : mismatchedGMINats diagonalBoolMeasure q ≤ Real.log (4 / 3) := by
      refine ciSup_le fun ⟨s, _⟩ ↦ ?_
      change mismatchedLogRateNats diagonalBoolMeasure
        (hammingNNMetric (min s (Real.log 2))) ≤ Real.log (4 / 3)
      rw [diagBool_hamming_rate]
      have hexp : (2 : ℝ)⁻¹ ≤ Real.exp (-min s (Real.log 2)) := by
        calc (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log zero_lt_two]
          _ ≤ Real.exp (-min s (Real.log 2)) := Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
      refine Real.log_le_log (by positivity) ?_
      calc 2 / (1 + Real.exp (-min s (Real.log 2))) ≤ 2 / (3 / 2) :=
          div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith)
        _ = 4 / 3 := by norm_num
    rw [mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    exact lt_of_le_of_lt h_le (Real.log_lt_log (by norm_num) (by norm_num))

/-- Uniform BPSK joint probability measure on `Bool × ℂ`, sending `false ↦ -1` and `true ↦ 1`. -/
noncomputable def bpskChannelMeasure : Measure (Bool × ℂ) :=
  uniformBoolMeasure.map fun b ↦ (b, if b then (1 : ℂ) else -1)

/-- Definitional unfolding of `bpskChannelMeasure`. -/
theorem bpskChannelMeasure_def :
    bpskChannelMeasure = uniformBoolMeasure.map fun b ↦ (b, if b then (1 : ℂ) else -1) := by
  rfl

/-- `bpskChannelMeasure` is a probability measure on `Bool × ℂ`. -/
instance instIsProbabilityMeasureBpskChannelMeasure :
    IsProbabilityMeasure bpskChannelMeasure := by
  rw [bpskChannelMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- The first marginal of `bpskChannelMeasure` is the uniform distribution on `Bool`. -/
@[simp, grind =]
theorem fst_bpskChannelMeasure :
    bpskChannelMeasure.fst = (PMF.uniformFintype Bool).toMeasure := by
  have hunif : uniformBoolMeasure = (PMF.uniformFintype Bool).toMeasure := by
    refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
    rw [uniformBoolMeasure_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply]
    simp
  rw [← hunif, bpskChannelMeasure_def, Measure.fst, Measure.map_map measurable_fst
    (measurable_of_countable _)]
  exact Measure.map_id

/-- Mutual information of `bpskChannelMeasure` equals `ENNReal.ofReal (Real.log 2)` (1 bit). -/
@[simp, grind =]
theorem mutualInfo_bpskChannelMeasure :
    mutualInfo bpskChannelMeasure = ENNReal.ofReal (Real.log 2) := by
  let f : Bool → ℂ := fun b ↦ if b then 1 else -1
  let g : ℂ → Bool := fun z ↦ if 0 < z.re then true else false
  have hf_meas : Measurable f := measurable_of_countable f
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const Complex.continuous_re.measurable)
      measurable_const measurable_const
  have h_fwd : diagonalBoolMeasure.map (Prod.map id f) = bpskChannelMeasure := by
    rw [diagonalBoolMeasure_def, bpskChannelMeasure_def, Measure.map_map (by fun_prop)
      (by fun_prop)]
    rfl
  have h_bwd : bpskChannelMeasure.map (Prod.map id g) = diagonalBoolMeasure := by
    rw [bpskChannelMeasure_def, diagonalBoolMeasure_def, Measure.map_map (by fun_prop)
      (measurable_of_countable _)]
    congr 1
    funext b
    dsimp [Prod.map, Function.comp]
    cases b <;> norm_num [g]
  refine le_antisymm ?_ ?_
  · rw [← h_fwd, ← mutualInfo_diagonalBoolMeasure]
    exact mutualInfo_map_prodMap_le diagonalBoolMeasure measurable_id hf_meas
  · rw [← mutualInfo_diagonalBoolMeasure, ← h_bwd]
    exact mutualInfo_map_prodMap_le bpskChannelMeasure measurable_id hg_meas

private lemma integral_bpskChannelMeasure (F : Bool × ℂ → ℝ) (hF : Measurable F) :
    ∫ p : Bool × ℂ, F p ∂bpskChannelMeasure =
      (2 : ℝ)⁻¹ * F (false, -1) + (2 : ℝ)⁻¹ * F (true, 1) := by
  rw [bpskChannelMeasure_def, integral_map (measurable_of_countable _).aemeasurable
    hF.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  simp [Measure.real, uniformBoolMeasure_singleton, add_comm]

/-- **Gaussian nearest-neighbor BPSK witness**: under `bpskChannelMeasure` on `Bool × ℂ`, the
matched BPSK constellation achieves
`mismatchedGMIBits = 1 = (mutualInfo bpskChannelMeasure).toReal / log 2`,
while the sign-flipped BPSK constellation yields `mismatchedGMIBits = 0 < 1`. -/
theorem bpsk_gaussianNN_matched_and_mismatched_witness :
    let xMatched : Bool → ℂ := fun b ↦ if b then 1 else -1
    let xFlipped : Bool → ℂ := fun b ↦ if b then -1 else 1
    Integrable (fun p : Bool × ℂ ↦ ‖p.2‖ ^ 2) bpskChannelMeasure ∧
      mismatchedGMIBits bpskChannelMeasure (gaussianNNMetric 1 xMatched) = 1 ∧
      mismatchedGMIBits bpskChannelMeasure (gaussianNNMetric 1 xFlipped) = 0 ∧
      mismatchedGMIBits bpskChannelMeasure (gaussianNNMetric 1 xFlipped) <
        (mutualInfo bpskChannelMeasure).toReal / Real.log 2 := by
  intro xMatched xFlipped
  have h_int_y2 : Integrable (fun p : Bool × ℂ ↦ ‖p.2‖ ^ 2) bpskChannelMeasure := by
    have hm : Measurable (fun b : Bool ↦ (b, if b then (1 : ℂ) else -1)) :=
      measurable_of_countable _
    have hf : AEStronglyMeasurable (fun p : Bool × ℂ ↦ ‖p.2‖ ^ 2)
        (uniformBoolMeasure.map fun b : Bool ↦ (b, if b then (1 : ℂ) else -1)) :=
      ((continuous_norm.pow 2).comp continuous_snd).measurable.aestronglyMeasurable
    rw [bpskChannelMeasure_def, integrable_map_measure hf hm.aemeasurable]
    exact Integrable.of_finite
  have hmi_ne_top : mutualInfo bpskChannelMeasure ≠ ∞ := by
    rw [mutualInfo_bpskChannelMeasure]; exact ENNReal.ofReal_ne_top
  have hmi_toReal : (mutualInfo bpskChannelMeasure).toReal = Real.log 2 := by
    rw [mutualInfo_bpskChannelMeasure, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_rate_matched : ∀ s : ℝ,
      mismatchedLogRateNats bpskChannelMeasure (gaussianNNMetric 1 xMatched s) =
        Real.log (2 / (1 + Real.exp (-4 * s))) := by
    intro s
    rw [mismatchedLogRateNats_gaussianNN_eq fst_bpskChannelMeasure]
    rw [integral_bpskChannelMeasure _ (by
      have hm := measurable_gaussianNNMetric (1 : ℂ) xMatched s
      have hZ : Measurable fun y : ℂ ↦
          (Fintype.card Bool : ℝ)⁻¹ * ∑ j : Bool, gaussianNNMetric 1 xMatched s j y :=
        measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          hm.comp (measurable_const.prodMk measurable_id))
      exact Real.measurable_log.comp (hm.div (hZ.comp measurable_snd)))]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, xMatched]
    norm_num [Complex.normSq_apply]
    have hpos : 0 < 1 + Real.exp (-(4 * s)) := by positivity
    have hexp : -(s * 4) = -(4 * s) := by ring
    simp_rw [hexp, add_comm (Real.exp (-(4 * s))) 1]
    rw [show (1 / 2 : ℝ) * Real.log ((1 + Real.exp (-(4 * s)))⁻¹ * 2) +
        (1 / 2 : ℝ) * Real.log ((1 + Real.exp (-(4 * s)))⁻¹ * 2) =
        Real.log ((1 + Real.exp (-(4 * s)))⁻¹ * 2) by ring]
    congr 1
    field_simp [hpos.ne']
  have h_rate_flipped : ∀ s : ℝ,
      mismatchedLogRateNats bpskChannelMeasure (gaussianNNMetric 1 xFlipped s) =
        Real.log (2 * Real.exp (-4 * s) / (1 + Real.exp (-4 * s))) := by
    intro s
    rw [mismatchedLogRateNats_gaussianNN_eq fst_bpskChannelMeasure]
    rw [integral_bpskChannelMeasure _ (by
      have hm := measurable_gaussianNNMetric (1 : ℂ) xFlipped s
      have hZ : Measurable fun y : ℂ ↦
          (Fintype.card Bool : ℝ)⁻¹ * ∑ j : Bool, gaussianNNMetric 1 xFlipped s j y :=
        measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          hm.comp (measurable_const.prodMk measurable_id))
      exact Real.measurable_log.comp (hm.div (hZ.comp measurable_snd)))]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, xFlipped]
    norm_num [Complex.normSq_apply]
    have hpos : 0 < 1 + Real.exp (-(4 * s)) := by positivity
    have hexp : -(s * 4) = -(4 * s) := by ring
    simp_rw [hexp, add_comm (Real.exp (-(4 * s))) 1]
    rw [show (1 / 2 : ℝ) *
          Real.log (Real.exp (-(4 * s)) / (1 / 2 * (1 + Real.exp (-(4 * s))))) +
        (1 / 2 : ℝ) *
          Real.log (Real.exp (-(4 * s)) / (1 / 2 * (1 + Real.exp (-(4 * s))))) =
        Real.log (Real.exp (-(4 * s)) / (1 / 2 * (1 + Real.exp (-(4 * s))))) by ring]
    congr 1
    field_simp [hpos.ne']
  have h_matched_nats :
      mismatchedGMINats bpskChannelMeasure (gaussianNNMetric 1 xMatched) = Real.log 2 := by
    have h_upper : mismatchedGMINats bpskChannelMeasure (gaussianNNMetric 1 xMatched) ≤
        Real.log 2 := by
      have h := mismatchedGMINats_gaussianNN_le_mutualInfo bpskChannelMeasure
        fst_bpskChannelMeasure 1 xMatched h_int_y2 hmi_ne_top
      rwa [hmi_toReal] at h
    have hbdd : BddAbove (Set.range fun s : Set.Ici (0 : ℝ) ↦
        mismatchedLogRateNats bpskChannelMeasure (gaussianNNMetric 1 xMatched s.1)) :=
      bddAbove_mismatchedLogRateNats bpskChannelMeasure (Set.Ici 0) (gaussianNNMetric 1 xMatched)
        (fun s _ ↦ measurable_gaussianNNMetric 1 xMatched s)
        (fun s _ i y ↦ gaussianNNMetric_pos 1 xMatched s i y)
        (fun s _ y ↦ integrable_gaussianNNMetric_fst _ 1 xMatched s y)
        (fun s _ ↦ integrable_log_gaussianNNMetric bpskChannelMeasure fst_bpskChannelMeasure
          1 xMatched s h_int_y2)
        hmi_ne_top
    refine le_antisymm h_upper (le_of_forall_lt fun G hG ↦ ?_)
    have hexp_lt : Real.exp G < 2 := by
      simpa [Real.exp_log zero_lt_two] using Real.exp_lt_exp.mpr hG
    have hdiff_pos : 0 < (2 - Real.exp G) / Real.exp G :=
      div_pos (sub_pos.mpr hexp_lt) (Real.exp_pos G)
    let s₀ : ℝ := max 0 ((-Real.log ((2 - Real.exp G) / Real.exp G) + 1) / 4)
    have hs₀ : 0 ≤ s₀ := le_max_left _ _
    have hs₀_bound : -Real.log ((2 - Real.exp G) / Real.exp G) < 4 * s₀ := by
      have h1 : (-Real.log ((2 - Real.exp G) / Real.exp G) + 1) / 4 ≤ s₀ := le_max_right _ _
      linarith
    have hexp_s₀ : Real.exp (-4 * s₀) < (2 - Real.exp G) / Real.exp G := by
      rw [← Real.exp_log hdiff_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hfrac : Real.exp G < 2 / (1 + Real.exp (-4 * s₀)) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : Real.exp G * Real.exp (-4 * s₀) < 2 - Real.exp G := by
        calc Real.exp G * Real.exp (-4 * s₀)
            < Real.exp G * ((2 - Real.exp G) / Real.exp G) :=
              mul_lt_mul_of_pos_left hexp_s₀ (Real.exp_pos G)
          _ = 2 - Real.exp G := by field_simp [(Real.exp_pos G).ne']
      linarith
    have hG_lt : G < mismatchedLogRateNats bpskChannelMeasure (gaussianNNMetric 1 xMatched s₀) := by
      rw [h_rate_matched s₀, ← Real.log_exp G]
      exact Real.log_lt_log (Real.exp_pos G) hfrac
    exact lt_of_lt_of_le hG_lt
      (mismatchedLogRateNats_le_gmi bpskChannelMeasure (gaussianNNMetric 1 xMatched) hbdd hs₀)
  have h_flipped_nats :
      mismatchedGMINats bpskChannelMeasure (gaussianNNMetric 1 xFlipped) = 0 := by
    have hbdd : BddAbove (Set.range fun s : Set.Ici (0 : ℝ) ↦
        mismatchedLogRateNats bpskChannelMeasure (gaussianNNMetric 1 xFlipped s.1)) :=
      bddAbove_mismatchedLogRateNats bpskChannelMeasure (Set.Ici 0) (gaussianNNMetric 1 xFlipped)
        (fun s _ ↦ measurable_gaussianNNMetric 1 xFlipped s)
        (fun s _ i y ↦ gaussianNNMetric_pos 1 xFlipped s i y)
        (fun s _ y ↦ integrable_gaussianNNMetric_fst _ 1 xFlipped s y)
        (fun s _ ↦ integrable_log_gaussianNNMetric bpskChannelMeasure fst_bpskChannelMeasure
          1 xFlipped s h_int_y2)
        hmi_ne_top
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
      have hs0 : 0 ≤ s := hs
      rw [h_rate_flipped s]
      refine Real.log_nonpos (by positivity) ?_
      rw [div_le_one (by positivity)]
      have hexp_le : Real.exp (-4 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · have h0 : mismatchedLogRateNats bpskChannelMeasure (gaussianNNMetric 1 xFlipped 0) = 0 := by
        rw [h_rate_flipped 0]; norm_num
      rw [← h0]
      exact mismatchedLogRateNats_le_gmi
        bpskChannelMeasure (gaussianNNMetric 1 xFlipped) hbdd le_rfl
  refine ⟨h_int_y2, ?_, ?_, ?_⟩
  · rw [mismatchedGMIBits_def, h_matched_nats, div_self hlog2_pos.ne']
  · rw [mismatchedGMIBits_def, h_flipped_nats, zero_div]
  · rw [mismatchedGMIBits_def, h_flipped_nats, zero_div, hmi_toReal, div_self hlog2_pos.ne']
    exact zero_lt_one

end Witnesses

end InformationTheory
