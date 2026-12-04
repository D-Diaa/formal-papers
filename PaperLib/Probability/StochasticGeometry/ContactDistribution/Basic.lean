module

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import PaperLib.Probability.StochasticGeometry.PalmCalculus
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Spherical Contact Distributions, Empty-Space $J$-Functions, and Diffuse Poisson Simplicity

This module defines the spherical contact distribution function and the Van Lieshout–Baddeley
empty-space $J$-function for random measures on pseudometric spaces, proves monotonicity,
distributional invariance, and right-continuity of closed-ball void probabilities and spherical
contact distributions, establishes the Euclidean Weibull contact law and the constant-$1$
empty-space $J$-function for Poisson random measures, and proves almost-sure simplicity of
diffuse-intensity Poisson random measures.

## Main declarations

- `MeasureTheory.Measure.sphericalContact`, `MeasureTheory.Measure.emptySpaceJ`: spherical contact
  distribution `P {ω | N ω (Metric.closedBall x r) ≠ 0}` and real-valued empty-space $J$-function.
- `ProbabilityTheory.IdentDistrib.sphericalContact_eq`,
  `ProbabilityTheory.IdentDistrib.emptySpaceJ_eq`: invariance of spherical contact distributions
  and empty-space $J$-functions under equality in distribution.
- `MeasureTheory.Measure.continuousWithinAt_voidProb_closedBall_Ici`,
  `MeasureTheory.Measure.tendsto_voidProb_closedBall_nhdsGT`,
  `MeasureTheory.Measure.continuousWithinAt_sphericalContact_Ici`,
  `MeasureTheory.Measure.continuousWithinAt_sphericalContact_Ici_of_isLocallyFiniteMeasure`:
  right-continuity of closed-ball void probabilities and spherical contact distributions.
- `TauCeti.Probability.IsPoissonRandomMeasure.sphericalContact_smul_volume`,
  `TauCeti.Probability.IsPoissonRandomMeasure.toReal_sphericalContact_smul_volume`,
  `TauCeti.Probability.IsPoissonRandomMeasure.emptySpaceJ_const_map`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_apply_singleton_le_one`: Euclidean Weibull contact
  law, constant-$1$ Poisson $J$-function, and almost-sure simplicity under diffuse intensity.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Spherical contact distribution and empty-space $J$-function -/

namespace MeasureTheory.Measure

section ContactAndJ

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]
  {P : Measure Ω} {N M : Ω → Measure X}

/-- The spherical contact distribution function of a random measure `N` at reference point `x` and
radius `r`, defined as `P {ω | N ω (Metric.closedBall x r) ≠ 0}`. -/
def sphericalContact (P : Measure Ω) (N : Ω → Measure X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  P {ω | N ω (Metric.closedBall x r) ≠ 0}

/-- Defining equation for `MeasureTheory.Measure.sphericalContact`. -/
theorem sphericalContact_def (P : Measure Ω) (N : Ω → Measure X) (x : X) (r : ℝ) :
    P.sphericalContact N x r = P {ω | N ω (Metric.closedBall x r) ≠ 0} := (rfl)

/-- The spherical contact distribution under the zero sample-space measure vanishes identically. -/
@[simp, grind =]
theorem sphericalContact_zero_measure (N : Ω → Measure X) (x : X) (r : ℝ) :
    (0 : Measure Ω).sphericalContact N x r = 0 := by simp [sphericalContact_def]

/-- The spherical contact distribution of the identically zero random measure vanishes
identically. -/
@[simp, grind =]
theorem sphericalContact_zero_fun (P : Measure Ω) (x : X) (r : ℝ) :
    P.sphericalContact (fun _ ↦ (0 : Measure X)) x r = 0 := by simp [sphericalContact_def]

/-- For negative radii `r < 0`, the closed ball is empty so `sphericalContact` vanishes. -/
theorem sphericalContact_of_lt_zero (P : Measure Ω) (N : Ω → Measure X) (x : X)
    {r : ℝ} (hr : r < 0) : P.sphericalContact N x r = 0 := by
  simp [sphericalContact_def, Metric.closedBall_eq_empty.mpr hr]

/-- The spherical contact distribution at any center `x` is nondecreasing in the radius `r`. -/
theorem sphericalContact_mono (P : Measure Ω) (N : Ω → Measure X) (x : X) :
    Monotone (P.sphericalContact N x) := fun _ _ hr ↦
  measure_mono fun _ hω h0 ↦ hω (measure_mono_null (Metric.closedBall_subset_closedBall hr) h0)

/-- Almost-surely equal random measures have identical spherical contact distributions. -/
theorem sphericalContact_congr_ae (hNM : N =ᵐ[P] M) (x : X) (r : ℝ) :
    P.sphericalContact N x r = P.sphericalContact M x r :=
  measure_congr (hNM.mono fun _ hω ↦ by simp [hω])

/-- Under a probability measure `P`, the spherical contact distribution never exceeds `1`. -/
theorem sphericalContact_le_one [IsProbabilityMeasure P] (N : Ω → Measure X) (x : X) (r : ℝ) :
    P.sphericalContact N x r ≤ 1 := prob_le_one

/-- On a space with measurable open sets and a probability space `(Ω, P)`, the spherical contact
distribution of a measurable `N` equals `1 - P.voidProb N (Metric.closedBall x r)`. -/
theorem sphericalContact_eq_one_sub_voidProb [OpensMeasurableSpace X] [IsProbabilityMeasure P]
    (hN : Measurable N) (x : X) (r : ℝ) :
    P.sphericalContact N x r = 1 - P.voidProb N (Metric.closedBall x r) := by
  have hm : MeasurableSet {ω | N ω (Metric.closedBall x r) = 0} :=
    (measurableSet_singleton 0).preimage ((measurable_coe measurableSet_closedBall).comp hN)
  have hcompl : {ω | N ω (Metric.closedBall x r) ≠ 0} = {ω | N ω (Metric.closedBall x r) = 0}ᶜ := by
    ext; simp
  rw [sphericalContact_def, hcompl, prob_compl_eq_one_sub hm, voidProb_def]

/-- The Van Lieshout–Baddeley empty-space $J$-function comparing the reduced Palm void probability
of `Metric.closedBall x r` under `κ x` to the unconditional void probability under `P`. When
`P.voidProb N (Metric.closedBall x r) = 0` or `∞`, real division defaults to `0`; all theorems
evaluating or comparing `emptySpaceJ` assume `[IsProbabilityMeasure P]` and
`P.voidProb N (Metric.closedBall x r) ≠ 0`. -/
def emptySpaceJ (P : Measure Ω) (N : Ω → Measure X) (κ : Kernel X (Measure X))
    (x : X) (r : ℝ) : ℝ :=
  ((κ x).voidProb id (Metric.closedBall x r)).toReal /
    (P.voidProb N (Metric.closedBall x r)).toReal

/-- Defining equation for `MeasureTheory.Measure.emptySpaceJ`. -/
theorem emptySpaceJ_def (P : Measure Ω) (N : Ω → Measure X) (κ : Kernel X (Measure X))
    (x : X) (r : ℝ) :
    P.emptySpaceJ N κ x r = ((κ x).voidProb id (Metric.closedBall x r)).toReal /
      (P.voidProb N (Metric.closedBall x r)).toReal := (rfl)

/-- The empty-space $J$-function takes nonnegative real values. -/
theorem emptySpaceJ_nonneg (P : Measure Ω) (N : Ω → Measure X) (κ : Kernel X (Measure X))
    (x : X) (r : ℝ) : 0 ≤ P.emptySpaceJ N κ x r :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For negative radii `r < 0`, both void probabilities equal `1`, so `emptySpaceJ = 1`. -/
theorem emptySpaceJ_of_lt_zero [IsProbabilityMeasure P] (N : Ω → Measure X)
    (κ : Kernel X (Measure X)) [IsMarkovKernel κ] (x : X) {r : ℝ} (hr : r < 0) :
    P.emptySpaceJ N κ x r = 1 := by
  simp [emptySpaceJ_def, Metric.closedBall_eq_empty.mpr hr]

end ContactAndJ

end MeasureTheory.Measure

namespace ProbabilityTheory

section IdentDistribContact

variable {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Measure Ω} {Q : Measure Ω'} {N : Ω → Measure X} {M : Ω' → Measure X}

/-- Equally distributed random measures have identical spherical contact distributions. -/
theorem IdentDistrib.sphericalContact_eq (h : IdentDistrib N M P Q) (x : X) (r : ℝ) :
    P.sphericalContact N x r = Q.sphericalContact M x r := by
  rw [Measure.sphericalContact_def, Measure.sphericalContact_def]
  exact (h.comp (Measure.measurable_coe measurableSet_closedBall)).measure_mem_eq
    (measurableSet_singleton (0 : ℝ≥0∞)).compl

/-- Equally distributed random measures have identical empty-space $J$-functions. -/
theorem IdentDistrib.emptySpaceJ_eq (h : IdentDistrib N M P Q) (κ : Kernel X (Measure X))
    (x : X) (r : ℝ) : P.emptySpaceJ N κ x r = Q.emptySpaceJ M κ x r := by
  rw [Measure.emptySpaceJ_def, Measure.emptySpaceJ_def, h.voidProb_eq measurableSet_closedBall]

end IdentDistribContact

end ProbabilityTheory

/-! ### Right-continuity of closed-ball void probabilities and spherical contact distributions -/

namespace MeasureTheory.Measure

private lemma iInter_closedBall_add_one_div {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    (⋂ n : ℕ, Metric.closedBall x (r + 1 / ((n : ℝ) + 1))) = Metric.closedBall x r := by
  refine Subset.antisymm (fun y hy ↦ ?_) (subset_iInter fun n ↦
    Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (by positivity)))
  rw [Metric.mem_closedBall]
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  linarith [Metric.mem_closedBall.mp (mem_iInter.mp hy n)]

section RightContinuity

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure X}

/-- Right-continuity on `Ici r` of `s ↦ P.voidProb N (Metric.closedBall x s)` for any almost
surely integer-valued random measure `N` assigning finite mass to bounded closed balls around `x`.
-/
theorem continuousWithinAt_voidProb_closedBall_Ici {x : X}
    (hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued)
    (hfin : ∀ R ≥ 0, ∀ᵐ ω ∂P, N ω (Metric.closedBall x R) < ∞) (r : ℝ) :
    ContinuousWithinAt (fun s ↦ P.voidProb N (Metric.closedBall x s)) (Ici r) r := by
  by_cases hr : r < 0
  · refine (continuousWithinAt_const (b := (1 : ℝ≥0∞))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with s hs
      simp [Metric.closedBall_eq_empty.mpr hs]
    · simp [Metric.closedBall_eq_empty.mpr hr]
  · push Not at hr
    let sSeq : ℕ → ℝ := fun n ↦ r + 1 / ((n : ℝ) + 1)
    have hs_anti : Antitone sSeq := fun m n hmn ↦
      add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hmn) 1)) r
    have hs_le_one (n : ℕ) : sSeq n ≤ r + 1 := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      dsimp [sSeq]; linarith
    have hae_eq : ({ω | N ω (Metric.closedBall x r) = 0} : Set Ω) =ᵐ[P]
        ⋃ n : ℕ, {ω | N ω (Metric.closedBall x (sSeq n)) = 0} := by
      filter_upwards [hint, hfin (r + 1) (by positivity)] with ω hω_int hω_fin
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun h0 ↦ ?_, fun ⟨_, hn⟩ ↦ measure_mono_null
        (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (by positivity))) hn⟩
      have hball_anti : Antitone fun n : ℕ ↦ Metric.closedBall x (sSeq n) :=
        fun _ _ hmn ↦ Metric.closedBall_subset_closedBall (hs_anti hmn)
      have hfin0 : ∃ n, N ω (Metric.closedBall x (sSeq n)) ≠ ∞ :=
        ⟨0, ((measure_mono (Metric.closedBall_subset_closedBall (hs_le_one 0))).trans_lt
          hω_fin).ne⟩
      have hiInf : (⨅ n : ℕ, N ω (Metric.closedBall x (sSeq n))) = 0 := by
        rw [← hball_anti.measure_iInter (fun _ ↦ measurableSet_closedBall.nullMeasurableSet) hfin0,
          iInter_closedBall_add_one_div, h0]
      by_contra! hall
      have hge1 : (1 : ℝ≥0∞) ≤ ⨅ n : ℕ, N ω (Metric.closedBall x (sSeq n)) :=
        le_iInf fun n ↦ hω_int.one_le_apply (hall n)
      exact absurd (hiInf ▸ hge1) (by norm_num)
    have hE_mono : Monotone fun n : ℕ ↦ ({ω | N ω (Metric.closedBall x (sSeq n)) = 0} : Set Ω) :=
      fun _ _ hmn _ hω ↦ measure_mono_null (Metric.closedBall_subset_closedBall (hs_anti hmn)) hω
    have hiSup : (⨆ n : ℕ, P.voidProb N (Metric.closedBall x (sSeq n))) =
        P.voidProb N (Metric.closedBall x r) := by
      simp_rw [voidProb_def]; rw [← hE_mono.measure_iUnion, measure_congr hae_eq]
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hiSup ▸ ha)
      filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right r (by positivity) : r < sSeq n)] with s hs
      exact hn.trans_le (P.voidProb_antitone N (Metric.closedBall_subset_closedBall hs.2.le))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : r ≤ s)
      exact (P.voidProb_antitone N (Metric.closedBall_subset_closedBall hs)).trans_lt hb

/-- Right-hand limit `s ↓ r` of closed-ball void probabilities for an almost surely
integer-valued random measure finite on bounded closed balls around `x`. -/
theorem tendsto_voidProb_closedBall_nhdsGT {x : X}
    (hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued)
    (hfin : ∀ R ≥ 0, ∀ᵐ ω ∂P, N ω (Metric.closedBall x R) < ∞) (r : ℝ) :
    Tendsto (fun s ↦ P.voidProb N (Metric.closedBall x s)) (𝓝[>] r)
      (𝓝 (P.voidProb N (Metric.closedBall x r))) :=
  (P.continuousWithinAt_voidProb_closedBall_Ici hint hfin r).tendsto.mono_left
    (nhdsWithin_mono r Ioi_subset_Ici_self)

/-- Right-continuity everywhere on `ℝ` of `P.sphericalContact N x` for any measurable, almost
surely integer-valued random measure finite on bounded closed balls around `x`. -/
theorem continuousWithinAt_sphericalContact_Ici {x : X} (hN : Measurable N)
    (hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued)
    (hfin : ∀ R ≥ 0, ∀ᵐ ω ∂P, N ω (Metric.closedBall x R) < ∞) (r : ℝ) :
    ContinuousWithinAt (P.sphericalContact N x) (Ici r) r := by
  have heq : P.sphericalContact N x = fun s ↦ 1 - P.voidProb N (Metric.closedBall x s) :=
    funext (P.sphericalContact_eq_one_sub_voidProb hN x)
  rw [heq]
  exact (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.comp_continuousWithinAt
    (P.continuousWithinAt_voidProb_closedBall_Ici hint hfin r)

/-- On a proper pseudometric space, closed-ball void probabilities are right-continuous whenever
`N` is almost surely locally finite and integer-valued. -/
theorem tendsto_voidProb_closedBall_nhdsGT_of_isLocallyFiniteMeasure [ProperSpace X]
    (hlf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω)) (hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued)
    (x : X) (r : ℝ) :
    Tendsto (fun s ↦ P.voidProb N (Metric.closedBall x s)) (𝓝[>] r)
      (𝓝 (P.voidProb N (Metric.closedBall x r))) :=
  P.tendsto_voidProb_closedBall_nhdsGT hint
    (fun R _ ↦ hlf.mono fun _ hω ↦ let := hω; (isCompact_closedBall x R).measure_lt_top) r

/-- On a proper pseudometric space, `P.sphericalContact N x` is right-continuous everywhere on `ℝ`
whenever `N` is measurable and almost surely locally finite and integer-valued. -/
theorem continuousWithinAt_sphericalContact_Ici_of_isLocallyFiniteMeasure [ProperSpace X]
    (hN : Measurable N) (hlf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω))
    (hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued) (x : X) (r : ℝ) :
    ContinuousWithinAt (P.sphericalContact N x) (Ici r) r :=
  P.continuousWithinAt_sphericalContact_Ici hN hint
    (fun R _ ↦ hlf.mono fun _ hω ↦ let := hω; (isCompact_closedBall x R).measure_lt_top) r

end RightContinuity

end MeasureTheory.Measure

/-! ### Weibull contact law, constant-$1$ Poisson $J$-function, and diffuse simplicity -/

namespace TauCeti.Probability

section WeibullContact

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Euclidean Weibull contact law (`ℝ≥0∞` form).** For a homogeneous Poisson random measure on a
finite-dimensional real inner product space `E` with intensity `rate • volume` and any `0 ≤ r`,
`P.sphericalContact N x r = 1 - exp(-rate * vol(closedBall 0 1) * r ^ finrank ℝ E)`. -/
theorem IsPoissonRandomMeasure.sphericalContact_smul_volume
    {P : Measure Ω} {N : Ω → Measure E} {rate : ℝ≥0}
    (h : IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • (volume : Measure E)))
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    P.sphericalContact N x r =
      1 - (ENNReal.expNeg ((rate : ℝ≥0∞) * volume (Metric.closedBall (0 : E) 1) *
        ENNReal.ofReal r ^ Module.finrank ℝ E) : ℝ≥0∞) := by
  let := h.isProbabilityMeasure
  rw [P.sphericalContact_eq_one_sub_voidProb h.measurable x r,
    h.voidProb_eq measurableSet_closedBall, smul_apply, smul_eq_mul,
    Measure.addHaar_closedBall' volume x hr, ENNReal.ofReal_pow hr]
  congr 2; rw [mul_comm (ENNReal.ofReal r ^ Module.finrank ℝ E), mul_assoc]

/-- **Euclidean Weibull contact law (real-valued form).** For a homogeneous Poisson random measure
on a finite-dimensional real inner product space `E` with intensity `rate • volume` and any
`0 ≤ r`, `(P.sphericalContact N x r).toReal = 1 - exp(-rate * vol_ℝ(closedBall 0 1) * r ^ d)`. -/
theorem IsPoissonRandomMeasure.toReal_sphericalContact_smul_volume
    {P : Measure Ω} {N : Ω → Measure E} {rate : ℝ≥0}
    (h : IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • (volume : Measure E)))
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (P.sphericalContact N x r).toReal =
      1 - Real.exp (-(rate : ℝ) * volume.real (Metric.closedBall (0 : E) 1) *
        r ^ Module.finrank ℝ E) := by
  rw [h.sphericalContact_smul_volume x hr]
  set v : ℝ≥0 := (volume (Metric.closedBall (0 : E) 1)).toNNReal
  have hv : volume (Metric.closedBall (0 : E) 1) = (v : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal measure_closedBall_lt_top.ne).symm
  let c : ℝ≥0 := rate * v * Real.toNNReal r ^ Module.finrank ℝ E
  have harg : (rate : ℝ≥0∞) * volume (Metric.closedBall (0 : E) 1) *
      ENNReal.ofReal r ^ Module.finrank ℝ E = (c : ℝ≥0∞) := by rw [hv]; rfl
  have hc_real : -(c : ℝ) =
      -(rate : ℝ) * volume.real (Metric.closedBall (0 : E) 1) * r ^ Module.finrank ℝ E := by
    change -((rate : ℝ) * volume.real (Metric.closedBall (0 : E) 1) *
      (Real.toNNReal r : ℝ) ^ Module.finrank ℝ E) = _
    rw [Real.coe_toNNReal r hr]; ring
  rw [harg, ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
    ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.expNeg_coe, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_pos _).le, hc_real]

/-- On a nontrivial finite-dimensional real inner product space, a homogeneous Poisson random
measure has zero spherical contact probability at radius `r = 0`. -/
theorem IsPoissonRandomMeasure.sphericalContact_smul_volume_zero [Nontrivial E]
    {P : Measure Ω} {N : Ω → Measure E} {rate : ℝ≥0}
    (h : IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • (volume : Measure E))) (x : E) :
    P.sphericalContact N x 0 = 0 := by
  rw [h.sphericalContact_smul_volume x le_rfl, ENNReal.ofReal_zero,
    zero_pow (Module.finrank_pos (R := ℝ) (M := E)).ne', mul_zero, ENNReal.expNeg_zero,
    ENNReal.coe_one, tsub_self]

end WeibullContact

section ConstantPoissonJ

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **Constant-$1$ Poisson $J$-function.** For any Poisson random measure `N` equipped with the
canonical constant kernel `Kernel.const X (P.map N)`, `P.emptySpaceJ N (Kernel.const X (P.map N))
x r = 1` whenever `P.voidProb N (Metric.closedBall x r) ≠ 0`. -/
theorem IsPoissonRandomMeasure.emptySpaceJ_const_map (h : IsPoissonRandomMeasure P N Λ) (x : X)
    {r : ℝ} (hpos : P.voidProb N (Metric.closedBall x r) ≠ 0) :
    P.emptySpaceJ N (Kernel.const X (P.map N)) x r = 1 := by
  let := h.isProbabilityMeasure
  have hId : IdentDistrib N id P (P.map N) :=
    ⟨h.measurable.aemeasurable, aemeasurable_id, Measure.map_id.symm⟩
  have hnum : ((Kernel.const X (P.map N)) x).voidProb id (Metric.closedBall x r) =
      P.voidProb N (Metric.closedBall x r) := by
    rw [Kernel.const_apply]; exact (hId.voidProb_eq measurableSet_closedBall).symm
  rw [Measure.emptySpaceJ_def, hnum]
  exact div_self (ENNReal.toReal_ne_zero.mpr
    ⟨hpos, Measure.voidProb_def P N _ ▸ measure_ne_top P _⟩)

/-- Whenever `Λ (Metric.closedBall x r) < ∞`, the closed-ball void probability of a Poisson random
measure with intensity `Λ` is nonzero and its empty-space $J$-function equals `1`. -/
theorem IsPoissonRandomMeasure.emptySpaceJ_const_map_of_measure_lt_top
    (h : IsPoissonRandomMeasure P N Λ) (x : X) {r : ℝ}
    (hlt : Λ (Metric.closedBall x r) < ∞) :
    P.emptySpaceJ N (Kernel.const X (P.map N)) x r = 1 := by
  refine h.emptySpaceJ_const_map x ?_
  rw [h.voidProb_eq measurableSet_closedBall]
  exact ENNReal.coe_ne_zero.mpr (ENNReal.expNeg_eq_zero_iff.not.mpr hlt.ne)

end ConstantPoissonJ

section CoverErasureHelper

private lemma measurable_sum_setLIntegral_sub_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [MeasurableSingletonClass X]
    {E : ℕ → Set X} (hEm : ∀ n, MeasurableSet (E n)) (hDisj : Pairwise (Disjoint on E))
    (hEcov : ⋃ n, E n = univ) {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∃ Φ : Measure X → ℝ≥0∞, Measurable Φ ∧ Φ 0 = 0 ∧
      ∀ μ : Measure X, (∀ n, μ (E n) < ∞) →
        Φ μ = ∫⁻ x, g (x, μ - Measure.dirac x) ∂μ := by
  let Ψ : X × Measure X → Measure X := fun p ↦
    {q : X × Measure X | ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2 - Measure.dirac q.1) p
  have hΨ : Measurable Ψ := Measure.measurable_indicator_forall_lt_top_sub_dirac hEm hEcov
  let g₁ : X × Measure X → ℝ≥0∞ := fun p ↦ g (p.1, Ψ p)
  have hg₁ : Measurable g₁ := hg.comp (measurable_fst.prodMk hΨ)
  refine ⟨fun μ ↦ ∑' n, {μ : Measure X | μ (E n) < ∞}.indicator
    (fun μ ↦ ∫⁻ x in E n, g₁ (x, μ) ∂μ) μ,
    Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral (hEm n) hg₁,
    by simp, fun μ hμ ↦ ?_⟩
  have hterm (n : ℕ) :
      {ν : Measure X | ν (E n) < ∞}.indicator (fun ν ↦ ∫⁻ x in E n, g₁ (x, ν) ∂ν) μ =
        ∫⁻ x in E n, g (x, μ - Measure.dirac x) ∂μ := by
    simp only [mem_ofPred_eq, hμ n, indicator_of_mem]
    exact setLIntegral_congr_fun (hEm n) fun x _ ↦ by simp [g₁, Ψ, hμ]
  simp_rw [hterm]
  rw [← lintegral_sum_measure, ← Measure.restrict_iUnion hDisj hEm, hEcov, Measure.restrict_univ]

end CoverErasureHelper

section Simplicity

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace.CountablyGenerated X] [MeasurableSingletonClass X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **Simplicity of diffuse-intensity Poisson random measures.** On a countably generated
singleton-measurable space, if `Λ` is sigma-finite and atomless (`NullSingletonClass Λ`), then
`P`-almost surely every singleton has `N ω`-mass at most `1`. -/
theorem IsPoissonRandomMeasure.ae_apply_singleton_le_one [SigmaFinite Λ] [NullSingletonClass Λ]
    (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ x : X, N ω {x} ≤ 1 := by
  let E : ℕ → Set X := disjointed (spanningSets Λ)
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets Λ) n
  have hEcov : ⋃ n, E n = univ :=
    (iUnion_disjointed (f := spanningSets Λ)).trans (iUnion_spanningSets Λ)
  have hElt (n : ℕ) : Λ (E n) < ∞ :=
    (measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top Λ n)
  let g : X × Measure X → ℝ≥0∞ := fun p ↦
    ∑' n, (E n).indicator 1 p.1 * {q : X × Measure X | q.2 (E n) < ∞}.indicator
      (fun q ↦ q.2 (E n) - q.2 (E n \ {q.1})) p
  have hg : Measurable g := Measurable.tsum fun n ↦
    ((measurable_one.indicator (hEm n)).comp measurable_fst).mul
      ((((Measure.measurable_coe (hEm n)).comp measurable_snd).sub
        (Measure.measurable_apply_sdiff_singleton (hEm n))).indicator
          (measurableSet_lt ((Measure.measurable_coe (hEm n)).comp measurable_snd)
            measurable_const))
  have hg_eval (x : X) (ν : Measure X) (hν : ∀ n, ν (E n) < ∞) : g (x, ν) = ν {x} := by
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hEcov ▸ mem_univ x)
    dsimp [g]; rw [tsum_eq_single n₀]
    · simp only [hn₀, indicator_of_mem, Pi.one_apply, one_mul, mem_ofPred_eq, hν n₀]
      have hadd : ν (E n₀) = ν (E n₀ \ {x}) + ν {x} := by
        simpa only [sdiff_union_of_subset (singleton_subset_iff.mpr hn₀)] using
          measure_union (disjoint_sdiff_self_left : Disjoint (E n₀ \ {x}) {x})
            (measurableSet_singleton x)
      rw [hadd, ENNReal.add_sub_cancel_left ((measure_mono sdiff_subset).trans_lt (hν n₀)).ne]
    · intro n hne
      simp [show x ∉ E n from fun hxn ↦ Set.disjoint_left.mp (disjoint_disjointed _ hne) hxn hn₀]
  obtain ⟨Φ, hΦ, _, hΦ_eq⟩ :=
    measurable_sum_setLIntegral_sub_dirac hEm (disjoint_disjointed _) hEcov hg
  have hae_fin : ∀ᵐ ω ∂P, ∀ n, N ω (E n) < ∞ :=
    ae_all_iff.mpr fun n ↦ h.ae_lt_top (hEm n) (hElt n)
  have hΦ_int : ∫⁻ ω, Φ (N ω) ∂P = 0 := by
    calc ∫⁻ ω, Φ (N ω) ∂P
        = ∫⁻ ω, ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω ∂P :=
          lintegral_congr_ae (hae_fin.mono fun ω hω ↦ hΦ_eq (N ω) hω)
      _ = ∫⁻ x, ∫⁻ ω, g (x, N ω) ∂P ∂Λ := h.lintegral_reduced_mecke hg
      _ = ∫⁻ x, 0 ∂Λ := lintegral_congr fun x ↦ by
          rw [lintegral_congr_ae (hae_fin.mono fun ω hω ↦ hg_eval x (N ω) hω),
            ← Measure.bind_apply (measurableSet_singleton x) h.measurable.aemeasurable,
            h.bind_eq, measure_singleton]
      _ = 0 := by simp
  have hae_zero : ∀ᵐ ω ∂P, Φ (N ω) = 0 :=
    (lintegral_eq_zero_iff (hΦ.comp h.measurable)).mp hΦ_int
  filter_upwards [hae_fin, h.ae_isIntegerValued, hae_zero] with ω hω_fin hω_int hω_zero x₀
  by_contra! hgt
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hEcov ▸ mem_univ x₀)
  obtain ⟨k, hk⟩ := hω_int.exists_eq_natCast (measurableSet_singleton x₀)
    ((measure_mono (singleton_subset_iff.mpr hn₀)).trans_lt (hω_fin n₀))
  have hk2 : 2 ≤ k := by
    have : 1 < k := by exact_mod_cast (hk ▸ hgt : (1 : ℝ≥0∞) < k)
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  have hsub_ge : 1 ≤ (N ω - Measure.dirac x₀) {x₀} := by
    rw [Measure.sub_dirac_apply_singleton, hk, Nat.cast_add, Nat.cast_ofNat,
      show ((m : ℝ≥0∞) + 2) = ((m : ℝ≥0∞) + 1) + 1 by ring,
      ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
    exact le_add_self
  have hg_x₀ : g (x₀, N ω - Measure.dirac x₀) = (N ω - Measure.dirac x₀) {x₀} :=
    hg_eval x₀ (N ω - Measure.dirac x₀) fun n ↦
      ((Measure.sub_le : N ω - Measure.dirac x₀ ≤ N ω) (E n)).trans_lt (hω_fin n)
  have h1_le : (1 : ℝ≥0∞) ≤ Φ (N ω) := by
    rw [hΦ_eq (N ω) hω_fin]
    calc (1 : ℝ≥0∞) = 1 * 1 := (mul_one 1).symm
      _ ≤ g (x₀, N ω - Measure.dirac x₀) * N ω {x₀} := hg_x₀ ▸ mul_le_mul' hsub_ge hgt.le
      _ = ∫⁻ _x in {x₀}, g (x₀, N ω - Measure.dirac x₀) ∂N ω := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ∫⁻ x in {x₀}, g (x, N ω - Measure.dirac x) ∂N ω :=
          setLIntegral_congr_fun (measurableSet_singleton x₀) fun x hx ↦ by
            rw [mem_singleton_iff.mp hx]
      _ ≤ ∫⁻ x, g (x, N ω - Measure.dirac x) ∂N ω := setLIntegral_le_lintegral _ _
  exact absurd (hω_zero ▸ h1_le) (by norm_num)

end Simplicity

end TauCeti.Probability
