module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Probability.Process.HittingTime

import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.ProcessShift

/-!
# Multiplicative Drift Analysis for Discrete-Time Adapted Processes and Markov Chains

This module develops the Multiplicative Drift Theorem of Doerr, Johannsen, and Winzen (2012) for
real-valued discrete-time adapted processes and homogeneous Markov chains, building on the
linear-drift optional stopping machinery in
`PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime` and the Markov mean hitting
time framework in `PaperLib.Probability.CoveringHittingTimes.MeanHitting`.

1. **Logarithmic drift potential**: `PaperLib.ProbabilityTheory.multiplicativeDriftPotential`,
   equal to `0` on `(-∞, 0]` and `1 + Real.log (x / sMin)` on `(0, ∞)`, with nonnegativity and
   monotonicity on `{0} ∪ [sMin, ∞)` and the core one-step potential inequality
   `(x - y) / x ≤ multiplicativeDriftPotential sMin x - multiplicativeDriftPotential sMin y`.
2. **Adapted Multiplicative Drift Theorem**: for a strongly adapted process `X : ℕ → Ω → ℝ` on a
   probability space taking values a.e. in `{0} ∪ [sMin, ∞)` with positive multiplicative drift
   `δ * X t ≤ E[X t - X (t + 1) | ℱ t]` on `{sMin ≤ X t}`, the first hitting time
   `τ := hittingAfter X (Set.Iic 0) 0` is almost surely finite with expected hitting time bounds in
   `ℝ≥0∞` and `ℝ`, together with bounded-process and pointwise-initial-state specializations.
3. **Markov chain specialization**:
   `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_le_of_multiplicativeDrift`
   (and its finite-state corollary) bounding `κ.meanSetHittingTime A x` via a measurable bounded
   Lyapunov potential `V : S → ℝ` satisfying `V x = 0 ∨ sMin ≤ V x` and `δ * V x ≤ V x - κ V x`
   outside `A = {x | V x = 0}`.
4. **Nontrivial witnesses and sharpness**: a deterministic halving Markov chain on `Fin 8` (and an
   adapted halving process on `ℕ`), a concrete two-state sharpness witness on `Fin 2` attaining
   exact equality `E[T] = 2 = (1 + log (1 / 1)) / (1 / 2)`, and a general `[Nontrivial S]`
   sharpness construction for all `0 < δ ≤ 1` showing that the `+ 1` additive term cannot be
   omitted.

## Main declarations

* `PaperLib.ProbabilityTheory.multiplicativeDriftPotential`, `multiplicativeDriftPotential_def`,
  `multiplicativeDriftPotential_of_le_zero`, `multiplicativeDriftPotential_zero`,
  `multiplicativeDriftPotential_of_pos`, `multiplicativeDriftPotential_self`,
  `one_le_multiplicativeDriftPotential`, `multiplicativeDriftPotential_nonneg_of_le_zero_or_ge`,
  `multiplicativeDriftPotential_nonneg`, `multiplicativeDriftPotential_mono_of_le_zero_or_ge`,
  `multiplicativeDriftPotential_mono`, `div_sub_le_multiplicativeDriftPotential_sub_of_nonneg`,
  `div_sub_le_multiplicativeDriftPotential_sub`, `measurable_multiplicativeDriftPotential`:
  logarithmic drift potential, measurability, and one-step inequality.
* In `PaperLib.ProbabilityTheory`: `ae_hittingAfter_lt_top_of_multiplicativeDrift`,
  `lintegral_hittingAfter_le_of_multiplicativeDrift`,
  `toReal_lintegral_hittingAfter_le_of_multiplicativeDrift`,
  `lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift`,
  `toReal_lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift`,
  `ae_hittingAfter_lt_top_of_multiplicativeDrift_of_bdd`,
  `lintegral_hittingAfter_le_of_multiplicativeDrift_of_bdd`,
  `toReal_lintegral_hittingAfter_le_of_multiplicativeDrift_of_bdd`,
  `lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift_of_bdd`,
  `toReal_lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift_of_bdd`:
  Adapted Multiplicative Drift Theorems for discrete-time processes.
* `PaperLib.ProbabilityTheory.Kernel.ae_hittingAfter_lt_top_of_multiplicativeDrift`,
  `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_le_ofReal_of_multiplicativeDrift`,
  `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_lt_top_of_multiplicativeDrift`,
  `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_le_of_multiplicativeDrift`,
  `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_le_of_multiplicativeDrift_of_notMem`,
  `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_le_ofReal_of_multiplicativeDrift_of_finite`,
  `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_lt_top_of_multiplicativeDrift_of_finite`,
  `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_le_of_multiplicativeDrift_of_finite`:
  Markov chain Multiplicative Drift Theorems.
* `PaperLib.ProbabilityTheory.exists_halvingChain_fin8_multiplicativeDrift`,
  `PaperLib.ProbabilityTheory.exists_halvingProcess_nat_multiplicativeDrift`,
  `PaperLib.ProbabilityTheory.exists_fin2_multiplicativeDrift_sharpness`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_multiplicativeDrift_sharpness`: halving witnesses
  and sharpness of the `+ 1` additive term.

## References

* B. Doerr, D. Johannsen, and C. Winzen, *Multiplicative Drift Analysis*, Algorithmica 64 (2012),
  no. 4, 673–697.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Deterministic logarithmic drift potential -/

section DeterministicPotential

/-- Logarithmic potential function for multiplicative drift analysis with positive threshold
`sMin`: equal to `0` for `x ≤ 0` and `1 + Real.log (x / sMin)` for `0 < x`. -/
noncomputable def multiplicativeDriftPotential (sMin x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1 + Real.log (x / sMin)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.multiplicativeDriftPotential`. -/
theorem multiplicativeDriftPotential_def (sMin x : ℝ) :
    multiplicativeDriftPotential sMin x = if x ≤ 0 then 0 else 1 + Real.log (x / sMin) := by
  rfl

/-- At nonpositive arguments `x ≤ 0`, `multiplicativeDriftPotential` vanishes. -/
@[simp, grind =]
theorem multiplicativeDriftPotential_of_le_zero (sMin : ℝ) {x : ℝ} (hx : x ≤ 0) :
    multiplicativeDriftPotential sMin x = 0 := by
  rw [multiplicativeDriftPotential]
  split_ifs
  rfl

/-- At `0`, `multiplicativeDriftPotential` vanishes. -/
@[grind =]
theorem multiplicativeDriftPotential_zero (sMin : ℝ) :
    multiplicativeDriftPotential sMin 0 = 0 :=
  multiplicativeDriftPotential_of_le_zero sMin le_rfl

/-- At strictly positive arguments `0 < x`, `multiplicativeDriftPotential` equals
`1 + Real.log (x / sMin)`. -/
@[simp]
theorem multiplicativeDriftPotential_of_pos (sMin : ℝ) {x : ℝ} (hx : 0 < x) :
    multiplicativeDriftPotential sMin x = 1 + Real.log (x / sMin) := by
  rw [multiplicativeDriftPotential]
  split_ifs with h
  · exact absurd h (not_le.mpr hx)
  · rfl

/-- At the threshold `sMin > 0`, `multiplicativeDriftPotential sMin sMin = 1`. -/
theorem multiplicativeDriftPotential_self {sMin : ℝ} (hs : 0 < sMin) :
    multiplicativeDriftPotential sMin sMin = 1 := by
  rw [multiplicativeDriftPotential_of_pos sMin hs, div_self hs.ne', Real.log_one, add_zero]

/-- On `[sMin, ∞)` with `0 < sMin`, `multiplicativeDriftPotential sMin x ≥ 1`. -/
theorem one_le_multiplicativeDriftPotential {sMin x : ℝ} (hs : 0 < sMin) (hx : sMin ≤ x) :
    1 ≤ multiplicativeDriftPotential sMin x := by
  rw [multiplicativeDriftPotential_of_pos sMin (hs.trans_le hx)]
  have hlog : 0 ≤ Real.log (x / sMin) := Real.log_nonneg ((one_le_div hs).mpr hx)
  linarith

/-- On `(-∞, 0] ∪ [sMin, ∞)` with `0 < sMin`, `multiplicativeDriftPotential` is nonnegative. -/
theorem multiplicativeDriftPotential_nonneg_of_le_zero_or_ge {sMin x : ℝ} (hs : 0 < sMin)
    (hx : x ≤ 0 ∨ sMin ≤ x) :
    0 ≤ multiplicativeDriftPotential sMin x := by
  rcases hx with hx | hx
  · rw [multiplicativeDriftPotential_of_le_zero sMin hx]
  · exact zero_le_one.trans (one_le_multiplicativeDriftPotential hs hx)

/-- On `{0} ∪ [sMin, ∞)` with `0 < sMin`, `multiplicativeDriftPotential` is nonnegative. -/
theorem multiplicativeDriftPotential_nonneg {sMin x : ℝ} (hs : 0 < sMin)
    (hx : x = 0 ∨ sMin ≤ x) :
    0 ≤ multiplicativeDriftPotential sMin x :=
  multiplicativeDriftPotential_nonneg_of_le_zero_or_ge hs (hx.imp_left le_of_eq)

/-- Monotonicity of `multiplicativeDriftPotential` on `(-∞, 0] ∪ [sMin, ∞)` for `0 < sMin`. -/
theorem multiplicativeDriftPotential_mono_of_le_zero_or_ge {sMin x y : ℝ} (hs : 0 < sMin)
    (hx : x ≤ 0 ∨ sMin ≤ x) (hy : y ≤ 0 ∨ sMin ≤ y) (hxy : x ≤ y) :
    multiplicativeDriftPotential sMin x ≤ multiplicativeDriftPotential sMin y := by
  rcases hx with hx0 | hxs
  · rw [multiplicativeDriftPotential_of_le_zero sMin hx0]
    exact multiplicativeDriftPotential_nonneg_of_le_zero_or_ge hs hy
  · have hxpos : 0 < x := hs.trans_le hxs
    have hypos : 0 < y := hxpos.trans_le hxy
    rw [multiplicativeDriftPotential_of_pos sMin hxpos,
      multiplicativeDriftPotential_of_pos sMin hypos]
    gcongr

/-- Monotonicity of `multiplicativeDriftPotential` on `{0} ∪ [sMin, ∞)` for `0 < sMin`. -/
theorem multiplicativeDriftPotential_mono {sMin x y : ℝ} (hs : 0 < sMin)
    (hx : x = 0 ∨ sMin ≤ x) (hy : y = 0 ∨ sMin ≤ y) (hxy : x ≤ y) :
    multiplicativeDriftPotential sMin x ≤ multiplicativeDriftPotential sMin y :=
  multiplicativeDriftPotential_mono_of_le_zero_or_ge hs
    (hx.imp_left le_of_eq) (hy.imp_left le_of_eq) hxy

/-- **Core multiplicative drift potential inequality** for arbitrary `y ≥ 0`: whenever `0 < sMin`,
`sMin ≤ x`, and `0 ≤ y`,
`(x - y) / x ≤ multiplicativeDriftPotential sMin x - multiplicativeDriftPotential sMin y`. -/
theorem div_sub_le_multiplicativeDriftPotential_sub_of_nonneg {sMin x y : ℝ} (hs : 0 < sMin)
    (hx : sMin ≤ x) (hy : 0 ≤ y) :
    (x - y) / x ≤ multiplicativeDriftPotential sMin x - multiplicativeDriftPotential sMin y := by
  have hxpos : 0 < x := hs.trans_le hx
  rcases hy.eq_or_lt with rfl | hypos
  · rw [sub_zero, div_self hxpos.ne', multiplicativeDriftPotential_zero, sub_zero]
    exact one_le_multiplicativeDriftPotential hs hx
  · rw [multiplicativeDriftPotential_of_pos sMin hxpos,
      multiplicativeDriftPotential_of_pos sMin hypos]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
    have hlog_eq : Real.log (x / sMin) - Real.log (y / sMin) = -Real.log (y / x) := by
      rw [Real.log_div hxpos.ne' hs.ne', Real.log_div hypos.ne' hs.ne',
        Real.log_div hypos.ne' hxpos.ne']
      ring
    have hdiv : (x - y) / x = 1 - y / x := by
      rw [sub_div, div_self hxpos.ne']
    linarith

/-- **Core multiplicative drift potential inequality** on `{0} ∪ [sMin, ∞)`: whenever `0 < sMin`,
`sMin ≤ x`, and `y = 0 ∨ sMin ≤ y`,
`(x - y) / x ≤ multiplicativeDriftPotential sMin x - multiplicativeDriftPotential sMin y`. -/
theorem div_sub_le_multiplicativeDriftPotential_sub {sMin x y : ℝ} (hs : 0 < sMin)
    (hx : sMin ≤ x) (hy : y = 0 ∨ sMin ≤ y) :
    (x - y) / x ≤ multiplicativeDriftPotential sMin x - multiplicativeDriftPotential sMin y := by
  refine div_sub_le_multiplicativeDriftPotential_sub_of_nonneg hs hx ?_
  rcases hy with rfl | hy
  · exact le_rfl
  · exact hs.le.trans hy

/-- `multiplicativeDriftPotential sMin` is Borel measurable. -/
theorem measurable_multiplicativeDriftPotential (sMin : ℝ) :
    Measurable (multiplicativeDriftPotential sMin) := by
  have heq : multiplicativeDriftPotential sMin =
      fun x ↦ if x ≤ 0 then 0 else 1 + Real.log (x / sMin) := by
    ext x
    exact multiplicativeDriftPotential_def sMin x
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_const.add (Real.measurable_log.comp (measurable_id.div_const sMin)))

end DeterministicPotential

/-! ### 2. Adapted Multiplicative Drift Theorem -/

section AdaptedDrift

private lemma minStoppingTime_eq_untopA {Ω : Type*} (τ : Ω → ℕ∞) (t : ℕ) (ω : Ω) :
    MeasureTheory.minStoppingTime τ t ω = (min (t : ℕ∞) (τ ω)).untopA := by
  rw [MeasureTheory.minStoppingTime_def, min_comm]
  have hne : min (t : ℕ∞) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  lift min (t : ℕ∞) (τ ω) to ℕ using hne with k hk
  simp

private lemma stronglyMeasurable_stoppedPotential {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) (sMin δ : ℝ)
    (t : ℕ) :
    let τ : Ω → ℕ∞ := hittingAfter X (Set.Iic (0 : ℝ)) 0
    StronglyMeasurable[ℱ t] (fun ω ↦
      multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω) / δ) := by
  intro τ
  have hτ : IsStoppingTime ℱ τ := hX_adp.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hstop_adp : StronglyAdapted ℱ (MeasureTheory.stoppedProcess X τ) :=
    hX_adp.stoppedProcess_of_discrete hτ
  have hPhi_fun :
      (fun ω ↦ multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω)) =
      fun ω ↦ multiplicativeDriftPotential sMin (MeasureTheory.stoppedProcess X τ t ω) := by
    ext ω
    rw [minStoppingTime_eq_untopA τ t ω]
    rfl
  have hPhi_sm : StronglyMeasurable[ℱ t]
      (fun ω ↦ multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω)) := by
    rw [hPhi_fun]
    exact ((measurable_multiplicativeDriftPotential sMin).comp
      (hstop_adp t).measurable).stronglyMeasurable
  simpa only [div_eq_inv_mul] using hPhi_sm.const_mul δ⁻¹

private lemma stronglyAdapted_stoppedPotential {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) (sMin δ : ℝ) :
    let τ : Ω → ℕ∞ := hittingAfter X (Set.Iic (0 : ℝ)) 0
    StronglyAdapted ℱ fun t ω ↦
      multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω) / δ +
        (MeasureTheory.minStoppingTime τ t ω : ℝ) := by
  intro τ t
  have hτ : IsStoppingTime ℱ τ := hX_adp.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hPhi_sm := stronglyMeasurable_stoppedPotential hX_adp sMin δ t
  have hmin_meas : Measurable[ℱ t] (MeasureTheory.minStoppingTime τ t) := by
    intro s _
    have huni : MeasureTheory.minStoppingTime τ t ⁻¹' s =
        ⋃ k ∈ s, MeasureTheory.minStoppingTime τ t ⁻¹' {k} := by
      ext ω
      simp
    rw [huni]
    refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
    by_cases hk : k ≤ t
    · have hpre : MeasureTheory.minStoppingTime τ t ⁻¹' {k} =
          {ω | (MeasureTheory.minStoppingTime τ t ω : ℕ∞) = (k : ℕ∞)} := by
        ext ω
        rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ENat.natCast_inj]
      rw [hpre]
      exact ℱ.mono hk _
        ((MeasureTheory.isStoppingTime_minStoppingTime hτ t).measurableSet_eq_of_countable k)
    · have hpre : MeasureTheory.minStoppingTime τ t ⁻¹' {k} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hk (h ▸ MeasureTheory.minStoppingTime_le τ t ω)
      rw [hpre]
      exact @MeasurableSet.empty _ (ℱ t)
  have hmin_real : StronglyMeasurable[ℱ t]
      (fun ω ↦ (MeasureTheory.minStoppingTime τ t ω : ℝ)) :=
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hmin_meas).stronglyMeasurable
  exact hPhi_sm.add hmin_real

private lemma integrable_stoppedPotential {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) (sMin δ : ℝ)
    (hPhi_int : ∀ t, Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ)
    (t : ℕ) :
    let τ : Ω → ℕ∞ := hittingAfter X (Set.Iic (0 : ℝ)) 0
    Integrable (fun ω ↦
      multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω) / δ +
        (MeasureTheory.minStoppingTime τ t ω : ℝ)) μ := by
  intro τ
  have hτ : IsStoppingTime ℱ τ := hX_adp.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hPhi_sm := stronglyMeasurable_stoppedPotential hX_adp sMin δ t
  have hdom : Integrable (fun ω ↦ ∑ k ∈ Finset.range (t + 1),
      ‖multiplicativeDriftPotential sMin (X k ω) / δ‖) μ :=
    integrable_finsetSum _ fun k _ ↦ ((hPhi_int k).div_const δ).norm
  have hPhi_int_stop : Integrable (fun ω ↦
      multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω) / δ) μ := by
    refine hdom.mono (hPhi_sm.mono (ℱ.le t)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hmem : MeasureTheory.minStoppingTime τ t ω ∈ Finset.range (t + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (MeasureTheory.minStoppingTime_le τ t ω))
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact Finset.single_le_sum (f := fun k ↦ ‖multiplicativeDriftPotential sMin (X k ω) / δ‖)
      (fun _ _ ↦ norm_nonneg _) hmem
  exact hPhi_int_stop.add (MeasureTheory.integrable_minStoppingTime hτ t)

private lemma supermartingale_stoppedPotential {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) {sMin δ : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_int : ∀ t, Integrable (X t) μ)
    (hPhi_int : ∀ t, Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    let τ : Ω → ℕ∞ := hittingAfter X (Set.Iic (0 : ℝ)) 0
    Supermartingale (fun t ω ↦
      multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω) / δ +
        (MeasureTheory.minStoppingTime τ t ω : ℝ)) ℱ μ := by
  intro τ
  set Φ := multiplicativeDriftPotential sMin
  set M : ℕ → Ω → ℝ := fun t ω ↦
    Φ (X (MeasureTheory.minStoppingTime τ t ω) ω) / δ +
      (MeasureTheory.minStoppingTime τ t ω : ℝ)
  have hτ : IsStoppingTime ℱ τ := hX_adp.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hadp : StronglyAdapted ℱ M := stronglyAdapted_stoppedPotential hX_adp sMin δ
  have hint : ∀ t, Integrable (M t) μ := integrable_stoppedPotential hX_adp sMin δ hPhi_int
  refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun t ↦ ?_
  let A : Set Ω := {ω | (t : ℕ∞) < τ ω}
  have hA_meas : MeasurableSet[ℱ t] A := hτ.measurableSet_gt t
  have hM_diff : M t - M (t + 1) =
      A.indicator (fun ω ↦ Φ (X t ω) / δ - Φ (X (t + 1) ω) / δ - 1) := by
    ext ω
    rw [Pi.sub_apply]
    by_cases hω : ω ∈ A
    · have ht_le : (t : ℕ∞) ≤ τ ω := hω.le
      have hsucc_le : ((t + 1 : ℕ) : ℕ∞) ≤ τ ω := by
        cases hτω : τ ω with
        | top => exact le_top
        | coe k =>
          have hω' : (t : ℕ∞) < τ ω := hω
          rw [hτω] at hω'
          have hlt : t < k := ENat.natCast_lt_natCast.mp hω'
          exact WithTop.coe_le_coe.mpr hlt
      have hm1 : MeasureTheory.minStoppingTime τ t ω = t :=
        MeasureTheory.minStoppingTime_of_ge ht_le
      have hm2 : MeasureTheory.minStoppingTime τ (t + 1) ω = t + 1 :=
        MeasureTheory.minStoppingTime_of_ge hsucc_le
      rw [Set.indicator_of_mem hω]
      dsimp only [M]
      rw [hm1, hm2]
      push_cast
      ring
    · have hle1 : τ ω ≤ (t : ℕ∞) := not_lt.mp hω
      have hle2 : τ ω ≤ ((t + 1 : ℕ) : ℕ∞) :=
        hle1.trans (WithTop.coe_le_coe.mpr (Nat.le_succ t))
      have hm1 : MeasureTheory.minStoppingTime τ t ω = (τ ω).toNat :=
        MeasureTheory.minStoppingTime_of_le hle1
      have hm2 : MeasureTheory.minStoppingTime τ (t + 1) ω = (τ ω).toNat :=
        MeasureTheory.minStoppingTime_of_le hle2
      rw [Set.indicator_of_notMem hω]
      dsimp only [M]
      rw [hm1, hm2, sub_self]
  let w : Ω → ℝ := fun ω ↦ if sMin ≤ X t ω then (X t ω)⁻¹ else 0
  have hw_sm : StronglyMeasurable[ℱ t] w := by
    have hmeas : Measurable[ℱ t] w :=
      Measurable.ite (measurableSet_Ici.preimage (hX_adp t).measurable)
        (hX_adp t).measurable.inv measurable_const
    exact hmeas.stronglyMeasurable
  have hw_bdd : ∀ ω, ‖w ω‖ ≤ sMin⁻¹ := fun ω ↦ by
    dsimp only [w]
    split_ifs with h
    · have hpos : 0 < X t ω := hsMin.trans_le h
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_anti₀ hsMin h
    · rw [norm_zero]
      exact inv_nonneg.mpr hsMin.le
  have hd_int : Integrable (fun ω ↦ X t ω - X (t + 1) ω) μ := (hX_int t).sub (hX_int (t + 1))
  have hwd_int : Integrable (fun ω ↦ w ω * (X t ω - X (t + 1) ω)) μ :=
    hd_int.bdd_mul (hw_sm.mono (ℱ.le t)).aestronglyMeasurable (Eventually.of_forall hw_bdd)
  have hPhi_diff_int : Integrable (fun ω ↦ Φ (X t ω) - Φ (X (t + 1) ω)) μ :=
    (hPhi_int t).sub (hPhi_int (t + 1))
  have hpt : A.indicator (fun ω ↦ w ω * (X t ω - X (t + 1) ω)) ≤ᵐ[μ]
      A.indicator (fun ω ↦ Φ (X t ω) - Φ (X (t + 1) ω)) := by
    filter_upwards [hX_range t, hX_range (t + 1)] with ω hXt hXsucc
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have hnotmem : X t ω ∉ Set.Iic (0 : ℝ) := notMem_of_lt_hittingAfter hω (Nat.zero_le t)
      have hpos : 0 < X t ω := lt_of_not_ge (Set.mem_Iic.not.mp hnotmem)
      have hsle : sMin ≤ X t ω := hXt.resolve_left hpos.ne'
      have hwω : w ω = (X t ω)⁻¹ := by
        dsimp only [w]
        split_ifs
        rfl
      rw [hwω, ← div_eq_inv_mul]
      exact div_sub_le_multiplicativeDriftPotential_sub hsMin hsle hXsucc
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hce_mono := condExp_mono (m := ℱ t) (hwd_int.indicator (ℱ.le t A hA_meas))
    (hPhi_diff_int.indicator (ℱ.le t A hA_meas)) hpt
  have hce_pull : A.indicator (fun ω ↦ w ω * μ[fun ω' ↦ X t ω' - X (t + 1) ω' | ℱ t] ω) ≤ᵐ[μ]
      A.indicator (μ[fun ω' ↦ Φ (X t ω') - Φ (X (t + 1) ω') | ℱ t]) := by
    have hL1 := (condExp_indicator hwd_int hA_meas).symm
    have hL2 := condExp_mul_of_stronglyMeasurable_left hw_sm hwd_int hd_int
    have hR := condExp_indicator hPhi_diff_int hA_meas
    filter_upwards [hL1, hL2, hce_mono, hR] with ω h1 h2 h3 h4
    by_cases hω : ω ∈ A
    · have h2' : μ[fun ω' ↦ w ω' * (X t ω' - X (t + 1) ω') | ℱ t] ω =
          w ω * μ[fun ω' ↦ X t ω' - X (t + 1) ω' | ℱ t] ω := h2
      simp only [Set.indicator_of_mem hω] at h1 h4 ⊢
      rw [← h2', h1]
      exact h3.trans_eq h4
    · simp only [Set.indicator_of_notMem hω]
      exact le_rfl
  have hδ_le_Phi : A.indicator (fun _ ↦ δ) ≤ᵐ[μ]
      A.indicator (μ[fun ω' ↦ Φ (X t ω') - Φ (X (t + 1) ω') | ℱ t]) := by
    filter_upwards [hX_range t, hdrift t, hce_pull] with ω hXt hdr hce
    by_cases hω : ω ∈ A
    · have hnotmem : X t ω ∉ Set.Iic (0 : ℝ) := notMem_of_lt_hittingAfter hω (Nat.zero_le t)
      have hpos : 0 < X t ω := lt_of_not_ge (Set.mem_Iic.not.mp hnotmem)
      have hsle : sMin ≤ X t ω := hXt.resolve_left hpos.ne'
      have hdr' : δ * X t ω ≤ μ[fun ω' ↦ X t ω' - X (t + 1) ω' | ℱ t] ω := by
        simpa [Set.indicator_of_mem (show ω ∈ {ω' | sMin ≤ X t ω'} from hsle)] using hdr
      have hwω : w ω = (X t ω)⁻¹ := by
        dsimp only [w]
        split_ifs
        rfl
      have hmul : δ ≤ w ω * μ[fun ω' ↦ X t ω' - X (t + 1) ω' | ℱ t] ω := by
        calc δ = (X t ω)⁻¹ * (δ * X t ω) := by
              rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
          _ ≤ (X t ω)⁻¹ * μ[fun ω' ↦ X t ω' - X (t + 1) ω' | ℱ t] ω :=
              mul_le_mul_of_nonneg_left hdr' (inv_nonneg.mpr hpos.le)
          _ = w ω * μ[fun ω' ↦ X t ω' - X (t + 1) ω' | ℱ t] ω := by rw [hwω]
      simp only [Set.indicator_of_mem hω] at hce ⊢
      exact hmul.trans hce
    · simp only [Set.indicator_of_notMem hω]
      exact le_rfl
  have hPhi_div_int : Integrable (fun ω ↦ Φ (X t ω) / δ - Φ (X (t + 1) ω) / δ) μ :=
    ((hPhi_int t).div_const δ).sub ((hPhi_int (t + 1)).div_const δ)
  have hce_scale : A.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ]
      μ[A.indicator (fun ω' ↦ Φ (X t ω') / δ - Φ (X (t + 1) ω') / δ) | ℱ t] := by
    have hsmul : (δ⁻¹ • fun ω ↦ Φ (X t ω) - Φ (X (t + 1) ω)) =
        fun ω ↦ Φ (X t ω) / δ - Φ (X (t + 1) ω) / δ := by
      ext ω
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, div_eq_inv_mul]
    have hsm_ae : μ[fun ω' ↦ Φ (X t ω') / δ - Φ (X (t + 1) ω') / δ | ℱ t] =ᵐ[μ]
        fun ω ↦ δ⁻¹ * μ[fun ω' ↦ Φ (X t ω') - Φ (X (t + 1) ω') | ℱ t] ω := by
      rw [← hsmul]
      exact condExp_smul δ⁻¹ (fun ω ↦ Φ (X t ω) - Φ (X (t + 1) ω)) (ℱ t)
    filter_upwards [hδ_le_Phi, hsm_ae, condExp_indicator hPhi_div_int hA_meas]
      with ω hle hsm hind
    rw [hind]
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω] at hle ⊢
      rw [hsm, ← inv_mul_cancel₀ hδ.ne']
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
    · simp only [Set.indicator_of_notMem hω]
      exact le_rfl
  have hce_one : μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] = A.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable (ℱ.le t) (stronglyMeasurable_const.indicator hA_meas)
      ((integrable_const (1 : ℝ)).indicator (ℱ.le t A hA_meas))
  have hsub_eq : A.indicator (fun ω ↦ Φ (X t ω) / δ - Φ (X (t + 1) ω) / δ) -
      A.indicator (fun _ ↦ (1 : ℝ)) =
      A.indicator (fun ω ↦ Φ (X t ω) / δ - Φ (X (t + 1) ω) / δ - 1) := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hce_sub := condExp_sub (hPhi_div_int.indicator (ℱ.le t A hA_meas))
    ((integrable_const (1 : ℝ)).indicator (ℱ.le t A hA_meas)) (ℱ t)
  rw [hM_diff, ← hsub_eq]
  filter_upwards [hce_scale, hce_sub] with ω h1 h2
  rw [Pi.zero_apply, h2, Pi.sub_apply, hce_one]
  exact sub_nonneg.mpr h1

private lemma supermartingale_drift_aux {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) {sMin δ : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_int : ∀ t, Integrable (X t) μ)
    (hPhi_int : ∀ t, Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    let τ : Ω → ℕ∞ := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let Y : ℕ → Ω → ℝ := fun t ω ↦
      multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω) / δ +
        (MeasureTheory.minStoppingTime τ t ω : ℝ) - (t : ℝ)
    IsStoppingTime ℱ τ ∧
      Supermartingale (fun t ω ↦ Y t ω + (1 : ℝ) * (t : ℝ)) ℱ μ ∧
      (∀ n, 0 ≤ᵐ[μ] MeasureTheory.stoppedValue Y
        (fun ω ↦ (MeasureTheory.minStoppingTime τ n ω : ℕ∞))) ∧
      (∫ ω, Y 0 ω ∂μ = δ⁻¹ * ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ) := by
  intro τ Y
  have hτ : IsStoppingTime ℱ τ := hX_adp.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hM := supermartingale_stoppedPotential hX_adp hsMin hδ hX_range hX_int hPhi_int hdrift
  have hMY : (fun t ω ↦ Y t ω + (1 : ℝ) * (t : ℝ)) = fun t ω ↦
      multiplicativeDriftPotential sMin (X (MeasureTheory.minStoppingTime τ t ω) ω) / δ +
        (MeasureTheory.minStoppingTime τ t ω : ℝ) := by
    ext t ω
    dsimp only [Y]
    ring
  have hY_nonneg : ∀ n, 0 ≤ᵐ[μ] MeasureTheory.stoppedValue Y
      (fun ω ↦ (MeasureTheory.minStoppingTime τ n ω : ℕ∞)) := by
    intro n
    have hae_all : ∀ᵐ ω ∂μ, ∀ k, X k ω = 0 ∨ sMin ≤ X k ω := ae_all_iff.mpr hX_range
    filter_upwards [hae_all] with ω hω
    rw [Pi.zero_apply, MeasureTheory.stoppedValue_minStoppingTime]
    have hidemp : MeasureTheory.minStoppingTime τ (MeasureTheory.minStoppingTime τ n ω) ω =
        MeasureTheory.minStoppingTime τ n ω := by
      rw [← ENat.natCast_inj, MeasureTheory.coe_minStoppingTime, MeasureTheory.coe_minStoppingTime]
      exact min_eq_right (min_le_left _ _)
    dsimp only [Y]
    rw [hidemp, add_sub_cancel_right]
    exact div_nonneg (multiplicativeDriftPotential_nonneg hsMin (hω _)) hδ.le
  have hY0 : Y 0 = fun ω ↦ δ⁻¹ * multiplicativeDriftPotential sMin (X 0 ω) := by
    ext ω
    dsimp only [Y]
    simp [MeasureTheory.minStoppingTime_zero, div_eq_inv_mul]
  refine ⟨hτ, hMY ▸ hM, hY_nonneg, ?_⟩
  rw [hY0, integral_const_mul]

/-- **Adapted Multiplicative Drift Theorem (almost-sure finiteness)**: if `X : ℕ → Ω → ℝ` is
strongly adapted to `ℱ`, takes values in `{0} ∪ [sMin, ∞)` a.e. (`0 < sMin`), has integrable
coordinates and potentials, and satisfies multiplicative drift `δ * X t ≤ E[X t - X (t + 1) | ℱ t]`
on `{sMin ≤ X t}` (`0 < δ`), then the hitting time of `Set.Iic 0` is almost surely finite. -/
theorem ae_hittingAfter_lt_top_of_multiplicativeDrift {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) {sMin δ : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_int : ∀ t, Integrable (X t) μ)
    (hPhi_int : ∀ t, Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    ∀ᵐ ω ∂μ, hittingAfter X (Set.Iic (0 : ℝ)) 0 ω < ⊤ := by
  obtain ⟨hτ, hM, hY_nonneg, _⟩ :=
    supermartingale_drift_aux hX_adp hsMin hδ hX_range hX_int hPhi_int hdrift
  exact hM.ae_lt_top_of_drift one_pos hτ hY_nonneg

/-- **Adapted Multiplicative Drift Theorem (`ℝ≥0∞` expectation bound)**:
`∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic 0) 0 ω) ∂μ ≤
  ENNReal.ofReal (δ⁻¹ * ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ)`. -/
theorem lintegral_hittingAfter_le_of_multiplicativeDrift {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) {sMin δ : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_int : ∀ t, Integrable (X t) μ)
    (hPhi_int : ∀ t, Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ ≤
      ENNReal.ofReal (δ⁻¹ * ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ) := by
  obtain ⟨hτ, hM, hY_nonneg, hY0⟩ :=
    supermartingale_drift_aux hX_adp hsMin hδ hX_range hX_int hPhi_int hdrift
  have h := hM.lintegral_stoppingTime_le one_pos hτ hY_nonneg
  rwa [inv_one, one_mul, hY0] at h

/-- **Adapted Multiplicative Drift Theorem (`ℝ`-valued expectation bound)**:
`(∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic 0) 0 ω) ∂μ).toReal ≤
  δ⁻¹ * ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ`. -/
theorem toReal_lintegral_hittingAfter_le_of_multiplicativeDrift {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) {sMin δ : ℝ} (hsMin : 0 < sMin)
    (hδ : 0 < δ) (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_int : ∀ t, Integrable (X t) μ)
    (hPhi_int : ∀ t, Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ).toReal ≤
      δ⁻¹ * ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ := by
  obtain ⟨hτ, hM, hY_nonneg, hY0⟩ :=
    supermartingale_drift_aux hX_adp hsMin hδ hX_range hX_int hPhi_int hdrift
  have h := hM.toReal_lintegral_stoppingTime_le one_pos hτ hY_nonneg
  rwa [inv_one, one_mul, hY0] at h

/-- **Adapted Multiplicative Drift Theorem (`ℝ≥0∞` bound for a deterministic initial state `s₀`)**:
when `∀ᵐ ω ∂μ, X 0 ω = s₀` with `sMin ≤ s₀`, the hitting time Lebesgue integral is at most
`ENNReal.ofReal ((1 + Real.log (s₀ / sMin)) / δ)`. -/
theorem lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) {sMin δ s₀ : ℝ} (hsMin : 0 < sMin)
    (hδ : 0 < δ) (hs₀ : sMin ≤ s₀) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = s₀)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_int : ∀ t, Integrable (X t) μ)
    (hPhi_int : ∀ t, Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ ≤
      ENNReal.ofReal ((1 + Real.log (s₀ / sMin)) / δ) := by
  have h := lintegral_hittingAfter_le_of_multiplicativeDrift hX_adp hsMin hδ hX_range hX_int
    hPhi_int hdrift
  have hcongr : ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ =
      multiplicativeDriftPotential sMin s₀ := by
    rw [integral_congr_ae (hX0.mono fun ω hω ↦ by rw [hω]), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hcongr, multiplicativeDriftPotential_of_pos sMin (hsMin.trans_le hs₀),
    ← div_eq_inv_mul] at h
  exact h

/-- **Adapted Multiplicative Drift Theorem (pointwise initial-state bound)**:
when `∀ᵐ ω ∂μ, X 0 ω = s₀` with `sMin ≤ s₀`, the expected hitting time satisfies
`(∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic 0) 0 ω) ∂μ).toReal ≤
  (1 + Real.log (s₀ / sMin)) / δ`. -/
theorem toReal_lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) {sMin δ s₀ : ℝ} (hsMin : 0 < sMin)
    (hδ : 0 < δ) (hs₀ : sMin ≤ s₀) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = s₀)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_int : ∀ t, Integrable (X t) μ)
    (hPhi_int : ∀ t, Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ).toReal ≤
      (1 + Real.log (s₀ / sMin)) / δ := by
  have h := toReal_lintegral_hittingAfter_le_of_multiplicativeDrift hX_adp hsMin hδ hX_range
    hX_int hPhi_int hdrift
  have hcongr : ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ =
      multiplicativeDriftPotential sMin s₀ := by
    rw [integral_congr_ae (hX0.mono fun ω hω ↦ by rw [hω]), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hcongr, multiplicativeDriftPotential_of_pos sMin (hsMin.trans_le hs₀),
    ← div_eq_inv_mul] at h
  exact h

private lemma integrable_X_and_potential_of_bdd {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) {sMin B : ℝ} (hsMin : 0 < sMin)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_bdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B) (t : ℕ) :
    Integrable (X t) μ ∧ Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ := by
  have hXm : StronglyMeasurable (X t) := (hX_adp t).mono (ℱ.le t)
  have hX_int : Integrable (X t) μ :=
    Integrable.of_bound hXm.aestronglyMeasurable (max B 0) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hX_bdd t ω).1]
      exact (hX_bdd t ω).2.trans (le_max_left _ _))
  have hPhi_m : AEStronglyMeasurable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ :=
    ((measurable_multiplicativeDriftPotential sMin).comp hXm.measurable).aestronglyMeasurable
  let C : ℝ := 1 + Real.log (max B sMin / sMin)
  have hPhi_int : Integrable (fun ω ↦ multiplicativeDriftPotential sMin (X t ω)) μ := by
    refine Integrable.of_bound hPhi_m C ?_
    filter_upwards [hX_range t] with ω hω
    have hnn : 0 ≤ multiplicativeDriftPotential sMin (X t ω) :=
      multiplicativeDriftPotential_nonneg hsMin hω
    have hle : multiplicativeDriftPotential sMin (X t ω) ≤ C := by
      have hmax : X t ω ≤ max B sMin := (hX_bdd t ω).2.trans (le_max_left _ _)
      have hmono := multiplicativeDriftPotential_mono hsMin hω (Or.inr (le_max_right B sMin)) hmax
      rwa [multiplicativeDriftPotential_of_pos sMin (hsMin.trans_le (le_max_right B sMin))] at hmono
    rwa [Real.norm_of_nonneg hnn]
  exact ⟨hX_int, hPhi_int⟩

/-- **Bounded Adapted Multiplicative Drift Theorem (almost-sure finiteness)**: derives integrability
automatically from `∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B`. -/
theorem ae_hittingAfter_lt_top_of_multiplicativeDrift_of_bdd {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) {sMin δ B : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_bdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    ∀ᵐ ω ∂μ, hittingAfter X (Set.Iic (0 : ℝ)) 0 ω < ⊤ :=
  ae_hittingAfter_lt_top_of_multiplicativeDrift hX_adp hsMin hδ hX_range
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).1)
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).2)
    hdrift

/-- **Bounded Adapted Multiplicative Drift Theorem (`ℝ≥0∞` expectation bound)**: derives
integrability automatically from `∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B`. -/
theorem lintegral_hittingAfter_le_of_multiplicativeDrift_of_bdd {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) {sMin δ B : ℝ} (hsMin : 0 < sMin)
    (hδ : 0 < δ) (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_bdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ ≤
      ENNReal.ofReal (δ⁻¹ * ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ) :=
  lintegral_hittingAfter_le_of_multiplicativeDrift hX_adp hsMin hδ hX_range
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).1)
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).2)
    hdrift

/-- **Bounded Adapted Multiplicative Drift Theorem (`ℝ`-valued expectation bound)**: derives
integrability automatically from `∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B`. -/
theorem toReal_lintegral_hittingAfter_le_of_multiplicativeDrift_of_bdd {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) {sMin δ B : ℝ} (hsMin : 0 < sMin)
    (hδ : 0 < δ) (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_bdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ).toReal ≤
      δ⁻¹ * ∫ ω, multiplicativeDriftPotential sMin (X 0 ω) ∂μ :=
  toReal_lintegral_hittingAfter_le_of_multiplicativeDrift hX_adp hsMin hδ hX_range
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).1)
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).2)
    hdrift

/-- **Bounded Adapted Multiplicative Drift Theorem (`ℝ≥0∞` pointwise initial-state bound)**:
derives integrability automatically from `∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B`. -/
theorem lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift_of_bdd {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) {sMin δ B s₀ : ℝ} (hsMin : 0 < sMin)
    (hδ : 0 < δ) (hs₀ : sMin ≤ s₀) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = s₀)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_bdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ ≤
      ENNReal.ofReal ((1 + Real.log (s₀ / sMin)) / δ) :=
  lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift hX_adp hsMin hδ hs₀ hX0 hX_range
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).1)
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).2)
    hdrift

/-- **Bounded Adapted Multiplicative Drift Theorem (pointwise initial-state bound)**: derives
integrability automatically from `∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B`. -/
theorem toReal_lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift_of_bdd {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X) {sMin δ B s₀ : ℝ} (hsMin : 0 < sMin)
    (hδ : 0 < δ) (hs₀ : sMin ≤ s₀) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = s₀)
    (hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ sMin ≤ X t ω)
    (hX_bdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B)
    (hdrift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[μ]
      {ω | sMin ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ).toReal ≤
      (1 + Real.log (s₀ / sMin)) / δ :=
  toReal_lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift hX_adp hsMin hδ hs₀ hX0
    hX_range
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).1)
    (fun t ↦ (integrable_X_and_potential_of_bdd hX_adp hsMin hX_range hX_bdd t).2)
    hdrift

end AdaptedDrift

/-! ### 3. Markov chain multiplicative drift specialization -/

section MarkovChainDrift

private lemma markov_hittingAfter_eq {S : Type*} {V : S → ℝ} {sMin : ℝ} (hsMin : 0 < sMin)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (ω : ℕ → S) :
    hittingAfter (fun t (ω' : ℕ → S) ↦ V (ω' t)) (Set.Iic (0 : ℝ)) 0 ω =
      hittingAfter (fun t (ω' : ℕ → S) ↦ ω' t) A 0 ω := by
  classical
  have hmem : ∀ t : ℕ, (V (ω t) ≤ 0) ↔ (ω t ∈ A) := fun t ↦ by
    rw [hA (ω t)]
    rcases hV_range (ω t) with h0 | hle
    · simp [h0]
    · have hpos : 0 < V (ω t) := hsMin.trans_le hle
      simp [not_le.mpr hpos, hpos.ne']
  simp_rw [hittingAfter_def]
  have hs : {i : ℕ | 0 ≤ i ∧ V (ω i) ∈ Set.Iic (0 : ℝ)} = {i : ℕ | 0 ≤ i ∧ ω i ∈ A} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, hmem]
  have hex : (∃ j, 0 ≤ j ∧ V (ω j) ∈ Set.Iic (0 : ℝ)) ↔ (∃ j, 0 ≤ j ∧ ω j ∈ A) := by
    simp only [Set.mem_Iic]
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ hmem j
  rw [hs]
  split_ifs <;> first
    | rfl
    | exact absurd (hex.mp ‹_›) ‹_›
    | exact absurd (hex.mpr ‹_›) ‹_›

private lemma integrable_of_measurable_bounded {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] {V : S → ℝ} (hV_meas : Measurable V)
    {B : ℝ} (hV_nn : ∀ x, 0 ≤ V x) (hV_le : ∀ x, V x ≤ B) :
    Integrable V ν :=
  Integrable.of_bound hV_meas.stronglyMeasurable.aestronglyMeasurable (max B 0)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hV_nn y)]
      exact (hV_le y).trans (le_max_left _ _))

private lemma markov_drift_setup {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {V : S → ℝ} (hV_meas : Measurable V)
    {sMin δ B : ℝ} (hsMin : 0 < sMin)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) (hV_le : ∀ x, V x ≤ B)
    {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) (x : S) :
    let P := markovChainLaw (Measure.dirac x) κ
    let X : ℕ → (ℕ → S) → ℝ := fun t ω ↦ V (ω t)
    StronglyAdapted (Filtration.piLE (X := fun _ : ℕ ↦ S)) X ∧
      (∀ t, ∀ᵐ ω ∂P, X t ω = 0 ∨ sMin ≤ X t ω) ∧
      (∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B) ∧
      (∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[P]
        {ω | sMin ≤ X t ω}.indicator
          (P[fun ω ↦ X t ω - X (t + 1) ω | Filtration.piLE t])) := by
  intro P X
  have hV_nn : ∀ y, 0 ≤ V y := fun y ↦ by
    rcases hV_range y with h0 | hle
    · rw [h0]
    · exact hsMin.le.trans hle
  have hX_adp : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ ↦ S)) X := fun t ↦
    (hV_meas.comp (Filtration.adapted_piLE t)).stronglyMeasurable
  have hX_range : ∀ t, ∀ᵐ ω ∂P, X t ω = 0 ∨ sMin ≤ X t ω := fun t ↦
    ae_of_all P fun ω ↦ hV_range (ω t)
  have hX_bdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ B := fun t ω ↦ ⟨hV_nn (ω t), hV_le (ω t)⟩
  have hX_drift : ∀ t, {ω | sMin ≤ X t ω}.indicator (fun ω ↦ δ * X t ω) ≤ᵐ[P]
      {ω | sMin ≤ X t ω}.indicator (P[fun ω ↦ X t ω - X (t + 1) ω | Filtration.piLE t]) := by
    intro t
    let f : (ℕ → S) → ℝ := fun y ↦ V (y 0) - V (y 1)
    have hf_meas : Measurable f :=
      (hV_meas.comp (measurable_pi_apply 0)).sub (hV_meas.comp (measurable_pi_apply 1))
    have hf_bdd : ∀ y : ℕ → S, ‖f y‖ ≤ 2 * max B 0 := fun y ↦ by
      have h0 : ‖V (y 0)‖ ≤ max B 0 := by
        rw [Real.norm_of_nonneg (hV_nn (y 0))]
        exact (hV_le (y 0)).trans (le_max_left _ _)
      have h1 : ‖V (y 1)‖ ≤ max B 0 := by
        rw [Real.norm_of_nonneg (hV_nn (y 1))]
        exact (hV_le (y 1)).trans (le_max_left _ _)
      calc ‖V (y 0) - V (y 1)‖ ≤ ‖V (y 0)‖ + ‖V (y 1)‖ := norm_sub_le _ _
        _ ≤ max B 0 + max B 0 := add_le_add h0 h1
        _ = 2 * max B 0 := by ring
    have hf_int : Integrable f (markovChainLaw ((κ ^ t : Kernel S S) ∘ₘ Measure.dirac x) κ) :=
      Integrable.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable (2 * max B 0)
        (Eventually.of_forall hf_bdd)
    have hce_eq := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac x) κ t hf_int
    have hshift : (fun ω ↦ f ((shift S)^[t] ω)) = fun ω ↦ X t ω - X (t + 1) ω := by
      ext ω
      dsimp only [f, X]
      rw [shift_iterate_apply, shift_iterate_apply, zero_add, add_comm 1 t]
    rw [hshift] at hce_eq
    have heval : ∀ z : S, ∫ y, f y ∂markovChainLaw (Measure.dirac z) κ =
        V z - ∫ s, V s ∂(κ z) := fun z ↦ by
      let Pz := markovChainLaw (Measure.dirac z) κ
      have h0_int : Integrable (fun y : ℕ → S ↦ V (y 0)) Pz :=
        integrable_of_measurable_bounded Pz (hV_meas.comp (measurable_pi_apply 0))
          (fun y ↦ hV_nn (y 0)) (fun y ↦ hV_le (y 0))
      have h1_int : Integrable (fun y : ℕ → S ↦ V (y 1)) Pz :=
        integrable_of_measurable_bounded Pz (hV_meas.comp (measurable_pi_apply 1))
          (fun y ↦ hV_nn (y 1)) (fun y ↦ hV_le (y 1))
      have hI0 : ∫ y, V (y 0) ∂Pz = V z := by
        rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply 0) hV_meas.stronglyMeasurable,
          markovChainLaw_map_eval_zero, integral_dirac' _ _ hV_meas.stronglyMeasurable]
      have hI1 : ∫ y, V (y 1) ∂Pz = ∫ s, V s ∂(κ z) := by
        have hmap1 : Pz.map (fun y : ℕ → S ↦ y 1) = κ z := by
          rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]
        rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply 1) hV_meas.stronglyMeasurable,
          hmap1]
      rw [integral_sub h0_int h1_int, hI0, hI1]
    filter_upwards [hce_eq] with ω hω
    by_cases hmem : sMin ≤ X t ω
    · have hnotmem : ω t ∉ A := by
        rw [hA]
        exact (hsMin.trans_le hmem).ne'
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hω, heval (ω t)]
      exact hdrift (ω t) hnotmem
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  exact ⟨hX_adp, hX_range, hX_bdd, hX_drift⟩

/-- **Markov chain Multiplicative Drift Theorem (almost-sure hitting finiteness)**: for a Markov
kernel `κ : Kernel S S`, measurable potential `V : S → ℝ` taking values in `{0} ∪ [sMin, ∞)` and
bounded above by `B`, and target `A` with `x ∈ A ↔ V x = 0`, if `δ * V x ≤ V x - ∫ y, V y ∂(κ x)`
for all `x ∉ A`, then paths started from any state `x` almost surely enter `A`. -/
theorem Kernel.ae_hittingAfter_lt_top_of_multiplicativeDrift {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {V : S → ℝ} (hV_meas : Measurable V)
    {sMin δ B : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) (hV_le : ∀ x, V x ≤ B)
    {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) (x : S) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      hittingAfter (fun n ω ↦ ω n) A 0 ω < ⊤ := by
  obtain ⟨hX_adp, hX_range, hX_bdd, hX_drift⟩ :=
    markov_drift_setup κ hV_meas hsMin hV_range hV_le hA hdrift x
  have hae := ae_hittingAfter_lt_top_of_multiplicativeDrift_of_bdd hX_adp hsMin hδ hX_range
    hX_bdd hX_drift
  filter_upwards [hae] with ω hω
  rwa [← markov_hittingAfter_eq hsMin hV_range hA ω]

/-- **Markov chain Multiplicative Drift Theorem (`ℝ≥0∞` mean hitting time bound)**:
`κ.meanSetHittingTime A x ≤ ENNReal.ofReal (multiplicativeDriftPotential sMin (V x) / δ)`. -/
theorem Kernel.meanSetHittingTime_le_ofReal_of_multiplicativeDrift {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {V : S → ℝ} (hV_meas : Measurable V)
    {sMin δ B : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) (hV_le : ∀ x, V x ≤ B)
    {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) (x : S) :
    κ.meanSetHittingTime A x ≤
      ENNReal.ofReal (multiplicativeDriftPotential sMin (V x) / δ) := by
  obtain ⟨hX_adp, hX_range, hX_bdd, hX_drift⟩ :=
    markov_drift_setup κ hV_meas hsMin hV_range hV_le hA hdrift x
  have h := lintegral_hittingAfter_le_of_multiplicativeDrift_of_bdd hX_adp hsMin hδ hX_range
    hX_bdd hX_drift
  have hcongr : ∫ ω, multiplicativeDriftPotential sMin (V (ω 0))
        ∂markovChainLaw (Measure.dirac x) κ =
      multiplicativeDriftPotential sMin (V x) := by
    let ΦV : S → ℝ := fun y ↦ multiplicativeDriftPotential sMin (V y)
    have hsm : StronglyMeasurable ΦV :=
      ((measurable_multiplicativeDriftPotential sMin).comp hV_meas).stronglyMeasurable
    have him := integral_map_of_stronglyMeasurable (μ := markovChainLaw (Measure.dirac x) κ)
      (φ := fun ω : ℕ → S ↦ ω 0) (measurable_pi_apply 0) hsm
    rw [markovChainLaw_map_eval_zero, integral_dirac' _ _ hsm] at him
    exact him.symm
  rw [hcongr, ← div_eq_inv_mul] at h
  rw [κ.meanSetHittingTime_def]
  have heq : (fun ω : ℕ → S ↦
      ENat.toENNReal (hittingAfter (fun t (ω' : ℕ → S) ↦ V (ω' t)) (Set.Iic (0 : ℝ)) 0 ω)) =
      fun ω : ℕ → S ↦ ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 ω) := by
    ext ω
    rw [markov_hittingAfter_eq hsMin hV_range hA ω]
  rw [← heq]
  exact h

/-- **Markov chain Multiplicative Drift Theorem (finiteness of mean hitting time)**:
`κ.meanSetHittingTime A x < ⊤`. -/
theorem Kernel.meanSetHittingTime_lt_top_of_multiplicativeDrift {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {V : S → ℝ} (hV_meas : Measurable V)
    {sMin δ B : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) (hV_le : ∀ x, V x ≤ B)
    {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) (x : S) :
    κ.meanSetHittingTime A x < ⊤ :=
  (Kernel.meanSetHittingTime_le_ofReal_of_multiplicativeDrift κ hV_meas hsMin hδ hV_range hV_le hA
    hdrift x).trans_lt ENNReal.ofReal_lt_top

/-- **Markov chain Multiplicative Drift Theorem (`ℝ`-valued mean hitting time bound)**:
`(κ.meanSetHittingTime A x).toReal ≤ (if V x ≤ 0 then 0 else 1 + Real.log (V x / sMin)) / δ`. -/
theorem Kernel.meanSetHittingTime_le_of_multiplicativeDrift {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {V : S → ℝ} (hV_meas : Measurable V)
    {sMin δ B : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) (hV_le : ∀ x, V x ≤ B)
    {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) (x : S) :
    (κ.meanSetHittingTime A x).toReal ≤
      (if V x ≤ 0 then 0 else 1 + Real.log (V x / sMin)) / δ := by
  have h := Kernel.meanSetHittingTime_le_ofReal_of_multiplicativeDrift κ hV_meas hsMin hδ hV_range
    hV_le hA hdrift x
  have hnn : 0 ≤ multiplicativeDriftPotential sMin (V x) / δ :=
    div_nonneg (multiplicativeDriftPotential_nonneg hsMin (hV_range x)) hδ.le
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hnn, multiplicativeDriftPotential_def] at hto

/-- **Markov chain Multiplicative Drift Theorem outside `A`**: for `x ∉ A`,
`(κ.meanSetHittingTime A x).toReal ≤ (1 + Real.log (V x / sMin)) / δ`. -/
theorem Kernel.meanSetHittingTime_le_of_multiplicativeDrift_of_notMem {S : Type*}
    [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] {V : S → ℝ} (hV_meas : Measurable V)
    {sMin δ B : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) (hV_le : ∀ x, V x ≤ B)
    {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) {x : S} (hx : x ∉ A) :
    (κ.meanSetHittingTime A x).toReal ≤ (1 + Real.log (V x / sMin)) / δ := by
  have h := Kernel.meanSetHittingTime_le_of_multiplicativeDrift κ hV_meas hsMin hδ hV_range hV_le
    hA hdrift x
  have hVx_pos : 0 < V x := hsMin.trans_le ((hV_range x).resolve_left (mt (hA x).mpr hx))
  simpa only [not_le.mpr hVx_pos, ↓reduceIte] using h

/-- **Finite-state Markov chain Multiplicative Drift Theorem (`ℝ≥0∞` bound)**: automatic
upper-bound specialization when `S` is finite, requiring no explicit potential ceiling `B`. -/
theorem Kernel.meanSetHittingTime_le_ofReal_of_multiplicativeDrift_of_finite {S : Type*}
    [MeasurableSpace S] [Finite S] (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hV_meas : Measurable V) {sMin δ : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) (x : S) :
    κ.meanSetHittingTime A x ≤
      ENNReal.ofReal (multiplicativeDriftPotential sMin (V x) / δ) := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max V
  exact Kernel.meanSetHittingTime_le_ofReal_of_multiplicativeDrift κ hV_meas hsMin hδ hV_range hx₀
    hA hdrift x

/-- **Finite-state Markov chain Multiplicative Drift Theorem (finiteness)**: automatic finiteness
`κ.meanSetHittingTime A x < ⊤` when `S` is finite. -/
theorem Kernel.meanSetHittingTime_lt_top_of_multiplicativeDrift_of_finite {S : Type*}
    [MeasurableSpace S] [Finite S] (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hV_meas : Measurable V) {sMin δ : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) (x : S) :
    κ.meanSetHittingTime A x < ⊤ :=
  (Kernel.meanSetHittingTime_le_ofReal_of_multiplicativeDrift_of_finite κ hV_meas hsMin hδ hV_range
    hA hdrift x).trans_lt ENNReal.ofReal_lt_top

/-- **Finite-state Markov chain Multiplicative Drift Theorem**: automatic upper-bound specialization
when `S` is finite, requiring no explicit potential ceiling `B`. -/
theorem Kernel.meanSetHittingTime_le_of_multiplicativeDrift_of_finite {S : Type*}
    [MeasurableSpace S] [Finite S] (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hV_meas : Measurable V) {sMin δ : ℝ} (hsMin : 0 < sMin) (hδ : 0 < δ)
    (hV_range : ∀ x, V x = 0 ∨ sMin ≤ V x) {A : Set S} (hA : ∀ x, x ∈ A ↔ V x = 0)
    (hdrift : ∀ x ∉ A, δ * V x ≤ V x - ∫ y, V y ∂(κ x)) (x : S) :
    (κ.meanSetHittingTime A x).toReal ≤
      (if V x ≤ 0 then 0 else 1 + Real.log (V x / sMin)) / δ := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max V
  exact Kernel.meanSetHittingTime_le_of_multiplicativeDrift κ hV_meas hsMin hδ hV_range hx₀ hA
    hdrift x

end MarkovChainDrift

/-! ### 4. Nontrivial witnesses and sharpness of the `+ 1` additive term -/

section Witnesses

/-- **Positive deterministic halving witness on `Fin 8`**: the deterministic halving kernel
`x ↦ x / 2` satisfies the multiplicative drift hypotheses with `V x = x.val`, `sMin = 1`, and
`δ = 1 / 2`, hits `{0}` from `7` in exact expected time `3`, and satisfies the drift bound
`3 ≤ (1 + Real.log (7 / 1)) / (1 / 2)`. -/
theorem exists_halvingChain_fin8_multiplicativeDrift :
    ∃ (κ : Kernel (Fin 8) (Fin 8)) (_ : IsMarkovKernel κ),
      (∀ x : Fin 8, κ x = Measure.dirac ⟨x.val / 2, by omega⟩) ∧
      let V : Fin 8 → ℝ := fun x ↦ (x.val : ℝ)
      Measurable V ∧ (∀ x, V x = 0 ∨ (1 : ℝ) ≤ V x) ∧
        (∀ x ∉ ({0} : Set (Fin 8)), (1 / 2 : ℝ) * V x ≤ V x - ∫ y, V y ∂(κ x)) ∧
        (κ.meanSetHittingTime {0} 7).toReal = 3 ∧
        (κ.meanSetHittingTime {0} 7).toReal ≤ (1 + Real.log (7 / 1)) / (1 / 2) := by
  let f : Fin 8 → Fin 8 := fun x ↦ ⟨x.val / 2, by omega⟩
  have hf : Measurable f := measurable_of_countable f
  let κ : Kernel (Fin 8) (Fin 8) := Kernel.deterministic f hf
  have hκ_eq : ∀ x : Fin 8, κ x = Measure.dirac ⟨x.val / 2, by omega⟩ := fun x ↦
    Kernel.deterministic_apply hf x
  let V : Fin 8 → ℝ := fun x ↦ (x.val : ℝ)
  have hV_meas : Measurable V := measurable_of_countable V
  have hV_range : ∀ x, V x = 0 ∨ (1 : ℝ) ≤ V x := fun x ↦ by
    rcases eq_or_ne x.val 0 with h0 | hne
    · left
      simp [V, h0]
    · right
      have h1 : 1 ≤ x.val := Nat.pos_of_ne_zero hne
      have h1_r : (1 : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast h1
      exact h1_r
  have hdrift : ∀ x ∉ ({0} : Set (Fin 8)),
      (1 / 2 : ℝ) * V x ≤ V x - ∫ y, V y ∂(κ x) := fun x _ ↦ by
    rw [Kernel.deterministic_apply, integral_dirac' _ _ hV_meas.stronglyMeasurable]
    have hmul : 2 * (x.val / 2) ≤ x.val := Nat.mul_div_le x.val 2
    have hmul_r : (2 : ℝ) * ((x.val / 2 : ℕ) : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast hmul
    dsimp only [V, f]
    linarith
  have hstep : ∀ x : Fin 8, x ≠ 0 →
      κ.meanSetHittingTime {0} x = 1 + κ.meanSetHittingTime {0} (f x) := fun x hx ↦ by
    rw [κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton 0)
        (Set.mem_singleton_iff.not.mpr hx),
      Kernel.deterministic_apply,
      lintegral_dirac' (f x) (κ.measurable_meanSetHittingTime (measurableSet_singleton 0))]
  have h0 : κ.meanSetHittingTime {0} 0 = 0 :=
    κ.meanSetHittingTime_eq_zero_of_mem (measurableSet_singleton 0) rfl
  have h1 : κ.meanSetHittingTime {0} 1 = 1 := by
    rw [hstep 1 (by decide), show f 1 = 0 by decide, h0, add_zero]
  have h3 : κ.meanSetHittingTime {0} 3 = 2 := by
    rw [hstep 3 (by decide), show f 3 = 1 by decide, h1, one_add_one_eq_two]
  have h7 : κ.meanSetHittingTime {0} 7 = 3 := by
    rw [hstep 7 (by decide), show f 7 = 3 by decide, h3]
    norm_num
  have hbound := Kernel.meanSetHittingTime_le_of_multiplicativeDrift_of_finite κ hV_meas zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) hV_range
    (fun x ↦ ⟨fun hx ↦ by rw [Set.mem_singleton_iff.mp hx]; simp [V],
      fun hx ↦ Fin.ext (by simpa [V] using hx)⟩)
    hdrift 7
  have hV7 : V 7 = 7 := by simp [V]
  have hto : (κ.meanSetHittingTime {0} 7).toReal = 3 := by simp [h7]
  refine ⟨κ, inferInstance, hκ_eq, hV_meas, hV_range, hdrift, hto, ?_⟩
  rw [hV7] at hbound
  split_ifs at hbound with hle
  · norm_num at hle
  · simpa using hbound

/-- **Positive deterministic halving witness on `ℕ`**: for any positive starting state `n₀ : ℕ`
with `1 ≤ n₀`, the deterministic halving trajectory `X t _ := (fun n ↦ n / 2)^[t] n₀` satisfies
all adapted multiplicative drift hypotheses with `sMin = 1`, `δ = 1 / 2`, and `B = n₀`, yielding
`(∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic 0) 0 ω) ∂μ).toReal ≤
  (1 + Real.log n₀) / (1 / 2)`. -/
theorem exists_halvingProcess_nat_multiplicativeDrift (n₀ : ℕ) (hn₀ : 1 ≤ n₀) :
    let μ : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊥
    let X : ℕ → Unit → ℝ := fun t _ ↦ (((fun n : ℕ ↦ n / 2)^[t] n₀ : ℕ) : ℝ)
    StronglyAdapted ℱ X ∧ (∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ (1 : ℝ) ≤ X t ω) ∧
      (∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ (n₀ : ℝ)) ∧
      (∀ t, {ω | (1 : ℝ) ≤ X t ω}.indicator (fun ω ↦ (1 / 2 : ℝ) * X t ω) ≤ᵐ[μ]
        {ω | (1 : ℝ) ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t])) ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω) ∂μ).toReal ≤
        (1 + Real.log ((n₀ : ℝ) / 1)) / (1 / 2) := by
  let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊥
  let step : ℕ → ℕ := fun n ↦ n / 2
  let X : ℕ → Unit → ℝ := fun t _ ↦ ((step^[t] n₀ : ℕ) : ℝ)
  have hX_adp : StronglyAdapted ℱ X := fun _ ↦ stronglyMeasurable_const
  have hX_range : ∀ t, ∀ᵐ ω ∂μ, X t ω = 0 ∨ (1 : ℝ) ≤ X t ω := fun t ↦
    ae_of_all μ fun _ ↦ by
      rcases eq_or_ne (step^[t] n₀) 0 with h0 | hne
      · left
        simp [X, h0]
      · right
        have h1 : 1 ≤ step^[t] n₀ := Nat.pos_of_ne_zero hne
        exact Nat.one_le_cast.mpr h1
  have hstep_le : ∀ t, step^[t] n₀ ≤ n₀ := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.div_le_self _ 2).trans ih
  have hX_bdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ (n₀ : ℝ) := fun t _ ↦
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hstep_le t)⟩
  have hdrift : ∀ t, {ω | (1 : ℝ) ≤ X t ω}.indicator (fun ω ↦ (1 / 2 : ℝ) * X t ω) ≤ᵐ[μ]
      {ω | (1 : ℝ) ≤ X t ω}.indicator (μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t]) := fun t ↦ by
    have hconst : μ[fun ω ↦ X t ω - X (t + 1) ω | ℱ t] =
        fun _ ↦ ((step^[t] n₀ : ℕ) : ℝ) - ((step^[t + 1] n₀ : ℕ) : ℝ) := by
      dsimp only [X]
      exact condExp_const (m := ℱ t) (μ := μ) (ℱ.le t)
        (((step^[t] n₀ : ℕ) : ℝ) - ((step^[t + 1] n₀ : ℕ) : ℝ))
    refine ae_of_all μ fun ω ↦ ?_
    by_cases hmem : (1 : ℝ) ≤ X t ω
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hconst]
      have hmul : 2 * (step^[t + 1] n₀) ≤ step^[t] n₀ := by
        rw [Function.iterate_succ_apply']
        exact Nat.mul_div_le _ 2
      have hmul_r : (2 : ℝ) * ((step^[t + 1] n₀ : ℕ) : ℝ) ≤ ((step^[t] n₀ : ℕ) : ℝ) := by
        exact_mod_cast hmul
      dsimp only [X]
      linarith
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hn₀_r : (1 : ℝ) ≤ ((step^[0] n₀ : ℕ) : ℝ) := by
    simpa only [Function.iterate_zero_apply] using Nat.one_le_cast.mpr hn₀
  have hbd := toReal_lintegral_hittingAfter_le_of_ae_eq_of_multiplicativeDrift_of_bdd
    (μ := μ) hX_adp zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    hn₀_r (ae_of_all μ fun _ ↦ rfl) hX_range hX_bdd hdrift
  exact ⟨hX_adp, hX_range, hX_bdd, hdrift, hbd⟩

/-- **Sharpness witness on `Fin 2`**: for the two-state chain with `P(0 → 0) = 1` and
`P(1 → 0) = P(1 → 1) = 1 / 2`, potential `V x = x.val`, threshold `sMin = 1`, and `δ = 1 / 2`,
the Multiplicative Drift Theorem holds with exact equality `(κ.meanSetHittingTime {0} 1).toReal = 2
= (1 + Real.log (1 / 1)) / (1 / 2)`, strictly exceeding `Real.log (1 / 1) / (1 / 2) = 0`. Thus
the `+ 1` additive term in the drift bound cannot be omitted. -/
theorem exists_fin2_multiplicativeDrift_sharpness :
    ∃ (κ : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel κ),
      let V : Fin 2 → ℝ := fun x ↦ (x.val : ℝ)
      Measurable V ∧ (∀ x, V x = 0 ∨ (1 : ℝ) ≤ V x) ∧
        (∀ x ∉ ({0} : Set (Fin 2)), (1 / 2 : ℝ) * V x ≤ V x - ∫ y, V y ∂(κ x)) ∧
        (κ.meanSetHittingTime {0} 1).toReal = (1 + Real.log (1 / 1)) / (1 / 2) ∧
        Real.log (1 / 1) / (1 / 2) < (κ.meanSetHittingTime {0} 1).toReal := by
  let μ₀ : Measure (Fin 2) := Measure.dirac 0
  let μ₁ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  let κ : Kernel (Fin 2) (Fin 2) :=
    { toFun := fun x ↦ if x = 0 then μ₀ else μ₁
      measurable' := measurable_of_countable _ }
  have hκ : IsMarkovKernel κ := ⟨fun x ↦ ⟨by
    change (if x = 0 then μ₀ else μ₁) Set.univ = 1
    by_cases hx : x = 0
    · simp [μ₀, hx]
    · simp [μ₁, hx, ENNReal.inv_two_add_inv_two]⟩⟩
  let V : Fin 2 → ℝ := fun x ↦ (x.val : ℝ)
  have hV_meas : Measurable V := measurable_of_countable V
  have hV_range : ∀ x, V x = 0 ∨ (1 : ℝ) ≤ V x := fun x ↦ by
    fin_cases x
    · left; simp [V]
    · right; simp [V]
  have hκ1 : κ 1 = μ₁ := by simp [κ]
  have hhalf_toReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hdrift : ∀ x ∉ ({0} : Set (Fin 2)),
      (1 / 2 : ℝ) * V x ≤ V x - ∫ y, V y ∂(κ x) := fun x hx ↦ by
    have hx1 : x = 1 := by
      fin_cases x
      · exact absurd rfl hx
      · rfl
    subst hx1
    have hV0 : V 0 = 0 := by simp [V]
    have hV1 : V 1 = 1 := by simp [V]
    have hV_int0 : Integrable V ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
      (integrable_dirac' hV_meas.stronglyMeasurable (by simp)).smul_measure hhalf_ne_top
    have hV_int1 : Integrable V ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
      (integrable_dirac' hV_meas.stronglyMeasurable (by simp)).smul_measure hhalf_ne_top
    have hint : ∫ y, V y ∂(κ 1) = 1 / 2 := by
      rw [hκ1]
      dsimp only [μ₁]
      rw [integral_add_measure hV_int0 hV_int1,
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hV_meas.stronglyMeasurable,
        integral_dirac' _ _ hV_meas.stronglyMeasurable,
        hV0, hV1, hhalf_toReal, smul_eq_mul, smul_eq_mul]
      norm_num
    rw [hint, hV1]
    norm_num
  have hmean_eq : κ.meanSetHittingTime {0} 1 = 2 := by
    let g : Fin 2 → ℝ≥0∞ := fun x ↦ if x = 0 then 0 else 2
    have hfin : ∀ x, g x ≠ ⊤ := fun x ↦ by
      by_cases hx : x = 0 <;> simp [g, hx]
    have hzero : ∀ x ∈ ({0} : Set (Fin 2)), g x = 0 := fun x hx ↦ by
      simp [g, Set.mem_singleton_iff.mp hx]
    have heq : ∀ x ∉ ({0} : Set (Fin 2)), g x = 1 + ∫⁻ y, g y ∂(κ x) := fun x hx ↦ by
      fin_cases x
      · exact absurd rfl hx
      · change g 1 = 1 + ∫⁻ y, g y ∂μ₁
        dsimp only [μ₁]
        have hg_meas : Measurable g := measurable_of_countable g
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac' _ hg_meas, lintegral_dirac' _ hg_meas]
        simp only [g, ↓reduceIte, Fin.isValue, one_ne_zero, smul_eq_mul, mul_zero, zero_add]
        have hhalf2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
          simpa [one_div] using ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
        rw [hhalf2, one_add_one_eq_two]
    have hreach : ∀ x : Fin 2, ∃ n, 0 < (κ ^ n) x {0} := fun x ↦ by
      refine ⟨1, ?_⟩
      rw [pow_one]
      fin_cases x <;> simp [κ, μ₀, μ₁]
    have hres := κ.eq_meanSetHittingTime_of_finite (measurableSet_singleton 0)
      (measurable_of_countable g) hfin hzero heq hreach 1
    simpa [g] using hres.symm
  have htoReal : (κ.meanSetHittingTime {0} 1).toReal = 2 := by simp [hmean_eq]
  refine ⟨κ, hκ, hV_meas, hV_range, hdrift, ?_, ?_⟩
  · rw [htoReal, div_self (one_ne_zero), Real.log_one, add_zero]
    norm_num
  · rw [htoReal, div_self (one_ne_zero), Real.log_one, zero_div]
    norm_num

/-- **General `[Nontrivial S]` sharpness witness for the `+ 1` additive term**: on every
nontrivial measurable space with measurable singletons and for every drift parameter `0 < δ ≤ 1`,
there exist a Markov kernel `κ`, distinct states `a ≠ b`, and a measurable potential `V` satisfying
the multiplicative drift hypotheses with `sMin = 1`, `V b = 1`, and
`(κ.meanSetHittingTime {a} b).toReal = (1 + Real.log (1 / 1)) / δ = 1 / δ`, strictly exceeding
`Real.log (1 / 1) / δ = 0`. -/
theorem exists_nontrivial_multiplicativeDrift_sharpness (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (a b : S) (V : S → ℝ),
      a ≠ b ∧ Measurable V ∧ V a = 0 ∧ V b = 1 ∧ (∀ x, V x = 0 ∨ (1 : ℝ) ≤ V x) ∧
        (∀ x ∉ ({a} : Set S), δ * V x ≤ V x - ∫ y, V y ∂(κ x)) ∧
        (κ.meanSetHittingTime {a} b).toReal = (1 + Real.log (1 / 1)) / δ ∧
        Real.log (1 / 1) / δ < (κ.meanSetHittingTime {a} b).toReal := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let μa : Measure S := Measure.dirac a
  let μb : Measure S :=
    ENNReal.ofReal δ • Measure.dirac a + ENNReal.ofReal (1 - δ) • Measure.dirac b
  let κ : Kernel S S :=
    { toFun := fun x ↦ if x = a then μa else μb
      measurable' := Measurable.ite (measurableSet_singleton a) measurable_const measurable_const }
  have hmass_b : ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) = 1 := by
    rw [← ENNReal.ofReal_add hδ0.le (sub_nonneg.mpr hδ1), add_sub_cancel, ENNReal.ofReal_one]
  have hκ : IsMarkovKernel κ := ⟨fun x ↦ ⟨by
    change (if x = a then μa else μb) Set.univ = 1
    by_cases hx : x = a <;> simp [μa, μb, hx, hmass_b]⟩⟩
  let V : S → ℝ := fun x ↦ if x = a then 0 else 1
  have hV_meas : Measurable V :=
    Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
  have hV_range : ∀ x, V x = 0 ∨ (1 : ℝ) ≤ V x := fun x ↦ by
    by_cases hx : x = a <;> simp [V, hx]
  have hκ_ne : ∀ {x : S}, x ≠ a → κ x = μb := fun hx ↦ by simp [κ, hx]
  have hV_int_smul : ∀ (c : ℝ≥0∞) (_hc : c ≠ ⊤) (z : S),
      Integrable V (c • Measure.dirac z) := fun c hc z ↦
    (integrable_dirac' hV_meas.stronglyMeasurable (by simp)).smul_measure hc
  have hdrift : ∀ x ∉ ({a} : Set S), δ * V x ≤ V x - ∫ y, V y ∂(κ x) := fun x hx ↦ by
    have hxa : x ≠ a := Set.mem_singleton_iff.not.mp hx
    rw [hκ_ne hxa]
    have hint : ∫ y, V y ∂μb = 1 - δ := by
      dsimp only [μb]
      rw [integral_add_measure (hV_int_smul _ ENNReal.ofReal_ne_top a)
          (hV_int_smul _ ENNReal.ofReal_ne_top b),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hV_meas.stronglyMeasurable,
        integral_dirac' _ _ hV_meas.stronglyMeasurable]
      simp only [V, ↓reduceIte, hab.symm, ENNReal.toReal_ofReal hδ0.le,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1), smul_eq_mul, mul_zero, mul_one, zero_add]
    have hVx : V x = 1 := by simp [V, hxa]
    rw [hint, hVx]
    linarith
  have hV_le1 : ∀ y, V y ≤ (1 : ℝ) := fun y ↦ by
    by_cases hy : y = a <;> simp [V, hy]
  have hhit : ∀ x, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      hittingAfter (fun n ω ↦ ω n) {a} 0 ω ≠ ⊤ := fun x ↦
    (Kernel.ae_hittingAfter_lt_top_of_multiplicativeDrift κ hV_meas zero_lt_one hδ0 hV_range
      hV_le1 (fun y ↦ by by_cases hy : y = a <;> simp [V, hy]) hdrift x).mono fun _ h ↦ h.ne
  let g : S → ℝ≥0∞ := fun x ↦ if x = a then 0 else ENNReal.ofReal (1 / δ)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
  have hg_step : ∀ x ∉ ({a} : Set S), g x = 1 + ∫⁻ y, g y ∂(κ x) := fun x hx ↦ by
    have hxa : x ≠ a := Set.mem_singleton_iff.not.mp hx
    rw [hκ_ne hxa]
    dsimp only [μb]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hg_meas, lintegral_dirac' _ hg_meas]
    simp only [g, ↓reduceIte, hab.symm, hxa, smul_eq_mul, mul_zero, zero_add]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg (sub_nonneg.mpr hδ1) (by positivity))]
    congr 1
    field_simp [hδ0.ne']
    ring
  have hg_eq := κ.eq_meanSetHittingTime_of_bounded (measurableSet_singleton a) hg_meas
    (M := ENNReal.ofReal (1 / δ)) ENNReal.ofReal_ne_top
    (fun x ↦ by by_cases hx : x = a <;> simp [g, hx])
    (fun x hx ↦ by simp [g, Set.mem_singleton_iff.mp hx]) hg_step hhit b
  have hmean_b : κ.meanSetHittingTime {a} b = ENNReal.ofReal (1 / δ) := by
    simpa [g, hab.symm] using hg_eq.symm
  have htoReal : (κ.meanSetHittingTime {a} b).toReal = 1 / δ := by
    rw [hmean_b, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨κ, hκ, a, b, V, hab, hV_meas, by simp [V], by simp [V, hab.symm], hV_range, hdrift,
    ?_, ?_⟩
  · rw [htoReal, div_self one_ne_zero, Real.log_one, add_zero]
  · rw [htoReal, div_self one_ne_zero, Real.log_one, zero_div]
    positivity

end Witnesses

end PaperLib.ProbabilityTheory

end
