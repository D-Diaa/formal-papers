module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.OptimalStopping.BrownianExitTimes
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Process.StoppingApproximation

import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
import PaperLib.Probability.StochasticCalculus.GirsanovEnlargement
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable

/-!
# Symmetric Exit Times for Brownian Motion and Single-Step Skorokhod Embedding

Deterministic and random-threshold symmetric exit times `|W_t| ≥ r` for continuous filtered
Brownian motions `hW : IsFilteredPreBrownianReal ℱ W P`: whole-path independence from an
independent $\sigma$-algebra (`indepFun_process_of_indep`), deterministic symmetric exit time
(`symmetricExitTime`) with pathwise bounds, stopping/measurability API, a.s. finiteness,
`E[τ_r] = r ^ 2`, cosine exponential martingale `exp (α ^ 2 / 2 * t) * cos (α * W_t)`, exponential
moment `E[exp (τ_r / (2 * r ^ 2))] ≤ 2`, polynomial moments
`E[τ_r ^ m] ≤ 2 * m! * 2 ^ m * r ^ (2 * m)`, exact scaled-Rademacher stopped law, random-threshold
symmetric exit time (`symmetricRandomExitTime`) via jointly measurable path functionals
(`symExitTimeMeas`, `symExitValMeas`) and Fubini conditioning, and glued-Wiener zero-threshold
sharpness.

## Main declarations

* `PaperLib.ProbabilityTheory.IsFilteredPreBrownianReal.indepFun_process_of_indep`.
* `PaperLib.ProbabilityTheory.symmetricExitTime`, `symmetricExitTime_def`,
  `symmetricExitTime_nonpos`, `symmetricExitTime_neg`, `symmetricExitTime_eq_exitIntervalTime`,
  `symmetricExitTime_le_upperHitTime`, `abs_le_of_le_symmetricExitTime`,
  `symmetricExitTime_spec_of_lt_top`, `isStoppingTime_symmetricExitTime`,
  `measurable_symmetricExitTime`.
* `PaperLib.ProbabilityTheory.IsFilteredPreBrownianReal.ae_symmetricExitTime_lt_top`,
  `integrable_symmetricExitTime`, `integral_symmetricExitTime_eq_sq`, `martingale_exp_mul_cos`,
  `integral_exp_symmetricExitTime_le`, `integrable_pow_symmetricExitTime`,
  `integral_pow_symmetricExitTime_le`, `hasLaw_stoppedValue_symmetricExitTime`.
* `PaperLib.ProbabilityTheory.symmetricRandomExitTime`, `symmetricRandomExitTime_def`,
  `symmetricRandomExitTime_eq_symmetricExitTime`, `isStoppingTime_symmetricRandomExitTime`,
  `measurable_symmetricRandomExitTime`, `symExitTimeMeas`, `symExitValMeas`,
  `PaperLib.ProbabilityTheory.IsFilteredPreBrownianReal.ae_symmetricRandomExitTime_lt_top`,
  `hasLaw_stoppedValue_symmetricRandomExitTime`, `integrable_pow_symmetricRandomExitTime`,
  `integral_pow_symmetricRandomExitTime_le`, `integrable_symmetricRandomExitTime`,
  `integral_symmetricRandomExitTime_eq`.
* `PaperLib.ProbabilityTheory.symmetricExitTime_gluedWienerProcess_zero`.

## References

* J. Obłój, *The Skorokhod embedding problem and its offspring*, Probability Surveys 1 (2004),
  321–392 (DOI: `10.1214/154957804100000060`).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021
  (DOI: `10.1007/978-3-030-61871-1`).
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999
  (DOI: `10.1007/978-3-662-06400-9`).
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1998
  (DOI: `10.1007/978-1-4612-0949-2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Whole-Path Independence from an Independent σ-Algebra -/

namespace IsFilteredPreBrownianReal

section PathIndependence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- If `ℋ` is independent of `⨆ s, ℱ s` and `ξ` is `ℋ`-measurable, then the whole path
`ω ↦ (t ↦ W t ω)` is independent of `ξ`. -/
theorem indepFun_process_of_indep (hW : IsFilteredPreBrownianReal ℱ W P)
    {ℋ : MeasurableSpace Ω} (hInd : Indep (⨆ s, ℱ s) ℋ P)
    {E : Type*} [MeasurableSpace E] {ξ : Ω → E} (hξ : Measurable[ℋ] ξ) :
    IndepFun (fun ω t ↦ W t ω) ξ P := by
  have hW_comap : MeasurableSpace.comap (fun ω t ↦ W t ω) inferInstance ≤ ⨆ s, ℱ s :=
    @Measurable.comap_le _ _ (⨆ s, ℱ s) _ _
      ((@measurable_pi_iff _ _ _ (⨆ s, ℱ s) _ _).mpr
        fun t ↦ (hW.adapted t).mono (le_iSup ℱ t) le_rfl)
  exact (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le hInd hW_comap (@Measurable.comap_le _ _ ℋ _ _ hξ))

end PathIndependence

end IsFilteredPreBrownianReal

/-! ### 2. Deterministic Symmetric Exit Time: Pathwise, Stopping, and Finiteness API -/

section SymmetricExitDef

variable {Ω : Type*}

/-- **Symmetric exit time** `τ_r(ω) = inf {t ≥ 0 : r ≤ |W_t(ω)|}` of a real process `W` from
`(-r, r)`. -/
def symmetricExitTime (W : ℝ≥0 → Ω → ℝ) (r : ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω ↦ |W t ω|) (Ici r) 0

/-- Definitional unfolding of `symmetricExitTime`. -/
theorem symmetricExitTime_def (W : ℝ≥0 → Ω → ℝ) (r : ℝ) :
    symmetricExitTime W r = hittingAfter (fun t ω ↦ |W t ω|) (Ici r) 0 := by rfl

/-- For nonpositive thresholds `r ≤ 0`, `symmetricExitTime W r` stops immediately at `0`. -/
@[simp, grind =]
theorem symmetricExitTime_nonpos (W : ℝ≥0 → Ω → ℝ) {r : ℝ} (hr : r ≤ 0) (ω : Ω) :
    symmetricExitTime W r ω = 0 := by
  rw [symmetricExitTime_def]
  exact le_antisymm (hittingAfter_le_of_mem le_rfl (hr.trans (abs_nonneg _))) bot_le

/-- Negating the process leaves `symmetricExitTime` invariant. -/
@[simp]
theorem symmetricExitTime_neg (W : ℝ≥0 → Ω → ℝ) (r : ℝ) :
    symmetricExitTime (-W) r = symmetricExitTime W r := by
  ext ω; simp [symmetricExitTime_def]

/-- `symmetricExitTime W r` coincides with the two-sided exit time `exitIntervalTime W 0 (-r) r`
from `(-r, r)`. -/
theorem symmetricExitTime_eq_exitIntervalTime (W : ℝ≥0 → Ω → ℝ) (r : ℝ) :
    symmetricExitTime W r = exitIntervalTime W 0 (-r) r := by
  ext ω
  rw [symmetricExitTime_def, exitIntervalTime_def, lowerHitTime_def, upperHitTime_def,
    sub_neg_eq_add, zero_add, sub_zero, hittingAfter_eq_iInf, hittingAfter_eq_iInf,
    hittingAfter_eq_iInf]
  apply le_antisymm
  · refine le_inf (le_iInf fun t ↦ le_iInf fun ht ↦ ?_)
      (le_iInf fun t ↦ le_iInf fun ht ↦ ?_)
    · exact iInf₂_le t ⟨ht.1, mem_Ici.mpr (le_abs.mpr (Or.inr ht.2))⟩
    · exact iInf₂_le t ⟨ht.1, mem_Ici.mpr (le_abs.mpr (Or.inl ht.2))⟩
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    rcases le_abs.mp (mem_Ici.mp ht.2) with hpos | hneg
    · exact inf_le_right.trans (iInf₂_le t ⟨ht.1, hpos⟩)
    · exact inf_le_left.trans (iInf₂_le t ⟨ht.1, hneg⟩)

/-- The symmetric exit time is bounded above by the one-sided upper hitting time. -/
theorem symmetricExitTime_le_upperHitTime (W : ℝ≥0 → Ω → ℝ) (r : ℝ) (ω : Ω) :
    symmetricExitTime W r ω ≤ upperHitTime W 0 r ω := by
  rw [symmetricExitTime_eq_exitIntervalTime, exitIntervalTime_def]
  exact min_le_right _ _

private lemma symmetricExitTime_spec_aux {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {r : ℝ}
    (hcont : Continuous (W · ω)) (h0 : |W 0 ω| ≤ r)
    (hfin : symmetricExitTime W r ω < ⊤) :
    |W ((symmetricExitTime W r ω).untopD 0) ω| = r ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ symmetricExitTime W r ω → |W t ω| ≤ r := by
  rw [symmetricExitTime_def] at hfin ⊢
  obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq hcont.abs hfin.ne
  have huntop : (hittingAfter (fun t ω' ↦ |W t ω'|) (Ici r) 0 ω).untopD 0 = u := by
    rw [hu_eq]; rfl
  have hlt : ∀ t : ℝ≥0, t < u → |W t ω| < r := fun t htu ↦ by
    by_contra hge
    have hhit := hittingAfter_le_of_mem (u := fun t ω' ↦ |W t ω'|)
      (bot_le : (0 : ℝ≥0) ≤ t) (mem_Ici.mpr (not_lt.mp hge))
    exact (WithTop.coe_lt_coe.mpr htu).not_ge (hu_eq ▸ hhit)
  have heq : |W u ω| = r := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ u) with rfl | hu_pos
    · exact le_antisymm h0 hu_mem
    · refine le_antisymm ?_ hu_mem
      have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
      exact le_of_tendsto hcont.abs.continuousAt.continuousWithinAt.tendsto
        (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Iio u) ↦ (hlt t ht).le)
  refine ⟨huntop ▸ heq, fun t ht ↦ ?_⟩
  rw [hu_eq, WithTop.coe_le_coe] at ht
  rcases eq_or_lt_of_le ht with rfl | htu
  · exact heq.le
  · exact (hlt t htu).le

/-- On a continuous path with `|W 0 ω| ≤ r`, whenever `t ≤ symmetricExitTime W r ω`, we have
`|W t ω| ≤ r` (no finiteness assumption needed). -/
theorem abs_le_of_le_symmetricExitTime {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {r : ℝ}
    (hcont : Continuous (W · ω)) (h0 : |W 0 ω| ≤ r)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ symmetricExitTime W r ω) :
    |W t ω| ≤ r := by
  cases hval : symmetricExitTime W r ω with
  | top =>
    by_contra hgt
    have hhit : symmetricExitTime W r ω ≤ t := by
      rw [symmetricExitTime_def]
      exact hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) (mem_Ici.mpr (not_le.mp hgt).le)
    exact WithTop.not_top_le_coe t (hval ▸ hhit)
  | coe u => exact (symmetricExitTime_spec_aux hcont h0 (hval ▸ WithTop.coe_lt_top u)).2 t ht

/-- On a continuous path with `|W 0 ω| ≤ r`, whenever `symmetricExitTime W r ω < ⊤`, the path
hits `|W_τ| = r` at the exit time and satisfies `|W_t| ≤ r` for all `t ≤ τ`. -/
theorem symmetricExitTime_spec_of_lt_top {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {r : ℝ}
    (hcont : Continuous (W · ω)) (h0 : |W 0 ω| ≤ r)
    (hfin : symmetricExitTime W r ω < ⊤) :
    |W ((symmetricExitTime W r ω).untopD 0) ω| = r ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ symmetricExitTime W r ω → |W t ω| ≤ r :=
  symmetricExitTime_spec_aux hcont h0 hfin

end SymmetricExitDef

section SymmetricExitStopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- `symmetricExitTime W r` is an `ℱ`-stopping time whenever `W` is `ℱ`-adapted with everywhere
continuous sample paths. -/
theorem isStoppingTime_symmetricExitTime (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (r : ℝ) : IsStoppingTime ℱ (symmetricExitTime W r) :=
  Adapted.isStoppingTime_hittingAfter_of_isClosed
    (fun t ↦ continuous_abs.measurable.comp (hW t)) (fun ω ↦ (hcont ω).abs) isClosed_Ici 0

/-- Ambient Borel measurability of `symmetricExitTime W r`. -/
@[fun_prop]
theorem measurable_symmetricExitTime (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (r : ℝ) : Measurable (symmetricExitTime W r) :=
  TauCeti.Probability.measurable_hittingAfter_Ici
    (fun t ↦ continuous_abs.measurable.comp (hW t)) (fun ω ↦ (hcont ω).abs) r

end SymmetricExitStopping

namespace IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Almost-sure finiteness of `symmetricExitTime W r` for any continuous filtered pre-Brownian
motion starting at `0`. -/
theorem ae_symmetricExitTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (r : ℝ) :
    ∀ᵐ ω ∂P, symmetricExitTime W r ω < ⊤ := by
  rcases le_or_gt r 0 with hr | hr
  · exact Eventually.of_forall fun ω ↦ by
      rw [symmetricExitTime_nonpos W hr ω]; exact WithTop.coe_lt_top 0
  · exact (ae_upperHitTime_lt_top hW hcont h0 hr.le).mono fun ω hω ↦
      (symmetricExitTime_le_upperHitTime W r ω).trans_lt hω

end IsFilteredPreBrownianReal

/-! ### 3. Jointly Measurable Path Representation, Moments, Cosine Martingale, and Stopped Law -/

section MeasurablePathRep

private def dyadPoint (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private lemma dyadPoint_strictMono (n : ℕ) : StrictMono (dyadPoint n) := fun _ _ hab ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma dyadicCeilTime_mem_range_of_ne_top (n : ℕ) {u : WithTop ℝ≥0} (hu : u ≠ ⊤) :
    ∃ k : ℕ, dyadicCeilTime n u = (dyadPoint n k : WithTop ℝ≥0) := by
  cases u with
  | top => exact absurd rfl hu
  | coe r => exact ⟨⌈r * 2 ^ n⌉₊, dyadicCeilTime_coe n r⟩

private lemma dyadicCeilTime_untopD_tendsto (u : WithTop ℝ≥0) :
    Tendsto (fun n ↦ (dyadicCeilTime n u).untopD 0) atTop (𝓝 (u.untopD 0)) := by
  cases u with
  | top => simp
  | coe r =>
    have hcont : ContinuousAt (WithTop.untopD 0) (r : WithTop ℝ≥0) := by
      have heq : (WithTop.untopD (0 : ℝ≥0)) =ᶠ[𝓝 (r : WithTop ℝ≥0)] WithTop.untopA := by
        filter_upwards [isOpen_ne.mem_nhds (WithTop.coe_ne_top (a := r))] with x hx
        cases x with | top => exact absurd rfl hx | coe _ => rfl
      exact (WithTop.tendsto_untopA (WithTop.coe_ne_top (a := r))).congr' heq.symm
    exact hcont.tendsto.comp (tendsto_dyadicCeilTime (r : WithTop ℝ≥0))

private lemma measurable_of_countable_disjoint_cover {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {E : ℕ → Set α} (hE_meas : ∀ k, MeasurableSet (E k))
    (g : ℕ → α → β) (hg : ∀ k, Measurable (g k)) (g₀ : α → β) (hg₀ : Measurable g₀)
    (f : α → β) (hf_mem : ∀ k x, x ∈ E k → f x = g k x)
    (hf_compl : ∀ x, x ∉ ⋃ k, E k → f x = g₀ x) : Measurable f := by
  intro s hs
  have hEq : f ⁻¹' s = ((⋃ k, E k)ᶜ ∩ g₀ ⁻¹' s) ∪ ⋃ k, (E k ∩ g k ⁻¹' s) := by
    ext x
    by_cases hmem : x ∈ ⋃ k, E k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_true_eq_false,
        false_and, false_or, mem_iUnion]
      exact ⟨fun hfs ↦ ⟨k, hk, by rwa [← hf_mem k x hk]⟩, fun ⟨j, hj, hgj⟩ ↦ by rwa [hf_mem j x hj]⟩
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_false_eq_true,
        true_and, mem_iUnion]
      have hnone : ¬ ∃ j, x ∈ E j ∧ g j x ∈ s := fun ⟨j, hj, _⟩ ↦ hmem (mem_iUnion.mpr ⟨j, hj⟩)
      simp only [hnone, or_false, hf_compl x hmem]
  rw [hEq]
  exact ((MeasurableSet.iUnion hE_meas).compl.inter (hg₀ hs)).union
    (MeasurableSet.iUnion fun k ↦ (hE_meas k).inter (hg k hs))

/-- Jointly measurable path representation of `symmetricExitTime` on `(ℝ≥0 → ℝ) × ℝ`, computed via
a countable dense sample sequence `TopologicalSpace.denseSeq ℝ≥0`. -/
def symExitTimeMeas (p : (ℝ≥0 → ℝ) × ℝ) : WithTop ℝ≥0 :=
  ⨆ n : ℕ, ⨅ k : ℕ,
    if p.2 - 1 / ((n : ℝ) + 1) < |p.1 (TopologicalSpace.denseSeq ℝ≥0 k)|
    then (TopologicalSpace.denseSeq ℝ≥0 k : WithTop ℝ≥0) else ⊤

/-- Definitional unfolding of `symExitTimeMeas`. -/
theorem symExitTimeMeas_def (p : (ℝ≥0 → ℝ) × ℝ) :
    symExitTimeMeas p =
      ⨆ n : ℕ, ⨅ k : ℕ,
        if p.2 - 1 / ((n : ℝ) + 1) < |p.1 (TopologicalSpace.denseSeq ℝ≥0 k)|
        then (TopologicalSpace.denseSeq ℝ≥0 k : WithTop ℝ≥0) else ⊤ := by rfl

/-- `symExitTimeMeas` is jointly Borel measurable on `(ℝ≥0 → ℝ) × ℝ`. -/
@[fun_prop]
theorem measurable_symExitTimeMeas : Measurable symExitTimeMeas := by
  refine Measurable.iSup fun n ↦ Measurable.iInf fun k ↦ ?_
  have hcond : MeasurableSet {p : (ℝ≥0 → ℝ) × ℝ |
      p.2 - 1 / ((n : ℝ) + 1) < |p.1 (TopologicalSpace.denseSeq ℝ≥0 k)|} :=
    measurableSet_lt (measurable_snd.sub_const _)
      (continuous_abs.measurable.comp ((measurable_pi_apply _).comp measurable_fst))
  exact measurable_const.ite hcond measurable_const

/-- Negating the path leaves `symExitTimeMeas` invariant. -/
@[simp, grind =]
theorem symExitTimeMeas_neg_fst (f : ℝ≥0 → ℝ) (r : ℝ) :
    symExitTimeMeas (-f, r) = symExitTimeMeas (f, r) := by
  simp [symExitTimeMeas_def]

/-- On every continuous path `f`, `symExitTimeMeas (f, r)` equals the hitting time
`hittingAfter (fun t (g : ℝ≥0 → ℝ) ↦ |g t|) (Ici r) 0 f`. -/
theorem symExitTimeMeas_eq_hittingAfter {f : ℝ≥0 → ℝ} (hf : Continuous f) (r : ℝ) :
    symExitTimeMeas (f, r) = hittingAfter (fun t (g : ℝ≥0 → ℝ) ↦ |g t|) (Ici r) 0 f := by
  let θ : ℕ → ℝ := fun n ↦ r - 1 / ((n : ℝ) + 1)
  have hθc : ∀ n, θ n < r := fun n ↦ sub_lt_self _ (by positivity)
  have hθ : Tendsto θ atTop (𝓝 r) := by
    simpa only [θ, sub_zero] using
      (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact (Continuous.hittingAfter_Ici_eq_iSup_iInf (X := fun t (g : ℝ≥0 → ℝ) ↦ |g t|) (ω := f)
    hf.abs (TopologicalSpace.denseRange_denseSeq ℝ≥0) hθc hθ).symm

/-- Agreement of `symExitTimeMeas` with `symmetricExitTime` on continuous paths. -/
theorem symExitTimeMeas_eq_symmetricExitTime {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (r : ℝ) :
    symExitTimeMeas (fun t ↦ W t ω, r) = symmetricExitTime W r ω := by
  have heq : hittingAfter (fun t (g : ℝ≥0 → ℝ) ↦ |g t|) (Ici r) 0 (fun t ↦ W t ω) =
      symmetricExitTime W r ω := by
    simp only [symmetricExitTime_def, hittingAfter_def]
  exact (symExitTimeMeas_eq_hittingAfter hcont r).trans heq

private lemma measurable_symExitValApprox (n : ℕ) :
    Measurable (fun p : (ℝ≥0 → ℝ) × ℝ ↦
      p.1 ((dyadicCeilTime n (symExitTimeMeas p)).untopD 0)) := by
  let E : ℕ → Set ((ℝ≥0 → ℝ) × ℝ) := fun k ↦
    {p | dyadicCeilTime n (symExitTimeMeas p) = (dyadPoint n k : WithTop ℝ≥0)}
  have hle_meas (t : ℝ≥0) : MeasurableSet
      {p : (ℝ≥0 → ℝ) × ℝ | dyadicCeilTime n (symExitTimeMeas p) ≤ (t : WithTop ℝ≥0)} := by
    simp_rw [dyadicCeilTime_le_coe_iff]; exact measurable_symExitTimeMeas measurableSet_Iic
  have hE_meas (k : ℕ) : MeasurableSet (E k) := by
    cases k with
    | zero =>
      have h0 : E 0 =
          {p | dyadicCeilTime n (symExitTimeMeas p) ≤ (dyadPoint n 0 : WithTop ℝ≥0)} := by
        ext p
        simp only [E, dyadPoint, Nat.cast_zero, zero_div, WithTop.coe_zero, mem_ofPred_eq]
        exact ⟨le_of_eq, fun h ↦ le_antisymm h bot_le⟩
      exact h0 ▸ hle_meas (dyadPoint n 0)
    | succ k =>
      have hk : E (k + 1) =
          {p | dyadicCeilTime n (symExitTimeMeas p) ≤ (dyadPoint n (k + 1) : WithTop ℝ≥0)} \
            {p | dyadicCeilTime n (symExitTimeMeas p) ≤ (dyadPoint n k : WithTop ℝ≥0)} := by
        ext p; simp only [E, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · intro hp; rw [hp]
          exact ⟨le_rfl, not_le.mpr (WithTop.coe_lt_coe.mpr
            (dyadPoint_strictMono n (Nat.lt_succ_self k)))⟩
        · rintro ⟨hle, hgt⟩
          have hne : symExitTimeMeas p ≠ ⊤ := fun htop ↦
            WithTop.not_top_le_coe _ (by rwa [htop, dyadicCeilTime_top] at hle)
          obtain ⟨j, hj⟩ := dyadicCeilTime_mem_range_of_ne_top n hne
          rw [hj] at hle hgt ⊢
          have hj1 : j ≤ k + 1 := (dyadPoint_strictMono n).le_iff_le.mp (WithTop.coe_le_coe.mp hle)
          have hj0 : k < j := (dyadPoint_strictMono n).lt_iff_lt.mp
            (WithTop.coe_lt_coe.mp (not_le.mp hgt))
          rw [show j = k + 1 by omega]
      exact hk ▸ (hle_meas _).diff (hle_meas _)
  refine measurable_of_countable_disjoint_cover hE_meas (fun k p ↦ p.1 (dyadPoint n k))
    (fun k ↦ (measurable_pi_apply (dyadPoint n k)).comp measurable_fst)
    (fun p ↦ p.1 0) ((measurable_pi_apply 0).comp measurable_fst) _ ?_ ?_
  · intro k p hp
    have hEq : dyadicCeilTime n (symExitTimeMeas p) = (dyadPoint n k : WithTop ℝ≥0) := hp
    rw [hEq]; rfl
  · intro p hnot
    have htop : symExitTimeMeas p = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := dyadicCeilTime_mem_range_of_ne_top n hne
      exact hnot (mem_iUnion.mpr ⟨k, hk⟩)
    simp [htop]

/-- Jointly measurable, path-odd representative of the stopped value
`f ((symExitTimeMeas (f, r)).untopD 0)` on `(ℝ≥0 → ℝ) × ℝ`. -/
def symExitValMeas (p : (ℝ≥0 → ℝ) × ℝ) : ℝ :=
  ((limUnder atTop fun n ↦ p.1 ((dyadicCeilTime n (symExitTimeMeas p)).untopD 0)) -
    (limUnder atTop fun n ↦ (-p.1) ((dyadicCeilTime n (symExitTimeMeas (-p.1, p.2))).untopD 0))) / 2

/-- Definitional unfolding of `symExitValMeas`. -/
theorem symExitValMeas_def (p : (ℝ≥0 → ℝ) × ℝ) :
    symExitValMeas p =
      ((limUnder atTop fun n ↦ p.1 ((dyadicCeilTime n (symExitTimeMeas p)).untopD 0)) -
        (limUnder atTop fun n ↦
          (-p.1) ((dyadicCeilTime n (symExitTimeMeas (-p.1, p.2))).untopD 0))) / 2 := by rfl

/-- `symExitValMeas` is jointly Borel measurable on `(ℝ≥0 → ℝ) × ℝ`. -/
@[fun_prop]
theorem measurable_symExitValMeas : Measurable symExitValMeas := by
  let g₁ : (ℝ≥0 → ℝ) × ℝ → ℝ := fun p ↦
    limUnder atTop fun n ↦ p.1 ((dyadicCeilTime n (symExitTimeMeas p)).untopD 0)
  have hm₁ : Measurable g₁ :=
    (StronglyMeasurable.limUnder fun n ↦
      (measurable_symExitValApprox n).stronglyMeasurable).measurable
  have hm₂ : Measurable (g₁ ∘ fun p : (ℝ≥0 → ℝ) × ℝ ↦ (-p.1, p.2)) :=
    hm₁.comp ((measurable_neg.comp measurable_fst).prodMk measurable_snd)
  exact (hm₁.sub hm₂).div_const 2

/-- `symExitValMeas` is odd in the path coordinate everywhere on `(ℝ≥0 → ℝ) × ℝ`. -/
@[simp, grind =]
theorem symExitValMeas_neg_fst (f : ℝ≥0 → ℝ) (r : ℝ) :
    symExitValMeas (-f, r) = -symExitValMeas (f, r) := by
  simp only [symExitValMeas_def, neg_neg]; ring

/-- On every continuous path `f`, `symExitValMeas (f, r)` equals
`f ((symExitTimeMeas (f, r)).untopD 0)`. -/
theorem symExitValMeas_eq_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (r : ℝ) :
    symExitValMeas (f, r) = f ((symExitTimeMeas (f, r)).untopD 0) := by
  have h1 : Tendsto (fun n ↦ f ((dyadicCeilTime n (symExitTimeMeas (f, r))).untopD 0)) atTop
      (𝓝 (f ((symExitTimeMeas (f, r)).untopD 0))) :=
    (hf.tendsto _).comp (dyadicCeilTime_untopD_tendsto (symExitTimeMeas (f, r)))
  have h2 : Tendsto
      (fun n ↦ (-f) ((dyadicCeilTime n (symExitTimeMeas (-f, r))).untopD 0)) atTop
      (𝓝 (-f ((symExitTimeMeas (f, r)).untopD 0))) := by
    have heq : (fun n ↦ (-f) ((dyadicCeilTime n (symExitTimeMeas (-f, r))).untopD 0)) =
        fun n ↦ -f ((dyadicCeilTime n (symExitTimeMeas (f, r))).untopD 0) := by
      ext n; simp [symExitTimeMeas_neg_fst]
    exact heq ▸ h1.neg
  rw [symExitValMeas_def, h1.limUnder_eq, h2.limUnder_eq]; ring

end MeasurablePathRep

namespace IsFilteredPreBrownianReal

section MomentsAndLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma untopA_min_coe_eq_untopD (u : WithTop ℝ≥0) (N : ℕ) :
    (min u ((N : ℝ≥0) : WithTop ℝ≥0)).untopA = (min u ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 := by
  cases h : min u ((N : ℝ≥0) : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (h ▸ min_le_right _ _))
  | coe _ => rfl

private lemma untopD_min_const_le_left (u : WithTop ℝ≥0) (N : ℕ) :
    (((min u ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ u := by
  cases hval : min u ((N : ℝ≥0) : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (hval ▸ min_le_right _ _))
  | coe _ => rw [WithTop.untopD_coe]; exact hval ▸ min_le_left _ _

private lemma untopD_min_const_mono (u : WithTop ℝ≥0) :
    Monotone (fun N : ℕ ↦ ((min u ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0)) := fun m n hmn ↦ by
  have hle := min_le_min_left u (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hmn) :
    ((m : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0))
  cases hm : min u ((m : ℝ≥0) : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe (m : ℝ≥0) (hm ▸ min_le_right _ _))
  | coe _ =>
    cases hn : min u ((n : ℝ≥0) : WithTop ℝ≥0) with
    | top => exact False.elim (WithTop.not_top_le_coe (n : ℝ≥0) (hn ▸ min_le_right _ _))
    | coe _ =>
      dsimp only; rw [hm, hn, WithTop.untopD_coe, WithTop.untopD_coe]
      exact WithTop.coe_le_coe.mp (hm ▸ hn ▸ hle)

private lemma tendsto_untopD_min_const {u : WithTop ℝ≥0} (hu : u < ⊤) :
    Tendsto (fun N : ℕ ↦ (((min u ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ))
      atTop (𝓝 ((u.untopD 0 : ℝ≥0) : ℝ)) := by
  cases hval : u with
  | top => exact absurd hval hu.ne
  | coe a =>
    rw [WithTop.untopD_coe]
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈(a : ℝ)⌉₊) fun N hN ↦ ?_
    have haN : a ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
    rw [min_eq_left (WithTop.coe_le_coe.mpr haN), WithTop.untopD_coe]

private lemma integrable_untopD_min_const (hW_meas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) [IsFiniteMeasure P] (r : ℝ) (N : ℕ) :
    Integrable (fun ω ↦
      (((min (symmetricExitTime W r ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)) P := by
  refine Integrable.of_bound (NNReal.continuous_coe.measurable.comp
    (((measurable_symmetricExitTime hW_meas hcont r).min
      measurable_const).untopD 0)).aestronglyMeasurable (N : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  have hle : min (symmetricExitTime W r ω) ((N : ℝ≥0) : WithTop ℝ≥0) ≤ (N : ℝ≥0) := min_le_right _ _
  cases hval : min (symmetricExitTime W r ω) ((N : ℝ≥0) : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (hval ▸ hle))
  | coe _ =>
    rw [WithTop.untopD_coe]; exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hval ▸ hle))

private lemma stoppedValue_sq_sub_min_const (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (r : ℝ) (N : ℕ) :
    let τ := symmetricExitTime W r
    Integrable (fun ω ↦ W ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω ^ 2) P ∧
      ∫ ω, (((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ) ∂P =
        ∫ ω, W ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := symmetricExitTime W r
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω ^ 2 - (t : ℝ)
  let Y : Ω → ℝ := fun ω ↦ incrementRunningMaxAbs W 0 (N : ℝ≥0) ω ^ 2 + (N : ℝ)
  have hY_int : Integrable Y P :=
    (hW.toIsPreBrownianReal.integrable_incrementRunningMaxAbs_pow
      (fun t ↦ (hW_meas t).stronglyMeasurable) hcont (bot_le : (0 : ℝ≥0) ≤ N) 2).add
      (integrable_const _)
  have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) → |M t ω| ≤ Y ω :=
    Eventually.of_forall fun ω t ht ↦ by
      have hW_le : |W t ω| ≤ incrementRunningMaxAbs W 0 (N : ℝ≥0) ω := by
        simpa [h0 ω] using le_incrementRunningMaxAbs_of_mem_Icc (hcont ω)
          (⟨bot_le, ht⟩ : t ∈ Icc (0 : ℝ≥0) (N : ℝ≥0))
      have hsq : W t ω ^ 2 ≤ incrementRunningMaxAbs W 0 (N : ℝ≥0) ω ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hW_le 2
      have ht_le : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht
      dsimp only [M, Y]; rw [abs_le]
      constructor <;> linarith [sq_nonneg (W t ω),
        sq_nonneg (incrementRunningMaxAbs W 0 (N : ℝ≥0) ω), t.coe_nonneg]
  have hs := integral_stoppedValue_min_eq_of_dominated hW.martingale_sq_sub
    (fun ω ↦ ((hcont ω).pow 2).sub NNReal.continuous_coe)
    (isStoppingTime_symmetricExitTime hW.adapted hcont r) (N : ℝ≥0) hY_int hdom
  rw [show ∫ ω, M 0 ω ∂P = 0 by simp [M, h0]] at hs
  let fn : Ω → ℝ := fun ω ↦ (((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)
  have hfn_int : Integrable fn P := integrable_untopD_min_const hW_meas hcont r N
  have hWsq_eq : (fun ω ↦ W ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω ^ 2) =
      fun ω ↦ stoppedValue M (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω + fn ω := by
    ext ω; dsimp only [stoppedValue, M, fn]; rw [untopA_min_coe_eq_untopD]; ring
  have hWsq_int : Integrable (fun ω ↦ W ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω ^ 2) P :=
    hWsq_eq ▸ hs.1.add hfn_int
  have hadd := integral_add hs.1 hfn_int
  rw [← hWsq_eq, hs.2, zero_add] at hadd
  exact ⟨hWsq_int, hadd.symm⟩

private lemma integrable_of_monotone_bounded_lintegral
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_meas : ∀ N, Measurable (f N)) (hf_nn : ∀ N ω, 0 ≤ f N ω)
    (hf_mono : ∀ ω, Monotone (fun N ↦ f N ω))
    (hf_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ f N ω) atTop (𝓝 (g ω)))
    {C : ℝ} (hC : 0 ≤ C) (hf_int : ∀ N, Integrable (f N) P ∧ ∫ ω, f N ω ∂P ≤ C) :
    Integrable g P ∧ ∫ ω, g ω ∂P ≤ C := by
  have htend := lintegral_tendsto_of_tendsto_of_monotone
    (fun N ↦ (ENNReal.measurable_ofReal.comp (hf_meas N)).aemeasurable)
    (Eventually.of_forall fun ω _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hf_mono ω hmn))
    (hf_lim.mono fun ω hω ↦ (ENNReal.continuous_ofReal.tendsto _).comp hω)
  have hle_C : ∀ N, ∫⁻ ω, ENNReal.ofReal (f N ω) ∂P ≤ ENNReal.ofReal C := fun N ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int N).1 (Eventually.of_forall (hf_nn N))]
    exact ENNReal.ofReal_le_ofReal (hf_int N).2
  have hlint_le := le_of_tendsto htend (Eventually.of_forall hle_C)
  have hg_int : Integrable g P :=
    ⟨hg_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nn)).2
        (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint_le : ∫ ω, g ω ∂P ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC,
      ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
    exact hlint_le
  exact ⟨hg_int, hint_le⟩

/-- Integrability of the finite-part symmetric exit time `(symmetricExitTime W r ω).untopD 0`
under `P`. -/
theorem integrable_symmetricExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (r : ℝ) :
    Integrable (fun ω ↦ (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases le_or_gt r 0 with hr | hr
  · have hzero : (fun ω ↦ (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ)) = fun _ ↦ 0 := by
      ext ω; simp [symmetricExitTime_nonpos W hr ω]
    exact hzero ▸ integrable_zero _ _ _
  · let τ := symmetricExitTime W r
    have hW_meas : ∀ t, Measurable (W t) := fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
    let fn : ℕ → Ω → ℝ := fun N ω ↦
      (((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)
    have hstep : ∀ N : ℕ, Integrable (fn N) P ∧ ∫ ω, fn N ω ∂P ≤ r ^ 2 := fun N ↦ by
      obtain ⟨hWsq_int, hfn_eq⟩ := stoppedValue_sq_sub_min_const hW hcont h0 r N
      have hWsq_le : ∫ ω, W ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω ^ 2 ∂P ≤ r ^ 2 := by
        refine (integral_mono hWsq_int (integrable_const (r ^ 2)) fun ω ↦ ?_).trans_eq (by simp)
        have habs := abs_le_of_le_symmetricExitTime (hcont ω)
          (by simpa [h0 ω] using hr.le) (untopD_min_const_le_left (τ ω) N)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact ⟨integrable_untopD_min_const hW_meas hcont r N, hfn_eq.trans_le hWsq_le⟩
    exact (integrable_of_monotone_bounded_lintegral (NNReal.continuous_coe.measurable.comp
        ((measurable_symmetricExitTime hW_meas hcont r).untopD 0)) (fun _ ↦ NNReal.coe_nonneg _)
      (fun N ↦ NNReal.continuous_coe.measurable.comp
        (((measurable_symmetricExitTime hW_meas hcont r).min measurable_const).untopD 0))
      (fun _ _ ↦ NNReal.coe_nonneg _)
      (fun ω _ _ hmn ↦ NNReal.coe_le_coe.mpr (untopD_min_const_mono (τ ω) hmn))
      ((ae_symmetricExitTime_lt_top hW hcont h0 r).mono fun ω hω ↦ tendsto_untopD_min_const hω)
      (sq_nonneg r) hstep).1

/-- **Expected symmetric exit time** `E[τ_r] = r ^ 2` for `0 ≤ r`. -/
theorem integral_symmetricExitTime_eq_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ω, (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ∂P = r ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := symmetricExitTime W r
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  have hfin := ae_symmetricExitTime_lt_top hW hcont h0 r
  let fn : ℕ → Ω → ℝ := fun N ω ↦ (((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)
  let gn : ℕ → Ω → ℝ := fun N ω ↦ W ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω ^ 2
  have hstep := fun N : ℕ ↦ stoppedValue_sq_sub_min_const hW hcont h0 r N
  have hfn_dom : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖fn N ω‖ ≤ (((τ ω).untopD 0 : ℝ≥0) : ℝ) := fun N ↦
    hfin.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      have hle := untopD_min_const_le_left (τ ω) N
      cases hval : τ ω with
      | top => exact absurd hval hω.ne
      | coe _ =>
        rw [WithTop.untopD_coe]; exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hval ▸ hle))
  have hL1 := tendsto_integral_of_dominated_convergence (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ))
    (fun N ↦ (NNReal.continuous_coe.measurable.comp (((measurable_symmetricExitTime hW_meas
      hcont r).min measurable_const).untopD 0)).aestronglyMeasurable)
    (integrable_symmetricExitTime hW hcont h0 r) hfn_dom
    (hfin.mono fun ω hω ↦ tendsto_untopD_min_const hω)
  have hgn_dom : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖gn N ω‖ ≤ r ^ 2 := fun N ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have habs := abs_le_of_le_symmetricExitTime (hcont ω) (by simpa [h0 ω] using hr)
        (untopD_min_const_le_left (τ ω) N)
      dsimp only [gn]; rw [← sq_abs (W _ ω)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hgn_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ gn N ω) atTop (𝓝 (r ^ 2)) :=
    hfin.mono fun ω hω ↦ by
      cases hval : τ ω with
      | top => exact absurd (hval : symmetricExitTime W r ω = ⊤) hω.ne
      | coe u =>
        have hspec := (symmetricExitTime_spec_of_lt_top (hcont ω) (by simpa [h0 ω] using hr) hω).1
        have huntop : (symmetricExitTime W r ω).untopD 0 = u := by
          change (τ ω).untopD 0 = u; rw [hval, WithTop.untopD_coe]
        rw [huntop] at hspec
        have hWsq : W u ω ^ 2 = r ^ 2 := by rw [← sq_abs (W u ω), hspec]
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
        have huN : u ≤ (N : ℝ≥0) :=
          NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
        dsimp only [gn]
        rw [hval, min_eq_left (WithTop.coe_le_coe.mpr huN), WithTop.untopD_coe, hWsq]
  have hL2 := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ r ^ 2)
    (fun N ↦ (hstep N).1.aestronglyMeasurable) (integrable_const _) hgn_dom hgn_lim
  simp only [integral_const, probReal_univ, one_smul] at hL2
  exact tendsto_nhds_unique hL1 (hL2.congr fun N ↦ (hstep N).2.symm)

private lemma integral_cos_gaussianReal_var (α : ℝ) (v : ℝ≥0) :
    ∫ y, Real.cos (α * y) ∂gaussianReal 0 v = Real.exp (-((v : ℝ) * α ^ 2 / 2)) := by
  have hint_cplx : Integrable (fun y : ℝ ↦ Complex.exp (↑α * ↑y * Complex.I)) (gaussianReal 0 v) :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (Eventually.of_forall fun y ↦ by rw [Complex.norm_exp]; simp)
  have hre : ∫ y, Real.cos (α * y) ∂gaussianReal 0 v = (charFun (gaussianReal 0 v) α).re := by
    rw [charFun_apply_real]
    have hre' := integral_re hint_cplx
    refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans hre'
    change Real.cos (α * y) = (Complex.exp (↑α * ↑y * Complex.I)).re
    rw [Complex.exp_re]; simp
  rw [hre, charFun_gaussianReal]
  have harg : (α : ℂ) * (0 : ℝ) * Complex.I - (v : ℂ) * (α : ℂ) ^ 2 / 2 =
      ((-((v : ℝ) * α ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.exp_ofReal_re]

private lemma integral_sin_gaussianReal_var (α : ℝ) (v : ℝ≥0) :
    ∫ y, Real.sin (α * y) ∂gaussianReal 0 v = 0 := by
  have hneg : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := v)
  have hflip :
      ∫ x, Real.sin (α * x) ∂gaussianReal 0 v = -(∫ x, Real.sin (α * x) ∂gaussianReal 0 v) :=
    calc ∫ x, Real.sin (α * x) ∂gaussianReal 0 v
        = ∫ x, Real.sin (α * x) ∂((gaussianReal 0 v).map Neg.neg) := by rw [hneg]
      _ = ∫ x, Real.sin (α * (-x)) ∂gaussianReal 0 v :=
          integral_map measurable_neg.aemeasurable (by fun_prop)
      _ = ∫ x, -Real.sin (α * x) ∂gaussianReal 0 v := by
          congr 1 with x; rw [mul_neg, Real.sin_neg]
      _ = -(∫ x, Real.sin (α * x) ∂gaussianReal 0 v) := integral_neg _
  linarith

/-- **Cosine exponential martingale**: for any `α : ℝ`, the bounded process
`t ↦ exp (α ^ 2 / 2 * t) * cos (α * W_t)` is a martingale with respect to `ℱ`. -/
theorem martingale_exp_mul_cos (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (α ^ 2 / 2 * (t : ℝ)) * Real.cos (α * W t ω)) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (α ^ 2 / 2 * (t : ℝ)) * Real.cos (α * W t ω)
  refine ⟨fun t ↦ stronglyMeasurable_const.mul
    (Real.continuous_cos.measurable.comp ((hW.adapted t).const_mul α)).stronglyMeasurable,
    fun s t hst ↦ ?_⟩
  let D : Ω → ℝ := fun ω ↦ W t ω - W s ω
  let c : ℝ := Real.exp (α ^ 2 / 2 * (t : ℝ))
  let A₁ : Ω → ℝ := fun ω ↦ c * Real.cos (α * W s ω)
  let A₂ : Ω → ℝ := fun ω ↦ c * Real.sin (α * W s ω)
  let C : Ω → ℝ := fun ω ↦ Real.cos (α * D ω)
  let S : Ω → ℝ := fun ω ↦ Real.sin (α * D ω)
  have hD_meas : Measurable D :=
    ((hW.adapted t).mono (ℱ.le t) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl)
  have hA₁_sm : StronglyMeasurable[ℱ s] A₁ := stronglyMeasurable_const.mul
    (Real.continuous_cos.measurable.comp ((hW.adapted s).const_mul α)).stronglyMeasurable
  have hA₂_sm : StronglyMeasurable[ℱ s] A₂ := stronglyMeasurable_const.mul
    (Real.continuous_sin.measurable.comp ((hW.adapted s).const_mul α)).stronglyMeasurable
  have hC_int : Integrable C P := Integrable.of_bound
    (Real.continuous_cos.measurable.comp (hD_meas.const_mul α)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hS_int : Integrable S P := Integrable.of_bound
    (Real.continuous_sin.measurable.comp (hD_meas.const_mul α)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hA₁C_int : Integrable (A₁ * C) P := Integrable.of_bound
    ((hA₁_sm.mono (ℱ.le s)).aestronglyMeasurable.mul hC_int.aestronglyMeasurable) c
    (Eventually.of_forall fun ω ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      exact mul_le_of_le_one_right (Real.exp_pos _).le ((mul_le_mul (Real.abs_cos_le_one _)
        (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have hA₂S_int : Integrable (A₂ * S) P := Integrable.of_bound
    ((hA₂_sm.mono (ℱ.le s)).aestronglyMeasurable.mul hS_int.aestronglyMeasurable) c
    (Eventually.of_forall fun ω ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      exact mul_le_of_le_one_right (Real.exp_pos _).le ((mul_le_mul (Real.abs_sin_le_one _)
        (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have hdecomp : M t = A₁ * C - A₂ * S := by
    ext ω; dsimp only [M, Pi.sub_apply, Pi.mul_apply, A₁, A₂, C, S, D, c]
    rw [show α * W t ω = α * W s ω + α * (W t ω - W s ω) by ring, Real.cos_add]; ring
  have hlaw := hW.toIsPreBrownianReal.hasLaw_sub_of_le hst
  have hint_C : ∫ ω, C ω ∂P = Real.exp (-(α ^ 2 / 2 * ((t : ℝ) - s))) := by
    have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ Real.cos (α * x)) (by fun_prop)
    simp only [Function.comp_apply, Pi.sub_apply] at hcomp
    rw [show (∫ ω, C ω ∂P) = ∫ x, Real.cos (α * x) ∂gaussianReal 0 (t - s) from hcomp,
      integral_cos_gaussianReal_var, NNReal.coe_sub hst]
    congr 2; ring
  have hint_S : ∫ ω, S ω ∂P = 0 := by
    have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ Real.sin (α * x)) (by fun_prop)
    simp only [Function.comp_apply, Pi.sub_apply] at hcomp
    rw [show (∫ ω, S ω ∂P) = ∫ x, Real.sin (α * x) ∂gaussianReal 0 (t - s) from hcomp,
      integral_sin_gaussianReal_var]
  change P[M t | ℱ s] =ᵐ[P] M s; rw [hdecomp]
  filter_upwards [MeasureTheory.condExp_sub (m := ℱ s) hA₁C_int hA₂S_int,
    condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hA₁_sm hA₁C_int hC_int,
    condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hA₂_sm hA₂S_int hS_int,
    hW.condExp_comp_sub_eq_integral hst (f := fun x : ℝ ↦ Real.cos (α * x)) (by fun_prop),
    hW.condExp_comp_sub_eq_integral hst (f := fun x : ℝ ↦ Real.sin (α * x)) (by fun_prop)] with
      ω hsub_ω hp1 hp2 hc hs
  rw [hsub_ω, Pi.sub_apply, hp1, hp2, Pi.mul_apply, Pi.mul_apply, hc, hs]
  change A₁ ω * ∫ ω', C ω' ∂P - A₂ ω * ∫ ω', S ω' ∂P = M s ω
  rw [hint_C, hint_S, mul_zero, sub_zero]
  dsimp only [A₁, M, c]; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring

/-- **Exponential moment bound for the symmetric exit time**: for `0 < r`,
`exp (((symmetricExitTime W r ω).untopD 0) / (2 * r ^ 2))` is integrable and has expectation
`≤ 2`. -/
theorem integral_exp_symmetricExitTime_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {r : ℝ} (hr : 0 < r) :
    Integrable
        (fun ω ↦ Real.exp ((((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) / (2 * r ^ 2))) P ∧
      ∫ ω, Real.exp ((((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) / (2 * r ^ 2)) ∂P ≤ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := symmetricExitTime W r
  let α : ℝ := 1 / r
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (α ^ 2 / 2 * (t : ℝ)) * Real.cos (α * W t ω)
  have hM_cont : ∀ ω, Continuous (M · ω) := fun ω ↦
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (Real.continuous_cos.comp (continuous_const.mul (hcont ω)))
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    Real.exp ((((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ) / (2 * r ^ 2))
  have hfn_meas : ∀ N, Measurable (fn N) := fun N ↦
    Real.continuous_exp.measurable.comp ((NNReal.continuous_coe.measurable.comp
      (((measurable_symmetricExitTime hW_meas hcont r).min measurable_const).untopD 0)).div_const _)
  have hcos_half : (1 / 2 : ℝ) < Real.cos 1 := by
    have h := Real.one_sub_sq_div_two_lt_cos (one_ne_zero : (1 : ℝ) ≠ 0); norm_num at h; exact h
  have hstep : ∀ N : ℕ, Integrable (fn N) P ∧ ∫ ω, fn N ω ∂P ≤ 2 := fun N ↦ by
    have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) →
        |M t ω| ≤ Real.exp (α ^ 2 / 2 * (N : ℝ)) :=
      Eventually.of_forall fun ω t ht ↦ by
        dsimp only [M]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (α ^ 2 / 2 * (t : ℝ)) ≤ Real.exp (α ^ 2 / 2 * (N : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity))
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _) |>.trans hexp
    have hs := integral_stoppedValue_min_eq_of_dominated (martingale_exp_mul_cos hW α) hM_cont
      (isStoppingTime_symmetricExitTime hW.adapted hcont r) (N : ℝ≥0) (integrable_const _) hdom
    rw [show ∫ ω, M 0 ω ∂P = 1 by simp [M, h0]] at hs
    have hpt : ∀ ω, fn N ω ≤
        2 * stoppedValue M (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω := fun ω ↦ by
      let u : ℝ≥0 := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0
      have hW_bd := abs_le_of_le_symmetricExitTime (hcont ω) (by simpa [h0 ω] using hr.le)
        (untopD_min_const_le_left (τ ω) N)
      have harg_bd : |α * W u ω| ≤ 1 := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hr)]
        exact (mul_le_mul_of_nonneg_left hW_bd (by positivity)).trans_eq (one_div_mul_cancel hr.ne')
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (α * W u ω) := by
        have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (α * W u ω))
          (le_trans one_le_two Real.two_le_pi) harg_bd
        rw [Real.cos_abs] at h1; exact hcos_half.le.trans h1
      have hstop_eq : stoppedValue M (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω =
          Real.exp ((u : ℝ) / (2 * r ^ 2)) * Real.cos (α * W u ω) := by
        dsimp only [stoppedValue, M, u, α]
        rw [untopA_min_coe_eq_untopD]; congr 2; field_simp [hr.ne']
      rw [hstop_eq]; change Real.exp ((u : ℝ) / (2 * r ^ 2)) ≤ _
      nlinarith [Real.exp_pos ((u : ℝ) / (2 * r ^ 2))]
    have hfn_int : Integrable (fn N) P := (hs.1.const_mul 2).mono' (hfn_meas N).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
    exact ⟨hfn_int, (integral_mono hfn_int (hs.1.const_mul 2) hpt).trans_eq
      (by rw [integral_const_mul, hs.2, mul_one])⟩
  exact integrable_of_monotone_bounded_lintegral
    (Real.continuous_exp.measurable.comp ((NNReal.continuous_coe.measurable.comp
      ((measurable_symmetricExitTime hW_meas hcont r).untopD 0)).div_const (2 * r ^ 2)))
    (fun _ ↦ (Real.exp_pos _).le) hfn_meas (fun _ _ ↦ (Real.exp_pos _).le)
    (fun ω _ _ hmn ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (NNReal.coe_le_coe.mpr (untopD_min_const_mono (τ ω) hmn)) (by positivity)))
    ((ae_symmetricExitTime_lt_top hW hcont h0 r).mono fun ω hω ↦
      (Real.continuous_exp.tendsto _).comp ((tendsto_untopD_min_const hω).div_const _))
    (by norm_num) hstep

private lemma pow_le_factorial_mul_exp {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (m : ℕ) :
    x ^ m ≤ ((m.factorial : ℝ) * 2 ^ m * r ^ (2 * m)) * Real.exp (x / (2 * r ^ 2)) := by
  have hle := Real.pow_div_factorial_le_exp (x / (2 * r ^ 2))
    (div_nonneg hx (by positivity : 0 ≤ 2 * r ^ 2)) m
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_pow, div_le_iff₀ hfac_pos, div_le_iff₀ (by positivity)] at hle
  calc x ^ m ≤ Real.exp (x / (2 * r ^ 2)) * (m.factorial : ℝ) * (2 * r ^ 2) ^ m := hle
    _ = ((m.factorial : ℝ) * 2 ^ m * r ^ (2 * m)) * Real.exp (x / (2 * r ^ 2)) := by
        rw [mul_pow, ← pow_mul]; ring

/-- All polynomial powers of `(symmetricExitTime W r ω).untopD 0` are integrable. -/
theorem integrable_pow_symmetricExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (r : ℝ) (m : ℕ) :
    Integrable (fun ω ↦ (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ^ m) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases le_or_gt r 0 with hr | hr
  · have heq : (fun ω ↦ (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ^ m) =
        fun _ ↦ (0 : ℝ) ^ m := by ext ω; simp [symmetricExitTime_nonpos W hr ω]
    exact heq ▸ integrable_const _
  · have hexp := (integral_exp_symmetricExitTime_le hW hcont h0 hr).1
    have hW_meas : ∀ t, Measurable (W t) := fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
    have hmeas : Measurable (fun ω ↦ (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ^ m) :=
      (NNReal.continuous_coe.measurable.comp
        ((measurable_symmetricExitTime hW_meas hcont r).untopD 0)).pow_const m
    refine (hexp.const_mul ((m.factorial : ℝ) * 2 ^ m * r ^ (2 * m))).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) m)]
    exact pow_le_factorial_mul_exp (NNReal.coe_nonneg _) hr m

/-- **All-order polynomial moment bound for `symmetricExitTime`**: for all `m : ℕ` and `0 ≤ r`,
`E[τ_r ^ m] ≤ 2 * m! * 2 ^ m * r ^ (2 * m)`. -/
theorem integral_pow_symmetricExitTime_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ∫ ω, (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ^ m ∂P ≤
      2 * (m.factorial : ℝ) * 2 ^ m * r ^ (2 * m) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hr.eq_or_lt with rfl | hr_pos
  · have heq : (fun ω ↦ (((symmetricExitTime W 0 ω).untopD 0 : ℝ≥0) : ℝ) ^ m) =
        fun _ ↦ (0 : ℝ) ^ m := by ext ω; simp
    rw [heq, integral_const, probReal_univ, one_smul]
    cases m with
    | zero => norm_num
    | succ m' => simp [zero_pow (Nat.succ_ne_zero m')]
  · obtain ⟨hexp_int, hexp_le⟩ := integral_exp_symmetricExitTime_le hW hcont h0 hr_pos
    let C : ℝ := (m.factorial : ℝ) * 2 ^ m * r ^ (2 * m)
    calc ∫ ω, (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ^ m ∂P
        ≤ ∫ ω, C * Real.exp ((((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) / (2 * r ^ 2)) ∂P :=
          integral_mono (integrable_pow_symmetricExitTime hW hcont h0 r m) (hexp_int.const_mul C)
            fun ω ↦ pow_le_factorial_mul_exp (NNReal.coe_nonneg _) hr_pos m
      _ = C * ∫ ω, Real.exp ((((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) / (2 * r ^ 2)) ∂P :=
          integral_const_mul _ _
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 2 * (m.factorial : ℝ) * 2 ^ m * r ^ (2 * m) := by dsimp only [C]; ring

private lemma map_neg_process_eq_self (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) :
    let Φ : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ W t ω
    (P.map Φ).map (fun x : ℝ≥0 → ℝ ↦ -x) = P.map Φ := by
  intro Φ
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hmeas
  have hneg_meas : Measurable (fun x : ℝ≥0 → ℝ ↦ -x) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t).neg
  let Q : ∀ I : Finset ℝ≥0, Measure (I → ℝ) := fun I ↦ (P.map Φ).map I.restrict
  have hlim₁ : IsProjectiveLimit ((P.map Φ).map (fun x : ℝ≥0 → ℝ ↦ -x)) Q := by
    intro I; dsimp only [Q]
    have hrest_meas : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    rw [Measure.map_map hrest_meas hneg_meas, Measure.map_map (hrest_meas.comp hneg_meas) hΦ_meas,
      Measure.map_map hrest_meas hΦ_meas]
    exact ((hW.neg.hasLaw I).map_eq).trans ((hW.hasLaw I).map_eq).symm
  exact hlim₁.unique (fun _ ↦ rfl)

/-- **Exact symmetric stopped law**: for `0 ≤ r`, the stopped Brownian position
`W ((symmetricExitTime W r ω).untopD 0) ω` has the same law as `fun x ↦ x * r` under
`rademacherMeasure`. -/
theorem hasLaw_stoppedValue_symmetricExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {r : ℝ} (hr : 0 ≤ r) :
    HasLaw (fun ω ↦ W ((symmetricExitTime W r ω).untopD 0) ω)
      (rademacherMeasure.map (fun x : ℝ ↦ x * r)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  let Φ : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ W t ω
  let g : (ℝ≥0 → ℝ) → ℝ := fun f ↦ symExitValMeas (f, r)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hW_meas
  have hg_meas : Measurable g :=
    measurable_symExitValMeas.comp (measurable_id.prodMk measurable_const)
  have hg_eq : g ∘ Φ = fun ω ↦ W ((symmetricExitTime W r ω).untopD 0) ω := funext fun ω ↦ by
    dsimp only [Function.comp_apply, g, Φ]
    rw [symExitValMeas_eq_of_continuous (hcont ω) r,
      symExitTimeMeas_eq_symmetricExitTime (hcont ω) r]
  have hY_meas : Measurable (fun ω ↦ W ((symmetricExitTime W r ω).untopD 0) ω) :=
    hg_eq ▸ hg_meas.comp hΦ_meas
  refine ⟨hY_meas.aemeasurable, ?_⟩
  let μ : Measure ℝ := P.map (fun ω ↦ W ((symmetricExitTime W r ω).untopD 0) ω)
  change μ = rademacherMeasure.map (fun x : ℝ ↦ x * r)
  have hrad_eq : rademacherMeasure.map (fun x : ℝ ↦ x * r) =
      (1 / 2 : ℝ≥0) • Measure.dirac (-r) + (1 / 2 : ℝ≥0) • Measure.dirac r := by
    have hm : Measurable (fun x : ℝ ↦ x * r) := measurable_id.mul_const r
    rw [rademacherMeasure_eq, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm]
    norm_num
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hae : (fun ω ↦ W ((symmetricExitTime W 0 ω).untopD 0) ω) = fun _ ↦ 0 := by
      ext ω; simp [h0 ω]
    have hμ0 : μ = Measure.dirac 0 := by
      dsimp only [μ]; rw [hae, Measure.map_const, measure_univ, one_smul]
    rw [hμ0, hrad_eq, neg_zero]
    ext s hs
    simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h0s : (0 : ℝ) ∈ s
    · simp only [h0s, indicator_of_mem, Pi.one_apply, mul_one]
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 : ℝ≥0∞) / 2 := by norm_num
      rw [hhalf, ENNReal.add_halves]
    · simp [h0s]
  · have hμ_neg : μ.map (fun x : ℝ ↦ -x) = μ := by
      have hneg_comp : (fun x : ℝ ↦ -x) ∘ g = g ∘ (fun f : ℝ≥0 → ℝ ↦ -f) :=
        funext fun f ↦ (symExitValMeas_neg_fst f r).symm
      dsimp only [μ]
      rw [← hg_eq, ← Measure.map_map hg_meas hΦ_meas, Measure.map_map measurable_neg hg_meas,
        hneg_comp, ← Measure.map_map hg_meas measurable_neg,
        map_neg_process_eq_self hW.toIsPreBrownianReal hW_meas]
    have hμ_support : ∀ᵐ x ∂μ, x ∈ ({-r} ∪ {r} : Set ℝ) := by
      dsimp only [μ]
      rw [ae_map_iff (p := fun x ↦ x ∈ ({-r} ∪ {r} : Set ℝ)) hY_meas.aemeasurable
        ((measurableSet_singleton (-r)).union (measurableSet_singleton r))]
      filter_upwards [ae_symmetricExitTime_lt_top hW hcont h0 r] with ω hω
      have hspec := (symmetricExitTime_spec_of_lt_top (hcont ω)
        (by simpa [h0 ω] using hr_pos.le) hω).1
      rcases abs_eq hr_pos.le |>.mp hspec with hpos | hneg
      · exact Or.inr hpos
      · exact Or.inl hneg
    have hμ_compl : μ ({-r} ∪ {r})ᶜ = 0 := ae_iff.mp hμ_support
    have hdisj : Disjoint ({-r} : Set ℝ) {r} := Set.disjoint_singleton.mpr (by linarith)
    have hsym_pt : μ {-r} = μ {r} := by
      calc μ {-r} = (μ.map (fun x : ℝ ↦ -x)) {-r} := by rw [hμ_neg]
        _ = μ ((fun x : ℝ ↦ -x) ⁻¹' {-r}) :=
            Measure.map_apply measurable_neg (measurableSet_singleton (-r))
        _ = μ {r} := by congr 1; ext x; simp
    have hsum_one : μ {-r} + μ {r} = 1 := by
      have htot := measure_add_measure_compl (μ := μ)
        ((measurableSet_singleton (-r)).union (measurableSet_singleton r))
      rwa [measure_union hdisj (measurableSet_singleton r), hμ_compl, add_zero,
        measure_univ] at htot
    have hhalf_r : μ {r} = (1 / 2 : ℝ≥0∞) := by
      have htwo : 2 * μ {r} = 1 := by rw [two_mul]; rw [hsym_pt] at hsum_one; exact hsum_one
      calc μ {r} = 2⁻¹ * (2 * μ {r}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        _ = (1 / 2 : ℝ≥0∞) := by rw [htwo, mul_one, one_div]
    rw [hrad_eq]
    ext s hs
    have hsplit : μ s = μ (s ∩ {-r}) + μ (s ∩ {r}) := by
      have hu := measure_inter_add_sdiff s (μ := μ)
        ((measurableSet_singleton (-r)).union (measurableSet_singleton r))
      have hd : μ (s \ ({-r} ∪ {r})) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμ_compl
      rw [← hu, hd, add_zero, inter_union_distrib_left s {-r} {r},
        measure_union (hdisj.mono inter_subset_right inter_subset_right)
          (hs.inter (measurableSet_singleton r))]
    rw [hsplit, add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
      show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) by norm_num]
    congr 1 <;> [by_cases h : -r ∈ s; by_cases h : r ∈ s]
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h), hsym_pt.trans hhalf_r,
        indicator_of_mem h, Pi.one_apply, mul_one]
    · rw [inter_singleton_eq_empty.mpr h, measure_empty, indicator_of_notMem h, mul_zero]
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h), hhalf_r,
        indicator_of_mem h, Pi.one_apply, mul_one]
    · rw [inter_singleton_eq_empty.mpr h, measure_empty, indicator_of_notMem h, mul_zero]

end MomentsAndLaw

end IsFilteredPreBrownianReal

/-! ### 4. Random-Threshold Symmetric Exit Time and Fubini Conditioning -/

section RandomExitDef

variable {Ω : Type*}

/-- **Random-threshold symmetric exit time** `τ_ξ(ω) = inf {t ≥ 0 : ξ(ω) ≤ |W_t(ω)|}`. -/
def symmetricRandomExitTime (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω ↦ (W t ω, ξ ω)) {p : ℝ × ℝ | p.2 ≤ |p.1|} 0

/-- Definitional unfolding of `symmetricRandomExitTime`. -/
theorem symmetricRandomExitTime_def (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) :
    symmetricRandomExitTime W ξ =
      hittingAfter (fun t ω ↦ (W t ω, ξ ω)) {p : ℝ × ℝ | p.2 ≤ |p.1|} 0 := by rfl

/-- Pointwise identity `symmetricRandomExitTime W ξ ω = symmetricExitTime W (ξ ω) ω`. -/
theorem symmetricRandomExitTime_eq_symmetricExitTime (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) (ω : Ω) :
    symmetricRandomExitTime W ξ ω = symmetricExitTime W (ξ ω) ω := by
  rw [symmetricRandomExitTime_def, symmetricExitTime_def, hittingAfter_def, hittingAfter_def]; rfl

/-- At a deterministic threshold `fun _ ↦ r`, `symmetricRandomExitTime` reduces to
`symmetricExitTime`. -/
@[simp]
theorem symmetricRandomExitTime_const (W : ℝ≥0 → Ω → ℝ) (r : ℝ) :
    symmetricRandomExitTime W (fun _ ↦ r) = symmetricExitTime W r :=
  funext fun ω ↦ symmetricRandomExitTime_eq_symmetricExitTime W (fun _ ↦ r) ω

/-- When `ξ ω ≤ 0`, `symmetricRandomExitTime W ξ ω` stops immediately at `0`. -/
@[simp, grind =]
theorem symmetricRandomExitTime_nonpos (W : ℝ≥0 → Ω → ℝ) {ξ : Ω → ℝ} {ω : Ω}
    (hξ : ξ ω ≤ 0) : symmetricRandomExitTime W ξ ω = 0 := by
  rw [symmetricRandomExitTime_eq_symmetricExitTime, symmetricExitTime_nonpos W hξ ω]

/-- On a continuous path with `|W 0 ω| ≤ ξ ω`, whenever `t ≤ symmetricRandomExitTime W ξ ω`,
we have `|W t ω| ≤ ξ ω`. -/
theorem abs_le_of_le_symmetricRandomExitTime {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : |W 0 ω| ≤ ξ ω)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ symmetricRandomExitTime W ξ ω) :
    |W t ω| ≤ ξ ω := by
  rw [symmetricRandomExitTime_eq_symmetricExitTime] at ht
  exact abs_le_of_le_symmetricExitTime hcont h0 ht

/-- On a continuous path with `|W 0 ω| ≤ ξ ω`, whenever `symmetricRandomExitTime W ξ ω < ⊤`,
we have `|W_τ| = ξ ω` and `|W_t| ≤ ξ ω` for all `t ≤ τ`. -/
theorem symmetricRandomExitTime_spec_of_lt_top {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : |W 0 ω| ≤ ξ ω)
    (hfin : symmetricRandomExitTime W ξ ω < ⊤) :
    |W ((symmetricRandomExitTime W ξ ω).untopD 0) ω| = ξ ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ symmetricRandomExitTime W ξ ω → |W t ω| ≤ ξ ω := by
  rw [symmetricRandomExitTime_eq_symmetricExitTime] at hfin ⊢
  exact symmetricExitTime_spec_of_lt_top hcont h0 hfin

end RandomExitDef

section RandomExitStopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}

/-- `symmetricRandomExitTime W ξ` is an `ℱ`-stopping time whenever `W` is `ℱ`-adapted with
everywhere continuous paths and `ξ` is `ℱ 0`-measurable. -/
theorem isStoppingTime_symmetricRandomExitTime (hW : Adapted ℱ W)
    (hcont : ∀ ω, Continuous (W · ω)) (hξ : Measurable[ℱ 0] ξ) :
    IsStoppingTime ℱ (symmetricRandomExitTime W ξ) := by
  have hZ_adapt : Adapted ℱ (fun t ω ↦ (W t ω, ξ ω)) := fun t ↦
    (hW t).prodMk (hξ.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl)
  have hS_closed : IsClosed {p : ℝ × ℝ | p.2 ≤ |p.1|} :=
    isClosed_le continuous_snd (continuous_abs.comp continuous_fst)
  rw [symmetricRandomExitTime_def]
  exact hZ_adapt.isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ (hcont ω).prodMk continuous_const) hS_closed 0

/-- Ambient Borel measurability of `symmetricRandomExitTime W ξ`. -/
@[fun_prop]
theorem measurable_symmetricRandomExitTime (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (hξ : Measurable ξ) :
    Measurable (symmetricRandomExitTime W ξ) := by
  have heq : symmetricRandomExitTime W ξ = fun ω ↦ symExitTimeMeas (fun t ↦ W t ω, ξ ω) := by
    ext ω
    rw [symmetricRandomExitTime_eq_symmetricExitTime,
      symExitTimeMeas_eq_symmetricExitTime (hcont ω)]
  exact heq ▸ measurable_symExitTimeMeas.comp ((measurable_pi_iff.mpr hW).prodMk hξ)

end RandomExitStopping

namespace IsFilteredPreBrownianReal

section RandomExitFubini

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}

private lemma prod_map_setup (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξ : AEMeasurable ξ P) (hInd : IndepFun (fun ω t ↦ W t ω) ξ P) :
    IsProbabilityMeasure P ∧ Measurable (fun ω t ↦ W t ω) ∧
      P.map (fun ω ↦ ((fun t ↦ W t ω), ξ ω)) = (P.map (fun ω t ↦ W t ω)).prod (P.map ξ) := by
  have hprob : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΦ_meas : Measurable (fun ω t ↦ W t ω) :=
    measurable_pi_iff.mpr fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  exact ⟨hprob, hΦ_meas, hInd.map_prod_eq_prod_map_map hΦ_meas.aemeasurable hξ⟩

private lemma lintegral_symExitTime_eq_fubini (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (hξ_meas : AEMeasurable ξ P)
    (hInd : IndepFun (fun ω t ↦ W t ω) ξ P) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal (g (((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      ∫⁻ r, ∫⁻ ω, ENNReal.ofReal (g (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ)) ∂P
        ∂(P.map ξ) := by
  obtain ⟨_, hΦ_meas, hprod⟩ := prod_map_setup hW hξ_meas hInd
  let Φ : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ W t ω
  let h : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (g (((symExitTimeMeas p).untopD 0 : ℝ≥0) : ℝ))
  have hh_meas : Measurable h :=
    ENNReal.measurable_ofReal.comp
      (hg.comp (NNReal.continuous_coe.measurable.comp (measurable_symExitTimeMeas.untopD 0)))
  have hcomp : (fun ω ↦ ENNReal.ofReal
        (g (((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ))) = fun ω ↦ h (Φ ω, ξ ω) := by
    ext ω; simp only [h, Φ, symmetricRandomExitTime_eq_symmetricExitTime,
      symExitTimeMeas_eq_symmetricExitTime (hcont ω)]
  rw [hcomp, ← lintegral_map' hh_meas.aemeasurable (hΦ_meas.aemeasurable.prodMk hξ_meas),
    hprod, lintegral_prod_symm' h hh_meas]
  refine lintegral_congr fun r ↦ ?_
  have hm_f : Measurable (fun f : ℝ≥0 → ℝ ↦ h (f, r)) :=
    hh_meas.comp (measurable_id.prodMk measurable_const)
  have hcomp_r : (fun ω ↦ h (Φ ω, r)) = fun ω ↦
      ENNReal.ofReal (g (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ)) := by
    ext ω; simp only [h, Φ, symExitTimeMeas_eq_symmetricExitTime (hcont ω)]
  dsimp only [Φ] at hcomp_r ⊢
  rw [lintegral_map' hm_f.aemeasurable hΦ_meas.aemeasurable, hcomp_r]

/-- Almost-sure finiteness of `symmetricRandomExitTime W ξ` when `ξ` is independent of `W`. -/
theorem ae_symmetricRandomExitTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hξ_meas : AEMeasurable ξ P) (hInd : IndepFun (fun ω t ↦ W t ω) ξ P) :
    ∀ᵐ ω ∂P, symmetricRandomExitTime W ξ ω < ⊤ := by
  obtain ⟨_, hΦ_meas, hprod⟩ := prod_map_setup hW hξ_meas hInd
  let Φ : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ W t ω
  let S : Set ((ℝ≥0 → ℝ) × ℝ) := {p | symExitTimeMeas p = ⊤}
  have hS_meas : MeasurableSet S := measurable_symExitTimeMeas (measurableSet_singleton ⊤)
  have hpre : (fun ω ↦ (Φ ω, ξ ω)) ⁻¹' S = {ω | symmetricRandomExitTime W ξ ω = ⊤} := by
    ext ω; simp only [S, mem_preimage, mem_ofPred_eq, Φ,
      symmetricRandomExitTime_eq_symmetricExitTime, symExitTimeMeas_eq_symmetricExitTime (hcont ω)]
  have hzero : P {ω | symmetricRandomExitTime W ξ ω = ⊤} = 0 := by
    rw [← hpre, ← Measure.map_apply_of_aemeasurable (hΦ_meas.aemeasurable.prodMk hξ_meas) hS_meas,
      hprod, Measure.prod_apply_symm hS_meas]
    have hinner : ∀ r : ℝ, (P.map Φ) ((fun f ↦ (f, r)) ⁻¹' S) = 0 := fun r ↦ by
      have hSr : MeasurableSet ((fun f : ℝ≥0 → ℝ ↦ (f, r)) ⁻¹' S) :=
        (measurable_id.prodMk measurable_const) hS_meas
      have hpre_r : Φ ⁻¹' ((fun f ↦ (f, r)) ⁻¹' S) = {ω | symmetricExitTime W r ω = ⊤} := by
        ext ω
        simp only [S, mem_preimage, mem_ofPred_eq, Φ,
          symExitTimeMeas_eq_symmetricExitTime (hcont ω)]
      rw [Measure.map_apply hΦ_meas hSr, hpre_r]
      simpa only [not_lt, top_le_iff] using ae_iff.mp (ae_symmetricExitTime_lt_top hW hcont h0 r)
    rw [show (fun r ↦ (P.map Φ) ((fun f ↦ (f, r)) ⁻¹' S)) = fun _ ↦ 0 from funext hinner,
      lintegral_zero]
  exact ae_iff.mpr (by simpa only [not_lt, top_le_iff] using hzero)

/-- **Exact stopped law for random-threshold symmetric exit time**: when `ξ` is independent of
`W` and `0 ≤ᵐ[P] ξ`, `W ((symmetricRandomExitTime W ξ ω).untopD 0) ω` has law
`(rademacherMeasure.prod (P.map ξ)).map (fun p ↦ p.1 * p.2)`. -/
theorem hasLaw_stoppedValue_symmetricRandomExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hξ_meas : AEMeasurable ξ P) (hInd : IndepFun (fun ω t ↦ W t ω) ξ P)
    (hξ_nn : 0 ≤ᵐ[P] ξ) :
    HasLaw (fun ω ↦ W ((symmetricRandomExitTime W ξ ω).untopD 0) ω)
      ((rademacherMeasure.prod (P.map ξ)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) P := by
  obtain ⟨_, hΦ_meas, hprod⟩ := prod_map_setup hW hξ_meas hInd
  let Φ : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ W t ω
  have hΨ_ae : AEMeasurable (fun ω ↦ (Φ ω, ξ ω)) P := hΦ_meas.aemeasurable.prodMk hξ_meas
  have heq : (fun ω ↦ W ((symmetricRandomExitTime W ξ ω).untopD 0) ω) =
      symExitValMeas ∘ (fun ω ↦ (Φ ω, ξ ω)) := by
    ext ω; dsimp only [Function.comp_apply, Φ]
    rw [symExitValMeas_eq_of_continuous (hcont ω) (ξ ω),
      symExitTimeMeas_eq_symmetricExitTime (hcont ω) (ξ ω),
      ← symmetricRandomExitTime_eq_symmetricExitTime]
  refine ⟨heq ▸ measurable_symExitValMeas.comp_aemeasurable hΨ_ae, ?_⟩
  rw [heq, ← AEMeasurable.map_map_of_aemeasurable measurable_symExitValMeas.aemeasurable hΨ_ae,
    hprod]
  ext s hs
  rw [Measure.map_apply measurable_symExitValMeas hs, Measure.map_apply measurable_mul hs,
    Measure.prod_apply_symm (measurable_symExitValMeas hs),
    Measure.prod_apply_symm (measurable_mul hs)]
  have hae_r : ∀ᵐ r ∂(P.map ξ), 0 ≤ r := by rwa [ae_map_iff hξ_meas measurableSet_Ici]
  refine lintegral_congr_ae (hae_r.mono fun r (hr : 0 ≤ r) ↦ ?_)
  have heq_r : (fun ω ↦ symExitValMeas (Φ ω, r)) =
      fun ω ↦ W ((symmetricExitTime W r ω).untopD 0) ω := by
    ext ω; dsimp only [Φ]
    rw [symExitValMeas_eq_of_continuous (hcont ω) r,
      symExitTimeMeas_eq_symmetricExitTime (hcont ω) r]
  have hm_f : Measurable (fun f : ℝ≥0 → ℝ ↦ symExitValMeas (f, r)) :=
    measurable_symExitValMeas.comp (measurable_id.prodMk measurable_const)
  calc (P.map Φ) ((fun f ↦ (f, r)) ⁻¹' (symExitValMeas ⁻¹' s))
      = ((P.map Φ).map (fun f ↦ symExitValMeas (f, r))) s := (Measure.map_apply hm_f hs).symm
    _ = (P.map (fun ω ↦ symExitValMeas (Φ ω, r))) s := by
        dsimp only [Φ]; rw [Measure.map_map hm_f hΦ_meas]; rfl
    _ = (P.map (fun ω ↦ W ((symmetricExitTime W r ω).untopD 0) ω)) s := by rw [heq_r]
    _ = (rademacherMeasure.map (fun x : ℝ ↦ x * r)) s :=
          congrArg (· s) (hasLaw_stoppedValue_symmetricExitTime hW hcont h0 hr).map_eq
    _ = rademacherMeasure ((fun x : ℝ ↦ (x, r)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) :=
          Measure.map_apply (measurable_id.mul_const r) hs

private lemma lintegral_symmetricRandomExitTime_pow_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (hξ_meas : AEMeasurable ξ P)
    (hInd : IndepFun (fun ω t ↦ W t ω) ξ P) (hξ_nn : 0 ≤ᵐ[P] ξ) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ) ^ m) ∂P ≤
      ENNReal.ofReal (2 * (m.factorial : ℝ) * 2 ^ m) *
        ∫⁻ ω, ENNReal.ofReal (ξ ω ^ (2 * m)) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [lintegral_symExitTime_eq_fubini hW hcont hξ_meas hInd (g := fun x : ℝ ↦ x ^ m)
    (measurable_id.pow_const m)]
  have hae_r : ∀ᵐ r ∂(P.map ξ), 0 ≤ r := by rwa [ae_map_iff hξ_meas measurableSet_Ici]
  have hbound_r :
      (fun r : ℝ ↦ ∫⁻ ω, ENNReal.ofReal ((((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ^ m) ∂P)
        ≤ᵐ[P.map ξ]
      fun r ↦ ENNReal.ofReal (2 * (m.factorial : ℝ) * 2 ^ m) * ENNReal.ofReal (r ^ (2 * m)) :=
    hae_r.mono fun r (hr : 0 ≤ r) ↦ by
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pow_symmetricExitTime hW hcont h0 r m)
        (Eventually.of_forall fun _ ↦ pow_nonneg (NNReal.coe_nonneg _) m)]
      exact (ENNReal.ofReal_le_ofReal
        (integral_pow_symmetricExitTime_le hW hcont h0 hr m)).trans_eq
        (ENNReal.ofReal_mul (by positivity))
  calc ∫⁻ r, ∫⁻ ω, ENNReal.ofReal ((((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ^ m) ∂P
        ∂P.map ξ
      ≤ ∫⁻ r, ENNReal.ofReal (2 * (m.factorial : ℝ) * 2 ^ m) * ENNReal.ofReal (r ^ (2 * m))
          ∂P.map ξ := lintegral_mono_ae hbound_r
    _ = ENNReal.ofReal (2 * (m.factorial : ℝ) * 2 ^ m) *
          ∫⁻ r, ENNReal.ofReal (r ^ (2 * m)) ∂P.map ξ :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    _ = ENNReal.ofReal (2 * (m.factorial : ℝ) * 2 ^ m) *
          ∫⁻ ω, ENNReal.ofReal (ξ ω ^ (2 * m)) ∂P := by
        congr 1; exact lintegral_map'
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable hξ_meas

/-- All polynomial powers `m` of `(symmetricRandomExitTime W ξ ω).untopD 0` are integrable when
`ξ` is independent of `W`, `0 ≤ᵐ[P] ξ`, and `ξ ^ (2 * m)` is integrable. -/
theorem integrable_pow_symmetricRandomExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hξ_meas : AEMeasurable ξ P) (hInd : IndepFun (fun ω t ↦ W t ω) ξ P)
    (hξ_nn : 0 ≤ᵐ[P] ξ) {m : ℕ} (hξ_pow : Integrable (fun ω ↦ ξ ω ^ (2 * m)) P) :
    Integrable (fun ω ↦ (((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ) ^ m) P := by
  have hΦ_meas : Measurable (fun ω t ↦ W t ω) :=
    measurable_pi_iff.mpr fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  have htau_ae : AEMeasurable (symmetricRandomExitTime W ξ) P := by
    have heq : symmetricRandomExitTime W ξ =
        symExitTimeMeas ∘ (fun ω ↦ ((fun t ↦ W t ω), ξ ω)) := by
      ext ω; simp only [Function.comp_apply, symmetricRandomExitTime_eq_symmetricExitTime,
        symExitTimeMeas_eq_symmetricExitTime (hcont ω)]
    exact heq ▸ measurable_symExitTimeMeas.comp_aemeasurable (hΦ_meas.aemeasurable.prodMk hξ_meas)
  have haesm : AEStronglyMeasurable
      (fun ω ↦ (((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ) ^ m) P :=
    ((NNReal.continuous_coe.measurable.comp (measurable_id.untopD 0)).pow_const
      m).comp_aemeasurable htau_ae |>.aestronglyMeasurable
  have hξ_nn_pow : ∀ ω, 0 ≤ ξ ω ^ (2 * m) := fun ω ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hfin : ∫⁻ ω, ENNReal.ofReal
      ((((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ) ^ m) ∂P < ∞ :=
    (lintegral_symmetricRandomExitTime_pow_le hW hcont h0 hξ_meas hInd hξ_nn m).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall hξ_nn_pow)).1 hξ_pow.hasFiniteIntegral))
  exact ⟨haesm, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ pow_nonneg (NNReal.coe_nonneg _) m)).2 hfin⟩

/-- **All-order polynomial moment bound for `symmetricRandomExitTime`**: when `ξ` is independent of
`W`, `0 ≤ᵐ[P] ξ`, and `ξ ^ (2 * m)` is integrable,
`E[τ_ξ ^ m] ≤ 2 * m! * 2 ^ m * E[ξ ^ (2 * m)]`. -/
theorem integral_pow_symmetricRandomExitTime_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hξ_meas : AEMeasurable ξ P) (hInd : IndepFun (fun ω t ↦ W t ω) ξ P)
    (hξ_nn : 0 ≤ᵐ[P] ξ) {m : ℕ} (hξ_pow : Integrable (fun ω ↦ ξ ω ^ (2 * m)) P) :
    ∫ ω, (((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ) ^ m ∂P ≤
      2 * (m.factorial : ℝ) * 2 ^ m * ∫ ω, ξ ω ^ (2 * m) ∂P := by
  have hint_m := integrable_pow_symmetricRandomExitTime hW hcont h0 hξ_meas hInd hξ_nn hξ_pow
  have hnn : ∀ ω, 0 ≤ ξ ω ^ (2 * m) := fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg hnn)),
    ofReal_integral_eq_lintegral_ofReal hint_m
      (Eventually.of_forall fun _ ↦ pow_nonneg (NNReal.coe_nonneg _) m),
    ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hξ_pow (Eventually.of_forall hnn)]
  exact lintegral_symmetricRandomExitTime_pow_le hW hcont h0 hξ_meas hInd hξ_nn m

/-- Integrability of `(symmetricRandomExitTime W ξ ω).untopD 0` when `ξ` is independent of `W`,
`0 ≤ᵐ[P] ξ`, and `ξ ^ 2` is integrable. -/
theorem integrable_symmetricRandomExitTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hξ_meas : AEMeasurable ξ P) (hInd : IndepFun (fun ω t ↦ W t ω) ξ P)
    (hξ_nn : 0 ≤ᵐ[P] ξ) (hξ_sq : Integrable (fun ω ↦ ξ ω ^ 2) P) :
    Integrable (fun ω ↦ (((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ)) P := by
  simpa only [pow_one] using integrable_pow_symmetricRandomExitTime hW hcont h0 hξ_meas hInd hξ_nn
    (m := 1) (by simpa only [mul_one] using hξ_sq)

/-- **Expected random-threshold symmetric exit time**: when `ξ` is independent of `W`,
`0 ≤ᵐ[P] ξ`, and `ξ ^ 2` is integrable, `E[τ_ξ] = E[ξ ^ 2]`. -/
theorem integral_symmetricRandomExitTime_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hξ_meas : AEMeasurable ξ P) (hInd : IndepFun (fun ω t ↦ W t ω) ξ P)
    (hξ_nn : 0 ≤ᵐ[P] ξ) (hξ_sq : Integrable (fun ω ↦ ξ ω ^ 2) P) :
    ∫ ω, (((symmetricRandomExitTime W ξ ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      ∫ ω, ξ ω ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint_τ := integrable_symmetricRandomExitTime hW hcont h0 hξ_meas hInd hξ_nn hξ_sq
  have hinner :
      (fun r : ℝ ↦ ∫⁻ ω, ENNReal.ofReal (((symmetricExitTime W r ω).untopD 0 : ℝ≥0) : ℝ) ∂P)
        =ᵐ[P.map ξ] fun r ↦ ENNReal.ofReal (r ^ 2) :=
    (ae_map_iff hξ_meas measurableSet_Ici |>.mpr hξ_nn).mono fun r (hr : 0 ≤ r) ↦ by
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_symmetricExitTime hW hcont h0 r)
          (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _),
        integral_symmetricExitTime_eq_sq hW hcont h0 hr]
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint_τ (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hξ_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
    lintegral_symExitTime_eq_fubini hW hcont hξ_meas hInd (g := fun x : ℝ ↦ x) measurable_id,
    lintegral_congr_ae hinner]
  exact lintegral_map' (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).aemeasurable
    hξ_meas

end RandomExitFubini

end IsFilteredPreBrownianReal

/-! ### 5. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Sharpness at radius `r = 0`**: `symmetricExitTime gluedWienerProcess 0` vanishes identically
on `ℕ → C(unitInterval, ℝ)`. -/
theorem symmetricExitTime_gluedWienerProcess_zero :
    symmetricExitTime gluedWienerProcess 0 = 0 := by
  ext ω; exact symmetricExitTime_nonpos gluedWienerProcess le_rfl ω

/-- **Domain-authentic Skorokhod symmetric-exit witness**: on `stdWienerInfinitePi` with
`gluedWienerProcess` (deterministic threshold `r = 1`), and on the product space
`stdWienerInfinitePi.prod (uniformMeasure 0 1)` with enlarged filtration
`ℱ₀.join₂ (Filtration.const ℝ≥0 ℋ hℋ)` and random threshold `ξ (ω, u) = u`:
1. `symmetricExitTime gluedWienerProcess 1 < ⊤` a.s., has mean `1`, exponential moment `≤ 2`,
   polynomial moments `≤ 2 * m! * 2 ^ m`, and exact stopped law `rademacherMeasure`.
2. On the enlarged filtration, `W_prod (t) (ω, u) = gluedWienerProcess t ω` remains an
   `IsFilteredPreBrownianReal`, `symmetricRandomExitTime W_prod ξ` is a genuine stopping time,
   a.s. finite, has exact mean `1 / 3`, and stopped law
   `(rademacherMeasure.prod (uniformMeasure 0 1)).map (fun p ↦ p.1 * p.2)`. -/
private theorem exists_gluedWiener_symmetricExit_witness :
    let hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hmeas
    let P_prod := stdWienerInfinitePi.prod (uniformMeasure 0 1)
    let W_prod : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun t p ↦ gluedWienerProcess t p.1
    let ξ : (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := Prod.snd
    let ℱ₀ : Filtration ℝ≥0 inferInstance :=
      ⟨fun t ↦ (ℱ t).comap Prod.fst, fun _ _ hst ↦ MeasurableSpace.comap_mono (ℱ.mono hst),
        fun t ↦ (MeasurableSpace.comap_mono (ℱ.le t)).trans measurable_fst.comap_le⟩
    let 𝒢 := ℱ₀.join₂ (Filtration.const ℝ≥0 (MeasurableSpace.comap ξ inferInstance)
      measurable_snd.comap_le)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, symmetricExitTime gluedWienerProcess 1 ω < ⊤) ∧
      HasLaw (fun ω ↦ gluedWienerProcess ((symmetricExitTime gluedWienerProcess 1 ω).untopD 0) ω)
        rademacherMeasure stdWienerInfinitePi ∧
      (∫ ω, (((symmetricExitTime gluedWienerProcess 1 ω).untopD 0 : ℝ≥0) : ℝ)
        ∂stdWienerInfinitePi) = 1 ∧
      (∫ ω, Real.exp ((((symmetricExitTime gluedWienerProcess 1 ω).untopD 0 : ℝ≥0) : ℝ) / 2)
        ∂stdWienerInfinitePi) ≤ 2 ∧
      (∀ m : ℕ, ∫ ω, (((symmetricExitTime gluedWienerProcess 1 ω).untopD 0 : ℝ≥0) : ℝ) ^ m
          ∂stdWienerInfinitePi ≤ 2 * (m.factorial : ℝ) * 2 ^ m) ∧
      IsFilteredPreBrownianReal 𝒢 W_prod P_prod ∧
      IsStoppingTime 𝒢 (symmetricRandomExitTime W_prod ξ) ∧
      (∀ᵐ p ∂P_prod, symmetricRandomExitTime W_prod ξ p < ⊤) ∧
      HasLaw (fun p ↦ W_prod ((symmetricRandomExitTime W_prod ξ p).untopD 0) p)
        ((rademacherMeasure.prod (uniformMeasure 0 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) P_prod ∧
      (∫ p, (((symmetricRandomExitTime W_prod ξ p).untopD 0 : ℝ≥0) : ℝ) ∂P_prod) = 1 / 3 := by
  intro hmeas ℱ P_prod W_prod ξ ℱ₀ 𝒢
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess
  have h0 := gluedWienerProcess_zero
  have hmp_fst : MeasurePreserving Prod.fst P_prod stdWienerInfinitePi := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd P_prod (uniformMeasure 0 1) := measurePreserving_snd
  have hW₀ : IsFilteredPreBrownianReal ℱ₀ W_prod P_prod := by
    refine ⟨⟨fun I ↦ (hW.hasLaw I).comp hmp_fst.hasLaw⟩,
      fun t ↦ (hW.adapted t).comp (comap_measurable Prod.fst), fun s t hst ↦ ?_⟩
    have hsub := hW.indep_sub hst; rw [Indep_iff] at hsub ⊢
    rintro A B ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    have hm_sub : MeasurableSet ((gluedWienerProcess t - gluedWienerProcess s) ⁻¹' S) :=
      ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)) hS
    rw [show (W_prod t - W_prod s) ⁻¹' S =
        Prod.fst ⁻¹' ((gluedWienerProcess t - gluedWienerProcess s) ⁻¹' S) from rfl,
      ← Set.preimage_inter,
      hmp_fst.measure_preimage (hm_sub.inter (ℱ.le s T hT)).nullMeasurableSet,
      hmp_fst.measure_preimage hm_sub.nullMeasurableSet,
      hmp_fst.measure_preimage (ℱ.le s T hT).nullMeasurableSet]
    exact hsub _ _ ⟨S, hS, rfl⟩ hT
  have hInd_fst_snd : IndepFun Prod.fst Prod.snd P_prod := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hmp_fst.map_eq, hmp_snd.map_eq,
      show (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ (p.1, p.2)) = id from rfl, Measure.map_id]
  have hInd_alg : Indep (⨆ s, ℱ₀ s) (MeasurableSpace.comap ξ inferInstance) P_prod :=
    indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).mp hInd_fst_snd)
      (iSup_le fun s ↦ MeasurableSpace.comap_mono (ℱ.le s))
  have hW_join : IsFilteredPreBrownianReal 𝒢 W_prod P_prod :=
    PaperLib.IsFilteredPreBrownianReal.join₂_const_of_indep hW₀ measurable_snd.comap_le hInd_alg
  have hInd_proc : IndepFun (fun p t ↦ W_prod t p) ξ P_prod :=
    IsFilteredPreBrownianReal.indepFun_process_of_indep hW₀ hInd_alg (comap_measurable ξ)
  have hξ_nn : 0 ≤ᵐ[P_prod] ξ :=
    hmp_snd.quasiMeasurePreserving.ae (ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ h.1.le)
  have hξ_sq : Integrable (fun p ↦ ξ p ^ 2) P_prod :=
    hmp_snd.hasLaw.integrable_fun_comp
      (integrable_uniformMeasure (continuous_pow 2).integrableOn_Ioc)
  have hlaw_prod := IsFilteredPreBrownianReal.hasLaw_stoppedValue_symmetricRandomExitTime hW_join
    (fun p ↦ hcont p.1) (fun p ↦ h0 p.1) measurable_snd.aemeasurable hInd_proc hξ_nn
  rw [hmp_snd.map_eq] at hlaw_prod
  refine ⟨inferInstance, IsFilteredPreBrownianReal.ae_symmetricExitTime_lt_top hW hcont h0 1,
    by simpa only [mul_one, Measure.map_id'] using
      IsFilteredPreBrownianReal.hasLaw_stoppedValue_symmetricExitTime hW hcont h0 (r := 1)
        zero_le_one,
    by simpa only [one_pow] using
      IsFilteredPreBrownianReal.integral_symmetricExitTime_eq_sq hW hcont h0 (r := 1) zero_le_one,
    by simpa only [one_pow, mul_one] using
      (IsFilteredPreBrownianReal.integral_exp_symmetricExitTime_le hW hcont h0 (r := 1) one_pos).2,
    fun m ↦ by
      simpa only [one_pow, mul_one] using
        IsFilteredPreBrownianReal.integral_pow_symmetricExitTime_le hW hcont h0 (r := 1)
          zero_le_one m,
    hW_join, isStoppingTime_symmetricRandomExitTime hW_join.adapted (fun p ↦ hcont p.1)
      ((comap_measurable ξ).mono
        (Filtration.le_join₂_right ℱ₀ (Filtration.const ℝ≥0 (MeasurableSpace.comap ξ inferInstance)
          measurable_snd.comap_le) 0) le_rfl),
    IsFilteredPreBrownianReal.ae_symmetricRandomExitTime_lt_top hW_join (fun p ↦ hcont p.1)
      (fun p ↦ h0 p.1) measurable_snd.aemeasurable hInd_proc, hlaw_prod, ?_⟩
  rw [IsFilteredPreBrownianReal.integral_symmetricRandomExitTime_eq hW_join (fun p ↦ hcont p.1)
      (fun p ↦ h0 p.1) measurable_snd.aemeasurable hInd_proc hξ_nn hξ_sq]
  have hint_sq := hmp_snd.hasLaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  dsimp only [Function.comp_apply] at hint_sq
  rw [hint_sq, integral_uniformMeasure zero_le_one (fun x ↦ x ^ 2), integral_pow]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
