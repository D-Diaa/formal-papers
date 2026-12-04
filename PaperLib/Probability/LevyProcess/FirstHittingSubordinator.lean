module

public import PaperLib.Probability.LevyProcess.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# First-Hitting-Time Inverse Subordinators and Laplace Characterization

This module develops first-hitting-time inverse subordinators $E_t(\omega) = \inf\{r \ge 0 :
D_r(\omega) > t\}$, their pathwise Galois hitting-time inequalities and right-continuity,
unconditional measurability, Bernstein Laplace-exponent characterization, exponential tail bounds,
Esscher-tilted moments and Chebyshev lower-tail estimates, almost sure divergence, finite moments
of all nonnegative orders, and the Fubini–Tonelli Laplace transform of the hitting-time cumulative
distribution function under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.firstHittingInverse`, `ProbabilityTheory.firstHittingInverse_def`:
  first-hitting-time inverse subordinator guarded to equal `0` outside hitting range.
* `ProbabilityTheory.firstHittingInverse_le_of_lt`,
  `ProbabilityTheory.lt_apply_of_firstHittingInverse_lt`,
  `ProbabilityTheory.le_firstHittingInverse_of_le`,
  `ProbabilityTheory.firstHittingInverse_mono`,
  `ProbabilityTheory.le_apply_firstHittingInverse`,
  `ProbabilityTheory.continuousWithinAt_firstHittingInverse_Ici`:
  pathwise Galois inequalities, monotonicity, hitting inequality, and right-continuity.
* `ProbabilityTheory.IsSubordinator.measurable_firstHittingInverse`:
  unconditional measurability of `ω ↦ firstHittingInverse D t ω`.
* `ProbabilityTheory.HasSubordinatorLaplaceExponent`,
  `ProbabilityTheory.HasZeroDriftSubordinatorLaw.hasSubordinatorLaplaceExponent`,
  `ProbabilityTheory.hasSubordinatorLaplaceExponent_unitPoissonProcess`:
  Bernstein Laplace-exponent predicate, Lévy–Khintchine bridge, and unit Poisson witness.
* `ProbabilityTheory.HasSubordinatorLaplaceExponent.measure_apply_le_le_exp`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.measure_apply_gt_le`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.esscher_tilted_moments`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.measure_apply_le_ge_esscher`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.ae_tendsto_atTop`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.measure_firstHittingInverse_gt_le`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.integrable_exp_mul_firstHittingInverse_of_lt`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.integrable_rpow_firstHittingInverse`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.memLp_firstHittingInverse`,
  `ProbabilityTheory.HasSubordinatorLaplaceExponent.laplace_cdf_firstHittingInverse`:
  exponential tail and Esscher lower-tail bounds, almost sure divergence, exponential and power
  moments, and Laplace transform of `t ↦ P.real {ω | firstHittingInverse D t ω ≤ r}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: First-hitting-time inverse subordinator -/

/-- First-hitting-time inverse subordinator `E_t(ω) = inf {r ≥ 0 : D_r(ω) > t}`, guarded to equal
`0` when `t < 0` or the path `r ↦ D r ω` does not exceed `t` on `[0, ∞)`. -/
def firstHittingInverse {Ω : Type*} (D : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := by
  classical exact
    if 0 ≤ t ∧ (∃ r ≥ 0, t < D r ω) then sInf {r : ℝ | 0 ≤ r ∧ t < D r ω} else 0

/-- Definitional unfolding of `firstHittingInverse` at `(D, t, ω)`. -/
theorem firstHittingInverse_def {Ω : Type*} (D : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    firstHittingInverse D t ω = by
      classical exact
        if 0 ≤ t ∧ (∃ r ≥ 0, t < D r ω) then sInf {r : ℝ | 0 ≤ r ∧ t < D r ω} else 0 := by rfl

/-- For `t < 0`, the guarded inverse subordinator vanishes identically. -/
@[simp] theorem firstHittingInverse_of_neg {Ω : Type*} (D : ℝ → Ω → ℝ) {t : ℝ} (ht : t < 0)
    (ω : Ω) : firstHittingInverse D t ω = 0 := by
  classical
  rw [firstHittingInverse_def, ite_eq_right_iff]
  rintro ⟨ht0, -⟩
  linarith

/-- When `r ↦ D r ω` never exceeds `t` on `[0, ∞)`, `firstHittingInverse D t ω = 0`. -/
theorem firstHittingInverse_of_not_exists {Ω : Type*} (D : ℝ → Ω → ℝ) {t : ℝ} {ω : Ω}
    (h : ¬ ∃ r ≥ 0, t < D r ω) : firstHittingInverse D t ω = 0 := by
  classical
  rw [firstHittingInverse_def, ite_eq_right_iff]
  rintro ⟨-, hex⟩
  exact (h hex).elim

/-- When `t ≥ 0` and `r ↦ D r ω` exceeds `t` on `[0, ∞)`, `firstHittingInverse D t ω` equals the
greatest lower bound `sInf {r : ℝ | 0 ≤ r ∧ t < D r ω}`. -/
theorem firstHittingInverse_of_exists {Ω : Type*} (D : ℝ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) {ω : Ω}
    (hex : ∃ r ≥ 0, t < D r ω) :
    firstHittingInverse D t ω = sInf {r : ℝ | 0 ≤ r ∧ t < D r ω} := by
  classical
  rw [firstHittingInverse_def, ite_eq_left_iff]
  intro hnot
  exact (hnot ⟨ht, hex⟩).elim

/-- Nonnegativity of `firstHittingInverse D t ω` for all `t` and `ω`. -/
theorem firstHittingInverse_nonneg {Ω : Type*} (D : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    0 ≤ firstHittingInverse D t ω := by
  classical
  rw [firstHittingInverse_def]
  split_ifs with h
  · exact Real.sInf_nonneg fun _ hu ↦ hu.1
  · exact le_rfl

private theorem bddBelow_hittingSet {Ω : Type*} (D : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    BddBelow {r : ℝ | 0 ≤ r ∧ t < D r ω} :=
  ⟨0, fun _ hr ↦ hr.1⟩

/-- Upper hitting-time inequality: if `0 ≤ t`, `0 ≤ r`, and `t < D r ω`, then
`firstHittingInverse D t ω ≤ r`. -/
theorem firstHittingInverse_le_of_lt {Ω : Type*} {D : ℝ → Ω → ℝ} {t r : ℝ} {ω : Ω}
    (ht : 0 ≤ t) (hr : 0 ≤ r) (htr : t < D r ω) :
    firstHittingInverse D t ω ≤ r := by
  rw [firstHittingInverse_of_exists D ht ⟨r, hr, htr⟩]
  exact csInf_le (bddBelow_hittingSet D t ω) ⟨hr, htr⟩

/-- Strict hitting-time Galois inequality for monotone paths: if `0 ≤ t`, `D · ω` is monotone on
`[0, ∞)` and exceeds `t`, and `firstHittingInverse D t ω < r`, then `t < D r ω`. -/
theorem lt_apply_of_firstHittingInverse_lt {Ω : Type*} {D : ℝ → Ω → ℝ} {t r : ℝ} {ω : Ω}
    (hmono : MonotoneOn (D · ω) (Ici 0)) (ht : 0 ≤ t) (hex : ∃ u ≥ 0, t < D u ω)
    (hlt : firstHittingInverse D t ω < r) :
    t < D r ω := by
  rw [firstHittingInverse_of_exists D ht hex] at hlt
  rcases hex with ⟨u, hu0, htu⟩
  obtain ⟨v, ⟨hv0, htv⟩, hvr⟩ := (csInf_lt_iff (bddBelow_hittingSet D t ω) ⟨u, hu0, htu⟩).mp hlt
  exact htv.trans_le (hmono hv0 (hv0.trans hvr.le) hvr.le)

/-- Lower hitting-time inequality for monotone paths: if `0 ≤ t`, `0 ≤ r`, `D r ω ≤ t`, and
`D · ω` exceeds `t` on `[0, ∞)`, then `r ≤ firstHittingInverse D t ω`. -/
theorem le_firstHittingInverse_of_le {Ω : Type*} {D : ℝ → Ω → ℝ} {t r : ℝ} {ω : Ω}
    (hmono : MonotoneOn (D · ω) (Ici 0)) (ht : 0 ≤ t) (hrt : D r ω ≤ t)
    (hex : ∃ u ≥ 0, t < D u ω) :
    r ≤ firstHittingInverse D t ω := by
  by_contra hlt
  exact not_lt_of_ge hrt
    (lt_apply_of_firstHittingInverse_lt hmono ht hex (not_le.mp hlt))

/-- Monotonicity of `t ↦ firstHittingInverse D t ω` on `[0, ∞)` when `D · ω` is unbounded above
on `[0, ∞)`. -/
theorem firstHittingInverse_mono {Ω : Type*} {D : ℝ → Ω → ℝ} {ω : Ω}
    (hunb : ∀ M : ℝ, ∃ r ≥ 0, M < D r ω) :
    MonotoneOn (fun t ↦ firstHittingInverse D t ω) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  dsimp only
  obtain ⟨r₂, hr₂0, ht₂r⟩ := hunb t₂
  rw [firstHittingInverse_of_exists D ht₁ ⟨r₂, hr₂0, ht₁₂.trans_lt ht₂r⟩,
    firstHittingInverse_of_exists D ht₂ ⟨r₂, hr₂0, ht₂r⟩]
  exact csInf_le_csInf (bddBelow_hittingSet D t₁ ω) ⟨r₂, hr₂0, ht₂r⟩
    fun r hr ↦ ⟨hr.1, ht₁₂.trans_lt hr.2⟩

private theorem isCadlag_continuousWithinAt_Ioi_real {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousWithinAt f (Ioi r) r := by
  let r' : ℝ≥0 := ⟨r, hr⟩
  have hmap : Tendsto Real.toNNReal (𝓝[>] r) (𝓝[>] r') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc :=
          (continuous_real_toNNReal.tendsto r).mono_left (nhdsWithin_le_nhds (s := Ioi r))
        rwa [Real.toNNReal_of_nonneg hr] at hc)
      (by
        filter_upwards [self_mem_nhdsWithin] with s (hs : r < s)
        change r' < Real.toNNReal s
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (hr.trans hs.le)]
        exact hs)
  exact ((hf.isRightContinuous r').tendsto.comp hmap).congr'
    (by
      filter_upwards [self_mem_nhdsWithin] with s (hs : r < s)
      simp [Real.coe_toNNReal s (hr.trans hs.le)])

/-- At the hitting time `r₀ = firstHittingInverse D t ω`, a right-continuous monotone path
satisfies `t ≤ D r₀ ω` whenever `D · ω` exceeds `t`. -/
theorem le_apply_firstHittingInverse {Ω : Type*} {D : ℝ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hcad : IsCadlag (fun r : ℝ≥0 ↦ D r ω)) (hmono : MonotoneOn (D · ω) (Ici 0))
    (ht : 0 ≤ t) (hex : ∃ r ≥ 0, t < D r ω) :
    t ≤ D (firstHittingInverse D t ω) ω := by
  set r₀ := firstHittingInverse D t ω
  have hr₀ : 0 ≤ r₀ := firstHittingInverse_nonneg D t ω
  have hcont : Tendsto (D · ω) (𝓝[>] r₀) (𝓝 (D r₀ ω)) :=
    isCadlag_continuousWithinAt_Ioi_real hcad hr₀
  refine ge_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ < r)
  exact (lt_apply_of_firstHittingInverse_lt hmono ht hex hr).le

/-- Right-continuity of `t ↦ firstHittingInverse D t ω` on `[0, ∞)` whenever `r ↦ D r ω` is
monotone and unbounded above on `[0, ∞)`. -/
theorem continuousWithinAt_firstHittingInverse_Ici {Ω : Type*} {D : ℝ → Ω → ℝ} {ω : Ω}
    (hmono : MonotoneOn (D · ω) (Ici 0)) (hunb : ∀ M : ℝ, ∃ r ≥ 0, M < D r ω)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousWithinAt (fun t ↦ firstHittingInverse D t ω) (Ici t₀) t₀ := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hEmono := firstHittingInverse_mono hunb
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
    exact ha.trans_le (hEmono ht₀ (ht₀.trans ht.le) ht.le)
  · obtain ⟨m, hm_gt, hm_lt⟩ := exists_between hb
    have hm0 : 0 ≤ m := (firstHittingInverse_nonneg D t₀ ω).trans hm_gt.le
    have ht₀m : t₀ < D m ω := lt_apply_of_firstHittingInverse_lt hmono ht₀ (hunb t₀) hm_gt
    filter_upwards [Ioo_mem_nhdsGT ht₀m] with t ⟨ht_gt, ht_lt⟩
    exact (firstHittingInverse_le_of_lt (ht₀.trans ht_gt.le) hm0 ht_lt).trans_lt hm_lt

private theorem exists_nonneg_lt_iff_nat {Ω : Type*} {D : ℝ → Ω → ℝ} {ω : Ω}
    (hmono : MonotoneOn (D · ω) (Ici 0)) (t : ℝ) :
    (∃ r ≥ 0, t < D r ω) ↔ ∃ n : ℕ, t < D (n : ℝ) ω := by
  constructor
  · rintro ⟨r, hr0, htr⟩
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨n, htr.trans_le (hmono hr0 (Nat.cast_nonneg n) hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Nat.cast_nonneg n, hn⟩

private theorem firstHittingInverse_lt_iff_rat {Ω : Type*} {D : ℝ → Ω → ℝ} {t a : ℝ} {ω : Ω}
    (hmono : MonotoneOn (D · ω) (Ici 0)) (ht : 0 ≤ t) (hex : ∃ r ≥ 0, t < D r ω) :
    firstHittingInverse D t ω < a ↔ ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < a ∧ t < D (q : ℝ) ω := by
  constructor
  · intro hlt
    obtain ⟨m, hm_gt, hm_lt⟩ := exists_between hlt
    have hm0 : 0 ≤ m := (firstHittingInverse_nonneg D t ω).trans hm_gt.le
    have htm : t < D m ω := lt_apply_of_firstHittingInverse_lt hmono ht hex hm_gt
    obtain ⟨q, hqm, hqa⟩ := exists_rat_btwn hm_lt
    have hq0 : 0 ≤ (q : ℝ) := hm0.trans hqm.le
    exact ⟨q, hq0, hqa, htm.trans_le (hmono hm0 hq0 hqm.le)⟩
  · rintro ⟨q, hq0, hqa, htq⟩
    exact (firstHittingInverse_le_of_lt ht hq0 htq).trans_lt hqa

/-- Unconditional measurability of the first-hitting-time inverse subordinator `E_t` for any
subordinator `D` and every `t : ℝ`. -/
theorem IsSubordinator.measurable_firstHittingInverse {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} (hD : IsSubordinator P D) (t : ℝ) :
    Measurable (firstHittingInverse D t) := by
  by_cases ht : 0 ≤ t
  · refine measurable_of_Iio fun a ↦ ?_
    let S : Set Ω := ⋃ n : ℕ, {ω | t < D (n : ℝ) ω}
    have hS_meas : MeasurableSet S :=
      MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const
        (hD.isLevyProcess.measurable_eval (Nat.cast_nonneg n))
    have hS_iff : ∀ ω, ω ∈ S ↔ ∃ r ≥ 0, t < D r ω := fun ω ↦ by
      simp only [S, mem_iUnion, mem_ofPred_eq, exists_nonneg_lt_iff_nat (hD.monotoneOn ω) t]
    by_cases ha : 0 < a
    · have heq : firstHittingInverse D t ⁻¹' Iio a =
          Sᶜ ∪ (S ∩ ⋃ (q : ℚ) (_ : 0 ≤ (q : ℝ)) (_ : (q : ℝ) < a), {ω | t < D (q : ℝ) ω}) := by
        ext ω
        simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_inter_iff, mem_iUnion,
          mem_ofPred_eq]
        by_cases hω : ω ∈ S
        · simp only [hω, not_true_eq_false, false_or, true_and]
          rw [firstHittingInverse_lt_iff_rat (hD.monotoneOn ω) ht ((hS_iff ω).mp hω)]
          constructor
          · rintro ⟨q, hq0, hqa, htq⟩
            exact ⟨q, hq0, hqa, htq⟩
          · rintro ⟨q, hq0, hqa, htq⟩
            exact ⟨q, hq0, hqa, htq⟩
        · simp only [hω, not_false_eq_true, true_or, iff_true]
          rw [firstHittingInverse_of_not_exists D (mt (hS_iff ω).mpr hω)]
          exact ha
      rw [heq]
      refine hS_meas.compl.union (hS_meas.inter ?_)
      refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq0 ↦
        MeasurableSet.iUnion fun _ ↦ measurableSet_lt measurable_const
          (hD.isLevyProcess.measurable_eval hq0)
    · have heq : firstHittingInverse D t ⁻¹' Iio a = ∅ := by
        ext ω
        simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact (not_lt.mp ha).trans (firstHittingInverse_nonneg D t ω)
      rw [heq]
      exact MeasurableSet.empty
  · have heq : firstHittingInverse D t = fun _ ↦ 0 := by
      ext ω
      exact firstHittingInverse_of_neg D (not_le.mp ht) ω
    rw [heq]
    exact measurable_const

/-! ### Section 2: Laplace characterization, divergence, and finite moments -/

/-- A subordinator `D` has **Laplace exponent** `f` under `P` if `f` is a Bernstein function with
`f 0 = 0` and `∫ ω, exp (-s * D t ω) ∂P = exp (-t * f s)` for all `t ≥ 0` and `s ≥ 0`. -/
def HasSubordinatorLaplaceExponent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ℝ → Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  IsSubordinator P D ∧ TauCeti.IsBernsteinFunction f ∧ f 0 = 0 ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃s : ℝ⦄, 0 ≤ s →
      ∫ ω, Real.exp (-s * D t ω) ∂P = Real.exp (-t * f s)

/-- Definitional unfolding of `HasSubordinatorLaplaceExponent`. -/
theorem hasSubordinatorLaplaceExponent_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ℝ → Ω → ℝ) (f : ℝ → ℝ) :
    HasSubordinatorLaplaceExponent P D f =
      (IsSubordinator P D ∧ TauCeti.IsBernsteinFunction f ∧ f 0 = 0 ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃s : ℝ⦄, 0 ≤ s →
          ∫ ω, Real.exp (-s * D t ω) ∂P = Real.exp (-t * f s)) := by rfl

/-- Characterization of `HasSubordinatorLaplaceExponent P D f`. -/
@[simp, grind =] theorem hasSubordinatorLaplaceExponent_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} :
    HasSubordinatorLaplaceExponent P D f ↔
      IsSubordinator P D ∧ TauCeti.IsBernsteinFunction f ∧ f 0 = 0 ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃s : ℝ⦄, 0 ≤ s →
          ∫ ω, Real.exp (-s * D t ω) ∂P = Real.exp (-t * f s) := by rfl

/-- Underlying subordinator property extracted from `HasSubordinatorLaplaceExponent`. -/
theorem HasSubordinatorLaplaceExponent.isSubordinator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : HasSubordinatorLaplaceExponent P D f) :
    IsSubordinator P D := (hasSubordinatorLaplaceExponent_iff.mp h).1

/-- Bernstein-function property of the Laplace exponent `f`. -/
theorem HasSubordinatorLaplaceExponent.isBernsteinFunction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : HasSubordinatorLaplaceExponent P D f) :
    TauCeti.IsBernsteinFunction f := (hasSubordinatorLaplaceExponent_iff.mp h).2.1

/-- Vanishing at the origin `f 0 = 0` of a subordinator Laplace exponent `f`. -/
theorem HasSubordinatorLaplaceExponent.zero_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : HasSubordinatorLaplaceExponent P D f) :
    f 0 = 0 := (hasSubordinatorLaplaceExponent_iff.mp h).2.2.1

/-- Laplace-transform evaluation `∫ ω, exp (-s * D t ω) ∂P = exp (-t * f s)` for `t ≥ 0`,
`s ≥ 0`. -/
theorem HasSubordinatorLaplaceExponent.integral_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * D t ω) ∂P = Real.exp (-t * f s) :=
  (hasSubordinatorLaplaceExponent_iff.mp h).2.2.2 ht hs

private theorem isSubordinatorLevyMeasure_integrable_min_one {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) :
    Integrable (fun x : ℝ≥0 ↦ min (1 : ℝ) (x : ℝ)) ((Q.restrict (Ioi 0)).map Real.toNNReal) := by
  have hmeas : Measurable (fun x : ℝ≥0 ↦ min (1 : ℝ) (x : ℝ)) :=
    measurable_const.min NNReal.continuous_coe.measurable
  rw [integrable_map_measure hmeas.aestronglyMeasurable
    continuous_real_toNNReal.measurable.aemeasurable]
  have hf_meas : Measurable (fun x : ℝ ↦ min (1 : ℝ) (Real.toNNReal x : ℝ)) :=
    hmeas.comp continuous_real_toNNReal.measurable
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ x in Ioi (0 : ℝ),
        ‖((fun x : ℝ≥0 ↦ min (1 : ℝ) (x : ℝ)) ∘ Real.toNNReal) x‖ₑ ∂Q =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min ‖x‖ 1) ∂Q := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp only [Function.comp_apply]
    have hx0 : 0 ≤ x := le_of_lt hx
    have hmin0 : 0 ≤ min (1 : ℝ) (Real.toNNReal x : ℝ) :=
      le_min zero_le_one (NNReal.coe_nonneg _)
    rw [Real.eNorm_eq_ofReal hmin0, Real.coe_toNNReal x hx0, Real.norm_eq_abs, abs_of_nonneg hx0,
      min_comm]
  rw [heq]
  have hfv := (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2
  exact (setLIntegral_le_lintegral _ _).trans_lt (isFiniteVariationLevyMeasure_iff.mp hfv).2

/-- Every zero-drift subordinator law with Lévy measure `Q` has Bernstein Laplace exponent
`s ↦ ∫ x in Ioi 0, (1 - exp (-s * x)) ∂Q`. -/
theorem HasZeroDriftSubordinatorLaw.hasSubordinatorLaplaceExponent {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P D Q) :
    HasSubordinatorLaplaceExponent P D (fun s ↦ ∫ x in Ioi 0, (1 - Real.exp (-s * x)) ∂Q) := by
  rw [hasSubordinatorLaplaceExponent_iff]
  rcases hasZeroDriftSubordinatorLaw_iff.mp h with ⟨hsub, hQ, hlap⟩
  let μ : Measure ℝ≥0 := (Q.restrict (Ioi 0)).map Real.toNNReal
  have hμ : Integrable (fun x : ℝ≥0 ↦ min (1 : ℝ) (x : ℝ)) μ :=
    isSubordinatorLevyMeasure_integrable_min_one hQ
  have hbf_μ : TauCeti.IsBernsteinFunction (TauCeti.bernsteinLevyJumpExponent μ) :=
    TauCeti.isBernsteinFunction_bernsteinLevyJumpExponent_of_integrable_min_one hμ
  have heq : EqOn (fun s ↦ ∫ x in Ioi 0, (1 - Real.exp (-s * x)) ∂Q)
      (TauCeti.bernsteinLevyJumpExponent μ) (Ici 0) := by
    intro s _
    dsimp only
    rw [TauCeti.bernsteinLevyJumpExponent_apply]
    have hg_meas : Measurable (fun x : ℝ≥0 ↦ 1 - Real.exp (-(s * (x : ℝ)))) :=
      measurable_const.sub ((NNReal.continuous_coe.measurable.const_mul s).neg.exp)
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hg_meas.aestronglyMeasurable]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.coe_toNNReal x hx.le, neg_mul]
  exact ⟨hsub, hbf_μ.congr heq, by simp, fun _ ht _ hs ↦ hlap ht hs⟩

/-- Non-vacuity witness: the canonical unit-rate Poisson process `unitPoissonProcess` satisfies
`HasSubordinatorLaplaceExponent` with Bernstein Laplace exponent `s ↦ 1 - exp (-s)`. -/
theorem hasSubordinatorLaplaceExponent_unitPoissonProcess :
    HasSubordinatorLaplaceExponent
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      unitPoissonProcess (fun s ↦ 1 - Real.exp (-s)) := by
  have hlaw : HasZeroDriftSubordinatorLaw
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      unitPoissonProcess (Measure.dirac (1 : ℝ)) := by
    rw [unitPoissonProcess_def]
    exact hasZeroDriftSubordinatorLaw_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have hexp := hlaw.hasSubordinatorLaplaceExponent
  have hfun : (fun s : ℝ ↦ ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-s * x)) ∂Measure.dirac (1 : ℝ)) =
      fun s : ℝ ↦ 1 - Real.exp (-s) := by
    ext s
    rw [← integral_indicator measurableSet_Ioi, integral_dirac,
      Set.indicator_of_mem (mem_Ioi.mpr zero_lt_one), mul_one]
  rwa [hfun] at hexp

private theorem bernstein_pos_on_Ioi_of_exists_pos {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f)
    (hex : ∃ s > 0, 0 < f s) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  rcases hex with ⟨s, hs0, hfs⟩
  rcases le_total s x with hsx | hxs
  · exact hfs.trans_le (hf.monotoneOn hs0.le hx.le hsx)
  · have hle := hf.apply_le_div_mul_apply hx hxs
    have hdiv : 0 < s / x := div_pos hs0 hx
    by_contra hnp
    have hfx0 : f x = 0 := le_antisymm (not_lt.mp hnp) (hf.nonneg hx.le)
    rw [hfx0, mul_zero] at hle
    linarith

/-- Exponential Markov lower-tail bound for a subordinator `D`: for `r ≥ 0`, `s ≥ 0`, and any
`t : ℝ`, `P {ω | D r ω ≤ t} ≤ ENNReal.ofReal (exp (s * t - r * f s))`. -/
theorem HasSubordinatorLaplaceExponent.measure_apply_le_le_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ}
    (h : HasSubordinatorLaplaceExponent P D f) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (t : ℝ) :
    P {ω | D r ω ≤ t} ≤ ENNReal.ofReal (Real.exp (s * t - r * f s)) := by
  have hP := h.isSubordinator.isLevyProcess.isProbabilityMeasure
  have hmeas : Measurable (D r) := h.isSubordinator.isLevyProcess.measurable_eval hr
  have hg_meas : Measurable (fun ω ↦ Real.exp (-s * D r ω)) :=
    (hmeas.const_mul (-s)).exp
  have hint : Integrable (fun ω ↦ Real.exp (-s * D r ω)) P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [h.isSubordinator.nonneg ω hr])
  have hsub : {ω | D r ω ≤ t} ⊆
      {ω | ENNReal.ofReal (Real.exp (-s * t)) ≤ ENNReal.ofReal (Real.exp (-s * D r ω))} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [mem_ofPred_eq.mp hω]))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hg_meas.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (Real.exp (-s * t)))
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * D r ω)) ∂P =
      ENNReal.ofReal (Real.exp (-r * f s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), h.integral_exp_neg_mul hr hs]
  have hne0 : ENNReal.ofReal (Real.exp (-s * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hnetop : ENNReal.ofReal (Real.exp (-s * t)) ≠ ∞ := ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop]
  refine hmarkov.trans ?_
  rw [hlint, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by ring_nf; rfl))

private theorem integrable_exp_neg_mul_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (fun ω ↦ Real.exp (-s * X ω)) P :=
  Integrable.of_bound ((hX_meas.const_mul (-s)).exp.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hX_nn ω]))

/-- Laplace upper-tail bound for a subordinator `D`: for `τ ≥ 0` and `r > 0`,
`P {ω | r < D τ ω} ≤ ENNReal.ofReal ((1 - exp (-1))⁻¹ * (τ * f r⁻¹))`. -/
theorem HasSubordinatorLaplaceExponent.measure_apply_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 < r) :
    P {ω | r < D τ ω} ≤ ENNReal.ofReal ((1 - Real.exp (-1))⁻¹ * (τ * f r⁻¹)) := by
  have hP := h.isSubordinator.isLevyProcess.isProbabilityMeasure
  have hmeas : Measurable (D τ) := h.isSubordinator.isLevyProcess.measurable_eval hτ
  let Y : Ω → ℝ := fun ω ↦ 1 - Real.exp (-r⁻¹ * D τ ω)
  have hexp_int := integrable_exp_neg_mul_nonneg P hmeas (fun ω ↦ h.isSubordinator.nonneg ω hτ)
    (inv_pos.mpr hr).le
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by nlinarith [h.isSubordinator.nonneg ω hτ, inv_pos.mpr hr]))
  let S : Set Ω := {ω | r < D τ ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hmeas
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hpoint : ∀ ω, S.indicator (fun _ ↦ 1 - Real.exp (-1)) ω ≤ Y ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hgt : 1 < r⁻¹ * D τ ω := by rw [inv_mul_eq_div, one_lt_div hr]; exact hω
      exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
    · rw [Set.indicator_of_notMem hω]; exact hY_nn ω
  have hint_le : (1 - Real.exp (-1)) * P.real S ≤ τ * f r⁻¹ := by
    have h1 := integral_mono ((integrable_const (1 - Real.exp (-1))).indicator hS_meas)
      ((integrable_const 1).sub hexp_int) hpoint
    rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm] at h1
    have h2 : ∫ ω, Y ω ∂P = 1 - Real.exp (-τ * f r⁻¹) := by
      dsimp [Y]
      rw [integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, one_smul,
        h.integral_exp_neg_mul hτ (inv_pos.mpr hr).le]
    exact h1.trans (h2.trans_le (by linarith [Real.add_one_le_exp (-τ * f r⁻¹)]))
  rw [← ENNReal.ofReal_toReal (measure_ne_top P S), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ h1e_pos).mpr hint_le)

/-- First and second Esscher-tilted moments of `D τ` (`τ ≥ 0`) at tilt `s > 0`:
`∫ ω, D τ ω * exp (-s * D τ ω) ∂P = τ * deriv f s * exp (-τ * f s)` and
`∫ ω, (D τ ω - τ * deriv f s) ^ 2 * exp (-s * D τ ω) ∂P =
  τ * (-iteratedDeriv 2 f s) * exp (-τ * f s)`. -/
theorem HasSubordinatorLaplaceExponent.esscher_tilted_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ s > 0, Integrable (fun ω ↦ D τ ω * Real.exp (-s * D τ ω)) P ∧
      ∫ ω, D τ ω * Real.exp (-s * D τ ω) ∂P = τ * deriv f s * Real.exp (-τ * f s)) ∧
    (∀ s > 0, Integrable (fun ω ↦ (D τ ω - τ * deriv f s) ^ 2 * Real.exp (-s * D τ ω)) P ∧
      ∫ ω, (D τ ω - τ * deriv f s) ^ 2 * Real.exp (-s * D τ ω) ∂P =
        τ * (-iteratedDeriv 2 f s) * Real.exp (-τ * f s)) := by
  have hP := h.isSubordinator.isLevyProcess.isProbabilityMeasure
  let X := D τ
  have hX_meas : Measurable X := h.isSubordinator.isLevyProcess.measurable_eval hτ
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦ h.isSubordinator.nonneg ω hτ
  have hf := h.isBernsteinFunction
  have hlap : ∀ s ≥ 0, ∫ ω, Real.exp (-s * X ω) ∂P = Real.exp (-τ * f s) :=
    fun s hs ↦ h.integral_exp_neg_mul hτ hs
  have h1 : ∀ s > 0, Integrable (fun ω ↦ X ω * Real.exp (-s * X ω)) P ∧
      ∫ ω, X ω * Real.exp (-s * X ω) ∂P = τ * deriv f s * Real.exp (-τ * f s) := fun s hs ↦ by
    let c := s / 2
    have hc : 0 < c := half_pos hs
    have hbound : ∀ u ≥ c, ∀ ω, ‖-X ω * Real.exp (-u * X ω)‖ ≤ c⁻¹ := fun u hu ω ↦ by
      have hx := hX_nn ω
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
      have hprod : c * (X ω * Real.exp (-c * X ω)) ≤ 1 := by
        have hp : (c * X ω) * Real.exp (-(c * X ω)) ≤ 1 := by
          rw [Real.exp_neg]; exact (div_le_one (Real.exp_pos _)).mpr
            (by linarith [Real.add_one_le_exp (c * X ω)])
        simpa [mul_assoc, neg_mul] using hp
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx).trans
        ((le_div_iff₀' hc).mpr hprod |>.trans_eq (one_div c))
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
      (s := Ici c) (x₀ := s) (bound := fun _ ↦ c⁻¹) (Ici_mem_nhds (by dsimp [c]; linarith))
      (Filter.Eventually.of_forall fun u ↦ (hX_meas.const_mul (-u)).exp.aestronglyMeasurable)
      (integrable_exp_neg_mul_nonneg P hX_meas hX_nn hs.le)
      ((hX_meas.neg.mul (hX_meas.const_mul (-s)).exp).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω u hu ↦ hbound u hu ω) (integrable_const c⁻¹)
      (Filter.Eventually.of_forall fun ω u _ ↦ by
        have hd : HasDerivAt (fun z : ℝ ↦ -z * X ω) (-X ω) u := by
          simpa using (hasDerivAt_id' u).neg.mul_const (X ω)
        simpa [mul_comm] using hd.exp)
    have hfd : HasDerivAt f (deriv f s) s :=
      ((hf.contDiffOn.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
    have hrhs_hd : HasDerivAt (fun u ↦ Real.exp (-τ * f u))
        ((-τ * deriv f s) * Real.exp (-τ * f s)) s := by
      simpa [mul_comm] using (hfd.const_mul (-τ)).exp
    have hev1 : (fun u ↦ ∫ ω, Real.exp (-u * X ω) ∂P) =ᶠ[𝓝 s] fun u ↦ Real.exp (-τ * f u) := by
      filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u); exact hlap u hu.le
    have heq_neg := hdiff.2.unique (hrhs_hd.congr_of_eventuallyEq hev1)
    refine ⟨by simpa using hdiff.1.neg, ?_⟩
    have hint_eq : ∫ ω, X ω * Real.exp (-s * X ω) ∂P = -∫ ω, -X ω * Real.exp (-s * X ω) ∂P := by
      rw [← integral_neg]; congr 1; ext ω; ring
    rw [hint_eq, heq_neg]; ring
  refine ⟨h1, fun s hs ↦ ?_⟩
  let c := s / 2
  have hc : 0 < c := half_pos hs
  have hbound2 : ∀ u ≥ c, ∀ ω, ‖-(X ω ^ 2) * Real.exp (-u * X ω)‖ ≤ 4 / c ^ 2 := fun u hu ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    have hle1 : X ω ^ 2 * Real.exp (-c * X ω) ≤ 4 / c ^ 2 := by
      let y := c * X ω / 2
      have hy : 0 ≤ y := by have := hX_nn ω; positivity
      have hsq : y ^ 2 ≤ Real.exp (2 * y) := by
        rw [two_mul, Real.exp_add]; nlinarith [hy, Real.add_one_le_exp y]
      have hcy : y ^ 2 * Real.exp (-(2 * y)) ≤ 1 := by
        rw [Real.exp_neg]; exact (div_le_one (Real.exp_pos _)).mpr hsq
      have hcy4 := mul_le_mul_of_nonneg_left hcy (by norm_num : (0 : ℝ) ≤ 4)
      rw [le_div_iff₀ (sq_pos_of_pos hc)]
      rw [show -(2 * y) = -c * X ω by dsimp [y]; ring] at hcy4
      linarith [show 4 * (y ^ 2 * Real.exp (-c * X ω)) =
        X ω ^ 2 * Real.exp (-c * X ω) * c ^ 2 by dsimp [y]; ring]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by have := hX_nn ω; nlinarith))
      (sq_nonneg _)).trans hle1
  have hdiff2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (s := Ici c) (x₀ := s) (bound := fun _ ↦ 4 / c ^ 2) (Ici_mem_nhds (by dsimp [c]; linarith))
    (Filter.Eventually.of_forall fun u ↦
      (hX_meas.mul (hX_meas.const_mul (-u)).exp).aestronglyMeasurable)
    (h1 s hs).1 (((hX_meas.pow_const 2).neg.mul (hX_meas.const_mul (-s)).exp).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω u hu ↦ hbound2 u hu ω) (integrable_const (4 / c ^ 2))
    (Filter.Eventually.of_forall fun ω u _ ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ -z * X ω) (-X ω) u := by
        simpa using (hasDerivAt_id' u).neg.mul_const (X ω)
      convert (hd1.exp).const_mul (X ω) using 1; ring)
  have hcm := hf.deriv_isCompletelyMonotoneOnIoi
  have hdf_hd : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
    ((hcm.contDiffOn.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
  have hf_hd : HasDerivAt f (deriv f s) s :=
    ((hf.contDiffOn.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
  have hrhs_hd2 : HasDerivAt (fun u ↦ τ * deriv f u * Real.exp (-τ * f u))
      ((τ * deriv (deriv f) s) * Real.exp (-τ * f s) +
        (τ * deriv f s) * ((-τ * deriv f s) * Real.exp (-τ * f s))) s :=
    (hdf_hd.const_mul τ).mul (by simpa [mul_comm] using (hf_hd.const_mul (-τ)).exp)
  have hev2 : (fun u ↦ ∫ ω, X ω * Real.exp (-u * X ω) ∂P) =ᶠ[𝓝 s]
      fun u ↦ τ * deriv f u * Real.exp (-τ * f u) := by
    filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u); exact (h1 u hu).2
  have heq_neg2 := hdiff2.2.unique (hrhs_hd2.congr_of_eventuallyEq hev2)
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2 * Real.exp (-s * X ω)) P := by
    simpa using hdiff2.1.neg
  have hval_sq : ∫ ω, X ω ^ 2 * Real.exp (-s * X ω) ∂P =
      (τ * (-iteratedDeriv 2 f s) + (τ * deriv f s) ^ 2) * Real.exp (-τ * f s) := by
    have hint_eq : ∫ ω, X ω ^ 2 * Real.exp (-s * X ω) ∂P =
        -∫ ω, -(X ω ^ 2) * Real.exp (-s * X ω) ∂P := by
      rw [← integral_neg]; congr 1; ext ω; ring
    rw [hint_eq, heq_neg2, iteratedDeriv_succ, iteratedDeriv_one]; ring
  let μ := τ * deriv f s
  have hint1 : Integrable (fun ω ↦ X ω ^ 2 * Real.exp (-s * X ω) -
      (2 * μ) * (X ω * Real.exp (-s * X ω))) P := hint_sq.sub (((h1 s hs).1).const_mul (2 * μ))
  have hint2 : Integrable (fun ω ↦ μ ^ 2 * Real.exp (-s * X ω)) P :=
    (integrable_exp_neg_mul_nonneg P hX_meas hX_nn hs.le).const_mul (μ ^ 2)
  have hexpand : (fun ω ↦ (X ω - μ) ^ 2 * Real.exp (-s * X ω)) =
      fun ω ↦ (X ω ^ 2 * Real.exp (-s * X ω) - (2 * μ) * (X ω * Real.exp (-s * X ω))) +
        μ ^ 2 * Real.exp (-s * X ω) := by ext ω; ring
  refine ⟨hexpand ▸ hint1.add hint2, ?_⟩
  rw [hexpand, integral_add hint1 hint2, integral_sub hint_sq (((h1 s hs).1).const_mul (2 * μ)),
    integral_const_mul, integral_const_mul, hval_sq, (h1 s hs).2, hlap s hs.le]
  dsimp [μ]; ring

/-- Esscher-tilted Chebyshev lower bound on the lower tail `P {ω | D τ ω ≤ c₁ * g}`: when the
tilted mean `τ * deriv f s` is within `η * g` of `m_a * g` (`m_a + 2 * η ≤ c₁`) and the tilted
variance `τ * (-iteratedDeriv 2 f s)` is at most `η ^ 2 * g ^ 2 / 2`, we have
`(1 / 2) * exp (-τ * f s + s * (m_a - 2 * η) * g) ≤ P {ω | D τ ω ≤ c₁ * g}`. -/
theorem HasSubordinatorLaplaceExponent.measure_apply_le_ge_esscher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    {τ s g m_a η c₁ : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s) (hg : 0 < g) (hη : 0 < η)
    (hc₁ : m_a + 2 * η ≤ c₁) (hmean : |τ * deriv f s - m_a * g| ≤ η * g)
    (hvar : τ * (-iteratedDeriv 2 f s) ≤ η ^ 2 * g ^ 2 / 2) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-τ * f s + s * (m_a - 2 * η) * g)) ≤
      P {ω | D τ ω ≤ c₁ * g} := by
  have hP := h.isSubordinator.isLevyProcess.isProbabilityMeasure
  let X := D τ
  have hX_meas : Measurable X := h.isSubordinator.isLevyProcess.measurable_eval hτ
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦ h.isSubordinator.nonneg ω hτ
  let μ := τ * deriv f s
  let Z := Real.exp (-τ * f s)
  obtain ⟨hvar_int, hvar_eq⟩ := (h.esscher_tilted_moments hτ).2 s hs
  have hexp_int := integrable_exp_neg_mul_nonneg P hX_meas hX_nn hs.le
  let E : Set Ω := {ω | |X ω - μ| ≤ η * g}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (continuous_abs.measurable.comp (hX_meas.sub measurable_const))
      measurable_const
  have hmean_bounds := abs_le.mp hmean
  have hE_sub : E ⊆ {ω | X ω ≤ c₁ * g} := fun ω hω ↦ by
    have hω_bounds := abs_le.mp (show |X ω - μ| ≤ η * g from hω)
    exact (by dsimp [μ] at hω_bounds; linarith : X ω ≤ (m_a + 2 * η) * g).trans
      (mul_le_mul_of_nonneg_right hc₁ hg.le)
  have hEc_int : ∫ ω in Eᶜ, Real.exp (-s * X ω) ∂P ≤ Z / 2 := by
    have hηg_pos : 0 < (η * g) ^ 2 := sq_pos_of_pos (mul_pos hη hg)
    have hpoint : ∀ ω, Eᶜ.indicator (fun ω ↦ (η * g) ^ 2 * Real.exp (-s * X ω)) ω ≤
        (X ω - μ) ^ 2 * Real.exp (-s * X ω) := fun ω ↦ by
      by_cases hω : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hω]
        have hsq : (η * g) ^ 2 ≤ (X ω - μ) ^ 2 := by
          rw [← sq_abs (X ω - μ)]
          exact sq_le_sq' (by linarith [mul_pos hη hg, abs_nonneg (X ω - μ)]) (not_le.mp hω).le
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      · rw [Set.indicator_of_notMem hω]; exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    have h1 := integral_mono ((hexp_int.const_mul ((η * g) ^ 2)).indicator hE_meas.compl)
      hvar_int hpoint
    rw [integral_indicator hE_meas.compl, integral_const_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans (hvar_eq.le.trans ?_)) hηg_pos
    have hmul := mul_le_mul_of_nonneg_right hvar (Real.exp_pos (-τ * f s)).le
    linarith [show (η * g) ^ 2 * (Z / 2) = η ^ 2 * g ^ 2 / 2 * Z by ring]
  have hE_lb : Z / 2 ≤ ∫ ω in E, Real.exp (-s * X ω) ∂P := by
    have hsplit := integral_add_compl hE_meas hexp_int
    rw [h.integral_exp_neg_mul hτ hs.le] at hsplit; linarith
  have hE_ub : ∫ ω in E, Real.exp (-s * X ω) ∂P ≤
      Real.exp (-s * (m_a - 2 * η) * g) * P.real E := by
    let B := Real.exp (-s * (m_a - 2 * η) * g)
    have hpoint : ∀ ω, E.indicator (fun ω ↦ Real.exp (-s * X ω)) ω ≤
        E.indicator (fun _ ↦ B) ω := fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        have hω_bounds := abs_le.mp (show |X ω - μ| ≤ η * g from hω)
        have hge : (m_a - 2 * η) * g ≤ X ω := by dsimp [μ] at hω_bounds; linarith
        exact Real.exp_le_exp.mpr (by nlinarith)
      · simp [Set.indicator_of_notMem hω]
    have h1 := integral_mono (hexp_int.indicator hE_meas)
      ((integrable_const B).indicator hE_meas) hpoint
    rwa [integral_indicator hE_meas, integral_indicator_const _ hE_meas, smul_eq_mul,
      mul_comm] at h1
  have hPE_lb : (1 / 2 : ℝ) * Real.exp (-τ * f s + s * (m_a - 2 * η) * g) ≤ P.real E := by
    have hmul := mul_le_mul_of_nonneg_left (hE_lb.trans hE_ub)
      (Real.exp_pos (s * (m_a - 2 * η) * g)).le
    have hrhs : Real.exp (s * (m_a - 2 * η) * g) *
        (Real.exp (-s * (m_a - 2 * η) * g) * P.real E) = P.real E := by
      rw [← mul_assoc, ← Real.exp_add,
        show s * (m_a - 2 * η) * g + -s * (m_a - 2 * η) * g = 0 by ring, Real.exp_zero, one_mul]
    have hlhs : Real.exp (s * (m_a - 2 * η) * g) * (Z / 2) =
        (1 / 2 : ℝ) * Real.exp (-τ * f s + s * (m_a - 2 * η) * g) := by
      dsimp [Z]; rw [show -τ * f s + s * (m_a - 2 * η) * g =
        s * (m_a - 2 * η) * g + (-τ * f s) by ring, Real.exp_add]; ring
    linarith
  refine le_trans ?_ (measure_mono hE_sub)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hPE_lb

/-- Almost sure divergence `D t ω → +∞` as `t → +∞` for any nontrivial subordinator. -/
theorem HasSubordinatorLaplaceExponent.ae_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    (hpos : ∃ s > 0, 0 < f s) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ D t ω) atTop atTop := by
  have hf1 : 0 < f 1 := bernstein_pos_on_Ioi_of_exists_pos h.isBernsteinFunction hpos zero_lt_one
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (M : ℝ) < D (n : ℝ) ω := by
    intro M
    let A : ℕ → Set Ω := fun n ↦ {ω | D (n : ℝ) ω ≤ (M : ℝ)}
    have hbound : ∀ n : ℕ, P (A n) ≤ ENNReal.ofReal (Real.exp ((M : ℝ) - (n : ℝ) * f 1)) := by
      intro n
      simpa only [one_mul] using
        h.measure_apply_le_le_exp (Nat.cast_nonneg n) zero_le_one (M : ℝ)
    have hsum_real : Summable (fun n : ℕ ↦ Real.exp ((M : ℝ) - (n : ℝ) * f 1)) := by
      have heq : (fun n : ℕ ↦ Real.exp ((M : ℝ) - (n : ℝ) * f 1)) =
          fun n : ℕ ↦ Real.exp (M : ℝ) * (Real.exp (-f 1)) ^ n := by
        ext n
        rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]
        ring_nf
      rw [heq]
      exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have htsum : (∑' n : ℕ, P (A n)) ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hbound) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.exp_nonneg _) hsum_real]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    filter_upwards [hω] with n hn
    exact not_le.mp hn
  filter_upwards [ae_all_iff.mpr hM] with ω hω
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hMb⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω M)
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have hNt : 0 ≤ t := (Nat.cast_nonneg N).trans ht
  exact hMb.trans ((hN N le_rfl).le.trans
    (h.isSubordinator.monotoneOn ω (Nat.cast_nonneg N) hNt ht))

/-- Exponential tail bound for the inverse subordinator: for `t ≥ 0`, `r ≥ 0`, and `s ≥ 0`,
`P {ω | r < firstHittingInverse D t ω} ≤ ENNReal.ofReal (exp (s * t - r * f s))`. -/
theorem HasSubordinatorLaplaceExponent.measure_firstHittingInverse_gt_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ}
    (h : HasSubordinatorLaplaceExponent P D f) {t r s : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hs : 0 ≤ s) :
    P {ω | r < firstHittingInverse D t ω} ≤ ENNReal.ofReal (Real.exp (s * t - r * f s)) := by
  have hsub : {ω | r < firstHittingInverse D t ω} ⊆ {ω | D r ω ≤ t} := by
    intro ω hω
    have hlt : r < firstHittingInverse D t ω := hω
    by_contra hgt
    exact not_le_of_gt hlt (firstHittingInverse_le_of_lt ht hr (not_le.mp hgt))
  exact (measure_mono hsub).trans (h.measure_apply_le_le_exp hr hs t)

/-- Small positive exponential moments for the inverse subordinator of a nontrivial subordinator:
for every `t : ℝ` and every `u < f s` (with `s ≥ 0`), `ω ↦ exp (u * firstHittingInverse D t ω)`
is `P`-integrable. -/
theorem HasSubordinatorLaplaceExponent.integrable_exp_mul_firstHittingInverse_of_lt {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ}
    (h : HasSubordinatorLaplaceExponent P D f) {s u : ℝ} (hs : 0 ≤ s) (hu : u < f s) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (u * firstHittingInverse D t ω)) P := by
  have hP := h.isSubordinator.isLevyProcess.isProbabilityMeasure
  have hE_meas : Measurable (firstHittingInverse D t) :=
    h.isSubordinator.measurable_firstHittingInverse t
  by_cases ht : 0 ≤ t
  · rcases le_or_gt u 0 with hu0 | hu0
    · refine Integrable.of_bound ((hE_meas.const_mul u).exp.aestronglyMeasurable) 1 ?_
      exact Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [firstHittingInverse_nonneg D t ω])
    · refine ⟨(hE_meas.const_mul u).exp.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      let g : ℕ → ℝ → ℝ≥0∞ := fun n y ↦
        (Set.Ioc (n : ℝ) ((n : ℝ) + 1)).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (u * ((n : ℝ) + 1)))) y
      have hpoint : ∀ ω, ‖Real.exp (u * firstHittingInverse D t ω)‖ₑ ≤
          ENNReal.ofReal (Real.exp u) + ∑' n : ℕ, g n (firstHittingInverse D t ω) := by
        intro ω
        rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
        let y := firstHittingInverse D t ω
        have hy0 : 0 ≤ y := firstHittingInverse_nonneg D t ω
        rcases le_or_gt y 1 with hy1 | hy1
        · have huy : u * y ≤ u := by nlinarith
          refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr huy)).trans ?_
          exact le_self_add
        · let k : ℕ := ⌊y⌋₊
          have hk_le : (k : ℝ) ≤ y := Nat.floor_le hy0
          have hy_lt : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
          rcases eq_or_lt_of_le hk_le with hky | hky
          · have hk1 : 1 < (k : ℝ) := hky ▸ hy1
            have hk_pos : 1 ≤ k := by exact_mod_cast (Nat.one_lt_cast.mp hk1).le
            let m : ℕ := k - 1
            have hm1 : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk_pos
            have hym : y ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
              refine ⟨?_, ?_⟩ <;> linarith
            have huy : u * y ≤ u * ((m : ℝ) + 1) := by nlinarith [hym.2]
            refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr huy)).trans ?_
            refine le_add_of_le_right ?_
            have hgm : g m y = ENNReal.ofReal (Real.exp (u * ((m : ℝ) + 1))) :=
              Set.indicator_of_mem hym _
            rw [← hgm]
            exact le_tsum (fun n ↦ g n y) m
          · have hyk : y ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := ⟨hky, hy_lt.le⟩
            have huy : u * y ≤ u * ((k : ℝ) + 1) := by nlinarith [hyk.2]
            refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr huy)).trans ?_
            refine le_add_of_le_right ?_
            have hgk : g k y = ENNReal.ofReal (Real.exp (u * ((k : ℝ) + 1))) :=
              Set.indicator_of_mem hyk _
            rw [← hgk]
            exact le_tsum (fun n ↦ g n y) k
      refine (lintegral_mono hpoint).trans_lt ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
      have hmeas_ind : ∀ n : ℕ, Measurable (fun ω ↦ g n (firstHittingInverse D t ω)) := fun n ↦
        (measurable_const.indicator measurableSet_Ioc).comp hE_meas
      rw [lintegral_tsum fun n ↦ (hmeas_ind n).aemeasurable]
      have hterm : ∀ n : ℕ,
          ∫⁻ ω, g n (firstHittingInverse D t ω) ∂P ≤
          ENNReal.ofReal (Real.exp (u + s * t) * (Real.exp (u - f s)) ^ n) := by
        intro n
        have hcomp : (fun ω ↦ g n (firstHittingInverse D t ω)) =
            (firstHittingInverse D t ⁻¹' Set.Ioc (n : ℝ) ((n : ℝ) + 1)).indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (u * ((n : ℝ) + 1)))) := rfl
        rw [hcomp, lintegral_indicator_const (measurableSet_Ioc.preimage hE_meas)]
        have hsub : firstHittingInverse D t ⁻¹' Set.Ioc (n : ℝ) ((n : ℝ) + 1) ⊆
            {ω | (n : ℝ) < firstHittingInverse D t ω} := fun _ hω ↦ hω.1
        have hm1 : P (firstHittingInverse D t ⁻¹' Set.Ioc (n : ℝ) ((n : ℝ) + 1)) ≤
            ENNReal.ofReal (Real.exp (s * t - (n : ℝ) * f s)) :=
          (measure_mono hsub).trans
            (h.measure_firstHittingInverse_gt_le ht (Nat.cast_nonneg n) hs)
        refine (mul_le_mul_right hm1 _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_nat_mul,
          ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by ring_nf; rfl))
      have hsum : Summable (fun n : ℕ ↦ Real.exp (u + s * t) * (Real.exp (u - f s)) ^ n) :=
        (summable_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
      refine (tsum_le_tsum hterm).trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (pow_nonneg (Real.exp_nonneg _) _)) hsum]
      exact ENNReal.ofReal_lt_top
  · have heq : (fun ω ↦ Real.exp (u * firstHittingInverse D t ω)) = fun _ ↦ 1 := by
      ext ω
      rw [firstHittingInverse_of_neg D (not_le.mp ht) ω, mul_zero, Real.exp_zero]
    rw [heq]
    exact integrable_const 1

private theorem zero_mem_interior_integrableExpSet_firstHittingInverse {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ}
    (h : HasSubordinatorLaplaceExponent P D f) (hpos : ∃ s > 0, 0 < f s) (t : ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet (firstHittingInverse D t) P) := by
  have hf1 : 0 < f 1 := bernstein_pos_on_Ioi_of_exists_pos h.isBernsteinFunction hpos zero_lt_one
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Ioo_mem_nhds (by linarith : -(f 1 / 2) < 0) (by linarith : 0 < f 1 / 2)]
    with u hu
  exact h.integrable_exp_mul_firstHittingInverse_of_lt zero_le_one (by linarith [hu.2]) t

/-- Finite moments of all nonnegative orders for the inverse subordinator of a nontrivial
subordinator. -/
theorem HasSubordinatorLaplaceExponent.integrable_rpow_firstHittingInverse {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ}
    (h : HasSubordinatorLaplaceExponent P D f) (hpos : ∃ s > 0, 0 < f s) (t : ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ firstHittingInverse D t ω ^ p) P :=
  integrable_rpow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_firstHittingInverse h hpos t) hp

/-- Membership in `L^q(P)` for all `q ≠ ∞` of the inverse subordinator of a nontrivial
subordinator. -/
theorem HasSubordinatorLaplaceExponent.memLp_firstHittingInverse {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ}
    (h : HasSubordinatorLaplaceExponent P D f) (hpos : ∃ s > 0, 0 < f s) (t : ℝ)
    {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (firstHittingInverse D t) q P := by
  lift q to ℝ≥0 using hq
  exact memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_firstHittingInverse h hpos t) q

private theorem measurableSet_firstHittingInverse_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → ℝ} (hD : IsSubordinator P D) (r : ℝ) :
    MeasurableSet {p : ℝ × Ω | firstHittingInverse D p.1 p.2 ≤ r} := by
  by_cases hr : 0 ≤ r
  · let Unb : Set (ℝ × Ω) := ⋃ n : ℕ, {p : ℝ × Ω | p.1 < D (n : ℝ) p.2}
    have hUnb_meas : MeasurableSet Unb :=
      MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_fst
        ((hD.isLevyProcess.measurable_eval (Nat.cast_nonneg n)).comp measurable_snd)
    have hUnb_iff : ∀ p : ℝ × Ω, p ∈ Unb ↔ ∃ u ≥ 0, p.1 < D u p.2 := fun p ↦ by
      simp only [Unb, mem_iUnion, mem_ofPred_eq, exists_nonneg_lt_iff_nat (hD.monotoneOn p.2) p.1]
    have heq : {p : ℝ × Ω | firstHittingInverse D p.1 p.2 ≤ r} =
        {p : ℝ × Ω | p.1 < 0} ∪ Unbᶜ ∪
          (Unb ∩ ⋂ k : ℕ, ⋃ (q : ℚ) (_ : 0 ≤ (q : ℝ)) (_ : (q : ℝ) < r + 1 / ((k : ℝ) + 1)),
            {p : ℝ × Ω | p.1 < D (q : ℝ) p.2}) := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_iInter, mem_iUnion]
      rcases lt_or_ge p.1 0 with hp0 | hp0
      · simp [hp0, hr]
      · simp only [not_lt_of_ge hp0, false_or]
        by_cases hpU : p ∈ Unb
        · simp only [hpU, not_true_eq_false, false_or, true_and]
          constructor
          · intro hle k
            have hlt : firstHittingInverse D p.1 p.2 < r + 1 / ((k : ℝ) + 1) :=
              hle.trans_lt (lt_add_of_pos_right r (by positivity))
            obtain ⟨q, hq0, hqa, htq⟩ :=
              (firstHittingInverse_lt_iff_rat (hD.monotoneOn p.2) hp0
                ((hUnb_iff p).mp hpU)).mp hlt
            exact ⟨q, hq0, hqa, htq⟩
          · intro hall
            by_contra hgt
            have hgt' : r < firstHittingInverse D p.1 p.2 := not_le.mp hgt
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt')
            obtain ⟨q, hq0, hqa, htq⟩ := hall k
            have hlt :=
              (firstHittingInverse_lt_iff_rat (hD.monotoneOn p.2) hp0
                ((hUnb_iff p).mp hpU)).mpr ⟨q, hq0, hqa, htq⟩
            linarith
        · simp only [hpU, not_false_eq_true, true_or, iff_true]
          rw [firstHittingInverse_of_not_exists D (mt (hUnb_iff p).mpr hpU)]
          exact hr
    rw [heq]
    refine ((measurableSet_lt measurable_fst measurable_const).union hUnb_meas.compl).union
      (hUnb_meas.inter ?_)
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦
      MeasurableSet.iUnion fun hq0 ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_lt measurable_fst
          ((hD.isLevyProcess.measurable_eval hq0).comp measurable_snd)
  · have heq : {p : ℝ × Ω | firstHittingInverse D p.1 p.2 ≤ r} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact (not_le.mp hr).trans_le (firstHittingInverse_nonneg D p.1 p.2)
    rw [heq]
    exact MeasurableSet.empty

private theorem integral_Ioi_exp_neg_mul_indicator_firstHittingInverse_le {Ω : Type*}
    {D : ℝ → Ω → ℝ} {ω : Ω} (hcad : IsCadlag (fun r : ℝ≥0 ↦ D r ω))
    (hmono : MonotoneOn (D · ω) (Ici 0))
    (hunb : ∀ M : ℝ, ∃ u ≥ 0, M < D u ω) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (hdr : 0 ≤ D r ω) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * ({u : ℝ | firstHittingInverse D u ω ≤ r}.indicator 1 t) =
      (1 - Real.exp (-s * D r ω)) / s := by
  have hae : (fun t : ℝ ↦
        Real.exp (-s * t) * ({u : ℝ | firstHittingInverse D u ω ≤ r}.indicator 1 t)) =ᵐ[
          volume.restrict (Ioi (0 : ℝ))]
      (Set.Ioc (0 : ℝ) (D r ω)).indicator (fun t ↦ Real.exp (-s * t)) := by
    have hsingleton : ({D r ω}ᶜ : Set ℝ) ∈ ae (volume.restrict (Ioi (0 : ℝ))) :=
      ae_restrict_of_ae (mem_ae_iff.mpr (by simp))
    filter_upwards [hsingleton, self_mem_ae_restrict measurableSet_Ioi] with t ht_ne ht_pos
    have ht0 : 0 ≤ t := le_of_lt ht_pos
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp ht_ne) with hlt | hgt
    · have hle : firstHittingInverse D t ω ≤ r := firstHittingInverse_le_of_lt ht0 hr hlt
      have hmem1 : t ∈ {u : ℝ | firstHittingInverse D u ω ≤ r} := hle
      have hmem2 : t ∈ Set.Ioc (0 : ℝ) (D r ω) := ⟨ht_pos, hlt.le⟩
      simp [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
    · have hnot1 : t ∉ {u : ℝ | firstHittingInverse D u ω ≤ r} := by
        intro hle
        have ht_le_E : t ≤ D (firstHittingInverse D t ω) ω :=
          le_apply_firstHittingInverse hcad hmono ht0 (hunb t)
        have hE_le_r : D (firstHittingInverse D t ω) ω ≤ D r ω :=
          hmono (firstHittingInverse_nonneg D t ω) hr hle
        linarith
      have hnot2 : t ∉ Set.Ioc (0 : ℝ) (D r ω) := fun hmem ↦ not_lt_of_ge hmem.2 hgt
      simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
    measurableSet_Ioc, Set.Ioc_inter_Ioi, max_eq_right le_rfl]
  rw [← intervalIntegral.integral_of_le hdr, TauCeti.integral_exp_mul (neg_ne_zero.mpr hs.ne')]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Laplace transform of the hitting-time cumulative distribution function `t ↦ P(E_t ≤ r)` for
any nontrivial subordinator `D`: for all `r ≥ 0` and `s > 0`,
`∫ t in Ioi 0, exp (-s * t) * P.real {ω | firstHittingInverse D t ω ≤ r} =
  (1 - exp (-r * f s)) / s`. -/
theorem HasSubordinatorLaplaceExponent.laplace_cdf_firstHittingInverse {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Ω → ℝ} {f : ℝ → ℝ}
    (h : HasSubordinatorLaplaceExponent P D f) (hpos : ∃ u > 0, 0 < f u)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * P.real {ω | firstHittingInverse D t ω ≤ r} =
      (1 - Real.exp (-r * f s)) / s := by
  have hP := h.isSubordinator.isLevyProcess.isProbabilityMeasure
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × Ω → ℝ := fun p ↦
    Real.exp (-s * p.1) * ({q : ℝ × Ω | firstHittingInverse D q.1 q.2 ≤ r}.indicator 1 p)
  have hS_meas : MeasurableSet {q : ℝ × Ω | firstHittingInverse D q.1 q.2 ≤ r} :=
    measurableSet_firstHittingInverse_le h.isSubordinator r
  have hF_meas : Measurable F :=
    (measurable_fst.const_mul (-s)).exp.mul (measurable_const.indicator hS_meas)
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-s * t)) μt :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hdom_int : Integrable (fun p : ℝ × Ω ↦ Real.exp (-s * p.1)) (μt.prod P) := by
    have hmul : Integrable (fun p : ℝ × Ω ↦ Real.exp (-s * p.1) * (1 : ℝ)) (μt.prod P) :=
      hexp_int.mul_prod (integrable_const (1 : ℝ))
    simpa only [mul_one] using hmul
  have hF_int : Integrable F (μt.prod P) := by
    refine hdom_int.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ {q : ℝ × Ω | firstHittingInverse D q.1 q.2 ≤ r}
    · simp [F, Set.indicator_of_mem hp, abs_of_pos (Real.exp_pos _)]
    · simp [F, Set.indicator_of_notMem hp, Real.exp_nonneg]
  have hlhs : ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * P.real {ω | firstHittingInverse D t ω ≤ r} =
      ∫ t, (∫ ω, F (t, ω) ∂P) ∂μt := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hsec : (fun ω ↦ F (t, ω)) =
        fun ω ↦ Real.exp (-s * t) * ({ω | firstHittingInverse D t ω ≤ r}.indicator 1 ω) := by
      ext ω; by_cases hω : firstHittingInverse D t ω ≤ r <;> simp [F, hω]
    rw [hsec, integral_const_mul, integral_indicator_one
      (measurableSet_le (h.isSubordinator.measurable_firstHittingInverse t) measurable_const)]
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs_ae : (fun ω ↦ ∫ t, F (t, ω) ∂μt) =ᵐ[P]
      fun ω ↦ (1 - Real.exp (-s * D r ω)) / s := by
    filter_upwards [h.ae_tendsto_atTop hpos] with ω hω
    have hunb : ∀ M : ℝ, ∃ u ≥ 0, M < D u ω := fun M ↦ by
      obtain ⟨R, hR⟩ := (tendsto_atTop_atTop.mp hω) (M + 1)
      exact ⟨max R 0, le_max_right R 0, by linarith [hR (max R 0) (le_max_left R 0)]⟩
    have hsec : (fun t ↦ F (t, ω)) = fun t ↦
        Real.exp (-s * t) * ({u : ℝ | firstHittingInverse D u ω ≤ r}.indicator 1 t) := by
      ext t; by_cases ht_le : firstHittingInverse D t ω ≤ r <;> simp [F, ht_le]
    change ∫ t, F (t, ω) ∂μt = (1 - Real.exp (-s * D r ω)) / s
    rw [hsec]
    exact integral_Ioi_exp_neg_mul_indicator_firstHittingInverse_le
      (h.isSubordinator.isLevyProcess.isCadlag ω) (h.isSubordinator.monotoneOn ω) hunb hr hs
      (h.isSubordinator.nonneg ω hr)
  rw [integral_congr_ae hrhs_ae]
  have hexp_Dr_int := integrable_exp_neg_mul_nonneg P
    (h.isSubordinator.isLevyProcess.measurable_eval hr)
    (fun ω ↦ h.isSubordinator.nonneg ω hr) hs.le
  rw [show (fun ω ↦ (1 - Real.exp (-s * D r ω)) / s) =
      fun ω ↦ s⁻¹ * (1 - Real.exp (-s * D r ω)) by ext ω; ring,
    integral_const_mul, integral_sub (integrable_const 1) hexp_Dr_int, integral_const,
    probReal_univ, one_smul, h.integral_exp_neg_mul hr hs.le]
  ring

end ProbabilityTheory
