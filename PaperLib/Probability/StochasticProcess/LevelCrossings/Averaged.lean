module

public import PaperLib.Probability.StochasticProcess.LevelCrossings.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability and Shift-Averaged Level Crossings

Borel measurability of upcrossing, downcrossing, uniform level-crossing, and shift-averaged
level-crossing functionals for continuous stochastic processes, together with the deterministic
properties and exact spatial integral identities of the shift-averaged crossing count
`K̄_{s, t}(ε, w) = ε⁻¹ ∫_{-ε/2}^{ε/2} K_{s, t}(ε, w + ρ) dρ`.

## Main declarations

* `ProbabilityTheory.measurable_upcrossings`, `ProbabilityTheory.measurable_downcrossings`,
  `ProbabilityTheory.measurable_levelCrossings`, `ProbabilityTheory.measurable_upcrossings_sub`,
  `ProbabilityTheory.measurable_downcrossings_sub`,
  `ProbabilityTheory.measurable_levelCrossings_add`:
  Borel measurability of crossing counts for continuous stochastic processes and spatial shifts.
* `ProbabilityTheory.avgLevelCrossings`, `ProbabilityTheory.avgLevelCrossings_def`,
  `ProbabilityTheory.avgLevelCrossings_of_le`, `ProbabilityTheory.avgLevelCrossings_nonneg`,
  `ProbabilityTheory.exists_forall_levelCrossings_add_le`,
  `ProbabilityTheory.intervalIntegrable_levelCrossings_add`,
  `ProbabilityTheory.integrable_upcrossings_sub`, `ProbabilityTheory.integrable_downcrossings_sub`,
  `ProbabilityTheory.avgLevelCrossings_add_const`, `ProbabilityTheory.avgLevelCrossings_shift_sub`,
  `ProbabilityTheory.avgLevelCrossings_scaling`, `ProbabilityTheory.avgLevelCrossings_add_le`,
  `ProbabilityTheory.avgLevelCrossings_le_add_one`: shift-averaged crossings, shift invariance,
  stationarity, scaling, and almost-additivity.
* `ProbabilityTheory.avgLevelCrossings_eq_inv_mul_integral_upcrossings_add_downcrossings`,
  `ProbabilityTheory.integral_upcrossingsBar_sub`, `ProbabilityTheory.measurable_avgLevelCrossings`:
  exact spatial integral identities and Borel measurability of `K̄_{s, t}(ε, X)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Measurability of level crossing functionals -/

section Measurability

private noncomputable def hitNonposAux (a t : ℝ) (w : ℝ → ℝ) : ℝ := by
  classical
  exact if ∃ r ∈ Set.Icc a t, w r ≤ 0 then sInf {r ∈ Set.Icc a t | w r ≤ 0} else t + 1

private lemma hitNonposAux_of_gt {a t : ℝ} (h : t < a) (w : ℝ → ℝ) :
    hitNonposAux a t w = t + 1 := by
  classical exact ite_eq_right_iff.mpr fun ⟨_, hr, _⟩ ↦ by linarith [hr.1, hr.2]

private lemma hitNonposAux_le_iff {w : ℝ → ℝ} (hw : Continuous w) {a t c : ℝ} (hct : c ≤ t) :
    hitNonposAux a t w ≤ c ↔ ∃ r ∈ Set.Icc a c, w r ≤ 0 := by
  classical
  dsimp only [hitNonposAux]; split_ifs with hex
  · have hbdd : BddBelow {r ∈ Set.Icc a t | w r ≤ 0} := ⟨a, fun _ hr ↦ hr.1.1⟩
    have hmem := (isClosed_Icc.inter (isClosed_Iic.preimage hw)).csInf_mem hex hbdd
    exact ⟨fun hle ↦ ⟨_, ⟨hmem.1.1, hle⟩, hmem.2⟩,
      fun ⟨r, hr, hwr⟩ ↦ (csInf_le hbdd ⟨⟨hr.1, hr.2.trans hct⟩, hwr⟩).trans hr.2⟩
  · exact ⟨fun h ↦ by linarith, fun ⟨r, hr, hwr⟩ ↦ (hex ⟨r, ⟨hr.1, hr.2.trans hct⟩, hwr⟩).elim⟩

private lemma hitNonposAux_spec {w : ℝ → ℝ} (hw : Continuous w) {a t : ℝ}
    (h : hitNonposAux a t w ≤ t) :
    a ≤ hitNonposAux a t w ∧ w (hitNonposAux a t w) ≤ 0 := by
  classical
  dsimp only [hitNonposAux] at h ⊢; split_ifs at h ⊢ with hex
  · have hbdd : BddBelow {r ∈ Set.Icc a t | w r ≤ 0} := ⟨a, fun _ hr ↦ hr.1.1⟩
    have hmem := (isClosed_Icc.inter (isClosed_Iic.preimage hw)).csInf_mem hex hbdd
    exact ⟨hmem.1.1, hmem.2⟩
  · linarith

private noncomputable def upcrossingTimeAux (s t ε : ℝ) (w : ℝ → ℝ) : ℕ → ℝ
  | 0 => s
  | k + 1 => hitNonposAux (hitNonposAux (upcrossingTimeAux s t ε w k) t w) t (fun r ↦ ε - w r)

private lemma upcrossingTimeAux_succ_eq (s t ε : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    upcrossingTimeAux s t ε w (n + 1) =
      upcrossingTimeAux (upcrossingTimeAux s t ε w 1) t ε w n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    change hitNonposAux (hitNonposAux (upcrossingTimeAux s t ε w (j + 1)) t w) t
        (fun r ↦ ε - w r) =
      hitNonposAux (hitNonposAux (upcrossingTimeAux (upcrossingTimeAux s t ε w 1) t ε w j) t w) t _
    rw [ih]

private lemma upcrossingTimeAux_step_eq {w : ℝ → ℝ} (hw : Continuous w) {s t ε : ℝ} (hε : 0 < ε) :
    let τ₁ := upcrossingTimeAux s t ε w 1
    (τ₁ ≤ t → upcrossings s t ε w = 1 + upcrossings τ₁ t ε w) ∧
    (t < τ₁ → upcrossings s t ε w = 0) := by
  have hw' : Continuous (fun r ↦ ε - w r) := by fun_prop
  set σ₀ := hitNonposAux s t w; set τ₁ := hitNonposAux σ₀ t (fun r ↦ ε - w r)
  have hge : ∀ p ∈ upcrossingSet s t ε w, σ₀ ≤ p.1 ∧ τ₁ ≤ p.2 := fun p hp ↦ by
    have hσ : σ₀ ≤ p.1 := (hitNonposAux_le_iff hw (hp.2.1.le.trans hp.2.2.1)).mpr
      ⟨p.1, ⟨hp.1, le_rfl⟩, hp.2.2.2.1.le⟩
    exact ⟨hσ, (hitNonposAux_le_iff hw' hp.2.2.1).mpr
      ⟨p.2, ⟨hσ.trans hp.2.1.le, le_rfl⟩, by linarith [hp.2.2.2.2.1]⟩⟩
  refine ⟨fun hτ₁ ↦ ?_, fun hτ₁ ↦ by
    simp [upcrossings_def, Set.eq_empty_of_forall_notMem fun p hp ↦
      hτ₁.not_ge ((hge p hp).2.trans hp.2.2.1)]⟩
  change τ₁ ≤ t at hτ₁; change upcrossings s t ε w = 1 + upcrossings τ₁ t ε w
  obtain ⟨hστ, hεw⟩ := hitNonposAux_spec hw' hτ₁
  obtain ⟨hsσ, hwσ⟩ := hitNonposAux_spec hw (hστ.trans hτ₁)
  have hστ' : σ₀ ≤ τ₁ := hστ; have hεw' : ε - w τ₁ ≤ 0 := hεw; have hwσ' : w σ₀ ≤ 0 := hwσ
  obtain ⟨u₁, v₁, hσu₁, hu₁v₁, hv₁τ₁, hwu₁, hwv₁, hmid⟩ := exists_upcrossing_of_le_of_ge hw
    (lt_of_le_of_ne hστ' fun e ↦ by rw [e] at hwσ'; linarith) hε hwσ' (by linarith)
  have hv₁_eq : v₁ = τ₁ := le_antisymm hv₁τ₁ <|
    (hitNonposAux_le_iff hw' (hv₁τ₁.trans hτ₁)).mpr ⟨v₁, ⟨hσu₁.trans hu₁v₁.le, le_rfl⟩, by linarith⟩
  have hp₁ : (u₁, τ₁) ∈ upcrossingSet s t ε w :=
    ⟨hsσ.trans hσu₁, hv₁_eq ▸ hu₁v₁, hτ₁, hwu₁, hv₁_eq ▸ hwv₁, hv₁_eq ▸ hmid⟩
  have hset : upcrossingSet s t ε w = insert (u₁, τ₁) (upcrossingSet τ₁ t ε w) := by
    ext p; simp only [Set.mem_insert_iff]
    refine ⟨fun hp ↦ if heq : p = (u₁, τ₁) then Or.inl heq else Or.inr ?_,
      fun h ↦ h.elim (fun e ↦ e ▸ hp₁) fun hp ↦
        ⟨(hsσ.trans hστ').trans hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩⟩
    rcases upcrossingSet_disjoint hp hp₁ heq with hle | hle
    · linarith [(hge p hp).2, hv₁_eq ▸ hu₁v₁]
    · exact ⟨hle, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have hnot : (u₁, τ₁) ∉ upcrossingSet τ₁ t ε w := fun h ↦ (hv₁_eq ▸ hu₁v₁).not_ge h.1
  rw [upcrossings_def, upcrossings_def, hset,
    Set.ncard_insert_of_notMem hnot (upcrossingSet_finite hw)]; omega

private lemma le_upcrossings_iff_upcrossingTimeAux_le {w : ℝ → ℝ} (hw : Continuous w)
    {s t ε : ℝ} (hst : s ≤ t) (hε : 0 < ε) (k : ℕ) :
    k ≤ upcrossings s t ε w ↔ upcrossingTimeAux s t ε w k ≤ t := by
  induction k generalizing s with
  | zero => simp [upcrossingTimeAux, hst]
  | succ k ih =>
    rw [upcrossingTimeAux_succ_eq]
    obtain ⟨hstep, hzero⟩ := upcrossingTimeAux_step_eq hw hε (s := s) (t := t)
    by_cases h1 : upcrossingTimeAux s t ε w 1 ≤ t
    · rw [hstep h1, Nat.succ_le_iff, Nat.lt_iff_add_one_le, add_comm 1, Nat.add_le_add_iff_right,
        ih h1]
    · have hgt : t < upcrossingTimeAux s t ε w 1 := not_le.mp h1
      rw [hzero hgt]
      have hge_t : ∀ j, t < upcrossingTimeAux (upcrossingTimeAux s t ε w 1) t ε w j := fun j ↦ by
        induction j with
        | zero => exact hgt
        | succ j ihj =>
          change t < hitNonposAux
            (hitNonposAux (upcrossingTimeAux (upcrossingTimeAux s t ε w 1) t ε w j) t w)
            t (fun r ↦ ε - w r)
          rw [hitNonposAux_of_gt ihj, hitNonposAux_of_gt (by linarith)]; linarith
      exact ⟨fun h ↦ by omega, fun h ↦ ((hge_t k).not_ge h).elim⟩

private lemma measurable_hitNonposAux {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun r ↦ X r ω)) (hmeas : ∀ r, Measurable (X r))
    {α : Ω → ℝ} (hα : Measurable α) (t : ℝ) :
    Measurable (fun ω ↦ hitNonposAux (α ω) t (fun r ↦ X r ω)) := by
  have hle : ∀ c : ℝ, c ≤ t →
      MeasurableSet {ω : Ω | hitNonposAux (α ω) t (fun r ↦ X r ω) ≤ c} := fun c hct ↦ by
    have hset : {ω : Ω | hitNonposAux (α ω) t (fun r ↦ X r ω) ≤ c} =
        ({ω : Ω | α ω = c} ∩ {ω : Ω | X c ω ≤ 0}) ∪
        ({ω : Ω | α ω < c} ∩ ⋂ m : ℕ, ⋃ q : ℚ,
          {ω : Ω | α ω < (q : ℝ)} ∩ {ω : Ω | (q : ℝ) < c} ∩
            {ω : Ω | X (q : ℝ) ω < 1 / ((m : ℝ) + 1)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_iUnion, hitNonposAux_le_iff (hcont ω) hct]
      constructor
      · rintro ⟨r, ⟨h1, h2⟩, hwr⟩
        rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
        · exact Or.inl ⟨heq, by rwa [show r = c by linarith] at hwr⟩
        · refine Or.inr ⟨hlt, fun m ↦ ?_⟩
          obtain ⟨δ, hδ, hδw⟩ :=
            Metric.continuous_iff.mp (hcont ω) r (1 / ((m : ℝ) + 1)) (by positivity)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (α ω) (r - δ) < min c (r + δ) by
            simp only [max_lt_iff, lt_min_iff]
            exact ⟨⟨hlt, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
          refine ⟨q, ⟨(le_max_left _ _).trans_lt hq1, hq2.trans_le (min_le_left _ _)⟩, ?_⟩
          have hdist : dist (q : ℝ) r < δ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_max_right (α ω) (r - δ)], by linarith [min_le_right c (r + δ)]⟩
          have := hδw q hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      · rintro (⟨heq, hwc⟩ | ⟨hlt, hall⟩)
        · exact ⟨c, ⟨heq.le, le_rfl⟩, hwc⟩
        · choose q hq_int hq_val using hall
          obtain ⟨r, hr, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq
            (x := fun m ↦ (q m : ℝ)) fun m ↦ ⟨(hq_int m).1.le, (hq_int m).2.le⟩
          have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((φ m : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
          exact ⟨r, hr, le_of_tendsto_of_tendsto ((hcont ω).continuousAt.tendsto.comp hφ_lim) hinv
            (Eventually.of_forall fun m ↦ (hq_val (φ m)).le)⟩
    rw [hset]
    exact ((measurableSet_eq_fun hα measurable_const).inter
        (measurableSet_le (hmeas c) measurable_const)).union
      ((measurableSet_lt hα measurable_const).inter
        (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
          ((measurableSet_lt hα measurable_const).inter
            (measurableSet_lt measurable_const measurable_const)).inter
            (measurableSet_lt (hmeas _) measurable_const)))
  refine measurable_of_Iic fun c ↦ ?_
  by_cases hct : c ≤ t; · exact hle c hct
  have hbound : ∀ ω, hitNonposAux (α ω) t (fun r ↦ X r ω) ≤ t ∨
      hitNonposAux (α ω) t (fun r ↦ X r ω) = t + 1 := fun ω ↦ by
    classical
    dsimp only [hitNonposAux]; split_ifs with hex
    · left; obtain ⟨r, hr, hwr⟩ := hex
      exact (csInf_le (⟨α ω, fun _ h ↦ h.1.1⟩ : BddBelow {r ∈ Set.Icc (α ω) t | X r ω ≤ 0})
        ⟨hr, hwr⟩).trans hr.2
    · exact Or.inr rfl
  by_cases hc1 : t + 1 ≤ c
  · rw [show (fun ω ↦ hitNonposAux (α ω) t (fun r ↦ X r ω)) ⁻¹' Set.Iic c = Set.univ by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      rcases hbound ω with h | h <;> linarith]; exact MeasurableSet.univ
  · rw [show (fun ω ↦ hitNonposAux (α ω) t (fun r ↦ X r ω)) ⁻¹' Set.Iic c =
        {ω : Ω | hitNonposAux (α ω) t (fun r ↦ X r ω) ≤ t} by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (hbound ω).elim id fun he ↦ by linarith, fun h ↦ h.trans (not_le.mp hct).le⟩]
    exact hle t le_rfl

/-- Measurability of `ω ↦ U_{s, t}(ε, X · ω)` for a continuous process `X`. -/
theorem measurable_upcrossings {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun r ↦ X r ω)) (hmeas : ∀ r, Measurable (X r))
    (s t ε : ℝ) : Measurable (fun ω ↦ upcrossings s t ε (fun r ↦ X r ω)) := by
  by_cases hst : t ≤ s; · simp [upcrossings_of_le hst]
  by_cases hε : ε ≤ 0; · simp [upcrossings_of_eps_nonpos hε]
  push Not at hst hε
  have hτ : ∀ k : ℕ, Measurable (fun ω ↦ upcrossingTimeAux s t ε (fun r ↦ X r ω) k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact measurable_hitNonposAux (fun ω ↦ continuous_const.sub (hcont ω))
        (fun r ↦ measurable_const.sub (hmeas r)) (measurable_hitNonposAux hcont hmeas ih t) t
  have hge : ∀ k : ℕ, MeasurableSet {ω : Ω | k ≤ upcrossings s t ε (fun r ↦ X r ω)} := fun k ↦ by
    rw [show {ω : Ω | k ≤ upcrossings s t ε (fun r ↦ X r ω)} =
        {ω : Ω | upcrossingTimeAux s t ε (fun r ↦ X r ω) k ≤ t} by
      ext ω; exact le_upcrossings_iff_upcrossingTimeAux_le (hcont ω) hst.le hε k]
    exact measurableSet_le (hτ k) measurable_const
  refine measurable_to_countable' fun k ↦ ?_
  rw [show (fun ω ↦ upcrossings s t ε (fun r ↦ X r ω)) ⁻¹' {k} =
      {ω : Ω | k ≤ upcrossings s t ε (fun r ↦ X r ω)} \
        {ω : Ω | k + 1 ≤ upcrossings s t ε (fun r ↦ X r ω)} by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega]
  exact (hge k).diff (hge (k + 1))

/-- Measurability of `ω ↦ D_{s, t}(ε, X · ω)` for a continuous process `X`. -/
theorem measurable_downcrossings {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun r ↦ X r ω)) (hmeas : ∀ r, Measurable (X r))
    (s t ε : ℝ) : Measurable (fun ω ↦ downcrossings s t ε (fun r ↦ X r ω)) :=
  measurable_upcrossings (fun ω ↦ continuous_const.sub (hcont ω))
    (fun r ↦ measurable_const.sub (hmeas r)) s t ε

/-- Measurability of `ω ↦ K_{s, t}(ε, X · ω)` for a continuous process `X`. -/
theorem measurable_levelCrossings {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun r ↦ X r ω)) (hmeas : ∀ r, Measurable (X r))
    (s t ε : ℝ) : Measurable (fun ω ↦ levelCrossings s t ε (fun r ↦ X r ω)) := by
  by_cases hε : ε ≤ 0; · simp [levelCrossings_of_eps_nonpos hε]
  push Not at hε
  let g : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℤ, ((upcrossings s t ε (fun r ↦ X r ω - k * ε) +
      downcrossings s t ε (fun r ↦ X r ω - k * ε) : ℕ) : ℝ≥0∞)
  have hg_meas : Measurable g := Measurable.tsum fun k ↦ measurable_from_top.comp
    ((measurable_upcrossings (X := fun r ω ↦ X r ω - k * ε)
      (fun ω ↦ (hcont ω).sub continuous_const) (fun r ↦ (hmeas r).sub measurable_const) s t ε).add
      (measurable_downcrossings (X := fun r ω ↦ X r ω - k * ε)
        (fun ω ↦ (hcont ω).sub continuous_const)
        (fun r ↦ (hmeas r).sub measurable_const) s t ε))
  have hg_eq : ∀ ω, g ω = (levelCrossings s t ε (fun r ↦ X r ω) : ℝ≥0∞) := fun ω ↦ by
    dsimp only [g]; rw [levelCrossings_eq_tsum_upcrossings_add_downcrossings (hcont ω) hε]
    have hsupp := finite_support_upcrossings_add_downcrossings (hcont ω) hε (s := s) (t := t)
    have hz : ∀ k ∉ hsupp.toFinset, upcrossings s t ε (fun r ↦ X r ω - k * ε) +
        downcrossings s t ε (fun r ↦ X r ω - k * ε) = 0 := fun _ hk ↦
      by_contra fun h ↦ hk (hsupp.mem_toFinset.mpr h)
    rw [tsum_eq_sum hz, tsum_eq_sum (fun k hk ↦ by simp [hz k hk]), Nat.cast_sum]
  refine measurable_to_countable' fun n ↦ ?_
  rw [show (fun ω ↦ levelCrossings s t ε (fun r ↦ X r ω)) ⁻¹' {n} = g ⁻¹' {(n : ℝ≥0∞)} by
    ext ω; simp [hg_eq ω]]
  exact hg_meas (measurableSet_singleton _)

lemma measurable_upcrossings_sub {w : ℝ → ℝ} (hw : Continuous w) (s t ε : ℝ) :
    Measurable (fun a : ℝ ↦ upcrossings s t ε (fun r ↦ w r - a)) :=
  measurable_upcrossings (X := fun r a ↦ w r - a) (fun _ ↦ hw.sub continuous_const)
    (fun _ ↦ measurable_const.sub measurable_id) s t ε

lemma measurable_downcrossings_sub {w : ℝ → ℝ} (hw : Continuous w) (s t ε : ℝ) :
    Measurable (fun a : ℝ ↦ downcrossings s t ε (fun r ↦ w r - a)) :=
  measurable_downcrossings (X := fun r a ↦ w r - a) (fun _ ↦ hw.sub continuous_const)
    (fun _ ↦ measurable_const.sub measurable_id) s t ε

lemma measurable_levelCrossings_add {w : ℝ → ℝ} (hw : Continuous w) (s t ε : ℝ) :
    Measurable (fun ρ : ℝ ↦ levelCrossings s t ε (fun r ↦ w r + ρ)) :=
  measurable_levelCrossings (X := fun r ρ ↦ w r + ρ) (fun _ ↦ hw.add continuous_const)
    (fun _ ↦ measurable_const.add measurable_id) s t ε

end Measurability

/-! ### Shift-averaged level crossings and exact integral identities -/

section AvgLevelCrossings

/-- The shift-averaged `ε`-level crossing count
`K̄_{s, t}(ε, w) = ε⁻¹ * ∫ ρ in (-ε / 2)..(ε / 2), K_{s, t}(ε, w + ρ)`. -/
noncomputable def avgLevelCrossings (s t ε : ℝ) (w : ℝ → ℝ) : ℝ :=
  ε⁻¹ * ∫ ρ in (-ε / 2)..(ε / 2), (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ)

lemma avgLevelCrossings_def (s t ε : ℝ) (w : ℝ → ℝ) :
    avgLevelCrossings s t ε w =
      ε⁻¹ * ∫ ρ in (-ε / 2)..(ε / 2), (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ) := rfl

lemma avgLevelCrossings_of_le {s t ε : ℝ} (hst : t ≤ s) (w : ℝ → ℝ) :
    avgLevelCrossings s t ε w = 0 := by simp [avgLevelCrossings_def, levelCrossings_of_le hst]

lemma avgLevelCrossings_nonneg {s t ε : ℝ} (hε : 0 ≤ ε) (w : ℝ → ℝ) :
    0 ≤ avgLevelCrossings s t ε w :=
  mul_nonneg (inv_nonneg.mpr hε)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Nat.cast_nonneg _)

/-- Uniform shift-independent upper bound on `K_{s, t}(ε, w + ρ)` for continuous `w` and `ε > 0`. -/
theorem exists_forall_levelCrossings_add_le {w : ℝ → ℝ} (hw : Continuous w)
    (s t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ ρ : ℝ, (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ) ≤ C := by
  by_cases hst : t ≤ s; · exact ⟨0, fun _ ↦ by simp [levelCrossings_of_le hst]⟩
  push Not at hst
  obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous hw.continuousOn) ε hε
  refine ⟨(t - s) / δ, fun ρ ↦ (le_div_iff₀ hδ).mpr <|
    levelCrossings_mul_le_of_osc (by fun_prop : Continuous fun r ↦ w r + ρ) hst hε (δ := δ)
      fun x hx y hy hxy habs ↦ by_contra fun hlt ↦ ?_⟩
  have hwd := hδw y hy x hx
    (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]; exact not_le.mp hlt)
  rw [Real.dist_eq] at hwd; rw [add_sub_add_right_eq_sub] at habs; linarith

lemma intervalIntegrable_levelCrossings_add {w : ℝ → ℝ} (hw : Continuous w)
    (s t : ℝ) {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    IntervalIntegrable (fun ρ : ℝ ↦ (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ)) volume a b := by
  obtain ⟨C, hC⟩ := exists_forall_levelCrossings_add_le hw s t hε
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ max C 0) intervalIntegrable_const
    (measurable_from_top.comp (measurable_levelCrossings_add hw s t ε)).aestronglyMeasurable
    (Eventually.of_forall fun ρ ↦ ?_)
  dsimp only; rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact (hC ρ).trans (le_max_left _ _)

private lemma integrable_crossing_sub_aux {w : ℝ → ℝ} (hw : Continuous w) (s t : ℝ) {ε : ℝ}
    (hε : 0 < ε) {f : ℝ → ℕ} (hf_meas : Measurable f)
    (hf_le : ∀ a, f a ≤ levelCrossings s t ε (fun r ↦ w r + (-a)))
    (hf_zero : ∀ a, (∀ r ∈ Set.Icc s t, |w r| < |a|) → f a = 0) :
    Integrable (fun a : ℝ ↦ (f a : ℝ)) volume := by
  by_cases hst : t ≤ s
  · refine (integrable_zero _ _ _).congr (Eventually.of_forall fun a ↦ ?_)
    have h0 := hf_le a; rw [levelCrossings_of_le hst] at h0; simp [Nat.eq_zero_of_le_zero h0]
  push Not at hst
  obtain ⟨C, hC⟩ := exists_forall_levelCrossings_add_le hw s t hε
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s) (b := t)).image hw).isBounded.subset_closedBall 0
  have hbound : ∀ r ∈ Set.Icc s t, |w r| ≤ M := fun r hr ↦ by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨r, hr, rfl⟩
  refine Integrable.mono' (g := (Set.Icc (-M) M).indicator (fun _ ↦ max C 0))
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    (measurable_from_top.comp hf_meas).aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  by_cases ha : a ∈ Set.Icc (-M) M
  · rw [Set.indicator_of_mem ha]
    exact (Nat.cast_le.mpr (hf_le a)).trans ((hC (-a)).trans (le_max_left _ _))
  · rw [Set.indicator_of_notMem ha,
      hf_zero a fun r hr ↦ (hbound r hr).trans_lt (by_contra fun h ↦ ha (abs_le.mp (not_lt.mp h))),
      Nat.cast_zero]

lemma integrable_upcrossings_sub {w : ℝ → ℝ} (hw : Continuous w) (s t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun a : ℝ ↦ (upcrossings s t ε (fun r ↦ w r - a) : ℝ)) volume :=
  integrable_crossing_sub_aux hw s t hε (measurable_upcrossings_sub hw s t ε)
    (fun a ↦ by
      have hc : Continuous (fun r ↦ w r - a) := by fun_prop
      simpa [sub_eq_add_neg] using upcrossings_le_levelCrossings hc hε (s := s) (t := t))
    (fun _ h ↦ upcrossings_eq_zero_of_abs_gt h)

lemma integrable_downcrossings_sub {w : ℝ → ℝ} (hw : Continuous w) (s t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun a : ℝ ↦ (downcrossings s t ε (fun r ↦ w r - a) : ℝ)) volume :=
  integrable_crossing_sub_aux hw s t hε (measurable_downcrossings_sub hw s t ε)
    (fun a ↦ by
      have hc : Continuous (fun r ↦ w r - a) := by fun_prop
      simpa [sub_eq_add_neg] using downcrossings_le_levelCrossings hc hε (s := s) (t := t))
    (fun _ h ↦ downcrossings_eq_zero_of_abs_gt h)

/-- Shift invariance `K̄_{s, t}(ε, w + c) = K̄_{s, t}(ε, w)`. -/
theorem avgLevelCrossings_add_const (s t ε : ℝ) (w : ℝ → ℝ) (c : ℝ) :
    avgLevelCrossings s t ε (fun r ↦ w r + c) = avgLevelCrossings s t ε w := by
  rw [avgLevelCrossings_def, avgLevelCrossings_def]; congr 1
  let F : ℝ → ℝ := fun ρ ↦ (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ)
  have hper : Function.Periodic F ε := fun ρ ↦ by
    have h := levelCrossings_add_int_mul s t ε (fun r ↦ w r + ρ) 1
    simp only [Int.cast_one, one_mul] at h
    simpa [F, add_assoc] using congrArg (fun n : ℕ ↦ (n : ℝ)) h
  have hshift : (fun ρ : ℝ ↦ (levelCrossings s t ε (fun r ↦ w r + c + ρ) : ℝ)) =
      fun ρ : ℝ ↦ F (ρ + c) := by ext ρ; simp only [F]; congr 2; ext r; ring
  rw [hshift, intervalIntegral.integral_comp_add_right F c,
    show ε / 2 + c = -ε / 2 + c + ε by ring, show ε / 2 = -ε / 2 + ε by ring]
  exact hper.intervalIntegral_add_eq (-ε / 2 + c) (-ε / 2)

/-- Stationarity identity `K̄_{s, t}(ε, w) = K̄_{0, t - s}(ε, w(s + ·) - w s)`. -/
theorem avgLevelCrossings_shift_sub (s t ε : ℝ) (w : ℝ → ℝ) :
    avgLevelCrossings s t ε w = avgLevelCrossings 0 (t - s) ε (fun r ↦ w (s + r) - w s) := by
  have h1 : avgLevelCrossings s t ε w = avgLevelCrossings 0 (t - s) ε (fun r ↦ w (s + r)) := by
    simp only [avgLevelCrossings_def]; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [levelCrossings_shift]
  rw [h1, ← avgLevelCrossings_add_const 0 (t - s) ε (fun r ↦ w (s + r)) (-w s)]
  simp [sub_eq_add_neg]

/-- Pathwise scaling of `avgLevelCrossings`. -/
theorem avgLevelCrossings_scaling {w : ℝ → ℝ} (hw : Continuous w) {s t ε lam c : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hc : 0 < c) :
    avgLevelCrossings s t ε w =
      avgLevelCrossings (c * s) (c * t) (lam * ε) (fun r ↦ lam * w (r / c)) := by
  rw [avgLevelCrossings_def, avgLevelCrossings_def]
  have hscale : ∀ ρ : ℝ, (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ) =
      (levelCrossings (c * s) (c * t) (lam * ε) (fun r ↦ lam * w (r / c) + lam * ρ) : ℝ) :=
    fun ρ ↦ by
      have hwc : Continuous (fun r ↦ w r + ρ) := by fun_prop
      simpa [mul_add] using congrArg (fun n : ℕ ↦ (n : ℝ))
        (levelCrossings_scaling hwc hε hlam hc (s := s) (t := t))
  simp_rw [hscale]
  rw [intervalIntegral.integral_comp_mul_left
    (fun ρ : ℝ ↦ (levelCrossings (c * s) (c * t) (lam * ε) (fun r ↦ lam * w (r / c) + ρ) : ℝ))
    hlam.ne', show lam * (-ε / 2) = -(lam * ε) / 2 by ring,
    show lam * (ε / 2) = lam * ε / 2 by ring, smul_eq_mul, ← mul_assoc, ← mul_inv, mul_comm ε lam]

/-- Superadditivity of `avgLevelCrossings`. -/
theorem avgLevelCrossings_add_le {w : ℝ → ℝ} (hw : Continuous w) {r s t ε : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) (hε : 0 < ε) :
    avgLevelCrossings r s ε w + avgLevelCrossings s t ε w ≤ avgLevelCrossings r t ε w := by
  simp only [avgLevelCrossings_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  rw [← intervalIntegral.integral_add (intervalIntegrable_levelCrossings_add hw r s hε _ _)
    (intervalIntegrable_levelCrossings_add hw s t hε _ _)]
  exact intervalIntegral.integral_mono_on (by linarith)
    ((intervalIntegrable_levelCrossings_add hw r s hε _ _).add
      (intervalIntegrable_levelCrossings_add hw s t hε _ _))
    (intervalIntegrable_levelCrossings_add hw r t hε _ _) fun ρ _ ↦ by
      exact_mod_cast levelCrossings_add_le (by fun_prop : Continuous fun x ↦ w x + ρ) hrs hst

/-- Almost-subadditivity of `avgLevelCrossings`. -/
theorem avgLevelCrossings_le_add_one {w : ℝ → ℝ} (hw : Continuous w) {r s t ε : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) (hε : 0 < ε) :
    avgLevelCrossings r t ε w ≤ avgLevelCrossings r s ε w + avgLevelCrossings s t ε w + 1 := by
  simp only [avgLevelCrossings_def]
  have h1 : (1 : ℝ) = ε⁻¹ * ∫ _ in (-ε / 2)..(ε / 2), (1 : ℝ) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hε.ne']; ring
  rw [h1, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  have hint := (intervalIntegrable_levelCrossings_add hw r s hε (-ε / 2) (ε / 2)).add
    (intervalIntegrable_levelCrossings_add hw s t hε (-ε / 2) (ε / 2))
  rw [← intervalIntegral.integral_add (intervalIntegrable_levelCrossings_add hw r s hε _ _)
    (intervalIntegrable_levelCrossings_add hw s t hε _ _),
    ← intervalIntegral.integral_add hint intervalIntegrable_const]
  exact intervalIntegral.integral_mono_on (by linarith)
    (intervalIntegrable_levelCrossings_add hw r t hε _ _) (hint.add intervalIntegrable_const)
    fun ρ _ ↦ by
      exact_mod_cast levelCrossings_le_add_one (by fun_prop : Continuous fun x ↦ w x + ρ) hrs hst

/-- Exact spatial integral identity for shift-averaged crossings:
`K̄_{s, t}(ε, w) = ε⁻¹ * ∫ a, (U_{s, t}(ε, w - a) + D_{s, t}(ε, w - a)) da`. -/
theorem avgLevelCrossings_eq_inv_mul_integral_upcrossings_add_downcrossings
    {w : ℝ → ℝ} (hw : Continuous w) (s t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    avgLevelCrossings s t ε w =
      ε⁻¹ * ∫ a : ℝ, ((upcrossings s t ε (fun r ↦ w r - a) +
        downcrossings s t ε (fun r ↦ w r - a) : ℕ) : ℝ) := by
  rw [avgLevelCrossings_def]; congr 1
  by_cases hst : t ≤ s
  · simp [levelCrossings_of_le hst, upcrossings_of_le hst, downcrossings_of_le hst]
  push Not at hst
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s) (b := t)).image hw).isBounded.subset_closedBall 0
  have hbound : ∀ r ∈ Set.Icc s t, |w r| ≤ M := fun r hr ↦ by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨r, hr, rfl⟩
  have h0M : 0 ≤ M := (abs_nonneg (w s)).trans (hbound s ⟨le_rfl, hst.le⟩)
  let K : ℕ := Nat.ceil ((M + ε / 2) / ε) + 2
  have hK_bound : M + ε / 2 < (K : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (by dsimp [K]; push_cast; linarith [Nat.le_ceil ((M + ε / 2) / ε)])
  let idx : ℕ → ℤ := fun j ↦ -(K : ℤ) + (j : ℤ)
  set F : Finset ℤ := (Finset.range (2 * K + 1)).image idx
  let g : ℝ → ℝ := fun a ↦ ((upcrossings s t ε (fun r ↦ w r - a) +
    downcrossings s t ε (fun r ↦ w r - a) : ℕ) : ℝ)
  have hg_zero : ∀ a : ℝ, M < |a| → g a = 0 := fun a ha ↦ by
    simp [g, upcrossings_eq_zero_of_abs_gt fun r hr ↦ (hbound r hr).trans_lt ha,
      downcrossings_eq_zero_of_abs_gt fun r hr ↦ (hbound r hr).trans_lt ha]
  have hg_int : Integrable g volume :=
    ((integrable_upcrossings_sub hw s t hε).add (integrable_downcrossings_sub hw s t hε)).congr
      (Eventually.of_forall fun a ↦ by simp [g])
  have hcongr : ∫ ρ in (-ε / 2)..(ε / 2), (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ) =
      ∫ ρ in (-ε / 2)..(ε / 2), ∑ k ∈ F, g ((k : ℝ) * ε - ρ) := by
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hρ
    rw [levelCrossings_eq_tsum_upcrossings_add_downcrossings
      (by fun_prop : Continuous fun r ↦ w r + ρ) hε]
    have hsupp : ∀ k ∉ F, upcrossings s t ε (fun r ↦ w r + ρ - k * ε) +
        downcrossings s t ε (fun r ↦ w r + ρ - k * ε) = 0 := fun k hk ↦ by
      have hk_out : k < -(K : ℤ) ∨ (K : ℤ) < k := by_contra fun h ↦ by
        push Not at h
        exact hk (Finset.mem_image.mpr ⟨(k + (K : ℤ)).toNat,
          Finset.mem_range.mpr (by omega), by dsimp [idx]; omega⟩)
      have hgt : (K : ℝ) < |(k : ℝ)| := by
        rcases hk_out with h1 | h2
        · have h1' : (k : ℝ) < -(K : ℝ) := by exact_mod_cast h1
          rw [abs_of_neg (by linarith [show (0 : ℝ) < K by positivity])]; linarith
        · have h2' : (K : ℝ) < (k : ℝ) := by exact_mod_cast h2
          rw [abs_of_pos (by linarith [show (0 : ℝ) < K by positivity])]; exact h2'
      have habs : M < |k * ε - ρ| := by
        have htri := abs_sub_abs_le_abs_sub ((k : ℝ) * ε) ρ; rw [abs_mul, abs_of_pos hε] at htri
        have hρ_abs : |ρ| ≤ ε / 2 := abs_le.mpr ⟨by linarith [hρ.1], hρ.2⟩
        linarith [mul_lt_mul_of_pos_right hgt hε]
      have h1 : (fun r ↦ w r + ρ - k * ε) = (fun r ↦ w r - (k * ε - ρ)) := by ext r; ring
      rw [h1, upcrossings_eq_zero_of_abs_gt fun r hr ↦ (hbound r hr).trans_lt habs,
        downcrossings_eq_zero_of_abs_gt fun r hr ↦ (hbound r hr).trans_lt habs]
    rw [tsum_eq_sum hsupp, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [g, show (fun r ↦ w r + ρ - k * ε) = (fun r ↦ w r - (k * ε - ρ)) by ext r; ring]
  have hsum_int : ∫ ρ in (-ε / 2)..(ε / 2), ∑ k ∈ F, g ((k : ℝ) * ε - ρ) =
      ∑ k ∈ F, ∫ ρ in (-ε / 2)..(ε / 2), g ((k : ℝ) * ε - ρ) :=
    intervalIntegral.integral_finsetSum fun k _ ↦ by
      simpa [sub_sub_cancel] using (hg_int.intervalIntegrable (a := (k : ℝ) * ε - (-ε / 2))
        (b := (k : ℝ) * ε - ε / 2)).comp_sub_left ((k : ℝ) * ε)
  rw [hcongr, hsum_int]
  have hpiece : ∀ k : ℤ, ∫ ρ in (-ε / 2)..(ε / 2), g ((k : ℝ) * ε - ρ) =
      ∫ a in ((k : ℝ) * ε - ε / 2)..((k : ℝ) * ε + ε / 2), g a := fun k ↦ by
    rw [intervalIntegral.integral_comp_sub_left g ((k : ℝ) * ε)]; congr 1; ring
  simp_rw [hpiece]; rw [Finset.sum_image (fun _ _ _ _ h ↦ by dsimp [idx] at h; omega)]
  let pts : ℕ → ℝ := fun j ↦ (-(K : ℝ) + (j : ℝ)) * ε - ε / 2
  have hpts_eq : ∑ j ∈ Finset.range (2 * K + 1),
      ∫ a in ((idx j : ℝ) * ε - ε / 2)..((idx j : ℝ) * ε + ε / 2), g a =
      ∑ j ∈ Finset.range (2 * K + 1), ∫ a in pts j..pts (j + 1), g a :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp [idx, pts]; push_cast; congr 1; ring
  rw [hpts_eq, intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hg_int.intervalIntegrable,
    show pts 0 = -(K : ℝ) * ε - ε / 2 by simp [pts],
    show pts (2 * K + 1) = (K : ℝ) * ε + ε / 2 by simp [pts]; ring,
    intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha ↦ hg_zero a ?_
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
  rcases ha with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- Exact spatial integral of the modified upcrossing count `Ū_{s, t}(ε, w - a)`:
`∫ a, Ū_{s, t}(ε, w - a) da = (∫ a, U_{s, t}(ε, w - a) da) + ε`. -/
theorem integral_upcrossingsBar_sub {w : ℝ → ℝ} (hw : Continuous w) (s t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ a : ℝ, (upcrossingsBar s t ε (fun r ↦ w r - a) : ℝ) =
      (∫ a : ℝ, (upcrossings s t ε (fun r ↦ w r - a) : ℝ)) + ε := by
  classical
  have hind : (fun a : ℝ ↦ (upcrossingsBar s t ε (fun r ↦ w r - a) : ℝ)) =
      fun a : ℝ ↦ (upcrossings s t ε (fun r ↦ w r - a) : ℝ) +
        (Set.Ioo (w s - ε) (w s)).indicator (fun _ ↦ (1 : ℝ)) a := by
    ext a; simp only [upcrossingsBar_def, Nat.cast_add, Set.indicator, Set.mem_Ioo]; congr 1
    have hiff : (0 < w s - a ∧ w s - a < ε) ↔ (w s - ε < a ∧ a < w s) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases h : 0 < w s - a ∧ w s - a < ε
    · simp [h, hiff.mp h]
    · have h' : ¬ (w s - ε < a ∧ a < w s) := fun h' ↦ h (hiff.mpr h')
      rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, ite_eq_right_iff.mpr fun hc ↦ (h' hc).elim]
      simp
  rw [hind, integral_add (integrable_upcrossings_sub hw s t hε)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo)]
  congr 1
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring

/-- Measurability of `ω ↦ K̄_{s, t}(ε, X · ω)` for a continuous process `X`. -/
theorem measurable_avgLevelCrossings {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun r ↦ X r ω)) (hmeas : ∀ r, Measurable (X r))
    (s t ε : ℝ) : Measurable (fun ω ↦ avgLevelCrossings s t ε (fun r ↦ X r ω)) := by
  by_cases hε : ε ≤ 0
  · have hzero : (fun ω ↦ avgLevelCrossings s t ε (fun r ↦ X r ω)) = fun _ ↦ (0 : ℝ) := by
      ext ω; simp [avgLevelCrossings_def, levelCrossings_of_eps_nonpos hε]
    rw [hzero]; exact measurable_const
  push Not at hε
  have hjoint : Measurable (fun p : Ω × ℝ ↦
      (levelCrossings s t ε (fun r ↦ X r p.1 + p.2) : ℝ)) :=
    measurable_from_top.comp (measurable_levelCrossings (Ω := Ω × ℝ) (X := fun r p ↦ X r p.1 + p.2)
      (fun p ↦ (hcont p.1).add continuous_const)
      (fun r ↦ ((hmeas r).comp measurable_fst).add measurable_snd) s t ε)
  have heq : (fun ω ↦ avgLevelCrossings s t ε (fun r ↦ X r ω)) =
      fun ω ↦ ε⁻¹ * ∫ ρ in Set.Ioc (-ε / 2) (ε / 2),
        (levelCrossings s t ε (fun r ↦ X r ω + ρ) : ℝ) := by
    ext ω; rw [avgLevelCrossings_def, intervalIntegral.integral_of_le (by linarith)]
  rw [heq]
  exact measurable_const.mul
    (hjoint.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (-ε / 2) (ε / 2)))).measurable

end AvgLevelCrossings

end ProbabilityTheory
