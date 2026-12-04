module

public import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Bounded-Step Linear-Drift Submartingale Hitting-Time Bounds

This module develops discrete-time first-hitting-time stopping tools for real-valued processes
exceeding a threshold `B`, together with bounded-step linear-drift expected hitting-time bounds
(global, set-integral on `ℱ 0`-events, and conditional on `ℱ 0`) and a Rademacher random-walk
sharpness counterexample showing that the initial condition `X 0 ≤ B + A` cannot be omitted without
passing to the positive part `max (B - X 0) 0`.

## Main declarations

* `MeasureTheory.hittingTimeGe`: first time `k : ℕ` with `B ≤ X k ω` (or `⊤`), with complete
  API (`hittingTimeGe_def`, `hittingTimeGe_le_coe_iff`, `coe_lt_hittingTimeGe_iff`,
  `hittingTimeGe_eq_zero_iff`, `hittingTimeGe_ne_top_iff`, `hittingTimeGe_eq_top_iff`,
  `isStoppingTime_hittingTimeGe`, `lt_of_lt_hittingTimeGe`,
  `le_stoppedValue_of_hittingTimeGe_ne_top`).
* `MeasureTheory.submartingale_sub_const_mul_of_step_drift`: converts a one-step linear-drift
  conditional inequality `(fun ω ↦ X k ω + C) ≤ᵐ[μ] μ[X (k + 1) | ℱ k]` into
  `Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ`.
* `MeasureTheory.Submartingale.restrict_zero`: restriction of a discrete submartingale to an
  `ℱ 0`-measurable event `G`.
* `MeasureTheory.stoppedValue_minStoppingTime_le`: a.e. overshoot bound
  `stoppedValue X (minStoppingTime (hittingTimeGe X B) n) ≤ᵐ[μ] B + A` under `X 0 ≤ B + A` and
  `A`-bounded steps.
* `MeasureTheory.Submartingale.lintegral_hittingTimeGe_le`,
  `MeasureTheory.Submartingale.toReal_lintegral_hittingTimeGe_le`,
  `MeasureTheory.Submartingale.lintegral_hittingTimeGe_ne_top`,
  `MeasureTheory.Submartingale.ae_lt_top_hittingTimeGe`,
  `MeasureTheory.Submartingale.integrable_toReal_hittingTimeGe`,
  `MeasureTheory.Submartingale.integral_toReal_hittingTimeGe_le`: global expected hitting-time
  bounds and almost-sure finiteness for bounded-step submartingales with linear drift `C > 0`.
* `MeasureTheory.Submartingale.setIntegral_hittingTimeGe_le`,
  `MeasureTheory.Submartingale.condExp_hittingTimeGe_le`,
  `MeasureTheory.Submartingale.setIntegral_hittingTimeGe_le_max`,
  `MeasureTheory.Submartingale.integral_toReal_hittingTimeGe_le_max`,
  `MeasureTheory.Submartingale.condExp_hittingTimeGe_le_max`: set-integral and `ℱ 0`-conditional
  expectation hitting-time bounds, including the unconditional `max (B - X 0 ω) 0` version.
* `MeasureTheory.exists_submartingale_hittingTimeGe_nonvacuous`: nontrivial Rademacher-walk
  positive witness satisfying all hypotheses of `Submartingale.integral_toReal_hittingTimeGe_le`
  and `Submartingale.condExp_hittingTimeGe_le` with `0 < hittingTimeGe X B` everywhere.
* `MeasureTheory.exists_submartingale_hittingTimeGe_gt_of_lt_X0`: Rademacher-walk sharpness
  counterexample on `(ℕ → Bool, Measure.infinitePi ...)` showing failure of the linear bound
  `(B - X 0 + A) / C` when `B + A < X 0`.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology ENNReal NNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### First hitting time of `[B, ∞)` -/

section HittingTimeGe

variable {Ω : Type*}

/-- First hitting time `inf {k : ℕ | B ≤ X k ω}` of `[B, ∞)` by a real-valued discrete process
`X : ℕ → Ω → ℝ`, taking value `⊤ : ℕ∞` when `X k ω < B` for all `k`. -/
noncomputable def hittingTimeGe (X : ℕ → Ω → ℝ) (B : ℝ) (ω : Ω) : ℕ∞ := by
  classical exact if h : ∃ k : ℕ, B ≤ X k ω then (Nat.find h : ℕ∞) else ⊤

/-- Definitional unfolding of `MeasureTheory.hittingTimeGe`. -/
theorem hittingTimeGe_def (X : ℕ → Ω → ℝ) (B : ℝ) (ω : Ω) :
    hittingTimeGe X B ω =
      by classical exact if h : ∃ k : ℕ, B ≤ X k ω then (Nat.find h : ℕ∞) else ⊤ :=
  rfl

@[simp, grind =]
theorem hittingTimeGe_le_coe_iff {X : ℕ → Ω → ℝ} {B : ℝ} {n : ℕ} {ω : Ω} :
    hittingTimeGe X B ω ≤ (n : ℕ∞) ↔ ∃ k ≤ n, B ≤ X k ω := by
  classical
  rw [hittingTimeGe_def]
  split_ifs with h
  · rw [ENat.natCast_le_natCast, Nat.find_le_iff]
  · refine ⟨fun htop ↦ absurd htop (not_le_of_gt (ENat.natCast_lt_top n)), ?_⟩
    rintro ⟨k, -, hk⟩
    exact absurd ⟨k, hk⟩ h

@[simp, grind =]
theorem coe_lt_hittingTimeGe_iff {X : ℕ → Ω → ℝ} {B : ℝ} {n : ℕ} {ω : Ω} :
    (n : ℕ∞) < hittingTimeGe X B ω ↔ ∀ k ≤ n, X k ω < B := by
  rw [← not_le, hittingTimeGe_le_coe_iff]
  push Not
  rfl

@[simp, grind =]
theorem hittingTimeGe_eq_zero_iff {X : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω} :
    hittingTimeGe X B ω = 0 ↔ B ≤ X 0 ω := by
  rw [← le_zero_iff, ← Nat.cast_zero (R := ℕ∞), hittingTimeGe_le_coe_iff]
  simp

theorem hittingTimeGe_ne_top_iff {X : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω} :
    hittingTimeGe X B ω ≠ ⊤ ↔ ∃ k : ℕ, B ≤ X k ω := by
  classical
  rw [hittingTimeGe_def]
  split_ifs with h
  · exact iff_of_true (ENat.natCast_ne_top _) h
  · exact iff_of_false (not_not.mpr rfl) h

theorem hittingTimeGe_eq_top_iff {X : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω} :
    hittingTimeGe X B ω = ⊤ ↔ ∀ k : ℕ, X k ω < B := by
  rw [← not_iff_not]
  simp only [← ne_eq, hittingTimeGe_ne_top_iff]
  push Not
  rfl

/-- The first hitting time `hittingTimeGe X B` of `[B, ∞)` is a stopping time for any strongly
adapted process `X : ℕ → Ω → ℝ`. -/
theorem isStoppingTime_hittingTimeGe {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (B : ℝ) :
    IsStoppingTime ℱ (hittingTimeGe X B) := by
  intro n
  have hset : {ω | hittingTimeGe X B ω ≤ (n : ℕ∞)} =
      ⋃ k ≤ n, (X k) ⁻¹' Set.Ici B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ici, exists_prop]
    exact hittingTimeGe_le_coe_iff
  change MeasurableSet[ℱ n] {ω | hittingTimeGe X B ω ≤ (n : ℕ∞)}
  rw [hset]
  refine MeasurableSet.biUnion (Set.to_countable _) fun k hk ↦ ?_
  exact measurableSet_Ici.preimage ((hX k).mono (ℱ.mono hk)).measurable

/-- Any time `k` strictly before `hittingTimeGe X B ω` satisfies `X k ω < B`. -/
theorem lt_of_lt_hittingTimeGe {X : ℕ → Ω → ℝ} {B : ℝ} {k : ℕ} {ω : Ω}
    (hk : (k : ℕ∞) < hittingTimeGe X B ω) : X k ω < B :=
  coe_lt_hittingTimeGe_iff.mp hk k le_rfl

/-- Whenever `hittingTimeGe X B ω ≠ ⊤`, the stopped value `stoppedValue X (hittingTimeGe X B) ω`
is at least `B`. -/
theorem le_stoppedValue_of_hittingTimeGe_ne_top {X : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω}
    (hτ : hittingTimeGe X B ω ≠ ⊤) : B ≤ stoppedValue X (hittingTimeGe X B) ω := by
  classical
  have hex : ∃ k : ℕ, B ≤ X k ω := hittingTimeGe_ne_top_iff.mp hτ
  have hdef : hittingTimeGe X B ω = (Nat.find hex : ℕ∞) := by
    rw [hittingTimeGe_def]
    split_ifs
    rfl
  have huntop : (hittingTimeGe X B ω).untopA = Nat.find hex := by
    have hτ' : (hittingTimeGe X B ω : WithTop ℕ) ≠ ⊤ := hτ
    have hcoe : (((hittingTimeGe X B ω).untop hτ' : ℕ) : ℕ∞) = hittingTimeGe X B ω :=
      WithTop.coe_untop _ hτ'
    rw [WithTop.untopA_eq_untop hτ']
    exact ENat.natCast_inj.mp (hcoe.trans hdef)
  change B ≤ X (hittingTimeGe X B ω).untopA ω
  rw [huntop]
  exact Nat.find_spec hex

end HittingTimeGe

/-! ### Linear-drift submartingale constructor and filtration restriction -/

section SubmartingaleConstructors

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- **Linear-drift submartingale constructor**: if `X : ℕ → Ω → ℝ` is strongly adapted,
integrable at each step, and satisfies `(fun ω ↦ X k ω + C) ≤ᵐ[μ] μ[X (k + 1) | ℱ k]` for every
`k`, then `fun k ω ↦ X k ω - C * (k : ℝ)` is a submartingale. -/
theorem submartingale_sub_const_mul_of_step_drift {X : ℕ → Ω → ℝ} {C : ℝ}
    (hX : StronglyAdapted ℱ X) (hint : ∀ k, Integrable (X k) μ)
    (hdrift : ∀ k, (fun ω ↦ X k ω + C) ≤ᵐ[μ] μ[X (k + 1) | ℱ k]) :
    Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ := by
  refine submartingale_nat (fun k ↦ (hX k).sub stronglyMeasurable_const)
    (fun k ↦ (hint k).sub (integrable_const _)) fun k ↦ ?_
  have hsub_eq :
      (fun ω ↦ X (k + 1) ω - C * ((k + 1 : ℕ) : ℝ)) =
        X (k + 1) - fun _ ↦ C * ((k + 1 : ℕ) : ℝ) :=
    rfl
  have h1 := condExp_sub (hint (k + 1)) (integrable_const (C * ((k + 1 : ℕ) : ℝ))) (ℱ k)
  have h2 : μ[fun _ : Ω ↦ C * ((k + 1 : ℕ) : ℝ) | ℱ k] =
      fun _ ↦ C * ((k + 1 : ℕ) : ℝ) :=
    condExp_const (ℱ.le k) _
  rw [hsub_eq]
  filter_upwards [hdrift k, h1] with ω hω1 hω2
  rw [hω2, Pi.sub_apply, h2]
  dsimp only
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith

/-- Restricting a discrete submartingale `M : ℕ → Ω → ℝ` on a finite measure space to an
`ℱ 0`-measurable set `G` yields a submartingale under `μ.restrict G`. -/
theorem Submartingale.restrict_zero {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    {G : Set Ω} (hG : MeasurableSet[ℱ 0] G) :
    Submartingale M ℱ (μ.restrict G) := by
  refine submartingale_of_setIntegral_le hM.stronglyAdapted
    (fun i ↦ (hM.integrable i).restrict) fun i j hij s hs ↦ ?_
  have hGi : MeasurableSet[ℱ i] G := ℱ.mono (Nat.zero_le i) _ hG
  rw [Measure.restrict_restrict (ℱ.le i s hs)]
  exact hM.setIntegral_le hij (hs.inter hGi)

end SubmartingaleConstructors

/-! ### Bounded-step linear-drift hitting-time bounds -/

section HittingTimeBounds

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- **Truncated overshoot bound**: if `X 0 ω ≤ B + A` a.e. and each step satisfies
`|X (k + 1) ω - X k ω| ≤ A` a.e., then `stoppedValue X (minStoppingTime (hittingTimeGe X B) n)`
is a.e. bounded above by `B + A`. -/
theorem stoppedValue_minStoppingTime_le {X : ℕ → Ω → ℝ} {B A : ℝ}
    (h0 : ∀ᵐ ω ∂μ, X 0 ω ≤ B + A)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    ∀ n : ℕ, stoppedValue X (fun ω ↦ (minStoppingTime (hittingTimeGe X B) n ω : ℕ∞)) ≤ᵐ[μ]
      fun _ ↦ B + A := by
  intro n
  filter_upwards [h0, ae_all_iff.mpr hA] with ω hω0 hωA
  rw [stoppedValue_minStoppingTime]
  cases hm : minStoppingTime (hittingTimeGe X B) n ω with
  | zero => exact hω0
  | succ k =>
    have hk_lt_min : (k : ℕ∞) < (minStoppingTime (hittingTimeGe X B) n ω : ℕ∞) := by
      rw [hm]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)
    have hk_lt_hit : (k : ℕ∞) < hittingTimeGe X B ω := by
      refine hk_lt_min.trans_le ?_
      rw [coe_minStoppingTime]
      exact min_le_left _ _
    have hXk : X k ω < B := lt_of_lt_hittingTimeGe hk_lt_hit
    have hstep : X (k + 1) ω - X k ω ≤ A := (abs_le.mp (hωA k)).2
    linarith

private lemma stronglyAdapted_of_submartingale_sub {X : ℕ → Ω → ℝ} {C : ℝ}
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ) :
    StronglyAdapted ℱ X := fun k ↦ by
  have heq : X k = fun ω ↦ (X k ω - C * (k : ℝ)) + C * (k : ℝ) := by ext ω; ring
  rw [heq]
  exact (hSub.stronglyAdapted k).add stronglyMeasurable_const

private lemma integrable_of_submartingale_sub [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {C : ℝ}
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ) (k : ℕ) :
    Integrable (X k) μ := by
  have heq : X k = fun ω ↦ (X k ω - C * (k : ℝ)) + C * (k : ℝ) := by ext ω; ring
  rw [heq]
  exact (hSub.integrable k).add (integrable_const _)

private lemma supermartingale_drift_of_submartingale [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    {B C A : ℝ} (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ) :
    Supermartingale (fun k ω ↦ (B + A - X k ω) + C * (k : ℝ)) ℱ μ := by
  have hneg : Supermartingale (fun k ω ↦ -(X k ω - C * (k : ℝ))) ℱ μ := hSub.neg
  have hconst : Supermartingale (fun (_ : ℕ) (_ : Ω) ↦ B + A) ℱ μ :=
    (martingale_const ℱ μ (B + A)).supermartingale
  have heq : (fun k ω ↦ (B + A - X k ω) + C * (k : ℝ)) =
      (fun (_ : ℕ) (_ : Ω) ↦ B + A) + fun k ω ↦ -(X k ω - C * (k : ℝ)) := by
    ext k ω
    simp only [Pi.add_apply]
    ring
  rw [heq]
  exact hconst.add hneg

private lemma nonneg_of_ae_abs_le_of_ne_zero {S : Set Ω} (hS : μ S ≠ 0)
    {X : ℕ → Ω → ℝ} {A : ℝ} (hA0 : ∀ᵐ ω ∂μ, |X 1 ω - X 0 ω| ≤ A) :
    0 ≤ A := by
  have hne : (μ.restrict S) ≠ 0 := by
    intro hzero
    apply hS
    have := congrArg (fun ν : Measure Ω ↦ ν Set.univ) hzero
    simpa [Measure.restrict_apply_univ] using this
  have hnebot : (ae (μ.restrict S)).NeBot := (ae_neBot (μ := μ.restrict S)).mpr hne
  obtain ⟨ω, hω⟩ := (ae_restrict_of_ae (s := S) hA0).exists
  exact (abs_nonneg _).trans hω

private lemma condExp_ae_le_of_forall_setIntegral_le [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hgm : StronglyMeasurable[ℱ 0] g)
    (hset : ∀ G : Set Ω, MeasurableSet[ℱ 0] G → ∫ ω in G, f ω ∂μ ≤ ∫ ω in G, g ω ∂μ) :
    μ[f | ℱ 0] ≤ᵐ[μ] g := by
  suffices μ[f | ℱ 0] ≤ᵐ[μ.trim (ℱ.le 0)] g from ae_le_of_ae_le_trim this
  suffices 0 ≤ᵐ[μ.trim (ℱ.le 0)] g - μ[f | ℱ 0] by
    filter_upwards [this] with ω hω
    rwa [← sub_nonneg]
  refine ae_nonneg_of_forall_setIntegral_nonneg
    ((hg.sub integrable_condExp).trim (ℱ.le 0) (hgm.sub stronglyMeasurable_condExp))
    fun s hs _ ↦ ?_
  rw [← setIntegral_trim (ℱ.le 0) (hgm.sub stronglyMeasurable_condExp) hs,
    integral_sub' hg.integrableOn integrable_condExp.integrableOn, sub_nonneg,
    setIntegral_condExp (ℱ.le 0) hf hs]
  exact hset s hs

section FiniteMeasureBounds

variable [IsFiniteMeasure μ]

/-- **Lebesgue hitting-time upper bound** for a bounded-step submartingale with linear drift
`C > 0`: if `X k ω - C * k` is a submartingale, `X 0 ≤ B + A` a.e., and steps are a.e. bounded
by `A`, then
`∫⁻ ω, (hittingTimeGe X B ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (C⁻¹ * ∫ (B + A - X 0) ∂μ)`. -/
theorem Submartingale.lintegral_hittingTimeGe_le {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω ≤ B + A)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    ∫⁻ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (C⁻¹ * ∫ ω, (B + A - X 0 ω) ∂μ) := by
  have hM := supermartingale_drift_of_submartingale (B := B) (A := A) hSub
  have hτ : IsStoppingTime ℱ (hittingTimeGe X B) :=
    isStoppingTime_hittingTimeGe (stronglyAdapted_of_submartingale_sub hSub) B
  have hY : ∀ n, 0 ≤ᵐ[μ]
      stoppedValue (fun k ω ↦ B + A - X k ω)
        (fun ω ↦ (minStoppingTime (hittingTimeGe X B) n ω : ℕ∞)) := fun n ↦ by
    filter_upwards [stoppedValue_minStoppingTime_le h0 hA n] with ω hω
    rw [stoppedValue_minStoppingTime] at hω ⊢
    exact sub_nonneg.mpr hω
  exact hM.lintegral_stoppingTime_le hC hτ hY

/-- **Real-valued Lebesgue hitting-time upper bound**:
`(∫⁻ ω, (hittingTimeGe X B ω : ℝ≥0∞) ∂μ).toReal ≤ C⁻¹ * ∫ ω, (B + A - X 0 ω) ∂μ`. -/
theorem Submartingale.toReal_lintegral_hittingTimeGe_le {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω ≤ B + A)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    (∫⁻ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ).toReal ≤
      C⁻¹ * ∫ ω, (B + A - X 0 ω) ∂μ := by
  have hM := supermartingale_drift_of_submartingale (B := B) (A := A) hSub
  have hτ : IsStoppingTime ℱ (hittingTimeGe X B) :=
    isStoppingTime_hittingTimeGe (stronglyAdapted_of_submartingale_sub hSub) B
  have hY : ∀ n, 0 ≤ᵐ[μ]
      stoppedValue (fun k ω ↦ B + A - X k ω)
        (fun ω ↦ (minStoppingTime (hittingTimeGe X B) n ω : ℕ∞)) := fun n ↦ by
    filter_upwards [stoppedValue_minStoppingTime_le h0 hA n] with ω hω
    rw [stoppedValue_minStoppingTime] at hω ⊢
    exact sub_nonneg.mpr hω
  exact hM.toReal_lintegral_stoppingTime_le hC hτ hY

/-- Finiteness of the Lebesgue integral `∫⁻ ω, (hittingTimeGe X B ω : ℝ≥0∞) ∂μ` for any
bounded-step submartingale with positive linear drift `C > 0` (without requiring `X 0 ≤ B + A`).
-/
theorem Submartingale.lintegral_hittingTimeGe_ne_top {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    ∫⁻ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ ≠ ⊤ := by
  let G : Set Ω := {ω | X 0 ω ≤ B}
  have hX0_meas : Measurable[ℱ 0] (X 0) :=
    (stronglyAdapted_of_submartingale_sub hSub 0).measurable
  have hG : MeasurableSet[ℱ 0] G := measurableSet_le hX0_meas measurable_const
  have hGm : MeasurableSet G := ℱ.le 0 _ hG
  have hsplit :
      ∫⁻ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ =
        ∫⁻ ω in G, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ +
          ∫⁻ ω in Gᶜ, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ :=
    (lintegral_add_compl _ hGm).symm
  have hcompl : ∫⁻ ω in Gᶜ, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ = 0 := by
    refine setLIntegral_eq_zero hGm.compl fun ω hω ↦ ?_
    have hlt : B < X 0 ω := not_le.mp hω
    have hz : hittingTimeGe X B ω = 0 := hittingTimeGe_eq_zero_iff.mpr hlt.le
    simp [hz]
  have hG_ne : ∫⁻ ω in G, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ ≠ ⊤ := by
    by_cases hμG : μ G = 0
    · simp [Measure.restrict_eq_zero.mpr hμG]
    · have hA_nn : 0 ≤ A := nonneg_of_ae_abs_le_of_ne_zero hμG (hA 0)
      have h0G : ∀ᵐ ω ∂(μ.restrict G), X 0 ω ≤ B + A := by
        filter_upwards [ae_restrict_mem hGm] with ω hω
        exact le_trans hω (le_add_of_nonneg_right hA_nn)
      have hbound :=
        (hSub.restrict_zero hG).lintegral_hittingTimeGe_le hC h0G
          fun k ↦ ae_restrict_of_ae (hA k)
      exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  rw [hsplit, hcompl, add_zero]
  exact hG_ne

/-- Almost-sure finiteness of `hittingTimeGe X B` for any bounded-step submartingale with
positive linear drift `C > 0`. -/
theorem Submartingale.ae_lt_top_hittingTimeGe {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    ∀ᵐ ω ∂μ, hittingTimeGe X B ω < ⊤ := by
  have hτ : IsStoppingTime ℱ (hittingTimeGe X B) :=
    isStoppingTime_hittingTimeGe (stronglyAdapted_of_submartingale_sub hSub) B
  have hfin := hSub.lintegral_hittingTimeGe_ne_top (B := B) hC hA
  filter_upwards [ae_lt_top (measurable_toENNReal_stoppingTime hτ) hfin] with ω hω
  exact ENat.toENNReal_lt_top.mp hω

/-- Integrability of the real-valued hitting time `ω ↦ (hittingTimeGe X B ω : ℝ≥0∞).toReal`
for any bounded-step submartingale with positive linear drift `C > 0`. -/
theorem Submartingale.integrable_toReal_hittingTimeGe {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    Integrable (fun ω ↦ ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal) μ := by
  have hτ : IsStoppingTime ℱ (hittingTimeGe X B) :=
    isStoppingTime_hittingTimeGe (stronglyAdapted_of_submartingale_sub hSub) B
  have hmeas : Measurable (fun ω ↦ ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞)) :=
    measurable_toENNReal_stoppingTime hτ
  have hfin := hSub.lintegral_hittingTimeGe_ne_top (B := B) hC hA
  have hae : ∀ᵐ ω ∂μ, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) < ⊤ := ae_lt_top hmeas hfin
  refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq :
      (∫⁻ ω, ‖((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal‖ₑ ∂μ) =
        ∫⁻ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
  rw [heq]
  exact lt_top_iff_ne_top.mpr hfin

/-- **Global expected hitting-time upper bound** in Bochner integral form:
`∫ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ ≤ C⁻¹ * ∫ ω, (B + A - X 0 ω) ∂μ`. -/
theorem Submartingale.integral_toReal_hittingTimeGe_le {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω ≤ B + A)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    ∫ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ ≤
      C⁻¹ * ∫ ω, (B + A - X 0 ω) ∂μ := by
  have hτ : IsStoppingTime ℱ (hittingTimeGe X B) :=
    isStoppingTime_hittingTimeGe (stronglyAdapted_of_submartingale_sub hSub) B
  have hmeas : Measurable (fun ω ↦ ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞)) :=
    measurable_toENNReal_stoppingTime hτ
  have hae : ∀ᵐ ω ∂μ, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞) < ⊤ := by
    filter_upwards [hSub.ae_lt_top_hittingTimeGe (B := B) hC hA] with ω hω
    exact ENat.toENNReal_lt_top.mpr hω
  rw [integral_toReal hmeas.aemeasurable hae]
  exact hSub.toReal_lintegral_hittingTimeGe_le hC h0 hA

/-- **Event-restricted hitting-time upper bound**: for any `ℱ 0`-measurable set `G`,
`∫ ω in G, (hittingTimeGe X B ω : ℝ≥0∞).toReal ∂μ ≤ ∫ ω in G, (B - X 0 ω + A) / C ∂μ`. -/
theorem Submartingale.setIntegral_hittingTimeGe_le {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω ≤ B + A)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A)
    {G : Set Ω} (hG : MeasurableSet[ℱ 0] G) :
    ∫ ω in G, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ ≤
      ∫ ω in G, (B - X 0 ω + A) / C ∂μ := by
  have hbound :=
    (hSub.restrict_zero hG).integral_toReal_hittingTimeGe_le hC (ae_restrict_of_ae h0)
      fun k ↦ ae_restrict_of_ae (hA k)
  have heq :
      C⁻¹ * ∫ ω in G, (B + A - X 0 ω) ∂μ = ∫ ω in G, (B - X 0 ω + A) / C ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [div_eq_inv_mul]
    ring
  exact hbound.trans_eq heq

/-- **Conditional hitting-time upper bound** given `ℱ 0` under `X 0 ≤ B + A`:
`μ[fun ω ↦ (hittingTimeGe X B ω : ℝ≥0∞).toReal | ℱ 0] ≤ᵐ[μ] fun ω ↦ (B - X 0 ω + A) / C`. -/
theorem Submartingale.condExp_hittingTimeGe_le {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω ≤ B + A)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    μ[fun ω ↦ ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal | ℱ 0] ≤ᵐ[μ]
      fun ω ↦ (B - X 0 ω + A) / C := by
  have hf_int := hSub.integrable_toReal_hittingTimeGe (B := B) hC hA
  have hX0_sm : StronglyMeasurable[ℱ 0] (X 0) :=
    stronglyAdapted_of_submartingale_sub hSub 0
  have hX0_int : Integrable (X 0) μ := integrable_of_submartingale_sub hSub 0
  have hg_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ (B - X 0 ω + A) / C) := by
    have hcont : Continuous (fun r : ℝ ↦ (B - r + A) / C) :=
      ((continuous_const.sub continuous_id).add continuous_const).div_const C
    exact hcont.comp_stronglyMeasurable hX0_sm
  have hg_int : Integrable (fun ω ↦ (B - X 0 ω + A) / C) μ :=
    (((integrable_const B).sub hX0_int).add (integrable_const A)).div_const C
  exact condExp_ae_le_of_forall_setIntegral_le hf_int hg_int hg_sm
    fun G hG ↦ hSub.setIntegral_hittingTimeGe_le hC h0 hA hG

/-- **Unconditional event-restricted hitting-time upper bound** without assuming `X 0 ≤ B + A`:
for any `ℱ 0`-measurable set `G`,
`∫ ω in G, (hittingTimeGe X B ω : ℝ≥0∞).toReal ∂μ ≤ ∫ ω in G, (max (B - X 0 ω) 0 + A) / C ∂μ`.
-/
theorem Submartingale.setIntegral_hittingTimeGe_le_max {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A)
    {G : Set Ω} (hG : MeasurableSet[ℱ 0] G) :
    ∫ ω in G, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ ≤
      ∫ ω in G, (max (B - X 0 ω) 0 + A) / C ∂μ := by
  let G₁ : Set Ω := G ∩ {ω | X 0 ω ≤ B}
  let G₂ : Set Ω := G ∩ {ω | B < X 0 ω}
  have hX0_sm : StronglyMeasurable[ℱ 0] (X 0) := stronglyAdapted_of_submartingale_sub hSub 0
  have hX0_meas : Measurable[ℱ 0] (X 0) := hX0_sm.measurable
  have hG₁ : MeasurableSet[ℱ 0] G₁ := hG.inter (measurableSet_le hX0_meas measurable_const)
  have hG₂ : MeasurableSet[ℱ 0] G₂ := hG.inter (measurableSet_lt measurable_const hX0_meas)
  have hG₁m : MeasurableSet G₁ := ℱ.le 0 _ hG₁
  have hG₂m : MeasurableSet G₂ := ℱ.le 0 _ hG₂
  have hdisj : Disjoint G₁ G₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [G₁, G₂, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
    exact (not_le.mpr h2.2) h1.2
  have hunion : G = G₁ ∪ G₂ := by
    ext ω
    simp only [G₁, G₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      rcases le_or_gt (X 0 ω) B with hle | hlt
      · exact Or.inl ⟨hω, hle⟩
      · exact Or.inr ⟨hω, hlt⟩
    · rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω
  have hf_int := hSub.integrable_toReal_hittingTimeGe (B := B) hC hA
  have hX0_int : Integrable (X 0) μ := integrable_of_submartingale_sub hSub 0
  have hg_int : Integrable (fun ω ↦ (max (B - X 0 ω) 0 + A) / C) μ :=
    ((((integrable_const B).sub hX0_int).sup (integrable_const 0)).add
      (integrable_const A)).div_const C
  have h1 :
      ∫ ω in G₁, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ ≤
        ∫ ω in G₁, (max (B - X 0 ω) 0 + A) / C ∂μ := by
    by_cases hμ1 : μ G₁ = 0
    · simp [Measure.restrict_eq_zero.mpr hμ1]
    · have hA_nn : 0 ≤ A := nonneg_of_ae_abs_le_of_ne_zero hμ1 (hA 0)
      have h0_1 : ∀ᵐ ω ∂(μ.restrict G₁), X 0 ω ≤ B + A := by
        filter_upwards [ae_restrict_mem hG₁m] with ω hω
        exact le_trans hω.2 (le_add_of_nonneg_right hA_nn)
      have hbound1 :=
        (hSub.restrict_zero hG₁).integral_toReal_hittingTimeGe_le hC h0_1
          fun k ↦ ae_restrict_of_ae (hA k)
      have heq1 :
          C⁻¹ * ∫ ω in G₁, (B + A - X 0 ω) ∂μ =
            ∫ ω in G₁, (max (B - X 0 ω) 0 + A) / C ∂μ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_ae hG₁m ?_
        filter_upwards with ω hω
        have hsub_nn : 0 ≤ B - X 0 ω := sub_nonneg.mpr hω.2
        rw [max_eq_left hsub_nn, div_eq_inv_mul]
        ring
      exact hbound1.trans_eq heq1
  have h2 :
      ∫ ω in G₂, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ ≤
        ∫ ω in G₂, (max (B - X 0 ω) 0 + A) / C ∂μ := by
    by_cases hμ2 : μ G₂ = 0
    · simp [Measure.restrict_eq_zero.mpr hμ2]
    · have hA_nn : 0 ≤ A := nonneg_of_ae_abs_le_of_ne_zero hμ2 (hA 0)
      refine setIntegral_mono_on hf_int.integrableOn hg_int.integrableOn hG₂m fun ω hω ↦ ?_
      have hzero : hittingTimeGe X B ω = 0 := hittingTimeGe_eq_zero_iff.mpr hω.2.le
      have hmax : max (B - X 0 ω) 0 = 0 := max_eq_right (sub_nonpos.mpr hω.2.le)
      simp only [hzero, ENat.toENNReal_zero, ENNReal.toReal_zero, hmax, zero_add]
      exact div_nonneg hA_nn hC.le
  rw [hunion, setIntegral_union hdisj hG₂m hf_int.integrableOn hf_int.integrableOn,
    setIntegral_union hdisj hG₂m hg_int.integrableOn hg_int.integrableOn]
  exact add_le_add h1 h2

/-- **Unconditional expected hitting-time bound** without `X 0 ≤ B + A`:
`∫ ω, (hittingTimeGe X B ω : ℝ≥0∞).toReal ∂μ ≤ ∫ ω, (max (B - X 0 ω) 0 + A) / C ∂μ`. -/
theorem Submartingale.integral_toReal_hittingTimeGe_le_max {X : ℕ → Ω → ℝ} {B C A : ℝ}
    (hC : 0 < C) (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    ∫ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ ≤
      ∫ ω, (max (B - X 0 ω) 0 + A) / C ∂μ := by
  simpa only [setIntegral_univ] using
    hSub.setIntegral_hittingTimeGe_le_max (B := B) hC hA MeasurableSet.univ

/-- **Unconditional `ℱ 0`-conditional hitting-time upper bound** without assuming `X 0 ≤ B + A`:
`μ[fun ω ↦ (hittingTimeGe X B ω : ℝ≥0∞).toReal | ℱ 0] ≤ᵐ[μ]
fun ω ↦ (max (B - X 0 ω) 0 + A) / C`. -/
theorem Submartingale.condExp_hittingTimeGe_le_max {X : ℕ → Ω → ℝ} {B C A : ℝ} (hC : 0 < C)
    (hSub : Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ)
    (hA : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) :
    μ[fun ω ↦ ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal | ℱ 0] ≤ᵐ[μ]
      fun ω ↦ (max (B - X 0 ω) 0 + A) / C := by
  have hf_int := hSub.integrable_toReal_hittingTimeGe (B := B) hC hA
  have hX0_sm : StronglyMeasurable[ℱ 0] (X 0) :=
    stronglyAdapted_of_submartingale_sub hSub 0
  have hX0_int : Integrable (X 0) μ := integrable_of_submartingale_sub hSub 0
  have hg_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ (max (B - X 0 ω) 0 + A) / C) := by
    have hcont : Continuous (fun r : ℝ ↦ (max (B - r) 0 + A) / C) :=
      (((continuous_const.sub continuous_id).max continuous_const).add
        continuous_const).div_const C
    exact hcont.comp_stronglyMeasurable hX0_sm
  have hg_int : Integrable (fun ω ↦ (max (B - X 0 ω) 0 + A) / C) μ :=
    ((((integrable_const B).sub hX0_int).sup (integrable_const 0)).add
      (integrable_const A)).div_const C
  exact condExp_ae_le_of_forall_setIntegral_le hf_int hg_int hg_sm
    fun G hG ↦ hSub.setIntegral_hittingTimeGe_le_max hC hA hG

end FiniteMeasureBounds

end HittingTimeBounds

/-! ### Positive witness and sharpness counterexample when `B + A < X 0` -/

section Witnesses

private noncomputable def rademacherWalkMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦
    ProbabilityTheory.bernoulliMeasure true false (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)

private noncomputable def rademacherStep (j : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω j then 1 else -1

private noncomputable def rademacherPreFiltration :
    @Filtration (ℕ → Bool) ℕ _ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq k := ⨆ (j : ℕ) (_ : j < k), MeasurableSpace.comap (rademacherStep j) inferInstance
  mono' _ _ hmn :=
    iSup₂_le fun j hj ↦ le_iSup_of_le j (le_iSup_of_le (lt_of_lt_of_le hj hmn) le_rfl)
  le' _ := iSup₂_le fun j _ ↦
    ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply j)).comap_le

private noncomputable def rademacherShiftedWalk (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  3 + (k : ℝ) + (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, rademacherStep j ω

private lemma isProbabilityMeasure_rademacherWalkMeasure :
    IsProbabilityMeasure rademacherWalkMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private lemma rademacherShiftedWalk_submartingale :
    Submartingale (fun k ω ↦ rademacherShiftedWalk k ω - (1 : ℝ) * (k : ℝ))
      rademacherPreFiltration rademacherWalkMeasure := by
  let μ := rademacherWalkMeasure
  let ℱ := rademacherPreFiltration
  let X := rademacherShiftedWalk
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_rademacherWalkMeasure
  have hstep_meas : ∀ j : ℕ, Measurable (rademacherStep j) := fun j ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply j)
  have hstep_indep : ProbabilityTheory.iIndepFun rademacherStep μ :=
    ProbabilityTheory.iIndepFun_infinitePi
      (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1)
      fun _ ↦ measurable_of_countable _
  have hstep_int : ∀ j : ℕ, Integrable (rademacherStep j) μ := fun j ↦ by
    refine Integrable.of_bound (hstep_meas j).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp [rademacherStep]
    split_ifs <;> norm_num
  have hstep_mean : ∀ j : ℕ, ∫ ω, rademacherStep j ω ∂μ = 0 := fun j ↦ by
    let g : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hg_meas : Measurable g := measurable_of_countable g
    have hmap : μ.map (fun ω : ℕ → Bool ↦ ω j) =
        ProbabilityTheory.bernoulliMeasure true false
          (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) :=
      Measure.infinitePi_map_eval _ j
    have hrhs : (fun ω : ℕ → Bool ↦ rademacherStep j ω) = fun ω ↦ g (ω j) := rfl
    have heq : ∫ ω, rademacherStep j ω ∂μ = ∫ b : Bool, g b ∂(μ.map (fun ω : ℕ → Bool ↦ ω j)) := by
      rw [hrhs]
      exact (integral_map (measurable_pi_apply j).aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [heq, hmap, ProbabilityTheory.integral_bernoulliMeasure]
    norm_num [g]
  have hX_adp : StronglyAdapted ℱ X := fun k ↦ by
    have hsum : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.range k, rademacherStep j ω) := by
      refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hm : Measurable[ℱ k] (rademacherStep j) :=
        (comap_measurable (rademacherStep j)).mono
          (le_iSup_of_le j (le_iSup_of_le hjlt le_rfl)) le_rfl
      exact hm.stronglyMeasurable
    exact stronglyMeasurable_const.add (stronglyMeasurable_const.mul hsum)
  have hX_int : ∀ k, Integrable (X k) μ := fun k ↦
    (integrable_const (3 + (k : ℝ))).add
      ((integrable_finsetSum _ fun j _ ↦ hstep_int j).const_mul (1 / 2 : ℝ))
  have hdrift : ∀ k, (fun ω ↦ X k ω + (1 : ℝ)) ≤ᵐ[μ] μ[X (k + 1) | ℱ k] := fun k ↦ by
    have heq : X (k + 1) = (X k + fun _ ↦ 1) + ((1 / 2 : ℝ) • rademacherStep k) := by
      ext ω
      simp only [X, rademacherShiftedWalk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      ring
    have hindep_k :
        ProbabilityTheory.Indep
          (MeasurableSpace.comap (rademacherStep k) inferInstance) (ℱ k) μ := by
      suffices ProbabilityTheory.Indep
          (⨆ j ∈ ({k} : Set ℕ), MeasurableSpace.comap (rademacherStep j) inferInstance)
          (⨆ j ∈ {j : ℕ | j < k}, MeasurableSpace.comap (rademacherStep j) inferInstance) μ by
        simpa [ℱ, rademacherPreFiltration] using this
      exact ProbabilityTheory.indep_iSup_of_disjoint
        (fun j ↦ (hstep_meas j).comap_le) hstep_indep
        (Set.disjoint_singleton_left.mpr (lt_irrefl k))
    have hce_step : μ[rademacherStep k | ℱ k] =ᵐ[μ] fun _ ↦ ∫ ω, rademacherStep k ω ∂μ :=
      condExp_indep_eq (hstep_meas k).comap_le (ℱ.le k)
        (comap_measurable (rademacherStep k)).stronglyMeasurable hindep_k
    have hce_add := condExp_add ((hX_int k).add (integrable_const 1))
      ((hstep_int k).smul (1 / 2 : ℝ)) (ℱ k)
    have hce_xk : μ[X k + fun _ ↦ (1 : ℝ) | ℱ k] = X k + fun _ ↦ (1 : ℝ) :=
      condExp_of_stronglyMeasurable (ℱ.le k) ((hX_adp k).add stronglyMeasurable_const)
        ((hX_int k).add (integrable_const 1))
    have hce_smul := condExp_smul (μ := μ) (1 / 2 : ℝ) (rademacherStep k) (ℱ k)
    rw [heq]
    filter_upwards [hce_add, hce_smul, hce_step] with ω h1 h2 h3
    rw [h1, Pi.add_apply, hce_xk, h2, Pi.smul_apply, h3, hstep_mean k, smul_zero, add_zero]
    rfl
  exact submartingale_sub_const_mul_of_step_drift hX_adp hX_int hdrift

private lemma rademacherShiftedWalk_step_bound (k : ℕ) :
    ∀ᵐ ω ∂rademacherWalkMeasure,
      |rademacherShiftedWalk (k + 1) ω - rademacherShiftedWalk k ω| ≤ (3 / 2 : ℝ) :=
  Eventually.of_forall fun ω ↦ by
    have hdiff :
        rademacherShiftedWalk (k + 1) ω - rademacherShiftedWalk k ω =
          1 + (1 / 2 : ℝ) * rademacherStep k ω := by
      simp only [rademacherShiftedWalk, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]
    dsimp [rademacherStep]
    split_ifs <;> norm_num

/-- **Positive non-vacuity witness** for `Submartingale.integral_toReal_hittingTimeGe_le` and
`Submartingale.condExp_hittingTimeGe_le`: on `(ℕ → Bool, Measure.infinitePi ...)` with threshold
`B = 4`, the shifted Rademacher walk satisfies `0 < hittingTimeGe X B ω` everywhere (in fact
hitting at time `1` or `2` depending on `ω 0`), `X 0 ω ≤ B + A`, and the expected hitting-time
bound holds strictly. -/
theorem exists_submartingale_hittingTimeGe_nonvacuous :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (B C A : ℝ),
      IsProbabilityMeasure μ ∧
      0 < C ∧ 0 ≤ A ∧
      Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ ∧
      (∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) ∧
      (∀ ω, X 0 ω ≤ B + A) ∧
      (∀ ω, 0 < hittingTimeGe X B ω ∧ hittingTimeGe X B ω ≤ 2) ∧
      (∃ ω₁ ω₂, hittingTimeGe X B ω₁ ≠ hittingTimeGe X B ω₂) ∧
      ∫ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ ≤
        C⁻¹ * ∫ ω, (B + A - X 0 ω) ∂μ := by
  have hprob : IsProbabilityMeasure rademacherWalkMeasure :=
    isProbabilityMeasure_rademacherWalkMeasure
  have hSub := rademacherShiftedWalk_submartingale
  have hA := rademacherShiftedWalk_step_bound
  have hX0 : ∀ ω, rademacherShiftedWalk 0 ω = 3 := fun ω ↦ by simp [rademacherShiftedWalk]
  have h0 : ∀ ω, rademacherShiftedWalk 0 ω ≤ (4 : ℝ) + 3 / 2 := fun ω ↦ by
    rw [hX0 ω]; norm_num
  have hhit_bounds : ∀ ω,
      0 < hittingTimeGe rademacherShiftedWalk 4 ω ∧
        hittingTimeGe rademacherShiftedWalk 4 ω ≤ 2 := fun ω ↦ by
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_zero (R := ℕ∞), coe_lt_hittingTimeGe_iff]
      intro k hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      rw [hX0 ω]
      norm_num
    · rw [← Nat.cast_two (R := ℕ∞), hittingTimeGe_le_coe_iff]
      refine ⟨2, le_rfl, ?_⟩
      simp only [rademacherShiftedWalk, Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]
      dsimp [rademacherStep]
      split_ifs <;> norm_num
  have hhit_nontriv :
      ∃ ω₁ ω₂, hittingTimeGe rademacherShiftedWalk 4 ω₁ ≠
        hittingTimeGe rademacherShiftedWalk 4 ω₂ := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, ?_⟩
    have h1 : hittingTimeGe rademacherShiftedWalk 4 (fun _ ↦ true) ≤ 1 := by
      rw [← Nat.cast_one (R := ℕ∞), hittingTimeGe_le_coe_iff]
      refine ⟨1, le_rfl, ?_⟩
      simp [rademacherShiftedWalk, rademacherStep]
      norm_num
    have h2 : (1 : ℕ∞) < hittingTimeGe rademacherShiftedWalk 4 (fun _ ↦ false) := by
      rw [← Nat.cast_one (R := ℕ∞), coe_lt_hittingTimeGe_iff]
      intro k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · simp [rademacherShiftedWalk]; norm_num
      · simp [rademacherShiftedWalk, rademacherStep]; norm_num
    exact ne_of_lt (lt_of_le_of_lt h1 h2)
  exact ⟨ℕ → Bool, inferInstance, rademacherWalkMeasure, rademacherPreFiltration,
    rademacherShiftedWalk, 4, 1, 3 / 2, hprob, by norm_num, by norm_num, hSub, hA, h0,
    hhit_bounds, hhit_nontriv,
    hSub.integral_toReal_hittingTimeGe_le (by norm_num) (Eventually.of_forall h0) hA⟩

/-- **Sharpness counterexample** showing that the initial hypothesis `X 0 ≤ B + A` cannot be
removed from `Submartingale.integral_toReal_hittingTimeGe_le` or
`Submartingale.condExp_hittingTimeGe_le`: on the fair Bernoulli sequence space
`(ℕ → Bool, Measure.infinitePi ...)` with `X k ω = 3 + k + (1/2) * ∑ j < k, (±1)`, drift
`C = 1`, step bound `A = 3/2`, and threshold `B = 0`, we have `B + A < X 0`, `hittingTimeGe X B = 0`
everywhere, yet `(B - X 0 + A) / C = -3/2 < 0`. -/
theorem exists_submartingale_hittingTimeGe_gt_of_lt_X0 :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (B C A : ℝ),
      IsProbabilityMeasure μ ∧
      0 < C ∧ 0 ≤ A ∧
      Submartingale (fun k ω ↦ X k ω - C * (k : ℝ)) ℱ μ ∧
      (∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ A) ∧
      (∃ ω₁ ω₂, X 1 ω₁ ≠ X 1 ω₂) ∧
      (∀ ω, B + A < X 0 ω) ∧
      (∀ ω, hittingTimeGe X B ω = 0) ∧
      (∀ ω, (B - X 0 ω + A) / C < ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal) ∧
      C⁻¹ * ∫ ω, (B + A - X 0 ω) ∂μ < ∫ ω, ((hittingTimeGe X B ω : ℕ∞) : ℝ≥0∞).toReal ∂μ := by
  have hprob : IsProbabilityMeasure rademacherWalkMeasure :=
    isProbabilityMeasure_rademacherWalkMeasure
  have hSub := rademacherShiftedWalk_submartingale
  have hA := rademacherShiftedWalk_step_bound
  have hnonconst : ∃ ω₁ ω₂, rademacherShiftedWalk 1 ω₁ ≠ rademacherShiftedWalk 1 ω₂ := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, ?_⟩
    simp [rademacherShiftedWalk, rademacherStep]
    norm_num
  have hX0 : ∀ ω, rademacherShiftedWalk 0 ω = 3 := fun ω ↦ by simp [rademacherShiftedWalk]
  have hhit0 : ∀ ω, hittingTimeGe rademacherShiftedWalk 0 ω = 0 := fun ω ↦ by
    rw [hittingTimeGe_eq_zero_iff, hX0 ω]
    norm_num
  refine ⟨ℕ → Bool, inferInstance, rademacherWalkMeasure, rademacherPreFiltration,
    rademacherShiftedWalk, 0, 1, 3 / 2, hprob, by norm_num, by norm_num,
    hSub, hA, hnonconst, ?_, hhit0, ?_, ?_⟩
  · intro ω
    rw [hX0 ω]
    norm_num
  · intro ω
    rw [hX0 ω, hhit0 ω]
    norm_num
  · have h1 : ∫ ω, ((0 : ℝ) + 3 / 2 - rademacherShiftedWalk 0 ω) ∂rademacherWalkMeasure =
        -(3 / 2 : ℝ) := by
      simp_rw [hX0]
      norm_num
    have h2 :
        ∫ ω, ((hittingTimeGe rademacherShiftedWalk 0 ω : ℕ∞) : ℝ≥0∞).toReal
          ∂rademacherWalkMeasure = 0 := by
      simp_rw [hhit0]
      norm_num
    rw [h1, h2]
    norm_num

end Witnesses

end MeasureTheory
