module

public import PaperLib.Probability.ProbabilityMassFunction.EmpiricalTotalVariation
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Sequential Stopping Rules for Distribution Identity and Closeness Testing

This module formalizes discrete-time sequential stopping rules over finite or countable alphabets,
their canonical two-hypothesis hitting times `τ₁`, `τ₂`, and overall stopping time `τ = min τ₁ τ₂`,
batch (fixed-sample-size) stopping rules, canonical i.i.d. one-sample and two-sample stream
measures, filtration stopping-time measurability, and symmetric/asymmetric `δ`-correctness notions
for identity testing, closeness testing, and equality-versus-inequality testing.

1. **Sequential stopping rules (`SeqStoppingRule`)**: prefix maps `decide : List α → Fin 3` (`0`
   continue, `1` accept `H₁`, `2` accept `H₂`) persistent under suffix extension, sample prefixes
   `samplePrefix`, hitting times `tau1`, `tau2`, and `tau`, mutual exclusivity of finite `tau1` and
   `tau2`, exact equivalences between `{tau2 ≤ tau1}` and `{tau1 = ⊤}`, and two-sample evaluation
   on equal-length word pairs via `List.zip`.
2. **Batch stopping rules (`IsBatchRule`, `ofBatchTest`, `ofTwoSampleBatchTest`)**: fixed-horizon
   stopping rules whose overall stopping time is identically `m`, together with exact formulas for
   `tau1` and `tau2`.
3. **Canonical i.i.d. streams and stopping-time measurability**: `streamFiltration`,
   `iidStreamMeasure`, `twoSampleStreamMeasure`, coordinate independence and marginal laws, finite
   prefix law `Measure.pi`, `IsStoppingTime` certificates for `tau1`, `tau2`, and `tau`, and
   measurability of `{tau1 < ⊤}` and `{tau2 < ⊤}` in the corresponding stopped `σ`-algebras.
4. **Expected sample complexity and `δ`-correctness**: extended-real expected stopping times
   `expectedTau1`, `expectedTau2`, `expectedTau`, `IsDeltaCorrectIdentity`,
   `IsDeltaCorrectCloseness`, `IsDeltaCorrectInequalityTest`, and probability bounds on
   `{tau1 < ⊤}` and `{tau2 < ⊤}`.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.SeqStoppingRule`, `ProbabilityTheory.SeqStoppingRule.ext`,
  `ProbabilityTheory.SeqStoppingRule.samplePrefix`,
  `ProbabilityTheory.SeqStoppingRule.samplePrefix_def`,
  `ProbabilityTheory.SeqStoppingRule.samplePrefix_zero`,
  `ProbabilityTheory.SeqStoppingRule.samplePrefix_succ`,
  `ProbabilityTheory.SeqStoppingRule.length_samplePrefix`,
  `ProbabilityTheory.SeqStoppingRule.samplePrefix_eq_append_of_le`
* `ProbabilityTheory.SeqStoppingRule.hittingTime`,
  `ProbabilityTheory.SeqStoppingRule.hittingTime_def`,
  `ProbabilityTheory.SeqStoppingRule.tau1`, `ProbabilityTheory.SeqStoppingRule.tau1_def`,
  `ProbabilityTheory.SeqStoppingRule.tau2`, `ProbabilityTheory.SeqStoppingRule.tau2_def`,
  `ProbabilityTheory.SeqStoppingRule.tau`, `ProbabilityTheory.SeqStoppingRule.tau_def`,
  `ProbabilityTheory.SeqStoppingRule.hittingTime_le_coe_iff_of_ne_zero`,
  `ProbabilityTheory.SeqStoppingRule.tau1_le_coe_iff`,
  `ProbabilityTheory.SeqStoppingRule.tau2_le_coe_iff`,
  `ProbabilityTheory.SeqStoppingRule.tau_le_coe_iff`,
  `ProbabilityTheory.SeqStoppingRule.tau1_lt_top_iff`,
  `ProbabilityTheory.SeqStoppingRule.tau2_lt_top_iff`,
  `ProbabilityTheory.SeqStoppingRule.tau_lt_top_iff`,
  `ProbabilityTheory.SeqStoppingRule.tau1_eq_top_or_tau2_eq_top`,
  `ProbabilityTheory.SeqStoppingRule.tau2_le_tau1_iff_tau1_eq_top`,
  `ProbabilityTheory.SeqStoppingRule.tau1_le_tau2_iff_tau2_eq_top`,
  `ProbabilityTheory.SeqStoppingRule.tau1_lt_tau2_iff_tau1_lt_top`,
  `ProbabilityTheory.SeqStoppingRule.tau2_lt_tau1_iff_tau2_lt_top`,
  `ProbabilityTheory.SeqStoppingRule.tau_eq_tau1_of_tau1_lt_top`,
  `ProbabilityTheory.SeqStoppingRule.tau_eq_tau2_of_tau2_lt_top`,
  `ProbabilityTheory.SeqStoppingRule.evalTwoSample`,
  `ProbabilityTheory.SeqStoppingRule.evalTwoSample_def`,
  `ProbabilityTheory.SeqStoppingRule.evalTwoSample_absorb`
* `ProbabilityTheory.SeqStoppingRule.IsBatchRule`,
  `ProbabilityTheory.SeqStoppingRule.isBatchRule_def`,
  `ProbabilityTheory.SeqStoppingRule.ofBatchTest`,
  `ProbabilityTheory.SeqStoppingRule.ofBatchTest_def`,
  `ProbabilityTheory.SeqStoppingRule.ofBatchTest_decide_of_lt`,
  `ProbabilityTheory.SeqStoppingRule.ofBatchTest_decide_of_le`,
  `ProbabilityTheory.SeqStoppingRule.ofBatchTest_tau1`,
  `ProbabilityTheory.SeqStoppingRule.ofBatchTest_tau2`,
  `ProbabilityTheory.SeqStoppingRule.ofBatchTest_tau`,
  `ProbabilityTheory.SeqStoppingRule.isBatchRule_ofBatchTest`,
  `ProbabilityTheory.SeqStoppingRule.ofTwoSampleBatchTest`,
  `ProbabilityTheory.SeqStoppingRule.ofTwoSampleBatchTest_def`,
  `ProbabilityTheory.SeqStoppingRule.isBatchRule_ofTwoSampleBatchTest`
* `ProbabilityTheory.streamFiltration`, `ProbabilityTheory.streamFiltration_def`,
  `ProbabilityTheory.iidStreamMeasure`, `ProbabilityTheory.iidStreamMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasure_iidStreamMeasure`,
  `ProbabilityTheory.iIndepFun_coord_iidStreamMeasure`,
  `ProbabilityTheory.map_coord_iidStreamMeasure`,
  `ProbabilityTheory.map_finPrefix_iidStreamMeasure`,
  `ProbabilityTheory.twoSampleStreamMeasure`, `ProbabilityTheory.twoSampleStreamMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasure_twoSampleStreamMeasure`,
  `ProbabilityTheory.iIndepFun_coord_twoSampleStreamMeasure`,
  `ProbabilityTheory.map_coord_twoSampleStreamMeasure`,
  `ProbabilityTheory.SeqStoppingRule.measurableSet_decide_samplePrefix_eq`,
  `ProbabilityTheory.SeqStoppingRule.isStoppingTime_tau1`,
  `ProbabilityTheory.SeqStoppingRule.isStoppingTime_tau2`,
  `ProbabilityTheory.SeqStoppingRule.isStoppingTime_tau`,
  `ProbabilityTheory.SeqStoppingRule.measurableSet_tau1_lt_top`,
  `ProbabilityTheory.SeqStoppingRule.measurableSet_tau2_lt_top`,
  `ProbabilityTheory.SeqStoppingRule.measurableSet_tau2_le_tau1`,
  `ProbabilityTheory.SeqStoppingRule.measurableSet_tau1_le_tau2`,
  `ProbabilityTheory.SeqStoppingRule.measurableSet_tau1_lt_top_stopped`,
  `ProbabilityTheory.SeqStoppingRule.measurableSet_tau2_lt_top_stopped`
* `ProbabilityTheory.SeqStoppingRule.expectedTau1`,
  `ProbabilityTheory.SeqStoppingRule.expectedTau1_def`,
  `ProbabilityTheory.SeqStoppingRule.expectedTau2`,
  `ProbabilityTheory.SeqStoppingRule.expectedTau2_def`,
  `ProbabilityTheory.SeqStoppingRule.expectedTau`,
  `ProbabilityTheory.SeqStoppingRule.expectedTau_def`,
  `ProbabilityTheory.IsDeltaCorrectIdentity`, `ProbabilityTheory.isDeltaCorrectIdentity_iff`,
  `ProbabilityTheory.IsDeltaCorrectCloseness`, `ProbabilityTheory.isDeltaCorrectCloseness_iff`,
  `ProbabilityTheory.IsDeltaCorrectInequalityTest`,
  `ProbabilityTheory.isDeltaCorrectInequalityTest_iff`,
  `ProbabilityTheory.IsDeltaCorrectIdentity.one_sub_le_prob_tau1_lt_top`,
  `ProbabilityTheory.IsDeltaCorrectIdentity.prob_tau1_lt_top_le`,
  `ProbabilityTheory.IsDeltaCorrectIdentity.one_sub_le_prob_tau2_lt_top`,
  `ProbabilityTheory.IsDeltaCorrectIdentity.prob_tau2_lt_top_le`,
  `ProbabilityTheory.IsDeltaCorrectCloseness.one_sub_le_prob_tau1_lt_top`,
  `ProbabilityTheory.IsDeltaCorrectCloseness.prob_tau1_lt_top_le`,
  `ProbabilityTheory.IsDeltaCorrectCloseness.one_sub_le_prob_tau2_lt_top`,
  `ProbabilityTheory.IsDeltaCorrectCloseness.prob_tau2_lt_top_le`
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α : Type*}

/-! ### 1. Sequential Stopping Rules and Sample Prefixes -/

/-- A sequential two-hypothesis stopping rule on an alphabet `α`. After observing a finite sample
prefix `x : List α`, `decide x = 0` means continue sampling, `decide x = 1` means stop and accept
`H₁`, and `decide x = 2` means stop and accept `H₂`. Once a non-zero decision is made, it persists
under every suffix extension. -/
@[ext]
structure SeqStoppingRule (α : Type*) where
  /-- Decision after observing a finite sample prefix (`0` continue, `1` accept `H₁`, `2` accept
  `H₂`). -/
  decide : List α → Fin 3
  /-- Persistence of non-zero decisions under suffix concatenation. -/
  absorb : ∀ (x y : List α), decide x ≠ 0 → decide (x ++ y) = decide x

namespace SeqStoppingRule

/-- The length-`t` sample prefix `[ω 0, ..., ω (t - 1)]` of an infinite sample stream `ω`. -/
def samplePrefix (ω : ℕ → α) (t : ℕ) : List α :=
  List.ofFn (fun i : Fin t ↦ ω i)

/-- Definitional expansion of `samplePrefix`. -/
theorem samplePrefix_def (ω : ℕ → α) (t : ℕ) :
    samplePrefix ω t = List.ofFn (fun i : Fin t ↦ ω i) := by rfl

/-- The length-zero sample prefix is the empty list. -/
@[simp]
theorem samplePrefix_zero (ω : ℕ → α) : samplePrefix ω 0 = [] := by
  simp [samplePrefix_def]

/-- Extending a sample prefix by one step appends `ω t`. -/
theorem samplePrefix_succ (ω : ℕ → α) (t : ℕ) :
    samplePrefix ω (t + 1) = samplePrefix ω t ++ [ω t] := by
  rw [samplePrefix_def, samplePrefix_def, List.ofFn_succ']
  simp

/-- The length of `samplePrefix ω t` is `t`. -/
@[simp]
theorem length_samplePrefix (ω : ℕ → α) (t : ℕ) : (samplePrefix ω t).length = t := by
  simp [samplePrefix_def]

/-- For `t ≤ n`, `samplePrefix ω n` extends `samplePrefix ω t` by a finite suffix. -/
theorem samplePrefix_eq_append_of_le (ω : ℕ → α) {t n : ℕ} (h : t ≤ n) :
    ∃ y : List α, samplePrefix ω n = samplePrefix ω t ++ y := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step m _ ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y ++ [ω m], ?_⟩
    rw [samplePrefix_succ, hy, List.append_assoc]

/-- First time at which a stopping rule `T` outputs decision `d : Fin 3` along the stream `ω`,
taking the value `⊤` if decision `d` is never reached. -/
noncomputable def hittingTime (T : SeqStoppingRule α) (d : Fin 3) (ω : ℕ → α) : WithTop ℕ :=
  sInf ((fun t : ℕ ↦ (t : WithTop ℕ)) '' {t : ℕ | T.decide (samplePrefix ω t) = d})

/-- Definitional formula for `hittingTime`. -/
theorem hittingTime_def (T : SeqStoppingRule α) (d : Fin 3) (ω : ℕ → α) :
    T.hittingTime d ω =
      sInf ((fun t : ℕ ↦ (t : WithTop ℕ)) '' {t : ℕ | T.decide (samplePrefix ω t) = d}) := by
  rfl

/-- Stopping time for accepting `H₁` (`decide = 1`). -/
noncomputable def tau1 (T : SeqStoppingRule α) (ω : ℕ → α) : WithTop ℕ :=
  T.hittingTime 1 ω

/-- Definitional formula for `tau1`. -/
theorem tau1_def (T : SeqStoppingRule α) (ω : ℕ → α) : T.tau1 ω = T.hittingTime 1 ω := by rfl

/-- Stopping time for accepting `H₂` (`decide = 2`). -/
noncomputable def tau2 (T : SeqStoppingRule α) (ω : ℕ → α) : WithTop ℕ :=
  T.hittingTime 2 ω

/-- Definitional formula for `tau2`. -/
theorem tau2_def (T : SeqStoppingRule α) (ω : ℕ → α) : T.tau2 ω = T.hittingTime 2 ω := by rfl

/-- Overall stopping time `τ = min τ₁ τ₂` of a stopping rule. -/
noncomputable def tau (T : SeqStoppingRule α) (ω : ℕ → α) : WithTop ℕ :=
  min (T.tau1 ω) (T.tau2 ω)

/-- Definitional formula for `tau`. -/
theorem tau_def (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau ω = min (T.tau1 ω) (T.tau2 ω) := by rfl

/-- For any non-zero decision `d`, `hittingTime d ω ≤ n` holds if and only if the rule outputs `d`
at time `n`. -/
theorem hittingTime_le_coe_iff_of_ne_zero (T : SeqStoppingRule α) {d : Fin 3} (hd : d ≠ 0)
    (ω : ℕ → α) (n : ℕ) :
    T.hittingTime d ω ≤ (n : WithTop ℕ) ↔ T.decide (samplePrefix ω n) = d := by
  constructor
  · intro hle
    rw [hittingTime_def] at hle
    have hex : ∃ t ≤ n, T.decide (samplePrefix ω t) = d := by
      by_contra hnone
      push Not at hnone
      have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤
          sInf ((fun t : ℕ ↦ (t : WithTop ℕ)) '' {t : ℕ | T.decide (samplePrefix ω t) = d}) := by
        refine le_sInf ?_
        rintro _ ⟨t, ht, rfl⟩
        have hlt : n < t := by
          by_contra hle'
          exact hnone t (not_lt.mp hle') ht
        exact WithTop.coe_le_coe.mpr hlt
      have hbad : n + 1 ≤ n := WithTop.coe_le_coe.mp (le_trans hge hle)
      omega
    obtain ⟨t, htn, ht⟩ := hex
    obtain ⟨y, hy⟩ := samplePrefix_eq_append_of_le ω htn
    rw [hy, T.absorb (samplePrefix ω t) y (ht ▸ hd), ht]
  · intro hdec
    rw [hittingTime_def]
    exact sInf_le ⟨n, hdec, rfl⟩

/-- `T.tau1 ω ≤ n` holds if and only if `T` outputs `1` after observing the first `n` samples. -/
theorem tau1_le_coe_iff (T : SeqStoppingRule α) (ω : ℕ → α) (n : ℕ) :
    T.tau1 ω ≤ (n : WithTop ℕ) ↔ T.decide (samplePrefix ω n) = 1 :=
  T.hittingTime_le_coe_iff_of_ne_zero (by decide) ω n

/-- `T.tau2 ω ≤ n` holds if and only if `T` outputs `2` after observing the first `n` samples. -/
theorem tau2_le_coe_iff (T : SeqStoppingRule α) (ω : ℕ → α) (n : ℕ) :
    T.tau2 ω ≤ (n : WithTop ℕ) ↔ T.decide (samplePrefix ω n) = 2 :=
  T.hittingTime_le_coe_iff_of_ne_zero (by decide) ω n

/-- `T.tau ω ≤ n` holds if and only if `T` has made a non-zero decision by time `n`. -/
theorem tau_le_coe_iff (T : SeqStoppingRule α) (ω : ℕ → α) (n : ℕ) :
    T.tau ω ≤ (n : WithTop ℕ) ↔ T.decide (samplePrefix ω n) ≠ 0 := by
  rw [tau_def, min_le_iff, tau1_le_coe_iff, tau2_le_coe_iff]
  generalize T.decide (samplePrefix ω n) = d
  fin_cases d <;> simp

/-- `T.tau1 ω < ⊤` holds if and only if `T` outputs `1` at some finite time `n`. -/
theorem tau1_lt_top_iff (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau1 ω < ⊤ ↔ ∃ n : ℕ, T.decide (samplePrefix ω n) = 1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
    exact ⟨n, (T.tau1_le_coe_iff ω n).mp (hn ▸ le_rfl)⟩
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt ((T.tau1_le_coe_iff ω n).mpr hn) (WithTop.coe_lt_top n)

/-- `T.tau2 ω < ⊤` holds if and only if `T` outputs `2` at some finite time `n`. -/
theorem tau2_lt_top_iff (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau2 ω < ⊤ ↔ ∃ n : ℕ, T.decide (samplePrefix ω n) = 2 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
    exact ⟨n, (T.tau2_le_coe_iff ω n).mp (hn ▸ le_rfl)⟩
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt ((T.tau2_le_coe_iff ω n).mpr hn) (WithTop.coe_lt_top n)

/-- `T.tau ω < ⊤` holds if and only if `T` stops at some finite time `n`. -/
theorem tau_lt_top_iff (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau ω < ⊤ ↔ ∃ n : ℕ, T.decide (samplePrefix ω n) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
    exact ⟨n, (T.tau_le_coe_iff ω n).mp (hn ▸ le_rfl)⟩
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt ((T.tau_le_coe_iff ω n).mpr hn) (WithTop.coe_lt_top n)

/-- Mutual exclusivity of `tau1` and `tau2`: at most one of the two stopping times can be finite on
any sample path. -/
theorem tau1_eq_top_or_tau2_eq_top (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau1 ω = ⊤ ∨ T.tau2 ω = ⊤ := by
  by_contra h
  push Not at h
  obtain ⟨n₁, hn₁⟩ := WithTop.ne_top_iff_exists.mp h.1
  obtain ⟨n₂, hn₂⟩ := WithTop.ne_top_iff_exists.mp h.2
  let m : ℕ := max n₁ n₂
  have h1 : T.decide (samplePrefix ω m) = 1 :=
    (T.tau1_le_coe_iff ω m).mp (hn₁ ▸ WithTop.coe_le_coe.mpr (le_max_left n₁ n₂))
  have h2 : T.decide (samplePrefix ω m) = 2 :=
    (T.tau2_le_coe_iff ω m).mp (hn₂ ▸ WithTop.coe_le_coe.mpr (le_max_right n₁ n₂))
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- The event `τ₂ ≤ τ₁` coincides with `τ₁ = ⊤` (either `H₂` is accepted or the rule never
stops). -/
theorem tau2_le_tau1_iff_tau1_eq_top (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau2 ω ≤ T.tau1 ω ↔ T.tau1 ω = ⊤ := by
  constructor
  · intro hle
    rcases T.tau1_eq_top_or_tau2_eq_top ω with h1 | h2
    · exact h1
    · exact top_unique (h2 ▸ hle)
  · intro h1
    simp [h1]

/-- The event `τ₁ ≤ τ₂` coincides with `τ₂ = ⊤` (either `H₁` is accepted or the rule never
stops). -/
theorem tau1_le_tau2_iff_tau2_eq_top (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau1 ω ≤ T.tau2 ω ↔ T.tau2 ω = ⊤ := by
  constructor
  · intro hle
    rcases T.tau1_eq_top_or_tau2_eq_top ω with h1 | h2
    · exact top_unique (h1 ▸ hle)
    · exact h2
  · intro h2
    simp [h2]

/-- The event `τ₁ < τ₂` coincides with `τ₁ < ⊤`. -/
theorem tau1_lt_tau2_iff_tau1_lt_top (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau1 ω < T.tau2 ω ↔ T.tau1 ω < ⊤ := by
  rw [← not_le, tau2_le_tau1_iff_tau1_eq_top, lt_top_iff_ne_top]

/-- The event `τ₂ < τ₁` coincides with `τ₂ < ⊤`. -/
theorem tau2_lt_tau1_iff_tau2_lt_top (T : SeqStoppingRule α) (ω : ℕ → α) :
    T.tau2 ω < T.tau1 ω ↔ T.tau2 ω < ⊤ := by
  rw [← not_le, tau1_le_tau2_iff_tau2_eq_top, lt_top_iff_ne_top]

/-- Whenever `τ₁ < ⊤`, the overall stopping time `τ` equals `τ₁`. -/
theorem tau_eq_tau1_of_tau1_lt_top (T : SeqStoppingRule α) {ω : ℕ → α} (h : T.tau1 ω < ⊤) :
    T.tau ω = T.tau1 ω := by
  rw [tau_def, min_eq_left]
  exact le_of_lt ((T.tau1_lt_tau2_iff_tau1_lt_top ω).mpr h)

/-- Whenever `τ₂ < ⊤`, the overall stopping time `τ` equals `τ₂`. -/
theorem tau_eq_tau2_of_tau2_lt_top (T : SeqStoppingRule α) {ω : ℕ → α} (h : T.tau2 ω < ⊤) :
    T.tau ω = T.tau2 ω := by
  rw [tau_def, min_eq_right]
  exact le_of_lt ((T.tau2_lt_tau1_iff_tau2_lt_top ω).mpr h)

/-- Evaluate a two-sample stopping rule `T : SeqStoppingRule (α × α)` on a pair of lists `(x, y)`
via `List.zip`. -/
def evalTwoSample (T : SeqStoppingRule (α × α)) (x y : List α) : Fin 3 :=
  T.decide (x.zip y)

/-- Definitional formula for `evalTwoSample`. -/
theorem evalTwoSample_def (T : SeqStoppingRule (α × α)) (x y : List α) :
    T.evalTwoSample x y = T.decide (x.zip y) := by rfl

/-- Persistence of a two-sample stopping rule under equal-length suffix extensions. -/
theorem evalTwoSample_absorb (T : SeqStoppingRule (α × α)) {x y z w : List α}
    (hxy : x.length = y.length) (hdec : T.evalTwoSample x y ≠ 0) :
    T.evalTwoSample (x ++ z) (y ++ w) = T.evalTwoSample x y := by
  rw [evalTwoSample_def, evalTwoSample_def, List.zip_append hxy]
  exact T.absorb (x.zip y) (z.zip w) hdec

/-! ### 2. Batch (Fixed-Sample-Size) Stopping Rules -/

/-- A stopping rule is a batch rule of sample size `m` if its overall stopping time `τ` is
identically equal to `m` on every sample path. -/
def IsBatchRule (T : SeqStoppingRule α) (m : ℕ) : Prop :=
  ∀ ω : ℕ → α, T.tau ω = (m : WithTop ℕ)

/-- Definitional characterization of `IsBatchRule`. -/
theorem isBatchRule_def (T : SeqStoppingRule α) (m : ℕ) :
    T.IsBatchRule m ↔ ∀ ω : ℕ → α, T.tau ω = (m : WithTop ℕ) := by rfl

/-- Construct a batch stopping rule of fixed sample size `m` from a binary decision function
`acceptH1 : (Fin m → α) → Bool` (`true` accepts `H₁`, `false` accepts `H₂`). -/
def ofBatchTest (m : ℕ) (acceptH1 : (Fin m → α) → Bool) : SeqStoppingRule α where
  decide x :=
    if h : m ≤ x.length then
      if acceptH1 (fun i : Fin m ↦ x[i.1]'(Nat.lt_of_lt_of_le i.2 h)) then 1 else 2
    else 0
  absorb x y hne := by
    by_cases h : m ≤ x.length
    · have hxy : m ≤ (x ++ y).length := le_trans h (by simp)
      simp only [h, hxy, ↓reduceDIte]
      have heq :
          (fun i : Fin m ↦ (x ++ y)[i.1]'(Nat.lt_of_lt_of_le i.2 hxy)) =
            (fun i : Fin m ↦ x[i.1]'(Nat.lt_of_lt_of_le i.2 h)) := by
        funext i
        exact List.getElem_append_left (Nat.lt_of_lt_of_le i.2 h)
      rw [heq]
    · simp [h] at hne

/-- Definitional formula for the decision map of `ofBatchTest`. -/
theorem ofBatchTest_def (m : ℕ) (acceptH1 : (Fin m → α) → Bool) (x : List α) :
    (ofBatchTest m acceptH1).decide x =
      if h : m ≤ x.length then
        if acceptH1 (fun i : Fin m ↦ x[i.1]'(Nat.lt_of_lt_of_le i.2 h)) then 1 else 2
      else 0 := by rfl

/-- Before observing `m` samples, `ofBatchTest m acceptH1` continues sampling (`0`). -/
theorem ofBatchTest_decide_of_lt (m : ℕ) (acceptH1 : (Fin m → α) → Bool) {x : List α}
    (hx : x.length < m) :
    (ofBatchTest m acceptH1).decide x = 0 := by
  have hnot : ¬ m ≤ x.length := not_le.mpr hx
  simp [ofBatchTest, hnot]

/-- Once at least `m` samples have been observed, `ofBatchTest m acceptH1` outputs `1` or `2`
according to `acceptH1` evaluated on the first `m` coordinates. -/
theorem ofBatchTest_decide_of_le (m : ℕ) (acceptH1 : (Fin m → α) → Bool) {x : List α}
    (hx : m ≤ x.length) :
    (ofBatchTest m acceptH1).decide x =
      if acceptH1 (fun i : Fin m ↦ x[i.1]'(Nat.lt_of_lt_of_le i.2 hx)) then 1 else 2 := by
  simp [ofBatchTest, hx]

/-- Exact formula for `tau1` of a batch stopping rule `ofBatchTest m acceptH1`. -/
theorem ofBatchTest_tau1 (m : ℕ) (acceptH1 : (Fin m → α) → Bool) (ω : ℕ → α) :
    (ofBatchTest m acceptH1).tau1 ω =
      if acceptH1 (fun i : Fin m ↦ ω i) then (m : WithTop ℕ) else ⊤ := by
  have hpref :
      ∀ {n : ℕ} (hn : m ≤ n),
        (fun i : Fin m ↦ (samplePrefix ω n)[i.1]'(by simpa using Nat.lt_of_lt_of_le i.2 hn)) =
          (fun i : Fin m ↦ ω i) := by
    intro n hn
    funext i
    simp [samplePrefix_def]
  cases hacc : acceptH1 (fun i : Fin m ↦ ω i)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eq_top_iff]
    by_contra hnot
    have hlt : (ofBatchTest m acceptH1).tau1 ω < ⊤ := lt_of_not_ge hnot
    obtain ⟨n, hn⟩ := (tau1_lt_top_iff _ _).mp hlt
    by_cases hmn : m ≤ n
    · rw [ofBatchTest_decide_of_le m acceptH1 (by simpa using hmn)] at hn
      simp [hpref hmn, hacc] at hn
    · rw [ofBatchTest_decide_of_lt m acceptH1 (by simpa using not_le.mp hmn)] at hn
      exact absurd hn (by decide)
  · simp only [↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [tau1_le_coe_iff, ofBatchTest_decide_of_le m acceptH1 (by simp)]
      simp [hpref le_rfl, hacc]
    · rw [tau1_def, hittingTime_def]
      refine le_sInf ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht' : (ofBatchTest m acceptH1).decide (samplePrefix ω t) = 1 := ht
      by_contra hlt
      have htm : t < m := by
        have : ¬ (m : WithTop ℕ) ≤ (t : WithTop ℕ) := hlt
        exact not_le.mp (fun h ↦ this (WithTop.coe_le_coe.mpr h))
      have hzero : (ofBatchTest m acceptH1).decide (samplePrefix ω t) = 0 :=
        ofBatchTest_decide_of_lt m acceptH1 (by simpa using htm)
      rw [hzero] at ht'
      exact absurd ht' (by decide)

/-- Exact formula for `tau2` of a batch stopping rule `ofBatchTest m acceptH1`. -/
theorem ofBatchTest_tau2 (m : ℕ) (acceptH1 : (Fin m → α) → Bool) (ω : ℕ → α) :
    (ofBatchTest m acceptH1).tau2 ω =
      if acceptH1 (fun i : Fin m ↦ ω i) then ⊤ else (m : WithTop ℕ) := by
  have hpref :
      ∀ {n : ℕ} (hn : m ≤ n),
        (fun i : Fin m ↦ (samplePrefix ω n)[i.1]'(by simpa using Nat.lt_of_lt_of_le i.2 hn)) =
          (fun i : Fin m ↦ ω i) := by
    intro n hn
    funext i
    simp [samplePrefix_def]
  cases hacc : acceptH1 (fun i : Fin m ↦ ω i)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [tau2_le_coe_iff, ofBatchTest_decide_of_le m acceptH1 (by simp)]
      simp [hpref le_rfl, hacc]
    · rw [tau2_def, hittingTime_def]
      refine le_sInf ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht' : (ofBatchTest m acceptH1).decide (samplePrefix ω t) = 2 := ht
      by_contra hlt
      have htm : t < m := by
        have : ¬ (m : WithTop ℕ) ≤ (t : WithTop ℕ) := hlt
        exact not_le.mp (fun h ↦ this (WithTop.coe_le_coe.mpr h))
      have hzero : (ofBatchTest m acceptH1).decide (samplePrefix ω t) = 0 :=
        ofBatchTest_decide_of_lt m acceptH1 (by simpa using htm)
      rw [hzero] at ht'
      exact absurd ht' (by decide)
  · simp only [↓reduceIte]
    rw [eq_top_iff]
    by_contra hnot
    have hlt : (ofBatchTest m acceptH1).tau2 ω < ⊤ := lt_of_not_ge hnot
    obtain ⟨n, hn⟩ := (tau2_lt_top_iff _ _).mp hlt
    by_cases hmn : m ≤ n
    · rw [ofBatchTest_decide_of_le m acceptH1 (by simpa using hmn)] at hn
      simp [hpref hmn, hacc] at hn
    · rw [ofBatchTest_decide_of_lt m acceptH1 (by simpa using not_le.mp hmn)] at hn
      exact absurd hn (by decide)

/-- The overall stopping time of `ofBatchTest m acceptH1` is identically `m`. -/
theorem ofBatchTest_tau (m : ℕ) (acceptH1 : (Fin m → α) → Bool) (ω : ℕ → α) :
    (ofBatchTest m acceptH1).tau ω = (m : WithTop ℕ) := by
  rw [tau_def, ofBatchTest_tau1, ofBatchTest_tau2]
  split_ifs <;> simp

/-- Every `ofBatchTest m acceptH1` satisfies `IsBatchRule m`. -/
theorem isBatchRule_ofBatchTest (m : ℕ) (acceptH1 : (Fin m → α) → Bool) :
    (ofBatchTest m acceptH1).IsBatchRule m :=
  ofBatchTest_tau m acceptH1

/-- Construct a two-sample batch stopping rule of sample size `m` from a binary decision function
on pairs of `m`-samples. -/
def ofTwoSampleBatchTest (m : ℕ) (acceptH1 : (Fin m → α) → (Fin m → α) → Bool) :
    SeqStoppingRule (α × α) :=
  ofBatchTest m (fun z ↦ acceptH1 (fun i ↦ (z i).1) (fun i ↦ (z i).2))

/-- Definitional expansion of `ofTwoSampleBatchTest`. -/
theorem ofTwoSampleBatchTest_def (m : ℕ) (acceptH1 : (Fin m → α) → (Fin m → α) → Bool) :
    ofTwoSampleBatchTest m acceptH1 =
      ofBatchTest m (fun z ↦ acceptH1 (fun i ↦ (z i).1) (fun i ↦ (z i).2)) := by rfl

/-- Every `ofTwoSampleBatchTest m acceptH1` is a batch rule of sample size `m`. -/
theorem isBatchRule_ofTwoSampleBatchTest (m : ℕ)
    (acceptH1 : (Fin m → α) → (Fin m → α) → Bool) :
    (ofTwoSampleBatchTest m acceptH1).IsBatchRule m :=
  isBatchRule_ofBatchTest m _

end SeqStoppingRule

/-! ### 3. Canonical i.i.d. Stream Measures and Stopping-Time Measurability -/

/-- The canonical prefix filtration on infinite streams `ℕ → α`, where `streamFiltration α n` is
generated by the first `n` coordinates `ω 0, ..., ω (n - 1)`. -/
def streamFiltration (α : Type*) [MeasurableSpace α] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) :=
  prefixFiltration (fun k (ω : ℕ → α) ↦ ω k) (fun k ↦ measurable_pi_apply k)

/-- Definitional formula for `streamFiltration`. -/
theorem streamFiltration_def (α : Type*) [MeasurableSpace α] :
    streamFiltration α =
      prefixFiltration (fun k (ω : ℕ → α) ↦ ω k) (fun k ↦ measurable_pi_apply k) := by rfl

/-- The canonical i.i.d. probability measure on infinite streams `ℕ → α` with marginal
`p : PMF α`. -/
noncomputable def iidStreamMeasure [MeasurableSpace α] (p : PMF α) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)

/-- Definitional formula for `iidStreamMeasure`. -/
theorem iidStreamMeasure_def [MeasurableSpace α] (p : PMF α) :
    iidStreamMeasure p = Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) := by rfl

/-- `iidStreamMeasure p` is a probability measure. -/
instance instIsProbabilityMeasure_iidStreamMeasure [MeasurableSpace α] (p : PMF α) :
    IsProbabilityMeasure (iidStreamMeasure p) := by
  rw [iidStreamMeasure_def]
  infer_instance

/-- The coordinate projections on `ℕ → α` are mutually independent under `iidStreamMeasure p`. -/
theorem iIndepFun_coord_iidStreamMeasure [MeasurableSpace α] (p : PMF α) :
    iIndepFun (fun k (ω : ℕ → α) ↦ ω k) (iidStreamMeasure p) := by
  rw [iidStreamMeasure_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (a : α) ↦ a) (fun _ ↦ measurable_id)

/-- Every coordinate marginal of `iidStreamMeasure p` equals `p.toMeasure`. -/
theorem map_coord_iidStreamMeasure [MeasurableSpace α] (p : PMF α) (k : ℕ) :
    (iidStreamMeasure p).map (fun ω : ℕ → α ↦ ω k) = p.toMeasure := by
  rw [iidStreamMeasure_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ p.toMeasure) k

/-- The law of the first `m` coordinates `(ω 0, ..., ω (m - 1))` under `iidStreamMeasure p` is the
finite product measure `Measure.pi (fun _ : Fin m ↦ p.toMeasure)`. -/
theorem map_finPrefix_iidStreamMeasure [MeasurableSpace α] (p : PMF α) (m : ℕ) :
    (iidStreamMeasure p).map (fun (ω : ℕ → α) (i : Fin m) ↦ ω i.1) =
      Measure.pi (fun _ : Fin m ↦ p.toMeasure) := by
  let e : Fin m ≃ (Finset.range m : Finset ℕ) :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp :
      (fun (ω : ℕ → α) (i : Fin m) ↦ ω i.1) =
        (MeasurableEquiv.piCongrLeft (fun _ : (Finset.range m : Finset ℕ) ↦ α) e).symm ∘
          (Finset.range m).restrict := by
    funext ω i
    rfl
  rw [iidStreamMeasure_def, hcomp, ← Measure.map_map
    (MeasurableEquiv.piCongrLeft (fun _ : (Finset.range m : Finset ℕ) ↦ α) e).symm.measurable
    (Finset.measurable_restrict (Finset.range m)),
    Measure.infinitePi_map_restrict]
  simpa [e] using
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : (Finset.range m : Finset ℕ) ↦ p.toMeasure)
      e).symm.map_eq

/-- The canonical paired two-sample i.i.d. probability measure on `ℕ → α × α` with independent
coordinate streams sampled from `p` and `q`. -/
noncomputable def twoSampleStreamMeasure [MeasurableSpace α] (p q : PMF α) :
    Measure (ℕ → α × α) :=
  Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure.prod q.toMeasure)

/-- Definitional formula for `twoSampleStreamMeasure`. -/
theorem twoSampleStreamMeasure_def [MeasurableSpace α] (p q : PMF α) :
    twoSampleStreamMeasure p q =
      Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure.prod q.toMeasure) := by rfl

/-- `twoSampleStreamMeasure p q` is a probability measure. -/
instance instIsProbabilityMeasure_twoSampleStreamMeasure [MeasurableSpace α] (p q : PMF α) :
    IsProbabilityMeasure (twoSampleStreamMeasure p q) := by
  rw [twoSampleStreamMeasure_def]
  infer_instance

/-- The paired coordinates on `ℕ → α × α` are mutually independent under
`twoSampleStreamMeasure p q`. -/
theorem iIndepFun_coord_twoSampleStreamMeasure [MeasurableSpace α] (p q : PMF α) :
    iIndepFun (fun k (ω : ℕ → α × α) ↦ ω k) (twoSampleStreamMeasure p q) := by
  rw [twoSampleStreamMeasure_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (ab : α × α) ↦ ab) (fun _ ↦ measurable_id)

/-- Every paired coordinate marginal of `twoSampleStreamMeasure p q` equals
`p.toMeasure.prod q.toMeasure`. -/
theorem map_coord_twoSampleStreamMeasure [MeasurableSpace α] (p q : PMF α) (k : ℕ) :
    (twoSampleStreamMeasure p q).map (fun ω : ℕ → α × α ↦ ω k) =
      p.toMeasure.prod q.toMeasure := by
  rw [twoSampleStreamMeasure_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ p.toMeasure.prod q.toMeasure) k

namespace SeqStoppingRule

/-- On a countable discrete alphabet, every prefix decision event
`{ω | T.decide (samplePrefix ω n) = d}` is measurable with respect to `streamFiltration α n`. -/
theorem measurableSet_decide_samplePrefix_eq [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] (T : SeqStoppingRule α) (n : ℕ) (d : Fin 3) :
    MeasurableSet[streamFiltration α n] {ω : ℕ → α | T.decide (samplePrefix ω n) = d} := by
  have heq :
      {ω : ℕ → α | T.decide (samplePrefix ω n) = d} =
        ⋃ (x : Fin n → α) (_ : T.decide (List.ofFn x) = d),
          ⋂ (i : Fin n), (fun ω : ℕ → α ↦ ω i.1) ⁻¹' {x i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨fun i : Fin n ↦ ω i.1, ?_, fun _ ↦ rfl⟩
      simpa [samplePrefix_def] using h
    · rintro ⟨x, hx, hω⟩
      have hfun : (fun i : Fin n ↦ ω i.1) = x := funext hω
      rw [samplePrefix_def, hfun]
      exact hx
  rw [heq]
  refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun i ↦ ?_
  have hmeas : Measurable[streamFiltration α n] (fun ω : ℕ → α ↦ ω i.1) := by
    rw [streamFiltration_def]
    exact measurable_prefixFiltration_of_lt (fun k (ω : ℕ → α) ↦ ω k)
      (fun k ↦ measurable_pi_apply k) i.2
  exact hmeas MeasurableSet.of_discrete

/-- `T.tau1` is a stopping time with respect to `streamFiltration α`. -/
theorem isStoppingTime_tau1 [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (T : SeqStoppingRule α) :
    IsStoppingTime (streamFiltration α) T.tau1 := by
  intro n
  convert T.measurableSet_decide_samplePrefix_eq n 1 using 1
  ext ω
  exact T.tau1_le_coe_iff ω n

/-- `T.tau2` is a stopping time with respect to `streamFiltration α`. -/
theorem isStoppingTime_tau2 [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (T : SeqStoppingRule α) :
    IsStoppingTime (streamFiltration α) T.tau2 := by
  intro n
  convert T.measurableSet_decide_samplePrefix_eq n 2 using 1
  ext ω
  exact T.tau2_le_coe_iff ω n

/-- The overall stopping time `T.tau = min T.tau1 T.tau2` is a stopping time with respect to
`streamFiltration α`. -/
theorem isStoppingTime_tau [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (T : SeqStoppingRule α) :
    IsStoppingTime (streamFiltration α) T.tau :=
  T.isStoppingTime_tau1.min T.isStoppingTime_tau2

/-- The acceptance event `{ω | T.tau1 ω < ⊤}` is measurable. -/
theorem measurableSet_tau1_lt_top [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (T : SeqStoppingRule α) :
    MeasurableSet {ω : ℕ → α | T.tau1 ω < ⊤} := by
  have heq : {ω : ℕ → α | T.tau1 ω < ⊤} = ⋃ n : ℕ, {ω : ℕ → α | T.tau1 ω ≤ (n : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
      exact ⟨n, hn ▸ le_rfl⟩
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (WithTop.coe_lt_top n)
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (streamFiltration α).le n _ (T.isStoppingTime_tau1 n)

/-- The rejection event `{ω | T.tau2 ω < ⊤}` is measurable. -/
theorem measurableSet_tau2_lt_top [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (T : SeqStoppingRule α) :
    MeasurableSet {ω : ℕ → α | T.tau2 ω < ⊤} := by
  have heq : {ω : ℕ → α | T.tau2 ω < ⊤} = ⋃ n : ℕ, {ω : ℕ → α | T.tau2 ω ≤ (n : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
      exact ⟨n, hn ▸ le_rfl⟩
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (WithTop.coe_lt_top n)
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (streamFiltration α).le n _ (T.isStoppingTime_tau2 n)

/-- The type-I error event `{ω | T.tau2 ω ≤ T.tau1 ω}` is measurable. -/
theorem measurableSet_tau2_le_tau1 [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (T : SeqStoppingRule α) :
    MeasurableSet {ω : ℕ → α | T.tau2 ω ≤ T.tau1 ω} := by
  have heq : {ω : ℕ → α | T.tau2 ω ≤ T.tau1 ω} = {ω : ℕ → α | T.tau1 ω < ⊤}ᶜ := by
    ext ω
    simp [T.tau2_le_tau1_iff_tau1_eq_top]
  rw [heq]
  exact T.measurableSet_tau1_lt_top.compl

/-- The type-II error event `{ω | T.tau1 ω ≤ T.tau2 ω}` is measurable. -/
theorem measurableSet_tau1_le_tau2 [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (T : SeqStoppingRule α) :
    MeasurableSet {ω : ℕ → α | T.tau1 ω ≤ T.tau2 ω} := by
  have heq : {ω : ℕ → α | T.tau1 ω ≤ T.tau2 ω} = {ω : ℕ → α | T.tau2 ω < ⊤}ᶜ := by
    ext ω
    simp [T.tau1_le_tau2_iff_tau2_eq_top]
  rw [heq]
  exact T.measurableSet_tau2_lt_top.compl

/-- The acceptance event `{ω | T.tau1 ω < ⊤}` belongs to the stopped `σ`-algebra of `T.tau1`. -/
theorem measurableSet_tau1_lt_top_stopped [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] (T : SeqStoppingRule α) :
    MeasurableSet[T.isStoppingTime_tau1.measurableSpace] {ω : ℕ → α | T.tau1 ω < ⊤} := by
  rw [T.isStoppingTime_tau1.measurableSet]
  refine ⟨?_, fun n ↦ ?_⟩
  · have heq :
        {ω : ℕ → α | T.tau1 ω < ⊤} = ⋃ n : ℕ, {ω : ℕ → α | T.tau1 ω ≤ (n : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
        exact ⟨n, hn ▸ le_rfl⟩
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt hn (WithTop.coe_lt_top n)
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      le_iSup (fun k ↦ streamFiltration α k) n _ (T.isStoppingTime_tau1 n)
  · have heq :
        {ω : ℕ → α | T.tau1 ω < ⊤} ∩ {ω : ℕ → α | T.tau1 ω ≤ (n : WithTop ℕ)} =
          {ω : ℕ → α | T.tau1 ω ≤ (n : WithTop ℕ)} :=
      Set.inter_eq_right.mpr fun ω hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top n)
    convert T.isStoppingTime_tau1 n using 1

/-- The rejection event `{ω | T.tau2 ω < ⊤}` belongs to the stopped `σ`-algebra of `T.tau2`. -/
theorem measurableSet_tau2_lt_top_stopped [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] (T : SeqStoppingRule α) :
    MeasurableSet[T.isStoppingTime_tau2.measurableSpace] {ω : ℕ → α | T.tau2 ω < ⊤} := by
  rw [T.isStoppingTime_tau2.measurableSet]
  refine ⟨?_, fun n ↦ ?_⟩
  · have heq :
        {ω : ℕ → α | T.tau2 ω < ⊤} = ⋃ n : ℕ, {ω : ℕ → α | T.tau2 ω ≤ (n : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne
        exact ⟨n, hn ▸ le_rfl⟩
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt hn (WithTop.coe_lt_top n)
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      le_iSup (fun k ↦ streamFiltration α k) n _ (T.isStoppingTime_tau2 n)
  · have heq :
        {ω : ℕ → α | T.tau2 ω < ⊤} ∩ {ω : ℕ → α | T.tau2 ω ≤ (n : WithTop ℕ)} =
          {ω : ℕ → α | T.tau2 ω ≤ (n : WithTop ℕ)} :=
      Set.inter_eq_right.mpr fun ω hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top n)
    convert T.isStoppingTime_tau2 n using 1

/-! ### 4. Expected Sample Complexity and `δ`-Correctness -/

/-- Extended-real expected value of `T.tau1` under a stream measure `μ`. -/
noncomputable def expectedTau1 (T : SeqStoppingRule α) [MeasurableSpace α]
    (μ : Measure (ℕ → α)) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (T.tau1 ω) ∂μ

/-- Definitional formula for `expectedTau1`. -/
theorem expectedTau1_def (T : SeqStoppingRule α) [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    T.expectedTau1 μ = ∫⁻ ω, ENat.toENNReal (T.tau1 ω) ∂μ := by rfl

/-- Extended-real expected value of `T.tau2` under a stream measure `μ`. -/
noncomputable def expectedTau2 (T : SeqStoppingRule α) [MeasurableSpace α]
    (μ : Measure (ℕ → α)) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (T.tau2 ω) ∂μ

/-- Definitional formula for `expectedTau2`. -/
theorem expectedTau2_def (T : SeqStoppingRule α) [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    T.expectedTau2 μ = ∫⁻ ω, ENat.toENNReal (T.tau2 ω) ∂μ := by rfl

/-- Extended-real expected value of the overall stopping time `T.tau` under `μ`. -/
noncomputable def expectedTau (T : SeqStoppingRule α) [MeasurableSpace α]
    (μ : Measure (ℕ → α)) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (T.tau ω) ∂μ

/-- Definitional formula for `expectedTau`. -/
theorem expectedTau_def (T : SeqStoppingRule α) [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    T.expectedTau μ = ∫⁻ ω, ENat.toENNReal (T.tau ω) ∂μ := by rfl

end SeqStoppingRule

/-- Symmetric `δ`-correctness for sequential identity testing of `H₁ : q = p` versus
`H₂ : p.tvDist q > ε`. -/
def IsDeltaCorrectIdentity [Fintype α] [MeasurableSpace α]
    (T : SeqStoppingRule α) (p : PMF α) (ε δ : ℝ) : Prop :=
  (iidStreamMeasure p).real {ω | T.tau2 ω ≤ T.tau1 ω} ≤ δ ∧
    ∀ q : PMF α, ε < p.tvDist q → (iidStreamMeasure q).real {ω | T.tau1 ω ≤ T.tau2 ω} ≤ δ

/-- Definitional characterization of `IsDeltaCorrectIdentity`. -/
theorem isDeltaCorrectIdentity_iff [Fintype α] [MeasurableSpace α]
    (T : SeqStoppingRule α) (p : PMF α) (ε δ : ℝ) :
    IsDeltaCorrectIdentity T p ε δ ↔
      (iidStreamMeasure p).real {ω | T.tau2 ω ≤ T.tau1 ω} ≤ δ ∧
        ∀ q : PMF α, ε < p.tvDist q → (iidStreamMeasure q).real {ω | T.tau1 ω ≤ T.tau2 ω} ≤ δ := by
  rfl

/-- Symmetric `δ`-correctness for sequential closeness testing of `H₁ : p = q` versus
`H₂ : p.tvDist q > ε`. -/
def IsDeltaCorrectCloseness [Fintype α] [MeasurableSpace α]
    (T : SeqStoppingRule (α × α)) (ε δ : ℝ) : Prop :=
  (∀ p : PMF α, (twoSampleStreamMeasure p p).real {ω | T.tau2 ω ≤ T.tau1 ω} ≤ δ) ∧
    (∀ p q : PMF α, ε < p.tvDist q →
      (twoSampleStreamMeasure p q).real {ω | T.tau1 ω ≤ T.tau2 ω} ≤ δ)

/-- Definitional characterization of `IsDeltaCorrectCloseness`. -/
theorem isDeltaCorrectCloseness_iff [Fintype α] [MeasurableSpace α]
    (T : SeqStoppingRule (α × α)) (ε δ : ℝ) :
    IsDeltaCorrectCloseness T ε δ ↔
      (∀ p : PMF α, (twoSampleStreamMeasure p p).real {ω | T.tau2 ω ≤ T.tau1 ω} ≤ δ) ∧
        (∀ p q : PMF α, ε < p.tvDist q →
          (twoSampleStreamMeasure p q).real {ω | T.tau1 ω ≤ T.tau2 ω} ≤ δ) := by
  rfl

/-- `δ`-correctness for sequential equality-versus-inequality testing (`ε = 0`): when `p = q` the
rule rejects (`τ₂ < ⊤`) with probability at most `δ`, and when `p ≠ q` it rejects with probability
at least `1 - δ`. -/
def IsDeltaCorrectInequalityTest [MeasurableSpace α]
    (T : SeqStoppingRule (α × α)) (δ : ℝ) : Prop :=
  (∀ p : PMF α, (twoSampleStreamMeasure p p).real {ω | T.tau2 ω < ⊤} ≤ δ) ∧
    (∀ p q : PMF α, p ≠ q → 1 - δ ≤ (twoSampleStreamMeasure p q).real {ω | T.tau2 ω < ⊤})

/-- Definitional characterization of `IsDeltaCorrectInequalityTest`. -/
theorem isDeltaCorrectInequalityTest_iff [MeasurableSpace α]
    (T : SeqStoppingRule (α × α)) (δ : ℝ) :
    IsDeltaCorrectInequalityTest T δ ↔
      (∀ p : PMF α, (twoSampleStreamMeasure p p).real {ω | T.tau2 ω < ⊤} ≤ δ) ∧
        (∀ p q : PMF α, p ≠ q → 1 - δ ≤ (twoSampleStreamMeasure p q).real {ω | T.tau2 ω < ⊤}) := by
  rfl

private theorem prob_tau1_lt_top_add_tau2_le_tau1 [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] (T : SeqStoppingRule α) (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ] :
    μ.real {ω | T.tau1 ω < ⊤} + μ.real {ω | T.tau2 ω ≤ T.tau1 ω} = 1 := by
  have hcompl : {ω : ℕ → α | T.tau2 ω ≤ T.tau1 ω} = {ω : ℕ → α | T.tau1 ω < ⊤}ᶜ := by
    ext ω
    simp [T.tau2_le_tau1_iff_tau1_eq_top]
  rw [hcompl, probReal_compl_eq_one_sub T.measurableSet_tau1_lt_top]
  ring

private theorem prob_tau2_lt_top_add_tau1_le_tau2 [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] (T : SeqStoppingRule α) (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ] :
    μ.real {ω | T.tau2 ω < ⊤} + μ.real {ω | T.tau1 ω ≤ T.tau2 ω} = 1 := by
  have hcompl : {ω : ℕ → α | T.tau1 ω ≤ T.tau2 ω} = {ω : ℕ → α | T.tau2 ω < ⊤}ᶜ := by
    ext ω
    simp [T.tau1_le_tau2_iff_tau2_eq_top]
  rw [hcompl, probReal_compl_eq_one_sub T.measurableSet_tau2_lt_top]
  ring

private theorem prob_tau1_lt_top_le_tau1_le_tau2 [MeasurableSpace α]
    (T : SeqStoppingRule α) (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ] :
    μ.real {ω | T.tau1 ω < ⊤} ≤ μ.real {ω | T.tau1 ω ≤ T.tau2 ω} := by
  refine measureReal_mono ?_
  intro ω hω
  exact le_of_lt ((T.tau1_lt_tau2_iff_tau1_lt_top ω).mpr hω)

private theorem prob_tau2_lt_top_le_tau2_le_tau1 [MeasurableSpace α]
    (T : SeqStoppingRule α) (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ] :
    μ.real {ω | T.tau2 ω < ⊤} ≤ μ.real {ω | T.tau2 ω ≤ T.tau1 ω} := by
  refine measureReal_mono ?_
  intro ω hω
  exact le_of_lt ((T.tau2_lt_tau1_iff_tau2_lt_top ω).mpr hω)

namespace IsDeltaCorrectIdentity

/-- Under `H₁`, a `δ`-correct identity tester satisfies `ℙ_p(τ₁ < ⊤) ≥ 1 - δ`. -/
theorem one_sub_le_prob_tau1_lt_top [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {T : SeqStoppingRule α} {p : PMF α} {ε δ : ℝ} (h : IsDeltaCorrectIdentity T p ε δ) :
    1 - δ ≤ (iidStreamMeasure p).real {ω | T.tau1 ω < ⊤} := by
  linarith [h.1, prob_tau1_lt_top_add_tau2_le_tau1 T (iidStreamMeasure p)]

/-- Under `H₂` (`p.tvDist q > ε`), a `δ`-correct identity tester satisfies `ℙ_q(τ₁ < ⊤) ≤ δ`. -/
theorem prob_tau1_lt_top_le [Fintype α] [MeasurableSpace α]
    {T : SeqStoppingRule α} {p q : PMF α} {ε δ : ℝ} (h : IsDeltaCorrectIdentity T p ε δ)
    (hq : ε < p.tvDist q) :
    (iidStreamMeasure q).real {ω | T.tau1 ω < ⊤} ≤ δ :=
  le_trans (prob_tau1_lt_top_le_tau1_le_tau2 T (iidStreamMeasure q)) (h.2 q hq)

/-- Under `H₂` (`p.tvDist q > ε`), a `δ`-correct identity tester satisfies
`ℙ_q(τ₂ < ⊤) ≥ 1 - δ`. -/
theorem one_sub_le_prob_tau2_lt_top [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {T : SeqStoppingRule α} {p q : PMF α} {ε δ : ℝ} (h : IsDeltaCorrectIdentity T p ε δ)
    (hq : ε < p.tvDist q) :
    1 - δ ≤ (iidStreamMeasure q).real {ω | T.tau2 ω < ⊤} := by
  linarith [h.2 q hq, prob_tau2_lt_top_add_tau1_le_tau2 T (iidStreamMeasure q)]

/-- Under `H₁`, a `δ`-correct identity tester satisfies `ℙ_p(τ₂ < ⊤) ≤ δ`. -/
theorem prob_tau2_lt_top_le [Fintype α] [MeasurableSpace α]
    {T : SeqStoppingRule α} {p : PMF α} {ε δ : ℝ} (h : IsDeltaCorrectIdentity T p ε δ) :
    (iidStreamMeasure p).real {ω | T.tau2 ω < ⊤} ≤ δ :=
  le_trans (prob_tau2_lt_top_le_tau2_le_tau1 T (iidStreamMeasure p)) h.1

end IsDeltaCorrectIdentity

namespace IsDeltaCorrectCloseness

/-- Under `H₁` (`p = q`), a `δ`-correct closeness tester satisfies `ℙ_{p,p}(τ₁ < ⊤) ≥ 1 - δ`. -/
theorem one_sub_le_prob_tau1_lt_top [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {T : SeqStoppingRule (α × α)} {ε δ : ℝ} (h : IsDeltaCorrectCloseness T ε δ) (p : PMF α) :
    1 - δ ≤ (twoSampleStreamMeasure p p).real {ω | T.tau1 ω < ⊤} := by
  linarith [h.1 p, prob_tau1_lt_top_add_tau2_le_tau1 T (twoSampleStreamMeasure p p)]

/-- Under `H₂` (`p.tvDist q > ε`), a `δ`-correct closeness tester satisfies
`ℙ_{p,q}(τ₁ < ⊤) ≤ δ`. -/
theorem prob_tau1_lt_top_le [Fintype α] [MeasurableSpace α]
    {T : SeqStoppingRule (α × α)} {ε δ : ℝ} (h : IsDeltaCorrectCloseness T ε δ) {p q : PMF α}
    (hpq : ε < p.tvDist q) :
    (twoSampleStreamMeasure p q).real {ω | T.tau1 ω < ⊤} ≤ δ :=
  le_trans (prob_tau1_lt_top_le_tau1_le_tau2 T (twoSampleStreamMeasure p q)) (h.2 p q hpq)

/-- Under `H₂` (`p.tvDist q > ε`), a `δ`-correct closeness tester satisfies
`ℙ_{p,q}(τ₂ < ⊤) ≥ 1 - δ`. -/
theorem one_sub_le_prob_tau2_lt_top [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {T : SeqStoppingRule (α × α)} {ε δ : ℝ} (h : IsDeltaCorrectCloseness T ε δ) {p q : PMF α}
    (hpq : ε < p.tvDist q) :
    1 - δ ≤ (twoSampleStreamMeasure p q).real {ω | T.tau2 ω < ⊤} := by
  linarith [h.2 p q hpq, prob_tau2_lt_top_add_tau1_le_tau2 T (twoSampleStreamMeasure p q)]

/-- Under `H₁` (`p = q`), a `δ`-correct closeness tester satisfies `ℙ_{p,p}(τ₂ < ⊤) ≤ δ`. -/
theorem prob_tau2_lt_top_le [Fintype α] [MeasurableSpace α]
    {T : SeqStoppingRule (α × α)} {ε δ : ℝ} (h : IsDeltaCorrectCloseness T ε δ) (p : PMF α) :
    (twoSampleStreamMeasure p p).real {ω | T.tau2 ω < ⊤} ≤ δ :=
  le_trans (prob_tau2_lt_top_le_tau2_le_tau1 T (twoSampleStreamMeasure p p)) (h.1 p)

end IsDeltaCorrectCloseness

end ProbabilityTheory
