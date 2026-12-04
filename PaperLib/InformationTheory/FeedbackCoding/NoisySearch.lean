module

public import PaperLib.InformationTheory.FeedbackCoding.BscProtocol

/-!
# Adaptive Noisy Interval Search and Reduction to BSC(p) Feedback Coding

This module defines deterministic and randomized adaptive noisy interval search schemes and proves
their exact reduction to variable-length coding over a $\mathrm{BSC}(p)$ channel with noiseless
feedback:

1. **Deterministic and randomized noisy search codes** (`InformationTheory.DetNoisySearchCode`,
   `InformationTheory.NoisySearchCode`): causal endpoint query protocols over `n` sub-intervals
   receiving noisy binary comparison responses `xor (decide (j.val ≤ l.val)) (z k)`, cumulative
   decision status `decisionAt`, query-count stopping time `stoppingTime`, decoded interval
   `estimate`, conditional/average error probabilities (`condErrorProb`, `avgErrorProb`),
   conditional/average expected query counts (`condExpectedQueries`, `expectedQueries`,
   `IsFiniteCondExpectedQueries`, `IsFiniteExpectedQueries`), and fixed-length predicate
   `IsFixedLength`.
2. **Canonical reduction to $\mathrm{BSC}(p)$ feedback coding**
   (`DetNoisySearchCode.toDetBscFeedbackCode`, `NoisySearchCode.toBscFeedbackCode`): exact
   step-by-step correspondence and preservation of `decisionAt`, `stoppingTime`, `estimate`,
   `jointMeasure`, `errorProb`, `IsFiniteExpectedLength`, and `expectedLength`, plus uniform-prior
   average error and expected-query decompositions.
3. **Nontrivial witnesses**: fixed-length 1-query midpoint binary search `midpointNoisySearchTwo`
   on `Fin 2` (`avgErrorProb p = p`, `expectedQueries p = 1`) and variable-length
   `adaptiveNoisySearchTwo` (`¬ IsFixedLength`, `expectedQueries p ≤ 2`).

## Main declarations

* `InformationTheory.DetNoisySearchCode`, `InformationTheory.DetNoisySearchCode.history`,
  `InformationTheory.DetNoisySearchCode.decisionAt`,
  `InformationTheory.DetNoisySearchCode.stoppingTime`,
  `InformationTheory.DetNoisySearchCode.estimate`,
  `InformationTheory.DetNoisySearchCode.isStoppingTime_stoppingTime`,
  `InformationTheory.DetNoisySearchCode.toDetBscFeedbackCode`,
  `InformationTheory.DetNoisySearchCode.toDetBscFeedbackCode_decisionAt`,
  `InformationTheory.DetNoisySearchCode.toDetBscFeedbackCode_stoppingTime`,
  `InformationTheory.DetNoisySearchCode.toDetBscFeedbackCode_estimate`.
* `InformationTheory.NoisySearchCode`, `InformationTheory.NoisySearchCode.jointMeasure`,
  `InformationTheory.NoisySearchCode.stoppingTime`, `InformationTheory.NoisySearchCode.estimate`,
  `InformationTheory.NoisySearchCode.condErrorProb`,
  `InformationTheory.NoisySearchCode.avgErrorProb`,
  `InformationTheory.NoisySearchCode.condExpectedQueries`,
  `InformationTheory.NoisySearchCode.IsFiniteCondExpectedQueries`,
  `InformationTheory.NoisySearchCode.IsFiniteExpectedQueries`,
  `InformationTheory.NoisySearchCode.expectedQueries`,
  `InformationTheory.NoisySearchCode.IsFixedLength`,
  `InformationTheory.NoisySearchCode.toBscFeedbackCode`,
  `InformationTheory.NoisySearchCode.toBscFeedbackCode_jointMeasure`,
  `InformationTheory.NoisySearchCode.toBscFeedbackCode_stoppingTime`,
  `InformationTheory.NoisySearchCode.toBscFeedbackCode_estimate`,
  `InformationTheory.NoisySearchCode.toBscFeedbackCode_errorProb`,
  `InformationTheory.NoisySearchCode.toBscFeedbackCode_isFiniteExpectedLength_iff`,
  `InformationTheory.NoisySearchCode.toBscFeedbackCode_expectedLength`,
  `InformationTheory.NoisySearchCode.avgErrorProb_eq_sum_condErrorProb`,
  `InformationTheory.NoisySearchCode.isFiniteExpectedQueries_iff`,
  `InformationTheory.NoisySearchCode.expectedQueries_eq_sum_condExpectedQueries`.
* `InformationTheory.midpointDetNoisySearchTwo`, `InformationTheory.midpointDetBscFeedbackTwo`,
  `InformationTheory.midpointNoisySearchTwo`, `InformationTheory.midpointBscFeedbackTwo`,
  `InformationTheory.midpointNoisySearchTwo_isFixedLength`,
  `InformationTheory.midpointNoisySearchTwo_errorProb`,
  `InformationTheory.midpointNoisySearchTwo_expectedLength`,
  `InformationTheory.adaptiveDetNoisySearchTwo`, `InformationTheory.adaptiveNoisySearchTwo`,
  `InformationTheory.adaptiveNoisySearchTwo_not_isFixedLength`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### Adaptive Noisy Interval Search Codes and Reduction to BSC(p) Feedback Coding -/

section NoisySearchCodes

/-- A deterministic adaptive noisy interval search code over `n` sub-intervals
`(θ₀, θ₁), ..., (θ_{n-1}, θ_n)` using endpoint queries `j : Fin (n + 1)` and noisy binary
responses `xor (decide (j.val ≤ l.val)) (z k)`. -/
@[ext]
structure DetNoisySearchCode (n : ℕ) where
  /-- Causal search step taking the number of completed queries `k` and query-response history
  `(Fin k → Fin (n + 1) × Bool)` and returning either a terminal sub-interval estimate `Fin n`
  or the next query endpoint `Fin (n + 1)`. -/
  step : (k : ℕ) → (Fin k → Fin (n + 1) × Bool) → Fin n ⊕ Fin (n + 1)

namespace DetNoisySearchCode

variable {n : ℕ}

/-- Recursive query-response history `(j_0, Y_0), ..., (j_{k-1}, Y_{k-1})` on true interval `l`
and binary noise `z : ℕ → Bool`. -/
def history (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) :
    (k : ℕ) → Fin k → Fin (n + 1) × Bool
  | 0 => ![]
  | k + 1 =>
    let h := S.history l z k
    let j := match S.step k h with
      | Sum.inl _ => 0
      | Sum.inr j => j
    let y := xor (decide (j.val ≤ l.val)) (z k)
    Fin.snoc h (j, y)

/-- Base case of `DetNoisySearchCode.history`. -/
@[simp]
lemma history_zero (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) :
    S.history l z 0 = ![] := rfl

/-- Step recursion of `DetNoisySearchCode.history`. -/
@[simp]
lemma history_succ (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) (k : ℕ) :
    S.history l z (k + 1) =
      Fin.snoc (S.history l z k)
        (match S.step k (S.history l z k) with | Sum.inl _ => 0 | Sum.inr j => j,
          xor (decide ((match S.step k (S.history l z k) with
            | Sum.inl _ => 0
            | Sum.inr j => j).val ≤ l.val)) (z k)) := rfl

/-- Cumulative decision status after `k` queries on true interval `l` and noise `z`. -/
def decisionAt (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) : ℕ → Option (Fin n)
  | 0 => (S.step 0 ![]).elim some (fun _ ↦ none)
  | k + 1 =>
    match S.decisionAt l z k with
    | some d => some d
    | none => (S.step (k + 1) (S.history l z (k + 1))).elim some (fun _ ↦ none)

/-- Base case of `DetNoisySearchCode.decisionAt` at step `0`. -/
lemma decisionAt_zero (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) :
    S.decisionAt l z 0 = (S.step 0 ![]).elim some (fun _ ↦ none) := by rfl

/-- Step recursion of `DetNoisySearchCode.decisionAt` at step `k + 1`. -/
lemma decisionAt_succ (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) (k : ℕ) :
    S.decisionAt l z (k + 1) =
      match S.decisionAt l z k with
      | some d => some d
      | none => (S.step (k + 1) (S.history l z (k + 1))).elim some (fun _ ↦ none) := by rfl

/-- Stopping time (number of queries made before termination, or `⊤`) of a deterministic noisy
search code. -/
noncomputable def stoppingTime (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) : ℕ∞ :=
  by classical exact
    if h : ∃ k : ℕ, (S.decisionAt l z k).isSome then (Nat.find h : ℕ∞) else ⊤

/-- Output interval estimate (defaulting to `0` on non-termination) of a deterministic noisy
search code. -/
noncomputable def estimate [NeZero n] (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) :
    Fin n :=
  (S.decisionAt l z (S.stoppingTime l z).toNat).getD 0

/-- Definitional unfolding of `DetNoisySearchCode.estimate`. -/
lemma estimate_def [NeZero n] (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) :
    S.estimate l z = (S.decisionAt l z (S.stoppingTime l z).toNat).getD 0 := by rfl

private lemma decisionAt_eq_of_le (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {d : Fin n} (h1 : S.decisionAt l z k₁ = some d) :
    S.decisionAt l z k₂ = some d := by
  induction k₂ with
  | zero => obtain rfl := Nat.le_zero.mp hle; exact h1
  | succ k₂ ih =>
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hle)
    · simp only [decisionAt, ih (Nat.lt_succ_iff.mp hlt)]
    · exact h1

/-- Characterization of `{stoppingTime l z ≤ k}` via `decisionAt l z k`. -/
theorem stoppingTime_le_iff_decisionAt (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool)
    (k : ℕ) :
    S.stoppingTime l z ≤ (k : ℕ∞) ↔ (S.decisionAt l z k).isSome = true := by
  classical
  simp only [stoppingTime]
  constructor
  · intro hle
    split_ifs at hle with hex
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
      rw [S.decisionAt_eq_of_le l z (ENat.natCast_le_natCast.mp hle) hd]
      rfl
    · exact ((not_le_of_gt (ENat.natCast_lt_top k)) hle).elim
  · intro hsome
    split_ifs with hex'
    · exact ENat.natCast_le_natCast.mpr (Nat.find_le hsome)
    · exact (hex' ⟨k, hsome⟩).elim

/-- Characterization of `S.stoppingTime l z = k` as the earliest step with `decisionAt` present. -/
theorem stoppingTime_eq_iff (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool) (k : ℕ) :
    S.stoppingTime l z = (k : ℕ∞) ↔
      (S.decisionAt l z k).isSome = true ∧ ∀ j < k, (S.decisionAt l z j).isSome = false := by
  constructor
  · intro hst
    refine ⟨(S.stoppingTime_le_iff_decisionAt l z k).mp hst.le, fun j hj ↦ ?_⟩
    by_contra hne
    have hle := (S.stoppingTime_le_iff_decisionAt l z j).mpr (Bool.eq_true_of_not_eq_false hne)
    rw [hst, ENat.natCast_le_natCast] at hle
    omega
  · rintro ⟨hk, hj⟩
    refine le_antisymm ((S.stoppingTime_le_iff_decisionAt l z k).mpr hk) ?_
    cases hval : S.stoppingTime l z with
    | top => exact le_top
    | coe m' =>
      by_contra hlt
      have hm_lt : m' < k := by rw [not_le, ENat.natCast_lt_natCast] at hlt; exact hlt
      have htrue := (S.stoppingTime_le_iff_decisionAt l z m').mp hval.le
      rw [hj m' hm_lt] at htrue
      exact Bool.false_ne_true htrue

/-- Noise causality for `DetNoisySearchCode.history`: depends only on `z 0, ..., z (k - 1)`. -/
theorem history_eq_of_eq_lt (S : DetNoisySearchCode n) (l : Fin n) {z₁ z₂ : ℕ → Bool} {k : ℕ}
    (hz : ∀ i < k, z₁ i = z₂ i) :
    S.history l z₁ k = S.history l z₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun i hi ↦ hz i (Nat.lt_succ_of_lt hi)
    have hzk := hz k (Nat.lt_succ_self k)
    simp only [history_succ, hprev, hzk]

/-- Noise causality for `DetNoisySearchCode.decisionAt`: depends only on `z 0, ..., z (k - 1)`. -/
theorem decisionAt_eq_of_eq_lt (S : DetNoisySearchCode n) (l : Fin n) {z₁ z₂ : ℕ → Bool} {k : ℕ}
    (hz : ∀ i < k, z₁ i = z₂ i) :
    S.decisionAt l z₁ k = S.decisionAt l z₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun i hi ↦ hz i (Nat.lt_succ_of_lt hi)
    have hhist := S.history_eq_of_eq_lt l hz
    simp only [decisionAt, hprev, hhist]

/-- Noise causality for `DetNoisySearchCode.stoppingTime`: `{stoppingTime l z ≤ k}` depends only
on `z 0, ..., z (k - 1)`. -/
theorem stoppingTime_le_congr_of_eq_lt (S : DetNoisySearchCode n) (l : Fin n)
    {z₁ z₂ : ℕ → Bool} {k : ℕ} (hz : ∀ i < k, z₁ i = z₂ i) :
    S.stoppingTime l z₁ ≤ (k : ℕ∞) ↔ S.stoppingTime l z₂ ≤ (k : ℕ∞) := by
  rw [S.stoppingTime_le_iff_decisionAt, S.stoppingTime_le_iff_decisionAt,
    S.decisionAt_eq_of_eq_lt l hz]

/-- Canonical reduction of a deterministic noisy interval search code to a deterministic
$\mathrm{BSC}(p)$ feedback code with feedback alphabet `Fin (n + 1)` sending query `j` via
feedback and `decide (j.val ≤ l.val)` over the $\mathrm{BSC}(p)$. -/
def toDetBscFeedbackCode (S : DetNoisySearchCode n) : DetBscFeedbackCode n (Fin (n + 1)) where
  initFeedback := match S.step 0 ![] with
    | Sum.inl _ => 0
    | Sum.inr j => j
  initDecide := match S.step 0 ![] with
    | Sum.inl d => some d
    | Sum.inr _ => none
  encode k l _ w := decide ((w (Fin.last k)).val ≤ l.val)
  decideOrFeedback k y w := S.step (k + 1) (fun i ↦ (w i, y i))

private lemma toDetBscFeedbackCode_invariant (S : DetNoisySearchCode n) (l : Fin n)
    (z : ℕ → Bool) (k : ℕ) :
    (S.toDetBscFeedbackCode.decisionAt k (S.toDetBscFeedbackCode.run l z k).1 =
        S.decisionAt l z k) ∧
      (S.decisionAt l z k = none →
        (S.toDetBscFeedbackCode.run l z k).1 = (fun i ↦ (S.history l z k i).2) ∧
        Fin.init (S.toDetBscFeedbackCode.run l z k).2 = (fun i ↦ (S.history l z k i).1) ∧
        ∃ j : Fin (n + 1), S.step k (S.history l z k) = Sum.inr j ∧
          (S.toDetBscFeedbackCode.run l z k).2 (Fin.last k) = j) := by
  let C := S.toDetBscFeedbackCode
  induction k with
  | zero =>
    rw [DetBscFeedbackCode.decisionAt_zero]
    cases h0 : S.step 0 ![] with
    | inl d => simp [toDetBscFeedbackCode, decisionAt, h0]
    | inr j =>
      refine ⟨by simp [toDetBscFeedbackCode, decisionAt, h0], fun _ ↦ ?_⟩
      refine ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i, j, ?_, ?_⟩
      · simpa [history_zero] using h0
      · simp [toDetBscFeedbackCode, h0]
  | succ k ih =>
    rcases ih with ⟨ih_dec, ih_none⟩
    cases hprev : S.decisionAt l z k with
    | some d =>
      have hC_prev : C.decisionAt k (C.run l z k).1 = some d := ih_dec.trans hprev
      refine ⟨?_, fun hcontra ↦ by simp [decisionAt, hprev] at hcontra⟩
      change C.decisionAt (k + 1) (C.run l z (k + 1)).1 = S.decisionAt l z (k + 1)
      rw [DetBscFeedbackCode.decisionAt_succ]
      simp only [DetBscFeedbackCode.run_succ, Fin.init_snoc, hC_prev, Option.elim_some,
        decisionAt, hprev]
    | none =>
      rcases ih_none hprev with ⟨hy_eq, hw_init, j, hj_step, hj_last⟩
      have hC_prev : C.decisionAt k (C.run l z k).1 = none := ih_dec.trans hprev
      have h_inp : C.channelInput l z k = decide (j.val ≤ l.val) := by
        rw [DetBscFeedbackCode.channelInput_def]
        change decide (((S.toDetBscFeedbackCode.run l z k).2 (Fin.last k)).val ≤ l.val) = _
        rw [hj_last]
      have hy_succ : (C.run l z (k + 1)).1 = fun i ↦ (S.history l z (k + 1) i).2 := by
        funext i
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simp only [DetBscFeedbackCode.run_succ, Fin.snoc_last, h_inp, history_succ, hj_step]
        · have hy_r := congrFun hy_eq r
          simpa [DetBscFeedbackCode.run_succ, Fin.snoc_castSucc, history_succ] using hy_r
      have hw_prev_eq : (C.run l z k).2 = fun i ↦ (S.history l z (k + 1) i).1 := by
        funext i
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · simp only [history_succ, Fin.snoc_last, hj_step]; exact hj_last
        · have hw_r := congrFun hw_init r
          simpa [Fin.init, history_succ, Fin.snoc_castSucc] using hw_r
      have h_decFb :
          C.decideOrFeedback k (C.run l z (k + 1)).1 (C.run l z k).2 =
            S.step (k + 1) (S.history l z (k + 1)) := by
        change S.step (k + 1) (fun i ↦ ((C.run l z k).2 i, (C.run l z (k + 1)).1 i)) = _
        congr 1; funext i
        exact Prod.ext (congrFun hw_prev_eq i) (congrFun hy_succ i)
      have hdec_succ : C.decisionAt (k + 1) (C.run l z (k + 1)).1 =
          S.decisionAt l z (k + 1) := by
        rw [DetBscFeedbackCode.decisionAt_succ]
        simp only [DetBscFeedbackCode.run_succ, Fin.init_snoc, hC_prev]
        rw [← C.run_snd_eq_feedbackFromOutputs l z k]
        have hstep_eq :
            ((C.decideOrFeedback k
                (Fin.snoc (C.run l z k).1 (xor (C.channelInput l z k) (z k)))
                (C.run l z k).2).elim some (fun _ ↦ none)) =
              (S.step (k + 1) (S.history l z (k + 1))).elim some (fun _ ↦ none) := by
          change ((C.decideOrFeedback k (C.run l z (k + 1)).1 (C.run l z k).2).elim
              some (fun _ ↦ none)) = _
          rw [h_decFb]
        rw [hstep_eq]
        simp only [Option.elim_none, decisionAt, hprev]
      refine ⟨hdec_succ, fun hnext_none ↦ ?_⟩
      simp only [decisionAt, hprev] at hnext_none
      cases hstep1 : S.step (k + 1) (S.history l z (k + 1)) with
      | inl d => rw [hstep1] at hnext_none; simp at hnext_none
      | inr j' =>
        refine ⟨hy_succ, ?_, j', rfl, ?_⟩
        · have hinit_eq : Fin.init (C.run l z (k + 1)).2 = (C.run l z k).2 := by
            simp [DetBscFeedbackCode.run_succ, Fin.init_snoc]
          rw [hinit_eq, hw_prev_eq]
        · have hlast_eq : (C.run l z (k + 1)).2 (Fin.last (k + 1)) =
              (C.decideOrFeedback k (C.run l z (k + 1)).1 (C.run l z k).2).elim
                (fun _ ↦ C.initFeedback) id := by
            simp [DetBscFeedbackCode.run_succ, Fin.snoc_last]
          rw [hlast_eq, h_decFb, hstep1]
          rfl

/-- Exact preservation of `decisionAt` under `DetNoisySearchCode.toDetBscFeedbackCode`. -/
theorem toDetBscFeedbackCode_decisionAt (S : DetNoisySearchCode n) (l : Fin n) (z : ℕ → Bool)
    (k : ℕ) :
    S.toDetBscFeedbackCode.decisionAt k (S.toDetBscFeedbackCode.run l z k).1 =
      S.decisionAt l z k :=
  (S.toDetBscFeedbackCode_invariant l z k).1

/-- Exact preservation of `stoppingTime` under `DetNoisySearchCode.toDetBscFeedbackCode`. -/
theorem toDetBscFeedbackCode_stoppingTime (S : DetNoisySearchCode n) (l : Fin n)
    (z : ℕ → Bool) :
    S.toDetBscFeedbackCode.stoppingTime l z = S.stoppingTime l z := by
  have hiff : ∀ k : ℕ,
      S.toDetBscFeedbackCode.stoppingTime l z ≤ (k : ℕ∞) ↔
        S.stoppingTime l z ≤ (k : ℕ∞) := fun k ↦ by
    rw [DetBscFeedbackCode.stoppingTime_le_iff_decisionAt, stoppingTime_le_iff_decisionAt,
      S.toDetBscFeedbackCode_decisionAt]
  cases h1 : S.toDetBscFeedbackCode.stoppingTime l z with
  | top =>
    cases h2 : S.stoppingTime l z with
    | top => rfl
    | coe k =>
      have hle := (hiff k).mpr h2.le
      rw [h1] at hle
      exact absurd hle (not_le_of_gt (ENat.natCast_lt_top k))
  | coe k₁ =>
    cases h2 : S.stoppingTime l z with
    | top =>
      have hle := (hiff k₁).mp h1.le
      rw [h2] at hle
      exact absurd hle (not_le_of_gt (ENat.natCast_lt_top k₁))
    | coe k₂ =>
      have h12 : k₁ ≤ k₂ := ENat.natCast_le_natCast.mp (by rw [← h1, hiff k₂, h2])
      have h21 : k₂ ≤ k₁ := ENat.natCast_le_natCast.mp (by rw [← h2, ← hiff k₁, h1])
      exact congrArg Nat.cast (le_antisymm h12 h21)

/-- Exact preservation of `estimate` under `DetNoisySearchCode.toDetBscFeedbackCode`. -/
theorem toDetBscFeedbackCode_estimate [NeZero n] (S : DetNoisySearchCode n) (l : Fin n)
    (z : ℕ → Bool) :
    S.toDetBscFeedbackCode.estimate l z = S.estimate l z := by
  have hst := S.toDetBscFeedbackCode_stoppingTime l z
  have hnat : (S.toDetBscFeedbackCode.stoppingTime l z).toNat = (S.stoppingTime l z).toNat :=
    congrArg ENat.toNat hst
  rw [DetBscFeedbackCode.estimate_def,
    S.toDetBscFeedbackCode.decisionAt_run_getD_congr l z hnat,
    S.toDetBscFeedbackCode_decisionAt, estimate]

/-- `DetNoisySearchCode.stoppingTime l` is a stopping time wrt `strictPrefixFiltration` on
`ℕ → Bool`. -/
theorem isStoppingTime_stoppingTime (S : DetNoisySearchCode n) (l : Fin n) :
    IsStoppingTime
      (ProbabilityTheory.strictPrefixFiltration (fun k (z : ℕ → Bool) ↦ z k) measurable_pi_apply)
      (S.stoppingTime l) := by
  have heq : S.stoppingTime l = S.toDetBscFeedbackCode.stoppingTime l := by
    funext z; exact (S.toDetBscFeedbackCode_stoppingTime l z).symm
  rw [heq]
  exact S.toDetBscFeedbackCode.isStoppingTime_stoppingTime l

/-- Measurability of `DetNoisySearchCode.stoppingTime l` on `ℕ → Bool`. -/
theorem measurable_stoppingTime (S : DetNoisySearchCode n) (l : Fin n) :
    Measurable (S.stoppingTime l) := by
  have heq : S.stoppingTime l = S.toDetBscFeedbackCode.stoppingTime l := by
    funext z; exact (S.toDetBscFeedbackCode_stoppingTime l z).symm
  rw [heq]
  exact S.toDetBscFeedbackCode.measurable_stoppingTime l

end DetNoisySearchCode

/-- A randomized adaptive noisy interval search code, mixing deterministic search protocols over
a probability space `(Ω₀, μ₀)`. -/
structure NoisySearchCode (n : ℕ) where
  /-- Underlying probability space of algorithm randomness. -/
  Ω₀ : Type*
  /-- Measurable space structure on `Ω₀`. -/
  [mΩ₀ : MeasurableSpace Ω₀]
  /-- Probability measure on `Ω₀`. -/
  μ₀ : Measure Ω₀
  /-- Proof that `μ₀` is a probability measure. -/
  [hμ₀ : IsProbabilityMeasure μ₀]
  /-- Measurable family of deterministic noisy search strategies indexed by `ω₀ : Ω₀`. -/
  search : Ω₀ → DetNoisySearchCode n
  /-- Measurability of the step function in `ω₀` for every fixed step `k` and history `h`. -/
  measurable_step : ∀ (k : ℕ) (h : Fin k → Fin (n + 1) × Bool),
    Measurable fun ω₀ ↦ (search ω₀).step k h

namespace NoisySearchCode

section Instances

variable {n : ℕ}

/-- `MeasurableSpace` instance on `S.Ω₀`. -/
instance instMeasurableSpaceOmega (S : NoisySearchCode n) : MeasurableSpace S.Ω₀ := S.mΩ₀

/-- `IsProbabilityMeasure` instance on `S.μ₀`. -/
instance instIsProbabilityMeasureMu (S : NoisySearchCode n) : IsProbabilityMeasure S.μ₀ := S.hμ₀

end Instances

variable {n : ℕ}

/-- Stopping time (number of queries made) of `S : NoisySearchCode n` on coin `ω₀`, true
interval `l`, and noise `z`. -/
noncomputable def stoppingTime (S : NoisySearchCode n) (ω₀ : S.Ω₀) (l : Fin n)
    (z : ℕ → Bool) : ℕ∞ :=
  (S.search ω₀).stoppingTime l z

/-- Estimated sub-interval of `S : NoisySearchCode n` on coin `ω₀`, true interval `l`, and
noise `z`. -/
noncomputable def estimate [NeZero n] (S : NoisySearchCode n) (ω₀ : S.Ω₀) (l : Fin n)
    (z : ℕ → Bool) : Fin n :=
  (S.search ω₀).estimate l z

/-- Joint probability space over uniform target `Fin n`, algorithm randomness `S.μ₀`, and
i.i.d. $\mathrm{BSC}(p)$ noise `bscNoiseMeasure p`. -/
noncomputable def jointMeasure [NeZero n] (S : NoisySearchCode n) (p : unitInterval) :
    Measure (Fin n × S.Ω₀ × (ℕ → Bool)) :=
  (PMF.uniformFintype (Fin n)).toMeasure.prod (S.μ₀.prod (bscNoiseMeasure p))

/-- `NoisySearchCode.jointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureJointMeasure [NeZero n] (S : NoisySearchCode n)
    (p : unitInterval) : IsProbabilityMeasure (S.jointMeasure p) := by
  rw [jointMeasure]
  infer_instance

/-- Conditional error probability given true interval `l : Fin n` under crossover probability
`p`. -/
noncomputable def condErrorProb [NeZero n] (S : NoisySearchCode n) (p : unitInterval)
    (l : Fin n) : ℝ :=
  (S.μ₀.prod (bscNoiseMeasure p)).real {q : S.Ω₀ × (ℕ → Bool) | S.estimate q.1 l q.2 ≠ l}

/-- Average error probability under uniform prior on `Fin n` and crossover probability `p`. -/
noncomputable def avgErrorProb [NeZero n] (S : NoisySearchCode n) (p : unitInterval) : ℝ :=
  (S.jointMeasure p).real {x : Fin n × S.Ω₀ × (ℕ → Bool) | S.estimate x.2.1 x.1 x.2.2 ≠ x.1}

/-- Conditional expected number of queries given true interval `l : Fin n` under crossover
probability `p`. -/
noncomputable def condExpectedQueries (S : NoisySearchCode n) (p : unitInterval)
    (l : Fin n) : ℝ :=
  (∫⁻ q : S.Ω₀ × (ℕ → Bool), (S.stoppingTime q.1 l q.2 : ℝ≥0∞)
    ∂(S.μ₀.prod (bscNoiseMeasure p))).toReal

/-- Predicate asserting finiteness of conditional expected queries for true interval `l`. -/
def IsFiniteCondExpectedQueries (S : NoisySearchCode n) (p : unitInterval) (l : Fin n) : Prop :=
  ∫⁻ q : S.Ω₀ × (ℕ → Bool), (S.stoppingTime q.1 l q.2 : ℝ≥0∞)
    ∂(S.μ₀.prod (bscNoiseMeasure p)) ≠ ⊤

/-- Predicate asserting finiteness of average expected queries under `S.jointMeasure p`. -/
def IsFiniteExpectedQueries [NeZero n] (S : NoisySearchCode n) (p : unitInterval) : Prop :=
  ∫⁻ x : Fin n × S.Ω₀ × (ℕ → Bool), (S.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞)
    ∂(S.jointMeasure p) ≠ ⊤

/-- Average expected number of queries under uniform prior on `Fin n` and crossover probability
`p`. -/
noncomputable def expectedQueries [NeZero n] (S : NoisySearchCode n) (p : unitInterval) : ℝ :=
  (∫⁻ x : Fin n × S.Ω₀ × (ℕ → Bool), (S.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞)
    ∂(S.jointMeasure p)).toReal

/-- A noisy search code is fixed-length if its stopping time is independent of the true interval
and noise sequence for every seed `ω₀`. -/
def IsFixedLength (S : NoisySearchCode n) : Prop :=
  ∀ ω₀ (l₁ l₂ : Fin n) z₁ z₂, S.stoppingTime ω₀ l₁ z₁ = S.stoppingTime ω₀ l₂ z₂

/-- Canonical reduction of a randomized noisy interval search code to a randomized
$\mathrm{BSC}(p)$ feedback code with feedback alphabet `Fin (n + 1)`. -/
def toBscFeedbackCode (S : NoisySearchCode n) : BscFeedbackCode n where
  Ω₀ := S.Ω₀
  mΩ₀ := S.mΩ₀
  μ₀ := S.μ₀
  hμ₀ := S.hμ₀
  W := Fin (n + 1)
  scheme := fun ω₀ ↦ (S.search ω₀).toDetBscFeedbackCode
  measurable_initDecide := by
    have heq : (fun ω₀ ↦ ((S.search ω₀).toDetBscFeedbackCode).initDecide) =
        (Sum.elim some (fun _ ↦ none)) ∘ fun ω₀ ↦ (S.search ω₀).step 0 ![] := by
      funext ω₀
      cases h : (S.search ω₀).step 0 ![] with
      | inl d => simp [DetNoisySearchCode.toDetBscFeedbackCode, h]
      | inr j => simp [DetNoisySearchCode.toDetBscFeedbackCode, h]
    rw [heq]
    exact (Option.measurable_some.sumElim measurable_const).comp (S.measurable_step 0 ![])
  measurable_initFeedback := by
    have heq : (fun ω₀ ↦ ((S.search ω₀).toDetBscFeedbackCode).initFeedback) =
        (Sum.elim (fun _ ↦ (0 : Fin (n + 1))) id) ∘
          fun ω₀ ↦ (S.search ω₀).step 0 ![] := by
      funext ω₀
      cases h : (S.search ω₀).step 0 ![] with
      | inl d => simp [DetNoisySearchCode.toDetBscFeedbackCode, h]
      | inr j => simp [DetNoisySearchCode.toDetBscFeedbackCode, h]
    rw [heq]
    exact (measurable_const.sumElim measurable_id).comp (S.measurable_step 0 ![])
  measurable_encode := fun _ _ _ _ ↦ measurable_const
  measurable_decideOrFeedback := fun k y w ↦ S.measurable_step (k + 1) (fun i ↦ (w i, y i))

/-- `S.toBscFeedbackCode.jointMeasure p` is identical to `S.jointMeasure p`. -/
@[simp]
theorem toBscFeedbackCode_jointMeasure [NeZero n] (S : NoisySearchCode n) (p : unitInterval) :
    S.toBscFeedbackCode.jointMeasure p = S.jointMeasure p := by
  rw [BscFeedbackCode.jointMeasure_def, jointMeasure]
  rfl

/-- Exact preservation of `stoppingTime` under `NoisySearchCode.toBscFeedbackCode`. -/
@[simp]
theorem toBscFeedbackCode_stoppingTime (S : NoisySearchCode n)
    (x : Fin n × S.Ω₀ × (ℕ → Bool)) :
    S.toBscFeedbackCode.stoppingTime x = S.stoppingTime x.2.1 x.1 x.2.2 := by
  have h := BscFeedbackCode.stoppingTime_def S.toBscFeedbackCode x
  rw [h]
  exact (S.search x.2.1).toDetBscFeedbackCode_stoppingTime x.1 x.2.2

/-- Exact preservation of `estimate` under `NoisySearchCode.toBscFeedbackCode`. -/
@[simp]
theorem toBscFeedbackCode_estimate [NeZero n] (S : NoisySearchCode n)
    (x : Fin n × S.Ω₀ × (ℕ → Bool)) :
    S.toBscFeedbackCode.estimate x = S.estimate x.2.1 x.1 x.2.2 := by
  have h := BscFeedbackCode.estimate_def S.toBscFeedbackCode x
  rw [h]
  exact (S.search x.2.1).toDetBscFeedbackCode_estimate x.1 x.2.2

/-- Exact preservation of `errorProb` under `NoisySearchCode.toBscFeedbackCode`. -/
theorem toBscFeedbackCode_errorProb [NeZero n] (S : NoisySearchCode n) (p : unitInterval) :
    S.toBscFeedbackCode.errorProb p = S.avgErrorProb p := by
  rw [BscFeedbackCode.errorProb_def, avgErrorProb, toBscFeedbackCode_jointMeasure]
  congr 1
  ext (x : Fin n × S.Ω₀ × (ℕ → Bool))
  change (S.toBscFeedbackCode.estimate x ≠ x.1) ↔ (S.estimate x.2.1 x.1 x.2.2 ≠ x.1)
  rw [S.toBscFeedbackCode_estimate x]

/-- Exact preservation of `IsFiniteExpectedLength` under `NoisySearchCode.toBscFeedbackCode`. -/
theorem toBscFeedbackCode_isFiniteExpectedLength_iff [NeZero n] (S : NoisySearchCode n)
    (p : unitInterval) :
    S.toBscFeedbackCode.IsFiniteExpectedLength p ↔ S.IsFiniteExpectedQueries p := by
  rw [BscFeedbackCode.isFiniteExpectedLength_def, IsFiniteExpectedQueries,
    toBscFeedbackCode_jointMeasure]
  have heq : (fun x : Fin n × S.Ω₀ × (ℕ → Bool) ↦ (S.toBscFeedbackCode.stoppingTime x : ℝ≥0∞)) =
      fun x ↦ (S.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞) := by
    funext x
    exact congrArg (fun t : ℕ∞ ↦ (t : ℝ≥0∞)) (S.toBscFeedbackCode_stoppingTime x)
  change (∫⁻ x : Fin n × S.Ω₀ × (ℕ → Bool),
      (S.toBscFeedbackCode.stoppingTime x : ℝ≥0∞) ∂(S.jointMeasure p) ≠ ⊤) ↔ _
  rw [heq]

/-- Exact preservation of `expectedLength` under `NoisySearchCode.toBscFeedbackCode`. -/
theorem toBscFeedbackCode_expectedLength [NeZero n] (S : NoisySearchCode n) (p : unitInterval) :
    S.toBscFeedbackCode.expectedLength p = S.expectedQueries p := by
  rw [BscFeedbackCode.expectedLength_def, expectedQueries, toBscFeedbackCode_jointMeasure]
  congr 1
  refine lintegral_congr fun (x : Fin n × S.Ω₀ × (ℕ → Bool)) ↦ ?_
  exact congrArg (fun t : ℕ∞ ↦ (t : ℝ≥0∞)) (S.toBscFeedbackCode_stoppingTime x)

/-- Measurability of `S.stoppingTime · l ·` on `S.Ω₀ × (ℕ → Bool)`. -/
theorem measurable_stoppingTime_pair (S : NoisySearchCode n) (l : Fin n) :
    Measurable (fun q : S.Ω₀ × (ℕ → Bool) ↦ S.stoppingTime q.1 l q.2) := by
  have heq : (fun q : S.Ω₀ × (ℕ → Bool) ↦ S.stoppingTime q.1 l q.2) =
      fun q ↦ (S.toBscFeedbackCode.scheme q.1).stoppingTime l q.2 := by
    funext q
    change S.stoppingTime q.1 l q.2 = S.toBscFeedbackCode.stoppingTime (l, q)
    exact (S.toBscFeedbackCode_stoppingTime (l, q)).symm
  rw [heq]
  exact S.toBscFeedbackCode.measurable_stoppingTime_pair l

/-- Measurability of `S.estimate · l ·` on `S.Ω₀ × (ℕ → Bool)`. -/
theorem measurable_estimate_pair [NeZero n] (S : NoisySearchCode n) (l : Fin n) :
    Measurable (fun q : S.Ω₀ × (ℕ → Bool) ↦ S.estimate q.1 l q.2) := by
  have heq : (fun q : S.Ω₀ × (ℕ → Bool) ↦ S.estimate q.1 l q.2) =
      fun q ↦ (S.toBscFeedbackCode.scheme q.1).estimate l q.2 := by
    funext q
    change S.estimate q.1 l q.2 = S.toBscFeedbackCode.estimate (l, q)
    exact (S.toBscFeedbackCode_estimate (l, q)).symm
  rw [heq]
  exact S.toBscFeedbackCode.measurable_estimate_pair l

/-- Average error probability equals the uniform average of conditional error probabilities
`condErrorProb`. -/
theorem avgErrorProb_eq_sum_condErrorProb [NeZero n] (S : NoisySearchCode n)
    (p : unitInterval) :
    S.avgErrorProb p = (n : ℝ)⁻¹ * ∑ l : Fin n, S.condErrorProb p l := by
  let μ : Measure (S.Ω₀ × (ℕ → Bool)) := S.μ₀.prod (bscNoiseMeasure p)
  let E : Set (Fin n × S.Ω₀ × (ℕ → Bool)) := {x | S.estimate x.2.1 x.1 x.2.2 ≠ x.1}
  have hE : MeasurableSet E := by
    have hEq : E = {x : Fin n × S.toBscFeedbackCode.Ω₀ × (ℕ → Bool) |
        S.toBscFeedbackCode.estimate x ≠ x.1} := by
      ext (x : Fin n × S.Ω₀ × (ℕ → Bool))
      change (S.estimate x.2.1 x.1 x.2.2 ≠ x.1) ↔ (S.toBscFeedbackCode.estimate x ≠ x.1)
      rw [S.toBscFeedbackCode_estimate x]
    rw [hEq]
    exact S.toBscFeedbackCode.measurableSet_error
  have hprod := Measure.prod_apply (μ := (PMF.uniformFintype (Fin n)).toMeasure) (ν := μ) hE
  have htsum : (∫⁻ l : Fin n, μ (Prod.mk l ⁻¹' E)
      ∂(PMF.uniformFintype (Fin n)).toMeasure) =
      ∑ l : Fin n, ((n : ℝ≥0∞)⁻¹ * μ (Prod.mk l ⁻¹' E)) := by
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton l),
      PMF.uniformFintype_apply, Fintype.card_fin, mul_comm]
  rw [avgErrorProb, measureReal_def, jointMeasure, hprod, htsum, ← Finset.mul_sum,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun l _ ↦ measure_ne_top μ _)]
  rfl

private lemma lintegral_jointMeasure_stoppingTime [NeZero n] (S : NoisySearchCode n)
    (p : unitInterval) :
    ∫⁻ x : Fin n × S.Ω₀ × (ℕ → Bool), (S.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞)
        ∂(S.jointMeasure p) =
      (n : ℝ≥0∞)⁻¹ * ∑ l : Fin n,
        ∫⁻ q : S.Ω₀ × (ℕ → Bool), (S.stoppingTime q.1 l q.2 : ℝ≥0∞)
          ∂(S.μ₀.prod (bscNoiseMeasure p)) := by
  let f : Fin n × S.Ω₀ × (ℕ → Bool) → ℝ≥0∞ :=
    fun x ↦ (S.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞)
  have hf_base : Measurable fun x : Fin n × S.Ω₀ × (ℕ → Bool) ↦ S.stoppingTime x.2.1 x.1 x.2.2 := by
    have heq : (fun x : Fin n × S.Ω₀ × (ℕ → Bool) ↦ S.stoppingTime x.2.1 x.1 x.2.2) =
        S.toBscFeedbackCode.stoppingTime := by
      funext x; exact (S.toBscFeedbackCode_stoppingTime x).symm
    rw [heq]
    exact S.toBscFeedbackCode.measurable_stoppingTime
  have hf : Measurable f := (measurable_of_countable _).comp hf_base
  rw [jointMeasure, lintegral_prod f hf.aemeasurable, lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton l),
    PMF.uniformFintype_apply, Fintype.card_fin, mul_comm]

/-- Characterization of `IsFiniteExpectedQueries` in terms of per-message
`IsFiniteCondExpectedQueries`. -/
theorem isFiniteExpectedQueries_iff [NeZero n] (S : NoisySearchCode n) (p : unitInterval) :
    S.IsFiniteExpectedQueries p ↔ ∀ l : Fin n, S.IsFiniteCondExpectedQueries p l := by
  rw [IsFiniteExpectedQueries, lintegral_jointMeasure_stoppingTime]
  simp only [IsFiniteCondExpectedQueries]
  have hinv_ne : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  have hinv_top : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [NeZero.ne n]
  have hmul_iff :
      ((n : ℝ≥0∞)⁻¹ * ∑ l : Fin n,
        ∫⁻ q : S.Ω₀ × (ℕ → Bool), (S.stoppingTime q.1 l q.2 : ℝ≥0∞)
          ∂(S.μ₀.prod (bscNoiseMeasure p))) ≠ ⊤ ↔
      (∑ l : Fin n,
        ∫⁻ q : S.Ω₀ × (ℕ → Bool), (S.stoppingTime q.1 l q.2 : ℝ≥0∞)
          ∂(S.μ₀.prod (bscNoiseMeasure p))) ≠ ⊤ :=
    ⟨fun h htop ↦ h (by rw [htop, ENNReal.mul_top hinv_ne]), fun h ↦ ENNReal.mul_ne_top hinv_top h⟩
  refine hmul_iff.trans ?_
  simp only [← lt_top_iff_ne_top, ENNReal.sum_lt_top, Finset.mem_univ, forall_true_left]

/-- Average expected queries equals the uniform average of conditional expected queries when
expected queries are finite. -/
theorem expectedQueries_eq_sum_condExpectedQueries [NeZero n] (S : NoisySearchCode n)
    (p : unitInterval) (hfin : S.IsFiniteExpectedQueries p) :
    S.expectedQueries p = (n : ℝ)⁻¹ * ∑ l : Fin n, S.condExpectedQueries p l := by
  have hfin_all := (S.isFiniteExpectedQueries_iff p).mp hfin
  rw [expectedQueries, lintegral_jointMeasure_stoppingTime, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum (fun l _ ↦ hfin_all l)]
  rfl

end NoisySearchCode

end NoisySearchCodes

/-! ### Nontrivial Concrete Witnesses -/

section Witnesses

/-- Deterministic 1-query midpoint binary search on `Fin 2`: queries `j = 1 : Fin 3` and
outputs `1` if the noisy response is `true` and `0` otherwise. -/
def midpointDetNoisySearchTwo : DetNoisySearchCode 2 where
  step
    | 0, _ => Sum.inr 1
    | _ + 1, h => Sum.inl (if (h 0).2 then 1 else 0)

/-- Deterministic $\mathrm{BSC}(p)$ feedback code induced by `midpointDetNoisySearchTwo`. -/
def midpointDetBscFeedbackTwo : DetBscFeedbackCode 2 (Fin 3) :=
  midpointDetNoisySearchTwo.toDetBscFeedbackCode

/-- Randomized (point-mass seed) 1-query midpoint binary search on `Fin 2`. -/
noncomputable def midpointNoisySearchTwo : NoisySearchCode 2 where
  Ω₀ := Unit
  μ₀ := Measure.dirac ()
  search := fun _ ↦ midpointDetNoisySearchTwo
  measurable_step := fun _ _ ↦ measurable_const

/-- Randomized $\mathrm{BSC}(p)$ feedback code induced by `midpointNoisySearchTwo`. -/
noncomputable def midpointBscFeedbackTwo : BscFeedbackCode 2 :=
  midpointNoisySearchTwo.toBscFeedbackCode

/-- `midpointDetNoisySearchTwo` always stops in exactly `1` query. -/
@[simp]
theorem midpointDetNoisySearchTwo_stoppingTime (l : Fin 2) (z : ℕ → Bool) :
    midpointDetNoisySearchTwo.stoppingTime l z = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, DetNoisySearchCode.stoppingTime_eq_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp [DetNoisySearchCode.decisionAt, midpointDetNoisySearchTwo]
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl

/-- Exact estimate formula for `midpointDetNoisySearchTwo`. -/
theorem midpointDetNoisySearchTwo_estimate (l : Fin 2) (z : ℕ → Bool) :
    midpointDetNoisySearchTwo.estimate l z =
      if xor (decide (1 ≤ l.val)) (z 0) then 1 else 0 := by
  have hst : (midpointDetNoisySearchTwo.stoppingTime l z).toNat = 1 := by simp
  rw [DetNoisySearchCode.estimate, hst]
  simp [DetNoisySearchCode.decisionAt, midpointDetNoisySearchTwo]

/-- `midpointNoisySearchTwo` is fixed-length with constant `1` query. -/
theorem midpointNoisySearchTwo_isFixedLength :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧ midpointNoisySearchTwo.IsFixedLength := by
  refine ⟨inferInstance, inferInstance, fun _ l₁ l₂ z₁ z₂ ↦ ?_⟩
  simp [NoisySearchCode.stoppingTime, midpointNoisySearchTwo]

/-- Exact error probability `p` for `midpointNoisySearchTwo` and `midpointBscFeedbackTwo`. -/
theorem midpointNoisySearchTwo_errorProb (p : unitInterval) :
    midpointNoisySearchTwo.avgErrorProb p = (p : ℝ) ∧
      midpointBscFeedbackTwo.errorProb p = (p : ℝ) := by
  have hcond : ∀ l : Fin 2, midpointNoisySearchTwo.condErrorProb p l = (p : ℝ) := by
    intro l
    have hiff : ∀ (l' : Fin 2) (b : Bool),
        ((if xor (decide (1 ≤ l'.val)) b then (1 : Fin 2) else 0) ≠ l') ↔ b = true := by
      intro l' b; fin_cases l' <;> cases b <;> simp
    have hset :
        {q : midpointNoisySearchTwo.Ω₀ × (ℕ → Bool) |
            midpointNoisySearchTwo.estimate q.1 l q.2 ≠ l} =
          Set.univ ×ˢ {z : ℕ → Bool | z 0 = true} := by
      ext ⟨ω₀, z⟩
      rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_ofPred_eq]
      simp only [NoisySearchCode.estimate, midpointNoisySearchTwo,
        midpointDetNoisySearchTwo_estimate, hiff l (z 0)]
      exact ⟨fun h ↦ ⟨Set.mem_univ ω₀, h⟩, fun h ↦ h.2⟩
    rw [NoisySearchCode.condErrorProb, hset, measureReal_def, Measure.prod_prod,
      measure_univ, one_mul, ← measureReal_def, bscNoiseMeasure_eval_real_singleton_true]
  have havg : midpointNoisySearchTwo.avgErrorProb p = (p : ℝ) := by
    rw [midpointNoisySearchTwo.avgErrorProb_eq_sum_condErrorProb, Fin.sum_univ_two, hcond 0,
      hcond 1]
    ring
  refine ⟨havg, ?_⟩
  rw [midpointBscFeedbackTwo, midpointNoisySearchTwo.toBscFeedbackCode_errorProb, havg]

/-- Exact expected length `1` for `midpointNoisySearchTwo` and `midpointBscFeedbackTwo`. -/
theorem midpointNoisySearchTwo_expectedLength (p : unitInterval) :
    midpointNoisySearchTwo.IsFiniteExpectedQueries p ∧
      midpointNoisySearchTwo.expectedQueries p = 1 ∧
      midpointBscFeedbackTwo.IsFiniteExpectedLength p ∧
      midpointBscFeedbackTwo.expectedLength p = 1 := by
  have hconst : ∀ x : Fin 2 × midpointNoisySearchTwo.Ω₀ × (ℕ → Bool),
      (midpointNoisySearchTwo.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞) = 1 := by
    intro x
    simp [NoisySearchCode.stoppingTime, midpointNoisySearchTwo]
  have hlint :
      ∫⁻ x, (midpointNoisySearchTwo.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞)
        ∂(midpointNoisySearchTwo.jointMeasure p) = 1 := by
    rw [lintegral_congr hconst, lintegral_one, measure_univ]
  have hfin : midpointNoisySearchTwo.IsFiniteExpectedQueries p := by
    rw [NoisySearchCode.IsFiniteExpectedQueries, hlint]
    exact ENNReal.one_ne_top
  have hexp : midpointNoisySearchTwo.expectedQueries p = 1 := by
    rw [NoisySearchCode.expectedQueries, hlint, ENNReal.toReal_one]
  refine ⟨hfin, hexp, ?_, ?_⟩
  · exact (midpointNoisySearchTwo.toBscFeedbackCode_isFiniteExpectedLength_iff p).mpr hfin
  · rw [midpointBscFeedbackTwo, midpointNoisySearchTwo.toBscFeedbackCode_expectedLength, hexp]

/-- Deterministic variable-length adaptive search code on `Fin 2`: stops after `1` query if
the first response is `true`, and otherwise performs a second query before stopping at step `2`. -/
def adaptiveDetNoisySearchTwo : DetNoisySearchCode 2 where
  step
    | 0, _ => Sum.inr 1
    | 1, h => if (h 0).2 then Sum.inl 1 else Sum.inr 1
    | _ + 2, h => Sum.inl (if (h 1).2 then 1 else 0)

/-- Randomized variable-length search code on `Fin 2` with coin-flip space `Bool` and fair
Bernoulli randomness, violating `IsFixedLength` and bounding expected queries by `2`. -/
noncomputable def adaptiveNoisySearchTwo : NoisySearchCode 2 where
  Ω₀ := Bool
  μ₀ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  search := fun _ ↦ adaptiveDetNoisySearchTwo
  measurable_step := fun _ _ ↦ measurable_const

/-- `adaptiveNoisySearchTwo` is NOT fixed-length and has finite expected queries `≤ 2`. -/
theorem adaptiveNoisySearchTwo_not_isFixedLength (p : unitInterval) :
    ¬ adaptiveNoisySearchTwo.IsFixedLength ∧
      adaptiveNoisySearchTwo.IsFiniteExpectedQueries p ∧
      adaptiveNoisySearchTwo.expectedQueries p ≤ 2 := by
  have hstop1 : adaptiveNoisySearchTwo.stoppingTime true 1 (fun _ ↦ false) = 1 := by
    change adaptiveDetNoisySearchTwo.stoppingTime 1 (fun _ ↦ false) = ((1 : ℕ) : ℕ∞)
    rw [DetNoisySearchCode.stoppingTime_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp [DetNoisySearchCode.decisionAt, adaptiveDetNoisySearchTwo]
    · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl
  have hstop2 : adaptiveNoisySearchTwo.stoppingTime true 0 (fun _ ↦ false) = 2 := by
    change adaptiveDetNoisySearchTwo.stoppingTime 0 (fun _ ↦ false) = ((2 : ℕ) : ℕ∞)
    rw [DetNoisySearchCode.stoppingTime_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp [DetNoisySearchCode.decisionAt, adaptiveDetNoisySearchTwo]
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rfl
      · simp [DetNoisySearchCode.decisionAt, adaptiveDetNoisySearchTwo]
  have hnot_fixed : ¬ adaptiveNoisySearchTwo.IsFixedLength := by
    intro hfix
    have heq := hfix true 1 0 (fun _ ↦ false) (fun _ ↦ false)
    rw [hstop1, hstop2] at heq
    exact (by decide : (1 : ℕ∞) ≠ 2) heq
  have hle2 : ∀ (b : Bool) (l : Fin 2) (z : ℕ → Bool),
      (adaptiveNoisySearchTwo.stoppingTime b l z : ℝ≥0∞) ≤ 2 := by
    intro b l z
    have h2 : (adaptiveDetNoisySearchTwo.decisionAt l z 2).isSome = true := by
      simp only [DetNoisySearchCode.decisionAt, adaptiveDetNoisySearchTwo]
      split_ifs <;> simp
    have hle : adaptiveDetNoisySearchTwo.stoppingTime l z ≤ (2 : ℕ∞) :=
      (adaptiveDetNoisySearchTwo.stoppingTime_le_iff_decisionAt l z 2).mpr h2
    have hle' : (adaptiveNoisySearchTwo.stoppingTime b l z : ℝ≥0∞) ≤ ((2 : ℕ∞) : ℝ≥0∞) := by
      exact_mod_cast hle
    simpa [ENat.toENNReal_ofNat] using hle'
  have hlint_le :
      ∫⁻ x, (adaptiveNoisySearchTwo.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞)
        ∂(adaptiveNoisySearchTwo.jointMeasure p) ≤ 2 := by
    calc ∫⁻ x, (adaptiveNoisySearchTwo.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞)
          ∂(adaptiveNoisySearchTwo.jointMeasure p)
      _ ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂(adaptiveNoisySearchTwo.jointMeasure p) :=
          lintegral_mono fun x ↦ hle2 x.2.1 x.1 x.2.2
      _ = 2 := by simp
  have hfin : adaptiveNoisySearchTwo.IsFiniteExpectedQueries p :=
    ne_top_of_le_ne_top (by simp) hlint_le
  have hexp_le : adaptiveNoisySearchTwo.expectedQueries p ≤ 2 := by
    rw [NoisySearchCode.expectedQueries]
    calc (∫⁻ x, (adaptiveNoisySearchTwo.stoppingTime x.2.1 x.1 x.2.2 : ℝ≥0∞)
            ∂(adaptiveNoisySearchTwo.jointMeasure p)).toReal
      _ ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by simp) hlint_le
      _ = 2 := by simp
  exact ⟨hnot_fixed, hfin, hexp_le⟩

end Witnesses

end InformationTheory
