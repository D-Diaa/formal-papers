module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PathMeasure
public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponent

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Memoryless Randomized Schedulers in End-Component-Free MDPs

Establishes that in every finite Markov decision process with no end components
(`HasNoEndComponents`), expected visit frequencies of any general history-dependent randomized
scheduler are finite, satisfy the real-valued flow-balance equations, and are uniquely realized
by a memoryless randomized (MR) scheduler defined via normalized state-action visit ratios.
Consequently, every general scheduler and every convex combination of two general schedulers can
be matched on all terminal reachability probabilities by an MR-scheduler under standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.EnabledFiniteMDP.realExpectedFreqState`,
  `ProbabilityTheory.EnabledFiniteMDP.realExpectedFreqSA`,
  `ProbabilityTheory.EnabledFiniteMDP.expectedFreqState_ne_top_of_hasNoEndComponents`,
  `ProbabilityTheory.EnabledFiniteMDP.expectedFreqSA_ne_top_of_hasNoEndComponents`,
  `ProbabilityTheory.EnabledFiniteMDP.realExpectedFreqState_balance_of_hasNoEndComponents`:
  real-valued expected visit frequencies, finiteness, and flow-balance equations in EC-free finite
  MDPs.
- `ProbabilityTheory.EnabledFiniteMDP.mrTransMatrix`,
  `ProbabilityTheory.EnabledFiniteMDP.mrStepMatrix`,
  `ProbabilityTheory.EnabledFiniteMDP.sum_mrStepMatrix_le_one`,
  `ProbabilityTheory.EnabledFiniteMDP.mrStepMatrix_add`,
  `ProbabilityTheory.EnabledFiniteMDP.exists_mrStepMatrix_le_of_hasNoEndComponents`,
  `ProbabilityTheory.EnabledFiniteMDP.tendsto_mrStepMatrix_zero_of_hasNoEndComponents`,
  `ProbabilityTheory.EnabledFiniteMDP.eq_of_flowBalance_eq_of_hasNoEndComponents`: MR transition
  matrices, uniform convergence to zero, and uniqueness of flow-balance solutions.
- `ProbabilityTheory.EnabledFiniteMDP.mrSchedulerOfFreq`,
  `ProbabilityTheory.EnabledFiniteMDP.realExpectedFreqState_mrSchedulerOfFreq_eq`,
  `ProbabilityTheory.EnabledFiniteMDP.exists_mrScheduler_eventProb_eventually_terminal_eq`,
  `ProbabilityTheory.EnabledFiniteMDP.exists_mrScheduler_convex_comb_terminal`: MR-scheduler
  realization, terminal reachability equivalence, and convex combinations.
- `ProbabilityTheory.exampleECFreeHistScheduler`,
  `ProbabilityTheory.exists_mrScheduler_exampleECFreeHistScheduler`,
  `ProbabilityTheory.exists_mrScheduler_convex_comb_exampleECFree`: concrete witnesses.
-/

public section

open scoped BigOperators ENNReal
open Filter

universe u v

namespace ProbabilityTheory

noncomputable section

namespace EnabledFiniteMDP

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-! ### Real-valued expected visit frequencies and finiteness in EC-free MDPs -/

/-- The real-valued expected number of fresh visits to state `s` from `M.init` under `σ`. -/
def realExpectedFreqState (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) : ℝ :=
  (M.expectedFreqState σ s).toReal

/-- Definitional characterization of `EnabledFiniteMDP.realExpectedFreqState`. -/
theorem realExpectedFreqState_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.realExpectedFreqState σ s = (M.expectedFreqState σ s).toReal := by rfl

/-- Evaluation of `EnabledFiniteMDP.realExpectedFreqState`. -/
theorem realExpectedFreqState_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.realExpectedFreqState σ s = (M.expectedFreqState σ s).toReal := by rfl

/-- The real-valued expected number of fresh visits to state-action pair `(s, a)` from `M.init`
under `σ`. -/
def realExpectedFreqSA (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (a : A) : ℝ :=
  (M.expectedFreqSA σ s a).toReal

/-- Definitional characterization of `EnabledFiniteMDP.realExpectedFreqSA`. -/
theorem realExpectedFreqSA_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (a : A) :
    M.realExpectedFreqSA σ s a = (M.expectedFreqSA σ s a).toReal := by rfl

/-- Evaluation of `EnabledFiniteMDP.realExpectedFreqSA`. -/
theorem realExpectedFreqSA_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (a : A) :
    M.realExpectedFreqSA σ s a = (M.expectedFreqSA σ s a).toReal := by rfl

/-- Real-valued expected state visit frequencies are nonnegative. -/
theorem realExpectedFreqState_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    0 ≤ M.realExpectedFreqState σ s := ENNReal.toReal_nonneg

/-- Real-valued expected state-action visit frequencies are nonnegative. -/
theorem realExpectedFreqSA_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (a : A) :
    0 ≤ M.realExpectedFreqSA σ s a := ENNReal.toReal_nonneg

private theorem choose_eq_zero_of_notMem_enabled' (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {h : FiniteHistory S A} (hnt : ¬ M.IsMDPTerminal h.histLast) {a : A}
      (ha : a ∉ M.enabled h.histLast) :
    σ.choose h a = 0 := by
  by_contra hne; exact ha (σ.choose_support h hnt a (pos_iff_ne_zero.mpr hne))

/-- Disabled actions have zero expected state-action visit frequency. -/
theorem expectedFreqSA_eq_zero_of_notMem_enabled (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {s : S} {a : A} (ha : a ∉ M.enabled s) : M.expectedFreqSA σ s a = 0 := by
  by_cases ht : M.IsMDPTerminal s
  · exact M.expectedFreqSA_of_isTerminal σ ht a
  · rw [M.expectedFreqSA_eq_tsum_pathProb σ ht a]
    refine tsum_eq_zero_iff.mpr fun h ↦ ?_
    have hnt : ¬ M.IsMDPTerminal h.1.histLast := by rwa [h.2.2]
    have ha' : a ∉ M.enabled h.1.histLast := by rwa [h.2.2]
    rw [choose_eq_zero_of_notMem_enabled' M σ hnt ha', mul_zero]

/-- Terminal states have zero real-valued state-action visit frequency. -/
theorem realExpectedFreqSA_of_isTerminal (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {s : S} (ht : M.IsMDPTerminal s) (a : A) : M.realExpectedFreqSA σ s a = 0 := by
  rw [realExpectedFreqSA_def, M.expectedFreqSA_of_isTerminal σ ht a, ENNReal.toReal_zero]

/-- Disabled actions have zero real-valued state-action visit frequency. -/
theorem realExpectedFreqSA_of_notMem_enabled (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {s : S} {a : A} (ha : a ∉ M.enabled s) : M.realExpectedFreqSA σ s a = 0 := by
  rw [realExpectedFreqSA_def, M.expectedFreqSA_eq_zero_of_notMem_enabled σ ha, ENNReal.toReal_zero]

/-- At any terminal state `t`, `realExpectedFreqState` equals the initial reachability probability
of `{t}`. -/
theorem realExpectedFreqState_eq_eventProbInit_of_isTerminal (M : EnabledFiniteMDP S A)
    (σ : MDPScheduler M) {t : S} (ht : M.IsMDPTerminal t) :
    M.realExpectedFreqState σ t = M.eventProbInit σ (eventuallyEvent {t}) := by
  rw [realExpectedFreqState_def, M.expectedFreqState_eq_pathMeasure_eventually_of_isTerminal σ ht,
    eventProbInit_def, mdpEventProb_def]

/-- In an EC-free finite MDP, the expected visit frequency of every state is finite. -/
theorem expectedFreqState_ne_top_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (σ : MDPScheduler M) (s : S) :
    M.expectedFreqState σ s ≠ ⊤ := by
  classical
  by_cases ht : M.IsMDPTerminal s
  · rw [M.expectedFreqState_eq_pathMeasure_eventually_of_isTerminal σ ht]
    exact MeasureTheory.measure_ne_top _ _
  · obtain ⟨_, _, hbound⟩ := M.exists_uniform_summable_nonTerminal_of_hasNoEndComponents hno
    obtain ⟨hsum, _⟩ := hbound σ M.init
    let u : ℕ → ℝ := fun n ↦ ∑ f : Fin n → A × S,
      if ¬ M.IsMDPTerminal (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast then
        M.pathProb σ ⟨M.init, List.ofFn f⟩ else 0
    have hstep_le : ∀ n : ℕ,
        M.mdpPathMeasure σ M.init {ω | (ω n).histLength = n ∧
          (ω n).histLast = s} ≤ ENNReal.ofReal (u n) := by
      intro n
      have hsub : {ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ (ω n).histLast = s} ⊆
          {ω : ℕ → FiniteHistory S A | ¬ M.IsMDPTerminal (ω n).histLast} := by
        rintro ω ⟨_, hlast⟩; change ¬ M.IsMDPTerminal (ω n).histLast; rwa [hlast]
      calc M.mdpPathMeasure σ M.init {ω | (ω n).histLength = n ∧ (ω n).histLast = s}
          ≤ M.mdpPathMeasure σ M.init {ω | ¬ M.IsMDPTerminal (ω n).histLast} :=
            MeasureTheory.measure_mono hsub
        _ = ∑ f : Fin n → A × S,
              if ¬ M.IsMDPTerminal (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast then
                ENNReal.ofReal (M.pathProb σ ⟨M.init, List.ofFn f⟩)
              else 0 := M.pathMeasure_nonTerminal_at_step σ M.init n
        _ = ENNReal.ofReal (u n) := by
            dsimp only [u]
            rw [ENNReal.ofReal_sum_of_nonneg fun f _ ↦ by
              split_ifs
              · exact le_rfl
              · exact M.pathProb_nonneg σ ⟨M.init, List.ofFn f⟩]
            exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> simp
    have hle_tsum : M.expectedFreqState σ s ≤ ENNReal.ofReal (∑' n : ℕ, u n) := by
      rw [M.expectedFreqState_eq_tsum_step, ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ M.sum_pathProb_nonTerminal_nonneg σ M.init n) hsum]
      exact tsum_le_tsum hstep_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_tsum

/-- In an EC-free finite MDP, every expected state-action visit frequency is finite. -/
theorem expectedFreqSA_ne_top_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (σ : MDPScheduler M) (s : S) (a : A) :
    M.expectedFreqSA σ s a ≠ ⊤ := by
  classical
  by_cases ht : M.IsMDPTerminal s
  · rw [M.expectedFreqSA_of_isTerminal σ ht a]; exact ENNReal.zero_ne_top
  · by_cases ha : a ∈ M.enabled s
    · have hle : M.expectedFreqSA σ s a ≤ M.expectedFreqState σ s := by
        rw [M.expectedFreqState_eq_sum_expectedFreqSA_of_not_isTerminal σ ht]
        exact Finset.single_le_sum (f := fun b ↦ M.expectedFreqSA σ s b)
          (fun _ _ ↦ bot_le) ((M.mem_enabledFinset).mpr ha)
      exact ne_top_of_le_ne_top (M.expectedFreqState_ne_top_of_hasNoEndComponents hno σ s) hle
    · rw [M.expectedFreqSA_eq_zero_of_notMem_enabled σ ha]; exact ENNReal.zero_ne_top

/-- At any non-terminal state of an EC-free finite MDP, `realExpectedFreqState` equals the sum of
`realExpectedFreqSA` over all actions. -/
theorem realExpectedFreqState_eq_sum_realExpectedFreqSA_of_hasNoEndComponents
    (M : EnabledFiniteMDP S A) (hno : M.HasNoEndComponents) (σ : MDPScheduler M)
    {s : S} (hnt : ¬ M.IsMDPTerminal s) :
    M.realExpectedFreqState σ s = ∑ a : A, M.realExpectedFreqSA σ s a := by
  classical
  rw [realExpectedFreqState_def,
    M.expectedFreqState_eq_sum_expectedFreqSA_of_not_isTerminal σ hnt,
    ENNReal.toReal_sum (fun a _ ↦ M.expectedFreqSA_ne_top_of_hasNoEndComponents hno σ s a)]
  refine Finset.sum_subset (Finset.subset_univ (M.enabledFinset s))
    (f := fun a ↦ M.realExpectedFreqSA σ s a) fun a _ ha ↦ ?_
  rw [mem_enabledFinset] at ha
  exact M.realExpectedFreqSA_of_notMem_enabled σ ha

/-- Real-valued flow-balance equation in an EC-free finite MDP. -/
theorem realExpectedFreqState_balance_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (σ : MDPScheduler M) (s : S) [Decidable (s = M.init)] :
    M.realExpectedFreqState σ s =
      (if s = M.init then 1 else 0) +
        ∑ u : S, ∑ a : A, M.realExpectedFreqSA σ u a * M.trans u a s := by
  rw [realExpectedFreqState_def, M.expectedFreqState_balance σ s]
  have hterm_ne : ∀ (u : S) (a : A),
      M.expectedFreqSA σ u a * ENNReal.ofReal (M.trans u a s) ≠ ⊤ := fun u a ↦
    ENNReal.mul_ne_top (M.expectedFreqSA_ne_top_of_hasNoEndComponents hno σ u a)
      ENNReal.ofReal_ne_top
  have hsum_ne_top :
      (∑ u : S, ∑ a : A, M.expectedFreqSA σ u a * ENNReal.ofReal (M.trans u a s)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun u _ ↦ ENNReal.sum_ne_top.mpr fun a _ ↦ hterm_ne u a
  have hite_ne_top : ((if s = M.init then 1 else 0 : ℝ≥0∞)) ≠ ⊤ := by split_ifs <;> simp
  rw [ENNReal.toReal_add hite_ne_top hsum_ne_top,
    ENNReal.toReal_sum (fun u _ ↦ ENNReal.sum_ne_top.mpr fun a _ ↦ hterm_ne u a)]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ENNReal.toReal_sum (fun a _ ↦ hterm_ne u a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, realExpectedFreqSA_def, ENNReal.toReal_ofReal (M.trans_nonneg u a s)]

/-! ### Transition matrices of MR-schedulers and uniqueness of flow balance -/

/-- The one-step state transition matrix induced by a memoryless randomized scheduler `τ`. -/
def mrTransMatrix (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (s t : S) : ℝ :=
  ∑ a : A, (τ.actDist s a).toReal * M.trans s a t

/-- Definitional characterization of `EnabledFiniteMDP.mrTransMatrix`. -/
theorem mrTransMatrix_def (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (s t : S) :
    M.mrTransMatrix τ s t = ∑ a : A, (τ.actDist s a).toReal * M.trans s a t := by rfl

/-- Evaluation of `EnabledFiniteMDP.mrTransMatrix`. -/
theorem mrTransMatrix_apply (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (s t : S) :
    M.mrTransMatrix τ s t = ∑ a : A, (τ.actDist s a).toReal * M.trans s a t := by rfl

/-- Entries of `mrTransMatrix` are nonnegative. -/
theorem mrTransMatrix_nonneg (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (s t : S) :
    0 ≤ M.mrTransMatrix τ s t :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.trans_nonneg s a t)

/-- Outgoing entries of `mrTransMatrix` from any terminal state vanish. -/
theorem mrTransMatrix_of_isTerminal (M : EnabledFiniteMDP S A) (τ : MRScheduler M)
    {s : S} (ht : M.IsMDPTerminal s) (t : S) : M.mrTransMatrix τ s t = 0 := by
  simp [mrTransMatrix_def, M.trans_eq_zero_of_isMDPTerminal ht]

private theorem sum_actDist_toReal (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (s : S) :
    ∑ a : A, (τ.actDist s a).toReal = 1 := by
  have hne : ∀ a : A, τ.actDist s a ≠ ⊤ := fun a ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (τ.actDist s) a)
  rw [← ENNReal.toReal_sum (fun a _ ↦ hne a),
    ← tsum_fintype (L := SummationFilter.unconditional A), PMF.tsum_coe, ENNReal.toReal_one]

/-- Every row sum of `mrTransMatrix` is at most `1`. -/
theorem sum_mrTransMatrix_le_one (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (s : S) :
    ∑ t : S, M.mrTransMatrix τ s t ≤ 1 := by
  calc ∑ t : S, M.mrTransMatrix τ s t
      = ∑ a : A, (τ.actDist s a).toReal * ∑ t : S, M.trans s a t := by
        simp_rw [mrTransMatrix_def]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a : A, (τ.actDist s a).toReal * 1 := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (M.trans_sum_le_one s a) ENNReal.toReal_nonneg
    _ = 1 := by simp [sum_actDist_toReal]

/-- The `n`-step state transition matrix induced by a memoryless randomized scheduler `τ`. -/
def mrStepMatrix (M : EnabledFiniteMDP S A) (τ : MRScheduler M) : ℕ → S → S → ℝ
  | 0, s, t => by classical exact if s = t then 1 else 0
  | n + 1, s, t => ∑ v : S, M.mrStepMatrix τ n s v * M.mrTransMatrix τ v t

/-- Zero-step evaluation of `mrStepMatrix`. -/
@[simp]
theorem mrStepMatrix_zero (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (s t : S)
    [Decidable (s = t)] :
    M.mrStepMatrix τ 0 s t = if s = t then 1 else 0 := by
  by_cases hst : s = t
  · subst hst; simp [mrStepMatrix]
  · simp [mrStepMatrix, hst]

/-- One-step recursion for `mrStepMatrix`. -/
@[simp]
theorem mrStepMatrix_succ (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (n : ℕ) (s t : S) :
    M.mrStepMatrix τ (n + 1) s t = ∑ v : S, M.mrStepMatrix τ n s v * M.mrTransMatrix τ v t := by
  rfl

/-- All entries of `mrStepMatrix` are nonnegative. -/
theorem mrStepMatrix_nonneg (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (n : ℕ) (s t : S) :
    0 ≤ M.mrStepMatrix τ n s t := by
  induction n generalizing s t with
  | zero => classical rw [mrStepMatrix_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [mrStepMatrix_succ]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (ih s v) (M.mrTransMatrix_nonneg τ v t)

/-- Every row sum of `mrStepMatrix` is at most `1`. -/
theorem sum_mrStepMatrix_le_one (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (n : ℕ) (s : S) :
    ∑ t : S, M.mrStepMatrix τ n s t ≤ 1 := by
  induction n generalizing s with
  | zero =>
    classical
    simp_rw [M.mrStepMatrix_zero τ]
    simp
  | succ n ih =>
    simp_rw [M.mrStepMatrix_succ τ]
    rw [Finset.sum_comm]
    calc ∑ v : S, ∑ t : S, M.mrStepMatrix τ n s v * M.mrTransMatrix τ v t
        = ∑ v : S, M.mrStepMatrix τ n s v * ∑ t : S, M.mrTransMatrix τ v t :=
          Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ v : S, M.mrStepMatrix τ n s v * 1 :=
          Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (M.sum_mrTransMatrix_le_one τ v)
              (M.mrStepMatrix_nonneg τ n s v)
      _ = ∑ v : S, M.mrStepMatrix τ n s v := by simp
      _ ≤ 1 := ih s

/-- Chapman--Kolmogorov addition law for `mrStepMatrix`. -/
theorem mrStepMatrix_add (M : EnabledFiniteMDP S A) (τ : MRScheduler M) (k n : ℕ) (s t : S) :
    M.mrStepMatrix τ (k + n) s t = ∑ v : S, M.mrStepMatrix τ k s v * M.mrStepMatrix τ n v t := by
  induction n generalizing t with
  | zero =>
    classical
    simp only [add_zero, M.mrStepMatrix_zero τ]
    symm
    rw [Finset.sum_eq_single t]
    · simp
    · intro v _ hv
      simp [hv]
    · intro hmem
      exact absurd (Finset.mem_univ t) hmem
  | succ n ih =>
    rw [← add_assoc, M.mrStepMatrix_succ τ]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [M.mrStepMatrix_succ τ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

private def finSnocEquiv' (n : ℕ) : (Fin n → A × S) × (A × S) ≃ (Fin (n + 1) → A × S) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv := fun ⟨g, p⟩ ↦ Prod.ext (Fin.init_snoc (α := fun _ ↦ A × S) p g)
    (Fin.snoc_last (α := fun _ ↦ A × S) p g)
  right_inv f := Fin.snoc_init_self f

omit [Fintype S] [Fintype A] in
private theorem history_ofFn_finSnoc' (s : S) {n : ℕ} (g : Fin n → A × S) (a : A) (t : S) :
    (⟨s, List.ofFn (finSnocEquiv' n (g, (a, t)))⟩ : FiniteHistory S A) =
      (⟨s, List.ofFn g⟩ : FiniteHistory S A).histSnoc a t := by
  refine FiniteHistory.ext (by simp) ?_
  rw [FiniteHistory.steps_histSnoc]; dsimp only [finSnocEquiv', Equiv.coe_fn_mk]
  rw [List.ofFn_succ']; simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Express `mrStepMatrix τ n s t` as the sum of path probabilities of length-`n` histories from
`s` ending at `t`. -/
theorem mrStepMatrix_eq_sum_pathProb (M : EnabledFiniteMDP S A) (τ : MRScheduler M)
    (n : ℕ) (s t : S) [DecidableEq S] :
    M.mrStepMatrix τ n s t =
      ∑ f : Fin n → A × S,
        if (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast = t then
          M.pathProb τ.toScheduler ⟨s, List.ofFn f⟩ else 0 := by
  induction n generalizing s t with
  | zero =>
    rw [mrStepMatrix_zero, Fintype.sum_unique, List.ofFn_zero, ← FiniteHistory.histSingleton_def,
      FiniteHistory.histLast_histSingleton, M.pathProb_singleton]
  | succ n ih =>
    rw [mrStepMatrix_succ, ← Equiv.sum_comp (finSnocEquiv' (S := S) (A := A) n),
      Fintype.sum_prod_type]
    have hinner : ∀ g : Fin n → A × S,
        (∑ p : A × S,
          if (⟨s, List.ofFn (finSnocEquiv' n (g, p))⟩ : FiniteHistory S A).histLast = t then
            M.pathProb τ.toScheduler ⟨s, List.ofFn (finSnocEquiv' n (g, p))⟩ else 0) =
        M.pathProb τ.toScheduler ⟨s, List.ofFn g⟩ *
          M.mrTransMatrix τ (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast t := fun g ↦ by
      rw [Fintype.sum_prod_type]
      simp_rw [history_ofFn_finSnoc', FiniteHistory.histLast_histSnoc, M.pathProb_snoc,
        MRScheduler.toScheduler_choose]
      have hsum_t : ∀ a : A,
          (∑ t' : S, if t' = t then M.pathProb τ.toScheduler ⟨s, List.ofFn g⟩ *
            (τ.actDist (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast a).toReal *
            M.trans (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast a t' else 0) =
          M.pathProb τ.toScheduler ⟨s, List.ofFn g⟩ *
            ((τ.actDist (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast a).toReal *
              M.trans (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast a t) := fun a ↦ by
        rw [Finset.sum_ite_eq']; simp [mul_assoc]
      simp_rw [hsum_t, ← Finset.mul_sum, mrTransMatrix_def]
    simp_rw [hinner]
    have hsplit : ∀ g : Fin n → A × S,
        M.pathProb τ.toScheduler ⟨s, List.ofFn g⟩ *
          M.mrTransMatrix τ (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast t =
        ∑ v : S, (if (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast = v then
          M.pathProb τ.toScheduler ⟨s, List.ofFn g⟩ else 0) * M.mrTransMatrix τ v t := fun g ↦ by
      have hite : ∀ v : S,
          (if (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast = v then
            M.pathProb τ.toScheduler ⟨s, List.ofFn g⟩ else 0) * M.mrTransMatrix τ v t =
          if (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast = v then
            M.pathProb τ.toScheduler ⟨s, List.ofFn g⟩ *
              M.mrTransMatrix τ (⟨s, List.ofFn g⟩ : FiniteHistory S A).histLast t
          else 0 := fun v ↦ by split_ifs with hv <;> simp [hv]
      simp_rw [hite]; rw [Finset.sum_ite_eq]; simp
    simp_rw [hsplit]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_mul, ih s v]

/-- Each `(n + 1)`-step transition entry is bounded above by the `n`-step non-terminal survival
probability. -/
theorem mrStepMatrix_succ_le_sum_nonTerminal (M : EnabledFiniteMDP S A) (τ : MRScheduler M)
    [DecidablePred M.IsMDPTerminal] (n : ℕ) (s t : S) :
    M.mrStepMatrix τ (n + 1) s t ≤
      ∑ f : Fin n → A × S,
        if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
          M.pathProb τ.toScheduler ⟨s, List.ofFn f⟩
        else 0 := by
  classical
  have h1 : M.mrStepMatrix τ (n + 1) s t ≤
      ∑ v : S, if ¬ M.IsMDPTerminal v then M.mrStepMatrix τ n s v else 0 := by
    rw [mrStepMatrix_succ]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases ht : M.IsMDPTerminal v
    · rw [M.mrTransMatrix_of_isTerminal τ ht t]; simp [ht]
    · split_ifs
      have hrow : M.mrTransMatrix τ v t ≤ 1 :=
        (Finset.single_le_sum (fun t' _ ↦ M.mrTransMatrix_nonneg τ v t') (Finset.mem_univ t)).trans
          (M.sum_mrTransMatrix_le_one τ v)
      exact mul_le_of_le_one_right (M.mrStepMatrix_nonneg τ n s v) hrow
  have h2 : (∑ v : S, if ¬ M.IsMDPTerminal v then M.mrStepMatrix τ n s v else 0) =
      ∑ f : Fin n → A × S,
        if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast then
          M.pathProb τ.toScheduler ⟨s, List.ofFn f⟩
        else 0 := by
    simp_rw [M.mrStepMatrix_eq_sum_pathProb τ n s]
    have hterm : ∀ v : S,
        (if ¬ M.IsMDPTerminal v then ∑ f : Fin n → A × S,
          if (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast = v then
            M.pathProb τ.toScheduler ⟨s, List.ofFn f⟩ else 0 else 0) =
        ∑ f : Fin n → A × S,
          if (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast = v ∧ ¬ M.IsMDPTerminal v then
            M.pathProb τ.toScheduler ⟨s, List.ofFn f⟩ else 0 := fun v ↦ by
      by_cases hnt : ¬ M.IsMDPTerminal v <;> simp [hnt]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_eq_single (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact h1.trans_eq h2

/-- In an EC-free finite MDP, `mrStepMatrix τ n` converges uniformly to `0` as `n → ∞`: for every
`ε > 0`, there exists `N` such that `mrStepMatrix τ n s t ≤ ε` for all `n ≥ N` and `s, t`. -/
theorem exists_mrStepMatrix_le_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (τ : MRScheduler M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s t : S, M.mrStepMatrix τ n s t ≤ ε := by
  classical
  obtain ⟨q, hq0, hq1, hqbound⟩ := M.exists_uniform_escape_prob_of_hasNoEndComponents hno
  obtain ⟨m, hm⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)) ε hε
  have hm_le : q ^ m ≤ ε := by
    have hdist := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq0 m)] at hdist
    exact hdist.le
  let N := m * Fintype.card S + 1
  refine ⟨N, fun n hn s t ↦ ?_⟩
  have hN_bound : ∀ u v : S, M.mrStepMatrix τ N u v ≤ ε := fun u v ↦
    (M.mrStepMatrix_succ_le_sum_nonTerminal τ (m * Fintype.card S) u v).trans
      ((hqbound u τ.toScheduler m).trans hm_le)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [M.mrStepMatrix_add τ k N s t]
  calc ∑ v : S, M.mrStepMatrix τ k s v * M.mrStepMatrix τ N v t
      ≤ ∑ v : S, M.mrStepMatrix τ k s v * ε :=
        Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (hN_bound v t) (M.mrStepMatrix_nonneg τ k s v)
    _ = (∑ v : S, M.mrStepMatrix τ k s v) * ε := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (M.sum_mrStepMatrix_le_one τ k s) hε.le
    _ = ε := one_mul ε

/-- In an EC-free finite MDP, `n ↦ mrStepMatrix τ n s t` converges to `0` as `n → ∞`. -/
theorem tendsto_mrStepMatrix_zero_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (τ : MRScheduler M) (s t : S) :
    Filter.Tendsto (fun n ↦ M.mrStepMatrix τ n s t) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := M.exists_mrStepMatrix_le_of_hasNoEndComponents hno τ (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (M.mrStepMatrix_nonneg τ n s t)]
  exact lt_of_le_of_lt (hN n hn s t) (half_lt_self hε)

/-- Uniqueness of solutions to the real-valued flow-balance equation of an MR-scheduler in an
EC-free finite MDP. -/
theorem eq_of_flowBalance_eq_of_hasNoEndComponents (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (τ : MRScheduler M) [DecidableEq S]
    {x y : S → ℝ}
    (hx : ∀ s : S, x s = (if s = M.init then 1 else 0) + ∑ u : S, x u * M.mrTransMatrix τ u s)
    (hy : ∀ s : S, y s = (if s = M.init then 1 else 0) + ∑ u : S, y u * M.mrTransMatrix τ u s) :
    ∀ s : S, x s = y s := by
  let d : S → ℝ := fun s ↦ x s - y s
  have hd_step : ∀ s : S, d s = ∑ u : S, d u * M.mrTransMatrix τ u s := fun s ↦ by
    dsimp only [d]; rw [hx s, hy s, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hd_iter : ∀ (n : ℕ) (s : S), d s = ∑ u : S, d u * M.mrStepMatrix τ n u s := by
    intro n; induction n with
    | zero =>
      intro s; simp_rw [M.mrStepMatrix_zero τ]
      have hterm : ∀ u : S, d u * (if u = s then (1 : ℝ) else 0) = if u = s then d u else 0 :=
        fun u ↦ by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_ite_eq']; simp
    | succ n ih =>
      intro s
      have h1 : ∑ u : S, d u * M.mrTransMatrix τ u s =
          ∑ u : S, (∑ v : S, d v * M.mrStepMatrix τ n v u) * M.mrTransMatrix τ u s :=
        Finset.sum_congr rfl fun u _ ↦ by rw [ih u]
      rw [hd_step s, h1]; simp_rw [Finset.sum_mul, mrStepMatrix_succ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  let D : ℝ := ∑ u : S, |d u|
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun u _ ↦ abs_nonneg _
  intro s; suffices hzero : d s = 0 from sub_eq_zero.mp hzero
  have habs_le : ∀ ε : ℝ, 0 < ε → |d s| ≤ D * ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := M.exists_mrStepMatrix_le_of_hasNoEndComponents hno τ hε
    have hn := hN N le_rfl
    rw [hd_iter N s]
    calc |∑ u : S, d u * M.mrStepMatrix τ N u s|
        ≤ ∑ u : S, |d u * M.mrStepMatrix τ N u s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : S, |d u| * M.mrStepMatrix τ N u s := Finset.sum_congr rfl fun u _ ↦ by
          rw [abs_mul, abs_of_nonneg (M.mrStepMatrix_nonneg τ N u s)]
      _ ≤ ∑ u : S, |d u| * ε :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hn u s) (abs_nonneg _)
      _ = D * ε := (Finset.sum_mul _ _ _).symm
  by_contra hne
  have habs_pos : 0 < |d s| := abs_pos.mpr hne
  have hD_pos : 0 < D := by
    by_contra hDle; have h1 := habs_le 1 zero_lt_one
    rw [le_antisymm (not_lt.mp hDle) hD0, zero_mul] at h1; linarith
  have hbound := habs_le (|d s| / (2 * D)) (div_pos habs_pos (by linarith))
  have hmul : D * (|d s| / (2 * D)) = |d s| / 2 := by
    have hDne : D ≠ 0 := ne_of_gt hD_pos; field_simp
  linarith

/-! ### Construction of MR-schedulers from flow-balance frequencies -/

/-- Construct a memoryless randomized scheduler realizing a nonnegative flow-balance pair
`(fS, fSA)` via normalized action ratios `fSA s a / fS s` whenever `0 < fS s`. -/
def mrSchedulerOfFreq (M : EnabledFiniteMDP S A) (fallback : S → PMF A)
    (fS : S → ℝ) (fSA : S → A → ℝ)
    (hfSA_nonneg : ∀ s : S, ∀ a : A, 0 ≤ fSA s a)
    (hf_notMem : ∀ s : S, ¬ M.IsMDPTerminal s → ∀ a : A, a ∉ M.enabled s → fSA s a = 0)
    (hf_marg : ∀ s : S, ¬ M.IsMDPTerminal s → fS s = ∑ a : A, fSA s a) : MRScheduler M where
  actDist s := by
    classical
    by_cases hnt : ¬ M.IsMDPTerminal s
    · by_cases hpos : 0 < fS s
      · refine PMF.ofFintype (fun a ↦ ENNReal.ofReal (fSA s a / fS s)) ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ div_nonneg (hfSA_nonneg s a) hpos.le),
          ← Finset.sum_div, ← hf_marg s hnt, div_self (ne_of_gt hpos), ENNReal.ofReal_one]
      · exact PMF.pure ((M.not_isMDPTerminal_iff_nonempty.mp hnt).some)
    · exact fallback s
  actDist_support s hnt a ha := by
    classical
    by_cases hpos : 0 < fS s
    · simp only [hnt, not_false_eq_true, ↓reduceDIte, hpos, PMF.ofFintype_apply] at ha
      by_contra hnot; rw [hf_notMem s hnt a hnot, zero_div, ENNReal.ofReal_zero] at ha
      exact lt_irrefl 0 ha
    · simp only [hnt, not_false_eq_true, ↓reduceDIte, hpos, PMF.pure_apply] at ha
      have haeq : a = (M.not_isMDPTerminal_iff_nonempty.mp hnt).some := by
        by_contra hne; simp [hne] at ha
      rw [haeq]; exact (M.not_isMDPTerminal_iff_nonempty.mp hnt).some_mem

/-- Action distribution of `mrSchedulerOfFreq` at a non-terminal state with positive frequency. -/
theorem mrSchedulerOfFreq_actDist_toReal_of_pos (M : EnabledFiniteMDP S A) (fallback : S → PMF A)
    {fS : S → ℝ} {fSA : S → A → ℝ} (hfSA_nonneg : ∀ s : S, ∀ a : A, 0 ≤ fSA s a)
    (hf_notMem : ∀ s : S, ¬ M.IsMDPTerminal s → ∀ a : A, a ∉ M.enabled s → fSA s a = 0)
    (hf_marg : ∀ s : S, ¬ M.IsMDPTerminal s → fS s = ∑ a : A, fSA s a)
    {s : S} (hnt : ¬ M.IsMDPTerminal s) (hpos : 0 < fS s) (a : A) :
    ((M.mrSchedulerOfFreq fallback fS fSA hfSA_nonneg hf_notMem hf_marg).actDist s a).toReal =
      fSA s a / fS s := by
  classical
  dsimp only [mrSchedulerOfFreq]
  simp only [hnt, not_false_eq_true, ↓reduceDIte, hpos, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (hfSA_nonneg s a) hpos.le)

/-- Any nonnegative flow-balance pair `(fS, fSA)` in an EC-free finite MDP has its state marginal
`fS` realized exactly by `mrSchedulerOfFreq`. -/
theorem realExpectedFreqState_mrSchedulerOfFreq_eq (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (fallback : S → PMF A)
    {fS : S → ℝ} {fSA : S → A → ℝ}
    (hfS_nonneg : ∀ s : S, 0 ≤ fS s) (hfSA_nonneg : ∀ s : S, ∀ a : A, 0 ≤ fSA s a)
    (hf_term : ∀ s : S, M.IsMDPTerminal s → ∀ a : A, fSA s a = 0)
    (hf_notMem : ∀ s : S, ¬ M.IsMDPTerminal s → ∀ a : A, a ∉ M.enabled s → fSA s a = 0)
    (hf_marg : ∀ s : S, ¬ M.IsMDPTerminal s → fS s = ∑ a : A, fSA s a)
    (hf_bal : ∀ s : S, [Decidable (s = M.init)] →
      fS s = (if s = M.init then 1 else 0) + ∑ u : S, ∑ a : A, fSA u a * M.trans u a s) :
    ∀ s : S, M.realExpectedFreqState
      (M.mrSchedulerOfFreq fallback fS fSA hfSA_nonneg hf_notMem hf_marg).toScheduler s = fS s := by
  classical
  let τ := M.mrSchedulerOfFreq fallback fS fSA hfSA_nonneg hf_notMem hf_marg
  have hcouple : ∀ (u s : S) (a : A),
      fSA u a * M.trans u a s = fS u * ((τ.actDist u a).toReal * M.trans u a s) := by
    intro u s a
    by_cases ht : M.IsMDPTerminal u
    · simp [hf_term u ht a, M.trans_eq_zero_of_isMDPTerminal ht a s]
    · by_cases hpos : 0 < fS u
      · rw [mrSchedulerOfFreq_actDist_toReal_of_pos M fallback hfSA_nonneg hf_notMem
          hf_marg ht hpos]
        have hne : fS u ≠ 0 := ne_of_gt hpos; field_simp
      · have hf0 : fS u = 0 := le_antisymm (not_lt.mp hpos) (hfS_nonneg u)
        have hsum0 : ∑ b : A, fSA u b = 0 := by rw [← hf_marg u ht, hf0]
        have hfa0 : fSA u a = 0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun b _ ↦ hfSA_nonneg u b)).mp hsum0 a (Finset.mem_univ a)
        simp [hf0, hfa0]
  have hsum_mr : ∀ (gS : S → ℝ) (gSA : S → A → ℝ),
      (∀ (u s : S) (a : A), gSA u a * M.trans u a s =
        gS u * ((τ.actDist u a).toReal * M.trans u a s)) →
      ∀ s : S, ∑ u : S, ∑ a : A, gSA u a * M.trans u a s =
        ∑ u : S, gS u * M.mrTransMatrix τ u s := fun gS gSA hc s ↦
    Finset.sum_congr rfl fun u _ ↦ by simp_rw [hc u s, ← Finset.mul_sum, mrTransMatrix_def]
  have hf_mr_bal : ∀ s : S,
      fS s = (if s = M.init then 1 else 0) + ∑ u : S, fS u * M.mrTransMatrix τ u s := fun s ↦ by
    rw [hf_bal s, hsum_mr fS fSA hcouple s]
  have hg_couple : ∀ (u s : S) (a : A),
      M.realExpectedFreqSA τ.toScheduler u a * M.trans u a s =
        M.realExpectedFreqState τ.toScheduler u * ((τ.actDist u a).toReal * M.trans u a s) := by
    intro u s a
    by_cases ht : M.IsMDPTerminal u
    · simp [M.trans_eq_zero_of_isMDPTerminal ht a s]
    · have hsum_eq : (∑' h : {h : FiniteHistory S A // h.head = M.init ∧ h.histLast = u},
          ENNReal.ofReal (M.pathProb τ.toScheduler h.1) * τ.toScheduler.choose h.1 a) =
        M.expectedFreqState τ.toScheduler u * τ.actDist u a := by
        rw [M.expectedFreqState_eq_tsum_pathProb τ.toScheduler u, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun h ↦ by rw [MRScheduler.toScheduler_choose, h.2.2]
      rw [realExpectedFreqSA_def, M.expectedFreqSA_eq_tsum_pathProb τ.toScheduler ht a,
        hsum_eq, ENNReal.toReal_mul, realExpectedFreqState_def, mul_assoc]
  have hg_mr_bal : ∀ s : S,
      M.realExpectedFreqState τ.toScheduler s = (if s = M.init then 1 else 0) +
        ∑ u : S, M.realExpectedFreqState τ.toScheduler u * M.mrTransMatrix τ u s := fun s ↦ by
    rw [M.realExpectedFreqState_balance_of_hasNoEndComponents hno τ.toScheduler s,
      hsum_mr _ _ hg_couple s]
  exact M.eq_of_flowBalance_eq_of_hasNoEndComponents hno τ hg_mr_bal hf_mr_bal

private theorem exists_mrScheduler_of_flowBalance (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (fallback : S → PMF A)
    {fS : S → ℝ} {fSA : S → A → ℝ}
    (hfS_nonneg : ∀ s : S, 0 ≤ fS s) (hfSA_nonneg : ∀ s : S, ∀ a : A, 0 ≤ fSA s a)
    (hf_term : ∀ s : S, M.IsMDPTerminal s → ∀ a : A, fSA s a = 0)
    (hf_notMem : ∀ s : S, ¬ M.IsMDPTerminal s → ∀ a : A, a ∉ M.enabled s → fSA s a = 0)
    (hf_marg : ∀ s : S, ¬ M.IsMDPTerminal s → fS s = ∑ a : A, fSA s a)
    (hf_bal : ∀ s : S, [Decidable (s = M.init)] →
      fS s = (if s = M.init then 1 else 0) + ∑ u : S, ∑ a : A, fSA u a * M.trans u a s) :
    ∃ τ : MRScheduler M, ∀ t : S, M.IsMDPTerminal t →
      M.eventProbInit τ.toScheduler (eventuallyEvent {t}) = fS t := by
  let τ := M.mrSchedulerOfFreq fallback fS fSA hfSA_nonneg hf_notMem hf_marg
  have hfreq := M.realExpectedFreqState_mrSchedulerOfFreq_eq hno fallback
    hfS_nonneg hfSA_nonneg hf_term hf_notMem hf_marg hf_bal
  exact ⟨τ, fun t ht ↦ by
    rw [← M.realExpectedFreqState_eq_eventProbInit_of_isTerminal τ.toScheduler ht]; exact hfreq t⟩

/-! ### Main equivalence and convex-combination theorems in EC-free MDPs -/

/-- In an EC-free finite MDP, every general history-dependent randomized scheduler is matched on
all terminal reachability probabilities by a memoryless randomized scheduler. -/
theorem exists_mrScheduler_eventProb_eventually_terminal_eq (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (σ : MDPScheduler M) :
    ∃ τ : MRScheduler M, ∀ t : S, M.IsMDPTerminal t →
      M.eventProbInit τ.toScheduler (eventuallyEvent {t}) =
        M.eventProbInit σ (eventuallyEvent {t}) := by
  classical
  obtain ⟨τ, hτ⟩ := M.exists_mrScheduler_of_flowBalance hno
    (fun s ↦ σ.choose (FiniteHistory.histSingleton s))
    (fun s ↦ M.realExpectedFreqState_nonneg σ s) (fun s a ↦ M.realExpectedFreqSA_nonneg σ s a)
    (fun s ht a ↦ M.realExpectedFreqSA_of_isTerminal σ ht a)
    (fun s _ a ha ↦ M.realExpectedFreqSA_of_notMem_enabled σ ha)
    (fun s hnt ↦ M.realExpectedFreqState_eq_sum_realExpectedFreqSA_of_hasNoEndComponents hno σ hnt)
    (fun s ↦ M.realExpectedFreqState_balance_of_hasNoEndComponents hno σ s)
  exact ⟨τ, fun t ht ↦ by rw [hτ t ht, M.realExpectedFreqState_eq_eventProbInit_of_isTerminal σ ht]⟩

/-- In an EC-free finite MDP, any convex combination of the terminal reachability distributions of
two general schedulers is realized by a memoryless randomized scheduler. -/
theorem exists_mrScheduler_convex_comb_terminal (M : EnabledFiniteMDP S A)
    (hno : M.HasNoEndComponents) (σ₁ σ₂ : MDPScheduler M)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ τ : MRScheduler M, ∀ t : S, M.IsMDPTerminal t →
      M.eventProbInit τ.toScheduler (eventuallyEvent {t}) =
        lam * M.eventProbInit σ₁ (eventuallyEvent {t}) +
          (1 - lam) * M.eventProbInit σ₂ (eventuallyEvent {t}) := by
  classical
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  obtain ⟨τ, hτ⟩ := M.exists_mrScheduler_of_flowBalance hno
    (fun s ↦ σ₁.choose (FiniteHistory.histSingleton s))
    (fS := fun s ↦ lam * M.realExpectedFreqState σ₁ s + (1 - lam) * M.realExpectedFreqState σ₂ s)
    (fSA := fun s a ↦ lam * M.realExpectedFreqSA σ₁ s a + (1 - lam) * M.realExpectedFreqSA σ₂ s a)
    (fun s ↦ add_nonneg (mul_nonneg hlam0.le (M.realExpectedFreqState_nonneg σ₁ s))
      (mul_nonneg h1lam.le (M.realExpectedFreqState_nonneg σ₂ s)))
    (fun s a ↦ add_nonneg (mul_nonneg hlam0.le (M.realExpectedFreqSA_nonneg σ₁ s a))
      (mul_nonneg h1lam.le (M.realExpectedFreqSA_nonneg σ₂ s a)))
    (fun s ht a ↦ by
      rw [M.realExpectedFreqSA_of_isTerminal σ₁ ht a, M.realExpectedFreqSA_of_isTerminal σ₂ ht a]
      ring)
    (fun s _ a ha ↦ by
      rw [M.realExpectedFreqSA_of_notMem_enabled σ₁ ha,
        M.realExpectedFreqSA_of_notMem_enabled σ₂ ha]
      ring)
    (fun s hnt ↦ by
      rw [M.realExpectedFreqState_eq_sum_realExpectedFreqSA_of_hasNoEndComponents hno σ₁ hnt,
        M.realExpectedFreqState_eq_sum_realExpectedFreqSA_of_hasNoEndComponents hno σ₂ hnt,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib])
    (fun s _ ↦ by
      rw [M.realExpectedFreqState_balance_of_hasNoEndComponents hno σ₁ s,
        M.realExpectedFreqState_balance_of_hasNoEndComponents hno σ₂ s]
      have hinit : lam * (if s = M.init then (1 : ℝ) else 0) +
          (1 - lam) * (if s = M.init then (1 : ℝ) else 0) = if s = M.init then 1 else 0 := by
        split_ifs <;> ring
      have hsum : lam * (∑ u : S, ∑ a : A, M.realExpectedFreqSA σ₁ u a * M.trans u a s) +
          (1 - lam) * (∑ u : S, ∑ a : A, M.realExpectedFreqSA σ₂ u a * M.trans u a s) =
          ∑ u : S, ∑ a : A, (lam * M.realExpectedFreqSA σ₁ u a +
            (1 - lam) * M.realExpectedFreqSA σ₂ u a) * M.trans u a s := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      linarith)
  exact ⟨τ, fun t ht ↦ by
    rw [hτ t ht, M.realExpectedFreqState_eq_eventProbInit_of_isTerminal σ₁ ht,
      M.realExpectedFreqState_eq_eventProbInit_of_isTerminal σ₂ ht]⟩

end EnabledFiniteMDP

/-! ### Non-degenerate witnesses on `exampleECFreeFiniteMDP` -/

section Witnesses

private theorem exampleECFreeFiniteMDP_enabled_zero (a : Fin 2) :
    a ∈ exampleECFreeFiniteMDP.enabled 0 := by
  obtain ⟨h001, _, h010, _, _⟩ := exampleECFreeFiniteMDP_trans_eq
  fin_cases a
  · exact exampleECFreeFiniteMDP.trans_pos_imp_mem_enabled
      (by change 0 < exampleECFreeFiniteMDP.trans 0 0 1; rw [h001]; norm_num)
  · exact exampleECFreeFiniteMDP.trans_pos_imp_mem_enabled
      (by change 0 < exampleECFreeFiniteMDP.trans 0 1 0; rw [h010]; norm_num)

private theorem exampleECFreeFiniteMDP_enabled_one :
    (0 : Fin 2) ∈ exampleECFreeFiniteMDP.enabled 1 := by
  obtain ⟨_, _, _, _, h102⟩ := exampleECFreeFiniteMDP_trans_eq
  exact exampleECFreeFiniteMDP.trans_pos_imp_mem_enabled (by rw [h102]; norm_num)

/-- A non-memoryless history-dependent scheduler on `exampleECFreeFiniteMDP` selecting action `1`
at state `0` on length-zero histories and action `0` otherwise. -/
@[expose] def exampleECFreeHistScheduler : MDPScheduler exampleECFreeFiniteMDP where
  choose h := if h.histLast = 0 ∧ h.histLength = 0 then PMF.pure 1 else PMF.pure 0
  choose_support h hnt a ha := by
    have h01 : h.histLast = 0 ∨ h.histLast = 1 := by
      have haux : ∀ s : Fin 3, ¬ exampleECFreeFiniteMDP.IsMDPTerminal s → s = 0 ∨ s = 1 := by
        intro s hs; fin_cases s <;> simp [exampleECFreeFiniteMDP_isTerminal_two] at hs ⊢
      exact haux h.histLast hnt
    rcases h01 with h0 | h1
    · rw [h0]; exact exampleECFreeFiniteMDP_enabled_zero a
    · simp only [h1, show (1 : Fin 3) ≠ 0 by decide, false_and, ↓reduceIte] at ha
      have ha0 : a = 0 := by by_contra hne; simp [PMF.pure_apply, hne] at ha
      rw [h1, ha0]; exact exampleECFreeFiniteMDP_enabled_one

/-- `exampleECFreeHistScheduler` is genuinely history-dependent (not memoryless). -/
theorem exampleECFreeHistScheduler_not_isMemoryless :
    ¬ exampleECFreeHistScheduler.IsMemoryless := by
  intro hml
  let h₁ : FiniteHistory (Fin 3) (Fin 2) := FiniteHistory.histSingleton 0
  let h₂ : FiniteHistory (Fin 3) (Fin 2) := h₁.histSnoc 1 0
  have hlast : h₁.histLast = h₂.histLast := by simp [h₁, h₂]
  have hEq := (MDPScheduler.isMemoryless_iff _).mp hml h₁ h₂ hlast
  have hval := congrArg (fun p : PMF (Fin 2) ↦ p 1) hEq
  simp [exampleECFreeHistScheduler, h₁, h₂, PMF.pure_apply] at hval

/-- A memoryless deterministic scheduler on `exampleECFreeFiniteMDP` always selecting action `0`. -/
@[expose] def exampleECFreeZeroScheduler : MDScheduler exampleECFreeFiniteMDP where
  act _ := 0
  act_mem s hnt := by
    fin_cases s
    · exact exampleECFreeFiniteMDP_enabled_zero 0
    · exact exampleECFreeFiniteMDP_enabled_one
    · exact absurd exampleECFreeFiniteMDP_isTerminal_two hnt

/-- Concrete witness of `exists_mrScheduler_eventProb_eventually_terminal_eq` on
`exampleECFreeFiniteMDP` for the non-memoryless scheduler `exampleECFreeHistScheduler`. -/
theorem exists_mrScheduler_exampleECFreeHistScheduler :
    ∃ τ : MRScheduler exampleECFreeFiniteMDP,
      ∀ t : Fin 3, exampleECFreeFiniteMDP.IsMDPTerminal t →
        exampleECFreeFiniteMDP.eventProbInit τ.toScheduler (EnabledFiniteMDP.eventuallyEvent {t}) =
          exampleECFreeFiniteMDP.eventProbInit exampleECFreeHistScheduler
            (EnabledFiniteMDP.eventuallyEvent {t}) :=
  exampleECFreeFiniteMDP.exists_mrScheduler_eventProb_eventually_terminal_eq
    exampleECFreeFiniteMDP_hasNoEndComponents exampleECFreeHistScheduler

/-- Concrete witness of `exists_mrScheduler_convex_comb_terminal` on `exampleECFreeFiniteMDP`
with convex weight `1 / 2`. -/
theorem exists_mrScheduler_convex_comb_exampleECFree :
    ∃ τ : MRScheduler exampleECFreeFiniteMDP,
      ∀ t : Fin 3, exampleECFreeFiniteMDP.IsMDPTerminal t →
        exampleECFreeFiniteMDP.eventProbInit τ.toScheduler (EnabledFiniteMDP.eventuallyEvent {t}) =
          ((1 : ℝ) / 2) *
              exampleECFreeFiniteMDP.eventProbInit exampleECFreeHistScheduler
                (EnabledFiniteMDP.eventuallyEvent {t}) +
            (1 - (1 : ℝ) / 2) *
              exampleECFreeFiniteMDP.eventProbInit exampleECFreeZeroScheduler.toScheduler
                (EnabledFiniteMDP.eventuallyEvent {t}) :=
  exampleECFreeFiniteMDP.exists_mrScheduler_convex_comb_terminal
    exampleECFreeFiniteMDP_hasNoEndComponents exampleECFreeHistScheduler
    exampleECFreeZeroScheduler.toScheduler (by norm_num) (by norm_num)

end Witnesses

end

end ProbabilityTheory
