module

public import PaperLib.Probability.Control.MeanFieldGame.FictitiousPlay

/-!
# Finite-Time Stopping, Guarded Loop Semantics, and Multi-Stage Warm-Start Fictitious Play

Finite-time residual stopping, guarded imperative `while e > δ` execution-trace semantics, and
multi-stage warm-start continuation for Cesàro fictitious play in finite-horizon, discrete-time,
entropy-regularized Markov Mean Field Games (MFGs), building on
`PaperLib.Probability.Control.MeanFieldGame.FictitiousPlay`:

1. **Finite-Time Stopping**: existence of finite stopping steps under convergent residuals,
   `IsLeast` first-passage characterization of `PaperLib.ProbabilityTheory.fictitiousPlayStopStep`,
   strict lower bounds prior to stopping, zero-step characterization, discrete-flow preservation,
   and residual accuracy `≤ δ`.
2. **Guarded Loop-Trace Semantics**: concrete `while e > δ` loop state, guarded body, and trace
   invariants for `k ≤ stopStep + 1`, stationarity at `stopStep + 1` under stopping existence,
   counter `.stepIdx = stopStep + 2` (`= 2` iff `stopStep = 0`), and `algorithm1Output`
   equivalence.
3. **Multi-Stage Warm-Start Continuation**: list-indexed tolerance schedules `tols : List ℝ`,
   stagewise flows and handoff identities, final residual bounds `≤ δ_last`, and specializations to
   monotone $L^1$-Lipschitz entropic MFGs and symmetric PSD bilinear kernel couplings.
4. **Two-State Non-Vacuity and Sharpness Witnesses**: `[Nontrivial]` `Fin 2` congestion witnesses
   for multi-step stopping and `[1/2, 1/4]` warm-start (`0 < stopStep`, `.stepIdx > 2`), zero-step
   stopping at `δ = 1` (`stopStep = 0`, `.stepIdx = 2`), and sharpness against `δ < 0`.

## Main declarations

- `PaperLib.ProbabilityTheory.exists_flowL1Residual_le`,
  `PaperLib.ProbabilityTheory.fictitiousPlayStopStep`,
  `PaperLib.ProbabilityTheory.isLeast_fictitiousPlayStopStep`,
  `PaperLib.ProbabilityTheory.gt_of_lt_fictitiousPlayStopStep`,
  `PaperLib.ProbabilityTheory.lt_fictitiousPlayStopStep_iff`,
  `PaperLib.ProbabilityTheory.fictitiousPlayStopStep_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.fictitiousPlayStopStep_eq_zero_of_fixedPt`,
  `PaperLib.ProbabilityTheory.fictitiousPlayStop`,
  `PaperLib.ProbabilityTheory.isDiscreteFlow_fictitiousPlayStop`,
  `PaperLib.ProbabilityTheory.flowL1Residual_fictitiousPlayStop_le`,
  `PaperLib.ProbabilityTheory.flowL1Residual_fictitiousPlayStop_le_of_tendsto`.
- `PaperLib.ProbabilityTheory.Algorithm1State`,
  `PaperLib.ProbabilityTheory.algorithm1Init`,
  `PaperLib.ProbabilityTheory.algorithm1Body`,
  `PaperLib.ProbabilityTheory.algorithm1Trace`,
  `PaperLib.ProbabilityTheory.algorithm1Trace_stepIdx`,
  `PaperLib.ProbabilityTheory.algorithm1Trace_avgFlow`,
  `PaperLib.ProbabilityTheory.algorithm1Trace_prevAvgFlow`,
  `PaperLib.ProbabilityTheory.algorithm1Trace_err`,
  `PaperLib.ProbabilityTheory.algorithm1Trace_err_le`,
  `PaperLib.ProbabilityTheory.algorithm1Trace_eq_of_ge`,
  `PaperLib.ProbabilityTheory.algorithm1Trace_stepIdx_stop`,
  `PaperLib.ProbabilityTheory.algorithm1Trace_stepIdx_stop_eq_two_iff`,
  `PaperLib.ProbabilityTheory.algorithm1Output`,
  `PaperLib.ProbabilityTheory.algorithm1Output_eq_oneIndexedAvg`,
  `PaperLib.ProbabilityTheory.algorithm1Output_eq_fictitiousPlayStop`.
- `PaperLib.ProbabilityTheory.fictitiousPlayWarmStart`,
  `PaperLib.ProbabilityTheory.fictitiousPlayWarmStart_append`,
  `PaperLib.ProbabilityTheory.fictitiousPlayWarmStart_concat`,
  `PaperLib.ProbabilityTheory.isDiscreteFlow_fictitiousPlayWarmStart`,
  `PaperLib.ProbabilityTheory.fictitiousPlayWarmStartStage`,
  `PaperLib.ProbabilityTheory.fictitiousPlayWarmStartStage_succ_of_lt`,
  `PaperLib.ProbabilityTheory.algorithm1Output_fictitiousPlayWarmStartStage_eq`,
  `PaperLib.ProbabilityTheory.flowL1Residual_fictitiousPlayWarmStart_concat_le`,
  `PaperLib.ProbabilityTheory.flowL1Residual_fictitiousPlayWarmStart_le`,
  `PaperLib.ProbabilityTheory.exists_flowL1Residual_fictitiousPlayWarmStartStage_le`,
  `PaperLib.ProbabilityTheory.flowL1Residual_markovEntropicStop_le`,
  `PaperLib.ProbabilityTheory.flowL1Residual_markovEntropicWarmStart_le`,
  `PaperLib.ProbabilityTheory.flowL1Residual_symmPSDKernelStop_le`,
  `PaperLib.ProbabilityTheory.flowL1Residual_symmPSDKernelWarmStart_le`.
- `PaperLib.ProbabilityTheory.exists_fin2_congestion_stop_and_warmStart`,
  `PaperLib.ProbabilityTheory.exists_fin2_congestion_zero_stopStep`,
  `PaperLib.ProbabilityTheory.not_exists_flowL1Residual_le_of_neg`.

## References

- P. Cardaliaguet and S. Hadikhanloo, *Learning in mean field games: the fictitious play*,
  ESAIM: Control, Optimisation and Calculus of Variations **23** (2017), no. 2, 569–591.
- S. Hadikhanloo and F. J. Silva, *Finite mean field games: fictitious play and convergence to a
  first order continuous mean field game*, Journal de Mathématiques Pures et Appliquées **132**
  (2019), 369–397.
- D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  Journal de Mathématiques Pures et Appliquées **93** (2010), no. 3, 308–328 (2009).
- B. Anahtarci, C. D. Kariksiz, and N. Saldi, *Q-learning in regularized mean-field games*,
  Dynamic Games and Applications **13** (2023), 89–117 (2022).
-/

public section

namespace PaperLib.ProbabilityTheory

open Filter
open scoped Topology

/-! ### Finite-Time Residual Stopping for Cesàro Fictitious Play -/

section Stopping

variable {N : ℕ} {S : Fin (N + 1) → Type*} [∀ t, Fintype (S t)]

/-- Whenever the normalized $L^1$ residual along the Cesàro fictitious-play sequence converges to
`0`, for every tolerance `0 < δ` there exists a finite step `n : ℕ` with residual at most `δ`. -/
theorem exists_flowL1Residual_le {br : DiscreteFlow S → DiscreteFlow S} {M₀bar : DiscreteFlow S}
    (htend : Tendsto (fun n : ℕ ↦ flowL1Residual br (fictitiousPlayAvg br M₀bar n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ := by
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend δ hδ
  have hlt := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (flowL1Residual_nonneg br _)] at hlt
  exact ⟨n, hlt.le⟩

/-- First-passage stopping index
`min {n : ℕ | flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ}` when a stopping iterate exists,
defaulting to `0` when no iterate reaches tolerance `δ` (for example when `δ < 0`); domain-valid
accuracy theorems guard with existence or `0 < δ` plus residual convergence. -/
noncomputable def fictitiousPlayStopStep (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) (δ : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ
    then Nat.find h else 0

lemma fictitiousPlayStopStep_def (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) (δ : ℝ) :
    fictitiousPlayStopStep br M₀bar δ =
      @dite ℕ (∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0) := by rfl

/-- If no Cesàro iterate achieves residual at most `δ`, `fictitiousPlayStopStep` defaults to `0`. -/
theorem fictitiousPlayStopStep_of_not_exists {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ}
    (hnot : ¬ ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ) :
    fictitiousPlayStopStep br M₀bar δ = 0 := by
  classical rw [fictitiousPlayStopStep_def, dite_eq_right hnot]

/-- When stopping occurs, `fictitiousPlayStopStep br M₀bar δ` is the least index `n : ℕ` with
`flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ`. -/
theorem isLeast_fictitiousPlayStopStep {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ}
    (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ) :
    IsLeast {n : ℕ | flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ}
      (fictitiousPlayStopStep br M₀bar δ) := by
  classical rw [fictitiousPlayStopStep_def, dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun _ hn ↦ Nat.find_min' hex hn⟩

/-- At `fictitiousPlayStopStep`, the normalized $L^1$ residual is at most `δ` whenever some iterate
reaches tolerance `δ`. -/
theorem flowL1Residual_fictitiousPlayAvg_stopStep_le {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ}
    (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ) :
    flowL1Residual br (fictitiousPlayAvg br M₀bar (fictitiousPlayStopStep br M₀bar δ)) ≤ δ :=
  (isLeast_fictitiousPlayStopStep hex).1

/-- `fictitiousPlayStopStep` is bounded above by any index `n` achieving residual at most `δ`. -/
theorem fictitiousPlayStopStep_le {br : DiscreteFlow S → DiscreteFlow S} {M₀bar : DiscreteFlow S}
    {δ : ℝ} {n : ℕ} (hn : flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ) :
    fictitiousPlayStopStep br M₀bar δ ≤ n :=
  (isLeast_fictitiousPlayStopStep ⟨n, hn⟩).2 hn

/-- Minimality lower bound: for every index `k < fictitiousPlayStopStep br M₀bar δ`, the residual at
step `k` strictly exceeds `δ`. -/
theorem gt_of_lt_fictitiousPlayStopStep {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ} {k : ℕ} (hk : k < fictitiousPlayStopStep br M₀bar δ) :
    δ < flowL1Residual br (fictitiousPlayAvg br M₀bar k) := by
  by_contra hle; exact absurd (fictitiousPlayStopStep_le (not_lt.mp hle)) (not_le.mpr hk)

/-- Exact characterization of `k < fictitiousPlayStopStep br M₀bar δ` when stopping occurs: `k`
strictly precedes `fictitiousPlayStopStep` if and only if every iterate `m ≤ k` has residual
strictly greater than `δ`. -/
theorem lt_fictitiousPlayStopStep_iff {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ}
    (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ) {k : ℕ} :
    k < fictitiousPlayStopStep br M₀bar δ ↔
      ∀ m ≤ k, δ < flowL1Residual br (fictitiousPlayAvg br M₀bar m) := by
  refine ⟨fun hk m hm ↦ gt_of_lt_fictitiousPlayStopStep (lt_of_le_of_lt hm hk), fun hall ↦ ?_⟩
  by_contra hge
  exact lt_irrefl δ
    ((hall _ (not_lt.mp hge)).trans_le (flowL1Residual_fictitiousPlayAvg_stopStep_le hex))

/-- Whenever `flowL1Residual br M₀bar ≤ δ`, `fictitiousPlayStopStep` equals `0`. -/
theorem fictitiousPlayStopStep_eq_zero_of_le {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ} (h0 : flowL1Residual br M₀bar ≤ δ) :
    fictitiousPlayStopStep br M₀bar δ = 0 :=
  Nat.eq_zero_of_le_zero (fictitiousPlayStopStep_le (n := 0) (by simpa using h0))

/-- When stopping occurs, `fictitiousPlayStopStep br M₀bar δ = 0` if and only if
`flowL1Residual br M₀bar ≤ δ`. -/
theorem fictitiousPlayStopStep_eq_zero_iff {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ}
    (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ) :
    fictitiousPlayStopStep br M₀bar δ = 0 ↔ flowL1Residual br M₀bar ≤ δ := by
  refine ⟨fun h0 ↦ ?_, fictitiousPlayStopStep_eq_zero_of_le⟩
  have hle := flowL1Residual_fictitiousPlayAvg_stopStep_le hex
  rwa [h0, fictitiousPlayAvg_zero] at hle

/-- If `M₀bar` is a fixed point `br M₀bar = M₀bar` and `0 ≤ δ`, then
`fictitiousPlayStopStep br M₀bar δ = 0`. -/
theorem fictitiousPlayStopStep_eq_zero_of_fixedPt {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} (hfix : br M₀bar = M₀bar) {δ : ℝ} (hδ : 0 ≤ δ) :
    fictitiousPlayStopStep br M₀bar δ = 0 :=
  fictitiousPlayStopStep_eq_zero_of_le
    (by rw [(flowL1Residual_eq_zero_iff br M₀bar).mpr hfix]; exact hδ)

/-- Stopped Cesàro fictitious-play iterate `M̄^{stopStep}` evaluated at `fictitiousPlayStopStep`. -/
noncomputable def fictitiousPlayStop (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) (δ : ℝ) : DiscreteFlow S :=
  fictitiousPlayAvg br M₀bar (fictitiousPlayStopStep br M₀bar δ)

lemma fictitiousPlayStop_def (br : DiscreteFlow S → DiscreteFlow S) (M₀bar : DiscreteFlow S)
    (δ : ℝ) : fictitiousPlayStop br M₀bar δ =
      fictitiousPlayAvg br M₀bar (fictitiousPlayStopStep br M₀bar δ) := by rfl

/-- When `flowL1Residual br M₀bar ≤ δ`, `fictitiousPlayStop` returns `M₀bar` immediately. -/
theorem fictitiousPlayStop_of_le {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ} (h0 : flowL1Residual br M₀bar ≤ δ) :
    fictitiousPlayStop br M₀bar δ = M₀bar := by
  rw [fictitiousPlayStop_def, fictitiousPlayStopStep_eq_zero_of_le h0, fictitiousPlayAvg_zero]

/-- If `br M₀bar = M₀bar`, `fictitiousPlayStop` returns `M₀bar` for every `δ : ℝ`. -/
theorem fictitiousPlayStop_of_fixedPt {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} (hfix : br M₀bar = M₀bar) (δ : ℝ) :
    fictitiousPlayStop br M₀bar δ = M₀bar := by
  rw [fictitiousPlayStop_def, fictitiousPlayAvg_of_fixedPt hfix]

/-- `fictitiousPlayStop` preserves `IsDiscreteFlow` whenever `br` preserves `IsDiscreteFlow`. -/
theorem isDiscreteFlow_fictitiousPlayStop {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀bar : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀bar) (δ : ℝ) :
    IsDiscreteFlow (fictitiousPlayStop br M₀bar δ) :=
  isDiscreteFlow_fictitiousPlayAvg hbr hM₀ _

/-- Whenever some Cesàro iterate achieves residual at most `δ`, `fictitiousPlayStop` satisfies
`flowL1Residual br (fictitiousPlayStop br M₀bar δ) ≤ δ`. -/
theorem flowL1Residual_fictitiousPlayStop_le {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} {δ : ℝ}
    (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ) :
    flowL1Residual br (fictitiousPlayStop br M₀bar δ) ≤ δ :=
  flowL1Residual_fictitiousPlayAvg_stopStep_le hex

/-- Whenever the Cesàro residual converges to `0` and `0 < δ`, `fictitiousPlayStop` satisfies
`flowL1Residual br (fictitiousPlayStop br M₀bar δ) ≤ δ`. -/
theorem flowL1Residual_fictitiousPlayStop_le_of_tendsto {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S}
    (htend : Tendsto (fun n : ℕ ↦ flowL1Residual br (fictitiousPlayAvg br M₀bar n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : flowL1Residual br (fictitiousPlayStop br M₀bar δ) ≤ δ :=
  flowL1Residual_fictitiousPlayStop_le (exists_flowL1Residual_le htend hδ)

end Stopping

/-! ### Imperative `while e > δ` Loop-Trace Semantics -/

section Algorithm1StateInit

variable {N : ℕ} {S : Fin (N + 1) → Type*}

/-- Concrete execution state of the residual-guarded Cesàro fictitious-play loop (`while e > δ`):
carries the residual variable `err` (`e`), the one-based loop counter `stepIdx` (`n`), the current
Cesàro average `avgFlow` (`M̄ⁿ`), and the preceding Cesàro average `prevAvgFlow` (`M̄ⁿ⁻¹`) returned
upon loop termination (`return M̄^(n-1)`). -/
@[ext]
structure Algorithm1State (S : Fin (N + 1) → Type*) where
  /-- Current normalized $L^1$ residual `e`. -/
  err : ℝ
  /-- Current one-based loop counter `n`. -/
  stepIdx : ℕ
  /-- Current Cesàro average `M̄ⁿ` entering the next residual test. -/
  avgFlow : DiscreteFlow S
  /-- Preceding Cesàro average `M̄ⁿ⁻¹` returned when the `while` condition fails. -/
  prevAvgFlow : DiscreteFlow S

lemma Algorithm1State.mk_err (e : ℝ) (n : ℕ) (avg prev : DiscreteFlow S) :
    (Algorithm1State.mk e n avg prev).err = e := by rfl

lemma Algorithm1State.mk_stepIdx (e : ℝ) (n : ℕ) (avg prev : DiscreteFlow S) :
    (Algorithm1State.mk e n avg prev).stepIdx = n := by rfl

lemma Algorithm1State.mk_avgFlow (e : ℝ) (n : ℕ) (avg prev : DiscreteFlow S) :
    (Algorithm1State.mk e n avg prev).avgFlow = avg := by rfl

lemma Algorithm1State.mk_prevAvgFlow (e : ℝ) (n : ℕ) (avg prev : DiscreteFlow S) :
    (Algorithm1State.mk e n avg prev).prevAvgFlow = prev := by rfl

/-- Initial state `(e, n, M̄¹, M̄⁰) = (δ + 1, 1, M₀, M₀)` prior to entering `while e > δ`. -/
def algorithm1Init (M₀ : DiscreteFlow S) (δ : ℝ) : Algorithm1State S := ⟨δ + 1, 1, M₀, M₀⟩

lemma algorithm1Init_def (M₀ : DiscreteFlow S) (δ : ℝ) :
    algorithm1Init M₀ δ = ⟨δ + 1, 1, M₀, M₀⟩ := by rfl

@[simp, grind =] lemma algorithm1Init_err (M₀ : DiscreteFlow S) (δ : ℝ) :
    (algorithm1Init M₀ δ).err = δ + 1 := by rfl

@[simp, grind =] lemma algorithm1Init_stepIdx (M₀ : DiscreteFlow S) (δ : ℝ) :
    (algorithm1Init M₀ δ).stepIdx = 1 := by rfl

@[simp, grind =] lemma algorithm1Init_avgFlow (M₀ : DiscreteFlow S) (δ : ℝ) :
    (algorithm1Init M₀ δ).avgFlow = M₀ := by rfl

@[simp, grind =] lemma algorithm1Init_prevAvgFlow (M₀ : DiscreteFlow S) (δ : ℝ) :
    (algorithm1Init M₀ δ).prevAvgFlow = M₀ := by rfl

end Algorithm1StateInit

section Algorithm1Trace

variable {N : ℕ} {S : Fin (N + 1) → Type*} [∀ t, Fintype (S t)]

/-- Guarded step of `while e > δ`: when `δ < st.err`, computes `M^(n+1) = br (M̄ⁿ)`, sets
`e ← flowL1Residual br (M̄ⁿ)`, updates `M̄^(n+1) = (n / (n + 1)) • M̄ⁿ + (1 / (n + 1)) • M^(n+1)`
while saving `prevAvgFlow ← M̄ⁿ`, and increments `n ← n + 1`; when `st.err ≤ δ`, leaves `st`
unchanged. -/
noncomputable def algorithm1Body (br : DiscreteFlow S → DiscreteFlow S) (δ : ℝ)
    (st : Algorithm1State S) : Algorithm1State S := by
  classical
  exact if δ < st.err then
    { err := flowL1Residual br st.avgFlow
      stepIdx := st.stepIdx + 1
      avgFlow := ((st.stepIdx : ℝ) / (st.stepIdx + 1 : ℝ)) • st.avgFlow +
        (1 / (st.stepIdx + 1 : ℝ)) • br st.avgFlow
      prevAvgFlow := st.avgFlow }
  else st

lemma algorithm1Body_def (br : DiscreteFlow S → DiscreteFlow S) (δ : ℝ) (st : Algorithm1State S) :
    algorithm1Body br δ st = @ite _ (δ < st.err) (Classical.propDecidable _)
      { err := flowL1Residual br st.avgFlow, stepIdx := st.stepIdx + 1
        avgFlow := ((st.stepIdx : ℝ) / (st.stepIdx + 1 : ℝ)) • st.avgFlow +
          (1 / (st.stepIdx + 1 : ℝ)) • br st.avgFlow, prevAvgFlow := st.avgFlow } st := by rfl

@[simp, grind =] lemma algorithm1Body_of_lt (br : DiscreteFlow S → DiscreteFlow S) {δ : ℝ}
    {st : Algorithm1State S} (h : δ < st.err) :
    algorithm1Body br δ st =
      { err := flowL1Residual br st.avgFlow, stepIdx := st.stepIdx + 1
        avgFlow := ((st.stepIdx : ℝ) / (st.stepIdx + 1 : ℝ)) • st.avgFlow +
          (1 / (st.stepIdx + 1 : ℝ)) • br st.avgFlow, prevAvgFlow := st.avgFlow } := by
  classical rw [algorithm1Body_def, ite_eq_left h]

@[simp, grind =] lemma algorithm1Body_of_le (br : DiscreteFlow S → DiscreteFlow S) {δ : ℝ}
    {st : Algorithm1State S} (h : st.err ≤ δ) : algorithm1Body br δ st = st := by
  classical rw [algorithm1Body_def, ite_eq_right (not_lt.mpr h)]

/-- Execution trace of the guarded `while e > δ` loop starting from `algorithm1Init M₀ δ`. -/
noncomputable def algorithm1Trace (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) : ℕ → Algorithm1State S
  | 0 => algorithm1Init M₀ δ
  | k + 1 => algorithm1Body br δ (algorithm1Trace br M₀ δ k)

@[simp, grind =] lemma algorithm1Trace_zero (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) : algorithm1Trace br M₀ δ 0 = algorithm1Init M₀ δ := by rfl

lemma algorithm1Trace_succ (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S) (δ : ℝ)
    (k : ℕ) : algorithm1Trace br M₀ δ (k + 1) =
      algorithm1Body br δ (algorithm1Trace br M₀ δ k) := by rfl

lemma algorithm1Trace_def (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S) (δ : ℝ)
    (k : ℕ) : algorithm1Trace br M₀ δ k = match k with
      | 0 => algorithm1Init M₀ δ
      | m + 1 => algorithm1Body br δ (algorithm1Trace br M₀ δ m) := by cases k <;> rfl

private lemma algorithm1Trace_succ_eq_mk (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) :
    ∀ {m : ℕ}, m ≤ fictitiousPlayStopStep br M₀ δ →
      algorithm1Trace br M₀ δ (m + 1) =
        { err := flowL1Residual br (fictitiousPlayAvg br M₀ m), stepIdx := m + 2
          avgFlow := fictitiousPlayAvg br M₀ (m + 1), prevAvgFlow := fictitiousPlayAvg br M₀ m }
  | 0, _ => by
    have hlt : δ < (algorithm1Init M₀ δ).err := by simp
    rw [algorithm1Trace_succ, algorithm1Trace_zero, algorithm1Body_of_lt br hlt]
    ext : 1
    · simp
    · rfl
    · dsimp only
      rw [algorithm1Init_stepIdx, algorithm1Init_avgFlow, fictitiousPlayAvg_succ,
        fictitiousPlayAvg_zero]
      norm_num
    · simp
  | m + 1, hm => by
    have ih := algorithm1Trace_succ_eq_mk br M₀ δ (Nat.le_of_succ_le hm)
    have hlt : δ < (algorithm1Trace br M₀ δ (m + 1)).err := by
      rw [ih]; exact gt_of_lt_fictitiousPlayStopStep (Nat.lt_of_succ_le hm)
    rw [algorithm1Trace_succ, algorithm1Body_of_lt br hlt, ih]
    ext : 1
    · rfl
    · rfl
    · dsimp only
      have hc1 : ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + 1) =
          (((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 2) := by push_cast; ring
      have hc2 : (1 : ℝ) / (((m + 2 : ℕ) : ℝ) + 1) = 1 / (((m + 1 : ℕ) : ℝ) + 2) := by
        push_cast; ring
      rw [hc1, hc2, ← fictitiousPlayAvg_succ]
    · rfl

/-- Loop invariant for `.stepIdx`: for `k ≤ fictitiousPlayStopStep br M₀ δ + 1`, the one-based
counter after `k` guarded loop bodies equals `k + 1`. -/
theorem algorithm1Trace_stepIdx (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S)
    (δ : ℝ) {k : ℕ} (hk : k ≤ fictitiousPlayStopStep br M₀ δ + 1) :
    (algorithm1Trace br M₀ δ k).stepIdx = k + 1 := by
  cases k with
  | zero => simp
  | succ m => rw [algorithm1Trace_succ_eq_mk br M₀ δ (Nat.succ_le_succ_iff.mp hk)]

/-- Loop invariant for `.avgFlow`: for `k ≤ fictitiousPlayStopStep br M₀ δ + 1`, the current Cesàro
flow after `k` guarded loop bodies equals `fictitiousPlayAvg br M₀ k`. -/
theorem algorithm1Trace_avgFlow (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S)
    (δ : ℝ) {k : ℕ} (hk : k ≤ fictitiousPlayStopStep br M₀ δ + 1) :
    (algorithm1Trace br M₀ δ k).avgFlow = fictitiousPlayAvg br M₀ k := by
  cases k with
  | zero => simp
  | succ m => rw [algorithm1Trace_succ_eq_mk br M₀ δ (Nat.succ_le_succ_iff.mp hk)]

/-- One-indexed form of `algorithm1Trace_avgFlow` for `k ≤ fictitiousPlayStopStep br M₀ δ + 1`. -/
theorem algorithm1Trace_avgFlow_eq_oneIndexed (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) {k : ℕ} (hk : k ≤ fictitiousPlayStopStep br M₀ δ + 1) :
    (algorithm1Trace br M₀ δ k).avgFlow = fictitiousPlayOneIndexedAvg br M₀ (k + 1) := by
  rw [algorithm1Trace_avgFlow br M₀ δ hk, fictitiousPlayOneIndexedAvg_succ]

/-- Loop invariant for `.prevAvgFlow`: for `k ≤ fictitiousPlayStopStep br M₀ δ + 1`, the saved
preceding flow after `k` guarded loop bodies equals `fictitiousPlayOneIndexedAvg br M₀ k`. -/
theorem algorithm1Trace_prevAvgFlow (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S)
    (δ : ℝ) {k : ℕ} (hk : k ≤ fictitiousPlayStopStep br M₀ δ + 1) :
    (algorithm1Trace br M₀ δ k).prevAvgFlow = fictitiousPlayOneIndexedAvg br M₀ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [algorithm1Trace_succ_eq_mk br M₀ δ (Nat.succ_le_succ_iff.mp hk),
      fictitiousPlayOneIndexedAvg_succ]

/-- Loop invariant for `.err`: for `m ≤ fictitiousPlayStopStep br M₀ δ`, the residual variable after
`m + 1` guarded loop bodies equals `flowL1Residual br (fictitiousPlayAvg br M₀ m)`. -/
theorem algorithm1Trace_err (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S) (δ : ℝ)
    {m : ℕ} (hm : m ≤ fictitiousPlayStopStep br M₀ δ) :
    (algorithm1Trace br M₀ δ (m + 1)).err = flowL1Residual br (fictitiousPlayAvg br M₀ m) := by
  rw [algorithm1Trace_succ_eq_mk br M₀ δ hm]

/-- One-indexed form of `algorithm1Trace_err` for `1 ≤ k ≤ fictitiousPlayStopStep br M₀ δ + 1`. -/
theorem algorithm1Trace_err_eq_oneIndexed (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ fictitiousPlayStopStep br M₀ δ + 1) :
    (algorithm1Trace br M₀ δ k).err = flowL1Residual br (fictitiousPlayOneIndexedAvg br M₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1)
  rw [algorithm1Trace_err br M₀ δ (Nat.succ_le_succ_iff.mp hk), fictitiousPlayOneIndexedAvg_succ]

/-- When stopping occurs, `.err ≤ δ` after `fictitiousPlayStopStep br M₀ δ + 1` guarded steps. -/
theorem algorithm1Trace_err_le {br : DiscreteFlow S → DiscreteFlow S} {M₀ : DiscreteFlow S} {δ : ℝ}
    (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀ n) ≤ δ) :
    (algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)).err ≤ δ := by
  rw [algorithm1Trace_err br M₀ δ le_rfl]; exact flowL1Residual_fictitiousPlayAvg_stopStep_le hex

/-- Convergent-residual specialization of `algorithm1Trace_err_le` for `0 < δ`. -/
theorem algorithm1Trace_err_le_of_tendsto {br : DiscreteFlow S → DiscreteFlow S}
    {M₀ : DiscreteFlow S}
    (htend : Tendsto (fun n : ℕ ↦ flowL1Residual br (fictitiousPlayAvg br M₀ n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    (algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)).err ≤ δ :=
  algorithm1Trace_err_le (exists_flowL1Residual_le htend hδ)

/-- Once `fictitiousPlayStopStep br M₀ δ + 1` steps have executed, `algorithm1Body` leaves the
halting state unchanged whenever stopping occurs. -/
theorem algorithm1Body_trace_stop {br : DiscreteFlow S → DiscreteFlow S} {M₀ : DiscreteFlow S}
    {δ : ℝ} (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀ n) ≤ δ) :
    algorithm1Body br δ (algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)) =
      algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1) :=
  algorithm1Body_of_le br (algorithm1Trace_err_le hex)

/-- Exact halting of `algorithm1Trace`: when stopping occurs, the trace is stationary at
`fictitiousPlayStopStep br M₀ δ + 1` for all `k ≥ fictitiousPlayStopStep br M₀ δ + 1`. -/
theorem algorithm1Trace_eq_of_ge {br : DiscreteFlow S → DiscreteFlow S} {M₀ : DiscreteFlow S}
    {δ : ℝ} (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀ n) ≤ δ)
    {k : ℕ} (hk : fictitiousPlayStopStep br M₀ δ + 1 ≤ k) :
    algorithm1Trace br M₀ δ k = algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, algorithm1Trace_succ, ih, algorithm1Body_trace_stop hex]

/-- At step `fictitiousPlayStopStep br M₀ δ + 1`, `.stepIdx` equals
`fictitiousPlayStopStep br M₀ δ + 2`. This step is a genuine halting state (stationary under
`algorithm1Body`) only under a stopping-existence hypothesis
`∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀ n) ≤ δ` (see `algorithm1Trace_eq_of_ge`). -/
theorem algorithm1Trace_stepIdx_stop (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S)
    (δ : ℝ) : (algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)).stepIdx =
      fictitiousPlayStopStep br M₀ δ + 2 :=
  algorithm1Trace_stepIdx br M₀ δ le_rfl

/-- At step `fictitiousPlayStopStep br M₀ δ + 1`, `.stepIdx` equals `2` if and only if
`fictitiousPlayStopStep br M₀ δ = 0` (corresponding to halting after one body execution when
stopping occurs; see `algorithm1Trace_eq_of_ge`). -/
theorem algorithm1Trace_stepIdx_stop_eq_two_iff (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) :
    (algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)).stepIdx = 2 ↔
      fictitiousPlayStopStep br M₀ δ = 0 := by
  rw [algorithm1Trace_stepIdx_stop]; omega

/-- Whenever `flowL1Residual br M₀ ≤ δ`, the `while` body executes once and halts at `n = 2`. -/
theorem algorithm1Trace_stepIdx_stop_of_le {br : DiscreteFlow S → DiscreteFlow S}
    {M₀ : DiscreteFlow S} {δ : ℝ} (h0 : flowL1Residual br M₀ ≤ δ) :
    (algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)).stepIdx = 2 :=
  (algorithm1Trace_stepIdx_stop_eq_two_iff br M₀ δ).mpr (fictitiousPlayStopStep_eq_zero_of_le h0)

/-- Output flow of the residual-guarded fictitious-play loop, extracted from `.prevAvgFlow` at
step `fictitiousPlayStopStep br M₀ δ + 1`. This is the genuine halting return value `M̄^(n-1)`
only under a stopping-existence hypothesis
`∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀ n) ≤ δ` (see `algorithm1Trace_eq_of_ge`);
otherwise it defaults to `M₀` via `fictitiousPlayStopStep_of_not_exists`. -/
noncomputable def algorithm1Output (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S)
    (δ : ℝ) : DiscreteFlow S :=
  (algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)).prevAvgFlow

lemma algorithm1Output_def (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S) (δ : ℝ) :
    algorithm1Output br M₀ δ =
      (algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)).prevAvgFlow := by rfl

/-- `algorithm1Output` literally implements `return M̄^(n-1)` in terms of `n = st.stepIdx`. -/
theorem algorithm1Output_eq_oneIndexedAvg (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) :
    algorithm1Output br M₀ δ = fictitiousPlayOneIndexedAvg br M₀
      ((algorithm1Trace br M₀ δ (fictitiousPlayStopStep br M₀ δ + 1)).stepIdx - 1) := by
  rw [algorithm1Output_def, algorithm1Trace_prevAvgFlow br M₀ δ le_rfl,
    algorithm1Trace_stepIdx_stop]; rfl

/-- Exact output equivalence: `algorithm1Output br M₀ δ` equals `fictitiousPlayStop br M₀ δ`. -/
theorem algorithm1Output_eq_fictitiousPlayStop (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) : algorithm1Output br M₀ δ = fictitiousPlayStop br M₀ δ := by
  rw [algorithm1Output_def, algorithm1Trace_prevAvgFlow br M₀ δ le_rfl,
    fictitiousPlayOneIndexedAvg_succ, fictitiousPlayStop_def]

/-- `algorithm1Output` preserves `IsDiscreteFlow` whenever `br` preserves `IsDiscreteFlow`. -/
theorem isDiscreteFlow_algorithm1Output {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M)) {M₀ : DiscreteFlow S}
    (hM₀ : IsDiscreteFlow M₀) (δ : ℝ) : IsDiscreteFlow (algorithm1Output br M₀ δ) := by
  rw [algorithm1Output_eq_fictitiousPlayStop]; exact isDiscreteFlow_fictitiousPlayStop hbr hM₀ δ

/-- Residual bound `flowL1Residual br (algorithm1Output br M₀ δ) ≤ δ` when stopping occurs. -/
theorem flowL1Residual_algorithm1Output_le {br : DiscreteFlow S → DiscreteFlow S}
    {M₀ : DiscreteFlow S} {δ : ℝ}
    (hex : ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀ n) ≤ δ) :
    flowL1Residual br (algorithm1Output br M₀ δ) ≤ δ := by
  rw [algorithm1Output_eq_fictitiousPlayStop]; exact flowL1Residual_fictitiousPlayStop_le hex

/-- Residual bound `flowL1Residual br (algorithm1Output br M₀ δ) ≤ δ` when the Cesàro residual
converges to `0` and `0 < δ`. -/
theorem flowL1Residual_algorithm1Output_le_of_tendsto {br : DiscreteFlow S → DiscreteFlow S}
    {M₀ : DiscreteFlow S}
    (htend : Tendsto (fun n : ℕ ↦ flowL1Residual br (fictitiousPlayAvg br M₀ n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : flowL1Residual br (algorithm1Output br M₀ δ) ≤ δ :=
  flowL1Residual_algorithm1Output_le (exists_flowL1Residual_le htend hδ)

end Algorithm1Trace

/-! ### Multi-Stage Warm-Start Continuation -/

section WarmStart

variable {N : ℕ} {S : Fin (N + 1) → Type*} [∀ t, Fintype (S t)]

/-- Multi-stage warm-start Cesàro fictitious play across a list of stopping tolerances
`tols : List ℝ` (such as `[0.1, 0.01, 0.001]`): each stage initializes `fictitiousPlayStop` from the
approximate equilibrium returned by the previous stage. -/
noncomputable def fictitiousPlayWarmStart (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) : List ℝ → DiscreteFlow S
  | [] => M₀
  | δ :: rest => fictitiousPlayWarmStart br (fictitiousPlayStop br M₀ δ) rest

@[simp, grind =] lemma fictitiousPlayWarmStart_nil (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) : fictitiousPlayWarmStart br M₀ [] = M₀ := by rfl

@[simp, grind =] lemma fictitiousPlayWarmStart_cons (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) (rest : List ℝ) :
    fictitiousPlayWarmStart br M₀ (δ :: rest) =
      fictitiousPlayWarmStart br (fictitiousPlayStop br M₀ δ) rest := by rfl

lemma fictitiousPlayWarmStart_def (br : DiscreteFlow S → DiscreteFlow S) (M₀ : DiscreteFlow S)
    (tols : List ℝ) : fictitiousPlayWarmStart br M₀ tols = match tols with
      | [] => M₀
      | δ :: rest => fictitiousPlayWarmStart br (fictitiousPlayStop br M₀ δ) rest := by
  cases tols <;> rfl

lemma fictitiousPlayWarmStart_singleton (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (δ : ℝ) :
    fictitiousPlayWarmStart br M₀ [δ] = fictitiousPlayStop br M₀ δ := by rfl

/-- Concatenation composition law for `fictitiousPlayWarmStart` over `l₁ ++ l₂`. -/
theorem fictitiousPlayWarmStart_append (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (l₁ l₂ : List ℝ) :
    fictitiousPlayWarmStart br M₀ (l₁ ++ l₂) =
      fictitiousPlayWarmStart br (fictitiousPlayWarmStart br M₀ l₁) l₂ := by
  induction l₁ generalizing M₀ with
  | nil => rfl
  | cons δ _ ih => exact ih (fictitiousPlayStop br M₀ δ)

/-- Appending a final tolerance `δ` runs one `fictitiousPlayStop` stage starting from the warm-start
output of `init`. -/
theorem fictitiousPlayWarmStart_concat (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (init : List ℝ) (δ : ℝ) :
    fictitiousPlayWarmStart br M₀ (init ++ [δ]) =
      fictitiousPlayStop br (fictitiousPlayWarmStart br M₀ init) δ :=
  fictitiousPlayWarmStart_append br M₀ init [δ]

/-- If `M₀` is already a fixed point `br M₀ = M₀`, `fictitiousPlayWarmStart` returns `M₀` for every
tolerance schedule `tols : List ℝ`. -/
theorem fictitiousPlayWarmStart_of_fixedPt {br : DiscreteFlow S → DiscreteFlow S}
    {M₀ : DiscreteFlow S} (hfix : br M₀ = M₀) (tols : List ℝ) :
    fictitiousPlayWarmStart br M₀ tols = M₀ := by
  induction tols generalizing M₀ with
  | nil => rfl
  | cons δ _ ih =>
    rw [fictitiousPlayWarmStart_cons, fictitiousPlayStop_of_fixedPt hfix δ]; exact ih hfix

/-- `fictitiousPlayWarmStart` preserves `IsDiscreteFlow` across any tolerance schedule `tols`. -/
theorem isDiscreteFlow_fictitiousPlayWarmStart {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀ : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀) (tols : List ℝ) :
    IsDiscreteFlow (fictitiousPlayWarmStart br M₀ tols) := by
  induction tols generalizing M₀ with
  | nil => exact hM₀
  | cons δ _ ih => exact ih (isDiscreteFlow_fictitiousPlayStop hbr hM₀ δ)

/-- Intermediate flow entering stage `j : ℕ` (after running `tols.take j`) of a warm-start tolerance
schedule. -/
noncomputable def fictitiousPlayWarmStartStage (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (tols : List ℝ) (j : ℕ) : DiscreteFlow S :=
  fictitiousPlayWarmStart br M₀ (tols.take j)

lemma fictitiousPlayWarmStartStage_def (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (tols : List ℝ) (j : ℕ) :
    fictitiousPlayWarmStartStage br M₀ tols j = fictitiousPlayWarmStart br M₀ (tols.take j) := by
      rfl

@[simp, grind =] lemma fictitiousPlayWarmStartStage_zero (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (tols : List ℝ) : fictitiousPlayWarmStartStage br M₀ tols 0 = M₀ := by rfl

/-- At `j = tols.length`, `fictitiousPlayWarmStartStage` equals `fictitiousPlayWarmStart`. -/
theorem fictitiousPlayWarmStartStage_length (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (tols : List ℝ) :
    fictitiousPlayWarmStartStage br M₀ tols tols.length = fictitiousPlayWarmStart br M₀ tols := by
  rw [fictitiousPlayWarmStartStage_def, List.take_length]

/-- Stage transition identity for `j < tols.length`: stage `j + 1` equals `fictitiousPlayStop` run
at tolerance `tols[j]` starting from stage `j`. -/
theorem fictitiousPlayWarmStartStage_succ_of_lt (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (tols : List ℝ) {j : ℕ} (hj : j < tols.length) :
    fictitiousPlayWarmStartStage br M₀ tols (j + 1) =
      fictitiousPlayStop br (fictitiousPlayWarmStartStage br M₀ tols j) tols[j] := by
  rw [fictitiousPlayWarmStartStage_def, fictitiousPlayWarmStartStage_def, List.take_add_one,
    List.getElem?_eq_getElem hj, Option.toList_some, fictitiousPlayWarmStart_concat]

/-- Stage handoff via `algorithm1Output`: for `j < tols.length`, running the guarded `while` loop at
stage `j` with tolerance `tols[j]` produces the initial flow of stage `j + 1`. -/
theorem algorithm1Output_fictitiousPlayWarmStartStage_eq (br : DiscreteFlow S → DiscreteFlow S)
    (M₀ : DiscreteFlow S) (tols : List ℝ) {j : ℕ} (hj : j < tols.length) :
    algorithm1Output br (fictitiousPlayWarmStartStage br M₀ tols j) tols[j] =
      fictitiousPlayWarmStartStage br M₀ tols (j + 1) := by
  rw [algorithm1Output_eq_fictitiousPlayStop, fictitiousPlayWarmStartStage_succ_of_lt br M₀ tols hj]

/-- `fictitiousPlayWarmStartStage` preserves `IsDiscreteFlow` at every stage index `j : ℕ`. -/
theorem isDiscreteFlow_fictitiousPlayWarmStartStage {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀ : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀) (tols : List ℝ) (j : ℕ) :
    IsDiscreteFlow (fictitiousPlayWarmStartStage br M₀ tols j) :=
  isDiscreteFlow_fictitiousPlayWarmStart hbr hM₀ (tols.take j)

section Convergent

variable {br : DiscreteFlow S → DiscreteFlow S}
  (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
  (htend : ∀ M, IsDiscreteFlow M →
    Tendsto (fun n : ℕ ↦ flowL1Residual br (fictitiousPlayAvg br M n)) atTop (𝓝 0))
  {M₀ : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀)

include hbr htend hM₀

/-- Multi-stage warm-start residual guarantee on `init ++ [δ_last]`: if `br` preserves admissible
flows and the Cesàro residual converges to `0` from every admissible flow, then for any prefix
schedule `init : List ℝ` and final tolerance `0 < δ_last`, the warm-start output satisfies
`flowL1Residual br (fictitiousPlayWarmStart br M₀ (init ++ [δ_last])) ≤ δ_last`. -/
theorem flowL1Residual_fictitiousPlayWarmStart_concat_le (init : List ℝ) {δ_last : ℝ}
    (hδ : 0 < δ_last) :
    flowL1Residual br (fictitiousPlayWarmStart br M₀ (init ++ [δ_last])) ≤ δ_last := by
  rw [fictitiousPlayWarmStart_concat]
  exact flowL1Residual_fictitiousPlayStop_le_of_tendsto
    (htend _ (isDiscreteFlow_fictitiousPlayWarmStart hbr hM₀ init)) hδ

/-- Multi-stage warm-start residual guarantee in `List.getLast?` form: whenever
`tols.getLast? = some δ_last` with `0 < δ_last`, the warm-start output achieves normalized $L^1$
residual at most `δ_last`. -/
theorem flowL1Residual_fictitiousPlayWarmStart_le {tols : List ℝ} {δ_last : ℝ}
    (htols : tols.getLast? = some δ_last) (hδ : 0 < δ_last) :
    flowL1Residual br (fictitiousPlayWarmStart br M₀ tols) ≤ δ_last := by
  have hne : tols ≠ [] := by rintro rfl; simp at htols
  have hlast : tols.getLast hne = δ_last :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans htols)
  rw [← List.dropLast_append_getLast hne, hlast]
  exact flowL1Residual_fictitiousPlayWarmStart_concat_le hbr htend hM₀ tols.dropLast hδ

/-- Stagewise finite-time stopping: for every stage `j < tols.length` with `0 < tols[j]`, there
exists `n : ℕ` at which the Cesàro residual starting from `fictitiousPlayWarmStartStage ... j` is at
most `tols[j]`. -/
theorem exists_flowL1Residual_fictitiousPlayWarmStartStage_le {tols : List ℝ} {j : ℕ}
    (hj : j < tols.length) (hδ : 0 < tols[j]) :
    ∃ n : ℕ, flowL1Residual br
      (fictitiousPlayAvg br (fictitiousPlayWarmStartStage br M₀ tols j) n) ≤ tols[j] :=
  exists_flowL1Residual_le (htend _ (isDiscreteFlow_fictitiousPlayWarmStartStage hbr hM₀ tols j)) hδ

/-- Stagewise residual accuracy: for `j < tols.length` with `0 < tols[j]`, stage `j + 1` achieves
residual at most `tols[j]`. -/
theorem flowL1Residual_fictitiousPlayWarmStartStage_succ_le {tols : List ℝ} {j : ℕ}
    (hj : j < tols.length) (hδ : 0 < tols[j]) :
    flowL1Residual br (fictitiousPlayWarmStartStage br M₀ tols (j + 1)) ≤ tols[j] := by
  rw [fictitiousPlayWarmStartStage_succ_of_lt br M₀ tols hj]
  exact flowL1Residual_fictitiousPlayStop_le
    (exists_flowL1Residual_fictitiousPlayWarmStartStage_le hbr htend hM₀ hj hδ)

/-- Guarded `while` loop halting residual bound at stage `j < tols.length` when `0 < tols[j]`. -/
theorem algorithm1Trace_err_fictitiousPlayWarmStartStage_le {tols : List ℝ} {j : ℕ}
    (hj : j < tols.length) (hδ : 0 < tols[j]) :
    (algorithm1Trace br (fictitiousPlayWarmStartStage br M₀ tols j) tols[j]
      (fictitiousPlayStopStep br (fictitiousPlayWarmStartStage br M₀ tols j) tols[j] + 1)).err ≤
      tols[j] :=
  algorithm1Trace_err_le (exists_flowL1Residual_fictitiousPlayWarmStartStage_le hbr htend hM₀ hj hδ)

end Convergent

end WarmStart

/-! ### Specializations to Entropy-Regularized Markov MFGs -/

section EntropicWarmStart

variable {N : ℕ} {S : Fin (N + 1) → Type*} {A : (t : Fin N) → S t.castSucc → Type*}
  [∀ t, Fintype (S t)] [∀ t x, Fintype (A t x)] [∀ t x, Nonempty (A t x)]

section MonotoneLipschitz

variable {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
  (hP : IsMarkovTransitionKernel P)
  (actionCost : (t : Fin N) → (x : S t.castSucc) → A t x → ℝ)
  (couplingCost : (t : Fin N) → (S t.castSucc → ℝ) → S t.castSucc → ℝ)
  (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)
  (hmono_c : ∀ (t : Fin N) (μ ν : S t.castSucc → ℝ),
    μ ∈ discreteSimplex (S t.castSucc) → ν ∈ discreteSimplex (S t.castSucc) →
      0 ≤ ∑ x : S t.castSucc, (μ x - ν x) * (couplingCost t μ x - couplingCost t ν x))
  (hmono_g : ∀ (μ ν : S (Fin.last N) → ℝ),
    μ ∈ discreteSimplex (S (Fin.last N)) → ν ∈ discreteSimplex (S (Fin.last N)) →
      0 ≤ ∑ x : S (Fin.last N), (μ x - ν x) * (termCost μ x - termCost ν x))
  (hlip_c : ∀ (t : Fin N) (x : S t.castSucc), ∃ K : ℝ, 0 ≤ K ∧
    ∀ (μ : S t.castSucc → ℝ), μ ∈ discreteSimplex (S t.castSucc) →
    ∀ (ν : S t.castSucc → ℝ), ν ∈ discreteSimplex (S t.castSucc) →
      |couplingCost t μ x - couplingCost t ν x| ≤ K * ∑ y : S t.castSucc, |μ y - ν y|)
  (hlip_g : ∀ (x : S (Fin.last N)), ∃ K : ℝ, 0 ≤ K ∧
    ∀ (μ : S (Fin.last N) → ℝ), μ ∈ discreteSimplex (S (Fin.last N)) →
    ∀ (ν : S (Fin.last N) → ℝ), ν ∈ discreteSimplex (S (Fin.last N)) →
      |termCost μ x - termCost ν x| ≤ K * ∑ y : S (Fin.last N), |μ y - ν y|)
  {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))

include hP hmono_c hmono_g hlip_c hlip_g hε hM₀

/-- Single-stage finite-time residual bound `≤ δ` for `fictitiousPlayStop` applied to
`markovEntropicBestResponse` under separable Lasry–Lions monotone and $L^1$-Lipschitz costs at
temperature `0 < ε`. -/
theorem flowL1Residual_markovEntropicStop_le
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) {δ : ℝ} (hδ : 0 < δ) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let br := markovEntropicBestResponse P run termCost ε M₀
    flowL1Residual br (fictitiousPlayStop br M₀bar δ) ≤ δ :=
  flowL1Residual_fictitiousPlayStop_le_of_tendsto
    (tendsto_flowL1Residual_markovEntropicBestResponse hP actionCost couplingCost termCost
      hmono_c hmono_g hlip_c hlip_g hε hM₀ hM₀bar) hδ

/-- Multi-stage warm-start residual guarantee `≤ δ_last` for `markovEntropicBestResponse` under
separable Lasry–Lions monotone and $L^1$-Lipschitz running and terminal costs at `0 < ε`. -/
theorem flowL1Residual_markovEntropicWarmStart_le
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar)
    {tols : List ℝ} {δ_last : ℝ} (htols : tols.getLast? = some δ_last) (hδ : 0 < δ_last) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let br := markovEntropicBestResponse P run termCost ε M₀
    flowL1Residual br (fictitiousPlayWarmStart br M₀bar tols) ≤ δ_last :=
  flowL1Residual_fictitiousPlayWarmStart_le
    (fun M _ ↦ isDiscreteFlow_markovEntropicBestResponse hP _ termCost ε hM₀ M)
    (fun _ hM ↦ tendsto_flowL1Residual_markovEntropicBestResponse hP actionCost couplingCost
      termCost hmono_c hmono_g hlip_c hlip_g hε hM₀ hM)
    hM₀bar htols hδ

end MonotoneLipschitz

section SymmPSDKernel

variable {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
  (hP : IsMarkovTransitionKernel P)
  (actionCost : (t : Fin N) → (x : S t.castSucc) → A t x → ℝ)
  (c₀ : (t : Fin N) → S t.castSucc → ℝ) (Kc : (t : Fin N) → S t.castSucc → S t.castSucc → ℝ)
  (g₀ : S (Fin.last N) → ℝ) (Kg : S (Fin.last N) → S (Fin.last N) → ℝ)
  (hpsd_c : ∀ (t : Fin N) (u : S t.castSucc → ℝ),
    0 ≤ ∑ x : S t.castSucc, ∑ y : S t.castSucc, u x * Kc t x y * u y)
  (hpsd_g : ∀ u : S (Fin.last N) → ℝ,
    0 ≤ ∑ x : S (Fin.last N), ∑ y : S (Fin.last N), u x * Kg x y * u y)
  {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))

include hP hpsd_c hpsd_g hε hM₀

/-- Single-stage finite-time residual bound `≤ δ` for symmetric PSD bilinear kernel couplings at
temperature `0 < ε`. -/
theorem flowL1Residual_symmPSDKernelStop_le
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) {δ : ℝ} (hδ : 0 < δ) :
    let run := fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y)
    let term := fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y
    let br := markovEntropicBestResponse P run term ε M₀
    flowL1Residual br (fictitiousPlayStop br M₀bar δ) ≤ δ :=
  flowL1Residual_fictitiousPlayStop_le_of_tendsto
    (tendsto_flowL1Residual_of_symmPSDKernel hP actionCost c₀ Kc g₀ Kg hpsd_c hpsd_g hε hM₀
      hM₀bar) hδ

/-- Multi-stage warm-start residual guarantee `≤ δ_last` for symmetric PSD bilinear kernel
couplings (covering Gaussian mollifier and factored-kernel discretizations) at temperature
`0 < ε`. -/
theorem flowL1Residual_symmPSDKernelWarmStart_le
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar)
    {tols : List ℝ} {δ_last : ℝ} (htols : tols.getLast? = some δ_last) (hδ : 0 < δ_last) :
    let run := fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y)
    let term := fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y
    let br := markovEntropicBestResponse P run term ε M₀
    flowL1Residual br (fictitiousPlayWarmStart br M₀bar tols) ≤ δ_last :=
  flowL1Residual_fictitiousPlayWarmStart_le
    (fun M _ ↦ isDiscreteFlow_markovEntropicBestResponse hP _ _ ε hM₀ M)
    (fun _ hM ↦ tendsto_flowL1Residual_of_symmPSDKernel hP actionCost c₀ Kc g₀ Kg hpsd_c hpsd_g
      hε hM₀ hM)
    hM₀bar htols hδ

end SymmPSDKernel

end EntropicWarmStart

/-! ### Two-State Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev fin2State : Fin 2 → Type := fun _ ↦ Fin 2

private abbrev fin2Action : (t : Fin 1) → fin2State t.castSucc → Type := fun _ _ ↦ Fin 2

private def fin2SwitchKernel : (t : Fin 1) → fin2State t.castSucc → Fin 2 → Fin 2 → ℝ :=
  fun _ _ a y ↦ if y = a then 1 else 0

private def fin2Dirac0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

private def fin2InitFlow : DiscreteFlow fin2State := fun _ ↦ fin2Dirac0

private noncomputable def fin2CongestionBR : DiscreteFlow fin2State → DiscreteFlow fin2State :=
  markovEntropicBestResponse (S := fin2State) (A := fin2Action) fin2SwitchKernel
    (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x) 1 fin2Dirac0

private lemma isMarkov_fin2SwitchKernel :
    IsMarkovTransitionKernel (S := fin2State) (A := fin2Action) fin2SwitchKernel := by
  rw [isMarkovTransitionKernel_iff]
  exact ⟨fun _ _ a y ↦ by dsimp [fin2SwitchKernel]; split_ifs <;> norm_num,
    fun _ _ _ ↦ by simp [fin2SwitchKernel]⟩

private lemma fin2Dirac0_mem_simplex : fin2Dirac0 ∈ discreteSimplex (Fin 2) := by
  rw [mem_discreteSimplex_iff]
  exact ⟨fun i ↦ by dsimp [fin2Dirac0]; split_ifs <;> norm_num, by simp [fin2Dirac0]⟩

private lemma isDiscreteFlow_fin2InitFlow : IsDiscreteFlow fin2InitFlow :=
  isDiscreteFlow_iff.mpr fun _ ↦ fin2Dirac0_mem_simplex

private lemma fin2CongestionBR_one_eq_gibbs (M : DiscreteFlow fin2State) (y : Fin 2) :
    fin2CongestionBR M 1 y = gibbsPolicy 1 (M 1) y := by
  change markovEntropicBestResponse (S := fin2State) (A := fin2Action) fin2SwitchKernel
    (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x) 1 fin2Dirac0 M (0 : Fin 1).succ y = _
  rw [markovEntropicBestResponse_succ]
  have hq (x : Fin 2) :
      markovEntropicQValue (S := fin2State) (A := fin2Action) fin2SwitchKernel
        (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x) 1 M 0 x = fun a ↦ M 1 a + M 0 x := by
    ext a
    rw [markovEntropicQValue_def, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      markovEntropicValue_last, show (Fin.last 1 : Fin 2) = 1 from rfl,
      show (0 : Fin 1).castSucc = 0 from rfl]
    simp [fin2SwitchKernel, add_comm]
  have hpol (x : Fin 2) :
      markovEntropicPolicy (S := fin2State) (A := fin2Action) fin2SwitchKernel
        (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x) 1 M 0 x = gibbsPolicy 1 (M 1) := by
    rw [markovEntropicPolicy_def, hq x, gibbsPolicy_add_const]
  have htr (x : Fin 2) :
      markovEntropicTransition (S := fin2State) (A := fin2Action) fin2SwitchKernel
        (fun _ μ x _ ↦ (0 : ℝ) + μ x) (fun μ x ↦ μ x) 1 M 0 x y = gibbsPolicy 1 (M 1) y := by
    rw [markovEntropicTransition_def, hpol x]; simp [fin2SwitchKernel]
  simp_rw [htr]
  rw [show (0 : Fin 1).castSucc = 0 from rfl, markovEntropicBestResponse_zero]; simp [fin2Dirac0]

private lemma flowL1Residual_fin2CongestionBR_init_eq :
    flowL1Residual fin2CongestionBR fin2InitFlow = 1 / (Real.exp (-1) + 1) := by
  have hden_pos : 0 < Real.exp (-1) + 1 := by linarith [Real.exp_pos (-1)]
  have hbr0 : fin2CongestionBR fin2InitFlow 0 = fin2Dirac0 :=
    markovEntropicBestResponse_zero _ _ _ _ _ _
  have hbr10 : fin2CongestionBR fin2InitFlow 1 0 = Real.exp (-1) / (Real.exp (-1) + 1) := by
    rw [fin2CongestionBR_one_eq_gibbs, gibbsPolicy_apply, Fin.sum_univ_two]
    simp [fin2InitFlow, fin2Dirac0]
  have hbr11 : fin2CongestionBR fin2InitFlow 1 1 = 1 / (Real.exp (-1) + 1) := by
    rw [fin2CongestionBR_one_eq_gibbs, gibbsPolicy_apply, Fin.sum_univ_two]
    simp [fin2InitFlow, fin2Dirac0]
  have ht0 : ∑ x : Fin 2, |fin2CongestionBR fin2InitFlow 0 x - fin2InitFlow 0 x| = 0 := by
    simp [hbr0, fin2InitFlow]
  have ht1 : ∑ x : Fin 2, |fin2CongestionBR fin2InitFlow 1 x - fin2InitFlow 1 x| =
      2 / (Real.exp (-1) + 1) := by
    rw [Fin.sum_univ_two, hbr10, hbr11]
    simp only [fin2InitFlow, fin2Dirac0, ↓reduceIte, one_ne_zero, sub_zero]
    have hsub : Real.exp (-1) / (Real.exp (-1) + 1) - 1 = -(1 / (Real.exp (-1) + 1)) := by
      field_simp [hden_pos.ne']; ring
    rw [hsub, abs_neg, abs_of_pos (div_pos zero_lt_one hden_pos)]; ring
  rw [flowL1Residual_def, Fin.sum_univ_two, ht0, ht1]; ring

private lemma one_half_lt_flowL1Residual_fin2InitFlow :
    (1 / 2 : ℝ) < flowL1Residual fin2CongestionBR fin2InitFlow ∧
      flowL1Residual fin2CongestionBR fin2InitFlow < 1 := by
  rw [flowL1Residual_fin2CongestionBR_init_eq]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith,
    by rw [div_lt_one (by linarith)]; linarith⟩

private lemma tendsto_flowL1Residual_fin2CongestionBR {M : DiscreteFlow fin2State}
    (hM : IsDiscreteFlow M) :
    Tendsto (fun n : ℕ ↦ flowL1Residual fin2CongestionBR (fictitiousPlayAvg fin2CongestionBR M n))
      atTop (𝓝 0) := by
  have hmono : ∀ μ ν : Fin 2 → ℝ, 0 ≤ ∑ x : Fin 2, (μ x - ν x) * (μ x - ν x) :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hlip (x : Fin 2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ μ ∈ discreteSimplex (Fin 2),
      ∀ ν ∈ discreteSimplex (Fin 2), |μ x - ν x| ≤ K * ∑ y : Fin 2, |μ y - ν y| :=
    ⟨1, zero_le_one, fun μ _ ν _ ↦ by
      rw [one_mul]
      exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (μ y - ν y)) (Finset.mem_univ x)⟩
  exact tendsto_flowL1Residual_markovEntropicBestResponse isMarkov_fin2SwitchKernel
    (fun _ _ _ ↦ 0) (fun _ μ x ↦ μ x) (fun μ x ↦ μ x) (fun _ μ ν _ _ ↦ hmono μ ν)
    (fun μ ν _ _ ↦ hmono μ ν) (fun _ x ↦ hlip x) hlip zero_lt_one fin2Dirac0_mem_simplex hM

/-- Concrete `[Nontrivial]` two-state (`N = 1`, `S t = Fin 2`, `A t x = Fin 2`) congestion MFG
witness certifying strictly positive initial residual (`1 / 2 < flowL1Residual br M_init`),
nontrivial multi-step stopping (`0 < fictitiousPlayStopStep br M_init (1 / 2)` and halting
`.stepIdx > 2`), residual convergence to `0`, and two-stage warm-start `[1 / 2, 1 / 4]` achieving
residual `≤ 1 / 4`. -/
theorem exists_fin2_congestion_stop_and_warmStart :
    ∃ (S : Fin 2 → Type) (_ : ∀ t, Fintype (S t)) (_ : ∀ t, Nontrivial (S t))
      (br : DiscreteFlow S → DiscreteFlow S) (M_init : DiscreteFlow S),
      IsDiscreteFlow M_init ∧ (∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M)) ∧
      (1 / 2 : ℝ) < flowL1Residual br M_init ∧
      Tendsto (fun n : ℕ ↦ flowL1Residual br (fictitiousPlayAvg br M_init n)) atTop (𝓝 0) ∧
      0 < fictitiousPlayStopStep br M_init (1 / 2) ∧
      2 < (algorithm1Trace br M_init (1 / 2)
        (fictitiousPlayStopStep br M_init (1 / 2) + 1)).stepIdx ∧
      IsDiscreteFlow (fictitiousPlayWarmStart br M_init [1 / 2, 1 / 4]) ∧
      flowL1Residual br (fictitiousPlayWarmStart br M_init [1 / 2, 1 / 4]) ≤ 1 / 4 := by
  have hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (fin2CongestionBR M) := fun M _ ↦
    isDiscreteFlow_markovEntropicBestResponse isMarkov_fin2SwitchKernel _ _ 1
      fin2Dirac0_mem_simplex M
  have hres := one_half_lt_flowL1Residual_fin2InitFlow
  have htend := tendsto_flowL1Residual_fin2CongestionBR isDiscreteFlow_fin2InitFlow
  have hex := exists_flowL1Residual_le htend (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpos : 0 < fictitiousPlayStopStep fin2CongestionBR fin2InitFlow (1 / 2) :=
    Nat.pos_of_ne_zero fun h0 ↦ by linarith [(fictitiousPlayStopStep_eq_zero_iff hex).mp h0, hres.1]
  refine ⟨fin2State, inferInstance, inferInstance, fin2CongestionBR, fin2InitFlow,
    isDiscreteFlow_fin2InitFlow, hbr, hres.1, htend, hpos, ?_,
    isDiscreteFlow_fictitiousPlayWarmStart hbr isDiscreteFlow_fin2InitFlow [1 / 2, 1 / 4],
    flowL1Residual_fictitiousPlayWarmStart_le hbr
      (fun _ hM ↦ tendsto_flowL1Residual_fin2CongestionBR hM)
      isDiscreteFlow_fin2InitFlow rfl (by norm_num)⟩
  rw [algorithm1Trace_stepIdx_stop]; omega

/-- Concrete `[Nontrivial]` two-state zero-step stopping witness: on the same `Fin 2` congestion
game with strictly positive initial residual `0 < flowL1Residual br M_init < 1`, setting tolerance
`δ = 1` yields `fictitiousPlayStopStep br M_init 1 = 0`, `algorithm1Output br M_init 1 = M_init`,
and halting loop counter `.stepIdx = 2` (a single `while` body execution). -/
theorem exists_fin2_congestion_zero_stopStep :
    ∃ (S : Fin 2 → Type) (_ : ∀ t, Fintype (S t)) (_ : ∀ t, Nontrivial (S t))
      (br : DiscreteFlow S → DiscreteFlow S) (M_init : DiscreteFlow S),
      IsDiscreteFlow M_init ∧ 0 < flowL1Residual br M_init ∧ flowL1Residual br M_init ≤ 1 ∧
      fictitiousPlayStopStep br M_init 1 = 0 ∧ algorithm1Output br M_init 1 = M_init ∧
      (algorithm1Trace br M_init 1 (fictitiousPlayStopStep br M_init 1 + 1)).stepIdx = 2 := by
  have hres := one_half_lt_flowL1Residual_fin2InitFlow
  have hle : flowL1Residual fin2CongestionBR fin2InitFlow ≤ 1 := hres.2.le
  refine ⟨fin2State, inferInstance, inferInstance, fin2CongestionBR, fin2InitFlow,
    isDiscreteFlow_fin2InitFlow, by linarith [hres.1], hle,
    fictitiousPlayStopStep_eq_zero_of_le hle, ?_, algorithm1Trace_stepIdx_stop_of_le hle⟩
  rw [algorithm1Output_eq_fictitiousPlayStop, fictitiousPlayStop_of_le hle]

/-- Sharpness of tolerance nonnegativity: for any `δ < 0`, no Cesàro iterate can satisfy
`flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ`, even when the residual tends to `0`. -/
theorem not_exists_flowL1Residual_le_of_neg {N : ℕ} {S : Fin (N + 1) → Type*} [∀ t, Fintype (S t)]
    (br : DiscreteFlow S → DiscreteFlow S) (M₀bar : DiscreteFlow S) {δ : ℝ} (hδ : δ < 0) :
    ¬ ∃ n : ℕ, flowL1Residual br (fictitiousPlayAvg br M₀bar n) ≤ δ := by
  rintro ⟨n, hn⟩; linarith [flowL1Residual_nonneg br (fictitiousPlayAvg br M₀bar n)]

end Witnesses

end PaperLib.ProbabilityTheory
