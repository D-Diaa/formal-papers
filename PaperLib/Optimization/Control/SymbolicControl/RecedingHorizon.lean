module

public import PaperLib.Optimization.Control.SymbolicControl.Defs

import PaperLib.Data.EReal.Lattice
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Receding-Horizon Control Convergence Bounds

Convergence bounds and sharpness counterexamples for finite-horizon model predictive (receding-
horizon) controllers over discrete-time control automata with extended-real value and Q-functions:

1. **Receding-horizon values and execution traces**: optimal horizon-`H` extended-real values
   (`PaperLib.Dynamics.mpcValue`), minimizer attainment over finite nonempty input alphabets
   (`PaperLib.Dynamics.exists_eq_mpcValue_of_finite`), pre-target execution trace segments
   (`PaperLib.Dynamics.IsMPCTraceUpTo`), and target-reaching execution traces
   (`PaperLib.Dynamics.IsTerminatingMPCTrace`).
2. **Positive stage-cost floor convergence**: one-step optimal-value decrease
   (`PaperLib.Dynamics.IsMPCTraceUpTo.mpcValue_succ_add_le`), explicit iteration bounds
   (`PaperLib.Dynamics.IsMPCTraceUpTo.mul_cost_floor_le_mpcValue`,
   `PaperLib.Dynamics.IsMPCTraceUpTo.steps_le_div_of_cost_floor`), existence of terminating
   receding-horizon traces (`PaperLib.Dynamics.exists_isTerminatingMPCTrace_of_cost_floor`), and
   nondeterministic horizon-`2` counterexamples
   (`PaperLib.Dynamics.exists_nondeterministic_mpc_nonterminating_horizon_two`,
   `PaperLib.Dynamics.exists_nondeterministic_two_input_mpc_nonterminating_horizon_two`).
3. **Shrinking-horizon deadline convergence**: target-indicator stage costs
   (`PaperLib.Dynamics.targetIndicatorCost`), sublevel target membership and automatic
   nonnegativity on finite terminal sets
   (`PaperLib.Dynamics.mem_of_lt_one_of_isControlLyapunovOn_targetIndicatorCost`,
   `PaperLib.Dynamics.nonneg_of_isControlLyapunovOn_targetIndicatorCost_of_finite`), deadline-`T`
   convergence (`PaperLib.Dynamics.IsMPCTraceUpTo.le_deadline_of_targetIndicatorCost`,
   `PaperLib.Dynamics.exists_isTerminatingMPCTrace_le_deadline`), and continuous-state
   counterexamples on `ℝ` omitting nonnegativity
   (`PaperLib.Dynamics.exists_real_negative_lyapunov_mpc_divergent`,
   `PaperLib.Dynamics.exists_real_pos_init_lyapunov_mpc_divergent`).

## Main definitions

- `PaperLib.Dynamics.mpcValue`, `PaperLib.Dynamics.IsMPCTraceUpTo`,
  `PaperLib.Dynamics.IsTerminatingMPCTrace`, `PaperLib.Dynamics.targetIndicatorCost`.

## Main results

- `PaperLib.Dynamics.mpcValue_def`, `PaperLib.Dynamics.mpcValue_apply`,
  `PaperLib.Dynamics.mpcValue_zero`, `PaperLib.Dynamics.mpcValue_le_of_length_eq`,
  `PaperLib.Dynamics.exists_eq_mpcValue_of_finite`.
- `PaperLib.Dynamics.isMPCTraceUpTo_iff`, `PaperLib.Dynamics.isMPCTraceUpTo_zero_iff`,
  `PaperLib.Dynamics.IsMPCTraceUpTo.mono`, `PaperLib.Dynamics.isTerminatingMPCTrace_iff`.
- `PaperLib.Dynamics.IsMPCTraceUpTo.mpcValue_succ_add_le`,
  `PaperLib.Dynamics.IsMPCTraceUpTo.mpcValue_succ_lt_top`,
  `PaperLib.Dynamics.IsMPCTraceUpTo.mul_cost_floor_le_mpcValue`,
  `PaperLib.Dynamics.IsMPCTraceUpTo.steps_le_div_of_cost_floor`,
  `PaperLib.Dynamics.exists_isTerminatingMPCTrace_of_cost_floor`,
  `PaperLib.Dynamics.exists_nondeterministic_mpc_nonterminating_horizon_two`,
  `PaperLib.Dynamics.exists_nondeterministic_two_input_mpc_nonterminating_horizon_two`.
- `PaperLib.Dynamics.targetIndicatorCost_def`, `PaperLib.Dynamics.targetIndicatorCost_of_mem`,
  `PaperLib.Dynamics.targetIndicatorCost_of_notMem`,
  `PaperLib.Dynamics.targetIndicatorCost_nonneg`,
  `PaperLib.Dynamics.mem_of_lt_one_of_isControlLyapunovOn_targetIndicatorCost`,
  `PaperLib.Dynamics.mem_of_nonpos_of_isControlLyapunovOn_targetIndicatorCost`,
  `PaperLib.Dynamics.nonneg_of_isControlLyapunovOn_targetIndicatorCost_of_nonneg_on`,
  `PaperLib.Dynamics.nonneg_of_isControlLyapunovOn_targetIndicatorCost_of_finite`.
- `PaperLib.Dynamics.IsMPCTraceUpTo.mem_target_at_deadline`,
  `PaperLib.Dynamics.IsMPCTraceUpTo.le_deadline_of_targetIndicatorCost`,
  `PaperLib.Dynamics.IsMPCTraceUpTo.le_deadline_of_targetIndicatorCost_of_finite`,
  `PaperLib.Dynamics.exists_isTerminatingMPCTrace_le_deadline`,
  `PaperLib.Dynamics.exists_isTerminatingMPCTrace_le_deadline_of_finite`,
  `PaperLib.Dynamics.exists_real_negative_lyapunov_mpc_divergent`,
  `PaperLib.Dynamics.exists_real_pos_init_lyapunov_mpc_divergent`.

## References

* M. L. Puterman, *Markov Decision Processes*, John Wiley & Sons, 1994,
  doi:10.1002/9780470316887.
* E. F. Camacho, C. Bordons, *Model Predictive Control*, Springer, 2007,
  doi:10.1007/978-0-85729-398-5.
* G. Pola, A. Girard, P. Tabuada, *Approximately bisimilar symbolic models for nonlinear control
  systems*, Automatica, 2008, doi:10.1016/j.automatica.2008.02.021.
* G. Reissig, A. Weber, M. Rungger, *Feedback Refinement Relations for the Synthesis of Symbolic
  Controllers*, IEEE Transactions on Automatic Control, 2016, doi:10.1109/tac.2016.2593947.
* F. Borrelli, A. Bemporad, M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, doi:10.1017/9781139061759.
-/

public section

namespace PaperLib.Dynamics

/-! ### Receding-horizon optimal values and execution traces -/

section MPCTrace

variable {X U : Type*}

/-- Optimal horizon-`H` value `mpcValue H Q k x` at step `k` and state `x`, defined as the
extended-real infimum of `Q k x w` over all input sequences `w : List U` of length `H`. -/
noncomputable def mpcValue (H : ℕ) (Q : ℕ → X → List U → EReal) (k : ℕ) (x : X) : EReal :=
  sInf ((Q k x) '' {w : List U | w.length = H})

/-- Function-level definitional identity for `PaperLib.Dynamics.mpcValue`. -/
theorem mpcValue_def (H : ℕ) (Q : ℕ → X → List U → EReal) :
    mpcValue H Q = fun k x ↦ sInf ((Q k x) '' {w : List U | w.length = H}) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.mpcValue`. -/
lemma mpcValue_apply (H : ℕ) (Q : ℕ → X → List U → EReal) (k : ℕ) (x : X) :
    mpcValue H Q k x = sInf ((Q k x) '' {w : List U | w.length = H}) := by rfl

/-- At horizon `0`, `PaperLib.Dynamics.mpcValue` evaluates `Q k x` at the empty list `[]`. -/
@[simp, grind =]
lemma mpcValue_zero (Q : ℕ → X → List U → EReal) (k : ℕ) (x : X) :
    mpcValue 0 Q k x = Q k x [] := by
  have hset : {w : List U | w.length = 0} = {[]} := by ext w; simp
  rw [mpcValue_apply, hset, Set.image_singleton, sInf_singleton]

/-- Every input list `w` of length `H` upper-bounds `mpcValue H Q k x`. -/
lemma mpcValue_le_of_length_eq {H : ℕ} {Q : ℕ → X → List U → EReal} {k : ℕ} {x : X}
    {w : List U} (hw : w.length = H) :
    mpcValue H Q k x ≤ Q k x w :=
  sInf_le ⟨w, hw, rfl⟩

/-- Over a finite nonempty input alphabet `U`, the infimum defining `mpcValue H Q k x` is attained
by some input list `w : List U` of length `H`. -/
theorem exists_eq_mpcValue_of_finite [Finite U] [Nonempty U] (H : ℕ)
    (Q : ℕ → X → List U → EReal) (k : ℕ) (x : X) :
    ∃ w : List U, w.length = H ∧ Q k x w = mpcValue H Q k x := by
  obtain ⟨g₀, hg₀⟩ := Finite.exists_min (fun g : Fin H → U ↦ Q k x (List.ofFn g))
  refine ⟨List.ofFn g₀, List.length_ofFn,
    le_antisymm ?_ (mpcValue_le_of_length_eq List.length_ofFn)⟩
  rw [mpcValue_apply]
  refine le_sInf ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw_len : w.length = H := hw
  have hw_eq : List.ofFn (fun i : Fin H ↦ w[i.1]'(by omega)) = w := by
    apply List.ext_getElem
    · simp [hw_len]
    · intro i _ _; simp
  rw [← hw_eq]
  exact hg₀ _

/-- Finite-step receding-horizon execution trace up to step `N`: starting at `xs 0 = x₀`, at every
step `k < N` the state `xs k` lies outside `Xt`, `us k` is an optimal length-`H` input sequence
achieving `mpcValue H Q k (xs k)`, and `xs (k + 1)` is a successor of `xs k` under the head input
of `us k`. -/
def IsMPCTraceUpTo (S : ControlAutomaton X U) (Xt : Set X) (H : ℕ)
    (Q : ℕ → X → List U → EReal) (x₀ : X) (xs : ℕ → X) (us : ℕ → List U) (N : ℕ) : Prop :=
  xs 0 = x₀ ∧ ∀ k < N, xs k ∉ Xt ∧ (us k).length = H ∧
    Q k (xs k) (us k) = mpcValue H Q k (xs k) ∧
    ∃ u₁ tail, us k = u₁ :: tail ∧ xs (k + 1) ∈ S.post u₁ (xs k)

/-- Characterization of `PaperLib.Dynamics.IsMPCTraceUpTo`. -/
lemma isMPCTraceUpTo_iff {S : ControlAutomaton X U} {Xt : Set X} {H : ℕ}
    {Q : ℕ → X → List U → EReal} {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N : ℕ} :
    IsMPCTraceUpTo S Xt H Q x₀ xs us N ↔
      xs 0 = x₀ ∧ ∀ k < N, xs k ∉ Xt ∧ (us k).length = H ∧
        Q k (xs k) (us k) = mpcValue H Q k (xs k) ∧
        ∃ u₁ tail, us k = u₁ :: tail ∧ xs (k + 1) ∈ S.post u₁ (xs k) := Iff.rfl

/-- At step `N = 0`, `PaperLib.Dynamics.IsMPCTraceUpTo` reduces to the initial-state condition
`xs 0 = x₀`. -/
@[simp, grind =]
lemma isMPCTraceUpTo_zero_iff {S : ControlAutomaton X U} {Xt : Set X} {H : ℕ}
    {Q : ℕ → X → List U → EReal} {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} :
    IsMPCTraceUpTo S Xt H Q x₀ xs us 0 ↔ xs 0 = x₀ := by
  simp [IsMPCTraceUpTo]

/-- Prefix monotonicity of `PaperLib.Dynamics.IsMPCTraceUpTo` from horizon `N` to `M ≤ N`. -/
theorem IsMPCTraceUpTo.mono {S : ControlAutomaton X U} {Xt : Set X} {H : ℕ}
    {Q : ℕ → X → List U → EReal} {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {M N : ℕ}
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us N) (hMN : M ≤ N) :
    IsMPCTraceUpTo S Xt H Q x₀ xs us M :=
  ⟨htrace.1, fun k hk ↦ htrace.2 k (lt_of_lt_of_le hk hMN)⟩

/-- Terminating receding-horizon execution trace reaching the target set `Xt` at step `N` after
staying outside `Xt` for all steps `0 ≤ k < N`. -/
def IsTerminatingMPCTrace (S : ControlAutomaton X U) (Xt : Set X) (H : ℕ)
    (Q : ℕ → X → List U → EReal) (x₀ : X) (xs : ℕ → X) (us : ℕ → List U) (N : ℕ) : Prop :=
  IsMPCTraceUpTo S Xt H Q x₀ xs us N ∧ xs N ∈ Xt

/-- Characterization of `PaperLib.Dynamics.IsTerminatingMPCTrace`. -/
@[grind =]
lemma isTerminatingMPCTrace_iff {S : ControlAutomaton X U} {Xt : Set X} {H : ℕ}
    {Q : ℕ → X → List U → EReal} {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N : ℕ} :
    IsTerminatingMPCTrace S Xt H Q x₀ xs us N ↔
      IsMPCTraceUpTo S Xt H Q x₀ xs us N ∧ xs N ∈ Xt := Iff.rfl

end MPCTrace

/-! ### Greedy receding-horizon rollout helper over finite alphabets -/

section GreedyRollout

variable {X U : Type*}

private noncomputable def greedyWord [Finite U] [Nonempty U] (H : ℕ)
    (Q : ℕ → X → List U → EReal) (k : ℕ) (x : X) : List U :=
  (exists_eq_mpcValue_of_finite H Q k x).choose

private lemma greedyWord_spec [Finite U] [Nonempty U] (H : ℕ)
    (Q : ℕ → X → List U → EReal) (k : ℕ) (x : X) :
    (greedyWord H Q k x).length = H ∧ Q k x (greedyWord H Q k x) = mpcValue H Q k x :=
  (exists_eq_mpcValue_of_finite H Q k x).choose_spec

private noncomputable def choosePost (S : ControlAutomaton X U) (u : U) (x : X) : X :=
  @dite X (S.post u x).Nonempty (Classical.propDecidable _) (fun hne ↦ hne.some) (fun _ ↦ x)

private lemma choosePost_mem {S : ControlAutomaton X U} {u : U} {x : X}
    (hne : (S.post u x).Nonempty) : choosePost S u x ∈ S.post u x := by
  unfold choosePost
  split
  · next hne' => exact hne'.some_mem
  · next hne' => exact (hne' hne).elim

private noncomputable def greedyNextState [Finite U] [Nonempty U] (S : ControlAutomaton X U)
    (H : ℕ) (Q : ℕ → X → List U → EReal) (k : ℕ) (x : X) : X :=
  match greedyWord H Q k x with
  | [] => x
  | u₁ :: _ => choosePost S u₁ x

private noncomputable def greedyStates [Finite U] [Nonempty U] (S : ControlAutomaton X U)
    (H : ℕ) (Q : ℕ → X → List U → EReal) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => greedyNextState S H Q k (greedyStates S H Q x₀ k)

private noncomputable def greedyInputs [Finite U] [Nonempty U] (S : ControlAutomaton X U)
    (H : ℕ) (Q : ℕ → X → List U → EReal) (x₀ : X) (k : ℕ) : List U :=
  greedyWord H Q k (greedyStates S H Q x₀ k)

private lemma isMPCTraceUpTo_greedy_step [Finite U] [Nonempty U] {S : ControlAutomaton X U}
    {Xt : Set X} {H : ℕ} (hH : 0 < H) {Q : ℕ → X → List U → EReal} {x₀ : X} {k : ℕ}
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ (greedyStates S H Q x₀) (greedyInputs S H Q x₀) k)
    (hxk : greedyStates S H Q x₀ k ∉ Xt)
    (hpost : ∀ u₁ tail, greedyInputs S H Q x₀ k = u₁ :: tail →
      (S.post u₁ (greedyStates S H Q x₀ k)).Nonempty) :
    IsMPCTraceUpTo S Xt H Q x₀ (greedyStates S H Q x₀) (greedyInputs S H Q x₀) (k + 1) := by
  rw [isMPCTraceUpTo_iff]
  refine ⟨htrace.1, fun j hj ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact htrace.2 j hlt
  · have hspec := greedyWord_spec H Q j (greedyStates S H Q x₀ j)
    cases hgw : greedyInputs S H Q x₀ j with
    | nil =>
      have hlen : ([] : List U).length = H := hgw ▸ hspec.1
      simp only [List.length_nil] at hlen
      omega
    | cons u₁ tail =>
      have hne := hpost u₁ tail hgw
      have hgw' : greedyWord H Q j (greedyStates S H Q x₀ j) = u₁ :: tail := hgw
      refine ⟨hxk, hgw' ▸ hspec.1, hgw' ▸ hspec.2, u₁, tail, rfl, ?_⟩
      change greedyNextState S H Q j (greedyStates S H Q x₀ j) ∈
        S.post u₁ (greedyStates S H Q x₀ j)
      simp only [greedyNextState, hgw']
      exact choosePost_mem hne

end GreedyRollout

/-! ### Positive stage-cost floor convergence bound -/

section CostFloor

private lemma coe_add_lt_top_iff' (r : ℝ) (a : EReal) : (r : EReal) + a < ⊤ ↔ a < ⊤ := by
  rw [lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq, ne_eq, EReal.coe_add_eq_top_iff]

section General

variable {X U : Type*}

/-- One-step optimal-value decrease under a stage-cost floor `δ` outside `Xt`: when `S` is
deterministic or `H = 1`, each pre-target receding-horizon step decreases `mpcValue` by at least
`(δ : EReal)`. -/
theorem IsMPCTraceUpTo.mpcValue_succ_add_le {S : ControlAutomaton X U} {Xt Xf : Set X}
    {c : X → U → ℝ} {L : X → EReal} {H : ℕ} {Q : ℕ → X → List U → EReal} {δ : ℝ}
    {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N k : ℕ}
    (hL : IsControlLyapunovOn S c Xf L)
    (hQ : ∀ j, Q j = qFromValue S c L)
    (hδ : ∀ x ∉ Xt, ∀ u, δ ≤ c x u)
    (hdet : S.IsDeterministic ∨ H = 1)
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us N)
    (hk : k < N)
    (hfin : mpcValue H Q k (xs k) < ⊤) :
    mpcValue H Q (k + 1) (xs (k + 1)) + (δ : EReal) ≤ mpcValue H Q k (xs k) := by
  rcases (isMPCTraceUpTo_iff.mp htrace).2 k hk with
    ⟨hxk_not, hlen, hopt, u₁, tail, hus_eq, hxs_succ⟩
  have hne_post : (S.post u₁ (xs k)).Nonempty := ⟨xs (k + 1), hxs_succ⟩
  have htail_add :
      (δ : EReal) + qFromValue S c L (xs (k + 1)) tail ≤ mpcValue H Q k (xs k) := by
    rw [← hopt, hQ k, hus_eq, qFromValue_cons_of_nonempty hne_post]
    refine add_le_add (EReal.coe_le_coe_iff.mpr (hδ (xs k) hxk_not u₁)) ?_
    exact le_sSup (Set.mem_image_of_mem (fun x' ↦ qFromValue S c L x' tail) hxs_succ)
  have htail_fin : qFromValue S c L (xs (k + 1)) tail < ⊤ :=
    (coe_add_lt_top_iff' δ _).mp (htail_add.trans_lt hfin)
  have hnext_le : mpcValue H Q (k + 1) (xs (k + 1)) ≤ qFromValue S c L (xs (k + 1)) tail := by
    rcases hdet with hS | hH1
    · obtain ⟨y, hsteps, hLy_top⟩ := (hS.qFromValue_lt_top_iff c L (xs (k + 1)) tail).mp htail_fin
      have hyXf : y ∈ Xf := by
        by_contra hy_not
        rw [(isControlLyapunovOn_iff.mp hL).1 y hy_not] at hLy_top
        exact lt_irrefl ⊤ hLy_top
      obtain ⟨_, _, u', hu'⟩ := (isControlLyapunovOn_iff.mp hL).2 y hyXf
      have hlen' : (tail ++ [u']).length = H := by
        rw [hus_eq, List.length_cons] at hlen
        simpa [List.length_append] using hlen
      calc
        mpcValue H Q (k + 1) (xs (k + 1))
          ≤ Q (k + 1) (xs (k + 1)) (tail ++ [u']) := mpcValue_le_of_length_eq hlen'
        _ = qFromValue S c L (xs (k + 1)) (tail ++ [u']) := by rw [hQ (k + 1)]
        _ = qFromValue S c 0 (xs (k + 1)) tail + qFromValue S c L y [u'] :=
          hS.qFromValue_append_of_steps hsteps
        _ ≤ qFromValue S c 0 (xs (k + 1)) tail + L y := add_le_add le_rfl hu'
        _ = qFromValue S c L (xs (k + 1)) (tail ++ []) := by
          rw [hS.qFromValue_append_of_steps hsteps, qFromValue_nil]
        _ = qFromValue S c L (xs (k + 1)) tail := by simp
    · subst hH1
      have htail_nil : tail = [] := by
        rw [hus_eq, List.length_cons, Nat.add_right_cancel_iff, List.length_eq_zero_iff] at hlen
        exact hlen
      subst htail_nil
      rw [qFromValue_nil] at htail_fin ⊢
      have hxXf : xs (k + 1) ∈ Xf := by
        by_contra hx_not
        rw [(isControlLyapunovOn_iff.mp hL).1 (xs (k + 1)) hx_not] at htail_fin
        exact lt_irrefl ⊤ htail_fin
      obtain ⟨_, _, u', hu'⟩ := (isControlLyapunovOn_iff.mp hL).2 (xs (k + 1)) hxXf
      calc
        mpcValue 1 Q (k + 1) (xs (k + 1))
          ≤ Q (k + 1) (xs (k + 1)) [u'] := mpcValue_le_of_length_eq rfl
        _ = qFromValue S c L (xs (k + 1)) [u'] := by rw [hQ (k + 1)]
        _ ≤ L (xs (k + 1)) := hu'
  calc
    mpcValue H Q (k + 1) (xs (k + 1)) + (δ : EReal)
      = (δ : EReal) + mpcValue H Q (k + 1) (xs (k + 1)) := add_comm _ _
    _ ≤ (δ : EReal) + qFromValue S c L (xs (k + 1)) tail := add_le_add le_rfl hnext_le
    _ ≤ mpcValue H Q k (xs k) := htail_add

/-- Under a nonnegative stage-cost floor `0 ≤ δ`, finiteness of `mpcValue` is preserved along every
pre-target receding-horizon step. -/
theorem IsMPCTraceUpTo.mpcValue_succ_lt_top {S : ControlAutomaton X U} {Xt Xf : Set X}
    {c : X → U → ℝ} {L : X → EReal} {H : ℕ} {Q : ℕ → X → List U → EReal} {δ : ℝ}
    {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N k : ℕ}
    (hL : IsControlLyapunovOn S c Xf L)
    (hQ : ∀ j, Q j = qFromValue S c L)
    (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ x ∉ Xt, ∀ u, δ ≤ c x u)
    (hdet : S.IsDeterministic ∨ H = 1)
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us N)
    (hk : k < N)
    (hfin : mpcValue H Q k (xs k) < ⊤) :
    mpcValue H Q (k + 1) (xs (k + 1)) < ⊤ := by
  have hle := htrace.mpcValue_succ_add_le hL hQ hδ hdet hk hfin
  have h0 :
      mpcValue H Q (k + 1) (xs (k + 1)) ≤ mpcValue H Q (k + 1) (xs (k + 1)) + (δ : EReal) := by
    conv_lhs => rw [← add_zero (mpcValue H Q (k + 1) (xs (k + 1)))]
    exact add_le_add le_rfl (EReal.coe_nonneg.mpr hδ_nonneg)
  exact (h0.trans hle).trans_lt hfin

private lemma mpcValue_nonneg_of_qFromValue {S : ControlAutomaton X U} {c : X → U → ℝ}
    {L : X → EReal} {H : ℕ} {Q : ℕ → X → List U → EReal}
    (hc_nonneg : ∀ x u, 0 ≤ c x u) (hL_nonneg : ∀ x, 0 ≤ L x)
    (hQ : ∀ j, Q j = qFromValue S c L) (k : ℕ) (x : X) :
    0 ≤ mpcValue H Q k x := by
  rw [mpcValue_apply]
  refine le_sInf ?_
  rintro _ ⟨w, _, rfl⟩
  rw [hQ k]
  exact qFromValue_nonneg hc_nonneg hL_nonneg x w

/-- Extended-real cumulative cost-floor bound `(N : EReal) * (δ : EReal) ≤ mpcValue H Q 0 x₀`
along any pre-target receding-horizon trace of length `N`. -/
theorem IsMPCTraceUpTo.mul_cost_floor_le_mpcValue {S : ControlAutomaton X U} {Xt Xf : Set X}
    {c : X → U → ℝ} {L : X → EReal} {H : ℕ} {Q : ℕ → X → List U → EReal} {δ : ℝ}
    {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N : ℕ}
    (hc_nonneg : ∀ x u, 0 ≤ c x u)
    (hL : IsControlLyapunovOn S c Xf L)
    (hL_nonneg : ∀ x, 0 ≤ L x)
    (hQ : ∀ j, Q j = qFromValue S c L)
    (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ x ∉ Xt, ∀ u, δ ≤ c x u)
    (hdet : S.IsDeterministic ∨ H = 1)
    (hv₀ : mpcValue H Q 0 x₀ < ⊤)
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us N) :
    (N : EReal) * (δ : EReal) ≤ mpcValue H Q 0 x₀ := by
  have hstep : ∀ k ≤ N,
      mpcValue H Q k (xs k) + (((k : ℝ) * δ : ℝ) : EReal) ≤ mpcValue H Q 0 x₀ ∧
        mpcValue H Q k (xs k) < ⊤ := by
    intro k hk
    induction k with
    | zero =>
      rw [(isMPCTraceUpTo_iff.mp htrace).1]
      simp [hv₀]
    | succ k ih =>
      obtain ⟨ih_le, ih_fin⟩ := ih (Nat.le_of_succ_le hk)
      have hdec := htrace.mpcValue_succ_add_le hL hQ hδ hdet hk ih_fin
      have hfin' := htrace.mpcValue_succ_lt_top hL hQ hδ_nonneg hδ hdet hk ih_fin
      refine ⟨?_, hfin'⟩
      have hreal : ((k + 1 : ℕ) : ℝ) * δ = δ + (k : ℝ) * δ := by push_cast; ring
      have hcast : ((((k + 1 : ℕ) : ℝ) * δ : ℝ) : EReal) =
          (δ : EReal) + (((k : ℝ) * δ : ℝ) : EReal) := by
        rw [hreal, EReal.coe_add]
      calc
        mpcValue H Q (k + 1) (xs (k + 1)) + ((((k + 1 : ℕ) : ℝ) * δ : ℝ) : EReal)
          = (mpcValue H Q (k + 1) (xs (k + 1)) + (δ : EReal)) +
              (((k : ℝ) * δ : ℝ) : EReal) := by rw [hcast, add_assoc]
        _ ≤ mpcValue H Q k (xs k) + (((k : ℝ) * δ : ℝ) : EReal) := add_le_add hdec le_rfl
        _ ≤ mpcValue H Q 0 x₀ := ih_le
  obtain ⟨hN_le, _⟩ := hstep N le_rfl
  have hnonneg : 0 ≤ mpcValue H Q N (xs N) :=
    mpcValue_nonneg_of_qFromValue hc_nonneg hL_nonneg hQ N (xs N)
  have hmul_eq : (N : EReal) * (δ : EReal) = (((N : ℝ) * δ : ℝ) : EReal) := by
    rw [← EReal.coe_natCast, ← EReal.coe_mul]
  calc
    (N : EReal) * (δ : EReal)
      = 0 + (((N : ℝ) * δ : ℝ) : EReal) := by rw [zero_add, hmul_eq]
    _ ≤ mpcValue H Q N (xs N) + (((N : ℝ) * δ : ℝ) : EReal) := add_le_add hnonneg le_rfl
    _ ≤ mpcValue H Q 0 x₀ := hN_le

/-- Finite-iteration bound under a positive stage-cost floor `0 < δ` outside `Xt`: any pre-target
receding-horizon trace of length `N` satisfies `(N : ℝ) * δ ≤ (mpcValue H Q 0 x₀).toReal`,
`(N : ℝ) ≤ (mpcValue H Q 0 x₀).toReal / δ`, and `N ≤ Nat.floor ((mpcValue H Q 0 x₀).toReal / δ)`.
-/
theorem IsMPCTraceUpTo.steps_le_div_of_cost_floor {S : ControlAutomaton X U} {Xt Xf : Set X}
    {c : X → U → ℝ} {L : X → EReal} {H : ℕ} {Q : ℕ → X → List U → EReal} {δ : ℝ}
    {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N : ℕ}
    (hc_nonneg : ∀ x u, 0 ≤ c x u)
    (hL : IsControlLyapunovOn S c Xf L)
    (hL_nonneg : ∀ x, 0 ≤ L x)
    (hQ : ∀ j, Q j = qFromValue S c L)
    (hδ_pos : 0 < δ)
    (hδ : ∀ x ∉ Xt, ∀ u, δ ≤ c x u)
    (hdet : S.IsDeterministic ∨ H = 1)
    (hv₀ : mpcValue H Q 0 x₀ < ⊤)
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us N) :
    (N : ℝ) * δ ≤ (mpcValue H Q 0 x₀).toReal ∧
      (N : ℝ) ≤ (mpcValue H Q 0 x₀).toReal / δ ∧
      N ≤ Nat.floor ((mpcValue H Q 0 x₀).toReal / δ) := by
  have hereal := htrace.mul_cost_floor_le_mpcValue hc_nonneg hL hL_nonneg hQ hδ_pos.le hδ hdet hv₀
  have hv₀_nonneg : 0 ≤ mpcValue H Q 0 x₀ :=
    mpcValue_nonneg_of_qFromValue hc_nonneg hL_nonneg hQ 0 x₀
  have hv₀_ne_bot : mpcValue H Q 0 x₀ ≠ ⊥ :=
    bot_lt_iff_ne_bot.mp (EReal.bot_lt_zero.trans_le hv₀_nonneg)
  have hv₀_eq : ((mpcValue H Q 0 x₀).toReal : EReal) = mpcValue H Q 0 x₀ :=
    EReal.coe_toReal hv₀.ne hv₀_ne_bot
  have hmul_le : (N : ℝ) * δ ≤ (mpcValue H Q 0 x₀).toReal := by
    rw [← EReal.coe_natCast, ← EReal.coe_mul, ← hv₀_eq, EReal.coe_le_coe_iff] at hereal
    exact hereal
  have hdiv_le : (N : ℝ) ≤ (mpcValue H Q 0 x₀).toReal / δ :=
    (le_div_iff₀ hδ_pos).mpr hmul_le
  have hv₀_real_nonneg : 0 ≤ (mpcValue H Q 0 x₀).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_zero, hv₀_eq]
    exact hv₀_nonneg
  have hfloor : N ≤ Nat.floor ((mpcValue H Q 0 x₀).toReal / δ) :=
    (Nat.le_floor_iff (div_nonneg hv₀_real_nonneg hδ_pos.le)).mpr hdiv_le
  exact ⟨hmul_le, hdiv_le, hfloor⟩

/-- Over a finite nonempty input alphabet `U`, under a positive stage-cost floor `0 < δ` outside
`Xt`, nonnegative `c` and `L`, `0 < H`, `mpcValue H Q 0 x₀ < ⊤`, and `S.IsDeterministic ∨ H = 1`,
there exists a terminating receding-horizon trace reaching `Xt` in at most
`Nat.floor ((mpcValue H Q 0 x₀).toReal / δ)` steps. -/
theorem exists_isTerminatingMPCTrace_of_cost_floor [Finite U] [Nonempty U]
    {S : ControlAutomaton X U} {Xt Xf : Set X} {c : X → U → ℝ} {L : X → EReal}
    {H : ℕ} {Q : ℕ → X → List U → EReal} {δ : ℝ} {x₀ : X}
    (hH : 0 < H)
    (hc_nonneg : ∀ x u, 0 ≤ c x u)
    (hL : IsControlLyapunovOn S c Xf L)
    (hL_nonneg : ∀ x, 0 ≤ L x)
    (hQ : ∀ j, Q j = qFromValue S c L)
    (hδ_pos : 0 < δ)
    (hδ : ∀ x ∉ Xt, ∀ u, δ ≤ c x u)
    (hdet : S.IsDeterministic ∨ H = 1)
    (hv₀ : mpcValue H Q 0 x₀ < ⊤) :
    ∃ (N : ℕ) (xs : ℕ → X) (us : ℕ → List U),
      IsTerminatingMPCTrace S Xt H Q x₀ xs us N ∧
        (N : ℝ) ≤ (mpcValue H Q 0 x₀).toReal / δ ∧
        N ≤ Nat.floor ((mpcValue H Q 0 x₀).toReal / δ) := by
  classical
  let xs := greedyStates S H Q x₀
  let us := greedyInputs S H Q x₀
  have hprefix : ∀ M, (∀ k < M, xs k ∉ Xt) →
      IsMPCTraceUpTo S Xt H Q x₀ xs us M ∧ mpcValue H Q M (xs M) < ⊤ := by
    intro M hnot
    induction M with
    | zero => exact ⟨isMPCTraceUpTo_zero_iff.mpr rfl, hv₀⟩
    | succ m ih =>
      obtain ⟨htrace_m, hfin_m⟩ := ih (fun k hk ↦ hnot k (Nat.lt_succ_of_lt hk))
      have hxm : xs m ∉ Xt := hnot m (Nat.lt_succ_self m)
      have hpost : ∀ u₁ tail, us m = u₁ :: tail → (S.post u₁ (xs m)).Nonempty := by
        intro u₁ tail hgw
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        have hspec := greedyWord_spec H Q m (xs m)
        have htop : Q m (xs m) (us m) = ⊤ := by
          rw [hgw, hQ m, qFromValue_cons_of_empty hemp]
        exact hfin_m.ne (hspec.2.symm.trans htop)
      have htrace_succ := isMPCTraceUpTo_greedy_step hH htrace_m hxm hpost
      have hfin_succ := htrace_succ.mpcValue_succ_lt_top hL hQ hδ_pos.le hδ hdet
        (Nat.lt_succ_self m) hfin_m
      exact ⟨htrace_succ, hfin_succ⟩
  have hex_hit : ∃ k, xs k ∈ Xt := by
    by_contra! hnever
    let B := Nat.floor ((mpcValue H Q 0 x₀).toReal / δ)
    obtain ⟨htrace_B, _⟩ := hprefix (B + 1) (fun k _ ↦ hnever k)
    obtain ⟨_, _, hle_B⟩ :=
      htrace_B.steps_le_div_of_cost_floor hc_nonneg hL hL_nonneg hQ hδ_pos hδ hdet hv₀
    omega
  let N := Nat.find hex_hit
  have hN_mem : xs N ∈ Xt := Nat.find_spec hex_hit
  obtain ⟨htrace_N, _⟩ := hprefix N (fun k hk ↦ Nat.find_min hex_hit hk)
  obtain ⟨_, hdiv_N, hfloor_N⟩ :=
    htrace_N.steps_le_div_of_cost_floor hc_nonneg hL hL_nonneg hQ hδ_pos hδ hdet hv₀
  exact ⟨N, xs, us, ⟨htrace_N, hN_mem⟩, hdiv_N, hfloor_N⟩

end General

/-! ### Nondeterministic horizon-2 counterexamples -/

section Counterexamples

private lemma qFromValue_cons_of_eq_pair {X U : Type*} {S : ControlAutomaton X U}
    {c : X → U → ℝ} {V : X → EReal} {x y₁ y₂ : X} {u : U} {us : List U}
    (hp : S.post u x = {y₁, y₂}) :
    qFromValue S c V x (u :: us) =
      (c x u : EReal) + (qFromValue S c V y₁ us ⊔ qFromValue S c V y₂ us) := by
  have hne : (S.post u x).Nonempty := hp ▸ Set.insert_nonempty y₁ {y₂}
  rw [qFromValue_cons_of_nonempty hne, hp, Set.image_insert_eq, Set.image_singleton, sSup_pair]

private lemma one_add_top_ereal : (1 : EReal) + ⊤ = ⊤ := by
  rw [← EReal.coe_one, EReal.coe_add_top]

private def ndAuto3 : ControlAutomaton (Fin 4) (Fin 3) where
  step x u := {x' | match x, u with
    | 0, 0 => x' = 1 ∨ x' = 2
    | 0, 1 => x' = 1 ∨ x' = 2
    | 0, 2 => x' = 0
    | 1, 0 => x' = 3
    | 1, _ => x' = 0
    | 2, 1 => x' = 3
    | 2, _ => x' = 0
    | 3, _ => x' = 3}

private def ndCost3 (x : Fin 4) (_ : Fin 3) : ℝ :=
  if x = 3 then 0 else 1

private noncomputable def ndLyap3 : Fin 4 → EReal
  | 0 => ⊤
  | 1 => ((1 : ℝ) : EReal)
  | 2 => ((1 : ℝ) : EReal)
  | 3 => ((0 : ℝ) : EReal)

private lemma ndAuto3_q1 (x : Fin 4) (u : Fin 3) :
    qFromValue ndAuto3 ndCost3 ndLyap3 x [u] =
      match x, u with
      | 0, 0 => 2
      | 0, 1 => 2
      | 0, 2 => ⊤
      | 1, 0 => 1
      | 1, _ => ⊤
      | 2, 1 => 1
      | 2, _ => ⊤
      | 3, _ => 0 := by
  fin_cases x <;> fin_cases u <;> dsimp
  · rw [qFromValue_cons_of_eq_pair (y₁ := 1) (y₂ := 2)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil, qFromValue_nil]
    norm_num [ndCost3, ndLyap3]
  · rw [qFromValue_cons_of_eq_pair (y₁ := 1) (y₂ := 2)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil, qFromValue_nil]
    norm_num [ndCost3, ndLyap3]
  · rw [qFromValue_cons_of_eq_singleton (x' := 0)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    simp [ndCost3, ndLyap3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    norm_num [ndCost3, ndLyap3]
  · rw [qFromValue_cons_of_eq_singleton (x' := 0)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    simp [ndCost3, ndLyap3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_singleton (x' := 0)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    simp [ndCost3, ndLyap3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_singleton (x' := 0)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    simp [ndCost3, ndLyap3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    norm_num [ndCost3, ndLyap3]
  · rw [qFromValue_cons_of_eq_singleton (x' := 0)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    simp [ndCost3, ndLyap3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    simp [ndCost3, ndLyap3]
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    simp [ndCost3, ndLyap3]
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]), qFromValue_nil]
    simp [ndCost3, ndLyap3]

private lemma ndAuto3_q2_zero_ge_three (u₁ u₂ : Fin 3) :
    (3 : EReal) ≤ qFromValue ndAuto3 ndCost3 ndLyap3 0 [u₁, u₂] := by
  have hp0 : ndAuto3.post 0 0 = {(1 : Fin 4), 2} := by
    ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]
  have hp1 : ndAuto3.post 1 0 = {(1 : Fin 4), 2} := by
    ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]
  have hp2 : ndAuto3.post 2 0 = {(0 : Fin 4)} := by
    ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]
  fin_cases u₁ <;> fin_cases u₂ <;> dsimp
  · rw [qFromValue_cons_of_eq_pair hp0, ndAuto3_q1, ndAuto3_q1]; simp [ndCost3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_pair hp0, ndAuto3_q1, ndAuto3_q1]; simp [ndCost3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_pair hp0, ndAuto3_q1, ndAuto3_q1]; simp [ndCost3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_pair hp1, ndAuto3_q1, ndAuto3_q1]; simp [ndCost3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_pair hp1, ndAuto3_q1, ndAuto3_q1]; simp [ndCost3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_pair hp1, ndAuto3_q1, ndAuto3_q1]; simp [ndCost3, one_add_top_ereal]
  · rw [qFromValue_cons_of_eq_singleton hp2, ndAuto3_q1]; norm_num [ndCost3]
  · rw [qFromValue_cons_of_eq_singleton hp2, ndAuto3_q1]; norm_num [ndCost3]
  · rw [qFromValue_cons_of_eq_singleton hp2, ndAuto3_q1]; simp [ndCost3, one_add_top_ereal]

/-- Sharpness of `S.IsDeterministic ∨ H = 1` in positive-cost-floor receding-horizon convergence:
there exists a nonblocking `4`-state, `3`-input automaton at horizon `H = 2` with nonnegative
stage cost bounded below by `δ = 1` outside `Xt`, a nonnegative control Lyapunov function `L` on
`Xf`, and finite initial optimal value `3`, admitting a receding-horizon trace that stays at its
initial state outside `Xt` for all steps `N : ℕ`. -/
theorem exists_nondeterministic_mpc_nonterminating_horizon_two :
    ∃ (S : ControlAutomaton (Fin 4) (Fin 3)) (Xt Xf : Set (Fin 4))
      (c : Fin 4 → Fin 3 → ℝ) (L : Fin 4 → EReal) (δ : ℝ)
      (x₀ : Fin 4) (xs : ℕ → Fin 4) (us : ℕ → List (Fin 3)),
      S.IsNonblocking ∧
      (∀ x u, 0 ≤ c x u) ∧
      IsControlLyapunovOn S c Xf L ∧
      (∀ x, 0 ≤ L x) ∧
      0 < δ ∧
      (∀ x ∉ Xt, ∀ u, δ ≤ c x u) ∧
      mpcValue 2 (fun _ ↦ qFromValue S c L) 0 x₀ = 3 ∧
      (∀ N, IsMPCTraceUpTo S Xt 2 (fun _ ↦ qFromValue S c L) x₀ xs us N) ∧
      (∀ N, xs N ∉ Xt) := by
  have hp2 : ndAuto3.post 2 0 = {(0 : Fin 4)} := by
    ext; simp [ControlAutomaton.mem_post_iff, ndAuto3]
  have h20 : qFromValue ndAuto3 ndCost3 ndLyap3 0 [2, 0] = 3 := by
    rw [qFromValue_cons_of_eq_singleton hp2, ndAuto3_q1]; norm_num [ndCost3]
  have hmpc : ∀ k, mpcValue 2 (fun _ ↦ qFromValue ndAuto3 ndCost3 ndLyap3) k 0 = 3 := by
    intro k
    refine le_antisymm ((mpcValue_le_of_length_eq (w := [2, 0]) rfl).trans_eq h20) ?_
    rw [mpcValue_apply]
    refine le_sInf ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases w with _ | ⟨u₁, _ | ⟨u₂, _ | _⟩⟩
    · simp at hw
    · simp at hw
    · exact ndAuto3_q2_zero_ge_three u₁ u₂
    · simp at hw
  refine ⟨ndAuto3, {3}, {1, 2, 3}, ndCost3, ndLyap3, 1, 0, fun _ ↦ 0, fun _ ↦ [2, 0],
    ?_, ?_, ?_, ?_, zero_lt_one, ?_, hmpc 0, ?_, fun _ ↦ by simp⟩
  · rw [ControlAutomaton.isNonblocking_iff]
    intro x u
    let w3 : Fin 4 → Fin 3 → Fin 4
      | 0, 2 => 0
      | 0, _ => 1
      | 1, 0 => 3
      | 1, _ => 0
      | 2, 1 => 3
      | 2, _ => 0
      | 3, _ => 3
    refine ⟨w3 x u, ?_⟩
    fin_cases x <;> fin_cases u <;> simp [ControlAutomaton.mem_post_iff, ndAuto3, w3]
  · intro x _; by_cases hx : x = 3 <;> simp [ndCost3, hx]
  · rw [isControlLyapunovOn_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · fin_cases x <;> simp [ndLyap3] at hx ⊢
    · fin_cases x <;> dsimp at hx ⊢
      · simp at hx
      · exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 0, by rw [ndAuto3_q1]; simp [ndLyap3]⟩
      · exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, by rw [ndAuto3_q1]; simp [ndLyap3]⟩
      · exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 0, by rw [ndAuto3_q1]; simp [ndLyap3]⟩
  · intro x; fin_cases x <;> simp [ndLyap3]
  · intro x hx _; simp [ndCost3, show x ≠ 3 by simpa using hx]
  · intro N
    rw [isMPCTraceUpTo_iff]
    refine ⟨rfl, fun k _ ↦ ⟨by decide, rfl, ?_, 2, [0], rfl, ?_⟩⟩
    · rw [h20, hmpc k]
    · simp [ControlAutomaton.mem_post_iff, ndAuto3]

private def ndAuto2 : ControlAutomaton (Fin 4) (Fin 2) where
  step x u := {x' | match x, u with
    | 0, 0 => x' = 0
    | 0, 1 => x' = 1 ∨ x' = 2
    | 1, 0 => x' = 3
    | 1, 1 => x' = 0
    | 2, 0 => x' = 0
    | 2, 1 => x' = 3
    | 3, _ => x' = 3}

private def ndCost2 (x : Fin 4) (_ : Fin 2) : ℝ :=
  if x = 3 then 0 else 1

private noncomputable def ndLyap2 : Fin 4 → EReal
  | 0 => ((2 : ℝ) : EReal)
  | 1 => ((1 : ℝ) : EReal)
  | 2 => ((1 : ℝ) : EReal)
  | 3 => ((0 : ℝ) : EReal)

private lemma ndAuto2_q1 (x : Fin 4) (u : Fin 2) :
    qFromValue ndAuto2 ndCost2 ndLyap2 x [u] =
      match x, u with
      | 0, 0 => ((3 : ℝ) : EReal)
      | 0, 1 => ((2 : ℝ) : EReal)
      | 1, 0 => ((1 : ℝ) : EReal)
      | 1, 1 => ((3 : ℝ) : EReal)
      | 2, 0 => ((3 : ℝ) : EReal)
      | 2, 1 => ((1 : ℝ) : EReal)
      | 3, _ => ((0 : ℝ) : EReal) := by
  fin_cases x <;> fin_cases u <;> dsimp
  · rw [qFromValue_cons_of_eq_singleton (x' := 0)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]), qFromValue_nil]
    dsimp [ndCost2, ndLyap2]; rw [← EReal.coe_one, ← EReal.coe_add]; norm_num
  · rw [qFromValue_cons_of_eq_pair (y₁ := 1) (y₂ := 2)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]), qFromValue_nil, qFromValue_nil]
    dsimp [ndCost2, ndLyap2]; rw [sup_idem, ← EReal.coe_one, ← EReal.coe_add]; norm_num
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]), qFromValue_nil]
    simp [ndCost2, ndLyap2]
  · rw [qFromValue_cons_of_eq_singleton (x' := 0)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]), qFromValue_nil]
    dsimp [ndCost2, ndLyap2]; rw [← EReal.coe_one, ← EReal.coe_add]; norm_num
  · rw [qFromValue_cons_of_eq_singleton (x' := 0)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]), qFromValue_nil]
    dsimp [ndCost2, ndLyap2]; rw [← EReal.coe_one, ← EReal.coe_add]; norm_num
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]), qFromValue_nil]
    simp [ndCost2, ndLyap2]
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]), qFromValue_nil]
    simp [ndCost2, ndLyap2]
  · rw [qFromValue_cons_of_eq_singleton (x' := 3)
      (by ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]), qFromValue_nil]
    simp [ndCost2, ndLyap2]

private lemma ndAuto2_q2_zero_ge_three (u₁ u₂ : Fin 2) :
    (3 : EReal) ≤ qFromValue ndAuto2 ndCost2 ndLyap2 0 [u₁, u₂] := by
  have hp0 : ndAuto2.post 0 0 = {(0 : Fin 4)} := by
    ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]
  have hp1 : ndAuto2.post 1 0 = {(1 : Fin 4), 2} := by
    ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]
  change ((3 : ℝ) : EReal) ≤ qFromValue ndAuto2 ndCost2 ndLyap2 0 [u₁, u₂]
  fin_cases u₁ <;> fin_cases u₂ <;> dsimp
  · rw [qFromValue_cons_of_eq_singleton hp0, ndAuto2_q1, ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num [ndCost2]
  · rw [qFromValue_cons_of_eq_singleton hp0, ndAuto2_q1, ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num [ndCost2]
  · rw [qFromValue_cons_of_eq_pair hp1, ndAuto2_q1, ndAuto2_q1]
    rw [sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr (by norm_num)),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num [ndCost2]
  · rw [qFromValue_cons_of_eq_pair hp1, ndAuto2_q1, ndAuto2_q1]
    rw [sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr (by norm_num)),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num [ndCost2]

/-- Sharpness of `S.IsDeterministic ∨ H = 1` on a nonblocking `4`-state, `2`-input automaton at
horizon `H = 2` with globally finite nonnegative control Lyapunov function (`Xf = Set.univ`). -/
theorem exists_nondeterministic_two_input_mpc_nonterminating_horizon_two :
    ∃ (S : ControlAutomaton (Fin 4) (Fin 2)) (Xt : Set (Fin 4))
      (c : Fin 4 → Fin 2 → ℝ) (L : Fin 4 → EReal) (δ : ℝ)
      (x₀ : Fin 4) (xs : ℕ → Fin 4) (us : ℕ → List (Fin 2)),
      S.IsNonblocking ∧
      (∀ x u, 0 ≤ c x u) ∧
      IsControlLyapunovOn S c Set.univ L ∧
      (∀ x, 0 ≤ L x) ∧
      0 < δ ∧
      (∀ x ∉ Xt, ∀ u, δ ≤ c x u) ∧
      mpcValue 2 (fun _ ↦ qFromValue S c L) 0 x₀ = 3 ∧
      (∀ N, IsMPCTraceUpTo S Xt 2 (fun _ ↦ qFromValue S c L) x₀ xs us N) ∧
      (∀ N, xs N ∉ Xt) := by
  have hp0 : ndAuto2.post 0 0 = {(0 : Fin 4)} := by
    ext; simp [ControlAutomaton.mem_post_iff, ndAuto2]
  have h01 : qFromValue ndAuto2 ndCost2 ndLyap2 0 [0, 1] = 3 := by
    rw [qFromValue_cons_of_eq_singleton hp0, ndAuto2_q1]
    dsimp [ndCost2]
    rw [← EReal.coe_one, ← EReal.coe_add]
    norm_cast
  have hmpc : ∀ k, mpcValue 2 (fun _ ↦ qFromValue ndAuto2 ndCost2 ndLyap2) k 0 = 3 := by
    intro k
    refine le_antisymm ((mpcValue_le_of_length_eq (w := [0, 1]) rfl).trans_eq h01) ?_
    rw [mpcValue_apply]
    refine le_sInf ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases w with _ | ⟨u₁, _ | ⟨u₂, _ | _⟩⟩
    · simp at hw
    · simp at hw
    · exact ndAuto2_q2_zero_ge_three u₁ u₂
    · simp at hw
  refine ⟨ndAuto2, {3}, ndCost2, ndLyap2, 1, 0, fun _ ↦ 0, fun _ ↦ [0, 1],
    ?_, ?_, ?_, ?_, zero_lt_one, ?_, hmpc 0, ?_, fun _ ↦ by simp⟩
  · rw [ControlAutomaton.isNonblocking_iff]
    intro x u
    let w2 : Fin 4 → Fin 2 → Fin 4
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 3
      | 1, 1 => 0
      | 2, 0 => 0
      | 2, 1 => 3
      | 3, _ => 3
    refine ⟨w2 x u, ?_⟩
    fin_cases x <;> fin_cases u <;> simp [ControlAutomaton.mem_post_iff, ndAuto2, w2]
  · intro x _; by_cases hx : x = 3 <;> simp [ndCost2, hx]
  · rw [isControlLyapunovOn_iff]
    refine ⟨fun _ hx ↦ (hx trivial).elim, fun x _ ↦ ?_⟩
    fin_cases x <;> dsimp
    · exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, by rw [ndAuto2_q1]; simp [ndLyap2]⟩
    · exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 0, by rw [ndAuto2_q1]; simp [ndLyap2]⟩
    · exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, by rw [ndAuto2_q1]; simp [ndLyap2]⟩
    · exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 0, by rw [ndAuto2_q1]; simp [ndLyap2]⟩
  · intro x; fin_cases x <;> simp [ndLyap2]
  · intro x hx _; simp [ndCost2, show x ≠ 3 by simpa using hx]
  · intro N
    rw [isMPCTraceUpTo_iff]
    refine ⟨rfl, fun k _ ↦ ⟨by decide, rfl, ?_, 0, [1], rfl, ?_⟩⟩
    · rw [h01, hmpc k]
    · simp [ControlAutomaton.mem_post_iff, ndAuto2]

end Counterexamples

end CostFloor

/-! ### Shrinking-horizon deadline convergence bound -/

section Deadline

section General

variable {X U : Type*}

/-- Indicator stage cost `targetIndicatorCost Xt x u` equal to `0` on `Xt` and `1` outside `Xt`.
-/
noncomputable def targetIndicatorCost (Xt : Set X) (x : X) (_ : U) : ℝ :=
  @ite ℝ (x ∈ Xt) (Classical.propDecidable _) 0 1

/-- Function-level definitional identity for `PaperLib.Dynamics.targetIndicatorCost`. -/
theorem targetIndicatorCost_def (Xt : Set X) :
    (targetIndicatorCost Xt : X → U → ℝ) =
      fun x _ ↦ @ite ℝ (x ∈ Xt) (Classical.propDecidable _) 0 1 := by rfl

/-- Inside the target set `Xt`, `PaperLib.Dynamics.targetIndicatorCost` evaluates to `0`. -/
@[simp, grind =]
lemma targetIndicatorCost_of_mem {Xt : Set X} {x : X} (hx : x ∈ Xt) (u : U) :
    targetIndicatorCost Xt x u = 0 := by
  rw [targetIndicatorCost, ite_eq_left hx]

/-- Outside the target set `Xt`, `PaperLib.Dynamics.targetIndicatorCost` evaluates to `1`. -/
@[simp, grind =]
lemma targetIndicatorCost_of_notMem {Xt : Set X} {x : X} (hx : x ∉ Xt) (u : U) :
    targetIndicatorCost Xt x u = 1 := by
  rw [targetIndicatorCost, ite_eq_right hx]

/-- `PaperLib.Dynamics.targetIndicatorCost` is everywhere nonnegative. -/
lemma targetIndicatorCost_nonneg (Xt : Set X) (x : X) (u : U) :
    0 ≤ targetIndicatorCost Xt x u := by
  by_cases hx : x ∈ Xt <;> simp [hx]

/-- Any state with `L x < 1` under a nonnegative control Lyapunov function `L` for
`targetIndicatorCost Xt` must lie in `Xt`. -/
theorem mem_of_lt_one_of_isControlLyapunovOn_targetIndicatorCost {S : ControlAutomaton X U}
    {Xt Xf : Set X} {L : X → EReal}
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_nonneg : ∀ y, 0 ≤ L y) {x : X} (hx_lt : L x < 1) :
    x ∈ Xt := by
  have hxXf : x ∈ Xf := by
    by_contra hx_not
    rw [(isControlLyapunovOn_iff.mp hL).1 x hx_not] at hx_lt
    exact not_top_lt hx_lt
  obtain ⟨_, htop, u, hu⟩ := (isControlLyapunovOn_iff.mp hL).2 x hxXf
  have hne : (S.post u x).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [qFromValue_cons_of_empty hemp, top_le_iff] at hu
    exact htop hu
  obtain ⟨x', hx'⟩ := hne
  by_contra hx_notXt
  have hstep : (1 : EReal) + L x' < 1 := by
    calc
      (1 : EReal) + L x'
        = (targetIndicatorCost Xt x u : EReal) + qFromValue S (targetIndicatorCost Xt) L x' [] := by
          rw [targetIndicatorCost_of_notMem hx_notXt, EReal.coe_one, qFromValue_nil]
      _ ≤ (targetIndicatorCost Xt x u : EReal) +
            sSup ((fun y ↦ qFromValue S (targetIndicatorCost Xt) L y []) '' S.post u x) :=
          add_le_add le_rfl (le_sSup (Set.mem_image_of_mem _ hx'))
      _ = qFromValue S (targetIndicatorCost Xt) L x [u] :=
          (qFromValue_cons_of_nonempty ⟨x', hx'⟩).symm
      _ ≤ L x := hu
      _ < 1 := hx_lt
  have hge : (1 : EReal) ≤ (1 : EReal) + L x' := by
    conv_lhs => rw [← add_zero (1 : EReal)]
    exact add_le_add le_rfl (hL_nonneg x')
  exact (hge.trans_lt hstep).false

/-- In particular, `L x ≤ 0` under a nonnegative control Lyapunov function for
`targetIndicatorCost Xt` implies `x ∈ Xt`. -/
theorem mem_of_nonpos_of_isControlLyapunovOn_targetIndicatorCost {S : ControlAutomaton X U}
    {Xt Xf : Set X} {L : X → EReal}
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_nonneg : ∀ y, 0 ≤ L y) {x : X} (hx_le : L x ≤ 0) :
    x ∈ Xt :=
  mem_of_lt_one_of_isControlLyapunovOn_targetIndicatorCost hL hL_nonneg
    (hx_le.trans_lt zero_lt_one)

/-- On a finite terminal set `Xf`, any control Lyapunov function `L` for `targetIndicatorCost Xt`
that is nonnegative on `Xf ∩ Xt` is automatically nonnegative on all of `X`. -/
theorem nonneg_of_isControlLyapunovOn_targetIndicatorCost_of_nonneg_on
    {S : ControlAutomaton X U} {Xt Xf : Set X} {L : X → EReal}
    (hXf : Xf.Finite)
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_xt : ∀ x ∈ Xf ∩ Xt, 0 ≤ L x) :
    ∀ x, 0 ≤ L x := by
  intro x
  by_cases hx : x ∈ Xf
  · have : Finite Xf := hXf.to_subtype
    have : Nonempty Xf := ⟨⟨x, hx⟩⟩
    obtain ⟨⟨x_min, hx_min⟩, hmin⟩ := Finite.exists_min (fun y : Xf ↦ L y.1)
    have hxmin_xt : x_min ∈ Xt := by
      by_contra hx_notXt
      obtain ⟨hbot, htop, u, hu⟩ := (isControlLyapunovOn_iff.mp hL).2 x_min hx_min
      have hne : (S.post u x_min).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        rw [qFromValue_cons_of_empty hemp, top_le_iff] at hu
        exact htop hu
      obtain ⟨x', hx'⟩ := hne
      have hle_step : (1 : EReal) + L x' ≤ L x_min := by
        calc
          (1 : EReal) + L x'
            = (targetIndicatorCost Xt x_min u : EReal) +
                qFromValue S (targetIndicatorCost Xt) L x' [] := by
              rw [targetIndicatorCost_of_notMem hx_notXt, EReal.coe_one, qFromValue_nil]
          _ ≤ qFromValue S (targetIndicatorCost Xt) L x_min [u] := by
              rw [qFromValue_cons_of_nonempty ⟨x', hx'⟩]
              exact add_le_add le_rfl (le_sSup (Set.mem_image_of_mem _ hx'))
          _ ≤ L x_min := hu
      have hx'Xf : x' ∈ Xf := by
        by_contra hx'_not
        have htop' : L x' = ⊤ := (isControlLyapunovOn_iff.mp hL).1 x' hx'_not
        rw [htop', ← EReal.coe_one, EReal.coe_add_top, top_le_iff] at hle_step
        exact htop hle_step
      have hmin_le : L x_min ≤ L x' := hmin ⟨x', hx'Xf⟩
      have hcoe : ((L x_min).toReal : EReal) = L x_min := EReal.coe_toReal htop hbot
      have hcontra : (1 : EReal) + ((L x_min).toReal : EReal) ≤
          (0 : EReal) + ((L x_min).toReal : EReal) := by
        rw [zero_add, hcoe]
        exact (add_le_add le_rfl hmin_le).trans hle_step
      rw [EReal.add_le_add_iff_coe_right] at hcontra
      exact not_le_of_gt (zero_lt_one : (0 : EReal) < 1) hcontra
    exact (hL_xt x_min ⟨hx_min, hxmin_xt⟩).trans (hmin ⟨x, hx⟩)
  · rw [(isControlLyapunovOn_iff.mp hL).1 x hx]
    exact le_top

/-- On a finite terminal set `Xf`, any control Lyapunov function `L` for `targetIndicatorCost Xt`
vanishing on `Xt` is automatically nonnegative on all of `X`. -/
theorem nonneg_of_isControlLyapunovOn_targetIndicatorCost_of_finite
    {S : ControlAutomaton X U} {Xt Xf : Set X} {L : X → EReal}
    (hXf : Xf.Finite)
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_xt : ∀ x ∈ Xt, L x = 0) :
    ∀ x, 0 ≤ L x :=
  nonneg_of_isControlLyapunovOn_targetIndicatorCost_of_nonneg_on hXf hL
    (fun x hx ↦ (hL_xt x hx.2).ge)

private lemma mpcValue_succ_lt_top_of_deadline_step {S : ControlAutomaton X U} {Xt Xf : Set X}
    {L : X → EReal} {H T : ℕ} {V : ℕ → X → EReal} {Q : ℕ → X → List U → EReal}
    {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N k : ℕ}
    (hS : S.IsDeterministic)
    (hH : 0 < H)
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_xt : ∀ x ∈ Xt, L x = 0)
    (hV : ∀ i ≤ T, ∀ x, V i x ≠ ⊥ ∧ (V i x < ⊤ ↔ L x ≤ (i : EReal)))
    (hQ : ∀ j ≤ T, ∀ x (w : List U), w.length = H →
      Q j x w = qFromValue S (targetIndicatorCost Xt) (V (T - (j + H))) x
        (w.take (min H (T - j))))
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us N)
    (hkN : k < N)
    (hkT : k < T)
    (hfin_k : mpcValue H Q k (xs k) < ⊤) :
    mpcValue H Q (k + 1) (xs (k + 1)) < ⊤ := by
  have hk_le : k ≤ T := Nat.le_of_lt hkT
  have hk1_le : k + 1 ≤ T := hkT
  rcases (isMPCTraceUpTo_iff.mp htrace).2 k hkN with
    ⟨_, hlen, hopt, u₁, tail, hus_eq, hxs_succ⟩
  have htail_len : tail.length + 1 = H := by simpa [hus_eq] using hlen
  have hm_pos : 0 < min H (T - k) := lt_min hH (Nat.sub_pos_of_lt hkT)
  have hm_eq : min H (T - k) = (min H (T - k) - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
  let m' := min H (T - k) - 1
  let w := tail.take m'
  have htake_cons : (u₁ :: tail).take (min H (T - k)) = u₁ :: w := by rw [hm_eq]; rfl
  have hq_fin :
      qFromValue S (targetIndicatorCost Xt) (V (T - (k + H))) (xs k) (u₁ :: w) < ⊤ := by
    have h1 : Q k (xs k) (u₁ :: tail) < ⊤ := by rw [← hus_eq, hopt]; exact hfin_k
    rw [hQ k hk_le (xs k) (u₁ :: tail) (hus_eq ▸ hlen), htake_cons] at h1
    exact h1
  have hw_fin : qFromValue S (targetIndicatorCost Xt) (V (T - (k + H))) (xs (k + 1)) w < ⊤ := by
    rw [qFromValue_cons_of_eq_singleton (hS.post_eq_singleton hxs_succ),
      coe_add_lt_top_iff'] at hq_fin
    exact hq_fin
  by_cases hsub : k + H < T
  · have hm'_eq : m' = tail.length := by dsimp [m']; omega
    have hw_tail : w = tail := by dsimp [w]; rw [hm'_eq, List.take_length]
    rw [hw_tail] at hw_fin
    obtain ⟨x', hsteps, hVx'⟩ :=
      (hS.qFromValue_lt_top_iff (targetIndicatorCost Xt) (V (T - (k + H)))
        (xs (k + 1)) tail).mp hw_fin
    have hLx' : L x' ≤ ((T - (k + H) : ℕ) : EReal) :=
      (hV (T - (k + H)) (Nat.sub_le _ _) x').2.mp hVx'
    have hx'Xf : x' ∈ Xf := by
      by_contra hx'_not
      have htop_x' : L x' < ⊤ :=
        hLx'.trans_lt (EReal.coe_natCast ▸ EReal.coe_lt_top _)
      rw [(isControlLyapunovOn_iff.mp hL).1 x' hx'_not] at htop_x'
      exact lt_irrefl ⊤ htop_x'
    obtain ⟨_, htop', u', hu'⟩ := (isControlLyapunovOn_iff.mp hL).2 x' hx'Xf
    have hne_u' : (S.post u' x').Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      rw [qFromValue_cons_of_empty hemp, top_le_iff] at hu'
      exact htop' hu'
    obtain ⟨x'', hx''⟩ := hne_u'
    have hstep_u' : (targetIndicatorCost Xt x' u' : EReal) + L x'' ≤ L x' := by
      rw [qFromValue_cons_of_eq_singleton (hS.post_eq_singleton hx''), qFromValue_nil] at hu'
      exact hu'
    let rnext := T - (k + 1 + H)
    have hr_succ : T - (k + H) = rnext + 1 := by dsimp [rnext]; omega
    have hLx'' : L x'' ≤ (rnext : EReal) := by
      by_cases hx'Xt : x' ∈ Xt
      · rw [targetIndicatorCost_of_mem hx'Xt, EReal.coe_zero, zero_add, hL_xt x' hx'Xt]
          at hstep_u'
        have hr_nonneg : (0 : EReal) ≤ (rnext : EReal) := by
          rw [← EReal.coe_natCast]
          exact EReal.coe_nonneg.mpr (Nat.cast_nonneg rnext)
        exact hstep_u'.trans hr_nonneg
      · rw [targetIndicatorCost_of_notMem hx'Xt, EReal.coe_one] at hstep_u'
        have hbound : (1 : EReal) + L x'' ≤ (1 : EReal) + (rnext : EReal) := by
          calc
            (1 : EReal) + L x'' ≤ L x' := hstep_u'
            _ ≤ ((rnext + 1 : ℕ) : EReal) := hr_succ ▸ hLx'
            _ = (1 : EReal) + (rnext : EReal) := by push_cast; rw [add_comm]
        exact (EReal.add_le_add_iff_coe_left 1).mp hbound
    have hVx'' : V rnext x'' < ⊤ := (hV rnext (Nat.sub_le _ _) x'').2.mpr hLx''
    have hcand_len : (tail ++ [u']).length = H := by simp [htail_len]
    have hmin_next : min H (T - (k + 1)) = H := by omega
    have hsteps_cand : S.Steps (xs (k + 1)) (tail ++ [u']) x'' :=
      ControlAutomaton.steps_append_iff.mpr
        ⟨x', hsteps, ControlAutomaton.steps_singleton_iff.mpr hx''⟩
    have hq_cand :
        qFromValue S (targetIndicatorCost Xt) (V rnext) (xs (k + 1)) (tail ++ [u']) < ⊤ :=
      (hS.qFromValue_lt_top_iff _ _ _ _).mpr ⟨x'', hsteps_cand, hVx''⟩
    refine (mpcValue_le_of_length_eq hcand_len).trans_lt ?_
    rw [hQ (k + 1) hk1_le (xs (k + 1)) (tail ++ [u']) hcand_len, hmin_next,
      List.take_of_length_le hcand_len.le]
    exact hq_cand
  · have hr0 : T - (k + H) = 0 := by omega
    have hr0' : T - (k + 1 + H) = 0 := by omega
    have hm'_eq : m' = T - (k + 1) := by dsimp [m']; omega
    have hw_len : w.length = T - (k + 1) := by
      dsimp [w]; rw [List.length_take, hm'_eq]; omega
    let w_cand := w ++ List.replicate (H - (T - (k + 1))) u₁
    have hcand_len : w_cand.length = H := by
      dsimp [w_cand]; rw [List.length_append, hw_len, List.length_replicate]; omega
    have hmin_next : min H (T - (k + 1)) = w.length := by rw [hw_len]; omega
    have htake_cand : w_cand.take (min H (T - (k + 1))) = w := by
      dsimp [w_cand]; rw [hmin_next, List.take_left]
    rw [hr0] at hw_fin
    refine (mpcValue_le_of_length_eq hcand_len).trans_lt ?_
    rw [hQ (k + 1) hk1_le (xs (k + 1)) w_cand hcand_len, hr0', htake_cand]
    exact hw_fin

/-- Under the shrinking-horizon Q-family with deadline `T`, any receding-horizon execution trace
that has not reached `Xt` before step `T` satisfies `xs T ∈ Xt` at step `T`. -/
theorem IsMPCTraceUpTo.mem_target_at_deadline {S : ControlAutomaton X U} {Xt Xf : Set X}
    {L : X → EReal} {H T : ℕ} {V : ℕ → X → EReal} {Q : ℕ → X → List U → EReal}
    {x₀ : X} {xs : ℕ → X} {us : ℕ → List U}
    (hS : S.IsDeterministic)
    (hH : 0 < H)
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_xt : ∀ x ∈ Xt, L x = 0)
    (hL_nonneg : ∀ x, 0 ≤ L x)
    (hV : ∀ i ≤ T, ∀ x, V i x ≠ ⊥ ∧ (V i x < ⊤ ↔ L x ≤ (i : EReal)))
    (hQ : ∀ k ≤ T, ∀ x (w : List U), w.length = H →
      Q k x w = qFromValue S (targetIndicatorCost Xt) (V (T - (k + H))) x
        (w.take (min H (T - k))))
    (hv₀ : mpcValue H Q 0 x₀ < ⊤)
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us T) :
    xs T ∈ Xt := by
  have hind : ∀ k ≤ T, mpcValue H Q k (xs k) < ⊤ := by
    intro k hkT_le
    induction k with
    | zero => rw [(isMPCTraceUpTo_iff.mp htrace).1]; exact hv₀
    | succ k ih =>
      exact mpcValue_succ_lt_top_of_deadline_step hS hH hL hL_xt hV hQ htrace hkT_le hkT_le
        (ih (Nat.le_of_lt hkT_le))
  have hfin_T : mpcValue H Q T (xs T) < ⊤ := hind T le_rfl
  rw [mpcValue_apply, sInf_lt_iff] at hfin_T
  rcases hfin_T with ⟨_, ⟨w_T, hw_T, rfl⟩, hQT⟩
  rw [hQ T le_rfl (xs T) w_T hw_T, Nat.sub_self, min_zero, List.take_zero,
    Nat.sub_eq_zero_of_le (Nat.le_add_right T H), qFromValue_nil] at hQT
  have hL_le : L (xs T) ≤ 0 := by simpa using (hV 0 (Nat.zero_le T) (xs T)).2.mp hQT
  exact mem_of_nonpos_of_isControlLyapunovOn_targetIndicatorCost hL hL_nonneg hL_le

/-- Deadline-`T` convergence bound for deterministic shrinking-horizon receding-horizon control:
every pre-target execution trace segment `IsMPCTraceUpTo S Xt H Q x₀ xs us N` satisfies `N ≤ T`. -/
theorem IsMPCTraceUpTo.le_deadline_of_targetIndicatorCost {S : ControlAutomaton X U}
    {Xt Xf : Set X} {L : X → EReal} {H T : ℕ} {V : ℕ → X → EReal}
    {Q : ℕ → X → List U → EReal} {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N : ℕ}
    (hS : S.IsDeterministic)
    (hH : 0 < H)
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_xt : ∀ x ∈ Xt, L x = 0)
    (hL_nonneg : ∀ x, 0 ≤ L x)
    (hV : ∀ i ≤ T, ∀ x, V i x ≠ ⊥ ∧ (V i x < ⊤ ↔ L x ≤ (i : EReal)))
    (hQ : ∀ k ≤ T, ∀ x (w : List U), w.length = H →
      Q k x w = qFromValue S (targetIndicatorCost Xt) (V (T - (k + H))) x
        (w.take (min H (T - k))))
    (hv₀ : mpcValue H Q 0 x₀ < ⊤)
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us N) :
    N ≤ T := by
  by_contra! hTN
  have hmem : xs T ∈ Xt :=
    (htrace.mono hTN.le).mem_target_at_deadline hS hH hL hL_xt hL_nonneg hV hQ hv₀
  exact ((isMPCTraceUpTo_iff.mp htrace).2 T hTN).1 hmem

/-- Specialization of `IsMPCTraceUpTo.le_deadline_of_targetIndicatorCost` to finite terminal sets
`Xf`, discharging `0 ≤ L x` automatically from `L = 0` on `Xt`. -/
theorem IsMPCTraceUpTo.le_deadline_of_targetIndicatorCost_of_finite {S : ControlAutomaton X U}
    {Xt Xf : Set X} {L : X → EReal} {H T : ℕ} {V : ℕ → X → EReal}
    {Q : ℕ → X → List U → EReal} {x₀ : X} {xs : ℕ → X} {us : ℕ → List U} {N : ℕ}
    (hS : S.IsDeterministic)
    (hH : 0 < H)
    (hXf : Xf.Finite)
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_xt : ∀ x ∈ Xt, L x = 0)
    (hV : ∀ i ≤ T, ∀ x, V i x ≠ ⊥ ∧ (V i x < ⊤ ↔ L x ≤ (i : EReal)))
    (hQ : ∀ k ≤ T, ∀ x (w : List U), w.length = H →
      Q k x w = qFromValue S (targetIndicatorCost Xt) (V (T - (k + H))) x
        (w.take (min H (T - k))))
    (hv₀ : mpcValue H Q 0 x₀ < ⊤)
    (htrace : IsMPCTraceUpTo S Xt H Q x₀ xs us N) :
    N ≤ T :=
  htrace.le_deadline_of_targetIndicatorCost hS hH hL hL_xt
    (nonneg_of_isControlLyapunovOn_targetIndicatorCost_of_finite hXf hL hL_xt) hV hQ hv₀

/-- Over a finite nonempty input alphabet `U`, under the deterministic shrinking-horizon hypotheses
with deadline `T`, there exists a terminating receding-horizon execution trace reaching `Xt` in
`N ≤ T` steps. -/
theorem exists_isTerminatingMPCTrace_le_deadline [Finite U] [Nonempty U]
    {S : ControlAutomaton X U} {Xt Xf : Set X} {L : X → EReal} {H T : ℕ}
    {V : ℕ → X → EReal} {Q : ℕ → X → List U → EReal} {x₀ : X}
    (hS : S.IsDeterministic)
    (hH : 0 < H)
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_xt : ∀ x ∈ Xt, L x = 0)
    (hL_nonneg : ∀ x, 0 ≤ L x)
    (hV : ∀ i ≤ T, ∀ x, V i x ≠ ⊥ ∧ (V i x < ⊤ ↔ L x ≤ (i : EReal)))
    (hQ : ∀ k ≤ T, ∀ x (w : List U), w.length = H →
      Q k x w = qFromValue S (targetIndicatorCost Xt) (V (T - (k + H))) x
        (w.take (min H (T - k))))
    (hv₀ : mpcValue H Q 0 x₀ < ⊤) :
    ∃ (N : ℕ) (xs : ℕ → X) (us : ℕ → List U),
      IsTerminatingMPCTrace S Xt H Q x₀ xs us N ∧ N ≤ T := by
  classical
  let xs := greedyStates S H Q x₀
  let us := greedyInputs S H Q x₀
  have hprefix : ∀ M ≤ T, (∀ k < M, xs k ∉ Xt) →
      IsMPCTraceUpTo S Xt H Q x₀ xs us M ∧ mpcValue H Q M (xs M) < ⊤ := by
    intro M hMT hnot
    induction M with
    | zero => exact ⟨isMPCTraceUpTo_zero_iff.mpr rfl, hv₀⟩
    | succ m ih =>
      have hmT : m < T := hMT
      have hm_le : m ≤ T := Nat.le_of_lt hmT
      obtain ⟨htrace_m, hfin_m⟩ := ih hm_le (fun k hk ↦ hnot k (Nat.lt_succ_of_lt hk))
      have hxm : xs m ∉ Xt := hnot m (Nat.lt_succ_self m)
      have hpost : ∀ u₁ tail, us m = u₁ :: tail → (S.post u₁ (xs m)).Nonempty := by
        intro u₁ tail hgw
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        have hspec := greedyWord_spec H Q m (xs m)
        have hm_pos : 0 < min H (T - m) := lt_min hH (Nat.sub_pos_of_lt hmT)
        have hm_eq : min H (T - m) = (min H (T - m) - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
        have htake : (u₁ :: tail).take (min H (T - m)) =
            u₁ :: tail.take (min H (T - m) - 1) := by rw [hm_eq]; rfl
        have htop : Q m (xs m) (us m) = ⊤ := by
          rw [hgw, hQ m hm_le (xs m) (u₁ :: tail) (hgw ▸ hspec.1), htake,
            qFromValue_cons_of_empty hemp]
        exact hfin_m.ne (hspec.2.symm.trans htop)
      have htrace_succ := isMPCTraceUpTo_greedy_step hH htrace_m hxm hpost
      have hfin_succ := mpcValue_succ_lt_top_of_deadline_step hS hH hL hL_xt hV hQ
        htrace_succ (Nat.lt_succ_self m) hmT hfin_m
      exact ⟨htrace_succ, hfin_succ⟩
  have hex_hit : ∃ k ≤ T, xs k ∈ Xt := by
    by_contra! hnever
    obtain ⟨htraceT, _⟩ := hprefix T le_rfl (fun k hk ↦ hnever k hk.le)
    exact hnever T le_rfl (htraceT.mem_target_at_deadline hS hH hL hL_xt hL_nonneg hV hQ hv₀)
  have hex_any : ∃ k, xs k ∈ Xt := by rcases hex_hit with ⟨k, _, hk⟩; exact ⟨k, hk⟩
  let N := Nat.find hex_any
  have hN_mem : xs N ∈ Xt := Nat.find_spec hex_any
  have hN_le : N ≤ T := by
    rcases hex_hit with ⟨k, hkT, hk_mem⟩
    exact (Nat.find_min' hex_any hk_mem).trans hkT
  obtain ⟨htraceN, _⟩ := hprefix N hN_le (fun k hk ↦ Nat.find_min hex_any hk)
  exact ⟨N, xs, us, ⟨htraceN, hN_mem⟩, hN_le⟩

/-- Specialization of `exists_isTerminatingMPCTrace_le_deadline` to finite terminal sets `Xf`,
discharging `0 ≤ L x` automatically from `L = 0` on `Xt`. -/
theorem exists_isTerminatingMPCTrace_le_deadline_of_finite [Finite U] [Nonempty U]
    {S : ControlAutomaton X U} {Xt Xf : Set X} {L : X → EReal} {H T : ℕ}
    {V : ℕ → X → EReal} {Q : ℕ → X → List U → EReal} {x₀ : X}
    (hS : S.IsDeterministic)
    (hH : 0 < H)
    (hXf : Xf.Finite)
    (hL : IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L)
    (hL_xt : ∀ x ∈ Xt, L x = 0)
    (hV : ∀ i ≤ T, ∀ x, V i x ≠ ⊥ ∧ (V i x < ⊤ ↔ L x ≤ (i : EReal)))
    (hQ : ∀ k ≤ T, ∀ x (w : List U), w.length = H →
      Q k x w = qFromValue S (targetIndicatorCost Xt) (V (T - (k + H))) x
        (w.take (min H (T - k))))
    (hv₀ : mpcValue H Q 0 x₀ < ⊤) :
    ∃ (N : ℕ) (xs : ℕ → X) (us : ℕ → List U),
      IsTerminatingMPCTrace S Xt H Q x₀ xs us N ∧ N ≤ T :=
  exists_isTerminatingMPCTrace_le_deadline hS hH hL hL_xt
    (nonneg_of_isControlLyapunovOn_targetIndicatorCost_of_finite hXf hL hL_xt) hV hQ hv₀

end General

/-! ### Continuous-state sharpness counterexamples on `ℝ` without `0 ≤ L` -/

section RealCounterexamples

private def realDivAuto : ControlAutomaton ℝ Unit where
  step x _ := {x' | (x ≤ 0 ∧ x' = 0) ∨ (0 < x ∧ x' = x + 1)}

private noncomputable def realDivLyap (x : ℝ) : EReal :=
  @ite EReal (x ≤ 0) (Classical.propDecidable _) 0 ((-x : ℝ) : EReal)

/-- Sharpness of `0 ≤ L` in shrinking-horizon deadline convergence over `X = ℝ` and `U = Unit`:
with `Xt = Set.Iic 0`, `Xf = Set.univ`, `T = 1`, `H = 1`, and a sign-indefinite control Lyapunov
function `L` vanishing on `Xt`, there exists a deterministic automaton and initial state `x₀ = 1`
with `mpcValue 1 Q 0 x₀ < ⊤` whose receding-horizon trajectory `xs k = k + 1` diverges away from
`Xt` for all `N : ℕ`. -/
theorem exists_real_negative_lyapunov_mpc_divergent :
    ∃ (S : ControlAutomaton ℝ Unit) (Xt Xf : Set ℝ) (L : ℝ → EReal)
      (V : ℕ → ℝ → EReal) (Q : ℕ → ℝ → List Unit → EReal)
      (x₀ : ℝ) (xs : ℕ → ℝ) (us : ℕ → List Unit),
      S.IsDeterministic ∧
      IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L ∧
      (∀ x ∈ Xt, L x = 0) ∧
      (∀ i ≤ 1, ∀ x, V i x ≠ ⊥ ∧ (V i x < ⊤ ↔ L x ≤ (i : EReal))) ∧
      (∀ k ≤ 1, ∀ x (w : List Unit), w.length = 1 →
        Q k x w = qFromValue S (targetIndicatorCost Xt) (V (1 - (k + 1))) x
          (w.take (min 1 (1 - k)))) ∧
      mpcValue 1 Q 0 x₀ < ⊤ ∧
      (∀ N, IsMPCTraceUpTo S Xt 1 Q x₀ xs us N) ∧
      (∀ N, xs N ∉ Xt) := by
  let Xt : Set ℝ := Set.Iic 0
  let V : ℕ → ℝ → EReal := fun _ _ ↦ 0
  let Q : ℕ → ℝ → List Unit → EReal := fun k x w ↦
    qFromValue realDivAuto (targetIndicatorCost Xt) (V (1 - (k + 1))) x (w.take (min 1 (1 - k)))
  refine ⟨realDivAuto, Xt, Set.univ, realDivLyap, V, Q, 1, fun k ↦ (k : ℝ) + 1, fun _ ↦ [()],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ControlAutomaton.isDeterministic_iff]
    intro x _ y₁ hy₁ y₂ hy₂
    rw [ControlAutomaton.mem_post_iff] at hy₁ hy₂
    rcases hy₁ with ⟨hx₁, rfl⟩ | ⟨hx₁, rfl⟩ <;> rcases hy₂ with ⟨hx₂, rfl⟩ | ⟨hx₂, rfl⟩
    · rfl
    · linarith
    · linarith
    · rfl
  · rw [isControlLyapunovOn_iff]
    refine ⟨fun _ hx ↦ (hx trivial).elim, fun x _ ↦ ?_⟩
    by_cases hx : x ≤ 0
    · have hp : realDivAuto.post () x = {0} := by
        ext x'
        simp only [ControlAutomaton.mem_post_iff, realDivAuto, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim And.right (fun h' ↦ by linarith [h'.1]), fun h ↦ Or.inl ⟨hx, h⟩⟩
      refine ⟨by simp [realDivLyap, hx], by simp [realDivLyap, hx], (), ?_⟩
      rw [qFromValue_cons_of_eq_singleton hp, qFromValue_nil, targetIndicatorCost_of_mem hx]
      simp [realDivLyap, hx]
    · have hx_pos : 0 < x := lt_of_not_ge hx
      have hx1_not : ¬ x + 1 ≤ 0 := by linarith
      have hp : realDivAuto.post () x = {x + 1} := by
        ext x'
        simp only [ControlAutomaton.mem_post_iff, realDivAuto, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h' ↦ by linarith [h'.1]) And.right,
          fun h ↦ Or.inr ⟨hx_pos, h⟩⟩
      refine ⟨by simp [realDivLyap, hx], by simp [realDivLyap, hx], (), ?_⟩
      rw [qFromValue_cons_of_eq_singleton hp, qFromValue_nil, targetIndicatorCost_of_notMem hx]
      have hL1 : realDivLyap (x + 1) = ((-(x + 1) : ℝ) : EReal) := by
        rw [realDivLyap, ite_eq_right hx1_not]
      have hLx : realDivLyap x = ((-x : ℝ) : EReal) := by
        rw [realDivLyap, ite_eq_right hx]
      rw [hL1, hLx, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · intro x hx
    have hx' : x ≤ 0 := hx
    rw [realDivLyap, ite_eq_left hx']
  · intro i _ x
    refine ⟨EReal.zero_ne_bot, ⟨fun _ ↦ ?_, fun _ ↦ EReal.zero_lt_top⟩⟩
    by_cases hx : x ≤ 0
    · rw [realDivLyap, ite_eq_left hx, ← EReal.coe_natCast]
      exact EReal.coe_nonneg.mpr (Nat.cast_nonneg i)
    · rw [realDivLyap, ite_eq_right hx, ← EReal.coe_natCast, EReal.coe_le_coe_iff]
      linarith
  · intro _ _ _ _ _; rfl
  · have hp : realDivAuto.post () 1 = {2} := by
      ext x'
      simp only [ControlAutomaton.mem_post_iff, realDivAuto, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, rfl⟩) <;> linarith
      · rintro rfl; exact Or.inr ⟨zero_lt_one, by norm_num⟩
    refine (mpcValue_le_of_length_eq (w := [()]) rfl).trans_lt ?_
    have htake : ([()] : List Unit).take (min 1 (1 - 0)) = [()] := by simp
    dsimp [Q, V]
    rw [htake, qFromValue_cons_of_eq_singleton hp, qFromValue_nil]
    exact (coe_add_lt_top_iff' _ 0).mpr EReal.zero_lt_top
  · intro N
    rw [isMPCTraceUpTo_iff]
    refine ⟨by norm_num, fun k _ ↦ ?_⟩
    have hk_not : (k : ℝ) + 1 ∉ Xt := by
      change ¬ (k : ℝ) + 1 ≤ 0
      linarith
    refine ⟨hk_not, rfl, ?_, (), [], rfl, ?_⟩
    · refine le_antisymm ?_ (mpcValue_le_of_length_eq rfl)
      rw [mpcValue_apply]
      refine le_sInf ?_
      rintro _ ⟨w, hw, rfl⟩
      rcases w with _ | ⟨⟨⟩, _ | _⟩ <;> simp at hw ⊢
    · rw [ControlAutomaton.mem_post_iff]
      refine Or.inr ⟨by positivity, ?_⟩
      push_cast; ring
  · intro N
    change ¬ (N : ℝ) + 1 ≤ 0
    linarith

private def realShiftAuto : ControlAutomaton ℝ Unit where
  step x _ := {x' | (x = 0 ∧ x' = 0) ∨ (x ≠ 0 ∧ x' = x - 1)}

/-- Sharpness of `0 ≤ L` in shrinking-horizon deadline convergence over `X = ℝ` even when
`0 < L x₀`: with `Xt = {0}`, `Xf = Set.univ`, `L x = x`, `T = 1`, `H = 1`, and `x₀ = 1 / 2`, the
unique receding-horizon trace `xs k = 1 / 2 - k` satisfies `0 < L x₀` and `mpcValue 1 Q 0 x₀ < ⊤`
yet never reaches `Xt`. -/
theorem exists_real_pos_init_lyapunov_mpc_divergent :
    ∃ (S : ControlAutomaton ℝ Unit) (Xt Xf : Set ℝ) (L : ℝ → EReal)
      (V : ℕ → ℝ → EReal) (Q : ℕ → ℝ → List Unit → EReal)
      (x₀ : ℝ) (xs : ℕ → ℝ) (us : ℕ → List Unit),
      S.IsDeterministic ∧
      IsControlLyapunovOn S (targetIndicatorCost Xt) Xf L ∧
      (∀ x ∈ Xt, L x = 0) ∧
      0 < L x₀ ∧
      (∀ i ≤ 1, ∀ x, V i x ≠ ⊥ ∧ (V i x < ⊤ ↔ L x ≤ (i : EReal))) ∧
      (∀ k ≤ 1, ∀ x (w : List Unit), w.length = 1 →
        Q k x w = qFromValue S (targetIndicatorCost Xt) (V (1 - (k + 1))) x
          (w.take (min 1 (1 - k)))) ∧
      mpcValue 1 Q 0 x₀ < ⊤ ∧
      (∀ N, IsMPCTraceUpTo S Xt 1 Q x₀ xs us N) ∧
      (∀ N, xs N ∉ Xt) := by
  let Xt : Set ℝ := {0}
  let L : ℝ → EReal := fun x ↦ (x : EReal)
  let V : ℕ → ℝ → EReal := fun i x ↦
    @ite EReal (x ≤ (i : ℝ)) (Classical.propDecidable _) 0 ⊤
  let Q : ℕ → ℝ → List Unit → EReal := fun k x w ↦
    qFromValue realShiftAuto (targetIndicatorCost Xt) (V (1 - (k + 1))) x (w.take (min 1 (1 - k)))
  have hne_zero : ∀ k : ℕ, (1 / 2 : ℝ) - (k : ℝ) ≠ 0 := by
    intro k hk
    have h2k : ((2 * k : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    have hnat : 2 * k = 1 := Nat.cast_injective h2k
    omega
  refine ⟨realShiftAuto, Xt, Set.univ, L, V, Q, 1 / 2, fun k ↦ 1 / 2 - (k : ℝ), fun _ ↦ [()],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hne_zero⟩
  · rw [ControlAutomaton.isDeterministic_iff]
    intro x _ y₁ hy₁ y₂ hy₂
    rw [ControlAutomaton.mem_post_iff] at hy₁ hy₂
    rcases hy₁ with ⟨rfl, rfl⟩ | ⟨hx₁, rfl⟩ <;> rcases hy₂ with ⟨h0, rfl⟩ | ⟨hx₂, rfl⟩
    · rfl
    · exact (hx₂ rfl).elim
    · exact (hx₁ h0).elim
    · rfl
  · rw [isControlLyapunovOn_iff]
    refine ⟨fun _ hx ↦ (hx trivial).elim,
      fun x _ ↦ ⟨EReal.coe_ne_bot x, EReal.coe_ne_top x, (), ?_⟩⟩
    by_cases hx : x = 0
    · subst hx
      have hp : realShiftAuto.post () 0 = {0} := by
        ext x'; simp [ControlAutomaton.mem_post_iff, realShiftAuto]
      rw [qFromValue_cons_of_eq_singleton hp, qFromValue_nil,
        targetIndicatorCost_of_mem (Set.mem_singleton 0)]
      simp [L]
    · have hp : realShiftAuto.post () x = {x - 1} := by
        ext x'; simp [ControlAutomaton.mem_post_iff, realShiftAuto, hx]
      rw [qFromValue_cons_of_eq_singleton hp, qFromValue_nil,
        targetIndicatorCost_of_notMem (show x ∉ Xt by simpa [Xt] using hx)]
      change ((1 : ℝ) : EReal) + ((x - 1 : ℝ) : EReal) ≤ (x : EReal)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp [L]
  · exact EReal.coe_pos.mpr (by norm_num)
  · intro i _ x
    dsimp [V, L]
    by_cases hxi : x ≤ (i : ℝ)
    · rw [ite_eq_left hxi]
      refine ⟨EReal.zero_ne_bot, ⟨fun _ ↦ ?_, fun _ ↦ EReal.zero_lt_top⟩⟩
      rw [← EReal.coe_natCast, EReal.coe_le_coe_iff]
      exact hxi
    · rw [ite_eq_right hxi]
      refine ⟨top_ne_bot, ⟨fun h ↦ (lt_irrefl ⊤ h).elim, fun h ↦ ?_⟩⟩
      rw [← EReal.coe_natCast, EReal.coe_le_coe_iff] at h
      exact (hxi h).elim
  · intro _ _ _ _ _; rfl
  · have hp : realShiftAuto.post () (1 / 2 : ℝ) = {-1 / 2} := by
      ext x'
      simp only [ControlAutomaton.mem_post_iff, realShiftAuto, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, rfl⟩) <;> linarith
      · rintro rfl; exact Or.inr ⟨by norm_num, by norm_num⟩
    refine (mpcValue_le_of_length_eq (w := [()]) rfl).trans_lt ?_
    have htake : ([()] : List Unit).take (min 1 (1 - 0)) = [()] := by simp
    dsimp [Q, V]
    rw [htake, qFromValue_cons_of_eq_singleton hp, qFromValue_nil,
      ite_eq_left (by norm_num : (-1 / 2 : ℝ) ≤ ((0 : ℕ) : ℝ))]
    exact (coe_add_lt_top_iff' _ 0).mpr EReal.zero_lt_top
  · intro N
    rw [isMPCTraceUpTo_iff]
    refine ⟨by norm_num, fun k _ ↦ ⟨hne_zero k, rfl, ?_, (), [], rfl, ?_⟩⟩
    · refine le_antisymm ?_ (mpcValue_le_of_length_eq rfl)
      rw [mpcValue_apply]
      refine le_sInf ?_
      rintro _ ⟨w, hw, rfl⟩
      rcases w with _ | ⟨⟨⟩, _ | _⟩ <;> simp at hw ⊢
    · rw [ControlAutomaton.mem_post_iff]
      refine Or.inr ⟨hne_zero k, ?_⟩
      push_cast; ring

end RealCounterexamples

end Deadline

end PaperLib.Dynamics
