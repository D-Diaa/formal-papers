module

public import PaperLib.Computability.Complexity.SpaceComplexity
public import PaperLib.Computability.Complexity.MiddleStep

import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Savitch Middle-First Reachability Stack and Immerman–Szelepcsényi Inductive Counting

Formalization under standard Lean axioms of the abstract deterministic middle-first Savitch
reachability stack evaluator (`savitchStep_eval_frame`,
`savitchStackEval_eq_true_iff_acceptsInSpace`) and Immerman–Szelepcsényi inductive counting
certificates (`inductiveCount_exact`, `immermanSzelepcsenyi_inductiveCounting_compl`) over finite
directed graphs and `SpaceTM` configuration digraphs. The genuine Turing-machine-level theorems
(`savitch_nspace_quadratic_dspace` and `immermanSzelepcsenyi_nspace_compl`) are proved in
`SavitchMachine` and `ImmermanMachine`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.SavitchStackFrame`,
  `PaperLib.Computability.SchaeferHolantKernel.SavitchStackState`,
  `PaperLib.Computability.SchaeferHolantKernel.savitchStep`: deterministic middle-first Savitch
  reachability stack evaluator.
- `PaperLib.Computability.SchaeferHolantKernel.reachBall`,
  `PaperLib.Computability.SchaeferHolantKernel.InductiveCounterAcceptingRun`: inductive counting
  certificates.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.savitchStep_eval_frame`,
  `PaperLib.Computability.SchaeferHolantKernel.savitchStackEval_eq_true_iff_acceptsInSpace`:
  correctness and logarithmic stack-depth bound for the Savitch middle-first evaluator.
- `PaperLib.Computability.SchaeferHolantKernel.inductiveCount_exact`,
  `PaperLib.Computability.SchaeferHolantKernel.immermanSzelepcsenyi_inductiveCounting_compl`:
  Immerman–Szelepcsényi inductive counting theorem for non-reachability.

## References

- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. Syst. Sci. **4** (1970), 177–192, doi:10.1016/S0022-0000(70)80006-X.
- N. Immerman, *Nondeterministic space is closed under complementation*, SIAM J. Comput. **17**
  (1988), 935–938, doi:10.1137/0217058.
- R. Szelepcsényi, *The method of forced enumeration for nondeterministic automata*, Acta Inform.
  **26** (1988), 279–284, doi:10.1007/BF00299636.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 2: Savitch's Middle-First Recursive Reachability Stack Machine -/

/-- Call frame of the deterministic Savitch middle-first recursion stack. -/
structure SavitchStackFrame (V : Type u) : Type u where
  /-- Source vertex of the reachability subproblem. -/
  src : V
  /-- Destination vertex of the reachability subproblem. -/
  dst : V
  /-- Remaining halving depth (`2 ^ depth` maximum edges). -/
  depth : ℕ
  /-- Index of the candidate midpoint currently scanned. -/
  midIdx : ℕ
  /-- Phase flag (`false` for first half `src -> mid`, `true` for second half `mid -> dst`). -/
  phase : Bool

/-- Instantaneous state of the deterministic Savitch stack evaluator over `V`. -/
structure SavitchStackState (V : Type u) : Type u where
  /-- Active stack of pending call frames from top to bottom. -/
  frames : List (SavitchStackFrame V)
  /-- Optional Boolean return register (`none` while descending/expanding). -/
  result : Option Bool

/-- Initial Savitch stack state for query `(u, v)` at halving depth `k`. -/
@[expose] def savitchInitState {V : Type u} (k : ℕ) (u v : V) : SavitchStackState V :=
  ⟨[⟨u, v, k, 0, false⟩], none⟩

/-- One deterministic transition of the Savitch middle-first stack evaluator. -/
def savitchStep {V : Type u} (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj]
    {N : ℕ} (enum : Fin N → V) (st : SavitchStackState V) : SavitchStackState V :=
  match st.result, st.frames with
  | none, [] => ⟨[], some false⟩
  | none, f :: rest =>
    match f.depth with
    | 0 => ⟨rest, some (decide (f.src = f.dst ∨ D.Adj f.src f.dst))⟩
    | k' + 1 =>
      if h : f.midIdx < N then
        let w := enum ⟨f.midIdx, h⟩
        if f.phase then ⟨⟨w, f.dst, k', 0, false⟩ :: f :: rest, none⟩
        else ⟨⟨f.src, w, k', 0, false⟩ :: f :: rest, none⟩
      else ⟨rest, some false⟩
  | some b, [] => ⟨[], some b⟩
  | some b, f :: rest =>
    if f.phase then
      if b then ⟨rest, some true⟩
      else ⟨{ f with midIdx := f.midIdx + 1, phase := false } :: rest, none⟩
    else
      if b then ⟨{ f with phase := true } :: rest, none⟩
      else ⟨{ f with midIdx := f.midIdx + 1, phase := false } :: rest, none⟩

private lemma iter_concat {α : Type u} {step : α → α} {x y z : α} {t₁ t₂ : ℕ} {P : α → Prop}
    (h₁ : step^[t₁] x = y) (hp₁ : ∀ t ≤ t₁, P (step^[t] x))
    (h₂ : step^[t₂] y = z) (hp₂ : ∀ t ≤ t₂, P (step^[t] y)) :
    step^[t₁ + t₂] x = z ∧ ∀ t ≤ t₁ + t₂, P (step^[t] x) := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h₁, h₂], fun t ht ↦ ?_⟩
  by_cases hle : t ≤ t₁
  · exact hp₁ t hle
  · rw [show t = t₁ + (t - t₁) by omega, add_comm, Function.iterate_add_apply, h₁]
    exact hp₂ (t - t₁) (by omega)

private lemma iter_step {α : Type u} {step : α → α} {x y z : α} {t₁ : ℕ} {P : α → Prop}
    (h₁ : step^[t₁] x = y) (hp₁ : ∀ t ≤ t₁, P (step^[t] x)) (hs : step y = z) (hz : P z) :
    step^[t₁ + 1] x = z ∧ ∀ t ≤ t₁ + 1, P (step^[t] x) :=
  iter_concat h₁ hp₁ (by simp [hs]) (fun t ht ↦ by
    interval_cases t; · exact h₁ ▸ hp₁ t₁ le_rfl
    · simpa [hs] using hz)

private lemma savitch_exists_step {N j : ℕ} (hj : j < N) (Q : Fin N → Prop)
    [DecidablePred Q] (hfalse : ¬ Q ⟨j, hj⟩) :
    decide (∃ i : Fin N, j + 1 ≤ i.val ∧ Q i) = decide (∃ i : Fin N, j ≤ i.val ∧ Q i) := by
  apply decide_eq_decide.mpr
  refine ⟨fun ⟨i, hi, hq⟩ ↦ ⟨i, by omega, hq⟩, fun ⟨i, hi, hq⟩ ↦ ?_⟩
  by_cases hij : i.val = j
  · exact (hfalse ((Fin.ext hij : i = ⟨j, hj⟩) ▸ hq)).elim
  · exact ⟨i, by omega, hq⟩

private lemma savitchStep_eval_loop {V : Type u} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (e : V ≃ Fin (Fintype.card V)) (k : ℕ)
    (ih : ∀ (u v : V) (rest : List (SavitchStackFrame V)),
      ∃ steps, (savitchStep D e.symm)^[steps] ⟨⟨u, v, k, 0, false⟩ :: rest, none⟩ =
        ⟨rest, some (D.savitchDec k u v)⟩ ∧
      ∀ t ≤ steps, ((savitchStep D e.symm)^[t]
        ⟨⟨u, v, k, 0, false⟩ :: rest, none⟩).frames.length ≤ rest.length + k + 1) :
    ∀ (rem j : ℕ), j + rem = Fintype.card V → ∀ (u v : V) (rest : List (SavitchStackFrame V)),
      ∃ steps, (savitchStep D e.symm)^[steps] ⟨⟨u, v, k + 1, j, false⟩ :: rest, none⟩ =
        ⟨rest, some (decide (∃ i : Fin (Fintype.card V), j ≤ i.val ∧
          D.savitchDec k u (e.symm i) = true ∧ D.savitchDec k (e.symm i) v = true))⟩ ∧
      ∀ t ≤ steps, ((savitchStep D e.symm)^[t]
        ⟨⟨u, v, k + 1, j, false⟩ :: rest, none⟩).frames.length ≤ rest.length + (k + 1) + 1 := by
  intro rem; induction rem with
  | zero =>
    intro j hj u v rest; obtain rfl : j = Fintype.card V := by omega
    refine ⟨1, ?_, fun t ht ↦ by interval_cases t <;> simp [savitchStep]; omega⟩
    simp only [Function.iterate_one, savitchStep, lt_irrefl, ↓reduceDIte]
    have : ¬ ∃ i : Fin (Fintype.card V), Fintype.card V ≤ i.val ∧
        D.savitchDec k u (e.symm i) = true ∧ D.savitchDec k (e.symm i) v = true := by
      rintro ⟨i, hi, _⟩; exact Nat.not_lt.mpr hi i.isLt
    simp
  | succ rem ih_rem =>
    intro j hj u v rest; have hjlt : j < Fintype.card V := by omega
    let w := e.symm ⟨j, hjlt⟩; let f : SavitchStackFrame V := ⟨u, v, k + 1, j, false⟩
    let P : SavitchStackState V → Prop := fun st ↦ st.frames.length ≤ rest.length + (k + 1) + 1
    have h1 := iter_step (P := P) (rfl : (savitchStep D e.symm)^[0] ⟨f :: rest, none⟩ = _)
      (fun t ht ↦ by simp [Nat.le_zero.mp ht, P])
      (by simp [savitchStep, f, w, hjlt] : savitchStep D e.symm ⟨f :: rest, none⟩ =
        ⟨⟨u, w, k, 0, false⟩ :: f :: rest, none⟩) (by simp [P])
    rcases ih u w (f :: rest) with ⟨t₁, ht₁, hp₁⟩
    have h12 := iter_concat h1.1 h1.2 ht₁ (fun t ht ↦ by
      have := hp₁ t ht; simp only [P, List.length_cons] at this ⊢; omega)
    cases hb1 : D.savitchDec k u w
    · rw [hb1] at h12
      have h3 := iter_step (P := P) h12.1 h12.2 (by simp [savitchStep, f] :
        savitchStep D e.symm ⟨f :: rest, some false⟩ = ⟨⟨u, v, k + 1, j + 1, false⟩ :: rest, none⟩)
        (by simp [P])
      rcases ih_rem (j + 1) (by omega) u v rest with ⟨t₂, ht₂, hp₂⟩
      have hfin := iter_concat h3.1 h3.2 ht₂ hp₂
      exact ⟨_, by rw [hfin.1]; congr 2; exact savitch_exists_step hjlt _ (by simp [w, hb1]),
        hfin.2⟩
    · rw [hb1] at h12; let f' : SavitchStackFrame V := ⟨u, v, k + 1, j, true⟩
      have h3 := iter_step (P := P) h12.1 h12.2
        (by simp [savitchStep, f, f'] : savitchStep D e.symm ⟨f :: rest, some true⟩ =
          ⟨f' :: rest, none⟩) (by simp [P])
      have h4 := iter_step (P := P) h3.1 h3.2 (by simp [savitchStep, f', w, hjlt] :
        savitchStep D e.symm ⟨f' :: rest, none⟩ = ⟨⟨w, v, k, 0, false⟩ :: f' :: rest, none⟩)
        (by simp [P])
      rcases ih w v (f' :: rest) with ⟨t₂, ht₂, hp₂⟩
      have h12345 := iter_concat h4.1 h4.2 ht₂ (fun t ht ↦ by
        have := hp₂ t ht; simp only [P, List.length_cons] at this ⊢; omega)
      cases hb2 : D.savitchDec k w v
      · rw [hb2] at h12345
        have h6 := iter_step (P := P) h12345.1 h12345.2 (by simp [savitchStep, f'] :
          savitchStep D e.symm ⟨f' :: rest, some false⟩ =
            ⟨⟨u, v, k + 1, j + 1, false⟩ :: rest, none⟩) (by simp [P])
        rcases ih_rem (j + 1) (by omega) u v rest with ⟨t₃, ht₃, hp₃⟩
        have hfin := iter_concat h6.1 h6.2 ht₃ hp₃
        exact ⟨_, by rw [hfin.1]; congr 2; exact savitch_exists_step hjlt _ (by simp [w, hb2]),
          hfin.2⟩
      · rw [hb2] at h12345
        have hfin := iter_step (P := P) h12345.1 h12345.2 (by simp [savitchStep, f'] :
          savitchStep D e.symm ⟨f' :: rest, some true⟩ = ⟨rest, some true⟩) (by simp [P]; omega)
        exact ⟨_, by rw [hfin.1]; congr 2; exact (decide_eq_true ⟨⟨j, hjlt⟩, le_rfl, hb1,
          hb2⟩).symm,
          hfin.2⟩

/-- Exact termination, correctness, and `k + 1` stack-depth bound for the Savitch stack machine. -/
theorem savitchStep_eval_frame {V : Type u} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (e : V ≃ Fin (Fintype.card V)) (k : ℕ)
    (u v : V) (rest : List (SavitchStackFrame V)) :
    ∃ steps : ℕ, (savitchStep D e.symm)^[steps] ⟨⟨u, v, k, 0, false⟩ :: rest, none⟩ =
        ⟨rest, some (D.savitchDec k u v)⟩ ∧
      ∀ t ≤ steps, ((savitchStep D e.symm)^[t]
        ⟨⟨u, v, k, 0, false⟩ :: rest, none⟩).frames.length ≤ rest.length + k + 1 := by
  induction k generalizing u v rest with
  | zero => exact ⟨1, by simp only [Function.iterate_one, savitchStep]; rfl,
      fun t ht ↦ by interval_cases t <;> simp [savitchStep]⟩
  | succ k ih =>
    rcases savitchStep_eval_loop D e k ih (Fintype.card V) 0 (Nat.zero_add _) u v rest with
      ⟨steps, hres, hlen⟩
    refine ⟨steps, ?_, hlen⟩; rw [hres]; congr 2; apply Bool.eq_iff_iff.mpr
    rw [D.savitchDec_eq_true_iff, decide_eq_true_iff, D.savitchReach_iff,
      Relation.savitchReach_succ]; simp only [Nat.zero_le, true_and]
    exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨e.symm i, (D.savitchDec_eq_true_iff k _ _).mp h1,
        (D.savitchDec_eq_true_iff k _ _).mp h2⟩,
      fun ⟨w, h1, h2⟩ ↦ ⟨e w, by
        rw [e.symm_apply_apply]; exact (D.savitchDec_eq_true_iff k _ _).mpr h1, by
        rw [e.symm_apply_apply]; exact (D.savitchDec_eq_true_iff k _ _).mpr h2⟩⟩

/-- Predicate asserting the Savitch stack evaluator halts from `(k, u, v)` with output `b` and
recursion stack depth bounded by `maxDepth`. -/
@[expose] def SavitchStackHaltsWith {V : Type u} (D : Digraph V) [DecidableEq V]
    [DecidableRel D.Adj] {N : ℕ} (enum : Fin N → V) (k : ℕ) (u v : V) (b : Bool)
    (maxDepth : ℕ) : Prop :=
  ∃ steps : ℕ, (savitchStep D enum)^[steps] (savitchInitState k u v) = ⟨[], some b⟩ ∧
    ∀ t ≤ steps, ((savitchStep D enum)^[t] (savitchInitState k u v)).frames.length ≤ maxDepth

theorem savitchStackHaltsWith_clog {V : Type u} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (e : V ≃ Fin (Fintype.card V)) (u v : V) :
    ∃ b : Bool, SavitchStackHaltsWith D e.symm (Nat.clog 2 (Fintype.card V)) u v b
        (Nat.clog 2 (Fintype.card V) + 1) ∧ (b = true ↔ D.Reaches u v) := by
  rcases savitchStep_eval_frame D e (Nat.clog 2 (Fintype.card V)) u v [] with ⟨steps, hres, hlen⟩
  exact ⟨D.savitchDec (Nat.clog 2 (Fintype.card V)) u v,
    ⟨steps, hres, fun t ht ↦ by simpa [savitchInitState] using hlen t ht⟩,
    by rw [D.savitchDec_eq_true_iff, D.savitchReach_clog_iff]⟩

/-- Deterministic Savitch evaluator testing space-`s` acceptance of `M : SpaceTM αΓ` on `input`. -/
noncomputable def savitchStackEval {αΓ : Type} (M : SpaceTM αΓ) (input : List αΓ) (s : ℕ)
    [DecidableEq (M.SpaceCfg input s)] [DecidableRel (M.configDigraph input s).Adj]
    [DecidablePred (· ∈ M.accept)] : Bool := by
  classical
  exact decide (∃ c : M.SpaceCfg input s, c.cfg.q ∈ M.accept ∧
    SavitchStackHaltsWith (M.configDigraph input s) (Fintype.equivFin (M.SpaceCfg input s)).symm
      (Nat.clog 2 (Fintype.card (M.SpaceCfg input s))) (M.initSpaceCfg input s) c true
      (Nat.clog 2 (Fintype.card (M.SpaceCfg input s)) + 1))

theorem savitchStackEval_eq_true_iff_acceptsInSpace {αΓ : Type} (M : SpaceTM αΓ)
    (input : List αΓ) (s : ℕ) [DecidableEq (M.SpaceCfg input s)]
    [DecidableRel (M.configDigraph input s).Adj] [DecidablePred (· ∈ M.accept)] :
    savitchStackEval M input s = true ↔ M.AcceptsInSpace s input := by
  classical
  have huniq : ∀ {V : Type} (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] {N k}
      (enum : Fin N → V) {u v b₁ b₂ d₁ d₂}, SavitchStackHaltsWith D enum k u v b₁ d₁ →
      SavitchStackHaltsWith D enum k u v b₂ d₂ → b₁ = b₂ := by
    intro V D _ _ N k enum u v b₁ b₂ d₁ d₂ ⟨t₁, ht₁, _⟩ ⟨t₂, ht₂, _⟩
    have hfix : ∀ (b : Bool) (t : ℕ), (savitchStep D enum)^[t] ⟨[], some b⟩ = ⟨[], some b⟩ := by
      intro b t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
    by_cases hle : t₁ ≤ t₂
    · rw [show t₂ = (t₂ - t₁) + t₁ by omega, Function.iterate_add_apply, ht₁, hfix] at ht₂
      exact Option.some.inj (congrArg SavitchStackState.result ht₂)
    · rw [show t₁ = (t₁ - t₂) + t₂ by omega, Function.iterate_add_apply, ht₂, hfix] at ht₁
      exact (Option.some.inj (congrArg SavitchStackState.result ht₁)).symm
  rw [savitchStackEval, decide_eq_true_iff, Digraph.acceptsInSpace_iff_configDigraph_reaches]
  let e := Fintype.equivFin (M.SpaceCfg input s)
  exact ⟨fun ⟨c, ha, hh⟩ ↦ let ⟨_, hb, hi⟩ :=
      savitchStackHaltsWith_clog (M.configDigraph input s) e (M.initSpaceCfg input s) c
      ⟨c, hi.mp (huniq _ _ hb hh), ha⟩,
    fun ⟨c, hr, ha⟩ ↦ let ⟨b, hb, hi⟩ :=
      savitchStackHaltsWith_clog (M.configDigraph input s) e (M.initSpaceCfg input s) c
      ⟨c, ha, hi.mpr hr ▸ hb⟩⟩

private theorem savitchStackEval_directedPath_witness :
    SavitchStackHaltsWith (Digraph.directedPath 2)
      (Fintype.equivFin (Fin 3)).symm (Nat.clog 2 3) 0 ⟨2, by omega⟩ true (Nat.clog 2 3 + 1) ∧
    SavitchStackHaltsWith (Digraph.directedPath 2)
      (Fintype.equivFin (Fin 3)).symm (Nat.clog 2 3) ⟨2, by omega⟩ 0 false (Nat.clog 2 3 + 1) := by
  rcases savitchStackHaltsWith_clog (Digraph.directedPath 2) (Fintype.equivFin (Fin 3))
    0 ⟨2, by omega⟩ with ⟨b₁, hb₁, hiff₁⟩
  rcases savitchStackHaltsWith_clog (Digraph.directedPath 2) (Fintype.equivFin (Fin 3))
    ⟨2, by omega⟩ 0 with ⟨b₂, hb₂, hiff₂⟩
  have hb₁_eq : b₁ = true := hiff₁.mpr (by
    rw [Digraph.reaches_iff, Digraph.reflTransGen_directedPath_iff]
    exact Fin.mk_le_mk.mpr (by omega))
  have hb₂_eq : b₂ = false := by
    cases hb : b₂ with
    | false => rfl
    | true =>
      have h := hiff₂.mp hb; rw [Digraph.reaches_iff, Digraph.reflTransGen_directedPath_iff] at h
      have : (2 : ℕ) ≤ 0 := h; omega
  subst hb₁_eq hb₂_eq; simpa [Fintype.card_fin] using And.intro hb₁ hb₂

/-! ### Section 3: Immerman–Szelepcsényi Inductive Counting -/

/-- Set of vertices reachable from `s` in `D` within at most `d` directed edges. -/
noncomputable def reachBall {V : Type u} [Fintype V]
    (D : Digraph V) (s : V) (d : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ Relation.ReachesWithin D.Adj d s v

/-- Cardinality of the distance-`d` reachability ball `reachBall D s d`. -/
noncomputable def reachCount {V : Type u} [Fintype V]
    (D : Digraph V) (s : V) (d : ℕ) : ℕ := (reachBall D s d).card

@[simp, grind =] lemma mem_reachBall_iff {V : Type u} [Fintype V]
    (D : Digraph V) (s v : V) (d : ℕ) :
    v ∈ reachBall D s d ↔ Relation.ReachesWithin D.Adj d s v := by classical simp [reachBall]

private lemma reachCount_zero {V : Type u} [Fintype V] (D : Digraph V) (s : V) :
    reachCount D s 0 = 1 := by
  classical
  have : reachBall D s 0 = {s} := by ext v; simp [eq_comm]
  simp [reachCount, this]

private lemma mem_reachBall_succ_iff {V : Type u} [Fintype V]
    (D : Digraph V) (s v : V) (d : ℕ) :
    v ∈ reachBall D s (d + 1) ↔ ∃ u ∈ reachBall D s d, u = v ∨ D.Adj u v := by
  simp only [mem_reachBall_iff, Relation.reachesWithin_iff]
  constructor
  · rintro ⟨m, hm, hex⟩; cases m with
    | zero =>
      have hsv := (Relation.reachesExact_zero _ _ _).mp hex; subst hsv
      exact ⟨s, ⟨0, Nat.zero_le _, (Relation.reachesExact_zero _ _ _).mpr rfl⟩, Or.inl rfl⟩
    | succ m =>
      rcases (Relation.reachesExact_succ_right _ _ _ _).mp hex with ⟨u, hu, hadj⟩
      exact ⟨u, ⟨m, Nat.le_of_succ_le_succ hm, hu⟩, Or.inr hadj⟩
  · rintro ⟨u, ⟨m, hm, hu⟩, rfl | hadj⟩
    · exact ⟨m, Nat.le_succ_of_le hm, hu⟩
    · exact ⟨m + 1, Nat.succ_le_succ hm,
        (Relation.reachesExact_succ_right _ _ _ _).mpr ⟨u, hu, hadj⟩⟩

/-- Stuttering directed walk of length `d` from `s` to `u`, checkable in `O(log |V|)` bits. -/
structure BoundedWalk {V : Type u} (D : Digraph V) (d : ℕ) (s u : V) : Type u where
  /-- Sequence of `d + 1` vertices along the stuttering walk. -/
  vertex : Fin (d + 1) → V
  start_eq : vertex 0 = s
  end_eq : vertex (Fin.last d) = u
  step_ok : ∀ i : Fin d,
    vertex i.castSucc = vertex i.succ ∨ D.Adj (vertex i.castSucc) (vertex i.succ)

theorem nonempty_boundedWalk_iff_reachesWithin {V : Type u} (D : Digraph V) (d : ℕ) (s u : V) :
    Nonempty (BoundedWalk D d s u) ↔ Relation.ReachesWithin D.Adj d s u := by
  induction d generalizing u with
  | zero =>
    rw [Relation.reachesWithin_zero]
    exact ⟨fun ⟨w⟩ ↦ w.start_eq.symm.trans w.end_eq,
      fun h ↦ h ▸ ⟨⟨fun _ ↦ s, rfl, rfl, fun i ↦ Fin.elim0 i⟩⟩⟩
  | succ d ih =>
    constructor
    · rintro ⟨w⟩
      have hprev := (ih _).mp ⟨⟨fun i ↦ w.vertex i.castSucc, w.start_eq, rfl,
        fun i ↦ w.step_ok i.castSucc⟩⟩
      have hlast := w.step_ok (Fin.last d)
      rw [show (Fin.last d).succ = Fin.last (d + 1) from rfl, w.end_eq] at hlast
      rcases Relation.reachesWithin_iff.mp hprev with ⟨m, hm, hex⟩
      rcases hlast with heq | hadj
      · exact Relation.reachesWithin_iff.mpr ⟨m, Nat.le_succ_of_le hm, heq ▸ hex⟩
      · exact Relation.reachesWithin_iff.mpr ⟨m + 1, Nat.succ_le_succ hm,
          (Relation.reachesExact_succ_right _ _ _ _).mpr ⟨_, hex, hadj⟩⟩
    · intro h; rcases Relation.reachesWithin_iff.mp h with ⟨m, hm, hex⟩
      have mkExt : ∀ {z : V}, BoundedWalk D d s z → (z = u ∨ D.Adj z u) →
          BoundedWalk D (d + 1) s u := fun {z} w hzu ↦
        ⟨fun i ↦ if hi : i.val ≤ d then w.vertex ⟨i.val, Nat.lt_succ_of_le hi⟩ else u,
          by simpa using w.start_eq, by simp, fun i ↦ by
            by_cases hi : i.val < d
            · have hi2 : i.val + 1 ≤ d := hi
              simp only [Fin.val_castSucc, Fin.val_succ, Nat.le_of_lt hi, hi2, ↓reduceDIte]
              exact w.step_ok ⟨i.val, hi⟩
            · have h1 : i.val ≤ d := by omega
              have h2 : ¬ i.val + 1 ≤ d := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
              rw [show (⟨i.val, Nat.lt_succ_of_le h1⟩ : Fin (d + 1)) = Fin.last d from
                Fin.ext (by simp; omega), w.end_eq]; exact hzu⟩
      by_cases hmd : m ≤ d
      · rcases (ih u).mpr (Relation.reachesWithin_iff.mpr ⟨m, hmd, hex⟩) with ⟨w⟩
        exact ⟨mkExt w (Or.inl rfl)⟩
      · obtain rfl : m = d + 1 := by omega
        rcases (Relation.reachesExact_succ_right _ _ _ _).mp hex with ⟨z, hz, hadj⟩
        rcases (ih z).mpr (Relation.reachesWithin_iff.mpr ⟨d, le_rfl, hz⟩) with ⟨w⟩
        exact ⟨mkExt w (Or.inr hadj)⟩

/-- Scan certificate testing `v` against `prevCount` distance-`d` walk witnesses from `s`. -/
structure PhaseScanCert {V : Type u} [Fintype V] (D : Digraph V) (s : V)
    (d prevCount : ℕ) (v : V) : Type u where
  /-- Partial assignment of length-`d` bounded walks from `s` to vertices `u`. -/
  witness : (u : V) → Option (BoundedWalk D d s u)
  count_eq : (Finset.univ.filter fun u ↦ (witness u).isSome).card = prevCount
  /-- Output bit certifying whether some witnessed `u` equals `v` or has an edge to `v`. -/
  hit : Bool
  hit_iff : hit = true ↔ ∃ u : V, (witness u).isSome ∧ (u = v ∨ D.Adj u v)

/-- Sequence of Immerman–Szelepcsényi inductive-counting scan phases from `s` to depth `d`. -/
inductive InductivePhaseRun {V : Type u} [Fintype V] (D : Digraph V) (s : V) :
    ℕ → ℕ → Type u where
  | base : InductivePhaseRun D s 0 1
  | step {d cPrev : ℕ} (prev : InductivePhaseRun D s d cPrev)
      (scan : (v : V) → PhaseScanCert D s d cPrev v) :
      InductivePhaseRun D s (d + 1) (Finset.univ.filter fun v ↦ (scan v).hit = true).card

/-- Accepting witness of an Immerman–Szelepcsényi non-reachability run rejecting `(D, s, t)`. -/
structure InductiveCounterAcceptingRun {V : Type u} [Fintype V] (D : Digraph V) (s t : V) :
    Type u where
  /-- Verified exact count of vertices reachable from `s`. -/
  finalCount : ℕ
  /-- Complete inductive-counting phase run up to depth `|V| - 1`. -/
  phaseRun : InductivePhaseRun D s (Fintype.card V - 1) finalCount
  /-- Final table witnessing all `finalCount` reachable vertices at depth `|V| - 1`. -/
  finalWitness : (u : V) → Option (BoundedWalk D (Fintype.card V - 1) s u)
  finalCount_ok : (Finset.univ.filter fun u ↦ (finalWitness u).isSome).card = finalCount
  target_not_witnessed : (finalWitness t).isNone

private lemma witnessed_eq_reachBall {V : Type u} [Fintype V]
    (D : Digraph V) (s : V) (d : ℕ) (w : (u : V) → Option (BoundedWalk D d s u))
    (hcard : (Finset.univ.filter fun u ↦ (w u).isSome).card = reachCount D s d) :
    (Finset.univ.filter fun u ↦ (w u).isSome) = reachBall D s d :=
  Finset.eq_of_subset_of_card_le (fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hu
    rcases hu with ⟨wk, _⟩
    exact (mem_reachBall_iff D s u d).mpr
      ((nonempty_boundedWalk_iff_reachesWithin D d s u).mp ⟨wk⟩))
    (by rw [hcard, reachCount])

/-- **Exactness of Inductive Counting**: every non-rejecting branch at phase `d` produces
`reachCount D s d`. -/
theorem inductiveCount_exact {V : Type u} [Fintype V]
    {D : Digraph V} {s : V} {d count : ℕ} (run : InductivePhaseRun D s d count) :
    count = reachCount D s d := by
  classical
  induction run with
  | base => exact (reachCount_zero D s).symm
  | step prev scan ih =>
    rename_i d cPrev
    have hset : (Finset.univ.filter fun v ↦ (scan v).hit = true) = reachBall D s (d + 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reachBall_succ_iff]
      rw [(scan v).hit_iff]
      have hw := witnessed_eq_reachBall D s d (scan v).witness ((scan v).count_eq.trans ih)
      exact ⟨fun ⟨u, hs, hst⟩ ↦ ⟨u, by rw [← hw]; simpa using hs, hst⟩,
        fun ⟨u, hu, hst⟩ ↦ by rw [← hw] at hu; exact ⟨u, (Finset.mem_filter.mp hu).2, hst⟩⟩
    rw [hset, reachCount]

private noncomputable def canonWalkWitness {V : Type u} [Fintype V]
    (D : Digraph V) (s : V) (d : ℕ) (u : V) : Option (BoundedWalk D d s u) := by
  classical
  exact if hu : u ∈ reachBall D s d then
    some (Classical.choice ((nonempty_boundedWalk_iff_reachesWithin D d s u).mpr
      ((mem_reachBall_iff D s u d).mp hu)))
  else none

private lemma canonWalkWitness_isSome {V : Type u} [Fintype V]
    (D : Digraph V) (s : V) (d : ℕ) (u : V) :
    (canonWalkWitness D s d u).isSome = true ↔ u ∈ reachBall D s d := by
  classical
  unfold canonWalkWitness
  by_cases hu : u ∈ reachBall D s d <;> simp only [hu, ↓reduceDIte,
    Option.isSome_some, Option.isSome_none, Bool.false_eq_true]

private lemma inductivePhaseRun_exists {V : Type u} [Fintype V]
    (D : Digraph V) (s : V) (d : ℕ) : Nonempty (InductivePhaseRun D s d (reachCount D s d)) := by
  classical
  induction d with
  | zero => rw [reachCount_zero]; exact ⟨InductivePhaseRun.base⟩
  | succ d ih =>
    rcases ih with ⟨prev⟩
    let mkCert : (v : V) → PhaseScanCert D s d (reachCount D s d) v := fun v ↦
      ⟨canonWalkWitness D s d, by
          have : (Finset.univ.filter fun u ↦ (canonWalkWitness D s d u).isSome) =
              reachBall D s d := by ext u; simp [canonWalkWitness_isSome]
          rw [this, reachCount],
        decide (v ∈ reachBall D s (d + 1)), by
          simp only [decide_eq_true_iff, mem_reachBall_succ_iff, canonWalkWitness_isSome]⟩
    have hcard : (Finset.univ.filter fun v ↦ (mkCert v).hit = true).card =
        reachCount D s (d + 1) := by
      have : (Finset.univ.filter fun v ↦ (mkCert v).hit = true) = reachBall D s (d + 1) := by
        ext v; simp [mkCert]
      rw [this, reachCount]
    rw [← hcard]; exact ⟨InductivePhaseRun.step prev mkCert⟩

/-- **Immerman–Szelepcsényi Theorem**: the `O(log |V|)`-bit inductive-counting verifier accepts
`(D, s, t)` if and only if `t` is not reachable from `s` in `D`. -/
theorem immermanSzelepcsenyi_inductiveCounting_compl {V : Type u} [Fintype V]
    (D : Digraph V) (s t : V) :
    Nonempty (InductiveCounterAcceptingRun D s t) ↔ ¬ D.Reaches s t := by
  classical
  constructor
  · rintro ⟨run⟩ hreach
    have hw := witnessed_eq_reachBall D s (Fintype.card V - 1)
      run.finalWitness (run.finalCount_ok.trans (inductiveCount_exact run.phaseRun))
    have ht : t ∈ reachBall D s (Fintype.card V - 1) := by
      rw [mem_reachBall_iff, Relation.reachesWithin_card_sub_one_iff_reflTransGen]
      exact Digraph.reaches_iff.mp hreach
    rw [← hw] at ht
    have hnone := Option.isNone_iff_eq_none.mp run.target_not_witnessed
    have ht2 := (Finset.mem_filter.mp ht).2; simp [hnone] at ht2
  · intro hnot
    rcases inductivePhaseRun_exists D s (Fintype.card V - 1) with ⟨phaseRun⟩
    refine ⟨⟨reachCount D s (Fintype.card V - 1), phaseRun,
      canonWalkWitness D s (Fintype.card V - 1), ?_, ?_⟩⟩
    · have : (Finset.univ.filter fun u ↦ (canonWalkWitness D s (Fintype.card V - 1) u).isSome) =
          reachBall D s (Fintype.card V - 1) := by ext u; simp [canonWalkWitness_isSome]
      rw [this, reachCount]
    · have ht : t ∉ reachBall D s (Fintype.card V - 1) := by
        rw [mem_reachBall_iff, Relation.reachesWithin_card_sub_one_iff_reflTransGen]
        exact fun h ↦ hnot (Digraph.reaches_iff.mpr h)
      unfold canonWalkWitness; simp only [ht, ↓reduceDIte, Option.isNone_none]

theorem spaceTM_not_acceptsInSpace_iff_inductiveCounting {αΓ : Type} (M : SpaceTM αΓ)
    (input : List αΓ) (s : ℕ) :
    ¬ M.AcceptsInSpace s input ↔
      ∀ c : M.SpaceCfg input s, c.cfg.q ∈ M.accept →
        Nonempty (InductiveCounterAcceptingRun (M.configDigraph input s)
          (M.initSpaceCfg input s) c) := by
  classical
  rw [Digraph.acceptsInSpace_iff_configDigraph_reaches]; push Not
  exact ⟨fun h c hacc ↦ (immermanSzelepcsenyi_inductiveCounting_compl _ _ _).mpr
      (fun hreach ↦ h c hreach hacc),
    fun h c hreach hacc ↦ (immermanSzelepcsenyi_inductiveCounting_compl _ _ _).mp (h c hacc) hreach⟩

private theorem immermanSzelepcsenyi_directedPath_witness :
    Nonempty (InductiveCounterAcceptingRun (Digraph.directedPath 2) ⟨2, by omega⟩ 0) ∧
    ¬ Nonempty (InductiveCounterAcceptingRun (Digraph.directedPath 2) 0 ⟨2, by omega⟩) := by
  rw [immermanSzelepcsenyi_inductiveCounting_compl,
    immermanSzelepcsenyi_inductiveCounting_compl, not_not]
  exact ⟨by rw [Digraph.reaches_iff, Digraph.reflTransGen_directedPath_iff]
            intro h; have : (2 : ℕ) ≤ 0 := h; omega,
    by rw [Digraph.reaches_iff, Digraph.reflTransGen_directedPath_iff]
       exact Fin.mk_le_mk.mpr (by omega)⟩


end PaperLib.Computability.SchaeferHolantKernel
