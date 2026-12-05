module

public import PaperLib.Computability.Complexity.LogSpace.ReadOnlyTM2
public import PaperLib.Computability.Complexity.PolynomialHierarchy

import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# Simulation of Read-Only-Input Multi-Stack Machines by `FinTM2`

This module constructs an exact step-by-step simulation `Turing.ReadOnlyFinTM2.toFinTM2` of any
bounded-workspace two-way read-only-input multi-stack Turing machine (`Turing.ReadOnlyFinTM2`) by
a standard `Turing.FinTM2`, proving explicit time and space preservation bounds.

## Main declarations

- `Turing.ReadOnlyTM2.SimΓ`: canonical stack alphabet family mapping `k₀ = .inl none` and
  `.inl (some false)` to `αΓ`, `k₁ = .inl (some true)` to `Bool`, and `.inr k` to `Γ k`.
- `Turing.ReadOnlyFinTM2.toFinTM2Prog`, `Turing.ReadOnlyFinTM2.toFinTM2`: canonical translation
  of `tm : ReadOnlyFinTM2` into a `Turing.FinTM2`. Upon halting, the simulator drains all input
  and work stacks so `haltList` matches `[b]`.
- `Turing.ReadOnlyTM2OutputsInTimeSpace.toTM2OutputsInTime`: preserves time up to
  `T + L.length + S + Fintype.card tm.K + 5`.
- `Turing.ReadOnlyTM2OutputsInSpace.toTM2OutputsInSpace`: preserves total `FinTM2` space within
  `L.length + S + 1`.
-/

public section

namespace Turing

open Computability StateTransition

/-- Stack alphabet family for the `FinTM2` simulation of a `ReadOnlyTM2`: indices `.inl none`
(right suffix of the read-only input) and `.inl (some false)` (reversed left prefix) carry `αΓ`,
`.inl (some true)` carries the Boolean output, and `.inr k` carries work stack `Γ k`. -/
abbrev ReadOnlyTM2.SimΓ (αΓ : Type) {K : Type} (Γ : K → Type)
    (k : Option Bool ⊕ K) : Type :=
  Sum.rec (fun o : Option Bool ↦ Option.rec αΓ (fun b ↦ Bool.rec αΓ Bool b) o) Γ k

/-- Input-right stack alphabet equals `αΓ`. -/
lemma ReadOnlyTM2.simΓ_inl_none (αΓ : Type) {K : Type} (Γ : K → Type) :
    ReadOnlyTM2.SimΓ αΓ Γ (.inl none) = αΓ := rfl

/-- Input-left stack alphabet equals `αΓ`. -/
lemma ReadOnlyTM2.simΓ_inl_false (αΓ : Type) {K : Type} (Γ : K → Type) :
    ReadOnlyTM2.SimΓ αΓ Γ (.inl (some false)) = αΓ := rfl

/-- Output stack alphabet equals `Bool`. -/
lemma ReadOnlyTM2.simΓ_inl_true (αΓ : Type) {K : Type} (Γ : K → Type) :
    ReadOnlyTM2.SimΓ αΓ Γ (.inl (some true)) = Bool := rfl

/-- Work stack `k` alphabet equals `Γ k`. -/
lemma ReadOnlyTM2.simΓ_inr (αΓ : Type) {K : Type} (Γ : K → Type) (k : K) :
    ReadOnlyTM2.SimΓ αΓ Γ (.inr k) = Γ k := rfl

private lemma sim_iterate_bind_none {τ : Type*} (f : τ → Option τ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma sim_iterate_bind_some_step {τ : Type*} (f : τ → Option τ) (n : ℕ) {c c' : τ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private noncomputable def sampleOptRO (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

private abbrev SimK (K : Type) := Option Bool ⊕ K

private abbrev SimΛ (Λ : Type) (nK : ℕ) := Λ ⊕ Bool ⊕ Fin (nK + 1)

private abbrev Simσ (αΓ σ : Type) := σ × Option αΓ × Bool

private def translateStmt {αΓ : Type} (a₀Opt : Option αΓ) {K : Type} {Γ : K → Type}
    {Λ σ : Type} (acc : σ → Bool) (nK : ℕ) :
    ReadOnlyTM2.Stmt αΓ Γ Λ σ → TM2.Stmt (ReadOnlyTM2.SimΓ αΓ Γ) (SimΛ Λ nK) (Simσ αΓ σ)
  | .push k f q =>
    .push (.inr k) (fun s ↦ f s.1) (translateStmt a₀Opt acc nK q)
  | .peek k f q =>
    .peek (.inr k) (fun s o ↦ (f s.1 o, s.2.1, s.2.2)) (translateStmt a₀Opt acc nK q)
  | .pop k f q =>
    .pop (.inr k) (fun s o ↦ (f s.1 o, s.2.1, s.2.2)) (translateStmt a₀Opt acc nK q)
  | .readInput f q =>
    .peek (.inl none) (fun s o ↦ (f s.1 o, s.2.1, s.2.2)) (translateStmt a₀Opt acc nK q)
  | .atInputStart f q =>
    .peek (.inl (some false)) (fun s o ↦ (f s.1 o.isNone, s.2.1, s.2.2))
      (translateStmt a₀Opt acc nK q)
  | .moveInput .right q =>
    match a₀Opt with
    | none => translateStmt a₀Opt acc nK q
    | some a₀ =>
      .pop (.inl none) (fun s o ↦ (s.1, o, s.2.2))
        (.branch (fun s ↦ s.2.1.isSome)
          (.push (.inl (some false)) (fun s ↦ s.2.1.getD a₀)
            (.load (fun s ↦ (s.1, none, s.2.2)) (translateStmt a₀Opt acc nK q)))
          (.load (fun s ↦ (s.1, none, s.2.2)) (translateStmt a₀Opt acc nK q)))
  | .moveInput .left q =>
    match a₀Opt with
    | none => translateStmt a₀Opt acc nK q
    | some a₀ =>
      .pop (.inl (some false)) (fun s o ↦ (s.1, o, s.2.2))
        (.branch (fun s ↦ s.2.1.isSome)
          (.push (.inl none) (fun s ↦ s.2.1.getD a₀)
            (.load (fun s ↦ (s.1, none, s.2.2)) (translateStmt a₀Opt acc nK q)))
          (.load (fun s ↦ (s.1, none, s.2.2)) (translateStmt a₀Opt acc nK q)))
  | .load a q =>
    .load (fun s ↦ (a s.1, s.2.1, s.2.2)) (translateStmt a₀Opt acc nK q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c s.1) (translateStmt a₀Opt acc nK q₁) (translateStmt a₀Opt acc nK q₂)
  | .goto l => .goto (fun s ↦ .inl (l s.1))
  | .halt => .push (.inl (some true)) (fun s ↦ acc s.1) (.goto fun _ ↦ .inr (.inl false))

private def drainProg {αΓ : Type} {K : Type} {Γ : K → Type} {Λ σ : Type}
    (a₀Opt : Option αΓ) (v₀ : σ) (acc : σ → Bool) (nK : ℕ) (eK : Fin nK ≃ K)
    (m : Λ → ReadOnlyTM2.Stmt αΓ Γ Λ σ) :
    SimΛ Λ nK → TM2.Stmt (ReadOnlyTM2.SimΓ αΓ Γ) (SimΛ Λ nK) (Simσ αΓ σ)
  | .inl l => translateStmt a₀Opt acc nK (m l)
  | .inr (.inl false) =>
    .pop (.inl none) (fun s o ↦ (s.1, s.2.1, o.isSome))
      (.branch (fun s ↦ s.2.2)
        (.load (fun s ↦ (s.1, s.2.1, false)) (.goto fun _ ↦ .inr (.inl false)))
        (.load (fun s ↦ (s.1, s.2.1, false)) (.goto fun _ ↦ .inr (.inl true))))
  | .inr (.inl true) =>
    .pop (.inl (some false)) (fun s o ↦ (s.1, s.2.1, o.isSome))
      (.branch (fun s ↦ s.2.2)
        (.load (fun s ↦ (s.1, s.2.1, false)) (.goto fun _ ↦ .inr (.inl true)))
        (.load (fun s ↦ (s.1, s.2.1, false)) (.goto fun _ ↦ .inr (.inr 0))))
  | .inr (.inr ⟨i, hi⟩) =>
    if h : i < nK then
      .pop (.inr (eK ⟨i, h⟩)) (fun s o ↦ (s.1, s.2.1, o.isSome))
        (.branch (fun s ↦ s.2.2)
          (.load (fun s ↦ (s.1, s.2.1, false)) (.goto fun _ ↦ .inr (.inr ⟨i, hi⟩)))
          (.load (fun s ↦ (s.1, s.2.1, false)) (.goto fun _ ↦ .inr (.inr ⟨i + 1, by omega⟩))))
    else
      .load (fun _ ↦ (v₀, none, false)) .halt

/-- Program transition map used in `ReadOnlyFinTM2.toFinTM2`. -/
noncomputable def ReadOnlyFinTM2.toFinTM2Prog (tm : ReadOnlyFinTM2) :
    (tm.Λ ⊕ Bool ⊕ Fin (Fintype.card tm.K + 1)) →
      TM2.Stmt (ReadOnlyTM2.SimΓ tm.αΓ tm.Γ)
        (tm.Λ ⊕ Bool ⊕ Fin (Fintype.card tm.K + 1)) (tm.σ × Option tm.αΓ × Bool) :=
  drainProg (sampleOptRO tm.αΓ) tm.initialState tm.accept (Fintype.card tm.K)
    (Fintype.equivFin tm.K).symm tm.m

/-- Canonical simulation of `tm : ReadOnlyFinTM2` by a standard `Turing.FinTM2`:
`k₀ = .inl none` holds the initial input list, `.inl (some false)` holds the reversed left-of-head
prefix, `k₁ = .inl (some true)` receives the single output `Bool`, and `.inr k` simulates work
stack `k`. Upon halting, the machine drains the input and work stacks so `haltList` matches
`encodeBool (accept c.var)`. -/
@[expose] noncomputable def ReadOnlyFinTM2.toFinTM2 (tm : ReadOnlyFinTM2) : FinTM2 :=
  { K := Option Bool ⊕ tm.K
    k₀ := .inl none
    k₁ := .inl (some true)
    Γ := ReadOnlyTM2.SimΓ tm.αΓ tm.Γ
    Λ := tm.Λ ⊕ Bool ⊕ Fin (Fintype.card tm.K + 1)
    main := .inl tm.main
    σ := tm.σ × Option tm.αΓ × Bool
    initialState := (tm.initialState, none, false)
    Γk₀Fin := tm.αΓFin
    m := tm.toFinTM2Prog }

@[simp] lemma ReadOnlyFinTM2.toFinTM2_K (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.K = (Option Bool ⊕ tm.K) := rfl

@[simp] lemma ReadOnlyFinTM2.toFinTM2_k₀ (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.k₀ = Sum.inl none := rfl

@[simp] lemma ReadOnlyFinTM2.toFinTM2_k₁ (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.k₁ = Sum.inl (some true) := rfl

@[simp] lemma ReadOnlyFinTM2.toFinTM2_Γ (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.Γ = ReadOnlyTM2.SimΓ tm.αΓ tm.Γ := rfl

@[simp] lemma ReadOnlyFinTM2.toFinTM2_Λ (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.Λ = (tm.Λ ⊕ Bool ⊕ Fin (Fintype.card tm.K + 1)) := rfl

@[simp] lemma ReadOnlyFinTM2.toFinTM2_main (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.main = Sum.inl tm.main := rfl

@[simp] lemma ReadOnlyFinTM2.toFinTM2_σ (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.σ = (tm.σ × Option tm.αΓ × Bool) := rfl

@[simp] lemma ReadOnlyFinTM2.toFinTM2_initialState (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.initialState = (tm.initialState, none, false) := rfl

@[simp] lemma ReadOnlyFinTM2.toFinTM2_m (tm : ReadOnlyFinTM2) :
    tm.toFinTM2.m = tm.toFinTM2Prog := rfl

private def simStk {αΓ : Type} {K : Type} {Γ : K → Type}
    (lft rgt : List αΓ) (out : List Bool) (S : ∀ k, List (Γ k)) :
    ∀ k' : SimK K, List (ReadOnlyTM2.SimΓ αΓ Γ k')
  | .inl none => rgt
  | .inl (some false) => lft
  | .inl (some true) => out
  | .inr k => S k

private lemma simStk_update_inr {αΓ : Type} {K : Type} [DecidableEq K] {Γ : K → Type}
    (lft rgt : List αΓ) (out : List Bool) (S : ∀ k, List (Γ k)) (k : K) (u : List (Γ k)) :
    Function.update (simStk lft rgt out S) (.inr k) u =
      simStk lft rgt out (Function.update S k u) := by
  funext j; rcases j with (_ | (_ | _)) | j
  · rfl
  · rfl
  · rfl
  · by_cases hk : j = k
    · subst hk; rw [Function.update_self]; dsimp only [simStk]; rw [Function.update_self]
    · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj h))]
      dsimp only [simStk]; rw [Function.update_of_ne hk]

private lemma simStk_update_inl_none {αΓ : Type} {K : Type} [DecidableEq K] {Γ : K → Type}
    (lft rgt u : List αΓ) (out : List Bool) (S : ∀ k, List (Γ k)) :
    Function.update (simStk lft rgt out S) (.inl none) u = simStk lft u out S := by
  funext j; rcases j with (_ | (_ | _)) | j <;> rfl

private lemma simStk_update_inl_false {αΓ : Type} {K : Type} [DecidableEq K] {Γ : K → Type}
    (lft u rgt : List αΓ) (out : List Bool) (S : ∀ k, List (Γ k)) :
    Function.update (simStk lft rgt out S) (.inl (some false)) u = simStk u rgt out S := by
  funext j; rcases j with (_ | (_ | _)) | j <;> rfl

private lemma simStk_update_inl_true {αΓ : Type} {K : Type} [DecidableEq K] {Γ : K → Type}
    (lft rgt : List αΓ) (out u : List Bool) (S : ∀ k, List (Γ k)) :
    Function.update (simStk lft rgt out S) (.inl (some true)) u = simStk lft rgt u S := by
  funext j; rcases j with (_ | (_ | _)) | j <;> rfl

private def simCfg {αΓ : Type} {K : Type} {Γ : K → Type} {Λ σ : Type}
    (acc : σ → Bool) (nK : ℕ) (c : ReadOnlyTM2.Cfg αΓ Γ Λ σ) :
    TM2.Cfg (ReadOnlyTM2.SimΓ αΓ Γ) (SimΛ Λ nK) (Simσ αΓ σ) :=
  ⟨match c.l with | some l => some (.inl l) | none => some (.inr (.inl false)),
   (c.var, none, false),
   simStk c.inLeft c.inRight (if c.l.isSome then [] else [acc c.var]) c.stk⟩

private lemma totalSpace_simCfg {αΓ K : Type} [Fintype K] {Γ : K → Type}
    {Λ σ : Type} (acc : σ → Bool) (nK : ℕ) (c : ReadOnlyTM2.Cfg αΓ Γ Λ σ) :
    TM2.Cfg.totalSpace (simCfg acc nK c) =
      c.inLeft.length + c.inRight.length + c.workSpace +
        (if c.l.isSome then 0 else 1) := by
  rw [TM2.Cfg.totalSpace_def]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, simCfg, simStk,
    ReadOnlyTM2.Cfg.workSpace_def]
  split_ifs <;> simp <;> omega

private lemma stepAux_translateStmt {αΓ K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (a₀Opt : Option αΓ) (ha₀ : ∀ _ : αΓ, a₀Opt.isSome) (acc : σ → Bool) (nK : ℕ)
    (s : ReadOnlyTM2.Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (translateStmt a₀Opt acc nK s) (v, none, false) (simStk lft rgt [] S) =
      simCfg acc nK (ReadOnlyTM2.stepAux s v lft rgt S) := by
  induction s generalizing v lft rgt S with
  | push k f q ih =>
    dsimp only [translateStmt, TM2.stepAux, simStk]
    rw [ReadOnlyTM2.stepAux_push, simStk_update_inr]
    exact ih v lft rgt _
  | peek k f q ih =>
    dsimp only [translateStmt, TM2.stepAux, simStk]
    rw [ReadOnlyTM2.stepAux_peek]
    exact ih _ lft rgt S
  | pop k f q ih =>
    dsimp only [translateStmt, TM2.stepAux, simStk]
    rw [ReadOnlyTM2.stepAux_pop, simStk_update_inr]
    exact ih _ lft rgt _
  | readInput f q ih =>
    dsimp only [translateStmt, TM2.stepAux, simStk]
    rw [ReadOnlyTM2.stepAux_readInput]
    exact ih _ lft rgt S
  | atInputStart f q ih =>
    dsimp only [translateStmt, TM2.stepAux, simStk]
    rw [ReadOnlyTM2.stepAux_atInputStart]
    cases lft <;> exact ih _ _ rgt S
  | moveInput d q ih =>
    cases d
    · rcases a₀Opt with _ | a₀
      · cases lft with
        | nil =>
          rw [ReadOnlyTM2.stepAux_moveInput_left_nil]
          dsimp only [translateStmt]
          exact ih v [] rgt S
        | cons x _ => have := ha₀ x; simp at this
      · cases lft with
        | nil =>
          rw [ReadOnlyTM2.stepAux_moveInput_left_nil]
          dsimp only [translateStmt, TM2.stepAux, simStk, List.head?_nil,
            List.tail_nil, Option.isSome_none, Bool.cond_false]
          rw [simStk_update_inl_false]
          exact ih v [] rgt S
        | cons x xs =>
          rw [ReadOnlyTM2.stepAux_moveInput_left_cons]
          dsimp only [translateStmt, TM2.stepAux, simStk, List.head?_cons,
            List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
          rw [simStk_update_inl_false, simStk_update_inl_none]
          simpa [simStk] using ih v xs (x :: rgt) S
    · rcases a₀Opt with _ | a₀
      · cases rgt with
        | nil =>
          rw [ReadOnlyTM2.stepAux_moveInput_right_nil]
          dsimp only [translateStmt]
          exact ih v lft [] S
        | cons x _ => have := ha₀ x; simp at this
      · cases rgt with
        | nil =>
          rw [ReadOnlyTM2.stepAux_moveInput_right_nil]
          dsimp only [translateStmt, TM2.stepAux, simStk, List.head?_nil,
            List.tail_nil, Option.isSome_none, Bool.cond_false]
          rw [simStk_update_inl_none]
          exact ih v lft [] S
        | cons x xs =>
          rw [ReadOnlyTM2.stepAux_moveInput_right_cons]
          dsimp only [translateStmt, TM2.stepAux, simStk, List.head?_cons,
            List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
          rw [simStk_update_inl_none, simStk_update_inl_false]
          simpa [simStk] using ih v (x :: lft) xs S
  | load a q ih =>
    dsimp only [translateStmt, TM2.stepAux]
    rw [ReadOnlyTM2.stepAux_load]
    exact ih _ lft rgt S
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [translateStmt, TM2.stepAux]
    rw [ReadOnlyTM2.stepAux_branch]
    cases c v <;> [exact ih₂ v lft rgt S; exact ih₁ v lft rgt S]
  | goto l =>
    rw [ReadOnlyTM2.stepAux_goto]; rfl
  | halt =>
    dsimp only [translateStmt, TM2.stepAux, simStk]
    rw [ReadOnlyTM2.stepAux_halt, simStk_update_inl_true]
    rfl

private lemma totalSpace_simStk {αΓ K : Type} [Fintype K] {Γ : K → Type}
    {Λ σ : Type} (l : Option (SimΛ Λ (Fintype.card K))) (v : σ) (lft rgt : List αΓ)
    (out : List Bool) (S : ∀ k, List (Γ k)) :
    TM2.Cfg.totalSpace (⟨l, (v, none, false), simStk lft rgt out S⟩ :
        TM2.Cfg (ReadOnlyTM2.SimΓ αΓ Γ) (SimΛ Λ (Fintype.card K)) (Simσ αΓ σ)) =
      lft.length + rgt.length + out.length + ∑ k : K, (S k).length := by
  rw [TM2.Cfg.totalSpace_def]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, simStk]
  omega

private lemma cfg_eq_sim {αΓ K : Type} {Γ : K → Type} {Λ σ : Type}
    {c₁ c₂ : TM2.Cfg (ReadOnlyTM2.SimΓ αΓ Γ) Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private abbrev SimCfg (tm : ReadOnlyFinTM2) :=
  TM2.Cfg (ReadOnlyTM2.SimΓ tm.αΓ tm.Γ) (SimΛ tm.Λ (Fintype.card tm.K)) (Simσ tm.αΓ tm.σ)

private lemma drain_inl_false (tm : ReadOnlyFinTM2) (v : tm.σ) (lft rgt : List tm.αΓ)
    (out : List Bool) (S : ∀ k, List (tm.Γ k)) (B : ℕ)
    (hB : lft.length + rgt.length + out.length + ∑ k : tm.K, (S k).length ≤ B) :
    ∃ k ≤ rgt.length + 1,
      (flip bind (TM2.step tm.toFinTM2Prog))^[k]
        (some (⟨some (Sum.inr (Sum.inl false)), (v, none, false),
          simStk lft rgt out S⟩ : SimCfg tm)) =
        some (⟨some (Sum.inr (Sum.inl true)), (v, none, false),
          simStk lft [] out S⟩ : SimCfg tm) ∧
      ∀ j ≤ k, ∀ c : SimCfg tm,
        (flip bind (TM2.step tm.toFinTM2Prog))^[j]
          (some (⟨some (Sum.inr (Sum.inl false)), (v, none, false),
            simStk lft rgt out S⟩ : SimCfg tm)) = some c →
          c.totalSpace ≤ B := by
  induction rgt with
  | nil =>
    have hst : TM2.step tm.toFinTM2Prog (⟨some (Sum.inr (Sum.inl false)), (v, none, false),
          simStk lft [] out S⟩ : SimCfg tm) =
        some (⟨some (Sum.inr (Sum.inl true)), (v, none, false),
          simStk lft [] out S⟩ : SimCfg tm) := by
      change some (TM2.stepAux (drainProg _ _ _ _ _ tm.m (.inr (.inl false))) _ _) = _
      simp only [drainProg, TM2.stepAux, simStk, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, simStk_update_inl_none]
    refine ⟨1, le_rfl, by rw [Function.iterate_one]; exact hst, fun j hj c hc ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; exact hB
    · rw [Function.iterate_one] at hc
      dsimp only [flip, Bind.bind, Option.bind] at hc
      rw [hst] at hc; obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; simpa using hB
  | cons x xs ih =>
    have hst : TM2.step tm.toFinTM2Prog (⟨some (Sum.inr (Sum.inl false)), (v, none, false),
          simStk lft (x :: xs) out S⟩ : SimCfg tm) =
        some (⟨some (Sum.inr (Sum.inl false)), (v, none, false),
          simStk lft xs out S⟩ : SimCfg tm) := by
      change some (TM2.stepAux (drainProg _ _ _ _ _ tm.m (.inr (.inl false))) _ _) = _
      simp only [drainProg, TM2.stepAux, simStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, simStk_update_inl_none]
    have hB' : lft.length + xs.length + out.length + ∑ k : tm.K, (S k).length ≤ B := by
      simp only [List.length_cons] at hB; omega
    rcases ih hB' with ⟨k, hk, hev, hsp⟩
    refine ⟨k + 1, by simp only [List.length_cons]; omega,
      by rw [sim_iterate_bind_some_step _ k hst, hev], fun j hj c hc ↦ ?_⟩
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; exact hB
    | succ j =>
      rw [sim_iterate_bind_some_step _ j hst] at hc
      exact hsp j (Nat.le_of_succ_le_succ hj) c hc

private lemma drain_inl_true (tm : ReadOnlyFinTM2) (v : tm.σ) (lft : List tm.αΓ)
    (out : List Bool) (S : ∀ k, List (tm.Γ k)) (B : ℕ)
    (hB : lft.length + out.length + ∑ k : tm.K, (S k).length ≤ B) :
    ∃ k ≤ lft.length + 1,
      (flip bind (TM2.step tm.toFinTM2Prog))^[k]
        (some (⟨some (Sum.inr (Sum.inl true)), (v, none, false),
          simStk lft [] out S⟩ : SimCfg tm)) =
        some (⟨some (Sum.inr (Sum.inr 0)), (v, none, false),
          simStk [] [] out S⟩ : SimCfg tm) ∧
      ∀ j ≤ k, ∀ c : SimCfg tm,
        (flip bind (TM2.step tm.toFinTM2Prog))^[j]
          (some (⟨some (Sum.inr (Sum.inl true)), (v, none, false),
            simStk lft [] out S⟩ : SimCfg tm)) = some c →
          c.totalSpace ≤ B := by
  induction lft with
  | nil =>
    have hst : TM2.step tm.toFinTM2Prog (⟨some (Sum.inr (Sum.inl true)), (v, none, false),
          simStk [] [] out S⟩ : SimCfg tm) =
        some (⟨some (Sum.inr (Sum.inr 0)), (v, none, false),
          simStk [] [] out S⟩ : SimCfg tm) := by
      change some (TM2.stepAux (drainProg _ _ _ _ _ tm.m (.inr (.inl true))) _ _) = _
      simp only [drainProg, TM2.stepAux, simStk, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, simStk_update_inl_false]
    refine ⟨1, le_rfl, by rw [Function.iterate_one]; exact hst, fun j hj c hc ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; simpa using hB
    · rw [Function.iterate_one] at hc
      dsimp only [flip, Bind.bind, Option.bind] at hc
      rw [hst] at hc; obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; simpa using hB
  | cons x xs ih =>
    have hst : TM2.step tm.toFinTM2Prog (⟨some (Sum.inr (Sum.inl true)), (v, none, false),
          simStk (x :: xs) [] out S⟩ : SimCfg tm) =
        some (⟨some (Sum.inr (Sum.inl true)), (v, none, false),
          simStk xs [] out S⟩ : SimCfg tm) := by
      change some (TM2.stepAux (drainProg _ _ _ _ _ tm.m (.inr (.inl true))) _ _) = _
      simp only [drainProg, TM2.stepAux, simStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, simStk_update_inl_false]
    have hB' : xs.length + out.length + ∑ k : tm.K, (S k).length ≤ B := by
      simp only [List.length_cons] at hB; omega
    rcases ih hB' with ⟨k, hk, hev, hsp⟩
    refine ⟨k + 1, by simp only [List.length_cons]; omega,
      by rw [sim_iterate_bind_some_step _ k hst, hev], fun j hj c hc ↦ ?_⟩
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; simpa using hB
    | succ j =>
      rw [sim_iterate_bind_some_step _ j hst] at hc
      exact hsp j (Nat.le_of_succ_le_succ hj) c hc

private lemma drain_stk_one (tm : ReadOnlyFinTM2) (v : tm.σ) (out : List Bool)
    (i : ℕ) (hi : i < Fintype.card tm.K) (S : ∀ k, List (tm.Γ k)) (B : ℕ)
    (hB : out.length + ∑ k : tm.K, (S k).length ≤ B) :
    ∃ steps ≤ (S ((Fintype.equivFin tm.K).symm ⟨i, hi⟩)).length + 1,
      (flip bind (TM2.step tm.toFinTM2Prog))^[steps]
        (some (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_lt hi⟩)), (v, none, false),
          simStk [] [] out S⟩ : SimCfg tm)) =
        some (⟨some (Sum.inr (Sum.inr ⟨i + 1, Nat.succ_lt_succ hi⟩)), (v, none, false),
          simStk [] [] out
            (Function.update S ((Fintype.equivFin tm.K).symm ⟨i, hi⟩) [])⟩ : SimCfg tm) ∧
      ∀ j ≤ steps, ∀ c : SimCfg tm,
        (flip bind (TM2.step tm.toFinTM2Prog))^[j]
          (some (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_lt hi⟩)), (v, none, false),
            simStk [] [] out S⟩ : SimCfg tm)) = some c →
          c.totalSpace ≤ B := by
  have hsum_upd : ∀ (T : ∀ k, List (tm.Γ k))
      (u : List (tm.Γ ((Fintype.equivFin tm.K).symm ⟨i, hi⟩))),
      u.length ≤ (T ((Fintype.equivFin tm.K).symm ⟨i, hi⟩)).length →
      ∑ k : tm.K, (Function.update T ((Fintype.equivFin tm.K).symm ⟨i, hi⟩) u k).length ≤
        ∑ k : tm.K, (T k).length := by
    intro T u hu
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((Fintype.equivFin tm.K).symm ⟨i, hi⟩)),
      ← Finset.add_sum_erase _ (fun k ↦ (T k).length)
        (Finset.mem_univ ((Fintype.equivFin tm.K).symm ⟨i, hi⟩))]
    have hcongr : ∑ k ∈ Finset.univ.erase ((Fintype.equivFin tm.K).symm ⟨i, hi⟩),
          (Function.update T ((Fintype.equivFin tm.K).symm ⟨i, hi⟩) u k).length =
        ∑ k ∈ Finset.univ.erase ((Fintype.equivFin tm.K).symm ⟨i, hi⟩), (T k).length :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    simp only [Function.update_self, hcongr]; omega
  generalize hu : S ((Fintype.equivFin tm.K).symm ⟨i, hi⟩) = u
  induction u generalizing S with
  | nil =>
    have hnil : Function.update S ((Fintype.equivFin tm.K).symm ⟨i, hi⟩) [] = S := by
      funext k
      by_cases hk : k = (Fintype.equivFin tm.K).symm ⟨i, hi⟩
      · subst hk; simp [hu]
      · rw [Function.update_of_ne hk]
    rw [hnil]
    have hst : TM2.step tm.toFinTM2Prog (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_lt hi⟩)),
          (v, none, false), simStk [] [] out S⟩ : SimCfg tm) =
        some (⟨some (Sum.inr (Sum.inr ⟨i + 1, Nat.succ_lt_succ hi⟩)),
          (v, none, false), simStk [] [] out S⟩ : SimCfg tm) := by
      change some (TM2.stepAux (drainProg _ _ _ _ _ tm.m (.inr (.inr ⟨i, _⟩))) _ _) = _
      simp only [drainProg, hi, ↓reduceDIte, TM2.stepAux, simStk, hu, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, simStk_update_inr, hnil]
    refine ⟨1, le_rfl, by rw [Function.iterate_one]; exact hst, fun j hj c hc ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; simpa using hB
    · rw [Function.iterate_one] at hc
      dsimp only [flip, Bind.bind, Option.bind] at hc
      rw [hst] at hc; obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; simpa using hB
  | cons x xs ih =>
    let S' := Function.update S ((Fintype.equivFin tm.K).symm ⟨i, hi⟩) xs
    have hsum_drop : ∑ k : tm.K, (S' k).length ≤ ∑ k : tm.K, (S k).length := by
      dsimp only [S']
      exact hsum_upd S xs (by rw [hu]; simp)
    have hB' : out.length + ∑ k : tm.K, (S' k).length ≤ B := by omega
    have hst : TM2.step tm.toFinTM2Prog (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_lt hi⟩)),
          (v, none, false), simStk [] [] out S⟩ : SimCfg tm) =
        some (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_lt hi⟩)),
          (v, none, false), simStk [] [] out S'⟩ : SimCfg tm) := by
      change some (TM2.stepAux (drainProg _ _ _ _ _ tm.m (.inr (.inr ⟨i, _⟩))) _ _) = _
      simp only [drainProg, hi, ↓reduceDIte, TM2.stepAux, simStk, hu, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, simStk_update_inr, S']
    rcases ih S' hB' (by simp [S']) with ⟨steps, hst_le, hev, hsp⟩
    have heq_upd : Function.update S' ((Fintype.equivFin tm.K).symm ⟨i, hi⟩) [] =
        Function.update S ((Fintype.equivFin tm.K).symm ⟨i, hi⟩) [] := by
      funext k
      by_cases hk : k = (Fintype.equivFin tm.K).symm ⟨i, hi⟩
      · subst hk; simp [S']
      · simp [S', hk]
    rw [heq_upd] at hev
    refine ⟨steps + 1, by simp only [List.length_cons]; omega,
      by rw [sim_iterate_bind_some_step _ steps hst, hev], fun j hj c hc ↦ ?_⟩
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hc
      rw [totalSpace_simStk]; simpa using hB
    | succ j =>
      rw [sim_iterate_bind_some_step _ j hst] at hc
      exact hsp j (Nat.le_of_succ_le_succ hj) c hc

private lemma drain_all_stk (tm : ReadOnlyFinTM2) (v : tm.σ) (out : List Bool)
    (i : ℕ) (hi : i ≤ Fintype.card tm.K) (S : ∀ k, List (tm.Γ k)) (B : ℕ)
    (hclean : ∀ j : Fin (Fintype.card tm.K), j.1 < i →
      S ((Fintype.equivFin tm.K).symm j) = [])
    (hB : out.length + ∑ k : tm.K, (S k).length ≤ B) :
    ∃ steps ≤ (∑ k : tm.K, (S k).length) + (Fintype.card tm.K - i) + 1,
      (flip bind (TM2.step tm.toFinTM2Prog))^[steps]
        (some (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_le hi⟩)), (v, none, false),
          simStk [] [] out S⟩ : SimCfg tm)) =
        some (⟨none, (tm.initialState, none, false), simStk [] [] out (fun _ ↦ [])⟩ :
          SimCfg tm) ∧
      ∀ j ≤ steps, ∀ c : SimCfg tm,
        (flip bind (TM2.step tm.toFinTM2Prog))^[j]
          (some (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_le hi⟩)), (v, none, false),
            simStk [] [] out S⟩ : SimCfg tm)) = some c →
          c.totalSpace ≤ B := by
  let eK := (Fintype.equivFin tm.K).symm
  have hdec : ∀ m, Fintype.card tm.K - i = m →
      ∃ steps ≤ (∑ k : tm.K, (S k).length) + m + 1,
        (flip bind (TM2.step tm.toFinTM2Prog))^[steps]
          (some (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_le hi⟩)), (v, none, false),
            simStk [] [] out S⟩ : SimCfg tm)) =
          some (⟨none, (tm.initialState, none, false), simStk [] [] out (fun _ ↦ [])⟩ :
            SimCfg tm) ∧
        ∀ j ≤ steps, ∀ c : SimCfg tm,
          (flip bind (TM2.step tm.toFinTM2Prog))^[j]
            (some (⟨some (Sum.inr (Sum.inr ⟨i, Nat.lt_succ_of_le hi⟩)), (v, none, false),
              simStk [] [] out S⟩ : SimCfg tm)) = some c →
            c.totalSpace ≤ B := by
    intro m
    induction m generalizing i S with
    | zero =>
      intro hm
      have hieq : i = Fintype.card tm.K := by omega
      subst hieq
      have hzero : ∀ k : tm.K, S k = [] := fun k ↦ by
        have h1 := hclean (Fintype.equivFin tm.K k) (Fintype.equivFin tm.K k).2
        have hcast : ∀ a b : tm.K, a = b → S a = [] → S b = [] := by
          rintro a _ rfl h; exact h
        exact hcast _ _ (Equiv.symm_apply_apply (Fintype.equivFin tm.K) k) h1
      have hhalt_eq : (⟨none, (tm.initialState, none, false), simStk [] [] out S⟩ :
          SimCfg tm) =
          ⟨none, (tm.initialState, none, false), simStk [] [] out (fun _ ↦ [])⟩ :=
        cfg_eq_sim rfl rfl fun k' ↦ by
          rcases k' with (_ | (_ | _)) | k'
          · rfl
          · rfl
          · rfl
          · exact hzero k'
      have hst : TM2.step tm.toFinTM2Prog (⟨some (Sum.inr (Sum.inr ⟨Fintype.card tm.K,
            Nat.lt_succ_self (Fintype.card tm.K)⟩)), (v, none, false),
            simStk [] [] out S⟩ : SimCfg tm) =
          some (⟨none, (tm.initialState, none, false), simStk [] [] out (fun _ ↦ [])⟩ :
            SimCfg tm) := by
        rw [← hhalt_eq]
        change some (TM2.stepAux (drainProg _ _ _ _ _ tm.m (.inr (.inr ⟨Fintype.card tm.K, _⟩)))
          _ _) = _
        simp [drainProg, TM2.stepAux]
      refine ⟨1, by omega, by rw [Function.iterate_one]; exact hst, fun j hj c hc ↦ ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · obtain rfl := Option.some.inj hc; rw [totalSpace_simStk]; simpa using hB
      · rw [Function.iterate_one] at hc
        dsimp only [flip, Bind.bind, Option.bind] at hc
        rw [hst] at hc; obtain rfl := Option.some.inj hc
        rw [← hhalt_eq, totalSpace_simStk]; simpa using hB
    | succ m ih =>
      intro hm
      have hlt : i < Fintype.card tm.K := by omega
      let kCur := eK ⟨i, hlt⟩
      let S' := Function.update S kCur []
      rcases drain_stk_one tm v out i hlt S B hB with ⟨s₁, hs₁, hev₁, hsp₁⟩
      have hsum_drop : ∑ k : tm.K, (S' k).length + (S kCur).length =
          ∑ k : tm.K, (S k).length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kCur),
          ← Finset.add_sum_erase _ (fun k ↦ (S k).length) (Finset.mem_univ kCur)]
        have hc : ∑ k ∈ Finset.univ.erase kCur, (S' k).length =
            ∑ k ∈ Finset.univ.erase kCur, (S k).length :=
          Finset.sum_congr rfl fun k hk ↦ by
            dsimp only [S']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        dsimp only [S']; rw [Function.update_self, List.length_nil, hc]; omega
      have hclean' : ∀ j : Fin (Fintype.card tm.K), j.1 < i + 1 → S' (eK j) = [] := by
        intro j hj
        by_cases hjlt : j.1 < i
        · have hne : eK j ≠ kCur := fun h ↦ by
            have := congr_arg Fin.val (eK.injective h)
            dsimp only at this; omega
          dsimp only [S']; rw [Function.update_of_ne hne]; exact hclean j hjlt
        · have hj_eq : j = ⟨i, hlt⟩ := Fin.ext (by dsimp only; omega)
          subst hj_eq; dsimp only [S', kCur]; rw [Function.update_self]
      have hB' : out.length + ∑ k : tm.K, (S' k).length ≤ B := by omega
      rcases ih (i + 1) (by omega) S' hclean' hB' (by omega) with ⟨s₂, hs₂, hev₂, hsp₂⟩
      refine ⟨s₂ + s₁, ?_,
        by rw [Function.iterate_add_apply, hev₁, hev₂], fun j hj c hc ↦ ?_⟩
      · have hs₁' : s₁ ≤ (S kCur).length + 1 := hs₁
        omega
      · by_cases hle : j ≤ s₁
        · exact hsp₁ j hle c hc
        · rw [show j = (j - s₁) + s₁ by omega, Function.iterate_add_apply, hev₁] at hc
          exact hsp₂ (j - s₁) (by omega) c hc
  exact hdec (Fintype.card tm.K - i) rfl

private lemma ro_iterate_tape_len (tm : ReadOnlyFinTM2) (L : List tm.αΓ) (t : ℕ)
    {c : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ}
    (h : (flip bind (ReadOnlyTM2.step tm.m))^[t] (some (tm.initList L)) = some c) :
    c.inLeft.length + c.inRight.length = L.length := by
  have ht : ∀ s c₀ c₁, (flip bind (ReadOnlyTM2.step tm.m))^[s] (some c₀) = some c₁ →
      c₁.inLeft.reverse ++ c₁.inRight = c₀.inLeft.reverse ++ c₀.inRight := by
    intro s
    induction s with
    | zero => intro c₀ c₁ hc; obtain rfl := Option.some.inj hc; rfl
    | succ s ih =>
      intro c₀ c₁ hc
      rcases hs : ReadOnlyTM2.step tm.m c₀ with _ | cmid
      · rw [Function.iterate_succ_apply] at hc
        change (flip bind (ReadOnlyTM2.step tm.m))^[s] (ReadOnlyTM2.step tm.m c₀) = some c₁ at hc
        rw [hs, sim_iterate_bind_none] at hc; cases hc
      · rw [sim_iterate_bind_some_step _ s hs] at hc
        exact (ih cmid c₁ hc).trans (ReadOnlyTM2.step_tape_eq hs)
  have hle := congr_arg List.length (ht t (tm.initList L) c h)
  rw [ReadOnlyFinTM2.initList_inLeft, ReadOnlyFinTM2.initList_inRight] at hle
  simpa using hle

private lemma sim_iterate_to_tm2 (tm : ReadOnlyFinTM2) (L : List tm.αΓ) (steps : ℕ)
    {c : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ}
    (h : (flip bind (ReadOnlyTM2.step tm.m))^[steps] (some (tm.initList L)) = some c)
    {Sbd : ℕ} (hsp : ∀ j ≤ steps, ∀ c',
      (flip bind (ReadOnlyTM2.step tm.m))^[j] (some (tm.initList L)) = some c' →
        c'.workSpace ≤ Sbd) :
    (flip bind (TM2.step tm.toFinTM2Prog))^[steps]
      (some (simCfg tm.accept (Fintype.card tm.K) (tm.initList L))) =
      some (simCfg tm.accept (Fintype.card tm.K) c) ∧
    ∀ j ≤ steps, ∀ c' : SimCfg tm,
      (flip bind (TM2.step tm.toFinTM2Prog))^[j]
        (some (simCfg tm.accept (Fintype.card tm.K) (tm.initList L))) = some c' →
        c'.totalSpace ≤ L.length + Sbd + 1 := by
  have hstep_sim : ∀ (c₁ c₂ : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ),
      ReadOnlyTM2.step tm.m c₁ = some c₂ →
      TM2.step tm.toFinTM2Prog (simCfg tm.accept (Fintype.card tm.K) c₁) =
        some (simCfg tm.accept (Fintype.card tm.K) c₂) := by
    intro c₁ c₂ hst
    rcases c₁ with ⟨_ | l, v, lft, rgt, S⟩
    · cases hst
    · obtain rfl := Option.some.inj hst
      change some (TM2.stepAux (drainProg (sampleOptRO tm.αΓ) tm.initialState tm.accept
        (Fintype.card tm.K) (Fintype.equivFin tm.K).symm tm.m (.inl l)) _ _) = _
      exact congrArg some (stepAux_translateStmt (sampleOptRO tm.αΓ)
        (fun x ↦ by classical simp [sampleOptRO, show Nonempty tm.αΓ from ⟨x⟩])
        tm.accept (Fintype.card tm.K) (tm.m l) v lft rgt S)
  have hmain : ∀ t (c₀ c₁ : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ),
      (flip bind (ReadOnlyTM2.step tm.m))^[t] (some c₀) = some c₁ →
      (flip bind (TM2.step tm.toFinTM2Prog))^[t]
        (some (simCfg tm.accept (Fintype.card tm.K) c₀)) =
        some (simCfg tm.accept (Fintype.card tm.K) c₁) := by
    intro t
    induction t with
    | zero => intro c₀ c₁ hc; obtain rfl := Option.some.inj hc; rfl
    | succ t ih =>
      intro c₀ c₁ hc
      rcases hs : ReadOnlyTM2.step tm.m c₀ with _ | cmid
      · rw [Function.iterate_succ_apply] at hc
        change (flip bind (ReadOnlyTM2.step tm.m))^[t] (ReadOnlyTM2.step tm.m c₀) = some c₁ at hc
        rw [hs, sim_iterate_bind_none] at hc; cases hc
      · rw [sim_iterate_bind_some_step _ t hs] at hc
        rw [sim_iterate_bind_some_step _ t (hstep_sim c₀ cmid hs)]
        exact ih cmid c₁ hc
  refine ⟨hmain steps (tm.initList L) c h, fun j hj c' hc' ↦ ?_⟩
  rcases hro : (flip bind (ReadOnlyTM2.step tm.m))^[j] (some (tm.initList L)) with _ | cro
  · have hnone : (flip bind (ReadOnlyTM2.step tm.m))^[steps] (some (tm.initList L)) = none := by
      rw [show steps = (steps - j) + j by omega, Function.iterate_add_apply, hro,
        sim_iterate_bind_none]
    rw [h] at hnone; cases hnone
  · rw [hmain j (tm.initList L) cro hro] at hc'
    obtain rfl := Option.some.inj hc'
    rw [totalSpace_simCfg]
    have hlen := ro_iterate_tape_len tm L j hro
    have hws := hsp j hj cro hro
    have hbit : (if cro.l.isSome then 0 else 1) ≤ 1 := by split_ifs <;> omega
    omega

private lemma simInit_eq_initList (tm : ReadOnlyFinTM2) (L : List tm.αΓ) :
    simCfg tm.accept (Fintype.card tm.K) (tm.initList L) = initList tm.toFinTM2 L :=
  cfg_eq_sim rfl rfl fun k' ↦ by
    rcases k' with (_ | (_ | _)) | k' <;> rfl

private lemma simHalt_eq_haltList (tm : ReadOnlyFinTM2) (out : List Bool) :
    (⟨none, (tm.initialState, none, false), simStk [] [] out (fun _ ↦ [])⟩ : SimCfg tm) =
      haltList tm.toFinTM2 out :=
  cfg_eq_sim rfl rfl fun k' ↦ by
    rcases k' with (_ | (_ | _)) | k' <;> rfl

private lemma sim_outputsInTime_exists {tm : ReadOnlyFinTM2} {L : List tm.αΓ} {b : Bool}
    {T S : ℕ} (h : ReadOnlyTM2OutputsInTimeSpace tm L b T S) :
    ∃ steps ≤ T + L.length + S + Fintype.card tm.K + 5,
      (flip bind tm.toFinTM2.step)^[steps] (some (initList tm.toFinTM2 L)) =
        some (haltList tm.toFinTM2 (encodeBool b)) := by
  rw [readOnlyTM2OutputsInTimeSpace_def] at h
  rcases h with ⟨steps, c, hst, hev, hl, hacc, hsp⟩
  obtain ⟨hsim, _⟩ := sim_iterate_to_tm2 tm L steps hev hsp
  have htlen := ro_iterate_tape_len tm L steps hev
  have hcw : c.workSpace ≤ S := hsp steps le_rfl c hev
  let B := L.length + S + 1
  have hsim_cfg : simCfg tm.accept (Fintype.card tm.K) c =
      ⟨some (Sum.inr (Sum.inl false)), (c.var, none, false),
        simStk c.inLeft c.inRight (encodeBool b) c.stk⟩ := by
    simp [simCfg, hl, hacc, encodeBool]
  rw [hsim_cfg] at hsim
  have hB0 : c.inLeft.length + c.inRight.length + (encodeBool b).length +
      ∑ k : tm.K, (c.stk k).length ≤ B := by
    have hbl : (encodeBool b).length = 1 := rfl
    rw [hbl, ← ReadOnlyTM2.Cfg.workSpace_def]; dsimp only [B]; omega
  obtain ⟨k₀, hk₀, hev₀, _⟩ :=
    drain_inl_false tm c.var c.inLeft c.inRight (encodeBool b) c.stk B hB0
  have hB1 : c.inLeft.length + (encodeBool b).length + ∑ k : tm.K, (c.stk k).length ≤ B := by
    omega
  obtain ⟨k₁, hk₁, hev₁, _⟩ := drain_inl_true tm c.var c.inLeft (encodeBool b) c.stk B hB1
  have hB2 : (encodeBool b).length + ∑ k : tm.K, (c.stk k).length ≤ B := by omega
  obtain ⟨k₂, hk₂, hev₂, _⟩ := drain_all_stk tm c.var (encodeBool b) 0 (Nat.zero_le _)
    c.stk B (fun _ h ↦ (Nat.not_lt_zero _ h).elim) hB2
  have hev₂' : (flip bind (TM2.step tm.toFinTM2Prog))^[k₂]
      (some (⟨some (Sum.inr (Sum.inr 0)), (c.var, none, false),
        simStk [] [] (encodeBool b) c.stk⟩ : SimCfg tm)) =
      some (⟨none, (tm.initialState, none, false),
        simStk [] [] (encodeBool b) (fun _ ↦ [])⟩ : SimCfg tm) := hev₂
  have hev_all : (flip bind tm.toFinTM2.step)^[k₂ + k₁ + k₀ + steps]
      (some (initList tm.toFinTM2 L)) = some (haltList tm.toFinTM2 (encodeBool b)) := by
    change (flip bind (TM2.step tm.toFinTM2Prog))^[k₂ + k₁ + k₀ + steps]
      (some (initList tm.toFinTM2 L)) = some (haltList tm.toFinTM2 (encodeBool b))
    rw [← simInit_eq_initList, ← simHalt_eq_haltList,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      hsim, hev₀, hev₁, hev₂']
    rfl
  refine ⟨k₂ + k₁ + k₀ + steps, ?_, hev_all⟩
  rw [Nat.sub_zero] at hk₂
  rw [ReadOnlyTM2.Cfg.workSpace_def] at hcw
  omega

/-- Simulation of `ReadOnlyTM2OutputsInTimeSpace` on `tm.toFinTM2` with an explicit step bound. -/
noncomputable def ReadOnlyTM2OutputsInTimeSpace.toTM2OutputsInTime {tm : ReadOnlyFinTM2}
    {L : List tm.αΓ} {b : Bool} {T S : ℕ}
    (h : ReadOnlyTM2OutputsInTimeSpace tm L b T S) :
    TM2OutputsInTime tm.toFinTM2 L (some (encodeBool b))
      (T + L.length + S + Fintype.card tm.K + 5) := by
  classical
  have hex := sim_outputsInTime_exists h
  exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).2⟩, (Classical.choose_spec hex).1⟩

/-- Simulation of `ReadOnlyTM2OutputsInSpace` on `tm.toFinTM2` preserving total space within
`L.length + S + 1`. -/
theorem ReadOnlyTM2OutputsInSpace.toTM2OutputsInSpace {tm : ReadOnlyFinTM2}
    {L : List tm.αΓ} {b : Bool} {S : ℕ} (h : ReadOnlyTM2OutputsInSpace tm L b S) :
    TM2OutputsInSpace tm.toFinTM2 L (some (encodeBool b)) (L.length + S + 1) := by
  rw [readOnlyTM2OutputsInSpace_def] at h
  rcases h with ⟨steps, c, hev, hl, hacc, hsp⟩
  obtain ⟨hsim, hsim_sp⟩ := sim_iterate_to_tm2 tm L steps hev hsp
  have htlen := ro_iterate_tape_len tm L steps hev
  have hcw : c.workSpace ≤ S := hsp steps le_rfl c hev
  let B := L.length + S + 1
  have hsim_cfg : simCfg tm.accept (Fintype.card tm.K) c =
      ⟨some (Sum.inr (Sum.inl false)), (c.var, none, false),
        simStk c.inLeft c.inRight (encodeBool b) c.stk⟩ := by
    simp [simCfg, hl, hacc, encodeBool]
  rw [hsim_cfg] at hsim
  have hB0 : c.inLeft.length + c.inRight.length + (encodeBool b).length +
      ∑ k : tm.K, (c.stk k).length ≤ B := by
    have hbl : (encodeBool b).length = 1 := rfl
    rw [hbl, ← ReadOnlyTM2.Cfg.workSpace_def]; dsimp only [B]; omega
  obtain ⟨k₀, _, hev₀, hsp₀⟩ :=
    drain_inl_false tm c.var c.inLeft c.inRight (encodeBool b) c.stk B hB0
  have hB1 : c.inLeft.length + (encodeBool b).length + ∑ k : tm.K, (c.stk k).length ≤ B := by
    omega
  obtain ⟨k₁, _, hev₁, hsp₁⟩ := drain_inl_true tm c.var c.inLeft (encodeBool b) c.stk B hB1
  have hB2 : (encodeBool b).length + ∑ k : tm.K, (c.stk k).length ≤ B := by omega
  obtain ⟨k₂, _, hev₂, hsp₂⟩ := drain_all_stk tm c.var (encodeBool b) 0 (Nat.zero_le _)
    c.stk B (fun _ h ↦ (Nat.not_lt_zero _ h).elim) hB2
  have hev₂' : (flip bind (TM2.step tm.toFinTM2Prog))^[k₂]
      (some (⟨some (Sum.inr (Sum.inr 0)), (c.var, none, false),
        simStk [] [] (encodeBool b) c.stk⟩ : SimCfg tm)) =
      some (⟨none, (tm.initialState, none, false),
        simStk [] [] (encodeBool b) (fun _ ↦ [])⟩ : SimCfg tm) := hev₂
  have hsp₂' : ∀ j ≤ k₂, ∀ c' : SimCfg tm,
      (flip bind (TM2.step tm.toFinTM2Prog))^[j]
        (some (⟨some (Sum.inr (Sum.inr 0)), (c.var, none, false),
          simStk [] [] (encodeBool b) c.stk⟩ : SimCfg tm)) = some c' →
        c'.totalSpace ≤ B := hsp₂
  refine tm2OutputsInSpace_iff.mpr ⟨k₂ + (k₁ + (k₀ + steps)), ?_, fun j _ c' hc' ↦ ?_⟩
  · change (flip bind (TM2.step tm.toFinTM2Prog))^[k₂ + (k₁ + (k₀ + steps))]
      (some (initList tm.toFinTM2 L)) = some (haltList tm.toFinTM2 (encodeBool b))
    rw [← simInit_eq_initList, ← simHalt_eq_haltList,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      hsim, hev₀, hev₁, hev₂']
    rfl
  · change (flip bind (TM2.step tm.toFinTM2Prog))^[j]
      (some (initList tm.toFinTM2 L)) = some c' at hc'
    rw [← simInit_eq_initList] at hc'
    by_cases hj0 : j ≤ steps
    · exact hsim_sp j hj0 c' hc'
    · rw [show j = (j - steps) + steps by omega, Function.iterate_add_apply, hsim] at hc'
      by_cases hj1 : j - steps ≤ k₀
      · exact hsp₀ (j - steps) hj1 c' hc'
      · rw [show j - steps = (j - steps - k₀) + k₀ by omega,
          Function.iterate_add_apply, hev₀] at hc'
        by_cases hj2 : j - steps - k₀ ≤ k₁
        · exact hsp₁ (j - steps - k₀) hj2 c' hc'
        · rw [show j - steps - k₀ = (j - steps - k₀ - k₁) + k₁ by omega,
            Function.iterate_add_apply, hev₁] at hc'
          exact hsp₂' (j - steps - k₀ - k₁) (by omega) c' hc'

end Turing
