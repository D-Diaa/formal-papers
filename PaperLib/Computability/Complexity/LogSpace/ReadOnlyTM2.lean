module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.TuringMachine.StackTuringMachine
public import Mathlib.Data.Fintype.Basic

/-!
# Read-Only-Input Multi-Stack Turing Machines (`Turing.ReadOnlyTM2`)

This module defines deterministic two-way read-only-input multi-stack Turing machines
(`Turing.ReadOnlyTM2` and bundled finite machines `Turing.ReadOnlyFinTM2`), workspace measurement
over finite work-stack indices (`Turing.ReadOnlyTM2.Cfg.workSpace`), compositional bounded-time and
bounded-workspace reachability (`Turing.ReadOnlyTM2.ReachesInTimeSpace`), and space- / time-bounded
halting predicates (`Turing.ReadOnlyTM2OutputsInSpace`, `Turing.ReadOnlyTM2OutputsInTimeSpace`).

## Main declarations

- `Turing.ReadOnlyTM2.Stmt`: read-only input statements (`readInput`, `atInputStart`, `moveInput`,
  plus stack `push`, `peek`, `pop`, register `load`, `branch`, `goto`, `halt`).
- `Turing.ReadOnlyTM2.Cfg` and `Turing.ReadOnlyTM2.Cfg.workSpace`: machine configurations and total
  work-stack cell count (excluding the read-only input tape).
- `Turing.ReadOnlyTM2.stepAux` and `Turing.ReadOnlyTM2.step`: deterministic operational semantics
  preserving the read-only input word (`Turing.ReadOnlyTM2.stepAux_tape_eq`, `step_tape_eq`).
- `Turing.ReadOnlyTM2.ReachesInTimeSpace`: compositional step- and workspace-bounded reachability
  with `.refl`, `.mono`, `.step`, `.trans`, `.loop`, `.mapLabels`, and `.of_halts`.
- `Turing.ReadOnlyTM2.Stmt.mapLabels`, `Turing.ReadOnlyTM2.Cfg.mapLabels`,
  `Turing.ReadOnlyTM2.stepAux_mapLabels`: label-embedding combinators for subroutine composition.
- `Turing.ReadOnlyFinTM2`, `Turing.ReadOnlyFinTM2.initList`,
  `Turing.ReadOnlyTM2OutputsInSpace`, `Turing.ReadOnlyTM2OutputsInTimeSpace`: finite machine
  bundle and halting acceptance predicates.
-/

public section

namespace Turing

namespace ReadOnlyTM2

/-- Statements for a deterministic machine with a two-way read-only input tape over `αΓ` and
work stacks `Γ k` (`k : K`). Input tape cells cannot be overwritten or pushed. -/
inductive Stmt (αΓ : Type*) {K : Type*} (Γ : K → Type*) (Λ σ : Type*) : Type _
  | push : ∀ k : K, (σ → Γ k) → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ
  | peek : ∀ k : K, (σ → Option (Γ k) → σ) → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ
  | pop : ∀ k : K, (σ → Option (Γ k) → σ) → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ
  | readInput : (σ → Option αΓ → σ) → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ
  | atInputStart : (σ → Bool → σ) → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ
  | moveInput : Dir → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ
  | load : (σ → σ) → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ
  | branch : (σ → Bool) → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ → Stmt αΓ Γ Λ σ
  | goto : (σ → Λ) → Stmt αΓ Γ Λ σ
  | halt : Stmt αΓ Γ Λ σ

instance Stmt.inhabited {αΓ K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Inhabited (Stmt αΓ Γ Λ σ) :=
  ⟨.halt⟩

/-- Configuration of a read-only-input multi-stack Turing machine: current control label,
internal register, reversed input prefix `inLeft`, remaining input suffix `inRight`, and work
stacks `stk`. -/
structure Cfg (αΓ : Type*) {K : Type*} (Γ : K → Type*) (Λ σ : Type*) : Type _ where
  /-- Current control label, or `none` when halted. -/
  l : Option Λ
  /-- Internal finite-state register. -/
  var : σ
  /-- Reversed prefix of the read-only input tape strictly to the left of the input head. -/
  inLeft : List αΓ
  /-- Suffix of the read-only input tape from the input head rightward. -/
  inRight : List αΓ
  /-- Read/write work stacks. -/
  stk : ∀ k : K, List (Γ k)

/-- Extensionality for `Turing.ReadOnlyTM2.Cfg`. -/
@[ext]
theorem Cfg.ext {αΓ K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : Cfg αΓ Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hil : c₁.inLeft = c₂.inLeft) (hir : c₁.inRight = c₂.inRight)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [Cfg.mk.injEq] at *; exact ⟨hl, hv, hil, hir, funext hs⟩

instance Cfg.inhabited {αΓ K : Type*} {Γ : K → Type*} {Λ σ : Type*} [Inhabited σ] :
    Inhabited (Cfg αΓ Γ Λ σ) :=
  ⟨⟨default, default, [], [], fun _ ↦ []⟩⟩

/-- Total workspace cells occupied across all work stacks (excluding the read-only input). -/
@[expose] def Cfg.workSpace {αΓ K : Type*} [Fintype K] {Γ : K → Type*} {Λ σ : Type*}
    (c : Cfg αΓ Γ Λ σ) : ℕ :=
  ∑ k : K, (c.stk k).length

/-- Definitional unfolding of `Turing.ReadOnlyTM2.Cfg.workSpace`. -/
lemma Cfg.workSpace_def {αΓ K : Type*} [Fintype K] {Γ : K → Type*} {Λ σ : Type*}
    (c : Cfg αΓ Γ Λ σ) : c.workSpace = ∑ k : K, (c.stk k).length := by rfl

/-- Workspace formula on a literal `Cfg.mk`. -/
@[simp, grind =]
lemma Cfg.workSpace_mk {αΓ K : Type*} [Fintype K] {Γ : K → Type*} {Λ σ : Type*}
    (l : Option Λ) (v : σ) (lft rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    (⟨l, v, lft, rgt, S⟩ : Cfg αΓ Γ Λ σ).workSpace = ∑ k : K, (S k).length := by rfl

/-- Execute one statement `Stmt` from register `v`, input split `(lft, rgt)`, and stacks `S`. -/
@[expose] def stepAux {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} :
    Stmt αΓ Γ Λ σ → σ → List αΓ → List αΓ → (∀ k, List (Γ k)) → Cfg αΓ Γ Λ σ
  | .push k f q, v, lft, rgt, S => stepAux q v lft rgt (Function.update S k (f v :: S k))
  | .peek k f q, v, lft, rgt, S => stepAux q (f v (S k).head?) lft rgt S
  | .pop k f q, v, lft, rgt, S =>
    stepAux q (f v (S k).head?) lft rgt (Function.update S k (S k).tail)
  | .readInput f q, v, lft, rgt, S => stepAux q (f v rgt.head?) lft rgt S
  | .atInputStart f q, v, lft, rgt, S => stepAux q (f v lft.isEmpty) lft rgt S
  | .moveInput .left q, v, lft, rgt, S =>
    match lft with
    | [] => stepAux q v [] rgt S
    | x :: xs => stepAux q v xs (x :: rgt) S
  | .moveInput .right q, v, lft, rgt, S =>
    match rgt with
    | [] => stepAux q v lft [] S
    | x :: xs => stepAux q v (x :: lft) xs S
  | .load a q, v, lft, rgt, S => stepAux q (a v) lft rgt S
  | .branch c q₁ q₂, v, lft, rgt, S =>
    if c v then stepAux q₁ v lft rgt S else stepAux q₂ v lft rgt S
  | .goto l, v, lft, rgt, S => ⟨some (l v), v, lft, rgt, S⟩
  | .halt, v, lft, rgt, S => ⟨none, v, lft, rgt, S⟩

/-- Small-step transition function of a read-only-input multi-stack program `M`. -/
@[expose] def step {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (M : Λ → Stmt αΓ Γ Λ σ) : Cfg αΓ Γ Λ σ → Option (Cfg αΓ Γ Λ σ)
  | ⟨none, _, _, _, _⟩ => none
  | ⟨some l, v, lft, rgt, S⟩ => some (stepAux (M l) v lft rgt S)

/-- Definitional unfolding of `Turing.ReadOnlyTM2.step` on a halted configuration. -/
@[simp, grind =]
lemma step_none {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (M : Λ → Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    step M ⟨none, v, lft, rgt, S⟩ = none := by rfl

/-- Definitional unfolding of `Turing.ReadOnlyTM2.step` on an active label `some l`. -/
@[simp, grind =]
lemma step_some {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (M : Λ → Stmt αΓ Γ Λ σ) (l : Λ) (v : σ) (lft rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    step M ⟨some l, v, lft, rgt, S⟩ = some (stepAux (M l) v lft rgt S) := by rfl

@[simp, grind =] lemma stepAux_push {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (f : σ → Γ k) (q : Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (.push k f q) v lft rgt S =
      stepAux q v lft rgt (Function.update S k (f v :: S k)) := by rfl

@[simp, grind =] lemma stepAux_peek {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (.peek k f q) v lft rgt S = stepAux q (f v (S k).head?) lft rgt S := by rfl

@[simp, grind =] lemma stepAux_pop {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (.pop k f q) v lft rgt S =
      stepAux q (f v (S k).head?) lft rgt (Function.update S k (S k).tail) := by rfl

@[simp, grind =] lemma stepAux_readInput {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (f : σ → Option αΓ → σ) (q : Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (.readInput f q) v lft rgt S = stepAux q (f v rgt.head?) lft rgt S := by rfl

@[simp, grind =] lemma stepAux_atInputStart {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (f : σ → Bool → σ) (q : Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (.atInputStart f q) v lft rgt S =
      stepAux q (f v lft.isEmpty) lft rgt S := by rfl

@[simp, grind =] lemma stepAux_moveInput_left_nil {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (q : Stmt αΓ Γ Λ σ) (v : σ) (rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    stepAux (.moveInput .left q) v [] rgt S = stepAux q v [] rgt S := by rfl

@[simp, grind =] lemma stepAux_moveInput_left_cons {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (q : Stmt αΓ Γ Λ σ) (v : σ) (x : αΓ) (xs rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (.moveInput .left q) v (x :: xs) rgt S =
      stepAux q v xs (x :: rgt) S := by rfl

@[simp, grind =] lemma stepAux_moveInput_right_nil {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (q : Stmt αΓ Γ Λ σ) (v : σ) (lft : List αΓ) (S : ∀ k, List (Γ k)) :
    stepAux (.moveInput .right q) v lft [] S = stepAux q v lft [] S := by rfl

@[simp, grind =] lemma stepAux_moveInput_right_cons {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (q : Stmt αΓ Γ Λ σ) (v : σ) (lft : List αΓ) (x : αΓ) (xs : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (.moveInput .right q) v lft (x :: xs) S =
      stepAux q v (x :: lft) xs S := by rfl

@[simp, grind =] lemma stepAux_load {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (a : σ → σ) (q : Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    stepAux (.load a q) v lft rgt S = stepAux q (a v) lft rgt S := by rfl

@[simp, grind =] lemma stepAux_branch {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (c : σ → Bool) (q₁ q₂ : Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (.branch c q₁ q₂) v lft rgt S =
      if c v then stepAux q₁ v lft rgt S else stepAux q₂ v lft rgt S := by rfl

@[simp, grind =] lemma stepAux_goto {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (l : σ → Λ) (v : σ) (lft rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    stepAux (.goto l : Stmt αΓ Γ Λ σ) v lft rgt S = ⟨some (l v), v, lft, rgt, S⟩ := by rfl

@[simp, grind =] lemma stepAux_halt {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (v : σ) (lft rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    stepAux (.halt : Stmt αΓ Γ Λ σ) v lft rgt S = ⟨none, v, lft, rgt, S⟩ := by rfl

/-- Read-only tape invariance: `stepAux` never alters the underlying input word
`lft.reverse ++ rgt`. -/
theorem stepAux_tape_eq {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt αΓ Γ Λ σ) (v : σ) (lft rgt : List αΓ) (S : ∀ k, List (Γ k)) :
    (stepAux s v lft rgt S).inLeft.reverse ++ (stepAux s v lft rgt S).inRight =
      lft.reverse ++ rgt := by
  induction s generalizing v lft rgt S with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | readInput _ _ ih
  | atInputStart _ _ ih | load _ _ ih => exact ih _ lft rgt _
  | moveInput d q ih =>
    cases d
    · cases lft with
      | nil => exact ih v [] rgt S
      | cons x xs =>
        simpa [stepAux, List.reverse_cons, List.append_assoc] using ih v xs (x :: rgt) S
    · cases rgt with
      | nil => exact ih v lft [] S
      | cons x xs =>
        simpa [stepAux, List.reverse_cons, List.append_assoc] using ih v (x :: lft) xs S
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [stepAux]; split_ifs <;> [exact ih₁ v lft rgt S; exact ih₂ v lft rgt S]
  | goto _ | halt => rfl

/-- Executing a single step preserves `inLeft.reverse ++ inRight`. -/
theorem step_tape_eq {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    {M : Λ → Stmt αΓ Γ Λ σ} {c c' : Cfg αΓ Γ Λ σ} (h : step M c = some c') :
    c'.inLeft.reverse ++ c'.inRight = c.inLeft.reverse ++ c.inRight := by
  rcases c with ⟨_ | l, v, lft, rgt, S⟩
  · cases h
  · obtain rfl := Option.some.inj h; exact stepAux_tape_eq (M l) v lft rgt S

private lemma iterate_bind_none {τ : Type*} (f : τ → Option τ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step {τ : Type*} (f : τ → Option τ) (n : ℕ) {c c' : τ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

/-- Compositional bounded-time and bounded-workspace reachability for `ReadOnlyTM2`. -/
def ReachesInTimeSpace {αΓ K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} (M : Λ → Stmt αΓ Γ Λ σ) (c₁ c₂ : Cfg αΓ Γ Λ σ) (t s : ℕ) : Prop :=
  ∃ steps ≤ t, (flip bind (step M))^[steps] (some c₁) = some c₂ ∧
    ∀ j ≤ steps, ∀ c, (flip bind (step M))^[j] (some c₁) = some c → c.workSpace ≤ s

/-- Definitional unfolding of `Turing.ReadOnlyTM2.ReachesInTimeSpace`. -/
lemma reachesInTimeSpace_def {αΓ K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} (M : Λ → Stmt αΓ Γ Λ σ) (c₁ c₂ : Cfg αΓ Γ Λ σ) (t s : ℕ) :
    ReachesInTimeSpace M c₁ c₂ t s =
      (∃ steps ≤ t, (flip bind (step M))^[steps] (some c₁) = some c₂ ∧
        ∀ j ≤ steps, ∀ c, (flip bind (step M))^[j] (some c₁) = some c →
          c.workSpace ≤ s) := by rfl

/-- Zero-step reflexivity for `ReachesInTimeSpace`. -/
theorem ReachesInTimeSpace.refl {αΓ K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} {M : Λ → Stmt αΓ Γ Λ σ} {c : Cfg αΓ Γ Λ σ} {s : ℕ}
    (hc : c.workSpace ≤ s) : ReachesInTimeSpace M c c 0 s :=
  ⟨0, le_rfl, rfl, fun _ hj _ heq ↦ by
    obtain rfl := Nat.eq_zero_of_le_zero hj; obtain rfl := Option.some.inj heq; exact hc⟩

/-- Monotone weakening of time and workspace budgets for `ReachesInTimeSpace`. -/
theorem ReachesInTimeSpace.mono {αΓ K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} {M : Λ → Stmt αΓ Γ Λ σ} {c₁ c₂ : Cfg αΓ Γ Λ σ} {t₁ t₂ s₁ s₂ : ℕ}
    (h : ReachesInTimeSpace M c₁ c₂ t₁ s₁) (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) :
    ReachesInTimeSpace M c₁ c₂ t₂ s₂ :=
  let ⟨k, hk, hev, hsp⟩ := h
  ⟨k, hk.trans ht, hev, fun j hj c hc ↦ (hsp j hj c hc).trans hs⟩

/-- Prepending a single step to `ReachesInTimeSpace`. -/
theorem ReachesInTimeSpace.step {αΓ K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} {M : Λ → Stmt αΓ Γ Λ σ} {c₁ c' c₂ : Cfg αΓ Γ Λ σ} {t s : ℕ}
    (hc₁ : c₁.workSpace ≤ s) (hstep : ReadOnlyTM2.step M c₁ = some c')
    (hrest : ReachesInTimeSpace M c' c₂ t s) :
    ReachesInTimeSpace M c₁ c₂ (t + 1) s := by
  rcases hrest with ⟨k, hk, hev, hsp⟩
  refine ⟨k + 1, Nat.add_le_add_right hk 1,
    by rw [iterate_bind_some_step _ k hstep, hev], fun j hj c hc ↦ ?_⟩
  cases j with
  | zero => obtain rfl := Option.some.inj hc; exact hc₁
  | succ j =>
    rw [iterate_bind_some_step _ j hstep] at hc
    exact hsp j (Nat.le_of_succ_le_succ hj) c hc

/-- Transitive composition of `ReachesInTimeSpace`. -/
theorem ReachesInTimeSpace.trans {αΓ K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} {M : Λ → Stmt αΓ Γ Λ σ} {c₁ c₂ c₃ : Cfg αΓ Γ Λ σ} {t₁ t₂ s₁ s₂ : ℕ}
    (h₁ : ReachesInTimeSpace M c₁ c₂ t₁ s₁) (h₂ : ReachesInTimeSpace M c₂ c₃ t₂ s₂) :
    ReachesInTimeSpace M c₁ c₃ (t₁ + t₂) (max s₁ s₂) := by
  rcases h₁ with ⟨k₁, hk₁, hev₁, hsp₁⟩; rcases h₂ with ⟨k₂, hk₂, hev₂, hsp₂⟩
  refine ⟨k₂ + k₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂], fun j hj c hc ↦ ?_⟩
  by_cases hle : j ≤ k₁
  · exact (hsp₁ j hle c hc).trans (le_max_left s₁ s₂)
  · rw [show j = (j - k₁) + k₁ by omega, Function.iterate_add_apply, hev₁] at hc
    exact (hsp₂ (j - k₁) (by omega) c hc).trans (le_max_right s₁ s₂)

/-- Bounded loop induction for `ReachesInTimeSpace`: if whenever `meas x > 0` the machine moves
from `P x` to `P y` with `meas y < meas x` in at most `tStep` steps and `s` workspace, and at
`meas x = 0` it exits to `cDone` in at most `tBase` steps and `s` workspace, then any initial `x`
reaches `cDone` in at most `meas x * tStep + tBase` steps and `s` workspace. -/
theorem ReachesInTimeSpace.loop {αΓ K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} {M : Λ → Stmt αΓ Γ Λ σ} {β : Type*} (P : β → Cfg αΓ Γ Λ σ)
    (meas : β → ℕ) (cDone : Cfg αΓ Γ Λ σ) (tStep tBase s : ℕ)
    (hbase : ∀ x, meas x = 0 → ReachesInTimeSpace M (P x) cDone tBase s)
    (hstep : ∀ x, 0 < meas x →
      ∃ y, meas y < meas x ∧ ReachesInTimeSpace M (P x) (P y) tStep s) :
    ∀ x, ReachesInTimeSpace M (P x) cDone (meas x * tStep + tBase) s := by
  have hind : ∀ n x, meas x ≤ n → ReachesInTimeSpace M (P x) cDone (n * tStep + tBase) s := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simpa using hbase x (Nat.eq_zero_of_le_zero hx)
    | succ n ih =>
      intro x hx
      rcases Nat.eq_zero_or_pos (meas x) with hz | hpos
      · exact (hbase x hz).mono (Nat.le_add_left _ _) le_rfl
      · rcases hstep x hpos with ⟨y, hy, hxy⟩
        have hy_le : meas y ≤ n := Nat.lt_succ_iff.mp (hy.trans_le hx)
        have hdone : ReachesInTimeSpace M (P x) cDone ((n + 1) * tStep + tBase) s :=
          (hxy.trans (ih y hy_le)).mono (by rw [Nat.succ_mul]; omega) (max_self s).le
        exact hdone
  exact fun x ↦ hind (meas x) x le_rfl

/-- Relabel a `ReadOnlyTM2.Stmt` along `f : Λ₁ → Λ₂`, optionally redirecting `.halt` to
`onHalt`. -/
@[expose] def Stmt.mapLabels {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) : Stmt αΓ Γ Λ₁ σ → Stmt αΓ Γ Λ₂ σ
  | .push k g q => .push k g (q.mapLabels f onHalt)
  | .peek k g q => .peek k g (q.mapLabels f onHalt)
  | .pop k g q => .pop k g (q.mapLabels f onHalt)
  | .readInput g q => .readInput g (q.mapLabels f onHalt)
  | .atInputStart g q => .atInputStart g (q.mapLabels f onHalt)
  | .moveInput d q => .moveInput d (q.mapLabels f onHalt)
  | .load a q => .load a (q.mapLabels f onHalt)
  | .branch c q₁ q₂ => .branch c (q₁.mapLabels f onHalt) (q₂.mapLabels f onHalt)
  | .goto l => .goto (fun v ↦ f (l v))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

@[simp, grind =] lemma Stmt.mapLabels_push {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (k : K) (g : σ → Γ k) (q : Stmt αΓ Γ Λ₁ σ) :
    (Stmt.push k g q).mapLabels f onHalt = .push k g (q.mapLabels f onHalt) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_peek {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (k : K) (g : σ → Option (Γ k) → σ)
    (q : Stmt αΓ Γ Λ₁ σ) :
    (Stmt.peek k g q).mapLabels f onHalt = .peek k g (q.mapLabels f onHalt) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_pop {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (k : K) (g : σ → Option (Γ k) → σ)
    (q : Stmt αΓ Γ Λ₁ σ) :
    (Stmt.pop k g q).mapLabels f onHalt = .pop k g (q.mapLabels f onHalt) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_readInput {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (g : σ → Option αΓ → σ) (q : Stmt αΓ Γ Λ₁ σ) :
    (Stmt.readInput g q).mapLabels f onHalt = .readInput g (q.mapLabels f onHalt) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_atInputStart {αΓ K : Type*} {Γ : K → Type*}
    {Λ₁ Λ₂ σ : Type*} (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (g : σ → Bool → σ)
    (q : Stmt αΓ Γ Λ₁ σ) :
    (Stmt.atInputStart g q).mapLabels f onHalt = .atInputStart g (q.mapLabels f onHalt) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_moveInput {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (d : Dir) (q : Stmt αΓ Γ Λ₁ σ) :
    (Stmt.moveInput d q).mapLabels f onHalt = .moveInput d (q.mapLabels f onHalt) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_load {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (a : σ → σ) (q : Stmt αΓ Γ Λ₁ σ) :
    (Stmt.load a q).mapLabels f onHalt = .load a (q.mapLabels f onHalt) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_branch {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (c : σ → Bool) (q₁ q₂ : Stmt αΓ Γ Λ₁ σ) :
    (Stmt.branch c q₁ q₂).mapLabels f onHalt =
      .branch c (q₁.mapLabels f onHalt) (q₂.mapLabels f onHalt) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_goto {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (l : σ → Λ₁) :
    (Stmt.goto (αΓ := αΓ) (Γ := Γ) l).mapLabels f onHalt = .goto (fun v ↦ f (l v)) := by rfl

@[simp, grind =] lemma Stmt.mapLabels_halt {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) :
    (Stmt.halt : Stmt αΓ Γ Λ₁ σ).mapLabels f onHalt =
      match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt := by rfl

/-- Relabel a `ReadOnlyTM2.Cfg` along `f : Λ₁ → Λ₂`, replacing `none` by `onHalt`. -/
@[expose] def Cfg.mapLabels {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (c : Cfg αΓ Γ Λ₁ σ) : Cfg αΓ Γ Λ₂ σ :=
  { l := match c.l with | some l => some (f l) | none => onHalt
    var := c.var
    inLeft := c.inLeft
    inRight := c.inRight
    stk := c.stk }

@[simp, grind =] lemma Cfg.mapLabels_l_some {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (l : Λ₁) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    ({ l := some l, var := v, inLeft := lft, inRight := rgt, stk := S :
        Cfg αΓ Γ Λ₁ σ }.mapLabels f onHalt).l = some (f l) := by rfl

@[simp, grind =] lemma Cfg.mapLabels_l_none {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    ({ l := none, var := v, inLeft := lft, inRight := rgt, stk := S :
        Cfg αΓ Γ Λ₁ σ }.mapLabels f onHalt).l = onHalt := by rfl

@[simp, grind =] lemma Cfg.mapLabels_var {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (c : Cfg αΓ Γ Λ₁ σ) :
    (c.mapLabels f onHalt).var = c.var := by rfl

@[simp, grind =] lemma Cfg.mapLabels_inLeft {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (c : Cfg αΓ Γ Λ₁ σ) :
    (c.mapLabels f onHalt).inLeft = c.inLeft := by rfl

@[simp, grind =] lemma Cfg.mapLabels_inRight {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (c : Cfg αΓ Γ Λ₁ σ) :
    (c.mapLabels f onHalt).inRight = c.inRight := by rfl

@[simp, grind =] lemma Cfg.mapLabels_stk {αΓ K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (c : Cfg αΓ Γ Λ₁ σ) :
    (c.mapLabels f onHalt).stk = c.stk := by rfl

@[simp, grind =] lemma Cfg.mapLabels_workSpace {αΓ K : Type*} [Fintype K] {Γ : K → Type*}
    {Λ₁ Λ₂ σ : Type*} (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (c : Cfg αΓ Γ Λ₁ σ) :
    (c.mapLabels f onHalt).workSpace = c.workSpace := by rfl

/-- Executing a relabeled statement commutes with `Cfg.mapLabels`. -/
theorem stepAux_mapLabels {αΓ K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (s : Stmt αΓ Γ Λ₁ σ) (v : σ) (lft rgt : List αΓ)
    (S : ∀ k, List (Γ k)) :
    stepAux (s.mapLabels f onHalt) v lft rgt S =
      (stepAux s v lft rgt S).mapLabels f onHalt := by
  induction s generalizing v lft rgt S with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | readInput _ _ ih
  | atInputStart _ _ ih | load _ _ ih => exact ih _ lft rgt _
  | moveInput d q ih =>
    cases d
    · cases lft <;> simp [stepAux_moveInput_left_nil, stepAux_moveInput_left_cons, ih]
    · cases rgt <;> simp [stepAux_moveInput_right_nil, stepAux_moveInput_right_cons, ih]
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [Stmt.mapLabels_branch, stepAux_branch]
    split_ifs <;> [exact ih₁ v lft rgt S; exact ih₂ v lft rgt S]
  | goto _ => rfl
  | halt => cases onHalt <;> rfl

/-- Lifting a bounded reachability derivation along a label embedding `f : Λ₁ → Λ₂`. -/
theorem ReachesInTimeSpace.mapLabels {αΓ K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ₁ Λ₂ σ : Type*} {M₁ : Λ₁ → Stmt αΓ Γ Λ₁ σ} {M₂ : Λ₂ → Stmt αΓ Γ Λ₂ σ}
    (f : Λ₁ → Λ₂) (onHalt : Option Λ₂) (hM : ∀ l, M₂ (f l) = (M₁ l).mapLabels f onHalt)
    {c₁ c₂ : Cfg αΓ Γ Λ₁ σ} {t s : ℕ} (h : ReachesInTimeSpace M₁ c₁ c₂ t s) :
    ReachesInTimeSpace M₂ (c₁.mapLabels f onHalt) (c₂.mapLabels f onHalt) t s := by
  rcases h with ⟨steps, hst, hev, hsp⟩
  have hlift : ∀ k (c₀ c : Cfg αΓ Γ Λ₁ σ),
      (flip bind (ReadOnlyTM2.step M₁))^[k] (some c₀) = some c →
      (flip bind (ReadOnlyTM2.step M₂))^[k] (some (c₀.mapLabels f onHalt)) =
        some (c.mapLabels f onHalt) := by
    intro k
    induction k with
    | zero => intro c₀ c hc; obtain rfl := Option.some.inj hc; rfl
    | succ k ih =>
      intro c₀ c hc
      rcases c₀ with ⟨_ | l, v, lft, rgt, S⟩
      · rw [Function.iterate_succ_apply] at hc
        change (flip bind (ReadOnlyTM2.step M₁))^[k]
          (ReadOnlyTM2.step M₁ ⟨none, v, lft, rgt, S⟩) = some c at hc
        rw [step_none, iterate_bind_none] at hc; cases hc
      · have h1 : ReadOnlyTM2.step M₁ ⟨some l, v, lft, rgt, S⟩ =
            some (stepAux (M₁ l) v lft rgt S) := rfl
        have h2 : ReadOnlyTM2.step M₂ ((⟨some l, v, lft, rgt, S⟩ :
            Cfg αΓ Γ Λ₁ σ).mapLabels f onHalt) =
            some ((stepAux (M₁ l) v lft rgt S).mapLabels f onHalt) := by
          change some (stepAux (M₂ (f l)) v lft rgt S) = _
          rw [hM l, stepAux_mapLabels]
        rw [iterate_bind_some_step _ k h1] at hc
        rw [iterate_bind_some_step _ k h2]
        exact ih _ c hc
  refine ⟨steps, hst, hlift steps c₁ c₂ hev, fun j hj c' hc' ↦ ?_⟩
  rcases hmid : (flip bind (ReadOnlyTM2.step M₁))^[j] (some c₁) with _ | cmid
  · have hnone : (flip bind (ReadOnlyTM2.step M₁))^[steps] (some c₁) = none := by
      rw [show steps = (steps - j) + j by omega, Function.iterate_add_apply, hmid,
        iterate_bind_none]
    rw [hev] at hnone; cases hnone
  · rw [hlift j c₁ cmid hmid] at hc'
    obtain rfl := Option.some.inj hc'
    simpa [Cfg.mapLabels_workSpace] using hsp j hj cmid hmid

end ReadOnlyTM2

/-- Bundled finite-state, finite-alphabet read-only-input multi-stack Turing machine deciding
Boolean properties. Every work stack `k : K` has a finite alphabet `Γ k`. -/
structure ReadOnlyFinTM2 : Type 1 where
  /-- Read-only input alphabet. -/
  αΓ : Type
  /-- Finiteness of the read-only input alphabet. -/
  [αΓFin : Fintype αΓ]
  /-- Index type of work stacks. -/
  {K : Type}
  /-- Decidable equality on work-stack indices. -/
  [kDecidableEq : DecidableEq K]
  /-- Finiteness of work-stack indices. -/
  [kFin : Fintype K]
  /-- Alphabet of each work stack `k`. -/
  Γ : K → Type
  /-- Finiteness of each work-stack alphabet `Γ k`. -/
  [ΓFin : ∀ k, Fintype (Γ k)]
  /-- Finite set of control labels. -/
  Λ : Type
  /-- Entry control label. -/
  main : Λ
  /-- Finiteness of control labels. -/
  [ΛFin : Fintype Λ]
  /-- Finite internal register state. -/
  σ : Type
  /-- Initial internal state. -/
  initialState : σ
  /-- Acceptance predicate on the internal state upon halting. -/
  accept : σ → Bool
  /-- Finiteness of the internal register state. -/
  [σFin : Fintype σ]
  /-- Program mapping each label to a `ReadOnlyTM2.Stmt`. -/
  m : Λ → ReadOnlyTM2.Stmt αΓ Γ Λ σ

namespace ReadOnlyFinTM2

instance fintypeαΓ (tm : ReadOnlyFinTM2) : Fintype tm.αΓ := tm.αΓFin

instance decidableEqK (tm : ReadOnlyFinTM2) : DecidableEq tm.K := tm.kDecidableEq

instance fintypeK (tm : ReadOnlyFinTM2) : Fintype tm.K := tm.kFin

instance fintypeΓ (tm : ReadOnlyFinTM2) (k : tm.K) : Fintype (tm.Γ k) := tm.ΓFin k

instance fintypeΛ (tm : ReadOnlyFinTM2) : Fintype tm.Λ := tm.ΛFin

instance fintypeσ (tm : ReadOnlyFinTM2) : Fintype tm.σ := tm.σFin

instance inhabitedσ (tm : ReadOnlyFinTM2) : Inhabited tm.σ := ⟨tm.initialState⟩

/-- Initial configuration of `tm : ReadOnlyFinTM2` on input word `L : List tm.αΓ`: the input head
starts at the first symbol of `L` with empty `inLeft` and empty work stacks. -/
@[expose] def initList (tm : ReadOnlyFinTM2) (L : List tm.αΓ) :
    ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ :=
  ⟨some tm.main, tm.initialState, [], L, fun _ ↦ []⟩

/-- Definitional unfolding of `Turing.ReadOnlyFinTM2.initList`. -/
lemma initList_def (tm : ReadOnlyFinTM2) (L : List tm.αΓ) :
    initList tm L = ⟨some tm.main, tm.initialState, [], L, fun _ ↦ []⟩ := by rfl

@[simp, grind =] lemma initList_l (tm : ReadOnlyFinTM2) (L : List tm.αΓ) :
    (initList tm L).l = some tm.main := by rfl

@[simp, grind =] lemma initList_var (tm : ReadOnlyFinTM2) (L : List tm.αΓ) :
    (initList tm L).var = tm.initialState := by rfl

@[simp, grind =] lemma initList_inLeft (tm : ReadOnlyFinTM2) (L : List tm.αΓ) :
    (initList tm L).inLeft = [] := by rfl

@[simp, grind =] lemma initList_inRight (tm : ReadOnlyFinTM2) (L : List tm.αΓ) :
    (initList tm L).inRight = L := by rfl

@[simp, grind =] lemma initList_stk (tm : ReadOnlyFinTM2) (L : List tm.αΓ) (k : tm.K) :
    (initList tm L).stk k = [] := by rfl

end ReadOnlyFinTM2

/-- Workspace-bounded halting evaluation for `ReadOnlyFinTM2`: starting from `L`, `tm` halts
with decision `b = tm.accept c.var` while keeping `workSpace ≤ S` at every step. -/
def ReadOnlyTM2OutputsInSpace (tm : ReadOnlyFinTM2) (L : List tm.αΓ) (b : Bool) (S : ℕ) : Prop :=
  ∃ (steps : ℕ) (c : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ),
    (flip bind (ReadOnlyTM2.step tm.m))^[steps] (some (tm.initList L)) = some c ∧
      c.l = none ∧ tm.accept c.var = b ∧
      ∀ j ≤ steps, ∀ c',
        (flip bind (ReadOnlyTM2.step tm.m))^[j] (some (tm.initList L)) = some c' →
          c'.workSpace ≤ S

/-- Definitional unfolding of `Turing.ReadOnlyTM2OutputsInSpace`. -/
lemma readOnlyTM2OutputsInSpace_def (tm : ReadOnlyFinTM2) (L : List tm.αΓ) (b : Bool) (S : ℕ) :
    ReadOnlyTM2OutputsInSpace tm L b S =
      (∃ (steps : ℕ) (c : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ),
        (flip bind (ReadOnlyTM2.step tm.m))^[steps] (some (tm.initList L)) = some c ∧
          c.l = none ∧ tm.accept c.var = b ∧
          ∀ j ≤ steps, ∀ c',
            (flip bind (ReadOnlyTM2.step tm.m))^[j] (some (tm.initList L)) = some c' →
              c'.workSpace ≤ S) := by rfl

/-- Joint time- and workspace-bounded halting evaluation for `ReadOnlyFinTM2`. -/
def ReadOnlyTM2OutputsInTimeSpace (tm : ReadOnlyFinTM2) (L : List tm.αΓ) (b : Bool)
    (T S : ℕ) : Prop :=
  ∃ (steps : ℕ) (c : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ),
    steps ≤ T ∧
      (flip bind (ReadOnlyTM2.step tm.m))^[steps] (some (tm.initList L)) = some c ∧
      c.l = none ∧ tm.accept c.var = b ∧
      ∀ j ≤ steps, ∀ c',
        (flip bind (ReadOnlyTM2.step tm.m))^[j] (some (tm.initList L)) = some c' →
          c'.workSpace ≤ S

/-- Definitional unfolding of `Turing.ReadOnlyTM2OutputsInTimeSpace`. -/
lemma readOnlyTM2OutputsInTimeSpace_def (tm : ReadOnlyFinTM2) (L : List tm.αΓ) (b : Bool)
    (T S : ℕ) :
    ReadOnlyTM2OutputsInTimeSpace tm L b T S =
      (∃ (steps : ℕ) (c : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ),
        steps ≤ T ∧
          (flip bind (ReadOnlyTM2.step tm.m))^[steps] (some (tm.initList L)) = some c ∧
          c.l = none ∧ tm.accept c.var = b ∧
          ∀ j ≤ steps, ∀ c',
            (flip bind (ReadOnlyTM2.step tm.m))^[j] (some (tm.initList L)) = some c' →
              c'.workSpace ≤ S) := by rfl

/-- Forgetting the time bound from `ReadOnlyTM2OutputsInTimeSpace`. -/
theorem ReadOnlyTM2OutputsInTimeSpace.to_outputsInSpace {tm : ReadOnlyFinTM2} {L : List tm.αΓ}
    {b : Bool} {T S : ℕ} (h : ReadOnlyTM2OutputsInTimeSpace tm L b T S) :
    ReadOnlyTM2OutputsInSpace tm L b S :=
  let ⟨steps, c, _, hev, hl, hacc, hsp⟩ := h; ⟨steps, c, hev, hl, hacc, hsp⟩

/-- Monotone weakening for `ReadOnlyTM2OutputsInSpace`. -/
theorem ReadOnlyTM2OutputsInSpace.mono {tm : ReadOnlyFinTM2} {L : List tm.αΓ} {b : Bool}
    {S₁ S₂ : ℕ} (h : ReadOnlyTM2OutputsInSpace tm L b S₁) (hS : S₁ ≤ S₂) :
    ReadOnlyTM2OutputsInSpace tm L b S₂ :=
  let ⟨steps, c, hev, hl, hacc, hsp⟩ := h
  ⟨steps, c, hev, hl, hacc, fun j hj c' hc' ↦ (hsp j hj c' hc').trans hS⟩

/-- Monotone weakening for `ReadOnlyTM2OutputsInTimeSpace`. -/
theorem ReadOnlyTM2OutputsInTimeSpace.mono {tm : ReadOnlyFinTM2} {L : List tm.αΓ} {b : Bool}
    {T₁ T₂ S₁ S₂ : ℕ} (h : ReadOnlyTM2OutputsInTimeSpace tm L b T₁ S₁) (hT : T₁ ≤ T₂)
    (hS : S₁ ≤ S₂) : ReadOnlyTM2OutputsInTimeSpace tm L b T₂ S₂ :=
  let ⟨steps, c, hst, hev, hl, hacc, hsp⟩ := h
  ⟨steps, c, hst.trans hT, hev, hl, hacc, fun j hj c' hc' ↦ (hsp j hj c' hc').trans hS⟩

/-- Converting a `ReadOnlyTM2.ReachesInTimeSpace` derivation reaching a halted state `c` into
`ReadOnlyTM2OutputsInTimeSpace`. -/
theorem ReadOnlyTM2.ReachesInTimeSpace.of_halts {tm : ReadOnlyFinTM2} {L : List tm.αΓ}
    {c : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ} {b : Bool} {t s : ℕ}
    (h : ReadOnlyTM2.ReachesInTimeSpace tm.m (tm.initList L) c t s)
    (hl : c.l = none) (hacc : tm.accept c.var = b) :
    ReadOnlyTM2OutputsInTimeSpace tm L b t s :=
  let ⟨steps, hst, hev, hsp⟩ := h; ⟨steps, c, hst, hev, hl, hacc, hsp⟩

end Turing
