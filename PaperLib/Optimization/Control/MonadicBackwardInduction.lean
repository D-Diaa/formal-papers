/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.List.Monad
public import Mathlib.Data.Nat.Basic

/-!
# Finite-Horizon Monadic Sequential Decision Problems and Backward Induction

This module formalizes the Botta–Jansson–Ionescu (2017) framework for finite-horizon monadic
sequential decision problems (SDPs), Bellman's principle of optimality, and the correctness of
generic backward induction with respect to the recursive value function `Dynamics.val`, proved
unconditionally under standard Lean axioms (`propext`, `Quot.sound`):

1. **Monadic decision problems, policies, and value functions**: time-indexed state spaces
   `State t`, state-dependent control spaces `Control t x`, monadic transitions
   `next : (t : ℕ) → (x : State t) → Control t x → M (State (t + 1))`, preorder-valued rewards
   with combining operation `add` and measure `meas : M Val → Val`
   (`Dynamics.MonadicDecisionProblem`), decision policies `Dynamics.Policy`, finite-horizon policy
   sequences `Dynamics.PolicySeq`, backward-recursive value `Dynamics.val`, and one-step control
   value `Dynamics.cval`.
2. **Optimality, Bellman's principle, and backward induction**: value optimality
   `Dynamics.OptPolicySeq`, optimal one-step extensions `Dynamics.OptExt`, monotonicity
   specifications `Dynamics.IsAddMonotone` and `Dynamics.IsMeasMonotone`, one-step selection
   specifications `Dynamics.IsOptExt`, `Dynamics.IsCValMax`, `Dynamics.IsCValArgmax`, backward
   induction `Dynamics.backwardInduction`, empty-horizon optimality `Dynamics.nil_optPolicySeq`,
   Bellman's principle `Dynamics.bellman_optPolicySeq`, correctness of backward induction
   `Dynamics.backwardInduction_optPolicySeq`, and argmax reduction
   `Dynamics.isOptExt_of_isCValArgmax`.
3. **Constructive finite linear search and branching witness**: finite argmax search
   `Dynamics.listArgmax` and `Dynamics.finiteOptExt` over any decidable total preorder (without
   requiring antisymmetry), verified in `Dynamics.isOptExt_finiteOptExt`, together with the
   concrete branching non-vacuity witness `Dynamics.natMaxListProblem`.

## Main definitions

- `Dynamics.MonadicDecisionProblem`, `Dynamics.instPreorderVal`, `Dynamics.Policy`,
  `Dynamics.PolicySeq`, `Dynamics.val`, `Dynamics.cval`.
- `Dynamics.OptPolicySeq`, `Dynamics.OptExt`, `Dynamics.backwardInduction`,
  `Dynamics.IsAddMonotone`, `Dynamics.IsMeasMonotone`, `Dynamics.IsOptExt`,
  `Dynamics.IsCValMax`, `Dynamics.IsCValArgmax`.
- `Dynamics.listArgmax`, `Dynamics.finiteOptExt`.
- `Dynamics.natMaxListProblem`, `Dynamics.natMaxListEnumY`, `Dynamics.natMaxListOptExt`.

## Main results

- `Dynamics.val_nil`, `Dynamics.val_cons`, `Dynamics.cval_def`, `Dynamics.val_cons_eq_cval`.
- `Dynamics.optPolicySeq_def`, `Dynamics.optPolicySeq_iff`, `Dynamics.optExt_def`,
  `Dynamics.optExt_iff`, `Dynamics.backwardInduction_zero`, `Dynamics.backwardInduction_succ`,
  `Dynamics.isAddMonotone_iff`, `Dynamics.isMeasMonotone_iff`, `Dynamics.isOptExt_iff`,
  `Dynamics.isCValMax_iff`, `Dynamics.isCValArgmax_iff`.
- `Dynamics.nil_optPolicySeq`, `Dynamics.bellman_optPolicySeq`,
  `Dynamics.backwardInduction_optPolicySeq`, `Dynamics.isOptExt_of_isCValArgmax`.
- `Dynamics.listArgmax_mem`, `Dynamics.le_listArgmax`, `Dynamics.isOptExt_finiteOptExt`.
- `Dynamics.natMaxListProblem_isAddMonotone`, `Dynamics.natMaxListProblem_isMeasMonotone`,
  `Dynamics.natMaxListEnumY_ne_nil`, `Dynamics.mem_natMaxListEnumY`,
  `Dynamics.natMaxListProblem_isOptExt`, `Dynamics.natMaxListProblem_optPolicySeq`,
  `Dynamics.natMaxListProblem_horizon2_witness`.

## References

- N. Botta, P. Jansson, and C. Ionescu, *Sequential decision problems, dependent types and generic
  solutions*, Log. Methods Comput. Sci. **13** (2017), no. 1, Paper 7,
  doi:10.23638/LMCS-13(1:7)2017.
- D. Blackwell, *Discounted dynamic programming*, Ann. Math. Statist. **36** (1965), 226–235,
  doi:10.1214/aoms/1177700285.
- E. V. Denardo, *Contraction mappings in the theory underlying dynamic programming*,
  SIAM Rev. **9** (1967), 165–177, doi:10.1137/1009030.
- R. E. Bellman and S. E. Dreyfus, *Applied Dynamic Programming*, Princeton University Press, 1962,
  doi:10.1515/9781400874651, ISBN 9781400874651.
- O. Hernández-Lerma and J. B. Lasserre, *Discrete-Time Markov Control Processes*, Springer, 1996,
  doi:10.1007/978-1-4612-0729-0, ISBN 9781461268840.
-/

public section

namespace Dynamics

universe u v

/-! ### 1. Monadic sequential decision problems, policies, and value functions -/

section ProblemDefinitions

/-- A finite-horizon monadic sequential decision problem with time-indexed state spaces `State t`,
state-dependent control spaces `Control t x`, monadic transitions `next`, preorder-valued rewards
`Val`, reward aggregator `add`, and monadic valuation `meas`. -/
structure MonadicDecisionProblem (M : Type u → Type v) [Monad M] where
  /-- State space at decision epoch `t`. -/
  State : ℕ → Type u
  /-- Control (action) space at epoch `t` and state `x`. -/
  Control : (t : ℕ) → State t → Type u
  /-- Monadic state transition kernel from epoch `t` to `t + 1`. -/
  next : (t : ℕ) → (x : State t) → Control t x → M (State (t + 1))
  /-- Reward value type. -/
  Val : Type u
  /-- Preorder structure comparing reward values. -/
  preorder : Preorder Val
  /-- Zero reward for zero-step horizons. -/
  zero : Val
  /-- Reward combination operation (step reward first, tail reward second). -/
  add : Val → Val → Val
  /-- Single-step reward function depending on epoch, state, control, and next state. -/
  reward : (t : ℕ) → (x : State t) → Control t x → State (t + 1) → Val
  /-- Valuation functional reducing a monadic computation of rewards to a single value. -/
  meas : M Val → Val

/-- Canonical `Preorder` instance on `P.Val` induced by `P.preorder`. -/
instance instPreorderVal {M : Type u → Type v} [Monad M] (P : MonadicDecisionProblem M) :
    Preorder P.Val :=
  P.preorder

variable {M : Type u → Type v} [Monad M]

/-- A decision policy at epoch `t`, selecting a control for each state in `P.State t`. -/
@[expose] def Policy (P : MonadicDecisionProblem M) (t : ℕ) : Type u :=
  (x : P.State t) → P.Control t x

/-- A finite-horizon policy sequence `PolicySeq P t n` starting at epoch `t` for `n` steps. -/
inductive PolicySeq (P : MonadicDecisionProblem M) : ℕ → ℕ → Type u
  | nil {t : ℕ} : PolicySeq P t 0
  | cons {t n : ℕ} : Policy P t → PolicySeq P (t + 1) n → PolicySeq P t (n + 1)

/-- Backward-recursive Bellman value function of a policy sequence `ps` starting from state `x`. -/
@[expose] def val (P : MonadicDecisionProblem M) :
    {t n : ℕ} → PolicySeq P t n → P.State t → P.Val
  | _, _, .nil, _ => P.zero
  | t, _, .cons p ps, x =>
      P.meas ((fun x' ↦ P.add (P.reward t x (p x) x') (val P ps x')) <$> P.next t x (p x))

/-- Value of the empty policy sequence `PolicySeq.nil`. -/
@[simp]
theorem val_nil (P : MonadicDecisionProblem M) {t : ℕ} (x : P.State t) :
    val P (.nil : PolicySeq P t 0) x = P.zero := rfl

/-- Value of a prepended policy sequence `PolicySeq.cons p ps`. -/
@[simp]
theorem val_cons (P : MonadicDecisionProblem M) {t n : ℕ}
    (p : Policy P t) (ps : PolicySeq P (t + 1) n) (x : P.State t) :
    val P (.cons p ps) x =
      P.meas ((fun x' ↦ P.add (P.reward t x (p x) x') (val P ps x')) <$> P.next t x (p x)) :=
  rfl

/-- One-step state-control value `cval P ps x y` obtained by taking control `y` at state `x`
and continuing with policy sequence `ps`. -/
@[expose] def cval (P : MonadicDecisionProblem M) {t n : ℕ}
    (ps : PolicySeq P (t + 1) n) (x : P.State t) (y : P.Control t x) : P.Val :=
  P.meas ((fun x' ↦ P.add (P.reward t x y x') (val P ps x')) <$> P.next t x y)

/-- Definitional unfolding lemma for `Dynamics.cval`. -/
theorem cval_def (P : MonadicDecisionProblem M) {t n : ℕ}
    (ps : PolicySeq P (t + 1) n) (x : P.State t) (y : P.Control t x) :
    cval P ps x y =
      P.meas ((fun x' ↦ P.add (P.reward t x y x') (val P ps x')) <$> P.next t x y) := rfl

/-- `val P (.cons p ps) x` agrees definitionally with `cval P ps x (p x)`. -/
theorem val_cons_eq_cval (P : MonadicDecisionProblem M) {t n : ℕ}
    (p : Policy P t) (ps : PolicySeq P (t + 1) n) (x : P.State t) :
    val P (.cons p ps) x = cval P ps x (p x) := rfl

end ProblemDefinitions

/-! ### 2. Optimality, monotonicity specifications, and backward induction -/

section OptimalityAndBackwardInduction

variable {M : Type u → Type v} [Monad M]

/-- Optimality of a policy sequence `ps` with respect to the recursive value function `val`. -/
@[expose] def OptPolicySeq (P : MonadicDecisionProblem M) {t n : ℕ} (ps : PolicySeq P t n) : Prop :=
  ∀ (x : P.State t) (ps' : PolicySeq P t n), val P ps' x ≤ val P ps x

/-- Definitional unfolding lemma for `Dynamics.OptPolicySeq`. -/
theorem optPolicySeq_def (P : MonadicDecisionProblem M) {t n : ℕ} (ps : PolicySeq P t n) :
    OptPolicySeq P ps =
      (∀ (x : P.State t) (ps' : PolicySeq P t n), val P ps' x ≤ val P ps x) := rfl

/-- Characterization of `Dynamics.OptPolicySeq`. -/
theorem optPolicySeq_iff (P : MonadicDecisionProblem M) {t n : ℕ} (ps : PolicySeq P t n) :
    OptPolicySeq P ps ↔
      ∀ (x : P.State t) (ps' : PolicySeq P t n), val P ps' x ≤ val P ps x := Iff.rfl

/-- Predicate stating that policy `p` is an optimal one-step extension of `ps`. -/
@[expose] def OptExt (P : MonadicDecisionProblem M) {t n : ℕ}
    (ps : PolicySeq P (t + 1) n) (p : Policy P t) : Prop :=
  ∀ (x : P.State t) (y : P.Control t x), cval P ps x y ≤ cval P ps x (p x)

/-- Definitional unfolding lemma for `Dynamics.OptExt`. -/
theorem optExt_def (P : MonadicDecisionProblem M) {t n : ℕ}
    (ps : PolicySeq P (t + 1) n) (p : Policy P t) :
    OptExt P ps p =
      (∀ (x : P.State t) (y : P.Control t x), cval P ps x y ≤ cval P ps x (p x)) := rfl

/-- Characterization of `Dynamics.OptExt`. -/
theorem optExt_iff (P : MonadicDecisionProblem M) {t n : ℕ}
    (ps : PolicySeq P (t + 1) n) (p : Policy P t) :
    OptExt P ps p ↔
      ∀ (x : P.State t) (y : P.Control t x), cval P ps x y ≤ cval P ps x (p x) := Iff.rfl

/-- Generic finite-horizon monadic backward induction given a one-step extension operator
`optExt`. -/
@[expose] def backwardInduction (P : MonadicDecisionProblem M)
    (optExt : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t) :
    (t n : ℕ) → PolicySeq P t n
  | _, 0 => .nil
  | t, n + 1 =>
      let ps := backwardInduction P optExt (t + 1) n
      .cons (optExt ps) ps

/-- Backward induction at horizon `0` returns `PolicySeq.nil`. -/
@[simp]
theorem backwardInduction_zero (P : MonadicDecisionProblem M)
    (optExt : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t) (t : ℕ) :
    backwardInduction P optExt t 0 = .nil := rfl

/-- Backward induction at horizon `n + 1` prepends `optExt` to the tail solution. -/
@[simp]
theorem backwardInduction_succ (P : MonadicDecisionProblem M)
    (optExt : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t) (t n : ℕ) :
    backwardInduction P optExt t (n + 1) =
      .cons (optExt (backwardInduction P optExt (t + 1) n))
        (backwardInduction P optExt (t + 1) n) := rfl

/-- Monotonicity of `P.add` in both arguments with respect to `P.preorder`. -/
@[expose] def IsAddMonotone (P : MonadicDecisionProblem M) : Prop :=
  ∀ {v₁ v₂ v₃ v₄ : P.Val}, v₁ ≤ v₂ → v₃ ≤ v₄ → P.add v₁ v₃ ≤ P.add v₂ v₄

/-- Characterization of `Dynamics.IsAddMonotone`. -/
theorem isAddMonotone_iff (P : MonadicDecisionProblem M) :
    IsAddMonotone P ↔
      ∀ {v₁ v₂ v₃ v₄ : P.Val}, v₁ ≤ v₂ → v₃ ≤ v₄ → P.add v₁ v₃ ≤ P.add v₂ v₄ := Iff.rfl

/-- Pointwise monotonicity of `P.meas` with respect to `Functor.map`. -/
@[expose] def IsMeasMonotone (P : MonadicDecisionProblem M) : Prop :=
  ∀ {A : Type u} (f g : A → P.Val), (∀ a, f a ≤ g a) →
    ∀ ma : M A, P.meas (f <$> ma) ≤ P.meas (g <$> ma)

/-- Characterization of `Dynamics.IsMeasMonotone`. -/
theorem isMeasMonotone_iff (P : MonadicDecisionProblem M) :
    IsMeasMonotone P ↔
      ∀ {A : Type u} (f g : A → P.Val), (∀ a, f a ≤ g a) →
        ∀ ma : M A, P.meas (f <$> ma) ≤ P.meas (g <$> ma) := Iff.rfl

/-- Specification that `optExt` always selects an optimal one-step extension. -/
@[expose] def IsOptExt (P : MonadicDecisionProblem M)
    (optExt : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t) : Prop :=
  ∀ {t n : ℕ} (ps : PolicySeq P (t + 1) n), OptExt P ps (optExt ps)

/-- Characterization of `Dynamics.IsOptExt`. -/
theorem isOptExt_iff (P : MonadicDecisionProblem M)
    (optExt : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t) :
    IsOptExt P optExt ↔
      ∀ {t n : ℕ} (ps : PolicySeq P (t + 1) n), OptExt P ps (optExt ps) := Iff.rfl

/-- Specification that `cvalmax ps x` upper-bounds `cval P ps x y` for all controls `y`. -/
@[expose] def IsCValMax (P : MonadicDecisionProblem M)
    (cvalmax : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → P.State t → P.Val) : Prop :=
  ∀ {t n : ℕ} (ps : PolicySeq P (t + 1) n) (x : P.State t) (y : P.Control t x),
    cval P ps x y ≤ cvalmax ps x

/-- Characterization of `Dynamics.IsCValMax`. -/
theorem isCValMax_iff (P : MonadicDecisionProblem M)
    (cvalmax : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → P.State t → P.Val) :
    IsCValMax P cvalmax ↔
      ∀ {t n : ℕ} (ps : PolicySeq P (t + 1) n) (x : P.State t) (y : P.Control t x),
        cval P ps x y ≤ cvalmax ps x := Iff.rfl

/-- Specification that `cvalargmax ps x` attains `cvalmax ps x`. -/
@[expose] def IsCValArgmax (P : MonadicDecisionProblem M)
    (cvalmax : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → P.State t → P.Val)
    (cvalargmax : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t) : Prop :=
  ∀ {t n : ℕ} (ps : PolicySeq P (t + 1) n) (x : P.State t),
    cval P ps x (cvalargmax ps x) = cvalmax ps x

/-- Characterization of `Dynamics.IsCValArgmax`. -/
theorem isCValArgmax_iff (P : MonadicDecisionProblem M)
    (cvalmax : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → P.State t → P.Val)
    (cvalargmax : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t) :
    IsCValArgmax P cvalmax cvalargmax ↔
      ∀ {t n : ℕ} (ps : PolicySeq P (t + 1) n) (x : P.State t),
        cval P ps x (cvalargmax ps x) = cvalmax ps x := Iff.rfl

/-- The empty policy sequence `PolicySeq.nil` is optimal for horizon `0`. -/
theorem nil_optPolicySeq (P : MonadicDecisionProblem M) (t : ℕ) :
    OptPolicySeq P (.nil : PolicySeq P t 0) := by
  intro x ps'
  cases ps'
  exact le_rfl

/-- Bellman's principle of optimality: if `ps` is optimal for horizon `n` from epoch `t + 1` and
`p` is an optimal one-step extension of `ps`, then `PolicySeq.cons p ps` is optimal for horizon
`n + 1` from epoch `t`. -/
theorem bellman_optPolicySeq (P : MonadicDecisionProblem M)
    (hadd : IsAddMonotone P) (hmeas : IsMeasMonotone P)
    {t n : ℕ} (ps : PolicySeq P (t + 1) n) (hps : OptPolicySeq P ps)
    (p : Policy P t) (hp : OptExt P ps p) :
    OptPolicySeq P (PolicySeq.cons p ps) := by
  intro x ps'
  cases ps' with
  | cons p' ps'' =>
      have h1 : val P (PolicySeq.cons p' ps'') x ≤ cval P ps x (p' x) := by
        rw [val_cons, cval_def]
        apply hmeas
        intro x'
        exact hadd le_rfl (hps x' ps'')
      exact le_trans h1 (hp x (p' x))

/-- Backward induction produces an optimal policy sequence for every initial epoch `t` and
horizon `n`. -/
theorem backwardInduction_optPolicySeq (P : MonadicDecisionProblem M)
    (hadd : IsAddMonotone P) (hmeas : IsMeasMonotone P)
    (optExt : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t)
    (hopt : IsOptExt P optExt) (t n : ℕ) :
    OptPolicySeq P (backwardInduction P optExt t n) := by
  induction n generalizing t with
  | zero =>
      rw [backwardInduction_zero]
      exact nil_optPolicySeq P t
  | succ n ih =>
      rw [backwardInduction_succ]
      exact bellman_optPolicySeq P hadd hmeas _ (ih (t + 1)) _ (hopt _)

/-- Any pair `(cvalmax, cvalargmax)` satisfying `IsCValMax` and `IsCValArgmax` yields an
optimal extension operator `IsOptExt`. -/
theorem isOptExt_of_isCValArgmax (P : MonadicDecisionProblem M)
    (cvalmax : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → P.State t → P.Val)
    (cvalargmax : ∀ {t n : ℕ}, PolicySeq P (t + 1) n → Policy P t)
    (hmax : IsCValMax P cvalmax)
    (hargmax : IsCValArgmax P cvalmax cvalargmax) :
    IsOptExt P cvalargmax := by
  intro t n ps x y
  rw [hargmax ps x]
  exact hmax ps x y

end OptimalityAndBackwardInduction

/-! ### 3. Constructive finite linear search over decidable total preorders -/

section FiniteSearch

/-- Constructive linear search maximizing `f : α → β` over a non-empty list `xs : List α`
with respect to a decidable preorder on `β`. -/
@[expose] def listArgmax {α β : Type*} [Preorder β] [DecidableRel (α := β) (· ≤ ·)] (f : α → β) :
    (xs : List α) → xs ≠ [] → α
  | [], h => absurd rfl h
  | [x], _ => x
  | x :: y :: rest, _ =>
      let best := listArgmax f (y :: rest) (List.cons_ne_nil y rest)
      if f x ≤ f best then best else x

/-- The element returned by `Dynamics.listArgmax` belongs to the input list `xs`. -/
theorem listArgmax_mem {α β : Type*} [Preorder β] [DecidableRel (α := β) (· ≤ ·)] (f : α → β) :
    ∀ (xs : List α) (h : xs ≠ []), listArgmax f xs h ∈ xs
  | [], h => absurd rfl h
  | [x], _ => List.mem_singleton_self x
  | x :: y :: rest, _ => by
      dsimp only [listArgmax]
      split_ifs
      · exact List.mem_cons_of_mem x (listArgmax_mem f (y :: rest) (List.cons_ne_nil y rest))
      · exact List.mem_cons_self

/-- Every element `a ∈ xs` has value `f a ≤ f (listArgmax f xs h)` whenever `(· ≤ ·)` is a
total preorder on `β`. -/
theorem le_listArgmax {α β : Type*} [Preorder β] [DecidableRel (α := β) (· ≤ ·)]
    (htotal : ∀ b₁ b₂ : β, b₁ ≤ b₂ ∨ b₂ ≤ b₁) (f : α → β) :
    ∀ (xs : List α) (h : xs ≠ []) (a : α), a ∈ xs → f a ≤ f (listArgmax f xs h)
  | [], h, _, _ => absurd rfl h
  | [x], _, a, ha => by
      rw [List.mem_singleton] at ha
      subst ha
      exact le_rfl
  | x :: y :: rest, _, a, ha => by
      dsimp only [listArgmax]
      have ih := le_listArgmax htotal f (y :: rest) (List.cons_ne_nil y rest)
      split_ifs with hle
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact hle
        · exact ih a ha'
      · have hgt : f (listArgmax f (y :: rest) (List.cons_ne_nil y rest)) ≤ f x :=
          (htotal (f x) _).resolve_left hle
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_rfl
        · exact le_trans (ih a ha') hgt

/-- Constructive one-step optimal extension operator via linear search over finite non-empty
control enumerations `enumY` for any decidable preorder on `P.Val`. -/
@[expose] def finiteOptExt {M : Type u → Type v} [Monad M] (P : MonadicDecisionProblem M)
    [DecidableRel (α := P.Val) (· ≤ ·)]
    (enumY : ∀ t (x : P.State t), List (P.Control t x))
    (hne : ∀ t (x : P.State t), enumY t x ≠ [])
    {t n : ℕ} (ps : PolicySeq P (t + 1) n) : Policy P t :=
  fun x ↦ listArgmax (fun y ↦ cval P ps x y) (enumY t x) (hne t x)

/-- Correctness of `Dynamics.finiteOptExt` whenever `enumY t x` enumerates all controls in
`P.Control t x` and `P.preorder` is a total preorder. -/
theorem isOptExt_finiteOptExt {M : Type u → Type v} [Monad M] (P : MonadicDecisionProblem M)
    [DecidableRel (α := P.Val) (· ≤ ·)]
    (htotal : ∀ a b : P.Val, a ≤ b ∨ b ≤ a)
    (enumY : ∀ t (x : P.State t), List (P.Control t x))
    (hne : ∀ t (x : P.State t), enumY t x ≠ [])
    (henum : ∀ t (x : P.State t) (y : P.Control t x), y ∈ enumY t x) :
    IsOptExt P (finiteOptExt P enumY hne) :=
  fun ps x y ↦
    le_listArgmax htotal (fun y' ↦ cval P ps x y') (enumY _ x) (hne _ x) y (henum _ x y)

end FiniteSearch

/-! ### 4. Concrete non-vacuity witness on `List` with `max` valuation -/

section ConcreteWitness

/-- Concrete branching sequential decision problem on `M = List`, `State _ = Fin 3`,
`Control _ _ = Fin 2`, `Val = ℕ`, `add = (+)`, and `meas = List.foldr max 0`. -/
@[expose, reducible]
def natMaxListProblem : MonadicDecisionProblem List where
  State := fun _ ↦ Fin 3
  Control := fun _ _ ↦ Fin 2
  next := fun _ x y ↦
    if y = 0 then
      [x, ⟨(x.val + 1) % 3, Nat.mod_lt _ (by decide)⟩]
    else
      [⟨(x.val + 2) % 3, Nat.mod_lt _ (by decide)⟩]
  Val := ℕ
  preorder := inferInstance
  zero := 0
  add := (· + ·)
  reward := fun _ x y x' ↦ x.val + y.val + 2 * x'.val + 1
  meas := List.foldr max 0

/-- `natMaxListProblem` satisfies `IsAddMonotone`. -/
theorem natMaxListProblem_isAddMonotone : IsAddMonotone natMaxListProblem :=
  fun h₁ h₂ ↦ Nat.add_le_add h₁ h₂

/-- `natMaxListProblem` satisfies `IsMeasMonotone`. -/
theorem natMaxListProblem_isMeasMonotone : IsMeasMonotone natMaxListProblem := by
  intro A f g hfg ma
  change List.foldr max 0 (List.map f ma) ≤ List.foldr max 0 (List.map g ma)
  induction ma with
  | nil => exact le_rfl
  | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (hfg a) (Nat.le_max_left _ _), Nat.le_trans ih (Nat.le_max_right _ _)⟩

/-- Complete finite control list `[0, 1]` for `natMaxListProblem`. -/
@[expose] def natMaxListEnumY :
    ∀ t (x : natMaxListProblem.State t), List (natMaxListProblem.Control t x) :=
  fun _ _ ↦ [0, 1]

/-- `natMaxListEnumY` is non-empty at every epoch and state. -/
theorem natMaxListEnumY_ne_nil :
    ∀ t (x : natMaxListProblem.State t), natMaxListEnumY t x ≠ [] := by
  intro t x
  simp [natMaxListEnumY]

/-- `natMaxListEnumY` contains every control in `natMaxListProblem.Control t x`. -/
theorem mem_natMaxListEnumY :
    ∀ t (x : natMaxListProblem.State t) (y : natMaxListProblem.Control t x),
      y ∈ natMaxListEnumY t x := by
  intro t x y
  match y with
  | ⟨0, _⟩ => simp [natMaxListEnumY]
  | ⟨1, _⟩ => simp [natMaxListEnumY]

/-- Constructive optimal extension operator for `natMaxListProblem`. -/
@[expose] def natMaxListOptExt :
    ∀ {t n : ℕ}, PolicySeq natMaxListProblem (t + 1) n → Policy natMaxListProblem t :=
  finiteOptExt natMaxListProblem natMaxListEnumY natMaxListEnumY_ne_nil

/-- `natMaxListOptExt` satisfies `IsOptExt natMaxListProblem`. -/
theorem natMaxListProblem_isOptExt : IsOptExt natMaxListProblem natMaxListOptExt :=
  isOptExt_finiteOptExt natMaxListProblem le_total natMaxListEnumY natMaxListEnumY_ne_nil
    mem_natMaxListEnumY

/-- Backward induction on `natMaxListProblem` produces a `val`-optimal policy sequence for all
initial epochs `t` and horizons `n`. -/
theorem natMaxListProblem_optPolicySeq (t n : ℕ) :
    OptPolicySeq natMaxListProblem
      (backwardInduction natMaxListProblem natMaxListOptExt t n) :=
  backwardInduction_optPolicySeq natMaxListProblem
    natMaxListProblem_isAddMonotone
    natMaxListProblem_isMeasMonotone
    natMaxListOptExt
    natMaxListProblem_isOptExt
    t n

/-- Constructive 2-step horizon evaluation witness on `natMaxListProblem` from initial state `1`,
verifying by definitional reduction that backward induction achieves value `13`. -/
theorem natMaxListProblem_horizon2_witness :
    val natMaxListProblem
      (backwardInduction natMaxListProblem natMaxListOptExt 0 2) 1 = 13 := rfl

end ConcreteWitness

end Dynamics
