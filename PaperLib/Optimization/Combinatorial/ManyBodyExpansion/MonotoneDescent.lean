module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Finite.Range

/-!
# Many-Body Expansion: Non-Worsening Local Descent and Active-Term Locality

Domain-agnostic mathematical infrastructure for non-worsening (tie-accepting) local descent with
strict-progress termination and active-term locality on product assignment spaces:

1. **Non-worsening acceptance (`acceptIfNotWorse`)**: keeps a proposal `x'` whenever `f x' ≤ f x`,
   accepting equal-cost moves while never worsening the objective on any preorder.
2. **Sequential non-worsening sweeps (`nonWorseningStepState`, `nonWorseningSweep`,
   `nonWorseningList`)**: finite-prefix state trace over `Fin k` solvers and list folds,
   monotonicity (`obj_nonWorseningStepState_antitone`), strict-decrease characterization
   (`obj_nonWorseningSweep_lt_iff_exists_step_lt`), and the terminal sweep certificate
   (`terminal_sweep_certificate`).
3. **Self-consistent cycling and finite convergence (`nonWorseningLoop`,
   `nonWorseningHierarchy`)**: fuel-bounded loop returning `(converged, productiveSweeps, final)`
   with convergence in at most `f x` productive sweeps for `ℕ`-valued objectives
   (`nonWorseningLoop_nat_converges`), in fewer than `(Set.range f).ncard` productive sweeps
   whenever `Set.range f` is finite (`nonWorseningLoop_finite_image_converges`,
   `nonWorseningLoop_finite_converges`), and order-hierarchy monotonicity
   (`obj_nonWorseningHierarchy_antitone`).
4. **Active-term locality and union residuals (`patchAssign`, `addObj`, `DependsOn`, `activeSum`,
   `inactiveSum`, `unionResidual`)**: splitting additive objectives into active and inactive sums
   relative to a variable subset `U`, exact cancellation outside `U` (`obj_sub_eq_activeSum_sub`),
   the locality bound (`obj_sub_le_unionResidual`), equality characterization
   (`obj_sub_eq_unionResidual_iff`), and the zero-residual local optimality certificate
   (`unionResidual_eq_zero_iff`).
5. **Non-vacuity witnesses on `Fin 2 → Fin 2`**: explicit witness showing tie-acceptance moving
   the assignment during a terminal sweep while `nonWorseningLoop` terminates within `f x₀`
   productive sweeps, together with positive and vanishing `unionResidual` witnesses.

## Main declarations

- `PaperLib.Optimization.ManyBodyExpansion.acceptIfNotWorse`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_acceptIfNotWorse_le`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_acceptIfNotWorse_le_proposal`,
  `PaperLib.Optimization.ManyBodyExpansion.acceptIfNotWorse_preserves`.
- `PaperLib.Optimization.ManyBodyExpansion.nonWorseningStepState`,
  `PaperLib.Optimization.ManyBodyExpansion.nonWorseningSweep`,
  `PaperLib.Optimization.ManyBodyExpansion.nonWorseningList`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_nonWorseningStepState_antitone`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_nonWorseningSweep_le`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_nonWorseningList_le`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_nonWorseningSweep_lt_iff_exists_step_lt`,
  `PaperLib.Optimization.ManyBodyExpansion.terminal_sweep_certificate`.
- `PaperLib.Optimization.ManyBodyExpansion.nonWorseningLoop`,
  `PaperLib.Optimization.ManyBodyExpansion.nonWorseningLoop_obj_le`,
  `PaperLib.Optimization.ManyBodyExpansion.nonWorseningLoop_terminal_certificate`,
  `PaperLib.Optimization.ManyBodyExpansion.nonWorseningLoop_nat_converges`,
  `PaperLib.Optimization.ManyBodyExpansion.nonWorseningLoop_finite_image_converges`,
  `PaperLib.Optimization.ManyBodyExpansion.nonWorseningLoop_finite_converges`,
  `PaperLib.Optimization.ManyBodyExpansion.nonWorseningHierarchy`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_nonWorseningHierarchy_antitone`.
- `PaperLib.Optimization.ManyBodyExpansion.patchAssign`,
  `PaperLib.Optimization.ManyBodyExpansion.addObj`,
  `PaperLib.Optimization.ManyBodyExpansion.DependsOn`,
  `PaperLib.Optimization.ManyBodyExpansion.activeSum`,
  `PaperLib.Optimization.ManyBodyExpansion.inactiveSum`,
  `PaperLib.Optimization.ManyBodyExpansion.addObj_eq_activeSum_add_inactiveSum`,
  `PaperLib.Optimization.ManyBodyExpansion.inactiveSum_eq_of_eq_outside`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_sub_eq_activeSum_sub`,
  `PaperLib.Optimization.ManyBodyExpansion.unionResidual`,
  `PaperLib.Optimization.ManyBodyExpansion.unionResidual_nonneg`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_sub_le_unionResidual`,
  `PaperLib.Optimization.ManyBodyExpansion.obj_sub_eq_unionResidual_iff`,
  `PaperLib.Optimization.ManyBodyExpansion.unionResidual_eq_zero_iff`.
-/

public section

namespace PaperLib.Optimization.ManyBodyExpansion

/-! ### Non-worsening acceptance -/

section AcceptIfNotWorse

variable {X α : Type*}

/-- Accept candidate `x'` when `f x' ≤ f x`, keeping `x` otherwise. Unlike strict-improvement
rules, equal-cost moves are accepted. -/
noncomputable def acceptIfNotWorse [LE α] (f : X → α) (x x' : X) : X := by
  classical exact if f x' ≤ f x then x' else x

/-- Definitional formula for `acceptIfNotWorse`. -/
theorem acceptIfNotWorse_def [LE α] (f : X → α) (x x' : X) :
    acceptIfNotWorse f x x' = (by classical exact if f x' ≤ f x then x' else x) := by rfl

@[simp, grind =]
theorem acceptIfNotWorse_of_le [LE α] {f : X → α} {x x' : X} (h : f x' ≤ f x) :
    acceptIfNotWorse f x x' = x' := by
  classical simp [acceptIfNotWorse_def, h]

@[simp, grind =]
theorem acceptIfNotWorse_of_not_le [LE α] {f : X → α} {x x' : X} (h : ¬ f x' ≤ f x) :
    acceptIfNotWorse f x x' = x := by
  classical simp [acceptIfNotWorse_def, h]

-- `@[simp]` omitted: subsumed by `acceptIfNotWorse_of_le` (`simpNF`).
/-- Applying `acceptIfNotWorse` to the current state `x` returns `x`. -/
@[grind =]
theorem acceptIfNotWorse_self [Preorder α] (f : X → α) (x : X) :
    acceptIfNotWorse f x x = x :=
  acceptIfNotWorse_of_le le_rfl

/-- `acceptIfNotWorse` never worsens the objective value on a preorder. -/
theorem obj_acceptIfNotWorse_le [Preorder α] (f : X → α) (x x' : X) :
    f (acceptIfNotWorse f x x') ≤ f x := by
  classical
  rw [acceptIfNotWorse_def]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- On a linear order, `acceptIfNotWorse` achieves objective at most that of the proposal `x'`. -/
theorem obj_acceptIfNotWorse_le_proposal [LinearOrder α] (f : X → α) (x x' : X) :
    f (acceptIfNotWorse f x x') ≤ f x' := by
  classical
  rw [acceptIfNotWorse_def]
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h

/-- `acceptIfNotWorse` preserves any predicate satisfied by both `x` and `x'`. -/
theorem acceptIfNotWorse_preserves [LE α] {Feas : X → Prop} {f : X → α} {x x' : X}
    (hx : Feas x) (hx' : Feas x') : Feas (acceptIfNotWorse f x x') := by
  classical
  rw [acceptIfNotWorse_def]
  split_ifs
  exacts [hx', hx]

end AcceptIfNotWorse

/-! ### Sequential non-worsening sweep -/

section NonWorseningSweep

variable {X α : Type*} {k : ℕ}

/-- Prefix state trajectory along a sequential sweep of `solvers : Fin k → X → X` starting from
`x`, applying `acceptIfNotWorse` at each index `0, …, k - 1`. -/
noncomputable def nonWorseningStepState [LE α] (f : X → α) (solvers : Fin k → X → X)
    (x : X) : Fin (k + 1) → X :=
  Fin.induction x (fun i prev ↦ acceptIfNotWorse f prev (solvers i prev))

@[simp, grind =]
theorem nonWorseningStepState_zero [LE α] (f : X → α) (solvers : Fin k → X → X) (x : X) :
    nonWorseningStepState f solvers x 0 = x :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem nonWorseningStepState_succ [LE α] (f : X → α) (solvers : Fin k → X → X) (x : X)
    (i : Fin k) :
    nonWorseningStepState f solvers x i.succ =
      acceptIfNotWorse f (nonWorseningStepState f solvers x i.castSucc)
        (solvers i (nonWorseningStepState f solvers x i.castSucc)) :=
  Fin.induction_succ _ _ i

/-- Every intermediate state in `nonWorseningStepState` preserves a solver-closed predicate. -/
theorem nonWorseningStepState_preserves [LE α] {Feas : X → Prop} {f : X → α}
    {solvers : Fin k → X → X} (hSol : ∀ i : Fin k, ∀ y, Feas y → Feas (solvers i y))
    {x : X} (hx : Feas x) : ∀ j : Fin (k + 1), Feas (nonWorseningStepState f solvers x j) :=
  Fin.induction hx fun i hPrev ↦ by
    rw [nonWorseningStepState_succ]
    exact acceptIfNotWorse_preserves hPrev (hSol i _ hPrev)

/-- Full sequential non-worsening sweep over `solvers : Fin k → X → X` starting at `x`. -/
noncomputable def nonWorseningSweep [LE α] (f : X → α) (solvers : Fin k → X → X)
    (x : X) : X :=
  nonWorseningStepState f solvers x (Fin.last k)

/-- Definitional formula for `nonWorseningSweep`. -/
theorem nonWorseningSweep_def [LE α] (f : X → α) (solvers : Fin k → X → X) (x : X) :
    nonWorseningSweep f solvers x = nonWorseningStepState f solvers x (Fin.last k) := by rfl

/-- `nonWorseningSweep` preserves any predicate closed under all solvers. -/
theorem nonWorseningSweep_preserves [LE α] {Feas : X → Prop} {f : X → α}
    {solvers : Fin k → X → X} (hSol : ∀ i : Fin k, ∀ y, Feas y → Feas (solvers i y))
    {x : X} (hx : Feas x) : Feas (nonWorseningSweep f solvers x) :=
  nonWorseningStepState_preserves hSol hx (Fin.last k)

/-- Sequential non-worsening fold over an arbitrary list of proposal operators `steps`. -/
noncomputable def nonWorseningList [LE α] (f : X → α) (steps : List (X → X)) (x : X) : X :=
  steps.foldl (fun acc g ↦ acceptIfNotWorse f acc (g acc)) x

/-- Definitional formula for `nonWorseningList`. -/
theorem nonWorseningList_def [LE α] (f : X → α) (steps : List (X → X)) (x : X) :
    nonWorseningList f steps x =
      steps.foldl (fun acc g ↦ acceptIfNotWorse f acc (g acc)) x := by rfl

@[simp, grind =]
theorem nonWorseningList_nil [LE α] (f : X → α) (x : X) :
    nonWorseningList f [] x = x := by rfl

@[simp, grind =]
theorem nonWorseningList_cons [LE α] (f : X → α) (g : X → X) (steps : List (X → X))
    (x : X) :
    nonWorseningList f (g :: steps) x =
      nonWorseningList f steps (acceptIfNotWorse f x (g x)) := by rfl

/-- `nonWorseningList` preserves any predicate closed under every step in `steps`. -/
theorem nonWorseningList_preserves [LE α] {Feas : X → Prop} {f : X → α} :
    ∀ (steps : List (X → X)) {x : X},
      (∀ g ∈ steps, ∀ y, Feas y → Feas (g y)) →
        Feas x → Feas (nonWorseningList f steps x)
  | [], _, _, hx => hx
  | g :: steps, x, hSteps, hx => by
    rw [nonWorseningList_cons]
    refine nonWorseningList_preserves steps (fun h hh ↦ hSteps h (List.mem_cons_of_mem g hh)) ?_
    exact acceptIfNotWorse_preserves hx (hSteps g List.mem_cons_self x hx)

/-- Along `nonWorseningStepState`, the objective value is antitone in the step index. -/
theorem obj_nonWorseningStepState_antitone [Preorder α] (f : X → α)
    (solvers : Fin k → X → X) (x : X) :
    Antitone (fun j ↦ f (nonWorseningStepState f solvers x j)) := by
  have hAux : ∀ (b : ℕ) (hb : b ≤ k) (a : ℕ) (ha : a ≤ b),
      f (nonWorseningStepState f solvers x ⟨b, Nat.lt_succ_of_le hb⟩) ≤
        f (nonWorseningStepState f solvers x ⟨a, Nat.lt_succ_of_le (le_trans ha hb)⟩) := by
    intro b hb
    induction b with
    | zero =>
      intro a ha
      obtain rfl : a = 0 := Nat.le_zero.mp ha
      exact le_rfl
    | succ b ih =>
      intro a ha
      by_cases hEq : a = b + 1
      · subst hEq
        exact le_rfl
      · have hab : a ≤ b := Nat.lt_succ_iff.mp (lt_of_le_of_ne ha hEq)
        have hStep : f (nonWorseningStepState f solvers x (⟨b, hb⟩ : Fin k).succ) ≤
            f (nonWorseningStepState f solvers x (⟨b, hb⟩ : Fin k).castSucc) := by
          rw [nonWorseningStepState_succ]
          exact obj_acceptIfNotWorse_le f _ _
        exact le_trans hStep (ih (Nat.le_of_lt hb) a hab)
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  exact hAux b (Nat.lt_succ_iff.mp hb) a hab

/-- A full `nonWorseningSweep` never worsens the objective value. -/
theorem obj_nonWorseningSweep_le [Preorder α] (f : X → α) (solvers : Fin k → X → X)
    (x : X) : f (nonWorseningSweep f solvers x) ≤ f x := by
  rw [nonWorseningSweep_def]
  simpa using obj_nonWorseningStepState_antitone f solvers x (Fin.zero_le (Fin.last k))

/-- `nonWorseningList` never worsens the objective value. -/
theorem obj_nonWorseningList_le [Preorder α] (f : X → α) :
    ∀ (steps : List (X → X)) (x : X), f (nonWorseningList f steps x) ≤ f x
  | [], _ => le_rfl
  | g :: steps, x => by
    rw [nonWorseningList_cons]
    exact le_trans (obj_nonWorseningList_le f steps _) (obj_acceptIfNotWorse_le f x (g x))

/-- A `nonWorseningSweep` strictly decreases `f x` if and only if some single step in the sweep
strictly decreases the objective from its preceding prefix state. -/
theorem obj_nonWorseningSweep_lt_iff_exists_step_lt [Preorder α] (f : X → α)
    (solvers : Fin k → X → X) (x : X) :
    f (nonWorseningSweep f solvers x) < f x ↔
      ∃ i : Fin k, f (nonWorseningStepState f solvers x i.succ) <
        f (nonWorseningStepState f solvers x i.castSucc) := by
  constructor
  · intro hlt
    by_contra hNo
    push Not at hNo
    have hStepLe : ∀ (j : ℕ) (hj : j ≤ k),
        f x ≤ f (nonWorseningStepState f solvers x ⟨j, Nat.lt_succ_of_le hj⟩) := by
      intro j hj
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have hjk : j < k := hj
        have hNotLt := hNo ⟨j, hjk⟩
        have hSuccLe : f (nonWorseningStepState f solvers x (⟨j, hjk⟩ : Fin k).succ) ≤
            f (nonWorseningStepState f solvers x (⟨j, hjk⟩ : Fin k).castSucc) := by
          rw [nonWorseningStepState_succ]
          exact obj_acceptIfNotWorse_le f _ _
        have hPrevLe :
            f (nonWorseningStepState f solvers x (⟨j, hjk⟩ : Fin k).castSucc) ≤
              f (nonWorseningStepState f solvers x (⟨j, hjk⟩ : Fin k).succ) :=
          not_not.mp fun hNotLe ↦ hNotLt (lt_iff_le_not_ge.mpr ⟨hSuccLe, hNotLe⟩)
        exact le_trans (ih hjk.le) hPrevLe
    have hGe : f x ≤ f (nonWorseningSweep f solvers x) := by
      rw [nonWorseningSweep_def]
      exact hStepLe k le_rfl
    exact not_lt_of_ge hGe hlt
  · rintro ⟨i, hi⟩
    have h1 : f (nonWorseningSweep f solvers x) ≤
        f (nonWorseningStepState f solvers x i.succ) := by
      rw [nonWorseningSweep_def]
      exact obj_nonWorseningStepState_antitone f solvers x (Fin.le_last i.succ)
    have h2 : f (nonWorseningStepState f solvers x i.castSucc) ≤ f x := by
      simpa using obj_nonWorseningStepState_antitone f solvers x (Fin.zero_le i.castSucc)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hi h2)

/-- Terminal sweep certificate: if a `nonWorseningSweep` does not strictly improve `f x`, then the
final objective equals `f x`, every intermediate prefix state has objective `f x`, and no solver
call in the sweep returned a strictly improving proposal against its then-current state. -/
theorem terminal_sweep_certificate [LinearOrder α] (f : X → α)
    (solvers : Fin k → X → X) (x : X)
    (hNoLt : ¬ f (nonWorseningSweep f solvers x) < f x) :
    f (nonWorseningSweep f solvers x) = f x ∧
      ∀ i : Fin k,
        let x_i := nonWorseningStepState f solvers x i.castSucc
        f x_i = f x ∧ f x_i ≤ f (solvers i x_i) := by
  have hFinalEq : f (nonWorseningSweep f solvers x) = f x :=
    le_antisymm (obj_nonWorseningSweep_le f solvers x) (le_of_not_gt hNoLt)
  refine ⟨hFinalEq, fun i ↦ ?_⟩
  have hGeSweep : f (nonWorseningSweep f solvers x) ≤
      f (nonWorseningStepState f solvers x i.castSucc) := by
    rw [nonWorseningSweep_def]
    exact obj_nonWorseningStepState_antitone f solvers x (Fin.le_last i.castSucc)
  have hLeStart : f (nonWorseningStepState f solvers x i.castSucc) ≤ f x := by
    simpa using obj_nonWorseningStepState_antitone f solvers x (Fin.zero_le i.castSucc)
  have hXiEq : f (nonWorseningStepState f solvers x i.castSucc) = f x :=
    le_antisymm hLeStart (hFinalEq ▸ hGeSweep)
  have hNoStepLt : ¬ f (nonWorseningStepState f solvers x i.succ) <
      f (nonWorseningStepState f solvers x i.castSucc) := by
    intro hi
    exact hNoLt ((obj_nonWorseningSweep_lt_iff_exists_step_lt f solvers x).mpr ⟨i, hi⟩)
  have hNoPropLt : ¬ f (solvers i (nonWorseningStepState f solvers x i.castSucc)) <
      f (nonWorseningStepState f solvers x i.castSucc) := by
    intro hlt
    apply hNoStepLt
    rw [nonWorseningStepState_succ, acceptIfNotWorse_of_le (le_of_lt hlt)]
    exact hlt
  exact ⟨hXiEq, le_of_not_gt hNoPropLt⟩

end NonWorseningSweep

/-! ### Self-consistent cycling loop and finite convergence -/

section NonWorseningLoop

variable {X α : Type*} {k : ℕ}

/-- Fuel-bounded self-consistent cycling loop. Given `fuel : ℕ` and initial state `x`, returns
`(converged, productiveSweeps, finalState)` by running `nonWorseningSweep` while the objective
strictly decreases, stopping with `converged = true` on the first non-productive sweep. -/
noncomputable def nonWorseningLoop [LinearOrder α] (f : X → α) (solvers : Fin k → X → X) :
    ℕ → X → Bool × ℕ × X
  | 0, x => (false, 0, x)
  | n + 1, x =>
    let x' := nonWorseningSweep f solvers x
    let recRes := nonWorseningLoop f solvers n x'
    by
      classical
      exact if f x' < f x then (recRes.1, recRes.2.1 + 1, recRes.2.2) else (true, 0, x')

@[simp, grind =]
theorem nonWorseningLoop_zero [LinearOrder α] (f : X → α) (solvers : Fin k → X → X)
    (x : X) : nonWorseningLoop f solvers 0 x = (false, 0, x) := by rfl

/-- Unfolding equation for `nonWorseningLoop` on a productive sweep (`f x' < f x`). -/
theorem nonWorseningLoop_succ_of_lt [LinearOrder α] (f : X → α) (solvers : Fin k → X → X)
    (n : ℕ) {x : X} (hlt : f (nonWorseningSweep f solvers x) < f x) :
    nonWorseningLoop f solvers (n + 1) x =
      let res := nonWorseningLoop f solvers n (nonWorseningSweep f solvers x)
      (res.1, res.2.1 + 1, res.2.2) := by
  classical
  simp [nonWorseningLoop, hlt]

/-- Unfolding equation for `nonWorseningLoop` on a terminal sweep (`¬ f x' < f x`). -/
theorem nonWorseningLoop_succ_of_not_lt [LinearOrder α] (f : X → α)
    (solvers : Fin k → X → X) (n : ℕ) {x : X}
    (hNoLt : ¬ f (nonWorseningSweep f solvers x) < f x) :
    nonWorseningLoop f solvers (n + 1) x = (true, 0, nonWorseningSweep f solvers x) := by
  classical
  simp [nonWorseningLoop, hNoLt]

/-- `nonWorseningLoop` preserves any predicate closed under all solvers. -/
theorem nonWorseningLoop_preserves [LinearOrder α] {Feas : X → Prop} {f : X → α}
    {solvers : Fin k → X → X} (hSol : ∀ i : Fin k, ∀ y, Feas y → Feas (solvers i y)) :
    ∀ (fuel : ℕ) {x : X}, Feas x → Feas (nonWorseningLoop f solvers fuel x).2.2
  | 0, _, hx => hx
  | n + 1, x, hx => by
    have hx' : Feas (nonWorseningSweep f solvers x) := nonWorseningSweep_preserves hSol hx
    by_cases hlt : f (nonWorseningSweep f solvers x) < f x
    · rw [nonWorseningLoop_succ_of_lt f solvers n hlt]
      exact nonWorseningLoop_preserves hSol n hx'
    · rw [nonWorseningLoop_succ_of_not_lt f solvers n hlt]
      exact hx'

/-- `nonWorseningLoop` never worsens the objective value. -/
theorem nonWorseningLoop_obj_le [LinearOrder α] (f : X → α) (solvers : Fin k → X → X) :
    ∀ (fuel : ℕ) (x : X), f (nonWorseningLoop f solvers fuel x).2.2 ≤ f x
  | 0, _ => le_rfl
  | n + 1, x => by
    by_cases hlt : f (nonWorseningSweep f solvers x) < f x
    · rw [nonWorseningLoop_succ_of_lt f solvers n hlt]
      exact le_trans (nonWorseningLoop_obj_le f solvers n _) (obj_nonWorseningSweep_le f solvers x)
    · rw [nonWorseningLoop_succ_of_not_lt f solvers n hlt]
      exact obj_nonWorseningSweep_le f solvers x

/-- Whenever `nonWorseningLoop` signals convergence, there is a pre-terminal state `x_pre` whose
sweep yields `finalState` at unchanged objective value and certifies that no solver call in that
final sweep returned a strictly improving update against its then-current state. -/
theorem nonWorseningLoop_terminal_certificate [LinearOrder α] (f : X → α)
    (solvers : Fin k → X → X) :
    ∀ {fuel : ℕ} {x : X}, (nonWorseningLoop f solvers fuel x).1 = true →
      ∃ x_pre : X,
        (nonWorseningLoop f solvers fuel x).2.2 = nonWorseningSweep f solvers x_pre ∧
        f (nonWorseningLoop f solvers fuel x).2.2 = f x_pre ∧
        ∀ i : Fin k,
          f (nonWorseningStepState f solvers x_pre i.castSucc) ≤
            f (solvers i (nonWorseningStepState f solvers x_pre i.castSucc))
  | 0, _, hConv => by simp at hConv
  | n + 1, x, hConv => by
    by_cases hlt : f (nonWorseningSweep f solvers x) < f x
    · rw [nonWorseningLoop_succ_of_lt f solvers n hlt] at hConv ⊢
      exact nonWorseningLoop_terminal_certificate f solvers hConv
    · rw [nonWorseningLoop_succ_of_not_lt f solvers n hlt]
      have hCert := terminal_sweep_certificate f solvers x hlt
      exact ⟨x, rfl, hCert.1, fun i ↦ (hCert.2 i).2⟩

/-- For `ℕ`-valued objectives, `nonWorseningLoop` converges whenever `f x < fuel` (in particular
for `fuel = f x + 1`), executing at most `f x` productive sweeps. -/
theorem nonWorseningLoop_nat_converges (f : X → ℕ) (solvers : Fin k → X → X) :
    ∀ {fuel : ℕ} (x : X), f x < fuel →
      (nonWorseningLoop f solvers fuel x).1 = true ∧
        (nonWorseningLoop f solvers fuel x).2.1 ≤ f x
  | 0, x, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | n + 1, x, hfuel => by
    by_cases hlt : f (nonWorseningSweep f solvers x) < f x
    · rw [nonWorseningLoop_succ_of_lt f solvers n hlt]
      dsimp only
      have ih := nonWorseningLoop_nat_converges f solvers (fuel := n)
        (nonWorseningSweep f solvers x) (by omega)
      exact ⟨ih.1, by omega⟩
    · rw [nonWorseningLoop_succ_of_not_lt f solvers n hlt]
      exact ⟨rfl, Nat.zero_le _⟩

private lemma nonWorseningLoop_sublevel_converges [LinearOrder α] (f : X → α)
    (solvers : Fin k → X → X) (hfin : (Set.range f).Finite) :
    ∀ {fuel : ℕ} (x : X),
      (Set.range f ∩ Set.Iic (f x)).ncard ≤ fuel →
      (nonWorseningLoop f solvers fuel x).1 = true ∧
        (nonWorseningLoop f solvers fuel x).2.1 < (Set.range f ∩ Set.Iic (f x)).ncard
  | 0, x, hcard => by
    have hSubFin : (Set.range f ∩ Set.Iic (f x)).Finite := hfin.inter_of_left _
    have hPos : 0 < (Set.range f ∩ Set.Iic (f x)).ncard :=
      (Set.ncard_pos hSubFin).mpr ⟨f x, ⟨x, rfl⟩, le_rfl⟩
    omega
  | n + 1, x, hcard => by
    have hSubFin : (Set.range f ∩ Set.Iic (f x)).Finite := hfin.inter_of_left _
    by_cases hlt : f (nonWorseningSweep f solvers x) < f x
    · rw [nonWorseningLoop_succ_of_lt f solvers n hlt]
      dsimp only
      have hSSub : Set.range f ∩ Set.Iic (f (nonWorseningSweep f solvers x)) ⊂
          Set.range f ∩ Set.Iic (f x) := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
        · exact Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr (le_of_lt hlt))
        · have hMem : f x ∈ Set.range f ∩ Set.Iic (f (nonWorseningSweep f solvers x)) :=
            heq.symm ▸ ⟨⟨x, rfl⟩, le_rfl⟩
          exact not_lt_of_ge hMem.2 hlt
      have hCardLt := Set.ncard_lt_ncard hSSub hSubFin
      have ih := nonWorseningLoop_sublevel_converges f solvers hfin (fuel := n)
        (nonWorseningSweep f solvers x) (by omega)
      exact ⟨ih.1, by omega⟩
    · rw [nonWorseningLoop_succ_of_not_lt f solvers n hlt]
      have hPos : 0 < (Set.range f ∩ Set.Iic (f x)).ncard :=
        (Set.ncard_pos hSubFin).mpr ⟨f x, ⟨x, rfl⟩, le_rfl⟩
      exact ⟨rfl, hPos⟩

/-- Finite-image convergence: if `Set.range f` is finite and `(Set.range f).ncard ≤ fuel`, then
`nonWorseningLoop` converges in strictly fewer than `(Set.range f).ncard` productive sweeps (hence
at most `(Set.range f).ncard` total sweeps including the terminal sweep). -/
theorem nonWorseningLoop_finite_image_converges [LinearOrder α] (f : X → α)
    (solvers : Fin k → X → X) (hfin : (Set.range f).Finite) {fuel : ℕ} (x : X)
    (hfuel : (Set.range f).ncard ≤ fuel) :
    (nonWorseningLoop f solvers fuel x).1 = true ∧
      (nonWorseningLoop f solvers fuel x).2.1 < (Set.range f).ncard := by
  have hSubLe : (Set.range f ∩ Set.Iic (f x)).ncard ≤ (Set.range f).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  have hRes := nonWorseningLoop_sublevel_converges f solvers hfin x (le_trans hSubLe hfuel)
  exact ⟨hRes.1, lt_of_lt_of_le hRes.2 hSubLe⟩

/-- Finite-domain corollary of `nonWorseningLoop_finite_image_converges`. -/
theorem nonWorseningLoop_finite_converges [LinearOrder α] [Finite X] (f : X → α)
    (solvers : Fin k → X → X) {fuel : ℕ} (x : X) (hfuel : (Set.range f).ncard ≤ fuel) :
    (nonWorseningLoop f solvers fuel x).1 = true ∧
      (nonWorseningLoop f solvers fuel x).2.1 < (Set.range f).ncard :=
  nonWorseningLoop_finite_image_converges f solvers (Set.finite_range f) x hfuel

/-- Iterated non-worsening correction hierarchy across orders `0, 1, …`: step `p + 1` applies
`nonWorseningList f (passes p)` to the state at order `p`. -/
noncomputable def nonWorseningHierarchy [LE α] (f : X → α) (passes : ℕ → List (X → X))
    (x₀ : X) : ℕ → X
  | 0 => x₀
  | p + 1 => nonWorseningList f (passes p) (nonWorseningHierarchy f passes x₀ p)

@[simp, grind =]
theorem nonWorseningHierarchy_zero [LE α] (f : X → α) (passes : ℕ → List (X → X))
    (x₀ : X) : nonWorseningHierarchy f passes x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem nonWorseningHierarchy_succ [LE α] (f : X → α) (passes : ℕ → List (X → X))
    (x₀ : X) (p : ℕ) :
    nonWorseningHierarchy f passes x₀ (p + 1) =
      nonWorseningList f (passes p) (nonWorseningHierarchy f passes x₀ p) := by rfl

/-- `nonWorseningHierarchy` preserves any predicate closed under all pass operators. -/
theorem nonWorseningHierarchy_preserves [LE α] {Feas : X → Prop} {f : X → α}
    {passes : ℕ → List (X → X)}
    (hPass : ∀ p : ℕ, ∀ g ∈ passes p, ∀ y, Feas y → Feas (g y))
    {x₀ : X} (hx₀ : Feas x₀) : ∀ p : ℕ, Feas (nonWorseningHierarchy f passes x₀ p)
  | 0 => hx₀
  | p + 1 =>
    nonWorseningList_preserves (passes p) (hPass p)
      (nonWorseningHierarchy_preserves hPass hx₀ p)

/-- Order-hierarchy monotonicity: the objective along `nonWorseningHierarchy` is antitone in the
hierarchy level `p : ℕ`. -/
theorem obj_nonWorseningHierarchy_antitone [Preorder α] (f : X → α)
    (passes : ℕ → List (X → X)) (x₀ : X) :
    Antitone (fun p ↦ f (nonWorseningHierarchy f passes x₀ p)) :=
  antitone_nat_of_succ_le fun p ↦ obj_nonWorseningList_le f (passes p) _

end NonWorseningLoop

/-! ### Active-term locality and union residuals -/

section Locality

variable {V α R : Type*} {X : V → Type*}

/-- Patch an assignment `x : ∀ v, X v` on `U : Finset V` by substituting `z : ∀ v : U, X v`
inside `U` and keeping `x v` outside `U`. -/
noncomputable def patchAssign (x : ∀ v, X v) (U : Finset V) (z : ∀ v : U, X v) : ∀ v, X v :=
  fun v ↦ by classical exact if hv : v ∈ U then z ⟨v, hv⟩ else x v

/-- Definitional formula for `patchAssign`. -/
theorem patchAssign_def (x : ∀ v, X v) (U : Finset V) (z : ∀ v : U, X v) :
    patchAssign x U z =
      fun v ↦ (by classical exact if hv : v ∈ U then z ⟨v, hv⟩ else x v) := by rfl

@[simp, grind =]
theorem patchAssign_of_mem (x : ∀ v, X v) (U : Finset V) (z : ∀ v : U, X v) {v : V}
    (hv : v ∈ U) : patchAssign x U z v = z ⟨v, hv⟩ := by
  classical simp [patchAssign_def, hv]

@[simp, grind =]
theorem patchAssign_of_notMem (x : ∀ v, X v) (U : Finset V) (z : ∀ v : U, X v) {v : V}
    (hv : v ∉ U) : patchAssign x U z v = x v := by
  classical simp [patchAssign_def, hv]

@[simp, grind =]
theorem patchAssign_restrict (x : ∀ v, X v) (U : Finset V) :
    patchAssign x U (fun v : U ↦ x v.1) = x := by
  funext v
  by_cases hv : v ∈ U
  · simp [hv]
  · simp [hv]

private lemma eq_patchAssign_of_eq_outside {x y : ∀ v, X v} {U : Finset V}
    (hEq : ∀ v ∉ U, y v = x v) : y = patchAssign x U (fun v : U ↦ y v.1) := by
  funext v
  by_cases hv : v ∈ U
  · simp [hv]
  · simp [hv, hEq v hv]

/-- Additive objective over a finite index set `A` of terms. -/
@[expose]
def addObj [AddCommMonoid R] (A : Finset α) (term : α → (∀ v, X v) → R)
    (x : ∀ v, X v) : R :=
  ∑ a ∈ A, term a x

/-- Definitional formula for `addObj`. -/
theorem addObj_def [AddCommMonoid R] (A : Finset α) (term : α → (∀ v, X v) → R)
    (x : ∀ v, X v) : addObj A term x = ∑ a ∈ A, term a x := rfl

/-- Support locality hypothesis: for every `a ∈ A`, `term a` depends only on coordinates in
`varSupp a`. -/
@[expose]
def DependsOn (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) : Prop :=
  ∀ a ∈ A, ∀ x y, (∀ v ∈ varSupp a, x v = y v) → term a x = term a y

/-- Definitional formula for `DependsOn`. -/
theorem dependsOn_def (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) :
    DependsOn A varSupp term =
      ∀ a ∈ A, ∀ x y, (∀ v ∈ varSupp a, x v = y v) → term a x = term a y := rfl

@[grind =]
theorem dependsOn_iff (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) :
    DependsOn A varSupp term ↔
      ∀ a ∈ A, ∀ x y, (∀ v ∈ varSupp a, x v = y v) → term a x = term a y := Iff.rfl

/-- Sum of terms in `A` whose variable support meets `U`. -/
noncomputable def activeSum [AddCommMonoid R] (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) (U : Finset V) (x : ∀ v, X v) : R := by
  classical exact ∑ a ∈ A.filter (fun a ↦ (varSupp a ∩ U).Nonempty), term a x

/-- Definitional formula for `activeSum`. -/
theorem activeSum_def [AddCommMonoid R] (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) (U : Finset V) (x : ∀ v, X v) :
    activeSum A varSupp term U x =
      (by
        classical
        exact ∑ a ∈ A.filter (fun a ↦ (varSupp a ∩ U).Nonempty), term a x) := by rfl

/-- Sum of terms in `A` whose variable support is disjoint from `U`. -/
noncomputable def inactiveSum [AddCommMonoid R] (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) (U : Finset V) (x : ∀ v, X v) : R := by
  classical exact ∑ a ∈ A.filter (fun a ↦ ¬ (varSupp a ∩ U).Nonempty), term a x

/-- Definitional formula for `inactiveSum`. -/
theorem inactiveSum_def [AddCommMonoid R] (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) (U : Finset V) (x : ∀ v, X v) :
    inactiveSum A varSupp term U x =
      (by
        classical
        exact ∑ a ∈ A.filter (fun a ↦ ¬ (varSupp a ∩ U).Nonempty), term a x) := by rfl

/-- Partition of `addObj` into active terms (meeting `U`) and inactive terms (disjoint from `U`). -/
theorem addObj_eq_activeSum_add_inactiveSum [AddCommMonoid R] (A : Finset α)
    (varSupp : α → Finset V) (term : α → (∀ v, X v) → R) (U : Finset V) (x : ∀ v, X v) :
    addObj A term x = activeSum A varSupp term U x + inactiveSum A varSupp term U x := by
  classical
  rw [addObj_def, activeSum_def, inactiveSum_def]
  exact (Finset.sum_filter_add_sum_filter_not A (fun a ↦ (varSupp a ∩ U).Nonempty)
    (fun a ↦ term a x)).symm

/-- Terms disjoint from `U` evaluate identically on any `y` agreeing with `x` outside `U`. -/
theorem inactiveSum_eq_of_eq_outside [AddCommMonoid R] {A : Finset α} {varSupp : α → Finset V}
    {term : α → (∀ v, X v) → R} (hDep : DependsOn A varSupp term) {U : Finset V}
    {x y : ∀ v, X v} (hEq : ∀ v ∉ U, y v = x v) :
    inactiveSum A varSupp term U y = inactiveSum A varSupp term U x := by
  classical
  rw [inactiveSum_def, inactiveSum_def]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_filter] at ha
  refine hDep a ha.1 y x fun v hv ↦ ?_
  exact hEq v fun hvU ↦ ha.2 ⟨v, Finset.mem_inter.mpr ⟨hv, hvU⟩⟩

/-- When `y` agrees with `x` outside `U`, the full objective difference equals the active-sum
difference on `U`. -/
theorem obj_sub_eq_activeSum_sub [AddCommGroup R] {A : Finset α} {varSupp : α → Finset V}
    {term : α → (∀ v, X v) → R} (hDep : DependsOn A varSupp term) {U : Finset V}
    {x y : ∀ v, X v} (hEq : ∀ v ∉ U, y v = x v) :
    addObj A term x - addObj A term y =
      activeSum A varSupp term U x - activeSum A varSupp term U y := by
  rw [addObj_eq_activeSum_add_inactiveSum A varSupp term U x,
    addObj_eq_activeSum_add_inactiveSum A varSupp term U y,
    inactiveSum_eq_of_eq_outside hDep hEq]
  exact add_sub_add_right_eq_sub _ _ _

/-- Residual of the variable union `U` at assignment `x`: the maximum possible decrease in
`activeSum` achievable by re-optimizing the coordinates in `U` while keeping coordinates outside `U`
frozen at `x`. -/
noncomputable def unionResidual [AddCommGroup R] [LinearOrder R]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) (U : Finset V) (x : ∀ v, X v) : R := by
  classical
  exact activeSum A varSupp term U x -
    (Finset.univ : Finset (∀ v : U, X v)).inf' Finset.univ_nonempty
      (fun z ↦ activeSum A varSupp term U (patchAssign x U z))

/-- Definitional formula for `unionResidual`. -/
theorem unionResidual_def [AddCommGroup R] [LinearOrder R]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) (U : Finset V) (x : ∀ v, X v) :
    unionResidual A varSupp term U x =
      activeSum A varSupp term U x -
        (by
          classical
          exact (Finset.univ : Finset (∀ v : U, X v)).inf' Finset.univ_nonempty
            (fun z ↦ activeSum A varSupp term U (patchAssign x U z))) := by rfl

/-- Equality in `obj_sub_le_unionResidual` holds iff `y` minimizes the active sum over all
assignments to `U` with the exterior frozen at `x`. -/
theorem obj_sub_eq_unionResidual_iff [AddCommGroup R] [LinearOrder R]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] {A : Finset α} {varSupp : α → Finset V}
    {term : α → (∀ v, X v) → R} (hDep : DependsOn A varSupp term) {U : Finset V}
    {x y : ∀ v, X v} (hEq : ∀ v ∉ U, y v = x v) :
    addObj A term x - addObj A term y = unionResidual A varSupp term U x ↔
      ∀ z : ∀ v : U, X v,
        activeSum A varSupp term U y ≤ activeSum A varSupp term U (patchAssign x U z) := by
  classical
  rw [obj_sub_eq_activeSum_sub hDep hEq, unionResidual_def, sub_right_inj]
  have hy : y = patchAssign x U (fun v : U ↦ y v.1) := eq_patchAssign_of_eq_outside hEq
  have hInfLe : (Finset.univ : Finset (∀ v : U, X v)).inf' Finset.univ_nonempty
      (fun z ↦ activeSum A varSupp term U (patchAssign x U z)) ≤
      activeSum A varSupp term U y := by
    have hLe := Finset.inf'_le
      (fun z : ∀ v : U, X v ↦ activeSum A varSupp term U (patchAssign x U z))
      (Finset.mem_univ (fun v : U ↦ y v.1))
    exact hLe.trans_eq (congrArg (activeSum A varSupp term U) hy.symm)
  constructor
  · intro hEqInf z
    rw [hEqInf]
    exact Finset.inf'_le _ (Finset.mem_univ z)
  · intro hMin
    refine le_antisymm ?_ hInfLe
    exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun z _ ↦ hMin z

section UnionResidualProps

variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- The union residual is always nonnegative. -/
theorem unionResidual_nonneg (A : Finset α) (varSupp : α → Finset V)
    (term : α → (∀ v, X v) → R) (U : Finset V) (x : ∀ v, X v) :
    0 ≤ unionResidual A varSupp term U x := by
  classical
  rw [unionResidual_def, sub_nonneg]
  have hLe := Finset.inf'_le
    (fun z : ∀ v : U, X v ↦ activeSum A varSupp term U (patchAssign x U z))
    (Finset.mem_univ (fun v : U ↦ x v.1))
  exact hLe.trans_eq (by simp [patchAssign_restrict])

/-- Locality bound: any move `y` agreeing with `x` outside `U` improves `addObj` by at most
`unionResidual A varSupp term U x`. -/
theorem obj_sub_le_unionResidual {A : Finset α} {varSupp : α → Finset V}
    {term : α → (∀ v, X v) → R} (hDep : DependsOn A varSupp term) {U : Finset V}
    {x y : ∀ v, X v} (hEq : ∀ v ∉ U, y v = x v) :
    addObj A term x - addObj A term y ≤ unionResidual A varSupp term U x := by
  classical
  rw [obj_sub_eq_activeSum_sub hDep hEq, unionResidual_def]
  refine sub_le_sub_left ?_ _
  have hy : y = patchAssign x U (fun v : U ↦ y v.1) := eq_patchAssign_of_eq_outside hEq
  have hLe := Finset.inf'_le
    (fun z : ∀ v : U, X v ↦ activeSum A varSupp term U (patchAssign x U z))
    (Finset.mem_univ (fun v : U ↦ y v.1))
  exact hLe.trans_eq (congrArg (activeSum A varSupp term U) hy.symm)

/-- Global-objective form of `obj_sub_eq_unionResidual_iff`: equality holds iff `y` minimizes
`addObj` among all assignments agreeing with `x` outside `U`. -/
theorem obj_sub_eq_unionResidual_iff_forall_obj_le {A : Finset α} {varSupp : α → Finset V}
    {term : α → (∀ v, X v) → R} (hDep : DependsOn A varSupp term) {U : Finset V}
    {x y : ∀ v, X v} (hEq : ∀ v ∉ U, y v = x v) :
    addObj A term x - addObj A term y = unionResidual A varSupp term U x ↔
      ∀ y' : ∀ v, X v, (∀ v ∉ U, y' v = x v) → addObj A term y ≤ addObj A term y' := by
  rw [obj_sub_eq_unionResidual_iff hDep hEq]
  constructor
  · intro hMin y' hy'
    have hy'Eq := eq_patchAssign_of_eq_outside hy'
    have hActive := hMin (fun v : U ↦ y' v.1)
    rw [← hy'Eq] at hActive
    rw [addObj_eq_activeSum_add_inactiveSum A varSupp term U y,
      addObj_eq_activeSum_add_inactiveSum A varSupp term U y',
      inactiveSum_eq_of_eq_outside hDep hEq,
      inactiveSum_eq_of_eq_outside hDep hy']
    exact add_le_add hActive le_rfl
  · intro hGlob z
    have hzEq : ∀ v ∉ U, patchAssign x U z v = x v :=
      fun v hv ↦ patchAssign_of_notMem x U z hv
    have hObj := hGlob (patchAssign x U z) hzEq
    rw [addObj_eq_activeSum_add_inactiveSum A varSupp term U y,
      addObj_eq_activeSum_add_inactiveSum A varSupp term U (patchAssign x U z),
      inactiveSum_eq_of_eq_outside hDep hEq,
      inactiveSum_eq_of_eq_outside hDep hzEq] at hObj
    exact le_of_add_le_add_right hObj

/-- Zero-residual optimality certificate: `unionResidual A varSupp term U x = 0` iff no move
confined to `U` can strictly improve `addObj A term x`. -/
theorem unionResidual_eq_zero_iff {A : Finset α} {varSupp : α → Finset V}
    {term : α → (∀ v, X v) → R} (hDep : DependsOn A varSupp term) {U : Finset V}
    {x : ∀ v, X v} :
    unionResidual A varSupp term U x = 0 ↔
      ∀ y : ∀ v, X v, (∀ v ∉ U, y v = x v) → addObj A term x ≤ addObj A term y := by
  have hSelf := obj_sub_eq_unionResidual_iff_forall_obj_le hDep (U := U) (x := x) (y := x)
    (fun _ _ ↦ rfl)
  rw [sub_self, eq_comm] at hSelf
  exact hSelf

end UnionResidualProps

end Locality

/-! ### Non-vacuity and `[Nontrivial]` witnesses on `Fin 2 → Fin 2` -/

section Witnesses

/-- Two-variable anti-ferromagnetic conflict objective on `Fin 2 → Fin 2`: `1` if `x 0 = x 1` and
`0` otherwise. -/
private def witnessConflictObj (x : Fin 2 → Fin 2) : ℕ :=
  if x 0 = x 1 then 1 else 0

/-- Two-solver family on `Fin 2 → Fin 2`: solver `0` flips coordinate `0`, while solver `1` flips
both coordinates simultaneously (a global tie-preserving symmetry). -/
private def witnessTieSolvers : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2)
  | ⟨0, _⟩, x => fun j ↦ if j = 0 then 1 - x 0 else x j
  | ⟨1, _⟩, x => fun j ↦ 1 - x j

/-- Tie-acceptance genuinely moves the assignment `(0, 1)` to `(1, 0)` at equal objective `0`. -/
private theorem acceptIfNotWorse_witness_tie_moves :
    let x₁ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 0 else 1
    let x₂ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 1 else 0
    acceptIfNotWorse witnessConflictObj x₁ x₂ = x₂ ∧ x₂ ≠ x₁ := by
  refine ⟨acceptIfNotWorse_of_le (by decide), ?_⟩
  intro hEq
  have h0 : (1 : Fin 2) = 0 := congrFun hEq 0
  exact absurd h0 (by decide)

private lemma nonWorseningSweep_witness_zero :
    nonWorseningSweep witnessConflictObj witnessTieSolvers (fun _ ↦ 0) =
      fun j ↦ if j = 0 then 0 else 1 := by
  rw [nonWorseningSweep_def]
  have h1 : nonWorseningStepState witnessConflictObj witnessTieSolvers (fun _ ↦ 0) 1 =
      fun j ↦ if j = 0 then 1 else 0 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, nonWorseningStepState_succ,
      Fin.castSucc_zero, nonWorseningStepState_zero, acceptIfNotWorse_of_le (by decide)]
    funext j
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ => simp [witnessTieSolvers]
  have h2 : nonWorseningStepState witnessConflictObj witnessTieSolvers (fun _ ↦ 0) 2 =
      fun j ↦ if j = 0 then 0 else 1 := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, nonWorseningStepState_succ,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, h1, acceptIfNotWorse_of_le (by decide)]
    funext j
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ => simp [witnessTieSolvers]
  exact h2

private lemma nonWorseningSweep_witness_one :
    let x₁ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 0 else 1
    nonWorseningSweep witnessConflictObj witnessTieSolvers x₁ =
      fun j ↦ if j = 0 then 1 else 0 := by
  intro x₁
  rw [nonWorseningSweep_def]
  have h1 : nonWorseningStepState witnessConflictObj witnessTieSolvers x₁ 1 = x₁ := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, nonWorseningStepState_succ,
      Fin.castSucc_zero, nonWorseningStepState_zero, acceptIfNotWorse_of_not_le (by decide)]
  have h2 : nonWorseningStepState witnessConflictObj witnessTieSolvers x₁ 2 =
      fun j ↦ if j = 0 then 1 else 0 := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, nonWorseningStepState_succ,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, h1, acceptIfNotWorse_of_le (by decide)]
    funext j
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ => simp [witnessTieSolvers, x₁]
  exact h2

/-- Starting from `x₀ = (0, 0)`, `nonWorseningLoop` converges in `1 ≤ witnessConflictObj x₀`
productive sweep while its terminal sweep moves `x₁ = (0, 1)` to `x₂ = (1, 0)` by tie
acceptance. -/
private theorem witness_nonWorseningLoop_tie_moves_and_converges :
    let x₀ : Fin 2 → Fin 2 := fun _ ↦ 0
    let x₁ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 0 else 1
    let x₂ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 1 else 0
    (nonWorseningLoop witnessConflictObj witnessTieSolvers 2 x₀).1 = true ∧
      (nonWorseningLoop witnessConflictObj witnessTieSolvers 2 x₀).2.1 ≤
        witnessConflictObj x₀ ∧
      (nonWorseningLoop witnessConflictObj witnessTieSolvers 2 x₀).2.2 = x₂ ∧
      x₂ ≠ x₁ := by
  intro x₀ x₁ x₂
  have hStep0 : witnessConflictObj (nonWorseningSweep witnessConflictObj witnessTieSolvers x₀) <
      witnessConflictObj x₀ := by
    rw [nonWorseningSweep_witness_zero]
    decide
  have hStep1 :
      ¬ witnessConflictObj (nonWorseningSweep witnessConflictObj witnessTieSolvers x₁) <
        witnessConflictObj x₁ := by
    rw [nonWorseningSweep_witness_one]
    decide
  have hLoop : nonWorseningLoop witnessConflictObj witnessTieSolvers 2 x₀ = (true, 1, x₂) := by
    rw [nonWorseningLoop_succ_of_lt _ _ 1 hStep0, nonWorseningSweep_witness_zero]
    rw [nonWorseningLoop_succ_of_not_lt _ _ 0 hStep1, nonWorseningSweep_witness_one]
  refine ⟨by rw [hLoop], by rw [hLoop]; decide, by rw [hLoop], ?_⟩
  intro hEq
  exact absurd (congrFun hEq 0) (by decide)

/-- Single-term integer conflict objective on `Fin 2 → Fin 2`. -/
private def witnessIntTerm (_ : Unit) (x : Fin 2 → Fin 2) : ℤ :=
  if x 0 = x 1 then 1 else 0

private lemma witnessIntTerm_dependsOn :
    DependsOn (Finset.univ : Finset Unit) (fun _ ↦ Finset.univ) witnessIntTerm :=
  fun _ _ x y hEq ↦ by
    simp [witnessIntTerm, hEq 0 (Finset.mem_univ _), hEq 1 (Finset.mem_univ _)]

/-- Vanishing residual witness on `Fin 2 → Fin 2`: at `(0, 1)`, no change on `{0}` can improve
`addObj`. -/
private theorem witness_unionResidual_eq_zero :
    let x₁ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 0 else 1
    unionResidual (Finset.univ : Finset Unit) (fun _ ↦ Finset.univ) witnessIntTerm
      ({0} : Finset (Fin 2)) x₁ = 0 := by
  intro x₁
  rw [unionResidual_eq_zero_iff witnessIntTerm_dependsOn]
  intro y _
  simp only [addObj_def, Finset.univ_unique, Finset.sum_singleton, witnessIntTerm]
  have hx₁ : x₁ 0 ≠ x₁ 1 := by decide
  simp only [hx₁, ↓reduceIte]
  split_ifs <;> omega

/-- Positive residual witness on `Fin 2 → Fin 2`: at `(0, 0)`, changing coordinate `0` strictly
reduces `addObj`, so `unionResidual > 0`. -/
private theorem witness_unionResidual_pos :
    let x₀ : Fin 2 → Fin 2 := fun _ ↦ 0
    0 < unionResidual (Finset.univ : Finset Unit) (fun _ ↦ Finset.univ) witnessIntTerm
      ({0} : Finset (Fin 2)) x₀ := by
  intro x₀
  let y : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 1 else 0
  have hyEq : ∀ v ∉ ({0} : Finset (Fin 2)), y v = x₀ v := by
    intro v hv
    match v with
    | ⟨0, _⟩ => exact absurd (Finset.mem_singleton_self 0) hv
    | ⟨1, _⟩ => rfl
  have hBound := obj_sub_le_unionResidual witnessIntTerm_dependsOn hyEq
  have hDiff : (1 : ℤ) ≤
      addObj (Finset.univ : Finset Unit) witnessIntTerm x₀ -
      addObj (Finset.univ : Finset Unit) witnessIntTerm y := by
    simp [addObj_def, witnessIntTerm, x₀, y]
  omega

end Witnesses

end PaperLib.Optimization.ManyBodyExpansion
