module

public import PaperLib.Logic.ProofTheory.MilnerGuardedEquations

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# Standard Guarded Linear Equation Systems for Process Expressions

Building on `PaperLib.Logic.ProofTheory.MilnerGuardedEquations`, this module formalizes
standard guarded finite systems of linear recursion equations (`StandardEqSet A n`) over
regular recursion process expressions (`PaperLib.RecursionExpr.RecExpr A`) (Milner 1984,
Theorems 5.3--5.7):

- Right-associated finite list sums (`sumList`), standard guarded linear equation systems
  (`StandardEqSet`), automatic guardedness (`isGuardedSystem_toRhs`, `isGuarded_toRhs`),
  closed action-sum characterization, and finite-state rooted chart correspondence
  (`StandardEqSet.toChart`, `toChart_labeledBisimilar`).
- **Milner's Unique Solution Theorem for Standard Guarded Systems**
  (`StandardEqSet.unique_solution`, `StandardEqSet.unique_solution_at`).
- **Equational Representation Theorem** (`exists_standardEqSystem_of_isGuarded`,
  `exists_isGuarded_standardEqSystem_milnerRecMinSystem`,
  `exists_isGuarded_standardEqSystem_milnerRecSystem`,
  `exists_standardEqSystem_milnerRecSystem`, `exists_closed_standardEqSystem_of_isClosed`): every
  process expression is provably equal to a guarded expression that provably satisfies a standard
  guarded finite system of linear recursion equations (closed whenever the expression is closed).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ProofTheory.EquationalSystem.sumList`: right-associated finite sum of process
  expressions.
- `PaperLib.ProofTheory.EquationalSystem.StandardEqSet`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.actionSum`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.freeVarSum`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.toRhs`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.IsClosedAt`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.IsClosed`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.toChart`: standard guarded finite
  systems of linear recursion equations and induced finite-state rooted charts.

## Main results

- `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.isGuardedSystem_toRhs`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.isGuarded_toRhs`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.provablySatisfies_iff_of_isClosed`:
  automatic guardedness and closed action-sum characterization.
- `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.unique_solution`,
  `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.unique_solution_at`: Milner's Unique
  Solution Theorem for standard guarded linear equation systems (Milner 1984, Theorem 5.7).
- `PaperLib.ProofTheory.EquationalSystem.StandardEqSet.toChart_labeledBisimilar`:
  strong bisimulation adequacy between closed standard guarded systems and their induced charts.
- `PaperLib.ProofTheory.EquationalSystem.exists_standardEqSystem_of_isGuarded`,
  `PaperLib.ProofTheory.EquationalSystem.exists_isGuarded_standardEqSystem_milnerRecMinSystem`,
  `PaperLib.ProofTheory.EquationalSystem.exists_isGuarded_standardEqSystem_milnerRecSystem`,
  `PaperLib.ProofTheory.EquationalSystem.exists_standardEqSystem_milnerRecMinSystem`,
  `PaperLib.ProofTheory.EquationalSystem.exists_standardEqSystem_milnerRecSystem`,
  `PaperLib.ProofTheory.EquationalSystem.exists_closed_standardEqSystem_of_isClosed`: every
  process expression is provably equal to a guarded expression provably satisfying a standard
  guarded finite system of linear recursion equations (Milner 1984, Theorems 5.3--5.6).

## References

* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
* Robin Milner, *Communication and Concurrency*, Prentice Hall, 1989, ISBN `978-0-13-115007-2`.
-/

public section

namespace PaperLib

universe u

namespace ProofTheory.EquationalSystem

open RecursionExpr

/-! ### 1. Private Equational Derivation Helpers -/

section Helpers

private lemma deriv_min_refl {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) e e :=
  Derivable.rule (R := recReflRule A) (prems := Fin.elim0) (by simp)
    ((recReflRule_iff _ _).mpr ⟨e, rfl⟩) (fun i ↦ Fin.elim0 i)

private lemma deriv_min_symm {A : Type u} {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecMinSystem A) e₁ e₂) :
    Derivable (milnerRecMinSystem A) e₂ e₁ :=
  Derivable.rule (R := recSymmRule A) (prems := fun _ ↦ (e₁, e₂)) (by simp)
    ((recSymmRule_iff _ _).mpr ⟨e₁, e₂, rfl, rfl⟩) (fun _ ↦ h)

private lemma deriv_min_trans {A : Type u} {e₁ e₂ e₃ : RecExpr A}
    (h₁ : Derivable (milnerRecMinSystem A) e₁ e₂)
    (h₂ : Derivable (milnerRecMinSystem A) e₂ e₃) :
    Derivable (milnerRecMinSystem A) e₁ e₃ :=
  Derivable.rule (R := recTransRule A) (by simp)
    (prems := fun i ↦ match i with | ⟨0, _⟩ => (e₁, e₂) | ⟨1, _⟩ => (e₂, e₃))
    ((recTransRule_iff _ _).mpr ⟨e₁, e₂, e₃, rfl, rfl, rfl⟩)
    (fun i ↦ match i with | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂)

private lemma deriv_min_cxt {A : Type u} (c : RecContext A) {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecMinSystem A) e₁ e₂) :
    Derivable (milnerRecMinSystem A) (c.plug e₁) (c.plug e₂) :=
  Derivable.rule (R := recCxtRule A) (prems := fun _ ↦ (e₁, e₂)) (by simp)
    ((recCxtRule_iff _ _).mpr ⟨c, e₁, e₂, rfl, rfl⟩) (fun _ ↦ h)

private lemma deriv_min_sum_congr {A : Type u} {e₁ e₂ f₁ f₂ : RecExpr A}
    (he : Derivable (milnerRecMinSystem A) e₁ e₂)
    (hf : Derivable (milnerRecMinSystem A) f₁ f₂) :
    Derivable (milnerRecMinSystem A) (.sum e₁ f₁) (.sum e₂ f₂) :=
  deriv_min_trans (deriv_min_cxt (.sumL .hole f₁) he) (deriv_min_cxt (.sumR e₂ .hole) hf)

private lemma deriv_min_sum_assoc {A : Type u} (e₁ e₂ e₃ : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum (.sum e₁ e₂) e₃) (.sum e₁ (.sum e₂ e₃)) :=
  Derivable.ax (by
    rw [milnerRecMinSystem_axioms, mem_milnerRecAxioms_iff]
    exact Or.inl ⟨e₁, e₂, e₃, rfl⟩)

private lemma deriv_min_sum_comm {A : Type u} (e₁ e₂ : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum e₁ e₂) (.sum e₂ e₁) :=
  Derivable.ax (by
    rw [milnerRecMinSystem_axioms, mem_milnerRecAxioms_iff]
    exact Or.inr (Or.inl ⟨e₁, e₂, rfl⟩))

private lemma deriv_min_sum_idem {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum e e) e :=
  Derivable.ax (by
    rw [milnerRecMinSystem_axioms, mem_milnerRecAxioms_iff]
    exact Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))

private lemma deriv_min_sum_nil {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum e .nil) e :=
  Derivable.ax (by
    rw [milnerRecMinSystem_axioms, mem_milnerRecAxioms_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩))))

private lemma deriv_min_mu_unfold {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.mu e) (e.subst0 (.mu e)) :=
  Derivable.ax (by
    rw [milnerRecMinSystem_axioms, mem_milnerRecAxioms_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))))

private lemma deriv_sys_trans {A : Type u} {e₁ e₂ e₃ : RecExpr A}
    (h₁ : Derivable (milnerRecSystem A) e₁ e₂)
    (h₂ : Derivable (milnerRecSystem A) e₂ e₃) :
    Derivable (milnerRecSystem A) e₁ e₃ :=
  Derivable.rule (R := recTransRule A) (by simp)
    (prems := fun i ↦ match i with | ⟨0, _⟩ => (e₁, e₂) | ⟨1, _⟩ => (e₂, e₃))
    ((recTransRule_iff _ _).mpr ⟨e₁, e₂, e₃, rfl, rfl, rfl⟩)
    (fun i ↦ match i with | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂)

private lemma deriv_min_sum_left_absorb {A : Type u} (a b : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum a (.sum a b)) (.sum a b) :=
  deriv_min_trans (deriv_min_symm (deriv_min_sum_assoc a a b))
    (deriv_min_cxt (.sumL .hole b) (deriv_min_sum_idem a))

private lemma deriv_min_sum_swap_left {A : Type u} (a b c : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum a (.sum b c)) (.sum b (.sum a c)) :=
  deriv_min_trans (deriv_min_symm (deriv_min_sum_assoc a b c))
    (deriv_min_trans (deriv_min_cxt (.sumL .hole c) (deriv_min_sum_comm a b))
      (deriv_min_sum_assoc b a c))

private lemma deriv_min_sum_interchange {A : Type u} (a b c d : RecExpr A) :
    Derivable (milnerRecMinSystem A)
      (.sum (.sum a b) (.sum c d)) (.sum (.sum a c) (.sum b d)) := by
  have h1 := deriv_min_sum_assoc a b (.sum c d)
  have h2 := deriv_min_cxt (.sumR a .hole) (deriv_min_sum_swap_left b c d)
  have h3 := deriv_min_symm (deriv_min_sum_assoc a c (.sum b d))
  exact deriv_min_trans h1 (deriv_min_trans h2 h3)

private lemma deriv_min_sum_rearrange {A : Type u} (a b c d : RecExpr A) :
    Derivable (milnerRecMinSystem A)
      (.sum a (.sum (.sum b c) d)) (.sum (.sum a b) (.sum d c)) := by
  have h1 := deriv_min_cxt (.sumR a .hole) (deriv_min_sum_assoc b c d)
  have h2 := deriv_min_symm (deriv_min_sum_assoc a b (.sum c d))
  have h3 := deriv_min_cxt (.sumR (.sum a b) .hole) (deriv_min_sum_comm c d)
  exact deriv_min_trans h1 (deriv_min_trans h2 h3)

end Helpers

/-! ### 2. Finite Sums, Standard Guarded Linear Equation Systems, and Charts -/

section StandardSystems

/-- Right-associated finite sum of a list of process expressions (`[] ↦ 0`, `e :: es ↦ e + sum es`).
-/
@[expose] def sumList {A : Type u} : List (RecExpr A) → RecExpr A
  | [] => .nil
  | e :: es => .sum e (sumList es)

lemma sumList_def {A : Type u} (es : List (RecExpr A)) :
    sumList es = match es with | [] => .nil | e :: tl => .sum e (sumList tl) := by
  cases es <;> rfl

@[simp, grind =] theorem sumList_nil {A : Type u} : sumList ([] : List (RecExpr A)) = .nil := rfl

@[simp, grind =] theorem sumList_cons {A : Type u} (e : RecExpr A) (es : List (RecExpr A)) :
    sumList (e :: es) = .sum e (sumList es) := rfl

theorem sumList_subst {A : Type u} (σ : Nat → RecExpr A) :
    ∀ es : List (RecExpr A), (sumList es).subst σ = sumList (es.map (·.subst σ))
  | [] => rfl
  | e :: es => by
    simp only [sumList_cons, RecExpr.subst_sum, List.map_cons, sumList_subst σ es]

theorem isGuardedAt_sumList_iff {A : Type u} (k : Nat) :
    ∀ es : List (RecExpr A), (sumList es).IsGuardedAt k ↔ ∀ e ∈ es, e.IsGuardedAt k
  | [] => by simp
  | e :: es => by
    rw [sumList_cons, RecExpr.isGuardedAt_sum, isGuardedAt_sumList_iff k es]
    simp

theorem isGuarded_sumList_iff {A : Type u} :
    ∀ es : List (RecExpr A), (sumList es).IsGuarded ↔ ∀ e ∈ es, e.IsGuarded
  | [] => by simp
  | e :: es => by
    rw [sumList_cons, RecExpr.isGuarded_sum, isGuarded_sumList_iff es]
    simp

theorem isClosedAt_sumList_iff {A : Type u} (d : Nat) :
    ∀ es : List (RecExpr A), (sumList es).IsClosedAt d ↔ ∀ e ∈ es, e.IsClosedAt d
  | [] => by simp
  | e :: es => by
    rw [sumList_cons, RecExpr.isClosedAt_sum, isClosedAt_sumList_iff d es]
    simp

theorem derivable_milnerRecMinSystem_sumList_append {A : Type u} :
    ∀ l₁ l₂ : List (RecExpr A),
      Derivable (milnerRecMinSystem A) (sumList (l₁ ++ l₂)) (.sum (sumList l₁) (sumList l₂))
  | [], l₂ => deriv_min_symm (derivable_milnerRecMinSystem_nil_sum (sumList l₂))
  | e :: l₁, l₂ => by
    simp only [List.cons_append, sumList_cons]
    have h1 := deriv_min_cxt (.sumR e .hole) (derivable_milnerRecMinSystem_sumList_append l₁ l₂)
    have h2 := deriv_min_symm (deriv_min_sum_assoc e (sumList l₁) (sumList l₂))
    exact deriv_min_trans h1 h2

theorem step_sumList_iff {A : Type u} {a : A} {r : RecExpr A} :
    ∀ es : List (RecExpr A), Step (sumList es) a r ↔ ∃ e ∈ es, Step e a r
  | [] => by
    constructor
    · intro h; cases h
    · rintro ⟨_, hmem, _⟩; cases hmem
  | e :: es => by
    constructor
    · intro h
      cases h with
      | sumL hl => exact ⟨e, List.mem_cons_self, hl⟩
      | sumR hr =>
        obtain ⟨e', he', hstep⟩ := (step_sumList_iff es).mp hr
        exact ⟨e', List.mem_cons_of_mem e he', hstep⟩
    · rintro ⟨e', he', hstep⟩
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact Step.sumL hstep
      · exact Step.sumR ((step_sumList_iff es).mpr ⟨e', hmem, hstep⟩)

/-- A standard guarded finite system of linear recursion equations in `n` unknowns over action
alphabet `A` (Milner 1984, Section 5): each equation `i : Fin n` has action-guarded terms
`a · X_j` indexed by `transitions i` and free parameter variables `Y_k` (encoded as `var (n + k)`)
indexed by `freeVars i`. -/
@[ext]
structure StandardEqSet (A : Type u) (n : Nat) : Type u where
  /-- Guarded action-prefixed transitions `(a, j)` representing summands `a · X_j`. -/
  transitions : Fin n → List (A × Fin n)
  /-- Free parameter variable indices `k` representing summands `Y_k = var (n + k)`. -/
  freeVars : Fin n → List Nat

namespace StandardEqSet

variable {A : Type u} {n : Nat}

/-- Action-prefixed sum part of the `i`-th equation of `S`. -/
@[expose] def actionSum (S : StandardEqSet A n) (i : Fin n) : RecExpr A :=
  sumList ((S.transitions i).map fun (a, j) ↦ .pre a (.var j.val))

lemma actionSum_def (S : StandardEqSet A n) (i : Fin n) :
    S.actionSum i = sumList ((S.transitions i).map fun (a, j) ↦ .pre a (.var j.val)) := rfl

/-- Free-parameter variable sum part of the `i`-th equation of `S`. -/
@[expose] def freeVarSum (S : StandardEqSet A n) (i : Fin n) : RecExpr A :=
  sumList ((S.freeVars i).map fun k ↦ .var (n + k))

lemma freeVarSum_def (S : StandardEqSet A n) (i : Fin n) :
    S.freeVarSum i = sumList ((S.freeVars i).map fun k ↦ .var (n + k)) := rfl

/-- Full right-hand side expression of the `i`-th equation of `S`. -/
@[expose] def toRhs (S : StandardEqSet A n) (i : Fin n) : RecExpr A :=
  .sum (S.actionSum i) (S.freeVarSum i)

lemma toRhs_def (S : StandardEqSet A n) (i : Fin n) :
    S.toRhs i = .sum (S.actionSum i) (S.freeVarSum i) := rfl

@[simp, grind =] theorem actionSum_subst_evalSubst (S : StandardEqSet A n)
    (sol : Fin n → RecExpr A) (i : Fin n) :
    (S.actionSum i).subst (evalSubst sol) =
      sumList ((S.transitions i).map fun (a, j) ↦ .pre a (sol j)) := by
  rw [actionSum, sumList_subst, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro p _
  rcases p with ⟨a, j⟩
  simp

@[simp, grind =] theorem freeVarSum_subst_evalSubst (S : StandardEqSet A n)
    (sol : Fin n → RecExpr A) (i : Fin n) :
    (S.freeVarSum i).subst (evalSubst sol) =
      sumList ((S.freeVars i).map RecExpr.var) := by
  rw [freeVarSum, sumList_subst, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro k _
  simp

@[simp, grind =] theorem toRhs_subst_evalSubst (S : StandardEqSet A n)
    (sol : Fin n → RecExpr A) (i : Fin n) :
    (S.toRhs i).subst (evalSubst sol) =
      .sum (sumList ((S.transitions i).map fun (a, j) ↦ .pre a (sol j)))
        (sumList ((S.freeVars i).map RecExpr.var)) := by
  rw [toRhs, RecExpr.subst_sum, actionSum_subst_evalSubst, freeVarSum_subst_evalSubst]

/-- Every standard linear equation system is automatically guarded in all unknowns. -/
theorem isGuardedSystem_toRhs (S : StandardEqSet A n) : IsGuardedSystem S.toRhs := by
  intro i j
  rw [toRhs, RecExpr.isGuardedAt_sum]
  constructor
  · rw [actionSum, isGuardedAt_sumList_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨⟨a, m⟩, _, rfl⟩
    trivial
  · rw [freeVarSum, isGuardedAt_sumList_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨k, _, rfl⟩
    rw [RecExpr.isGuardedAt_var]
    omega

/-- Every right-hand side of a standard linear equation system is syntactically guarded. -/
theorem isGuarded_toRhs (S : StandardEqSet A n) (i : Fin n) : (S.toRhs i).IsGuarded := by
  rw [toRhs, RecExpr.isGuarded_sum]
  constructor
  · rw [actionSum, isGuarded_sumList_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨⟨a, m⟩, _, rfl⟩
    trivial
  · rw [freeVarSum, isGuarded_sumList_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨k, _, rfl⟩
    trivial

/-- Parameter-level closedness of a standard equation system. -/
@[expose] def IsClosedAt (d : Nat) (S : StandardEqSet A n) : Prop :=
  ∀ i : Fin n, ∀ k ∈ S.freeVars i, k < d

lemma isClosedAt_def (d : Nat) (S : StandardEqSet A n) :
    S.IsClosedAt d = ∀ i : Fin n, ∀ k ∈ S.freeVars i, k < d := rfl

lemma isClosedAt_iff {d : Nat} {S : StandardEqSet A n} :
    S.IsClosedAt d ↔ ∀ i : Fin n, ∀ k ∈ S.freeVars i, k < d := Iff.rfl

instance instDecidableIsClosedAt (d : Nat) (S : StandardEqSet A n) :
    Decidable (S.IsClosedAt d) :=
  inferInstanceAs (Decidable (∀ i : Fin n, ∀ k ∈ S.freeVars i, k < d))

/-- A standard equation system is closed when every equation has no free parameter variables. -/
@[expose] def IsClosed (S : StandardEqSet A n) : Prop :=
  ∀ i : Fin n, S.freeVars i = []

lemma isClosed_def (S : StandardEqSet A n) :
    S.IsClosed = ∀ i : Fin n, S.freeVars i = [] := rfl

lemma isClosed_iff {S : StandardEqSet A n} :
    S.IsClosed ↔ ∀ i : Fin n, S.freeVars i = [] := Iff.rfl

theorem isClosed_iff_isClosedAt_zero (S : StandardEqSet A n) :
    S.IsClosed ↔ S.IsClosedAt 0 := by
  constructor
  · intro h i k hk
    rw [h i] at hk
    cases hk
  · intro h i
    cases hv : S.freeVars i with
    | nil => rfl
    | cons k tl =>
      have hk := h i k (by rw [hv]; exact List.mem_cons_self)
      omega

instance instDecidableIsClosed (S : StandardEqSet A n) : Decidable S.IsClosed :=
  inferInstanceAs (Decidable (∀ i : Fin n, S.freeVars i = []))

theorem isClosedSystemAt_toRhs {d : Nat} {S : StandardEqSet A n} (h : S.IsClosedAt d) :
    IsClosedSystemAt d S.toRhs := by
  intro i
  rw [toRhs, RecExpr.isClosedAt_sum]
  constructor
  · rw [actionSum, isClosedAt_sumList_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨⟨a, m⟩, _, rfl⟩
    change m.val < n + d
    omega
  · rw [freeVarSum, isClosedAt_sumList_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
    change n + k < n + d
    have hkd := h i k hk
    omega

theorem isClosedSystem_toRhs {S : StandardEqSet A n} (h : S.IsClosed) :
    IsClosedSystem S.toRhs :=
  isClosedSystemAt_toRhs ((isClosed_iff_isClosedAt_zero S).mp h)

/-- For a closed standard equation system, provable satisfaction in `milnerRecMinSystem A` is
equivalent to matching the pure action-prefixed sum at every equation. -/
theorem provablySatisfies_min_iff_of_isClosed {S : StandardEqSet A n}
    (hclosed : S.IsClosed) (sol : Fin n → RecExpr A) :
    ProvablySatisfies (milnerRecMinSystem A) S.toRhs sol ↔
      ∀ i : Fin n, Derivable (milnerRecMinSystem A) (sol i)
        (sumList ((S.transitions i).map fun (a, j) ↦ .pre a (sol j))) := by
  constructor
  · intro hsat i
    have hi := hsat i
    rw [toRhs_subst_evalSubst, hclosed i, List.map_nil, sumList_nil] at hi
    exact deriv_min_trans hi (deriv_min_sum_nil _)
  · intro hact i
    rw [toRhs_subst_evalSubst, hclosed i, List.map_nil, sumList_nil]
    exact deriv_min_trans (hact i) (deriv_min_symm (deriv_min_sum_nil _))

/-- For a closed standard equation system, provable satisfaction in `milnerRecSystem A` is
equivalent to matching the pure action-prefixed sum at every equation. -/
theorem provablySatisfies_iff_of_isClosed {S : StandardEqSet A n}
    (hclosed : S.IsClosed) (sol : Fin n → RecExpr A) :
    ProvablySatisfies (milnerRecSystem A) S.toRhs sol ↔
      ∀ i : Fin n, Derivable (milnerRecSystem A) (sol i)
        (sumList ((S.transitions i).map fun (a, j) ↦ .pre a (sol j))) := by
  have hsub := milnerRecMinSystem_isSubsystem_milnerRecSystem A
  constructor
  · intro hsat i
    have hi := hsat i
    rw [toRhs_subst_evalSubst, hclosed i, List.map_nil, sumList_nil] at hi
    exact deriv_sys_trans hi ((deriv_min_sum_nil _).lift_subsystem hsub)
  · intro hact i
    rw [toRhs_subst_evalSubst, hclosed i, List.map_nil, sumList_nil]
    exact deriv_sys_trans (hact i)
      ((deriv_min_symm (deriv_min_sum_nil _)).lift_subsystem hsub)

/-- **Milner's Unique Solution Theorem for Standard Guarded Equation Systems** (Milner 1984,
Theorem 5.7): any two solution vectors provably satisfying the same standard guarded linear
equation system in `milnerRecSystem A` are provably equal componentwise. -/
theorem unique_solution (S : StandardEqSet A n) {sol₁ sol₂ : Fin n → RecExpr A}
    (hsat₁ : ProvablySatisfies (milnerRecSystem A) S.toRhs sol₁)
    (hsat₂ : ProvablySatisfies (milnerRecSystem A) S.toRhs sol₂)
    (i : Fin n) :
    Derivable (milnerRecSystem A) (sol₁ i) (sol₂ i) :=
  derivable_milnerRecSystem_unique_solution S.isGuardedSystem_toRhs hsat₁ hsat₂ i

/-- Expression-level Unique Solution Theorem for standard guarded equation systems: any two
expressions provably satisfying the same `StandardEqSet` at index `i₀` are provably equal. -/
theorem unique_solution_at (S : StandardEqSet A n) {i₀ : Fin n} {e₁ e₂ : RecExpr A}
    (h₁ : ∃ sol₁ : Fin n → RecExpr A,
      sol₁ i₀ = e₁ ∧ ProvablySatisfies (milnerRecSystem A) S.toRhs sol₁)
    (h₂ : ∃ sol₂ : Fin n → RecExpr A,
      sol₂ i₀ = e₂ ∧ ProvablySatisfies (milnerRecSystem A) S.toRhs sol₂) :
    Derivable (milnerRecSystem A) e₁ e₂ :=
  derivable_milnerRecSystem_unique_solution_at S.isGuardedSystem_toRhs h₁ h₂

/-- Finite-state rooted chart induced by a nonempty standard guarded equation system
`S : StandardEqSet A (m + 1)`. -/
@[expose] def toChart {m : Nat} (S : StandardEqSet A (m + 1)) : Chart (Fin (m + 1)) A where
  start := 0
  trans a := { p | (a, Prod.snd p) ∈ S.transitions (Prod.fst p) }
  finiteStates := inferInstance
  finiteTrans := by
    let proj :
        { t : Fin (m + 1) × A × Fin (m + 1) //
          (Prod.fst (Prod.snd t), Prod.snd (Prod.snd t)) ∈ S.transitions (Prod.fst t) } →
        Σ i : Fin (m + 1), Fin (S.transitions i).length := fun ⟨⟨i, a, j⟩, hmem⟩ ↦
      ⟨i, Classical.choose (List.mem_iff_get.mp hmem)⟩
    refine Finite.of_injective proj ?_
    rintro ⟨⟨i₁, a₁, j₁⟩, h₁⟩ ⟨⟨i₂, a₂, j₂⟩, h₂⟩ heq
    have hi : i₁ = i₂ := congrArg Sigma.fst heq
    subst hi
    have hidx : Classical.choose (List.mem_iff_get.mp h₁) =
        Classical.choose (List.mem_iff_get.mp h₂) := by
      simpa [proj] using heq
    have hget₁ : (S.transitions i₁).get (Classical.choose (List.mem_iff_get.mp h₁)) = (a₁, j₁) :=
      Classical.choose_spec (List.mem_iff_get.mp h₁)
    have hget₂ : (S.transitions i₁).get (Classical.choose (List.mem_iff_get.mp h₂)) = (a₂, j₂) :=
      Classical.choose_spec (List.mem_iff_get.mp h₂)
    have hpair : (a₁, j₁) = (a₂, j₂) := by rw [← hget₁, ← hget₂, hidx]
    injection hpair with ha hj
    subst ha; subst hj
    rfl

@[simp] theorem toChart_start {m : Nat} (S : StandardEqSet A (m + 1)) :
    S.toChart.start = 0 := rfl

@[simp, grind =] theorem mem_toChart_trans_iff {m : Nat} (S : StandardEqSet A (m + 1))
    (a : A) {i j : Fin (m + 1)} :
    (i, j) ∈ S.toChart.trans a ↔ (a, j) ∈ S.transitions i := Iff.rfl

/-- Chart adequacy for closed standard guarded equation systems: if `S` is closed and `sol` is a
closed tuple provably satisfying `S` in `milnerRecSystem A`, then each state `i` of `S.toChart`
is strongly bisimilar to `sol i` in `stepLTS`. -/
theorem toChart_labeledBisimilar {m : Nat} {S : StandardEqSet A (m + 1)}
    (hS : S.IsClosed) {sol : Fin (m + 1) → RecExpr A}
    (hsol : ∀ i : Fin (m + 1), (sol i).IsClosed)
    (hsat : ProvablySatisfies (milnerRecSystem A) S.toRhs sol) (i : Fin (m + 1)) :
    SetRel.LabeledBisimilar S.toChart.trans i stepLTS (sol i) := by
  have hact := (provablySatisfies_iff_of_isClosed hS sol).mp hsat
  have hbisim_eq : ∀ j : Fin (m + 1),
      ClosedBisim (sol j) (sumList ((S.transitions j).map fun (a, k) ↦ .pre a (sol k))) := by
    intro j
    have hAc : (sumList ((S.transitions j).map fun (a, k) ↦ .pre a (sol k))).IsClosed := by
      rw [RecExpr.isClosed_iff, isClosedAt_sumList_iff]
      intro e he
      rcases List.mem_map.mp he with ⟨⟨a, k⟩, _, rfl⟩
      exact hsol k
    exact closedBisim_of_derivable_milnerRecSystem (hsol j) hAc (hact j)
  refine ⟨{ p : Fin (m + 1) × RecExpr A | ClosedBisim (sol (Prod.fst p)) (Prod.snd p) },
    ⟨?_, ?_⟩, ClosedBisim.refl (sol i)⟩
  · rintro u e hR a u' hstep
    change ClosedBisim (sol u) e at hR
    have hmem : (a, u') ∈ S.transitions u := hstep
    have hstepA :
        Step (sumList ((S.transitions u).map fun (b, k) ↦ .pre b (sol k))) a (sol u') := by
      rw [step_sumList_iff]
      exact ⟨.pre a (sol u'), List.mem_map.mpr ⟨(a, u'), hmem, rfl⟩, Step.pre a (sol u')⟩
    have hbisA : ClosedBisim (sumList ((S.transitions u).map fun (b, k) ↦ .pre b (sol k))) e :=
      (hbisim_eq u).symm.trans hR
    obtain ⟨e', he'step, he'bis⟩ := hbisA.step hstepA
    exact ⟨e', (mem_stepLTS_iff).mpr he'step, he'bis⟩
  · rintro e u hR a e' hstep
    change ClosedBisim (sol u) e at hR
    have hbisA : ClosedBisim e (sumList ((S.transitions u).map fun (b, k) ↦ .pre b (sol k))) :=
      hR.symm.trans (hbisim_eq u)
    obtain ⟨r, hrstep, hrbis⟩ := hbisA.step ((mem_stepLTS_iff).mp hstep)
    rw [step_sumList_iff] at hrstep
    rcases hrstep with ⟨t, ht, htstep⟩
    rcases List.mem_map.mp ht with ⟨⟨b, k⟩, hmem, rfl⟩
    cases htstep
    exact ⟨k, hmem, hrbis.symm⟩

end StandardEqSet

end StandardSystems

/-! ### 3. Standard Guarded Systems for All Process Expressions -/

section ExpressionRepresentation

private def shiftFree : List Nat → List Nat
  | [] => []
  | 0 :: tl => shiftFree tl
  | (m + 1) :: tl => m :: shiftFree tl

private lemma mem_shiftFree_iff {vs : List Nat} {m : Nat} :
    m ∈ shiftFree vs ↔ m + 1 ∈ vs := by
  induction vs with
  | nil => simp [shiftFree]
  | cons k tl ih =>
    cases k with
    | zero =>
      simp only [shiftFree, List.mem_cons, Nat.succ_ne_zero, false_or]
      exact ih
    | succ r =>
      simp only [shiftFree, List.mem_cons, Nat.succ.injEq, ih]

private lemma map_subst0_var_of_not_mem {A : Type u} (u : RecExpr A) :
    ∀ {vs : List Nat}, 0 ∉ vs →
      vs.map (fun k ↦ (RecExpr.var k).subst0 u) = (shiftFree vs).map RecExpr.var
  | [], _ => rfl
  | 0 :: _, h => absurd List.mem_cons_self h
  | (m + 1) :: tl, h => by
    have htl : 0 ∉ tl := fun hm ↦ h (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, RecExpr.subst0_var_succ, shiftFree]
    exact congrArg (RecExpr.var m :: ·) (map_subst0_var_of_not_mem u htl)

private lemma deriv_min_sumList_subst0_var_of_mem {A : Type u} (u : RecExpr A) :
    ∀ {vs : List Nat}, 0 ∈ vs →
      Derivable (milnerRecMinSystem A)
        (sumList (vs.map fun k ↦ (RecExpr.var k).subst0 u))
        (.sum u (sumList ((shiftFree vs).map RecExpr.var)))
  | [], h => by cases h
  | 0 :: tl, _ => by
    simp only [List.map_cons, RecExpr.subst0_var_zero, sumList_cons, shiftFree]
    by_cases htl : 0 ∈ tl
    · have ih := deriv_min_sumList_subst0_var_of_mem u htl
      exact deriv_min_trans (deriv_min_cxt (.sumR u .hole) ih)
        (deriv_min_sum_left_absorb u _)
    · rw [map_subst0_var_of_not_mem u htl]
      exact deriv_min_refl _
  | (m + 1) :: tl, h => by
    have htl : 0 ∈ tl := by
      rcases List.mem_cons.mp h with h0 | htl
      · exact absurd h0 (Nat.succ_ne_zero m).symm
      · exact htl
    have ih := deriv_min_sumList_subst0_var_of_mem u htl
    simp only [List.map_cons, RecExpr.subst0_var_succ, sumList_cons, shiftFree]
    exact deriv_min_trans (deriv_min_cxt (.sumR (.var m) .hole) ih)
      (deriv_min_sum_swap_left (.var m) u _)

/-- **Equational representation of guarded process expressions** (Milner 1984, Theorems 5.3--5.5):
every guarded expression `g : RecExpr A` provably satisfies (already in `milnerRecMinSystem A`) a
standard guarded finite system of linear recursion equations `S : StandardEqSet A (n + 1)` with
leading component `sol 0 = g`, guarded solution vector `sol`, guardedness preservation on leading
free variables, and closedness preservation at every level `d`. -/
theorem exists_standardEqSystem_of_isGuarded {A : Type u} :
    ∀ {g : RecExpr A}, g.IsGuarded →
      ∃ (n : Nat) (S : StandardEqSet A (n + 1)) (sol : Fin (n + 1) → RecExpr A),
        sol 0 = g ∧
        (∀ i : Fin (n + 1), (sol i).IsGuarded) ∧
        ProvablySatisfies (milnerRecMinSystem A) S.toRhs sol ∧
        (∀ k : Nat, g.IsGuardedAt k → k ∉ S.freeVars 0) ∧
        (∀ d : Nat, g.IsClosedAt d → S.IsClosedAt d ∧ ∀ i : Fin (n + 1), (sol i).IsClosedAt d)
  | .nil, _ => by
    refine ⟨0, ⟨fun _ ↦ [], fun _ ↦ []⟩, fun _ ↦ .nil, rfl, fun _ ↦ trivial, ?_, ?_, ?_⟩
    · intro i
      simp only [StandardEqSet.toRhs_subst_evalSubst, List.map_nil, sumList_nil]
      exact deriv_min_symm (deriv_min_sum_nil .nil)
    · intro k _ hk; cases hk
    · intro d _; exact ⟨fun _ _ hk ↦ (by cases hk), fun _ ↦ trivial⟩
  | .var k, _ => by
    refine ⟨0, ⟨fun _ ↦ [], fun _ ↦ [k]⟩, fun _ ↦ .var k, rfl, fun _ ↦ trivial, ?_, ?_, ?_⟩
    · intro i
      simp only [StandardEqSet.toRhs_subst_evalSubst, List.map_nil, List.map_cons,
        sumList_nil, sumList_cons]
      have h1 := deriv_min_symm (deriv_min_sum_nil (.var k : RecExpr A))
      have h2 := deriv_min_symm
        (derivable_milnerRecMinSystem_nil_sum (.sum (.var k : RecExpr A) .nil))
      exact deriv_min_trans h1 h2
    · intro m hm hmem
      rcases List.mem_singleton.mp hmem with rfl
      exact hm rfl
    · intro d hd
      refine ⟨fun _ m hm ↦ ?_, fun _ ↦ hd⟩
      rcases List.mem_singleton.mp hm with rfl
      exact hd
  | .pre a g₁, hg => by
    obtain ⟨n₁, S₁, sol₁, hsol₁0, hsol₁G, hsat₁, _, hcl₁⟩ :=
      exists_standardEqSystem_of_isGuarded (g := g₁) hg
    let S : StandardEqSet A (n₁ + 2) :=
      { transitions := Fin.cases [(a, (0 : Fin (n₁ + 1)).succ)]
          (fun i ↦ (S₁.transitions i).map fun (b, j) ↦ (b, j.succ))
        freeVars := Fin.cases [] S₁.freeVars }
    let sol : Fin (n₁ + 2) → RecExpr A := Fin.cases (.pre a g₁) sol₁
    have hsol_succ : ∀ j : Fin (n₁ + 1), sol j.succ = sol₁ j := fun j ↦ Fin.cases_succ j
    refine ⟨n₁ + 1, S, sol, rfl, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.cases hg hsol₁G i
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [StandardEqSet.toRhs_subst_evalSubst]
        change Derivable (milnerRecMinSystem A) (.pre a g₁)
          (.sum (sumList [.pre a (sol (0 : Fin (n₁ + 1)).succ)]) (sumList []))
        rw [hsol_succ 0, hsol₁0, sumList_cons, sumList_nil]
        have h1 := deriv_min_symm (deriv_min_sum_nil (.pre a g₁))
        have h2 := deriv_min_symm (deriv_min_sum_nil (.sum (.pre a g₁) .nil))
        exact deriv_min_trans h1 h2
      · intro j
        have hj := hsat₁ j
        rw [StandardEqSet.toRhs_subst_evalSubst] at hj
        rw [StandardEqSet.toRhs_subst_evalSubst]
        change Derivable (milnerRecMinSystem A) (sol₁ j)
          (.sum (sumList (((S₁.transitions j).map fun (b, k) ↦ (b, k.succ)).map
              fun (b, k) ↦ RecExpr.pre b (sol k)))
            (sumList ((S₁.freeVars j).map RecExpr.var)))
        have hmap :
            (((S₁.transitions j).map fun (b, k) ↦ (b, k.succ)).map
              fun (b, k) ↦ RecExpr.pre b (sol k)) =
            (S₁.transitions j).map fun (b, k) ↦ RecExpr.pre b (sol₁ k) := by
          rw [List.map_map]
          refine List.map_congr_left ?_
          intro p _; rcases p with ⟨b, k⟩; exact congrArg (RecExpr.pre b) (hsol_succ k)
        rw [hmap]
        exact hj
    · intro k _ hk; cases hk
    · intro d hd
      obtain ⟨hS₁c, hsol₁c⟩ := hcl₁ d hd
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · intro k hk; cases hk
        · intro j k hk; exact hS₁c j k hk
      · intro i
        exact Fin.cases hd hsol₁c i
  | .sum g₁ g₂, ⟨hg₁, hg₂⟩ => by
    obtain ⟨n₁, S₁, sol₁, hsol₁0, hsol₁G, hsat₁, hfv₁, hcl₁⟩ :=
      exists_standardEqSystem_of_isGuarded hg₁
    obtain ⟨n₂, S₂, sol₂, hsol₂0, hsol₂G, hsat₂, hfv₂, hcl₂⟩ :=
      exists_standardEqSystem_of_isGuarded hg₂
    let m : Nat := (n₁ + 1) + (n₂ + 1)
    let inl : Fin (n₁ + 1) → Fin (m + 1) := fun i ↦ (Fin.castAdd (n₂ + 1) i).succ
    let inr : Fin (n₂ + 1) → Fin (m + 1) := fun j ↦ (Fin.natAdd (n₁ + 1) j).succ
    let S : StandardEqSet A (m + 1) :=
      { transitions := Fin.cases
          ((S₁.transitions 0).map (fun (a, i) ↦ (a, inl i)) ++
            (S₂.transitions 0).map (fun (a, j) ↦ (a, inr j)))
          (Fin.addCases
            (fun i ↦ (S₁.transitions i).map (fun (a, k) ↦ (a, inl k)))
            (fun j ↦ (S₂.transitions j).map (fun (a, k) ↦ (a, inr k))))
        freeVars := Fin.cases (S₁.freeVars 0 ++ S₂.freeVars 0)
          (Fin.addCases S₁.freeVars S₂.freeVars) }
    let sol : Fin (m + 1) → RecExpr A := Fin.cases (.sum g₁ g₂) (Fin.addCases sol₁ sol₂)
    have hsol_inl : ∀ i : Fin (n₁ + 1), sol (inl i) = sol₁ i := by
      intro i; simp [sol, inl]
    have hsol_inr : ∀ j : Fin (n₂ + 1), sol (inr j) = sol₂ j := by
      intro j; simp [sol, inr]
    have hmap_inl : ∀ l : List (A × Fin (n₁ + 1)),
        (l.map fun (a, i) ↦ (a, inl i)).map (fun (a, x) ↦ RecExpr.pre a (sol x)) =
          l.map (fun (a, i) ↦ RecExpr.pre a (sol₁ i)) := by
      intro l
      rw [List.map_map]
      refine List.map_congr_left ?_
      intro p _; rcases p with ⟨a, i⟩
      simp [hsol_inl]
    have hmap_inr : ∀ l : List (A × Fin (n₂ + 1)),
        (l.map fun (a, j) ↦ (a, inr j)).map (fun (a, x) ↦ RecExpr.pre a (sol x)) =
          l.map (fun (a, j) ↦ RecExpr.pre a (sol₂ j)) := by
      intro l
      rw [List.map_map]
      refine List.map_congr_left ?_
      intro p _; rcases p with ⟨a, j⟩
      simp [hsol_inr]
    refine ⟨m, S, sol, rfl, ?_, ?_, ?_, ?_⟩
    · intro x
      refine Fin.cases ⟨hg₁, hg₂⟩ ?_ x
      intro y
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) y
      · simpa [sol] using hsol₁G i
      · simpa [sol] using hsol₂G j
    · intro x
      refine Fin.cases ?_ ?_ x
      · simp only [sol, S, StandardEqSet.toRhs_subst_evalSubst, Fin.cases_zero,
          List.map_append, hmap_inl, hmap_inr]
        have h1 := hsat₁ 0
        have h2 := hsat₂ 0
        rw [hsol₁0, StandardEqSet.toRhs_subst_evalSubst] at h1
        rw [hsol₂0, StandardEqSet.toRhs_subst_evalSubst] at h2
        have hsum := deriv_min_sum_congr h1 h2
        have hint := deriv_min_sum_interchange
          (sumList ((S₁.transitions 0).map fun (a, i) ↦ .pre a (sol₁ i)))
          (sumList ((S₁.freeVars 0).map RecExpr.var))
          (sumList ((S₂.transitions 0).map fun (a, j) ↦ .pre a (sol₂ j)))
          (sumList ((S₂.freeVars 0).map RecExpr.var))
        have happA := deriv_min_symm (derivable_milnerRecMinSystem_sumList_append
          ((S₁.transitions 0).map fun (a, i) ↦ .pre a (sol₁ i))
          ((S₂.transitions 0).map fun (a, j) ↦ .pre a (sol₂ j)))
        have happV := deriv_min_symm (derivable_milnerRecMinSystem_sumList_append
          ((S₁.freeVars 0).map (RecExpr.var (A := A)))
          ((S₂.freeVars 0).map (RecExpr.var (A := A))))
        exact deriv_min_trans hsum (deriv_min_trans hint (deriv_min_sum_congr happA happV))
      · intro y
        refine Fin.addCases ?_ ?_ y
        · intro i
          have hi := hsat₁ i
          rw [StandardEqSet.toRhs_subst_evalSubst] at hi
          simpa [sol, S, StandardEqSet.toRhs_subst_evalSubst, hmap_inl] using hi
        · intro j
          have hj := hsat₂ j
          rw [StandardEqSet.toRhs_subst_evalSubst] at hj
          simpa [sol, S, StandardEqSet.toRhs_subst_evalSubst, hmap_inr] using hj
    · intro k ⟨hk₁, hk₂⟩ hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hfv₁ k hk₁ h1
      · exact hfv₂ k hk₂ h2
    · intro d ⟨hd₁, hd₂⟩
      obtain ⟨hS₁c, hsol₁c⟩ := hcl₁ d hd₁
      obtain ⟨hS₂c, hsol₂c⟩ := hcl₂ d hd₂
      refine ⟨?_, ?_⟩
      · intro x
        refine Fin.cases ?_ ?_ x
        · intro k hk
          rcases List.mem_append.mp hk with h1 | h2
          · exact hS₁c 0 k h1
          · exact hS₂c 0 k h2
        · intro y
          refine Fin.addCases (fun i k hk ↦ ?_) (fun j k hk ↦ ?_) y
          · exact hS₁c i k (by simpa [S] using hk)
          · exact hS₂c j k (by simpa [S] using hk)
      · intro x
        refine Fin.cases ⟨hd₁, hd₂⟩ ?_ x
        intro y
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) y
        · simpa [sol] using hsol₁c i
        · simpa [sol] using hsol₂c j
  | .mu g₁, ⟨hg₁0, hg₁G⟩ => by
    obtain ⟨n₁, S₁, sol₁, hsol₁0, hsol₁G, hsat₁, hfv₁, hcl₁⟩ :=
      exists_standardEqSystem_of_isGuarded hg₁G
    have h0not : 0 ∉ S₁.freeVars 0 := hfv₁ 0 hg₁0
    let S : StandardEqSet A (n₁ + 1) :=
      { transitions := fun i ↦
          if 0 ∈ S₁.freeVars i then S₁.transitions i ++ S₁.transitions 0 else S₁.transitions i
        freeVars := fun i ↦
          if 0 ∈ S₁.freeVars i then shiftFree (S₁.freeVars i) ++ shiftFree (S₁.freeVars 0)
          else shiftFree (S₁.freeVars i) }
    let sol' : Fin (n₁ + 1) → RecExpr A := fun i ↦ (sol₁ i).subst0 (.mu g₁)
    let sol : Fin (n₁ + 1) → RecExpr A := Fin.cases (.mu g₁) (fun j ↦ sol' j.succ)
    have hsol_eq : ∀ i : Fin (n₁ + 1), Derivable (milnerRecMinSystem A) (sol' i) (sol i) := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp only [sol', sol, Fin.cases_zero, hsol₁0]
        exact deriv_min_symm (deriv_min_mu_unfold g₁)
      · intro j
        simp only [sol, Fin.cases_succ]
        exact deriv_min_refl (sol' j.succ)
    have hsubst_eq : ∀ i : Fin (n₁ + 1),
        Derivable (milnerRecMinSystem A) (sol' i)
          (.sum (sumList ((S₁.transitions i).map fun (a, j) ↦ .pre a (sol' j)))
            (sumList ((S₁.freeVars i).map fun k ↦ (RecExpr.var k).subst0 (.mu g₁)))) := by
      intro i
      have hi := derivable_milnerRecMinSystem_subst (hsat₁ i)
        (fun k ↦ match k with | 0 => .mu g₁ | j + 1 => .var j)
      rw [StandardEqSet.toRhs_subst_evalSubst] at hi
      simp only [RecExpr.subst_sum, sumList_subst, List.map_map] at hi
      have hmapA :
          (List.map ((fun x : RecExpr A ↦
              x.subst (fun k ↦ match k with | 0 => .mu g₁ | j + 1 => .var j)) ∘
              fun (p : A × Fin (n₁ + 1)) ↦ RecExpr.pre (Prod.fst p) (sol₁ (Prod.snd p)))
              (S₁.transitions i)) =
          (S₁.transitions i).map fun (a, j) ↦ RecExpr.pre a (sol' j) := by
        refine List.map_congr_left ?_
        intro p _; rcases p with ⟨a, j⟩; rfl
      have hmapV :
          (List.map ((fun x : RecExpr A ↦
              x.subst (fun k ↦ match k with | 0 => .mu g₁ | j + 1 => .var j)) ∘
              RecExpr.var) (S₁.freeVars i)) =
          (S₁.freeVars i).map fun k ↦ (RecExpr.var k).subst0 (.mu g₁) := rfl
      rw [hmapA, hmapV] at hi
      exact hi
    have hmu_eq : Derivable (milnerRecMinSystem A) (.mu g₁)
        (.sum (sumList ((S₁.transitions 0).map fun (a, j) ↦ .pre a (sol' j)))
          (sumList ((shiftFree (S₁.freeVars 0)).map RecExpr.var))) := by
      have h0 := hsubst_eq 0
      rw [map_subst0_var_of_not_mem (.mu g₁) h0not] at h0
      exact deriv_min_trans (deriv_min_symm (hsol_eq 0)) h0
    have hsat' : ProvablySatisfies (milnerRecMinSystem A) S.toRhs sol' := by
      intro i
      rw [StandardEqSet.toRhs_subst_evalSubst]
      by_cases hmem : 0 ∈ S₁.freeVars i
      · simp only [S, ite_eq_left hmem, List.map_append]
        let Ai := sumList ((S₁.transitions i).map fun (a, j) ↦ .pre a (sol' j))
        let A0 := sumList ((S₁.transitions 0).map fun (a, j) ↦ .pre a (sol' j))
        let Vi := sumList ((shiftFree (S₁.freeVars i)).map (RecExpr.var (A := A)))
        let V0 := sumList ((shiftFree (S₁.freeVars 0)).map (RecExpr.var (A := A)))
        have hstep1 := deriv_min_trans (hsubst_eq i)
          (deriv_min_cxt (.sumR Ai .hole) (deriv_min_sumList_subst0_var_of_mem (.mu g₁) hmem))
        have hstep2 := deriv_min_cxt (.sumR Ai .hole)
          (deriv_min_cxt (.sumL .hole Vi) hmu_eq)
        have hstep3 := deriv_min_sum_rearrange Ai A0 V0 Vi
        have happA := deriv_min_symm (derivable_milnerRecMinSystem_sumList_append
          ((S₁.transitions i).map fun (a, j) ↦ .pre a (sol' j))
          ((S₁.transitions 0).map fun (a, j) ↦ .pre a (sol' j)))
        have happV := deriv_min_symm (derivable_milnerRecMinSystem_sumList_append
          ((shiftFree (S₁.freeVars i)).map (RecExpr.var (A := A)))
          ((shiftFree (S₁.freeVars 0)).map (RecExpr.var (A := A))))
        exact deriv_min_trans hstep1 (deriv_min_trans hstep2
          (deriv_min_trans hstep3 (deriv_min_sum_congr happA happV)))
      · simp only [S, ite_eq_right hmem]
        have hi := hsubst_eq i
        rwa [map_subst0_var_of_not_mem (.mu g₁) hmem] at hi
    refine ⟨n₁, S, sol, rfl, ?_, hsat'.congr_min hsol_eq, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨hg₁0, hg₁G⟩ ?_ i
      intro j
      exact RecExpr.isGuarded_subst0 ⟨hg₁0, hg₁G⟩ (hsol₁G j.succ)
    · intro k hk
      simp only [S, ite_eq_right h0not, mem_shiftFree_iff]
      exact hfv₁ (k + 1) hk
    · intro d hd
      obtain ⟨hS₁c, hsol₁c⟩ := hcl₁ (d + 1) hd
      have hshift : ∀ i : Fin (n₁ + 1), ∀ m ∈ shiftFree (S₁.freeVars i), m < d := by
        intro i m hm
        have hlt := hS₁c i (m + 1) (mem_shiftFree_iff.mp hm)
        omega
      refine ⟨?_, ?_⟩
      · intro i m hm
        simp only [S] at hm
        split at hm
        · rcases List.mem_append.mp hm with h1 | h2
          · exact hshift i m h1
          · exact hshift 0 m h2
        · exact hshift i m hm
      · intro i
        refine Fin.cases hd ?_ i
        intro j
        exact RecExpr.isClosedAt_subst0 hd (hsol₁c j.succ)

/-- Every process expression is provably equal in `milnerRecMinSystem A` to a guarded expression
that provably satisfies a standard guarded finite system of linear recursion equations (Milner
1984, Theorems 5.5--5.6). -/
theorem exists_isGuarded_standardEqSystem_milnerRecMinSystem {A : Type u} (e : RecExpr A) :
    ∃ (n : Nat) (S : StandardEqSet A (n + 1)) (g : RecExpr A) (sol : Fin (n + 1) → RecExpr A),
      g.IsGuarded ∧
      sol 0 = g ∧
      Derivable (milnerRecMinSystem A) e g ∧
      ProvablySatisfies (milnerRecMinSystem A) S.toRhs sol := by
  obtain ⟨g, hg, hder⟩ := exists_isGuarded_derivable_milnerRecMinSystem e
  obtain ⟨n, S, sol, hsol0, _, hsat, _, _⟩ := exists_standardEqSystem_of_isGuarded hg
  exact ⟨n, S, g, sol, hg, hsol0, hder, hsat⟩

/-- Every process expression is provably equal in `milnerRecSystem A` to a guarded expression that
provably satisfies a standard guarded finite system of linear recursion equations (Milner 1984,
Theorems 5.5--5.6). -/
theorem exists_isGuarded_standardEqSystem_milnerRecSystem {A : Type u} (e : RecExpr A) :
    ∃ (n : Nat) (S : StandardEqSet A (n + 1)) (g : RecExpr A) (sol : Fin (n + 1) → RecExpr A),
      g.IsGuarded ∧
      sol 0 = g ∧
      Derivable (milnerRecSystem A) e g ∧
      ProvablySatisfies (milnerRecSystem A) S.toRhs sol := by
  obtain ⟨n, S, g, sol, hg, hsol0, hder, hsat⟩ :=
    exists_isGuarded_standardEqSystem_milnerRecMinSystem e
  have hsub := milnerRecMinSystem_isSubsystem_milnerRecSystem A
  exact ⟨n, S, g, sol, hg, hsol0, hder.lift_subsystem hsub, hsat.lift_subsystem hsub⟩

/-- Every process expression itself provably satisfies a standard guarded finite system of linear
recursion equations in `milnerRecMinSystem A`. -/
theorem exists_standardEqSystem_milnerRecMinSystem {A : Type u} (e : RecExpr A) :
    ∃ (n : Nat) (S : StandardEqSet A (n + 1)) (sol : Fin (n + 1) → RecExpr A),
      sol 0 = e ∧ ProvablySatisfies (milnerRecMinSystem A) S.toRhs sol := by
  obtain ⟨n, S, g, sol, _, hsol0, hder, hsat⟩ :=
    exists_isGuarded_standardEqSystem_milnerRecMinSystem e
  let sol' : Fin (n + 1) → RecExpr A := Fin.cases e (fun j ↦ sol j.succ)
  have heq : ∀ i : Fin (n + 1), Derivable (milnerRecMinSystem A) (sol i) (sol' i) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · rw [hsol0]; exact deriv_min_symm hder
    · intro j; exact deriv_min_refl (sol j.succ)
  exact ⟨n, S, sol', rfl, hsat.congr_min heq⟩

/-- Every process expression itself provably satisfies a standard guarded finite system of linear
recursion equations in `milnerRecSystem A`. -/
theorem exists_standardEqSystem_milnerRecSystem {A : Type u} (e : RecExpr A) :
    ∃ (n : Nat) (S : StandardEqSet A (n + 1)) (sol : Fin (n + 1) → RecExpr A),
      sol 0 = e ∧ ProvablySatisfies (milnerRecSystem A) S.toRhs sol := by
  obtain ⟨n, S, sol, hsol0, hsat⟩ := exists_standardEqSystem_milnerRecMinSystem e
  exact ⟨n, S, sol, hsol0,
    hsat.lift_subsystem (milnerRecMinSystem_isSubsystem_milnerRecSystem A)⟩

/-- Closed-expression specialization: every closed process expression is provably equal in
`milnerRecSystem A` to a closed guarded expression provably satisfying a closed standard guarded
equation system with closed solution vector. -/
theorem exists_closed_standardEqSystem_of_isClosed {A : Type u} {e : RecExpr A} (he : e.IsClosed) :
    ∃ (n : Nat) (S : StandardEqSet A (n + 1)) (g : RecExpr A) (sol : Fin (n + 1) → RecExpr A),
      g.IsGuarded ∧
      g.IsClosed ∧
      S.IsClosed ∧
      sol 0 = g ∧
      (∀ i : Fin (n + 1), (sol i).IsClosed) ∧
      Derivable (milnerRecSystem A) e g ∧
      ProvablySatisfies (milnerRecSystem A) S.toRhs sol := by
  obtain ⟨g, hg, hgc, hder⟩ := exists_isGuarded_isClosed_derivable_milnerRecMinSystem he
  obtain ⟨n, S, sol, hsol0, _, hsat, _, hcl⟩ := exists_standardEqSystem_of_isGuarded hg
  obtain ⟨hSc0, hsolc⟩ := hcl 0 hgc
  have hSc : S.IsClosed := (StandardEqSet.isClosed_iff_isClosedAt_zero S).mpr hSc0
  have hsub := milnerRecMinSystem_isSubsystem_milnerRecSystem A
  exact ⟨n, S, g, sol, hg, hgc, hSc, hsol0, hsolc,
    hder.lift_subsystem hsub, hsat.lift_subsystem hsub⟩

end ExpressionRepresentation

/-! ### 4. Non-Degenerate Witness -/

section Witnesses

private theorem exists_nontrivial_standardEqSystem_unique_solution :
    ∃ (S : StandardEqSet Bool 2) (sol₁ sol₂ : Fin 2 → RecExpr Bool),
      S.IsClosed ∧
      ProvablySatisfies (milnerRecSystem Bool) S.toRhs sol₁ ∧
      ProvablySatisfies (milnerRecSystem Bool) S.toRhs sol₂ ∧
      sol₁ 0 ≠ sol₂ 0 ∧
      Derivable (milnerRecSystem Bool) (sol₁ 0) (sol₂ 0) ∧
      ¬ Derivable (milnerRecSystem Bool) (sol₁ 0) (sol₁ 1) := by
  let S : StandardEqSet Bool 2 :=
    { transitions := Fin.cases [(true, (1 : Fin 2))] (fun _ ↦ [(false, (0 : Fin 2))])
      freeVars := fun _ ↦ [] }
  let sol₁ : Fin 2 → RecExpr Bool := solveSystem S.toRhs
  let p : RecExpr Bool := .mu (.pre true (.pre false (.var 0)))
  let sol₂ : Fin 2 → RecExpr Bool := Fin.cases p (fun _ ↦ .pre false p)
  have hpClosed : p.IsClosed := Nat.zero_lt_one
  have hSclosed : S.IsClosed := fun _ ↦ rfl
  have hsat₁ : ProvablySatisfies (milnerRecSystem Bool) S.toRhs sol₁ :=
    solveSystem_provablySatisfies S.toRhs
  have hsat₂ : ProvablySatisfies (milnerRecSystem Bool) S.toRhs sol₂ := by
    rw [StandardEqSet.provablySatisfies_iff_of_isClosed hSclosed]
    have hsub := milnerRecMinSystem_isSubsystem_milnerRecSystem Bool
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [S, sol₂, Fin.cases_zero, List.map_cons, List.map_nil, sumList_cons, sumList_nil]
      have hunf : Derivable (milnerRecSystem Bool) p (.pre true (.pre false p)) :=
        (deriv_min_mu_unfold (.pre true (.pre false (.var 0)))).lift_subsystem hsub
      exact deriv_sys_trans hunf ((deriv_min_symm (deriv_min_sum_nil _)).lift_subsystem hsub)
    · intro j
      simp only [S, sol₂, Fin.cases_zero, Fin.cases_succ, List.map_cons, List.map_nil,
        sumList_cons, sumList_nil]
      exact (deriv_min_symm (deriv_min_sum_nil _)).lift_subsystem hsub
  have hne : sol₁ 0 ≠ sol₂ 0 := by
    simp [sol₁, sol₂, S, solveSystem_succ_zero, elimHead_apply,
      StandardEqSet.toRhs, StandardEqSet.actionSum, StandardEqSet.freeVarSum, sumList, p]
  have hder : Derivable (milnerRecSystem Bool) (sol₁ 0) (sol₂ 0) :=
    S.unique_solution hsat₁ hsat₂ 0
  have hnot : ¬ Derivable (milnerRecSystem Bool) (sol₁ 0) (sol₁ 1) := by
    intro h01
    have hclosed₁ : ∀ i : Fin 2, (sol₁ i).IsClosed :=
      solveSystem_isClosed (StandardEqSet.isClosedSystem_toRhs hSclosed)
    have hbis := closedBisim_of_derivable_milnerRecSystem (hclosed₁ 0) (hclosed₁ 1) h01
    have hbis₂0 : ClosedBisim (sol₁ 0) p :=
      closedBisim_of_derivable_milnerRecSystem (hclosed₁ 0) hpClosed hder
    have hbis₂1 : ClosedBisim (sol₁ 1) (.pre false p) :=
      closedBisim_of_derivable_milnerRecSystem (hclosed₁ 1) hpClosed
        (S.unique_solution hsat₁ hsat₂ 1)
    have hp_false : ClosedBisim p (.pre false p) := (hbis₂0.symm.trans hbis).trans hbis₂1
    have hstep : Step p true (.pre false p) := Step.mu (Step.pre true (.pre false p))
    obtain ⟨q, hq, _⟩ := hp_false.step hstep
    cases hq
  exact ⟨S, sol₁, sol₂, hSclosed, hsat₁, hsat₂, hne, hder, hnot⟩

end Witnesses

end ProofTheory.EquationalSystem

end PaperLib
