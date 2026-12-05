/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BooleanFunction.LinearThreshold
public import PaperLib.Combinatorics.BooleanFunction.TwoSAT

import Mathlib.FieldTheory.Finite.Basic

/-!
# Boolean Horn, Krom (2-SAT), Affine `𝔽₂`, and Linear Threshold (Chow) Characterizations

This module formalizes four foundational characterizations of Boolean relations and functions
unconditionally under standard Lean axioms, building on canonical `TwoSAT` and `BooleanFunction`
carriers:

1. **Horn-CNF and Componentwise Conjunction (Horn 1951; Schaefer 1978)**:
   A Boolean relation `S ⊆ {0,1}^n` is Horn-definable iff it is closed under `&&`. Iterated unit
   propagation computes the least satisfying assignment in at most `n` steps; dual-Horn closure
   under `||` follows via `BooleanFunction.boolAntipode`.
2. **Krom / 2-CNF, Majority, and Implication Graph (Baker–Pixley 1975; Schaefer 1978;
   Aspvall–Plass–Tarjan 1979)**:
   On canonical `TwoSAT.Formula (Fin n)` and `TwoSAT.boolMedian`, under the sharp guard
   `S.Nonempty ∨ 0 < n`, `S` is 2-CNF definable iff closed under ternary majority; combined with
   `TwoSAT.isSatisfiable_iff_not_exists_reflTransGen` for implication-graph satisfiability.
3. **Affine `𝔽₂`-Linear Systems and Ternary XOR (Schaefer 1978)**:
   A relation `S ⊆ {0,1}^n` is the solution set of an affine `𝔽₂` system iff closed under
   `(x, y, z) ↦ x ⊕ y ⊕ z`.
4. **Normalized Fourier–Chow Degree-`≤ 1` Parameters and Chow's Theorem (Chow 1961)**:
   Normalized degree-`≤ 1` Fourier–Chow parameters `PaperLib.Data.Bool.chowZeroParam` and
   `PaperLib.Data.Bool.chowDegOneParam` on `BooleanFunction.boolSignVec`, their exact affine
   relations to `BooleanFunction.chowTotal` and `BooleanFunction.chowCoordWeight`, and Chow's
   uniqueness theorem on canonical `BooleanFunction.IsLinearThreshold` via
   `BooleanFunction.eq_of_isLinearThreshold_of_chow_eq`.

## Main definitions

* `PaperLib.Data.Bool.HornClause`, `PaperLib.Data.Bool.HornClause.Satisfies`,
  `PaperLib.Data.Bool.HornFormula`, `PaperLib.Data.Bool.HornFormula.Satisfies`,
  `PaperLib.Data.Bool.HornFormula.IsSatisfiable`, `PaperLib.Data.Bool.HornFormula.solutionSet`,
  `PaperLib.Data.Bool.ClosedUnderBitwiseAnd`, `PaperLib.Data.Bool.ClosedUnderBitwiseOr`:
  propositional Horn clauses, formulas, solution sets, and bitwise closure predicates.
* `PaperLib.Data.Bool.hornUnitPropStep`, `PaperLib.Data.Bool.hornUnitProp`: one-step and
  `n`-step iterated unit propagation on `HornFormula n`.
* `PaperLib.Data.Bool.ClosedUnderMajority`: componentwise ternary majority closure predicate.
* `PaperLib.Data.Bool.boolAffine`, `PaperLib.Data.Bool.AffineBoolEq`,
  `PaperLib.Data.Bool.AffineBoolEq.Satisfies`, `PaperLib.Data.Bool.AffineBoolSystem`,
  `PaperLib.Data.Bool.AffineBoolSystem.Satisfies`,
  `PaperLib.Data.Bool.AffineBoolSystem.IsSatisfiable`,
  `PaperLib.Data.Bool.AffineBoolSystem.solutionSet`,
  `PaperLib.Data.Bool.ClosedUnderAffineXor`: ternary XOR, affine `𝔽₂`-linear equations and
  systems, and ternary XOR closure.
* `PaperLib.Data.Bool.chowZeroParam`, `PaperLib.Data.Bool.chowDegOneParam`: normalized
  degree-`0` and degree-`1` Fourier–Chow parameters on `(ι → Bool) → Bool`.

## Main results

* `PaperLib.Data.Bool.closedUnderBitwiseAnd_iff_exists_hornFormula`,
  `PaperLib.Data.Bool.closedUnderBitwiseOr_iff_image_complement`,
  `PaperLib.Data.Bool.hornFormula_isSatisfiable_iff_unitProp`,
  `PaperLib.Data.Bool.hornFormula_closedUnderBitwiseAnd_minSat`: Horn–Schaefer definability,
  dual-Horn symmetry, and completeness and minimality of unit propagation.
* `PaperLib.Data.Bool.closedUnderMajority_iff_exists_twoSATFormula`,
  `PaperLib.Data.Bool.empty_fin0_closedUnderMajority_not_twoSAT`,
  `PaperLib.Data.Bool.kromTwoSAT_closedUnderMajority_implGraph`: Baker–Pixley / Schaefer
  2-CNF characterization with sharp guard and Aspvall–Plass–Tarjan implication-graph equivalence.
* `PaperLib.Data.Bool.closedUnderAffineXor_iff_exists_affineBoolSystem`: Schaefer's affine
  `𝔽₂`-linear definability theorem.
* `PaperLib.Data.Bool.chowZeroParam_eq_chowTotal`,
  `PaperLib.Data.Bool.chowDegOneParam_eq_chowCoordWeight`,
  `PaperLib.Data.Bool.chowTheorem_linearThreshold_uniqueMoments`: affine Fourier–Chow relations
  and Chow's uniqueness theorem for linear threshold functions.

## References

* A. Horn, *On sentences which are true of direct unions of algebras*, J. Symbolic Logic **16**
  (1951), no. 1, 14--21.
* C.-K. Chow, *On the characterization of threshold functions*, Proc. 2nd Annual Symp. Switching
  Circuit Theory and Logical Design (1961), 34--38.
* K. A. Baker and A. F. Pixley, *Polynomial interpolation and the Chinese remainder theorem for
  algebraic systems*, Math. Z. **143** (1975), no. 2, 165--174.
* T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th Annual ACM Symp. Theory
  of Computing (1978), 216--226.
* B. Aspvall, M. F. Plass, and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified boolean formulas*, Inform. Process. Lett. **8** (1979), no. 3, 121--123.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  Cambridge University Press, Ch. 2, Ch. 4 & Ch. 7, doi:10.1017/CBO9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. III &
  Ch. XV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. I--II,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.
* D. E. Knuth, *The Art of Computer Programming, Volume 4A: Combinatorial Algorithms, Part 1*
  (2011), Addison-Wesley, Upper Saddle River, NJ, Section 7.1.1, ISBN 978-0-201-03804-0.

## Tags

Horn clause, unit propagation, 2-SAT, Krom, majority polymorphism, affine F2, Schaefer dichotomy,
Fourier-Chow parameters, linear threshold function
-/

public section

namespace PaperLib.Data.Bool

/-! ## Section 1: Horn-CNF, Bitwise Conjunction Closure, and Unit Propagation -/

section Horn

variable {n : ℕ}

/-- A propositional Horn clause on `n` variables with negative literals `negVars` and optional
positive literal `posVar` (`none` for `⊥`). -/
@[ext]
structure HornClause (n : ℕ) where
  /-- Variables occurring negatively in the clause. -/
  negVars : List (Fin n)
  /-- Optional single variable occurring positively in the clause. -/
  posVar : Option (Fin n)
  deriving DecidableEq

/-- Satisfaction of a Horn clause by an assignment `x : Fin n → Bool`. -/
def HornClause.Satisfies (c : HornClause n) (x : Fin n → Bool) : Prop :=
  (∀ i ∈ c.negVars, x i = true) →
    match c.posVar with
    | none => False
    | some j => x j = true

/-- Characterization of `HornClause.Satisfies`. -/
theorem HornClause.satisfies_iff (c : HornClause n) (x : Fin n → Bool) :
    c.Satisfies x ↔ ((∀ i ∈ c.negVars, x i = true) →
      match c.posVar with | none => False | some j => x j = true) := Iff.rfl

/-- A Horn goal clause (`posVar = none`) is satisfied iff some negative literal is `false`. -/
theorem HornClause.satisfies_none_iff {c : HornClause n} (hpos : c.posVar = none)
    (x : Fin n → Bool) :
    c.Satisfies x ↔ ∃ i ∈ c.negVars, x i = false := by
  rw [HornClause.satisfies_iff, hpos]
  simp

/-- A definite Horn clause (`posVar = some j`) is satisfied iff all negative literals being `true`
forces `x j = true`. -/
theorem HornClause.satisfies_some_iff {c : HornClause n} {j : Fin n} (hpos : c.posVar = some j)
    (x : Fin n → Bool) :
    c.Satisfies x ↔ ((∀ i ∈ c.negVars, x i = true) → x j = true) := by
  rw [HornClause.satisfies_iff, hpos]

/-- Satisfaction of a positive unit Horn clause `x_j`. -/
@[simp]
theorem HornClause.satisfies_nil_some (j : Fin n) (x : Fin n → Bool) :
    (⟨[], some j⟩ : HornClause n).Satisfies x ↔ x j = true := by
  simp [HornClause.satisfies_iff]

/-- The empty Horn clause `⊥` is unsatisfiable under every assignment. -/
@[simp]
theorem HornClause.not_satisfies_nil_none (x : Fin n → Bool) :
    ¬ (⟨[], none⟩ : HornClause n).Satisfies x := by
  simp [HornClause.satisfies_iff]

/-- Decidability of Horn clause satisfaction. -/
instance instDecidableHornClauseSatisfies (c : HornClause n) (x : Fin n → Bool) :
    Decidable (c.Satisfies x) :=
  match h : c.posVar with
  | none => decidable_of_iff
      ((∀ i ∈ c.negVars, x i = true) → False)
      (by rw [HornClause.satisfies_iff, h])
  | some j => decidable_of_iff
      ((∀ i ∈ c.negVars, x i = true) → x j = true)
      (by rw [HornClause.satisfies_iff, h])

/-- A Horn-CNF formula on `n` variables is a finite list of Horn clauses. -/
abbrev HornFormula (n : ℕ) := List (HornClause n)

/-- Satisfaction of a Horn formula by an assignment `x`. -/
def HornFormula.Satisfies (F : HornFormula n) (x : Fin n → Bool) : Prop :=
  ∀ c ∈ F, c.Satisfies x

/-- Characterization of `HornFormula.Satisfies`. -/
theorem HornFormula.satisfies_iff (F : HornFormula n) (x : Fin n → Bool) :
    F.Satisfies x ↔ ∀ c ∈ F, c.Satisfies x := Iff.rfl

/-- Every assignment satisfies the empty Horn formula. -/
@[simp]
theorem HornFormula.satisfies_nil (x : Fin n → Bool) :
    HornFormula.Satisfies ([] : HornFormula n) x := by
  intro c hc; cases hc

/-- Prepending a clause to a Horn formula. -/
theorem HornFormula.satisfies_cons (c : HornClause n) (F : HornFormula n) (x : Fin n → Bool) :
    HornFormula.Satisfies (c :: F) x ↔ c.Satisfies x ∧ F.Satisfies x := by
  simp [HornFormula.satisfies_iff]

/-- Appending two Horn formulas conjoins their satisfaction conditions. -/
theorem HornFormula.satisfies_append (F₁ F₂ : HornFormula n) (x : Fin n → Bool) :
    HornFormula.Satisfies (F₁ ++ F₂) x ↔ F₁.Satisfies x ∧ F₂.Satisfies x := by
  simp [HornFormula.satisfies_iff, or_imp, forall_and]

/-- Anti-monotonicity of Horn formula satisfaction under sublist inclusion. -/
theorem HornFormula.Satisfies.mono {F₁ F₂ : HornFormula n} {x : Fin n → Bool}
    (h : F₂.Satisfies x) (hsub : F₁ ⊆ F₂) : F₁.Satisfies x :=
  fun c hc ↦ h c (hsub hc)

/-- Decidability of Horn formula satisfaction. -/
instance instDecidableHornFormulaSatisfies (F : HornFormula n) (x : Fin n → Bool) :
    Decidable (F.Satisfies x) :=
  decidable_of_iff (∀ c ∈ F, c.Satisfies x) (HornFormula.satisfies_iff F x).symm

/-- Satisfiability of a Horn formula. -/
def HornFormula.IsSatisfiable (F : HornFormula n) : Prop :=
  ∃ x : Fin n → Bool, F.Satisfies x

/-- Characterization of `HornFormula.IsSatisfiable`. -/
theorem HornFormula.isSatisfiable_iff (F : HornFormula n) :
    F.IsSatisfiable ↔ ∃ x : Fin n → Bool, F.Satisfies x := Iff.rfl

/-- The empty Horn formula is always satisfiable. -/
@[simp]
theorem HornFormula.isSatisfiable_nil : HornFormula.IsSatisfiable ([] : HornFormula n) :=
  ⟨fun _ ↦ false, HornFormula.satisfies_nil _⟩

/-- Satisfiability of Horn formulas is downward-closed under clause inclusion. -/
theorem HornFormula.IsSatisfiable.mono {F₁ F₂ : HornFormula n} (h : F₂.IsSatisfiable)
    (hsub : F₁ ⊆ F₂) : F₁.IsSatisfiable :=
  let ⟨x, hx⟩ := h
  ⟨x, hx.mono hsub⟩

/-- The set of all satisfying assignments of a Horn formula. -/
def HornFormula.solutionSet (F : HornFormula n) : Set (Fin n → Bool) := {x | F.Satisfies x}

/-- Membership characterization for `HornFormula.solutionSet`. -/
@[simp]
theorem HornFormula.mem_solutionSet_iff (F : HornFormula n) (x : Fin n → Bool) :
    x ∈ F.solutionSet ↔ F.Satisfies x := Iff.rfl

/-- The solution set of the empty Horn formula is `Set.univ`. -/
@[simp]
theorem HornFormula.solutionSet_nil :
    HornFormula.solutionSet ([] : HornFormula n) = Set.univ := by
  ext x; simp

/-- Prepending a clause intersects its satisfying set with the formula's solution set. -/
theorem HornFormula.solutionSet_cons (c : HornClause n) (F : HornFormula n) :
    HornFormula.solutionSet (c :: F) = {x | c.Satisfies x} ∩ F.solutionSet := by
  ext x
  change HornFormula.Satisfies (c :: F) x ↔ c.Satisfies x ∧ F.Satisfies x
  exact HornFormula.satisfies_cons c F x

/-- The solution set of an appended Horn formula is the intersection of solution sets. -/
theorem HornFormula.solutionSet_append (F₁ F₂ : HornFormula n) :
    HornFormula.solutionSet (F₁ ++ F₂) = F₁.solutionSet ∩ F₂.solutionSet := by
  ext x
  change HornFormula.Satisfies (F₁ ++ F₂) x ↔ F₁.Satisfies x ∧ F₂.Satisfies x
  exact HornFormula.satisfies_append F₁ F₂ x

/-- Anti-monotonicity of Horn solution sets under clause inclusion. -/
@[gcongr]
theorem HornFormula.solutionSet_anti {F₁ F₂ : HornFormula n} (hsub : F₁ ⊆ F₂) :
    F₂.solutionSet ⊆ F₁.solutionSet :=
  fun _ hx ↦ hx.mono hsub

/-- Closure of a Boolean relation under componentwise conjunction `&&`. -/
def ClosedUnderBitwiseAnd (S : Set (Fin n → Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (fun i ↦ x i && y i) ∈ S

/-- Characterization of `ClosedUnderBitwiseAnd`. -/
theorem closedUnderBitwiseAnd_iff (S : Set (Fin n → Bool)) :
    ClosedUnderBitwiseAnd S ↔ ∀ x ∈ S, ∀ y ∈ S, (fun i ↦ x i && y i) ∈ S := Iff.rfl

/-- The empty relation is closed under componentwise `&&`. -/
@[simp]
theorem closedUnderBitwiseAnd_empty : ClosedUnderBitwiseAnd (∅ : Set (Fin n → Bool)) :=
  fun _ hx ↦ False.elim hx

/-- The full relation is closed under componentwise `&&`. -/
@[simp]
theorem closedUnderBitwiseAnd_univ : ClosedUnderBitwiseAnd (Set.univ : Set (Fin n → Bool)) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Intersection preserves closure under componentwise `&&`. -/
theorem ClosedUnderBitwiseAnd.inter {S₁ S₂ : Set (Fin n → Bool)}
    (h₁ : ClosedUnderBitwiseAnd S₁) (h₂ : ClosedUnderBitwiseAnd S₂) :
    ClosedUnderBitwiseAnd (S₁ ∩ S₂) :=
  fun x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ ↦ ⟨h₁ x hx₁ y hy₁, h₂ x hx₂ y hy₂⟩

/-- Closure of a Boolean relation under componentwise disjunction `||` (dual-Horn closure). -/
def ClosedUnderBitwiseOr (S : Set (Fin n → Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (fun i ↦ x i || y i) ∈ S

/-- Characterization of `ClosedUnderBitwiseOr`. -/
theorem closedUnderBitwiseOr_iff (S : Set (Fin n → Bool)) :
    ClosedUnderBitwiseOr S ↔ ∀ x ∈ S, ∀ y ∈ S, (fun i ↦ x i || y i) ∈ S := Iff.rfl

/-- The empty relation is closed under componentwise `||`. -/
@[simp]
theorem closedUnderBitwiseOr_empty : ClosedUnderBitwiseOr (∅ : Set (Fin n → Bool)) :=
  fun _ hx ↦ False.elim hx

/-- The full relation is closed under componentwise `||`. -/
@[simp]
theorem closedUnderBitwiseOr_univ : ClosedUnderBitwiseOr (Set.univ : Set (Fin n → Bool)) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Intersection preserves closure under componentwise `||`. -/
theorem ClosedUnderBitwiseOr.inter {S₁ S₂ : Set (Fin n → Bool)}
    (h₁ : ClosedUnderBitwiseOr S₁) (h₂ : ClosedUnderBitwiseOr S₂) :
    ClosedUnderBitwiseOr (S₁ ∩ S₂) :=
  fun x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ ↦ ⟨h₁ x hx₁ y hy₁, h₂ x hx₂ y hy₂⟩

/-- Forward Horn closure: every Horn formula solution set is closed under componentwise `&&`. -/
theorem hornFormula_closedUnderBitwiseAnd (F : HornFormula n) :
    ClosedUnderBitwiseAnd F.solutionSet := by
  intro x hx y hy c hc hneg
  have hcx := hx c hc fun i hi ↦ (Bool.and_eq_true_iff.mp (hneg i hi)).1
  have hcy := hy c hc fun i hi ↦ (Bool.and_eq_true_iff.mp (hneg i hi)).2
  cases hp : c.posVar with
  | none => rw [hp] at hcx; exact hcx
  | some j => rw [hp] at hcx hcy; simp [hcx, hcy]

private lemma pi_bool_le_iff {x y : Fin n → Bool} :
    x ≤ y ↔ ∀ i, x i = true → y i = true :=
  Pi.le_def.trans (forall_congr' fun _ ↦ Bool.le_iff_imp)

private lemma bitwiseAnd_finset_mem {S : Set (Fin n → Bool)}
    (hS : ClosedUnderBitwiseAnd S) (T : Finset (Fin n → Bool)) (hTne : T.Nonempty)
    (hTS : ∀ t ∈ T, t ∈ S) : (fun i ↦ decide (∀ t ∈ T, t i = true)) ∈ S := by
  classical
  induction T using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hTne)
  | @insert a T' ha ih =>
    by_cases hT' : T'.Nonempty
    · have hm := ih hT' fun t ht ↦ hTS t (Finset.mem_insert_of_mem ht)
      have heq : (fun i ↦ decide (∀ t ∈ insert a T', t i = true)) =
          fun i ↦ a i && decide (∀ t ∈ T', t i = true) := by
        funext i; cases hai : a i <;> simp [hai]
      rw [heq]; exact hS a (hTS a (Finset.mem_insert_self a T')) _ hm
    · rw [Finset.not_nonempty_iff_eq_empty] at hT'; subst hT'
      have heq : (fun i ↦ decide (∀ t ∈ insert a (∅ : Finset (Fin n → Bool)), t i = true)) =
          a := by funext i; cases hai : a i <;> simp [hai]
      rw [heq]; exact hTS a (Finset.mem_insert_self a ∅)

private lemma horn_exists_separating_clause {S : Set (Fin n → Bool)}
    (hS : ClosedUnderBitwiseAnd S) {a : Fin n → Bool} (ha : a ∉ S) :
    ∃ c : HornClause n, (∀ s ∈ S, c.Satisfies s) ∧ ¬ c.Satisfies a := by
  classical
  let upper : Finset (Fin n → Bool) := Finset.univ.filter fun s ↦ s ∈ S ∧ a ≤ s
  let negL : List (Fin n) := (Finset.univ.filter fun i : Fin n ↦ a i = true).toList
  have hnegL : ∀ x : Fin n → Bool, (∀ i ∈ negL, x i = true) ↔ a ≤ x := fun x ↦ by
    rw [pi_bool_le_iff]; simp [negL]
  by_cases hne : upper.Nonempty
  · let m : Fin n → Bool := fun i ↦ decide (∀ s ∈ upper, s i = true)
    have hmS : m ∈ S :=
      bitwiseAnd_finset_mem hS upper hne fun s hs ↦ (Finset.mem_filter.mp hs).2.1
    have ham : a ≤ m := pi_bool_le_iff.mpr fun i hai ↦ by
      simp only [m, decide_eq_true_eq]
      exact fun s hs ↦ pi_bool_le_iff.mp (Finset.mem_filter.mp hs).2.2 i hai
    obtain ⟨j, haj, hmj⟩ : ∃ j : Fin n, a j = false ∧ m j = true := by
      by_contra hno; push Not at hno
      have heq : a = m := funext fun i ↦ by
        cases hai : a i
        · cases hmi : m i <;> [rfl; exact False.elim (hno i hai hmi)]
        · exact (pi_bool_le_iff.mp ham i hai).symm
      exact ha (heq ▸ hmS)
    refine ⟨⟨negL, some j⟩, fun s hs hneg ↦ ?_, fun hsat ↦ ?_⟩
    · exact (decide_eq_true_iff.mp hmj) s (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hs, (hnegL s).mp hneg⟩)
    · have := hsat ((hnegL a).mpr le_rfl); simp [haj] at this
  · refine ⟨⟨negL, none⟩, fun s hs hneg ↦ ?_, fun hsat ↦ hsat ((hnegL a).mpr le_rfl)⟩
    exact hne ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, (hnegL s).mp hneg⟩⟩

/-- Schaefer's Horn definability characterization: a Boolean relation is definable by a Horn-CNF
formula if and only if it is closed under componentwise `&&`. -/
theorem closedUnderBitwiseAnd_iff_exists_hornFormula (S : Set (Fin n → Bool)) :
    ClosedUnderBitwiseAnd S ↔ ∃ F : HornFormula n, F.solutionSet = S := by
  constructor
  · intro hS; classical
    let bad : List (Fin n → Bool) := (Finset.univ.filter fun a : Fin n → Bool ↦ a ∉ S).toList
    have hchoose : ∀ a : Fin n → Bool, ∃ o : Option (HornClause n), (a ∈ S → o = none) ∧
        (∀ ha : a ∉ S, ∃ c, o = some c ∧ (∀ s ∈ S, c.Satisfies s) ∧ ¬ c.Satisfies a) := by
      intro a
      by_cases ha : a ∈ S
      · exact ⟨none, fun _ ↦ rfl, fun hna ↦ False.elim (hna ha)⟩
      · obtain ⟨c, hcS, hca⟩ := horn_exists_separating_clause hS ha
        exact ⟨some c, fun ha' ↦ False.elim (ha ha'), fun _ ↦ ⟨c, rfl, hcS, hca⟩⟩
    let mkC : (Fin n → Bool) → Option (HornClause n) := fun a ↦ Classical.choose (hchoose a)
    let F : HornFormula n := bad.filterMap mkC
    refine ⟨F, Set.ext fun x ↦ ?_⟩
    simp only [HornFormula.mem_solutionSet_iff, HornFormula.satisfies_iff]
    refine ⟨fun hx ↦ ?_, fun hxS c hcF ↦ ?_⟩
    · by_contra hxS
      obtain ⟨c, hmk, _, hcx⟩ := (Classical.choose_spec (hchoose x)).2 hxS
      exact hcx (hx c (List.mem_filterMap.mpr ⟨x, by simp [bad, hxS], hmk⟩))
    · obtain ⟨a, habad, hmk⟩ := List.mem_filterMap.mp hcF
      have haS : a ∉ S := by
        simp only [bad, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at habad
        exact habad
      obtain ⟨c', hmk', hc'S, _⟩ := (Classical.choose_spec (hchoose a)).2 haS
      dsimp only [mkC] at hmk; rw [hmk'] at hmk; cases hmk; exact hc'S x hxS
  · rintro ⟨F, rfl⟩; exact hornFormula_closedUnderBitwiseAnd F

/-- Dual-Horn symmetry: closure under componentwise `||` is equivalent to closure of the
antipodally complemented relation under componentwise `&&`. -/
theorem closedUnderBitwiseOr_iff_image_complement (S : Set (Fin n → Bool)) :
    ClosedUnderBitwiseOr S ↔ ClosedUnderBitwiseAnd (BooleanFunction.boolAntipode '' S) := by
  refine ⟨fun hS x hx y hy ↦ ?_, fun hS x hx y hy ↦ ?_⟩
  · rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    exact ⟨fun i ↦ x' i || y' i, hS x' hx' y' hy',
      funext fun i ↦ by simp [BooleanFunction.boolAntipode_apply, Bool.not_or]⟩
  · rcases hS (BooleanFunction.boolAntipode x) ⟨x, hx, rfl⟩
      (BooleanFunction.boolAntipode y) ⟨y, hy, rfl⟩ with ⟨z, hz, hzeq⟩
    have heq : (fun i ↦ x i || y i) = z := funext fun i ↦ by
      have hi := congrFun hzeq i
      simp only [BooleanFunction.boolAntipode_apply] at hi
      cases hxi : x i <;> cases hyi : y i <;> cases hzi : z i <;> simp_all
    rwa [heq]

/-- One synchronous step of Horn unit propagation on `F` from assignment `x`. -/
@[expose]
def hornUnitPropStep (F : HornFormula n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j ↦ x j || F.any (fun c ↦ decide (c.posVar = some j ∧ ∀ i ∈ c.negVars, x i = true))

/-- Pointwise evaluation of `hornUnitPropStep`. -/
theorem hornUnitPropStep_apply (F : HornFormula n) (x : Fin n → Bool) (j : Fin n) :
    hornUnitPropStep F x j =
      (x j || F.any (fun c ↦ decide (c.posVar = some j ∧ ∀ i ∈ c.negVars, x i = true))) :=
  rfl

/-- One unit-propagation step on the empty Horn formula leaves every assignment unchanged. -/
@[simp]
theorem hornUnitPropStep_nil (x : Fin n → Bool) :
    hornUnitPropStep ([] : HornFormula n) x = x := by
  funext j; simp [hornUnitPropStep_apply]

/-- Characterization of when coordinate `j` becomes `true` after one unit-propagation step. -/
theorem hornUnitPropStep_eq_true_iff (F : HornFormula n) (x : Fin n → Bool) (j : Fin n) :
    hornUnitPropStep F x j = true ↔
      x j = true ∨ ∃ c ∈ F, c.posVar = some j ∧ ∀ i ∈ c.negVars, x i = true := by
  simp [hornUnitPropStep_apply]

/-- Iterated unit propagation starting from the all-`false` assignment, run for `n` steps. -/
@[expose]
def hornUnitProp (F : HornFormula n) : Fin n → Bool :=
  (hornUnitPropStep F)^[n] (fun _ ↦ false)

/-- Iterated unit propagation on the empty Horn formula returns the all-`false` assignment. -/
@[simp]
theorem hornUnitProp_nil : hornUnitProp ([] : HornFormula n) = fun _ ↦ false :=
  Function.iterate_fixed (hornUnitPropStep_nil (fun _ ↦ false)) n

/-- Every unit-propagation step is inflationary. -/
theorem le_hornUnitPropStep (F : HornFormula n) (x : Fin n → Bool) :
    x ≤ hornUnitPropStep F x := by
  rw [pi_bool_le_iff]; intro j hj; simp [hornUnitPropStep_eq_true_iff, hj]

/-- Every unit-propagation step is monotone. -/
@[gcongr]
theorem hornUnitPropStep_mono (F : HornFormula n) {x y : Fin n → Bool} (hxy : x ≤ y) :
    hornUnitPropStep F x ≤ hornUnitPropStep F y := by
  rw [pi_bool_le_iff]; intro j hj
  rw [hornUnitPropStep_eq_true_iff] at hj ⊢
  rcases hj with hxj | ⟨c, hcF, hpos, hneg⟩
  · exact Or.inl (pi_bool_le_iff.mp hxy j hxj)
  · exact Or.inr ⟨c, hcF, hpos, fun i hi ↦ pi_bool_le_iff.mp hxy i (hneg i hi)⟩

/-- Soundness of one step of unit propagation with respect to any satisfying assignment `y`. -/
theorem hornUnitPropStep_le_of_satisfies {F : HornFormula n} {x y : Fin n → Bool}
    (hy : F.Satisfies y) (hxy : x ≤ y) : hornUnitPropStep F x ≤ y := by
  rw [pi_bool_le_iff]; intro j hj
  rw [hornUnitPropStep_eq_true_iff] at hj
  rcases hj with hxj | ⟨c, hcF, hpos, hneg⟩
  · exact pi_bool_le_iff.mp hxy j hxj
  · have hcy := hy c hcF fun i hi ↦ pi_bool_le_iff.mp hxy i (hneg i hi)
    rwa [hpos] at hcy

/-- Any satisfying assignment of `F` is a fixed point of `hornUnitPropStep F`. -/
theorem hornUnitPropStep_eq_self_of_satisfies {F : HornFormula n} {y : Fin n → Bool}
    (hy : F.Satisfies y) : hornUnitPropStep F y = y :=
  le_antisymm (hornUnitPropStep_le_of_satisfies hy le_rfl) (le_hornUnitPropStep F y)

/-- Soundness of iterated unit propagation: `hornUnitProp F ≤ y` for any model `y` of `F`. -/
theorem hornUnitProp_le_of_satisfies {F : HornFormula n} {y : Fin n → Bool}
    (hy : F.Satisfies y) : hornUnitProp F ≤ y := by
  change (hornUnitPropStep F)^[n] (fun _ ↦ false) ≤ y
  have hiter : ∀ k : ℕ, (hornUnitPropStep F)^[k] (fun _ ↦ false) ≤ y := fun k ↦ by
    induction k with
    | zero => intro i; exact Bool.false_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hornUnitPropStep_le_of_satisfies hy ih
  exact hiter n

private lemma hornUnitPropStep_fixed_or_card (F : HornFormula n) : ∀ k : ℕ,
    let xk := (hornUnitPropStep F)^[k] (fun _ ↦ false)
    hornUnitPropStep F xk = xk ∨ k ≤ (Finset.univ.filter fun i : Fin n ↦ xk i = true).card := by
  intro k
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    dsimp only at ih ⊢; rw [Function.iterate_succ_apply']
    set xk := (hornUnitPropStep F)^[k] (fun _ ↦ false)
    rcases ih with hfix | hcard
    · left; rw [hfix, hfix]
    · by_cases hfix : hornUnitPropStep F xk = xk
      · left; rw [hfix, hfix]
      · right
        have hsub : (Finset.univ.filter fun i : Fin n ↦ xk i = true) ⊂
            (Finset.univ.filter fun i : Fin n ↦ hornUnitPropStep F xk i = true) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact pi_bool_le_iff.mp (le_hornUnitPropStep F xk) i hi
          · apply hfix; funext i
            have hmem : (xk i = true) ↔ (hornUnitPropStep F xk i = true) :=
              iff_of_eq (by
                simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
                  congrArg (i ∈ ·) heq)
            cases h1 : xk i <;> cases h2 : hornUnitPropStep F xk i
            · rfl
            · exact absurd (hmem.mpr h2) (by rw [h1]; decide)
            · exact absurd (hmem.mp h1) (by rw [h2]; decide)
            · rfl
        have hlt := Finset.card_lt_card hsub; omega

/-- After `n` steps, Horn unit propagation has reached a fixed point. -/
theorem hornUnitPropStep_hornUnitProp (F : HornFormula n) :
    hornUnitPropStep F (hornUnitProp F) = hornUnitProp F := by
  change hornUnitPropStep F ((hornUnitPropStep F)^[n] (fun _ ↦ false)) =
    (hornUnitPropStep F)^[n] (fun _ ↦ false)
  rcases hornUnitPropStep_fixed_or_card F n with hfix | hcard
  · exact hfix
  · set xn := (hornUnitPropStep F)^[n] (fun _ ↦ false)
    have heq : (Finset.univ.filter fun i : Fin n ↦ xn i = true) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard
    funext i
    have hi : xn i = true := by
      have hm : i ∈ Finset.univ.filter fun j : Fin n ↦ xn j = true := by
        rw [heq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hm).2
    simp [hornUnitPropStep_apply, hi]

/-- Soundness and completeness of Horn unit propagation: `F` is satisfiable iff `hornUnitProp F`
satisfies it. -/
theorem hornFormula_isSatisfiable_iff_unitProp (F : HornFormula n) :
    F.IsSatisfiable ↔ F.Satisfies (hornUnitProp F) := by
  refine ⟨?_, fun hsat ↦ ⟨hornUnitProp F, hsat⟩⟩
  rintro ⟨y, hy⟩; have hle := hornUnitProp_le_of_satisfies hy
  intro c hcF hneg
  cases hp : c.posVar with
  | none =>
    have hcy := hy c hcF fun i hi ↦ pi_bool_le_iff.mp hle i (hneg i hi)
    rwa [hp] at hcy
  | some j =>
    have hstep : hornUnitPropStep F (hornUnitProp F) j = true :=
      (hornUnitPropStep_eq_true_iff F (hornUnitProp F) j).mpr (Or.inr ⟨c, hcF, hp, hneg⟩)
    rwa [hornUnitPropStep_hornUnitProp F] at hstep

/-- Uniqueness of the componentwise least satisfying assignment of a satisfiable Horn formula. -/
theorem hornUnitProp_unique_minSat {F : HornFormula n} {x : Fin n → Bool}
    (hx : F.Satisfies x) (hmin : ∀ y, F.Satisfies y → x ≤ y) :
    x = hornUnitProp F :=
  le_antisymm (hmin _ ((hornFormula_isSatisfiable_iff_unitProp F).mp ⟨x, hx⟩))
    (hornUnitProp_le_of_satisfies hx)

end Horn

/-- **Horn–Schaefer Characterization & Minimum Model Theorem**: equivalence between Horn-CNF
definability and `&&`-closure, plus soundness/completeness and minimality of unit propagation. -/
theorem hornFormula_closedUnderBitwiseAnd_minSat (n : ℕ) :
    (∀ F : HornFormula n, ClosedUnderBitwiseAnd F.solutionSet) ∧
    (∀ S : Set (Fin n → Bool),
      ClosedUnderBitwiseAnd S ↔ ∃ F : HornFormula n, F.solutionSet = S) ∧
    (∀ F : HornFormula n, F.IsSatisfiable ↔ F.Satisfies (hornUnitProp F)) ∧
    (∀ F : HornFormula n, ∀ y, F.Satisfies y → hornUnitProp F ≤ y) :=
  ⟨hornFormula_closedUnderBitwiseAnd, closedUnderBitwiseAnd_iff_exists_hornFormula,
   hornFormula_isSatisfiable_iff_unitProp, fun _ _ ↦ hornUnitProp_le_of_satisfies⟩

-- Sanity examples: minimum Horn model strictly below all-`true`, and unsatisfiable `x₀ ∧ ¬x₀`.
example :
    let F : HornFormula 3 := [⟨[], some 0⟩, ⟨[0], some 1⟩]
    let m : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
    HornFormula.IsSatisfiable F ∧ hornUnitProp F = m ∧
    HornFormula.Satisfies F (fun _ ↦ true) ∧ hornUnitProp F ≠ (fun _ ↦ true) := by
  intro F m
  have hup : hornUnitProp F = m := by funext i; fin_cases i <;> rfl
  refine ⟨⟨m, fun c hc ↦ ?_⟩, hup, fun c hc ↦ ?_, fun h ↦ ?_⟩
  · simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · rw [hup] at h; have := congrFun h 2; simp [m] at this

example :
    ¬ HornFormula.IsSatisfiable ([⟨[], some (0 : Fin 1)⟩, ⟨[0], none⟩] : HornFormula 1) := by
  rintro ⟨x, hx⟩
  have h0 : x 0 = true := hx ⟨[], some 0⟩ (by simp) (by simp)
  exact hx ⟨[0], none⟩ (by simp) (by simpa using h0)

/-- 2-variable XOR is not closed under bitwise `&&` and hence is not Horn-definable. -/
theorem xorRelation_not_closedUnderBitwiseAnd :
    ¬ ClosedUnderBitwiseAnd {x : Fin 2 → Bool | xor (x 0) (x 1) = true} ∧
    ¬ ∃ F : HornFormula 2, F.solutionSet = {x : Fin 2 → Bool | xor (x 0) (x 1) = true} := by
  set S : Set (Fin 2 → Bool) := {x | xor (x 0) (x 1) = true}
  have hnot : ¬ ClosedUnderBitwiseAnd S := fun h ↦ by
    have hxy := h ![true, false] (by decide) ![false, true] (by decide)
    simp [S] at hxy
  exact ⟨hnot, fun hex ↦ hnot ((closedUnderBitwiseAnd_iff_exists_hornFormula S).mpr hex)⟩

/-! ## Section 2: Krom / 2-CNF, Majority Closure, and Implication Digraph -/

section Krom

variable {n : ℕ}

/-- Closure of a Boolean relation under componentwise ternary majority `TwoSAT.boolMedian`. -/
def ClosedUnderMajority (S : Set (Fin n → Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (fun i ↦ TwoSAT.boolMedian (x i) (y i) (z i)) ∈ S

/-- Characterization of `ClosedUnderMajority`. -/
theorem closedUnderMajority_iff (S : Set (Fin n → Bool)) :
    ClosedUnderMajority S ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (fun i ↦ TwoSAT.boolMedian (x i) (y i) (z i)) ∈ S := Iff.rfl

/-- The empty relation is closed under componentwise ternary majority. -/
@[simp]
theorem closedUnderMajority_empty : ClosedUnderMajority (∅ : Set (Fin n → Bool)) :=
  fun _ hx ↦ False.elim hx

/-- The full relation is closed under componentwise ternary majority. -/
@[simp]
theorem closedUnderMajority_univ : ClosedUnderMajority (Set.univ : Set (Fin n → Bool)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Intersection preserves closure under componentwise ternary majority. -/
theorem ClosedUnderMajority.inter {S₁ S₂ : Set (Fin n → Bool)}
    (h₁ : ClosedUnderMajority S₁) (h₂ : ClosedUnderMajority S₂) :
    ClosedUnderMajority (S₁ ∩ S₂) :=
  fun x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ z ⟨hz₁, hz₂⟩ ↦ ⟨h₁ x hx₁ y hy₁ z hz₁, h₂ x hx₂ y hy₂ z hz₂⟩

/-- Forward Krom closure: the solution set of any canonical `TwoSAT.Formula (Fin n)` is closed
under componentwise ternary majority. -/
theorem twoSATFormula_closedUnderMajority (F : TwoSAT.Formula (Fin n)) :
    ClosedUnderMajority {x | F.Satisfies x} :=
  fun _ hx _ hy _ hz ↦ hx.pointwise_boolMedian hy hz

private lemma exists_mem_agree_singleton_of_closed_twoSAT
    (S : Set (Fin n → Bool)) (a : Fin n → Bool)
    (ha : ∀ c : TwoSAT.Clause (Fin n), (∀ s ∈ S, c.eval s = true) → c.eval a = true)
    (i : Fin n) : ∃ s ∈ S, s i = a i := by
  by_contra hno; push Not at hno
  let c : TwoSAT.Clause (Fin n) := TwoSAT.Clause.unit ⟨i, !a i⟩
  have hc : ∀ s ∈ S, c.eval s = true := fun s hs ↦ by
    rw [TwoSAT.Clause.eval_unit, TwoSAT.SignedLit.eval_eq_true_iff]
    have hne := hno s hs
    cases hs_i : s i <;> cases ha_i : a i <;> simp_all
  have hca := ha c hc
  rw [TwoSAT.Clause.eval_unit, TwoSAT.SignedLit.eval_eq_true_iff] at hca
  cases hai : a i <;> simp [hai] at hca

private lemma exists_mem_agree_pair_of_closed_twoSAT
    (S : Set (Fin n → Bool)) (a : Fin n → Bool)
    (ha : ∀ c : TwoSAT.Clause (Fin n), (∀ s ∈ S, c.eval s = true) → c.eval a = true)
    (i j : Fin n) : ∃ s ∈ S, s i = a i ∧ s j = a j := by
  by_contra hno; push Not at hno
  let c : TwoSAT.Clause (Fin n) := ⟨⟨i, !a i⟩, ⟨j, !a j⟩⟩
  have hc : ∀ s ∈ S, c.eval s = true := fun s hs ↦ by
    rw [TwoSAT.Clause.eval_eq_true_iff, TwoSAT.SignedLit.eval_eq_true_iff,
      TwoSAT.SignedLit.eval_eq_true_iff]
    by_cases hsi : s i = a i
    · right
      have hsj : s j ≠ a j := fun h ↦ hno s hs hsi h
      cases hsi' : s j <;> cases hai' : a j <;> simp_all [c]
    · left
      cases hsi' : s i <;> cases hai' : a i <;> simp_all [c]
  have hca := ha c hc
  rw [TwoSAT.Clause.eval_eq_true_iff, TwoSAT.SignedLit.eval_eq_true_iff,
    TwoSAT.SignedLit.eval_eq_true_iff] at hca
  dsimp only [c] at hca
  rcases hca with h1 | h2
  · cases hai : a i <;> simp [hai] at h1
  · cases haj : a j <;> simp [haj] at h2

private lemma exists_mem_agree_finset_of_closedUnderMajority
    {S : Set (Fin n → Bool)} (hS : ClosedUnderMajority S) (hSne : S.Nonempty)
    (a : Fin n → Bool)
    (ha : ∀ c : TwoSAT.Clause (Fin n), (∀ s ∈ S, c.eval s = true) → c.eval a = true)
    (k : ℕ) : ∀ I : Finset (Fin n), I.card = k → ∃ s ∈ S, ∀ i ∈ I, s i = a i := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro I hI
    by_cases h0 : k = 0
    · subst h0; obtain ⟨s, hs⟩ := hSne; have hIe := Finset.card_eq_zero.mp hI
      exact ⟨s, hs, fun i hi ↦ False.elim (Finset.notMem_empty i (hIe ▸ hi))⟩
    · by_cases h1 : k = 1
      · subst h1; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
        obtain ⟨s, hsS, hsi⟩ := exists_mem_agree_singleton_of_closed_twoSAT S a ha i
        exact ⟨s, hsS, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hsi⟩
      · by_cases h2 : k = 2
        · subst h2; obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp hI
          obtain ⟨s, hsS, hsi, hsj⟩ := exists_mem_agree_pair_of_closed_twoSAT S a ha i j
          refine ⟨s, hsS, fun t ht ↦ ?_⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hsi
          · rw [Finset.mem_singleton.mp ht']; exact hsj
        · -- Step: for `|I| ≥ 3`, take median on `I \ {u}`, `I \ {v}`, `I \ {w}`
          obtain ⟨u, hu⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v, hv⟩ : (I.erase u).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega
          have hvI : v ∈ I := Finset.mem_of_mem_erase hv
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          obtain ⟨w, hw⟩ : ((I.erase u).erase v).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hw1 : w ∈ I.erase u := Finset.mem_of_mem_erase hw
          have hwu : w ≠ u := (Finset.mem_erase.mp hw1).1
          have hwI : w ∈ I := Finset.mem_of_mem_erase hw1
          obtain ⟨s₁, hs₁S, hs₁⟩ :=
            ih _ (by rw [Finset.card_erase_of_mem hu]; omega) (I.erase u) rfl
          obtain ⟨s₂, hs₂S, hs₂⟩ :=
            ih _ (by rw [Finset.card_erase_of_mem hvI]; omega) (I.erase v) rfl
          obtain ⟨s₃, hs₃S, hs₃⟩ :=
            ih _ (by rw [Finset.card_erase_of_mem hwI]; omega) (I.erase w) rfl
          refine ⟨fun i ↦ TwoSAT.boolMedian (s₁ i) (s₂ i) (s₃ i),
            hS s₁ hs₁S s₂ hs₂S s₃ hs₃S, fun i hi ↦ ?_⟩
          dsimp only
          by_cases hiu : i = u
          · subst hiu
            rw [hs₂ i (Finset.mem_erase.mpr ⟨hvu.symm, hi⟩),
              hs₃ i (Finset.mem_erase.mpr ⟨hwu.symm, hi⟩), TwoSAT.boolMedian_self_right]
          · have h1' := hs₁ i (Finset.mem_erase.mpr ⟨hiu, hi⟩)
            by_cases hiv : i = v
            · subst hiv
              rw [h1', hs₃ i (Finset.mem_erase.mpr ⟨hwv.symm, hi⟩), TwoSAT.boolMedian_self_mid]
            · rw [h1', hs₂ i (Finset.mem_erase.mpr ⟨hiv, hi⟩), TwoSAT.boolMedian_self_left]

/-- **Baker–Pixley / Schaefer 2-CNF Definability Theorem** on canonical `TwoSAT.Formula (Fin n)`:
under the sharp guard `S.Nonempty ∨ 0 < n`, a Boolean relation `S ⊆ {0,1}^n` is 2-CNF definable if
and only if it is closed under componentwise ternary majority. -/
theorem closedUnderMajority_iff_exists_twoSATFormula (S : Set (Fin n → Bool))
    (hguard : S.Nonempty ∨ 0 < n) :
    ClosedUnderMajority S ↔ ∃ F : TwoSAT.Formula (Fin n), ∀ x, x ∈ S ↔ F.Satisfies x := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · classical
    by_cases hSne : S.Nonempty
    · let F : TwoSAT.Formula (Fin n) := {c | ∀ s ∈ S, c.eval s = true}
      refine ⟨F, fun a ↦ ⟨fun haS c hcF ↦ hcF a haS, fun ha ↦ ?_⟩⟩
      obtain ⟨s, hsS, hs⟩ :=
        exists_mem_agree_finset_of_closedUnderMajority hS hSne a ha Finset.univ.card Finset.univ rfl
      have heq : a = s := funext fun i ↦ (hs i (Finset.mem_univ i)).symm
      rwa [heq]
    · have hn : 0 < n := hguard.resolve_left hSne
      have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne; subst hSempty
      let i₀ : Fin n := ⟨0, hn⟩
      let F : TwoSAT.Formula (Fin n) :=
        {TwoSAT.Clause.unit (TwoSAT.SignedLit.pos i₀),
         TwoSAT.Clause.unit (TwoSAT.SignedLit.neg i₀)}
      refine ⟨F, fun x ↦ ?_⟩
      simp only [Set.mem_empty_iff_false, false_iff, TwoSAT.satisfies_iff, F,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_forall]
      cases hx0 : x i₀
      · exact ⟨TwoSAT.Clause.unit (TwoSAT.SignedLit.pos i₀), Or.inl rfl, by simp [hx0]⟩
      · exact ⟨TwoSAT.Clause.unit (TwoSAT.SignedLit.neg i₀), Or.inr rfl, by simp [hx0]⟩
  · rintro ⟨F, hF⟩ x hx y hy z hz
    exact (hF _).mpr (((hF x).mp hx).pointwise_boolMedian ((hF y).mp hy) ((hF z).mp hz))

end Krom

/-- Sharpness of the `S.Nonempty ∨ 0 < n` guard: when `n = 0`, the empty relation is vacuously
closed under majority yet is not definable by any `TwoSAT.Formula (Fin 0)`. -/
theorem empty_fin0_closedUnderMajority_not_twoSAT :
    ClosedUnderMajority (∅ : Set (Fin 0 → Bool)) ∧
    ¬ ∃ F : TwoSAT.Formula (Fin 0),
      ∀ x : Fin 0 → Bool, x ∈ (∅ : Set (Fin 0 → Bool)) ↔ F.Satisfies x := by
  refine ⟨fun _ hx ↦ False.elim hx, ?_⟩
  rintro ⟨F, hF⟩
  have hsat : F.Satisfies Fin.elim0 := fun c _ ↦ Fin.elim0 c.fst.var
  exact (hF Fin.elim0).mpr hsat

/-- **Krom / 2-SAT Characterization & Aspvall–Plass–Tarjan Theorem**: combines majority closure
and the Baker–Pixley 2-CNF definability converse on `TwoSAT.Formula (Fin n)` with the
implication-digraph satisfiability characterization. -/
theorem kromTwoSAT_closedUnderMajority_implGraph (n : ℕ) :
    (∀ S : Set (Fin n → Bool), (S.Nonempty ∨ 0 < n) →
      (ClosedUnderMajority S ↔ ∃ F : TwoSAT.Formula (Fin n), ∀ x, x ∈ S ↔ F.Satisfies x)) ∧
    (∀ F : TwoSAT.Formula (Fin n),
      F.IsSatisfiable ↔
        ¬ ∃ x : Fin n,
          Relation.ReflTransGen (F.implicationDigraph).Adj
            (TwoSAT.SignedLit.pos x) (TwoSAT.SignedLit.neg x) ∧
          Relation.ReflTransGen (F.implicationDigraph).Adj
            (TwoSAT.SignedLit.neg x) (TwoSAT.SignedLit.pos x)) :=
  ⟨closedUnderMajority_iff_exists_twoSATFormula, TwoSAT.isSatisfiable_iff_not_exists_reflTransGen⟩

-- Sanity examples: satisfiable 2-SAT formula and unsatisfiable 2-SAT SCC cycle.
example :
    let F : TwoSAT.Formula (Fin 2) :=
      {⟨TwoSAT.SignedLit.pos 0, TwoSAT.SignedLit.pos 1⟩,
       ⟨TwoSAT.SignedLit.neg 0, TwoSAT.SignedLit.pos 1⟩}
    let x : Fin 2 → Bool := fun i ↦ decide (i = 1)
    F.IsSatisfiable ∧ F.Satisfies x := by
  intro F x
  have hsat : F.Satisfies x := by
    intro c hc
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> decide
  exact ⟨⟨x, hsat⟩, hsat⟩

example :
    let F : TwoSAT.Formula (Fin 2) :=
      {⟨TwoSAT.SignedLit.neg 0, TwoSAT.SignedLit.pos 1⟩,
       ⟨TwoSAT.SignedLit.neg 1, TwoSAT.SignedLit.neg 0⟩,
       ⟨TwoSAT.SignedLit.pos 0, TwoSAT.SignedLit.neg 1⟩,
       ⟨TwoSAT.SignedLit.pos 1, TwoSAT.SignedLit.pos 0⟩}
    Relation.ReflTransGen (F.implicationDigraph).Adj
      (TwoSAT.SignedLit.pos 0) (TwoSAT.SignedLit.neg 0) ∧
    Relation.ReflTransGen (F.implicationDigraph).Adj
      (TwoSAT.SignedLit.neg 0) (TwoSAT.SignedLit.pos 0) ∧
    ¬ F.IsSatisfiable := by
  intro F
  have step : ∀ {l₁ l₂ : TwoSAT.SignedLit (Fin 2)}, ⟨l₁.flip, l₂⟩ ∈ F →
      Relation.ReflTransGen (F.implicationDigraph).Adj l₁ l₂ := fun hc ↦
    Relation.ReflTransGen.single (by simpa using TwoSAT.adj_implicationDigraph_of_mem_left hc)
  have hpn : Relation.ReflTransGen (F.implicationDigraph).Adj
      (TwoSAT.SignedLit.pos 0) (TwoSAT.SignedLit.neg 0) :=
    Relation.ReflTransGen.trans (b := TwoSAT.SignedLit.pos 1)
      (step (by simp [F])) (step (by simp [F]))
  have hnp : Relation.ReflTransGen (F.implicationDigraph).Adj
      (TwoSAT.SignedLit.neg 0) (TwoSAT.SignedLit.pos 0) :=
    Relation.ReflTransGen.trans (b := TwoSAT.SignedLit.neg 1)
      (step (by simp [F])) (step (by simp [F]))
  refine ⟨hpn, hnp, ?_⟩
  rw [TwoSAT.isSatisfiable_iff_not_exists_reflTransGen]
  exact fun h ↦ h ⟨0, hpn, hnp⟩

/-- The 3-variable disjunction `x₀ ∨ x₁ ∨ x₂` fails majority closure and is not 2-CNF
definable. -/
theorem threeOr_not_closedUnderMajority :
    ¬ ClosedUnderMajority {x : Fin 3 → Bool | x 0 = true ∨ x 1 = true ∨ x 2 = true} ∧
    ¬ ∃ F : TwoSAT.Formula (Fin 3),
      ∀ x, x ∈ ({x : Fin 3 → Bool | x 0 = true ∨ x 1 = true ∨ x 2 = true}) ↔ F.Satisfies x := by
  set S : Set (Fin 3 → Bool) := {x | x 0 = true ∨ x 1 = true ∨ x 2 = true}
  have hnot : ¬ ClosedUnderMajority S := fun h ↦ by
    have hm := h ![true, false, false] (Or.inl rfl) ![false, true, false] (Or.inr (Or.inl rfl))
      ![false, false, true] (Or.inr (Or.inr rfl))
    simp [S, TwoSAT.boolMedian_def] at hm
  exact ⟨hnot, fun hex ↦
    hnot ((closedUnderMajority_iff_exists_twoSATFormula S (Or.inr (by omega))).mpr hex)⟩

/-! ## Section 3: Affine `𝔽₂`-Linear Equations and Ternary XOR -/

/-- The ternary affine XOR operation `a ⊕ b ⊕ c` on `Bool`. -/
@[expose]
def boolAffine (a b c : Bool) : Bool := xor (xor a b) c

/-- Left cancellation for ternary XOR. -/
@[simp] theorem boolAffine_self_left (a b : Bool) : boolAffine a a b = b := by
  cases a <;> cases b <;> rfl

/-- Outer cancellation for ternary XOR. -/
@[simp] theorem boolAffine_self_mid (a b : Bool) : boolAffine a b a = b := by
  cases a <;> cases b <;> rfl

/-- Right cancellation for ternary XOR. -/
@[simp] theorem boolAffine_self_right (a b : Bool) : boolAffine b a a = b := by
  cases a <;> cases b <;> rfl

/-- Swapping the first two arguments preserves ternary XOR. -/
theorem boolAffine_comm_left (a b c : Bool) : boolAffine b a c = boolAffine a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Swapping the last two arguments preserves ternary XOR. -/
theorem boolAffine_comm_right (a b c : Bool) : boolAffine a c b = boolAffine a b c := by
  cases a <;> cases b <;> cases c <;> rfl

section Affine

variable {n : ℕ}

/-- An affine linear equation over `𝔽₂` on `n` Boolean variables. -/
@[ext]
structure AffineBoolEq (n : ℕ) where
  /-- Coefficient indicator vector in `{0, 1}^n`. -/
  coeffs : Fin n → Bool
  /-- Target parity bit. -/
  rhs : Bool
  deriving DecidableEq

/-- Satisfaction of an affine Boolean equation via the parity of active true variables. -/
def AffineBoolEq.Satisfies (eq : AffineBoolEq n) (x : Fin n → Bool) : Prop :=
  ((Finset.univ.filter fun i : Fin n ↦ eq.coeffs i && x i).card % 2 = 1) ↔ eq.rhs = true

/-- Characterization of `AffineBoolEq.Satisfies`. -/
theorem AffineBoolEq.satisfies_iff (eq : AffineBoolEq n) (x : Fin n → Bool) :
    eq.Satisfies x ↔
      (((Finset.univ.filter fun i : Fin n ↦ eq.coeffs i && x i).card % 2 = 1) ↔
        eq.rhs = true) := Iff.rfl

/-- An all-`false` coefficient affine equation is satisfied iff its right-hand side is `false`. -/
@[simp]
theorem AffineBoolEq.satisfies_zero_coeffs (r : Bool) (x : Fin n → Bool) :
    (⟨fun _ ↦ false, r⟩ : AffineBoolEq n).Satisfies x ↔ r = false := by
  cases r <;> simp [AffineBoolEq.satisfies_iff]

/-- Decidability of affine Boolean equation satisfaction. -/
instance instDecidableAffineBoolEqSatisfies (eq : AffineBoolEq n) (x : Fin n → Bool) :
    Decidable (eq.Satisfies x) :=
  decidable_of_iff
    (((Finset.univ.filter fun i : Fin n ↦ eq.coeffs i && x i).card % 2 = 1) ↔ eq.rhs = true)
    (AffineBoolEq.satisfies_iff eq x).symm

/-- A finite system of affine linear equations over `𝔽₂`. -/
abbrev AffineBoolSystem (n : ℕ) := List (AffineBoolEq n)

/-- Satisfaction of an affine Boolean system by an assignment `x`. -/
def AffineBoolSystem.Satisfies (E : AffineBoolSystem n) (x : Fin n → Bool) : Prop :=
  ∀ eq ∈ E, eq.Satisfies x

/-- Characterization of `AffineBoolSystem.Satisfies`. -/
theorem AffineBoolSystem.satisfies_iff (E : AffineBoolSystem n) (x : Fin n → Bool) :
    E.Satisfies x ↔ ∀ eq ∈ E, eq.Satisfies x := Iff.rfl

/-- Every assignment satisfies the empty affine Boolean system. -/
@[simp]
theorem AffineBoolSystem.satisfies_nil (x : Fin n → Bool) :
    AffineBoolSystem.Satisfies ([] : AffineBoolSystem n) x := by
  intro eq heq; cases heq

/-- Prepending an equation to an affine Boolean system. -/
theorem AffineBoolSystem.satisfies_cons (eq : AffineBoolEq n) (E : AffineBoolSystem n)
    (x : Fin n → Bool) :
    AffineBoolSystem.Satisfies (eq :: E) x ↔ eq.Satisfies x ∧ E.Satisfies x := by
  simp [AffineBoolSystem.satisfies_iff]

/-- Appending two affine Boolean systems conjoins their satisfaction conditions. -/
theorem AffineBoolSystem.satisfies_append (E₁ E₂ : AffineBoolSystem n) (x : Fin n → Bool) :
    AffineBoolSystem.Satisfies (E₁ ++ E₂) x ↔ E₁.Satisfies x ∧ E₂.Satisfies x := by
  simp [AffineBoolSystem.satisfies_iff, or_imp, forall_and]

/-- Anti-monotonicity of affine system satisfaction under equation inclusion. -/
theorem AffineBoolSystem.Satisfies.mono {E₁ E₂ : AffineBoolSystem n} {x : Fin n → Bool}
    (h : E₂.Satisfies x) (hsub : E₁ ⊆ E₂) : E₁.Satisfies x :=
  fun eq heq ↦ h eq (hsub heq)

/-- Decidability of affine Boolean system satisfaction. -/
instance instDecidableAffineBoolSystemSatisfies (E : AffineBoolSystem n) (x : Fin n → Bool) :
    Decidable (E.Satisfies x) :=
  decidable_of_iff (∀ eq ∈ E, eq.Satisfies x) (AffineBoolSystem.satisfies_iff E x).symm

/-- Satisfiability of an affine Boolean system. -/
def AffineBoolSystem.IsSatisfiable (E : AffineBoolSystem n) : Prop := ∃ x, E.Satisfies x

/-- Characterization of `AffineBoolSystem.IsSatisfiable`. -/
theorem AffineBoolSystem.isSatisfiable_iff (E : AffineBoolSystem n) :
    E.IsSatisfiable ↔ ∃ x, E.Satisfies x := Iff.rfl

/-- The empty affine Boolean system is always satisfiable. -/
@[simp]
theorem AffineBoolSystem.isSatisfiable_nil :
    AffineBoolSystem.IsSatisfiable ([] : AffineBoolSystem n) :=
  ⟨fun _ ↦ false, AffineBoolSystem.satisfies_nil _⟩

/-- Satisfiability of affine Boolean systems is downward-closed under equation inclusion. -/
theorem AffineBoolSystem.IsSatisfiable.mono {E₁ E₂ : AffineBoolSystem n} (h : E₂.IsSatisfiable)
    (hsub : E₁ ⊆ E₂) : E₁.IsSatisfiable :=
  let ⟨x, hx⟩ := h
  ⟨x, hx.mono hsub⟩

/-- The set of all satisfying assignments of an affine Boolean system. -/
def AffineBoolSystem.solutionSet (E : AffineBoolSystem n) : Set (Fin n → Bool) :=
  {x | E.Satisfies x}

/-- Membership characterization for `AffineBoolSystem.solutionSet`. -/
@[simp]
theorem AffineBoolSystem.mem_solutionSet_iff (E : AffineBoolSystem n) (x : Fin n → Bool) :
    x ∈ E.solutionSet ↔ E.Satisfies x := Iff.rfl

/-- The solution set of the empty affine Boolean system is `Set.univ`. -/
@[simp]
theorem AffineBoolSystem.solutionSet_nil :
    AffineBoolSystem.solutionSet ([] : AffineBoolSystem n) = Set.univ := by
  ext x; simp

/-- Prepending an equation intersects its solution set with the system's solution set. -/
theorem AffineBoolSystem.solutionSet_cons (eq : AffineBoolEq n) (E : AffineBoolSystem n) :
    AffineBoolSystem.solutionSet (eq :: E) = {x | eq.Satisfies x} ∩ E.solutionSet := by
  ext x
  change AffineBoolSystem.Satisfies (eq :: E) x ↔ eq.Satisfies x ∧ E.Satisfies x
  exact AffineBoolSystem.satisfies_cons eq E x

/-- The solution set of an appended affine system is the intersection of solution sets. -/
theorem AffineBoolSystem.solutionSet_append (E₁ E₂ : AffineBoolSystem n) :
    AffineBoolSystem.solutionSet (E₁ ++ E₂) = E₁.solutionSet ∩ E₂.solutionSet := by
  ext x
  change AffineBoolSystem.Satisfies (E₁ ++ E₂) x ↔ E₁.Satisfies x ∧ E₂.Satisfies x
  exact AffineBoolSystem.satisfies_append E₁ E₂ x

/-- Anti-monotonicity of affine solution sets under equation inclusion. -/
@[gcongr]
theorem AffineBoolSystem.solutionSet_anti {E₁ E₂ : AffineBoolSystem n} (hsub : E₁ ⊆ E₂) :
    E₂.solutionSet ⊆ E₁.solutionSet :=
  fun _ hx ↦ hx.mono hsub

/-- Closure of a Boolean relation under componentwise ternary XOR `x ⊕ y ⊕ z`. -/
def ClosedUnderAffineXor (S : Set (Fin n → Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (fun i ↦ boolAffine (x i) (y i) (z i)) ∈ S

/-- Characterization of `ClosedUnderAffineXor`. -/
theorem closedUnderAffineXor_iff (S : Set (Fin n → Bool)) :
    ClosedUnderAffineXor S ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (fun i ↦ boolAffine (x i) (y i) (z i)) ∈ S := Iff.rfl

/-- The empty relation is closed under componentwise ternary XOR. -/
@[simp]
theorem closedUnderAffineXor_empty : ClosedUnderAffineXor (∅ : Set (Fin n → Bool)) :=
  fun _ hx ↦ False.elim hx

/-- The full relation is closed under componentwise ternary XOR. -/
@[simp]
theorem closedUnderAffineXor_univ : ClosedUnderAffineXor (Set.univ : Set (Fin n → Bool)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Intersection preserves closure under componentwise ternary XOR. -/
theorem ClosedUnderAffineXor.inter {S₁ S₂ : Set (Fin n → Bool)}
    (h₁ : ClosedUnderAffineXor S₁) (h₂ : ClosedUnderAffineXor S₂) :
    ClosedUnderAffineXor (S₁ ∩ S₂) :=
  fun x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ z ⟨hz₁, hz₂⟩ ↦ ⟨h₁ x hx₁ y hy₁ z hz₁, h₂ x hx₂ y hy₂ z hz₂⟩

private def boolToZMod (b : Bool) : ZMod 2 := if b then 1 else 0

private def zmodToBool (z : ZMod 2) : Bool := z == 1

private lemma boolToZMod_zmodToBool (z : ZMod 2) : boolToZMod (zmodToBool z) = z := by
  fin_cases z <;> rfl

private lemma zmodToBool_boolToZMod (b : Bool) : zmodToBool (boolToZMod b) = b := by
  cases b <;> rfl

private lemma boolToZMod_xor (a b : Bool) :
    boolToZMod (xor a b) = boolToZMod a + boolToZMod b := by cases a <;> cases b <;> decide

private lemma boolToZMod_and (a b : Bool) :
    boolToZMod (a && b) = boolToZMod a * boolToZMod b := by cases a <;> cases b <;> decide

private lemma boolToZMod_boolAffine (a b c : Bool) :
    boolToZMod (boolAffine a b c) = boolToZMod a + boolToZMod b + boolToZMod c := by
  simp only [boolAffine, boolToZMod_xor]

private lemma zmod2_natCast_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ k % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma zmod2_natCast_eq_one_iff (k : ℕ) : (k : ZMod 2) = 1 ↔ k % 2 = 1 := by
  rw [← ZMod.natCast_mod k 2]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private lemma affineBoolEq_satisfies_iff_zmod (eq : AffineBoolEq n) (x : Fin n → Bool) :
    eq.Satisfies x ↔
      ∑ i : Fin n, boolToZMod (eq.coeffs i) * boolToZMod (x i) = boolToZMod eq.rhs := by
  have hsum : (∑ i : Fin n, boolToZMod (eq.coeffs i) * boolToZMod (x i)) =
      (((Finset.univ.filter fun i : Fin n ↦ eq.coeffs i && x i).card : ℕ) : ZMod 2) := by
    have h1 : ∀ i : Fin n, boolToZMod (eq.coeffs i) * boolToZMod (x i) =
        if (eq.coeffs i && x i) = true then (1 : ZMod 2) else 0 := fun i ↦ by
      rw [← boolToZMod_and]; cases eq.coeffs i && x i <;> rfl
    simp_rw [h1]; rw [Finset.sum_boole]
  rw [hsum, AffineBoolEq.satisfies_iff]
  cases hr : eq.rhs
  · simp only [Bool.false_eq_true, iff_false, boolToZMod, ↓reduceIte,
      zmod2_natCast_eq_zero_iff]; omega
  · simp only [iff_true, boolToZMod, ↓reduceIte, zmod2_natCast_eq_one_iff]

/-- Forward affine closure: any affine `𝔽₂`-linear system's solution set is closed under
ternary XOR. -/
theorem affineBoolSystem_closedUnderAffineXor (E : AffineBoolSystem n) :
    ClosedUnderAffineXor E.solutionSet := by
  intro x hx y hy z hz eq heqE
  rw [affineBoolEq_satisfies_iff_zmod]
  have hxeq := (affineBoolEq_satisfies_iff_zmod eq x).mp (hx eq heqE)
  have hyeq := (affineBoolEq_satisfies_iff_zmod eq y).mp (hy eq heqE)
  have hzeq := (affineBoolEq_satisfies_iff_zmod eq z).mp (hz eq heqE)
  calc ∑ i : Fin n, boolToZMod (eq.coeffs i) * boolToZMod (boolAffine (x i) (y i) (z i))
      = ∑ i : Fin n, (boolToZMod (eq.coeffs i) * boolToZMod (x i) +
          boolToZMod (eq.coeffs i) * boolToZMod (y i) +
          boolToZMod (eq.coeffs i) * boolToZMod (z i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [boolToZMod_boolAffine]; ring
    _ = (∑ i, boolToZMod (eq.coeffs i) * boolToZMod (x i)) +
        (∑ i, boolToZMod (eq.coeffs i) * boolToZMod (y i)) +
        (∑ i, boolToZMod (eq.coeffs i) * boolToZMod (z i)) := by simp [Finset.sum_add_distrib]
    _ = boolToZMod eq.rhs + boolToZMod eq.rhs + boolToZMod eq.rhs := by rw [hxeq, hyeq, hzeq]
    _ = boolToZMod eq.rhs := by rw [CharTwo.add_self_eq_zero, zero_add]

private lemma exists_orthog_vec_of_notMem
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) {u : Fin n → ZMod 2} (hu : u ∉ W) :
    ∃ a : Fin n → ZMod 2,
      (∀ w ∈ W, ∑ i : Fin n, a i * w i = 0) ∧ ∑ i : Fin n, a i * u i ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.Basis.ofVectorSpace (ZMod 2) ((Fin n → ZMod 2) ⧸ W)
  have hq : W.mkQ u ≠ 0 := fun h0 ↦ hu ((Submodule.Quotient.mk_eq_zero W).mp h0)
  have hrepr : b.repr (W.mkQ u) ≠ 0 := fun h0 ↦ hq (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (W.mkQ u) idx ≠ 0 := by
    by_contra hno; push Not at hno; exact hrepr (Finsupp.ext hno)
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (b.coord idx).comp W.mkQ
  let a : Fin n → ZMod 2 := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ v : Fin n → ZMod 2, φ v = ∑ i : Fin n, a i * v i := fun v ↦ by
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨a, fun w hw ↦ ?_, ?_⟩
  · rw [← hφ_eq w]; simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr hw]
  · rw [← hφ_eq u]; simpa [φ, Module.Basis.coord_apply] using hidx

private def affineTranslateSubmodule {S : Set (Fin n → Bool)} (hS : ClosedUnderAffineXor S)
    {x₀ : Fin n → Bool} (hx₀ : x₀ ∈ S) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {u | (fun i ↦ zmodToBool (u i + boolToZMod (x₀ i))) ∈ S}
  zero_mem' := by
    change (fun i ↦ zmodToBool ((0 : Fin n → ZMod 2) i + boolToZMod (x₀ i))) ∈ S
    simpa [zmodToBool_boolToZMod] using hx₀
  add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
    change (fun i ↦ zmodToBool ((u₁ + u₂) i + boolToZMod (x₀ i))) ∈ S
    have haff : (fun i ↦ zmodToBool ((u₁ + u₂) i + boolToZMod (x₀ i))) =
        fun i ↦ boolAffine (zmodToBool (u₁ i + boolToZMod (x₀ i)))
          (zmodToBool (u₂ i + boolToZMod (x₀ i))) (x₀ i) :=
      funext fun i ↦ by
        have h1 : boolToZMod (zmodToBool ((u₁ + u₂) i + boolToZMod (x₀ i))) =
            boolToZMod (boolAffine (zmodToBool (u₁ i + boolToZMod (x₀ i)))
              (zmodToBool (u₂ i + boolToZMod (x₀ i))) (x₀ i)) := by
          rw [boolToZMod_boolAffine]
          simp only [boolToZMod_zmodToBool, Pi.add_apply]
          calc u₁ i + u₂ i + boolToZMod (x₀ i)
              = u₁ i + u₂ i + boolToZMod (x₀ i) +
                  (boolToZMod (x₀ i) + boolToZMod (x₀ i)) := by
                  rw [CharTwo.add_self_eq_zero, add_zero]
            _ = (u₁ i + boolToZMod (x₀ i)) + (u₂ i + boolToZMod (x₀ i)) +
                  boolToZMod (x₀ i) := by ring
        simpa [zmodToBool_boolToZMod] using congrArg zmodToBool h1
    exact haff ▸ hS _ hu₁ _ hu₂ _ hx₀
  smul_mem' := fun c u hu ↦ by
    change (fun i ↦ zmodToBool ((c • u) i + boolToZMod (x₀ i))) ∈ S
    fin_cases c
    · change (fun i ↦ zmodToBool (((0 : ZMod 2) • u) i + boolToZMod (x₀ i))) ∈ S
      simpa [zmodToBool_boolToZMod] using hx₀
    · change (fun i ↦ zmodToBool (((1 : ZMod 2) • u) i + boolToZMod (x₀ i))) ∈ S
      simpa using hu

/-- **Schaefer's Affine `𝔽₂` Characterization (1978)**: for every `n : ℕ` (including `n = 0`),
`S ⊆ {0,1}^n` is the solution set of an affine `𝔽₂` system iff closed under ternary XOR. -/
theorem closedUnderAffineXor_iff_exists_affineBoolSystem (S : Set (Fin n → Bool)) :
    ClosedUnderAffineXor S ↔ ∃ E : AffineBoolSystem n, E.solutionSet = S := by
  refine ⟨fun hS ↦ ?_, fun ⟨E, hE⟩ ↦ hE ▸ affineBoolSystem_closedUnderAffineXor E⟩
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hSne
    let toVec : (Fin n → Bool) → (Fin n → ZMod 2) := fun x i ↦ boolToZMod (x i)
    let fromVec : (Fin n → ZMod 2) → (Fin n → Bool) := fun v i ↦ zmodToBool (v i)
    have hft : ∀ x, fromVec (toVec x) = x := fun x ↦ funext fun i ↦ zmodToBool_boolToZMod (x i)
    let v₀ := toVec x₀
    let W := affineTranslateSubmodule hS hx₀
    let orthVecs : List (Fin n → ZMod 2) :=
      (Finset.univ : Finset (Fin n → ZMod 2)).toList.filter fun a ↦
        decide (∀ w ∈ W, ∑ i : Fin n, a i * w i = 0)
    let E : AffineBoolSystem n :=
      orthVecs.map fun a ↦ ⟨fromVec a, zmodToBool (∑ i : Fin n, a i * v₀ i)⟩
    refine ⟨E, Set.ext fun x ↦ ?_⟩
    simp only [AffineBoolSystem.mem_solutionSet_iff, AffineBoolSystem.satisfies_iff]
    refine ⟨fun hxE ↦ ?_, fun hxS eq heqE ↦ ?_⟩
    · have huW : toVec x + v₀ ∈ W := by
        by_contra huNotW
        obtain ⟨a, haW, hau⟩ := exists_orthog_vec_of_notMem W huNotW
        have heqE : ⟨fromVec a, zmodToBool (∑ i : Fin n, a i * v₀ i)⟩ ∈ E :=
          List.mem_map.mpr ⟨a, by
            simp only [orthVecs, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            exact haW, rfl⟩
        have hsat := (affineBoolEq_satisfies_iff_zmod _ x).mp (hxE _ heqE)
        have hsat' : ∑ i : Fin n, a i * boolToZMod (x i) = ∑ i : Fin n, a i * v₀ i := by
          simpa [fromVec, boolToZMod_zmodToBool] using hsat
        apply hau
        calc ∑ i : Fin n, a i * (toVec x + v₀) i
            = (∑ i, a i * boolToZMod (x i)) + ∑ i, a i * v₀ i := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ by simp [toVec, mul_add]
          _ = 0 := by rw [hsat', CharTwo.add_self_eq_zero]
      have hback : fromVec (toVec x + v₀ + v₀) ∈ S := huW
      have hcancel : toVec x + v₀ + v₀ = toVec x := funext fun i ↦ by
        simp [add_assoc, CharTwo.add_self_eq_zero]
      rwa [hcancel, hft] at hback
    · obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp heqE
      simp only [orthVecs, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
        decide_eq_true_eq] at haMem
      have huW : toVec x + v₀ ∈ W := by
        change fromVec (toVec x + v₀ + v₀) ∈ S
        have hcancel : toVec x + v₀ + v₀ = toVec x := funext fun i ↦ by
          simp [add_assoc, CharTwo.add_self_eq_zero]
        rwa [hcancel, hft]
      have h0 := haMem _ huW
      rw [affineBoolEq_satisfies_iff_zmod]; simp only [fromVec, boolToZMod_zmodToBool]
      have hsplit : (∑ i : Fin n, a i * boolToZMod (x i)) + ∑ i : Fin n, a i * v₀ i = 0 := by
        rw [← Finset.sum_add_distrib]; simpa [toVec, mul_add] using h0
      simpa [add_assoc, CharTwo.add_self_eq_zero] using
        congrArg (· + ∑ i : Fin n, a i * v₀ i) hsplit
  · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne; subst hSempty
    exact ⟨[⟨fun _ ↦ false, true⟩], Set.ext fun x ↦ by simp [AffineBoolSystem.satisfies_iff]⟩

end Affine

/-- The 2-variable parity hyperplane `x₀ ⊕ x₁ = true` is affine `𝔽₂`-definable and closed under
ternary XOR. -/
theorem parityHyperplane_closedUnderAffineXor :
    AffineBoolSystem.solutionSet ([⟨fun _ ↦ true, true⟩] : AffineBoolSystem 2) =
      {x : Fin 2 → Bool | xor (x 0) (x 1) = true} ∧
    ClosedUnderAffineXor {x : Fin 2 → Bool | xor (x 0) (x 1) = true} := by
  let E : AffineBoolSystem 2 := [⟨fun _ ↦ true, true⟩]
  have hsol : E.solutionSet = {x : Fin 2 → Bool | xor (x 0) (x 1) = true} := by
    ext x
    simp only [AffineBoolSystem.mem_solutionSet_iff, AffineBoolSystem.satisfies_iff, E,
      List.mem_singleton, forall_eq, AffineBoolEq.satisfies_iff, Set.mem_ofPred_eq]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    · have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
      rw [hx, hx0, hx1]; decide
  exact ⟨hsol, hsol ▸ affineBoolSystem_closedUnderAffineXor E⟩

/-- The graph of 2-input `AND` is not closed under ternary XOR and is not affine
`𝔽₂`-definable. -/
theorem andGraph_not_closedUnderAffineXor :
    ¬ ClosedUnderAffineXor {x : Fin 3 → Bool | x 2 = (x 0 && x 1)} ∧
    ¬ ∃ E : AffineBoolSystem 3, E.solutionSet = {x : Fin 3 → Bool | x 2 = (x 0 && x 1)} := by
  set S : Set (Fin 3 → Bool) := {x | x 2 = (x 0 && x 1)}
  have hnot : ¬ ClosedUnderAffineXor S := fun h ↦ by
    have ha := h ![false, false, false] rfl ![true, false, false] rfl ![false, true, false] rfl
    simp [S, boolAffine] at ha
  exact ⟨hnot, fun hex ↦ hnot ((closedUnderAffineXor_iff_exists_affineBoolSystem S).mpr hex)⟩

/-! ## Section 4: Fourier–Chow Degree-≤1 Parameters and Chow's Theorem -/

section FourierChow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized degree-`0` Fourier–Chow parameter
`f̂(∅) = 2^{-|ι|} ∑_x boolSignVec f x` of a Boolean function `f : (ι → Bool) → Bool`. -/
noncomputable def chowZeroParam (f : (ι → Bool) → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ x : ι → Bool, BooleanFunction.boolSignVec f x

/-- Normalized degree-`1` Fourier–Chow parameter
`f̂({i}) = 2^{-|ι|} ∑_x boolSignVec f x * boolSignVec x i` at coordinate `i : ι`. -/
noncomputable def chowDegOneParam (f : (ι → Bool) → Bool) (i : ι) : ℝ :=
  (1 / (2 : ℝ) ^ Fintype.card ι) *
    ∑ x : ι → Bool, BooleanFunction.boolSignVec f x * BooleanFunction.boolSignVec x i

/-- Negating the output of a Boolean function negates its normalized degree-`0` Fourier–Chow
parameter. -/
@[simp]
theorem chowZeroParam_not (f : (ι → Bool) → Bool) :
    chowZeroParam (fun x ↦ !f x) = -chowZeroParam f := by
  have hpt : ∀ x : ι → Bool,
      BooleanFunction.boolSignVec (fun y ↦ !f y) x = -BooleanFunction.boolSignVec f x := by
    intro x; rw [BooleanFunction.boolSignVec_apply, BooleanFunction.boolSignVec_apply]
    cases f x <;> norm_num
  simp only [chowZeroParam, hpt, Finset.sum_neg_distrib, mul_neg]

/-- Negating the output of a Boolean function negates its normalized degree-`1` Fourier–Chow
parameters. -/
@[simp]
theorem chowDegOneParam_not (f : (ι → Bool) → Bool) (i : ι) :
    chowDegOneParam (fun x ↦ !f x) i = -chowDegOneParam f i := by
  have hpt : ∀ x : ι → Bool,
      BooleanFunction.boolSignVec (fun y ↦ !f y) x * BooleanFunction.boolSignVec x i =
        -(BooleanFunction.boolSignVec f x * BooleanFunction.boolSignVec x i) := fun x ↦ by
    by_cases hfx : f x = true <;> by_cases hxi : x i = true <;>
      simp [BooleanFunction.boolSignVec_apply, hfx, hxi]
  simp only [chowDegOneParam, hpt, Finset.sum_neg_distrib, mul_neg]

private def flipCoordEquiv (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := funext fun j ↦ by by_cases h : j = i <;> simp [h]
  right_inv x := funext fun j ↦ by by_cases h : j = i <;> simp [h]

private lemma sum_boolSignVec_coord_eq_zero (i : ι) :
    ∑ x : ι → Bool, BooleanFunction.boolSignVec x i = 0 := by
  have hneg : ∑ x : ι → Bool, BooleanFunction.boolSignVec x i =
      ∑ x : ι → Bool, -BooleanFunction.boolSignVec x i := by
    refine Fintype.sum_equiv (flipCoordEquiv i) _ _ fun x ↦ ?_
    simp only [flipCoordEquiv, Equiv.coe_fn_mk, BooleanFunction.boolSignVec_apply,
      Function.update_self]
    cases x i <;> norm_num
  rw [Finset.sum_neg_distrib] at hneg
  linarith

private lemma sum_boolSignVec_mul_coord_eq_zero {i j : ι} (hij : j ≠ i) :
    ∑ x : ι → Bool, BooleanFunction.boolSignVec x i * BooleanFunction.boolSignVec x j = 0 := by
  have hneg : ∑ x : ι → Bool,
        BooleanFunction.boolSignVec x i * BooleanFunction.boolSignVec x j =
      ∑ x : ι → Bool,
        -(BooleanFunction.boolSignVec x i * BooleanFunction.boolSignVec x j) := by
    refine Fintype.sum_equiv (flipCoordEquiv i) _ _ fun x ↦ ?_
    simp only [flipCoordEquiv, Equiv.coe_fn_mk, BooleanFunction.boolSignVec_apply,
      Function.update_self, Function.update_of_ne hij]
    cases x i <;> cases x j <;> norm_num
  rw [Finset.sum_neg_distrib] at hneg
  linarith

private lemma card_pi_bool :
    (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
  simp [Fintype.card_pi]

/-- Exact affine relation between the normalized degree-`0` Fourier–Chow parameter `chowZeroParam`
and the canonical true-count `BooleanFunction.chowTotal`. -/
theorem chowZeroParam_eq_chowTotal (f : (ι → Bool) → Bool) :
    chowZeroParam f =
      2 * (BooleanFunction.chowTotal f : ℝ) / (2 : ℝ) ^ Fintype.card ι - 1 := by
  have hsum : ∑ x : ι → Bool, BooleanFunction.boolSignVec f x =
      2 * (BooleanFunction.chowTotal f : ℝ) - (2 : ℝ) ^ Fintype.card ι := by
    have hpt : ∀ x : ι → Bool,
        BooleanFunction.boolSignVec f x = (if f x = true then (2 : ℝ) else 0) - 1 := fun x ↦ by
      rw [BooleanFunction.boolSignVec_apply]; cases f x <;> norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, card_pi_bool]
    have hfilt : (∑ x : ι → Bool, if f x = true then (2 : ℝ) else 0) =
        2 * (BooleanFunction.chowTotal f : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        BooleanFunction.chowTotal_def, mul_comm]
    rw [hfilt]
  have hpos : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  dsimp only [chowZeroParam]
  rw [hsum]
  field_simp [hpos]

/-- Exact affine relation between the normalized degree-`1` Fourier–Chow parameter `chowDegOneParam`
and canonical `BooleanFunction.chowCoordWeight` and `BooleanFunction.chowTotal`. -/
theorem chowDegOneParam_eq_chowCoordWeight (f : (ι → Bool) → Bool) (i : ι) :
    chowDegOneParam f i =
      (4 * (BooleanFunction.chowCoordWeight f i : ℝ) - 2 * (BooleanFunction.chowTotal f : ℝ)) /
        (2 : ℝ) ^ Fintype.card ι := by
  have hsum : ∑ x : ι → Bool, BooleanFunction.boolSignVec f x * BooleanFunction.boolSignVec x i =
      4 * (BooleanFunction.chowCoordWeight f i : ℝ) - 2 * (BooleanFunction.chowTotal f : ℝ) := by
    have hpt : ∀ x : ι → Bool,
        BooleanFunction.boolSignVec f x * BooleanFunction.boolSignVec x i =
          (if (f x && x i) = true then (4 : ℝ) else 0) -
          (if f x = true then (2 : ℝ) else 0) -
          BooleanFunction.boolSignVec x i := fun x ↦ by
      rw [BooleanFunction.boolSignVec_apply, BooleanFunction.boolSignVec_apply]
      cases f x <;> cases x i <;> norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, sum_boolSignVec_coord_eq_zero i, sub_zero]
    have hcw : (∑ x : ι → Bool, if (f x && x i) = true then (4 : ℝ) else 0) =
        4 * (BooleanFunction.chowCoordWeight f i : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        BooleanFunction.chowCoordWeight_def, mul_comm]
    have hct : (∑ x : ι → Bool, if f x = true then (2 : ℝ) else 0) =
        2 * (BooleanFunction.chowTotal f : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        BooleanFunction.chowTotal_def, mul_comm]
    rw [hcw, hct]
  have hpos : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  dsimp only [chowDegOneParam]
  rw [hsum]
  field_simp [hpos]

/-- Equality of normalized degree-`0` Fourier–Chow parameters is equivalent to equality of
canonical `BooleanFunction.chowTotal` counts. -/
theorem chowZeroParam_eq_iff_chowTotal_eq (f g : (ι → Bool) → Bool) :
    chowZeroParam f = chowZeroParam g ↔
      BooleanFunction.chowTotal f = BooleanFunction.chowTotal g := by
  rw [chowZeroParam_eq_chowTotal, chowZeroParam_eq_chowTotal]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  constructor
  · intro h
    have hsub : 2 * (BooleanFunction.chowTotal f : ℝ) / (2 : ℝ) ^ Fintype.card ι =
        2 * (BooleanFunction.chowTotal g : ℝ) / (2 : ℝ) ^ Fintype.card ι := by linarith
    have hmul : 2 * (BooleanFunction.chowTotal f : ℝ) = 2 * (BooleanFunction.chowTotal g : ℝ) :=
      (div_left_inj₀ hpos.ne').mp hsub
    exact Nat.cast_injective (by linarith : (BooleanFunction.chowTotal f : ℝ) =
      (BooleanFunction.chowTotal g : ℝ))
  · intro h; rw [h]

/-- Given equal `BooleanFunction.chowTotal`, equality of `chowDegOneParam` at `i` is equivalent to
equality of canonical `BooleanFunction.chowCoordWeight` at `i`. -/
theorem chowDegOneParam_eq_iff_chowCoordWeight_eq_of_chowTotal_eq
    {f g : (ι → Bool) → Bool} (htot : BooleanFunction.chowTotal f = BooleanFunction.chowTotal g)
    (i : ι) :
    chowDegOneParam f i = chowDegOneParam g i ↔
      BooleanFunction.chowCoordWeight f i = BooleanFunction.chowCoordWeight g i := by
  rw [chowDegOneParam_eq_chowCoordWeight, chowDegOneParam_eq_chowCoordWeight, htot]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  constructor
  · intro h
    have hnum := (div_left_inj₀ hpos.ne').mp h
    exact Nat.cast_injective (by linarith : (BooleanFunction.chowCoordWeight f i : ℝ) =
      (BooleanFunction.chowCoordWeight g i : ℝ))
  · intro h; rw [h]

/-- **Chow's Theorem (1961)** on canonical `BooleanFunction.IsLinearThreshold`: any linear
threshold Boolean function `f` is uniquely determined among *all* Boolean functions `g` by its
normalized degree-`≤ 1` Fourier–Chow parameters `chowZeroParam` and `chowDegOneParam`. -/
theorem chowTheorem_linearThreshold_uniqueMoments {f g : (ι → Bool) → Bool}
    (hf : BooleanFunction.IsLinearThreshold f) (h0 : chowZeroParam f = chowZeroParam g)
    (h1 : ∀ i : ι, chowDegOneParam f i = chowDegOneParam g i) : f = g := by
  have htot : BooleanFunction.chowTotal f = BooleanFunction.chowTotal g :=
    (chowZeroParam_eq_iff_chowTotal_eq f g).mp h0
  have hcoord : ∀ i : ι,
      BooleanFunction.chowCoordWeight f i = BooleanFunction.chowCoordWeight g i := fun i ↦
    (chowDegOneParam_eq_iff_chowCoordWeight_eq_of_chowTotal_eq htot i).mp (h1 i)
  exact BooleanFunction.eq_of_isLinearThreshold_of_chow_eq hf htot hcoord

/-- Every dictator `BooleanFunction.boolDictator i` is a linear threshold function with
Fourier–Chow parameters `f̂(∅) = 0`, `f̂({i}) = 1`, and `f̂({j}) = 0` for `j ≠ i`. -/
theorem dictator_isLinearThreshold_chowParams (i : ι) :
    BooleanFunction.IsLinearThreshold (BooleanFunction.boolDictator i) ∧
    chowZeroParam (BooleanFunction.boolDictator i) = 0 ∧
    chowDegOneParam (BooleanFunction.boolDictator i) i = 1 ∧
    ∀ j : ι, j ≠ i → chowDegOneParam (BooleanFunction.boolDictator i) j = 0 := by
  refine ⟨BooleanFunction.isLinearThreshold_boolDictator i, ?_, ?_, fun j hji ↦ ?_⟩
  · dsimp only [chowZeroParam]
    have hsum : (∑ x : ι → Bool, BooleanFunction.boolSignVec (BooleanFunction.boolDictator i) x) =
        ∑ x : ι → Bool, BooleanFunction.boolSignVec x i :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [BooleanFunction.boolSignVec_apply, BooleanFunction.boolSignVec_apply,
          BooleanFunction.boolDictator_apply]
    rw [hsum, sum_boolSignVec_coord_eq_zero i, mul_zero]
  · dsimp only [chowDegOneParam]
    have hsum : (∑ x : ι → Bool,
          BooleanFunction.boolSignVec (BooleanFunction.boolDictator i) x *
            BooleanFunction.boolSignVec x i) = (2 : ℝ) ^ Fintype.card ι := by
      have h1 : ∀ x : ι → Bool,
          BooleanFunction.boolSignVec (BooleanFunction.boolDictator i) x *
            BooleanFunction.boolSignVec x i = 1 := fun x ↦ by
        rw [BooleanFunction.boolSignVec_apply, BooleanFunction.boolSignVec_apply,
          BooleanFunction.boolDictator_apply]
        cases x i <;> simp
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_pi_bool]
    have hpos : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
    rw [hsum]; field_simp [hpos]
  · dsimp only [chowDegOneParam]
    have hsum : (∑ x : ι → Bool,
          BooleanFunction.boolSignVec (BooleanFunction.boolDictator i) x *
            BooleanFunction.boolSignVec x j) =
        ∑ x : ι → Bool, BooleanFunction.boolSignVec x i * BooleanFunction.boolSignVec x j :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum, sum_boolSignVec_mul_coord_eq_zero hji, mul_zero]

end FourierChow

section FourierChowExamples

/-- The 3-variable odd majority `BooleanFunction.oddMajority 1` is a linear threshold function
with Fourier–Chow parameters `f̂(∅) = 0` and `f̂({i}) = 1/2` for all `i : Fin 3`. -/
theorem oddMajority1_isLinearThreshold_chowParams :
    BooleanFunction.IsLinearThreshold (BooleanFunction.oddMajority 1) ∧
    chowZeroParam (BooleanFunction.oddMajority 1) = 0 ∧
    ∀ i : Fin 3, chowDegOneParam (BooleanFunction.oddMajority 1) i = 1 / 2 := by
  have htot : BooleanFunction.chowTotal (BooleanFunction.oddMajority 1) = 4 := by decide
  have hcw : ∀ i : Fin 3,
      BooleanFunction.chowCoordWeight (BooleanFunction.oddMajority 1) i = 3 := by decide
  refine ⟨BooleanFunction.isLinearThreshold_oddMajority 1, ?_, fun i ↦ ?_⟩
  · rw [chowZeroParam_eq_chowTotal, htot]; norm_num
  · rw [chowDegOneParam_eq_chowCoordWeight, htot, hcw i]; norm_num

/-- Sharpness for Chow's theorem: `BooleanFunction.xorTwo` is not a linear threshold function and
shares all degree-`≤ 1` Fourier–Chow parameters `(0, 0, 0)` with its negation. -/
theorem xorTwo_not_ltf_and_same_chow_as_xnorTwo :
    ¬ BooleanFunction.IsLinearThreshold BooleanFunction.xorTwo ∧
    BooleanFunction.xorTwo ≠ (fun x ↦ !BooleanFunction.xorTwo x) ∧
    chowZeroParam BooleanFunction.xorTwo = 0 ∧
    chowZeroParam (fun x ↦ !BooleanFunction.xorTwo x) = 0 ∧
    (∀ i : Fin 2, chowDegOneParam BooleanFunction.xorTwo i = 0) ∧
    (∀ i : Fin 2, chowDegOneParam (fun x ↦ !BooleanFunction.xorTwo x) i = 0) := by
  let g : (Fin 2 → Bool) → Bool := fun x ↦ !BooleanFunction.xorTwo x
  have hne : BooleanFunction.xorTwo ≠ g := fun heq ↦ by
    have := congrFun heq ![false, false]
    simp [g, BooleanFunction.xorTwo_apply] at this
  have htot_f : BooleanFunction.chowTotal BooleanFunction.xorTwo = 2 := by decide
  have hcw_f : ∀ i : Fin 2,
      BooleanFunction.chowCoordWeight BooleanFunction.xorTwo i = 1 := by decide
  refine ⟨BooleanFunction.not_isLinearThreshold_xorTwo, hne, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [chowZeroParam_eq_chowTotal, htot_f]; norm_num
  · rw [show chowZeroParam g = -chowZeroParam BooleanFunction.xorTwo from chowZeroParam_not _,
      chowZeroParam_eq_chowTotal, htot_f]; norm_num
  · rw [chowDegOneParam_eq_chowCoordWeight, htot_f, hcw_f i]; norm_num
  · rw [show chowDegOneParam g i = -chowDegOneParam BooleanFunction.xorTwo i from
      chowDegOneParam_not _ _, chowDegOneParam_eq_chowCoordWeight, htot_f, hcw_f i]; norm_num

end FourierChowExamples

end PaperLib.Data.Bool
