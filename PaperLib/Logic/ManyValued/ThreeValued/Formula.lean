module

public import PaperLib.Logic.ManyValued.ThreeValued.Scheme

/-!
# Constant-Free Propositional Atom Support, Valuations, and Partial Sharpenings

This module extends `PaperLib.Logic.ManyValued.ThreeValued` and
`PaperLib.Logic.ManyValued.ThreeValued.Scheme` with typeclass-free atom support, syntactic
operations, function-like three-valued valuations, localized partial sharpenings, and list
evaluation laws on `PropositionalFormula` under standard Lean axioms:

1. **Atom support, syntactic transformations, and list combinators (`PropositionalFormula`)**:
   - Typeclass-free propositional atom sets `PaperLib.ThreeValuedLogic.PropositionalFormula.atoms`,
     finiteness (`atoms_finite`), nonemptiness (`atoms_nonempty`), and exact bridges to the
     decidable `Finset` variable support `PropositionalFormula.vars` (`coe_vars`,
     `mem_vars_iff_mem_atoms`, `vars_nonempty`).
   - Atom-set naturality under variable renaming (`atoms_renameVars`), variable-equivalence lifting
     (`renameVarsEquiv`), monadic simultaneous substitution (`bind`, `atoms_bind`), involutive
     syntactic De Morgan duality (`dual`, `dual_dual`, `atoms_dual`), and typeclass-free nonempty
     list conjunction and disjunction combinators (`conjList`, `disjList`, `atoms_conjList`,
     `atoms_disjList`).
   - Typeclass-free locality and substitution laws for classical Boolean evaluation
     (`evalBool_congr`, `evalBool_bind`, `evalBool_conjList_eq_true_iff`,
     `evalBool_conjList_eq_false_iff`, `evalBool_disjList_eq_true_iff`,
     `evalBool_disjList_eq_false_iff`) and three-valued scheme evaluation (`evalScheme_congr`,
     `evalScheme_bind`).
2. **Three-valued valuations, partial sharpenings, and list evaluation (`ThreeValuedScheme`)**:
   - Function-like valuation wrapper `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation`
     evaluating formulas via `evalScheme`, canonical assignment equivalence (`equivAssign`),
     Boolean valuation lifting (`ofBool`), constant-middle valuation (`constMid`), localized
     partial sharpenings with respect to `KleeneThreeChain.fittingLE` (`IsPartialSharpening`),
     and canonical classical sharpenings (`toBool`, `classicalSharpening`,
     `isPartialSharpening_classicalSharpening`).
   - Classical agreement and Boolean-value closure (`IsBooleanNormal.eval_ofBool`,
     `IsBooleanNormal.isBooleanVal_eval_of_atoms`), informational monotonicity and classical
     stability under partial sharpenings (`IsMonotonic.eval_fittingLE_of_atoms`,
     `IsMonotonic.eval_eq_of_ne_mid_of_isPartialSharpening`), middle-value preservation
     (`eval_eq_mid_of_forall_atoms_eq_mid`, `eval_constMid`, `exists_atom_ne_mid_of_eval_ne_mid`),
     Weak Kleene infectiousness (`weakKleene_eval_eq_mid_iff`, `weakKleene_eval_ne_mid_iff`),
     and list evaluation laws for `conjList` and `disjList`.

## Main definitions

- `PaperLib.ThreeValuedLogic.PropositionalFormula.atoms`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.renameVarsEquiv`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.bind`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.dual`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.conjList`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.disjList`: atom support, syntactic operations,
  and nonempty list conjunction/disjunction combinators on constant-free propositional formulas.
- `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.equivAssign`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.ofBool`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.constMid`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.IsPartialSharpening`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.toBool`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.Valuation.classicalSharpening`: function-like
  three-valued valuations, canonical valuations, and localized partial sharpenings.

## Main results

- `PaperLib.ThreeValuedLogic.PropositionalFormula.atoms_finite`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.atoms_nonempty`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.coe_vars`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.atoms_conjList`,
  `PaperLib.ThreeValuedLogic.PropositionalFormula.atoms_disjList`: finiteness, nonemptiness,
  `vars` bridge, and list-union characterization of propositional atom support.
- `PaperLib.ThreeValuedLogic.evalScheme_congr`,
  `PaperLib.ThreeValuedLogic.evalScheme_bind`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.IsBooleanNormal.eval_ofBool`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.IsBooleanNormal.isBooleanVal_eval_of_atoms`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.IsMonotonic.eval_fittingLE_of_atoms`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.eval_eq_mid_of_forall_atoms_eq_mid`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.weakKleene_eval_eq_mid_iff`: locality, substitution,
  classical agreement, informational monotonicity, sharpening stability
  (`IsMonotonic.eval_eq_of_ne_mid_of_isPartialSharpening`), middle-value preservation, and Weak
  Kleene infectiousness under standard Lean axioms.

## References

- B. Da Ré, D. Szmuc, E. Chemla, and P. Égré, *On three-valued presentations of classical logic*,
  The Review of Symbolic Logic **17** (2024), no. 3, 682–704, `DOI: 10.1017/s1755020323000114`.
- S. C. Kleene, *Introduction to Metamathematics*, North-Holland, 1952.
- D. A. Bochvar, *On a three-valued logical calculus and its application to the analysis of the
  paradoxes of the classical extended functional calculus*, History and Philosophy of Logic (1981),
  `DOI: 10.1080/01445348108837023`.
-/

public section

namespace PaperLib.ThreeValuedLogic

open PaperLib.KleeneThreeChain

@[elab_as_elim]
private lemma nonemptyListRec {V : Type*} {P : (l : List (PropositionalFormula V)) → l ≠ [] → Prop}
    (l : List (PropositionalFormula V)) (hl : l ≠ [])
    (singleton : ∀ φ hl, P [φ] hl)
    (cons : ∀ φ ψ tl hl, P (ψ :: tl) (List.cons_ne_nil ψ tl) → P (φ :: ψ :: tl) hl) :
    P l hl :=
  match l, hl with
  | [], hl => absurd rfl hl
  | [φ], hl => singleton φ hl
  | φ :: ψ :: tl, hl =>
    cons φ ψ tl hl (nonemptyListRec (ψ :: tl) (List.cons_ne_nil ψ tl) singleton cons)

/-! ### Atom support, syntactic transformations, and list combinators -/

namespace PropositionalFormula

section Syntax

variable {V W U : Type*}

/-- Set of propositional atoms occurring in a constant-free formula `φ`, requiring no decidability
assumptions on `V`. -/
@[expose] def atoms : PropositionalFormula V → Set V
  | .atom p => {p}
  | .neg φ => φ.atoms
  | .conj φ ψ => φ.atoms ∪ ψ.atoms
  | .disj φ ψ => φ.atoms ∪ ψ.atoms

/-- Atom set of a propositional variable atom `atom p`. -/
@[simp, grind =] theorem atoms_atom (p : V) : (atom p).atoms = {p} := rfl

/-- Atom set of a negated formula `neg φ`. -/
@[simp, grind =] theorem atoms_neg (φ : PropositionalFormula V) : (neg φ).atoms = φ.atoms := rfl

/-- Atom set of a conjunction `conj φ ψ`. -/
@[simp, grind =] theorem atoms_conj (φ ψ : PropositionalFormula V) :
    (conj φ ψ).atoms = φ.atoms ∪ ψ.atoms := rfl

/-- Atom set of a disjunction `disj φ ψ`. -/
@[simp, grind =] theorem atoms_disj (φ ψ : PropositionalFormula V) :
    (disj φ ψ).atoms = φ.atoms ∪ ψ.atoms := rfl

/-- Every constant-free propositional formula contains only finitely many atoms. -/
theorem atoms_finite (φ : PropositionalFormula V) : φ.atoms.Finite := by
  induction φ with
  | atom p => exact Set.finite_singleton p
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | disj _ _ ih₁ ih₂ => exact ih₁.union ih₂

/-- Every constant-free propositional formula contains at least one atom. -/
theorem atoms_nonempty (φ : PropositionalFormula V) : φ.atoms.Nonempty := by
  induction φ with
  | atom p => exact Set.singleton_nonempty p
  | neg _ ih => exact ih
  | conj _ _ ih₁ _ => exact ih₁.inl
  | disj _ _ ih₁ _ => exact ih₁.inl

/-- Coercing `PropositionalFormula.vars` to `Set V` recovers `PropositionalFormula.atoms`. -/
@[simp, grind =]
theorem coe_vars [DecidableEq V] (φ : PropositionalFormula V) :
    (φ.vars : Set V) = φ.atoms := by
  induction φ with
  | atom p => simp
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Membership in `PropositionalFormula.vars` coincides with membership in
`PropositionalFormula.atoms`. -/
@[simp, grind =]
theorem mem_vars_iff_mem_atoms [DecidableEq V] {p : V} {φ : PropositionalFormula V} :
    p ∈ φ.vars ↔ p ∈ φ.atoms := by
  rw [← Finset.mem_coe, coe_vars]

/-- `PropositionalFormula.vars` is always nonempty. -/
theorem vars_nonempty [DecidableEq V] (φ : PropositionalFormula V) :
    φ.vars.Nonempty := by
  rw [← Finset.coe_nonempty, coe_vars]
  exact φ.atoms_nonempty

/-- Atom set of a renamed formula `φ.renameVars f`. -/
@[simp, grind =]
theorem atoms_renameVars (f : V → W) (φ : PropositionalFormula V) :
    (φ.renameVars f).atoms = f '' φ.atoms := by
  induction φ with
  | atom p => simp
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | disj _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]

/-- Equivalence on `PropositionalFormula` induced by a variable equivalence `e : V ≃ W`. -/
@[expose] def renameVarsEquiv (e : V ≃ W) : PropositionalFormula V ≃ PropositionalFormula W where
  toFun := renameVars e
  invFun := renameVars e.symm
  left_inv φ := by rw [← renameVars_comp, Equiv.symm_comp_self, renameVars_id]
  right_inv ψ := by rw [← renameVars_comp, Equiv.self_comp_symm, renameVars_id]

/-- Forward application of `PropositionalFormula.renameVarsEquiv`. -/
@[simp, grind =] theorem renameVarsEquiv_apply (e : V ≃ W) (φ : PropositionalFormula V) :
    renameVarsEquiv e φ = φ.renameVars e := rfl

/-- Inverse application of `PropositionalFormula.renameVarsEquiv`. -/
@[simp, grind =] theorem renameVarsEquiv_symm_apply (e : V ≃ W) (ψ : PropositionalFormula W) :
    (renameVarsEquiv e).symm ψ = ψ.renameVars e.symm := rfl

/-- Simultaneous propositional substitution replacing each atom `p : V` by `σ p`. -/
@[expose] def bind (σ : V → PropositionalFormula W) :
    PropositionalFormula V → PropositionalFormula W
  | .atom p => σ p
  | .neg φ => .neg (φ.bind σ)
  | .conj φ ψ => .conj (φ.bind σ) (ψ.bind σ)
  | .disj φ ψ => .disj (φ.bind σ) (ψ.bind σ)

/-- Substitution `bind` on an atomic formula `atom p`. -/
@[simp, grind =] theorem bind_atom (σ : V → PropositionalFormula W) (p : V) :
    (atom p).bind σ = σ p := rfl

/-- Substitution `bind` on a negated formula `neg φ`. -/
@[simp, grind =] theorem bind_neg (σ : V → PropositionalFormula W) (φ : PropositionalFormula V) :
    (neg φ).bind σ = neg (φ.bind σ) := rfl

/-- Substitution `bind` on a conjunction `conj φ ψ`. -/
@[simp, grind =] theorem bind_conj (σ : V → PropositionalFormula W)
    (φ ψ : PropositionalFormula V) :
    (conj φ ψ).bind σ = conj (φ.bind σ) (ψ.bind σ) := rfl

/-- Substitution `bind` on a disjunction `disj φ ψ`. -/
@[simp, grind =] theorem bind_disj (σ : V → PropositionalFormula W)
    (φ ψ : PropositionalFormula V) :
    (disj φ ψ).bind σ = disj (φ.bind σ) (ψ.bind σ) := rfl

/-- Atom set of a substituted formula `φ.bind σ`. -/
@[simp, grind =]
theorem atoms_bind (σ : V → PropositionalFormula W) (φ : PropositionalFormula V) :
    (φ.bind σ).atoms = ⋃ p ∈ φ.atoms, (σ p).atoms := by
  induction φ with
  | atom p => simp
  | neg _ ih => exact ih
  | conj φ ψ ih₁ ih₂ => rw [bind_conj, atoms_conj, atoms_conj, Set.biUnion_union, ih₁, ih₂]
  | disj φ ψ ih₁ ih₂ => rw [bind_disj, atoms_disj, atoms_disj, Set.biUnion_union, ih₁, ih₂]

/-- De Morgan syntactic dual swapping `conj` and `disj` while preserving atoms and `neg`. -/
@[expose] def dual : PropositionalFormula V → PropositionalFormula V
  | .atom p => .atom p
  | .neg φ => .neg φ.dual
  | .conj φ ψ => .disj φ.dual ψ.dual
  | .disj φ ψ => .conj φ.dual ψ.dual

/-- De Morgan dual of an atomic formula `atom p`. -/
@[simp, grind =] theorem dual_atom (p : V) : (atom p).dual = atom p := rfl

/-- De Morgan dual of a negated formula `neg φ`. -/
@[simp, grind =] theorem dual_neg (φ : PropositionalFormula V) : (neg φ).dual = neg φ.dual := rfl

/-- De Morgan dual of a conjunction `conj φ ψ`. -/
@[simp, grind =] theorem dual_conj (φ ψ : PropositionalFormula V) :
    (conj φ ψ).dual = disj φ.dual ψ.dual := rfl

/-- De Morgan dual of a disjunction `disj φ ψ`. -/
@[simp, grind =] theorem dual_disj (φ ψ : PropositionalFormula V) :
    (disj φ ψ).dual = conj φ.dual ψ.dual := rfl

/-- `PropositionalFormula.dual` is an involution. -/
@[simp, grind =]
theorem dual_dual (φ : PropositionalFormula V) : φ.dual.dual = φ := by
  induction φ <;> simp_all

/-- `PropositionalFormula.dual` preserves the set of propositional atoms. -/
@[simp, grind =]
theorem atoms_dual (φ : PropositionalFormula V) : φ.dual.atoms = φ.atoms := by
  induction φ <;> simp_all

/-! ### Nonempty list conjunction and disjunction combinators -/

/-- Right-associated conjunction of a nonempty list of constant-free formulas, requiring zero
typeclasses on `V`. -/
@[expose] def conjList : (l : List (PropositionalFormula V)) → l ≠ [] → PropositionalFormula V
  | [φ], _ => φ
  | φ :: ψ :: tl, _ => .conj φ (conjList (ψ :: tl) (List.cons_ne_nil ψ tl))

/-- Right-associated disjunction of a nonempty list of constant-free formulas, requiring zero
typeclasses on `V`. -/
@[expose] def disjList : (l : List (PropositionalFormula V)) → l ≠ [] → PropositionalFormula V
  | [φ], _ => φ
  | φ :: ψ :: tl, _ => .disj φ (disjList (ψ :: tl) (List.cons_ne_nil ψ tl))

/-- `conjList` on a singleton list `[φ]` reduces to `φ`. -/
@[simp, grind =]
theorem conjList_singleton (φ : PropositionalFormula V)
    (hl : [φ] ≠ [] := List.cons_ne_nil φ []) :
    conjList [φ] hl = φ := rfl

/-- `conjList` on a list of length at least $2$ splits off the head conjunct. -/
@[simp, grind =]
theorem conjList_cons_cons (φ ψ : PropositionalFormula V) (tl : List (PropositionalFormula V))
    (hl : φ :: ψ :: tl ≠ [] := List.cons_ne_nil φ (ψ :: tl)) :
    conjList (φ :: ψ :: tl) hl = .conj φ (conjList (ψ :: tl) (List.cons_ne_nil ψ tl)) := rfl

/-- Cons unfolding rule for `PropositionalFormula.conjList` when the tail `tl` is nonempty. -/
theorem conjList_cons (φ : PropositionalFormula V) {tl : List (PropositionalFormula V)}
    (htl : tl ≠ []) (hl : φ :: tl ≠ [] := List.cons_ne_nil φ tl) :
    conjList (φ :: tl) hl = .conj φ (conjList tl htl) := by
  cases tl with
  | nil => exact absurd rfl htl
  | cons ψ tl' => rfl

/-- `disjList` on a singleton list `[φ]` reduces to `φ`. -/
@[simp, grind =]
theorem disjList_singleton (φ : PropositionalFormula V)
    (hl : [φ] ≠ [] := List.cons_ne_nil φ []) :
    disjList [φ] hl = φ := rfl

/-- `disjList` on a list of length at least $2$ splits off the head disjunct. -/
@[simp, grind =]
theorem disjList_cons_cons (φ ψ : PropositionalFormula V) (tl : List (PropositionalFormula V))
    (hl : φ :: ψ :: tl ≠ [] := List.cons_ne_nil φ (ψ :: tl)) :
    disjList (φ :: ψ :: tl) hl = .disj φ (disjList (ψ :: tl) (List.cons_ne_nil ψ tl)) := rfl

/-- Cons unfolding rule for `PropositionalFormula.disjList` when the tail `tl` is nonempty. -/
theorem disjList_cons (φ : PropositionalFormula V) {tl : List (PropositionalFormula V)}
    (htl : tl ≠ []) (hl : φ :: tl ≠ [] := List.cons_ne_nil φ tl) :
    disjList (φ :: tl) hl = .disj φ (disjList tl htl) := by
  cases tl with
  | nil => exact absurd rfl htl
  | cons ψ tl' => rfl

/-- The atom set of `conjList l hl` is the union of `φ.atoms` over `φ ∈ l`. -/
@[simp, grind =]
theorem atoms_conjList (l : List (PropositionalFormula V)) (hl : l ≠ []) :
    (conjList l hl).atoms = ⋃ φ ∈ l, φ.atoms := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  rw [conjList_cons_cons, atoms_conj, ih]
  ext p
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_cons, exists_eq_or_imp]

/-- Subset characterization for the atom set of `conjList l hl`. -/
theorem atoms_conjList_subset_iff {l : List (PropositionalFormula V)} (hl : l ≠ []) {S : Set V} :
    (conjList l hl).atoms ⊆ S ↔ ∀ φ ∈ l, φ.atoms ⊆ S := by
  rw [atoms_conjList, Set.iUnion₂_subset_iff]

/-- The atom set of `disjList l hl` is the union of `φ.atoms` over `φ ∈ l`. -/
@[simp, grind =]
theorem atoms_disjList (l : List (PropositionalFormula V)) (hl : l ≠ []) :
    (disjList l hl).atoms = ⋃ φ ∈ l, φ.atoms := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  rw [disjList_cons_cons, atoms_disj, ih]
  ext p
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_cons, exists_eq_or_imp]

/-- Subset characterization for the atom set of `disjList l hl`. -/
theorem atoms_disjList_subset_iff {l : List (PropositionalFormula V)} (hl : l ≠ []) {S : Set V} :
    (disjList l hl).atoms ⊆ S ↔ ∀ φ ∈ l, φ.atoms ⊆ S := by
  rw [atoms_disjList, Set.iUnion₂_subset_iff]

end Syntax

/-! ### Locality, substitution, and list laws for classical Boolean evaluation -/

section EvalBool

variable {V W : Type*}

/-- Classical Boolean evaluation depends only on the values of `b` on `φ.atoms`. -/
theorem evalBool_congr {b b' : V → Bool} {φ : PropositionalFormula V}
    (h : ∀ p ∈ φ.atoms, b p = b' p) : φ.evalBool b = φ.evalBool b' := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih => exact congrArg Bool.not (ih h)
  | conj _ _ ih₁ ih₂ =>
    exact congrArg₂ and
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | disj _ _ ih₁ ih₂ =>
    exact congrArg₂ or
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))

/-- Substitution law for `PropositionalFormula.evalBool` under `PropositionalFormula.bind`. -/
@[simp, grind =]
theorem evalBool_bind (b : W → Bool) (σ : V → PropositionalFormula W)
    (φ : PropositionalFormula V) :
    (φ.bind σ).evalBool b = φ.evalBool (fun p ↦ (σ p).evalBool b) := by
  induction φ <;> simp_all

/-- Classical Boolean evaluation of `conjList l hl` is `true` if and only if every member of `l`
evaluates to `true`. -/
@[grind =]
theorem evalBool_conjList_eq_true_iff (b : V → Bool) (l : List (PropositionalFormula V))
    (hl : l ≠ []) :
    (conjList l hl).evalBool b = true ↔ ∀ φ ∈ l, φ.evalBool b = true := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  simp only [conjList_cons_cons, evalBool_conj, Bool.and_eq_true, ih, List.mem_cons,
    forall_eq_or_imp]

/-- Classical Boolean evaluation of `conjList l hl` is `false` if and only if some member of `l`
evaluates to `false`. -/
@[grind =]
theorem evalBool_conjList_eq_false_iff (b : V → Bool) (l : List (PropositionalFormula V))
    (hl : l ≠ []) :
    (conjList l hl).evalBool b = false ↔ ∃ φ ∈ l, φ.evalBool b = false := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  simp only [conjList_cons_cons, evalBool_conj, Bool.and_eq_false_iff, ih, List.mem_cons,
    exists_eq_or_imp]

/-- Classical Boolean evaluation of `disjList l hl` is `true` if and only if some member of `l`
evaluates to `true`. -/
@[grind =]
theorem evalBool_disjList_eq_true_iff (b : V → Bool) (l : List (PropositionalFormula V))
    (hl : l ≠ []) :
    (disjList l hl).evalBool b = true ↔ ∃ φ ∈ l, φ.evalBool b = true := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  simp only [disjList_cons_cons, evalBool_disj, Bool.or_eq_true, ih, List.mem_cons,
    exists_eq_or_imp]

/-- Classical Boolean evaluation of `disjList l hl` is `false` if and only if every member of `l`
evaluates to `false`. -/
@[grind =]
theorem evalBool_disjList_eq_false_iff (b : V → Bool) (l : List (PropositionalFormula V))
    (hl : l ≠ []) :
    (disjList l hl).evalBool b = false ↔ ∀ φ ∈ l, φ.evalBool b = false := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  simp only [disjList_cons_cons, evalBool_disj, Bool.or_eq_false_iff, ih, List.mem_cons,
    forall_eq_or_imp]

end EvalBool

end PropositionalFormula

/-! ### Locality and substitution for three-valued scheme evaluation -/

section EvalScheme

variable {V W : Type*}

/-- Three-valued evaluation `evalScheme` depends only on the atomic assignment restricted to
`φ.atoms`. -/
theorem evalScheme_congr {X : ThreeValuedScheme} {w w' : V → KleeneThreeChain}
    {φ : PropositionalFormula V} (h : ∀ p ∈ φ.atoms, w p = w' p) :
    evalScheme X w φ = evalScheme X w' φ := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih => exact congrArg X.negOp (ih h)
  | conj _ _ ih₁ ih₂ =>
    exact congrArg₂ X.conjOp
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | disj _ _ ih₁ ih₂ =>
    exact congrArg₂ X.disjOp
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))

/-- Substitution law for `evalScheme` under `PropositionalFormula.bind`. -/
@[simp, grind =]
theorem evalScheme_bind (X : ThreeValuedScheme) (w : W → KleeneThreeChain)
    (σ : V → PropositionalFormula W) (φ : PropositionalFormula V) :
    evalScheme X w (φ.bind σ) = evalScheme X (fun p ↦ evalScheme X w (σ p)) φ := by
  induction φ <;> simp_all

end EvalScheme

/-! ### Three-valued valuations, partial sharpenings, and monotonicity/infectiousness laws -/

namespace ThreeValuedScheme

/-- A three-valued `X`-valuation on propositional variables `V`, coercing via `FunLike` to formula
evaluation `PropositionalFormula V → KleeneThreeChain` under the scheme `X`. -/
@[ext]
structure Valuation (X : ThreeValuedScheme) (V : Type*) where
  /-- Atomic truth-value assignment on propositional variables `V`. -/
  assign : V → KleeneThreeChain

namespace Valuation

variable {X : ThreeValuedScheme} {V : Type*}

/-- Function-like instance evaluating a valuation `v : X.Valuation V` on
`PropositionalFormula V` via `evalScheme`. -/
instance instFunLike : FunLike (X.Valuation V) (PropositionalFormula V) KleeneThreeChain where
  coe v φ := evalScheme X v.assign φ
  coe_injective v₁ v₂ h := by
    ext p
    exact congrFun h (.atom p)

/-- Applying a valuation `v : X.Valuation V` to `φ` agrees with `evalScheme X v.assign φ`. -/
theorem eval_eq_evalScheme (v : X.Valuation V) (φ : PropositionalFormula V) :
    v φ = evalScheme X v.assign φ :=
  rfl

/-- Canonical equivalence between `X.Valuation V` and atomic assignments `V → KleeneThreeChain`. -/
@[expose] def equivAssign (X : ThreeValuedScheme) (V : Type*) :
    X.Valuation V ≃ (V → KleeneThreeChain) where
  toFun v := v.assign
  invFun w := ⟨w⟩
  left_inv v := by cases v; rfl
  right_inv _ := rfl

/-- Forward application of `ThreeValuedScheme.Valuation.equivAssign`. -/
@[simp, grind =]
theorem equivAssign_apply (v : X.Valuation V) : equivAssign X V v = v.assign := rfl

/-- Inverse application of `ThreeValuedScheme.Valuation.equivAssign`. -/
@[simp, grind =]
theorem equivAssign_symm_apply (w : V → KleeneThreeChain) :
    (equivAssign X V).symm w = ⟨w⟩ := rfl

/-- Valuation evaluation on an atomic formula `PropositionalFormula.atom p`. -/
@[simp, grind =]
theorem eval_atom (v : X.Valuation V) (p : V) : v (.atom p) = v.assign p := rfl

/-- Valuation evaluation on a negated formula `PropositionalFormula.neg φ`. -/
@[simp, grind =]
theorem eval_neg (v : X.Valuation V) (φ : PropositionalFormula V) :
    v (.neg φ) = X.negOp (v φ) := rfl

/-- Valuation evaluation on a conjunction `PropositionalFormula.conj φ ψ`. -/
@[simp, grind =]
theorem eval_conj (v : X.Valuation V) (φ ψ : PropositionalFormula V) :
    v (.conj φ ψ) = X.conjOp (v φ) (v ψ) := rfl

/-- Valuation evaluation on a disjunction `PropositionalFormula.disj φ ψ`. -/
@[simp, grind =]
theorem eval_disj (v : X.Valuation V) (φ ψ : PropositionalFormula V) :
    v (.disj φ ψ) = X.disjOp (v φ) (v ψ) := rfl

/-- Two `X`-valuations agreeing on every atom in `φ.atoms` assign the same truth value to `φ`. -/
theorem eval_congr {v v' : X.Valuation V} {φ : PropositionalFormula V}
    (h : ∀ p ∈ φ.atoms, v (.atom p) = v' (.atom p)) : v φ = v' φ :=
  evalScheme_congr h

/-- Extensionality of `X.Valuation V` via atomic formulas `PropositionalFormula.atom p`. -/
theorem ext_atom {v v' : X.Valuation V} (h : ∀ p : V, v (.atom p) = v' (.atom p)) : v = v' := by
  ext p
  exact h p

/-- Lift a classical Boolean assignment `b : V → Bool` to an `X`-valuation via
`KleeneThreeChain.fromBool`. -/
@[expose] def ofBool (X : ThreeValuedScheme) (b : V → Bool) : X.Valuation V :=
  ⟨fromBool ∘ b⟩

/-- Atomic assignment of `ThreeValuedScheme.Valuation.ofBool`. -/
@[simp, grind =]
theorem ofBool_assign (X : ThreeValuedScheme) (b : V → Bool) (p : V) :
    (ofBool X b).assign p = fromBool (b p) :=
  rfl

/-- Constant-$\tfrac{1}{2}$ valuation assigning `KleeneThreeChain.mid` to every variable in `V`. -/
@[expose] def constMid (X : ThreeValuedScheme) (V : Type*) : X.Valuation V :=
  ⟨fun _ ↦ .mid⟩

/-- Atomic assignment of `ThreeValuedScheme.Valuation.constMid`. -/
@[simp, grind =]
theorem constMid_assign (X : ThreeValuedScheme) (p : V) :
    (constMid X V).assign p = .mid :=
  rfl

/-- A valuation `v'` is a partial sharpening of `v` over a set of variables `S` ($v \le_i^S v'$)
if `v (.atom p)` lies informationally below `v' (.atom p)` under `KleeneThreeChain.fittingLE` for
all `p ∈ S`. -/
@[expose] def IsPartialSharpening (S : Set V) (v v' : X.Valuation V) : Prop :=
  ∀ p ∈ S, fittingLE (v (.atom p)) (v' (.atom p))

/-- Logical characterization of `ThreeValuedScheme.Valuation.IsPartialSharpening`. -/
@[grind =]
theorem isPartialSharpening_iff (S : Set V) (v v' : X.Valuation V) :
    v.IsPartialSharpening S v' ↔ ∀ p ∈ S, fittingLE (v (.atom p)) (v' (.atom p)) :=
  Iff.rfl

/-- Reflexivity of `ThreeValuedScheme.Valuation.IsPartialSharpening`. -/
theorem IsPartialSharpening.refl (S : Set V) (v : X.Valuation V) :
    v.IsPartialSharpening S v :=
  fun p _ ↦ fittingLE_refl (v (.atom p))

/-- Transitivity of `ThreeValuedScheme.Valuation.IsPartialSharpening` on a fixed variable set
`S`. -/
theorem IsPartialSharpening.trans {S : Set V} {v₁ v₂ v₃ : X.Valuation V}
    (h₁₂ : v₁.IsPartialSharpening S v₂) (h₂₃ : v₂.IsPartialSharpening S v₃) :
    v₁.IsPartialSharpening S v₃ :=
  fun p hp ↦ fittingLE_trans (h₁₂ p hp) (h₂₃ p hp)

/-- Antitone restriction of `IsPartialSharpening` to a subset `T ⊆ S`. -/
theorem IsPartialSharpening.mono {S T : Set V} {v v' : X.Valuation V}
    (hTS : T ⊆ S) (h : v.IsPartialSharpening S v') : v.IsPartialSharpening T v' :=
  fun p hp ↦ h p (hTS hp)

/-- Union of partial sharpenings over `S` and `T` yields a partial sharpening over `S ∪ T`. -/
theorem IsPartialSharpening.union {S T : Set V} {v v' : X.Valuation V}
    (hS : v.IsPartialSharpening S v') (hT : v.IsPartialSharpening T v') :
    v.IsPartialSharpening (S ∪ T) v' := by
  rintro p (hp | hp)
  · exact hS p hp
  · exact hT p hp

/-- Classical Boolean assignment collapsing `KleeneThreeChain.top` to `true` and both
`KleeneThreeChain.bot` and `KleeneThreeChain.mid` to `false`. -/
@[expose] def toBool (v : X.Valuation V) (p : V) : Bool :=
  collapser false (v.assign p)

/-- `v.toBool p = true` if and only if `v.assign p = .top`. -/
@[simp, grind =]
theorem toBool_eq_true_iff (v : X.Valuation V) (p : V) :
    v.toBool p = true ↔ v.assign p = .top :=
  collapser_false_eq_true_iff (v.assign p)

/-- Canonical classical sharpening `ofBool X v.toBool` sending `mid` atoms to `bot` while preserving
all classical atoms `top` and `bot`. -/
@[expose] def classicalSharpening (v : X.Valuation V) : X.Valuation V :=
  ofBool X v.toBool

/-- Atomic assignment of `ThreeValuedScheme.Valuation.classicalSharpening`. -/
@[simp, grind =]
theorem classicalSharpening_assign (v : X.Valuation V) (p : V) :
    v.classicalSharpening.assign p = fromBool (v.toBool p) :=
  rfl

/-- For every valuation `v` and variable set `S`, `v.classicalSharpening` is a partial sharpening of
`v` on `S`. -/
theorem isPartialSharpening_classicalSharpening (v : X.Valuation V) (S : Set V) :
    v.IsPartialSharpening S v.classicalSharpening := by
  intro p _
  simp only [eval_atom, classicalSharpening_assign, toBool]
  cases v.assign p <;> decide

end Valuation

section Properties

variable {X : ThreeValuedScheme} {V : Type*}

/-- Under a Boolean normal scheme `X`, evaluating `Valuation.ofBool X b` on any formula `φ` agrees
with classical Boolean evaluation `φ.evalBool b`. -/
theorem IsBooleanNormal.eval_ofBool (hbn : X.IsBooleanNormal) (b : V → Bool)
    (φ : PropositionalFormula V) :
    Valuation.ofBool X b φ = fromBool (φ.evalBool b) :=
  evalScheme_fromBool hbn b φ

/-- Under a Boolean normal scheme `X`, if every atom in `φ.atoms` receives a Boolean truth value,
then `v φ` is a Boolean truth value. -/
theorem IsBooleanNormal.isBooleanVal_eval_of_atoms (hbn : X.IsBooleanNormal) {v : X.Valuation V}
    {φ : PropositionalFormula V} (hcl : ∀ p ∈ φ.atoms, IsBooleanVal (v (.atom p))) :
    IsBooleanVal (v φ) := by
  induction φ with
  | atom p => exact hcl p (Set.mem_singleton p)
  | neg φ ih => exact hbn.isBooleanVal_negOp (ih hcl)
  | conj φ ψ ih₁ ih₂ =>
    exact hbn.isBooleanVal_conjOp
      (ih₁ fun p hp ↦ hcl p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ hcl p (Set.mem_union_right _ hp))
  | disj φ ψ ih₁ ih₂ =>
    exact hbn.isBooleanVal_disjOp
      (ih₁ fun p hp ↦ hcl p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ hcl p (Set.mem_union_right _ hp))

/-- Informational monotonicity on formulas: if `X` is monotonic and `v'` is a partial sharpening of
`v` on `φ.atoms`, then `KleeneThreeChain.fittingLE (v φ) (v' φ)`. -/
theorem IsMonotonic.eval_fittingLE_of_atoms (hmono : X.IsMonotonic) {v v' : X.Valuation V}
    {φ : PropositionalFormula V} (hsharp : v.IsPartialSharpening φ.atoms v') :
    fittingLE (v φ) (v' φ) := by
  induction φ with
  | atom p => exact hsharp p (Set.mem_singleton p)
  | neg φ ih => exact hmono.negOp_fittingLE (ih hsharp)
  | conj φ ψ ih₁ ih₂ =>
    exact hmono.conjOp_fittingLE
      (ih₁ (hsharp.mono Set.subset_union_left))
      (ih₂ (hsharp.mono Set.subset_union_right))
  | disj φ ψ ih₁ ih₂ =>
    exact hmono.disjOp_fittingLE
      (ih₁ (hsharp.mono Set.subset_union_left))
      (ih₂ (hsharp.mono Set.subset_union_right))

/-- Classical stability under partial sharpenings: if `X` is monotonic, `v φ ≠ .mid`, and `v'` is a
partial sharpening of `v` on `φ.atoms`, then `v' φ = v φ`. -/
theorem IsMonotonic.eval_eq_of_ne_mid_of_isPartialSharpening (hmono : X.IsMonotonic)
    {v v' : X.Valuation V} {φ : PropositionalFormula V} (hne : v φ ≠ .mid)
    (hsharp : v.IsPartialSharpening φ.atoms v') : v' φ = v φ :=
  (eq_of_ne_mid_of_fittingLE hne (hmono.eval_fittingLE_of_atoms hsharp)).symm

/-- In any Boolean normal, informationally monotonic scheme `X`, if every atom in `φ.atoms`
evaluates to `KleeneThreeChain.mid`, then `v φ = .mid`. -/
theorem eval_eq_mid_of_forall_atoms_eq_mid (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic)
    {v : X.Valuation V} {φ : PropositionalFormula V} (hmid : ∀ p ∈ φ.atoms, v (.atom p) = .mid) :
    v φ = .mid := by
  induction φ with
  | atom p => exact hmid p (Set.mem_singleton p)
  | neg φ ih =>
    rw [Valuation.eval_neg, ih hmid, negOp_mid hbn hmono]
  | conj φ ψ ih₁ ih₂ =>
    rw [Valuation.eval_conj,
      ih₁ fun p hp ↦ hmid p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ hmid p (Set.mem_union_right _ hp),
      conjOp_mid_mid hbn hmono]
  | disj φ ψ ih₁ ih₂ =>
    rw [Valuation.eval_disj,
      ih₁ fun p hp ↦ hmid p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ hmid p (Set.mem_union_right _ hp),
      disjOp_mid_mid hbn hmono]

/-- Evaluating `Valuation.constMid X V` on any constant-free formula yields `KleeneThreeChain.mid`
whenever `X` is Boolean normal and monotonic. -/
theorem eval_constMid (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic)
    (φ : PropositionalFormula V) :
    Valuation.constMid X V φ = .mid :=
  eval_eq_mid_of_forall_atoms_eq_mid hbn hmono fun _ _ ↦ rfl

/-- Contrapositive of middle-value preservation: in a Boolean normal monotonic scheme, if
`v φ ≠ .mid`, then at least one atom in `φ.atoms` receives a classical truth value. -/
theorem exists_atom_ne_mid_of_eval_ne_mid (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic)
    {v : X.Valuation V} {φ : PropositionalFormula V} (hne : v φ ≠ .mid) :
    ∃ p ∈ φ.atoms, v (.atom p) ≠ .mid := by
  by_contra h
  push Not at h
  exact hne (eval_eq_mid_of_forall_atoms_eq_mid hbn hmono h)

/-- Weak Kleene infectiousness: under `weakKleeneScheme`, a formula `φ` evaluates to
`KleeneThreeChain.mid` if and only if some atom in `φ.atoms` evaluates to `KleeneThreeChain.mid`. -/
theorem weakKleene_eval_eq_mid_iff (v : weakKleeneScheme.Valuation V)
    (φ : PropositionalFormula V) :
    v φ = .mid ↔ ∃ p ∈ φ.atoms, v (.atom p) = .mid := by
  induction φ with
  | atom p => simp
  | neg φ ih =>
    rw [Valuation.eval_neg, weakKleeneScheme_negOp, inv_eq_mid_iff,
      PropositionalFormula.atoms_neg, ih]
  | conj φ ψ ih₁ ih₂ =>
    rw [Valuation.eval_conj, weakKleeneScheme_conjOp, ← ConjKind.eval_wk_eq_weakKleeneConj,
      ConjKind.eval_wk_eq_mid_iff, ih₁, ih₂]
    simp only [PropositionalFormula.atoms_conj, Set.mem_union, exists_or, or_and_right]
  | disj φ ψ ih₁ ih₂ =>
    rw [Valuation.eval_disj, weakKleeneScheme_disjOp, ← DisjKind.eval_wk_eq_weakKleeneDisj,
      DisjKind.eval_wk_eq_mid_iff, ih₁, ih₂]
    simp only [PropositionalFormula.atoms_disj, Set.mem_union, exists_or, or_and_right]

/-- Weak Kleene classicality characterization: under `weakKleeneScheme`, `v φ ≠ .mid` if and only
if every atom in `φ.atoms` receives a Boolean truth value. -/
theorem weakKleene_eval_ne_mid_iff (v : weakKleeneScheme.Valuation V)
    (φ : PropositionalFormula V) :
    v φ ≠ .mid ↔ ∀ p ∈ φ.atoms, IsBooleanVal (v (.atom p)) := by
  rw [ne_eq, weakKleene_eval_eq_mid_iff]
  push Not
  simp_rw [isBooleanVal_iff_ne_mid]

/-! ### List conjunction and disjunction evaluation laws -/

/-- Under any Boolean normal scheme `X`, if every member of `l` evaluates to `.top`, then
`conjList l hl` evaluates to `.top`. -/
theorem IsBooleanNormal.eval_conjList_eq_top_of_forall (hbn : X.IsBooleanNormal)
    {v : X.Valuation V} {l : List (PropositionalFormula V)} (hl : l ≠ [])
    (htop : ∀ φ ∈ l, v φ = .top) : v (PropositionalFormula.conjList l hl) = .top := by
  revert htop
  refine nonemptyListRec l hl (fun φ _ h ↦ h φ (List.mem_singleton_self φ)) fun φ ψ tl _ ih h ↦ ?_
  rw [PropositionalFormula.conjList_cons_cons, Valuation.eval_conj,
    h φ (List.mem_cons_self ..), ih (fun θ hθ ↦ h θ (List.mem_cons_of_mem φ hθ)),
    hbn.conjOp_top_top]

/-- Under any Boolean normal scheme `X`, if every member of `l` evaluates to `.bot`, then
`disjList l hl` evaluates to `.bot`. -/
theorem IsBooleanNormal.eval_disjList_eq_bot_of_forall (hbn : X.IsBooleanNormal)
    {v : X.Valuation V} {l : List (PropositionalFormula V)} (hl : l ≠ [])
    (hbot : ∀ φ ∈ l, v φ = .bot) : v (PropositionalFormula.disjList l hl) = .bot := by
  revert hbot
  refine nonemptyListRec l hl (fun φ _ h ↦ h φ (List.mem_singleton_self φ)) fun φ ψ tl _ ih h ↦ ?_
  rw [PropositionalFormula.disjList_cons_cons, Valuation.eval_disj,
    h φ (List.mem_cons_self ..), ih (fun θ hθ ↦ h θ (List.mem_cons_of_mem φ hθ)),
    hbn.disjOp_bot_bot]

/-- Under any Boolean normal scheme `X`, if every member of `l` receives a Boolean truth value,
then `conjList l hl` receives a Boolean truth value. -/
theorem IsBooleanNormal.isBooleanVal_eval_conjList (hbn : X.IsBooleanNormal)
    {v : X.Valuation V} {l : List (PropositionalFormula V)} (hl : l ≠ [])
    (hcl : ∀ φ ∈ l, IsBooleanVal (v φ)) :
    IsBooleanVal (v (PropositionalFormula.conjList l hl)) := by
  revert hcl
  refine nonemptyListRec l hl (fun φ _ h ↦ h φ (List.mem_singleton_self φ)) fun φ ψ tl _ ih h ↦ ?_
  rw [PropositionalFormula.conjList_cons_cons, Valuation.eval_conj]
  exact hbn.isBooleanVal_conjOp (h φ (List.mem_cons_self ..))
    (ih fun θ hθ ↦ h θ (List.mem_cons_of_mem φ hθ))

/-- Under any Boolean normal scheme `X`, if every member of `l` receives a Boolean truth value,
then `disjList l hl` receives a Boolean truth value. -/
theorem IsBooleanNormal.isBooleanVal_eval_disjList (hbn : X.IsBooleanNormal)
    {v : X.Valuation V} {l : List (PropositionalFormula V)} (hl : l ≠ [])
    (hcl : ∀ φ ∈ l, IsBooleanVal (v φ)) :
    IsBooleanVal (v (PropositionalFormula.disjList l hl)) := by
  revert hcl
  refine nonemptyListRec l hl (fun φ _ h ↦ h φ (List.mem_singleton_self φ)) fun φ ψ tl _ ih h ↦ ?_
  rw [PropositionalFormula.disjList_cons_cons, Valuation.eval_disj]
  exact hbn.isBooleanVal_disjOp (h φ (List.mem_cons_self ..))
    (ih fun θ hθ ↦ h θ (List.mem_cons_of_mem φ hθ))

private lemma conjOp_eq_top_iff_of_isBooleanVal {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal)
    {x y : KleeneThreeChain} (hx : IsBooleanVal x) (hy : IsBooleanVal y) :
    X.conjOp x y = .top ↔ x = .top ∧ y = .top := by
  obtain ⟨b₁, rfl⟩ := eq_fromBool_of_isBooleanVal hx
  obtain ⟨b₂, rfl⟩ := eq_fromBool_of_isBooleanVal hy
  rw [hbn.conjOp_fromBool, fromBool_eq_top_iff, Bool.and_eq_true,
    fromBool_eq_top_iff, fromBool_eq_top_iff]

private lemma conjOp_eq_bot_iff_of_isBooleanVal {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal)
    {x y : KleeneThreeChain} (hx : IsBooleanVal x) (hy : IsBooleanVal y) :
    X.conjOp x y = .bot ↔ x = .bot ∨ y = .bot := by
  obtain ⟨b₁, rfl⟩ := eq_fromBool_of_isBooleanVal hx
  obtain ⟨b₂, rfl⟩ := eq_fromBool_of_isBooleanVal hy
  rw [hbn.conjOp_fromBool, fromBool_eq_bot_iff, Bool.and_eq_false_iff,
    fromBool_eq_bot_iff, fromBool_eq_bot_iff]

private lemma disjOp_eq_bot_iff_of_isBooleanVal {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal)
    {x y : KleeneThreeChain} (hx : IsBooleanVal x) (hy : IsBooleanVal y) :
    X.disjOp x y = .bot ↔ x = .bot ∧ y = .bot := by
  obtain ⟨b₁, rfl⟩ := eq_fromBool_of_isBooleanVal hx
  obtain ⟨b₂, rfl⟩ := eq_fromBool_of_isBooleanVal hy
  rw [hbn.disjOp_fromBool, fromBool_eq_bot_iff, Bool.or_eq_false_iff,
    fromBool_eq_bot_iff, fromBool_eq_bot_iff]

private lemma disjOp_eq_top_iff_of_isBooleanVal {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal)
    {x y : KleeneThreeChain} (hx : IsBooleanVal x) (hy : IsBooleanVal y) :
    X.disjOp x y = .top ↔ x = .top ∨ y = .top := by
  obtain ⟨b₁, rfl⟩ := eq_fromBool_of_isBooleanVal hx
  obtain ⟨b₂, rfl⟩ := eq_fromBool_of_isBooleanVal hy
  rw [hbn.disjOp_fromBool, fromBool_eq_top_iff, Bool.or_eq_true,
    fromBool_eq_top_iff, fromBool_eq_top_iff]

/-- Under any Boolean normal scheme `X`, when every formula in `l` evaluates to a Boolean truth
value, `conjList l hl` evaluates to `.top` if and only if every member evaluates to `.top`. -/
theorem IsBooleanNormal.eval_conjList_eq_top_iff_of_isBooleanVal (hbn : X.IsBooleanNormal)
    {v : X.Valuation V} {l : List (PropositionalFormula V)} (hl : l ≠ [])
    (hcl : ∀ φ ∈ l, IsBooleanVal (v φ)) :
    v (PropositionalFormula.conjList l hl) = .top ↔ ∀ φ ∈ l, v φ = .top := by
  revert hcl
  refine nonemptyListRec l hl (fun φ _ _ ↦ by simp) fun φ ψ tl _ ih h ↦ ?_
  have htl : ∀ θ ∈ ψ :: tl, IsBooleanVal (v θ) :=
    fun θ hθ ↦ h θ (List.mem_cons_of_mem φ hθ)
  rw [PropositionalFormula.conjList_cons_cons, Valuation.eval_conj,
    conjOp_eq_top_iff_of_isBooleanVal hbn (h φ (List.mem_cons_self ..))
      (hbn.isBooleanVal_eval_conjList (List.cons_ne_nil ψ tl) htl),
    ih htl]
  simp only [List.mem_cons, forall_eq_or_imp]

/-- Under any Boolean normal scheme `X`, when every formula in `l` evaluates to a Boolean truth
value, `conjList l hl` evaluates to `.bot` if and only if some member evaluates to `.bot`. -/
theorem IsBooleanNormal.eval_conjList_eq_bot_iff_of_isBooleanVal (hbn : X.IsBooleanNormal)
    {v : X.Valuation V} {l : List (PropositionalFormula V)} (hl : l ≠ [])
    (hcl : ∀ φ ∈ l, IsBooleanVal (v φ)) :
    v (PropositionalFormula.conjList l hl) = .bot ↔ ∃ φ ∈ l, v φ = .bot := by
  revert hcl
  refine nonemptyListRec l hl (fun φ _ _ ↦ by simp) fun φ ψ tl _ ih h ↦ ?_
  have htl : ∀ θ ∈ ψ :: tl, IsBooleanVal (v θ) :=
    fun θ hθ ↦ h θ (List.mem_cons_of_mem φ hθ)
  rw [PropositionalFormula.conjList_cons_cons, Valuation.eval_conj,
    conjOp_eq_bot_iff_of_isBooleanVal hbn (h φ (List.mem_cons_self ..))
      (hbn.isBooleanVal_eval_conjList (List.cons_ne_nil ψ tl) htl),
    ih htl]
  simp only [List.mem_cons, exists_eq_or_imp]

/-- Under any Boolean normal scheme `X`, when every formula in `l` evaluates to a Boolean truth
value, `disjList l hl` evaluates to `.bot` if and only if every member evaluates to `.bot`. -/
theorem IsBooleanNormal.eval_disjList_eq_bot_iff_of_isBooleanVal (hbn : X.IsBooleanNormal)
    {v : X.Valuation V} {l : List (PropositionalFormula V)} (hl : l ≠ [])
    (hcl : ∀ φ ∈ l, IsBooleanVal (v φ)) :
    v (PropositionalFormula.disjList l hl) = .bot ↔ ∀ φ ∈ l, v φ = .bot := by
  revert hcl
  refine nonemptyListRec l hl (fun φ _ _ ↦ by simp) fun φ ψ tl _ ih h ↦ ?_
  have htl : ∀ θ ∈ ψ :: tl, IsBooleanVal (v θ) :=
    fun θ hθ ↦ h θ (List.mem_cons_of_mem φ hθ)
  rw [PropositionalFormula.disjList_cons_cons, Valuation.eval_disj,
    disjOp_eq_bot_iff_of_isBooleanVal hbn (h φ (List.mem_cons_self ..))
      (hbn.isBooleanVal_eval_disjList (List.cons_ne_nil ψ tl) htl),
    ih htl]
  simp only [List.mem_cons, forall_eq_or_imp]

/-- Under any Boolean normal scheme `X`, when every formula in `l` evaluates to a Boolean truth
value, `disjList l hl` evaluates to `.top` if and only if some member evaluates to `.top`. -/
theorem IsBooleanNormal.eval_disjList_eq_top_iff_of_isBooleanVal (hbn : X.IsBooleanNormal)
    {v : X.Valuation V} {l : List (PropositionalFormula V)} (hl : l ≠ [])
    (hcl : ∀ φ ∈ l, IsBooleanVal (v φ)) :
    v (PropositionalFormula.disjList l hl) = .top ↔ ∃ φ ∈ l, v φ = .top := by
  revert hcl
  refine nonemptyListRec l hl (fun φ _ _ ↦ by simp) fun φ ψ tl _ ih h ↦ ?_
  have htl : ∀ θ ∈ ψ :: tl, IsBooleanVal (v θ) :=
    fun θ hθ ↦ h θ (List.mem_cons_of_mem φ hθ)
  rw [PropositionalFormula.disjList_cons_cons, Valuation.eval_disj,
    disjOp_eq_top_iff_of_isBooleanVal hbn (h φ (List.mem_cons_self ..))
      (hbn.isBooleanVal_eval_disjList (List.cons_ne_nil ψ tl) htl),
    ih htl]
  simp only [List.mem_cons, exists_eq_or_imp]

/-- Under `ofKinds c d` (for any Kleene conjunction `c` and disjunction `d`), `conjList l hl`
evaluates to `.top` if and only if every member of `l` evaluates to `.top`. -/
theorem eval_conjList_ofKinds_eq_top_iff {c : ConjKind} {d : DisjKind}
    (v : (ofKinds c d).Valuation V) (l : List (PropositionalFormula V)) (hl : l ≠ []) :
    v (PropositionalFormula.conjList l hl) = .top ↔ ∀ φ ∈ l, v φ = .top := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  rw [PropositionalFormula.conjList_cons_cons, Valuation.eval_conj, ofKinds_conjOp,
    ConjKind.eval_eq_top_iff, ih]
  simp only [List.mem_cons, forall_eq_or_imp]

/-- Under Strong Kleene conjunction `ofKinds .sk d` (for any disjunction kind `d`), `conjList l hl`
evaluates to `.top` if and only if every member of `l` evaluates to `.top`. -/
theorem eval_conjList_ofKinds_sk_eq_top_iff {d : DisjKind}
    (v : (ofKinds .sk d).Valuation V) (l : List (PropositionalFormula V)) (hl : l ≠ []) :
    v (PropositionalFormula.conjList l hl) = .top ↔ ∀ φ ∈ l, v φ = .top :=
  eval_conjList_ofKinds_eq_top_iff v l hl

/-- Under Strong Kleene conjunction `ofKinds .sk d` (for any disjunction kind `d`), `conjList l hl`
evaluates to `.bot` if and only if some member of `l` evaluates to `.bot`. -/
theorem eval_conjList_ofKinds_sk_eq_bot_iff {d : DisjKind}
    (v : (ofKinds .sk d).Valuation V) (l : List (PropositionalFormula V)) (hl : l ≠ []) :
    v (PropositionalFormula.conjList l hl) = .bot ↔ ∃ φ ∈ l, v φ = .bot := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  rw [PropositionalFormula.conjList_cons_cons, Valuation.eval_conj, ofKinds_conjOp,
    ConjKind.eval_sk_eq_bot_iff, ih]
  simp only [List.mem_cons, exists_eq_or_imp]

/-- Under `ofKinds c d` (for any Kleene conjunction `c` and disjunction `d`), `disjList l hl`
evaluates to `.bot` if and only if every member of `l` evaluates to `.bot`. -/
theorem eval_disjList_ofKinds_eq_bot_iff {c : ConjKind} {d : DisjKind}
    (v : (ofKinds c d).Valuation V) (l : List (PropositionalFormula V)) (hl : l ≠ []) :
    v (PropositionalFormula.disjList l hl) = .bot ↔ ∀ φ ∈ l, v φ = .bot := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  rw [PropositionalFormula.disjList_cons_cons, Valuation.eval_disj, ofKinds_disjOp,
    DisjKind.eval_eq_bot_iff, ih]
  simp only [List.mem_cons, forall_eq_or_imp]

/-- Under Strong Kleene disjunction `ofKinds c .sk` (for any conjunction kind `c`), `disjList l hl`
evaluates to `.bot` if and only if every member of `l` evaluates to `.bot`. -/
theorem eval_disjList_ofKinds_sk_eq_bot_iff {c : ConjKind}
    (v : (ofKinds c .sk).Valuation V) (l : List (PropositionalFormula V)) (hl : l ≠ []) :
    v (PropositionalFormula.disjList l hl) = .bot ↔ ∀ φ ∈ l, v φ = .bot :=
  eval_disjList_ofKinds_eq_bot_iff v l hl

/-- Under Strong Kleene disjunction `ofKinds c .sk` (for any conjunction kind `c`), `disjList l hl`
evaluates to `.top` if and only if some member of `l` evaluates to `.top`. -/
theorem eval_disjList_ofKinds_sk_eq_top_iff {c : ConjKind}
    (v : (ofKinds c .sk).Valuation V) (l : List (PropositionalFormula V)) (hl : l ≠ []) :
    v (PropositionalFormula.disjList l hl) = .top ↔ ∃ φ ∈ l, v φ = .top := by
  refine nonemptyListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  rw [PropositionalFormula.disjList_cons_cons, Valuation.eval_disj, ofKinds_disjOp,
    DisjKind.eval_sk_eq_top_iff, ih]
  simp only [List.mem_cons, exists_eq_or_imp]

end Properties

end ThreeValuedScheme

end PaperLib.ThreeValuedLogic
