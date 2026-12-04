module

public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.Order.Heyting.Basic

import Mathlib.Order.Fin.Basic

/-!
# Subintuitionistic Fragment Syntax, Implicative Calculus, and Completeness

Formalizes the purely implicational fragment $\mathcal{L}_{[\to]}(P)$
(`PaperLib.Subintuitionistic.ImpFormula`) and the implication–conjunction fragment
$\mathcal{L}_{[\to,\wedge]}(P)$ (`PaperLib.Subintuitionistic.ImpConjFormula`) over an arbitrary
universe-polymorphic propositional variable carrier `P : Type u`, together with:
- syntactic invariants (`varSet`, `impDepth`), iterated implication (`listImp`) and conjunction
  (`PaperLib.IntFormula.listConj`), renaming (`map`, `mapEquiv`), simultaneous substitution
  (`bind`), faithful syntactic embeddings (`toImpConj`, `toInt`), fragment predicates
  (`PaperLib.IntFormula.IsImpOnly`, `PaperLib.IntFormula.IsImpConjOnly`), and canonical
  equivalences (`PaperLib.IntFormula.impOnlyEquiv`, `PaperLib.IntFormula.impConjOnlyEquiv`);
- algebraic Heyting semantics (`PaperLib.Subintuitionistic.ImpFormula.eval`, `ModelsTheory`,
  `HeytingEntails`) and persistent Kripke semantics (`Forces`, `forcingUpperSet`,
  `KripkeEntails`) on $\mathcal{L}_{[\to]}(P)$, bridging cleanly to full intuitionistic logic;
- the purely implicative Hilbert calculus `{K, S, MP}` (`PaperLib.Subintuitionistic.ImpDerives`),
  deduction theorem, compactness, soundness, canonical deductive-closure Kripke completeness
  (Sørensen–Urzyczyn), conservativity inside `IntProvable`, and separation witnesses (`Fin 2`,
  `Empty`, and the `Fin 3` refutation of Peirce's law).

## Main definitions

- `PaperLib.Subintuitionistic.ImpFormula`, `PaperLib.Subintuitionistic.ImpFormula.varSet`,
  `PaperLib.Subintuitionistic.ImpFormula.impDepth`,
  `PaperLib.Subintuitionistic.ImpFormula.listImp`, `PaperLib.Subintuitionistic.ImpFormula.map`,
  `PaperLib.Subintuitionistic.ImpFormula.mapEquiv`, `PaperLib.Subintuitionistic.ImpFormula.bind`,
  `PaperLib.Subintuitionistic.ImpFormula.toImpConj`,
  `PaperLib.Subintuitionistic.ImpFormula.toInt`.
- `PaperLib.Subintuitionistic.ImpFormula.eval`,
  `PaperLib.Subintuitionistic.ImpFormula.ModelsTheory`,
  `PaperLib.Subintuitionistic.ImpFormula.HeytingEntails`,
  `PaperLib.Subintuitionistic.ImpFormula.Forces`,
  `PaperLib.Subintuitionistic.ImpFormula.forcingUpperSet`,
  `PaperLib.Subintuitionistic.ImpFormula.KripkeEntails`.
- `PaperLib.Subintuitionistic.ImpDerives`,
  `PaperLib.Subintuitionistic.ImpDerives.DeductiveClosure`,
  `PaperLib.Subintuitionistic.ImpDerives.closure`,
  `PaperLib.Subintuitionistic.ImpDerives.canonicalVal`.
- `PaperLib.Subintuitionistic.ImpConjFormula`, `PaperLib.Subintuitionistic.ImpConjFormula.biimp`,
  `PaperLib.Subintuitionistic.ImpConjFormula.varSet`,
  `PaperLib.Subintuitionistic.ImpConjFormula.impDepth`,
  `PaperLib.Subintuitionistic.ImpConjFormula.listImp`,
  `PaperLib.Subintuitionistic.ImpConjFormula.map`,
  `PaperLib.Subintuitionistic.ImpConjFormula.mapEquiv`,
  `PaperLib.Subintuitionistic.ImpConjFormula.bind`,
  `PaperLib.Subintuitionistic.ImpConjFormula.toInt`.
- `PaperLib.IntFormula.listImp`, `PaperLib.IntFormula.listConj`,
  `PaperLib.IntFormula.IsImpOnly`, `PaperLib.IntFormula.ofImpOnly`,
  `PaperLib.IntFormula.impOnlyEquiv`, `PaperLib.IntFormula.IsImpConjOnly`,
  `PaperLib.IntFormula.ofImpConjOnly`, `PaperLib.IntFormula.impConjOnlyEquiv`.

## Main results

- `PaperLib.Subintuitionistic.ImpFormula.toInt_toImpConj`,
  `PaperLib.IntFormula.isImpOnly_iff_exists_toInt`,
  `PaperLib.IntFormula.isImpConjOnly_iff_exists_toInt`,
  `PaperLib.IntFormula.range_toInt_impFormula_eq`,
  `PaperLib.IntFormula.range_toInt_impConjFormula_eq`: exact syntactic embeddings and image
  equivalences.
- `PaperLib.Subintuitionistic.ImpFormula.eval_toDual_upperSet`,
  `PaperLib.Subintuitionistic.ImpFormula.forall_forces_iff_eval_eq_top`,
  `PaperLib.Subintuitionistic.ImpFormula.heytingEntails_imp_kripkeEntails`: Heyting and Kripke
  semantic bridges.
- `PaperLib.Subintuitionistic.ImpDerives.deduction_theorem`,
  `PaperLib.Subintuitionistic.ImpDerives.iff_exists_finset_subset`,
  `PaperLib.Subintuitionistic.ImpDerives.toIntProvable`,
  `PaperLib.Subintuitionistic.ImpDerives.sound_kripke`,
  `PaperLib.Subintuitionistic.ImpDerives.sound_heyting`,
  `PaperLib.Subintuitionistic.ImpDerives.exists_imp_of_empty`: deduction theorem, compactness,
  soundness, and empty-context theorem shape.
- `PaperLib.Subintuitionistic.ImpDerives.forces_canonicalVal_iff`,
  `PaperLib.Subintuitionistic.ImpDerives.iff_kripkeEntails`,
  `PaperLib.Subintuitionistic.ImpDerives.iff_heytingEntails`,
  `PaperLib.Subintuitionistic.ImpDerives.iff_intProvable`,
  `PaperLib.Subintuitionistic.ImpDerives.empty_iff_intProvable`,
  `PaperLib.Subintuitionistic.ImpDerives.completeness_tfae`: canonical truth lemma, strong Kripke
  and Heyting completeness, and conservativity inside full intuitionistic logic.
- `PaperLib.Subintuitionistic.ImpDerives.not_peirce`,
  `PaperLib.Subintuitionistic.ImpDerives.not_impDerives_peirce_nat`,
  `PaperLib.Subintuitionistic.ImpFormula.finTwo_imp_ne_var`,
  `PaperLib.Subintuitionistic.ImpConjFormula.finTwo_and_ne_imp`: fragment separation and
  unprovability of Peirce's law.

## References

* G. Corsi, *Weak Logics with Strict Implication*, Math. Logic Quart. 33 (1987), 389–406,
  doi:10.1002/malq.19870330503.
* S. Celani and R. Jansana, *A Closer Look at Some Subintuitionistic Logics*, Notre Dame J.
  Formal Logic 42 (2001), 225–255, doi:10.1305/ndjfl/1063372244.
* F. Shirmohammadzadeh Maleki and D. de Jongh, *Weak subintuitionistic logics*, Logic J. IGPL 24
  (2016), doi:10.1093/jigpal/jzw062.
* M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, Studies in Logic
  and the Foundations of Mathematics 149, Elsevier, 2006, doi:10.1016/s0049-237x(06)80005-4.
* D. van Dalen, *Logic and Structure*, Universitext, Springer, 1980,
  doi:10.1007/978-1-4471-4558-5.
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*, Vol. I,
  Studies in Logic and the Foundations of Mathematics 121, North-Holland, 1988,
  doi:10.1016/s0049-237x(09)x7019-9.
* A. Urquhart, *Implicational formulas in intuitionistic logic*, J. Symbolic Logic 39 (1974),
  no. 4, 661–664, doi:10.2307/2272850.

## Tags

subintuitionistic logic, implicational fragment, implication-conjunction fragment, Hilbert calculus,
deduction theorem, Kripke completeness, Heyting algebra, Peirce's law
-/

public section

namespace PaperLib

universe u v w

namespace Subintuitionistic

/-! ### Implicational Formulas -/

/-- Purely implicational formulas $\mathcal{L}_{[\to]}(P)$ generated by `var` and `imp`. -/
inductive ImpFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : ImpFormula P
  /-- Binary implication `φ → ψ`. -/
  | imp (φ ψ : ImpFormula P) : ImpFormula P
  deriving DecidableEq

namespace ImpFormula
section Instances
/-- Default formula `ImpFormula.var default` when the propositional variable type is inhabited. -/
instance instInhabited {P : Type u} [Inhabited P] : Inhabited (ImpFormula P) :=
  ⟨var default⟩
/-- There are no implicational formulas when the propositional variable type `P` is empty. -/
instance instIsEmpty {P : Type u} [IsEmpty P] : IsEmpty (ImpFormula P) :=
  ⟨fun φ ↦ by induction φ with | var p => exact isEmptyElim p | imp _ _ ih => exact ih⟩
/-- Whenever `P` is nonempty, `ImpFormula P` has at least two distinct formulas. -/
instance instNontrivial {P : Type u} [Nonempty P] : Nontrivial (ImpFormula P) :=
  ⟨let ⟨p⟩ := ‹Nonempty P›; ⟨var p, imp (var p) (var p), nofun⟩⟩
/-- `ImpFormula P` is nonempty if and only if `P` is nonempty. -/
theorem nonempty_iff {P : Type u} : Nonempty (ImpFormula P) ↔ Nonempty P :=
  ⟨fun ⟨φ⟩ ↦ by induction φ with | var p => exact ⟨p⟩ | imp _ _ ih _ => exact ih,
    fun ⟨p⟩ ↦ ⟨var p⟩⟩
/-- An atomic variable `var p` is syntactically distinct from any implication `imp φ ψ`. -/
theorem var_ne_imp {P : Type u} (p : P) (φ ψ : ImpFormula P) : var p ≠ imp φ ψ := nofun
end Instances

section Syntax
variable {P : Type u} {Q : Type v} {R : Type w}
/-- Set of propositional variables occurring in `φ : ImpFormula P`. -/
@[expose] def varSet : ImpFormula P → Set P | var p => {p} | imp φ ψ => φ.varSet ∪ ψ.varSet
/-- Definitional unfolding of `ImpFormula.varSet`. -/
lemma varSet_def (φ : ImpFormula P) : φ.varSet =
    match φ with | var p => {p} | imp a b => a.varSet ∪ b.varSet := by cases φ <;> rfl
/-- Variable set of an atomic variable `var p` is `{p}`. -/
@[simp, grind =] lemma varSet_var (p : P) : (var p).varSet = {p} := rfl
/-- Variable set of an implication is the union of the variable sets of its components. -/
@[simp, grind =] lemma varSet_imp (φ ψ : ImpFormula P) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
/-- Implication nesting depth of `φ : ImpFormula P` (`0` on `var`, `max + 1` on `imp`). -/
@[expose] def impDepth : ImpFormula P → ℕ
  | var _ => 0 | imp φ ψ => max φ.impDepth ψ.impDepth + 1
/-- Definitional unfolding of `ImpFormula.impDepth`. -/
lemma impDepth_def (φ : ImpFormula P) : φ.impDepth =
    match φ with | var _ => 0 | imp a b => max a.impDepth b.impDepth + 1 := by cases φ <;> rfl
/-- Atomic variables have implication depth `0`. -/
@[simp, grind =] lemma impDepth_var (p : P) : (var p).impDepth = 0 := rfl
/-- Implication depth of `φ.imp ψ` is one plus the maximum of the subformula depths. -/
@[simp, grind =] lemma impDepth_imp (φ ψ : ImpFormula P) :
    (φ.imp ψ).impDepth = max φ.impDepth ψ.impDepth + 1 := rfl
/-- Iterated right-associated implication `ls → ψ` over a list `ls : List (ImpFormula P)`. -/
@[expose] def listImp (ls : List (ImpFormula P)) (ψ : ImpFormula P) : ImpFormula P :=
  ls.foldr ImpFormula.imp ψ
/-- Definitional unfolding of `ImpFormula.listImp`. -/
lemma listImp_def (ls : List (ImpFormula P)) (ψ : ImpFormula P) :
    listImp ls ψ = ls.foldr ImpFormula.imp ψ := rfl
/-- Iterated implication with an empty antecedent list returns `ψ`. -/
@[simp, grind =] lemma listImp_nil (ψ : ImpFormula P) : listImp [] ψ = ψ := rfl
/-- Iterated implication on `φ :: ls` associates rightwards as `φ.imp (listImp ls ψ)`. -/
@[simp, grind =] lemma listImp_cons (φ : ImpFormula P) (ls : List (ImpFormula P))
    (ψ : ImpFormula P) : listImp (φ :: ls) ψ = φ.imp (listImp ls ψ) := rfl
/-- Iterated implication along a concatenated list splits as nested iterated implications. -/
@[simp, grind =] theorem listImp_append (ls₁ ls₂ : List (ImpFormula P)) (ψ : ImpFormula P) :
    listImp (ls₁ ++ ls₂) ψ = listImp ls₁ (listImp ls₂ ψ) := List.foldr_append
/-- Functorial variable renaming `f_* : ImpFormula P → ImpFormula Q` along `f : P → Q`. -/
@[expose] def map (f : P → Q) : ImpFormula P → ImpFormula Q
  | var p => var (f p) | imp φ ψ => imp (φ.map f) (ψ.map f)
/-- Definitional unfolding of `ImpFormula.map`. -/
lemma map_def (f : P → Q) (φ : ImpFormula P) : φ.map f =
    match φ with | var p => var (f p) | imp a b => imp (a.map f) (b.map f) := by cases φ <;> rfl
/-- Variable renaming maps an atomic variable `var p` to `var (f p)`. -/
@[simp, grind =] lemma map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl
/-- Variable renaming commutes with implication. -/
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : ImpFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl
/-- Renaming variables along `id` fixes every implicational formula. -/
@[simp, grind =] theorem map_id (φ : ImpFormula P) : φ.map id = φ := by induction φ <;> simp [*]
/-- Variable renaming on `ImpFormula` commutes with function composition. -/
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : ImpFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]
/-- Variable renaming commutes with iterated implication `ImpFormula.listImp`. -/
@[simp, grind =] theorem map_listImp (f : P → Q) (ls : List (ImpFormula P)) (ψ : ImpFormula P) :
    (listImp ls ψ).map f = listImp (ls.map (map f)) (ψ.map f) := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]
/-- Variable set of `φ.map f` equals the image `f '' φ.varSet`. -/
@[simp, grind =] theorem varSet_map (f : P → Q) (φ : ImpFormula P) :
    (φ.map f).varSet = f '' φ.varSet := by
  induction φ with | var _ => simp | imp _ _ ih₁ ih₂ => simp [Set.image_union, ih₁, ih₂]
/-- Variable renaming preserves implication nesting depth. -/
@[simp, grind =] theorem impDepth_map (f : P → Q) (φ : ImpFormula P) :
    (φ.map f).impDepth = φ.impDepth := by induction φ <;> simp [*]
/-- Formula bijection `ImpFormula P ≃ ImpFormula Q` induced by a variable bijection `e : P ≃ Q`. -/
@[expose] def mapEquiv (e : P ≃ Q) : ImpFormula P ≃ ImpFormula Q where
  toFun := map e; invFun := map e.symm
  left_inv φ := by rw [← map_comp, e.symm_comp_self, map_id]
  right_inv ψ := by rw [← map_comp, e.self_comp_symm, map_id]
/-- Forward evaluation of `ImpFormula.mapEquiv e` on a formula `φ`. -/
@[simp, grind =] lemma mapEquiv_apply (e : P ≃ Q) (φ : ImpFormula P) : mapEquiv e φ = φ.map e := rfl
/-- Inverse evaluation of `ImpFormula.mapEquiv e` on a formula `ψ`. -/
@[simp, grind =] lemma mapEquiv_symm_apply (e : P ≃ Q) (ψ : ImpFormula Q) :
    (mapEquiv e).symm ψ = ψ.map e.symm := rfl
/-- `ImpFormula.mapEquiv` sends `Equiv.refl P` to `Equiv.refl (ImpFormula P)`. -/
@[simp, grind =] theorem mapEquiv_refl :
    mapEquiv (Equiv.refl P) = Equiv.refl (ImpFormula P) := Equiv.ext map_id
/-- `ImpFormula.mapEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : P ≃ Q) :
    (mapEquiv e).symm = mapEquiv e.symm := rfl
/-- `ImpFormula.mapEquiv` commutes with `Equiv.trans`. -/
@[simp, grind =] theorem mapEquiv_trans (e₁ : P ≃ Q) (e₂ : Q ≃ R) :
    (mapEquiv e₁).trans (mapEquiv e₂) = mapEquiv (e₁.trans e₂) :=
  Equiv.ext fun φ ↦ (map_comp e₂ e₁ φ).symm
/-- Simultaneous syntactic substitution `φ.bind σ` replacing each variable `p : P` by `σ p`. -/
@[expose] def bind (σ : P → ImpFormula Q) : ImpFormula P → ImpFormula Q
  | var p => σ p | imp φ ψ => imp (φ.bind σ) (ψ.bind σ)
/-- Definitional unfolding of `ImpFormula.bind`. -/
lemma bind_def (σ : P → ImpFormula Q) (φ : ImpFormula P) : φ.bind σ =
    match φ with | var p => σ p | imp a b => imp (a.bind σ) (b.bind σ) := by cases φ <;> rfl
/-- Simultaneous substitution sends an atomic variable `var p` to `σ p`. -/
@[simp, grind =] lemma bind_var (σ : P → ImpFormula Q) (p : P) : (var p).bind σ = σ p := rfl
/-- Simultaneous substitution commutes with implication. -/
@[simp, grind =] lemma bind_imp (σ : P → ImpFormula Q) (φ ψ : ImpFormula P) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := rfl
/-- Simultaneous substitution commutes with iterated implication `ImpFormula.listImp`. -/
@[simp, grind =] theorem bind_listImp (σ : P → ImpFormula Q) (ls : List (ImpFormula P))
    (ψ : ImpFormula P) : (listImp ls ψ).bind σ = listImp (ls.map (bind σ)) (ψ.bind σ) := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]
/-- Right monadic identity: substituting `var` fixes every implicational formula. -/
@[simp, grind =] theorem bind_pure (φ : ImpFormula P) : φ.bind var = φ := by
  induction φ <;> simp [*]
/-- Associativity of simultaneous substitution `ImpFormula.bind`. -/
@[simp, grind =] theorem bind_bind (τ : Q → ImpFormula R) (σ : P → ImpFormula Q)
    (φ : ImpFormula P) : (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]
/-- Variable renaming `φ.map f` agrees with simultaneous substitution along `var ∘ f`. -/
theorem map_eq_bind (f : P → Q) (φ : ImpFormula P) : φ.map f = φ.bind (var ∘ f) := by
  induction φ <;> simp [*]
end Syntax
end ImpFormula

/-! ### Implication–Conjunction Formulas -/

/-- Implication–conjunction formulas $\mathcal{L}_{[\to,\wedge]}(P)$ generated by
`var`, `and`, and `imp`. -/
inductive ImpConjFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : ImpConjFormula P
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : ImpConjFormula P) : ImpConjFormula P
  /-- Binary implication `φ → ψ`. -/
  | imp (φ ψ : ImpConjFormula P) : ImpConjFormula P
  deriving DecidableEq

namespace ImpConjFormula
section Instances
/-- Default formula `ImpConjFormula.var default` when the variable type is inhabited. -/
instance instInhabited {P : Type u} [Inhabited P] : Inhabited (ImpConjFormula P) :=
  ⟨var default⟩
/-- There are no implication–conjunction formulas when the variable type `P` is empty. -/
instance instIsEmpty {P : Type u} [IsEmpty P] : IsEmpty (ImpConjFormula P) := ⟨fun φ ↦ by
  induction φ with | var p => exact isEmptyElim p | and _ _ ih _ | imp _ _ ih _ => exact ih⟩
/-- Whenever `P` is nonempty, `ImpConjFormula P` has at least two distinct formulas. -/
instance instNontrivial {P : Type u} [Nonempty P] : Nontrivial (ImpConjFormula P) :=
  ⟨let ⟨p⟩ := ‹Nonempty P›; ⟨var p, imp (var p) (var p), nofun⟩⟩
end Instances

section Syntax
variable {P : Type u} {Q : Type v} {R : Type w}
/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` in `ImpConjFormula P`. -/
@[expose] def biimp (φ ψ : ImpConjFormula P) : ImpConjFormula P := (φ.imp ψ).and (ψ.imp φ)
/-- Definitional unfolding of syntactic bi-implication `ImpConjFormula.biimp`. -/
lemma biimp_def (φ ψ : ImpConjFormula P) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
/-- Set of propositional variables occurring in `φ : ImpConjFormula P`. -/
@[expose] def varSet : ImpConjFormula P → Set P
  | var p => {p} | and φ ψ | imp φ ψ => φ.varSet ∪ ψ.varSet
/-- Definitional unfolding of `ImpConjFormula.varSet`. -/
lemma varSet_def (φ : ImpConjFormula P) : φ.varSet =
    match φ with | var p => {p} | and a b | imp a b => a.varSet ∪ b.varSet := by cases φ <;> rfl
/-- Variable set of an atomic variable `var p` is `{p}`. -/
@[simp, grind =] lemma varSet_var (p : P) : (var p).varSet = {p} := rfl
/-- Variable set of a conjunction is the union of the variable sets of its conjuncts. -/
@[simp, grind =] lemma varSet_and (φ ψ : ImpConjFormula P) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
/-- Variable set of an implication is the union of the variable sets of its components. -/
@[simp, grind =] lemma varSet_imp (φ ψ : ImpConjFormula P) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
/-- Variable set of `φ.biimp ψ` is the union `φ.varSet ∪ ψ.varSet`. -/
@[simp, grind =] lemma varSet_biimp (φ ψ : ImpConjFormula P) :
    (φ.biimp ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [biimp_def, Set.union_comm]
/-- Implication depth of `φ : ImpConjFormula P` (`0` on `var`, `max` on `and`/`imp + 1`). -/
@[expose] def impDepth : ImpConjFormula P → ℕ
  | var _ => 0 | and φ ψ => max φ.impDepth ψ.impDepth | imp φ ψ => max φ.impDepth ψ.impDepth + 1
/-- Definitional unfolding of `ImpConjFormula.impDepth`. -/
lemma impDepth_def (φ : ImpConjFormula P) :
    φ.impDepth = match φ with
      | var _ => 0 | and a b => max a.impDepth b.impDepth
      | imp a b => max a.impDepth b.impDepth + 1 := by cases φ <;> rfl
/-- Atomic variables have implication depth `0`. -/
@[simp, grind =] lemma impDepth_var (p : P) : (var p).impDepth = 0 := rfl
/-- Implication depth of a conjunction is the maximum of the subformula depths. -/
@[simp, grind =] lemma impDepth_and (φ ψ : ImpConjFormula P) :
    (φ.and ψ).impDepth = max φ.impDepth ψ.impDepth := rfl
/-- Implication depth of `φ.imp ψ` is one plus the maximum of the subformula depths. -/
@[simp, grind =] lemma impDepth_imp (φ ψ : ImpConjFormula P) :
    (φ.imp ψ).impDepth = max φ.impDepth ψ.impDepth + 1 := rfl
/-- Implication depth of `φ.biimp ψ` is `max φ.impDepth ψ.impDepth + 1`. -/
@[simp, grind =] lemma impDepth_biimp (φ ψ : ImpConjFormula P) :
    (φ.biimp ψ).impDepth = max φ.impDepth ψ.impDepth + 1 := by simp [biimp_def, max_comm]
/-- Iterated right-associated implication `ls → ψ` over a list `ls : List (ImpConjFormula P)`. -/
@[expose] def listImp (ls : List (ImpConjFormula P)) (ψ : ImpConjFormula P) : ImpConjFormula P :=
  ls.foldr ImpConjFormula.imp ψ
/-- Definitional unfolding of `ImpConjFormula.listImp`. -/
lemma listImp_def (ls : List (ImpConjFormula P)) (ψ : ImpConjFormula P) :
    listImp ls ψ = ls.foldr ImpConjFormula.imp ψ := rfl
/-- Iterated implication with an empty antecedent list returns `ψ`. -/
@[simp, grind =] lemma listImp_nil (ψ : ImpConjFormula P) : listImp [] ψ = ψ := rfl
/-- Iterated implication on `φ :: ls` associates rightwards as `φ.imp (listImp ls ψ)`. -/
@[simp, grind =] lemma listImp_cons (φ : ImpConjFormula P) (ls : List (ImpConjFormula P))
    (ψ : ImpConjFormula P) : listImp (φ :: ls) ψ = φ.imp (listImp ls ψ) := rfl
/-- Iterated implication along a concatenated list splits as nested iterated implications. -/
@[simp, grind =] theorem listImp_append (ls₁ ls₂ : List (ImpConjFormula P))
    (ψ : ImpConjFormula P) : listImp (ls₁ ++ ls₂) ψ = listImp ls₁ (listImp ls₂ ψ) :=
  List.foldr_append
/-- Functorial variable renaming `f_* : ImpConjFormula P → ImpConjFormula Q` along `f : P → Q`. -/
@[expose] def map (f : P → Q) : ImpConjFormula P → ImpConjFormula Q
  | var p => var (f p) | and φ ψ => and (φ.map f) (ψ.map f) | imp φ ψ => imp (φ.map f) (ψ.map f)
/-- Definitional unfolding of `ImpConjFormula.map`. -/
lemma map_def (f : P → Q) (φ : ImpConjFormula P) :
    φ.map f = match φ with
      | var p => var (f p) | and a b => and (a.map f) (b.map f)
      | imp a b => imp (a.map f) (b.map f) := by cases φ <;> rfl
/-- Variable renaming maps an atomic variable `var p` to `var (f p)`. -/
@[simp, grind =] lemma map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl
/-- Variable renaming commutes with conjunction. -/
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : ImpConjFormula P) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl
/-- Variable renaming commutes with implication. -/
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : ImpConjFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl
/-- Variable renaming commutes with syntactic bi-implication `ImpConjFormula.biimp`. -/
@[simp, grind =] lemma map_biimp (f : P → Q) (φ ψ : ImpConjFormula P) :
    (φ.biimp ψ).map f = (φ.map f).biimp (ψ.map f) := rfl
/-- Renaming variables along `id` fixes every implication–conjunction formula. -/
@[simp, grind =] theorem map_id (φ : ImpConjFormula P) : φ.map id = φ := by
  induction φ <;> simp [*]
/-- Variable renaming on `ImpConjFormula` commutes with function composition. -/
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : ImpConjFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]
/-- Variable renaming commutes with iterated implication `ImpConjFormula.listImp`. -/
@[simp, grind =] theorem map_listImp (f : P → Q) (ls : List (ImpConjFormula P))
    (ψ : ImpConjFormula P) : (listImp ls ψ).map f = listImp (ls.map (map f)) (ψ.map f) := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]
/-- Variable set of `φ.map f` equals the image `f '' φ.varSet`. -/
@[simp, grind =] theorem varSet_map (f : P → Q) (φ : ImpConjFormula P) :
    (φ.map f).varSet = f '' φ.varSet := by
  induction φ with
  | var _ => simp | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [Set.image_union, ih₁, ih₂]
/-- Variable renaming preserves implication nesting depth. -/
@[simp, grind =] theorem impDepth_map (f : P → Q) (φ : ImpConjFormula P) :
    (φ.map f).impDepth = φ.impDepth := by induction φ <;> simp [*]
/-- Formula bijection `ImpConjFormula P ≃ ImpConjFormula Q` induced by `e : P ≃ Q`. -/
@[expose] def mapEquiv (e : P ≃ Q) : ImpConjFormula P ≃ ImpConjFormula Q where
  toFun := map e; invFun := map e.symm
  left_inv φ := by rw [← map_comp, e.symm_comp_self, map_id]
  right_inv ψ := by rw [← map_comp, e.self_comp_symm, map_id]
/-- Forward evaluation of `ImpConjFormula.mapEquiv e` on a formula `φ`. -/
@[simp, grind =] lemma mapEquiv_apply (e : P ≃ Q) (φ : ImpConjFormula P) :
    mapEquiv e φ = φ.map e := rfl
/-- Inverse evaluation of `ImpConjFormula.mapEquiv e` on a formula `ψ`. -/
@[simp, grind =] lemma mapEquiv_symm_apply (e : P ≃ Q) (ψ : ImpConjFormula Q) :
    (mapEquiv e).symm ψ = ψ.map e.symm := rfl
/-- `ImpConjFormula.mapEquiv` sends `Equiv.refl P` to `Equiv.refl (ImpConjFormula P)`. -/
@[simp, grind =] theorem mapEquiv_refl :
    mapEquiv (Equiv.refl P) = Equiv.refl (ImpConjFormula P) := Equiv.ext map_id
/-- `ImpConjFormula.mapEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : P ≃ Q) :
    (mapEquiv e).symm = mapEquiv e.symm := rfl
/-- `ImpConjFormula.mapEquiv` commutes with `Equiv.trans`. -/
@[simp, grind =] theorem mapEquiv_trans (e₁ : P ≃ Q) (e₂ : Q ≃ R) :
    (mapEquiv e₁).trans (mapEquiv e₂) = mapEquiv (e₁.trans e₂) :=
  Equiv.ext fun φ ↦ (map_comp e₂ e₁ φ).symm
/-- Simultaneous syntactic substitution `φ.bind σ` replacing each variable `p : P` by `σ p`. -/
@[expose] def bind (σ : P → ImpConjFormula Q) : ImpConjFormula P → ImpConjFormula Q
  | var p => σ p | and φ ψ => and (φ.bind σ) (ψ.bind σ) | imp φ ψ => imp (φ.bind σ) (ψ.bind σ)
/-- Definitional unfolding of `ImpConjFormula.bind`. -/
lemma bind_def (σ : P → ImpConjFormula Q) (φ : ImpConjFormula P) :
    φ.bind σ = match φ with
      | var p => σ p | and a b => and (a.bind σ) (b.bind σ)
      | imp a b => imp (a.bind σ) (b.bind σ) := by cases φ <;> rfl
/-- Simultaneous substitution sends an atomic variable `var p` to `σ p`. -/
@[simp, grind =] lemma bind_var (σ : P → ImpConjFormula Q) (p : P) : (var p).bind σ = σ p := rfl
/-- Simultaneous substitution commutes with conjunction. -/
@[simp, grind =] lemma bind_and (σ : P → ImpConjFormula Q) (φ ψ : ImpConjFormula P) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl
/-- Simultaneous substitution commutes with implication. -/
@[simp, grind =] lemma bind_imp (σ : P → ImpConjFormula Q) (φ ψ : ImpConjFormula P) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := rfl
/-- Simultaneous substitution commutes with syntactic bi-implication `ImpConjFormula.biimp`. -/
@[simp, grind =] lemma bind_biimp (σ : P → ImpConjFormula Q) (φ ψ : ImpConjFormula P) :
    (φ.biimp ψ).bind σ = (φ.bind σ).biimp (ψ.bind σ) := rfl
/-- Simultaneous substitution commutes with iterated implication `ImpConjFormula.listImp`. -/
@[simp, grind =] theorem bind_listImp (σ : P → ImpConjFormula Q) (ls : List (ImpConjFormula P))
    (ψ : ImpConjFormula P) : (listImp ls ψ).bind σ = listImp (ls.map (bind σ)) (ψ.bind σ) := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]
/-- Right monadic identity: substituting `var` fixes every implication–conjunction formula. -/
@[simp, grind =] theorem bind_pure (φ : ImpConjFormula P) : φ.bind var = φ := by
  induction φ <;> simp [*]
/-- Associativity of simultaneous substitution `ImpConjFormula.bind`. -/
@[simp, grind =] theorem bind_bind (τ : Q → ImpConjFormula R) (σ : P → ImpConjFormula Q)
    (φ : ImpConjFormula P) : (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]
/-- Variable renaming `φ.map f` agrees with simultaneous substitution along `var ∘ f`. -/
theorem map_eq_bind (f : P → Q) (φ : ImpConjFormula P) : φ.map f = φ.bind (var ∘ f) := by
  induction φ <;> simp [*]
end Syntax
end ImpConjFormula
end Subintuitionistic

/-! ### Iterated Implication and Finite Conjunction on `IntFormula` -/

namespace IntFormula
section ListImpAndConj
variable {P : Type u} {Q : Type v}
/-- Iterated right-associated implication `ls → ψ` over a list `ls : List (IntFormula P)`. -/
@[expose] def listImp (ls : List (_root_.IntFormula P)) (ψ : _root_.IntFormula P) :
    _root_.IntFormula P :=
  ls.foldr _root_.IntFormula.imp ψ
/-- Definitional unfolding of `PaperLib.IntFormula.listImp`. -/
lemma listImp_def (ls : List (_root_.IntFormula P)) (ψ : _root_.IntFormula P) :
    listImp ls ψ = ls.foldr _root_.IntFormula.imp ψ := rfl
/-- Iterated implication with an empty antecedent list returns `ψ`. -/
@[simp, grind =] lemma listImp_nil (ψ : _root_.IntFormula P) : listImp [] ψ = ψ := rfl
/-- Iterated implication on `φ :: ls` associates rightwards as `φ.imp (listImp ls ψ)`. -/
@[simp, grind =] lemma listImp_cons (φ : _root_.IntFormula P) (ls : List (_root_.IntFormula P))
    (ψ : _root_.IntFormula P) : listImp (φ :: ls) ψ = φ.imp (listImp ls ψ) := rfl
/-- Iterated implication along a concatenated list splits as nested iterated implications. -/
@[simp, grind =] theorem listImp_append (ls₁ ls₂ : List (_root_.IntFormula P))
    (ψ : _root_.IntFormula P) : listImp (ls₁ ++ ls₂) ψ = listImp ls₁ (listImp ls₂ ψ) :=
  List.foldr_append
/-- Variable renaming commutes with iterated implication `PaperLib.IntFormula.listImp`. -/
@[simp, grind =] theorem map_listImp (f : P → Q) (ls : List (_root_.IntFormula P))
    (ψ : _root_.IntFormula P) :
    (listImp ls ψ).map f = listImp (ls.map (_root_.IntFormula.map f)) (ψ.map f) := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]
/-- Simultaneous substitution commutes with iterated implication `PaperLib.IntFormula.listImp`. -/
@[simp, grind =] theorem bind_listImp (σ : P → _root_.IntFormula Q)
    (ls : List (_root_.IntFormula P)) (ψ : _root_.IntFormula P) :
    (listImp ls ψ).bind σ = listImp (ls.map (_root_.IntFormula.bind σ)) (ψ.bind σ) := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]

/-- Right-associated finite conjunction `C₁ ∧ (C₂ ∧ ... ∧ ⊤)` of a list of formulas. -/
@[expose] def listConj : List (_root_.IntFormula P) → _root_.IntFormula P
  | [] => _root_.IntFormula.top
  | φ :: cs => φ.and (listConj cs)
/-- Definitional unfolding of `PaperLib.IntFormula.listConj`. -/
lemma listConj_def (cs : List (_root_.IntFormula P)) :
    listConj cs = match cs with
      | [] => _root_.IntFormula.top | φ :: rest => φ.and (listConj rest) := by
  cases cs <;> rfl
/-- Finite conjunction of the empty list is `IntFormula.top`. -/
@[simp, grind =] lemma listConj_nil :
    (listConj ([] : List (_root_.IntFormula P))) = _root_.IntFormula.top := rfl
/-- Finite conjunction of `φ :: cs` is `φ.and (listConj cs)`. -/
@[simp, grind =] lemma listConj_cons (φ : _root_.IntFormula P) (cs : List (_root_.IntFormula P)) :
    listConj (φ :: cs) = φ.and (listConj cs) := rfl
end ListImpAndConj
end IntFormula

/-! ### Canonical Syntactic Embeddings -/

namespace Subintuitionistic
namespace ImpConjFormula
section Embedding
variable {P : Type u} {Q : Type v}
/-- Canonical syntactic embedding $\iota_{[\to,\wedge]} : \mathcal{L}_{[\to,\wedge]}(P) \to
\mathrm{Form}_{\mathrm{IPC}}(P)$ preserving atoms, conjunction, and implication. -/
@[expose] def toInt : ImpConjFormula P → _root_.IntFormula P
  | var p => .var p | and φ ψ => .and φ.toInt ψ.toInt | imp φ ψ => .imp φ.toInt ψ.toInt
/-- Definitional unfolding of `ImpConjFormula.toInt`. -/
lemma toInt_def (φ : ImpConjFormula P) :
    φ.toInt = match φ with
      | var p => .var p | and a b => .and a.toInt b.toInt | imp a b => .imp a.toInt b.toInt := by
  cases φ <;> rfl
/-- Embedding `ImpConjFormula.toInt` sends `var p` to `IntFormula.var p`. -/
@[simp, grind =] lemma toInt_var (p : P) : (var p).toInt = _root_.IntFormula.var p := rfl
/-- Embedding `ImpConjFormula.toInt` commutes with conjunction. -/
@[simp, grind =] lemma toInt_and (φ ψ : ImpConjFormula P) :
    (φ.and ψ).toInt = φ.toInt.and ψ.toInt := rfl
/-- Embedding `ImpConjFormula.toInt` commutes with implication. -/
@[simp, grind =] lemma toInt_imp (φ ψ : ImpConjFormula P) :
    (φ.imp ψ).toInt = φ.toInt.imp ψ.toInt := rfl
/-- Embedding `ImpConjFormula.toInt` commutes with derived bi-implication. -/
@[simp, grind =] theorem toInt_biimp (φ ψ : ImpConjFormula P) :
    (φ.biimp ψ).toInt = φ.toInt.biimp ψ.toInt := by
  rw [biimp_def, _root_.IntFormula.biimp_def, toInt_and, toInt_imp, toInt_imp]
/-- Canonical embedding `ImpConjFormula.toInt` is injective. -/
theorem toInt_injective : Function.Injective (toInt : ImpConjFormula P → _root_.IntFormula P) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ <;> cases h; rfl
  | and _ _ ih₁ ih₂ => cases ψ with
    | and _ _ =>
      rcases _root_.IntFormula.and.inj h with ⟨h₁, h₂⟩; exact congrArg₂ and (ih₁ h₁) (ih₂ h₂)
    | _ => cases h
  | imp _ _ ih₁ ih₂ => cases ψ with
    | imp _ _ =>
      rcases _root_.IntFormula.imp.inj h with ⟨h₁, h₂⟩; exact congrArg₂ imp (ih₁ h₁) (ih₂ h₂)
    | _ => cases h
/-- Injectivity equivalence for `ImpConjFormula.toInt`. -/
@[simp, grind =] theorem toInt_inj {φ ψ : ImpConjFormula P} : φ.toInt = ψ.toInt ↔ φ = ψ :=
  toInt_injective.eq_iff
/-- Embedding `ImpConjFormula.toInt` commutes with iterated implication `listImp`. -/
@[simp, grind =] theorem toInt_listImp (ls : List (ImpConjFormula P)) (ψ : ImpConjFormula P) :
    (listImp ls ψ).toInt = PaperLib.IntFormula.listImp (ls.map toInt) ψ.toInt := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]
/-- Embedding `ImpConjFormula.toInt` commutes with variable renaming `map`. -/
@[simp, grind =] theorem toInt_map (f : P → Q) (φ : ImpConjFormula P) :
    (φ.map f).toInt = φ.toInt.map f := by induction φ <;> simp [*]
/-- Embedding `ImpConjFormula.toInt` commutes with simultaneous substitution `bind`. -/
@[simp, grind =] theorem toInt_bind (σ : P → ImpConjFormula Q) (φ : ImpConjFormula P) :
    (φ.bind σ).toInt = φ.toInt.bind (toInt ∘ σ) := by induction φ <;> simp [*]
/-- Embedding `ImpConjFormula.toInt` preserves the variable set `varSet`. -/
@[simp, grind =] theorem varSet_toInt (φ : ImpConjFormula P) : φ.toInt.varSet = φ.varSet := by
  induction φ <;> simp [*]
/-- Embedding `ImpConjFormula.toInt` preserves implication nesting depth `impDepth`. -/
@[simp, grind =] theorem impDepth_toInt (φ : ImpConjFormula P) :
    φ.toInt.impDepth = φ.impDepth := by induction φ <;> simp [*]
end Embedding
end ImpConjFormula

namespace ImpFormula
section Embeddings
variable {P : Type u} {Q : Type v}
/-- Canonical syntactic embedding $\iota_{[\to],[\to,\wedge]} : \mathcal{L}_{[\to]}(P) \to
\mathcal{L}_{[\to,\wedge]}(P)$ preserving atoms and implication. -/
@[expose] def toImpConj : ImpFormula P → ImpConjFormula P
  | var p => .var p | imp φ ψ => .imp φ.toImpConj ψ.toImpConj
/-- Definitional unfolding of `ImpFormula.toImpConj`. -/
lemma toImpConj_def (φ : ImpFormula P) : φ.toImpConj =
    match φ with | var p => .var p | imp a b => .imp a.toImpConj b.toImpConj := by
  cases φ <;> rfl
/-- Embedding `ImpFormula.toImpConj` sends `var p` to `ImpConjFormula.var p`. -/
@[simp, grind =] lemma toImpConj_var (p : P) : (var p).toImpConj = ImpConjFormula.var p := rfl
/-- Embedding `ImpFormula.toImpConj` commutes with implication. -/
@[simp, grind =] lemma toImpConj_imp (φ ψ : ImpFormula P) :
    (φ.imp ψ).toImpConj = φ.toImpConj.imp ψ.toImpConj := rfl
/-- Canonical embedding `ImpFormula.toImpConj` is injective. -/
theorem toImpConj_injective :
    Function.Injective (toImpConj : ImpFormula P → ImpConjFormula P) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ <;> cases h; rfl
  | imp _ _ ih₁ ih₂ => cases ψ with
    | var _ => cases h
    | imp _ _ =>
      rcases ImpConjFormula.imp.inj h with ⟨h₁, h₂⟩; exact congrArg₂ imp (ih₁ h₁) (ih₂ h₂)
/-- Injectivity equivalence for `ImpFormula.toImpConj`. -/
@[simp, grind =] theorem toImpConj_inj {φ ψ : ImpFormula P} :
    φ.toImpConj = ψ.toImpConj ↔ φ = ψ := toImpConj_injective.eq_iff
/-- Embedding `ImpFormula.toImpConj` commutes with iterated implication `listImp`. -/
@[simp, grind =] theorem toImpConj_listImp (ls : List (ImpFormula P)) (ψ : ImpFormula P) :
    (listImp ls ψ).toImpConj = ImpConjFormula.listImp (ls.map toImpConj) ψ.toImpConj := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]
/-- Embedding `ImpFormula.toImpConj` commutes with variable renaming `map`. -/
@[simp, grind =] theorem toImpConj_map (f : P → Q) (φ : ImpFormula P) :
    (φ.map f).toImpConj = φ.toImpConj.map f := by induction φ <;> simp [*]
/-- Embedding `ImpFormula.toImpConj` commutes with simultaneous substitution `bind`. -/
@[simp, grind =] theorem toImpConj_bind (σ : P → ImpFormula Q) (φ : ImpFormula P) :
    (φ.bind σ).toImpConj = φ.toImpConj.bind (toImpConj ∘ σ) := by induction φ <;> simp [*]
/-- Embedding `ImpFormula.toImpConj` preserves the variable set `varSet`. -/
@[simp, grind =] theorem varSet_toImpConj (φ : ImpFormula P) : φ.toImpConj.varSet = φ.varSet := by
  induction φ <;> simp [*]
/-- Embedding `ImpFormula.toImpConj` preserves implication nesting depth `impDepth`. -/
@[simp, grind =] theorem impDepth_toImpConj (φ : ImpFormula P) :
    φ.toImpConj.impDepth = φ.impDepth := by induction φ <;> simp [*]

/-- Canonical syntactic embedding $\iota_{[\to]} : \mathcal{L}_{[\to]}(P) \to
\mathrm{Form}_{\mathrm{IPC}}(P)$ preserving atoms and implication. -/
@[expose] def toInt : ImpFormula P → _root_.IntFormula P
  | var p => .var p | imp φ ψ => .imp φ.toInt ψ.toInt
/-- Definitional unfolding of `ImpFormula.toInt`. -/
lemma toInt_def (φ : ImpFormula P) : φ.toInt =
    match φ with | var p => .var p | imp a b => .imp a.toInt b.toInt := by cases φ <;> rfl
/-- Embedding `ImpFormula.toInt` sends `var p` to `IntFormula.var p`. -/
@[simp, grind =] lemma toInt_var (p : P) : (var p).toInt = _root_.IntFormula.var p := rfl
/-- Embedding `ImpFormula.toInt` commutes with implication. -/
@[simp, grind =] lemma toInt_imp (φ ψ : ImpFormula P) :
    (φ.imp ψ).toInt = φ.toInt.imp ψ.toInt := rfl
/-- Factoring `ImpFormula.toInt` through `ImpConjFormula.toInt ∘ ImpFormula.toImpConj`. -/
@[simp, grind =] theorem toInt_toImpConj (φ : ImpFormula P) : φ.toImpConj.toInt = φ.toInt := by
  induction φ <;> simp [*]
/-- Canonical embedding `ImpFormula.toInt` is injective. -/
theorem toInt_injective : Function.Injective (toInt : ImpFormula P → _root_.IntFormula P) :=
  fun φ ψ h ↦ toImpConj_injective (ImpConjFormula.toInt_injective (by
    rw [toInt_toImpConj, toInt_toImpConj]; exact h))
/-- Injectivity equivalence for `ImpFormula.toInt`. -/
@[simp, grind =] theorem toInt_inj {φ ψ : ImpFormula P} : φ.toInt = ψ.toInt ↔ φ = ψ :=
  toInt_injective.eq_iff
/-- Embedding `ImpFormula.toInt` commutes with iterated implication `listImp`. -/
@[simp, grind =] theorem toInt_listImp (ls : List (ImpFormula P)) (ψ : ImpFormula P) :
    (listImp ls ψ).toInt = PaperLib.IntFormula.listImp (ls.map toInt) ψ.toInt := by
  induction ls with | nil => rfl | cons _ _ ih => simp [ih]
/-- Embedding `ImpFormula.toInt` commutes with variable renaming `map`. -/
@[simp, grind =] theorem toInt_map (f : P → Q) (φ : ImpFormula P) :
    (φ.map f).toInt = φ.toInt.map f := by induction φ <;> simp [*]
/-- Embedding `ImpFormula.toInt` commutes with simultaneous substitution `bind`. -/
@[simp, grind =] theorem toInt_bind (σ : P → ImpFormula Q) (φ : ImpFormula P) :
    (φ.bind σ).toInt = φ.toInt.bind (toInt ∘ σ) := by induction φ <;> simp [*]
/-- Embedding `ImpFormula.toInt` preserves the variable set `varSet`. -/
@[simp, grind =] theorem varSet_toInt (φ : ImpFormula P) : φ.toInt.varSet = φ.varSet := by
  induction φ <;> simp [*]
/-- Embedding `ImpFormula.toInt` preserves implication nesting depth `impDepth`. -/
@[simp, grind =] theorem impDepth_toInt (φ : ImpFormula P) : φ.toInt.impDepth = φ.impDepth := by
  induction φ <;> simp [*]
end Embeddings

/-! ### Heyting Evaluation and Persistent Kripke Semantics on `ImpFormula` -/

section Semantics
variable {P : Type u}

/-- Recursive evaluation of `φ : ImpFormula P` in a Heyting algebra `H` under `v : P → H`. -/
@[expose] def eval {H : Type*} [HeytingAlgebra H] (v : P → H) : ImpFormula P → H
  | var p => v p
  | imp φ ψ => φ.eval v ⇨ ψ.eval v
/-- Heyting evaluation of an atomic variable `var p` returns `v p`. -/
@[simp, grind =] lemma eval_var {H : Type*} [HeytingAlgebra H] (v : P → H) (p : P) :
    (var p).eval v = v p := rfl
/-- Heyting evaluation maps implication to Heyting implication `⇨`. -/
@[simp, grind =] lemma eval_imp {H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ ψ : ImpFormula P) : (φ.imp ψ).eval v = φ.eval v ⇨ ψ.eval v := rfl
/-- Heyting evaluation agrees with `IntFormula.eval` via `ImpFormula.toInt`. -/
theorem eval_toInt {H : Type*} [HeytingAlgebra H] (v : P → H) (φ : ImpFormula P) :
    φ.eval v = φ.toInt.eval v := by
  induction φ with
  | var p => rfl
  | imp φ ψ ih₁ ih₂ => rw [eval_imp, toInt_imp, _root_.IntFormula.eval_imp, ih₁, ih₂]
/-- Heyting evaluation of `φ` depends only on the values of `v` on `φ.varSet`. -/
theorem eval_congr {H : Type*} [HeytingAlgebra H] {v₁ v₂ : P → H} {φ : ImpFormula P}
    (h : ∀ p ∈ φ.varSet, v₁ p = v₂ p) : φ.eval v₁ = φ.eval v₂ := by
  rw [eval_toInt, eval_toInt]
  exact _root_.IntFormula.eval_congr fun p hp ↦ h p (varSet_toInt φ ▸ hp)

/-- A valuation `v : P → H` models an implicative theory `Γ` when every `ψ ∈ Γ` evaluates
to `⊤`. -/
@[expose] def ModelsTheory {H : Type*} [HeytingAlgebra H] (v : P → H) (Γ : Set (ImpFormula P)) :
    Prop :=
  ∀ ψ ∈ Γ, ψ.eval v = ⊤
/-- Definitional unfolding of `ImpFormula.ModelsTheory`. -/
lemma modelsTheory_def {H : Type*} [HeytingAlgebra H] (v : P → H) (Γ : Set (ImpFormula P)) :
    ModelsTheory v Γ = ∀ ψ ∈ Γ, ψ.eval v = ⊤ := rfl
/-- Characterization of `ImpFormula.ModelsTheory` as pointwise `⊤`-evaluation on `Γ`. -/
@[grind =] theorem modelsTheory_iff {H : Type*} [HeytingAlgebra H] {v : P → H}
    {Γ : Set (ImpFormula P)} : ModelsTheory v Γ ↔ ∀ ψ ∈ Γ, ψ.eval v = ⊤ := Iff.rfl
/-- Every Heyting valuation models the empty theory `∅`. -/
@[simp] theorem modelsTheory_empty {H : Type*} [HeytingAlgebra H] (v : P → H) :
    ModelsTheory v ∅ := fun _ h ↦ h.elim
/-- `ImpFormula.ModelsTheory` coincides with `IntFormula.ModelsTheory` on the embedded theory. -/
theorem modelsTheory_toInt_iff {H : Type*} [HeytingAlgebra H] {v : P → H}
    {Γ : Set (ImpFormula P)} :
    ModelsTheory v Γ ↔ _root_.IntFormula.ModelsTheory v (toInt '' Γ) := by
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨ψ, hψ, rfl⟩
    rw [← eval_toInt]
    exact h ψ hψ
  · intro h ψ hψ
    rw [eval_toInt]
    exact h ψ.toInt (Set.mem_image_of_mem _ hψ)

/-- Semantic Heyting consequence `HeytingEntails Γ φ` across Heyting algebras `H : Type u`. -/
@[expose] def HeytingEntails (Γ : Set (ImpFormula P)) (φ : ImpFormula P) : Prop :=
  ∀ (H : Type u) [HeytingAlgebra H] (v : P → H), (∀ ψ ∈ Γ, ψ.eval v = ⊤) → φ.eval v = ⊤
/-- Definitional unfolding of `ImpFormula.HeytingEntails`. -/
lemma heytingEntails_def (Γ : Set (ImpFormula P)) (φ : ImpFormula P) :
    HeytingEntails Γ φ =
      ∀ (H : Type u) [HeytingAlgebra H] (v : P → H),
        (∀ ψ ∈ Γ, ψ.eval v = ⊤) → φ.eval v = ⊤ := rfl
/-- Characterization of `ImpFormula.HeytingEntails` via universal Heyting evaluation. -/
@[grind =] theorem heytingEntails_iff {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    HeytingEntails Γ φ ↔
      ∀ (H : Type u) [HeytingAlgebra H] (v : P → H),
        (∀ ψ ∈ Γ, ψ.eval v = ⊤) → φ.eval v = ⊤ := Iff.rfl
/-- `ImpFormula.HeytingEntails` agrees with `IntFormula.HeytingEntails` under
`ImpFormula.toInt`. -/
theorem heytingEntails_toInt_iff {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    HeytingEntails Γ φ ↔ _root_.IntFormula.HeytingEntails (toInt '' Γ) φ.toInt := by
  refine ⟨fun h H _ v hv ↦ ?_, fun h H _ v hv ↦ ?_⟩
  · rw [← eval_toInt]
    exact h H v (modelsTheory_toInt_iff.mpr hv)
  · rw [eval_toInt]
    exact h H v (modelsTheory_toInt_iff.mp hv)

section Kripke
variable {W : Type*} [Preorder W]

/-- Persistent Kripke forcing `Forces V w φ` at world `w : W` under `V : P → UpperSet W`. -/
@[expose] def Forces (V : P → UpperSet W) : W → ImpFormula P → Prop
  | w, var p => w ∈ V p
  | w, imp φ ψ => ∀ ⦃u : W⦄, w ≤ u → Forces V u φ → Forces V u ψ
/-- Atomic Kripke forcing clause: `w` forces `var p` iff `w ∈ V p`. -/
@[simp, grind =] lemma forces_var (V : P → UpperSet W) (w : W) (p : P) :
    Forces V w (var p) ↔ w ∈ V p := Iff.rfl
/-- Implicative Kripke forcing clause: `w` forces `φ.imp ψ` iff every `u ≥ w` forcing `φ`
also forces `ψ`. -/
@[simp, grind =] lemma forces_imp (V : P → UpperSet W) (w : W) (φ ψ : ImpFormula P) :
    Forces V w (φ.imp ψ) ↔ ∀ ⦃u : W⦄, w ≤ u → Forces V u φ → Forces V u ψ := Iff.rfl
/-- Kripke forcing of `φ : ImpFormula P` coincides with `IntFormula.Forces` of `φ.toInt`. -/
theorem forces_toInt (V : P → UpperSet W) (w : W) (φ : ImpFormula P) :
    Forces V w φ ↔ _root_.IntFormula.Forces V w φ.toInt := by
  induction φ generalizing w with
  | var p => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [forces_imp, toInt_imp, _root_.IntFormula.forces_imp]
    exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ u) (ih₂ u)
/-- Persistence (heredity) of Kripke forcing: `w ≤ u` and `Forces V w φ` imply
`Forces V u φ`. -/
theorem Forces.mono {V : P → UpperSet W} {φ : ImpFormula P} {w u : W} (hwu : w ≤ u)
    (h : Forces V w φ) : Forces V u φ :=
  (forces_toInt V u φ).mpr (((forces_toInt V w φ).mp h).mono hwu)
/-- Kripke forcing of `φ` depends only on the values of `V` on `φ.varSet`. -/
theorem forces_congr {V₁ V₂ : P → UpperSet W} {w : W} {φ : ImpFormula P}
    (h : ∀ p ∈ φ.varSet, V₁ p = V₂ p) : Forces V₁ w φ ↔ Forces V₂ w φ := by
  rw [forces_toInt, forces_toInt]
  exact _root_.IntFormula.forces_congr fun p hp ↦ h p (varSet_toInt φ ▸ hp)

/-- Bundled truth upper set `{w : W | Forces V w φ}` of an implicative formula `φ`. -/
@[expose] def forcingUpperSet (V : P → UpperSet W) (φ : ImpFormula P) : UpperSet W :=
  ⟨{w : W | Forces V w φ}, fun _ _ hwu hw ↦ hw.mono hwu⟩
/-- Definitional unfolding of `ImpFormula.forcingUpperSet`. -/
lemma forcingUpperSet_def (V : P → UpperSet W) (φ : ImpFormula P) :
    forcingUpperSet V φ = ⟨{w : W | Forces V w φ}, fun _ _ hwu hw ↦ hw.mono hwu⟩ := rfl
/-- Underlying carrier set of `ImpFormula.forcingUpperSet V φ`. -/
@[simp, grind =] lemma coe_forcingUpperSet (V : P → UpperSet W) (φ : ImpFormula P) :
    (forcingUpperSet V φ : Set W) = {w : W | Forces V w φ} := rfl
/-- Membership in `ImpFormula.forcingUpperSet V φ` is Kripke forcing `Forces V w φ`. -/
@[simp, grind =] lemma mem_forcingUpperSet_iff {V : P → UpperSet W} {φ : ImpFormula P}
    {w : W} : w ∈ forcingUpperSet V φ ↔ Forces V w φ := Iff.rfl
/-- Dual upper-set Heyting evaluation bridge for `ImpFormula.eval` in
`OrderDual (UpperSet W)`. -/
theorem eval_toDual_upperSet (V : P → UpperSet W) (φ : ImpFormula P) :
    φ.eval (fun p ↦ OrderDual.toDual (V p)) = OrderDual.toDual (forcingUpperSet V φ) := by
  rw [eval_toInt, _root_.IntFormula.eval_toDual_upperSet]
  congr 1
  ext w
  exact _root_.IntFormula.mem_forcingUpperSet_iff.trans (forces_toInt V w φ).symm
/-- Global Kripke forcing at all worlds in `W` holds iff algebraic evaluation in
`OrderDual (UpperSet W)` equals `⊤`. -/
theorem forall_forces_iff_eval_eq_top (V : P → UpperSet W) (φ : ImpFormula P) :
    (∀ w : W, Forces V w φ) ↔ φ.eval (fun p ↦ OrderDual.toDual (V p)) = ⊤ := by
  rw [eval_toInt, ← _root_.IntFormula.validInKripke_iff_eval_eq_top,
    _root_.IntFormula.validInKripke_iff]
  exact forall_congr' fun w ↦ forces_toInt V w φ
/-- Restricting a valuation to the principal upset `Set.Ici w₀` preserves and reflects forcing. -/
theorem forces_subtype_Ici_iff (V : P → UpperSet W) (w₀ : W) (u : Set.Ici w₀)
    (φ : ImpFormula P) :
    Forces (fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.mono_coe _⟩ (V p)) u φ ↔
      Forces V u.1 φ := by
  rw [forces_toInt, forces_toInt]
  exact _root_.IntFormula.forces_subtype_Ici_iff V w₀ u φ.toInt

end Kripke

/-- Local Kripke consequence `KripkeEntails Γ φ` across preorders `W : Type u` and worlds `w`. -/
@[expose] def KripkeEntails (Γ : Set (ImpFormula P)) (φ : ImpFormula P) : Prop :=
  ∀ (W : Type u) [Preorder W] (V : P → UpperSet W) (w : W),
    (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ
/-- Definitional unfolding of `ImpFormula.KripkeEntails`. -/
lemma kripkeEntails_def (Γ : Set (ImpFormula P)) (φ : ImpFormula P) : KripkeEntails Γ φ =
    ∀ (W : Type u) [Preorder W] (V : P → UpperSet W) (w : W),
      (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ := rfl
/-- Characterization of `ImpFormula.KripkeEntails` via local forcing across preorders. -/
@[grind =] theorem kripkeEntails_iff {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    KripkeEntails Γ φ ↔ ∀ (W : Type u) [Preorder W] (V : P → UpperSet W) (w : W),
      (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ := Iff.rfl
/-- `ImpFormula.KripkeEntails` agrees with `IntFormula.KripkeEntails` under `ImpFormula.toInt`. -/
theorem kripkeEntails_toInt_iff {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    KripkeEntails Γ φ ↔ _root_.IntFormula.KripkeEntails (toInt '' Γ) φ.toInt := by
  refine ⟨fun h W _ V w hw ↦ ?_, fun h W _ V w hw ↦ ?_⟩
  · rw [← forces_toInt]
    refine h W V w fun ψ hψ ↦ ?_
    rw [forces_toInt]
    exact hw ψ.toInt (Set.mem_image_of_mem _ hψ)
  · rw [forces_toInt]
    refine h W V w ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [← forces_toInt]
    exact hw ψ hψ
/-- Heyting algebraic entailment implies local Kripke entailment by passing to
`OrderDual (UpperSet (Set.Ici w))`. -/
theorem heytingEntails_imp_kripkeEntails {Γ : Set (ImpFormula P)} {φ : ImpFormula P}
    (h : HeytingEntails Γ φ) : KripkeEntails Γ φ := fun _ _ V w hw ↦ by
  let V₀ : P → UpperSet (Set.Ici w) :=
    fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.mono_coe _⟩ (V p)
  have hmod : ∀ ψ ∈ Γ, ψ.eval (fun p ↦ OrderDual.toDual (V₀ p)) = ⊤ := fun ψ hψ ↦
    (forall_forces_iff_eval_eq_top V₀ ψ).mp fun u ↦
      (forces_subtype_Ici_iff V w u ψ).mpr ((hw ψ hψ).mono u.2)
  have hvalid : ∀ u : Set.Ici w, Forces V₀ u φ :=
    (forall_forces_iff_eval_eq_top V₀ φ).mpr
      (h (OrderDual (UpperSet (Set.Ici w))) (fun p ↦ OrderDual.toDual (V₀ p)) hmod)
  exact (forces_subtype_Ici_iff V w ⟨w, le_rfl⟩ φ).mp (hvalid ⟨w, le_rfl⟩)

end Semantics
end ImpFormula

/-! ### Implicative Hilbert Calculus `{K, S, MP}` and Completeness -/

/-- Derivability `ImpDerives Γ φ` in the purely implicative intuitionistic Hilbert calculus
`{K, S, MP}` from hypothesis set `Γ`. -/
inductive ImpDerives {P : Type u} (Γ : Set (ImpFormula P)) : ImpFormula P → Prop where
  /-- Hypothesis rule: every `φ ∈ Γ` is derivable from `Γ`. -/
  | hyp {φ : ImpFormula P} (h : φ ∈ Γ) : ImpDerives Γ φ
  /-- Axiom `K`: `φ → (ψ → φ)`. -/
  | k (φ ψ : ImpFormula P) : ImpDerives Γ (φ.imp (ψ.imp φ))
  /-- Axiom `S`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | s (φ ψ χ : ImpFormula P) :
      ImpDerives Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Modus Ponens: from `φ → ψ` and `φ`, derive `ψ`. -/
  | mp {φ ψ : ImpFormula P} : ImpDerives Γ (φ.imp ψ) → ImpDerives Γ φ → ImpDerives Γ ψ

namespace ImpDerives
section Calculus
variable {P : Type u} {Γ Δ : Set (ImpFormula P)} {φ ψ χ : ImpFormula P}

/-- Reflexivity combinator `I = S K K`: `Γ ⊢ φ → φ`. -/
theorem id (φ : ImpFormula P) : ImpDerives Γ (φ.imp φ) :=
  .mp (.mp (.s φ (φ.imp φ) φ) (.k φ (φ.imp φ))) (.k φ φ)
/-- Cut (transitivity of derivability) for `ImpDerives`. -/
theorem of_forall_derives (hΔ : ImpDerives Δ φ) (hΓ : ∀ θ ∈ Δ, ImpDerives Γ θ) :
    ImpDerives Γ φ := by
  induction hΔ with
  | hyp hmem => exact hΓ _ hmem
  | k a b => exact .k a b
  | s a b c => exact .s a b c
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
/-- Monotonicity of `ImpDerives` under hypothesis inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : ImpDerives Γ φ) : ImpDerives Δ φ :=
  h.of_forall_derives fun _ hmem ↦ .hyp (hsub hmem)
/-- Deduction theorem for `{K, S, MP}`: `insert φ Γ ⊢ ψ ↔ Γ ⊢ φ → ψ`. -/
theorem deduction_theorem : ImpDerives (insert φ Γ) ψ ↔ ImpDerives Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  induction h with
  | @hyp θ hmem =>
    rcases Set.mem_insert_iff.mp hmem with hθ | hΓ
    · rw [hθ]; exact id φ
    · exact .mp (.k θ φ) (.hyp hΓ)
  | k a b => exact .mp (.k _ φ) (.k a b)
  | s a b c => exact .mp (.k _ φ) (.s a b c)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.s φ _ _) ih₁) ih₂
/-- Transitivity of derivable implication in `ImpDerives`. -/
theorem imp_trans (h₁ : ImpDerives Γ (φ.imp ψ)) (h₂ : ImpDerives Γ (ψ.imp χ)) :
    ImpDerives Γ (φ.imp χ) :=
  deduction_theorem.mp (.mp (h₂.mono (Set.subset_insert φ Γ))
    (.mp (h₁.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))))
/-- Syntactic compactness of `ImpDerives`. -/
theorem iff_exists_finset_subset : ImpDerives Γ φ ↔
    ∃ Γ₀ : Finset (ImpFormula P), (↑Γ₀ : Set (ImpFormula P)) ⊆ Γ ∧ ImpDerives (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Γ₀, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  have hE : ((∅ : Finset (ImpFormula P)) : Set (ImpFormula P)) ⊆ Γ := by simp
  induction h with
  | @hyp θ hmem =>
    exact ⟨{θ}, by simpa using hmem, .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self θ))⟩
  | k a b => exact ⟨∅, hE, .k a b⟩
  | s a b c => exact ⟨∅, hE, .s a b c⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, hsub₁, h₁⟩
    rcases ih₂ with ⟨Γ₂, hsub₂, h₂⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, .mp (h₁.mono ?_) (h₂.mono ?_)⟩ <;> rw [Finset.coe_union]
    · exact Set.union_subset hsub₁ hsub₂
    · exact Set.subset_union_left
    · exact Set.subset_union_right
/-- Every `{K, S, MP}`-derivation embeds into full intuitionistic Hilbert provability
`IntProvable`. -/
theorem toIntProvable (h : ImpDerives Γ φ) :
    IntProvable (ImpFormula.toInt '' Γ) φ.toInt := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | k a b => exact .axI1 _ _
  | s a b c => exact .axI2 _ _ _
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
/-- Local Kripke soundness over arbitrary preorders `W : Type*`. -/
theorem forces_of_forall_forces {W : Type*} [Preorder W] {V : P → UpperSet W} {w : W}
    (h : ImpDerives Γ φ) (hΓ : ∀ ψ ∈ Γ, ImpFormula.Forces V w ψ) :
    ImpFormula.Forces V w φ := by
  rw [ImpFormula.forces_toInt]
  refine h.toIntProvable.forces_of_forall_forces ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [← ImpFormula.forces_toInt]
  exact hΓ ψ hψ
/-- Algebraic Heyting soundness over arbitrary Heyting algebras `H : Type*`. -/
theorem eval_eq_top {H : Type*} [HeytingAlgebra H] {v : P → H} (h : ImpDerives Γ φ)
    (hv : ∀ ψ ∈ Γ, ψ.eval v = ⊤) : φ.eval v = ⊤ := by
  rw [ImpFormula.eval_toInt]
  exact h.toIntProvable.eval_eq_top (ImpFormula.modelsTheory_toInt_iff.mp hv)
/-- Soundness of `ImpDerives` with respect to local Kripke consequence
`ImpFormula.KripkeEntails`. -/
theorem sound_kripke (h : ImpDerives Γ φ) : ImpFormula.KripkeEntails Γ φ :=
  fun _ _ _ _ hΓ ↦ h.forces_of_forall_forces hΓ
/-- Soundness of `ImpDerives` with respect to Heyting consequence
`ImpFormula.HeytingEntails`. -/
theorem sound_heyting (h : ImpDerives Γ φ) : ImpFormula.HeytingEntails Γ φ :=
  fun _ _ _ hv ↦ h.eval_eq_top hv
/-- No atomic propositional variable is derivable from the empty context in `{K, S, MP}`. -/
theorem not_empty_var (p : P) : ¬ ImpDerives (∅ : Set (ImpFormula P)) (.var p) := fun h ↦
  Bool.false_ne_true <| h.eval_eq_top (v := fun _ ↦ false) fun _ hmem ↦ hmem.elim
/-- Every formula derivable from `∅` in `{K, S, MP}` is an implication. -/
theorem exists_imp_of_empty {φ : ImpFormula P} (h : ImpDerives (∅ : Set (ImpFormula P)) φ) :
    ∃ α β : ImpFormula P, φ = α.imp β := by
  cases φ with
  | var p => exact (not_empty_var p h).elim
  | imp α β => exact ⟨α, β, rfl⟩

end Calculus

section Completeness
variable {P : Type u}

/-- Canonical worlds for the implicative fragment: deductively closed sets of `ImpFormula P`
ordered by inclusion `⊆`. -/
abbrev DeductiveClosure (P : Type u) : Type u :=
  { Γ : Set (ImpFormula P) // ∀ φ, ImpDerives Γ φ → φ ∈ Γ }
/-- Order characterization on `DeductiveClosure P`: `Γ ≤ Δ ↔ Γ.1 ⊆ Δ.1`. -/
theorem deductiveClosure_le_iff {Γ Δ : DeductiveClosure P} : Γ ≤ Δ ↔ Γ.1 ⊆ Δ.1 := Iff.rfl
/-- Deductive closure operator `ImpDerives.closure Γ` sending `Γ` to `{φ | ImpDerives Γ φ}`. -/
@[expose] def closure (Γ : Set (ImpFormula P)) : DeductiveClosure P :=
  ⟨{ φ | ImpDerives Γ φ }, fun _ h ↦ h.of_forall_derives fun _ hθ ↦ hθ⟩
/-- Definitional unfolding of `ImpDerives.closure`. -/
lemma closure_def (Γ : Set (ImpFormula P)) :
    closure Γ = ⟨{ φ | ImpDerives Γ φ }, fun _ h ↦ h.of_forall_derives fun _ hθ ↦ hθ⟩ := rfl
/-- Membership in `(ImpDerives.closure Γ).1` is derivability from `Γ`. -/
@[simp, grind =] lemma mem_closure_iff {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    φ ∈ (closure Γ).1 ↔ ImpDerives Γ φ := Iff.rfl
/-- Every set of formulas is contained in its deductive closure. -/
theorem subset_closure (Γ : Set (ImpFormula P)) : Γ ⊆ (closure Γ).1 := fun _ h ↦ .hyp h
/-- Monotonicity of `ImpDerives.closure` under set inclusion. -/
theorem closure_mono {Γ Δ : Set (ImpFormula P)} (h : Γ ⊆ Δ) : closure Γ ≤ closure Δ :=
  fun _ hφ ↦ hφ.mono h

/-- Canonical persistent valuation on `DeductiveClosure P` sending `p` to `{Γ | var p ∈ Γ.1}`. -/
@[expose] def canonicalVal (P : Type u) (p : P) : UpperSet (DeductiveClosure P) :=
  ⟨{ Γ : DeductiveClosure P | ImpFormula.var p ∈ Γ.1 }, fun _ _ hle hmem ↦ hle hmem⟩
/-- Definitional unfolding of `ImpDerives.canonicalVal`. -/
lemma canonicalVal_def (P : Type u) (p : P) :
    canonicalVal P p =
      ⟨{ Γ : DeductiveClosure P | ImpFormula.var p ∈ Γ.1 }, fun _ _ hle hmem ↦ hle hmem⟩ := rfl
/-- Underlying carrier set of `ImpDerives.canonicalVal P p`. -/
@[simp, grind =] lemma coe_canonicalVal (P : Type u) (p : P) :
    (canonicalVal P p : Set (DeductiveClosure P)) =
      { Γ : DeductiveClosure P | ImpFormula.var p ∈ Γ.1 } := rfl
/-- Membership of `Γ : DeductiveClosure P` in `ImpDerives.canonicalVal P p` is
`ImpFormula.var p ∈ Γ.1`. -/
@[simp, grind =] lemma mem_canonicalVal_iff {p : P} {Γ : DeductiveClosure P} :
    Γ ∈ canonicalVal P p ↔ ImpFormula.var p ∈ Γ.1 := Iff.rfl

/-- Canonical truth lemma for the implicative deductive-closure frame: a closed theory `Γ`
forces `φ` under `ImpDerives.canonicalVal P` if and only if `φ ∈ Γ.1`. -/
@[simp, grind =] theorem forces_canonicalVal_iff (Γ : DeductiveClosure P) (φ : ImpFormula P) :
    ImpFormula.Forces (canonicalVal P) Γ φ ↔ φ ∈ Γ.1 := by
  induction φ generalizing Γ with
  | var p => rw [ImpFormula.forces_var, mem_canonicalVal_iff]
  | imp ψ χ ihψ ihχ =>
    refine ⟨fun h ↦ ?_, fun h Δ hle hψ ↦ ?_⟩
    · let Γ' : DeductiveClosure P := closure (insert ψ Γ.1)
      have hle : Γ ≤ Γ' := fun θ hθ ↦ .hyp (Set.mem_insert_of_mem ψ hθ)
      have hψmem : ψ ∈ Γ'.1 := .hyp (Set.mem_insert ψ Γ.1)
      have hχmem : χ ∈ Γ'.1 := (ihχ Γ').mp (h hle ((ihψ Γ').mpr hψmem))
      exact Γ.2 (ψ.imp χ) (deduction_theorem.mp hχmem)
    · have hmem : ψ.imp χ ∈ Δ.1 := hle h
      have hψmem : ψ ∈ Δ.1 := (ihψ Δ).mp hψ
      exact (ihχ Δ).mpr (Δ.2 χ (.mp (.hyp hmem) (.hyp hψmem)))

/-- Strong Kripke soundness and completeness for `{K, S, MP}`:
`ImpDerives Γ φ ↔ ImpFormula.KripkeEntails Γ φ`. -/
theorem iff_kripkeEntails {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    ImpDerives Γ φ ↔ ImpFormula.KripkeEntails Γ φ := by
  refine ⟨sound_kripke, fun h ↦ ?_⟩
  let Γ₀ : DeductiveClosure P := closure Γ
  have hforces : ∀ ψ ∈ Γ, ImpFormula.Forces (canonicalVal P) Γ₀ ψ := fun ψ hψ ↦
    (forces_canonicalVal_iff Γ₀ ψ).mpr (subset_closure Γ hψ)
  exact (forces_canonicalVal_iff Γ₀ φ).mp (h (DeductiveClosure P) (canonicalVal P) Γ₀ hforces)
/-- Strong Heyting algebraic soundness and completeness for `{K, S, MP}`:
`ImpDerives Γ φ ↔ ImpFormula.HeytingEntails Γ φ`. -/
theorem iff_heytingEntails {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    ImpDerives Γ φ ↔ ImpFormula.HeytingEntails Γ φ :=
  ⟨sound_heyting, fun h ↦ iff_kripkeEntails.mpr (ImpFormula.heytingEntails_imp_kripkeEntails h)⟩
/-- Strong conservativity of `{K, S, MP}` inside full intuitionistic Hilbert provability
`IntProvable`. -/
theorem iff_intProvable {Γ : Set (ImpFormula P)} {φ : ImpFormula P} :
    ImpDerives Γ φ ↔ IntProvable (ImpFormula.toInt '' Γ) φ.toInt :=
  ⟨toIntProvable, fun h ↦ iff_kripkeEntails.mpr
    (ImpFormula.kripkeEntails_toInt_iff.mpr h.kripkeEntails)⟩
/-- Theoremhood conservativity over the empty context:
`ImpDerives ∅ φ ↔ IntProvable ∅ φ.toInt`. -/
theorem empty_iff_intProvable {φ : ImpFormula P} :
    ImpDerives (∅ : Set (ImpFormula P)) φ ↔
      IntProvable (∅ : Set (_root_.IntFormula P)) φ.toInt := by
  simpa using iff_intProvable (Γ := (∅ : Set (ImpFormula P))) (φ := φ)
/-- Six-way equivalence (`List.TFAE`) unifying `{K, S, MP}` derivability, implicative Kripke and
Heyting entailment, and full intuitionistic provability and semantics. -/
theorem completeness_tfae (Γ : Set (ImpFormula P)) (φ : ImpFormula P) :
    [ImpDerives Γ φ,
      ImpFormula.KripkeEntails Γ φ,
      ImpFormula.HeytingEntails Γ φ,
      IntProvable (ImpFormula.toInt '' Γ) φ.toInt,
      _root_.IntFormula.KripkeEntails (ImpFormula.toInt '' Γ) φ.toInt,
      _root_.IntFormula.HeytingEntails (ImpFormula.toInt '' Γ) φ.toInt].TFAE := by
  tfae_have 1 ↔ 2 := iff_kripkeEntails
  tfae_have 1 ↔ 3 := iff_heytingEntails
  tfae_have 1 ↔ 4 := iff_intProvable
  tfae_have 4 ↔ 5 := IntProvable.iff_kripkeEntails
  tfae_have 4 ↔ 6 := IntProvable.iff_heytingEntails
  tfae_finish

end Completeness

section Witnesses
variable {P : Type u}

/-- Positive derivability witness: `var p → var p` is derivable from `∅` in `{K, S, MP}`. -/
theorem self (p : P) :
    ImpDerives (∅ : Set (ImpFormula P)) ((ImpFormula.var p).imp (ImpFormula.var p)) :=
  id (.var p)
/-- Negative sharpness witness: Peirce's law `((p → q) → p) → p` for distinct variables `p ≠ q`
is not derivable from `∅` in `{K, S, MP}`, refuted on the three-element chain `Fin 3`. -/
theorem not_peirce {p q : P} (hpq : p ≠ q) :
    ¬ ImpDerives (∅ : Set (ImpFormula P))
      ((((ImpFormula.var p).imp (ImpFormula.var q)).imp (ImpFormula.var p)).imp
        (ImpFormula.var p)) := by
  classical
  intro h
  let inst : HeytingAlgebra (Fin 3) := (LinearOrder.toBiheytingAlgebra (Fin 3)).toHeytingAlgebra
  let v : P → Fin 3 := fun r ↦ if r = p then 1 else 0
  have hv_p : v p = 1 := by simp [v]
  have hv_q : v q = 0 := by simp [v, hpq.symm]
  have heval := @eval_eq_top P ∅ _ (Fin 3) inst v h (fun _ hmem ↦ hmem.elim)
  simp only [ImpFormula.eval_imp, ImpFormula.eval_var, hv_p, hv_q] at heval
  exact (by decide : (((((1 : Fin 3) ⇨ 0) ⇨ 1) ⇨ 1) ≠ ⊤)) heval
/-- Concrete `ℕ`-indexed refutation of Peirce's law
`(((var 0).imp (var 1)).imp (var 0)).imp (var 0)` in `ImpDerives ∅`. -/
theorem not_impDerives_peirce_nat :
    ¬ ImpDerives (∅ : Set (ImpFormula ℕ))
      ((((ImpFormula.var 0).imp (ImpFormula.var 1)).imp (ImpFormula.var 0)).imp
        (ImpFormula.var 0)) :=
  not_peirce Nat.zero_ne_one
/-- Non-vacuity witness: when `P` is nonempty, some formula is derivable from `∅`. -/
theorem exists_empty_derivable [Nonempty P] : ∃ φ : ImpFormula P, ImpDerives ∅ φ :=
  let ⟨p⟩ := ‹Nonempty P›
  ⟨(ImpFormula.var p).imp (ImpFormula.var p), self p⟩
/-- Non-tautology witness: when `P` is nonempty, some formula is not derivable from `∅`. -/
theorem exists_not_empty_derivable [Nonempty P] : ∃ φ : ImpFormula P, ¬ ImpDerives ∅ φ :=
  let ⟨p⟩ := ‹Nonempty P›
  ⟨ImpFormula.var p, not_empty_var p⟩

end Witnesses
end ImpDerives

section SyntaxWitnesses
/-- Over `Fin 2`, `(var 0).imp (var 1)` is distinct from `var 0` in `ImpFormula`. -/
theorem ImpFormula.finTwo_imp_ne_var :
    (ImpFormula.var (0 : Fin 2)).imp (ImpFormula.var 1) ≠ ImpFormula.var 0 := nofun
/-- Over `Fin 2`, `(var 0).and (var 1)` differs from `(var 0).imp (var 1)` in `ImpConjFormula`. -/
theorem ImpConjFormula.finTwo_and_ne_imp :
    (ImpConjFormula.var (0 : Fin 2)).and (ImpConjFormula.var 1) ≠
      (ImpConjFormula.var 0).imp (ImpConjFormula.var 1) := nofun
/-- Over `Empty`, there are no formulas in `ImpFormula Empty`. -/
theorem ImpFormula.empty_isEmpty : IsEmpty (ImpFormula Empty) := inferInstance
/-- Over `Empty`, there are no formulas in `ImpConjFormula Empty`. -/
theorem ImpConjFormula.empty_isEmpty : IsEmpty (ImpConjFormula Empty) := inferInstance
end SyntaxWitnesses
end Subintuitionistic

/-! ### Fragment Predicates and Canonical Bijections on `IntFormula` -/

namespace IntFormula
open Subintuitionistic
section Fragments
variable {P : Type u} {Q : Type v}
/-- Predicate for purely implicational formulas in `IntFormula P` (no `bot`, `and`, or `or`). -/
@[expose] def IsImpOnly : _root_.IntFormula P → Prop
  | .var _ => True | .bot | .and _ _ | .or _ _ => False
  | .imp φ ψ => IsImpOnly φ ∧ IsImpOnly ψ
/-- Definitional unfolding of `PaperLib.IntFormula.IsImpOnly`. -/
lemma isImpOnly_def (φ : _root_.IntFormula P) :
    IsImpOnly φ = match φ with
      | .var _ => True | .bot | .and _ _ | .or _ _ => False
      | .imp a b => IsImpOnly a ∧ IsImpOnly b := by
  cases φ <;> rfl
/-- Atomic variables are purely implicational. -/
@[simp, grind .] theorem isImpOnly_var (p : P) : IsImpOnly (_root_.IntFormula.var p) := trivial
/-- Falsum `bot` is not purely implicational. -/
@[simp] theorem not_isImpOnly_bot : ¬ IsImpOnly (_root_.IntFormula.bot : _root_.IntFormula P) := id
/-- No conjunction `φ.and ψ` is purely implicational. -/
@[simp] theorem not_isImpOnly_and (φ ψ : _root_.IntFormula P) : ¬ IsImpOnly (φ.and ψ) := id
/-- No disjunction `φ.or ψ` is purely implicational. -/
@[simp] theorem not_isImpOnly_or (φ ψ : _root_.IntFormula P) : ¬ IsImpOnly (φ.or ψ) := id
/-- An implication `φ.imp ψ` is purely implicational iff both `φ` and `ψ` are. -/
@[simp, grind =] theorem isImpOnly_imp_iff {φ ψ : _root_.IntFormula P} :
    IsImpOnly (φ.imp ψ) ↔ IsImpOnly φ ∧ IsImpOnly ψ := Iff.rfl
/-- Derived verum `top` is not purely implicational (since it unfolds to `bot → bot`). -/
@[simp] theorem not_isImpOnly_top : ¬ IsImpOnly (_root_.IntFormula.top : _root_.IntFormula P) := by
  simp [_root_.IntFormula.top_def]
/-- Derived negation `φ.neg` is not purely implicational. -/
@[simp] theorem not_isImpOnly_neg (φ : _root_.IntFormula P) : ¬ IsImpOnly φ.neg := by
  simp [_root_.IntFormula.neg_def]
/-- Derived bi-implication `φ.biimp ψ` is not purely implicational. -/
@[simp] theorem not_isImpOnly_biimp (φ ψ : _root_.IntFormula P) : ¬ IsImpOnly (φ.biimp ψ) := by
  simp [_root_.IntFormula.biimp_def]
/-- Variable renaming preserves and reflects `PaperLib.IntFormula.IsImpOnly`. -/
@[simp, grind =] theorem isImpOnly_map_iff (f : P → Q) {φ : _root_.IntFormula P} :
    IsImpOnly (φ.map f) ↔ IsImpOnly φ := by induction φ <;> simp [*]
/-- An iterated implication `listImp ls ψ` is `IsImpOnly` iff `ψ` and all `χ ∈ ls` are. -/
@[grind =] theorem isImpOnly_listImp_iff {ls : List (_root_.IntFormula P)}
    {ψ : _root_.IntFormula P} :
    IsImpOnly (listImp ls ψ) ↔ (∀ χ ∈ ls, IsImpOnly χ) ∧ IsImpOnly ψ := by
  induction ls with
  | nil => simp
  | cons _ _ ih =>
    simp only [listImp_cons, isImpOnly_imp_iff, ih, List.mem_cons, forall_eq_or_imp]; tauto
/-- Every formula in the range of `ImpFormula.toInt` satisfies `PaperLib.IntFormula.IsImpOnly`. -/
@[simp, grind .] theorem isImpOnly_toInt (φ : ImpFormula P) : IsImpOnly φ.toInt := by
  induction φ <;> simp [*]

/-- Extract an `ImpFormula P` from an `IntFormula P` satisfying `IsImpOnly`. -/
@[expose] def ofImpOnly : (φ : _root_.IntFormula P) → IsImpOnly φ → ImpFormula P
  | .var p, _ => .var p | .imp φ ψ, h => .imp (ofImpOnly φ h.1) (ofImpOnly ψ h.2)
/-- Evaluating `ofImpOnly` on an atomic variable returns `ImpFormula.var p`. -/
@[simp, grind =] lemma ofImpOnly_var (p : P) (h : IsImpOnly (_root_.IntFormula.var p)) :
    ofImpOnly (_root_.IntFormula.var p) h = ImpFormula.var p := rfl
/-- Evaluating `ofImpOnly` on an implication recurses on its components. -/
@[simp, grind =] lemma ofImpOnly_imp (φ ψ : _root_.IntFormula P) (h : IsImpOnly (φ.imp ψ)) :
    ofImpOnly (φ.imp ψ) h = (ofImpOnly φ h.1).imp (ofImpOnly ψ h.2) := rfl
/-- Embedding `ofImpOnly φ h` back into `IntFormula P` recovers `φ`. -/
@[simp, grind =] theorem toInt_ofImpOnly (φ : _root_.IntFormula P) (h : IsImpOnly φ) :
    (ofImpOnly φ h).toInt = φ := by
  induction φ with
  | var _ => rfl | bot | and _ _ | or _ _ => exact h.elim
  | imp _ _ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]
/-- Applying `ofImpOnly` to `φ.toInt` recovers `φ : ImpFormula P`. -/
@[simp, grind =] theorem ofImpOnly_toInt (φ : ImpFormula P) (h : IsImpOnly φ.toInt) :
    ofImpOnly φ.toInt h = φ := by induction φ <;> simp [*]
/-- Characterization of `IsImpOnly` as the exact image of `ImpFormula.toInt`. -/
@[grind =] theorem isImpOnly_iff_exists_toInt {φ : _root_.IntFormula P} :
    IsImpOnly φ ↔ ∃ ψ : ImpFormula P, ψ.toInt = φ :=
  ⟨fun h ↦ ⟨ofImpOnly φ h, toInt_ofImpOnly φ h⟩, fun ⟨ψ, hψ⟩ ↦ hψ ▸ isImpOnly_toInt ψ⟩
/-- Exact set-range characterization of `ImpFormula.toInt`. -/
theorem range_toInt_impFormula_eq :
    Set.range (ImpFormula.toInt : ImpFormula P → _root_.IntFormula P) = {φ | IsImpOnly φ} := by
  ext φ; exact isImpOnly_iff_exists_toInt.symm
/-- Canonical bijection `{φ : IntFormula P // IsImpOnly φ} ≃ ImpFormula P`. -/
@[expose] def impOnlyEquiv : {φ : _root_.IntFormula P // IsImpOnly φ} ≃ ImpFormula P where
  toFun x := ofImpOnly x.1 x.2; invFun ψ := ⟨ψ.toInt, isImpOnly_toInt ψ⟩
  left_inv x := Subtype.ext (toInt_ofImpOnly x.1 x.2)
  right_inv ψ := ofImpOnly_toInt ψ (isImpOnly_toInt ψ)
/-- Forward evaluation of `impOnlyEquiv` on a subtype witness `x`. -/
@[simp, grind =] lemma impOnlyEquiv_apply (x : {φ : _root_.IntFormula P // IsImpOnly φ}) :
    impOnlyEquiv x = ofImpOnly x.1 x.2 := rfl
/-- Inverse evaluation of `impOnlyEquiv` embeds `ψ : ImpFormula P` via `toInt`. -/
@[simp, grind =] lemma impOnlyEquiv_symm_apply (ψ : ImpFormula P) :
    impOnlyEquiv.symm ψ = ⟨ψ.toInt, isImpOnly_toInt ψ⟩ := rfl
/-- Underlying `IntFormula` of `impOnlyEquiv x` embedded back via `toInt` equals `x.1`. -/
@[grind =] theorem toInt_impOnlyEquiv (x : {φ : _root_.IntFormula P // IsImpOnly φ}) :
    (impOnlyEquiv x).toInt = x.1 := toInt_ofImpOnly x.1 x.2

/-- Predicate for implication–conjunction formulas in `IntFormula P` (no `bot` or `or`). -/
@[expose] def IsImpConjOnly : _root_.IntFormula P → Prop
  | .var _ => True | .bot | .or _ _ => False
  | .and φ ψ | .imp φ ψ => IsImpConjOnly φ ∧ IsImpConjOnly ψ
/-- Definitional unfolding of `PaperLib.IntFormula.IsImpConjOnly`. -/
lemma isImpConjOnly_def (φ : _root_.IntFormula P) :
    IsImpConjOnly φ = match φ with
      | .var _ => True | .bot | .or _ _ => False
      | .and a b | .imp a b => IsImpConjOnly a ∧ IsImpConjOnly b := by cases φ <;> rfl
/-- Atomic variables are implication–conjunction formulas. -/
@[simp, grind .] theorem isImpConjOnly_var (p : P) :
    IsImpConjOnly (_root_.IntFormula.var p) := trivial
/-- Falsum `bot` is not an implication–conjunction formula. -/
@[simp] theorem not_isImpConjOnly_bot :
    ¬ IsImpConjOnly (_root_.IntFormula.bot : _root_.IntFormula P) := id
/-- A conjunction `φ.and ψ` is implication–conjunction iff both `φ` and `ψ` are. -/
@[simp, grind =] theorem isImpConjOnly_and_iff {φ ψ : _root_.IntFormula P} :
    IsImpConjOnly (φ.and ψ) ↔ IsImpConjOnly φ ∧ IsImpConjOnly ψ := Iff.rfl
/-- No disjunction `φ.or ψ` is an implication–conjunction formula. -/
@[simp] theorem not_isImpConjOnly_or (φ ψ : _root_.IntFormula P) :
    ¬ IsImpConjOnly (φ.or ψ) := id
/-- An implication `φ.imp ψ` is implication–conjunction iff both `φ` and `ψ` are. -/
@[simp, grind =] theorem isImpConjOnly_imp_iff {φ ψ : _root_.IntFormula P} :
    IsImpConjOnly (φ.imp ψ) ↔ IsImpConjOnly φ ∧ IsImpConjOnly ψ := Iff.rfl
/-- Derived verum `top` is not an implication–conjunction formula. -/
@[simp] theorem not_isImpConjOnly_top :
    ¬ IsImpConjOnly (_root_.IntFormula.top : _root_.IntFormula P) := by
  simp [_root_.IntFormula.top_def]
/-- Derived negation `φ.neg` is not an implication–conjunction formula. -/
@[simp] theorem not_isImpConjOnly_neg (φ : _root_.IntFormula P) : ¬ IsImpConjOnly φ.neg := by
  simp [_root_.IntFormula.neg_def]
/-- A bi-implication `φ.biimp ψ` is implication–conjunction iff both `φ` and `ψ` are. -/
@[simp, grind =] theorem isImpConjOnly_biimp_iff {φ ψ : _root_.IntFormula P} :
    IsImpConjOnly (φ.biimp ψ) ↔ IsImpConjOnly φ ∧ IsImpConjOnly ψ := by
  rw [_root_.IntFormula.biimp_def, isImpConjOnly_and_iff, isImpConjOnly_imp_iff,
    isImpConjOnly_imp_iff]
  tauto
/-- Variable renaming preserves and reflects `PaperLib.IntFormula.IsImpConjOnly`. -/
@[simp, grind =] theorem isImpConjOnly_map_iff (f : P → Q) {φ : _root_.IntFormula P} :
    IsImpConjOnly (φ.map f) ↔ IsImpConjOnly φ := by induction φ <;> simp [*]
/-- An iterated implication `listImp ls ψ` is `IsImpConjOnly` iff `ψ` and all `χ ∈ ls` are. -/
@[grind =] theorem isImpConjOnly_listImp_iff {ls : List (_root_.IntFormula P)}
    {ψ : _root_.IntFormula P} :
    IsImpConjOnly (listImp ls ψ) ↔ (∀ χ ∈ ls, IsImpConjOnly χ) ∧ IsImpConjOnly ψ := by
  induction ls with
  | nil => simp
  | cons _ _ ih =>
    simp only [listImp_cons, isImpConjOnly_imp_iff, ih, List.mem_cons, forall_eq_or_imp]; tauto
/-- Every purely implicational formula is also an implication–conjunction formula. -/
theorem IsImpOnly.isImpConjOnly {φ : _root_.IntFormula P} (h : IsImpOnly φ) :
    IsImpConjOnly φ := by
  induction φ with
  | var _ => trivial | bot | and _ _ | or _ _ => exact h.elim
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
/-- Every formula in the range of `ImpConjFormula.toInt` satisfies `IsImpConjOnly`. -/
@[simp, grind .] theorem isImpConjOnly_toInt (φ : ImpConjFormula P) : IsImpConjOnly φ.toInt := by
  induction φ <;> simp [*]

/-- Extract an `ImpConjFormula P` from an `IntFormula P` satisfying `IsImpConjOnly`. -/
@[expose] def ofImpConjOnly : (φ : _root_.IntFormula P) → IsImpConjOnly φ → ImpConjFormula P
  | .var p, _ => .var p | .and φ ψ, h => .and (ofImpConjOnly φ h.1) (ofImpConjOnly ψ h.2)
  | .imp φ ψ, h => .imp (ofImpConjOnly φ h.1) (ofImpConjOnly ψ h.2)
/-- Evaluating `ofImpConjOnly` on `var p` returns `ImpConjFormula.var p`. -/
@[simp, grind =] lemma ofImpConjOnly_var (p : P) (h : IsImpConjOnly (_root_.IntFormula.var p)) :
    ofImpConjOnly (_root_.IntFormula.var p) h = ImpConjFormula.var p := rfl
/-- Evaluating `ofImpConjOnly` on a conjunction recurses on its conjuncts. -/
@[simp, grind =] lemma ofImpConjOnly_and (φ ψ : _root_.IntFormula P)
    (h : IsImpConjOnly (φ.and ψ)) :
    ofImpConjOnly (φ.and ψ) h = (ofImpConjOnly φ h.1).and (ofImpConjOnly ψ h.2) := rfl
/-- Evaluating `ofImpConjOnly` on an implication recurses on its components. -/
@[simp, grind =] lemma ofImpConjOnly_imp (φ ψ : _root_.IntFormula P)
    (h : IsImpConjOnly (φ.imp ψ)) :
    ofImpConjOnly (φ.imp ψ) h = (ofImpConjOnly φ h.1).imp (ofImpConjOnly ψ h.2) := rfl
/-- Embedding `ofImpConjOnly φ h` back into `IntFormula P` recovers `φ`. -/
@[simp, grind =] theorem toInt_ofImpConjOnly (φ : _root_.IntFormula P) (h : IsImpConjOnly φ) :
    (ofImpConjOnly φ h).toInt = φ := by
  induction φ with
  | var _ => rfl | bot | or _ _ => exact h.elim
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]
/-- Applying `ofImpConjOnly` to `φ.toInt` recovers `φ : ImpConjFormula P`. -/
@[simp, grind =] theorem ofImpConjOnly_toInt (φ : ImpConjFormula P)
    (h : IsImpConjOnly φ.toInt) : ofImpConjOnly φ.toInt h = φ := by induction φ <;> simp [*]
/-- Characterization of `IsImpConjOnly` as the exact image of `ImpConjFormula.toInt`. -/
@[grind =] theorem isImpConjOnly_iff_exists_toInt {φ : _root_.IntFormula P} :
    IsImpConjOnly φ ↔ ∃ ψ : ImpConjFormula P, ψ.toInt = φ :=
  ⟨fun h ↦ ⟨ofImpConjOnly φ h, toInt_ofImpConjOnly φ h⟩, fun ⟨ψ, hψ⟩ ↦ hψ ▸ isImpConjOnly_toInt ψ⟩
/-- Exact set-range characterization of `ImpConjFormula.toInt`. -/
theorem range_toInt_impConjFormula_eq :
    Set.range (ImpConjFormula.toInt : ImpConjFormula P → _root_.IntFormula P) =
      {φ | IsImpConjOnly φ} := by
  ext φ; exact isImpConjOnly_iff_exists_toInt.symm
/-- Canonical bijection `{φ : IntFormula P // IsImpConjOnly φ} ≃ ImpConjFormula P`. -/
@[expose] def impConjOnlyEquiv :
    {φ : _root_.IntFormula P // IsImpConjOnly φ} ≃ ImpConjFormula P where
  toFun x := ofImpConjOnly x.1 x.2; invFun ψ := ⟨ψ.toInt, isImpConjOnly_toInt ψ⟩
  left_inv x := Subtype.ext (toInt_ofImpConjOnly x.1 x.2)
  right_inv ψ := ofImpConjOnly_toInt ψ (isImpConjOnly_toInt ψ)
/-- Forward evaluation of `impConjOnlyEquiv` on a subtype witness `x`. -/
@[simp, grind =] lemma impConjOnlyEquiv_apply (x : {φ : _root_.IntFormula P // IsImpConjOnly φ}) :
    impConjOnlyEquiv x = ofImpConjOnly x.1 x.2 := rfl
/-- Inverse evaluation of `impConjOnlyEquiv` embeds `ψ` via `ImpConjFormula.toInt`. -/
@[simp, grind =] lemma impConjOnlyEquiv_symm_apply (ψ : ImpConjFormula P) :
    impConjOnlyEquiv.symm ψ = ⟨ψ.toInt, isImpConjOnly_toInt ψ⟩ := rfl
/-- Underlying `IntFormula` of `impConjOnlyEquiv x` embedded back via `toInt` equals `x.1`. -/
@[grind =] theorem toInt_impConjOnlyEquiv (x : {φ : _root_.IntFormula P // IsImpConjOnly φ}) :
    (impConjOnlyEquiv x).toInt = x.1 := toInt_ofImpConjOnly x.1 x.2
end Fragments

section FragmentWitnesses
/-- Over `Fin 2`, `IntFormula.bot` does not lie in the implicational fragment. -/
theorem finTwo_not_isImpOnly_bot :
    ¬ IsImpOnly (_root_.IntFormula.bot : _root_.IntFormula (Fin 2)) := not_isImpOnly_bot
/-- Over `Fin 2`, `(var 0).and (var 1)` does not lie in the implicational fragment. -/
theorem finTwo_not_isImpOnly_and :
    ¬ IsImpOnly ((_root_.IntFormula.var (0 : Fin 2)).and (_root_.IntFormula.var 1)) :=
  not_isImpOnly_and _ _
/-- Over `Fin 2`, `(var 0).and (var 1)` lies in the implication–conjunction fragment. -/
theorem finTwo_isImpConjOnly_and :
    IsImpConjOnly ((_root_.IntFormula.var (0 : Fin 2)).and (_root_.IntFormula.var 1)) :=
  ⟨trivial, trivial⟩
/-- Over `Fin 2`, `(var 0).or (var 1)` does not lie in the implication–conjunction fragment. -/
theorem finTwo_not_isImpConjOnly_or :
    ¬ IsImpConjOnly ((_root_.IntFormula.var (0 : Fin 2)).or (_root_.IntFormula.var 1)) :=
  not_isImpConjOnly_or _ _
/-- Over `Fin 2`, `(var 0).imp (var 1)` lies in the implicational fragment. -/
theorem finTwo_isImpOnly_imp :
    IsImpOnly ((_root_.IntFormula.var (0 : Fin 2)).imp (_root_.IntFormula.var 1)) :=
  ⟨trivial, trivial⟩
end FragmentWitnesses
end IntFormula
end PaperLib
