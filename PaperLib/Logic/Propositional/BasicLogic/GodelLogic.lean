module

public import PaperLib.Logic.Propositional.BasicLogic.Formula
public import PaperLib.Logic.Propositional.BasicLogic.LindenbaumAlgebra
public import PaperLib.Logic.Propositional.BasicLogic.Specialization
public import PaperLib.Logic.ManyValued.FuzzyImplication
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Order.CompleteLatticeIntervals

import PaperLib.Logic.Propositional.BasicLogic.TAlgebra
import PaperLib.Order.Heyting.Subdirect
import Mathlib.Basic.Countable.Small
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Propositional Gödel Fuzzy Logic: Hilbert Calculus, Deduction, and Completeness

This module formalizes propositional Gödel fuzzy logic `G` (Dummett's intermediate logic `LC`,
equivalently Hájek's Basic Logic `BL` extended with contraction `(A6) : φ → (φ & φ)`) over
`BLFormula P`. We establish equivalence between the contraction-extended `BLProvable` calculus and
Hájek's Hilbert presentation `(A1)–(A8)` with modus ponens, prove the Deduction Theorem, construct
the Gödel Lindenbaum algebra, prove order soundness and `[0, 1]` soundness, and establish countable
strong completeness over the standard Gödel algebra `unitInterval` via prime-filter quotient
chains and countable dense linear-order embeddings.

## Main declarations

- `PaperLib.GodelLogic.contractionAxioms`, `PaperLib.GodelLogic.Provable`,
  `PaperLib.GodelLogic.HilbertProvable`, `PaperLib.GodelLogic.provable_iff_hilbertProvable`:
  propositional Gödel provability and equivalence with Hájek's `(A1)–(A8)` Hilbert calculus.
- `PaperLib.GodelLogic.Provable.deduction_iff`, `PaperLib.GodelLogic.conjList`,
  `PaperLib.GodelLogic.disjList`: Deduction Theorem and iterated finite conjunction/disjunction API.
- `PaperLib.GodelLogic.eval`, `PaperLib.GodelLogic.Provable.eval_eq_one`,
  `PaperLib.GodelLogic.ordersoundness_le`: standard `[0, 1]` Gödel semantics and order soundness
  (`sInf (eval v '' Γ) ≤ eval v φ`).
- `PaperLib.GodelLogic.exists_eval_eq_one_and_lt_one_of_countable`,
  `PaperLib.GodelLogic.exists_eval_eq_one_and_lt_one`,
  `PaperLib.GodelLogic.provable_empty_iff_forall_eval_eq_one`: countable strong completeness and
  weak completeness of propositional Gödel logic over `[0, 1]`.
-/

public section

namespace PaperLib

namespace GodelLogic

open BLFormula

section SyntaxHelpers

variable {P Q : Type*}

/-- Finite set of atomic propositional variables occurring in a `BLFormula P`. -/
@[expose]
def atoms [DecidableEq P] : BLFormula P → Finset P
  | .atom p => {p}
  | .bot => ∅
  | .conj φ ψ => atoms φ ∪ atoms ψ
  | .impl φ ψ => atoms φ ∪ atoms ψ

/-- `atoms` on `atom p` is the singleton `{p}`. -/
@[simp, grind =]
lemma atoms_atom [DecidableEq P] (p : P) : atoms (.atom p) = {p} := rfl

/-- `atoms` on `bot` is empty. -/
@[simp, grind =]
lemma atoms_bot [DecidableEq P] : atoms (.bot : BLFormula P) = ∅ := rfl

/-- `atoms` distributes over `conj`. -/
@[simp, grind =]
lemma atoms_conj [DecidableEq P] (φ ψ : BLFormula P) :
    atoms (.conj φ ψ) = atoms φ ∪ atoms ψ := rfl

/-- `atoms` distributes over `impl`. -/
@[simp, grind =]
lemma atoms_impl [DecidableEq P] (φ ψ : BLFormula P) :
    atoms (.impl φ ψ) = atoms φ ∪ atoms ψ := rfl

/-- Iterated conjunction of a list of formulas, defaulting to `BLFormula.top` on `[]`. -/
@[expose]
def conjList : List (BLFormula P) → BLFormula P
  | [] => BLFormula.top
  | φ :: l => BLFormula.conj φ (conjList l)

/-- Definitional unfolding of `conjList`. -/
lemma conjList_def (l : List (BLFormula P)) :
    conjList l = match l with | [] => BLFormula.top | φ :: l' => .conj φ (conjList l') := by
  cases l <;> rfl

/-- `conjList` of the empty list is `top`. -/
@[simp, grind =]
lemma conjList_nil : conjList ([] : List (BLFormula P)) = BLFormula.top := rfl

/-- `conjList` of a cons cell `φ :: l` is `conj φ (conjList l)`. -/
@[simp, grind =]
lemma conjList_cons (φ : BLFormula P) (l : List (BLFormula P)) :
    conjList (φ :: l) = BLFormula.conj φ (conjList l) := rfl

/-- Iterated disjunction of a list of formulas, defaulting to `BLFormula.bot` on `[]`. -/
@[expose]
def disjList : List (BLFormula P) → BLFormula P
  | [] => BLFormula.bot
  | φ :: l => BLFormula.join φ (disjList l)

/-- Definitional unfolding of `disjList`. -/
lemma disjList_def (l : List (BLFormula P)) :
    disjList l = match l with | [] => BLFormula.bot | φ :: l' => .join φ (disjList l') := by
  cases l <;> rfl

/-- `disjList` of the empty list is `bot`. -/
@[simp, grind =]
lemma disjList_nil : disjList ([] : List (BLFormula P)) = BLFormula.bot := rfl

/-- `disjList` of a cons cell `φ :: l` is `join φ (disjList l)`. -/
@[simp, grind =]
lemma disjList_cons (φ : BLFormula P) (l : List (BLFormula P)) :
    disjList (φ :: l) = BLFormula.join φ (disjList l) := rfl

/-- `BLFormula.bind` commutes with `conjList`. -/
@[simp, grind =]
lemma bind_conjList (σ : P → BLFormula Q) (l : List (BLFormula P)) :
    (conjList l).bind σ = conjList (l.map (BLFormula.bind σ)) := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- `BLFormula.bind` commutes with `disjList`. -/
@[simp, grind =]
lemma bind_disjList (σ : P → BLFormula Q) (l : List (BLFormula P)) :
    (disjList l).bind σ = disjList (l.map (BLFormula.bind σ)) := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

end SyntaxHelpers

section CalculiAndDeduction

open scoped BLAlgebra

/-- Schema of contraction axioms `φ → (φ & φ)` extending Basic Logic `BL` to Gödel logic `G`. -/
@[expose]
def contractionAxioms (P : Type*) : Set (BLFormula P) :=
  Set.range fun φ : BLFormula P ↦ .impl φ (.conj φ φ)

/-- Characterization of membership in `contractionAxioms P`. -/
@[simp, grind =]
lemma mem_contractionAxioms {P : Type*} {ψ : BLFormula P} :
    ψ ∈ contractionAxioms P ↔ ∃ φ : BLFormula P, ψ = .impl φ (.conj φ φ) := by
  simp only [contractionAxioms, Set.mem_range, eq_comm]

/-- Propositional Gödel provability `Γ ⊢_G φ` defined as Basic Logic provability from
`Γ ∪ contractionAxioms P`. -/
@[expose]
def Provable {P : Type*} (Γ : Set (BLFormula P)) (φ : BLFormula P) : Prop :=
  BLProvable (Γ ∪ contractionAxioms P) φ

/-- Unfolding equation for `GodelLogic.Provable`. -/
lemma provable_def {P : Type*} (Γ : Set (BLFormula P)) (φ : BLFormula P) :
    Provable Γ φ = BLProvable (Γ ∪ contractionAxioms P) φ := rfl

/-- Hájek's Hilbert-style calculus `(A1)–(A8)` with modus ponens for propositional Gödel logic. -/
inductive HilbertProvable {P : Type*} (Γ : Set (BLFormula P)) : BLFormula P → Prop where
  /-- Assumption rule for `φ ∈ Γ`. -/
  | ax_mem {φ} : φ ∈ Γ → HilbertProvable Γ φ
  /-- Modus ponens: from `φ` and `φ → ψ` infer `ψ`. -/
  | mp {φ ψ} : HilbertProvable Γ φ → HilbertProvable Γ (.impl φ ψ) → HilbertProvable Γ ψ
  /-- `(A1)`: `(φ → ψ) → ((ψ → χ) → (φ → χ))`. -/
  | a1 (φ ψ χ) : HilbertProvable Γ (.impl (.impl φ ψ) (.impl (.impl ψ χ) (.impl φ χ)))
  /-- `(A2)`: `(φ & ψ) → φ`. -/
  | a2 (φ ψ) : HilbertProvable Γ (.impl (.conj φ ψ) φ)
  /-- `(A3)`: `(φ & ψ) → (ψ & φ)`. -/
  | a3 (φ ψ) : HilbertProvable Γ (.impl (.conj φ ψ) (.conj ψ φ))
  /-- `(A4a)`: `(φ → (ψ → χ)) → ((φ & ψ) → χ)`. -/
  | a4a (φ ψ χ) : HilbertProvable Γ (.impl (.impl φ (.impl ψ χ)) (.impl (.conj φ ψ) χ))
  /-- `(A4b)`: `((φ & ψ) → χ) → (φ → (ψ → χ))`. -/
  | a4b (φ ψ χ) : HilbertProvable Γ (.impl (.impl (.conj φ ψ) χ) (.impl φ (.impl ψ χ)))
  /-- `(A6)`: `φ → (φ & φ)`. -/
  | a6 (φ) : HilbertProvable Γ (.impl φ (.conj φ φ))
  /-- `(A7)`: `((φ → ψ) → χ) → (((ψ → φ) → χ) → χ)`. -/
  | a7 (φ ψ χ) :
      HilbertProvable Γ (.impl (.impl (.impl φ ψ) χ) (.impl (.impl (.impl ψ φ) χ) χ))
  /-- `(A8)`: `⊥ → φ`. -/
  | a8 (φ) : HilbertProvable Γ (.impl .bot φ)

namespace Provable

variable {P Q : Type*} {Γ Δ : Set (BLFormula P)}

/-- Lifting a Basic Logic derivation from `Γ` to a Gödel derivation from `Γ`. -/
theorem of_blProvable {φ : BLFormula P} (h : BLProvable Γ φ) : Provable Γ φ :=
  h.mono Set.subset_union_left

/-- Hypothesis rule: every formula `φ ∈ Γ` is Gödel-provable from `Γ`. -/
theorem ax_mem {φ : BLFormula P} (h : φ ∈ Γ) : Provable Γ φ :=
  BLProvable.ax_mem (Or.inl h)

/-- Modus ponens rule for `GodelLogic.Provable`. -/
theorem mp {φ ψ : BLFormula P} (hφ : Provable Γ φ) (himp : Provable Γ (.impl φ ψ)) :
    Provable Γ ψ :=
  BLProvable.mp hφ himp

/-- Contraction axiom `(A6)`: `Γ ⊢_G φ → (φ & φ)`. -/
theorem contraction (φ : BLFormula P) : Provable Γ (.impl φ (.conj φ φ)) :=
  BLProvable.ax_mem (Or.inr ⟨φ, rfl⟩)

/-- Reflexivity of implication: `Γ ⊢_G φ → φ`. -/
theorem impl_refl (φ : BLFormula P) : Provable Γ (.impl φ φ) :=
  BLProvable.impl_refl φ

/-- Provability of `⊤ = ⊥ → ⊥`. -/
theorem top : Provable Γ (BLFormula.top : BLFormula P) :=
  BLProvable.top

/-- Transitivity of implication (syllogism). -/
theorem impl_trans {φ ψ χ : BLFormula P}
    (h₁ : Provable Γ (.impl φ ψ)) (h₂ : Provable Γ (.impl ψ χ)) :
    Provable Γ (.impl φ χ) :=
  BLProvable.impl_trans h₁ h₂

/-- Ex falso quodlibet: `Γ ⊢_G ⊥ → φ`. -/
theorem bot_impl (φ : BLFormula P) : Provable Γ (.impl .bot φ) :=
  BLProvable.bot_impl φ

/-- Verum ex quolibet: `Γ ⊢_G φ → ⊤`. -/
theorem impl_top (φ : BLFormula P) : Provable Γ (.impl φ .top) :=
  BLProvable.impl_top φ

/-- Commutativity of conjunction: `Γ ⊢_G (φ & ψ) → (ψ & φ)`. -/
theorem conj_comm (φ ψ : BLFormula P) : Provable Γ (.impl (.conj φ ψ) (.conj ψ φ)) :=
  BLProvable.conj_comm φ ψ

/-- Left associativity of conjunction. -/
theorem conj_assoc_left (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.conj (.conj φ ψ) χ) (.conj φ (.conj ψ χ))) :=
  BLProvable.conj_assoc_left φ ψ χ

/-- Right associativity of conjunction. -/
theorem conj_assoc_right (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.conj φ (.conj ψ χ)) (.conj (.conj φ ψ) χ)) :=
  BLProvable.conj_assoc_right φ ψ χ

/-- Uncurrying rule: from `Γ ⊢_G χ → (φ → ψ)` infer `Γ ⊢_G (χ & φ) → ψ`. -/
theorem resid_to_conj {φ ψ χ : BLFormula P} (h : Provable Γ (.impl χ (.impl φ ψ))) :
    Provable Γ (.impl (.conj χ φ) ψ) :=
  BLProvable.resid_to_conj h

/-- Currying rule: from `Γ ⊢_G (χ & φ) → ψ` infer `Γ ⊢_G χ → (φ → ψ)`. -/
theorem conj_to_resid {φ ψ χ : BLFormula P} (h : Provable Γ (.impl (.conj χ φ) ψ)) :
    Provable Γ (.impl χ (.impl φ ψ)) :=
  BLProvable.conj_to_resid h

/-- Left projection of lattice meet. -/
theorem meet_le_left (φ ψ : BLFormula P) : Provable Γ (.impl (.meet φ ψ) φ) :=
  BLProvable.meet_le_left φ ψ

/-- Right projection of lattice meet. -/
theorem meet_le_right (φ ψ : BLFormula P) : Provable Γ (.impl (.meet φ ψ) ψ) :=
  BLProvable.meet_le_right φ ψ

/-- Greatest lower bound rule for lattice meet. -/
theorem le_meet {φ ψ χ : BLFormula P}
    (h₁ : Provable Γ (.impl χ φ)) (h₂ : Provable Γ (.impl χ ψ)) :
    Provable Γ (.impl χ (.meet φ ψ)) :=
  BLProvable.le_meet h₁ h₂

/-- Left injection into lattice join. -/
theorem le_join_left (φ ψ : BLFormula P) : Provable Γ (.impl φ (.join φ ψ)) :=
  BLProvable.le_join_left φ ψ

/-- Right injection into lattice join. -/
theorem le_join_right (φ ψ : BLFormula P) : Provable Γ (.impl ψ (.join φ ψ)) :=
  BLProvable.le_join_right φ ψ

/-- Least upper bound rule for lattice join. -/
theorem join_le {φ ψ χ : BLFormula P}
    (h₁ : Provable Γ (.impl φ χ)) (h₂ : Provable Γ (.impl ψ χ)) :
    Provable Γ (.impl (.join φ ψ) χ) :=
  BLProvable.join_le h₁ h₂

/-- Prelinearity axiom: `Γ ⊢_G ⊤ → ((φ → ψ) ∨ (ψ → φ))`. -/
theorem prelin (φ ψ : BLFormula P) :
    Provable Γ (.impl .top (.join (.impl φ ψ) (.impl ψ φ))) :=
  BLProvable.prelin φ ψ

/-- Prelinearity theorem without antecedent: `Γ ⊢_G (φ → ψ) ∨ (ψ → φ)`. -/
theorem prelin_join (φ ψ : BLFormula P) :
    Provable Γ (.join (.impl φ ψ) (.impl ψ φ)) :=
  mp top (prelin φ ψ)

/-- Bi-implication introduction. -/
theorem iff_intro {φ ψ : BLFormula P}
    (h₁ : Provable Γ (.impl φ ψ)) (h₂ : Provable Γ (.impl ψ φ)) :
    Provable Γ (.iff φ ψ) :=
  BLProvable.iff_intro h₁ h₂

/-- Left elimination of bi-implication. -/
theorem iff_elim_left {φ ψ : BLFormula P} (h : Provable Γ (.iff φ ψ)) :
    Provable Γ (.impl φ ψ) :=
  BLProvable.iff_elim_left h

/-- Right elimination of bi-implication. -/
theorem iff_elim_right {φ ψ : BLFormula P} (h : Provable Γ (.iff φ ψ)) :
    Provable Γ (.impl ψ φ) :=
  BLProvable.iff_elim_right h

/-- Monotonicity of `Provable` with respect to theory inclusion `Γ ⊆ Δ`. -/
theorem mono (hΓΔ : Γ ⊆ Δ) {φ : BLFormula P} (h : Provable Γ φ) : Provable Δ φ :=
  BLProvable.mono (Set.union_subset_union_left _ hΓΔ) h

/-- Cut closure for `Provable`. -/
theorem of_forall_provable {φ : BLFormula P} (h : Provable Δ φ)
    (hΔ : ∀ ψ ∈ Δ, Provable Γ ψ) : Provable Γ φ :=
  BLProvable.of_forall_blProvable h fun ψ hmem ↦ by
    rcases hmem with hψ | ⟨α, rfl⟩
    · exact hΔ ψ hψ
    · exact contraction α

/-- Substitution invariance of `GodelLogic.Provable`. -/
theorem bind (σ : P → BLFormula Q) {φ : BLFormula P} (h : Provable Γ φ) :
    Provable (BLFormula.bind σ '' Γ) (φ.bind σ) := by
  have hsub := BLProvable.bind σ h
  refine BLProvable.of_forall_blProvable hsub fun ψ hmem ↦ ?_
  rcases hmem with ⟨α, hα, rfl⟩
  rcases hα with hαΓ | ⟨β, rfl⟩
  · exact ax_mem ⟨α, hαΓ, rfl⟩
  · exact contraction (β.bind σ)

/-- Variable renaming invariance of `GodelLogic.Provable`. -/
theorem map (f : P → Q) {φ : BLFormula P} (h : Provable Γ φ) :
    Provable (BLFormula.map f '' Γ) (φ.map f) := by
  have hEq : BLFormula.map f '' Γ = BLFormula.bind (atom ∘ f) '' Γ := by
    ext ψ; simp only [Set.mem_image, map_eq_bind]
  rw [hEq, map_eq_bind]
  exact h.bind (atom ∘ f)

/-- Conjunction left projection `(φ & ψ) → φ` derived in `BL` / `G`. -/
theorem conj_le_left (φ ψ : BLFormula P) : Provable Γ (.impl (.conj φ ψ) φ) := by
  refine of_blProvable (BLProvable.iff_forall_evalBL_eq_one.mpr fun L _ v _ ↦ ?_)
  rw [evalBL_impl, evalBL_conj, BLAlgebra.resid_eq_one_iff]
  exact BLAlgebra.mul_le_left _ _

/-- Conjunction right projection `(φ & ψ) → ψ` derived in `BL` / `G`. -/
theorem conj_le_right (φ ψ : BLFormula P) : Provable Γ (.impl (.conj φ ψ) ψ) := by
  refine of_blProvable (BLProvable.iff_forall_evalBL_eq_one.mpr fun L _ v _ ↦ ?_)
  rw [evalBL_impl, evalBL_conj, BLAlgebra.resid_eq_one_iff]
  exact BLAlgebra.mul_le_right _ _

/-- Axiom `(A1)`: `(φ → ψ) → ((ψ → χ) → (φ → χ))`. -/
theorem a1 (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.impl φ ψ) (.impl (.impl ψ χ) (.impl φ χ))) := by
  refine of_blProvable (BLProvable.iff_forall_evalBL_eq_one.mpr fun L _ v _ ↦ ?_)
  simp only [evalBL_impl, BLAlgebra.resid_eq_one_iff]
  exact BLAlgebra.resid_le_resid_resid _ _ _

/-- Axiom `(A4a)`: `(φ → (ψ → χ)) → ((φ & ψ) → χ)`. -/
theorem a4a (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.impl φ (.impl ψ χ)) (.impl (.conj φ ψ) χ)) := by
  refine of_blProvable (BLProvable.iff_forall_evalBL_eq_one.mpr fun L _ v _ ↦ ?_)
  simp only [evalBL_impl, evalBL_conj]
  rw [BLAlgebra.resid_eq_one_iff, BLAlgebra.resid_resid_eq_mul_resid]

/-- Axiom `(A4b)`: `((φ & ψ) → χ) → (φ → (ψ → χ))`. -/
theorem a4b (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.impl (.conj φ ψ) χ) (.impl φ (.impl ψ χ))) := by
  refine of_blProvable (BLProvable.iff_forall_evalBL_eq_one.mpr fun L _ v _ ↦ ?_)
  simp only [evalBL_impl, evalBL_conj]
  rw [BLAlgebra.resid_eq_one_iff, BLAlgebra.resid_resid_eq_mul_resid]

/-- Axiom `(A7)`: `((φ → ψ) → χ) → (((ψ → φ) → χ) → χ)`. -/
theorem a7 (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.impl (.impl φ ψ) χ) (.impl (.impl (.impl ψ φ) χ) χ)) := by
  refine of_blProvable (BLProvable.iff_forall_evalBL_eq_one.mpr fun L _ v _ ↦ ?_)
  simp only [evalBL_impl]
  rw [BLAlgebra.resid_eq_one_iff, BLAlgebra.le_resid_iff]
  set x := evalBL v φ ↠ evalBL v ψ
  set y := evalBL v ψ ↠ evalBL v φ
  set c := evalBL v χ
  have hx : x * ((x ↠ c) * (y ↠ c)) ≤ c := by
    rw [← mul_assoc, mul_comm x (x ↠ c)]
    exact (BLAlgebra.mul_le_left _ _).trans (BLAlgebra.resid_mul_le x c)
  have hy : y * ((x ↠ c) * (y ↠ c)) ≤ c := by
    rw [← mul_assoc, mul_comm y (x ↠ c), mul_assoc]
    exact (BLAlgebra.mul_le_right _ _).trans (BLAlgebra.mul_resid_le y c)
  calc
    (x ↠ c) * (y ↠ c) = 1 * ((x ↠ c) * (y ↠ c)) := by rw [one_mul]
    _ = (x ⊔ y) * ((x ↠ c) * (y ↠ c)) := by rw [BLAlgebra.resid_sup_resid]
    _ = x * ((x ↠ c) * (y ↠ c)) ⊔ y * ((x ↠ c) * (y ↠ c)) := BLAlgebra.sup_mul _ _ _
    _ ≤ c := sup_le hx hy

/-- Weakening combinator `φ → (ψ → φ)`. -/
theorem impl_k (φ ψ : BLFormula P) : Provable Γ (.impl φ (.impl ψ φ)) :=
  mp (conj_le_left φ ψ) (a4b φ ψ φ)

/-- Exchange of antecedents: `(φ → (ψ → χ)) → (ψ → (φ → χ))`. -/
theorem impl_exchange (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.impl φ (.impl ψ χ)) (.impl ψ (.impl φ χ))) :=
  impl_trans (a4a φ ψ χ) (impl_trans (mp (conj_comm ψ φ) (a1 (.conj ψ φ) (.conj φ ψ) χ))
    (a4b ψ φ χ))

/-- Contraction of repeated antecedents: `(φ → (φ → ψ)) → (φ → ψ)`. -/
theorem impl_contract (φ ψ : BLFormula P) :
    Provable Γ (.impl (.impl φ (.impl φ ψ)) (.impl φ ψ)) :=
  impl_trans (a4a φ φ ψ) (mp (contraction φ) (a1 φ (.conj φ φ) ψ))

/-- Transitivity in curried combinator form: `(φ → ψ) → ((ψ → χ) → (φ → χ))`. -/
theorem impl_b' (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.impl φ ψ) (.impl (.impl ψ χ) (.impl φ χ))) := a1 φ ψ χ

/-- Composition in curried form: `(ψ → χ) → ((φ → ψ) → (φ → χ))`. -/
theorem impl_b (φ ψ χ : BLFormula P) :
    Provable Γ (.impl (.impl ψ χ) (.impl (.impl φ ψ) (.impl φ χ))) :=
  mp (a1 φ ψ χ) (impl_exchange _ _ _)

/-- Monotonicity of implication in the right argument from provable implication. -/
theorem impl_mono_right (φ : BLFormula P) {ψ χ : BLFormula P} (h : Provable Γ (.impl ψ χ)) :
    Provable Γ (.impl (.impl φ ψ) (.impl φ χ)) :=
  mp h (impl_b φ ψ χ)

/-- Monotonicity of implication in the left argument from provable implication. -/
theorem impl_mono_left {φ ψ : BLFormula P} (h : Provable Γ (.impl φ ψ)) (χ : BLFormula P) :
    Provable Γ (.impl (.impl ψ χ) (.impl φ χ)) :=
  mp h (a1 φ ψ χ)

/-- Greatest lower bound rule for strong conjunction:
from `Γ ⊢_G χ → φ` and `Γ ⊢_G χ → ψ` infer `Γ ⊢_G χ → (φ & ψ)`. -/
theorem le_conj {φ ψ χ : BLFormula P}
    (h₁ : Provable Γ (.impl χ φ)) (h₂ : Provable Γ (.impl χ ψ)) :
    Provable Γ (.impl χ (.conj φ ψ)) := by
  have hcur : Provable Γ (.impl φ (.impl ψ (.conj φ ψ))) :=
    conj_to_resid (impl_refl (.conj φ ψ))
  have h1' : Provable Γ (.impl χ (.impl ψ (.conj φ ψ))) := impl_trans h₁ hcur
  have h2' : Provable Γ (.impl ψ (.impl χ (.conj φ ψ))) := mp h1' (impl_exchange _ _ _)
  have h3' : Provable Γ (.impl χ (.impl χ (.conj φ ψ))) := impl_trans h₂ h2'
  exact mp h3' (impl_contract χ (.conj φ ψ))

/-- Conjunction introduction: from `Γ ⊢_G φ` and `Γ ⊢_G ψ` infer `Γ ⊢_G φ & ψ`. -/
theorem conj_intro {φ ψ : BLFormula P} (hφ : Provable Γ φ) (hψ : Provable Γ ψ) :
    Provable Γ (.conj φ ψ) :=
  mp top (le_conj (mp hφ (impl_k φ .top)) (mp hψ (impl_k ψ .top)))

/-- Right-to-left Deduction Theorem (modus ponens under `insert`):
`Γ ⊢_G α → φ` implies `insert α Γ ⊢_G φ`. -/
theorem deduction_mp {α φ : BLFormula P} (h : Provable Γ (.impl α φ)) :
    Provable (insert α Γ) φ :=
  mp (ax_mem (Set.mem_insert α Γ)) (mono (Set.subset_insert α Γ) h)

/-- Every element of a list `l` is implied by `conjList l`. -/
theorem conjList_le_mem {l : List (BLFormula P)} {ψ : BLFormula P} (hψ : ψ ∈ l) :
    Provable Γ (.impl (conjList l) ψ) := by
  induction l with
  | nil => simp at hψ
  | cons α l ih =>
    simp only [List.mem_cons] at hψ
    rcases hψ with rfl | hmem
    · exact conj_le_left ψ (conjList l)
    · exact impl_trans (conj_le_right α (conjList l)) (ih hmem)

/-- `Γ ⊢_G conjList l` if and only if `Γ ⊢_G ψ` for every `ψ ∈ l`. -/
theorem provable_conjList_iff {l : List (BLFormula P)} :
    Provable Γ (conjList l) ↔ ∀ ψ ∈ l, Provable Γ ψ := by
  constructor
  · intro h ψ hψ
    exact mp h (conjList_le_mem hψ)
  · intro h
    induction l with
    | nil => exact top
    | cons α l ih =>
      exact conj_intro (h α (by simp)) (ih fun ψ hψ ↦ h ψ (by simp [hψ]))

/-- Every element `ψ ∈ l` implies `disjList l`. -/
theorem mem_le_disjList {l : List (BLFormula P)} {ψ : BLFormula P} (hψ : ψ ∈ l) :
    Provable Γ (.impl ψ (disjList l)) := by
  induction l with
  | nil => simp at hψ
  | cons α l ih =>
    simp only [List.mem_cons] at hψ
    rcases hψ with rfl | hmem
    · exact le_join_left ψ (disjList l)
    · exact impl_trans (ih hmem) (le_join_right α (disjList l))

/-- If every `ψ ∈ l` implies `χ`, then `disjList l` implies `χ`. -/
theorem disjList_le {l : List (BLFormula P)} {χ : BLFormula P}
    (h : ∀ ψ ∈ l, Provable Γ (.impl ψ χ)) :
    Provable Γ (.impl (disjList l) χ) := by
  induction l with
  | nil => exact bot_impl χ
  | cons α l ih =>
    exact join_le (h α (by simp)) (ih fun ψ hψ ↦ h ψ (by simp [hψ]))

/-- If every formula in `l₁` occurs in `l₂`, then `Γ ⊢_G conjList l₂ → conjList l₁`. -/
theorem conjList_impl_of_subset {l₁ l₂ : List (BLFormula P)} (hsub : ∀ ψ ∈ l₁, ψ ∈ l₂) :
    Provable Γ (.impl (conjList l₂) (conjList l₁)) := by
  induction l₁ with
  | nil => exact impl_top (conjList l₂)
  | cons α l ih =>
    exact le_conj (conjList_le_mem (hsub α (by simp))) (ih fun ψ hψ ↦ hsub ψ (by simp [hψ]))

/-- Every propositional Gödel theorem holds in Hájek's Hilbert calculus `(A1)–(A8) + MP`. -/
private theorem hilbert_of_a1_a8_helpers {Γ : Set (BLFormula P)} :
    (∀ φ, HilbertProvable Γ (.impl φ φ)) ∧
    (∀ φ ψ, HilbertProvable Γ (.impl φ (.impl ψ φ))) ∧
    (∀ φ ψ χ, HilbertProvable Γ (.impl (.impl φ (.impl ψ χ)) (.impl ψ (.impl φ χ)))) ∧
    (∀ φ ψ, HilbertProvable Γ (.impl (.impl φ (.impl φ ψ)) (.impl φ ψ))) := by
  have himpl_k : ∀ φ ψ : BLFormula P, HilbertProvable Γ (.impl φ (.impl ψ φ)) := fun φ ψ ↦
    HilbertProvable.mp (HilbertProvable.a2 φ ψ) (HilbertProvable.a4b φ ψ φ)
  have himpl_refl : ∀ φ : BLFormula P, HilbertProvable Γ (.impl φ φ) := fun φ ↦
    HilbertProvable.mp (HilbertProvable.a2 φ φ)
      (HilbertProvable.mp (HilbertProvable.a6 φ) (HilbertProvable.a1 φ (.conj φ φ) φ))
  have himpl_ex : ∀ φ ψ χ : BLFormula P,
      HilbertProvable Γ (.impl (.impl φ (.impl ψ χ)) (.impl ψ (.impl φ χ))) := fun φ ψ χ ↦
    HilbertProvable.mp
      (HilbertProvable.mp (HilbertProvable.a3 ψ φ)
        (HilbertProvable.a1 (.conj ψ φ) (.conj φ ψ) χ))
      (HilbertProvable.mp (HilbertProvable.a4a φ ψ χ)
        (HilbertProvable.a1 _ (.impl (.conj φ ψ) χ) _)) |>
      fun h ↦ HilbertProvable.mp (HilbertProvable.a4b ψ φ χ)
        (HilbertProvable.mp h (HilbertProvable.a1 _ (.impl (.conj ψ φ) χ) (.impl ψ (.impl φ χ))))
  have himpl_con : ∀ φ ψ : BLFormula P,
      HilbertProvable Γ (.impl (.impl φ (.impl φ ψ)) (.impl φ ψ)) := fun φ ψ ↦
    HilbertProvable.mp
      (HilbertProvable.mp (HilbertProvable.a6 φ) (HilbertProvable.a1 φ (.conj φ φ) ψ))
      (HilbertProvable.mp (HilbertProvable.a4a φ φ ψ)
        (HilbertProvable.a1 _ (.impl (.conj φ φ) ψ) _))
  exact ⟨himpl_refl, himpl_k, himpl_ex, himpl_con⟩

end Provable

namespace HilbertProvable

variable {P : Type*} {Γ Δ : Set (BLFormula P)}

private theorem impl_refl (φ : BLFormula P) : HilbertProvable Γ (.impl φ φ) :=
  Provable.hilbert_of_a1_a8_helpers.1 φ

private theorem impl_k (φ ψ : BLFormula P) : HilbertProvable Γ (.impl φ (.impl ψ φ)) :=
  Provable.hilbert_of_a1_a8_helpers.2.1 φ ψ

private theorem impl_exchange (φ ψ χ : BLFormula P) :
    HilbertProvable Γ (.impl (.impl φ (.impl ψ χ)) (.impl ψ (.impl φ χ))) :=
  Provable.hilbert_of_a1_a8_helpers.2.2.1 φ ψ χ

private theorem impl_contract (φ ψ : BLFormula P) :
    HilbertProvable Γ (.impl (.impl φ (.impl φ ψ)) (.impl φ ψ)) :=
  Provable.hilbert_of_a1_a8_helpers.2.2.2 φ ψ

private theorem impl_trans {φ ψ χ : BLFormula P}
    (h₁ : HilbertProvable Γ (.impl φ ψ)) (h₂ : HilbertProvable Γ (.impl ψ χ)) :
    HilbertProvable Γ (.impl φ χ) :=
  mp h₂ (mp h₁ (a1 φ ψ χ))

private theorem conj_le_right (φ ψ : BLFormula P) : HilbertProvable Γ (.impl (.conj φ ψ) ψ) :=
  impl_trans (a3 φ ψ) (a2 ψ φ)

private theorem le_conj {φ ψ χ : BLFormula P}
    (h₁ : HilbertProvable Γ (.impl χ φ)) (h₂ : HilbertProvable Γ (.impl χ ψ)) :
    HilbertProvable Γ (.impl χ (.conj φ ψ)) := by
  have hcur : HilbertProvable Γ (.impl φ (.impl ψ (.conj φ ψ))) :=
    mp (impl_refl (.conj φ ψ)) (a4b φ ψ (.conj φ ψ))
  have h1' := impl_trans h₁ hcur
  have h2' := mp h1' (impl_exchange _ _ _)
  have h3' := impl_trans h₂ h2'
  exact mp h3' (impl_contract χ (.conj φ ψ))

private theorem impl_mono_right (φ : BLFormula P) {ψ χ : BLFormula P}
    (h : HilbertProvable Γ (.impl ψ χ)) :
    HilbertProvable Γ (.impl (.impl φ ψ) (.impl φ χ)) :=
  mp h (mp (a1 φ ψ χ) (impl_exchange (.impl φ ψ) (.impl ψ χ) (.impl φ χ)))

private theorem mono (hΓΔ : Γ ⊆ Δ) {φ : BLFormula P} (h : HilbertProvable Γ φ) :
    HilbertProvable Δ φ := by
  induction h with
  | ax_mem hmem => exact ax_mem (hΓΔ hmem)
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | a1 a b c => exact a1 a b c
  | a2 a b => exact a2 a b
  | a3 a b => exact a3 a b
  | a4a a b c => exact a4a a b c
  | a4b a b c => exact a4b a b c
  | a6 a => exact a6 a
  | a7 a b c => exact a7 a b c
  | a8 a => exact a8 a

private theorem deduction_intro {α φ : BLFormula P} (h : HilbertProvable (insert α Γ) φ) :
    HilbertProvable Γ (.impl α φ) := by
  induction h with
  | ax_mem hmem =>
    rcases hmem with h | hx
    · rw [h]; exact impl_refl α
    · exact mp (ax_mem hx) (impl_k _ α)
  | mp _ _ ih₁ ih₂ =>
    exact impl_trans (le_conj ih₂ ih₁) (mp (impl_refl _) (a4a _ _ _))
  | a1 a b c => exact mp (a1 a b c) (impl_k _ α)
  | a2 a b => exact mp (a2 a b) (impl_k _ α)
  | a3 a b => exact mp (a3 a b) (impl_k _ α)
  | a4a a b c => exact mp (a4a a b c) (impl_k _ α)
  | a4b a b c => exact mp (a4b a b c) (impl_k _ α)
  | a6 a => exact mp (a6 a) (impl_k _ α)
  | a7 a b c => exact mp (a7 a b c) (impl_k _ α)
  | a8 a => exact mp (a8 a) (impl_k _ α)

private theorem meet_le_left (φ ψ : BLFormula P) : HilbertProvable Γ (.impl (.meet φ ψ) φ) :=
  a2 φ (.impl φ ψ)

private theorem meet_le_right (φ ψ : BLFormula P) : HilbertProvable Γ (.impl (.meet φ ψ) ψ) :=
  mp (mp (impl_refl (.impl φ ψ)) (impl_exchange (.impl φ ψ) φ ψ)) (a4a φ (.impl φ ψ) ψ)

private theorem le_meet {φ ψ χ : BLFormula P}
    (h₁ : HilbertProvable Γ (.impl χ φ)) (h₂ : HilbertProvable Γ (.impl χ ψ)) :
    HilbertProvable Γ (.impl χ (.meet φ ψ)) :=
  le_conj h₁ (impl_trans h₂ (impl_k _ _))

private theorem join_le {φ ψ χ : BLFormula P}
    (h₁ : HilbertProvable Γ (.impl φ χ)) (h₂ : HilbertProvable Γ (.impl ψ χ)) :
    HilbertProvable Γ (.impl (.join φ ψ) χ) := by
  have hleft : HilbertProvable Γ (.impl (.join φ ψ) (.impl (.impl φ ψ) χ)) :=
    impl_trans (meet_le_left _ _) (impl_mono_right (.impl φ ψ) h₂)
  have hright : HilbertProvable Γ (.impl (.join φ ψ) (.impl (.impl ψ φ) χ)) :=
    impl_trans (meet_le_right _ _) (impl_mono_right (.impl ψ φ) h₁)
  exact impl_trans (le_conj hleft hright) (mp (a7 φ ψ χ) (a4a _ _ _))

private theorem of_blProvable {Γ : Set (BLFormula P)} {φ : BLFormula P}
    (h : BLProvable (Γ ∪ contractionAxioms P) φ) : HilbertProvable Γ φ := by
  induction h with
  | ax_mem hmem =>
    rcases hmem with hφ | ⟨α, rfl⟩
    · exact ax_mem hφ
    · exact a6 α
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | impl_refl α => exact impl_refl α
  | impl_trans _ _ ih₁ ih₂ => exact impl_trans ih₁ ih₂
  | bot_impl α => exact a8 α
  | impl_top α => exact mp (impl_refl .bot) (impl_k .top α)
  | conj_comm α β => exact a3 α β
  | conj_assoc_left α β γ =>
    exact le_conj (impl_trans (a2 _ _) (a2 _ _))
      (le_conj (impl_trans (a2 _ _) (conj_le_right _ _)) (conj_le_right _ _))
  | conj_assoc_right α β γ =>
    exact le_conj (le_conj (a2 _ _) (impl_trans (conj_le_right _ _) (a2 _ _)))
      (impl_trans (conj_le_right _ _) (conj_le_right _ _))
  | top_conj α => exact conj_le_right .top α
  | conj_top_intro α =>
    exact le_conj (mp (impl_refl .bot) (impl_k .top α)) (impl_refl α)
  | resid_to_conj _ ih => exact mp ih (a4a _ _ _)
  | conj_to_resid _ ih => exact mp ih (a4b _ _ _)
  | meet_le_left α β => exact meet_le_left α β
  | meet_le_right α β => exact meet_le_right α β
  | le_meet _ _ ih₁ ih₂ => exact le_meet ih₁ ih₂
  | le_join_left α β =>
    exact le_meet (mp (impl_refl (.impl α β)) (impl_exchange (.impl α β) α β))
      (impl_k α (.impl β α))
  | le_join_right α β =>
    exact le_meet (impl_k β (.impl α β))
      (mp (impl_refl (.impl β α)) (impl_exchange (.impl β α) β α))
  | join_le _ _ ih₁ ih₂ => exact join_le ih₁ ih₂
  | prelin α β =>
    have hl : HilbertProvable Γ (.impl (.impl α β) (.join (.impl α β) (.impl β α))) :=
      le_meet (mp (impl_refl (.impl (.impl α β) (.impl β α))) (impl_exchange _ _ _))
        (impl_k _ _)
    have hr : HilbertProvable Γ (.impl (.impl β α) (.join (.impl α β) (.impl β α))) :=
      le_meet (impl_k _ _)
        (mp (impl_refl (.impl (.impl β α) (.impl α β))) (impl_exchange _ _ _))
    exact mp (mp hr (mp hl (a7 α β (.join (.impl α β) (.impl β α))))) (impl_k _ .top)
  | iff_intro _ _ ih₁ ih₂ =>
    exact mp ih₂ (mp ih₁ (mp (impl_refl (.conj _ _)) (a4b _ _ _)))
  | iff_elim_left _ ih => exact mp ih (a2 _ _)
  | iff_elim_right _ ih => exact mp ih (conj_le_right _ _)

end HilbertProvable

/-- Equivalence between `BL`-with-contraction provability (`GodelLogic.Provable`) and Hájek's
Hilbert calculus `(A1)–(A8) + MP` (`GodelLogic.HilbertProvable`). -/
theorem provable_iff_hilbertProvable {P : Type*} {Γ : Set (BLFormula P)} {φ : BLFormula P} :
    Provable Γ φ ↔ HilbertProvable Γ φ := by
  constructor
  · exact HilbertProvable.of_blProvable
  · intro h
    induction h with
    | ax_mem hmem => exact Provable.ax_mem hmem
    | mp _ _ ih₁ ih₂ => exact Provable.mp ih₁ ih₂
    | a1 a b c => exact Provable.a1 a b c
    | a2 a b => exact Provable.conj_le_left a b
    | a3 a b => exact Provable.conj_comm a b
    | a4a a b c => exact Provable.a4a a b c
    | a4b a b c => exact Provable.a4b a b c
    | a6 a => exact Provable.contraction a
    | a7 a b c => exact Provable.a7 a b c
    | a8 a => exact Provable.bot_impl a

namespace Provable

variable {P : Type*} {Γ : Set (BLFormula P)}

/-- Left-to-right Deduction Theorem for propositional Gödel logic:
`insert α Γ ⊢_G φ` implies `Γ ⊢_G α → φ`. -/
theorem deduction_intro {α φ : BLFormula P} (h : Provable (insert α Γ) φ) :
    Provable Γ (.impl α φ) :=
  provable_iff_hilbertProvable.mpr
    (HilbertProvable.deduction_intro (provable_iff_hilbertProvable.mp h))

/-- Deduction Theorem for propositional Gödel logic:
`insert α Γ ⊢_G φ` if and only if `Γ ⊢_G α → φ`. -/
theorem deduction_iff {α φ : BLFormula P} :
    Provable (insert α Γ) φ ↔ Provable Γ (.impl α φ) :=
  ⟨deduction_intro, deduction_mp⟩

/-- Compactness of Gödel derivability in finite-list conjunction form:
`Γ ⊢_G φ` iff there is a list `l` of elements of `Γ` with `∅ ⊢_G conjList l → φ`. -/
theorem provable_iff_exists_list {φ : BLFormula P} :
    Provable Γ φ ↔ ∃ l : List (BLFormula P), (∀ ψ ∈ l, ψ ∈ Γ) ∧
      Provable ∅ (.impl (conjList l) φ) := by
  constructor
  · intro h
    rw [provable_iff_hilbertProvable] at h
    induction h with
    | @ax_mem α hmem =>
      refine ⟨[α], fun ψ hψ ↦ ?_, conj_le_left α .top⟩
      rw [List.mem_singleton] at hψ
      exact hψ ▸ hmem
    | mp _ _ ih₁ ih₂ =>
      obtain ⟨l₁, hl₁, hp₁⟩ := ih₁
      obtain ⟨l₂, hl₂, hp₂⟩ := ih₂
      refine ⟨l₁ ++ l₂, fun ψ hψ ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hψ with h₁ | h₂
        · exact hl₁ ψ h₁
        · exact hl₂ ψ h₂
      · have hL : Provable (∅ : Set (BLFormula P)) (.impl (conjList (l₁ ++ l₂)) (conjList l₁)) :=
          conjList_impl_of_subset fun α hα ↦ List.mem_append_left l₂ hα
        have hR : Provable (∅ : Set (BLFormula P)) (.impl (conjList (l₁ ++ l₂)) (conjList l₂)) :=
          conjList_impl_of_subset fun α hα ↦ List.mem_append_right l₁ hα
        exact impl_trans (le_conj (impl_trans hR hp₂) (impl_trans hL hp₁))
          (resid_to_conj (impl_refl _))
    | a1 a b c => exact ⟨[], fun _ h ↦ by simp at h, mp (a1 a b c) (impl_k _ _)⟩
    | a2 a b => exact ⟨[], fun _ h ↦ by simp at h, mp (conj_le_left a b) (impl_k _ _)⟩
    | a3 a b => exact ⟨[], fun _ h ↦ by simp at h, mp (conj_comm a b) (impl_k _ _)⟩
    | a4a a b c => exact ⟨[], fun _ h ↦ by simp at h, mp (a4a a b c) (impl_k _ _)⟩
    | a4b a b c => exact ⟨[], fun _ h ↦ by simp at h, mp (a4b a b c) (impl_k _ _)⟩
    | a6 a => exact ⟨[], fun _ h ↦ by simp at h, mp (contraction a) (impl_k _ _)⟩
    | a7 a b c => exact ⟨[], fun _ h ↦ by simp at h, mp (a7 a b c) (impl_k _ _)⟩
    | a8 a => exact ⟨[], fun _ h ↦ by simp at h, mp (bot_impl a) (impl_k _ _)⟩
  · rintro ⟨l, hl, h⟩
    have hm : Provable Γ (.impl (conjList l) φ) := mono (Set.empty_subset Γ) h
    exact mp (provable_conjList_iff.mpr fun ψ hψ ↦ ax_mem (hl ψ hψ)) hm

/-- Finitary compactness of `Provable`: `Γ ⊢_G φ` iff a finite subset of `Γ` proves `φ`. -/
theorem provable_iff_exists_finset {φ : BLFormula P} :
    Provable Γ φ ↔ ∃ s : Finset (BLFormula P), (s : Set (BLFormula P)) ⊆ Γ ∧ Provable ↑s φ := by
  classical
  constructor
  · intro h
    obtain ⟨l, hl, hp⟩ := provable_iff_exists_list.mp h
    refine ⟨l.toFinset, fun ψ hψ ↦ hl ψ (List.mem_toFinset.mp hψ), ?_⟩
    exact provable_iff_exists_list.mpr ⟨l, fun ψ hψ ↦ by simpa using hψ, hp⟩
  · rintro ⟨s, hs, h⟩
    exact mono hs h

end Provable

end CalculiAndDeduction

section StandardSemanticsAndSoundness

open unitInterval

/-- Standard `[0, 1]`-valued Gödel propositional evaluation `BLFormula.eval TNorm.godel`. -/
@[expose]
noncomputable def eval {P : Type*} (v : P → unitInterval) : BLFormula P → unitInterval :=
  BLFormula.eval TNorm.godel v

/-- Definitional unfolding of `GodelLogic.eval`. -/
lemma eval_def {P : Type*} (v : P → unitInterval) :
    eval v = BLFormula.eval TNorm.godel v := rfl

section EvalSimp

variable {P Q : Type*} (v : P → unitInterval)

/-- Evaluating an atom returns the valuation at that atom. -/
@[simp, grind =]
lemma eval_atom (p : P) : eval v (.atom p) = v p := rfl

/-- Evaluating `⊥` yields `0`. -/
@[simp, grind =]
lemma eval_bot : eval v (.bot : BLFormula P) = 0 := rfl

/-- Evaluating strong conjunction in Gödel logic yields `min`. -/
@[simp, grind =]
lemma eval_conj (φ ψ : BLFormula P) :
    eval v (.conj φ ψ) = min (eval v φ) (eval v ψ) := by
  simp [eval, BLFormula.eval_conj, TNorm.godel_apply]

/-- Evaluating implication in Gödel logic yields `godelImplication`. -/
@[simp, grind =]
lemma eval_impl (φ ψ : BLFormula P) :
    eval v (.impl φ ψ) = godelImplication (eval v φ) (eval v ψ) := by
  simp [eval, BLFormula.eval_impl, TNorm.resid_godel]

/-- Evaluating `⊤` yields `1`. -/
@[simp, grind =]
lemma eval_top : eval v (.top : BLFormula P) = 1 :=
  BLFormula.eval_top TNorm.godel v

/-- Evaluating negation yields `godelImplication (eval v φ) 0`. -/
@[simp, grind =]
lemma eval_neg (φ : BLFormula P) :
    eval v (.neg φ) = godelImplication (eval v φ) 0 := by
  simp [BLFormula.neg_def]

/-- Evaluating lattice meet yields `min`. -/
@[simp, grind =]
lemma eval_meet (φ ψ : BLFormula P) :
    eval v (.meet φ ψ) = min (eval v φ) (eval v ψ) := by
  simpa [eval] using
    BLFormula.eval_meet (T := TNorm.godel) TAlgebra.instFactContinuousGodel.out v φ ψ

/-- Evaluating lattice join yields `max`. -/
@[simp, grind =]
lemma eval_join (φ ψ : BLFormula P) :
    eval v (.join φ ψ) = max (eval v φ) (eval v ψ) := by
  simpa [eval] using
    BLFormula.eval_join (T := TNorm.godel) TAlgebra.instFactContinuousGodel.out v φ ψ

/-- Evaluating a renamed formula composes with the renaming map. -/
@[simp, grind =]
theorem eval_map (w : Q → unitInterval) (f : P → Q) (φ : BLFormula P) :
    eval w (φ.map f) = eval (w ∘ f) φ :=
  BLFormula.eval_map TNorm.godel w f φ

/-- Evaluating a substituted formula composes with evaluating the substitution. -/
@[simp, grind =]
theorem eval_bind (w : Q → unitInterval) (s : P → BLFormula Q) (φ : BLFormula P) :
    eval w (φ.bind s) = eval (fun p ↦ eval w (s p)) φ :=
  BLFormula.eval_bind TNorm.godel w s φ

/-- Evaluating a formula depends only on its values at atoms occurring in the formula. -/
theorem eval_eq_of_eq_on_atoms [DecidableEq P] {v₁ v₂ : P → unitInterval} {φ : BLFormula P}
    (h : ∀ p ∈ atoms φ, v₁ p = v₂ p) : eval v₁ φ = eval v₂ φ := by
  induction φ with
  | atom p => exact h p (by simp)
  | bot => rfl
  | conj α β ih₁ ih₂ =>
    simp only [eval_conj]
    rw [ih₁ fun p hp ↦ h p (by simp [hp]), ih₂ fun p hp ↦ h p (by simp [hp])]
  | impl α β ih₁ ih₂ =>
    simp only [eval_impl]
    rw [ih₁ fun p hp ↦ h p (by simp [hp]), ih₂ fun p hp ↦ h p (by simp [hp])]

/-- Evaluating `conjList` over `[0, 1]`. -/
lemma eval_conjList (l : List (BLFormula P)) :
    eval v (conjList l) = l.foldr (fun φ acc ↦ min (eval v φ) acc) 1 := by
  induction l with
  | nil => simp
  | cons α l ih => simp [ih]

/-- Evaluating `disjList` over `[0, 1]`. -/
lemma eval_disjList (l : List (BLFormula P)) :
    eval v (disjList l) = l.foldr (fun φ acc ↦ max (eval v φ) acc) 0 := by
  induction l with
  | nil => simp
  | cons α l ih => simp [ih]

/-- `eval v (conjList l) = 1` iff every `φ ∈ l` has `eval v φ = 1`. -/
lemma eval_conjList_eq_one_iff {l : List (BLFormula P)} :
    eval v (conjList l) = 1 ↔ ∀ φ ∈ l, eval v φ = 1 := by
  induction l with
  | nil => simp
  | cons α l ih =>
    simp only [conjList_cons, eval_conj, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have hα : eval v α = 1 := le_antisymm unitInterval.le_one' (h ▸ min_le_left _ _)
      have hl : eval v (conjList l) = 1 :=
        le_antisymm unitInterval.le_one' (h ▸ min_le_right _ _)
      exact ⟨hα, ih.mp hl⟩
    · rintro ⟨hα, hl⟩
      rw [hα, ih.mpr hl, min_self]

/-- `eval v (disjList l) < 1` iff every `φ ∈ l` has `eval v φ < 1`. -/
lemma eval_disjList_lt_one_iff {l : List (BLFormula P)} :
    eval v (disjList l) < 1 ↔ ∀ φ ∈ l, eval v φ < 1 := by
  induction l with
  | nil => simp
  | cons α l ih =>
    simp only [disjList_cons, eval_join, max_lt_iff, List.mem_cons, forall_eq_or_imp, ih]

end EvalSimp

/-- Soundness in `[0, 1]`: every formula derivable from `Γ` evaluates to `1` whenever every
formula in `Γ` evaluates to `1`. -/
theorem Provable.eval_eq_one {P : Type*} {Γ : Set (BLFormula P)} {φ : BLFormula P}
    (h : Provable Γ φ) (v : P → unitInterval) (hΓ : ∀ ψ ∈ Γ, eval v ψ = 1) :
    eval v φ = 1 := by
  refine BLProvable.eval_eq_one TAlgebra.instFactContinuousGodel.out h v fun ψ hψ ↦ ?_
  rcases hψ with hψΓ | ⟨α, rfl⟩
  · exact hΓ ψ hψΓ
  · simp [BLFormula.eval_impl, TNorm.resid_godel, godelImplication_apply]

/-- Soundness for implication: `Γ ⊢_G φ → ψ` implies `eval v φ ≤ eval v ψ` when
`eval v '' Γ ⊆ {1}`. -/
theorem Provable.eval_le {P : Type*} {Γ : Set (BLFormula P)} {φ ψ : BLFormula P}
    (h : Provable Γ (.impl φ ψ)) (v : P → unitInterval) (hΓ : ∀ χ ∈ Γ, eval v χ = 1) :
    eval v φ ≤ eval v ψ := by
  have heq := h.eval_eq_one v hΓ
  rw [eval_impl, godelImplication_apply] at heq
  split_ifs at heq with hle
  · exact hle
  · exact heq ▸ unitInterval.le_one'

/-- Order soundness for propositional Gödel logic: `Γ ⊢_G φ` implies `sInf (eval v '' Γ) ≤ eval v φ`
for every valuation `v : P → unitInterval`. -/
theorem ordersoundness_le {P : Type*} {Γ : Set (BLFormula P)} {φ : BLFormula P}
    (h : Provable Γ φ) (v : P → unitInterval) :
    sInf (eval v '' Γ) ≤ eval v φ := by
  rw [provable_iff_hilbertProvable] at h
  induction h with
  | ax_mem hmem => exact sInf_le ⟨_, hmem, rfl⟩
  | mp _ _ ih₁ ih₂ =>
    rw [eval_impl, godelImplication_apply] at ih₂
    split_ifs at ih₂ with hle
    · exact ih₁.trans hle
    · exact ih₂
  | a1 a b c =>
    have h1 := (Provable.a1 a b c (Γ := (∅ : Set (BLFormula P)))).eval_eq_one v (by simp)
    exact h1 ▸ unitInterval.le_one'
  | a2 a b =>
    have h1 := (Provable.conj_le_left a b (Γ := (∅ : Set (BLFormula P)))).eval_eq_one v (by simp)
    exact h1 ▸ unitInterval.le_one'
  | a3 a b =>
    have h1 := (Provable.conj_comm a b (Γ := (∅ : Set (BLFormula P)))).eval_eq_one v (by simp)
    exact h1 ▸ unitInterval.le_one'
  | a4a a b c =>
    have h1 := (Provable.a4a a b c (Γ := (∅ : Set (BLFormula P)))).eval_eq_one v (by simp)
    exact h1 ▸ unitInterval.le_one'
  | a4b a b c =>
    have h1 := (Provable.a4b a b c (Γ := (∅ : Set (BLFormula P)))).eval_eq_one v (by simp)
    exact h1 ▸ unitInterval.le_one'
  | a6 a =>
    have h1 := (Provable.contraction a (Γ := (∅ : Set (BLFormula P)))).eval_eq_one v (by simp)
    exact h1 ▸ unitInterval.le_one'
  | a7 a b c =>
    have h1 := (Provable.a7 a b c (Γ := (∅ : Set (BLFormula P)))).eval_eq_one v (by simp)
    exact h1 ▸ unitInterval.le_one'
  | a8 a =>
    have h1 := (Provable.bot_impl a (Γ := (∅ : Set (BLFormula P)))).eval_eq_one v (by simp)
    exact h1 ▸ unitInterval.le_one'

end StandardSemanticsAndSoundness

section AlgebraicAndCountableCompleteness

open unitInterval

private def encodeBLFormula {P : Type*} [Encodable P] : BLFormula P → ℕ
  | .atom p => 4 * Encodable.encode p
  | .bot => 1
  | .conj φ ψ => 4 * Nat.pair (encodeBLFormula φ) (encodeBLFormula ψ) + 2
  | .impl φ ψ => 4 * Nat.pair (encodeBLFormula φ) (encodeBLFormula ψ) + 3

private lemma encodeBLFormula_injective {P : Type*} [Encodable P] :
    Function.Injective (encodeBLFormula (P := P)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | atom p =>
    cases ψ with
    | atom q =>
      simp only [encodeBLFormula, Nat.mul_left_cancel_iff (by decide : 0 < 4)] at h
      exact congrArg BLFormula.atom (Encodable.encode_injective h)
    | bot | conj _ _ | impl _ _ =>
      dsimp [encodeBLFormula] at h
      omega
  | bot =>
    cases ψ with
    | bot => rfl
    | atom _ | conj _ _ | impl _ _ =>
      dsimp [encodeBLFormula] at h
      omega
  | conj α₁ α₂ ih₁ ih₂ =>
    cases ψ with
    | conj β₁ β₂ =>
      dsimp [encodeBLFormula] at h
      have hp : Nat.pair (encodeBLFormula α₁) (encodeBLFormula α₂) =
          Nat.pair (encodeBLFormula β₁) (encodeBLFormula β₂) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      exact congrArg₂ BLFormula.conj (ih₁ hpair.1) (ih₂ hpair.2)
    | atom _ | bot | impl _ _ =>
      dsimp [encodeBLFormula] at h
      omega
  | impl α₁ α₂ ih₁ ih₂ =>
    cases ψ with
    | impl β₁ β₂ =>
      dsimp [encodeBLFormula] at h
      have hp : Nat.pair (encodeBLFormula α₁) (encodeBLFormula α₂) =
          Nat.pair (encodeBLFormula β₁) (encodeBLFormula β₂) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      exact congrArg₂ BLFormula.impl (ih₁ hpair.1) (ih₂ hpair.2)
    | atom _ | bot | conj _ _ =>
      dsimp [encodeBLFormula] at h
      omega

/-- Every `BLFormula P` type over a countable atom type `P` is countable. -/
theorem countable_blFormula {P : Type*} [Countable P] : Countable (BLFormula P) := by
  rcases nonempty_encodable P with ⟨_⟩
  exact encodeBLFormula_injective.countable

private lemma lindenbaum_isGodelAlgebra {P : Type*} (Γ : Set (BLFormula P)) :
    BLAlgebra.IsGodelAlgebra (LindenbaumAlgebra (Γ ∪ contractionAxioms P)) := by
  intro a
  induction a using Quotient.inductionOn with
  | _ φ =>
    change LindenbaumAlgebra.mk _ φ * LindenbaumAlgebra.mk _ φ = LindenbaumAlgebra.mk _ φ
    refine le_antisymm (BLAlgebra.mul_le_left _ _) ?_
    rw [LindenbaumAlgebra.mk_mul_mk, LindenbaumAlgebra.mk_le_mk_iff]
    exact BLProvable.ax_mem (Or.inr ⟨φ, rfl⟩)

private lemma exists_orderEmbedding_of_total_heyting {Q : Type*} [_root_.HeytingAlgebra Q]
    [Countable Q] (htotal : ∀ a b : Q, a ≤ b ∨ b ≤ a) (hnt : (⊥ : Q) ≠ ⊤) :
    ∃ emb : Q → unitInterval,
      emb ⊥ = 0 ∧ emb ⊤ = 1 ∧ StrictMono emb ∧
        (∀ a b : Q, emb (a ⊓ b) = min (emb a) (emb b)) ∧
        (∀ a b : Q, emb (a ⇨ b) = godelImplication (emb a) (emb b)) := by
  let S := {q : Q // q ≠ ⊥ ∧ q ≠ ⊤}
  let instLO : LinearOrder S :=
    { le := fun x y ↦ x.1 ≤ y.1
      lt := fun x y ↦ x.1 < y.1
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
      le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₁ h₂)
      le_total := fun x y ↦ htotal x.1 y.1
      toDecidableLE := Classical.decRel _
      lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge }
  let instDense : DenselyOrdered (Set.Ioo (0 : ℝ) 1) :=
    ⟨fun a b hab ↦ let ⟨c, hac, hcb⟩ := exists_between (Subtype.coe_lt_coe.mpr hab)
      ⟨⟨c, a.2.1.trans hac, hcb.trans b.2.2⟩, hac, hcb⟩⟩
  let instNontriv : Nontrivial (Set.Ioo (0 : ℝ) 1) :=
    ⟨⟨⟨1 / 4, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩, by
      intro h; have := congrArg Subtype.val h; norm_num at this⟩⟩
  obtain ⟨e₀⟩ := @Order.embedding_from_countable_to_dense S (Set.Ioo (0 : ℝ) 1)
    instLO _ inferInstance instDense instNontriv
  classical
  let emb : Q → unitInterval := fun q ↦
    if hbot : q = ⊥ then 0
    else if htop : q = ⊤ then 1
    else ⟨(e₀ ⟨q, hbot, htop⟩ : ℝ),
      le_of_lt (e₀ ⟨q, hbot, htop⟩).2.1,
      le_of_lt (e₀ ⟨q, hbot, htop⟩).2.2⟩
  have hemb_bot : emb ⊥ = 0 := by
    dsimp only [emb]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
  have hemb_top : emb ⊤ = 1 := by
    dsimp only [emb]
    rw [dite_eq_right_of_eq_false (eq_false hnt.symm), dite_eq_left_of_eq_true (eq_true rfl)]
  have hstrict : StrictMono emb := by
    intro a b hab
    by_cases ha_bot : a = ⊥
    · subst ha_bot
      rw [hemb_bot]
      by_cases hb_top : b = ⊤
      · subst hb_top; rw [hemb_top]; exact zero_lt_one
      · have hb_bot : b ≠ ⊥ := hab.ne'
        dsimp only [emb]
        rw [dite_eq_right_of_eq_false (eq_false hb_bot),
          dite_eq_right_of_eq_false (eq_false hb_top)]
        exact Subtype.mk_lt_mk.mpr (e₀ ⟨b, hb_bot, hb_top⟩).2.1
    · by_cases hb_top : b = ⊤
      · subst hb_top
        rw [hemb_top]
        have ha_top : a ≠ ⊤ := hab.ne
        dsimp only [emb]
        rw [dite_eq_right_of_eq_false (eq_false ha_bot),
          dite_eq_right_of_eq_false (eq_false ha_top)]
        exact Subtype.mk_lt_mk.mpr (e₀ ⟨a, ha_bot, ha_top⟩).2.2
      · have ha_top : a ≠ ⊤ := fun h ↦ absurd (h ▸ hab) not_top_lt
        have hb_bot : b ≠ ⊥ := fun h ↦ absurd (h ▸ hab) not_lt_bot
        dsimp only [emb]
        rw [dite_eq_right_of_eq_false (eq_false ha_bot),
          dite_eq_right_of_eq_false (eq_false ha_top)]
        rw [dite_eq_right_of_eq_false (eq_false hb_bot),
          dite_eq_right_of_eq_false (eq_false hb_top)]
        exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (e₀.strictMono hab))
  have hmono : Monotone emb := hstrict.monotone
  refine ⟨emb, hemb_bot, hemb_top, hstrict, ?_, ?_⟩
  · intro a b
    rcases htotal a b with hab | hba
    · rw [inf_eq_left.mpr hab, min_eq_left (hmono hab)]
    · rw [inf_eq_right.mpr hba, min_eq_right (hmono hba)]
  · intro a b
    rw [godelImplication_apply]
    rcases htotal a b with hab | hba
    · have h1 : a ⇨ b = ⊤ := top_le_iff.mp (le_himp_iff.mpr (inf_le_right.trans hab))
      have h2 : emb a ≤ emb b := hmono hab
      rw [h1, hemb_top]
      exact (ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn).symm
    · by_cases heq : a = b
      · subst heq
        simp [hemb_top]
      · have hlt : b < a := lt_of_le_of_ne hba (Ne.symm heq)
        have hnot : ¬ (emb a ≤ emb b) := not_le_of_gt (hstrict hlt)
        have himp_le : a ⇨ b ≤ b := by
          rcases htotal (a ⇨ b) a with hle | ha_le
          · exact (inf_eq_left.mpr hle).symm ▸ (himp_inf_le : (a ⇨ b) ⊓ a ≤ b)
          · exact False.elim (hlt.not_ge ((inf_eq_right.mpr ha_le).symm ▸
              (himp_inf_le : (a ⇨ b) ⊓ a ≤ b)))
        have himp_eq : a ⇨ b = b := le_antisymm himp_le (le_himp_iff.mpr inf_le_left)
        rw [himp_eq]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm

private lemma exists_prime_filter_disjoint_heyting {L : Type*} [_root_.HeytingAlgebra L]
    (J : Set L) (hJ_sup : ∀ {x y : L}, x ∈ J → y ∈ J → x ⊔ y ∈ J) (hJ_top : (⊤ : L) ∉ J) :
    ∃ F : Order.PFilter L, Disjoint (F : Set L) J ∧
      ∀ a b : L, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F := by
  have hbot_disj : Disjoint ((⊥ : Order.PFilter L) : Set L) J := by
    rw [Set.disjoint_left]
    intro x hx hxJ
    rw [SetLike.mem_coe, Order.PFilter.mem_bot] at hx
    exact hJ_top (hx ▸ hxJ)
  obtain ⟨F, _, hFmax⟩ := zorn_le_nonempty₀
    {G : Order.PFilter L | Disjoint (G : Set L) J}
    (fun c hc hchain G₀ hG₀ ↦ by
      have hne : c.Nonempty := ⟨G₀, hG₀⟩
      refine ⟨Order.PFilter.chainUnion hchain hne, ?_, fun G hG x hx ↦ ?_⟩
      · change Disjoint _ _
        rw [Set.disjoint_left]
        intro x hx hxJ
        obtain ⟨G, hG, hxG⟩ := (Order.PFilter.mem_chainUnion hchain hne).mp hx
        exact (Set.disjoint_left.mp (hc hG) hxG) hxJ
      · exact (Order.PFilter.mem_chainUnion hchain hne).mpr ⟨G, hG, hx⟩)
    ⊥ hbot_disj
  refine ⟨F, hFmax.prop, fun a b hab ↦ ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨haF, hbF⟩ := hno
  have hnot_disj : ∀ c : L, c ∉ F →
      ¬ Disjoint ((F ⊔ Order.PFilter.principal c : Order.PFilter L) : Set L) J := by
    intro c hc hdisj
    have hle := hFmax.le_of_ge hdisj le_sup_left
    exact hc (hle ((le_sup_right : Order.PFilter.principal c ≤ F ⊔ Order.PFilter.principal c)
      (Order.PFilter.mem_principal.mpr le_rfl)))
  obtain ⟨x₁, hx₁F, hx₁J⟩ := Set.not_disjoint_iff.mp (hnot_disj a haF)
  obtain ⟨x₂, hx₂F, hx₂J⟩ := Set.not_disjoint_iff.mp (hnot_disj b hbF)
  rw [SetLike.mem_coe, Order.PFilter.mem_sup_principal] at hx₁F hx₂F
  let x := x₁ ⊔ x₂
  have hxJ : x ∈ J := hJ_sup hx₁J hx₂J
  have hax : a ⇨ x ∈ F :=
    F.mem_of_le (le_himp_iff.mpr (himp_inf_le.trans le_sup_left)) hx₁F
  have hbx : b ⇨ x ∈ F :=
    F.mem_of_le (le_himp_iff.mpr (himp_inf_le.trans le_sup_right)) hx₂F
  have habx : (a ⊔ b) ⇨ x ∈ F := by
    rw [sup_himp_distrib]
    exact F.inf_mem hax hbx
  exact Set.disjoint_left.mp hFmax.prop (F.mp_mem hab habx) hxJ

/-- Strong countable completeness of propositional Gödel logic over `[0, 1]`
(Caicedo–Rodriguez Proposition 3.1(ii)): if `P` is countable and `Γ` does not prove any
finite disjunction `φ i₁ ∨ … ∨ φ iₙ`, then there exists a `[0, 1]`-valuation satisfying `Γ` at `1`
and making every `φ i` strictly less than `1`. -/
theorem exists_eval_eq_one_and_lt_one_of_countable {P ι : Type*} [Countable P]
    (Γ : Set (BLFormula P)) (φ : ι → BLFormula P)
    (hnd : ∀ s : Finset ι, ¬ Provable Γ (disjList (s.toList.map φ))) :
    ∃ v : P → unitInterval, (∀ θ ∈ Γ, eval v θ = 1) ∧ ∀ i : ι, eval v (φ i) < 1 := by
  classical
  let L := LindenbaumAlgebra (Γ ∪ contractionAxioms P)
  let hG : BLAlgebra.IsGodelAlgebra L := lindenbaum_isGodelAlgebra Γ
  let instHA : _root_.HeytingAlgebra L := hG.toHeytingAlgebra
  let mk : BLFormula P → L := LindenbaumAlgebra.mk (Γ ∪ contractionAxioms P)
  let J : Set L := {x : L | ∃ s : Finset ι, x ≤ s.sup fun i ↦ mk (φ i)}
  have hJ_bot : (⊥ : L) ∈ J := ⟨∅, by simp⟩
  have hJ_sup : ∀ {x y : L}, x ∈ J → y ∈ J → x ⊔ y ∈ J := by
    rintro x y ⟨s₁, hx⟩ ⟨s₂, hy⟩
    refine ⟨s₁ ∪ s₂, sup_le (hx.trans ?_) (hy.trans ?_)⟩
    · exact Finset.sup_mono Finset.subset_union_left
    · exact Finset.sup_mono Finset.subset_union_right
  have hJ_top : (⊤ : L) ∉ J := by
    rintro ⟨s, hs⟩
    have hsup_le : (s.sup fun i ↦ mk (φ i)) ≤ mk (disjList (s.toList.map φ)) := by
      refine Finset.sup_le fun i hi ↦ ?_
      rw [LindenbaumAlgebra.mk_le_mk_iff]
      exact Provable.mem_le_disjList (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
    have htop_le : (1 : L) ≤ mk (disjList (s.toList.map φ)) :=
      LindenbaumAlgebra.top_eq_one ▸ hs.trans hsup_le
    have heq1 : mk (disjList (s.toList.map φ)) = 1 :=
      le_antisymm (BLAlgebra.le_one _) htop_le
    exact hnd s ((LindenbaumAlgebra.mk_eq_one_iff).mp heq1)
  obtain ⟨F, hFdisj, hFprime⟩ :=
    @exists_prime_filter_disjoint_heyting L instHA J (fun hx hy ↦ hJ_sup hx hy) hJ_top
  let Q := @Order.PFilter.HeytingQuotient L instHA F
  have htotal : ∀ q₁ q₂ : Q, q₁ ≤ q₂ ∨ q₂ ≤ q₁ := by
    intro q₁ q₂
    induction q₁ using Order.PFilter.heytingMk_ind with
    | h a =>
      induction q₂ using Order.PFilter.heytingMk_ind with
      | h b =>
        rw [@Order.PFilter.heytingMk_le_heytingMk L instHA,
          @Order.PFilter.heytingMk_le_heytingMk L instHA]
        exact hFprime (a ⇨ b) (b ⇨ a)
          ((hG.himp_sup_himp_toHeytingAlgebra a b).symm ▸ F.top_mem)
  have hnt : (⊥ : Q) ≠ ⊤ := by
    intro hEq
    have hbotF : (⊥ : L) ∈ F :=
      Order.PFilter.heytingMk_eq_top.mp ((BotHomClass.map_bot F.heytingMk).trans hEq)
    exact Set.disjoint_left.mp hFdisj hbotF hJ_bot
  have hcntP : Countable (BLFormula P) := countable_blFormula
  have hcntL : Countable L :=
    (LindenbaumAlgebra.surjective_mk (Γ ∪ contractionAxioms P)).countable
  have hcntQ : Countable Q := F.heytingMk_surjective.countable
  obtain ⟨emb, hemb_bot, hemb_top, hstrict, hemb_inf, hemb_himp⟩ :=
    exists_orderEmbedding_of_total_heyting htotal hnt
  let v : P → unitInterval := fun p ↦ emb (F.heytingMk (mk (.atom p)))
  have heval : ∀ ψ : BLFormula P, eval v ψ = emb (F.heytingMk (mk ψ)) := by
    intro ψ
    induction ψ with
    | atom p => rfl
    | bot => rw [eval_bot, ← hemb_bot]; congr 1
    | conj α β ih₁ ih₂ =>
      rw [eval_conj, ih₁, ih₂, ← hemb_inf, ← map_inf,
        ← BLAlgebra.isGodelAlgebra_iff_mul_eq_inf.mp hG, LindenbaumAlgebra.mk_mul_mk]
    | impl α β ih₁ ih₂ => rw [eval_impl, ih₁, ih₂, ← hemb_himp, ← map_himp]; congr 2
  refine ⟨v, fun θ hθ ↦ ?_, fun i ↦ ?_⟩
  · have h1 : mk θ = 1 := LindenbaumAlgebra.mk_eq_one_iff.mpr (Provable.ax_mem hθ)
    rw [heval θ, h1, ← LindenbaumAlgebra.top_eq_one, TopHomClass.map_top, hemb_top]
  · have hiJ : mk (φ i) ∈ J := ⟨{i}, by simp⟩
    have hiF : mk (φ i) ∉ F := fun hmem ↦ Set.disjoint_left.mp hFdisj hmem hiJ
    have hlt_top : F.heytingMk (mk (φ i)) < ⊤ :=
      lt_top_iff_ne_top.mpr (mt Order.PFilter.heytingMk_eq_top.mp hiF)
    rw [heval (φ i), ← hemb_top]
    exact hstrict hlt_top

/-- Strong countable completeness of propositional Gödel logic over `[0, 1]` without any
countability assumption on the full variable type `P`, provided the theory `Γ` and family `ι` are
countable. -/
theorem exists_eval_eq_one_and_lt_one {P ι : Type*} [Countable ι]
    (Γ : Set (BLFormula P)) (hΓ : Γ.Countable) (φ : ι → BLFormula P)
    (hnd : ∀ s : Finset ι, ¬ Provable Γ (disjList (s.toList.map φ))) :
    ∃ v : P → unitInterval, (∀ θ ∈ Γ, eval v θ = 1) ∧ ∀ i : ι, eval v (φ i) < 1 := by
  classical
  let S : Set P :=
    (⋃ ψ ∈ Γ, (atoms ψ : Set P)) ∪ (⋃ i : ι, (atoms (φ i) : Set P))
  have hS : S.Countable := by
    refine Set.Countable.union ?_ ?_
    · exact hΓ.biUnion fun ψ _ ↦ Finset.countable_toSet _
    · exact Set.countable_iUnion fun i ↦ Finset.countable_toSet _
  let sub : P → BLFormula S := fun p ↦ if h : p ∈ S then .atom ⟨p, h⟩ else .bot
  have hinv : ∀ α : BLFormula P, (atoms α : Set P) ⊆ S →
      (α.bind sub).map Subtype.val = α := by
    intro α hα
    induction α with
    | atom p =>
      have hp : p ∈ S := hα (by simp)
      simp [sub, hp]
    | bot => simp
    | conj a b iha ihb =>
      simp only [BLFormula.bind_conj, BLFormula.map_conj]
      rw [iha fun p hp ↦ hα (by simp [hp]), ihb fun p hp ↦ hα (by simp [hp])]
    | impl a b iha ihb =>
      simp only [BLFormula.bind_impl, BLFormula.map_impl]
      rw [iha fun p hp ↦ hα (by simp [hp]), ihb fun p hp ↦ hα (by simp [hp])]
  have hndS : ∀ s : Finset ι,
      ¬ Provable (BLFormula.bind sub '' Γ)
          (disjList (s.toList.map fun i ↦ (φ i).bind sub)) := by
    intro s hs
    have hmap := Provable.map Subtype.val hs
    have hΓeq : BLFormula.map Subtype.val '' (BLFormula.bind sub '' Γ) = Γ := by
      ext α
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨β, hβ, rfl⟩
        rwa [hinv β (fun p hp ↦ Or.inl (Set.mem_biUnion hβ hp))]
      · intro hα
        exact ⟨α, hα, hinv α (fun p hp ↦ Or.inl (Set.mem_biUnion hα hp))⟩
    have hdisj : (disjList (s.toList.map fun i ↦ (φ i).bind sub)).map Subtype.val =
        disjList (s.toList.map φ) := by
      rw [BLFormula.map_eq_bind, bind_disjList, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← BLFormula.map_eq_bind]
      exact hinv (φ i) fun p hp ↦ Or.inr (Set.mem_iUnion.mpr ⟨i, hp⟩)
    rw [hΓeq, hdisj] at hmap
    exact hnd s hmap
  have : Countable S := hS.to_subtype
  obtain ⟨vS, hvΓ, hvφ⟩ := exists_eval_eq_one_and_lt_one_of_countable
    (BLFormula.bind sub '' Γ) (fun i ↦ (φ i).bind sub) hndS
  let v : P → unitInterval := fun p ↦ if h : p ∈ S then vS ⟨p, h⟩ else 0
  have heval_eq : ∀ α : BLFormula P, (atoms α : Set P) ⊆ S →
      eval v α = eval vS (α.bind sub) := by
    intro α hα
    rw [eval_bind]
    refine eval_eq_of_eq_on_atoms fun p hp ↦ ?_
    have hpS : p ∈ S := hα hp
    simp [v, sub, hpS]
  refine ⟨v, fun θ hθ ↦ ?_, fun i ↦ ?_⟩
  · rw [heval_eq θ fun p hp ↦ Or.inl (Set.mem_biUnion hθ hp)]
    exact hvΓ _ ⟨θ, hθ, rfl⟩
  · rw [heval_eq (φ i) fun p hp ↦ Or.inr (Set.mem_iUnion.mpr ⟨i, hp⟩)]
    exact hvφ i

/-- Weak completeness and soundness of propositional Gödel logic over `[0, 1]`:
`∅ ⊢_G φ` if and only if `eval v φ = 1` for every valuation `v : P → unitInterval`. -/
theorem provable_empty_iff_forall_eval_eq_one {P : Type*} (φ : BLFormula P) :
    Provable ∅ φ ↔ ∀ v : P → unitInterval, eval v φ = 1 := by
  constructor
  · intro h v
    exact h.eval_eq_one v (by simp)
  · intro h
    by_contra hnp
    have hnd : ∀ s : Finset Unit,
        ¬ Provable (∅ : Set (BLFormula P)) (disjList (s.toList.map fun _ ↦ φ)) := by
      intro s hs
      have himpl : Provable (∅ : Set (BLFormula P))
          (.impl (disjList (s.toList.map fun _ ↦ φ)) φ) :=
        Provable.disjList_le fun ψ hψ ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ
          exact Provable.impl_refl φ
      exact hnp (Provable.mp hs himpl)
    obtain ⟨v, _, hvφ⟩ := exists_eval_eq_one_and_lt_one (∅ : Set (BLFormula P))
      Set.countable_empty (fun _ : Unit ↦ φ) hnd
    exact (hvφ ()).ne (h v)

end AlgebraicAndCountableCompleteness

end GodelLogic

end PaperLib
