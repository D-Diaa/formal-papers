module

public import PaperLib.Logic.Modal.FirstOrderModal.Bisimulation
public import PaperLib.Logic.FirstOrder.TwoVariable.Defs
public import PaperLib.Logic.Modal.StandardTranslation
public import PaperLib.ModelTheory.Saturation.CountablyIncomplete

import Mathlib.ModelTheory.Satisfiability

/-!
# Standard Translations, Correspondence Theory, and Two-Variable Embedding for $\mathsf{FOM}^1$

This module formalizes the model-theoretic correspondence translations of the one-variable fragment
$\mathsf{FOM}^1$ of first-order modal logic over arbitrary universe-polymorphic predicate-symbol
types `P : Type u` under standard Lean axioms:

- **Two-sorted correspondence language `FirstOrderModal.fomCorrLanguage`**: a purely relational
  first-order language with unary sort predicates `isWorld` and `isDomain` and binary predicates
  `acc` and `sat p` ($p : P$), countability of symbols when `[Countable P]`, the correspondence
  theory `FirstOrderModal.fomCorrTheory`, and the $\mathsf{S5}$ universality sentence
  `FirstOrderModal.fomS5Sentence`.
- **Two-sorted structure correspondence**: `KripkeStructure.toCorrStructure`,
  `KripkeStructure.ofCorrStructure`, `S5Structure.ofCorrStructure`, and the isomorphism
  `KripkeStructure.ofCorrStructure_equiv` relating any model of `fomCorrTheory` back to its
  reconstructed `KripkeStructure`, together with the standard correspondence translation
  `Formula.corrTranslation` and realization theorems.
- **Löwenheim–Skolem validity bridge**: downward/arbitrary-universe transfer of
  $\mathsf{Q}^1\mathsf{K}$- and $\mathsf{Q}^1\mathsf{S5}$-validity from universe `Type u` to
  arbitrary Kripke and $\mathsf{S5}$-structures in any universes `w₁, w₂`
  (`Formula.ValidK.satisfies_of_kripkeStructure`, `Formula.ValidS5.satisfies_of_s5Structure`).
- **Single-sorted syntactic standard translation `^*`**: `FirstOrderModal.stdFOLanguage` and
  `Formula.standardTranslation` together with square-structure realization
  (`realize_standardTranslation_toStdStructure`,
  `KripkeStructure.realize_standardTranslation_toStdStructure`).
- **Two-variable fragment embedding `^\dag`**: `Formula.toTwoVar` into the equality- and
  substitution-free fragment `.eqSubstFree` of `TwoVariable.Formula`, square $\mathsf{S5}$--binary
  structure conversions `squareKripkeOfBin` and `binOfSquareKripke`, satisfaction equivalences, and
  the $\mathsf{Q}^1\mathsf{S5}$-validity equivalence `Formula.validS5_iff_toTwoVar_valid`.

## Main declarations

- `FirstOrderModal.fomCorrLanguage`, `FirstOrderModal.fomCorrTheory`,
  `FirstOrderModal.fomS5Sentence`: two-sorted correspondence signature and theories.
- `FirstOrderModal.KripkeStructure.toCorrStructure`,
  `FirstOrderModal.KripkeStructure.ofCorrStructure`,
  `FirstOrderModal.KripkeStructure.ofCorrStructure_equiv`,
  `FirstOrderModal.S5Structure.ofCorrStructure`: two-sorted structure correspondence.
- `FirstOrderModal.Formula.corrTranslation`,
  `FirstOrderModal.realize_corrTranslation_toCorrStructure`,
  `FirstOrderModal.realize_corrTranslation_ofCorrStructure`: two-sorted correspondence translation
  and adequacy.
- `FirstOrderModal.Formula.ValidK.satisfies_of_kripkeStructure`,
  `FirstOrderModal.Formula.ValidS5.satisfies_of_s5Structure`: Löwenheim–Skolem validity bridges.
- `FirstOrderModal.stdFOLanguage`, `FirstOrderModal.Formula.standardTranslation`,
  `FirstOrderModal.realize_standardTranslation_toStdStructure`: syntactic standard translation into
  single-sorted first-order logic and square-structure adequacy.
- `FirstOrderModal.Formula.toTwoVar`, `FirstOrderModal.squareKripkeOfBin`,
  `FirstOrderModal.binOfSquareKripke`, `FirstOrderModal.satisfies_squareKripkeOfBin_iff`,
  `FirstOrderModal.satisfies_binOfSquareKripke_iff`,
  `FirstOrderModal.Formula.validS5_iff_toTwoVar_valid`: embedding into two-variable first-order
  logic.
-/

public section

namespace FirstOrderModal

open FirstOrder

universe u v w w₁ w₂

section TwoSortedCorrespondenceLanguage

/-- Two-sorted purely relational correspondence language $\mathcal{L}_{\mathrm{corr}}(P)$ for
constant-domain $\mathsf{FOM}^1$: no function symbols, two unary sort predicates (`isWorld` and
`isDomain` encoded by `ULift.{u} Bool`), and binary predicates `acc` (`none`) and `sat p`
(`some p`) encoded by `Option P`. -/
@[expose] def fomCorrLanguage (P : Type u) : Language.{0, u} where
  Functions := fun _ ↦ PEmpty
  Relations
    | 1 => ULift.{u} Bool
    | 2 => Option P
    | _ => PEmpty.{u + 1}

/-- Definitional expansion of `FirstOrderModal.fomCorrLanguage`. -/
lemma fomCorrLanguage_def (P : Type u) :
    fomCorrLanguage P =
      { Functions := fun _ ↦ PEmpty
        Relations := fun | 1 => ULift.{u} Bool | 2 => Option P | _ => PEmpty.{u + 1} } := rfl

/-- `FirstOrderModal.fomCorrLanguage` has no function symbols of any arity. -/
@[simp, grind =]
theorem fomCorrLanguage_functions (P : Type u) (n : ℕ) :
    (fomCorrLanguage P).Functions n = PEmpty := rfl

/-- Unary relation symbols of `FirstOrderModal.fomCorrLanguage` form `ULift.{u} Bool`. -/
@[simp, grind =]
theorem fomCorrLanguage_relations_one (P : Type u) :
    (fomCorrLanguage P).Relations 1 = ULift.{u} Bool := rfl

/-- Binary relation symbols of `FirstOrderModal.fomCorrLanguage` form `Option P`. -/
@[simp, grind =]
theorem fomCorrLanguage_relations_two (P : Type u) :
    (fomCorrLanguage P).Relations 2 = Option P := rfl

/-- Unary world-sort predicate symbol $\mathrm{isWorld}$ in `(fomCorrLanguage P).Relations 1`. -/
abbrev corrIsWorldRel (P : Type u) : (fomCorrLanguage P).Relations 1 := ULift.up false

/-- Unary domain-sort predicate symbol $\mathrm{isDomain}$ in `(fomCorrLanguage P).Relations 1`. -/
abbrev corrIsDomainRel (P : Type u) : (fomCorrLanguage P).Relations 1 := ULift.up true

/-- Binary accessibility predicate symbol $\mathrm{acc}$ in `(fomCorrLanguage P).Relations 2`. -/
abbrev corrAccRel (P : Type u) : (fomCorrLanguage P).Relations 2 := none

/-- Binary satisfaction predicate symbol $\mathrm{sat}_p$ in `(fomCorrLanguage P).Relations 2` for
$p : P$. -/
abbrev corrSatRel {P : Type u} (p : P) : (fomCorrLanguage P).Relations 2 := some p

/-- `FirstOrderModal.fomCorrLanguage` is purely relational. -/
instance instIsRelationalFomCorrLanguage (P : Type u) : (fomCorrLanguage P).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- If the predicate-symbol type `P` is countable, then `(fomCorrLanguage P).Symbols` is countable.
-/
instance instCountableFomCorrSymbols (P : Type u) [Countable P] :
    Countable (fomCorrLanguage P).Symbols := by
  have hf : ∀ l : ℕ, Countable ((fomCorrLanguage P).Functions l) := fun _ ↦
    inferInstanceAs (Countable PEmpty)
  have hr : ∀ l : ℕ, Countable ((fomCorrLanguage P).Relations l) := fun l ↦
    match l with
    | 0 => inferInstanceAs (Countable PEmpty.{u + 1})
    | 1 => inferInstanceAs (Countable (ULift.{u} Bool))
    | 2 => inferInstanceAs (Countable (Option P))
    | _ + 3 => inferInstanceAs (Countable PEmpty.{u + 1})
  exact inferInstanceAs (Countable ((Σ l, (fomCorrLanguage P).Functions l) ⊕
    (Σ l, (fomCorrLanguage P).Relations l)))

/-- Countability of `(fomCorrLanguage P).Symbols` whenever `P` is countable. -/
theorem countable_fomCorrSymbols (P : Type u) [Countable P] :
    Countable (fomCorrLanguage P).Symbols := inferInstance

/-- Unary atomic formula asserting that variable `x` satisfies `isWorld`. -/
def corrIsWorldFormula (P : Type u) {α : Type v} (x : α) : (fomCorrLanguage P).Formula α :=
  (corrIsWorldRel P).formula₁ (.var x)

/-- Definitional expansion of `FirstOrderModal.corrIsWorldFormula`. -/
lemma corrIsWorldFormula_def (P : Type u) {α : Type v} (x : α) :
    corrIsWorldFormula P x = (corrIsWorldRel P).formula₁ (.var x) := by rfl

/-- Realization of `FirstOrderModal.corrIsWorldFormula`. -/
@[simp, grind =]
theorem realize_corrIsWorldFormula {P : Type u} {A : Type w} [(fomCorrLanguage P).Structure A]
    {α : Type v} (x : α) (v : α → A) :
    (corrIsWorldFormula P x).Realize v ↔
      Language.Structure.RelMap (corrIsWorldRel P) ![v x] := by
  simp only [corrIsWorldFormula_def, Language.Formula.realize_rel₁, Language.Term.realize_var]

/-- Unary atomic formula asserting that variable `x` satisfies `isDomain`. -/
def corrIsDomainFormula (P : Type u) {α : Type v} (x : α) : (fomCorrLanguage P).Formula α :=
  (corrIsDomainRel P).formula₁ (.var x)

/-- Definitional expansion of `FirstOrderModal.corrIsDomainFormula`. -/
lemma corrIsDomainFormula_def (P : Type u) {α : Type v} (x : α) :
    corrIsDomainFormula P x = (corrIsDomainRel P).formula₁ (.var x) := by rfl

/-- Realization of `FirstOrderModal.corrIsDomainFormula`. -/
@[simp, grind =]
theorem realize_corrIsDomainFormula {P : Type u} {A : Type w} [(fomCorrLanguage P).Structure A]
    {α : Type v} (x : α) (v : α → A) :
    (corrIsDomainFormula P x).Realize v ↔
      Language.Structure.RelMap (corrIsDomainRel P) ![v x] := by
  simp only [corrIsDomainFormula_def, Language.Formula.realize_rel₁, Language.Term.realize_var]

/-- Binary atomic formula asserting accessibility `acc(x, y)`. -/
def corrAccFormula (P : Type u) {α : Type v} (x y : α) : (fomCorrLanguage P).Formula α :=
  (corrAccRel P).formula₂ (.var x) (.var y)

/-- Definitional expansion of `FirstOrderModal.corrAccFormula`. -/
lemma corrAccFormula_def (P : Type u) {α : Type v} (x y : α) :
    corrAccFormula P x y = (corrAccRel P).formula₂ (.var x) (.var y) := by rfl

/-- Realization of `FirstOrderModal.corrAccFormula`. -/
@[simp, grind =]
theorem realize_corrAccFormula {P : Type u} {A : Type w} [(fomCorrLanguage P).Structure A]
    {α : Type v} (x y : α) (v : α → A) :
    (corrAccFormula P x y).Realize v ↔
      Language.Structure.RelMap (corrAccRel P) ![v x, v y] := by
  simp only [corrAccFormula_def, Language.Formula.realize_rel₂, Language.Term.realize_var]

/-- Binary atomic formula asserting satisfaction `sat_p(x, y)`. -/
def corrSatFormula {P : Type u} {α : Type v} (p : P) (x y : α) : (fomCorrLanguage P).Formula α :=
  (corrSatRel p).formula₂ (.var x) (.var y)

/-- Definitional expansion of `FirstOrderModal.corrSatFormula`. -/
lemma corrSatFormula_def {P : Type u} {α : Type v} (p : P) (x y : α) :
    corrSatFormula p x y = (corrSatRel p).formula₂ (.var x) (.var y) := by rfl

/-- Realization of `FirstOrderModal.corrSatFormula`. -/
@[simp, grind =]
theorem realize_corrSatFormula {P : Type u} {A : Type w} [(fomCorrLanguage P).Structure A]
    {α : Type v} (p : P) (x y : α) (v : α → A) :
    (corrSatFormula p x y).Realize v ↔
      Language.Structure.RelMap (corrSatRel p) ![v x, v y] := by
  simp only [corrSatFormula_def, Language.Formula.realize_rel₂, Language.Term.realize_var]

/-- Two-sorted correspondence theory axiomatizing a partition into nonempty world and domain sorts
with well-sorted accessibility `acc ⊆ isWorld × isWorld` and predicate interpretations
`sat_p ⊆ isWorld × isDomain`. -/
def fomCorrTheory (P : Type u) : (fomCorrLanguage P).Theory :=
  {(Language.toBoundedFormula1
      ((corrIsWorldFormula P (Sum.inr () : Empty ⊕ Unit)).iff
        (∼(corrIsDomainFormula P (Sum.inr ()))))).all,
    (Language.toBoundedFormula1 (corrIsWorldFormula P (Sum.inr () : Empty ⊕ Unit))).ex,
    (Language.toBoundedFormula1 (corrIsDomainFormula P (Sum.inr () : Empty ⊕ Unit))).ex,
    (Language.toBoundedFormula1
      (Language.toBoundedFormula1
        ((corrAccFormula P (Sum.inl (Sum.inr () : Empty ⊕ Unit)) (Sum.inr ())).imp
          (corrIsWorldFormula P (Sum.inl (Sum.inr ())) ⊓
            corrIsWorldFormula P (Sum.inr ())))).all).all} ∪
    Set.range fun p : P ↦
      (Language.toBoundedFormula1
        (Language.toBoundedFormula1
          ((corrSatFormula p (Sum.inl (Sum.inr () : Empty ⊕ Unit)) (Sum.inr ())).imp
            (corrIsWorldFormula P (Sum.inl (Sum.inr ())) ⊓
              corrIsDomainFormula P (Sum.inr ())))).all).all

/-- Definitional expansion of `FirstOrderModal.fomCorrTheory`. -/
lemma fomCorrTheory_def (P : Type u) :
    fomCorrTheory P =
      {(Language.toBoundedFormula1
          ((corrIsWorldFormula P (Sum.inr () : Empty ⊕ Unit)).iff
            (∼(corrIsDomainFormula P (Sum.inr ()))))).all,
        (Language.toBoundedFormula1 (corrIsWorldFormula P (Sum.inr () : Empty ⊕ Unit))).ex,
        (Language.toBoundedFormula1 (corrIsDomainFormula P (Sum.inr () : Empty ⊕ Unit))).ex,
        (Language.toBoundedFormula1
          (Language.toBoundedFormula1
            ((corrAccFormula P (Sum.inl (Sum.inr () : Empty ⊕ Unit)) (Sum.inr ())).imp
              (corrIsWorldFormula P (Sum.inl (Sum.inr ())) ⊓
                corrIsWorldFormula P (Sum.inr ())))).all).all} ∪
        Set.range fun p : P ↦
          (Language.toBoundedFormula1
            (Language.toBoundedFormula1
              ((corrSatFormula p (Sum.inl (Sum.inr () : Empty ⊕ Unit)) (Sum.inr ())).imp
                (corrIsWorldFormula P (Sum.inl (Sum.inr ())) ⊓
                  corrIsDomainFormula P (Sum.inr ())))).all).all := by rfl

/-- Explicit semantic characterization of `A ⊨ fomCorrTheory P`. -/
theorem models_fomCorrTheory_iff {P : Type u} (A : Type w) [(fomCorrLanguage P).Structure A] :
    A ⊨ fomCorrTheory P ↔
      (∀ x : A, Language.Structure.RelMap (corrIsWorldRel P) ![x] ↔
        ¬ Language.Structure.RelMap (corrIsDomainRel P) ![x]) ∧
      (∃ x : A, Language.Structure.RelMap (corrIsWorldRel P) ![x]) ∧
      (∃ y : A, Language.Structure.RelMap (corrIsDomainRel P) ![y]) ∧
      (∀ x y : A, Language.Structure.RelMap (corrAccRel P) ![x, y] →
        Language.Structure.RelMap (corrIsWorldRel P) ![x] ∧
        Language.Structure.RelMap (corrIsWorldRel P) ![y]) ∧
      (∀ (p : P) (x y : A), Language.Structure.RelMap (corrSatRel p) ![x, y] →
        Language.Structure.RelMap (corrIsWorldRel P) ![x] ∧
        Language.Structure.RelMap (corrIsDomainRel P) ![y]) := by
  rw [fomCorrTheory_def, Language.Theory.model_iff]
  constructor
  · intro h
    have h1 := h _ (Or.inl (Set.mem_insert _ _))
    have h2 := h _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have h3 := h _ (Or.inl (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    have h4 := h _ (Or.inl (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    have h5 (p : P) := h _ (Or.inr ⟨p, rfl⟩)
    simp only [Language.Sentence.Realize,
      PaperLib.FirstOrder.Language.realize_all_toBoundedFormula1,
      Language.realize_ex_toBoundedFormula1, Language.Formula.realize_iff,
      Language.Formula.realize_not, Language.Formula.realize_imp, Language.Formula.realize_inf,
      realize_corrIsWorldFormula, realize_corrIsDomainFormula, realize_corrAccFormula,
      realize_corrSatFormula, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ σ hσ
    rcases hσ with (rfl | rfl | rfl | rfl) | ⟨p, rfl⟩ <;>
      simp only [Language.Sentence.Realize,
        PaperLib.FirstOrder.Language.realize_all_toBoundedFormula1,
        Language.realize_ex_toBoundedFormula1, Language.Formula.realize_iff,
        Language.Formula.realize_not, Language.Formula.realize_imp, Language.Formula.realize_inf,
        realize_corrIsWorldFormula, realize_corrIsDomainFormula, realize_corrAccFormula,
        realize_corrSatFormula, Sum.elim_inl, Sum.elim_inr]
    exacts [h1, h2, h3, h4, h5 p]

/-- First-order sentence expressing universal $\mathsf{S5}$ world accessibility:
$\forall x\, \forall y\, (\mathrm{isWorld}(x) \to \mathrm{isWorld}(y) \to \mathrm{acc}(x, y))$. -/
def fomS5Sentence (P : Type u) : (fomCorrLanguage P).Sentence :=
  (Language.toBoundedFormula1
    (Language.toBoundedFormula1
      ((corrIsWorldFormula P (Sum.inl (Sum.inr () : Empty ⊕ Unit))).imp
        ((corrIsWorldFormula P (Sum.inr ())).imp
          (corrAccFormula P (Sum.inl (Sum.inr ())) (Sum.inr ()))))).all).all

/-- Definitional expansion of `FirstOrderModal.fomS5Sentence`. -/
lemma fomS5Sentence_def (P : Type u) :
    fomS5Sentence P =
      (Language.toBoundedFormula1
        (Language.toBoundedFormula1
          ((corrIsWorldFormula P (Sum.inl (Sum.inr () : Empty ⊕ Unit))).imp
            ((corrIsWorldFormula P (Sum.inr ())).imp
              (corrAccFormula P (Sum.inl (Sum.inr ())) (Sum.inr ()))))).all).all := by rfl

/-- Explicit semantic characterization of `A ⊨ fomS5Sentence P`. -/
@[simp]
theorem models_fomS5Sentence_iff {P : Type u} (A : Type w) [(fomCorrLanguage P).Structure A] :
    A ⊨ fomS5Sentence P ↔
      ∀ x y : A, Language.Structure.RelMap (corrIsWorldRel P) ![x] →
        Language.Structure.RelMap (corrIsWorldRel P) ![y] →
        Language.Structure.RelMap (corrAccRel P) ![x, y] := by
  simp only [Language.Sentence.Realize, fomS5Sentence_def,
    PaperLib.FirstOrder.Language.realize_all_toBoundedFormula1, Language.Formula.realize_imp,
    realize_corrIsWorldFormula, realize_corrAccFormula, Sum.elim_inl, Sum.elim_inr]

end TwoSortedCorrespondenceLanguage

section StructureCorrespondence

/-- Canonical two-sorted `(fomCorrLanguage P)`-structure on `M.W ⊕ M.D` associated to a
constant-domain Kripke structure `M`. -/
@[instance_reducible]
def KripkeStructure.toCorrStructure {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) :
    (fomCorrLanguage P).Structure (M.W ⊕ M.D) where
  funMap := fun f ↦ f.elim
  RelMap := fun {n} r xs ↦ match n, r with
    | 1, ULift.up false => ∃ w : M.W, xs 0 = Sum.inl w
    | 1, ULift.up true => ∃ d : M.D, xs 0 = Sum.inr d
    | 2, none => ∃ w₁ w₂ : M.W, xs 0 = Sum.inl w₁ ∧ xs 1 = Sum.inl w₂ ∧ (w₁, w₂) ∈ M.rel
    | 2, some p => ∃ w : M.W, ∃ d : M.D,
        xs 0 = Sum.inl w ∧ xs 1 = Sum.inr d ∧ d ∈ M.interp w p
    | 0, r => r.elim
    | _ + 3, r => r.elim

/-- Definitional expansion of `KripkeStructure.toCorrStructure`. -/
lemma KripkeStructure.toCorrStructure_def {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P) :
    M.toCorrStructure =
      { funMap := fun f ↦ f.elim
        RelMap := fun {n} r xs ↦ match n, r with
          | 1, ULift.up false => ∃ w : M.W, xs 0 = Sum.inl w
          | 1, ULift.up true => ∃ d : M.D, xs 0 = Sum.inr d
          | 2, none => ∃ w₁ w₂ : M.W, xs 0 = Sum.inl w₁ ∧ xs 1 = Sum.inl w₂ ∧ (w₁, w₂) ∈ M.rel
          | 2, some p => ∃ w : M.W, ∃ d : M.D,
              xs 0 = Sum.inl w ∧ xs 1 = Sum.inr d ∧ d ∈ M.interp w p
          | 0, r => r.elim
          | _ + 3, r => r.elim } := by rfl

/-- Interpretation of `corrIsWorldRel` in `M.toCorrStructure`. -/
@[simp]
theorem KripkeStructure.toCorrStructure_relMap_isWorld {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) (xs : Fin 1 → M.W ⊕ M.D) :
    @Language.Structure.RelMap (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure
        1 (corrIsWorldRel P) xs ↔
      ∃ w : M.W, xs 0 = Sum.inl w := Iff.rfl

/-- Interpretation of `corrIsDomainRel` in `M.toCorrStructure`. -/
@[simp]
theorem KripkeStructure.toCorrStructure_relMap_isDomain {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) (xs : Fin 1 → M.W ⊕ M.D) :
    @Language.Structure.RelMap (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure
        1 (corrIsDomainRel P) xs ↔
      ∃ d : M.D, xs 0 = Sum.inr d := Iff.rfl

/-- Interpretation of `corrAccRel` in `M.toCorrStructure`. -/
@[simp]
theorem KripkeStructure.toCorrStructure_relMap_acc {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) (xs : Fin 2 → M.W ⊕ M.D) :
    @Language.Structure.RelMap (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure
        2 (corrAccRel P) xs ↔
      ∃ w₁ w₂ : M.W, xs 0 = Sum.inl w₁ ∧ xs 1 = Sum.inl w₂ ∧ (w₁, w₂) ∈ M.rel := Iff.rfl

/-- Interpretation of `corrSatRel p` in `M.toCorrStructure`. -/
@[simp]
theorem KripkeStructure.toCorrStructure_relMap_sat {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) (p : P) (xs : Fin 2 → M.W ⊕ M.D) :
    @Language.Structure.RelMap (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure
        2 (corrSatRel p) xs ↔
      ∃ w : M.W, ∃ d : M.D, xs 0 = Sum.inl w ∧ xs 1 = Sum.inr d ∧ d ∈ M.interp w p := Iff.rfl

/-- Every `KripkeStructure` correspondence structure models `fomCorrTheory P`. -/
theorem KripkeStructure.toCorrStructure_models_fomCorrTheory {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) :
    let _ := M.toCorrStructure
    (M.W ⊕ M.D) ⊨ fomCorrTheory P := by
  let _ := M.toCorrStructure
  rw [models_fomCorrTheory_iff]
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · cases x with
    | inl w => simp
    | inr d => simp
  · exact ⟨Sum.inl (Classical.arbitrary M.W), Classical.arbitrary M.W, rfl⟩
  · exact ⟨Sum.inr (Classical.arbitrary M.D), Classical.arbitrary M.D, rfl⟩
  · rintro _ _ ⟨w₁, w₂, hw₁, hw₂, _⟩
    exact ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
  · rintro p _ _ ⟨w, d, hw, hd, _⟩
    exact ⟨⟨w, hw⟩, ⟨d, hd⟩⟩

/-- Every `S5Structure` correspondence structure models `fomS5Sentence P`. -/
theorem S5Structure.toCorrStructure_models_fomS5Sentence {P : Type u}
    (M : S5Structure.{u, w₁, w₂} P) :
    let _ := M.toKripkeStructure.toCorrStructure
    (M.toKripkeStructure.W ⊕ M.toKripkeStructure.D) ⊨ fomS5Sentence P := by
  let _ := M.toKripkeStructure.toCorrStructure
  rw [models_fomS5Sentence_iff]
  rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
  exact ⟨w₁, w₂, rfl, rfl, trivial⟩

/-- Every `S5Structure` correspondence structure models
`insert (fomS5Sentence P) (fomCorrTheory P)`. -/
theorem S5Structure.toCorrStructure_models_s5 {P : Type u} (M : S5Structure.{u, w₁, w₂} P) :
    let _ := M.toKripkeStructure.toCorrStructure
    (M.toKripkeStructure.W ⊕ M.toKripkeStructure.D) ⊨
      insert (fomS5Sentence P) (fomCorrTheory P) := by
  let _ := M.toKripkeStructure.toCorrStructure
  rw [Set.insert_eq]
  exact (Language.Theory.model_singleton_iff.mpr M.toCorrStructure_models_fomS5Sentence).union
    M.toKripkeStructure.toCorrStructure_models_fomCorrTheory

/-- Reconstruct a constant-domain `KripkeStructure` from any `(fomCorrLanguage P)`-structure `A`
modeling `fomCorrTheory P`. -/
@[expose] def KripkeStructure.ofCorrStructure {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P) :
    KripkeStructure.{u, w, w} P where
  W := {x : A // Language.Structure.RelMap (corrIsWorldRel P) ![x]}
  D := {y : A // Language.Structure.RelMap (corrIsDomainRel P) ![y]}
  nonemptyW :=
    let ⟨x, hx⟩ := ((models_fomCorrTheory_iff A).mp hA).2.1
    ⟨⟨x, hx⟩⟩
  nonemptyD :=
    let ⟨y, hy⟩ := ((models_fomCorrTheory_iff A).mp hA).2.2.1
    ⟨⟨y, hy⟩⟩
  rel := {p | Language.Structure.RelMap (corrAccRel P) ![p.1.1, p.2.1]}
  interp w p := {d | Language.Structure.RelMap (corrSatRel p) ![w.1, d.1]}

/-- Definitional expansion of `KripkeStructure.ofCorrStructure`. -/
lemma KripkeStructure.ofCorrStructure_def {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P) :
    KripkeStructure.ofCorrStructure A hA =
      { W := {x : A // Language.Structure.RelMap (corrIsWorldRel P) ![x]}
        D := {y : A // Language.Structure.RelMap (corrIsDomainRel P) ![y]}
        nonemptyW :=
          let ⟨x, hx⟩ := ((models_fomCorrTheory_iff A).mp hA).2.1
          ⟨⟨x, hx⟩⟩
        nonemptyD :=
          let ⟨y, hy⟩ := ((models_fomCorrTheory_iff A).mp hA).2.2.1
          ⟨⟨y, hy⟩⟩
        rel := {p | Language.Structure.RelMap (corrAccRel P) ![p.1.1, p.2.1]}
        interp := fun w p ↦ {d | Language.Structure.RelMap (corrSatRel p) ![w.1, d.1]} } := by rfl

/-- World carrier of `KripkeStructure.ofCorrStructure`. -/
lemma KripkeStructure.ofCorrStructure_W {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P) :
    (KripkeStructure.ofCorrStructure A hA).W =
      {x : A // Language.Structure.RelMap (corrIsWorldRel P) ![x]} := by rfl

/-- Domain carrier of `KripkeStructure.ofCorrStructure`. -/
lemma KripkeStructure.ofCorrStructure_D {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P) :
    (KripkeStructure.ofCorrStructure A hA).D =
      {y : A // Language.Structure.RelMap (corrIsDomainRel P) ![y]} := by rfl

/-- Accessibility membership in `KripkeStructure.ofCorrStructure`. -/
@[simp, grind =]
theorem KripkeStructure.mem_ofCorrStructure_rel {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (w₁ w₂ : (KripkeStructure.ofCorrStructure A hA).W) :
    (w₁, w₂) ∈ (KripkeStructure.ofCorrStructure A hA).rel ↔
      Language.Structure.RelMap (corrAccRel P) ![w₁.1, w₂.1] := by rfl

/-- Interpretation membership in `KripkeStructure.ofCorrStructure`. -/
@[simp, grind =]
theorem KripkeStructure.mem_ofCorrStructure_interp {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (w : (KripkeStructure.ofCorrStructure A hA).W) (p : P)
    (d : (KripkeStructure.ofCorrStructure A hA).D) :
    d ∈ (KripkeStructure.ofCorrStructure A hA).interp w p ↔
      Language.Structure.RelMap (corrSatRel p) ![w.1, d.1] := by rfl

/-- Reconstruct an `S5Structure` from any `(fomCorrLanguage P)`-structure `A` modeling both
`fomCorrTheory P` and `fomS5Sentence P`. -/
@[expose] def S5Structure.ofCorrStructure {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (_hs5 : A ⊨ fomS5Sentence P) :
    S5Structure.{u, w, w} P where
  W := {x : A // Language.Structure.RelMap (corrIsWorldRel P) ![x]}
  D := {y : A // Language.Structure.RelMap (corrIsDomainRel P) ![y]}
  nonemptyW :=
    let ⟨x, hx⟩ := ((models_fomCorrTheory_iff A).mp hA).2.1
    ⟨⟨x, hx⟩⟩
  nonemptyD :=
    let ⟨y, hy⟩ := ((models_fomCorrTheory_iff A).mp hA).2.2.1
    ⟨⟨y, hy⟩⟩
  interp w p := {d | Language.Structure.RelMap (corrSatRel p) ![w.1, d.1]}

/-- Definitional expansion of `S5Structure.ofCorrStructure`. -/
lemma S5Structure.ofCorrStructure_def {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (hs5 : A ⊨ fomS5Sentence P) :
    S5Structure.ofCorrStructure A hA hs5 =
      { W := {x : A // Language.Structure.RelMap (corrIsWorldRel P) ![x]}
        D := {y : A // Language.Structure.RelMap (corrIsDomainRel P) ![y]}
        nonemptyW :=
          let ⟨x, hx⟩ := ((models_fomCorrTheory_iff A).mp hA).2.1
          ⟨⟨x, hx⟩⟩
        nonemptyD :=
          let ⟨y, hy⟩ := ((models_fomCorrTheory_iff A).mp hA).2.2.1
          ⟨⟨y, hy⟩⟩
        interp := fun w p ↦ {d | Language.Structure.RelMap (corrSatRel p) ![w.1, d.1]} } := by rfl

/-- Interpretation membership in `S5Structure.ofCorrStructure`. -/
@[simp, grind =]
theorem S5Structure.mem_ofCorrStructure_interp {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (hs5 : A ⊨ fomS5Sentence P)
    (w : (S5Structure.ofCorrStructure A hA hs5).W) (p : P)
    (d : (S5Structure.ofCorrStructure A hA hs5).D) :
    d ∈ (S5Structure.ofCorrStructure A hA hs5).interp w p ↔
      Language.Structure.RelMap (corrSatRel p) ![w.1, d.1] := by rfl

/-- Viewing `S5Structure.ofCorrStructure A hA hs5` as a Kripke structure equals
`KripkeStructure.ofCorrStructure A hA`. -/
theorem S5Structure.toKripkeStructure_ofCorrStructure {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (hs5 : A ⊨ fomS5Sentence P) :
    (S5Structure.ofCorrStructure A hA hs5).toKripkeStructure =
      KripkeStructure.ofCorrStructure A hA := by
  have hrel : (Set.univ : SetRel
      {x : A // Language.Structure.RelMap (corrIsWorldRel P) ![x]}
      {x : A // Language.Structure.RelMap (corrIsWorldRel P) ![x]}) =
      {p | Language.Structure.RelMap (corrAccRel P) ![p.1.1, p.2.1]} := by
    ext ⟨w₁, w₂⟩
    simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    exact (models_fomS5Sentence_iff A).mp hs5 w₁.1 w₂.1 w₁.2 w₂.2
  rw [S5Structure.toKripkeStructure_def, KripkeStructure.ofCorrStructure_def]
  congr 1

/-- Satisfaction in `S5Structure.ofCorrStructure A hA hs5` coincides with satisfaction in
`KripkeStructure.ofCorrStructure A hA`. -/
theorem S5Structure.satisfies_ofCorrStructure_iff {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P) (hs5 : A ⊨ fomS5Sentence P)
    (w : (KripkeStructure.ofCorrStructure A hA).W)
    (d : (KripkeStructure.ofCorrStructure A hA).D) (φ : Formula P) :
    (S5Structure.ofCorrStructure A hA hs5).Satisfies w d φ ↔
      (KripkeStructure.ofCorrStructure A hA).Satisfies w d φ := by
  induction φ generalizing w d with
  | atom _ => rfl
  | top => rfl
  | neg ψ ih => exact not_congr (ih w d)
  | and ψ χ ih₁ ih₂ => exact and_congr (ih₁ w d) (ih₂ w d)
  | ex ψ ih =>
    change (∃ d' : (KripkeStructure.ofCorrStructure A hA).D,
      (S5Structure.ofCorrStructure A hA hs5).Satisfies w d' ψ) ↔
      (∃ d' : (KripkeStructure.ofCorrStructure A hA).D,
        (KripkeStructure.ofCorrStructure A hA).Satisfies w d' ψ)
    exact exists_congr fun d' ↦ ih w d'
  | dia ψ ih =>
    change (∃ w₁ : (KripkeStructure.ofCorrStructure A hA).W,
      (w, w₁) ∈ (Set.univ : SetRel _ _) ∧
      (S5Structure.ofCorrStructure A hA hs5).Satisfies w₁ d ψ) ↔
      (∃ w₁ : (KripkeStructure.ofCorrStructure A hA).W,
        (w, w₁) ∈ (KripkeStructure.ofCorrStructure A hA).rel ∧
        (KripkeStructure.ofCorrStructure A hA).Satisfies w₁ d ψ)
    exact exists_congr fun w₁ ↦
      ⟨fun ⟨_, hψ⟩ ↦ ⟨(KripkeStructure.mem_ofCorrStructure_rel A hA w w₁).mpr
          ((models_fomS5Sentence_iff A).mp hs5 w.1 w₁.1 w.2 w₁.2), (ih w₁ d).mp hψ⟩,
        fun ⟨_, hψ⟩ ↦ ⟨Set.mem_univ _, (ih w₁ d).mpr hψ⟩⟩

/-- Canonical `(fomCorrLanguage P)`-isomorphism between
`(KripkeStructure.ofCorrStructure A hA).W ⊕ (KripkeStructure.ofCorrStructure A hA).D`
(equipped with `toCorrStructure`) and the correspondence structure `A`. -/
noncomputable def KripkeStructure.ofCorrStructureEquiv {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P) :
    let _ := (KripkeStructure.ofCorrStructure A hA).toCorrStructure
    ((KripkeStructure.ofCorrStructure A hA).W ⊕ (KripkeStructure.ofCorrStructure A hA).D)
      ≃[fomCorrLanguage P] A := by
  classical
  let _ := (KripkeStructure.ofCorrStructure A hA).toCorrStructure
  have hmod := (models_fomCorrTheory_iff A).mp hA
  have hvec1 : ∀ xs : Fin 1 →
      (KripkeStructure.ofCorrStructure A hA).W ⊕ (KripkeStructure.ofCorrStructure A hA).D,
      Sum.elim Subtype.val Subtype.val ∘ xs = ![Sum.elim Subtype.val Subtype.val (xs 0)] := by
    intro xs; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  have hvec2 : ∀ xs : Fin 2 →
      (KripkeStructure.ofCorrStructure A hA).W ⊕ (KripkeStructure.ofCorrStructure A hA).D,
      Sum.elim Subtype.val Subtype.val ∘ xs =
        ![Sum.elim Subtype.val Subtype.val (xs 0), Sum.elim Subtype.val Subtype.val (xs 1)] := by
    intro xs; ext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  refine
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun a ↦
        if ha : Language.Structure.RelMap (corrIsWorldRel P) ![a] then
          Sum.inl ⟨a, ha⟩
        else
          Sum.inr ⟨a, (hmod.1 a).not_left.mp ha⟩
      left_inv := ?_
      right_inv := ?_
      map_fun' := fun {n} f _ ↦ f.elim
      map_rel' := ?_ }
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · dsimp only
      split_ifs with h'
      · rfl
      · exact absurd ha h'
    · dsimp only
      split_ifs with h'
      · exact absurd hb ((hmod.1 b).mp h')
      · rfl
  · intro a
    dsimp only
    split_ifs <;> rfl
  · intro n r xs
    match n, r with
    | 0, r => exact r.elim
    | 1, ULift.up false =>
      rw [KripkeStructure.toCorrStructure_relMap_isWorld]
      change Language.Structure.RelMap (corrIsWorldRel P)
        (Sum.elim Subtype.val Subtype.val ∘ xs) ↔ _
      rw [hvec1]
      rcases hx : xs 0 with a | b
      · exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ a.2⟩
      · exact ⟨fun hw ↦ ((hmod.1 b.1).mp hw b.2).elim, fun ⟨_, hw⟩ ↦ by cases hw⟩
    | 1, ULift.up true =>
      rw [KripkeStructure.toCorrStructure_relMap_isDomain]
      change Language.Structure.RelMap (corrIsDomainRel P)
        (Sum.elim Subtype.val Subtype.val ∘ xs) ↔ _
      rw [hvec1]
      rcases hx : xs 0 with a | b
      · exact ⟨fun hd ↦ ((hmod.1 a.1).mp a.2 hd).elim, fun ⟨_, hd⟩ ↦ by cases hd⟩
      · exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ b.2⟩
    | 2, none =>
      rw [KripkeStructure.toCorrStructure_relMap_acc]
      change Language.Structure.RelMap (corrAccRel P)
        (Sum.elim Subtype.val Subtype.val ∘ xs) ↔ _
      rw [hvec2]
      rcases hx0 : xs 0 with a₀ | b₀ <;> rcases hx1 : xs 1 with a₁ | b₁
      · exact ⟨fun hacc ↦ ⟨a₀, a₁, rfl, rfl, hacc⟩,
          fun ⟨_, _, hw₁, hw₂, hrel⟩ ↦ by
            cases Sum.inl.inj hw₁; cases Sum.inl.inj hw₂; exact hrel⟩
      · exact ⟨fun hacc ↦ (((hmod.1 b₁.1).mp (hmod.2.2.2.1 _ _ hacc).2) b₁.2).elim,
          fun ⟨_, _, _, hw₂, _⟩ ↦ by cases hw₂⟩
      · exact ⟨fun hacc ↦ (((hmod.1 b₀.1).mp (hmod.2.2.2.1 _ _ hacc).1) b₀.2).elim,
          fun ⟨_, _, hw₁, _, _⟩ ↦ by cases hw₁⟩
      · exact ⟨fun hacc ↦ (((hmod.1 b₀.1).mp (hmod.2.2.2.1 _ _ hacc).1) b₀.2).elim,
          fun ⟨_, _, hw₁, _, _⟩ ↦ by cases hw₁⟩
    | 2, some p =>
      rw [KripkeStructure.toCorrStructure_relMap_sat]
      change Language.Structure.RelMap (corrSatRel p)
        (Sum.elim Subtype.val Subtype.val ∘ xs) ↔ _
      rw [hvec2]
      rcases hx0 : xs 0 with a₀ | b₀ <;> rcases hx1 : xs 1 with a₁ | b₁
      · exact ⟨fun hsat ↦ (((hmod.1 a₁.1).mp a₁.2) (hmod.2.2.2.2 p _ _ hsat).2).elim,
          fun ⟨_, _, _, hd, _⟩ ↦ by cases hd⟩
      · exact ⟨fun hsat ↦ ⟨a₀, b₁, rfl, rfl, hsat⟩,
          fun ⟨_, _, hw, hd, hsat⟩ ↦ by
            cases Sum.inl.inj hw; cases Sum.inr.inj hd; exact hsat⟩
      · exact ⟨fun hsat ↦ (((hmod.1 b₀.1).mp (hmod.2.2.2.2 p _ _ hsat).1) b₀.2).elim,
          fun ⟨_, _, hw, _, _⟩ ↦ by cases hw⟩
      · exact ⟨fun hsat ↦ (((hmod.1 b₀.1).mp (hmod.2.2.2.2 p _ _ hsat).1) b₀.2).elim,
          fun ⟨_, _, hw, _, _⟩ ↦ by cases hw⟩
    | _ + 3, r => exact r.elim

/-- Forward evaluation of `KripkeStructure.ofCorrStructureEquiv` on `Sum.inl w`. -/
@[simp]
theorem KripkeStructure.ofCorrStructureEquiv_inl {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (w : (KripkeStructure.ofCorrStructure A hA).W) :
    KripkeStructure.ofCorrStructureEquiv A hA (Sum.inl w) = w.1 := by rfl

/-- Forward evaluation of `KripkeStructure.ofCorrStructureEquiv` on `Sum.inr d`. -/
@[simp]
theorem KripkeStructure.ofCorrStructureEquiv_inr {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (d : (KripkeStructure.ofCorrStructure A hA).D) :
    KripkeStructure.ofCorrStructureEquiv A hA (Sum.inr d) = d.1 := by rfl

/-- Pointwise evaluation of `KripkeStructure.ofCorrStructureEquiv`. -/
theorem KripkeStructure.ofCorrStructureEquiv_apply {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (x : (KripkeStructure.ofCorrStructure A hA).W ⊕ (KripkeStructure.ofCorrStructure A hA).D) :
    KripkeStructure.ofCorrStructureEquiv A hA x = Sum.elim Subtype.val Subtype.val x := by
  rcases x with w | d
  · exact ofCorrStructureEquiv_inl A hA w
  · exact ofCorrStructureEquiv_inr A hA d

/-- Inverse evaluation of `KripkeStructure.ofCorrStructureEquiv` on a world element `w.1`. -/
@[simp]
theorem KripkeStructure.ofCorrStructureEquiv_symm_inl {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (w : (KripkeStructure.ofCorrStructure A hA).W) :
    let _ := (KripkeStructure.ofCorrStructure A hA).toCorrStructure
    (KripkeStructure.ofCorrStructureEquiv A hA).symm w.1 = Sum.inl w := by
  let _ := (KripkeStructure.ofCorrStructure A hA).toCorrStructure
  exact (KripkeStructure.ofCorrStructureEquiv A hA).symm_apply_eq.mpr
    (ofCorrStructureEquiv_inl A hA w).symm

/-- Inverse evaluation of `KripkeStructure.ofCorrStructureEquiv` on a domain element `d.1`. -/
@[simp]
theorem KripkeStructure.ofCorrStructureEquiv_symm_inr {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P)
    (d : (KripkeStructure.ofCorrStructure A hA).D) :
    let _ := (KripkeStructure.ofCorrStructure A hA).toCorrStructure
    (KripkeStructure.ofCorrStructureEquiv A hA).symm d.1 = Sum.inr d := by
  let _ := (KripkeStructure.ofCorrStructure A hA).toCorrStructure
  exact (KripkeStructure.ofCorrStructureEquiv A hA).symm_apply_eq.mpr
    (ofCorrStructureEquiv_inr A hA d).symm

end StructureCorrespondence

section CorrespondenceTranslationAndLoewenheimSkolem

/-- Two-sorted first-order correspondence translation $\mathrm{ST}^{\mathrm{corr}}_{z, x}(\varphi)$
of a $\mathsf{FOM}^1$-formula $\varphi$ into `(fomCorrLanguage P).Formula α` with free world
variable `z : α` and free domain variable `x : α`. -/
def Formula.corrTranslation {P : Type u} :
    ∀ {α : Type v}, α → α → Formula P → (fomCorrLanguage P).Formula α
  | _, z, x, .atom p => corrSatFormula p z x
  | _, _, _, .top => ⊤
  | _, z, x, .neg φ => ∼(corrTranslation z x φ)
  | _, z, x, .and φ ψ => corrTranslation z x φ ⊓ corrTranslation z x ψ
  | _, z, _, .ex φ =>
    (Language.toBoundedFormula1
      (corrIsDomainFormula P (Sum.inr ()) ⊓
        corrTranslation (Sum.inl z) (Sum.inr ()) φ)).ex
  | _, z, x, .dia φ =>
    (Language.toBoundedFormula1
      (corrIsWorldFormula P (Sum.inr ()) ⊓
        corrAccFormula P (Sum.inl z) (Sum.inr ()) ⊓
        corrTranslation (Sum.inr ()) (Sum.inl x) φ)).ex

/-- Structural match expansion of `Formula.corrTranslation`. -/
lemma Formula.corrTranslation_def {P : Type u} {α : Type v} (z x : α) (φ : Formula P) :
    φ.corrTranslation z x = match φ with
      | .atom p => corrSatFormula p z x
      | .top => ⊤
      | .neg ψ => ∼(ψ.corrTranslation z x)
      | .and ψ χ => ψ.corrTranslation z x ⊓ χ.corrTranslation z x
      | .ex ψ =>
        (Language.toBoundedFormula1
          (corrIsDomainFormula P (Sum.inr ()) ⊓
            ψ.corrTranslation (Sum.inl z) (Sum.inr ()))).ex
      | .dia ψ =>
        (Language.toBoundedFormula1
          (corrIsWorldFormula P (Sum.inr ()) ⊓
            corrAccFormula P (Sum.inl z) (Sum.inr ()) ⊓
            ψ.corrTranslation (Sum.inr ()) (Sum.inl x))).ex := by
  cases φ <;> rfl

/-- Correspondence translation clause for `.atom p`. -/
@[simp, grind =]
theorem Formula.corrTranslation_atom {P : Type u} {α : Type v} (z x : α) (p : P) :
    (Formula.atom p).corrTranslation z x = corrSatFormula p z x := by rfl

/-- Correspondence translation clause for `.top`. -/
@[simp, grind =]
theorem Formula.corrTranslation_top {P : Type u} {α : Type v} (z x : α) :
    (Formula.top : Formula P).corrTranslation z x = ⊤ := by rfl

/-- Correspondence translation clause for `.neg φ`. -/
@[simp, grind =]
theorem Formula.corrTranslation_neg {P : Type u} {α : Type v} (z x : α) (φ : Formula P) :
    φ.neg.corrTranslation z x = ∼(φ.corrTranslation z x) := by rfl

/-- Correspondence translation clause for `.and φ ψ`. -/
@[simp, grind =]
theorem Formula.corrTranslation_and {P : Type u} {α : Type v} (z x : α) (φ ψ : Formula P) :
    (φ.and ψ).corrTranslation z x = φ.corrTranslation z x ⊓ ψ.corrTranslation z x := by rfl

/-- Correspondence translation clause for `.ex φ`. -/
@[simp, grind =]
theorem Formula.corrTranslation_ex {P : Type u} {α : Type v} (z x : α) (φ : Formula P) :
    φ.ex.corrTranslation z x =
      (Language.toBoundedFormula1
        (corrIsDomainFormula P (Sum.inr ()) ⊓
          φ.corrTranslation (Sum.inl z) (Sum.inr ()))).ex := by rfl

/-- Correspondence translation clause for `.dia φ`. -/
@[simp, grind =]
theorem Formula.corrTranslation_dia {P : Type u} {α : Type v} (z x : α) (φ : Formula P) :
    φ.dia.corrTranslation z x =
      (Language.toBoundedFormula1
        (corrIsWorldFormula P (Sum.inr ()) ⊓
          corrAccFormula P (Sum.inl z) (Sum.inr ()) ⊓
          φ.corrTranslation (Sum.inr ()) (Sum.inl x))).ex := by rfl

/-- Adequacy of `Formula.corrTranslation` in `M.toCorrStructure`. -/
@[simp]
theorem realize_corrTranslation_toCorrStructure {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) {α : Type v} (z x : α)
    (v : α → M.W ⊕ M.D) {w : M.W} {d : M.D}
    (hw : v z = Sum.inl w) (hd : v x = Sum.inr d) (φ : Formula P) :
    @Language.Formula.Realize (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure α
        (φ.corrTranslation z x) v ↔
      M.Satisfies w d φ := by
  let _ := M.toCorrStructure
  induction φ generalizing α z x w d with
  | atom p => simp [hw, hd]
  | top => simp
  | neg ψ ih => simp [ih z x v hw hd]
  | and ψ χ ih₁ ih₂ => simp [ih₁ z x v hw hd, ih₂ z x v hw hd]
  | ex ψ ih =>
    simp only [Formula.corrTranslation_ex, Language.realize_ex_toBoundedFormula1,
      Language.Formula.realize_inf, realize_corrIsDomainFormula,
      KripkeStructure.toCorrStructure_relMap_isDomain, Sum.elim_inr,
      Matrix.cons_val_zero, KripkeStructure.satisfies_iff, Formula.satisfies_ex]
    constructor
    · rintro ⟨_, ⟨d', rfl⟩, hψ⟩
      exact ⟨d', (ih (Sum.inl z) (Sum.inr ()) (Sum.elim v (fun _ : Unit ↦ Sum.inr d'))
        (by simpa using hw) rfl).mp hψ⟩
    · rintro ⟨d', hψ⟩
      exact ⟨Sum.inr d', ⟨d', rfl⟩,
        (ih (Sum.inl z) (Sum.inr ()) (Sum.elim v (fun _ : Unit ↦ Sum.inr d'))
          (by simpa using hw) rfl).mpr hψ⟩
  | dia ψ ih =>
    simp only [Formula.corrTranslation_dia, Language.realize_ex_toBoundedFormula1,
      Language.Formula.realize_inf, realize_corrIsWorldFormula, realize_corrAccFormula,
      KripkeStructure.toCorrStructure_relMap_isWorld,
      KripkeStructure.toCorrStructure_relMap_acc, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      KripkeStructure.satisfies_iff, Formula.satisfies_dia]
    constructor
    · rintro ⟨_, ⟨⟨w', rfl⟩, ⟨w₁, w₂, hw₁, hw₂, hrel⟩⟩, hψ⟩
      obtain rfl := Sum.inl.inj hw₂
      rw [hw, Sum.inl.injEq] at hw₁
      subst hw₁
      exact ⟨w', hrel, (ih (Sum.inr ()) (Sum.inl x) (Sum.elim v (fun _ : Unit ↦ Sum.inl w'))
        rfl (by simpa using hd)).mp hψ⟩
    · rintro ⟨w', hrel, hψ⟩
      exact ⟨Sum.inl w', ⟨⟨w', rfl⟩, ⟨w, w', hw, rfl, hrel⟩⟩,
        (ih (Sum.inr ()) (Sum.inl x) (Sum.elim v (fun _ : Unit ↦ Sum.inl w'))
          rfl (by simpa using hd)).mpr hψ⟩

/-- Adequacy of `Formula.corrTranslation` in any structure `A` modeling `fomCorrTheory P`,
via `KripkeStructure.ofCorrStructure`. -/
theorem realize_corrTranslation_ofCorrStructure {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA : A ⊨ fomCorrTheory P) {α : Type v} (z x : α)
    (v : α → A) {w : (KripkeStructure.ofCorrStructure A hA).W}
    {d : (KripkeStructure.ofCorrStructure A hA).D}
    (hw : v z = w.1) (hd : v x = d.1) (φ : Formula P) :
    Language.Formula.Realize (φ.corrTranslation z x) v ↔
      (KripkeStructure.ofCorrStructure A hA).Satisfies w d φ := by
  let _ := (KripkeStructure.ofCorrStructure A hA).toCorrStructure
  have hmap :=
    ((KripkeStructure.ofCorrStructureEquiv A hA).symm.toElementaryEmbedding.map_formula
      (φ.corrTranslation z x) v).symm
  refine hmap.trans ?_
  exact realize_corrTranslation_toCorrStructure (KripkeStructure.ofCorrStructure A hA) z x
    ((KripkeStructure.ofCorrStructureEquiv A hA).symm ∘ v)
    (by rw [Function.comp_apply, hw]; exact KripkeStructure.ofCorrStructureEquiv_symm_inl A hA w)
    (by rw [Function.comp_apply, hd]; exact KripkeStructure.ofCorrStructureEquiv_symm_inr A hA d)
    φ

private lemma exists_corrModel_neg_of_not_satisfies {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D) (φ : Formula P)
    (hnot : ¬ M.Satisfies w d φ)
    (T₀ : (fomCorrLanguage P).Theory) (hsub : fomCorrTheory P ⊆ T₀)
    (hT₀ : let _ := M.toCorrStructure; (M.W ⊕ M.D) ⊨ T₀) :
    ∃ (A : Type u) (_ : (fomCorrLanguage P).Structure A) (hAT : A ⊨ T₀)
      (w' : (KripkeStructure.ofCorrStructure A (hAT.mono hsub)).W)
      (d' : (KripkeStructure.ofCorrStructure A (hAT.mono hsub)).D),
      (KripkeStructure.ofCorrStructure A (hAT.mono hsub)).Satisfies w' d' φ.neg := by
  let _ := M.toCorrStructure
  let _ : (Language.constantsOn (Fin 2)).Structure (M.W ⊕ M.D) :=
    Language.constantsOn.structure ![Sum.inl w, Sum.inr d]
  let T : ((fomCorrLanguage P)[[Fin 2]]).Theory :=
    ((fomCorrLanguage P).lhomWithConstants (Fin 2)).onTheory T₀ ∪
      {Language.Formula.equivSentence (corrIsWorldFormula P (0 : Fin 2)),
        Language.Formula.equivSentence (corrIsDomainFormula P (1 : Fin 2)),
        Language.Formula.equivSentence (φ.neg.corrTranslation (0 : Fin 2) 1)}
  have hM : (M.W ⊕ M.D) ⊨ T := by
    refine ((Language.LHom.onTheory_model _ _).mpr hT₀).union ?_
    rw [Language.Theory.model_iff]
    rintro σ (rfl | rfl | rfl)
    · simp only [Language.Formula.realize_equivSentence, realize_corrIsWorldFormula,
        KripkeStructure.toCorrStructure_relMap_isWorld, Matrix.cons_val_zero]
      exact ⟨w, rfl⟩
    · simp only [Language.Formula.realize_equivSentence, realize_corrIsDomainFormula,
        KripkeStructure.toCorrStructure_relMap_isDomain, Matrix.cons_val_zero]
      exact ⟨d, rfl⟩
    · rw [Language.Formula.realize_equivSentence]
      exact (realize_corrTranslation_toCorrStructure M (0 : Fin 2) 1
        (fun i ↦ ((fomCorrLanguage P).con i : M.W ⊕ M.D)) rfl rfl φ.neg).mpr hnot
  have _ : Nonempty (M.W ⊕ M.D) := ⟨Sum.inl w⟩
  obtain ⟨N⟩ := Language.Theory.Model.isSatisfiable (M.W ⊕ M.D) (T := T)
  let A : Type u := N
  let instA : (fomCorrLanguage P).Structure A :=
    ((fomCorrLanguage P).lhomWithConstants (Fin 2)).reduct A
  have hAT : A ⊨ T₀ :=
    (Language.LHom.onTheory_model _ _).mp (N.is_model.mono Set.subset_union_left)
  have hA_rest : A ⊨
      {Language.Formula.equivSentence (corrIsWorldFormula P (0 : Fin 2)),
        Language.Formula.equivSentence (corrIsDomainFormula P (1 : Fin 2)),
        Language.Formula.equivSentence (φ.neg.corrTranslation (0 : Fin 2) 1)} :=
    N.is_model.mono Set.subset_union_right
  have hw₀ : Language.Structure.RelMap (corrIsWorldRel P)
      ![((fomCorrLanguage P).con (0 : Fin 2) : A)] := by
    have h0 := hA_rest.realize_of_mem _ (Set.mem_insert _ _)
    rwa [Language.Formula.realize_equivSentence, realize_corrIsWorldFormula] at h0
  have hd₀ : Language.Structure.RelMap (corrIsDomainRel P)
      ![((fomCorrLanguage P).con (1 : Fin 2) : A)] := by
    have h1 := hA_rest.realize_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rwa [Language.Formula.realize_equivSentence, realize_corrIsDomainFormula] at h1
  have hneg : (φ.neg.corrTranslation (0 : Fin 2) 1).Realize
      (fun i : Fin 2 ↦ ((fomCorrLanguage P).con i : A)) := by
    have h2 := hA_rest.realize_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rwa [Language.Formula.realize_equivSentence] at h2
  refine ⟨A, instA, hAT, ⟨_, hw₀⟩, ⟨_, hd₀⟩, ?_⟩
  exact (realize_corrTranslation_ofCorrStructure A (hAT.mono hsub) (0 : Fin 2) 1
    (fun i ↦ ((fomCorrLanguage P).con i : A)) rfl rfl φ.neg).mp hneg

/-- **Löwenheim–Skolem Validity Bridge ($\mathsf{Q}^1\mathsf{K}$)**: a formula valid across
canonical `Type u` Kripke structures is satisfied in every Kripke structure across arbitrary
universes `Type w₁` and `Type w₂`. -/
theorem Formula.ValidK.satisfies_of_kripkeStructure {P : Type u} {φ : Formula P} (h : φ.ValidK)
    (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D) :
    M.Satisfies w d φ := by
  by_contra hnot
  obtain ⟨A, _, hAT, w', d', hsat⟩ := exists_corrModel_neg_of_not_satisfies M w d φ hnot
    (fomCorrTheory P) Set.Subset.rfl M.toCorrStructure_models_fomCorrTheory
  exact hsat (h (KripkeStructure.ofCorrStructure A hAT) w' d')

/-- **Löwenheim–Skolem Validity Bridge ($\mathsf{Q}^1\mathsf{K}$)**: `ValidK` implies
`ValidKIn.{u, w₁, w₂}` for arbitrary world and domain universes `w₁` and `w₂`. -/
theorem Formula.ValidK.validKIn {P : Type u} {φ : Formula P} (h : φ.ValidK) :
    φ.ValidKIn.{u, w₁, w₂} :=
  fun M w d ↦ h.satisfies_of_kripkeStructure M w d

/-- **Löwenheim–Skolem Validity Bridge ($\mathsf{Q}^1\mathsf{S5}$)**: a formula valid across
canonical `Type u` $\mathsf{S5}$-structures is satisfied in every $\mathsf{S5}$-structure across
arbitrary universes `Type w₁` and `Type w₂`. -/
theorem Formula.ValidS5.satisfies_of_s5Structure {P : Type u} {φ : Formula P} (h : φ.ValidS5)
    (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D) :
    M.Satisfies w d φ := by
  by_contra hnot
  obtain ⟨A, _, hAT, w', d', hsat⟩ := exists_corrModel_neg_of_not_satisfies M.toKripkeStructure w d
    φ hnot (insert (fomS5Sentence P) (fomCorrTheory P)) (Set.subset_insert _ _)
    M.toCorrStructure_models_s5
  have hs5 : A ⊨ fomS5Sentence P :=
    Language.Theory.model_singleton_iff.mp (hAT.mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))
  exact ((S5Structure.satisfies_ofCorrStructure_iff A (hAT.mono (Set.subset_insert _ _)) hs5
    w' d' φ.neg).mpr hsat)
    (h (S5Structure.ofCorrStructure A (hAT.mono (Set.subset_insert _ _)) hs5) w' d')

/-- **Löwenheim–Skolem Validity Bridge ($\mathsf{Q}^1\mathsf{S5}$)**: `ValidS5` implies
`ValidS5In.{u, w₁, w₂}` for arbitrary world and domain universes `w₁` and `w₂`. -/
theorem Formula.ValidS5.validS5In {P : Type u} {φ : Formula P} (h : φ.ValidS5) :
    φ.ValidS5In.{u, w₁, w₂} :=
  fun M w d ↦ h.satisfies_of_s5Structure M w d

end CorrespondenceTranslationAndLoewenheimSkolem

section SyntacticStandardTranslation

/-- Single-sorted purely relational first-order language $\mathcal{L}_{\mathrm{std}}(P)$ for
the syntactic standard translation $\varphi^*$ of $\mathsf{FOM}^1$: binary relation symbol
$R$ (`none`) and binary predicate symbols $Q_p$ (`some p`) for $p : P$. -/
@[expose] def stdFOLanguage (P : Type u) : Language.{0, u} where
  Functions := fun _ ↦ PEmpty
  Relations
    | 2 => Option P
    | _ => PEmpty.{u + 1}

/-- Definitional expansion of `FirstOrderModal.stdFOLanguage`. -/
lemma stdFOLanguage_def (P : Type u) :
    stdFOLanguage P =
      { Functions := fun _ ↦ PEmpty
        Relations := fun | 2 => Option P | _ => PEmpty.{u + 1} } := rfl

/-- `FirstOrderModal.stdFOLanguage` has no function symbols of any arity. -/
@[simp, grind =]
theorem stdFOLanguage_functions (P : Type u) (n : ℕ) :
    (stdFOLanguage P).Functions n = PEmpty := rfl

/-- Binary relation symbols of `FirstOrderModal.stdFOLanguage` form `Option P`. -/
@[simp, grind =]
theorem stdFOLanguage_relations_two (P : Type u) :
    (stdFOLanguage P).Relations 2 = Option P := rfl

/-- Binary accessibility symbol $R$ in `(stdFOLanguage P).Relations 2`. -/
abbrev stdAccRel (P : Type u) : (stdFOLanguage P).Relations 2 := none

/-- Binary predicate symbol $Q_p$ in `(stdFOLanguage P).Relations 2` for $p : P$. -/
abbrev stdPredRel {P : Type u} (p : P) : (stdFOLanguage P).Relations 2 := some p

/-- `FirstOrderModal.stdFOLanguage` is purely relational. -/
instance instIsRelationalStdFOLanguage (P : Type u) : (stdFOLanguage P).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Single-sorted syntactic standard translation $\varphi^*_{z, x}$ of a $\mathsf{FOM}^1$-formula
$\varphi$ into `(stdFOLanguage P).Formula α` with free world variable `z : α` and free domain
variable `x : α`. -/
def Formula.standardTranslation {P : Type u} :
    ∀ {α : Type v}, α → α → Formula P → (stdFOLanguage P).Formula α
  | _, z, x, .atom p => (stdPredRel p).formula₂ (.var z) (.var x)
  | _, _, _, .top => ⊤
  | _, z, x, .neg φ => ∼(standardTranslation z x φ)
  | _, z, x, .and φ ψ => standardTranslation z x φ ⊓ standardTranslation z x ψ
  | _, z, _, .ex φ =>
    (Language.toBoundedFormula1 (standardTranslation (Sum.inl z) (Sum.inr ()) φ)).ex
  | _, z, x, .dia φ =>
    (Language.toBoundedFormula1
      ((stdAccRel P).formula₂ (.var (Sum.inl z)) (.var (Sum.inr ())) ⊓
        standardTranslation (Sum.inr ()) (Sum.inl x) φ)).ex

/-- Structural match expansion of `Formula.standardTranslation`. -/
lemma Formula.standardTranslation_def {P : Type u} {α : Type v} (z x : α) (φ : Formula P) :
    φ.standardTranslation z x = match φ with
      | .atom p => (stdPredRel p).formula₂ (.var z) (.var x)
      | .top => ⊤
      | .neg ψ => ∼(ψ.standardTranslation z x)
      | .and ψ χ => ψ.standardTranslation z x ⊓ χ.standardTranslation z x
      | .ex ψ =>
        (Language.toBoundedFormula1 (ψ.standardTranslation (Sum.inl z) (Sum.inr ()))).ex
      | .dia ψ =>
        (Language.toBoundedFormula1
          ((stdAccRel P).formula₂ (.var (Sum.inl z)) (.var (Sum.inr ())) ⊓
            ψ.standardTranslation (Sum.inr ()) (Sum.inl x))).ex := by
  cases φ <;> rfl

/-- Syntactic standard translation clause for `.atom p`. -/
@[simp, grind =]
theorem Formula.standardTranslation_atom {P : Type u} {α : Type v} (z x : α) (p : P) :
    (Formula.atom p).standardTranslation z x = (stdPredRel p).formula₂ (.var z) (.var x) :=
  by rfl

/-- Syntactic standard translation clause for `.top`. -/
@[simp, grind =]
theorem Formula.standardTranslation_top {P : Type u} {α : Type v} (z x : α) :
    (Formula.top : Formula P).standardTranslation z x = ⊤ := by rfl

/-- Syntactic standard translation clause for `.neg φ`. -/
@[simp, grind =]
theorem Formula.standardTranslation_neg {P : Type u} {α : Type v} (z x : α) (φ : Formula P) :
    φ.neg.standardTranslation z x = ∼(φ.standardTranslation z x) := by rfl

/-- Syntactic standard translation clause for `.and φ ψ`. -/
@[simp, grind =]
theorem Formula.standardTranslation_and {P : Type u} {α : Type v} (z x : α)
    (φ ψ : Formula P) :
    (φ.and ψ).standardTranslation z x =
      φ.standardTranslation z x ⊓ ψ.standardTranslation z x := by rfl

/-- Syntactic standard translation clause for `.ex φ`. -/
@[simp, grind =]
theorem Formula.standardTranslation_ex {P : Type u} {α : Type v} (z x : α) (φ : Formula P) :
    φ.ex.standardTranslation z x =
      (Language.toBoundedFormula1 (φ.standardTranslation (Sum.inl z) (Sum.inr ()))).ex := by rfl

/-- Syntactic standard translation clause for `.dia φ`. -/
@[simp, grind =]
theorem Formula.standardTranslation_dia {P : Type u} {α : Type v} (z x : α) (φ : Formula P) :
    φ.dia.standardTranslation z x =
      (Language.toBoundedFormula1
        ((stdAccRel P).formula₂ (.var (Sum.inl z)) (.var (Sum.inr ())) ⊓
          φ.standardTranslation (Sum.inr ()) (Sum.inl x))).ex := by rfl

/-- Canonical `(stdFOLanguage P)`-structure on a shared world-and-domain carrier `A` determined by
`R : SetRel A A` and `I : A → P → Set A`. -/
@[instance_reducible]
def toStdStructure {P : Type u} {A : Type w} (R : SetRel A A) (I : A → P → Set A) :
    (stdFOLanguage P).Structure A where
  funMap := fun f ↦ f.elim
  RelMap := fun {n} r xs ↦ match n, r with
    | 2, none => (xs 0, xs 1) ∈ R
    | 2, some p => xs 1 ∈ I (xs 0) p
    | 0, r => r.elim
    | 1, r => r.elim
    | _ + 3, r => r.elim

/-- Definitional expansion of `FirstOrderModal.toStdStructure`. -/
lemma toStdStructure_def {P : Type u} {A : Type w} (R : SetRel A A) (I : A → P → Set A) :
    toStdStructure R I =
      { funMap := fun f ↦ f.elim
        RelMap := fun {n} r xs ↦ match n, r with
          | 2, none => (xs 0, xs 1) ∈ R
          | 2, some p => xs 1 ∈ I (xs 0) p
          | 0, r => r.elim
          | 1, r => r.elim
          | _ + 3, r => r.elim } := by rfl

/-- Interpretation of `stdAccRel P` in `toStdStructure R I`. -/
@[simp]
theorem toStdStructure_relMap_acc {P : Type u} {A : Type w} (R : SetRel A A) (I : A → P → Set A)
    (xs : Fin 2 → A) :
    @Language.Structure.RelMap (stdFOLanguage P) A (toStdStructure R I) 2 (stdAccRel P) xs ↔
      (xs 0, xs 1) ∈ R := Iff.rfl

/-- Interpretation of `stdPredRel p` in `toStdStructure R I`. -/
@[simp]
theorem toStdStructure_relMap_pred {P : Type u} {A : Type w} (R : SetRel A A) (I : A → P → Set A)
    (p : P) (xs : Fin 2 → A) :
    @Language.Structure.RelMap (stdFOLanguage P) A (toStdStructure R I) 2 (stdPredRel p) xs ↔
      xs 1 ∈ I (xs 0) p := Iff.rfl

/-- Adequacy of `Formula.standardTranslation` over a square Kripke structure `(A, R, I)`. -/
@[simp]
theorem realize_standardTranslation_toStdStructure {P : Type u} {A : Type w}
    (R : SetRel A A) (I : A → P → Set A) {α : Type v} (z x : α) (v : α → A) (φ : Formula P) :
    @Language.Formula.Realize (stdFOLanguage P) A (toStdStructure R I) α
        (φ.standardTranslation z x) v ↔
      φ.Satisfies R I (v z) (v x) := by
  let _ := toStdStructure R I
  induction φ generalizing α z x with
  | atom p =>
    simp
  | top =>
    simp
  | neg ψ ih =>
    simp [ih z x v]
  | and ψ χ ih₁ ih₂ =>
    simp [ih₁ z x v, ih₂ z x v]
  | ex ψ ih =>
    simp only [Formula.standardTranslation_ex, Language.realize_ex_toBoundedFormula1,
      Formula.satisfies_ex]
    exact exists_congr fun y ↦ by simpa using ih (Sum.inl z) (Sum.inr ()) (Sum.elim v (fun _ ↦ y))
  | dia ψ ih =>
    simp only [Formula.standardTranslation_dia, Language.realize_ex_toBoundedFormula1,
      Language.Formula.realize_inf, Language.Formula.realize_rel₂, Language.Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, toStdStructure_relMap_acc, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Formula.satisfies_dia]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦
      by simpa using ih (Sum.inr ()) (Sum.inl x) (Sum.elim v (fun _ ↦ y))

/-- Single-sorted `(stdFOLanguage P)`-structure on `M.W` induced by a `KripkeStructure` equipped
with an identification `f : M.D ≃ M.W`. -/
@[instance_reducible]
def KripkeStructure.toStdStructure {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P)
    (f : M.D ≃ M.W) : (stdFOLanguage P).Structure M.W :=
  FirstOrderModal.toStdStructure M.rel (fun w p ↦ {w' : M.W | f.symm w' ∈ M.interp w p})

/-- Definitional expansion of `KripkeStructure.toStdStructure`. -/
lemma KripkeStructure.toStdStructure_def {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P)
    (f : M.D ≃ M.W) :
    M.toStdStructure f =
      FirstOrderModal.toStdStructure M.rel (fun w p ↦ {w' : M.W | f.symm w' ∈ M.interp w p}) :=
  by rfl

/-- Adequacy of `Formula.standardTranslation` in a square `KripkeStructure` via `f : M.D ≃ M.W`. -/
theorem KripkeStructure.realize_standardTranslation_toStdStructure {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) (f : M.D ≃ M.W) {α : Type v}
    (z x : α) (v : α → M.W) (φ : Formula P) :
    @Language.Formula.Realize (stdFOLanguage P) M.W (M.toStdStructure f) α
        (φ.standardTranslation z x) v ↔
      M.Satisfies (v z) (f.symm (v x)) φ := by
  rw [toStdStructure_def, FirstOrderModal.realize_standardTranslation_toStdStructure]
  let I' : M.W → P → Set M.W := fun w p ↦ {w' : M.W | f.symm w' ∈ M.interp w p}
  have hsat : ∀ (w : M.W) (d' : M.W) (ψ : Formula P),
      ψ.Satisfies M.rel I' w d' ↔ M.Satisfies w (f.symm d') ψ := by
    intro w d' ψ
    induction ψ generalizing w d' with
    | atom p => rfl
    | top => simp
    | neg ψ ih => simp [ih w d']
    | and ψ χ ih₁ ih₂ => simp [ih₁ w d', ih₂ w d']
    | ex ψ ih =>
      simp only [Formula.satisfies_ex, KripkeStructure.satisfies_iff]
      exact ⟨fun ⟨w', hw'⟩ ↦ ⟨f.symm w', (ih w w').mp hw'⟩,
        fun ⟨d'', hd''⟩ ↦ ⟨f d'', (ih w (f d'')).mpr (by simpa using hd'')⟩⟩
    | dia ψ ih =>
      simp only [Formula.satisfies_dia, KripkeStructure.satisfies_iff]
      exact exists_congr fun w' ↦ and_congr_right fun _ ↦ ih w' d'
  exact hsat (v z) (v x) φ

end SyntacticStandardTranslation

section TwoVariableTranslation

/-- Two-variable first-order translation $\varphi^\dag$ mapping `FirstOrderModal.Formula P` into
the equality- and substitution-free fragment of `TwoVariable.Formula P`, where `.y` represents the
world variable and `.x` represents the domain variable. -/
def Formula.toTwoVar {P : Type u} : Formula P → TwoVariable.Formula P
  | .atom p => .atom (.rel p .y .x)
  | .top => .top
  | .neg φ => .neg φ.toTwoVar
  | .and φ ψ => .and φ.toTwoVar ψ.toTwoVar
  | .ex φ => .ex .x φ.toTwoVar
  | .dia φ => .ex .y φ.toTwoVar

/-- Structural match expansion of `Formula.toTwoVar`. -/
lemma Formula.toTwoVar_def {P : Type u} (φ : Formula P) :
    φ.toTwoVar = match φ with
      | .atom p => .atom (.rel p .y .x)
      | .top => .top
      | .neg ψ => .neg ψ.toTwoVar
      | .and ψ χ => .and ψ.toTwoVar χ.toTwoVar
      | .ex ψ => .ex .x ψ.toTwoVar
      | .dia ψ => .ex .y ψ.toTwoVar := by
  cases φ <;> rfl

/-- Two-variable translation of `.atom p`. -/
@[simp, grind =]
theorem Formula.toTwoVar_atom {P : Type u} (p : P) :
    (Formula.atom p).toTwoVar = .atom (.rel p .y .x) := by rfl

/-- Two-variable translation of `.top`. -/
@[simp, grind =]
theorem Formula.toTwoVar_top {P : Type u} :
    (Formula.top : Formula P).toTwoVar = .top := by rfl

/-- Two-variable translation of `.neg φ`. -/
@[simp, grind =]
theorem Formula.toTwoVar_neg {P : Type u} (φ : Formula P) :
    φ.neg.toTwoVar = .neg φ.toTwoVar := by rfl

/-- Two-variable translation of `.and φ ψ`. -/
@[simp, grind =]
theorem Formula.toTwoVar_and {P : Type u} (φ ψ : Formula P) :
    (φ.and ψ).toTwoVar = .and φ.toTwoVar ψ.toTwoVar := by rfl

/-- Two-variable translation of `.ex φ`. -/
@[simp, grind =]
theorem Formula.toTwoVar_ex {P : Type u} (φ : Formula P) :
    φ.ex.toTwoVar = .ex .x φ.toTwoVar := by rfl

/-- Two-variable translation of `.dia φ`. -/
@[simp, grind =]
theorem Formula.toTwoVar_dia {P : Type u} (φ : Formula P) :
    φ.dia.toTwoVar = .ex .y φ.toTwoVar := by rfl

/-- Every translated formula `φ.toTwoVar` lies in the equality- and substitution-free fragment
`.eqSubstFree`. -/
@[simp]
theorem Formula.toTwoVar_inFragment_eqSubstFree {P : Type u} (φ : Formula P) :
    φ.toTwoVar.InFragment .eqSubstFree := by
  induction φ <;> simp [*]

/-- The signature set of `φ.toTwoVar` equals `φ.sigSet`. -/
@[simp, grind =]
theorem Formula.toTwoVar_sigSet {P : Type u} (φ : Formula P) :
    φ.toTwoVar.sigSet = φ.sigSet := by
  induction φ with
  | atom _ => simp
  | top => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih => simp [ih]
  | dia _ ih => simp [ih]

/-- The finite signature of `φ.toTwoVar` equals `φ.sig`. -/
@[simp, grind =]
theorem Formula.toTwoVar_sig {P : Type u} [DecidableEq P] (φ : Formula P) :
    φ.toTwoVar.sig = φ.sig := by
  induction φ with
  | atom _ => simp
  | top => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih => simp [ih]
  | dia _ ih => simp [ih]

/-- Canonical square `S5Structure` associated to a binary relational structure
`A : TwoVariable.BinStructure.{u, w} P`, with `W = D = A.A` and `b ∈ I a p ↔ (a, b) ∈ A.interp p`.
-/
@[expose] def squareKripkeOfBin {P : Type u} (A : TwoVariable.BinStructure.{u, w} P) :
    S5Structure.{u, w, w} P where
  W := A.A
  D := A.A
  nonemptyW := A.nonemptyA
  nonemptyD := A.nonemptyA
  interp a p := {b : A.A | (a, b) ∈ A.interp p}

/-- Definitional expansion of `FirstOrderModal.squareKripkeOfBin`. -/
lemma squareKripkeOfBin_def {P : Type u} (A : TwoVariable.BinStructure.{u, w} P) :
    squareKripkeOfBin A =
      { W := A.A
        D := A.A
        nonemptyW := A.nonemptyA
        nonemptyD := A.nonemptyA
        interp := fun a p ↦ {b : A.A | (a, b) ∈ A.interp p} } := by rfl

/-- World carrier of `squareKripkeOfBin A`. -/
@[simp]
theorem squareKripkeOfBin_W {P : Type u} (A : TwoVariable.BinStructure.{u, w} P) :
    (squareKripkeOfBin A).W = A.A := by rfl

/-- Domain carrier of `squareKripkeOfBin A`. -/
@[simp]
theorem squareKripkeOfBin_D {P : Type u} (A : TwoVariable.BinStructure.{u, w} P) :
    (squareKripkeOfBin A).D = A.A := by rfl

/-- Predicate interpretation membership in `squareKripkeOfBin A`. -/
@[simp, grind =]
theorem mem_squareKripkeOfBin_interp {P : Type u} (A : TwoVariable.BinStructure.{u, w} P)
    (a b : A.A) (p : P) :
    b ∈ (squareKripkeOfBin A).interp a p ↔ (a, b) ∈ A.interp p := by rfl

/-- Satisfaction in `squareKripkeOfBin A` coincides with `TwoVariable.Formula.Satisfies` of
`φ.toTwoVar`. -/
theorem satisfies_squareKripkeOfBin_iff {P : Type u} (A : TwoVariable.BinStructure.{u, w} P)
    (a b : A.A) (φ : Formula P) :
    (squareKripkeOfBin A).Satisfies a b φ ↔ φ.toTwoVar.Satisfies A a b := by
  induction φ generalizing a b with
  | atom p => rfl
  | top =>
    rw [Formula.toTwoVar_top, TwoVariable.Formula.satisfies_top]
    rfl
  | neg ψ ih =>
    change (¬ (squareKripkeOfBin A).Satisfies a b ψ) ↔ ¬ ψ.toTwoVar.Satisfies A a b
    exact not_congr (ih a b)
  | and ψ χ ih₁ ih₂ =>
    change ((squareKripkeOfBin A).Satisfies a b ψ ∧ (squareKripkeOfBin A).Satisfies a b χ) ↔
      (ψ.toTwoVar.Satisfies A a b ∧ χ.toTwoVar.Satisfies A a b)
    exact and_congr (ih₁ a b) (ih₂ a b)
  | ex ψ ih =>
    change (∃ b' : A.A, (squareKripkeOfBin A).Satisfies a b' ψ) ↔ _
    rw [Formula.toTwoVar_ex, TwoVariable.Formula.satisfies_ex_x]
    exact exists_congr fun b' ↦ ih a b'
  | dia ψ ih =>
    change (∃ a' : A.A, (a, a') ∈ (Set.univ : SetRel A.A A.A) ∧
      (squareKripkeOfBin A).Satisfies a' b ψ) ↔ _
    simp only [Set.mem_univ, true_and, Formula.toTwoVar_dia, TwoVariable.Formula.satisfies_ex_y]
    exact exists_congr fun a' ↦ ih a' b

/-- Binary relational structure `TwoVariable.BinStructure P` on `M.W` induced by a square
`S5Structure` via a bijection `f : M.D ≃ M.W`. -/
@[expose] def binOfSquareKripke {P : Type u} (M : S5Structure.{u, w₁, w₂} P)
    (f : M.D ≃ M.W) :
    TwoVariable.BinStructure.{u, w₁} P where
  A := M.W
  nonemptyA := M.nonemptyW
  interp p := {q : M.W × M.W | f.symm q.2 ∈ M.interp q.1 p}

/-- Definitional expansion of `FirstOrderModal.binOfSquareKripke`. -/
lemma binOfSquareKripke_def {P : Type u} (M : S5Structure.{u, w₁, w₂} P) (f : M.D ≃ M.W) :
    binOfSquareKripke M f =
      { A := M.W
        nonemptyA := M.nonemptyW
        interp := fun p ↦ {q : M.W × M.W | f.symm q.2 ∈ M.interp q.1 p} } := by rfl

/-- Domain carrier of `binOfSquareKripke M f`. -/
@[simp]
theorem binOfSquareKripke_A {P : Type u} (M : S5Structure.{u, w₁, w₂} P) (f : M.D ≃ M.W) :
    (binOfSquareKripke M f).A = M.W := by rfl

/-- Predicate interpretation membership in `binOfSquareKripke M f`. -/
@[simp, grind =]
theorem mem_binOfSquareKripke_interp {P : Type u} (M : S5Structure.{u, w₁, w₂} P)
    (f : M.D ≃ M.W) (p : P) (w₁ w₂ : M.W) :
    (w₁, w₂) ∈ (binOfSquareKripke M f).interp p ↔ f.symm w₂ ∈ M.interp w₁ p := by rfl

/-- Satisfaction of `φ.toTwoVar` in `binOfSquareKripke M f` at `(w, f d)` coincides with
`M.Satisfies w d φ`. -/
theorem satisfies_binOfSquareKripke_iff {P : Type u} (M : S5Structure.{u, w₁, w₂} P)
    (f : M.D ≃ M.W) (w : M.W) (d : M.D) (φ : Formula P) :
    φ.toTwoVar.Satisfies (binOfSquareKripke M f) w (f d) ↔ M.Satisfies w d φ := by
  induction φ generalizing w d with
  | atom p =>
    change (w, f d) ∈ (binOfSquareKripke M f).interp p ↔ d ∈ M.interp w p
    rw [mem_binOfSquareKripke_interp, f.symm_apply_apply]
  | top => exact Iff.rfl
  | neg ψ ih => exact not_congr (ih w d)
  | and ψ χ ih₁ ih₂ => exact and_congr (ih₁ w d) (ih₂ w d)
  | ex ψ ih =>
    change (∃ w' : M.W, ψ.toTwoVar.Satisfies (binOfSquareKripke M f) w w') ↔ _
    rw [S5Structure.satisfies_iff, Formula.satisfies_ex]
    refine ⟨fun ⟨w', hw'⟩ ↦ ?_, fun ⟨d', hd'⟩ ↦ ⟨f d', (ih w d').mpr hd'⟩⟩
    exact ⟨f.symm w', (ih w (f.symm w')).mp (by rw [f.apply_symm_apply]; exact hw')⟩
  | dia ψ ih =>
    change (∃ w' : M.W, ψ.toTwoVar.Satisfies (binOfSquareKripke M f) w' (f d)) ↔ _
    rw [S5Structure.satisfies_dia]
    exact exists_congr fun w' ↦ ih w' d

@[reducible] private def prodBinOfS5 {P : Type u} (M : S5Structure.{u, w₁, w₂} P) :
    TwoVariable.BinStructure.{u, max w₁ w₂} P where
  A := M.W × M.D
  nonemptyA := inferInstance
  interp p := {q | q.2.2 ∈ M.interp q.1.1 p}

/-- Equivalence between $\mathsf{Q}^1\mathsf{S5}$-validity of $\varphi$ and $\mathrm{FO}^2$-validity
of its two-variable translation $\varphi^\dag$. -/
theorem Formula.validS5_iff_toTwoVar_valid {P : Type u} (φ : Formula P) :
    φ.ValidS5 ↔ φ.toTwoVar.Valid := by
  constructor
  · intro h M a b
    exact (satisfies_squareKripkeOfBin_iff M a b φ).mp (h (squareKripkeOfBin M) a b)
  · intro h M w d
    have hsat : ∀ (w' : M.W) (d₀ : M.D) (w₀ : M.W) (d' : M.D) (ψ : Formula P),
        (squareKripkeOfBin (prodBinOfS5 M)).Satisfies (w', d₀) (w₀, d') ψ ↔
          M.Satisfies w' d' ψ := by
      intro w' d₀ w₀ d' ψ
      induction ψ generalizing w' d₀ w₀ d' with
      | atom p => rfl
      | top =>
        rw [S5Structure.satisfies_iff, Formula.satisfies_top]
        rfl
      | neg ψ ih =>
        change (¬ (squareKripkeOfBin (prodBinOfS5 M)).Satisfies (w', d₀) (w₀, d') ψ) ↔
          ¬ M.Satisfies w' d' ψ
        exact not_congr (ih w' d₀ w₀ d')
      | and ψ χ ih₁ ih₂ =>
        change ((squareKripkeOfBin (prodBinOfS5 M)).Satisfies (w', d₀) (w₀, d') ψ ∧
            (squareKripkeOfBin (prodBinOfS5 M)).Satisfies (w', d₀) (w₀, d') χ) ↔
          (M.Satisfies w' d' ψ ∧ M.Satisfies w' d' χ)
        exact and_congr (ih₁ w' d₀ w₀ d') (ih₂ w' d₀ w₀ d')
      | ex ψ ih =>
        change (∃ b' : M.W × M.D,
          (squareKripkeOfBin (prodBinOfS5 M)).Satisfies (w', d₀) b' ψ) ↔
          ∃ d₁ : M.D, M.Satisfies w' d₁ ψ
        exact ⟨fun ⟨⟨w₁, d₁⟩, hψ⟩ ↦ ⟨d₁, (ih w' d₀ w₁ d₁).mp hψ⟩,
          fun ⟨d₁, hψ⟩ ↦ ⟨(w₀, d₁), (ih w' d₀ w₀ d₁).mpr hψ⟩⟩
      | dia ψ ih =>
        change (∃ a' : M.W × M.D, ((w', d₀), a') ∈ (Set.univ : SetRel (M.W × M.D) (M.W × M.D)) ∧
          (squareKripkeOfBin (prodBinOfS5 M)).Satisfies a' (w₀, d') ψ) ↔
          (∃ w₁ : M.W, (w', w₁) ∈ (Set.univ : SetRel M.W M.W) ∧ M.Satisfies w₁ d' ψ)
        simp only [Set.mem_univ, true_and]
        exact ⟨fun ⟨⟨w₁, d₁⟩, hψ⟩ ↦ ⟨w₁, (ih w₁ d₁ w₀ d').mp hψ⟩,
          fun ⟨w₁, hψ⟩ ↦ ⟨(w₁, d₀), (ih w₁ d₀ w₀ d').mpr hψ⟩⟩
    exact (hsat w d w d φ).mp ((satisfies_squareKripkeOfBin_iff (prodBinOfS5 M)
      (w, d) (w, d) φ).mpr (h (prodBinOfS5 M) (w, d) (w, d)))

end TwoVariableTranslation

section Witnesses

/-- Non-vacuity witness: a nontrivial Kripke structure over `ℕ` whose correspondence structure
realizes the correspondence translation of $\Diamond \exists x\, p_0(x)$ at a pointed pair. -/
theorem exists_nontrivial_corrTranslation_realize :
    ∃ (M : KripkeStructure.{0, 0, 0} ℕ) (_ : Nontrivial M.W) (_ : Nontrivial M.D)
      (w : M.W) (d : M.D) (φ : Formula ℕ),
      0 < φ.modalDepth ∧
      @Language.Formula.Realize (fomCorrLanguage ℕ) (M.W ⊕ M.D) M.toCorrStructure (Fin 2)
        (φ.corrTranslation 0 1) ![Sum.inl w, Sum.inr d] := by
  let M : KripkeStructure.{0, 0, 0} ℕ :=
    { W := Bool
      D := Bool
      nonemptyW := ⟨false⟩
      nonemptyD := ⟨false⟩
      rel := {p | p.1 = false ∧ p.2 = true}
      interp := fun w p ↦ if w = true ∧ p = 0 then {true} else ∅ }
  let φ : Formula ℕ := Formula.dia (.ex (.atom 0))
  refine ⟨M, inferInstance, inferInstance, false, false, φ, by simp [φ], ?_⟩
  rw [realize_corrTranslation_toCorrStructure M 0 1 ![Sum.inl false, Sum.inr false] rfl rfl φ]
  refine ⟨true, ⟨rfl, rfl⟩, true, ?_⟩
  simp [M]

end Witnesses

end FirstOrderModal
