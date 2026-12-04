module

public import PaperLib.Logic.Modal.FirstOrderModal.Syntax
public import PaperLib.Logic.Modal.Defs

/-!
# One-Variable First-Order Modal Logic: Constant-Domain Kripke Semantics

This module defines constant-domain relational Kripke semantics for the one-variable fragment
$\mathsf{FOM}^1$ of first-order modal logic over arbitrary universe-polymorphic predicate-symbol
types `P : Type u`, world types `W : Type w₁`, and object-domain types `D : Type w₂` under
standard Lean axioms:
- Unbundled Kripke satisfaction `FirstOrderModal.Formula.Satisfies` and theory satisfaction
  `FirstOrderModal.Formula.SatisfiesSet` with `@[simp]` unfolding lemmas for all primitive and
  derived connectives, successor-set characterizations (`SetRel.succ`), and a semantic bridge
  `FirstOrderModal.Formula.ofModalFormula` from propositional `ModalFormula`.
- Signature coincidence (`satisfies_congr_of_sigSet`), atom-renaming semantics
  (`satisfies_mapAtoms`), domain-independence for `IsDomainSentence`
  (`IsDomainSentence.satisfies_iff_of_domain`), and world-independence for `IsWorldClosed` over
  universal accessibility (`IsWorldClosed.satisfies_iff_of_univ`).
- Bundled constant-domain Kripke structures `FirstOrderModal.KripkeStructure` and
  $\mathsf{S5}$-structures `FirstOrderModal.S5Structure` (via `S5Structure.toKripkeStructure`
  with universal accessibility `Set.univ`), domain-sentence satisfaction
  `KripkeStructure.SatisfiesDomainSentence`, and universe lifting `KripkeStructure.ulift` /
  `S5Structure.ulift`.
- $\mathsf{K}$- and $\mathsf{S5}$-validity (`ValidK`, `ValidS5`, and universe-parametric
  `ValidKIn`, `ValidS5In`), finite knowledge-base entailment (`KBEntailsK`, `KBEntailsS5`),
  deduction reductions to finite-conjunction validity, and non-vacuity separation witnesses
  between $\mathsf{K}$ and $\mathsf{S5}$.

## Main declarations

- `FirstOrderModal.Formula.Satisfies`, `FirstOrderModal.Formula.SatisfiesSet`,
  `FirstOrderModal.Formula.ofModalFormula`: unbundled constant-domain Kripke satisfaction and
  propositional modal embedding.
- `FirstOrderModal.Formula.satisfies_congr_of_sigSet`,
  `FirstOrderModal.Formula.satisfies_mapAtoms`,
  `FirstOrderModal.Formula.IsDomainSentence.satisfies_iff_of_domain`,
  `FirstOrderModal.Formula.IsWorldClosed.satisfies_iff_of_univ`: coincidence, renaming, and
  closedness invariance.
- `FirstOrderModal.KripkeStructure`, `FirstOrderModal.KripkeStructure.Satisfies`,
  `FirstOrderModal.KripkeStructure.SatisfiesSet`,
  `FirstOrderModal.KripkeStructure.SatisfiesDomainSentence`,
  `FirstOrderModal.KripkeStructure.ulift`: bundled constant-domain $\mathsf{K}$-structures and
  universe lifting.
- `FirstOrderModal.S5Structure`, `FirstOrderModal.S5Structure.toKripkeStructure`,
  `FirstOrderModal.S5Structure.Satisfies`, `FirstOrderModal.S5Structure.ulift`: constant-domain
  $\mathsf{S5}$-structures.
- `FirstOrderModal.Formula.ValidKIn`, `FirstOrderModal.Formula.ValidS5In`,
  `FirstOrderModal.Formula.ValidK`, `FirstOrderModal.Formula.ValidS5`,
  `FirstOrderModal.Formula.KBEntailsK`, `FirstOrderModal.Formula.KBEntailsS5`: validity and
  knowledge-base entailment.
-/

@[expose] public section

universe v₁ v₂ u v w₁ w₂

namespace FirstOrderModal

namespace Formula

section UnbundledSatisfaction

variable {P : Type u} {Q : Type v} {W : Type w₁} {D : Type w₂}

/-- Unbundled constant-domain Kripke truth relation $\mathfrak{M}, w, d \models \varphi$ for
accessibility `R : SetRel W W`, interpretation `I : W → P → Set D`, world `w : W`, and
domain element `d : D`. -/
def Satisfies (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) : Formula P → Prop
  | .atom p => d ∈ I w p
  | .top => True
  | .neg φ => ¬ φ.Satisfies R I w d
  | .and φ ψ => φ.Satisfies R I w d ∧ ψ.Satisfies R I w d
  | .ex φ => ∃ d' : D, φ.Satisfies R I w d'
  | .dia φ => ∃ w' : W, (w, w') ∈ R ∧ φ.Satisfies R I w' d

/-- Definitional expansion of `Formula.Satisfies`. -/
lemma satisfies_def (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) (φ : Formula P) :
    φ.Satisfies R I w d = match φ with
      | .atom p => d ∈ I w p
      | .top => True
      | .neg ψ => ¬ ψ.Satisfies R I w d
      | .and ψ χ => ψ.Satisfies R I w d ∧ χ.Satisfies R I w d
      | .ex ψ => ∃ d' : D, ψ.Satisfies R I w d'
      | .dia ψ => ∃ w' : W, (w, w') ∈ R ∧ ψ.Satisfies R I w' d := by
  cases φ <;> rfl

/-- Satisfaction clause for `.atom p`. -/
@[simp, grind =]
theorem satisfies_atom (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) (p : P) :
    (atom p).Satisfies R I w d ↔ d ∈ I w p := Iff.rfl

/-- Satisfaction clause for `.top`. -/
@[simp, grind =]
theorem satisfies_top (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) :
    (top : Formula P).Satisfies R I w d ↔ True := Iff.rfl

/-- Satisfaction clause for `.neg φ`. -/
@[simp, grind =]
theorem satisfies_neg (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) (φ : Formula P) :
    φ.neg.Satisfies R I w d ↔ ¬ φ.Satisfies R I w d := Iff.rfl

/-- Satisfaction clause for `.and φ ψ`. -/
@[simp, grind =]
theorem satisfies_and (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (φ ψ : Formula P) :
    (φ.and ψ).Satisfies R I w d ↔ φ.Satisfies R I w d ∧ ψ.Satisfies R I w d := Iff.rfl

/-- Satisfaction clause for `.ex φ`. -/
@[simp, grind =]
theorem satisfies_ex (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) (φ : Formula P) :
    φ.ex.Satisfies R I w d ↔ ∃ d' : D, φ.Satisfies R I w d' := Iff.rfl

/-- Satisfaction clause for `.dia φ`. -/
@[simp, grind =]
theorem satisfies_dia (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) (φ : Formula P) :
    φ.dia.Satisfies R I w d ↔ ∃ w' : W, (w, w') ∈ R ∧ φ.Satisfies R I w' d := Iff.rfl

/-- Satisfaction clause for derived `bot`. -/
@[simp, grind =]
theorem satisfies_bot (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) :
    (bot : Formula P).Satisfies R I w d ↔ False := by
  simp [bot_def]

/-- Satisfaction clause for derived `or`. -/
@[simp, grind =]
theorem satisfies_or (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (φ ψ : Formula P) :
    (φ.or ψ).Satisfies R I w d ↔ φ.Satisfies R I w d ∨ ψ.Satisfies R I w d := by
  simp [or_def]
  tauto

/-- Satisfaction clause for derived `imp`. -/
@[simp, grind =]
theorem satisfies_imp (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (φ ψ : Formula P) :
    (φ.imp ψ).Satisfies R I w d ↔ (φ.Satisfies R I w d → ψ.Satisfies R I w d) := by
  simp [imp_def]

/-- Satisfaction clause for derived `iff`. -/
@[simp, grind =]
theorem satisfies_iff (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (φ ψ : Formula P) :
    (φ.iff ψ).Satisfies R I w d ↔ (φ.Satisfies R I w d ↔ ψ.Satisfies R I w d) := by
  simp [iff_def, iff_iff_implies_and_implies]

/-- Satisfaction clause for derived `all`. -/
@[simp, grind =]
theorem satisfies_all (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) (φ : Formula P) :
    φ.all.Satisfies R I w d ↔ ∀ d' : D, φ.Satisfies R I w d' := by
  simp [all_def]

/-- Satisfaction clause for derived `box`. -/
@[simp, grind =]
theorem satisfies_box (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D) (φ : Formula P) :
    φ.box.Satisfies R I w d ↔ ∀ w' : W, (w, w') ∈ R → φ.Satisfies R I w' d := by
  simp [box_def]

/-- Satisfaction clause for `conjList`. -/
@[simp, grind =]
theorem satisfies_conjList (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (l : List (Formula P)) :
    (conjList l).Satisfies R I w d ↔ ∀ φ ∈ l, φ.Satisfies R I w d := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Satisfaction clause for `disjList`. -/
@[simp, grind =]
theorem satisfies_disjList (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (l : List (Formula P)) :
    (disjList l).Satisfies R I w d ↔ ∃ φ ∈ l, φ.Satisfies R I w d := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Satisfaction clause for `finsetConj`. -/
@[simp, grind =]
theorem satisfies_finsetConj (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (S : Finset (Formula P)) :
    (finsetConj S).Satisfies R I w d ↔ ∀ φ ∈ S, φ.Satisfies R I w d := by
  simp [finsetConj_eq_conjList, Finset.mem_toList]

/-- Satisfaction clause for `finsetDisj`. -/
@[simp, grind =]
theorem satisfies_finsetDisj (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (S : Finset (Formula P)) :
    (finsetDisj S).Satisfies R I w d ↔ ∃ φ ∈ S, φ.Satisfies R I w d := by
  simp [finsetDisj_eq_disjList, Finset.mem_toList]

/-- Single negation matches classical negation under Kripke satisfaction. -/
@[simp, grind =]
theorem satisfies_singleNeg (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (φ : Formula P) :
    φ.singleNeg.Satisfies R I w d ↔ ¬ φ.Satisfies R I w d := by
  cases φ with
  | neg χ => simp
  | atom _ | top | and _ _ | ex _ | dia _ =>
    rw [singleNeg_def]
    simp

/-- Possibility satisfaction expressed using `SetRel.succ R w`. -/
theorem satisfies_dia_iff_mem_succ (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (φ : Formula P) :
    φ.dia.Satisfies R I w d ↔ ∃ w' ∈ R.succ w, φ.Satisfies R I w' d := by
  simp [SetRel.mem_succ_iff]

/-- Necessity satisfaction expressed using `SetRel.succ R w`. -/
theorem satisfies_box_iff_mem_succ (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (φ : Formula P) :
    φ.box.Satisfies R I w d ↔ ∀ w' ∈ R.succ w, φ.Satisfies R I w' d := by
  simp [SetRel.mem_succ_iff]

/-- Embed a propositional modal formula `ModalFormula P` into `FirstOrderModal.Formula P`. -/
def ofModalFormula : ModalFormula P → Formula P
  | .var p => .atom p
  | .top => .top
  | .bot => bot
  | .and φ ψ => .and (ofModalFormula φ) (ofModalFormula ψ)
  | .or φ ψ => or (ofModalFormula φ) (ofModalFormula ψ)
  | .neg φ => .neg (ofModalFormula φ)
  | .box φ => box (ofModalFormula φ)
  | .dia φ => .dia (ofModalFormula φ)

/-- Definitional expansion of `Formula.ofModalFormula`. -/
lemma ofModalFormula_def (φ : ModalFormula P) :
    ofModalFormula φ = match φ with
      | .var p => .atom p
      | .top => .top
      | .bot => bot
      | .and ψ χ => .and (ofModalFormula ψ) (ofModalFormula χ)
      | .or ψ χ => or (ofModalFormula ψ) (ofModalFormula χ)
      | .neg ψ => .neg (ofModalFormula ψ)
      | .box ψ => box (ofModalFormula ψ)
      | .dia ψ => .dia (ofModalFormula ψ) := by
  cases φ <;> rfl

/-- Satisfaction of an embedded propositional modal formula `ofModalFormula φ` at `(w, d)`
coincides with propositional Kripke satisfaction of `φ` at `w` under the `d`-slice valuation. -/
theorem satisfies_ofModalFormula_iff (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (φ : ModalFormula P) :
    (ofModalFormula φ).Satisfies R I w d ↔
      φ.Satisfies R (fun p ↦ {w' : W | d ∈ I w' p}) w := by
  induction φ generalizing w with
  | var p => simp [ofModalFormula]
  | top => simp [ofModalFormula]
  | bot => simp [ofModalFormula]
  | and ψ χ ih₁ ih₂ => simp [ofModalFormula, ih₁ w, ih₂ w]
  | or ψ χ ih₁ ih₂ => simp [ofModalFormula, ih₁ w, ih₂ w]
  | neg ψ ih => simp [ofModalFormula, ih w]
  | box ψ ih =>
    simp only [ofModalFormula, satisfies_box, ModalFormula.satisfies_box]
    exact ⟨fun h w' hw' ↦ (ih w').mp (h w' hw'), fun h w' hw' ↦ (ih w').mpr (h w' hw')⟩
  | dia ψ ih =>
    simp only [ofModalFormula, satisfies_dia, ModalFormula.satisfies_dia]
    exact ⟨fun ⟨w', hw', hψ⟩ ↦ ⟨w', hw', (ih w').mp hψ⟩,
      fun ⟨w', hw', hψ⟩ ↦ ⟨w', hw', (ih w').mpr hψ⟩⟩

/-- Satisfaction of a set `Γ : Set (Formula P)` at `(w, d)`. -/
def SatisfiesSet (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (Γ : Set (Formula P)) : Prop :=
  ∀ φ ∈ Γ, φ.Satisfies R I w d

/-- Definitional expansion of `Formula.SatisfiesSet`. -/
lemma satisfiesSet_def (R : SetRel W W) (I : W → P → Set D) (w : W) (d : D)
    (Γ : Set (Formula P)) :
    SatisfiesSet R I w d Γ = ∀ φ ∈ Γ, φ.Satisfies R I w d := rfl

/-- Unfolding characterization of `Formula.SatisfiesSet`. -/
@[simp, grind =]
theorem satisfiesSet_iff {R : SetRel W W} {I : W → P → Set D} {w : W} {d : D}
    {Γ : Set (Formula P)} :
    SatisfiesSet R I w d Γ ↔ ∀ φ ∈ Γ, φ.Satisfies R I w d := Iff.rfl

/-- Signature coincidence lemma: if interpretations `I₁` and `I₂` agree on every predicate symbol
in `φ.sigSet` at all worlds and domain elements, then `φ` has the same truth value under both. -/
theorem satisfies_congr_of_sigSet {R : SetRel W W} {I₁ I₂ : W → P → Set D} {φ : Formula P}
    (hI : ∀ p ∈ φ.sigSet, ∀ (w' : W) (d' : D), d' ∈ I₁ w' p ↔ d' ∈ I₂ w' p)
    (w : W) (d : D) :
    φ.Satisfies R I₁ w d ↔ φ.Satisfies R I₂ w d := by
  induction φ generalizing w d with
  | atom p => exact hI p rfl w d
  | top => simp
  | neg ψ ih =>
    simp only [satisfies_neg]
    exact not_congr (ih hI w d)
  | and ψ χ ih₁ ih₂ =>
    simp only [satisfies_and]
    exact and_congr (ih₁ (fun p hp ↦ hI p (Or.inl hp)) w d)
      (ih₂ (fun p hp ↦ hI p (Or.inr hp)) w d)
  | ex ψ ih =>
    simp only [satisfies_ex]
    exact exists_congr fun d' ↦ ih hI w d'
  | dia ψ ih =>
    simp only [satisfies_dia]
    exact exists_congr fun w' ↦ and_congr_right fun _ ↦ ih hI w' d

/-- Semantic renaming lemma: `φ.mapAtoms f` is satisfied under `I` iff `φ` is satisfied under
the pulled-back interpretation `fun w' p ↦ I w' (f p)`. -/
theorem satisfies_mapAtoms (R : SetRel W W) (I : W → Q → Set D) (f : P → Q)
    (w : W) (d : D) (φ : Formula P) :
    (φ.mapAtoms f).Satisfies R I w d ↔ φ.Satisfies R (fun w' p ↦ I w' (f p)) w d := by
  induction φ generalizing w d with
  | atom p => rfl
  | top => simp
  | neg ψ ih => simp [ih w d]
  | and ψ χ ih₁ ih₂ => simp [ih₁ w d, ih₂ w d]
  | ex ψ ih =>
    simp only [mapAtoms_ex, satisfies_ex]
    exact exists_congr fun d' ↦ ih w d'
  | dia ψ ih =>
    simp only [mapAtoms_dia, satisfies_dia]
    exact exists_congr fun w' ↦ and_congr_right fun _ ↦ ih w' d

/-- Domain independence: the truth value of a domain sentence `φ.IsDomainSentence` does not
depend on the free-variable domain assignment `d : D`. -/
theorem IsDomainSentence.satisfies_iff_of_domain {φ : Formula P} (hφ : φ.IsDomainSentence)
    (R : SetRel W W) (I : W → P → Set D) (w : W) (d₁ d₂ : D) :
    φ.Satisfies R I w d₁ ↔ φ.Satisfies R I w d₂ := by
  induction φ generalizing w d₁ d₂ with
  | atom _ => exact False.elim hφ
  | top => simp
  | neg ψ ih => exact not_congr (ih hφ w d₁ d₂)
  | and ψ χ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 w d₁ d₂) (ih₂ hφ.2 w d₁ d₂)
  | ex _ => simp
  | dia ψ ih => exact exists_congr fun w' ↦ and_congr_right fun _ ↦ ih hφ w' d₁ d₂

/-- World independence: over universal accessibility `Set.univ`, the truth value of a
world-closed formula `φ.IsWorldClosed` does not depend on the evaluation world `w : W`. -/
theorem IsWorldClosed.satisfies_iff_of_univ {φ : Formula P} (hφ : φ.IsWorldClosed)
    (I : W → P → Set D) (w₁ w₂ : W) (d : D) :
    φ.Satisfies Set.univ I w₁ d ↔ φ.Satisfies Set.univ I w₂ d := by
  induction φ generalizing w₁ w₂ d with
  | atom _ => exact False.elim hφ
  | top => simp
  | neg ψ ih => exact not_congr (ih hφ w₁ w₂ d)
  | and ψ χ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 w₁ w₂ d) (ih₂ hφ.2 w₁ w₂ d)
  | ex ψ ih => exact exists_congr fun d' ↦ ih hφ w₁ w₂ d'
  | dia ψ _ => simp

end UnbundledSatisfaction

end Formula

section BundledStructures

/-- Constant-domain relational Kripke structure $\mathfrak{M} = (W, R, D, I)$ for
$\mathsf{FOM}^1$ over predicate-symbol type `P : Type u`, with nonempty world type `W : Type w₁`,
nonempty domain `D : Type w₂`, accessibility relation `rel : SetRel W W`, and interpretation
`interp : W → P → Set D`. -/
structure KripkeStructure (P : Type u) : Type (max u (w₁ + 1) (w₂ + 1)) where
  /-- Set of possible worlds $W$. -/
  W : Type w₁
  /-- Constant first-order object domain $D$. -/
  D : Type w₂
  /-- Nonemptiness witness for the world set $W$. -/
  [nonemptyW : Nonempty W]
  /-- Nonemptiness witness for the object domain $D$. -/
  [nonemptyD : Nonempty D]
  /-- World accessibility relation $R \subseteq W \times W$. -/
  rel : SetRel W W
  /-- World-indexed unary predicate interpretation $I(w)(p) \subseteq D$. -/
  interp : W → P → Set D

attribute [instance] KripkeStructure.nonemptyW KripkeStructure.nonemptyD

namespace KripkeStructure

variable {P : Type u}

/-- Bundled satisfaction $\mathfrak{M}, w, d \models \varphi$. -/
def Satisfies (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D) (φ : Formula P) : Prop :=
  φ.Satisfies M.rel M.interp w d

/-- Definitional expansion of `KripkeStructure.Satisfies`. -/
lemma satisfies_def (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D)
    (φ : Formula P) :
    M.Satisfies w d φ = φ.Satisfies M.rel M.interp w d := rfl

/-- Unfolding characterization of `KripkeStructure.Satisfies`. -/
@[simp, grind =]
theorem satisfies_iff {M : KripkeStructure.{u, w₁, w₂} P} {w : M.W} {d : M.D}
    {φ : Formula P} :
    M.Satisfies w d φ ↔ φ.Satisfies M.rel M.interp w d := Iff.rfl

/-- Bundled satisfaction of a set of formulas `Γ` at `(w, d)`. -/
def SatisfiesSet (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D)
    (Γ : Set (Formula P)) : Prop :=
  Formula.SatisfiesSet M.rel M.interp w d Γ

/-- Definitional expansion of `KripkeStructure.SatisfiesSet`. -/
lemma satisfiesSet_def (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D)
    (Γ : Set (Formula P)) :
    M.SatisfiesSet w d Γ = ∀ φ ∈ Γ, M.Satisfies w d φ := rfl

/-- Unfolding characterization of `KripkeStructure.SatisfiesSet`. -/
@[simp, grind =]
theorem satisfiesSet_iff {M : KripkeStructure.{u, w₁, w₂} P} {w : M.W} {d : M.D}
    {Γ : Set (Formula P)} :
    M.SatisfiesSet w d Γ ↔ ∀ φ ∈ Γ, M.Satisfies w d φ := Iff.rfl

/-- Domain-independent world satisfaction $\mathfrak{M}, w \models \varphi$ asserting that
$\mathfrak{M}, w, d \models \varphi$ for all $d \in D$. -/
def SatisfiesDomainSentence (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W)
    (φ : Formula P) : Prop :=
  ∀ d : M.D, M.Satisfies w d φ

/-- Definitional expansion of `KripkeStructure.SatisfiesDomainSentence`. -/
lemma satisfiesDomainSentence_def (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W)
    (φ : Formula P) :
    M.SatisfiesDomainSentence w φ = ∀ d : M.D, M.Satisfies w d φ := rfl

/-- Unfolding characterization of `KripkeStructure.SatisfiesDomainSentence`. -/
@[simp, grind =]
theorem satisfiesDomainSentence_iff {M : KripkeStructure.{u, w₁, w₂} P} {w : M.W}
    {φ : Formula P} :
    M.SatisfiesDomainSentence w φ ↔ ∀ d : M.D, M.Satisfies w d φ := Iff.rfl

/-- For a domain sentence `φ.IsDomainSentence`, `M.SatisfiesDomainSentence w φ` is equivalent to
satisfaction at any single domain element `d : M.D`. -/
theorem satisfiesDomainSentence_iff_of_isDomainSentence {M : KripkeStructure.{u, w₁, w₂} P}
    {φ : Formula P} (hφ : φ.IsDomainSentence) (w : M.W) (d : M.D) :
    M.SatisfiesDomainSentence w φ ↔ M.Satisfies w d φ :=
  ⟨fun h ↦ h d, fun h d' ↦ (hφ.satisfies_iff_of_domain M.rel M.interp w d d').mp h⟩

/-- Universe lifting of a constant-domain Kripke structure `M : KripkeStructure.{u, w₁, w₂} P` to
`KripkeStructure.{u, max w₁ v₁, max w₂ v₂} P`. -/
def ulift {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P) :
    KripkeStructure.{u, max w₁ v₁, max w₂ v₂} P where
  W := ULift.{v₁, w₁} M.W
  D := ULift.{v₂, w₂} M.D
  nonemptyW := ⟨ULift.up (Classical.arbitrary M.W)⟩
  nonemptyD := ⟨ULift.up (Classical.arbitrary M.D)⟩
  rel := {p | (p.1.down, p.2.down) ∈ M.rel}
  interp w p := {d | d.down ∈ M.interp w.down p}

/-- Definitional expansion of `KripkeStructure.ulift` world carrier. -/
lemma ulift_W {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P) :
    (ulift.{v₁, v₂} M).W = ULift.{v₁, w₁} M.W := rfl

/-- Definitional expansion of `KripkeStructure.ulift` domain carrier. -/
lemma ulift_D {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P) :
    (ulift.{v₁, v₂} M).D = ULift.{v₂, w₂} M.D := rfl

/-- Membership in `(KripkeStructure.ulift M).rel`. -/
@[simp, grind =]
theorem mem_ulift_rel {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P)
    (w₁ w₂ : (ulift.{v₁, v₂} M).W) :
    (w₁, w₂) ∈ (ulift.{v₁, v₂} M).rel ↔ (w₁.down, w₂.down) ∈ M.rel := Iff.rfl

/-- Membership in `(KripkeStructure.ulift M).interp`. -/
@[simp, grind =]
theorem mem_ulift_interp {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P)
    (w : (ulift.{v₁, v₂} M).W) (p : P) (d : (ulift.{v₁, v₂} M).D) :
    d ∈ (ulift.{v₁, v₂} M).interp w p ↔ d.down ∈ M.interp w.down p := Iff.rfl

/-- Universe lifting preserves and reflects Kripke satisfaction for every formula `φ`. -/
theorem satisfies_ulift_iff {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P)
    (w : (ulift.{v₁, v₂} M).W) (d : (ulift.{v₁, v₂} M).D) (φ : Formula P) :
    (ulift.{v₁, v₂} M).Satisfies w d φ ↔ M.Satisfies w.down d.down φ := by
  induction φ generalizing w d with
  | atom p => rfl
  | top => simp only [satisfies_iff, Formula.satisfies_top]
  | neg ψ ih => exact not_congr (ih w d)
  | and ψ χ ih₁ ih₂ => exact and_congr (ih₁ w d) (ih₂ w d)
  | ex ψ ih =>
    simp only [satisfies_iff, Formula.satisfies_ex]
    exact ⟨fun ⟨d', hd'⟩ ↦ ⟨d'.down, (ih w d').mp hd'⟩,
      fun ⟨d', hd'⟩ ↦ ⟨ULift.up d', (ih w (ULift.up d')).mpr hd'⟩⟩
  | dia ψ ih =>
    simp only [satisfies_iff, Formula.satisfies_dia, mem_ulift_rel]
    exact ⟨fun ⟨w', hw', hψ⟩ ↦ ⟨w'.down, hw', (ih w' d).mp hψ⟩,
      fun ⟨w', hw', hψ⟩ ↦ ⟨ULift.up w', hw', (ih (ULift.up w') d).mpr hψ⟩⟩

end KripkeStructure

/-- Constant-domain $\mathsf{S5}$-structure $\mathfrak{M} = (W, D, I)$ where accessibility is the
universal relation $W \times W$. -/
structure S5Structure (P : Type u) : Type (max u (w₁ + 1) (w₂ + 1)) where
  /-- Set of possible worlds $W$. -/
  W : Type w₁
  /-- Constant first-order object domain $D$. -/
  D : Type w₂
  /-- Nonemptiness witness for the world set $W$. -/
  [nonemptyW : Nonempty W]
  /-- Nonemptiness witness for the object domain $D$. -/
  [nonemptyD : Nonempty D]
  /-- World-indexed unary predicate interpretation $I(w)(p) \subseteq D$. -/
  interp : W → P → Set D

attribute [instance] S5Structure.nonemptyW S5Structure.nonemptyD

namespace S5Structure

variable {P : Type u}

/-- View an `S5Structure` as a general `KripkeStructure` with universal accessibility `Set.univ`.
-/
def toKripkeStructure (M : S5Structure.{u, w₁, w₂} P) : KripkeStructure.{u, w₁, w₂} P where
  W := M.W
  D := M.D
  nonemptyW := M.nonemptyW
  nonemptyD := M.nonemptyD
  rel := Set.univ
  interp := M.interp

/-- Definitional expansion of `S5Structure.toKripkeStructure`. -/
lemma toKripkeStructure_def (M : S5Structure.{u, w₁, w₂} P) :
    M.toKripkeStructure = ⟨M.W, M.D, Set.univ, M.interp⟩ := rfl

/-- Satisfaction in an `S5Structure` is satisfaction in `M.toKripkeStructure`. -/
def Satisfies (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D) (φ : Formula P) : Prop :=
  M.toKripkeStructure.Satisfies w d φ

/-- Definitional expansion of `S5Structure.Satisfies`. -/
lemma satisfies_def (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D) (φ : Formula P) :
    M.Satisfies w d φ = M.toKripkeStructure.Satisfies w d φ := rfl

/-- Reduction of `S5Structure.Satisfies` to `M.toKripkeStructure.Satisfies`. -/
theorem satisfies_toKripkeStructure (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D)
    (φ : Formula P) :
    M.Satisfies w d φ ↔ M.toKripkeStructure.Satisfies w d φ := Iff.rfl

/-- Unfolding characterization of `S5Structure.Satisfies` in terms of `Formula.Satisfies`. -/
@[simp, grind =]
theorem satisfies_iff {M : S5Structure.{u, w₁, w₂} P} {w : M.W} {d : M.D} {φ : Formula P} :
    M.Satisfies w d φ ↔ φ.Satisfies Set.univ M.interp w d := Iff.rfl

/-- Possibility satisfaction in an `S5Structure` quantifies existentially over all worlds in `M.W`.
-/
theorem satisfies_dia (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D) (φ : Formula P) :
    M.Satisfies w d φ.dia ↔ ∃ w' : M.W, M.Satisfies w' d φ := by
  simp [satisfies_iff]

/-- Necessity satisfaction in an `S5Structure` quantifies universally over all worlds in `M.W`. -/
theorem satisfies_box (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D) (φ : Formula P) :
    M.Satisfies w d φ.box ↔ ∀ w' : M.W, M.Satisfies w' d φ := by
  simp [satisfies_iff]

/-- Universe lifting of an `S5Structure`. -/
def ulift {P : Type u} (M : S5Structure.{u, w₁, w₂} P) :
    S5Structure.{u, max w₁ v₁, max w₂ v₂} P where
  W := ULift.{v₁, w₁} M.W
  D := ULift.{v₂, w₂} M.D
  nonemptyW := ⟨ULift.up (Classical.arbitrary M.W)⟩
  nonemptyD := ⟨ULift.up (Classical.arbitrary M.D)⟩
  interp w p := {d | d.down ∈ M.interp w.down p}

/-- Definitional expansion of `S5Structure.ulift` world carrier. -/
lemma ulift_W {P : Type u} (M : S5Structure.{u, w₁, w₂} P) :
    (ulift.{v₁, v₂} M).W = ULift.{v₁, w₁} M.W := rfl

/-- Definitional expansion of `S5Structure.ulift` domain carrier. -/
lemma ulift_D {P : Type u} (M : S5Structure.{u, w₁, w₂} P) :
    (ulift.{v₁, v₂} M).D = ULift.{v₂, w₂} M.D := rfl

/-- Membership in `(S5Structure.ulift M).interp`. -/
@[simp, grind =]
theorem mem_ulift_interp {P : Type u} (M : S5Structure.{u, w₁, w₂} P)
    (w : (ulift.{v₁, v₂} M).W) (p : P) (d : (ulift.{v₁, v₂} M).D) :
    d ∈ (ulift.{v₁, v₂} M).interp w p ↔ d.down ∈ M.interp w.down p := Iff.rfl

/-- `S5Structure.ulift` commutes with `S5Structure.toKripkeStructure`. -/
theorem toKripkeStructure_ulift {P : Type u} (M : S5Structure.{u, w₁, w₂} P) :
    (ulift.{v₁, v₂} M).toKripkeStructure = M.toKripkeStructure.ulift.{v₁, v₂} := rfl

/-- Universe lifting preserves and reflects $\mathsf{S5}$ satisfaction. -/
theorem satisfies_ulift_iff {P : Type u} (M : S5Structure.{u, w₁, w₂} P)
    (w : (ulift.{v₁, v₂} M).W) (d : (ulift.{v₁, v₂} M).D) (φ : Formula P) :
    (ulift.{v₁, v₂} M).Satisfies w d φ ↔ M.Satisfies w.down d.down φ := by
  simpa only [satisfies_toKripkeStructure, toKripkeStructure_ulift] using
    KripkeStructure.satisfies_ulift_iff M.toKripkeStructure w d φ

end S5Structure

end BundledStructures

namespace Formula

section ValidityAndKB

variable {P : Type u}

/-- Validity of `φ` across all constant-domain $\mathsf{K}$-structures with worlds in `Type w₁`
and domains in `Type w₂`. -/
def ValidKIn (φ : Formula P) : Prop :=
  ∀ (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D), M.Satisfies w d φ

/-- Definitional expansion of `Formula.ValidKIn`. -/
lemma validKIn_def (φ : Formula P) :
    ValidKIn.{u, w₁, w₂} φ =
      ∀ (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D), M.Satisfies w d φ := rfl

/-- Unfolding characterization of `Formula.ValidKIn`. -/
@[simp, grind =]
theorem validKIn_iff {φ : Formula P} :
    ValidKIn.{u, w₁, w₂} φ ↔
      ∀ (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D), M.Satisfies w d φ := Iff.rfl

/-- Validity of `φ` across all constant-domain $\mathsf{S5}$-structures with worlds in `Type w₁`
and domains in `Type w₂`. -/
def ValidS5In (φ : Formula P) : Prop :=
  ∀ (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D), M.Satisfies w d φ

/-- Definitional expansion of `Formula.ValidS5In`. -/
lemma validS5In_def (φ : Formula P) :
    ValidS5In.{u, w₁, w₂} φ =
      ∀ (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D), M.Satisfies w d φ := rfl

/-- Unfolding characterization of `Formula.ValidS5In`. -/
@[simp, grind =]
theorem validS5In_iff {φ : Formula P} :
    ValidS5In.{u, w₁, w₂} φ ↔
      ∀ (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D), M.Satisfies w d φ := Iff.rfl

/-- Downward universe monotonicity for `ValidKIn` via `KripkeStructure.ulift`. -/
theorem ValidKIn.of_ulift {φ : Formula P}
    (h : ValidKIn.{u, max w₁ v₁, max w₂ v₂} φ) :
    ValidKIn.{u, w₁, w₂} φ := fun M w d ↦
  (KripkeStructure.satisfies_ulift_iff.{v₁, v₂} M ⟨w⟩ ⟨d⟩ φ).mp
    (h (KripkeStructure.ulift.{v₁, v₂} M) ⟨w⟩ ⟨d⟩)

/-- Downward universe monotonicity for `ValidS5In` via `S5Structure.ulift`. -/
theorem ValidS5In.of_ulift {φ : Formula P}
    (h : ValidS5In.{u, max w₁ v₁, max w₂ v₂} φ) :
    ValidS5In.{u, w₁, w₂} φ := fun M w d ↦
  (S5Structure.satisfies_ulift_iff.{v₁, v₂} M ⟨w⟩ ⟨d⟩ φ).mp
    (h (S5Structure.ulift.{v₁, v₂} M) ⟨w⟩ ⟨d⟩)

/-- Canonical $\mathsf{Q}^1\mathsf{K}$-validity $\models_{\mathsf{Q}^1\mathsf{K}} \varphi$
across all constant-domain Kripke structures at the carrier universe `u`. -/
def ValidK (φ : Formula P) : Prop :=
  ∀ (M : KripkeStructure.{u, u, u} P) (w : M.W) (d : M.D), M.Satisfies w d φ

/-- Definitional expansion of `Formula.ValidK`. -/
lemma validK_def (φ : Formula P) :
    φ.ValidK = ∀ (M : KripkeStructure.{u, u, u} P) (w : M.W) (d : M.D), M.Satisfies w d φ :=
  rfl

/-- Unfolding characterization of `Formula.ValidK`. -/
@[simp, grind =]
theorem validK_iff {φ : Formula P} :
    φ.ValidK ↔ ∀ (M : KripkeStructure.{u, u, u} P) (w : M.W) (d : M.D), M.Satisfies w d φ :=
  Iff.rfl

/-- Canonical $\mathsf{Q}^1\mathsf{S5}$-validity $\models_{\mathsf{Q}^1\mathsf{S5}} \varphi$
across all $\mathsf{S5}$-structures at the carrier universe `u`. -/
def ValidS5 (φ : Formula P) : Prop :=
  ∀ (M : S5Structure.{u, u, u} P) (w : M.W) (d : M.D), M.Satisfies w d φ

/-- Definitional expansion of `Formula.ValidS5`. -/
lemma validS5_def (φ : Formula P) :
    φ.ValidS5 = ∀ (M : S5Structure.{u, u, u} P) (w : M.W) (d : M.D), M.Satisfies w d φ := rfl

/-- Unfolding characterization of `Formula.ValidS5`. -/
@[simp, grind =]
theorem validS5_iff {φ : Formula P} :
    φ.ValidS5 ↔ ∀ (M : S5Structure.{u, u, u} P) (w : M.W) (d : M.D), M.Satisfies w d φ :=
  Iff.rfl

/-- Modus ponens preserves `ValidK`. -/
theorem ValidK.mp {φ ψ : Formula P} (hφ : φ.ValidK) (himp : (φ.imp ψ).ValidK) :
    ψ.ValidK := fun M w d ↦ by
  have h1 := hφ M w d
  have h2 := himp M w d
  simp only [KripkeStructure.satisfies_iff, satisfies_imp] at h2
  exact h2 h1

/-- Necessitation preserves `ValidK`. -/
theorem ValidK.box {φ : Formula P} (hφ : φ.ValidK) : φ.box.ValidK := fun M w d ↦ by
  simp only [KripkeStructure.satisfies_iff, satisfies_box]
  intro w' _
  exact hφ M w' d

/-- Universal generalization preserves `ValidK`. -/
theorem ValidK.all {φ : Formula P} (hφ : φ.ValidK) : φ.all.ValidK := fun M w d ↦ by
  simp only [KripkeStructure.satisfies_iff, satisfies_all]
  intro d'
  exact hφ M w d'

/-- Every $\mathsf{Q}^1\mathsf{K}$-valid formula is $\mathsf{Q}^1\mathsf{S5}$-valid. -/
theorem ValidK.validS5 {φ : Formula P} (hφ : φ.ValidK) : φ.ValidS5 := fun M w d ↦
  (S5Structure.satisfies_toKripkeStructure M w d φ).mpr (hφ M.toKripkeStructure w d)

/-- Modus ponens preserves `ValidS5`. -/
theorem ValidS5.mp {φ ψ : Formula P} (hφ : φ.ValidS5) (himp : (φ.imp ψ).ValidS5) :
    ψ.ValidS5 := fun M w d ↦ by
  have h1 := hφ M w d
  have h2 := himp M w d
  simp only [S5Structure.satisfies_iff, satisfies_imp] at h2
  exact h2 h1

/-- Necessitation preserves `ValidS5`. -/
theorem ValidS5.box {φ : Formula P} (hφ : φ.ValidS5) : φ.box.ValidS5 := fun M w d ↦ by
  rw [S5Structure.satisfies_box]
  intro w'
  exact hφ M w' d

/-- Universal generalization preserves `ValidS5`. -/
theorem ValidS5.all {φ : Formula P} (hφ : φ.ValidS5) : φ.all.ValidS5 := fun M w d ↦ by
  simp only [S5Structure.satisfies_iff, satisfies_all]
  intro d'
  exact hφ M w d'

/-- Modal axiom $T$ ($\Box \varphi \to \varphi$) is $\mathsf{Q}^1\mathsf{S5}$-valid. -/
theorem ValidS5.axiomT (φ : Formula P) : (φ.box.imp φ).ValidS5 := fun M w d ↦ by
  simp only [S5Structure.satisfies_iff, satisfies_imp, satisfies_box]
  exact fun h ↦ h w trivial

/-- Modal axiom $5$ ($\Diamond \varphi \to \Box \Diamond \varphi$) is
$\mathsf{Q}^1\mathsf{S5}$-valid. -/
theorem ValidS5.axiom5 (φ : Formula P) : (φ.dia.imp φ.dia.box).ValidS5 := fun M w d ↦ by
  simp only [S5Structure.satisfies_iff, satisfies_imp, satisfies_box, satisfies_dia]
  exact fun ⟨w', _, hφ⟩ _ _ ↦ ⟨w', trivial, hφ⟩

/-- Local knowledge-base entailment $K \models_{\mathsf{Q}^1\mathsf{K}} \varphi$: whenever every
sentence in `K` holds across the domain at `w` in `M`, `M.Satisfies w d φ` holds. -/
def KBEntailsK (K : Finset (Formula P)) (φ : Formula P) : Prop :=
  ∀ (M : KripkeStructure.{u, u, u} P) (w : M.W) (d : M.D),
    (∀ ψ ∈ K, M.SatisfiesDomainSentence w ψ) → M.Satisfies w d φ

/-- Definitional expansion of `Formula.KBEntailsK`. -/
lemma kbEntailsK_def (K : Finset (Formula P)) (φ : Formula P) :
    KBEntailsK K φ =
      ∀ (M : KripkeStructure.{u, u, u} P) (w : M.W) (d : M.D),
        (∀ ψ ∈ K, M.SatisfiesDomainSentence w ψ) → M.Satisfies w d φ := rfl

/-- Unfolding characterization of `Formula.KBEntailsK`. -/
@[simp, grind =]
theorem kbEntailsK_iff {K : Finset (Formula P)} {φ : Formula P} :
    KBEntailsK K φ ↔
      ∀ (M : KripkeStructure.{u, u, u} P) (w : M.W) (d : M.D),
        (∀ ψ ∈ K, M.SatisfiesDomainSentence w ψ) → M.Satisfies w d φ := Iff.rfl

/-- Local knowledge-base entailment $K \models_{\mathsf{Q}^1\mathsf{S5}} \varphi$ in
$\mathsf{S5}$-structures. -/
def KBEntailsS5 (K : Finset (Formula P)) (φ : Formula P) : Prop :=
  ∀ (M : S5Structure.{u, u, u} P) (w : M.W) (d : M.D),
    (∀ ψ ∈ K, M.toKripkeStructure.SatisfiesDomainSentence w ψ) → M.Satisfies w d φ

/-- Definitional expansion of `Formula.KBEntailsS5`. -/
lemma kbEntailsS5_def (K : Finset (Formula P)) (φ : Formula P) :
    KBEntailsS5 K φ =
      ∀ (M : S5Structure.{u, u, u} P) (w : M.W) (d : M.D),
        (∀ ψ ∈ K, M.toKripkeStructure.SatisfiesDomainSentence w ψ) → M.Satisfies w d φ := rfl

/-- Unfolding characterization of `Formula.KBEntailsS5`. -/
@[simp, grind =]
theorem kbEntailsS5_iff {K : Finset (Formula P)} {φ : Formula P} :
    KBEntailsS5 K φ ↔
      ∀ (M : S5Structure.{u, u, u} P) (w : M.W) (d : M.D),
        (∀ ψ ∈ K, M.toKripkeStructure.SatisfiesDomainSentence w ψ) → M.Satisfies w d φ := Iff.rfl

/-- Empty knowledge-base $\mathsf{K}$-entailment coincides with $\mathsf{K}$-validity. -/
theorem kbEntailsK_empty_iff (φ : Formula P) : KBEntailsK ∅ φ ↔ φ.ValidK := by
  simp

/-- Empty knowledge-base $\mathsf{S5}$-entailment coincides with $\mathsf{S5}$-validity. -/
theorem kbEntailsS5_empty_iff (φ : Formula P) : KBEntailsS5 ∅ φ ↔ φ.ValidS5 := by
  simp

/-- Deduction reduction for domain-sentence knowledge bases in $\mathsf{Q}^1\mathsf{K}$:
$K \models_{\mathsf{Q}^1\mathsf{K}} \varphi \iff
\models_{\mathsf{Q}^1\mathsf{K}} (\bigwedge_{\psi \in K} \psi) \to \varphi$. -/
theorem kbEntailsK_iff_validK_finsetConj_imp {K : Finset (Formula P)}
    (hK : ∀ ψ ∈ K, ψ.IsDomainSentence) (φ : Formula P) :
    KBEntailsK K φ ↔ ((finsetConj K).imp φ).ValidK := by
  simp only [kbEntailsK_iff, validK_iff, KripkeStructure.satisfies_iff, satisfies_imp,
    satisfies_finsetConj]
  constructor
  · intro h M w d hconj
    apply h M w d
    intro ψ hψ d₀
    exact ((hK ψ hψ).satisfies_iff_of_domain M.rel M.interp w d d₀).mp (hconj ψ hψ)
  · intro h M w d hdom
    exact h M w d fun ψ hψ ↦ hdom ψ hψ d

/-- Deduction reduction for domain-sentence knowledge bases in $\mathsf{Q}^1\mathsf{S5}$:
$K \models_{\mathsf{Q}^1\mathsf{S5}} \varphi \iff
\models_{\mathsf{Q}^1\mathsf{S5}} (\bigwedge_{\psi \in K} \psi) \to \varphi$. -/
theorem kbEntailsS5_iff_validS5_finsetConj_imp {K : Finset (Formula P)}
    (hK : ∀ ψ ∈ K, ψ.IsDomainSentence) (φ : Formula P) :
    KBEntailsS5 K φ ↔ ((finsetConj K).imp φ).ValidS5 := by
  simp only [kbEntailsS5_iff, validS5_iff, S5Structure.satisfies_iff, satisfies_imp,
    satisfies_finsetConj]
  constructor
  · intro h M w d hconj
    apply h M w d
    intro ψ hψ d₀
    exact ((hK ψ hψ).satisfies_iff_of_domain Set.univ M.interp w d d₀).mp (hconj ψ hψ)
  · intro h M w d hdom
    exact h M w d fun ψ hψ ↦ hdom ψ hψ d

end ValidityAndKB

section Witnesses

/-- Non-vacuity witness: there exists a nontrivial $\mathsf{Q}^1\mathsf{K}$-valid formula
over `ℕ`. -/
theorem exists_validK_nontrivial :
    ∃ φ : Formula ℕ, φ ≠ .top ∧ φ.ValidK := by
  refine ⟨(Formula.atom 0).imp (.atom 0), nofun, fun M w d ↦ ?_⟩
  simp

/-- Separation witness: $\Box p_0 \to p_0$ is $\mathsf{Q}^1\mathsf{S5}$-valid but not
$\mathsf{Q}^1\mathsf{K}$-valid. -/
theorem exists_validS5_not_validK :
    ∃ φ : Formula ℕ, φ.ValidS5 ∧ ¬ φ.ValidK := by
  refine ⟨(atom 0).box.imp (atom 0), ValidS5.axiomT (.atom 0), fun h ↦ ?_⟩
  let M : KripkeStructure.{0, 0, 0} ℕ :=
    { W := PUnit
      D := PUnit
      nonemptyW := ⟨PUnit.unit⟩
      nonemptyD := ⟨PUnit.unit⟩
      rel := ∅
      interp := fun _ _ ↦ ∅ }
  have hsat := h M PUnit.unit PUnit.unit
  simp [M] at hsat

/-- Non-tautology witness: atomic formula `atom 0` is not $\mathsf{Q}^1\mathsf{S5}$-valid. -/
theorem exists_not_validS5 : ∃ φ : Formula ℕ, ¬ φ.ValidS5 := by
  refine ⟨.atom 0, fun h ↦ ?_⟩
  let M : S5Structure.{0, 0, 0} ℕ :=
    { W := PUnit
      D := PUnit
      nonemptyW := ⟨PUnit.unit⟩
      nonemptyD := ⟨PUnit.unit⟩
      interp := fun _ _ ↦ ∅ }
  have hsat := h M PUnit.unit PUnit.unit
  simp [M] at hsat

end Witnesses

end Formula

end FirstOrderModal
