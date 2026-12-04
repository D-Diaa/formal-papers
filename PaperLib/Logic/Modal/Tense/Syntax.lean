module

public import PaperLib.Logic.Modal.PathConditions

/-!
# Bidirectional Tense Logic $Kt_\Pi$: Syntax, Path Axioms, Walks, and Semantics

Foundational syntax, path-axiom completion, labelled relational walks, Kripke semantics, and
Hilbert calculus $\mathbf{Kt}_\Pi$ for bidirectional tense logic over path axioms $\Pi$, reusing
`SetRel.PathLetter`, `SetRel.PathRule`, `SetRel.PathGrammar`, `SetRel.letterRel`, `SetRel.wordRel`,
`SetRel.GpcSatisfied`, `SetRel.IsGpcFrame`, and `SetRel.gpcClosure` from
`PaperLib.Logic.Modal.PathConditions`.
-/

public section

namespace PaperLib.TenseLogic

universe u v w w₁ w₂

/-! ### Temporal modalities and modality words -/

/-- Primitive temporal diamond modalities in bidirectional tense logic: forward diamond
$\Diamond_F$ (`fdia`) and past diamond $\Diamond_P$ (`pdia`), backed by `SetRel.PathLetter`. -/
abbrev TenseModality : Type := SetRel.PathLetter

namespace TenseModality

/-- Forward temporal diamond $\Diamond_F$. -/
@[match_pattern] abbrev fdia : TenseModality := SetRel.PathLetter.fwd

/-- Past temporal diamond $\Diamond_P$. -/
@[match_pattern] abbrev pdia : TenseModality := SetRel.PathLetter.bwd

/-- `TenseModality` is nontrivial ($\Diamond_F \neq \Diamond_P$). -/
theorem fdia_ne_pdia : fdia ≠ pdia := by decide

/-- Time-reversal involution on temporal diamond modalities (`fdia ↔ pdia`), delegating to
`SetRel.PathLetter.inv`. -/
abbrev flip : TenseModality → TenseModality := SetRel.PathLetter.inv

/-- Definitional unfolding of `TenseModality.flip`. -/
lemma flip_def (m : TenseModality) :
    m.flip = match m with | .fwd => .bwd | .bwd => .fwd := SetRel.PathLetter.inv_def m

theorem flip_fdia : TenseModality.fdia.flip = .pdia := by rfl
theorem flip_pdia : TenseModality.pdia.flip = .fdia := by rfl
theorem flip_flip (m : TenseModality) : m.flip.flip = m := SetRel.PathLetter.inv_inv m
theorem flip_inj {m₁ m₂ : TenseModality} : m₁.flip = m₂.flip ↔ m₁ = m₂ := SetRel.PathLetter.inv_inj

/-- Bundled involutive equivalence `TenseModality ≃ TenseModality` given by `TenseModality.flip`. -/
def flipEquiv : TenseModality ≃ TenseModality :=
  ⟨flip, flip, SetRel.PathLetter.inv_inv, SetRel.PathLetter.inv_inv⟩

/-- Definitional unfolding of `TenseModality.flipEquiv`. -/
lemma flipEquiv_def :
    flipEquiv = ⟨flip, flip, SetRel.PathLetter.inv_inv, SetRel.PathLetter.inv_inv⟩ := by rfl

@[simp, grind =] theorem flipEquiv_apply (m : TenseModality) : flipEquiv m = m.flip := by rfl
@[simp, grind =] theorem flipEquiv_symm_apply (m : TenseModality) :
    flipEquiv.symm m = m.flip := by rfl

/-- Single-step accessibility relation on `W` induced by modality `m` from `R : W → W → Prop`,
backed by `SetRel.letterRel`. -/
@[expose] def Rel {W : Type w} (R : W → W → Prop) (m : TenseModality) (x y : W) : Prop :=
  (x, y) ∈ SetRel.letterRel {p : W × W | R p.1 p.2} m

/-- Definitional unfolding of `TenseModality.Rel`. -/
lemma rel_def {W : Type w} (R : W → W → Prop) (m : TenseModality) (x y : W) :
    Rel R m x y = ((x, y) ∈ SetRel.letterRel {p : W × W | R p.1 p.2} m) := by rfl

@[simp, grind =] theorem rel_fdia {W : Type w} (R : W → W → Prop) (x y : W) :
    Rel R .fdia x y ↔ R x y := by rfl
@[simp, grind =] theorem rel_pdia {W : Type w} (R : W → W → Prop) (x y : W) :
    Rel R .pdia x y ↔ R y x := by rfl
@[simp, grind =] theorem rel_flip {W : Type w} (R : W → W → Prop) (m : TenseModality)
    (x y : W) : Rel R m.flip x y ↔ Rel R m y x := by cases m <;> rfl

/-- Relational composition along a word `s : List TenseModality` over `R : W → W → Prop`, backed by
`SetRel.wordRel`. -/
@[expose] def PathRel {W : Type w} (R : W → W → Prop) (s : List TenseModality) (x y : W) :
    Prop :=
  (x, y) ∈ SetRel.wordRel {p : W × W | R p.1 p.2} s

/-- Definitional unfolding of `TenseModality.PathRel`. -/
lemma pathRel_def {W : Type w} (R : W → W → Prop) (s : List TenseModality) (x z : W) :
    PathRel R s x z = ((x, z) ∈ SetRel.wordRel {p : W × W | R p.1 p.2} s) := by rfl

@[simp, grind =] theorem pathRel_nil {W : Type w} (R : W → W → Prop) (x z : W) :
    PathRel R [] x z ↔ x = z := by simp [PathRel]
@[simp, grind =] theorem pathRel_cons {W : Type w} (R : W → W → Prop) (m : TenseModality)
    (s : List TenseModality) (x z : W) :
    PathRel R (m :: s) x z ↔ ∃ y, Rel R m x y ∧ PathRel R s y z := by rfl
@[grind =] theorem pathRel_singleton {W : Type w} (R : W → W → Prop) (m : TenseModality)
    (x z : W) : PathRel R [m] x z ↔ Rel R m x z := by simp [PathRel, Rel]

@[simp, grind =] theorem pathRel_append {W : Type w} (R : W → W → Prop)
    (s₁ s₂ : List TenseModality) (x z : W) :
    PathRel R (s₁ ++ s₂) x z ↔ ∃ y, PathRel R s₁ x y ∧ PathRel R s₂ y z := by
  rw [PathRel, SetRel.wordRel_append]; rfl

@[simp, grind =] theorem pathRel_reverse {W : Type w} (R : W → W → Prop)
    (s : List TenseModality) (x z : W) :
    PathRel R (s.map flip).reverse z x ↔ PathRel R s x z := by
  rw [PathRel]
  change (z, x) ∈ SetRel.wordRel {p : W × W | R p.1 p.2} (SetRel.PathWord.converse s) ↔ _
  rw [SetRel.wordRel_converse]; rfl

end TenseModality

/-! ### Negation-normal-form tense formulas -/

/-- Formulas of bidirectional tense logic over propositional variables `V : Type u` in negation
normal form (NNF), where negation is pushed inward to atomic literals `atom` and `negAtom`. -/
inductive TenseFormula (V : Type u) : Type u
  /-- Positive atomic proposition $v$. -/ | atom (v : V) : TenseFormula V
  /-- Negated atomic proposition $\neg v$. -/ | negAtom (v : V) : TenseFormula V
  /-- Verum $\top$. -/ | top : TenseFormula V
  /-- Falsum $\bot$. -/ | bot : TenseFormula V
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : TenseFormula V) : TenseFormula V
  /-- Disjunction $\varphi \lor \psi$. -/ | or (φ ψ : TenseFormula V) : TenseFormula V
  /-- Future necessity $\Box_F \varphi$. -/ | fbox (φ : TenseFormula V) : TenseFormula V
  /-- Future possibility $\Diamond_F \varphi$. -/ | fdia (φ : TenseFormula V) : TenseFormula V
  /-- Past necessity $\Box_P \varphi$. -/ | pbox (φ : TenseFormula V) : TenseFormula V
  /-- Past possibility $\Diamond_P \varphi$. -/ | pdia (φ : TenseFormula V) : TenseFormula V
  deriving DecidableEq, Repr

namespace TenseFormula

/-- Default formula $\top$ in `TenseFormula V`. -/
instance instInhabited (V : Type u) : Inhabited (TenseFormula V) := ⟨.top⟩

/-- `TenseFormula V` is nontrivial ($\top \neq \bot$). -/
instance instNontrivial (V : Type u) : Nontrivial (TenseFormula V) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

section Operations

variable {V : Type u}

/-- Dual negation on negation-normal-form tense formulas, pushing negation through every
connective and temporal modality. -/
@[expose] def neg : TenseFormula V → TenseFormula V
  | .atom v => .negAtom v | .negAtom v => .atom v | .top => .bot | .bot => .top
  | .and φ ψ => .or φ.neg ψ.neg | .or φ ψ => .and φ.neg ψ.neg
  | .fbox φ => .fdia φ.neg | .fdia φ => .fbox φ.neg
  | .pbox φ => .pdia φ.neg | .pdia φ => .pbox φ.neg
/-- Definitional unfolding of `TenseFormula.neg`. -/
lemma neg_def (φ : TenseFormula V) :
    φ.neg = match φ with
      | .atom v => .negAtom v | .negAtom v => .atom v | .top => .bot | .bot => .top
      | .and ψ χ => .or ψ.neg χ.neg | .or ψ χ => .and ψ.neg χ.neg
      | .fbox ψ => .fdia ψ.neg | .fdia ψ => .fbox ψ.neg
      | .pbox ψ => .pdia ψ.neg | .pdia ψ => .pbox ψ.neg := by cases φ <;> rfl
@[simp, grind =] theorem neg_atom (v : V) : (atom v).neg = negAtom v := by rfl
@[simp, grind =] theorem neg_negAtom (v : V) : (negAtom v).neg = atom v := by rfl
@[simp, grind =] theorem neg_top : (top : TenseFormula V).neg = bot := by rfl
@[simp, grind =] theorem neg_bot : (bot : TenseFormula V).neg = top := by rfl
@[simp, grind =] theorem neg_and (φ ψ : TenseFormula V) : (φ.and ψ).neg = φ.neg.or ψ.neg := by rfl
@[simp, grind =] theorem neg_or (φ ψ : TenseFormula V) : (φ.or ψ).neg = φ.neg.and ψ.neg := by rfl
@[simp, grind =] theorem neg_fbox (φ : TenseFormula V) : φ.fbox.neg = φ.neg.fdia := by rfl
@[simp, grind =] theorem neg_fdia (φ : TenseFormula V) : φ.fdia.neg = φ.neg.fbox := by rfl
@[simp, grind =] theorem neg_pbox (φ : TenseFormula V) : φ.pbox.neg = φ.neg.pdia := by rfl
@[simp, grind =] theorem neg_pdia (φ : TenseFormula V) : φ.pdia.neg = φ.neg.pbox := by rfl
@[simp, grind =] theorem neg_neg (φ : TenseFormula V) : φ.neg.neg = φ := by
  induction φ <;> simp_all
@[simp, grind =] theorem neg_inj {φ ψ : TenseFormula V} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ by simpa using congrArg neg h, fun h ↦ h ▸ rfl⟩

/-- Classical implication $\varphi \to \psi$ in NNF, defined as $\neg \varphi \lor \psi$. -/
@[expose] def imp (φ ψ : TenseFormula V) : TenseFormula V := φ.neg.or ψ
/-- Definitional unfolding of `TenseFormula.imp`. -/
lemma imp_def (φ ψ : TenseFormula V) : φ.imp ψ = φ.neg.or ψ := by rfl
@[simp, grind =] theorem neg_imp (φ ψ : TenseFormula V) : (φ.imp ψ).neg = φ.and ψ.neg := by
  rw [imp_def, neg_or, neg_neg]

/-- Strictly positive structural size of a tense formula, invariant under `neg`. -/
def size : TenseFormula V → ℕ
  | .atom _ => 1 | .negAtom _ => 1 | .top => 1 | .bot => 1
  | .and φ ψ => φ.size + ψ.size + 1 | .or φ ψ => φ.size + ψ.size + 1
  | .fbox φ => φ.size + 1 | .fdia φ => φ.size + 1
  | .pbox φ => φ.size + 1 | .pdia φ => φ.size + 1
/-- Definitional unfolding of `TenseFormula.size`. -/
lemma size_def (φ : TenseFormula V) :
    φ.size = match φ with
      | .atom _ => 1 | .negAtom _ => 1 | .top => 1 | .bot => 1
      | .and ψ χ => ψ.size + χ.size + 1 | .or ψ χ => ψ.size + χ.size + 1
      | .fbox ψ => ψ.size + 1 | .fdia ψ => ψ.size + 1
      | .pbox ψ => ψ.size + 1 | .pdia ψ => ψ.size + 1 := by cases φ <;> rfl
@[simp, grind =] theorem size_atom (v : V) : (atom v).size = 1 := by rfl
@[simp, grind =] theorem size_negAtom (v : V) : (negAtom v).size = 1 := by rfl
@[simp, grind =] theorem size_top : (top : TenseFormula V).size = 1 := by rfl
@[simp, grind =] theorem size_bot : (bot : TenseFormula V).size = 1 := by rfl
@[simp, grind =] theorem size_and (φ ψ : TenseFormula V) :
    (φ.and ψ).size = φ.size + ψ.size + 1 := by rfl
@[simp, grind =] theorem size_or (φ ψ : TenseFormula V) :
    (φ.or ψ).size = φ.size + ψ.size + 1 := by rfl
@[simp, grind =] theorem size_fbox (φ : TenseFormula V) : φ.fbox.size = φ.size + 1 := by rfl
@[simp, grind =] theorem size_fdia (φ : TenseFormula V) : φ.fdia.size = φ.size + 1 := by rfl
@[simp, grind =] theorem size_pbox (φ : TenseFormula V) : φ.pbox.size = φ.size + 1 := by rfl
@[simp, grind =] theorem size_pdia (φ : TenseFormula V) : φ.pdia.size = φ.size + 1 := by rfl
/-- Every tense formula has strictly positive structural size `1 ≤ φ.size`. -/
theorem size_pos (φ : TenseFormula V) : 1 ≤ φ.size := by
  induction φ <;> simp only [size_atom, size_negAtom, size_top, size_bot, size_and, size_or,
    size_fbox, size_fdia, size_pbox, size_pdia] <;> omega
@[simp, grind =] theorem size_neg (φ : TenseFormula V) : φ.neg.size = φ.size := by
  induction φ <;> simp [*]
@[simp, grind =] theorem size_imp (φ ψ : TenseFormula V) :
    (φ.imp ψ).size = φ.size + ψ.size + 1 := by rw [imp_def, size_or, size_neg]

/-- Set of propositional variables occurring in a tense formula `φ`. -/
def varSet : TenseFormula V → Set V
  | .atom v => {v} | .negAtom v => {v} | .top => ∅ | .bot => ∅
  | .and φ ψ => φ.varSet ∪ ψ.varSet | .or φ ψ => φ.varSet ∪ ψ.varSet
  | .fbox φ => φ.varSet | .fdia φ => φ.varSet
  | .pbox φ => φ.varSet | .pdia φ => φ.varSet
/-- Definitional unfolding of `TenseFormula.varSet`. -/
lemma varSet_def (φ : TenseFormula V) :
    φ.varSet = match φ with
      | .atom v => {v} | .negAtom v => {v} | .top => ∅ | .bot => ∅
      | .and ψ χ => ψ.varSet ∪ χ.varSet | .or ψ χ => ψ.varSet ∪ χ.varSet
      | .fbox ψ => ψ.varSet | .fdia ψ => ψ.varSet
      | .pbox ψ => ψ.varSet | .pdia ψ => ψ.varSet := by cases φ <;> rfl
@[simp, grind =] theorem varSet_atom (v : V) : (atom v).varSet = {v} := by rfl
@[simp, grind =] theorem varSet_negAtom (v : V) : (negAtom v).varSet = {v} := by rfl
@[simp, grind =] theorem varSet_top : (top : TenseFormula V).varSet = ∅ := by rfl
@[simp, grind =] theorem varSet_bot : (bot : TenseFormula V).varSet = ∅ := by rfl
@[simp, grind =] theorem varSet_and (φ ψ : TenseFormula V) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := by rfl
@[simp, grind =] theorem varSet_or (φ ψ : TenseFormula V) :
    (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := by rfl
@[simp, grind =] theorem varSet_fbox (φ : TenseFormula V) : φ.fbox.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_fdia (φ : TenseFormula V) : φ.fdia.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_pbox (φ : TenseFormula V) : φ.pbox.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_pdia (φ : TenseFormula V) : φ.pdia.varSet = φ.varSet := by rfl
@[simp, grind =] theorem varSet_neg (φ : TenseFormula V) : φ.neg.varSet = φ.varSet := by
  induction φ <;> simp [*]
@[simp, grind =] theorem varSet_imp (φ ψ : TenseFormula V) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := by rw [imp_def, varSet_or, varSet_neg]

/-- Finite list disjunction: `[] ↦ .bot`, `[A] ↦ A`,
`A :: B :: rest ↦ A.or (disjList (B :: rest))`. -/
def disjList : List (TenseFormula V) → TenseFormula V
  | [] => .bot | [A] => A | A :: B :: rest => A.or (disjList (B :: rest))
/-- Definitional unfolding of `TenseFormula.disjList`. -/
lemma disjList_def (L : List (TenseFormula V)) :
    disjList L = match L with
      | [] => .bot | [A] => A | A :: B :: rest => A.or (disjList (B :: rest)) := by
  cases L with | nil => rfl | cons _ tl => cases tl <;> rfl
@[simp, grind =] theorem disjList_nil : disjList ([] : List (TenseFormula V)) = .bot := by rfl
@[simp, grind =] theorem disjList_singleton (A : TenseFormula V) : disjList [A] = A := by rfl
@[simp, grind =] theorem disjList_cons_cons (A B : TenseFormula V) (rest : List (TenseFormula V)) :
    disjList (A :: B :: rest) = A.or (disjList (B :: rest)) := by rfl

/-- Finite list conjunction: `[] ↦ .top`, `[A] ↦ A`,
`A :: B :: rest ↦ A.and (conjList (B :: rest))`. -/
@[expose] def conjList : List (TenseFormula V) → TenseFormula V
  | [] => .top | [A] => A | A :: B :: rest => A.and (conjList (B :: rest))
/-- Definitional unfolding of `TenseFormula.conjList`. -/
lemma conjList_def (L : List (TenseFormula V)) :
    conjList L = match L with
      | [] => .top | [A] => A | A :: B :: rest => A.and (conjList (B :: rest)) := by
  cases L with | nil => rfl | cons _ tl => cases tl <;> rfl
@[simp, grind =] theorem conjList_nil : conjList ([] : List (TenseFormula V)) = .top := by rfl
@[simp, grind =] theorem conjList_singleton (A : TenseFormula V) : conjList [A] = A := by rfl
@[simp, grind =] theorem conjList_cons_cons (A B : TenseFormula V) (rest : List (TenseFormula V)) :
    conjList (A :: B :: rest) = A.and (conjList (B :: rest)) := by rfl

@[simp, grind =] theorem neg_disjList : ∀ L : List (TenseFormula V),
    (disjList L).neg = conjList (L.map neg)
  | [] => rfl | [A] => rfl | A :: B :: rest => by simpa using neg_disjList (B :: rest)
@[simp, grind =] theorem neg_conjList : ∀ L : List (TenseFormula V),
    (conjList L).neg = disjList (L.map neg)
  | [] => rfl | [A] => rfl | A :: B :: rest => by simpa using neg_conjList (B :: rest)
@[simp, grind =] theorem varSet_disjList : ∀ L : List (TenseFormula V),
    (disjList L).varSet = ⋃ φ ∈ L, φ.varSet
  | [] => by ext v; simp | [A] => by ext v; simp
  | A :: B :: rest => by
    rw [disjList_cons_cons, varSet_or, varSet_disjList (B :: rest)]; ext v; simp
@[simp, grind =] theorem varSet_conjList : ∀ L : List (TenseFormula V),
    (conjList L).varSet = ⋃ φ ∈ L, φ.varSet
  | [] => by ext v; simp | [A] => by ext v; simp
  | A :: B :: rest => by
    rw [conjList_cons_cons, varSet_and, varSet_conjList (B :: rest)]; ext v; simp

end Operations

end TenseFormula

namespace TenseModality

variable {V : Type u}

/-- Apply a temporal diamond modality `m` to a formula `φ` (`.fdia φ` or `.pdia φ`). -/
@[expose] def toFormula (m : TenseModality) (φ : TenseFormula V) : TenseFormula V :=
  match m with | .fdia => .fdia φ | .pdia => .pdia φ
/-- Definitional unfolding of `TenseModality.toFormula`. -/
lemma toFormula_def (m : TenseModality) (φ : TenseFormula V) :
    m.toFormula φ = match m with | .fdia => .fdia φ | .pdia => .pdia φ := by rfl
@[simp, grind =] theorem toFormula_fdia (φ : TenseFormula V) :
    TenseModality.fdia.toFormula φ = .fdia φ := by rfl
@[simp, grind =] theorem toFormula_pdia (φ : TenseFormula V) :
    TenseModality.pdia.toFormula φ = .pdia φ := by rfl

/-- Apply the dual temporal box modality corresponding to `m` to `φ` (`.fbox φ` or `.pbox φ`). -/
@[expose] def toBox (m : TenseModality) (φ : TenseFormula V) : TenseFormula V :=
  match m with | .fdia => .fbox φ | .pdia => .pbox φ
/-- Definitional unfolding of `TenseModality.toBox`. -/
lemma toBox_def (m : TenseModality) (φ : TenseFormula V) :
    m.toBox φ = match m with | .fdia => .fbox φ | .pdia => .pbox φ := by rfl
@[simp, grind =] theorem toBox_fdia (φ : TenseFormula V) :
    TenseModality.fdia.toBox φ = .fbox φ := by rfl
@[simp, grind =] theorem toBox_pdia (φ : TenseFormula V) :
    TenseModality.pdia.toBox φ = .pbox φ := by rfl
@[simp, grind =] theorem neg_toFormula (m : TenseModality) (φ : TenseFormula V) :
    (m.toFormula φ).neg = m.toBox φ.neg := by cases m <;> rfl
@[simp, grind =] theorem neg_toBox (m : TenseModality) (φ : TenseFormula V) :
    (m.toBox φ).neg = m.toFormula φ.neg := by cases m <;> rfl

/-- Iterated diamond prefix $\Diamond_{s_1} \cdots \Diamond_{s_n} \varphi$ along `s`. -/
@[expose] def prefixDia (s : List TenseModality) (φ : TenseFormula V) : TenseFormula V :=
  s.foldr toFormula φ
/-- Definitional unfolding of `TenseModality.prefixDia`. -/
lemma prefixDia_def (s : List TenseModality) (φ : TenseFormula V) :
    prefixDia s φ = s.foldr toFormula φ := by rfl
@[simp, grind =] theorem prefixDia_nil (φ : TenseFormula V) : prefixDia [] φ = φ := by rfl
@[simp, grind =] theorem prefixDia_cons (m : TenseModality) (s : List TenseModality)
    (φ : TenseFormula V) : prefixDia (m :: s) φ = m.toFormula (prefixDia s φ) := by rfl
@[simp, grind =] theorem prefixDia_append (s₁ s₂ : List TenseModality) (φ : TenseFormula V) :
    prefixDia (s₁ ++ s₂) φ = prefixDia s₁ (prefixDia s₂ φ) := by induction s₁ <;> simp [*]

/-- Iterated box prefix $\Box_{s_1} \cdots \Box_{s_n} \varphi$ along `s`. -/
@[expose] def prefixBox (s : List TenseModality) (φ : TenseFormula V) : TenseFormula V :=
  s.foldr toBox φ
/-- Definitional unfolding of `TenseModality.prefixBox`. -/
lemma prefixBox_def (s : List TenseModality) (φ : TenseFormula V) :
    prefixBox s φ = s.foldr toBox φ := by rfl
@[simp, grind =] theorem prefixBox_nil (φ : TenseFormula V) : prefixBox [] φ = φ := by rfl
@[simp, grind =] theorem prefixBox_cons (m : TenseModality) (s : List TenseModality)
    (φ : TenseFormula V) : prefixBox (m :: s) φ = m.toBox (prefixBox s φ) := by rfl
@[simp, grind =] theorem prefixBox_append (s₁ s₂ : List TenseModality) (φ : TenseFormula V) :
    prefixBox (s₁ ++ s₂) φ = prefixBox s₁ (prefixBox s₂ φ) := by induction s₁ <;> simp [*]
@[simp, grind =] theorem neg_prefixDia (s : List TenseModality) (φ : TenseFormula V) :
    (prefixDia s φ).neg = prefixBox s φ.neg := by induction s <;> simp [*]
@[simp, grind =] theorem neg_prefixBox (s : List TenseModality) (φ : TenseFormula V) :
    (prefixBox s φ).neg = prefixDia s φ.neg := by induction s <;> simp [*]

end TenseModality

/-! ### Path axioms and completion -/

/-- A path axiom $\Diamond_{F_1} \cdots \Diamond_{F_n} p \to \Diamond_F p$ in bidirectional
tense logic, backed by `SetRel.PathRule` (`lhs` is the consequent modality $F$ and `rhs` is the
antecedent modality word $F_1 \cdots F_n$). -/
abbrev PathAxiom : Type := SetRel.PathRule

namespace PathAxiom

/-- Time-reversal (converse) of a path axiom: flips consequent `lhs` and reverses/flips antecedent
`rhs`, delegating to `SetRel.PathRule.converse`. -/
abbrev inv : PathAxiom → PathAxiom := SetRel.PathRule.converse

/-- Definitional unfolding of `PathAxiom.inv`. -/
lemma inv_def (F : PathAxiom) :
    F.inv = ⟨TenseModality.flip F.lhs, (F.rhs.map TenseModality.flip).reverse⟩ :=
  SetRel.PathRule.converse_def F

theorem inv_lhs (F : PathAxiom) : F.inv.lhs = TenseModality.flip F.lhs := by rfl
theorem inv_rhs (F : PathAxiom) : F.inv.rhs = (F.rhs.map TenseModality.flip).reverse := by rfl
theorem inv_inv (F : PathAxiom) : F.inv.inv = F := SetRel.PathRule.converse_converse F
@[simp, grind =] theorem inv_inj {F G : PathAxiom} : F.inv = G.inv ↔ F = G :=
  ⟨fun h ↦ by simpa using congrArg inv h, fun h ↦ h ▸ rfl⟩

section Formulas

variable {V : Type u}

/-- Schematic tense formula $\Diamond_{F_1} \cdots \Diamond_{F_n} \varphi \to \Diamond_F \varphi$
for an arbitrary formula `φ : TenseFormula V`. -/
@[expose] def toSchema (F : PathAxiom) (φ : TenseFormula V) : TenseFormula V :=
  (TenseModality.prefixDia F.rhs φ).imp (TenseModality.toFormula F.lhs φ)

/-- Definitional unfolding of `PathAxiom.toSchema`. -/
lemma toSchema_def (F : PathAxiom) (φ : TenseFormula V) :
    F.toSchema φ = (TenseModality.prefixDia F.rhs φ).imp (TenseModality.toFormula F.lhs φ) := by rfl

/-- Atomic tense formula $\Diamond_{F_1} \cdots \Diamond_{F_n} v \to \Diamond_F v$ representing
path axiom `F` on variable `v : V`. -/
def toFormula (F : PathAxiom) (v : V) : TenseFormula V := F.toSchema (.atom v)

/-- Definitional unfolding of `PathAxiom.toFormula`. -/
lemma toFormula_def (F : PathAxiom) (v : V) :
    F.toFormula v =
      (TenseModality.prefixDia F.rhs (.atom v)).imp (TenseModality.toFormula F.lhs (.atom v)) :=
        by rfl

@[simp, grind =] theorem toSchema_atom (F : PathAxiom) (v : V) :
    F.toSchema (.atom v) = F.toFormula v := by rfl

end Formulas

/-- Index-based composition `F.composeAt G i`: when `G.rhs[i]? = some F.lhs`, replaces index `i`
of `G.rhs` with `F.rhs`. -/
def composeAt (F G : PathAxiom) (i : ℕ) : Option PathAxiom :=
  if G.rhs[i]? = some F.lhs then
    some ⟨G.lhs, G.rhs.take i ++ F.rhs ++ G.rhs.drop (i + 1)⟩
  else none

/-- Definitional unfolding of `PathAxiom.composeAt`. -/
lemma composeAt_def (F G : PathAxiom) (i : ℕ) :
    F.composeAt G i =
      if G.rhs[i]? = some F.lhs then
        some ⟨G.lhs, G.rhs.take i ++ F.rhs ++ G.rhs.drop (i + 1)⟩
      else none := by rfl

@[simp, grind =] theorem composeAt_eq_none_iff (F G : PathAxiom) (i : ℕ) :
    F.composeAt G i = none ↔ G.rhs[i]? ≠ some F.lhs := by
  rw [composeAt_def]; split_ifs with h <;> simp [h]

/-- Characterization of `F.composeAt G i = some H` in terms of list splitting. -/
theorem composeAt_eq_some_iff (F G H : PathAxiom) (i : ℕ) :
    F.composeAt G i = some H ↔
      ∃ u v, u.length = i ∧ G.rhs = u ++ [F.lhs] ++ v ∧ H = ⟨G.lhs, u ++ F.rhs ++ v⟩ := by
  rw [composeAt_def]; split_ifs with hget
  · constructor
    · intro hsome; injection hsome with hH
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp hget
      refine ⟨G.rhs.take i, G.rhs.drop (i + 1), List.length_take_of_le (Nat.le_of_lt hi),
        ?_, hH.symm⟩
      have hdrop : G.rhs.drop i = G.rhs[i] :: G.rhs.drop (i + 1) := List.drop_eq_getElem_cons hi
      rw [List.append_assoc, List.singleton_append, ← hl, ← hdrop, List.take_append_drop]
    · rintro ⟨u, v, rfl, hGrhs, rfl⟩
      congr 1; ext1 <;> simp [hGrhs, List.append_assoc]
  · exact ⟨fun h ↦ by contradiction,
      fun ⟨u, v, hu, hGrhs, _⟩ ↦ False.elim (hget (by subst hu; simp [hGrhs, List.append_assoc]))⟩

/-- Relational composition predicate `IsComposition F G H`: `H` has consequent `G.lhs` and its
antecedent `H.rhs` arises from `G.rhs` by rewriting one occurrence of `F.lhs` to `F.rhs` via
`SetRel.PathGrammar.Step {F}`. -/
def IsComposition (F G H : PathAxiom) : Prop :=
  H.lhs = G.lhs ∧ SetRel.PathGrammar.Step {F} G.rhs H.rhs

/-- Definitional unfolding of `PathAxiom.IsComposition`. -/
lemma isComposition_def (F G H : PathAxiom) :
    IsComposition F G H = (H.lhs = G.lhs ∧ SetRel.PathGrammar.Step {F} G.rhs H.rhs) := by rfl

/-- List-splitting characterization of `PathAxiom.IsComposition`. -/
theorem isComposition_iff (F G H : PathAxiom) :
    IsComposition F G H ↔
      ∃ u v : List TenseModality, G.rhs = u ++ [F.lhs] ++ v ∧ H = ⟨G.lhs, u ++ F.rhs ++ v⟩ := by
  rw [isComposition_def, SetRel.PathGrammar.step_iff]
  constructor
  · rintro ⟨hHlhs, u, v, r, hr, hGrhs, hHrhs⟩
    rw [Set.mem_singleton_iff] at hr; subst hr
    exact ⟨u, v, hGrhs, SetRel.PathRule.ext hHlhs hHrhs⟩
  · rintro ⟨u, v, hGrhs, rfl⟩; exact ⟨rfl, u, v, F, rfl, hGrhs, rfl⟩

/-- `IsComposition F G H` holds if and only if `F.composeAt G i = some H` for some `i`. -/
theorem isComposition_iff_exists_composeAt (F G H : PathAxiom) :
    IsComposition F G H ↔ ∃ i, F.composeAt G i = some H := by
  rw [isComposition_iff]; constructor
  · rintro ⟨u, v, hGrhs, rfl⟩
    exact ⟨u.length, (composeAt_eq_some_iff F G _ u.length).mpr ⟨u, v, rfl, hGrhs, rfl⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨u, v, -, hGrhs, rfl⟩ := (composeAt_eq_some_iff F G H i).mp hi
    exact ⟨u, v, hGrhs, rfl⟩

/-- If `F.composeAt G i = some H`, then `IsComposition F G H`. -/
theorem isComposition_of_composeAt {F G H : PathAxiom} {i : ℕ} (h : F.composeAt G i = some H) :
    IsComposition F G H := (isComposition_iff_exists_composeAt F G H).mpr ⟨i, h⟩

/-- Composition of path axioms is equivariant under converse `PathAxiom.inv`. -/
theorem isComposition_inv {F G H : PathAxiom} (h : IsComposition F G H) :
    IsComposition F.inv G.inv H.inv := by
  obtain ⟨u, v, hGrhs, rfl⟩ := (isComposition_iff F G H).mp h
  refine (isComposition_iff F.inv G.inv _).mpr
    ⟨SetRel.PathWord.converse v, SetRel.PathWord.converse u, ?_, ?_⟩
  · simp [hGrhs, List.append_assoc]
  · ext1 <;> simp [List.append_assoc]

/-- Canonical generalized path condition word in `SetRel.PathWord` representing a path axiom `F`:
`F.rhs` when `F.lhs = .fdia`, and `SetRel.PathWord.converse F.rhs` when `F.lhs = .pdia`. -/
def toGpcWord (F : PathAxiom) : SetRel.PathWord :=
  match F.lhs with
  | .fwd => F.rhs
  | .bwd => SetRel.PathWord.converse F.rhs

/-- Definitional unfolding of `PathAxiom.toGpcWord`. -/
lemma toGpcWord_def (F : PathAxiom) :
    F.toGpcWord = match F.lhs with
      | .fwd => F.rhs | .bwd => SetRel.PathWord.converse F.rhs := by rfl

@[simp, grind =] theorem toGpcWord_fdia (s : List TenseModality) : toGpcWord ⟨.fwd, s⟩ = s := by rfl
@[simp, grind =] theorem toGpcWord_pdia (s : List TenseModality) :
    toGpcWord ⟨.bwd, s⟩ = SetRel.PathWord.converse s := by rfl
@[simp, grind =] theorem toGpcWord_inv (F : PathAxiom) : F.inv.toGpcWord = F.toGpcWord := by
  rcases F with ⟨m, s⟩; cases m <;> simp [toGpcWord]

/-- Path grammar $\mathcal{G}(\Pi)$ associated with a set of path axioms `Π`, delegating to
`SetRel.PathGrammar.ofGpcSet (toGpcWord '' Π)`. -/
def toPathGrammar («Π» : Set PathAxiom) : SetRel.PathGrammar :=
  SetRel.PathGrammar.ofGpcSet (toGpcWord '' «Π»)

/-- Definitional unfolding of `PathAxiom.toPathGrammar`. -/
lemma toPathGrammar_def («Π» : Set PathAxiom) :
    toPathGrammar «Π» = SetRel.PathGrammar.ofGpcSet (toGpcWord '' «Π») := by rfl

/-- Membership in `toPathGrammar Π` holds iff either `r ∈ Π` or `r.inv ∈ Π`. -/
@[simp, grind =] theorem mem_toPathGrammar_iff («Π» : Set PathAxiom) (r : PathAxiom) :
    r ∈ toPathGrammar «Π» ↔ r ∈ «Π» ∨ r.inv ∈ «Π» := by
  rw [toPathGrammar_def, SetRel.PathGrammar.mem_ofGpcSet_iff]; constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, hr⟩
    rw [SetRel.PathGrammar.mem_gpc_iff] at hr
    rcases F with ⟨m, s⟩; cases m
    · rcases hr with rfl | rfl
      · exact Or.inl hF
      · exact Or.inr (by simpa [inv, SetRel.PathRule.converse_def, toGpcWord] using hF)
    · rcases hr with rfl | rfl
      · exact Or.inr (by simpa [inv, SetRel.PathRule.converse_def, toGpcWord] using hF)
      · exact Or.inl (by simpa [toGpcWord] using hF)
  · rintro (hr | hrinv)
    · refine ⟨r.toGpcWord, ⟨r, hr, rfl⟩, ?_⟩
      rcases r with ⟨m, s⟩; cases m <;> simp [toGpcWord]
    · refine ⟨r.inv.toGpcWord, ⟨r.inv, hrinv, rfl⟩, ?_⟩
      rcases r with ⟨m, s⟩; cases m <;> simp [inv, SetRel.PathRule.converse_def, toGpcWord]

@[gcongr] theorem toPathGrammar_mono {«Π₁» «Π₂» : Set PathAxiom} (h : «Π₁» ⊆ «Π₂») :
    toPathGrammar «Π₁» ⊆ toPathGrammar «Π₂» :=
  SetRel.PathGrammar.ofGpcSet_mono (Set.image_mono h)

/-- Symmetric closure property of `toPathGrammar Π`. -/
theorem isSymm_toPathGrammar («Π» : Set PathAxiom) : (toPathGrammar «Π»).IsSymm :=
  SetRel.PathGrammar.isSymm_ofGpcSet (toGpcWord '' «Π»)

/-- Grammar-theoretic completion `PathAxiom.Completion Π F` of a path-axiom set `Π`, defined as
`(toPathGrammar Π).Derives [F.lhs] F.rhs`. -/
def Completion («Π» : Set PathAxiom) (F : PathAxiom) : Prop :=
  (toPathGrammar «Π»).Derives [F.lhs] F.rhs

/-- Definitional unfolding of `PathAxiom.Completion`. -/
lemma completion_def («Π» : Set PathAxiom) (F : PathAxiom) :
    Completion «Π» F = (toPathGrammar «Π»).Derives [F.lhs] F.rhs := by rfl

/-- Characterization of `PathAxiom.Completion` in terms of `SetRel.PathGrammar.Derives`. -/
theorem completion_iff_derives («Π» : Set PathAxiom) (F : PathAxiom) :
    Completion «Π» F ↔ (toPathGrammar «Π»).Derives [F.lhs] F.rhs := by rfl

/-- Every axiom in `Π` belongs to `Completion Π`. -/
theorem Completion.mem {«Π» : Set PathAxiom} {F : PathAxiom} (h : F ∈ «Π») : Completion «Π» F :=
  Relation.ReflTransGen.single
    (SetRel.PathGrammar.step_of_mem ((mem_toPathGrammar_iff «Π» F).mpr (Or.inl h)))

/-- The converse of every axiom in `Π` belongs to `Completion Π`. -/
theorem Completion.mem_inv {«Π» : Set PathAxiom} {F : PathAxiom} (h : F ∈ «Π») :
    Completion «Π» F.inv :=
  Relation.ReflTransGen.single (SetRel.PathGrammar.step_of_mem
    ((mem_toPathGrammar_iff «Π» F.inv).mpr (Or.inr (by simpa using h))))

/-- Single-modality identity axiom $\Diamond_m p \to \Diamond_m p$ belongs to `Completion Π`. -/
theorem Completion.id («Π» : Set PathAxiom) (m : TenseModality) : Completion «Π» ⟨m, [m]⟩ :=
  Relation.ReflTransGen.refl

/-- Forward identity axiom $\Diamond_F p \to \Diamond_F p$. -/
theorem Completion.id_fdia {«Π» : Set PathAxiom} : Completion «Π» ⟨.fwd, [.fwd]⟩ :=
  Completion.id «Π» .fwd

/-- Past identity axiom $\Diamond_P p \to \Diamond_P p$. -/
theorem Completion.id_pdia {«Π» : Set PathAxiom} : Completion «Π» ⟨.bwd, [.bwd]⟩ :=
  Completion.id «Π» .bwd

/-- Closure under path-axiom composition. -/
theorem Completion.comp {«Π» : Set PathAxiom} {F G H : PathAxiom} (hF : Completion «Π» F)
    (hG : Completion «Π» G) (hcomp : IsComposition F G H) : Completion «Π» H := by
  obtain ⟨u, v, hGrhs, rfl⟩ := (isComposition_iff F G H).mp hcomp
  have hstep : (toPathGrammar «Π»).Derives (u ++ [F.lhs] ++ v) (u ++ F.rhs ++ v) :=
    (hF.append_left u).append_right v
  rw [← hGrhs] at hstep; exact hG.trans hstep

/-- Induction principle for `PathAxiom.Completion`, recovering generation by generators,
converses, single-letter identities, and composition from `SetRel.PathGrammar.Derives`. -/
@[induction_eliminator]
theorem Completion.ind {«Π» : Set PathAxiom}
    {motive : ∀ (F : PathAxiom), Completion «Π» F → Prop}
    (mem : ∀ {F : PathAxiom} (h : F ∈ «Π»), motive F (.mem h))
    (mem_inv : ∀ {F : PathAxiom} (h : F ∈ «Π»), motive F.inv (.mem_inv h))
    (id_fdia : motive ⟨.fwd, [.fwd]⟩ .id_fdia)
    (id_pdia : motive ⟨.bwd, [.bwd]⟩ .id_pdia)
    (comp : ∀ {F G H : PathAxiom} (hF : Completion «Π» F) (hG : Completion «Π» G)
      (hcomp : IsComposition F G H), motive F hF → motive G hG → motive H (hF.comp hG hcomp))
    {F : PathAxiom} (h : Completion «Π» F) : motive F h := by
  rcases F with ⟨m, γ⟩
  have h' : (toPathGrammar «Π»).Derives [m] γ := h
  induction h' with
  | refl => cases m <;> [exact id_fdia; exact id_pdia]
  | @tail β γ hβγ hstep ih =>
    obtain ⟨ρ, τ, r, hr, rfl, rfl⟩ := hstep
    have hCr : Completion «Π» r := Relation.ReflTransGen.single (SetRel.PathGrammar.step_of_mem hr)
    have hCβ : Completion «Π» ⟨m, ρ ++ [r.lhs] ++ τ⟩ := hβγ
    have hcomp : IsComposition r ⟨m, ρ ++ [r.lhs] ++ τ⟩ ⟨m, ρ ++ r.rhs ++ τ⟩ :=
      (isComposition_iff _ _ _).mpr ⟨ρ, τ, rfl, rfl⟩
    have hmr : motive r hCr := by
      rcases (mem_toPathGrammar_iff «Π» r).mp hr with hrPi | hrinv
      · exact mem hrPi
      · exact (by rintro _ _ rfl _ _ hm; exact hm :
          ∀ {a b : PathAxiom}, a = b → ∀ ha hb, motive a ha → motive b hb)
          (inv_inv r) _ _ (mem_inv hrinv)
    exact comp hCr hCβ hcomp hmr (ih hCβ)

/-- Monotonicity of `PathAxiom.Completion` in the generating axiom set `Π`. -/
theorem Completion.mono {«Π₁» «Π₂» : Set PathAxiom} (hPi : «Π₁» ⊆ «Π₂») {F : PathAxiom}
    (h : Completion «Π₁» F) : Completion «Π₂» F :=
  SetRel.PathGrammar.Derives.mono (toPathGrammar_mono hPi) h

/-- `PathAxiom.Completion Π` is closed under converse `PathAxiom.inv`. -/
theorem Completion.inv {«Π» : Set PathAxiom} {F : PathAxiom} (h : Completion «Π» F) :
    Completion «Π» F.inv := by
  simpa [completion_def, inv] using SetRel.PathGrammar.Derives.converse (isSymm_toPathGrammar «Π») h

end PathAxiom

/-! ### Labelled relational atoms, labelled formulas, walks, and path closure -/

/-- A labelled relational atom $x R y$ in a labelled tense sequent, consisting of source label
`src` and destination label `dst`. -/
@[ext] structure TenseRelAtom (L : Type w) : Type w where
  /-- Source world label $x$ in $x R y$. -/ src : L
  /-- Destination world label $y$ in $x R y$. -/ dst : L
  deriving DecidableEq, Repr

namespace TenseRelAtom
@[simp, grind =] theorem eta {L : Type w} (a : TenseRelAtom L) : ⟨a.src, a.dst⟩ = a := by rfl
/-- Rename both endpoints of a relational atom along `f : L₁ → L₂`. -/
@[expose] def map {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂)
    (a : TenseRelAtom L₁) : TenseRelAtom L₂ :=
  ⟨f a.src, f a.dst⟩
/-- Definitional unfolding of `TenseRelAtom.map`. -/
lemma map_def {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂) (a : TenseRelAtom L₁) :
    a.map f = ⟨f a.src, f a.dst⟩ := by rfl
@[simp, grind =] theorem map_src {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂)
    (a : TenseRelAtom L₁) : (a.map f).src = f a.src := by rfl
@[simp, grind =] theorem map_dst {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂)
    (a : TenseRelAtom L₁) : (a.map f).dst = f a.dst := by rfl
@[simp, grind =] theorem map_id {L : Type w} (a : TenseRelAtom L) : a.map id = a := by rfl
@[simp, grind =] theorem map_comp {L₁ : Type w₁} {L₂ : Type w₂} {L₃ : Type v}
    (f : L₁ → L₂) (g : L₂ → L₃) (a : TenseRelAtom L₁) : (a.map f).map g = a.map (g ∘ f) := by rfl
end TenseRelAtom

/-- A labelled tense formula $x : \varphi$ in a labelled sequent, pairing a world label `label`
with a negation-normal-form formula `formula`. -/
@[ext] structure LabelledTenseFormula (L : Type w) (V : Type u) : Type (max w u) where
  /-- World label $x$ at which the formula is evaluated. -/ label : L
  /-- Negation-normal-form tense formula $\varphi$. -/ formula : TenseFormula V
  deriving DecidableEq, Repr

namespace LabelledTenseFormula
@[simp, grind =] theorem eta {L : Type w} {V : Type u} (φ : LabelledTenseFormula L V) :
    ⟨φ.label, φ.formula⟩ = φ := by rfl
/-- Dualize a labelled formula $x : \varphi$ to $x : \neg \varphi$ while preserving its label. -/
@[expose] def dual {L : Type w} {V : Type u}
    (φ : LabelledTenseFormula L V) : LabelledTenseFormula L V :=
  ⟨φ.label, φ.formula.neg⟩
/-- Definitional unfolding of `LabelledTenseFormula.dual`. -/
lemma dual_def {L : Type w} {V : Type u} (φ : LabelledTenseFormula L V) :
    φ.dual = ⟨φ.label, φ.formula.neg⟩ := by rfl
@[simp, grind =] theorem dual_label {L : Type w} {V : Type u} (φ : LabelledTenseFormula L V) :
    φ.dual.label = φ.label := by rfl
@[simp, grind =] theorem dual_formula {L : Type w} {V : Type u} (φ : LabelledTenseFormula L V) :
    φ.dual.formula = φ.formula.neg := by rfl
@[simp, grind =] theorem dual_dual {L : Type w} {V : Type u} (φ : LabelledTenseFormula L V) :
    φ.dual.dual = φ := by ext <;> simp
@[simp, grind =] theorem dual_inj {L : Type w} {V : Type u} {φ ψ : LabelledTenseFormula L V} :
    φ.dual = ψ.dual ↔ φ = ψ := ⟨fun h ↦ by simpa using congrArg dual h, fun h ↦ h ▸ rfl⟩
end LabelledTenseFormula

section SeqLabels
variable {L : Type w} {V : Type u} [DecidableEq L]

/-- Finite set of all world labels occurring in `R` and `Γ`. -/
def seqLabels (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) : Finset L :=
  (R.flatMap fun a ↦ [a.src, a.dst]).toFinset ∪ (Γ.map LabelledTenseFormula.label).toFinset
/-- Definitional unfolding of `seqLabels`. -/
lemma seqLabels_def (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) :
    seqLabels R Γ =
      (R.flatMap fun a ↦ [a.src, a.dst]).toFinset ∪
        (Γ.map LabelledTenseFormula.label).toFinset := by rfl
@[grind =] theorem mem_seqLabels_iff (R : List (TenseRelAtom L))
    (Γ : List (LabelledTenseFormula L V)) (x : L) :
    x ∈ seqLabels R Γ ↔ (∃ a ∈ R, x = a.src ∨ x = a.dst) ∨ (∃ φ ∈ Γ, φ.label = x) := by
  simp [seqLabels_def]
/-- Source label of any atom `a ∈ R` belongs to `seqLabels R Γ`. -/
theorem src_mem_seqLabels {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)}
    {a : TenseRelAtom L} (ha : a ∈ R) : a.src ∈ seqLabels R Γ :=
  (mem_seqLabels_iff R Γ a.src).mpr (Or.inl ⟨a, ha, Or.inl rfl⟩)
/-- Destination label of any atom `a ∈ R` belongs to `seqLabels R Γ`. -/
theorem dst_mem_seqLabels {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)}
    {a : TenseRelAtom L} (ha : a ∈ R) : a.dst ∈ seqLabels R Γ :=
  (mem_seqLabels_iff R Γ a.dst).mpr (Or.inl ⟨a, ha, Or.inr rfl⟩)
/-- World label of any labelled formula `φ ∈ Γ` belongs to `seqLabels R Γ`. -/
theorem label_mem_seqLabels {R : List (TenseRelAtom L)} {Γ : List (LabelledTenseFormula L V)}
    {φ : LabelledTenseFormula L V} (hφ : φ ∈ Γ) : φ.label ∈ seqLabels R Γ :=
  (mem_seqLabels_iff R Γ φ.label).mpr (Or.inr ⟨φ, hφ, rfl⟩)
@[simp, grind =] theorem seqLabels_nil_nil :
    seqLabels ([] : List (TenseRelAtom L)) ([] : List (LabelledTenseFormula L V)) = ∅ := by
  ext x; simp [mem_seqLabels_iff]
@[simp, grind =] theorem seqLabels_cons_rel (a : TenseRelAtom L) (R : List (TenseRelAtom L))
    (Γ : List (LabelledTenseFormula L V)) :
    seqLabels (a :: R) Γ = insert a.src (insert a.dst (seqLabels R Γ)) := by
  ext x; simp only [mem_seqLabels_iff, List.mem_cons, Finset.mem_insert]
  constructor
  · rintro (⟨b, rfl | hb, h⟩ | h); · rcases h with rfl | rfl <;> simp
    · exact Or.inr (Or.inr (Or.inl ⟨b, hb, h⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | ⟨b, hb, h⟩ | h)
    · exact Or.inl ⟨a, Or.inl rfl, Or.inl rfl⟩
    · exact Or.inl ⟨a, Or.inl rfl, Or.inr rfl⟩
    · exact Or.inl ⟨b, Or.inr hb, h⟩
    · exact Or.inr h
@[simp, grind =] theorem seqLabels_cons_formula (φ : LabelledTenseFormula L V)
    (R : List (TenseRelAtom L)) (Γ : List (LabelledTenseFormula L V)) :
    seqLabels R (φ :: Γ) = insert φ.label (seqLabels R Γ) := by
  ext x; simp only [mem_seqLabels_iff, List.mem_cons, Finset.mem_insert]
  constructor
  · rintro (h | ⟨ψ, rfl | hψ, rfl⟩); · exact Or.inr (Or.inl h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨ψ, hψ, rfl⟩)
  · rintro (rfl | h | ⟨ψ, hψ, rfl⟩)
    · exact Or.inr ⟨φ, Or.inl rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨ψ, Or.inr hψ, rfl⟩
@[simp, grind =] theorem seqLabels_map_dual (R : List (TenseRelAtom L))
    (Γ : List (LabelledTenseFormula L V)) :
    seqLabels R (Γ.map LabelledTenseFormula.dual) = seqLabels R Γ := by
  ext x; simp [mem_seqLabels_iff]
/-- Monotonicity of `seqLabels` under list inclusion on relational atoms and labelled formulas. -/
theorem seqLabels_subset_of_subset {R₁ R₂ : List (TenseRelAtom L)}
    {Γ₁ Γ₂ : List (LabelledTenseFormula L V)} (hR : R₁ ⊆ R₂) (hΓ : Γ₁ ⊆ Γ₂) :
    seqLabels R₁ Γ₁ ⊆ seqLabels R₂ Γ₂ := fun x hx ↦ by
  rcases (mem_seqLabels_iff R₁ Γ₁ x).mp hx with ⟨a, ha, h⟩ | ⟨φ, hφ, rfl⟩
  · exact (mem_seqLabels_iff R₂ Γ₂ x).mpr (Or.inl ⟨a, hR ha, h⟩)
  · exact (mem_seqLabels_iff R₂ Γ₂ φ.label).mpr (Or.inr ⟨φ, hΓ hφ, rfl⟩)
/-- Cardinality monotonicity of `seqLabels` under list inclusion. -/
theorem card_seqLabels_le_of_subset {R₁ R₂ : List (TenseRelAtom L)}
    {Γ₁ Γ₂ : List (LabelledTenseFormula L V)} (hR : R₁ ⊆ R₂) (hΓ : Γ₁ ⊆ Γ₂) :
    (seqLabels R₁ Γ₁).card ≤ (seqLabels R₂ Γ₂).card :=
  Finset.card_le_card (seqLabels_subset_of_subset hR hΓ)
end SeqLabels

/-- Bidirectional walk from `x` to `y` along relational atoms in `R`, labelled by the sequence
`s : List TenseModality` of forward (`.fdia`) and backward (`.pdia`) steps, backed by
`SetRel.wordRel`. -/
def TenseWalk {L : Type w} (R : List (TenseRelAtom L)) (x y : L) (s : List TenseModality) :
    Prop :=
  (x, y) ∈ SetRel.wordRel {p : L × L | ⟨p.1, p.2⟩ ∈ R} s
/-- Definitional unfolding of `TenseWalk`. -/
lemma tenseWalk_def {L : Type w} (R : List (TenseRelAtom L)) (x y : L) (s : List TenseModality) :
    TenseWalk R x y s = ((x, y) ∈ SetRel.wordRel {p : L × L | ⟨p.1, p.2⟩ ∈ R} s) := by rfl

namespace TenseWalk
/-- Empty walk from `x` to `x`. -/
theorem nil {L : Type w} {R : List (TenseRelAtom L)} (x : L) : TenseWalk R x x [] := by exact rfl
/-- Forward step along `⟨x, y⟩ ∈ R`, prepending `.fdia`. -/
theorem fwd {L : Type w} {R : List (TenseRelAtom L)} {x y z : L} {s : List TenseModality}
    (ha : ⟨x, y⟩ ∈ R) (hw : TenseWalk R y z s) : TenseWalk R x z (.fdia :: s) := by
  exact ⟨y, ha, hw⟩
/-- Backward step along `⟨y, x⟩ ∈ R`, prepending `.pdia`. -/
theorem bwd {L : Type w} {R : List (TenseRelAtom L)} {x y z : L} {s : List TenseModality}
    (ha : ⟨y, x⟩ ∈ R) (hw : TenseWalk R y z s) : TenseWalk R x z (.pdia :: s) := by
  exact ⟨y, ha, hw⟩

/-- Structural induction principle for `TenseWalk`. -/
@[induction_eliminator]
theorem ind {L : Type w} {R : List (TenseRelAtom L)}
    {motive : ∀ (x y : L) (s : List TenseModality), TenseWalk R x y s → Prop}
    (nil : ∀ x : L, motive x x [] (TenseWalk.nil x))
    (fwd : ∀ {x y z : L} {s : List TenseModality} (ha : ⟨x, y⟩ ∈ R) (hw : TenseWalk R y z s),
      motive y z s hw → motive x z (.fdia :: s) (TenseWalk.fwd ha hw))
    (bwd : ∀ {x y z : L} {s : List TenseModality} (ha : ⟨y, x⟩ ∈ R) (hw : TenseWalk R y z s),
      motive y z s hw → motive x z (.pdia :: s) (TenseWalk.bwd ha hw))
    {x y : L} {s : List TenseModality} (hw : TenseWalk R x y s) : motive x y s hw := by
  induction s generalizing x with
  | nil => cases hw with | refl => exact nil _
  | cons m rest ih =>
    cases m
    · obtain ⟨z, hxz, hzy⟩ := hw; exact fwd hxz hzy (ih hzy)
    · obtain ⟨z, hzx, hzy⟩ := hw; exact bwd hzx hzy (ih hzy)

/-- Single-step forward walk from `⟨x, y⟩ ∈ R`. -/
theorem single_fwd {L : Type w} {R : List (TenseRelAtom L)} {x y : L} (h : ⟨x, y⟩ ∈ R) :
    TenseWalk R x y [.fdia] := .fwd h (.nil y)
/-- Single-step backward walk from `⟨y, x⟩ ∈ R`. -/
theorem single_bwd {L : Type w} {R : List (TenseRelAtom L)} {x y : L} (h : ⟨y, x⟩ ∈ R) :
    TenseWalk R x y [.pdia] := .bwd h (.nil y)
/-- Monotonicity of `TenseWalk` under list inclusion `R₁ ⊆ R₂`, delegating to `SetRel.wordRel_mono`.
-/
theorem mono {L : Type w} {R₁ R₂ : List (TenseRelAtom L)} (hR : R₁ ⊆ R₂) {x y : L}
    {s : List TenseModality} (hw : TenseWalk R₁ x y s) : TenseWalk R₂ x y s :=
  SetRel.wordRel_mono (fun _ hp ↦ hR hp) s hw
/-- Equivariance of `TenseWalk` under renaming `f : L₁ → L₂` of world labels. -/
theorem map {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂) {R : List (TenseRelAtom L₁)} {x y : L₁}
    {s : List TenseModality} (hw : TenseWalk R x y s) :
    TenseWalk (R.map (TenseRelAtom.map f)) (f x) (f y) s := by
  induction hw with
  | nil x => exact .nil (f x)
  | fwd ha _ ih => exact .fwd (List.mem_map.mpr ⟨_, ha, rfl⟩) ih
  | bwd ha _ ih => exact .bwd (List.mem_map.mpr ⟨_, ha, rfl⟩) ih
/-- Concatenation of walks, delegating to `SetRel.wordRel_append`. -/
theorem append {L : Type w} {R : List (TenseRelAtom L)} {x y z : L} {s₁ s₂ : List TenseModality}
    (h₁ : TenseWalk R x y s₁) (h₂ : TenseWalk R y z s₂) : TenseWalk R x z (s₁ ++ s₂) := by
  rw [tenseWalk_def, SetRel.wordRel_append]; exact ⟨y, h₁, h₂⟩
/-- Reversal of a walk, delegating to `SetRel.wordRel_converse`. -/
theorem reverse {L : Type w} {R : List (TenseRelAtom L)} {x y : L} {s : List TenseModality}
    (hw : TenseWalk R x y s) : TenseWalk R y x (s.map TenseModality.flip).reverse := by
  rw [tenseWalk_def] at hw ⊢
  change (y, x) ∈ SetRel.wordRel {p : L × L | ⟨p.1, p.2⟩ ∈ R} (SetRel.PathWord.converse s)
  rw [SetRel.wordRel_converse]; exact hw

/-- Word-level edge replacement relation: `EdgeSubst sf sb s s'` holds when `s'` arises from `s`
by replacing selected `.fdia` steps with `sf` and `.pdia` steps with `sb`. -/
inductive EdgeSubst (sf sb : List TenseModality) : List TenseModality → List TenseModality → Prop
  /-- Empty word substitution. -/ | nil : EdgeSubst sf sb [] []
  /-- Keep a modality step `m` unchanged. -/
  | keep (m : TenseModality) {s s' : List TenseModality} :
      EdgeSubst sf sb s s' → EdgeSubst sf sb (m :: s) (m :: s')
  /-- Replace `.fdia` with `sf`. -/
  | substFdia {s s' : List TenseModality} :
      EdgeSubst sf sb s s' → EdgeSubst sf sb (.fdia :: s) (sf ++ s')
  /-- Replace `.pdia` with `sb`. -/
  | substPdia {s s' : List TenseModality} :
      EdgeSubst sf sb s s' → EdgeSubst sf sb (.pdia :: s) (sb ++ s')

/-- Edge-replacement lemma for walks: given walks `hf : TenseWalk R u v sf` and
`hb : TenseWalk R v u sb`, any walk `hw : TenseWalk (⟨u, v⟩ :: R) x y s` transforms into a walk
`TenseWalk R x y s'` whose modality word `s'` satisfies `EdgeSubst sf sb s s'`. -/
theorem replaceEdge {L : Type w} {R : List (TenseRelAtom L)} {u v : L}
    {sf sb : List TenseModality} (hf : TenseWalk R u v sf) (hb : TenseWalk R v u sb)
    {x y : L} {s : List TenseModality} (hw : TenseWalk (⟨u, v⟩ :: R) x y s) :
    ∃ s', TenseWalk R x y s' ∧ EdgeSubst sf sb s s' := by
  induction s generalizing x with
  | nil => cases hw with | refl => exact ⟨[], .nil _, .nil⟩
  | cons m rest ih =>
    cases m
    · obtain ⟨z, hxz, hzy⟩ := hw; obtain ⟨s', hws', hsub⟩ := ih hzy
      rcases List.mem_cons.mp hxz with hEq | hzR
      · cases hEq; exact ⟨sf ++ s', hf.append hws', .substFdia hsub⟩
      · exact ⟨.fdia :: s', .fwd hzR hws', .keep .fdia hsub⟩
    · obtain ⟨z, hzx, hzy⟩ := hw; obtain ⟨s', hws', hsub⟩ := ih hzy
      rcases List.mem_cons.mp hzx with hEq | hzR
      · cases hEq; exact ⟨sb ++ s', hb.append hws', .substPdia hsub⟩
      · exact ⟨.pdia :: s', .bwd hzR hws', .keep .pdia hsub⟩
end TenseWalk

private theorem completion_of_edgeSubst_aux {«Π» : Set PathAxiom}
    {sf sb : List TenseModality} (hCf : PathAxiom.Completion «Π» ⟨.fwd, sf⟩)
    (hCb : PathAxiom.Completion «Π» ⟨.bwd, sb⟩) :
    ∀ (pre : List TenseModality) {s s' : List TenseModality} {r : TenseModality},
      TenseWalk.EdgeSubst sf sb s s' →
      PathAxiom.Completion «Π» ⟨r, pre ++ s⟩ → PathAxiom.Completion «Π» ⟨r, pre ++ s'⟩ := by
  intro pre s s' r hsub
  induction hsub generalizing pre with
  | nil => exact fun hC ↦ hC
  | keep m _ ih =>
    intro hC
    simpa [List.append_assoc] using ih (pre ++ [m]) (by simpa [List.append_assoc] using hC)
  | substFdia _ ih =>
    intro hC; rename_i s₁ _ _
    have hcomp : PathAxiom.IsComposition ⟨.fwd, sf⟩ ⟨r, pre ++ .fwd :: s₁⟩
        ⟨r, pre ++ sf ++ s₁⟩ :=
      (PathAxiom.isComposition_iff _ _ _).mpr ⟨pre, s₁, by simp [List.append_assoc], rfl⟩
    simpa [List.append_assoc] using
      ih (pre ++ sf) (by simpa [List.append_assoc] using PathAxiom.Completion.comp hCf hC hcomp)
  | substPdia _ ih =>
    intro hC; rename_i s₁ _ _
    have hcomp : PathAxiom.IsComposition ⟨.bwd, sb⟩ ⟨r, pre ++ .bwd :: s₁⟩
        ⟨r, pre ++ sb ++ s₁⟩ :=
      (PathAxiom.isComposition_iff _ _ _).mpr ⟨pre, s₁, by simp [List.append_assoc], rfl⟩
    simpa [List.append_assoc] using
      ih (pre ++ sb) (by simpa [List.append_assoc] using PathAxiom.Completion.comp hCb hC hcomp)

/-- `PathAxiom.Completion` is preserved under word-level edge substitution `TenseWalk.EdgeSubst`. -/
theorem PathAxiom.Completion.of_edgeSubst {«Π» : Set PathAxiom}
    {sf sb s s' : List TenseModality} {r : TenseModality}
    (hCf : PathAxiom.Completion «Π» ⟨.fwd, sf⟩) (hCb : PathAxiom.Completion «Π» ⟨.bwd, sb⟩)
    (hsub : TenseWalk.EdgeSubst sf sb s s') (hC : PathAxiom.Completion «Π» ⟨r, s⟩) :
    PathAxiom.Completion «Π» ⟨r, s'⟩ :=
  completion_of_edgeSubst_aux hCf hCb [] hsub hC

/-- Relational path closure `RelPathClosure Π R x y`: `(x, y)` belongs to
`SetRel.gpcClosure (PathAxiom.toPathGrammar Π)` of the edge relation of `R`. -/
def RelPathClosure {L : Type w} («Π» : Set PathAxiom) (R : List (TenseRelAtom L)) (x y : L) :
    Prop :=
  (x, y) ∈ SetRel.gpcClosure (PathAxiom.toPathGrammar «Π») {p : L × L | ⟨p.1, p.2⟩ ∈ R}

/-- Definitional unfolding of `RelPathClosure`. -/
lemma relPathClosure_def {L : Type w} («Π» : Set PathAxiom) (R : List (TenseRelAtom L)) (x y : L) :
    RelPathClosure «Π» R x y =
      ((x, y) ∈ SetRel.gpcClosure (PathAxiom.toPathGrammar «Π») {p : L × L | ⟨p.1, p.2⟩ ∈ R}) :=
  by rfl

/-- Walk-and-completion characterization of `RelPathClosure`. -/
@[grind =] theorem relPathClosure_iff {L : Type w} («Π» : Set PathAxiom)
    (R : List (TenseRelAtom L)) (x y : L) :
    RelPathClosure «Π» R x y ↔
      ∃ s, TenseWalk R x y s ∧ PathAxiom.Completion «Π» ⟨.fwd, s⟩ := by
  rw [relPathClosure_def, SetRel.mem_gpcClosure_iff]
  exact ⟨fun ⟨s, hC, hw⟩ ↦ ⟨s, hw, hC⟩, fun ⟨s, hw, hC⟩ ↦ ⟨s, hC, hw⟩⟩

/-- Every relational atom `⟨x, y⟩ ∈ R` is in `RelPathClosure Π R x y`. -/
theorem relPathClosure_of_mem {L : Type w} («Π» : Set PathAxiom) {R : List (TenseRelAtom L)}
    {x y : L} (h : ⟨x, y⟩ ∈ R) : RelPathClosure «Π» R x y :=
  SetRel.subset_gpcClosure (PathAxiom.toPathGrammar «Π») {p : L × L | ⟨p.1, p.2⟩ ∈ R} h

namespace RelPathClosure
/-- Reflexivity of `RelPathClosure Π R` when `⟨.fwd, []⟩ ∈ Π`. -/
theorem refl_of_reflexive {L : Type w} {«Π» : Set PathAxiom} (hrefl : ⟨.fwd, []⟩ ∈ «Π»)
    (R : List (TenseRelAtom L)) (x : L) : RelPathClosure «Π» R x x :=
  (relPathClosure_iff «Π» R x x).mpr ⟨[], .nil x, .mem hrefl⟩
/-- Monotonicity of `RelPathClosure` in `Π` and `R`, delegating to `SetRel.gpcClosure_mono`. -/
theorem mono {L : Type w} {«Π₁» «Π₂» : Set PathAxiom} (hPi : «Π₁» ⊆ «Π₂»)
    {R₁ R₂ : List (TenseRelAtom L)} (hR : R₁ ⊆ R₂) {x y : L} (h : RelPathClosure «Π₁» R₁ x y) :
    RelPathClosure «Π₂» R₂ x y :=
  SetRel.gpcClosure_mono (PathAxiom.toPathGrammar_mono hPi) (fun _ hp ↦ hR hp) h
/-- Equivariance of `RelPathClosure` under renaming `f : L₁ → L₂` of world labels. -/
theorem map {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂) {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L₁)} {x y : L₁} (h : RelPathClosure «Π» R x y) :
    RelPathClosure «Π» (R.map (TenseRelAtom.map f)) (f x) (f y) := by
  obtain ⟨s, hw, hC⟩ := (relPathClosure_iff «Π» R x y).mp h
  exact (relPathClosure_iff «Π» _ (f x) (f y)).mpr ⟨s, hw.map f, hC⟩
/-- Eliminating a derivable relational atom `⟨u, v⟩` from `⟨u, v⟩ :: R` preserves `RelPathClosure`.
-/
theorem replaceEdge {L : Type w} {«Π» : Set PathAxiom} {R : List (TenseRelAtom L)} {u v x y : L}
    (huv : RelPathClosure «Π» R u v) (hxy : RelPathClosure «Π» (⟨u, v⟩ :: R) x y) :
    RelPathClosure «Π» R x y := by
  obtain ⟨sf, hf, hCf⟩ := (relPathClosure_iff «Π» R u v).mp huv
  obtain ⟨s, hw, hCs⟩ := (relPathClosure_iff «Π» (⟨u, v⟩ :: R) x y).mp hxy
  obtain ⟨s', hw', hsub⟩ := TenseWalk.replaceEdge hf hf.reverse hw
  exact (relPathClosure_iff «Π» R x y).mpr ⟨s', hw', hCf.of_edgeSubst hCf.inv hsub hCs⟩
/-- Eliminating a derivable atom `⟨u, v⟩` from any sublist `R' ⊆ ⟨u, v⟩ :: R` preserves
`RelPathClosure`. -/
theorem replaceEdge_of_subset {L : Type w} {«Π» : Set PathAxiom} {R R' : List (TenseRelAtom L)}
    {u v x y : L} (hsub : R' ⊆ ⟨u, v⟩ :: R) (huv : RelPathClosure «Π» R u v)
    (hxy : RelPathClosure «Π» R' x y) : RelPathClosure «Π» R x y :=
  huv.replaceEdge (hxy.mono (Set.Subset.refl «Π») hsub)
end RelPathClosure


/-! ### Kripke semantics and Hilbert calculus `KtPiProvable` -/

namespace TenseFormula

section Semantics

variable {V : Type u}

/-- Tarskian Kripke satisfaction `φ.Satisfies R val w`: world `w : W` satisfies the
negation-normal-form tense formula `φ` in Kripke model `(W, R, val)`. -/
@[expose] def Satisfies {W : Type w} (R : W → W → Prop) (val : V → W → Prop)
    (w : W) : TenseFormula V → Prop
  | .atom v => val v w | .negAtom v => ¬ val v w | .top => True | .bot => False
  | .and φ ψ => φ.Satisfies R val w ∧ ψ.Satisfies R val w
  | .or φ ψ => φ.Satisfies R val w ∨ ψ.Satisfies R val w
  | .fbox φ => ∀ u : W, R w u → φ.Satisfies R val u
  | .fdia φ => ∃ u : W, R w u ∧ φ.Satisfies R val u
  | .pbox φ => ∀ u : W, R u w → φ.Satisfies R val u
  | .pdia φ => ∃ u : W, R u w ∧ φ.Satisfies R val u

/-- Definitional unfolding of `TenseFormula.Satisfies`. -/
lemma satisfies_def {W : Type w} (R : W → W → Prop) (val : V → W → Prop)
    (w : W) (φ : TenseFormula V) :
    φ.Satisfies R val w =
      match φ with
      | .atom v => val v w | .negAtom v => ¬ val v w | .top => True | .bot => False
      | .and ψ χ => ψ.Satisfies R val w ∧ χ.Satisfies R val w
      | .or ψ χ => ψ.Satisfies R val w ∨ χ.Satisfies R val w
      | .fbox ψ => ∀ u : W, R w u → ψ.Satisfies R val u
      | .fdia ψ => ∃ u : W, R w u ∧ ψ.Satisfies R val u
      | .pbox ψ => ∀ u : W, R u w → ψ.Satisfies R val u
      | .pdia ψ => ∃ u : W, R u w ∧ ψ.Satisfies R val u := by cases φ <;> rfl

section SatisfiesLemmas

variable {W : Type w} (R : W → W → Prop) (val : V → W → Prop)

@[simp, grind =] theorem satisfies_atom (w : W) (v : V) :
    (atom v).Satisfies R val w ↔ val v w := by rfl
@[simp, grind =] theorem satisfies_negAtom (w : W) (v : V) :
    (negAtom v).Satisfies R val w ↔ ¬ val v w := by rfl
@[simp, grind =] theorem satisfies_top (w : W) :
    (top : TenseFormula V).Satisfies R val w ↔ True := by rfl
@[simp, grind =] theorem satisfies_bot (w : W) :
    (bot : TenseFormula V).Satisfies R val w ↔ False := by rfl
@[simp, grind =] theorem satisfies_and (w : W) (φ ψ : TenseFormula V) :
    (φ.and ψ).Satisfies R val w ↔ φ.Satisfies R val w ∧ ψ.Satisfies R val w := by rfl
@[simp, grind =] theorem satisfies_or (w : W) (φ ψ : TenseFormula V) :
    (φ.or ψ).Satisfies R val w ↔ φ.Satisfies R val w ∨ ψ.Satisfies R val w := by rfl
@[simp, grind =] theorem satisfies_fbox (w : W) (φ : TenseFormula V) :
    φ.fbox.Satisfies R val w ↔ ∀ u : W, R w u → φ.Satisfies R val u := by rfl
@[simp, grind =] theorem satisfies_fdia (w : W) (φ : TenseFormula V) :
    φ.fdia.Satisfies R val w ↔ ∃ u : W, R w u ∧ φ.Satisfies R val u := by rfl
@[simp, grind =] theorem satisfies_pbox (w : W) (φ : TenseFormula V) :
    φ.pbox.Satisfies R val w ↔ ∀ u : W, R u w → φ.Satisfies R val u := by rfl
@[simp, grind =] theorem satisfies_pdia (w : W) (φ : TenseFormula V) :
    φ.pdia.Satisfies R val w ↔ ∃ u : W, R u w ∧ φ.Satisfies R val u := by rfl

@[simp, grind =] theorem satisfies_neg (w : W) (φ : TenseFormula V) :
    φ.neg.Satisfies R val w ↔ ¬ φ.Satisfies R val w := by
  induction φ generalizing w with
  | atom => rfl | negAtom | top | bot => simp
  | and _ _ ih₁ ih₂ => simp only [neg_and, satisfies_or, satisfies_and, ih₁, ih₂, not_and_or]
  | or _ _ ih₁ ih₂ => simp only [neg_or, satisfies_and, satisfies_or, ih₁, ih₂, not_or]
  | fbox _ ih =>
    simp only [neg_fbox, satisfies_fdia, satisfies_fbox]; push Not
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u
  | fdia _ ih =>
    simp only [neg_fdia, satisfies_fbox, satisfies_fdia]; push Not
    exact forall₂_congr fun u _ ↦ ih u
  | pbox _ ih =>
    simp only [neg_pbox, satisfies_pdia, satisfies_pbox]; push Not
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u
  | pdia _ ih =>
    simp only [neg_pdia, satisfies_pbox, satisfies_pdia]; push Not
    exact forall₂_congr fun u _ ↦ ih u

@[simp, grind =] theorem satisfies_imp (w : W) (φ ψ : TenseFormula V) :
    (φ.imp ψ).Satisfies R val w ↔ (φ.Satisfies R val w → ψ.Satisfies R val w) := by
  rw [imp_def, satisfies_or, satisfies_neg, imp_iff_not_or]

@[simp, grind =] theorem satisfies_disjList (w : W) :
    ∀ L : List (TenseFormula V), (disjList L).Satisfies R val w ↔ ∃ φ ∈ L, φ.Satisfies R val w
  | [] => by simp | [A] => by simp
  | A :: B :: rest => by
    rw [disjList_cons_cons, satisfies_or, satisfies_disjList w (B :: rest)]; simp

@[simp, grind =] theorem satisfies_conjList (w : W) :
    ∀ L : List (TenseFormula V), (conjList L).Satisfies R val w ↔ ∀ φ ∈ L, φ.Satisfies R val w
  | [] => by simp | [A] => by simp
  | A :: B :: rest => by
    rw [conjList_cons_cons, satisfies_and, satisfies_conjList w (B :: rest)]; simp

end SatisfiesLemmas

/-- Frame validity `φ.ValidOn R`: `φ` is satisfied at every world `w : W` under every atomic
valuation `val : V → W → Prop`. -/
@[expose] def ValidOn (φ : TenseFormula V) {W : Type w} (R : W → W → Prop) : Prop :=
  ∀ (val : V → W → Prop) (w : W), φ.Satisfies R val w

/-- Definitional unfolding of `TenseFormula.ValidOn`. -/
lemma validOn_def (φ : TenseFormula V) {W : Type w} (R : W → W → Prop) :
    φ.ValidOn R = (∀ (val : V → W → Prop) (w : W), φ.Satisfies R val w) := by rfl

end Semantics

end TenseFormula

namespace TenseModality

variable {V : Type u}

@[simp, grind =] theorem satisfies_toFormula {W : Type w} (R : W → W → Prop) (val : V → W → Prop)
    (w : W) (m : TenseModality) (φ : TenseFormula V) :
    (m.toFormula φ).Satisfies R val w ↔ ∃ u : W, Rel R m w u ∧ φ.Satisfies R val u := by
  cases m <;> simp

@[simp, grind =] theorem satisfies_toBox {W : Type w} (R : W → W → Prop) (val : V → W → Prop)
    (w : W) (m : TenseModality) (φ : TenseFormula V) :
    (m.toBox φ).Satisfies R val w ↔ ∀ u : W, Rel R m w u → φ.Satisfies R val u := by
  cases m <;> simp

@[simp, grind =] theorem satisfies_prefixDia {W : Type w} (R : W → W → Prop) (val : V → W → Prop)
    (w : W) (s : List TenseModality) (φ : TenseFormula V) :
    (prefixDia s φ).Satisfies R val w ↔ ∃ u : W, PathRel R s w u ∧ φ.Satisfies R val u := by
  induction s generalizing w with
  | nil => simp
  | cons m rest ih =>
    simp only [prefixDia_cons, satisfies_toFormula, ih, pathRel_cons]
    exact ⟨fun ⟨y, hm, u, hrest, hφ⟩ ↦ ⟨u, ⟨y, hm, hrest⟩, hφ⟩,
      fun ⟨u, ⟨y, hm, hrest⟩, hφ⟩ ↦ ⟨y, hm, u, hrest, hφ⟩⟩

@[simp, grind =] theorem satisfies_prefixBox {W : Type w} (R : W → W → Prop) (val : V → W → Prop)
    (w : W) (s : List TenseModality) (φ : TenseFormula V) :
    (prefixBox s φ).Satisfies R val w ↔ ∀ u : W, PathRel R s w u → φ.Satisfies R val u := by
  induction s generalizing w with
  | nil => simp
  | cons m rest ih =>
    simp only [prefixBox_cons, satisfies_toBox, ih, pathRel_cons]
    exact ⟨fun h u ⟨y, hm, hrest⟩ ↦ h y hm u hrest, fun h y hm u hrest ↦ h u ⟨y, hm, hrest⟩⟩

end TenseModality

namespace PathAxiom

/-- Frame validity `F.ValidOn R` of a path axiom `F`: every atomic valuation on `(W, R)`
satisfies `F.toFormula ()` at every world `w : W`. -/
def ValidOn (F : PathAxiom) {W : Type w} (R : W → W → Prop) : Prop := (F.toFormula ()).ValidOn R
/-- Definitional unfolding of `PathAxiom.ValidOn`. -/
lemma validOn_def (F : PathAxiom) {W : Type w} (R : W → W → Prop) :
    F.ValidOn R = (∀ (val : Unit → W → Prop) (w : W), (F.toFormula ()).Satisfies R val w) := by rfl

/-- A Kripke frame `(W, R)` validates `F` if and only if every `F.rhs`-path implies an
`F.lhs`-step in `R`. -/
@[simp, grind =] theorem validOn_iff_pathRel (F : PathAxiom) {W : Type w} (R : W → W → Prop) :
    F.ValidOn R ↔ ∀ x y : W, TenseModality.PathRel R F.rhs x y → TenseModality.Rel R F.lhs x y := by
  rw [validOn_def]; constructor
  · intro h x y hpath
    have hx := h (fun _ z ↦ z = y) x
    simp only [toFormula_def, TenseFormula.satisfies_imp, TenseModality.satisfies_prefixDia,
      TenseModality.satisfies_toFormula, TenseFormula.satisfies_atom] at hx
    obtain ⟨u, hrel, rfl⟩ := hx ⟨y, hpath, rfl⟩; exact hrel
  · intro h val x; rw [toFormula_def]
    simp only [TenseFormula.satisfies_imp, TenseModality.satisfies_prefixDia,
      TenseModality.satisfies_toFormula, TenseFormula.satisfies_atom]
    rintro ⟨y, hpath, hval⟩; exact ⟨y, h x y hpath, hval⟩

/-- Equivalence between `PathAxiom.ValidOn` and generalized path condition satisfaction
`SetRel.GpcSatisfied`: `F.ValidOn R ↔ SetRel.GpcSatisfied {p : W × W | R p.1 p.2} F.toGpcWord`. -/
theorem validOn_iff_gpcSatisfied (F : PathAxiom) {W : Type w} (R : W → W → Prop) :
    F.ValidOn R ↔ SetRel.GpcSatisfied {p : W × W | R p.1 p.2} F.toGpcWord := by
  rw [validOn_iff_pathRel, SetRel.gpcSatisfied_iff_wordRel_subset]
  rcases F with ⟨m, s⟩; cases m
  · simp [TenseModality.PathRel, TenseModality.Rel, toGpcWord, Set.subset_def]
  · rw [toGpcWord_pdia]; constructor
    · intro h ⟨x, y⟩ hxy
      rw [SetRel.wordRel_converse, SetRel.mem_inv] at hxy; exact h y x hxy
    · intro h x y hxy; exact @h (y, x) (by rwa [SetRel.wordRel_converse, SetRel.mem_inv])

/-- Over any nonempty variable type `V`, `F.ValidOn R` is equivalent to frame validity of
`F.toFormula v` for all `v : V`. -/
theorem validOn_iff_forall_satisfies (F : PathAxiom) {W : Type w} (R : W → W → Prop)
    (V : Type u) [Nonempty V] :
    F.ValidOn R ↔ ∀ (val : V → W → Prop) (v : V) (w : W), (F.toFormula v).Satisfies R val w := by
  rw [validOn_iff_pathRel]; obtain ⟨v₀⟩ := ‹Nonempty V›; constructor
  · intro h val v x; rw [toFormula_def]
    simp only [TenseFormula.satisfies_imp, TenseModality.satisfies_prefixDia,
      TenseModality.satisfies_toFormula, TenseFormula.satisfies_atom]
    rintro ⟨y, hpath, hval⟩; exact ⟨y, h x y hpath, hval⟩
  · intro h x y hpath
    have hx := h (fun _ z ↦ z = y) v₀ x
    simp only [toFormula_def, TenseFormula.satisfies_imp, TenseModality.satisfies_prefixDia,
      TenseModality.satisfies_toFormula, TenseFormula.satisfies_atom] at hx
    obtain ⟨u, hrel, rfl⟩ := hx ⟨y, hpath, rfl⟩; exact hrel

/-- Every schematic instance `F.toSchema φ` is valid on any frame `(W, R)` validating `F`. -/
theorem ValidOn.satisfies {F : PathAxiom} {W : Type w} {R : W → W → Prop} (hF : F.ValidOn R)
    {V : Type u} (val : V → W → Prop) (φ : TenseFormula V) (w : W) :
    (F.toSchema φ).Satisfies R val w := by
  rw [validOn_iff_pathRel] at hF
  rw [toSchema_def, TenseFormula.satisfies_imp, TenseModality.satisfies_prefixDia,
    TenseModality.satisfies_toFormula]
  rintro ⟨y, hpath, hφ⟩; exact ⟨y, hF w y hpath, hφ⟩

/-- Frame validity of path axioms is preserved under converse `PathAxiom.inv`. -/
theorem ValidOn.inv {F : PathAxiom} {W : Type w} {R : W → W → Prop} (hF : F.ValidOn R) :
    F.inv.ValidOn R := by
  rwa [validOn_iff_gpcSatisfied, toGpcWord_inv, ← validOn_iff_gpcSatisfied]

/-- Single-modality identity path axioms are valid on every Kripke frame. -/
theorem ValidOn.id (m : TenseModality) {W : Type w} (R : W → W → Prop) : ValidOn ⟨m, [m]⟩ R := by
  rw [validOn_iff_pathRel]; intro x y h; simpa using h

/-- Frame validity of path axioms is preserved under `PathAxiom.IsComposition`. -/
theorem ValidOn.comp {F G H : PathAxiom} {W : Type w} {R : W → W → Prop}
    (hF : F.ValidOn R) (hG : G.ValidOn R) (hcomp : IsComposition F G H) : H.ValidOn R := by
  rw [validOn_iff_pathRel] at hF hG ⊢
  obtain ⟨u, v, hGrhs, rfl⟩ := (isComposition_iff F G H).mp hcomp
  intro x y hpath; apply hG x y
  rw [hGrhs, List.append_assoc, List.singleton_append]; rw [List.append_assoc] at hpath
  simp only [TenseModality.pathRel_append, TenseModality.pathRel_cons] at hpath ⊢
  obtain ⟨a, ha, b, hb, hy⟩ := hpath; exact ⟨a, ha, b, hF a b hb, hy⟩

/-- Soundness of `PathAxiom.Completion Π`: every axiom in `Completion Π` is valid on every
`Π`-frame `(W, R)`, delegating to `SetRel.IsGpcFrame.wordRel_subset_of_derives`. -/
theorem Completion.validOn {«Π» : Set PathAxiom} {W : Type w} {R : W → W → Prop}
    (hPi : ∀ F ∈ «Π», F.ValidOn R) {F : PathAxiom} (hF : Completion «Π» F) : F.ValidOn R := by
  have hFrame : SetRel.IsGpcFrame {p : W × W | R p.1 p.2} (toGpcWord '' «Π») :=
    SetRel.isGpcFrame_iff.mpr (by
      rintro _ ⟨G, hG, rfl⟩; exact (validOn_iff_gpcSatisfied G R).mp (hPi G hG))
  have hsub := SetRel.IsGpcFrame.wordRel_subset_of_derives hFrame hF
  rw [SetRel.wordRel_singleton] at hsub
  rw [validOn_iff_pathRel]; intro x y hpath; exact hsub hpath

end PathAxiom

/-- Any homomorphism `ρ : L → W` mapping edges of `R` into `r : W → W → Prop` sends every
`TenseWalk R x y s` to `TenseModality.PathRel r s (ρ x) (ρ y)`. -/
theorem TenseWalk.pathRel {L : Type w₁} {W : Type w₂} {R : List (TenseRelAtom L)}
    {r : W → W → Prop} (ρ : L → W) (hρ : ∀ a ∈ R, r (ρ a.src) (ρ a.dst))
    {x y : L} {s : List TenseModality} (hw : TenseWalk R x y s) :
    TenseModality.PathRel r s (ρ x) (ρ y) := by
  induction hw with
  | nil _ => rfl
  | fwd ha _ ih => exact ⟨ρ _, hρ _ ha, ih⟩
  | bwd ha _ ih => exact ⟨ρ _, hρ _ ha, ih⟩

/-- Semantic soundness of `RelPathClosure Π R`: if `(W, r)` validates `Π` and `ρ : L → W`
preserves edges of `R`, then `RelPathClosure Π R x y` implies `r (ρ x) (ρ y)`, delegating to
`SetRel.gpcClosure_minimal`. -/
theorem RelPathClosure.rel {L : Type w₁} {W : Type w₂} {«Π» : Set PathAxiom}
    {R : List (TenseRelAtom L)} {r : W → W → Prop} (hPi : ∀ F ∈ «Π», F.ValidOn r)
    (ρ : L → W) (hρ : ∀ a ∈ R, r (ρ a.src) (ρ a.dst)) {x y : L} (h : RelPathClosure «Π» R x y) :
    r (ρ x) (ρ y) := by
  have hFrame : SetRel.IsGpcFrame {p : W × W | r p.1 p.2} (PathAxiom.toGpcWord '' «Π») :=
    SetRel.isGpcFrame_iff.mpr (by
      rintro _ ⟨F, hF, rfl⟩; exact (PathAxiom.validOn_iff_gpcSatisfied F r).mp (hPi F hF))
  let Qw : SetRel W W := {p : W × W | ∃ a ∈ R, p = (ρ a.src, ρ a.dst)}
  have hsub : Qw ⊆ {p : W × W | r p.1 p.2} := by rintro _ ⟨a, ha, rfl⟩; exact hρ a ha
  obtain ⟨s, hw, hC⟩ := (relPathClosure_iff «Π» R x y).mp h
  have hword : (ρ x, ρ y) ∈ SetRel.wordRel Qw s :=
    @TenseWalk.pathRel L W R (fun u v ↦ (u, v) ∈ Qw) ρ (fun a ha ↦ ⟨a, ha, rfl⟩) x y s hw
  exact SetRel.gpcClosure_minimal hsub hFrame (SetRel.mem_gpcClosure_iff.mpr ⟨s, hC, hword⟩)

section HilbertCalculus

variable {V : Type u}

/-- Hilbert-style proof system $\mathbf{Kt}_\Pi$ for bidirectional tense logic over path axioms
`Π : Set PathAxiom` in negation normal form. -/
inductive KtPiProvable («Π» : Set PathAxiom) : TenseFormula V → Prop
  /-- Propositional axiom K. -/ | ax_k (φ ψ : TenseFormula V) : KtPiProvable «Π» (φ.imp (ψ.imp φ))
  /-- Propositional axiom S. -/ | ax_s (φ ψ χ : TenseFormula V) :
      KtPiProvable «Π» ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Classical contraposition axiom. -/ | ax_contra (φ ψ : TenseFormula V) :
      KtPiProvable «Π» ((φ.neg.imp ψ.neg).imp (ψ.imp φ))
  /-- Verum axiom $\top$. -/ | ax_top : KtPiProvable «Π» .top
  /-- Ex falso quodlibet. -/
  | ax_bot (φ : TenseFormula V) : KtPiProvable «Π» (TenseFormula.bot.imp φ)
  /-- Conjunction left projection. -/
  | ax_and_left (φ ψ : TenseFormula V) : KtPiProvable «Π» ((φ.and ψ).imp φ)
  /-- Conjunction right projection. -/
  | ax_and_right (φ ψ : TenseFormula V) : KtPiProvable «Π» ((φ.and ψ).imp ψ)
  /-- Conjunction introduction. -/
  | ax_and_intro (φ ψ : TenseFormula V) : KtPiProvable «Π» (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left injection. -/
  | ax_or_left (φ ψ : TenseFormula V) : KtPiProvable «Π» (φ.imp (φ.or ψ))
  /-- Disjunction right injection. -/
  | ax_or_right (φ ψ : TenseFormula V) : KtPiProvable «Π» (ψ.imp (φ.or ψ))
  /-- Disjunction elimination. -/ | ax_or_elim (φ ψ χ : TenseFormula V) :
      KtPiProvable «Π» ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Future modal distribution ($K_F$). -/
  | ax_k_fbox (φ ψ : TenseFormula V) : KtPiProvable «Π» ((φ.imp ψ).fbox.imp (φ.fbox.imp ψ.fbox))
  /-- Past modal distribution ($K_P$). -/
  | ax_k_pbox (φ ψ : TenseFormula V) : KtPiProvable «Π» ((φ.imp ψ).pbox.imp (φ.pbox.imp ψ.pbox))
  /-- Future-past conversion ($GP$). -/
  | ax_gp (φ : TenseFormula V) : KtPiProvable «Π» (φ.imp φ.pdia.fbox)
  /-- Past-future conversion ($HF$). -/
  | ax_hf (φ : TenseFormula V) : KtPiProvable «Π» (φ.imp φ.fdia.pbox)
  /-- Schematic path axiom from $\Pi$. -/
  | ax_path {F : PathAxiom} : F ∈ «Π» → (φ : TenseFormula V) → KtPiProvable «Π» (F.toSchema φ)
  /-- Modus ponens. -/
  | mp {φ ψ : TenseFormula V} : KtPiProvable «Π» (φ.imp ψ) → KtPiProvable «Π» φ → KtPiProvable «Π» ψ
  /-- Future necessitation. -/
  | nec_fbox {φ : TenseFormula V} : KtPiProvable «Π» φ → KtPiProvable «Π» φ.fbox
  /-- Past necessitation. -/
  | nec_pbox {φ : TenseFormula V} : KtPiProvable «Π» φ → KtPiProvable «Π» φ.pbox

namespace KtPiProvable

/-- Monotonicity of `KtPiProvable` with respect to the path-axiom set `Π`. -/
theorem mono {«Π₁» «Π₂» : Set PathAxiom} (hPi : «Π₁» ⊆ «Π₂») {φ : TenseFormula V}
    (h : KtPiProvable «Π₁» φ) : KtPiProvable «Π₂» φ := by
  induction h with
  | ax_k φ ψ => exact .ax_k φ ψ | ax_s φ ψ χ => exact .ax_s φ ψ χ
  | ax_contra φ ψ => exact .ax_contra φ ψ | ax_top => exact .ax_top | ax_bot φ => exact .ax_bot φ
  | ax_and_left φ ψ => exact .ax_and_left φ ψ | ax_and_right φ ψ => exact .ax_and_right φ ψ
  | ax_and_intro φ ψ => exact .ax_and_intro φ ψ
  | ax_or_left φ ψ => exact .ax_or_left φ ψ | ax_or_right φ ψ => exact .ax_or_right φ ψ
  | ax_or_elim φ ψ χ => exact .ax_or_elim φ ψ χ
  | ax_k_fbox φ ψ => exact .ax_k_fbox φ ψ | ax_k_pbox φ ψ => exact .ax_k_pbox φ ψ
  | ax_gp φ => exact .ax_gp φ | ax_hf φ => exact .ax_hf φ
  | ax_path hF φ => exact .ax_path (hPi hF) φ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec_fbox _ ih => exact .nec_fbox ih | nec_pbox _ ih => exact .nec_pbox ih

/-- Every atomic path axiom `F.toFormula v` for `F ∈ Π` is derivable in `KtPiProvable Π`. -/
theorem of_pathAxiom {«Π» : Set PathAxiom} {F : PathAxiom} (hF : F ∈ «Π») (v : V) :
    KtPiProvable «Π» (F.toFormula v) := .ax_path hF (.atom v)

/-- Implication reflexivity $\varphi \to \varphi$ in `KtPiProvable Π`. -/
theorem imp_refl («Π» : Set PathAxiom) (φ : TenseFormula V) : KtPiProvable «Π» (φ.imp φ) :=
  .mp (.mp (.ax_s φ (φ.imp φ) φ) (.ax_k φ (φ.imp φ))) (.ax_k φ φ)

/-- Implication transitivity in `KtPiProvable Π`. -/
theorem imp_trans {«Π» : Set PathAxiom} {φ ψ χ : TenseFormula V}
    (h₁ : KtPiProvable «Π» (φ.imp ψ)) (h₂ : KtPiProvable «Π» (ψ.imp χ)) :
    KtPiProvable «Π» (φ.imp χ) :=
  .mp (.mp (.ax_s φ ψ χ) (.mp (.ax_k (ψ.imp χ) φ) h₂)) h₁

/-- Classical contraposition rule in `KtPiProvable Π`. -/
theorem contrapose {«Π» : Set PathAxiom} {φ ψ : TenseFormula V}
    (h : KtPiProvable «Π» (φ.imp ψ)) : KtPiProvable «Π» (ψ.neg.imp φ.neg) :=
  .mp (.ax_contra φ.neg ψ.neg) (by simpa using h)

/-- Future-diamond/past-box counit $\Diamond_F \Box_P \varphi \to \varphi$ in `KtPiProvable Π`. -/
theorem ax_fh («Π» : Set PathAxiom) (φ : TenseFormula V) : KtPiProvable «Π» (φ.pbox.fdia.imp φ) :=
  .mp (.ax_contra φ φ.pbox.fdia) (.ax_gp φ.neg)

/-- Past-diamond/future-box counit $\Diamond_P \Box_F \varphi \to \varphi$ in `KtPiProvable Π`. -/
theorem ax_pg («Π» : Set PathAxiom) (φ : TenseFormula V) : KtPiProvable «Π» (φ.fbox.pdia.imp φ) :=
  .mp (.ax_contra φ φ.fbox.pdia) (.ax_hf φ.neg)

private theorem toFormula_mono {«Π» : Set PathAxiom} (m : TenseModality)
    {φ ψ : TenseFormula V} (h : KtPiProvable «Π» (φ.imp ψ)) :
    KtPiProvable «Π» ((m.toFormula φ).imp (m.toFormula ψ)) := by
  cases m
  · simpa using contrapose (.mp (.ax_k_fbox ψ.neg φ.neg) (.nec_fbox (contrapose h)))
  · simpa using contrapose (.mp (.ax_k_pbox ψ.neg φ.neg) (.nec_pbox (contrapose h)))

private theorem toBox_mono {«Π» : Set PathAxiom} (m : TenseModality)
    {φ ψ : TenseFormula V} (h : KtPiProvable «Π» (φ.imp ψ)) :
    KtPiProvable «Π» ((m.toBox φ).imp (m.toBox ψ)) := by
  cases m <;> [exact .mp (.ax_k_fbox φ ψ) (.nec_fbox h); exact .mp (.ax_k_pbox φ ψ) (.nec_pbox h)]

private theorem prefixDia_mono {«Π» : Set PathAxiom} (s : List TenseModality)
    {φ ψ : TenseFormula V} (h : KtPiProvable «Π» (φ.imp ψ)) :
    KtPiProvable «Π» ((TenseModality.prefixDia s φ).imp (TenseModality.prefixDia s ψ)) := by
  induction s with | nil => exact h | cons m _ ih => exact toFormula_mono m ih

private theorem toFormula_adj {«Π» : Set PathAxiom} (m : TenseModality)
    {φ ψ : TenseFormula V} (h : KtPiProvable «Π» ((m.toFormula φ).imp ψ)) :
    KtPiProvable «Π» (φ.imp (m.flip.toBox ψ)) := by
  cases m <;> [exact imp_trans (.ax_hf φ) (toBox_mono .pdia h);
    exact imp_trans (.ax_gp φ) (toBox_mono .fdia h)]

private theorem prefixDia_adj {«Π» : Set PathAxiom} (s : List TenseModality)
    {φ ψ : TenseFormula V} (h : KtPiProvable «Π» ((TenseModality.prefixDia s φ).imp ψ)) :
    KtPiProvable «Π» (φ.imp (TenseModality.prefixBox (s.reverse.map TenseModality.flip) ψ)) := by
  induction s generalizing φ ψ with
  | nil => exact h
  | cons m rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      TenseModality.prefixBox_append, TenseModality.prefixBox_cons, TenseModality.prefixBox_nil]
    exact ih (toFormula_adj m h)

private theorem toFormula_flip_toBox_imp {«Π» : Set PathAxiom} (m : TenseModality)
    (φ : TenseFormula V) : KtPiProvable «Π» ((m.toFormula (m.flip.toBox φ)).imp φ) := by
  cases m <;> [exact ax_fh «Π» φ; exact ax_pg «Π» φ]

/-- Every path axiom in `PathAxiom.Completion Π` is derivable in `KtPiProvable Π`. -/
theorem of_completion {«Π» : Set PathAxiom} {F : PathAxiom}
    (hF : PathAxiom.Completion «Π» F) (φ : TenseFormula V) :
    KtPiProvable «Π» (F.toSchema φ) := by
  induction hF using PathAxiom.Completion.ind generalizing φ with
  | mem h => exact .ax_path h φ
  | mem_inv h =>
    rename_i G
    have h3 : KtPiProvable «Π»
        ((TenseModality.prefixDia G.rhs
          (TenseModality.toBox (TenseModality.flip G.lhs) φ.neg)).imp φ.neg) :=
      imp_trans (KtPiProvable.ax_path h (TenseModality.toBox (TenseModality.flip G.lhs) φ.neg))
        (toFormula_flip_toBox_imp G.lhs φ.neg)
    simpa [PathAxiom.toSchema_def, PathAxiom.inv_def, List.map_reverse] using
      contrapose (prefixDia_adj G.rhs h3)
  | id_fdia => exact imp_refl «Π» φ.fdia
  | id_pdia => exact imp_refl «Π» φ.pdia
  | @comp F₀ G₀ _ _ _ hcomp ihF ihG =>
    obtain ⟨u, v, hGrhs, rfl⟩ := (PathAxiom.isComposition_iff _ _ _).mp hcomp
    have hstep : KtPiProvable «Π»
        ((TenseModality.prefixDia (u ++ F₀.rhs ++ v) φ).imp
          (TenseModality.prefixDia (u ++ [F₀.lhs] ++ v) φ)) := by
      simpa [TenseModality.prefixDia_append, List.append_assoc] using
        prefixDia_mono u (ihF (TenseModality.prefixDia v φ))
    rw [PathAxiom.toSchema_def]
    exact imp_trans hstep (by simpa [PathAxiom.toSchema_def, hGrhs] using ihG φ)

/-- Kripke soundness of `KtPiProvable`: every theorem of $\mathbf{Kt}_\Pi$ is satisfied at every
world of every Kripke model `(W, R, val)` whose underlying frame `(W, R)` validates `Π`. -/
theorem sound {«Π» : Set PathAxiom} {φ : TenseFormula V} (h : KtPiProvable «Π» φ)
    {W : Type w} {R : W → W → Prop} (hPi : ∀ F ∈ «Π», F.ValidOn R)
    (val : V → W → Prop) (w : W) : φ.Satisfies R val w := by
  induction h generalizing w with
  | ax_k => simp only [TenseFormula.satisfies_imp]; exact fun hφ _ ↦ hφ
  | ax_s => simp only [TenseFormula.satisfies_imp]; exact fun h₁ h₂ hφ ↦ h₁ hφ (h₂ hφ)
  | ax_contra =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_neg]
    exact fun h hψ ↦ Classical.byContradiction fun hφ ↦ h hφ hψ
  | ax_top => exact trivial
  | ax_bot => simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_bot]; exact False.elim
  | ax_and_left =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_and]; exact And.left
  | ax_and_right =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_and]; exact And.right
  | ax_and_intro =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_and]; exact And.intro
  | ax_or_left => simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_or]; exact Or.inl
  | ax_or_right => simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_or]; exact Or.inr
  | ax_or_elim =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_or]
    exact fun h₁ h₂ h ↦ h.elim h₁ h₂
  | ax_k_fbox =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_fbox]
    exact fun h₁ h₂ u hu ↦ h₁ u hu (h₂ u hu)
  | ax_k_pbox =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_pbox]
    exact fun h₁ h₂ u hu ↦ h₁ u hu (h₂ u hu)
  | ax_gp =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_fbox, TenseFormula.satisfies_pdia]
    exact fun hφ u hu ↦ ⟨w, hu, hφ⟩
  | ax_hf =>
    simp only [TenseFormula.satisfies_imp, TenseFormula.satisfies_pbox, TenseFormula.satisfies_fdia]
    exact fun hφ u hu ↦ ⟨w, hu, hφ⟩
  | ax_path hF φ => exact (hPi _ hF).satisfies val φ w
  | mp _ _ ih₁ ih₂ => exact (TenseFormula.satisfies_imp R val w _ _).mp (ih₁ w) (ih₂ w)
  | nec_fbox _ ih => exact fun u _ ↦ ih u
  | nec_pbox _ ih => exact fun u _ ↦ ih u

/-- Frame-validity soundness of `KtPiProvable`: every theorem of $\mathbf{Kt}_\Pi$ is valid on
every $\Pi$-frame `(W, R)`. -/
theorem validOn_of_provable {«Π» : Set PathAxiom} {φ : TenseFormula V} (h : KtPiProvable «Π» φ)
    {W : Type w} {R : W → W → Prop} (hPi : ∀ F ∈ «Π», F.ValidOn R) : φ.ValidOn R :=
  fun val w ↦ h.sound hPi val w

end KtPiProvable

end HilbertCalculus

/-! ### Non-vacuity and separation witnesses -/

/-- Non-vacuity and separation witness: on `ℤ`, the transitivity path axiom
$\Diamond_F \Diamond_F p \to \Diamond_F p$ is valid on `(ℤ, (· < ·))` and fails on the successor
frame `(ℤ, fun x y ↦ y = x + 1)`. -/
theorem exists_nontrivial_pathAxiom_validOn_and_not_validOn :
    ∃ (F : PathAxiom) (W : Type) (_ : Nontrivial W) (R₁ R₂ : W → W → Prop),
      F.ValidOn R₁ ∧ ¬ F.ValidOn R₂ := by
  let F : PathAxiom := ⟨.fwd, [.fwd, .fwd]⟩
  let R₁ : ℤ → ℤ → Prop := fun x y ↦ x < y
  let R₂ : ℤ → ℤ → Prop := fun x y ↦ y = x + 1
  refine ⟨F, ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, R₁, R₂, ?_, ?_⟩
  · rw [PathAxiom.validOn_iff_pathRel]; intro x y hpath
    simp only [F, TenseModality.pathRel_cons, TenseModality.pathRel_nil,
      TenseModality.rel_fdia, exists_eq_right] at hpath ⊢
    obtain ⟨z, hxz, hzy⟩ := hpath; exact lt_trans hxz hzy
  · rw [PathAxiom.validOn_iff_pathRel]; push Not
    exact ⟨0, 2, by simp [F, R₂], by simp [F, R₂]⟩

/-- Non-vacuity witness for `RelPathClosure`: under the transitivity path axiom
`Π = {⟨.fwd, [.fwd, .fwd]⟩}` and chain `R = [⟨0, 1⟩, ⟨1, 2⟩]`, `RelPathClosure Π R 0 2` holds
even though `⟨0, 2⟩ ∉ R` and `⟨2, 0⟩ ∉ R`. -/
theorem exists_nontrivial_relPathClosure_not_mem :
    ∃ («Π» : Set PathAxiom) (R : List (TenseRelAtom ℤ)) (x y : ℤ),
      x ≠ y ∧ ⟨x, y⟩ ∉ R ∧ ⟨y, x⟩ ∉ R ∧ RelPathClosure «Π» R x y := by
  let F : PathAxiom := ⟨.fwd, [.fwd, .fwd]⟩
  let R : List (TenseRelAtom ℤ) := [⟨0, 1⟩, ⟨1, 2⟩]
  refine ⟨{F}, R, 0, 2, by omega, by simp [R], by simp [R], ?_⟩
  have h01 : (⟨0, 1⟩ : TenseRelAtom ℤ) ∈ R := by simp [R]
  have h12 : (⟨1, 2⟩ : TenseRelAtom ℤ) ∈ R := by simp [R]
  exact (relPathClosure_iff {F} R 0 2).mpr
    ⟨[.fwd, .fwd], .fwd h01 (.fwd h12 (.nil 2)), PathAxiom.Completion.mem (Set.mem_singleton F)⟩

end PaperLib.TenseLogic

end
