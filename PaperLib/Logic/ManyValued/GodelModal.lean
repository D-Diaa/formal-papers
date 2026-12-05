module

public import PaperLib.Logic.Propositional.BasicLogic.GodelLogic
public import PaperLib.Logic.ManyValued.FuzzyImplication
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Bi-Modal Gödel Fuzzy Logic `K(G)`: Syntax, Kripke Semantics, and Calculus

This module formalizes Caicedo–Rodriguez's bi-modal Gödel fuzzy logic `K(G)` and arbitrary
axiomatic extensions `ExtProvable Ax`. We define the bi-modal language `BiModalFormula P`,
the propositional translation
`BiModalFormula.toBLFormula : BiModalFormula P → BLFormula (ModalAtom P)` establishing
`BiModalFormula P ≃ BLFormula (ModalAtom P)`, standard `[0, 1]`-valued Gödel–Kripke evaluation
over fuzzy relations `R : W → W → unitInterval` and valuations `e : W → P → unitInterval`
(`BiModalFormula.eval`, `BiModalFormula.ValidIn`, `Valid`), soundness for axiomatic extensions,
the reduction of modal derivability to propositional Gödel logic over modal theorems
(`ExtProvable.iff_godelProvable`), and syntactic derivations of `(Nec_◇)` and the key theorems
`(T1)–(T5)`.

## Main declarations

- `GodelModal.BiModalFormula`, `GodelModal.ModalAtom`, `GodelModal.biModalEquivBL`: bi-modal Gödel
  formulas over `P`, modalized atoms, and equivalence with `BLFormula (ModalAtom P)`.
- `GodelModal.BiModalFormula.eval`, `GodelModal.BiModalFormula.ValidIn`, `GodelModal.Valid`,
  `GodelModal.Entails`: `[0, 1]`-valued Gödel–Kripke semantics.
- `GodelModal.ExtProvable`, `GodelModal.Provable`, `GodelModal.ThExt`, `GodelModal.ThK`:
  axiomatic Hilbert calculus for `K(G)` (including `(F_◇) : ¬◇⊥`) and its extensions.
- `GodelModal.ExtProvable.eval_eq_one`, `GodelModal.ExtProvable.iff_godelProvable`: Kripke
  soundness and reduction to propositional Gödel provability.
- `GodelModal.ExtProvable.nec_dia`, `GodelModal.ExtProvable.t1`, `GodelModal.ExtProvable.t2`,
  `GodelModal.ExtProvable.t3`, `GodelModal.ExtProvable.t4`, `GodelModal.ExtProvable.t5`:
  derivability of the diamond necessitation rule and theorems `(T1)–(T5)`.
-/

@[expose] public section

namespace GodelModal

open PaperLib

section Syntax

/-- Formulas of bi-modal Gödel fuzzy logic over atomic variables `p : P`, built from atoms, falsity
`bot`, conjunction `conj`, implication `impl`, necessity `box`, and possibility `dia`. -/
inductive BiModalFormula (P : Type*) : Type _ where
  /-- Atomic propositional variable `p : P`. -/
  | atom : P → BiModalFormula P
  /-- Falsity constant `⊥`. -/
  | bot : BiModalFormula P
  /-- Conjunction `φ ∧ ψ`. -/
  | conj : BiModalFormula P → BiModalFormula P → BiModalFormula P
  /-- Implication `φ → ψ`. -/
  | impl : BiModalFormula P → BiModalFormula P → BiModalFormula P
  /-- Necessity modality `□ φ`. -/
  | box : BiModalFormula P → BiModalFormula P
  /-- Possibility modality `◇ φ`. -/
  | dia : BiModalFormula P → BiModalFormula P
  deriving DecidableEq

namespace BiModalFormula

variable {P Q R : Type*}

instance instInhabited : Inhabited (BiModalFormula P) := ⟨.bot⟩

/-- Defined truth constant `⊤ := ⊥ → ⊥`. -/
def top : BiModalFormula P := .impl .bot .bot

/-- Definitional unfolding of `top`. -/
@[grind =] lemma top_def : (top : BiModalFormula P) = .impl .bot .bot := rfl

/-- Defined syntactic negation `¬ φ := φ → ⊥`. -/
def neg (φ : BiModalFormula P) : BiModalFormula P := .impl φ .bot

/-- Definitional unfolding of `neg`. -/
@[grind =] lemma neg_def (φ : BiModalFormula P) : φ.neg = .impl φ .bot := rfl

/-- Defined bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : BiModalFormula P) : BiModalFormula P := .conj (.impl φ ψ) (.impl ψ φ)

/-- Definitional unfolding of `iff`. -/
@[grind =] lemma iff_def (φ ψ : BiModalFormula P) : φ.iff ψ = .conj (.impl φ ψ) (.impl ψ φ) := rfl

/-- Defined lattice meet `φ ∧ ψ := φ ∧ (φ → ψ)`. -/
def meet (φ ψ : BiModalFormula P) : BiModalFormula P := .conj φ (.impl φ ψ)

/-- Definitional unfolding of `meet`. -/
@[grind =] lemma meet_def (φ ψ : BiModalFormula P) : φ.meet ψ = .conj φ (.impl φ ψ) := rfl

/-- Defined lattice join `φ ∨ ψ := ((φ → ψ) → ψ) ∧ ((ψ → φ) → φ)`. -/
def join (φ ψ : BiModalFormula P) : BiModalFormula P :=
  meet (.impl (.impl φ ψ) ψ) (.impl (.impl ψ φ) φ)

/-- Definitional unfolding of `join`. -/
@[grind =] lemma join_def (φ ψ : BiModalFormula P) :
    φ.join ψ = meet (.impl (.impl φ ψ) ψ) (.impl (.impl ψ φ) φ) := rfl

theorem bot_ne_top : (.bot : BiModalFormula P) ≠ top := nofun

instance instNontrivial : Nontrivial (BiModalFormula P) := ⟨⟨.bot, top, bot_ne_top⟩⟩

/-- Structural size `ℓ(φ)` of a bi-modal formula. -/
def size : BiModalFormula P → ℕ
  | .atom _ => 1
  | .bot => 1
  | .conj φ ψ => φ.size + ψ.size + 1
  | .impl φ ψ => φ.size + ψ.size + 1
  | .box φ => φ.size + 1
  | .dia φ => φ.size + 1

@[simp, grind =] lemma size_atom (p : P) : (BiModalFormula.atom p).size = 1 := rfl

@[simp, grind =] lemma size_bot : (BiModalFormula.bot : BiModalFormula P).size = 1 := rfl

@[simp, grind =] lemma size_conj (φ ψ : BiModalFormula P) :
    (φ.conj ψ).size = φ.size + ψ.size + 1 := rfl

@[simp, grind =] lemma size_impl (φ ψ : BiModalFormula P) :
    (φ.impl ψ).size = φ.size + ψ.size + 1 := rfl

@[simp, grind =] lemma size_box (φ : BiModalFormula P) : φ.box.size = φ.size + 1 := rfl

@[simp, grind =] lemma size_dia (φ : BiModalFormula P) : φ.dia.size = φ.size + 1 := rfl

lemma size_pos (φ : BiModalFormula P) : 0 < φ.size := by
  cases φ <;> simp

/-- Functorial variable renaming `BiModalFormula.map`. -/
def map (f : P → Q) : BiModalFormula P → BiModalFormula Q
  | .atom p => .atom (f p)
  | .bot => .bot
  | .conj φ ψ => .conj (φ.map f) (ψ.map f)
  | .impl φ ψ => .impl (φ.map f) (ψ.map f)
  | .box φ => .box (φ.map f)
  | .dia φ => .dia (φ.map f)

@[simp, grind =] lemma map_atom (f : P → Q) (p : P) : (atom p).map f = atom (f p) := rfl

@[simp, grind =] lemma map_bot (f : P → Q) : (bot : BiModalFormula P).map f = bot := rfl

@[simp, grind =] lemma map_conj (f : P → Q) (φ ψ : BiModalFormula P) :
    (φ.conj ψ).map f = (φ.map f).conj (ψ.map f) := rfl

@[simp, grind =] lemma map_impl (f : P → Q) (φ ψ : BiModalFormula P) :
    (φ.impl ψ).map f = (φ.map f).impl (ψ.map f) := rfl

@[simp, grind =] lemma map_box (f : P → Q) (φ : BiModalFormula P) :
    φ.box.map f = (φ.map f).box := rfl

@[simp, grind =] lemma map_dia (f : P → Q) (φ : BiModalFormula P) :
    φ.dia.map f = (φ.map f).dia := rfl

@[simp, grind =] lemma map_top (f : P → Q) : (top : BiModalFormula P).map f = top := rfl

@[simp, grind =] lemma map_neg (f : P → Q) (φ : BiModalFormula P) : φ.neg.map f = (φ.map f).neg :=
  rfl

@[simp, grind =] lemma map_iff (f : P → Q) (φ ψ : BiModalFormula P) :
    (φ.iff ψ).map f = (φ.map f).iff (ψ.map f) := rfl

@[simp, grind =] lemma map_meet (f : P → Q) (φ ψ : BiModalFormula P) :
    (φ.meet ψ).map f = (φ.map f).meet (ψ.map f) := rfl

@[simp, grind =] lemma map_join (f : P → Q) (φ ψ : BiModalFormula P) :
    (φ.join ψ).map f = (φ.map f).join (ψ.map f) := rfl

@[simp, grind =] theorem map_id (φ : BiModalFormula P) : φ.map id = φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [map_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [map_impl, ih₁, ih₂]
  | box _ ih => rw [map_box, ih]
  | dia _ ih => rw [map_dia, ih]

@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : BiModalFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [map_conj, map_conj, map_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [map_impl, map_impl, map_impl, ih₁, ih₂]
  | box _ ih => rw [map_box, map_box, map_box, ih]
  | dia _ ih => rw [map_dia, map_dia, map_dia, ih]

/-- Finite set of propositional variables occurring in a `BiModalFormula P`. -/
def atoms [DecidableEq P] : BiModalFormula P → Finset P
  | .atom p => {p}
  | .bot => ∅
  | .conj φ ψ => φ.atoms ∪ ψ.atoms
  | .impl φ ψ => φ.atoms ∪ ψ.atoms
  | .box φ => φ.atoms
  | .dia φ => φ.atoms

@[simp, grind =] lemma atoms_atom [DecidableEq P] (p : P) : (atom p).atoms = {p} := rfl

@[simp, grind =] lemma atoms_bot [DecidableEq P] : (bot : BiModalFormula P).atoms = ∅ := rfl

@[simp, grind =] lemma atoms_conj [DecidableEq P] (φ ψ : BiModalFormula P) :
    (φ.conj ψ).atoms = φ.atoms ∪ ψ.atoms := rfl

@[simp, grind =] lemma atoms_impl [DecidableEq P] (φ ψ : BiModalFormula P) :
    (φ.impl ψ).atoms = φ.atoms ∪ ψ.atoms := rfl

@[simp, grind =] lemma atoms_box [DecidableEq P] (φ : BiModalFormula P) :
    φ.box.atoms = φ.atoms := rfl

@[simp, grind =] lemma atoms_dia [DecidableEq P] (φ : BiModalFormula P) :
    φ.dia.atoms = φ.atoms := rfl

/-- Finite set of structural subformulas of `φ`. -/
def subformulas [DecidableEq P] : BiModalFormula P → Finset (BiModalFormula P)
  | .atom p => {.atom p}
  | .bot => {.bot}
  | .conj φ ψ => insert (.conj φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .impl φ ψ => insert (.impl φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .box φ => insert (.box φ) φ.subformulas
  | .dia φ => insert (.dia φ) φ.subformulas

lemma self_mem_subformulas [DecidableEq P] (φ : BiModalFormula P) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

lemma subformulas_trans [DecidableEq P] {φ ψ χ : BiModalFormula P}
    (h1 : ψ ∈ φ.subformulas) (h2 : χ ∈ ψ.subformulas) : χ ∈ φ.subformulas := by
  induction φ with
  | atom p | bot =>
    simp only [subformulas, Finset.mem_singleton] at h1
    exact h1 ▸ h2
  | conj a b iha ihb | impl a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h1 ⊢
    rcases h1 with rfl | ha | hb
    · simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h2
      rcases h2 with rfl | h2a | h2b
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h2a)
      · exact Or.inr (Or.inr h2b)
    · exact Or.inr (Or.inl (iha ha))
    · exact Or.inr (Or.inr (ihb hb))
  | box a iha =>
    simp only [subformulas, Finset.mem_insert] at h1 ⊢
    rcases h1 with rfl | ha
    · simpa only [subformulas, Finset.mem_insert] using h2
    · exact Or.inr (iha ha)
  | dia a iha =>
    simp only [subformulas, Finset.mem_insert] at h1 ⊢
    rcases h1 with rfl | ha
    · simpa only [subformulas, Finset.mem_insert] using h2
    · exact Or.inr (iha ha)

lemma size_le_of_mem_subformulas [DecidableEq P] {φ ψ : BiModalFormula P}
    (h : ψ ∈ φ.subformulas) : ψ.size ≤ φ.size := by
  induction φ with
  | atom _ | bot =>
    simp only [subformulas, Finset.mem_singleton] at h
    exact h ▸ le_rfl
  | conj a b iha ihb | impl a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact le_rfl
    · exact (iha ha).trans (by simp only [size_conj, size_impl]; omega)
    · exact (ihb hb).trans (by simp only [size_conj, size_impl]; omega)
  | box a iha | dia a iha =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | ha
    · exact le_rfl
    · exact (iha ha).trans (by simp only [size_box, size_dia]; omega)

/-- Upper bound `(φ.subformulas).card ≤ φ.size`. -/
theorem card_subformulas_le_size [DecidableEq P] (φ : BiModalFormula P) :
    φ.subformulas.card ≤ φ.size := by
  induction φ with
  | atom _ | bot => simp [subformulas]
  | conj a b iha ihb | impl a b iha ihb =>
    simp only [subformulas, size_conj, size_impl]
    calc
      (insert _ (a.subformulas ∪ b.subformulas)).card
        ≤ (a.subformulas ∪ b.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ a.subformulas.card + b.subformulas.card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ a.size + b.size + 1 := Nat.add_le_add_right (Nat.add_le_add iha ihb) 1
  | box a iha | dia a iha =>
    simp only [subformulas, size_box, size_dia]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right iha 1)

/-- Predicate expressing closure of a finite formula set under subformulas. -/
def IsSubformulaClosed (S : Finset (BiModalFormula P)) : Prop :=
  (∀ ⦃φ ψ⦄, BiModalFormula.conj φ ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
  (∀ ⦃φ ψ⦄, BiModalFormula.impl φ ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
  (∀ ⦃φ⦄, BiModalFormula.box φ ∈ S → φ ∈ S) ∧
  (∀ ⦃φ⦄, BiModalFormula.dia φ ∈ S → φ ∈ S)

lemma isSubformulaClosed_subformulas [DecidableEq P] (φ : BiModalFormula P) :
    IsSubformulaClosed φ.subformulas := by
  refine ⟨fun a b h ↦ ⟨subformulas_trans h (by simp [subformulas, self_mem_subformulas]),
    subformulas_trans h (by simp [subformulas, self_mem_subformulas])⟩,
    fun a b h ↦ ⟨subformulas_trans h (by simp [subformulas, self_mem_subformulas]),
      subformulas_trans h (by simp [subformulas, self_mem_subformulas])⟩,
    fun a h ↦ subformulas_trans h (by simp [subformulas, self_mem_subformulas]),
    fun a h ↦ subformulas_trans h (by simp [subformulas, self_mem_subformulas])⟩

lemma isSubformulaClosed_subformulas_pair_right {S : Finset (BiModalFormula P)}
    (hS : IsSubformulaClosed S) :
    (∀ ⦃φ ψ⦄, BiModalFormula.conj φ ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
    (∀ ⦃φ ψ⦄, BiModalFormula.impl φ ψ ∈ S → φ ∈ S ∧ ψ ∈ S) :=
  ⟨hS.1, hS.2.1⟩

/-- Iterated conjunction of a list of bi-modal formulas. -/
def conjList : List (BiModalFormula P) → BiModalFormula P
  | [] => top
  | φ :: l => .conj φ (conjList l)

@[simp, grind =] lemma conjList_nil : conjList ([] : List (BiModalFormula P)) = top := rfl

@[simp, grind =] lemma conjList_cons (φ : BiModalFormula P) (l : List (BiModalFormula P)) :
    conjList (φ :: l) = .conj φ (conjList l) := rfl

/-- Iterated disjunction of a list of bi-modal formulas. -/
def disjList : List (BiModalFormula P) → BiModalFormula P
  | [] => .bot
  | φ :: l => φ.join (disjList l)

@[simp, grind =] lemma disjList_nil : disjList ([] : List (BiModalFormula P)) = .bot := rfl

@[simp, grind =] lemma disjList_cons (φ : BiModalFormula P) (l : List (BiModalFormula P)) :
    disjList (φ :: l) = φ.join (disjList l) := rfl

end BiModalFormula

end Syntax

section PropositionalTranslation

/-- Propositional atoms for translating bi-modal formulas into `BLFormula (ModalAtom P)`:
original variables `p : P`, boxed formulas `□ φ`, and diamonded formulas `◇ φ`. -/
inductive ModalAtom (P : Type*) : Type _ where
  /-- Propositional atom `p : P`. -/
  | var : P → ModalAtom P
  /-- Boxed modal atom representing `□ φ`. -/
  | box : BiModalFormula P → ModalAtom P
  /-- Diamonded modal atom representing `◇ φ`. -/
  | dia : BiModalFormula P → ModalAtom P
  deriving DecidableEq

/-- View a bi-modal formula as a propositional `BLFormula (ModalAtom P)` by treating top-level
modalized subformulas `□ ψ` and `◇ ψ` as atomic variables. -/
def BiModalFormula.toBLFormula {P : Type*} : BiModalFormula P → BLFormula (ModalAtom P)
  | .atom p => .atom (.var p)
  | .bot => .bot
  | .conj φ ψ => .conj φ.toBLFormula ψ.toBLFormula
  | .impl φ ψ => .impl φ.toBLFormula ψ.toBLFormula
  | .box φ => .atom (.box φ)
  | .dia φ => .atom (.dia φ)

/-- Embed a `BLFormula (ModalAtom P)` back into `BiModalFormula P`. -/
def BiModalFormula.ofBLFormula {P : Type*} : BLFormula (ModalAtom P) → BiModalFormula P
  | .atom (.var p) => .atom p
  | .atom (.box φ) => .box φ
  | .atom (.dia φ) => .dia φ
  | .bot => .bot
  | .conj φ ψ => .conj (ofBLFormula φ) (ofBLFormula ψ)
  | .impl φ ψ => .impl (ofBLFormula φ) (ofBLFormula ψ)

namespace BiModalFormula

variable {P : Type*}

@[simp, grind =] lemma toBLFormula_atom (p : P) :
    (atom p).toBLFormula = BLFormula.atom (ModalAtom.var p) := rfl

@[simp, grind =] lemma toBLFormula_bot :
    (bot : BiModalFormula P).toBLFormula = BLFormula.bot := rfl

@[simp, grind =] lemma toBLFormula_conj (φ ψ : BiModalFormula P) :
    (φ.conj ψ).toBLFormula = .conj φ.toBLFormula ψ.toBLFormula := rfl

@[simp, grind =] lemma toBLFormula_impl (φ ψ : BiModalFormula P) :
    (φ.impl ψ).toBLFormula = .impl φ.toBLFormula ψ.toBLFormula := rfl

@[simp, grind =] lemma toBLFormula_box (φ : BiModalFormula P) :
    φ.box.toBLFormula = .atom (.box φ) := rfl

@[simp, grind =] lemma toBLFormula_dia (φ : BiModalFormula P) :
    φ.dia.toBLFormula = .atom (.dia φ) := rfl

@[simp, grind =] lemma toBLFormula_top :
    (top : BiModalFormula P).toBLFormula = BLFormula.top := rfl

@[simp, grind =] lemma toBLFormula_neg (φ : BiModalFormula P) :
    φ.neg.toBLFormula = BLFormula.neg φ.toBLFormula := rfl

@[simp, grind =] lemma toBLFormula_iff (φ ψ : BiModalFormula P) :
    (φ.iff ψ).toBLFormula = BLFormula.iff φ.toBLFormula ψ.toBLFormula := rfl

@[simp, grind =] lemma toBLFormula_meet (φ ψ : BiModalFormula P) :
    (φ.meet ψ).toBLFormula = BLFormula.meet φ.toBLFormula ψ.toBLFormula := rfl

@[simp, grind =] lemma toBLFormula_join (φ ψ : BiModalFormula P) :
    (φ.join ψ).toBLFormula = BLFormula.join φ.toBLFormula ψ.toBLFormula := rfl

@[simp, grind =] lemma toBLFormula_conjList (l : List (BiModalFormula P)) :
    (conjList l).toBLFormula = GodelLogic.conjList (l.map toBLFormula) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [conjList, ih]

@[simp, grind =] lemma toBLFormula_disjList (l : List (BiModalFormula P)) :
    (disjList l).toBLFormula = GodelLogic.disjList (l.map toBLFormula) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [disjList, ih]

@[simp, grind =] lemma ofBLFormula_atom_var (p : P) :
    ofBLFormula (.atom (.var p)) = atom p := rfl

@[simp, grind =] lemma ofBLFormula_atom_box (φ : BiModalFormula P) :
    ofBLFormula (.atom (.box φ)) = box φ := rfl

@[simp, grind =] lemma ofBLFormula_atom_dia (φ : BiModalFormula P) :
    ofBLFormula (.atom (.dia φ)) = dia φ := rfl

@[simp, grind =] lemma ofBLFormula_bot :
    ofBLFormula (.bot : BLFormula (ModalAtom P)) = bot := rfl

@[simp, grind =] lemma ofBLFormula_conj (φ ψ : BLFormula (ModalAtom P)) :
    ofBLFormula (.conj φ ψ) = .conj (ofBLFormula φ) (ofBLFormula ψ) := rfl

@[simp, grind =] lemma ofBLFormula_impl (φ ψ : BLFormula (ModalAtom P)) :
    ofBLFormula (.impl φ ψ) = .impl (ofBLFormula φ) (ofBLFormula ψ) := rfl

@[simp, grind =] lemma ofBLFormula_top :
    ofBLFormula (BLFormula.top : BLFormula (ModalAtom P)) = top := rfl

@[simp, grind =] lemma ofBLFormula_neg (φ : BLFormula (ModalAtom P)) :
    ofBLFormula (BLFormula.neg φ) = (ofBLFormula φ).neg := rfl

@[simp, grind =] lemma ofBLFormula_iff (φ ψ : BLFormula (ModalAtom P)) :
    ofBLFormula (BLFormula.iff φ ψ) = (ofBLFormula φ).iff (ofBLFormula ψ) := rfl

@[simp, grind =] lemma ofBLFormula_meet (φ ψ : BLFormula (ModalAtom P)) :
    ofBLFormula (BLFormula.meet φ ψ) = (ofBLFormula φ).meet (ofBLFormula ψ) := rfl

@[simp, grind =] lemma ofBLFormula_join (φ ψ : BLFormula (ModalAtom P)) :
    ofBLFormula (BLFormula.join φ ψ) = (ofBLFormula φ).join (ofBLFormula ψ) := rfl

@[simp, grind =] lemma ofBLFormula_toBLFormula (φ : BiModalFormula P) :
    ofBLFormula φ.toBLFormula = φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ | dia _ => rfl

@[simp, grind =] lemma toBLFormula_ofBLFormula (φ : BLFormula (ModalAtom P)) :
    (ofBLFormula φ).toBLFormula = φ := by
  induction φ with
  | atom a => cases a <;> rfl
  | bot => rfl
  | conj _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma toBLFormula_injective : Function.Injective (toBLFormula (P := P)) :=
  fun _ _ h ↦ by simpa using congrArg ofBLFormula h

lemma ofBLFormula_injective : Function.Injective (ofBLFormula (P := P)) :=
  fun _ _ h ↦ by simpa using congrArg toBLFormula h

end BiModalFormula

/-- Equivalence `BiModalFormula P ≃ BLFormula (ModalAtom P)` identifying bi-modal formulas
with propositional `BL`-formulas over `ModalAtom P`. -/
def biModalEquivBL (P : Type*) : BiModalFormula P ≃ BLFormula (ModalAtom P) where
  toFun := BiModalFormula.toBLFormula
  invFun := BiModalFormula.ofBLFormula
  left_inv := BiModalFormula.ofBLFormula_toBLFormula
  right_inv := BiModalFormula.toBLFormula_ofBLFormula

@[simp, grind =] lemma biModalEquivBL_apply {P : Type*} (φ : BiModalFormula P) :
    biModalEquivBL P φ = φ.toBLFormula := rfl

@[simp, grind =] lemma biModalEquivBL_symm_apply {P : Type*} (φ : BLFormula (ModalAtom P)) :
    (biModalEquivBL P).symm φ = BiModalFormula.ofBLFormula φ := rfl

private def encodeBiModal {P : Type*} [Encodable P] : BiModalFormula P → ℕ
  | .atom p => 6 * Encodable.encode p
  | .bot => 1
  | .conj φ ψ => 6 * Nat.pair (encodeBiModal φ) (encodeBiModal ψ) + 2
  | .impl φ ψ => 6 * Nat.pair (encodeBiModal φ) (encodeBiModal ψ) + 3
  | .box φ => 6 * encodeBiModal φ + 4
  | .dia φ => 6 * encodeBiModal φ + 5

private lemma encodeBiModal_injective {P : Type*} [Encodable P] :
    Function.Injective (encodeBiModal (P := P)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | atom p =>
    cases ψ with
    | atom q =>
      dsimp only [encodeBiModal] at h
      have h' : Encodable.encode p = Encodable.encode q := by omega
      exact congrArg BiModalFormula.atom (Encodable.encode_injective h')
    | bot | conj _ _ | impl _ _ | box _ | dia _ =>
      dsimp only [encodeBiModal] at h; omega
  | bot =>
    cases ψ with
    | bot => rfl
    | atom _ | conj _ _ | impl _ _ | box _ | dia _ =>
      dsimp only [encodeBiModal] at h; omega
  | conj α₁ α₂ ih₁ ih₂ =>
    cases ψ with
    | conj β₁ β₂ =>
      dsimp only [encodeBiModal] at h
      have hp : Nat.pair (encodeBiModal α₁) (encodeBiModal α₂) =
          Nat.pair (encodeBiModal β₁) (encodeBiModal β₂) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      exact congrArg₂ BiModalFormula.conj (ih₁ hpair.1) (ih₂ hpair.2)
    | atom _ | bot | impl _ _ | box _ | dia _ =>
      dsimp only [encodeBiModal] at h; omega
  | impl α₁ α₂ ih₁ ih₂ =>
    cases ψ with
    | impl β₁ β₂ =>
      dsimp only [encodeBiModal] at h
      have hp : Nat.pair (encodeBiModal α₁) (encodeBiModal α₂) =
          Nat.pair (encodeBiModal β₁) (encodeBiModal β₂) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      exact congrArg₂ BiModalFormula.impl (ih₁ hpair.1) (ih₂ hpair.2)
    | atom _ | bot | conj _ _ | box _ | dia _ =>
      dsimp only [encodeBiModal] at h; omega
  | box α ih =>
    cases ψ with
    | box β =>
      dsimp only [encodeBiModal] at h
      exact congrArg BiModalFormula.box (ih (by omega))
    | atom _ | bot | conj _ _ | impl _ _ | dia _ =>
      dsimp only [encodeBiModal] at h; omega
  | dia α ih =>
    cases ψ with
    | dia β =>
      dsimp only [encodeBiModal] at h
      exact congrArg BiModalFormula.dia (ih (by omega))
    | atom _ | bot | conj _ _ | impl _ _ | box _ =>
      dsimp only [encodeBiModal] at h; omega

/-- Countability of `BiModalFormula P` whenever `P` is countable. -/
theorem countable_biModalFormula {P : Type*} [Countable P] : Countable (BiModalFormula P) := by
  rcases nonempty_encodable P with ⟨_⟩
  exact encodeBiModal_injective.countable

/-- Countability of `ModalAtom P` whenever `P` is countable. -/
theorem countable_modalAtom {P : Type*} [Countable P] : Countable (ModalAtom P) := by
  have : Countable (BiModalFormula P) := countable_biModalFormula
  let f : ModalAtom P → P ⊕ BiModalFormula P ⊕ BiModalFormula P
    | .var p => Sum.inl p
    | .box φ => Sum.inr (Sum.inl φ)
    | .dia φ => Sum.inr (Sum.inr φ)
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f]
  exact hf.countable

end PropositionalTranslation

section KripkeSemantics

open unitInterval

namespace BiModalFormula

variable {W P Q : Type*}

/-- Recursive `[0, 1]`-valued truth evaluation in a Gödel–Kripke model `(W, R, e)` at world `w`. -/
noncomputable def eval (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) : BiModalFormula P → unitInterval
  | .atom p => e w p
  | .bot => 0
  | .conj φ ψ => min (φ.eval R e w) (ψ.eval R e w)
  | .impl φ ψ => godelImplication (φ.eval R e w) (ψ.eval R e w)
  | .box φ => ⨅ w' : W, godelImplication (R w w') (φ.eval R e w')
  | .dia φ => ⨆ w' : W, min (R w w') (φ.eval R e w')

@[simp, grind =] lemma eval_atom (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (p : P) : (atom p).eval R e w = e w p := rfl

@[simp, grind =] lemma eval_bot (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) : (bot : BiModalFormula P).eval R e w = 0 := rfl

@[simp, grind =] lemma eval_conj (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (φ ψ : BiModalFormula P) :
    (φ.conj ψ).eval R e w = min (φ.eval R e w) (ψ.eval R e w) := rfl

@[simp, grind =] lemma eval_impl (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (φ ψ : BiModalFormula P) :
    (φ.impl ψ).eval R e w = godelImplication (φ.eval R e w) (ψ.eval R e w) := rfl

@[simp, grind =] lemma eval_box (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (φ : BiModalFormula P) :
    φ.box.eval R e w = ⨅ w' : W, godelImplication (R w w') (φ.eval R e w') := rfl

@[simp, grind =] lemma eval_dia (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (φ : BiModalFormula P) :
    φ.dia.eval R e w = ⨆ w' : W, min (R w w') (φ.eval R e w') := rfl

@[simp, grind =] lemma eval_top (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) : (top : BiModalFormula P).eval R e w = 1 := by
  simp [top_def, godelImplication_apply]

@[simp, grind =] lemma eval_neg (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (φ : BiModalFormula P) :
    φ.neg.eval R e w = godelImplication (φ.eval R e w) 0 := rfl

/-- Evaluation of a bi-modal formula at world `w` factors through propositional Gödel
evaluation `GodelLogic.eval` over `ModalAtom P`. -/
theorem eval_eq_godelEval (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (φ : BiModalFormula P) :
    φ.eval R e w = GodelLogic.eval
      (fun a : ModalAtom P ↦ match a with
        | .var p => e w p
        | .box ψ => ψ.box.eval R e w
        | .dia ψ => ψ.dia.eval R e w) φ.toBLFormula := by
  induction φ with
  | atom _ | bot | box _ | dia _ => rfl
  | conj α β ih₁ ih₂ => simp [ih₁, ih₂]
  | impl α β ih₁ ih₂ => simp [ih₁, ih₂]

@[simp, grind =] lemma eval_meet (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (φ ψ : BiModalFormula P) :
    (φ.meet ψ).eval R e w = min (φ.eval R e w) (ψ.eval R e w) := by
  rw [eval_eq_godelEval, toBLFormula_meet, GodelLogic.eval_meet,
    ← eval_eq_godelEval, ← eval_eq_godelEval]

@[simp, grind =] lemma eval_join (R : W → W → unitInterval) (e : W → P → unitInterval)
    (w : W) (φ ψ : BiModalFormula P) :
    (φ.join ψ).eval R e w = max (φ.eval R e w) (ψ.eval R e w) := by
  rw [eval_eq_godelEval, toBLFormula_join, GodelLogic.eval_join,
    ← eval_eq_godelEval, ← eval_eq_godelEval]

/-- Renaming propositional variables commutes with `BiModalFormula.eval`. -/
theorem eval_map (R : W → W → unitInterval) (e : W → Q → unitInterval)
    (f : P → Q) (w : W) (φ : BiModalFormula P) :
    (φ.map f).eval R e w = φ.eval R (fun v p ↦ e v (f p)) w := by
  induction φ generalizing w with
  | atom _ | bot => rfl
  | conj α β ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | impl α β ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box α ih => simp only [map_box, eval_box]; congr 1; funext v; simp [ih v]
  | dia α ih => simp only [map_dia, eval_dia]; congr 1; funext v; simp [ih v]

/-- A formula `φ` is valid in the Gödel–Kripke model `(W, R, e)` if `φ.eval R e w = 1`
at every world `w : W`. -/
def ValidIn (R : W → W → unitInterval) (e : W → P → unitInterval)
    (φ : BiModalFormula P) : Prop :=
  ∀ w : W, φ.eval R e w = 1

lemma validIn_def (R : W → W → unitInterval) (e : W → P → unitInterval)
    (φ : BiModalFormula P) :
    φ.ValidIn R e = ∀ w : W, φ.eval R e w = 1 := rfl

end BiModalFormula

/-- Validity of `φ : BiModalFormula P` across all nonempty Gödel–Kripke models with world type
in universe `w`. -/
def Valid.{w} {P : Type*} (φ : BiModalFormula P) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : W → W → unitInterval) (e : W → P → unitInterval),
    φ.ValidIn R e

lemma valid_def.{w} {P : Type*} (φ : BiModalFormula P) :
    Valid.{w} φ =
      ∀ (W : Type w) [Nonempty W] (R : W → W → unitInterval) (e : W → P → unitInterval),
        φ.ValidIn R e := rfl

/-- Global Gödel–Kripke semantic consequence `Γ ⊨ φ`. -/
def Entails.{w} {P : Type*} (Γ : Set (BiModalFormula P)) (φ : BiModalFormula P) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : W → W → unitInterval) (e : W → P → unitInterval),
    (∀ ψ ∈ Γ, ψ.ValidIn R e) → φ.ValidIn R e

lemma entails_def.{w} {P : Type*} (Γ : Set (BiModalFormula P)) (φ : BiModalFormula P) :
    Entails.{w} Γ φ =
      ∀ (W : Type w) [Nonempty W] (R : W → W → unitInterval) (e : W → P → unitInterval),
        (∀ ψ ∈ Γ, ψ.ValidIn R e) → φ.ValidIn R e := rfl

end KripkeSemantics

section Calculus

open unitInterval BiModalFormula

/-- Hilbert-style calculus for extensions of bi-modal Gödel logic `K(G)` by an axiom set `Ax`:
all propositional Gödel theorems over `ModalAtom P`, axioms `(K_□)`, `(K_◇)`, `(F_□)`, `(F_◇)`,
`(P)`, `(FS2)`, extra axioms in `Ax`, modus ponens, and restricted necessitation `(Nec)` applicable
to `∅`-theorems. -/
inductive ExtProvable {P : Type*} (Ax : Set (BiModalFormula P)) :
    Set (BiModalFormula P) → BiModalFormula P → Prop where
  /-- Assumption rule for `φ ∈ Γ`. -/
  | ax_mem {Γ φ} : φ ∈ Γ → ExtProvable Ax Γ φ
  /-- Extra modal axiom `φ ∈ Ax`. -/
  | extra {Γ φ} : φ ∈ Ax → ExtProvable Ax Γ φ
  /-- Lift any propositional Gödel tautology over `ModalAtom P`. -/
  | propositional {Γ} {φ : BLFormula (ModalAtom P)} :
      GodelLogic.Provable ∅ φ → ExtProvable Ax Γ (ofBLFormula φ)
  /-- Modus ponens: from `φ` and `φ → ψ` infer `ψ`. -/
  | mp {Γ φ ψ} : ExtProvable Ax Γ φ → ExtProvable Ax Γ (.impl φ ψ) → ExtProvable Ax Γ ψ
  /-- Distribution axiom `(K_□) : □(φ → ψ) → (□φ → □ψ)`. -/
  | k_box {Γ} (φ ψ : BiModalFormula P) :
      ExtProvable Ax Γ (.impl (.box (.impl φ ψ)) (.impl (.box φ) (.box ψ)))
  /-- Possibility disjunction distribution `(K_◇) : ◇(φ ∨ ψ) → (◇φ ∨ ◇ψ)`. -/
  | k_dia {Γ} (φ ψ : BiModalFormula P) :
      ExtProvable Ax Γ (.impl (.dia (φ.join ψ)) ((BiModalFormula.dia φ).join (.dia ψ)))
  /-- Necessitation axiom `(F_□) : □⊤`. -/
  | f_box {Γ} : ExtProvable Ax Γ (.box top)
  /-- Dual possibility falsity axiom `(F_◇) : ¬◇⊥`. -/
  | f_dia {Γ} : ExtProvable Ax Γ (.neg (.dia .bot))
  /-- Connecting monotonicity axiom `(P) : □(φ → ψ) → (◇φ → ◇ψ)`. -/
  | p_ax {Γ} (φ ψ : BiModalFormula P) :
      ExtProvable Ax Γ (.impl (.box (.impl φ ψ)) (.impl (.dia φ) (.dia ψ)))
  /-- Fischer Servi connecting axiom `(FS2) : (◇φ → □ψ) → □(φ → ψ)`. -/
  | fs2 {Γ} (φ ψ : BiModalFormula P) :
      ExtProvable Ax Γ (.impl (.impl (.dia φ) (.box ψ)) (.box (.impl φ ψ)))
  /-- Restricted necessitation `(Nec)`: from `∅ ⊢ φ` infer `Γ ⊢ □φ`. -/
  | nec {Γ φ} : ExtProvable Ax ∅ φ → ExtProvable Ax Γ (.box φ)

/-- Provability in base bi-modal Gödel logic `K(G)`. -/
def Provable {P : Type*} (Γ : Set (BiModalFormula P)) (φ : BiModalFormula P) : Prop :=
  ExtProvable ∅ Γ φ

lemma provable_def {P : Type*} (Γ : Set (BiModalFormula P)) (φ : BiModalFormula P) :
    Provable Γ φ = ExtProvable ∅ Γ φ := rfl

/-- Set of theorems (provable from `∅`) of the `Ax`-extension of `K(G)`. -/
def ThExt {P : Type*} (Ax : Set (BiModalFormula P)) : Set (BiModalFormula P) :=
  {φ | ExtProvable Ax ∅ φ}

@[simp, grind =] lemma mem_thExt {P : Type*} {Ax : Set (BiModalFormula P)} {φ : BiModalFormula P} :
    φ ∈ ThExt Ax ↔ ExtProvable Ax ∅ φ := Iff.rfl

/-- Set of theorems of base bi-modal Gödel logic `K(G)`. -/
def ThK (P : Type*) : Set (BiModalFormula P) := ThExt ∅

@[simp, grind =] lemma mem_thK {P : Type*} {φ : BiModalFormula P} :
    φ ∈ ThK P ↔ Provable ∅ φ := Iff.rfl

namespace ExtProvable

variable {P Q : Type*} {Ax Ax' Γ Δ : Set (BiModalFormula P)}

theorem mono_ax (hAx : Ax ⊆ Ax') {φ : BiModalFormula P} (h : ExtProvable Ax Γ φ) :
    ExtProvable Ax' Γ φ := by
  induction h with
  | ax_mem hm => exact ax_mem hm
  | extra hm => exact extra (hAx hm)
  | propositional hp => exact propositional hp
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | k_box a b => exact k_box a b
  | k_dia a b => exact k_dia a b
  | f_box => exact f_box
  | f_dia => exact f_dia
  | p_ax a b => exact p_ax a b
  | fs2 a b => exact fs2 a b
  | nec _ ih => exact nec ih

theorem mono (hΓΔ : Γ ⊆ Δ) {φ : BiModalFormula P} (h : ExtProvable Ax Γ φ) :
    ExtProvable Ax Δ φ := by
  induction h generalizing Δ with
  | ax_mem hm => exact ax_mem (hΓΔ hm)
  | extra hm => exact extra hm
  | propositional hp => exact propositional hp
  | mp _ _ ih₁ ih₂ => exact mp (ih₁ hΓΔ) (ih₂ hΓΔ)
  | k_box a b => exact k_box a b
  | k_dia a b => exact k_dia a b
  | f_box => exact f_box
  | f_dia => exact f_dia
  | p_ax a b => exact p_ax a b
  | fs2 a b => exact fs2 a b
  | nec h0 => exact nec h0

theorem of_forall_extProvable {φ : BiModalFormula P} (h : ExtProvable Ax Δ φ)
    (hΔ : ∀ ψ ∈ Δ, ExtProvable Ax Γ ψ) : ExtProvable Ax Γ φ := by
  induction h with
  | ax_mem hm => exact hΔ _ hm
  | extra hm => exact extra hm
  | propositional hp => exact propositional hp
  | mp _ _ ih₁ ih₂ => exact mp (ih₁ hΔ) (ih₂ hΔ)
  | k_box a b => exact k_box a b
  | k_dia a b => exact k_dia a b
  | f_box => exact f_box
  | f_dia => exact f_dia
  | p_ax a b => exact p_ax a b
  | fs2 a b => exact fs2 a b
  | nec h0 => exact nec h0

private def mapAtom (f : P → Q) : ModalAtom P → BLFormula (ModalAtom Q)
  | .var p => .atom (.var (f p))
  | .box φ => .atom (.box (φ.map f))
  | .dia φ => .atom (.dia (φ.map f))

private lemma ofBLFormula_bind_mapAtom (f : P → Q) (φ : BLFormula (ModalAtom P)) :
    ofBLFormula (φ.bind (mapAtom f)) = (ofBLFormula φ).map f := by
  induction φ with
  | atom a => cases a <;> rfl
  | bot => rfl
  | conj a b iha ihb => simp [iha, ihb]
  | impl a b iha ihb => simp [iha, ihb]

theorem map (f : P → Q) {φ : BiModalFormula P} (h : ExtProvable Ax Γ φ) :
    ExtProvable (BiModalFormula.map f '' Ax) (BiModalFormula.map f '' Γ) (φ.map f) := by
  induction h with
  | ax_mem hm => exact ax_mem ⟨_, hm, rfl⟩
  | extra hm => exact extra ⟨_, hm, rfl⟩
  | propositional hp =>
    have hb := GodelLogic.Provable.bind (mapAtom f) hp
    rw [Set.image_empty] at hb
    rw [← ofBLFormula_bind_mapAtom]
    exact propositional hb
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | k_box a b => simpa using k_box (a.map f) (b.map f)
  | k_dia a b => simpa using k_dia (a.map f) (b.map f)
  | f_box => simpa using f_box
  | f_dia => simpa using f_dia
  | p_ax a b => simpa using p_ax (a.map f) (b.map f)
  | fs2 a b => simpa using fs2 (a.map f) (b.map f)
  | nec _ ih =>
    rw [Set.image_empty] at ih
    simpa only [map_box] using nec ih

/-- Lift a propositional Gödel theorem written on `BLFormula` into `ExtProvable` via
`toBLFormula`. -/
theorem of_godel {φ : BiModalFormula P} (h : GodelLogic.Provable ∅ φ.toBLFormula) :
    ExtProvable Ax Γ φ := by
  simpa only [ofBLFormula_toBLFormula] using propositional (Ax := Ax) (Γ := Γ) h

/-- Reduction Lemma (Caicedo–Rodriguez Lemma 2.1):
`Γ ⊢_{K(G)+Ax} φ` if and only if `toBLFormula '' (Γ ∪ ThExt Ax) ⊢_G φ.toBLFormula`. -/
theorem iff_godelProvable {φ : BiModalFormula P} :
    ExtProvable Ax Γ φ ↔
      GodelLogic.Provable (toBLFormula '' (Γ ∪ ThExt Ax)) φ.toBLFormula := by
  constructor
  · intro h
    induction h with
    | ax_mem hm => exact GodelLogic.Provable.ax_mem ⟨_, Or.inl hm, rfl⟩
    | extra hm => exact GodelLogic.Provable.ax_mem ⟨_, Or.inr (extra hm), rfl⟩
    | propositional hp =>
      simpa only [toBLFormula_ofBLFormula] using hp.mono (Set.empty_subset _)
    | mp _ _ ih₁ ih₂ => exact GodelLogic.Provable.mp ih₁ ih₂
    | k_box a b => exact GodelLogic.Provable.ax_mem ⟨_, Or.inr (k_box a b), rfl⟩
    | k_dia a b => exact GodelLogic.Provable.ax_mem ⟨_, Or.inr (k_dia a b), rfl⟩
    | f_box => exact GodelLogic.Provable.ax_mem ⟨_, Or.inr f_box, rfl⟩
    | f_dia => exact GodelLogic.Provable.ax_mem ⟨_, Or.inr f_dia, rfl⟩
    | p_ax a b => exact GodelLogic.Provable.ax_mem ⟨_, Or.inr (p_ax a b), rfl⟩
    | fs2 a b => exact GodelLogic.Provable.ax_mem ⟨_, Or.inr (fs2 a b), rfl⟩
    | nec h0 => exact GodelLogic.Provable.ax_mem ⟨_, Or.inr (nec h0), rfl⟩
  · intro h
    rw [GodelLogic.provable_iff_hilbertProvable] at h
    suffices ∀ α : BLFormula (ModalAtom P),
        GodelLogic.HilbertProvable (toBLFormula '' (Γ ∪ ThExt Ax)) α →
        ExtProvable Ax Γ (ofBLFormula α) by
      simpa only [ofBLFormula_toBLFormula] using this φ.toBLFormula h
    intro α hH
    induction hH with
    | ax_mem hm =>
      obtain ⟨ψ, hψ, hEq⟩ := hm
      have hof : ofBLFormula ψ.toBLFormula = ψ := ofBLFormula_toBLFormula ψ
      rw [hEq] at hof
      rw [hof]
      rcases hψ with hΓ | hTh
      · exact ax_mem hΓ
      · exact hTh.mono (Set.empty_subset Γ)
    | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
    | a1 a b c => exact propositional (GodelLogic.Provable.a1 a b c)
    | a2 a b => exact propositional (GodelLogic.Provable.conj_le_left a b)
    | a3 a b => exact propositional (GodelLogic.Provable.conj_comm a b)
    | a4a a b c => exact propositional (GodelLogic.Provable.a4a a b c)
    | a4b a b c => exact propositional (GodelLogic.Provable.a4b a b c)
    | a6 a => exact propositional (GodelLogic.Provable.contraction a)
    | a7 a b c => exact propositional (GodelLogic.Provable.a7 a b c)
    | a8 a => exact propositional (GodelLogic.Provable.bot_impl a)

/-- Propositional Gödel helpers lifted to `ExtProvable`. -/
theorem top : ExtProvable Ax Γ (top : BiModalFormula P) :=
  of_godel GodelLogic.Provable.top

theorem impl_refl (φ : BiModalFormula P) : ExtProvable Ax Γ (.impl φ φ) :=
  of_godel (GodelLogic.Provable.impl_refl _)

theorem impl_trans {φ ψ χ : BiModalFormula P}
    (h₁ : ExtProvable Ax Γ (.impl φ ψ)) (h₂ : ExtProvable Ax Γ (.impl ψ χ)) :
    ExtProvable Ax Γ (.impl φ χ) :=
  iff_godelProvable.mpr (GodelLogic.Provable.impl_trans
    (iff_godelProvable.mp h₁) (iff_godelProvable.mp h₂))

theorem impl_k (φ ψ : BiModalFormula P) : ExtProvable Ax Γ (.impl φ (.impl ψ φ)) :=
  of_godel (GodelLogic.Provable.impl_k _ _)

theorem impl_exchange {φ ψ χ : BiModalFormula P}
    (h : ExtProvable Ax Γ (.impl φ (.impl ψ χ))) :
    ExtProvable Ax Γ (.impl ψ (.impl φ χ)) :=
  mp h (of_godel (GodelLogic.Provable.impl_exchange _ _ _))

theorem impl_contract {φ ψ : BiModalFormula P}
    (h : ExtProvable Ax Γ (.impl φ (.impl φ ψ))) :
    ExtProvable Ax Γ (.impl φ ψ) :=
  mp h (of_godel (GodelLogic.Provable.impl_contract _ _))

theorem impl_mono_right (φ : BiModalFormula P) {ψ χ : BiModalFormula P}
    (h : ExtProvable Ax Γ (.impl ψ χ)) :
    ExtProvable Ax Γ (.impl (.impl φ ψ) (.impl φ χ)) :=
  iff_godelProvable.mpr (GodelLogic.Provable.impl_mono_right _ (iff_godelProvable.mp h))

theorem impl_mono_left {φ ψ : BiModalFormula P}
    (h : ExtProvable Ax Γ (.impl φ ψ)) (χ : BiModalFormula P) :
    ExtProvable Ax Γ (.impl (.impl ψ χ) (.impl φ χ)) :=
  iff_godelProvable.mpr (GodelLogic.Provable.impl_mono_left (iff_godelProvable.mp h) _)

theorem conj_le_left (φ ψ : BiModalFormula P) : ExtProvable Ax Γ (.impl (.conj φ ψ) φ) :=
  of_godel (GodelLogic.Provable.conj_le_left _ _)

theorem conj_le_right (φ ψ : BiModalFormula P) : ExtProvable Ax Γ (.impl (.conj φ ψ) ψ) :=
  of_godel (GodelLogic.Provable.conj_le_right _ _)

theorem le_conj {φ ψ χ : BiModalFormula P}
    (h₁ : ExtProvable Ax Γ (.impl χ φ)) (h₂ : ExtProvable Ax Γ (.impl χ ψ)) :
    ExtProvable Ax Γ (.impl χ (.conj φ ψ)) :=
  iff_godelProvable.mpr (GodelLogic.Provable.le_conj
    (iff_godelProvable.mp h₁) (iff_godelProvable.mp h₂))

theorem conj_intro {φ ψ : BiModalFormula P}
    (hφ : ExtProvable Ax Γ φ) (hψ : ExtProvable Ax Γ ψ) :
    ExtProvable Ax Γ (.conj φ ψ) :=
  iff_godelProvable.mpr (GodelLogic.Provable.conj_intro
    (iff_godelProvable.mp hφ) (iff_godelProvable.mp hψ))

theorem bot_impl (φ : BiModalFormula P) : ExtProvable Ax Γ (.impl .bot φ) :=
  of_godel (GodelLogic.Provable.bot_impl _)

theorem impl_top (φ : BiModalFormula P) : ExtProvable Ax Γ (.impl φ BiModalFormula.top) :=
  of_godel (GodelLogic.Provable.impl_top _)

theorem le_join_left (φ ψ : BiModalFormula P) : ExtProvable Ax Γ (.impl φ (φ.join ψ)) :=
  of_godel (GodelLogic.Provable.le_join_left _ _)

theorem le_join_right (φ ψ : BiModalFormula P) : ExtProvable Ax Γ (.impl ψ (φ.join ψ)) :=
  of_godel (GodelLogic.Provable.le_join_right _ _)

theorem join_le {φ ψ χ : BiModalFormula P}
    (h₁ : ExtProvable Ax Γ (.impl φ χ)) (h₂ : ExtProvable Ax Γ (.impl ψ χ)) :
    ExtProvable Ax Γ (.impl (φ.join ψ) χ) :=
  iff_godelProvable.mpr (GodelLogic.Provable.join_le
    (iff_godelProvable.mp h₁) (iff_godelProvable.mp h₂))

theorem prelin_join (φ ψ : BiModalFormula P) :
    ExtProvable Ax Γ ((BiModalFormula.impl φ ψ).join (.impl ψ φ)) :=
  of_godel (GodelLogic.Provable.prelin_join _ _)

theorem iff_intro {φ ψ : BiModalFormula P}
    (h₁ : ExtProvable Ax Γ (.impl φ ψ)) (h₂ : ExtProvable Ax Γ (.impl ψ φ)) :
    ExtProvable Ax Γ (φ.iff ψ) :=
  iff_godelProvable.mpr (GodelLogic.Provable.iff_intro
    (iff_godelProvable.mp h₁) (iff_godelProvable.mp h₂))

theorem iff_elim_left {φ ψ : BiModalFormula P} (h : ExtProvable Ax Γ (φ.iff ψ)) :
    ExtProvable Ax Γ (.impl φ ψ) :=
  iff_godelProvable.mpr (GodelLogic.Provable.iff_elim_left (iff_godelProvable.mp h))

theorem iff_elim_right {φ ψ : BiModalFormula P} (h : ExtProvable Ax Γ (φ.iff ψ)) :
    ExtProvable Ax Γ (.impl ψ φ) :=
  iff_godelProvable.mpr (GodelLogic.Provable.iff_elim_right (iff_godelProvable.mp h))

/-- Every `ψ ∈ l` is provably implied by `conjList l`. -/
theorem conjList_le_mem {l : List (BiModalFormula P)} {ψ : BiModalFormula P} (hψ : ψ ∈ l) :
    ExtProvable Ax Γ (.impl (conjList l) ψ) := by
  rw [iff_godelProvable, toBLFormula_impl, toBLFormula_conjList]
  exact GodelLogic.Provable.conjList_le_mem (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)

/-- `Γ ⊢ conjList l` iff every member of `l` is provable from `Γ`. -/
theorem extProvable_conjList_iff {l : List (BiModalFormula P)} :
    ExtProvable Ax Γ (conjList l) ↔ ∀ ψ ∈ l, ExtProvable Ax Γ ψ := by
  constructor
  · intro h ψ hψ; exact mp h (conjList_le_mem hψ)
  · intro h
    induction l with
    | nil => exact top
    | cons a l ih => exact conj_intro (h a (by simp)) (ih fun ψ hψ ↦ h ψ (by simp [hψ]))

/-- Global deduction reduction for finite theories:
`T ⊢_{K(G)+Ax} φ` if and only if `∅ ⊢_{K(G)+Ax} conjList T → φ` whenever `T` is finite. -/
theorem extProvable_finset_iff_impl {T : Finset (BiModalFormula P)} {φ : BiModalFormula P} :
    ExtProvable Ax ↑T φ ↔ ExtProvable Ax ∅ (.impl (conjList T.toList) φ) := by
  rw [iff_godelProvable]
  constructor
  · intro h
    rw [iff_godelProvable, toBLFormula_impl, toBLFormula_conjList]
    have hsub : toBLFormula '' (↑T ∪ ThExt Ax) =
        (toBLFormula '' ↑T) ∪ (toBLFormula '' ThExt Ax) := Set.image_union _ _ _
    rw [hsub] at h
    have hcomp := GodelLogic.Provable.provable_iff_exists_list.mp h
    obtain ⟨l, hl, hp⟩ := hcomp
    have hsplit : GodelLogic.Provable (toBLFormula '' ThExt Ax)
        (.impl (GodelLogic.conjList (T.toList.map toBLFormula)) φ.toBLFormula) := by
      have hconj : GodelLogic.Provable
          (insert (GodelLogic.conjList (T.toList.map toBLFormula)) (toBLFormula '' ThExt Ax))
          (GodelLogic.conjList l) := by
        rw [GodelLogic.Provable.provable_conjList_iff]
        intro ψ hψ
        rcases hl ψ hψ with hT | hAx
        · obtain ⟨χ, hχ, rfl⟩ := hT
          exact GodelLogic.Provable.mp
            (GodelLogic.Provable.ax_mem (Set.mem_insert _ _))
            (GodelLogic.Provable.conjList_le_mem
              (List.mem_map.mpr ⟨χ, Finset.mem_toList.mpr hχ, rfl⟩))
        · exact GodelLogic.Provable.ax_mem (Set.mem_insert_of_mem _ hAx)
      exact GodelLogic.Provable.deduction_intro
        (GodelLogic.Provable.mp hconj (hp.mono (Set.empty_subset _)))
    simpa only [Set.empty_union] using hsplit
  · intro h
    rw [iff_godelProvable, toBLFormula_impl, toBLFormula_conjList] at h
    have hm : GodelLogic.Provable (toBLFormula '' (↑T ∪ ThExt Ax))
        (.impl (GodelLogic.conjList (T.toList.map toBLFormula)) φ.toBLFormula) := by
      refine h.mono (Set.image_mono ?_)
      rw [Set.empty_union]
      exact Set.subset_union_right
    have hc : GodelLogic.Provable (toBLFormula '' (↑T ∪ ThExt Ax))
        (GodelLogic.conjList (T.toList.map toBLFormula)) := by
      rw [GodelLogic.Provable.provable_conjList_iff]
      intro ψ hψ
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
      exact GodelLogic.Provable.ax_mem ⟨χ, Or.inl (Finset.mem_toList.mp hχ), rfl⟩
    exact GodelLogic.Provable.mp hc hm

/-- Monotonicity rule for `□`: from `∅ ⊢ φ → ψ` infer `Γ ⊢ □φ → □ψ`. -/
theorem box_mono {φ ψ : BiModalFormula P} (h : ExtProvable Ax ∅ (.impl φ ψ)) :
    ExtProvable Ax Γ (.impl (.box φ) (.box ψ)) :=
  mp (nec h) (k_box φ ψ)

/-- Monotonicity rule for `◇` (`Nec_◇`): from `∅ ⊢ φ → ψ` infer `Γ ⊢ ◇φ → ◇ψ`. -/
theorem nec_dia {φ ψ : BiModalFormula P} (h : ExtProvable Ax ∅ (.impl φ ψ)) :
    ExtProvable Ax Γ (.impl (.dia φ) (.dia ψ)) :=
  mp (nec h) (p_ax φ ψ)

/-- Theorem `(T1)`: `¬ ◇ θ ↔ □ ¬ θ`. -/
theorem t1 (θ : BiModalFormula P) :
    ExtProvable Ax Γ ((BiModalFormula.dia θ).neg.iff (.box θ.neg)) := by
  refine iff_intro ?_ ?_
  · have h1 : ExtProvable Ax Γ
        (.impl (BiModalFormula.dia θ).neg (.impl (.dia θ) (.box .bot))) :=
      impl_mono_right (BiModalFormula.dia θ) (bot_impl (.box .bot))
    exact impl_trans h1 (fs2 θ .bot)
  · exact impl_trans (p_ax θ .bot) (impl_mono_right (BiModalFormula.dia θ) f_dia)

/-- Theorem `(T5)` (Fischer Servi `FS1`): `◇(φ → ψ) → (□φ → ◇ψ)`. -/
theorem t5 (φ ψ : BiModalFormula P) :
    ExtProvable Ax Γ (.impl (.dia (.impl φ ψ)) (.impl (.box φ) (.dia ψ))) := by
  have hprop : ExtProvable Ax ∅ (.impl φ (.impl (.impl φ ψ) ψ)) :=
    of_godel (by
      rw [toBLFormula_impl, toBLFormula_impl, toBLFormula_impl]
      exact GodelLogic.Provable.conj_to_resid
        (GodelLogic.Provable.impl_trans
          (GodelLogic.Provable.conj_comm φ.toBLFormula (BLFormula.impl φ.toBLFormula ψ.toBLFormula))
          (GodelLogic.Provable.resid_to_conj (GodelLogic.Provable.impl_refl _))))
  have h1 : ExtProvable Ax Γ (.impl (.box φ) (.box (.impl (.impl φ ψ) ψ))) := box_mono hprop
  have h2 : ExtProvable Ax Γ (.impl (.box φ) (.impl (.dia (.impl φ ψ)) (.dia ψ))) :=
    impl_trans h1 (p_ax (.impl φ ψ) ψ)
  exact impl_exchange h2

/-- Theorem `(T2)`: `¬ ¬ □ θ → □ ¬ ¬ θ`. -/
theorem t2 (θ : BiModalFormula P) :
    ExtProvable Ax Γ (.impl (BiModalFormula.box θ).neg.neg (.box θ.neg.neg)) := by
  have hd : ExtProvable Ax Γ (.impl (.dia θ.neg) (BiModalFormula.box θ).neg) :=
    impl_trans (t5 θ .bot) (impl_mono_right (BiModalFormula.box θ) f_dia)
  have hdn : ExtProvable Ax Γ
      (.impl (BiModalFormula.box θ).neg.neg (BiModalFormula.dia θ.neg).neg) :=
    impl_mono_left hd .bot
  have hfs : ExtProvable Ax Γ (.impl (BiModalFormula.dia θ.neg).neg (.box θ.neg.neg)) :=
    impl_trans (impl_mono_right (BiModalFormula.dia θ.neg) (bot_impl (.box .bot)))
      (fs2 θ.neg .bot)
  exact impl_trans hdn hfs

/-- Theorem `(T3)`: `◇ ¬ ¬ φ → ¬ ¬ ◇ φ`. -/
theorem t3 (φ : BiModalFormula P) :
    ExtProvable Ax Γ (.impl (.dia φ.neg.neg) (BiModalFormula.dia φ).neg.neg) := by
  have h1 : ExtProvable Ax Γ (.impl (.dia φ.neg.neg) (BiModalFormula.box φ.neg).neg) :=
    impl_trans (t5 φ.neg .bot) (impl_mono_right (BiModalFormula.box φ.neg) f_dia)
  have h2 : ExtProvable Ax Γ
      (.impl (BiModalFormula.box φ.neg).neg (BiModalFormula.dia φ).neg.neg) :=
    impl_mono_left (iff_elim_left (t1 φ)) .bot
  exact impl_trans h1 h2

/-- Theorem `(T4)`: `(□φ → ◇ψ) ∨ □((φ → ψ) → ψ)`. -/
theorem t4 (φ ψ : BiModalFormula P) :
    ExtProvable Ax Γ
      ((BiModalFormula.impl (.box φ) (.dia ψ)).join (.box (.impl (.impl φ ψ) ψ))) := by
  have hpre : ExtProvable Ax Γ
      ((BiModalFormula.impl (.box φ) (.dia (.impl φ ψ))).join
        (.impl (.dia (.impl φ ψ)) (.box φ))) :=
    prelin_join (.box φ) (.dia (.impl φ ψ))
  have hleft : ExtProvable Ax Γ
      (.impl (.impl (.box φ) (.dia (.impl φ ψ))) (.impl (.box φ) (.dia ψ))) := by
    have ht5' : ExtProvable Ax Γ (.impl (.dia (.impl φ ψ)) (.impl (.box φ) (.dia ψ))) := t5 φ ψ
    have h1 : ExtProvable Ax Γ
        (.impl (.impl (.box φ) (.dia (.impl φ ψ))) (.impl (.box φ) (.impl (.box φ) (.dia ψ)))) :=
      impl_mono_right (BiModalFormula.box φ) ht5'
    exact impl_trans h1 (of_godel (GodelLogic.Provable.impl_contract _ _))
  have hprop : ExtProvable Ax ∅ (.impl (.impl (.impl φ ψ) φ) (.impl (.impl φ ψ) ψ)) :=
    of_godel (by
      rw [toBLFormula_impl, toBLFormula_impl, toBLFormula_impl, toBLFormula_impl]
      have h1 : GodelLogic.Provable (∅ : Set (BLFormula (ModalAtom P)))
          (.impl (.conj (.impl (.impl φ.toBLFormula ψ.toBLFormula) φ.toBLFormula)
            (.impl φ.toBLFormula ψ.toBLFormula)) φ.toBLFormula) :=
        GodelLogic.Provable.resid_to_conj (GodelLogic.Provable.impl_refl _)
      have h2 : GodelLogic.Provable (∅ : Set (BLFormula (ModalAtom P)))
          (.impl (.conj (.impl (.impl φ.toBLFormula ψ.toBLFormula) φ.toBLFormula)
            (.impl φ.toBLFormula ψ.toBLFormula)) (.impl φ.toBLFormula ψ.toBLFormula)) :=
        GodelLogic.Provable.conj_le_right _ _
      exact GodelLogic.Provable.conj_to_resid
        (GodelLogic.Provable.impl_trans (GodelLogic.Provable.le_conj h2 h1)
          (GodelLogic.Provable.resid_to_conj
            (GodelLogic.Provable.impl_refl (BLFormula.impl φ.toBLFormula ψ.toBLFormula)))))
  have hright : ExtProvable Ax Γ
      (.impl (.impl (.dia (.impl φ ψ)) (.box φ)) (.box (.impl (.impl φ ψ) ψ))) :=
    impl_trans (fs2 (.impl φ ψ) φ) (box_mono hprop)
  exact mp hpre (join_le
    (impl_trans hleft (le_join_left _ _))
    (impl_trans hright (le_join_right _ _)))

private lemma le_godelImplication_iff {x y z : unitInterval} :
    z ≤ godelImplication x y ↔ min z x ≤ y := by
  rw [← TNorm.resid_godel, TNorm.isResiduated_godel x y z, TNorm.godel_apply]

/-- Soundness of `ExtProvable Ax Γ`: every derivable formula holds in every Gödel–Kripke
model `(W, R, e)` validating `Ax` and `Γ`. -/
theorem eval_eq_one {W : Type*} (R : W → W → unitInterval) (e : W → P → unitInterval)
    (hAx : ∀ α ∈ Ax, α.ValidIn R e) (hΓ : ∀ ψ ∈ Γ, ψ.ValidIn R e)
    {φ : BiModalFormula P} (h : ExtProvable Ax Γ φ) :
    φ.ValidIn R e := by
  induction h with
  | ax_mem hm => exact hΓ _ hm
  | extra hm => exact hAx _ hm
  | propositional hp =>
    intro w
    rw [eval_eq_godelEval, toBLFormula_ofBLFormula]
    exact hp.eval_eq_one _ fun _ hm ↦ False.elim (Set.notMem_empty _ hm)
  | mp _ _ ih₁ ih₂ =>
    intro w
    have h1 := ih₁ hΓ w
    have h2 := (hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mp (ih₂ hΓ w)
    exact le_antisymm unitInterval.le_one' (h1 ▸ h2)
  | k_box a b =>
    intro w
    rw [eval_impl, hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication]
    rw [eval_impl, le_godelImplication_iff]
    refine le_iInf fun w' ↦ ?_
    rw [le_godelImplication_iff]
    have h1 : min ((a.impl b).box.eval R e w) (R w w') ≤
        godelImplication (a.eval R e w') (b.eval R e w') :=
      le_godelImplication_iff.mp ((iInf_le _ w').trans_eq rfl)
    have h2 : min (a.box.eval R e w) (R w w') ≤ a.eval R e w' :=
      le_godelImplication_iff.mp ((iInf_le _ w').trans_eq rfl)
    have hmin1 : min (min ((a.impl b).box.eval R e w) (a.box.eval R e w)) (R w w') ≤
        godelImplication (a.eval R e w') (b.eval R e w') :=
      (min_le_min_right _ (min_le_left _ _)).trans h1
    have hmin2 : min (min ((a.impl b).box.eval R e w) (a.box.eval R e w)) (R w w') ≤
        a.eval R e w' :=
      (min_le_min_right _ (min_le_right _ _)).trans h2
    exact (le_min hmin1 hmin2).trans (le_godelImplication_iff.mp le_rfl)
  | k_dia a b =>
    intro w
    rw [eval_impl, hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication]
    simp only [eval_join, eval_dia]
    refine iSup_le fun w' ↦ ?_
    rcases le_total (a.eval R e w') (b.eval R e w') with hab | hba
    · rw [max_eq_right hab]
      exact (le_iSup (fun v ↦ min (R w v) (b.eval R e v)) w').trans (le_max_right _ _)
    · rw [max_eq_left hba]
      exact (le_iSup (fun v ↦ min (R w v) (a.eval R e v)) w').trans (le_max_left _ _)
  | f_box =>
    intro w
    rw [eval_box]
    refine le_antisymm unitInterval.le_one' (le_iInf fun w' ↦ ?_)
    rw [eval_top,
      (hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr
        (unitInterval.le_one _)]
  | f_dia =>
    intro w
    rw [eval_neg, hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication, eval_dia]
    refine iSup_le fun w' ↦ ?_
    rw [eval_bot]
    exact min_le_right _ _
  | p_ax a b =>
    intro w
    rw [eval_impl, hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication,
      eval_impl, le_godelImplication_iff]
    rcases lt_or_ge (b.dia.eval R e w) ((a.impl b).box.eval R e w) with hlt | hle
    · refine (min_le_right _ _).trans (iSup_le fun w' ↦ ?_)
      have hpoint : min ((a.impl b).box.eval R e w) (min (R w w') (a.eval R e w')) ≤
          b.dia.eval R e w := by
        have h1 : min ((a.impl b).box.eval R e w) (R w w') ≤
            godelImplication (a.eval R e w') (b.eval R e w') :=
          le_godelImplication_iff.mp (iInf_le _ w')
        have h2 : min (min ((a.impl b).box.eval R e w) (R w w')) (a.eval R e w') ≤
            b.eval R e w' :=
          le_godelImplication_iff.mp h1
        have h3 : min ((a.impl b).box.eval R e w) (min (R w w') (a.eval R e w')) ≤
            min (R w w') (b.eval R e w') :=
          le_min ((min_le_right _ _).trans (min_le_left _ _))
            (by simpa only [min_assoc] using h2)
        exact h3.trans (le_iSup (fun v ↦ min (R w v) (b.eval R e v)) w')
      rcases min_le_iff.mp hpoint with hbad | hok
      · exact False.elim (hlt.not_ge hbad)
      · exact hok
    · exact (min_le_left _ _).trans hle
  | fs2 a b =>
    intro w
    rw [eval_impl, hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication,
      eval_impl, eval_box]
    refine le_iInf fun w' ↦ ?_
    rw [le_godelImplication_iff, eval_impl, le_godelImplication_iff]
    have hsub : min (R w w') (a.eval R e w') ≤ a.dia.eval R e w :=
      le_iSup (fun v ↦ min (R w v) (a.eval R e v)) w'
    have h1 : min (godelImplication (a.dia.eval R e w) (b.box.eval R e w))
        (min (R w w') (a.eval R e w')) ≤ b.box.eval R e w :=
      (min_le_min_left _ hsub).trans (le_godelImplication_iff.mp le_rfl)
    have h2 : min (b.box.eval R e w) (R w w') ≤ b.eval R e w' :=
      le_godelImplication_iff.mp (iInf_le _ w')
    have h3 : min (min (godelImplication (a.dia.eval R e w) (b.box.eval R e w))
        (R w w')) (a.eval R e w') ≤ b.box.eval R e w := by
      simpa only [min_assoc] using h1
    have h4 : min (min (godelImplication (a.dia.eval R e w) (b.box.eval R e w))
        (R w w')) (a.eval R e w') ≤ R w w' :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact (le_min h3 h4).trans h2
  | nec _ ih =>
    intro w
    rw [eval_box]
    refine le_antisymm unitInterval.le_one' (le_iInf fun w' ↦ ?_)
    rw [ih (fun _ hm ↦ False.elim (Set.notMem_empty _ hm)) w',
      (hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr
        (unitInterval.le_one _)]

end ExtProvable

/-- Soundness of `K(G)`: every theorem of `K(G)` is valid in all nonempty Gödel–Kripke models. -/
theorem Provable.valid.{w} {P : Type*} {φ : BiModalFormula P} (h : Provable ∅ φ) :
    Valid.{w} φ :=
  fun _ _ R e ↦ ExtProvable.eval_eq_one R e (fun _ hm ↦ False.elim (Set.notMem_empty _ hm))
    (fun _ hm ↦ False.elim (Set.notMem_empty _ hm)) h

end Calculus

end GodelModal
