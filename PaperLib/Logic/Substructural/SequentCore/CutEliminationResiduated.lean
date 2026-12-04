module

public import PaperLib.Logic.LinearLogic.PhaseSpace
public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Logic.Substructural.ResiduatedIdeal.Basic
public import PaperLib.Order.Lattice.ResiduatedLattice
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Order.Heyting.Basic

import Mathlib.Data.Multiset.AddSub

/-!
# Commutative Full Lambek Sequent Calculus: Cut Elimination, Decidability, and Semantics

Unified formalization of $\mathrm{FL}_e$, $\mathrm{FL}_{ew}$, and $\mathrm{LJ}$ over multiset
contexts (`FLFormula`, `FLDeriv`, `SeqDerivable`), Gentzen cut elimination
(`cutElimination_admissible`, `cutElimination_fle_admissible`, `cutElimination_flew_admissible`,
`cutElimination_lj_admissible`), subformula/disjunction properties, consistency, decidability
(`decideSeq`), algebraic soundness and Lindenbaum--Tarski completeness (`ResiduatedValuation`,
`CommutativeResiduatedLatticeModel`, `fle_sound_and_complete_residuatedLattice`,
`flew_sound_and_complete_integral`, `lj_sound_and_complete_heyting`), Okada phase-space
completeness (`PhaseClosedSet`, `fle_sound_and_complete_phaseSpace`), and separation witnesses
(`DrasticFour`, `ThreePointNonIntegral`), proved under standard Lean axioms.
-/

public section

namespace Logic.SubstructuralSequent

open PaperLib (BoundedCommResiduatedLattice DrasticFour)

universe u v

/-! ### Section 1: Formulas, Measures, and Subformulas -/
/-- Formulas of the commutative Full Lambek calculus ($\mathrm{FL}_e$) over atoms `α : Type u`. -/
inductive FLFormula (α : Type u) : Type u
  | atom (a : α) | one | zero | top | bot
  | tensor (A B : FLFormula α) | lolli (A B : FLFormula α)
  | «with» (A B : FLFormula α) | plus (A B : FLFormula α) deriving DecidableEq
namespace FLFormula
section Measures
variable {α : Type u} (a : α) (A B : FLFormula α)
/-- Logical connective rank (nesting depth) of a formula. -/
@[expose] def rank : FLFormula α → ℕ
  | .atom _ | .one | .zero | .top | .bot => 0
  | .tensor A B | .lolli A B | .«with» A B | .plus A B => max A.rank B.rank + 1
/-- Syntactic weight (node count) of a formula, strictly positive on every formula. -/
@[expose] def weight : FLFormula α → ℕ
  | .atom _ | .one | .zero | .top | .bot => 1
  | .tensor A B | .lolli A B | .«with» A B | .plus A B => A.weight + B.weight + 1
/-- Finite set of all syntactic subformulas of a formula `A`. -/
@[expose] def subformulas [DecidableEq α] : FLFormula α → Finset (FLFormula α)
  | .atom a => {atom a} | .one => {one} | .zero => {zero} | .top => {top} | .bot => {bot}
  | .tensor A B => insert (tensor A B) (A.subformulas ∪ B.subformulas)
  | .lolli A B => insert (lolli A B) (A.subformulas ∪ B.subformulas)
  | .«with» A B => insert («with» A B) (A.subformulas ∪ B.subformulas)
  | .plus A B => insert (plus A B) (A.subformulas ∪ B.subformulas)
@[simp, grind =] theorem rank_atom : (atom a).rank = 0 := rfl
@[simp, grind =] theorem rank_one : (one : FLFormula α).rank = 0 := rfl
@[simp, grind =] theorem rank_zero : (zero : FLFormula α).rank = 0 := rfl
@[simp, grind =] theorem rank_top : (top : FLFormula α).rank = 0 := rfl
@[simp, grind =] theorem rank_bot : (bot : FLFormula α).rank = 0 := rfl
@[simp, grind =] theorem rank_tensor : (tensor A B).rank = max A.rank B.rank + 1 := rfl
@[simp, grind =] theorem rank_lolli : (lolli A B).rank = max A.rank B.rank + 1 := rfl
@[simp, grind =] theorem rank_with : («with» A B).rank = max A.rank B.rank + 1 := rfl
@[simp, grind =] theorem rank_plus : (plus A B).rank = max A.rank B.rank + 1 := rfl
@[simp, grind =] theorem weight_atom : (atom a).weight = 1 := rfl
@[simp, grind =] theorem weight_one : (one : FLFormula α).weight = 1 := rfl
@[simp, grind =] theorem weight_zero : (zero : FLFormula α).weight = 1 := rfl
@[simp, grind =] theorem weight_top : (top : FLFormula α).weight = 1 := rfl
@[simp, grind =] theorem weight_bot : (bot : FLFormula α).weight = 1 := rfl
@[simp, grind =] theorem weight_tensor : (tensor A B).weight = A.weight + B.weight + 1 := rfl
@[simp, grind =] theorem weight_lolli : (lolli A B).weight = A.weight + B.weight + 1 := rfl
@[simp, grind =] theorem weight_with : («with» A B).weight = A.weight + B.weight + 1 := rfl
@[simp, grind =] theorem weight_plus : (plus A B).weight = A.weight + B.weight + 1 := rfl
theorem weight_pos : 1 ≤ A.weight := by cases A <;> simp
section Subformulas
variable [DecidableEq α]
@[simp] theorem subformulas_atom : (atom a).subformulas = {atom a} := rfl
@[simp] theorem subformulas_one : (one : FLFormula α).subformulas = {one} := rfl
@[simp] theorem subformulas_zero : (zero : FLFormula α).subformulas = {zero} := rfl
@[simp] theorem subformulas_top : (top : FLFormula α).subformulas = {top} := rfl
@[simp] theorem subformulas_bot : (bot : FLFormula α).subformulas = {bot} := rfl
@[simp] theorem subformulas_tensor :
    (tensor A B).subformulas = insert (tensor A B) (A.subformulas ∪ B.subformulas) := rfl
@[simp] theorem subformulas_lolli :
    (lolli A B).subformulas = insert (lolli A B) (A.subformulas ∪ B.subformulas) := rfl
@[simp] theorem subformulas_with :
    («with» A B).subformulas = insert («with» A B) (A.subformulas ∪ B.subformulas) := rfl
@[simp] theorem subformulas_plus :
    (plus A B).subformulas = insert (plus A B) (A.subformulas ∪ B.subformulas) := rfl
@[simp] theorem self_mem_subformulas : A ∈ A.subformulas := by cases A <;> simp
theorem subformulas_subset_of_mem {A B : FLFormula α} (h : A ∈ B.subformulas) :
    A.subformulas ⊆ B.subformulas := by
  induction B with
  | atom _ | one | zero | top | bot =>
      simp only [subformulas_atom, subformulas_one, subformulas_zero, subformulas_top,
        subformulas_bot, Finset.mem_singleton] at h
      subst h; exact Finset.Subset.rfl
  | tensor _ _ ihC ihD | lolli _ _ ihC ihD | «with» _ _ ihC ihD | plus _ _ ihC ihD =>
      simp only [subformulas_tensor, subformulas_lolli, subformulas_with, subformulas_plus,
        Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | hC | hD <;> [exact Finset.Subset.rfl;
        exact (ihC hC).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _));
        exact (ihD hD).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))]
end Subformulas
end Measures
end FLFormula
section SeqMeasures
variable {α : Type u} (Γ Δ : Multiset (FLFormula α)) (A B : FLFormula α)
/-- Total syntactic weight of a sequent `Γ ⊢ A`. -/
@[expose] def seqWeight : ℕ := (Γ.map FLFormula.weight).sum + A.weight
theorem seqWeight_def : seqWeight Γ A = (Γ.map FLFormula.weight).sum + A.weight := rfl
@[simp, grind =] theorem seqWeight_zero : seqWeight (0 : Multiset (FLFormula α)) A = A.weight :=
  by simp [seqWeight_def]
@[simp, grind =] theorem seqWeight_add :
    seqWeight (Γ + Δ) A = (Γ.map FLFormula.weight).sum + seqWeight Δ A :=
  by simp [seqWeight_def, Nat.add_assoc]
@[simp, grind =] theorem seqWeight_singleton :
    seqWeight ({B} : Multiset (FLFormula α)) A = B.weight + A.weight := by simp [seqWeight_def]
/-- Finite set of all subformulas occurring in a sequent `Γ ⊢ A`. -/
@[expose] def seqSubformulas [DecidableEq α] : Finset (FLFormula α) :=
  Γ.toFinset.biUnion FLFormula.subformulas ∪ A.subformulas
theorem seqSubformulas_def [DecidableEq α] :
    seqSubformulas Γ A = Γ.toFinset.biUnion FLFormula.subformulas ∪ A.subformulas := rfl
theorem mem_seqSubformulas_of_mem_ctx [DecidableEq α] {Γ : Multiset (FLFormula α)}
    {A B : FLFormula α} (hB : B ∈ Γ) : B ∈ seqSubformulas Γ A :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨B, Multiset.mem_toFinset.mpr hB, by simp⟩)
theorem mem_seqSubformulas_succ [DecidableEq α] : A ∈ seqSubformulas Γ A :=
  Finset.mem_union_right _ A.self_mem_subformulas
theorem subformulas_subset_seqSubformulas [DecidableEq α] {Γ : Multiset (FLFormula α)}
    {A X : FLFormula α} (hX : X ∈ seqSubformulas Γ A) : X.subformulas ⊆ seqSubformulas Γ A := by
  rcases Finset.mem_union.mp hX with h | hXA
  · rcases Finset.mem_biUnion.mp h with ⟨B, hB, hXB⟩
    exact (FLFormula.subformulas_subset_of_mem hXB).trans
      ((Finset.subset_biUnion_of_mem FLFormula.subformulas hB).trans Finset.subset_union_left)
  · exact (FLFormula.subformulas_subset_of_mem hXA).trans Finset.subset_union_right
end SeqMeasures
/-! ### Section 2: Unified Substructural Sequent Calculus -/
/-- Derivation trees over multiset antecedents `Γ` and succedent `A`, parameterized by
`(hasWeak, hasContr, hasCut)`. -/
inductive FLDeriv (bW bC bCut : Bool) {α : Type u} : Multiset (FLFormula α) → FLFormula α → Type u
  | ax (A : FLFormula α) : FLDeriv bW bC bCut {A} A | oneR : FLDeriv bW bC bCut 0 .one
  | oneL {Γ C} : FLDeriv bW bC bCut Γ C → FLDeriv bW bC bCut (Γ + {.one}) C
  | topR (Γ : Multiset (FLFormula α)) : FLDeriv bW bC bCut Γ .top
  | botL (Γ : Multiset (FLFormula α)) (C : FLFormula α) : FLDeriv bW bC bCut (Γ + {.bot}) C
  | tensorL {Γ A B C} :
      FLDeriv bW bC bCut (Γ + {A} + {B}) C → FLDeriv bW bC bCut (Γ + {A.tensor B}) C
  | tensorR {Γ₁ Γ₂ A B} :
      FLDeriv bW bC bCut Γ₁ A → FLDeriv bW bC bCut Γ₂ B → FLDeriv bW bC bCut (Γ₁ + Γ₂) (A.tensor B)
  | lolliL {Γ₁ Γ₂ A B C} : FLDeriv bW bC bCut Γ₁ A →
      FLDeriv bW bC bCut (Γ₂ + {B}) C → FLDeriv bW bC bCut (Γ₁ + Γ₂ + {A.lolli B}) C
  | lolliR {Γ A B} : FLDeriv bW bC bCut (Γ + {A}) B → FLDeriv bW bC bCut Γ (A.lolli B)
  | withL₁ {Γ A B C} : FLDeriv bW bC bCut (Γ + {A}) C → FLDeriv bW bC bCut (Γ + {A.«with» B}) C
  | withL₂ {Γ A B C} : FLDeriv bW bC bCut (Γ + {B}) C → FLDeriv bW bC bCut (Γ + {.«with» A B}) C
  | withR {Γ A B} :
      FLDeriv bW bC bCut Γ A → FLDeriv bW bC bCut Γ B → FLDeriv bW bC bCut Γ (A.«with» B)
  | plusL {Γ A B C} : FLDeriv bW bC bCut (Γ + {A}) C →
      FLDeriv bW bC bCut (Γ + {B}) C → FLDeriv bW bC bCut (Γ + {A.plus B}) C
  | plusR₁ {Γ A B} : FLDeriv bW bC bCut Γ A → FLDeriv bW bC bCut Γ (A.plus B)
  | plusR₂ {Γ A B} : FLDeriv bW bC bCut Γ B → FLDeriv bW bC bCut Γ (.plus A B)
  | weakL {Γ A C} (hw : bW = true) : FLDeriv bW bC bCut Γ C → FLDeriv bW bC bCut (Γ + {A}) C
  | contrL {Γ A C} (hc : bC = true) :
      FLDeriv bW bC bCut (Γ + {A} + {A}) C → FLDeriv bW bC bCut (Γ + {A}) C
  | cut {Γ₁ Γ₂ A C} (hcut : bCut = true) :
      FLDeriv bW bC bCut Γ₁ A → FLDeriv bW bC bCut (Γ₂ + {A}) C → FLDeriv bW bC bCut (Γ₁ + Γ₂) C
namespace FLDeriv
private def height {bW bC bCut : Bool} {α : Type u} :
    ∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α}, FLDeriv bW bC bCut Γ A → ℕ
  | _, _, .ax _ | _, _, .oneR | _, _, .topR _ | _, _, .botL _ _ => 1
  | _, _, .oneL d | _, _, .tensorL d | _, _, .lolliR d | _, _, .withL₁ d | _, _, .withL₂ d
  | _, _, .plusR₁ d | _, _, .plusR₂ d | _, _, .weakL _ d | _, _, .contrL _ d => d.height + 1
  | _, _, .tensorR d₁ d₂ | _, _, .lolliL d₁ d₂ | _, _, .withR d₁ d₂
  | _, _, .plusL d₁ d₂ | _, _, .cut _ d₁ d₂ => max d₁.height d₂.height + 1
private def castCtx {bW bC bCut : Bool} {α : Type u} {Γ₁ Γ₂ : Multiset (FLFormula α)}
    {A : FLFormula α} (h : Γ₁ = Γ₂) (d : FLDeriv bW bC bCut Γ₁ A) :
    FLDeriv bW bC bCut Γ₂ A := h ▸ d
@[simp] private theorem height_castCtx {bW bC bCut : Bool} {α : Type u}
    {Γ₁ Γ₂ : Multiset (FLFormula α)} {A : FLFormula α} (h : Γ₁ = Γ₂)
    (d : FLDeriv bW bC bCut Γ₁ A) : (d.castCtx h).height = d.height := by subst h; rfl
private def monoFlags {bW₁ bW₂ bC₁ bC₂ bCut₁ bCut₂ : Bool} {α : Type u}
    (hW : bW₁ = true → bW₂ = true) (hC : bC₁ = true → bC₂ = true)
    (hCut : bCut₁ = true → bCut₂ = true) : ∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α},
      FLDeriv bW₁ bC₁ bCut₁ Γ A → FLDeriv bW₂ bC₂ bCut₂ Γ A := go where
  go : ∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α},
      FLDeriv bW₁ bC₁ bCut₁ Γ A → FLDeriv bW₂ bC₂ bCut₂ Γ A
    | _, _, .ax A => .ax A | _, _, .oneR => .oneR | _, _, .topR Γ => .topR Γ
    | _, _, .botL Γ C => .botL Γ C | _, _, .oneL d => (go d).oneL
    | _, _, .tensorL d => (go d).tensorL | _, _, .lolliR d => (go d).lolliR
    | _, _, .withL₁ d => (go d).withL₁ | _, _, .withL₂ d => (go d).withL₂
    | _, _, .plusR₁ d => (go d).plusR₁ | _, _, .plusR₂ d => (go d).plusR₂
    | _, _, .weakL hw d => (go d).weakL (hW hw) | _, _, .contrL hc d => (go d).contrL (hC hc)
    | _, _, .tensorR d₁ d₂ => (go d₁).tensorR (go d₂)
    | _, _, .lolliL d₁ d₂ => (go d₁).lolliL (go d₂)
    | _, _, .withR d₁ d₂ => (go d₁).withR (go d₂) | _, _, .plusL d₁ d₂ => (go d₁).plusL (go d₂)
    | _, _, .cut hcut d₁ d₂ => .cut (hCut hcut) (go d₁) (go d₂)
private def embedCut {bW bC : Bool} {α : Type u} {Γ : Multiset (FLFormula α)} {A : FLFormula α}
    (d : FLDeriv bW bC false Γ A) : FLDeriv bW bC true Γ A :=
  d.monoFlags id id (fun h ↦ Bool.noConfusion h)
end FLDeriv
/-- Sequent provability predicate `Γ ⊢ A` parameterized by `(hasWeak hasContr hasCut)`. -/
@[expose] def SeqDerivable (hasWeak hasContr hasCut : Bool) {α : Type u}
    (Γ : Multiset (FLFormula α)) (A : FLFormula α) : Prop :=
  Nonempty (FLDeriv hasWeak hasContr hasCut Γ A)
theorem seqDerivable_def (hasWeak hasContr hasCut : Bool) {α : Type u}
    (Γ : Multiset (FLFormula α)) (A : FLFormula α) :
    SeqDerivable hasWeak hasContr hasCut Γ A ↔ Nonempty (FLDeriv hasWeak hasContr hasCut Γ A) :=
  Iff.rfl
section Systems
variable {α : Type u} (Γ : Multiset (FLFormula α)) (A : FLFormula α)
/-- Provability in $\mathrm{FL}_e$ (with Cut). -/
@[expose] def FLeDerivable : Prop := SeqDerivable false false true Γ A
/-- Cut-free provability in $\mathrm{FL}_e$. -/
@[expose] def FLeCutFreeDerivable : Prop := SeqDerivable false false false Γ A
/-- Provability in $\mathrm{FL}_{ew}$ (with Cut). -/
@[expose] def FLewDerivable : Prop := SeqDerivable true false true Γ A
/-- Cut-free provability in $\mathrm{FL}_{ew}$. -/
@[expose] def FLewCutFreeDerivable : Prop := SeqDerivable true false false Γ A
/-- Provability in $\mathrm{LJ}$ (with Cut). -/
@[expose] def LJDerivable : Prop := SeqDerivable true true true Γ A
/-- Cut-free provability in $\mathrm{LJ}$. -/
@[expose] def LJCutFreeDerivable : Prop := SeqDerivable true true false Γ A
@[simp] theorem fleDerivable_iff : FLeDerivable Γ A ↔ Nonempty (FLDeriv false false true Γ A) :=
  Iff.rfl
@[simp] theorem fleCutFreeDerivable_iff :
    FLeCutFreeDerivable Γ A ↔ Nonempty (FLDeriv false false false Γ A) := Iff.rfl
@[simp] theorem flewDerivable_iff : FLewDerivable Γ A ↔ Nonempty (FLDeriv true false true Γ A) :=
  Iff.rfl
@[simp] theorem flewCutFreeDerivable_iff :
    FLewCutFreeDerivable Γ A ↔ Nonempty (FLDeriv true false false Γ A) := Iff.rfl
@[simp] theorem ljDerivable_iff : LJDerivable Γ A ↔ Nonempty (FLDeriv true true true Γ A) := Iff.rfl
@[simp] theorem ljCutFreeDerivable_iff :
    LJCutFreeDerivable Γ A ↔ Nonempty (FLDeriv true true false Γ A) := Iff.rfl
end Systems
namespace SeqDerivable
variable {bW bC bCut : Bool} {α : Type u} {Γ Γ₁ Γ₂ : Multiset (FLFormula α)} {A B C : FLFormula α}
theorem ax (A : FLFormula α) : SeqDerivable bW bC bCut {A} A := ⟨.ax A⟩
theorem oneR : SeqDerivable bW bC bCut (0 : Multiset (FLFormula α)) .one := ⟨.oneR⟩
theorem oneL (h : SeqDerivable bW bC bCut Γ C) : SeqDerivable bW bC bCut (Γ + {.one}) C :=
  h.map .oneL
theorem topR (Γ : Multiset (FLFormula α)) : SeqDerivable bW bC bCut Γ .top := ⟨.topR Γ⟩
theorem botL (Γ : Multiset (FLFormula α)) (C : FLFormula α) :
    SeqDerivable bW bC bCut (Γ + {.bot}) C := ⟨.botL Γ C⟩
theorem tensorL (h : SeqDerivable bW bC bCut (Γ + {A} + {B}) C) :
    SeqDerivable bW bC bCut (Γ + {A.tensor B}) C := h.map .tensorL
theorem tensorR (h₁ : SeqDerivable bW bC bCut Γ₁ A) (h₂ : SeqDerivable bW bC bCut Γ₂ B) :
    SeqDerivable bW bC bCut (Γ₁ + Γ₂) (A.tensor B) := h₁.elim fun d₁ ↦ h₂.map (.tensorR d₁)
theorem lolliL (h₁ : SeqDerivable bW bC bCut Γ₁ A) (h₂ : SeqDerivable bW bC bCut (Γ₂ + {B}) C) :
    SeqDerivable bW bC bCut (Γ₁ + Γ₂ + {A.lolli B}) C := h₁.elim fun d₁ ↦ h₂.map (.lolliL d₁)
theorem lolliR (h : SeqDerivable bW bC bCut (Γ + {A}) B) : SeqDerivable bW bC bCut Γ (A.lolli B) :=
  h.map .lolliR
theorem withL₁ (h : SeqDerivable bW bC bCut (Γ + {A}) C) :
    SeqDerivable bW bC bCut (Γ + {A.«with» B}) C := h.map .withL₁
theorem withL₂ (h : SeqDerivable bW bC bCut (Γ + {B}) C) :
    SeqDerivable bW bC bCut (Γ + {.«with» A B}) C := h.map .withL₂
theorem withR (h₁ : SeqDerivable bW bC bCut Γ A) (h₂ : SeqDerivable bW bC bCut Γ B) :
    SeqDerivable bW bC bCut Γ (A.«with» B) := h₁.elim fun d₁ ↦ h₂.map (.withR d₁)
theorem plusL (h₁ : SeqDerivable bW bC bCut (Γ + {A}) C)
    (h₂ : SeqDerivable bW bC bCut (Γ + {B}) C) :
    SeqDerivable bW bC bCut (Γ + {A.plus B}) C := h₁.elim fun d₁ ↦ h₂.map (.plusL d₁)
theorem plusR₁ (h : SeqDerivable bW bC bCut Γ A) : SeqDerivable bW bC bCut Γ (A.plus B) :=
  h.map .plusR₁
theorem plusR₂ (h : SeqDerivable bW bC bCut Γ B) : SeqDerivable bW bC bCut Γ (.plus A B) :=
  h.map .plusR₂
theorem weakL (hw : bW = true) (h : SeqDerivable bW bC bCut Γ C) :
    SeqDerivable bW bC bCut (Γ + {A}) C := h.map (.weakL hw)
theorem contrL (hc : bC = true) (h : SeqDerivable bW bC bCut (Γ + {A} + {A}) C) :
    SeqDerivable bW bC bCut (Γ + {A}) C := h.map (.contrL hc)
theorem cut (hcut : bCut = true) (h₁ : SeqDerivable bW bC bCut Γ₁ A)
    (h₂ : SeqDerivable bW bC bCut (Γ₂ + {A}) C) : SeqDerivable bW bC bCut (Γ₁ + Γ₂) C :=
  h₁.elim fun d₁ ↦ h₂.map (.cut hcut d₁)
theorem castCtx (h : Γ₁ = Γ₂) (d : SeqDerivable bW bC bCut Γ₁ A) :
    SeqDerivable bW bC bCut Γ₂ A := h ▸ d
end SeqDerivable
/-! ### Section 3: Gentzen's Hauptsatz (Unified Multicut Elimination) -/
section CutElimination
private theorem multiset_erase_split {α : Type u} [DecidableEq α] {Γ : Multiset (FLFormula α)}
    {X : FLFormula α} (h : X ∈ Γ) : Γ = Γ.erase X + {X} := by
  rw [add_comm (Γ.erase X) {X}, Multiset.singleton_add, Multiset.cons_erase h]
private theorem multiset_add_singleton_eq_add_replicate {α : Type u} [DecidableEq α]
    {Γ' Δ : Multiset (FLFormula α)} {X A : FLFormula α} {k : ℕ}
    (h : Γ' + {X} = Δ + Multiset.replicate (k + 1) A) :
    (X ∈ Δ ∧ Δ = Δ.erase X + {X} ∧ Γ' = Δ.erase X + Multiset.replicate (k + 1) A) ∨
      (X = A ∧ Γ' = Δ + Multiset.replicate k A) := by
  by_cases hX : X ∈ Δ
  · have hΔ := multiset_erase_split hX; refine Or.inl ⟨hX, hΔ, add_right_cancel (b := {X}) ?_⟩
    (conv_lhs => rw [h, hΔ]); ac_rfl
  · have hm : X ∈ Δ + Multiset.replicate (k + 1) A := h ▸ Multiset.mem_add.mpr (Or.inr (by simp))
    obtain rfl := Multiset.eq_of_mem_replicate ((Multiset.mem_add.mp hm).resolve_left hX)
    refine Or.inr ⟨rfl, add_right_cancel (b := {X}) ?_⟩
    rw [h, Multiset.replicate_succ, ← Multiset.singleton_add]; ac_rfl
private theorem multiset_add_eq_add_replicate {α : Type u} {Θ₁ Θ₂ Δ : Multiset (FLFormula α)}
    {n : ℕ} {A : FLFormula α} (h : Θ₁ + Θ₂ = Δ + Multiset.replicate n A) :
    ∃ Δ₁ Δ₂ : Multiset (FLFormula α), ∃ n₁ n₂ : ℕ, Δ = Δ₁ + Δ₂ ∧ n = n₁ + n₂ ∧
      Θ₁ = Δ₁ + Multiset.replicate n₁ A ∧ Θ₂ = Δ₂ + Multiset.replicate n₂ A := by
  classical
  set n₁ := min n (Θ₁.count A); set n₂ := n - n₁
  have hcnt := congrArg (·.count A) h
  simp only [Multiset.count_add, Multiset.count_replicate_self] at hcnt
  have hle : ∀ {M : Multiset (FLFormula α)} {m : ℕ}, m ≤ M.count A → Multiset.replicate m A ≤ M :=
    fun hm ↦ Multiset.le_iff_count.mpr fun B ↦ by
      rw [Multiset.count_replicate]; split_ifs with hB <;> (try subst hB) <;> omega
  have hΘ₁ := (tsub_add_cancel_of_le (hle (Nat.min_le_right n (Θ₁.count A)))).symm
  have hΘ₂ := (tsub_add_cancel_of_le (hle (by omega : n₂ ≤ Θ₂.count A))).symm
  refine ⟨_, _, n₁, n₂, (add_right_cancel (b := Multiset.replicate n A) ?_).symm,
    by omega, hΘ₁, hΘ₂⟩
  have hrep : Multiset.replicate n A = Multiset.replicate n₁ A + Multiset.replicate n₂ A := by
    rw [← Multiset.replicate_add, show n₁ + n₂ = n by omega]
  rw [hrep]
  calc
    Θ₁ - Multiset.replicate n₁ A + (Θ₂ - Multiset.replicate n₂ A) +
        (Multiset.replicate n₁ A + Multiset.replicate n₂ A)
      = (Θ₁ - Multiset.replicate n₁ A + Multiset.replicate n₁ A) +
          (Θ₂ - Multiset.replicate n₂ A + Multiset.replicate n₂ A) := by ac_rfl
    _ = Θ₁ + Θ₂ := by rw [← hΘ₁, ← hΘ₂]
    _ = Δ + Multiset.replicate n A := h
    _ = Δ + (Multiset.replicate n₁ A + Multiset.replicate n₂ A) := by rw [hrep]
private theorem weakenMultiset {α : Type u} {bW bC : Bool} (hw : bW = true)
    (Θ : Multiset (FLFormula α)) {Δ : Multiset (FLFormula α)} {C : FLFormula α}
    (d : FLDeriv bW bC false Δ C) : SeqDerivable bW bC false (Θ + Δ) C := by
  induction Θ using Multiset.induction with
  | empty => exact ⟨d.castCtx (zero_add Δ).symm⟩
  | cons _ _ ih =>
      obtain ⟨e⟩ := ih; exact ⟨(e.weakL hw).castCtx (by rw [← Multiset.singleton_add]; ac_rfl)⟩
private theorem contractMultiset {α : Type u} {bW bC : Bool} (hc : bC = true)
    (Θ : Multiset (FLFormula α)) : ∀ (Δ : Multiset (FLFormula α)) {C : FLFormula α},
      FLDeriv bW bC false (Θ + Θ + Δ) C → SeqDerivable bW bC false (Θ + Δ) C := by
  induction Θ using Multiset.induction with
  | empty => intro _ _ d; exact ⟨d.castCtx (by simp)⟩
  | @cons X Θ ih =>
      intro Δ C d
      obtain ⟨e⟩ := ih (Δ + {X}) ((FLDeriv.contrL (Γ := Θ + Θ + Δ) (A := X) hc
        (d.castCtx (by simp only [← Multiset.singleton_add]; ac_rfl))).castCtx (by ac_rfl))
      exact ⟨e.castCtx (by rw [← Multiset.singleton_add]; ac_rfl)⟩
private def contractReplicate {α : Type u} {bW bC : Bool} (hc : bC = true) (A : FLFormula α) :
    ∀ (k : ℕ) {Δ : Multiset (FLFormula α)} {C : FLFormula α},
      FLDeriv bW bC false (Δ + Multiset.replicate (k + 1) A) C → FLDeriv bW bC false (Δ + {A}) C
  | 0, _, _, d => d.castCtx (by rw [Multiset.replicate_one])
  | k + 1, Δ, C, d => contractReplicate hc A k
      ((FLDeriv.contrL (Γ := Δ + Multiset.replicate k A) (A := A) hc (d.castCtx (by
        simp only [Multiset.replicate_succ, ← Multiset.singleton_add]; ac_rfl))).castCtx (by
        rw [Multiset.replicate_succ, ← Multiset.singleton_add]; ac_rfl))
private def optAdd {α : Type u} (Γ Ξ : Multiset (FLFormula α)) : ℕ → Multiset (FLFormula α)
  | 0 => Ξ | _ + 1 => Γ + Ξ
private theorem optAdd_add_left {α : Type u} (Γ Ξ Θ : Multiset (FLFormula α)) (n : ℕ) :
    optAdd Γ (Ξ + Θ) n = optAdd Γ Ξ n + Θ := by cases n <;> simp [optAdd, add_assoc]
private def FLDeriv.isRightRule {bW bC bCut : Bool} {α : Type u} :
    ∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α}, FLDeriv bW bC bCut Γ A → Bool
  | _, _, .oneR | _, _, .topR _ | _, _, .tensorR _ _ | _, _, .lolliR _
  | _, _, .withR _ _ | _, _, .plusR₁ _ | _, _, .plusR₂ _ => true | _, _, _ => false
private theorem mergePair_aux {α : Type u} {bW bC : Bool} {Γ : Multiset (FLFormula α)}
    (n₁ n₂ : ℕ) (Ξ₁ Ξ₂ Ξ₀ : Multiset (FLFormula α)) {D : FLFormula α} (hΞ : Ξ₀ = Ξ₁ + Ξ₂)
    (h1 : n₁ ≠ 0 → bC = true) (h2 : n₂ ≠ 0 → bC = true)
    (e : FLDeriv bW bC false (Γ + (optAdd Γ Ξ₁ n₁ + optAdd Γ Ξ₂ n₂)) D) :
    SeqDerivable bW bC false (Γ + Ξ₀) D := by
  subst hΞ; match n₁, n₂, e with
  | 0, 0, e => exact ⟨e⟩
  | 0, _ + 1, e =>
      exact contractMultiset (h2 (by omega)) Γ _ (e.castCtx (by dsimp [optAdd]; ac_rfl))
  | _ + 1, 0, e =>
      exact contractMultiset (h1 (by omega)) Γ _ (e.castCtx (by dsimp [optAdd]; ac_rfl))
  | _ + 1, _ + 1, e =>
      obtain ⟨e1⟩ := contractMultiset (h1 (by omega)) Γ (Γ + (Ξ₁ + Ξ₂))
        (e.castCtx (by dsimp [optAdd]; ac_rfl))
      exact contractMultiset (h2 (by omega)) Γ _ (e1.castCtx (by ac_rfl))
private theorem mergeBranch_aux {α : Type u} {bW bC : Bool} {Γ : Multiset (FLFormula α)}
    {k n₁ n₂ : ℕ} (hk : k ≠ 0 → bC = true) {Ξ₁ Ξ₂ Ξ₀ : Multiset (FLFormula α)}
    {D : FLFormula α} (hn : k + 1 = n₁ + n₂) (hΞ : Ξ₀ = Ξ₁ + Ξ₂)
    (e : FLDeriv bW bC false (optAdd Γ Ξ₁ n₁ + optAdd Γ Ξ₂ n₂) D) :
    SeqDerivable bW bC false (Γ + Ξ₀) D := by
  subst hΞ; match n₁, n₂, e with
  | 0, 0, _ => omega
  | 0, _ + 1, e | _ + 1, 0, e => exact ⟨e.castCtx (by dsimp [optAdd]; ac_rfl)⟩
  | _ + 1, _ + 1, e =>
      exact contractMultiset (hk (by omega)) Γ _ (e.castCtx (by dsimp [optAdd]; ac_rfl))
private theorem multicut_right_aux {α : Type u} (bW bC : Bool) (r : ℕ)
    (ihRank : ∀ r' < r, ∀ {B : FLFormula α}, B.rank ≤ r' →
      ∀ {Γ₁ Γ₂ : Multiset (FLFormula α)} {C : FLFormula α}, FLDeriv bW bC false Γ₁ B →
        FLDeriv bW bC false (Γ₂ + {B}) C → SeqDerivable bW bC false (Γ₁ + Γ₂) C)
    (h : ℕ) (ihH : ∀ h' < h, ∀ {A : FLFormula α}, A.rank ≤ r → ∀ {k : ℕ}, (bC = false → k = 0) →
      ∀ {Γ Δ : Multiset (FLFormula α)} {C : FLFormula α} (d₁ : FLDeriv bW bC false Γ A)
        (d₂ : FLDeriv bW bC false (Δ + Multiset.replicate (k + 1) A) C),
        d₁.height + d₂.height ≤ h' → SeqDerivable bW bC false (Γ + Δ) C)
    {A : FLFormula α} (hr : A.rank ≤ r) {k : ℕ} (hk : bC = false → k = 0)
    {Γ Δ Θ : Multiset (FLFormula α)} {C : FLFormula α} (d₁ : FLDeriv bW bC false Γ A)
    (hd₁ : d₁.isRightRule = true) (d₂ : FLDeriv bW bC false Θ C)
    (hΘ : Θ = Δ + Multiset.replicate (k + 1) A) (hh : d₁.height + d₂.height ≤ h) :
    SeqDerivable bW bC false (Γ + Δ) C := by
  classical
  have hk_pos : k ≠ 0 → bC = true := fun hne ↦ by cases bC <;> [exact absurd (hk rfl) hne; rfl]
  have cutMany : ∀ (n : ℕ) (Ξ : Multiset (FLFormula α)), (bC = false → n ≤ 1) →
      ∀ {D : FLFormula α} (d : FLDeriv bW bC false (Ξ + Multiset.replicate n A) D),
      d.height < d₂.height → Nonempty (FLDeriv bW bC false (optAdd Γ Ξ n) D) := by
    rintro (_ | m) Ξ hn D d _
    · exact ⟨d.castCtx (by simp [optAdd])⟩
    · exact ihH (d₁.height + d.height) (by omega) hr (fun hb ↦ by have := hn hb; omega) d₁ d le_rfl
  have cutKeep : ∀ (Ξ : Multiset (FLFormula α)) {Θ' : Multiset (FLFormula α)} {D : FLFormula α}
      (d : FLDeriv bW bC false Θ' D), Θ' = Ξ + Multiset.replicate (k + 1) A →
      d.height < d₂.height → Nonempty (FLDeriv bW bC false (Γ + Ξ) D) := fun Ξ _ _ d hΘ' hd ↦
    cutMany (k + 1) Ξ (fun hb ↦ by rw [hk hb]) (d.castCtx hΘ') (FLDeriv.height_castCtx hΘ' d ▸ hd)
  have stepK : ∀ {k' : ℕ} {Θ' : Multiset (FLFormula α)}, (bC = false → k' = 0) →
      ∀ (d' : FLDeriv bW bC false Θ' C), Θ' = Δ + Multiset.replicate (k' + 1) A →
      d'.height < d₂.height → SeqDerivable bW bC false (Γ + Δ) C := fun hk' d' hΘ' hd' ↦
    ihH (d₁.height + d'.height) (by omega) hr hk' d₁ (d'.castCtx hΘ')
      (by rw [FLDeriv.height_castCtx])
  have cutSelf : ∀ {Γ' : Multiset (FLFormula α)} {Z : FLFormula α}, Z.rank < A.rank →
      FLDeriv bW bC false Γ Z → Γ' = Δ + Multiset.replicate k A →
      ∀ (dR : FLDeriv bW bC false (Γ' + {Z}) C), dR.height < d₂.height →
      SeqDerivable bW bC false (Γ + Δ) C := fun {Γ' Z} hZ dZ hΓ' dR hhS ↦ by
    obtain ⟨eMid⟩ := cutMany k (Δ + {Z}) (fun hb ↦ by have := hk hb; omega)
      (dR.castCtx (by rw [hΓ']; ac_rfl)) (by rw [FLDeriv.height_castCtx]; exact hhS)
    obtain ⟨e⟩ := ihRank _ (by omega) le_rfl dZ (eMid.castCtx (optAdd_add_left Γ Δ _ k))
    exact mergePair_aux k 0 Δ 0 Δ (add_zero Δ).symm hk_pos (by omega)
      (e.castCtx (by dsimp [optAdd]; ac_rfl))
  have unaryPass : ∀ {Γ' Θ' : Multiset (FLFormula α)} {P : FLFormula α}
      (Q : Multiset (FLFormula α)), Γ' = Δ.erase P + Multiset.replicate (k + 1) A →
      Δ = Δ.erase P + {P} → ∀ (dSub : FLDeriv bW bC false Θ' C), Θ' = Γ' + Q →
      dSub.height < d₂.height → (∀ {Ξ : Multiset (FLFormula α)},
        FLDeriv bW bC false (Ξ + Q) C → FLDeriv bW bC false (Ξ + {P}) C) →
      SeqDerivable bW bC false (Γ + Δ) C := fun {Γ' Θ' P} Q hΓ' hΔ dSub hΘ' hdSub mkRule ↦ by
    obtain ⟨e⟩ := cutKeep (Δ.erase P + Q) dSub (by rw [hΘ', hΓ']; ac_rfl) hdSub
    exact ⟨(mkRule (Ξ := Γ + Δ.erase P) (e.castCtx (by ac_rfl))).castCtx (by rw [add_assoc, ← hΔ])⟩
  have hrng : ∀ (X : FLFormula α), X.rank < A.rank → X.rank < r := fun _ hx ↦ by omega
  cases d₂ with
  | ax =>
      have hc := congrArg Multiset.card hΘ
      simp only [Multiset.card_singleton, Multiset.card_add, Multiset.card_replicate] at hc
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ Δ = 0 := ⟨by omega, Multiset.card_eq_zero.mp (by omega)⟩
      simp only [Multiset.replicate_one, zero_add] at hΘ; cases Multiset.singleton_inj.mp hΘ
      exact ⟨d₁.castCtx (add_zero Γ).symm⟩
  | oneR => have hc := congrArg Multiset.card hΘ; simp at hc | topR _ => exact ⟨.topR (Γ + Δ)⟩
  | tensorR d₂₁ d₂₂ =>
      rcases multiset_add_eq_add_replicate hΘ with ⟨Δ₁, Δ₂, n₁, n₂, hΔ', hn, rfl, rfl⟩
      obtain ⟨e₁⟩ := cutMany n₁ Δ₁ (fun hb ↦ by have := hk hb; omega) d₂₁ (by simp [FLDeriv.height])
      obtain ⟨e₂⟩ := cutMany n₂ Δ₂ (fun hb ↦ by have := hk hb; omega) d₂₂ (by simp [FLDeriv.height])
      exact mergeBranch_aux hk_pos hn hΔ' (FLDeriv.tensorR e₁ e₂)
  | lolliR d₂' =>
      obtain ⟨e⟩ := cutKeep (Δ + {_}) d₂' (by rw [hΘ]; ac_rfl) (by simp [FLDeriv.height])
      exact ⟨.lolliR (e.castCtx (by ac_rfl))⟩
  | withR d₂₁ d₂₂ =>
      obtain ⟨e₁⟩ := cutKeep Δ d₂₁ hΘ (by simp [FLDeriv.height])
      obtain ⟨e₂⟩ := cutKeep Δ d₂₂ hΘ (by simp [FLDeriv.height]); exact ⟨.withR e₁ e₂⟩
  | plusR₁ d₂' => obtain ⟨e⟩ := cutKeep Δ d₂' hΘ (by simp [FLDeriv.height]); exact ⟨.plusR₁ e⟩
  | plusR₂ d₂' => obtain ⟨e⟩ := cutKeep Δ d₂' hΘ (by simp [FLDeriv.height]); exact ⟨.plusR₂ e⟩
  | oneL d₂' =>
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hΓ'⟩ | ⟨rfl, hΓ'⟩
      · exact unaryPass 0 hΓ' hΔ d₂' (add_zero _).symm (by simp [FLDeriv.height])
          (fun d ↦ (d.castCtx (add_zero _)).oneL)
      · cases d₁ with
        | oneR => cases k with
          | zero => exact ⟨d₂'.castCtx (by rw [hΓ']; simp)⟩
          | succ _ =>
              exact stepK (fun hb ↦ by have := hk hb; omega) d₂' hΓ' (by simp [FLDeriv.height])
        | _ => simp [FLDeriv.isRightRule] at hd₁
  | botL _ C =>
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, _⟩ | ⟨rfl, _⟩
      · exact ⟨(FLDeriv.botL (Γ + Δ.erase .bot) C).castCtx (by rw [add_assoc, ← hΔ])⟩
      · cases d₁ <;> simp [FLDeriv.isRightRule] at hd₁
  | tensorL d₂' =>
      rename_i Γ' X Y
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hΓ'⟩ | ⟨rfl, hΓ'⟩
      · exact unaryPass ({X} + {Y}) hΓ' hΔ d₂' (by ac_rfl) (by simp [FLDeriv.height])
          (fun {Ξ} d ↦ (d.castCtx (by ac_rfl) : FLDeriv bW bC false (Ξ + {X} + {Y}) C).tensorL)
      · cases d₁ with
        | @tensorR Γ₁ Γ₂ _ _ d₁₁ d₁₂ =>
            obtain ⟨eMid⟩ := cutMany k (Δ + {Y} + {X}) (fun hb ↦ by have := hk hb; omega)
              (d₂'.castCtx (by rw [hΓ']; ac_rfl)) (by simp [FLDeriv.height])
            obtain ⟨e₁⟩ := ihRank X.rank (hrng X (by simp)) le_rfl d₁₁
              (eMid.castCtx (by rw [optAdd_add_left, optAdd_add_left]))
            obtain ⟨e₂⟩ := ihRank Y.rank (hrng Y (by simp)) le_rfl d₁₂
              (e₁.castCtx (by ac_rfl) : FLDeriv bW bC false ((Γ₁ + optAdd _ Δ k) + {Y}) C)
            exact mergePair_aux k 0 Δ 0 Δ (add_zero Δ).symm hk_pos (by omega)
              (e₂.castCtx (by dsimp [optAdd]; ac_rfl))
        | _ => simp [FLDeriv.isRightRule] at hd₁
  | lolliL d₂₁ d₂₂ =>
      rename_i Θ₁ Θ₂ X Y
      have splitLolli : ∀ {Ξ : Multiset (FLFormula α)} {m : ℕ},
          Θ₁ + Θ₂ = Ξ + Multiset.replicate m A → (bC = false → m ≤ 1) →
          ∃ (Δ₁ Δ₂ : Multiset (FLFormula α)) (n₁ n₂ : ℕ), Ξ = Δ₁ + Δ₂ ∧ m = n₁ + n₂ ∧
            Nonempty (FLDeriv bW bC false (optAdd Γ Δ₁ n₁) X) ∧
            Nonempty (FLDeriv bW bC false (optAdd Γ Δ₂ n₂ + {Y}) C) := fun hΞ hm ↦ by
        rcases multiset_add_eq_add_replicate hΞ with ⟨Δ₁, Δ₂, n₁, n₂, hΔ', hn, hΘ₁, hΘ₂⟩
        obtain ⟨e₁⟩ := cutMany n₁ Δ₁ (fun hb ↦ by have := hm hb; omega) (d₂₁.castCtx hΘ₁)
          (by simp [FLDeriv.height])
        obtain ⟨e₂⟩ := cutMany n₂ (Δ₂ + {Y}) (fun hb ↦ by have := hm hb; omega)
          (d₂₂.castCtx (by rw [hΘ₂]; ac_rfl)) (by simp [FLDeriv.height])
        exact ⟨Δ₁, Δ₂, n₁, n₂, hΔ', hn, ⟨e₁⟩, ⟨e₂.castCtx (optAdd_add_left Γ Δ₂ {Y} n₂)⟩⟩
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hΘ₁₂⟩ | ⟨rfl, hΘ₁₂⟩
      · rcases splitLolli hΘ₁₂ (fun hb ↦ by rw [hk hb]) with ⟨Δ₁, Δ₂, n₁, n₂, hΔ', hn, ⟨e₁⟩, ⟨e₂⟩⟩
        exact mergeBranch_aux hk_pos hn (by rw [hΔ, hΔ']; ac_rfl : Δ = Δ₁ + (Δ₂ + {X.lolli Y}))
          ((FLDeriv.lolliL e₁ e₂).castCtx (by rw [optAdd_add_left, add_assoc]))
      · cases d₁ with
        | lolliR d₁' =>
            rcases splitLolli hΘ₁₂ (fun hb ↦ by have := hk hb; omega) with
              ⟨Δ₁, Δ₂, n₁, n₂, hΔ', hn, ⟨e₁⟩, ⟨e₂⟩⟩
            obtain ⟨eMid⟩ := ihRank X.rank (hrng X (by simp)) le_rfl e₁ d₁'
            obtain ⟨e⟩ := ihRank Y.rank (hrng Y (by simp)) le_rfl eMid e₂
            exact mergePair_aux n₁ n₂ Δ₁ Δ₂ Δ hΔ' (fun _ ↦ hk_pos (by omega))
              (fun _ ↦ hk_pos (by omega)) (e.castCtx (by ac_rfl))
        | _ => simp [FLDeriv.isRightRule] at hd₁
  | withL₁ d₂' =>
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hΓ'⟩ | ⟨rfl, hΓ'⟩
      · exact unaryPass {_} hΓ' hΔ d₂' rfl (by simp [FLDeriv.height]) (·.withL₁)
      · cases d₁ with
        | withR d₁₁ _ => exact cutSelf (by simp) d₁₁ hΓ' d₂' (by simp [FLDeriv.height])
        | _ => simp [FLDeriv.isRightRule] at hd₁
  | withL₂ d₂' =>
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hΓ'⟩ | ⟨rfl, hΓ'⟩
      · exact unaryPass {_} hΓ' hΔ d₂' rfl (by simp [FLDeriv.height]) (·.withL₂)
      · cases d₁ with
        | withR _ d₁₂ => exact cutSelf (by simp) d₁₂ hΓ' d₂' (by simp [FLDeriv.height])
        | _ => simp [FLDeriv.isRightRule] at hd₁
  | plusL d₂₁ d₂₂ =>
      rename_i Γ' X Y
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hΓ'⟩ | ⟨rfl, hΓ'⟩
      · obtain ⟨e₁⟩ := cutKeep (Δ.erase (X.plus Y) + {X}) d₂₁ (by rw [hΓ']; ac_rfl)
          (by simp [FLDeriv.height])
        obtain ⟨e₂⟩ := cutKeep (Δ.erase (X.plus Y) + {Y}) d₂₂ (by rw [hΓ']; ac_rfl)
          (by simp [FLDeriv.height])
        exact ⟨(FLDeriv.plusL (Γ := Γ + Δ.erase (X.plus Y)) (e₁.castCtx (by ac_rfl))
          (e₂.castCtx (by ac_rfl))).castCtx (by rw [add_assoc, ← hΔ])⟩
      · cases d₁ with
        | plusR₁ d₁' => exact cutSelf (by simp) d₁' hΓ' d₂₁ (by simp [FLDeriv.height])
        | plusR₂ d₁' => exact cutSelf (by simp) d₁' hΓ' d₂₂ (by simp [FLDeriv.height])
        | _ => simp [FLDeriv.isRightRule] at hd₁
  | weakL hw d₂' =>
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hΓ'⟩ | ⟨rfl, hΓ'⟩
      · exact unaryPass 0 hΓ' hΔ d₂' (add_zero _).symm (by simp [FLDeriv.height])
          (fun d ↦ (d.castCtx (add_zero _)).weakL hw)
      · cases k with
        | zero => exact weakenMultiset hw Γ (d₂'.castCtx (by rw [hΓ']; simp))
        | succ _ =>
            exact stepK (fun hb ↦ by have := hk hb; omega) d₂' hΓ' (by simp [FLDeriv.height])
  | contrL hc d₂' =>
      rename_i Γ' X
      rcases multiset_add_singleton_eq_add_replicate hΘ with ⟨_, hΔ, hΓ'⟩ | ⟨rfl, hΓ'⟩
      · exact unaryPass ({X} + {X}) hΓ' hΔ d₂' (by ac_rfl) (by simp [FLDeriv.height])
          (fun {Ξ} d ↦ (d.castCtx (by ac_rfl) : FLDeriv bW bC false (Ξ + {X} + {X}) C).contrL hc)
      · have hctx : Γ' + {X} + {X} = Δ + Multiset.replicate ((k + 1) + 1) X := by
          rw [hΓ']; simp only [Multiset.replicate_succ, ← Multiset.singleton_add]; ac_rfl
        exact stepK (fun hb ↦ absurd (hc.symm.trans hb) Bool.noConfusion) d₂' hctx
          (by simp [FLDeriv.height])
  | cut hcut _ _ => exact absurd hcut Bool.noConfusion
private theorem multicut_aux {α : Type u} (bW bC : Bool) :
    ∀ (r h : ℕ) {A : FLFormula α}, A.rank ≤ r → ∀ {k : ℕ}, (bC = false → k = 0) →
      ∀ {Γ Δ : Multiset (FLFormula α)} {C : FLFormula α} (d₁ : FLDeriv bW bC false Γ A)
        (d₂ : FLDeriv bW bC false (Δ + Multiset.replicate (k + 1) A) C),
        d₁.height + d₂.height ≤ h → SeqDerivable bW bC false (Γ + Δ) C
  | r, h, A, hr, k, hk, Γ, Δ, C, d₁, d₂, hh => by
      classical
      have ihRank : ∀ r' < r, ∀ {B : FLFormula α}, B.rank ≤ r' →
          ∀ {Γ₁ Γ₂ : Multiset (FLFormula α)} {D : FLFormula α}, FLDeriv bW bC false Γ₁ B →
            FLDeriv bW bC false (Γ₂ + {B}) D → SeqDerivable bW bC false (Γ₁ + Γ₂) D :=
        fun r' _ _ hBr _ _ _ e₁ e₂ ↦ multicut_aux bW bC r' (e₁.height + e₂.height) hBr
          (fun _ ↦ rfl) e₁ (e₂.castCtx (by simp)) le_rfl
      have ihH : ∀ h' < h, ∀ {A' : FLFormula α}, A'.rank ≤ r → ∀ {k' : ℕ}, (bC = false → k' = 0) →
          ∀ {Γ' Δ' : Multiset (FLFormula α)} {D : FLFormula α} (e₁ : FLDeriv bW bC false Γ' A')
            (e₂ : FLDeriv bW bC false (Δ' + Multiset.replicate (k' + 1) A') D),
            e₁.height + e₂.height ≤ h' → SeqDerivable bW bC false (Γ' + Δ') D :=
        fun h' _ _ hA' _ hk' _ _ _ e₁ e₂ he ↦ multicut_aux bW bC r h' hA' hk' e₁ e₂ he
      have stepL : ∀ {Γ' : Multiset (FLFormula α)} (d' : FLDeriv bW bC false Γ' A),
          d'.height < d₁.height → SeqDerivable bW bC false (Γ' + Δ) C :=
        fun d' hd' ↦ ihH (d'.height + d₂.height) (by omega) hr hk d' d₂ le_rfl
      have unaryL : ∀ {Γ' Θ' : Multiset (FLFormula α)} (P Q : Multiset (FLFormula α)),
          Γ = Γ' + P → ∀ (dSub : FLDeriv bW bC false Θ' A), Θ' = Γ' + Q →
          dSub.height < d₁.height → (∀ {Ξ : Multiset (FLFormula α)},
            FLDeriv bW bC false (Ξ + Q) C → FLDeriv bW bC false (Ξ + P) C) →
          SeqDerivable bW bC false (Γ + Δ) C := by
        rintro Γ' Θ' P Q rfl dSub rfl hdSub mkRule; obtain ⟨e⟩ := stepL dSub hdSub
        exact ⟨(mkRule (Ξ := Γ' + Δ) (e.castCtx (by ac_rfl))).castCtx (by ac_rfl)⟩
      if hd₁ : d₁.isRightRule = true then
        exact multicut_right_aux bW bC r ihRank h ihH hr hk d₁ hd₁ d₂ rfl hh
      else cases d₁ with
      | ax A => match k with
          | 0 => exact ⟨d₂.castCtx (by rw [Multiset.replicate_one]; ac_rfl)⟩
          | m + 1 => exact ⟨(contractReplicate (by cases bC <;> [simp at hk; rfl])
              A (m + 1) d₂).castCtx (by ac_rfl)⟩
      | oneR | topR _ | tensorR _ _ | lolliR _ | withR _ _ | plusR₁ _ | plusR₂ _ =>
          simp [FLDeriv.isRightRule] at hd₁
      | botL Γ' _ => exact ⟨(FLDeriv.botL (Γ' + Δ) C).castCtx (by ac_rfl)⟩
      | oneL d₁' =>
          exact unaryL {.one} 0 rfl d₁' (add_zero _).symm (by simp [FLDeriv.height])
            (fun d ↦ (d.castCtx (add_zero _)).oneL)
      | tensorL d₁' =>
          rename_i _ X Y
          exact unaryL {X.tensor Y} ({X} + {Y}) rfl d₁' (by ac_rfl) (by simp [FLDeriv.height])
            (fun {Ξ} d ↦ (d.castCtx (by ac_rfl) : FLDeriv bW bC false (Ξ + {X} + {Y}) C).tensorL)
      | lolliL d₁₁ d₁₂ =>
          rename_i Γ₁ Γ₂ X Y
          obtain ⟨e⟩ := stepL d₁₂ (by simp [FLDeriv.height])
          exact ⟨(FLDeriv.lolliL d₁₁ (e.castCtx (by ac_rfl)) :
            FLDeriv bW bC false (Γ₁ + (Γ₂ + Δ) + {X.lolli Y}) C).castCtx (by ac_rfl)⟩
      | withL₁ d₁' => exact unaryL {_} {_} rfl d₁' rfl (by simp [FLDeriv.height]) (·.withL₁)
      | withL₂ d₁' => exact unaryL {_} {_} rfl d₁' rfl (by simp [FLDeriv.height]) (·.withL₂)
      | plusL d₁₁ d₁₂ =>
          rename_i Γ' X Y
          obtain ⟨e₁⟩ := stepL d₁₁ (by simp [FLDeriv.height])
          obtain ⟨e₂⟩ := stepL d₁₂ (by simp [FLDeriv.height])
          exact ⟨(FLDeriv.plusL (Γ := Γ' + Δ) (e₁.castCtx (by ac_rfl))
            (e₂.castCtx (by ac_rfl))).castCtx (by ac_rfl)⟩
      | weakL hw d₁' =>
          exact unaryL {_} 0 rfl d₁' (add_zero _).symm (by simp [FLDeriv.height])
            (fun d ↦ (d.castCtx (add_zero _)).weakL hw)
      | contrL hc d₁' =>
          rename_i _ X
          exact unaryL {X} ({X} + {X}) rfl d₁' (by ac_rfl) (by simp [FLDeriv.height])
            (fun {Ξ} d ↦ (d.castCtx (by ac_rfl) : FLDeriv bW bC false (Ξ + {X} + {X}) C).contrL hc)
      | cut hcut _ _ => exact absurd hcut Bool.noConfusion
termination_by r h => (r, h)
private theorem elimCut {α : Type u} (bW bC : Bool) :
    ∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α},
      FLDeriv bW bC true Γ A → SeqDerivable bW bC false Γ A
  | _, _, .ax A => ⟨.ax A⟩ | _, _, .oneR => ⟨.oneR⟩ | _, _, .topR Γ => ⟨.topR Γ⟩
  | _, _, .botL Γ C => ⟨.botL Γ C⟩ | _, _, .oneL d => (elimCut bW bC d).oneL
  | _, _, .tensorL d => (elimCut bW bC d).tensorL | _, _, .lolliR d => (elimCut bW bC d).lolliR
  | _, _, .weakL hw d => (elimCut bW bC d).weakL hw | _, _, .withL₁ d => (elimCut bW bC d).withL₁
  | _, _, .withL₂ d => (elimCut bW bC d).withL₂ | _, _, .plusR₁ d => (elimCut bW bC d).plusR₁
  | _, _, .plusR₂ d => (elimCut bW bC d).plusR₂ | _, _, .contrL hc d => (elimCut bW bC d).contrL hc
  | _, _, .tensorR d₁ d₂ => (elimCut bW bC d₁).tensorR (elimCut bW bC d₂)
  | _, _, .lolliL d₁ d₂ => (elimCut bW bC d₁).lolliL (elimCut bW bC d₂)
  | _, _, .withR d₁ d₂ => (elimCut bW bC d₁).withR (elimCut bW bC d₂)
  | _, _, .plusL d₁ d₂ => (elimCut bW bC d₁).plusL (elimCut bW bC d₂)
  | _, _, .cut _ d₁ d₂ => (elimCut bW bC d₁).elim fun e₁ ↦ (elimCut bW bC d₂).elim fun e₂ ↦
      multicut_aux bW bC _ (e₁.height + e₂.height) le_rfl (fun _ ↦ rfl) e₁
        (e₂.castCtx (by simp)) le_rfl
/-- Unified Gentzen cut-elimination theorem (Hauptsatz) for `(bW, bC)`. -/
theorem cutElimination_admissible {α : Type u} (bW bC : Bool)
    {Γ : Multiset (FLFormula α)} {A : FLFormula α} :
    SeqDerivable bW bC true Γ A ↔ SeqDerivable bW bC false Γ A :=
  ⟨fun ⟨d⟩ ↦ elimCut bW bC d, fun ⟨d⟩ ↦ ⟨d.embedCut⟩⟩
/-- Gentzen's Hauptsatz for $\mathrm{FL}_e$. -/
theorem cutElimination_fle_admissible {α : Type u} {Γ : Multiset (FLFormula α)} {A : FLFormula α} :
    FLeDerivable Γ A ↔ FLeCutFreeDerivable Γ A := cutElimination_admissible false false
/-- Gentzen's Hauptsatz for $\mathrm{FL}_{ew}$. -/
theorem cutElimination_flew_admissible {α : Type u} {Γ : Multiset (FLFormula α)}
    {A : FLFormula α} : FLewDerivable Γ A ↔ FLewCutFreeDerivable Γ A :=
  cutElimination_admissible true false
/-- Gentzen's Hauptsatz for $\mathrm{LJ}$. -/
theorem cutElimination_lj_admissible {α : Type u} {Γ : Multiset (FLFormula α)} {A : FLFormula α} :
    LJDerivable Γ A ↔ LJCutFreeDerivable Γ A := cutElimination_admissible true true
end CutElimination
/-! ### Section 4: Subformula Property, Disjunction Property, Consistency, and Decidability -/
section ProofTheory
/-- Predicate asserting that every formula of `Γ ⊢ A` belongs to `S`. -/
@[reducible, expose] def seqIn {α : Type u} (S : Finset (FLFormula α))
    (Γ : Multiset (FLFormula α)) (A : FLFormula α) : Prop := (∀ Y ∈ Γ, Y ∈ S) ∧ A ∈ S
/-- Predicate expressing that every formula in a derivation tree belongs to `S`. -/
@[expose] def FLDeriv.AllFormulasIn {bW bC bCut : Bool} {α : Type u} [DecidableEq α]
    (S : Finset (FLFormula α)) {Γ : Multiset (FLFormula α)} {A : FLFormula α}
    (d : FLDeriv bW bC bCut Γ A) : Prop :=
  seqIn S Γ A ∧ match d with
    | .ax _ | .oneR | .topR _ | .botL _ _ => True
    | .oneL d | .tensorL d | .lolliR d | .withL₁ d | .withL₂ d
    | .plusR₁ d | .plusR₂ d | .weakL _ d | .contrL _ d => d.AllFormulasIn S
    | .tensorR d₁ d₂ | .lolliL d₁ d₂ | .withR d₁ d₂ | .plusL d₁ d₂ | .cut _ d₁ d₂ =>
        d₁.AllFormulasIn S ∧ d₂.AllFormulasIn S
theorem FLDeriv.allFormulasIn_mono {bW bC bCut : Bool} {α : Type u} [DecidableEq α]
    {S₁ S₂ : Finset (FLFormula α)} (hS : S₁ ⊆ S₂) :
    ∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α} {d : FLDeriv bW bC bCut Γ A},
      d.AllFormulasIn S₁ → d.AllFormulasIn S₂
  | _, _, .ax _, h | _, _, .oneR, h | _, _, .topR _, h | _, _, .botL _ _, h =>
      ⟨⟨fun _ hX ↦ hS (h.1.1 _ hX), hS h.1.2⟩, trivial⟩
  | _, _, .oneL d, h | _, _, .tensorL d, h | _, _, .lolliR d, h | _, _, .withL₁ d, h
  | _, _, .withL₂ d, h | _, _, .plusR₁ d, h | _, _, .plusR₂ d, h | _, _, .weakL _ d, h
  | _, _, .contrL _ d, h => ⟨⟨fun _ hX ↦ hS (h.1.1 _ hX), hS h.1.2⟩, d.allFormulasIn_mono hS h.2⟩
  | _, _, .tensorR d₁ d₂, h | _, _, .lolliL d₁ d₂, h | _, _, .withR d₁ d₂, h
  | _, _, .plusL d₁ d₂, h | _, _, .cut _ d₁ d₂, h =>
      ⟨⟨fun _ hX ↦ hS (h.1.1 _ hX), hS h.1.2⟩, d₁.allFormulasIn_mono hS h.2.1,
        d₂.allFormulasIn_mono hS h.2.2⟩
private theorem subMono {α : Type u} [DecidableEq α] {bW bC : Bool}
    {Γ₁ Γ₂ : Multiset (FLFormula α)} {A₁ A₂ : FLFormula α} (d : FLDeriv bW bC false Γ₁ A₁)
    (hΓ : ∀ X ∈ Γ₁, X ∈ seqSubformulas Γ₂ A₂) (hA : A₁ ∈ seqSubformulas Γ₂ A₂)
    (ih : d.AllFormulasIn (seqSubformulas Γ₁ A₁)) : d.AllFormulasIn (seqSubformulas Γ₂ A₂) :=
  FLDeriv.allFormulasIn_mono (fun _ hZ ↦ by
    rw [seqSubformulas_def, Finset.mem_union, Finset.mem_biUnion] at hZ
    rcases hZ with ⟨X, hX, hZX⟩ | hZA
    · exact subformulas_subset_seqSubformulas (hΓ X (Multiset.mem_toFinset.mp hX)) hZX
    · exact subformulas_subset_seqSubformulas hA hZA) ih
private theorem subR {α : Type u} [DecidableEq α] {bW bC : Bool} {Γ Γ' : Multiset (FLFormula α)}
    {X P : FLFormula α} (d : FLDeriv bW bC false Γ' X) (hΓ : ∀ Z ∈ Γ', Z ∈ Γ)
    (hX : X ∈ P.subformulas) (ih : d.AllFormulasIn (seqSubformulas Γ' X)) :
    d.AllFormulasIn (seqSubformulas Γ P) :=
  subMono d (fun _ h ↦ mem_seqSubformulas_of_mem_ctx (hΓ _ h))
    (subformulas_subset_seqSubformulas (mem_seqSubformulas_succ Γ P) hX) ih
private theorem subL_s {α : Type u} [DecidableEq α] {bW bC : Bool} {Γ₀ Θ : Multiset (FLFormula α)}
    {P C : FLFormula α} (d : FLDeriv bW bC false Θ C)
    (hΘ : ∀ Z ∈ Θ, Z ∈ Γ₀ ∨ Z ∈ P.subformulas) (ih : d.AllFormulasIn (seqSubformulas Θ C)) :
    d.AllFormulasIn (seqSubformulas (Γ₀ + {P}) C) :=
  subMono d (fun Z hZ ↦ (hΘ Z hZ).elim (fun h ↦ mem_seqSubformulas_of_mem_ctx (by simp [h]))
    (fun h ↦ subformulas_subset_seqSubformulas (mem_seqSubformulas_of_mem_ctx (by simp)) h))
    (mem_seqSubformulas_succ _ C) ih
private theorem subL_bin {α : Type u} [DecidableEq α] {bW bC : Bool} {Γ₀ : Multiset (FLFormula α)}
    {P Q C : FLFormula α} (hQ : Q ∈ P.subformulas) (d : FLDeriv bW bC false (Γ₀ + {Q}) C)
    (ih : d.AllFormulasIn (seqSubformulas (Γ₀ + {Q}) C)) :
    d.AllFormulasIn (seqSubformulas (Γ₀ + {P}) C) :=
  subL_s d (fun _ hZ ↦ (Multiset.mem_add.mp hZ).imp id
    (fun h ↦ by simp only [Multiset.mem_singleton.mp h]; exact hQ)) ih
private theorem subCtx {α : Type u} [DecidableEq α] {Γ : Multiset (FLFormula α)}
    {A : FLFormula α} : seqIn (seqSubformulas Γ A) Γ A :=
  ⟨fun _ ↦ mem_seqSubformulas_of_mem_ctx, mem_seqSubformulas_succ _ _⟩
/-- Subformula property for cut-free derivations. -/
theorem subformulaProperty {α : Type u} [DecidableEq α] (bW bC : Bool) :
    ∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α} (d : FLDeriv bW bC false Γ A),
      d.AllFormulasIn (seqSubformulas Γ A)
  | _, _, .ax _ | _, _, .oneR | _, _, .topR _ | _, _, .botL _ _ => ⟨subCtx, trivial⟩
  | _, _, .oneL d | _, _, .weakL _ d =>
      ⟨subCtx, subL_s d (fun _ ↦ Or.inl) (subformulaProperty bW bC d)⟩
  | _, _, .tensorL d | _, _, .contrL _ d => ⟨subCtx, subL_s d (fun _ hZ ↦ by
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hZ
      rcases hZ with (h | rfl) | rfl <;> [exact Or.inl h; exact Or.inr (by simp);
        exact Or.inr (by simp)]) (subformulaProperty bW bC d)⟩
  | _, _, .tensorR d₁ d₂ => ⟨subCtx,
      subR d₁ (fun _ h ↦ by simp [h]) (by simp) (subformulaProperty bW bC d₁),
      subR d₂ (fun _ h ↦ by simp [h]) (by simp) (subformulaProperty bW bC d₂)⟩
  | _, C, .lolliL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (A := X) (B := Y) d₁ d₂ =>
      have hP : X.lolli Y ∈ seqSubformulas (Γ₁ + Γ₂ + {X.lolli Y}) C :=
        mem_seqSubformulas_of_mem_ctx (by simp)
      ⟨subCtx, subMono d₁ (fun _ h ↦ mem_seqSubformulas_of_mem_ctx (by simp [h]))
          (subformulas_subset_seqSubformulas hP (by simp)) (subformulaProperty bW bC d₁),
        subMono d₂ (fun _ hZ ↦ (Multiset.mem_add.mp hZ).elim
          (fun h ↦ mem_seqSubformulas_of_mem_ctx (by simp [h]))
          (fun h ↦ subformulas_subset_seqSubformulas hP (by simp [Multiset.mem_singleton.mp h])))
          (mem_seqSubformulas_succ _ C) (subformulaProperty bW bC d₂)⟩
  | _, _, .lolliR (Γ := Γ₀) (A := X) (B := Y) d =>
      have hP : X.lolli Y ∈ seqSubformulas Γ₀ (X.lolli Y) := mem_seqSubformulas_succ _ _
      ⟨subCtx, subMono d (fun _ hZ ↦ (Multiset.mem_add.mp hZ).elim mem_seqSubformulas_of_mem_ctx
          (fun h ↦ subformulas_subset_seqSubformulas hP (by simp [Multiset.mem_singleton.mp h])))
          (subformulas_subset_seqSubformulas hP (by simp)) (subformulaProperty bW bC d)⟩
  | _, _, .withL₁ d | _, _, .withL₂ d => ⟨subCtx, subL_bin (by simp) d (subformulaProperty bW bC d)⟩
  | _, _, .withR d₁ d₂ => ⟨subCtx, subR d₁ (fun _ h ↦ h) (by simp) (subformulaProperty bW bC d₁),
      subR d₂ (fun _ h ↦ h) (by simp) (subformulaProperty bW bC d₂)⟩
  | _, _, .plusL d₁ d₂ => ⟨subCtx, subL_bin (by simp) d₁ (subformulaProperty bW bC d₁),
      subL_bin (by simp) d₂ (subformulaProperty bW bC d₂)⟩
  | _, _, .plusR₁ d | _, _, .plusR₂ d =>
      ⟨subCtx, subR d (fun _ h ↦ h) (by simp) (subformulaProperty bW bC d)⟩
  | _, _, .cut hcut _ _ => False.elim (Bool.noConfusion hcut)
/-- Disjunction property for $\mathrm{FL}_e$: if `0 ⊢ A \vee B`, then `0 ⊢ A` or `0 ⊢ B`. -/
theorem disjunctionProperty_fle {α : Type u} {A B : FLFormula α}
    (h : FLeDerivable 0 (A.plus B)) : FLeDerivable 0 A ∨ FLeDerivable 0 B := by
  have aux : ∀ {Γ : Multiset (FLFormula α)} {C : FLFormula α}, FLDeriv false false false Γ C →
      Γ = 0 → C = A.plus B → FLeCutFreeDerivable 0 A ∨ FLeCutFreeDerivable 0 B := fun d hΓ hC ↦ by
    cases d with
    | plusR₁ d₁ => cases hC; exact Or.inl ⟨d₁.castCtx hΓ⟩
    | plusR₂ d₂ => cases hC; exact Or.inr ⟨d₂.castCtx hΓ⟩
    | weakL hw _ | cut hw _ _ => exact False.elim (Bool.noConfusion hw)
    | oneR | topR _ | tensorR _ _ | lolliR _ | withR _ _ => cases hC
    | _ => have hc := congrArg Multiset.card hΓ; simp at hc
  exact (cutElimination_fle_admissible.mp h).elim fun d ↦
    (aux d rfl rfl).imp cutElimination_fle_admissible.mpr cutElimination_fle_admissible.mpr
/-- Syntactic consistency of `SeqDerivable bW bC true`. -/
theorem seqDerivable_consistent {α : Type u} (bW bC : Bool) :
    ¬ SeqDerivable bW bC true (0 : Multiset (FLFormula α)) .bot ∧
    ¬ SeqDerivable bW bC true (0 : Multiset (FLFormula α)) .zero := by
  have aux : ∀ {Γ : Multiset (FLFormula α)} {C : FLFormula α}, FLDeriv bW bC false Γ C →
      Γ = 0 → C = .bot ∨ C = .zero → False := fun d hΓ hC ↦ by
    cases d with
    | cut hw _ _ => exact Bool.noConfusion hw
    | oneR | topR _ | tensorR _ _ | lolliR _ | withR _ _ | plusR₁ _ | plusR₂ _ =>
        rcases hC with h | h <;> cases h
    | _ => have hc := congrArg Multiset.card hΓ; simp at hc
  exact ⟨fun h ↦ let ⟨d⟩ := (cutElimination_admissible bW bC).mp h; aux d rfl (Or.inl rfl),
         fun h ↦ let ⟨d⟩ := (cutElimination_admissible bW bC).mp h; aux d rfl (Or.inr rfl)⟩
/-- Subformula property, disjunction property, and syntactic consistency for $\mathrm{FL}_e$. -/
theorem subformulaProperty_and_consistency {α : Type u} [DecidableEq α] :
    (∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α} (d : FLDeriv false false false Γ A),
      d.AllFormulasIn (seqSubformulas Γ A)) ∧
    (∀ {A B : FLFormula α}, FLeDerivable 0 (A.plus B) → FLeDerivable 0 A ∨ FLeDerivable 0 B) ∧
    (¬ FLeDerivable (0 : Multiset (FLFormula α)) .bot ∧
      ¬ FLeDerivable (0 : Multiset (FLFormula α)) .zero) :=
  ⟨subformulaProperty false false, disjunctionProperty_fle, seqDerivable_consistent false false⟩
private theorem eraseW {α : Type u} [DecidableEq α] {Γ : Multiset (FLFormula α)} {B : FLFormula α}
    (hB : B ∈ Γ) :
    ((Γ.erase B).map FLFormula.weight).sum + B.weight = (Γ.map FLFormula.weight).sum := by
  conv_rhs => rw [← Multiset.cons_erase hB, Multiset.map_cons, Multiset.sum_cons, Nat.add_comm]
private theorem powW {α : Type u} {Γ Γ₁ : Multiset (FLFormula α)} (h : Γ₁ ≤ Γ) :
    (Γ₁.map FLFormula.weight).sum ≤ (Γ.map FLFormula.weight).sum := by
  rcases Multiset.le_iff_exists_add.mp h with ⟨_, rfl⟩; simp [Multiset.map_add, Multiset.sum_add]
private theorem powLe {α : Type u} [DecidableEq α] {Γ Γ₁ : Multiset (FLFormula α)}
    (h : Γ₁ ∈ Γ.powerset.toFinset.toList) : Γ₁ ≤ Γ :=
  Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp (Finset.mem_toList.mp h))
private theorem finMem {α : Type u} [DecidableEq α] {Γ : Multiset (FLFormula α)} {B : FLFormula α}
    (h : B ∈ Γ.toFinset.toList) : B ∈ Γ := Multiset.mem_toFinset.mp (Finset.mem_toList.mp h)
private theorem swT {α : Type u} [DecidableEq α] {Γ Γ₁ : Multiset (FLFormula α)} (hle : Γ₁ ≤ Γ)
    (X Y : FLFormula α) : seqWeight Γ₁ X < seqWeight Γ (X.tensor Y) ∧
    seqWeight (Γ - Γ₁) Y < seqWeight Γ (X.tensor Y) := by
  have := powW hle; have := powW (tsub_le_self (a := Γ) (b := Γ₁))
  have := X.weight_pos; have := Y.weight_pos
  simp only [seqWeight_def, FLFormula.weight_tensor]; omega
private theorem swE {α : Type u} [DecidableEq α] {Γ : Multiset (FLFormula α)} {B : FLFormula α}
    (hB : B ∈ Γ) (A : FLFormula α) : seqWeight (Γ.erase B) A < seqWeight Γ A := by
  have := eraseW hB; have := B.weight_pos; simp only [seqWeight_def]; omega
private theorem swA {α : Type u} [DecidableEq α] {Γ : Multiset (FLFormula α)} {B X Y : FLFormula α}
    (hB : B ∈ Γ) (h2 : B.weight = X.weight + Y.weight + 1) (A : FLFormula α) :
    seqWeight (Γ.erase B + {X}) A < seqWeight Γ A ∧ seqWeight (Γ.erase B + {Y}) A < seqWeight Γ A ∧
    seqWeight (Γ.erase B + {X} + {Y}) A < seqWeight Γ A := by
  have := eraseW hB; have := B.weight_pos
  simp only [seqWeight_def, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
    Multiset.sum_singleton]; omega
private theorem swL {α : Type u} [DecidableEq α] {Γ Γ₁ : Multiset (FLFormula α)}
    {B X Y A : FLFormula α} (hB : B ∈ Γ) (h2 : B.weight = X.weight + Y.weight + 1)
    (hle : Γ₁ ≤ Γ.erase B) :
    seqWeight Γ₁ X < seqWeight Γ A ∧ seqWeight (Γ.erase B - Γ₁ + {Y}) A < seqWeight Γ A := by
  have := eraseW hB; have := powW hle; have := powW (tsub_le_self (a := Γ.erase B) (b := Γ₁))
  have := A.weight_pos
  simp only [seqWeight_def, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
    Multiset.sum_singleton]; omega
/-- Decision procedure for cut-free $\mathrm{FL}_e$ (`bW = false`) and
$\mathrm{FL}_{ew}$ (`bW = true`). -/
noncomputable def decideSeq (bW : Bool) {α : Type u} [DecidableEq α]
    (Γ : Multiset (FLFormula α)) (A : FLFormula α) : Bool :=
  decide (Γ = {A}) || decide (Γ = 0 ∧ A = .one) || decide (A = .top) || decide (.bot ∈ Γ) ||
  (match A with
  | .tensor X Y =>
      Γ.powerset.toFinset.toList.attach.any fun x ↦ decideSeq bW x.1 X && decideSeq bW (Γ - x.1) Y
  | .lolli X Y => decideSeq bW (Γ + {X}) Y | .«with» X Y => decideSeq bW Γ X && decideSeq bW Γ Y
  | .plus X Y => decideSeq bW Γ X || decideSeq bW Γ Y | _ => false) ||
  (Γ.toFinset.toList.attach.any fun x ↦
    (if bW then decideSeq bW (Γ.erase x.1) A else false) ||
    match hBeq : x.1 with
    | .one => decideSeq bW (Γ.erase x.1) A | .tensor X Y => decideSeq bW (Γ.erase x.1 + {X} + {Y}) A
    | .lolli X Y => (Γ.erase x.1).powerset.toFinset.toList.attach.any fun y ↦
        decideSeq bW y.1 X && decideSeq bW (Γ.erase x.1 - y.1 + {Y}) A
    | .«with» X Y => decideSeq bW (Γ.erase x.1 + {X}) A || decideSeq bW (Γ.erase x.1 + {Y}) A
    | .plus X Y => decideSeq bW (Γ.erase x.1 + {X}) A && decideSeq bW (Γ.erase x.1 + {Y}) A
    | _ => false)
termination_by seqWeight Γ A
decreasing_by
  all_goals first
    | exact (swT (powLe x.2) _ _).1 | exact (swT (powLe x.2) _ _).2 | exact swE (finMem x.2) A
    | exact (swA (finMem x.2) (hBeq ▸ FLFormula.weight_tensor _ _) A).2.2
    | exact (swL (finMem x.2) (hBeq ▸ FLFormula.weight_lolli _ _) (powLe y.2)).1
    | exact (swL (finMem x.2) (hBeq ▸ FLFormula.weight_lolli _ _) (powLe y.2)).2
    | exact (swA (finMem x.2) (hBeq ▸ FLFormula.weight_with _ _) A).1
    | exact (swA (finMem x.2) (hBeq ▸ FLFormula.weight_with _ _) A).2.1
    | exact (swA (finMem x.2) (hBeq ▸ FLFormula.weight_plus _ _) A).1
    | exact (swA (finMem x.2) (hBeq ▸ FLFormula.weight_plus _ _) A).2.1
    | (simp only [seqWeight_def, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton, FLFormula.weight_lolli, FLFormula.weight_with,
          FLFormula.weight_plus]; omega)
private theorem pow_any_eq {α : Type u} [DecidableEq α] {M : Multiset (FLFormula α)}
    {p : Multiset (FLFormula α) → Bool}
    (h : (M.powerset.toFinset.toList.attach.any fun x ↦ p x.1) = true) :
    ∃ M₁ : Multiset (FLFormula α), M₁ ≤ M ∧ p M₁ = true := by
  rcases List.any_eq_true.mp h with ⟨⟨M₁, hM₁⟩, _, hp⟩; exact ⟨M₁, powLe hM₁, hp⟩
private theorem pow_any_mpr {α : Type u} [DecidableEq α] {M M₁ : Multiset (FLFormula α)}
    {p : Multiset (FLFormula α) → Bool} (hle : M₁ ≤ M) (hp : p M₁ = true) :
    (M.powerset.toFinset.toList.attach.any fun x ↦ p x.1) = true :=
  List.any_eq_true.mpr ⟨⟨M₁, Finset.mem_toList.mpr (Multiset.mem_toFinset.mpr
    (Multiset.mem_powerset.mpr hle))⟩, List.mem_attach _ _, hp⟩
private theorem decideSeq_sound {α : Type u} [DecidableEq α] (bW : Bool) :
    ∀ (n : ℕ) (Γ : Multiset (FLFormula α)) (A : FLFormula α),
      seqWeight Γ A ≤ n → decideSeq bW Γ A = true → SeqDerivable bW false false Γ A
  | 0, _, A, hn, _ => by have := A.weight_pos; simp only [seqWeight_def] at hn; omega
  | n + 1, Γ, A, hn, hd => by
      have ih : ∀ {Γ' : Multiset (FLFormula α)} {C' : FLFormula α},
          seqWeight Γ' C' < seqWeight Γ A → decideSeq bW Γ' C' = true →
          SeqDerivable bW false false Γ' C' := fun _ h ↦ decideSeq_sound bW n _ _ (by omega) h
      unfold decideSeq at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
      rcases hd with ((((hax | hone) | htop) | hbot) | hR) | hL
      · exact hax ▸ SeqDerivable.ax A
      · exact hone.1 ▸ hone.2 ▸ SeqDerivable.oneR
      · exact htop ▸ SeqDerivable.topR Γ
      · exact multiset_erase_split hbot ▸ SeqDerivable.botL _ A
      · cases A with
        | tensor X Y =>
            rcases pow_any_eq (p := fun Γ₁ ↦ decideSeq bW Γ₁ X && decideSeq bW (Γ - Γ₁) Y) hR with
              ⟨Γ₁, hle, h12⟩
            rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩; have ht := swT hle X Y
            exact (add_tsub_cancel_of_le hle) ▸ SeqDerivable.tensorR (ih ht.1 h1) (ih ht.2 h2)
        | lolli X Y => exact SeqDerivable.lolliR (ih (by
            simp only [seqWeight_def, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
              Multiset.sum_singleton, FLFormula.weight_lolli]; omega) hR)
        | «with» X Y =>
            rcases Bool.and_eq_true_iff.mp hR with ⟨h1, h2⟩
            exact SeqDerivable.withR (ih (by simp [seqWeight_def]) h1)
              (ih (by simp [seqWeight_def]) h2)
        | plus X Y =>
            rcases Bool.or_eq_true_iff.mp hR with h1 | h2
            · exact SeqDerivable.plusR₁ (ih (by simp [seqWeight_def]) h1)
            · exact SeqDerivable.plusR₂ (ih (by simp [seqWeight_def]) h2)
        | atom _ | one | zero | top | bot => cases hR
      · rcases List.any_eq_true.mp hL with ⟨⟨B, hBm⟩, _, hBr⟩; have hB := finMem hBm
        have hΓ := multiset_erase_split hB; dsimp only at hBr
        rcases Bool.or_eq_true_iff.mp hBr with hW | hRule
        · cases bW with
          | false => cases hW | true => exact hΓ ▸ SeqDerivable.weakL rfl (ih (swE hB A) hW)
        · cases B with
          | one => exact hΓ ▸ SeqDerivable.oneL (ih (swE hB A) hRule)
          | tensor X Y =>
              exact hΓ ▸ SeqDerivable.tensorL (A := X) (B := Y)
                (ih (swA hB (FLFormula.weight_tensor X Y) A).2.2 hRule)
          | lolli X Y =>
              rcases pow_any_eq (p := fun Γ₁ ↦
                decideSeq bW Γ₁ X && decideSeq bW (Γ.erase (X.lolli Y) - Γ₁ + {Y}) A)
                hRule with ⟨Γ₁, hle, h12⟩
              rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
              have hl := swL (A := A) hB (FLFormula.weight_lolli X Y) hle
              exact (show Γ = Γ₁ + (Γ.erase (X.lolli Y) - Γ₁) + {X.lolli Y} by
                rw [add_tsub_cancel_of_le hle, ← hΓ]) ▸
                SeqDerivable.lolliL (ih hl.1 h1) (ih hl.2 h2)
          | «with» X Y =>
              have hw := swA hB (FLFormula.weight_with X Y) A
              rcases Bool.or_eq_true_iff.mp hRule with h1 | h2
              · exact hΓ ▸ SeqDerivable.withL₁ (ih hw.1 h1)
              · exact hΓ ▸ SeqDerivable.withL₂ (ih hw.2.1 h2)
          | plus X Y =>
              have hw := swA hB (FLFormula.weight_plus X Y) A
              rcases Bool.and_eq_true_iff.mp hRule with ⟨h1, h2⟩
              exact hΓ ▸ SeqDerivable.plusL (ih hw.1 h1) (ih hw.2.1 h2)
          | atom _ | zero | top | bot => cases hRule
private theorem add_singleton_erase {α : Type u} [DecidableEq α] (Γ : Multiset (FLFormula α))
    (B : FLFormula α) : (Γ + {B}).erase B = Γ := by
  rw [Multiset.erase_add_right_pos Γ (Multiset.mem_singleton_self B), Multiset.erase_singleton,
    add_zero]
private theorem decideSeq_of_left {α : Type u} [DecidableEq α] (bW : Bool)
    (Γ₀ : Multiset (FLFormula α)) (B A : FLFormula α)
    (h : ((if bW then decideSeq bW Γ₀ A else false) ||
      (match B with
      | .one => decideSeq bW Γ₀ A | .tensor X Y => decideSeq bW (Γ₀ + {X} + {Y}) A
      | .lolli X Y => (Γ₀.powerset.toFinset.toList.attach.any fun x ↦
          decideSeq bW x.1 X && decideSeq bW (Γ₀ - x.1 + {Y}) A)
      | .«with» X Y => decideSeq bW (Γ₀ + {X}) A || decideSeq bW (Γ₀ + {Y}) A
      | .plus X Y => decideSeq bW (Γ₀ + {X}) A && decideSeq bW (Γ₀ + {Y}) A | _ => false)) = true) :
    decideSeq bW (Γ₀ + {B}) A = true := by
  unfold decideSeq; rw [Bool.or_eq_true]; refine Or.inr ?_; rw [List.any_eq_true]
  refine ⟨⟨B, Finset.mem_toList.mpr (Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inr (by simp))))⟩, List.mem_attach _ _, ?_⟩; dsimp only
  rcases Bool.or_eq_true_iff.mp h with hW | hM
  · exact Bool.or_eq_true_iff.mpr (Or.inl (by simpa [add_singleton_erase] using hW))
  · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
    cases B with
    | lolli _ _ => dsimp only at hM ⊢; rw [add_singleton_erase]; exact hM
    | _ => simp only [add_singleton_erase] at hM ⊢; exact hM
private theorem decideSeq_complete {α : Type u} [DecidableEq α] (bW : Bool)
    {Γ : Multiset (FLFormula α)} {A : FLFormula α} (d : FLDeriv bW false false Γ A) :
    decideSeq bW Γ A = true := by
  induction d with
  | ax _ => unfold decideSeq; simp only [decide_true, Bool.true_or]
  | oneR | topR _ => unfold decideSeq; simp only [and_self, decide_true, Bool.or_true, Bool.true_or]
  | botL _ _ => unfold decideSeq; simp only [Multiset.mem_add, Multiset.mem_singleton, or_true,
      decide_true, Bool.or_true, Bool.true_or]
  | lolliR _ ih | plusR₁ _ ih | plusR₂ _ ih =>
      unfold decideSeq; simp only [ih, Bool.or_true, Bool.true_or]
  | withR _ _ ih₁ ih₂ =>
      unfold decideSeq; simp only [ih₁, ih₂, Bool.and_self, Bool.or_true, Bool.true_or]
  | @tensorR Γ₁ Γ₂ X Y _ _ ih₁ ih₂ =>
      unfold decideSeq; dsimp only; rw [Bool.or_eq_true, Bool.or_eq_true]
      exact Or.inl (Or.inr (pow_any_mpr (p := fun Δ ↦
        decideSeq bW Δ X && decideSeq bW (Γ₁ + Γ₂ - Δ) Y)
        (Multiset.le_add_right Γ₁ Γ₂) (Bool.and_eq_true_iff.mpr ⟨ih₁, by simpa using ih₂⟩)))
  | oneL _ ih => exact decideSeq_of_left bW _ .one _ (by simp [ih])
  | @tensorL _ X Y _ _ ih => exact decideSeq_of_left bW _ (X.tensor Y) _ (by simp [ih])
  | @lolliL Γ₁ Γ₂ X Y _ _ _ ih₁ ih₂ =>
      exact decideSeq_of_left bW (Γ₁ + Γ₂) (X.lolli Y) _ (Bool.or_eq_true_iff.mpr (Or.inr
        (pow_any_mpr (p := fun Δ ↦ decideSeq bW Δ X && decideSeq bW (Γ₁ + Γ₂ - Δ + {Y}) _)
          (Multiset.le_add_right Γ₁ Γ₂) (Bool.and_eq_true_iff.mpr ⟨ih₁, by simpa using ih₂⟩))))
  | @withL₁ _ X Y _ _ ih | @withL₂ _ X Y _ _ ih =>
      exact decideSeq_of_left bW _ (X.«with» Y) _ (by simp [ih])
  | @plusL _ X Y _ _ _ ih₁ ih₂ => exact decideSeq_of_left bW _ (X.plus Y) _ (by simp [ih₁, ih₂])
  | @weakL _ X _ hw _ ih => subst hw; exact decideSeq_of_left true _ X _ (by simp [ih])
  | contrL hc _ | cut hc _ _ => exact False.elim (Bool.noConfusion hc)
theorem seqDerivable_iff_decideSeq {α : Type u} [DecidableEq α] (bW : Bool)
    (Γ : Multiset (FLFormula α)) (A : FLFormula α) :
    SeqDerivable bW false false Γ A ↔ decideSeq bW Γ A = true :=
  ⟨fun ⟨d⟩ ↦ decideSeq_complete bW d, fun h ↦ decideSeq_sound bW _ Γ A le_rfl h⟩
section DecidableInst
variable {α : Type u} [DecidableEq α] (Γ : Multiset (FLFormula α)) (A : FLFormula α)
noncomputable instance instDecidableFLeCutFreeDerivable : Decidable (FLeCutFreeDerivable Γ A) :=
  decidable_of_iff (decideSeq false Γ A = true) (seqDerivable_iff_decideSeq false Γ A).symm
noncomputable instance instDecidableFLeDerivable : Decidable (FLeDerivable Γ A) :=
  decidable_of_iff (FLeCutFreeDerivable Γ A) cutElimination_fle_admissible.symm
noncomputable instance instDecidableFLewCutFreeDerivable : Decidable (FLewCutFreeDerivable Γ A) :=
  decidable_of_iff (decideSeq true Γ A = true) (seqDerivable_iff_decideSeq true Γ A).symm
noncomputable instance instDecidableFLewDerivable : Decidable (FLewDerivable Γ A) :=
  decidable_of_iff (FLewCutFreeDerivable Γ A) cutElimination_flew_admissible.symm
end DecidableInst
end ProofTheory
/-! ### Section 5: Commutative Residuated Lattice Valuations and Completeness -/
section AlgebraicSemantics
/-- Valuation into a pointed bounded commutative residuated lattice `(L, 1, *, ⇨, ⊓, ⊔, ⊥, ⊤)`. -/
structure ResiduatedValuation (α : Type u) (L : Type v)
    [CommResiduatedLattice L] [BoundedOrder L] where
  /-- Distinguished element interpreting the additive constant `0`. -/
  zeroElem : L
  /-- Assignment of propositional atoms to elements of `L`. -/
  val : α → L
/-- Pointed bounded commutative residuated lattice valuation model for $\mathrm{FL}_e$. -/
abbrev CommutativeResiduatedLatticeModel (α : Type u) (L : Type v)
    [CommResiduatedLattice L] [BoundedOrder L] := ResiduatedValuation α L
namespace ResiduatedValuation
/-- Formula denotation under a valuation in a pointed bounded commutative residuated lattice. -/
@[expose] def eval {α : Type u} {L : Type v} {CR : CommResiduatedLattice L} {BO : BoundedOrder L}
    (M : @ResiduatedValuation α L CR BO) : FLFormula α → L
  | .atom a => M.val a | .one => @One.one L CR.toOne | .zero => M.zeroElem
  | .top => @Top.top L BO.toTop | .bot => @Bot.bot L BO.toBot
  | .tensor A B => let _ := CR; M.eval A * M.eval B
  | .lolli A B => let _ := CR; M.eval A ⇨ M.eval B
  | .«with» A B => let _ := CR; M.eval A ⊓ M.eval B
  | .plus A B => let _ := CR; M.eval A ⊔ M.eval B
section EvalSimp
variable {α : Type u} {L : Type v} {CR : CommResiduatedLattice L} {BO : BoundedOrder L}
  (M : @ResiduatedValuation α L CR BO) (a : α) (A B : FLFormula α)
@[simp, grind =] theorem eval_atom : M.eval (.atom a) = M.val a := rfl
@[simp, grind =] theorem eval_one : M.eval .one = let _ := CR; (1 : L) := rfl
@[simp, grind =] theorem eval_zero : M.eval .zero = M.zeroElem := rfl
@[simp, grind =] theorem eval_top : M.eval .top = let _ := BO; (⊤ : L) := rfl
@[simp, grind =] theorem eval_bot : M.eval .bot = let _ := BO; (⊥ : L) := rfl
@[simp, grind =] theorem eval_tensor : M.eval (A.tensor B) = let _ := CR; M.eval A * M.eval B := rfl
@[simp, grind =] theorem eval_lolli : M.eval (A.lolli B) = let _ := CR; M.eval A ⇨ M.eval B := rfl
@[simp, grind =] theorem eval_with : M.eval (A.«with» B) = let _ := CR; M.eval A ⊓ M.eval B := rfl
@[simp, grind =] theorem eval_plus : M.eval (A.plus B) = let _ := CR; M.eval A ⊔ M.eval B := rfl
end EvalSimp
/-- Multiset antecedent denotation `(Γ.map M.eval).prod`. -/
@[expose] def ctxEval {α : Type u} {L : Type v} {CR : CommResiduatedLattice L} {BO : BoundedOrder L}
    (M : @ResiduatedValuation α L CR BO) (Γ : Multiset (FLFormula α)) : L :=
  @Multiset.prod L CR.toCommMonoid (Γ.map M.eval)
section CtxEvalSimp
variable {α : Type u} {L : Type v} {CR : CommResiduatedLattice L} {BO : BoundedOrder L}
  (M : @ResiduatedValuation α L CR BO)
theorem ctxEval_def (Γ : Multiset (FLFormula α)) :
    M.ctxEval Γ = let _ := CR; (Γ.map M.eval).prod := rfl
@[simp, grind =] theorem ctxEval_zero : M.ctxEval 0 = let _ := CR; (1 : L) :=
  by let _ := CR; simp [ctxEval_def]
@[simp, grind =] theorem ctxEval_singleton (A : FLFormula α) : M.ctxEval {A} = M.eval A :=
  by let _ := CR; simp [ctxEval_def]
@[simp, grind =] theorem ctxEval_add (Γ Δ : Multiset (FLFormula α)) :
    M.ctxEval (Γ + Δ) = let _ := CR; M.ctxEval Γ * M.ctxEval Δ :=
  by let _ := CR; simp [ctxEval_def]
@[simp, grind =] theorem ctxEval_cons (A : FLFormula α) (Γ : Multiset (FLFormula α)) :
    M.ctxEval (A ::ₘ Γ) = let _ := CR; M.eval A * M.ctxEval Γ :=
  by let _ := CR; simp [ctxEval_def]
end CtxEvalSimp
/-- Integrality (`1 = ⊤`) of a bounded commutative residuated lattice. -/
@[expose] def IsIntegral (L : Type v) [CommResiduatedLattice L] [BoundedOrder L] : Prop :=
  (1 : L) = ⊤
/-- Square-increasingness (`x ≤ x * x`), validating contraction in residuated lattices. -/
@[expose] def IsIdempotent (L : Type v) [CommResiduatedLattice L] : Prop := ∀ x : L, x ≤ x * x
/-- Valuation into a `BoundedCommResiduatedLattice`. -/
@[reducible, expose] def ofBoundedCommResiduatedLattice {α : Type u} (L : Type v)
    [BoundedCommResiduatedLattice L] (zeroElem : L) (val : α → L) :
    CommutativeResiduatedLatticeModel α L := ⟨zeroElem, val⟩
/-- Valuation into a `HeytingAlgebra` viewed as a bounded commutative residuated lattice. -/
@[reducible, expose] def ofHeytingAlgebra {α : Type u} (H : Type v) [HeytingAlgebra H]
    (zeroElem : H) (val : α → H) :
    let inst := PaperLib.HeytingAlgebra.toBoundedCommResiduatedLattice H
    @ResiduatedValuation α H inst.toCommResiduatedLattice inst.toBoundedOrder :=
  let inst := PaperLib.HeytingAlgebra.toBoundedCommResiduatedLattice H
  @ResiduatedValuation.mk α H inst.toCommResiduatedLattice inst.toBoundedOrder zeroElem val
end ResiduatedValuation
open ResiduatedValuation CommResiduatedLattice ResiduatedLattice in
private theorem flDeriv_sound {α : Type u} {L : Type v} [CommResiduatedLattice L] [BoundedOrder L]
    {bW bC bCut : Bool} (M : CommutativeResiduatedLatticeModel α L)
    (hW : bW = true → ResiduatedValuation.IsIntegral L)
    (hC : bC = true → ResiduatedValuation.IsIdempotent L) :
    ∀ {Γ : Multiset (FLFormula α)} {A : FLFormula α}, FLDeriv bW bC bCut Γ A →
      M.ctxEval Γ ≤ M.eval A
  | _, _, .ax _ | _, _, .oneR => by simp | _, _, .topR _ => le_top
  | _, _, .oneL d => by simpa [mul_one] using flDeriv_sound M hW hC d
  | _, _, .botL _ _ => by simp [mul_le_iff_le_himp]
  | _, _, .tensorL d => by simpa [mul_assoc] using flDeriv_sound M hW hC d
  | _, _, .tensorR d₁ d₂ =>
      by simpa using mul_mono (flDeriv_sound M hW hC d₁) (flDeriv_sound M hW hC d₂)
  | _, _, .lolliL (Γ₁ := Γ₁) (Γ₂ := Γ₂) d₁ d₂ => by
      have h1 := flDeriv_sound M hW hC d₁; have h2 := flDeriv_sound M hW hC d₂
      simp only [ctxEval_add, ctxEval_singleton, eval_lolli] at h2 ⊢
      rw [mul_assoc (M.ctxEval Γ₁), mul_comm (M.ctxEval Γ₂), ← mul_assoc]
      exact (mul_mono ((mul_mono h1 le_rfl).trans (mul_himp_le _ _)) le_rfl).trans
        (by rw [mul_comm]; exact h2)
  | _, _, .lolliR d => mul_le_iff_le_himp.mp (by simpa [mul_comm] using flDeriv_sound M hW hC d)
  | _, _, .withL₁ d =>
      by simpa using (mul_mono le_rfl inf_le_left).trans (by simpa using flDeriv_sound M hW hC d)
  | _, _, .withL₂ d =>
      by simpa using (mul_mono le_rfl inf_le_right).trans (by simpa using flDeriv_sound M hW hC d)
  | _, _, .withR d₁ d₂ => le_inf (flDeriv_sound M hW hC d₁) (flDeriv_sound M hW hC d₂)
  | _, _, .plusL d₁ d₂ => by
      have h1 := flDeriv_sound M hW hC d₁; have h2 := flDeriv_sound M hW hC d₂
      simp only [ctxEval_add, ctxEval_singleton, eval_plus] at h1 h2 ⊢
      exact mul_le_iff_le_himp.mpr (sup_le (mul_le_iff_le_himp.mp h1) (mul_le_iff_le_himp.mp h2))
  | _, _, .plusR₁ d => le_sup_of_le_left (flDeriv_sound M hW hC d)
  | _, _, .plusR₂ d => le_sup_of_le_right (flDeriv_sound M hW hC d)
  | _, _, .weakL hw d => by
      simpa using (mul_mono le_rfl le_top).trans
        (by rw [← hW hw, mul_one]; exact flDeriv_sound M hW hC d)
  | _, _, .contrL hc d => by
      simpa using (mul_mono le_rfl (hC hc _)).trans
        (by rw [← mul_assoc]; simpa using flDeriv_sound M hW hC d)
  | _, _, .cut _ d₁ d₂ => by
      simpa using (mul_mono (flDeriv_sound M hW hC d₁) le_rfl).trans
        (by rw [mul_comm]; simpa using flDeriv_sound M hW hC d₂)
/-- Soundness of `SeqDerivable bW bC bCut` in pointed bounded commutative residuated lattices. -/
theorem seqDerivable_sound {α : Type u} {L : Type v} [CommResiduatedLattice L] [BoundedOrder L]
    {bW bC bCut : Bool} {Γ : Multiset (FLFormula α)} {A : FLFormula α}
    (h : SeqDerivable bW bC bCut Γ A) (M : CommutativeResiduatedLatticeModel α L)
    (hW : bW = true → ResiduatedValuation.IsIntegral L)
    (hC : bC = true → ResiduatedValuation.IsIdempotent L) : M.ctxEval Γ ≤ M.eval A :=
  flDeriv_sound M hW hC (Classical.choice h)
section Lindenbaum
open SeqDerivable
private theorem lb_cut {bW bC : Bool} {α : Type u} {A B C : FLFormula α}
    (h1 : SeqDerivable bW bC true {A} B) (h2 : SeqDerivable bW bC true {B} C) :
    SeqDerivable bW bC true {A} C :=
  (cut rfl h1 (h2.castCtx (zero_add _).symm)).castCtx (add_zero _)
private theorem lb_unary {bW bC : Bool} {α : Type u} {P Q C : FLFormula α}
    (mk : SeqDerivable bW bC true (0 + {P}) C → SeqDerivable bW bC true (0 + {Q}) C)
    (h : SeqDerivable bW bC true {P} C) : SeqDerivable bW bC true {Q} C :=
  (mk (h.castCtx (zero_add _).symm)).castCtx (zero_add _)
private theorem lb_tensorL {bW bC : Bool} {α : Type u} {A B C : FLFormula α}
    (h : SeqDerivable bW bC true ({A} + {B}) C) : SeqDerivable bW bC true {A.tensor B} C :=
  (tensorL (h.castCtx (by ac_rfl))).castCtx (zero_add _)
@[reducible] private def lbSetoid (bW bC : Bool) (α : Type u) : Setoid (FLFormula α) :=
  ⟨fun A B ↦ SeqDerivable bW bC true {A} B ∧ SeqDerivable bW bC true {B} A,
   ⟨fun A ↦ ⟨ax A, ax A⟩, fun h ↦ ⟨h.2, h.1⟩, fun h₁ h₂ ↦ ⟨lb_cut h₁.1 h₂.1, lb_cut h₂.2 h₁.2⟩⟩⟩
private def LB (bW bC : Bool) (α : Type u) : Type u := Quotient (lbSetoid bW bC α)
private theorem lb_plus_mono {bW bC : Bool} {α : Type u} {A₁ A₂ B₁ B₂ : FLFormula α}
    (hA : SeqDerivable bW bC true {A₁} A₂) (hB : SeqDerivable bW bC true {B₁} B₂) :
    SeqDerivable bW bC true {A₁.plus B₁} (A₂.plus B₂) :=
  (plusL (plusR₁ (hA.castCtx (zero_add _).symm))
    (plusR₂ (hB.castCtx (zero_add _).symm))).castCtx (zero_add _)
private instance instLBLattice (bW bC : Bool) (α : Type u) : Lattice (LB bW bC α) where
  le := Quotient.lift₂ (fun A B ↦ SeqDerivable bW bC true {A} B) fun _ _ _ _ hA hB ↦ propext
    ⟨fun h ↦ lb_cut hA.2 (lb_cut h hB.1), fun h ↦ lb_cut hA.1 (lb_cut h hB.2)⟩
  le_refl x := Quotient.inductionOn x ax
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ lb_cut
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ hxy hyx ↦ Quotient.sound ⟨hxy, hyx⟩
  sup := Quotient.map₂ FLFormula.plus fun _ _ hA _ _ hB ↦
    ⟨lb_plus_mono hA.1 hB.1, lb_plus_mono hA.2 hB.2⟩
  le_sup_left x y := Quotient.inductionOn₂ x y fun A _ ↦ plusR₁ (ax A)
  le_sup_right x y := Quotient.inductionOn₂ x y fun _ B ↦ plusR₂ (ax B)
  sup_le x y z := Quotient.inductionOn₃ x y z fun _ _ _ hAC hBC ↦
    (plusL (hAC.castCtx (zero_add _).symm) (hBC.castCtx (zero_add _).symm)).castCtx (zero_add _)
  inf := Quotient.map₂ FLFormula.«with» fun _ _ hA _ _ hB ↦
    ⟨withR (lb_unary withL₁ hA.1) (lb_unary withL₂ hB.1),
      withR (lb_unary withL₁ hA.2) (lb_unary withL₂ hB.2)⟩
  inf_le_left x y := Quotient.inductionOn₂ x y fun A _ ↦ lb_unary withL₁ (ax A)
  inf_le_right x y := Quotient.inductionOn₂ x y fun _ B ↦ lb_unary withL₂ (ax B)
  le_inf x y z := Quotient.inductionOn₃ x y z fun _ _ _ hCA hCB ↦ withR hCA hCB
private instance instLBBounded (bW bC : Bool) (α : Type u) : BoundedOrder (LB bW bC α) where
  top := ⟦.top⟧; bot := ⟦.bot⟧
  le_top x := Quotient.inductionOn x fun A ↦ topR (bW := bW) (bC := bC) {A}
  bot_le x := Quotient.inductionOn x fun A ↦ (botL (bW := bW) (bC := bC) 0 A).castCtx (zero_add _)
private instance instLBCommResiduated (bW bC : Bool) (α : Type u) :
    CommResiduatedLattice (LB bW bC α) where
  one := ⟦.one⟧
  mul := Quotient.map₂ FLFormula.tensor fun _ _ hA _ _ hB ↦
    ⟨lb_tensorL (tensorR hA.1 hB.1), lb_tensorL (tensorR hA.2 hB.2)⟩
  himp := Quotient.map₂ FLFormula.lolli fun _ _ hA _ _ hB ↦
    ⟨lolliR ((lolliL hA.2 (hB.1.castCtx (zero_add _).symm)).castCtx (by ac_rfl)),
     lolliR ((lolliL hA.1 (hB.2.castCtx (zero_add _).symm)).castCtx (by ac_rfl))⟩
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun A B C ↦ Quotient.sound
    ⟨lb_tensorL ((tensorL ((tensorR (ax A) (tensorR (ax B) (ax C))).castCtx (by ac_rfl))).castCtx
      (add_comm _ _)), lb_tensorL (tensorL (tensorR (tensorR (ax A) (ax B)) (ax C)))⟩
  one_mul x := Quotient.inductionOn x fun A ↦ Quotient.sound
    ⟨lb_tensorL ((oneL ((ax A).castCtx (zero_add _).symm)).castCtx (by ac_rfl)),
      (tensorR oneR (ax A)).castCtx (zero_add _)⟩
  mul_one x := Quotient.inductionOn x fun A ↦ Quotient.sound
    ⟨lb_tensorL ((oneL ((ax A).castCtx (zero_add _).symm)).castCtx (by ac_rfl)),
      (tensorR (ax A) oneR).castCtx (add_zero _)⟩
  mul_comm x y := Quotient.inductionOn₂ x y fun A B ↦ Quotient.sound
    ⟨lb_tensorL ((tensorR (ax B) (ax A)).castCtx (add_comm {B} {A})),
      lb_tensorL ((tensorR (ax A) (ax B)).castCtx (add_comm {A} {B}))⟩
  mul_le_iff_le_himp {x y z} := Quotient.inductionOn₃ x y z fun A B C ↦
    ⟨fun h ↦ lolliR
        ((cut rfl (tensorR (ax A) (ax B)) (h.castCtx (zero_add _).symm)).castCtx (by ac_rfl)),
     fun h ↦ lb_tensorL ((cut rfl (h.castCtx (zero_add _).symm) ((lolliL (ax A)
       ((ax C).castCtx (zero_add _).symm)).castCtx (by rw [add_zero]))).castCtx
         (add_comm {B} {A}))⟩
private def lbModel (bW bC : Bool) (α : Type u) :
    CommutativeResiduatedLatticeModel α (LB bW bC α) := ⟨⟦.zero⟧, fun a ↦ ⟦.atom a⟧⟩
private theorem lbModel_eval (bW bC : Bool) {α : Type u} (A : FLFormula α) :
    (lbModel bW bC α).eval A = (⟦A⟧ : LB bW bC α) := by induction A <;> simp [*] <;> rfl
private theorem lb_complete (bW bC : Bool) {α : Type u} {Γ : Multiset (FLFormula α)}
    {A : FLFormula α} (h : (lbModel bW bC α).ctxEval Γ ≤ (lbModel bW bC α).eval A) :
    SeqDerivable bW bC true Γ A := by
  have hCtx : ∀ X : FLFormula α, (lbModel bW bC α).ctxEval Γ = ⟦X⟧ →
      SeqDerivable bW bC true Γ X := by
    clear h; induction Γ using Multiset.induction with
    | empty => intro X hX; rw [ResiduatedValuation.ctxEval_zero] at hX
               exact cut rfl oneR ((Quotient.exact hX).1.castCtx (zero_add _).symm)
    | @cons B Δ ih =>
        intro X hX; rw [ResiduatedValuation.ctxEval_cons, lbModel_eval] at hX
        obtain ⟨Y, hY⟩ := Quotient.exists_rep ((lbModel bW bC α).ctxEval Δ); rw [← hY] at hX
        exact (cut rfl ((tensorR (ax B) (ih Y hY.symm)).castCtx (Multiset.singleton_add B Δ))
          ((Quotient.exact hX).1.castCtx (zero_add _).symm)).castCtx (add_zero _)
  obtain ⟨X, hX⟩ := Quotient.exists_rep ((lbModel bW bC α).ctxEval Γ); rw [← hX, lbModel_eval] at h
  exact (cut rfl (hCtx X hX.symm) (h.castCtx (zero_add {X}).symm)).castCtx (add_zero Γ)
/-- Algebraic soundness and Lindenbaum--Tarski completeness for $\mathrm{FL}_e$. -/
theorem fle_sound_and_complete_residuatedLattice {α : Type u} {Γ : Multiset (FLFormula α)}
    {A : FLFormula α} :
    FLeDerivable Γ A ↔ ∀ (L : Type u) [CommResiduatedLattice L] [BoundedOrder L]
      (M : CommutativeResiduatedLatticeModel α L), M.ctxEval Γ ≤ M.eval A :=
  ⟨fun h _ _ _ M ↦ seqDerivable_sound h M (fun b ↦ Bool.noConfusion b) (fun b ↦ Bool.noConfusion b),
   fun h ↦ lb_complete false false (h (LB false false α) (lbModel false false α))⟩
private theorem flew_one_eq_top (bC : Bool) (α : Type u) :
    (⟦FLFormula.one⟧ : LB true bC α) = ⟦.top⟧ :=
  Quotient.sound ⟨topR {FLFormula.one}, (weakL (A := .top) rfl oneR).castCtx (zero_add _)⟩
/-- Algebraic soundness and completeness for $\mathrm{FL}_{ew}$ over integral models. -/
theorem flew_sound_and_complete_integral {α : Type u} {Γ : Multiset (FLFormula α)}
    {A : FLFormula α} :
    FLewDerivable Γ A ↔ ∀ (L : Type u) [CommResiduatedLattice L] [BoundedOrder L]
      (M : CommutativeResiduatedLatticeModel α L),
      ResiduatedValuation.IsIntegral L → M.ctxEval Γ ≤ M.eval A :=
  ⟨fun h _ _ _ M hInt ↦ seqDerivable_sound h M (fun _ ↦ hInt) (fun b ↦ Bool.noConfusion b),
   fun h ↦ lb_complete true false
     (h (LB true false α) (lbModel true false α) (flew_one_eq_top false α))⟩
/-- Algebraic soundness and completeness for $\mathrm{FL}_{ew}$ over
`BoundedCommResiduatedLattice`. -/
theorem flew_sound_and_complete_boundedCommResiduatedLattice {α : Type u}
    {Γ : Multiset (FLFormula α)} {A : FLFormula α} :
    FLewDerivable Γ A ↔ ∀ (L : Type u) [BoundedCommResiduatedLattice L] (zeroElem : L) (v : α → L),
      (ResiduatedValuation.ofBoundedCommResiduatedLattice L zeroElem v).ctxEval Γ ≤
      (ResiduatedValuation.ofBoundedCommResiduatedLattice L zeroElem v).eval A := by
  refine ⟨fun h _ _ z v ↦ seqDerivable_sound h _ (fun _ ↦ BoundedCommResiduatedLattice.one_eq_top)
      (fun b ↦ Bool.noConfusion b), fun h ↦ lb_complete true false ?_⟩
  let _instB : BoundedCommResiduatedLattice (LB true false α) :=
    { one_eq_top := flew_one_eq_top false α }
  exact h (LB true false α) ⟦.zero⟧ fun a ↦ ⟦.atom a⟧
private theorem lj_with_eq_tensor {α : Type u} (A B : FLFormula α) :
    (⟦A.«with» B⟧ : LB true true α) = ⟦A.tensor B⟧ :=
  Quotient.sound ⟨(contrL rfl ((tensorR (lb_unary withL₁ (ax A))
      (lb_unary withL₂ (ax B))).castCtx (by ac_rfl))).castCtx (zero_add _),
    withR (lb_tensorL (weakL (A := B) rfl (ax A)))
      (lb_tensorL ((weakL (A := A) rfl (ax B)).castCtx (add_comm {B} {A})))⟩
@[reducible] private def ljLBHeyting (α : Type u) : HeytingAlgebra (LB true true α) where
  compl x := x ⇨ ⊥; himp_bot _ := rfl
  le_himp_iff a b c := by
    have hmul : a * b = a ⊓ b := Quotient.inductionOn₂ a b fun A B ↦ (lj_with_eq_tensor A B).symm
    rw [← hmul, mul_comm a b, CommResiduatedLattice.mul_le_iff_le_himp]
/-- Algebraic soundness and completeness for $\mathrm{LJ}$ over `HeytingAlgebra`. -/
theorem lj_sound_and_complete_heyting {α : Type u} {Γ : Multiset (FLFormula α)} {A : FLFormula α} :
    LJDerivable Γ A ↔ ∀ (H : Type u) [HeytingAlgebra H] (zeroElem : H) (v : α → H),
      (ResiduatedValuation.ofHeytingAlgebra H zeroElem v).ctxEval Γ ≤
      (ResiduatedValuation.ofHeytingAlgebra H zeroElem v).eval A := by
  refine ⟨fun h H _ z v ↦ by
      let _ := PaperLib.HeytingAlgebra.toBoundedCommResiduatedLattice H
      exact seqDerivable_sound h _ (fun _ ↦ rfl) (fun _ _ ↦ le_inf le_rfl le_rfl), fun h ↦ ?_⟩
  let instH := ljLBHeyting α
  let M := @ResiduatedValuation.ofHeytingAlgebra α (LB true true α) instH ⟦.zero⟧ fun a ↦ ⟦.atom a⟧
  have hOne : (⟦FLFormula.one⟧ : LB true true α) = ⟦.top⟧ := flew_one_eq_top true α
  have hEval : ∀ B : FLFormula α, M.eval B = ⟦B⟧ := fun B ↦ by
    induction B with
    | atom _ | zero | top | bot => rfl | one => exact hOne.symm
    | tensor X Y ihX ihY => exact (congrArg₂ (· ⊓ ·) ihX ihY).trans (lj_with_eq_tensor X Y)
    | lolli _ _ ihX ihY => exact congrArg₂ (· ⇨ ·) ihX ihY
    | «with» _ _ ihX ihY => exact congrArg₂ (· ⊓ ·) ihX ihY
    | plus _ _ ihX ihY => exact congrArg₂ (· ⊔ ·) ihX ihY
  have hCtx : ∀ X : FLFormula α, M.ctxEval Γ = ⟦X⟧ → LJDerivable Γ X := by
    clear h; induction Γ using Multiset.induction with
    | empty => intro X hX; rw [ResiduatedValuation.ctxEval_zero] at hX
               exact cut rfl oneR ((Quotient.exact (hOne.trans hX)).1.castCtx (zero_add _).symm)
    | @cons B Δ ih =>
        intro X hX; obtain ⟨Y, hY⟩ := Quotient.exists_rep (M.ctxEval Δ)
        have hcons : M.ctxEval (B ::ₘ Δ) = M.eval B ⊓ M.ctxEval Δ :=
          ResiduatedValuation.ctxEval_cons M B Δ
        rw [hEval B, ← hY] at hcons
        exact (cut rfl ((tensorR (ax B) (ih Y hY.symm)).castCtx (Multiset.singleton_add B Δ))
          ((Quotient.exact ((lj_with_eq_tensor B Y).symm.trans (hcons.symm.trans hX))).1.castCtx
            (zero_add _).symm)).castCtx (add_zero _)
  obtain ⟨X, hX⟩ := Quotient.exists_rep (M.ctxEval Γ)
  have hIne := h (LB true true α) ⟦.zero⟧ fun a ↦ ⟦.atom a⟧; rw [← hX, hEval A] at hIne
  exact (cut rfl (hCtx X hX.symm) (hIne.castCtx (zero_add {X}).symm)).castCtx (add_zero Γ)
end Lindenbaum
end AlgebraicSemantics
/-! ### Section 6: Intuitionistic Phase-Space Semantics and Okada Completeness -/
section PhaseSemantics
open Pointwise
/-- Lattice of closed sets of an intuitionistic phase space. -/
@[reducible, expose] def PhaseClosedSet {M : Type v} [CommMonoid M]
    (P : LinearLogic.IntuitionisticPhaseSpace M) : Type v := P.closedSets
section PhaseInstances
variable {M : Type v} [CommMonoid M] (P : LinearLogic.IntuitionisticPhaseSpace M)
/-- Lattice structure on closed sets of an intuitionistic phase space. -/
scoped instance instPhaseClosedSetLattice : Lattice (PhaseClosedSet P) where
  le X Y := X.1 ⊆ Y.1; lt X Y := X.1 ⊂ Y.1; le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2; lt_iff_le_not_ge _ _ := ssubset_iff_subset_not_subset
  le_antisymm _ _ h1 h2 := Subtype.ext (Set.Subset.antisymm h1 h2)
  sup X Y := ⟨P.closure (X.1 ∪ Y.1), P.closure_mem _⟩
  le_sup_left _ _ := Set.subset_union_left.trans (P.subset_closure _)
  le_sup_right _ _ := Set.subset_union_right.trans (P.subset_closure _)
  sup_le _ _ Z hXZ hYZ := P.closure_minimal (Set.union_subset hXZ hYZ) Z.2
  inf X Y := ⟨X.1 ∩ Y.1, P.inter_mem X.2 Y.2⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hZX hZY := Set.subset_inter hZX hZY
/-- Bounded order on closed sets of an intuitionistic phase space. -/
scoped instance instPhaseClosedSetBoundedOrder : BoundedOrder (PhaseClosedSet P) where
  top := ⟨Set.univ, P.univ_mem⟩; le_top _ := Set.subset_univ _
  bot := ⟨P.closure ∅, P.closure_mem ∅⟩; bot_le X := P.closure_minimal (Set.empty_subset _) X.2
/-- Commutative residuated lattice structure on closed sets of an intuitionistic phase space. -/
scoped instance instPhaseClosedSetCommResiduated : CommResiduatedLattice (PhaseClosedSet P) where
  one := ⟨P.closure {1}, P.closure_mem {1}⟩; mul X Y := ⟨P.closure (X.1 * Y.1), P.closure_mem _⟩
  himp X Y := ⟨LinearLogic.setLolli X.1 Y.1, P.setLolli_mem X.1 Y.2⟩
  mul_assoc X Y Z := Subtype.ext (by
    change P.closure (P.closure (X.1 * Y.1) * Z.1) = P.closure (X.1 * P.closure (Y.1 * Z.1))
    rw [← P.closure_eq_self_of_mem Z.2, P.closure_mul_closure_eq, P.closure_eq_self_of_mem Z.2,
      mul_assoc, ← P.closure_eq_self_of_mem X.2, P.closure_mul_closure_eq,
      P.closure_eq_self_of_mem X.2])
  one_mul X := Subtype.ext (by
    change P.closure (P.closure {1} * X.1) = X.1; rw [← P.closure_eq_self_of_mem X.2,
      P.closure_mul_closure_eq, Set.singleton_one, one_mul, P.closure_eq_self_of_mem X.2])
  mul_one X := Subtype.ext (by
    change P.closure (X.1 * P.closure {1}) = X.1; rw [← P.closure_eq_self_of_mem X.2,
      P.closure_mul_closure_eq, Set.singleton_one, mul_one, P.closure_eq_self_of_mem X.2])
  mul_comm X Y :=
    Subtype.ext (show P.closure (X.1 * Y.1) = P.closure (Y.1 * X.1) by rw [mul_comm X.1 Y.1])
  mul_le_iff_le_himp {X Y Z} := by
    change P.closure (X.1 * Y.1) ⊆ Z.1 ↔ Y.1 ⊆ LinearLogic.setLolli X.1 Z.1
    rw [P.closure_subset_iff_of_mem Z.2, LinearLogic.mul_subset_iff_subset_setLolli]
end PhaseInstances
/-- Construct an algebraic model of $\mathrm{FL}_e$ from an intuitionistic phase space `P`. -/
@[reducible, expose] def ResiduatedValuation.ofPhaseSpace {α : Type u} {M : Type v} [CommMonoid M]
    (P : LinearLogic.IntuitionisticPhaseSpace M) (zeroElem : PhaseClosedSet P)
    (v : α → PhaseClosedSet P) : CommutativeResiduatedLatticeModel α (PhaseClosedSet P) :=
  ⟨zeroElem, v⟩
section Okada
open LinearLogic SeqDerivable Multiplicative
private def okadaGen {α : Type u} (p : Multiset (FLFormula α) × FLFormula α) :
    Set (Multiplicative (Multiset (FLFormula α))) := {x | FLeDerivable (x.toAdd + p.1) p.2}
private theorem okadaGen_hgen {α : Type u} (x : Multiplicative (Multiset (FLFormula α)))
    (p : Multiset (FLFormula α) × FLFormula α) : ∃ S : Set (Multiset (FLFormula α) × FLFormula α),
      setLolli {x} (okadaGen p) = ⋂ j ∈ S, okadaGen j := by
  refine ⟨{(x.toAdd + p.1, p.2)}, ?_⟩; ext y
  simp only [mem_setLolli, Set.mem_singleton_iff, forall_eq, Set.mem_iInter, okadaGen,
    Set.mem_ofPred_eq]
  exact ⟨fun hy ↦ hy.castCtx (by simp; ac_rfl), fun hy ↦ hy.castCtx (by simp; ac_rfl)⟩
private noncomputable def okadaPhaseSpace (α : Type u) :
    IntuitionisticPhaseSpace (Multiplicative (Multiset (FLFormula α))) :=
  IntuitionisticPhaseSpace.ofGenerator okadaGen okadaGen_hgen
private noncomputable def okadaEval {α : Type u} : FLFormula α → PhaseClosedSet (okadaPhaseSpace α)
  | .atom a =>
      ⟨okadaGen (0, .atom a), IntuitionisticPhaseSpace.mem_closedSets_ofGenerator_base _ _ _⟩
  | .one => 1 | .top => ⊤ | .bot => ⊥ | .tensor A B => okadaEval A * okadaEval B
  | .zero => ⟨okadaGen (0, .zero), IntuitionisticPhaseSpace.mem_closedSets_ofGenerator_base _ _ _⟩
  | .lolli A B => okadaEval A ⇨ okadaEval B | .«with» A B => okadaEval A ⊓ okadaEval B
  | .plus A B => okadaEval A ⊔ okadaEval B
private theorem okada_mem_closed {α : Type u} {X : Set (Multiplicative (Multiset (FLFormula α)))}
    (hX : X ∈ (okadaPhaseSpace α).closedSets) {x : Multiplicative (Multiset (FLFormula α))}
    (hx : ∀ p, X ⊆ okadaGen p → x ∈ okadaGen p) : x ∈ X := by
  obtain ⟨S, rfl⟩ := (@IntuitionisticPhaseSpace.mem_closedSets_ofGenerator_iff _ _ _
    (okadaGen (α := α)) okadaGen_hgen).mp hX
  exact Set.mem_iInter₂.mpr fun p hp ↦ hx p (Set.iInter₂_subset p hp)
private theorem okada_fundamental {α : Type u} (A : FLFormula α) :
    ofAdd ({A} : Multiset (FLFormula α)) ∈ (okadaEval A).1 ∧ (okadaEval A).1 ⊆ okadaGen (0, A) := by
  have hBase := IntuitionisticPhaseSpace.mem_closedSets_ofGenerator_base
    (okadaGen (α := α)) okadaGen_hgen
  let P := okadaPhaseSpace α
  have memOf : ∀ {X : PhaseClosedSet P} {B : FLFormula α},
      (∀ p, X.1 ⊆ okadaGen p → FLeDerivable (p.1 + {B}) p.2) →
      ofAdd ({B} : Multiset (FLFormula α)) ∈ X.1 := fun {X _} h ↦
    okada_mem_closed X.2 fun p hp ↦ (h p hp).castCtx (by rw [toAdd_ofAdd, add_comm])
  induction A with
  | atom a => exact ⟨(ax (.atom a)).castCtx (add_zero _).symm, Set.Subset.rfl⟩
  | zero => exact ⟨(ax (.zero : FLFormula α)).castCtx (add_zero _).symm, Set.Subset.rfl⟩
  | one => exact ⟨memOf fun _ hp ↦ oneL ((hp (P.subset_closure {1}
      (Set.mem_singleton 1))).castCtx (zero_add _)),
      P.closure_minimal (by rintro _ rfl; exact oneR.castCtx (add_zero _).symm) (hBase _)⟩
  | top => exact ⟨Set.mem_univ _, fun x _ ↦ topR (x.toAdd + 0)⟩
  | bot => exact ⟨memOf fun p _ ↦ botL p.1 p.2, P.closure_minimal (Set.empty_subset _) (hBase _)⟩
  | tensor A B ihA ihB =>
      rcases ihA, ihB with ⟨⟨haA, hbA⟩, ⟨haB, hbB⟩⟩
      refine ⟨memOf fun p hp ↦ tensorL (Γ := p.1) (A := A) (B := B) ((hp (P.subset_closure _
        (Set.mul_mem_mul haA haB))).castCtx (by rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]; ac_rfl)),
        P.closure_minimal (by
          rintro _ ⟨x, hx, y, hy, rfl⟩
          exact (tensorR ((hbA hx).castCtx (add_zero _))
            ((hbB hy).castCtx (add_zero _))).castCtx (by simp only [toAdd_mul, add_zero]))
          (hBase _)⟩
  | lolli A B ihA ihB =>
      rcases ihA, ihB with ⟨⟨haA, hbA⟩, ⟨haB, hbB⟩⟩
      refine ⟨?_, fun x hx ↦ (lolliR ((hbB ((mem_setLolli.mp hx) _ haA)).castCtx
        (by simp; ac_rfl))).castCtx (add_zero _).symm⟩
      change ofAdd {A.lolli B} ∈ setLolli (okadaEval A).1 (okadaEval B).1
      rw [mem_setLolli]; intro x hx; refine okada_mem_closed (okadaEval B).2 fun p hp ↦ ?_
      exact (lolliL ((hbA hx).castCtx (add_zero _))
        ((hp haB).castCtx (add_comm _ _))).castCtx (by simp; ac_rfl)
  | «with» A B ihA ihB =>
      rcases ihA, ihB with ⟨⟨haA, hbA⟩, ⟨haB, hbB⟩⟩
      exact ⟨⟨memOf fun _ hp ↦ withL₁ (B := B) ((hp haA).castCtx (add_comm _ _)),
        memOf fun _ hp ↦ withL₂ (A := A) ((hp haB).castCtx (add_comm _ _))⟩,
        fun _ ⟨hxA, hxB⟩ ↦ withR (hbA hxA) (hbB hxB)⟩
  | plus A B ihA ihB =>
      rcases ihA, ihB with ⟨⟨haA, hbA⟩, ⟨haB, hbB⟩⟩
      exact ⟨memOf fun _ hp ↦ plusL
          ((hp (P.subset_closure _ (Set.mem_union_left _ haA))).castCtx (add_comm _ _))
          ((hp (P.subset_closure _ (Set.mem_union_right _ haB))).castCtx (add_comm _ _)),
        P.closure_minimal (Set.union_subset (fun _ hx ↦ plusR₁ (hbA hx))
          (fun _ hx ↦ plusR₂ (hbB hx))) (hBase _)⟩
/-- Okada phase-space soundness and completeness for $\mathrm{FL}_e$. -/
theorem fle_sound_and_complete_phaseSpace {α : Type u} {Γ : Multiset (FLFormula α)}
    {A : FLFormula α} :
    FLeDerivable Γ A ↔
      ∀ (P : IntuitionisticPhaseSpace (Multiplicative (Multiset (FLFormula α))))
        (zeroElem : PhaseClosedSet P) (v : α → PhaseClosedSet P),
        (ResiduatedValuation.ofPhaseSpace P zeroElem v).ctxEval Γ ≤
          (ResiduatedValuation.ofPhaseSpace P zeroElem v).eval A := by
  refine ⟨fun h _ _ _ ↦ seqDerivable_sound h _ (fun b ↦ Bool.noConfusion b)
    (fun b ↦ Bool.noConfusion b), fun h ↦ ?_⟩
  let P := okadaPhaseSpace α; have hBase := IntuitionisticPhaseSpace.mem_closedSets_ofGenerator_base
    (okadaGen (α := α)) okadaGen_hgen
  let M := ResiduatedValuation.ofPhaseSpace P ⟨okadaGen (0, .zero), hBase _⟩
    fun a ↦ ⟨okadaGen (0, .atom a), hBase _⟩
  have hEv : ∀ B : FLFormula α, M.eval B = okadaEval B :=
    fun B ↦ by induction B <;> simp [*] <;> rfl
  have hCtx : ofAdd Γ ∈ (M.ctxEval Γ).1 := by
    clear h; induction Γ using Multiset.induction with
    | empty => rw [ResiduatedValuation.ctxEval_zero]; exact P.subset_closure {1} (by simp)
    | @cons B Δ ih =>
        rw [ResiduatedValuation.ctxEval_cons, hEv B, ← Multiset.singleton_add, ofAdd_add]
        exact P.subset_closure _ (Set.mul_mem_mul (okada_fundamental B).1 ih)
  have hIne := h P ⟨okadaGen (0, .zero), hBase _⟩ (fun a ↦ ⟨okadaGen (0, .atom a), hBase _⟩) hCtx
  rw [hEv A] at hIne; exact ((okada_fundamental A).2 hIne).castCtx (add_zero Γ)
end Okada
end PhaseSemantics
/-! ### Section 7: Concrete Positive and Negative Separation Witnesses -/
section SeparationWitnesses
/-- Commutativity `{A \otimes B} ⊢ B \otimes A` in cut-free $\mathrm{FL}_e$. -/
theorem tensor_comm_derivable {α : Type u} (A B : FLFormula α) :
    FLeCutFreeDerivable {A.tensor B} (B.tensor A) :=
  ⟨(FLDeriv.tensorL ((FLDeriv.tensorR (.ax B) (.ax A)).castCtx (by ac_rfl))).castCtx (zero_add _)⟩
/-- Contraction principle `0 ⊢ A \multimap (A \otimes A)` holds in cut-free $\mathrm{LJ}$. -/
theorem contraction_derivable_lj {α : Type u} (A : FLFormula α) :
    LJCutFreeDerivable 0 (A.lolli (A.tensor A)) :=
  ⟨FLDeriv.lolliR ((FLDeriv.contrL rfl ((FLDeriv.tensorR (.ax A) (.ax A)).castCtx
    (by ac_rfl))).castCtx (zero_add _))⟩
/-- Failure of contraction in $\mathrm{FL}_{ew}$, witnessed by `DrasticFour`. -/
theorem contraction_not_derivable_flew {α : Type u} (a : α) :
    ¬ FLewDerivable 0 ((FLFormula.atom a).lolli ((FLFormula.atom a).tensor (.atom a))) := by
  intro h
  have hIne := seqDerivable_sound h
    (ResiduatedValuation.ofBoundedCommResiduatedLattice DrasticFour ⟨0⟩ (fun _ ↦ ⟨1⟩))
    (fun _ ↦ BoundedCommResiduatedLattice.one_eq_top) (fun b ↦ Bool.noConfusion b)
  simp only [ResiduatedValuation.ctxEval_zero, ResiduatedValuation.eval_lolli,
    ResiduatedValuation.eval_tensor, ResiduatedValuation.eval_atom] at hIne
  have h1 : (⟨1⟩ : DrasticFour) ≤ ⟨1⟩ * ⟨1⟩ := by
    simpa [one_mul] using CommResiduatedLattice.mul_le_iff_le_himp.mpr hIne
  have hmul : (⟨1⟩ : DrasticFour) * ⟨1⟩ = ⟨0⟩ := by ext; simp [DrasticFour.val_mul]
  rw [hmul] at h1; exact absurd (show (1 : Fin 4) ≤ 0 from h1) (by decide)
/-- Failure of contraction in $\mathrm{FL}_e$. -/
theorem contraction_not_derivable_fle {α : Type u} (a : α) :
    ¬ FLeDerivable 0 ((FLFormula.atom a).lolli ((FLFormula.atom a).tensor (.atom a))) :=
  fun ⟨d⟩ ↦ contraction_not_derivable_flew a ⟨d.monoFlags (fun h ↦ Bool.noConfusion h) id id⟩
/-- Three-element non-integral bounded commutative residuated lattice (`zero < one < top`). -/
inductive ThreePointNonIntegral : Type | zero | one | top : ThreePointNonIntegral
  deriving DecidableEq
namespace ThreePointNonIntegral
/-- Natural-number rank encoding the chain `zero < one < top`. -/
@[expose] def toNat : ThreePointNonIntegral → ℕ | .zero => 0 | .one => 1 | .top => 2
instance instLE : LE ThreePointNonIntegral := ⟨fun x y ↦ x.toNat ≤ y.toNat⟩
instance instDecidableLE :
    DecidableRel (· ≤ · : ThreePointNonIntegral → ThreePointNonIntegral → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.toNat ≤ y.toNat))
/-- Lattice join on `ThreePointNonIntegral`. -/
@[expose] def supOp : ThreePointNonIntegral → ThreePointNonIntegral → ThreePointNonIntegral
  | .zero, y => y | x, .zero => x | .top, _ | _, .top => .top | .one, .one => .one
/-- Lattice meet on `ThreePointNonIntegral`. -/
@[expose] def infOp : ThreePointNonIntegral → ThreePointNonIntegral → ThreePointNonIntegral
  | .zero, _ | _, .zero => .zero | .top, y => y | x, .top => x | .one, .one => .one
/-- Monoid multiplication on `ThreePointNonIntegral`. -/
@[expose] def mulOp : ThreePointNonIntegral → ThreePointNonIntegral → ThreePointNonIntegral
  | .zero, _ | _, .zero => .zero | .one, y => y | x, .one => x | .top, .top => .top
/-- Residuated implication on `ThreePointNonIntegral`. -/
@[expose] def himpOp : ThreePointNonIntegral → ThreePointNonIntegral → ThreePointNonIntegral
  | .zero, _ => .top | .one, y => y | .top, .top => .top | .top, _ => .zero
instance instLattice : Lattice ThreePointNonIntegral where
  le := (· ≤ ·); sup := supOp; inf := infOp; le_refl x := (by cases x <;> decide)
  le_antisymm x y := (by cases x <;> cases y <;> decide)
  le_trans x y z := (by cases x <;> cases y <;> cases z <;> decide)
  le_sup_left := (by rintro ⟨⟩ ⟨⟩ <;> decide); le_sup_right := (by rintro ⟨⟩ ⟨⟩ <;> decide)
  sup_le := (by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> decide); le_inf := (by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> decide)
  inf_le_left := (by rintro ⟨⟩ ⟨⟩ <;> decide); inf_le_right := (by rintro ⟨⟩ ⟨⟩ <;> decide)
instance instBoundedOrder : BoundedOrder ThreePointNonIntegral where
  top := .top; bot := .zero; le_top := (by rintro ⟨⟩ <;> decide)
  bot_le := (by rintro ⟨⟩ <;> decide)
instance instCommResiduatedLattice : CommResiduatedLattice ThreePointNonIntegral where
  one := .one; mul := mulOp; himp := himpOp; one_mul := (by rintro ⟨⟩ <;> decide)
  mul_one := (by rintro ⟨⟩ <;> decide); mul_comm := (by rintro ⟨⟩ ⟨⟩ <;> decide)
  mul_assoc := (by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> decide)
  mul_le_iff_le_himp {x y z} := (by cases x <;> cases y <;> cases z <;> decide)
end ThreePointNonIntegral
/-- Weakening principle `0 ⊢ A \multimap (B \multimap A)` holds in cut-free $\mathrm{FL}_{ew}$. -/
theorem weakening_derivable_flew {α : Type u} (A B : FLFormula α) :
    FLewCutFreeDerivable 0 (A.lolli (B.lolli A)) :=
  ⟨FLDeriv.lolliR (FLDeriv.lolliR ((FLDeriv.weakL (A := B) rfl (.ax A)).castCtx (by ac_rfl)))⟩
/-- Failure of left weakening in $\mathrm{FL}_e$, witnessed by `ThreePointNonIntegral`. -/
theorem weakening_not_derivable_fle {α : Type u} (a : α) :
    ¬ FLeDerivable 0 ((FLFormula.atom a).lolli .one) := by
  intro h
  have hIne := seqDerivable_sound h (M := ({ zeroElem := .zero, val := fun _ ↦ .top } :
      CommutativeResiduatedLatticeModel α ThreePointNonIntegral))
    (fun b ↦ Bool.noConfusion b) (fun b ↦ Bool.noConfusion b)
  exact absurd (show (.one : ThreePointNonIntegral) ≤ .himpOp .top .one from hIne) (by decide)
end SeparationWitnesses
end Logic.SubstructuralSequent
