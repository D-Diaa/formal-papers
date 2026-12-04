module

public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import PaperLib.ModelTheory.Semantics.Preservation

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum

/-!
# Positive Existential Fragments and One-Sided Simulation Games

This module develops atomic preservation and finite-rank one-sided Ehrenfeucht–Fraïssé simulation
games across arbitrary universes over first-order languages without positive-arity function symbols
(relational signatures with arbitrary constant symbols):

1. **Variable-or-constant terms and atomic relations**: `varOrConstTerm`, `evalVarOrConst`,
   `exists_eq_varOrConstTerm`, `AtomicPreserves`, and `AtomicEquiv`, together with order and
   equivalence laws.
2. **Positive existential fragments and one-sided simulation games**:
   `BoundedFormula.IsEqFreePositiveExistential`, `PosExistentialLe`, `PosExistentialEquiv`,
   `EqFreePosExistentialLe`, `EqFreePosExistentialEquiv`, and `OneSidedEFSim`, with soundness for
   arbitrary structures and finite-signature completeness for arbitrary (finite or infinite)
   structures via finite Hintikka-style positive existential characteristic conjunctions.
3. **Concrete non-vacuity and separation witnesses**: two `Bool`-carried structures over the
   two-constant language `twoConstLanguage` separating `EqFreePosExistentialEquiv` from
   `PosExistentialEquiv`.

## Axiom dependencies

Uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure

private noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

private theorem propBool_eq_true (P : Prop) : propBool P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

/-! ### 1. Variable-or-Constant Terms and Atomic Relations -/

section AtomicTerms

universe u v w w' w''

section TermEval

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Interpret `Fin n ⊕ L.Constants` as an `L`-term with bound variables in `Fin n`. -/
def varOrConstTerm {n : ℕ} : Fin n ⊕ L.Constants → L.Term (Empty ⊕ Fin n)
  | .inl i => Term.var (.inr i)
  | .inr c => Term.func c Fin.elim0

/-- Unfolding of `varOrConstTerm` on a bound variable. -/
@[simp, grind =] theorem varOrConstTerm_inl {n : ℕ} (i : Fin n) :
    (varOrConstTerm (L := L) (.inl i) : L.Term (Empty ⊕ Fin n)) = Term.var (.inr i) := rfl

/-- Unfolding of `varOrConstTerm` on a constant symbol. -/
@[simp, grind =] theorem varOrConstTerm_inr {n : ℕ} (c : L.Constants) :
    (varOrConstTerm (L := L) (.inr c) : L.Term (Empty ⊕ Fin n)) = Term.func c Fin.elim0 := rfl

/-- Evaluate a variable-or-constant index in `Fin n ⊕ L.Constants` at `a : Fin n → M`. -/
def evalVarOrConst {n : ℕ} (a : Fin n → M) : Fin n ⊕ L.Constants → M
  | .inl i => a i
  | .inr c => Structure.funMap (L := L) c Fin.elim0

/-- Unfolding of `evalVarOrConst` on a bound variable. -/
@[simp, grind =] theorem evalVarOrConst_inl {n : ℕ} (a : Fin n → M) (i : Fin n) :
    evalVarOrConst (L := L) a (.inl i) = a i := rfl

/-- Unfolding of `evalVarOrConst` on a constant symbol. -/
@[simp, grind =] theorem evalVarOrConst_inr {n : ℕ} (a : Fin n → M) (c : L.Constants) :
    evalVarOrConst (L := L) a (.inr c) = Structure.funMap (L := L) c Fin.elim0 := rfl

/-- Realizing `varOrConstTerm x` at `(Empty.elim, a)` equals `evalVarOrConst a x`. -/
@[simp, grind =] theorem realize_varOrConstTerm {n : ℕ} (a : Fin n → M)
    (x : Fin n ⊕ L.Constants) :
    (varOrConstTerm (L := L) x).realize (Sum.elim Empty.elim a) =
      evalVarOrConst (L := L) a x := by
  cases x with
  | inl _ => rfl
  | inr _ =>
    simp only [varOrConstTerm_inr, evalVarOrConst_inr, Term.realize_func]
    congr 1
    exact Subsingleton.elim _ _

/-- Without positive-arity function symbols, every term over `Empty ⊕ Fin n` is a variable or
constant term. -/
theorem exists_eq_varOrConstTerm (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1))) {n : ℕ}
    (t : L.Term (Empty ⊕ Fin n)) : ∃ x : Fin n ⊕ L.Constants, t = varOrConstTerm x := by
  cases t with
  | var v => cases v with | inl e => exact e.elim | inr i => exact ⟨.inl i, rfl⟩
  | @func l f _ => cases l with
    | zero =>
      refine ⟨.inr f, ?_⟩
      simp only [varOrConstTerm_inr]
      congr 1
      exact Subsingleton.elim _ _
    | succ m => exact (hfun m).elim f

end TermEval

/-- One-sided atomic preservation on `Fin n ⊕ L.Constants`, optionally including equality. -/
def AtomicPreserves (L : Language.{u, v}) (withEq : Bool) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  (∀ {l : ℕ} (R : L.Relations l) (g : Fin l → Fin n ⊕ L.Constants),
    Structure.RelMap R (evalVarOrConst (L := L) a ∘ g) →
      Structure.RelMap R (evalVarOrConst (L := L) b ∘ g)) ∧
  (withEq = true → ∀ x y : Fin n ⊕ L.Constants,
    evalVarOrConst (L := L) a x = evalVarOrConst (L := L) a y →
      evalVarOrConst (L := L) b x = evalVarOrConst (L := L) b y)

/-- Two-sided atomic equivalence on `Fin n ⊕ L.Constants` (relations and equality). -/
def AtomicEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  (∀ {l : ℕ} (R : L.Relations l) (g : Fin l → Fin n ⊕ L.Constants),
    Structure.RelMap R (evalVarOrConst (L := L) a ∘ g) ↔
      Structure.RelMap R (evalVarOrConst (L := L) b ∘ g)) ∧
  (∀ x y : Fin n ⊕ L.Constants,
    evalVarOrConst (L := L) a x = evalVarOrConst (L := L) a y ↔
      evalVarOrConst (L := L) b x = evalVarOrConst (L := L) b y)

section AtomicProps

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Unfolding characterization of `AtomicPreserves`. -/
theorem atomicPreserves_iff {withEq : Bool} {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.AtomicPreserves withEq a b ↔
      (∀ {l : ℕ} (R : L.Relations l) (g : Fin l → Fin n ⊕ L.Constants),
        Structure.RelMap R (evalVarOrConst (L := L) a ∘ g) →
          Structure.RelMap R (evalVarOrConst (L := L) b ∘ g)) ∧
      (withEq = true → ∀ x y : Fin n ⊕ L.Constants,
        evalVarOrConst (L := L) a x = evalVarOrConst (L := L) a y →
          evalVarOrConst (L := L) b x = evalVarOrConst (L := L) b y) := Iff.rfl

/-- `AtomicPreserves` is reflexive. -/
theorem AtomicPreserves.refl (withEq : Bool) {n : ℕ} (a : Fin n → M) :
    L.AtomicPreserves withEq a a := ⟨fun _ _ h ↦ h, fun _ _ _ h ↦ h⟩

/-- `AtomicPreserves` is transitive. -/
theorem AtomicPreserves.trans {withEq : Bool} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    {c : Fin n → P} (hab : L.AtomicPreserves withEq a b) (hbc : L.AtomicPreserves withEq b c) :
    L.AtomicPreserves withEq a c :=
  ⟨fun R g h ↦ hbc.1 R g (hab.1 R g h), fun hw x y h ↦ hbc.2 hw x y (hab.2 hw x y h)⟩

/-- Equality-preserving `AtomicPreserves` implies equality-free `AtomicPreserves`. -/
theorem AtomicPreserves.of_true {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.AtomicPreserves true a b) : L.AtomicPreserves false a b :=
  ⟨h.1, fun hw ↦ Bool.noConfusion hw⟩

/-- Unfolding characterization of `AtomicEquiv`. -/
theorem atomicEquiv_iff {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.AtomicEquiv a b ↔
      (∀ {l : ℕ} (R : L.Relations l) (g : Fin l → Fin n ⊕ L.Constants),
        Structure.RelMap R (evalVarOrConst (L := L) a ∘ g) ↔
          Structure.RelMap R (evalVarOrConst (L := L) b ∘ g)) ∧
      (∀ x y : Fin n ⊕ L.Constants,
        evalVarOrConst (L := L) a x = evalVarOrConst (L := L) a y ↔
          evalVarOrConst (L := L) b x = evalVarOrConst (L := L) b y) := Iff.rfl

/-- `AtomicEquiv` is reflexive. -/
theorem AtomicEquiv.refl {n : ℕ} (a : Fin n → M) : L.AtomicEquiv a a :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- `AtomicEquiv` is symmetric. -/
theorem AtomicEquiv.symm {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L.AtomicEquiv a b) :
    L.AtomicEquiv b a := ⟨fun R g ↦ (h.1 R g).symm, fun x y ↦ (h.2 x y).symm⟩

/-- `AtomicEquiv` is transitive. -/
theorem AtomicEquiv.trans {n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}
    (hab : L.AtomicEquiv a b) (hbc : L.AtomicEquiv b c) : L.AtomicEquiv a c :=
  ⟨fun R g ↦ (hab.1 R g).trans (hbc.1 R g), fun x y ↦ (hab.2 x y).trans (hbc.2 x y)⟩

/-- `AtomicEquiv` implies forward equality-preserving `AtomicPreserves`. -/
theorem AtomicEquiv.atomicPreserves {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.AtomicEquiv a b) : L.AtomicPreserves true a b :=
  ⟨fun R g hr ↦ (h.1 R g).mp hr, fun _ x y heq ↦ (h.2 x y).mp heq⟩

/-- `AtomicEquiv` is equivalent to two-sided `AtomicPreserves` with equality. -/
theorem atomicEquiv_iff_atomicPreserves {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.AtomicEquiv a b ↔ L.AtomicPreserves true a b ∧ L.AtomicPreserves true b a :=
  ⟨fun h ↦ ⟨h.atomicPreserves, h.symm.atomicPreserves⟩,
    fun ⟨hab, hba⟩ ↦ ⟨fun R g ↦ ⟨hab.1 R g, hba.1 R g⟩, fun x y ↦ ⟨hab.2 rfl x y, hba.2 rfl x y⟩⟩⟩

end AtomicProps

end AtomicTerms

/-! ### 2. Positive Existential Fragments and One-Sided Simulation Games -/

section PosExistential

universe u v u' w w' w''

/-- Equality-free positive existential bounded formulas (`⊥`, `⊤`, `rel`, `⊓`, `⊔`, `ex`). -/
inductive BoundedFormula.IsEqFreePositiveExistential {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsum `⊥`. -/
  | bot {n : ℕ} : IsEqFreePositiveExistential (⊥ : L.BoundedFormula α n)
  /-- Verum `⊤`. -/
  | top {n : ℕ} : IsEqFreePositiveExistential (⊤ : L.BoundedFormula α n)
  /-- Relational atom `rel R ts`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IsEqFreePositiveExistential (BoundedFormula.rel R ts)
  /-- Conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsEqFreePositiveExistential φ) (hψ : IsEqFreePositiveExistential ψ) :
      IsEqFreePositiveExistential (φ ⊓ ψ)
  /-- Disjunction `⊔`. -/
  | sup {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsEqFreePositiveExistential φ) (hψ : IsEqFreePositiveExistential ψ) :
      IsEqFreePositiveExistential (φ ⊔ ψ)
  /-- Existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)}
      (hφ : IsEqFreePositiveExistential φ) : IsEqFreePositiveExistential φ.ex

namespace BoundedFormula

variable {L : Language.{u, v}} {α : Type u'}

/-- Falsum `⊥` is equality-free positive existential. -/
@[simp] theorem isEqFreePositiveExistential_bot {n : ℕ} :
    (⊥ : L.BoundedFormula α n).IsEqFreePositiveExistential := .bot

/-- Verum `⊤` is equality-free positive existential. -/
@[simp] theorem isEqFreePositiveExistential_top {n : ℕ} :
    (⊤ : L.BoundedFormula α n).IsEqFreePositiveExistential := .top

/-- Every equality-free positive existential formula is positive existential. -/
theorem IsEqFreePositiveExistential.isPositiveExistential {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsEqFreePositiveExistential) : φ.IsPositiveExistential := by
  induction hφ with
  | bot => exact .bot
  | top => exact .top
  | rel R ts => exact .of_isAtomic (IsAtomic.rel R ts)
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | ex _ ih => exact ih.ex

/-- Finite indexed conjunction preserves `IsEqFreePositiveExistential`. -/
theorem IsEqFreePositiveExistential.iInf {β : Type*} [Finite β] {n : ℕ}
    {f : β → L.BoundedFormula α n} (hf : ∀ b, (f b).IsEqFreePositiveExistential) :
    (BoundedFormula.iInf f).IsEqFreePositiveExistential := by
  have : Fintype β := Fintype.ofFinite β
  suffices ∀ l : List β, ((l.map f).foldr (· ⊓ ·) ⊤).IsEqFreePositiveExistential from this _
  intro l; induction l with | nil => exact .top | cons b _ ih => exact (hf b).inf ih

/-- Finite indexed disjunction preserves `IsEqFreePositiveExistential`. -/
theorem IsEqFreePositiveExistential.iSup {β : Type*} [Finite β] {n : ℕ}
    {f : β → L.BoundedFormula α n} (hf : ∀ b, (f b).IsEqFreePositiveExistential) :
    (BoundedFormula.iSup f).IsEqFreePositiveExistential := by
  have : Fintype β := Fintype.ofFinite β
  suffices ∀ l : List β, ((l.map f).foldr (· ⊔ ·) ⊥).IsEqFreePositiveExistential from this _
  intro l; induction l with | nil => exact .bot | cons b _ ih => exact (hf b).sup ih

end BoundedFormula

/-- Rank-`k` positive existential preorder on `n`-tuples (with equality allowed). -/
def PosExistentialLe (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormula Empty n, φ.IsPositiveExistential → φ.quantifierRank ≤ k →
    φ.Realize Empty.elim a → φ.Realize Empty.elim b

/-- Rank-`k` positive existential sentence equivalence between `M` and `N`. -/
def PosExistentialEquiv (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  L.PosExistentialLe k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ∧
    L.PosExistentialLe k (Fin.elim0 : Fin 0 → N) (Fin.elim0 : Fin 0 → M)

/-- Rank-`k` equality-free positive existential preorder on `n`-tuples. -/
def EqFreePosExistentialLe (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormula Empty n, φ.IsEqFreePositiveExistential → φ.quantifierRank ≤ k →
    φ.Realize Empty.elim a → φ.Realize Empty.elim b

/-- Rank-`k` equality-free positive existential sentence equivalence between `M` and `N`. -/
def EqFreePosExistentialEquiv (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  L.EqFreePosExistentialLe k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ∧
    L.EqFreePosExistentialLe k (Fin.elim0 : Fin 0 → N) (Fin.elim0 : Fin 0 → M)

/-- `k`-round one-sided Ehrenfeucht–Fraïssé simulation game (with or without equality). -/
def OneSidedEFSim (L : Language.{u, v}) (withEq : Bool) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop
  | 0, _, a, b => L.AtomicPreserves withEq a b
  | k + 1, _, a, b =>
      L.AtomicPreserves withEq a b ∧
        ∀ x : M, ∃ y : N, OneSidedEFSim L withEq k (Fin.snoc a x) (Fin.snoc b y)

section PosExistentialLemmas

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Unfolding characterization of `PosExistentialLe`. -/
@[simp, grind =] theorem posExistentialLe_iff {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.PosExistentialLe k a b ↔
      ∀ φ : L.BoundedFormula Empty n, φ.IsPositiveExistential → φ.quantifierRank ≤ k →
        φ.Realize Empty.elim a → φ.Realize Empty.elim b := Iff.rfl

/-- `PosExistentialLe` is reflexive. -/
theorem PosExistentialLe.refl (k : ℕ) {n : ℕ} (a : Fin n → M) : L.PosExistentialLe k a a :=
  fun _ _ _ h ↦ h

/-- `PosExistentialLe` is transitive. -/
theorem PosExistentialLe.trans {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}
    (hab : L.PosExistentialLe k a b) (hbc : L.PosExistentialLe k b c) :
    L.PosExistentialLe k a c := fun φ hp hr h ↦ hbc φ hp hr (hab φ hp hr h)

/-- `PosExistentialLe` is downward monotone in `k`. -/
theorem PosExistentialLe.mono {k₁ k₂ n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.PosExistentialLe k₂ a b) (hk : k₁ ≤ k₂) : L.PosExistentialLe k₁ a b :=
  fun φ hp hr ↦ h φ hp (hr.trans hk)

/-- Unfolding characterization of `PosExistentialEquiv`. -/
theorem posExistentialEquiv_iff {k : ℕ} :
    L.PosExistentialEquiv k M N ↔
      L.PosExistentialLe k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ∧
        L.PosExistentialLe k (Fin.elim0 : Fin 0 → N) (Fin.elim0 : Fin 0 → M) := Iff.rfl

/-- Unfolding characterization of `EqFreePosExistentialLe`. -/
@[simp, grind =] theorem eqFreePosExistentialLe_iff {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.EqFreePosExistentialLe k a b ↔
      ∀ φ : L.BoundedFormula Empty n, φ.IsEqFreePositiveExistential → φ.quantifierRank ≤ k →
        φ.Realize Empty.elim a → φ.Realize Empty.elim b := Iff.rfl

/-- `EqFreePosExistentialLe` is reflexive. -/
theorem EqFreePosExistentialLe.refl (k : ℕ) {n : ℕ} (a : Fin n → M) :
    L.EqFreePosExistentialLe k a a := fun _ _ _ h ↦ h

/-- `EqFreePosExistentialLe` is transitive. -/
theorem EqFreePosExistentialLe.trans {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}
    (hab : L.EqFreePosExistentialLe k a b) (hbc : L.EqFreePosExistentialLe k b c) :
    L.EqFreePosExistentialLe k a c := fun φ hp hr h ↦ hbc φ hp hr (hab φ hp hr h)

/-- `EqFreePosExistentialLe` is downward monotone in `k`. -/
theorem EqFreePosExistentialLe.mono {k₁ k₂ n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.EqFreePosExistentialLe k₂ a b) (hk : k₁ ≤ k₂) : L.EqFreePosExistentialLe k₁ a b :=
  fun φ hp hr ↦ h φ hp (hr.trans hk)

/-- `PosExistentialLe` implies `EqFreePosExistentialLe`. -/
theorem PosExistentialLe.eqFreePosExistentialLe {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.PosExistentialLe k a b) : L.EqFreePosExistentialLe k a b :=
  fun φ hp hr ↦ h φ hp.isPositiveExistential hr

/-- Unfolding characterization of `EqFreePosExistentialEquiv`. -/
theorem eqFreePosExistentialEquiv_iff {k : ℕ} :
    L.EqFreePosExistentialEquiv k M N ↔
      L.EqFreePosExistentialLe k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ∧
        L.EqFreePosExistentialLe k (Fin.elim0 : Fin 0 → N) (Fin.elim0 : Fin 0 → M) := Iff.rfl

/-- `PosExistentialEquiv` implies `EqFreePosExistentialEquiv`. -/
theorem PosExistentialEquiv.eqFreePosExistentialEquiv {k : ℕ} (h : L.PosExistentialEquiv k M N) :
    L.EqFreePosExistentialEquiv k M N :=
  ⟨h.1.eqFreePosExistentialLe, h.2.eqFreePosExistentialLe⟩

/-- Base case (`k = 0`) of `OneSidedEFSim`. -/
@[simp, grind =] theorem oneSidedEFSim_zero (withEq : Bool) {n : ℕ} (a : Fin n → M)
    (b : Fin n → N) : L.OneSidedEFSim withEq 0 a b ↔ L.AtomicPreserves withEq a b := Iff.rfl

/-- Successor step (`k + 1`) of `OneSidedEFSim`. -/
@[simp, grind =] theorem oneSidedEFSim_succ (withEq : Bool) (k : ℕ) {n : ℕ} (a : Fin n → M)
    (b : Fin n → N) :
    L.OneSidedEFSim withEq (k + 1) a b ↔
      L.AtomicPreserves withEq a b ∧
        ∀ x : M, ∃ y : N, L.OneSidedEFSim withEq k (Fin.snoc a x) (Fin.snoc b y) := Iff.rfl

/-- Every `k`-round one-sided simulation implies atomic preservation. -/
theorem OneSidedEFSim.atomicPreserves {withEq : Bool} {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.OneSidedEFSim withEq k a b) : L.AtomicPreserves withEq a b := by
  cases k with | zero => exact h | succ _ => exact h.1

/-- `OneSidedEFSim` is reflexive. -/
theorem OneSidedEFSim.refl (withEq : Bool) :
    ∀ (k : ℕ) {n : ℕ} (a : Fin n → M), L.OneSidedEFSim withEq k a a
  | 0, _, a => AtomicPreserves.refl withEq a
  | k + 1, _, a => ⟨AtomicPreserves.refl withEq a, fun x ↦ ⟨x, refl withEq k (Fin.snoc a x)⟩⟩

/-- `OneSidedEFSim` is transitive. -/
theorem OneSidedEFSim.trans {withEq : Bool} :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P},
      L.OneSidedEFSim withEq k a b → L.OneSidedEFSim withEq k b c →
        L.OneSidedEFSim withEq k a c
  | 0, _, _, _, _, hab, hbc => AtomicPreserves.trans hab hbc
  | _ + 1, _, _, _, _, hab, hbc =>
    ⟨AtomicPreserves.trans hab.1 hbc.1, fun x ↦ by
      obtain ⟨y, hy⟩ := hab.2 x; obtain ⟨z, hz⟩ := hbc.2 y; exact ⟨z, trans hy hz⟩⟩

/-- `OneSidedEFSim` is downward monotone in `k`. -/
theorem OneSidedEFSim.mono {withEq : Bool} :
    ∀ {k₁ k₂ n : ℕ} {a : Fin n → M} {b : Fin n → N},
      L.OneSidedEFSim withEq k₂ a b → k₁ ≤ k₂ → L.OneSidedEFSim withEq k₁ a b
  | 0, _, _, _, _, h, _ => h.atomicPreserves
  | _ + 1, 0, _, _, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _, _, _, h, hk =>
    ⟨h.1, fun x ↦ by obtain ⟨y, hy⟩ := h.2 x; exact ⟨y, mono hy (Nat.le_of_succ_le_succ hk)⟩⟩

/-- Equality-preserving `OneSidedEFSim` implies equality-free `OneSidedEFSim`. -/
theorem OneSidedEFSim.of_true :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N},
      L.OneSidedEFSim true k a b → L.OneSidedEFSim false k a b
  | 0, _, _, _, h => AtomicPreserves.of_true h
  | _ + 1, _, _, _, h =>
    ⟨AtomicPreserves.of_true h.1, fun x ↦ by obtain ⟨y, hy⟩ := h.2 x; exact ⟨y, of_true hy⟩⟩

private theorem realize_rel_of_atomicPreserves
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1))) {withEq : Bool} {n l : ℕ}
    {a : Fin n → M} {b : Fin n → N} (h : L.AtomicPreserves withEq a b)
    (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    (BoundedFormula.rel R ts).Realize Empty.elim a →
      (BoundedFormula.rel R ts).Realize Empty.elim b := by
  choose g hg using fun i ↦ exists_eq_varOrConstTerm hfun (ts i)
  have hts : ts = fun i ↦ varOrConstTerm (g i) := funext hg
  subst hts
  simpa only [BoundedFormula.Realize, Function.comp_def, realize_varOrConstTerm] using h.1 R g

private theorem realize_equal_of_atomicPreserves
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1))) {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (h : L.AtomicPreserves true a b)
    (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    (BoundedFormula.equal t₁ t₂).Realize Empty.elim a →
      (BoundedFormula.equal t₁ t₂).Realize Empty.elim b := by
  obtain ⟨x, rfl⟩ := exists_eq_varOrConstTerm hfun t₁
  obtain ⟨y, rfl⟩ := exists_eq_varOrConstTerm hfun t₂
  simpa only [BoundedFormula.Realize, realize_varOrConstTerm] using h.2 rfl x y

/-- **Soundness of equality-preserving one-sided simulation**: `OneSidedEFSim L true k a b`
implies `PosExistentialLe L k a b` for arbitrary structures `M` and `N`. -/
theorem OneSidedEFSim.posExistentialLe (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (hsim : L.OneSidedEFSim true k a b) :
    L.PosExistentialLe k a b := by
  intro φ hpos hrk ha
  induction hpos generalizing k with
  | bot => exact absurd ha (by simp)
  | top => simp
  | of_isAtomic ha' => cases ha' with
    | equal t₁ t₂ => exact realize_equal_of_atomicPreserves hfun hsim.atomicPreserves t₁ t₂ ha
    | rel R ts => exact realize_rel_of_atomicPreserves hfun hsim.atomicPreserves R ts ha
  | inf _ _ ih₁ ih₂ =>
    rw [BoundedFormula.quantifierRank_inf, max_le_iff] at hrk
    rw [BoundedFormula.realize_inf] at ha ⊢
    exact ⟨ih₁ hsim hrk.1 ha.1, ih₂ hsim hrk.2 ha.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [BoundedFormula.quantifierRank_sup, max_le_iff] at hrk
    rw [BoundedFormula.realize_sup] at ha ⊢
    exact ha.elim (fun h ↦ Or.inl (ih₁ hsim hrk.1 h)) (fun h ↦ Or.inr (ih₂ hsim hrk.2 h))
  | ex _ ih =>
    rw [BoundedFormula.quantifierRank_ex] at hrk
    cases k with
    | zero => exact absurd hrk (Nat.not_succ_le_zero _)
    | succ _ =>
      rw [BoundedFormula.realize_ex] at ha ⊢
      obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hsim.2 x
      exact ⟨y, ih hy (Nat.le_of_succ_le_succ hrk) hx⟩

/-- **Soundness of equality-free one-sided simulation**: `OneSidedEFSim L false k a b` implies
`EqFreePosExistentialLe L k a b` for arbitrary structures `M` and `N`. -/
theorem OneSidedEFSim.eqFreePosExistentialLe (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (hsim : L.OneSidedEFSim false k a b) :
    L.EqFreePosExistentialLe k a b := by
  intro φ hpos hrk ha
  induction hpos generalizing k with
  | bot => exact absurd ha (by simp)
  | top => simp
  | rel R ts => exact realize_rel_of_atomicPreserves hfun hsim.atomicPreserves R ts ha
  | inf _ _ ih₁ ih₂ =>
    rw [BoundedFormula.quantifierRank_inf, max_le_iff] at hrk
    rw [BoundedFormula.realize_inf] at ha ⊢
    exact ⟨ih₁ hsim hrk.1 ha.1, ih₂ hsim hrk.2 ha.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [BoundedFormula.quantifierRank_sup, max_le_iff] at hrk
    rw [BoundedFormula.realize_sup] at ha ⊢
    exact ha.elim (fun h ↦ Or.inl (ih₁ hsim hrk.1 h)) (fun h ↦ Or.inr (ih₂ hsim hrk.2 h))
  | ex _ ih =>
    rw [BoundedFormula.quantifierRank_ex] at hrk
    cases k with
    | zero => exact absurd hrk (Nat.not_succ_le_zero _)
    | succ _ =>
      rw [BoundedFormula.realize_ex] at ha ⊢
      obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hsim.2 x
      exact ⟨y, ih hy (Nat.le_of_succ_le_succ hrk) hx⟩

/-! #### Finite-signature Hintikka formulas for positive existential completeness -/

private abbrev PosAtomIdx (L : Language.{u, v}) (withEq : Bool) (n : ℕ) : Type (max u v) :=
  match withEq with
  | false => Σ (R : Σ l, L.Relations l), (Fin R.1 → Fin n ⊕ L.Constants)
  | true =>
      (Σ (R : Σ l, L.Relations l), (Fin R.1 → Fin n ⊕ L.Constants)) ⊕
        ((Fin n ⊕ L.Constants) × (Fin n ⊕ L.Constants))

private theorem finite_posAtomIdx [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    (withEq : Bool) (n : ℕ) : Finite (PosAtomIdx L withEq n) := by
  cases withEq <;> dsimp only [PosAtomIdx] <;> infer_instance

private def posAtomToFormula {withEq : Bool} {n : ℕ} :
    PosAtomIdx L withEq n → L.BoundedFormula Empty n :=
  match withEq with
  | false => fun ⟨⟨_, R⟩, g⟩ ↦ BoundedFormula.rel R (varOrConstTerm ∘ g)
  | true => fun
      | .inl ⟨⟨_, R⟩, g⟩ => BoundedFormula.rel R (varOrConstTerm ∘ g)
      | .inr (x, y) => BoundedFormula.equal (varOrConstTerm x) (varOrConstTerm y)

private theorem quantifierRank_posAtomToFormula {withEq : Bool} {n : ℕ}
    (α : PosAtomIdx L withEq n) : (posAtomToFormula α).quantifierRank = 0 := by
  cases withEq with | false => rfl | true => cases α <;> rfl

private theorem isPositiveExistential_posAtomToFormula {withEq : Bool} {n : ℕ}
    (α : PosAtomIdx L withEq n) : (posAtomToFormula α).IsPositiveExistential := by
  cases withEq with
  | false => exact .of_isAtomic (BoundedFormula.IsAtomic.rel _ _)
  | true => cases α with
    | inl _ => exact .of_isAtomic (BoundedFormula.IsAtomic.rel _ _)
    | inr _ => exact .of_isAtomic (BoundedFormula.IsAtomic.equal _ _)

private theorem atomicPreserves_iff_forall_posAtom {withEq : Bool} {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} :
    L.AtomicPreserves withEq a b ↔
      ∀ α : PosAtomIdx L withEq n,
        (posAtomToFormula α).Realize Empty.elim a →
          (posAtomToFormula α).Realize Empty.elim b := by
  cases withEq with
  | false =>
    refine ⟨fun h ⟨⟨_, R⟩, g⟩ ha ↦ ?_,
      fun h ↦ ⟨fun {l} R g ha ↦ ?_, fun hw ↦ Bool.noConfusion hw⟩⟩
    · simp only [posAtomToFormula, BoundedFormula.Realize, Function.comp_def,
        realize_varOrConstTerm] at ha ⊢; exact h.1 R g ha
    · have := h ⟨⟨l, R⟩, g⟩
      simp only [posAtomToFormula, BoundedFormula.Realize, Function.comp_def,
        realize_varOrConstTerm] at this; exact this ha
  | true =>
    constructor
    · intro h α ha
      cases α with
      | inl p =>
        rcases p with ⟨⟨_, R⟩, g⟩
        simp only [posAtomToFormula, BoundedFormula.Realize, Function.comp_def,
          realize_varOrConstTerm] at ha ⊢
        exact h.1 R g ha
      | inr p =>
        rcases p with ⟨x, y⟩
        simp only [posAtomToFormula, BoundedFormula.Realize, realize_varOrConstTerm] at ha ⊢
        exact h.2 rfl x y ha
    · intro h; refine ⟨fun {l} R g ha ↦ ?_, fun _ x y ha ↦ ?_⟩
      · have := h (.inl ⟨⟨l, R⟩, g⟩)
        simp only [posAtomToFormula, BoundedFormula.Realize, Function.comp_def,
          realize_varOrConstTerm] at this; exact this ha
      · have := h (.inr (x, y))
        simp only [posAtomToFormula, BoundedFormula.Realize, realize_varOrConstTerm] at this
        exact this ha

private abbrev PosHintikkaIdx (L : Language.{u, v}) (withEq : Bool) : ℕ → ℕ → Type (max u v)
  | 0, n => PosAtomIdx L withEq n → Bool
  | k + 1, n => (PosAtomIdx L withEq n → Bool) × (PosHintikkaIdx L withEq k (n + 1) → Bool)

private theorem finite_posHintikkaIdx [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    (withEq : Bool) : ∀ k n : ℕ, Finite (PosHintikkaIdx L withEq k n)
  | 0, n => by have := finite_posAtomIdx (L := L) withEq n; infer_instance
  | k + 1, n => by
    have := finite_posAtomIdx (L := L) withEq n
    have := finite_posHintikkaIdx withEq k (n + 1); infer_instance

private noncomputable def posAtomConj [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {withEq : Bool} {n : ℕ} (p : PosAtomIdx L withEq n → Bool) : L.BoundedFormula Empty n :=
  have := finite_posAtomIdx (L := L) withEq n
  BoundedFormula.iInf fun α ↦ cond (p α) (posAtomToFormula α) ⊤

private theorem quantifierRank_posAtomConj [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {withEq : Bool} {n : ℕ} (p : PosAtomIdx L withEq n → Bool) :
    (posAtomConj p).quantifierRank ≤ 0 := by
  have := finite_posAtomIdx (L := L) withEq n
  refine BoundedFormula.quantifierRank_iInf_le fun α ↦ ?_
  cases p α <;> simp [quantifierRank_posAtomToFormula]

private theorem isPositiveExistential_posAtomConj [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] {withEq : Bool} {n : ℕ} (p : PosAtomIdx L withEq n → Bool) :
    (posAtomConj p).IsPositiveExistential := by
  have := finite_posAtomIdx (L := L) withEq n
  refine BoundedFormula.IsPositiveExistential.iInf fun α ↦ ?_
  cases p α
  · exact .top
  · exact isPositiveExistential_posAtomToFormula α

private theorem isEqFreePositiveExistential_posAtomConj [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] {n : ℕ} (p : PosAtomIdx L false n → Bool) :
    (posAtomConj p).IsEqFreePositiveExistential := by
  have := finite_posAtomIdx (L := L) false n
  refine BoundedFormula.IsEqFreePositiveExistential.iInf fun α ↦ ?_
  cases p α
  · exact .top
  · exact .rel _ _

private theorem realize_posAtomConj [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {withEq : Bool} {n : ℕ} (p : PosAtomIdx L withEq n → Bool) (a : Fin n → M) :
    (posAtomConj p).Realize Empty.elim a ↔
      ∀ α : PosAtomIdx L withEq n, p α = true → (posAtomToFormula α).Realize Empty.elim a := by
  have := finite_posAtomIdx (L := L) withEq n
  simp only [posAtomConj, BoundedFormula.realize_iInf]
  exact forall_congr' fun α ↦ by cases p α <;> simp

private noncomputable def posHintikkaFormula [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {withEq : Bool} : ∀ {k n : ℕ}, PosHintikkaIdx L withEq k n → L.BoundedFormula Empty n
  | 0, _, p => posAtomConj p
  | k + 1, n, (p, q) =>
      have := finite_posHintikkaIdx (L := L) withEq k (n + 1)
      posAtomConj p ⊓ BoundedFormula.iInf fun s ↦ cond (q s) (posHintikkaFormula s).ex ⊤

private theorem quantifierRank_posHintikkaFormula [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] {withEq : Bool} :
    ∀ {k n : ℕ} (s : PosHintikkaIdx L withEq k n), (posHintikkaFormula s).quantifierRank ≤ k
  | 0, _, p => quantifierRank_posAtomConj p
  | k + 1, n, (p, q) => by
    have := finite_posHintikkaIdx (L := L) withEq k (n + 1)
    simp only [posHintikkaFormula, BoundedFormula.quantifierRank_inf, max_le_iff]
    refine ⟨(quantifierRank_posAtomConj p).trans (Nat.zero_le _),
      BoundedFormula.quantifierRank_iInf_le fun s ↦ ?_⟩
    cases q s
    · simp
    · rw [Bool.cond_true, BoundedFormula.quantifierRank_ex]
      exact Nat.succ_le_succ (quantifierRank_posHintikkaFormula s)

private theorem isPositiveExistential_posHintikkaFormula [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] {withEq : Bool} :
    ∀ {k n : ℕ} (s : PosHintikkaIdx L withEq k n), (posHintikkaFormula s).IsPositiveExistential
  | 0, _, p => isPositiveExistential_posAtomConj p
  | k + 1, n, (p, q) => by
    have := finite_posHintikkaIdx (L := L) withEq k (n + 1)
    refine (isPositiveExistential_posAtomConj p).inf
      (BoundedFormula.IsPositiveExistential.iInf fun s ↦ ?_)
    cases q s
    · exact .top
    · exact (isPositiveExistential_posHintikkaFormula s).ex

private theorem isEqFreePositiveExistential_posHintikkaFormula [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] :
    ∀ {k n : ℕ} (s : PosHintikkaIdx L false k n),
      (posHintikkaFormula s).IsEqFreePositiveExistential
  | 0, _, p => isEqFreePositiveExistential_posAtomConj p
  | k + 1, n, (p, q) => by
    have := finite_posHintikkaIdx (L := L) false k (n + 1)
    refine (isEqFreePositiveExistential_posAtomConj p).inf
      (BoundedFormula.IsEqFreePositiveExistential.iInf fun s ↦ ?_)
    cases q s
    · exact .top
    · exact (isEqFreePositiveExistential_posHintikkaFormula s).ex

private noncomputable def posHintikkaCode {withEq : Bool} :
    ∀ (k : ℕ) {n : ℕ}, (Fin n → M) → PosHintikkaIdx L withEq k n
  | 0, _, a => fun α ↦ propBool ((posAtomToFormula α).Realize Empty.elim a)
  | k + 1, _, a =>
      (fun α ↦ propBool ((posAtomToFormula α).Realize Empty.elim a),
        fun s ↦ propBool (∃ x : M, s = posHintikkaCode k (Fin.snoc a x)))

private theorem realize_posHintikkaCode [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {withEq : Bool} :
    ∀ (k : ℕ) {n : ℕ} (a : Fin n → M),
      (posHintikkaFormula (posHintikkaCode (L := L) (withEq := withEq) k a)).Realize Empty.elim a
  | 0, _, a => by
    rw [posHintikkaFormula, realize_posAtomConj]; exact fun α hα ↦ (propBool_eq_true _).mp hα
  | k + 1, n, a => by
    have := finite_posHintikkaIdx (L := L) withEq k (n + 1)
    simp only [posHintikkaCode, posHintikkaFormula, BoundedFormula.realize_inf,
      realize_posAtomConj, BoundedFormula.realize_iInf]
    refine ⟨fun α hα ↦ (propBool_eq_true _).mp hα, fun s ↦ ?_⟩
    cases hs :
        propBool (∃ x : M, s = posHintikkaCode (L := L) (withEq := withEq) k (Fin.snoc a x))
    · simp
    · obtain ⟨x, rfl⟩ := (propBool_eq_true _).mp hs
      rw [Bool.cond_true, BoundedFormula.realize_ex]
      exact ⟨x, realize_posHintikkaCode k (Fin.snoc a x)⟩

private theorem oneSidedEFSim_of_realize_posHintikkaCode [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] {withEq : Bool} :
    ∀ (k : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      (posHintikkaFormula (posHintikkaCode (L := L) (withEq := withEq) k a)).Realize
        Empty.elim b → L.OneSidedEFSim withEq k a b
  | 0, _, a, b, hb => by
    rw [oneSidedEFSim_zero, atomicPreserves_iff_forall_posAtom]
    rw [posHintikkaFormula, realize_posAtomConj] at hb
    exact fun α ha ↦ hb α ((propBool_eq_true _).mpr ha)
  | k + 1, n, a, b, hb => by
    have := finite_posHintikkaIdx (L := L) withEq k (n + 1)
    simp only [posHintikkaCode, posHintikkaFormula, BoundedFormula.realize_inf,
      realize_posAtomConj, BoundedFormula.realize_iInf] at hb
    rw [oneSidedEFSim_succ, atomicPreserves_iff_forall_posAtom]
    refine ⟨fun α ha ↦ hb.1 α ((propBool_eq_true _).mpr ha), fun x ↦ ?_⟩
    have hstep := hb.2 (posHintikkaCode (L := L) (withEq := withEq) k (Fin.snoc a x))
    have hdec : propBool (∃ x' : M,
        posHintikkaCode (L := L) (withEq := withEq) k (Fin.snoc a x) =
          posHintikkaCode (L := L) (withEq := withEq) k (Fin.snoc a x')) = true :=
      (propBool_eq_true _).mpr ⟨x, rfl⟩
    rw [hdec, Bool.cond_true, BoundedFormula.realize_ex] at hstep
    obtain ⟨y, hy⟩ := hstep
    exact ⟨y, oneSidedEFSim_of_realize_posHintikkaCode k hy⟩

/-- **Completeness of equality-preserving one-sided simulation**: over a finite signature without
positive-arity function symbols, `PosExistentialLe L k a b ↔ OneSidedEFSim L true k a b` for
arbitrary (finite or infinite) structures `M` and `N`. -/
theorem posExistentialLe_iff_oneSidedEFSim
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.PosExistentialLe k a b ↔ L.OneSidedEFSim true k a b :=
  ⟨fun h ↦ oneSidedEFSim_of_realize_posHintikkaCode k <|
      h (posHintikkaFormula (posHintikkaCode (L := L) (withEq := true) k a))
        (isPositiveExistential_posHintikkaFormula _)
        (quantifierRank_posHintikkaFormula _)
        (realize_posHintikkaCode k a),
    fun h ↦ h.posExistentialLe hfun⟩

/-- **Completeness of equality-free one-sided simulation**: over a finite signature without
positive-arity function symbols, `EqFreePosExistentialLe L k a b ↔ OneSidedEFSim L false k a b`
for arbitrary (finite or infinite) structures `M` and `N`. -/
theorem eqFreePosExistentialLe_iff_oneSidedEFSim
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.EqFreePosExistentialLe k a b ↔ L.OneSidedEFSim false k a b :=
  ⟨fun h ↦ oneSidedEFSim_of_realize_posHintikkaCode k <|
      h (posHintikkaFormula (posHintikkaCode (L := L) (withEq := false) k a))
        (isEqFreePositiveExistential_posHintikkaFormula _)
        (quantifierRank_posHintikkaFormula _)
        (realize_posHintikkaCode k a),
    fun h ↦ h.eqFreePosExistentialLe hfun⟩

/-- Sentence characterization of rank-`k` positive existential equivalence via mutual `k`-round
equality-preserving one-sided simulations. -/
theorem posExistentialEquiv_iff_oneSidedEFSim
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    [Finite (Σ l, L.Relations l)] [Finite L.Constants] {k : ℕ} :
    L.PosExistentialEquiv k M N ↔
      L.OneSidedEFSim true k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ∧
        L.OneSidedEFSim true k (Fin.elim0 : Fin 0 → N) (Fin.elim0 : Fin 0 → M) := by
  rw [posExistentialEquiv_iff, posExistentialLe_iff_oneSidedEFSim hfun,
    posExistentialLe_iff_oneSidedEFSim hfun]

/-- Sentence characterization of rank-`k` equality-free positive existential equivalence via mutual
`k`-round equality-free one-sided simulations. -/
theorem eqFreePosExistentialEquiv_iff_oneSidedEFSim
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    [Finite (Σ l, L.Relations l)] [Finite L.Constants] {k : ℕ} :
    L.EqFreePosExistentialEquiv k M N ↔
      L.OneSidedEFSim false k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ∧
        L.OneSidedEFSim false k (Fin.elim0 : Fin 0 → N) (Fin.elim0 : Fin 0 → M) := by
  rw [eqFreePosExistentialEquiv_iff, eqFreePosExistentialLe_iff_oneSidedEFSim hfun,
    eqFreePosExistentialLe_iff_oneSidedEFSim hfun]

end PosExistentialLemmas

end PosExistential

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- A purely constant language with two constant symbols (`false` and `true`). -/
def twoConstLanguage : Language.{0, 0} where
  Functions | 0 => Bool | _ + 1 => PEmpty
  Relations _ := PEmpty

/-- `twoConstLanguage` has no positive-arity function symbols. -/
theorem twoConstLanguage_isEmpty_functions (m : ℕ) :
    IsEmpty (twoConstLanguage.Functions (m + 1)) := inferInstanceAs (IsEmpty PEmpty)

/-- Structure on `Bool` interpreting the two constants of `twoConstLanguage` as distinct
elements. -/
@[instance_reducible] def twoConstDistinctStructure : twoConstLanguage.Structure Bool where
  funMap := @fun n f _ ↦ match n, f with | 0, c => c | _ + 1, f => PEmpty.elim f
  RelMap := @fun _ r _ ↦ PEmpty.elim r

/-- Structure on `Bool` interpreting both constants of `twoConstLanguage` as `false`. -/
@[instance_reducible] def twoConstEqualStructure : twoConstLanguage.Structure Bool where
  funMap := @fun n f _ ↦ match n, f with | 0, _ => false | _ + 1, f => PEmpty.elim f
  RelMap := @fun _ r _ ↦ PEmpty.elim r

/-- The two `twoConstLanguage`-structures on `Bool` are equality-free positive existentially
equivalent at every quantifier rank `k`. -/
theorem twoConst_eqFreePosExistentialEquiv (k : ℕ) :
    @EqFreePosExistentialEquiv twoConstLanguage k Bool Bool
      twoConstDistinctStructure twoConstEqualStructure := by
  have hsim : ∀ (M N : Type) [twoConstLanguage.Structure M] [twoConstLanguage.Structure N]
      [Nonempty N] (k n : ℕ) (a : Fin n → M) (b : Fin n → N),
      twoConstLanguage.OneSidedEFSim false k a b := by
    intro M N _ _ hN k
    induction k with
    | zero => intro n a b; exact ⟨fun R _ ↦ PEmpty.elim R, fun hw ↦ Bool.noConfusion hw⟩
    | succ k ih =>
      intro n a b
      refine ⟨⟨fun R _ ↦ PEmpty.elim R, fun hw ↦ Bool.noConfusion hw⟩, fun x ↦ ?_⟩
      obtain ⟨y⟩ := hN; exact ⟨y, ih (n + 1) (Fin.snoc a x) (Fin.snoc b y)⟩
  exact ⟨@OneSidedEFSim.eqFreePosExistentialLe twoConstLanguage Bool Bool
      twoConstDistinctStructure twoConstEqualStructure twoConstLanguage_isEmpty_functions k 0
      Fin.elim0 Fin.elim0
      (@hsim Bool Bool twoConstDistinctStructure twoConstEqualStructure _ k 0 Fin.elim0 Fin.elim0),
    @OneSidedEFSim.eqFreePosExistentialLe twoConstLanguage Bool Bool
      twoConstEqualStructure twoConstDistinctStructure twoConstLanguage_isEmpty_functions k 0
      Fin.elim0 Fin.elim0
      (@hsim Bool Bool twoConstEqualStructure twoConstDistinctStructure _ k 0 Fin.elim0 Fin.elim0)⟩

/-- The two `twoConstLanguage`-structures on `Bool` are separated at quantifier rank `0` by
`c_false = c_true`, separating `PosExistentialEquiv` from `EqFreePosExistentialEquiv`. -/
theorem not_twoConst_posExistentialEquiv :
    ¬ @PosExistentialEquiv twoConstLanguage 0 Bool Bool
      twoConstDistinctStructure twoConstEqualStructure := by
  intro h
  let φ : twoConstLanguage.BoundedFormula Empty 0 :=
    BoundedFormula.equal
      (varOrConstTerm (L := twoConstLanguage) (.inr false))
      (varOrConstTerm (L := twoConstLanguage) (.inr true))
  have hEq : @BoundedFormula.Realize twoConstLanguage Bool twoConstEqualStructure Empty 0
      φ Empty.elim Fin.elim0 := rfl
  have hDist : @BoundedFormula.Realize twoConstLanguage Bool twoConstDistinctStructure Empty 0
      φ Empty.elim Fin.elim0 :=
    h.2 φ (.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)) le_rfl hEq
  exact Bool.noConfusion hDist

end Witnesses

end FirstOrder.Language
