module

public import PaperLib.ModelTheory.BackAndForth.PosExistential
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Counting First-Order Logic, Bijective EF Games, and Standard EF Games

This module develops finite-rank counting first-order logic (`#FO_k`), Hella's bijective
Ehrenfeucht–Fraïssé games, and standard `k`-round Ehrenfeucht–Fraïssé games with constants across
arbitrary universes over first-order languages without positive-arity function symbols:

1. **Counting first-order logic (`#FO_k`) and bijective EF games (Hella's theorem)**:
   `CountingBoundedFormula`, `CountingSentence`, `CountingBoundedFormula.quantifierRank`,
   `CountingBoundedFormula.Realize`, `BoundedFormula.toCounting`, `CountingRankEquiv`, and
   `BijectiveEFEquiv`, with soundness over arbitrary structures and Hella's completeness theorem
   over finite structures for arbitrary signatures without positive-arity function symbols.
2. **Standard `k`-round Ehrenfeucht–Fraïssé games with constants** (`EFRoundEquiv`): soundness
   relative to `FirstOrder.Language.BoundedRankEquiv` over arbitrary structures, together with
   completeness both for arbitrary structures over finite signatures and for finite structures over
   arbitrary signatures (without positive-arity function symbols).
3. **Concrete non-vacuity and separation witnesses**: `Fin 2` versus `Fin 3` over the empty
   language separating `CountingRankEquiv 1` from `BoundedRankEquiv 1` and `EFRoundEquiv 1`.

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

/-! ### 1. Counting First-Order Logic (`#FO_k`) and Bijective EF Games (Hella's Theorem) -/

section CountingLogic

universe u v u' w w' w''

/-- Bounded first-order formulas with counting quantifiers `∃_{≥ m}`. -/
inductive CountingBoundedFormula (L : Language.{u, v}) (α : Type u') : ℕ → Type (max u v u')
  /-- Falsum `⊥`. -/
  | falsum {n : ℕ} : CountingBoundedFormula L α n
  /-- Term equality `t₁ = t₂`. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : CountingBoundedFormula L α n
  /-- Relational atom `R(t₁, ..., t_l)`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      CountingBoundedFormula L α n
  /-- Implication `φ → ψ`. -/
  | imp {n : ℕ} (φ ψ : CountingBoundedFormula L α n) : CountingBoundedFormula L α n
  /-- Counting existential quantifier `∃_{≥ m} x. φ(x)`. -/
  | existsGe {n : ℕ} (m : ℕ) (φ : CountingBoundedFormula L α (n + 1)) :
      CountingBoundedFormula L α n

/-- Counting sentence (no free or bound variables). -/
abbrev CountingSentence (L : Language.{u, v}) : Type (max u v) :=
  L.CountingBoundedFormula Empty 0

namespace CountingBoundedFormula

variable {L : Language.{u, v}} {α : Type u'} {M : Type w} [L.Structure M]

/-- Negation `∼φ := φ → ⊥`. -/
def not {n : ℕ} (φ : L.CountingBoundedFormula α n) : L.CountingBoundedFormula α n := φ.imp .falsum

/-- Verum `⊤ := ∼⊥`. -/
def top {n : ℕ} : L.CountingBoundedFormula α n := (falsum : L.CountingBoundedFormula α n).not

/-- Conjunction `φ ∧ ψ := ∼(φ → ∼ψ)`. -/
def inf {n : ℕ} (φ ψ : L.CountingBoundedFormula α n) : L.CountingBoundedFormula α n :=
  (φ.imp ψ.not).not

/-- Disjunction `φ ∨ ψ := ∼φ → ψ`. -/
def sup {n : ℕ} (φ ψ : L.CountingBoundedFormula α n) : L.CountingBoundedFormula α n := φ.not.imp ψ

/-- Ordinary existential quantifier `∃ x. φ(x) := ∃_{≥ 1} x. φ(x)`. -/
def ex {n : ℕ} (φ : L.CountingBoundedFormula α (n + 1)) : L.CountingBoundedFormula α n :=
  existsGe 1 φ

/-- Ordinary universal quantifier `∀ x. φ(x) := ∼(∃_{≥ 1} x. ∼φ(x))`. -/
def all {n : ℕ} (φ : L.CountingBoundedFormula α (n + 1)) : L.CountingBoundedFormula α n :=
  (existsGe 1 φ.not).not

/-- Quantifier rank of a counting bounded formula. -/
def quantifierRank : ∀ {n : ℕ}, L.CountingBoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max φ.quantifierRank ψ.quantifierRank
  | _, .existsGe _ φ => φ.quantifierRank + 1

/-- Quantifier rank of `falsum`. -/
@[simp, grind =] theorem quantifierRank_falsum {n : ℕ} :
    (falsum : L.CountingBoundedFormula α n).quantifierRank = 0 := rfl

/-- Quantifier rank of `equal`. -/
@[simp, grind =] theorem quantifierRank_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).quantifierRank = 0 := rfl

/-- Quantifier rank of `rel`. -/
@[simp, grind =] theorem quantifierRank_rel {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (rel R ts).quantifierRank = 0 := rfl

/-- Quantifier rank of `imp`. -/
@[simp, grind =] theorem quantifierRank_imp {n : ℕ} (φ ψ : L.CountingBoundedFormula α n) :
    (φ.imp ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := rfl

/-- Quantifier rank of `existsGe`. -/
@[simp, grind =] theorem quantifierRank_existsGe {n : ℕ} (m : ℕ)
    (φ : L.CountingBoundedFormula α (n + 1)) :
    (existsGe m φ).quantifierRank = φ.quantifierRank + 1 := rfl

/-- Quantifier rank of `not`. -/
@[simp, grind =] theorem quantifierRank_not {n : ℕ} (φ : L.CountingBoundedFormula α n) :
    φ.not.quantifierRank = φ.quantifierRank := by simp [not]

/-- Quantifier rank of `top`. -/
@[simp, grind =] theorem quantifierRank_top {n : ℕ} :
    (top : L.CountingBoundedFormula α n).quantifierRank = 0 := by simp [top]

/-- Quantifier rank of `inf`. -/
@[simp, grind =] theorem quantifierRank_inf {n : ℕ} (φ ψ : L.CountingBoundedFormula α n) :
    (φ.inf ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by simp [inf]

/-- Quantifier rank of `sup`. -/
@[simp, grind =] theorem quantifierRank_sup {n : ℕ} (φ ψ : L.CountingBoundedFormula α n) :
    (φ.sup ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by simp [sup]

/-- Quantifier rank of `ex`. -/
@[simp, grind =] theorem quantifierRank_ex {n : ℕ} (φ : L.CountingBoundedFormula α (n + 1)) :
    φ.ex.quantifierRank = φ.quantifierRank + 1 := rfl

/-- Quantifier rank of `all`. -/
@[simp, grind =] theorem quantifierRank_all {n : ℕ} (φ : L.CountingBoundedFormula α (n + 1)) :
    φ.all.quantifierRank = φ.quantifierRank + 1 := by simp [all]

/-- Tarski-style satisfaction for counting bounded formulas. -/
def Realize : ∀ {n : ℕ}, L.CountingBoundedFormula α n → (α → M) → (Fin n → M) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, v, xs => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, .rel R ts, v, xs => Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .imp φ ψ, v, xs => φ.Realize v xs → ψ.Realize v xs
  | _, .existsGe m φ, v, xs => (m : ℕ∞) ≤ ENat.card {a : M // φ.Realize v (Fin.snoc xs a)}

/-- Realization of `falsum`. -/
@[simp, grind =] theorem realize_falsum {n : ℕ} (v : α → M) (xs : Fin n → M) :
    (falsum : L.CountingBoundedFormula α n).Realize v xs ↔ False := Iff.rfl

/-- Realization of `equal`. -/
@[simp, grind =] theorem realize_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → M)
    (xs : Fin n → M) :
    (equal t₁ t₂).Realize v xs ↔ t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

/-- Realization of `rel`. -/
@[simp, grind =] theorem realize_rel {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (rel R ts).Realize v xs ↔ Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := Iff.rfl

/-- Realization of `imp`. -/
@[simp, grind =] theorem realize_imp {n : ℕ} (φ ψ : L.CountingBoundedFormula α n) (v : α → M)
    (xs : Fin n → M) : (φ.imp ψ).Realize v xs ↔ (φ.Realize v xs → ψ.Realize v xs) := Iff.rfl

/-- Realization of `existsGe`. -/
@[simp, grind =] theorem realize_existsGe {n : ℕ} (m : ℕ)
    (φ : L.CountingBoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (existsGe m φ).Realize v xs ↔
      (m : ℕ∞) ≤ ENat.card {a : M // φ.Realize v (Fin.snoc xs a)} := Iff.rfl

/-- Realization of `not`. -/
@[simp, grind =] theorem realize_not {n : ℕ} (φ : L.CountingBoundedFormula α n) (v : α → M)
    (xs : Fin n → M) : φ.not.Realize v xs ↔ ¬ φ.Realize v xs := Iff.rfl

/-- Realization of `top`. -/
@[simp] theorem realize_top {n : ℕ} (v : α → M) (xs : Fin n → M) :
    (top : L.CountingBoundedFormula α n).Realize v xs := by simp [top]

/-- Realization of `inf`. -/
@[simp, grind =] theorem realize_inf {n : ℕ} (φ ψ : L.CountingBoundedFormula α n) (v : α → M)
    (xs : Fin n → M) : (φ.inf ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  simp only [inf, realize_not, realize_imp]; tauto

/-- Realization of `sup`. -/
@[simp, grind =] theorem realize_sup {n : ℕ} (φ ψ : L.CountingBoundedFormula α n) (v : α → M)
    (xs : Fin n → M) : (φ.sup ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := by
  simp only [sup, realize_imp, realize_not]; tauto

/-- Realization of `ex`. -/
@[simp, grind =] theorem realize_ex {n : ℕ} (φ : L.CountingBoundedFormula α (n + 1)) (v : α → M)
    (xs : Fin n → M) : φ.ex.Realize v xs ↔ ∃ a : M, φ.Realize v (Fin.snoc xs a) := by
  simp only [ex, realize_existsGe, Nat.cast_one, ENat.one_le_card_iff_nonempty, nonempty_subtype]

/-- Realization of `all`. -/
@[simp, grind =] theorem realize_all {n : ℕ} (φ : L.CountingBoundedFormula α (n + 1)) (v : α → M)
    (xs : Fin n → M) : φ.all.Realize v xs ↔ ∀ a : M, φ.Realize v (Fin.snoc xs a) := by
  simp only [all, realize_not, realize_existsGe, Nat.cast_one, ENat.one_le_card_iff_nonempty,
    nonempty_subtype, not_exists, not_not]

/-- Finite conjunction over a list of counting bounded formulas. -/
def listInf {n : ℕ} (l : List (L.CountingBoundedFormula α n)) : L.CountingBoundedFormula α n :=
  l.foldr CountingBoundedFormula.inf CountingBoundedFormula.top

/-- Quantifier rank bound for `CountingBoundedFormula.listInf`. -/
theorem quantifierRank_listInf_le {n k : ℕ} {l : List (L.CountingBoundedFormula α n)}
    (hl : ∀ φ ∈ l, φ.quantifierRank ≤ k) : (listInf l).quantifierRank ≤ k := by
  induction l with
  | nil => simp [listInf]
  | cons φ l ih =>
    change (φ.inf (listInf l)).quantifierRank ≤ k
    rw [quantifierRank_inf, max_le_iff]
    exact ⟨hl φ (List.mem_cons_self ..), ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ)⟩

/-- Realization of `CountingBoundedFormula.listInf`. -/
@[simp, grind =] theorem realize_listInf {n : ℕ} (l : List (L.CountingBoundedFormula α n))
    (v : α → M) (xs : Fin n → M) : (listInf l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listInf]
  | cons φ l ih =>
    change (φ.inf (listInf l)).Realize v xs ↔ _
    simp only [realize_inf, ih, List.mem_cons, forall_eq_or_imp]

end CountingBoundedFormula

/-- Canonical embedding of ordinary first-order bounded formulas into counting bounded formulas. -/
def BoundedFormula.toCounting {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.CountingBoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => φ.toCounting.imp ψ.toCounting
  | _, .all φ => φ.toCounting.all

/-- `BoundedFormula.toCounting` preserves quantifier rank. -/
@[simp, grind =] theorem BoundedFormula.quantifierRank_toCounting {L : Language.{u, v}}
    {α : Type u'} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), φ.toCounting.quantifierRank = φ.quantifierRank
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by simp [toCounting, quantifierRank_toCounting φ, quantifierRank_toCounting ψ]
  | _, .all φ => by simp [toCounting, quantifierRank_toCounting φ]

/-- `BoundedFormula.toCounting` preserves satisfaction. -/
@[simp, grind =] theorem BoundedFormula.realize_toCounting {L : Language.{u, v}} {α : Type u'}
    {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      φ.toCounting.Realize v xs ↔ φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal _ _, _, _ => Iff.rfl
  | _, .rel _ _, _, _ => Iff.rfl
  | _, .imp φ ψ, v, xs => by simp [toCounting, realize_toCounting φ, realize_toCounting ψ]
  | _, .all φ, v, xs => by simp [toCounting, realize_toCounting φ]

/-- Rank-`k` counting first-order equivalence (`#FO_k`) on `n`-tuples. -/
def CountingRankEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.CountingBoundedFormula Empty n, φ.quantifierRank ≤ k →
    (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)

/-- `k`-round bijective Ehrenfeucht–Fraïssé game (Hella's game). -/
def BijectiveEFEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop
  | 0, _, a, b => L.AtomicEquiv a b
  | k + 1, _, a, b =>
      L.AtomicEquiv a b ∧
        ∃ e : M ≃ N, ∀ x : M, BijectiveEFEquiv L k (Fin.snoc a x) (Fin.snoc b (e x))

section CountingEquivLemmas

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Unfolding characterization of `CountingRankEquiv`. -/
@[simp, grind =] theorem countingRankEquiv_iff {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.CountingRankEquiv k a b ↔
      ∀ φ : L.CountingBoundedFormula Empty n, φ.quantifierRank ≤ k →
        (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := Iff.rfl

/-- `CountingRankEquiv` is reflexive. -/
theorem CountingRankEquiv.refl (k : ℕ) {n : ℕ} (a : Fin n → M) : L.CountingRankEquiv k a a :=
  fun _ _ ↦ Iff.rfl

/-- `CountingRankEquiv` is symmetric. -/
theorem CountingRankEquiv.symm {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.CountingRankEquiv k a b) : L.CountingRankEquiv k b a := fun φ hr ↦ (h φ hr).symm

/-- `CountingRankEquiv` is transitive. -/
theorem CountingRankEquiv.trans {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}
    (hab : L.CountingRankEquiv k a b) (hbc : L.CountingRankEquiv k b c) :
    L.CountingRankEquiv k a c := fun φ hr ↦ (hab φ hr).trans (hbc φ hr)

/-- `CountingRankEquiv` is downward monotone in `k`. -/
theorem CountingRankEquiv.mono {k₁ k₂ n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.CountingRankEquiv k₂ a b) (hk : k₁ ≤ k₂) : L.CountingRankEquiv k₁ a b :=
  fun φ hr ↦ h φ (hr.trans hk)

/-- `CountingRankEquiv` implies ordinary `BoundedRankEquiv`. -/
theorem CountingRankEquiv.boundedRankEquiv {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.CountingRankEquiv k a b) : L.BoundedRankEquiv k a b := by
  intro φ hrk
  rw [← BoundedFormula.realize_toCounting, ← BoundedFormula.realize_toCounting]
  exact h φ.toCounting (by simpa using hrk)

/-- Base case (`k = 0`) of `BijectiveEFEquiv`. -/
@[simp, grind =] theorem bijectiveEFEquiv_zero {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    L.BijectiveEFEquiv 0 a b ↔ L.AtomicEquiv a b := Iff.rfl

/-- Successor step (`k + 1`) of `BijectiveEFEquiv`. -/
@[simp, grind =] theorem bijectiveEFEquiv_succ (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    L.BijectiveEFEquiv (k + 1) a b ↔
      L.AtomicEquiv a b ∧
        ∃ e : M ≃ N, ∀ x : M, L.BijectiveEFEquiv k (Fin.snoc a x) (Fin.snoc b (e x)) := Iff.rfl

/-- Every `k`-round bijective EF equivalence implies `AtomicEquiv`. -/
theorem BijectiveEFEquiv.atomicEquiv {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BijectiveEFEquiv k a b) : L.AtomicEquiv a b := by
  cases k with | zero => exact h | succ _ => exact h.1

/-- `BijectiveEFEquiv` is reflexive. -/
theorem BijectiveEFEquiv.refl : ∀ (k : ℕ) {n : ℕ} (a : Fin n → M), L.BijectiveEFEquiv k a a
  | 0, _, a => AtomicEquiv.refl a
  | k + 1, _, a => ⟨AtomicEquiv.refl a, _root_.Equiv.refl M, fun x ↦ refl k (Fin.snoc a x)⟩

/-- `BijectiveEFEquiv` is symmetric. -/
theorem BijectiveEFEquiv.symm :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, L.BijectiveEFEquiv k a b → L.BijectiveEFEquiv k b a
  | 0, _, _, _, h => AtomicEquiv.symm h
  | _ + 1, _, _, _, ⟨hat, e, he⟩ =>
    ⟨AtomicEquiv.symm hat, e.symm, fun y ↦ by
      simpa only [_root_.Equiv.apply_symm_apply] using symm (he (e.symm y))⟩

/-- `BijectiveEFEquiv` is transitive. -/
theorem BijectiveEFEquiv.trans :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P},
      L.BijectiveEFEquiv k a b → L.BijectiveEFEquiv k b c → L.BijectiveEFEquiv k a c
  | 0, _, _, _, _, hab, hbc => AtomicEquiv.trans hab hbc
  | _ + 1, _, _, _, _, ⟨h₁, e₁, he₁⟩, ⟨h₂, e₂, he₂⟩ =>
    ⟨AtomicEquiv.trans h₁ h₂, e₁.trans e₂, fun x ↦ trans (he₁ x) (he₂ (e₁ x))⟩

/-- `BijectiveEFEquiv` is downward monotone in `k`. -/
theorem BijectiveEFEquiv.mono :
    ∀ {k₁ k₂ n : ℕ} {a : Fin n → M} {b : Fin n → N},
      L.BijectiveEFEquiv k₂ a b → k₁ ≤ k₂ → L.BijectiveEFEquiv k₁ a b
  | 0, _, _, _, _, h, _ => h.atomicEquiv
  | _ + 1, 0, _, _, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _, _, _, ⟨hat, e, he⟩, hk =>
    ⟨hat, e, fun x ↦ mono (he x) (Nat.le_of_succ_le_succ hk)⟩

/-- **Soundness of Hella's bijective EF game**: `BijectiveEFEquiv L k a b` implies
`CountingRankEquiv L k a b` for arbitrary (finite or infinite) structures `M` and `N`. -/
theorem BijectiveEFEquiv.countingRankEquiv (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L.BijectiveEFEquiv k a b) :
    L.CountingRankEquiv k a b := by
  intro φ hrk
  induction φ generalizing k with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    obtain ⟨x, rfl⟩ := exists_eq_varOrConstTerm hfun t₁
    obtain ⟨y, rfl⟩ := exists_eq_varOrConstTerm hfun t₂
    simpa only [CountingBoundedFormula.realize_equal, realize_varOrConstTerm] using
      h.atomicEquiv.2 x y
  | rel R ts =>
    choose g hg using fun i ↦ exists_eq_varOrConstTerm hfun (ts i)
    have hts : ts = fun i ↦ varOrConstTerm (g i) := funext hg
    subst hts
    simpa only [CountingBoundedFormula.realize_rel, Function.comp_def, realize_varOrConstTerm]
      using h.atomicEquiv.1 R g
  | imp φ ψ ihφ ihψ =>
    rw [CountingBoundedFormula.quantifierRank_imp, max_le_iff] at hrk
    simp only [CountingBoundedFormula.realize_imp, ihφ h hrk.1, ihψ h hrk.2]
  | existsGe m φ ih =>
    rw [CountingBoundedFormula.quantifierRank_existsGe] at hrk
    cases k with
    | zero => exact absurd hrk (Nat.not_succ_le_zero _)
    | succ _ =>
      obtain ⟨_, e, he⟩ := h
      have hcard :
          ENat.card {x : M // φ.Realize Empty.elim (Fin.snoc a x)} =
            ENat.card {y : N // φ.Realize Empty.elim (Fin.snoc b y)} :=
        ENat.card_congr <|
          _root_.Equiv.subtypeEquiv e fun x ↦ ih (he x) (Nat.le_of_succ_le_succ hrk)
      simp only [CountingBoundedFormula.realize_existsGe, hcard]

private theorem atomicEquiv_of_countingRankEquiv_zero {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.CountingRankEquiv 0 a b) : L.AtomicEquiv a b :=
  ⟨fun R g ↦ by
      simpa only [CountingBoundedFormula.realize_rel, Function.comp_def, realize_varOrConstTerm]
        using h (CountingBoundedFormula.rel R (varOrConstTerm ∘ g)) le_rfl,
    fun x y ↦ by
      simpa only [CountingBoundedFormula.realize_equal, realize_varOrConstTerm]
        using h (CountingBoundedFormula.equal (varOrConstTerm x) (varOrConstTerm y)) le_rfl⟩

private theorem exists_countingSep {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hne : ¬ L.CountingRankEquiv k a b) :
    ∃ φ : L.CountingBoundedFormula Empty n,
      φ.quantifierRank ≤ k ∧ φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b := by
  rw [countingRankEquiv_iff] at hne; push Not at hne
  obtain ⟨φ, hrk, ⟨ha, hnb⟩ | ⟨hna, hb⟩⟩ := hne
  · exact ⟨φ, hrk, ha, hnb⟩
  · exact ⟨φ.not, by simpa using hrk, hna, by simpa using hb⟩

private theorem card_eq_of_enatCard_iff {α β : Type*} [Finite α] [Finite β]
    (h : ∀ m : ℕ, (m : ℕ∞) ≤ ENat.card α ↔ (m : ℕ∞) ≤ ENat.card β) :
    Nat.card α = Nat.card β := by
  have h' : ∀ m : ℕ, m ≤ Nat.card α ↔ m ≤ Nat.card β := fun m ↦ by
    simpa only [ENat.card_eq_coe_natCard, Nat.cast_le] using h m
  exact le_antisymm ((h' (Nat.card α)).mp le_rfl) ((h' (Nat.card β)).mpr le_rfl)

private theorem countingRankEquiv_bijectiveEFEquiv_of_finite [Finite M] [Finite N] :
    ∀ (k : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      L.CountingRankEquiv k a b → L.BijectiveEFEquiv k a b
  | 0, _, _, _, h => atomicEquiv_of_countingRankEquiv_zero h
  | k + 1, n, a, b, h => by
    have : Fintype M := Fintype.ofFinite M
    have : Fintype N := Fintype.ofFinite N
    refine ⟨atomicEquiv_of_countingRankEquiv_zero (h.mono (Nat.zero_le _)), ?_⟩
    classical
    have hchar : ∀ x : M, ∃ Φ : L.CountingBoundedFormula Empty (n + 1),
        Φ.quantifierRank ≤ k ∧
        (∀ x' : M, Φ.Realize Empty.elim (Fin.snoc a x') ↔
          L.CountingRankEquiv k (Fin.snoc a x) (Fin.snoc a x')) ∧
        (∀ y : N, Φ.Realize Empty.elim (Fin.snoc b y) ↔
          L.CountingRankEquiv k (Fin.snoc a x) (Fin.snoc b y)) := by
      intro x
      let sep : M ⊕ N → L.CountingBoundedFormula Empty (n + 1)
        | .inl x' => if hx' : L.CountingRankEquiv k (Fin.snoc a x) (Fin.snoc a x')
            then CountingBoundedFormula.top else (exists_countingSep hx').choose
        | .inr y => if hy : L.CountingRankEquiv k (Fin.snoc a x) (Fin.snoc b y)
            then CountingBoundedFormula.top else (exists_countingSep hy).choose
      let l : List (L.CountingBoundedFormula Empty (n + 1)) :=
        (Finset.univ : Finset (M ⊕ N)).toList.map sep
      have hΦrk : (CountingBoundedFormula.listInf l).quantifierRank ≤ k := by
        refine CountingBoundedFormula.quantifierRank_listInf_le fun ψ hψ ↦ ?_
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hψ
        cases z with
        | inl x' =>
          dsimp only [sep]
          split_ifs with hx'
          · simp
          · exact (exists_countingSep hx').choose_spec.1
        | inr y =>
          dsimp only [sep]
          split_ifs with hy
          · simp
          · exact (exists_countingSep hy).choose_spec.1
      have hΦx : (CountingBoundedFormula.listInf l).Realize Empty.elim (Fin.snoc a x) := by
        rw [CountingBoundedFormula.realize_listInf]
        intro ψ hψ; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hψ
        cases z with
        | inl x' =>
          dsimp only [sep]
          split_ifs with hx'
          · simp
          · exact (exists_countingSep hx').choose_spec.2.1
        | inr y =>
          dsimp only [sep]
          split_ifs with hy
          · simp
          · exact (exists_countingSep hy).choose_spec.2.1
      refine ⟨CountingBoundedFormula.listInf l, hΦrk,
        fun x' ↦ ⟨?_, fun heq ↦ (heq _ hΦrk).mp hΦx⟩,
        fun y ↦ ⟨?_, fun heq ↦ (heq _ hΦrk).mp hΦx⟩⟩
      · intro hΦx'; by_contra hne
        have hmem : sep (.inl x') ∈ l :=
          List.mem_map.mpr ⟨.inl x', Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        have hreal : (exists_countingSep hne).choose.Realize Empty.elim (Fin.snoc a x') := by
          have h1 := (CountingBoundedFormula.realize_listInf l _ _).mp hΦx' _ hmem
          simpa only [sep, hne, ↓reduceDIte] using h1
        exact (exists_countingSep hne).choose_spec.2.2 hreal
      · intro hΦy; by_contra hne
        have hmem : sep (.inr y) ∈ l :=
          List.mem_map.mpr ⟨.inr y, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        have hreal : (exists_countingSep hne).choose.Realize Empty.elim (Fin.snoc b y) := by
          have h1 := (CountingBoundedFormula.realize_listInf l _ _).mp hΦy _ hmem
          simpa only [sep, hne, ↓reduceDIte] using h1
        exact (exists_countingSep hne).choose_spec.2.2 hreal
    let s : Setoid M :=
      { r := fun x₁ x₂ ↦ L.CountingRankEquiv k (Fin.snoc a x₁) (Fin.snoc a x₂)
        iseqv := ⟨fun _ ↦ CountingRankEquiv.refl k _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
    have hclassCard : ∀ c : Quotient s,
        Fintype.card {x : M // Quotient.mk s x = c} =
          Fintype.card {y : N // L.CountingRankEquiv k (Fin.snoc a c.out) (Fin.snoc b y)} := by
      intro c; obtain ⟨Φ, hΦrk, hΦM, hΦN⟩ := hchar c.out
      have hcardM : ENat.card {x : M // Quotient.mk s x = c} =
          ENat.card {x : M // Φ.Realize Empty.elim (Fin.snoc a x)} := by
        refine ENat.card_congr (_root_.Equiv.subtypeEquivRight fun x ↦ ?_)
        rw [hΦM x]
        refine ⟨?_, fun heq ↦ (Quotient.sound heq.symm).trans (Quotient.out_eq c)⟩
        rintro rfl; exact Quotient.mk_out (s := s) x
      have hcardN :
          ENat.card {y : N // L.CountingRankEquiv k (Fin.snoc a c.out) (Fin.snoc b y)} =
            ENat.card {y : N // Φ.Realize Empty.elim (Fin.snoc b y)} :=
        ENat.card_congr (_root_.Equiv.subtypeEquivRight fun y ↦ (hΦN y).symm)
      have hnat : Nat.card {x : M // Quotient.mk s x = c} =
          Nat.card {y : N // L.CountingRankEquiv k (Fin.snoc a c.out) (Fin.snoc b y)} :=
        card_eq_of_enatCard_iff fun m ↦ by
          rw [hcardM, hcardN]
          exact h (CountingBoundedFormula.existsGe m Φ) (Nat.succ_le_succ hΦrk)
      simpa only [Nat.card_eq_fintype_card] using hnat
    let classEquiv : ∀ c : Quotient s,
        {x : M // Quotient.mk s x = c} ≃
          {y : N // L.CountingRankEquiv k (Fin.snoc a c.out) (Fin.snoc b y)} :=
      fun c ↦ Fintype.equivOfCardEq (hclassCard c)
    let f : M → N := fun x ↦ (classEquiv (Quotient.mk s x) ⟨x, rfl⟩).1
    have hf_eqv : ∀ x : M, L.CountingRankEquiv k (Fin.snoc a x) (Fin.snoc b (f x)) := fun x ↦
      (Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm).trans
        (classEquiv (Quotient.mk s x) ⟨x, rfl⟩).2
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ hfx
      have h1 : L.CountingRankEquiv k (Fin.snoc a x₁) (Fin.snoc b (f x₂)) := by
        simpa only [hfx] using hf_eqv x₁
      have hsame : Quotient.mk s x₁ = Quotient.mk s x₂ :=
        Quotient.sound (h1.trans (hf_eqv x₂).symm)
      have hval : ∀ {c₁ c₂ : Quotient s} (_ : c₁ = c₂) (p₁ : {x : M // Quotient.mk s x = c₁})
          (p₂ : {x : M // Quotient.mk s x = c₂}),
          (classEquiv c₁ p₁).1 = (classEquiv c₂ p₂).1 → p₁.1 = p₂.1 := by
        rintro c _ rfl p₁ p₂ hEq
        exact congrArg Subtype.val ((classEquiv c).injective (Subtype.ext hEq))
      exact hval hsame ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hfx
    have hMNcard : Fintype.card M = Fintype.card N := by
      have hnat : Nat.card M = Nat.card N := card_eq_of_enatCard_iff fun m ↦ by
        have htopM : ENat.card M =
            ENat.card {x : M // CountingBoundedFormula.top.Realize (L := L) Empty.elim
              (Fin.snoc a x)} :=
          ENat.card_congr
            { toFun := fun x ↦ ⟨x, CountingBoundedFormula.realize_top _ _⟩
              invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        have htopN : ENat.card N =
            ENat.card {y : N // CountingBoundedFormula.top.Realize (L := L) Empty.elim
              (Fin.snoc b y)} :=
          ENat.card_congr
            { toFun := fun y ↦ ⟨y, CountingBoundedFormula.realize_top _ _⟩
              invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [htopM, htopN]
        exact h (CountingBoundedFormula.existsGe m CountingBoundedFormula.top) (by simp)
      simpa only [Nat.card_eq_fintype_card] using hnat
    exact ⟨_root_.Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hMNcard⟩),
      fun x ↦ countingRankEquiv_bijectiveEFEquiv_of_finite k (hf_eqv x)⟩

/-- **Hella's Theorem**: over finite structures `M` and `N` in any language without positive-arity
function symbols, `CountingRankEquiv L k a b ↔ BijectiveEFEquiv L k a b`. -/
theorem countingRankEquiv_iff_bijectiveEFEquiv
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1))) [Finite M] [Finite N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.CountingRankEquiv k a b ↔ L.BijectiveEFEquiv k a b :=
  ⟨countingRankEquiv_bijectiveEFEquiv_of_finite k, fun h ↦ h.countingRankEquiv hfun⟩

end CountingEquivLemmas

end CountingLogic

/-! ### 2. Standard `k`-Round Ehrenfeucht–Fraïssé Games with Constants -/

section EFRound

universe u v w w' w''

/-- Standard `k`-round back-and-forth Ehrenfeucht–Fraïssé equivalence with constants. -/
def EFRoundEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop
  | 0, _, a, b => L.AtomicEquiv a b
  | k + 1, _, a, b =>
      L.AtomicEquiv a b ∧
        (∀ x : M, ∃ y : N, EFRoundEquiv L k (Fin.snoc a x) (Fin.snoc b y)) ∧
        (∀ y : N, ∃ x : M, EFRoundEquiv L k (Fin.snoc a x) (Fin.snoc b y))

section EFRoundLemmas

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Base case (`k = 0`) of `EFRoundEquiv`. -/
@[simp, grind =] theorem efRoundEquiv_zero {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    L.EFRoundEquiv 0 a b ↔ L.AtomicEquiv a b := Iff.rfl

/-- Successor step (`k + 1`) of `EFRoundEquiv`. -/
@[simp, grind =] theorem efRoundEquiv_succ (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    L.EFRoundEquiv (k + 1) a b ↔
      L.AtomicEquiv a b ∧
        (∀ x : M, ∃ y : N, L.EFRoundEquiv k (Fin.snoc a x) (Fin.snoc b y)) ∧
        (∀ y : N, ∃ x : M, L.EFRoundEquiv k (Fin.snoc a x) (Fin.snoc b y)) := Iff.rfl

/-- Every `k`-round EF equivalence implies `AtomicEquiv`. -/
theorem EFRoundEquiv.atomicEquiv {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.EFRoundEquiv k a b) : L.AtomicEquiv a b := by
  cases k with | zero => exact h | succ _ => exact h.1

/-- `EFRoundEquiv` is reflexive. -/
theorem EFRoundEquiv.refl : ∀ (k : ℕ) {n : ℕ} (a : Fin n → M), L.EFRoundEquiv k a a
  | 0, _, a => AtomicEquiv.refl a
  | k + 1, _, a =>
    ⟨AtomicEquiv.refl a, fun x ↦ ⟨x, refl k (Fin.snoc a x)⟩, fun y ↦ ⟨y, refl k (Fin.snoc a y)⟩⟩

/-- `EFRoundEquiv` is symmetric. -/
theorem EFRoundEquiv.symm :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, L.EFRoundEquiv k a b → L.EFRoundEquiv k b a
  | 0, _, _, _, h => AtomicEquiv.symm h
  | _ + 1, _, _, _, h =>
    ⟨AtomicEquiv.symm h.1,
      fun y ↦ by obtain ⟨x, hx⟩ := h.2.2 y; exact ⟨x, symm hx⟩,
      fun x ↦ by obtain ⟨y, hy⟩ := h.2.1 x; exact ⟨y, symm hy⟩⟩

/-- `EFRoundEquiv` is transitive. -/
theorem EFRoundEquiv.trans :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P},
      L.EFRoundEquiv k a b → L.EFRoundEquiv k b c → L.EFRoundEquiv k a c
  | 0, _, _, _, _, hab, hbc => AtomicEquiv.trans hab hbc
  | _ + 1, _, _, _, _, hab, hbc =>
    ⟨AtomicEquiv.trans hab.1 hbc.1,
      fun x ↦ by obtain ⟨y, hy⟩ := hab.2.1 x; obtain ⟨z, hz⟩ := hbc.2.1 y; exact ⟨z, trans hy hz⟩,
      fun z ↦ by obtain ⟨y, hy⟩ := hbc.2.2 z; obtain ⟨x, hx⟩ := hab.2.2 y; exact ⟨x, trans hx hy⟩⟩

/-- `EFRoundEquiv` is downward monotone in `k`. -/
theorem EFRoundEquiv.mono :
    ∀ {k₁ k₂ n : ℕ} {a : Fin n → M} {b : Fin n → N},
      L.EFRoundEquiv k₂ a b → k₁ ≤ k₂ → L.EFRoundEquiv k₁ a b
  | 0, _, _, _, _, h, _ => h.atomicEquiv
  | _ + 1, 0, _, _, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _, _, _, h, hk =>
    ⟨h.1,
      fun x ↦ by obtain ⟨y, hy⟩ := h.2.1 x; exact ⟨y, mono hy (Nat.le_of_succ_le_succ hk)⟩,
      fun y ↦ by obtain ⟨x, hx⟩ := h.2.2 y; exact ⟨x, mono hx (Nat.le_of_succ_le_succ hk)⟩⟩

/-- Every `k`-round EF equivalence yields an equality-preserving one-sided simulation. -/
theorem EFRoundEquiv.oneSidedEFSim :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, L.EFRoundEquiv k a b → L.OneSidedEFSim true k a b
  | 0, _, _, _, h => AtomicEquiv.atomicPreserves h
  | _ + 1, _, _, _, h =>
    ⟨AtomicEquiv.atomicPreserves h.1, fun x ↦ by
      obtain ⟨y, hy⟩ := h.2.1 x
      exact ⟨y, oneSidedEFSim hy⟩⟩

/-- Every `k`-round bijective EF equivalence implies ordinary `k`-round EF equivalence. -/
theorem BijectiveEFEquiv.efRoundEquiv :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, L.BijectiveEFEquiv k a b → L.EFRoundEquiv k a b
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, ⟨hat, e, he⟩ =>
    ⟨hat, fun x ↦ ⟨e x, efRoundEquiv (he x)⟩, fun y ↦ ⟨e.symm y, by
      simpa only [_root_.Equiv.apply_symm_apply] using efRoundEquiv (he (e.symm y))⟩⟩

/-- **Soundness of `EFRoundEquiv`**: `EFRoundEquiv L k a b` implies `L.BoundedRankEquiv k a b`
for arbitrary structures `M` and `N`. -/
theorem EFRoundEquiv.boundedRankEquiv (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L.EFRoundEquiv k a b) :
    L.BoundedRankEquiv k a b := by
  intro φ hrk
  induction φ generalizing k with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    obtain ⟨x, rfl⟩ := exists_eq_varOrConstTerm hfun t₁
    obtain ⟨y, rfl⟩ := exists_eq_varOrConstTerm hfun t₂
    simpa only [BoundedFormula.Realize, realize_varOrConstTerm] using h.atomicEquiv.2 x y
  | rel R ts =>
    choose g hg using fun i ↦ exists_eq_varOrConstTerm hfun (ts i)
    have hts : ts = fun i ↦ varOrConstTerm (g i) := funext hg
    subst hts
    simpa only [BoundedFormula.Realize, Function.comp_def, realize_varOrConstTerm] using
      h.atomicEquiv.1 R g
  | imp φ ψ ihφ ihψ =>
    rw [BoundedFormula.quantifierRank_imp, max_le_iff] at hrk
    simp only [BoundedFormula.realize_imp, ihφ h hrk.1, ihψ h hrk.2]
  | all φ ih =>
    rw [BoundedFormula.quantifierRank_all] at hrk
    cases k with
    | zero => exact absurd hrk (Nat.not_succ_le_zero _)
    | succ _ =>
      simp only [BoundedFormula.realize_all]
      refine ⟨fun ha y ↦ ?_, fun hb x ↦ ?_⟩
      · obtain ⟨x, hx⟩ := h.2.2 y; exact (ih hx (Nat.le_of_succ_le_succ hrk)).mp (ha x)
      · obtain ⟨y, hy⟩ := h.2.1 x; exact (ih hy (Nat.le_of_succ_le_succ hrk)).mpr (hb y)

/-! #### Finite-signature completeness of `EFRoundEquiv` for arbitrary structures -/

private abbrev EFAtomIdx (L : Language.{u, v}) (n : ℕ) : Type (max u v) :=
  (Σ (R : Σ l, L.Relations l), (Fin R.1 → Fin n ⊕ L.Constants)) ⊕
    ((Fin n ⊕ L.Constants) × (Fin n ⊕ L.Constants))

private theorem finite_efAtomIdx [Finite (Σ l, L.Relations l)] [Finite L.Constants] (n : ℕ) :
    Finite (EFAtomIdx L n) := by
  dsimp only [EFAtomIdx]; infer_instance

private def efAtomToFormula {n : ℕ} : EFAtomIdx L n → L.BoundedFormula Empty n
  | .inl ⟨⟨_, R⟩, g⟩ => BoundedFormula.rel R (varOrConstTerm ∘ g)
  | .inr (x, y) => BoundedFormula.equal (varOrConstTerm x) (varOrConstTerm y)

private theorem quantifierRank_efAtomToFormula {n : ℕ} (α : EFAtomIdx L n) :
    (efAtomToFormula α).quantifierRank = 0 := by
  cases α <;> rfl

private theorem atomicEquiv_iff_forall_efAtom {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.AtomicEquiv a b ↔
      ∀ α : EFAtomIdx L n,
        ((efAtomToFormula α).Realize Empty.elim a ↔ (efAtomToFormula α).Realize Empty.elim b) := by
  constructor
  · intro h α
    cases α with
    | inl p =>
      rcases p with ⟨⟨_, R⟩, g⟩
      simpa only [efAtomToFormula, BoundedFormula.Realize, Function.comp_def,
        realize_varOrConstTerm] using h.1 R g
    | inr p =>
      rcases p with ⟨x, y⟩
      simpa only [efAtomToFormula, BoundedFormula.Realize, realize_varOrConstTerm] using h.2 x y
  · intro h
    refine ⟨fun {l} R g ↦ ?_, fun x y ↦ ?_⟩
    · simpa only [efAtomToFormula, BoundedFormula.Realize, Function.comp_def,
        realize_varOrConstTerm] using h (.inl ⟨⟨l, R⟩, g⟩)
    · simpa only [efAtomToFormula, BoundedFormula.Realize, realize_varOrConstTerm] using
        h (.inr (x, y))

private abbrev EFHintikkaIdx (L : Language.{u, v}) : ℕ → ℕ → Type (max u v)
  | 0, n => EFAtomIdx L n → Bool
  | k + 1, n => (EFAtomIdx L n → Bool) × (EFHintikkaIdx L k (n + 1) → Bool)

private theorem finite_efHintikkaIdx [Finite (Σ l, L.Relations l)] [Finite L.Constants] :
    ∀ k n : ℕ, Finite (EFHintikkaIdx L k n)
  | 0, n => by have := finite_efAtomIdx (L := L) n; infer_instance
  | k + 1, n => by
    have := finite_efAtomIdx (L := L) n
    have := finite_efHintikkaIdx k (n + 1); infer_instance

private noncomputable def efAtomConj [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {n : ℕ} (p : EFAtomIdx L n → Bool) : L.BoundedFormula Empty n :=
  have := finite_efAtomIdx (L := L) n
  BoundedFormula.iInf fun α ↦ cond (p α) (efAtomToFormula α) (efAtomToFormula α).not

private theorem quantifierRank_efAtomConj [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {n : ℕ} (p : EFAtomIdx L n → Bool) : (efAtomConj p).quantifierRank ≤ 0 := by
  have := finite_efAtomIdx (L := L) n
  refine BoundedFormula.quantifierRank_iInf_le fun α ↦ ?_
  cases p α <;> simp [quantifierRank_efAtomToFormula]

private theorem realize_efAtomConj [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {n : ℕ} (p : EFAtomIdx L n → Bool) (a : Fin n → M) :
    (efAtomConj p).Realize Empty.elim a ↔
      ∀ α : EFAtomIdx L n, ((efAtomToFormula α).Realize Empty.elim a ↔ p α = true) := by
  have := finite_efAtomIdx (L := L) n
  simp only [efAtomConj, BoundedFormula.realize_iInf]
  exact forall_congr' fun α ↦ by cases p α <;> simp

private noncomputable def efHintikkaFormula [Finite (Σ l, L.Relations l)] [Finite L.Constants] :
    ∀ {k n : ℕ}, EFHintikkaIdx L k n → L.BoundedFormula Empty n
  | 0, _, p => efAtomConj p
  | k + 1, n, (p, q) =>
      have := finite_efHintikkaIdx (L := L) k (n + 1)
      efAtomConj p ⊓
        (BoundedFormula.iInf fun s ↦ cond (q s) (efHintikkaFormula s).ex ⊤) ⊓
        (BoundedFormula.iSup fun s ↦ cond (q s) (efHintikkaFormula s) ⊥).all

private theorem quantifierRank_efHintikkaFormula [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] :
    ∀ {k n : ℕ} (s : EFHintikkaIdx L k n), (efHintikkaFormula s).quantifierRank ≤ k
  | 0, _, p => quantifierRank_efAtomConj p
  | k + 1, n, (p, q) => by
    have := finite_efHintikkaIdx (L := L) k (n + 1)
    simp only [efHintikkaFormula, BoundedFormula.quantifierRank_inf,
      BoundedFormula.quantifierRank_all, max_le_iff]
    refine ⟨⟨(quantifierRank_efAtomConj p).trans (Nat.zero_le _),
      BoundedFormula.quantifierRank_iInf_le fun s ↦ ?_⟩,
      Nat.succ_le_succ (BoundedFormula.quantifierRank_iSup_le fun s ↦ ?_)⟩
    · cases q s
      · simp
      · rw [Bool.cond_true, BoundedFormula.quantifierRank_ex]
        exact Nat.succ_le_succ (quantifierRank_efHintikkaFormula s)
    · cases q s
      · simp
      · exact quantifierRank_efHintikkaFormula s

private noncomputable def efHintikkaCode :
    ∀ (k : ℕ) {n : ℕ}, (Fin n → M) → EFHintikkaIdx L k n
  | 0, _, a => fun α ↦ propBool ((efAtomToFormula α).Realize Empty.elim a)
  | k + 1, _, a =>
      (fun α ↦ propBool ((efAtomToFormula α).Realize Empty.elim a),
        fun s ↦ propBool (∃ x : M, s = efHintikkaCode k (Fin.snoc a x)))

private theorem realize_efHintikkaCode [Finite (Σ l, L.Relations l)] [Finite L.Constants] :
    ∀ (k : ℕ) {n : ℕ} (a : Fin n → M),
      (efHintikkaFormula (efHintikkaCode (L := L) k a)).Realize Empty.elim a
  | 0, _, a => by
    rw [efHintikkaFormula, realize_efAtomConj]; exact fun α ↦ (propBool_eq_true _).symm
  | k + 1, n, a => by
    have := finite_efHintikkaIdx (L := L) k (n + 1)
    simp only [efHintikkaCode, efHintikkaFormula, BoundedFormula.realize_inf, realize_efAtomConj,
      BoundedFormula.realize_iInf, BoundedFormula.realize_all, BoundedFormula.realize_iSup]
    refine ⟨⟨fun α ↦ (propBool_eq_true _).symm, fun s ↦ ?_⟩, fun x ↦ ?_⟩
    · cases hs : propBool (∃ x : M, s = efHintikkaCode (L := L) k (Fin.snoc a x))
      · simp
      · obtain ⟨x, rfl⟩ := (propBool_eq_true _).mp hs
        rw [Bool.cond_true, BoundedFormula.realize_ex]
        exact ⟨x, realize_efHintikkaCode k (Fin.snoc a x)⟩
    · refine ⟨efHintikkaCode (L := L) k (Fin.snoc a x), ?_⟩
      have hdec : propBool (∃ x' : M,
          efHintikkaCode (L := L) k (Fin.snoc a x) =
            efHintikkaCode (L := L) k (Fin.snoc a x')) = true :=
        (propBool_eq_true _).mpr ⟨x, rfl⟩
      rw [hdec, Bool.cond_true]; exact realize_efHintikkaCode k (Fin.snoc a x)

private theorem efRoundEquiv_of_realize_efHintikkaCode [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] :
    ∀ (k : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      (efHintikkaFormula (efHintikkaCode (L := L) k a)).Realize Empty.elim b →
        L.EFRoundEquiv k a b
  | 0, _, a, b, hb => by
    rw [efRoundEquiv_zero, atomicEquiv_iff_forall_efAtom]
    rw [efHintikkaFormula, realize_efAtomConj] at hb
    exact fun α ↦ (propBool_eq_true _).symm.trans (hb α).symm
  | k + 1, n, a, b, hb => by
    have := finite_efHintikkaIdx (L := L) k (n + 1)
    simp only [efHintikkaCode, efHintikkaFormula, BoundedFormula.realize_inf, realize_efAtomConj,
      BoundedFormula.realize_iInf, BoundedFormula.realize_all, BoundedFormula.realize_iSup] at hb
    rw [efRoundEquiv_succ, atomicEquiv_iff_forall_efAtom]
    refine ⟨fun α ↦ (propBool_eq_true _).symm.trans (hb.1.1 α).symm, fun x ↦ ?_, fun y ↦ ?_⟩
    · have hstep := hb.1.2 (efHintikkaCode (L := L) k (Fin.snoc a x))
      have hdec : propBool (∃ x' : M,
          efHintikkaCode (L := L) k (Fin.snoc a x) =
            efHintikkaCode (L := L) k (Fin.snoc a x')) = true :=
        (propBool_eq_true _).mpr ⟨x, rfl⟩
      rw [hdec, Bool.cond_true, BoundedFormula.realize_ex] at hstep
      obtain ⟨y, hy⟩ := hstep
      exact ⟨y, efRoundEquiv_of_realize_efHintikkaCode k hy⟩
    · obtain ⟨s, hs⟩ := hb.2 y
      cases hq : propBool (∃ x : M, s = efHintikkaCode (L := L) k (Fin.snoc a x))
      · rw [hq, Bool.cond_false] at hs; exact False.elim hs
      · rw [hq, Bool.cond_true] at hs
        obtain ⟨x, rfl⟩ := (propBool_eq_true _).mp hq
        exact ⟨x, efRoundEquiv_of_realize_efHintikkaCode k hs⟩

/-- **Finite-signature Ehrenfeucht–Fraïssé completeness**: over a finite signature without
positive-arity function symbols, `L.BoundedRankEquiv k a b ↔ L.EFRoundEquiv k a b` for arbitrary
(finite or infinite) structures `M` and `N`. -/
theorem boundedRankEquiv_iff_efRoundEquiv_of_finite_signature
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1)))
    [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.BoundedRankEquiv k a b ↔ L.EFRoundEquiv k a b :=
  ⟨fun h ↦ efRoundEquiv_of_realize_efHintikkaCode k <|
      (h (efHintikkaFormula (efHintikkaCode (L := L) k a))
        (quantifierRank_efHintikkaFormula _)).mp (realize_efHintikkaCode k a),
    fun h ↦ h.boundedRankEquiv hfun⟩

/-! #### Finite-structure completeness of `EFRoundEquiv` for arbitrary signatures -/

private theorem atomicEquiv_of_boundedRankEquiv_zero {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BoundedRankEquiv 0 a b) : L.AtomicEquiv a b :=
  ⟨fun R g ↦ by
      simpa only [BoundedFormula.Realize, Function.comp_def, realize_varOrConstTerm] using
        h (BoundedFormula.rel R (varOrConstTerm ∘ g)) le_rfl,
    fun x y ↦ by
      simpa only [BoundedFormula.Realize, realize_varOrConstTerm] using
        h (BoundedFormula.equal (varOrConstTerm x) (varOrConstTerm y)) le_rfl⟩

private theorem exists_boundedSep {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hne : ¬ L.BoundedRankEquiv k a b) :
    ∃ φ : L.BoundedFormula Empty n,
      φ.quantifierRank ≤ k ∧ φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b := by
  rw [boundedRankEquiv_iff] at hne; push Not at hne
  obtain ⟨φ, hrk, ⟨ha, hnb⟩ | ⟨hna, hb⟩⟩ := hne
  · exact ⟨φ, hrk, ha, hnb⟩
  · exact ⟨φ.not, by simpa using hrk, hna, by simpa using hb⟩

private theorem efRoundEquiv_of_boundedRankEquiv_of_finite [Finite M] [Finite N] :
    ∀ (k : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      L.BoundedRankEquiv k a b → L.EFRoundEquiv k a b
  | 0, _, _, _, h => atomicEquiv_of_boundedRankEquiv_zero h
  | k + 1, n, a, b, h => by
    refine ⟨atomicEquiv_of_boundedRankEquiv_zero (h.mono (Nat.zero_le _)), ?_, ?_⟩
    · intro x; by_contra hno; push Not at hno
      have hnot : ∀ y : N, ¬ L.BoundedRankEquiv k (Fin.snoc a x) (Fin.snoc b y) :=
        fun y hy ↦ hno y (efRoundEquiv_of_boundedRankEquiv_of_finite k hy)
      choose ψ hψrk hψa hψb using fun y ↦ exists_boundedSep (hnot y)
      let Φ : L.BoundedFormula Empty (n + 1) := BoundedFormula.iInf ψ
      have hΦrk : Φ.ex.quantifierRank ≤ k + 1 := by
        rw [BoundedFormula.quantifierRank_ex]
        exact Nat.succ_le_succ (BoundedFormula.quantifierRank_iInf_le hψrk)
      have hΦb : Φ.ex.Realize Empty.elim b :=
        (h Φ.ex hΦrk).mp (by
          rw [BoundedFormula.realize_ex]
          exact ⟨x, BoundedFormula.realize_iInf.mpr hψa⟩)
      rw [BoundedFormula.realize_ex] at hΦb
      obtain ⟨y, hy⟩ := hΦb; exact hψb y (BoundedFormula.realize_iInf.mp hy y)
    · intro y; by_contra hno; push Not at hno
      have hnot : ∀ x : M, ¬ L.BoundedRankEquiv k (Fin.snoc a x) (Fin.snoc b y) :=
        fun x hx ↦ hno x (efRoundEquiv_of_boundedRankEquiv_of_finite k hx)
      choose ψ hψrk hψa hψb using fun x ↦ exists_boundedSep (hnot x)
      let Φ : L.BoundedFormula Empty (n + 1) := BoundedFormula.iInf fun x ↦ (ψ x).not
      have hΦrk : Φ.ex.quantifierRank ≤ k + 1 := by
        rw [BoundedFormula.quantifierRank_ex]
        exact Nat.succ_le_succ
          (BoundedFormula.quantifierRank_iInf_le fun x ↦ by simpa using hψrk x)
      have hΦa : Φ.ex.Realize Empty.elim a :=
        (h Φ.ex hΦrk).mpr (by
          rw [BoundedFormula.realize_ex]
          exact ⟨y, BoundedFormula.realize_iInf.mpr fun x ↦ by simpa using hψb x⟩)
      rw [BoundedFormula.realize_ex] at hΦa
      obtain ⟨x, hx⟩ := hΦa; exact (BoundedFormula.realize_iInf.mp hx x) (hψa x)

/-- **Finite-structure Ehrenfeucht–Fraïssé completeness**: over finite structures `M` and `N` in
any language without positive-arity function symbols (without requiring a finite signature),
`L.BoundedRankEquiv k a b ↔ L.EFRoundEquiv k a b`. -/
theorem boundedRankEquiv_iff_efRoundEquiv_of_finite
    (hfun : ∀ m : ℕ, IsEmpty (L.Functions (m + 1))) [Finite M] [Finite N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.BoundedRankEquiv k a b ↔ L.EFRoundEquiv k a b :=
  ⟨efRoundEquiv_of_boundedRankEquiv_of_finite k, fun h ↦ h.boundedRankEquiv hfun⟩

end EFRoundLemmas

end EFRound

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private theorem enatCard_top_subtype_fin (m : ℕ) :
    @ENat.card {x : Fin m //
      @CountingBoundedFormula.Realize Language.empty Empty (Fin m) Language.emptyStructure 1
        CountingBoundedFormula.top Empty.elim (Fin.snoc Fin.elim0 x)} = (m : ℕ∞) := by
  let _ : Language.empty.Structure (Fin m) := Language.emptyStructure
  have hc : ENat.card {x : Fin m // CountingBoundedFormula.top.Realize (L := Language.empty)
      Empty.elim (Fin.snoc Fin.elim0 x)} = ENat.card (Fin m) :=
    ENat.card_congr
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, CountingBoundedFormula.realize_top _ _⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hc, ENat.card_eq_coe_natCard, Nat.card_fin]

/-- Over the empty language, `Fin 2` and `Fin 3` are `1`-round Ehrenfeucht–Fraïssé equivalent. -/
theorem finTwo_efRoundEquiv_one_finThree :
    @EFRoundEquiv Language.empty (Fin 2) (Fin 3)
      Language.emptyStructure Language.emptyStructure 1 0 Fin.elim0 Fin.elim0 := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.empty.Structure (Fin 3) := Language.emptyStructure
  have hat1 : ∀ (a : Fin 1 → Fin 2) (b : Fin 1 → Fin 3), Language.empty.AtomicEquiv a b := by
    intro a b
    refine ⟨fun R _ ↦ Empty.elim R, fun x y ↦ ?_⟩
    rcases x with i | c
    · rcases y with j | c'
      · have hij : i = j := Subsingleton.elim i j; subst hij; simp
      · exact Empty.elim c'
    · exact Empty.elim c
  rw [efRoundEquiv_succ]
  refine ⟨⟨fun R _ ↦ Empty.elim R, fun x _ ↦ by
      rcases x with i | c
      · exact i.elim0
      · exact Empty.elim c⟩,
    fun _ ↦ ⟨0, hat1 _ _⟩, fun _ ↦ ⟨0, hat1 _ _⟩⟩

/-- Over the empty language, `Fin 2` and `Fin 3` are separated at quantifier rank `1` in counting
first-order logic (`∃_{≥ 3} x. ⊤`), separating `#FO_1` from `FO_1`. -/
theorem not_finTwo_countingRankEquiv_one_finThree :
    ¬ @CountingRankEquiv Language.empty (Fin 2) (Fin 3)
      Language.emptyStructure Language.emptyStructure 1 0 Fin.elim0 Fin.elim0 := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.empty.Structure (Fin 3) := Language.emptyStructure
  intro h
  let φ : Language.empty.CountingSentence :=
    CountingBoundedFormula.existsGe 3 CountingBoundedFormula.top
  have h3 : φ.Realize Empty.elim (Fin.elim0 : Fin 0 → Fin 3) := by
    rw [CountingBoundedFormula.realize_existsGe, enatCard_top_subtype_fin 3]
  have h2 : φ.Realize Empty.elim (Fin.elim0 : Fin 0 → Fin 2) := (h φ (by simp [φ])).mpr h3
  rw [CountingBoundedFormula.realize_existsGe, enatCard_top_subtype_fin 2] at h2
  exact absurd (Nat.cast_le.mp h2) (by decide)

end Witnesses

end FirstOrder.Language
