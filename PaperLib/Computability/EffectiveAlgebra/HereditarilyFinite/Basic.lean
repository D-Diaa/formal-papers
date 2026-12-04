module

public import PaperLib.ModelTheory.Arithmetic.PeanoTheory
public import Mathlib.Data.Finset.Basic
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics

import Mathlib.Tactic.FinCases

/-!
# Hereditarily Finite Sets over a First-Order Structure: Carrier, Language, and $\Sigma$-Hierarchy

This module builds the foundational theory of the hereditarily finite superstructure
$\mathbb{HF}(M)$ over an arbitrary first-order structure `(L : Language) (M : Type u)
[L.Structure M]` under standard Lean axioms: pre-trees and the extensional quotient `HFSet M`,
the superstructure language `Language.hf L` and its canonical structure on `HFSet M`, and the
syntactic hierarchy of $\Delta_0$- and $\Sigma$-formulas with realization and closure laws.

Semantic $\Sigma$-definability and closure laws are developed in
`PaperLib.Computability.EffectiveAlgebra.HereditarilyFinite.Definability`.

## Main definitions

- `PaperLib.FirstOrder.HFTree`, `PaperLib.FirstOrder.HFTree.size`,
  `PaperLib.FirstOrder.HFTree.Equiv`, `PaperLib.FirstOrder.HFTree.setoid`,
  `PaperLib.FirstOrder.HFTree.Mem`: pre-trees over a urelement carrier, structural size,
  extensional equivalence, and pre-tree membership.
- `PaperLib.FirstOrder.HFSet`, `PaperLib.FirstOrder.HFSet.mk`, `PaperLib.FirstOrder.HFSet.atom`,
  `PaperLib.FirstOrder.HFSet.isAtom`, `PaperLib.FirstOrder.HFSet.isSet`,
  `PaperLib.FirstOrder.HFSet.empty`, `PaperLib.FirstOrder.HFSet.insert`,
  `PaperLib.FirstOrder.HFSet.singleton`, `PaperLib.FirstOrder.HFSet.mem`,
  `PaperLib.FirstOrder.HFSet.memFinset`, `PaperLib.FirstOrder.HFSet.upair`,
  `PaperLib.FirstOrder.HFSet.pair`, `PaperLib.FirstOrder.HFSet.ofList`,
  `PaperLib.FirstOrder.HFSet.nat`, `PaperLib.FirstOrder.HFSet.isNat`: the superstructure
  $\mathbb{HF}(M)$, set operations, Kuratowski pairing, list coding, and von Neumann ordinals.
- `PaperLib.FirstOrder.HFFunc`, `PaperLib.FirstOrder.HFRel`, `PaperLib.FirstOrder.Language.hf`,
  `PaperLib.FirstOrder.Language.hf.toHF`, `PaperLib.FirstOrder.HFSet.instStructureHF`:
  superstructure language and canonical structure on $\mathbb{HF}(M)$.
- `PaperLib.FirstOrder.Language.BoundedFormula.hfAllMem`,
  `PaperLib.FirstOrder.Language.BoundedFormula.hfExMem`,
  `PaperLib.FirstOrder.Language.BoundedFormula.IsHFDelta0`,
  `PaperLib.FirstOrder.Language.BoundedFormula.IsHFSigma`: bounded quantifiers and syntactic
  $\Delta_0$- and $\Sigma$-formulas.

## Main results

- `PaperLib.FirstOrder.HFSet.ext`, `PaperLib.FirstOrder.HFSet.mem_memFinset`,
  `PaperLib.FirstOrder.HFSet.wf_mem`, `PaperLib.FirstOrder.HFSet.mem_induction`: set
  extensionality, finiteness of member sets, and well-foundedness of membership.
- `PaperLib.FirstOrder.HFSet.pair_inj`, `PaperLib.FirstOrder.HFSet.ofList_inj`,
  `PaperLib.FirstOrder.HFSet.nat_mem_nat_iff`, `PaperLib.FirstOrder.HFSet.nat_inj`: injectivity
  of coding constructors and order correspondence for finite ordinals.
- `PaperLib.FirstOrder.HFSet.funMap_liftFunc_atom`,
  `PaperLib.FirstOrder.HFSet.funMap_liftFunc_of_not_isAtom`,
  `PaperLib.FirstOrder.HFSet.relMap_liftRel_atom`,
  `PaperLib.FirstOrder.HFSet.realize_onTerm_atom`: symbol and term evaluation on $\mathbb{HF}(M)$.
- `PaperLib.FirstOrder.Language.BoundedFormula.realize_hfAllMem`,
  `PaperLib.FirstOrder.Language.BoundedFormula.realize_hfExMem`,
  `PaperLib.FirstOrder.Language.BoundedFormula.IsHFDelta0.relabel`,
  `PaperLib.FirstOrder.Language.BoundedFormula.IsHFSigma.relabel`,
  `PaperLib.FirstOrder.Language.BoundedFormula.IsHFDelta0.substBound`,
  `PaperLib.FirstOrder.Language.BoundedFormula.IsHFSigma.substBound`,
  `PaperLib.FirstOrder.Language.BoundedFormula.IsHFDelta0.subst`,
  `PaperLib.FirstOrder.Language.BoundedFormula.IsHFSigma.subst`: realization and syntactic closure
  of the $\Delta_0$/$\Sigma$ hierarchy.

## References

- Jon Barwise, *Admissible Sets and Structures*, Perspectives in Mathematical Logic, Springer,
  1975, DOI: 10.1007/978-3-662-11035-5.
- Yuri L. Ershov, *Definability and Computability*, Siberian School of Algebra and Logic,
  Consultants Bureau / Springer, 1996.
- S. Świerczkowski, *Finite sets and Gödel's incompleteness theorems*, Dissertationes Mathematicae
  422 (2003), DOI: 10.4064/dm422-0-1.
- Lawrence C. Paulson, *A machine-assisted proof of Gödel's incompleteness theorems for the
  theory of hereditarily finite sets*, The Review of Symbolic Logic 7 (2014), 484–498,
  DOI: 10.1017/s1755020314000112.
-/

public section

namespace PaperLib.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language

universe u v w

/-! ### 1. Pre-trees, Extensional Equivalence, and `HFSet M` -/

section Carrier

/-- Pre-trees over a urelement carrier `M`: either an urelement `atom a` or a finite list of
child pre-trees representing a set. -/
inductive HFTree (M : Type u) : Type u
  /-- An urelement (atom) `a : M`. -/
  | atom (a : M) : HFTree M
  /-- A finite set node formed from a finite list of element pre-trees. -/
  | set (elems : List (HFTree M)) : HFTree M

namespace HFTree

/-- Structural tree size of an `HFTree M`, strictly decreasing on list elements. -/
@[expose] def size {M : Type u} : HFTree M → ℕ
  | .atom _ => 1
  | .set elems => 1 + listSize elems
where
  /-- Total structural tree size across a list of child pre-trees. -/
  listSize : List (HFTree M) → ℕ
    | [] => 0
    | x :: xs => size x + listSize xs

/-- Structural size of `HFTree.atom a` is `1`. -/
@[simp, grind =] theorem size_atom {M : Type u} (a : M) : (atom a).size = 1 := rfl

private lemma listSize_eq_sum {M : Type u} (elems : List (HFTree M)) :
    size.listSize elems = (elems.map size).sum := by
  induction elems with
  | nil => rfl
  | cons x xs ih => simp [size.listSize, ih]

/-- Structural size of `HFTree.set elems`. -/
@[simp, grind =] theorem size_set {M : Type u} (elems : List (HFTree M)) :
    (set elems).size = 1 + (elems.map size).sum := by
  change 1 + size.listSize elems = 1 + (elems.map size).sum
  rw [listSize_eq_sum]

/-- Every element in `elems` has strictly smaller `size` than `set elems`. -/
theorem size_lt_size_set {M : Type u} {x : HFTree M} {elems : List (HFTree M)}
    (hx : x ∈ elems) : x.size < (set elems).size := by
  have hle : x.size ≤ (elems.map size).sum := by
    induction elems with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)
  rw [size_set]
  omega

/-- Extensional equivalence on pre-trees `HFTree M`, defined by well-founded recursion on tree
size: atoms agree iff equal in `M`, and sets agree iff every element on each side is equivalent
to one on the other side. -/
@[expose] def Equiv {M : Type u} (x y : HFTree M) : Prop :=
  match x, y with
  | .atom a, .atom b => a = b
  | .set xs, .set ys =>
      (∀ t : {t : HFTree M // t ∈ xs}, ∃ u : {u : HFTree M // u ∈ ys}, Equiv t.1 u.1) ∧
        (∀ u : {u : HFTree M // u ∈ ys}, ∃ t : {t : HFTree M // t ∈ xs}, Equiv t.1 u.1)
  | .atom _, .set _ => False
  | .set _, .atom _ => False
termination_by x.size + y.size
decreasing_by
  · have ht := size_lt_size_set t.2
    have hu := size_lt_size_set u.2
    omega
  · have ht := size_lt_size_set t.2
    have hu := size_lt_size_set u.2
    omega

/-- Extensional equivalence on two `atom` nodes is equality in `M`. -/
@[simp, grind =] theorem equiv_atom_atom {M : Type u} (a b : M) :
    Equiv (.atom a) (.atom b) ↔ a = b := by
  rw [Equiv]

/-- Extensional equivalence on two `set` nodes is mutual elementwise equivalence. -/
@[grind =] theorem equiv_set_set {M : Type u} (xs ys : List (HFTree M)) :
    Equiv (.set xs) (.set ys) ↔
      (∀ x ∈ xs, ∃ y ∈ ys, Equiv x y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, Equiv x y) := by
  rw [Equiv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨⟨u, hu⟩, hxu⟩ := h1 ⟨x, hx⟩
      exact ⟨u, hu, hxu⟩
    · obtain ⟨⟨t, ht⟩, hty⟩ := h2 ⟨y, hy⟩
      exact ⟨t, ht, hty⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨u, hu, hxu⟩ := h1 x hx
      exact ⟨⟨u, hu⟩, hxu⟩
    · obtain ⟨t, ht, hty⟩ := h2 y hy
      exact ⟨⟨t, ht⟩, hty⟩

/-- An `atom` node is never equivalent to a `set` node. -/
@[simp] theorem not_equiv_atom_set {M : Type u} (a : M) (ys : List (HFTree M)) :
    ¬ Equiv (.atom a) (.set ys) := by
  rw [Equiv]; exact id

/-- A `set` node is never equivalent to an `atom` node. -/
@[simp] theorem not_equiv_set_atom {M : Type u} (xs : List (HFTree M)) (b : M) :
    ¬ Equiv (.set xs) (.atom b) := by
  rw [Equiv]; exact id

/-- Reflexivity of `HFTree.Equiv`. -/
theorem Equiv.refl {M : Type u} (x : HFTree M) : Equiv x x := by
  match x with
  | .atom a => exact (equiv_atom_atom a a).mpr rfl
  | .set xs =>
    refine (equiv_set_set xs xs).mpr ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hlt : t.size < (set xs).size := size_lt_size_set ht
      rw [size_set] at hlt
      exact ⟨t, ht, Equiv.refl t⟩
    · have hlt : t.size < (set xs).size := size_lt_size_set ht
      rw [size_set] at hlt
      exact ⟨t, ht, Equiv.refl t⟩
termination_by x.size
decreasing_by
  · exact hlt
  · exact hlt

/-- Symmetry of `HFTree.Equiv`. -/
theorem Equiv.symm {M : Type u} {x y : HFTree M} (h : Equiv x y) : Equiv y x := by
  match x, y with
  | .atom a, .atom b => exact (equiv_atom_atom b a).mpr ((equiv_atom_atom a b).mp h).symm
  | .atom a, .set ys => exact ((not_equiv_atom_set a ys) h).elim
  | .set xs, .atom b => exact ((not_equiv_set_atom xs b) h).elim
  | .set xs, .set ys =>
    obtain ⟨hxy, hyx⟩ := (equiv_set_set xs ys).mp h
    refine (equiv_set_set ys xs).mpr ⟨fun u hu ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨t, ht, htu⟩ := hyx u hu
      have hlt : t.size + u.size < (set xs).size + (set ys).size :=
        Nat.add_lt_add (size_lt_size_set ht) (size_lt_size_set hu)
      rw [size_set, size_set] at hlt
      exact ⟨t, ht, Equiv.symm htu⟩
    · obtain ⟨u, hu, htu⟩ := hxy t ht
      have hlt : t.size + u.size < (set xs).size + (set ys).size :=
        Nat.add_lt_add (size_lt_size_set ht) (size_lt_size_set hu)
      rw [size_set, size_set] at hlt
      exact ⟨u, hu, Equiv.symm htu⟩
termination_by x.size + y.size
decreasing_by
  · exact hlt
  · exact hlt

/-- Transitivity of `HFTree.Equiv`. -/
theorem Equiv.trans {M : Type u} {x y z : HFTree M} (hxy : Equiv x y) (hyz : Equiv y z) :
    Equiv x z := by
  match x, y, z with
  | .atom a, .atom b, .atom c =>
    exact (equiv_atom_atom a c).mpr
      (((equiv_atom_atom a b).mp hxy).trans ((equiv_atom_atom b c).mp hyz))
  | .atom _, .atom b, .set zs => exact ((not_equiv_atom_set b zs) hyz).elim
  | .atom a, .set ys, _ => exact ((not_equiv_atom_set a ys) hxy).elim
  | .set xs, .atom b, _ => exact ((not_equiv_set_atom xs b) hxy).elim
  | .set _, .set ys, .atom c => exact ((not_equiv_set_atom ys c) hyz).elim
  | .set xs, .set ys, .set zs =>
    obtain ⟨h1, h2⟩ := (equiv_set_set xs ys).mp hxy
    obtain ⟨h3, h4⟩ := (equiv_set_set ys zs).mp hyz
    refine (equiv_set_set xs zs).mpr ⟨fun t ht ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨u, hu, htu⟩ := h1 t ht
      obtain ⟨w, hw, huw⟩ := h3 u hu
      have hlt : t.size + u.size + w.size < (set xs).size + (set ys).size + (set zs).size := by
        have ht' := size_lt_size_set ht
        have hu' := size_lt_size_set hu
        have hw' := size_lt_size_set hw
        omega
      rw [size_set, size_set, size_set] at hlt
      exact ⟨w, hw, Equiv.trans htu huw⟩
    · obtain ⟨u, hu, huw⟩ := h4 w hw
      obtain ⟨t, ht, htu⟩ := h2 u hu
      have hlt : t.size + u.size + w.size < (set xs).size + (set ys).size + (set zs).size := by
        have ht' := size_lt_size_set ht
        have hu' := size_lt_size_set hu
        have hw' := size_lt_size_set hw
        omega
      rw [size_set, size_set, size_set] at hlt
      exact ⟨t, ht, Equiv.trans htu huw⟩
termination_by x.size + y.size + z.size
decreasing_by
  · exact hlt
  · exact hlt

/-- Canonical extensional `Setoid` on pre-trees `HFTree M`. -/
instance setoid (M : Type u) : Setoid (HFTree M) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

@[simp] theorem equiv_iff_setoid {M : Type u} {x y : HFTree M} : (x ≈ y) ↔ Equiv x y := Iff.rfl

/-- Pre-tree membership: `x` belongs to `t` iff `t` is a set node containing a pre-tree
extensionally equivalent to `x`. -/
@[expose] def Mem {M : Type u} (t x : HFTree M) : Prop :=
  match t with
  | .atom _ => False
  | .set elems => ∃ y ∈ elems, Equiv x y

/-- Pre-tree membership in an atom is always false. -/
@[simp] theorem mem_atom {M : Type u} (x : HFTree M) (a : M) : ¬ Mem (.atom a) x := id

/-- Pre-tree membership in a set node holds iff `x` is equivalent to some list element. -/
theorem mem_set {M : Type u} (x : HFTree M) (elems : List (HFTree M)) :
    Mem (.set elems) x ↔ ∃ y ∈ elems, Equiv x y := Iff.rfl

theorem mem_congr {M : Type u} {x₁ x₂ t₁ t₂ : HFTree M} (hx : Equiv x₁ x₂) (ht : Equiv t₁ t₂) :
    Mem t₁ x₁ ↔ Mem t₂ x₂ := by
  cases t₁ with
  | atom a =>
    cases t₂ with
    | atom b => simp
    | set ys => exact (not_equiv_atom_set a ys ht).elim
  | set xs =>
    cases t₂ with
    | atom b => exact (not_equiv_set_atom xs b ht).elim
    | set ys =>
      obtain ⟨hxy, hyx⟩ := (equiv_set_set xs ys).mp ht
      constructor
      · rintro ⟨u, hu, h1⟩
        obtain ⟨v, hv, huv⟩ := hxy u hu
        exact ⟨v, hv, (hx.symm.trans h1).trans huv⟩
      · rintro ⟨v, hv, h2⟩
        obtain ⟨u, hu, huv⟩ := hyx v hv
        exact ⟨u, hu, (hx.trans h2).trans huv.symm⟩

end HFTree

/-- The superstructure $\mathbb{HF}(M)$ of hereditarily finite sets with urelements from `M`,
constructed as the quotient of `HFTree M` by extensional equivalence. -/
@[expose] def HFSet (M : Type u) : Type u := Quotient (HFTree.setoid M)

namespace HFSet

/-- Canonical quotient map `HFTree M → HFSet M`. -/
@[expose] def mk {M : Type u} (t : HFTree M) : HFSet M := Quotient.mk (HFTree.setoid M) t

/-- Definitional unfolding of `HFSet.mk`. -/
theorem mk_def {M : Type u} (t : HFTree M) : mk t = Quotient.mk (HFTree.setoid M) t := rfl

@[simp] theorem mk_eq_mk {M : Type u} {s t : HFTree M} : mk s = mk t ↔ HFTree.Equiv s t :=
  Quotient.eq (r := HFTree.setoid M)

/-- Embedding of urelements `M` into `HFSet M`. -/
@[expose] def atom {M : Type u} : M ↪ HFSet M where
  toFun a := mk (.atom a)
  inj' a b h := (HFTree.equiv_atom_atom a b).mp (mk_eq_mk.mp h)

/-- Definitional unfolding of `HFSet.atom`. -/
theorem atom_def {M : Type u} (a : M) : atom a = mk (.atom a) := rfl

/-- Injectivity of the urelement embedding `HFSet.atom`. -/
@[grind =] theorem atom_inj {M : Type u} {a b : M} : atom a = atom b ↔ a = b :=
  atom.injective.eq_iff

/-- Urelement predicate on `HFSet M`: true precisely on elements in `Set.range HFSet.atom`. -/
@[expose] def isAtom {M : Type u} : HFSet M → Prop :=
  Quotient.lift (fun t ↦ match t with | .atom _ => True | .set _ => False) fun s t h ↦ by
    cases s <;> cases t
    · rfl
    · exact (HFTree.not_equiv_atom_set _ _ h).elim
    · exact (HFTree.not_equiv_set_atom _ _ h).elim
    · rfl

/-- Set predicate on `HFSet M`: true precisely on elements represented by `HFTree.set`. -/
@[expose] def isSet {M : Type u} : HFSet M → Prop :=
  Quotient.lift (fun t ↦ match t with | .atom _ => False | .set _ => True) fun s t h ↦ by
    cases s <;> cases t
    · rfl
    · exact (HFTree.not_equiv_atom_set _ _ h).elim
    · exact (HFTree.not_equiv_set_atom _ _ h).elim
    · rfl

/-- An atom node satisfies `HFSet.isAtom`. -/
@[simp] theorem isAtom_atom {M : Type u} (a : M) : (atom a).isAtom := by
  rw [atom_def]; trivial

/-- A set node does not satisfy `HFSet.isAtom`. -/
@[simp] theorem not_isAtom_mk_set {M : Type u} (xs : List (HFTree M)) : ¬ (mk (.set xs)).isAtom :=
  fun h ↦ h

/-- An atom node does not satisfy `HFSet.isSet`. -/
@[simp] theorem not_isSet_atom {M : Type u} (a : M) : ¬ (atom a).isSet := by
  rw [atom_def]; exact fun h ↦ h

/-- A set node satisfies `HFSet.isSet`. -/
@[simp] theorem isSet_mk_set {M : Type u} (xs : List (HFTree M)) : (mk (.set xs)).isSet :=
  trivial

/-- Equivalence between `HFSet.isAtom x` and `∃ a, atom a = x`. -/
theorem isAtom_iff_exists_atom {M : Type u} {x : HFSet M} :
    x.isAtom ↔ ∃ a : M, atom a = x := by
  induction x using Quotient.ind with
  | _ t =>
    cases t with
    | atom a =>
      refine ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ ?_⟩
      change (mk (.atom a)).isAtom; exact isAtom_atom a
    | set xs =>
      refine ⟨fun h ↦ False.elim h, fun ⟨a, ha⟩ ↦ ?_⟩
      change atom a = mk (.set xs) at ha
      rw [atom_def, mk_eq_mk] at ha
      exact (HFTree.not_equiv_atom_set a xs ha).elim

/-- Complementary relation between `isSet` and `isAtom`. -/
@[simp, grind =] theorem not_isAtom_iff_isSet {M : Type u} {x : HFSet M} :
    ¬ x.isAtom ↔ x.isSet := by
  induction x using Quotient.ind with
  | _ t => cases t <;> simp [isAtom, isSet]

/-- Complementary relation between `isSet` and `isAtom`. -/
@[simp, grind =] theorem not_isSet_iff_isAtom {M : Type u} {x : HFSet M} :
    ¬ x.isSet ↔ x.isAtom := by
  rw [← not_isAtom_iff_isSet, Classical.not_not]

/-- Every element of `HFSet M` is either an urelement or a set. -/
theorem isAtom_or_isSet {M : Type u} (x : HFSet M) : x.isAtom ∨ x.isSet := by
  rw [← not_isAtom_iff_isSet]; exact em _

/-- Empty set `∅` in `HFSet M`. -/
@[expose] def empty {M : Type u} : HFSet M := mk (.set [])

instance instEmptyCollection {M : Type u} : EmptyCollection (HFSet M) := ⟨empty⟩

/-- Definitional unfolding of `(∅ : HFSet M)`. -/
theorem empty_def {M : Type u} : (∅ : HFSet M) = mk (.set []) := rfl

/-- The empty set is a set, not an urelement. -/
@[simp] theorem isSet_empty {M : Type u} : (∅ : HFSet M).isSet := trivial

/-- The empty set is not an urelement. -/
@[simp] theorem not_isAtom_empty {M : Type u} : ¬ (∅ : HFSet M).isAtom := fun h ↦ h

/-- The empty set is distinct from every urelement. -/
@[simp] theorem empty_ne_atom {M : Type u} (a : M) : (∅ : HFSet M) ≠ atom a := by
  intro h; have := congrArg isSet h; simp at this

/-- Every urelement is distinct from the empty set. -/
@[simp] theorem atom_ne_empty {M : Type u} (a : M) : atom a ≠ (∅ : HFSet M) :=
  (empty_ne_atom a).symm

/-- Element insertion `insert x s` on `HFSet M`: inserts `x` into a set `s`, and sends
urelements to the singleton `{x}` so `insert` is total and well-defined on the quotient. -/
@[expose] def insert {M : Type u} : HFSet M → HFSet M → HFSet M :=
  Quotient.lift₂
    (fun x t ↦ match t with
      | .atom _ => mk (.set [x])
      | .set ys => mk (.set (x :: ys)))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      cases y₁ with
      | atom a =>
        cases y₂ with
        | atom b =>
          refine Quotient.sound ((HFTree.equiv_set_set [x₁] [x₂]).mpr
            ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩)
          · simp only [List.mem_singleton] at hu
            subst hu
            exact ⟨x₂, List.mem_singleton.mpr rfl, hx⟩
          · simp only [List.mem_singleton] at hv
            subst hv
            exact ⟨x₁, List.mem_singleton.mpr rfl, hx⟩
        | set ys => exact (HFTree.not_equiv_atom_set a ys hy).elim
      | set xs =>
        cases y₂ with
        | atom b => exact (HFTree.not_equiv_set_atom xs b hy).elim
        | set ys =>
          obtain ⟨hxy, hyx⟩ := (HFTree.equiv_set_set xs ys).mp hy
          refine Quotient.sound ((HFTree.equiv_set_set (x₁ :: xs) (x₂ :: ys)).mpr
            ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩)
          · rcases List.mem_cons.mp hu with rfl | hu'
            · exact ⟨x₂, List.mem_cons_self, hx⟩
            · obtain ⟨v, hv, huv⟩ := hxy u hu'
              exact ⟨v, List.mem_cons_of_mem _ hv, huv⟩
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact ⟨x₁, List.mem_cons_self, hx⟩
            · obtain ⟨u, hu, huv⟩ := hyx v hv'
              exact ⟨u, List.mem_cons_of_mem _ hu, huv⟩)

instance instInsert {M : Type u} : Insert (HFSet M) (HFSet M) := ⟨insert⟩

/-- Singleton set `{x}` in `HFSet M`. -/
@[expose] def singleton {M : Type u} (x : HFSet M) : HFSet M := insert x ∅

instance instSingleton {M : Type u} : Singleton (HFSet M) (HFSet M) := ⟨singleton⟩

/-- Definitional unfolding of `HFSet.insert` on pre-tree representatives. -/
@[simp] theorem insert_mk_set {M : Type u} (x : HFTree M) (xs : List (HFTree M)) :
    insert (mk x) (mk (.set xs)) = mk (.set (x :: xs)) := rfl

/-- `insert x (atom a)` produces the singleton `{x}`. -/
@[simp] theorem insert_atom {M : Type u} (x : HFTree M) (a : M) :
    insert (mk x) (atom a) = mk (.set [x]) := by
  rw [atom_def]; rfl

/-- `insert x s` is always a set. -/
@[simp] theorem isSet_insert {M : Type u} (x s : HFSet M) : (insert x s).isSet := by
  induction x using Quotient.ind with
  | _ tx =>
    induction s using Quotient.ind with
    | _ ts =>
      cases ts with
      | atom a => change (mk (.set [tx])).isSet; exact isSet_mk_set [tx]
      | set ys => change (mk (.set (tx :: ys))).isSet; exact isSet_mk_set (tx :: ys)

/-- Set membership `x ∈ s` on `HFSet M`. Atoms have no elements. -/
@[expose] def mem {M : Type u} (s x : HFSet M) : Prop :=
  Quotient.lift₂ HFTree.Mem
    (fun _ _ _ _ ht hx ↦ propext (HFTree.mem_congr hx ht)) s x

instance instMembership {M : Type u} : Membership (HFSet M) (HFSet M) := ⟨mem⟩

/-- Membership in an `HFSet` coincides with `HFSet.mem`. -/
theorem mem_def {M : Type u} (x s : HFSet M) : (x ∈ s) = mem s x := rfl

/-- On pre-tree representatives, `mk x ∈ mk t` iff `HFTree.Mem t x`. -/
@[simp] theorem mem_mk_iff {M : Type u} {x t : HFTree M} :
    mk x ∈ mk t ↔ HFTree.Mem t x := Iff.rfl

/-- No element belongs to the empty set `∅`. -/
@[simp] theorem notMem_empty {M : Type u} (x : HFSet M) : x ∉ (∅ : HFSet M) := by
  induction x using Quotient.ind with
  | _ tx =>
    change ¬ HFTree.Mem (.set []) tx
    simp [HFTree.mem_set]

/-- No element belongs to an urelement `atom a`. -/
@[simp] theorem notMem_atom {M : Type u} (x : HFSet M) (a : M) : x ∉ atom a := by
  induction x using Quotient.ind with
  | _ tx =>
    rw [atom_def]
    change ¬ HFTree.Mem (.atom a) tx
    exact HFTree.mem_atom tx a

/-- Membership in `insert a s` holds iff `x = a` or (`s.isSet` and `x ∈ s`). -/
@[simp, grind =] theorem mem_insert_iff {M : Type u} (x a s : HFSet M) :
    x ∈ insert a s ↔ x = a ∨ (s.isSet ∧ x ∈ s) := by
  induction x using Quotient.ind with
  | _ tx =>
    induction a using Quotient.ind with
    | _ ta =>
      induction s using Quotient.ind with
      | _ ts =>
        cases ts with
        | atom b =>
          change HFTree.Mem (.set [ta]) tx ↔ mk tx = mk ta ∨
            ((mk (.atom b)).isSet ∧ HFTree.Mem (.atom b) tx)
          simp only [HFTree.mem_set, List.mem_singleton, exists_eq_left,
            HFTree.mem_atom, and_false, or_false]
          exact mk_eq_mk.symm
        | set ys =>
          change HFTree.Mem (.set (ta :: ys)) tx ↔ mk tx = mk ta ∨
            ((mk (.set ys)).isSet ∧ HFTree.Mem (.set ys) tx)
          simp only [HFTree.mem_set, List.mem_cons, exists_eq_or_imp,
            isSet_mk_set, true_and]
          rw [mk_eq_mk]

/-- When `s` is a set, `x ∈ insert a s ↔ x = a ∨ x ∈ s`. -/
theorem mem_insert_of_isSet {M : Type u} {x a s : HFSet M} (hs : s.isSet) :
    x ∈ insert a s ↔ x = a ∨ x ∈ s := by
  simp [hs]

/-- Characterization of membership in a singleton `{a}`. -/
@[simp, grind =] theorem mem_singleton_iff {M : Type u} (x a : HFSet M) :
    x ∈ ({a} : HFSet M) ↔ x = a := by
  change x ∈ insert a ∅ ↔ x = a
  simp

/-- Singleton `{a}` is always a set. -/
@[simp] theorem isSet_singleton {M : Type u} (a : HFSet M) : ({a} : HFSet M).isSet :=
  isSet_insert a ∅

/-- Extensionality for sets in `HFSet M`: two elements satisfying `isSet` are equal iff they
have the same members. -/
theorem ext {M : Type u} {s t : HFSet M} (hs : s.isSet) (ht : t.isSet)
    (h : ∀ x : HFSet M, x ∈ s ↔ x ∈ t) : s = t := by
  induction s using Quotient.ind with
  | _ ts =>
    induction t using Quotient.ind with
    | _ tt =>
      cases ts with
      | atom a =>
        have ha : (atom a).isSet := hs
        exact (not_isSet_atom a ha).elim
      | set xs =>
        cases tt with
        | atom b =>
          have hb : (atom b).isSet := ht
          exact (not_isSet_atom b hb).elim
        | set ys =>
          apply Quotient.sound
          refine (HFTree.equiv_set_set xs ys).mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · exact (h (mk x)).mp ⟨x, hx, HFTree.Equiv.refl x⟩
          · obtain ⟨x, hx, hyx⟩ := (h (mk y)).mpr ⟨y, hy, HFTree.Equiv.refl y⟩
            exact ⟨x, hx, hyx.symm⟩

/-- Extensional equivalence form for sets in `HFSet M`. -/
theorem ext_iff {M : Type u} {s t : HFSet M} (hs : s.isSet) (ht : t.isSet) :
    s = t ↔ ∀ x : HFSet M, x ∈ s ↔ x ∈ t :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, ext hs ht⟩

/-- Unordered pair `{a, b}` in `HFSet M`. -/
@[expose] def upair {M : Type u} (a b : HFSet M) : HFSet M := insert a (insert b ∅)

/-- `{a, b}` is always a set. -/
@[simp] theorem isSet_upair {M : Type u} (a b : HFSet M) : (upair a b).isSet :=
  isSet_insert a _

/-- Membership in an unordered pair `{a, b}`. -/
@[simp, grind =] theorem mem_upair_iff {M : Type u} (x a b : HFSet M) :
    x ∈ upair a b ↔ x = a ∨ x = b := by
  simp [upair]

/-- Every element of `HFSet M` induces a finite set (`Finset (HFSet M)`) of its members
(empty on urelements). -/
noncomputable def memFinset {M : Type u} (s : HFSet M) : Finset (HFSet M) :=
  let _ := Classical.propDecidable
  s.liftOn (fun t ↦ match t with
    | .atom _ => ∅
    | .set elems => (elems.map mk).toFinset)
    (fun s t h ↦ by
      cases s with
      | atom a =>
        cases t with
        | atom b => rfl
        | set ys => exact (HFTree.not_equiv_atom_set a ys h).elim
      | set xs =>
        cases t with
        | atom b => exact (HFTree.not_equiv_set_atom xs b h).elim
        | set ys =>
          obtain ⟨hxy, hyx⟩ := (HFTree.equiv_set_set xs ys).mp h
          ext z
          simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨y, hy, hxy'⟩ := hxy x hx
            exact ⟨y, hy, Quotient.sound hxy'.symm⟩
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨x, hx, hyx'⟩ := hyx y hy
            exact ⟨x, hx, Quotient.sound hyx'⟩)

/-- Membership in `s.memFinset` coincides with membership `x ∈ s`. -/
@[simp, grind =] theorem mem_memFinset {M : Type u} {x s : HFSet M} :
    x ∈ s.memFinset ↔ x ∈ s := by
  classical
  induction x using Quotient.ind with
  | _ tx =>
    induction s using Quotient.ind with
    | _ ts =>
      cases ts with
      | atom a =>
        change mk tx ∈ (∅ : Finset (HFSet M)) ↔ mk tx ∈ mk (.atom a)
        rw [← atom_def]
        simp
      | set ys =>
        change mk tx ∈ ((ys.map mk).toFinset : Finset (HFSet M)) ↔ mk tx ∈ mk (.set ys)
        simp only [List.mem_toFinset, List.mem_map, mem_mk_iff, HFTree.mem_set]
        constructor
        · rintro ⟨y, hy, heq⟩
          exact ⟨y, hy, mk_eq_mk.mp heq.symm⟩
        · rintro ⟨y, hy, heq⟩
          exact ⟨y, hy, mk_eq_mk.mpr heq.symm⟩

/-- Every element of `HFSet M` has a finite set of members. -/
theorem finite_setOf_mem {M : Type u} (s : HFSet M) : {x : HFSet M | x ∈ s}.Finite := by
  refine (s.memFinset.finite_toSet).subset fun x hx ↦ ?_
  simpa using hx

/-- Minimum tree size among representatives of an `HFSet M`. -/
private noncomputable def treeRank {M : Type u} (x : HFSet M) : ℕ :=
  let _ := Classical.propDecidable
  Nat.find (p := fun n ↦ ∃ t : HFTree M, mk t = x ∧ t.size = n) (by
    induction x using Quotient.ind with
    | _ t => exact ⟨t.size, t, rfl, rfl⟩)

private lemma treeRank_lt_of_mem {M : Type u} {x y : HFSet M} (h : x ∈ y) :
    treeRank x < treeRank y := by
  classical
  let P (u : HFSet M) (n : ℕ) : Prop := ∃ t : HFTree M, mk t = u ∧ t.size = n
  have hex : ∀ u : HFSet M, ∃ n, P u n := fun u ↦ by
    induction u using Quotient.ind with
    | _ t => exact ⟨t.size, t, rfl, rfl⟩
  obtain ⟨ty, hty, hys⟩ := Nat.find_spec (hex y)
  have hys' : ty.size = treeRank y := hys
  rw [← hty] at h
  induction x using Quotient.ind with
  | _ tx =>
    cases ty with
    | atom a =>
      have ha : mk tx ∈ atom a := by rw [atom_def]; exact h
      exact (notMem_atom _ a ha).elim
    | set elems =>
      obtain ⟨z, hz, hxz⟩ := h
      have hmkz : mk z = mk tx := (mk_eq_mk.mpr hxz).symm
      have hzlt : z.size < (HFTree.set elems).size := HFTree.size_lt_size_set hz
      have hmin : treeRank (mk tx) ≤ z.size := Nat.find_min' (hex (mk tx)) ⟨z, hmkz, rfl⟩
      change treeRank (mk tx) < treeRank y
      omega

/-- Membership `(· ∈ ·)` on `HFSet M` is well-founded. -/
theorem wf_mem {M : Type u} : WellFounded (fun x y : HFSet M ↦ x ∈ y) :=
  Subrelation.wf (fun h ↦ treeRank_lt_of_mem h) (measure treeRank).wf

/-- Membership `(· ∈ ·)` is irreflexive on `HFSet M`. -/
theorem mem_irrefl {M : Type u} (x : HFSet M) : x ∉ x :=
  fun h ↦ (WellFounded.irrefl (wf_mem (M := M))).irrefl x h

/-- Membership `(· ∈ ·)` is asymmetric on `HFSet M`. -/
theorem mem_asymm {M : Type u} {x y : HFSet M} (h : x ∈ y) : y ∉ x :=
  (WellFounded.asymm (wf_mem (M := M))).asymm x y h

/-- Well-founded $\in$-induction principle on `HFSet M`. -/
theorem mem_induction {M : Type u} {P : HFSet M → Prop}
    (h : ∀ x, (∀ y ∈ x, P y) → P x) (x : HFSet M) : P x :=
  wf_mem.induction x h

/-- Kuratowski ordered pair `(x, y) := {{x}, {x, y}}` in `HFSet M`. -/
@[expose] def pair {M : Type u} (x y : HFSet M) : HFSet M :=
  upair ({x}) (upair x y)

/-- `HFSet.pair x y` is always a set. -/
@[simp] theorem isSet_pair {M : Type u} (x y : HFSet M) : (pair x y).isSet :=
  isSet_upair _ _

private lemma singleton_eq_upair_iff {M : Type u} {a b c : HFSet M} :
    ({a} : HFSet M) = upair b c ↔ a = b ∧ a = c := by
  constructor
  · intro h
    have hb : b ∈ ({a} : HFSet M) := h ▸ (mem_upair_iff b b c).mpr (Or.inl rfl)
    have hc : c ∈ ({a} : HFSet M) := h ▸ (mem_upair_iff c b c).mpr (Or.inr rfl)
    exact ⟨((mem_singleton_iff b a).mp hb).symm, ((mem_singleton_iff c a).mp hc).symm⟩
  · rintro ⟨rfl, rfl⟩
    apply ext (isSet_singleton a) (isSet_upair a a)
    intro z; simp

private lemma upair_eq_upair_iff {M : Type u} {a b c d : HFSet M} :
    upair a b = upair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ upair c d := h ▸ (mem_upair_iff a a b).mpr (Or.inl rfl)
    have hb : b ∈ upair c d := h ▸ (mem_upair_iff b a b).mpr (Or.inr rfl)
    have hc : c ∈ upair a b := h.symm ▸ (mem_upair_iff c c d).mpr (Or.inl rfl)
    have hd : d ∈ upair a b := h.symm ▸ (mem_upair_iff d c d).mpr (Or.inr rfl)
    rw [mem_upair_iff] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with hb' | hb' <;>
      rcases hc with hc' | hc' <;> rcases hd with hd' | hd' <;>
      first | exact Or.inl ⟨rfl, hb'⟩ | exact Or.inr ⟨rfl, hb'⟩ |
        (subst hb'; simp_all)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply ext (isSet_upair a b) (isSet_upair b a)
      intro z; simp [or_comm]

/-- Injectivity of the Kuratowski ordered pair `HFSet.pair`. -/
@[simp, grind =] theorem pair_inj {M : Type u} {x₁ y₁ x₂ y₂ : HFSet M} :
    pair x₁ y₁ = pair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have heq := upair_eq_upair_iff.mp h
    rcases heq with ⟨hsing, hup⟩ | ⟨h1, h2⟩
    · have hx : x₁ = x₂ := by
        have h' : ({x₂} : HFSet M) = upair x₁ x₁ := hsing.symm.trans (by
          apply ext (isSet_singleton x₁) (isSet_upair x₁ x₁); intro z; simp)
        exact (singleton_eq_upair_iff.mp h').1.symm
      subst hx
      rcases upair_eq_upair_iff.mp hup with ⟨_, hy⟩ | ⟨hxy, hyx⟩
      · exact ⟨rfl, hy⟩
      · subst hxy
        exact ⟨rfl, hyx⟩
    · obtain ⟨hx1, hy1⟩ := singleton_eq_upair_iff.mp h2.symm
      obtain ⟨hx2, hy2⟩ := singleton_eq_upair_iff.mp h1
      exact ⟨hx1.symm, by rw [← hy1, ← hy2, hx1, hx2]⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Finite list encoding in `HFSet M`: `[] ↦ ∅` and `x :: xs ↦ pair x (ofList xs)`. -/
@[expose] def ofList {M : Type u} : List (HFSet M) → HFSet M
  | [] => ∅
  | x :: xs => pair x (ofList xs)

/-- `ofList []` is the empty set `∅`. -/
@[simp] theorem ofList_nil {M : Type u} : (ofList [] : HFSet M) = ∅ := rfl

/-- `ofList (x :: xs)` is the Kuratowski pair `pair x (ofList xs)`. -/
@[simp] theorem ofList_cons {M : Type u} (x : HFSet M) (xs : List (HFSet M)) :
    ofList (x :: xs) = pair x (ofList xs) := rfl

/-- Every list encoding `ofList xs` is a set. -/
@[simp] theorem isSet_ofList {M : Type u} (xs : List (HFSet M)) : (ofList xs).isSet := by
  cases xs <;> simp

private lemma empty_ne_pair {M : Type u} (x y : HFSet M) : (∅ : HFSet M) ≠ pair x y := by
  intro h
  have hmem : ({x} : HFSet M) ∈ (∅ : HFSet M) := h ▸ (mem_upair_iff _ _ _).mpr (Or.inl rfl)
  exact notMem_empty _ hmem

/-- Injectivity of `HFSet.ofList : List (HFSet M) → HFSet M`. -/
@[simp, grind =] theorem ofList_inj {M : Type u} {xs ys : List (HFSet M)} :
    ofList xs = ofList ys ↔ xs = ys := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys' => exact (empty_ne_pair y (ofList ys') h).elim
    | cons x xs' ih =>
      cases ys with
      | nil => exact ((empty_ne_pair x (ofList xs')).symm h).elim
      | cons y ys' =>
        obtain ⟨hxy, htail⟩ := pair_inj.mp h
        rw [hxy, ih htail]
  · rintro rfl; rfl

/-- Von Neumann finite ordinals `nat n` inside `HFSet M`: `0 = ∅` and
`n + 1 = insert (nat n) (nat n)`. -/
@[expose] def nat {M : Type u} : ℕ → HFSet M
  | 0 => ∅
  | n + 1 => insert (nat n) (nat n)

/-- `nat 0 = ∅`. -/
@[simp] theorem nat_zero {M : Type u} : (nat 0 : HFSet M) = ∅ := rfl

/-- `nat (n + 1) = insert (nat n) (nat n)`. -/
@[simp] theorem nat_succ {M : Type u} (n : ℕ) :
    (nat (n + 1) : HFSet M) = insert (nat n) (nat n) := rfl

/-- Every von Neumann numeral `nat n` is a set. -/
@[simp] theorem isSet_nat {M : Type u} (n : ℕ) : (nat n : HFSet M).isSet := by
  cases n <;> simp

private lemma nat_mem_nat_of_lt {M : Type u} {i j : ℕ} (h : i < j) :
    (nat i : HFSet M) ∈ nat j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [nat_succ, mem_insert_of_isSet (isSet_nat j)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Or.inr (ih hlt)
    · exact Or.inl rfl

/-- Order correspondence for von Neumann numerals: `i < j ↔ nat i ∈ nat j`. -/
@[simp, grind =] theorem nat_mem_nat_iff {M : Type u} {i j : ℕ} :
    (nat i : HFSet M) ∈ nat j ↔ i < j := by
  refine ⟨?_, nat_mem_nat_of_lt⟩
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [nat_succ, mem_insert_of_isSet (isSet_nat j)]
    rintro (heq | hmem)
    · have hnot : (nat j : HFSet M) ∉ nat i := fun hji ↦
        mem_irrefl (nat j) (heq ▸ hji)
      by_contra hge
      have hlt : j < i := by omega
      exact hnot (nat_mem_nat_of_lt hlt)
    · exact Nat.lt_succ_of_lt (ih hmem)

/-- Injectivity of the von Neumann numeral map `HFSet.nat`. -/
@[simp, grind =] theorem nat_inj {M : Type u} {i j : ℕ} :
    (nat i : HFSet M) = nat j ↔ i = j := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (nat i : HFSet M) ∈ nat j := nat_mem_nat_of_lt hlt
      rw [h] at hmem
      exact mem_irrefl (nat j : HFSet M) hmem
    · have hmem : (nat j : HFSet M) ∈ nat i := nat_mem_nat_of_lt hgt
      rw [← h] at hmem
      exact mem_irrefl (nat i : HFSet M) hmem
  · rintro rfl; rfl

/-- Predicate recognizing elements of `HFSet M` that are von Neumann finite ordinals. -/
@[expose] def isNat {M : Type u} (x : HFSet M) : Prop :=
  ∃ n : ℕ, nat n = x

/-- Every von Neumann numeral satisfies `HFSet.isNat`. -/
@[simp] theorem isNat_nat {M : Type u} (n : ℕ) : (nat n : HFSet M).isNat := ⟨n, rfl⟩

/-- Transitive-set and inductive characterizations: every element of `nat n` is a von Neumann
numeral smaller than `n`. -/
theorem mem_nat_iff {M : Type u} {x : HFSet M} {n : ℕ} :
    x ∈ nat n ↔ ∃ i < n, nat i = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [nat_succ, mem_insert_of_isSet (isSet_nat n), ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inr ⟨i, hlt, rfl⟩
      · exact Or.inl rfl

end HFSet

end Carrier

/-! ### 2. Superstructure Language `Language.hf` and Canonical Structure -/

section LanguageHF

/-- Function symbols for the superstructure language `Language.hf L`: either a function symbol of
`L` or the nullary constant `∅`. -/
inductive HFFunc (L : Language.{u, v}) : ℕ → Type u
  /-- Lifted function symbol from the base language `L`. -/
  | base {n : ℕ} (f : L.Functions n) : HFFunc L n
  /-- Constant symbol denoting the empty set `∅`. -/
  | empty : HFFunc L 0

/-- Relation symbols for the superstructure language `Language.hf L`: a relation symbol of `L`,
the unary urelement predicate `U`, or the binary membership predicate `∈`. -/
inductive HFRel (L : Language.{u, v}) : ℕ → Type v
  /-- Lifted relation symbol from the base language `L`. -/
  | base {n : ℕ} (R : L.Relations n) : HFRel L n
  /-- Unary urelement predicate `U(x)` (`x.isAtom`). -/
  | urelement : HFRel L 1
  /-- Binary set membership predicate `x ∈ y`. -/
  | mem : HFRel L 2

/-- The first-order language `Language.hf L` of the hereditarily finite superstructure
$\mathbb{HF}(M)$, extending `L` with the empty-set constant `∅`, unary urelement predicate `U`,
and binary membership relation `∈`. -/
@[expose] def Language.hf (L : Language.{u, v}) : Language.{u, v} where
  Functions := HFFunc L
  Relations := HFRel L

namespace Language.hf

variable {L : Language.{u, v}}

/-- The empty-set constant symbol `∅` in `Language.hf L`. -/
abbrev emptySymb (L : Language.{u, v}) : (hf L).Functions 0 := HFFunc.empty

/-- The unary urelement relation symbol `U` in `Language.hf L`. -/
abbrev urelSymb (L : Language.{u, v}) : (hf L).Relations 1 := HFRel.urelement

/-- The binary membership relation symbol `∈` in `Language.hf L`. -/
abbrev memSymb (L : Language.{u, v}) : (hf L).Relations 2 := HFRel.mem

/-- Lifting a function symbol `f : L.Functions n` into `(hf L).Functions n`. -/
abbrev liftFunc {n : ℕ} (f : L.Functions n) : (hf L).Functions n := HFFunc.base f

/-- Lifting a relation symbol `R : L.Relations n` into `(hf L).Relations n`. -/
abbrev liftRel {n : ℕ} (R : L.Relations n) : (hf L).Relations n := HFRel.base R

/-- Canonical language embedding `L →ᴸ hf L` sending base symbols to their lifted counterparts. -/
@[expose] def toHF (L : Language.{u, v}) : L →ᴸ hf L where
  onFunction {_} f := HFFunc.base f
  onRelation {_} R := HFRel.base R

/-- Term-level constant `∅` in `Language.hf L`. -/
@[expose] def emptyTerm (L : Language.{u, v}) (α : Type*) : (hf L).Term α :=
  Constants.term (emptySymb L)

end Language.hf

namespace HFSet

open Language.hf

/-- Canonical `(Language.hf L)`-structure on `HFSet M` over `[L.Structure M]`: base `L`-functions
act on tuples of urelements via `HFSet.atom (funMap f as)` and return `∅` off urelements; base
`L`-relations hold on tuples of urelements iff `relMap R as` holds in `M` and are false off
urelements; `urelement` is `isAtom` and `mem` is `x ∈ y`. -/
noncomputable instance instStructureHF {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : (Language.hf L).Structure (HFSet M) where
  funMap {n} f xs := by
    classical
    exact match f with
    | .empty => (∅ : HFSet M)
    | .base g =>
      if h : ∀ i : Fin n, (xs i).isAtom then
        HFSet.atom (Structure.funMap (L := L) g
          (fun i ↦ Classical.choose (isAtom_iff_exists_atom.mp (h i))))
      else ∅
  RelMap {n} R xs :=
    match R with
    | .urelement => (xs 0).isAtom
    | .mem => xs 0 ∈ xs 1
    | .base S =>
      ∃ as : Fin n → M, (∀ i : Fin n, HFSet.atom (as i) = xs i) ∧ Structure.RelMap (L := L) S as

/-- Interpreting the empty-set constant symbol `emptySymb L` in `HFSet M`. -/
@[simp, grind =] theorem funMap_emptySymb {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (xs : Fin 0 → HFSet M) :
    Structure.funMap (L := Language.hf L) (emptySymb L) xs = (∅ : HFSet M) := rfl

/-- Interpreting `emptyTerm L α` in `HFSet M` always yields `∅`. -/
@[simp, grind =] theorem realize_emptyTerm {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} (v : α → HFSet M) :
    (emptyTerm L α).realize v = (∅ : HFSet M) := rfl

/-- Interpreting the urelement relation symbol `urelSymb L` in `HFSet M`. -/
@[simp, grind =] theorem relMap_urelSymb {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (x : HFSet M) :
    Structure.RelMap (L := Language.hf L) (urelSymb L) ![x] ↔ x.isAtom := Iff.rfl

/-- Interpreting the membership relation symbol `memSymb L` in `HFSet M`. -/
@[simp, grind =] theorem relMap_memSymb {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (x y : HFSet M) :
    Structure.RelMap (L := Language.hf L) (memSymb L) ![x, y] ↔ x ∈ y := Iff.rfl

/-- Base `L`-functions act on tuples of urelements `atom ∘ as` by `atom (funMap f as)`. -/
theorem funMap_liftFunc_atom {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (f : L.Functions n) (as : Fin n → M) :
    Structure.funMap (L := Language.hf L) (liftFunc f) (fun i ↦ atom (as i)) =
      atom (Structure.funMap f as) := by
  classical
  have h : ∀ i : Fin n, (atom (as i)).isAtom := fun i ↦ isAtom_atom (as i)
  change (if h' : ∀ i : Fin n, (atom (as i)).isAtom then
      atom (Structure.funMap f (fun i ↦ Classical.choose (isAtom_iff_exists_atom.mp (h' i))))
    else ∅) = atom (Structure.funMap f as)
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 2
  funext i
  exact atom_inj.mp (Classical.choose_spec (isAtom_iff_exists_atom.mp (h i)))

/-- Base `L`-functions return `∅` whenever at least one argument is not an urelement. -/
theorem funMap_liftFunc_of_not_isAtom {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (f : L.Functions n) {xs : Fin n → HFSet M} (h : ¬ ∀ i : Fin n, (xs i).isAtom) :
    Structure.funMap (L := Language.hf L) (liftFunc f) xs = ∅ := by
  classical
  change (if h' : ∀ i : Fin n, (xs i).isAtom then _ else ∅) = ∅
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Base `L`-relations hold on `xs : Fin n → HFSet M` iff `xs = atom ∘ as` for some `as`
satisfying `RelMap R as` in `M`. -/
@[grind =] theorem relMap_liftRel {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (R : L.Relations n) (xs : Fin n → HFSet M) :
    Structure.RelMap (L := Language.hf L) (liftRel R) xs ↔
      ∃ as : Fin n → M, (∀ i : Fin n, atom (as i) = xs i) ∧ Structure.RelMap R as := Iff.rfl

/-- Base `L`-relations evaluated on urelement tuples `atom ∘ as` match `M` directly. -/
@[simp] theorem relMap_liftRel_atom {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (R : L.Relations n) (as : Fin n → M) :
    Structure.RelMap (L := Language.hf L) (liftRel R) (fun i ↦ atom (as i)) ↔
      Structure.RelMap R as := by
  constructor
  · rintro ⟨bs, hbs, hR⟩
    have hEq : bs = as := funext fun i ↦ atom_inj.mp (hbs i)
    rwa [← hEq]
  · intro hR
    exact ⟨as, fun _ ↦ rfl, hR⟩

/-- Every `L`-term evaluated on urelement inputs `atom ∘ v` evaluates to `atom (t.realize v)`. -/
theorem realize_onTerm_atom {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} (t : L.Term α) (v : α → M) :
    ((Language.hf.toHF L).onTerm t).realize (fun a ↦ atom (v a)) = atom (t.realize v) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [LHom.onTerm, Term.realize]
    change Structure.funMap (L := Language.hf L) (liftFunc f)
        (fun i ↦ ((Language.hf.toHF L).onTerm (ts i)).realize (fun a ↦ atom (v a))) =
      atom (Structure.funMap f fun i ↦ (ts i).realize v)
    simp_rw [ih]
    exact funMap_liftFunc_atom f _

end HFSet

end LanguageHF

/-! ### 3. $\Delta_0$-Formulas and $\Sigma$-Formulas in `Language.hf` -/

namespace Language.BoundedFormula

open _root_.FirstOrder.Language.BoundedFormula
open Language.hf

section HFSyntax

variable {L : Language.{u, v}} {α β : Type*} {k l m n n' : ℕ}

/-- Bounded universal quantification $(\forall v_k \in t)\,\varphi$ in `Language.hf L`. -/
@[expose] def hfAllMem (t : (hf L).Term (α ⊕ Fin k)) (φ : (hf L).BoundedFormula α (k + 1)) :
    (hf L).BoundedFormula α k :=
  ∀' (BoundedFormula.rel (memSymb L)
    ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] ⟹ φ)

/-- Definitional equation unfolding `BoundedFormula.hfAllMem`. -/
theorem hfAllMem_def (t : (hf L).Term (α ⊕ Fin k)) (φ : (hf L).BoundedFormula α (k + 1)) :
    hfAllMem t φ = ∀' (BoundedFormula.rel (memSymb L)
      ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] ⟹ φ) := rfl

/-- Bounded existential quantification $(\exists v_k \in t)\,\varphi$ in `Language.hf L`. -/
@[expose] def hfExMem (t : (hf L).Term (α ⊕ Fin k)) (φ : (hf L).BoundedFormula α (k + 1)) :
    (hf L).BoundedFormula α k :=
  ∃' (BoundedFormula.rel (memSymb L)
    ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] ⊓ φ)

/-- Definitional equation unfolding `BoundedFormula.hfExMem`. -/
theorem hfExMem_def (t : (hf L).Term (α ⊕ Fin k)) (φ : (hf L).BoundedFormula α (k + 1)) :
    hfExMem t φ = ∃' (BoundedFormula.rel (memSymb L)
      ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] ⊓ φ) := rfl

private lemma sumElim_snoc_comp_castSucc {M : Type*} (v : α → M) (xs : Fin k → M) (x : M) :
    Sum.elim v (Fin.snoc xs x) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
  funext fun | .inl _ => rfl | .inr i => @Fin.snoc_castSucc k (fun _ ↦ M) x xs i

/-- Realization equivalence for `hfAllMem t φ` in `HFSet M`. -/
@[simp, grind =] theorem realize_hfAllMem {M : Type w} [L.Structure M]
    {t : (hf L).Term (α ⊕ Fin k)} {φ : (hf L).BoundedFormula α (k + 1)}
    {v : α → HFSet M} {xs : Fin k → HFSet M} :
    (hfAllMem t φ).Realize v xs ↔
      ∀ x ∈ t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp only [hfAllMem, realize_all, realize_imp]
  refine forall_congr' fun x ↦ imp_congr ?_ Iff.rfl
  change Structure.RelMap (L := hf L) (memSymb L)
      (fun i ↦ (![Term.var (Sum.inr (Fin.last k)),
        t.relabel (Sum.map id Fin.castSucc)] i).realize (Sum.elim v (Fin.snoc xs x))) ↔
    x ∈ t.realize (Sum.elim v xs)
  have heq : (fun i : Fin 2 ↦ (![Term.var (Sum.inr (Fin.last k)),
        t.relabel (Sum.map id Fin.castSucc)] i).realize (Sum.elim v (Fin.snoc xs x))) =
      ![x, t.realize (Sum.elim v xs)] := by
    funext i; fin_cases i
    · simp
    · simp [Term.realize_relabel, sumElim_snoc_comp_castSucc]
  rw [heq]
  exact HFSet.relMap_memSymb x _

/-- Realization equivalence for `hfExMem t φ` in `HFSet M`. -/
@[simp, grind =] theorem realize_hfExMem {M : Type w} [L.Structure M]
    {t : (hf L).Term (α ⊕ Fin k)} {φ : (hf L).BoundedFormula α (k + 1)}
    {v : α → HFSet M} {xs : Fin k → HFSet M} :
    (hfExMem t φ).Realize v xs ↔
      ∃ x ∈ t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp only [hfExMem, realize_ex, realize_inf]
  refine exists_congr fun x ↦ and_congr ?_ Iff.rfl
  change Structure.RelMap (L := hf L) (memSymb L)
      (fun i ↦ (![Term.var (Sum.inr (Fin.last k)),
        t.relabel (Sum.map id Fin.castSucc)] i).realize (Sum.elim v (Fin.snoc xs x))) ↔
    x ∈ t.realize (Sum.elim v xs)
  have heq : (fun i : Fin 2 ↦ (![Term.var (Sum.inr (Fin.last k)),
        t.relabel (Sum.map id Fin.castSucc)] i).realize (Sum.elim v (Fin.snoc xs x))) =
      ![x, t.realize (Sum.elim v xs)] := by
    funext i; fin_cases i
    · simp
    · simp [Term.realize_relabel, sumElim_snoc_comp_castSucc]
  rw [heq]
  exact HFSet.relMap_memSymb x _

/-- Syntactic $\Delta_0$-formulas in `Language.hf L`: built from falsum and atomic formulas via
implication and bounded quantifiers $\forall x \in t$ and $\exists x \in t$. -/
inductive IsHFDelta0 : ∀ {k : ℕ}, (hf L).BoundedFormula α k → Prop
  /-- Falsum `⊥` is $\Delta_0$. -/
  | falsum {k : ℕ} : IsHFDelta0 (falsum : (hf L).BoundedFormula α k)
  /-- Every atomic formula is $\Delta_0$. -/
  | of_isAtomic {k : ℕ} {φ : (hf L).BoundedFormula α k} : φ.IsAtomic → IsHFDelta0 φ
  /-- $\Delta_0$-formulas are closed under implication. -/
  | imp {k : ℕ} {φ₁ φ₂ : (hf L).BoundedFormula α k} :
      IsHFDelta0 φ₁ → IsHFDelta0 φ₂ → IsHFDelta0 (φ₁.imp φ₂)
  /-- $\Delta_0$-formulas are closed under bounded universal quantification `hfAllMem`. -/
  | bdAllMem {k : ℕ} (t : (hf L).Term (α ⊕ Fin k)) {φ : (hf L).BoundedFormula α (k + 1)} :
      IsHFDelta0 φ → IsHFDelta0 (hfAllMem t φ)
  /-- $\Delta_0$-formulas are closed under bounded existential quantification `hfExMem`. -/
  | bdExMem {k : ℕ} (t : (hf L).Term (α ⊕ Fin k)) {φ : (hf L).BoundedFormula α (k + 1)} :
      IsHFDelta0 φ → IsHFDelta0 (hfExMem t φ)

/-- Syntactic $\Sigma$-formulas in `Language.hf L` (in the sense of Ershov–Barwise): the closure of
$\Delta_0$-formulas under conjunction, disjunction, bounded quantifiers `hfAllMem`/`hfExMem`, and
unbounded existential quantification `ex`. -/
inductive IsHFSigma : ∀ {k : ℕ}, (hf L).BoundedFormula α k → Prop
  /-- Every $\Delta_0$-formula is a $\Sigma$-formula. -/
  | of_isHFDelta0 {k : ℕ} {φ : (hf L).BoundedFormula α k} : IsHFDelta0 φ → IsHFSigma φ
  /-- $\Sigma$-formulas are closed under conjunction `⊓`. -/
  | inf {k : ℕ} {φ₁ φ₂ : (hf L).BoundedFormula α k} :
      IsHFSigma φ₁ → IsHFSigma φ₂ → IsHFSigma (φ₁ ⊓ φ₂)
  /-- $\Sigma$-formulas are closed under disjunction `⊔`. -/
  | sup {k : ℕ} {φ₁ φ₂ : (hf L).BoundedFormula α k} :
      IsHFSigma φ₁ → IsHFSigma φ₂ → IsHFSigma (φ₁ ⊔ φ₂)
  /-- $\Sigma$-formulas are closed under bounded universal quantification `hfAllMem`. -/
  | bdAllMem {k : ℕ} (t : (hf L).Term (α ⊕ Fin k)) {φ : (hf L).BoundedFormula α (k + 1)} :
      IsHFSigma φ → IsHFSigma (hfAllMem t φ)
  /-- $\Sigma$-formulas are closed under bounded existential quantification `hfExMem`. -/
  | bdExMem {k : ℕ} (t : (hf L).Term (α ⊕ Fin k)) {φ : (hf L).BoundedFormula α (k + 1)} :
      IsHFSigma φ → IsHFSigma (hfExMem t φ)
  /-- $\Sigma$-formulas are closed under unbounded existential quantification `ex`. -/
  | ex {k : ℕ} {φ : (hf L).BoundedFormula α (k + 1)} : IsHFSigma φ → IsHFSigma φ.ex

/-- `⊥` is `IsHFDelta0`. -/
@[simp] theorem isHFDelta0_bot : IsHFDelta0 (⊥ : (hf L).BoundedFormula α k) := IsHFDelta0.falsum

/-- Every atomic formula is `IsHFDelta0`. -/
theorem IsAtomic.isHFDelta0 {φ : (hf L).BoundedFormula α k} (h : φ.IsAtomic) : IsHFDelta0 φ :=
  IsHFDelta0.of_isAtomic h

/-- Every quantifier-free formula in `Language.hf L` is `IsHFDelta0`. -/
theorem IsQF.isHFDelta0 {φ : (hf L).BoundedFormula α k} (h : φ.IsQF) : IsHFDelta0 φ :=
  IsQF.recOn h .falsum (fun ha ↦ IsAtomic.isHFDelta0 ha) fun _ _ ih₁ ih₂ ↦ ih₁.imp ih₂

/-- Every `IsHFDelta0` formula is `IsHFSigma`. -/
theorem IsHFDelta0.isHFSigma {φ : (hf L).BoundedFormula α k} (h : IsHFDelta0 φ) : IsHFSigma φ :=
  IsHFSigma.of_isHFDelta0 h

/-- `IsHFDelta0` is closed under negation. -/
theorem IsHFDelta0.not {φ : (hf L).BoundedFormula α k} (h : IsHFDelta0 φ) : IsHFDelta0 φ.not :=
  h.imp .falsum

/-- `⊤` is `IsHFDelta0`. -/
@[simp] theorem isHFDelta0_top : IsHFDelta0 (⊤ : (hf L).BoundedFormula α k) := isHFDelta0_bot.not

/-- `IsHFDelta0` is closed under disjunction `⊔`. -/
theorem IsHFDelta0.sup {φ ψ : (hf L).BoundedFormula α k} (hφ : IsHFDelta0 φ) (hψ : IsHFDelta0 ψ) :
    IsHFDelta0 (φ ⊔ ψ) := hφ.not.imp hψ

/-- `IsHFDelta0` is closed under conjunction `⊓`. -/
theorem IsHFDelta0.inf {φ ψ : (hf L).BoundedFormula α k} (hφ : IsHFDelta0 φ) (hψ : IsHFDelta0 ψ) :
    IsHFDelta0 (φ ⊓ ψ) := (hφ.imp hψ.not).not

/-- `IsHFDelta0` is closed under bi-implication `BoundedFormula.iff`. -/
theorem IsHFDelta0.iff {φ ψ : (hf L).BoundedFormula α k} (hφ : IsHFDelta0 φ) (hψ : IsHFDelta0 ψ) :
    IsHFDelta0 (φ.iff ψ) := (hφ.imp hψ).inf (hψ.imp hφ)

/-- `⊥` is `IsHFSigma`. -/
@[simp] theorem isHFSigma_bot : IsHFSigma (⊥ : (hf L).BoundedFormula α k) :=
  isHFDelta0_bot.isHFSigma

/-- `⊤` is `IsHFSigma`. -/
@[simp] theorem isHFSigma_top : IsHFSigma (⊤ : (hf L).BoundedFormula α k) :=
  isHFDelta0_top.isHFSigma

private lemma iSup_closed {P : (hf L).BoundedFormula α k → Prop} [Finite β]
    (hbot : P ⊥) (hsup : ∀ {φ ψ}, P φ → P ψ → P (φ ⊔ ψ))
    {f : β → (hf L).BoundedFormula α k} (hf : ∀ b, P (f b)) : P (BoundedFormula.iSup f) := by
  let _ := Fintype.ofFinite β
  suffices ∀ l : List β, P ((l.map f).foldr (· ⊔ ·) ⊥) from this _
  intro l; induction l with | nil => exact hbot | cons b _ ih => exact hsup (hf b) ih

private lemma iInf_closed {P : (hf L).BoundedFormula α k → Prop} [Finite β]
    (htop : P ⊤) (hinf : ∀ {φ ψ}, P φ → P ψ → P (φ ⊓ ψ))
    {f : β → (hf L).BoundedFormula α k} (hf : ∀ b, P (f b)) : P (BoundedFormula.iInf f) := by
  let _ := Fintype.ofFinite β
  suffices ∀ l : List β, P ((l.map f).foldr (· ⊓ ·) ⊤) from this _
  intro l; induction l with | nil => exact htop | cons b _ ih => exact hinf (hf b) ih

/-- Finite disjunctions `BoundedFormula.iSup` preserve `IsHFDelta0`. -/
theorem IsHFDelta0.iSup [Finite β] {f : β → (hf L).BoundedFormula α k}
    (hf : ∀ b, IsHFDelta0 (f b)) : IsHFDelta0 (BoundedFormula.iSup f) :=
  iSup_closed isHFDelta0_bot (fun h₁ h₂ ↦ h₁.sup h₂) hf

/-- Finite conjunctions `BoundedFormula.iInf` preserve `IsHFDelta0`. -/
theorem IsHFDelta0.iInf [Finite β] {f : β → (hf L).BoundedFormula α k}
    (hf : ∀ b, IsHFDelta0 (f b)) : IsHFDelta0 (BoundedFormula.iInf f) :=
  iInf_closed isHFDelta0_top (fun h₁ h₂ ↦ h₁.inf h₂) hf

/-- Finite disjunctions `BoundedFormula.iSup` preserve `IsHFSigma`. -/
theorem IsHFSigma.iSup [Finite β] {f : β → (hf L).BoundedFormula α k}
    (hf : ∀ b, IsHFSigma (f b)) : IsHFSigma (BoundedFormula.iSup f) :=
  iSup_closed isHFSigma_bot (fun h₁ h₂ ↦ h₁.sup h₂) hf

/-- Finite conjunctions `BoundedFormula.iInf` preserve `IsHFSigma`. -/
theorem IsHFSigma.iInf [Finite β] {f : β → (hf L).BoundedFormula α k}
    (hf : ∀ b, IsHFSigma (f b)) : IsHFSigma (BoundedFormula.iInf f) :=
  iInf_closed isHFSigma_top (fun h₁ h₂ ↦ h₁.inf h₂) hf

private lemma relabel_castSucc_relabelAux (g : α → β ⊕ Fin m) (t : (hf L).Term (α ⊕ Fin k)) :
    (t.relabel (Sum.map id Fin.castSucc)).relabel (relabelAux g (k + 1)) =
      (t.relabel (relabelAux g k)).relabel (Sum.map id Fin.castSucc) := by
  simp only [Term.relabel_relabel]; refine congrArg (fun f ↦ t.relabel f) (funext fun x ↦ ?_)
  rcases x with x | _
  · simp only [Function.comp_apply, Sum.map_inl, id_eq, relabelAux]
    cases g x <;> simp [Fin.ext_iff]
  · simp [relabelAux]

private lemma relabel_last_var (g : α → β ⊕ Fin m) :
    ((Term.var (Sum.inr (Fin.last k)) : (hf L).Term (α ⊕ Fin (k + 1))).relabel
      (relabelAux g (k + 1))) = Term.var (Sum.inr (Fin.last (m + k))) := by
  simp [relabelAux, finSumFinEquiv]

private lemma relabel_bdAllMem (g : α → β ⊕ Fin m) (t : (hf L).Term (α ⊕ Fin k))
    (φ : (hf L).BoundedFormula α (k + 1)) :
    (hfAllMem t φ).relabel g = hfAllMem (t.relabel (relabelAux g k)) (φ.relabel g) := by
  simp only [hfAllMem, relabel_all, relabel_imp]
  congr 1; simp only [BoundedFormula.relabel, mapTermRel, id_eq]
  congr 1; congr 1; funext i; fin_cases i
  · exact relabel_last_var g
  · exact relabel_castSucc_relabelAux g t

private lemma relabel_bdExMem (g : α → β ⊕ Fin m) (t : (hf L).Term (α ⊕ Fin k))
    (φ : (hf L).BoundedFormula α (k + 1)) :
    (hfExMem t φ).relabel g = hfExMem (t.relabel (relabelAux g k)) (φ.relabel g) := by
  simp only [hfExMem, relabel_ex, Min.min, relabel_not, relabel_imp]
  congr 1; congr 1
  simp only [BoundedFormula.relabel, mapTermRel, id_eq]
  congr 1; congr 1; funext i; fin_cases i
  · exact relabel_last_var g
  · exact relabel_castSucc_relabelAux g t

/-- `IsHFDelta0` is closed under `BoundedFormula.relabel`. -/
theorem IsHFDelta0.relabel {φ : (hf L).BoundedFormula α k} (hφ : IsHFDelta0 φ)
    (g : α → β ⊕ Fin m) : IsHFDelta0 (φ.relabel g) :=
  IsHFDelta0.recOn hφ .falsum (fun ha ↦ IsAtomic.isHFDelta0 (ha.relabel g))
    (fun _ _ h₁ h₂ ↦ h₁.imp h₂)
    (fun t _ _ ih ↦ (relabel_bdAllMem g t _).symm ▸ IsHFDelta0.bdAllMem _ ih)
    fun t _ _ ih ↦ (relabel_bdExMem g t _).symm ▸ IsHFDelta0.bdExMem _ ih

/-- `IsHFSigma` is closed under `BoundedFormula.relabel`. -/
theorem IsHFSigma.relabel {φ : (hf L).BoundedFormula α k} (hφ : IsHFSigma φ)
    (g : α → β ⊕ Fin m) : IsHFSigma (φ.relabel g) :=
  IsHFSigma.recOn hφ (fun h ↦ (h.relabel g).isHFSigma) (fun _ _ h₁ h₂ ↦ h₁.inf h₂)
    (fun _ _ h₁ h₂ ↦ h₁.sup h₂)
    (fun t _ _ ih ↦ (relabel_bdAllMem g t _).symm ▸ IsHFSigma.bdAllMem _ ih)
    (fun t _ _ ih ↦ (relabel_bdExMem g t _).symm ▸ IsHFSigma.bdExMem _ ih)
    fun _ ih ↦ (relabel_ex g _).symm ▸ ih.ex

/-- `IsHFDelta0` is preserved under `BoundedFormula.castLE` along equal bound arities. -/
theorem IsHFDelta0.castLE_of_eq {φ : (hf L).BoundedFormula α m} (hφ : IsHFDelta0 φ)
    (h : m = n) (h' : m ≤ n) : IsHFDelta0 (φ.castLE h') := by subst h; simpa using hφ

/-- `IsHFSigma` is preserved under `BoundedFormula.castLE` along equal bound arities. -/
theorem IsHFSigma.castLE_of_eq {φ : (hf L).BoundedFormula α m} (hφ : IsHFSigma φ)
    (h : m = n) (h' : m ≤ n) : IsHFSigma (φ.castLE h') := by subst h; simpa using hφ

private lemma subst_relabel_castSucc (t : (hf L).Term (α ⊕ Fin n))
    (σ : Fin n → (hf L).Term (α ⊕ Fin m)) :
    (t.relabel (Sum.map id Fin.castSucc)).subst
        (Sum.elim (Term.var ∘ Sum.inl)
          (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
            (Term.var (.inr (Fin.last m))))) =
      (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)).relabel (Sum.map id Fin.castSucc) := by
  induction t with
  | var x =>
    rcases x with a | i
    · rfl
    · simp
  | func f ts ih =>
    simp only [Term.relabel, Term.subst, ih]

private lemma substBound_bdAllMem (t : (hf L).Term (α ⊕ Fin n))
    (φ : (hf L).BoundedFormula α (n + 1)) (σ : Fin n → (hf L).Term (α ⊕ Fin m)) :
    (hfAllMem t φ).substBound σ =
      hfAllMem (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBound (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))) := by
  change (BoundedFormula.all (BoundedFormula.imp
    (BoundedFormula.rel (memSymb L) fun i ↦
      (![&(Fin.last n), t.relabel (Sum.map id Fin.castSucc)] i).subst
        (Sum.elim (Term.var ∘ Sum.inl)
          (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
            (Term.var (.inr (Fin.last m))))))
    (φ.substBound (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
      (Term.var (.inr (Fin.last m))))))) = _
  refine congrArg BoundedFormula.all (congrArg (fun r ↦ r ⟹ _) ?_)
  refine congrArg (BoundedFormula.rel (memSymb L)) ?_
  funext i; fin_cases i
  · simp [Term.subst]
  · exact subst_relabel_castSucc t σ

private lemma substBound_bdExMem (t : (hf L).Term (α ⊕ Fin n))
    (φ : (hf L).BoundedFormula α (n + 1)) (σ : Fin n → (hf L).Term (α ⊕ Fin m)) :
    (hfExMem t φ).substBound σ =
      hfExMem (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBound (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))) := by
  let σ' : Fin (n + 1) → (hf L).Term (α ⊕ Fin (m + 1)) :=
    Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
      (Term.var (Sum.inr (Fin.last m)))
  have hrel : (BoundedFormula.rel (memSymb L) fun i ↦
      (![&(Fin.last n), t.relabel (Sum.map id Fin.castSucc)] i).subst
        (Sum.elim (Term.var ∘ Sum.inl) σ')) =
      BoundedFormula.rel (memSymb L)
        ![&(Fin.last m), (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)).relabel
          (Sum.map id Fin.castSucc)] := by
    refine congrArg (BoundedFormula.rel (memSymb L)) ?_
    funext i; fin_cases i
    · simp [σ', Term.subst]
    · exact subst_relabel_castSucc t σ
  change (((((BoundedFormula.rel (memSymb L) fun i ↦
      (![&(Fin.last n), t.relabel (Sum.map id Fin.castSucc)] i).subst
        (Sum.elim (Term.var ∘ Sum.inl) σ')).imp (φ.substBound σ').not).not.not).all).not) =
    hfExMem (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) (φ.substBound σ')
  rw [hrel]; rfl

/-- `IsHFDelta0` is closed under simultaneous bound-variable substitution `substBound`. -/
theorem IsHFDelta0.substBound {φ : (hf L).BoundedFormula α n} (hφ : IsHFDelta0 φ) :
    ∀ {m : ℕ} (σ : Fin n → (hf L).Term (α ⊕ Fin m)), IsHFDelta0 (φ.substBound σ) := by
  induction hφ with
  | falsum => exact fun _ ↦ .falsum
  | of_isAtomic ha =>
    intro m σ
    cases ha with
    | equal _ _ => exact IsAtomic.isHFDelta0 (IsAtomic.equal _ _)
    | rel _ _ => exact IsAtomic.isHFDelta0 (IsAtomic.rel _ _)
  | imp _ _ ih₁ ih₂ => exact fun σ ↦ (ih₁ σ).imp (ih₂ σ)
  | bdAllMem t _ ih =>
    intro m σ
    rw [substBound_bdAllMem]
    exact .bdAllMem _ (ih _)
  | bdExMem t _ ih =>
    intro m σ
    rw [substBound_bdExMem]
    exact .bdExMem _ (ih _)

/-- `IsHFSigma` is closed under simultaneous bound-variable substitution `substBound`. -/
theorem IsHFSigma.substBound {φ : (hf L).BoundedFormula α n} (hφ : IsHFSigma φ) :
    ∀ {m : ℕ} (σ : Fin n → (hf L).Term (α ⊕ Fin m)), IsHFSigma (φ.substBound σ) := by
  induction hφ with
  | of_isHFDelta0 h0 => exact fun σ ↦ (h0.substBound σ).isHFSigma
  | inf _ _ ih₁ ih₂ => exact fun σ ↦ (ih₁ σ).inf (ih₂ σ)
  | sup _ _ ih₁ ih₂ => exact fun σ ↦ (ih₁ σ).sup (ih₂ σ)
  | bdAllMem t _ ih =>
    intro m σ
    rw [substBound_bdAllMem]
    exact .bdAllMem _ (ih _)
  | bdExMem t _ ih =>
    intro m σ
    rw [substBound_bdExMem]
    exact .bdExMem _ (ih _)
  | @ex l ψ _ ih =>
    intro m σ
    change IsHFSigma (BoundedFormula.substBound ψ _).ex
    exact (ih _).ex

private lemma subst_free_relabel_castSucc (t : (hf L).Term (α ⊕ Fin k)) (tf : α → (hf L).Term β) :
    (t.relabel (Sum.map id Fin.castSucc)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr)) =
      (t.subst (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr))).relabel
        (Sum.map id Fin.castSucc) := by
  induction t with
  | var x =>
    rcases x with a | i
    · simp only [Term.relabel, Sum.map_inl, id_eq, Term.subst, Sum.elim_inl,
        Function.comp_apply, Term.relabel_relabel]
      rfl
    · rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.subst, ih]

private lemma subst_bdAllMem (t : (hf L).Term (α ⊕ Fin k)) (ψ : (hf L).BoundedFormula α (k + 1))
    (tf : α → (hf L).Term β) :
    (hfAllMem t ψ).subst tf = hfAllMem
      (t.subst (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr))) (ψ.subst tf) := by
  simp only [hfAllMem, BoundedFormula.subst, mapTermRel, id_eq]
  refine congrArg BoundedFormula.all (congrArg (fun r ↦ r ⟹ _) ?_)
  refine congrArg (BoundedFormula.rel (memSymb L)) ?_
  funext i; fin_cases i
  · rfl
  · exact subst_free_relabel_castSucc t tf

private lemma subst_bdExMem (t : (hf L).Term (α ⊕ Fin k)) (ψ : (hf L).BoundedFormula α (k + 1))
    (tf : α → (hf L).Term β) :
    (hfExMem t ψ).subst tf = hfExMem
      (t.subst (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr))) (ψ.subst tf) := by
  simp only [hfExMem, BoundedFormula.subst, BoundedFormula.ex, BoundedFormula.not, Min.min,
    mapTermRel, id_eq]
  have hrel : (BoundedFormula.rel (memSymb L) fun i ↦
      (![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] i).subst
        (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr))) =
      BoundedFormula.rel (memSymb L)
        ![&(Fin.last k),
          (t.subst (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr))).relabel
            (Sum.map id Fin.castSucc)] := by
    refine congrArg (BoundedFormula.rel (memSymb L)) ?_
    funext i; fin_cases i
    · rfl
    · exact subst_free_relabel_castSucc t tf
  rw [hrel]; rfl

/-- `IsHFDelta0` is closed under free-variable term substitution `BoundedFormula.subst`. -/
theorem IsHFDelta0.subst {φ : (hf L).BoundedFormula α n} (hφ : IsHFDelta0 φ)
    (tf : α → (hf L).Term β) : IsHFDelta0 (φ.subst tf) := by
  induction hφ with
  | falsum => exact .falsum
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact IsAtomic.isHFDelta0 (IsAtomic.equal _ _)
    | rel _ _ => exact IsAtomic.isHFDelta0 (IsAtomic.rel _ _)
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | bdAllMem t _ ih =>
    rw [subst_bdAllMem]
    exact .bdAllMem _ ih
  | bdExMem t _ ih =>
    rw [subst_bdExMem]
    exact .bdExMem _ ih

/-- `IsHFSigma` is closed under free-variable term substitution `BoundedFormula.subst`. -/
theorem IsHFSigma.subst {φ : (hf L).BoundedFormula α n} (hφ : IsHFSigma φ)
    (tf : α → (hf L).Term β) : IsHFSigma (φ.subst tf) := by
  induction hφ with
  | of_isHFDelta0 h0 => exact (h0.subst tf).isHFSigma
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | bdAllMem t _ ih =>
    rw [subst_bdAllMem]
    exact .bdAllMem _ ih
  | bdExMem t _ ih =>
    rw [subst_bdExMem]
    exact .bdExMem _ ih
  | ex _ ih => exact ih.ex

end HFSyntax

end Language.BoundedFormula

end PaperLib.FirstOrder
