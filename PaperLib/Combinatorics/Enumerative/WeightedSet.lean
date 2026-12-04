/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Finite-Type Weighted Sets and Ordinary Generating Series

This module develops the combinatorial algebra of $\mathbb{N}$-weighted types
(`Combinatorics.WeightedSet`), weight-preserving equivalences (`Combinatorics.WeightedEquiv`),
and their ordinary generating series in `PowerSeries R`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weighted sets and finite-type fibers (`WeightedSet`, `IsFiniteType`, `fiberCount`,
   `genSeries`)**: An $\mathbb{N}$-weighted type `A` has weight fibers `A.fiber n := {a | w a = n}`,
   finite-type predicate `A.IsFiniteType := ∀ n, (A.fiber n).Finite`, fiber cardinalities
   `A.fiberCount n := Nat.card (A.fiber n)`, and ordinary generating series
   `A.genSeries R := PowerSeries.mk fun n ↦ (A.fiberCount n : R)`.
2. **Weight-preserving equivalences (`WeightedEquiv`)**: Bijections commuting with weights preserve
   `IsFiniteType`, every `fiberCount n`, and `genSeries R`.
3. **Disjoint union, Cartesian product, and finite powers (`sum`, `prod`, `piFin`)**: Finite-type
   weighted sets are closed under disjoint union `A ⊕ B`, additive Cartesian product `A × B`, and
   $k$-tuples `Fin k → A`, with generating series `A.genSeries R + B.genSeries R`,
   `A.genSeries R * B.genSeries R`, and `(A.genSeries R) ^ k`.
4. **Positive-weight sequences (`posSeq`)**: When every element of a finite-type weighted set `A`
   has strictly positive weight, `List A` weighted by list sum is also of finite type and satisfies
   `(1 - A.genSeries R) * (posSeq A).genSeries R = 1` over any commutative ring `R`, illustrated by
   binary-string enumeration `binaryString_fiberCount`.

## Main definitions

* `Combinatorics.WeightedSet`, `Combinatorics.WeightedSet.instCoeSort`,
  `Combinatorics.WeightedSet.fiber`, `Combinatorics.WeightedSet.IsFiniteType`,
  `Combinatorics.WeightedSet.fiberCount`, `Combinatorics.WeightedSet.genSeries`: weighted sets,
  weight fibers, finite-type condition, fiber counts, and ordinary generating series.
* `Combinatorics.WeightedEquiv`, `Combinatorics.WeightedEquiv.refl`,
  `Combinatorics.WeightedEquiv.symm`, `Combinatorics.WeightedEquiv.trans`,
  `Combinatorics.WeightedEquiv.fiberEquiv`: weight-preserving equivalences and fiber bijections.
* `Combinatorics.WeightedSet.sum`, `Combinatorics.WeightedSet.fiberSumEquiv`,
  `Combinatorics.WeightedSet.prod`, `Combinatorics.WeightedSet.fiberProdEquiv`,
  `Combinatorics.WeightedSet.unitZero`, `Combinatorics.WeightedSet.piFin`,
  `Combinatorics.WeightedSet.piFinZeroEquiv`, `Combinatorics.WeightedSet.piFinSuccEquiv`:
  disjoint union, additive Cartesian product, weight-`0` singleton unit, and finite tuple powers.
* `Combinatorics.WeightedSet.posSeq`, `Combinatorics.WeightedSet.fiberPosSeqEquiv`,
  `Combinatorics.WeightedSet.posSeqUnfoldEquiv`: finite lists weighted by entry sum and their
  length/recursive decompositions.

## Main results

* `Combinatorics.WeightedSet.fiber_def`, `Combinatorics.WeightedSet.mem_fiber_iff`,
  `Combinatorics.WeightedSet.isFiniteType_def`, `Combinatorics.WeightedSet.fiberCount_def`,
  `Combinatorics.WeightedSet.genSeries_def`, `Combinatorics.WeightedSet.coeff_genSeries`,
  `Combinatorics.WeightedSet.constantCoeff_genSeries`: definitional, membership, and coefficient
  API.
* `Combinatorics.WeightedEquiv.isFiniteType_iff`, `Combinatorics.WeightedEquiv.fiberCount_eq`,
  `Combinatorics.WeightedEquiv.genSeries_eq`: invariance under weight-preserving equivalences.
* `Combinatorics.WeightedSet.IsFiniteType.sum`, `Combinatorics.WeightedSet.fiberCount_sum`,
  `Combinatorics.WeightedSet.genSeries_sum`, `Combinatorics.WeightedSet.IsFiniteType.prod`,
  `Combinatorics.WeightedSet.fiberCount_prod`, `Combinatorics.WeightedSet.genSeries_prod`,
  `Combinatorics.WeightedSet.isFiniteType_unitZero`,
  `Combinatorics.WeightedSet.fiberCount_unitZero`, `Combinatorics.WeightedSet.genSeries_unitZero`,
  `Combinatorics.WeightedSet.IsFiniteType.piFin`, `Combinatorics.WeightedSet.genSeries_piFin`:
  finite-type closure and generating-series homomorphisms.
* `Combinatorics.WeightedSet.length_le_weight_of_pos`,
  `Combinatorics.WeightedSet.IsFiniteType.posSeq`,
  `Combinatorics.WeightedSet.one_sub_mul_genSeries_posSeq`,
  `Combinatorics.WeightedSet.binaryString_fiberCount`: positive-weight sequence finiteness,
  geometric generating-series identity, and binary-string enumeration witness.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), Cambridge University Press, Ch. I,
  Sections I.1--I.2, ISBN 978-0-521-89806-5.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge Studies in
  Advanced Mathematics 49, Ch. 1, ISBN 978-1-107-60262-5.

## Tags

weighted set, ordinary generating series, combinatorial class, symbolic method, finite type
-/

public section

open Finset

namespace Combinatorics

universe u v w

/-- An $\mathbb{N}$-weighted type $(A, w)$, pairing a carrier type with a nonnegative integer
weight function. -/
structure WeightedSet : Type (u + 1) where
  /-- Underlying carrier type. -/
  Carrier : Type u
  /-- Nonnegative integer weight assigned to each element. -/
  weight : Carrier → ℕ

/-- Coercion from a weighted set `A` to its underlying carrier type `A.Carrier`. -/
instance WeightedSet.instCoeSort : CoeSort WeightedSet.{u} (Type u) :=
  ⟨WeightedSet.Carrier⟩

namespace WeightedSet

/-- The weight-$n$ fiber $\{a \in A \mid w(a) = n\}$ of a weighted set `A`. -/
@[expose]
def fiber (A : WeightedSet.{u}) (n : ℕ) : Set A :=
  {a : A | A.weight a = n}

/-- Definitional formula for `WeightedSet.fiber`. -/
theorem fiber_def (A : WeightedSet.{u}) (n : ℕ) :
    A.fiber n = {a : A | A.weight a = n} := rfl

/-- Membership characterization for `WeightedSet.fiber`. -/
@[simp, grind =]
theorem mem_fiber_iff {A : WeightedSet.{u}} {n : ℕ} {a : A} :
    a ∈ A.fiber n ↔ A.weight a = n := Iff.rfl

/-- A weighted set `A` is of *finite type* if every weight fiber `A.fiber n` is finite. -/
@[expose]
def IsFiniteType (A : WeightedSet.{u}) : Prop :=
  ∀ n : ℕ, (A.fiber n).Finite

/-- Definitional characterization of `WeightedSet.IsFiniteType`. -/
theorem isFiniteType_def (A : WeightedSet.{u}) :
    A.IsFiniteType ↔ ∀ n : ℕ, (A.fiber n).Finite := Iff.rfl

/-- Number of elements of weight `n` in `A`, defined via `Nat.card (A.fiber n)`. -/
@[expose]
noncomputable def fiberCount (A : WeightedSet.{u}) (n : ℕ) : ℕ :=
  Nat.card (A.fiber n)

/-- Definitional formula for `WeightedSet.fiberCount`. -/
theorem fiberCount_def (A : WeightedSet.{u}) (n : ℕ) :
    A.fiberCount n = Nat.card (A.fiber n) := rfl

/-- Ordinary generating series $\sum_{n \ge 0} |w^{-1}(n)| X^n \in R\llbracket X \rrbracket$ of a
weighted set `A` over a semiring `R`. -/
@[expose]
noncomputable def genSeries (R : Type*) [Semiring R] (A : WeightedSet.{u}) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (A.fiberCount n : R)

/-- Definitional formula for `WeightedSet.genSeries`. -/
theorem genSeries_def (R : Type*) [Semiring R] (A : WeightedSet.{u}) :
    A.genSeries R = PowerSeries.mk fun n ↦ (A.fiberCount n : R) := rfl

/-- The $n$-th coefficient of `A.genSeries R` equals `(A.fiberCount n : R)`. -/
@[simp, grind =]
theorem coeff_genSeries (R : Type*) [Semiring R] (A : WeightedSet.{u}) (n : ℕ) :
    PowerSeries.coeff n (A.genSeries R) = (A.fiberCount n : R) := by
  simp [genSeries]

/-- The constant coefficient of `A.genSeries R` equals `(A.fiberCount 0 : R)`. -/
@[simp, grind =]
theorem constantCoeff_genSeries (R : Type*) [Semiring R] (A : WeightedSet.{u}) :
    PowerSeries.constantCoeff (A.genSeries R) = (A.fiberCount 0 : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_genSeries]

end WeightedSet

/-- A weight-preserving bijection between two weighted sets `A` and `B`. -/
@[ext]
structure WeightedEquiv (A : WeightedSet.{u}) (B : WeightedSet.{v}) extends A ≃ B where
  /-- Compatibility of the underlying equivalence with the weight functions. -/
  weight_toFun : ∀ a : A, B.weight (toEquiv a) = A.weight a

namespace WeightedEquiv

/-- Identity weight-preserving equivalence on `A`. -/
@[expose]
def refl (A : WeightedSet.{u}) : WeightedEquiv A A where
  toEquiv := Equiv.refl A
  weight_toFun _ := rfl

/-- Inverse weight-preserving equivalence from `B` to `A`. -/
@[expose]
def symm {A : WeightedSet.{u}} {B : WeightedSet.{v}} (e : WeightedEquiv A B) :
    WeightedEquiv B A where
  toEquiv := e.toEquiv.symm
  weight_toFun b := by
    have h := e.weight_toFun (e.toEquiv.symm b)
    simpa using h.symm

/-- Composition of weight-preserving equivalences. -/
@[expose]
def trans {A : WeightedSet.{u}} {B : WeightedSet.{v}} {C : WeightedSet.{w}}
    (e₁ : WeightedEquiv A B) (e₂ : WeightedEquiv B C) : WeightedEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  weight_toFun a := by
    simp [e₂.weight_toFun, e₁.weight_toFun]

/-- Induced bijection between the weight-$n$ fibers of `A` and `B`. -/
@[expose]
def fiberEquiv {A : WeightedSet.{u}} {B : WeightedSet.{v}} (e : WeightedEquiv A B) (n : ℕ) :
    A.fiber n ≃ B.fiber n where
  toFun x := ⟨e.toEquiv x.1, by rw [WeightedSet.mem_fiber_iff, e.weight_toFun, x.2]⟩
  invFun y := ⟨e.toEquiv.symm y.1, by
    change A.weight (e.symm.toEquiv y.1) = n
    rw [e.symm.weight_toFun, y.2]⟩
  left_inv x := Subtype.ext (e.toEquiv.left_inv x.1)
  right_inv y := Subtype.ext (e.toEquiv.right_inv y.1)

/-- Weight-preserving equivalences preserve the finite-type property. -/
theorem isFiniteType_iff {A : WeightedSet.{u}} {B : WeightedSet.{v}} (e : WeightedEquiv A B) :
    A.IsFiniteType ↔ B.IsFiniteType := by
  constructor
  · intro hA n
    refine ((hA n).image e.toEquiv).subset ?_
    rintro b (hb : B.weight b = n)
    refine ⟨e.toEquiv.symm b, ?_, e.toEquiv.apply_symm_apply b⟩
    change A.weight (e.symm.toEquiv b) = n
    rw [e.symm.weight_toFun, hb]
  · intro hB n
    refine ((hB n).image e.toEquiv.symm).subset ?_
    rintro a (ha : A.weight a = n)
    refine ⟨e.toEquiv a, ?_, e.toEquiv.symm_apply_apply a⟩
    rw [WeightedSet.mem_fiber_iff, e.weight_toFun, ha]

/-- Isomorphic weighted sets have identical fiber counts at every weight `n`. -/
theorem fiberCount_eq {A : WeightedSet.{u}} {B : WeightedSet.{v}} (e : WeightedEquiv A B)
    (n : ℕ) : A.fiberCount n = B.fiberCount n :=
  Nat.card_congr (e.fiberEquiv n)

/-- Isomorphic weighted sets have equal ordinary generating series over every semiring `R`. -/
theorem genSeries_eq (R : Type*) [Semiring R] {A : WeightedSet.{u}} {B : WeightedSet.{v}}
    (e : WeightedEquiv A B) : A.genSeries R = B.genSeries R := by
  ext n
  simp [e.fiberCount_eq n]

end WeightedEquiv

namespace WeightedSet

/-! ### Disjoint Union, Cartesian Product, and Tuple Powers -/

/-- Disjoint union $A \oplus B$ of two weighted sets, inheriting weights on each summand. -/
@[expose]
def sum (A : WeightedSet.{u}) (B : WeightedSet.{v}) : WeightedSet.{max u v} where
  Carrier := A ⊕ B
  weight := Sum.elim A.weight B.weight

/-- Equivalence identifying the weight-$n$ fiber of `A.sum B` with `A.fiber n ⊕ B.fiber n`. -/
@[expose]
def fiberSumEquiv (A : WeightedSet.{u}) (B : WeightedSet.{v}) (n : ℕ) :
    (A.sum B).fiber n ≃ A.fiber n ⊕ B.fiber n where
  toFun
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
  invFun
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
    | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, _⟩ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- Disjoint union of two finite-type weighted sets is of finite type. -/
theorem IsFiniteType.sum {A : WeightedSet.{u}} {B : WeightedSet.{v}}
    (hA : A.IsFiniteType) (hB : B.IsFiniteType) : (A.sum B).IsFiniteType := by
  intro n
  refine (((hA n).image Sum.inl).union ((hB n).image Sum.inr)).subset ?_
  rintro (a | b) h
  · exact Or.inl ⟨a, h, rfl⟩
  · exact Or.inr ⟨b, h, rfl⟩

/-- Fiber cardinality of `A.sum B` adds the fiber cardinalities of `A` and `B`. -/
theorem fiberCount_sum {A : WeightedSet.{u}} {B : WeightedSet.{v}}
    (hA : A.IsFiniteType) (hB : B.IsFiniteType) (n : ℕ) :
    (A.sum B).fiberCount n = A.fiberCount n + B.fiberCount n := by
  let _ : Finite (A.fiber n) := hA n
  let _ : Finite (B.fiber n) := hB n
  rw [fiberCount_def, fiberCount_def, fiberCount_def, Nat.card_congr (fiberSumEquiv A B n),
    Nat.card_sum]

/-- Ordinary generating series of `A.sum B` equals `A.genSeries R + B.genSeries R`. -/
theorem genSeries_sum (R : Type*) [Semiring R] {A : WeightedSet.{u}} {B : WeightedSet.{v}}
    (hA : A.IsFiniteType) (hB : B.IsFiniteType) :
    (A.sum B).genSeries R = A.genSeries R + B.genSeries R := by
  ext n
  simp [fiberCount_sum hA hB n]

/-- Cartesian product $A \times B$ of two weighted sets with additive weight
$w(a, b) = w_A(a) + w_B(b)$. -/
@[expose]
def prod (A : WeightedSet.{u}) (B : WeightedSet.{v}) : WeightedSet.{max u v} where
  Carrier := A × B
  weight p := A.weight p.1 + B.weight p.2

/-- Antidiagonal decomposition of the weight-$n$ fiber of `A.prod B`. -/
@[expose]
def fiberProdEquiv (A : WeightedSet.{u}) (B : WeightedSet.{v}) (n : ℕ) :
    (A.prod B).fiber n ≃
      Σ ij : {ij : ℕ × ℕ // ij ∈ antidiagonal n}, A.fiber ij.1.1 × B.fiber ij.1.2 where
  toFun p :=
    ⟨⟨(A.weight p.1.1, B.weight p.1.2), mem_antidiagonal.mpr p.2⟩, (⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩)⟩
  invFun q :=
    ⟨(q.2.1.1, q.2.2.1), by
      change A.weight q.2.1.1 + B.weight q.2.2.1 = n
      rw [q.2.1.2, q.2.2.2]
      exact mem_antidiagonal.mp q.1.2⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    rfl
  right_inv q := by
    rcases q with ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
    dsimp only at ha hb ⊢
    change A.weight a = i at ha
    change B.weight b = j at hb
    subst ha
    subst hb
    rfl

/-- Cartesian product of two finite-type weighted sets is of finite type. -/
theorem IsFiniteType.prod {A : WeightedSet.{u}} {B : WeightedSet.{v}}
    (hA : A.IsFiniteType) (hB : B.IsFiniteType) : (A.prod B).IsFiniteType := by
  intro n
  refine ((antidiagonal n).finite_toSet.biUnion fun ij _ ↦ (hA ij.1).prod (hB ij.2)).subset ?_
  rintro ⟨a, b⟩ (hab : A.weight a + B.weight b = n)
  exact Set.mem_biUnion (x := (A.weight a, B.weight b))
    (mem_antidiagonal.mpr hab) (⟨rfl, rfl⟩ : A.weight a = A.weight a ∧ B.weight b = B.weight b)

/-- Cauchy convolution formula for the fiber counts of `A.prod B`. -/
theorem fiberCount_prod {A : WeightedSet.{u}} {B : WeightedSet.{v}}
    (hA : A.IsFiniteType) (hB : B.IsFiniteType) (n : ℕ) :
    (A.prod B).fiberCount n =
      ∑ ij ∈ antidiagonal n, A.fiberCount ij.1 * B.fiberCount ij.2 := by
  let _ (i : ℕ) : Finite (A.fiber i) := hA i
  let _ (j : ℕ) : Finite (B.fiber j) := hB j
  rw [fiberCount_def, Nat.card_congr (fiberProdEquiv A B n), Nat.card_sigma]
  simp_rw [Nat.card_prod, fiberCount_def]
  exact Finset.sum_coe_sort (antidiagonal n) fun ij ↦ A.fiberCount ij.1 * B.fiberCount ij.2

/-- Ordinary generating series of `A.prod B` equals `A.genSeries R * B.genSeries R`. -/
theorem genSeries_prod (R : Type*) [Semiring R] {A : WeightedSet.{u}} {B : WeightedSet.{v}}
    (hA : A.IsFiniteType) (hB : B.IsFiniteType) :
    (A.prod B).genSeries R = A.genSeries R * B.genSeries R := by
  ext n
  rw [coeff_genSeries, PowerSeries.coeff_mul, fiberCount_prod hA hB n, Nat.cast_sum]
  refine sum_congr rfl fun ij _ ↦ ?_
  simp [Nat.cast_mul]

/-- Canonical singleton weighted set of weight `0`, serving as the multiplicative unit. -/
@[expose]
def unitZero : WeightedSet.{u} where
  Carrier := PUnit.{u + 1}
  weight _ := 0

/-- The singleton weight-`0` weighted set `unitZero` is of finite type. -/
theorem isFiniteType_unitZero : (unitZero.{u}).IsFiniteType :=
  fun n ↦ Set.toFinite (α := PUnit.{u + 1}) ((unitZero.{u}).fiber n)

/-- Fiber cardinality of `unitZero`: `1` at weight `0` and `0` at positive weights. -/
theorem fiberCount_unitZero (n : ℕ) :
    (unitZero.{u}).fiberCount n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    have heq : (unitZero.{u}).fiber 0 ≃ PUnit.{u + 1} :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun x ↦ ⟨x, rfl⟩
        left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟩ ↦ rfl }
    rw [fiberCount_def, Nat.card_congr heq, Nat.card_unique]
  · have he : IsEmpty ((unitZero.{u}).fiber n) := ⟨fun ⟨_, hx⟩ ↦ hn hx.symm⟩
    rw [fiberCount_def, Nat.card_eq_zero.mpr (Or.inl he)]

/-- The ordinary generating series of `unitZero` equals `1`. -/
@[simp, grind =]
theorem genSeries_unitZero (R : Type*) [Semiring R] :
    (unitZero.{u}).genSeries R = 1 := by
  ext n
  rw [coeff_genSeries, fiberCount_unitZero, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- The $k$-fold Cartesian power `Fin k → A` of a weighted set `A` with coordinate-sum weight. -/
@[expose]
def piFin (k : ℕ) (A : WeightedSet.{u}) : WeightedSet.{u} where
  Carrier := Fin k → A
  weight f := ∑ i : Fin k, A.weight (f i)

/-- Equivalence between `piFin 0 A` and `unitZero`. -/
@[expose]
def piFinZeroEquiv (A : WeightedSet.{u}) : WeightedEquiv (piFin 0 A) unitZero.{u} where
  toEquiv :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ i ↦ i.elim0
      left_inv := fun f ↦ funext fun i ↦ i.elim0
      right_inv := fun ⟨⟩ ↦ rfl }
  weight_toFun _ := by simp [piFin, unitZero]

/-- Equivalence between `piFin (k + 1) A` and `A.prod (piFin k A)` splitting the head coordinate. -/
@[expose]
def piFinSuccEquiv (k : ℕ) (A : WeightedSet.{u}) :
    WeightedEquiv (piFin (k + 1) A) (A.prod (piFin k A)) where
  toEquiv :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      invFun := fun p ↦ Fin.cases p.1 p.2
      left_inv := fun f ↦ funext fun i ↦ by
        cases i using Fin.cases <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
  weight_toFun f := by
    change A.weight (f 0) + ∑ i : Fin k, A.weight (f i.succ) = ∑ i : Fin (k + 1), A.weight (f i)
    exact (Fin.sum_univ_succ fun i ↦ A.weight (f i)).symm

/-- For every `k : ℕ`, `piFin k A` is of finite type whenever `A` is of finite type. -/
theorem IsFiniteType.piFin (k : ℕ) {A : WeightedSet.{u}} (hA : A.IsFiniteType) :
    (piFin k A).IsFiniteType := by
  induction k with
  | zero => exact (piFinZeroEquiv A).isFiniteType_iff.mpr isFiniteType_unitZero
  | succ k ih => exact (piFinSuccEquiv k A).isFiniteType_iff.mpr (hA.prod ih)

/-- Ordinary generating series of `piFin k A` equals `(A.genSeries R) ^ k`. -/
theorem genSeries_piFin (R : Type*) [Semiring R] (k : ℕ) {A : WeightedSet.{u}}
    (hA : A.IsFiniteType) :
    (piFin k A).genSeries R = (A.genSeries R) ^ k := by
  induction k with
  | zero =>
    rw [(piFinZeroEquiv A).genSeries_eq R, genSeries_unitZero, pow_zero]
  | succ k ih =>
    rw [(piFinSuccEquiv k A).genSeries_eq R, genSeries_prod R hA (hA.piFin k), ih, pow_succ']

/-! ### Positive-Weight Sequences and Geometric Generating Series -/

/-- Weighted set of finite lists `List A` over `A`, weighted by the sum of entry weights. -/
@[expose]
def posSeq (A : WeightedSet.{u}) : WeightedSet.{u} where
  Carrier := List A
  weight l := (l.map A.weight).sum

/-- For any weighted set with strictly positive weights, the length of a list is bounded by its
total weight. -/
theorem length_le_weight_of_pos {A : WeightedSet.{u}} (hpos : ∀ a : A, 0 < A.weight a) :
    ∀ l : List A, l.length ≤ (l.map A.weight).sum
  | [] => Nat.zero_le 0
  | a :: l => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha := hpos a
    have hl := length_le_weight_of_pos hpos l
    omega

/-- Decomposition of `(posSeq A).fiber n` across list lengths `k ≤ n` when `A` has strictly
positive weights. -/
@[expose]
def fiberPosSeqEquiv {A : WeightedSet.{u}} (hpos : ∀ a : A, 0 < A.weight a) (n : ℕ) :
    (posSeq A).fiber n ≃ Σ k : Fin (n + 1), (piFin k.1 A).fiber n where
  toFun x :=
    let l : List A.Carrier := x.1
    ⟨⟨l.length, by
        have hlen := length_le_weight_of_pos hpos l
        have hx : (l.map A.weight).sum = n := x.2
        omega⟩,
      ⟨l.get, by
        have hx : (l.map A.weight).sum = n := x.2
        change ∑ i : Fin l.length, A.weight (l.get i) = n
        rw [← List.sum_ofFn, ← Function.comp_def A.weight, ← List.map_ofFn, List.ofFn_get]
        exact hx⟩⟩
  invFun y :=
    ⟨List.ofFn (show Fin y.1.1 → A.Carrier from y.2.1), by
      have hy : ∑ i : Fin y.1.1, A.weight (y.2.1 i) = n := y.2.2
      change ((List.ofFn (show Fin y.1.1 → A.Carrier from y.2.1)).map A.weight).sum = n
      rw [List.map_ofFn, Function.comp_def, List.sum_ofFn]
      exact hy⟩
  left_inv x := Subtype.ext (List.ofFn_get (show List A.Carrier from x.1))
  right_inv y := by
    rcases y with ⟨⟨k, hk⟩, ⟨f, hf⟩⟩
    suffices ∀ (k₁ : ℕ) (hk₁ : k₁ < n + 1) (f₁ : (piFin k₁ A).Carrier)
        (hf₁ : f₁ ∈ (piFin k₁ A).fiber n) (hk_eq : k₁ = k),
        (∀ i : Fin k₁, f₁ i = f (i.cast hk_eq)) →
        (⟨⟨k₁, hk₁⟩, ⟨f₁, hf₁⟩⟩ : Σ m : Fin (n + 1), (piFin m.1 A).fiber n) =
          ⟨⟨k, hk⟩, ⟨f, hf⟩⟩ by
      refine this _ _ _ _ (List.length_ofFn (f := show Fin k → A.Carrier from f)) fun i ↦ ?_
      exact List.get_ofFn (show Fin k → A.Carrier from f) i
    rintro k₁ hk₁ f₁ hf₁ rfl hfg
    congr 1
    apply Subtype.ext
    funext i
    exact hfg i

/-- When `A` is of finite type and every element of `A` has strictly positive weight, `posSeq A`
is also of finite type. -/
theorem IsFiniteType.posSeq {A : WeightedSet.{u}} (hA : A.IsFiniteType)
    (hpos : ∀ a : A, 0 < A.weight a) : (posSeq A).IsFiniteType := by
  intro n
  refine ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦
      ((hA.piFin k) n).image (fun f : Fin k → A.Carrier ↦ List.ofFn f)).subset ?_
  rintro l (hl : (l.map A.weight).sum = n)
  have hlen : l.length < n + 1 := by
    have hle := length_le_weight_of_pos hpos l
    omega
  refine Set.mem_biUnion (Finset.mem_range.mpr hlen) ⟨l.get, ?_, List.ofFn_get l⟩
  change ∑ i : Fin l.length, A.weight (l.get i) = n
  rw [← List.sum_ofFn, ← Function.comp_def A.weight, ← List.map_ofFn, List.ofFn_get]
  exact hl

/-- Recursive decomposition `posSeq A ≃ unitZero ⊕ (A × posSeq A)` via list `nil`/`cons`. -/
@[expose]
def posSeqUnfoldEquiv (A : WeightedSet.{u}) :
    WeightedEquiv (posSeq A) (unitZero.{u}.sum (A.prod (posSeq A))) where
  toEquiv :=
    { toFun := fun
        | [] => Sum.inl PUnit.unit
        | a :: l => Sum.inr (a, l)
      invFun := fun
        | Sum.inl _ => []
        | Sum.inr (a, l) => a :: l
      left_inv := fun
        | [] => rfl
        | _ :: _ => rfl
      right_inv := fun
        | Sum.inl ⟨⟩ => rfl
        | Sum.inr (_, _) => rfl }
  weight_toFun := fun
    | [] => rfl
    | _ :: _ => rfl

/-- Geometric generating-series identity for positive-weight sequences: over any commutative ring
`R`, if `A` is of finite type with strictly positive weights, then
`(1 - A.genSeries R) * (posSeq A).genSeries R = 1`. -/
theorem one_sub_mul_genSeries_posSeq (R : Type*) [CommRing R] {A : WeightedSet.{u}}
    (hA : A.IsFiniteType) (hpos : ∀ a : A, 0 < A.weight a) :
    (1 - A.genSeries R) * (posSeq A).genSeries R = 1 := by
  have hrec : (posSeq A).genSeries R = 1 + A.genSeries R * (posSeq A).genSeries R := by
    conv_lhs => rw [(posSeqUnfoldEquiv A).genSeries_eq R]
    rw [genSeries_sum R isFiniteType_unitZero (hA.prod (hA.posSeq hpos)),
      genSeries_unitZero, genSeries_prod R hA (hA.posSeq hpos)]
  calc
    (1 - A.genSeries R) * (posSeq A).genSeries R
      = (posSeq A).genSeries R - A.genSeries R * (posSeq A).genSeries R := by ring
    _ = 1 := by nth_rw 1 [hrec]; ring

/-- Non-vacuity witness: for the binary alphabet `Bool` weighted identically by `1`, the number of
binary strings of total weight `n` in `posSeq` equals `2 ^ n`. -/
theorem binaryString_fiberCount (n : ℕ) :
    let B : WeightedSet.{0} := ⟨Bool, fun _ ↦ 1⟩
    (posSeq B).fiberCount n = 2 ^ n := by
  intro B
  have hweight (l : List Bool) : B.posSeq.weight l = l.length := by
    induction l with
    | nil => rfl
    | cons _ bs ih =>
      change 1 + B.posSeq.weight bs = bs.length + 1
      omega
  have hequ : (posSeq B).fiber n ≃ (Fin n → Bool) :=
    { toFun := fun ⟨l, hl⟩ i ↦
        l.get ⟨i.1, by
          have hlen : l.length = n := (hweight l).symm.trans hl
          omega⟩
      invFun := fun f ↦ ⟨List.ofFn f, by
        change B.posSeq.weight (List.ofFn f) = n
        rw [hweight, List.length_ofFn]⟩
      left_inv := fun ⟨l, hl⟩ ↦ by
        apply Subtype.ext
        have hlen : l.length = n := (hweight l).symm.trans hl
        subst hlen
        exact List.ofFn_get (show List Bool from l)
      right_inv := fun f ↦ funext fun i ↦ by simp }
  rw [fiberCount_def, Nat.card_congr hequ, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool]

end WeightedSet

end Combinatorics
