/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.OmegaGroup.Representation
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Birings, Square Matrix Birings, $\Omega$-Rings, and Module Representations

This module formalizes universal-algebraic birings (`PaperLib.IsBiring`, `PaperLib.Biring`),
swapped and opposite birings (`PaperLib.Biring.swap`, `PaperLib.Biring.op`), binary and indexed
direct products of birings (`PaperLib.Prod.instBiring`, `PaperLib.Pi.instBiring`), the purely
algebraic biring language (`PaperLib.biringLanguage`), canonical $\Omega$-group and dual
$\Omega$-ring structures on birings, square matrix birings (`PaperLib.Matrix.instBiring`) under
standard matrix multiplication and Mathlib's entrywise Hadamard multiplication `Matrix.hadamard`,
$\Omega$-rings (`PaperLib.IsOmegaRing`) with binary and indexed direct products, module
representations (`PaperLib.IsOmegaRingModule`), and multiplication associativity and left/right
distributivity deduced from effective representations.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.IsBiring`, `PaperLib.Biring`: unbundled biring predicate on two binary operations and
  bundled biring typeclass on an additive carrier $A$ with two left- and right-distributive
  multiplications.
- `PaperLib.Biring.swap`, `PaperLib.Biring.op`, `PaperLib.Prod.instBiring`,
  `PaperLib.Pi.instBiring`: swapped, opposite, binary product, and indexed product biring
  constructions.
- `PaperLib.biringLanguage`, `PaperLib.biringLanguageStructure`, `PaperLib.Biring.instStructure`:
  algebraic first-order language with two binary function symbols and canonical structures on
  carriers with two binary operations or a `PaperLib.Biring` instance.
- `PaperLib.IsOmegaRing`: polyadditivity of all function symbols of $\mathcal{L}$ on a non-unital
  non-associative ring.
- `PaperLib.nonUnitalNonAssocRingOfDistrib`, `PaperLib.Biring.toNonUnitalNonAssocRingFirst`,
  `PaperLib.Biring.toNonUnitalNonAssocRingSecond`: non-unital non-associative rings from
  two-sided distributivity and the two dual ring structures on an Abelian-group biring.
- `PaperLib.Matrix.instBiring`: square matrix biring structure under standard and Hadamard
  multiplication.
- `PaperLib.IsOmegaRingModule`, `PaperLib.OmegaGroupRepresentation.toNonUnitalNonAssocRing`,
  `PaperLib.OmegaGroupRepresentation.toNonUnitalRing`: module representations and induced
  non-unital (associative) ring structures from effective $T^*$-representations.

## Main results

- `PaperLib.IsBiring.swap`, `PaperLib.IsBiring.op`, `PaperLib.Biring.swap_swap`,
  `PaperLib.Biring.op_op`: involution and duality laws on birings.
- `PaperLib.IsBiring.isPolyadditiveMap_mul₁`, `PaperLib.IsBiring.isPolyadditiveMap_mul₂`,
  `PaperLib.Biring.isPolyadditiveMap_mul₁`, `PaperLib.Biring.isPolyadditiveMap_mul₂`,
  `PaperLib.Biring.isOmegaGroup`: polyadditivity of biring multiplications and $\Omega$-group
  structure over `PaperLib.biringLanguage`.
- `PaperLib.IsOmegaRing.isOmegaGroup`, `PaperLib.IsOmegaRing.prod`, `PaperLib.IsOmegaRing.pi`,
  `PaperLib.isOmegaRing_mulLanguage`, `PaperLib.Biring.isOmegaRing_first`,
  `PaperLib.Biring.isOmegaRing_second`, `PaperLib.Biring.toNonUnitalNonAssocRingFirst_swap`,
  `PaperLib.Biring.toNonUnitalNonAssocRingSecond_swap`: $\Omega$-group embedding, product
  closure, dual $\Omega$-ring structures on birings, and swap interchange.
- `PaperLib.Matrix.isBiring`, `PaperLib.Matrix.isOmegaGroup_biring`,
  `PaperLib.Matrix.mul_ne_hadamard_fin_two_int`: matrix birings and non-coincidence of matrix and
  Hadamard multiplication on $M_2(\mathbb{Z})$.
- `PaperLib.IsOmegaRingModule.mul_assoc`,
  `PaperLib.OmegaGroupRepresentation.left_distrib_of_effective_representation`,
  `PaperLib.OmegaGroupRepresentation.right_distrib_of_effective_representation`: associativity and
  distributivity deduced from effective representations.

## References

- P. J. Higgins, *Groups with multiple operators* (1956), Proceedings of the London Mathematical
  Society (3) 6, 366--416, Sections 1--4.
- [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), 2nd ed., W. H. Freeman and Company,
  New York, Ch. 2 & Ch. 3, ISBN 0-7167-1933-9, MR1009787.
- [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  2--4, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

biring, omega-group, omega-ring, matrix biring, Hadamard product, module representation
-/

public section

namespace PaperLib

section Birings

open _root_.FirstOrder

universe w₁ w₂

/-- Predicate (`IsBiring mul₁ mul₂`) stating that two binary multiplication operations
`mul₁, mul₂ : A → A → A` on an additive carrier $A$ distribute on both the left and right over
addition. -/
def IsBiring {A : Type w₁} [Add A] (mul₁ mul₂ : A → A → A) : Prop :=
  (∀ a b c : A, mul₁ a (b + c) = mul₁ a b + mul₁ a c) ∧
  (∀ a b c : A, mul₁ (a + b) c = mul₁ a c + mul₁ b c) ∧
  (∀ a b c : A, mul₂ a (b + c) = mul₂ a b + mul₂ a c) ∧
  ∀ a b c : A, mul₂ (a + b) c = mul₂ a c + mul₂ b c

/-- Definitional equality for `IsBiring`. -/
lemma isBiring_def {A : Type w₁} [Add A] (mul₁ mul₂ : A → A → A) :
    IsBiring mul₁ mul₂ =
      ((∀ a b c : A, mul₁ a (b + c) = mul₁ a b + mul₁ a c) ∧
      (∀ a b c : A, mul₁ (a + b) c = mul₁ a c + mul₁ b c) ∧
      (∀ a b c : A, mul₂ a (b + c) = mul₂ a b + mul₂ a c) ∧
      ∀ a b c : A, mul₂ (a + b) c = mul₂ a c + mul₂ b c) := by rfl

/-- Logical characterization of `IsBiring`. -/
@[grind =] lemma isBiring_iff {A : Type w₁} [Add A] {mul₁ mul₂ : A → A → A} :
    IsBiring mul₁ mul₂ ↔
      (∀ a b c : A, mul₁ a (b + c) = mul₁ a b + mul₁ a c) ∧
      (∀ a b c : A, mul₁ (a + b) c = mul₁ a c + mul₁ b c) ∧
      (∀ a b c : A, mul₂ a (b + c) = mul₂ a b + mul₂ a c) ∧
      ∀ a b c : A, mul₂ (a + b) c = mul₂ a c + mul₂ b c :=
  Iff.rfl

namespace IsBiring

variable {A : Type w₁} [Add A] {mul₁ mul₂ : A → A → A}

/-- Left distributivity of `mul₁` over addition under `IsBiring`. -/
lemma left_distrib₁ (hA : IsBiring mul₁ mul₂) (a b c : A) :
    mul₁ a (b + c) = mul₁ a b + mul₁ a c := hA.1 a b c

/-- Right distributivity of `mul₁` over addition under `IsBiring`. -/
lemma right_distrib₁ (hA : IsBiring mul₁ mul₂) (a b c : A) :
    mul₁ (a + b) c = mul₁ a c + mul₁ b c := hA.2.1 a b c

/-- Left distributivity of `mul₂` over addition under `IsBiring`. -/
lemma left_distrib₂ (hA : IsBiring mul₁ mul₂) (a b c : A) :
    mul₂ a (b + c) = mul₂ a b + mul₂ a c := hA.2.2.1 a b c

/-- Right distributivity of `mul₂` over addition under `IsBiring`. -/
lemma right_distrib₂ (hA : IsBiring mul₁ mul₂) (a b c : A) :
    mul₂ (a + b) c = mul₂ a c + mul₂ b c := hA.2.2.2 a b c

/-- Interchanging the two binary multiplications preserves `IsBiring`. -/
lemma swap (hA : IsBiring mul₁ mul₂) : IsBiring mul₂ mul₁ :=
  ⟨hA.left_distrib₂, hA.right_distrib₂, hA.left_distrib₁, hA.right_distrib₁⟩

/-- Passing to the opposite binary multiplications $(a, b) \mapsto b \cdot_k a$ preserves
`IsBiring`. -/
lemma op (hA : IsBiring mul₁ mul₂) :
    IsBiring (fun a b ↦ mul₁ b a) (fun a b ↦ mul₂ b a) :=
  ⟨fun a b c ↦ hA.right_distrib₁ b c a, fun a b c ↦ hA.left_distrib₁ c a b,
    fun a b c ↦ hA.right_distrib₂ b c a, fun a b c ↦ hA.left_distrib₂ c a b⟩

/-- The first binary multiplication `mul₁` of an `IsBiring` pair is polyadditive on `Fin 2 → A`. -/
lemma isPolyadditiveMap_mul₁ (hA : IsBiring mul₁ mul₂) :
    IsPolyadditiveMap (fun a : Fin 2 → A ↦ mul₁ (a (0 : Fin 2)) (a (1 : Fin 2))) := by
  refine isPolyadditiveMap_iff.mpr fun i a x y ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, ne_eq, one_ne_zero,
      not_false_eq_true, Function.update_of_ne, hA.right_distrib₁]
  · simp only [Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne, Function.update_self, hA.left_distrib₁]

/-- The second binary multiplication `mul₂` of an `IsBiring` pair is polyadditive on
`Fin 2 → A`. -/
lemma isPolyadditiveMap_mul₂ (hA : IsBiring mul₁ mul₂) :
    IsPolyadditiveMap (fun a : Fin 2 → A ↦ mul₂ (a (0 : Fin 2)) (a (1 : Fin 2))) :=
  hA.swap.isPolyadditiveMap_mul₁

end IsBiring

/-- A universal-algebraic *biring* (`Biring A`) is an additive carrier $A$ equipped with two
binary multiplication operations `mul₁, mul₂ : A → A → A`, each distributing on both the left and
right over addition. -/
class Biring (A : Type w₁) [Add A] where
  /-- The first binary multiplication on $A$. -/
  mul₁ : A → A → A
  /-- The second binary multiplication on $A$. -/
  mul₂ : A → A → A
  /-- Left distributivity of `Biring.mul₁` over addition. -/
  left_distrib₁ : ∀ a b c : A, mul₁ a (b + c) = mul₁ a b + mul₁ a c
  /-- Right distributivity of `Biring.mul₁` over addition. -/
  right_distrib₁ : ∀ a b c : A, mul₁ (a + b) c = mul₁ a c + mul₁ b c
  /-- Left distributivity of `Biring.mul₂` over addition. -/
  left_distrib₂ : ∀ a b c : A, mul₂ a (b + c) = mul₂ a b + mul₂ a c
  /-- Right distributivity of `Biring.mul₂` over addition. -/
  right_distrib₂ : ∀ a b c : A, mul₂ (a + b) c = mul₂ a c + mul₂ b c

namespace Biring

/-- Every `Biring A` satisfies `IsBiring` for `(Biring.mul₁, Biring.mul₂)`. -/
lemma isBiring (A : Type w₁) [Add A] [Biring A] :
    IsBiring (Biring.mul₁ (A := A)) (Biring.mul₂ (A := A)) :=
  ⟨Biring.left_distrib₁, Biring.right_distrib₁, Biring.left_distrib₂, Biring.right_distrib₂⟩

/-- Construct a `Biring A` structure from two binary operations satisfying `IsBiring`. -/
@[instance_reducible] def ofIsBiring {A : Type w₁} [Add A] (mul₁ mul₂ : A → A → A)
    (h : IsBiring mul₁ mul₂) : Biring A where
  mul₁ := mul₁
  mul₂ := mul₂
  left_distrib₁ := h.1
  right_distrib₁ := h.2.1
  left_distrib₂ := h.2.2.1
  right_distrib₂ := h.2.2.2

/-- Definitional equality for `Biring.ofIsBiring`. -/
lemma ofIsBiring_def {A : Type w₁} [Add A] (mul₁ mul₂ : A → A → A) (h : IsBiring mul₁ mul₂) :
    ofIsBiring mul₁ mul₂ h =
      ⟨mul₁, mul₂, h.left_distrib₁, h.right_distrib₁,
        h.left_distrib₂, h.right_distrib₂⟩ := by rfl

/-- The first multiplication of `Biring.ofIsBiring mul₁ mul₂ h` evaluates `mul₁`. -/
@[simp] lemma ofIsBiring_mul₁_apply {A : Type w₁} [Add A] (mul₁ mul₂ : A → A → A)
    (h : IsBiring mul₁ mul₂) (a b : A) :
    (ofIsBiring mul₁ mul₂ h).mul₁ a b = mul₁ a b := by rfl

/-- The second multiplication of `Biring.ofIsBiring mul₁ mul₂ h` evaluates `mul₂`. -/
@[simp] lemma ofIsBiring_mul₂_apply {A : Type w₁} [Add A] (mul₁ mul₂ : A → A → A)
    (h : IsBiring mul₁ mul₂) (a b : A) :
    (ofIsBiring mul₁ mul₂ h).mul₂ a b = mul₂ a b := by rfl

/-- The *swapped biring* $A^{\mathrm{sw}}$ obtained by interchanging `Biring.mul₁` and
`Biring.mul₂`. -/
@[instance_reducible] def swap {A : Type w₁} [Add A] (inst : Biring A) : Biring A where
  mul₁ := inst.mul₂
  mul₂ := inst.mul₁
  left_distrib₁ := inst.left_distrib₂
  right_distrib₁ := inst.right_distrib₂
  left_distrib₂ := inst.left_distrib₁
  right_distrib₂ := inst.right_distrib₁

/-- Definitional equality for `Biring.swap`. -/
lemma swap_def {A : Type w₁} [Add A] (inst : Biring A) :
    inst.swap =
      ⟨inst.mul₂, inst.mul₁, inst.left_distrib₂, inst.right_distrib₂,
        inst.left_distrib₁, inst.right_distrib₁⟩ := by rfl

/-- The first multiplication of `inst.swap` is `inst.mul₂`. -/
@[simp, grind =] lemma swap_mul₁ {A : Type w₁} [Add A] (inst : Biring A) :
    inst.swap.mul₁ = inst.mul₂ := by rfl

/-- The second multiplication of `inst.swap` is `inst.mul₁`. -/
@[simp, grind =] lemma swap_mul₂ {A : Type w₁} [Add A] (inst : Biring A) :
    inst.swap.mul₂ = inst.mul₁ := by rfl

/-- Swapping the two multiplications of a biring twice recovers the original biring. -/
@[simp, grind =] lemma swap_swap {A : Type w₁} [Add A] (inst : Biring A) :
    inst.swap.swap = inst := by
  cases inst
  rfl

/-- The *opposite biring* $A^{\mathrm{op}}$ obtained by reversing arguments in both
multiplications: $a \cdot_k^{\mathrm{op}} b = b \cdot_k a$. -/
@[instance_reducible] def op {A : Type w₁} [Add A] (inst : Biring A) : Biring A where
  mul₁ a b := inst.mul₁ b a
  mul₂ a b := inst.mul₂ b a
  left_distrib₁ a b c := inst.right_distrib₁ b c a
  right_distrib₁ a b c := inst.left_distrib₁ c a b
  left_distrib₂ a b c := inst.right_distrib₂ b c a
  right_distrib₂ a b c := inst.left_distrib₂ c a b

/-- Definitional equality for `Biring.op`. -/
lemma op_def {A : Type w₁} [Add A] (inst : Biring A) :
    inst.op =
      ⟨fun a b ↦ inst.mul₁ b a, fun a b ↦ inst.mul₂ b a,
        fun a b c ↦ inst.right_distrib₁ b c a, fun a b c ↦ inst.left_distrib₁ c a b,
        fun a b c ↦ inst.right_distrib₂ b c a, fun a b c ↦ inst.left_distrib₂ c a b⟩ := by rfl

/-- The first multiplication of `inst.op` reverses the arguments of `inst.mul₁`. -/
@[simp, grind =] lemma op_mul₁ {A : Type w₁} [Add A] (inst : Biring A) (a b : A) :
    inst.op.mul₁ a b = inst.mul₁ b a := by rfl

/-- The second multiplication of `inst.op` reverses the arguments of `inst.mul₂`. -/
@[simp, grind =] lemma op_mul₂ {A : Type w₁} [Add A] (inst : Biring A) (a b : A) :
    inst.op.mul₂ a b = inst.mul₂ b a := by rfl

/-- Taking the opposite biring twice recovers the original biring. -/
@[simp, grind =] lemma op_op {A : Type w₁} [Add A] (inst : Biring A) :
    inst.op.op = inst := by
  cases inst
  rfl

/-- The first binary multiplication `Biring.mul₁` of a biring is polyadditive on `Fin 2 → A`. -/
lemma isPolyadditiveMap_mul₁ (A : Type w₁) [Add A] [Biring A] :
    IsPolyadditiveMap
      (fun a : Fin 2 → A ↦ Biring.mul₁ (a (0 : Fin 2)) (a (1 : Fin 2))) :=
  (Biring.isBiring A).isPolyadditiveMap_mul₁

/-- The second binary multiplication `Biring.mul₂` of a biring is polyadditive on `Fin 2 → A`. -/
lemma isPolyadditiveMap_mul₂ (A : Type w₁) [Add A] [Biring A] :
    IsPolyadditiveMap
      (fun a : Fin 2 → A ↦ Biring.mul₂ (a (0 : Fin 2)) (a (1 : Fin 2))) :=
  (Biring.isBiring A).isPolyadditiveMap_mul₂

end Biring

namespace Prod

/-- Binary direct product $A \times B$ of two birings under coordinatewise operations. -/
instance instBiring {A : Type w₁} {B : Type w₂} [Add A] [Add B]
    [Biring A] [Biring B] : Biring (A × B) where
  mul₁ p q := (Biring.mul₁ p.1 q.1, Biring.mul₁ p.2 q.2)
  mul₂ p q := (Biring.mul₂ p.1 q.1, Biring.mul₂ p.2 q.2)
  left_distrib₁ p q r := _root_.Prod.ext (Biring.left_distrib₁ p.1 q.1 r.1)
    (Biring.left_distrib₁ p.2 q.2 r.2)
  right_distrib₁ p q r := _root_.Prod.ext (Biring.right_distrib₁ p.1 q.1 r.1)
    (Biring.right_distrib₁ p.2 q.2 r.2)
  left_distrib₂ p q r := _root_.Prod.ext (Biring.left_distrib₂ p.1 q.1 r.1)
    (Biring.left_distrib₂ p.2 q.2 r.2)
  right_distrib₂ p q r := _root_.Prod.ext (Biring.right_distrib₂ p.1 q.1 r.1)
    (Biring.right_distrib₂ p.2 q.2 r.2)

/-- First coordinate of `Biring.mul₁` on $A \times B$. -/
@[simp, grind =] lemma biring_mul₁_fst {A : Type w₁} {B : Type w₂}
    [Add A] [Add B] [Biring A] [Biring B] (p q : A × B) :
    (Biring.mul₁ p q).1 = Biring.mul₁ p.1 q.1 := by rfl

/-- Second coordinate of `Biring.mul₁` on $A \times B$. -/
@[simp, grind =] lemma biring_mul₁_snd {A : Type w₁} {B : Type w₂}
    [Add A] [Add B] [Biring A] [Biring B] (p q : A × B) :
    (Biring.mul₁ p q).2 = Biring.mul₁ p.2 q.2 := by rfl

/-- First coordinate of `Biring.mul₂` on $A \times B$. -/
@[simp, grind =] lemma biring_mul₂_fst {A : Type w₁} {B : Type w₂}
    [Add A] [Add B] [Biring A] [Biring B] (p q : A × B) :
    (Biring.mul₂ p q).1 = Biring.mul₂ p.1 q.1 := by rfl

/-- Second coordinate of `Biring.mul₂` on $A \times B$. -/
@[simp, grind =] lemma biring_mul₂_snd {A : Type w₁} {B : Type w₂}
    [Add A] [Add B] [Biring A] [Biring B] (p q : A × B) :
    (Biring.mul₂ p q).2 = Biring.mul₂ p.2 q.2 := by rfl

end Prod

namespace Pi

/-- Indexed direct product $\prod_{i : \iota} A_i$ of birings under coordinatewise operations. -/
instance instBiring {ι : Type w₂} {A : ι → Type w₁} [∀ i, Add (A i)]
    [∀ i, Biring (A i)] : Biring (∀ i, A i) where
  mul₁ u v i := Biring.mul₁ (u i) (v i)
  mul₂ u v i := Biring.mul₂ (u i) (v i)
  left_distrib₁ u v w := funext fun i ↦ Biring.left_distrib₁ (u i) (v i) (w i)
  right_distrib₁ u v w := funext fun i ↦ Biring.right_distrib₁ (u i) (v i) (w i)
  left_distrib₂ u v w := funext fun i ↦ Biring.left_distrib₂ (u i) (v i) (w i)
  right_distrib₂ u v w := funext fun i ↦ Biring.right_distrib₂ (u i) (v i) (w i)

/-- Coordinate evaluation of `Biring.mul₁` on $\prod_{i : \iota} A_i$. -/
@[simp, grind =] lemma biring_mul₁_apply {ι : Type w₂} {A : ι → Type w₁}
    [∀ i, Add (A i)] [∀ i, Biring (A i)] (u v : ∀ i, A i) (i : ι) :
    Biring.mul₁ u v i = Biring.mul₁ (u i) (v i) := by rfl

/-- Coordinate evaluation of `Biring.mul₂` on $\prod_{i : \iota} A_i$. -/
@[simp, grind =] lemma biring_mul₂_apply {ι : Type w₂} {A : ι → Type w₁}
    [∀ i, Add (A i)] [∀ i, Biring (A i)] (u v : ∀ i, A i) (i : ι) :
    Biring.mul₂ u v i = Biring.mul₂ (u i) (v i) := by rfl

end Pi

/-- The algebraic first-order language $\mathcal{L}_{\mathrm{biring}}$ with two binary function
symbols (`Fin 2`) and no relation symbols. -/
@[expose] def biringLanguage : Language :=
  PaperLib.FirstOrder.Language.ofAlgebraicSignature fun n ↦
    match n with | 2 => Fin 2 | _ => Empty

/-- Definitional equality for `biringLanguage`. -/
lemma biringLanguage_def :
    biringLanguage =
      (PaperLib.FirstOrder.Language.ofAlgebraicSignature fun n ↦
        match n with | 2 => Fin 2 | _ => Empty) := by rfl

/-- Relation symbols of `biringLanguage` are empty at every arity, synthesizing
`biringLanguage.IsAlgebraic`. -/
instance instIsEmptyBiringLanguageRelations (n : ℕ) : IsEmpty (biringLanguage.Relations n) :=
  inferInstanceAs (IsEmpty Empty)

/-- Numeral notation `0, 1 : biringLanguage.Functions 2` for the two binary function symbols of
`biringLanguage`. -/
instance instOfNatBiringLanguageFunctionsTwo (k : ℕ) :
    OfNat (biringLanguage.Functions 2) k :=
  inferInstanceAs (OfNat (Fin 2) k)

/-- Every binary function symbol of `biringLanguage` is either `0` or `1`. -/
lemma biringLanguage_functions_two_eq_zero_or_one (ω : biringLanguage.Functions 2) :
    ω = 0 ∨ ω = 1 := by
  rcases (ω : Fin 2) with ⟨_ | _ | _, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Canonical `biringLanguage`-structure on any carrier $A$ equipped with two binary operations
`mul₁, mul₂ : A → A → A`, interpreting `0 : Fin 2` as `mul₁` and `1 : Fin 2` as `mul₂`. -/
@[instance_reducible] def biringLanguageStructure {A : Type w₁} (mul₁ mul₂ : A → A → A) :
    biringLanguage.Structure A where
  funMap {n} ω a := match n, ω with
    | 2, ω =>
      if (ω : Fin 2).val = 0 then mul₁ (a (0 : Fin 2)) (a (1 : Fin 2))
      else mul₂ (a (0 : Fin 2)) (a (1 : Fin 2))
    | 0, ω | 1, ω | _ + 3, ω => Empty.elim ω
  RelMap {_} r _ := Empty.elim r

/-- Definitional equality for `biringLanguageStructure`. -/
lemma biringLanguageStructure_def {A : Type w₁} (mul₁ mul₂ : A → A → A) :
    biringLanguageStructure mul₁ mul₂ =
      { funMap := fun {n} ω a ↦ match n, ω with
          | 2, ω =>
            if (ω : Fin 2).val = 0 then mul₁ (a (0 : Fin 2)) (a (1 : Fin 2))
            else mul₂ (a (0 : Fin 2)) (a (1 : Fin 2))
          | 0, ω | 1, ω | _ + 3, ω => Empty.elim ω
        RelMap := fun {_} r _ ↦ Empty.elim r } := by rfl

/-- Under `biringLanguageStructure mul₁ mul₂`, binary symbol `0 : biringLanguage.Functions 2` acts
as `mul₁`. -/
@[simp] lemma biringLanguageStructure_funMap_zero {A : Type w₁}
    (mul₁ mul₂ : A → A → A) (a : Fin 2 → A) :
    @Language.Structure.funMap biringLanguage A (biringLanguageStructure mul₁ mul₂) 2
      (0 : biringLanguage.Functions 2) a = mul₁ (a 0) (a 1) := by rfl

/-- Under `biringLanguageStructure mul₁ mul₂`, binary symbol `1 : biringLanguage.Functions 2` acts
as `mul₂`. -/
@[simp] lemma biringLanguageStructure_funMap_one {A : Type w₁}
    (mul₁ mul₂ : A → A → A) (a : Fin 2 → A) :
    @Language.Structure.funMap biringLanguage A (biringLanguageStructure mul₁ mul₂) 2
      (1 : biringLanguage.Functions 2) a = mul₂ (a 0) (a 1) := by rfl

namespace Biring

/-- Every `Biring A` carries a canonical `biringLanguage`-structure interpreting `0 : Fin 2` as
`Biring.mul₁` and `1 : Fin 2` as `Biring.mul₂` (at low priority so product structures take
precedence without diamonds). -/
instance (priority := low) instStructure (A : Type w₁) [Add A] [Biring A] :
    biringLanguage.Structure A :=
  biringLanguageStructure Biring.mul₁ Biring.mul₂

/-- Binary symbol `0 : biringLanguage.Functions 2` acts as `Biring.mul₁`. -/
@[grind =] lemma funMap_zero {A : Type w₁} [Add A] [Biring A] (a : Fin 2 → A) :
    Language.Structure.funMap (L := biringLanguage) (0 : biringLanguage.Functions 2) a =
      Biring.mul₁ (a 0) (a 1) := by rfl

/-- Binary symbol `1 : biringLanguage.Functions 2` acts as `Biring.mul₂`. -/
@[grind =] lemma funMap_one {A : Type w₁} [Add A] [Biring A] (a : Fin 2 → A) :
    Language.Structure.funMap (L := biringLanguage) (1 : biringLanguage.Functions 2) a =
      Biring.mul₂ (a 0) (a 1) := by rfl

/-- Every additive group $A$ equipped with `Biring A` is an $\Omega$-group over
`biringLanguage`. -/
theorem isOmegaGroup (A : Type w₁) [AddGroup A] [Biring A] :
    IsOmegaGroup biringLanguage A :=
  isOmegaGroup_iff_forall_isPolyadditiveMap.mpr fun {n} ω ↦ match n, ω with
    | 2, ω => by
      rcases biringLanguage_functions_two_eq_zero_or_one ω with rfl | rfl
      · exact Biring.isPolyadditiveMap_mul₁ A
      · exact Biring.isPolyadditiveMap_mul₂ A
    | 0, ω => Empty.elim ω
    | 1, ω => Empty.elim ω
    | _ + 3, ω => Empty.elim ω

end Biring

end Birings

section OmegaRings

open _root_.FirstOrder

universe u₁ v₁ w₁ w₂

/-- An *$\Omega$-ring* (`IsOmegaRing L A`) over a first-order language $\mathcal{L}$ is a
non-unital non-associative ring $A$ equipped with an $\mathcal{L}$-structure in which every
function symbol $\omega$ of $\mathcal{L}$ acts polyadditively on $A$. -/
def IsOmegaRing (L : Language.{u₁, v₁}) (A : Type w₁)
    [NonUnitalNonAssocRing A] [Language.Structure L A] : Prop :=
  ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → A) (x y : A),
    Language.Structure.funMap ω (Function.update a i (x + y)) =
      Language.Structure.funMap ω (Function.update a i x) +
        Language.Structure.funMap ω (Function.update a i y)

/-- Definitional equality for `IsOmegaRing`. -/
lemma isOmegaRing_def (L : Language.{u₁, v₁}) (A : Type w₁)
    [NonUnitalNonAssocRing A] [Language.Structure L A] :
    IsOmegaRing L A =
      ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → A) (x y : A),
        Language.Structure.funMap ω (Function.update a i (x + y)) =
          Language.Structure.funMap ω (Function.update a i x) +
            Language.Structure.funMap ω (Function.update a i y) := by rfl

/-- Logical characterization of `IsOmegaRing`. -/
@[grind =] lemma isOmegaRing_iff {L : Language.{u₁, v₁}} {A : Type w₁}
    [NonUnitalNonAssocRing A] [Language.Structure L A] :
    IsOmegaRing L A ↔
      ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → A) (x y : A),
        Language.Structure.funMap ω (Function.update a i (x + y)) =
          Language.Structure.funMap ω (Function.update a i x) +
            Language.Structure.funMap ω (Function.update a i y) :=
  Iff.rfl

/-- Characterization of `IsOmegaRing` in terms of `IsPolyadditiveMap`. -/
lemma isOmegaRing_iff_forall_isPolyadditiveMap {L : Language.{u₁, v₁}} {A : Type w₁}
    [NonUnitalNonAssocRing A] [Language.Structure L A] :
    IsOmegaRing L A ↔
      ∀ ⦃n : ℕ⦄ (ω : L.Functions n),
        IsPolyadditiveMap (Language.Structure.funMap (M := A) ω) := by
  simp only [isOmegaRing_iff, isPolyadditiveMap_iff]

/-- Characterization of `IsOmegaRing L A` as `IsOmegaGroup L A` on a non-unital non-associative
ring $A$. -/
lemma isOmegaRing_iff_isOmegaGroup {L : Language.{u₁, v₁}} {A : Type w₁}
    [NonUnitalNonAssocRing A] [Language.Structure L A] :
    IsOmegaRing L A ↔ IsOmegaGroup L A := by
  simp only [isOmegaRing_iff, isOmegaGroup_iff]

/-- Every $\Omega$-ring over $\mathcal{L}$ is an $\Omega$-group over $\mathcal{L}$. -/
lemma IsOmegaRing.isOmegaGroup {L : Language.{u₁, v₁}} {A : Type w₁}
    [NonUnitalNonAssocRing A] [Language.Structure L A] (hA : IsOmegaRing L A) :
    IsOmegaGroup L A :=
  isOmegaRing_iff_isOmegaGroup.mp hA

/-- A binary direct product $A \times B$ of $\Omega$-rings over $\mathcal{L}$ is an $\Omega$-ring
over $\mathcal{L}$. -/
lemma IsOmegaRing.prod {L : Language.{u₁, v₁}} {A : Type w₁} {B : Type w₂}
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
    [Language.Structure L A] [Language.Structure L B]
    (hA : IsOmegaRing L A) (hB : IsOmegaRing L B) : IsOmegaRing L (A × B) :=
  isOmegaRing_iff_isOmegaGroup.mpr (hA.isOmegaGroup.prod hB.isOmegaGroup)

/-- An indexed direct product $\prod_{i : \iota} A_i$ of $\Omega$-rings over $\mathcal{L}$ is an
$\Omega$-ring over $\mathcal{L}$. -/
lemma IsOmegaRing.pi {L : Language.{u₁, v₁}} {ι : Type w₂} {A : ι → Type w₁}
    [∀ i, NonUnitalNonAssocRing (A i)] [∀ i, Language.Structure L (A i)]
    (hA : ∀ i, IsOmegaRing L (A i)) : IsOmegaRing L (∀ i, A i) :=
  isOmegaRing_iff_isOmegaGroup.mpr (IsOmegaGroup.pi fun i ↦ (hA i).isOmegaGroup)

/-- Every non-unital non-associative ring $A$ is an $\Omega$-ring over `mulLanguage`. -/
lemma isOmegaRing_mulLanguage (A : Type w₁) [NonUnitalNonAssocRing A] :
    IsOmegaRing mulLanguage A :=
  isOmegaRing_iff_isOmegaGroup.mpr (isOmegaGroup_mulLanguage A)

/-- Concrete satisfiability witness for `IsOmegaRing` over `mulLanguage` on $\mathbb{Z}$. -/
lemma exists_isOmegaRing_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : NonUnitalNonAssocRing A)
      (_ : Language.Structure mulLanguage A), IsOmegaRing mulLanguage A :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, isOmegaRing_mulLanguage ℤ⟩

/-- On $\mathbb{Z}$, `IsOmegaGroup.constOneMulStructure` does not form an $\Omega$-ring over
`mulLanguage`. -/
lemma not_isOmegaRing_constOneMulStructure :
    ¬ @IsOmegaRing mulLanguage ℤ _ IsOmegaGroup.constOneMulStructure :=
  fun h ↦ not_isOmegaGroup_constOneMulStructure
    (@IsOmegaRing.isOmegaGroup mulLanguage ℤ _ IsOmegaGroup.constOneMulStructure h)

/-- Concrete non-tautology witness for `IsOmegaRing` over `mulLanguage` on $\mathbb{Z}$. -/
lemma exists_not_isOmegaRing :
    ∃ (A : Type) (_ : Nontrivial A) (_ : NonUnitalNonAssocRing A)
      (_ : Language.Structure mulLanguage A), ¬ IsOmegaRing mulLanguage A :=
  ⟨ℤ, inferInstance, inferInstance, IsOmegaGroup.constOneMulStructure,
    not_isOmegaRing_constOneMulStructure⟩

/-- Construct a `NonUnitalNonAssocRing` on an Abelian group $A$ from a binary operation
`mul : A → A → A` that distributes on both the left and right over addition. -/
@[instance_reducible] def nonUnitalNonAssocRingOfDistrib {A : Type w₁} [AddCommGroup A]
    (mul : A → A → A)
    (hleft : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hright : ∀ a b c : A, mul (a + b) c = mul a c + mul b c) :
    NonUnitalNonAssocRing A where
  mul := mul
  left_distrib := hleft
  right_distrib := hright
  zero_mul a := ((isAdditiveMap_iff (f := fun x ↦ mul x a)).mpr fun x y ↦ hright x y a).map_zero
  mul_zero a := ((isAdditiveMap_iff (f := mul a)).mpr (hleft a)).map_zero

/-- Multiplication in `nonUnitalNonAssocRingOfDistrib mul hleft hright` equals `mul`. -/
@[simp] lemma nonUnitalNonAssocRingOfDistrib_mul {A : Type w₁} [AddCommGroup A] (mul : A → A → A)
    (hleft : ∀ a b c : A, mul a (b + c) = mul a b + mul a c)
    (hright : ∀ a b c : A, mul (a + b) c = mul a c + mul b c) :
    (nonUnitalNonAssocRingOfDistrib mul hleft hright).mul = mul := by rfl

/-- The first canonical non-unital non-associative ring structure on an Abelian-group biring $A$,
with multiplication `Biring.mul₁`. -/
@[instance_reducible] def Biring.toNonUnitalNonAssocRingFirst (A : Type w₁)
    [AddCommGroup A] [Biring A] : NonUnitalNonAssocRing A :=
  nonUnitalNonAssocRingOfDistrib (A := A) Biring.mul₁ Biring.left_distrib₁ Biring.right_distrib₁

/-- Definitional equality for `Biring.toNonUnitalNonAssocRingFirst`. -/
lemma Biring.toNonUnitalNonAssocRingFirst_def (A : Type w₁) [AddCommGroup A] [Biring A] :
    Biring.toNonUnitalNonAssocRingFirst A =
      nonUnitalNonAssocRingOfDistrib Biring.mul₁ Biring.left_distrib₁ Biring.right_distrib₁ := by
  rfl

/-- Multiplication in `Biring.toNonUnitalNonAssocRingFirst` equals `Biring.mul₁`. -/
lemma Biring.toNonUnitalNonAssocRingFirst_mul (A : Type w₁)
    [AddCommGroup A] [Biring A] :
    (Biring.toNonUnitalNonAssocRingFirst A).mul = Biring.mul₁ := by rfl

/-- Equipped with `Biring.toNonUnitalNonAssocRingFirst`, any Abelian-group biring $A$ is an
$\Omega$-ring over `biringLanguage`. -/
theorem Biring.isOmegaRing_first (A : Type w₁) [AddCommGroup A] [Biring A] :
    @IsOmegaRing biringLanguage A (Biring.toNonUnitalNonAssocRingFirst A) inferInstance :=
  (@isOmegaRing_iff_isOmegaGroup biringLanguage A
    (Biring.toNonUnitalNonAssocRingFirst A) inferInstance).mpr (Biring.isOmegaGroup A)

/-- The second canonical non-unital non-associative ring structure on an Abelian-group biring $A$,
with multiplication `Biring.mul₂`. -/
@[instance_reducible] def Biring.toNonUnitalNonAssocRingSecond (A : Type w₁)
    [AddCommGroup A] [Biring A] : NonUnitalNonAssocRing A :=
  nonUnitalNonAssocRingOfDistrib (A := A) Biring.mul₂ Biring.left_distrib₂ Biring.right_distrib₂

/-- Definitional equality for `Biring.toNonUnitalNonAssocRingSecond`. -/
lemma Biring.toNonUnitalNonAssocRingSecond_def (A : Type w₁) [AddCommGroup A] [Biring A] :
    Biring.toNonUnitalNonAssocRingSecond A =
      nonUnitalNonAssocRingOfDistrib Biring.mul₂ Biring.left_distrib₂ Biring.right_distrib₂ := by
  rfl

/-- Multiplication in `Biring.toNonUnitalNonAssocRingSecond` equals `Biring.mul₂`. -/
lemma Biring.toNonUnitalNonAssocRingSecond_mul (A : Type w₁)
    [AddCommGroup A] [Biring A] :
    (Biring.toNonUnitalNonAssocRingSecond A).mul = Biring.mul₂ := by rfl

/-- Equipped with `Biring.toNonUnitalNonAssocRingSecond`, any Abelian-group biring $A$ is an
$\Omega$-ring over `biringLanguage`. -/
theorem Biring.isOmegaRing_second (A : Type w₁) [AddCommGroup A] [Biring A] :
    @IsOmegaRing biringLanguage A (Biring.toNonUnitalNonAssocRingSecond A) inferInstance :=
  (@isOmegaRing_iff_isOmegaGroup biringLanguage A
    (Biring.toNonUnitalNonAssocRingSecond A) inferInstance).mpr (Biring.isOmegaGroup A)

/-- Passing to the swapped biring `Biring.swap` interchanges the first dual ring structure with the
second. -/
@[simp] lemma Biring.toNonUnitalNonAssocRingFirst_swap (A : Type w₁) [AddCommGroup A]
    [inst : Biring A] :
    @Biring.toNonUnitalNonAssocRingFirst A _ (@Biring.swap A _ inst) =
      Biring.toNonUnitalNonAssocRingSecond A := by rfl

/-- Passing to the swapped biring `Biring.swap` interchanges the second dual ring structure with the
first. -/
@[simp] lemma Biring.toNonUnitalNonAssocRingSecond_swap (A : Type w₁) [AddCommGroup A]
    [inst : Biring A] :
    @Biring.toNonUnitalNonAssocRingSecond A _ (@Biring.swap A _ inst) =
      Biring.toNonUnitalNonAssocRingFirst A := by rfl

end OmegaRings

section MatrixBirings

open _root_.FirstOrder

namespace Matrix

/-- **Matrix biring**: `Matrix n n D` over any non-unital non-associative semiring $D$
forms a `Biring` under standard matrix multiplication `(· * ·)` and entrywise Hadamard
multiplication `Matrix.hadamard`. -/
instance instBiring (n D : Type*) [Fintype n] [NonUnitalNonAssocSemiring D] :
    Biring (_root_.Matrix n n D) where
  mul₁ := (· * ·)
  mul₂ := _root_.Matrix.hadamard
  left_distrib₁ := _root_.Matrix.mul_add
  right_distrib₁ := _root_.Matrix.add_mul
  left_distrib₂ a b c := _root_.Matrix.hadamard_add a b c
  right_distrib₂ a b c := _root_.Matrix.add_hadamard c a b

/-- The first biring multiplication on square matrices is standard matrix multiplication. -/
@[simp, grind =] lemma biring_mul₁ {n D : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring D] (M N : _root_.Matrix n n D) :
    Biring.mul₁ M N = M * N := by rfl

/-- The second biring multiplication on square matrices is entrywise Hadamard multiplication. -/
@[simp, grind =] lemma biring_mul₂ {n D : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring D] (M N : _root_.Matrix n n D) :
    Biring.mul₂ M N = _root_.Matrix.hadamard M N := by rfl

/-- Standard matrix multiplication and Hadamard multiplication on `Matrix n n D`
satisfy `IsBiring`. -/
theorem isBiring (n D : Type*) [Fintype n] [NonUnitalNonAssocSemiring D] :
    IsBiring ((· * ·) : _root_.Matrix n n D → _root_.Matrix n n D → _root_.Matrix n n D)
      _root_.Matrix.hadamard :=
  Biring.isBiring (_root_.Matrix n n D)

/-- Square matrices `Matrix n n D` over a non-unital non-associative ring $D$ form an
$\Omega$-group over `biringLanguage`. -/
theorem isOmegaGroup_biring (n D : Type*) [Fintype n]
    [NonUnitalNonAssocRing D] : IsOmegaGroup biringLanguage (_root_.Matrix n n D) :=
  Biring.isOmegaGroup (_root_.Matrix n n D)

/-- On $2 \times 2$ integer matrices, standard matrix multiplication and entrywise Hadamard
multiplication are distinct operations ($J^2 \ne J \odot J$ for the all-ones matrix $J$). -/
lemma mul_ne_hadamard_fin_two_int :
    ((· * ·) : _root_.Matrix (Fin 2) (Fin 2) ℤ → _root_.Matrix (Fin 2) (Fin 2) ℤ →
      _root_.Matrix (Fin 2) (Fin 2) ℤ) ≠ _root_.Matrix.hadamard := by
  intro h
  let J : _root_.Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of fun _ _ ↦ 1
  have hJ : (J * J) 0 0 = _root_.Matrix.hadamard J J 0 0 :=
    congrFun (congrFun (congrFun (congrFun h J) J) 0) 0
  simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.hadamard_apply, J,
    _root_.Matrix.of_apply] at hJ
  omega

end Matrix

/-- Concrete satisfiability witness for `Biring` on the nontrivial Abelian group
`Matrix (Fin 2) (Fin 2) ℤ`. -/
lemma exists_biring_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A) (inst : Biring A),
      inst.mul₁ ≠ inst.mul₂ :=
  ⟨_root_.Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, inferInstance,
    Matrix.mul_ne_hadamard_fin_two_int⟩

/-- Concrete satisfiability witness for `IsBiring` with distinct binary operations on
`Matrix (Fin 2) (Fin 2) ℤ`. -/
lemma exists_isBiring_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A)
      (m : {p : (A → A → A) × (A → A → A) // p.1 ≠ p.2}), IsBiring m.1.1 m.1.2 :=
  ⟨_root_.Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance,
    ⟨((· * ·), _root_.Matrix.hadamard), Matrix.mul_ne_hadamard_fin_two_int⟩,
    Matrix.isBiring (Fin 2) ℤ⟩

/-- On $\mathbb{Z}$, the constant-one binary operations $(a, b) \mapsto 1$ do not satisfy
`IsBiring` since $1 \ne 1 + 1$. -/
lemma not_isBiring_const_one_int :
    ¬ IsBiring (fun _ _ : ℤ ↦ (1 : ℤ)) (fun _ _ : ℤ ↦ (1 : ℤ)) := by
  intro h
  have h0 : (1 : ℤ) = 1 + 1 := h.left_distrib₁ 0 0 0
  omega

/-- Concrete non-tautology witness for `IsBiring` on $\mathbb{Z}$. -/
lemma exists_not_isBiring :
    ∃ (A : Type) (_ : Nontrivial A) (_ : AddCommGroup A) (mul₁ mul₂ : A → A → A),
      ¬ IsBiring mul₁ mul₂ :=
  ⟨ℤ, inferInstance, inferInstance, fun _ _ ↦ 1, fun _ _ ↦ 1, not_isBiring_const_one_int⟩

end MatrixBirings

section OmegaRingModules

open _root_.FirstOrder

universe u₁ v₁ u₂ v₂ w₁ w₂

/-- An *$A$-module representation* (`IsOmegaRingModule f`) is an effective two-argument action map
$f \colon A \to M \to M$ satisfying $f(a \cdot b)(m) = f(a)(f(b)(m))$. -/
def IsOmegaRingModule {A : Type w₁} {M : Type w₂} [Mul A] (f : A → M → M) : Prop :=
  (∀ a b : A, (∀ m : M, f a m = f b m) → a = b) ∧
  ∀ (a b : A) (m : M), f (a * b) m = f a (f b m)

/-- Definitional equality for `IsOmegaRingModule`. -/
lemma isOmegaRingModule_def {A : Type w₁} {M : Type w₂} [Mul A] (f : A → M → M) :
    IsOmegaRingModule f =
      ((∀ a b : A, (∀ m : M, f a m = f b m) → a = b) ∧
      ∀ (a b : A) (m : M), f (a * b) m = f a (f b m)) := by rfl

/-- Logical characterization of `IsOmegaRingModule`. -/
@[grind =] lemma isOmegaRingModule_iff {A : Type w₁} {M : Type w₂} [Mul A] {f : A → M → M} :
    IsOmegaRingModule f ↔
      (∀ a b : A, (∀ m : M, f a m = f b m) → a = b) ∧
      ∀ (a b : A) (m : M), f (a * b) m = f a (f b m) := Iff.rfl

/-- An $A$-module representation is an effective action map. -/
lemma IsOmegaRingModule.isEffectiveMap {A : Type w₁} {M : Type w₂} [Mul A] {f : A → M → M}
    (hf : IsOmegaRingModule f) : _root_.OmegaGroupRepresentation.IsEffectiveMap f :=
  _root_.OmegaGroupRepresentation.isEffectiveMap_iff.mpr hf.1

/-- A bundled $T^*$-representation satisfying `IsOmegaRingModule` is effective. -/
lemma IsOmegaRingModule.isEffective {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {A : Type w₁} {M : Type w₂} [Add A] [Mul A] [Add M]
    [Language.Structure L₁ A] [Language.Structure L₁ M] [Language.Structure L₂ M]
    {f : _root_.OmegaGroupRepresentation L₁ L₂ A M} (hf : IsOmegaRingModule f) : f.IsEffective :=
  _root_.OmegaGroupRepresentation.isEffective_iff.mpr hf.1

/-- An $A$-module representation maps multiplication in $A$ to composition of actions on $M$. -/
lemma IsOmegaRingModule.map_mul {A : Type w₁} {M : Type w₂} [Mul A] {f : A → M → M}
    (hf : IsOmegaRingModule f) (a b : A) (m : M) :
    f (a * b) m = f a (f b m) :=
  hf.2 a b m

/-- **Associativity from a module representation**: if $f \colon A \to M \to M$ is an $A$-module
representation, then multiplication on $A$ is associative:
$(a \cdot b) \cdot c = a \cdot (b \cdot c)$. -/
theorem IsOmegaRingModule.mul_assoc {A : Type w₁} {M : Type w₂} [Mul A] {f : A → M → M}
    (hf : IsOmegaRingModule f) (a b c : A) : (a * b) * c = a * (b * c) :=
  hf.1 _ _ fun m ↦ by
    rw [hf.map_mul (a * b) c m, hf.map_mul a b (f c m), ← hf.map_mul b c m,
      ← hf.map_mul a (b * c) m]

/-- On any monoid $R$, left multiplication $(a, b) \mapsto a \cdot b$ is an $R$-module
representation. -/
lemma isOmegaRingModule_mul (R : Type*) [Monoid R] :
    IsOmegaRingModule ((· * ·) : R → R → R) :=
  ⟨_root_.OmegaGroupRepresentation.isEffectiveMap_iff.mp
      (_root_.OmegaGroupRepresentation.isEffectiveMap_mul R),
    fun a b m ↦ mul_assoc a b m⟩

/-- On any Boolean ring $R$, `OmegaGroupRepresentation.mulLeftBooleanRing R` is an $R$-module
representation. -/
lemma isOmegaRingModule_mulLeftBooleanRing (R : Type*) [BooleanRing R] :
    IsOmegaRingModule (_root_.OmegaGroupRepresentation.mulLeftBooleanRing R) := by
  rw [_root_.OmegaGroupRepresentation.mulLeftBooleanRing_def]
  exact isOmegaRingModule_mul R

/-- Concrete satisfiability witness for `IsOmegaRingModule` on a `(mulLanguage, mulLanguage)`
$T^*$-representation on `AsBoolRing (Set ℕ)`. -/
lemma exists_isOmegaRingModule_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (_ : Ring A) (_ : Language.Structure mulLanguage A)
      (f : _root_.OmegaGroupRepresentation mulLanguage mulLanguage A A),
      IsOmegaRingModule f :=
  ⟨AsBoolRing (Set ℕ), ofBoolRing.nontrivial, inferInstance, inferInstance,
    _root_.OmegaGroupRepresentation.mulLeftBooleanRing (AsBoolRing (Set ℕ)),
    isOmegaRingModule_mulLeftBooleanRing (AsBoolRing (Set ℕ))⟩

/-- On any nontrivial carrier $A$ with multiplication, the constant zero action into $M$ is not an
$A$-module representation. -/
lemma not_isOmegaRingModule_const_zero (A M : Type*) [Nontrivial A] [Mul A] [Zero M] :
    ¬ IsOmegaRingModule (fun (_ : A) (_ : M) ↦ (0 : M)) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  exact fun hf ↦ hxy (hf.1 x y fun _ ↦ rfl)

/-- On any nontrivial carrier $A$ with addition and multiplication, the constant zero
$T^*$-representation `OmegaGroupRepresentation.zeroMulLanguage A M` is not an $A$-module
representation. -/
lemma not_isOmegaRingModule_zeroMulLanguage (A M : Type*) [Nontrivial A] [Add A] [Mul A]
    [NonUnitalNonAssocSemiring M] :
    ¬ IsOmegaRingModule (_root_.OmegaGroupRepresentation.zeroMulLanguage A M) := by
  rw [_root_.OmegaGroupRepresentation.zeroMulLanguage_def]
  exact not_isOmegaRingModule_const_zero A M

/-- Concrete non-tautology witness for `IsOmegaRingModule` on a `(mulLanguage, mulLanguage)`
$T^*$-representation on `AsBoolRing (Set ℕ)`. -/
lemma exists_not_isOmegaRingModule :
    ∃ (A : Type) (_ : Nontrivial A) (_ : Ring A) (_ : Language.Structure mulLanguage A)
      (f : _root_.OmegaGroupRepresentation mulLanguage mulLanguage A A),
      ¬ IsOmegaRingModule f := by
  have : Nontrivial (AsBoolRing (Set ℕ)) := ofBoolRing.nontrivial
  exact ⟨AsBoolRing (Set ℕ), this, inferInstance, inferInstance,
    _root_.OmegaGroupRepresentation.zeroMulLanguage (AsBoolRing (Set ℕ)) (AsBoolRing (Set ℕ)),
    not_isOmegaRingModule_zeroMulLanguage (AsBoolRing (Set ℕ)) (AsBoolRing (Set ℕ))⟩

/-- **Left distributivity from an effective representation**: $a(b + c) = ab + ac$. -/
theorem OmegaGroupRepresentation.left_distrib_of_effective_representation
    {A₁ : Type w₁} {A₂ : Type w₂} [Add A₁] [Mul A₁] [Add A₂] {f : A₁ → A₂ → A₂}
    (hadd_left : ∀ (a b : A₁) (x : A₂), f (a + b) x = f a x + f b x)
    (hadd_right : ∀ (a : A₁) (x y : A₂), f a (x + y) = f a x + f a y)
    (heff : ∀ a b : A₁, (∀ x : A₂, f a x = f b x) → a = b)
    (hmul : ∀ (a b : A₁) (x : A₂), f (a * b) x = f a (f b x))
    (a b c : A₁) : a * (b + c) = a * b + a * c :=
  heff _ _ fun x ↦ by
    rw [hmul a (b + c) x, hadd_left b c x, hadd_right a (f b x) (f c x),
      ← hmul a b x, ← hmul a c x, ← hadd_left (a * b) (a * c) x]

/-- **Right distributivity from an effective representation**: $(a + b)c = ac + bc$. -/
theorem OmegaGroupRepresentation.right_distrib_of_effective_representation
    {A₁ : Type w₁} {A₂ : Type w₂} [Add A₁] [Mul A₁] [Add A₂] {f : A₁ → A₂ → A₂}
    (hadd_left : ∀ (a b : A₁) (x : A₂), f (a + b) x = f a x + f b x)
    (heff : ∀ a b : A₁, (∀ x : A₂, f a x = f b x) → a = b)
    (hmul : ∀ (a b : A₁) (x : A₂), f (a * b) x = f a (f b x))
    (a b c : A₁) : (a + b) * c = a * c + b * c :=
  heff _ _ fun x ↦ by
    rw [hmul (a + b) c x, hadd_left a b (f c x), ← hmul a c x, ← hmul b c x,
      ← hadd_left (a * c) (b * c) x]

/-- Any Abelian group $A_1$ with multiplication admitting a $T^*$-representation
$f \colon A_1 \to^* A_2$ that is an $A_1$-module representation is a non-unital non-associative
ring. -/
@[instance_reducible] def OmegaGroupRepresentation.toNonUnitalNonAssocRing
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {A₁ : Type w₁} {A₂ : Type w₂} [AddCommGroup A₁] [Mul A₁] [Add A₂]
    [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]
    (f : _root_.OmegaGroupRepresentation L₁ L₂ A₁ A₂) (hf : IsOmegaRingModule f) :
    NonUnitalNonAssocRing A₁ :=
  nonUnitalNonAssocRingOfDistrib Mul.mul
    (OmegaGroupRepresentation.left_distrib_of_effective_representation
      f.map_add_left f.map_add_right
      (_root_.OmegaGroupRepresentation.isEffective_iff.mp hf.isEffective) hf.map_mul)
    (OmegaGroupRepresentation.right_distrib_of_effective_representation
      f.map_add_left
      (_root_.OmegaGroupRepresentation.isEffective_iff.mp hf.isEffective) hf.map_mul)

/-- Multiplication in `OmegaGroupRepresentation.toNonUnitalNonAssocRing` agrees with the ambient
multiplication on $A_1$. -/
@[simp] lemma OmegaGroupRepresentation.toNonUnitalNonAssocRing_mul
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {A₁ : Type w₁} {A₂ : Type w₂} [AddCommGroup A₁] [Mul A₁] [Add A₂]
    [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]
    (f : _root_.OmegaGroupRepresentation L₁ L₂ A₁ A₂) (hf : IsOmegaRingModule f) :
    (OmegaGroupRepresentation.toNonUnitalNonAssocRing f hf).mul = (· * ·) := by rfl

/-- Any Abelian group $A_1$ with multiplication admitting a $T^*$-representation
$f \colon A_1 \to^* A_2$ that is an $A_1$-module representation is an associative non-unital
ring. -/
@[instance_reducible] def OmegaGroupRepresentation.toNonUnitalRing
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {A₁ : Type w₁} {A₂ : Type w₂} [AddCommGroup A₁] [Mul A₁] [Add A₂]
    [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]
    (f : _root_.OmegaGroupRepresentation L₁ L₂ A₁ A₂) (hf : IsOmegaRingModule f) :
    NonUnitalRing A₁ :=
  { OmegaGroupRepresentation.toNonUnitalNonAssocRing f hf with
    mul_assoc := hf.mul_assoc }

/-- The underlying `NonUnitalNonAssocRing` of `toNonUnitalRing f hf` is
`toNonUnitalNonAssocRing f hf`. -/
lemma OmegaGroupRepresentation.toNonUnitalRing_def
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {A₁ : Type w₁} {A₂ : Type w₂} [AddCommGroup A₁] [Mul A₁] [Add A₂]
    [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]
    (f : _root_.OmegaGroupRepresentation L₁ L₂ A₁ A₂) (hf : IsOmegaRingModule f) :
    (OmegaGroupRepresentation.toNonUnitalRing f hf).toNonUnitalNonAssocRing =
      OmegaGroupRepresentation.toNonUnitalNonAssocRing f hf := by rfl

/-- Multiplication in `OmegaGroupRepresentation.toNonUnitalRing` agrees with the ambient
multiplication on $A_1$. -/
lemma OmegaGroupRepresentation.toNonUnitalRing_mul
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {A₁ : Type w₁} {A₂ : Type w₂} [AddCommGroup A₁] [Mul A₁] [Add A₂]
    [Language.Structure L₁ A₁] [Language.Structure L₁ A₂] [Language.Structure L₂ A₂]
    (f : _root_.OmegaGroupRepresentation L₁ L₂ A₁ A₂) (hf : IsOmegaRingModule f) :
    (OmegaGroupRepresentation.toNonUnitalRing f hf).mul = (· * ·) := by rfl

end OmegaRingModules

end PaperLib
