module

public import PaperLib.AlgebraicGeometry.Prismatization.Prism
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Regular.Basic
import Mathlib.Algebra.Regular.SMul
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# `δ`-Rings, Oriented Bounded Prisms, and the Nygaard Filtration

This module develops the foundational commutative algebra of Joyal–Bhatt–Scholze `p`-typical
`δ`-rings, oriented bounded prisms, and the multiplicative decreasing Nygaard filtration together
with its Frobenius-twist exactness and explicit crystalline and Breuil–Kisin witnesses.

## Main declarations
* `RingTheory.PrismNygaardReesSen.DeltaRingStruct`: bundled `p`-typical `δ`-ring structure with
  Frobenius lift, equivalence with `DeltaRing p A`, `p`-torsion-free Frobenius-lift equivalence
  `equivFrobeniusLift`, rank-two Witt-vector section equivalence `equivWittTwoSection`, and
  functoriality (`IsHom`).
* `RingTheory.PrismNygaardReesSen.OrientedBoundedPrism`: bundled oriented bounded prism `(A, (d))`
  bridging to `IsBoundedPrism` and `IsOrientablePrism`, generator uniqueness up to units, and
  crystalline prism construction.
* `RingTheory.PrismNygaardReesSen.nygaardIdeal`, `RingTheory.PrismNygaardReesSen.nygaardFiltration`,
  `RingTheory.PrismNygaardReesSen.FrobeniusTwistMod`,
  `RingTheory.PrismNygaardReesSen.nygaardTwistSubmodule`,
  `RingTheory.PrismNygaardReesSen.nygaardFiltration_multiplicative_idealDiv`, and
  `RingTheory.PrismNygaardReesSen.nygaardGradedPiece_frobeniusTwist_iso`.
* Explicit evaluations on the crystalline prism `(ℤ_[p], (p))` and Breuil–Kisin Eisenstein prisms
  `(ℤ_[p]⟦X⟧, (E))`, including sharp witnesses separating the untwisted and Frobenius-twisted
  `d`-divisibility properties of the Nygaard filtration.

All results are proved under standard Lean axioms.
-/

public section

namespace RingTheory.PrismNygaardReesSen

open scoped nonZeroDivisors TensorProduct Pointwise

universe u v w

/-! ## Section 1: Joyal–Bhatt–Scholze `p`-Typical `δ`-Rings -/

/-- A bundled `p`-typical `δ`-ring structure on a commutative ring `A` at a prime `p`. -/
structure DeltaRingStruct (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] where
  /-- The `p`-derivation `δ : A → A`. -/
  delta : A → A
  /-- `δ(0) = 0`. -/
  delta_zero : delta 0 = 0
  /-- `δ(1) = 0`. -/
  delta_one : delta 1 = 0
  /-- Additive carry identity `δ(x + y) = δ(x) + δ(y) - carry p x y`. -/
  delta_add : ∀ x y : A, delta (x + y) = delta x + delta y - DeltaRing.carry p x y
  /-- Multiplicative law `δ(x * y) = x^p * δ(y) + y^p * δ(x) + p * δ(x) * δ(y)`. -/
  delta_mul : ∀ x y : A,
    delta (x * y) = x ^ p * delta y + y ^ p * delta x + (p : A) * delta x * delta y

namespace DeltaRingStruct

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]

/-- Two `DeltaRingStruct p A` structures with the same `p`-derivation are equal. -/
@[ext]
theorem ext {S₁ S₂ : DeltaRingStruct p A} (h : ∀ x : A, S₁.delta x = S₂.delta x) : S₁ = S₂ := by
  cases S₁; cases S₂; congr; exact funext h

/-- Converts a bundled `DeltaRingStruct p A` into a `DeltaRing p A` instance. -/
@[expose, instance_reducible]
def toDeltaRing (S : DeltaRingStruct p A) : DeltaRing p A where
  delta' := S.delta
  delta_zero' := S.delta_zero
  delta_one' := S.delta_one
  delta_add' := S.delta_add
  delta_mul' := S.delta_mul

/-- Converts a `DeltaRing p A` instance into a bundled `DeltaRingStruct p A`. -/
@[expose]
def ofDeltaRing (inst : DeltaRing p A) : DeltaRingStruct p A where
  delta := @DeltaRing.delta p _ A _ inst
  delta_zero := @DeltaRing.delta_zero p _ A _ inst
  delta_one := @DeltaRing.delta_one p _ A _ inst
  delta_add := @DeltaRing.delta_add p _ A _ inst
  delta_mul := @DeltaRing.delta_mul p _ A _ inst

/-- Evaluation of `DeltaRing.delta` on `S.toDeltaRing` equals `S.delta`. -/
theorem delta_toDeltaRing (S : DeltaRingStruct p A) (x : A) :
    @DeltaRing.delta p _ A _ S.toDeltaRing x = S.delta x := by
  let _ := S.toDeltaRing; rfl

/-- Evaluation of `(ofDeltaRing inst).delta` equals `DeltaRing.delta`. -/
@[simp]
theorem ofDeltaRing_delta (inst : DeltaRing p A) (x : A) :
    (ofDeltaRing inst).delta x = @DeltaRing.delta p _ A _ inst x := rfl

/-- Equivalence between bundled `DeltaRingStruct p A` and `DeltaRing p A`. -/
@[expose]
def equivDeltaRing : DeltaRingStruct p A ≃ DeltaRing p A where
  toFun := toDeltaRing
  invFun := ofDeltaRing
  left_inv _ := by ext _; rfl
  right_inv _ := by apply DeltaRing.ext; intro _; rfl

/-- Applying `equivDeltaRing` yields `toDeltaRing`. -/
@[simp, grind =]
theorem equivDeltaRing_apply (S : DeltaRingStruct p A) :
    equivDeltaRing S = S.toDeltaRing := rfl

/-- Applying `equivDeltaRing.symm` yields `ofDeltaRing`. -/
@[simp, grind =]
theorem equivDeltaRing_symm_apply (inst : DeltaRing p A) :
    equivDeltaRing.symm inst = ofDeltaRing inst := rfl

/-- The Frobenius lift `φ(x) = x ^ p + p * δ(x)` associated to `S : DeltaRingStruct p A`. -/
@[expose]
def frobeniusLift (S : DeltaRingStruct p A) : A →+* A :=
  @DeltaRing.frobeniusLift p _ A _ S.toDeltaRing

/-- Evaluation formula `S.frobeniusLift x = x ^ p + p * S.delta x`. -/
@[simp, grind =]
theorem frobeniusLift_apply (S : DeltaRingStruct p A) (x : A) :
    S.frobeniusLift x = x ^ p + (p : A) * S.delta x := rfl

/-- Identity `S.frobeniusLift x - x ^ p = p * S.delta x`. -/
theorem frobeniusLift_sub_pow (S : DeltaRingStruct p A) (x : A) :
    S.frobeniusLift x - x ^ p = (p : A) * S.delta x := by rw [frobeniusLift_apply]; ring

/-- The Frobenius lift of `S` coincides with `DeltaRing.frobeniusLift` on `S.toDeltaRing`. -/
theorem frobeniusLift_eq_deltaRing (S : DeltaRingStruct p A) :
    S.frobeniusLift = @DeltaRing.frobeniusLift p _ A _ S.toDeltaRing := rfl

/-- Commutation of the Frobenius lift and the `p`-derivation: `φ(δ(x)) = δ(φ(x))`. -/
theorem frobeniusLift_delta (S : DeltaRingStruct p A) (x : A) :
    S.frobeniusLift (S.delta x) = S.delta (S.frobeniusLift x) :=
  @DeltaRing.frobeniusLift_delta p _ A _ S.toDeltaRing x

/-- Constructs a `DeltaRingStruct p A` on a `p`-torsion-free ring from a Frobenius lift `φ`
and explicit derivation `d` satisfying `φ(x) = x ^ p + p * d(x)`. -/
@[expose]
def ofFrobeniusLift (hp : IsSMulRegular A (p : A)) (φ : A →+* A) (d : A → A)
    (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) : DeltaRingStruct p A :=
  ofDeltaRing (DeltaRing.ofFrobeniusLift p hp φ d hd)

/-- The `p`-derivation of `ofFrobeniusLift hp φ d hd` equals `d`. -/
@[simp, grind =]
theorem ofFrobeniusLift_delta (hp : IsSMulRegular A (p : A)) (φ : A →+* A) (d : A → A)
    (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) (x : A) :
    (ofFrobeniusLift hp φ d hd).delta x = d x := rfl

/-- The Frobenius lift of `ofFrobeniusLift hp φ d hd` equals `φ`. -/
@[simp, grind =]
theorem ofFrobeniusLift_frobeniusLift (hp : IsSMulRegular A (p : A)) (φ : A →+* A) (d : A → A)
    (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) :
    (ofFrobeniusLift hp φ d hd).frobeniusLift = φ := by ext x; exact (hd x).symm

/-- On a `p`-torsion-free ring, two `DeltaRingStruct p A` with the same Frobenius lift coincide. -/
theorem ext_of_isSMulRegular (hp : IsSMulRegular A (p : A)) {S₁ S₂ : DeltaRingStruct p A}
    (hφ : S₁.frobeniusLift = S₂.frobeniusLift) : S₁ = S₂ :=
  equivDeltaRing.injective
    (DeltaRing.ext_of_isSMulRegular hp (inst₁ := S₁.toDeltaRing) (inst₂ := S₂.toDeltaRing) hφ)

/-- Equivalence between `δ`-ring structures and Frobenius lifts on a `p`-torsion-free ring. -/
@[expose]
noncomputable def equivFrobeniusLift (hp : IsSMulRegular A (p : A)) :
    DeltaRingStruct p A ≃ { φ : A →+* A // ∀ x : A, ∃ y : A, φ x - x ^ p = (p : A) * y } where
  toFun S := ⟨S.frobeniusLift, fun x ↦ ⟨S.delta x, S.frobeniusLift_sub_pow x⟩⟩
  invFun φ := ofDeltaRing <| DeltaRing.ofFrobeniusLiftExists p hp φ.1 fun x ↦
    let ⟨y, hy⟩ := φ.2 x
    ⟨y, eq_add_of_sub_eq' hy⟩
  left_inv _ := ext_of_isSMulRegular hp (DeltaRing.frobeniusLift_ofFrobeniusLiftExists hp _ _)
  right_inv φ := Subtype.ext (DeltaRing.frobeniusLift_ofFrobeniusLiftExists hp φ.1 _)

/-- Applying `equivFrobeniusLift` returns `S.frobeniusLift`. -/
@[simp, grind =]
theorem equivFrobeniusLift_apply_coe (hp : IsSMulRegular A (p : A)) (S : DeltaRingStruct p A) :
    (equivFrobeniusLift hp S : A →+* A) = S.frobeniusLift := rfl

/-- The Frobenius lift of `(equivFrobeniusLift hp).symm φ` equals `φ.1`. -/
@[simp, grind =]
theorem equivFrobeniusLift_symm_frobeniusLift (hp : IsSMulRegular A (p : A))
    (φ : { φ : A →+* A // ∀ x : A, ∃ y : A, φ x - x ^ p = (p : A) * y }) :
    ((equivFrobeniusLift hp).symm φ).frobeniusLift = φ.1 :=
  DeltaRing.frobeniusLift_ofFrobeniusLiftExists hp φ.1 _

/-- Joyal's equivalence between `δ`-ring structures on `A` and ring sections of `W₂(A) → A`. -/
noncomputable def equivWittTwoSection :
    DeltaRingStruct p A ≃
      { s : A →+* TruncatedWittVector p 2 A // ∀ a : A, (s a).coeff 0 = a } :=
  equivDeltaRing.trans DeltaRing.equivWittTwoSection

/-- The 0-th Witt coordinate of `equivWittTwoSection S` is the identity. -/
@[simp, grind =]
theorem equivWittTwoSection_coeff_zero (S : DeltaRingStruct p A) (a : A) :
    ((equivWittTwoSection S : A →+* TruncatedWittVector p 2 A) a).coeff 0 = a :=
  @DeltaRing.wittTwoSection_coeff_zero p _ A _ S.toDeltaRing a

/-- The 1-st Witt coordinate of `equivWittTwoSection S` is `S.delta`. -/
@[simp, grind =]
theorem equivWittTwoSection_coeff_one (S : DeltaRingStruct p A) (a : A) :
    ((equivWittTwoSection S : A →+* TruncatedWittVector p 2 A) a).coeff 1 = S.delta a :=
  @DeltaRing.wittTwoSection_coeff_one p _ A _ S.toDeltaRing a

/-- The `p`-derivation recovered from a `W₂`-section `s` is its 1-st Witt coordinate. -/
@[simp, grind =]
theorem equivWittTwoSection_symm_delta
    (s : { s : A →+* TruncatedWittVector p 2 A // ∀ a : A, (s a).coeff 0 = a }) (a : A) :
    (equivWittTwoSection.symm s).delta a = (s.1 a).coeff 1 :=
  DeltaRing.delta_ofWittTwoSection s.1 s.2 a

/-- Predicate asserting that a ring homomorphism `f : A →+* B` is a morphism of `δ`-rings. -/
def IsHom {B : Type v} [CommRing B] (S : DeltaRingStruct p A) (T : DeltaRingStruct p B)
    (f : A →+* B) : Prop :=
  ∀ x : A, f (S.delta x) = T.delta (f x)

/-- Unfolding lemma for `DeltaRingStruct.IsHom`. -/
theorem isHom_def {B : Type v} [CommRing B] (S : DeltaRingStruct p A) (T : DeltaRingStruct p B)
    (f : A →+* B) : IsHom S T f ↔ ∀ x : A, f (S.delta x) = T.delta (f x) := Iff.rfl

/-- Characterization of `DeltaRingStruct.IsHom`. -/
@[simp, grind =]
theorem isHom_iff {B : Type v} [CommRing B] {S : DeltaRingStruct p A} {T : DeltaRingStruct p B}
    {f : A →+* B} : IsHom S T f ↔ ∀ x : A, f (S.delta x) = T.delta (f x) := Iff.rfl

/-- The identity ring homomorphism is a `δ`-ring homomorphism. -/
theorem IsHom.id (S : DeltaRingStruct p A) : IsHom S S (RingHom.id A) := fun _ ↦ rfl

/-- Composition of `δ`-ring homomorphisms is a `δ`-ring homomorphism. -/
theorem IsHom.comp {B : Type v} {C : Type w} [CommRing B] [CommRing C]
    {S : DeltaRingStruct p A} {T : DeltaRingStruct p B} {U : DeltaRingStruct p C}
    {f : A →+* B} {g : B →+* C} (hg : IsHom T U g) (hf : IsHom S T f) :
    IsHom S U (g.comp f) := fun x ↦ by simp only [RingHom.comp_apply, hf x, hg (f x)]

/-- Every `δ`-ring homomorphism commutes with Frobenius lifts. -/
theorem IsHom.map_frobeniusLift {B : Type v} [CommRing B]
    {S : DeltaRingStruct p A} {T : DeltaRingStruct p B} {f : A →+* B}
    (hf : IsHom S T f) (x : A) : f (S.frobeniusLift x) = T.frobeniusLift (f x) := by
  simp only [frobeniusLift_apply, map_add, map_pow, map_mul, map_natCast, hf x]

/-- Into a `p`-torsion-free `δ`-ring, commuting with Frobenius lifts implies `IsHom`. -/
theorem isHom_of_map_frobeniusLift {B : Type v} [CommRing B]
    {S : DeltaRingStruct p A} {T : DeltaRingStruct p B} {f : A →+* B}
    (hpB : IsSMulRegular B (p : B))
    (hφ : ∀ x : A, f (S.frobeniusLift x) = T.frobeniusLift (f x)) : IsHom S T f := fun x ↦ by
  have hx := hφ x
  simp only [frobeniusLift_apply, map_add, map_pow, map_mul, map_natCast, add_right_inj] at hx
  exact hpB (by simpa only [smul_eq_mul] using hx)

/-! ## Section 2: Distinguished Elements & Oriented Bounded Prisms -/

/-- An element `d : A` is distinguished for `S : DeltaRingStruct p A` if `S.delta d` is a unit. -/
@[expose]
def IsDistinguished (S : DeltaRingStruct p A) (d : A) : Prop := IsUnit (S.delta d)

/-- Unfolding lemma for `DeltaRingStruct.IsDistinguished`. -/
theorem isDistinguished_def (S : DeltaRingStruct p A) (d : A) :
    S.IsDistinguished d ↔ IsUnit (S.delta d) := Iff.rfl

/-- Characterization of distinguished elements as those with `S.delta d` a unit. -/
@[simp, grind =]
theorem isDistinguished_iff (S : DeltaRingStruct p A) (d : A) :
    S.IsDistinguished d ↔ IsUnit (S.delta d) := Iff.rfl

/-- Compatibility of `DeltaRingStruct.IsDistinguished` with `DeltaRing.IsDistinguished`. -/
theorem isDistinguished_iff_deltaRing (S : DeltaRingStruct p A) (d : A) :
    S.IsDistinguished d ↔ @DeltaRing.IsDistinguished p _ A _ S.toDeltaRing d := Iff.rfl

/-- If `d` is distinguished for `S`, then `(p : A) ∈ Ideal.span {d, S.frobeniusLift d}`. -/
theorem IsDistinguished.p_mem_span_frobeniusLift {S : DeltaRingStruct p A} {d : A}
    (hd : S.IsDistinguished d) : (p : A) ∈ Ideal.span {d, S.frobeniusLift d} :=
  @DeltaRing.IsDistinguished.p_mem_span_frobeniusLift p _ A _ S.toDeltaRing d hd

/-- When `p` and `d` lie in the Jacobson radical, `d` is distinguished iff `p ∈ (d, φ(d))`. -/
theorem isDistinguished_iff_p_mem_span (S : DeltaRingStruct p A) {d : A}
    (hp : (p : A) ∈ Ideal.jacobson ⊥) (hd : d ∈ Ideal.jacobson ⊥) :
    S.IsDistinguished d ↔ (p : A) ∈ Ideal.span {d, S.frobeniusLift d} :=
  @DeltaRing.isDistinguished_iff_p_mem_span p _ A _ S.toDeltaRing d hp hd

/-- Under Jacobson-radical hypotheses, being distinguished is invariant under unit multiples. -/
theorem isDistinguished_mul_of_isUnit_iff (S : DeltaRingStruct p A) {d : A}
    (hp : (p : A) ∈ Ideal.jacobson ⊥) (hd : d ∈ Ideal.jacobson ⊥) {u : A} (hu : IsUnit u) :
    S.IsDistinguished (u * d) ↔ S.IsDistinguished d :=
  @DeltaRing.isDistinguished_mul_of_isUnit_iff p _ A _ S.toDeltaRing d hp hd u hu

/-- Whenever `(p : A)` lies in the Jacobson radical, `(p : A)` is distinguished. -/
theorem isDistinguished_natCast_p (S : DeltaRingStruct p A) (hp : (p : A) ∈ Ideal.jacobson ⊥) :
    S.IsDistinguished (p : A) :=
  @DeltaRing.isDistinguished_natCast_p p _ A _ S.toDeltaRing hp

end DeltaRingStruct

/-- An oriented bounded prism `(A, (d))` at a prime `p`: a bundled `δ`-ring `A` together with
a distinguished nonzerodivisor `d` such that `A` is derived `(p, d)`-complete and `A ⧸ (d)` has
bounded `p^∞`-torsion. -/
structure OrientedBoundedPrism (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] where
  /-- Underlying `p`-typical `δ`-ring structure on `A`. -/
  deltaStruct : DeltaRingStruct p A
  /-- Orientation generator `d` of the prism ideal `I = (d)`. -/
  d : A
  /-- The generator `d` is a nonzerodivisor in `A`. -/
  d_mem_nonZeroDivisors : d ∈ A⁰
  /-- The generator `d` is distinguished for `deltaStruct`. -/
  d_distinguished : deltaStruct.IsDistinguished d
  /-- Derived `(p, d)`-completeness of `A`. -/
  derivedComplete : TauCeti.IsDerivedComplete (Ideal.span {(p : A), d}) A
  /-- Bounded `p^∞`-torsion of the quotient ring `A ⧸ (d)`. -/
  boundedPTorsion : Module.HasBoundedPTorsion p (A ⧸ Ideal.span {d})

namespace OrientedBoundedPrism

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]

/-- The principal prism ideal `Ideal.span {P.d}` of an oriented bounded prism `P`. -/
def prismIdeal (P : OrientedBoundedPrism p A) : Ideal A := Ideal.span {P.d}

/-- Unfolding lemma for `prismIdeal`. -/
theorem prismIdeal_def (P : OrientedBoundedPrism p A) : P.prismIdeal = Ideal.span {P.d} := by
  unfold prismIdeal; rfl

/-- Membership criterion for `P.prismIdeal`. -/
@[simp, grind =]
theorem mem_prismIdeal_iff (P : OrientedBoundedPrism p A) {x : A} :
    x ∈ P.prismIdeal ↔ P.d ∣ x := by rw [prismIdeal_def, Ideal.mem_span_singleton]

/-- Every `OrientedBoundedPrism` gives an `IsPrism` instance on `Ideal.span {P.d}`. -/
theorem toIsPrism (P : OrientedBoundedPrism p A) :
    @IsPrism p _ A _ P.deltaStruct.toDeltaRing (Ideal.span {P.d}) :=
  (@isPrism_span_singleton_iff p _ A _ P.deltaStruct.toDeltaRing P.d
    P.d_mem_nonZeroDivisors P.derivedComplete).mpr P.d_distinguished

/-- Every `OrientedBoundedPrism` gives an `IsBoundedPrism` instance on `Ideal.span {P.d}`. -/
theorem toIsBoundedPrism (P : OrientedBoundedPrism p A) :
    @IsBoundedPrism p _ A _ P.deltaStruct.toDeltaRing (Ideal.span {P.d}) :=
  @IsBoundedPrism.mk p _ A _ P.deltaStruct.toDeltaRing (Ideal.span {P.d})
    P.toIsPrism P.boundedPTorsion

/-- Every `OrientedBoundedPrism` gives an `IsOrientablePrism` instance on `Ideal.span {P.d}`. -/
theorem toIsOrientablePrism (P : OrientedBoundedPrism p A) :
    @IsOrientablePrism p _ A _ P.deltaStruct.toDeltaRing (Ideal.span {P.d}) :=
  @IsOrientablePrism.mk p _ A _ P.deltaStruct.toDeltaRing (Ideal.span {P.d})
    P.toIsPrism ⟨⟨P.d, rfl⟩⟩

/-- Constructs an `OrientedBoundedPrism` from an `IsBoundedPrism` on a principal ideal `(d)`. -/
@[expose]
def ofIsBoundedPrism (S : DeltaRingStruct p A) (d : A)
    (h : @IsBoundedPrism p _ A _ S.toDeltaRing (Ideal.span {d})) :
    OrientedBoundedPrism p A where
  deltaStruct := S
  d := d
  d_mem_nonZeroDivisors :=
    @IsPrism.mem_nonZeroDivisors_of_span p _ A _ S.toDeltaRing d h.toIsPrism
  d_distinguished :=
    @IsPrism.isDistinguished_of_span p _ A _ S.toDeltaRing d h.toIsPrism
  derivedComplete := by
    rw [Ideal.span_insert]
    exact @IsPrism.derivedComplete p _ A _ S.toDeltaRing (Ideal.span {d}) h.toIsPrism
  boundedPTorsion := h.boundedPTorsion

/-- Equivalence of `OrientedBoundedPrism` existence and `IsBoundedPrism p (Ideal.span {d})`. -/
theorem orientedBoundedPrism_iff_isBoundedPrism (S : DeltaRingStruct p A) (d : A) :
    Nonempty { P : OrientedBoundedPrism p A // P.deltaStruct = S ∧ P.d = d } ↔
      @IsBoundedPrism p _ A _ S.toDeltaRing (Ideal.span {d}) := by
  constructor
  · rintro ⟨⟨P, rfl, rfl⟩⟩; exact P.toIsBoundedPrism
  · intro h; exact ⟨⟨ofIsBoundedPrism S d h, rfl, rfl⟩⟩

/-- In an oriented bounded prism, another generator `d'` spans `(P.d)` iff `d' = u * P.d` for a
unique unit `u : Aˣ`. -/
theorem span_eq_iff_existsUnique_unit_mul (P : OrientedBoundedPrism p A) {d' : A} :
    Ideal.span {d'} = Ideal.span {P.d} ↔ ∃! u : Aˣ, d' = (u : A) * P.d :=
  @IsPrism.span_singleton_eq_iff_existsUnique_unit_mul p _ A _ P.deltaStruct.toDeltaRing
    P.d d' P.toIsPrism

/-- Every `p`-torsion-free derived `(p)`-complete `δ`-ring yields a crystalline oriented bounded
prism `(A, (p))`. -/
@[expose]
def crystalline (S : DeltaRingStruct p A) (hp_reg : IsSMulRegular A (p : A))
    (hcomp : TauCeti.IsDerivedComplete (Ideal.span {(p : A)}) A) :
    OrientedBoundedPrism p A :=
  ofIsBoundedPrism S (p : A)
    (@IsPrism.isBoundedPrism_of_crystalline p _ A _ S.toDeltaRing hp_reg hcomp).1

/-- The orientation generator of `crystalline S hp_reg hcomp` is `(p : A)`. -/
@[simp, grind =]
theorem crystalline_d (S : DeltaRingStruct p A) (hp_reg : IsSMulRegular A (p : A))
    (hcomp : TauCeti.IsDerivedComplete (Ideal.span {(p : A)}) A) :
    (crystalline S hp_reg hcomp).d = (p : A) := rfl

/-- The `δ`-ring structure of `crystalline S hp_reg hcomp` is `S`. -/
@[simp, grind =]
theorem crystalline_deltaStruct (S : DeltaRingStruct p A) (hp_reg : IsSMulRegular A (p : A))
    (hcomp : TauCeti.IsDerivedComplete (Ideal.span {(p : A)}) A) :
    (crystalline S hp_reg hcomp).deltaStruct = S := rfl

/-! ## Section 3: Multiplicative Decreasing Nygaard Filtration & Divided Frobenius Exactness -/

/-- The `i`-th Nygaard ideal `𝒩^{≥ i} A = { x ∈ A | φ(x) ∈ (d^i) }` for `i : ℕ`. -/
@[expose]
def nygaardIdeal (P : OrientedBoundedPrism p A) (i : ℕ) : Ideal A :=
  Ideal.comap P.deltaStruct.frobeniusLift (Ideal.span {P.d ^ i})

/-- Unfolding lemma for `nygaardIdeal`. -/
theorem nygaardIdeal_def (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.nygaardIdeal i = Ideal.comap P.deltaStruct.frobeniusLift (Ideal.span {P.d ^ i}) := rfl

/-- Membership in `P.nygaardIdeal i`: `x ∈ 𝒩^{≥ i} A ↔ φ(x) ∈ (d^i)`. -/
@[simp, grind =]
theorem mem_nygaardIdeal_iff (P : OrientedBoundedPrism p A) (i : ℕ) {x : A} :
    x ∈ P.nygaardIdeal i ↔ P.deltaStruct.frobeniusLift x ∈ Ideal.span {P.d ^ i} := Iff.rfl

/-- Divisibility characterization of `P.nygaardIdeal i`: `x ∈ 𝒩^{≥ i} A ↔ d^i ∣ φ(x)`. -/
theorem mem_nygaardIdeal_iff_dvd (P : OrientedBoundedPrism p A) (i : ℕ) {x : A} :
    x ∈ P.nygaardIdeal i ↔ P.d ^ i ∣ P.deltaStruct.frobeniusLift x :=
  Ideal.mem_span_singleton

/-- The 0-th Nygaard ideal is the whole ring `⊤`. -/
@[simp, grind =]
theorem nygaardIdeal_zero (P : OrientedBoundedPrism p A) : P.nygaardIdeal 0 = ⊤ := by
  ext x; simp [nygaardIdeal]

/-- The `ℕ`-indexed Nygaard ideals form a decreasing filtration. -/
theorem nygaardIdeal_antitone (P : OrientedBoundedPrism p A) : Antitone P.nygaardIdeal := by
  intro i j hij x hx
  rw [mem_nygaardIdeal_iff_dvd] at hx ⊢
  exact (pow_dvd_pow P.d hij).trans hx

/-- Multiplicativity of the `ℕ`-indexed Nygaard filtration: `𝒩^{≥ i} * 𝒩^{≥ j} ≤ 𝒩^{≥ i+j}`. -/
theorem nygaardIdeal_mul_le (P : OrientedBoundedPrism p A) (i j : ℕ) :
    P.nygaardIdeal i * P.nygaardIdeal j ≤ P.nygaardIdeal (i + j) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rw [mem_nygaardIdeal_iff_dvd] at hx hy ⊢
  rw [map_mul, pow_add]
  exact mul_dvd_mul hx hy

/-- The `ℤ`-indexed decreasing Nygaard filtration `𝒩^{≥ i} A` (equal to `⊤` for `i ≤ 0`). -/
def nygaardFiltration (P : OrientedBoundedPrism p A) (i : ℤ) : Ideal A :=
  if 0 ≤ i then P.nygaardIdeal i.toNat else ⊤

/-- Unfolding lemma for `nygaardFiltration`. -/
theorem nygaardFiltration_def (P : OrientedBoundedPrism p A) (i : ℤ) :
    P.nygaardFiltration i = if 0 ≤ i then P.nygaardIdeal i.toNat else ⊤ := by
  unfold nygaardFiltration; rfl

/-- On nonnegative integers `(i : ℕ)`, `nygaardFiltration` agrees with `nygaardIdeal`. -/
@[simp, grind =]
theorem nygaardFiltration_natCast (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.nygaardFiltration (i : ℤ) = P.nygaardIdeal i := by simp [nygaardFiltration_def]

/-- At `0 : ℤ`, `nygaardFiltration` equals `⊤`. -/
@[simp, grind =]
theorem nygaardFiltration_zero (P : OrientedBoundedPrism p A) :
    P.nygaardFiltration 0 = ⊤ := by simpa using P.nygaardFiltration_natCast 0

/-- For `i ≤ 0`, `P.nygaardFiltration i = ⊤`. -/
theorem nygaardFiltration_of_nonpos (P : OrientedBoundedPrism p A) {i : ℤ} (hi : i ≤ 0) :
    P.nygaardFiltration i = ⊤ := by
  rw [nygaardFiltration_def]
  split_ifs with h0
  · obtain rfl : i = 0 := le_antisymm hi h0; exact P.nygaardIdeal_zero
  · rfl

/-- The `ℤ`-indexed Nygaard filtration is decreasing (`Antitone`). -/
theorem nygaardFiltration_antitone (P : OrientedBoundedPrism p A) :
    Antitone P.nygaardFiltration := by
  intro i j hij
  rw [nygaardFiltration_def, nygaardFiltration_def]
  by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j
  · simp [hi, hj, P.nygaardIdeal_antitone (Int.toNat_le_toNat hij)]
  · exact absurd (hi.trans hij) hj
  · simp [hi, hj]
  · simp [hi, hj]

/-- Multiplicativity of the `ℤ`-indexed Nygaard filtration. -/
theorem nygaardFiltration_mul_le (P : OrientedBoundedPrism p A) (i j : ℤ) :
    P.nygaardFiltration i * P.nygaardFiltration j ≤ P.nygaardFiltration (i + j) := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      simpa only [nygaardFiltration_natCast, ← Int.natCast_add] using P.nygaardIdeal_mul_le m n
    · have hj' : j ≤ 0 := le_of_not_ge hj
      exact le_trans Ideal.mul_le_left (P.nygaardFiltration_antitone (by omega))
  · have hi' : i ≤ 0 := le_of_not_ge hi
    exact le_trans Ideal.mul_le_right (P.nygaardFiltration_antitone (by omega))

/-- Exact criterion for `d`-divisibility on the untwisted Nygaard filtration:
`(d) * 𝒩^{≥ i - 1} A ≤ 𝒩^{≥ i} A` for all `i : ℤ` iff `φ(d) ∈ (d)`. -/
theorem span_d_mul_nygaardFiltration_le_iff (P : OrientedBoundedPrism p A) :
    (∀ i : ℤ, Ideal.span {P.d} * P.nygaardFiltration (i - 1) ≤ P.nygaardFiltration i) ↔
      P.deltaStruct.frobeniusLift P.d ∈ Ideal.span {P.d} := by
  constructor
  · intro h
    have h1 := h 1
    simp only [sub_self, nygaardFiltration_zero, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      nygaardFiltration_natCast] at h1
    have hd : P.d ∈ P.nygaardIdeal 1 := h1 <| by
      simpa only [mul_one] using Ideal.mul_mem_mul (Ideal.mem_span_singleton_self P.d)
        (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A))
    simpa [mem_nygaardIdeal_iff] using hd
  · intro hφd i
    have hle : Ideal.span {P.d} ≤ P.nygaardFiltration 1 := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, nygaardFiltration_natCast,
        Ideal.span_singleton_le_iff_mem, mem_nygaardIdeal_iff, pow_one]
      exact hφd
    calc Ideal.span {P.d} * P.nygaardFiltration (i - 1)
        ≤ P.nygaardFiltration 1 * P.nygaardFiltration (i - 1) := Ideal.mul_mono_left hle
      _ ≤ P.nygaardFiltration (1 + (i - 1)) := P.nygaardFiltration_mul_le 1 (i - 1)
      _ = P.nygaardFiltration i := by ring_nf

/-- Whenever `P.d ∣ (p : A)` (in particular for crystalline prisms), `φ(d) ∈ (d)`. -/
theorem frobeniusLift_d_mem_span_of_dvd_p (P : OrientedBoundedPrism p A) (hdp : P.d ∣ (p : A)) :
    P.deltaStruct.frobeniusLift P.d ∈ Ideal.span {P.d} := by
  rw [Ideal.mem_span_singleton, DeltaRingStruct.frobeniusLift_apply]
  exact dvd_add (dvd_pow_self P.d (Fact.out : p.Prime).pos.ne') (dvd_mul_of_dvd_left hdp _)

/-! ### Frobenius-Twist Module `φ^* A` and Twisted Nygaard Filtration -/

/-- Copy of `A` serving as the source ring of the Frobenius lift `φ : A →+* A`, avoiding
`Algebra A A` typeclass diamonds in the base change `φ^* A = A ⊗_{A, φ} A`. -/
structure FrobeniusSource (P : OrientedBoundedPrism p A) where
  /-- Underlying element of `A`. -/
  val : A

namespace FrobeniusSource

/-- Equivalence between `FrobeniusSource P` and `A`. -/
@[expose]
def equiv (P : OrientedBoundedPrism p A) : FrobeniusSource P ≃ A where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRing (P : OrientedBoundedPrism p A) : CommRing (FrobeniusSource P) :=
  (equiv P).commRing

/-- Ring isomorphism from `FrobeniusSource P` to `A`. -/
@[expose]
def ringEquiv (P : OrientedBoundedPrism p A) : FrobeniusSource P ≃+* A := (equiv P).ringEquiv

/-- Value of `ringEquiv` on `x : FrobeniusSource P`. -/
@[simp, grind =]
theorem ringEquiv_apply (P : OrientedBoundedPrism p A) (x : FrobeniusSource P) :
    ringEquiv P x = x.val := rfl

/-- Value of `(ringEquiv P).symm` on `a : A`. -/
@[simp, grind =]
theorem ringEquiv_symm_apply (P : OrientedBoundedPrism p A) (a : A) :
    (ringEquiv P).symm a = ⟨a⟩ := rfl

/-- `A` viewed as a `(FrobeniusSource P)`-algebra via the Frobenius lift `φ : A →+* A`. -/
instance instAlgebra (P : OrientedBoundedPrism p A) : Algebra (FrobeniusSource P) A :=
  RingHom.toAlgebra (P.deltaStruct.frobeniusLift.comp (ringEquiv P).toRingHom)

/-- Scalar action of `FrobeniusSource P` on `A` is multiplication by `φ(r.val)`. -/
@[simp, grind =]
theorem smul_def (P : OrientedBoundedPrism p A) (r : FrobeniusSource P) (a : A) :
    r • a = P.deltaStruct.frobeniusLift r.val * a := rfl

/-- `algebraMap (FrobeniusSource P) A` is `φ ∘ val`. -/
@[simp, grind =]
theorem algebraMap_apply (P : OrientedBoundedPrism p A) (r : FrobeniusSource P) :
    algebraMap (FrobeniusSource P) A r = P.deltaStruct.frobeniusLift r.val := rfl

instance instSMulCommClass (P : OrientedBoundedPrism p A) :
    SMulCommClass (FrobeniusSource P) A A where
  smul_comm r a b := by
    change P.deltaStruct.frobeniusLift r.val * (a * b) = a * (P.deltaStruct.frobeniusLift r.val * b)
    ring

instance instIsScalarTower (P : OrientedBoundedPrism p A) :
    IsScalarTower (FrobeniusSource P) A A where
  smul_assoc r a b := by
    change (P.deltaStruct.frobeniusLift r.val * a) * b = P.deltaStruct.frobeniusLift r.val * (a * b)
    ring

end FrobeniusSource

/-- The Frobenius-twist `A`-module `φ^* A = A ⊗_{A, φ} A` of an oriented bounded prism `P`. -/
abbrev FrobeniusTwistMod (P : OrientedBoundedPrism p A) : Type u :=
  TensorProduct (FrobeniusSource P) A (FrobeniusSource P)

/-- The canonical `A`-linear linearization isomorphism `φ_lin : φ^* A ≃ₗ[A] A` sending
`c ⊗ x ↦ c * φ(x)`. -/
@[expose]
def frobeniusTwistLinearEquiv (P : OrientedBoundedPrism p A) : FrobeniusTwistMod P ≃ₗ[A] A :=
  TensorProduct.AlgebraTensorModule.rid (FrobeniusSource P) A A

/-- The linearization map `φ_lin : φ^* A →ₗ[A] A` as a linear map. -/
@[expose]
def frobeniusTwistLin (P : OrientedBoundedPrism p A) : FrobeniusTwistMod P →ₗ[A] A :=
  (P.frobeniusTwistLinearEquiv).toLinearMap

/-- Evaluation of `frobeniusTwistLin` on a pure tensor `c ⊗ₜ x`. -/
@[simp, grind =]
theorem frobeniusTwistLin_tmul (P : OrientedBoundedPrism p A)
    (c : A) (x : FrobeniusSource P) :
    P.frobeniusTwistLin (c ⊗ₜ[FrobeniusSource P] x) =
      P.deltaStruct.frobeniusLift x.val * c := rfl

/-- Evaluation of `frobeniusTwistLinearEquiv.symm` on `a : A`. -/
@[simp, grind =]
theorem frobeniusTwistLinearEquiv_symm_apply (P : OrientedBoundedPrism p A) (a : A) :
    P.frobeniusTwistLinearEquiv.symm a = a ⊗ₜ[FrobeniusSource P] (1 : FrobeniusSource P) := rfl

/-- Canonical Frobenius-semilinear map `A →+ φ^* A` sending `x ↦ 1 ⊗ₜ x`. -/
def toFrobeniusTwist (P : OrientedBoundedPrism p A) : A →+ FrobeniusTwistMod P where
  toFun x := (1 : A) ⊗ₜ[FrobeniusSource P] ((FrobeniusSource.ringEquiv P).symm x)
  map_zero' := by
    change (1 : A) ⊗ₜ[FrobeniusSource P] ((FrobeniusSource.ringEquiv P).symm 0) = 0
    rw [map_zero, TensorProduct.tmul_zero]
  map_add' x y := by
    change (1 : A) ⊗ₜ[FrobeniusSource P] ((FrobeniusSource.ringEquiv P).symm (x + y)) =
      (1 : A) ⊗ₜ[FrobeniusSource P] ((FrobeniusSource.ringEquiv P).symm x) +
      (1 : A) ⊗ₜ[FrobeniusSource P] ((FrobeniusSource.ringEquiv P).symm y)
    rw [map_add, TensorProduct.tmul_add]

/-- Composing `toFrobeniusTwist` with `frobeniusTwistLin` recovers the Frobenius lift `φ`. -/
@[simp, grind =]
theorem frobeniusTwistLin_toFrobeniusTwist (P : OrientedBoundedPrism p A) (x : A) :
    P.frobeniusTwistLin (P.toFrobeniusTwist x) = P.deltaStruct.frobeniusLift x := by
  change P.frobeniusTwistLin
    ((1 : A) ⊗ₜ[FrobeniusSource P] ((FrobeniusSource.ringEquiv P).symm x)) = _
  rw [frobeniusTwistLin_tmul, FrobeniusSource.ringEquiv_symm_apply, mul_one]

/-- The `i`-th Nygaard submodule `𝒩^{≥ i}(φ^* A) = φ_lin⁻¹((d^i))` of `φ^* A` for `i : ℕ`. -/
@[expose]
def nygaardTwistSubmodule (P : OrientedBoundedPrism p A) (i : ℕ) :
    Submodule A (FrobeniusTwistMod P) :=
  Submodule.comap P.frobeniusTwistLin (Ideal.span {P.d ^ i})

/-- Unfolding lemma for `nygaardTwistSubmodule`. -/
theorem nygaardTwistSubmodule_def (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.nygaardTwistSubmodule i = Submodule.comap P.frobeniusTwistLin (Ideal.span {P.d ^ i}) := rfl

/-- Membership criterion for `P.nygaardTwistSubmodule i`. -/
@[simp, grind =]
theorem mem_nygaardTwistSubmodule_iff (P : OrientedBoundedPrism p A) (i : ℕ)
    {t : FrobeniusTwistMod P} :
    t ∈ P.nygaardTwistSubmodule i ↔ P.frobeniusTwistLin t ∈ Ideal.span {P.d ^ i} := Iff.rfl

/-- Compatibility between `nygaardIdeal` and `nygaardTwistSubmodule` via `toFrobeniusTwist`. -/
theorem toFrobeniusTwist_mem_nygaardTwistSubmodule_iff (P : OrientedBoundedPrism p A) (i : ℕ)
    {x : A} : P.toFrobeniusTwist x ∈ P.nygaardTwistSubmodule i ↔ x ∈ P.nygaardIdeal i := by
  simp [mem_nygaardTwistSubmodule_iff, mem_nygaardIdeal_iff]

/-- The 0-th twisted Nygaard submodule is `⊤`. -/
@[simp, grind =]
theorem nygaardTwistSubmodule_zero (P : OrientedBoundedPrism p A) :
    P.nygaardTwistSubmodule 0 = ⊤ := by ext t; simp [nygaardTwistSubmodule]

/-- The `ℕ`-indexed twisted Nygaard submodules are decreasing. -/
theorem nygaardTwistSubmodule_antitone (P : OrientedBoundedPrism p A) :
    Antitone P.nygaardTwistSubmodule := by
  intro i j hij t ht
  rw [mem_nygaardTwistSubmodule_iff, Ideal.mem_span_singleton] at ht ⊢
  exact (pow_dvd_pow P.d hij).trans ht

/-- Exact `d`-divisibility on `φ^* A`: `(d) • 𝒩^{≥ n}(φ^* A) = 𝒩^{≥ n+1}(φ^* A)` unconditionally. -/
theorem span_d_smul_nygaardTwistSubmodule_eq (P : OrientedBoundedPrism p A) (n : ℕ) :
    Ideal.span {P.d} • P.nygaardTwistSubmodule n = P.nygaardTwistSubmodule (n + 1) := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr t ht
    rw [Ideal.mem_span_singleton] at hr
    rw [mem_nygaardTwistSubmodule_iff, Ideal.mem_span_singleton] at ht ⊢
    rw [map_smul, smul_eq_mul, pow_succ']
    exact mul_dvd_mul hr ht
  · intro t ht
    rw [mem_nygaardTwistSubmodule_iff, Ideal.mem_span_singleton] at ht
    obtain ⟨a, ha⟩ := ht
    let s : FrobeniusTwistMod P := P.frobeniusTwistLinearEquiv.symm (P.d ^ n * a)
    have hs_eq : P.frobeniusTwistLin s = P.d ^ n * a :=
      P.frobeniusTwistLinearEquiv.apply_symm_apply (P.d ^ n * a)
    have hs : s ∈ P.nygaardTwistSubmodule n := by
      rw [mem_nygaardTwistSubmodule_iff, Ideal.mem_span_singleton, hs_eq]; exact ⟨a, rfl⟩
    have hts : t = P.d • s := P.frobeniusTwistLinearEquiv.injective <| by
      change P.frobeniusTwistLin t = P.frobeniusTwistLin (P.d • s)
      rw [ha, map_smul, smul_eq_mul, hs_eq, pow_succ']; ring
    rw [hts]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self P.d) hs

/-- The `ℤ`-indexed decreasing twisted Nygaard filtration on `φ^* A`. -/
def nygaardTwistFiltration (P : OrientedBoundedPrism p A) (i : ℤ) :
    Submodule A (FrobeniusTwistMod P) :=
  if 0 ≤ i then P.nygaardTwistSubmodule i.toNat else ⊤

/-- Unfolding lemma for `nygaardTwistFiltration`. -/
theorem nygaardTwistFiltration_def (P : OrientedBoundedPrism p A) (i : ℤ) :
    P.nygaardTwistFiltration i = if 0 ≤ i then P.nygaardTwistSubmodule i.toNat else ⊤ := by
  unfold nygaardTwistFiltration; rfl

/-- On nonnegative integers, `nygaardTwistFiltration` agrees with `nygaardTwistSubmodule`. -/
@[simp, grind =]
theorem nygaardTwistFiltration_natCast (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.nygaardTwistFiltration (i : ℤ) = P.nygaardTwistSubmodule i := by
  simp [nygaardTwistFiltration_def]

/-- Unconditional `d`-divisibility on the `ℤ`-indexed twisted Nygaard filtration. -/
theorem span_d_smul_nygaardTwistFiltration_le (P : OrientedBoundedPrism p A) (i : ℤ) :
    Ideal.span {P.d} • P.nygaardTwistFiltration (i - 1) ≤ P.nygaardTwistFiltration i := by
  by_cases hi : 1 ≤ i
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
    have hi_eq : i = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hi_eq, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      nygaardTwistFiltration_natCast, nygaardTwistFiltration_natCast,
      span_d_smul_nygaardTwistSubmodule_eq]
  · have hm : ¬ (0 ≤ i - 1) := by omega
    have hprev : P.nygaardTwistFiltration (i - 1) = ⊤ := by
      rw [nygaardTwistFiltration_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    rw [hprev]
    by_cases hi0 : i = 0
    · subst hi0
      rw [nygaardTwistFiltration_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        Int.toNat_zero, nygaardTwistSubmodule_zero]
      exact Submodule.smul_le.mpr fun _ _ _ _ ↦ Submodule.mem_top
    · have hni : ¬ (0 ≤ i) := by omega
      rw [nygaardTwistFiltration_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hni)]
      exact le_top

/-! ### Graded Pieces and Divided Frobenius Isomorphisms -/

/-- The step submodule `𝒩^{≥ i+1} A ⊆ 𝒩^{≥ i} A`. -/
@[expose]
def nygaardStepSubmodule (P : OrientedBoundedPrism p A) (i : ℕ) :
    Submodule A (P.nygaardIdeal i) :=
  Submodule.comap (P.nygaardIdeal i).subtype (P.nygaardIdeal (i + 1))

/-- The `i`-th graded piece `gr_𝒩^i A = 𝒩^{≥ i} A ⧸ 𝒩^{≥ i+1} A`. -/
abbrev NygaardGradedPiece (P : OrientedBoundedPrism p A) (i : ℕ) : Type u :=
  (P.nygaardIdeal i) ⧸ P.nygaardStepSubmodule i

/-- The step submodule `𝒩^{≥ i+1}(φ^* A) ⊆ 𝒩^{≥ i}(φ^* A)`. -/
@[expose]
def nygaardTwistStepSubmodule (P : OrientedBoundedPrism p A) (i : ℕ) :
    Submodule A (P.nygaardTwistSubmodule i) :=
  Submodule.comap (P.nygaardTwistSubmodule i).subtype (P.nygaardTwistSubmodule (i + 1))

/-- The `i`-th graded piece `gr_𝒩^i(φ^* A) = 𝒩^{≥ i}(φ^* A) ⧸ 𝒩^{≥ i+1}(φ^* A)`. -/
abbrev NygaardTwistGradedPiece (P : OrientedBoundedPrism p A) (i : ℕ) : Type u :=
  (P.nygaardTwistSubmodule i) ⧸ P.nygaardTwistStepSubmodule i

/-- The step submodule `(d^{i+1}) ⊆ (d^i)`. -/
@[expose]
def powSpanStepSubmodule (P : OrientedBoundedPrism p A) (i : ℕ) :
    Submodule A (Ideal.span {P.d ^ i} : Ideal A) :=
  Submodule.comap (Ideal.span {P.d ^ i} : Ideal A).subtype (Ideal.span {P.d ^ (i + 1)})

/-- The `i`-th conormal quotient `(d^i) ⧸ (d^{i+1})`. -/
abbrev PowSpanGradedPiece (P : OrientedBoundedPrism p A) (i : ℕ) : Type u :=
  (Ideal.span {P.d ^ i} : Ideal A) ⧸ P.powSpanStepSubmodule i

/-- The `A`-linear map `A → (d^i) ⧸ (d^{i+1})` sending `a ↦ [d^i * a]`. -/
private def mulPowDToGraded (P : OrientedBoundedPrism p A) (i : ℕ) :
    A →ₗ[A] P.PowSpanGradedPiece i where
  toFun a := Submodule.Quotient.mk ⟨P.d ^ i * a, Ideal.mem_span_singleton.mpr ⟨a, rfl⟩⟩
  map_add' a b := by
    rw [← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext; change P.d ^ i * (a + b) = P.d ^ i * a + P.d ^ i * b; ring
  map_smul' r a := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext; change P.d ^ i * (r * a) = r * (P.d ^ i * a); ring

private theorem ker_mulPowDToGraded (P : OrientedBoundedPrism p A) (i : ℕ) :
    LinearMap.ker (mulPowDToGraded P i) = Ideal.span {P.d} := by
  ext a
  have h1 : a ∈ LinearMap.ker (mulPowDToGraded P i) ↔
      P.d ^ i * a ∈ Ideal.span {P.d ^ (i + 1)} := by
    change Submodule.Quotient.mk
      (⟨P.d ^ i * a, Ideal.mem_span_singleton.mpr ⟨a, rfl⟩⟩ : (Ideal.span {P.d ^ i} : Ideal A)) =
      0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]; rfl
  rw [h1, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, hb⟩
    have hzero : P.d ^ i * (a - P.d * b) = 0 := by rw [mul_sub, hb, pow_succ]; ring
    exact ⟨b, sub_eq_zero.mp
      ((mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem P.d_mem_nonZeroDivisors i)).mp hzero)⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, by rw [pow_succ]; ring⟩

private theorem surjective_mulPowDToGraded (P : OrientedBoundedPrism p A) (i : ℕ) :
    Function.Surjective (mulPowDToGraded P i) := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
  exact ⟨a, rfl⟩

/-- Canonical `A`-linear isomorphism `(d^i) ⧸ (d^{i+1}) ≃ₗ[A] A ⧸ (d)` induced by division by
the nonzerodivisor `P.d ^ i`. -/
noncomputable def powSpanGradedEquivQuot (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.PowSpanGradedPiece i ≃ₗ[A] (A ⧸ Ideal.span {P.d}) :=
  ((Submodule.quotEquivOfEq _ _ (ker_mulPowDToGraded P i).symm).trans
    ((mulPowDToGraded P i).quotKerEquivOfSurjective (surjective_mulPowDToGraded P i))).symm

/-- Value of `(powSpanGradedEquivQuot P i).symm` on `[a]`. -/
@[simp]
theorem powSpanGradedEquivQuot_symm_mk (P : OrientedBoundedPrism p A) (i : ℕ) (a : A) :
    (P.powSpanGradedEquivQuot i).symm (Ideal.Quotient.mk (Ideal.span {P.d}) a) =
      Submodule.Quotient.mk ⟨P.d ^ i * a, Ideal.mem_span_singleton.mpr ⟨a, rfl⟩⟩ := by
  change ((Submodule.quotEquivOfEq _ _ (ker_mulPowDToGraded P i).symm).trans
    ((mulPowDToGraded P i).quotKerEquivOfSurjective (surjective_mulPowDToGraded P i)))
      (Ideal.Quotient.mk (Ideal.span {P.d}) a) = _
  rfl

/-- Value of `powSpanGradedEquivQuot` on `[d^i * a]`. -/
@[simp]
theorem powSpanGradedEquivQuot_mk_mul (P : OrientedBoundedPrism p A) (i : ℕ) (a : A) :
    P.powSpanGradedEquivQuot i
      (Submodule.Quotient.mk ⟨P.d ^ i * a, Ideal.mem_span_singleton.mpr ⟨a, rfl⟩⟩) =
      Ideal.Quotient.mk (Ideal.span {P.d}) a := by
  rw [← LinearEquiv.eq_symm_apply]; exact (P.powSpanGradedEquivQuot_symm_mk i a).symm

/-- The divided Frobenius additive homomorphism `𝒩^{≥ i} A →+ (d^i) ⧸ (d^{i+1})`. -/
@[expose]
def dividedFrobeniusQuot (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.nygaardIdeal i →+ P.PowSpanGradedPiece i where
  toFun x := Submodule.Quotient.mk ⟨P.deltaStruct.frobeniusLift x.1, x.2⟩
  map_zero' := by
    change Submodule.Quotient.mk
      (⟨P.deltaStruct.frobeniusLift 0, by rw [map_zero]; exact Ideal.zero_mem _⟩ :
        (Ideal.span {P.d ^ i} : Ideal A)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change P.deltaStruct.frobeniusLift 0 ∈ Ideal.span {P.d ^ (i + 1)}
    rw [map_zero]; exact Ideal.zero_mem _
  map_add' x y := by
    rw [← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext; exact map_add P.deltaStruct.frobeniusLift x.1 y.1

/-- Evaluation of `dividedFrobeniusQuot` on `x : P.nygaardIdeal i`. -/
@[simp, grind =]
theorem dividedFrobeniusQuot_apply (P : OrientedBoundedPrism p A) (i : ℕ) (x : P.nygaardIdeal i) :
    P.dividedFrobeniusQuot i x =
      Submodule.Quotient.mk ⟨P.deltaStruct.frobeniusLift x.1, x.2⟩ := rfl

/-- Exactness of the divided Frobenius: `ker (dividedFrobeniusQuot P i) = 𝒩^{≥ i+1} A`. -/
theorem ker_dividedFrobeniusQuot (P : OrientedBoundedPrism p A) (i : ℕ) :
    (P.dividedFrobeniusQuot i).ker = (P.nygaardStepSubmodule i).toAddSubgroup := by
  ext x; rw [AddMonoidHom.mem_ker, dividedFrobeniusQuot_apply, Submodule.Quotient.mk_eq_zero]; rfl

/-- The divided Frobenius modulo `d`, `φ / d^i : 𝒩^{≥ i} A →+ A ⧸ (d)`. -/
noncomputable def dividedFrobeniusModD (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.nygaardIdeal i →+ (A ⧸ Ideal.span {P.d}) :=
  (P.powSpanGradedEquivQuot i).toAddEquiv.toAddMonoidHom.comp (P.dividedFrobeniusQuot i)

/-- Explicit formula for `dividedFrobeniusModD`: if `φ(x) = d^i * a`, then `(φ / d^i)(x) = [a]`. -/
theorem dividedFrobeniusModD_eq_mk (P : OrientedBoundedPrism p A) (i : ℕ)
    (x : P.nygaardIdeal i) (a : A) (ha : P.deltaStruct.frobeniusLift x.1 = P.d ^ i * a) :
    P.dividedFrobeniusModD i x = Ideal.Quotient.mk (Ideal.span {P.d}) a := by
  simp only [dividedFrobeniusModD, AddMonoidHom.comp_apply, LinearEquiv.coe_toAddEquiv,
    AddEquiv.coe_toAddMonoidHom, dividedFrobeniusQuot_apply]
  have heq : (⟨P.deltaStruct.frobeniusLift x.1, x.2⟩ : (Ideal.span {P.d ^ i} : Ideal A)) =
      ⟨P.d ^ i * a, Ideal.mem_span_singleton.mpr ⟨a, rfl⟩⟩ := Subtype.ext ha
  rw [heq]; exact P.powSpanGradedEquivQuot_mk_mul i a

/-- Exactness of `dividedFrobeniusModD`: its kernel is `𝒩^{≥ i+1} A`. -/
theorem ker_dividedFrobeniusModD (P : OrientedBoundedPrism p A) (i : ℕ) :
    (P.dividedFrobeniusModD i).ker = (P.nygaardStepSubmodule i).toAddSubgroup := by
  ext x; simp [dividedFrobeniusModD, ker_dividedFrobeniusQuot]

/-- The `A`-linear map `𝒩^{≥ i}(φ^* A) →ₗ[A] (d^i) ⧸ (d^{i+1})` induced by `φ_lin`. -/
private def twistToPowSpanGraded (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.nygaardTwistSubmodule i →ₗ[A] P.PowSpanGradedPiece i where
  toFun t := Submodule.Quotient.mk ⟨P.frobeniusTwistLin t.1, t.2⟩
  map_add' t₁ t₂ := by
    rw [← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext; exact map_add P.frobeniusTwistLin t₁.1 t₂.1
  map_smul' r t := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext; exact map_smul P.frobeniusTwistLin r t.1

private theorem ker_twistToPowSpanGraded (P : OrientedBoundedPrism p A) (i : ℕ) :
    LinearMap.ker (twistToPowSpanGraded P i) = P.nygaardTwistStepSubmodule i := by
  ext t
  change Submodule.Quotient.mk
      (⟨P.frobeniusTwistLin t.1, t.2⟩ : (Ideal.span {P.d ^ i} : Ideal A)) = 0 ↔
    t ∈ P.nygaardTwistStepSubmodule i
  rw [Submodule.Quotient.mk_eq_zero]; rfl

private theorem surjective_twistToPowSpanGraded (P : OrientedBoundedPrism p A) (i : ℕ) :
    Function.Surjective (twistToPowSpanGraded P i) := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨⟨P.frobeniusTwistLinearEquiv.symm x, ?_⟩, ?_⟩
  · rw [mem_nygaardTwistSubmodule_iff]
    change P.frobeniusTwistLinearEquiv (P.frobeniusTwistLinearEquiv.symm x) ∈ _
    rwa [LinearEquiv.apply_symm_apply]
  · change Submodule.Quotient.mk (⟨P.frobeniusTwistLinearEquiv
      (P.frobeniusTwistLinearEquiv.symm x), _⟩ : (Ideal.span {P.d ^ i} : Ideal A)) = _
    congr 1; apply Subtype.ext; exact LinearEquiv.apply_symm_apply _ _

/-- Unconditional `A`-linear isomorphism `gr_𝒩^i(φ^* A) ≃ₗ[A] (d^i) ⧸ (d^{i+1})`. -/
noncomputable def nygaardTwistGradedEquivPowSpan (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.NygaardTwistGradedPiece i ≃ₗ[A] P.PowSpanGradedPiece i :=
  (Submodule.quotEquivOfEq _ _ (ker_twistToPowSpanGraded P i).symm).trans
    ((twistToPowSpanGraded P i).quotKerEquivOfSurjective (surjective_twistToPowSpanGraded P i))

/-- Unconditional `A`-linear isomorphism `gr_𝒩^i(φ^* A) ≃ₗ[A] A ⧸ (d)`. -/
noncomputable def nygaardTwistGradedEquivQuot (P : OrientedBoundedPrism p A) (i : ℕ) :
    P.NygaardTwistGradedPiece i ≃ₗ[A] (A ⧸ Ideal.span {P.d}) :=
  (P.nygaardTwistGradedEquivPowSpan i).trans (P.powSpanGradedEquivQuot i)

/-- Surjectivity of `dividedFrobeniusQuot P i` when the Frobenius lift `φ` is surjective. -/
theorem surjective_dividedFrobeniusQuot_of_surjective (P : OrientedBoundedPrism p A)
    (hφ : Function.Surjective P.deltaStruct.frobeniusLift) (i : ℕ) :
    Function.Surjective (P.dividedFrobeniusQuot i) := by
  intro q
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x, hx⟩ := hφ y
  refine ⟨⟨x, by rw [mem_nygaardIdeal_iff, hx]; exact hy⟩, ?_⟩
  simp only [dividedFrobeniusQuot_apply]; congr 1; exact Subtype.ext hx

/-- Additive isomorphism `gr_𝒩^i A ≃+ (d^i) ⧸ (d^{i+1})` when `φ` is surjective. -/
noncomputable def nygaardGradedEquivPowSpan (P : OrientedBoundedPrism p A)
    (hφ : Function.Surjective P.deltaStruct.frobeniusLift) (i : ℕ) :
    P.NygaardGradedPiece i ≃+ P.PowSpanGradedPiece i :=
  (QuotientAddGroup.quotientAddEquivOfEq (P.ker_dividedFrobeniusQuot i).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (P.dividedFrobeniusQuot i)
      (P.surjective_dividedFrobeniusQuot_of_surjective hφ i))

/-- Additive isomorphism `gr_𝒩^i A ≃+ A ⧸ (d)` when `φ` is surjective. -/
noncomputable def nygaardGradedEquivQuot (P : OrientedBoundedPrism p A)
    (hφ : Function.Surjective P.deltaStruct.frobeniusLift) (i : ℕ) :
    P.NygaardGradedPiece i ≃+ (A ⧸ Ideal.span {P.d}) :=
  (P.nygaardGradedEquivPowSpan hφ i).trans (P.powSpanGradedEquivQuot i).toAddEquiv

end OrientedBoundedPrism

/-- **Multiplicativity and Ideal-Divisibility of the Nygaard Filtration**: for every oriented
bounded prism `P = (A, (d))`:
1. `𝒩^{≥ i} A * 𝒩^{≥ j} A ≤ 𝒩^{≥ i + j} A` for all `i, j : ℤ`;
2. `(d) * 𝒩^{≥ i - 1} A ≤ 𝒩^{≥ i} A` for all `i : ℤ` if and only if `φ(d) ∈ (d)`;
3. `𝒩^{≥ 1} A * 𝒩^{≥ i} A ≤ 𝒩^{≥ i + 1} A` unconditionally for all `i : ℕ`;
4. `(d) • 𝒩^{≥ i - 1}(φ^* A) ≤ 𝒩^{≥ i}(φ^* A)` unconditionally on the Frobenius twist `φ^* A`. -/
theorem nygaardFiltration_multiplicative_idealDiv {p : ℕ} [Fact p.Prime]
    {A : Type u} [CommRing A] (P : OrientedBoundedPrism p A) :
    (∀ i j : ℤ, P.nygaardFiltration i * P.nygaardFiltration j ≤ P.nygaardFiltration (i + j)) ∧
    ((∀ i : ℤ, Ideal.span {P.d} * P.nygaardFiltration (i - 1) ≤ P.nygaardFiltration i) ↔
      P.deltaStruct.frobeniusLift P.d ∈ Ideal.span {P.d}) ∧
    (∀ i : ℕ, P.nygaardIdeal 1 * P.nygaardIdeal i ≤ P.nygaardIdeal (i + 1)) ∧
    (∀ i : ℤ, Ideal.span {P.d} • P.nygaardTwistFiltration (i - 1) ≤ P.nygaardTwistFiltration i) :=
  ⟨P.nygaardFiltration_mul_le, P.span_d_mul_nygaardFiltration_le_iff,
   fun i ↦ by simpa [Nat.add_comm] using P.nygaardIdeal_mul_le 1 i,
   P.span_d_smul_nygaardTwistFiltration_le⟩

/-- **Divided Frobenius Exactness and Graded Nygaard Isomorphism**: for every oriented bounded
prism `P = (A, (d))` and every `i : ℕ`:
1. Unconditionally on `φ^* A`, `gr_𝒩^i(φ^* A) ≃ₗ[A] (d^i) ⧸ (d^{i+1}) ≃ₗ[A] A ⧸ (d)`;
2. The divided Frobenius `𝒩^{≥ i} A →+ (d^i) ⧸ (d^{i+1})` has exact kernel `𝒩^{≥ i+1} A`;
3. Whenever `φ` is surjective, `gr_𝒩^i A ≃+ (d^i) ⧸ (d^{i+1}) ≃+ A ⧸ (d)`. -/
theorem nygaardGradedPiece_frobeniusTwist_iso {p : ℕ} [Fact p.Prime]
    {A : Type u} [CommRing A] (P : OrientedBoundedPrism p A) (i : ℕ) :
    (Nonempty (P.NygaardTwistGradedPiece i ≃ₗ[A] P.PowSpanGradedPiece i) ∧
      Nonempty (P.PowSpanGradedPiece i ≃ₗ[A] (A ⧸ Ideal.span {P.d})) ∧
      Nonempty (P.NygaardTwistGradedPiece i ≃ₗ[A] (A ⧸ Ideal.span {P.d}))) ∧
    (P.dividedFrobeniusQuot i).ker = (P.nygaardStepSubmodule i).toAddSubgroup ∧
    (Function.Surjective P.deltaStruct.frobeniusLift →
      Nonempty (P.NygaardGradedPiece i ≃+ P.PowSpanGradedPiece i) ∧
      Nonempty (P.NygaardGradedPiece i ≃+ (A ⧸ Ideal.span {P.d}))) :=
  ⟨⟨⟨P.nygaardTwistGradedEquivPowSpan i⟩, ⟨P.powSpanGradedEquivQuot i⟩,
    ⟨P.nygaardTwistGradedEquivQuot i⟩⟩,
   P.ker_dividedFrobeniusQuot i,
   fun hφ ↦ ⟨⟨P.nygaardGradedEquivPowSpan hφ i⟩, ⟨P.nygaardGradedEquivQuot hφ i⟩⟩⟩

/-! ## Section 4: Explicit Evaluations & Sharp Witnesses -/

section PadicWitnesses

variable (p : ℕ) [Fact p.Prime]

private theorem padicInt_isSMulRegular_p : IsSMulRegular ℤ_[p] (p : ℤ_[p]) := fun _ _ hxy ↦
  mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (by simpa only [smul_eq_mul] using hxy)

private theorem padicInt_sub_pow_mem_span_p (x : ℤ_[p]) :
    ∃ y : ℤ_[p], x - x ^ p = (p : ℤ_[p]) * y := by
  have hmem : x - x ^ p ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem

/-- The canonical `δ`-ring structure on `ℤ_[p]` with Frobenius lift `RingHom.id ℤ_[p]`. -/
noncomputable def padicIntDeltaStruct : DeltaRingStruct p ℤ_[p] :=
  (DeltaRingStruct.equivFrobeniusLift (padicInt_isSMulRegular_p p)).symm
    ⟨RingHom.id ℤ_[p], padicInt_sub_pow_mem_span_p p⟩

/-- The Frobenius lift of `padicIntDeltaStruct p` is the identity on `ℤ_[p]`. -/
@[simp, grind =]
theorem padicIntDeltaStruct_frobeniusLift :
    (padicIntDeltaStruct p).frobeniusLift = RingHom.id ℤ_[p] :=
  DeltaRingStruct.equivFrobeniusLift_symm_frobeniusLift (padicInt_isSMulRegular_p p) _

/-- `ℤ_[p]` is derived `(p)`-complete. -/
theorem padicInt_isDerivedComplete_span_p :
    TauCeti.IsDerivedComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]; exact TauCeti.IsDerivedComplete.of_isAdicComplete

/-- The crystalline oriented bounded prism `(ℤ_[p], (p))`. -/
noncomputable def crystallinePadicPrism : OrientedBoundedPrism p ℤ_[p] :=
  OrientedBoundedPrism.crystalline (padicIntDeltaStruct p)
    (padicInt_isSMulRegular_p p) (padicInt_isDerivedComplete_span_p p)

/-- On `(ℤ_[p], (p))`, the `i`-th Nygaard ideal is `(p^i)`. -/
@[simp, grind =]
theorem crystallinePadicPrism_nygaardIdeal (i : ℕ) :
    (crystallinePadicPrism p).nygaardIdeal i = Ideal.span {(p : ℤ_[p]) ^ i} := by
  ext x; simp [OrientedBoundedPrism.mem_nygaardIdeal_iff, crystallinePadicPrism]

/-- On `(ℤ_[p], (p))`, `(p) * 𝒩^{≥ i - 1} = 𝒩^{≥ i}` for all `1 ≤ i`. -/
theorem crystallinePadicPrism_span_p_mul_nygaardFiltration {i : ℤ} (hi : 1 ≤ i) :
    Ideal.span {(p : ℤ_[p])} * (crystallinePadicPrism p).nygaardFiltration (i - 1) =
      (crystallinePadicPrism p).nygaardFiltration i := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
  have hi_eq : i = ((n + 1 : ℕ) : ℤ) := by omega
  rw [hi_eq, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
    OrientedBoundedPrism.nygaardFiltration_natCast,
    OrientedBoundedPrism.nygaardFiltration_natCast,
    crystallinePadicPrism_nygaardIdeal, crystallinePadicPrism_nygaardIdeal,
    Ideal.span_singleton_mul_span_singleton, pow_succ']

/-- Ring isomorphism `ℤ_[p] ⧸ (p) ≃+* ZMod p`. -/
noncomputable def padicIntQuotSpanPEquivZMod :
    (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (PadicInt.maximalIdeal_eq_span_p.symm.trans PadicInt.ker_toZMod.symm)).trans
    (RingHom.quotientKerEquivOfSurjective (f := PadicInt.toZMod (p := p))
      (ZMod.ringHom_surjective (PadicInt.toZMod (p := p))))

/-- On `(ℤ_[p], (p))`, every graded Nygaard piece `gr_𝒩^i ℤ_[p]` is additively isomorphic to the
nontrivial ring `ZMod p`. -/
noncomputable def crystallinePadicNygaardGradedEquivZMod (i : ℕ) :
    (crystallinePadicPrism p).NygaardGradedPiece i ≃+ ZMod p :=
  have hsurj : Function.Surjective (crystallinePadicPrism p).deltaStruct.frobeniusLift := by
    change Function.Surjective (padicIntDeltaStruct p).frobeniusLift
    rw [padicIntDeltaStruct_frobeniusLift]; exact Function.surjective_id
  ((crystallinePadicPrism p).nygaardGradedEquivQuot hsurj i).trans
    (padicIntQuotSpanPEquivZMod p).toAddEquiv

/-- Sharpness witness: on `(ℤ_[p], (p))`, `gr_𝒩^i ℤ_[p]` is nontrivial and isomorphic to
`ZMod p`. -/
theorem crystallinePadicPrism_nygaardGraded_nontrivial (i : ℕ) :
    Nontrivial ((crystallinePadicPrism p).NygaardGradedPiece i) ∧
      Nonempty ((crystallinePadicPrism p).NygaardGradedPiece i ≃+ ZMod p) :=
  ⟨(crystallinePadicNygaardGradedEquivZMod p i).symm.injective.nontrivial,
    ⟨crystallinePadicNygaardGradedEquivZMod p i⟩⟩

/-! ### Breuil–Kisin Power-Series `δ`-Ring and Eisenstein Prisms -/

private theorem padicPowerSeries_isSMulRegular_p :
    IsSMulRegular (PowerSeries ℤ_[p]) (p : PowerSeries ℤ_[p]) := fun _ _ hfg ↦
  PowerSeries.ext fun n ↦ padicInt_isSMulRegular_p p <| by
    simpa only [smul_eq_mul, PowerSeries.coeff_natCast_mul] using congrArg (PowerSeries.coeff n) hfg

private theorem padicPowerSeries_expand_sub_pow_mem_span_p (f : PowerSeries ℤ_[p]) :
    ∃ g : PowerSeries ℤ_[p],
      (PowerSeries.expand p (Fact.out : p.Prime).ne_zero).toRingHom f - f ^ p =
        (p : PowerSeries ℤ_[p]) * g := by
  let hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let π : PowerSeries ℤ_[p] →+* PowerSeries (ZMod p) := PowerSeries.map (PadicInt.toZMod (p := p))
  have hπ : π ((PowerSeries.expand p hp).toRingHom f - f ^ p) = 0 := by
    rw [map_sub, map_pow]
    change PowerSeries.map PadicInt.toZMod (PowerSeries.expand p hp f) -
      (PowerSeries.map PadicInt.toZMod f) ^ p = 0
    rw [PowerSeries.map_expand]
    have hexp : (PowerSeries.map (PadicInt.toZMod (p := p)) f).expand p hp =
        (PowerSeries.map (PadicInt.toZMod (p := p)) f) ^ p := by
      simpa only [ZMod.card p] using
        FiniteField.PowerSeries.expand_card (PowerSeries.map (PadicInt.toZMod (p := p)) f)
    rw [hexp, sub_self]
  have hdvd : ∀ n : ℕ, (p : ℤ_[p]) ∣
      ((PowerSeries.expand p hp).toRingHom f - f ^ p).coeff n := fun n ↦ by
    have hmem : ((PowerSeries.expand p hp).toRingHom f - f ^ p).coeff n ∈
        RingHom.ker (PadicInt.toZMod (p := p)) := by
      simpa only [RingHom.mem_ker, π, map_sub, PowerSeries.coeff_map, map_zero] using
        congrArg (PowerSeries.coeff n) hπ
    rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  refine ⟨PowerSeries.mk (fun n ↦ (hdvd n).choose), PowerSeries.ext fun n ↦ ?_⟩
  rw [PowerSeries.coeff_natCast_mul, PowerSeries.coeff_mk]; exact (hdvd n).choose_spec

/-- The canonical `δ`-ring structure on `ℤ_[p]⟦X⟧` with Frobenius lift `X ↦ X^p`. -/
noncomputable def padicPowerSeriesDeltaStruct : DeltaRingStruct p (PowerSeries ℤ_[p]) :=
  (DeltaRingStruct.equivFrobeniusLift (padicPowerSeries_isSMulRegular_p p)).symm
    ⟨(PowerSeries.expand p (Fact.out : p.Prime).ne_zero).toRingHom,
      padicPowerSeries_expand_sub_pow_mem_span_p p⟩

private theorem padicPowerSeriesDeltaStruct_frobeniusLift_eq :
    (padicPowerSeriesDeltaStruct p).frobeniusLift =
      (PowerSeries.expand p (Fact.out : p.Prime).ne_zero).toRingHom :=
  DeltaRingStruct.equivFrobeniusLift_symm_frobeniusLift (padicPowerSeries_isSMulRegular_p p) _

/-- On `ℤ_[p]⟦X⟧`, `(φ f).coeff n = if p ∣ n then f.coeff (n / p) else 0`. -/
theorem coeff_padicPowerSeries_frobeniusLift (f : PowerSeries ℤ_[p]) (n : ℕ) :
    ((padicPowerSeriesDeltaStruct p).frobeniusLift f).coeff n =
      if p ∣ n then f.coeff (n / p) else 0 := by
  rw [padicPowerSeriesDeltaStruct_frobeniusLift_eq]
  exact PowerSeries.coeff_expand p (Fact.out : p.Prime).ne_zero f

/-- Constant coefficient of `φ(f)` on `ℤ_[p]⟦X⟧` equals `PowerSeries.constantCoeff f`. -/
theorem constantCoeff_padicPowerSeries_frobeniusLift (f : PowerSeries ℤ_[p]) :
    PowerSeries.constantCoeff ((padicPowerSeriesDeltaStruct p).frobeniusLift f) =
      PowerSeries.constantCoeff f := by
  rw [padicPowerSeriesDeltaStruct_frobeniusLift_eq]
  exact PowerSeries.constantCoeff_expand p (Fact.out : p.Prime).ne_zero f

/-! ### Derived `(p, X)`-Completeness of `ℤ_[p]⟦X⟧` via Coefficientwise Induction -/

private theorem powerSeries_coeff_mul_split {R : Type*} [CommRing R]
    (f g : PowerSeries R) (m : ℕ) :
    (f * g).coeff m = f.coeff 0 * g.coeff m +
      ∑ j ∈ Finset.range m, f.coeff (m - j) * g.coeff j := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ f.coeff i * g.coeff j), Finset.sum_range_succ']
  simp only [Nat.sub_zero, add_comm]; congr 1
  rw [← Finset.sum_range_reflect (fun k ↦ f.coeff (k + 1) * g.coeff (m - (k + 1))) m]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub1 : m - 1 - j + 1 = m - j := by omega
  have hsub2 : m - (m - j) = j := by omega
  rw [hsub1, hsub2]

private noncomputable def padicPowerSeriesPreimageSeq
    (f : PowerSeries ℤ_[p]) (e0 : (ℕ → ℤ_[p]) ≃ (ℕ → ℤ_[p]))
    (c : ℕ → PowerSeries ℤ_[p]) : ℕ → ℕ → ℤ_[p] :=
  WellFounded.fix Nat.lt_wfRel.wf fun m rec ↦ e0.symm fun n ↦
    (c n).coeff m + ∑ j ∈ Finset.range m,
      if hj : j < m then f.coeff (m - j) * rec j hj (n + 1) else 0

private theorem padicPowerSeriesPreimageSeq_eq
    (f : PowerSeries ℤ_[p]) (e0 : (ℕ → ℤ_[p]) ≃ (ℕ → ℤ_[p]))
    (c : ℕ → PowerSeries ℤ_[p]) (m : ℕ) :
    padicPowerSeriesPreimageSeq p f e0 c m = e0.symm fun n ↦
      (c n).coeff m + ∑ j ∈ Finset.range m,
        f.coeff (m - j) * padicPowerSeriesPreimageSeq p f e0 c j (n + 1) := by
  unfold padicPowerSeriesPreimageSeq; rw [WellFounded.fix_eq]; congr 1; funext n; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [dite_eq_left (Finset.mem_range.mp hj)]

private theorem padicPowerSeries_telescope_bijective_of_p_dvd_const
    (f : PowerSeries ℤ_[p]) (hf0 : (p : ℤ_[p]) ∣ f.coeff 0) :
    Function.Bijective (TauCeti.telescope (PowerSeries ℤ_[p]) f) := by
  have hbij0 : Function.Bijective (TauCeti.telescope ℤ_[p] (f.coeff 0)) :=
    (padicInt_isDerivedComplete_span_p p).bijective (Ideal.mem_span_singleton.mpr hf0)
  let e0 : (ℕ → ℤ_[p]) ≃ (ℕ → ℤ_[p]) := Equiv.ofBijective _ hbij0
  constructor
  · intro x y hxy
    have hcoeff : ∀ m n : ℕ, (x n).coeff m = (y n).coeff m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have htel : TauCeti.telescope ℤ_[p] (f.coeff 0) (fun n ↦ (x n).coeff m) =
            TauCeti.telescope ℤ_[p] (f.coeff 0) (fun n ↦ (y n).coeff m) := by
          funext n
          have hn := congrArg (fun s : ℕ → PowerSeries ℤ_[p] ↦ (s n).coeff m) hxy
          simp only [TauCeti.telescope_apply, smul_eq_mul, map_sub,
            powerSeries_coeff_mul_split] at hn ⊢
          have hsum : ∑ j ∈ Finset.range m, f.coeff (m - j) * (x (n + 1)).coeff j =
              ∑ j ∈ Finset.range m, f.coeff (m - j) * (y (n + 1)).coeff j :=
            Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj) (n + 1)]
          linear_combination hn + hsum
        exact fun n ↦ congrFun (hbij0.1 htel) n
    exact funext fun n ↦ PowerSeries.ext fun m ↦ hcoeff m n
  · intro c
    let a := padicPowerSeriesPreimageSeq p f e0 c
    refine ⟨fun n ↦ PowerSeries.mk (fun m ↦ a m n), funext fun n ↦ PowerSeries.ext fun m ↦ ?_⟩
    have hspec : TauCeti.telescope ℤ_[p] (f.coeff 0) (a m) n =
        (c n).coeff m + ∑ j ∈ Finset.range m, f.coeff (m - j) * a j (n + 1) := by
      have h1 : e0 (a m) = fun k ↦
          (c k).coeff m + ∑ j ∈ Finset.range m, f.coeff (m - j) * a j (k + 1) := by
        dsimp only [a]; rw [padicPowerSeriesPreimageSeq_eq, Equiv.apply_symm_apply]
      exact congrFun h1 n
    rw [TauCeti.telescope_apply, smul_eq_mul] at hspec
    rw [TauCeti.telescope_apply, smul_eq_mul, map_sub, powerSeries_coeff_mul_split,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hsum : ∑ j ∈ Finset.range m,
        f.coeff (m - j) * (PowerSeries.mk fun k ↦ a k (n + 1)).coeff j =
        ∑ j ∈ Finset.range m, f.coeff (m - j) * a j (n + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_mk]
    rw [hsum, sub_eq_iff_eq_add]; linear_combination hspec

/-- `ℤ_[p]⟦X⟧` is derived `(p, X)`-complete. -/
theorem padicPowerSeries_isDerivedComplete_span_p_X :
    TauCeti.IsDerivedComplete
      (Ideal.span {(p : PowerSeries ℤ_[p]), PowerSeries.X}) (PowerSeries ℤ_[p]) := by
  rw [TauCeti.isDerivedComplete_iff]
  intro f hf
  apply padicPowerSeries_telescope_bijective_of_p_dvd_const p f
  have hmem : f ∈ Ideal.span {(p : PowerSeries ℤ_[p])} ⊔ Ideal.span {PowerSeries.X} := by
    simpa only [Ideal.span_insert] using hf
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, rfl⟩
  obtain ⟨u', rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨v', rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [map_add, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_zero_X_mul, add_zero]
  exact dvd_mul_right _ _

/-- **Breuil–Kisin Eisenstein Prisms**: for any Eisenstein polynomial `E : Polynomial ℤ_[p]`
(monic, degree `≥ 1`, non-leading coefficients divisible by `p`, constant term not divisible
by `p^2`), `(ℤ_[p]⟦X⟧, (E))` is an oriented bounded prism. -/
noncomputable def breuilKisinEisensteinPrism (E : Polynomial ℤ_[p])
    (hMonic : E.Monic) (hDeg : 1 ≤ E.natDegree)
    (hCoeff : ∀ k < E.natDegree, (p : ℤ_[p]) ∣ E.coeff k)
    (hConst : ¬ (p : ℤ_[p]) ^ 2 ∣ E.coeff 0) :
    OrientedBoundedPrism p (PowerSeries ℤ_[p]) where
  deltaStruct := padicPowerSeriesDeltaStruct p
  d := (E : PowerSeries ℤ_[p])
  d_mem_nonZeroDivisors := by
    rw [mem_nonZeroDivisors_iff_ne_zero]; intro h0
    have hc : ((E : PowerSeries ℤ_[p])).coeff E.natDegree = 0 := by rw [h0]; simp
    rw [Polynomial.coeff_coe, hMonic.coeff_natDegree] at hc; exact one_ne_zero hc
  d_distinguished := by
    rw [DeltaRingStruct.isDistinguished_iff, PowerSeries.isUnit_iff_constantCoeff]
    obtain ⟨u, hu⟩ := hCoeff 0 (by omega)
    have hnu : ¬ (p : ℤ_[p]) ∣ u := fun ⟨v, hv⟩ ↦ hConst ⟨v, by rw [hu, hv, sq]; ring⟩
    have hu_unit : IsUnit u := by
      by_contra hnot
      have hmem : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal u).mpr hnot
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem; exact hnu hmem
    have hc := congrArg PowerSeries.constantCoeff
      ((padicPowerSeriesDeltaStruct p).frobeniusLift_sub_pow (E : PowerSeries ℤ_[p]))
    simp only [map_sub, map_pow, map_mul, map_natCast,
      constantCoeff_padicPowerSeries_frobeniusLift, Polynomial.constantCoeff_coe] at hc
    have hp_ge : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
    have hpow : (p : ℤ_[p]) ^ p * u ^ p = (p : ℤ_[p]) * ((p : ℤ_[p]) ^ (p - 1) * u ^ p) := by
      have hmul : (p : ℤ_[p]) * (p : ℤ_[p]) ^ (p - 1) = (p : ℤ_[p]) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      rw [← hmul]; ring
    have hdelta_c : PowerSeries.constantCoeff ((padicPowerSeriesDeltaStruct p).delta E) =
        u - (p : ℤ_[p]) ^ (p - 1) * u ^ p := by
      apply padicInt_isSMulRegular_p p
      simp only [smul_eq_mul]; rw [← hc, hu, mul_pow, mul_sub]; linear_combination -hpow
    rw [hdelta_c]
    have hmem_max : (p : ℤ_[p]) ^ (p - 1) * u ^ p ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have hnot_max : u - (p : ℤ_[p]) ^ (p - 1) * u ^ p ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
      intro hsub
      have hu_mem : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        simpa using (IsLocalRing.maximalIdeal ℤ_[p]).add_mem hsub hmem_max
      exact (IsLocalRing.mem_maximalIdeal u).mp hu_mem hu_unit
    exact not_not.mp fun hnot ↦ hnot_max ((IsLocalRing.mem_maximalIdeal _).mpr hnot)
  derivedComplete := by
    apply (padicPowerSeries_isDerivedComplete_span_p_X p).of_le
    rw [Ideal.span_le]; rintro x (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · obtain ⟨u, hu⟩ := hCoeff 0 (by omega)
      have hdecomp : (E : PowerSeries ℤ_[p]) =
          (PowerSeries.mk fun n ↦ ((E : PowerSeries ℤ_[p])).coeff (n + 1)) * PowerSeries.X +
            PowerSeries.C (E.coeff 0) := by
        simpa only [Polynomial.constantCoeff_coe] using
          PowerSeries.eq_shift_mul_X_add_const (E : PowerSeries ℤ_[p])
      rw [hdecomp, hu, map_mul, map_natCast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  boundedPTorsion := by
    apply Module.HasBoundedPTorsion.of_torsionFree; intro q hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change p • Ideal.Quotient.mk (Ideal.span {(E : PowerSeries ℤ_[p])}) f = 0 at hq
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨g, hg⟩ := hq
    let π : PowerSeries ℤ_[p] →+* PowerSeries (ZMod p) :=
      PowerSeries.map (PadicInt.toZMod (p := p))
    have hπp : π (p : PowerSeries ℤ_[p]) = 0 := by
      rw [map_natCast, ← map_natCast PowerSeries.C, ZMod.natCast_self, map_zero]
    have hπ0 : π (E : PowerSeries ℤ_[p]) * π g = 0 := by
      rw [← map_mul, ← hg, map_mul, hπp, zero_mul]
    have hπE_ne : π (E : PowerSeries ℤ_[p]) ≠ 0 := by
      intro hzero
      have hc := congrArg (PowerSeries.coeff E.natDegree) hzero
      simp only [π, PowerSeries.coeff_map, Polynomial.coeff_coe, hMonic.coeff_natDegree,
        map_one, map_zero] at hc
      exact one_ne_zero hc
    have hπg : π g = 0 := (mul_eq_zero.mp hπ0).resolve_left hπE_ne
    have hg_dvd : ∀ n : ℕ, (p : ℤ_[p]) ∣ g.coeff n := fun n ↦ by
      have hmem : g.coeff n ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        simpa [RingHom.mem_ker, π, PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hπg
      rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    let h : PowerSeries ℤ_[p] := PowerSeries.mk fun n ↦ (hg_dvd n).choose
    have hgh : g = (p : PowerSeries ℤ_[p]) * h := PowerSeries.ext fun n ↦ by
      rw [PowerSeries.coeff_natCast_mul, PowerSeries.coeff_mk]; exact (hg_dvd n).choose_spec
    refine ⟨h, padicPowerSeries_isSMulRegular_p p ?_⟩
    simp only [smul_eq_mul]; rw [hg, hgh]; ring

/-- The linear Eisenstein polynomial `X - p` over `ℤ_[p]` defines a Breuil–Kisin prism. -/
noncomputable def breuilKisinLinearPrism : OrientedBoundedPrism p (PowerSeries ℤ_[p]) :=
  breuilKisinEisensteinPrism p (Polynomial.X - Polynomial.C (p : ℤ_[p]))
    (Polynomial.monic_X_sub_C (p : ℤ_[p])) (by rw [Polynomial.natDegree_X_sub_C])
    (fun k hk ↦ by
      rw [Polynomial.natDegree_X_sub_C] at hk; have hk0 : k = 0 := by omega
      subst hk0; simp)
    (by
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
        dvd_neg]
      rintro ⟨c, hc⟩
      have h1 : (p : ℤ_[p]) * c = 1 := by
        apply padicInt_isSMulRegular_p p; simp only [smul_eq_mul]; linear_combination -hc
      exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one c h1))

/-- **Sharpness Witness for Breuil–Kisin Nygaard Filtration**: on the linear Breuil–Kisin prism
`(ℤ_[p]⟦X⟧, (X - p))`:
1. `X - p ∉ 𝒩^{≥ 1}` (hence `(d) * 𝒩^{≥ 0} ⊈ 𝒩^{≥ 1}` on the untwisted ring);
2. `X - p^p ∈ 𝒩^{≥ 1}` (non-vacuous nontrivial element of `𝒩^{≥ 1}`). -/
theorem breuilKisinLinearPrism_nygaard_sharp :
    ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) ∉
        (breuilKisinLinearPrism p).nygaardIdeal 1 ∧
      ¬ (Ideal.span {(breuilKisinLinearPrism p).d} *
          (breuilKisinLinearPrism p).nygaardFiltration 0 ≤
          (breuilKisinLinearPrism p).nygaardFiltration 1) ∧
      ((Polynomial.X - Polynomial.C ((p : ℤ_[p]) ^ p) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) ∈
        (breuilKisinLinearPrism p).nygaardIdeal 1 := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hd_eq : (breuilKisinLinearPrism p).d = PowerSeries.X - PowerSeries.C (p : ℤ_[p]) := by
    change ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) = _
    rw [sub_eq_add_neg, Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_X, Polynomial.coe_C,
      ← sub_eq_add_neg]
  have hnot_mem :
      ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) ∉
        (breuilKisinLinearPrism p).nygaardIdeal 1 := by
    intro hmem
    rw [OrientedBoundedPrism.mem_nygaardIdeal_iff_dvd, pow_one] at hmem
    change (breuilKisinLinearPrism p).d ∣
      (padicPowerSeriesDeltaStruct p).frobeniusLift (breuilKisinLinearPrism p).d at hmem
    rw [hd_eq] at hmem; obtain ⟨g, hg⟩ := hmem
    have hmul : (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) * g =
        PowerSeries.X * g - PowerSeries.C (p : ℤ_[p]) * g := sub_mul _ _ _
    have hc0 : ((padicPowerSeriesDeltaStruct p).frobeniusLift PowerSeries.X).coeff 0 -
        ((padicPowerSeriesDeltaStruct p).frobeniusLift (PowerSeries.C (p : ℤ_[p]))).coeff 0 =
        (PowerSeries.X * g - PowerSeries.C (p : ℤ_[p]) * g).coeff 0 := by
      simpa only [map_sub, hmul] using congrArg (PowerSeries.coeff 0) hg
    rw [coeff_padicPowerSeries_frobeniusLift, coeff_padicPowerSeries_frobeniusLift,
      ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_zero p) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_zero p) h), Nat.zero_div] at hc0
    simp only [PowerSeries.coeff_zero_X, PowerSeries.coeff_zero_C, zero_sub, map_sub,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul] at hc0
    have hg0 : g.coeff 0 = 1 := by
      apply padicInt_isSMulRegular_p p; simp only [smul_eq_mul]; linear_combination hc0
    have hc1 : ((padicPowerSeriesDeltaStruct p).frobeniusLift PowerSeries.X).coeff 1 -
        ((padicPowerSeriesDeltaStruct p).frobeniusLift (PowerSeries.C (p : ℤ_[p]))).coeff 1 =
        (PowerSeries.X * g - PowerSeries.C (p : ℤ_[p]) * g).coeff 1 := by
      simpa only [map_sub, hmul] using congrArg (PowerSeries.coeff 1) hg
    have hp_ndvd : ¬ p ∣ 1 := Nat.Prime.not_dvd_one Fact.out
    rw [coeff_padicPowerSeries_frobeniusLift, coeff_padicPowerSeries_frobeniusLift,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ndvd),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ndvd)] at hc1
    simp only [sub_self, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, hg0] at hc1
    exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one (g.coeff 1) (by linear_combination hc1))
  refine ⟨hnot_mem, ?_, ?_⟩
  · intro hle
    have hmem : (breuilKisinLinearPrism p).d ∈ (breuilKisinLinearPrism p).nygaardIdeal 1 := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, OrientedBoundedPrism.nygaardFiltration_natCast,
        OrientedBoundedPrism.nygaardFiltration_zero] at hle
      exact hle <| by
        simpa only [mul_one] using Ideal.mul_mem_mul
          (Ideal.mem_span_singleton_self (breuilKisinLinearPrism p).d)
          (Submodule.mem_top : (1 : PowerSeries ℤ_[p]) ∈ (⊤ : Ideal (PowerSeries ℤ_[p])))
    exact hnot_mem hmem
  · rw [OrientedBoundedPrism.mem_nygaardIdeal_iff_dvd, pow_one, hd_eq]
    have hy_eq : ((Polynomial.X - Polynomial.C ((p : ℤ_[p]) ^ p) : Polynomial ℤ_[p]) :
        PowerSeries ℤ_[p]) = PowerSeries.X - PowerSeries.C ((p : ℤ_[p]) ^ p) := by
      rw [sub_eq_add_neg, Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_X,
        Polynomial.coe_C, ← sub_eq_add_neg]
    rw [hy_eq]
    change (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) ∣
      (padicPowerSeriesDeltaStruct p).frobeniusLift (PowerSeries.X -
        PowerSeries.C ((p : ℤ_[p]) ^ p))
    rw [padicPowerSeriesDeltaStruct_frobeniusLift_eq]
    change (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) ∣
      PowerSeries.expand p hp_ne (PowerSeries.X - PowerSeries.C ((p : ℤ_[p]) ^ p))
    rw [map_sub, PowerSeries.expand_X, PowerSeries.expand_C, map_pow]
    exact sub_dvd_pow_sub_pow PowerSeries.X (PowerSeries.C (p : ℤ_[p])) p

end PadicWitnesses

end RingTheory.PrismNygaardReesSen
