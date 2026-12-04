module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.Ring
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Rig Derivations, Monoidal Categories with Sums, and Dual Categories

This module generalizes the dual number construction from commutative rigs (`CommSemiring`) to
monoidal categories with sums (`SumCategory` and `MonoidalSumCategory`), working strictly under
standard Lean axioms:

1. **Rig derivations (`CategoryTheory.RigDerivation`)**: derivations `∂ : S → S` on a commutative
   rig `S` satisfying `∂ (a + b) = ∂ a + ∂ b`, `∂ 1 = 0`, and the Leibniz product rule
   `∂ (a * b) = a * ∂ b + ∂ a * b` (whence `∂ 0 = 0`), the formal polynomial differentiation
   witness `RigDerivation.polynomialDerivative` on `Polynomial S`, and the exact bijection
   `RigDerivation.equivDualSection` with rig homomorphisms `S →+* DualNumber S` splitting the
   scalar projection.
2. **Monoidal categories with sums (`CategoryTheory.SumCategory`,
   `CategoryTheory.MonoidalSumCategory`)**: categories equipped with `AddCommMonoid` structures on
   homsets over which composition and tensor product distribute, generalizing `Preadditive` and
   `MonoidalPreadditive` without requiring additive inverses.
3. **Dual categories (`CategoryTheory.DualCategory`)**: for any monoidal category with sums `C`,
   the category `DualCategory C` with the same objects and dual-number homsets `f + f' ε`
   (`(X ⟶ Y) ≃+ DualNumber (X.as ⟶ Y.as)`), equipped with full `Category`, `MonoidalCategory`,
   `SumCategory`, and `MonoidalSumCategory` instances, the nilpotent scalar `DualCategory.eps`,
   the projection functor `DualCategory.fstFunctor`, the inclusion `DualCategory.inlFunctor`, and
   the equivalence `CatDerivation.equivDualFunctor` between `CatDerivation C` and sum-preserving
   strict monoidal sections `DualSection C` into `DualCategory C` (witnessed by the canonical
   grading derivation `DualCategory.eulerDerivation`).

## Main declarations

- `CategoryTheory.RigDerivation`, `CategoryTheory.RigDerivation.equivDualSection`,
  `CategoryTheory.RigDerivation.polynomialDerivative`: derivations on commutative rigs, their
  dual-number rig homomorphism sections, and formal differentiation on `Polynomial S`.
- `CategoryTheory.SumCategory`, `CategoryTheory.MonoidalSumCategory`: monoidal categories enriched
  in commutative monoids.
- `CategoryTheory.DualCategory`, `CategoryTheory.DualCategory.Hom`,
  `CategoryTheory.DualCategory.homEquivDualNumber`, `CategoryTheory.DualCategory.eps`,
  `CategoryTheory.DualCategory.fstFunctor`, `CategoryTheory.DualCategory.inlFunctor`: the dual
  category of a monoidal category with sums and its structural functors.
- `CategoryTheory.CatDerivation`, `CategoryTheory.CatDerivation.map_tensorHom`,
  `CategoryTheory.CatDerivation.ofTensor`, `CategoryTheory.CatDerivation.DualSection`,
  `CategoryTheory.CatDerivation.equivDualFunctor`,
  `CategoryTheory.DualCategory.eulerDerivation`: derivations on monoidal categories with sums,
  their bijection with sum-preserving strict monoidal sections into the dual category, and the
  Euler derivation on `DualCategory C`.
-/

@[expose] public section

open TrivSqZeroExt DualNumber

namespace CategoryTheory

open MonoidalCategory

/-! ### 1. Derivations on commutative rigs -/

section RigDerivation

/-- A derivation on a commutative rig `S` (`[CommSemiring S]`): an additive map `∂ : S → S`
annihilating `1` and satisfying the Leibniz product rule `∂ (a * b) = a * ∂ b + ∂ a * b`. -/
structure RigDerivation (S : Type*) [CommSemiring S] where
  /-- The underlying map `S → S`. -/
  toFun : S → S
  /-- Additivity of the derivation. -/
  map_add' : ∀ a b : S, toFun (a + b) = toFun a + toFun b
  /-- Annihilation of the multiplicative identity `1`. -/
  map_one' : toFun 1 = 0
  /-- The Leibniz product rule. -/
  leibniz' : ∀ a b : S, toFun (a * b) = a * toFun b + toFun a * b

namespace RigDerivation

section Basic

variable {S : Type*} [CommSemiring S]

instance : FunLike (RigDerivation S) S S where
  coe d := d.toFun
  coe_injective d₁ d₂ h := by cases d₁; cases d₂; congr

@[ext]
theorem ext (d₁ d₂ : RigDerivation S) (h : ∀ a : S, d₁ a = d₂ a) : d₁ = d₂ :=
  DFunLike.ext d₁ d₂ h

/-- Explicit evaluation of a `RigDerivation`. -/
theorem apply_def (d : RigDerivation S) (a : S) : d a = d.toFun a := rfl

/-- Additivity of a rig derivation. -/
@[simp]
theorem map_add (d : RigDerivation S) (a b : S) : d (a + b) = d a + d b :=
  d.map_add' a b

/-- A rig derivation annihilates `1`. -/
@[simp]
theorem map_one (d : RigDerivation S) : d 1 = 0 :=
  d.map_one'

/-- Leibniz product rule for a rig derivation. -/
theorem map_mul (d : RigDerivation S) (a b : S) : d (a * b) = a * d b + d a * b :=
  d.leibniz' a b

/-- A rig derivation annihilates `0` (derived from the Leibniz rule at `0 * 0`). -/
@[simp]
theorem map_zero (d : RigDerivation S) : d 0 = 0 := by
  have h := d.map_mul 0 0
  rw [mul_zero, zero_mul, mul_zero, zero_add] at h
  exact h

/-- A rig derivation annihilates every natural number cast. -/
@[simp]
theorem map_natCast (d : RigDerivation S) (n : ℕ) : d (n : S) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- A rig derivation preserves finite sums. -/
theorem map_sum {ι : Type*} (d : RigDerivation S) (s : Finset ι) (f : ι → S) :
    d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

/-- Power rule `d (a ^ (n + 1)) = (n + 1) * a ^ n * d a` for a rig derivation. -/
theorem map_pow_succ (d : RigDerivation S) (a : S) (n : ℕ) :
    d (a ^ (n + 1)) = ((n + 1 : ℕ) : S) * a ^ n * d a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, ih]
    push_cast
    ring

/-- The zero derivation on `S`. -/
instance : Zero (RigDerivation S) where
  zero :=
    { toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_one' := rfl
      leibniz' := fun _ _ ↦ by simp }

@[simp]
theorem zero_apply (a : S) : (0 : RigDerivation S) a = 0 := rfl

/-- Pointwise sum of two rig derivations on `S`. -/
instance : Add (RigDerivation S) where
  add d₁ d₂ :=
    { toFun := fun a ↦ d₁ a + d₂ a
      map_add' := fun a b ↦ by simp only [map_add]; ac_rfl
      map_one' := by simp
      leibniz' := fun a b ↦ by
        simp only [map_mul, mul_add, add_mul]
        ac_rfl }

@[simp]
theorem add_apply (d₁ d₂ : RigDerivation S) (a : S) : (d₁ + d₂) a = d₁ a + d₂ a := rfl

/-- Natural-number scalar multiplication of a rig derivation. -/
instance : SMul ℕ (RigDerivation S) where
  smul n d :=
    { toFun := fun a ↦ n • d a
      map_add' := fun a b ↦ by rw [map_add, nsmul_add]
      map_one' := by simp
      leibniz' := fun a b ↦ by
        simp only [map_mul, nsmul_add]
        rw [smul_mul_assoc, mul_smul_comm] }

@[simp]
theorem nsmul_apply (n : ℕ) (d : RigDerivation S) (a : S) : (n • d) a = n • d a := rfl

instance : AddCommMonoid (RigDerivation S) where
  zero_add d := by ext a; simp
  add_zero d := by ext a; simp
  add_assoc d₁ d₂ d₃ := by ext a; simp [add_assoc]
  add_comm d₁ d₂ := by ext a; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero d := by ext a; simp
  nsmul_succ n d := by
    ext a
    change (n + 1) • d a = n • d a + d a
    rw [succ_nsmul]

/-- The unital rig homomorphism `S →+* DualNumber S` sending `a` to `a + (d a) ε`. -/
def toDualRingHom (d : RigDerivation S) : S →+* DualNumber S where
  toFun a := inl a + inr (d a)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [map_mul]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp]
theorem fst_toDualRingHom (d : RigDerivation S) (a : S) : (d.toDualRingHom a).fst = a := by
  simp [toDualRingHom]

@[simp]
theorem snd_toDualRingHom (d : RigDerivation S) (a : S) : (d.toDualRingHom a).snd = d a := by
  simp [toDualRingHom]

/-- Extracting a `RigDerivation S` from a rig homomorphism `φ : S →+* DualNumber S` splitting
`fstHom S S S`. -/
def ofDualSection (φ : S →+* DualNumber S)
    (hφ : (fstHom S S S : DualNumber S →+* S).comp φ = RingHom.id S) : RigDerivation S where
  toFun a := (φ a).snd
  map_add' a b := by simp
  map_one' := by simp
  leibniz' a b := by
    have ha : (φ a).fst = a := DFunLike.congr_fun hφ a
    have hb : (φ b).fst = b := DFunLike.congr_fun hφ b
    rw [φ.map_mul, DualNumber.snd_mul, ha, hb]

@[simp]
theorem ofDualSection_apply (φ : S →+* DualNumber S)
    (hφ : (fstHom S S S : DualNumber S →+* S).comp φ = RingHom.id S) (a : S) :
    ofDualSection φ hφ a = (φ a).snd := rfl

/-- Bijection between rig derivations on `S` and unital rig homomorphisms `S →+* DualNumber S`
splitting the scalar projection `fstHom S S S`. -/
def equivDualSection :
    RigDerivation S ≃
      { φ : S →+* DualNumber S //
        (fstHom S S S : DualNumber S →+* S).comp φ = RingHom.id S } where
  toFun d := ⟨d.toDualRingHom, by ext a; simp⟩
  invFun p := ofDualSection p.1 p.2
  left_inv d := by ext a; simp
  right_inv p := by
    rcases p with ⟨φ, hφ⟩
    ext a
    · simpa using (DFunLike.congr_fun hφ a).symm
    · simp

@[simp]
theorem equivDualSection_apply (d : RigDerivation S) :
    (equivDualSection d).1 = d.toDualRingHom := rfl

@[simp]
theorem equivDualSection_symm_apply
    (p : { φ : S →+* DualNumber S //
      (fstHom S S S : DualNumber S →+* S).comp φ = RingHom.id S }) (a : S) :
    (equivDualSection.symm p) a = (p.1 a).snd := rfl

end Basic

/-- Formal polynomial differentiation as a `RigDerivation` on `Polynomial S` for any commutative
semiring `S` (including commutative rigs without negation such as `ℕ`). -/
noncomputable def polynomialDerivative (S : Type*) [CommSemiring S] :
    RigDerivation (Polynomial S) where
  toFun := Polynomial.derivative
  map_add' := Polynomial.derivative.map_add
  map_one' := Polynomial.derivative_one
  leibniz' p q := by rw [Polynomial.derivative_mul, add_comm]

@[simp]
theorem polynomialDerivative_apply (S : Type*) [CommSemiring S] (p : Polynomial S) :
    polynomialDerivative S p = Polynomial.derivative p := rfl

theorem polynomialDerivative_X (S : Type*) [CommSemiring S] :
    polynomialDerivative S Polynomial.X = 1 :=
  Polynomial.derivative_X

theorem polynomialDerivative_ne_zero (S : Type*) [CommSemiring S] [Nontrivial S] :
    polynomialDerivative S ≠ 0 := by
  intro h
  have hx : polynomialDerivative S Polynomial.X = (0 : RigDerivation (Polynomial S)) Polynomial.X :=
    DFunLike.congr_fun h Polynomial.X
  rw [polynomialDerivative_X, zero_apply] at hx
  exact one_ne_zero hx

instance instNontrivialPolynomial (S : Type*) [CommSemiring S] [Nontrivial S] :
    Nontrivial (RigDerivation (Polynomial S)) :=
  ⟨⟨polynomialDerivative S, 0, polynomialDerivative_ne_zero S⟩⟩

end RigDerivation

end RigDerivation

/-! ### 2. Monoidal categories with sums -/

section SumCategory

universe v u

/-- A category enriched in commutative monoids: each homset carries an `AddCommMonoid` and
composition preserves `0` and `+` in both arguments. -/
class SumCategory (C : Type u) [Category.{v} C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)] : Prop where
  /-- Composition with `0` on the left yields `0`. -/
  zero_comp : ∀ {X Y Z : C} (g : Y ⟶ Z), (0 : X ⟶ Y) ≫ g = 0 := by cat_disch
  /-- Composition with `0` on the right yields `0`. -/
  comp_zero : ∀ {X Y Z : C} (f : X ⟶ Y), f ≫ (0 : Y ⟶ Z) = 0 := by cat_disch
  /-- Composition distributes over addition on the left. -/
  add_comp : ∀ {X Y Z : C} (f₁ f₂ : X ⟶ Y) (g : Y ⟶ Z),
    (f₁ + f₂) ≫ g = f₁ ≫ g + f₂ ≫ g := by cat_disch
  /-- Composition distributes over addition on the right. -/
  comp_add : ∀ {X Y Z : C} (f : X ⟶ Y) (g₁ g₂ : Y ⟶ Z),
    f ≫ (g₁ + g₂) = f ≫ g₁ + f ≫ g₂ := by cat_disch

attribute [simp] SumCategory.zero_comp SumCategory.comp_zero
attribute [simp] SumCategory.add_comp SumCategory.comp_add

instance (C : Type u) [Category.{v} C] [Preadditive C] : SumCategory C where
  zero_comp _ := by simp
  comp_zero _ := by simp
  add_comp _ _ _ := by simp
  comp_add _ _ _ := by simp

namespace SumCategory

variable {C : Type u} [Category.{v} C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C]

/-- Left composition as an `AddMonoidHom`. -/
def compLeftAddHom {X Y Z : C} (f : X ⟶ Y) : (Y ⟶ Z) →+ (X ⟶ Z) where
  toFun g := f ≫ g
  map_zero' := comp_zero f
  map_add' := comp_add f

@[simp]
theorem compLeftAddHom_apply {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    compLeftAddHom f g = f ≫ g := rfl

/-- Right composition as an `AddMonoidHom`. -/
def compRightAddHom {X Y Z : C} (g : Y ⟶ Z) : (X ⟶ Y) →+ (X ⟶ Z) where
  toFun f := f ≫ g
  map_zero' := zero_comp g
  map_add' f₁ f₂ := add_comp f₁ f₂ g

@[simp]
theorem compRightAddHom_apply {X Y Z : C} (g : Y ⟶ Z) (f : X ⟶ Y) :
    compRightAddHom g f = f ≫ g := rfl

@[simp]
theorem nsmul_comp {X Y Z : C} (n : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (n • f) ≫ g = n • (f ≫ g) :=
  map_nsmul (compRightAddHom g) n f

@[simp]
theorem comp_nsmul {X Y Z : C} (f : X ⟶ Y) (n : ℕ) (g : Y ⟶ Z) :
    f ≫ (n • g) = n • (f ≫ g) :=
  map_nsmul (compLeftAddHom f) n g

/-- Composition distributes over finite sums on the left. -/
theorem sum_comp {ι : Type*} {X Y Z : C} (s : Finset ι) (f : ι → (X ⟶ Y)) (g : Y ⟶ Z) :
    (∑ i ∈ s, f i) ≫ g = ∑ i ∈ s, f i ≫ g :=
  map_sum (compRightAddHom g) f s

/-- Composition distributes over finite sums on the right. -/
theorem comp_sum {ι : Type*} {X Y Z : C} (f : X ⟶ Y) (s : Finset ι) (g : ι → (Y ⟶ Z)) :
    f ≫ (∑ i ∈ s, g i) = ∑ i ∈ s, f ≫ g i :=
  map_sum (compLeftAddHom f) g s

end SumCategory

/-- A monoidal category with sums: a `SumCategory` whose tensor whiskerings preserve `0` and `+`. -/
class MonoidalSumCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [∀ X Y : C, AddCommMonoid (X ⟶ Y)] : Prop where
  /-- Left whiskering preserves `0`. -/
  whiskerLeft_zero : ∀ (X : C) {Y Z : C}, X ◁ (0 : Y ⟶ Z) = 0 := by cat_disch
  /-- Right whiskering preserves `0`. -/
  zero_whiskerRight : ∀ {Y Z : C} (X : C), (0 : Y ⟶ Z) ▷ X = 0 := by cat_disch
  /-- Left whiskering distributes over `+`. -/
  whiskerLeft_add : ∀ (X : C) {Y Z : C} (f g : Y ⟶ Z),
    X ◁ (f + g) = X ◁ f + X ◁ g := by cat_disch
  /-- Right whiskering distributes over `+`. -/
  add_whiskerRight : ∀ {Y Z : C} (f g : Y ⟶ Z) (X : C),
    (f + g) ▷ X = f ▷ X + g ▷ X := by cat_disch

attribute [simp] MonoidalSumCategory.whiskerLeft_zero MonoidalSumCategory.zero_whiskerRight
attribute [simp] MonoidalSumCategory.whiskerLeft_add MonoidalSumCategory.add_whiskerRight

instance (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] : MonoidalSumCategory C where
  whiskerLeft_zero _ := by simp
  zero_whiskerRight _ := by simp
  whiskerLeft_add _ _ _ := by simp
  add_whiskerRight _ _ _ := by simp

namespace MonoidalSumCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)]

/-- Left whiskering as an `AddMonoidHom`. -/
def whiskerLeftAddHom [MonoidalSumCategory C] (X : C) {Y Z : C} :
    (Y ⟶ Z) →+ (X ⊗ Y ⟶ X ⊗ Z) where
  toFun f := X ◁ f
  map_zero' := whiskerLeft_zero X
  map_add' := whiskerLeft_add X

@[simp]
theorem whiskerLeftAddHom_apply [MonoidalSumCategory C] (X : C) {Y Z : C} (f : Y ⟶ Z) :
    whiskerLeftAddHom X f = X ◁ f := rfl

/-- Right whiskering as an `AddMonoidHom`. -/
def whiskerRightAddHom [MonoidalSumCategory C] {Y Z : C} (X : C) :
    (Y ⟶ Z) →+ (Y ⊗ X ⟶ Z ⊗ X) where
  toFun f := f ▷ X
  map_zero' := zero_whiskerRight X
  map_add' f g := add_whiskerRight f g X

@[simp]
theorem whiskerRightAddHom_apply [MonoidalSumCategory C] {Y Z : C} (X : C) (f : Y ⟶ Z) :
    whiskerRightAddHom X f = f ▷ X := rfl

@[simp]
theorem whiskerLeft_nsmul [MonoidalSumCategory C] (X : C) {Y Z : C} (n : ℕ) (f : Y ⟶ Z) :
    X ◁ (n • f) = n • (X ◁ f) :=
  map_nsmul (whiskerLeftAddHom X) n f

@[simp]
theorem nsmul_whiskerRight [MonoidalSumCategory C] {Y Z : C} (n : ℕ) (f : Y ⟶ Z) (X : C) :
    (n • f) ▷ X = n • (f ▷ X) :=
  map_nsmul (whiskerRightAddHom X) n f

/-- Left whiskering distributes over finite sums. -/
theorem whiskerLeft_sum [MonoidalSumCategory C] {ι : Type*} (X : C) {Y Z : C}
    (s : Finset ι) (f : ι → (Y ⟶ Z)) :
    X ◁ (∑ i ∈ s, f i) = ∑ i ∈ s, X ◁ f i :=
  map_sum (whiskerLeftAddHom X) f s

/-- Right whiskering distributes over finite sums. -/
theorem sum_whiskerRight [MonoidalSumCategory C] {ι : Type*} {Y Z : C}
    (s : Finset ι) (f : ι → (Y ⟶ Z)) (X : C) :
    (∑ i ∈ s, f i) ▷ X = ∑ i ∈ s, f i ▷ X :=
  map_sum (whiskerRightAddHom X) f s

section SumAndMonoidal

variable [SumCategory C] [MonoidalSumCategory C]

/-- Tensoring with `0` on the right yields `0`. -/
@[simp]
theorem tensor_zero {W X Y Z : C} (f : W ⟶ X) : f ⊗ₘ (0 : Y ⟶ Z) = 0 := by
  simp [tensorHom_def]

/-- Tensoring with `0` on the left yields `0`. -/
@[simp]
theorem zero_tensor {W X Y Z : C} (g : Y ⟶ Z) : (0 : W ⟶ X) ⊗ₘ g = 0 := by
  simp [tensorHom_def]

/-- Tensoring distributes over `+` on the right. -/
theorem tensor_add {W X Y Z : C} (f : W ⟶ X) (g₁ g₂ : Y ⟶ Z) :
    f ⊗ₘ (g₁ + g₂) = f ⊗ₘ g₁ + f ⊗ₘ g₂ := by
  simp [tensorHom_def]

/-- Tensoring distributes over `+` on the left. -/
theorem add_tensor {W X Y Z : C} (f₁ f₂ : W ⟶ X) (g : Y ⟶ Z) :
    (f₁ + f₂) ⊗ₘ g = f₁ ⊗ₘ g + f₂ ⊗ₘ g := by
  simp [tensorHom_def]

/-- Tensor product distributes over finite sums on the right. -/
theorem tensor_sum {ι : Type*} {W X Y Z : C} (f : W ⟶ X) (s : Finset ι) (g : ι → (Y ⟶ Z)) :
    f ⊗ₘ (∑ i ∈ s, g i) = ∑ i ∈ s, f ⊗ₘ g i := by
  simp only [tensorHom_def, whiskerLeft_sum, SumCategory.comp_sum]

/-- Tensor product distributes over finite sums on the left. -/
theorem sum_tensor {ι : Type*} {W X Y Z : C} (s : Finset ι) (f : ι → (W ⟶ X)) (g : Y ⟶ Z) :
    (∑ i ∈ s, f i) ⊗ₘ g = ∑ i ∈ s, f i ⊗ₘ g := by
  simp only [tensorHom_def, sum_whiskerRight, SumCategory.sum_comp]

end SumAndMonoidal

end MonoidalSumCategory

end SumCategory

/-! ### 3. Dual category `D[C]` and categorical derivations -/

section DualCategorySection

universe v u

/-- Wrapper for objects of the dual category `D[C]` associated to a monoidal category with sums `C`.
Morphisms `X ⟶ Y` in `DualCategory C` are formal sums `f + f' ε` (`DualCategory.Hom X Y`). -/
@[ext]
structure DualCategory (C : Type u) where
  /-- Underlying object in `C`. -/
  as : C

namespace DualCategory

section HomStruct

variable {C : Type u} [Category.{v} C]

/-- Morphisms in `DualCategory C` are dual pairs `f + f' ε` of parallel morphisms in `C`. -/
@[ext]
structure Hom (X Y : DualCategory C) : Type v where
  /-- Scalar part `f` of `f + f' ε`. -/
  fst : X.as ⟶ Y.as
  /-- Infinitesimal part `f'` of `f + f' ε`. -/
  snd : X.as ⟶ Y.as

end HomStruct

section CategoryInstance

variable {C : Type u} [Category.{v} C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C]

/-- Identity morphism `𝟙 X + 0 ε` in `DualCategory C`. -/
def id (X : DualCategory C) : Hom X X :=
  ⟨𝟙 X.as, 0⟩

/-- Composition `(f + f' ε) ≫ (g + g' ε) = f ≫ g + (f ≫ g' + f' ≫ g) ε` in `DualCategory C`. -/
def comp {X Y Z : DualCategory C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨f.fst ≫ g.fst, f.fst ≫ g.snd + f.snd ≫ g.fst⟩

instance : Category.{v} (DualCategory C) where
  Hom := Hom
  id := id
  comp := comp
  id_comp f := by
    apply Hom.ext
    · exact Category.id_comp f.fst
    · simp [id, comp]
  comp_id f := by
    apply Hom.ext
    · exact Category.comp_id f.fst
    · simp [id, comp]
  assoc f g h := by
    apply Hom.ext
    · exact Category.assoc f.fst g.fst h.fst
    · change (f.fst ≫ g.fst) ≫ h.snd + (f.fst ≫ g.snd + f.snd ≫ g.fst) ≫ h.fst =
        f.fst ≫ (g.fst ≫ h.snd + g.snd ≫ h.fst) + f.snd ≫ (g.fst ≫ h.fst)
      simp only [Category.assoc, SumCategory.comp_add, SumCategory.add_comp, add_assoc]

@[ext]
theorem hom_ext {X Y : DualCategory C} {f g : X ⟶ Y}
    (hfst : f.fst = g.fst) (hsnd : f.snd = g.snd) : f = g :=
  Hom.ext hfst hsnd

instance (X Y : DualCategory C) : AddCommMonoid (X ⟶ Y) where
  zero := ⟨0, 0⟩
  add f g := ⟨f.fst + g.fst, f.snd + g.snd⟩
  nsmul n f := ⟨n • f.fst, n • f.snd⟩
  zero_add f := Hom.ext (zero_add f.fst) (zero_add f.snd)
  add_zero f := Hom.ext (add_zero f.fst) (add_zero f.snd)
  add_assoc f g h := Hom.ext (add_assoc f.fst g.fst h.fst) (add_assoc f.snd g.snd h.snd)
  add_comm f g := Hom.ext (add_comm f.fst g.fst) (add_comm f.snd g.snd)
  nsmul_zero f := Hom.ext (zero_nsmul f.fst) (zero_nsmul f.snd)
  nsmul_succ n f := Hom.ext (succ_nsmul f.fst n) (succ_nsmul f.snd n)

@[simp]
theorem zero_fst {X Y : DualCategory C} : (0 : X ⟶ Y).fst = 0 := rfl

@[simp]
theorem zero_snd {X Y : DualCategory C} : (0 : X ⟶ Y).snd = 0 := rfl

@[simp]
theorem add_fst {X Y : DualCategory C} (f g : X ⟶ Y) : (f + g).fst = f.fst + g.fst := rfl

@[simp]
theorem add_snd {X Y : DualCategory C} (f g : X ⟶ Y) : (f + g).snd = f.snd + g.snd := rfl

@[simp]
theorem nsmul_fst {X Y : DualCategory C} (n : ℕ) (f : X ⟶ Y) :
    (n • f).fst = n • f.fst := rfl

@[simp]
theorem nsmul_snd {X Y : DualCategory C} (n : ℕ) (f : X ⟶ Y) :
    (n • f).snd = n • f.snd := rfl

/-- Additive equivalence between `(X ⟶ Y)` in `DualCategory C` and `DualNumber (X.as ⟶ Y.as)`. -/
def homEquivDualNumber (X Y : DualCategory C) : (X ⟶ Y) ≃+ DualNumber (X.as ⟶ Y.as) where
  toFun f := (f.fst, f.snd)
  invFun d := ⟨d.fst, d.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem fst_homEquivDualNumber {X Y : DualCategory C} (f : X ⟶ Y) :
    (homEquivDualNumber X Y f).fst = f.fst := rfl

@[simp]
theorem snd_homEquivDualNumber {X Y : DualCategory C} (f : X ⟶ Y) :
    (homEquivDualNumber X Y f).snd = f.snd := rfl

@[simp]
theorem fst_homEquivDualNumber_symm {X Y : DualCategory C} (d : DualNumber (X.as ⟶ Y.as)) :
    ((homEquivDualNumber X Y).symm d).fst = d.fst := rfl

@[simp]
theorem snd_homEquivDualNumber_symm {X Y : DualCategory C} (d : DualNumber (X.as ⟶ Y.as)) :
    ((homEquivDualNumber X Y).symm d).snd = d.snd := rfl

@[simp]
theorem fst_id (X : DualCategory C) : (𝟙 X : X ⟶ X).fst = 𝟙 X.as := rfl

@[simp]
theorem snd_id (X : DualCategory C) : (𝟙 X : X ⟶ X).snd = 0 := rfl

@[simp]
theorem fst_comp {X Y Z : DualCategory C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fst = f.fst ≫ g.fst := rfl

@[simp]
theorem snd_comp {X Y Z : DualCategory C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).snd = f.fst ≫ g.snd + f.snd ≫ g.fst := rfl

instance : SumCategory (DualCategory C) where
  zero_comp g := by ext <;> simp
  comp_zero f := by ext <;> simp
  add_comp f₁ f₂ g := by
    ext
    · simp
    · simp only [snd_comp, add_fst, add_snd, SumCategory.add_comp]; ac_rfl
  comp_add f g₁ g₂ := by
    ext
    · simp
    · simp only [snd_comp, add_fst, add_snd, SumCategory.comp_add]; ac_rfl

variable (C) in
/-- The scalar-part projection functor `DualCategory C ⥤ C`, sending `f + f' ε` to `f`. -/
def fstFunctor : DualCategory C ⥤ C where
  obj X := X.as
  map f := f.fst
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem fstFunctor_obj (X : DualCategory C) : (fstFunctor C).obj X = X.as := rfl

@[simp]
theorem fstFunctor_map {X Y : DualCategory C} (f : X ⟶ Y) :
    (fstFunctor C).map f = f.fst := rfl

variable (C) in
/-- The canonical inclusion functor `C ⥤ DualCategory C`, sending `f` to `f + 0 ε`. -/
def inlFunctor : C ⥤ DualCategory C where
  obj X := ⟨X⟩
  map f := ⟨f, 0⟩
  map_id _ := rfl
  map_comp f g := by ext <;> simp

@[simp]
theorem inlFunctor_obj (X : C) : (inlFunctor C).obj X = ⟨X⟩ := rfl

theorem inlFunctor_map {X Y : C} (f : X ⟶ Y) : (inlFunctor C).map f = ⟨f, 0⟩ := rfl

@[simp]
theorem fst_inlFunctor_map {X Y : C} (f : X ⟶ Y) :
    ((inlFunctor C).map f).fst = f := rfl

@[simp]
theorem snd_inlFunctor_map {X Y : C} (f : X ⟶ Y) :
    ((inlFunctor C).map f).snd = (0 : X ⟶ Y) := rfl

@[simp]
theorem inlFunctor_map_zero (X Y : C) :
    (inlFunctor C).map (0 : X ⟶ Y) = 0 := rfl

@[simp]
theorem inlFunctor_map_add {X Y : C} (f g : X ⟶ Y) :
    (inlFunctor C).map (f + g) = (inlFunctor C).map f + (inlFunctor C).map g := by
  ext
  · rfl
  · exact (add_zero 0).symm

end CategoryInstance

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C]

section MonoidalInstance

variable [MonoidalSumCategory C]

/-- Tensor product on objects in `DualCategory C`. -/
@[reducible]
def tensorObj (X Y : DualCategory C) : DualCategory C :=
  ⟨X.as ⊗ Y.as⟩

/-- Tensor unit in `DualCategory C`. -/
@[reducible]
def tensorUnit : DualCategory C :=
  ⟨𝟙_ C⟩

/-- Tensor product of morphisms `(f + f' ε) ⊗ (g + g' ε) = f ⊗ g + (f ⊗ g' + f' ⊗ g) ε`. -/
def tensorHom {W X Y Z : DualCategory C} (f : W ⟶ X) (g : Y ⟶ Z) :
    tensorObj W Y ⟶ tensorObj X Z :=
  ⟨f.fst ⊗ₘ g.fst, f.fst ⊗ₘ g.snd + f.snd ⊗ₘ g.fst⟩

/-- Left whiskering `X ◁ (f + f' ε) = X ◁ f + (X ◁ f') ε`. -/
def whiskerLeft (X : DualCategory C) {Y Z : DualCategory C} (f : Y ⟶ Z) :
    tensorObj X Y ⟶ tensorObj X Z :=
  ⟨X.as ◁ f.fst, X.as ◁ f.snd⟩

/-- Right whiskering `(f + f' ε) ▷ Y = f ▷ Y + (f' ▷ Y) ε`. -/
def whiskerRight {X Y : DualCategory C} (f : X ⟶ Y) (Z : DualCategory C) :
    tensorObj X Z ⟶ tensorObj Y Z :=
  ⟨f.fst ▷ Z.as, f.snd ▷ Z.as⟩

instance : MonoidalCategory (DualCategory C) where
  tensorObj := tensorObj
  tensorHom := tensorHom
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorHom_def f g := by
    ext
    · exact MonoidalCategory.tensorHom_def f.fst g.fst
    · dsimp [tensorHom, whiskerRight, whiskerLeft]
      simp only [← MonoidalCategory.tensorHom_def]
  id_tensorHom_id X Y := by
    ext
    · exact MonoidalCategory.id_tensorHom_id X.as Y.as
    · simp [tensorHom]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext
    · exact MonoidalCategory.tensorHom_comp_tensorHom f₁.fst f₂.fst g₁.fst g₂.fst
    · dsimp [tensorHom]
      simp only [SumCategory.comp_add, SumCategory.add_comp,
        MonoidalSumCategory.tensor_add, MonoidalSumCategory.add_tensor,
        MonoidalCategory.tensorHom_comp_tensorHom]
      ac_rfl
  whiskerLeft_id X Y := by
    ext
    · exact MonoidalCategory.whiskerLeft_id X.as Y.as
    · simp [whiskerLeft]
  id_whiskerRight X Y := by
    ext
    · exact MonoidalCategory.id_whiskerRight X.as Y.as
    · simp [whiskerRight]
  tensorUnit := tensorUnit
  associator X Y Z :=
    { hom := ⟨(α_ X.as Y.as Z.as).hom, 0⟩
      inv := ⟨(α_ X.as Y.as Z.as).inv, 0⟩
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  associator_naturality f₁ f₂ f₃ := by
    ext
    · exact MonoidalCategory.associator_naturality f₁.fst f₂.fst f₃.fst
    · dsimp [tensorHom]
      simp only [SumCategory.comp_zero, zero_add, SumCategory.zero_comp, add_zero,
        MonoidalSumCategory.add_tensor, MonoidalSumCategory.tensor_add,
        SumCategory.add_comp, SumCategory.comp_add, MonoidalCategory.associator_naturality]
      ac_rfl
  leftUnitor X :=
    { hom := ⟨(λ_ X.as).hom, 0⟩
      inv := ⟨(λ_ X.as).inv, 0⟩
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  leftUnitor_naturality f := by
    ext
    · exact MonoidalCategory.leftUnitor_naturality f.fst
    · dsimp [whiskerLeft]
      simp only [SumCategory.comp_zero, zero_add, SumCategory.zero_comp, add_zero,
        MonoidalCategory.leftUnitor_naturality]
  rightUnitor X :=
    { hom := ⟨(ρ_ X.as).hom, 0⟩
      inv := ⟨(ρ_ X.as).inv, 0⟩
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  rightUnitor_naturality f := by
    ext
    · exact MonoidalCategory.rightUnitor_naturality f.fst
    · dsimp [whiskerRight]
      simp only [SumCategory.comp_zero, zero_add, SumCategory.zero_comp, add_zero,
        MonoidalCategory.rightUnitor_naturality]
  pentagon W X Y Z := by
    ext
    · exact MonoidalCategory.pentagon W.as X.as Y.as Z.as
    · simp [whiskerRight, whiskerLeft]
  triangle X Y := by
    ext
    · exact MonoidalCategory.triangle X.as Y.as
    · simp [whiskerLeft, whiskerRight]

end MonoidalInstance

@[simp]
theorem tensorObj_as [MonoidalSumCategory C] (X Y : DualCategory C) :
    (X ⊗ Y).as = X.as ⊗ Y.as := rfl

@[simp]
theorem tensorUnit_as [MonoidalSumCategory C] :
    (𝟙_ (DualCategory C)).as = 𝟙_ C := rfl

@[simp]
theorem fst_tensorHom [MonoidalSumCategory C] {W X Y Z : DualCategory C}
    (f : W ⟶ X) (g : Y ⟶ Z) :
    (f ⊗ₘ g).fst = f.fst ⊗ₘ g.fst := rfl

@[simp]
theorem snd_tensorHom [MonoidalSumCategory C] {W X Y Z : DualCategory C}
    (f : W ⟶ X) (g : Y ⟶ Z) :
    (f ⊗ₘ g).snd = f.fst ⊗ₘ g.snd + f.snd ⊗ₘ g.fst := rfl

@[simp]
theorem fst_whiskerLeft [MonoidalSumCategory C] (X : DualCategory C)
    {Y Z : DualCategory C} (f : Y ⟶ Z) :
    (X ◁ f).fst = X.as ◁ f.fst := rfl

@[simp]
theorem snd_whiskerLeft [MonoidalSumCategory C] (X : DualCategory C)
    {Y Z : DualCategory C} (f : Y ⟶ Z) :
    (X ◁ f).snd = X.as ◁ f.snd := rfl

@[simp]
theorem fst_whiskerRight [MonoidalSumCategory C] {X Y : DualCategory C}
    (f : X ⟶ Y) (Z : DualCategory C) :
    (f ▷ Z).fst = f.fst ▷ Z.as := rfl

@[simp]
theorem snd_whiskerRight [MonoidalSumCategory C] {X Y : DualCategory C}
    (f : X ⟶ Y) (Z : DualCategory C) :
    (f ▷ Z).snd = f.snd ▷ Z.as := rfl

@[simp]
theorem fst_associator_hom [MonoidalSumCategory C] (X Y Z : DualCategory C) :
    ((α_ X Y Z).hom : _).fst = (α_ X.as Y.as Z.as).hom := rfl

@[simp]
theorem snd_associator_hom [MonoidalSumCategory C] (X Y Z : DualCategory C) :
    ((α_ X Y Z).hom : _).snd = 0 := rfl

@[simp]
theorem fst_associator_inv [MonoidalSumCategory C] (X Y Z : DualCategory C) :
    ((α_ X Y Z).inv : _).fst = (α_ X.as Y.as Z.as).inv := rfl

@[simp]
theorem snd_associator_inv [MonoidalSumCategory C] (X Y Z : DualCategory C) :
    ((α_ X Y Z).inv : _).snd = 0 := rfl

@[simp]
theorem fst_leftUnitor_hom [MonoidalSumCategory C] (X : DualCategory C) :
    ((λ_ X).hom : _).fst = (λ_ X.as).hom := rfl

@[simp]
theorem snd_leftUnitor_hom [MonoidalSumCategory C] (X : DualCategory C) :
    ((λ_ X).hom : _).snd = 0 := rfl

@[simp]
theorem fst_leftUnitor_inv [MonoidalSumCategory C] (X : DualCategory C) :
    ((λ_ X).inv : _).fst = (λ_ X.as).inv := rfl

@[simp]
theorem snd_leftUnitor_inv [MonoidalSumCategory C] (X : DualCategory C) :
    ((λ_ X).inv : _).snd = 0 := rfl

@[simp]
theorem fst_rightUnitor_hom [MonoidalSumCategory C] (X : DualCategory C) :
    ((ρ_ X).hom : _).fst = (ρ_ X.as).hom := rfl

@[simp]
theorem snd_rightUnitor_hom [MonoidalSumCategory C] (X : DualCategory C) :
    ((ρ_ X).hom : _).snd = 0 := rfl

@[simp]
theorem fst_rightUnitor_inv [MonoidalSumCategory C] (X : DualCategory C) :
    ((ρ_ X).inv : _).fst = (ρ_ X.as).inv := rfl

@[simp]
theorem snd_rightUnitor_inv [MonoidalSumCategory C] (X : DualCategory C) :
    ((ρ_ X).inv : _).snd = 0 := rfl

section MonoidalProps

variable [MonoidalSumCategory C]

instance : MonoidalSumCategory (DualCategory C) where
  whiskerLeft_zero X {_ _} := by ext <;> simp
  zero_whiskerRight X := by ext <;> simp
  whiskerLeft_add X {_ _} f g := by ext <;> simp
  add_whiskerRight f g X := by ext <;> simp

variable (C) in
/-- The adjoined nilpotent scalar `ε = 0 + 1 ε : 𝟙_ (DualCategory C) ⟶ 𝟙_ (DualCategory C)`. -/
def eps : 𝟙_ (DualCategory C) ⟶ 𝟙_ (DualCategory C) :=
  ⟨0, 𝟙 (𝟙_ C)⟩

@[simp]
theorem fst_eps : (eps C).fst = 0 := rfl

@[simp]
theorem snd_eps : (eps C).snd = 𝟙 (𝟙_ C) := rfl

/-- The adjoined scalar `ε` squares to zero (`ε ≫ ε = 0`). -/
@[simp]
theorem eps_comp_eps : eps C ≫ eps C = 0 := by
  ext <;> simp

/-- Tensoring `ε` with itself vanishes (`ε ⊗ₘ ε = 0`). -/
@[simp]
theorem eps_tensor_eps : eps C ⊗ₘ eps C = 0 := by
  ext <;> simp

/-- Left-whiskering `ε` over `X` matches right-whiskering `ε` over `X` up to unitors. -/
theorem eps_whiskerRight_eq_whiskerLeft (X : DualCategory C) :
    (λ_ X).inv ≫ (eps C ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ eps C) ≫ (ρ_ X).hom := by
  ext
  · simp
  · simp only [snd_comp, snd_leftUnitor_hom, SumCategory.comp_zero, snd_whiskerRight, snd_eps,
      fst_leftUnitor_hom, zero_add, fst_whiskerRight, fst_eps,
      MonoidalSumCategory.zero_whiskerRight, SumCategory.zero_comp, fst_leftUnitor_inv,
      snd_leftUnitor_inv, add_zero, snd_rightUnitor_hom, snd_whiskerLeft, fst_rightUnitor_hom,
      fst_whiskerLeft, MonoidalSumCategory.whiskerLeft_zero, fst_rightUnitor_inv,
      snd_rightUnitor_inv]
    exact ((TauCeti.circlesCommuteAt_iff (𝟙 (𝟙_ C)) X.as).mp
      (TauCeti.circlesCommuteAt_id X.as)).symm

instance : (fstFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

@[simp]
theorem fstFunctor_ε : Functor.LaxMonoidal.ε (fstFunctor C) = 𝟙 _ := rfl

@[simp]
theorem fstFunctor_μ (X Y : DualCategory C) :
    Functor.LaxMonoidal.μ (fstFunctor C) X Y = 𝟙 _ := rfl

instance : (inlFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X ↦ by ext <;> simp [inlFunctor]
      μIso_hom_natural_right := fun X f ↦ by ext <;> simp [inlFunctor]
      associativity := fun X Y Z ↦ by ext <;> simp [inlFunctor]
      left_unitality := fun X ↦ by ext <;> simp [inlFunctor]
      right_unitality := fun X ↦ by ext <;> simp [inlFunctor] }

@[simp]
theorem inlFunctor_ε : Functor.LaxMonoidal.ε (inlFunctor C) = 𝟙 _ := rfl

@[simp]
theorem inlFunctor_μ (X Y : C) :
    Functor.LaxMonoidal.μ (inlFunctor C) X Y = 𝟙 _ := rfl

end MonoidalProps

end Monoidal

end DualCategory

end DualCategorySection

/-! ### 4. Derivations on monoidal categories with sums -/

section CatDerivationSection

universe v u

/-- A categorical derivation on a monoidal category with sums `C`: an additive operator on homsets
annihilating identities and structural coherence isomorphisms, and satisfying the Leibniz rules for
composition and whiskering (and hence for tensor products). -/
@[ext]
structure CatDerivation (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C] where
  /-- Action on morphisms. -/
  deriv : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y)
  /-- Preservation of zero morphisms. -/
  map_zero' : ∀ {X Y : C}, deriv (0 : X ⟶ Y) = 0 := by cat_disch
  /-- Preservation of addition on homsets. -/
  map_add' : ∀ {X Y : C} (f g : X ⟶ Y), deriv (f + g) = deriv f + deriv g := by cat_disch
  /-- Annihilation of identity morphisms. -/
  map_id' : ∀ (X : C), deriv (𝟙 X) = 0 := by cat_disch
  /-- Product rule for composition. -/
  map_comp' : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    deriv (f ≫ g) = f ≫ deriv g + deriv f ≫ g := by cat_disch
  /-- Product rule for left whiskering. -/
  map_whiskerLeft' : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z),
    deriv (X ◁ f) = X ◁ deriv f := by cat_disch
  /-- Product rule for right whiskering. -/
  map_whiskerRight' : ∀ {X Y : C} (f : X ⟶ Y) (Z : C),
    deriv (f ▷ Z) = deriv f ▷ Z := by cat_disch
  /-- Annihilation of associator morphisms. -/
  map_associator_hom' : ∀ (X Y Z : C), deriv (α_ X Y Z).hom = 0 := by cat_disch
  /-- Annihilation of left unitor morphisms. -/
  map_leftUnitor_hom' : ∀ (X : C), deriv (λ_ X).hom = 0 := by cat_disch
  /-- Annihilation of right unitor morphisms. -/
  map_rightUnitor_hom' : ∀ (X : C), deriv (ρ_ X).hom = 0 := by cat_disch

namespace CatDerivation

section Ops

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C]

/-- Evaluate a `CatDerivation` on a morphism. -/
def apply (D : CatDerivation C) {X Y : C} (f : X ⟶ Y) : X ⟶ Y :=
  D.deriv f

@[simp]
theorem apply_eq_deriv (D : CatDerivation C) {X Y : C} (f : X ⟶ Y) :
    D.apply f = D.deriv f := rfl

@[simp]
theorem map_zero (D : CatDerivation C) (X Y : C) : D.deriv (0 : X ⟶ Y) = 0 :=
  D.map_zero'

@[simp]
theorem map_add (D : CatDerivation C) {X Y : C} (f g : X ⟶ Y) :
    D.deriv (f + g) = D.deriv f + D.deriv g :=
  D.map_add' f g

@[simp]
theorem map_id (D : CatDerivation C) (X : C) : D.deriv (𝟙 X) = 0 :=
  D.map_id' X

theorem map_comp (D : CatDerivation C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.deriv (f ≫ g) = f ≫ D.deriv g + D.deriv f ≫ g :=
  D.map_comp' f g

@[simp]
theorem map_whiskerLeft (D : CatDerivation C) (X : C) {Y Z : C} (f : Y ⟶ Z) :
    D.deriv (X ◁ f) = X ◁ D.deriv f :=
  D.map_whiskerLeft' X f

@[simp]
theorem map_whiskerRight (D : CatDerivation C) {X Y : C} (f : X ⟶ Y) (Z : C) :
    D.deriv (f ▷ Z) = D.deriv f ▷ Z :=
  D.map_whiskerRight' f Z

/-- Product rule for tensor products of morphisms:
`D.deriv (f ⊗ₘ g) = f ⊗ₘ D.deriv g + D.deriv f ⊗ₘ g`. -/
theorem map_tensorHom (D : CatDerivation C) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    D.deriv (f ⊗ₘ g) = f ⊗ₘ D.deriv g + D.deriv f ⊗ₘ g := by
  rw [MonoidalCategory.tensorHom_def, D.map_comp, D.map_whiskerLeft, D.map_whiskerRight,
    ← MonoidalCategory.tensorHom_def, ← MonoidalCategory.tensorHom_def]

/-- Construct a `CatDerivation` from the tensor product rule `deriv (f ⊗ₘ g) = f ⊗ₘ deriv g +
deriv f ⊗ₘ g` in place of separate whiskering axioms. -/
def ofTensor
    (deriv : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y))
    (hzero : ∀ {X Y : C}, deriv (0 : X ⟶ Y) = 0)
    (hadd : ∀ {X Y : C} (f g : X ⟶ Y), deriv (f + g) = deriv f + deriv g)
    (hid : ∀ (X : C), deriv (𝟙 X) = 0)
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), deriv (f ≫ g) = f ≫ deriv g + deriv f ≫ g)
    (htensor : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      deriv (f ⊗ₘ g) = f ⊗ₘ deriv g + deriv f ⊗ₘ g)
    (hassoc : ∀ (X Y Z : C), deriv (α_ X Y Z).hom = 0 := by cat_disch)
    (hleft : ∀ (X : C), deriv (λ_ X).hom = 0 := by cat_disch)
    (hright : ∀ (X : C), deriv (ρ_ X).hom = 0 := by cat_disch) :
    CatDerivation C where
  deriv := deriv
  map_zero' := hzero
  map_add' := hadd
  map_id' := hid
  map_comp' := hcomp
  map_whiskerLeft' X {_ _} f := by
    rw [← MonoidalCategory.id_tensorHom, htensor, hid, MonoidalSumCategory.zero_tensor, add_zero,
      MonoidalCategory.id_tensorHom]
  map_whiskerRight' f Z := by
    rw [← MonoidalCategory.tensorHom_id, htensor, hid, MonoidalSumCategory.tensor_zero, zero_add,
      MonoidalCategory.tensorHom_id]
  map_associator_hom' := hassoc
  map_leftUnitor_hom' := hleft
  map_rightUnitor_hom' := hright

/-- If a categorical derivation annihilates `e.hom` for an isomorphism `e`, it also annihilates
`e.inv`. -/
theorem map_iso_inv_eq_zero (D : CatDerivation C) {X Y : C} (e : X ≅ Y)
    (he : D.deriv e.hom = 0) : D.deriv e.inv = 0 := by
  have h := congrArg D.deriv e.hom_inv_id
  rw [D.map_comp, D.map_id, he, SumCategory.zero_comp, add_zero] at h
  have h2 := congrArg (e.inv ≫ ·) h
  rw [← Category.assoc, e.inv_hom_id, Category.id_comp, SumCategory.comp_zero] at h2
  exact h2

/-- Any categorical derivation annihilates associators. -/
@[simp]
theorem map_associator_hom (D : CatDerivation C) (X Y Z : C) :
    D.deriv (α_ X Y Z).hom = 0 :=
  D.map_associator_hom' X Y Z

/-- Any categorical derivation annihilates inverse associators. -/
@[simp]
theorem map_associator_inv (D : CatDerivation C) (X Y Z : C) :
    D.deriv (α_ X Y Z).inv = 0 :=
  D.map_iso_inv_eq_zero (α_ X Y Z) (D.map_associator_hom X Y Z)

/-- Any categorical derivation annihilates left unitors. -/
@[simp]
theorem map_leftUnitor_hom (D : CatDerivation C) (X : C) :
    D.deriv (λ_ X).hom = 0 :=
  D.map_leftUnitor_hom' X

/-- Any categorical derivation annihilates inverse left unitors. -/
@[simp]
theorem map_leftUnitor_inv (D : CatDerivation C) (X : C) :
    D.deriv (λ_ X).inv = 0 :=
  D.map_iso_inv_eq_zero (λ_ X) (D.map_leftUnitor_hom X)

/-- Any categorical derivation annihilates right unitors. -/
@[simp]
theorem map_rightUnitor_hom (D : CatDerivation C) (X : C) :
    D.deriv (ρ_ X).hom = 0 :=
  D.map_rightUnitor_hom' X

/-- Any categorical derivation annihilates inverse right unitors. -/
@[simp]
theorem map_rightUnitor_inv (D : CatDerivation C) (X : C) :
    D.deriv (ρ_ X).inv = 0 :=
  D.map_iso_inv_eq_zero (ρ_ X) (D.map_rightUnitor_hom X)

/-- A categorical derivation preserves finite sums on homsets. -/
theorem map_sum {ι : Type*} (D : CatDerivation C) {X Y : C} (s : Finset ι)
    (f : ι → (X ⟶ Y)) :
    D.deriv (∑ i ∈ s, f i) = ∑ i ∈ s, D.deriv (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.map_add, ih]

instance : Zero (CatDerivation C) where
  zero :=
    { deriv := fun _ ↦ 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_id' := fun _ ↦ rfl
      map_comp' := fun _ _ ↦ by simp
      map_whiskerLeft' := fun _ {_ _} _ ↦ by simp
      map_whiskerRight' := fun _ _ ↦ by simp
      map_associator_hom' := fun _ _ _ ↦ rfl
      map_leftUnitor_hom' := fun _ ↦ rfl
      map_rightUnitor_hom' := fun _ ↦ rfl }

@[simp]
theorem zero_deriv {X Y : C} (f : X ⟶ Y) : (0 : CatDerivation C).deriv f = 0 := rfl

instance : Add (CatDerivation C) where
  add D₁ D₂ :=
    { deriv := fun f ↦ D₁.deriv f + D₂.deriv f
      map_zero' := by simp
      map_add' := fun f g ↦ by simp only [map_add]; ac_rfl
      map_id' := fun _ ↦ by simp
      map_comp' := fun f g ↦ by
        simp only [map_comp, SumCategory.comp_add, SumCategory.add_comp]
        ac_rfl
      map_whiskerLeft' := fun X {_ _} f ↦ by simp
      map_whiskerRight' := fun f Z ↦ by simp
      map_associator_hom' := fun _ _ _ ↦ by simp
      map_leftUnitor_hom' := fun _ ↦ by simp
      map_rightUnitor_hom' := fun _ ↦ by simp }

@[simp]
theorem add_deriv (D₁ D₂ : CatDerivation C) {X Y : C} (f : X ⟶ Y) :
    (D₁ + D₂).deriv f = D₁.deriv f + D₂.deriv f := rfl

instance : SMul ℕ (CatDerivation C) where
  smul n D :=
    { deriv := fun f ↦ n • D.deriv f
      map_zero' := by simp
      map_add' := fun f g ↦ by rw [map_add, nsmul_add]
      map_id' := fun _ ↦ by simp
      map_comp' := fun f g ↦ by simp [map_comp]
      map_whiskerLeft' := fun X {_ _} f ↦ by simp
      map_whiskerRight' := fun f Z ↦ by simp
      map_associator_hom' := fun _ _ _ ↦ by simp
      map_leftUnitor_hom' := fun _ ↦ by simp
      map_rightUnitor_hom' := fun _ ↦ by simp }

@[simp]
theorem nsmul_deriv (n : ℕ) (D : CatDerivation C) {X Y : C} (f : X ⟶ Y) :
    (n • D).deriv f = n • D.deriv f := rfl

instance : AddCommMonoid (CatDerivation C) where
  zero_add D := by ext; simp
  add_zero D := by ext; simp
  add_assoc D₁ D₂ D₃ := by ext; simp [add_assoc]
  add_comm D₁ D₂ := by ext; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero D := by ext; simp
  nsmul_succ n D := by
    ext X Y f
    exact succ_nsmul (D.deriv f) n

/-- The strict monoidal functor `C ⥤ DualCategory C` induced by `D`, sending `f` to `f + D(f) ε`. -/
def toDualFunctor (D : CatDerivation C) : C ⥤ DualCategory C where
  obj X := ⟨X⟩
  map f := ⟨f, D.deriv f⟩
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp [D.map_comp]

@[simp]
theorem toDualFunctor_obj (D : CatDerivation C) (X : C) :
    (D.toDualFunctor).obj X = ⟨X⟩ := rfl

theorem toDualFunctor_map (D : CatDerivation C) {X Y : C} (f : X ⟶ Y) :
    (D.toDualFunctor).map f = ⟨f, D.deriv f⟩ := rfl

@[simp]
theorem fst_toDualFunctor_map (D : CatDerivation C) {X Y : C} (f : X ⟶ Y) :
    ((D.toDualFunctor).map f).fst = f := rfl

@[simp]
theorem snd_toDualFunctor_map (D : CatDerivation C) {X Y : C} (f : X ⟶ Y) :
    ((D.toDualFunctor).map f).snd = D.deriv f := rfl

@[simp]
theorem toDualFunctor_map_zero (D : CatDerivation C) (X Y : C) :
    (D.toDualFunctor).map (0 : X ⟶ Y) = 0 := by
  ext
  · rfl
  · exact D.map_zero X Y

@[simp]
theorem toDualFunctor_map_add (D : CatDerivation C) {X Y : C} (f g : X ⟶ Y) :
    (D.toDualFunctor).map (f + g) = (D.toDualFunctor).map f + (D.toDualFunctor).map g := by
  ext
  · rfl
  · exact D.map_add f g

instance (D : CatDerivation C) : (D.toDualFunctor).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X ↦ by ext <;> simp [toDualFunctor]
      μIso_hom_natural_right := fun X f ↦ by ext <;> simp [toDualFunctor]
      associativity := fun X Y Z ↦ by ext <;> simp [toDualFunctor]
      left_unitality := fun X ↦ by ext <;> simp [toDualFunctor]
      right_unitality := fun X ↦ by ext <;> simp [toDualFunctor] }

@[simp]
theorem toDualFunctor_ε (D : CatDerivation C) :
    Functor.LaxMonoidal.ε (D.toDualFunctor) = 𝟙 _ := rfl

@[simp]
theorem toDualFunctor_μ (D : CatDerivation C) (X Y : C) :
    Functor.LaxMonoidal.μ (D.toDualFunctor) X Y = 𝟙 _ := rfl

end Ops

/-- A bundled sum-preserving strict monoidal section `C ⥤ DualCategory C` splitting
`DualCategory.fstFunctor`. -/
@[ext]
structure DualSection (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C] where
  /-- Action on morphisms `X ⟶ Y` landing in `⟨X⟩ ⟶ ⟨Y⟩`. -/
  mapHom : ∀ {X Y : C}, (X ⟶ Y) → ((⟨X⟩ : DualCategory C) ⟶ ⟨Y⟩)
  /-- Preservation of zero morphisms. -/
  map_zero' : ∀ {X Y : C}, mapHom (0 : X ⟶ Y) = 0 := by cat_disch
  /-- Preservation of addition on homsets. -/
  map_add' : ∀ {X Y : C} (f g : X ⟶ Y), mapHom (f + g) = mapHom f + mapHom g := by cat_disch
  /-- Preservation of identity morphisms. -/
  map_id' : ∀ (X : C), mapHom (𝟙 X) = 𝟙 (⟨X⟩ : DualCategory C) := by cat_disch
  /-- Preservation of composition. -/
  map_comp' : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    mapHom (f ≫ g) = mapHom f ≫ mapHom g := by cat_disch
  /-- Preservation of left whiskering. -/
  map_whiskerLeft' : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z),
    mapHom (X ◁ f) = (⟨X⟩ : DualCategory C) ◁ mapHom f := by cat_disch
  /-- Preservation of right whiskering. -/
  map_whiskerRight' : ∀ {X Y : C} (f : X ⟶ Y) (Z : C),
    mapHom (f ▷ Z) = mapHom f ▷ (⟨Z⟩ : DualCategory C) := by cat_disch
  /-- Preservation of associator morphisms. -/
  map_associator' : ∀ (X Y Z : C),
    mapHom (α_ X Y Z).hom = (α_ (⟨X⟩ : DualCategory C) ⟨Y⟩ ⟨Z⟩).hom := by cat_disch
  /-- Preservation of left unitor morphisms. -/
  map_leftUnitor' : ∀ (X : C),
    mapHom (λ_ X).hom = (λ_ (⟨X⟩ : DualCategory C)).hom := by cat_disch
  /-- Preservation of right unitor morphisms. -/
  map_rightUnitor' : ∀ (X : C),
    mapHom (ρ_ X).hom = (ρ_ (⟨X⟩ : DualCategory C)).hom := by cat_disch
  /-- Splitting of the scalar projection `fst`. -/
  fst_mapHom' : ∀ {X Y : C} (f : X ⟶ Y), (mapHom f).fst = f := by cat_disch

section Equiv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C]

@[simp]
theorem DualSection.fst_mapHom (F : DualSection C) {X Y : C} (f : X ⟶ Y) :
    (F.mapHom f).fst = f :=
  F.fst_mapHom' f

/-- Underlying strict monoidal functor `C ⥤ DualCategory C` of a `DualSection`. -/
def DualSection.toFunctor (F : DualSection C) : C ⥤ DualCategory C where
  obj X := ⟨X⟩
  map f := F.mapHom f
  map_id := F.map_id'
  map_comp := F.map_comp'

instance (F : DualSection C) : (F.toFunctor).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X ↦ by
        dsimp [DualSection.toFunctor]
        rw [Category.comp_id, Category.id_comp, F.map_whiskerRight']
      μIso_hom_natural_right := fun X f ↦ by
        dsimp [DualSection.toFunctor]
        rw [Category.comp_id, Category.id_comp, F.map_whiskerLeft']
      associativity := fun X Y Z ↦ by
        dsimp [DualSection.toFunctor]
        rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.id_comp, Category.comp_id, Category.comp_id, F.map_associator']
      left_unitality := fun X ↦ by
        dsimp [DualSection.toFunctor]
        rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp,
          F.map_leftUnitor']
      right_unitality := fun X ↦ by
        dsimp [DualSection.toFunctor]
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
          F.map_rightUnitor'] }

/-- Every `DualSection` splits `DualCategory.fstFunctor` strictly. -/
theorem DualSection.toFunctor_comp_fstFunctor (F : DualSection C) :
    F.toFunctor ⋙ DualCategory.fstFunctor C = 𝟭 C :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦
    (F.fst_mapHom f).trans ((Category.id_comp f).symm.trans
      (congrArg (_ ≫ ·) (Category.comp_id f).symm)))

/-- Bijection between categorical derivations on `C` and sum-preserving strict monoidal sections
into `DualCategory C`. -/
def equivDualFunctor : CatDerivation C ≃ DualSection C where
  toFun D :=
    { mapHom := fun f ↦ ⟨f, D.deriv f⟩
      map_zero' := by intros; ext <;> simp
      map_add' := fun f g ↦ by ext <;> simp
      map_id' := fun X ↦ by ext <;> simp
      map_comp' := fun f g ↦ by ext <;> simp [D.map_comp]
      map_whiskerLeft' := fun X {_ _} f ↦ by ext <;> simp
      map_whiskerRight' := fun f Z ↦ by ext <;> simp
      map_associator' := fun X Y Z ↦ by ext <;> simp
      map_leftUnitor' := fun X ↦ by ext <;> simp
      map_rightUnitor' := fun X ↦ by ext <;> simp
      fst_mapHom' := fun _ ↦ rfl }
  invFun F :=
    { deriv := fun f ↦ (F.mapHom f).snd
      map_zero' := by intros; rw [F.map_zero']; simp
      map_add' := fun f g ↦ by rw [F.map_add']; simp
      map_id' := fun X ↦ by rw [F.map_id']; simp
      map_comp' := fun f g ↦ by rw [F.map_comp']; simp
      map_whiskerLeft' := fun X {_ _} f ↦ by rw [F.map_whiskerLeft']; simp
      map_whiskerRight' := fun f Z ↦ by rw [F.map_whiskerRight']; simp
      map_associator_hom' := fun X Y Z ↦ by rw [F.map_associator']; simp
      map_leftUnitor_hom' := fun X ↦ by rw [F.map_leftUnitor']; simp
      map_rightUnitor_hom' := fun X ↦ by rw [F.map_rightUnitor']; simp }
  left_inv D := by ext; rfl
  right_inv F := by
    ext X Y f
    · exact (F.fst_mapHom f).symm
    · rfl

@[simp]
theorem equivDualFunctor_apply_mapHom (D : CatDerivation C) {X Y : C} (f : X ⟶ Y) :
    (equivDualFunctor D).mapHom f = DualCategory.Hom.mk f (D.deriv f) := rfl

@[simp]
theorem equivDualFunctor_symm_apply_deriv (F : DualSection C) {X Y : C} (f : X ⟶ Y) :
    (equivDualFunctor.symm F).deriv f = (F.mapHom f).snd := rfl

end Equiv

end CatDerivation

namespace DualCategory

section EulerDerivation

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C]

/-- The canonical Euler (infinitesimal degree) derivation `f + f' ε ↦ f' ε` on `DualCategory C`. -/
def eulerDerivation : CatDerivation (DualCategory C) where
  deriv f := ⟨0, f.snd⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_id' _ := rfl
  map_comp' f g := by ext <;> simp
  map_whiskerLeft' X {_ _} f := by ext <;> simp
  map_whiskerRight' f Z := by ext <;> simp
  map_associator_hom' _ _ _ := rfl
  map_leftUnitor_hom' _ := rfl
  map_rightUnitor_hom' _ := rfl

@[simp]
theorem fst_eulerDerivation {X Y : DualCategory C} (f : X ⟶ Y) :
    ((eulerDerivation C).deriv f).fst = 0 := rfl

@[simp]
theorem snd_eulerDerivation {X Y : DualCategory C} (f : X ⟶ Y) :
    ((eulerDerivation C).deriv f).snd = f.snd := rfl

@[simp]
theorem eulerDerivation_eps :
    (eulerDerivation C).deriv (eps C) = eps C := rfl

theorem eulerDerivation_ne_zero [Nontrivial (𝟙_ C ⟶ 𝟙_ C)] :
    eulerDerivation C ≠ 0 := by
  intro h
  have heps : ((eulerDerivation C).deriv (eps C)).snd =
      ((0 : CatDerivation (DualCategory C)).deriv (eps C)).snd :=
    congrArg Hom.snd (congrArg (fun D ↦ D.deriv (eps C)) h)
  simp only [eulerDerivation_eps, snd_eps, CatDerivation.zero_deriv, zero_snd] at heps
  rcases Nontrivial.exists_pair_ne (α := 𝟙_ C ⟶ 𝟙_ C) with ⟨f, g, hfg⟩
  refine hfg ?_
  have hf : f = 0 := by rw [← Category.id_comp f, heps, SumCategory.zero_comp]
  have hg : g = 0 := by rw [← Category.id_comp g, heps, SumCategory.zero_comp]
  rw [hf, hg]

instance instNontrivialCatDerivation [Nontrivial (𝟙_ C ⟶ 𝟙_ C)] :
    Nontrivial (CatDerivation (DualCategory C)) :=
  ⟨⟨eulerDerivation C, 0, eulerDerivation_ne_zero C⟩⟩

end EulerDerivation

end DualCategory

end CatDerivationSection

end CategoryTheory
