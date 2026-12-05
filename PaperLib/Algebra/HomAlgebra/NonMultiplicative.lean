module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Tactic.Ring

open scoped NonUnitalAlgEquiv

/-!
# Non-Multiplicative Hom-Algebras

This module develops reusable infrastructure for general (not necessarily multiplicative)
*Hom-algebras* `(A, μ, τ)` over a commutative ring `R` in the sense of Makhlouf and Silvestrov,
where `A` is a non-unital, non-associative `R`-algebra equipped with an arbitrary `R`-linear
twisting map `τ : A →ₗ[R] A` that is not assumed to preserve multiplication.

Within `NonMultHomAlgebra R`, multiplicativity (`IsMultiplicative`), Hom-associativity
(`IsHomAssociative`), and ordinary associativity (`IsAssociative`) are independent properties on
the same carrier, all three reduce to basis identities on any `b : Module.Basis ι R H`, and Yau's
twisting construction produces multiplicative Hom-associative algebras from associative algebras
equipped with algebra endomorphisms.

## Main declarations

- `NonMultHomAlgebra`, `NonMultHomAlgebra.of`, `NonMultHomAlgebra.ofBilinear`,
  `NonMultHomAlgebra.ofBilinear_mul`, `NonMultHomAlgebra.ofBilinear_twist`: bundled
  non-multiplicative Hom-algebras over a commutative ring `R` and constructors from existing
  algebras or bilinear maps.
- `NonMultHomAlgebra.IsMultiplicative`, `NonMultHomAlgebra.IsHomAssociative`,
  `NonMultHomAlgebra.IsAssociative` (with `_def` and `@[simp, grind =]` `_iff` APIs),
  `NonMultHomAlgebra.IsAssociative.isHomAssociative_id`,
  `NonMultHomAlgebra.IsHomAssociative.isAssociative_of_twist_eq_id`,
  `NonMultHomAlgebra.isHomAssociative_iff_isAssociative_of_twist_eq_id`,
  `NonMultHomAlgebra.isMultiplicative_of_twist_eq_id`: global Hom-algebra laws and identity-twist
  relations.
- `NonMultHomAlgebra.isMultiplicative_iff_basis`, `NonMultHomAlgebra.isHomAssociative_iff_basis`,
  `NonMultHomAlgebra.isAssociative_iff_basis`: basis characterizations reducing global laws on any
  `b : Module.Basis ι R H` to the basis vectors `b i`.
- `NonMultHomAlgebra.yauTwist`, `NonMultHomAlgebra.yauTwist_isMultiplicative`,
  `NonMultHomAlgebra.yauTwist_isHomAssociative`: Yau's twisting construction turning an associative
  `R`-algebra with an algebra endomorphism into a multiplicative Hom-associative algebra.
- `NonMultHomAlgHom`, `NonMultHomAlgEquiv`,
  `NonMultHomAlgebra.IsMultiplicative.toNonMultHomAlgHom`: bundled Hom-algebra homomorphisms and
  equivalences, together with full `FunLike` / `EquivLike` / `NonUnitalAlgEquiv` APIs and
  invariance of `IsMultiplicative`, `IsHomAssociative`, and `IsAssociative` under
  `NonMultHomAlgEquiv`.
- `NonMultHomAlgebra.nonAssocHomAssocWitness`, `NonMultHomAlgebra.assocNonHomAssocWitness`,
  `NonMultHomAlgebra.nonMultHomAssocWitness`,
  `NonMultHomAlgebra.global_predicates_independent`: concrete 2-dimensional rational witnesses
  showing pairwise independence of `IsMultiplicative`, `IsHomAssociative`, and `IsAssociative`.
-/

@[expose] public section

universe u v w w'

/-! ### 1. Bundled non-multiplicative Hom-algebras and constructors -/

/-- A (not necessarily multiplicative) *Hom-algebra* `(A, μ, τ)` over a commutative ring `R`
consists of a non-unital non-associative `R`-algebra `carrier` equipped with an `R`-linear twisting
map `twist : carrier →ₗ[R] carrier`. -/
structure NonMultHomAlgebra (R : Type u) [CommRing R] : Type (max u (v + 1)) where
  /-- The underlying carrier type of the Hom-algebra. -/
  carrier : Type v
  /-- The non-unital non-associative ring structure on the carrier. -/
  [nonUnitalNonAssocRing : NonUnitalNonAssocRing carrier]
  /-- The `R`-module structure on the carrier. -/
  [module : Module R carrier]
  /-- Left scalar associativity `r • (a * b) = (r • a) * b`. -/
  [isScalarTower : IsScalarTower R carrier carrier]
  /-- Right scalar commutativity `r • (a * b) = a * (r • b)`. -/
  [smulCommClass : SMulCommClass R carrier carrier]
  /-- The `R`-linear twisting map `τ : carrier →ₗ[R] carrier`. -/
  twist : carrier →ₗ[R] carrier

attribute [instance] NonMultHomAlgebra.nonUnitalNonAssocRing NonMultHomAlgebra.module
  NonMultHomAlgebra.isScalarTower NonMultHomAlgebra.smulCommClass

namespace NonMultHomAlgebra

section Constructors

variable {R : Type u} [CommRing R]

/-- Coercion from a `NonMultHomAlgebra R` to its underlying carrier type. -/
instance : CoeSort (NonMultHomAlgebra.{u, v} R) (Type v) := ⟨NonMultHomAlgebra.carrier⟩

attribute [coe] NonMultHomAlgebra.carrier

variable (R) in
/-- Bundle a non-unital non-associative `R`-algebra `A` together with an `R`-linear twisting map
`τ : A →ₗ[R] A` into a `NonMultHomAlgebra R`. -/
abbrev of (A : Type v) [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (τ : A →ₗ[R] A) : NonMultHomAlgebra.{u, v} R where
  carrier := A
  twist := τ

/-- Coercing `NonMultHomAlgebra.of R A τ` to a type recovers `A`. -/
theorem coe_of (A : Type v) [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (τ : A →ₗ[R] A) :
    (of R A τ : Type v) = A := rfl

/-- The twisting map of `NonMultHomAlgebra.of R A τ` is `τ`. -/
theorem of_twist (A : Type v) [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (τ : A →ₗ[R] A) :
    (of R A τ).twist = τ := rfl

/-- Non-unital non-associative ring structure induced on an `R`-module `A` by an `R`-bilinear
multiplication `μ : A →ₗ[R] A →ₗ[R] A`. -/
@[instance_reducible]
def nonUnitalNonAssocRingOfBilinear (A : Type v) [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) : NonUnitalNonAssocRing A where
  mul a b := μ a b
  left_distrib a b c := (μ a).map_add b c
  right_distrib a b c := by
    change μ (a + b) c = μ a c + μ b c
    rw [map_add, LinearMap.add_apply]
  zero_mul a := by
    change μ 0 a = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero a := (μ a).map_zero

variable (R) in
/-- Construct a `NonMultHomAlgebra R` on an `R`-module `A` from an `R`-bilinear multiplication
`μ : A →ₗ[R] A →ₗ[R] A` and an `R`-linear twisting map `τ : A →ₗ[R] A`. -/
def ofBilinear (A : Type v) [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (τ : A →ₗ[R] A) : NonMultHomAlgebra.{u, v} R :=
  let _ := nonUnitalNonAssocRingOfBilinear A μ
  { carrier := A
    nonUnitalNonAssocRing := nonUnitalNonAssocRingOfBilinear A μ
    module := inferInstance
    isScalarTower := ⟨fun r a b ↦ by
      change (μ (r • a)) b = r • (μ a) b
      rw [map_smul, LinearMap.smul_apply]⟩
    smulCommClass := ⟨fun r a b ↦ by
      change r • (μ a) b = (μ a) (r • b)
      rw [map_smul]⟩
    twist := τ }

/-- Coercing `NonMultHomAlgebra.ofBilinear R A μ τ` to a type recovers `A`. -/
theorem coe_ofBilinear (A : Type v) [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (τ : A →ₗ[R] A) :
    (ofBilinear R A μ τ : Type v) = A := rfl

/-- Multiplication in `NonMultHomAlgebra.ofBilinear R A μ τ` is given by `μ`. -/
@[simp, grind =]
theorem ofBilinear_mul (A : Type v) [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (τ : A →ₗ[R] A) (a b : ofBilinear R A μ τ) :
    a * b = μ a b := rfl

/-- The twisting map of `NonMultHomAlgebra.ofBilinear R A μ τ` evaluates via `τ`. -/
@[simp, grind =]
theorem ofBilinear_twist (A : Type v) [AddCommGroup A] [Module R A]
    (μ : A →ₗ[R] A →ₗ[R] A) (τ : A →ₗ[R] A) (a : ofBilinear R A μ τ) :
    (ofBilinear R A μ τ).twist a = τ a := rfl

end Constructors

/-! ### 2. Global Hom-algebra predicates and identity-twist relations -/

section Predicates

variable {R : Type u} [CommRing R]

/-- A Hom-algebra `H` is *multiplicative* if `H.twist (a * b) = H.twist a * H.twist b` for all
`a, b : H`. -/
def IsMultiplicative (H : NonMultHomAlgebra.{u, v} R) : Prop :=
  ∀ a b : H, H.twist (a * b) = H.twist a * H.twist b

/-- Definitional unfolding of `NonMultHomAlgebra.IsMultiplicative`. -/
theorem isMultiplicative_def (H : NonMultHomAlgebra.{u, v} R) :
    H.IsMultiplicative = (∀ a b : H, H.twist (a * b) = H.twist a * H.twist b) := rfl

@[simp, grind =]
theorem isMultiplicative_iff (H : NonMultHomAlgebra.{u, v} R) :
    H.IsMultiplicative ↔ ∀ a b : H, H.twist (a * b) = H.twist a * H.twist b := Iff.rfl

/-- A Hom-algebra `H` is *Hom-associative* if `H.twist a * (b * c) = (a * b) * H.twist c` for all
`a, b, c : H`. -/
def IsHomAssociative (H : NonMultHomAlgebra.{u, v} R) : Prop :=
  ∀ a b c : H, H.twist a * (b * c) = (a * b) * H.twist c

/-- Definitional unfolding of `NonMultHomAlgebra.IsHomAssociative`. -/
theorem isHomAssociative_def (H : NonMultHomAlgebra.{u, v} R) :
    H.IsHomAssociative = (∀ a b c : H, H.twist a * (b * c) = (a * b) * H.twist c) := rfl

@[simp, grind =]
theorem isHomAssociative_iff (H : NonMultHomAlgebra.{u, v} R) :
    H.IsHomAssociative ↔ ∀ a b c : H, H.twist a * (b * c) = (a * b) * H.twist c := Iff.rfl

/-- A Hom-algebra `H` is *associative* if its underlying algebra with identity twist is
Hom-associative, i.e. `a * (b * c) = (a * b) * c` for all `a, b, c : H`. -/
def IsAssociative (H : NonMultHomAlgebra.{u, v} R) : Prop :=
  (NonMultHomAlgebra.of R H LinearMap.id).IsHomAssociative

/-- Definitional unfolding of `NonMultHomAlgebra.IsAssociative`. -/
theorem isAssociative_def (H : NonMultHomAlgebra.{u, v} R) :
    H.IsAssociative = (NonMultHomAlgebra.of R H LinearMap.id).IsHomAssociative := rfl

@[simp, grind =]
theorem isAssociative_iff (H : NonMultHomAlgebra.{u, v} R) :
    H.IsAssociative ↔ ∀ a b c : H, a * (b * c) = (a * b) * c := Iff.rfl

/-- An associative Hom-algebra whose twisting map is the identity is Hom-associative. -/
theorem IsAssociative.isHomAssociative_id {H : NonMultHomAlgebra.{u, v} R}
    (h : H.IsAssociative) (htwist : H.twist = LinearMap.id) : H.IsHomAssociative :=
  fun a b c ↦ by simp only [htwist, LinearMap.id_apply]; exact h a b c

/-- A Hom-associative Hom-algebra whose twisting map is the identity is associative. -/
theorem IsHomAssociative.isAssociative_of_twist_eq_id {H : NonMultHomAlgebra.{u, v} R}
    (h : H.IsHomAssociative) (htwist : H.twist = LinearMap.id) : H.IsAssociative :=
  fun a b c ↦ by simpa only [htwist, LinearMap.id_apply] using h a b c

/-- When `H.twist = LinearMap.id`, `H` is Hom-associative if and only if it is associative. -/
theorem isHomAssociative_iff_isAssociative_of_twist_eq_id {H : NonMultHomAlgebra.{u, v} R}
    (htwist : H.twist = LinearMap.id) : H.IsHomAssociative ↔ H.IsAssociative :=
  ⟨fun h ↦ h.isAssociative_of_twist_eq_id htwist, fun h ↦ h.isHomAssociative_id htwist⟩

/-- Every Hom-algebra with `H.twist = LinearMap.id` is multiplicative. -/
theorem isMultiplicative_of_twist_eq_id {H : NonMultHomAlgebra.{u, v} R}
    (htwist : H.twist = LinearMap.id) : H.IsMultiplicative :=
  fun a b ↦ by simp only [htwist, LinearMap.id_apply]

end Predicates

/-! ### 3. Basis characterizations -/

section Basis

variable {R : Type u} [CommRing R] {H : NonMultHomAlgebra.{u, v} R}

/-- A Hom-algebra `H` is multiplicative if and only if `H.twist` preserves products of all pairs
of basis vectors for a given `R`-basis `b`. -/
theorem isMultiplicative_iff_basis {ι : Type*} (b : Module.Basis ι R H) :
    H.IsMultiplicative ↔ ∀ i j : ι, H.twist (b i * b j) = H.twist (b i) * H.twist (b j) := by
  refine ⟨fun h i j ↦ h (b i) (b j), fun h x y ↦ ?_⟩
  let lhs : H →ₗ[R] H →ₗ[R] H := (LinearMap.mul R H).compr₂ H.twist
  let rhs : H →ₗ[R] H →ₗ[R] H := ((LinearMap.mul R H).compl₂ H.twist).comp H.twist
  have hEq : lhs = rhs := by
    apply b.ext; intro i
    apply b.ext; intro j
    exact h i j
  exact LinearMap.congr_fun₂ hEq x y

/-- A Hom-algebra `H` is Hom-associative if and only if the Hom-associator vanishes on all triples
of basis vectors for a given `R`-basis `b`. -/
theorem isHomAssociative_iff_basis {ι : Type*} (b : Module.Basis ι R H) :
    H.IsHomAssociative ↔
      ∀ i j k : ι, H.twist (b i) * (b j * b k) = (b i * b j) * H.twist (b k) := by
  refine ⟨fun h i j k ↦ h (b i) (b j) (b k), fun h a y z ↦ ?_⟩
  have h1 : ∀ (a : H) (j k : ι), H.twist a * (b j * b k) = (a * b j) * H.twist (b k) := by
    intro a j k
    let f : H →ₗ[R] H := (LinearMap.mulRight R (b j * b k)).comp H.twist
    let g : H →ₗ[R] H := (LinearMap.mulRight R (H.twist (b k))).comp (LinearMap.mulRight R (b j))
    have hfg : f = g := by apply b.ext; intro i; exact h i j k
    exact LinearMap.congr_fun hfg a
  have h2 : ∀ (a y : H) (k : ι), H.twist a * (y * b k) = (a * y) * H.twist (b k) := by
    intro a y k
    let f : H →ₗ[R] H := (LinearMap.mulLeft R (H.twist a)).comp (LinearMap.mulRight R (b k))
    let g : H →ₗ[R] H := (LinearMap.mulRight R (H.twist (b k))).comp (LinearMap.mulLeft R a)
    have hfg : f = g := by apply b.ext; intro j; exact h1 a j k
    exact LinearMap.congr_fun hfg y
  let f : H →ₗ[R] H := (LinearMap.mulLeft R (H.twist a)).comp (LinearMap.mulLeft R y)
  let g : H →ₗ[R] H := (LinearMap.mulLeft R (a * y)).comp H.twist
  have hfg : f = g := by apply b.ext; intro k; exact h2 a y k
  exact LinearMap.congr_fun hfg z

/-- A Hom-algebra `H` is associative if and only if multiplication is associative on all triples
of basis vectors for a given `R`-basis `b`. -/
theorem isAssociative_iff_basis {ι : Type*} (b : Module.Basis ι R H) :
    H.IsAssociative ↔ ∀ i j k : ι, b i * (b j * b k) = (b i * b j) * b k :=
  isHomAssociative_iff_basis (H := NonMultHomAlgebra.of R H LinearMap.id) b

end Basis

/-! ### 4. Yau's twisting construction -/

section YauTwist

variable (R : Type u) [CommRing R] (A : Type v) [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The twisted bilinear multiplication `(a, b) ↦ τ (a * b)` attached to a non-unital algebra
endomorphism `τ : A →ₙₐ[R] A`. -/
def yauTwistMul (τ : A →ₙₐ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compr₂ (τ : A →ₗ[R] A)

@[simp, grind =]
theorem yauTwistMul_apply (τ : A →ₙₐ[R] A) (a b : A) :
    yauTwistMul R A τ a b = τ (a * b) := rfl

/-- *Yau's twisting construction*: given an associative non-unital `R`-algebra `A` and an
endomorphism `τ : A →ₙₐ[R] A`, the twisted product `a *' b = τ (a * b)` together with `τ` forms a
`NonMultHomAlgebra R`. -/
def yauTwist (τ : A →ₙₐ[R] A) : NonMultHomAlgebra.{u, v} R :=
  ofBilinear R A (yauTwistMul R A τ) (τ : A →ₗ[R] A)

@[simp, grind =]
theorem yauTwist_mul (τ : A →ₙₐ[R] A) (a b : yauTwist R A τ) :
    a * b = yauTwistMul R A τ a b := rfl

@[simp, grind =]
theorem yauTwist_twist (τ : A →ₙₐ[R] A) (a : yauTwist R A τ) :
    (yauTwist R A τ).twist a = τ a := rfl

/-- Any Yau twist `yauTwist R A τ` of an associative algebra by an endomorphism `τ` is
multiplicative. -/
theorem yauTwist_isMultiplicative (τ : A →ₙₐ[R] A) : (yauTwist R A τ).IsMultiplicative := by
  intro a b
  let x : A := a
  let y : A := b
  change τ (τ (x * y)) = τ (τ x * τ y)
  exact congrArg τ (map_mul τ x y)

/-- Any Yau twist `yauTwist R A τ` of an associative algebra by an endomorphism `τ` is
Hom-associative. -/
theorem yauTwist_isHomAssociative (τ : A →ₙₐ[R] A) : (yauTwist R A τ).IsHomAssociative := by
  intro a b c
  let x : A := a
  let y : A := b
  let z : A := c
  change τ (τ x * τ (y * z)) = τ (τ (x * y) * τ z)
  rw [← map_mul τ x (y * z), ← map_mul τ (x * y) z, mul_assoc]

end YauTwist

end NonMultHomAlgebra

/-! ### 5. Hom-algebra homomorphisms and equivalences -/

/-- A *homomorphism of non-multiplicative Hom-algebras* `f : H₁ → H₂` over `R` is a non-unital
`R`-algebra homomorphism commuting with the twisting maps: `f (H₁.twist x) = H₂.twist (f x)`. -/
structure NonMultHomAlgHom {R : Type u} [CommRing R] (H₁ : NonMultHomAlgebra.{u, v} R)
    (H₂ : NonMultHomAlgebra.{u, w} R) extends H₁ →ₙₐ[R] H₂ where
  /-- A Hom-algebra homomorphism intertwines the twisting maps. -/
  map_twist' : ∀ x : H₁, toNonUnitalAlgHom (H₁.twist x) = H₂.twist (toNonUnitalAlgHom x)

namespace NonMultHomAlgHom

section

variable {R : Type u} [CommRing R]
variable {H₁ : NonMultHomAlgebra.{u, v} R} {H₂ : NonMultHomAlgebra.{u, w} R}
variable {H₃ : NonMultHomAlgebra.{u, w'} R}

/-- `FunLike` instance viewing a `NonMultHomAlgHom` as a function `H₁ → H₂`. -/
instance : FunLike (NonMultHomAlgHom H₁ H₂) H₁ H₂ where
  coe f := f.toNonUnitalAlgHom
  coe_injective f g h := by
    rcases f with ⟨f', hf⟩
    rcases g with ⟨g', hg⟩
    congr
    exact DFunLike.coe_injective h

/-- `NonUnitalAlgHomClass` instance for Hom-algebra homomorphisms. -/
instance : NonUnitalAlgHomClass (NonMultHomAlgHom H₁ H₂) R H₁ H₂ where
  map_add f := f.toNonUnitalAlgHom.map_add
  map_zero f := f.toNonUnitalAlgHom.map_zero
  map_mul f := f.toNonUnitalAlgHom.map_mul
  map_smulₛₗ f := f.toNonUnitalAlgHom.map_smul

@[simp, grind =]
theorem coe_toNonUnitalAlgHom (f : NonMultHomAlgHom H₁ H₂) : ⇑f.toNonUnitalAlgHom = f := rfl

@[simp]
theorem coe_mk (f : H₁ →ₙₐ[R] H₂) (h) : ⇑(⟨f, h⟩ : NonMultHomAlgHom H₁ H₂) = f := rfl

/-- Underlying `NonUnitalAlgHom` coercion is injective on `NonMultHomAlgHom`. -/
theorem toNonUnitalAlgHom_injective :
    Function.Injective (NonMultHomAlgHom.toNonUnitalAlgHom (H₁ := H₁) (H₂ := H₂)) := by
  intro f g h
  cases f; cases g; cases h; rfl

/-- Two Hom-algebra homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : NonMultHomAlgHom H₁ H₂} (h : ∀ x : H₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- A Hom-algebra homomorphism commutes with the twisting maps. -/
@[simp, grind =]
theorem map_twist (f : NonMultHomAlgHom H₁ H₂) (x : H₁) :
    f (H₁.twist x) = H₂.twist (f x) := f.map_twist' x

/-- Reinterpret a Hom-algebra homomorphism as an `R`-linear map. -/
def toLinearMap (f : NonMultHomAlgHom H₁ H₂) : H₁ →ₗ[R] H₂ where
  toFun := f
  map_add' := map_add f
  map_smul' := map_smul f

@[simp, grind =]
theorem coe_toLinearMap (f : NonMultHomAlgHom H₁ H₂) : ⇑f.toLinearMap = f := rfl

/-- The twisting-map intertwining condition as an equality of `R`-linear maps. -/
theorem comp_twist (f : NonMultHomAlgHom H₁ H₂) :
    f.toLinearMap.comp H₁.twist = H₂.twist.comp f.toLinearMap := by
  ext x
  change f (H₁.twist x) = H₂.twist (f x)
  exact f.map_twist x

/-- The identity Hom-algebra homomorphism on `H`. -/
def id (H : NonMultHomAlgebra.{u, v} R) : NonMultHomAlgHom H H where
  toNonUnitalAlgHom := NonUnitalAlgHom.id R H
  map_twist' _ := rfl

/-- `NonMultHomAlgHom H H` is inhabited by `NonMultHomAlgHom.id H`. -/
instance : Inhabited (NonMultHomAlgHom H₁ H₁) := ⟨NonMultHomAlgHom.id H₁⟩

@[simp, grind =]
theorem id_apply (H : NonMultHomAlgebra.{u, v} R) (x : H) : NonMultHomAlgHom.id H x = x := rfl

@[simp]
theorem toNonUnitalAlgHom_id (H : NonMultHomAlgebra.{u, v} R) :
    (NonMultHomAlgHom.id H).toNonUnitalAlgHom = NonUnitalAlgHom.id R H := rfl

/-- The zero Hom-algebra homomorphism `H₁ → H₂`. -/
instance : Zero (NonMultHomAlgHom H₁ H₂) where
  zero :=
    { toNonUnitalAlgHom := 0
      map_twist' := fun _ ↦ (map_zero H₂.twist).symm }

@[simp, grind =]
theorem zero_apply (x : H₁) : (0 : NonMultHomAlgHom H₁ H₂) x = 0 := rfl

@[simp]
theorem toNonUnitalAlgHom_zero : (0 : NonMultHomAlgHom H₁ H₂).toNonUnitalAlgHom = 0 := rfl

/-- Composition of Hom-algebra homomorphisms. -/
def comp (g : NonMultHomAlgHom H₂ H₃) (f : NonMultHomAlgHom H₁ H₂) : NonMultHomAlgHom H₁ H₃ where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_twist' x := by
    change g (f (H₁.twist x)) = H₃.twist (g (f x))
    rw [f.map_twist, g.map_twist]

@[simp, grind =]
theorem comp_apply (g : NonMultHomAlgHom H₂ H₃) (f : NonMultHomAlgHom H₁ H₂) (x : H₁) :
    (g.comp f) x = g (f x) := rfl

@[simp]
theorem toNonUnitalAlgHom_comp (g : NonMultHomAlgHom H₂ H₃) (f : NonMultHomAlgHom H₁ H₂) :
    (g.comp f).toNonUnitalAlgHom = g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom := rfl

@[simp]
theorem comp_id (f : NonMultHomAlgHom H₁ H₂) : f.comp (NonMultHomAlgHom.id H₁) = f := by ext; rfl

@[simp]
theorem id_comp (f : NonMultHomAlgHom H₁ H₂) : (NonMultHomAlgHom.id H₂).comp f = f := by ext; rfl

/-- Composition of Hom-algebra homomorphisms is associative. -/
theorem comp_assoc {H₄ : NonMultHomAlgebra.{u, v} R} (h : NonMultHomAlgHom H₃ H₄)
    (g : NonMultHomAlgHom H₂ H₃) (f : NonMultHomAlgHom H₁ H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

@[simp]
theorem comp_zero (g : NonMultHomAlgHom H₂ H₃) : g.comp (0 : NonMultHomAlgHom H₁ H₂) = 0 := by
  ext; simp

@[simp]
theorem zero_comp (f : NonMultHomAlgHom H₁ H₂) : (0 : NonMultHomAlgHom H₂ H₃).comp f = 0 := by
  ext; simp

end

end NonMultHomAlgHom

namespace NonMultHomAlgebra

/-- For a multiplicative Hom-algebra `H`, the twisting map `H.twist` is itself a Hom-algebra
endomorphism `NonMultHomAlgHom H H`. -/
def IsMultiplicative.toNonMultHomAlgHom {R : Type u} [CommRing R] {H : NonMultHomAlgebra.{u, v} R}
    (h : H.IsMultiplicative) : NonMultHomAlgHom H H where
  toNonUnitalAlgHom :=
    { toFun := H.twist
      map_zero' := map_zero H.twist
      map_add' := map_add H.twist
      map_smul' := map_smul H.twist
      map_mul' := fun x y ↦ h x y }
  map_twist' _ := rfl

@[simp, grind =]
theorem IsMultiplicative.toNonMultHomAlgHom_apply {R : Type u} [CommRing R]
    {H : NonMultHomAlgebra.{u, v} R} (h : H.IsMultiplicative) (x : H) :
    h.toNonMultHomAlgHom x = H.twist x := rfl

end NonMultHomAlgebra

/-- An *equivalence of non-multiplicative Hom-algebras* `e : H₁ ≃ H₂` over `R` is a non-unital
`R`-algebra equivalence commuting with the twisting maps: `e (H₁.twist x) = H₂.twist (e x)`. -/
structure NonMultHomAlgEquiv {R : Type u} [CommRing R] (H₁ : NonMultHomAlgebra.{u, v} R)
    (H₂ : NonMultHomAlgebra.{u, w} R) extends H₁ ≃ₙₐ[R] H₂ where
  /-- A Hom-algebra equivalence intertwines the twisting maps. -/
  map_twist' : ∀ x : H₁, toNonUnitalAlgEquiv (H₁.twist x) = H₂.twist (toNonUnitalAlgEquiv x)

namespace NonMultHomAlgEquiv

section Basic

variable {R : Type u} [CommRing R]
variable {H₁ : NonMultHomAlgebra.{u, v} R} {H₂ : NonMultHomAlgebra.{u, w} R}
variable {H₃ : NonMultHomAlgebra.{u, w'} R}

/-- `EquivLike` instance for Hom-algebra equivalences. -/
@[macro_inline]
instance : EquivLike (NonMultHomAlgEquiv H₁ H₂) H₁ H₂ where
  coe e := e.toNonUnitalAlgEquiv
  inv e := e.toNonUnitalAlgEquiv.symm
  left_inv e := e.toNonUnitalAlgEquiv.left_inv
  right_inv e := e.toNonUnitalAlgEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    rcases e₁ with ⟨e₁', _⟩
    rcases e₂ with ⟨e₂', _⟩
    congr
    exact DFunLike.coe_injective h₁

/-- `NonUnitalAlgEquivClass` instance for Hom-algebra equivalences. -/
instance : NonUnitalAlgEquivClass (NonMultHomAlgEquiv H₁ H₂) R H₁ H₂ where
  map_mul e := map_mul e.toNonUnitalAlgEquiv
  map_add e := map_add e.toNonUnitalAlgEquiv
  map_smulₛₗ e := map_smul e.toNonUnitalAlgEquiv

/-- Direct `FunLike` instance on `NonMultHomAlgEquiv H₁ H₂`. -/
@[macro_inline]
instance : FunLike (NonMultHomAlgEquiv H₁ H₂) H₁ H₂ where
  coe e := e.toNonUnitalAlgEquiv
  coe_injective := DFunLike.coe_injective

@[simp, grind =]
theorem coe_toNonUnitalAlgEquiv (e : NonMultHomAlgEquiv H₁ H₂) :
    ⇑e.toNonUnitalAlgEquiv = e := rfl

@[simp]
theorem coe_mk (e : H₁ ≃ₙₐ[R] H₂) (h) : ⇑(⟨e, h⟩ : NonMultHomAlgEquiv H₁ H₂) = e := rfl

/-- Underlying `NonUnitalAlgEquiv` coercion is injective on `NonMultHomAlgEquiv`. -/
theorem toNonUnitalAlgEquiv_injective :
    Function.Injective (NonMultHomAlgEquiv.toNonUnitalAlgEquiv (H₁ := H₁) (H₂ := H₂)) := by
  intro e₁ e₂ h
  cases e₁; cases e₂; cases h; rfl

/-- Two Hom-algebra equivalences are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : NonMultHomAlgEquiv H₁ H₂} (h : ∀ x : H₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A Hom-algebra equivalence commutes with the twisting maps. -/
@[simp, grind =]
theorem map_twist (e : NonMultHomAlgEquiv H₁ H₂) (x : H₁) :
    e (H₁.twist x) = H₂.twist (e x) := e.map_twist' x

/-- View a Hom-algebra equivalence as a `NonMultHomAlgHom`. -/
def toNonMultHomAlgHom (e : NonMultHomAlgEquiv H₁ H₂) : NonMultHomAlgHom H₁ H₂ where
  toNonUnitalAlgHom := e.toNonUnitalAlgEquiv.toNonUnitalAlgHom
  map_twist' := e.map_twist'

@[simp, grind =]
theorem toNonMultHomAlgHom_apply (e : NonMultHomAlgEquiv H₁ H₂) (x : H₁) :
    e.toNonMultHomAlgHom x = e x := rfl

/-- The identity Hom-algebra equivalence on `H`. -/
@[refl]
def refl (H : NonMultHomAlgebra.{u, v} R) : NonMultHomAlgEquiv H H where
  toNonUnitalAlgEquiv := NonUnitalAlgEquiv.refl R H
  map_twist' _ := rfl

/-- `NonMultHomAlgEquiv H H` is inhabited by `NonMultHomAlgEquiv.refl H`. -/
instance : Inhabited (NonMultHomAlgEquiv H₁ H₁) := ⟨NonMultHomAlgEquiv.refl H₁⟩

@[simp]
theorem coe_refl (H : NonMultHomAlgebra.{u, v} R) : ⇑(NonMultHomAlgEquiv.refl H) = id := rfl

@[grind =]
theorem refl_apply (H : NonMultHomAlgebra.{u, v} R) (x : H) :
    NonMultHomAlgEquiv.refl H x = x := rfl

/-- The inverse of a Hom-algebra equivalence. -/
@[symm]
def symm (e : NonMultHomAlgEquiv H₁ H₂) : NonMultHomAlgEquiv H₂ H₁ where
  toNonUnitalAlgEquiv := e.toNonUnitalAlgEquiv.symm
  map_twist' y := by
    let inv := e.toNonUnitalAlgEquiv.symm
    have hx : e.toNonUnitalAlgEquiv (H₁.twist (inv y)) = H₂.twist y := by
      have hm := e.map_twist' (inv y)
      rw [hm, NonUnitalAlgEquiv.apply_symm_apply]
    have hinv := congrArg inv hx
    rw [NonUnitalAlgEquiv.symm_apply_apply] at hinv
    exact hinv.symm

@[simp]
theorem invFun_eq_symm (e : NonMultHomAlgEquiv H₁ H₂) : EquivLike.inv e = e.symm := rfl

@[simp, grind =]
theorem symm_symm (e : NonMultHomAlgEquiv H₁ H₂) : e.symm.symm = e := rfl

@[simp, grind =]
theorem toNonUnitalAlgEquiv_symm (e : NonMultHomAlgEquiv H₁ H₂) :
    e.symm.toNonUnitalAlgEquiv = e.toNonUnitalAlgEquiv.symm := rfl

@[simp, grind =]
theorem refl_symm (H : NonMultHomAlgebra.{u, v} R) :
    (NonMultHomAlgEquiv.refl H).symm = NonMultHomAlgEquiv.refl H := rfl

@[simp, grind =]
theorem apply_symm_apply (e : NonMultHomAlgEquiv H₁ H₂) (y : H₂) : e (e.symm y) = y :=
  e.toNonUnitalAlgEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_apply_apply (e : NonMultHomAlgEquiv H₁ H₂) (x : H₁) : e.symm (e x) = x :=
  e.toNonUnitalAlgEquiv.symm_apply_apply x

/-- The inverse of a Hom-algebra equivalence commutes with the twisting maps. -/
@[grind =]
theorem map_twist_symm (e : NonMultHomAlgEquiv H₁ H₂) (y : H₂) :
    e.symm (H₂.twist y) = H₁.twist (e.symm y) :=
  e.symm.map_twist y

/-- Composition of Hom-algebra equivalences. -/
@[trans]
def trans (e₁ : NonMultHomAlgEquiv H₁ H₂) (e₂ : NonMultHomAlgEquiv H₂ H₃) :
    NonMultHomAlgEquiv H₁ H₃ where
  toNonUnitalAlgEquiv := e₁.toNonUnitalAlgEquiv.trans e₂.toNonUnitalAlgEquiv
  map_twist' x := by
    change e₂ (e₁ (H₁.twist x)) = H₃.twist (e₂ (e₁ x))
    rw [e₁.map_twist, e₂.map_twist]

@[simp]
theorem coe_trans (e₁ : NonMultHomAlgEquiv H₁ H₂) (e₂ : NonMultHomAlgEquiv H₂ H₃) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[grind =]
theorem trans_apply (e₁ : NonMultHomAlgEquiv H₁ H₂) (e₂ : NonMultHomAlgEquiv H₂ H₃) (x : H₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =]
theorem symm_trans_apply (e₁ : NonMultHomAlgEquiv H₁ H₂) (e₂ : NonMultHomAlgEquiv H₂ H₃)
    (z : H₃) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

@[simp]
theorem refl_trans (e : NonMultHomAlgEquiv H₁ H₂) :
    (NonMultHomAlgEquiv.refl H₁).trans e = e := by
  ext; rfl

@[simp]
theorem trans_refl (e : NonMultHomAlgEquiv H₁ H₂) :
    e.trans (NonMultHomAlgEquiv.refl H₂) = e := by
  ext; rfl

@[simp]
theorem symm_trans_self (e : NonMultHomAlgEquiv H₁ H₂) :
    e.symm.trans e = NonMultHomAlgEquiv.refl H₂ := by
  ext y; exact e.apply_symm_apply y

@[simp]
theorem self_trans_symm (e : NonMultHomAlgEquiv H₁ H₂) :
    e.trans e.symm = NonMultHomAlgEquiv.refl H₁ := by
  ext x; exact e.symm_apply_apply x

/-- Promote a bijective `NonMultHomAlgHom` to a `NonMultHomAlgEquiv`. -/
noncomputable def ofBijective (f : NonMultHomAlgHom H₁ H₂) (hf : Function.Bijective f) :
    NonMultHomAlgEquiv H₁ H₂ :=
  let eqv := Equiv.ofBijective f hf
  { toFun := f
    invFun := eqv.symm
    left_inv := eqv.left_inv
    right_inv := eqv.right_inv
    map_add' := map_add f
    map_mul' := map_mul f
    map_smul' := map_smul f
    map_twist' := f.map_twist' }

@[simp, grind =]
theorem coe_ofBijective (f : NonMultHomAlgHom H₁ H₂) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

end Basic

section Invariance

variable {R : Type u} [CommRing R]
variable {H₁ : NonMultHomAlgebra.{u, v} R} {H₂ : NonMultHomAlgebra.{u, w} R}

private theorem isMultiplicative_of_equiv (e : NonMultHomAlgEquiv H₁ H₂)
    (h : H₁.IsMultiplicative) : H₂.IsMultiplicative := by
  intro y₁ y₂
  have hx := congrArg e (h (e.symm y₁) (e.symm y₂))
  rw [e.map_twist, map_mul e, map_mul e, e.map_twist, e.map_twist,
    e.apply_symm_apply, e.apply_symm_apply] at hx
  exact hx

/-- Multiplicativity is invariant under Hom-algebra equivalence. -/
theorem isMultiplicative_iff (e : NonMultHomAlgEquiv H₁ H₂) :
    H₁.IsMultiplicative ↔ H₂.IsMultiplicative :=
  ⟨isMultiplicative_of_equiv e, isMultiplicative_of_equiv e.symm⟩

private theorem isHomAssociative_of_equiv (e : NonMultHomAlgEquiv H₁ H₂)
    (h : H₁.IsHomAssociative) : H₂.IsHomAssociative := by
  intro y₁ y₂ y₃
  have hx := congrArg e (h (e.symm y₁) (e.symm y₂) (e.symm y₃))
  rw [map_mul e, map_mul e, map_mul e, map_mul e, e.map_twist, e.map_twist,
    e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hx
  exact hx

/-- Hom-associativity is invariant under Hom-algebra equivalence. -/
theorem isHomAssociative_iff (e : NonMultHomAlgEquiv H₁ H₂) :
    H₁.IsHomAssociative ↔ H₂.IsHomAssociative :=
  ⟨isHomAssociative_of_equiv e, isHomAssociative_of_equiv e.symm⟩

private theorem isAssociative_of_nonUnitalAlgEquiv (e : H₁ ≃ₙₐ[R] H₂)
    (h : H₁.IsAssociative) : H₂.IsAssociative := by
  rw [NonMultHomAlgebra.isAssociative_iff] at h ⊢
  intro y₁ y₂ y₃
  have hx := congrArg e (h (e.symm y₁) (e.symm y₂) (e.symm y₃))
  rw [map_mul e, map_mul e, map_mul e, map_mul e,
    e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hx
  exact hx

/-- Associativity is invariant under non-unital `R`-algebra equivalence. -/
theorem isAssociative_iff_of_nonUnitalAlgEquiv (e : H₁ ≃ₙₐ[R] H₂) :
    H₁.IsAssociative ↔ H₂.IsAssociative :=
  ⟨isAssociative_of_nonUnitalAlgEquiv e, isAssociative_of_nonUnitalAlgEquiv e.symm⟩

/-- Associativity is invariant under Hom-algebra equivalence. -/
theorem isAssociative_iff (e : NonMultHomAlgEquiv H₁ H₂) :
    H₁.IsAssociative ↔ H₂.IsAssociative :=
  isAssociative_iff_of_nonUnitalAlgEquiv e.toNonUnitalAlgEquiv

end Invariance

end NonMultHomAlgEquiv

/-! ### 6. Pairwise independence witnesses over `ℚ` -/

namespace NonMultHomAlgebra

section Witnesses

/-- Bilinear multiplication `(x₁, x₂) * (y₁, y₂) = (x₁ y₁, 2 x₁ y₂)` on `ℚ × ℚ`. -/
def nonAssocHomAssocMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ (x.1 * y.1, 2 * x.1 * y.2))
    (fun x₁ x₂ y ↦ by ext <;> (dsimp; ring))
    (fun r x y ↦ by ext <;> (dsimp; ring))
    (fun x y₁ y₂ ↦ by ext <;> (dsimp; ring))
    (fun r x y ↦ by ext <;> (dsimp; ring))

/-- Linear twist `(x₁, x₂) ↦ (x₁, 2 x₂)` on `ℚ × ℚ`. -/
def nonAssocHomAssocTwist : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (x.1, 2 * x.2)
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> simp [mul_left_comm]

/-- A 2-dimensional multiplicative, Hom-associative, yet non-associative Hom-algebra over `ℚ`,
with multiplication `(x₁, x₂) * (y₁, y₂) = (x₁ y₁, 2 x₁ y₂)` and twist `(x₁, x₂) ↦ (x₁, 2 x₂)`. -/
def nonAssocHomAssocWitness : NonMultHomAlgebra.{0, 0} ℚ :=
  ofBilinear ℚ (ℚ × ℚ) nonAssocHomAssocMul nonAssocHomAssocTwist

/-- `nonAssocHomAssocWitness` is nontrivial. -/
instance instNontrivialNonAssocHomAssocWitness : Nontrivial nonAssocHomAssocWitness :=
  inferInstanceAs (Nontrivial (ℚ × ℚ))

private def haFst (a : nonAssocHomAssocWitness) : ℚ := (a : ℚ × ℚ).1

private def haSnd (a : nonAssocHomAssocWitness) : ℚ := (a : ℚ × ℚ).2

private theorem haExt {a b : nonAssocHomAssocWitness}
    (h1 : haFst a = haFst b) (h2 : haSnd a = haSnd b) : a = b :=
  Prod.ext h1 h2

private theorem haFst_mul (a b : nonAssocHomAssocWitness) :
    haFst (a * b) = haFst a * haFst b := rfl

private theorem haSnd_mul (a b : nonAssocHomAssocWitness) :
    haSnd (a * b) = 2 * haFst a * haSnd b := rfl

private theorem haFst_twist (a : nonAssocHomAssocWitness) :
    haFst (nonAssocHomAssocWitness.twist a) = haFst a := rfl

private theorem haSnd_twist (a : nonAssocHomAssocWitness) :
    haSnd (nonAssocHomAssocWitness.twist a) = 2 * haSnd a := rfl

private theorem haFst_zero : haFst 0 = 0 := rfl

/-- `nonAssocHomAssocWitness` is multiplicative. -/
theorem isMultiplicative_nonAssocHomAssocWitness :
    nonAssocHomAssocWitness.IsMultiplicative := by
  intro a b
  apply haExt
  · simp [haFst_twist, haFst_mul]
  · simp [haSnd_twist, haSnd_mul, haFst_twist]; ring

/-- `nonAssocHomAssocWitness` is Hom-associative. -/
theorem isHomAssociative_nonAssocHomAssocWitness :
    nonAssocHomAssocWitness.IsHomAssociative := by
  intro a b c
  apply haExt
  · simp [haFst_mul, haFst_twist]; ring
  · simp [haSnd_mul, haSnd_twist, haFst_mul, haFst_twist]; ring

/-- `nonAssocHomAssocWitness` is not associative. -/
theorem not_isAssociative_nonAssocHomAssocWitness :
    ¬ nonAssocHomAssocWitness.IsAssociative := by
  rw [isAssociative_iff]
  intro hassoc
  let e₁ : nonAssocHomAssocWitness := ((1 : ℚ), (0 : ℚ))
  let e₂ : nonAssocHomAssocWitness := ((0 : ℚ), (1 : ℚ))
  have hsnd := congrArg haSnd (hassoc e₁ e₁ e₂)
  simp only [haSnd_mul, haFst_mul] at hsnd
  dsimp only [e₁, e₂, haFst, haSnd] at hsnd
  norm_num at hsnd

/-- Non-vanishing triple twisted product in `nonAssocHomAssocWitness`. -/
theorem nonAssocHomAssocWitness_triple_ne_zero :
    let u : nonAssocHomAssocWitness := ((1 : ℚ), (1 : ℚ))
    nonAssocHomAssocWitness.twist u * (u * u) ≠ 0 := by
  intro u h0
  have hfst := congrArg haFst h0
  simp only [haFst_mul, haFst_twist, haFst_zero] at hfst
  dsimp only [u, haFst] at hfst
  norm_num at hfst

/-- Coordinate swap `(x₁, x₂) ↦ (x₂, x₁)` on `ℚ × ℚ`. -/
def swapLinear : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (x.2, x.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Componentwise associative multiplication `(x₁, x₂) * (y₁, y₂) = (x₁ y₁, x₂ y₂)` on `ℚ × ℚ`,
equipped with the coordinate-swap twist `(x₁, x₂) ↦ (x₂, x₁)`: associative and multiplicative,
yet not Hom-associative. -/
def assocNonHomAssocWitness : NonMultHomAlgebra.{0, 0} ℚ :=
  NonMultHomAlgebra.of ℚ (ℚ × ℚ) swapLinear

/-- `assocNonHomAssocWitness` is nontrivial. -/
instance instNontrivialAssocNonHomAssocWitness : Nontrivial assocNonHomAssocWitness :=
  inferInstanceAs (Nontrivial (ℚ × ℚ))

private def swFst (a : assocNonHomAssocWitness) : ℚ := (a : ℚ × ℚ).1

private def swSnd (a : assocNonHomAssocWitness) : ℚ := (a : ℚ × ℚ).2

private theorem swFst_mul (a b : assocNonHomAssocWitness) :
    swFst (a * b) = swFst a * swFst b := rfl

private theorem swFst_twist (a : assocNonHomAssocWitness) :
    swFst (assocNonHomAssocWitness.twist a) = swSnd a := rfl

/-- `assocNonHomAssocWitness` is associative. -/
theorem isAssociative_assocNonHomAssocWitness :
    assocNonHomAssocWitness.IsAssociative := by
  rw [isAssociative_iff]
  intro a b c
  dsimp only [assocNonHomAssocWitness] at a b c
  exact (mul_assoc a b c).symm

/-- `assocNonHomAssocWitness` is multiplicative. -/
theorem isMultiplicative_assocNonHomAssocWitness :
    assocNonHomAssocWitness.IsMultiplicative := by
  intro a b
  dsimp only [assocNonHomAssocWitness] at a b
  apply Prod.ext <;> rfl

/-- `assocNonHomAssocWitness` is not Hom-associative. -/
theorem not_isHomAssociative_assocNonHomAssocWitness :
    ¬ assocNonHomAssocWitness.IsHomAssociative := by
  intro hhom
  let e₁ : assocNonHomAssocWitness := ((1 : ℚ), (0 : ℚ))
  let u : assocNonHomAssocWitness := ((1 : ℚ), (1 : ℚ))
  let e₂ : assocNonHomAssocWitness := ((0 : ℚ), (1 : ℚ))
  have hfst := congrArg swFst (hhom e₁ u e₂)
  simp only [swFst_mul, swFst_twist] at hfst
  dsimp only [e₁, u, e₂, swFst, swSnd] at hfst
  norm_num at hfst

/-- A 2-dimensional Hom-associative and associative Hom-algebra over `ℚ` that is NOT
multiplicative: componentwise multiplication on `ℚ × ℚ` with scalar-scaling twist `2 • id`. -/
def nonMultHomAssocWitness : NonMultHomAlgebra.{0, 0} ℚ :=
  NonMultHomAlgebra.of ℚ (ℚ × ℚ) ((2 : ℚ) • LinearMap.id)

/-- `nonMultHomAssocWitness` is nontrivial. -/
instance instNontrivialNonMultHomAssocWitness : Nontrivial nonMultHomAssocWitness :=
  inferInstanceAs (Nontrivial (ℚ × ℚ))

private def nmFst (a : nonMultHomAssocWitness) : ℚ := (a : ℚ × ℚ).1

private theorem nmFst_mul (a b : nonMultHomAssocWitness) :
    nmFst (a * b) = nmFst a * nmFst b := rfl

private theorem nmFst_twist (a : nonMultHomAssocWitness) :
    nmFst (nonMultHomAssocWitness.twist a) = 2 * nmFst a := rfl

private theorem nmFst_zero : nmFst 0 = 0 := rfl

/-- `nonMultHomAssocWitness` is Hom-associative. -/
theorem isHomAssociative_nonMultHomAssocWitness :
    nonMultHomAssocWitness.IsHomAssociative := by
  intro a b c
  dsimp only [nonMultHomAssocWitness] at a b c
  apply Prod.ext
  · change 2 * a.1 * (b.1 * c.1) = a.1 * b.1 * (2 * c.1); ring
  · change 2 * a.2 * (b.2 * c.2) = a.2 * b.2 * (2 * c.2); ring

/-- `nonMultHomAssocWitness` is associative. -/
theorem isAssociative_nonMultHomAssocWitness :
    nonMultHomAssocWitness.IsAssociative := by
  rw [isAssociative_iff]
  intro a b c
  dsimp only [nonMultHomAssocWitness] at a b c
  exact (mul_assoc a b c).symm

/-- `nonMultHomAssocWitness` is not multiplicative. -/
theorem not_isMultiplicative_nonMultHomAssocWitness :
    ¬ nonMultHomAssocWitness.IsMultiplicative := by
  intro hmult
  let e₁ : nonMultHomAssocWitness := ((1 : ℚ), (0 : ℚ))
  have hfst := congrArg nmFst (hmult e₁ e₁)
  simp only [nmFst_twist, nmFst_mul] at hfst
  dsimp only [e₁, nmFst] at hfst
  norm_num at hfst

/-- Non-vanishing triple twisted product in `nonMultHomAssocWitness`. -/
theorem nonMultHomAssocWitness_triple_ne_zero :
    let e₁ : nonMultHomAssocWitness := ((1 : ℚ), (0 : ℚ))
    nonMultHomAssocWitness.twist e₁ * (e₁ * e₁) ≠ 0 := by
  intro e₁ h0
  have hfst := congrArg nmFst h0
  simp only [nmFst_mul, nmFst_twist, nmFst_zero] at hfst
  dsimp only [e₁, nmFst] at hfst
  norm_num at hfst

/-- Pairwise independence and non-vacuity of `IsMultiplicative`, `IsHomAssociative`, and
`IsAssociative` on nontrivial Hom-algebras over `ℚ`. -/
theorem global_predicates_independent :
    (∃ H : NonMultHomAlgebra.{0, 0} ℚ, Nontrivial H ∧ H.IsMultiplicative ∧ H.IsHomAssociative ∧
      ¬ H.IsAssociative) ∧
    (∃ H : NonMultHomAlgebra.{0, 0} ℚ, Nontrivial H ∧ H.IsAssociative ∧ H.IsMultiplicative ∧
      ¬ H.IsHomAssociative) ∧
    (∃ H : NonMultHomAlgebra.{0, 0} ℚ, Nontrivial H ∧ H.IsHomAssociative ∧ H.IsAssociative ∧
      ¬ H.IsMultiplicative) :=
  ⟨⟨nonAssocHomAssocWitness, inferInstance, isMultiplicative_nonAssocHomAssocWitness,
      isHomAssociative_nonAssocHomAssocWitness, not_isAssociative_nonAssocHomAssocWitness⟩,
   ⟨assocNonHomAssocWitness, inferInstance, isAssociative_assocNonHomAssocWitness,
      isMultiplicative_assocNonHomAssocWitness, not_isHomAssociative_assocNonHomAssocWitness⟩,
   ⟨nonMultHomAssocWitness, inferInstance, isHomAssociative_nonMultHomAssocWitness,
      isAssociative_nonMultHomAssocWitness, not_isMultiplicative_nonMultHomAssocWitness⟩⟩

end Witnesses

end NonMultHomAlgebra
