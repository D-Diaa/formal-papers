module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Ring

/-!
# Tensor-Domain Partial Algebras over Commutative Rings

A *partial algebra* over a commutative ring `R` is an `R`-module `X` equipped with a bilinear
partial operation `(D, μ)` consisting of an `R`-submodule `D ≤ X ⊗[R] X` and an `R`-linear map
`μ : D →ₗ[R] X`. Taking `D` inside `X ⊗[R] X` rather than `X × X` is essential: any submodule of
`X × X` containing all zero-factor pairs `(x, 0)` and `(0, y)` must equal all of `X × X`
(`PaperLib.PartialAlgebra.submodule_prod_eq_top_of_mem_zero`), whereas `X ⊗[R] X` supports genuine
non-total bilinear partial operations whose products with `0` are always defined and equal to `0`.

## Main declarations

- `PaperLib.PartialAlgebra.submodule_prod_eq_top_of_mem_zero`: why `X × X` submodules containing
  all pairs with a zero coordinate force totality.
- `PaperLib.PartialAlgebra`, `PaperLib.PartialAlgebra.of`, `PaperLib.PartialAlgebra.IsDefined`,
  `PaperLib.PartialAlgebra.pmul`, `PaperLib.PartialAlgebra.IsTotal`,
  `PaperLib.PartialAlgebra.isTotal_iff`, `PaperLib.PartialAlgebra.toNonUnitalNonAssocRing`,
  `PaperLib.PartialAlgebra.toNonUnitalNonAssocRing_isScalarTower`,
  `PaperLib.PartialAlgebra.toNonUnitalNonAssocRing_smulCommClass`.
- `PaperLib.PartialAlgHom`, `PaperLib.PartialAlgEquiv`, `PaperLib.PartialAlgebra.zeroObject`,
  `PaperLib.PartialAlgebra.isZero_zeroObject`, and instances `Category (PartialAlgebra R)`,
  `ConcreteCategory (PartialAlgebra R) PartialAlgHom`, `HasZeroMorphisms (PartialAlgebra R)`,
  `HasZeroObject (PartialAlgebra R)`.
- `PaperLib.PartialAlgebra.evalWord`, `PaperLib.PartialAlgebra.IsWordDefined`,
  `PaperLib.PartialAlgebra.isWordDefined_mul_iff`, `PaperLib.PartialAlgebra.IsPolyDefined`,
  `PaperLib.PartialAlgebra.evalPoly`, `PaperLib.PartialAlgebra.SatisfiesPartialIdentity`,
  `PaperLib.PartialAlgebra.associatorPoly`, `PaperLib.PartialAlgebra.commutatorPoly`,
  `PaperLib.PartialAlgebra.antiCommutatorPoly`, `PaperLib.PartialAlgebra.IsPartialAssociative`,
  `PaperLib.PartialAlgebra.IsPartialCommutative`,
  `PaperLib.PartialAlgebra.IsPartialAntiCommutative`,
  `PaperLib.PartialAlgebra.isPartialAssociative_iff_satisfiesPartialIdentity`,
  `PaperLib.PartialAlgebra.isPartialCommutative_iff_satisfiesPartialIdentity`,
  `PaperLib.PartialAlgebra.isPartialAntiCommutative_iff_satisfiesPartialIdentity`.
- `PaperLib.PartialAlgebra.ofNonAssoc`, `PaperLib.PartialAlgebra.ofNonAssoc_isTotal`,
  `PaperLib.PartialAlgebra.ofNonAssocHomEquiv`, `PaperLib.PartialAlgebra.evalPoly_ofNonAssoc`,
  `PaperLib.PartialAlgebra.homFromTotal`, `PaperLib.PartialAlgebra.exists_homFromTotal_iff`,
  `PaperLib.PartialAlgebra.ofBilinearSubmodule`,
  `PaperLib.PartialAlgebra.isDefined_ofBilinearSubmodule_iff`,
  `PaperLib.PartialAlgebra.pmul_ofBilinearSubmodule`,
  `PaperLib.PartialAlgebra.homFromTotalOfBilinearSubmodule`,
  `PaperLib.PartialAlgebra.exists_homFromTotal_ofBilinearSubmodule_iff`.
- `PaperLib.PartialAlgebra.nonTotalWitness`, `PaperLib.PartialAlgebra.nonAssocWitness`,
  `PaperLib.PartialAlgebra.antiCommWitness`,
  `PaperLib.PartialAlgebra.isTotal_nonvacuous_and_nontautological`,
  `PaperLib.PartialAlgebra.isPartialAssociative_nonvacuous_and_nontautological`.
-/

public section

open TensorProduct CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace PaperLib

/-! ### 1. Bilinear partial operations and partial algebras -/

/-- A *partial algebra* over a commutative ring `R` consists of an `R`-module `carrier` equipped
with a bilinear partial operation: an `R`-submodule `domain ≤ carrier ⊗[R] carrier` and an
`R`-linear map `mul : domain →ₗ[R] carrier`. -/
structure PartialAlgebra (R : Type u) [CommRing R] where
  /-- The underlying carrier type of the partial algebra. -/
  carrier : Type v
  /-- The additive commutative group structure on the carrier. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The `R`-module structure on the carrier. -/
  [module : Module R carrier]
  /-- The domain of the bilinear partial multiplication, as an `R`-submodule of
  `carrier ⊗[R] carrier`. -/
  domain : Submodule R (carrier ⊗[R] carrier)
  /-- The bilinear partial multiplication, given as an `R`-linear map on `domain`. -/
  mul : domain →ₗ[R] carrier

attribute [instance] PartialAlgebra.addCommGroup
attribute [instance] PartialAlgebra.module

namespace PartialAlgebra

/-- Any submodule `Ω` of `X × X` containing all pairs `(x, 0)` and `(0, y)` must equal `⊤`.
Hence requiring the domain of a partial multiplication whose products with `0` are always defined
to be a submodule of `X × X` forces totality, motivating the tensor-square domain `D ≤ X ⊗[R] X`. -/
theorem submodule_prod_eq_top_of_mem_zero {R : Type*} {X : Type*} [Semiring R]
    [AddCommMonoid X] [Module R X] (Ω : Submodule R (X × X))
    (hleft : ∀ x : X, (x, (0 : X)) ∈ Ω) (hright : ∀ y : X, ((0 : X), y) ∈ Ω) :
    Ω = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, y⟩ -; simpa using Ω.add_mem (hleft x) (hright y)

section Basic

variable {R : Type u} [CommRing R]

/-- Coercion of a `PartialAlgebra R` to its underlying carrier type. -/
instance : CoeSort (PartialAlgebra.{u, v} R) (Type v) := ⟨PartialAlgebra.carrier⟩

attribute [coe] PartialAlgebra.carrier

variable (R) in
/-- Construct a `PartialAlgebra R` from an `R`-module `X`, a domain submodule
`domain ≤ X ⊗[R] X`, and a linear multiplication map `mul : domain →ₗ[R] X`. -/
abbrev of (X : Type v) [AddCommGroup X] [Module R X]
    (domain : Submodule R (X ⊗[R] X)) (mul : domain →ₗ[R] X) : PartialAlgebra.{u, v} R :=
  ⟨X, domain, mul⟩

variable (P : PartialAlgebra.{u, v} R)

/-- The product of `x` and `y` in `P` is *defined* if `x ⊗ₜ[R] y ∈ P.domain`. -/
@[expose] def IsDefined (x y : P) : Prop := x ⊗ₜ[R] y ∈ P.domain

theorem isDefined_def (x y : P) : P.IsDefined x y ↔ x ⊗ₜ[R] y ∈ P.domain := Iff.rfl

/-- The partial product `xy = P.mul (x ⊗ₜ[R] y)` of two elements whose product is defined. -/
def pmul (x y : P) (h : P.IsDefined x y) : P := P.mul ⟨x ⊗ₜ[R] y, h⟩

theorem pmul_def (x y : P) (h : P.IsDefined x y) : P.pmul x y h = P.mul ⟨x ⊗ₜ[R] y, h⟩ := by rfl

theorem pmul_congr {P : PartialAlgebra.{u, v} R} {x₁ x₂ y₁ y₂ : P}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (h₁ : P.IsDefined x₁ y₁) (h₂ : P.IsDefined x₂ y₂) :
    P.pmul x₁ y₁ h₁ = P.pmul x₂ y₂ h₂ := by
  subst hx hy; rfl

/-- Products with `0` on the left are always defined in a partial algebra. -/
@[simp] theorem isDefined_zero_left (y : P) : P.IsDefined 0 y := by
  rw [isDefined_def, TensorProduct.zero_tmul]; exact P.domain.zero_mem

/-- Products with `0` on the right are always defined in a partial algebra. -/
@[simp] theorem isDefined_zero_right (x : P) : P.IsDefined x 0 := by
  rw [isDefined_def, TensorProduct.tmul_zero]; exact P.domain.zero_mem

/-- Left multiplication by `0` in a partial algebra evaluates to `0`. -/
@[simp, grind =] theorem pmul_zero_left (y : P) (h : P.IsDefined 0 y) : P.pmul 0 y h = 0 := by
  have h0 : (⟨(0 : P) ⊗ₜ[R] y, h⟩ : P.domain) = 0 := by ext; simp
  rw [pmul_def, h0, map_zero]

/-- Right multiplication by `0` in a partial algebra evaluates to `0`. -/
@[simp, grind =] theorem pmul_zero_right (x : P) (h : P.IsDefined x 0) : P.pmul x 0 h = 0 := by
  have h0 : (⟨x ⊗ₜ[R] (0 : P), h⟩ : P.domain) = 0 := by ext; simp
  rw [pmul_def, h0, map_zero]

theorem isDefined_add_left {P : PartialAlgebra.{u, v} R} {x₁ x₂ y : P}
    (h₁ : P.IsDefined x₁ y) (h₂ : P.IsDefined x₂ y) : P.IsDefined (x₁ + x₂) y := by
  rw [isDefined_def, TensorProduct.add_tmul]; exact P.domain.add_mem h₁ h₂

theorem isDefined_add_right {P : PartialAlgebra.{u, v} R} {x y₁ y₂ : P}
    (h₁ : P.IsDefined x y₁) (h₂ : P.IsDefined x y₂) : P.IsDefined x (y₁ + y₂) := by
  rw [isDefined_def, TensorProduct.tmul_add]; exact P.domain.add_mem h₁ h₂

theorem isDefined_smul_left {P : PartialAlgebra.{u, v} R} (r : R) {x y : P}
    (h : P.IsDefined x y) : P.IsDefined (r • x) y := by
  rw [isDefined_def, ← TensorProduct.smul_tmul']; exact P.domain.smul_mem r h

theorem isDefined_smul_right {P : PartialAlgebra.{u, v} R} (r : R) {x y : P}
    (h : P.IsDefined x y) : P.IsDefined x (r • y) := by
  rw [isDefined_def, TensorProduct.tmul_smul]; exact P.domain.smul_mem r h

theorem isDefined_neg_left {P : PartialAlgebra.{u, v} R} {x y : P}
    (h : P.IsDefined x y) : P.IsDefined (-x) y := by
  rw [isDefined_def, TensorProduct.neg_tmul]; exact P.domain.neg_mem h

theorem isDefined_neg_right {P : PartialAlgebra.{u, v} R} {x y : P}
    (h : P.IsDefined x y) : P.IsDefined x (-y) := by
  rw [isDefined_def, TensorProduct.tmul_neg]; exact P.domain.neg_mem h

theorem pmul_add_left (x₁ x₂ y : P) (h₁ : P.IsDefined x₁ y) (h₂ : P.IsDefined x₂ y)
    (h : P.IsDefined (x₁ + x₂) y := isDefined_add_left h₁ h₂) :
    P.pmul (x₁ + x₂) y h = P.pmul x₁ y h₁ + P.pmul x₂ y h₂ := by
  rw [pmul_def, show (⟨(x₁ + x₂) ⊗ₜ[R] y, h⟩ : P.domain) = ⟨x₁ ⊗ₜ[R] y, h₁⟩ + ⟨x₂ ⊗ₜ[R] y, h₂⟩ from
    Subtype.ext (TensorProduct.add_tmul x₁ x₂ y), map_add, pmul_def, pmul_def]

theorem pmul_add_right (x y₁ y₂ : P) (h₁ : P.IsDefined x y₁) (h₂ : P.IsDefined x y₂)
    (h : P.IsDefined x (y₁ + y₂) := isDefined_add_right h₁ h₂) :
    P.pmul x (y₁ + y₂) h = P.pmul x y₁ h₁ + P.pmul x y₂ h₂ := by
  rw [pmul_def, show (⟨x ⊗ₜ[R] (y₁ + y₂), h⟩ : P.domain) = ⟨x ⊗ₜ[R] y₁, h₁⟩ + ⟨x ⊗ₜ[R] y₂, h₂⟩ from
    Subtype.ext (TensorProduct.tmul_add x y₁ y₂), map_add, pmul_def, pmul_def]

theorem pmul_smul_left (r : R) (x y : P) (h : P.IsDefined x y)
    (hr : P.IsDefined (r • x) y := isDefined_smul_left r h) :
    P.pmul (r • x) y hr = r • P.pmul x y h := by
  rw [pmul_def, show (⟨(r • x) ⊗ₜ[R] y, hr⟩ : P.domain) = r • ⟨x ⊗ₜ[R] y, h⟩ from
    Subtype.ext (TensorProduct.smul_tmul' r x y).symm, map_smul, pmul_def]

theorem pmul_smul_right (r : R) (x y : P) (h : P.IsDefined x y)
    (hr : P.IsDefined x (r • y) := isDefined_smul_right r h) :
    P.pmul x (r • y) hr = r • P.pmul x y h := by
  rw [pmul_def, show (⟨x ⊗ₜ[R] (r • y), hr⟩ : P.domain) = r • ⟨x ⊗ₜ[R] y, h⟩ from
    Subtype.ext (TensorProduct.tmul_smul r x y), map_smul, pmul_def]

theorem pmul_neg_left (x y : P) (h : P.IsDefined x y)
    (hn : P.IsDefined (-x) y := isDefined_neg_left h) :
    P.pmul (-x) y hn = -P.pmul x y h := by
  rw [pmul_def, show (⟨(-x) ⊗ₜ[R] y, hn⟩ : P.domain) = -⟨x ⊗ₜ[R] y, h⟩ from
    Subtype.ext (TensorProduct.neg_tmul x y), map_neg, pmul_def]

theorem pmul_neg_right (x y : P) (h : P.IsDefined x y)
    (hn : P.IsDefined x (-y) := isDefined_neg_right h) :
    P.pmul x (-y) hn = -P.pmul x y h := by
  rw [pmul_def, show (⟨x ⊗ₜ[R] (-y), hn⟩ : P.domain) = -⟨x ⊗ₜ[R] y, h⟩ from
    Subtype.ext (TensorProduct.tmul_neg x y), map_neg, pmul_def]

/-- A partial algebra `P` is *total* if `P.domain = ⊤`. -/
def IsTotal : Prop := P.domain = ⊤

theorem isTotal_def : P.IsTotal ↔ P.domain = ⊤ := Iff.rfl

/-- A partial algebra is total if and only if the product of every pair of elements is defined. -/
theorem isTotal_iff : P.IsTotal ↔ ∀ x y : P, P.IsDefined x y := by
  constructor
  · intro h x y; rw [isDefined_def, h]; trivial
  · intro h; rw [isTotal_def, eq_top_iff]; intro t _
    exact TensorProduct.inductionOn t (fun x y ↦ h x y) (fun _ _ h₁ h₂ ↦ P.domain.add_mem h₁ h₂)

theorem IsTotal.isDefined {P : PartialAlgebra.{u, v} R} (hP : P.IsTotal) (x y : P) :
    P.IsDefined x y := (isTotal_iff P).mp hP x y

/-- A total partial algebra `P` carries a canonical `NonUnitalNonAssocRing` structure whose
multiplication is given by `P.pmul`. -/
@[expose, instance_reducible]
def toNonUnitalNonAssocRing (hP : P.IsTotal) : NonUnitalNonAssocRing P where
  __ := P.addCommGroup
  mul x y := P.pmul x y (hP.isDefined x y)
  left_distrib x y z :=
    P.pmul_add_right x y z (hP.isDefined x y) (hP.isDefined x z) (hP.isDefined x (y + z))
  right_distrib x y z :=
    P.pmul_add_left x y z (hP.isDefined x z) (hP.isDefined y z) (hP.isDefined (x + y) z)
  zero_mul x := P.pmul_zero_left x (hP.isDefined 0 x)
  mul_zero x := P.pmul_zero_right x (hP.isDefined x 0)

theorem toNonUnitalNonAssocRing_mul (hP : P.IsTotal) (x y : P) :
    (P.toNonUnitalNonAssocRing hP).mul x y = P.pmul x y (hP.isDefined x y) := by rfl

/-- The `NonUnitalNonAssocRing` structure induced by a total partial algebra satisfies
`IsScalarTower R P P`. -/
theorem toNonUnitalNonAssocRing_isScalarTower (hP : P.IsTotal) :
    let _ := P.toNonUnitalNonAssocRing hP
    IsScalarTower R P P := by
  let _ := P.toNonUnitalNonAssocRing hP
  exact ⟨fun r x y ↦ P.pmul_smul_left r x y (hP.isDefined x y) (hP.isDefined (r • x) y)⟩

/-- The `NonUnitalNonAssocRing` structure induced by a total partial algebra satisfies
`SMulCommClass R P P`. -/
theorem toNonUnitalNonAssocRing_smulCommClass (hP : P.IsTotal) :
    let _ := P.toNonUnitalNonAssocRing hP
    SMulCommClass R P P := by
  let _ := P.toNonUnitalNonAssocRing hP
  exact ⟨fun r x y ↦ (P.pmul_smul_right r x y (hP.isDefined x y) (hP.isDefined x (r • y))).symm⟩

end Basic

end PartialAlgebra

/-! ### 2. Homomorphisms, equivalences, and the pointed category of partial algebras -/

/-- A *homomorphism of partial algebras* `f : P → Q` over `R` is an `R`-linear map `P →ₗ[R] Q`
whose tensor square `f ⊗ f` maps `P.domain` into `Q.domain` and satisfies
`f (P.mul t) = Q.mul ((f ⊗ f) t)` for every `t ∈ P.domain`. -/
structure PartialAlgHom {R : Type u} [CommRing R] (P : PartialAlgebra.{u, v} R)
    (Q : PartialAlgebra.{u, w} R) extends P →ₗ[R] Q where
  /-- The tensor square `f ⊗ f` carries `P.domain` into `Q.domain`. -/
  map_domain' : ∀ t ∈ P.domain, TensorProduct.map toLinearMap toLinearMap t ∈ Q.domain
  /-- Compatibility of `f` with the partial multiplications on `P.domain`. -/
  map_mul' : ∀ t : P.domain,
    toLinearMap (P.mul t) =
      Q.mul ⟨TensorProduct.map toLinearMap toLinearMap t.1, map_domain' t.1 t.2⟩

namespace PartialAlgHom

section

variable {R : Type u} [CommRing R]
variable {P : PartialAlgebra.{u, v} R} {Q : PartialAlgebra.{u, w} R}
variable {S : PartialAlgebra.{u, w'} R}

/-- `FunLike` instance viewing a `PartialAlgHom` as a function `P → Q`. -/
instance : FunLike (PartialAlgHom P Q) P Q where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `LinearMapClass` instance for partial algebra homomorphisms. -/
instance : LinearMapClass (PartialAlgHom P Q) R P Q where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

theorem map_zero_apply (f : PartialAlgHom P Q) : f 0 = 0 := f.toLinearMap.map_zero

@[simp] theorem coe_toLinearMap (f : PartialAlgHom P Q) : (f.toLinearMap : P → Q) = f := rfl

theorem toLinearMap_injective :
    Function.Injective (PartialAlgHom.toLinearMap (P := P) (Q := Q)) := by
  intro f g h; cases f; cases g; cases h; rfl

@[ext] theorem ext {f g : PartialAlgHom P Q} (h : ∀ x : P, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem map_domain (f : PartialAlgHom P Q) {t : P ⊗[R] P} (ht : t ∈ P.domain) :
    TensorProduct.map f.toLinearMap f.toLinearMap t ∈ Q.domain := f.map_domain' t ht

theorem map_domain_le (f : PartialAlgHom P Q) :
    P.domain.map (TensorProduct.map f.toLinearMap f.toLinearMap) ≤ Q.domain := by
  rintro _ ⟨t, ht, rfl⟩; exact f.map_domain ht

/-- Restriction of `f ⊗ f` to a linear map `P.domain →ₗ[R] Q.domain`. -/
def domainMap (f : PartialAlgHom P Q) : P.domain →ₗ[R] Q.domain :=
  ((TensorProduct.map f.toLinearMap f.toLinearMap).comp P.domain.subtype).codRestrict
    Q.domain (fun t ↦ f.map_domain t.2)

@[simp, grind =] theorem domainMap_apply (f : PartialAlgHom P Q) (t : P.domain) :
    (f.domainMap t : Q ⊗[R] Q) = TensorProduct.map f.toLinearMap f.toLinearMap t.1 := by rfl

theorem map_mul_domain (f : PartialAlgHom P Q) (t : P.domain) :
    f (P.mul t) = Q.mul (f.domainMap t) := f.map_mul' t

/-- The compatibility square `f ∘ P.mul = Q.mul ∘ (f ⊗ f)|_{P.domain}` as an equality of linear
maps. -/
theorem comp_mul (f : PartialAlgHom P Q) :
    f.toLinearMap.comp P.mul = Q.mul.comp f.domainMap := by ext t; exact f.map_mul' t

theorem map_isDefined (f : PartialAlgHom P Q) {x y : P} (h : P.IsDefined x y) :
    Q.IsDefined (f x) (f y) := by
  have hmem := f.map_domain h; rwa [TensorProduct.map_tmul] at hmem

@[simp, grind =] theorem map_pmul (f : PartialAlgHom P Q) (x y : P) (h : P.IsDefined x y) :
    f (P.pmul x y h) = Q.pmul (f x) (f y) (f.map_isDefined h) := f.map_mul' ⟨x ⊗ₜ[R] y, h⟩

/-- The identity homomorphism of a partial algebra. -/
def id (P : PartialAlgebra.{u, v} R) : PartialAlgHom P P where
  toLinearMap := LinearMap.id
  map_domain' t ht := by simpa using ht
  map_mul' t := by
    have ht : (⟨TensorProduct.map LinearMap.id LinearMap.id t.1, by simp⟩ : P.domain) = t := by
      ext; simp
    change P.mul t = P.mul _; rw [ht]

@[simp, grind =] theorem id_apply (P : PartialAlgebra.{u, v} R) (x : P) :
    PartialAlgHom.id P x = x := by rfl

@[simp] theorem toLinearMap_id (P : PartialAlgebra.{u, v} R) :
    (PartialAlgHom.id P).toLinearMap = LinearMap.id := by rfl

/-- Composition of partial algebra homomorphisms. -/
def comp (g : PartialAlgHom Q S) (f : PartialAlgHom P Q) : PartialAlgHom P S where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_domain' t ht := by rw [TensorProduct.map_comp]; exact g.map_domain (f.map_domain ht)
  map_mul' t := by
    change g (f (P.mul t)) = _
    rw [f.map_mul_domain t, g.map_mul_domain]
    congr 1; ext; simp [TensorProduct.map_comp]

@[simp, grind =] theorem comp_apply (g : PartialAlgHom Q S) (f : PartialAlgHom P Q) (x : P) :
    (g.comp f) x = g (f x) := by rfl

@[simp] theorem toLinearMap_comp (g : PartialAlgHom Q S) (f : PartialAlgHom P Q) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

@[simp] theorem comp_id (f : PartialAlgHom P Q) : f.comp (PartialAlgHom.id P) = f := by ext; rfl

@[simp] theorem id_comp (f : PartialAlgHom P Q) : (PartialAlgHom.id Q).comp f = f := by ext; rfl

theorem comp_assoc {T : PartialAlgebra.{u, w'} R} (h : PartialAlgHom S T) (g : PartialAlgHom Q S)
    (f : PartialAlgHom P Q) : (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

/-- The zero homomorphism `P → Q` between partial algebras, given by the zero linear map. -/
instance : Zero (PartialAlgHom P Q) where
  zero :=
    { toLinearMap := 0
      map_domain' := fun t _ ↦ by
        rw [TensorProduct.map_zero_left, LinearMap.zero_apply]; exact Q.domain.zero_mem
      map_mul' := fun t ↦ by
        have h0 : (⟨TensorProduct.map (0 : P →ₗ[R] Q) 0 t.1, by
          rw [TensorProduct.map_zero_left, LinearMap.zero_apply]
          exact Q.domain.zero_mem⟩ : Q.domain) = 0 := by ext; simp
        rw [h0, map_zero, LinearMap.zero_apply] }

@[simp, grind =] theorem zero_apply (x : P) : (0 : PartialAlgHom P Q) x = 0 := rfl

@[simp] theorem toLinearMap_zero : (0 : PartialAlgHom P Q).toLinearMap = 0 := rfl

@[simp] theorem comp_zero (g : PartialAlgHom Q S) : g.comp (0 : PartialAlgHom P Q) = 0 := by
  ext; simp

@[simp] theorem zero_comp (f : PartialAlgHom P Q) : (0 : PartialAlgHom Q S).comp f = 0 := by
  ext; simp

end

end PartialAlgHom

/-- An *isomorphism of partial algebras* `e : P ≃ Q` over `R` is an `R`-linear equivalence whose
tensor square identifies `P.domain` with `Q.domain` and intertwines the partial multiplications. -/
structure PartialAlgEquiv {R : Type u} [CommRing R] (P : PartialAlgebra.{u, v} R)
    (Q : PartialAlgebra.{u, w} R) extends P ≃ₗ[R] Q where
  /-- The tensor square `e ⊗ e` carries `P.domain` into `Q.domain`. -/
  map_domain' : ∀ t ∈ P.domain,
    TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap t ∈ Q.domain
  /-- The inverse tensor square `e⁻¹ ⊗ e⁻¹` carries `Q.domain` into `P.domain`. -/
  inv_domain' : ∀ t ∈ Q.domain,
    TensorProduct.map toLinearEquiv.symm.toLinearMap toLinearEquiv.symm.toLinearMap t ∈ P.domain
  /-- Compatibility of `e` with the partial multiplications on `P.domain`. -/
  map_mul' : ∀ t : P.domain,
    toLinearEquiv (P.mul t) =
      Q.mul ⟨TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap t.1,
        map_domain' t.1 t.2⟩

namespace PartialAlgEquiv

section

variable {R : Type u} [CommRing R]
variable {P : PartialAlgebra.{u, v} R} {Q : PartialAlgebra.{u, w} R}
variable {S : PartialAlgebra.{u, w'} R}

/-- `EquivLike` instance for partial algebra isomorphisms. -/
instance : EquivLike (PartialAlgEquiv P Q) P Q where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `LinearEquivClass` instance for partial algebra isomorphisms. -/
instance : LinearEquivClass (PartialAlgEquiv P Q) R P Q where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[ext] theorem ext {e₁ e₂ : PartialAlgEquiv P Q} (h : ∀ x : P, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- View a partial algebra isomorphism as a `PartialAlgHom`. -/
def toPartialAlgHom (e : PartialAlgEquiv P Q) : PartialAlgHom P Q where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_domain' := e.map_domain'
  map_mul' := e.map_mul'

@[simp, grind =] theorem toPartialAlgHom_apply (e : PartialAlgEquiv P Q) (x : P) :
    e.toPartialAlgHom x = e x := by rfl

/-- The identity partial algebra isomorphism. -/
def refl (P : PartialAlgebra.{u, v} R) : PartialAlgEquiv P P where
  toLinearEquiv := LinearEquiv.refl R P
  map_domain' t ht := by simpa using ht
  inv_domain' t ht := by simpa using ht
  map_mul' t := by
    change P.mul t = P.mul _
    congr 1; ext; simp

@[simp, grind =] theorem refl_apply (P : PartialAlgebra.{u, v} R) (x : P) :
    PartialAlgEquiv.refl P x = x := by rfl

/-- The inverse of a partial algebra isomorphism. -/
def symm (e : PartialAlgEquiv P Q) : PartialAlgEquiv Q P where
  toLinearEquiv := e.toLinearEquiv.symm
  map_domain' := e.inv_domain'
  inv_domain' := e.map_domain'
  map_mul' t := by
    let s : P.domain :=
      ⟨TensorProduct.map e.toLinearEquiv.symm.toLinearMap e.toLinearEquiv.symm.toLinearMap t.1,
        e.inv_domain' t.1 t.2⟩
    have hmul := e.map_mul' s
    have hs :
        (⟨TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap s.1,
          e.map_domain' s.1 s.2⟩ : Q.domain) = t := by
      ext; simp [s, TensorProduct.map_map]
    rw [hs] at hmul
    exact (e.toLinearEquiv.symm_apply_eq).mpr hmul.symm

@[simp, grind =] theorem symm_apply_apply (e : PartialAlgEquiv P Q) (x : P) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : PartialAlgEquiv P Q) (y : Q) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

@[simp] theorem symm_symm (e : PartialAlgEquiv P Q) : e.symm.symm = e := by ext; rfl

/-- Composition of partial algebra isomorphisms. -/
def trans (e₁ : PartialAlgEquiv P Q) (e₂ : PartialAlgEquiv Q S) : PartialAlgEquiv P S where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_domain' t ht := by
    change TensorProduct.map (e₂.toLinearEquiv.toLinearMap.comp e₁.toLinearEquiv.toLinearMap)
      (e₂.toLinearEquiv.toLinearMap.comp e₁.toLinearEquiv.toLinearMap) t ∈ S.domain
    rw [TensorProduct.map_comp]; exact e₂.map_domain' _ (e₁.map_domain' t ht)
  inv_domain' t ht := by
    change TensorProduct.map
      (e₁.toLinearEquiv.symm.toLinearMap.comp e₂.toLinearEquiv.symm.toLinearMap)
      (e₁.toLinearEquiv.symm.toLinearMap.comp e₂.toLinearEquiv.symm.toLinearMap) t ∈ P.domain
    rw [TensorProduct.map_comp]; exact e₁.inv_domain' _ (e₂.inv_domain' t ht)
  map_mul' t := by
    change e₂.toPartialAlgHom (e₁.toPartialAlgHom (P.mul t)) = _
    rw [e₁.toPartialAlgHom.map_mul_domain t, e₂.toPartialAlgHom.map_mul_domain]
    congr 1; ext
    exact TensorProduct.map_map e₂.toLinearEquiv.toLinearMap e₂.toLinearEquiv.toLinearMap
      e₁.toLinearEquiv.toLinearMap e₁.toLinearEquiv.toLinearMap t.1

@[simp, grind =] theorem trans_apply (e₁ : PartialAlgEquiv P Q) (e₂ : PartialAlgEquiv Q S) (x : P) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

theorem map_isDefined_iff (e : PartialAlgEquiv P Q) (x y : P) :
    Q.IsDefined (e x) (e y) ↔ P.IsDefined x y := by
  constructor
  · intro h; simpa [toPartialAlgHom_apply] using e.symm.toPartialAlgHom.map_isDefined h
  · intro h; exact e.toPartialAlgHom.map_isDefined h

@[simp, grind =] theorem map_pmul (e : PartialAlgEquiv P Q) (x y : P) (h : P.IsDefined x y) :
    e (P.pmul x y h) = Q.pmul (e x) (e y) ((e.map_isDefined_iff x y).mpr h) :=
  e.toPartialAlgHom.map_pmul x y h

theorem isTotal_iff (e : PartialAlgEquiv P Q) : P.IsTotal ↔ Q.IsTotal := by
  rw [PartialAlgebra.isTotal_iff, PartialAlgebra.isTotal_iff]
  constructor
  · intro h y₁ y₂
    simpa using (e.map_isDefined_iff (e.symm y₁) (e.symm y₂)).mpr (h (e.symm y₁) (e.symm y₂))
  · intro h x₁ x₂; exact (e.map_isDefined_iff x₁ x₂).mp (h (e x₁) (e x₂))

end

end PartialAlgEquiv

namespace PartialAlgebra

section Category

variable {R : Type u} [CommRing R]

/-- The category of partial algebras over `R` and their homomorphisms. -/
instance instCategory : Category.{v, max (v + 1) u} (PartialAlgebra.{u, v} R) where
  Hom P Q := PartialAlgHom P Q
  id := PartialAlgHom.id
  comp f g := PartialAlgHom.comp g f
  id_comp _ := PartialAlgHom.comp_id _
  comp_id _ := PartialAlgHom.id_comp _
  assoc _ _ _ := (PartialAlgHom.comp_assoc _ _ _).symm

/-- `PartialAlgebra R` is a concrete category with morphisms `PartialAlgHom`. -/
instance instConcreteCategory :
    ConcreteCategory (PartialAlgebra.{u, v} R) (fun P Q ↦ PartialAlgHom P Q) where
  hom f := f
  ofHom f := f

/-- `PartialAlgebra R` has zero morphisms, given by the zero linear map. -/
instance instHasZeroMorphisms : HasZeroMorphisms (PartialAlgebra.{u, v} R) where
  zero P Q := (inferInstance : Zero (PartialAlgHom P Q))
  comp_zero := fun f _ ↦ PartialAlgHom.zero_comp f
  zero_comp := fun _ {_ _} f ↦ PartialAlgHom.comp_zero f

/-- The zero partial algebra over `R`, with carrier `PUnit`, total domain `⊤`, and zero
multiplication. -/
abbrev zeroObject : PartialAlgebra.{u, v} R :=
  PartialAlgebra.of R PUnit ⊤ 0

theorem isTotal_zeroObject : (zeroObject.{u, v} (R := R)).IsTotal := by rfl

/-- `zeroObject` is a zero object in the category `PartialAlgebra R`. -/
theorem isZero_zeroObject : IsZero (zeroObject.{u, v} (R := R)) where
  unique_to Q := ⟨{
    default := 0
    uniq := fun f ↦ by
      apply PartialAlgHom.ext; intro x
      have hx : x = (0 : PUnit) := Subsingleton.elim x 0
      change (ConcreteCategory.hom f) x = (0 : PartialAlgHom _ Q) x
      rw [hx, PartialAlgHom.map_zero_apply, PartialAlgHom.zero_apply]
  }⟩
  unique_from P := ⟨{
    default := 0
    uniq := fun f ↦ by apply PartialAlgHom.ext; intro x; exact Subsingleton.elim _ _
  }⟩

/-- The category `PartialAlgebra R` is pointed, with `zeroObject` as its zero object. -/
instance instHasZeroObject : HasZeroObject (PartialAlgebra.{u, v} R) :=
  ⟨⟨zeroObject, isZero_zeroObject⟩⟩

/-- Every categorical isomorphism in `PartialAlgebra R` yields a `PartialAlgEquiv`. -/
def isoToPartialAlgEquiv {P Q : PartialAlgebra.{u, v} R} (e : P ≅ Q) : PartialAlgEquiv P Q where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (ConcreteCategory.hom e.hom).toLinearMap (ConcreteCategory.hom e.inv).toLinearMap
    (by ext y; exact DFunLike.congr_fun (congrArg ConcreteCategory.hom e.inv_hom_id) y)
    (by ext x; exact DFunLike.congr_fun (congrArg ConcreteCategory.hom e.hom_inv_id) x)
  map_domain' := (ConcreteCategory.hom e.hom).map_domain'
  inv_domain' := (ConcreteCategory.hom e.inv).map_domain'
  map_mul' := (ConcreteCategory.hom e.hom).map_mul'

end Category

end PartialAlgebra

/-- Every `PartialAlgEquiv` induces an isomorphism in the category `PartialAlgebra R`. -/
def PartialAlgEquiv.toIso {R : Type u} [CommRing R] {P Q : PartialAlgebra.{u, v} R}
    (e : PartialAlgEquiv P Q) : P ≅ Q where
  hom := ConcreteCategory.ofHom e.toPartialAlgHom
  inv := ConcreteCategory.ofHom e.symm.toPartialAlgHom
  hom_inv_id := by apply PartialAlgHom.ext; intro x; exact e.symm_apply_apply x
  inv_hom_id := by apply PartialAlgHom.ext; intro y; exact e.apply_symm_apply y

namespace PartialAlgebra

/-! ### 3. Partial evaluation of non-associative words and polynomials -/

section Evaluation

variable {R : Type u} [CommRing R]

/-- Recursively evaluate a non-associative word `t : FreeMagma S` in a partial algebra `P` at an
assignment `a : S → P`, returning `none` if any intermediate product is undefined. -/
noncomputable def evalWord (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P) :
    FreeMagma S → Option P
  | .of s => some (a s)
  | .mul t₁ t₂ =>
    match evalWord P a t₁, evalWord P a t₂ with
    | some b, some c =>
      let _ := Classical.dec (P.IsDefined b c)
      if h : P.IsDefined b c then some (P.pmul b c h) else none
    | _, _ => none

@[simp, grind =] theorem evalWord_of (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P) (s : S) :
    P.evalWord a (FreeMagma.of s) = some (a s) := by rfl

/-- A non-associative word `t : FreeMagma S` is *defined* at `a : S → P` if `P.evalWord a t` is
`some`. -/
@[expose] def IsWordDefined (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (t : FreeMagma S) : Prop :=
  (P.evalWord a t).isSome

theorem isWordDefined_def (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P) (t : FreeMagma S) :
    P.IsWordDefined a t ↔ (P.evalWord a t).isSome := Iff.rfl

theorem isWordDefined_of (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P) (s : S) :
    P.IsWordDefined a (FreeMagma.of s) := by rfl

theorem evalWord_mul_of_defined (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    {t₁ t₂ : FreeMagma S} {b c : P}
    (h₁ : P.evalWord a t₁ = some b) (h₂ : P.evalWord a t₂ = some c) (h : P.IsDefined b c) :
    P.evalWord a (t₁ * t₂) = some (P.pmul b c h) := by
  change (match P.evalWord a t₁, P.evalWord a t₂ with
    | some b', some c' =>
      let _ := Classical.dec (P.IsDefined b' c')
      if h' : P.IsDefined b' c' then some (P.pmul b' c' h') else none
    | _, _ => none) = some (P.pmul b c h)
  rw [h₁, h₂]; simp [h]

theorem evalWord_mul_eq_some_iff (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (t₁ t₂ : FreeMagma S) (d : P) :
    P.evalWord a (t₁ * t₂) = some d ↔
      ∃ (b c : P), P.evalWord a t₁ = some b ∧ P.evalWord a t₂ = some c ∧
        ∃ h : P.IsDefined b c, P.pmul b c h = d := by
  constructor
  · intro h
    change (match P.evalWord a t₁, P.evalWord a t₂ with
      | some b, some c =>
        let _ := Classical.dec (P.IsDefined b c)
        if hdef : P.IsDefined b c then some (P.pmul b c hdef) else none
      | _, _ => none) = some d at h
    cases h₁ : P.evalWord a t₁ with
    | none => simp [h₁] at h
    | some b =>
      cases h₂ : P.evalWord a t₂ with
      | none => simp [h₁, h₂] at h
      | some c =>
        simp only [h₁, h₂] at h
        by_cases hdef : P.IsDefined b c
        · simp only [hdef, ↓reduceDIte, Option.some.injEq] at h
          exact ⟨b, c, rfl, rfl, hdef, h⟩
        · simp [hdef] at h
  · rintro ⟨b, c, h₁, h₂, hdef, rfl⟩; exact evalWord_mul_of_defined P a h₁ h₂ hdef

/-- A product word `t₁ * t₂` is defined at `a` if and only if both `t₁` and `t₂` are defined at `a`
and the partial product of their values is defined in `P`. -/
theorem isWordDefined_mul_iff (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (t₁ t₂ : FreeMagma S) :
    P.IsWordDefined a (t₁ * t₂) ↔
      ∃ (h₁ : P.IsWordDefined a t₁) (h₂ : P.IsWordDefined a t₂),
        P.IsDefined ((P.evalWord a t₁).get h₁) ((P.evalWord a t₂).get h₂) := by
  rw [isWordDefined_def, Option.isSome_iff_exists]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨b, c, h₁, h₂, hdef, _⟩ := (evalWord_mul_eq_some_iff P a t₁ t₂ d).mp hd
    have hw₁ : P.IsWordDefined a t₁ := by rw [isWordDefined_def, h₁]; rfl
    have hw₂ : P.IsWordDefined a t₂ := by rw [isWordDefined_def, h₂]; rfl
    refine ⟨hw₁, hw₂, ?_⟩
    rw [Option.get_of_eq_some hw₁ h₁, Option.get_of_eq_some hw₂ h₂]; exact hdef
  · rintro ⟨h₁, h₂, hdef⟩
    exact ⟨P.pmul _ _ hdef,
      evalWord_mul_of_defined P a (Option.some_get h₁).symm (Option.some_get h₂).symm hdef⟩

theorem evalWord_mul_get (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    {t₁ t₂ : FreeMagma S} (h : P.IsWordDefined a (t₁ * t₂))
    (h₁ : P.IsWordDefined a t₁) (h₂ : P.IsWordDefined a t₂)
    (hdef : P.IsDefined ((P.evalWord a t₁).get h₁) ((P.evalWord a t₂).get h₂)) :
    (P.evalWord a (t₁ * t₂)).get h =
      P.pmul ((P.evalWord a t₁).get h₁) ((P.evalWord a t₂).get h₂) hdef :=
  Option.get_of_eq_some h
    (evalWord_mul_of_defined P a (Option.some_get h₁).symm (Option.some_get h₂).symm hdef)

end Evaluation

end PartialAlgebra

/-- Partial algebra homomorphisms preserve partial word evaluation whenever defined. -/
theorem PartialAlgHom.map_evalWord {R : Type u} [CommRing R] {P : PartialAlgebra.{u, v} R}
    {Q : PartialAlgebra.{u, w} R} (f : PartialAlgHom P Q) {S : Type*} (a : S → P)
    {t : FreeMagma S} {b : P} (h : P.evalWord a t = some b) :
    Q.evalWord (f ∘ a) t = some (f b) := by
  induction t generalizing b with
  | ih1 s => simp only [PartialAlgebra.evalWord_of, Option.some.injEq] at h; subst h; rfl
  | ih2 t₁ t₂ ih₁ ih₂ =>
    obtain ⟨b₁, b₂, h₁, h₂, hdef, rfl⟩ :=
      (PartialAlgebra.evalWord_mul_eq_some_iff P a t₁ t₂ b).mp h
    rw [f.map_pmul b₁ b₂ hdef]
    exact PartialAlgebra.evalWord_mul_of_defined Q (f ∘ a) (ih₁ h₁) (ih₂ h₂)
      (f.map_isDefined hdef)

theorem PartialAlgHom.map_isWordDefined {R : Type u} [CommRing R] {P : PartialAlgebra.{u, v} R}
    {Q : PartialAlgebra.{u, w} R} (f : PartialAlgHom P Q) {S : Type*} {a : S → P}
    {t : FreeMagma S} (h : P.IsWordDefined a t) : Q.IsWordDefined (f ∘ a) t := by
  rw [PartialAlgebra.isWordDefined_def, Option.isSome_iff_exists] at h ⊢
  obtain ⟨b, hb⟩ := h; exact ⟨f b, f.map_evalWord a hb⟩

namespace PartialAlgebra

section Evaluation

variable {R : Type u} [CommRing R]

/-- A non-associative polynomial `p : FreeNonUnitalNonAssocAlgebra R S` is *defined* at `a : S → P`
if every non-associative word in its support is defined at `a`. -/
@[expose] def IsPolyDefined (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (p : FreeNonUnitalNonAssocAlgebra R S) : Prop :=
  ∀ t ∈ p.coeff.support, P.IsWordDefined a t

theorem isPolyDefined_def (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (p : FreeNonUnitalNonAssocAlgebra R S) :
    P.IsPolyDefined a p ↔ ∀ t ∈ p.coeff.support, P.IsWordDefined a t := Iff.rfl

/-- Evaluate a non-associative polynomial `p : FreeNonUnitalNonAssocAlgebra R S` at `a : S → P`
when `p` is defined at `a`. -/
noncomputable def evalPoly (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (p : FreeNonUnitalNonAssocAlgebra R S) (h : P.IsPolyDefined a p) : P :=
  ∑ t ∈ p.coeff.support.attach, p.coeff t.1 • (P.evalWord a t.1).get (h t.1 t.2)

theorem evalPoly_def (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (p : FreeNonUnitalNonAssocAlgebra R S) (h : P.IsPolyDefined a p) :
    P.evalPoly a p h =
      ∑ t ∈ p.coeff.support.attach, p.coeff t.1 • (P.evalWord a t.1).get (h t.1 t.2) := by rfl

theorem evalPoly_congr {P : PartialAlgebra.{u, v} R} {S : Type*} {a₁ a₂ : S → P}
    {p₁ p₂ : FreeNonUnitalNonAssocAlgebra R S} (ha : a₁ = a₂) (hp : p₁ = p₂)
    (h₁ : P.IsPolyDefined a₁ p₁) (h₂ : P.IsPolyDefined a₂ p₂) :
    P.evalPoly a₁ p₁ h₁ = P.evalPoly a₂ p₂ h₂ := by subst ha hp; rfl

/-- A partial algebra `P` *satisfies the polynomial identity* `p = 0` if `P.evalPoly a p h = 0`
for every assignment `a : S → P` at which `p` is defined. -/
def SatisfiesPartialIdentity (P : PartialAlgebra.{u, v} R) {S : Type*}
    (p : FreeNonUnitalNonAssocAlgebra R S) : Prop :=
  ∀ (a : S → P) (h : P.IsPolyDefined a p), P.evalPoly a p h = 0

theorem satisfiesPartialIdentity_def (P : PartialAlgebra.{u, v} R) {S : Type*}
    (p : FreeNonUnitalNonAssocAlgebra R S) :
    P.SatisfiesPartialIdentity p ↔
      ∀ (a : S → P) (h : P.IsPolyDefined a p), P.evalPoly a p h = 0 := Iff.rfl

@[simp] theorem isPolyDefined_zero (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P) :
    P.IsPolyDefined a (0 : FreeNonUnitalNonAssocAlgebra R S) := by intro t ht; simp at ht

@[simp, grind =] theorem evalPoly_zero (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (h : P.IsPolyDefined a (0 : FreeNonUnitalNonAssocAlgebra R S)) :
    P.evalPoly a 0 h = 0 := by simp [evalPoly_def]

@[simp] theorem satisfiesPartialIdentity_zero (P : PartialAlgebra.{u, v} R) {S : Type*} :
    P.SatisfiesPartialIdentity (0 : FreeNonUnitalNonAssocAlgebra R S) :=
  fun a h ↦ P.evalPoly_zero a h

theorem isPolyDefined_single {P : PartialAlgebra.{u, v} R} {S : Type*} {a : S → P}
    {t : FreeMagma S} {r : R} (ht : P.IsWordDefined a t) :
    P.IsPolyDefined a (MonoidAlgebra.single t r) := by
  intro u hu; rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]

private theorem evalPoly_eq_sum_of_subset {P : PartialAlgebra.{u, v} R} {S : Type*} {a : S → P}
    {p : FreeNonUnitalNonAssocAlgebra R S} (hp : P.IsPolyDefined a p)
    {s : Finset (FreeMagma S)} (hs : p.coeff.support ⊆ s)
    (hdef : ∀ t ∈ s, P.IsWordDefined a t) :
    P.evalPoly a p hp = ∑ t ∈ s.attach, p.coeff t.1 • (P.evalWord a t.1).get (hdef t.1 t.2) := by
  classical
  rw [evalPoly_def]
  let g : FreeMagma S → P := fun t ↦
    p.coeff t • (if ht : P.IsWordDefined a t then (P.evalWord a t).get ht else 0)
  have h1 : (∑ t ∈ p.coeff.support.attach, p.coeff t.1 • (P.evalWord a t.1).get (hp t.1 t.2)) =
      ∑ t ∈ p.coeff.support, g t := by
    rw [← Finset.sum_attach p.coeff.support g]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [g, hp t.1 t.2]
  have h2 : (∑ t ∈ s.attach, p.coeff t.1 • (P.evalWord a t.1).get (hdef t.1 t.2)) =
      ∑ t ∈ s, g t := by
    rw [← Finset.sum_attach s g]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [g, hdef t.1 t.2]
  rw [h1, h2]
  refine Finset.sum_subset hs fun t _ ht ↦ by simp [g, Finsupp.notMem_support_iff.mp ht]

theorem evalPoly_single (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (t : FreeMagma S) (r : R) (ht : P.IsWordDefined a t)
    (h : P.IsPolyDefined a (MonoidAlgebra.single t r) := isPolyDefined_single ht) :
    P.evalPoly a (MonoidAlgebra.single t r) h = r • (P.evalWord a t).get ht := by
  have hdef : ∀ u ∈ ({t} : Finset (FreeMagma S)), P.IsWordDefined a u := fun u hu ↦ by
    rwa [Finset.mem_singleton.mp hu]
  rw [evalPoly_eq_sum_of_subset h Finsupp.support_single_subset hdef]
  have hsing : ({t} : Finset (FreeMagma S)).attach = {⟨t, Finset.mem_singleton_self t⟩} := by
    ext ⟨x, hx⟩; simp [Finset.mem_singleton.mp hx]
  rw [hsing, Finset.sum_singleton]; simp

@[simp] theorem isPolyDefined_of (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P) (s : S) :
    P.IsPolyDefined a (FreeNonUnitalNonAssocAlgebra.of R s) :=
  isPolyDefined_single (P.isWordDefined_of a s)

@[simp, grind =] theorem evalPoly_of (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P) (s : S)
    (h : P.IsPolyDefined a (FreeNonUnitalNonAssocAlgebra.of R s)) :
    P.evalPoly a (FreeNonUnitalNonAssocAlgebra.of R s) h = a s := by
  change P.evalPoly a (MonoidAlgebra.single (FreeMagma.of s) 1) h = a s
  rw [evalPoly_single P a (FreeMagma.of s) 1 (P.isWordDefined_of a s) h]; simp

theorem isPolyDefined_add {P : PartialAlgebra.{u, v} R} {S : Type*} {a : S → P}
    {p q : FreeNonUnitalNonAssocAlgebra R S}
    (hp : P.IsPolyDefined a p) (hq : P.IsPolyDefined a q) : P.IsPolyDefined a (p + q) := by
  classical
  intro t ht; exact (Finset.mem_union.mp (Finsupp.support_add ht)).elim (hp t) (hq t)

theorem evalPoly_add (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (p q : FreeNonUnitalNonAssocAlgebra R S)
    (hp : P.IsPolyDefined a p) (hq : P.IsPolyDefined a q)
    (hpq : P.IsPolyDefined a (p + q) := isPolyDefined_add hp hq) :
    P.evalPoly a (p + q) hpq = P.evalPoly a p hp + P.evalPoly a q hq := by
  classical
  let s : Finset (FreeMagma S) := p.coeff.support ∪ q.coeff.support
  have hdef : ∀ t ∈ s, P.IsWordDefined a t := fun t ht ↦
    (Finset.mem_union.mp ht).elim (hp t) (hq t)
  rw [evalPoly_eq_sum_of_subset hpq Finsupp.support_add hdef,
    evalPoly_eq_sum_of_subset hp Finset.subset_union_left hdef,
    evalPoly_eq_sum_of_subset hq Finset.subset_union_right hdef, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [add_smul]

theorem isPolyDefined_smul {P : PartialAlgebra.{u, v} R} {S : Type*} {a : S → P}
    (r : R) {p : FreeNonUnitalNonAssocAlgebra R S} (hp : P.IsPolyDefined a p) :
    P.IsPolyDefined a (r • p) := fun t ht ↦ hp t (Finsupp.support_smul ht)

theorem evalPoly_smul (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (r : R) (p : FreeNonUnitalNonAssocAlgebra R S)
    (hp : P.IsPolyDefined a p) (hrp : P.IsPolyDefined a (r • p) := isPolyDefined_smul r hp) :
    P.evalPoly a (r • p) hrp = r • P.evalPoly a p hp := by
  rw [evalPoly_eq_sum_of_subset hrp Finsupp.support_smul hp, evalPoly_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [smul_smul]

theorem isPolyDefined_neg {P : PartialAlgebra.{u, v} R} {S : Type*} {a : S → P}
    {p : FreeNonUnitalNonAssocAlgebra R S} (hp : P.IsPolyDefined a p) :
    P.IsPolyDefined a (-p) := by
  intro t ht; rw [MonoidAlgebra.coeff_neg, Finsupp.support_neg] at ht; exact hp t ht

theorem evalPoly_neg (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (p : FreeNonUnitalNonAssocAlgebra R S)
    (hp : P.IsPolyDefined a p) (hnp : P.IsPolyDefined a (-p) := isPolyDefined_neg hp) :
    P.evalPoly a (-p) hnp = -P.evalPoly a p hp := by
  have hsub : (-p).coeff.support ⊆ p.coeff.support := by
    rw [MonoidAlgebra.coeff_neg, Finsupp.support_neg]
  rw [evalPoly_eq_sum_of_subset hnp hsub hp, evalPoly_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by simp

theorem isPolyDefined_sub {P : PartialAlgebra.{u, v} R} {S : Type*} {a : S → P}
    {p q : FreeNonUnitalNonAssocAlgebra R S}
    (hp : P.IsPolyDefined a p) (hq : P.IsPolyDefined a q) : P.IsPolyDefined a (p - q) := by
  rw [sub_eq_add_neg]; exact isPolyDefined_add hp (isPolyDefined_neg hq)

theorem evalPoly_sub (P : PartialAlgebra.{u, v} R) {S : Type*} (a : S → P)
    (p q : FreeNonUnitalNonAssocAlgebra R S)
    (hp : P.IsPolyDefined a p) (hq : P.IsPolyDefined a q)
    (hpq : P.IsPolyDefined a (p - q) := isPolyDefined_sub hp hq) :
    P.evalPoly a (p - q) hpq = P.evalPoly a p hp - P.evalPoly a q hq := by
  rw [evalPoly_congr rfl (sub_eq_add_neg p q) hpq (isPolyDefined_add hp (isPolyDefined_neg hq)),
    evalPoly_add P a p (-q) hp (isPolyDefined_neg hq), evalPoly_neg P a q hq, sub_eq_add_neg]

end Evaluation

end PartialAlgebra

theorem PartialAlgHom.map_isPolyDefined {R : Type u} [CommRing R] {P : PartialAlgebra.{u, v} R}
    {Q : PartialAlgebra.{u, w} R} (f : PartialAlgHom P Q) {S : Type*} {a : S → P}
    {p : FreeNonUnitalNonAssocAlgebra R S} (h : P.IsPolyDefined a p) :
    Q.IsPolyDefined (f ∘ a) p := fun t ht ↦ f.map_isWordDefined (h t ht)

/-- Partial algebra homomorphisms preserve partial polynomial evaluation whenever defined. -/
theorem PartialAlgHom.map_evalPoly {R : Type u} [CommRing R] {P : PartialAlgebra.{u, v} R}
    {Q : PartialAlgebra.{u, w} R} (f : PartialAlgHom P Q) {S : Type*} (a : S → P)
    (p : FreeNonUnitalNonAssocAlgebra R S) (h : P.IsPolyDefined a p) :
    f (P.evalPoly a p h) = Q.evalPoly (f ∘ a) p (f.map_isPolyDefined h) := by
  rw [PartialAlgebra.evalPoly_def, PartialAlgebra.evalPoly_def, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul]
  congr 1
  exact (Option.get_of_eq_some (f.map_isPolyDefined h t.1 t.2)
    (f.map_evalWord a (Option.some_get (h t.1 t.2)).symm)).symm

/-- Satisfaction of a partial polynomial identity is invariant under partial algebra isomorphism. -/
theorem PartialAlgEquiv.satisfiesPartialIdentity_iff {R : Type u} [CommRing R]
    {P : PartialAlgebra.{u, v} R} {Q : PartialAlgebra.{u, w} R} (e : PartialAlgEquiv P Q)
    {S : Type*} (p : FreeNonUnitalNonAssocAlgebra R S) :
    P.SatisfiesPartialIdentity p ↔ Q.SatisfiesPartialIdentity p := by
  constructor
  · intro hP b hb
    have ha : P.IsPolyDefined (e.symm ∘ b) p := e.symm.toPartialAlgHom.map_isPolyDefined hb
    have hcomp : e.toPartialAlgHom ∘ (e.symm ∘ b) = b := funext fun s ↦ e.apply_symm_apply (b s)
    have hmap := e.toPartialAlgHom.map_evalPoly (e.symm ∘ b) p ha
    rw [PartialAlgebra.evalPoly_congr hcomp rfl _ hb] at hmap
    rw [← hmap, hP (e.symm ∘ b) ha, map_zero]
  · intro hQ a ha
    have h0 := hQ (e.toPartialAlgHom ∘ a) (e.toPartialAlgHom.map_isPolyDefined ha)
    rw [← e.toPartialAlgHom.map_evalPoly a p ha] at h0
    exact e.injective (by simpa [PartialAlgEquiv.toPartialAlgHom_apply] using h0)

namespace PartialAlgebra

section Evaluation

variable {R : Type u} [CommRing R]

/-! #### Explicit ternary monomials and standard partial identities -/

/-- The right-associated ternary word `x(yz)` in `FreeMagma (Fin 3)`. -/
def rightAssocWord : FreeMagma (Fin 3) :=
  FreeMagma.of 0 * (FreeMagma.of 1 * FreeMagma.of 2)

/-- The left-associated ternary word `(xy)z` in `FreeMagma (Fin 3)`. -/
def leftAssocWord : FreeMagma (Fin 3) :=
  (FreeMagma.of 0 * FreeMagma.of 1) * FreeMagma.of 2

theorem rightAssocWord_ne_leftAssocWord : rightAssocWord ≠ leftAssocWord := fun h ↦ by cases h

/-- The monomial `x(yz)` is defined at `(x, y, z)` iff `y ⊗ z ∈ D` and `x ⊗ μ(y ⊗ z) ∈ D`. -/
theorem isWordDefined_rightAssoc_iff (P : PartialAlgebra.{u, v} R) (x y z : P) :
    P.IsWordDefined ![x, y, z] rightAssocWord ↔
      ∃ hyz : P.IsDefined y z, P.IsDefined x (P.pmul y z hyz) := by
  unfold rightAssocWord; rw [isWordDefined_mul_iff]
  constructor
  · rintro ⟨_, hyz_w, hxyz⟩
    obtain ⟨_, _, hyz⟩ := (isWordDefined_mul_iff P ![x, y, z] (.of 1) (.of 2)).mp hyz_w
    have hyz' : P.IsDefined y z := hyz
    refine ⟨hyz', ?_⟩
    have hval := evalWord_mul_get P ![x, y, z] hyz_w
      (P.isWordDefined_of _ 1) (P.isWordDefined_of _ 2) hyz'
    simpa [hval] using hxyz
  · rintro ⟨hyz, hxyz⟩
    have hyz_w : P.IsWordDefined ![x, y, z] (FreeMagma.of 1 * FreeMagma.of 2) :=
      (isWordDefined_mul_iff P ![x, y, z] (.of 1) (.of 2)).mpr
        ⟨P.isWordDefined_of _ 1, P.isWordDefined_of _ 2, hyz⟩
    refine ⟨P.isWordDefined_of _ 0, hyz_w, ?_⟩
    have hval := evalWord_mul_get P ![x, y, z] hyz_w
      (P.isWordDefined_of _ 1) (P.isWordDefined_of _ 2) hyz
    simpa [hval] using hxyz

/-- Evaluation formula for the right-associated monomial `x(yz)`. -/
theorem evalWord_rightAssoc (P : PartialAlgebra.{u, v} R) (x y z : P)
    (hyz : P.IsDefined y z) (hxyz : P.IsDefined x (P.pmul y z hyz)) :
    P.evalWord ![x, y, z] rightAssocWord = some (P.pmul x (P.pmul y z hyz) hxyz) := by
  unfold rightAssocWord
  have h₁ : P.evalWord ![x, y, z] (FreeMagma.of 1 * FreeMagma.of 2) = some (P.pmul y z hyz) :=
    evalWord_mul_of_defined P ![x, y, z] (P.evalWord_of _ 1) (P.evalWord_of _ 2) hyz
  exact evalWord_mul_of_defined P ![x, y, z] (P.evalWord_of _ 0) h₁ hxyz

/-- The monomial `(xy)z` is defined at `(x, y, z)` iff `x ⊗ y ∈ D` and `μ(x ⊗ y) ⊗ z ∈ D`. -/
theorem isWordDefined_leftAssoc_iff (P : PartialAlgebra.{u, v} R) (x y z : P) :
    P.IsWordDefined ![x, y, z] leftAssocWord ↔
      ∃ hxy : P.IsDefined x y, P.IsDefined (P.pmul x y hxy) z := by
  unfold leftAssocWord; rw [isWordDefined_mul_iff]
  constructor
  · rintro ⟨hxy_w, _, hxyz⟩
    obtain ⟨_, _, hxy⟩ := (isWordDefined_mul_iff P ![x, y, z] (.of 0) (.of 1)).mp hxy_w
    have hxy' : P.IsDefined x y := hxy
    refine ⟨hxy', ?_⟩
    have hval := evalWord_mul_get P ![x, y, z] hxy_w
      (P.isWordDefined_of _ 0) (P.isWordDefined_of _ 1) hxy'
    simpa [hval] using hxyz
  · rintro ⟨hxy, hxyz⟩
    have hxy_w : P.IsWordDefined ![x, y, z] (FreeMagma.of 0 * FreeMagma.of 1) :=
      (isWordDefined_mul_iff P ![x, y, z] (.of 0) (.of 1)).mpr
        ⟨P.isWordDefined_of _ 0, P.isWordDefined_of _ 1, hxy⟩
    refine ⟨hxy_w, P.isWordDefined_of _ 2, ?_⟩
    have hval := evalWord_mul_get P ![x, y, z] hxy_w
      (P.isWordDefined_of _ 0) (P.isWordDefined_of _ 1) hxy
    simpa [hval] using hxyz

/-- Evaluation formula for the left-associated monomial `(xy)z`. -/
theorem evalWord_leftAssoc (P : PartialAlgebra.{u, v} R) (x y z : P)
    (hxy : P.IsDefined x y) (hxyz : P.IsDefined (P.pmul x y hxy) z) :
    P.evalWord ![x, y, z] leftAssocWord = some (P.pmul (P.pmul x y hxy) z hxyz) := by
  unfold leftAssocWord
  have h₁ : P.evalWord ![x, y, z] (FreeMagma.of 0 * FreeMagma.of 1) = some (P.pmul x y hxy) :=
    evalWord_mul_of_defined P ![x, y, z] (P.evalWord_of _ 0) (P.evalWord_of _ 1) hxy
  exact evalWord_mul_of_defined P ![x, y, z] h₁ (P.evalWord_of _ 2) hxyz

/-- A partial algebra `P` is *partial associative* if `x(yz) = (xy)z` whenever both sides are
defined. -/
def IsPartialAssociative (P : PartialAlgebra.{u, v} R) : Prop :=
  ∀ (x y z : P) (hyz : P.IsDefined y z) (hxyz : P.IsDefined x (P.pmul y z hyz))
    (hxy : P.IsDefined x y) (hxy_z : P.IsDefined (P.pmul x y hxy) z),
    P.pmul x (P.pmul y z hyz) hxyz = P.pmul (P.pmul x y hxy) z hxy_z

/-- A partial algebra `P` is *partial commutative* if `xy = yx` whenever both products are
defined. -/
def IsPartialCommutative (P : PartialAlgebra.{u, v} R) : Prop :=
  ∀ (x y : P) (hxy : P.IsDefined x y) (hyx : P.IsDefined y x),
    P.pmul x y hxy = P.pmul y x hyx

/-- A partial algebra `P` is *partial anticommutative* if `xy = -yx` whenever both products are
defined. -/
def IsPartialAntiCommutative (P : PartialAlgebra.{u, v} R) : Prop :=
  ∀ (x y : P) (hxy : P.IsDefined x y) (hyx : P.IsDefined y x),
    P.pmul x y hxy = -P.pmul y x hyx

variable (R) in
/-- The associator polynomial `x(yz) - (xy)z` in `FreeNonUnitalNonAssocAlgebra R (Fin 3)`. -/
noncomputable def associatorPoly : FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
  FreeNonUnitalNonAssocAlgebra.of R 0 *
      (FreeNonUnitalNonAssocAlgebra.of R 1 * FreeNonUnitalNonAssocAlgebra.of R 2) -
    (FreeNonUnitalNonAssocAlgebra.of R 0 * FreeNonUnitalNonAssocAlgebra.of R 1) *
      FreeNonUnitalNonAssocAlgebra.of R 2

variable (R) in
/-- The commutator polynomial `xy - yx` in `FreeNonUnitalNonAssocAlgebra R (Fin 2)`. -/
noncomputable def commutatorPoly : FreeNonUnitalNonAssocAlgebra R (Fin 2) :=
  FreeNonUnitalNonAssocAlgebra.of R 0 * FreeNonUnitalNonAssocAlgebra.of R 1 -
    FreeNonUnitalNonAssocAlgebra.of R 1 * FreeNonUnitalNonAssocAlgebra.of R 0

variable (R) in
/-- The anticommutator polynomial `xy + yx` in `FreeNonUnitalNonAssocAlgebra R (Fin 2)`. -/
noncomputable def antiCommutatorPoly : FreeNonUnitalNonAssocAlgebra R (Fin 2) :=
  FreeNonUnitalNonAssocAlgebra.of R 0 * FreeNonUnitalNonAssocAlgebra.of R 1 +
    FreeNonUnitalNonAssocAlgebra.of R 1 * FreeNonUnitalNonAssocAlgebra.of R 0

private theorem satisfiesPartialIdentity_single_add_single_iff (P : PartialAlgebra.{u, v} R)
    {S : Type*} {t₁ t₂ : FreeMagma S} (hne : t₁ ≠ t₂) {c : R} (hc : IsUnit c) :
    P.SatisfiesPartialIdentity
        (MonoidAlgebra.single t₁ (1 : R) + MonoidAlgebra.single t₂ c) ↔
      ∀ (a : S → P) (h₁ : P.IsWordDefined a t₁) (h₂ : P.IsWordDefined a t₂),
        (P.evalWord a t₁).get h₁ + c • (P.evalWord a t₂).get h₂ = 0 := by
  by_cases hR : Nontrivial R
  · have hmem₁ : t₁ ∈ (MonoidAlgebra.single t₁ (1 : R) + MonoidAlgebra.single t₂ c).coeff.support :=
      by simp [Finsupp.mem_support_iff, hne.symm]
    have hmem₂ : t₂ ∈ (MonoidAlgebra.single t₁ (1 : R) + MonoidAlgebra.single t₂ c).coeff.support :=
      by simp [Finsupp.mem_support_iff, hne, hc.ne_zero]
    constructor
    · intro hsat a h₁ h₂
      have hdef := isPolyDefined_add (isPolyDefined_single (r := (1 : R)) h₁)
        (isPolyDefined_single (r := c) h₂)
      have h0 := hsat a hdef
      rwa [evalPoly_add P a _ _ (isPolyDefined_single h₁) (isPolyDefined_single h₂) hdef,
        evalPoly_single P a t₁ 1 h₁, evalPoly_single P a t₂ c h₂, one_smul] at h0
    · intro h a hdef
      have h₁ : P.IsWordDefined a t₁ := hdef t₁ hmem₁
      have h₂ : P.IsWordDefined a t₂ := hdef t₂ hmem₂
      rw [evalPoly_add P a _ _ (isPolyDefined_single h₁) (isPolyDefined_single h₂) hdef,
        evalPoly_single P a t₁ 1 h₁, evalPoly_single P a t₂ c h₂, one_smul, h a h₁ h₂]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have : Subsingleton P := Module.subsingleton R P
    exact ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- A partial algebra is partial associative if and only if it satisfies the partial polynomial
identity `x(yz) - (xy)z = 0`. -/
theorem isPartialAssociative_iff_satisfiesPartialIdentity (P : PartialAlgebra.{u, v} R) :
    P.IsPartialAssociative ↔ P.SatisfiesPartialIdentity (associatorPoly R) := by
  have heq : associatorPoly R =
      MonoidAlgebra.single rightAssocWord (1 : R) + MonoidAlgebra.single leftAssocWord (-1) := by
    simp [associatorPoly, rightAssocWord, leftAssocWord, FreeNonUnitalNonAssocAlgebra.of,
      MonoidAlgebra.ofMagma_apply, MonoidAlgebra.single_mul_single, sub_eq_add_neg]
  rw [heq, satisfiesPartialIdentity_single_add_single_iff P rightAssocWord_ne_leftAssocWord
    isUnit_one.neg]
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro hassoc a hR hL
    have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
    obtain ⟨hyz, hxyz⟩ := (isWordDefined_rightAssoc_iff P (a 0) (a 1) (a 2)).mp (ha ▸ hR)
    obtain ⟨hxy, hxy_z⟩ := (isWordDefined_leftAssoc_iff P (a 0) (a 1) (a 2)).mp (ha ▸ hL)
    rw [Option.get_of_eq_some hR (ha.symm ▸ evalWord_rightAssoc P (a 0) (a 1) (a 2) hyz hxyz),
      Option.get_of_eq_some hL (ha.symm ▸ evalWord_leftAssoc P (a 0) (a 1) (a 2) hxy hxy_z)]
    exact hassoc (a 0) (a 1) (a 2) hyz hxyz hxy hxy_z
  · intro h x y z hyz hxyz hxy hxy_z
    have hR := (isWordDefined_rightAssoc_iff P x y z).mpr ⟨hyz, hxyz⟩
    have hL := (isWordDefined_leftAssoc_iff P x y z).mpr ⟨hxy, hxy_z⟩
    have hval := h ![x, y, z] hR hL
    rwa [Option.get_of_eq_some hR (evalWord_rightAssoc P x y z hyz hxyz),
      Option.get_of_eq_some hL (evalWord_leftAssoc P x y z hxy hxy_z)] at hval

private theorem binWord_ne_swap :
    (FreeMagma.of (0 : Fin 2) * FreeMagma.of 1) ≠ FreeMagma.of 1 * FreeMagma.of 0 := by
  intro h; cases h

private theorem binary_eval_iff (P : PartialAlgebra.{u, v} R) (rel : P → P → Prop) :
    (∀ (x y : P) (hxy : P.IsDefined x y) (hyx : P.IsDefined y x),
        rel (P.pmul x y hxy) (P.pmul y x hyx)) ↔
      ∀ (a : Fin 2 → P) (h₁ : P.IsWordDefined a (FreeMagma.of 0 * FreeMagma.of 1))
        (h₂ : P.IsWordDefined a (FreeMagma.of 1 * FreeMagma.of 0)),
        rel ((P.evalWord a (FreeMagma.of 0 * FreeMagma.of 1)).get h₁)
          ((P.evalWord a (FreeMagma.of 1 * FreeMagma.of 0)).get h₂) := by
  constructor
  · intro hrel a h₁ h₂
    obtain ⟨_, _, hxy⟩ := (isWordDefined_mul_iff P a (.of 0) (.of 1)).mp h₁
    obtain ⟨_, _, hyx⟩ := (isWordDefined_mul_iff P a (.of 1) (.of 0)).mp h₂
    rw [evalWord_mul_get P a h₁ (P.isWordDefined_of a 0) (P.isWordDefined_of a 1) hxy,
      evalWord_mul_get P a h₂ (P.isWordDefined_of a 1) (P.isWordDefined_of a 0) hyx]
    exact hrel (a 0) (a 1) hxy hyx
  · intro h x y hxy hyx
    have h₁ : P.IsWordDefined ![x, y] (FreeMagma.of 0 * FreeMagma.of 1) :=
      (isWordDefined_mul_iff P ![x, y] (.of 0) (.of 1)).mpr
        ⟨P.isWordDefined_of _ 0, P.isWordDefined_of _ 1, hxy⟩
    have h₂ : P.IsWordDefined ![x, y] (FreeMagma.of 1 * FreeMagma.of 0) :=
      (isWordDefined_mul_iff P ![x, y] (.of 1) (.of 0)).mpr
        ⟨P.isWordDefined_of _ 1, P.isWordDefined_of _ 0, hyx⟩
    have hval := h ![x, y] h₁ h₂
    rwa [evalWord_mul_get P ![x, y] h₁ (P.isWordDefined_of _ 0) (P.isWordDefined_of _ 1) hxy,
      evalWord_mul_get P ![x, y] h₂ (P.isWordDefined_of _ 1) (P.isWordDefined_of _ 0) hyx] at hval

/-- A partial algebra is partial commutative if and only if it satisfies the partial polynomial
identity `xy - yx = 0`. -/
theorem isPartialCommutative_iff_satisfiesPartialIdentity (P : PartialAlgebra.{u, v} R) :
    P.IsPartialCommutative ↔ P.SatisfiesPartialIdentity (commutatorPoly R) := by
  have heq : commutatorPoly R =
      MonoidAlgebra.single (FreeMagma.of (0 : Fin 2) * FreeMagma.of 1) (1 : R) +
        MonoidAlgebra.single (FreeMagma.of (1 : Fin 2) * FreeMagma.of 0) (-1) := by
    simp [commutatorPoly, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.ofMagma_apply,
      MonoidAlgebra.single_mul_single, sub_eq_add_neg]
  rw [heq, satisfiesPartialIdentity_single_add_single_iff P binWord_ne_swap isUnit_one.neg]
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
  exact binary_eval_iff P (fun u v ↦ u = v)

/-- A partial algebra is partial anticommutative if and only if it satisfies the partial polynomial
identity `xy + yx = 0`. -/
theorem isPartialAntiCommutative_iff_satisfiesPartialIdentity (P : PartialAlgebra.{u, v} R) :
    P.IsPartialAntiCommutative ↔ P.SatisfiesPartialIdentity (antiCommutatorPoly R) := by
  have heq : antiCommutatorPoly R =
      MonoidAlgebra.single (FreeMagma.of (0 : Fin 2) * FreeMagma.of 1) (1 : R) +
        MonoidAlgebra.single (FreeMagma.of (1 : Fin 2) * FreeMagma.of 0) 1 := by
    simp [antiCommutatorPoly, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.ofMagma_apply,
      MonoidAlgebra.single_mul_single]
  rw [heq, satisfiesPartialIdentity_single_add_single_iff P binWord_ne_swap isUnit_one]
  simp only [one_smul, add_eq_zero_iff_eq_neg]
  exact binary_eval_iff P (fun u v ↦ u = -v)

end Evaluation

/-! ### 4. Total algebras, morphisms from total algebras, and bilinear submodules -/

section TotalAndBilinear

variable {R : Type u} [CommRing R]

section OfNonAssoc

variable {A : Type v} [NonUnitalNonAssocRing A] [Module R A]
variable [IsScalarTower R A A] [SMulCommClass R A A]

variable (R A) in
/-- View a non-unital non-associative `R`-algebra `A` as a total partial algebra over `R`, with
domain `⊤` and multiplication induced by `LinearMap.mul' R A`. -/
abbrev ofNonAssoc : PartialAlgebra.{u, v} R :=
  PartialAlgebra.of R A ⊤ ((LinearMap.mul' R A).comp (⊤ : Submodule R (A ⊗[R] A)).subtype)

variable (A) in
/-- The partial algebra `ofNonAssoc R A` associated to a non-associative `R`-algebra is total. -/
theorem ofNonAssoc_isTotal : (ofNonAssoc R A).IsTotal := by rfl

theorem isDefined_ofNonAssoc (x y : A) : (ofNonAssoc R A).IsDefined x y := trivial

theorem pmul_ofNonAssoc (x y : A) (h : (ofNonAssoc R A).IsDefined x y) :
    (ofNonAssoc R A).pmul x y h = x * y := by rfl

theorem evalWord_ofNonAssoc {S : Type*} (a : S → A) (t : FreeMagma S) :
    (ofNonAssoc R A).evalWord a t = some (FreeMagma.lift a t) := by
  induction t with
  | ih1 s => rfl
  | ih2 t₁ t₂ ih₁ ih₂ =>
    rw [evalWord_mul_of_defined (ofNonAssoc R A) a ih₁ ih₂ (isDefined_ofNonAssoc _ _)]
    simp [pmul_ofNonAssoc, map_mul]

theorem isWordDefined_ofNonAssoc {S : Type*} (a : S → A) (t : FreeMagma S) :
    (ofNonAssoc R A).IsWordDefined a t := by
  rw [isWordDefined_def, evalWord_ofNonAssoc]; rfl

theorem isPolyDefined_ofNonAssoc {S : Type*} (a : S → A) (p : FreeNonUnitalNonAssocAlgebra R S) :
    (ofNonAssoc R A).IsPolyDefined a p := fun t _ ↦ isWordDefined_ofNonAssoc a t

/-- In `ofNonAssoc R A`, partial evaluation of any non-associative polynomial coincides with
`FreeNonUnitalNonAssocAlgebra.lift R a`. -/
theorem evalPoly_ofNonAssoc {S : Type*} (a : S → A) (p : FreeNonUnitalNonAssocAlgebra R S)
    (h : (ofNonAssoc R A).IsPolyDefined a p) :
    (ofNonAssoc R A).evalPoly a p h = FreeNonUnitalNonAssocAlgebra.lift R a p := by
  rw [evalPoly_def]
  have hget : ∀ t : {x // x ∈ p.coeff.support},
      ((ofNonAssoc R A).evalWord a t.1).get (h t.1 t.2) = FreeMagma.lift a t.1 := fun t ↦
    Option.get_of_eq_some (h t.1 t.2) (evalWord_ofNonAssoc a t.1)
  simp_rw [hget]
  rw [Finset.sum_attach p.coeff.support (fun t ↦ p.coeff t • FreeMagma.lift a t)]
  change p.coeff.sum (fun t r ↦ r • FreeMagma.lift a t) = _
  simp [FreeNonUnitalNonAssocAlgebra.lift, MonoidAlgebra.liftMagma, Finsupp.sum]

variable (A) in
/-- `ofNonAssoc` sends any zero algebra (`Subsingleton A`) to a zero object of
`PartialAlgebra R`. -/
theorem ofNonAssoc_isZero_of_subsingleton [Subsingleton A] :
    IsZero (ofNonAssoc R A) where
  unique_to Q := ⟨{
    default := 0
    uniq := fun f ↦ by
      apply PartialAlgHom.ext; intro x
      have hx : x = (0 : A) := Subsingleton.elim x 0
      change (ConcreteCategory.hom f) x = (0 : PartialAlgHom _ Q) x
      rw [hx, PartialAlgHom.map_zero_apply, PartialAlgHom.zero_apply]
  }⟩
  unique_from P := ⟨{
    default := 0
    uniq := fun f ↦ by apply PartialAlgHom.ext; intro x; exact Subsingleton.elim _ _
  }⟩

/-- Construct a partial algebra homomorphism `ofNonAssoc R A → P` from a linear map `f : A →ₗ[R] P`
whose images have defined products satisfying `f (b * b') = P.pmul (f b) (f b') _`. -/
def homFromTotal {P : PartialAlgebra.{u, w} R} (f : A →ₗ[R] P)
    (hdef : ∀ b b' : A, P.IsDefined (f b) (f b'))
    (hmul : ∀ b b' : A, f (b * b') = P.pmul (f b) (f b') (hdef b b')) :
    PartialAlgHom (ofNonAssoc R A) P where
  toLinearMap := f
  map_domain' t _ := TensorProduct.inductionOn t
    (fun b b' ↦ by rw [TensorProduct.map_tmul]; exact hdef b b')
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact P.domain.add_mem h₁ h₂)
  map_mul' t := by
    have hmem : ∀ s : A ⊗[R] A, TensorProduct.map f f s ∈ P.domain := fun s ↦
      TensorProduct.inductionOn s
        (fun b b' ↦ by rw [TensorProduct.map_tmul]; exact hdef b b')
        (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact P.domain.add_mem h₁ h₂)
    have hlin : f.comp (LinearMap.mul' R A) =
        P.mul.comp ((TensorProduct.map f f).codRestrict P.domain hmem) :=
      TensorProduct.ext' fun b b' ↦ hmul b b'
    exact LinearMap.congr_fun hlin t.1

@[simp, grind =] theorem homFromTotal_apply {P : PartialAlgebra.{u, w} R} (f : A →ₗ[R] P)
    (hdef : ∀ b b' : A, P.IsDefined (f b) (f b'))
    (hmul : ∀ b b' : A, f (b * b') = P.pmul (f b) (f b') (hdef b b')) (b : A) :
    homFromTotal f hdef hmul b = f b := by rfl

/-- A linear map `f : A →ₗ[R] P` from a non-unital non-associative `R`-algebra `A` to a partial
algebra `P` underlies a partial algebra homomorphism `ofNonAssoc R A → P` if and only if
`P.IsDefined (f b) (f b')` and `f (b * b') = P.pmul (f b) (f b') _` for all `b, b' : A`. -/
theorem exists_homFromTotal_iff {P : PartialAlgebra.{u, w} R} (f : A →ₗ[R] P) :
    (∃ φ : PartialAlgHom (ofNonAssoc R A) P, φ.toLinearMap = f) ↔
      ∃ hdef : ∀ b b' : A, P.IsDefined (f b) (f b'),
        ∀ b b' : A, f (b * b') = P.pmul (f b) (f b') (hdef b b') := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨fun b b' ↦ φ.map_isDefined (isDefined_ofNonAssoc b b'),
      fun b b' ↦ φ.map_pmul b b' (isDefined_ofNonAssoc b b')⟩
  · rintro ⟨hdef, hmul⟩; exact ⟨homFromTotal f hdef hmul, rfl⟩

/-- Non-unital `R`-algebra homomorphisms `A →ₙₐ[R] B` are canonically equivalent to partial
algebra homomorphisms `ofNonAssoc R A → ofNonAssoc R B` (full faithfulness of `ofNonAssoc`). -/
def ofNonAssocHomEquiv {B : Type w} [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] :
    (A →ₙₐ[R] B) ≃ PartialAlgHom (ofNonAssoc R A) (ofNonAssoc R B) where
  toFun f :=
    homFromTotal
      { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
      (fun _ _ ↦ trivial) (fun a a' ↦ map_mul f a a')
  invFun φ :=
    { toFun := φ, map_zero' := φ.map_zero_apply, map_add' := map_add φ, map_smul' := map_smul φ
      map_mul' := fun a a' ↦ φ.map_pmul a a' (isDefined_ofNonAssoc a a') }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem ofNonAssocHomEquiv_apply {B : Type w} [NonUnitalNonAssocRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (f : A →ₙₐ[R] B) (a : A) :
    ofNonAssocHomEquiv f a = f a := by rfl

@[simp, grind =] theorem ofNonAssocHomEquiv_symm_apply {B : Type w} [NonUnitalNonAssocRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (φ : PartialAlgHom (ofNonAssoc R A) (ofNonAssoc R B)) (a : A) :
    ofNonAssocHomEquiv.symm φ a = φ a := by rfl

@[simp] theorem ofNonAssocHomEquiv_id :
    ofNonAssocHomEquiv (NonUnitalAlgHom.id R A) = PartialAlgHom.id (ofNonAssoc R A) := by
  ext; rfl

@[simp] theorem ofNonAssocHomEquiv_comp {B : Type w} {C : Type w'}
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    [NonUnitalNonAssocRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]
    (g : B →ₙₐ[R] C) (f : A →ₙₐ[R] B) :
    ofNonAssocHomEquiv (g.comp f) = (ofNonAssocHomEquiv g).comp (ofNonAssocHomEquiv f) := by
  ext; rfl

end OfNonAssoc

section BilinearSubmodule

variable {Z : Type v} [AddCommGroup Z] [Module R Z]
variable (W : Submodule R Z) (m : W →ₗ[R] W →ₗ[R] Z)

/-- Given an `R`-submodule `W ≤ Z` and an `R`-bilinear map `m : W →ₗ[R] W →ₗ[R] Z` with
linearization `m̃ := TensorProduct.lift m : W ⊗[R] W →ₗ[R] Z`, construct the partial algebra
`(W, m̃⁻¹(W), m̃|_{m̃⁻¹(W)})`. -/
abbrev ofBilinearSubmodule : PartialAlgebra.{u, v} R :=
  PartialAlgebra.of R W (W.comap (TensorProduct.lift m))
    (((TensorProduct.lift m).comp (W.comap (TensorProduct.lift m)).subtype).codRestrict
      W (fun t ↦ t.2))

theorem ofBilinearSubmodule_domain :
    (ofBilinearSubmodule W m).domain = W.comap (TensorProduct.lift m) := rfl

/-- In `ofBilinearSubmodule W m`, the product of `u, v : W` is defined iff `m u v ∈ W`. -/
theorem isDefined_ofBilinearSubmodule_iff (u v : W) :
    (ofBilinearSubmodule W m).IsDefined u v ↔ m u v ∈ W := Iff.rfl

/-- In `ofBilinearSubmodule W m`, whenever `u * v` is defined its value in `Z` is `m u v`. -/
theorem pmul_ofBilinearSubmodule (u v : W) (h : (ofBilinearSubmodule W m).IsDefined u v) :
    ((ofBilinearSubmodule W m).pmul u v h : Z) = m u v := by rfl

theorem pmul_ofBilinearSubmodule_eq (u v : W) (h : (ofBilinearSubmodule W m).IsDefined u v) :
    (ofBilinearSubmodule W m).pmul u v h =
      ⟨m u v, (isDefined_ofBilinearSubmodule_iff W m u v).mp h⟩ := by rfl

/-- Construct a partial algebra homomorphism `ofNonAssoc R B → ofBilinearSubmodule W m` from a
linear map `f : B →ₗ[R] W` satisfying `(f (b * b') : Z) = m (f b) (f b')` for all `b, b' : B`. -/
def homFromTotalOfBilinearSubmodule {B : Type w} [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (f : B →ₗ[R] W)
    (hmul : ∀ b b' : B, (f (b * b') : Z) = m (f b) (f b')) :
    PartialAlgHom (ofNonAssoc R B) (ofBilinearSubmodule W m) :=
  homFromTotal f
    (fun b b' ↦ (isDefined_ofBilinearSubmodule_iff W m (f b) (f b')).mpr
      (hmul b b' ▸ (f (b * b')).2))
    (fun b b' ↦ Subtype.ext (hmul b b'))

@[simp, grind =] theorem homFromTotalOfBilinearSubmodule_apply {B : Type w}
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (f : B →ₗ[R] W) (hmul : ∀ b b' : B, (f (b * b') : Z) = m (f b) (f b')) (b : B) :
    homFromTotalOfBilinearSubmodule W m f hmul b = f b := by rfl

/-- A linear map `f : B →ₗ[R] W` from a non-unital non-associative `R`-algebra `B` to
`ofBilinearSubmodule W m` underlies a partial algebra homomorphism
`ofNonAssoc R B → ofBilinearSubmodule W m` if and only if `(f (b * b') : Z) = m (f b) (f b')` for
all `b, b' : B`. -/
theorem exists_homFromTotal_ofBilinearSubmodule_iff {B : Type w} [NonUnitalNonAssocRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (f : B →ₗ[R] W) :
    (∃ φ : PartialAlgHom (ofNonAssoc R B) (ofBilinearSubmodule W m), φ.toLinearMap = f) ↔
      ∀ b b' : B, (f (b * b') : Z) = m (f b) (f b') := by
  rw [exists_homFromTotal_iff]
  constructor
  · rintro ⟨_, hmul⟩ b b'; exact congrArg Subtype.val (hmul b b')
  · intro hmul
    exact ⟨fun b b' ↦ (isDefined_ofBilinearSubmodule_iff W m (f b) (f b')).mpr
      (hmul b b' ▸ (f (b * b')).2), fun b b' ↦ Subtype.ext (hmul b b')⟩

end BilinearSubmodule

end TotalAndBilinear

/-! ### 5. Nontrivial witnesses -/

section Witnesses

/-- The 1-dimensional subspace `ℚ · (1, 0) ≤ ℚ × ℚ`. -/
def firstAxisSubmodule : Submodule ℚ (ℚ × ℚ) :=
  Submodule.span ℚ {((1 : ℚ), (0 : ℚ))}

/-- The bilinear map `((a, _), (b, _)) ↦ (0, a * b)` from `firstAxisSubmodule` to `ℚ × ℚ`. -/
def firstAxisOutMul : firstAxisSubmodule →ₗ[ℚ] firstAxisSubmodule →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun u v ↦ (0, u.1.1 * v.1.1))
    (fun u₁ u₂ v ↦ by ext <;> simp [add_mul])
    (fun r u v ↦ by ext <;> simp [mul_assoc])
    (fun u v₁ v₂ ↦ by ext <;> simp [mul_add])
    (fun r u v ↦ by ext <;> simp [mul_left_comm])

/-- A genuine non-total nontrivial partial algebra over `ℚ`, constructed via `ofBilinearSubmodule`
on the 1-dimensional subspace `ℚ · (1, 0) ≤ ℚ × ℚ`. -/
abbrev nonTotalWitness : PartialAlgebra.{0, 0} ℚ :=
  ofBilinearSubmodule firstAxisSubmodule firstAxisOutMul

/-- `firstAxisSubmodule` (and hence `nonTotalWitness`) is nontrivial. -/
instance instNontrivialNonTotalWitness : Nontrivial firstAxisSubmodule := by
  refine ⟨⟨((1 : ℚ), 0), Submodule.subset_span (Set.mem_singleton _)⟩, 0, ?_⟩
  intro h; exact one_ne_zero (congrArg (fun u : firstAxisSubmodule ↦ u.1.1) h)

theorem not_isTotal_nonTotalWitness : ¬ nonTotalWitness.IsTotal := by
  intro htot
  let u : firstAxisSubmodule := ⟨((1 : ℚ), 0), Submodule.subset_span (Set.mem_singleton _)⟩
  have hmem : firstAxisOutMul u u ∈ firstAxisSubmodule :=
    (isDefined_ofBilinearSubmodule_iff firstAxisSubmodule firstAxisOutMul u u).mp
      (htot.isDefined u u)
  unfold firstAxisSubmodule at hmem
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h2 : (c • ((1 : ℚ), (0 : ℚ))).2 = (0, (1 : ℚ) * 1).2 := congrArg Prod.snd hc
  simp at h2

/-- Bilinear multiplication `(a₁, b₁) * (a₂, b₂) = (a₁ * b₂, a₁ * a₂)` on `ℚ × ℚ`. -/
def nonAssocWitnessMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ (x.1 * y.2, x.1 * y.1))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun r x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun r x y ↦ by ext <;> simp [mul_left_comm])

/-- A total, nontrivial partial algebra on `ℚ × ℚ` with multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ * b₂, a₁ * a₂)`, witnessing failure of partial associativity, partial
commutativity, and partial anticommutativity. -/
def nonAssocWitness : PartialAlgebra.{0, 0} ℚ :=
  PartialAlgebra.of ℚ (ℚ × ℚ) ⊤
    ((TensorProduct.lift nonAssocWitnessMul).comp
      (⊤ : Submodule ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))).subtype)

/-- `nonAssocWitness` is nontrivial. -/
instance instNontrivialNonAssocWitness : Nontrivial nonAssocWitness :=
  inferInstanceAs (Nontrivial (ℚ × ℚ))

theorem isTotal_nonAssocWitness : nonAssocWitness.IsTotal := by rfl

theorem not_isPartialAssociative_nonAssocWitness : ¬ nonAssocWitness.IsPartialAssociative := by
  intro hassoc
  have h := hassoc ((1 : ℚ), 0) (0, 1) (0, 1) trivial trivial trivial trivial
  change ((1 : ℚ) * ((0 : ℚ) * 0), (1 : ℚ) * ((0 : ℚ) * 1)) =
    (((1 : ℚ) * 1) * 1, ((1 : ℚ) * 1) * 0) at h
  simp at h

theorem not_isPartialCommutative_nonAssocWitness : ¬ nonAssocWitness.IsPartialCommutative := by
  intro hcomm
  have h := hcomm ((1 : ℚ), 0) (0, 1) trivial trivial
  change ((1 : ℚ) * 1, (1 : ℚ) * 0) = ((0 : ℚ) * 0, (0 : ℚ) * 1) at h
  simp at h

theorem not_isPartialAntiCommutative_nonAssocWitness :
    ¬ nonAssocWitness.IsPartialAntiCommutative := by
  intro hanti
  have h := hanti ((1 : ℚ), 0) (0, 1) trivial trivial
  change ((1 : ℚ) * 1, (1 : ℚ) * 0) = -((0 : ℚ) * 0, (0 : ℚ) * 1) at h
  simp at h

/-- Skew-symmetric bilinear multiplication `(a₁, b₁) * (a₂, b₂) = (a₁ * b₂ - b₁ * a₂, 0)` on
`ℚ × ℚ`. -/
def antiCommWitnessMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ (x.1 * y.2 - x.2 * y.1, 0))
    (fun x₁ x₂ y ↦ by ext <;> simp; ring)
    (fun r x y ↦ by ext <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext <;> simp; ring)
    (fun r x y ↦ by ext <;> simp; ring)

/-- A total, nontrivial partial algebra on `ℚ × ℚ` with skew-symmetric multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ * b₂ - b₁ * a₂, 0)`, witnessing partial anticommutativity. -/
def antiCommWitness : PartialAlgebra.{0, 0} ℚ :=
  PartialAlgebra.of ℚ (ℚ × ℚ) ⊤
    ((TensorProduct.lift antiCommWitnessMul).comp
      (⊤ : Submodule ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))).subtype)

/-- `antiCommWitness` is nontrivial. -/
instance instNontrivialAntiCommWitness : Nontrivial antiCommWitness :=
  inferInstanceAs (Nontrivial (ℚ × ℚ))

theorem isPartialAntiCommutative_antiCommWitness : antiCommWitness.IsPartialAntiCommutative := by
  intro x y _ _
  change ((x : ℚ × ℚ).1 * (y : ℚ × ℚ).2 - (x : ℚ × ℚ).2 * (y : ℚ × ℚ).1, (0 : ℚ)) =
    -((y : ℚ × ℚ).1 * (x : ℚ × ℚ).2 - (y : ℚ × ℚ).2 * (x : ℚ × ℚ).1, (0 : ℚ))
  ext <;> simp; ring

/-- Non-vacuity and non-tautology of `IsTotal` on nontrivial partial algebras over `ℚ`. -/
theorem isTotal_nonvacuous_and_nontautological :
    (∃ P : PartialAlgebra.{0, 0} ℚ, Nontrivial P ∧ P.IsTotal) ∧
      (∃ P : PartialAlgebra.{0, 0} ℚ, Nontrivial P ∧ ¬ P.IsTotal) :=
  ⟨⟨ofNonAssoc ℚ ℚ, inferInstance, ofNonAssoc_isTotal ℚ⟩,
    ⟨nonTotalWitness, inferInstance, not_isTotal_nonTotalWitness⟩⟩

/-- Non-vacuity and non-tautology of `IsPartialAssociative` on nontrivial partial algebras over
`ℚ`. -/
theorem isPartialAssociative_nonvacuous_and_nontautological :
    (∃ P : PartialAlgebra.{0, 0} ℚ, Nontrivial P ∧ P.IsPartialAssociative) ∧
      (∃ P : PartialAlgebra.{0, 0} ℚ, Nontrivial P ∧ ¬ P.IsPartialAssociative) := by
  refine ⟨⟨ofNonAssoc ℚ ℚ, inferInstance, ?_⟩,
    ⟨nonAssocWitness, inferInstance, not_isPartialAssociative_nonAssocWitness⟩⟩
  intro x y z _ _ _ _
  exact (mul_assoc x y z).symm

/-- Non-vacuity and non-tautology of `IsPartialCommutative` and `IsPartialAntiCommutative` on
nontrivial partial algebras over `ℚ`. -/
private theorem isPartialCommutative_and_antiCommutative_witnesses :
    (∃ P : PartialAlgebra.{0, 0} ℚ, Nontrivial P ∧ P.IsPartialCommutative) ∧
      (∃ P : PartialAlgebra.{0, 0} ℚ, Nontrivial P ∧ ¬ P.IsPartialCommutative) ∧
      (∃ P : PartialAlgebra.{0, 0} ℚ, Nontrivial P ∧ P.IsPartialAntiCommutative) ∧
      (∃ P : PartialAlgebra.{0, 0} ℚ, Nontrivial P ∧ ¬ P.IsPartialAntiCommutative) := by
  refine ⟨⟨ofNonAssoc ℚ ℚ, inferInstance, fun x y _ _ ↦ mul_comm x y⟩,
    ⟨nonAssocWitness, inferInstance, not_isPartialCommutative_nonAssocWitness⟩,
    ⟨antiCommWitness, inferInstance, isPartialAntiCommutative_antiCommWitness⟩,
    ⟨nonAssocWitness, inferInstance, not_isPartialAntiCommutative_nonAssocWitness⟩⟩

end Witnesses

end PartialAlgebra

end PaperLib
