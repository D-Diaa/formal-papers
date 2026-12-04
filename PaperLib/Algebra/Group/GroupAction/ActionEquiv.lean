/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.GroupAction.FinitarySign
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import TauCeti.Algebra.GroupAction.AlgHom
public import TauCeti.Algebra.GroupAction.PermutationRepresentation
public import TauCeti.Algebra.GroupAction.TypeTags

import Mathlib.Algebra.Algebra.Prod
import TauCeti.Algebra.GroupAction.Equiv
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Equivariant Algebraic Equivalences, Type-Tag Duality, and Postcomposition Actions

This module develops bundled semilinear equivariant bijections and algebraic equivalences along
maps or homomorphisms of the acting carriers, fixed-point and orbit-space transport, additive–
multiplicative type-tag equivalence duality, commuting bivariant automorphism actions on
`K`-algebra homomorphisms `A →ₐ[K] B`, and enumeration-independent invariants of
`Equiv.permutationRepresentation`. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.AddActionSemiEquiv`, `PaperLib.MulActionSemiEquiv`: bundled `φ`-equivariant bijections
  (`refl`, `trans`, `symm`, `symmId`, `ofBijective`, `fixedPointsEquiv`, `orbitRelQuotientEquiv`).
* `PaperLib.MulDistribMulActionEquiv`, `PaperLib.DistribMulActionEquiv`,
  `PaperLib.MulSemiringActionEquiv`: bundled `φ`-equivariant multiplicative, additive, and
  semiring equivalences (`refl`, `trans`, `symm`, `symmId`, `ofBijective`, fixed-point transport).
* `PaperLib.DistribMulActionHom.toMultiplicative`,
  `PaperLib.MulDistribMulActionEquiv.toAdditive`, `PaperLib.DistribMulActionEquiv.ofAdditive`,
  `PaperLib.DistribMulActionEquiv.toMultiplicative`,
  `PaperLib.MulDistribMulActionEquiv.ofMultiplicative`, `toAdditiveEquiv`,
  `toMultiplicativeEquiv`, `PaperLib.FixedPoints.additiveSubmonoidEquiv`,
  `PaperLib.FixedPoints.additiveSubgroupEquiv`,
  `PaperLib.FixedPoints.multiplicativeAddSubmonoidEquiv`,
  `PaperLib.FixedPoints.multiplicativeAddSubgroupEquiv`: additive–multiplicative tag duality.
* `PaperLib.AlgEquiv.mulActionOpAlgHom`, `PaperLib.AlgEquiv.smulCommClassAlgHom`,
  `PaperLib.AlgEquiv.algHomDoubleOrbitComm`: commuting bivariant automorphism actions on
  `A →ₐ[K] B` and double-orbit bijection.
* `PaperLib.Equiv.fixedByPermutationRepresentationEquiv`,
  `PaperLib.Equiv.movedByPermutationRepresentationEquiv`,
  `PaperLib.Equiv.permutationRepresentationSemiEquiv`,
  `PaperLib.Equiv.orbitQuotientPermutationRepresentationRangeEquiv`,
  `PaperLib.Equiv.orbitQuotientPermutationRepresentationEquiv`: enumeration-independent bijections
  induced by `Equiv.permutationRepresentation`.

## Main results

* `PaperLib.MulActionSemiEquiv.mem_fixedPoints_iff`, `fixedPointsSubmonoidEquiv`,
  `fixedPointsAddSubmonoidEquiv`, `fixedPointsSubsemiringEquiv`: fixed-point subobject transport.
* `PaperLib.MulDistribMulActionEquiv.toAdditive_{refl,trans,symm}`,
  `PaperLib.DistribMulActionEquiv.toMultiplicative_{refl,trans,symm}`: tag-duality functoriality.
* `PaperLib.AlgEquiv.stabilizer_op_algHom_eq_bot_of_injective`,
  `PaperLib.AlgEquiv.stabilizer_algHom_eq_bot_of_surjective`,
  `PaperLib.AlgEquiv.faithfulSMul_algHom_of_adjoin_eq_top`: trivial stabilizers and faithfulness.
* `PaperLib.Equiv.natCard_fixedBy_permutationRepresentation`,
  `PaperLib.Equiv.natCard_orbitQuotient_permutationRepresentation_range`,
  `PaperLib.Equiv.natCard_orbitQuotient_permutationRepresentation`,
  `PaperLib.Equiv.mem_finitary_permutationRepresentation_iff`,
  `PaperLib.Equiv.finitarySign_permutationRepresentation`,
  `PaperLib.Equiv.sign_permutationRepresentation`: cardinality, finite-support, and sign
  invariants of permutation representations.

## References

* [H. Wielandt, *Finite Permutation Groups*][Wielandt-1964] (1964), Academic Press, New York,
  Chapter I, §§1–3, ISBN 978-0-12-749650-4.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Chapter
  I, §5, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Chapter I, §§1–5; Chapter
  VI, §§1–2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J.-P. Serre, *Topics in Galois Theory*][serre-galois] (2008), A K Peters, Ltd., Wellesley, MA,
  Chapters 1–2, ISBN 978-1-56881-412-4, MR2363329.

## Tags

group action, equivariant equivalence, type tags, algebra automorphism, permutation representation,
finitary sign
-/

public section

namespace PaperLib

/-! ### 1. Bundled semilinear equivariant bijections -/

section SemiEquiv

@[to_additive]
private lemma inv_map_smul_aux {M N X Y : Type*} [SMul M X] [SMul N Y] (φ : M ≃ N)
    (e : X ≃ Y) (he : ∀ (m : M) (x : X), e (m • x) = φ m • e x) (n : N) (y : Y) :
    e.symm (n • y) = φ.symm n • e.symm y :=
  e.injective <| (e.apply_symm_apply (n • y)).trans <|
    (congrArg (n • ·) (e.apply_symm_apply y)).symm.trans <|
      (congrArg (· • e (e.symm y)) (φ.apply_symm_apply n)).symm.trans
        (he (φ.symm n) (e.symm y)).symm

/-- Bundled `φ`-equivariant bijection `X ≃ Y` for additive actions of `M` on `X` and `N` on `Y`,
satisfying `e (m +ᵥ x) = φ m +ᵥ e x`. -/
structure AddActionSemiEquiv {M N : Type*} (φ : M → N) (X Y : Type*) [VAdd M X] [VAdd N Y]
    extends X ≃ Y where
  /-- Compatibility with the additive actions along `φ`. -/
  map_vadd' : ∀ (m : M) (x : X), toFun (m +ᵥ x) = φ m +ᵥ toFun x

/-- Bundled `φ`-equivariant bijection `X ≃ Y` for multiplicative actions of `M` on `X` and `N` on
`Y`, satisfying `e (m • x) = φ m • e x`. -/
@[to_additive]
structure MulActionSemiEquiv {M N : Type*} (φ : M → N) (X Y : Type*) [SMul M X] [SMul N Y]
    extends X ≃ Y where
  /-- Compatibility with the scalar actions along `φ`. -/
  map_smul' : ∀ (m : M) (x : X), toFun (m • x) = φ m • toFun x

/-- Reinterpret a bundled `φ`-equivariant additive bijection as an `Equiv`. -/
add_decl_doc AddActionSemiEquiv.toEquiv

/-- Reinterpret a bundled `φ`-equivariant bijection as an `Equiv`. -/
add_decl_doc MulActionSemiEquiv.toEquiv

namespace MulActionSemiEquiv

section SMul

variable {M N P X Y Z : Type*} [SMul M X] [SMul N Y] [SMul P Z]

/-- Reinterpret a `MulActionSemiEquiv` as a `MulActionHom`. -/
@[to_additive /-- Reinterpret an `AddActionSemiEquiv` as an `AddActionHom`. -/]
def toMulActionHom {φ : M → N} (e : MulActionSemiEquiv φ X Y) : X →ₑ[φ] Y :=
  ⟨e.toEquiv, e.map_smul'⟩

/-- `EquivLike` instance for `MulActionSemiEquiv`. -/
@[to_additive /-- `EquivLike` instance for `AddActionSemiEquiv`. -/]
instance instEquivLike {φ : M → N} : EquivLike (MulActionSemiEquiv φ X Y) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

/-- `MulActionSemiHomClass` instance for `MulActionSemiEquiv`. -/
@[to_additive /-- `AddActionSemiHomClass` instance for `AddActionSemiEquiv`. -/]
instance instMulActionSemiHomClass {φ : M → N} :
    MulActionSemiHomClass (MulActionSemiEquiv φ X Y) φ X Y where map_smulₛₗ e := e.map_smul'

/-- Coercing `e.toEquiv` to a function agrees with coercing `e`. -/
@[to_additive (attr := simp, grind =) /-- Coercing `e.toEquiv` equals `⇑e`. -/]
theorem coe_toEquiv {φ : M → N} (e : MulActionSemiEquiv φ X Y) : ⇑e.toEquiv = ⇑e := (rfl)

/-- Coercing `e.toMulActionHom` to a function agrees with coercing `e`. -/
@[to_additive (attr := simp, grind =) /-- Coercing `e.toAddActionHom` equals `⇑e`. -/]
theorem coe_toMulActionHom {φ : M → N} (e : MulActionSemiEquiv φ X Y) :
    ⇑e.toMulActionHom = ⇑e := (rfl)

/-- Applying `e.toEquiv` agrees with applying `e`. -/
@[to_additive (attr := grind =) /-- Applying `e.toEquiv` agrees with applying `e`. -/]
theorem toEquiv_apply {φ : M → N} (e : MulActionSemiEquiv φ X Y) (x : X) :
    e.toEquiv x = e x := (rfl)

/-- Extensionality for `MulActionSemiEquiv` by pointwise equality. -/
@[to_additive (attr := ext) /-- Extensionality for `AddActionSemiEquiv` by pointwise equality. -/]
theorem ext {φ : M → N} {e₁ e₂ : MulActionSemiEquiv φ X Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

variable (M X) in
/-- Identity `id_M`-equivariant bijection on `X`. -/
@[to_additive /-- Identity `id_M`-equivariant additive bijection on `X`. -/]
protected def refl : MulActionSemiEquiv (@id M) X X := ⟨Equiv.refl X, fun _ _ ↦ rfl⟩

/-- Applying `MulActionSemiEquiv.refl M X` is the identity on `X`. -/
@[to_additive (attr := simp, grind =) /-- Evaluating `AddActionSemiEquiv.refl` is `id`. -/]
theorem refl_apply (x : X) : MulActionSemiEquiv.refl M X x = x := (rfl)

/-- Composition of `φ`- and `ψ`-equivariant bijections is `(ψ ∘ φ)`-equivariant. -/
@[to_additive /-- Composite of `φ`- and `ψ`-equivariant additive bijections. -/]
protected def trans {φ : M → N} {ψ : N → P} (e₁ : MulActionSemiEquiv φ X Y)
    (e₂ : MulActionSemiEquiv ψ Y Z) : MulActionSemiEquiv (ψ ∘ φ) X Z :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, fun m x ↦ (congrArg e₂ (e₁.map_smul' m x)).trans
    (e₂.map_smul' (φ m) (e₁ x))⟩

/-- Applying `e₁.trans e₂` evaluates `e₂ (e₁ x)`. -/
@[to_additive (attr := simp, grind =) /-- Applying `e₁.trans e₂` evaluates `e₂ (e₁ x)`. -/]
theorem trans_apply {φ : M → N} {ψ : N → P} (e₁ : MulActionSemiEquiv φ X Y)
    (e₂ : MulActionSemiEquiv ψ Y Z) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := (rfl)

/-- Inverse of a `φ`-equivariant bijection along `φ : M ≃ N`. -/
@[to_additive /-- Inverse of a `φ`-equivariant additive bijection along `φ : M ≃ N`. -/]
protected def symm (φ : M ≃ N) (e : MulActionSemiEquiv φ X Y) : MulActionSemiEquiv φ.symm Y X :=
  ⟨e.toEquiv.symm, inv_map_smul_aux φ e.toEquiv e.map_smul'⟩

/-- Left inverse cancellation for `MulActionSemiEquiv.symm`. -/
@[to_additive (attr := simp, grind =) /-- Left inverse of `AddActionSemiEquiv.symm`. -/]
theorem symm_apply_apply (φ : M ≃ N) (e : MulActionSemiEquiv φ X Y) (x : X) :
    e.symm φ (e x) = x := e.toEquiv.symm_apply_apply x

/-- Right inverse cancellation for `MulActionSemiEquiv.symm`. -/
@[to_additive (attr := simp, grind =) /-- Right inverse of `AddActionSemiEquiv.symm`. -/]
theorem apply_symm_apply (φ : M ≃ N) (e : MulActionSemiEquiv φ X Y) (y : Y) :
    e (e.symm φ y) = y := e.toEquiv.apply_symm_apply y

/-- The underlying `Equiv` of `e.symm φ` is `e.toEquiv.symm`. -/
@[to_additive (attr := simp, grind =) /-- `toEquiv` of `e.symm φ` is `e.toEquiv.symm`. -/]
theorem toEquiv_symm (φ : M ≃ N) (e : MulActionSemiEquiv φ X Y) :
    (e.symm φ).toEquiv = e.toEquiv.symm := (rfl)

/-- Same-type inverse of an `@id M`-equivariant bijection. -/
@[to_additive /-- Same-type inverse of an `@id M`-equivariant additive bijection. -/]
protected def symmId [SMul M Y] (e : MulActionSemiEquiv (@id M) X Y) :
    MulActionSemiEquiv (@id M) Y X :=
  ⟨e.toEquiv.symm, inv_map_smul_aux (Equiv.refl M) e.toEquiv e.map_smul'⟩

/-- Evaluation of `MulActionSemiEquiv.symmId` agrees with `e.toEquiv.symm`. -/
@[to_additive (attr := simp) /-- Evaluation of `AddActionSemiEquiv.symmId` is `e.toEquiv.symm`. -/]
theorem symmId_apply [SMul M Y] (e : MulActionSemiEquiv (@id M) X Y) (y : Y) :
    e.symmId y = e.toEquiv.symm y := (rfl)

/-- Upgrade a bijective `φ`-equivariant map `f : X →ₑ[φ] Y` to a `MulActionSemiEquiv φ X Y`. -/
@[to_additive /-- Upgrade a bijective `φ`-equivariant additive map to an
`AddActionSemiEquiv φ X Y`. -/]
noncomputable def ofBijective {φ : M → N} (f : X →ₑ[φ] Y) (hf : Function.Bijective f) :
    MulActionSemiEquiv φ X Y := ⟨Equiv.ofBijective f hf, f.map_smul'⟩

/-- Evaluation of `MulActionSemiEquiv.ofBijective f hf` at `x : X` agrees with `f x`. -/
@[to_additive (attr := simp) /-- Evaluation of `AddActionSemiEquiv.ofBijective f hf` at `x : X`
agrees with `f x`. -/]
theorem ofBijective_apply {φ : M → N} (f : X →ₑ[φ] Y) (hf : Function.Bijective f) (x : X) :
    ofBijective f hf x = f x := (rfl)

/-- Forgetting invertibility of `MulActionSemiEquiv.ofBijective f hf` recovers `f`. -/
@[to_additive (attr := simp) /-- Forgetting invertibility of `AddActionSemiEquiv.ofBijective f hf`
recovers `f`. -/]
theorem toMulActionHom_ofBijective {φ : M → N} (f : X →ₑ[φ] Y) (hf : Function.Bijective f) :
    (ofBijective f hf).toMulActionHom = f := MulActionHom.ext fun _ ↦ rfl

end SMul

section MonoidFixedPoints

variable {M N X Y : Type*} [Monoid M] [Monoid N] [MulAction M X] [MulAction N Y]

/-- When `φ : M → N` is surjective, a `φ`-equivariant bijection `e` satisfies
`x ∈ fixedPoints M X ↔ e x ∈ fixedPoints N Y`. -/
theorem mem_fixedPoints_iff {φ : M → N} (hφ : Function.Surjective φ)
    (e : MulActionSemiEquiv φ X Y) {x : X} :
    x ∈ MulAction.fixedPoints M X ↔ e x ∈ MulAction.fixedPoints N Y := by
  refine ⟨fun hx n ↦ ?_, fun hy m ↦ e.toEquiv.injective ?_⟩
  · obtain ⟨m, rfl⟩ := hφ n; rw [← map_smulₛₗ e m x, hx m]
  · change e (m • x) = e x; rw [map_smulₛₗ e m x, hy (φ m)]

/-- When `φ : M → N` is surjective, a `φ`-equivariant bijection restricts to a bijection
`MulAction.fixedPoints M X ≃ MulAction.fixedPoints N Y` on fixed-point sets. -/
def fixedPointsEquiv {φ : M → N} (hφ : Function.Surjective φ) (e : MulActionSemiEquiv φ X Y) :
    MulAction.fixedPoints M X ≃ MulAction.fixedPoints N Y where
  toFun x := ⟨e x.1, (e.mem_fixedPoints_iff hφ).mp x.2⟩
  invFun y := ⟨e.toEquiv.symm y.1, (e.mem_fixedPoints_iff hφ).mpr (by
    rw [← toEquiv_apply, e.toEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.toEquiv.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.toEquiv.apply_symm_apply y.1)

/-- Forward evaluation of `MulActionSemiEquiv.fixedPointsEquiv` after coercing to `Y`. -/
@[simp, grind =] theorem coe_fixedPointsEquiv_apply {φ : M → N} (hφ : Function.Surjective φ)
    (e : MulActionSemiEquiv φ X Y) (x : MulAction.fixedPoints M X) :
    (e.fixedPointsEquiv hφ x : Y) = e x := (rfl)

/-- Inverse evaluation of `MulActionSemiEquiv.fixedPointsEquiv` after coercing to `X`. -/
@[simp, grind =] theorem coe_fixedPointsEquiv_symm_apply {φ : M → N} (hφ : Function.Surjective φ)
    (e : MulActionSemiEquiv φ X Y) (y : MulAction.fixedPoints N Y) :
    ((e.fixedPointsEquiv hφ).symm y : X) = e.toEquiv.symm y := (rfl)

end MonoidFixedPoints

section Orbit

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

/-- A `φ`-equivariant bijection along a group isomorphism `φ : G ≃* H` induces an orbit-space
bijection `X / G ≃ Y / H` via `TauCeti.MulAction.orbitRelQuotientCongr`. -/
def orbitRelQuotientEquiv (φ : G ≃* H) (e : MulActionSemiEquiv φ X Y) :
    MulAction.orbitRel.Quotient G X ≃ MulAction.orbitRel.Quotient H Y :=
  TauCeti.MulAction.orbitRelQuotientCongr φ e.toEquiv (map_smulₛₗ e)

/-- Forward evaluation of `MulActionSemiEquiv.orbitRelQuotientEquiv` on an orbit class. -/
@[simp] theorem orbitRelQuotientEquiv_mk (φ : G ≃* H) (e : MulActionSemiEquiv φ X Y) (x : X) :
    e.orbitRelQuotientEquiv φ (Quotient.mk'' x) = Quotient.mk'' (e x) :=
  TauCeti.MulAction.orbitRelQuotientCongr_mk φ e.toEquiv (map_smulₛₗ e) x

/-- Inverse evaluation of `MulActionSemiEquiv.orbitRelQuotientEquiv` on an orbit class. -/
@[simp] theorem orbitRelQuotientEquiv_symm_mk (φ : G ≃* H) (e : MulActionSemiEquiv φ X Y) (y : Y) :
    (e.orbitRelQuotientEquiv φ).symm (Quotient.mk'' y) = Quotient.mk'' (e.symm φ.toEquiv y) :=
  TauCeti.MulAction.orbitRelQuotientCongr_symm_mk φ e.toEquiv (map_smulₛₗ e) y

end Orbit

end MulActionSemiEquiv

end SemiEquiv

/-! ### 2. Bundled equivariant multiplicative, additive, and semiring equivalences -/

section AlgebraicEquiv

/-- Bundled `φ`-equivariant multiplicative monoid equivalence `A ≃* B` for multiplicative-
distributive actions of monoids `M` on `A` and `N` on `B` along `φ : M →* N`. -/
structure MulDistribMulActionEquiv {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    (A B : Type*) [Monoid A] [Monoid B] [MulDistribMulAction M A] [MulDistribMulAction N B]
    extends A ≃* B where
  /-- Compatibility with the multiplicative-distributive actions along `φ`. -/
  map_smul' : ∀ (m : M) (a : A), toFun (m • a) = φ m • toFun a

/-- Reinterpret a `MulDistribMulActionEquiv` as a `MulEquiv`. -/
add_decl_doc MulDistribMulActionEquiv.toMulEquiv

namespace MulDistribMulActionEquiv

variable {M N P A B C : Type*} [Monoid M] [Monoid N] [Monoid P]

section Monoid

variable [Monoid A] [Monoid B] [Monoid C]
  [MulDistribMulAction M A] [MulDistribMulAction N B] [MulDistribMulAction P C]

/-- Reinterpret a `MulDistribMulActionEquiv` as a `MulDistribMulActionHom`. -/
def toMulDistribMulActionHom {φ : M →* N} (e : MulDistribMulActionEquiv φ A B) : A →ₑ*[φ] B :=
  { e.toMulEquiv.toMonoidHom with map_smul' := e.map_smul' }

/-- `EquivLike` instance for `MulDistribMulActionEquiv`. -/
instance instEquivLike {φ : M →* N} : EquivLike (MulDistribMulActionEquiv φ A B) A B where
  coe e := e.toMulEquiv
  inv e := e.toMulEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact MulEquiv.ext (congrFun h₁)

/-- `MulEquivClass` instance for `MulDistribMulActionEquiv`. -/
instance instMulEquivClass {φ : M →* N} : MulEquivClass (MulDistribMulActionEquiv φ A B) A B where
  map_mul e := e.map_mul'

/-- `MulDistribMulActionSemiHomClass` instance for `MulDistribMulActionEquiv`. -/
instance instMulDistribMulActionSemiHomClass {φ : M →* N} :
    MulDistribMulActionSemiHomClass (MulDistribMulActionEquiv φ A B) φ A B where
  map_smulₛₗ e := e.map_smul'
  map_one e := map_one e.toMulEquiv
  map_mul e := e.map_mul'

/-- Underlying `MulActionSemiEquiv` of a `MulDistribMulActionEquiv`. -/
def toMulActionSemiEquiv {φ : M →* N} (e : MulDistribMulActionEquiv φ A B) :
    MulActionSemiEquiv φ A B := ⟨e.toMulEquiv.toEquiv, e.map_smul'⟩

/-- Coercing `e.toMulEquiv` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toMulEquiv {φ : M →* N} (e : MulDistribMulActionEquiv φ A B) :
    ⇑e.toMulEquiv = ⇑e := (rfl)

/-- Coercing `e.toMulDistribMulActionHom` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toMulDistribMulActionHom {φ : M →* N}
    (e : MulDistribMulActionEquiv φ A B) : ⇑e.toMulDistribMulActionHom = ⇑e := (rfl)

/-- Applying `e.toMulActionSemiEquiv` agrees with applying `e`. -/
@[simp, grind =] theorem toMulActionSemiEquiv_apply {φ : M →* N}
    (e : MulDistribMulActionEquiv φ A B) (a : A) : e.toMulActionSemiEquiv a = e a := (rfl)

/-- Extensionality for `MulDistribMulActionEquiv` by pointwise equality. -/
@[ext] theorem ext {φ : M →* N} {e₁ e₂ : MulDistribMulActionEquiv φ A B} (h : ∀ a, e₁ a = e₂ a) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

variable (M A) in
/-- Identity `MonoidHom.id M`-equivariant multiplicative equivalence on `A`. -/
protected def refl : MulDistribMulActionEquiv (MonoidHom.id M) A A :=
  ⟨MulEquiv.refl A, fun _ _ ↦ rfl⟩

/-- Applying `MulDistribMulActionEquiv.refl M A` is the identity on `A`. -/
@[simp, grind =] theorem refl_apply (a : A) : MulDistribMulActionEquiv.refl M A a = a := (rfl)

/-- Composition of equivariant multiplicative equivalences along composable monoid homomorphisms. -/
protected def trans {φ : M →* N} {ψ : N →* P} (e₁ : MulDistribMulActionEquiv φ A B)
    (e₂ : MulDistribMulActionEquiv ψ B C) : MulDistribMulActionEquiv (ψ.comp φ) A C :=
  ⟨e₁.toMulEquiv.trans e₂.toMulEquiv, fun m a ↦ (congrArg e₂ (e₁.map_smul' m a)).trans
    (e₂.map_smul' (φ m) (e₁ a))⟩

/-- Applying `e₁.trans e₂` evaluates `e₂ (e₁ a)`. -/
@[simp, grind =] theorem trans_apply {φ : M →* N} {ψ : N →* P} (e₁ : MulDistribMulActionEquiv φ A B)
    (e₂ : MulDistribMulActionEquiv ψ B C) (a : A) : e₁.trans e₂ a = e₂ (e₁ a) := (rfl)

/-- Inverse of a `φ`-equivariant multiplicative equivalence along `φ : M ≃* N`. -/
protected def symm (φ : M ≃* N) (e : MulDistribMulActionEquiv (φ : M →* N) A B) :
    MulDistribMulActionEquiv (φ.symm : N →* M) B A :=
  ⟨e.toMulEquiv.symm, inv_map_smul_aux φ.toEquiv e.toMulEquiv.toEquiv e.map_smul'⟩

/-- Left inverse cancellation for `MulDistribMulActionEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (φ : M ≃* N)
    (e : MulDistribMulActionEquiv (φ : M →* N) A B) (a : A) :
    e.symm φ (e a) = a := e.toMulEquiv.symm_apply_apply a

/-- Right inverse cancellation for `MulDistribMulActionEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (φ : M ≃* N)
    (e : MulDistribMulActionEquiv (φ : M →* N) A B) (b : B) :
    e (e.symm φ b) = b := e.toMulEquiv.apply_symm_apply b

/-- The underlying `MulEquiv` of `e.symm φ` is `e.toMulEquiv.symm`. -/
@[simp, grind =] theorem toMulEquiv_symm (φ : M ≃* N)
    (e : MulDistribMulActionEquiv (φ : M →* N) A B) :
    (e.symm φ).toMulEquiv = e.toMulEquiv.symm := (rfl)

/-- Same-monoid inverse of a `MonoidHom.id M`-equivariant multiplicative equivalence. -/
protected def symmId [MulDistribMulAction M B]
    (e : MulDistribMulActionEquiv (MonoidHom.id M) A B) :
    MulDistribMulActionEquiv (MonoidHom.id M) B A :=
  ⟨e.toMulEquiv.symm, inv_map_smul_aux (Equiv.refl M) e.toMulEquiv.toEquiv e.map_smul'⟩

/-- Evaluation of `MulDistribMulActionEquiv.symmId` agrees with `e.toMulEquiv.symm`. -/
@[simp] theorem symmId_apply [MulDistribMulAction M B]
    (e : MulDistribMulActionEquiv (MonoidHom.id M) A B) (b : B) :
    e.symmId b = e.toMulEquiv.symm b := (rfl)

/-- Upgrade a bijective `φ`-equivariant monoid homomorphism `f : A →ₑ*[φ] B` to a
`MulDistribMulActionEquiv φ A B`. -/
noncomputable def ofBijective {φ : M →* N} (f : A →ₑ*[φ] B) (hf : Function.Bijective f) :
    MulDistribMulActionEquiv φ A B := ⟨MulEquiv.ofBijective f hf, f.map_smul'⟩

/-- Evaluation of `MulDistribMulActionEquiv.ofBijective f hf` at `a : A` agrees with `f a`. -/
@[simp] theorem ofBijective_apply {φ : M →* N} (f : A →ₑ*[φ] B) (hf : Function.Bijective f)
    (a : A) : ofBijective f hf a = f a := (rfl)

/-- Forgetting invertibility of `MulDistribMulActionEquiv.ofBijective f hf` recovers `f`. -/
@[simp] theorem toMulDistribMulActionHom_ofBijective {φ : M →* N} (f : A →ₑ*[φ] B)
    (hf : Function.Bijective f) : (ofBijective f hf).toMulDistribMulActionHom = f :=
  MulDistribMulActionHom.ext fun _ ↦ rfl

/-- Fixed-point submonoid isomorphism `FixedPoints.submonoid M A ≃* FixedPoints.submonoid N B`
induced by a `φ`-equivariant multiplicative equivalence when `φ` is surjective. -/
def fixedPointsSubmonoidEquiv {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulDistribMulActionEquiv φ A B) :
    FixedPoints.submonoid M A ≃* FixedPoints.submonoid N B where
  __ := e.toMulActionSemiEquiv.fixedPointsEquiv hφ
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)

/-- Forward coercion of `MulDistribMulActionEquiv.fixedPointsSubmonoidEquiv` to `B`. -/
@[simp] theorem coe_fixedPointsSubmonoidEquiv_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulDistribMulActionEquiv φ A B) (x : FixedPoints.submonoid M A) :
    (e.fixedPointsSubmonoidEquiv hφ x : B) = e (x : A) := (rfl)

/-- Inverse coercion of `MulDistribMulActionEquiv.fixedPointsSubmonoidEquiv` to `A`. -/
@[simp] theorem coe_fixedPointsSubmonoidEquiv_symm_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulDistribMulActionEquiv φ A B) (y : FixedPoints.submonoid N B) :
    ((e.fixedPointsSubmonoidEquiv hφ).symm y : A) = e.toMulEquiv.symm (y : B) := (rfl)

end Monoid

section Group

variable {G' H' : Type*} [Group G'] [Group H']
  [MulDistribMulAction M G'] [MulDistribMulAction N H']

/-- Fixed-point subgroup isomorphism along surjective `φ`. -/
def fixedPointsSubgroupEquiv {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulDistribMulActionEquiv φ G' H') :
    FixedPoints.subgroup M G' ≃* FixedPoints.subgroup N H' := e.fixedPointsSubmonoidEquiv hφ

/-- Forward coercion of `MulDistribMulActionEquiv.fixedPointsSubgroupEquiv` to `H'`. -/
@[simp] theorem coe_fixedPointsSubgroupEquiv_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulDistribMulActionEquiv φ G' H') (x : FixedPoints.subgroup M G') :
    (e.fixedPointsSubgroupEquiv hφ x : H') = e (x : G') := (rfl)

/-- Inverse coercion of `MulDistribMulActionEquiv.fixedPointsSubgroupEquiv` to `G'`. -/
@[simp] theorem coe_fixedPointsSubgroupEquiv_symm_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulDistribMulActionEquiv φ G' H') (y : FixedPoints.subgroup N H') :
    ((e.fixedPointsSubgroupEquiv hφ).symm y : G') = e.toMulEquiv.symm (y : H') := (rfl)

end Group

end MulDistribMulActionEquiv

/-- Bundled `φ`-equivariant additive monoid equivalence `A ≃+ B` for distributive actions of
monoids `M` on `A` and `N` on `B` along `φ : M →* N`. -/
structure DistribMulActionEquiv {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    (A B : Type*) [AddMonoid A] [AddMonoid B] [DistribMulAction M A] [DistribMulAction N B]
    extends A ≃+ B where
  /-- Compatibility with the distributive scalar actions along `φ`. -/
  map_smul' : ∀ (m : M) (a : A), toFun (m • a) = φ m • toFun a

/-- Reinterpret a `DistribMulActionEquiv` as an `AddEquiv`. -/
add_decl_doc DistribMulActionEquiv.toAddEquiv

namespace DistribMulActionEquiv

variable {M N P A B C : Type*} [Monoid M] [Monoid N] [Monoid P]

section AddMonoid

variable [AddMonoid A] [AddMonoid B] [AddMonoid C]
  [DistribMulAction M A] [DistribMulAction N B] [DistribMulAction P C]

/-- Reinterpret a `DistribMulActionEquiv` as a `DistribMulActionHom`. -/
def toDistribMulActionHom {φ : M →* N} (e : DistribMulActionEquiv φ A B) : A →ₑ+[φ] B :=
  { e.toAddEquiv.toAddMonoidHom with map_smul' := e.map_smul' }

/-- `EquivLike` instance for `DistribMulActionEquiv`. -/
instance instEquivLike {φ : M →* N} : EquivLike (DistribMulActionEquiv φ A B) A B where
  coe e := e.toAddEquiv
  inv e := e.toAddEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact AddEquiv.ext (congrFun h₁)

/-- `AddEquivClass` instance for `DistribMulActionEquiv`. -/
instance instAddEquivClass {φ : M →* N} : AddEquivClass (DistribMulActionEquiv φ A B) A B where
  map_add e := e.map_add'

/-- `DistribMulActionSemiHomClass` instance for `DistribMulActionEquiv`. -/
instance instDistribMulActionSemiHomClass {φ : M →* N} :
    DistribMulActionSemiHomClass (DistribMulActionEquiv φ A B) φ A B where
  map_smulₛₗ e := e.map_smul'
  map_zero e := map_zero e.toAddEquiv
  map_add e := e.map_add'

/-- Underlying `MulActionSemiEquiv` of a `DistribMulActionEquiv`. -/
def toMulActionSemiEquiv {φ : M →* N} (e : DistribMulActionEquiv φ A B) :
    MulActionSemiEquiv φ A B := ⟨e.toAddEquiv.toEquiv, e.map_smul'⟩

/-- Coercing `e.toAddEquiv` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toAddEquiv {φ : M →* N} (e : DistribMulActionEquiv φ A B) :
    ⇑e.toAddEquiv = ⇑e := (rfl)

/-- Coercing `e.toDistribMulActionHom` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toDistribMulActionHom {φ : M →* N}
    (e : DistribMulActionEquiv φ A B) : ⇑e.toDistribMulActionHom = ⇑e := (rfl)

/-- Applying `e.toMulActionSemiEquiv` agrees with applying `e`. -/
@[simp, grind =] theorem toMulActionSemiEquiv_apply {φ : M →* N}
    (e : DistribMulActionEquiv φ A B) (a : A) : e.toMulActionSemiEquiv a = e a := (rfl)

/-- Extensionality for `DistribMulActionEquiv` by pointwise equality. -/
@[ext] theorem ext {φ : M →* N} {e₁ e₂ : DistribMulActionEquiv φ A B} (h : ∀ a, e₁ a = e₂ a) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

variable (M A) in
/-- Identity `MonoidHom.id M`-equivariant additive equivalence on `A`. -/
protected def refl : DistribMulActionEquiv (MonoidHom.id M) A A := ⟨AddEquiv.refl A, fun _ _ ↦ rfl⟩

/-- Applying `DistribMulActionEquiv.refl M A` is the identity on `A`. -/
@[simp, grind =] theorem refl_apply (a : A) : DistribMulActionEquiv.refl M A a = a := (rfl)

/-- Composition of equivariant additive equivalences along composable monoid homomorphisms. -/
protected def trans {φ : M →* N} {ψ : N →* P} (e₁ : DistribMulActionEquiv φ A B)
    (e₂ : DistribMulActionEquiv ψ B C) : DistribMulActionEquiv (ψ.comp φ) A C :=
  ⟨e₁.toAddEquiv.trans e₂.toAddEquiv, fun m a ↦ (congrArg e₂ (e₁.map_smul' m a)).trans
    (e₂.map_smul' (φ m) (e₁ a))⟩

/-- Applying `e₁.trans e₂` evaluates `e₂ (e₁ a)`. -/
@[simp, grind =] theorem trans_apply {φ : M →* N} {ψ : N →* P} (e₁ : DistribMulActionEquiv φ A B)
    (e₂ : DistribMulActionEquiv ψ B C) (a : A) : e₁.trans e₂ a = e₂ (e₁ a) := (rfl)

/-- Inverse of a `φ`-equivariant additive equivalence along `φ : M ≃* N`. -/
protected def symm (φ : M ≃* N) (e : DistribMulActionEquiv (φ : M →* N) A B) :
    DistribMulActionEquiv (φ.symm : N →* M) B A :=
  ⟨e.toAddEquiv.symm, inv_map_smul_aux φ.toEquiv e.toAddEquiv.toEquiv e.map_smul'⟩

/-- Left inverse cancellation for `DistribMulActionEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (φ : M ≃* N)
    (e : DistribMulActionEquiv (φ : M →* N) A B) (a : A) :
    e.symm φ (e a) = a := e.toAddEquiv.symm_apply_apply a

/-- Right inverse cancellation for `DistribMulActionEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (φ : M ≃* N)
    (e : DistribMulActionEquiv (φ : M →* N) A B) (b : B) :
    e (e.symm φ b) = b := e.toAddEquiv.apply_symm_apply b

/-- The underlying `AddEquiv` of `e.symm φ` is `e.toAddEquiv.symm`. -/
@[simp, grind =] theorem toAddEquiv_symm (φ : M ≃* N)
    (e : DistribMulActionEquiv (φ : M →* N) A B) :
    (e.symm φ).toAddEquiv = e.toAddEquiv.symm := (rfl)

/-- Same-monoid specialization via `AddEquiv.symm_map_smul_of_map_smul` from
`TauCeti.Algebra.GroupAction.Equiv`. -/
protected def symmId [DistribMulAction M B]
    (e : DistribMulActionEquiv (MonoidHom.id M) A B) :
    DistribMulActionEquiv (MonoidHom.id M) B A :=
  ⟨e.toAddEquiv.symm, e.toAddEquiv.symm_map_smul_of_map_smul e.map_smul'⟩

/-- Evaluation of `DistribMulActionEquiv.symmId` agrees with `e.toAddEquiv.symm`. -/
@[simp] theorem symmId_apply [DistribMulAction M B]
    (e : DistribMulActionEquiv (MonoidHom.id M) A B) (b : B) :
    e.symmId b = e.toAddEquiv.symm b := (rfl)

/-- Upgrade a bijective `φ`-equivariant additive monoid homomorphism `f : A →ₑ+[φ] B` to a
`DistribMulActionEquiv φ A B` (generalizing `AddEquiv.ofBijective_toDistribMulActionHom`). -/
noncomputable def ofBijective {φ : M →* N} (f : A →ₑ+[φ] B) (hf : Function.Bijective f) :
    DistribMulActionEquiv φ A B := ⟨AddEquiv.ofBijective f hf, f.map_smul'⟩

/-- Evaluation of `DistribMulActionEquiv.ofBijective f hf` at `a : A` agrees with `f a`. -/
@[simp] theorem ofBijective_apply {φ : M →* N} (f : A →ₑ+[φ] B) (hf : Function.Bijective f)
    (a : A) : ofBijective f hf a = f a := (rfl)

/-- Forgetting invertibility of `DistribMulActionEquiv.ofBijective f hf` recovers `f`. -/
@[simp] theorem toDistribMulActionHom_ofBijective {φ : M →* N} (f : A →ₑ+[φ] B)
    (hf : Function.Bijective f) : (ofBijective f hf).toDistribMulActionHom = f :=
  DistribMulActionHom.ext fun _ ↦ rfl

/-- Fixed-point additive submonoid isomorphism along surjective `φ`. -/
def fixedPointsAddSubmonoidEquiv {φ : M →* N} (hφ : Function.Surjective φ)
    (e : DistribMulActionEquiv φ A B) :
    FixedPoints.addSubmonoid M A ≃+ FixedPoints.addSubmonoid N B where
  __ := e.toMulActionSemiEquiv.fixedPointsEquiv hφ
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

/-- Forward coercion of `DistribMulActionEquiv.fixedPointsAddSubmonoidEquiv` to `B`. -/
@[simp] theorem coe_fixedPointsAddSubmonoidEquiv_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : DistribMulActionEquiv φ A B) (x : FixedPoints.addSubmonoid M A) :
    (e.fixedPointsAddSubmonoidEquiv hφ x : B) = e (x : A) := (rfl)

/-- Inverse coercion of `DistribMulActionEquiv.fixedPointsAddSubmonoidEquiv` to `A`. -/
@[simp] theorem coe_fixedPointsAddSubmonoidEquiv_symm_apply {φ : M →* N}
    (hφ : Function.Surjective φ) (e : DistribMulActionEquiv φ A B)
    (y : FixedPoints.addSubmonoid N B) :
    ((e.fixedPointsAddSubmonoidEquiv hφ).symm y : A) = e.toAddEquiv.symm (y : B) := (rfl)

end AddMonoid

section AddGroup

variable {A' B' : Type*} [AddGroup A'] [AddGroup B']
  [DistribMulAction M A'] [DistribMulAction N B']

/-- Fixed-point additive subgroup isomorphism along surjective `φ`. -/
def fixedPointsAddSubgroupEquiv {φ : M →* N} (hφ : Function.Surjective φ)
    (e : DistribMulActionEquiv φ A' B') :
    FixedPoints.addSubgroup M A' ≃+ FixedPoints.addSubgroup N B' :=
  e.fixedPointsAddSubmonoidEquiv hφ

/-- Forward coercion of `DistribMulActionEquiv.fixedPointsAddSubgroupEquiv` to `B'`. -/
@[simp] theorem coe_fixedPointsAddSubgroupEquiv_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : DistribMulActionEquiv φ A' B') (x : FixedPoints.addSubgroup M A') :
    (e.fixedPointsAddSubgroupEquiv hφ x : B') = e (x : A') := (rfl)

/-- Inverse coercion of `DistribMulActionEquiv.fixedPointsAddSubgroupEquiv` to `A'`. -/
@[simp] theorem coe_fixedPointsAddSubgroupEquiv_symm_apply {φ : M →* N}
    (hφ : Function.Surjective φ) (e : DistribMulActionEquiv φ A' B')
    (y : FixedPoints.addSubgroup N B') :
    ((e.fixedPointsAddSubgroupEquiv hφ).symm y : A') = e.toAddEquiv.symm (y : B') := (rfl)

end AddGroup

end DistribMulActionEquiv

/-- Bundled `φ`-equivariant semiring equivalence `R ≃+* S` for actions of monoids `M` on `R` and
`N` on `S` by semiring endomorphisms along `φ : M →* N`. -/
structure MulSemiringActionEquiv {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    (R S : Type*) [Semiring R] [Semiring S] [MulSemiringAction M R] [MulSemiringAction N S]
    extends R ≃+* S where
  /-- Compatibility with the semiring actions along `φ`. -/
  map_smul' : ∀ (m : M) (r : R), toFun (m • r) = φ m • toFun r

/-- Reinterpret a `MulSemiringActionEquiv` as a `RingEquiv`. -/
add_decl_doc MulSemiringActionEquiv.toRingEquiv

namespace MulSemiringActionEquiv

variable {M N P R S T : Type*} [Monoid M] [Monoid N] [Monoid P]

section Semiring

variable [Semiring R] [Semiring S] [Semiring T]
  [MulSemiringAction M R] [MulSemiringAction N S] [MulSemiringAction P T]

/-- Reinterpret a `MulSemiringActionEquiv` as a `MulSemiringActionHom`. -/
def toMulSemiringActionHom {φ : M →* N} (e : MulSemiringActionEquiv φ R S) : R →ₑ+*[φ] S :=
  { e.toRingEquiv.toRingHom with map_smul' := e.map_smul' }

/-- `EquivLike` instance for `MulSemiringActionEquiv`. -/
instance instEquivLike {φ : M →* N} : EquivLike (MulSemiringActionEquiv φ R S) R S where
  coe e := e.toRingEquiv
  inv e := e.toRingEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact RingEquiv.ext (congrFun h₁)

/-- `RingEquivClass` instance for `MulSemiringActionEquiv`. -/
instance instRingEquivClass {φ : M →* N} : RingEquivClass (MulSemiringActionEquiv φ R S) R S where
  map_mul e := e.map_mul'
  map_add e := e.map_add'

/-- `MulSemiringActionSemiHomClass` instance for `MulSemiringActionEquiv`. -/
instance instMulSemiringActionSemiHomClass {φ : M →* N} :
    MulSemiringActionSemiHomClass (MulSemiringActionEquiv φ R S) φ R S where
  map_smulₛₗ e := e.map_smul'
  map_zero e := map_zero e.toRingEquiv
  map_add e := e.map_add'
  map_one e := map_one e.toRingEquiv
  map_mul e := e.map_mul'

/-- Underlying `MulActionSemiEquiv` of a `MulSemiringActionEquiv`. -/
def toMulActionSemiEquiv {φ : M →* N} (e : MulSemiringActionEquiv φ R S) :
    MulActionSemiEquiv φ R S := ⟨e.toRingEquiv.toEquiv, e.map_smul'⟩

/-- Coercing `e.toRingEquiv` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toRingEquiv {φ : M →* N} (e : MulSemiringActionEquiv φ R S) :
    ⇑e.toRingEquiv = ⇑e := (rfl)

/-- Coercing `e.toMulSemiringActionHom` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toMulSemiringActionHom {φ : M →* N}
    (e : MulSemiringActionEquiv φ R S) : ⇑e.toMulSemiringActionHom = ⇑e := (rfl)

/-- Applying `e.toMulActionSemiEquiv` agrees with applying `e`. -/
@[simp, grind =] theorem toMulActionSemiEquiv_apply {φ : M →* N}
    (e : MulSemiringActionEquiv φ R S) (r : R) : e.toMulActionSemiEquiv r = e r := (rfl)

/-- Extensionality for `MulSemiringActionEquiv` by pointwise equality. -/
@[ext] theorem ext {φ : M →* N} {e₁ e₂ : MulSemiringActionEquiv φ R S} (h : ∀ r, e₁ r = e₂ r) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

variable (M R) in
/-- Identity `MonoidHom.id M`-equivariant semiring equivalence on `R`. -/
protected def refl : MulSemiringActionEquiv (MonoidHom.id M) R R :=
  ⟨RingEquiv.refl R, fun _ _ ↦ rfl⟩

/-- Applying `MulSemiringActionEquiv.refl M R` is the identity on `R`. -/
@[simp, grind =] theorem refl_apply (r : R) : MulSemiringActionEquiv.refl M R r = r := (rfl)

/-- Composition of equivariant semiring equivalences along composable monoid homomorphisms. -/
protected def trans {φ : M →* N} {ψ : N →* P} (e₁ : MulSemiringActionEquiv φ R S)
    (e₂ : MulSemiringActionEquiv ψ S T) : MulSemiringActionEquiv (ψ.comp φ) R T :=
  ⟨e₁.toRingEquiv.trans e₂.toRingEquiv, fun m r ↦ (congrArg e₂ (e₁.map_smul' m r)).trans
    (e₂.map_smul' (φ m) (e₁ r))⟩

/-- Applying `e₁.trans e₂` evaluates `e₂ (e₁ r)`. -/
@[simp, grind =] theorem trans_apply {φ : M →* N} {ψ : N →* P} (e₁ : MulSemiringActionEquiv φ R S)
    (e₂ : MulSemiringActionEquiv ψ S T) (r : R) : e₁.trans e₂ r = e₂ (e₁ r) := (rfl)

/-- Inverse of a `φ`-equivariant semiring equivalence along `φ : M ≃* N`. -/
protected def symm (φ : M ≃* N) (e : MulSemiringActionEquiv (φ : M →* N) R S) :
    MulSemiringActionEquiv (φ.symm : N →* M) S R :=
  ⟨e.toRingEquiv.symm, inv_map_smul_aux φ.toEquiv e.toRingEquiv.toEquiv e.map_smul'⟩

/-- Left inverse cancellation for `MulSemiringActionEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (φ : M ≃* N)
    (e : MulSemiringActionEquiv (φ : M →* N) R S) (r : R) :
    e.symm φ (e r) = r := e.toRingEquiv.symm_apply_apply r

/-- Right inverse cancellation for `MulSemiringActionEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (φ : M ≃* N)
    (e : MulSemiringActionEquiv (φ : M →* N) R S) (s : S) :
    e (e.symm φ s) = s := e.toRingEquiv.apply_symm_apply s

/-- The underlying `RingEquiv` of `e.symm φ` is `e.toRingEquiv.symm`. -/
@[simp, grind =] theorem toRingEquiv_symm (φ : M ≃* N)
    (e : MulSemiringActionEquiv (φ : M →* N) R S) :
    (e.symm φ).toRingEquiv = e.toRingEquiv.symm := (rfl)

/-- Same-monoid inverse of a `MonoidHom.id M`-equivariant semiring equivalence. -/
protected def symmId [MulSemiringAction M S]
    (e : MulSemiringActionEquiv (MonoidHom.id M) R S) :
    MulSemiringActionEquiv (MonoidHom.id M) S R :=
  ⟨e.toRingEquiv.symm, inv_map_smul_aux (Equiv.refl M) e.toRingEquiv.toEquiv e.map_smul'⟩

/-- Evaluation of `MulSemiringActionEquiv.symmId` agrees with `e.toRingEquiv.symm`. -/
@[simp] theorem symmId_apply [MulSemiringAction M S]
    (e : MulSemiringActionEquiv (MonoidHom.id M) R S) (s : S) :
    e.symmId s = e.toRingEquiv.symm s := (rfl)

/-- Upgrade a bijective `φ`-equivariant semiring homomorphism `f : R →ₑ+*[φ] S` to a
`MulSemiringActionEquiv φ R S`. -/
noncomputable def ofBijective {φ : M →* N} (f : R →ₑ+*[φ] S) (hf : Function.Bijective f) :
    MulSemiringActionEquiv φ R S := ⟨RingEquiv.ofBijective f hf, f.map_smul'⟩

/-- Evaluation of `MulSemiringActionEquiv.ofBijective f hf` at `r : R` agrees with `f r`. -/
@[simp] theorem ofBijective_apply {φ : M →* N} (f : R →ₑ+*[φ] S) (hf : Function.Bijective f)
    (r : R) : ofBijective f hf r = f r := (rfl)

/-- Forgetting invertibility of `MulSemiringActionEquiv.ofBijective f hf` recovers `f`. -/
@[simp] theorem toMulSemiringActionHom_ofBijective {φ : M →* N} (f : R →ₑ+*[φ] S)
    (hf : Function.Bijective f) : (ofBijective f hf).toMulSemiringActionHom = f :=
  MulSemiringActionHom.ext fun _ ↦ rfl

/-- Fixed-point subsemiring isomorphism along surjective `φ`. -/
def fixedPointsSubsemiringEquiv {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulSemiringActionEquiv φ R S) :
    FixedPoints.subsemiring R M ≃+* FixedPoints.subsemiring S N where
  __ := e.toMulActionSemiEquiv.fixedPointsEquiv hφ
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

/-- Forward coercion of `MulSemiringActionEquiv.fixedPointsSubsemiringEquiv` to `S`. -/
@[simp] theorem coe_fixedPointsSubsemiringEquiv_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulSemiringActionEquiv φ R S) (x : FixedPoints.subsemiring R M) :
    (e.fixedPointsSubsemiringEquiv hφ x : S) = e (x : R) := (rfl)

/-- Inverse coercion of `MulSemiringActionEquiv.fixedPointsSubsemiringEquiv` to `R`. -/
@[simp] theorem coe_fixedPointsSubsemiringEquiv_symm_apply {φ : M →* N}
    (hφ : Function.Surjective φ) (e : MulSemiringActionEquiv φ R S)
    (y : FixedPoints.subsemiring S N) :
    ((e.fixedPointsSubsemiringEquiv hφ).symm y : R) = e.toRingEquiv.symm (y : S) := (rfl)

end Semiring

section Ring

variable {R' S' : Type*} [Ring R'] [Ring S'] [MulSemiringAction M R'] [MulSemiringAction N S']

/-- Fixed-point subring isomorphism along surjective `φ`. -/
def fixedPointsSubringEquiv {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulSemiringActionEquiv φ R' S') :
    FixedPoints.subring R' M ≃+* FixedPoints.subring S' N := e.fixedPointsSubsemiringEquiv hφ

/-- Forward coercion of `MulSemiringActionEquiv.fixedPointsSubringEquiv` to `S'`. -/
@[simp] theorem coe_fixedPointsSubringEquiv_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulSemiringActionEquiv φ R' S') (x : FixedPoints.subring R' M) :
    (e.fixedPointsSubringEquiv hφ x : S') = e (x : R') := (rfl)

/-- Inverse coercion of `MulSemiringActionEquiv.fixedPointsSubringEquiv` to `R'`. -/
@[simp] theorem coe_fixedPointsSubringEquiv_symm_apply {φ : M →* N} (hφ : Function.Surjective φ)
    (e : MulSemiringActionEquiv φ R' S') (y : FixedPoints.subring S' N) :
    ((e.fixedPointsSubringEquiv hφ).symm y : R') = e.toRingEquiv.symm (y : S') := (rfl)

end Ring

end MulSemiringActionEquiv

end AlgebraicEquiv

/-! ### 3. Additive–multiplicative type-tag equivalence duality -/

section TypeTagDuality

namespace DistribMulActionHom

variable {M N A B : Type*} [Monoid M] [Monoid N] {φ : M →* N} [AddMonoid A] [AddMonoid B]
  [DistribMulAction M A] [DistribMulAction N B]

/-- Counterpart of `MulDistribMulActionHom.toAdditive`: read a `φ`-equivariant additive monoid
homomorphism `A →ₑ+[φ] B` on the multiplicative type tags `Multiplicative A →ₑ*[φ]
Multiplicative B`. -/
def toMultiplicative (f : A →ₑ+[φ] B) : Multiplicative A →ₑ*[φ] Multiplicative B where
  toFun x := Multiplicative.ofAdd (f x.toAdd)
  map_smul' g x := congrArg Multiplicative.ofAdd (map_smulₛₗ f g x.toAdd)
  map_one' := congrArg Multiplicative.ofAdd (map_zero f)
  map_mul' x y := congrArg Multiplicative.ofAdd (map_add f x.toAdd y.toAdd)

/-- Applying `DistribMulActionHom.toMultiplicative f` conjugates `f` by `Multiplicative.toAdd`
and `Multiplicative.ofAdd`. -/
@[simp] theorem toMultiplicative_apply (f : A →ₑ+[φ] B) (x : Multiplicative A) :
    toMultiplicative f x = Multiplicative.ofAdd (f x.toAdd) := (rfl)

/-- `toMultiplicative` commutes with composition of equivariant additive monoid homomorphisms. -/
@[simp] theorem toMultiplicative_comp {P C : Type*} [Monoid P] [AddMonoid C] [DistribMulAction P C]
    {ψ : N →* P} {χ : M →* P} [MonoidHom.CompTriple φ ψ χ] (g : B →ₑ+[ψ] C) (f : A →ₑ+[φ] B) :
    toMultiplicative (g.comp f) = (toMultiplicative g).comp (toMultiplicative f) := by
  ext x; simp

end DistribMulActionHom

section EquivDuality

variable {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]

/-- Transport a `φ`-equivariant multiplicative equivalence `A ≃* B` to a `φ`-equivariant additive
equivalence `Additive A ≃+ Additive B`. -/
def MulDistribMulActionEquiv.toAdditive {A B : Type*} [Monoid A] [Monoid B]
    [MulDistribMulAction M A] [MulDistribMulAction N B] {φ : M →* N}
    (e : MulDistribMulActionEquiv φ A B) :
    DistribMulActionEquiv φ (Additive A) (Additive B) :=
  ⟨MulEquiv.toAdditive e.toMulEquiv, fun g x ↦ congrArg Additive.ofMul (map_smulₛₗ e g x.toMul)⟩

/-- Applying `e.toAdditive` conjugates `e` by `Additive.toMul` and `Additive.ofMul`. -/
@[simp] theorem MulDistribMulActionEquiv.toAdditive_apply {A B : Type*} [Monoid A] [Monoid B]
    [MulDistribMulAction M A] [MulDistribMulAction N B] {φ : M →* N}
    (e : MulDistribMulActionEquiv φ A B) (x : Additive A) :
    e.toAdditive x = Additive.ofMul (e x.toMul) := (rfl)

/-- Inverse transport from `DistribMulActionEquiv φ (Additive A) (Additive B)` back to
`MulDistribMulActionEquiv φ A B`. -/
def DistribMulActionEquiv.ofAdditive {A B : Type*} [Monoid A] [Monoid B]
    [MulDistribMulAction M A] [MulDistribMulAction N B] {φ : M →* N}
    (e : DistribMulActionEquiv φ (Additive A) (Additive B)) :
    MulDistribMulActionEquiv φ A B :=
  ⟨MulEquiv.toAdditive.symm e.toAddEquiv,
    fun g a ↦ congrArg Additive.toMul (map_smulₛₗ e g (Additive.ofMul a))⟩

/-- Applying `e.ofAdditive` conjugates `e` by `Additive.ofMul` and `Additive.toMul`. -/
@[simp] theorem DistribMulActionEquiv.ofAdditive_apply {A B : Type*} [Monoid A] [Monoid B]
    [MulDistribMulAction M A] [MulDistribMulAction N B] {φ : M →* N}
    (e : DistribMulActionEquiv φ (Additive A) (Additive B)) (a : A) :
    e.ofAdditive a = (e (Additive.ofMul a)).toMul := (rfl)

/-- Transport a `φ`-equivariant additive equivalence `A ≃+ B` to a `φ`-equivariant multiplicative
equivalence `Multiplicative A ≃* Multiplicative B`. -/
def DistribMulActionEquiv.toMultiplicative {A B : Type*} [AddMonoid A] [AddMonoid B]
    [DistribMulAction M A] [DistribMulAction N B] {φ : M →* N}
    (e : DistribMulActionEquiv φ A B) :
    MulDistribMulActionEquiv φ (Multiplicative A) (Multiplicative B) :=
  ⟨AddEquiv.toMultiplicative e.toAddEquiv,
    fun g x ↦ congrArg Multiplicative.ofAdd (map_smulₛₗ e g x.toAdd)⟩

/-- Applying `e.toMultiplicative` conjugates `e` by `Multiplicative.toAdd` and
`Multiplicative.ofAdd`. -/
@[simp] theorem DistribMulActionEquiv.toMultiplicative_apply {A B : Type*}
    [AddMonoid A] [AddMonoid B] [DistribMulAction M A] [DistribMulAction N B] {φ : M →* N}
    (e : DistribMulActionEquiv φ A B) (x : Multiplicative A) :
    e.toMultiplicative x = Multiplicative.ofAdd (e x.toAdd) := (rfl)

/-- Inverse transport from `MulDistribMulActionEquiv φ (Multiplicative A) (Multiplicative B)` back
to `DistribMulActionEquiv φ A B`. -/
def MulDistribMulActionEquiv.ofMultiplicative {A B : Type*} [AddMonoid A] [AddMonoid B]
    [DistribMulAction M A] [DistribMulAction N B] {φ : M →* N}
    (e : MulDistribMulActionEquiv φ (Multiplicative A) (Multiplicative B)) :
    DistribMulActionEquiv φ A B :=
  ⟨AddEquiv.toMultiplicative.symm e.toMulEquiv,
    fun g a ↦ congrArg Multiplicative.toAdd (map_smulₛₗ e g (Multiplicative.ofAdd a))⟩

/-- Applying `e.ofMultiplicative` conjugates `e` by `Multiplicative.ofAdd` and
`Multiplicative.toAdd`. -/
@[simp] theorem MulDistribMulActionEquiv.ofMultiplicative_apply {A B : Type*}
    [AddMonoid A] [AddMonoid B] [DistribMulAction M A] [DistribMulAction N B] {φ : M →* N}
    (e : MulDistribMulActionEquiv φ (Multiplicative A) (Multiplicative B)) (a : A) :
    e.ofMultiplicative a = (e (Multiplicative.ofAdd a)).toAdd := (rfl)

/-- Canonical bijection `MulDistribMulActionEquiv φ A B ≃
DistribMulActionEquiv φ (Additive A) (Additive B)`. -/
def MulDistribMulActionEquiv.toAdditiveEquiv {A B : Type*} [Monoid A] [Monoid B]
    [MulDistribMulAction M A] [MulDistribMulAction N B] (φ : M →* N) :
    MulDistribMulActionEquiv φ A B ≃ DistribMulActionEquiv φ (Additive A) (Additive B) where
  toFun := MulDistribMulActionEquiv.toAdditive
  invFun := DistribMulActionEquiv.ofAdditive
  left_inv _ := MulDistribMulActionEquiv.ext fun _ ↦ rfl
  right_inv _ := DistribMulActionEquiv.ext fun _ ↦ rfl

/-- Applying `MulDistribMulActionEquiv.toAdditiveEquiv φ` returns `e.toAdditive`. -/
@[simp] theorem MulDistribMulActionEquiv.toAdditiveEquiv_apply {A B : Type*} [Monoid A] [Monoid B]
    [MulDistribMulAction M A] [MulDistribMulAction N B] (φ : M →* N)
    (e : MulDistribMulActionEquiv φ A B) : toAdditiveEquiv φ e = e.toAdditive := (rfl)

/-- Applying `(MulDistribMulActionEquiv.toAdditiveEquiv φ).symm` returns `e.ofAdditive`. -/
@[simp] theorem MulDistribMulActionEquiv.toAdditiveEquiv_symm_apply {A B : Type*}
    [Monoid A] [Monoid B] [MulDistribMulAction M A] [MulDistribMulAction N B] (φ : M →* N)
    (e : DistribMulActionEquiv φ (Additive A) (Additive B)) :
    (toAdditiveEquiv φ).symm e = e.ofAdditive := (rfl)

/-- Canonical bijection `DistribMulActionEquiv φ A B ≃
MulDistribMulActionEquiv φ (Multiplicative A) (Multiplicative B)`. -/
def DistribMulActionEquiv.toMultiplicativeEquiv {A B : Type*} [AddMonoid A] [AddMonoid B]
    [DistribMulAction M A] [DistribMulAction N B] (φ : M →* N) :
    DistribMulActionEquiv φ A B ≃
      MulDistribMulActionEquiv φ (Multiplicative A) (Multiplicative B) where
  toFun := DistribMulActionEquiv.toMultiplicative
  invFun := MulDistribMulActionEquiv.ofMultiplicative
  left_inv _ := DistribMulActionEquiv.ext fun _ ↦ rfl
  right_inv _ := MulDistribMulActionEquiv.ext fun _ ↦ rfl

/-- Applying `DistribMulActionEquiv.toMultiplicativeEquiv φ` returns `e.toMultiplicative`. -/
@[simp] theorem DistribMulActionEquiv.toMultiplicativeEquiv_apply {A B : Type*}
    [AddMonoid A] [AddMonoid B] [DistribMulAction M A] [DistribMulAction N B] (φ : M →* N)
    (e : DistribMulActionEquiv φ A B) : toMultiplicativeEquiv φ e = e.toMultiplicative := (rfl)

/-- Applying `(DistribMulActionEquiv.toMultiplicativeEquiv φ).symm` returns
`e.ofMultiplicative`. -/
@[simp] theorem DistribMulActionEquiv.toMultiplicativeEquiv_symm_apply {A B : Type*}
    [AddMonoid A] [AddMonoid B] [DistribMulAction M A] [DistribMulAction N B] (φ : M →* N)
    (e : MulDistribMulActionEquiv φ (Multiplicative A) (Multiplicative B)) :
    (toMultiplicativeEquiv φ).symm e = e.ofMultiplicative := (rfl)

variable (M) in
/-- `toAdditive` preserves identity equivalences (`refl`). -/
@[simp] theorem MulDistribMulActionEquiv.toAdditive_refl (A : Type*) [Monoid A]
    [MulDistribMulAction M A] :
    (MulDistribMulActionEquiv.refl M A).toAdditive =
      DistribMulActionEquiv.refl M (Additive A) := DistribMulActionEquiv.ext fun _ ↦ rfl

/-- `toAdditive` commutes with composition (`trans`). -/
@[simp] theorem MulDistribMulActionEquiv.toAdditive_trans {A B C : Type*}
    [Monoid A] [Monoid B] [Monoid C] [MulDistribMulAction M A] [MulDistribMulAction N B]
    [MulDistribMulAction P C] {φ : M →* N} {ψ : N →* P}
    (e₁ : MulDistribMulActionEquiv φ A B) (e₂ : MulDistribMulActionEquiv ψ B C) :
    (e₁.trans e₂).toAdditive = DistribMulActionEquiv.trans e₁.toAdditive e₂.toAdditive :=
  DistribMulActionEquiv.ext fun _ ↦ rfl

/-- `toAdditive` commutes with inversion (`symm`) along `φ : M ≃* N`. -/
@[simp] theorem MulDistribMulActionEquiv.toAdditive_symm {A B : Type*} [Monoid A] [Monoid B]
    [MulDistribMulAction M A] [MulDistribMulAction N B] (φ : M ≃* N)
    (e : MulDistribMulActionEquiv (φ : M →* N) A B) :
    (e.symm φ).toAdditive = DistribMulActionEquiv.symm φ e.toAdditive :=
  DistribMulActionEquiv.ext fun _ ↦ rfl

variable (M) in
/-- `toMultiplicative` preserves identity equivalences (`refl`). -/
@[simp] theorem DistribMulActionEquiv.toMultiplicative_refl (A : Type*) [AddMonoid A]
    [DistribMulAction M A] :
    (DistribMulActionEquiv.refl M A).toMultiplicative =
      MulDistribMulActionEquiv.refl M (Multiplicative A) :=
  MulDistribMulActionEquiv.ext fun _ ↦ rfl

/-- `toMultiplicative` commutes with composition (`trans`). -/
@[simp] theorem DistribMulActionEquiv.toMultiplicative_trans {A B C : Type*}
    [AddMonoid A] [AddMonoid B] [AddMonoid C] [DistribMulAction M A] [DistribMulAction N B]
    [DistribMulAction P C] {φ : M →* N} {ψ : N →* P}
    (e₁ : DistribMulActionEquiv φ A B) (e₂ : DistribMulActionEquiv ψ B C) :
    (e₁.trans e₂).toMultiplicative =
      MulDistribMulActionEquiv.trans e₁.toMultiplicative e₂.toMultiplicative :=
  MulDistribMulActionEquiv.ext fun _ ↦ rfl

/-- `toMultiplicative` commutes with inversion (`symm`) along `φ : M ≃* N`. -/
@[simp] theorem DistribMulActionEquiv.toMultiplicative_symm {A B : Type*}
    [AddMonoid A] [AddMonoid B] [DistribMulAction M A] [DistribMulAction N B] (φ : M ≃* N)
    (e : DistribMulActionEquiv (φ : M →* N) A B) :
    (e.symm φ).toMultiplicative = MulDistribMulActionEquiv.symm φ e.toMultiplicative :=
  MulDistribMulActionEquiv.ext fun _ ↦ rfl

variable (M) in
/-- Additive–multiplicative identification of fixed-point submonoids. -/
def FixedPoints.additiveSubmonoidEquiv (A : Type*) [Monoid A] [MulDistribMulAction M A] :
    Additive (FixedPoints.submonoid M A) ≃+ FixedPoints.addSubmonoid M (Additive A) where
  toFun x := ⟨Additive.ofMul x.toMul.1, fun m ↦ congrArg Additive.ofMul (x.toMul.2 m)⟩
  invFun y := Additive.ofMul ⟨y.1.toMul, fun m ↦ congrArg Additive.toMul (y.2 m)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Coercing `FixedPoints.additiveSubmonoidEquiv M A (Additive.ofMul x)` to `Additive A`. -/
@[simp] theorem FixedPoints.coe_additiveSubmonoidEquiv_ofMul {A : Type*} [Monoid A]
    [MulDistribMulAction M A] (x : FixedPoints.submonoid M A) :
    (FixedPoints.additiveSubmonoidEquiv M A (Additive.ofMul x) : Additive A) =
      Additive.ofMul (x : A) := (rfl)

/-- Inverse evaluation of `FixedPoints.additiveSubmonoidEquiv` after `Additive.toMul`. -/
@[simp] theorem FixedPoints.coe_toMul_additiveSubmonoidEquiv_symm_apply {A : Type*} [Monoid A]
    [MulDistribMulAction M A] (y : FixedPoints.addSubmonoid M (Additive A)) :
    (((FixedPoints.additiveSubmonoidEquiv M A).symm y).toMul : A) = (y : Additive A).toMul :=
  (rfl)

variable (M) in
/-- Additive–multiplicative identification of fixed-point groups. -/
def FixedPoints.additiveSubgroupEquiv (G' : Type*) [Group G'] [MulDistribMulAction M G'] :
    Additive (FixedPoints.subgroup M G') ≃+ FixedPoints.addSubgroup M (Additive G') :=
  FixedPoints.additiveSubmonoidEquiv M G'

/-- Coercing `FixedPoints.additiveSubgroupEquiv M G' (Additive.ofMul x)` to `Additive G'`. -/
@[simp] theorem FixedPoints.coe_additiveSubgroupEquiv_ofMul {G' : Type*} [Group G']
    [MulDistribMulAction M G'] (x : FixedPoints.subgroup M G') :
    (FixedPoints.additiveSubgroupEquiv M G' (Additive.ofMul x) : Additive G') =
      Additive.ofMul (x : G') := (rfl)

/-- Inverse evaluation of `FixedPoints.additiveSubgroupEquiv` after `Additive.toMul`. -/
@[simp] theorem FixedPoints.coe_toMul_additiveSubgroupEquiv_symm_apply {G' : Type*} [Group G']
    [MulDistribMulAction M G'] (y : FixedPoints.addSubgroup M (Additive G')) :
    (((FixedPoints.additiveSubgroupEquiv M G').symm y).toMul : G') = (y : Additive G').toMul :=
  (rfl)

variable (M) in
/-- Multiplicative–additive identification of fixed-point additive submonoids. -/
def FixedPoints.multiplicativeAddSubmonoidEquiv (A : Type*) [AddMonoid A] [DistribMulAction M A] :
    Multiplicative (FixedPoints.addSubmonoid M A) ≃*
      FixedPoints.submonoid M (Multiplicative A) where
  toFun x := ⟨Multiplicative.ofAdd x.toAdd.1, fun m ↦ congrArg Multiplicative.ofAdd (x.toAdd.2 m)⟩
  invFun y := Multiplicative.ofAdd ⟨y.1.toAdd, fun m ↦ congrArg Multiplicative.toAdd (y.2 m)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Coercing `FixedPoints.multiplicativeAddSubmonoidEquiv M A (Multiplicative.ofAdd x)`. -/
@[simp] theorem FixedPoints.coe_multiplicativeAddSubmonoidEquiv_ofAdd {A : Type*} [AddMonoid A]
    [DistribMulAction M A] (x : FixedPoints.addSubmonoid M A) :
    (FixedPoints.multiplicativeAddSubmonoidEquiv M A (Multiplicative.ofAdd x) :
        Multiplicative A) = Multiplicative.ofAdd (x : A) := (rfl)

/-- Inverse evaluation of `FixedPoints.multiplicativeAddSubmonoidEquiv` via `.toAdd`. -/
@[simp] theorem FixedPoints.coe_toAdd_multiplicativeAddSubmonoidEquiv_symm_apply {A : Type*}
    [AddMonoid A] [DistribMulAction M A] (y : FixedPoints.submonoid M (Multiplicative A)) :
    (((FixedPoints.multiplicativeAddSubmonoidEquiv M A).symm y).toAdd : A) =
      (y : Multiplicative A).toAdd := (rfl)

variable (M) in
/-- Multiplicative–additive identification of fixed-point additive subgroups. -/
def FixedPoints.multiplicativeAddSubgroupEquiv (G' : Type*) [AddGroup G']
    [DistribMulAction M G'] :
    Multiplicative (FixedPoints.addSubgroup M G') ≃*
      FixedPoints.subgroup M (Multiplicative G') :=
  FixedPoints.multiplicativeAddSubmonoidEquiv M G'

/-- Coercing `FixedPoints.multiplicativeAddSubgroupEquiv M G' (Multiplicative.ofAdd x)`. -/
@[simp] theorem FixedPoints.coe_multiplicativeAddSubgroupEquiv_ofAdd {G' : Type*} [AddGroup G']
    [DistribMulAction M G'] (x : FixedPoints.addSubgroup M G') :
    (FixedPoints.multiplicativeAddSubgroupEquiv M G' (Multiplicative.ofAdd x) :
        Multiplicative G') = Multiplicative.ofAdd (x : G') := (rfl)

/-- Inverse evaluation of `FixedPoints.multiplicativeAddSubgroupEquiv` via `.toAdd`. -/
@[simp] theorem FixedPoints.coe_toAdd_multiplicativeAddSubgroupEquiv_symm_apply {G' : Type*}
    [AddGroup G'] [DistribMulAction M G'] (y : FixedPoints.subgroup M (Multiplicative G')) :
    (((FixedPoints.multiplicativeAddSubgroupEquiv M G').symm y).toAdd : G') =
      (y : Multiplicative G').toAdd := (rfl)

end EquivDuality

end TypeTagDuality

/-! ### 4. Bivariant automorphism actions on `A →ₐ[K] B` -/

namespace AlgEquiv

section Bivariant

variable {K A B : Type*} [CommSemiring K] [Semiring A] [Semiring B] [Algebra K A] [Algebra K B]

/-- Scoped left precomposition action of `(A ≃ₐ[K] A)ᵐᵒᵖ` on `A →ₐ[K] B`:
`MulOpposite.op τ • f = f.comp τ.toAlgHom`. -/
scoped instance mulActionOpAlgHom : MulAction (A ≃ₐ[K] A)ᵐᵒᵖ (A →ₐ[K] B) where
  smul τ f := f.comp τ.unop.toAlgHom
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Definitional unfolding of the precomposition action of `MulOpposite.op τ` on `f : A →ₐ[K] B`. -/
theorem op_smul_algHom_def (τ : A ≃ₐ[K] A) (f : A →ₐ[K] B) :
    MulOpposite.op τ • f = f.comp τ.toAlgHom := (rfl)

/-- Evaluating the precomposition action on `MulOpposite.op τ`. -/
theorem op_smul_algHom_apply (τ : A ≃ₐ[K] A) (f : A →ₐ[K] B) (a : A) :
    (MulOpposite.op τ • f) a = f (τ a) := (rfl)

/-- Pointwise evaluation of the precomposition action of `τ : (A ≃ₐ[K] A)ᵐᵒᵖ` on `f : A →ₐ[K] B`. -/
theorem unop_smul_algHom_apply (τ : (A ≃ₐ[K] A)ᵐᵒᵖ) (f : A →ₐ[K] B) (a : A) :
    (τ • f) a = f (τ.unop a) := (rfl)

scoped[PaperLib.AlgEquiv] attribute [simp] PaperLib.AlgEquiv.unop_smul_algHom_apply

/-- Scoped commutativity of postcomposition by `B ≃ₐ[K] B` and precomposition by `(A ≃ₐ[K] A)ᵐᵒᵖ`
on `A →ₐ[K] B`. -/
scoped instance smulCommClassAlgHom :
    SMulCommClass (B ≃ₐ[K] B) (A ≃ₐ[K] A)ᵐᵒᵖ (A →ₐ[K] B) where
  smul_comm _ _ _ := rfl

/-- Scoped symmetric `SMulCommClass` instance for precomposition and postcomposition on
`A →ₐ[K] B`. -/
scoped instance smulCommClassOpAlgHom :
    SMulCommClass (A ≃ₐ[K] A)ᵐᵒᵖ (B ≃ₐ[K] B) (A →ₐ[K] B) :=
  SMulCommClass.symm _ _ _

/-- Scoped descended left action of `(A ≃ₐ[K] A)ᵐᵒᵖ` on the postcomposition orbit space
`(A →ₐ[K] B) / (B ≃ₐ[K] B)`. -/
scoped instance mulActionOpOrbitPost :
    MulAction (A ≃ₐ[K] A)ᵐᵒᵖ (MulAction.orbitRel.Quotient (B ≃ₐ[K] B) (A →ₐ[K] B)) where
  smul τ := Quotient.map' (τ • ·) fun _ g ⟨σ, hσ⟩ ↦
    ⟨σ, by dsimp at hσ ⊢; rw [← hσ, smul_comm σ τ g]⟩
  one_smul := Quotient.ind' fun f ↦ congrArg Quotient.mk'' (one_smul _ f)
  mul_smul τ₁ τ₂ := Quotient.ind' fun f ↦ congrArg Quotient.mk'' (mul_smul τ₁ τ₂ f)

/-- Action of `(A ≃ₐ[K] A)ᵐᵒᵖ` on a postcomposition orbit representative `Quotient.mk'' f`. -/
theorem smul_orbitPost_mk (τ : (A ≃ₐ[K] A)ᵐᵒᵖ) (f : A →ₐ[K] B) :
    τ • (Quotient.mk'' f : MulAction.orbitRel.Quotient (B ≃ₐ[K] B) (A →ₐ[K] B)) =
      Quotient.mk'' (τ • f) := (rfl)

scoped[PaperLib.AlgEquiv] attribute [simp] PaperLib.AlgEquiv.smul_orbitPost_mk

/-- Scoped descended left action of `B ≃ₐ[K] B` on the precomposition orbit space
`(A →ₐ[K] B) / (A ≃ₐ[K] A)ᵐᵒᵖ`. -/
scoped instance mulActionOrbitPre :
    MulAction (B ≃ₐ[K] B) (MulAction.orbitRel.Quotient (A ≃ₐ[K] A)ᵐᵒᵖ (A →ₐ[K] B)) where
  smul σ := Quotient.map' (σ • ·) fun _ g ⟨τ, hτ⟩ ↦
    ⟨τ, by dsimp at hτ ⊢; rw [← hτ, smul_comm τ σ g]⟩
  one_smul := Quotient.ind' fun f ↦ congrArg Quotient.mk'' (one_smul _ f)
  mul_smul σ₁ σ₂ := Quotient.ind' fun f ↦ congrArg Quotient.mk'' (mul_smul σ₁ σ₂ f)

/-- Action of `B ≃ₐ[K] B` on a precomposition orbit representative `Quotient.mk'' f`. -/
theorem smul_orbitPre_mk (σ : B ≃ₐ[K] B) (f : A →ₐ[K] B) :
    σ • (Quotient.mk'' f : MulAction.orbitRel.Quotient (A ≃ₐ[K] A)ᵐᵒᵖ (A →ₐ[K] B)) =
      Quotient.mk'' (σ • f) := (rfl)

scoped[PaperLib.AlgEquiv] attribute [simp] PaperLib.AlgEquiv.smul_orbitPre_mk

/-- Canonical double-orbit symmetry bijection
`((A →ₐ[K] B) / (B ≃ₐ[K] B)) / (A ≃ₐ[K] A)ᵐᵒᵖ ≃
((A →ₐ[K] B) / (A ≃ₐ[K] A)ᵐᵒᵖ) / (B ≃ₐ[K] B)`. -/
def algHomDoubleOrbitComm :
    MulAction.orbitRel.Quotient (A ≃ₐ[K] A)ᵐᵒᵖ
        (MulAction.orbitRel.Quotient (B ≃ₐ[K] B) (A →ₐ[K] B)) ≃
      MulAction.orbitRel.Quotient (B ≃ₐ[K] B)
        (MulAction.orbitRel.Quotient (A ≃ₐ[K] A)ᵐᵒᵖ (A →ₐ[K] B)) where
  toFun := Quotient.lift
    (Quotient.lift (fun f ↦ Quotient.mk'' (Quotient.mk'' f))
      fun _ _ ⟨σ, hσ⟩ ↦ by dsimp at hσ; subst hσ; exact Quotient.sound' ⟨σ, rfl⟩)
    fun _ q₂ ⟨τ, hτ⟩ ↦ by
      induction q₂ using Quotient.inductionOn' with | h _ =>
      dsimp at hτ; subst hτ; exact congrArg Quotient.mk'' (Quotient.sound' ⟨τ, rfl⟩)
  invFun := Quotient.lift
    (Quotient.lift (fun f ↦ Quotient.mk'' (Quotient.mk'' f))
      fun _ _ ⟨τ, hτ⟩ ↦ by dsimp at hτ; subst hτ; exact Quotient.sound' ⟨τ, rfl⟩)
    fun _ q₂ ⟨σ, hσ⟩ ↦ by
      induction q₂ using Quotient.inductionOn' with | h _ =>
      dsimp at hσ; subst hσ; exact congrArg Quotient.mk'' (Quotient.sound' ⟨σ, rfl⟩)
  left_inv := Quotient.ind' <| Quotient.ind' fun _ ↦ rfl
  right_inv := Quotient.ind' <| Quotient.ind' fun _ ↦ rfl

/-- Evaluation of `algHomDoubleOrbitComm` on a double-orbit representative. -/
@[simp] theorem algHomDoubleOrbitComm_mk (f : A →ₐ[K] B) :
    algHomDoubleOrbitComm (Quotient.mk'' (Quotient.mk'' f)) =
      Quotient.mk'' (Quotient.mk'' f) := (rfl)

/-- Evaluation of `algHomDoubleOrbitComm.symm` on a double-orbit representative. -/
@[simp] theorem algHomDoubleOrbitComm_symm_mk (f : A →ₐ[K] B) :
    algHomDoubleOrbitComm.symm (Quotient.mk'' (Quotient.mk'' f)) =
      Quotient.mk'' (Quotient.mk'' f) := (rfl)

/-- If `f : A →ₐ[K] B` is injective, its precomposition stabilizer in `(A ≃ₐ[K] A)ᵐᵒᵖ` is `⊥`. -/
theorem stabilizer_op_algHom_eq_bot_of_injective {f : A →ₐ[K] B} (hf : Function.Injective f) :
    MulAction.stabilizer (A ≃ₐ[K] A)ᵐᵒᵖ f = ⊥ := by
  rw [eq_bot_iff]; intro τ hτ; rw [Subgroup.mem_bot]
  apply MulOpposite.unop_injective; ext a; exact hf (AlgHom.congr_fun hτ a)

/-- If `f : A →ₐ[K] B` is surjective, its postcomposition stabilizer in `B ≃ₐ[K] B` is `⊥`. -/
theorem stabilizer_algHom_eq_bot_of_surjective {f : A →ₐ[K] B} (hf : Function.Surjective f) :
    MulAction.stabilizer (B ≃ₐ[K] B) f = ⊥ := by
  rw [eq_bot_iff]; intro σ hσ; rw [Subgroup.mem_bot]
  ext b; obtain ⟨a, rfl⟩ := hf b; exact AlgHom.congr_fun hσ a

/-- Semiring-level generalization of `TauCeti.FieldTheory.faithfulSMul_of_normalClosure_eq_top`:
when `⋃ f : A →ₐ[K] B, Set.range f` generates `B` as a `K`-algebra, the postcomposition action of
`B ≃ₐ[K] B` on `A →ₐ[K] B` is faithful. -/
theorem faithfulSMul_algHom_of_adjoin_eq_top
    (hgen : Algebra.adjoin K (⋃ f : A →ₐ[K] B, Set.range f) = ⊤) :
    FaithfulSMul (B ≃ₐ[K] B) (A →ₐ[K] B) where
  eq_of_smul_eq_smul {σ₁ σ₂} h := by
    have hle : (⊤ : Subalgebra K B) ≤ AlgHom.equalizer σ₁.toAlgHom σ₂.toAlgHom := by
      rw [← hgen, Algebra.adjoin_le_iff]
      rintro b ⟨_, ⟨f, rfl⟩, a, rfl⟩; exact AlgHom.congr_fun (h f) a
    ext b; exact hle trivial

end Bivariant

section Witness

private def swapRatProdAlgEquiv : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.prodComm) fun _ ↦ rfl

private theorem swapRatProdAlgEquiv_ne_one : swapRatProdAlgEquiv ≠ 1 := fun h ↦
  zero_ne_one (Prod.ext_iff.mp
    (congrArg (fun σ : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) ↦ σ (1, 0)) h)).1

private theorem op_swapRatProdAlgEquiv_smul_fst :
    MulOpposite.op swapRatProdAlgEquiv • AlgHom.fst ℚ ℚ ℚ = AlgHom.snd ℚ ℚ ℚ :=
  AlgHom.ext fun _ ↦ rfl

example :
    Nontrivial ((ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)) ∧
      FaithfulSMul ((ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)) ((ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ)) ∧
      MulOpposite.op swapRatProdAlgEquiv • AlgHom.fst ℚ ℚ ℚ ≠ AlgHom.fst ℚ ℚ ℚ := by
  refine ⟨⟨swapRatProdAlgEquiv, 1, swapRatProdAlgEquiv_ne_one⟩, ?_, fun h ↦ ?_⟩
  · exact faithfulSMul_algHom_of_adjoin_eq_top (eq_top_iff.mpr fun p _ ↦
      Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨AlgHom.id ℚ (ℚ × ℚ), p, rfl⟩))
  · have h10 := AlgHom.congr_fun h ((1 : ℚ), (0 : ℚ))
    rw [op_swapRatProdAlgEquiv_smul_fst] at h10; exact zero_ne_one h10

end Witness

end AlgEquiv

/-! ### 5. Enumeration-independent invariants of `Equiv.permutationRepresentation` -/

namespace Equiv

section PermRepInvariants

variable {G X B : Type*} [Group G] [MulAction G X]

/-- Pointwise fixedness correspondence for `e.permutationRepresentation`: `e x` is fixed by
`e.permutationRepresentation g` iff `x` is fixed by `g`. -/
theorem mem_fixedBy_permutationRepresentation_iff (e : X ≃ B) (g : G) (x : X) :
    e x ∈ MulAction.fixedBy B (e.permutationRepresentation g) ↔ x ∈ MulAction.fixedBy X g := by
  simp [MulAction.mem_fixedBy, Equiv.Perm.smul_def]

/-- Restriction of an enumeration `e : X ≃ B` to a bijection
`MulAction.fixedBy X g ≃ MulAction.fixedBy B (e.permutationRepresentation g)` on fixed-point
sets. -/
def fixedByPermutationRepresentationEquiv (e : X ≃ B) (g : G) :
    MulAction.fixedBy X g ≃ MulAction.fixedBy B (e.permutationRepresentation g) where
  toFun x := ⟨e x.1, (mem_fixedBy_permutationRepresentation_iff e g x.1).mpr x.2⟩
  invFun b := ⟨e.symm b.1, (mem_fixedBy_permutationRepresentation_iff e g (e.symm b.1)).mp
    (by simpa only [e.apply_symm_apply] using b.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

/-- Coercing `fixedByPermutationRepresentationEquiv e g x` to `B` agrees with `e x`. -/
@[simp] theorem coe_fixedByPermutationRepresentationEquiv_apply (e : X ≃ B) (g : G)
    (x : MulAction.fixedBy X g) : (fixedByPermutationRepresentationEquiv e g x : B) = e x := (rfl)

/-- Coercing `(fixedByPermutationRepresentationEquiv e g).symm b` to `X` agrees with `e.symm b`. -/
@[simp] theorem coe_fixedByPermutationRepresentationEquiv_symm_apply (e : X ≃ B) (g : G)
    (b : MulAction.fixedBy B (e.permutationRepresentation g)) :
    ((fixedByPermutationRepresentationEquiv e g).symm b : X) = e.symm b := (rfl)

/-- Cardinality of fixed points is preserved by `e.permutationRepresentation` (`Nat.card`). -/
theorem natCard_fixedBy_permutationRepresentation (e : X ≃ B) (g : G) :
    Nat.card (MulAction.fixedBy B (e.permutationRepresentation g)) =
      Nat.card (MulAction.fixedBy X g) :=
  (Nat.card_congr (fixedByPermutationRepresentationEquiv e g)).symm

/-- Bijection `(MulAction.fixedBy X g)ᶜ ≃ (MulAction.fixedBy B (e.permutationRepresentation g))ᶜ`
on moved-point complements. -/
def movedByPermutationRepresentationEquiv (e : X ≃ B) (g : G) :
    ((MulAction.fixedBy X g)ᶜ : Set X) ≃
      ((MulAction.fixedBy B (e.permutationRepresentation g))ᶜ : Set B) where
  toFun x := ⟨e x.1, fun hb ↦ x.2 ((mem_fixedBy_permutationRepresentation_iff e g x.1).mp hb)⟩
  invFun b := ⟨e.symm b.1, fun hx ↦ b.2 <| by
    have := (mem_fixedBy_permutationRepresentation_iff e g (e.symm b.1)).mpr hx
    rwa [e.apply_symm_apply] at this⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

/-- Coercing `movedByPermutationRepresentationEquiv e g x` to `B` agrees with `e x`. -/
@[simp] theorem coe_movedByPermutationRepresentationEquiv_apply (e : X ≃ B) (g : G)
    (x : ((MulAction.fixedBy X g)ᶜ : Set X)) :
    (movedByPermutationRepresentationEquiv e g x : B) = e x := (rfl)

/-- Coercing `(movedByPermutationRepresentationEquiv e g).symm b` to `X` agrees with `e.symm b`. -/
@[simp] theorem coe_movedByPermutationRepresentationEquiv_symm_apply (e : X ≃ B) (g : G)
    (b : ((MulAction.fixedBy B (e.permutationRepresentation g))ᶜ : Set B)) :
    ((movedByPermutationRepresentationEquiv e g).symm b : X) = e.symm b := (rfl)

/-- An enumeration `e : X ≃ B` as a `MulActionSemiEquiv` along `rangeRestrict`. -/
def permutationRepresentationSemiEquiv (e : X ≃ B) :
    MulActionSemiEquiv (e.permutationRepresentation (G := G)).rangeRestrict X B where
  toEquiv := e
  map_smul' g x := by
    change e (g • x) = (e.permutationRepresentation g) (e x)
    rw [_root_.Equiv.permutationRepresentation_apply, e.symm_apply_apply]

/-- Evaluating `permutationRepresentationSemiEquiv e` at `x : X` agrees with `e x`. -/
@[simp] theorem permutationRepresentationSemiEquiv_apply (e : X ≃ B) (x : X) :
    permutationRepresentationSemiEquiv (G := G) e x = e x := (rfl)

/-- Orbit-space bijection `X / G ≃ B / (e.permutationRepresentation).range`. -/
def orbitQuotientPermutationRepresentationRangeEquiv (e : X ≃ B) :
    MulAction.orbitRel.Quotient G X ≃
      MulAction.orbitRel.Quotient (e.permutationRepresentation (G := G)).range B where
  toFun := Quotient.map' e fun x y ⟨g, hg⟩ ↦
    ⟨⟨e.permutationRepresentation g, g, rfl⟩, by
      dsimp at hg ⊢; change e.permutationRepresentation g (e y) = e x
      rw [_root_.Equiv.permutationRepresentation_apply, e.symm_apply_apply, hg]⟩
  invFun := Quotient.map' e.symm fun b₁ b₂ ⟨⟨_, g, rfl⟩, hg⟩ ↦
    ⟨g, by
      dsimp at hg ⊢
      have h' : e (g • e.symm b₂) = b₁ := by
        rwa [← _root_.Equiv.permutationRepresentation_apply]
      rw [← h', e.symm_apply_apply]⟩
  left_inv := Quotient.ind' fun x ↦ congrArg Quotient.mk'' (e.symm_apply_apply x)
  right_inv := Quotient.ind' fun b ↦ congrArg Quotient.mk'' (e.apply_symm_apply b)

/-- Forward evaluation of `orbitQuotientPermutationRepresentationRangeEquiv` on `Quotient.mk''`. -/
@[simp] theorem orbitQuotientPermutationRepresentationRangeEquiv_mk (e : X ≃ B) (x : X) :
    orbitQuotientPermutationRepresentationRangeEquiv (G := G) e (Quotient.mk'' x) =
      Quotient.mk'' (e x) := (rfl)

/-- Inverse evaluation of `orbitQuotientPermutationRepresentationRangeEquiv` on `Quotient.mk''`. -/
@[simp] theorem orbitQuotientPermutationRepresentationRangeEquiv_symm_mk (e : X ≃ B) (b : B) :
    (orbitQuotientPermutationRepresentationRangeEquiv (G := G) e).symm (Quotient.mk'' b) =
      Quotient.mk'' (e.symm b) := (rfl)

/-- Orbit-count invariance: `Nat.card` of `B / range` equals `Nat.card` of `X / G`. -/
theorem natCard_orbitQuotient_permutationRepresentation_range (e : X ≃ B) :
    Nat.card (MulAction.orbitRel.Quotient (e.permutationRepresentation (G := G)).range B) =
      Nat.card (MulAction.orbitRel.Quotient G X) :=
  (Nat.card_congr (orbitQuotientPermutationRepresentationRangeEquiv (G := G) e)).symm

scoped[PaperLib.Equiv] attribute [simp]
  PaperLib.Equiv.natCard_orbitQuotient_permutationRepresentation_range

/-- Orbit-space bijection `X / G ≃ B / G` via `MulAction.compHom B e.permutationRepresentation`. -/
def orbitQuotientPermutationRepresentationEquiv (e : X ≃ B) :
    let _ := MulAction.compHom B (e.permutationRepresentation (G := G))
    MulAction.orbitRel.Quotient G X ≃ MulAction.orbitRel.Quotient G B :=
  let _ := MulAction.compHom B (e.permutationRepresentation (G := G))
  TauCeti.MulAction.orbitRelQuotientCongr (MulEquiv.refl G) e fun g x ↦ by
    change e (g • x) = e.permutationRepresentation g (e x)
    rw [_root_.Equiv.permutationRepresentation_apply, e.symm_apply_apply]

/-- Forward evaluation of `orbitQuotientPermutationRepresentationEquiv` on `Quotient.mk''`. -/
@[simp] theorem orbitQuotientPermutationRepresentationEquiv_mk (e : X ≃ B) (x : X) :
    let _ := MulAction.compHom B (e.permutationRepresentation (G := G))
    orbitQuotientPermutationRepresentationEquiv (G := G) e (Quotient.mk'' x) =
      Quotient.mk'' (e x) :=
  let _ := MulAction.compHom B (e.permutationRepresentation (G := G))
  TauCeti.MulAction.orbitRelQuotientCongr_mk (MulEquiv.refl G) e _ x

/-- Inverse evaluation of `orbitQuotientPermutationRepresentationEquiv` on `Quotient.mk''`. -/
@[simp] theorem orbitQuotientPermutationRepresentationEquiv_symm_mk (e : X ≃ B) (b : B) :
    let _ := MulAction.compHom B (e.permutationRepresentation (G := G))
    (orbitQuotientPermutationRepresentationEquiv (G := G) e).symm (Quotient.mk'' b) =
      Quotient.mk'' (e.symm b) :=
  let _ := MulAction.compHom B (e.permutationRepresentation (G := G))
  TauCeti.MulAction.orbitRelQuotientCongr_symm_mk (MulEquiv.refl G) e _ b

/-- Orbit-count invariance `Nat.card (B / G) = Nat.card (X / G)` under `compHom`. -/
theorem natCard_orbitQuotient_permutationRepresentation (e : X ≃ B) :
    let _ := MulAction.compHom B (e.permutationRepresentation (G := G))
    Nat.card (MulAction.orbitRel.Quotient G B) = Nat.card (MulAction.orbitRel.Quotient G X) :=
  let _ := MulAction.compHom B (e.permutationRepresentation (G := G))
  (Nat.card_congr (orbitQuotientPermutationRepresentationEquiv (G := G) e)).symm

/-- Finite-support equivalence for `e.permutationRepresentation g` on arbitrary carriers. -/
theorem mem_finitary_permutationRepresentation_iff (e : X ≃ B) (g : G) :
    e.permutationRepresentation g ∈ Equiv.Perm.finitary B ↔
      (MulAction.fixedBy X g)ᶜ.Finite := by
  rw [Equiv.Perm.mem_finitary, ← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact ⟨fun h ↦ @Finite.of_equiv _ _ h (movedByPermutationRepresentationEquiv e g).symm,
    fun h ↦ @Finite.of_equiv _ _ h (movedByPermutationRepresentationEquiv e g)⟩

/-- Finiteness of the moved-point set is preserved by `e.permutationRepresentation`. -/
theorem finite_compl_fixedBy_permutationRepresentation_iff (e : X ≃ B) (g : G) :
    (MulAction.fixedBy B (e.permutationRepresentation g))ᶜ.Finite ↔
      (MulAction.fixedBy X g)ᶜ.Finite :=
  Equiv.Perm.mem_finitary.symm.trans (mem_finitary_permutationRepresentation_iff e g)

scoped[PaperLib.Equiv] attribute [simp]
  PaperLib.Equiv.finite_compl_fixedBy_permutationRepresentation_iff

/-- On finite carriers, `Equiv.Perm.sign (e.permutationRepresentation g)` equals `sign toPerm`. -/
theorem sign_permutationRepresentation [Fintype X] [DecidableEq X] [Fintype B]
    [DecidableEq B] (e : X ≃ B) (g : G) :
    Equiv.Perm.sign (e.permutationRepresentation g) =
      Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm X) := by
  have h : e.permutationRepresentation g = e.permCongr (MulAction.toPerm g) := by ext b; simp
  rw [h, Equiv.Perm.sign_permCongr]

scoped[PaperLib.Equiv] attribute [simp] PaperLib.Equiv.sign_permutationRepresentation

/-- Two enumerations `e, e' : X ≃ B` assign identical signs to `g` on any finite type. -/
theorem sign_permutationRepresentation_eq [Fintype B] [DecidableEq B]
    (e e' : X ≃ B) (g : G) :
    Equiv.Perm.sign (e.permutationRepresentation g) =
      Equiv.Perm.sign (e'.permutationRepresentation g) := by
  rw [_root_.Equiv.permutationRepresentation_eq_conj e e' g, map_mul, map_mul, map_inv, mul_comm,
    ← mul_assoc, inv_mul_cancel, one_mul]

/-- On arbitrary carriers, finitary sign of `e.permutationRepresentation g` matches `toPerm g`. -/
theorem finitarySign_permutationRepresentation (e : X ≃ B) (g : G)
    (hg : (MulAction.fixedBy X g)ᶜ.Finite) :
    PaperLib.Equiv.Perm.finitarySign B
        ⟨e.permutationRepresentation g,
          (mem_finitary_permutationRepresentation_iff e g).mpr hg⟩ =
      PaperLib.Equiv.Perm.finitarySign X
        ⟨MulAction.toPerm g, Equiv.Perm.mem_finitary.mpr hg⟩ := by
  classical
  let σ : Equiv.Perm.finitary X := ⟨MulAction.toPerm g, Equiv.Perm.mem_finitary.mpr hg⟩
  let S : Finset X := PaperLib.Equiv.Perm.finitarySupport σ
  let F : Finset B := S.map e.toEmbedding
  have hS := PaperLib.Equiv.Perm.setOf_ne_subset_finitarySupport σ
  have hF : {b : B | e.permutationRepresentation g b ≠ b} ⊆ (F : Set B) := fun b hb ↦
    Finset.mem_coe.mpr <| Finset.mem_map.mpr ⟨e.symm b, PaperLib.Equiv.Perm.mem_finitarySupport.mpr
      fun hfix ↦ hb (by simp [σ] at hfix; simp [hfix]), e.apply_symm_apply b⟩
  rw [PaperLib.Equiv.Perm.finitarySign_eq_sign_restrictFinset _ F hF,
    PaperLib.Equiv.Perm.finitarySign_eq_sign_restrictFinset σ S hS]
  let b_eq : ↥S ≃ ↥F := ⟨fun x ↦ ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
    fun y ↦ ⟨e.symm y.1, by
      rcases Finset.mem_map.mp y.2 with ⟨x, hx, hex⟩
      rwa [← hex, Equiv.coe_toEmbedding, e.symm_apply_apply]⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
  exact (Equiv.Perm.sign_eq_sign_of_equiv
    (PaperLib.Equiv.Perm.restrictFinset σ.1 S hS)
    (PaperLib.Equiv.Perm.restrictFinset (e.permutationRepresentation g) F hF) b_eq
    fun x ↦ Subtype.ext (by simp [b_eq, σ])).symm

/-- Any two enumerations `e, e' : X ≃ B` assign identical finitary signs on arbitrary carriers. -/
theorem finitarySign_permutationRepresentation_eq (e e' : X ≃ B) (g : G)
    (hg : (MulAction.fixedBy X g)ᶜ.Finite) :
    PaperLib.Equiv.Perm.finitarySign B
        ⟨e.permutationRepresentation g,
          (mem_finitary_permutationRepresentation_iff e g).mpr hg⟩ =
      PaperLib.Equiv.Perm.finitarySign B ⟨e'.permutationRepresentation g,
        (mem_finitary_permutationRepresentation_iff e' g).mpr hg⟩ := by
  rw [finitarySign_permutationRepresentation e g hg, finitarySign_permutationRepresentation e' g hg]

end PermRepInvariants

end Equiv

end PaperLib

end
