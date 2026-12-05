/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Compact
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.CategoryTheory.Functor.Basic
public import TauCeti.Analysis.CStarAlgebra.Action.Equivariant

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.CStarAlgebra.Module.Gram

/-!
# `C*`-Correspondences, Katsura's Ideal, and Covariant Correspondence Categories

This module develops `CStarAlgCat` (`C*`), `CircleCStarAlgCat` (`C*_𝕋`), `CStarCorrespondence`
(`(X, A)`), Katsura's ideal `J_X`, correspondence morphisms `CStarCorrespondence.Hom` (`Corr*`),
Katsura's induced `⋆`-homomorphism `ψ^{(1)} : K(X) → K(Y)` (`Hom.compactMap`), covariant morphisms
(`Corr*_cov`), canonical embeddings of `C*`, and non-vacuity/separation witnesses.

## Main definitions

* `PaperLib.CStarAlgebra.CStarAlgCat`, `PaperLib.CStarAlgebra.CircleCStarAlgCat`,
  `PaperLib.CStarAlgebra.CircleCStarAlgCat.forget`.
* `PaperLib.CStarAlgebra.CStarCorrespondence`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.rightInner`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.self`.
* `PaperLib.CStarAlgebra.CStarCorrespondence.katsuraIdeal`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.toCLM`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.compactMap`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.IsCovariant`.
* `PaperLib.CStarAlgebra.CStarCorrespondence.Cov`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.ofCStarAlgFunctor`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.ofCStarAlgCovFunctor`.

## Main results

* `PaperLib.CStarAlgebra.CStarCorrespondence.mem_katsuraIdeal_iff`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.isClosed_katsuraIdeal`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.katsuraIdeal_self`.
* `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.map_right_smul`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.norm_mapVec_le`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.compactMap_rankOne`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.compactMap_id`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.compactMap_comp`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.compactMap_self_apply`.
* `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.isCovariant_self_iff`,
  `PaperLib.CStarAlgebra.CStarCorrespondence.Hom.isCovariant_ofStarAlgHom`.

## References

* T. Katsura, *On `C*`-algebras associated with `C*`-correspondences*, J. Funct. Anal. **217**
  (2004), 366--401, `doi:10.1016/j.jfa.2004.03.010`.
* N. J. Fowler, P. S. Muhly, and I. Raeburn, *Representations of Cuntz–Pimsner algebras*, Indiana
  Univ. Math. J. **52** (2003), 569--606, `doi:10.1512/iumj.2003.52.2125`.
* P. S. Muhly and M. Tomforde, *Adding tails to `C*`-correspondences*, Doc. Math. **9** (2004),
  79--106, `doi:10.4171/dm/158`.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra Matrix WithCStarModule
open MulOpposite CategoryTheory Filter Topology
open _root_.CStarModule _root_.CStarModule.AdjointableEnd

universe u

namespace PaperLib.CStarAlgebra

/-! ### Categories of `C*`-Algebras and `𝕋`-`C*`-Algebras -/

/-- The category `C*` of possibly non-unital complex `C*`-algebras and `⋆`-homomorphisms. -/
structure CStarAlgCat where
  /-- Underlying `C*`-algebra carrier type. -/
  Carrier : Type u
  [nonUnitalCStarAlgebra : NonUnitalCStarAlgebra Carrier]

attribute [instance] CStarAlgCat.nonUnitalCStarAlgebra

namespace CStarAlgCat

/-- Bundle a `NonUnitalCStarAlgebra` as an object of `CStarAlgCat`. -/
@[expose] def of (A : Type u) [NonUnitalCStarAlgebra A] : CStarAlgCat.{u} := ⟨A⟩

@[simp, grind =] lemma of_carrier (A : Type u) [NonUnitalCStarAlgebra A] :
    (of A).Carrier = A := rfl

/-- Morphisms in `CStarAlgCat` are non-unital `ℂ`-`⋆`-algebra homomorphisms. -/
abbrev Hom (A B : CStarAlgCat.{u}) : Type u := A.Carrier →⋆ₙₐ[ℂ] B.Carrier

/-- Category instance on `CStarAlgCat`. -/
instance instCategory : Category CStarAlgCat.{u} where
  Hom := Hom; id A := NonUnitalStarAlgHom.id ℂ A.Carrier; comp f g := g.comp f

@[simp, grind =] lemma id_apply {A : CStarAlgCat.{u}} (a : A.Carrier) :
    DFunLike.coe (F := A.Carrier →⋆ₙₐ[ℂ] A.Carrier) (𝟙 A) a = a := rfl

@[simp, grind =] lemma comp_apply {A B C : CStarAlgCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (a : A.Carrier) :
    DFunLike.coe (F := A.Carrier →⋆ₙₐ[ℂ] C.Carrier) (f ≫ g) a =
      DFunLike.coe (F := B.Carrier →⋆ₙₐ[ℂ] C.Carrier) g
        (DFunLike.coe (F := A.Carrier →⋆ₙₐ[ℂ] B.Carrier) f a) := rfl

end CStarAlgCat

/-- The category `C*_𝕋` of possibly non-unital `𝕋`-`C*`-algebras with `Circle`-actions. -/
structure CircleCStarAlgCat where
  /-- Underlying `C*`-algebra carrier type. -/
  Carrier : Type u
  [nonUnitalCStarAlgebra : NonUnitalCStarAlgebra Carrier]
  /-- Point-norm continuous circle action on `Carrier`. -/
  action : TauCeti.CStarAction Circle Carrier

attribute [instance] CircleCStarAlgCat.nonUnitalCStarAlgebra

namespace CircleCStarAlgCat

/-- Morphisms in `CircleCStarAlgCat` are `Circle`-equivariant `⋆`-homomorphisms. -/
@[ext] structure Hom (A B : CircleCStarAlgCat.{u}) where
  /-- Underlying non-unital `⋆`-algebra homomorphism. -/
  toStarAlgHom : A.Carrier →⋆ₙₐ[ℂ] B.Carrier
  /-- Equivariance with respect to the circle actions on `A` and `B`. -/
  equivariant : A.action.IsEquivariant B.action toStarAlgHom

namespace Hom
/-- Identity equivariant morphism on a `𝕋`-`C*`-algebra. -/
@[expose] def id (A : CircleCStarAlgCat.{u}) : Hom A A :=
  ⟨NonUnitalStarAlgHom.id ℂ A.Carrier, TauCeti.CStarAction.IsEquivariant.id⟩

/-- Composition of equivariant morphisms (`g ∘ f`). -/
@[expose] def comp {A B C : CircleCStarAlgCat.{u}} (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨g.toStarAlgHom.comp f.toStarAlgHom, g.equivariant.comp f.equivariant⟩
end Hom

/-- Category instance on `CircleCStarAlgCat`. -/
instance instCategory : Category CircleCStarAlgCat.{u} where
  Hom := Hom; id := Hom.id; comp f g := g.comp f

@[simp, grind =] lemma id_toStarAlgHom (A : CircleCStarAlgCat.{u}) :
    (𝟙 A : Hom A A).toStarAlgHom = NonUnitalStarAlgHom.id ℂ A.Carrier := rfl

@[simp, grind =] lemma comp_toStarAlgHom {A B C : CircleCStarAlgCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).toStarAlgHom = g.toStarAlgHom.comp f.toStarAlgHom := rfl

/-- Forgetful functor `CircleCStarAlgCat ⥤ CStarAlgCat` forgetting the circle action. -/
@[expose] def forget : CircleCStarAlgCat.{u} ⥤ CStarAlgCat.{u} where
  obj A := ⟨A.Carrier⟩; map f := f.toStarAlgHom

@[simp, grind =] lemma forget_obj_carrier (A : CircleCStarAlgCat.{u}) :
    (forget.obj A).Carrier = A.Carrier := rfl

@[simp, grind =] lemma forget_map {A B : CircleCStarAlgCat.{u}} (f : A ⟶ B) :
    forget.map f = f.toStarAlgHom := rfl

end CircleCStarAlgCat

/-! ### `C*`-Correspondences -/

/-- A `C*`-correspondence `(X, A)` consists of a complex `C*`-algebra `Coeff`, a complete right
Hilbert `A`-module `Carrier`, and a `⋆`-homomorphism `leftAct : A →⋆ₙₐ[ℂ] 𝓛_A(X)`. -/
structure CStarCorrespondence where
  /-- Coefficient `C*`-algebra `A`. -/
  Coeff : Type u
  [nonUnitalCStarAlgebraCoeff : NonUnitalCStarAlgebra Coeff]
  [partialOrderCoeff : PartialOrder Coeff]
  [starOrderedRingCoeff : StarOrderedRing Coeff]
  /-- Underlying Hilbert `A`-module carrier `X`. -/
  Carrier : Type u
  [normedAddCommGroupCarrier : NormedAddCommGroup Carrier]
  [normedSpaceCarrier : NormedSpace ℂ Carrier]
  [completeSpaceCarrier : CompleteSpace Carrier]
  [smulCoeffOpCarrier : SMul Coeffᵐᵒᵖ Carrier]
  [cstarModuleCarrier : CStarModule Coeffᵐᵒᵖ Carrier]
  /-- Left action `φ_X : A →⋆ₙₐ[ℂ] 𝓛_A(X)` by adjointable operators. -/
  leftAct : Coeff →⋆ₙₐ[ℂ] AdjointableEnd Coeffᵐᵒᵖ Carrier

attribute [instance]
  CStarCorrespondence.nonUnitalCStarAlgebraCoeff CStarCorrespondence.partialOrderCoeff
  CStarCorrespondence.starOrderedRingCoeff CStarCorrespondence.normedAddCommGroupCarrier
  CStarCorrespondence.normedSpaceCarrier CStarCorrespondence.completeSpaceCarrier
  CStarCorrespondence.smulCoeffOpCarrier CStarCorrespondence.cstarModuleCarrier

namespace CStarCorrespondence

/-- The `Coeff`-valued right inner product `⟨ξ, η⟩_A` on a `C*`-correspondence `X`. -/
@[expose] def rightInner (X : CStarCorrespondence.{u}) (ξ η : X.Carrier) : X.Coeff :=
  MulOpposite.unop (inner X.Coeffᵐᵒᵖ ξ η)

lemma rightInner_def (X : CStarCorrespondence.{u}) (ξ η : X.Carrier) :
    X.rightInner ξ η = MulOpposite.unop (inner X.Coeffᵐᵒᵖ ξ η) := rfl

section RightInnerAPI
variable {X : CStarCorrespondence.{u}}

@[simp, grind =] lemma rightInner_add_left (ξ₁ ξ₂ η : X.Carrier) :
    X.rightInner (ξ₁ + ξ₂) η = X.rightInner ξ₁ η + X.rightInner ξ₂ η := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_add_right (ξ η₁ η₂ : X.Carrier) :
    X.rightInner ξ (η₁ + η₂) = X.rightInner ξ η₁ + X.rightInner ξ η₂ := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_smul_right (a : X.Coeff) (ξ η : X.Carrier) :
    X.rightInner ξ (op a • η) = X.rightInner ξ η * a := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_smul_left (a : X.Coeff) (ξ η : X.Carrier) :
    X.rightInner (op a • ξ) η = star a * X.rightInner ξ η := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_smul_right_complex (c : ℂ) (ξ η : X.Carrier) :
    X.rightInner ξ (c • η) = c • X.rightInner ξ η := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_smul_left_complex (c : ℂ) (ξ η : X.Carrier) :
    X.rightInner (c • ξ) η = star c • X.rightInner ξ η := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_zero_left (η : X.Carrier) :
    X.rightInner 0 η = 0 := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_zero_right (ξ : X.Carrier) :
    X.rightInner ξ 0 = 0 := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_neg_left (ξ η : X.Carrier) :
    X.rightInner (-ξ) η = -X.rightInner ξ η := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_neg_right (ξ η : X.Carrier) :
    X.rightInner ξ (-η) = -X.rightInner ξ η := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_sub_left (ξ₁ ξ₂ η : X.Carrier) :
    X.rightInner (ξ₁ - ξ₂) η = X.rightInner ξ₁ η - X.rightInner ξ₂ η := by simp [rightInner_def]

@[simp, grind =] lemma rightInner_sub_right (ξ η₁ η₂ : X.Carrier) :
    X.rightInner ξ (η₁ - η₂) = X.rightInner ξ η₁ - X.rightInner ξ η₂ := by simp [rightInner_def]

@[simp, grind =] lemma star_rightInner (ξ η : X.Carrier) :
    star (X.rightInner ξ η) = X.rightInner η ξ := by
  rw [rightInner_def, rightInner_def, ← unop_star, CStarModule.star_inner]

/-- Positivity `0 ≤ ⟨ξ, ξ⟩_A` of the right inner product on a `C*`-correspondence. -/
lemma rightInner_self_nonneg (ξ : X.Carrier) : 0 ≤ X.rightInner ξ ξ :=
  unop_nonneg.mpr CStarModule.inner_self_nonneg

@[simp, grind =] lemma rightInner_self_eq_zero_iff (ξ : X.Carrier) :
    X.rightInner ξ ξ = 0 ↔ ξ = 0 := by
  rw [rightInner_def, unop_eq_zero_iff, CStarModule.inner_self]

/-- Cauchy–Schwarz norm bound `‖⟨ξ, η⟩_A‖ ≤ ‖ξ‖ * ‖η‖` on a `C*`-correspondence. -/
lemma norm_rightInner_le (ξ η : X.Carrier) : ‖X.rightInner ξ η‖ ≤ ‖ξ‖ * ‖η‖ := by
  rw [rightInner_def, MulOpposite.norm_unop]; exact CStarModule.norm_inner_le X.Carrier

/-- Norm-squared identity `‖ξ‖ ^ 2 = ‖⟨ξ, ξ⟩_A‖` on a `C*`-correspondence. -/
lemma norm_sq_eq_norm_rightInner (ξ : X.Carrier) : ‖ξ‖ ^ 2 = ‖X.rightInner ξ ξ‖ := by
  rw [rightInner_def, MulOpposite.norm_unop, CStarModule.norm_sq_eq X.Coeffᵐᵒᵖ]

/-- Adjointness of `X.leftAct` in terms of `X.rightInner`. -/
lemma rightInner_leftAct_left (a : X.Coeff) (ξ η : X.Carrier) :
    X.rightInner (X.leftAct a ξ) η = X.rightInner ξ (X.leftAct (star a) η) := by
  rw [rightInner_def, rightInner_def, (X.leftAct a).inner_map_left ξ η,
    ← AdjointableMap.star_apply, ← map_star]

end RightInnerAPI

/-- Every `C*`-algebra `A` viewed as a `C*`-correspondence `(A, A)` over itself, with left and
right actions given by multiplication and inner product `⟨a, b⟩_A = star a * b`. -/
@[expose, reducible] noncomputable def self (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : CStarCorrespondence.{u} where
  Coeff := A; Carrier := A; cstarModuleCarrier := CStarModule.instMulOpposite; leftAct := leftMulHom

@[simp, grind =] lemma leftAct_self {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a b : A) : (self A).leftAct a b = a * b := rfl

@[simp, grind =] lemma rightInner_self {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a b : A) : (self A).rightInner a b = star a * b := rfl

/-! ### Katsura's Ideal `J_X` -/

/-- Katsura's ideal `J_X := {a ∈ A | φ_X(a) ∈ K(X) ∧ ∀ b ∈ ker φ_X, a * b = 0}`. -/
noncomputable def katsuraIdeal (X : CStarCorrespondence.{u}) : TwoSidedIdeal X.Coeff :=
  TwoSidedIdeal.mk'
    {a : X.Coeff |
      X.leftAct a ∈ compactIdeal X.Coeffᵐᵒᵖ X.Carrier ∧ ∀ b : X.Coeff, X.leftAct b = 0 → a * b = 0}
    ⟨by rw [map_zero]; exact (compactIdeal _ _).zero_mem, fun _ _ ↦ zero_mul _⟩
    (fun ha hb ↦ ⟨by rw [map_add]; exact (compactIdeal _ _).add_mem ha.1 hb.1,
      fun c hc ↦ by rw [add_mul, ha.2 c hc, hb.2 c hc, add_zero]⟩)
    (fun ha ↦ ⟨by rw [map_neg]; exact (compactIdeal _ _).neg_mem ha.1,
      fun c hc ↦ by rw [neg_mul, ha.2 c hc, neg_zero]⟩)
    (fun {x a} ha ↦ ⟨by rw [map_mul]; exact (compactIdeal _ _).mul_mem_left _ _ ha.1,
      fun c hc ↦ by rw [mul_assoc, ha.2 c hc, mul_zero]⟩)
    (fun {a y} ha ↦ ⟨by rw [map_mul]; exact (compactIdeal _ _).mul_mem_right _ _ ha.1,
      fun c hc ↦ by rw [mul_assoc, ha.2 (y * c) (by rw [map_mul, hc, mul_zero])]⟩)

lemma mem_katsuraIdeal_iff {X : CStarCorrespondence.{u}} {a : X.Coeff} :
    a ∈ X.katsuraIdeal ↔ X.leftAct a ∈ compactIdeal X.Coeffᵐᵒᵖ X.Carrier ∧
      ∀ b : X.Coeff, X.leftAct b = 0 → a * b = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- Katsura's ideal `J_X` is norm-closed in `X.Coeff`. -/
lemma isClosed_katsuraIdeal (X : CStarCorrespondence.{u}) :
    IsClosed (X.katsuraIdeal : Set X.Coeff) := by
  have hset : (X.katsuraIdeal : Set X.Coeff) =
      (X.leftAct ⁻¹' (compactIdeal X.Coeffᵐᵒᵖ X.Carrier : Set _)) ∩
        ⋂ b ∈ {b : X.Coeff | X.leftAct b = 0}, {a : X.Coeff | a * b = 0} := by
    ext a; simp only [SetLike.mem_coe, mem_katsuraIdeal_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  exact ((isClosed_compactIdeal X.Coeffᵐᵒᵖ X.Carrier).preimage (map_continuous X.leftAct)).inter
    (isClosed_biInter fun b _ ↦ isClosed_eq (continuous_mul_const b) continuous_const)

/-- Elements of Katsura's ideal act via compact adjointable operators. -/
lemma leftAct_mem_compactIdeal_of_mem_katsuraIdeal {X : CStarCorrespondence.{u}} {a : X.Coeff}
    (ha : a ∈ X.katsuraIdeal) : X.leftAct a ∈ compactIdeal X.Coeffᵐᵒᵖ X.Carrier :=
  (mem_katsuraIdeal_iff.mp ha).1

/-- For the self-correspondence `(A, A)`, Katsura's ideal `J_A` is all of `A`. -/
@[simp, grind =] lemma katsuraIdeal_self (A : Type u) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : (self A).katsuraIdeal = ⊤ := by
  rw [eq_top_iff]; intro a _; rw [mem_katsuraIdeal_iff]
  refine ⟨mem_compactSubalgebra_iff.mp (leftMulHom_mem_compactSubalgebra a), fun b hb ↦ ?_⟩
  have hb0 : b = 0 := (isometry_leftMulHom A).injective (by simpa [map_zero] using hb)
  rw [hb0, mul_zero]

/-! ### Correspondence Morphisms `Corr*` -/

/-- A correspondence morphism `(ψ, π) : Hom X Y` consists of `mapVec : X →ₗ[ℂ] Y` and
`mapCoeff : A →⋆ₙₐ[ℂ] B` intertwining left actions (C1) and preserving inner products (C2). -/
@[ext] structure Hom (X Y : CStarCorrespondence.{u}) where
  /-- Underlying `ℂ`-linear map `ψ : X → Y`. -/
  mapVec : X.Carrier →ₗ[ℂ] Y.Carrier
  /-- Underlying `⋆`-homomorphism `π : A → B`. -/
  mapCoeff : X.Coeff →⋆ₙₐ[ℂ] Y.Coeff
  /-- Left-action intertwining axiom (C1): `ψ(a · ξ) = π(a) · ψ(ξ)`. -/
  map_leftAct : ∀ (a : X.Coeff) (ξ : X.Carrier),
    mapVec (X.leftAct a ξ) = Y.leftAct (mapCoeff a) (mapVec ξ)
  /-- Inner-product preservation axiom (C2): `π(⟨ξ, η⟩_A) = ⟨ψ(ξ), ψ(η)⟩_B`. -/
  map_inner : ∀ (ξ η : X.Carrier),
    mapCoeff (X.rightInner ξ η) = Y.rightInner (mapVec ξ) (mapVec η)

namespace Hom

/-- Right-module linearity `ψ(ξ · a) = ψ(ξ) · π(a)` follows automatically from (C2). -/
lemma map_right_smul {X Y : CStarCorrespondence.{u}} (f : Hom X Y) (a : X.Coeff) (ξ : X.Carrier) :
    f.mapVec (op a • ξ) = op (f.mapCoeff a) • f.mapVec ξ := by
  rw [← sub_eq_zero, ← rightInner_self_eq_zero_iff (X := Y),
    rightInner_sub_left, rightInner_sub_right, rightInner_sub_right]
  have h1 : Y.rightInner (f.mapVec (op a • ξ)) (f.mapVec (op a • ξ)) =
      star (f.mapCoeff a) * f.mapCoeff (X.rightInner ξ ξ) * f.mapCoeff a := by
    rw [← f.map_inner, rightInner_smul_left, rightInner_smul_right, map_mul, map_mul, map_star,
      mul_assoc]
  have h2 : Y.rightInner (f.mapVec (op a • ξ)) (op (f.mapCoeff a) • f.mapVec ξ) =
      star (f.mapCoeff a) * f.mapCoeff (X.rightInner ξ ξ) * f.mapCoeff a := by
    rw [rightInner_smul_right, ← f.map_inner, rightInner_smul_left, map_mul, map_star]
  have h3 : Y.rightInner (op (f.mapCoeff a) • f.mapVec ξ) (f.mapVec (op a • ξ)) =
      star (f.mapCoeff a) * f.mapCoeff (X.rightInner ξ ξ) * f.mapCoeff a := by
    rw [rightInner_smul_left, ← f.map_inner, rightInner_smul_right, map_mul, mul_assoc]
  have h4 : Y.rightInner (op (f.mapCoeff a) • f.mapVec ξ) (op (f.mapCoeff a) • f.mapVec ξ) =
      star (f.mapCoeff a) * f.mapCoeff (X.rightInner ξ ξ) * f.mapCoeff a := by
    rw [rightInner_smul_left, rightInner_smul_right, ← f.map_inner, mul_assoc]
  rw [h1, h2, h3, h4, sub_self]

/-- Every correspondence morphism is contractive on vectors: `‖ψ(ξ)‖ ≤ ‖ξ‖`. -/
lemma norm_mapVec_le {X Y : CStarCorrespondence.{u}} (f : Hom X Y) (ξ : X.Carrier) :
    ‖f.mapVec ξ‖ ≤ ‖ξ‖ := by
  have hsq : ‖f.mapVec ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [norm_sq_eq_norm_rightInner (X := Y), ← f.map_inner, norm_sq_eq_norm_rightInner (X := X)]
    exact NonUnitalStarAlgHom.norm_apply_le f.mapCoeff _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Every correspondence morphism is continuous on vectors. -/
@[continuity, fun_prop]
lemma continuous_mapVec {X Y : CStarCorrespondence.{u}} (f : Hom X Y) : Continuous f.mapVec :=
  AddMonoidHomClass.continuous_of_bound f.mapVec 1 fun ξ ↦ by simpa using f.norm_mapVec_le ξ

/-- Underlying continuous `ℂ`-linear map `X.Carrier →L[ℂ] Y.Carrier`. -/
@[expose] def toCLM {X Y : CStarCorrespondence.{u}} (f : Hom X Y) : X.Carrier →L[ℂ] Y.Carrier :=
  ⟨f.mapVec, f.continuous_mapVec⟩

@[simp, grind =] lemma toCLM_apply {X Y : CStarCorrespondence.{u}} (f : Hom X Y) (ξ : X.Carrier) :
    f.toCLM ξ = f.mapVec ξ := rfl

/-- Identity correspondence morphism on `X`. -/
@[expose] def id (X : CStarCorrespondence.{u}) : Hom X X where
  mapVec := LinearMap.id; mapCoeff := NonUnitalStarAlgHom.id ℂ X.Coeff
  map_leftAct _ _ := rfl; map_inner _ _ := rfl

/-- Composition of correspondence morphisms (`g ∘ f`). -/
@[expose] def comp {X Y Z : CStarCorrespondence.{u}} (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  mapVec := g.mapVec.comp f.mapVec; mapCoeff := g.mapCoeff.comp f.mapCoeff
  map_leftAct a ξ := by simp [f.map_leftAct, g.map_leftAct]
  map_inner ξ η := by simp [f.map_inner, g.map_inner]

end Hom

/-- Category `Corr*` of `C*`-correspondences and correspondence morphisms. -/
instance instCategory : Category CStarCorrespondence.{u} where
  Hom := Hom; id := Hom.id; comp f g := g.comp f

@[simp, grind =] lemma id_mapVec (X : CStarCorrespondence.{u}) (ξ : X.Carrier) :
    (𝟙 X : Hom X X).mapVec ξ = ξ := rfl

@[simp, grind =] lemma id_mapCoeff (X : CStarCorrespondence.{u}) (a : X.Coeff) :
    (𝟙 X : Hom X X).mapCoeff a = a := rfl

@[simp, grind =] lemma comp_mapVec {X Y Z : CStarCorrespondence.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ξ : X.Carrier) : (f ≫ g).mapVec ξ = g.mapVec (f.mapVec ξ) := rfl

@[simp, grind =] lemma comp_mapCoeff {X Y Z : CStarCorrespondence.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : X.Coeff) : (f ≫ g).mapCoeff a = g.mapCoeff (f.mapCoeff a) := rfl

/-! ### Katsura's Induced `⋆`-Homomorphism `ψ^{(1)} : K(X) → K(Y)` -/

section CompactMap

private noncomputable def matrixLeftMulCLM {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) A) :
    C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) →L[ℂ] C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (WithCStarModule.equiv Aᵐᵒᵖ (Fin n → A)).symm (fun i ↦ ∑ j, M i j * v j)
      map_add' := fun _ _ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_smul_comm, Finset.smul_sum] }
    (∑ i, ∑ j, ‖M i j‖) fun v ↦ by
      refine (WithCStarModule.pi_norm_le_sum_norm _).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_mul]
      change ‖∑ j, M i j * v j‖ ≤ _
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (WithCStarModule.norm_apply_le_norm
          (A := Aᵐᵒᵖ) (E := fun _ : Fin n ↦ A) v j) (norm_nonneg _))

private noncomputable def matrixToRightOp (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ] AdjointableEnd Aᵐᵒᵖ C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) where
  toFun M :=
    { toContinuousLinearMap := matrixLeftMulCLM M, adjoint := matrixLeftMulCLM (star M)
      inner_map_left' := fun v w ↦ by
        apply unop_injective
        simp only [WithCStarModule.pi_inner, Finset.unop_sum, CStarModule.unop_inner_mulOpposite]
        change ∑ i, star (∑ j, M i j * v j) * w i = ∑ j, star (v j) * (∑ i, (star M) j i * w i)
        simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc,
          CStarMatrix.star_apply]; exact Finset.sum_comm }
  map_smul' c M := AdjointableMap.ext fun v ↦ by
    ext i; change ∑ j, (c • M i j) * v j = c • ∑ j, M i j * v j
    simp [smul_mul_assoc, Finset.smul_sum]
  map_zero' := AdjointableMap.ext fun v ↦ by ext i; change ∑ j, (0 : A) * v j = 0; simp
  map_add' M N := AdjointableMap.ext fun v ↦ by
    ext i; change ∑ j, (M i j + N i j) * v j = ∑ j, M i j * v j + ∑ j, N i j * v j
    simp [add_mul, Finset.sum_add_distrib]
  map_mul' M N := AdjointableMap.ext fun v ↦ by
    ext i; change ∑ k, (∑ j, M i j * N j k) * v k = ∑ j, M i j * (∑ k, N j k * v k)
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  map_star' _ := AdjointableMap.ext fun _ ↦ rfl

private lemma matrixToRightOp_isometry (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (n : ℕ) : Isometry (matrixToRightOp A n) := by
  refine AddMonoidHomClass.isometry_of_norm (matrixToRightOp A n) fun M ↦ ?_
  refine NonUnitalStarAlgHom.norm_map (matrixToRightOp A n) (fun M₁ M₂ h ↦ ?_) M
  rw [← sub_eq_zero] at h ⊢; rw [← map_sub] at h; ext i j
  have hcol : matrixToRightOp A n (M₁ - M₂) ((WithCStarModule.equiv Aᵐᵒᵖ (Fin n → A)).symm
      (Pi.single j (star ((M₁ - M₂) i j)) : Fin n → A)) = 0 := by rw [h]; rfl
  have hi := congrArg (fun v : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) ↦ v i) hcol
  change ∑ k, (M₁ - M₂) i k * (Pi.single j (star ((M₁ - M₂) i j)) : Fin n → A) k = 0 at hi
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hi
  simp only [Pi.single_eq_same, CStarMatrix.sub_apply] at hi
  have hnorm : ‖M₁ i j - M₂ i j‖ * ‖M₁ i j - M₂ i j‖ = 0 := by
    rw [← norm_star (M₁ i j - M₂ i j), ← CStarRing.norm_star_mul_self, star_star, hi, norm_zero]
  simpa [CStarMatrix.sub_apply, CStarMatrix.zero_apply] using
    norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)

private noncomputable def familyEval (X : CStarCorrespondence.{u}) {n : ℕ}
    (ξ : Fin n → X.Carrier) :
    AdjointableMap X.Coeffᵐᵒᵖ C⋆ᵐᵒᵈ(X.Coeffᵐᵒᵖ, Fin n → X.Coeff) X.Carrier where
  toContinuousLinearMap := LinearMap.mkContinuous
    { toFun := fun v ↦ ∑ i, op (v i) • ξ i
      map_add' := fun _ _ ↦ by simp [CStarModule.add_op_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [CStarModule.complex_smul_op_smul, Finset.smul_sum] }
    (∑ i, ‖ξ i‖) fun v ↦ by
      change ‖∑ i, op (v i) • ξ i‖ ≤ _; rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
        (CStarModule.norm_right_smul_le (v i) (ξ i)).trans (mul_le_mul_of_nonneg_left
          (WithCStarModule.norm_apply_le_norm (A := X.Coeffᵐᵒᵖ)
            (E := fun _ : Fin n ↦ X.Coeff) v i) (norm_nonneg _))
  adjoint := LinearMap.mkContinuous
    { toFun := fun y ↦ (WithCStarModule.equiv X.Coeffᵐᵒᵖ (Fin n → X.Coeff)).symm
        (fun i ↦ X.rightInner (ξ i) y)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    (∑ i, ‖ξ i‖) fun y ↦ (WithCStarModule.pi_norm_le_sum_norm _).trans <| by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ X.norm_rightInner_le (ξ i) y
  inner_map_left' := fun v y ↦ unop_injective <| by
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      CStarModule.inner_sum_left, Finset.unop_sum, ← X.rightInner_def,
      rightInner_smul_left, WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
      CStarModule.unop_inner_mulOpposite]

private lemma familyEval_comp_symm (X : CStarCorrespondence.{u}) {n : ℕ} (ξ η : Fin n → X.Carrier) :
    (familyEval X ξ).comp (familyEval X η).symm =
      ∑ i : Fin n, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ i) (η i) := by
  ext ζ; rw [AdjointableMap.comp_apply, AdjointableMap.symm_apply]
  change ∑ i, op (X.rightInner (η i) ζ) • ξ i =
    (∑ i : Fin n, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ i) (η i)) ζ
  suffices h : ∀ s : Finset (Fin n),
      (∑ i ∈ s, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ i) (η i)) ζ =
        ∑ i ∈ s, op (X.rightInner (η i) ζ) • ξ i from (h Finset.univ).symm
  intro s; induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, AdjointableMap.add_apply, ih,
      AdjointableMap.rankOne_apply]; rfl

private lemma symm_comp_familyEval (X : CStarCorrespondence.{u}) {n : ℕ} (ξ : Fin n → X.Carrier) :
    (familyEval X ξ).symm.comp (familyEval X ξ) =
      matrixToRightOp X.Coeff n (CStarMatrix.gram X.Coeff ξ) :=
  AdjointableMap.ext fun v ↦ by
    ext i
    change X.rightInner (ξ i) (∑ j, op (v j) • ξ j) = ∑ j, (CStarMatrix.gram X.Coeff ξ) i j * v j
    simp [CStarMatrix.gram_apply, rightInner_def, CStarModule.inner_sum_right]

private lemma norm_symm_comp_self {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
    (M : AdjointableMap A E F) : ‖M.symm.comp M‖ = ‖M‖ ^ 2 := by
  refine le_antisymm ((AdjointableMap.norm_comp_le M.symm M).trans_eq (by rw [M.norm_symm, sq])) ?_
  rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _)]
  refine M.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  calc ‖M x‖ ^ 2 = ‖⟪M x, M x⟫_A‖ := CStarModule.norm_sq_eq A
    _ = ‖⟪x, (M.symm.comp M) x⟫_A‖ := by rw [M.inner_map_left]; rfl
    _ ≤ ‖x‖ * (‖M.symm.comp M‖ * ‖x‖) := (CStarModule.norm_inner_le E).trans
        (mul_le_mul_of_nonneg_left ((M.symm.comp M).le_opNorm x) (norm_nonneg _))
    _ = (Real.sqrt ‖M.symm.comp M‖ * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring

private lemma norm_sq_rankOneSum_eq (X : CStarCorrespondence.{u}) {n : ℕ}
    (ξ η : Fin n → X.Carrier) :
    ‖∑ i, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ i) (η i)‖ ^ 2 =
      ‖cfcₙ Real.sqrt (CStarMatrix.gram X.Coeff ξ) * CStarMatrix.gram X.Coeff η *
        cfcₙ Real.sqrt (CStarMatrix.gram X.Coeff ξ)‖ := by
  set T := ∑ i, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ i) (η i)
  set Gξ := CStarMatrix.gram X.Coeff ξ; set Gη := CStarMatrix.gram X.Coeff η
  set S := cfcₙ Real.sqrt Gξ
  have hS_sq : S * S = Gξ := by
    rw [← cfcₙ_mul Real.sqrt Real.sqrt Gξ (hf0 := Real.sqrt_zero) (hg0 := Real.sqrt_zero),
      cfcₙ_congr (fun x hx ↦ Real.mul_self_sqrt
        (quasispectrum_nonneg_of_nonneg Gξ (CStarMatrix.gram_nonneg ξ) x hx)),
      cfcₙ_id' ℝ Gξ (ha := (CStarMatrix.gram_nonneg ξ).isSelfAdjoint)]
  let R := matrixToRightOp X.Coeff n S
  have hR_symm : R.symm = R := by
    change star R = R; rw [← map_star, (cfcₙ_predicate Real.sqrt Gξ).star_eq]
  have hRR : R.symm.comp R = (familyEval X ξ).symm.comp (familyEval X ξ) := by
    rw [hR_symm]; change R * R = _; rw [← map_mul, hS_sq, symm_comp_familyEval]
  let M := R.comp (familyEval X η).symm
  have hT_eq : T = (familyEval X ξ).comp (familyEval X η).symm := (familyEval_comp_symm X ξ η).symm
  have hTT : star T * T = M.symm.comp M := AdjointableMap.ext fun v ↦ by
    change (T.symm.comp T) v = (M.symm.comp M) v; rw [hT_eq]
    simp only [AdjointableMap.symm_comp, AdjointableMap.symm_symm, AdjointableMap.comp_apply, M]
    simpa [AdjointableMap.comp_apply] using
      congrArg (familyEval X η) (DFunLike.congr_fun hRR ((familyEval X η).symm v)).symm
  have hMM : M.comp M.symm = matrixToRightOp X.Coeff n (S * Gη * S) := by
    rw [map_mul, map_mul]; refine AdjointableMap.ext fun v ↦ ?_
    change R ((familyEval X η).symm ((familyEval X η) (R.symm v))) =
      ((R * matrixToRightOp X.Coeff n Gη) * R) v
    have hη := DFunLike.congr_fun (symm_comp_familyEval X η) (R.symm v)
    simp only [AdjointableMap.comp_apply] at hη; rw [hη, hR_symm]; rfl
  have hM_sq : ‖M.symm.comp M‖ = ‖M.comp M.symm‖ := by
    rw [norm_symm_comp_self, ← M.norm_symm, ← norm_symm_comp_self M.symm, M.symm_symm]
  calc ‖T‖ ^ 2 = ‖T‖ * ‖T‖ := sq ‖T‖
    _ = ‖star T * T‖ := (CStarRing.norm_star_mul_self (x := T)).symm
    _ = ‖M.comp M.symm‖ := by rw [hTT, hM_sq]
    _ = ‖matrixToRightOp X.Coeff n (S * Gη * S)‖ := by rw [hMM]
    _ = ‖S * Gη * S‖ := (matrixToRightOp_isometry X.Coeff n).norm_map_of_map_zero
          (map_zero (matrixToRightOp X.Coeff n)) _

private lemma norm_rankOneSum_mapVec_le {X Y : CStarCorrespondence.{u}} (f : Hom X Y)
    {n : ℕ} (ξ η : Fin n → X.Carrier) :
    ‖∑ i, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ i)) (f.mapVec (η i))‖ ≤
      ‖∑ i, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ i) (η i)‖ := by
  let Φ := CStarMatrix.mapₙₐ (n := Fin n) f.mapCoeff
  have hgram : ∀ ζ : Fin n → X.Carrier,
      Φ (CStarMatrix.gram X.Coeff ζ) = CStarMatrix.gram Y.Coeff (f.mapVec ∘ ζ) := fun ζ ↦ by
    ext i j; simp [Φ, CStarMatrix.gram_apply, ← X.rightInner_def, ← Y.rightInner_def, f.map_inner]
  have hsqrt : Φ (cfcₙ Real.sqrt (CStarMatrix.gram X.Coeff ξ)) =
      cfcₙ Real.sqrt (CStarMatrix.gram Y.Coeff (f.mapVec ∘ ξ)) := by
    rw [← hgram ξ]
    exact Φ.map_cfcₙ Real.sqrt (CStarMatrix.gram X.Coeff ξ) (hf₀ := Real.sqrt_zero)
      (hφ := map_continuous Φ) (ha := (CStarMatrix.gram_nonneg ξ).isSelfAdjoint)
      (hφa := ((CStarMatrix.gram_nonneg ξ).isSelfAdjoint.map Φ))
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  change ‖∑ i, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ ((f.mapVec ∘ ξ) i) ((f.mapVec ∘ η) i)‖ ^ 2 ≤ _
  rw [norm_sq_rankOneSum_eq Y (f.mapVec ∘ ξ) (f.mapVec ∘ η), norm_sq_rankOneSum_eq X ξ η,
    ← hsqrt, ← hgram η, ← map_mul, ← map_mul]
  exact NonUnitalStarAlgHom.norm_apply_le Φ _

private lemma exists_eq_sum_rankOne {A E : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {K : AdjointableEnd A E} (hK : K ∈ finiteRankSubmodule A E) :
    ∃ (n : ℕ) (ξ η : Fin n → E), K = ∑ i, AdjointableMap.rankOne A (ξ i) (η i) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hK
  let e := Fintype.equivFin c.support
  refine ⟨Fintype.card c.support, fun i ↦ c (e.symm i) • (e.symm i).1.1,
    fun i ↦ (e.symm i).1.2, ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort c.support]
  refine (Fintype.sum_equiv e.symm _ _ fun i ↦ ?_).symm; rw [AdjointableMap.rankOne_smul_left]

private lemma rankOne_neg_left {A E : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    (ξ η : E) : AdjointableMap.rankOne A (-ξ) η = -AdjointableMap.rankOne A ξ η := by
  rw [← neg_one_smul ℂ ξ, AdjointableMap.rankOne_smul_left, neg_one_smul]

private lemma genericFiniteRank_sum_mem {A E : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {n : ℕ} (ξ η : Fin n → E) :
    ∑ i, AdjointableMap.rankOne A (ξ i) (η i) ∈ compactSubalgebra A E := by
  rw [mem_compactSubalgebra_iff]
  exact Finset.sum_induction _ (· ∈ compactIdeal A E) (fun _ _ ↦ (compactIdeal A E).add_mem)
    (compactIdeal A E).zero_mem fun i _ ↦ rankOne_mem_compactIdeal (ξ i) (η i)

private lemma rankOneSum_mapVec_eq_of_eq {X Y : CStarCorrespondence.{u}} (f : Hom X Y)
    {n₁ n₂ : ℕ} (ξ₁ η₁ : Fin n₁ → X.Carrier) (ξ₂ η₂ : Fin n₂ → X.Carrier)
    (heq : ∑ i, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ₁ i) (η₁ i) =
      ∑ j, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ₂ j) (η₂ j)) :
    ∑ i, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ₁ i)) (f.mapVec (η₁ i)) =
      ∑ j, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ₂ j)) (f.mapVec (η₂ j)) := by
  rw [← sub_eq_zero, ← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
  let ξ := Fin.append ξ₁ (fun j ↦ -ξ₂ j); let η := Fin.append η₁ η₂
  have hzero : ∑ k, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ k) (η k) = 0 := by
    simp [ξ, η, Fin.sum_univ_add, rankOne_neg_left, ← heq]
  have hS : ∑ k, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ k)) (f.mapVec (η k)) =
      ∑ i, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ₁ i)) (f.mapVec (η₁ i)) -
        ∑ j, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ₂ j)) (f.mapVec (η₂ j)) := by
    simp [ξ, η, Fin.sum_univ_add, rankOne_neg_left, sub_eq_add_neg]
  rw [← hS]; exact (norm_rankOneSum_mapVec_le f ξ η).trans_eq (by rw [hzero, norm_zero])

private noncomputable def genericFiniteRankMap {X Y : CStarCorrespondence.{u}} (f : Hom X Y)
    (K : finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier) : compactSubalgebra Y.Coeffᵐᵒᵖ Y.Carrier :=
  let h := exists_eq_sum_rankOne K.2
  ⟨∑ i : Fin h.choose, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ
      (f.mapVec (h.choose_spec.choose i)) (f.mapVec (h.choose_spec.choose_spec.choose i)),
    genericFiniteRank_sum_mem _ _⟩

private lemma genericFiniteRankMap_eq_sum {X Y : CStarCorrespondence.{u}} (f : Hom X Y)
    (K : finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier) {n : ℕ} (ξ η : Fin n → X.Carrier)
    (hK : (K : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) =
      ∑ i, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ i) (η i)) :
    (genericFiniteRankMap f K : AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier) =
      ∑ i, AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ i)) (f.mapVec (η i)) :=
  rankOneSum_mapVec_eq_of_eq f _ _ ξ η
    ((exists_eq_sum_rankOne K.2).choose_spec.choose_spec.choose_spec.symm.trans hK)

private noncomputable def genericFiniteRankToCompact (A E : Type u) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul A E] [CStarModule A E] : finiteRankSubalgebra A E →⋆ₙₐ[ℂ] compactSubalgebra A E :=
  NonUnitalStarSubalgebra.inclusion (NonUnitalStarSubalgebra.le_topologicalClosure _)

private noncomputable def genericFiniteRankToCompactLM (A E : Type u) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul A E] [CStarModule A E] : finiteRankSubalgebra A E →ₗ[ℂ] compactSubalgebra A E where
  toFun := genericFiniteRankToCompact A E; map_add' := map_add _; map_smul' := map_smul _

private lemma denseRange_genericFiniteRankToCompact (A E : Type u) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul A E] [CStarModule A E] : DenseRange (genericFiniteRankToCompact A E) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; rintro ⟨T, hT⟩
  rw [mem_compactSubalgebra_iff, mem_compactIdeal_iff] at hT
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have himg : ((Subtype.val : compactSubalgebra A E → _) ''
      Set.range (genericFiniteRankToCompact A E)) = finiteRankSubmodule A E := by
    ext S; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
      genericFiniteRankToCompact, SetLike.mem_coe]
    exact ⟨fun ⟨⟨_, hS'⟩, h⟩ ↦ h ▸ hS', fun h ↦ ⟨⟨S, h⟩, rfl⟩⟩
  change T ∈ closure ((Subtype.val : compactSubalgebra A E → _) ''
    Set.range (genericFiniteRankToCompact A E)); rwa [himg]

section GenericSubalgebra
variable {A₁ E₁ A₂ E₂ : Type u}
  [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁] [SMul A₁ E₁] [CStarModule A₁ E₁]
  [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] [SMul A₂ E₂] [CStarModule A₂ E₂]

private noncomputable def genericExtendCLM
    (φ : finiteRankSubalgebra A₁ E₁ →⋆ₙₐ[ℂ] compactSubalgebra A₂ E₂) :
    compactSubalgebra A₁ E₁ →L[ℂ] compactSubalgebra A₂ E₂ :=
  let _ : CompleteSpace (compactSubalgebra A₂ E₂) :=
    (isClosed_compactSubalgebra A₂ E₂).completeSpace_coe
  let φLM : finiteRankSubalgebra A₁ E₁ →ₗ[ℂ] compactSubalgebra A₂ E₂ :=
    { toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ }
  φLM.extendOfNorm (genericFiniteRankToCompactLM A₁ E₁)

private lemma genericExtendCLM_eq
    (φ : finiteRankSubalgebra A₁ E₁ →⋆ₙₐ[ℂ] compactSubalgebra A₂ E₂)
    (hnorm : ∀ K : finiteRankSubalgebra A₁ E₁, ‖φ K‖ ≤ ‖genericFiniteRankToCompact A₁ E₁ K‖)
    (K : finiteRankSubalgebra A₁ E₁) :
    genericExtendCLM φ (genericFiniteRankToCompact A₁ E₁ K) = φ K := by
  let _ : CompleteSpace (compactSubalgebra A₂ E₂) :=
    (isClosed_compactSubalgebra A₂ E₂).completeSpace_coe
  exact LinearMap.extendOfNorm_eq (denseRange_genericFiniteRankToCompact A₁ E₁)
    ⟨1, fun K' ↦ by simpa [genericFiniteRankToCompactLM] using hnorm K'⟩ K

private noncomputable def genericExtendCompact
    (φ : finiteRankSubalgebra A₁ E₁ →⋆ₙₐ[ℂ] compactSubalgebra A₂ E₂)
    (hnorm : ∀ K : finiteRankSubalgebra A₁ E₁, ‖φ K‖ ≤ ‖genericFiniteRankToCompact A₁ E₁ K‖) :
    compactSubalgebra A₁ E₁ →⋆ₙₐ[ℂ] compactSubalgebra A₂ E₂ where
  toFun := genericExtendCLM φ
  map_smul' c T := (genericExtendCLM φ).map_smul c T
  map_zero' := (genericExtendCLM φ).map_zero
  map_add' T₁ T₂ := (genericExtendCLM φ).map_add T₁ T₂
  map_mul' T₁ T₂ := by
    refine (denseRange_genericFiniteRankToCompact A₁ E₁).induction_on₂ ?_ (fun K₁ K₂ ↦ ?_) T₁ T₂
    · exact isClosed_eq ((genericExtendCLM φ).continuous.comp continuous_mul)
        (((genericExtendCLM φ).continuous.comp continuous_fst).mul
          ((genericExtendCLM φ).continuous.comp continuous_snd))
    · rw [← map_mul (genericFiniteRankToCompact A₁ E₁), genericExtendCLM_eq φ hnorm (K₁ * K₂),
        genericExtendCLM_eq φ hnorm K₁, genericExtendCLM_eq φ hnorm K₂, map_mul]
  map_star' T := by
    refine (denseRange_genericFiniteRankToCompact A₁ E₁).induction_on T ?_ fun K ↦ ?_
    · exact isClosed_eq ((genericExtendCLM φ).continuous.comp continuous_star)
        (continuous_star.comp (genericExtendCLM φ).continuous)
    · rw [← map_star (genericFiniteRankToCompact A₁ E₁), genericExtendCLM_eq φ hnorm (star K),
        genericExtendCLM_eq φ hnorm K, map_star]

end GenericSubalgebra

private noncomputable def finiteRankStarHom {X Y : CStarCorrespondence.{u}} (f : Hom X Y) :
    finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier →⋆ₙₐ[ℂ] compactSubalgebra Y.Coeffᵐᵒᵖ Y.Carrier where
  toFun := genericFiniteRankMap f
  map_smul' c K := Subtype.ext <| by
    obtain ⟨n, ξ, η, h⟩ := exists_eq_sum_rankOne K.2
    have hc : ((c • K : finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :
          AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) =
        ∑ i, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (c • ξ i) (η i) := by
      change c • (K : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) = _; rw [h, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (AdjointableMap.rankOne_smul_left _ _ _).symm
    change (genericFiniteRankMap f (c • K) : AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier) =
      c • (genericFiniteRankMap f K : AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier)
    rw [genericFiniteRankMap_eq_sum f (c • K) _ _ hc, genericFiniteRankMap_eq_sum f K ξ η h,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, AdjointableMap.rankOne_smul_left]
  map_zero' := Subtype.ext <| by
    rw [genericFiniteRankMap_eq_sum f 0 (Fin.elim0 : Fin 0 → X.Carrier) Fin.elim0 (by simp)]; simp
  map_add' K₁ K₂ := Subtype.ext <| by
    obtain ⟨n₁, ξ₁, η₁, h₁⟩ := exists_eq_sum_rankOne K₁.2
    obtain ⟨n₂, ξ₂, η₂, h₂⟩ := exists_eq_sum_rankOne K₂.2
    have h₁₂ : ((K₁ + K₂ : finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :
          AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) =
        ∑ k, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (Fin.append ξ₁ ξ₂ k) (Fin.append η₁ η₂ k) := by
      rw [NonUnitalStarSubalgebra.coe_add, h₁, h₂, Fin.sum_univ_add]; simp
    rw [NonUnitalStarSubalgebra.coe_add, genericFiniteRankMap_eq_sum f (K₁ + K₂) _ _ h₁₂,
      genericFiniteRankMap_eq_sum f K₁ ξ₁ η₁ h₁, genericFiniteRankMap_eq_sum f K₂ ξ₂ η₂ h₂,
      Fin.sum_univ_add]; simp
  map_mul' K₁ K₂ := Subtype.ext <| by
    obtain ⟨n₁, ξ₁, η₁, h₁⟩ := exists_eq_sum_rankOne K₁.2
    obtain ⟨n₂, ξ₂, η₂, h₂⟩ := exists_eq_sum_rankOne K₂.2
    let e : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := finProdFinEquiv
    let ξ := fun k ↦ op (X.rightInner (η₁ (e.symm k).1) (ξ₂ (e.symm k).2)) • ξ₁ (e.symm k).1
    let η := fun k ↦ η₂ (e.symm k).2
    have h₁₂ : ((K₁ * K₂ : finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :
          AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) =
        ∑ k, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ k) (η k) := by
      rw [NonUnitalStarSubalgebra.coe_mul, h₁, h₂, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']; refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      change (AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ₁ p.1) (η₁ p.1)).comp
        (AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ₂ p.2) (η₂ p.2)) = _
      rw [AdjointableMap.rankOne_comp_rankOne]; simp [ξ, η, rightInner_def]
    rw [NonUnitalStarSubalgebra.coe_mul, genericFiniteRankMap_eq_sum f (K₁ * K₂) ξ η h₁₂,
      genericFiniteRankMap_eq_sum f K₁ ξ₁ η₁ h₁, genericFiniteRankMap_eq_sum f K₂ ξ₂ η₂ h₂,
      Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
    change (AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ₁ p.1)) (f.mapVec (η₁ p.1))).comp
      (AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec (ξ₂ p.2)) (f.mapVec (η₂ p.2))) = _
    rw [AdjointableMap.rankOne_comp_rankOne]; dsimp only [ξ, η]
    rw [e.symm_apply_apply, f.map_right_smul, f.map_inner, rightInner_def, op_unop]
  map_star' K := Subtype.ext <| by
    obtain ⟨n, ξ, η, hK⟩ := exists_eq_sum_rankOne K.2
    have hstar : ((star K : finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :
          AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) =
        ∑ i, AdjointableMap.rankOne X.Coeffᵐᵒᵖ (η i) (ξ i) := by
      change star (K : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) = _
      rw [hK, star_sum]; simp [AdjointableMap.star_rankOne]
    change (genericFiniteRankMap f (star K) : AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier) =
      star (genericFiniteRankMap f K : AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier)
    rw [genericFiniteRankMap_eq_sum f (star K) η ξ hstar,
      genericFiniteRankMap_eq_sum f K ξ η hK, star_sum]; simp [AdjointableMap.star_rankOne]

private lemma norm_finiteRankStarHom_le {X Y : CStarCorrespondence.{u}} (f : Hom X Y)
    (K : finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :
    ‖finiteRankStarHom f K‖ ≤ ‖genericFiniteRankToCompact X.Coeffᵐᵒᵖ X.Carrier K‖ := by
  obtain ⟨n, ξ, η, hK⟩ := exists_eq_sum_rankOne K.2
  change ‖(genericFiniteRankMap f K : AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier)‖ ≤
    ‖(K : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier)‖
  rw [genericFiniteRankMap_eq_sum f K ξ η hK, hK]; exact norm_rankOneSum_mapVec_le f ξ η

private lemma compact_hom_ext_rankOne {X : CStarCorrespondence.{u}} {B : Type u}
    [NonUnitalCStarAlgebra B] (φ ψ : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier →⋆ₙₐ[ℂ] B)
    (h : ∀ ξ η : X.Carrier,
      φ ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
          mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩ =
        ψ ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
          mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩) : φ = ψ := by
  refine DFunLike.coe_injective <|
    (denseRange_genericFiniteRankToCompact X.Coeffᵐᵒᵖ X.Carrier).equalizer
      (map_continuous φ) (map_continuous ψ) ?_
  ext K; obtain ⟨n, ξ, η, hK⟩ := exists_eq_sum_rankOne K.2
  have hsub : genericFiniteRankToCompact X.Coeffᵐᵒᵖ X.Carrier K =
      ∑ i, ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ (ξ i) (η i),
        mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal _ _)⟩ :=
    Subtype.ext (by change (K : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) = _; simpa using hK)
  simp only [Function.comp_def, hsub, map_sum, h]

namespace Hom

/-- Katsura's induced `⋆`-homomorphism `ψ^{(1)} : K(X) →⋆ₙₐ[ℂ] K(Y)` sending
`θ_{ξ, η}` to `θ_{ψ(ξ), ψ(η)}`. -/
noncomputable def compactMap {X Y : CStarCorrespondence.{u}} (f : Hom X Y) :
    compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier →⋆ₙₐ[ℂ] compactSubalgebra Y.Coeffᵐᵒᵖ Y.Carrier :=
  genericExtendCompact (finiteRankStarHom f) (norm_finiteRankStarHom_le f)

@[simp, grind =] lemma compactMap_rankOne {X Y : CStarCorrespondence.{u}} (f : Hom X Y)
    (ξ η : X.Carrier) :
    (f.compactMap ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
        mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩ :
      AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier) =
      AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec ξ) (f.mapVec η) := by
  let K : finiteRankSubalgebra X.Coeffᵐᵒᵖ X.Carrier :=
    ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η, rankOne_mem_finiteRankSubmodule ξ η⟩
  have heq : (f.compactMap ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
      mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩ :
      AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier) =
      (finiteRankStarHom f K : AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier) :=
    congrArg Subtype.val (genericExtendCLM_eq (finiteRankStarHom f) (norm_finiteRankStarHom_le f) K)
  simpa [K] using heq.trans
    (genericFiniteRankMap_eq_sum f K (fun _ : Fin 1 ↦ ξ) (fun _ : Fin 1 ↦ η) (by simp [K]))

/-- Functorial identity law `(Hom.id X).compactMap = id`. -/
@[simp, grind =] lemma compactMap_id (X : CStarCorrespondence.{u}) :
    (Hom.id X).compactMap = NonUnitalStarAlgHom.id ℂ (compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :=
  compact_hom_ext_rankOne (X := X) _ _ fun ξ η ↦ Subtype.ext (by simp [Hom.id])

/-- Functorial composition law `(g.comp f).compactMap = g.compactMap.comp f.compactMap`. -/
@[simp, grind =] lemma compactMap_comp {X Y Z : CStarCorrespondence.{u}}
    (g : Hom Y Z) (f : Hom X Y) : (g.comp f).compactMap = g.compactMap.comp f.compactMap := by
  refine compact_hom_ext_rankOne (X := X) _ _ fun ξ η ↦ Subtype.ext ?_
  have hrank : f.compactMap ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
        mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩ =
      ⟨AdjointableMap.rankOne Y.Coeffᵐᵒᵖ (f.mapVec ξ) (f.mapVec η),
        mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal _ _)⟩ :=
    Subtype.ext (f.compactMap_rankOne ξ η)
  change ((g.comp f).compactMap _ : AdjointableEnd Z.Coeffᵐᵒᵖ Z.Carrier) =
    (g.compactMap (f.compactMap _) : AdjointableEnd Z.Coeffᵐᵒᵖ Z.Carrier)
  rw [hrank, g.compactMap_rankOne, (g.comp f).compactMap_rankOne]; rfl

/-- Evaluation of `compactMap` on rank-one operators when the target is `self B`. -/
lemma compactMap_self_apply {X : CStarCorrespondence.{u}} {B : Type u}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : Hom X (self B)) (ξ η : X.Carrier) :
    (compactSelfEquiv (B := B)).symm (f.compactMap ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
      mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩) =
      f.mapVec ξ * star (f.mapVec η) := by
  apply (compactSelfEquiv (B := B)).injective
  exact Subtype.ext <| by
    change ((compactSelfEquiv (B := B)
        ((compactSelfEquiv (B := B)).symm (f.compactMap
          ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
            mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩)) :
        compactSubalgebra Bᵐᵒᵖ B) : AdjointableEnd Bᵐᵒᵖ B) =
      ((compactSelfEquiv (B := B) (f.mapVec ξ * star (f.mapVec η)) :
        compactSubalgebra Bᵐᵒᵖ B) : AdjointableEnd Bᵐᵒᵖ B)
    rw [StarAlgEquiv.apply_symm_apply, coe_compactSelfEquiv_apply, f.compactMap_rankOne,
      rankOne_mulOpposite_eq_leftMulHom]

end Hom

end CompactMap

/-! ### Covariant Correspondence Morphisms `Corr*_cov` and Embedding of `C*` -/

namespace Hom

/-- A correspondence morphism `(ψ, π) : Hom X Y` is *covariant* if `π(J_X) ⊆ J_Y` (C3) and
`φ_Y(π(a)) = ψ^{(1)}(φ_X(a))` for all `a ∈ J_X` (C4). -/
structure IsCovariant {X Y : CStarCorrespondence.{u}} (f : Hom X Y) : Prop where
  /-- Katsura-ideal preservation axiom (C3): `π(J_X) ⊆ J_Y`. -/
  maps_katsuraIdeal : ∀ a ∈ X.katsuraIdeal, f.mapCoeff a ∈ Y.katsuraIdeal
  /-- Covariance intertwining axiom (C4): `φ_Y(π(a)) = ψ^{(1)}(φ_X(a))` for all `a ∈ J_X`. -/
  map_leftAct_eq_compactMap : ∀ a (ha : a ∈ X.katsuraIdeal),
    Y.leftAct (f.mapCoeff a) =
      (f.compactMap ⟨X.leftAct a, mem_compactSubalgebra_iff.mpr (mem_katsuraIdeal_iff.mp ha).1⟩ :
        AdjointableEnd Y.Coeffᵐᵒᵖ Y.Carrier)

namespace IsCovariant

/-- Identity correspondence morphisms are covariant. -/
lemma id (X : CStarCorrespondence.{u}) : (Hom.id X).IsCovariant where
  maps_katsuraIdeal _ ha := ha; map_leftAct_eq_compactMap a _ := by rw [compactMap_id]; rfl

/-- Composition of covariant correspondence morphisms is covariant. -/
lemma comp {X Y Z : CStarCorrespondence.{u}} {g : Hom Y Z} {f : Hom X Y}
    (hg : g.IsCovariant) (hf : f.IsCovariant) : (g.comp f).IsCovariant where
  maps_katsuraIdeal a ha := hg.maps_katsuraIdeal _ (hf.maps_katsuraIdeal a ha)
  map_leftAct_eq_compactMap a ha := by
    have haY : f.mapCoeff a ∈ Y.katsuraIdeal := hf.maps_katsuraIdeal a ha
    have hsub : (⟨Y.leftAct (f.mapCoeff a),
          mem_compactSubalgebra_iff.mpr (mem_katsuraIdeal_iff.mp haY).1⟩ :
          compactSubalgebra Y.Coeffᵐᵒᵖ Y.Carrier) =
        f.compactMap ⟨X.leftAct a, mem_compactSubalgebra_iff.mpr (mem_katsuraIdeal_iff.mp ha).1⟩ :=
      Subtype.ext (hf.map_leftAct_eq_compactMap a ha)
    change Z.leftAct (g.mapCoeff (f.mapCoeff a)) = _
    rw [hg.map_leftAct_eq_compactMap (f.mapCoeff a) haY, hsub, compactMap_comp]; rfl

end IsCovariant

/-- Covariance criterion for `f : Hom X (self B)`: (C3) is automatic since `J_B = B`, so
covariance reduces to `π(a) = ψ^{(1)}(φ_X(a))` via `B ≃⋆ₐ[ℂ] K(B)` for all `a ∈ J_X`. -/
theorem isCovariant_self_iff {X : CStarCorrespondence.{u}} {B : Type u}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (f : Hom X (self B)) :
    f.IsCovariant ↔ ∀ a (ha : a ∈ X.katsuraIdeal),
      f.mapCoeff a = (compactSelfEquiv (B := B)).symm (f.compactMap ⟨X.leftAct a,
        mem_compactSubalgebra_iff.mpr (mem_katsuraIdeal_iff.mp ha).1⟩) := by
  constructor
  · intro hf a ha; apply (compactSelfEquiv (B := B)).injective; apply Subtype.ext
    exact (coe_compactSelfEquiv_apply _).trans <| (hf.map_leftAct_eq_compactMap a ha).trans
      (congrArg Subtype.val (StarAlgEquiv.apply_symm_apply _ _).symm)
  · intro h; refine ⟨fun a _ ↦ by rw [katsuraIdeal_self]; trivial, fun a ha ↦ ?_⟩
    simpa [coe_compactSelfEquiv_apply] using
      congrArg (fun b : B ↦ (compactSelfEquiv (B := B) b : AdjointableEnd Bᵐᵒᵖ B)) (h a ha)

section SelfMorphisms
variable {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Lift a `⋆`-homomorphism `π : A →⋆ₙₐ[ℂ] B` to a correspondence morphism `self A → self B`. -/
@[expose] noncomputable def ofStarAlgHom (π : A →⋆ₙₐ[ℂ] B) : Hom (self A) (self B) where
  mapVec := { toFun := π, map_add' := map_add π, map_smul' := map_smul π }
  mapCoeff := π
  map_leftAct _ _ := by simp
  map_inner _ _ := by simp [map_star]

@[simp, grind =] lemma ofStarAlgHom_mapVec (π : A →⋆ₙₐ[ℂ] B) (a : A) :
    (ofStarAlgHom π).mapVec a = π a := rfl

@[simp, grind =] lemma ofStarAlgHom_mapCoeff (π : A →⋆ₙₐ[ℂ] B) (a : A) :
    (ofStarAlgHom π).mapCoeff a = π a := rfl

/-- Every `⋆`-homomorphism `π : A →⋆ₙₐ[ℂ] B` lifts to a covariant correspondence morphism
`self A → self B`. -/
theorem isCovariant_ofStarAlgHom (π : A →⋆ₙₐ[ℂ] B) : (ofStarAlgHom π).IsCovariant := by
  rw [isCovariant_self_iff]; intro a _
  let ψ : compactSubalgebra Aᵐᵒᵖ A →⋆ₙₐ[ℂ] compactSubalgebra Bᵐᵒᵖ B :=
    (compactSelfEquiv (B := B)).toNonUnitalStarAlgHom.comp
      (π.comp (compactSelfEquiv (B := A)).symm.toNonUnitalStarAlgHom)
  have heq : (ofStarAlgHom π).compactMap = ψ := by
    refine compact_hom_ext_rankOne (X := self A) _ _ fun ξ η ↦ Subtype.ext ?_
    have hself : (⟨AdjointableMap.rankOne Aᵐᵒᵖ ξ η,
          mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩ :
          compactSubalgebra Aᵐᵒᵖ A) = compactSelfEquiv (B := A) (ξ * star η) :=
      Subtype.ext (rankOne_mulOpposite_eq_leftMulHom ξ η)
    have hψ : ψ (compactSelfEquiv (B := A) (ξ * star η)) =
        compactSelfEquiv (B := B) (π (ξ * star η)) := by simp [ψ]
    rw [compactMap_rankOne, hself, hψ, coe_compactSelfEquiv_apply, map_mul, map_star,
      ← rankOne_mulOpposite_eq_leftMulHom]; rfl
  have ha : (⟨(self A).leftAct a, leftMulHom_mem_compactSubalgebra a⟩ :
      compactSubalgebra Aᵐᵒᵖ A) = compactSelfEquiv (B := A) a := Subtype.ext rfl
  have hval : (ofStarAlgHom π).compactMap
      ⟨(self A).leftAct a, leftMulHom_mem_compactSubalgebra a⟩ =
      compactSelfEquiv (B := B) (π a) := by rw [heq, ha]; simp [ψ]
  rw [hval, StarAlgEquiv.symm_apply_apply]; rfl

end SelfMorphisms

end Hom

/-- Objects of the category `Corr*_cov` of `C*`-correspondences and covariant morphisms. -/
structure Cov where
  /-- Underlying `C*`-correspondence. -/
  toCorrespondence : CStarCorrespondence.{u}

namespace Cov

/-- Morphisms in `Cov` (`Corr*_cov`) are covariant correspondence morphisms. -/
@[ext] structure Hom (X Y : Cov.{u}) where
  /-- Underlying correspondence morphism `(ψ, π)`. -/
  toHom : CStarCorrespondence.Hom X.toCorrespondence Y.toCorrespondence
  /-- Covariance proof (C3)–(C4). -/
  isCovariant : toHom.IsCovariant

namespace Hom
/-- Identity morphism in `Corr*_cov`. -/
@[expose] def id (X : Cov.{u}) : Hom X X :=
  ⟨CStarCorrespondence.Hom.id X.toCorrespondence, CStarCorrespondence.Hom.IsCovariant.id _⟩

/-- Composition of covariant morphisms (`g ∘ f`). -/
@[expose] def comp {X Y Z : Cov.{u}} (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨g.toHom.comp f.toHom, g.isCovariant.comp f.isCovariant⟩
end Hom

/-- Category `Corr*_cov` of `C*`-correspondences and covariant correspondence morphisms. -/
instance instCategory : Category Cov.{u} where Hom := Hom; id := Hom.id; comp f g := g.comp f

@[simp, grind =] lemma id_toHom (X : Cov.{u}) :
    (𝟙 X : Hom X X).toHom = CStarCorrespondence.Hom.id X.toCorrespondence := rfl

@[simp, grind =] lemma comp_toHom {X Y Z : Cov.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = g.toHom.comp f.toHom := rfl

/-- Forgetful functor `Corr*_cov ⥤ Corr*`. -/
@[expose] def forget : Cov.{u} ⥤ CStarCorrespondence.{u} where
  obj X := X.toCorrespondence; map f := f.toHom

@[simp, grind =] lemma forget_obj (X : Cov.{u}) : forget.obj X = X.toCorrespondence := rfl

@[simp, grind =] lemma forget_map {X Y : Cov.{u}} (f : X ⟶ Y) : forget.map f = f.toHom := rfl

end Cov

/-- Canonical embedding functor `C* ⥤ Corr*` viewing each `C*`-algebra `A` as `(A, A)`. -/
@[expose] noncomputable def ofCStarAlgFunctor : CStarAlgCat.{u} ⥤ CStarCorrespondence.{u} where
  obj A :=
    let _ := _root_.CStarAlgebra.spectralOrder A.Carrier
    have _ := _root_.CStarAlgebra.spectralOrderedRing A.Carrier
    self A.Carrier
  map {A B} f :=
    let _ := _root_.CStarAlgebra.spectralOrder A.Carrier
    have _ := _root_.CStarAlgebra.spectralOrderedRing A.Carrier
    let _ := _root_.CStarAlgebra.spectralOrder B.Carrier
    have _ := _root_.CStarAlgebra.spectralOrderedRing B.Carrier
    Hom.ofStarAlgHom f
  map_id _ := by apply Hom.ext <;> rfl
  map_comp _ _ := by apply Hom.ext <;> rfl

/-- Canonical embedding functor `C* ⥤ Corr*_cov` viewing each `C*`-algebra `A` as `(A, A)`. -/
@[expose] noncomputable def ofCStarAlgCovFunctor : CStarAlgCat.{u} ⥤ Cov.{u} where
  obj A := ⟨ofCStarAlgFunctor.obj A⟩
  map {A B} f :=
    let _ := _root_.CStarAlgebra.spectralOrder A.Carrier
    have _ := _root_.CStarAlgebra.spectralOrderedRing A.Carrier
    let _ := _root_.CStarAlgebra.spectralOrder B.Carrier
    have _ := _root_.CStarAlgebra.spectralOrderedRing B.Carrier
    ⟨Hom.ofStarAlgHom f, Hom.isCovariant_ofStarAlgHom f⟩
  map_id _ := by apply Cov.Hom.ext; apply Hom.ext <;> rfl
  map_comp _ _ := by apply Cov.Hom.ext; apply Hom.ext <;> rfl

@[simp, grind =] lemma ofCStarAlgCovFunctor_obj (A : CStarAlgCat.{u}) :
    (ofCStarAlgCovFunctor.obj A).toCorrespondence = ofCStarAlgFunctor.obj A := rfl

@[simp, grind =] lemma ofCStarAlgCovFunctor_map {A B : CStarAlgCat.{u}} (f : A ⟶ B) :
    (ofCStarAlgCovFunctor.map f).toHom = ofCStarAlgFunctor.map f := rfl

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private theorem nontrivial_self_complex : Nontrivial (self ℂ).Carrier := inferInstance

private theorem isCovariant_id_self_complex : (Hom.id (self ℂ)).IsCovariant := Hom.IsCovariant.id _

@[reducible] private noncomputable def nonCovariantTarget : CStarCorrespondence.{0} where
  Coeff := ℂ; Carrier := C⋆ᵐᵒᵈ(ℂᵐᵒᵖ, ℂ × ℂ)
  leftAct :=
    let I : AdjointableEnd ℂᵐᵒᵖ C⋆ᵐᵒᵈ(ℂᵐᵒᵖ, ℂ × ℂ) := 1
    { toFun := fun z ↦ z • I
      map_smul' := fun c z ↦ mul_smul c z I, map_zero' := zero_smul ℂ I
      map_add' := fun z₁ z₂ ↦ add_smul z₁ z₂ I
      map_mul' := fun z₁ z₂ ↦ by ext x; simp [I, mul_smul, mul_comm z₁ z₂]
      map_star' := fun z ↦ by simp [I, star_smul] }

private noncomputable def nonCovariantHom : Hom (self ℂ) nonCovariantTarget where
  mapVec :=
    { toFun := fun z ↦ (WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).symm (z, 0)
      map_add' := fun _ _ ↦ (WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).injective (by simp)
      map_smul' := fun _ _ ↦ (WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).injective (by simp) }
  mapCoeff := NonUnitalStarAlgHom.id ℂ ℂ
  map_leftAct a ξ := (WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).injective
    (by change (a * ξ, (0 : ℂ)) = a • (ξ, 0); simp [smul_eq_mul])
  map_inner ξ η := by
    change star ξ * η = unop (⟪(WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).symm (ξ, 0),
      (WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).symm (η, 0)⟫_ℂᵐᵒᵖ)
    simp [WithCStarModule.prod_inner]

private theorem exists_hom_not_isCovariant :
    ∃ (X Y : CStarCorrespondence.{0}) (f : Hom X Y),
      Nontrivial X.Carrier ∧ Nontrivial Y.Carrier ∧ ¬ f.IsCovariant := by
  refine ⟨self ℂ, nonCovariantTarget, nonCovariantHom, inferInstance, ?_, fun hcov ↦ ?_⟩
  · refine ⟨⟨(WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).symm (1, 0), 0, fun h ↦ ?_⟩⟩
    exact one_ne_zero (congrArg (fun x : C⋆ᵐᵒᵈ(ℂᵐᵒᵖ, ℂ × ℂ) ↦ x.1) h : (1 : ℂ) = 0)
  · have h1 : (1 : ℂ) ∈ (self ℂ).katsuraIdeal := by rw [katsuraIdeal_self]; trivial
    have heq := hcov.map_leftAct_eq_compactMap 1 h1
    have hsub : (⟨(self ℂ).leftAct (1 : ℂ),
          mem_compactSubalgebra_iff.mpr (mem_katsuraIdeal_iff.mp h1).1⟩ :
          compactSubalgebra ℂᵐᵒᵖ ℂ) =
        ⟨AdjointableMap.rankOne ℂᵐᵒᵖ (1 : ℂ) 1,
          mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal 1 1)⟩ :=
      Subtype.ext (AdjointableMap.ext fun z ↦ by simp [AdjointableMap.rankOne_apply])
    rw [hsub, nonCovariantHom.compactMap_rankOne] at heq
    have heval := DFunLike.congr_fun heq ((WithCStarModule.equiv ℂᵐᵒᵖ (ℂ × ℂ)).symm (0, 1))
    simp only [nonCovariantTarget, nonCovariantHom, NonUnitalStarAlgHom.coe_id, id_eq,
      LinearMap.coe_mk, AddHom.coe_mk, AdjointableMap.rankOne_apply,
      WithCStarModule.prod_inner] at heval
    have h01 := congrArg (fun x : C⋆ᵐᵒᵈ(ℂᵐᵒᵖ, ℂ × ℂ) ↦ x.2) heval
    simp at h01

end Witnesses

end CStarCorrespondence

end PaperLib.CStarAlgebra
