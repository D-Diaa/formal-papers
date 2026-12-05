/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TauCeti.CategoryTheory.Category.Pointed.Smash.Basic

import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Vector Spaces over $\mathbb{F}_1$, Structural Operations, and Scalar Extension

Finite-dimensional vector spaces over $\mathbb{F}_1$ (`F1Vect`), modeled as finite pointed sets
`(V, 0_V)` with morphisms injective on the complement of their kernel (Szczesny, Jun–Sistko,
Kleinau): dimension formulas, subspaces, quotients, kernels, images, cokernels, mono-epi
isomorphism factorization, direct sums, lack of categorical binary products/coproducts,
smash-product tensor products, dual maps, and exact faithful scalar extension to `ModuleCat K`.

## Main declarations
* `PaperLib.F1Quiver.F1Vect`, `PaperLib.F1Quiver.F1Vect.of`, `PaperLib.F1Quiver.F1Vect.toPointed`,
  `PaperLib.F1Quiver.F1Vect.BasisElem`, `PaperLib.F1Quiver.F1Vect.dim`,
  `PaperLib.F1Quiver.F1Vect.dim_def`, `PaperLib.F1Quiver.F1Vect.dim_add_one_eq_card`,
  `PaperLib.F1Quiver.F1Vect.zeroSpace`, `PaperLib.F1Quiver.F1Vect.oneSpace`:
  $\mathbb{F}_1$-vector spaces, basis elements, and dimension.
* `PaperLib.F1Quiver.F1LinearMap`, `PaperLib.F1Quiver.F1LinearMap.id`,
  `PaperLib.F1Quiver.F1LinearMap.comp`, `PaperLib.F1Quiver.F1LinearMap.zero`:
  $\mathbb{F}_1$-linear maps and categorical instances on `F1Vect`.
* `PaperLib.F1Quiver.F1Subspace`, `PaperLib.F1Quiver.F1Subspace.toF1Vect`,
  `PaperLib.F1Quiver.F1Subspace.subtype`, `PaperLib.F1Quiver.F1Subspace.quotient`,
  `PaperLib.F1Quiver.F1Subspace.mkQ`, `PaperLib.F1Quiver.F1LinearMap.ker`,
  `PaperLib.F1Quiver.F1LinearMap.range`, `PaperLib.F1Quiver.F1LinearMap.coker`,
  `PaperLib.F1Quiver.F1LinearMap.factorIso`,
  `PaperLib.F1Quiver.F1LinearMap.mkQ_comp_factorIso_comp_subtype`:
  subspaces, quotients, and factorization.
* `PaperLib.F1Quiver.F1Vect.directSum`, `PaperLib.F1Quiver.F1Vect.inl`,
  `PaperLib.F1Quiver.F1Vect.inr`, `PaperLib.F1Quiver.F1Vect.fst`, `PaperLib.F1Quiver.F1Vect.snd`,
  `PaperLib.F1Quiver.F1Vect.dim_directSum`, `PaperLib.F1Quiver.not_hasBinaryProducts_F1Vect`,
  `PaperLib.F1Quiver.not_hasBinaryCoproducts_F1Vect`, `PaperLib.F1Quiver.F1Vect.tensor`,
  `PaperLib.F1Quiver.F1Vect.tmul`, `PaperLib.F1Quiver.F1Vect.tensorMap`,
  `PaperLib.F1Quiver.F1Vect.braiding`, `PaperLib.F1Quiver.F1Vect.dim_tensor`,
  `PaperLib.F1Quiver.F1Vect.tensorEquivSmash`:
  direct sums, lack of binary (co)products, and tensor/smash.
* `PaperLib.F1Quiver.F1LinearMap.dualMap`, `PaperLib.F1Quiver.F1LinearMap.dualMap_dualMap`,
  `PaperLib.F1Quiver.F1LinearMap.dualMap_id`, `PaperLib.F1Quiver.F1LinearMap.dualMap_comp`,
  `PaperLib.F1Quiver.F1Vect.dualEquiv`: dual maps and contravariant self-equivalence.
* `PaperLib.F1Quiver.scalarExtSpace`, `PaperLib.F1Quiver.scalarExtBasis`,
  `PaperLib.F1Quiver.finrank_scalarExtSpace`, `PaperLib.F1Quiver.scalarExtMap`,
  `PaperLib.F1Quiver.scalarExtFunctor`, `PaperLib.F1Quiver.scalarExtFunctor_faithful`,
  `PaperLib.F1Quiver.ker_scalarExtMap`, `PaperLib.F1Quiver.range_scalarExtMap`,
  `PaperLib.F1Quiver.F1ShortExact`, `PaperLib.F1Quiver.F1ShortExact.shortExact_scalarExt`:
  exact faithful scalar extension to `ModuleCat K`.
-/

public section

namespace PaperLib.F1Quiver

open CategoryTheory CategoryTheory.Limits Opposite

universe u v
/-! ### 1. Finite-Dimensional $\mathbb{F}_1$-Vector Spaces and $\mathbb{F}_1$-Linear Maps -/
/-- A finite-dimensional vector space over $\mathbb{F}_1$, modeled as a finite pointed type. -/
structure F1Vect : Type (u + 1) where
  /-- The underlying finite type of vectors. -/
  carrier : Type u
  /-- The distinguished zero element `0_V`. -/
  zero : carrier
  /-- Finiteness witness on `carrier`. -/
  fintype : Fintype carrier
namespace F1Vect
/-- Coercion from an $\mathbb{F}_1$-vector space to its underlying type. -/
instance instCoeSort : CoeSort F1Vect.{u} (Type u) := ⟨F1Vect.carrier⟩

/-- `Fintype` structure on an $\mathbb{F}_1$-vector space. -/
instance instFintype (V : F1Vect.{u}) : Fintype V := V.fintype

/-- Distinguished `Zero` instance on an $\mathbb{F}_1$-vector space. -/
instance instZero (V : F1Vect.{u}) : Zero V := ⟨V.zero⟩

@[simp] lemma zero_eq (V : F1Vect.{u}) : V.zero = (0 : V) := rfl

/-- Construct an `F1Vect` from a finite type with a `Zero` instance. -/
@[expose] def of (X : Type u) [Zero X] [Fintype X] : F1Vect.{u} := ⟨X, 0, inferInstance⟩

@[simp] lemma coe_of (X : Type u) [Zero X] [Fintype X] : (of X : Type u) = X := rfl

/-- Underlying pointed type `(V, 0)` of an $\mathbb{F}_1$-vector space. -/
@[expose] def toPointed (V : F1Vect.{u}) : Pointed.{u} := Pointed.of (0 : V)

@[simp] lemma coe_toPointed (V : F1Vect.{u}) : (V.toPointed : Type u) = V := rfl

@[simp] lemma toPointed_point (V : F1Vect.{u}) : V.toPointed.point = (0 : V) := rfl

/-- The type `{v : V // v ≠ 0}` of basis (nonzero) elements of an $\mathbb{F}_1$-vector space. -/
abbrev BasisElem (V : F1Vect.{u}) : Type u := { v : V // v ≠ 0 }

/-- Finiteness of `V.BasisElem`, constructed via classical decidability on `V`. -/
noncomputable instance instFintypeBasisElem (V : F1Vect.{u}) : Fintype V.BasisElem := by
  classical exact Subtype.fintype (fun v : V ↦ v ≠ 0)

/-- The $\mathbb{F}_1$-dimension `|V \ {0}|` of `V`. -/
@[expose] noncomputable def dim (V : F1Vect.{u}) : ℕ := Nat.card V.BasisElem

/-- Unfolding lemma for `F1Vect.dim`. -/
lemma dim_def (V : F1Vect.{u}) : V.dim = Nat.card { v : V // v ≠ 0 } := rfl

/-- The cardinality of `V` equals `dim V + 1`. -/
theorem dim_add_one_eq_card (V : F1Vect.{u}) : V.dim + 1 = Fintype.card V := by
  classical
  rw [dim_def, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun v : V ↦ v = 0),
    Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨0⟩; omega

/-- The $0$-dimensional $\mathbb{F}_1$-vector space `{0}` on `PUnit`. -/
@[expose] def zeroSpace : F1Vect.{u} := ⟨PUnit.{u + 1}, PUnit.unit, inferInstance⟩

/-- `zeroSpace` is inhabited, making `F1Vect` inhabited. -/
instance instInhabited : Inhabited F1Vect.{u} := ⟨zeroSpace⟩

/-- `zeroSpace` has a unique element. -/
instance instUniqueZeroSpace : Unique zeroSpace.{u} := ⟨⟨0⟩, fun x ↦ PUnit.ext x 0⟩

/-- The $\mathbb{F}_1$-dimension of `zeroSpace` is `0`. -/
@[simp] theorem dim_zeroSpace : zeroSpace.{u}.dim = 0 := by
  have h := dim_add_one_eq_card zeroSpace.{u}
  have hc : Fintype.card zeroSpace.{u} = 1 := Fintype.card_unique; omega

/-- The $1$-dimensional $\mathbb{F}_1$-vector space `Option PUnit` pointed at `none`. -/
@[expose] def oneSpace : F1Vect.{u} := ⟨Option PUnit.{u + 1}, none, inferInstance⟩

/-- The unique basis vector `some PUnit.unit` of `oneSpace`. -/
@[expose] def oneGen : oneSpace.{u} := some PUnit.unit

@[simp] lemma oneGen_ne_zero : (oneGen : oneSpace.{u}) ≠ 0 := Option.some_ne_none _

/-- The $\mathbb{F}_1$-dimension of `oneSpace` is `1`. -/
@[simp] theorem dim_oneSpace : oneSpace.{u}.dim = 1 := by
  have h := dim_add_one_eq_card oneSpace.{u}
  have hc : Fintype.card oneSpace.{u} = 2 := by
    change Fintype.card (Option PUnit.{u + 1}) = 2; simp
  omega
end F1Vect
/-- An $\mathbb{F}_1$-linear map `V → W`: a pointed map injective on `{v : V | f v ≠ 0}`. -/
@[ext]
structure F1LinearMap (V W : F1Vect.{u}) : Type u where
  /-- The underlying function `V → W`. -/
  toFun : V → W
  /-- Preservation of the zero element. -/
  map_zero' : toFun 0 = 0
  /-- Injectivity on the complement of `f⁻¹(0)`. -/
  inj_on_support' : ∀ ⦃v₁ v₂ : V⦄, toFun v₁ ≠ 0 → toFun v₁ = toFun v₂ → v₁ = v₂
namespace F1LinearMap
/-- `FunLike` instance on `F1LinearMap V W`. -/
instance instFunLike {V W : F1Vect.{u}} : FunLike (F1LinearMap V W) V W where
  coe := F1LinearMap.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- `ZeroHomClass` instance on `F1LinearMap V W`. -/
instance instZeroHomClass {V W : F1Vect.{u}} : ZeroHomClass (F1LinearMap V W) V W where
  map_zero f := f.map_zero'

@[simp] lemma toFun_eq_coe {V W : F1Vect.{u}} (f : F1LinearMap V W) : f.toFun = f := rfl

@[simp] lemma coe_mk {V W : F1Vect.{u}} (f : V → W) (h0 : f 0 = 0)
    (hinj : ∀ ⦃v₁ v₂ : V⦄, f v₁ ≠ 0 → f v₁ = f v₂ → v₁ = v₂) :
    ((⟨f, h0, hinj⟩ : F1LinearMap V W) : V → W) = f := rfl

/-- An $\mathbb{F}_1$-linear map sends `0` to `0`. -/
@[simp] theorem map_zero {V W : F1Vect.{u}} (f : F1LinearMap V W) : f 0 = 0 := f.map_zero'

/-- An $\mathbb{F}_1$-linear map is injective on `{v | f v ≠ 0}`. -/
theorem inj_on_support {V W : F1Vect.{u}} (f : F1LinearMap V W) {v₁ v₂ : V}
    (hv : f v₁ ≠ 0) (heq : f v₁ = f v₂) : v₁ = v₂ := f.inj_on_support' hv heq

/-- Underlying pointed morphism of an $\mathbb{F}_1$-linear map. -/
@[expose] def toPointedHom {V W : F1Vect.{u}} (f : F1LinearMap V W) : V.toPointed ⟶ W.toPointed :=
  ⟨f, f.map_zero'⟩

@[simp] lemma toPointedHom_toFun {V W : F1Vect.{u}} (f : F1LinearMap V W) :
    f.toPointedHom.toFun = f := rfl

/-- The identity $\mathbb{F}_1$-linear map on `V`. -/
@[expose] def id (V : F1Vect.{u}) : F1LinearMap V V := ⟨fun v ↦ v, rfl, fun _ _ _ h ↦ h⟩

/-- Composition of $\mathbb{F}_1$-linear maps `f : U → V` and `g : V → W`. -/
@[expose]
def comp {U V W : F1Vect.{u}} (f : F1LinearMap U V) (g : F1LinearMap V W) : F1LinearMap U W where
  toFun u := g (f u)
  map_zero' := by simp
  inj_on_support' _ _ hne heq :=
    f.inj_on_support (fun h0 ↦ hne (by simp [h0])) (g.inj_on_support hne heq)

/-- The zero $\mathbb{F}_1$-linear map sending every element of `V` to `0 : W`. -/
@[expose]
def zero (V W : F1Vect.{u}) : F1LinearMap V W := ⟨fun _ ↦ 0, rfl, fun _ _ hne _ ↦ (hne rfl).elim⟩

/-- `Zero` instance on `F1LinearMap V W`. -/
instance instZero {V W : F1Vect.{u}} : Zero (F1LinearMap V W) := ⟨zero V W⟩

/-- `Inhabited` instance on `F1LinearMap V W`. -/
instance instInhabited {V W : F1Vect.{u}} : Inhabited (F1LinearMap V W) := ⟨0⟩

/-- Since `V` and `W` are finite, `F1LinearMap V W` is finite. -/
noncomputable instance instFintype {V W : F1Vect.{u}} : Fintype (F1LinearMap V W) := by
  classical exact Fintype.ofInjective (fun f : F1LinearMap V W ↦ (f : V → W)) DFunLike.coe_injective

/-- Category instance on `F1Vect` with morphisms `F1LinearMap`. -/
instance instCategoryF1Vect : LargeCategory F1Vect.{u} where
  Hom := F1LinearMap
  id := id
  comp f g := comp f g

/-- `FunLike` instance on categorical morphisms `V ⟶ W` in `F1Vect`. -/
instance instFunLikeHom {V W : F1Vect.{u}} : FunLike (V ⟶ W) V W := F1LinearMap.instFunLike

/-- `ZeroHomClass` instance on categorical morphisms `V ⟶ W` in `F1Vect`. -/
instance instZeroHomClassHom {V W : F1Vect.{u}} : ZeroHomClass (V ⟶ W) V W :=
  F1LinearMap.instZeroHomClass

/-- `Fintype` instance on categorical morphisms `V ⟶ W` in `F1Vect`. -/
noncomputable instance instFintypeHom {V W : F1Vect.{u}} : Fintype (V ⟶ W) :=
  F1LinearMap.instFintype

@[ext] lemma hom_ext {V W : F1Vect.{u}} {f g : V ⟶ W} (h : ∀ v : V, f v = g v) : f = g :=
  DFunLike.ext f g h

@[simp] lemma id_apply (V : F1Vect.{u}) (v : V) : (𝟙 V : V ⟶ V) v = v := rfl

@[simp] lemma comp_apply {U V W : F1Vect.{u}} (f : U ⟶ V) (g : V ⟶ W) (u : U) :
    (f ≫ g) u = g (f u) := rfl

/-- `HasZeroMorphisms` instance on `F1Vect`. -/
instance instHasZeroMorphismsF1Vect : HasZeroMorphisms F1Vect.{u} where
  zero X Y := ⟨zero X Y⟩
  comp_zero _ _ := rfl
  zero_comp _ _ _ f := hom_ext fun _ ↦ f.map_zero

@[simp] lemma zero_apply (V W : F1Vect.{u}) (v : V) : (0 : V ⟶ W) v = 0 := rfl

/-- Construct an isomorphism in `F1Vect` from a pointed bijection `e : V ≃ W`. -/
@[expose] def isoOfEquiv {V W : F1Vect.{u}} (e : V ≃ W) (h0 : e 0 = 0) : V ≅ W where
  hom := ⟨e, h0, fun _ _ _ heq ↦ e.injective heq⟩
  inv := ⟨e.symm, e.symm_apply_eq.mpr h0.symm, fun _ _ _ heq ↦ e.symm.injective heq⟩
  hom_inv_id := by ext v; exact e.symm_apply_apply v
  inv_hom_id := by ext w; exact e.apply_symm_apply w

@[simp] lemma isoOfEquiv_hom_apply {V W : F1Vect.{u}} (e : V ≃ W) (h0 : e 0 = 0) (v : V) :
    (isoOfEquiv e h0).hom v = e v := rfl

@[simp] lemma isoOfEquiv_inv_apply {V W : F1Vect.{u}} (e : V ≃ W) (h0 : e 0 = 0) (w : W) :
    (isoOfEquiv e h0).inv w = e.symm w := rfl

/-- Every isomorphism in `F1Vect` has a bijective underlying map. -/
theorem bijective_of_isIso {V W : F1Vect.{u}} (f : V ⟶ W) [IsIso f] : Function.Bijective f := by
  refine ⟨fun v₁ v₂ h ↦ ?_, fun w ↦ ⟨inv f w, ?_⟩⟩
  · have h₁ := congrArg (fun g : V ⟶ V ↦ g v₁) (IsIso.hom_inv_id f)
    have h₂ := congrArg (fun g : V ⟶ V ↦ g v₂) (IsIso.hom_inv_id f)
    simp only [comp_apply, id_apply] at h₁ h₂; rw [← h₁, ← h₂, h]
  · simpa only [comp_apply, id_apply] using congrArg (fun g : W ⟶ W ↦ g w) (IsIso.inv_hom_id f)

/-- An $\mathbb{F}_1$-linear map is an isomorphism iff its underlying function is bijective. -/
theorem isIso_iff_bijective {V W : F1Vect.{u}} (f : V ⟶ W) : IsIso f ↔ Function.Bijective f :=
  ⟨fun _ ↦ bijective_of_isIso f, fun hbij ↦
    let iso := isoOfEquiv (Equiv.ofBijective f hbij) f.map_zero
    ⟨⟨iso.inv, iso.hom_inv_id, iso.inv_hom_id⟩⟩⟩

/-- Isomorphic $\mathbb{F}_1$-vector spaces have equal dimension. -/
theorem dim_eq_of_iso {V W : F1Vect.{u}} (e : V ≅ W) : V.dim = W.dim := by
  have hcard := Fintype.card_congr (Equiv.ofBijective e.hom (bijective_of_isIso e.hom))
  have hV := V.dim_add_one_eq_card; have hW := W.dim_add_one_eq_card; omega

/-- Pointed morphism `oneSpace ⟶ V` sending the generator `oneGen` to `v`. -/
@[expose] def fromOneSpace {V : F1Vect.{u}} (v : V) : F1Vect.oneSpace.{u} ⟶ V where
  toFun o := Option.elim o 0 (fun _ ↦ v)
  map_zero' := rfl
  inj_on_support'
    | none, _, hne, _ => (hne rfl).elim
    | some _, none, hne, heq => (hne heq).elim
    | some ⟨⟩, some ⟨⟩, _, _ => rfl

@[simp] lemma fromOneSpace_oneGen {V : F1Vect.{u}} (v : V) :
    fromOneSpace v F1Vect.oneGen = v := rfl

/-- A morphism `f : V ⟶ W` in `F1Vect` is a monomorphism if and only if `f` is injective. -/
theorem mono_iff_injective {V W : F1Vect.{u}} (f : V ⟶ W) : Mono f ↔ Function.Injective f := by
  refine ⟨fun _ v₁ v₂ heq ↦ ?_, fun hinj ↦ ⟨fun g₁ g₂ h ↦ hom_ext fun z ↦ hinj ?_⟩⟩
  · have hg : fromOneSpace v₁ ≫ f = fromOneSpace v₂ ≫ f := by
      ext (_ | ⟨⟨⟩⟩); exacts [f.map_zero.trans f.map_zero.symm, heq]
    exact congrArg (fun φ : F1Vect.oneSpace.{u} ⟶ V ↦ φ F1Vect.oneGen) ((cancel_mono f).mp hg)
  · exact congrArg (fun φ ↦ φ z) h

/-- A morphism `f : V ⟶ W` in `F1Vect` is an epimorphism if and only if `f` is surjective. -/
theorem epi_iff_surjective {V W : F1Vect.{u}} (f : V ⟶ W) : Epi f ↔ Function.Surjective f := by
  classical
  refine ⟨fun _ w ↦ ?_, fun hsurj ↦ ⟨fun g₁ g₂ h ↦ hom_ext fun w ↦ ?_⟩⟩
  · by_cases hw : w = 0; · exact ⟨0, by simp [hw]⟩
    by_contra hnot
    let ind : W ⟶ F1Vect.oneSpace.{u} :=
      { toFun := fun y ↦ if y = w then F1Vect.oneGen else 0
        map_zero' := ite_eq_right_iff.mpr fun h0 ↦ (hw h0.symm).elim
        inj_on_support' := fun y₁ y₂ hne heq ↦ by
          dsimp at hne heq; split_ifs at hne heq with hy₁ hy₂
          exacts [hy₁.trans hy₂.symm, (F1Vect.oneGen_ne_zero heq).elim, (hne rfl).elim,
            (hne rfl).elim] }
    have hcomp : f ≫ ind = f ≫ 0 := hom_ext fun v ↦
      ite_eq_right_iff.mpr fun hv ↦ (hnot ⟨v, hv⟩).elim
    have h0 := congrArg (fun φ : W ⟶ F1Vect.oneSpace.{u} ↦ φ w) ((cancel_epi f).mp hcomp)
    change (if w = w then F1Vect.oneGen else 0) = 0 at h0; simp only [↓reduceIte] at h0
    exact F1Vect.oneGen_ne_zero h0
  · obtain ⟨v, rfl⟩ := hsurj w; exact congrArg (fun φ ↦ φ v) h
end F1LinearMap
/-! ### 2. Subspaces, Quotients, Kernels, Images, Cokernels, and Factorization -/
/-- A subspace of an $\mathbb{F}_1$-vector space `V`, i.e., a pointed subset `0 ∈ S ⊆ V`. -/
@[ext]
structure F1Subspace (V : F1Vect.{u}) : Type u where
  /-- Underlying subset of `V`. -/
  carrier : Set V
  /-- Containment of the distinguished zero element. -/
  zero_mem' : (0 : V) ∈ carrier

namespace F1Subspace
/-- `SetLike` instance on `F1Subspace V`. -/
instance instSetLike (V : F1Vect.{u}) : SetLike (F1Subspace V) V where
  coe := F1Subspace.carrier
  coe_injective S T h := by cases S; cases T; congr

@[simp] lemma zero_mem {V : F1Vect.{u}} (S : F1Subspace V) : (0 : V) ∈ S := S.zero_mem'

/-- Zero subspace `{0}` of `V`. -/
instance instBot (V : F1Vect.{u}) : Bot (F1Subspace V) := ⟨⟨{0}, Set.mem_singleton 0⟩⟩

/-- Full subspace `V` of `V`. -/
instance instTop (V : F1Vect.{u}) : Top (F1Subspace V) := ⟨⟨Set.univ, Set.mem_univ 0⟩⟩

/-- `Inhabited` instance on `F1Subspace V` via `⊥`. -/
instance instInhabited (V : F1Vect.{u}) : Inhabited (F1Subspace V) := ⟨⊥⟩

@[simp] lemma mem_bot {V : F1Vect.{u}} {v : V} : v ∈ (⊥ : F1Subspace V) ↔ v = 0 :=
  Set.mem_singleton_iff

@[simp] lemma mem_top {V : F1Vect.{u}} (v : V) : v ∈ (⊤ : F1Subspace V) := Set.mem_univ v

/-- Underlying $\mathbb{F}_1$-vector space of a subspace `S : F1Subspace V`. -/
@[expose] noncomputable def toF1Vect {V : F1Vect.{u}} (S : F1Subspace V) : F1Vect.{u} :=
  ⟨{ v : V // v ∈ S }, ⟨0, S.zero_mem⟩, by classical exact Subtype.fintype (· ∈ S)⟩

@[simp] lemma val_zero_toF1Vect {V : F1Vect.{u}} (S : F1Subspace V) :
    (0 : S.toF1Vect).1 = (0 : V) := rfl

/-- Canonical inclusion morphism `S.toF1Vect ⟶ V`. -/
@[expose] noncomputable def subtype {V : F1Vect.{u}} (S : F1Subspace V) : S.toF1Vect ⟶ V :=
  ⟨Subtype.val, rfl, fun _ _ _ h ↦ Subtype.ext h⟩

@[simp] lemma subtype_apply {V : F1Vect.{u}} (S : F1Subspace V) (x : S.toF1Vect) :
    S.subtype x = x.1 := rfl

/-- Subspace inclusion `S.subtype` is a monomorphism. -/
instance instMonoSubtype {V : F1Vect.{u}} (S : F1Subspace V) : Mono S.subtype :=
  (F1LinearMap.mono_iff_injective S.subtype).mpr Subtype.val_injective

/-- Quotient $\mathbb{F}_1$-vector space `V / S = (V \ S) ∪ {0}` pointed at `0`. -/
@[expose] noncomputable def quotient {V : F1Vect.{u}} (S : F1Subspace V) : F1Vect.{u} :=
  ⟨{ v : V // v = 0 ∨ v ∉ S }, ⟨0, .inl rfl⟩,
    by classical exact Subtype.fintype (fun v : V ↦ v = 0 ∨ v ∉ S)⟩

@[simp] lemma val_zero_quotient {V : F1Vect.{u}} (S : F1Subspace V) :
    (0 : S.quotient).1 = (0 : V) := rfl

/-- Canonical quotient projection `mkQ : V ⟶ S.quotient` collapsing `S` to `0`. -/
@[expose] noncomputable def mkQ {V : F1Vect.{u}} (S : F1Subspace V) : V ⟶ S.quotient where
  toFun v := by classical exact if hv : v ∈ S then (⟨0, .inl rfl⟩ : S.quotient) else ⟨v, .inr hv⟩
  map_zero' := by classical exact dite_eq_left_of_eq_true (eq_true S.zero_mem)
  inj_on_support' v₁ v₂ hne heq := by
    classical
    change (if hv : v₁ ∈ S then (⟨0, .inl rfl⟩ : S.quotient) else ⟨v₁, .inr hv⟩) ≠ ⟨0, .inl rfl⟩
      at hne
    change (if hv : v₁ ∈ S then (⟨0, .inl rfl⟩ : S.quotient) else ⟨v₁, .inr hv⟩) =
      (if hv : v₂ ∈ S then (⟨0, .inl rfl⟩ : S.quotient) else ⟨v₂, .inr hv⟩) at heq
    by_cases hv₁ : v₁ ∈ S; · exact (hne (dite_eq_left_of_eq_true (eq_true hv₁))).elim
    rw [dite_eq_right_of_eq_false (eq_false hv₁)] at hne heq
    by_cases hv₂ : v₂ ∈ S; · rw [dite_eq_left_of_eq_true (eq_true hv₂)] at heq; exact (hne heq).elim
    rw [dite_eq_right_of_eq_false (eq_false hv₂)] at heq; exact Subtype.ext_iff.mp heq

@[simp] lemma mkQ_apply_of_mem {V : F1Vect.{u}} (S : F1Subspace V) {v : V} (hv : v ∈ S) :
    S.mkQ v = 0 := by classical dsimp [mkQ]; exact dite_eq_left_of_eq_true (eq_true hv)

@[simp] lemma mkQ_val_of_not_mem {V : F1Vect.{u}} (S : F1Subspace V) {v : V} (hv : v ∉ S) :
    (S.mkQ v).1 = v := by
  classical
  have hmk : S.mkQ v = (⟨v, .inr hv⟩ : S.quotient) := by
    dsimp [mkQ]; exact dite_eq_right_of_eq_false (eq_false hv)
  rw [hmk]

lemma mkQ_eq_zero_iff {V : F1Vect.{u}} (S : F1Subspace V) (v : V) : S.mkQ v = 0 ↔ v ∈ S := by
  by_cases hv : v ∈ S; · simp [hv]
  refine ⟨fun h ↦ ?_, fun h ↦ (hv h).elim⟩; have hval := congrArg Subtype.val h
  rw [mkQ_val_of_not_mem S hv, val_zero_quotient] at hval; exact (hv (hval ▸ S.zero_mem)).elim

/-- Quotient map `S.mkQ` is surjective, hence an epimorphism in `F1Vect`. -/
theorem surjective_mkQ {V : F1Vect.{u}} (S : F1Subspace V) : Function.Surjective S.mkQ := by
  rintro ⟨v, rfl | hv⟩; exacts [⟨0, S.mkQ.map_zero⟩, ⟨v, Subtype.ext (mkQ_val_of_not_mem S hv)⟩]

/-- `Epi` instance on `S.mkQ`. -/
instance instEpiMkQ {V : F1Vect.{u}} (S : F1Subspace V) : Epi S.mkQ :=
  (F1LinearMap.epi_iff_surjective S.mkQ).mpr (surjective_mkQ S)

@[simp] theorem subtype_comp_mkQ {V : F1Vect.{u}} (S : F1Subspace V) : S.subtype ≫ S.mkQ = 0 := by
  ext x; exact mkQ_apply_of_mem S x.2
end F1Subspace
namespace F1LinearMap
/-- Kernel subspace `ker f = f⁻¹({0})` of an $\mathbb{F}_1$-linear map `f : V ⟶ W`. -/
@[expose] def ker {V W : F1Vect.{u}} (f : V ⟶ W) : F1Subspace V := ⟨{ v : V | f v = 0 }, f.map_zero⟩

@[simp] lemma mem_ker {V W : F1Vect.{u}} (f : V ⟶ W) {v : V} : v ∈ ker f ↔ f v = 0 := Iff.rfl

/-- Image subspace `range f = Im(f)` of an $\mathbb{F}_1$-linear map `f : V ⟶ W`. -/
@[expose] def range {V W : F1Vect.{u}} (f : V ⟶ W) : F1Subspace W := ⟨Set.range f, ⟨0, f.map_zero⟩⟩

@[simp] lemma mem_range {V W : F1Vect.{u}} (f : V ⟶ W) {w : W} :
    w ∈ range f ↔ ∃ v : V, f v = w := Iff.rfl

/-- Cokernel space `coker f = W / Im(f)` of `f : V ⟶ W`. -/
noncomputable abbrev coker {V W : F1Vect.{u}} (f : V ⟶ W) : F1Vect.{u} := (range f).quotient

/-- Canonical isomorphism `V / ker(f) ≅ Im(f)` induced by an $\mathbb{F}_1$-linear map `f`. -/
@[expose] noncomputable def factorIso {V W : F1Vect.{u}} (f : V ⟶ W) :
    (ker f).quotient ≅ (range f).toF1Vect := by
  refine isoOfEquiv (Equiv.ofBijective
    (fun q : (ker f).quotient ↦ (⟨f q.1, ⟨q.1, rfl⟩⟩ : (range f).toF1Vect)) ⟨?_, ?_⟩)
    (Subtype.ext f.map_zero)
  · rintro ⟨v₁, rfl | hv₁⟩ ⟨v₂, rfl | hv₂⟩ h
    exacts [rfl, (hv₂ ((Subtype.ext_iff.mp h).symm.trans f.map_zero)).elim,
      Subtype.ext (f.inj_on_support hv₁ (Subtype.ext_iff.mp h)),
      Subtype.ext (f.inj_on_support hv₁ (Subtype.ext_iff.mp h))]
  · rintro ⟨_, ⟨v, rfl⟩⟩; by_cases hv : f v = 0
    exacts [⟨0, Subtype.ext (f.map_zero.trans hv.symm)⟩, ⟨⟨v, .inr hv⟩, rfl⟩]

@[simp] lemma factorIso_hom_val {V W : F1Vect.{u}} (f : V ⟶ W) (q : (ker f).quotient) :
    ((factorIso f).hom q).1 = f q.1 := rfl

/-- Canonical factorization `f = (ker f).mkQ ≫ (factorIso f).hom ≫ (range f).subtype`. -/
theorem mkQ_comp_factorIso_comp_subtype {V W : F1Vect.{u}} (f : V ⟶ W) :
    (ker f).mkQ ≫ (factorIso f).hom ≫ (range f).subtype = f := by
  ext v; simp only [comp_apply, F1Subspace.subtype_apply, factorIso_hom_val]
  by_cases hv : v ∈ ker f
  · rw [F1Subspace.mkQ_apply_of_mem (ker f) hv, F1Subspace.val_zero_quotient, f.map_zero, hv]
  · rw [F1Subspace.mkQ_val_of_not_mem (ker f) hv]
end F1LinearMap
/-! ### 3. Direct Sums and Tensor Products -/
namespace F1Vect
/-- Direct sum `V ⊕ W` of two $\mathbb{F}_1$-vector spaces
(`Option (V.BasisElem ⊕ W.BasisElem)`). -/
@[expose] noncomputable def directSum (V W : F1Vect.{u}) : F1Vect.{u} :=
  ⟨Option (V.BasisElem ⊕ W.BasisElem), none, inferInstance⟩

/-- Left inclusion `inl : V ⟶ directSum V W`. -/
@[expose] noncomputable def inl (V W : F1Vect.{u}) : V ⟶ directSum V W where
  toFun v := by classical exact if hv : v = 0 then (none : directSum V W) else some (.inl ⟨v, hv⟩)
  map_zero' := by classical exact dite_eq_left_of_eq_true (eq_true rfl)
  inj_on_support' v₁ v₂ hne heq := by
    classical
    change (if hv : v₁ = 0 then (none : directSum V W) else some (.inl ⟨v₁, hv⟩)) ≠ none at hne
    change (if hv : v₁ = 0 then (none : directSum V W) else some (.inl ⟨v₁, hv⟩)) =
      (if hv : v₂ = 0 then (none : directSum V W) else some (.inl ⟨v₂, hv⟩)) at heq
    by_cases hv₁ : v₁ = 0; · exact (hne (dite_eq_left_of_eq_true (eq_true hv₁))).elim
    by_cases hv₂ : v₂ = 0
    · rw [dite_eq_right_of_eq_false (eq_false hv₁), dite_eq_left_of_eq_true (eq_true hv₂)] at heq
      exact (Option.some_ne_none _ heq).elim
    · rw [dite_eq_right_of_eq_false (eq_false hv₁), dite_eq_right_of_eq_false (eq_false hv₂)] at heq
      injection heq with hs; injection hs with hsub; exact congrArg Subtype.val hsub

/-- Right inclusion `inr : W ⟶ directSum V W`. -/
@[expose] noncomputable def inr (V W : F1Vect.{u}) : W ⟶ directSum V W where
  toFun w := by classical exact if hw : w = 0 then (none : directSum V W) else some (.inr ⟨w, hw⟩)
  map_zero' := by classical exact dite_eq_left_of_eq_true (eq_true rfl)
  inj_on_support' w₁ w₂ hne heq := by
    classical
    change (if hw : w₁ = 0 then (none : directSum V W) else some (.inr ⟨w₁, hw⟩)) ≠ none at hne
    change (if hw : w₁ = 0 then (none : directSum V W) else some (.inr ⟨w₁, hw⟩)) =
      (if hw : w₂ = 0 then (none : directSum V W) else some (.inr ⟨w₂, hw⟩)) at heq
    by_cases hw₁ : w₁ = 0; · exact (hne (dite_eq_left_of_eq_true (eq_true hw₁))).elim
    by_cases hw₂ : w₂ = 0
    · rw [dite_eq_right_of_eq_false (eq_false hw₁), dite_eq_left_of_eq_true (eq_true hw₂)] at heq
      exact (Option.some_ne_none _ heq).elim
    · rw [dite_eq_right_of_eq_false (eq_false hw₁), dite_eq_right_of_eq_false (eq_false hw₂)] at heq
      injection heq with hs; injection hs with hsub; exact congrArg Subtype.val hsub

/-- Left projection `fst : directSum V W ⟶ V`. -/
@[expose] noncomputable def fst (V W : F1Vect.{u}) : directSum V W ⟶ V where
  toFun | none => 0 | some (.inl v) => v.1 | some (.inr _) => 0
  map_zero' := rfl
  inj_on_support'
    | none, _, hne, _ | some (.inr _), _, hne, _ => (hne rfl).elim
    | some (.inl _), none, hne, heq | some (.inl _), some (.inr _), hne, heq => (hne heq).elim
    | some (.inl _), some (.inl _), _, heq => congrArg (some ∘ Sum.inl) (Subtype.ext heq)

/-- Right projection `snd : directSum V W ⟶ W`. -/
@[expose] noncomputable def snd (V W : F1Vect.{u}) : directSum V W ⟶ W where
  toFun | none => 0 | some (.inl _) => 0 | some (.inr w) => w.1
  map_zero' := rfl
  inj_on_support'
    | none, _, hne, _ | some (.inl _), _, hne, _ => (hne rfl).elim
    | some (.inr _), none, hne, heq | some (.inr _), some (.inl _), hne, heq => (hne heq).elim
    | some (.inr _), some (.inr _), _, heq => congrArg (some ∘ Sum.inr) (Subtype.ext heq)

lemma inl_of_ne_zero (V W : F1Vect.{u}) {v : V} (hv : v ≠ 0) :
    inl V W v = some (.inl ⟨v, hv⟩) := by
  classical dsimp [inl]; exact dite_eq_right_of_eq_false (eq_false hv)

lemma inr_of_ne_zero (V W : F1Vect.{u}) {w : W} (hw : w ≠ 0) :
    inr V W w = some (.inr ⟨w, hw⟩) := by
  classical dsimp [inr]; exact dite_eq_right_of_eq_false (eq_false hw)

@[simp] lemma inl_comp_fst (V W : F1Vect.{u}) : inl V W ≫ fst V W = 𝟙 V := by
  ext v; by_cases hv : v = 0; · subst hv; exact (inl V W ≫ fst V W).map_zero
  change fst V W (inl V W v) = v; rw [inl_of_ne_zero V W hv]; rfl

@[simp] lemma inl_comp_snd (V W : F1Vect.{u}) : inl V W ≫ snd V W = 0 := by
  ext v; by_cases hv : v = 0; · subst hv; exact (inl V W ≫ snd V W).map_zero
  change snd V W (inl V W v) = 0; rw [inl_of_ne_zero V W hv]; rfl

@[simp] lemma inr_comp_fst (V W : F1Vect.{u}) : inr V W ≫ fst V W = 0 := by
  ext w; by_cases hw : w = 0; · subst hw; exact (inr V W ≫ fst V W).map_zero
  change fst V W (inr V W w) = 0; rw [inr_of_ne_zero V W hw]; rfl

@[simp] lemma inr_comp_snd (V W : F1Vect.{u}) : inr V W ≫ snd V W = 𝟙 W := by
  ext w; by_cases hw : w = 0; · subst hw; exact (inr V W ≫ snd V W).map_zero
  change snd V W (inr V W w) = w; rw [inr_of_ne_zero V W hw]; rfl

/-- Dimension of a direct sum is the sum of dimensions: `dim (directSum V W) = dim V + dim W`. -/
@[simp] theorem dim_directSum (V W : F1Vect.{u}) : (directSum V W).dim = V.dim + W.dim := by
  classical
  have hd := dim_add_one_eq_card (directSum V W)
  have hc : Fintype.card (directSum V W) = V.dim + W.dim + 1 := by
    rw [dim_def, dim_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card (Option (V.BasisElem ⊕ W.BasisElem)) = _
    simp [Fintype.card_option, Fintype.card_sum]
  omega

/-- Tensor product `V ⊗ W` of two $\mathbb{F}_1$-vector spaces
(`Option (V.BasisElem × W.BasisElem)`). -/
@[expose] noncomputable def tensor (V W : F1Vect.{u}) : F1Vect.{u} :=
  ⟨Option (V.BasisElem × W.BasisElem), none, inferInstance⟩

/-- Elementary tensor `tmul v w : tensor V W` (`v ⊗ w`), equal to `0` iff `v = 0` or `w = 0`. -/
@[expose] noncomputable def tmul {V W : F1Vect.{u}} (v : V) (w : W) : tensor V W := by
  classical exact if h : v ≠ 0 ∧ w ≠ 0 then some (⟨v, h.1⟩, ⟨w, h.2⟩) else 0

@[simp] lemma tmul_zero_left {V W : F1Vect.{u}} (w : W) : tmul (0 : V) w = 0 := by simp [tmul]

@[simp] lemma tmul_zero_right {V W : F1Vect.{u}} (v : V) : tmul v (0 : W) = 0 := by simp [tmul]

lemma tmul_of_ne_zero {V W : F1Vect.{u}} {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    tmul v w = some (⟨v, hv⟩, ⟨w, hw⟩) := by
  classical dsimp [tmul]; exact dite_eq_left_of_eq_true (eq_true ⟨hv, hw⟩)

@[simp] lemma tmul_eq_zero_iff {V W : F1Vect.{u}} {v : V} {w : W} :
    tmul v w = 0 ↔ v = 0 ∨ w = 0 := by
  by_cases hv : v = 0; · simp [hv]
  by_cases hw : w = 0; · simp [hw]
  simp only [tmul_of_ne_zero hv hw, hv, hw, or_self, iff_false]; exact Option.some_ne_none _

/-- Tensor product of two $\mathbb{F}_1$-linear maps `f : V₁ ⟶ W₁` and `g : V₂ ⟶ W₂`. -/
@[expose] noncomputable def tensorMap {V₁ W₁ V₂ W₂ : F1Vect.{u}} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂) :
    tensor V₁ V₂ ⟶ tensor W₁ W₂ where
  toFun | none => 0 | some (v, w) => tmul (f v.1) (g w.1)
  map_zero' := rfl
  inj_on_support'
    | none, _, hne, _ => (hne rfl).elim
    | some _, none, hne, heq => (hne heq).elim
    | some (v₁, w₁), some (v₂, w₂), hne, heq => by
      dsimp at hne heq
      have h1 := mt tmul_eq_zero_iff.mpr hne; have h2 := mt tmul_eq_zero_iff.mpr (heq ▸ hne)
      push Not at h1 h2; rw [tmul_of_ne_zero h1.1 h1.2, tmul_of_ne_zero h2.1 h2.2] at heq
      injection heq with hpair
      have hv := Subtype.ext (f.inj_on_support h1.1 (congrArg (fun p ↦ p.1.1) hpair))
      have hw := Subtype.ext (g.inj_on_support h1.2 (congrArg (fun p ↦ p.2.1) hpair))
      subst hv hw; rfl

@[simp] lemma tensorMap_tmul {V₁ W₁ V₂ W₂ : F1Vect.{u}} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂)
    (v : V₁) (w : V₂) : tensorMap f g (tmul v w) = tmul (f v) (g w) := by
  by_cases hv : v = 0; · subst hv; simp
  by_cases hw : w = 0; · subst hw; simp
  rw [tmul_of_ne_zero hv hw]; rfl

@[simp] lemma tensorMap_id (V W : F1Vect.{u}) : tensorMap (𝟙 V) (𝟙 W) = 𝟙 (tensor V W) := by
  ext (_ | ⟨v, w⟩); exacts [rfl, tmul_of_ne_zero v.2 w.2]

@[simp] lemma tensorMap_comp {U₁ V₁ W₁ U₂ V₂ W₂ : F1Vect.{u}}
    (f₁ : U₁ ⟶ V₁) (g₁ : V₁ ⟶ W₁) (f₂ : U₂ ⟶ V₂) (g₂ : V₂ ⟶ W₂) :
    tensorMap (f₁ ≫ g₁) (f₂ ≫ g₂) = tensorMap f₁ f₂ ≫ tensorMap g₁ g₂ := by
  ext (_ | ⟨u₁, u₂⟩); exacts [rfl, (tensorMap_tmul g₁ g₂ (f₁ u₁.1) (f₂ u₂.1)).symm]

/-- Symmetry braiding isomorphism `tensor V W ≅ tensor W V` swapping the two tensor factors. -/
@[expose] noncomputable def braiding (V W : F1Vect.{u}) : tensor V W ≅ tensor W V :=
  F1LinearMap.isoOfEquiv (Equiv.optionCongr (Equiv.prodComm V.BasisElem W.BasisElem)) rfl

@[simp] lemma braiding_hom_tmul (V W : F1Vect.{u}) (v : V) (w : W) :
    (braiding V W).hom (tmul v w) = tmul w v := by
  by_cases hv : v = 0; · subst hv; simp
  by_cases hw : w = 0; · subst hw; simp
  rw [tmul_of_ne_zero hv hw, tmul_of_ne_zero hw hv]; rfl

@[simp] lemma braiding_inv_tmul (V W : F1Vect.{u}) (w : W) (v : V) :
    (braiding V W).inv (tmul w v) = tmul v w := by
  by_cases hv : v = 0; · subst hv; simp
  by_cases hw : w = 0; · subst hw; simp
  rw [tmul_of_ne_zero hw hv, tmul_of_ne_zero hv hw]; rfl

/-- Dimension of a tensor product is the product of dimensions:
`dim (tensor V W) = dim V * dim W`. -/
@[simp] theorem dim_tensor (V W : F1Vect.{u}) : (tensor V W).dim = V.dim * W.dim := by
  classical
  have hd := dim_add_one_eq_card (tensor V W)
  have hc : Fintype.card (tensor V W) = V.dim * W.dim + 1 := by
    rw [dim_def, dim_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card (Option (V.BasisElem × W.BasisElem)) = _
    simp [Fintype.card_option, Fintype.card_prod]
  omega

/-- Pointed equivalence `(tensor V W).toPointed ≃ Pointed.smash V.toPointed W.toPointed`
identifying the $\mathbb{F}_1$-tensor product with the smash product of pointed types. -/
@[expose] noncomputable def tensorEquivSmash (V W : F1Vect.{u}) :
    (tensor V W).toPointed ≃ Pointed.smash V.toPointed W.toPointed :=
  let liftHom : Pointed.smash V.toPointed W.toPointed ⟶ (tensor V W).toPointed :=
    Pointed.smash.lift (X := V.toPointed) (Y := W.toPointed) (Z := (tensor V W).toPointed)
      (fun v w ↦ tmul (V := V) (W := W) v w) (fun w ↦ tmul_zero_left (V := V) (W := W) w)
      (fun v ↦ tmul_zero_right (V := V) (W := W) v)
  have hlift (v : V) (w : W) :
      liftHom.toFun (Pointed.smash.mk (X := V.toPointed) (Y := W.toPointed) v w) = tmul v w :=
    Pointed.smash.lift_mk (X := V.toPointed) (Y := W.toPointed) (Z := (tensor V W).toPointed)
      (fun v w ↦ tmul (V := V) (W := W) v w) (fun w ↦ tmul_zero_left (V := V) (W := W) w)
      (fun v ↦ tmul_zero_right (V := V) (W := W) v) v w
  { toFun | none => (Pointed.smash V.toPointed W.toPointed).point
          | some (v, w) => Pointed.smash.mk (X := V.toPointed) (Y := W.toPointed) v.1 w.1
    invFun := liftHom.toFun
    left_inv | none => liftHom.map_point
             | some (v, w) => (hlift v.1 w.1).trans (tmul_of_ne_zero v.2 w.2)
    right_inv a := by
      induction a using Pointed.smash.ind with
      | h v w =>
        let v' : V := v; let w' : W := w
        change (match liftHom.toFun
            (Pointed.smash.mk (X := V.toPointed) (Y := W.toPointed) v' w') with
          | none => (Pointed.smash V.toPointed W.toPointed).point
          | some (a, b) => Pointed.smash.mk (X := V.toPointed) (Y := W.toPointed) a.1 b.1) =
          Pointed.smash.mk (X := V.toPointed) (Y := W.toPointed) v' w'
        rw [hlift]; by_cases hv : v' = 0
        · rw [hv, tmul_zero_left]
          exact (Pointed.smash.mk_point_left (X := V.toPointed) (Y := W.toPointed) w').symm
        · by_cases hw : w' = 0
          · rw [hw, tmul_zero_right]
            exact (Pointed.smash.mk_point_right (X := V.toPointed) (Y := W.toPointed) v').symm
          · rw [tmul_of_ne_zero hv hw] }

lemma tensorEquivSmash_zero (V W : F1Vect.{u}) :
    tensorEquivSmash V W (0 : tensor V W) = (Pointed.smash V.toPointed W.toPointed).point := rfl

lemma tensorEquivSmash_tmul (V W : F1Vect.{u}) (v : V) (w : W) :
    tensorEquivSmash V W (tmul v w) =
      Pointed.smash.mk (X := V.toPointed) (Y := W.toPointed) v w := by
  by_cases hv : v = 0
  · subst hv; exact (congrArg (tensorEquivSmash V W) (tmul_zero_left w)).trans
      (Pointed.smash.mk_point_left (X := V.toPointed) (Y := W.toPointed) w).symm
  · by_cases hw : w = 0
    · subst hw; exact (congrArg (tensorEquivSmash V W) (tmul_zero_right v)).trans
        (Pointed.smash.mk_point_right (X := V.toPointed) (Y := W.toPointed) v).symm
    · rw [tmul_of_ne_zero hv hw]; rfl
end F1Vect
/-! ### 4. Dual Maps, Contravariant Self-Equivalence, and Lack of Products/Coproducts -/
namespace F1LinearMap
/-- Dual (transpose) $\mathbb{F}_1$-linear map `f^t : W ⟶ V` sending `w ≠ 0` to the unique `v`
with `f v = w` if `w ∈ range f`, and sending all other elements to `0`. -/
@[expose] noncomputable def dualMap {V W : F1Vect.{u}} (f : V ⟶ W) : W ⟶ V where
  toFun w := by classical exact if hw : w ≠ 0 ∧ ∃ v : V, f v = w then hw.2.choose else 0
  map_zero' := by simp
  inj_on_support' w₁ w₂ hne heq := by
    classical dsimp at hne heq; split_ifs at hne heq with hw₁ hw₂
    exacts [by rw [← hw₁.2.choose_spec, ← hw₂.2.choose_spec, heq], (hne heq).elim,
      (hne rfl).elim, (hne rfl).elim]

/-- If `f v = w` and `w ≠ 0`, then `dualMap f w = v`. -/
theorem dualMap_apply_eq {V W : F1Vect.{u}} (f : V ⟶ W) {v : V} {w : W}
    (hfw : f v = w) (hw : w ≠ 0) : dualMap f w = v := by
  classical
  have hex : w ≠ 0 ∧ ∃ u : V, f u = w := ⟨hw, v, hfw⟩
  change (if h : w ≠ 0 ∧ ∃ u : V, f u = w then h.2.choose else 0) = v
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact f.inj_on_support (hex.2.choose_spec.symm ▸ hw) (hex.2.choose_spec.trans hfw.symm)

/-- Simplification of `dualMap f (f v)` when `f v ≠ 0`. -/
@[simp] theorem dualMap_apply_self {V W : F1Vect.{u}} (f : V ⟶ W) {v : V} (hv : f v ≠ 0) :
    dualMap f (f v) = v := dualMap_apply_eq f rfl hv

/-- If `w ∉ range f`, then `dualMap f w = 0`. -/
@[simp] theorem dualMap_apply_of_not_mem_range {V W : F1Vect.{u}} (f : V ⟶ W) {w : W}
    (hw : w ∉ range f) : dualMap f w = 0 := by
  classical
  change (if h : w ≠ 0 ∧ ∃ u : V, f u = w then h.2.choose else 0) = 0
  exact dite_eq_right_iff.mpr fun h ↦ (hw h.2).elim

/-- Double transpose is the identity: `(f^t)^t = f`. -/
@[simp] theorem dualMap_dualMap {V W : F1Vect.{u}} (f : V ⟶ W) : dualMap (dualMap f) = f := by
  ext v; by_cases hv : v = 0; · subst hv; simp
  by_cases hfv : f v = 0
  · rw [hfv]; refine dualMap_apply_of_not_mem_range (dualMap f) fun ⟨w, hw⟩ ↦ ?_
    by_cases hwr : w ∈ range f
    · obtain ⟨u, rfl⟩ := hwr
      have hw0 : f u ≠ 0 := fun h0 ↦ hv (by rw [← hw, h0, map_zero])
      exact hw0 ((by rw [← dualMap_apply_eq f rfl hw0, hw] : u = v) ▸ hfv)
    · exact hv (by rw [← hw, dualMap_apply_of_not_mem_range f hwr])
  · exact dualMap_apply_eq (dualMap f) (dualMap_apply_eq f rfl hfv) hv

@[simp] theorem dualMap_id (V : F1Vect.{u}) : dualMap (𝟙 V) = 𝟙 V := by
  ext v; by_cases hv : v = 0; · subst hv; simp
  exact dualMap_apply_eq (𝟙 V) rfl hv

@[simp] theorem dualMap_zero (V W : F1Vect.{u}) : dualMap (0 : V ⟶ W) = 0 := by
  ext w; by_cases hw : w = 0; · subst hw; simp
  exact dualMap_apply_of_not_mem_range (0 : V ⟶ W) fun ⟨_, hv⟩ ↦ hw hv.symm

/-- Contravariance of dual maps: `(f ≫ g)^t = g^t ≫ f^t`. -/
@[simp] theorem dualMap_comp {U V W : F1Vect.{u}} (f : U ⟶ V) (g : V ⟶ W) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  ext w; by_cases hw : w = 0; · subst hw; simp
  by_cases hgw : w ∈ range g
  · obtain ⟨v, rfl⟩ := hgw; have hgv : g v ≠ 0 := hw
    rw [comp_apply, dualMap_apply_eq g rfl hgv]
    by_cases hfv : v ∈ range f
    · obtain ⟨u, rfl⟩ := hfv
      rw [dualMap_apply_eq f rfl fun h0 ↦ hgv (by simp [h0])]
      exact dualMap_apply_eq (f ≫ g) rfl hgv
    · rw [dualMap_apply_of_not_mem_range f hfv]
      exact dualMap_apply_of_not_mem_range (f ≫ g) fun ⟨u, hu⟩ ↦
        hfv ⟨u, (g.inj_on_support hgv (hu.symm : g v = g (f u))).symm⟩
  · rw [comp_apply, dualMap_apply_of_not_mem_range g hgw, map_zero]
    exact dualMap_apply_of_not_mem_range (f ≫ g) fun ⟨u, hu⟩ ↦ hgw ⟨f u, hu⟩
end F1LinearMap
namespace F1Vect
/-- Contravariant functor `F1Vectᵒᵖ ⥤ F1Vect` acting as identity on objects and `dualMap` on
morphisms. -/
@[expose] noncomputable def dualFunctor : F1Vect.{u}ᵒᵖ ⥤ F1Vect.{u} where
  obj V := unop V
  map f := F1LinearMap.dualMap f.unop
  map_id V := F1LinearMap.dualMap_id (unop V)
  map_comp f g := F1LinearMap.dualMap_comp g.unop f.unop

/-- Contravariant self-equivalence `F1Vectᵒᵖ ≌ F1Vect` induced by `dualMap`. -/
@[expose] noncomputable def dualEquiv : F1Vect.{u}ᵒᵖ ≌ F1Vect.{u} where
  functor := dualFunctor
  inverse := dualFunctor.rightOp
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by cases f; simp [dualFunctor]; rfl
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by simp [dualFunctor]
  functor_unitIso_comp X := by cases X; simp [dualFunctor]
end F1Vect
private def oneSpaceHomEquiv (V : F1Vect.{u}) : (F1Vect.oneSpace.{u} ⟶ V) ≃ V where
  toFun f := f F1Vect.oneGen
  invFun := F1LinearMap.fromOneSpace
  left_inv f := by ext (_ | ⟨⟨⟩⟩); exacts [f.map_zero.symm, rfl]
  right_inv _ := rfl

private lemma card_hom_twoSpace (V : F1Vect.{u}) :
    Fintype.card (F1Vect.directSum F1Vect.oneSpace.{u} F1Vect.oneSpace.{u} ⟶ V) =
      1 + 2 * V.dim + V.dim * (V.dim - 1) := by
  classical
  let X := F1Vect.directSum F1Vect.oneSpace.{u} F1Vect.oneSpace.{u}
  let g0 : F1Vect.oneSpace.{u}.BasisElem := ⟨F1Vect.oneGen, F1Vect.oneGen_ne_zero⟩
  let GoodPair := { p : V × V // p.1 ≠ 0 → p.1 = p.2 → False }
  have huq (u₁ u₂ : F1Vect.oneSpace.{u}.BasisElem) : u₁ = u₂ := by
    rcases u₁ with ⟨_ | ⟨⟨⟩⟩, h₁⟩; · exact (h₁ rfl).elim
    rcases u₂ with ⟨_ | ⟨⟨⟩⟩, h₂⟩; exacts [(h₂ rfl).elim, rfl]
  let e : (X ⟶ V) ≃ GoodPair :=
    { toFun := fun f ↦ ⟨(f (some (.inl g0)), f (some (.inr g0))), fun hne heq ↦ by
        injection f.inj_on_support hne heq with hs; exact Sum.inl_ne_inr hs⟩
      invFun := fun p ↦
        { toFun := fun | none => 0 | some (.inl _) => p.1.1 | some (.inr _) => p.1.2
          map_zero' := rfl
          inj_on_support' := by
            rintro (_ | ⟨u₁ | w₁⟩) (_ | ⟨u₂ | w₂⟩) hne heq
            exacts [(hne rfl).elim, (hne rfl).elim, (hne rfl).elim, (hne heq).elim,
              congrArg (some ∘ Sum.inl) (huq u₁ u₂), (p.2 hne heq).elim, (hne heq).elim,
              (p.2 (by dsimp at hne heq; exact heq ▸ hne) heq.symm).elim,
              congrArg (some ∘ Sum.inr) (huq w₁ w₂)] }
      left_inv := fun f ↦ by
        ext (_ | ⟨u | w⟩); exacts [f.map_zero.symm, congrArg (f ∘ some ∘ Sum.inl) (huq g0 u),
          congrArg (f ∘ some ∘ Sum.inr) (huq g0 w)]
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hbad : Fintype.card { p : V × V // ¬(p.1 ≠ 0 → p.1 = p.2 → False) } = V.dim := by
    let ebad : { p : V × V // ¬(p.1 ≠ 0 → p.1 = p.2 → False) } ≃ V.BasisElem :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, by push Not at hp; exact hp.1⟩
        invFun := fun v ↦ ⟨(v.1, v.1), by push Not; exact ⟨v.2, rfl, trivial⟩⟩
        left_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ by push Not at hp; exact Subtype.ext (Prod.ext rfl hp.2.1)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr ebad, ← Nat.card_eq_fintype_card, ← F1Vect.dim_def]
  have hcompl : Fintype.card { p : V × V // ¬(p.1 ≠ 0 → p.1 = p.2 → False) } =
      Fintype.card (V × V) - Fintype.card GoodPair :=
    Fintype.card_subtype_compl (fun p : V × V ↦ p.1 ≠ 0 → p.1 = p.2 → False)
  have hle : Fintype.card GoodPair ≤ Fintype.card (V × V) := Fintype.card_subtype_le _
  have hprod : Fintype.card (V × V) = (V.dim + 1) * (V.dim + 1) := by
    rw [Fintype.card_prod, ← F1Vect.dim_add_one_eq_card]
  have hsum : Fintype.card GoodPair + V.dim = (V.dim + 1) * (V.dim + 1) := by
    have hc1 : Fintype.card GoodPair +
        Fintype.card { p : V × V // ¬(p.1 ≠ 0 → p.1 = p.2 → False) } =
        Fintype.card (V × V) := by omega
    rw [hbad, hprod] at hc1; exact hc1
  change Fintype.card (X ⟶ V) = _; rw [Fintype.card_congr e]
  rcases hdim : V.dim with _ | d; · rw [hdim] at hsum; omega
  rw [hdim] at hsum
  have halg : (d + 1 + 1) * (d + 1 + 1) = (1 + 2 * (d + 1) + (d + 1) * d) + (d + 1) := by ring
  change Fintype.card GoodPair = 1 + 2 * (d + 1) + (d + 1) * d; omega

/-- `F1Vect` does not admit all categorical binary products. -/
theorem not_hasBinaryProducts_F1Vect : ¬ HasBinaryProducts F1Vect.{u} := by
  classical
  intro _
  let L := F1Vect.oneSpace.{u}; let c := limit.cone (pair L L); let hc := limit.isLimit (pair L L)
  let P : F1Vect.{u} := c.pt
  let π₁ : P ⟶ L := c.π.app ⟨WalkingPair.left⟩; let π₂ : P ⟶ L := c.π.app ⟨WalkingPair.right⟩
  let prodEquiv (Z : F1Vect.{u}) : (Z ⟶ P) ≃ (Z ⟶ L) × (Z ⟶ L) :=
    { toFun := fun f ↦ (f ≫ π₁, f ≫ π₂)
      invFun := fun fg ↦ hc.lift (BinaryFan.mk fg.1 fg.2)
      left_inv := fun f ↦ hc.hom_ext fun ⟨j⟩ ↦ by
        cases j; exacts [hc.fac _ ⟨WalkingPair.left⟩, hc.fac _ ⟨WalkingPair.right⟩]
      right_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext (hc.fac _ ⟨WalkingPair.left⟩)
        (hc.fac _ ⟨WalkingPair.right⟩) }
  have hLL : Fintype.card (L ⟶ L) = 2 := by
    rw [Fintype.card_congr (oneSpaceHomEquiv L), ← F1Vect.dim_add_one_eq_card, F1Vect.dim_oneSpace]
  have hPcard : Fintype.card P = 4 := by
    rw [← Fintype.card_congr (oneSpaceHomEquiv P), Fintype.card_congr (prodEquiv L),
      Fintype.card_prod, hLL]
  have hPdim : P.dim = 3 := by have := F1Vect.dim_add_one_eq_card P; omega
  let X := F1Vect.directSum L L
  have hXL : Fintype.card (X ⟶ L) = 3 := by rw [card_hom_twoSpace L, F1Vect.dim_oneSpace]
  have hXP_prod : Fintype.card (X ⟶ P) = 9 := by
    rw [Fintype.card_congr (prodEquiv X), Fintype.card_prod, hXL]
  have hXP_direct : Fintype.card (X ⟶ P) = 13 := by rw [card_hom_twoSpace P, hPdim]
  omega

/-- `F1Vect` does not admit all categorical binary coproducts. -/
theorem not_hasBinaryCoproducts_F1Vect : ¬ HasBinaryCoproducts F1Vect.{u} := fun _ ↦
  have : HasProductsOfShape WalkingPair F1Vect.{u}ᵒᵖ := inferInstance
  not_hasBinaryProducts_F1Vect.{u}
    (Adjunction.hasLimitsOfShape_of_equivalence F1Vect.dualEquiv.{u}.inverse)
/-! ### 5. Scalar Extension $(-)^K : \mathrm{Vect}(\mathbb{F}_1) \to \mathrm{Vect}(K)$ -/
section ScalarExtension
variable (K : Type v) [Field K]
/-- Scalar extension $V^K = V \otimes_{\mathbb{F}_1} K$ of `V` (`V.BasisElem →₀ K`). -/
abbrev scalarExtSpace (V : F1Vect.{u}) : Type (max u v) := V.BasisElem →₀ K

/-- Canonical `K`-basis `Finsupp.basisSingleOne` of `scalarExtSpace K V` on `V.BasisElem`. -/
@[expose] noncomputable def scalarExtBasis (V : F1Vect.{u}) :
    Module.Basis V.BasisElem K (scalarExtSpace K V) := Finsupp.basisSingleOne

@[simp] lemma scalarExtBasis_apply (V : F1Vect.{u}) (b : V.BasisElem) :
    scalarExtBasis K V b = Finsupp.single b 1 := rfl

/-- `FiniteDimensional K` instance on `scalarExtSpace K V`. -/
noncomputable instance instFiniteDimensionalScalarExtSpace (V : F1Vect.{u}) :
    FiniteDimensional K (scalarExtSpace K V) := Module.Finite.of_basis (scalarExtBasis K V)

/-- Scalar extension preserves dimension: `finrank K (scalarExtSpace K V) = V.dim`. -/
theorem finrank_scalarExtSpace (V : F1Vect.{u}) :
    Module.finrank K (scalarExtSpace K V) = V.dim := by
  rw [Module.finrank_eq_card_basis (scalarExtBasis K V), F1Vect.dim_def, Nat.card_eq_fintype_card]

/-- Scalar extension $f^K : V^K \to_K W^K$ of an $\mathbb{F}_1$-linear map `f : V ⟶ W`. -/
@[expose] noncomputable def scalarExtMap {V W : F1Vect.{u}} (f : V ⟶ W) :
    scalarExtSpace K V →ₗ[K] scalarExtSpace K W :=
  Finsupp.linearCombination K fun b : V.BasisElem ↦ by
    classical exact if h : f b.1 ≠ 0 then Finsupp.single ⟨f b.1, h⟩ 1 else 0

@[simp] lemma scalarExtMap_single_of_ne_zero {V W : F1Vect.{u}} (f : V ⟶ W) (b : V.BasisElem)
    (h : f b.1 ≠ 0) (c : K) :
    scalarExtMap K f (Finsupp.single b c) = Finsupp.single ⟨f b.1, h⟩ c := by
  classical
  rw [scalarExtMap, Finsupp.linearCombination_single, dite_eq_left_of_eq_true (eq_true h),
    Finsupp.smul_single, smul_eq_mul, mul_one]

@[simp] lemma scalarExtMap_single_of_eq_zero {V W : F1Vect.{u}} (f : V ⟶ W) (b : V.BasisElem)
    (h : f b.1 = 0) (c : K) : scalarExtMap K f (Finsupp.single b c) = 0 := by
  classical
  rw [scalarExtMap, Finsupp.linearCombination_single,
    dite_eq_right_of_eq_false (eq_false (not_not.mpr h)), smul_zero]

/-- Coordinate of `scalarExtMap K f x` at `w : W.BasisElem` when `f v = w.1`. -/
lemma scalarExtMap_apply_of_eq {V W : F1Vect.{u}} (f : V ⟶ W) (x : scalarExtSpace K V)
    {v : V} {w : W.BasisElem} (hv : f v = w.1) :
    scalarExtMap K f x w = x ⟨v, fun h0 ↦ w.2 (hv.symm.trans (by rw [h0, f.map_zero]))⟩ := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx₁ hx₂ => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx₁, hx₂]
  | single b c =>
    have hv0 : v ≠ 0 := fun h0 ↦ w.2 (hv.symm.trans (by rw [h0, f.map_zero]))
    by_cases hbv : b = ⟨v, hv0⟩
    · subst hbv; have hfb : f v ≠ 0 := hv ▸ w.2
      rw [scalarExtMap_single_of_ne_zero K f ⟨v, hv0⟩ hfb, Finsupp.single_eq_same,
        show (⟨f v, hfb⟩ : W.BasisElem) = w from Subtype.ext hv, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hbv)]
      by_cases hfb : f b.1 = 0
      · rw [scalarExtMap_single_of_eq_zero K f b hfb, Finsupp.coe_zero, Pi.zero_apply]
      · rw [scalarExtMap_single_of_ne_zero K f b hfb]
        refine Finsupp.single_eq_of_ne fun hw_eq ↦ hbv (Subtype.ext ?_)
        exact f.inj_on_support hfb ((congrArg Subtype.val hw_eq.symm).trans hv.symm)

/-- Coordinate of `scalarExtMap K f x` at `w : W.BasisElem` vanishes when `w.1 ∉ range f`. -/
lemma scalarExtMap_apply_of_not_mem_range {V W : F1Vect.{u}} (f : V ⟶ W)
    (x : scalarExtSpace K V) {w : W.BasisElem} (hw : w.1 ∉ F1LinearMap.range f) :
    scalarExtMap K f x w = 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx₁ hx₂ => rw [map_add, Finsupp.add_apply, hx₁, hx₂, add_zero]
  | single b c =>
    by_cases hfb : f b.1 = 0
    · rw [scalarExtMap_single_of_eq_zero K f b hfb, Finsupp.coe_zero, Pi.zero_apply]
    · rw [scalarExtMap_single_of_ne_zero K f b hfb]
      exact Finsupp.single_eq_of_ne fun heq ↦ hw ⟨b.1, congrArg Subtype.val heq.symm⟩

@[simp] theorem scalarExtMap_id (V : F1Vect.{u}) : scalarExtMap K (𝟙 V) = LinearMap.id :=
  (scalarExtBasis K V).ext fun b ↦ scalarExtMap_single_of_ne_zero K (𝟙 V) b b.2 1

@[simp] theorem scalarExtMap_comp {U V W : F1Vect.{u}} (f : U ⟶ V) (g : V ⟶ W) :
    scalarExtMap K (f ≫ g) = (scalarExtMap K g).comp (scalarExtMap K f) := by
  apply (scalarExtBasis K U).ext; intro b
  simp only [scalarExtBasis_apply, LinearMap.coe_comp, Function.comp_apply]
  by_cases hfb : f b.1 = 0
  · rw [scalarExtMap_single_of_eq_zero K (f ≫ g) b (by simp [hfb]),
      scalarExtMap_single_of_eq_zero K f b hfb, map_zero]
  · rw [scalarExtMap_single_of_ne_zero K f b hfb]; by_cases hgfb : g (f b.1) = 0
    · rw [scalarExtMap_single_of_eq_zero K (f ≫ g) b hgfb,
        scalarExtMap_single_of_eq_zero K g ⟨f b.1, hfb⟩ hgfb]
    · rw [scalarExtMap_single_of_ne_zero K (f ≫ g) b hgfb,
        scalarExtMap_single_of_ne_zero K g ⟨f b.1, hfb⟩ hgfb]; rfl

@[simp] theorem scalarExtMap_zero (V W : F1Vect.{u}) : scalarExtMap K (0 : V ⟶ W) = 0 :=
  (scalarExtBasis K V).ext fun b ↦ scalarExtMap_single_of_eq_zero K (0 : V ⟶ W) b rfl 1

/-- Scalar extension functor $(-)^K : \mathrm{Vect}(\mathbb{F}_1) \to \mathrm{ModuleCat}(K)`. -/
@[expose] noncomputable def scalarExtFunctor : F1Vect.{u} ⥤ ModuleCat.{max u v} K where
  obj V := ModuleCat.of K (scalarExtSpace K V)
  map f := ModuleCat.ofHom (scalarExtMap K f)
  map_id V := by ext1; exact scalarExtMap_id K V
  map_comp f g := by ext1; exact scalarExtMap_comp K f g

/-- `scalarExtFunctor K` preserves zero morphisms. -/
instance instPreservesZeroMorphismsScalarExtFunctor :
    (scalarExtFunctor.{u, v} K).PreservesZeroMorphisms where
  map_zero V W := by
    change ModuleCat.ofHom (scalarExtMap K (0 : V ⟶ W)) = 0; rw [scalarExtMap_zero]; rfl

/-- Submodule of `scalarExtSpace K V` spanned by the nonzero elements of an `F1Subspace S`. -/
@[expose] noncomputable def scalarExtSubspace {V : F1Vect.{u}} (S : F1Subspace V) :
    Submodule K (scalarExtSpace K V) := Finsupp.supported K K { b : V.BasisElem | b.1 ∈ S }

lemma mem_scalarExtSubspace_iff {V : F1Vect.{u}} (S : F1Subspace V) (x : scalarExtSpace K V) :
    x ∈ scalarExtSubspace K S ↔ ∀ b : V.BasisElem, b.1 ∉ S → x b = 0 := Finsupp.mem_supported' K x

/-- `scalarExtSubspace K S` equals the `K`-linear span of the basis vectors in `S \ {0}`. -/
theorem scalarExtSubspace_eq_span {V : F1Vect.{u}} (S : F1Subspace V) :
    scalarExtSubspace K S = Submodule.span K ((fun b : V.BasisElem ↦ Finsupp.single b (1 : K)) ''
      { b : V.BasisElem | b.1 ∈ S }) :=
  Finsupp.supported_eq_span_single (R := K) { b : V.BasisElem | b.1 ∈ S }

/-- Scalar extension functor `scalarExtFunctor K` is faithful. -/
theorem scalarExtFunctor_faithful : (scalarExtFunctor.{u, v} K).Faithful where
  map_injective {V W} f g hfg := by
    have hlin : scalarExtMap K f = scalarExtMap K g := congrArg ModuleCat.Hom.hom hfg
    have haux {f' g' : V ⟶ W} (h : scalarExtMap K f' = scalarExtMap K g') {v : V} (hv : f' v ≠ 0) :
        f' v = g' v := by
      have hv0 : v ≠ 0 := fun h0 ↦ hv (by simp [h0])
      let x := Finsupp.single (⟨v, hv0⟩ : V.BasisElem) (1 : K)
      have heval := congrArg (fun y : scalarExtSpace K W ↦ y ⟨f' v, hv⟩) (LinearMap.congr_fun h x)
      rw [scalarExtMap_apply_of_eq K f' x (w := ⟨f' v, hv⟩) rfl, Finsupp.single_eq_same] at heval
      by_contra hne
      by_cases hgr : f' v ∈ F1LinearMap.range g'
      · obtain ⟨u, hu⟩ := hgr
        have huv : u ≠ v := fun h0 ↦ hne (hu.symm.trans (h0 ▸ rfl))
        rw [scalarExtMap_apply_of_eq K g' x (w := ⟨f' v, hv⟩) hu,
          Finsupp.single_eq_of_ne (fun hs ↦ huv (congrArg Subtype.val hs))] at heval
        exact one_ne_zero heval
      · rw [scalarExtMap_apply_of_not_mem_range K g' x (w := ⟨f' v, hv⟩) hgr] at heval
        exact one_ne_zero heval
    ext v; by_cases hfv : f v = 0
    · by_cases hgv : g v = 0; exacts [hfv.trans hgv.symm, (haux hlin.symm hgv).symm]
    · exact haux hlin hfv

/-- Kernel compatibility: `ker (scalarExtMap K f)` is the submodule supported on `ker f \ {0}`. -/
theorem ker_scalarExtMap {V W : F1Vect.{u}} (f : V ⟶ W) :
    LinearMap.ker (scalarExtMap K f) = scalarExtSubspace K (F1LinearMap.ker f) := by
  ext x; rw [LinearMap.mem_ker, mem_scalarExtSubspace_iff]
  refine ⟨fun hx b hb ↦ ?_, fun hx ↦ ?_⟩
  · simpa [scalarExtMap_apply_of_eq K f x (w := ⟨f b.1, hb⟩) rfl] using
      congrArg (fun y : scalarExtSpace K W ↦ y ⟨f b.1, hb⟩) hx
  · ext w; simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hw : w.1 ∈ F1LinearMap.range f
    · obtain ⟨v, hv⟩ := hw; rw [scalarExtMap_apply_of_eq K f x hv]
      exact hx _ fun hmem ↦ w.2 (hv.symm.trans hmem)
    · exact scalarExtMap_apply_of_not_mem_range K f x hw

/-- Image compatibility: `range (scalarExtMap K f)` is the submodule supported on
`range f \ {0}`. -/
theorem range_scalarExtMap {V W : F1Vect.{u}} (f : V ⟶ W) :
    LinearMap.range (scalarExtMap K f) = scalarExtSubspace K (F1LinearMap.range f) := by
  ext y; rw [LinearMap.mem_range, mem_scalarExtSubspace_iff]
  refine ⟨fun ⟨x, hx⟩ w hw ↦ hx ▸ scalarExtMap_apply_of_not_mem_range K f x hw, fun hy ↦ ?_⟩
  classical
  refine ⟨y.sum fun w c ↦ if hw : w.1 ∈ F1LinearMap.range f then
    Finsupp.single ⟨F1LinearMap.dualMap f w.1, fun h0 ↦ by
      obtain ⟨v, hv⟩ := hw; have hd := F1LinearMap.dualMap_apply_eq f hv w.2
      exact w.2 (hv.symm.trans (by rw [← hd, h0, f.map_zero]))⟩ c else 0, ?_⟩
  rw [map_finsuppSum]; conv_rhs => rw [← Finsupp.sum_single y]
  refine Finsupp.sum_congr fun w hw_supp ↦ ?_
  have hwr : w.1 ∈ F1LinearMap.range f := by
    by_contra hnot; exact Finsupp.mem_support_iff.mp hw_supp (hy w hnot)
  rw [dite_eq_left_of_eq_true (eq_true hwr)]; obtain ⟨v, hv⟩ := hwr
  have hfv_eq : f (F1LinearMap.dualMap f w.1) = w.1 := by
    rw [F1LinearMap.dualMap_apply_eq f hv w.2, hv]
  have hfv : f (F1LinearMap.dualMap f w.1) ≠ 0 := by rw [hfv_eq]; exact w.2
  rw [scalarExtMap_single_of_ne_zero K f _ hfv]
  exact congrArg (Finsupp.single · _) (Subtype.ext hfv_eq)

/-- `scalarExtMap K f` is injective if and only if `f` is injective. -/
theorem scalarExtMap_injective_iff {V W : F1Vect.{u}} (f : V ⟶ W) :
    Function.Injective (scalarExtMap K f) ↔ Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, ker_scalarExtMap, Submodule.eq_bot_iff]
  refine ⟨fun hbot v₁ v₂ heq ↦ ?_, fun hinj x hx ↦ ?_⟩
  · by_cases hfv : f v₁ = 0
    · have hzero (v : V) (hv : f v = 0) : v = 0 := by
        by_contra hne
        have h0 := hbot (Finsupp.single ⟨v, hne⟩ (1 : K)) (Finsupp.single_mem_supported K 1 hv)
        have h1 : (1 : K) = 0 := by
          simpa using congrArg (fun x : scalarExtSpace K V ↦ x ⟨v, hne⟩) h0
        exact one_ne_zero h1
      rw [hzero v₁ hfv, hzero v₂ (heq ▸ hfv)]
    · exact f.inj_on_support hfv heq
  · ext b; exact (mem_scalarExtSubspace_iff K (F1LinearMap.ker f) x).mp hx b
      fun h0 ↦ b.2 (hinj (h0.trans f.map_zero.symm))

/-- `scalarExtMap K f` is surjective if and only if `f` is surjective. -/
theorem scalarExtMap_surjective_iff {V W : F1Vect.{u}} (f : V ⟶ W) :
    Function.Surjective (scalarExtMap K f) ↔ Function.Surjective f := by
  rw [← LinearMap.range_eq_top, range_scalarExtMap, Submodule.eq_top_iff']
  refine ⟨fun htop w ↦ ?_, fun hsurj y ↦ ?_⟩
  · by_cases hw : w = 0; · exact ⟨0, by simp [hw]⟩
    by_contra hnot
    have h0 := (mem_scalarExtSubspace_iff K (F1LinearMap.range f) _).mp
      (htop (Finsupp.single ⟨w, hw⟩ (1 : K))) ⟨w, hw⟩ hnot
    simp only [Finsupp.single_eq_same] at h0; exact one_ne_zero h0
  · rw [mem_scalarExtSubspace_iff]; exact fun w hw ↦ (hw (hsurj w.1)).elim
end ScalarExtension
/-- Proto-exact short exactness of composable morphisms `f : U ⟶ V`, `g : V ⟶ W` in `F1Vect`:
`f` is injective, `g` is surjective, and `range f = ker g`. -/
structure F1ShortExact {U V W : F1Vect.{u}} (f : U ⟶ V) (g : V ⟶ W) : Prop where
  /-- Injectivity of the left morphism `f`. -/
  injective_f : Function.Injective f
  /-- Surjectivity of the right morphism `g`. -/
  surjective_g : Function.Surjective g
  /-- Exactness at `V`: the image of `f` equals the kernel of `g`. -/
  range_eq_ker : F1LinearMap.range f = F1LinearMap.ker g
namespace F1ShortExact
/-- The composition `f ≫ g` of an `F1ShortExact` pair vanishes. -/
theorem comp_eq_zero {U V W : F1Vect.{u}} {f : U ⟶ V} {g : V ⟶ W} (h : F1ShortExact f g) :
    f ≫ g = 0 := by
  ext u; exact (SetLike.ext_iff.mp h.range_eq_ker (f u)).mp ⟨u, rfl⟩

/-- Canonical short exact sequence `0 ⟶ S.toF1Vect ⟶ V ⟶ S.quotient ⟶ 0` of an `F1Subspace S`. -/
theorem of_subspace {V : F1Vect.{u}} (S : F1Subspace V) : F1ShortExact S.subtype S.mkQ where
  injective_f := Subtype.val_injective
  surjective_g := F1Subspace.surjective_mkQ S
  range_eq_ker := by
    ext v; change (∃ x : S.toF1Vect, x.1 = v) ↔ S.mkQ v = 0
    rw [F1Subspace.mkQ_eq_zero_iff]; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

/-- Short complex in `F1Vect` attached to an `F1ShortExact` pair `(f, g)`. -/
@[expose] def toShortComplex {U V W : F1Vect.{u}} {f : U ⟶ V} {g : V ⟶ W} (h : F1ShortExact f g) :
    ShortComplex F1Vect.{u} := ShortComplex.mk f g h.comp_eq_zero

/-- Scalar extension `scalarExtFunctor K` sends every short exact sequence in `F1Vect` to a
categorical `ShortComplex.ShortExact` sequence in `ModuleCat K`. -/
theorem shortExact_scalarExt (K : Type v) [Field K] {U V W : F1Vect.{u}} {f : U ⟶ V} {g : V ⟶ W}
    (h : F1ShortExact f g) :
    ((scalarExtFunctor.{u, v} K).mapShortComplex.obj h.toShortComplex).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    ((LinearMap.exact_iff (f := scalarExtMap K f) (g := scalarExtMap K g)).mpr <| by
      rw [ker_scalarExtMap, range_scalarExtMap, h.range_eq_ker])
    ((scalarExtMap_injective_iff K f).mpr h.injective_f)
    ((scalarExtMap_surjective_iff K g).mpr h.surjective_g)
end F1ShortExact
end PaperLib.F1Quiver
