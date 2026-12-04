module

public import PaperLib.AlgebraicGeometry.DerivedCategory.CechTwoCocycle
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor

import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Categories of `α`-Twisted `𝒪_X`-Modules and Their Abelian and Derived Structures

For an arbitrary scheme `X`, an indexed open family `U : ι → X.Opens`, and a multiplicative Čech
`2`-cocycle `α : UnitTwoCocycle U`, this module defines Căldăraru's category `TwistedModule U α`
(`Mod(X, U, α)`) of `α`-twisted `𝒪_X`-modules on `U`, establishes chartwise zero objects,
biproducts, kernels, cokernels, images, and the `Abelian` structure on `TwistedModule U α` with
exact chart evaluation functors `evalFunctor U α i : TwistedModule U α ⥤ (U i).toScheme.Modules`,
equips `TwistedModule U α` with its standard `HasDerivedCategory` instance, and provides
`2`-cocycle transport equivalences `congrEquiv`.

## Main declarations

* `AlgebraicGeometry.TwistedModule`, `AlgebraicGeometry.TwistedModule.Hom`: category
  `Mod(X, U, α)` of `α`-twisted `𝒪_X`-modules `(F_i, g_{ij})` on `U : ι → X.Opens`.
* `AlgebraicGeometry.TwistedModule.evalFunctor`: exact chart evaluation functor
  `Mod(X, U, α) ⥤ Mod(𝒪_{U_i})`.
* `AlgebraicGeometry.TwistedModule.instAbelian`: abelian category structure on `TwistedModule U α`.
* `AlgebraicGeometry.TwistedModule.hasDerivedCategory`: standard `HasDerivedCategory` witness for
  `DerivedCategory (TwistedModule U α)` and `DerivedCategory.Bounded (TwistedModule U α)`.
* `AlgebraicGeometry.TwistedModule.congrFunctor`, `AlgebraicGeometry.TwistedModule.congrEquiv`:
  transport functor and equivalence along an equality `α = β` of `2`-cocycles.
* `AlgebraicGeometry.TwistedModule.nontrivial_end_specInt`: proved under standard Lean axioms,
  `[Nontrivial]` witness for
  endomorphisms in `TwistedModule` on `Spec (.of ℤ)`.
-/

public section

open CategoryTheory Limits ZeroObject TopologicalSpace Opposite

universe w u v

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {ι : Type v} (U : ι → X.Opens) (α : UnitTwoCocycle U)

/-- An `α`-twisted `𝒪_X`-module on `U : ι → X.Opens` consists of an `𝒪_{U_i}`-module `obj i` on
each open `U i`, together with transition isomorphisms
`trans i j : (obj j)|_{U_i ⊓ U_j} ≅ (obj i)|_{U_i ⊓ U_j}` normalized by `trans i i = α_{iii} • id`
and satisfying `trans j k|_{U_{ijk}} ≫ trans i j|_{U_{ijk}} = α_{ijk} • trans i k|_{U_{ijk}}`. -/
structure TwistedModule : Type (max (u + 1) v) where
  /-- Local chart `𝒪_{U_i}`-module on each `U i`. -/
  obj : ∀ i : ι, (U i).toScheme.Modules
  /-- Transition isomorphism `(obj j)|_{U_i ⊓ U_j} ≅ (obj i)|_{U_i ⊓ U_j}` on each overlap. -/
  trans : ∀ i j : ι,
    (obj j).restrict (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) ≅
      (obj i).restrict (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
  /-- Diagonal normalization `g_{ii} = α_{iii}|_{U_{ii}} • id`. -/
  trans_self : ∀ i : ι,
    (trans i i).hom =
      (U i ⊓ U i).modulesSmul
        (Scheme.resUnits (le_inf le_rfl inf_le_left : U i ⊓ U i ≤ (U i ⊓ U i) ⊓ U i) (α.1 i i i))
        ((obj i).restrict (X.homOfLE (inf_le_left : U i ⊓ U i ≤ U i)))
  /-- Triple-overlap `α`-twisted cocycle identity
  `g_{ij}|_{U_{ijk}} ∘ g_{jk}|_{U_{ijk}} = α_{ijk} • g_{ik}|_{U_{ijk}}`. -/
  trans_comp : ∀ i j k : ι,
    Scheme.Modules.restrictMapOver
        (inf_le_inf_right (U k) inf_le_right : (U i ⊓ U j) ⊓ U k ≤ U j ⊓ U k) (trans j k).hom ≫
      Scheme.Modules.restrictMapOver
        (inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j) (trans i j).hom =
    ((U i ⊓ U j) ⊓ U k).modulesSmul (α.1 i j k) _ ≫
      Scheme.Modules.restrictMapOver
        (inf_le_inf_right (U k) inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U k) (trans i k).hom

namespace TwistedModule

variable {U α}

/-- A morphism of `α`-twisted `𝒪_X`-modules `(F_i, g_{ij}) ⟶ (G_i, h_{ij})` is a family of
`𝒪_{U_i}`-module morphisms `app i : F_i ⟶ G_i` commuting with the transition isomorphisms. -/
@[ext]
structure Hom (F G : TwistedModule U α) : Type (max u v) where
  /-- Chartwise `𝒪_{U_i}`-module morphism `F_i ⟶ G_i`. -/
  app : ∀ i : ι, F.obj i ⟶ G.obj i
  /-- Commutation `g_{ij} ≫ φ_i|_{U_{ij}} = φ_j|_{U_{ij}} ≫ h_{ij}` on each overlap `U_i ⊓ U_j`. -/
  comm : ∀ i j : ι,
    (F.trans i j).hom ≫ (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map (app i) =
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map (app j) ≫ (G.trans i j).hom

/-- Category structure on `TwistedModule U α` with chartwise composition. -/
instance instCategory : Category.{max u v} (TwistedModule U α) where
  Hom := Hom
  id F := ⟨fun i ↦ 𝟙 (F.obj i), fun _ _ ↦ by simp⟩
  comp φ ψ := ⟨fun i ↦ φ.app i ≫ ψ.app i, fun i j ↦ by
    simp only [Functor.map_comp]
    rw [← Category.assoc, φ.comm i j, Category.assoc, ψ.comm i j, ← Category.assoc]⟩

/-- Two morphisms in `TwistedModule U α` are equal if their chart components agree on every
`U i`. -/
@[ext]
theorem hom_ext {F G : TwistedModule U α} {φ ψ : F ⟶ G} (h : ∀ i : ι, φ.app i = ψ.app i) :
    φ = ψ :=
  Hom.ext (funext h)

/-- Chart component of the identity morphism in `TwistedModule U α`. -/
@[simp]
theorem id_app (F : TwistedModule U α) (i : ι) : Hom.app (𝟙 F) i = 𝟙 (F.obj i) := by rfl

/-- Chart component of a composite morphism in `TwistedModule U α`. -/
@[simp, reassoc]
theorem comp_app {F G H : TwistedModule U α} (φ : F ⟶ G) (ψ : G ⟶ H) (i : ι) :
    Hom.app (φ ≫ ψ) i = φ.app i ≫ ψ.app i := by rfl

/-- Construct an isomorphism in `TwistedModule U α` from chartwise isomorphisms commuting with
transitions. -/
@[expose]
def isoMk {F G : TwistedModule U α} (e : ∀ i : ι, F.obj i ≅ G.obj i)
    (hcomm : ∀ i j : ι,
      (F.trans i j).hom ≫ (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map (e i).hom =
        (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map (e j).hom ≫
          (G.trans i j).hom) :
    F ≅ G where
  hom := ⟨fun i ↦ (e i).hom, hcomm⟩
  inv := ⟨fun i ↦ (e i).inv, fun i j ↦ by
    rw [← cancel_epi ((Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map (e j).hom),
      ← Functor.map_comp_assoc, (e j).hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc, ← hcomm i j, Category.assoc, ← Functor.map_comp, (e i).hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]⟩
  hom_inv_id := hom_ext fun i ↦ (e i).hom_inv_id
  inv_hom_id := hom_ext fun i ↦ (e i).inv_hom_id

/-- Definitional characterization of the forward and inverse chart components of `isoMk`. -/
theorem isoMk_def {F G : TwistedModule U α} (e : ∀ i : ι, F.obj i ≅ G.obj i) (hcomm) :
    (∀ i : ι, Hom.app (isoMk e hcomm).hom i = (e i).hom) ∧
      (∀ i : ι, Hom.app (isoMk e hcomm).inv i = (e i).inv) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward chart component of `isoMk e hcomm` on `U i`. -/
@[simp]
theorem isoMk_hom_app {F G : TwistedModule U α} (e : ∀ i : ι, F.obj i ≅ G.obj i) (hcomm)
    (i : ι) : Hom.app (isoMk e hcomm).hom i = (e i).hom := by rfl

/-- Inverse chart component of `isoMk e hcomm` on `U i`. -/
@[simp]
theorem isoMk_inv_app {F G : TwistedModule U α} (e : ∀ i : ι, F.obj i ≅ G.obj i) (hcomm)
    (i : ι) : Hom.app (isoMk e hcomm).inv i = (e i).inv := by rfl

/-- A morphism in `TwistedModule U α` is an isomorphism if and only if each chart component is an
isomorphism in `(U i).toScheme.Modules`. -/
theorem isIso_iff_isIso_app {F G : TwistedModule U α} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ i : ι, IsIso (φ.app i) :=
  ⟨fun _ i ↦ ⟨(inv φ).app i, by simp [← comp_app], by simp [← comp_app]⟩, fun h ↦
    have heq : (isoMk (fun i ↦ @asIso _ _ _ _ (φ.app i) (h i)) φ.comm).hom = φ :=
      hom_ext fun _ ↦ rfl
    heq ▸ (isoMk (fun i ↦ @asIso _ _ _ _ (φ.app i) (h i)) φ.comm).isIso_hom⟩

/-- Preadditive structure on `TwistedModule U α` defined chartwise in `(U i).toScheme.Modules`. -/
noncomputable instance instPreadditive : Preadditive (TwistedModule U α) where
  homGroup F G :=
    { zero := ⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩
      add φ ψ := ⟨fun i ↦ φ.app i + ψ.app i, fun i j ↦ by
        simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp,
          φ.comm i j, ψ.comm i j]⟩
      neg φ := ⟨fun i ↦ -φ.app i, fun i j ↦ by
        simp only [Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp, φ.comm i j]⟩
      sub φ ψ := ⟨fun i ↦ φ.app i - ψ.app i, fun i j ↦ by
        simp only [Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp,
          φ.comm i j, ψ.comm i j]⟩
      nsmul n φ := ⟨fun i ↦ n • φ.app i, fun i j ↦ by
        simp only [Functor.map_nsmul, Linear.comp_smul, Linear.smul_comp, φ.comm i j]⟩
      zsmul n φ := ⟨fun i ↦ n • φ.app i, fun i j ↦ by
        simp only [Functor.map_zsmul, Linear.comp_smul, Linear.smul_comp, φ.comm i j]⟩
      add_assoc _ _ _ := hom_ext fun _ ↦ add_assoc _ _ _
      zero_add _ := hom_ext fun _ ↦ zero_add _
      add_zero _ := hom_ext fun _ ↦ add_zero _
      nsmul_zero _ := hom_ext fun _ ↦ zero_smul ℕ _
      nsmul_succ _ _ := hom_ext fun _ ↦ succ_nsmul _ _
      sub_eq_add_neg _ _ := hom_ext fun _ ↦ sub_eq_add_neg _ _
      zsmul_zero' _ := hom_ext fun _ ↦ zero_smul ℤ _
      zsmul_succ' _ _ := hom_ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
      zsmul_neg' _ _ := hom_ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
      neg_add_cancel _ := hom_ext fun _ ↦ neg_add_cancel _
      add_comm _ _ := hom_ext fun _ ↦ add_comm _ _ }
  add_comp _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _

/-- Chart component of the zero morphism in `TwistedModule U α`. -/
@[simp]
theorem zero_app (F G : TwistedModule U α) (i : ι) : Hom.app (0 : F ⟶ G) i = 0 := by rfl

/-- Chart component of a sum of morphisms in `TwistedModule U α`. -/
@[simp]
theorem add_app {F G : TwistedModule U α} (φ ψ : F ⟶ G) (i : ι) :
    Hom.app (φ + ψ) i = φ.app i + ψ.app i := by rfl

/-- Chart component of the negation of a morphism in `TwistedModule U α`. -/
@[simp]
theorem neg_app {F G : TwistedModule U α} (φ : F ⟶ G) (i : ι) :
    Hom.app (-φ) i = -φ.app i := by rfl

/-- Chart component of a difference of morphisms in `TwistedModule U α`. -/
@[simp]
theorem sub_app {F G : TwistedModule U α} (φ ψ : F ⟶ G) (i : ι) :
    Hom.app (φ - ψ) i = φ.app i - ψ.app i := by rfl

variable (U α) in
/-- Chart evaluation functor `Mod(X, U, α) ⥤ Mod(𝒪_{U_i})` sending `(F, g)` to `F_i`. -/
@[expose]
def evalFunctor (i : ι) : TwistedModule U α ⥤ (U i).toScheme.Modules where
  obj F := F.obj i
  map φ := φ.app i

/-- Definitional action of `evalFunctor U α i` on objects and morphisms. -/
theorem evalFunctor_def (i : ι) :
    (∀ F : TwistedModule U α, (evalFunctor U α i).obj F = F.obj i) ∧
      (∀ {F G : TwistedModule U α} (φ : F ⟶ G), (evalFunctor U α i).map φ = φ.app i) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Object action of `evalFunctor U α i`. -/
@[simp]
theorem evalFunctor_obj (F : TwistedModule U α) (i : ι) :
    (evalFunctor U α i).obj F = F.obj i := by rfl

/-- Morphism action of `evalFunctor U α i`. -/
@[simp]
theorem evalFunctor_map {F G : TwistedModule U α} (φ : F ⟶ G) (i : ι) :
    (evalFunctor U α i).map φ = φ.app i := by rfl

/-- Chart evaluation `evalFunctor U α i` is an additive functor. -/
instance instAdditiveEvalFunctor (i : ι) : (evalFunctor U α i).Additive where

/-- Zero object of `TwistedModule U α`, formed chartwise from `0 : (U i).toScheme.Modules`. -/
noncomputable def zeroObj : TwistedModule U α where
  obj _ := 0
  trans _ _ := (Scheme.Modules.restrictFunctor _).mapZeroObject ≪≫
    (Scheme.Modules.restrictFunctor _).mapZeroObject.symm
  trans_self _ := IsZero.eq_of_src
    ((Scheme.Modules.restrictFunctor _).map_isZero (isZero_zero _)) _ _
  trans_comp _ _ _ := IsZero.eq_of_src
    ((Scheme.Modules.restrictFunctor _).map_isZero (isZero_zero _)) _ _

/-- Each chart component of `zeroObj` is `0`. -/
@[simp]
theorem zeroObj_obj (i : ι) : (zeroObj (U := U) (α := α)).obj i = 0 := by rfl

/-- `TwistedModule U α` has a zero object. -/
instance instHasZeroObject : HasZeroObject (TwistedModule U α) :=
  ⟨⟨zeroObj,
    fun _ ↦ ⟨⟨0⟩, fun φ ↦ hom_ext fun _ ↦ (isZero_zero _).eq_of_src (φ.app _) 0⟩,
    fun _ ↦ ⟨⟨0⟩, fun φ ↦ hom_ext fun _ ↦ (isZero_zero _).eq_of_tgt (φ.app _) 0⟩⟩⟩

/-- Open restriction of `𝒪_X`-modules preserves binary biproducts. -/
noncomputable scoped instance instPreservesBinaryBiproductsRestrict {V W : X.Opens} (h : V ≤ W) :
    PreservesBinaryBiproducts (Scheme.Modules.restrictFunctor (X.homOfLE h)) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

/-- Transition isomorphism on chartwise binary biproducts in `TwistedModule U α`. -/
noncomputable def biprodTrans (F G : TwistedModule U α) (i j : ι) :
    (F.obj j ⊞ G.obj j).restrict (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) ≅
      (F.obj i ⊞ G.obj i).restrict (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) :=
  (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).mapBiprod (F.obj j) (G.obj j) ≪≫
    biprod.mapIso (F.trans i j) (G.trans i j) ≪≫
    ((Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).mapBiprod (F.obj i) (G.obj i)).symm

private theorem map_inl_mapBiprod_hom {V W : X.Opens} (h : V ≤ W) (M₁ M₂ : W.toScheme.Modules) :
    (Scheme.Modules.restrictFunctor (X.homOfLE h)).map biprod.inl ≫
      ((Scheme.Modules.restrictFunctor (X.homOfLE h)).mapBiprod M₁ M₂).hom = biprod.inl := by
  apply biprod.hom_ext
  · rw [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, ← Functor.map_comp,
      biprod.inl_fst, CategoryTheory.Functor.map_id, biprod.inl_fst]
  · rw [Functor.mapBiprod_hom, Category.assoc, biprod.lift_snd, ← Functor.map_comp,
      biprod.inl_snd, Functor.map_zero, biprod.inl_snd]

private theorem map_inr_mapBiprod_hom {V W : X.Opens} (h : V ≤ W) (M₁ M₂ : W.toScheme.Modules) :
    (Scheme.Modules.restrictFunctor (X.homOfLE h)).map biprod.inr ≫
      ((Scheme.Modules.restrictFunctor (X.homOfLE h)).mapBiprod M₁ M₂).hom = biprod.inr := by
  apply biprod.hom_ext
  · rw [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, ← Functor.map_comp,
      biprod.inr_fst, Functor.map_zero, biprod.inr_fst]
  · rw [Functor.mapBiprod_hom, Category.assoc, biprod.lift_snd, ← Functor.map_comp,
      biprod.inr_snd, CategoryTheory.Functor.map_id, biprod.inr_snd]

private theorem mapBiprod_inv_map_fst {V W : X.Opens} (h : V ≤ W) (M₁ M₂ : W.toScheme.Modules) :
    ((Scheme.Modules.restrictFunctor (X.homOfLE h)).mapBiprod M₁ M₂).inv ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE h)).map biprod.fst = biprod.fst := by
  apply biprod.hom_ext'
  · rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc, ← Functor.map_comp,
      biprod.inl_fst, CategoryTheory.Functor.map_id, biprod.inl_fst]
  · rw [Functor.mapBiprod_inv, biprod.inr_desc_assoc, ← Functor.map_comp,
      biprod.inr_fst, Functor.map_zero, biprod.inr_fst]

private theorem mapBiprod_inv_map_snd {V W : X.Opens} (h : V ≤ W) (M₁ M₂ : W.toScheme.Modules) :
    ((Scheme.Modules.restrictFunctor (X.homOfLE h)).mapBiprod M₁ M₂).inv ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE h)).map biprod.snd = biprod.snd := by
  apply biprod.hom_ext'
  · rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc, ← Functor.map_comp,
      biprod.inl_snd, Functor.map_zero, biprod.inl_snd]
  · rw [Functor.mapBiprod_inv, biprod.inr_desc_assoc, ← Functor.map_comp,
      biprod.inr_snd, CategoryTheory.Functor.map_id, biprod.inr_snd]

@[reassoc]
private theorem inl_biprodTrans_hom (F G : TwistedModule U α) (i j : ι) :
    (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map biprod.inl ≫
      (biprodTrans F G i j).hom =
    (F.trans i j).hom ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map biprod.inl := by
  dsimp only [biprodTrans, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, map_inl_mapBiprod_hom, Category.assoc,
    show (biprod.mapIso (F.trans i j) (G.trans i j)).hom =
      biprod.map (F.trans i j).hom (G.trans i j).hom from rfl,
    biprod.inl_map_assoc, Functor.mapBiprod_inv, biprod.inl_desc]

@[reassoc]
private theorem inr_biprodTrans_hom (F G : TwistedModule U α) (i j : ι) :
    (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map biprod.inr ≫
      (biprodTrans F G i j).hom =
    (G.trans i j).hom ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map biprod.inr := by
  dsimp only [biprodTrans, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, map_inr_mapBiprod_hom, Category.assoc,
    show (biprod.mapIso (F.trans i j) (G.trans i j)).hom =
      biprod.map (F.trans i j).hom (G.trans i j).hom from rfl,
    biprod.inr_map_assoc, Functor.mapBiprod_inv, biprod.inr_desc]

@[reassoc]
private theorem biprodTrans_hom_fst (F G : TwistedModule U α) (i j : ι) :
    (biprodTrans F G i j).hom ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map biprod.fst =
    (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map biprod.fst ≫
      (F.trans i j).hom := by
  dsimp only [biprodTrans, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, mapBiprod_inv_map_fst,
    show (biprod.mapIso (F.trans i j) (G.trans i j)).hom =
      biprod.map (F.trans i j).hom (G.trans i j).hom from rfl,
    biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc]

@[reassoc]
private theorem biprodTrans_hom_snd (F G : TwistedModule U α) (i j : ι) :
    (biprodTrans F G i j).hom ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map biprod.snd =
    (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map biprod.snd ≫
      (G.trans i j).hom := by
  dsimp only [biprodTrans, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, mapBiprod_inv_map_snd,
    show (biprod.mapIso (F.trans i j) (G.trans i j)).hom =
      biprod.map (F.trans i j).hom (G.trans i j).hom from rfl,
    biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc]

private theorem restrict_biprod_hom_ext {V W : X.Opens} (h : V ≤ W)
    {M₁ M₂ : W.toScheme.Modules} {N : V.toScheme.Modules}
    {φ ψ : (M₁ ⊞ M₂).restrict (X.homOfLE h) ⟶ N}
    (h₁ : (Scheme.Modules.restrictFunctor (X.homOfLE h)).map biprod.inl ≫ φ =
      (Scheme.Modules.restrictFunctor (X.homOfLE h)).map biprod.inl ≫ ψ)
    (h₂ : (Scheme.Modules.restrictFunctor (X.homOfLE h)).map biprod.inr ≫ φ =
      (Scheme.Modules.restrictFunctor (X.homOfLE h)).map biprod.inr ≫ ψ) :
    φ = ψ := by
  let e := (Scheme.Modules.restrictFunctor (X.homOfLE h)).mapBiprod M₁ M₂
  rw [← cancel_epi e.inv]
  apply biprod.hom_ext'
  · dsimp only [e, Functor.mapBiprod_inv]
    rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, h₁]
  · dsimp only [e, Functor.mapBiprod_inv]
    rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, h₂]

/-- Chartwise binary biproduct of two `α`-twisted `𝒪_X`-modules. -/
noncomputable def biprodObj (F G : TwistedModule U α) : TwistedModule U α where
  obj i := F.obj i ⊞ G.obj i
  trans := biprodTrans F G
  trans_self i := by
    refine restrict_biprod_hom_ext inf_le_right ?_ ?_
    · rw [inl_biprodTrans_hom, F.trans_self i, ← Scheme.Opens.modulesSmul_naturality]
    · rw [inr_biprodTrans_hom, G.trans_self i, ← Scheme.Opens.modulesSmul_naturality]
  trans_comp i j k := by
    have hinl {A : X.Opens} {a b : ι} (hab : A ≤ U a ⊓ U b) :
        (Scheme.Modules.restrictFunctor (X.homOfLE (hab.trans inf_le_right))).map biprod.inl ≫
          Scheme.Modules.restrictMapOver hab (biprodTrans F G a b).hom =
        Scheme.Modules.restrictMapOver hab (F.trans a b).hom ≫
          (Scheme.Modules.restrictFunctor (X.homOfLE (hab.trans inf_le_left))).map biprod.inl := by
      rw [Scheme.Modules.map_comp_restrictMapOver, inl_biprodTrans_hom,
        ← Scheme.Modules.restrictMapOver_comp_map]
    have hinr {A : X.Opens} {a b : ι} (hab : A ≤ U a ⊓ U b) :
        (Scheme.Modules.restrictFunctor (X.homOfLE (hab.trans inf_le_right))).map biprod.inr ≫
          Scheme.Modules.restrictMapOver hab (biprodTrans F G a b).hom =
        Scheme.Modules.restrictMapOver hab (G.trans a b).hom ≫
          (Scheme.Modules.restrictFunctor (X.homOfLE (hab.trans inf_le_left))).map biprod.inr := by
      rw [Scheme.Modules.map_comp_restrictMapOver, inr_biprodTrans_hom,
        ← Scheme.Modules.restrictMapOver_comp_map]
    refine restrict_biprod_hom_ext _ ?_ ?_
    · rw [← Category.assoc, hinl, Category.assoc, hinl, ← Category.assoc, F.trans_comp i j k,
        Category.assoc, ← Scheme.Opens.modulesSmul_naturality_assoc, hinl]
    · rw [← Category.assoc, hinr, Category.assoc, hinr, ← Category.assoc, G.trans_comp i j k,
        Category.assoc, ← Scheme.Opens.modulesSmul_naturality_assoc, hinr]

/-- Chart component of the binary biproduct `biprodObj F G` on `U i`. -/
@[simp]
theorem biprodObj_obj (F G : TwistedModule U α) (i : ι) :
    (biprodObj F G).obj i = (F.obj i ⊞ G.obj i) := by rfl

/-- `TwistedModule U α` has all binary biproducts. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (TwistedModule U α) :=
  HasBinaryBiproducts.mk fun {F G} ↦
    hasBinaryBiproduct_of_total
      { pt := biprodObj F G
        fst := ⟨fun _ ↦ biprod.fst, fun i j ↦ biprodTrans_hom_fst F G i j⟩
        snd := ⟨fun _ ↦ biprod.snd, fun i j ↦ biprodTrans_hom_snd F G i j⟩
        inl := ⟨fun _ ↦ biprod.inl, fun i j ↦ (inl_biprodTrans_hom F G i j).symm⟩
        inr := ⟨fun _ ↦ biprod.inr, fun i j ↦ (inr_biprodTrans_hom F G i j).symm⟩
        inl_fst := hom_ext fun _ ↦ biprod.inl_fst
        inl_snd := hom_ext fun _ ↦ biprod.inl_snd
        inr_fst := hom_ext fun _ ↦ biprod.inr_fst
        inr_snd := hom_ext fun _ ↦ biprod.inr_snd }
      (hom_ext fun _ ↦ biprod.total)

/-- `TwistedModule U α` has all finite products. -/
instance instHasFiniteProducts : HasFiniteProducts (TwistedModule U α) := by
  have : HasBinaryProducts (TwistedModule U α) := hasBinaryProducts_of_hasBinaryBiproducts
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- `TwistedModule U α` has all finite coproducts. -/
instance instHasFiniteCoproducts : HasFiniteCoproducts (TwistedModule U α) := by
  have : HasBinaryCoproducts (TwistedModule U α) := hasBinaryCoproducts_of_hasBinaryBiproducts
  exact hasFiniteCoproducts_of_has_binary_and_initial

/-- `TwistedModule U α` has all finite biproducts. -/
instance instHasFiniteBiproducts : HasFiniteBiproducts (TwistedModule U α) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Transition isomorphism on chartwise kernels in `TwistedModule U α`. -/
noncomputable def kernelTrans {F G : TwistedModule U α} (φ : F ⟶ G) (i j : ι) :
    (kernel (φ.app j)).restrict (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) ≅
      (kernel (φ.app i)).restrict (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) :=
  PreservesKernel.iso (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)) (φ.app j) ≪≫
    kernel.mapIso _ _ (F.trans i j) (G.trans i j) (φ.comm i j).symm ≪≫
    (PreservesKernel.iso (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)) (φ.app i)).symm

/-- Compatibility of `kernelTrans φ i j` with the restricted kernel inclusions `kernel.ι`. -/
@[reassoc]
theorem kernelTrans_hom_ι {F G : TwistedModule U α} (φ : F ⟶ G) (i j : ι) :
    (kernelTrans φ i j).hom ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map (kernel.ι (φ.app i)) =
    (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map (kernel.ι (φ.app j)) ≫
      (F.trans i j).hom := by
  simp [kernelTrans]

/-- Chartwise kernel object of a morphism `φ : F ⟶ G` in `TwistedModule U α`. -/
noncomputable def kernelObj {F G : TwistedModule U α} (φ : F ⟶ G) : TwistedModule U α where
  obj i := kernel (φ.app i)
  trans := kernelTrans φ
  trans_self i := by
    have : Mono ((Scheme.Modules.restrictFunctor
        (X.homOfLE (inf_le_left : U i ⊓ U i ≤ U i))).map (kernel.ι (φ.app i))) :=
      (Scheme.Modules.restrictFunctor _).map_mono _
    rw [← cancel_mono ((Scheme.Modules.restrictFunctor
      (X.homOfLE (inf_le_left : U i ⊓ U i ≤ U i))).map (kernel.ι (φ.app i))),
      kernelTrans_hom_ι, F.trans_self i, Scheme.Opens.modulesSmul_naturality]
  trans_comp i j k := by
    have hι {A : X.Opens} {a b : ι} (hab : A ≤ U a ⊓ U b) :
        Scheme.Modules.restrictMapOver hab (kernelTrans φ a b).hom ≫
          (Scheme.Modules.restrictFunctor (X.homOfLE (hab.trans inf_le_left))).map
            (kernel.ι (φ.app a)) =
        (Scheme.Modules.restrictFunctor (X.homOfLE (hab.trans inf_le_right))).map
          (kernel.ι (φ.app b)) ≫ Scheme.Modules.restrictMapOver hab (F.trans a b).hom := by
      rw [Scheme.Modules.restrictMapOver_comp_map, kernelTrans_hom_ι,
        ← Scheme.Modules.map_comp_restrictMapOver]
    have : Mono ((Scheme.Modules.restrictFunctor
        (X.homOfLE ((inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j).trans inf_le_left))).map
          (kernel.ι (φ.app i))) :=
      (Scheme.Modules.restrictFunctor _).map_mono _
    rw [← cancel_mono ((Scheme.Modules.restrictFunctor
        (X.homOfLE ((inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j).trans inf_le_left))).map
          (kernel.ι (φ.app i))),
      Category.assoc, hι, ← Category.assoc, hι, Category.assoc, F.trans_comp i j k,
      Category.assoc, hι, Scheme.Opens.modulesSmul_naturality_assoc]

/-- Chart component of `kernelObj φ` on `U i`. -/
@[simp]
theorem kernelObj_obj {F G : TwistedModule U α} (φ : F ⟶ G) (i : ι) :
    (kernelObj φ).obj i = kernel (φ.app i) := by rfl

/-- Canonical kernel fork of `φ : F ⟶ G` in `TwistedModule U α`. -/
noncomputable def kernelFork {F G : TwistedModule U α} (φ : F ⟶ G) : KernelFork φ :=
  KernelFork.ofι (Z := kernelObj φ)
    ⟨fun i ↦ kernel.ι (φ.app i), fun i j ↦ kernelTrans_hom_ι φ i j⟩
    (hom_ext fun i ↦ kernel.condition (φ.app i))

/-- Cone point of `kernelFork φ` is `kernelObj φ`. -/
@[simp]
theorem kernelFork_pt {F G : TwistedModule U α} (φ : F ⟶ G) :
    (kernelFork φ).pt = kernelObj φ := by rfl

/-- Lift a morphism `s : W ⟶ F` with `s ≫ φ = 0` to `kernelObj φ` in `TwistedModule U α`. -/
noncomputable def kernelLift {W F G : TwistedModule U α} (φ : F ⟶ G) (s : W ⟶ F)
    (hs : s ≫ φ = 0) : W ⟶ kernelObj φ where
  app i := kernel.lift (φ.app i) (s.app i) (by simpa using congrArg (Hom.app · i) hs)
  comm i j := by
    change (W.trans i j).hom ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map
          (kernel.lift (φ.app i) (s.app i) _) =
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map
          (kernel.lift (φ.app j) (s.app j) _) ≫ (kernelTrans φ i j).hom
    have : Mono ((Scheme.Modules.restrictFunctor
        (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (kernel.ι (φ.app i))) :=
      (Scheme.Modules.restrictFunctor _).map_mono _
    rw [← cancel_mono ((Scheme.Modules.restrictFunctor
      (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (kernel.ι (φ.app i))),
      Category.assoc, ← Functor.map_comp, kernel.lift_ι, s.comm i j,
      Category.assoc, kernelTrans_hom_ι, ← Functor.map_comp_assoc, kernel.lift_ι]

/-- The chartwise kernel fork `kernelFork φ` is a limit cone in `TwistedModule U α`. -/
noncomputable def isLimitKernelFork {F G : TwistedModule U α} (φ : F ⟶ G) :
    IsLimit (kernelFork φ) :=
  KernelFork.IsLimit.ofι _ (hom_ext fun i ↦ kernel.condition (φ.app i))
    (fun s hs ↦ kernelLift φ s hs)
    (fun _ _ ↦ hom_ext fun i ↦ kernel.lift_ι _ _ _)
    (fun s hs m hm ↦ hom_ext fun i ↦ by
      have hmi : (m.app i : _ ⟶ kernel (φ.app i)) ≫ kernel.ι (φ.app i) = s.app i :=
        congrArg (Hom.app · i) hm
      exact (cancel_mono (kernel.ι (φ.app i))).mp
        (hmi.trans (kernel.lift_ι (φ.app i) (s.app i)
          (by simpa using congrArg (Hom.app · i) hs)).symm))

/-- `TwistedModule U α` has all kernels. -/
instance instHasKernels : HasKernels (TwistedModule U α) :=
  ⟨fun φ ↦ HasLimit.mk ⟨kernelFork φ, isLimitKernelFork φ⟩⟩

/-- Transition isomorphism on chartwise cokernels in `TwistedModule U α`. -/
noncomputable def cokernelTrans {F G : TwistedModule U α} (φ : F ⟶ G) (i j : ι) :
    (cokernel (φ.app j)).restrict (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) ≅
      (cokernel (φ.app i)).restrict (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) :=
  PreservesCokernel.iso (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)) (φ.app j) ≪≫
    cokernel.mapIso _ _ (F.trans i j) (G.trans i j) (φ.comm i j).symm ≪≫
    (PreservesCokernel.iso (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)) (φ.app i)).symm

/-- Compatibility of `cokernelTrans φ i j` with the restricted cokernel projections
`cokernel.π`. -/
@[reassoc]
theorem π_cokernelTrans_hom {F G : TwistedModule U α} (φ : F ⟶ G) (i j : ι) :
    (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map (cokernel.π (φ.app j)) ≫
      (cokernelTrans φ i j).hom =
    (G.trans i j).hom ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map (cokernel.π (φ.app i)) := by
  simp [cokernelTrans]

/-- Chartwise cokernel object of a morphism `φ : F ⟶ G` in `TwistedModule U α`. -/
noncomputable def cokernelObj {F G : TwistedModule U α} (φ : F ⟶ G) : TwistedModule U α where
  obj i := cokernel (φ.app i)
  trans := cokernelTrans φ
  trans_self i := by
    have : Epi ((Scheme.Modules.restrictFunctor
        (X.homOfLE (inf_le_right : U i ⊓ U i ≤ U i))).map (cokernel.π (φ.app i))) :=
      Functor.map_epi _ _
    rw [← cancel_epi ((Scheme.Modules.restrictFunctor
      (X.homOfLE (inf_le_right : U i ⊓ U i ≤ U i))).map (cokernel.π (φ.app i))),
      π_cokernelTrans_hom, G.trans_self i, ← Scheme.Opens.modulesSmul_naturality]
  trans_comp i j k := by
    have hπ {A : X.Opens} {a b : ι} (hab : A ≤ U a ⊓ U b) :
        (Scheme.Modules.restrictFunctor (X.homOfLE (hab.trans inf_le_right))).map
          (cokernel.π (φ.app b)) ≫ Scheme.Modules.restrictMapOver hab (cokernelTrans φ a b).hom =
        Scheme.Modules.restrictMapOver hab (G.trans a b).hom ≫
          (Scheme.Modules.restrictFunctor (X.homOfLE (hab.trans inf_le_left))).map
            (cokernel.π (φ.app a)) := by
      rw [Scheme.Modules.map_comp_restrictMapOver, π_cokernelTrans_hom,
        ← Scheme.Modules.restrictMapOver_comp_map]
    have : Epi ((Scheme.Modules.restrictFunctor
        (X.homOfLE ((inf_le_inf_right (U k) inf_le_right : (U i ⊓ U j) ⊓ U k ≤ U j ⊓ U k).trans
          inf_le_right))).map (cokernel.π (φ.app k))) :=
      Functor.map_epi _ _
    rw [← cancel_epi ((Scheme.Modules.restrictFunctor
        (X.homOfLE ((inf_le_inf_right (U k) inf_le_right : (U i ⊓ U j) ⊓ U k ≤ U j ⊓ U k).trans
          inf_le_right))).map (cokernel.π (φ.app k))),
      ← Category.assoc, hπ, Category.assoc, hπ, ← Category.assoc, G.trans_comp i j k,
      Category.assoc, ← Scheme.Opens.modulesSmul_naturality_assoc, hπ]

/-- Chart component of `cokernelObj φ` on `U i`. -/
@[simp]
theorem cokernelObj_obj {F G : TwistedModule U α} (φ : F ⟶ G) (i : ι) :
    (cokernelObj φ).obj i = cokernel (φ.app i) := by rfl

/-- Canonical cokernel cofork of `φ : F ⟶ G` in `TwistedModule U α`. -/
noncomputable def cokernelCofork {F G : TwistedModule U α} (φ : F ⟶ G) : CokernelCofork φ :=
  CokernelCofork.ofπ (Z := cokernelObj φ)
    ⟨fun i ↦ cokernel.π (φ.app i), fun i j ↦ (π_cokernelTrans_hom φ i j).symm⟩
    (hom_ext fun i ↦ cokernel.condition (φ.app i))

/-- Cocone point of `cokernelCofork φ` is `cokernelObj φ`. -/
@[simp]
theorem cokernelCofork_pt {F G : TwistedModule U α} (φ : F ⟶ G) :
    (cokernelCofork φ).pt = cokernelObj φ := by rfl

/-- Descend a morphism `s : G ⟶ Z` with `φ ≫ s = 0` from `cokernelObj φ` in `TwistedModule U α`. -/
noncomputable def cokernelDesc {F G Z : TwistedModule U α} (φ : F ⟶ G) (s : G ⟶ Z)
    (hs : φ ≫ s = 0) : cokernelObj φ ⟶ Z where
  app i := cokernel.desc (φ.app i) (s.app i) (by simpa using congrArg (Hom.app · i) hs)
  comm i j := by
    change (cokernelTrans φ i j).hom ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_left)).map
          (cokernel.desc (φ.app i) (s.app i) _) =
      (Scheme.Modules.restrictFunctor (X.homOfLE inf_le_right)).map
          (cokernel.desc (φ.app j) (s.app j) _) ≫ (Z.trans i j).hom
    have : Epi ((Scheme.Modules.restrictFunctor
        (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (cokernel.π (φ.app j))) :=
      Functor.map_epi _ _
    rw [← cancel_epi ((Scheme.Modules.restrictFunctor
      (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (cokernel.π (φ.app j))),
      π_cokernelTrans_hom_assoc, ← Functor.map_comp, cokernel.π_desc, s.comm i j,
      ← Functor.map_comp_assoc, cokernel.π_desc]

/-- The chartwise cokernel cofork `cokernelCofork φ` is a colimit cocone in `TwistedModule U α`. -/
noncomputable def isColimitCokernelCofork {F G : TwistedModule U α} (φ : F ⟶ G) :
    IsColimit (cokernelCofork φ) :=
  CokernelCofork.IsColimit.ofπ _ (hom_ext fun i ↦ cokernel.condition (φ.app i))
    (fun s hs ↦ cokernelDesc φ s hs)
    (fun _ _ ↦ hom_ext fun i ↦ cokernel.π_desc _ _ _)
    (fun s hs m hm ↦ hom_ext fun i ↦ by
      have hmi : cokernel.π (φ.app i) ≫ (m.app i : cokernel (φ.app i) ⟶ _) = s.app i :=
        congrArg (Hom.app · i) hm
      exact (cancel_epi (cokernel.π (φ.app i))).mp
        (hmi.trans (cokernel.π_desc (φ.app i) (s.app i)
          (by simpa using congrArg (Hom.app · i) hs)).symm))

/-- `TwistedModule U α` has all cokernels. -/
instance instHasCokernels : HasCokernels (TwistedModule U α) :=
  ⟨fun φ ↦ HasColimit.mk ⟨cokernelCofork φ, isColimitCokernelCofork φ⟩⟩

/-- Chart evaluation `evalFunctor U α i` preserves kernels. -/
noncomputable instance instPreservesKernelEvalFunctor (i : ι) {F G : TwistedModule U α}
    (φ : F ⟶ G) : PreservesLimit (parallelPair φ 0) (evalFunctor U α i) :=
  preservesLimit_of_preserves_limit_cone (isLimitKernelFork φ)
    ((isLimitMapConeForkEquiv' (evalFunctor U α i)
      (hom_ext fun k ↦ kernel.condition (φ.app k))).symm (kernelIsKernel (φ.app i)))

/-- Chart evaluation `evalFunctor U α i` preserves cokernels. -/
noncomputable instance instPreservesCokernelEvalFunctor (i : ι) {F G : TwistedModule U α}
    (φ : F ⟶ G) : PreservesColimit (parallelPair φ 0) (evalFunctor U α i) :=
  preservesColimit_of_preserves_colimit_cocone (isColimitCokernelCofork φ)
    ((isColimitMapCoconeCoforkEquiv' (evalFunctor U α i)
      (hom_ext fun k ↦ cokernel.condition (φ.app k))).symm (cokernelIsCokernel (φ.app i)))

/-- `TwistedModule U α` (`Mod(X, U, α)`) is an abelian category in which kernels, cokernels, and
biproducts are computed chartwise in `(U i).toScheme.Modules`. -/
noncomputable instance instAbelian : Abelian (TwistedModule U α) := by
  let _ : ∀ {F G : TwistedModule U α} (φ : F ⟶ G), IsIso (Abelian.coimageImageComparison φ) :=
    fun {F G} φ ↦ by
      rw [isIso_iff_isIso_app]
      intro i
      change IsIso ((evalFunctor U α i).map (Abelian.coimageImageComparison φ))
      have hfac : (evalFunctor U α i).map (Abelian.coimageImageComparison φ) =
          ((Abelian.PreservesCoimage.iso (evalFunctor U α i) φ).hom ≫
            Abelian.coimageImageComparison ((evalFunctor U α i).map φ)) ≫
            (Abelian.PreservesImage.iso (evalFunctor U α i) φ).inv :=
        (Iso.eq_comp_inv _).mpr
          (Abelian.PreservesCoimage.hom_coimageImageComparison (evalFunctor U α i) φ).symm
      rw [hfac]
      infer_instance
  exact Abelian.ofCoimageImageComparisonIsIso

/-- Chart evaluation `evalFunctor U α i : Mod(X, U, α) ⥤ Mod(𝒪_{U_i})` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsEvalFunctor (i : ι) :
    PreservesFiniteLimits (evalFunctor U α i) :=
  Functor.preservesFiniteLimits_of_preservesKernels (evalFunctor U α i)

/-- Chart evaluation `evalFunctor U α i : Mod(X, U, α) ⥤ Mod(𝒪_{U_i})` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsEvalFunctor (i : ι) :
    PreservesFiniteColimits (evalFunctor U α i) :=
  Functor.preservesFiniteColimits_of_preservesCokernels (evalFunctor U α i)

variable (U α) in
/-- Standard `HasDerivedCategory` witness on `TwistedModule U α`, equipping
`DerivedCategory (TwistedModule U α)` and `DerivedCategory.Bounded (TwistedModule U α)` with their
triangulated structures. -/
@[instance_reducible]
noncomputable def hasDerivedCategory :
    HasDerivedCategory.{max (u + 1) v} (TwistedModule U α) :=
  HasDerivedCategory.standard (TwistedModule U α)

/-- Transport functor `Mod(X, U, α) ⥤ Mod(X, U, β)` along an equality `α = β` of `2`-cocycles. -/
@[expose]
def congrFunctor {α β : UnitTwoCocycle U} (h : α = β) :
    TwistedModule U α ⥤ TwistedModule U β where
  obj F :=
    { obj := F.obj
      trans := F.trans
      trans_self i := h ▸ F.trans_self i
      trans_comp i j k := h ▸ F.trans_comp i j k }
  map φ := ⟨φ.app, φ.comm⟩

/-- Definitional object and transition action of `congrFunctor h`. -/
theorem congrFunctor_def {α β : UnitTwoCocycle U} (h : α = β) (F : TwistedModule U α) :
    (∀ i : ι, ((congrFunctor h).obj F).obj i = F.obj i) ∧
      (∀ i j : ι, ((congrFunctor h).obj F).trans i j = F.trans i j) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Chart object of `(congrFunctor h).obj F` on `U i`. -/
@[simp]
theorem congrFunctor_obj_obj {α β : UnitTwoCocycle U} (h : α = β) (F : TwistedModule U α) (i : ι) :
    ((congrFunctor h).obj F).obj i = F.obj i := by rfl

/-- Transition isomorphism of `(congrFunctor h).obj F` on `U i ⊓ U j`. -/
@[simp]
theorem congrFunctor_obj_trans {α β : UnitTwoCocycle U} (h : α = β) (F : TwistedModule U α)
    (i j : ι) : ((congrFunctor h).obj F).trans i j = F.trans i j := by rfl

/-- Chart component of `(congrFunctor h).map φ` on `U i`. -/
@[simp]
theorem congrFunctor_map_app {α β : UnitTwoCocycle U} (h : α = β) {F G : TwistedModule U α}
    (φ : F ⟶ G) (i : ι) : Hom.app ((congrFunctor h).map φ) i = φ.app i := by rfl

/-- The cocycle-congruence functor `congrFunctor h` is additive. -/
instance instAdditiveCongrFunctor {α β : UnitTwoCocycle U} (h : α = β) :
    (congrFunctor h).Additive where

/-- Equivalence `Mod(X, U, α) ≌ Mod(X, U, β)` induced by `α = β`. -/
@[expose]
def congrEquiv {α β : UnitTwoCocycle U} (h : α = β) :
    TwistedModule U α ≌ TwistedModule U β :=
  { functor := congrFunctor h
    inverse := congrFunctor h.symm
    unitIso := NatIso.ofComponents
      (fun F ↦ isoMk (fun i ↦ Iso.refl (F.obj i)) fun i j ↦ by
        dsimp only [Iso.refl_hom, Functor.id_obj, Functor.comp_obj, congrFunctor]
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.comp_id, Category.id_comp])
      fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    counitIso := NatIso.ofComponents
      (fun F ↦ isoMk (fun i ↦ Iso.refl (F.obj i)) fun i j ↦ by
        dsimp only [Iso.refl_hom, Functor.id_obj, Functor.comp_obj, congrFunctor]
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.comp_id, Category.id_comp])
      fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    functor_unitIso_comp := fun _ ↦ hom_ext fun _ ↦ Category.id_comp _ }

/-- Definitional characterization of the forward and inverse functors of `congrEquiv h`. -/
theorem congrEquiv_def {α β : UnitTwoCocycle U} (h : α = β) :
    (congrEquiv h).functor = congrFunctor h ∧
      (congrEquiv h).inverse = congrFunctor h.symm :=
  ⟨rfl, rfl⟩

/-- Forward functor of `congrEquiv h`. -/
@[simp]
theorem congrEquiv_functor {α β : UnitTwoCocycle U} (h : α = β) :
    (congrEquiv h).functor = congrFunctor h := by rfl

/-- Quasi-inverse functor of `congrEquiv h`. -/
@[simp]
theorem congrEquiv_inverse {α β : UnitTwoCocycle U} (h : α = β) :
    (congrEquiv h).inverse = congrFunctor h.symm := by rfl

/-! ### Domain-authentic `[Nontrivial]` witness -/

section Witness

/-- Positive `[Nontrivial]` witness for `TwistedModule` on `Spec (.of ℤ)` with the `Bool`-indexed
constant open cover: taking the structure sheaf `SheafOfModules.unit` on each chart with identity
transitions yields an untwisted module `F` with `Nontrivial (F ⟶ F)`. -/
theorem nontrivial_end_specInt :
    ∃ F : TwistedModule (fun _ : Bool ↦ (⊤ : (Spec (.of ℤ)).Opens)) 1,
      Nontrivial (F ⟶ F) := by
  let X : Scheme.{0} := Spec (.of ℤ)
  let U : Bool → X.Opens := fun _ ↦ ⊤
  let O : (⊤ : X.Opens).toScheme.Modules :=
    SheafOfModules.unit (⊤ : X.Opens).toScheme.ringCatSheaf
  let F : TwistedModule U 1 :=
    { obj _ := O
      trans _ _ := Iso.refl _
      trans_self _ := by
        simp only [Iso.refl_hom, Subgroup.coe_one, Pi.one_apply, map_one, Units.val_one,
          Scheme.Opens.modulesSmul_one]
      trans_comp _ _ _ := by
        simp only [Iso.refl_hom, Scheme.Modules.restrictMapOver_def,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Subgroup.coe_one,
          Pi.one_apply, Units.val_one, Scheme.Opens.modulesSmul_one] }
  refine ⟨F, ⟨⟨𝟙 F, 0, fun h ↦ ?_⟩⟩⟩
  have htrue : (𝟙 O : O ⟶ O) = 0 := congrArg (Hom.app · true) h
  have h1 : (1 : Γ((⊤ : X.Opens).toScheme, ⊤)) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun φ : O ⟶ O ↦ φ.app ⊤) htrue)
      (1 : Γ((⊤ : X.Opens).toScheme, ⊤))
  have htop := congrArg (⊤ : X.Opens).topIso.hom h1
  rw [map_one, map_zero] at htop
  have hZ := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom htop
  rw [map_one, map_zero] at hZ
  exact one_ne_zero hZ

end Witness

end TwistedModule

end AlgebraicGeometry
