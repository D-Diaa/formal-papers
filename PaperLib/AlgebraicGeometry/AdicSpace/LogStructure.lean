module

public import PaperLib.AlgebraicGeometry.LogGeometry.KatoFan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Sheaves.Sheaf
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Adic
public import TauCeti.RingTheory.Huber.Padic.Field

import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness

/-!
# Logarithmic Structures, Strict Morphisms, and Log Blow-Ups on Adic Spaces

This module develops Kato logarithmic structures on adic spaces (`TauCeti.AdicSpace`), the category
of logarithmic adic spaces (`TauCeti.LogAdicSpace`), strict morphisms, logarithmic ideals,
invertibility, and the categorical universal property of logarithmic blow-ups.

## Main declarations

* `TauCeti.AdicSpace.structureMonoidPresheaf`, `TauCeti.AdicSpace.structureMonoidSheaf`,
  `TauCeti.AdicSpace.structureMonoidMap`: multiplicative structure sheaf `𝒪_X` of an adic space.
* `TauCeti.AdicSpace.LogStructure`, `TauCeti.AdicSpace.LogStructure.trivial`,
  `TauCeti.AdicSpace.LogStructure.full`, `TauCeti.AdicSpace.LogStructure.directImage`,
  `TauCeti.AdicSpace.LogStructure.compactifying`, `TauCeti.AdicSpace.LogStructure.trivialLocus`,
  `TauCeti.AdicSpace.LogStructure.isOpen_trivialLocus`,
  `TauCeti.AdicSpace.LogStructure.range_subset_trivialLocus_compactifying`: logarithmic structures,
  canonical constructions, and the open trivial locus.
* `TauCeti.LogAdicSpace`, `TauCeti.LogAdicSpace.Hom`, `TauCeti.LogAdicSpace.forget`,
  `TauCeti.LogAdicSpace.toTrivial`, `TauCeti.LogAdicSpace.Hom.IsStrict`,
  `TauCeti.LogAdicSpace.Hom.isStrict_id`, `TauCeti.LogAdicSpace.Hom.IsStrict.comp`,
  `TauCeti.LogAdicSpace.Hom.IsStrict.of_isIso`: category of logarithmic adic spaces and strict
  morphisms.
* `TauCeti.LogAdicSpace.LogIdeal`, `TauCeti.LogAdicSpace.LogIdeal.unit`,
  `TauCeti.LogAdicSpace.LogIdeal.empty`, `TauCeti.LogAdicSpace.LogIdeal.pullback`,
  `TauCeti.LogAdicSpace.LogIdeal.IsInvertible`,
  `TauCeti.LogAdicSpace.LogIdeal.IsInvertible.pullback`,
  `TauCeti.LogAdicSpace.LogIdeal.isInvertible_unit`,
  `TauCeti.LogAdicSpace.LogIdeal.isInvertible_of_trivial_of_nonempty`: logarithmic ideals,
  functorial pullbacks, and invertibility.
* `TauCeti.LogAdicSpace.IsLogBlowup`, `TauCeti.LogAdicSpace.IsLogBlowup.unique_iso`,
  `TauCeti.LogAdicSpace.IsLogBlowup.mono`,
  `TauCeti.LogAdicSpace.IsLogBlowup.isIso_of_isInvertible`,
  `TauCeti.LogAdicSpace.IsLogBlowup.pullback`: categorical universal property of log blow-ups.
* `TauCeti.LogAdicSpace.padicPointAdicSpace`, `TauCeti.LogAdicSpace.padicPoint`,
  `TauCeti.LogAdicSpace.padicPointFull`: concrete `2`-adic witnesses.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace TauCeti

universe u

private theorem natTrans_congr_app_apply {Y : TopCat.{u}} {F G : TopCat.Presheaf CommMonCat.{u} Y}
    {φ ψ : F ⟶ G} (h : φ = ψ) (U : (Opens Y)ᵒᵖ) (s : F.obj U) : φ.app U s = ψ.app U s :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h U) s

/-! ### 1. Multiplicative Structure Sheaf and Logarithmic Structures on `AdicSpace` -/

namespace AdicSpace

/-- The multiplicative structure presheaf `(𝒪_X, *, 1)` of commutative monoids on `X`. -/
noncomputable def structureMonoidPresheaf (X : AdicSpace.{u}) :
    TopCat.Presheaf CommMonCat.{u} X.obj.toTopCat :=
  X.obj.toRingPresheafedSpace.presheaf ⋙ forget₂ CommRingCat CommMonCat

/-- Definitional unfolding of `AdicSpace.structureMonoidPresheaf`. -/
theorem structureMonoidPresheaf_def (X : AdicSpace.{u}) :
    X.structureMonoidPresheaf =
      X.obj.toRingPresheafedSpace.presheaf ⋙ forget₂ CommRingCat CommMonCat := rfl

/-- The multiplicative structure presheaf of an adic space `X` is a sheaf of commutative monoids. -/
theorem isSheaf_structureMonoidPresheaf (X : AdicSpace.{u}) :
    X.structureMonoidPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommMonCat)]
  exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat)
    X.obj.toRingPresheafedSpace.presheaf).mp
    (SheafyPreAdicSpace.forgetToRingSheafedSpace.obj (toSheafyPreAdicSpace.obj X)).IsSheaf

/-- The multiplicative structure sheaf of commutative monoids `𝒪_X` on an adic space `X`. -/
noncomputable def structureMonoidSheaf (X : AdicSpace.{u}) :
    TopCat.Sheaf CommMonCat.{u} X.obj.toTopCat :=
  ⟨X.structureMonoidPresheaf, X.isSheaf_structureMonoidPresheaf⟩

/-- Definitional unfolding of `AdicSpace.structureMonoidSheaf`. -/
theorem structureMonoidSheaf_def (X : AdicSpace.{u}) :
    X.structureMonoidSheaf =
      ⟨X.structureMonoidPresheaf, X.isSheaf_structureMonoidPresheaf⟩ := rfl

@[simp]
theorem structureMonoidSheaf_obj (X : AdicSpace.{u}) :
    X.structureMonoidSheaf.obj = X.structureMonoidPresheaf := rfl

/-- The morphism `𝒪_Y ⟶ f_* 𝒪_X` of multiplicative structure presheaves induced by `f : X ⟶ Y`. -/
noncomputable def structureMonoidMap {X Y : AdicSpace.{u}} (f : X ⟶ Y) :
    Y.structureMonoidPresheaf ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} f.hom.base).obj X.structureMonoidPresheaf :=
  Functor.whiskerRight (PreAdicSpace.toRingPresheafedSpaceHom f.hom.toHom).c
    (forget₂ CommRingCat CommMonCat)

/-- Definitional unfolding of `AdicSpace.structureMonoidMap`. -/
theorem structureMonoidMap_def {X Y : AdicSpace.{u}} (f : X ⟶ Y) :
    structureMonoidMap f =
      Functor.whiskerRight (PreAdicSpace.toRingPresheafedSpaceHom f.hom.toHom).c
        (forget₂ CommRingCat CommMonCat) := rfl

@[simp]
theorem structureMonoidMap_id (X : AdicSpace.{u}) :
    structureMonoidMap (𝟙 X) = 𝟙 X.structureMonoidPresheaf := by
  apply NatTrans.ext; funext U
  change (forget₂ CommRingCat CommMonCat).map
    ((PreAdicSpace.toRingPresheafedSpaceHom (𝟙 X : X ⟶ X).hom.toHom).c.app U) = 𝟙 _
  have h1 : (PreAdicSpace.toRingPresheafedSpaceHom (𝟙 X : X ⟶ X).hom.toHom).c.app U =
      𝟙 (X.obj.toRingPresheafedSpace.presheaf.obj U) := rfl
  rw [h1]; exact (forget₂ CommRingCat CommMonCat).map_id _

theorem structureMonoidMap_comp {X Y Z : AdicSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureMonoidMap (f ≫ g) =
      structureMonoidMap g ≫
        (TopCat.Presheaf.pushforward CommMonCat.{u} g.hom.base).map (structureMonoidMap f) := by
  apply NatTrans.ext; funext U
  change (forget₂ CommRingCat CommMonCat).map
    ((PreAdicSpace.toRingPresheafedSpaceHom (f ≫ g).hom.toHom).c.app U) = _
  have h1 : (PreAdicSpace.toRingPresheafedSpaceHom (f ≫ g).hom.toHom).c.app U =
      (PreAdicSpace.toRingPresheafedSpaceHom g.hom.toHom).c.app U ≫
        (PreAdicSpace.toRingPresheafedSpaceHom f.hom.toHom).c.app
          (op ((Opens.map g.hom.base).obj U.unop)) := rfl
  rw [h1]; exact (forget₂ CommRingCat CommMonCat).map_comp _ _

/-- A *Kato logarithmic structure* on an adic space `X`: a sheaf of commutative monoids `ℳ_X`
together with `α : ℳ_X ⟶ 𝒪_X` satisfying `MonoidHom.IsLogStructure` on every open subset. -/
structure LogStructure (X : AdicSpace.{u}) where
  /-- The underlying sheaf of commutative monoids `ℳ_X`. -/
  monoid : TopCat.Sheaf CommMonCat.{u} X.obj.toTopCat
  /-- The structure morphism `α : ℳ_X ⟶ 𝒪_X`. -/
  α : monoid.obj ⟶ X.structureMonoidPresheaf
  /-- On every open subset `U ⊆ X`, `α(U) : ℳ_X(U) →* 𝒪_X(U)` is a Kato logarithmic structure. -/
  isLog : ∀ U : (Opens X.obj.toTopCat)ᵒᵖ, MonoidHom.IsLogStructure (α.app U).hom

namespace LogStructure

variable {X : AdicSpace.{u}}

/-- A section of `L` over `U` is a unit iff its image in `𝒪_X(U)` is a unit. -/
theorem isUnit_iff (L : X.LogStructure) (U : (Opens X.obj.toTopCat)ᵒᵖ) (s : L.monoid.obj.obj U) :
    IsUnit ((L.α.app U).hom s) ↔ IsUnit s := (L.isLog U).isUnit_iff s

/-- The canonical unit-group isomorphism `ℳ_X(U)ˣ ≃* 𝒪_X(U)ˣ` induced by `L.α`. -/
noncomputable def unitsEquiv (L : X.LogStructure) (U : (Opens X.obj.toTopCat)ᵒᵖ) :
    (L.monoid.obj.obj U)ˣ ≃* (X.structureMonoidPresheaf.obj U)ˣ := (L.isLog U).unitsEquiv

/-- Definitional unfolding of `AdicSpace.LogStructure.unitsEquiv`. -/
theorem unitsEquiv_def (L : X.LogStructure) (U : (Opens X.obj.toTopCat)ᵒᵖ) :
    L.unitsEquiv U = (L.isLog U).unitsEquiv := rfl

@[simp]
theorem map_unitsEquiv_symm (L : X.LogStructure) (U : (Opens X.obj.toTopCat)ᵒᵖ)
    (v : (X.structureMonoidPresheaf.obj U)ˣ) :
    (L.α.app U).hom ((L.unitsEquiv U).symm v : L.monoid.obj.obj U) = v :=
  (L.isLog U).map_unitsEquiv_symm v

private theorem eq_of_isGluing_eq {Y : TopCat.{u}} {F : TopCat.Presheaf CommMonCat.{u} Y}
    (hF : F.IsSheaf) {ι : Type u} (U : ι → Opens Y) {s t : F.obj (op (iSup U))}
    (h : ∀ i, F.map (Opens.leSupr U i).op s = F.map (Opens.leSupr U i).op t) : s = t := by
  have hc : TopCat.Presheaf.IsCompatible F U (fun i ↦ F.map (Opens.leSupr U i).op s) :=
    fun i j ↦ by
      change (F.map (Opens.leSupr U i).op ≫ F.map ((U i).infLELeft (U j)).op) s =
        (F.map (Opens.leSupr U j).op ≫ F.map ((U i).infLERight (U j)).op) s
      rw [← F.map_comp, ← F.map_comp]; rfl
  obtain ⟨_, _, huniq⟩ := hF.isSheafUniqueGluing U _ hc
  exact (huniq s fun _ ↦ rfl).trans (huniq t fun i ↦ (h i).symm).symm

/-- The presheaf of units `U ↦ 𝒪_X(U)ˣ` on an adic space `X`. -/
noncomputable def unitsPresheaf (X : AdicSpace.{u}) :
    TopCat.Presheaf CommMonCat.{u} X.obj.toTopCat where
  obj U := CommMonCat.of (X.structureMonoidPresheaf.obj U)ˣ
  map f := CommMonCat.ofHom (Units.map (X.structureMonoidPresheaf.map f).hom)
  map_id U := by ext v; exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_id U) v.1
  map_comp f g := by
    ext v; exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_comp f g) v.1

/-- Definitional unfolding of `AdicSpace.LogStructure.unitsPresheaf`. -/
theorem unitsPresheaf_def (X : AdicSpace.{u}) :
    (unitsPresheaf X).obj = fun U ↦ CommMonCat.of (X.structureMonoidPresheaf.obj U)ˣ := rfl

/-- The presheaf of units `𝒪_Xˣ` on an adic space `X` is a sheaf of commutative monoids. -/
theorem isSheaf_unitsPresheaf (X : AdicSpace.{u}) : (unitsPresheaf X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let u : ∀ i, (X.structureMonoidPresheaf.obj (op (U i)))ˣ := sf
  have hval : TopCat.Presheaf.IsCompatible X.structureMonoidPresheaf U (fun i ↦ (u i).1) :=
    fun i j ↦ congrArg Units.val (hsf i j)
  have hinv : TopCat.Presheaf.IsCompatible X.structureMonoidPresheaf U (fun i ↦ ((u i)⁻¹).1) :=
    fun i j ↦ by
      have h := congrArg (fun v : (X.structureMonoidPresheaf.obj (op (U i ⊓ U j)))ˣ ↦ (v⁻¹).1)
        (hsf i j)
      have hl : (Units.map (X.structureMonoidPresheaf.map ((U i).infLELeft (U j)).op).hom
          (u i)⁻¹).1 =
          (((Units.map (X.structureMonoidPresheaf.map ((U i).infLELeft (U j)).op).hom
            (u i)))⁻¹).1 :=
        congrArg Units.val (map_inv (Units.map (X.structureMonoidPresheaf.map
          ((U i).infLELeft (U j)).op).hom) (u i)).symm
      have hr : (Units.map (X.structureMonoidPresheaf.map ((U i).infLERight (U j)).op).hom
          (u j)⁻¹).1 =
          (((Units.map (X.structureMonoidPresheaf.map ((U i).infLERight (U j)).op).hom
            (u j)))⁻¹).1 :=
        congrArg Units.val (map_inv (Units.map (X.structureMonoidPresheaf.map
          ((U i).infLERight (U j)).op).hom) (u j)).symm
      exact hl.trans (h.trans hr.symm)
  obtain ⟨s, hs_glue, hs_uniq⟩ := X.isSheaf_structureMonoidPresheaf.isSheafUniqueGluing U _ hval
  obtain ⟨t, ht_glue, _⟩ := X.isSheaf_structureMonoidPresheaf.isSheafUniqueGluing U _ hinv
  have hst : s * t = 1 := eq_of_isGluing_eq X.isSheaf_structureMonoidPresheaf U fun i ↦ by
    change (X.structureMonoidPresheaf.map (Opens.leSupr U i).op).hom (s * t) =
      (X.structureMonoidPresheaf.map (Opens.leSupr U i).op).hom 1
    rw [map_mul, map_one, hs_glue i, ht_glue i, Units.mul_inv]
  refine ⟨(⟨s, t, hst, mul_comm s t ▸ hst⟩ : (X.structureMonoidPresheaf.obj (op (iSup U)))ˣ),
    fun i ↦ Units.ext (hs_glue i), fun y hy ↦
    Units.ext (hs_uniq (y : (X.structureMonoidPresheaf.obj (op (iSup U)))ˣ).1
      fun i ↦ congrArg Units.val (hy i))⟩

/-- The *trivial logarithmic structure* `𝒪_Xˣ ↪ 𝒪_X` on an adic space `X`. -/
noncomputable def trivial (X : AdicSpace.{u}) : X.LogStructure where
  monoid := ⟨unitsPresheaf X, isSheaf_unitsPresheaf X⟩
  α :=
    { app := fun U ↦ CommMonCat.ofHom (Units.coeHom (X.structureMonoidPresheaf.obj U))
      naturality := fun _ _ _ ↦ by ext; rfl }
  isLog := fun U ↦ MonoidHom.isLogStructure_unitsCoeHom (X.structureMonoidPresheaf.obj U)

/-- Definitional unfolding of `AdicSpace.LogStructure.trivial`. -/
theorem trivial_def (X : AdicSpace.{u}) :
    (trivial X).monoid = ⟨unitsPresheaf X, isSheaf_unitsPresheaf X⟩ := rfl

@[simp]
theorem trivial_α_apply (X : AdicSpace.{u}) (U : (Opens X.obj.toTopCat)ᵒᵖ)
    (v : (X.structureMonoidPresheaf.obj U)ˣ) : ((trivial X).α.app U).hom v = v.1 := rfl

/-- The *full logarithmic structure* `𝟙 : 𝒪_X ⟶ 𝒪_X` on an adic space `X`. -/
noncomputable def full (X : AdicSpace.{u}) : X.LogStructure where
  monoid := X.structureMonoidSheaf
  α := 𝟙 X.structureMonoidPresheaf
  isLog := fun _ ↦ ⟨fun u ↦ ⟨u.1, rfl⟩, fun _ _ _ _ h ↦ h⟩

/-- Definitional unfolding of `AdicSpace.LogStructure.full`. -/
theorem full_def (X : AdicSpace.{u}) : (full X).monoid = X.structureMonoidSheaf := rfl

@[simp]
theorem full_α (X : AdicSpace.{u}) : (full X).α = 𝟙 X.structureMonoidPresheaf := rfl

/-- The fiber-product submonoid `{(m, a) ∈ L(j⁻¹(V)) × 𝒪_X(V) | α(m) = j.c(a)}`. -/
noncomputable def directImageSubmonoid {U X : AdicSpace.{u}} (j : U ⟶ X)
    (L : U.LogStructure) (V : (Opens X.obj.toTopCat)ᵒᵖ) :
    Submonoid (L.monoid.obj.obj (op ((Opens.map j.hom.base).obj V.unop)) ×
      X.structureMonoidPresheaf.obj V) where
  carrier := {p | (L.α.app (op ((Opens.map j.hom.base).obj V.unop))).hom p.1 =
    ((structureMonoidMap j).app V).hom p.2}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    change (L.α.app _).hom (p.1 * q.1) = ((structureMonoidMap j).app V).hom (p.2 * q.2)
    rw [map_mul, map_mul, hp, hq]

/-- Definitional unfolding of `AdicSpace.LogStructure.directImageSubmonoid`. -/
theorem directImageSubmonoid_def {U X : AdicSpace.{u}} (j : U ⟶ X)
    (L : U.LogStructure) (V : (Opens X.obj.toTopCat)ᵒᵖ) :
    (directImageSubmonoid j L V).carrier =
      {p | (L.α.app (op ((Opens.map j.hom.base).obj V.unop))).hom p.1 =
        ((structureMonoidMap j).app V).hom p.2} := rfl

@[simp]
theorem mem_directImageSubmonoid_iff {U X : AdicSpace.{u}} (j : U ⟶ X)
    (L : U.LogStructure) (V : (Opens X.obj.toTopCat)ᵒᵖ)
    (p : L.monoid.obj.obj (op ((Opens.map j.hom.base).obj V.unop)) ×
      X.structureMonoidPresheaf.obj V) :
    p ∈ directImageSubmonoid j L V ↔
      (L.α.app (op ((Opens.map j.hom.base).obj V.unop))).hom p.1 =
        ((structureMonoidMap j).app V).hom p.2 := Iff.rfl

/-- The direct-image presheaf `V ↦ L(j⁻¹(V)) ×_{𝒪_U(j⁻¹(V))} 𝒪_X(V)` of commutative monoids. -/
noncomputable def directImagePresheaf {U X : AdicSpace.{u}} (j : U ⟶ X)
    (L : U.LogStructure) : TopCat.Presheaf CommMonCat.{u} X.obj.toTopCat where
  obj V := CommMonCat.of (directImageSubmonoid j L V)
  map {V W} f := CommMonCat.ofHom
    { toFun := fun p ↦
        ⟨(L.monoid.obj.map ((Opens.map j.hom.base).map f.unop).op p.1.1,
          X.structureMonoidPresheaf.map f p.1.2), by
          have h1 := ConcreteCategory.congr_hom
            (L.α.naturality ((Opens.map j.hom.base).map f.unop).op) p.1.1
          have h2 := ConcreteCategory.congr_hom ((structureMonoidMap j).naturality f) p.1.2
          exact h1.trans ((congrArg _ p.2).trans h2.symm)⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _)) }
  map_id V := by
    ext p
    · exact ConcreteCategory.congr_hom (L.monoid.obj.map_id _) p.1.1
    · exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_id _) p.1.2
  map_comp f g := by
    ext p
    · exact ConcreteCategory.congr_hom (L.monoid.obj.map_comp _ _) p.1.1
    · exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_comp _ _) p.1.2

/-- Definitional unfolding of `AdicSpace.LogStructure.directImagePresheaf`. -/
theorem directImagePresheaf_def {U X : AdicSpace.{u}} (j : U ⟶ X) (L : U.LogStructure)
    (V : (Opens X.obj.toTopCat)ᵒᵖ) :
    (directImagePresheaf j L).obj V = CommMonCat.of (directImageSubmonoid j L V) := rfl

private theorem map_eqToHom_cancel {Y : TopCat.{u}} (F : TopCat.Presheaf CommMonCat.{u} Y)
    {A B : Opens Y} (h : A = B) {x y : F.obj (op A)}
    (heq : F.map (eqToHom h.symm).op x = F.map (eqToHom h.symm).op y) : x = y := by
  subst h; simpa using heq

/-- The direct-image presheaf `j_* L ×_{j_* 𝒪_U} 𝒪_X` is a sheaf of commutative monoids. -/
theorem isSheaf_directImagePresheaf {U X : AdicSpace.{u}} (j : U ⟶ X)
    (L : U.LogStructure) : (directImagePresheaf j L).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V sf hsf
  let p : ∀ i, directImageSubmonoid j L (op (V i)) := sf
  let W : ι → Opens U.obj.toTopCat := fun i ↦ (Opens.map j.hom.base).obj (V i)
  have hsup : (Opens.map j.hom.base).obj (iSup V) = iSup W := by ext x; simp [W]
  have hL : TopCat.Presheaf.IsSheaf L.monoid.obj := L.monoid.property
  obtain ⟨m₀, hm₀_glue, hm₀_uniq⟩ := hL.isSheafUniqueGluing W (fun i ↦ (p i).1.1) fun i k ↦
    congrArg (fun q : directImageSubmonoid j L (op (V i ⊓ V k)) ↦ q.1.1) (hsf i k)
  obtain ⟨a, ha_glue, ha_uniq⟩ := X.isSheaf_structureMonoidPresheaf.isSheafUniqueGluing V
    (fun i ↦ (p i).1.2) fun i k ↦
      congrArg (fun q : directImageSubmonoid j L (op (V i ⊓ V k)) ↦ q.1.2) (hsf i k)
  let m := L.monoid.obj.map (eqToHom hsup).op m₀
  have hm_glue : ∀ i, L.monoid.obj.map ((Opens.map j.hom.base).map (Opens.leSupr V i)).op m =
      (p i).1.1 := fun i ↦ by
    change (L.monoid.obj.map (eqToHom hsup).op ≫
      L.monoid.obj.map ((Opens.map j.hom.base).map (Opens.leSupr V i)).op) m₀ = (p i).1.1
    rw [← L.monoid.obj.map_comp]; exact hm₀_glue i
  have hcomm : (L.α.app (op ((Opens.map j.hom.base).obj (iSup V)))).hom m =
      ((structureMonoidMap j).app (op (iSup V))).hom a :=
    map_eqToHom_cancel U.structureMonoidPresheaf hsup <|
      eq_of_isGluing_eq U.isSheaf_structureMonoidPresheaf W fun i ↦ by
        have h1 := ConcreteCategory.congr_hom
          (L.α.naturality ((Opens.map j.hom.base).map (Opens.leSupr V i)).op) m
        have h2 := ConcreteCategory.congr_hom
          ((structureMonoidMap j).naturality (Opens.leSupr V i).op) a
        have hcomp : ∀ x : U.structureMonoidPresheaf.obj (op ((Opens.map j.hom.base).obj (iSup V))),
            U.structureMonoidPresheaf.map (Opens.leSupr W i).op
              (U.structureMonoidPresheaf.map (eqToHom hsup.symm).op x) =
            U.structureMonoidPresheaf.map ((Opens.map j.hom.base).map (Opens.leSupr V i)).op x :=
          fun x ↦ by
            change (U.structureMonoidPresheaf.map (eqToHom hsup.symm).op ≫
              U.structureMonoidPresheaf.map (Opens.leSupr W i).op) x = _
            rw [← U.structureMonoidPresheaf.map_comp]; rfl
        rw [hcomp, hcomp]
        exact h1.symm.trans ((congrArg (L.α.app (op (W i))).hom (hm_glue i)).trans
          ((p i).2.trans ((congrArg ((structureMonoidMap j).app (op (V i))).hom
            (ha_glue i).symm).trans h2)))
  refine ⟨(⟨(m, a), hcomm⟩ : directImageSubmonoid j L (op (iSup V))),
    fun i ↦ Subtype.ext (Prod.ext (hm_glue i) (ha_glue i)), fun y hy ↦ ?_⟩
  let q : directImageSubmonoid j L (op (iSup V)) := y
  refine Subtype.ext (Prod.ext (map_eqToHom_cancel L.monoid.obj hsup ?_)
    (ha_uniq q.1.2 fun i ↦ congrArg (fun r : directImageSubmonoid j L (op (V i)) ↦ r.1.2) (hy i)))
  have hm' : L.monoid.obj.map (eqToHom hsup.symm).op m = m₀ := by
    change (L.monoid.obj.map (eqToHom hsup).op ≫ L.monoid.obj.map (eqToHom hsup.symm).op) m₀ = m₀
    rw [← L.monoid.obj.map_comp]; exact ConcreteCategory.congr_hom (L.monoid.obj.map_id _) m₀
  rw [hm']
  refine hm₀_uniq _ fun i ↦ ?_
  change (L.monoid.obj.map (eqToHom hsup.symm).op ≫ L.monoid.obj.map (Opens.leSupr W i).op) q.1.1 =
    (p i).1.1
  rw [← L.monoid.obj.map_comp]
  exact congrArg (fun r : directImageSubmonoid j L (op (V i)) ↦ r.1.1) (hy i)

/-- The *direct-image logarithmic structure* `j_* L` on `X` along `j : U ⟶ X`. -/
noncomputable def directImage {U X : AdicSpace.{u}} (j : U ⟶ X) (L : U.LogStructure) :
    X.LogStructure where
  monoid := ⟨directImagePresheaf j L, isSheaf_directImagePresheaf j L⟩
  α :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun (p : directImageSubmonoid j L V) ↦ p.1.2
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ by ext; rfl }
  isLog := fun V ↦ by
    refine ⟨fun u ↦ ?_, fun p₁ p₂ hp₁ hp₂ heq ↦ ?_⟩
    · have hu := u.isUnit.map ((structureMonoidMap j).app V).hom
      obtain ⟨m, hm⟩ := (L.isLog (op ((Opens.map j.hom.base).obj V.unop))).exists_eq_unit hu.unit
      exact ⟨⟨(m, u.1), hm.trans hu.unit_spec⟩, rfl⟩
    · apply Subtype.ext; refine Prod.ext ?_ heq
      exact (L.isLog _).injOn_isUnit (p₁.2.symm ▸ hp₁.map ((structureMonoidMap j).app V).hom)
        (p₂.2.symm ▸ hp₂.map ((structureMonoidMap j).app V).hom)
        (p₁.2.trans ((congrArg _ heq).trans p₂.2.symm))

/-- Definitional unfolding of `AdicSpace.LogStructure.directImage`. -/
theorem directImage_def {U X : AdicSpace.{u}} (j : U ⟶ X) (L : U.LogStructure) :
    (directImage j L).monoid =
      ⟨directImagePresheaf j L, isSheaf_directImagePresheaf j L⟩ := rfl

@[simp]
theorem directImage_α_apply {U X : AdicSpace.{u}} (j : U ⟶ X) (L : U.LogStructure)
    (V : (Opens X.obj.toTopCat)ᵒᵖ) (p : directImageSubmonoid j L V) :
    ((directImage j L).α.app V).hom p = p.1.2 := rfl

/-- The compactifying submonoid presheaf `V ↦ {f ∈ 𝒪_X(V) | IsUnit (j.c(f))}` attached to
`j : U ⟶ X`. -/
noncomputable def compactifyingPresheaf {U X : AdicSpace.{u}} (j : U ⟶ X) :
    TopCat.Presheaf CommMonCat.{u} X.obj.toTopCat where
  obj V := CommMonCat.of
    (((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app V).hom).canonicalLogSubmonoid
  map {V W} f := CommMonCat.ofHom
    { toFun := fun s ↦ ⟨X.structureMonoidPresheaf.map f s.1, by
        have hnat := ConcreteCategory.congr_hom
          ((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.naturality f) s.1
        change IsUnit (((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app W).hom
          ((X.obj.toRingPresheafedSpace.presheaf.map f).hom s.1))
        change ((X.obj.toRingPresheafedSpace.presheaf.map f).hom _ |>
          ((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app W).hom) = _ at hnat
        rw [hnat]
        exact s.2.map (U.obj.toRingPresheafedSpace.presheaf.map
          ((Opens.map j.hom.base).map f.unop).op).hom⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  map_id V := by
    ext (s : (((PreAdicSpace.toRingPresheafedSpaceHom
      j.hom.toHom).c.app V).hom).canonicalLogSubmonoid)
    exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_id V) s.1
  map_comp f g := by
    ext (s : (((PreAdicSpace.toRingPresheafedSpaceHom
      j.hom.toHom).c.app _).hom).canonicalLogSubmonoid)
    exact ConcreteCategory.congr_hom (X.structureMonoidPresheaf.map_comp f g) s.1

/-- Definitional unfolding of `AdicSpace.LogStructure.compactifyingPresheaf`. -/
theorem compactifyingPresheaf_def {U X : AdicSpace.{u}} (j : U ⟶ X)
    (V : (Opens X.obj.toTopCat)ᵒᵖ) :
    (compactifyingPresheaf j).obj V = CommMonCat.of
      (((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app V).hom).canonicalLogSubmonoid :=
  rfl

private noncomputable def compactifyingIsoDirectImageTrivial {U X : AdicSpace.{u}} (j : U ⟶ X) :
    compactifyingPresheaf j ≅ directImagePresheaf j (trivial U) where
  hom :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun (s : (((PreAdicSpace.toRingPresheafedSpaceHom
              j.hom.toHom).c.app V).hom).canonicalLogSubmonoid) ↦
            ⟨(s.2.unit, s.1), s.2.unit_spec⟩
          map_one' := Subtype.ext (Prod.ext (Units.ext (
            ((1 : (((PreAdicSpace.toRingPresheafedSpaceHom
              j.hom.toHom).c.app V).hom).canonicalLogSubmonoid).2.unit_spec).trans
              (map_one _))) rfl)
          map_mul' := fun a b ↦ Subtype.ext (Prod.ext (Units.ext (
            ((a * b).2.unit_spec).trans ((map_mul _ a.1 b.1).trans
              ((congrArg₂ (· * ·) a.2.unit_spec.symm b.2.unit_spec.symm).trans
                (Units.val_mul a.2.unit b.2.unit).symm)))) rfl) }
      naturality := fun V W f ↦ by
        apply CommMonCat.hom_ext; apply MonoidHom.ext
        intro (s : (((PreAdicSpace.toRingPresheafedSpaceHom
          j.hom.toHom).c.app V).hom).canonicalLogSubmonoid)
        apply Subtype.ext; apply Prod.ext
        · apply Units.ext
          have hnat := ConcreteCategory.congr_hom
            ((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.naturality f) s.1
          have hl : ((compactifyingPresheaf j).map f s).2.unit.1 =
              ((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app W).hom
                ((X.structureMonoidPresheaf.map f).hom s.1) :=
            ((compactifyingPresheaf j).map f s).2.unit_spec
          have hr : (U.structureMonoidPresheaf.map
                ((Opens.map j.hom.base).map f.unop).op).hom s.2.unit.1 =
              (U.structureMonoidPresheaf.map
                ((Opens.map j.hom.base).map f.unop).op).hom
                (((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app V).hom s.1) :=
            congrArg (U.structureMonoidPresheaf.map
              ((Opens.map j.hom.base).map f.unop).op).hom s.2.unit_spec
          exact hl.trans (hnat.trans hr.symm)
        · rfl }
  inv :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun (p : directImageSubmonoid j (trivial U) V) ↦
            ⟨p.1.2, by
              let u : (U.structureMonoidPresheaf.obj
                  (op ((Opens.map j.hom.base).obj V.unop)))ˣ := p.1.1
              have hp : u.1 =
                  ((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app V).hom p.1.2 := p.2
              change IsUnit
                (((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app V).hom p.1.2)
              rw [← hp]
              exact u.isUnit⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ by ext; rfl }
  hom_inv_id := by ext V s; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext V; apply CommMonCat.hom_ext; apply MonoidHom.ext
    intro (p : directImageSubmonoid j (trivial U) V)
    apply Subtype.ext; apply Prod.ext
    · apply Units.ext
      exact (IsUnit.unit_spec _).trans p.2.symm
    · rfl

/-- The compactifying presheaf `j_* 𝒪_Uˣ ∩ 𝒪_X` is a sheaf of commutative monoids. -/
theorem isSheaf_compactifyingPresheaf {U X : AdicSpace.{u}} (j : U ⟶ X) :
    (compactifyingPresheaf j).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso (compactifyingIsoDirectImageTrivial j).symm
    (isSheaf_directImagePresheaf j (trivial U))

/-- The *compactifying logarithmic structure* `j_* 𝒪_Uˣ ∩ 𝒪_X` on `X` associated to
`j : U ⟶ X`. -/
noncomputable def compactifying {U X : AdicSpace.{u}} (j : U ⟶ X) : X.LogStructure where
  monoid := ⟨compactifyingPresheaf j, isSheaf_compactifyingPresheaf j⟩
  α :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun (s : (((PreAdicSpace.toRingPresheafedSpaceHom
              j.hom.toHom).c.app V).hom).canonicalLogSubmonoid) ↦ s.1
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ by ext; rfl }
  isLog := fun V ↦
    (((PreAdicSpace.toRingPresheafedSpaceHom
      j.hom.toHom).c.app V).hom).isLogStructure_canonicalLogHom

/-- Definitional unfolding of `AdicSpace.LogStructure.compactifying`. -/
theorem compactifying_def {U X : AdicSpace.{u}} (j : U ⟶ X) :
    (compactifying j).monoid =
      ⟨compactifyingPresheaf j, isSheaf_compactifyingPresheaf j⟩ := rfl

@[simp]
theorem compactifying_α_apply {U X : AdicSpace.{u}} (j : U ⟶ X)
    (V : (Opens X.obj.toTopCat)ᵒᵖ)
    (s : (((PreAdicSpace.toRingPresheafedSpaceHom
      j.hom.toHom).c.app V).hom).canonicalLogSubmonoid) :
    ((compactifying j).α.app V).hom s = s.1 := rfl

/-- The *trivial locus* of `L`: points `x ∈ X` admitting an open neighborhood `U` on which every
section of `L` maps to a unit of `𝒪_X(U)`. -/
def trivialLocus (L : X.LogStructure) : Set X.obj :=
  {x | ∃ U : Opens X.obj.toTopCat, x ∈ U ∧
    ∀ s : L.monoid.obj.obj (op U), IsUnit ((L.α.app (op U)).hom s)}

/-- Definitional unfolding of `AdicSpace.LogStructure.trivialLocus`. -/
theorem trivialLocus_def (L : X.LogStructure) :
    L.trivialLocus = {x | ∃ U : Opens X.obj.toTopCat, x ∈ U ∧
      ∀ s : L.monoid.obj.obj (op U), IsUnit ((L.α.app (op U)).hom s)} := rfl

@[simp]
theorem mem_trivialLocus_iff (L : X.LogStructure) (x : X.obj) :
    x ∈ L.trivialLocus ↔ ∃ U : Opens X.obj.toTopCat, x ∈ U ∧
      ∀ s : L.monoid.obj.obj (op U), IsUnit ((L.α.app (op U)).hom s) := Iff.rfl

/-- The trivial locus of any logarithmic structure on an adic space is open. -/
theorem isOpen_trivialLocus (L : X.LogStructure) : IsOpen L.trivialLocus :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hxU, hU⟩ ↦
    ⟨U, fun _ hyU ↦ ⟨U, hyU, hU⟩, U.isOpen, hxU⟩

/-- The trivial locus of the trivial logarithmic structure is `Set.univ`. -/
@[simp]
theorem trivialLocus_trivial (X : AdicSpace.{u}) : (trivial X).trivialLocus = Set.univ := by
  ext x; simp only [mem_trivialLocus_iff, Set.mem_univ, iff_true]
  exact ⟨⊤, Opens.mem_top x, fun (s : (X.structureMonoidPresheaf.obj (op ⊤))ˣ) ↦ s.isUnit⟩

/-- The trivial locus of the full logarithmic structure `𝒪_X ⟶ 𝒪_X` is empty. -/
@[simp]
theorem trivialLocus_full (X : AdicSpace.{u}) : (full X).trivialLocus = ∅ := by
  ext x
  simp only [mem_trivialLocus_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
    not_forall]
  intro U hxU
  refine ⟨(0 : X.obj.toRingPresheafedSpace.presheaf.obj (op U)), fun h0 ↦ ?_⟩
  have hgerm := h0.map (X.obj.toRingPresheafedSpace.presheaf.germ U x hxU).hom.toMonoidHom
  change IsUnit ((X.obj.toRingPresheafedSpace.presheaf.germ U x hxU).hom 0) at hgerm
  rw [map_zero] at hgerm
  exact not_isUnit_zero hgerm

/-- For an open immersion `j : U ⟶ X`, `Set.range j.hom.base` lies in
`(compactifying j).trivialLocus`. -/
theorem range_subset_trivialLocus_compactifying {U X : AdicSpace.{u}} (j : U ⟶ X)
    [hj : PreAdicSpace.IsOpenImmersion j.hom] :
    Set.range j.hom.base ⊆ (compactifying j).trivialLocus := by
  rintro _ ⟨u, rfl⟩
  let W : Opens X.obj.toTopCat := hj.base_open.functor.obj ⊤
  refine ⟨W, ⟨u, Opens.mem_top u, rfl⟩, fun s ↦ ?_⟩
  have hiso : IsIso ((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app (op W)) :=
    PresheafedSpace.IsOpenImmersion.c_iso (f := PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom) ⊤
  let e := asIso ((PreAdicSpace.toRingPresheafedSpaceHom j.hom.toHom).c.app (op W))
  have hback := s.2.map e.inv.hom.toMonoidHom
  have hid : e.inv.hom (e.hom.hom s.1) = s.1 := by
    change (e.hom ≫ e.inv).hom s.1 = s.1; rw [e.hom_inv_id]; rfl
  change IsUnit (e.inv.hom (e.hom.hom s.1)) at hback
  rw [hid] at hback
  exact hback

end LogStructure

end AdicSpace

/-! ### 2. Category `LogAdicSpace` and Strict Morphisms -/

/-- A *logarithmic adic space*: an adic space equipped with a Kato logarithmic structure. -/
structure LogAdicSpace where
  /-- The underlying adic space. -/
  toAdicSpace : AdicSpace.{u}
  /-- The logarithmic structure on `toAdicSpace`. -/
  logStructure : toAdicSpace.LogStructure

namespace LogAdicSpace

/-- The underlying topological space of a logarithmic adic space. -/
abbrev toTopCat (X : LogAdicSpace.{u}) : TopCat.{u} := X.toAdicSpace.obj.toTopCat

instance : CoeSort LogAdicSpace.{u} (Type u) := ⟨fun X ↦ X.toAdicSpace.obj⟩

/-- The underlying presheaf of commutative monoids `ℳ_X` of a logarithmic adic space `X`. -/
abbrev monoidPresheaf (X : LogAdicSpace.{u}) : TopCat.Presheaf CommMonCat.{u} X.toTopCat :=
  X.logStructure.monoid.obj

/-- Equip an adic space `X` with its trivial logarithmic structure `𝒪_Xˣ ↪ 𝒪_X`. -/
noncomputable abbrev ofTrivial (X : AdicSpace.{u}) : LogAdicSpace.{u} :=
  ⟨X, AdicSpace.LogStructure.trivial X⟩

/-- Equip an adic space `X` with its full logarithmic structure `𝒪_X ⟶ 𝒪_X`. -/
noncomputable abbrev ofFull (X : AdicSpace.{u}) : LogAdicSpace.{u} :=
  ⟨X, AdicSpace.LogStructure.full X⟩

/-- A morphism `X ⟶ Y` of logarithmic adic spaces: a morphism `base : X ⟶ Y` of adic spaces with
a compatible sheaf homomorphism `logMap : ℳ_Y ⟶ base_* ℳ_X`. -/
structure Hom (X Y : LogAdicSpace.{u}) where
  /-- The underlying morphism of adic spaces. -/
  base : X.toAdicSpace ⟶ Y.toAdicSpace
  /-- The contravariant morphism of logarithmic monoid sheaves `ℳ_Y ⟶ base_* ℳ_X`. -/
  logMap : Y.logStructure.monoid.obj ⟶
    (TopCat.Presheaf.pushforward CommMonCat.{u} base.hom.base).obj X.logStructure.monoid.obj
  /-- Compatibility of `logMap` with the structure morphisms `α` and `base.c`. -/
  comm : logMap ≫
      (TopCat.Presheaf.pushforward CommMonCat.{u} base.hom.base).map X.logStructure.α =
    Y.logStructure.α ≫ AdicSpace.structureMonoidMap base

/-- Extensionality for morphisms of logarithmic adic spaces. -/
@[ext (iff := false)]
theorem Hom.ext {X Y : LogAdicSpace.{u}} {f g : Hom X Y} (hb : f.base = g.base)
    (hl : ∀ U : (Opens Y.toTopCat)ᵒᵖ,
      f.logMap.app U ≫ X.logStructure.monoid.obj.map (eqToHom (by rw [hb])).op =
        g.logMap.app U) : f = g := by
  rcases f with ⟨fb, fl, fc⟩; rcases g with ⟨gb, gl, gc⟩
  dsimp at hb; subst hb
  have hfl : fl = gl := by
    apply NatTrans.ext; funext U
    have hU := hl U
    have hmap : X.logStructure.monoid.obj.map (eqToHom (rfl :
        (Opens.map fb.hom.base).obj U.unop = (Opens.map fb.hom.base).obj U.unop)).op =
        𝟙 (((TopCat.Presheaf.pushforward CommMonCat.{u} fb.hom.base).obj
          X.logStructure.monoid.obj).obj U) :=
      X.logStructure.monoid.obj.map_id _
    change fl.app U ≫ X.logStructure.monoid.obj.map _ = gl.app U at hU
    rw [hmap, Category.comp_id] at hU
    exact hU
  subst hfl; rfl

/-- The identity morphism on a logarithmic adic space. -/
def Hom.id (X : LogAdicSpace.{u}) : Hom X X where
  base := 𝟙 X.toAdicSpace
  logMap := 𝟙 X.logStructure.monoid.obj
  comm := by
    apply NatTrans.ext; funext U; apply CommMonCat.hom_ext; ext s
    exact (natTrans_congr_app_apply (AdicSpace.structureMonoidMap_id X.toAdicSpace) U
      ((X.logStructure.α.app U).hom s)).symm

/-- Composition of morphisms of logarithmic adic spaces. -/
def Hom.comp {X Y Z : LogAdicSpace.{u}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  logMap := g.logMap ≫
    (TopCat.Presheaf.pushforward CommMonCat.{u} g.base.hom.base).map f.logMap
  comm := by
    apply NatTrans.ext; funext U; apply CommMonCat.hom_ext; ext s
    have h1 := natTrans_congr_app_apply g.comm U s
    have h2 := natTrans_congr_app_apply f.comm
      (op ((Opens.map g.base.hom.base).obj U.unop)) (g.logMap.app U s)
    have h3 := natTrans_congr_app_apply (AdicSpace.structureMonoidMap_comp f.base g.base) U
      ((Z.logStructure.α.app U).hom s)
    change ((TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map X.logStructure.α |>.app
      (op ((Opens.map g.base.hom.base).obj U.unop))) (f.logMap.app _ (g.logMap.app U s)) =
      ((AdicSpace.structureMonoidMap f.base).app _ ) ((Y.logStructure.α.app _).hom
        (g.logMap.app U s)) at h2
    exact h2.trans ((congrArg ((AdicSpace.structureMonoidMap f.base).app _).hom h1).trans h3.symm)

instance instCategory : Category LogAdicSpace.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X Y} f := Hom.ext (Category.id_comp f.base) fun U ↦ by
    have h1 : ∀ {A B : Opens X.toTopCat} (hp : A = B) {C : CommMonCat.{u}}
        (φ : C ⟶ X.logStructure.monoid.obj.obj (op B))
        (ψ : C ⟶ X.logStructure.monoid.obj.obj (op A)),
        HEq φ ψ → φ ≫ X.logStructure.monoid.obj.map (eqToHom hp).op = ψ := by
      rintro A B rfl C φ ψ h'
      rw [eq_of_heq h', eqToHom_refl, op_id, X.logStructure.monoid.obj.map_id, Category.comp_id]
    exact h1 _ _ _ (by change HEq (f.logMap.app U ≫ 𝟙 _) _; exact heq_of_eq (Category.comp_id _))
  comp_id {X Y} f := Hom.ext (Category.comp_id f.base) fun U ↦ by
    have h1 : ∀ {A B : Opens X.toTopCat} (hp : A = B) {C : CommMonCat.{u}}
        (φ : C ⟶ X.logStructure.monoid.obj.obj (op B))
        (ψ : C ⟶ X.logStructure.monoid.obj.obj (op A)),
        HEq φ ψ → φ ≫ X.logStructure.monoid.obj.map (eqToHom hp).op = ψ := by
      rintro A B rfl C φ ψ h'
      rw [eq_of_heq h', eqToHom_refl, op_id, X.logStructure.monoid.obj.map_id, Category.comp_id]
    exact h1 _ _ _ (by change HEq (𝟙 _ ≫ f.logMap.app U) _; exact heq_of_eq (Category.id_comp _))
  assoc {W X Y Z} f g h := Hom.ext (Category.assoc f.base g.base h.base) fun U ↦ by
    have h1 : ∀ {A B : Opens W.toTopCat} (hp : A = B) {C : CommMonCat.{u}}
        (φ : C ⟶ W.logStructure.monoid.obj.obj (op B))
        (ψ : C ⟶ W.logStructure.monoid.obj.obj (op A)),
        HEq φ ψ → φ ≫ W.logStructure.monoid.obj.map (eqToHom hp).op = ψ := by
      rintro A B rfl C φ ψ h'
      rw [eq_of_heq h', eqToHom_refl, op_id, W.logStructure.monoid.obj.map_id, Category.comp_id]
    exact h1 _ _ _ (by
      change HEq (h.logMap.app U ≫ (g.logMap.app _ ≫ f.logMap.app _))
        ((h.logMap.app U ≫ g.logMap.app _) ≫ f.logMap.app _)
      exact heq_of_eq (Category.assoc _ _ _).symm)

/-- Categorical extensionality for morphisms `f g : X ⟶ Y` in `LogAdicSpace`. -/
@[ext (iff := false)]
theorem Hom.ext' {X Y : LogAdicSpace.{u}} {f g : X ⟶ Y} (hb : f.base = g.base)
    (hl : ∀ U : (Opens Y.toTopCat)ᵒᵖ,
      f.logMap.app U ≫ X.logStructure.monoid.obj.map (eqToHom (by rw [hb])).op =
        g.logMap.app U) : f = g :=
  Hom.ext hb hl

@[simp]
theorem id_base (X : LogAdicSpace.{u}) : (𝟙 X : X ⟶ X).base = 𝟙 X.toAdicSpace := rfl

@[simp]
theorem id_logMap (X : LogAdicSpace.{u}) : (𝟙 X : X ⟶ X).logMap = 𝟙 X.logStructure.monoid.obj :=
  rfl

@[simp]
theorem comp_base {X Y Z : LogAdicSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = f.base ≫ g.base := rfl

@[simp]
theorem comp_logMap_app {X Y Z : LogAdicSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : (Opens Z.toTopCat)ᵒᵖ) :
    (f ≫ g).logMap.app U =
      g.logMap.app U ≫ f.logMap.app (op ((Opens.map g.base.hom.base).obj U.unop)) := rfl

/-- The forgetful functor `LogAdicSpace ⥤ AdicSpace` forgetting the logarithmic structure. -/
def forget : LogAdicSpace.{u} ⥤ AdicSpace.{u} where
  obj X := X.toAdicSpace
  map f := f.base

@[simp]
theorem forget_obj (X : LogAdicSpace.{u}) : forget.obj X = X.toAdicSpace := rfl

@[simp]
theorem forget_map {X Y : LogAdicSpace.{u}} (f : X ⟶ Y) : forget.map f = f.base := rfl

/-- The canonical morphism `X ⟶ ofTrivial X.toAdicSpace` over `𝟙 X.toAdicSpace`. -/
noncomputable def toTrivial (X : LogAdicSpace.{u}) : X ⟶ ofTrivial X.toAdicSpace where
  base := 𝟙 X.toAdicSpace
  logMap :=
    { app := fun U ↦ CommMonCat.ofHom
        { toFun := fun (v : (X.toAdicSpace.structureMonoidPresheaf.obj U)ˣ) ↦
            ((X.logStructure.unitsEquiv U).symm v : X.monoidPresheaf.obj U)
          map_one' := by rw [map_one, Units.val_one]; rfl
          map_mul' := fun a b ↦ by rw [map_mul, Units.val_mul]; rfl }
      naturality := fun U V f ↦ by
        apply CommMonCat.hom_ext; apply MonoidHom.ext; intro v
        let v' : (X.toAdicSpace.structureMonoidPresheaf.obj U)ˣ := v
        let w := Units.map (X.toAdicSpace.structureMonoidPresheaf.map f).hom v'
        have hnat : (X.logStructure.α.app V).hom (X.monoidPresheaf.map f
              ((X.logStructure.unitsEquiv U).symm v' : X.monoidPresheaf.obj U)) =
            (X.toAdicSpace.structureMonoidPresheaf.map f).hom ((X.logStructure.α.app U).hom
              ((X.logStructure.unitsEquiv U).symm v' : X.monoidPresheaf.obj U)) :=
          ConcreteCategory.congr_hom (X.logStructure.α.naturality f) _
        apply (X.logStructure.isLog V).injOn_isUnit
        · change IsUnit ((X.logStructure.α.app V).hom
            ((X.logStructure.unitsEquiv V).symm w : X.monoidPresheaf.obj V))
          rw [X.logStructure.map_unitsEquiv_symm]; exact w.isUnit
        · change IsUnit ((X.logStructure.α.app V).hom (X.monoidPresheaf.map f
            ((X.logStructure.unitsEquiv U).symm v' : X.monoidPresheaf.obj U)))
          rw [hnat, X.logStructure.map_unitsEquiv_symm]; exact w.isUnit
        · change (X.logStructure.α.app V).hom
              ((X.logStructure.unitsEquiv V).symm w : X.monoidPresheaf.obj V) =
            (X.logStructure.α.app V).hom (X.monoidPresheaf.map f
              ((X.logStructure.unitsEquiv U).symm v' : X.monoidPresheaf.obj U))
          rw [X.logStructure.map_unitsEquiv_symm, hnat, X.logStructure.map_unitsEquiv_symm]; rfl }
  comm := by
    ext U (v : (X.toAdicSpace.structureMonoidPresheaf.obj U)ˣ)
    exact X.logStructure.map_unitsEquiv_symm U v

@[simp]
theorem toTrivial_base (X : LogAdicSpace.{u}) :
    (toTrivial X).base = 𝟙 X.toAdicSpace := rfl

theorem toTrivial_logMap_apply (X : LogAdicSpace.{u}) (U : (Opens X.toTopCat)ᵒᵖ)
    (v : (X.toAdicSpace.structureMonoidPresheaf.obj U)ˣ) :
    (toTrivial X).logMap.app U v =
      ((X.logStructure.unitsEquiv U).symm v : X.monoidPresheaf.obj U) := rfl

/-- A morphism `f : X ⟶ Y` of logarithmic adic spaces is *strict* if `X.logStructure` satisfies
the universal property of the pullback logarithmic structure `f^* ℳ_Y`. -/
def Hom.IsStrict {X Y : LogAdicSpace.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (N : X.toAdicSpace.LogStructure)
    (ψ : Y.logStructure.monoid.obj ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).obj N.monoid.obj),
    ψ ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map N.α =
      Y.logStructure.α ≫ AdicSpace.structureMonoidMap f.base →
    ∃! h : X.logStructure.monoid.obj ⟶ N.monoid.obj,
      h ≫ N.α = X.logStructure.α ∧
        f.logMap ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map h = ψ

/-- Definitional unfolding of `LogAdicSpace.Hom.IsStrict`. -/
theorem Hom.isStrict_def {X Y : LogAdicSpace.{u}} (f : X ⟶ Y) :
    f.IsStrict =
      ∀ (N : X.toAdicSpace.LogStructure)
        (ψ : Y.logStructure.monoid.obj ⟶
          (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).obj N.monoid.obj),
        ψ ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map N.α =
          Y.logStructure.α ≫ AdicSpace.structureMonoidMap f.base →
        ∃! h : X.logStructure.monoid.obj ⟶ N.monoid.obj,
          h ≫ N.α = X.logStructure.α ∧
            f.logMap ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map h = ψ :=
  rfl

/-- Unfolding characterization of `LogAdicSpace.Hom.IsStrict`. -/
theorem Hom.isStrict_iff {X Y : LogAdicSpace.{u}} (f : X ⟶ Y) :
    f.IsStrict ↔
      ∀ (N : X.toAdicSpace.LogStructure)
        (ψ : Y.logStructure.monoid.obj ⟶
          (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).obj N.monoid.obj),
        ψ ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map N.α =
          Y.logStructure.α ≫ AdicSpace.structureMonoidMap f.base →
        ∃! h : X.logStructure.monoid.obj ⟶ N.monoid.obj,
          h ≫ N.α = X.logStructure.α ∧
            f.logMap ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map h = ψ :=
  Iff.rfl

/-- Every identity morphism in `LogAdicSpace` is strict. -/
theorem Hom.isStrict_id (X : LogAdicSpace.{u}) : (𝟙 X : X ⟶ X).IsStrict := by
  intro N ψ hψ
  refine ⟨ψ, ⟨?_, ?_⟩, fun h' ⟨_, hh'⟩ ↦ ?_⟩
  · ext U s
    exact (natTrans_congr_app_apply hψ U s).trans
      (natTrans_congr_app_apply (AdicSpace.structureMonoidMap_id X.toAdicSpace) U
        ((X.logStructure.α.app U).hom s))
  · ext U s; rfl
  · ext U s; exact natTrans_congr_app_apply hh' U s

/-- Compositions of strict morphisms of logarithmic adic spaces are strict. -/
theorem Hom.IsStrict.comp {X Y Z : LogAdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f.IsStrict) (hg : g.IsStrict) : (f ≫ g).IsStrict := by
  intro N ψ hψ
  let fN : Y.toAdicSpace.LogStructure := AdicSpace.LogStructure.directImage f.base N
  let ψ' : Z.logStructure.monoid.obj ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} g.base.hom.base).obj fN.monoid.obj :=
    { app := fun U ↦ CommMonCat.ofHom
        { toFun := fun (s : Z.monoidPresheaf.obj U) ↦
            ⟨((ψ.app U s : N.monoid.obj.obj _),
              (AdicSpace.structureMonoidMap g.base).app U ((Z.logStructure.α.app U).hom s)),
              (natTrans_congr_app_apply hψ U s).trans
                (natTrans_congr_app_apply (AdicSpace.structureMonoidMap_comp f.base g.base) U
                  ((Z.logStructure.α.app U).hom s))⟩
          map_one' := Subtype.ext (Prod.ext (map_one _) (by dsimp; rw [map_one, map_one]))
          map_mul' := fun a b ↦
            Subtype.ext (Prod.ext (map_mul _ _ _) (by dsimp; rw [map_mul, map_mul])) }
      naturality := fun U V e ↦ by
        apply CommMonCat.hom_ext; apply MonoidHom.ext; intro s
        apply Subtype.ext; apply Prod.ext
        · exact ConcreteCategory.congr_hom (ψ.naturality e) s
        · have h1 := ConcreteCategory.congr_hom (Z.logStructure.α.naturality e) s
          have h2 := ConcreteCategory.congr_hom ((AdicSpace.structureMonoidMap g.base).naturality e)
            ((Z.logStructure.α.app U).hom s)
          exact (congrArg ((AdicSpace.structureMonoidMap g.base).app V).hom h1).trans h2 }
  obtain ⟨k, ⟨hkα, hkg⟩, hk_uniq⟩ := hg fN ψ' (by ext U s; rfl)
  let k₁ : Y.logStructure.monoid.obj ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).obj N.monoid.obj :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun (s : Y.monoidPresheaf.obj V) ↦ (k.app V s).1.1
          map_one' := congrArg (fun p ↦ p.1.1) (map_one (k.app V).hom)
          map_mul' := fun a b ↦ congrArg (fun p ↦ p.1.1) (map_mul (k.app V).hom a b) }
      naturality := fun _ _ e ↦ by
        apply CommMonCat.hom_ext; ext s
        exact congrArg (fun p ↦ p.1.1) (ConcreteCategory.congr_hom (k.naturality e) s) }
  have hk₁ : k₁ ≫ (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map N.α =
      Y.logStructure.α ≫ AdicSpace.structureMonoidMap f.base := by
    ext V s
    exact (k.app V s).2.trans
      (congrArg ((AdicSpace.structureMonoidMap f.base).app V).hom
        (natTrans_congr_app_apply hkα V s))
  obtain ⟨h, ⟨hhα, hhf⟩, hh_uniq⟩ := hf N k₁ hk₁
  refine ⟨h, ⟨hhα, ?_⟩, fun h' ⟨hh'α, hh'fg⟩ ↦ ?_⟩
  · ext U s
    exact (natTrans_congr_app_apply hhf (op ((Opens.map g.base.hom.base).obj U.unop))
        (g.logMap.app U s)).trans
      (congrArg (fun p ↦ p.1.1) (natTrans_congr_app_apply hkg U s))
  · let k' : Y.logStructure.monoid.obj ⟶ fN.monoid.obj :=
      { app := fun V ↦ CommMonCat.ofHom
          { toFun := fun (s : Y.monoidPresheaf.obj V) ↦ ⟨((f.logMap ≫
              (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map h').app V s,
              (Y.logStructure.α.app V).hom s),
              (natTrans_congr_app_apply hh'α (op ((Opens.map f.base.hom.base).obj V.unop))
                (f.logMap.app V s)).trans (natTrans_congr_app_apply f.comm V s)⟩
            map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
            map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _)) }
        naturality := fun _ _ e ↦ by
          apply CommMonCat.hom_ext; ext s
          exact Subtype.ext (Prod.ext
            (ConcreteCategory.congr_hom ((f.logMap ≫
              (TopCat.Presheaf.pushforward CommMonCat.{u} f.base.hom.base).map h').naturality e) s)
            (ConcreteCategory.congr_hom (Y.logStructure.α.naturality e) s)) }
    have hk'eq : k' = k := hk_uniq k' ⟨by ext V s; rfl, by
      apply NatTrans.ext; funext U; apply CommMonCat.hom_ext; ext s
      exact Subtype.ext (Prod.ext (natTrans_congr_app_apply hh'fg U s)
        (natTrans_congr_app_apply g.comm U s))⟩
    refine hh_uniq h' ⟨hh'α, ?_⟩
    ext V s
    exact congrArg (fun p ↦ p.1.1) (natTrans_congr_app_apply hk'eq V s)

/-- Every isomorphism of logarithmic adic spaces is strict. -/
theorem Hom.IsStrict.of_isIso {X Y : LogAdicSpace.{u}} (f : X ⟶ Y) [IsIso f] : f.IsStrict := by
  intro N ψ hψ
  let e : X ≅ Y := asIso f
  let g : Y ⟶ X := e.inv
  have hfg : f ≫ g = 𝟙 X := e.hom_inv_id
  have hgf : g ≫ f = 𝟙 Y := e.inv_hom_id
  have hfg_base : f.base ≫ g.base = 𝟙 X.toAdicSpace := congrArg Hom.base hfg
  have hfg_top : g.base.hom.base ∘ f.base.hom.base = _root_.id :=
    congrArg (fun k : X.toTopCat ⟶ X.toTopCat ↦ ⇑k)
      (congrArg (fun k : X.toAdicSpace ⟶ X.toAdicSpace ↦ k.hom.base) hfg_base)
  have hgf_top : f.base.hom.base ∘ g.base.hom.base = _root_.id :=
    congrArg (fun k : Y.toTopCat ⟶ Y.toTopCat ↦ ⇑k)
      (congrArg (fun k : Y.toAdicSpace ⟶ Y.toAdicSpace ↦ k.hom.base) (congrArg Hom.base hgf))
  have hopX : ∀ U : Opens X.toTopCat,
      U = (Opens.map f.base.hom.base).obj ((Opens.map g.base.hom.base).obj U) := fun U ↦ by
    ext x; exact iff_of_eq (congrArg (· ∈ U) (congrFun hfg_top x)).symm
  have hopY : ∀ V : Opens Y.toTopCat,
      V = (Opens.map g.base.hom.base).obj ((Opens.map f.base.hom.base).obj V) := fun V ↦ by
    ext y; exact iff_of_eq (congrArg (· ∈ V) (congrFun hgf_top y)).symm
  have hlog_fg : ∀ (U : (Opens X.toTopCat)ᵒᵖ) (s : X.monoidPresheaf.obj U),
      X.monoidPresheaf.map (eqToHom (hopX U.unop)).op
        (f.logMap.app (op ((Opens.map g.base.hom.base).obj U.unop)) (g.logMap.app U s)) = s := by
    intro U s
    have haux : ∀ {a : X ⟶ X} (ha : a = 𝟙 X)
        (hU : U.unop = (Opens.map a.base.hom.base).obj U.unop),
        X.monoidPresheaf.map (eqToHom hU).op (a.logMap.app U s) = s := by
      intro a ha hU; subst ha
      have heq : (eqToHom hU).op = 𝟙 U := rfl
      rw [heq]
      exact ConcreteCategory.congr_hom (X.monoidPresheaf.map_id U) s
    exact haux hfg (hopX U.unop)
  have hlog_gf : ∀ (V : (Opens Y.toTopCat)ᵒᵖ) (s : Y.monoidPresheaf.obj V),
      Y.monoidPresheaf.map (eqToHom (hopY V.unop)).op
        (g.logMap.app (op ((Opens.map f.base.hom.base).obj V.unop)) (f.logMap.app V s)) = s := by
    intro V s
    have haux : ∀ {a : Y ⟶ Y} (ha : a = 𝟙 Y)
        (hV : V.unop = (Opens.map a.base.hom.base).obj V.unop),
        Y.monoidPresheaf.map (eqToHom hV).op (a.logMap.app V s) = s := by
      intro a ha hV; subst ha
      have heq : (eqToHom hV).op = 𝟙 V := rfl
      rw [heq]
      exact ConcreteCategory.congr_hom (Y.monoidPresheaf.map_id V) s
    exact haux hgf (hopY V.unop)
  have hsm_fg : ∀ (U : (Opens X.toTopCat)ᵒᵖ) (s : X.toAdicSpace.structureMonoidPresheaf.obj U),
      X.toAdicSpace.structureMonoidPresheaf.map (eqToHom (hopX U.unop)).op
        (((AdicSpace.structureMonoidMap f.base).app (op ((Opens.map g.base.hom.base).obj U.unop)))
          (((AdicSpace.structureMonoidMap g.base).app U) s)) = s := by
    intro U s
    have haux : ∀ {a : X.toAdicSpace ⟶ X.toAdicSpace} (ha : a = 𝟙 X.toAdicSpace)
        (hU : U.unop = (Opens.map a.hom.base).obj U.unop),
        X.toAdicSpace.structureMonoidPresheaf.map (eqToHom hU).op
          ((AdicSpace.structureMonoidMap a).app U s) = s := by
      intro a ha hU; subst ha
      have heq : (eqToHom hU).op = 𝟙 U := rfl
      rw [heq]
      have hid := ConcreteCategory.congr_hom
        (X.toAdicSpace.structureMonoidPresheaf.map_id U) s
      change (X.toAdicSpace.structureMonoidPresheaf.map (𝟙 U))
        ((AdicSpace.structureMonoidMap (𝟙 X.toAdicSpace)).app U s) = s
      rw [AdicSpace.structureMonoidMap_id]
      exact hid
    have hcomp := natTrans_congr_app_apply (AdicSpace.structureMonoidMap_comp f.base g.base) U s
    exact (congrArg (X.toAdicSpace.structureMonoidPresheaf.map (eqToHom (hopX U.unop)).op)
      hcomp.symm).trans (haux hfg_base (hopX U.unop))
  let h : X.logStructure.monoid.obj ⟶ N.monoid.obj :=
    { app := fun U ↦ g.logMap.app U ≫ ψ.app (op ((Opens.map g.base.hom.base).obj U.unop)) ≫
        N.monoid.obj.map (eqToHom (hopX U.unop)).op
      naturality := fun U V i ↦ by
        rw [Category.assoc, Category.assoc, ← Category.assoc (X.monoidPresheaf.map i),
          g.logMap.naturality i, Category.assoc]
        congr 1
        rw [← Category.assoc]
        have hnatψ : ((TopCat.Presheaf.pushforward CommMonCat.{u} g.base.hom.base).obj
              Y.logStructure.monoid.obj).map i ≫
            ψ.app (op ((Opens.map g.base.hom.base).obj V.unop)) =
            ψ.app (op ((Opens.map g.base.hom.base).obj U.unop)) ≫
            N.monoid.obj.map ((Opens.map f.base.hom.base).map
              ((Opens.map g.base.hom.base).map i.unop)).op :=
          ψ.naturality ((Opens.map g.base.hom.base).map i.unop).op
        rw [hnatψ, Category.assoc]
        congr 1
        rw [← N.monoid.obj.map_comp, ← N.monoid.obj.map_comp]
        exact congrArg (N.monoid.obj.map) (Subsingleton.elim _ _) }
  refine ⟨h, ⟨?_, ?_⟩, fun h' ⟨_, hh'f⟩ ↦ ?_⟩
  · ext U s
    have hnatN := ConcreteCategory.congr_hom (N.α.naturality (eqToHom (hopX U.unop)).op)
      (ψ.app (op ((Opens.map g.base.hom.base).obj U.unop)) (g.logMap.app U s))
    have h1 := natTrans_congr_app_apply hψ (op ((Opens.map g.base.hom.base).obj U.unop))
      (g.logMap.app U s)
    have h2 := natTrans_congr_app_apply g.comm U s
    exact hnatN.trans ((congrArg (X.toAdicSpace.structureMonoidPresheaf.map
      (eqToHom (hopX U.unop)).op) (h1.trans (congrArg ((AdicSpace.structureMonoidMap f.base).app
      _).hom h2))).trans (hsm_fg U ((X.logStructure.α.app U).hom s)))
  · ext V s
    have hnatψ := ConcreteCategory.congr_hom (ψ.naturality (eqToHom (hopY V.unop)).op)
      (g.logMap.app (op ((Opens.map f.base.hom.base).obj V.unop)) (f.logMap.app V s))
    exact (congrArg (fun k ↦ N.monoid.obj.map k _) (Subsingleton.elim _ _)).trans
      (hnatψ.symm.trans (congrArg (ψ.app V) (hlog_gf V s)))
  · ext U s
    have h1 := hlog_fg U s
    have hnath := ConcreteCategory.congr_hom (h'.naturality (eqToHom (hopX U.unop)).op)
      (f.logMap.app (op ((Opens.map g.base.hom.base).obj U.unop)) (g.logMap.app U s))
    have h2 := natTrans_congr_app_apply hh'f (op ((Opens.map g.base.hom.base).obj U.unop))
      (g.logMap.app U s)
    exact (congrArg (h'.app U) h1.symm).trans
      (hnath.trans (congrArg (N.monoid.obj.map (eqToHom (hopX U.unop)).op) h2))

/-- **Non-strictness witness**: on any nonempty adic space `X`, `toTrivial (ofFull X)` is not
strict, because `0 ∈ 𝒪_X(⊤)` cannot map to a unit in `𝒪_X(⊤)ˣ`. -/
theorem Hom.not_isStrict_toTrivial_ofFull {X : AdicSpace.{u}} (hx : Nonempty X.obj) :
    ¬ (toTrivial (ofFull X)).IsStrict := by
  intro hstrict
  obtain ⟨x⟩ := hx
  let ψ : (ofTrivial X).monoidPresheaf ⟶
      (TopCat.Presheaf.pushforward CommMonCat.{u} (toTrivial (ofFull X)).base.hom.base).obj
        (AdicSpace.LogStructure.trivial X).monoid.obj := 𝟙 _
  have hcomm : ψ ≫ (TopCat.Presheaf.pushforward CommMonCat.{u}
        (toTrivial (ofFull X)).base.hom.base).map (AdicSpace.LogStructure.trivial X).α =
      (ofTrivial X).logStructure.α ≫ AdicSpace.structureMonoidMap (toTrivial (ofFull X)).base := by
    ext U (s : (X.structureMonoidPresheaf.obj (op U))ˣ)
    exact (natTrans_congr_app_apply (AdicSpace.structureMonoidMap_id X) (op U) s.1).symm
  obtain ⟨h, ⟨hhα, _⟩, _⟩ := hstrict (AdicSpace.LogStructure.trivial X) ψ hcomm
  let z : (ofFull X).monoidPresheaf.obj (op ⊤) :=
    (0 : X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤))
  have h0 : ((AdicSpace.LogStructure.trivial X).α.app (op ⊤)).hom (h.app (op ⊤) z) = z :=
    natTrans_congr_app_apply hhα (op ⊤) z
  have hunit0 : IsUnit (0 : X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤)) := by
    change IsUnit z; rw [← h0]
    exact ((h.app (op ⊤) z : (X.structureMonoidPresheaf.obj (op ⊤))ˣ)).isUnit
  have hgerm := hunit0.map
    (X.obj.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom.toMonoidHom
  rw [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_zero] at hgerm
  exact not_isUnit_zero hgerm

/-! ### 3. Logarithmic Ideals, Invertibility, and Categorical Log Blow-Ups -/

/-- A *logarithmic ideal* `J` on `X`: a presheaf of monoid ideals `J(U) ⊆ ℳ_X(U)`. -/
@[ext]
structure LogIdeal (X : LogAdicSpace.{u}) where
  /-- The underlying subset `J(U) ⊆ ℳ_X(U)` on each open `U ⊆ X`. -/
  ideal : ∀ U : Opens X.toTopCat, Set (X.monoidPresheaf.obj (op U))
  /-- Each `J(U)` is a monoid ideal of `ℳ_X(U)`. -/
  isMonoidIdeal : ∀ U : Opens X.toTopCat, Monoid.IsMonoidIdeal (ideal U)
  /-- Stability of `J` under restriction along open inclusions `V ≤ U`. -/
  map_mem : ∀ {U V : Opens X.toTopCat} (h : V ≤ U) {s : X.monoidPresheaf.obj (op U)},
    s ∈ ideal U → X.monoidPresheaf.map (homOfLE h).op s ∈ ideal V

namespace LogIdeal

variable {X Y Z : LogAdicSpace.{u}}

/-- The unit logarithmic ideal `ℳ_X` containing every section on every open. -/
def unit (X : LogAdicSpace.{u}) : LogIdeal X where
  ideal _ := Set.univ
  isMonoidIdeal _ := Monoid.isMonoidIdeal_univ
  map_mem {_ _} _ {_} _ := Set.mem_univ _

@[simp]
theorem mem_unit (X : LogAdicSpace.{u}) (U : Opens X.toTopCat)
    (s : X.monoidPresheaf.obj (op U)) : s ∈ (unit X).ideal U := Set.mem_univ s

/-- The empty logarithmic ideal `∅ ⊆ ℳ_X`. -/
def empty (X : LogAdicSpace.{u}) : LogIdeal X where
  ideal _ := ∅
  isMonoidIdeal _ := Monoid.isMonoidIdeal_empty
  map_mem {_ _} _ {_} hs := False.elim hs

@[simp]
theorem notMem_empty (X : LogAdicSpace.{u}) (U : Opens X.toTopCat)
    (s : X.monoidPresheaf.obj (op U)) : s ∉ (empty X).ideal U := Set.notMem_empty s

/-- The pullback `f^* J` of a logarithmic ideal `J` on `X` along a morphism `f : Y ⟶ X`. -/
def pullback (J : LogIdeal X) (f : Y ⟶ X) : LogIdeal Y where
  ideal V := {t : Y.monoidPresheaf.obj (op V) |
    ∃ (U : Opens X.toTopCat) (hVU : V ≤ (Opens.map f.base.hom.base).obj U)
      (s : X.monoidPresheaf.obj (op U)), s ∈ J.ideal U ∧
      ∃ m : Y.monoidPresheaf.obj (op V),
        t = m * Y.monoidPresheaf.map (homOfLE hVU).op (f.logMap.app (op U) s)}
  isMonoidIdeal V := by
    rintro m' _ ⟨U, hVU, s, hs, m, rfl⟩
    exact ⟨U, hVU, s, hs, m' * m, (mul_assoc m' m _).symm⟩
  map_mem {_ _} hV {_} := by
    rintro ⟨U, hVU, s, hs, m, rfl⟩
    refine ⟨U, hV.trans hVU, s, hs, Y.monoidPresheaf.map (homOfLE hV).op m, ?_⟩
    rw [map_mul]; congr 1
    change (Y.monoidPresheaf.map (homOfLE hVU).op ≫ Y.monoidPresheaf.map (homOfLE hV).op) _ = _
    rw [← Y.monoidPresheaf.map_comp]; rfl

@[simp]
theorem mem_pullback_iff (J : LogIdeal X) (f : Y ⟶ X) (V : Opens Y.toTopCat)
    (t : Y.monoidPresheaf.obj (op V)) :
    t ∈ (J.pullback f).ideal V ↔
      ∃ (U : Opens X.toTopCat) (hVU : V ≤ (Opens.map f.base.hom.base).obj U)
        (s : X.monoidPresheaf.obj (op U)), s ∈ J.ideal U ∧
        ∃ m : Y.monoidPresheaf.obj (op V),
          t = m * Y.monoidPresheaf.map (homOfLE hVU).op (f.logMap.app (op U) s) := Iff.rfl

/-- Pullback of logarithmic ideals along `𝟙 X` is the identity. -/
@[simp]
theorem pullback_id (J : LogIdeal X) : J.pullback (𝟙 X) = J := by
  ext V t; simp only [mem_pullback_iff]
  constructor
  · rintro ⟨U, hVU, s, hs, m, rfl⟩; exact J.isMonoidIdeal V m (J.map_mem hVU hs)
  · intro ht; refine ⟨V, le_rfl, t, ht, 1, ?_⟩
    rw [one_mul]; exact (ConcreteCategory.congr_hom (X.monoidPresheaf.map_id (op V)) t).symm

/-- Contravariant functoriality of pullback: `(J.pullback g).pullback h = J.pullback (h ≫ g)`. -/
theorem pullback_comp (J : LogIdeal Z) (h : X ⟶ Y) (g : Y ⟶ Z) :
    (J.pullback g).pullback h = J.pullback (h ≫ g) := by
  ext W t; simp only [mem_pullback_iff]
  constructor
  · rintro ⟨V, hWV, r, ⟨U, hVU, s, hs, m₂, rfl⟩, m₁, rfl⟩
    have hWU : W ≤ (Opens.map (h ≫ g).base.hom.base).obj U :=
      hWV.trans ((Opens.map h.base.hom.base).monotone hVU)
    refine ⟨U, hWU, s, hs,
      m₁ * X.monoidPresheaf.map (homOfLE hWV).op (h.logMap.app (op V) m₂), ?_⟩
    rw [map_mul, map_mul, ← mul_assoc]; congr 1
    have hnat : h.logMap.app (op V) (Y.monoidPresheaf.map (homOfLE hVU).op
        (g.logMap.app (op U) s)) =
        X.monoidPresheaf.map ((Opens.map h.base.hom.base).map (homOfLE hVU)).op
          ((h ≫ g).logMap.app (op U) s) :=
      ConcreteCategory.congr_hom (h.logMap.naturality (homOfLE hVU).op) (g.logMap.app (op U) s)
    rw [hnat]
    change (X.monoidPresheaf.map ((Opens.map h.base.hom.base).map (homOfLE hVU)).op ≫
      X.monoidPresheaf.map (homOfLE hWV).op) ((h ≫ g).logMap.app (op U) s) = _
    rw [← X.monoidPresheaf.map_comp]; rfl
  · rintro ⟨U, hWU, s, hs, m, rfl⟩
    let V : Opens Y.toTopCat := (Opens.map g.base.hom.base).obj U
    refine ⟨V, hWU, g.logMap.app (op U) s, ⟨U, le_rfl, s, hs, 1, ?_⟩, m, rfl⟩
    rw [one_mul]
    exact (ConcreteCategory.congr_hom (Y.monoidPresheaf.map_id (op V))
      (g.logMap.app (op U) s)).symm

@[simp]
theorem pullback_unit (f : Y ⟶ X) : (unit X).pullback f = unit Y := by
  ext V t; simp only [mem_pullback_iff, mem_unit, iff_true, true_and]
  exact ⟨⊤, le_top, 1, t, by rw [map_one, map_one, mul_one]⟩

@[simp]
theorem pullback_empty (f : Y ⟶ X) : (empty X).pullback f = empty Y := by ext V t; simp

/-- A logarithmic ideal `J` on `X` is *invertible* (locally principal) if every `x ∈ X` has an
open neighborhood `U` and a section `a ∈ ℳ_X(U)` generating `J(V)` on every open `V ≤ U`. -/
def IsInvertible (J : LogIdeal X) : Prop :=
  ∀ x : X, ∃ (U : Opens X.toTopCat), x ∈ U ∧
    ∃ a : X.monoidPresheaf.obj (op U),
      ∀ (V : Opens X.toTopCat) (hVU : V ≤ U),
        J.ideal V = Monoid.monoidIdealSpan {X.monoidPresheaf.map (homOfLE hVU).op a}

/-- Definitional unfolding of `LogAdicSpace.LogIdeal.IsInvertible`. -/
theorem isInvertible_def (J : LogIdeal X) :
    J.IsInvertible =
      ∀ x : X, ∃ (U : Opens X.toTopCat), x ∈ U ∧
        ∃ a : X.monoidPresheaf.obj (op U),
          ∀ (V : Opens X.toTopCat) (hVU : V ≤ U),
            J.ideal V = Monoid.monoidIdealSpan {X.monoidPresheaf.map (homOfLE hVU).op a} := rfl

/-- Unfolding characterization of `LogAdicSpace.LogIdeal.IsInvertible`. -/
theorem isInvertible_iff (J : LogIdeal X) :
    J.IsInvertible ↔
      ∀ x : X, ∃ (U : Opens X.toTopCat), x ∈ U ∧
        ∃ a : X.monoidPresheaf.obj (op U),
          ∀ (V : Opens X.toTopCat) (hVU : V ≤ U),
            J.ideal V = Monoid.monoidIdealSpan {X.monoidPresheaf.map (homOfLE hVU).op a} := Iff.rfl

/-- Open-cover characterization of `LogAdicSpace.LogIdeal.IsInvertible`. -/
theorem isInvertible_iff_exists_openCover (J : LogIdeal X) :
    J.IsInvertible ↔
      ∃ (ι : Type u) (U : ι → Opens X.toTopCat), iSup U = ⊤ ∧
        ∀ i, ∃ a : X.monoidPresheaf.obj (op (U i)),
          ∀ (V : Opens X.toTopCat) (hVU : V ≤ U i),
            J.ideal V = Monoid.monoidIdealSpan {X.monoidPresheaf.map (homOfLE hVU).op a} := by
  constructor
  · intro h; choose U hxU ha using h
    exact ⟨X, U, eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩, ha⟩
  · rintro ⟨ι, U, hcov, ha⟩ x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x)
    exact ⟨U i, hxi, ha i⟩

/-- Pullback along any morphism of logarithmic adic spaces preserves invertibility. -/
theorem IsInvertible.pullback {J : LogIdeal X} (hJ : J.IsInvertible) (f : Y ⟶ X) :
    (J.pullback f).IsInvertible := by
  intro y
  obtain ⟨U, hxU, a, ha⟩ := hJ (f.base.hom.base y)
  refine ⟨(Opens.map f.base.hom.base).obj U, hxU, f.logMap.app (op U) a, fun V hVU ↦ ?_⟩
  ext t; constructor
  · rintro ⟨U₁, hVU₁, s, hs, m, rfl⟩
    let U' : Opens X.toTopCat := U₁ ⊓ U
    have hs' := J.map_mem (inf_le_left : U' ≤ U₁) hs
    rw [ha U' inf_le_right, Monoid.mem_monoidIdealSpan_iff] at hs'
    obtain ⟨c, g, hg, hcg⟩ := hs'; rw [Set.mem_singleton_iff] at hg; subst hg
    have hVU' : V ≤ (Opens.map f.base.hom.base).obj U' := le_inf hVU₁ hVU
    have hres : ∀ {W : Opens X.toTopCat} (hU'W : U' ≤ W)
        (hVW : V ≤ (Opens.map f.base.hom.base).obj W) (r : X.monoidPresheaf.obj (op W)),
        Y.monoidPresheaf.map (homOfLE hVW).op (f.logMap.app (op W) r) =
          Y.monoidPresheaf.map (homOfLE hVU').op (f.logMap.app (op U')
            (X.monoidPresheaf.map (homOfLE hU'W).op r)) := fun {W} hU'W hVW r ↦ by
      have hnat : f.logMap.app (op U') (X.monoidPresheaf.map (homOfLE hU'W).op r) =
          Y.monoidPresheaf.map ((Opens.map f.base.hom.base).map (homOfLE hU'W)).op
            (f.logMap.app (op W) r) :=
        ConcreteCategory.congr_hom (f.logMap.naturality (homOfLE hU'W).op) r
      rw [hnat]
      change _ = (Y.monoidPresheaf.map ((Opens.map f.base.hom.base).map (homOfLE hU'W)).op ≫
        Y.monoidPresheaf.map (homOfLE hVU').op) (f.logMap.app (op W) r)
      rw [← Y.monoidPresheaf.map_comp]; rfl
    rw [Monoid.mem_monoidIdealSpan_iff]
    refine ⟨m * Y.monoidPresheaf.map (homOfLE hVU').op (f.logMap.app (op U') c),
      Y.monoidPresheaf.map (homOfLE hVU).op (f.logMap.app (op U) a), rfl, ?_⟩
    rw [hres inf_le_left hVU₁ s, hcg, map_mul, map_mul, ← mul_assoc, hres inf_le_right hVU a]
  · rw [Monoid.mem_monoidIdealSpan_iff]; rintro ⟨m, _, rfl, rfl⟩
    have haU : a ∈ J.ideal U := by
      rw [ha U le_rfl, Monoid.mem_monoidIdealSpan_iff]
      refine ⟨1, X.monoidPresheaf.map (homOfLE le_rfl).op a, rfl, ?_⟩
      rw [one_mul]; exact (ConcreteCategory.congr_hom (X.monoidPresheaf.map_id (op U)) a).symm
    exact ⟨U, hVU, a, haU, m, rfl⟩

/-- The unit logarithmic ideal is always invertible. -/
theorem isInvertible_unit (X : LogAdicSpace.{u}) : (unit X).IsInvertible := by
  intro x; refine ⟨⊤, Opens.mem_top x, 1, fun V _ ↦ ?_⟩
  ext t; simp only [mem_unit, Monoid.mem_monoidIdealSpan_iff, Set.mem_singleton_iff, true_iff]
  exact ⟨t, 1, (map_one _).symm, (mul_one t).symm⟩

/-- On an adic space with trivial log structure, every locally nonempty log ideal is invertible. -/
theorem isInvertible_of_trivial_of_locallyNonempty {A : AdicSpace.{u}}
    {J : LogIdeal (ofTrivial A)}
    (hJ : ∀ x : ofTrivial A, ∃ U : Opens (ofTrivial A).toTopCat, x ∈ U ∧ (J.ideal U).Nonempty) :
    J.IsInvertible := by
  intro x; obtain ⟨U, hxU, a, ha⟩ := hJ x
  refine ⟨U, hxU, a, fun V hVU ↦ ?_⟩
  have haV := J.map_mem hVU ha
  let aV : (A.structureMonoidPresheaf.obj (op V))ˣ :=
    (ofTrivial A).monoidPresheaf.map (homOfLE hVU).op a
  ext t
  rw [Monoid.mem_monoidIdealSpan_iff]
  constructor
  · intro _
    let t' : (A.structureMonoidPresheaf.obj (op V))ˣ := t
    exact ⟨t' * aV⁻¹, aV, Set.mem_singleton _, (inv_mul_cancel_right t' aV).symm⟩
  · rintro ⟨m, _, hm, rfl⟩; rw [Set.mem_singleton_iff] at hm; subst hm
    exact J.isMonoidIdeal V m haV

/-- On an adic space with trivial log structure, every globally nonempty log ideal is invertible. -/
theorem isInvertible_of_trivial_of_nonempty {A : AdicSpace.{u}} {J : LogIdeal (ofTrivial A)}
    (hJ : (J.ideal ⊤).Nonempty) : J.IsInvertible :=
  isInvertible_of_trivial_of_locallyNonempty fun x ↦ ⟨⊤, Opens.mem_top x, hJ⟩

/-- On any nonempty logarithmic adic space, the empty logarithmic ideal is not invertible. -/
theorem not_isInvertible_empty_of_nonempty {X : LogAdicSpace.{u}} (hx : Nonempty X) :
    ¬ (empty X).IsInvertible := by
  intro h; obtain ⟨x⟩ := hx; obtain ⟨U, _, a, ha⟩ := h x
  have hmem : X.monoidPresheaf.map (homOfLE (le_rfl : U ≤ U)).op a ∈ (empty X).ideal U := by
    rw [ha U le_rfl]; exact Monoid.subset_monoidIdealSpan _ rfl
  exact notMem_empty X U _ hmem

end LogIdeal

/-- A morphism `f : Y ⟶ X` is a *logarithmic blow-up* of `J` on `X` if `f^* J` is invertible and
`f` is terminal among morphisms `h : Z ⟶ X` making `h^* J` invertible. -/
def IsLogBlowup {Y X : LogAdicSpace.{u}} (f : Y ⟶ X) (J : LogIdeal X) : Prop :=
  (J.pullback f).IsInvertible ∧
    ∀ (Z : LogAdicSpace.{u}) (h : Z ⟶ X), (J.pullback h).IsInvertible →
      ∃! g : Z ⟶ Y, g ≫ f = h

/-- Definitional unfolding of `LogAdicSpace.IsLogBlowup`. -/
theorem isLogBlowup_def {Y X : LogAdicSpace.{u}} (f : Y ⟶ X) (J : LogIdeal X) :
    IsLogBlowup f J =
      ((J.pullback f).IsInvertible ∧
        ∀ (Z : LogAdicSpace.{u}) (h : Z ⟶ X), (J.pullback h).IsInvertible →
          ∃! g : Z ⟶ Y, g ≫ f = h) := rfl

/-- Unfolding characterization of `LogAdicSpace.IsLogBlowup`. -/
theorem isLogBlowup_iff {Y X : LogAdicSpace.{u}} (f : Y ⟶ X) (J : LogIdeal X) :
    IsLogBlowup f J ↔
      (J.pullback f).IsInvertible ∧
        ∀ (Z : LogAdicSpace.{u}) (h : Z ⟶ X), (J.pullback h).IsInvertible →
          ∃! g : Z ⟶ Y, g ≫ f = h := Iff.rfl

/-- If `J` is invertible on `X`, then `𝟙 X` is a logarithmic blow-up of `J`. -/
theorem isLogBlowup_id_of_isInvertible {X : LogAdicSpace.{u}} {J : LogIdeal X}
    (hJ : J.IsInvertible) : IsLogBlowup (𝟙 X) J := by
  refine ⟨by rwa [LogIdeal.pullback_id], fun Z h _ ↦ ?_⟩
  exact ⟨h, Category.comp_id h, fun g hg ↦ by dsimp only at hg; rwa [Category.comp_id] at hg⟩

/-- `𝟙 X` is a logarithmic blow-up of `LogIdeal.unit X`. -/
theorem isLogBlowup_id_unit (X : LogAdicSpace.{u}) : IsLogBlowup (𝟙 X) (LogIdeal.unit X) :=
  isLogBlowup_id_of_isInvertible (LogIdeal.isInvertible_unit X)

namespace IsLogBlowup

variable {X Y Y₁ Y₂ X' Y' : LogAdicSpace.{u}} {J : LogIdeal X}

/-- The canonical isomorphism between two logarithmic blow-ups of the same logarithmic ideal. -/
noncomputable def isoOfIsLogBlowup {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X}
    (hf₁ : IsLogBlowup f₁ J) (hf₂ : IsLogBlowup f₂ J) : Y₁ ≅ Y₂ :=
  let h₁₂ := hf₂.2 Y₁ f₁ hf₁.1
  let h₂₁ := hf₁.2 Y₂ f₂ hf₂.1
  { hom := h₁₂.choose
    inv := h₂₁.choose
    hom_inv_id := by
      have huniq := (hf₁.2 Y₁ f₁ hf₁.1).choose_spec.2
      exact (huniq _ (by
          dsimp only; rw [Category.assoc, h₂₁.choose_spec.1, h₁₂.choose_spec.1])).trans
        (huniq (𝟙 Y₁) (Category.id_comp f₁)).symm
    inv_hom_id := by
      have huniq := (hf₂.2 Y₂ f₂ hf₂.1).choose_spec.2
      exact (huniq _ (by
          dsimp only; rw [Category.assoc, h₁₂.choose_spec.1, h₂₁.choose_spec.1])).trans
        (huniq (𝟙 Y₂) (Category.id_comp f₂)).symm }

@[simp]
theorem isoOfIsLogBlowup_hom_comp {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X}
    (hf₁ : IsLogBlowup f₁ J) (hf₂ : IsLogBlowup f₂ J) :
    (hf₁.isoOfIsLogBlowup hf₂).hom ≫ f₂ = f₁ := (hf₂.2 Y₁ f₁ hf₁.1).choose_spec.1

/-- **Uniqueness up to unique isomorphism**: any two log blow-ups of `J` are uniquely isomorphic
over `X`. -/
theorem unique_iso {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X}
    (hf₁ : IsLogBlowup f₁ J) (hf₂ : IsLogBlowup f₂ J) :
    ∃! e : Y₁ ≅ Y₂, e.hom ≫ f₂ = f₁ := by
  refine ⟨hf₁.isoOfIsLogBlowup hf₂, hf₁.isoOfIsLogBlowup_hom_comp hf₂, fun e he ↦ Iso.ext ?_⟩
  have huniq := (hf₂.2 Y₁ f₁ hf₁.1).choose_spec.2
  exact (huniq e.hom he).trans
    (huniq (hf₁.isoOfIsLogBlowup hf₂).hom (hf₁.isoOfIsLogBlowup_hom_comp hf₂)).symm

/-- **Monomorphicity**: every logarithmic blow-up `f : Y ⟶ X` is a monomorphism. -/
theorem mono {f : Y ⟶ X} (hf : IsLogBlowup f J) : Mono f := by
  refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
  have hinv : (J.pullback (g₁ ≫ f)).IsInvertible := by
    rw [← LogIdeal.pullback_comp]; exact hf.1.pullback g₁
  have huniq := (hf.2 Z (g₁ ≫ f) hinv).choose_spec.2
  exact (huniq g₁ rfl).trans (huniq g₂ hg.symm).symm

/-- If `J` is already invertible on `X`, then every logarithmic blow-up of `J` is an isomorphism. -/
theorem isIso_of_isInvertible {f : Y ⟶ X} (hf : IsLogBlowup f J) (hJ : J.IsInvertible) :
    IsIso f := by
  let e : Y ≅ X := hf.isoOfIsLogBlowup (isLogBlowup_id_of_isInvertible hJ)
  have he : e.hom = f := by
    simpa only [Category.comp_id] using
      hf.isoOfIsLogBlowup_hom_comp (isLogBlowup_id_of_isInvertible hJ)
  rw [← he]; exact e.isIso_hom

/-- **Base-change stability**: in a pullback square `IsPullback g' f' f g` in `LogAdicSpace`, if
`f : Y ⟶ X` is a log blow-up of `J`, then `f' : Y' ⟶ X'` is a log blow-up of `J.pullback g`. -/
theorem pullback {f : Y ⟶ X} {g : X' ⟶ X} {g' : Y' ⟶ Y} {f' : Y' ⟶ X'}
    (hp : IsPullback g' f' f g) (hf : IsLogBlowup f J) :
    IsLogBlowup f' (J.pullback g) := by
  constructor
  · rw [LogIdeal.pullback_comp, ← hp.w, ← LogIdeal.pullback_comp]; exact hf.1.pullback g'
  · intro Z h hh
    rw [LogIdeal.pullback_comp] at hh
    obtain ⟨k, hk, hk_uniq⟩ := hf.2 Z (h ≫ g) hh
    refine ⟨hp.lift k h hk, hp.lift_snd k h hk, fun u hu ↦ ?_⟩
    dsimp only at hu
    have huk : u ≫ g' = k := hk_uniq (u ≫ g') (by dsimp only; rw [Category.assoc, hp.w,
      ← Category.assoc, hu])
    exact hp.hom_ext (huk.trans (hp.lift_fst k h hk).symm) (hu.trans (hp.lift_snd k h hk).symm)

/-- Base-change stability for a flipped pullback square `IsPullback f' g' g f`. -/
theorem pullback_of_flip {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (hp : IsPullback f' g' g f) (hf : IsLogBlowup f J) :
    IsLogBlowup f' (J.pullback g) := hf.pullback hp.flip

end IsLogBlowup

/-- No morphism out of a nonempty logarithmic adic space is a log blow-up of `LogIdeal.empty X`. -/
theorem not_isLogBlowup_empty_of_nonempty {Y X : LogAdicSpace.{u}} (hy : Nonempty Y)
    (f : Y ⟶ X) : ¬ IsLogBlowup f (LogIdeal.empty X) := fun hf ↦
  LogIdeal.not_isInvertible_empty_of_nonempty hy
    (by simpa only [LogIdeal.pullback_empty] using hf.1)

/-! ### 4. Concrete `2`-Adic Witnesses -/

/-- The concrete affinoid adic space `Spa(ℚ_[2], ℚ_[2]°)` with pair of definition `(ℤ_[2], (2))`. -/
noncomputable def padicPointAdicSpace : AdicSpace.{0} :=
  ⟨ValuationSpectrum.presentationLimitPreAdicSpace
      (Huber.Padic.pairOfDefinition (p := 2))
      (Huber.powerBoundedSubring ℚ_[2])
      (fun _ ha ↦ Huber.mem_powerBoundedSubring.mp ha)
      (Huber.Padic.pairOfDefinition (p := 2)).le_powerBoundedSubring,
    ValuationSpectrum.isAdic_spa_powerBounded_of_normedField
      (Huber.Padic.pairOfDefinition (p := 2))⟩

/-- The underlying space of `Spa(ℚ_[2], ℚ_[2]°)` is nonempty. -/
theorem nonempty_padicPointAdicSpace : Nonempty padicPointAdicSpace.obj := by
  have hplus : Huber.IsRingOfIntegralElements (Huber.powerBoundedSubring ℚ_[2]) := by
    simpa only [Huber.Pair.powerBounded_plus] using
      (Huber.Pair.powerBounded ℚ_[2]).isRingOfIntegralElements
  have hne : (ValuationSpectrum.spa (Huber.powerBoundedSubring ℚ_[2])).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, ne_eq,
      ValuationSpectrum.spa_eq_empty_iff_subsingleton _ hplus]
    exact not_subsingleton ℚ_[2]
  obtain ⟨v, hv⟩ := hne; exact ⟨⟨v, hv⟩⟩

/-- `Spa(ℚ_[2], ℚ_[2]°)` equipped with its trivial logarithmic structure. -/
noncomputable def padicPoint : LogAdicSpace.{0} := ofTrivial padicPointAdicSpace

/-- `Spa(ℚ_[2], ℚ_[2]°)` equipped with its full logarithmic structure `𝒪_X ⟶ 𝒪_X`. -/
noncomputable def padicPointFull : LogAdicSpace.{0} := ofFull padicPointAdicSpace

/-- Positive witness: `LogIdeal.unit padicPoint` is invertible. -/
theorem isInvertible_unit_padicPoint : (LogIdeal.unit padicPoint).IsInvertible :=
  LogIdeal.isInvertible_unit padicPoint

/-- Negative witness: `LogIdeal.empty padicPoint` is not invertible. -/
theorem not_isInvertible_empty_padicPoint : ¬ (LogIdeal.empty padicPoint).IsInvertible :=
  LogIdeal.not_isInvertible_empty_of_nonempty nonempty_padicPointAdicSpace

/-- The type of logarithmic ideals on `padicPoint` is nontrivial (`empty ≠ unit`). -/
instance instNontrivialLogIdealPadicPoint : Nontrivial (LogIdeal padicPoint) :=
  ⟨⟨LogIdeal.empty padicPoint, LogIdeal.unit padicPoint, fun h ↦
    not_isInvertible_empty_padicPoint (h ▸ isInvertible_unit_padicPoint)⟩⟩

/-- Positive witness: `𝟙 padicPoint` is a logarithmic blow-up of `LogIdeal.unit padicPoint`. -/
theorem isLogBlowup_id_unit_padicPoint :
    IsLogBlowup (𝟙 padicPoint) (LogIdeal.unit padicPoint) :=
  isLogBlowup_id_unit padicPoint

/-- Negative witness: `𝟙 padicPoint` is not a logarithmic blow-up of `LogIdeal.empty padicPoint`. -/
theorem not_isLogBlowup_id_empty_padicPoint :
    ¬ IsLogBlowup (𝟙 padicPoint) (LogIdeal.empty padicPoint) :=
  not_isLogBlowup_empty_of_nonempty nonempty_padicPointAdicSpace (𝟙 padicPoint)

/-- Positive witness: the trivial locus of `trivial padicPointAdicSpace` is nonempty. -/
theorem trivialLocus_trivial_padicPoint_ne_empty :
    (AdicSpace.LogStructure.trivial padicPointAdicSpace).trivialLocus ≠ ∅ := by
  rw [AdicSpace.LogStructure.trivialLocus_trivial]
  obtain ⟨x⟩ := nonempty_padicPointAdicSpace
  exact Set.nonempty_iff_ne_empty.mp ⟨x, Set.mem_univ x⟩

/-- Negative witness: the trivial locus of `full padicPointAdicSpace` is empty. -/
theorem trivialLocus_full_padicPoint_eq_empty :
    (AdicSpace.LogStructure.full padicPointAdicSpace).trivialLocus = ∅ :=
  AdicSpace.LogStructure.trivialLocus_full padicPointAdicSpace

/-- Positive witness: `𝟙 padicPoint` is strict. -/
theorem isStrict_id_padicPoint : (𝟙 padicPoint : padicPoint ⟶ padicPoint).IsStrict :=
  Hom.isStrict_id padicPoint

/-- Negative witness: `toTrivial padicPointFull` is not strict. -/
theorem not_isStrict_toTrivial_padicPointFull : ¬ (toTrivial padicPointFull).IsStrict :=
  Hom.not_isStrict_toTrivial_ofFull nonempty_padicPointAdicSpace

end LogAdicSpace

end TauCeti
