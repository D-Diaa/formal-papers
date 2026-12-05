module

public import PaperLib.CategoryTheory.Galois.Basic
public import PaperLib.CategoryTheory.Galois.Restriction.Basic
public import Mathlib.CategoryTheory.Galois.Equivalence
public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.CategoryTheory.Galois.Connected

/-!
# The Categorical Galois Correspondence for Connected and Galois Objects

This module establishes Grothendieck's categorical Galois correspondence for a Galois category `C`
equipped with a fiber functor `F : C ⥤ FintypeCat.{w}` and an arbitrary fundamental group `G` of
`F` (`IsFundamentalGroup F G`), building on `PaperLib.CategoryTheory.Galois.Basic`,
`PaperLib.CategoryTheory.Galois.Restriction.Basic`, and `Mathlib.CategoryTheory.Skeletal`:

1. **Subgroup lattice transport, pointed connected objects, Galois objects, and Galois kernels**:
   canonical order isomorphisms `openSubgroupOrderIsoAut : OpenSubgroup G ≃o OpenSubgroup (Aut F)`
   and `openNormalSubgroupOrderIsoAut : OpenNormalSubgroup G ≃o OpenNormalSubgroup (Aut F)`,
   the category `PointedConnectedObject F`, the full subcategory `GaloisObject C`, and the open
   normal subgroup `galoisKernel F G A : OpenNormalSubgroup G`.
2. **Categorical Galois correspondence for pointed and unpointed connected objects**:
   the equivalence `functorToContActionOfIsFundamentalGroup F G : C ⥤ ContAction FintypeCat.{w} G`,
   thinness of `PointedConnectedObject F`, stabilizer-inclusion criteria for pointed morphisms and
   isomorphisms, open-subgroup realization `pointedConnectedObjectOfOpenSubgroup`, the canonical
   order isomorphism `pointedGaloisCorrespondence : ThinSkeleton (PointedConnectedObject F) ≃o
   OpenSubgroup G` (and dual `pointedGaloisCorrespondenceOp`), and conjugacy characterizations for
   unpointed connected objects.
3. **Normal Galois correspondence and automorphism group quotients**:
   normality characterization `isGalois_iff_normal_openStabilizer`, point-independence
   `openStabilizer_eq_galoisKernel`, kernel inclusion/equality criteria between Galois objects,
   the canonical order isomorphism `normalGaloisCorrespondence : ThinSkeleton (GaloisObject C) ≃o
   OpenNormalSubgroup G`, and the finite group isomorphism `quotientGaloisKernelMulEquivAutOp :
   G ⧸ (galoisKernel F G A).toSubgroup ≃* (Aut A)ᵐᵒᵖ` of order `GaloisCategory.degree A`.
4. **Domain-authentic `[Nontrivial]` $S_3$ witnesses**:
   non-normal point stabilizer on `stdPermThreeAction` at `(0 : Fin 3)` versus normal trivial
   Galois kernel on `regPermThreeAction` with quotient of order `6`.

## Main declarations

- `PreGaloisCategory.openSubgroupOrderIsoAut`,
  `PreGaloisCategory.openNormalSubgroupOrderIsoAut`
- `PreGaloisCategory.PointedConnectedObject`,
  `PreGaloisCategory.PointedGaloisObject.toPointedConnectedObject`,
  `PreGaloisCategory.GaloisObject`, `PreGaloisCategory.galoisKernel`
- `PreGaloisCategory.functorToContActionOfIsFundamentalGroup`,
  `PreGaloisCategory.PointedConnectedObject.nonempty_hom_iff_openStabilizer_le`,
  `PreGaloisCategory.PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq`,
  `PreGaloisCategory.pointedConnectedObjectOfOpenSubgroup`,
  `PreGaloisCategory.pointedGaloisCorrespondence`,
  `PreGaloisCategory.pointedGaloisCorrespondenceOp`,
  `PreGaloisCategory.nonempty_hom_iff_exists_openStabilizer_le_conj`,
  `PreGaloisCategory.nonempty_iso_iff_exists_openStabilizer_eq_conj`
- `ContAction.isGalois_of_normal_stabilizer`,
  `PreGaloisCategory.isGalois_iff_normal_openStabilizer`,
  `PreGaloisCategory.openStabilizer_eq_galoisKernel`,
  `PreGaloisCategory.nonempty_hom_iff_galoisKernel_le`,
  `PreGaloisCategory.nonempty_iso_iff_galoisKernel_eq`,
  `PreGaloisCategory.galoisObjectOfOpenNormalSubgroup`,
  `PreGaloisCategory.normalGaloisCorrespondence`,
  `PreGaloisCategory.quotientGaloisKernelMulEquivAutOp`,
  `PreGaloisCategory.card_quotientGaloisKernel_eq_degree`
- `GaloisCategory.not_normal_openStabilizer_stdPermThreeAction`,
  `GaloisCategory.galoisKernel_regPermThreeAction_toSubgroup_eq_bot`,
  `GaloisCategory.card_quotientGaloisKernel_regPermThreeAction`,
  `GaloisCategory.exists_nontrivial_galois_correspondence_witness`
-/

@[expose] public section

universe u₁ u₂ w

open CategoryTheory Limits PreGaloisCategory FintypeCatDiscrete

namespace ContAction
section NormalStabilizer

variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A connected object `Y` of `ContAction FintypeCat.{w} G` whose point stabilizer at `y : Y.obj.V`
is normal in `G` is a Galois object. -/
theorem isGalois_of_normal_stabilizer (Y : ContAction FintypeCat.{w} G) [IsConnected Y]
    (y : Y.obj.V) (hN : (MulAction.stabilizer G y).Normal) : IsGalois Y := by
  let N : OpenNormalSubgroup G :=
    ⟨⟨MulAction.stabilizer G y,
      have : ContinuousSMul G Y.obj.V := Y.property
      stabilizer_isOpen G y⟩, hN⟩
  have : IsGalois (ContAction.quotient.{w} N.toOpenSubgroup) :=
    ContAction.isGalois_quotient_of_normal N
  exact IsGalois.of_iso (ContAction.isoQuotientStabilizer Y y).symm

end NormalStabilizer
end ContAction

namespace CategoryTheory

attribute [local instance] isIsomorphicSetoid

namespace PreGaloisCategory

/-! ### 1. Open Subgroup Transport, Pointed Connected Objects, Galois Objects, and Kernels -/

section SubgroupOrderIsoAut

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
  (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]

/-- Order isomorphism `OpenSubgroup G ≃o OpenSubgroup (Aut F)` induced by
`toAutContinuousMulEquiv F G : G ≃ₜ* Aut F`. -/
noncomputable def openSubgroupOrderIsoAut : OpenSubgroup G ≃o OpenSubgroup (Aut F) where
  toFun U := U.comap (toAutContinuousMulEquiv F G).symm.toMonoidHom
    (toAutContinuousMulEquiv F G).symm.continuous
  invFun V := V.comap (toAutContinuousMulEquiv F G).toMonoidHom
    (toAutContinuousMulEquiv F G).continuous
  left_inv U := by
    ext g
    change (toAutContinuousMulEquiv F G).symm (toAutContinuousMulEquiv F G g) ∈ U ↔ g ∈ U
    rw [(toAutContinuousMulEquiv F G).symm_apply_apply]
  right_inv V := by
    ext σ
    change toAutContinuousMulEquiv F G ((toAutContinuousMulEquiv F G).symm σ) ∈ V ↔ σ ∈ V
    rw [(toAutContinuousMulEquiv F G).apply_symm_apply]
  map_rel_iff' {U₁ U₂} := by
    constructor
    · intro h g hg
      have hg₁ : (toAutContinuousMulEquiv F G).symm (toAutContinuousMulEquiv F G g) ∈ U₁ := by
        rwa [(toAutContinuousMulEquiv F G).symm_apply_apply]
      have hg₂ : (toAutContinuousMulEquiv F G).symm (toAutContinuousMulEquiv F G g) ∈ U₂ := h hg₁
      rwa [(toAutContinuousMulEquiv F G).symm_apply_apply] at hg₂
    · intro h σ hσ
      exact h hσ

/-- Defining equation for `openSubgroupOrderIsoAut F G`. -/
theorem openSubgroupOrderIsoAut_def (U : OpenSubgroup G) :
    openSubgroupOrderIsoAut F G U =
      U.comap (toAutContinuousMulEquiv F G).symm.toMonoidHom
        (toAutContinuousMulEquiv F G).symm.continuous := rfl

/-- Membership characterization for `openSubgroupOrderIsoAut F G U`. -/
@[simp, grind =]
theorem mem_openSubgroupOrderIsoAut_iff (U : OpenSubgroup G) {σ : Aut F} :
    σ ∈ openSubgroupOrderIsoAut F G U ↔ (toAutContinuousMulEquiv F G).symm σ ∈ U := Iff.rfl

/-- Membership characterization for `(openSubgroupOrderIsoAut F G).symm V`. -/
@[simp, grind =]
theorem mem_openSubgroupOrderIsoAut_symm_iff (V : OpenSubgroup (Aut F)) {g : G} :
    g ∈ (openSubgroupOrderIsoAut F G).symm V ↔ toAutContinuousMulEquiv F G g ∈ V := Iff.rfl

/-- `openSubgroupOrderIsoAut F G` carries `openStabilizer F G X x` to
`openStabilizer F (Aut F) X x`. -/
@[simp]
theorem openSubgroupOrderIsoAut_openStabilizer (X : C) (x : F.obj X) :
    openSubgroupOrderIsoAut F G (openStabilizer F G X x) = openStabilizer F (Aut F) X x := by
  ext σ
  rw [mem_openSubgroupOrderIsoAut_iff, mem_openStabilizer_iff, mem_openStabilizer_iff,
    toAutContinuousMulEquiv_symm_smul, ← mulAction_def]

/-- Order isomorphism `OpenNormalSubgroup G ≃o OpenNormalSubgroup (Aut F)` induced by
`toAutContinuousMulEquiv F G : G ≃ₜ* Aut F`. -/
noncomputable def openNormalSubgroupOrderIsoAut :
    OpenNormalSubgroup G ≃o OpenNormalSubgroup (Aut F) where
  toFun N :=
    ⟨openSubgroupOrderIsoAut F G N.toOpenSubgroup,
      ⟨fun n hn σ ↦ by
        rw [OpenSubgroup.mem_toSubgroup, mem_openSubgroupOrderIsoAut_iff] at hn ⊢
        rw [map_mul, map_mul, map_inv]
        exact N.isNormal'.conj_mem _ hn ((toAutContinuousMulEquiv F G).symm σ)⟩⟩
  invFun M :=
    ⟨(openSubgroupOrderIsoAut F G).symm M.toOpenSubgroup,
      ⟨fun n hn g ↦ by
        rw [OpenSubgroup.mem_toSubgroup, mem_openSubgroupOrderIsoAut_symm_iff] at hn ⊢
        rw [map_mul, map_mul, map_inv]
        exact M.isNormal'.conj_mem _ hn (toAutContinuousMulEquiv F G g)⟩⟩
  left_inv N := SetLike.ext fun g ↦ by
    change g ∈ (openSubgroupOrderIsoAut F G).symm
      (openSubgroupOrderIsoAut F G N.toOpenSubgroup) ↔ g ∈ N
    rw [(openSubgroupOrderIsoAut F G).symm_apply_apply]
    rfl
  right_inv M := SetLike.ext fun σ ↦ by
    change σ ∈ openSubgroupOrderIsoAut F G
      ((openSubgroupOrderIsoAut F G).symm M.toOpenSubgroup) ↔ σ ∈ M
    rw [(openSubgroupOrderIsoAut F G).apply_symm_apply]
    rfl
  map_rel_iff' {N₁ N₂} :=
    (openSubgroupOrderIsoAut F G).map_rel_iff (a := N₁.toOpenSubgroup) (b := N₂.toOpenSubgroup)

/-- Defining equation for `openNormalSubgroupOrderIsoAut F G`. -/
theorem openNormalSubgroupOrderIsoAut_def (N : OpenNormalSubgroup G) :
    (openNormalSubgroupOrderIsoAut F G N).toOpenSubgroup =
      openSubgroupOrderIsoAut F G N.toOpenSubgroup := rfl

/-- Membership characterization for `openNormalSubgroupOrderIsoAut F G N`. -/
@[simp, grind =]
theorem mem_openNormalSubgroupOrderIsoAut_iff (N : OpenNormalSubgroup G) {σ : Aut F} :
    σ ∈ openNormalSubgroupOrderIsoAut F G N ↔ (toAutContinuousMulEquiv F G).symm σ ∈ N := Iff.rfl

/-- Membership characterization for `(openNormalSubgroupOrderIsoAut F G).symm M`. -/
@[simp, grind =]
theorem mem_openNormalSubgroupOrderIsoAut_symm_iff (M : OpenNormalSubgroup (Aut F)) {g : G} :
    g ∈ (openNormalSubgroupOrderIsoAut F G).symm M ↔ toAutContinuousMulEquiv F G g ∈ M := Iff.rfl

end SubgroupOrderIsoAut

section PointedConnectedObjectDef

variable {C : Type u₁} [Category.{u₂} C]

/-- A pointed connected object of `C` with respect to `F : C ⥤ FintypeCat.{w}` consists of a
connected object `obj : C` together with a distinguished point `pt : F.obj obj`. -/
structure PointedConnectedObject (F : C ⥤ FintypeCat.{w}) : Type (max u₁ u₂ w) where
  /-- The underlying connected object of `C`. -/
  obj : C
  /-- The distinguished element of the fiber `F.obj obj`. -/
  pt : F.obj obj
  /-- `obj` is connected. -/
  isConnected : IsConnected obj := by infer_instance

namespace PointedConnectedObject

attribute [instance] isConnected

section Category

variable {F : C ⥤ FintypeCat.{w}}

/-- A morphism of pointed connected objects is a morphism in `C` preserving the basepoints. -/
@[ext]
structure Hom (X Y : PointedConnectedObject F) where
  /-- The underlying morphism in `C`. -/
  val : X.obj ⟶ Y.obj
  /-- Preservation of the distinguished fiber points. -/
  comp : F.map val X.pt = Y.pt := by simp

attribute [simp] Hom.comp

/-- Category structure on `PointedConnectedObject F`. -/
instance instCategory : Category.{u₂} (PointedConnectedObject F) where
  Hom X Y := Hom X Y
  id X := { val := 𝟙 X.obj, comp := by simp }
  comp f g := { val := f.val ≫ g.val, comp := by simp [f.comp, g.comp] }

/-- Two morphisms of pointed connected objects are equal if their underlying morphisms agree. -/
@[ext]
theorem hom_ext {X Y : PointedConnectedObject F} {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  Hom.ext h

/-- The underlying morphism of the identity on a pointed connected object `X` is `𝟙 X.obj`. -/
@[simp]
theorem id_val (X : PointedConnectedObject F) : (𝟙 X : X ⟶ X).val = 𝟙 X.obj := rfl

/-- The underlying morphism of a composition in `PointedConnectedObject F` is the composition of
underlying morphisms. -/
@[simp, reassoc]
theorem comp_val {X Y Z : PointedConnectedObject F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val := rfl

/-- Construct an isomorphism in `PointedConnectedObject F` from a basepoint-preserving isomorphism
in `C`. -/
def mkIso {X Y : PointedConnectedObject F} (e : X.obj ≅ Y.obj) (he : F.map e.hom X.pt = Y.pt) :
    X ≅ Y where
  hom := { val := e.hom, comp := he }
  inv :=
    { val := e.inv
      comp := by
        rw [← he, ← FintypeCat.comp_apply, ← F.map_comp, e.hom_inv_id, F.map_id,
          FintypeCat.id_apply] }
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The underlying forward morphism of `mkIso e he` is `e.hom`. -/
@[simp]
theorem mkIso_hom_val {X Y : PointedConnectedObject F} (e : X.obj ≅ Y.obj)
    (he : F.map e.hom X.pt = Y.pt) : (mkIso e he).hom.val = e.hom := rfl

/-- The underlying inverse morphism of `mkIso e he` is `e.inv`. -/
@[simp]
theorem mkIso_inv_val {X Y : PointedConnectedObject F} (e : X.obj ≅ Y.obj)
    (he : F.map e.hom X.pt = Y.pt) : (mkIso e he).inv.val = e.inv := rfl

end Category

section Incl

variable (F : C ⥤ FintypeCat.{w})

/-- Forgetful functor from `PointedConnectedObject F` to `C`. -/
def incl : PointedConnectedObject F ⥤ C where
  obj X := X.obj
  map f := f.val

/-- Defining equation for `PointedConnectedObject.incl F`. -/
theorem incl_def : incl F = { obj := fun X ↦ X.obj, map := fun f ↦ f.val } := rfl

/-- `PointedConnectedObject.incl F` sends `X` to `X.obj`. -/
@[simp, grind =]
theorem incl_obj (X : PointedConnectedObject F) : (incl F).obj X = X.obj := rfl

/-- `PointedConnectedObject.incl F` sends `f` to `f.val`. -/
@[simp, grind =]
theorem incl_map {X Y : PointedConnectedObject F} (f : X ⟶ Y) : (incl F).map f = f.val := rfl

/-- `PointedConnectedObject.incl F` is faithful. -/
instance instFaithfulIncl : (incl F).Faithful where
  map_injective h := hom_ext h

end Incl

section Thin

variable [PreGaloisCategory C] (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- Between any two pointed connected objects there is at most one pointed morphism. -/
instance instSubsingletonHom (X Y : PointedConnectedObject F) : Subsingleton (X ⟶ Y) where
  allEq f g := hom_ext <|
    evaluation_injective_of_isConnected F X.obj Y.obj X.pt (f.comp.trans g.comp.symm)

/-- The category `PointedConnectedObject F` is thin. -/
instance instIsThin : Quiver.IsThin (PointedConnectedObject F) :=
  fun X Y ↦ instSubsingletonHom F X Y

end Thin

end PointedConnectedObject

end PointedConnectedObjectDef

namespace PointedGaloisObject
section ToPointedConnectedObject

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})

/-- Canonical full and faithful inclusion of pointed Galois objects into pointed connected
objects. -/
def toPointedConnectedObject : PointedGaloisObject F ⥤ PointedConnectedObject F where
  obj A := { obj := A.obj, pt := A.pt, isConnected := A.isGalois.toIsConnected }
  map f := { val := f.val, comp := f.comp }

/-- Defining equation for `PointedGaloisObject.toPointedConnectedObject F`. -/
theorem toPointedConnectedObject_def :
    toPointedConnectedObject F =
      { obj := fun A ↦ { obj := A.obj, pt := A.pt, isConnected := A.isGalois.toIsConnected }
        map := fun f ↦ { val := f.val, comp := f.comp } } := rfl

/-- The underlying object of `(toPointedConnectedObject F).obj A` is `A.obj`. -/
@[simp, grind =]
theorem toPointedConnectedObject_obj_obj (A : PointedGaloisObject F) :
    ((toPointedConnectedObject F).obj A).obj = A.obj := rfl

/-- The distinguished point of `(toPointedConnectedObject F).obj A` is `A.pt`. -/
@[simp, grind =]
theorem toPointedConnectedObject_obj_pt (A : PointedGaloisObject F) :
    ((toPointedConnectedObject F).obj A).pt = A.pt := rfl

/-- The underlying morphism of `(toPointedConnectedObject F).map f` is `f.val`. -/
@[simp, grind =]
theorem toPointedConnectedObject_map_val {A B : PointedGaloisObject F} (f : A ⟶ B) :
    ((toPointedConnectedObject F).map f).val = f.val := rfl

/-- `PointedGaloisObject.toPointedConnectedObject F` is full. -/
instance instFullToPointedConnectedObject : (toPointedConnectedObject F).Full where
  map_surjective f := ⟨{ val := f.val, comp := f.comp }, rfl⟩

/-- `PointedGaloisObject.toPointedConnectedObject F` is faithful. -/
instance instFaithfulToPointedConnectedObject : (toPointedConnectedObject F).Faithful where
  map_injective h := PointedGaloisObject.hom_ext (congrArg PointedConnectedObject.Hom.val h)

end ToPointedConnectedObject
end PointedGaloisObject

section GaloisObjectDef

/-- Bundled Galois object in a Galois category `C`, forming the full subcategory of Galois
objects of `C`. -/
@[ext]
structure GaloisObject (C : Type u₁) [Category.{u₂} C] [GaloisCategory C] : Type u₁ where
  /-- The underlying object of `C`. -/
  obj : C
  /-- `obj` is a Galois object. -/
  isGalois : IsGalois obj := by infer_instance

namespace GaloisObject

attribute [instance] isGalois

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- The underlying object of any `A : GaloisObject C` is connected. -/
instance instIsConnectedObj (A : GaloisObject C) : IsConnected A.obj :=
  A.isGalois.toIsConnected

/-- Full subcategory structure on `GaloisObject C` induced from `C`. -/
instance instCategory : Category.{u₂} (GaloisObject C) where
  Hom A B := A.obj ⟶ B.obj
  id A := 𝟙 A.obj
  comp f g := f ≫ g

/-- Isomorphisms in `GaloisObject C` identify with isomorphisms of underlying objects in `C`. -/
def isoEquiv {A B : GaloisObject C} : (A ≅ B) ≃ (A.obj ≅ B.obj) where
  toFun e :=
    { hom := e.hom
      inv := e.inv
      hom_inv_id := e.hom_inv_id
      inv_hom_id := e.inv_hom_id }
  invFun e :=
    { hom := e.hom
      inv := e.inv
      hom_inv_id := e.hom_inv_id
      inv_hom_id := e.inv_hom_id }
  left_inv _ := Iso.ext rfl
  right_inv _ := Iso.ext rfl

variable (C) in
/-- Canonical full and faithful inclusion functor `GaloisObject C ⥤ C`. -/
def incl : GaloisObject C ⥤ C where
  obj A := A.obj
  map f := f

variable (C) in
/-- Defining equation for `GaloisObject.incl C`. -/
theorem incl_def : incl C = { obj := fun A ↦ A.obj, map := fun f ↦ f } := rfl

/-- `GaloisObject.incl C` sends `A` to `A.obj`. -/
@[simp, grind =]
theorem incl_obj (A : GaloisObject C) : (incl C).obj A = A.obj := rfl

/-- `GaloisObject.incl C` sends `f` to `f`. -/
@[simp, grind =]
theorem incl_map {A B : GaloisObject C} (f : A ⟶ B) : (incl C).map f = f := rfl

/-- `GaloisObject.incl C` is full. -/
instance instFullIncl : (incl C).Full where
  map_surjective f := ⟨f, rfl⟩

/-- `GaloisObject.incl C` is faithful. -/
instance instFaithfulIncl : (incl C).Faithful where
  map_injective h := h

end GaloisObject

end GaloisObjectDef

section GaloisKernelDef

variable {C : Type u₁} [Category.{u₂} C] (F : C ⥤ FintypeCat.{w}) (G : Type*) [Group G]
  [TopologicalSpace G] [∀ X, MulAction G (F.obj X)] [∀ X, ContinuousSMul G (F.obj X)]

/-- The finite intersection of all point stabilizers of a fiber `F.obj A` is normal in `G`. -/
theorem isNormal_iInfOfFinite_openStabilizer (A : C) :
    (OpenSubgroup.iInfOfFinite fun a : F.obj A ↦ openStabilizer F G A a).toSubgroup.Normal :=
  ⟨fun n hn g ↦ by
    change g * n * g⁻¹ ∈ (⨅ a : F.obj A, (openStabilizer F G A a).toSubgroup : Subgroup G)
    change n ∈ (⨅ a : F.obj A, (openStabilizer F G A a).toSubgroup : Subgroup G) at hn
    rw [Subgroup.mem_iInf] at hn ⊢
    intro a
    rw [OpenSubgroup.mem_toSubgroup, mem_openStabilizer_iff]
    have hna : n • (g⁻¹ • a) = g⁻¹ • a :=
      (mem_openStabilizer_iff F G A (g⁻¹ • a)).mp (hn (g⁻¹ • a))
    rw [mul_smul, mul_smul, hna, smul_inv_smul]⟩

/-- Open normal kernel `ker_G(A) = ⋂_{a ∈ F(A)} Stab_G(A, a) ◁_open G` of the `G`-action on the
fiber `F.obj A` of any object `A : C`. -/
def galoisKernel (A : C) : OpenNormalSubgroup G :=
  ⟨OpenSubgroup.iInfOfFinite fun a : F.obj A ↦ openStabilizer F G A a,
    isNormal_iInfOfFinite_openStabilizer F G A⟩

/-- Defining equation for `galoisKernel F G A`. -/
theorem galoisKernel_def (A : C) :
    galoisKernel F G A =
      ⟨OpenSubgroup.iInfOfFinite fun a : F.obj A ↦ openStabilizer F G A a,
        isNormal_iInfOfFinite_openStabilizer F G A⟩ := rfl

/-- The underlying open subgroup of `galoisKernel F G A` is the finite intersection of all point
stabilizers `openStabilizer F G A a` (`a : F.obj A`). -/
theorem toOpenSubgroup_galoisKernel_eq_iInf (A : C) :
    (galoisKernel F G A).toOpenSubgroup =
      OpenSubgroup.iInfOfFinite fun a : F.obj A ↦ openStabilizer F G A a := rfl

/-- An element `g : G` belongs to `galoisKernel F G A` iff it fixes every point of `F.obj A`. -/
@[grind =]
theorem mem_galoisKernel_iff (A : C) {g : G} :
    g ∈ galoisKernel F G A ↔ ∀ a : F.obj A, g • a = a := by
  change g ∈ (⨅ a : F.obj A, (openStabilizer F G A a).toSubgroup : Subgroup G) ↔ _
  simp only [Subgroup.mem_iInf, OpenSubgroup.mem_toSubgroup, mem_openStabilizer_iff]

end GaloisKernelDef

section GaloisKernelAut

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
  (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]

/-- `openNormalSubgroupOrderIsoAut F G` carries `galoisKernel F G A` to
`galoisKernel F (Aut F) A`. -/
@[simp]
theorem openNormalSubgroupOrderIsoAut_galoisKernel (A : C) :
    openNormalSubgroupOrderIsoAut F G (galoisKernel F G A) = galoisKernel F (Aut F) A :=
  SetLike.ext fun σ ↦ by
    simp only [mem_openNormalSubgroupOrderIsoAut_iff, mem_galoisKernel_iff,
      toAutContinuousMulEquiv_symm_smul, mulAction_def]

end GaloisKernelAut

/-! ### 2. Categorical Galois Correspondence for Pointed and Unpointed Connected Objects -/

section PointedCorrespondence

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
  (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]

/-- Grothendieck's canonical equivalence functor `C ⥤ ContAction FintypeCat.{w} G` for an
arbitrary fundamental group `G` of `F`, obtained by composing `functorToContAction F` with
restriction along `toAutContinuousMulEquiv F G : G ≃ₜ* Aut F`. -/
noncomputable def functorToContActionOfIsFundamentalGroup : C ⥤ ContAction FintypeCat.{w} G :=
  functorToContAction F ⋙
    (ContAction.resEquiv FintypeCat.{w} (toAutContinuousMulEquiv F G)).functor

/-- Defining equation for `functorToContActionOfIsFundamentalGroup F G`. -/
theorem functorToContActionOfIsFundamentalGroup_def :
    functorToContActionOfIsFundamentalGroup F G =
      functorToContAction F ⋙
        (ContAction.resEquiv FintypeCat.{w} (toAutContinuousMulEquiv F G)).functor := rfl

/-- `functorToContActionOfIsFundamentalGroup F G` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceFunctorToContActionOfIsFundamentalGroup :
    (functorToContActionOfIsFundamentalGroup F G).IsEquivalence :=
  inferInstanceAs <|
    (functorToContAction F ⋙
      (ContAction.resEquiv FintypeCat.{w} (toAutContinuousMulEquiv F G)).functor).IsEquivalence

/-- The underlying finite set of `(functorToContActionOfIsFundamentalGroup F G).obj X` is
`F.obj X`. -/
@[simp, grind =]
theorem functorToContActionOfIsFundamentalGroup_obj_obj_V (X : C) :
    ((functorToContActionOfIsFundamentalGroup F G).obj X).obj.V = F.obj X := rfl

/-- The underlying map of `(functorToContActionOfIsFundamentalGroup F G).map f` is `F.map f`. -/
@[simp, grind =]
theorem functorToContActionOfIsFundamentalGroup_map_hom_hom {X Y : C} (f : X ⟶ Y) :
    ((functorToContActionOfIsFundamentalGroup F G).map f).hom.hom = F.map f := rfl

/-- The `G`-action on `(functorToContActionOfIsFundamentalGroup F G).obj X` coincides with the
given `G`-action on `F.obj X`. -/
@[grind =]
theorem functorToContActionOfIsFundamentalGroup_obj_ρ_apply (X : C) (g : G) (x : F.obj X) :
    (((functorToContActionOfIsFundamentalGroup F G).obj X).obj.ρ g).asHom x = g • x := by
  change toAutContinuousMulEquiv F G g • x = g • x
  rw [toAutContinuousMulEquiv_apply, mulAction_def, toAut_hom_app_apply]

/-- A pointed morphism `X ⟶ Y` in `PointedConnectedObject F` exists if and only if
`openStabilizer F G X.obj X.pt ≤ openStabilizer F G Y.obj Y.pt`. -/
theorem PointedConnectedObject.nonempty_hom_iff_openStabilizer_le
    (X Y : PointedConnectedObject F) :
    Nonempty (X ⟶ Y) ↔ openStabilizer F G X.obj X.pt ≤ openStabilizer F G Y.obj Y.pt := by
  constructor
  · rintro ⟨f⟩ g hg
    rw [mem_openStabilizer_iff] at hg ⊢
    rw [← f.comp, ← IsNaturalSMul.naturality, hg]
  · intro hle
    let gOf (z : F.obj X.obj) : G := (MulAction.exists_smul_eq G X.pt z).choose
    have hgOf (z : F.obj X.obj) : gOf z • X.pt = z :=
      (MulAction.exists_smul_eq G X.pt z).choose_spec
    let φFun (z : F.obj X.obj) : F.obj Y.obj := gOf z • Y.pt
    have hφ_smul (g : G) : φFun (g • X.pt) = g • Y.pt := by
      have hstab : g⁻¹ * gOf (g • X.pt) ∈ openStabilizer F G X.obj X.pt := by
        rw [mem_openStabilizer_iff, mul_smul, hgOf, inv_smul_smul]
      have hstabY : (g⁻¹ * gOf (g • X.pt)) • Y.pt = Y.pt :=
        (mem_openStabilizer_iff F G Y.obj Y.pt).mp (hle hstab)
      calc gOf (g • X.pt) • Y.pt
          = g • ((g⁻¹ * gOf (g • X.pt)) • Y.pt) := by rw [← mul_smul, mul_inv_cancel_left]
        _ = g • Y.pt := by rw [hstabY]
    have hequiv (σ : Aut F) (z : F.obj X.obj) : φFun (σ • z) = σ • φFun z := by
      obtain ⟨h, rfl⟩ := (toAut_bijective F G).surjective σ
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G X.pt z
      rw [mulAction_def, toAut_hom_app_apply, mulAction_def, toAut_hom_app_apply,
        ← mul_smul, hφ_smul, hφ_smul, mul_smul]
    let φAct : (functorToAction F).obj X.obj ⟶ (functorToAction F).obj Y.obj :=
      { hom := FintypeCat.homMk φFun
        comm σ := FintypeCat.hom_ext _ _ fun z ↦ hequiv σ z }
    obtain ⟨f, hf⟩ := (functorToAction F).map_surjective φAct
    have hf_apply (z : F.obj X.obj) : F.map f z = φFun z :=
      ConcreteCategory.congr_hom (congrArg Action.Hom.hom hf) z
    refine ⟨{ val := f, comp := ?_ }⟩
    rw [hf_apply]
    simpa only [one_smul] using hφ_smul 1

/-- Two pointed connected objects `X, Y : PointedConnectedObject F` are isomorphic if and only if
their open point stabilizers in `G` are equal. -/
theorem PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq
    (X Y : PointedConnectedObject F) :
    Nonempty (X ≅ Y) ↔ openStabilizer F G X.obj X.pt = openStabilizer F G Y.obj Y.pt := by
  constructor
  · rintro ⟨e⟩
    exact le_antisymm
      ((PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G X Y).mp ⟨e.hom⟩)
      ((PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G Y X).mp ⟨e.inv⟩)
  · intro heq
    obtain ⟨f⟩ := (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G X Y).mpr heq.le
    obtain ⟨g⟩ := (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G Y X).mpr heq.ge
    exact ⟨iso_of_both_ways f g⟩

/-- Chosen pointed connected object `(X, x) : PointedConnectedObject F` realizing a given open
subgroup `U : OpenSubgroup G` via `ContAction.quotient.{w} U` and
`functorToContActionOfIsFundamentalGroup F G`. -/
noncomputable def pointedConnectedObjectOfOpenSubgroup (U : OpenSubgroup G) :
    PointedConnectedObject F :=
  let Φ := functorToContActionOfIsFundamentalGroup F G
  let Q := ContAction.quotient.{w} U
  let e : Φ.obj (Φ.objPreimage Q) ≅ Q := Φ.objObjPreimageIso Q
  have hConnΦ : IsConnected (Φ.obj (Φ.objPreimage Q)) := IsConnected.of_iso e.symm
  { obj := Φ.objPreimage Q
    pt := e.inv.hom.hom ((ContAction.quotientEquiv.{w} U).symm ((1 : G) : G ⧸ U.toSubgroup))
    isConnected := (Φ.isConnected_obj_iff (Φ.objPreimage Q)).mp hConnΦ }

/-- The open stabilizer of `pointedConnectedObjectOfOpenSubgroup F G U` equals `U`. -/
@[simp]
theorem openStabilizer_pointedConnectedObjectOfOpenSubgroup (U : OpenSubgroup G) :
    openStabilizer F G (pointedConnectedObjectOfOpenSubgroup F G U).obj
      (pointedConnectedObjectOfOpenSubgroup F G U).pt = U := by
  let Φ := functorToContActionOfIsFundamentalGroup F G
  let Q := ContAction.quotient.{w} U
  let e : Φ.obj (Φ.objPreimage Q) ≅ Q := Φ.objObjPreimageIso Q
  let q₀ : Q.obj.V := (ContAction.quotientEquiv.{w} U).symm ((1 : G) : G ⧸ U.toSubgroup)
  have hinv_id : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 Q.obj.V :=
    congrArg (fun m ↦ m.hom.hom) e.inv_hom_id
  have hleft : Function.LeftInverse e.hom.hom.hom e.inv.hom.hom := fun y ↦ by
    simpa using ConcreteCategory.congr_hom hinv_id y
  let x₀ : F.obj (Φ.objPreimage Q) := e.inv.hom.hom q₀
  ext g
  rw [mem_openStabilizer_iff]
  change g • x₀ = x₀ ↔ g ∈ U
  rw [← functorToContActionOfIsFundamentalGroup_obj_ρ_apply F G (Φ.objPreimage Q) g x₀]
  have hcomm : (e.inv.hom.hom (g • q₀) : F.obj (Φ.objPreimage Q)) =
      (((Φ.obj (Φ.objPreimage Q)).obj.ρ g).asHom) x₀ :=
    ConcreteCategory.congr_hom (e.inv.hom.comm g) q₀
  rw [← hcomm]
  change e.inv.hom.hom (g • q₀) = e.inv.hom.hom q₀ ↔ g ∈ U
  rw [hleft.injective.eq_iff, ← (ContAction.quotientEquiv.{w} U).injective.eq_iff,
    ContAction.quotientEquiv_smul, Equiv.apply_symm_apply]
  change ((g * 1 : G) : G ⧸ U.toSubgroup) = ((1 : G) : G ⧸ U.toSubgroup) ↔ g ∈ U
  rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff, OpenSubgroup.mem_toSubgroup]

/-- The intrinsic degree of `pointedConnectedObjectOfOpenSubgroup F G U` equals `[G : U]`. -/
@[simp]
theorem degree_pointedConnectedObjectOfOpenSubgroup (U : OpenSubgroup G) :
    GaloisCategory.degree (pointedConnectedObjectOfOpenSubgroup F G U).obj =
      U.toSubgroup.index := by
  rw [← index_openStabilizer_eq_degree F G (pointedConnectedObjectOfOpenSubgroup F G U).obj
    (pointedConnectedObjectOfOpenSubgroup F G U).pt,
    openStabilizer_pointedConnectedObjectOfOpenSubgroup]

/-- Every open subgroup `U : OpenSubgroup G` arises as `openStabilizer F G X.obj X.pt` for a
pointed connected object `X : PointedConnectedObject F` of degree `U.toSubgroup.index`. -/
theorem exists_pointedConnectedObject_openStabilizer_eq (U : OpenSubgroup G) :
    ∃ X : PointedConnectedObject F,
      openStabilizer F G X.obj X.pt = U ∧ GaloisCategory.degree X.obj = U.toSubgroup.index :=
  ⟨pointedConnectedObjectOfOpenSubgroup F G U,
    openStabilizer_pointedConnectedObjectOfOpenSubgroup F G U,
    degree_pointedConnectedObjectOfOpenSubgroup F G U⟩

/-- Canonical order isomorphism between `ThinSkeleton (PointedConnectedObject F)` (ordered by
existence of pointed morphisms) and the lattice `OpenSubgroup G` (ordered by inclusion). -/
noncomputable def pointedGaloisCorrespondence :
    ThinSkeleton (PointedConnectedObject F) ≃o OpenSubgroup G where
  toFun := Quotient.lift (s := isIsomorphicSetoid (PointedConnectedObject F))
    (fun X : PointedConnectedObject F ↦ openStabilizer F G X.obj X.pt)
    (fun X Y h ↦ (PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq F G X Y).mp h)
  invFun U := ThinSkeleton.mk (pointedConnectedObjectOfOpenSubgroup F G U)
  left_inv := Quotient.ind fun X ↦ Quotient.sound <|
    (PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq F G _ X).mpr
      (openStabilizer_pointedConnectedObjectOfOpenSubgroup F G _)
  right_inv U := openStabilizer_pointedConnectedObjectOfOpenSubgroup F G U
  map_rel_iff' {a b} := Quotient.inductionOn₂ a b fun X Y ↦
    (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G X Y).symm

/-- Defining equation for `pointedGaloisCorrespondence F G`. -/
theorem pointedGaloisCorrespondence_def (x : ThinSkeleton (PointedConnectedObject F)) :
    pointedGaloisCorrespondence F G x =
      Quotient.lift (s := isIsomorphicSetoid (PointedConnectedObject F))
        (fun X : PointedConnectedObject F ↦ openStabilizer F G X.obj X.pt)
        (fun X Y h ↦
          (PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq F G X Y).mp h) x := rfl

/-- `pointedGaloisCorrespondence F G` maps `ThinSkeleton.mk X` to `openStabilizer F G X.obj X.pt`.
-/
@[simp]
theorem pointedGaloisCorrespondence_mk (X : PointedConnectedObject F) :
    pointedGaloisCorrespondence F G (ThinSkeleton.mk X) = openStabilizer F G X.obj X.pt := rfl

/-- `(pointedGaloisCorrespondence F G).symm` maps `U` to the class of
`pointedConnectedObjectOfOpenSubgroup F G U`. -/
@[simp]
theorem pointedGaloisCorrespondence_symm_apply (U : OpenSubgroup G) :
    (pointedGaloisCorrespondence F G).symm U =
      ThinSkeleton.mk (pointedConnectedObjectOfOpenSubgroup F G U) := rfl

/-- Reverse-domination anti-isomorphism `ThinSkeleton ((PointedConnectedObject F)ᵒᵖ) ≃o
(OpenSubgroup G)ᵒᵈ` sending `[(X, x)]` to `OrderDual.toDual (openStabilizer F G X x)`. -/
noncomputable def pointedGaloisCorrespondenceOp :
    ThinSkeleton ((PointedConnectedObject F)ᵒᵖ) ≃o (OpenSubgroup G)ᵒᵈ where
  toFun := Quotient.lift (s := isIsomorphicSetoid ((PointedConnectedObject F)ᵒᵖ))
    (fun A : (PointedConnectedObject F)ᵒᵖ ↦
      OrderDual.toDual (openStabilizer F G A.unop.obj A.unop.pt))
    (fun A B h ↦ congrArg OrderDual.toDual <|
      ((PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq F G B.unop A.unop).mp
        ((isoOpEquiv A B).nonempty_congr.mp h)).symm)
  invFun U := ThinSkeleton.mk
    (Opposite.op (pointedConnectedObjectOfOpenSubgroup F G (OrderDual.ofDual U)))
  left_inv := Quotient.ind fun A ↦ Quotient.sound <|
    (isoOpEquiv _ A).nonempty_congr.mpr <|
      (PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq F G A.unop _).mpr
        (openStabilizer_pointedConnectedObjectOfOpenSubgroup F G _).symm
  right_inv U := congrArg OrderDual.toDual
    (openStabilizer_pointedConnectedObjectOfOpenSubgroup F G (OrderDual.ofDual U))
  map_rel_iff' {a b} := Quotient.inductionOn₂ a b fun A B ↦ by
    change OrderDual.toDual (openStabilizer F G A.unop.obj A.unop.pt) ≤
        OrderDual.toDual (openStabilizer F G B.unop.obj B.unop.pt) ↔
      Nonempty (A ⟶ B)
    exact OrderDual.toDual_le_toDual.trans <|
      (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G B.unop A.unop).symm.trans
        (opEquiv A B).nonempty_congr.symm

/-- Defining equation for `pointedGaloisCorrespondenceOp F G`. -/
theorem pointedGaloisCorrespondenceOp_def (x : ThinSkeleton ((PointedConnectedObject F)ᵒᵖ)) :
    pointedGaloisCorrespondenceOp F G x =
      Quotient.lift (s := isIsomorphicSetoid ((PointedConnectedObject F)ᵒᵖ))
        (fun A : (PointedConnectedObject F)ᵒᵖ ↦
          OrderDual.toDual (openStabilizer F G A.unop.obj A.unop.pt))
        (fun A B h ↦ congrArg OrderDual.toDual <|
          ((PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq F G B.unop A.unop).mp
            ((isoOpEquiv A B).nonempty_congr.mp h)).symm) x := rfl

/-- `pointedGaloisCorrespondenceOp F G` maps `ThinSkeleton.mk (Opposite.op X)` to
`OrderDual.toDual (openStabilizer F G X.obj X.pt)`. -/
@[simp]
theorem pointedGaloisCorrespondenceOp_mk (X : PointedConnectedObject F) :
    pointedGaloisCorrespondenceOp F G (ThinSkeleton.mk (Opposite.op X)) =
      OrderDual.toDual (openStabilizer F G X.obj X.pt) := rfl

/-- `(pointedGaloisCorrespondenceOp F G).symm` maps `U` to the class of
`Opposite.op (pointedConnectedObjectOfOpenSubgroup F G (OrderDual.ofDual U))`. -/
@[simp]
theorem pointedGaloisCorrespondenceOp_symm_apply (U : (OpenSubgroup G)ᵒᵈ) :
    (pointedGaloisCorrespondenceOp F G).symm U =
      ThinSkeleton.mk
        (Opposite.op (pointedConnectedObjectOfOpenSubgroup F G (OrderDual.ofDual U))) := rfl

/-- Unpointed connected objects `X, Y : C` with basepoints `x : F.obj X` and `y : F.obj Y` admit
a morphism `X ⟶ Y` if and only if `Stab_G(X, x)` is contained in a `G`-conjugate of
`Stab_G(Y, y)`. -/
theorem nonempty_hom_iff_exists_openStabilizer_le_conj
    {X Y : C} [IsConnected X] [IsConnected Y] (x : F.obj X) (y : F.obj Y) :
    Nonempty (X ⟶ Y) ↔
      ∃ g : G, (openStabilizer F G X x).toSubgroup ≤
        (openStabilizer F G Y y).toSubgroup.map (MulAut.conj g).toMonoidHom := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G y (F.map f x)
    let fPt : ({ obj := X, pt := x } : PointedConnectedObject F) ⟶ { obj := Y, pt := g • y } :=
      { val := f, comp := hg.symm }
    have hle := (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G
      { obj := X, pt := x } { obj := Y, pt := g • y }).mp ⟨fPt⟩
    exact ⟨g, (openStabilizer_smul F G Y g y) ▸ (OpenSubgroup.toSubgroup_le.mpr hle)⟩
  · rintro ⟨g, hg⟩
    have hle : openStabilizer F G X x ≤ openStabilizer F G Y (g • y) :=
      OpenSubgroup.toSubgroup_le.mp (by rwa [openStabilizer_smul F G Y g y])
    obtain ⟨fPt⟩ := (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G
      { obj := X, pt := x } { obj := Y, pt := g • y }).mpr hle
    exact ⟨fPt.val⟩

/-- Unpointed connected objects `X, Y : C` with basepoints `x : F.obj X` and `y : F.obj Y` are
isomorphic in `C` if and only if `Stab_G(X, x)` and `Stab_G(Y, y)` are conjugate in `G`. -/
theorem nonempty_iso_iff_exists_openStabilizer_eq_conj
    {X Y : C} [IsConnected X] [IsConnected Y] (x : F.obj X) (y : F.obj Y) :
    Nonempty (X ≅ Y) ↔
      ∃ g : G, (openStabilizer F G X x).toSubgroup =
        (openStabilizer F G Y y).toSubgroup.map (MulAut.conj g).toMonoidHom := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G y (F.map e.hom x)
    let ePt : ({ obj := X, pt := x } : PointedConnectedObject F) ≅ { obj := Y, pt := g • y } :=
      PointedConnectedObject.mkIso e hg.symm
    have heq := (PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq F G
      { obj := X, pt := x } { obj := Y, pt := g • y }).mp ⟨ePt⟩
    exact ⟨g, (congrArg OpenSubgroup.toSubgroup heq).trans (openStabilizer_smul F G Y g y)⟩
  · rintro ⟨g, hg⟩
    have heq : openStabilizer F G X x = openStabilizer F G Y (g • y) :=
      OpenSubgroup.toSubgroup_injective (hg.trans (openStabilizer_smul F G Y g y).symm)
    obtain ⟨ePt⟩ := (PointedConnectedObject.nonempty_iso_iff_openStabilizer_eq F G
      { obj := X, pt := x } { obj := Y, pt := g • y }).mpr heq
    exact ⟨(PointedConnectedObject.incl F).mapIso ePt⟩

end PointedCorrespondence

/-! ### 3. Normal Galois Correspondence and Automorphism Quotient Isomorphism -/

section GaloisKernelStabilizer

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
  (G : Type*) [Group G] [TopologicalSpace G]
  [∀ X, MulAction G (F.obj X)] [∀ X, ContinuousSMul G (F.obj X)] [IsNaturalSMul F G]

/-- For a Galois object `A : C`, every point stabilizer `openStabilizer F G A a` coincides with
`galoisKernel F G A`. -/
theorem openStabilizer_eq_galoisKernel (A : C) [IsGalois A] (a : F.obj A) :
    openStabilizer F G A a = (galoisKernel F G A).toOpenSubgroup := by
  ext g
  change g ∈ openStabilizer F G A a ↔ g ∈ galoisKernel F G A
  rw [mem_openStabilizer_iff, mem_galoisKernel_iff]
  refine ⟨fun hg a' ↦ ?_, fun h ↦ h a⟩
  obtain ⟨σ, rfl⟩ := evaluation_aut_surjective_of_isGalois F A a a'
  rw [← IsNaturalSMul.naturality, hg]

/-- Subgroup-level form of `openStabilizer_eq_galoisKernel`. -/
theorem openStabilizer_toSubgroup_eq_galoisKernel (A : C) [IsGalois A] (a : F.obj A) :
    (openStabilizer F G A a).toSubgroup = (galoisKernel F G A).toSubgroup :=
  congrArg OpenSubgroup.toSubgroup (openStabilizer_eq_galoisKernel F G A a)

end GaloisKernelStabilizer

section GaloisObjectOrder

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Morphism existence induces a partial order on isomorphism classes
`ThinSkeleton (GaloisObject C)` of Galois objects. -/
instance instPartialOrderThinSkeletonGaloisObject :
    PartialOrder (ThinSkeleton (GaloisObject C)) where
  __ := ThinSkeleton.preorder (GaloisObject C)
  le_antisymm := Quotient.ind₂ fun A B ⟨f⟩ ⟨g⟩ ↦ by
    let fC : A.obj ⟶ B.obj := f
    let gC : B.obj ⟶ A.obj := g
    have hdeg : GaloisCategory.degree A.obj = GaloisCategory.degree B.obj :=
      Nat.dvd_antisymm (GaloisCategory.degree_dvd_of_hom gC)
        (GaloisCategory.degree_dvd_of_hom fC)
    have : IsIso fC := (GaloisCategory.isIso_iff_degree_eq_of_isConnected fC).mpr hdeg
    exact Quotient.sound ⟨GaloisObject.isoEquiv.symm (asIso fC)⟩

end GaloisObjectOrder

section NormalCorrespondence

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
  (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]

private lemma normal_map_conj_eq {H : Type*} [Group H] (N : Subgroup H) [hN : N.Normal]
    (g : H) : N.map (MulAut.conj g).toMonoidHom = N := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨n, hn, hnx⟩ ↦ hnx ▸ hN.conj_mem n hn g,
    fun hx ↦ ⟨g⁻¹ * x * g, by simpa [mul_assoc] using hN.conj_mem x hx g⁻¹,
      by simp [mul_assoc]⟩⟩

/-- A connected object `X : C` with basepoint `x : F.obj X` is Galois if and only if its point
stabilizer `(openStabilizer F G X x).toSubgroup` is normal in `G`. -/
theorem isGalois_iff_normal_openStabilizer {X : C} [IsConnected X] (x : F.obj X) :
    IsGalois X ↔ (openStabilizer F G X x).toSubgroup.Normal := by
  constructor
  · intro hGal
    have hNAut := stabilizer_normal_of_isGalois F X x
    refine ⟨fun n hn g ↦ ?_⟩
    rw [OpenSubgroup.mem_toSubgroup, mem_openStabilizer_iff] at hn ⊢
    have hnAut : toAut F G n ∈ MulAction.stabilizer (Aut F) x := by
      rw [MulAction.mem_stabilizer_iff, mulAction_def, toAut_hom_app_apply, hn]
    have hconj := hNAut.conj_mem _ hnAut (toAut F G g)
    rw [MulAction.mem_stabilizer_iff, ← map_inv, ← map_mul, ← map_mul, mulAction_def,
      toAut_hom_app_apply] at hconj
    exact hconj
  · intro hN
    let Φ := functorToContActionOfIsFundamentalGroup F G
    have : IsConnected (Φ.obj X) := (Φ.isConnected_obj_iff X).mpr inferInstance
    rw [← Φ.isGalois_obj_iff X]
    let xΦ : (Φ.obj X).obj.V := x
    refine ContAction.isGalois_of_normal_stabilizer (Φ.obj X) xΦ ?_
    have hstab : MulAction.stabilizer G xΦ = (openStabilizer F G X x).toSubgroup := by
      ext g
      rw [MulAction.mem_stabilizer_iff, OpenSubgroup.mem_toSubgroup, mem_openStabilizer_iff]
      change (((Φ.obj X).obj.ρ g).asHom) x = x ↔ g • x = x
      rw [functorToContActionOfIsFundamentalGroup_obj_ρ_apply F G X g x]
      exact Iff.rfl
    rwa [hstab]

/-- Between Galois objects `A, B : C`, a morphism `A ⟶ B` exists if and only if
`galoisKernel F G A ≤ galoisKernel F G B`. -/
theorem nonempty_hom_iff_galoisKernel_le {A B : C} [IsGalois A] [IsGalois B] :
    Nonempty (A ⟶ B) ↔ galoisKernel F G A ≤ galoisKernel F G B := by
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected F A
  obtain ⟨b⟩ := nonempty_fiber_of_isConnected F B
  rw [nonempty_hom_iff_exists_openStabilizer_le_conj F G a b,
    openStabilizer_toSubgroup_eq_galoisKernel F G A a,
    openStabilizer_toSubgroup_eq_galoisKernel F G B b]
  simp only [normal_map_conj_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨1, h⟩⟩

/-- Galois objects `A, B : C` are isomorphic if and only if
`galoisKernel F G A = galoisKernel F G B`. -/
theorem nonempty_iso_iff_galoisKernel_eq {A B : C} [IsGalois A] [IsGalois B] :
    Nonempty (A ≅ B) ↔ galoisKernel F G A = galoisKernel F G B := by
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected F A
  obtain ⟨b⟩ := nonempty_fiber_of_isConnected F B
  rw [nonempty_iso_iff_exists_openStabilizer_eq_conj F G a b,
    openStabilizer_toSubgroup_eq_galoisKernel F G A a,
    openStabilizer_toSubgroup_eq_galoisKernel F G B b]
  simp only [normal_map_conj_eq]
  exact ⟨fun ⟨_, h⟩ ↦ OpenNormalSubgroup.toSubgroup_injective h,
    fun h ↦ ⟨1, congrArg (fun K ↦ K.toOpenSubgroup.toSubgroup) h⟩⟩

/-- Chosen Galois object realizing an open normal subgroup `N : OpenNormalSubgroup G`. -/
noncomputable def galoisObjectOfOpenNormalSubgroup (N : OpenNormalSubgroup G) : GaloisObject C :=
  let P := pointedConnectedObjectOfOpenSubgroup F G N.toOpenSubgroup
  have hN : (openStabilizer F G P.obj P.pt).toSubgroup.Normal := by
    rw [congrArg OpenSubgroup.toSubgroup
      (openStabilizer_pointedConnectedObjectOfOpenSubgroup F G N.toOpenSubgroup)]
    exact N.isNormal'
  { obj := P.obj
    isGalois := (isGalois_iff_normal_openStabilizer F G P.pt).mpr hN }

/-- The open normal Galois kernel of `galoisObjectOfOpenNormalSubgroup F G N` equals `N`. -/
@[simp]
theorem galoisKernel_galoisObjectOfOpenNormalSubgroup (N : OpenNormalSubgroup G) :
    galoisKernel F G (galoisObjectOfOpenNormalSubgroup F G N).obj = N := by
  let P := pointedConnectedObjectOfOpenSubgroup F G N.toOpenSubgroup
  have : IsGalois P.obj := (galoisObjectOfOpenNormalSubgroup F G N).isGalois
  have h1 : (galoisKernel F G P.obj).toOpenSubgroup = N.toOpenSubgroup :=
    (openStabilizer_eq_galoisKernel F G P.obj P.pt).symm.trans
      (openStabilizer_pointedConnectedObjectOfOpenSubgroup F G N.toOpenSubgroup)
  exact OpenNormalSubgroup.toSubgroup_injective (congrArg OpenSubgroup.toSubgroup h1)

/-- The intrinsic degree of `galoisObjectOfOpenNormalSubgroup F G N` equals `[G : N]`. -/
@[simp]
theorem degree_galoisObjectOfOpenNormalSubgroup (N : OpenNormalSubgroup G) :
    GaloisCategory.degree (galoisObjectOfOpenNormalSubgroup F G N).obj = N.toSubgroup.index :=
  degree_pointedConnectedObjectOfOpenSubgroup F G N.toOpenSubgroup

/-- Canonical order isomorphism `ThinSkeleton (GaloisObject C) ≃o OpenNormalSubgroup G` sending
each isomorphism class `[A]` of Galois objects to `galoisKernel F G A.obj`. -/
noncomputable def normalGaloisCorrespondence :
    ThinSkeleton (GaloisObject C) ≃o OpenNormalSubgroup G where
  toFun := Quotient.lift (s := isIsomorphicSetoid (GaloisObject C))
    (fun A : GaloisObject C ↦ galoisKernel F G A.obj)
    (fun A B ⟨e⟩ ↦
      (nonempty_iso_iff_galoisKernel_eq F G (A := A.obj) (B := B.obj)).mp
        ⟨GaloisObject.isoEquiv e⟩)
  invFun N := ThinSkeleton.mk (galoisObjectOfOpenNormalSubgroup F G N)
  left_inv := Quotient.ind fun A ↦ Quotient.sound <|
    (GaloisObject.isoEquiv.nonempty_congr).mpr <|
      (nonempty_iso_iff_galoisKernel_eq F G (A := _) (B := A.obj)).mpr
        (galoisKernel_galoisObjectOfOpenNormalSubgroup F G (galoisKernel F G A.obj))
  right_inv N := galoisKernel_galoisObjectOfOpenNormalSubgroup F G N
  map_rel_iff' {a b} := Quotient.inductionOn₂ a b fun A B ↦
    (nonempty_hom_iff_galoisKernel_le F G (A := A.obj) (B := B.obj)).symm

/-- Defining equation for `normalGaloisCorrespondence F G`. -/
theorem normalGaloisCorrespondence_def (x : ThinSkeleton (GaloisObject C)) :
    normalGaloisCorrespondence F G x =
      Quotient.lift (s := isIsomorphicSetoid (GaloisObject C))
        (fun A : GaloisObject C ↦ galoisKernel F G A.obj)
        (fun A B ⟨e⟩ ↦
          (nonempty_iso_iff_galoisKernel_eq F G (A := A.obj) (B := B.obj)).mp
            ⟨GaloisObject.isoEquiv e⟩) x := rfl

/-- `normalGaloisCorrespondence F G` maps `ThinSkeleton.mk A` to `galoisKernel F G A.obj`. -/
@[simp]
theorem normalGaloisCorrespondence_mk (A : GaloisObject C) :
    normalGaloisCorrespondence F G (ThinSkeleton.mk A) = galoisKernel F G A.obj := by rfl

/-- `(normalGaloisCorrespondence F G).symm` maps `N` to the class of
`galoisObjectOfOpenNormalSubgroup F G N`. -/
@[simp]
theorem normalGaloisCorrespondence_symm_apply (N : OpenNormalSubgroup G) :
    (normalGaloisCorrespondence F G).symm N =
      ThinSkeleton.mk (galoisObjectOfOpenNormalSubgroup F G N) := by rfl

/-- Evaluation homomorphism `G →* (Aut A)ᵐᵒᵖ` sending `g : G` to the unique `σ_g : Aut A` with
`F.map σ_g.asIso.hom a = g • a`. -/
noncomputable def toAutOpHom (A : C) [IsGalois A] (a : F.obj A) : G →* (Aut A)ᵐᵒᵖ where
  toFun g := MulOpposite.op ((evaluationEquivOfIsGalois F A a).symm (g • a))
  map_one' := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_op, MulOpposite.unop_one]
    apply evaluation_aut_injective_of_isConnected F A a
    dsimp only
    rw [evaluationEquivOfIsGalois_symm_fiber, one_smul, Aut.one_asIso, Iso.refl_hom,
      F.map_id, FintypeCat.id_apply]
  map_mul' g h := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_op, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op]
    apply evaluation_aut_injective_of_isConnected F A a
    let σg : Aut A := (evaluationEquivOfIsGalois F A a).symm (g • a)
    let σh : Aut A := (evaluationEquivOfIsGalois F A a).symm (h • a)
    calc F.map ((evaluationEquivOfIsGalois F A a).symm ((g * h) • a)).asIso.hom a
        = (g * h) • a := evaluationEquivOfIsGalois_symm_fiber F A a ((g * h) • a)
      _ = g • (h • a) := mul_smul g h a
      _ = g • F.map σh.asIso.hom a := by
          rw [show F.map σh.asIso.hom a = h • a from
            evaluationEquivOfIsGalois_symm_fiber F A a (h • a)]
      _ = F.map σh.asIso.hom (g • a) := (IsNaturalSMul.naturality g σh.asIso.hom a).symm
      _ = F.map σh.asIso.hom (F.map σg.asIso.hom a) := by
          rw [show F.map σg.asIso.hom a = g • a from
            evaluationEquivOfIsGalois_symm_fiber F A a (g • a)]
      _ = F.map (σh * σg).asIso.hom a := by
          rw [Aut.mul_asIso, Iso.trans_hom, F.map_comp, FintypeCat.comp_apply]

private lemma toAutOpHom_surjective (A : C) [IsGalois A] (a : F.obj A) :
    Function.Surjective (toAutOpHom F G A a) := fun τ ↦ by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a (F.map (MulOpposite.unop τ).asIso.hom a)
  refine ⟨g, MulOpposite.unop_injective ?_⟩
  change (evaluationEquivOfIsGalois F A a).symm (g • a) = MulOpposite.unop τ
  apply evaluation_aut_injective_of_isConnected F A a
  dsimp only
  rw [evaluationEquivOfIsGalois_symm_fiber, hg]

private lemma galoisKernel_toSubgroup_eq_ker_toAutOpHom (A : C) [IsGalois A] (a : F.obj A) :
    (galoisKernel F G A).toSubgroup = (toAutOpHom F G A a).ker := by
  rw [← openStabilizer_toSubgroup_eq_galoisKernel F G A a]
  ext g
  rw [OpenSubgroup.mem_toSubgroup, mem_openStabilizer_iff, MonoidHom.mem_ker,
    ← MulOpposite.unop_inj, MulOpposite.unop_one]
  change g • a = a ↔ (evaluationEquivOfIsGalois F A a).symm (g • a) = 1
  refine ⟨fun hg ↦ ?_, fun h ↦ ?_⟩
  · apply evaluation_aut_injective_of_isConnected F A a
    dsimp only
    rw [evaluationEquivOfIsGalois_symm_fiber, hg, Aut.one_asIso, Iso.refl_hom, F.map_id,
      FintypeCat.id_apply]
  · have h1 := congrArg (evaluationEquivOfIsGalois F A a) h
    simpa [evaluationEquivOfIsGalois_apply] using h1

/-- Canonical finite group isomorphism `G ⧸ (galoisKernel F G A).toSubgroup ≃* (Aut A)ᵐᵒᵖ` for a
Galois object `A : C` and basepoint `a : F.obj A`, sending `g` to the unique `σ_g : Aut A` with
`F.map σ_g.asIso.hom a = g • a`. -/
noncomputable def quotientGaloisKernelMulEquivAutOp (A : C) [IsGalois A] (a : F.obj A) :
    (G ⧸ (galoisKernel F G A).toSubgroup) ≃* (Aut A)ᵐᵒᵖ :=
  QuotientGroup.liftEquiv (galoisKernel F G A).toSubgroup
    (φ := toAutOpHom F G A a)
    (by exact toAutOpHom_surjective F G A a)
    (by exact galoisKernel_toSubgroup_eq_ker_toAutOpHom F G A a)

/-- Explicit formula for `quotientGaloisKernelMulEquivAutOp F G A a` on coset representatives. -/
theorem quotientGaloisKernelMulEquivAutOp_mk (A : C) [IsGalois A] (a : F.obj A) (g : G) :
    quotientGaloisKernelMulEquivAutOp F G A a (g : G ⧸ (galoisKernel F G A).toSubgroup) =
      MulOpposite.op ((evaluationEquivOfIsGalois F A a).symm (g • a)) := by rfl

/-- Evaluating the automorphism of `A` attached to `(g : G ⧸ (galoisKernel F G A).toSubgroup)` at
`a : F.obj A` recovers `g • a`. -/
@[simp]
theorem quotientGaloisKernelMulEquivAutOp_mk_smul (A : C) [IsGalois A] (a : F.obj A) (g : G) :
    F.map (MulOpposite.unop
      (quotientGaloisKernelMulEquivAutOp F G A a
        (g : G ⧸ (galoisKernel F G A).toSubgroup))).asIso.hom a = g • a :=
  evaluationEquivOfIsGalois_symm_fiber F A a (g • a)

/-- The finite quotient group `G ⧸ (galoisKernel F G A).toSubgroup` of a Galois object `A` has
order `GaloisCategory.degree A`. -/
@[simp]
theorem card_quotientGaloisKernel_eq_degree (A : C) [IsGalois A] :
    Nat.card (G ⧸ (galoisKernel F G A).toSubgroup) = GaloisCategory.degree A := by
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected F A
  calc Nat.card (G ⧸ (galoisKernel F G A).toSubgroup)
      = Nat.card (Aut A)ᵐᵒᵖ :=
        Nat.card_congr (quotientGaloisKernelMulEquivAutOp F G A a).toEquiv
    _ = Nat.card (Aut A) := Nat.card_congr MulOpposite.opEquiv.symm
    _ = GaloisCategory.degree A := card_aut_eq_degree_of_isGalois A

end NormalCorrespondence

end PreGaloisCategory

/-! ### 4. Domain-Authentic `[Nontrivial]` $S_3$ Witnesses -/

namespace GaloisCategory
section PermThreeWitnesses

open scoped GaloisCategory

/-- In `Action FintypeCat.{0} (Equiv.Perm (Fin 3))`, the connected degree-`3` object
`stdPermThreeAction` has a **non-normal** point stabilizer at `(0 : Fin 3)`. -/
theorem not_normal_openStabilizer_stdPermThreeAction :
    ¬ (openStabilizer (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3)))
        (Aut (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))))
        stdPermThreeAction (0 : Fin 3)).toSubgroup.Normal := by
  let F₀ := Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))
  let pt₀ : F₀.obj stdPermThreeAction := (0 : Fin 3)
  rw [← isGalois_iff_normal_openStabilizer F₀ (Aut F₀) (X := stdPermThreeAction) pt₀]
  exact not_isGalois_stdPermThreeAction

/-- The left-regular Galois object `regPermThreeAction` of `Action FintypeCat.{0}
(Equiv.Perm (Fin 3))` has trivial Galois kernel in the automorphism group of the forgetful fiber
functor. -/
theorem galoisKernel_regPermThreeAction_toSubgroup_eq_bot :
    (galoisKernel (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3)))
      (Aut (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))))
      regPermThreeAction).toSubgroup = ⊥ := by
  let F₀ := Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))
  let R : Action FintypeCat.{0} (Equiv.Perm (Fin 3)) :=
    Action.FintypeCat.ofMulAction (Equiv.Perm (Fin 3)) (FintypeCat.of (Equiv.Perm (Fin 3)))
  let oneR : F₀.obj R := (1 : Equiv.Perm (Fin 3))
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  rw [regPermThreeAction_def] at hσ
  have hσ1 : σ • oneR = oneR := (mem_galoisKernel_iff F₀ (Aut F₀) R).mp hσ oneR
  refine IsFundamentalGroup.non_trivial (F := F₀) σ fun X x ↦ ?_
  let xV : X.V := x
  let orbHom : R ⟶ X :=
    { hom := FintypeCat.homMk (fun g : Equiv.Perm (Fin 3) ↦ g • xV)
      comm h := FintypeCat.hom_ext _ _ fun g : Equiv.Perm (Fin 3) ↦ mul_smul h g xV }
  have hx : F₀.map orbHom oneR = x := one_smul (Equiv.Perm (Fin 3)) xV
  rw [← hx, mulAction_naturality, hσ1]

/-- The Galois quotient group attached to `regPermThreeAction` has cardinality `6`. -/
theorem card_quotientGaloisKernel_regPermThreeAction :
    Nat.card (Aut (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))) ⧸
      (galoisKernel (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3)))
        (Aut (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))))
        regPermThreeAction).toSubgroup) = 6 := by
  rw [card_quotientGaloisKernel_eq_degree, degree_regPermThreeAction]

private abbrev PermThreeGrp : Type := Equiv.Perm (Fin 3)

private local instance instTopologicalSpacePermThreeGrp : TopologicalSpace PermThreeGrp := ⊥

private local instance instDiscreteTopologyPermThreeGrp : DiscreteTopology PermThreeGrp := ⟨rfl⟩

private local instance instIsTopologicalGroupPermThreeGrp : IsTopologicalGroup PermThreeGrp := ⟨⟩

private local instance instCompactSpacePermThreeGrp : CompactSpace PermThreeGrp :=
  Finite.compactSpace

private local instance instMulActionPermThreeGrpForget (X : Action FintypeCat.{0} PermThreeGrp) :
    MulAction PermThreeGrp ((Action.forget FintypeCat.{0} PermThreeGrp).obj X) :=
  inferInstanceAs (MulAction PermThreeGrp X.V)

private local instance instIsFundamentalGroupPermThreeGrp :
    IsFundamentalGroup (Action.forget FintypeCat.{0} PermThreeGrp) PermThreeGrp where
  naturality g _ _ f x := ConcreteCategory.congr_hom (f.comm g) x
  transitive_of_isGalois X _ := FintypeCat.Action.pretransitive_of_isConnected PermThreeGrp X
  continuous_smul _ := ⟨continuous_of_discreteTopology⟩
  non_trivial' g h := by
    let R : Action FintypeCat.{0} PermThreeGrp :=
      Action.FintypeCat.ofMulAction PermThreeGrp (FintypeCat.of PermThreeGrp)
    have h1 : g * (1 : PermThreeGrp) = 1 := h R (1 : PermThreeGrp)
    rwa [mul_one] at h1

/-- Explicit `[Nontrivial]` witness in `Action FintypeCat.{0} (Equiv.Perm (Fin 3))` with discrete
fundamental group `G = Equiv.Perm (Fin 3)`: `stdPermThreeAction` is connected with `[Nontrivial]`
fiber and non-normal stabilizer at `(0 : Fin 3)`, while `regPermThreeAction` is Galois with
`[Nontrivial]` fiber, trivial normal Galois kernel, and quotient isomorphic to
`(Aut regPermThreeAction)ᵐᵒᵖ` of order `6`. -/
theorem exists_nontrivial_galois_correspondence_witness :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : Nontrivial G)
      (_ : ∀ X, MulAction G ((Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))).obj X))
      (_ : IsFundamentalGroup (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))) G),
      Nontrivial stdPermThreeAction.V ∧
      Nontrivial regPermThreeAction.V ∧
      ¬ (openStabilizer (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))) G
          stdPermThreeAction (0 : Fin 3)).toSubgroup.Normal ∧
      (galoisKernel (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))) G
          regPermThreeAction).toSubgroup = ⊥ ∧
      Nonempty ((G ⧸ (galoisKernel (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))) G
          regPermThreeAction).toSubgroup) ≃* (Aut regPermThreeAction)ᵐᵒᵖ) ∧
      Nat.card (G ⧸ (galoisKernel (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))) G
          regPermThreeAction).toSubgroup) = 6 := by
  let F₀ := Action.forget FintypeCat.{0} PermThreeGrp
  let pt₀ : F₀.obj stdPermThreeAction := (0 : Fin 3)
  have hnotNorm :
      ¬ (openStabilizer F₀ PermThreeGrp stdPermThreeAction pt₀).toSubgroup.Normal := by
    rw [← isGalois_iff_normal_openStabilizer F₀ PermThreeGrp (X := stdPermThreeAction) pt₀]
    exact not_isGalois_stdPermThreeAction
  have hker : (galoisKernel F₀ PermThreeGrp regPermThreeAction).toSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    rw [regPermThreeAction_def] at hg
    have hg1 : g * (1 : PermThreeGrp) = 1 :=
      (mem_galoisKernel_iff F₀ PermThreeGrp _).mp hg (1 : PermThreeGrp)
    rwa [mul_one] at hg1
  have hcard : Nat.card (PermThreeGrp ⧸
      (galoisKernel F₀ PermThreeGrp regPermThreeAction).toSubgroup) = 6 := by
    rw [card_quotientGaloisKernel_eq_degree, degree_regPermThreeAction]
  exact ⟨PermThreeGrp, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hnotNorm, hker,
    ⟨quotientGaloisKernelMulEquivAutOp F₀ PermThreeGrp regPermThreeAction
      (1 : Equiv.Perm (Fin 3))⟩,
    hcard⟩

end PermThreeWitnesses
end GaloisCategory

end CategoryTheory

end
