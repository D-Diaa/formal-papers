module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import PaperLib.AlgebraicGeometry.PerverseSheaves.Recollement
public import Mathlib.CategoryTheory.Simple

import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# BBDG Intermediate Extensions Across Triangulated Recollements

Beilinson–Bernstein–Deligne–Gabber intermediate extension `j_{!*}`, Goresky–MacPherson
stalk-costalk characterization, uniqueness, simplicity preservation, Verdier heart duality
commutation, and product-recollement realizations across a triangulated recollement.

## Main declarations

* `CategoryTheory.Triangulated.Recollement.jStarHeart`, `iLowerStarHeart`, `heartJShriek`,
  `heartJLowerStar`, `jShriekToJLowerStar`, `heartStdToCostd`, `intermediateExtension`,
  `intermediateExtensionπ`, `intermediateExtensionι`, `adjHeartJShriekJStarHeart`,
  `adjJStarHeartHeartJLowerStar`, `jStarIntermediateExtensionIso`, `HasICStalkCostalkBounds`,
  `hasICStalkCostalkBounds_intermediateExtension`, `intermediateExtensionUniqueIso`,
  `existsUnique_hom_intermediateExtension_of_bounds`, `simple_intermediateExtension`,
  `tExact_gluedTStructure_of_verdierDuality`, `hasICStalkCostalkBounds_dualHeart`,
  `dualHeartCompJStarHeartIso`, `dualHeartIntermediateExtensionIso`, `prodHeartJShriekIso`,
  `prodHeartJLowerStarIso`, `prodIntermediateExtensionIso`.
* `CategoryTheory.instSimpleModuleCatSelf`, `simple_derivedCategory_heart_singleFunctor_zero`,
  `CategoryTheory.Triangulated.Recollement.rat_prod_intermediateExtension_witness`.
-/
public section
universe w v u v₁ v₂ v₃ u₁ u₂ u₃
open CategoryTheory Category Limits Pretriangulated ZeroObject
open scoped CategoryTheory.Pretriangulated.Opposite
namespace CategoryTheory
/-- Every division ring `K` viewed as `ModuleCat.of K K` is simple in `ModuleCat.{v} K`. -/
instance instSimpleModuleCatSelf (K : Type v) [DivisionRing K] : Simple (ModuleCat.of K K) :=
  inferInstance

/-- For any simple `S : A`, `S[0]` is simple in the canonical heart of `DerivedCategory A`. -/
theorem simple_derivedCategory_heart_singleFunctor_zero {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (S : A) [Simple S] :
    let t : Triangulated.TStructure (DerivedCategory A) := DerivedCategory.TStructure.t
    Simple (⟨(DerivedCategory.singleFunctor A 0).obj S,
      (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩⟩ : t.heart.FullSubcategory) := by
  let t : Triangulated.TStructure (DerivedCategory A) := DerivedCategory.TStructure.t
  let F := t.heart.lift (DerivedCategory.singleFunctor A 0) fun _ ↦
    (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩
  have : (F ⋙ t.heart.ι).Full := Functor.Full.of_iso (t.heart.liftCompιIso _ _).symm
  have : F.IsEquivalence := { full := .of_comp_faithful F t.heart.ι, essSurj := ⟨fun Y ↦
    have : t.IsLE Y.obj 0 := ((t.mem_heart_iff Y.obj).mp Y.2).1
    have : t.IsGE Y.obj 0 := ((t.mem_heart_iff Y.obj).mp Y.2).2
    let ⟨X, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj 0
    ⟨X, ⟨t.heart.isoMk e.symm⟩⟩⟩ }; exact CategoryTheory.simple_obj F S
end CategoryTheory
namespace CategoryTheory.Triangulated.Recollement
section HeartCohomologyAdjHelpers
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
private def subHomEquiv {D : Type*} [Category* D] (P : ObjectProperty D) (X Y : P.FullSubcategory) :
    (X ⟶ Y) ≃ (X.obj ⟶ Y.obj) := ⟨(·.hom), ObjectProperty.homMk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def homEquivH0LE (t : TStructure C) (X : C) [t.IsLE X 0]
    (G : t.heart.FullSubcategory) : (t.heartCohomology₀.obj X ⟶ G) ≃ (X ⟶ G.obj) where
  toFun φ := inv ((t.truncLEι 0).app X) ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj X) ≫ φ.hom
  invFun ψ := have : t.IsGE G.obj 0 := ((t.mem_heart_iff G.obj).mp G.2).2
    ObjectProperty.homMk (t.descTruncGE ((t.truncLEι 0).app X ≫ ψ) 0)
  left_inv φ := by
    have : t.IsGE G.obj 0 := ((t.mem_heart_iff G.obj).mp G.2).2; apply ObjectProperty.hom_ext
    let φh : (t.truncGE 0).obj ((t.truncLE 0).obj X) ⟶ G.obj := φ.hom
    change t.descTruncGE (_ ≫ _ ≫ _ ≫ φh) 0 = φh
    exact t.from_truncGE_obj_ext (by rw [t.π_descTruncGE, IsIso.hom_inv_id_assoc])
  right_inv ψ := by
    have : t.IsGE G.obj 0 := ((t.mem_heart_iff G.obj).mp G.2).2
    change inv ((t.truncLEι 0).app X) ≫ (t.truncGEπ 0).app _ ≫ t.descTruncGE _ 0 = ψ
    rw [t.π_descTruncGE, IsIso.inv_hom_id_assoc]

private lemma homEquivH0LE_nat_left (t : TStructure C) {X₁ X₂ : C} [t.IsLE X₁ 0] [t.IsLE X₂ 0]
    (u : X₁ ⟶ X₂) (G : t.heart.FullSubcategory) (φ : t.heartCohomology₀.obj X₂ ⟶ G) :
    homEquivH0LE t X₁ G (t.heartCohomology₀.map u ≫ φ) = u ≫ homEquivH0LE t X₂ G φ := by
  let φh : (t.truncGE 0).obj ((t.truncLE 0).obj X₂) ⟶ G.obj := φ.hom
  have hL := (t.truncLEι 0).naturality u; dsimp at hL
  have hπ := t.truncGEπ_naturality 0 ((t.truncLE 0).map u)
  change inv ((t.truncLEι 0).app X₁) ≫ (t.truncGEπ 0).app _ ≫ ((t.truncGE 0).map _ ≫ φh) =
    u ≫ inv ((t.truncLEι 0).app X₂) ≫ (t.truncGEπ 0).app _ ≫ φh
  rw [← cancel_epi ((t.truncLEι 0).app X₁), IsIso.hom_inv_id_assoc, ← assoc, hπ]
  calc ((t.truncLE 0).map u ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj X₂)) ≫ φh
      = ((t.truncLE 0).map u ≫ (t.truncLEι 0).app X₂) ≫ inv ((t.truncLEι 0).app X₂) ≫
          (t.truncGEπ 0).app _ ≫ φh := by rw [assoc, assoc, IsIso.hom_inv_id_assoc]
    _ = _ := by rw [hL, assoc]

private lemma homEquivH0LE_nat_right (t : TStructure C) (X : C) [t.IsLE X 0]
    {G₁ G₂ : t.heart.FullSubcategory} (φ : t.heartCohomology₀.obj X ⟶ G₁) (v : G₁ ⟶ G₂) :
    homEquivH0LE t X G₂ (φ ≫ v) = homEquivH0LE t X G₁ φ ≫ v.hom := by
  let φh : (t.truncGE 0).obj ((t.truncLE 0).obj X) ⟶ G₁.obj := φ.hom
  change inv ((t.truncLEι 0).app X) ≫ _ ≫ (φh ≫ v.hom) = (_ ≫ _ ≫ φh) ≫ v.hom; rw [assoc, assoc]

private noncomputable def homEquivH0GE (t : TStructure C) (G : t.heart.FullSubcategory) (Y : C)
    [t.IsGE Y 0] : (G ⟶ t.heartCohomology₀.obj Y) ≃ (G.obj ⟶ Y) where
  toFun φ := let φh : G.obj ⟶ (t.truncGE 0).obj ((t.truncLE 0).obj Y) := φ.hom
    φh ≫ inv ((t.truncGEπ 0).app ((t.truncLE 0).obj Y)) ≫ (t.truncLEι 0).app Y
  invFun ψ := have : t.IsLE G.obj 0 := ((t.mem_heart_iff G.obj).mp G.2).1
    ObjectProperty.homMk (t.liftTruncLE ψ 0 ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj Y))
  left_inv φ := by
    have : t.IsLE G.obj 0 := ((t.mem_heart_iff G.obj).mp G.2).1; apply ObjectProperty.hom_ext
    let φh : G.obj ⟶ (t.truncGE 0).obj ((t.truncLE 0).obj Y) := φ.hom
    change t.liftTruncLE (φh ≫ _ ≫ _) 0 ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj Y) = φh
    rw [← cancel_mono (inv ((t.truncGEπ 0).app _)), assoc, IsIso.hom_inv_id, comp_id]
    exact t.to_truncLE_obj_ext <| (t.liftTruncLE_ι _ 0).trans (assoc _ _ _).symm
  right_inv ψ := by
    have : t.IsLE G.obj 0 := ((t.mem_heart_iff G.obj).mp G.2).1
    change (t.liftTruncLE ψ 0 ≫ _) ≫ inv ((t.truncGEπ 0).app _) ≫ (t.truncLEι 0).app Y = ψ
    rw [assoc, IsIso.hom_inv_id_assoc, t.liftTruncLE_ι]

private lemma homEquivH0GE_nat_left (t : TStructure C) {G₁ G₂ : t.heart.FullSubcategory}
    (u : G₁ ⟶ G₂) (Y : C) [t.IsGE Y 0] (φ : G₂ ⟶ t.heartCohomology₀.obj Y) :
    homEquivH0GE t G₁ Y (u ≫ φ) = u.hom ≫ homEquivH0GE t G₂ Y φ := by
  let φh : G₂.obj ⟶ (t.truncGE 0).obj ((t.truncLE 0).obj Y) := φ.hom
  change (u.hom ≫ φh) ≫ _ ≫ _ = u.hom ≫ φh ≫ _ ≫ _; rw [assoc]

private lemma homEquivH0GE_nat_right (t : TStructure C) (G : t.heart.FullSubcategory) {Y₁ Y₂ : C}
    [t.IsGE Y₁ 0] [t.IsGE Y₂ 0] (φ : G ⟶ t.heartCohomology₀.obj Y₁) (v : Y₁ ⟶ Y₂) :
    homEquivH0GE t G Y₂ (φ ≫ t.heartCohomology₀.map v) = homEquivH0GE t G Y₁ φ ≫ v := by
  let φh : G.obj ⟶ (t.truncGE 0).obj ((t.truncLE 0).obj Y₁) := φ.hom
  have hπ := t.truncGEπ_naturality 0 ((t.truncLE 0).map v)
  have hL := (t.truncLEι 0).naturality v; dsimp at hL
  change (φh ≫ (t.truncGE 0).map ((t.truncLE 0).map v)) ≫ inv ((t.truncGEπ 0).app _) ≫ _ =
    (φh ≫ inv ((t.truncGEπ 0).app _) ≫ _) ≫ v
  rw [assoc, ← IsIso.inv_hom_id_assoc ((t.truncGEπ 0).app ((t.truncLE 0).obj Y₁))
      ((t.truncGE 0).map _ ≫ _), ← assoc ((t.truncGEπ 0).app _), hπ,
    assoc ((t.truncLE 0).map v), IsIso.hom_inv_id_assoc, hL, assoc, assoc]

private lemma heartCohomology₀_pentagon (t : TStructure C) {X Y : C} [t.IsLE X 0] [t.IsGE Y 0]
    (f : X ⟶ Y) : inv ((t.truncLEι 0).app X) ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj X) ≫
      (t.truncGE 0).map ((t.truncLE 0).map f) ≫
      inv ((t.truncGEπ 0).app ((t.truncLE 0).obj Y)) ≫ (t.truncLEι 0).app Y = f := by
  have hπ := t.truncGEπ_naturality 0 ((t.truncLE 0).map f)
  have hL := (t.truncLEι 0).naturality f; dsimp at hL
  rw [← assoc ((t.truncGEπ 0).app _), hπ, assoc ((t.truncLE 0).map f), IsIso.hom_inv_id_assoc,
    hL, IsIso.inv_hom_id_assoc]
end HeartCohomologyAdjHelpers
section RecollementTheory
variable {D_Z : Type u₁} {D_X : Type u₂} {D_U : Type u₃} [Category.{v₁} D_Z] [Preadditive D_Z]
  [HasZeroObject D_Z] [HasShift D_Z ℤ] [∀ n : ℤ, (shiftFunctor D_Z n).Additive]
  [Pretriangulated D_Z] [Category.{v₂} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [Category.{v₃} D_U]
  [Preadditive D_U] [HasZeroObject D_U] [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive]
  [Pretriangulated D_U] (R : Recollement D_Z D_X D_U)
/-- Canonical comparison natural transformation `j_! ⟹ j_*` in `D_X` across `R`. -/
@[expose] noncomputable def jShriekToJLowerStar : R.jShriek ⟶ R.jLowerStar where
  app B := (R.adjJShriekJStar.homEquiv B _).symm (inv (R.adjJStarJLowerStar.counit.app B))
  naturality {B₁ B₂} f := by
    apply (R.adjJShriekJStar.homEquiv B₁ (R.jLowerStar.obj B₂)).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hnat := R.adjJStarJLowerStar.counit.naturality f; dsimp at hnat
    rw [← cancel_mono (R.adjJStarJLowerStar.counit.app B₂), assoc, assoc, hnat,
      IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, comp_id]

/-- Unfolding identity for `R.jShriekToJLowerStar`. -/
lemma jShriekToJLowerStar_def : R.jShriekToJLowerStar = ⟨fun B ↦ (R.adjJShriekJStar.homEquiv B
    _).symm (inv (R.adjJStarJLowerStar.counit.app B)), R.jShriekToJLowerStar.naturality⟩ := rfl

/-- Component formula for `R.jShriekToJLowerStar.app B`. -/
@[grind =] lemma jShriekToJLowerStar_app (B : D_U) : R.jShriekToJLowerStar.app B =
    (R.adjJShriekJStar.homEquiv B _).symm (inv (R.adjJStarJLowerStar.counit.app B)) := rfl

/-- Applying `j^*` to `R.jShriekToJLowerStar.app B` factors as `(η_B)⁻¹ ≫ (ε_B)⁻¹`. -/
@[simp, grind =] lemma jStar_map_jShriekToJLowerStar_app (B : D_U) :
    R.jStar.map (R.jShriekToJLowerStar.app B) =
      inv (R.adjJShriekJStar.unit.app B) ≫ inv (R.adjJStarJLowerStar.counit.app B) := by
  rw [jShriekToJLowerStar_app, ← cancel_epi (R.adjJShriekJStar.unit.app B), IsIso.hom_inv_id_assoc]
  have h := (R.adjJShriekJStar.homEquiv B (R.jLowerStar.obj B)).apply_symm_apply
    (inv (R.adjJStarJLowerStar.counit.app B)); rwa [Adjunction.homEquiv_unit] at h

/-- Open restriction carries every component of `R.jShriekToJLowerStar` to an isomorphism. -/
instance instIsIsoJStarMapJShriekToJLowerStarApp (B : D_U) :
    IsIso (R.jStar.map (R.jShriekToJLowerStar.app B)) := by
  rw [R.jStar_map_jShriekToJLowerStar_app]; infer_instance
section GluedHeart
variable [_root_.CategoryTheory.IsTriangulated D_X] (t_Z : TStructure D_Z) (t_U : TStructure D_U)
/-- Exact open-restriction functor `j^*_♡` induced by `j^*` on the glued heart. -/
@[expose] noncomputable def jStarHeart :
    (R.gluedTStructure t_Z t_U).heart.FullSubcategory ⥤ t_U.heart.FullSubcategory :=
  R.jStar.mapHeart (R.gluedTStructure t_Z t_U) t_U deriving Functor.Additive

/-- Unfolding identity for `R.jStarHeart t_Z t_U`. -/
lemma jStarHeart_def :
    R.jStarHeart t_Z t_U = R.jStar.mapHeart (R.gluedTStructure t_Z t_U) t_U := rfl

/-- Underlying object of `(R.jStarHeart t_Z t_U).obj G`. -/
@[simp, grind =] lemma jStarHeart_obj_obj (G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory) :
    ((R.jStarHeart t_Z t_U).obj G).obj = R.jStar.obj G.obj := rfl

/-- Underlying morphism of `(R.jStarHeart t_Z t_U).map f`. -/
@[simp, grind =] lemma jStarHeart_map_hom
    {G₁ G₂ : (R.gluedTStructure t_Z t_U).heart.FullSubcategory} (f : G₁ ⟶ G₂) :
    ((R.jStarHeart t_Z t_U).map f).hom = R.jStar.map f.hom := rfl

/-- Exact closed-pushforward functor `i_{* ♡}` induced by `i_*` into the glued heart. -/
@[expose] noncomputable def iLowerStarHeart :
    t_Z.heart.FullSubcategory ⥤ (R.gluedTStructure t_Z t_U).heart.FullSubcategory :=
  R.iLowerStar.mapHeart t_Z (R.gluedTStructure t_Z t_U) deriving Functor.Additive

/-- Unfolding identity for `R.iLowerStarHeart t_Z t_U`. -/
lemma iLowerStarHeart_def :
    R.iLowerStarHeart t_Z t_U = R.iLowerStar.mapHeart t_Z (R.gluedTStructure t_Z t_U) := rfl

/-- Underlying object of `(R.iLowerStarHeart t_Z t_U).obj A`. -/
@[simp, grind =] lemma iLowerStarHeart_obj_obj (A : t_Z.heart.FullSubcategory) :
    ((R.iLowerStarHeart t_Z t_U).obj A).obj = R.iLowerStar.obj A.obj := rfl

/-- Underlying morphism of `(R.iLowerStarHeart t_Z t_U).map f`. -/
@[simp, grind =] lemma iLowerStarHeart_map_hom {A₁ A₂ : t_Z.heart.FullSubcategory} (f : A₁ ⟶ A₂) :
    ((R.iLowerStarHeart t_Z t_U).map f).hom = R.iLowerStar.map f.hom := rfl

/-- Closed pushforward `R.iLowerStarHeart t_Z t_U` on hearts is faithful. -/
instance instFaithfulILowerStarHeart : (R.iLowerStarHeart t_Z t_U).Faithful where
  map_injective {_ _ _ _} h := ObjectProperty.hom_ext _ <|
    R.iLowerStar.map_injective (by simpa [iLowerStarHeart_map_hom] using congrArg (·.hom) h)

/-- Closed pushforward `R.iLowerStarHeart t_Z t_U` on hearts is full. -/
instance instFullILowerStarHeart : (R.iLowerStarHeart t_Z t_U).Full where
  map_surjective g := ⟨ObjectProperty.homMk (R.iLowerStar.preimage g.hom),
    ObjectProperty.hom_ext _ (R.iLowerStar.map_preimage g.hom)⟩

/-- Open restriction `R.jStarHeart` vanishes on every closed pushforward `R.iLowerStarHeart A`. -/
theorem isZero_jStarHeart_iLowerStarHeart (A : t_Z.heart.FullSubcategory) :
    IsZero ((R.jStarHeart t_Z t_U).obj ((R.iLowerStarHeart t_Z t_U).obj A)) :=
  IsZero.of_full_of_faithful_of_isZero t_U.heart.ι _ (R.isZero_jStar_iLowerStar A.obj)

/-- Heart standard extension functor `^p j_! = H^0_{t_X} ∘ j_! ∘ ι_U`. -/
@[expose] noncomputable def heartJShriek :
    t_U.heart.FullSubcategory ⥤ (R.gluedTStructure t_Z t_U).heart.FullSubcategory :=
  t_U.heart.ι ⋙ R.jShriek ⋙ (R.gluedTStructure t_Z t_U).heartCohomology₀ deriving Functor.Additive

/-- Unfolding identity for `R.heartJShriek t_Z t_U`. -/
lemma heartJShriek_def : R.heartJShriek t_Z t_U =
    t_U.heart.ι ⋙ R.jShriek ⋙ (R.gluedTStructure t_Z t_U).heartCohomology₀ := rfl

/-- Object action of `R.heartJShriek t_Z t_U`. -/
@[simp, grind =] lemma heartJShriek_obj (F : t_U.heart.FullSubcategory) :
    (R.heartJShriek t_Z t_U).obj F =
      (R.gluedTStructure t_Z t_U).heartCohomology₀.obj (R.jShriek.obj F.obj) := rfl

/-- Morphism action of `R.heartJShriek t_Z t_U`. -/
@[simp, grind =] lemma heartJShriek_map {F₁ F₂ : t_U.heart.FullSubcategory} (f : F₁ ⟶ F₂) :
    (R.heartJShriek t_Z t_U).map f =
      (R.gluedTStructure t_Z t_U).heartCohomology₀.map (R.jShriek.map f.hom) := rfl

/-- Heart costandard extension functor `^p j_* = H^0_{t_X} ∘ j_* ∘ ι_U`. -/
@[expose] noncomputable def heartJLowerStar :
    t_U.heart.FullSubcategory ⥤ (R.gluedTStructure t_Z t_U).heart.FullSubcategory :=
  t_U.heart.ι ⋙ R.jLowerStar ⋙ (R.gluedTStructure t_Z t_U).heartCohomology₀
  deriving Functor.Additive

/-- Unfolding identity for `R.heartJLowerStar t_Z t_U`. -/
lemma heartJLowerStar_def : R.heartJLowerStar t_Z t_U =
    t_U.heart.ι ⋙ R.jLowerStar ⋙ (R.gluedTStructure t_Z t_U).heartCohomology₀ := rfl

/-- Object action of `R.heartJLowerStar t_Z t_U`. -/
@[simp, grind =] lemma heartJLowerStar_obj (F : t_U.heart.FullSubcategory) :
    (R.heartJLowerStar t_Z t_U).obj F =
      (R.gluedTStructure t_Z t_U).heartCohomology₀.obj (R.jLowerStar.obj F.obj) := rfl

/-- Morphism action of `R.heartJLowerStar t_Z t_U`. -/
@[simp, grind =] lemma heartJLowerStar_map {F₁ F₂ : t_U.heart.FullSubcategory} (f : F₁ ⟶ F₂) :
    (R.heartJLowerStar t_Z t_U).map f =
      (R.gluedTStructure t_Z t_U).heartCohomology₀.map (R.jLowerStar.map f.hom) := rfl

/-- Canonical standard-to-costandard natural transformation `γ : ^p j_! ⟹ ^p j_*`. -/
@[expose] noncomputable def heartStdToCostd : R.heartJShriek t_Z t_U ⟶ R.heartJLowerStar t_Z t_U :=
  Functor.whiskerLeft t_U.heart.ι
    (Functor.whiskerRight R.jShriekToJLowerStar (R.gluedTStructure t_Z t_U).heartCohomology₀)

/-- Unfolding identity for `R.heartStdToCostd t_Z t_U`. -/
lemma heartStdToCostd_def : R.heartStdToCostd t_Z t_U = Functor.whiskerLeft t_U.heart.ι
    (Functor.whiskerRight R.jShriekToJLowerStar (R.gluedTStructure t_Z t_U).heartCohomology₀) := rfl

/-- Component formula for `(R.heartStdToCostd t_Z t_U).app F`. -/
@[simp, grind =] lemma heartStdToCostd_app (F : t_U.heart.FullSubcategory) :
    (R.heartStdToCostd t_Z t_U).app F =
      (R.gluedTStructure t_Z t_U).heartCohomology₀.map (R.jShriekToJLowerStar.app F.obj) := rfl

private noncomputable abbrev stdToCostdArr {F₁ F₂ : t_U.heart.FullSubcategory} (f : F₁ ⟶ F₂) :
    Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₁) ⟶ Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₂) :=
  Arrow.homMk (f := Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₁))
    (g := Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₂)) ((R.heartJShriek t_Z t_U).map f)
    ((R.heartJLowerStar t_Z t_U).map f) ((R.heartStdToCostd t_Z t_U).naturality f)

/-- The Beilinson–Bernstein–Deligne–Gabber intermediate extension functor `j_{!*}`. -/
@[expose] noncomputable def intermediateExtension :
    t_U.heart.FullSubcategory ⥤ (R.gluedTStructure t_Z t_U).heart.FullSubcategory where
  obj F := image ((R.heartStdToCostd t_Z t_U).app F)
  map {F₁ F₂} f := image.map (Arrow.homMk (f := Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₁))
    (g := Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₂)) ((R.heartJShriek t_Z t_U).map f)
    ((R.heartJLowerStar t_Z t_U).map f) ((R.heartStdToCostd t_Z t_U).naturality f))
  map_id F := by
    have h : stdToCostdArr R t_Z t_U (𝟙 F) =
        𝟙 (Arrow.mk ((R.heartStdToCostd t_Z t_U).app F)) := by ext <;> simp [stdToCostdArr]
    change image.map (stdToCostdArr R t_Z t_U (𝟙 F)) = _; rw [h, image.map_id]; rfl
  map_comp f g := by
    have h : stdToCostdArr R t_Z t_U (f ≫ g) =
        stdToCostdArr R t_Z t_U f ≫ stdToCostdArr R t_Z t_U g := by ext <;> simp [stdToCostdArr]
    change image.map (stdToCostdArr R t_Z t_U (f ≫ g)) = _; rw [h, image.map_comp]

/-- Unfolding identity for `R.intermediateExtension t_Z t_U`. -/
lemma intermediateExtension_def : R.intermediateExtension t_Z t_U =
    { obj := fun F ↦ image ((R.heartStdToCostd t_Z t_U).app F)
      map := (R.intermediateExtension t_Z t_U).map
      map_id := (R.intermediateExtension t_Z t_U).map_id
      map_comp := (R.intermediateExtension t_Z t_U).map_comp } := rfl

/-- Object action of `R.intermediateExtension t_Z t_U` as
`image ((R.heartStdToCostd t_Z t_U).app F)`. -/
@[grind =] lemma intermediateExtension_obj (F : t_U.heart.FullSubcategory) :
    (R.intermediateExtension t_Z t_U).obj F = image ((R.heartStdToCostd t_Z t_U).app F) := rfl

/-- Canonical quotient natural transformation `π : ^p j_! ⟹ j_{!*}`. -/
@[expose] noncomputable def intermediateExtensionπ :
    R.heartJShriek t_Z t_U ⟶ R.intermediateExtension t_Z t_U where
  app F := factorThruImage ((R.heartStdToCostd t_Z t_U).app F)
  naturality {F₁ F₂} f := (image.factor_map
    (Arrow.homMk (f := Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₁))
      (g := Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₂)) ((R.heartJShriek t_Z t_U).map f)
      ((R.heartJLowerStar t_Z t_U).map f) ((R.heartStdToCostd t_Z t_U).naturality f))).symm

/-- Unfolding identity for `R.intermediateExtensionπ t_Z t_U`. -/
lemma intermediateExtensionπ_def : R.intermediateExtensionπ t_Z t_U = ⟨fun F ↦ factorThruImage
    ((R.heartStdToCostd t_Z t_U).app F), (R.intermediateExtensionπ t_Z t_U).naturality⟩ := rfl

/-- Component formula for `(R.intermediateExtensionπ t_Z t_U).app F`. -/
@[grind =] lemma intermediateExtensionπ_app (F : t_U.heart.FullSubcategory) :
    (R.intermediateExtensionπ t_Z t_U).app F =
      factorThruImage ((R.heartStdToCostd t_Z t_U).app F) := rfl

/-- Every component `π_F : ^p j_! F ⟶ j_{!*} F` is an epimorphism. -/
instance instEpiIntermediateExtensionπApp (F : t_U.heart.FullSubcategory) :
    Epi ((R.intermediateExtensionπ t_Z t_U).app F) :=
  inferInstanceAs (Epi (factorThruImage ((R.heartStdToCostd t_Z t_U).app F)))

/-- Canonical subobject natural transformation `ι : j_{!*} ⟹ ^p j_*`. -/
@[expose] noncomputable def intermediateExtensionι :
    R.intermediateExtension t_Z t_U ⟶ R.heartJLowerStar t_Z t_U where
  app F := image.ι ((R.heartStdToCostd t_Z t_U).app F)
  naturality {F₁ F₂} f := image.map_ι
    (Arrow.homMk (f := Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₁))
      (g := Arrow.mk ((R.heartStdToCostd t_Z t_U).app F₂)) ((R.heartJShriek t_Z t_U).map f)
      ((R.heartJLowerStar t_Z t_U).map f) ((R.heartStdToCostd t_Z t_U).naturality f))

/-- Unfolding identity for `R.intermediateExtensionι t_Z t_U`. -/
lemma intermediateExtensionι_def : R.intermediateExtensionι t_Z t_U = ⟨fun F ↦ image.ι
    ((R.heartStdToCostd t_Z t_U).app F), (R.intermediateExtensionι t_Z t_U).naturality⟩ := rfl

/-- Component formula for `(R.intermediateExtensionι t_Z t_U).app F`. -/
@[grind =] lemma intermediateExtensionι_app (F : t_U.heart.FullSubcategory) :
    (R.intermediateExtensionι t_Z t_U).app F = image.ι ((R.heartStdToCostd t_Z t_U).app F) := rfl

/-- Every component `ι_F : j_{!*} F ⟶ ^p j_* F` is a monomorphism. -/
instance instMonoIntermediateExtensionιApp (F : t_U.heart.FullSubcategory) :
    Mono ((R.intermediateExtensionι t_Z t_U).app F) :=
  inferInstanceAs (Mono (image.ι ((R.heartStdToCostd t_Z t_U).app F)))

/-- Canonical epic–monic factorization `π_F ≫ ι_F = γ_F` through `j_{!*} F`. -/
@[reassoc (attr := simp)] theorem intermediateExtension_fac (F : t_U.heart.FullSubcategory) :
    (R.intermediateExtensionπ t_Z t_U).app F ≫ (R.intermediateExtensionι t_Z t_U).app F =
      (R.heartStdToCostd t_Z t_U).app F := image.fac ((R.heartStdToCostd t_Z t_U).app F)

/-- Naturality of `ι : j_{!*} ⟹ ^p j_*` on morphisms. -/
@[reassoc (attr := simp)] theorem intermediateExtension_map_comp_ι
    {F₁ F₂ : t_U.heart.FullSubcategory} (f : F₁ ⟶ F₂) :
    (R.intermediateExtension t_Z t_U).map f ≫ (R.intermediateExtensionι t_Z t_U).app F₂ =
      (R.intermediateExtensionι t_Z t_U).app F₁ ≫ (R.heartJLowerStar t_Z t_U).map f :=
  (R.intermediateExtensionι t_Z t_U).naturality f

/-- Naturality of `π : ^p j_! ⟹ j_{!*}` on morphisms. -/
@[reassoc (attr := simp)] theorem π_comp_intermediateExtension_map
    {F₁ F₂ : t_U.heart.FullSubcategory} (f : F₁ ⟶ F₂) :
    (R.intermediateExtensionπ t_Z t_U).app F₁ ≫ (R.intermediateExtension t_Z t_U).map f =
      (R.heartJShriek t_Z t_U).map f ≫ (R.intermediateExtensionπ t_Z t_U).app F₂ :=
  ((R.intermediateExtensionπ t_Z t_U).naturality f).symm

/-- The intermediate extension functor `j_{!*}` sends zero objects to zero objects. -/
theorem isZero_intermediateExtension_of_isZero {F : t_U.heart.FullSubcategory} (hF : IsZero F) :
    IsZero ((R.intermediateExtension t_Z t_U).obj F) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((R.intermediateExtensionι t_Z t_U).app F), id_comp,
    zero_comp]; exact ((R.heartJLowerStar t_Z t_U).map_isZero hF).eq_of_tgt _ _

/-- The intermediate extension functor `j_{!*}` preserves zero morphisms. -/
instance instPreservesZeroMorphismsIntermediateExtension :
    (R.intermediateExtension t_Z t_U).PreservesZeroMorphisms where
  map_zero _ F₂ := by rw [← cancel_mono ((R.intermediateExtensionι t_Z t_U).app F₂),
      intermediateExtension_map_comp_ι, Functor.map_zero, comp_zero, zero_comp]

/-- Left heart adjunction `^p j_! ⊣ j^*_♡`. -/
noncomputable def adjHeartJShriekJStarHeart : R.heartJShriek t_Z t_U ⊣ R.jStarHeart t_Z t_U :=
  let t_X := R.gluedTStructure t_Z t_U
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G ↦
        have : t_U.IsLE F.obj 0 := ((t_U.mem_heart_iff F.obj).mp F.2).1
        have : t_X.IsLE (R.jShriek.obj F.obj) 0 := Functor.RightTExact.isLE_obj _ t_U t_X F.obj 0
        (homEquivH0LE t_X (R.jShriek.obj F.obj) G).trans ((R.adjJShriekJStar.homEquiv F.obj
          G.obj).trans (subHomEquiv t_U.heart F ((R.jStarHeart t_Z t_U).obj G)).symm)
      homEquiv_naturality_left_symm := fun {F₁ F₂ G} f g ↦ by
        have : t_U.IsLE F₁.obj 0 := ((t_U.mem_heart_iff _).mp F₁.2).1
        have : t_U.IsLE F₂.obj 0 := ((t_U.mem_heart_iff _).mp F₂.2).1
        have : t_X.IsLE (R.jShriek.obj F₁.obj) 0 := Functor.RightTExact.isLE_obj _ t_U t_X F₁.obj 0
        have : t_X.IsLE (R.jShriek.obj F₂.obj) 0 := Functor.RightTExact.isLE_obj _ t_U t_X F₂.obj 0
        let e₁ := homEquivH0LE t_X (R.jShriek.obj F₁.obj) G
        let e₂ := homEquivH0LE t_X (R.jShriek.obj F₂.obj) G; apply e₁.injective
        change e₁ (e₁.symm ((R.adjJShriekJStar.homEquiv F₁.obj G.obj).symm (f.hom ≫ g.hom))) =
          e₁ (t_X.heartCohomology₀.map (R.jShriek.map f.hom) ≫
            e₂.symm ((R.adjJShriekJStar.homEquiv F₂.obj G.obj).symm g.hom))
        rw [homEquivH0LE_nat_left, e₁.apply_symm_apply, e₂.apply_symm_apply]
        exact R.adjJShriekJStar.homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right := fun {F G₁ G₂} f g ↦ by
        have : t_U.IsLE F.obj 0 := ((t_U.mem_heart_iff F.obj).mp F.2).1
        have : t_X.IsLE (R.jShriek.obj F.obj) 0 := Functor.RightTExact.isLE_obj _ t_U t_X F.obj 0
        apply ObjectProperty.hom_ext; let f' : t_X.heartCohomology₀.obj _ ⟶ G₁ := f
        change R.adjJShriekJStar.homEquiv F.obj G₂.obj (homEquivH0LE t_X _ G₂ (f' ≫ g)) =
          R.adjJShriekJStar.homEquiv F.obj G₁.obj (homEquivH0LE t_X _ G₁ f') ≫ R.jStar.map g.hom
        rw [homEquivH0LE_nat_right, R.adjJShriekJStar.homEquiv_naturality_right] }

/-- Right heart adjunction `j^*_♡ ⊣ ^p j_*`. -/
noncomputable def adjJStarHeartHeartJLowerStar : R.jStarHeart t_Z t_U ⊣ R.heartJLowerStar t_Z t_U :=
  let t_X := R.gluedTStructure t_Z t_U
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        have : t_U.IsGE F.obj 0 := ((t_U.mem_heart_iff F.obj).mp F.2).2
        have : t_X.IsGE (R.jLowerStar.obj F.obj) 0 := Functor.LeftTExact.isGE_obj _ t_U t_X F.obj 0
        (subHomEquiv t_U.heart ((R.jStarHeart t_Z t_U).obj G) F).trans ((R.adjJStarJLowerStar
          |>.homEquiv G.obj F.obj).trans (homEquivH0GE t_X G (R.jLowerStar.obj F.obj)).symm)
      homEquiv_naturality_left_symm := fun {G₁ G₂ F} g f ↦ by
        have : t_U.IsGE F.obj 0 := ((t_U.mem_heart_iff F.obj).mp F.2).2
        have : t_X.IsGE (R.jLowerStar.obj F.obj) 0 := Functor.LeftTExact.isGE_obj _ t_U t_X F.obj 0
        apply ObjectProperty.hom_ext; let f' : G₂ ⟶ t_X.heartCohomology₀.obj _ := f
        change (R.adjJStarJLowerStar.homEquiv G₁.obj F.obj).symm (homEquivH0GE t_X G₁ _ (g ≫ f')) =
          R.jStar.map g.hom ≫ (R.adjJStarJLowerStar.homEquiv G₂.obj F.obj).symm
            (homEquivH0GE t_X G₂ _ f')
        rw [homEquivH0GE_nat_left, R.adjJStarJLowerStar.homEquiv_naturality_left_symm]
      homEquiv_naturality_right := fun {G F₁ F₂} f g ↦ by
        have : t_U.IsGE F₁.obj 0 := ((t_U.mem_heart_iff F₁.obj).mp F₁.2).2
        have : t_U.IsGE F₂.obj 0 := ((t_U.mem_heart_iff F₂.obj).mp F₂.2).2
        have : t_X.IsGE (R.jLowerStar.obj F₁.obj) 0 := Functor.LeftTExact.isGE_obj _ t_U t_X _ 0
        have : t_X.IsGE (R.jLowerStar.obj F₂.obj) 0 := Functor.LeftTExact.isGE_obj _ t_U t_X _ 0
        let e₁ := homEquivH0GE t_X G (R.jLowerStar.obj F₁.obj)
        let e₂ := homEquivH0GE t_X G (R.jLowerStar.obj F₂.obj); apply e₂.injective
        change e₂ (e₂.symm ((R.adjJStarJLowerStar.homEquiv G.obj F₂.obj) (f.hom ≫ g.hom))) =
          e₂ (e₁.symm ((R.adjJStarJLowerStar.homEquiv G.obj F₁.obj) f.hom) ≫
            t_X.heartCohomology₀.map (R.jLowerStar.map g.hom))
        rw [homEquivH0GE_nat_right, e₁.apply_symm_apply, e₂.apply_symm_apply]
        exact R.adjJStarJLowerStar.homEquiv_naturality_right f.hom g.hom }

/-- Heart standard extensions have no non-zero morphisms to closed pushforwards. -/
theorem hom_heartJShriek_iLowerStarHeart_eq_zero (F : t_U.heart.FullSubcategory) (A)
    (f : (R.heartJShriek t_Z t_U).obj F ⟶ (R.iLowerStarHeart t_Z t_U).obj A) : f = 0 :=
  ((R.adjHeartJShriekJStarHeart t_Z t_U).homEquiv F _).injective
    ((R.isZero_jStarHeart_iLowerStarHeart t_Z t_U A).eq_of_tgt _ _)

/-- Closed pushforwards have no non-zero morphisms to heart costandard extensions. -/
theorem hom_iLowerStarHeart_heartJLowerStar_eq_zero (A : t_Z.heart.FullSubcategory) (F)
    (f : (R.iLowerStarHeart t_Z t_U).obj A ⟶ (R.heartJLowerStar t_Z t_U).obj F) : f = 0 :=
  ((R.adjJStarHeartHeartJLowerStar t_Z t_U).homEquiv _ F).symm.injective
    ((R.isZero_jStarHeart_iLowerStarHeart t_Z t_U A).eq_of_src _ _)

/-- Intermediate extensions have no non-zero morphisms to closed pushforwards. -/
theorem hom_intermediateExtension_iLowerStarHeart_eq_zero (F : t_U.heart.FullSubcategory) (A)
    (f : (R.intermediateExtension t_Z t_U).obj F ⟶ (R.iLowerStarHeart t_Z t_U).obj A) : f = 0 := by
  rw [← cancel_epi ((R.intermediateExtensionπ t_Z t_U).app F), comp_zero]
  exact R.hom_heartJShriek_iLowerStarHeart_eq_zero t_Z t_U F A _

/-- Closed pushforwards have no non-zero morphisms to intermediate extensions. -/
theorem hom_iLowerStarHeart_intermediateExtension_eq_zero (A : t_Z.heart.FullSubcategory) (F)
    (f : (R.iLowerStarHeart t_Z t_U).obj A ⟶ (R.intermediateExtension t_Z t_U).obj F) : f = 0 := by
  rw [← cancel_mono ((R.intermediateExtensionι t_Z t_U).app F), zero_comp]
  exact R.hom_iLowerStarHeart_heartJLowerStar_eq_zero t_Z t_U A F _

/-- The intermediate extension functor `j_{!*}` preserves monomorphisms. -/
instance instPreservesMonomorphismsIntermediateExtension :
    (R.intermediateExtension t_Z t_U).PreservesMonomorphisms where
  preserves {F₁ F₂} f _ := by
    have : Mono ((R.heartJLowerStar t_Z t_U).map f) := ⟨fun {G} _ _ hg ↦
      ((R.adjJStarHeartHeartJLowerStar t_Z t_U).homEquiv G F₁).symm.injective <|
        (cancel_mono f).mp <| by rw [← Adjunction.homEquiv_naturality_right_symm,
          ← Adjunction.homEquiv_naturality_right_symm, hg]⟩
    have : Mono ((R.intermediateExtension t_Z t_U).map f ≫
        (R.intermediateExtensionι t_Z t_U).app F₂) := by
      rw [R.intermediateExtension_map_comp_ι t_Z t_U f]; exact mono_comp _ _
    exact mono_of_mono _ ((R.intermediateExtensionι t_Z t_U).app F₂)

/-- The intermediate extension functor `j_{!*}` preserves epimorphisms. -/
instance instPreservesEpimorphismsIntermediateExtension :
    (R.intermediateExtension t_Z t_U).PreservesEpimorphisms where
  preserves {F₁ F₂} f _ := by
    have : Epi ((R.heartJShriek t_Z t_U).map f) := ⟨fun {G} _ _ hg ↦
      ((R.adjHeartJShriekJStarHeart t_Z t_U).homEquiv F₂ G).injective <| (cancel_epi f).mp <| by
        rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, hg]⟩
    have : Epi ((R.intermediateExtensionπ t_Z t_U).app F₁ ≫
        (R.intermediateExtension t_Z t_U).map f) := by
      rw [R.π_comp_intermediateExtension_map t_Z t_U f]; exact epi_comp _ _
    exact epi_of_epi ((R.intermediateExtensionπ t_Z t_U).app F₁) _

/-- Predicate expressing that `G` in the glued heart satisfies both Goresky–MacPherson bounds. -/
@[expose] def HasICStalkCostalkBounds
    (G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory) : Prop :=
  t_Z.IsLE (R.iStar.obj G.obj) (-1) ∧ t_Z.IsGE (R.iShriek.obj G.obj) 1

/-- Unfolding identity for `R.HasICStalkCostalkBounds t_Z t_U`. -/
lemma hasICStalkCostalkBounds_def (G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory) :
    R.HasICStalkCostalkBounds t_Z t_U G =
      (t_Z.IsLE (R.iStar.obj G.obj) (-1) ∧ t_Z.IsGE (R.iShriek.obj G.obj) 1) := rfl

/-- Definitional characterization of `R.HasICStalkCostalkBounds t_Z t_U G`. -/
@[simp, grind =] lemma hasICStalkCostalkBounds_iff
    (G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory) : R.HasICStalkCostalkBounds t_Z t_U G ↔
      t_Z.IsLE (R.iStar.obj G.obj) (-1) ∧ t_Z.IsGE (R.iShriek.obj G.obj) 1 := Iff.rfl

/-- Isomorphism invariance of `R.HasICStalkCostalkBounds t_Z t_U` in the glued heart. -/
theorem hasICStalkCostalkBounds_iff_of_iso
    {G₁ G₂ : (R.gluedTStructure t_Z t_U).heart.FullSubcategory} (e : G₁ ≅ G₂) :
    R.HasICStalkCostalkBounds t_Z t_U G₁ ↔ R.HasICStalkCostalkBounds t_Z t_U G₂ :=
  let eObj : G₁.obj ≅ G₂.obj := (R.gluedTStructure t_Z t_U).heart.ι.mapIso e
  ⟨fun ⟨_, _⟩ ↦ ⟨t_Z.isLE_of_iso (R.iStar.mapIso eObj) (-1),
      t_Z.isGE_of_iso (R.iShriek.mapIso eObj) 1⟩,
    fun ⟨_, _⟩ ↦ ⟨t_Z.isLE_of_iso (R.iStar.mapIso eObj.symm) (-1),
      t_Z.isGE_of_iso (R.iShriek.mapIso eObj.symm) 1⟩⟩

private lemma exists_iso_iLowerStarHeart {K : (R.gluedTStructure t_Z t_U).heart.FullSubcategory}
    (hK : IsZero ((R.jStarHeart t_Z t_U).obj K)) :
    ∃ A : t_Z.heart.FullSubcategory, Nonempty (K ≅ (R.iLowerStarHeart t_Z t_U).obj A) := by
  have : IsIso (R.adjIStarILowerStar.unit.app K.obj) :=
    R.isIso_unit_adjIStarILowerStar_of_isZero_jStar (t_U.heart.ι.map_isZero hK)
  obtain ⟨⟨_, hiStar⟩, ⟨_, hiShriek⟩⟩ := (R.mem_heart_gluedTStructure_iff t_Z t_U K.obj).mp K.2
  have : t_Z.IsGE (R.iShriek.obj K.obj) 0 := hiShriek
  have eU : K.obj ≅ R.iLowerStar.obj (R.iStar.obj K.obj) := asIso (R.adjIStarILowerStar.unit.app _)
  have eZ : R.iShriek.obj K.obj ≅ R.iStar.obj K.obj :=
    R.iShriek.mapIso eU ≪≫ (asIso (R.adjILowerStarIShriek.unit.app (R.iStar.obj K.obj))).symm
  exact ⟨⟨R.iStar.obj K.obj, (t_Z.mem_heart_iff _).mpr ⟨hiStar, t_Z.isGE_of_iso eZ 0⟩⟩,
    ⟨(R.gluedTStructure t_Z t_U).heart.isoMk eU⟩⟩

private lemma unit_adjHeartJShriek_hom (F : t_U.heart.FullSubcategory)
    [hX : (R.gluedTStructure t_Z t_U).IsLE (R.jShriek.obj F.obj) 0] :
    (((R.adjHeartJShriekJStarHeart t_Z t_U).unit.app F).hom :
        F.obj ⟶ R.jStar.obj (((R.heartJShriek t_Z t_U).obj F).obj)) =
      R.adjJShriekJStar.unit.app F.obj ≫ R.jStar.map
        (inv (((R.gluedTStructure t_Z t_U).truncLEι 0).app _) ≫
          ((R.gluedTStructure t_Z t_U).truncGEπ 0).app _) := by
  let t_X := R.gluedTStructure t_Z t_U; have : t_X.IsLE (R.jShriek.obj F.obj) 0 := hX
  change R.adjJShriekJStar.homEquiv F.obj _ (homEquivH0LE t_X _ _ (𝟙 _)) = _
  rw [Adjunction.homEquiv_unit]; apply congrArg (R.adjJShriekJStar.unit.app F.obj ≫ R.jStar.map ·)
  change inv ((t_X.truncLEι 0).app _) ≫ _ ≫ 𝟙 ((t_X.truncGE 0).obj _) = _; rw [comp_id]

private lemma counit_adjHeartJLowerStar_hom (F : t_U.heart.FullSubcategory)
    [hX : (R.gluedTStructure t_Z t_U).IsGE (R.jLowerStar.obj F.obj) 0] :
    (((R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F).hom :
        R.jStar.obj (((R.heartJLowerStar t_Z t_U).obj F).obj) ⟶ F.obj) =
      R.jStar.map (inv (((R.gluedTStructure t_Z t_U).truncGEπ 0).app _) ≫
        ((R.gluedTStructure t_Z t_U).truncLEι 0).app _) ≫
        R.adjJStarJLowerStar.counit.app F.obj := by
  let t_X := R.gluedTStructure t_Z t_U; have : t_X.IsGE (R.jLowerStar.obj F.obj) 0 := hX
  change (R.adjJStarJLowerStar.homEquiv _ F.obj).symm (homEquivH0GE t_X _ _ (𝟙 _)) = _
  rw [Adjunction.homEquiv_counit]; apply congrArg (R.jStar.map · ≫ _)
  change 𝟙 ((t_X.truncGE 0).obj _) ≫ inv ((t_X.truncGEπ 0).app _) ≫ _ = _; rw [id_comp]
section ClosedStalkBounds
variable [_root_.CategoryTheory.IsTriangulated D_Z]
section ObjectBounds
variable (G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory)
/-- For `G` in the glued heart, `i^*(ι_X G) ∈ D_Z^{≤ -1}` iff `H^0_{t_Z}(i^* ι_X G)` is zero. -/
theorem isLE_iStar_neg_one_iff_isZero_heartCohomology₀ : t_Z.IsLE (R.iStar.obj G.obj) (-1) ↔
    IsZero (t_Z.heartCohomology₀.obj (R.iStar.obj G.obj)) := by
  have : (R.gluedTStructure t_Z t_U).IsLE G.obj 0 :=
    (((R.gluedTStructure t_Z t_U).mem_heart_iff G.obj).mp G.2).1
  have : t_Z.IsLE (R.iStar.obj G.obj) 0 :=
    Functor.RightTExact.isLE_obj R.iStar (R.gluedTStructure t_Z t_U) t_Z G.obj 0
  exact ⟨fun h ↦ @TStructure.isZero_heartCohomology₀_obj_of_isLE _ _ _ _ _ _ _ _ t_Z _ h, fun hZ ↦
    (t_Z.isLE_iff_isZero_truncGE_obj (-1) 0 (by lia) _).mpr <| (t_Z.heart.ι.map_isZero hZ).of_iso
      ((t_Z.truncGE 0).mapIso (asIso ((t_Z.truncLEι 0).app (R.iStar.obj G.obj)))).symm⟩

/-- For `G` in the glued heart, `i^*(ι_X G) ∈ D_Z^{≤ -1}` iff every `G ⟶ i_{* ♡} A` vanishes. -/
theorem isLE_iStar_neg_one_iff_forall_hom_iLowerStarHeart_eq_zero :
    t_Z.IsLE (R.iStar.obj G.obj) (-1) ↔
      ∀ (A : t_Z.heart.FullSubcategory) (f : G ⟶ (R.iLowerStarHeart t_Z t_U).obj A), f = 0 := by
  let t_X := R.gluedTStructure t_Z t_U; rw [R.isLE_iStar_neg_one_iff_isZero_heartCohomology₀]
  have : t_X.IsLE G.obj 0 := ((t_X.mem_heart_iff G.obj).mp G.2).1
  have : t_Z.IsLE (R.iStar.obj G.obj) 0 := Functor.RightTExact.isLE_obj R.iStar t_X t_Z G.obj 0
  let e := fun A ↦ (homEquivH0LE t_Z (R.iStar.obj G.obj) A).trans ((R.adjIStarILowerStar.homEquiv
    G.obj A.obj).trans (subHomEquiv t_X.heart G ((R.iLowerStarHeart t_Z t_U).obj A)).symm)
  have he0 : ∀ A, e A 0 = 0 := fun A ↦ ObjectProperty.hom_ext _ <| by
    change R.adjIStarILowerStar.homEquiv G.obj A.obj (_ ≫ _ ≫ (0 : (t_Z.truncGE 0).obj _ ⟶ _)) = 0
    rw [comp_zero, comp_zero, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  exact ⟨fun hZ A f ↦ let ⟨φ, hφ⟩ := (e A).surjective f; hφ ▸ (hZ.eq_of_src φ 0) ▸ he0 A,
    fun hall ↦ (IsZero.iff_id_eq_zero _).2 ((e _).injective ((hall _ _).trans (he0 _).symm))⟩

/-- For `G` in the glued heart, `i^!(ι_X G) ∈ D_Z^{≥ 1}` iff `H^0_{t_Z}(i^! ι_X G)` is zero. -/
theorem isGE_iShriek_one_iff_isZero_heartCohomology₀ : t_Z.IsGE (R.iShriek.obj G.obj) 1 ↔
    IsZero (t_Z.heartCohomology₀.obj (R.iShriek.obj G.obj)) := by
  have : (R.gluedTStructure t_Z t_U).IsGE G.obj 0 :=
    (((R.gluedTStructure t_Z t_U).mem_heart_iff G.obj).mp G.2).2
  have : t_Z.IsGE (R.iShriek.obj G.obj) 0 :=
    Functor.LeftTExact.isGE_obj R.iShriek (R.gluedTStructure t_Z t_U) t_Z G.obj 0
  refine ⟨fun h ↦ @TStructure.isZero_heartCohomology₀_obj_of_isGE _ _ _ _ _ _ _ _ t_Z _ h,
    fun hZ ↦ (t_Z.isGE_iff_isZero_truncLE_obj 0 1 rfl _).mpr ?_⟩
  have hZ0 : IsZero ((t_Z.truncGE 0).obj ((t_Z.truncLE 0).obj (R.iShriek.obj G.obj))) :=
    t_Z.heart.ι.map_isZero hZ; exact hZ0.of_iso (asIso ((t_Z.truncGEπ 0).app _))

/-- For `G` in the glued heart, `i^!(ι_X G) ∈ D_Z^{≥ 1}` iff every `i_{* ♡} A ⟶ G` vanishes. -/
theorem isGE_iShriek_one_iff_forall_hom_from_iLowerStarHeart_eq_zero :
    t_Z.IsGE (R.iShriek.obj G.obj) 1 ↔
      ∀ (A : t_Z.heart.FullSubcategory) (f : (R.iLowerStarHeart t_Z t_U).obj A ⟶ G), f = 0 := by
  let t_X := R.gluedTStructure t_Z t_U; rw [R.isGE_iShriek_one_iff_isZero_heartCohomology₀]
  have : t_X.IsGE G.obj 0 := ((t_X.mem_heart_iff G.obj).mp G.2).2
  have : t_Z.IsGE (R.iShriek.obj G.obj) 0 := Functor.LeftTExact.isGE_obj R.iShriek t_X t_Z G.obj 0
  let e := fun A ↦ (homEquivH0GE t_Z A (R.iShriek.obj G.obj)).trans ((R.adjILowerStarIShriek
    |>.homEquiv A.obj G.obj).symm.trans (subHomEquiv t_X.heart ((R.iLowerStarHeart t_Z t_U).obj A)
      G).symm)
  have he0 : ∀ A, e A 0 = 0 := fun A ↦ ObjectProperty.hom_ext _ <| by
    let z : A.obj ⟶ (t_Z.truncGE 0).obj ((t_Z.truncLE 0).obj (R.iShriek.obj G.obj)) :=
      (0 : A ⟶ t_Z.heartCohomology₀.obj (R.iShriek.obj G.obj)).hom
    have hz : z = 0 := rfl; change (R.adjILowerStarIShriek.homEquiv A.obj G.obj).symm (z ≫ _) = 0
    rw [hz, zero_comp, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  exact ⟨fun hZ A f ↦ let ⟨φ, hφ⟩ := (e A).surjective f; hφ ▸ (hZ.eq_of_tgt φ 0) ▸ he0 A,
    fun hall ↦ (IsZero.iff_id_eq_zero _).2 ((e _).injective ((hall _ _).trans (he0 _).symm))⟩
end ObjectBounds
/-- Every intermediate extension `j_{!*} F` satisfies both Goresky–MacPherson bounds. -/
theorem hasICStalkCostalkBounds_intermediateExtension (F : t_U.heart.FullSubcategory) :
    R.HasICStalkCostalkBounds t_Z t_U ((R.intermediateExtension t_Z t_U).obj F) :=
  ⟨(R.isLE_iStar_neg_one_iff_forall_hom_iLowerStarHeart_eq_zero t_Z t_U _).mpr
      (R.hom_intermediateExtension_iLowerStarHeart_eq_zero t_Z t_U F),
    (R.isGE_iShriek_one_iff_forall_hom_from_iLowerStarHeart_eq_zero t_Z t_U _).mpr
      fun A ↦ R.hom_iLowerStarHeart_intermediateExtension_eq_zero t_Z t_U A F⟩
end ClosedStalkBounds
end GluedHeart
section OpenRestrictionAndSimplicity
variable [_root_.CategoryTheory.IsTriangulated D_X] [_root_.CategoryTheory.IsTriangulated D_U]
  (t_Z : TStructure D_Z) (t_U : TStructure D_U)
/-- When `D_U` is triangulated, `R.jStarHeart t_Z t_U` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsJStarHeart :
    PreservesFiniteLimits (R.jStarHeart t_Z t_U) := by rw [jStarHeart_def]; infer_instance

/-- When `D_U` is triangulated, `R.jStarHeart t_Z t_U` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsJStarHeart :
    PreservesFiniteColimits (R.jStarHeart t_Z t_U) := by rw [jStarHeart_def]; infer_instance

private lemma isIso_jStar_truncGEπ (X : D_X) [t_U.IsGE (R.jStar.obj X) 0] :
    IsIso (R.jStar.map (((R.gluedTStructure t_Z t_U).truncGEπ 0).app X)) := by
  let t_X := R.gluedTStructure t_Z t_U
  have : t_X.IsLE ((t_X.truncLT 0).obj X) (-1) := t_X.isLE_truncLT_obj X 0 (-1) (by lia)
  have hLE : t_U.IsLE (R.jStar.obj ((t_X.truncLT 0).obj X)) (-1) :=
    Functor.RightTExact.isLE_obj R.jStar t_X t_U ((t_X.truncLT 0).obj X) (-1)
  have : IsIso ((t_U.truncGE 0).map (R.jStar.map ((t_X.truncGEπ 0).app X))) :=
    t_U.isIso₂_truncGE_map_of_isLE _ (R.jStar.map_distinguished _
      (t_X.triangleLTGE_distinguished 0 X)) (-1) 0 (by lia) hLE
  have : t_U.IsGE (R.jStar.obj ((t_X.truncGE 0).obj X)) 0 :=
    Functor.LeftTExact.isGE_obj R.jStar t_X t_U ((t_X.truncGE 0).obj X) 0
  have hnat := t_U.truncGEπ_naturality 0 (R.jStar.map ((t_X.truncGEπ 0).app X)); dsimp at hnat
  have : IsIso (R.jStar.map ((t_X.truncGEπ 0).app X) ≫
      (t_U.truncGEπ 0).app (R.jStar.obj ((t_X.truncGE 0).obj X))) := by rw [← hnat]; infer_instance
  exact IsIso.of_isIso_comp_right (R.jStar.map ((t_X.truncGEπ 0).app X))
    ((t_U.truncGEπ 0).app (R.jStar.obj ((t_X.truncGE 0).obj X)))

private lemma isIso_jStar_truncLEι (Y : D_X) [t_U.IsLE (R.jStar.obj Y) 0] :
    IsIso (R.jStar.map (((R.gluedTStructure t_Z t_U).truncLEι 0).app Y)) := by
  let t_X := R.gluedTStructure t_Z t_U
  have hGE : t_U.IsGE (R.jStar.obj ((t_X.truncGE 1).obj Y)) 1 :=
    Functor.LeftTExact.isGE_obj R.jStar t_X t_U ((t_X.truncGE 1).obj Y) 1
  have : IsIso ((t_U.truncLE 0).map (R.jStar.map ((t_X.truncLEι 0).app Y))) :=
    t_U.isIso₁_truncLE_map_of_isGE _ (R.jStar.map_distinguished _
      (t_X.triangleLEGE_distinguished 0 1 rfl Y)) 0 1 rfl hGE
  have : t_U.IsLE (R.jStar.obj ((t_X.truncLE 0).obj Y)) 0 :=
    Functor.RightTExact.isLE_obj R.jStar t_X t_U ((t_X.truncLE 0).obj Y) 0
  have hnat := (t_U.truncLEι 0).naturality (R.jStar.map ((t_X.truncLEι 0).app Y)); dsimp at hnat
  have : IsIso ((t_U.truncLEι 0).app (R.jStar.obj ((t_X.truncLE 0).obj Y)) ≫
      R.jStar.map ((t_X.truncLEι 0).app Y)) := by rw [← hnat]; infer_instance
  exact IsIso.of_isIso_comp_left ((t_U.truncLEι 0).app (R.jStar.obj ((t_X.truncLE 0).obj Y)))
    (R.jStar.map ((t_X.truncLEι 0).app Y))

/-- Every component of the unit `F ⟶ j^*_♡(^p j_! F)` is an isomorphism. -/
instance instIsIsoUnitAppAdjHeartJShriekJStarHeart (F : t_U.heart.FullSubcategory) :
    IsIso ((R.adjHeartJShriekJStarHeart t_Z t_U).unit.app F) := by
  let t_X := R.gluedTStructure t_Z t_U; have : t_U.IsLE F.obj 0 := ((t_U.mem_heart_iff _).mp F.2).1
  have : t_U.IsGE F.obj 0 := ((t_U.mem_heart_iff _).mp F.2).2
  have : t_X.IsLE (R.jShriek.obj F.obj) 0 := Functor.RightTExact.isLE_obj R.jShriek t_U t_X F.obj 0
  rw [← ObjectProperty.isIso_hom_iff, unit_adjHeartJShriek_hom R t_Z t_U F, R.jStar.map_comp]
  have e : F.obj ≅ R.jStar.obj ((t_X.truncLE 0).obj (R.jShriek.obj F.obj)) :=
    asIso (R.adjJShriekJStar.unit.app F.obj) ≪≫ R.jStar.mapIso (asIso ((t_X.truncLEι 0).app _)).symm
  have : t_U.IsGE (R.jStar.obj ((t_X.truncLE 0).obj (R.jShriek.obj F.obj))) 0 := t_U.isGE_of_iso e 0
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _
    (R.jStar.map_isIso _) (isIso_jStar_truncGEπ R t_Z t_U ((t_X.truncLE 0).obj _)))

/-- The unit `𝟭 ⟹ ^p j_! ⋙ j^*_♡` is a natural isomorphism. -/
instance instIsIsoUnitAdjHeartJShriekJStarHeart :
    IsIso (R.adjHeartJShriekJStarHeart t_Z t_U).unit := NatIso.isIso_of_isIso_app _

/-- Every component of the counit `j^*_♡(^p j_* F) ⟶ F` is an isomorphism. -/
instance instIsIsoCounitAppAdjJStarHeartHeartJLowerStar (F : t_U.heart.FullSubcategory) :
    IsIso ((R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F) := by
  let t_X := R.gluedTStructure t_Z t_U; have : t_U.IsLE F.obj 0 := ((t_U.mem_heart_iff _).mp F.2).1
  have : t_U.IsGE F.obj 0 := ((t_U.mem_heart_iff _).mp F.2).2
  have : t_X.IsGE (R.jLowerStar.obj F.obj) 0 :=
    Functor.LeftTExact.isGE_obj R.jLowerStar t_U t_X F.obj 0
  rw [← ObjectProperty.isIso_hom_iff, counit_adjHeartJLowerStar_hom R t_Z t_U F, R.jStar.map_comp]
  have e : R.jStar.obj (R.jLowerStar.obj F.obj) ≅ F.obj := asIso (R.adjJStarJLowerStar.counit.app _)
  have : t_U.IsLE (R.jStar.obj (R.jLowerStar.obj F.obj)) 0 := t_U.isLE_of_iso e.symm 0
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ (R.jStar.map_isIso _)
    (isIso_jStar_truncLEι R t_Z t_U (R.jLowerStar.obj F.obj))) inferInstance

/-- The counit `^p j_* ⋙ j^*_♡ ⟹ 𝟭` is a natural isomorphism. -/
instance instIsIsoCounitAdjJStarHeartHeartJLowerStar :
    IsIso (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit := NatIso.isIso_of_isIso_app _

/-- Canonical natural isomorphism `^p j_! ⋙ j^*_♡ ≅ 𝟭` inverse to the unit. -/
@[expose] noncomputable def heartJShriekCompJStarHeartIso :
    R.heartJShriek t_Z t_U ⋙ R.jStarHeart t_Z t_U ≅ 𝟭 t_U.heart.FullSubcategory :=
  (asIso (R.adjHeartJShriekJStarHeart t_Z t_U).unit).symm

/-- Inverse component of `R.heartJShriekCompJStarHeartIso` equals the adjunction unit. -/
@[simp, grind =] lemma heartJShriekCompJStarHeartIso_inv_app (F : t_U.heart.FullSubcategory) :
    (R.heartJShriekCompJStarHeartIso t_Z t_U).inv.app F =
      (R.adjHeartJShriekJStarHeart t_Z t_U).unit.app F := rfl

/-- Forward component of `R.heartJShriekCompJStarHeartIso` equals the inverse adjunction unit. -/
@[simp, grind =] lemma heartJShriekCompJStarHeartIso_hom_app (F : t_U.heart.FullSubcategory) :
    (R.heartJShriekCompJStarHeartIso t_Z t_U).hom.app F =
      inv ((R.adjHeartJShriekJStarHeart t_Z t_U).unit.app F) :=
  by simp [heartJShriekCompJStarHeartIso]

/-- Canonical natural isomorphism `𝟭 ≅ ^p j_* ⋙ j^*_♡` inverse to the counit. -/
@[expose] noncomputable def idIsoHeartJLowerStarCompJStarHeart :
    𝟭 t_U.heart.FullSubcategory ≅ R.heartJLowerStar t_Z t_U ⋙ R.jStarHeart t_Z t_U :=
  (asIso (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit).symm

/-- Inverse component of `R.idIsoHeartJLowerStarCompJStarHeart` equals the adjunction counit. -/
@[simp, grind =] lemma idIsoHeartJLowerStarCompJStarHeart_inv_app (F : t_U.heart.FullSubcategory) :
    (R.idIsoHeartJLowerStarCompJStarHeart t_Z t_U).inv.app F =
      (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F := rfl

/-- Forward component of `R.idIsoHeartJLowerStarCompJStarHeart` is the inverse counit. -/
@[simp, grind =] lemma idIsoHeartJLowerStarCompJStarHeart_hom_app (F : t_U.heart.FullSubcategory) :
    (R.idIsoHeartJLowerStarCompJStarHeart t_Z t_U).hom.app F =
      inv ((R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F) :=
  by simp [idIsoHeartJLowerStarCompJStarHeart]

/-- Open heart restriction of `γ_F` factors as `j^*_♡(^p j_! F) ≅ F ≅ j^*_♡(^p j_* F)`. -/
theorem jStarHeart_map_heartStdToCostd_app (F : t_U.heart.FullSubcategory) :
    (R.jStarHeart t_Z t_U).map ((R.heartStdToCostd t_Z t_U).app F) =
      (R.heartJShriekCompJStarHeartIso t_Z t_U).hom.app F ≫
        (R.idIsoHeartJLowerStarCompJStarHeart t_Z t_U).hom.app F := by
  let t_X := R.gluedTStructure t_Z t_U; have : t_U.IsLE F.obj 0 := ((t_U.mem_heart_iff _).mp F.2).1
  have : t_U.IsGE F.obj 0 := ((t_U.mem_heart_iff _).mp F.2).2
  have : t_X.IsLE (R.jShriek.obj F.obj) 0 := Functor.RightTExact.isLE_obj R.jShriek t_U t_X F.obj 0
  have : t_X.IsGE (R.jLowerStar.obj F.obj) 0 :=
    Functor.LeftTExact.isGE_obj R.jLowerStar t_U t_X F.obj 0
  rw [heartJShriekCompJStarHeartIso_hom_app, idIsoHeartJLowerStarCompJStarHeart_hom_app,
    ← cancel_epi ((R.adjHeartJShriekJStarHeart t_Z t_U).unit.app F), IsIso.hom_inv_id_assoc,
    ← cancel_mono ((R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F), IsIso.inv_hom_id]
  apply ObjectProperty.hom_ext; change (((R.adjHeartJShriekJStarHeart t_Z t_U).unit.app F).hom ≫
      R.jStar.map ((t_X.truncGE 0).map ((t_X.truncLE 0).map (R.jShriekToJLowerStar.app F.obj)))) ≫
      ((R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F).hom = 𝟙 F.obj
  rw [unit_adjHeartJShriek_hom R t_Z t_U F, counit_adjHeartJLowerStar_hom R t_Z t_U F]
  calc ((R.adjJShriekJStar.unit.app F.obj ≫ R.jStar.map (inv ((t_X.truncLEι 0).app _) ≫
          (t_X.truncGEπ 0).app _)) ≫ R.jStar.map ((t_X.truncGE 0).map ((t_X.truncLE 0).map _))) ≫
          R.jStar.map (inv ((t_X.truncGEπ 0).app _) ≫ (t_X.truncLEι 0).app _) ≫
          R.adjJStarJLowerStar.counit.app F.obj
      = (R.adjJShriekJStar.unit.app F.obj ≫ R.jStar.map (R.jShriekToJLowerStar.app F.obj)) ≫
          R.adjJStarJLowerStar.counit.app F.obj := by
        simp only [assoc, ← R.jStar.map_comp, ← R.jStar.map_comp_assoc, heartCohomology₀_pentagon]
    _ = 𝟙 F.obj := by
        rw [R.jStar_map_jShriekToJLowerStar_app, IsIso.hom_inv_id_assoc]
        exact IsIso.inv_hom_id (R.adjJStarJLowerStar.counit.app F.obj)

/-- Open heart restriction carries every component of `R.heartStdToCostd t_Z t_U` to an `IsIso`. -/
instance instIsIsoJStarHeartMapHeartStdToCostdApp (F : t_U.heart.FullSubcategory) :
    IsIso ((R.jStarHeart t_Z t_U).map ((R.heartStdToCostd t_Z t_U).app F)) :=
  by rw [R.jStarHeart_map_heartStdToCostd_app]; infer_instance

/-- Open heart restriction carries `π_F : ^p j_! F ⟶ j_{!*} F` to an isomorphism. -/
instance instIsIsoJStarHeartMapIntermediateExtensionπApp (F : t_U.heart.FullSubcategory) :
    IsIso ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionπ t_Z t_U).app F)) := by
  have : Mono ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionπ t_Z t_U).app F) ≫
      (R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F)) := by
    rw [← Functor.map_comp, R.intermediateExtension_fac]; infer_instance
  have : Mono ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionπ t_Z t_U).app F)) :=
    mono_of_mono ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionπ t_Z t_U).app F))
      ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F))
  exact isIso_of_mono_of_epi _

/-- Open heart restriction carries `ι_F : j_{!*} F ⟶ ^p j_* F` to an isomorphism. -/
instance instIsIsoJStarHeartMapIntermediateExtensionιApp (F : t_U.heart.FullSubcategory) :
    IsIso ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F)) := by
  have : IsIso ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionπ t_Z t_U).app F) ≫
      (R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F)) := by
    rw [← Functor.map_comp, R.intermediateExtension_fac]; infer_instance
  exact IsIso.of_isIso_comp_left ((R.jStarHeart t_Z t_U).map
    ((R.intermediateExtensionπ t_Z t_U).app F)) _

/-- Canonical open-restriction natural isomorphism `j_{!*} ⋙ j^*_♡ ≅ 𝟭`. -/
@[expose] noncomputable def jStarIntermediateExtensionIso :
    R.intermediateExtension t_Z t_U ⋙ R.jStarHeart t_Z t_U ≅ 𝟭 t_U.heart.FullSubcategory :=
  NatIso.ofComponents
    (fun F ↦ asIso ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F)) ≪≫
      asIso ((R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F)) fun {F₁ F₂} f ↦ by
      have hnat : (R.jStarHeart t_Z t_U).map ((R.heartJLowerStar t_Z t_U).map f) ≫
          (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F₂ =
          (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F₁ ≫ f :=
        (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.naturality f
      change (R.jStarHeart t_Z t_U).map ((R.intermediateExtension t_Z t_U).map f) ≫
          ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F₂) ≫
            (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F₂) =
        ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F₁) ≫
          (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F₁) ≫ f
      rw [← assoc, ← Functor.map_comp, R.intermediateExtension_map_comp_ι, Functor.map_comp,
        assoc, hnat, assoc]

/-- Forward component formula for `(R.jStarIntermediateExtensionIso t_Z t_U).hom.app F`. -/
@[simp, grind =] lemma jStarIntermediateExtensionIso_hom_app (F : t_U.heart.FullSubcategory) :
    (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F =
      (R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F) ≫
        (R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F := rfl

/-- Inverse component formula for `(R.jStarIntermediateExtensionIso t_Z t_U).inv.app F`. -/
@[simp, grind =] lemma jStarIntermediateExtensionIso_inv_app (F : t_U.heart.FullSubcategory) :
    (R.jStarIntermediateExtensionIso t_Z t_U).inv.app F =
      inv ((R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F) ≫
        inv ((R.jStarHeart t_Z t_U).map ((R.intermediateExtensionι t_Z t_U).app F)) := by
  have hid := (R.jStarIntermediateExtensionIso t_Z t_U).inv_hom_id_app F
  rw [← cancel_mono ((R.jStarIntermediateExtensionIso t_Z t_U).hom.app F), hid,
    jStarIntermediateExtensionIso_hom_app, assoc, ← assoc (inv ((R.jStarHeart t_Z t_U).map _)),
    IsIso.inv_hom_id, id_comp, IsIso.inv_hom_id]

/-- Compatibility of `R.jStarIntermediateExtensionIso` with `π_F`. -/
@[reassoc] theorem jStarHeart_map_π_comp_jStarIntermediateExtensionIso_hom
    (F : t_U.heart.FullSubcategory) :
    (R.jStarHeart t_Z t_U).map ((R.intermediateExtensionπ t_Z t_U).app F) ≫
      (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F =
      (R.heartJShriekCompJStarHeartIso t_Z t_U).hom.app F := by
  rw [jStarIntermediateExtensionIso_hom_app, ← assoc, ← Functor.map_comp,
    R.intermediateExtension_fac, R.jStarHeart_map_heartStdToCostd_app,
    idIsoHeartJLowerStarCompJStarHeart_hom_app, assoc, IsIso.inv_hom_id, comp_id]

private lemma epi_of_isIso_jStarHeart_map
    {G₁ G₂ : (R.gluedTStructure t_Z t_U).heart.FullSubcategory} (p : G₁ ⟶ G₂)
    [IsIso ((R.jStarHeart t_Z t_U).map p)]
    (hG₂ : ∀ (A : t_Z.heart.FullSubcategory) (u : G₂ ⟶ (R.iLowerStarHeart t_Z t_U).obj A), u = 0) :
    Epi p := by
  have hZQ : IsZero ((R.jStarHeart t_Z t_U).obj (cokernel p)) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((R.jStarHeart t_Z t_U).map (cokernel.π p)),
      ← cancel_epi ((R.jStarHeart t_Z t_U).map p), comp_id, comp_zero, comp_zero,
      ← Functor.map_comp, cokernel.condition, Functor.map_zero]
  obtain ⟨A₁, ⟨eQ⟩⟩ := exists_iso_iLowerStarHeart R t_Z t_U hZQ
  exact Abelian.epi_of_cokernel_π_eq_zero p ((cancel_mono eQ.hom).mp ((hG₂ A₁ _).trans
    zero_comp.symm))

private lemma mono_of_isIso_jStarHeart_map
    {G₁ G₂ : (R.gluedTStructure t_Z t_U).heart.FullSubcategory} (q : G₁ ⟶ G₂)
    [IsIso ((R.jStarHeart t_Z t_U).map q)]
    (hG₁ : ∀ (A : t_Z.heart.FullSubcategory) (v : (R.iLowerStarHeart t_Z t_U).obj A ⟶ G₁), v = 0) :
    Mono q := by
  have hZK : IsZero ((R.jStarHeart t_Z t_U).obj (kernel q)) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_mono ((R.jStarHeart t_Z t_U).map (kernel.ι q)),
      ← cancel_mono ((R.jStarHeart t_Z t_U).map q), id_comp, zero_comp, zero_comp,
      ← Functor.map_comp, kernel.condition, Functor.map_zero]
  obtain ⟨A₂, ⟨eK⟩⟩ := exists_iso_iLowerStarHeart R t_Z t_U hZK
  exact Abelian.mono_of_kernel_ι_eq_zero q ((cancel_epi eK.inv).mp ((hG₁ A₂ _).trans
    comp_zero.symm))

private lemma map_jStarHeart_injective {G₁ G₂ : (R.gluedTStructure t_Z t_U).heart.FullSubcategory}
    (h₁ : ∀ (A : t_Z.heart.FullSubcategory) (u : G₁ ⟶ (R.iLowerStarHeart t_Z t_U).obj A), u = 0)
    {f₁ f₂ : G₁ ⟶ G₂} (hf : (R.jStarHeart t_Z t_U).map f₁ = (R.jStarHeart t_Z t_U).map f₂) :
    f₁ = f₂ := by
  rw [← sub_eq_zero]; let f := f₁ - f₂
  have hZI : IsZero ((R.jStarHeart t_Z t_U).obj (image f)) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((R.jStarHeart t_Z t_U).map (factorThruImage f)),
      ← cancel_mono ((R.jStarHeart t_Z t_U).map (image.ι f)), comp_id, comp_zero, zero_comp,
      ← Functor.map_comp, image.fac, Functor.map_sub, hf, sub_self]
  obtain ⟨A, ⟨eI⟩⟩ := exists_iso_iLowerStarHeart R t_Z t_U hZI
  have hp0 : factorThruImage f = 0 := (cancel_mono eI.hom).mp ((h₁ A _).trans zero_comp.symm)
  change f = 0; rw [← image.fac f, hp0, zero_comp]

/-- Simplicity preservation: if `F` is simple in `t_U.heart`, then `j_{!*} F` is simple. -/
theorem simple_intermediateExtension (F : t_U.heart.FullSubcategory) [Simple F] :
    Simple ((R.intermediateExtension t_Z t_U).obj F) where
  mono_isIso_iff_nonzero {S} u _ := by
    refine ⟨fun _ h0 ↦ ?_, fun hne ↦ ?_⟩
    · subst h0; refine Simple.not_isZero F (((R.jStarHeart t_Z t_U).map_isZero ?_).of_iso
        ((R.jStarIntermediateExtensionIso t_Z t_U).app F).symm)
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (0 : S ⟶ _), comp_id, comp_zero]
    · let u' : (R.jStarHeart t_Z t_U).obj S ⟶ F :=
        (R.jStarHeart t_Z t_U).map u ≫ (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F
      have : Mono u' := mono_comp _ _; by_cases hu' : u' = 0
      · have h0 := (cancel_mono ((R.jStarIntermediateExtensionIso t_Z t_U).hom.app F)).mp
          (hu'.trans zero_comp.symm)
        have hZS : IsZero ((R.jStarHeart t_Z t_U).obj S) := by
          rwa [IsZero.iff_id_eq_zero, ← cancel_mono ((R.jStarHeart t_Z t_U).map u), id_comp,
            zero_comp]
        obtain ⟨A, ⟨eS⟩⟩ := exists_iso_iLowerStarHeart R t_Z t_U hZS
        exact (hne ((cancel_epi eS.inv).mp
          ((R.hom_iLowerStarHeart_intermediateExtension_eq_zero t_Z t_U A F _).trans
            comp_zero.symm))).elim
      · have : IsIso u' := isIso_of_mono_of_ne_zero hu'
        have : IsIso ((R.jStarHeart t_Z t_U).map u) := IsIso.of_isIso_comp_right
          ((R.jStarHeart t_Z t_U).map u) ((R.jStarIntermediateExtensionIso t_Z t_U).hom.app F)
        have : Epi u := epi_of_isIso_jStarHeart_map R t_Z t_U u
          (R.hom_intermediateExtension_iLowerStarHeart_eq_zero t_Z t_U F)
        exact isIso_of_mono_of_epi u
end OpenRestrictionAndSimplicity
section Uniqueness
variable [_root_.CategoryTheory.IsTriangulated D_Z] [_root_.CategoryTheory.IsTriangulated D_X]
  [_root_.CategoryTheory.IsTriangulated D_U] (t_Z : TStructure D_Z) (t_U : TStructure D_U)
private lemma exists_iso_ic {G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory}
    (hG : R.HasICStalkCostalkBounds t_Z t_U G) {F : t_U.heart.FullSubcategory}
    (α : (R.jStarHeart t_Z t_U).obj G ≅ F) : ∃ e : G ≅ (R.intermediateExtension t_Z t_U).obj F,
      (R.jStarHeart t_Z t_U).map e.hom ≫ (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F =
        α.hom := by
  let p := ((R.adjHeartJShriekJStarHeart t_Z t_U).homEquiv F G).symm α.inv
  let q := ((R.adjJStarHeartHeartJLowerStar t_Z t_U).homEquiv G F) α.hom
  have hp : (R.jStarHeart t_Z t_U).map p =
      (R.heartJShriekCompJStarHeartIso t_Z t_U).hom.app F ≫ α.inv := by
    rw [heartJShriekCompJStarHeartIso_hom_app,
      ← cancel_epi ((R.adjHeartJShriekJStarHeart t_Z t_U).unit.app F), IsIso.hom_inv_id_assoc]
    have h := ((R.adjHeartJShriekJStarHeart t_Z t_U).homEquiv F G).apply_symm_apply α.inv
    rwa [Adjunction.homEquiv_unit] at h
  have hq : (R.jStarHeart t_Z t_U).map q =
      α.hom ≫ (R.idIsoHeartJLowerStarCompJStarHeart t_Z t_U).hom.app F := by
    rw [idIsoHeartJLowerStarCompJStarHeart_hom_app, ← cancel_mono
      ((R.adjJStarHeartHeartJLowerStar t_Z t_U).counit.app F), assoc, IsIso.inv_hom_id, comp_id]
    have h := ((R.adjJStarHeartHeartJLowerStar t_Z t_U).homEquiv G F).symm_apply_apply α.hom
    rwa [Adjunction.homEquiv_counit] at h
  have : IsIso ((R.jStarHeart t_Z t_U).map p) := by rw [hp]; infer_instance
  have : IsIso ((R.jStarHeart t_Z t_U).map q) := by rw [hq]; infer_instance
  have : Epi p := epi_of_isIso_jStarHeart_map R t_Z t_U p
    ((R.isLE_iStar_neg_one_iff_forall_hom_iLowerStarHeart_eq_zero t_Z t_U G).mp hG.1)
  have : StrongEpi p := strongEpi_of_epi p
  have : Mono q := mono_of_isIso_jStarHeart_map R t_Z t_U q
    ((R.isGE_iShriek_one_iff_forall_hom_from_iLowerStarHeart_eq_zero t_Z t_U G).mp hG.2)
  have hpq : p ≫ q = (R.heartStdToCostd t_Z t_U).app F := map_jStarHeart_injective R t_Z t_U
    (R.hom_heartJShriek_iLowerStarHeart_eq_zero t_Z t_U F)
    (by rw [Functor.map_comp, hp, hq, assoc, Iso.inv_hom_id_assoc,
          R.jStarHeart_map_heartStdToCostd_app])
  let e : G ≅ (R.intermediateExtension t_Z t_U).obj F := image.isoStrongEpiMono p q hpq
  have heι : e.hom ≫ (R.intermediateExtensionι t_Z t_U).app F = q :=
    image.isoStrongEpiMono_hom_comp_ι p q hpq
  refine ⟨e, ?_⟩; rw [jStarIntermediateExtensionIso_hom_app, ← assoc, ← Functor.map_comp, heι, hq,
    idIsoHeartJLowerStarCompJStarHeart_hom_app, assoc, IsIso.inv_hom_id, comp_id]

/-- Canonical unique isomorphism `G ≅ j_{!*} F` for `G` with `HasICStalkCostalkBounds` and `α`. -/
noncomputable def intermediateExtensionUniqueIso {G} (hG : R.HasICStalkCostalkBounds t_Z t_U G)
    {F} (α : (R.jStarHeart t_Z t_U).obj G ≅ F) : G ≅ (R.intermediateExtension t_Z t_U).obj F :=
  (exists_iso_ic R t_Z t_U hG α).choose

/-- Open restriction of `R.intermediateExtensionUniqueIso` recovers `α`. -/
@[reassoc] theorem jStarHeart_map_intermediateExtensionUniqueIso_hom {G}
    (hG : R.HasICStalkCostalkBounds t_Z t_U G) {F} (α : (R.jStarHeart t_Z t_U).obj G ≅ F) :
    (R.jStarHeart t_Z t_U).map (R.intermediateExtensionUniqueIso t_Z t_U hG α).hom ≫
      (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F = α.hom :=
  (exists_iso_ic R t_Z t_U hG α).choose_spec

/-- Uniqueness of `R.intermediateExtensionUniqueIso` among morphisms `G ⟶ j_{!*} F` over `α`. -/
theorem intermediateExtensionUniqueIso_hom_eq {G} (hG : R.HasICStalkCostalkBounds t_Z t_U G) {F}
    (α : (R.jStarHeart t_Z t_U).obj G ≅ F) (β : G ⟶ (R.intermediateExtension t_Z t_U).obj F)
    (hβ : (R.jStarHeart t_Z t_U).map β ≫ (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F =
      α.hom) : β = (R.intermediateExtensionUniqueIso t_Z t_U hG α).hom :=
  map_jStarHeart_injective R t_Z t_U
    ((R.isLE_iStar_neg_one_iff_forall_hom_iLowerStarHeart_eq_zero t_Z t_U G).mp hG.1)
    ((cancel_mono ((R.jStarIntermediateExtensionIso t_Z t_U).hom.app F)).mp <|
      hβ.trans (R.jStarHeart_map_intermediateExtensionUniqueIso_hom t_Z t_U hG α).symm)

/-- Existence and uniqueness of `β : G ⟶ j_{!*} F` over `α : j^*_♡ G ≅ F` under IC bounds. -/
theorem existsUnique_hom_intermediateExtension_of_bounds {G}
    (hG : R.HasICStalkCostalkBounds t_Z t_U G) {F} (α : (R.jStarHeart t_Z t_U).obj G ≅ F) :
    ∃! β : G ⟶ (R.intermediateExtension t_Z t_U).obj F,
      (R.jStarHeart t_Z t_U).map β ≫ (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F = α.hom :=
  ⟨(R.intermediateExtensionUniqueIso t_Z t_U hG α).hom,
    R.jStarHeart_map_intermediateExtensionUniqueIso_hom t_Z t_U hG α,
    R.intermediateExtensionUniqueIso_hom_eq t_Z t_U hG α⟩
end Uniqueness
section VerdierHeartDuality
variable [_root_.CategoryTheory.IsTriangulated D_X] (t_Z : TStructure D_Z) (t_U : TStructure D_U)
/-- Contravariant Verdier duality functors `t`-exact on `D_Z, D_U` commuting with `j^*` and
exchanging `i^*, i^!` induce `t`-exactness of `D_X_dual` on `R.gluedTStructure t_Z t_U`. -/
theorem tExact_gluedTStructure_of_verdierDuality
    (D_Z_dual : D_Zᵒᵖ ⥤ D_Z) [Functor.CommShift D_Z_dual ℤ] [D_Z_dual.IsTriangulated]
    [D_Z_dual.TExact t_Z.op t_Z] (D_X_dual : D_Xᵒᵖ ⥤ D_X) [Functor.CommShift D_X_dual ℤ]
    [D_X_dual.IsTriangulated] (D_U_dual : D_Uᵒᵖ ⥤ D_U) [Functor.CommShift D_U_dual ℤ]
    [D_U_dual.IsTriangulated] [D_U_dual.TExact t_U.op t_U]
    (ej : D_X_dual ⋙ R.jStar ≅ R.jStar.op ⋙ D_U_dual)
    (eiStar : D_X_dual ⋙ R.iStar ≅ R.iShriek.op ⋙ D_Z_dual)
    (eiShriek : D_X_dual ⋙ R.iShriek ≅ R.iStar.op ⋙ D_Z_dual) :
    D_X_dual.TExact (R.gluedTStructure t_Z t_U).op (R.gluedTStructure t_Z t_U) where
  rightTExact := Functor.RightTExact.mk _ _ _ fun K hK ↦ by
    rw [TStructure.op_isLE_iff, neg_zero, R.isGE_gluedTStructure_iff] at hK
    have : t_U.op.IsLE (R.jStar.op.obj K) 0 := (t_U.op_isLE_iff _ 0).mpr (by simpa using hK.1)
    have : t_Z.op.IsLE (R.iShriek.op.obj K) 0 := (t_Z.op_isLE_iff _ 0).mpr (by simpa using hK.2)
    have : t_U.IsLE ((R.jStar.op ⋙ D_U_dual).obj K) 0 := Functor.RightTExact.isLE_obj _ t_U.op _ _ 0
    have : t_Z.IsLE ((R.iShriek.op ⋙ D_Z_dual).obj K) 0 :=
      Functor.RightTExact.isLE_obj D_Z_dual t_Z.op t_Z _ 0
    exact (R.isLE_gluedTStructure_iff t_Z t_U _ 0).mpr
      ⟨t_U.isLE_of_iso (ej.app K).symm 0, t_Z.isLE_of_iso (eiStar.app K).symm 0⟩
  leftTExact := Functor.LeftTExact.mk _ _ _ fun K hK ↦ by
    rw [TStructure.op_isGE_iff, neg_zero, R.isLE_gluedTStructure_iff] at hK
    have : t_U.op.IsGE (R.jStar.op.obj K) 0 := (t_U.op_isGE_iff _ 0).mpr (by simpa using hK.1)
    have : t_Z.op.IsGE (R.iStar.op.obj K) 0 := (t_Z.op_isGE_iff _ 0).mpr (by simpa using hK.2)
    have : t_U.IsGE ((R.jStar.op ⋙ D_U_dual).obj K) 0 := Functor.LeftTExact.isGE_obj _ t_U.op _ _ 0
    have : t_Z.IsGE ((R.iStar.op ⋙ D_Z_dual).obj K) 0 := Functor.LeftTExact.isGE_obj _ t_Z.op _ _ 0
    exact (R.isGE_gluedTStructure_iff t_Z t_U _ 0).mpr
      ⟨t_U.isGE_of_iso (ej.app K).symm 0, t_Z.isGE_of_iso (eiShriek.app K).symm 0⟩
section DualHeartOps
variable (D_X_dual : D_Xᵒᵖ ⥤ D_X) [Functor.CommShift D_X_dual ℤ] [D_X_dual.IsTriangulated]
  [D_X_dual.TExact (R.gluedTStructure t_Z t_U).op (R.gluedTStructure t_Z t_U)]
/-- Contravariant Verdier heart duality preserves `R.HasICStalkCostalkBounds t_Z t_U`. -/
theorem hasICStalkCostalkBounds_dualHeart
    (D_Z_dual : D_Zᵒᵖ ⥤ D_Z) [Functor.CommShift D_Z_dual ℤ] [D_Z_dual.IsTriangulated]
    [D_Z_dual.TExact t_Z.op t_Z] (eiStar : D_X_dual ⋙ R.iStar ≅ R.iShriek.op ⋙ D_Z_dual)
    (eiShriek : D_X_dual ⋙ R.iShriek ≅ R.iStar.op ⋙ D_Z_dual)
    {G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory}
    (hG : R.HasICStalkCostalkBounds t_Z t_U G) : R.HasICStalkCostalkBounds t_Z t_U
      ((D_X_dual.dualHeart (R.gluedTStructure t_Z t_U)).obj (Opposite.op G)) := by
  let X := Opposite.op G.obj; have : t_Z.op.IsLE (R.iShriek.op.obj X) (-1) :=
    (t_Z.op_isLE_iff _ (-1)).mpr (by simpa using hG.2)
  have : t_Z.IsLE ((R.iShriek.op ⋙ D_Z_dual).obj X) (-1) :=
    Functor.RightTExact.isLE_obj D_Z_dual t_Z.op t_Z _ (-1)
  have : t_Z.op.IsGE (R.iStar.op.obj X) 1 := (t_Z.op_isGE_iff _ 1).mpr hG.1
  have : t_Z.IsGE ((R.iStar.op ⋙ D_Z_dual).obj X) 1 :=
    Functor.LeftTExact.isGE_obj D_Z_dual t_Z.op t_Z _ 1
  exact ⟨t_Z.isLE_of_iso (eiStar.app X).symm (-1), t_Z.isGE_of_iso (eiShriek.app X).symm 1⟩
section OpenIntertwining
variable (D_U_dual : D_Uᵒᵖ ⥤ D_U) [Functor.CommShift D_U_dual ℤ] [D_U_dual.IsTriangulated]
  [D_U_dual.TExact t_U.op t_U] (ej : D_X_dual ⋙ R.jStar ≅ R.jStar.op ⋙ D_U_dual)
/-- Canonical natural isomorphism intertwining contravariant Verdier heart duality with `j^*_♡`. -/
@[expose] noncomputable def dualHeartCompJStarHeartIso :
    D_X_dual.dualHeart (R.gluedTStructure t_Z t_U) ⋙ R.jStarHeart t_Z t_U ≅
      (R.jStarHeart t_Z t_U).op ⋙ D_U_dual.dualHeart t_U :=
  NatIso.ofComponents (fun G ↦ t_U.heart.isoMk (ej.app (Opposite.op G.unop.obj))) fun f ↦
    ObjectProperty.hom_ext _ (ej.hom.naturality f.unop.hom.op)

/-- Forward underlying morphism of `R.dualHeartCompJStarHeartIso`. -/
@[simp, grind =] lemma dualHeartCompJStarHeartIso_hom_app_hom (G) :
    ((R.dualHeartCompJStarHeartIso t_Z t_U D_X_dual D_U_dual ej).hom.app G).hom =
      ej.hom.app (Opposite.op G.unop.obj) := rfl

/-- Inverse underlying morphism of `R.dualHeartCompJStarHeartIso`. -/
@[simp, grind =] lemma dualHeartCompJStarHeartIso_inv_app_hom (G) :
    ((R.dualHeartCompJStarHeartIso t_Z t_U D_X_dual D_U_dual ej).inv.app G).hom =
      ej.inv.app (Opposite.op G.unop.obj) := rfl

/-- Intermediate extension `j_{!*}` commutes with contravariant Verdier heart duality. -/
noncomputable def dualHeartIntermediateExtensionIso
    [_root_.CategoryTheory.IsTriangulated D_Z] [_root_.CategoryTheory.IsTriangulated D_U]
    (D_Z_dual : D_Zᵒᵖ ⥤ D_Z) [Functor.CommShift D_Z_dual ℤ] [D_Z_dual.IsTriangulated]
    [D_Z_dual.TExact t_Z.op t_Z] (eiStar : D_X_dual ⋙ R.iStar ≅ R.iShriek.op ⋙ D_Z_dual)
    (eiShriek : D_X_dual ⋙ R.iShriek ≅ R.iStar.op ⋙ D_Z_dual) :
    (R.intermediateExtension t_Z t_U).op ⋙ D_X_dual.dualHeart (R.gluedTStructure t_Z t_U) ≅
      D_U_dual.dualHeart t_U ⋙ R.intermediateExtension t_Z t_U :=
  let t_X := R.gluedTStructure t_Z t_U
  let α : ((R.intermediateExtension t_Z t_U).op ⋙ D_X_dual.dualHeart t_X) ⋙
      R.jStarHeart t_Z t_U ≅ D_U_dual.dualHeart t_U :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (R.intermediateExtension t_Z t_U).op
      (R.dualHeartCompJStarHeartIso t_Z t_U D_X_dual D_U_dual ej) ≪≫
      (Functor.associator (R.intermediateExtension t_Z t_U).op (R.jStarHeart t_Z t_U).op
        (D_U_dual.dualHeart t_U)).symm ≪≫
      Functor.isoWhiskerRight (NatIso.op (R.jStarIntermediateExtensionIso t_Z t_U)).symm
        (D_U_dual.dualHeart t_U) ≪≫ Functor.leftUnitor (D_U_dual.dualHeart t_U)
  have hB : ∀ F : (t_U.heart.FullSubcategory)ᵒᵖ, R.HasICStalkCostalkBounds t_Z t_U
      (((R.intermediateExtension t_Z t_U).op ⋙ D_X_dual.dualHeart t_X).obj F) := fun F ↦
    R.hasICStalkCostalkBounds_dualHeart t_Z t_U D_X_dual D_Z_dual eiStar eiShriek
      (R.hasICStalkCostalkBounds_intermediateExtension t_Z t_U F.unop)
  NatIso.ofComponents (fun F ↦ R.intermediateExtensionUniqueIso t_Z t_U (hB F) (α.app F))
    fun {F₁ F₂} f ↦ map_jStarHeart_injective R t_Z t_U
      ((R.isLE_iStar_neg_one_iff_forall_hom_iLowerStarHeart_eq_zero t_Z t_U _).mp (hB F₁).1) <| by
        have hnat₁ : (R.jStarHeart t_Z t_U).map
            (((R.intermediateExtension t_Z t_U).op ⋙ D_X_dual.dualHeart t_X).map f) ≫
            (α.app F₂).hom = (α.app F₁).hom ≫ (D_U_dual.dualHeart t_U).map f := α.hom.naturality f
        have hnat₂ : (R.jStarHeart t_Z t_U).map
            ((D_U_dual.dualHeart t_U ⋙ R.intermediateExtension t_Z t_U).map f) ≫
            (R.jStarIntermediateExtensionIso t_Z t_U).hom.app ((D_U_dual.dualHeart t_U).obj F₂) =
            (R.jStarIntermediateExtensionIso t_Z t_U).hom.app ((D_U_dual.dualHeart t_U).obj F₁) ≫
            (D_U_dual.dualHeart t_U).map f :=
          (R.jStarIntermediateExtensionIso t_Z t_U).hom.naturality ((D_U_dual.dualHeart t_U).map f)
        rw [← cancel_mono ((R.jStarIntermediateExtensionIso t_Z t_U).hom.app
            ((D_U_dual.dualHeart t_U).obj F₂)), Functor.map_comp, assoc,
          R.jStarHeart_map_intermediateExtensionUniqueIso_hom, Functor.map_comp, assoc, hnat₂,
          ← assoc, R.jStarHeart_map_intermediateExtensionUniqueIso_hom]; exact hnat₁
end OpenIntertwining
end DualHeartOps
end VerdierHeartDuality
end RecollementTheory
section ProductRecollementRealization
variable {D_Z : Type u₁} {D_U : Type u₂} [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
  [HasShift D_Z ℤ] [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  [_root_.CategoryTheory.IsTriangulated D_Z] [Category.{v₂} D_U] [Preadditive D_U]
  [HasZeroObject D_U] [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive]
  [Pretriangulated D_U] [_root_.CategoryTheory.IsTriangulated D_U]
  (t_Z : TStructure D_Z) (t_U : TStructure D_U)
/-- Open-supported section functor `D_U^♡ ⥤ (D_Z × D_U)^♡` sending `F` to `(0, F)`. -/
@[expose] noncomputable def prodOpenHeartSection : t_U.heart.FullSubcategory ⥤
      ((Recollement.prod D_Z D_U).gluedTStructure t_Z t_U).heart.FullSubcategory :=
  Prod.sectR (⟨0, t_Z.heart_zero⟩ : t_Z.heart.FullSubcategory) t_U.heart.FullSubcategory ⋙
    (prodHeartEquiv t_Z t_U).inverse

/-- Unfolding identity for `prodOpenHeartSection t_Z t_U`. -/
lemma prodOpenHeartSection_def : prodOpenHeartSection t_Z t_U = Prod.sectR
    (⟨0, t_Z.heart_zero⟩ : t_Z.heart.FullSubcategory) _ ⋙ (prodHeartEquiv t_Z t_U).inverse := rfl

/-- Underlying object of `(prodOpenHeartSection t_Z t_U).obj F`. -/
@[simp, grind =] lemma prodOpenHeartSection_obj_obj (F : t_U.heart.FullSubcategory) :
    ((prodOpenHeartSection t_Z t_U).obj F).obj = ((0 : D_Z), F.obj) := rfl

/-- Underlying morphism of `(prodOpenHeartSection t_Z t_U).map f`. -/
@[simp, grind =] lemma prodOpenHeartSection_map_hom {F₁ F₂ : t_U.heart.FullSubcategory}
    (f : F₁ ⟶ F₂) : ((prodOpenHeartSection t_Z t_U).map f).hom = (0, f.hom) :=
  Prod.hom_ext ((isZero_zero D_Z).eq_of_src _ _) rfl

/-- Closed-supported section functor `D_Z^♡ ⥤ (D_Z × D_U)^♡` sending `A` to `(A, 0)`. -/
@[expose] noncomputable def prodClosedHeartSection : t_Z.heart.FullSubcategory ⥤
      ((Recollement.prod D_Z D_U).gluedTStructure t_Z t_U).heart.FullSubcategory :=
  Prod.sectL t_Z.heart.FullSubcategory (⟨0, t_U.heart_zero⟩ : t_U.heart.FullSubcategory) ⋙
    (prodHeartEquiv t_Z t_U).inverse

/-- Unfolding identity for `prodClosedHeartSection t_Z t_U`. -/
lemma prodClosedHeartSection_def : prodClosedHeartSection t_Z t_U = Prod.sectL _
    (⟨0, t_U.heart_zero⟩ : t_U.heart.FullSubcategory) ⋙ (prodHeartEquiv t_Z t_U).inverse := rfl

/-- Underlying object of `(prodClosedHeartSection t_Z t_U).obj A`. -/
@[simp, grind =] lemma prodClosedHeartSection_obj_obj (A : t_Z.heart.FullSubcategory) :
    ((prodClosedHeartSection t_Z t_U).obj A).obj = (A.obj, (0 : D_U)) := rfl

/-- Underlying morphism of `(prodClosedHeartSection t_Z t_U).map f`. -/
@[simp, grind =] lemma prodClosedHeartSection_map_hom {A₁ A₂ : t_Z.heart.FullSubcategory}
    (f : A₁ ⟶ A₂) : ((prodClosedHeartSection t_Z t_U).map f).hom = (f.hom, 0) :=
  Prod.hom_ext rfl ((isZero_zero D_U).eq_of_src _ _)

/-- On `Recollement.prod D_Z D_U`, every `(0, F)` satisfies `HasICStalkCostalkBounds`. -/
theorem hasICStalkCostalkBounds_prodOpenHeartSection (F : t_U.heart.FullSubcategory) :
    (Recollement.prod D_Z D_U).HasICStalkCostalkBounds t_Z t_U
      ((prodOpenHeartSection t_Z t_U).obj F) := by
  rw [hasICStalkCostalkBounds_iff, prod_iStar, prod_iShriek, prodOpenHeartSection_obj_obj,
    Prod.fst_obj]; exact ⟨inferInstance, inferInstance⟩

/-- On `Recollement.prod D_Z D_U`, `^p j_!` is naturally isomorphic to `prodOpenHeartSection`. -/
noncomputable def prodHeartJShriekIso :
    (Recollement.prod D_Z D_U).heartJShriek t_Z t_U ≅ prodOpenHeartSection t_Z t_U :=
  let t_X := (Recollement.prod D_Z D_U).gluedTStructure t_Z t_U; NatIso.ofComponents
    (fun F ↦ t_X.ιCompHeartCohomology₀Iso.app ((prodOpenHeartSection t_Z t_U).obj F)) fun f ↦ by
      have h : ((Recollement.prod D_Z D_U).heartJShriek t_Z t_U).map f =
          (t_X.heart.ι ⋙ t_X.heartCohomology₀).map ((prodOpenHeartSection t_Z t_U).map f) :=
        congrArg t_X.heartCohomology₀.map (Prod.hom_ext ((isZero_zero D_Z).eq_of_src _ _) rfl)
      exact (congrArg (· ≫ _) h).trans (t_X.ιCompHeartCohomology₀Iso.hom.naturality _)

/-- On `Recollement.prod D_Z D_U`, `^p j_*` is naturally isomorphic to `prodOpenHeartSection`. -/
noncomputable def prodHeartJLowerStarIso :
    (Recollement.prod D_Z D_U).heartJLowerStar t_Z t_U ≅ prodOpenHeartSection t_Z t_U :=
  let t_X := (Recollement.prod D_Z D_U).gluedTStructure t_Z t_U; NatIso.ofComponents
    (fun F ↦ t_X.ιCompHeartCohomology₀Iso.app ((prodOpenHeartSection t_Z t_U).obj F)) fun f ↦ by
      have h : ((Recollement.prod D_Z D_U).heartJLowerStar t_Z t_U).map f =
          (t_X.heart.ι ⋙ t_X.heartCohomology₀).map ((prodOpenHeartSection t_Z t_U).map f) :=
        congrArg t_X.heartCohomology₀.map (Prod.hom_ext ((isZero_zero D_Z).eq_of_src _ _) rfl)
      exact (congrArg (· ≫ _) h).trans (t_X.ιCompHeartCohomology₀Iso.hom.naturality _)

/-- On `Recollement.prod D_Z D_U`, `j_{!*}` is naturally isomorphic to `prodOpenHeartSection`. -/
noncomputable def prodIntermediateExtensionIso :
    (Recollement.prod D_Z D_U).intermediateExtension t_Z t_U ≅ prodOpenHeartSection t_Z t_U :=
  let R₀ := Recollement.prod D_Z D_U
  (NatIso.ofComponents (fun F ↦ R₀.intermediateExtensionUniqueIso t_Z t_U
      (hasICStalkCostalkBounds_prodOpenHeartSection t_Z t_U F) (t_U.heart.isoMk (Iso.refl F.obj)))
    fun {F₁ F₂} f ↦ map_jStarHeart_injective R₀ t_Z t_U
      ((R₀.isLE_iStar_neg_one_iff_forall_hom_iLowerStarHeart_eq_zero t_Z t_U _).mp
        (hasICStalkCostalkBounds_prodOpenHeartSection t_Z t_U F₁).1) <| by
        have hnat : (R₀.jStarHeart t_Z t_U).map ((R₀.intermediateExtension t_Z t_U).map f) ≫
            (R₀.jStarIntermediateExtensionIso t_Z t_U).hom.app F₂ =
            (R₀.jStarIntermediateExtensionIso t_Z t_U).hom.app F₁ ≫ f :=
          (R₀.jStarIntermediateExtensionIso t_Z t_U).hom.naturality f
        rw [← cancel_mono ((R₀.jStarIntermediateExtensionIso t_Z t_U).hom.app F₂), Functor.map_comp,
          assoc, R₀.jStarHeart_map_intermediateExtensionUniqueIso_hom, Functor.map_comp, assoc,
          hnat, ← assoc, R₀.jStarHeart_map_intermediateExtensionUniqueIso_hom]
        exact ObjectProperty.hom_ext _ ((comp_id f.hom).trans (id_comp f.hom).symm)).symm

/-- On `Recollement.prod D_Z D_U`, `(A, 0)` satisfies `HasICStalkCostalkBounds` iff `IsZero A`. -/
theorem hasICStalkCostalkBounds_prodClosedHeartSection_iff (A : t_Z.heart.FullSubcategory) :
    (Recollement.prod D_Z D_U).HasICStalkCostalkBounds t_Z t_U
      ((prodClosedHeartSection t_Z t_U).obj A) ↔ IsZero A := by
  refine ⟨fun ⟨hLE, _⟩ ↦ ?_, fun hZA ↦ ?_⟩
  · rw [prod_iStar, prodClosedHeartSection_obj_obj, Prod.fst_obj] at hLE
    have : t_Z.IsGE A.obj 0 := ((t_Z.mem_heart_iff _).mp A.2).2
    exact IsZero.of_full_of_faithful_of_isZero t_Z.heart.ι A (t_Z.isZero A.obj (-1) 0 (by lia))
  · have hZA0 := t_Z.heart.ι.map_isZero hZA; rw [hasICStalkCostalkBounds_iff, prod_iStar,
      prod_iShriek, prodClosedHeartSection_obj_obj,
      Prod.fst_obj]; exact ⟨t_Z.isLE_of_isZero hZA0 (-1), t_Z.isGE_of_isZero hZA0 1⟩
end ProductRecollementRealization
section RatDerivedProductWitnesses
/-- Concrete `DerivedCategory (ModuleCat ℚ)` witness separating `j_{!*}(ℚ[0])` from `(ℚ[0], 0)`. -/
theorem rat_prod_intermediateExtension_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
    let D := DerivedCategory (ModuleCat.{0} ℚ); let t : TStructure D := DerivedCategory.TStructure.t
    let R := Recollement.prod D D
    let Q₀ : t.heart.FullSubcategory := ⟨(DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ),
      TStructure.derivedCategory_singleFunctor_zero_self_mem_heart ℚ⟩
    let openIC := (R.intermediateExtension t t).obj Q₀
    let closedSky := (prodClosedHeartSection t t).obj Q₀
    Simple Q₀ ∧ Nonempty (openIC ≅ (prodOpenHeartSection t t).obj Q₀) ∧ ¬ IsZero openIC ∧
      Simple openIC ∧ R.HasICStalkCostalkBounds t t openIC ∧ ¬ IsZero closedSky ∧
      ¬ t.IsLE (R.iStar.obj closedSky.obj) (-1) ∧ ¬ t.IsGE (R.iShriek.obj closedSky.obj) 1 ∧
      ¬ R.HasICStalkCostalkBounds t t closedSky := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  let D := DerivedCategory (ModuleCat.{0} ℚ); let t : TStructure D := DerivedCategory.TStructure.t
  let R := Recollement.prod D D
  let Q₀ : t.heart.FullSubcategory := ⟨(DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ),
    TStructure.derivedCategory_singleFunctor_zero_self_mem_heart ℚ⟩
  have hSQ : Simple Q₀ := CategoryTheory.simple_derivedCategory_heart_singleFunctor_zero _
  have hSIC := R.simple_intermediateExtension t t Q₀; have hNZ :=
    TStructure.derivedCategory_singleFunctor_zero_self_not_isZero ℚ
  have hNotLE : ¬ t.IsLE (R.iStar.obj ((prodClosedHeartSection t t).obj Q₀).obj) (-1) := fun h ↦ by
    rw [prod_iStar, prodClosedHeartSection_obj_obj, Prod.fst_obj] at h
    have : t.IsGE Q₀.obj 0 := ((t.mem_heart_iff Q₀.obj).mp Q₀.2).2
    exact hNZ (t.isZero Q₀.obj (-1) 0 (by lia))
  have hNotGE : ¬ t.IsGE (R.iShriek.obj ((prodClosedHeartSection t t).obj Q₀).obj) 1 := fun h ↦ by
    rw [prod_iShriek, prodClosedHeartSection_obj_obj, Prod.fst_obj] at h
    have : t.IsLE Q₀.obj 0 := ((t.mem_heart_iff Q₀.obj).mp Q₀.2).1
    exact hNZ (t.isZero Q₀.obj 0 1 (by lia))
  exact ⟨hSQ, ⟨(prodIntermediateExtensionIso t t).app Q₀⟩, @Simple.not_isZero _ _ _ _ hSIC, hSIC,
    R.hasICStalkCostalkBounds_intermediateExtension t t Q₀,
    fun hZ ↦ hNZ (R.iStar.map_isZero ((R.gluedTStructure t t).heart.ι.map_isZero hZ)),
    hNotLE, hNotGE, fun hB ↦ hNotLE hB.1⟩
end RatDerivedProductWitnesses
end CategoryTheory.Triangulated.Recollement
end
