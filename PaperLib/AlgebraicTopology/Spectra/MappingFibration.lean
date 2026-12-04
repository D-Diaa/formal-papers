module

public import PaperLib.AlgebraicTopology.Spectra.HomotopyCofibrancy
public import PaperLib.AlgebraicTopology.Spectra.LevelFibrancy

import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Simplicial Mapping-Space Fibrations and SM7 for Symmetric Spectra

This module develops the simplicial pullback-hom and pushout-product lifting properties for
symmetric spectra (`SymmetricSpectrum`). Starting from the natural isomorphism
`Map_*(K₊, Z) ≅ Fun(K, Z)` between based mapping spaces out of disjoint-basepoint simplicial sets
and unpointed function complexes, we assemble the simplicial tensor, cotensor, and mapping-space
bifunctors into two parametrized adjunctions (`simplicialTensor ⊣₂ simplicialCotensor` and
`simplicialTensor.flip ⊣₂ simplicialMappingSpace`), identify the levelwise cotensor pullback-hom
corner with the unpointed cartesian pullback-hom corner in `SSet`, and deduce all four assertions
of the simplicial mapping-space fibration theorem.

## Main declarations

* `SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms`, `SSet.mono_pushoutObjObjι`,
  `SSet.rlp_monomorphisms_pullbackObjObjπ_of_rlp`: trivial fibrations are weak homotopy
  equivalences, and pushout-products/pullback-homs preserve monomorphisms and trivial fibrations.
* `TauCeti.PointedSSet.ihomAddBasepointRightIso`: natural isomorphism
  `((ihom (addBasepoint.obj K)).obj Z).right ≅ (ihom K).obj Z.right`.
* `TauCeti.SymmetricSpectrum.simplicialTensor`, `simplicialCotensor`, `simplicialMappingSpace`,
  `simplicialTensorCotensorAdjunction₂`, `simplicialTensorMappingSpaceAdjunction₂`: two-variable
  simplicial adjunction and three-way lifting equivalences.
* `TauCeti.SymmetricSpectrum.cotensorLevelRightIso`, `cotensorPullbackLevelArrowIso`: levelwise
  cotensor pullback-hom identification and its three lifting regimes.
* `TauCeti.SymmetricSpectrum.fibration_mappingSpacePullback_π`,
  `rlp_monomorphisms_mappingSpacePullback_π_of_llp`,
  `rlp_monomorphisms_mappingSpacePullback_π_of_trivial`,
  `projectiveCofibrations_simplicialTensor_pushoutObjObj_ι`: general SM7 pullback-hom and
  pushout-product theorems.
* `TauCeti.SymmetricSpectrum.fibration_mappingSpacePre_right`,
  `fibration_mappingSpace_map_right`, `kanComplex_mappingSpace_right`,
  `projectiveCofibrations_levelSmash_addBasepoint_map` (with trivial-fibration, weak-equivalence,
  and terminal-fibration counterparts): the four conclusions of the mapping-space fibration theorem.
-/

public section

universe u

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory Limits Opposite
open HomotopicalAlgebra
open SSet.modelCategoryQuillen

/-! ### Simplicial-set trivial-fibration and monomorphism pushout-product helpers -/

namespace SSet

/-- Every morphism of simplicial sets having the right lifting property against all monomorphisms
is a weak homotopy equivalence. -/
lemma isWeakHomotopyEquivalence_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : SSet.IsWeakHomotopyEquivalence p := by
  have := isSplitEpi_of_rlp_monomorphisms hp
  let h := Shrinking.ofRLP hp (section_ p) (IsSplitEpi.id p)
  exact IsWeakHomotopyEquivalence.of_homotopy p h.homotopy
    (RelativeMorphism.Homotopy.ofEq (congrArg _ h.section_comp))

/-- The cartesian pushout-product of two monomorphisms of simplicial sets is a monomorphism. -/
lemma mono_pushoutObjObjι {X₁ X₂ Y₁ Y₂ : SSet.{u}} {i : X₁ ⟶ Y₁} {j : X₂ ⟶ Y₂}
    [Mono i] [Mono j] (sq : (curriedTensor SSet.{u}).PushoutObjObj i j) : Mono sq.ι := by
  let S := Subcomplex.range i
  let T := Subcomplex.range j
  let e₁ : Arrow.mk i ≅ Arrow.mk S.ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange i)) (Iso.refl Y₁)
      ((Category.comp_id _).trans (Subcomplex.toRange_ι i).symm)
  let e₂ : Arrow.mk j ≅ Arrow.mk T.ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange j)) (Iso.refl Y₂)
      ((Category.comp_id _).trans (Subcomplex.toRange_ι j).symm)
  let sq' := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) S.ι j
  let e : Arrow.mk sq.ι ≅ Arrow.mk (S.unionProd T).ι :=
    (Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := Arrow.mk i) (f₁' := Arrow.mk S.ι)
        (f₂ := Arrow.mk j) sq sq' e₁).trans
      (Functor.PushoutObjObj.ι_iso_of_iso_right (f₁ := Arrow.mk S.ι) (f₂ := Arrow.mk j)
        (f₂' := Arrow.mk T.ι) sq' (Subcomplex.unionProd.pushoutObjObj S T) e₂)
  exact ((MorphismProperty.monomorphisms SSet.{u}).arrow_mk_iso_iff e).2
    (MorphismProperty.monomorphisms.infer_property _)

/-- The pullback-hom of a monomorphism and a trivial fibration in `SSet` is a trivial fibration. -/
lemma rlp_monomorphisms_pullbackObjObjπ_of_rlp {X₁ Y₁ E B : SSet.{u}} {i : X₁ ⟶ Y₁} {p : E ⟶ B}
    [Mono i] (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp sq₁₃.π := by
  intro _ _ j (_ : Mono j)
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  have : Mono sq₁₂.ι := mono_pushoutObjObjι sq₁₂
  exact hp _ (MorphismProperty.monomorphisms.infer_property sq₁₂.ι)

end SSet

namespace TauCeti

/-! ### Identification of `Map_*(K₊, Z)^un` with `Fun(K, Z^un)` -/

namespace PointedSSet

/-- Evaluation of precomposition on simplices of the unpointed internal hom in `SSet`. -/
private lemma sset_pre_app_app {K L Y : SSet.{u}} (f : K ⟶ L) {n m : SimplexCategoryᵒᵖ}
    (φ : ((CategoryTheory.ihom L).obj Y).obj n) (g : n ⟶ m) (x : K.obj m) :
    (((MonoidalClosed.pre f).app Y).app n φ).app m g x = φ.app m g (f.app m x) := by
  have h := congrArg (fun k : K ⊗ (CategoryTheory.ihom L).obj Y ⟶ Y ↦
      k.app m (x, ((CategoryTheory.ihom L).obj Y).map g φ))
    (MonoidalClosed.id_tensor_pre_app_comp_ev f Y)
  have hn := congrArg (fun ψ : ((CategoryTheory.ihom K).obj Y).obj m ↦ ψ.app m (𝟙 m) x)
    (NatTrans.naturality_apply ((MonoidalClosed.pre f).app Y) g φ)
  change (((MonoidalClosed.pre f).app Y).app m
      (((CategoryTheory.ihom L).obj Y).map g φ)).app m (𝟙 m) x =
    φ.app m (g ≫ 𝟙 m) (f.app m x) at h
  change (((MonoidalClosed.pre f).app Y).app n φ).app m (g ≫ 𝟙 m) x = _ at hn
  simpa only [Category.comp_id] using hn.trans h

/-- Canonical isomorphism `Map_*(K₊, Z)^un ≅ Fun(K, Z^un)` restricting a based mapping simplex on
`K₊` to the non-basepoint summand `some : K ↪ K₊`, and inversely extending by the basepoint. -/
def ihomAddBasepointRightIso (K : SSet.{u}) (Z : PointedSSet.{u}) :
    ((CategoryTheory.ihom (addBasepoint.obj K)).obj Z).right ≅
      (CategoryTheory.ihom K).obj Z.right where
  hom :=
    { app n := ↾fun φ ↦
        { app m f := ↾fun x ↦ (φ : (basedMaps (addBasepoint.obj K) Z).obj n).1.app m f (some x)
          naturality g f := by
            ext x
            exact congr_hom
              ((φ : (basedMaps (addBasepoint.obj K) Z).obj n).1.naturality g f)
              (some x : Option (K.obj _)) }
      naturality _ _ _ := rfl }
  inv :=
    { app n := ↾fun ψ ↦
        ⟨{ app m f := ↾fun
            | none => Z.point m
            | some x => ψ.app m f x
           naturality g f := by
            ext x
            cases x with
            | none => exact (Z.map_point g).symm
            | some x => exact congr_hom (ψ.naturality g f) x },
          (mem_basedMaps_iff _).2 fun _ _ ↦ by rw [addBasepoint_obj_point]; rfl⟩
      naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n : 1; apply ConcreteCategory.hom_ext; intro φ
    refine ihom_obj_right_ext fun m f x ↦ ?_
    cases x with
    | none =>
      let φ' : (basedMaps (addBasepoint.obj K) Z).obj n := φ
      change Z.point m = φ'.1.app m f none
      rw [← addBasepoint_obj_point K m]
      exact (basedMaps_app_point φ' f).symm
    | some _ => rfl
  inv_hom_id := rfl

/-- Applying `(ihomAddBasepointRightIso K Z).hom` restricts a based simplex to `some x`. -/
@[simp] lemma ihomAddBasepointRightIso_hom_app_app_apply (K : SSet.{u}) (Z : PointedSSet.{u})
    {n m : SimplexCategoryᵒᵖ} (φ : ((CategoryTheory.ihom (addBasepoint.obj K)).obj Z).right.obj n)
    (f : n ⟶ m) (x : K.obj m) :
    ((ihomAddBasepointRightIso K Z).hom.app n φ).app m f x =
      (φ : (basedMaps (addBasepoint.obj K) Z).obj n).1.app m f (some x) := by rfl

/-- `(ihomAddBasepointRightIso K Z).inv` sends the disjoint basepoint `none` to `Z.point m`. -/
@[simp] lemma ihomAddBasepointRightIso_inv_app_coe_app_none (K : SSet.{u}) (Z : PointedSSet.{u})
    {n m : SimplexCategoryᵒᵖ} (ψ : ((CategoryTheory.ihom K).obj Z.right).obj n) (f : n ⟶ m) :
    (((ihomAddBasepointRightIso K Z).inv.app n ψ :
      (basedMaps (addBasepoint.obj K) Z).obj n).1.app m f none) = Z.point m := by rfl

/-- `(ihomAddBasepointRightIso K Z).inv` evaluates on `some x` by applying `ψ`. -/
@[simp] lemma ihomAddBasepointRightIso_inv_app_coe_app_some (K : SSet.{u}) (Z : PointedSSet.{u})
    {n m : SimplexCategoryᵒᵖ} (ψ : ((CategoryTheory.ihom K).obj Z.right).obj n) (f : n ⟶ m)
    (x : K.obj m) :
    (((ihomAddBasepointRightIso K Z).inv.app n ψ :
      (basedMaps (addBasepoint.obj K) Z).obj n).1.app m f (some x)) = ψ.app m f x := by rfl

/-- Naturality of `Map_*(K₊, Z)^un ≅ Fun(K, Z^un)` in the target `Z`. -/
@[simp↓, reassoc (attr := simp↓)] lemma ihomAddBasepointRightIso_hom_naturality_right
    (K : SSet.{u}) {Y Z : PointedSSet.{u}} (p : Y ⟶ Z) :
    ((CategoryTheory.ihom (addBasepoint.obj K)).map p).right ≫
        (ihomAddBasepointRightIso K Z).hom =
      (ihomAddBasepointRightIso K Y).hom ≫ (CategoryTheory.ihom K).map p.right := by rfl

/-- Contravariant naturality of `Map_*(K₊, Z)^un ≅ Fun(K, Z^un)` along `j : K ⟶ L`. -/
@[reassoc] lemma ihomAddBasepointRightIso_hom_naturality_left {K L : SSet.{u}} (j : K ⟶ L)
    (Z : PointedSSet.{u}) :
    ((MonoidalClosed.pre (addBasepoint.map j)).app Z).right ≫
        (ihomAddBasepointRightIso K Z).hom =
      (ihomAddBasepointRightIso L Z).hom ≫ (MonoidalClosed.pre j).app Z.right := by
  ext n : 1; apply ConcreteCategory.hom_ext; intro φ
  refine Functor.functorHom_ext fun m f ↦ ?_; ext x
  exact (pre_right_app_coe_app_apply (addBasepoint.map j) φ f (some x)).trans
    ((congrArg ((φ : (basedMaps (addBasepoint.obj L) Z).obj n).1.app m f)
      (addBasepoint_map_right_app_some j m x)).trans
      (sset_pre_app_app j ((ihomAddBasepointRightIso L Z).hom.app n φ) f x).symm)

end PointedSSet

/-! ### Simplicial tensor, cotensor, and mapping-space bifunctors and parametrized adjunctions -/

namespace SymmetricSpectrum

open PointedSSet

/-- Simplicial tensor bifunctor `(K, A) ↦ A ∧ K₊` on symmetric spectra. -/
@[expose]
noncomputable def simplicialTensor : SSet.{0} ⥤ SymmetricSpectrum ⥤ SymmetricSpectrum where
  obj K := levelSmashRight (addBasepoint.obj K)
  map {K L} j :=
    { app A := (levelSmash A).map (addBasepoint.map j)
      naturality A B f := by
        apply Mod.Hom.ext
        exact (whisker_exchange f.hom ((SymmetricSequence.free 0).map
          (addBasepoint.map j))).symm }
  map_id K := by
    ext A : 2; change (levelSmash A).map (addBasepoint.map (𝟙 K)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp j₁ j₂ := by
    ext A : 2; change (levelSmash A).map (addBasepoint.map (j₁ ≫ j₂)) =
      (levelSmash A).map (addBasepoint.map j₁) ≫ (levelSmash A).map (addBasepoint.map j₂)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- Object action of `simplicialTensor`: `(K, A) ↦ A ∧ K₊`. -/
@[simp] lemma simplicialTensor_obj_obj (K : SSet.{0}) (A : SymmetricSpectrum) :
    (simplicialTensor.obj K).obj A = (levelSmash A).obj (addBasepoint.obj K) := rfl

/-- Spectrum-morphism action of `simplicialTensor.obj K`. -/
@[simp] lemma simplicialTensor_obj_map (K : SSet.{0}) {A B : SymmetricSpectrum} (i : A ⟶ B) :
    (simplicialTensor.obj K).map i = (levelSmashRight (addBasepoint.obj K)).map i := rfl

/-- Simplicial-map action of `simplicialTensor` at a symmetric spectrum `A`. -/
@[simp] lemma simplicialTensor_map_app {K L : SSet.{0}} (j : K ⟶ L) (A : SymmetricSpectrum) :
    (simplicialTensor.map j).app A = (levelSmash A).map (addBasepoint.map j) := rfl

/-- Simplicial cotensor bifunctor `(K, E) ↦ E^{K₊}` on symmetric spectra. -/
@[expose]
noncomputable def simplicialCotensor : SSet.{0}ᵒᵖ ⥤ SymmetricSpectrum ⥤ SymmetricSpectrum :=
  (addBasepoint ⋙ free 0).op ⋙ MonoidalClosed.internalHom

/-- Object action of `simplicialCotensor`: `(K, E) ↦ E^{K₊}`. -/
@[simp] lemma simplicialCotensor_obj_obj (K : SSet.{0}ᵒᵖ) (E : SymmetricSpectrum) :
    (simplicialCotensor.obj K).obj E = (cotensor (addBasepoint.obj K.unop)).obj E := rfl

/-- Spectrum-morphism action of `simplicialCotensor.obj K`. -/
@[simp] lemma simplicialCotensor_obj_map (K : SSet.{0}ᵒᵖ) {E F : SymmetricSpectrum} (p : E ⟶ F) :
    (simplicialCotensor.obj K).map p = (cotensor (addBasepoint.obj K.unop)).map p := rfl

/-- Contravariant simplicial-map action of `simplicialCotensor` at a symmetric spectrum `E`. -/
@[simp] lemma simplicialCotensor_map_app {K L : SSet.{0}} (j : K ⟶ L) (E : SymmetricSpectrum) :
    (simplicialCotensor.map j.op).app E =
      (MonoidalClosed.pre ((free 0).map (addBasepoint.map j))).app E := rfl

/-- Unpointed simplicial mapping-space bifunctor `(A, E) ↦ Map(A, E)^un`. -/
@[expose]
noncomputable def simplicialMappingSpace :
    SymmetricSpectrumᵒᵖ ⥤ SymmetricSpectrum ⥤ SSet.{0} where
  obj A := mappingSpace A.unop ⋙ forgetBasepoint
  map f :=
    { app E := (mappingSpacePre f.unop E).right
      naturality _ _ g := by
        have h := congrArg Under.Hom.right (mappingSpacePre_naturality f.unop g)
        simpa only [Functor.comp_map, Under.forget_map, Under.comp_right] using h.symm }
  map_id A := by
    ext E : 2; change (mappingSpacePre (𝟙 A.unop) E).right = 𝟙 _
    rw [mappingSpacePre_id]; rfl
  map_comp f g := by
    ext E : 2; change (mappingSpacePre (g.unop ≫ f.unop) E).right =
      (mappingSpacePre f.unop E).right ≫ (mappingSpacePre g.unop E).right
    rw [mappingSpacePre_comp]; rfl

/-- Object action of `simplicialMappingSpace`: `(A, E) ↦ Map(A, E)^un`. -/
@[simp] lemma simplicialMappingSpace_obj_obj (A : SymmetricSpectrumᵒᵖ) (E : SymmetricSpectrum) :
    (simplicialMappingSpace.obj A).obj E = ((mappingSpace A.unop).obj E).right := rfl

/-- Covariant spectrum-morphism action of `simplicialMappingSpace.obj A`. -/
@[simp] lemma simplicialMappingSpace_obj_map (A : SymmetricSpectrumᵒᵖ) {E F : SymmetricSpectrum}
    (p : E ⟶ F) : (simplicialMappingSpace.obj A).map p = ((mappingSpace A.unop).map p).right := rfl

/-- Contravariant spectrum-morphism action of `simplicialMappingSpace` at `E`. -/
@[simp] lemma simplicialMappingSpace_map_app {A B : SymmetricSpectrum} (i : A ⟶ B)
    (E : SymmetricSpectrum) :
    (simplicialMappingSpace.map i.op).app E = (mappingSpacePre i E).right := rfl

/-- Parametrized adjunction `simplicialTensor ⊣₂ simplicialCotensor` between smashing with `K₊`
and cotensoring with `K₊`. -/
noncomputable def simplicialTensorCotensorAdjunction₂ :
    simplicialTensor ⊣₂ simplicialCotensor :=
  ParametrizedAdjunction.mk'
    (fun K ↦ levelSmashCotensorAdjunction (addBasepoint.obj K))
    (fun {K L} j A E g ↦ by
      let g' : (levelSmashRight (addBasepoint.obj L)).obj A ⟶ E := g
      have hnat : A ◁ (free 0).map (addBasepoint.map j) ≫
            (Mod.tensorFreeIso A).hom.app ((SymmetricSequence.free 0).obj (addBasepoint.obj L)) =
          (Mod.tensorFreeIso A).hom.app ((SymmetricSequence.free 0).obj (addBasepoint.obj K)) ≫
            (levelSmash A).map (addBasepoint.map j) :=
        (Mod.tensorFreeIso A).hom.naturality ((SymmetricSequence.free 0).map (addBasepoint.map j))
      have hcurry : MonoidalClosed.curry
            ((β_ ((free 0).obj (addBasepoint.obj K)) A).hom ≫
              (Mod.tensorFreeIso A).hom.app ((SymmetricSequence.free 0).obj (addBasepoint.obj K)) ≫
              (levelSmash A).map (addBasepoint.map j) ≫ g') =
          MonoidalClosed.curry
            ((β_ ((free 0).obj (addBasepoint.obj L)) A).hom ≫
              (Mod.tensorFreeIso A).hom.app ((SymmetricSequence.free 0).obj (addBasepoint.obj L)) ≫
              g') ≫
            (MonoidalClosed.pre ((free 0).map (addBasepoint.map j))).app E := by
        rw [MonoidalClosed.curry_pre_app]
        congr 1
        rw [BraidedCategory.braiding_naturality_left_assoc]
        exact congrArg ((β_ _ A).hom ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ g') hnat.symm).trans (Category.assoc _ _ _)))
      exact (levelSmashCotensorAdjunction_homEquiv_apply (addBasepoint.obj K)
          ((levelSmash A).map (addBasepoint.map j) ≫ g')).trans
        ((Mod.curry_eq_tensorHomEquiv ((free 0).obj (addBasepoint.obj K)) A E _).symm.trans
          (hcurry.trans
            (congrArg (· ≫ (MonoidalClosed.pre ((free 0).map (addBasepoint.map j))).app E)
              ((Mod.curry_eq_tensorHomEquiv ((free 0).obj (addBasepoint.obj L)) A E _).trans
                (levelSmashCotensorAdjunction_homEquiv_apply (addBasepoint.obj L) g').symm)))))

/-- At each simplicial set `K`, the underlying adjunction of `simplicialTensorCotensorAdjunction₂`
is `levelSmashCotensorAdjunction (addBasepoint.obj K)`. -/
lemma simplicialTensorCotensorAdjunction₂_adj (K : SSet.{0}) :
    simplicialTensorCotensorAdjunction₂.adj K =
      levelSmashCotensorAdjunction (addBasepoint.obj K) := by rfl

private noncomputable def simplicialTensorFlipIso (A : SymmetricSpectrum) :
    addBasepoint ⋙ levelSmash A ≅ simplicialTensor.flip.obj A :=
  NatIso.ofComponents (fun K ↦ eqToIso (simplicialTensor_obj_obj K A).symm) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

private noncomputable def simplicialMappingSpaceObjIso (A : SymmetricSpectrum) :
    mappingSpace A ⋙ forgetBasepoint ≅ simplicialMappingSpace.obj (op A) :=
  NatIso.ofComponents (fun E ↦ eqToIso (simplicialMappingSpace_obj_obj (op A) E).symm) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- Parametrized adjunction `simplicialTensor.flip ⊣₂ simplicialMappingSpace` between smashing `A`
with `(-)₊` and taking the underlying mapping space `Map(A, -)^un`. -/
noncomputable def simplicialTensorMappingSpaceAdjunction₂ :
    simplicialTensor.flip ⊣₂ simplicialMappingSpace :=
  ParametrizedAdjunction.mk'
    (fun A ↦ ((addBasepointForgetAdjunction.comp (levelSmashMappingSpaceAdjunction A)).ofNatIsoLeft
      (simplicialTensorFlipIso A)).ofNatIsoRight (simplicialMappingSpaceObjIso A))
    (fun {A B} i K E g ↦ by
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_ofNatIsoRight_apply,
        Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.homEquiv_ofNatIsoLeft_apply]
      let g' : (levelSmash B).obj (addBasepoint.obj K) ⟶ E :=
        (simplicialTensorFlipIso B).hom.app K ≫ g
      have harg : (simplicialTensorFlipIso A).hom.app K ≫
            (simplicialTensor.flip.map i).app K ≫ g =
          (levelSmashRight (addBasepoint.obj K)).map i ≫ g' :=
        (Category.id_comp _).trans (congrArg _ (Category.id_comp _).symm)
      have hpost : (simplicialMappingSpaceObjIso B).hom.app E ≫
            (simplicialMappingSpace.map i.op).app E =
          (mappingSpacePre i E).right ≫ (simplicialMappingSpaceObjIso A).hom.app E :=
        (Category.id_comp _).trans (Category.comp_id _).symm
      have hA := congrArg (fun e ↦ e ((levelSmashRight (addBasepoint.obj K)).map i ≫ g'))
        (congrFun (congrFun (addBasepointForgetAdjunction.comp_homEquiv
          (levelSmashMappingSpaceAdjunction A)) K) E)
      have hB := congrArg (fun e ↦ e g')
        (congrFun (congrFun (addBasepointForgetAdjunction.comp_homEquiv
          (levelSmashMappingSpaceAdjunction B)) K) E)
      rw [harg, Category.assoc, hpost, ← Category.assoc _ (mappingSpacePre i E).right]
      refine congrArg (· ≫ (simplicialMappingSpaceObjIso A).hom.app E) ?_
      rw [hA, hB]
      simp only [Equiv.trans_apply]
      exact (congrArg (addBasepointForgetAdjunction.homEquiv K ((mappingSpace A).obj E))
          (levelSmashMappingSpaceAdjunction_homEquiv_map_comp i g')).trans
        (addBasepointForgetAdjunction.homEquiv_naturality_right _ (mappingSpacePre i E)))

/-- Lifting the pushout-product `j □ i` against `p` is equivalent to lifting `i` against the
cotensor pullback-hom corner `c_{j, p}`. -/
theorem hasLiftingProperty_simplicialTensor_iff_cotensor {K L : SSet.{0}} {j : K ⟶ L}
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (sq_ji : simplicialTensor.PushoutObjObj j i)
    (sq_jp : simplicialCotensor.PullbackObjObj j p) :
    HasLiftingProperty sq_ji.ι p ↔ HasLiftingProperty i sq_jp.π :=
  simplicialTensorCotensorAdjunction₂.hasLiftingProperty_iff sq_ji sq_jp

/-- Lifting the pushout-product `j □ i` against `p` is equivalent to lifting `j` against the
mapping-space pullback-hom corner `π_{i, p}`. -/
theorem hasLiftingProperty_simplicialTensor_iff_mappingSpace {K L : SSet.{0}} {j : K ⟶ L}
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (sq_ji : simplicialTensor.PushoutObjObj j i)
    (sq_ip : simplicialMappingSpace.PullbackObjObj i p) :
    HasLiftingProperty sq_ji.ι p ↔ HasLiftingProperty j sq_ip.π :=
  simplicialTensorMappingSpaceAdjunction₂.hasLiftingProperty_iff sq_ji.flip sq_ip

/-- Lifting `j` against the mapping-space pullback-hom corner `π_{i, p}` is equivalent to lifting
`i` against the cotensor pullback-hom corner `c_{j, p}`. -/
theorem hasLiftingProperty_mappingSpace_iff_cotensor {K L : SSet.{0}} {j : K ⟶ L}
    {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (sq_ip : simplicialMappingSpace.PullbackObjObj i p)
    (sq_jp : simplicialCotensor.PullbackObjObj j p) :
    HasLiftingProperty j sq_ip.π ↔ HasLiftingProperty i sq_jp.π := by
  let sq_ji := Functor.PushoutObjObj.ofHasPushout simplicialTensor j i
  exact (hasLiftingProperty_simplicialTensor_iff_mappingSpace sq_ji sq_ip).symm.trans
    (hasLiftingProperty_simplicialTensor_iff_cotensor sq_ji sq_jp)

/-! ### Levelwise identification of the cotensor pullback-hom corner and its three regimes -/

/-- Levelwise identification `(E^{K₊})_n^un ≅ Fun(K, E_n^un)` combining `cotensorLevelIso` with
`PointedSSet.ihomAddBasepointRightIso`. -/
noncomputable def cotensorLevelRightIso (K : SSet.{0}) (E : SymmetricSpectrum) (n : ℕ) :
    ((evaluation n).obj ((simplicialCotensor.obj (op K)).obj E)).right ≅
      (CategoryTheory.ihom K).obj ((evaluation n).obj E).right :=
  forgetBasepoint.mapIso (cotensorLevelIso (addBasepoint.obj K) E n) ≪≫
    ihomAddBasepointRightIso K ((evaluation n).obj E)

/-- Definition expansion for `cotensorLevelRightIso`. -/
lemma cotensorLevelRightIso_def (K : SSet.{0}) (E : SymmetricSpectrum) (n : ℕ) :
    cotensorLevelRightIso K E n =
      forgetBasepoint.mapIso (cotensorLevelIso (addBasepoint.obj K) E n) ≪≫
        ihomAddBasepointRightIso K ((evaluation n).obj E) := by rfl

/-- Naturality of `(E^{K₊})_n^un ≅ Fun(K, E_n^un)` in the target spectrum `E`. -/
@[simp↓, reassoc (attr := simp↓)] lemma cotensorLevelRightIso_hom_naturality_right
    (K : SSet.{0}) {E F : SymmetricSpectrum} (p : E ⟶ F) (n : ℕ) :
    ((evaluation n).map ((simplicialCotensor.obj (op K)).map p)).right ≫
        (cotensorLevelRightIso K F n).hom =
      (cotensorLevelRightIso K E n).hom ≫
        (CategoryTheory.ihom K).map ((evaluation n).map p).right := by
  exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (ihomAddBasepointRightIso K ((evaluation n).obj F)).hom)
        (congrArg Under.Hom.right
          (cotensorLevelIso_hom_naturality (addBasepoint.obj K) p n)))).trans
    ((Category.assoc _ _ _).trans
      (congrArg ((cotensorLevelIso (addBasepoint.obj K) E n).hom.right ≫ ·)
        (ihomAddBasepointRightIso_hom_naturality_right K ((evaluation n).map p))))

/-- Contravariant naturality of `(E^{K₊})_n^un ≅ Fun(K, E_n^un)` along `j : K ⟶ L`. -/
@[reassoc] lemma cotensorLevelRightIso_hom_naturality_left {K L : SSet.{0}} (j : K ⟶ L)
    (E : SymmetricSpectrum) (n : ℕ) :
    ((evaluation n).map ((simplicialCotensor.map j.op).app E)).right ≫
        (cotensorLevelRightIso K E n).hom =
      (cotensorLevelRightIso L E n).hom ≫
        (MonoidalClosed.pre j).app ((evaluation n).obj E).right := by
  exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (ihomAddBasepointRightIso K ((evaluation n).obj E)).hom)
        (congrArg Under.Hom.right
          (cotensorLevelIso_hom_naturality_left (addBasepoint.map j) E n)))).trans
    ((Category.assoc _ _ _).trans
      (congrArg ((cotensorLevelIso (addBasepoint.obj L) E n).hom.right ≫ ·)
        (ihomAddBasepointRightIso_hom_naturality_left j ((evaluation n).obj E))))

/-- In each spectrum level `n`, the underlying simplicial map of the cotensor pullback-hom corner
`c_{j, p}` is isomorphic in `Arrow SSet` to the unpointed pullback-hom corner of `j` and `p_n`. -/
noncomputable def cotensorPullbackLevelArrowIso {K L : SSet.{0}} {j : K ⟶ L}
    {E F : SymmetricSpectrum} {p : E ⟶ F} (sq : simplicialCotensor.PullbackObjObj j p) (n : ℕ)
    (q : MonoidalClosed.internalHom.PullbackObjObj j ((evaluation n).map p).right) :
    Arrow.mk ((evaluation n).map sq.π).right ≅ Arrow.mk q.π := by
  dsimp only [MonoidalClosed.internalHom] at q
  have : PreservesLimits (evaluation n ⋙ forgetBasepoint) :=
    (freeAddBasepointAdjunction n).rightAdjoint_preservesLimits
  have hP := sq.isPullback.map (evaluation n ⋙ forgetBasepoint)
  have hfst_w : ((evaluation n).map sq.fst).right ≫
        ((evaluation n).map ((simplicialCotensor.obj (op K)).map p)).right =
      ((evaluation n).map sq.snd).right ≫
        ((evaluation n).map ((simplicialCotensor.map j.op).app F)).right := hP.w
  have hrHom_w : (((evaluation n).map sq.fst).right ≫ (cotensorLevelRightIso K E n).hom) ≫
        (CategoryTheory.ihom K).map ((evaluation n).map p).right =
      (((evaluation n).map sq.snd).right ≫ (cotensorLevelRightIso L F n).hom) ≫
        (MonoidalClosed.pre j).app ((evaluation n).obj F).right := by
    rw [Category.assoc, Category.assoc, ← cotensorLevelRightIso_hom_naturality_right,
      ← cotensorLevelRightIso_hom_naturality_left, reassoc_of% hfst_w]
  have hrInv_w : (q.fst ≫ (cotensorLevelRightIso K E n).inv) ≫
        ((evaluation n).map ((simplicialCotensor.obj (op K)).map p)).right =
      (q.snd ≫ (cotensorLevelRightIso L F n).inv) ≫
        ((evaluation n).map ((simplicialCotensor.map j.op).app F)).right := by
    rw [← cancel_mono (cotensorLevelRightIso K F n).hom, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, cotensorLevelRightIso_hom_naturality_right,
      cotensorLevelRightIso_hom_naturality_left, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    exact q.isPullback.w
  let rHom := q.isPullback.lift
    (((evaluation n).map sq.fst).right ≫ (cotensorLevelRightIso K E n).hom)
    (((evaluation n).map sq.snd).right ≫ (cotensorLevelRightIso L F n).hom) hrHom_w
  let rInv := hP.lift
    (q.fst ≫ (cotensorLevelRightIso K E n).inv)
    (q.snd ≫ (cotensorLevelRightIso L F n).inv) hrInv_w
  have hIf : rInv ≫ ((evaluation n).map sq.fst).right =
      q.fst ≫ (cotensorLevelRightIso K E n).inv := hP.lift_fst _ _ hrInv_w
  have hIs : rInv ≫ ((evaluation n).map sq.snd).right =
      q.snd ≫ (cotensorLevelRightIso L F n).inv := hP.lift_snd _ _ hrInv_w
  have hHf : rHom ≫ q.fst =
      ((evaluation n).map sq.fst).right ≫ (cotensorLevelRightIso K E n).hom :=
    q.isPullback.lift_fst _ _ hrHom_w
  have hHs : rHom ≫ q.snd =
      ((evaluation n).map sq.snd).right ≫ (cotensorLevelRightIso L F n).hom :=
    q.isPullback.lift_snd _ _ hrHom_w
  let rIso : ((evaluation n).obj sq.pt).right ≅ q.pt :=
    { hom := rHom, inv := rInv
      hom_inv_id := hP.hom_ext
        (by simp only [Functor.comp_map, Under.forget_map, Category.assoc, hIf, reassoc_of% hHf,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp])
        (by simp only [Functor.comp_map, Under.forget_map, Category.assoc, hIs, reassoc_of% hHs,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp])
      inv_hom_id := q.hom_ext
        (by rw [Category.assoc, hHf, reassoc_of% hIf, Iso.inv_hom_id, Category.comp_id,
          Category.id_comp])
        (by rw [Category.assoc, hHs, reassoc_of% hIs, Iso.inv_hom_id, Category.comp_id,
          Category.id_comp]) }
  refine Arrow.isoMk (cotensorLevelRightIso L E n) rIso (q.hom_ext ?_ ?_)
  · change (cotensorLevelRightIso L E n).hom ≫ q.π ≫ q.fst =
      ((evaluation n).map sq.π).right ≫ rHom ≫ q.fst
    rw [q.π_fst, hHf, ← Category.assoc, ← Under.comp_right, ← CategoryTheory.Functor.map_comp,
      sq.π_fst]
    exact (cotensorLevelRightIso_hom_naturality_left j E n).symm
  · change (cotensorLevelRightIso L E n).hom ≫ q.π ≫ q.snd =
      ((evaluation n).map sq.π).right ≫ rHom ≫ q.snd
    rw [q.π_snd, hHs, ← Category.assoc, ← Under.comp_right, ← CategoryTheory.Functor.map_comp,
      sq.π_snd]
    exact (cotensorLevelRightIso_hom_naturality_right L p n).symm

/-- Regime A: if `j` is anodyne and `p` is a level fibration, the cotensor pullback-hom corner
`c_{j, p}` is a level trivial fibration. -/
theorem levelTrivialFibrations_cotensorPullback_π_of_anodyne {K L : SSet.{0}} {j : K ⟶ L}
    (hj : SSet.anodyneExtensions j) {E F : SymmetricSpectrum} {p : E ⟶ F}
    (hp : levelFibrations p) (sq : simplicialCotensor.PullbackObjObj j p) :
    levelTrivialFibrations sq.π := by
  rw [levelTrivialFibrations_iff]
  intro n
  have : Fibration ((evaluation n).map p).right := (levelFibrations_iff p).1 hp n
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom j
    ((evaluation n).map p).right
  exact ((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff
    (cotensorPullbackLevelArrowIso sq n q)).2 (SSet.rlp_monomorphisms_pullbackObjObjπ hj q)

/-- Regime B: if `j` is a monomorphism and `p` is a level fibration, the cotensor pullback-hom
corner `c_{j, p}` is a level fibration. -/
theorem levelFibrations_cotensorPullback_π {K L : SSet.{0}} {j : K ⟶ L} [Mono j]
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelFibrations p)
    (sq : simplicialCotensor.PullbackObjObj j p) : levelFibrations sq.π := by
  rw [levelFibrations_iff]
  intro n
  have : Fibration ((evaluation n).map p).right := (levelFibrations_iff p).1 hp n
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom j
    ((evaluation n).map p).right
  have hq : fibrations SSet.{0} q.π := (SSet.fibration_pullbackObjObjπ q).mem
  exact (HomotopicalAlgebra.fibration_iff _).2
    (((fibrations SSet.{0}).arrow_mk_iso_iff (cotensorPullbackLevelArrowIso sq n q)).2 hq)

/-- Regime C: if `j` is a monomorphism and `p` is a level trivial fibration, the cotensor
pullback-hom corner `c_{j, p}` is a level trivial fibration. -/
theorem levelTrivialFibrations_cotensorPullback_π_of_trivial {K L : SSet.{0}} {j : K ⟶ L} [Mono j]
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelTrivialFibrations p)
    (sq : simplicialCotensor.PullbackObjObj j p) : levelTrivialFibrations sq.π := by
  rw [levelTrivialFibrations_iff]
  intro n
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom j
    ((evaluation n).map p).right
  exact ((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff
    (cotensorPullbackLevelArrowIso sq n q)).2
    (SSet.rlp_monomorphisms_pullbackObjObjπ_of_rlp ((levelTrivialFibrations_iff p).1 hp n) q)

/-! ### General pullback-hom and pushout-product theorems (SM7) -/

/-- If `i` is a projective cofibration and `p` is a level fibration, the mapping-space
pullback-hom corner `π_{i, p}` is a Kan fibration. -/
theorem fibration_mappingSpacePullback_π {A B E F : SymmetricSpectrum} {i : A ⟶ B} {p : E ⟶ F}
    (hi : projectiveCofibrations i) (hp : levelFibrations p)
    (sq : simplicialMappingSpace.PullbackObjObj i p) : Fibration sq.π := by
  rw [← MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations] at hi
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L j hj
  have hja : SSet.anodyneExtensions j := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ hj
  let sq_jp := Functor.PullbackObjObj.ofHasPullback simplicialCotensor j p
  rw [hasLiftingProperty_mappingSpace_iff_cotensor sq sq_jp]
  exact hi _ (levelTrivialFibrations_cotensorPullback_π_of_anodyne hja hp sq_jp)

/-- If `i` lifts against all level fibrations and `p` is a level fibration, the mapping-space
pullback-hom corner `π_{i, p}` has the right lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_mappingSpacePullback_π_of_llp {A B E F : SymmetricSpectrum}
    {i : A ⟶ B} {p : E ⟶ F} (hi : levelFibrations.llp i) (hp : levelFibrations p)
    (sq : simplicialMappingSpace.PullbackObjObj i p) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp sq.π := by
  intro K L j (_ : Mono j)
  let sq_jp := Functor.PullbackObjObj.ofHasPullback simplicialCotensor j p
  rw [hasLiftingProperty_mappingSpace_iff_cotensor sq sq_jp]
  exact hi _ (levelFibrations_cotensorPullback_π hp sq_jp)

/-- If `i` is a projective cofibration and `p` is a level trivial fibration, the mapping-space
pullback-hom corner `π_{i, p}` has the right lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_mappingSpacePullback_π_of_trivial {A B E F : SymmetricSpectrum}
    {i : A ⟶ B} {p : E ⟶ F} (hi : projectiveCofibrations i) (hp : levelTrivialFibrations p)
    (sq : simplicialMappingSpace.PullbackObjObj i p) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp sq.π := by
  rw [← MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations] at hi
  intro K L j (_ : Mono j)
  let sq_jp := Functor.PullbackObjObj.ofHasPullback simplicialCotensor j p
  rw [hasLiftingProperty_mappingSpace_iff_cotensor sq sq_jp]
  exact hi _ (levelTrivialFibrations_cotensorPullback_π_of_trivial hp sq_jp)

/-- The simplicial pushout-product of a monomorphism in `SSet` and a projective cofibration is a
projective cofibration. -/
theorem projectiveCofibrations_simplicialTensor_pushoutObjObj_ι {K L : SSet.{0}} {j : K ⟶ L}
    [Mono j] {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : projectiveCofibrations i)
    (sq : simplicialTensor.PushoutObjObj j i) : projectiveCofibrations sq.ι := by
  rw [← MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations] at hi ⊢
  intro E F p hp
  let sq_jp := Functor.PullbackObjObj.ofHasPullback simplicialCotensor j p
  rw [hasLiftingProperty_simplicialTensor_iff_cotensor sq sq_jp]
  exact hi _ (levelTrivialFibrations_cotensorPullback_π_of_trivial hp sq_jp)

/-- The simplicial pushout-product of an anodyne extension in `SSet` and a projective cofibration
has the left lifting property against all level fibrations. -/
theorem llp_levelFibrations_simplicialTensor_pushoutObjObj_ι_of_anodyne {K L : SSet.{0}}
    {j : K ⟶ L} (hj : SSet.anodyneExtensions j) {A B : SymmetricSpectrum} {i : A ⟶ B}
    (hi : projectiveCofibrations i) (sq : simplicialTensor.PushoutObjObj j i) :
    levelFibrations.llp sq.ι := by
  rw [← MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations] at hi
  intro E F p hp
  let sq_jp := Functor.PullbackObjObj.ofHasPullback simplicialCotensor j p
  rw [hasLiftingProperty_simplicialTensor_iff_cotensor sq sq_jp]
  exact hi _ (levelTrivialFibrations_cotensorPullback_π_of_anodyne hj hp sq_jp)

/-- The simplicial pushout-product of a monomorphism in `SSet` and a morphism in
`levelFibrations.llp` has the left lifting property against all level fibrations. -/
theorem llp_levelFibrations_simplicialTensor_pushoutObjObj_ι_of_llp {K L : SSet.{0}}
    {j : K ⟶ L} [Mono j] {A B : SymmetricSpectrum} {i : A ⟶ B} (hi : levelFibrations.llp i)
    (sq : simplicialTensor.PushoutObjObj j i) : levelFibrations.llp sq.ι := by
  intro E F p hp
  let sq_jp := Functor.PullbackObjObj.ofHasPullback simplicialCotensor j p
  rw [hasLiftingProperty_simplicialTensor_iff_cotensor sq sq_jp]
  exact hi _ (levelFibrations_cotensorPullback_π hp sq_jp)

/-! ### Four specializations of the simplicial mapping-space fibration theorem -/

/-- `simplicialMappingSpace.obj (op A)` preserves all limits because it is a right adjoint. -/
private lemma preservesLimits_simplicialMappingSpace_obj (A : SymmetricSpectrum) :
    PreservesLimits (simplicialMappingSpace.obj (op A)) :=
  (simplicialTensorMappingSpaceAdjunction₂.adj A).rightAdjoint_preservesLimits

/-- `simplicialTensor.obj K` preserves all colimits because it is a left adjoint. -/
private lemma preservesColimits_simplicialTensor_obj (K : SSet.{0}) :
    PreservesColimits (simplicialTensor.obj K) :=
  (levelSmashCotensorAdjunction (addBasepoint.obj K)).leftAdjoint_preservesColimits

/-- `Map(B, E)^un` is terminal in `SSet` whenever `B` is initial in `SymmetricSpectrum`. -/
private noncomputable def isTerminal_mappingSpace_right_of_isInitial {B : SymmetricSpectrum}
    (hB : IsInitial B) (E : SymmetricSpectrum) : IsTerminal ((mappingSpace B).obj E).right :=
  IsTerminal.ofUniqueHom
    (fun K ↦
      have := preservesColimits_simplicialTensor_obj K
      (simplicialTensorMappingSpaceAdjunction₂.adj B).homEquiv K E
        ((IsInitial.isInitialObj (simplicialTensor.obj K) _ hB).to E))
    (fun K _ ↦
      have := preservesColimits_simplicialTensor_obj K
      ((simplicialTensorMappingSpaceAdjunction₂.adj B).homEquiv K E).symm.injective
        ((IsInitial.isInitialObj (simplicialTensor.obj K) _ hB).hom_ext _ _))

/-- `simplicialMappingSpace.flip.obj E` preserves empty limits (sends `op ⊥` to a terminal
simplicial set). -/
private lemma preservesLimitsOfShape_pempty_simplicialMappingSpace_flip (E : SymmetricSpectrum) :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (simplicialMappingSpace.flip.obj E) := by
  have hT : IsTerminal ((simplicialMappingSpace.flip.obj E).obj (⊤_ SymmetricSpectrumᵒᵖ)) :=
    isTerminal_mappingSpace_right_of_isInitial
      (terminalIsTerminal (C := SymmetricSpectrumᵒᵖ)).unop E
  have := preservesTerminal_of_iso (simplicialMappingSpace.flip.obj E)
    (hT.uniqueUpToIso terminalIsTerminal)
  exact preservesLimitsOfShape_pempty_of_preservesTerminal _

/-- Part (1), terminal-fibration form: if `i` is a projective cofibration and `terminal.from E` is
a level fibration, then `(mappingSpacePre i E).right` is a Kan fibration. -/
theorem fibration_mappingSpacePre_right_of_levelFibrations_terminal {A B E : SymmetricSpectrum}
    {i : A ⟶ B} (hi : projectiveCofibrations i) (hE : levelFibrations (terminal.from E)) :
    Fibration (mappingSpacePre i E).right := by
  have := preservesLimits_simplicialMappingSpace_obj A
  have := preservesLimits_simplicialMappingSpace_obj B
  exact fibration_mappingSpacePullback_π hi hE
    (Functor.PullbackObjObj.ofIsTerminal simplicialMappingSpace i (terminal.from E)
      terminalIsTerminal)

/-- Part (1): if `E` is level fibrant (`[E.IsLevelFibrant]`) and `i` is a projective cofibration,
then `(mappingSpacePre i E).right : Map(B, E)^un ⟶ Map(A, E)^un` is a Kan fibration. -/
theorem fibration_mappingSpacePre_right {A B E : SymmetricSpectrum} {i : A ⟶ B}
    (hi : projectiveCofibrations i) [E.IsLevelFibrant] :
    Fibration (mappingSpacePre i E).right :=
  fibration_mappingSpacePre_right_of_levelFibrations_terminal hi
    ((isLevelFibrant_iff_levelFibrations_terminal_from E).1 inferInstance)

/-- Part (1), terminal-fibration form: if `i` lifts against all level fibrations and
`terminal.from E` is a level fibration, then `(mappingSpacePre i E).right` lifts against monos. -/
theorem rlp_monomorphisms_mappingSpacePre_right_of_levelFibrations_terminal
    {A B E : SymmetricSpectrum} {i : A ⟶ B} (hi : levelFibrations.llp i)
    (hE : levelFibrations (terminal.from E)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (mappingSpacePre i E).right := by
  have := preservesLimits_simplicialMappingSpace_obj A
  have := preservesLimits_simplicialMappingSpace_obj B
  exact rlp_monomorphisms_mappingSpacePullback_π_of_llp hi hE
    (Functor.PullbackObjObj.ofIsTerminal simplicialMappingSpace i (terminal.from E)
      terminalIsTerminal)

/-- Part (1): if `E` is level fibrant (`[E.IsLevelFibrant]`) and `i` lifts against all level
fibrations, then `(mappingSpacePre i E).right` has the right lifting property against all
monomorphisms. -/
theorem rlp_monomorphisms_mappingSpacePre_right {A B E : SymmetricSpectrum} {i : A ⟶ B}
    (hi : levelFibrations.llp i) [E.IsLevelFibrant] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (mappingSpacePre i E).right :=
  rlp_monomorphisms_mappingSpacePre_right_of_levelFibrations_terminal hi
    ((isLevelFibrant_iff_levelFibrations_terminal_from E).1 inferInstance)

/-- Part (1): if `E` is level fibrant (`[E.IsLevelFibrant]`) and `i` lifts against all level
fibrations, then `(mappingSpacePre i E).right` is a weak homotopy equivalence of simplicial sets. -/
theorem isWeakHomotopyEquivalence_mappingSpacePre_right {A B E : SymmetricSpectrum} {i : A ⟶ B}
    (hi : levelFibrations.llp i) [E.IsLevelFibrant] :
    SSet.IsWeakHomotopyEquivalence (mappingSpacePre i E).right :=
  SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_mappingSpacePre_right hi)

/-- Part (1): if `E` is level fibrant (`[E.IsLevelFibrant]`) and `i` lifts against all level
fibrations, then `(mappingSpacePre i E).right` is a Kan–Quillen weak equivalence. -/
theorem weakEquivalence_mappingSpacePre_right {A B E : SymmetricSpectrum} {i : A ⟶ B}
    (hi : levelFibrations.llp i) [E.IsLevelFibrant] :
    WeakEquivalence (mappingSpacePre i E).right :=
  SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_mappingSpacePre_right hi)

/-- Part (2): if `A` is projectively cofibrant and `p` is a level fibration, then
`((mappingSpace A).map p).right : Map(A, E)^un ⟶ Map(A, F)^un` is a Kan fibration. -/
theorem fibration_mappingSpace_map_right (A : SymmetricSpectrum) [hA : IsProjectivelyCofibrant A]
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelFibrations p) :
    Fibration ((mappingSpace A).map p).right := by
  have := preservesLimitsOfShape_pempty_simplicialMappingSpace_flip E
  have := preservesLimitsOfShape_pempty_simplicialMappingSpace_flip F
  exact fibration_mappingSpacePullback_π hA.projectiveCofibrations_initial_to hp
    (Functor.PullbackObjObj.ofIsInitial simplicialMappingSpace (initial.to A) p initialIsInitial)

/-- Part (2): if `A` is projectively cofibrant and `p` is a level trivial fibration, then
`((mappingSpace A).map p).right` has the right lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_mappingSpace_map_right (A : SymmetricSpectrum)
    [hA : IsProjectivelyCofibrant A] {E F : SymmetricSpectrum} {p : E ⟶ F}
    (hp : levelTrivialFibrations p) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp ((mappingSpace A).map p).right := by
  have := preservesLimitsOfShape_pempty_simplicialMappingSpace_flip E
  have := preservesLimitsOfShape_pempty_simplicialMappingSpace_flip F
  exact rlp_monomorphisms_mappingSpacePullback_π_of_trivial hA.projectiveCofibrations_initial_to hp
    (Functor.PullbackObjObj.ofIsInitial simplicialMappingSpace (initial.to A) p initialIsInitial)

/-- Part (2): if `A` is projectively cofibrant and `p` is a level trivial fibration, then
`((mappingSpace A).map p).right` is a weak homotopy equivalence of simplicial sets. -/
theorem isWeakHomotopyEquivalence_mappingSpace_map_right (A : SymmetricSpectrum)
    [IsProjectivelyCofibrant A] {E F : SymmetricSpectrum} {p : E ⟶ F}
    (hp : levelTrivialFibrations p) :
    SSet.IsWeakHomotopyEquivalence ((mappingSpace A).map p).right :=
  SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_mappingSpace_map_right A hp)

/-- Part (2): if `A` is projectively cofibrant and `p` is a level trivial fibration, then
`((mappingSpace A).map p).right` is a Kan–Quillen weak equivalence. -/
theorem weakEquivalence_mappingSpace_map_right (A : SymmetricSpectrum)
    [IsProjectivelyCofibrant A] {E F : SymmetricSpectrum} {p : E ⟶ F}
    (hp : levelTrivialFibrations p) :
    WeakEquivalence ((mappingSpace A).map p).right :=
  SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_mappingSpace_map_right A hp)

/-- Part (3), terminal-fibration form: if `A` is projectively cofibrant and `terminal.from E` is a
level fibration, then `((mappingSpace A).obj E).right` is a Kan complex. -/
theorem kanComplex_mappingSpace_right_of_levelFibrations_terminal (A E : SymmetricSpectrum)
    [IsProjectivelyCofibrant A] (hE : levelFibrations (terminal.from E)) :
    SSet.KanComplex ((mappingSpace A).obj E).right := by
  have := preservesLimits_simplicialMappingSpace_obj A
  have hT := terminalIsTerminal.isTerminalObj (simplicialMappingSpace.obj (op A))
    (⊤_ SymmetricSpectrum)
  exact (isFibrant_iff_of_isTerminal ((mappingSpace A).map (terminal.from E)).right hT).2
    (fibration_mappingSpace_map_right A hE)

/-- Part (3): if `A` is projectively cofibrant (`[A.IsProjectivelyCofibrant]`) and `E` is level
fibrant (`[E.IsLevelFibrant]`), then `((mappingSpace A).obj E).right` is a Kan complex. -/
instance kanComplex_mappingSpace_right (A E : SymmetricSpectrum) [A.IsProjectivelyCofibrant]
    [E.IsLevelFibrant] :
    SSet.KanComplex ((mappingSpace A).obj E).right :=
  kanComplex_mappingSpace_right_of_levelFibrations_terminal A E
    ((isLevelFibrant_iff_levelFibrations_terminal_from E).1 inferInstance)

/-- Part (4): if `A` is projectively cofibrant and `j : K ⟶ L` is a monomorphism in `SSet`,
then `(levelSmash A).map (addBasepoint.map j) : A ∧ K₊ ⟶ A ∧ L₊` is a projective cofibration. -/
theorem projectiveCofibrations_levelSmash_addBasepoint_map (A : SymmetricSpectrum)
    [hA : IsProjectivelyCofibrant A] {K L : SSet.{0}} (j : K ⟶ L) [Mono j] :
    projectiveCofibrations ((levelSmash A).map (addBasepoint.map j)) := by
  have := preservesColimits_simplicialTensor_obj K
  have := preservesColimits_simplicialTensor_obj L
  exact projectiveCofibrations_simplicialTensor_pushoutObjObj_ι hA.projectiveCofibrations_initial_to
    (Functor.PushoutObjObj.ofIsInitialRight simplicialTensor j (initial.to A) initialIsInitial)

/-- If `A` is projectively cofibrant and `j : K ⟶ L` is anodyne in `SSet`, then
`(levelSmash A).map (addBasepoint.map j) : A ∧ K₊ ⟶ A ∧ L₊` lifts against all level fibrations. -/
theorem llp_levelFibrations_levelSmash_addBasepoint_map (A : SymmetricSpectrum)
    [hA : IsProjectivelyCofibrant A] {K L : SSet.{0}} {j : K ⟶ L}
    (hj : SSet.anodyneExtensions j) :
    levelFibrations.llp ((levelSmash A).map (addBasepoint.map j)) := by
  have := preservesColimits_simplicialTensor_obj K
  have := preservesColimits_simplicialTensor_obj L
  exact llp_levelFibrations_simplicialTensor_pushoutObjObj_ι_of_anodyne hj
    hA.projectiveCofibrations_initial_to
    (Functor.PushoutObjObj.ofIsInitialRight simplicialTensor j (initial.to A) initialIsInitial)

end SymmetricSpectrum

end TauCeti

