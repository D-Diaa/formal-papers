module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange

import PaperLib.AlgebraicGeometry.Geometrically.Reduced
import PaperLib.AlgebraicGeometry.Scheme.Group.FrobeniusKernel
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Descent.Affine
import TauCeti.AlgebraicGeometry.Frobenius.Twist
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
import TauCeti.CategoryTheory.EffectiveEpi.Descent
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Base-Field Descent of Up-to-Isogeny Retractions for Poincaré Reducibility

This module proves that up-to-isogeny retractions of abelian-variety homomorphisms descend from the
algebraic closure `AlgebraicClosure K` to any ground field `K` in arbitrary characteristic: if
`f : B ⟶ A` is a homomorphism of abelian varieties over `K` and there exist `m > 0` and
`r_bar : A.baseChange (AlgebraicClosure K) ⟶ B.baseChange (AlgebraicClosure K)` such that
`Hom.baseChange f (AlgebraicClosure K) ≫ r_bar = mulBy (B.baseChange (AlgebraicClosure K)) m`,
then there exist `r : A ⟶ B` and `M > 0` over `K` such that `f ≫ r = mulBy B M`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_retraction_of_algebraicClosure`: base-field
  descent of up-to-isogeny retractions from `AlgebraicClosure K` to an arbitrary field `K`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom Polynomial

universe u

section Helpers

open MonObj MonoidalCategory

/-- Base change of abelian-variety homomorphisms along any field extension `K → L` is faithful. -/
private lemma hom_baseChange_injective {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
    {A B : AbelianVariety K} :
    Function.Injective (fun f : A ⟶ B ↦ Hom.baseChange f L) := by
  intro f₁ f₂ h
  apply Hom.toOverHom_injective
  let s : Spec (.of L) ⟶ Spec (.of K) := Spec.algebraMap K L
  have : ∀ Z (g : Z ⟶ Spec (.of K)), Epi (pullback.fst g s) := fun Z g ↦ by infer_instance
  apply (Over.pullback s).map_injective
  have h1 := congrArg Hom.toOverHom h
  simp only [Hom.toOverHom_baseChange] at h1
  rw [← cancel_epi (eqToHom (baseChange_toOver A L)),
      ← cancel_mono (eqToHom (baseChange_toOver B L).symm)]
  simpa [s, Spec.algebraMap, Category.assoc] using h1

private lemma eqToHom_baseChange_snd {K L : Type u} [Field K] [Field L] [Algebra K L]
    (C : AbelianVariety K) :
    eqToHom (baseChange_toScheme C L) ≫
        pullback.snd C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      (C.baseChange L).toOver.hom := by
  have h1 := Over.w (eqToHom (baseChange_toOver C L))
  have heq : (eqToHom (baseChange_toOver C L)).left = eqToHom (baseChange_toScheme C L) := by simp
  rwa [heq] at h1

private lemma eqToHom_symm_baseChange_hom {K L : Type u} [Field K] [Field L] [Algebra K L]
    (C : AbelianVariety K) :
    eqToHom (baseChange_toScheme C L).symm ≫ (C.baseChange L).toOver.hom =
      pullback.snd C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [← eqToHom_baseChange_snd C, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma baseChange_hom_eq {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X Y : AbelianVariety K} (w : X ⟶ Y) :
    (Hom.baseChange w L).hom =
      eqToHom (commGrpMk_baseChange_toOver X L) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.map w.hom ≫
        eqToHom (commGrpMk_baseChange_toOver Y L).symm := by
  apply CommGrp.hom_ext
  change Hom.toOverHom (Hom.baseChange w L) =
    (CommGrp.forget _).map (eqToHom (commGrpMk_baseChange_toOver X L) ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.map w.hom ≫
      eqToHom (commGrpMk_baseChange_toOver Y L).symm)
  rw [Hom.toOverHom_baseChange, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- Natural isomorphism `Over.pullback (Spec.map (algebraMap K E)) ⋙ Over.pullback s ≅
Over.pullback t` when `s ≫ Spec.map (algebraMap K E) = t`. -/
private noncomputable def overPullbackCompIso {K E : Type u} [Field K] [Field E] [Algebra K E]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E)) (t : S ⟶ Spec (.of K))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = t) :
    Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K E))) ⋙ Over.pullback s ≅
      Over.pullback t :=
  NatIso.ofComponents
    (fun X ↦ Over.isoMk (pullbackLeftPullbackSndIso X.hom _ _ ≪≫ pullback.congrHom rfl hs)
      (by simp))
    (fun _ ↦ Over.OverMorphism.ext (by apply pullback.hom_ext <;> simp))

private lemma overPullbackCompIso_hom_app_left {K E : Type u} [Field K] [Field E] [Algebra K E]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E)) (t : S ⟶ Spec (.of K))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = t)
    (X : Over (Spec (.of K))) :
    ((overPullbackCompIso s t hs).hom.app X).left =
      (pullbackLeftPullbackSndIso X.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))) s).hom ≫
        (pullback.congrHom rfl hs).hom :=
  rfl

/-- Isomorphism `(Over.pullback s).obj (C.baseChange E).toOver ≅ (Over.pullback t).obj C.toOver`
when `s ≫ Spec.map (algebraMap K E) = t`. -/
private noncomputable def overBaseChangeIso {K E : Type u} [Field K] [Field E] [Algebra K E]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E)) (t : S ⟶ Spec (.of K))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = t) (C : AbelianVariety K) :
    (Over.pullback s).obj (C.baseChange E).toOver ≅ (Over.pullback t).obj C.toOver :=
  (Over.pullback s).mapIso (eqToIso (baseChange_toOver C E)) ≪≫
    (overPullbackCompIso s t hs).app C.toOver

private lemma overBaseChangeIso_hom_left_fst {K E : Type u} [Field K] [Field E] [Algebra K E]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E)) (t : S ⟶ Spec (.of K))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = t) (C : AbelianVariety K) :
    (overBaseChangeIso s t hs C).hom.left ≫ pullback.fst C.toOver.hom t =
      pullback.fst (C.baseChange E).toOver.hom s ≫ eqToHom (baseChange_toScheme C E) ≫
        pullback.fst C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))) := by
  have hdef : (overBaseChangeIso s t hs C).hom.left =
      ((Over.pullback s).map (eqToHom (baseChange_toOver C E))).left ≫
        ((overPullbackCompIso s t hs).hom.app C.toOver).left :=
    rfl
  have hpb : ((Over.pullback s).map (eqToHom (baseChange_toOver C E))).left ≫
      pullback.fst (pullback.snd C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K E)))) s =
      pullback.fst (C.baseChange E).toOver.hom s ≫ (eqToHom (baseChange_toOver C E)).left :=
    pullback.lift_fst _ _ _
  have heq : (eqToHom (baseChange_toOver C E)).left = eqToHom (baseChange_toScheme C E) := by simp
  rw [hdef, Category.assoc, overPullbackCompIso_hom_app_left, Category.assoc, pullback.congrHom_hom,
    pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst,
    reassoc_of% hpb, heq]

private lemma overBaseChangeIso_naturality {K E : Type u} [Field K] [Field E] [Algebra K E]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E)) (t : S ⟶ Spec (.of K))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = t)
    {C D : AbelianVariety K} (g : C ⟶ D) :
    (Over.pullback s).map (Hom.toOverHom (Hom.baseChange g E)) ≫
        (overBaseChangeIso s t hs D).hom =
      (overBaseChangeIso s t hs C).hom ≫ (Over.pullback t).map (Hom.toOverHom g) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hpbD : ((Over.pullback s).map (Hom.toOverHom (Hom.baseChange g E))).left ≫
        pullback.fst (D.baseChange E).toOver.hom s =
        pullback.fst (C.baseChange E).toOver.hom s ≫ (Hom.toOverHom (Hom.baseChange g E)).left :=
      pullback.lift_fst _ _ _
    have hpbT : ((Over.pullback t).map (Hom.toOverHom g)).left ≫ pullback.fst D.toOver.hom t =
        pullback.fst C.toOver.hom t ≫ (Hom.toOverHom g).left :=
      pullback.lift_fst _ _ _
    have hpbK : ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K E)))).map
        (Hom.toOverHom g)).left ≫
        pullback.fst D.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))) =
        pullback.fst C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))) ≫
        (Hom.toOverHom g).left :=
      pullback.lift_fst _ _ _
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
      overBaseChangeIso_hom_left_fst, reassoc_of% hpbD, hpbT,
      ← Category.assoc _ (pullback.fst C.toOver.hom t), overBaseChangeIso_hom_left_fst,
      Hom.toOverHom_baseChange]
    have heqC : (eqToHom (baseChange_toOver C E)).left =
        eqToHom (baseChange_toScheme C E) := by simp
    have heqD : (eqToHom (baseChange_toOver D E).symm).left =
        eqToHom (baseChange_toScheme D E).symm := by simp
    simp only [Over.comp_left, heqC, heqD, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, hpbK]
  · exact (Over.w _).trans (Over.w _).symm

/-- Pullback of `CommGrp.mk (C.baseChange E).toOver` along `s : S ⟶ Spec E` is canonically
isomorphic to `(Over.pullback t).mapCommGrp.obj (CommGrp.mk C.toOver)` whenever
`s ≫ Spec.map (algebraMap K E) = t`. -/
private noncomputable def mapCommGrpBaseChangeIso {K E : Type u} [Field K] [Field E] [Algebra K E]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E)) (t : S ⟶ Spec (.of K))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = t) (C : AbelianVariety K) :
    (Over.pullback s).mapCommGrp.obj (CommGrp.mk (C.baseChange E).toOver) ≅
      (Over.pullback t).mapCommGrp.obj (CommGrp.mk C.toOver) :=
  (Over.pullback s).mapCommGrp.mapIso (eqToIso (commGrpMk_baseChange_toOver C E)) ≪≫
    Functor.mapCommGrpCompIso.symm.app (CommGrp.mk C.toOver) ≪≫
    (Functor.mapCommGrpNatIso (overPullbackCompIso s t hs)).app (CommGrp.mk C.toOver)

private lemma forget_mapCommGrpBaseChangeIso_hom {K E : Type u} [Field K] [Field E] [Algebra K E]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E)) (t : S ⟶ Spec (.of K))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = t) (C : AbelianVariety K) :
    (CommGrp.forget (Over S)).map (mapCommGrpBaseChangeIso s t hs C).hom =
      (overBaseChangeIso s t hs C).hom := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K E)))
  let G := Over.pullback s
  have h1 : (CommGrp.forget (Over S)).map
      (G.mapCommGrp.map (eqToHom (commGrpMk_baseChange_toOver C E))) =
      G.map (eqToHom (baseChange_toOver C E)) := by
    change G.map ((CommGrp.forget (Over (Spec (.of E)))).map
      (eqToHom (commGrpMk_baseChange_toOver C E))) = _
    rw [eqToHom_map]; rfl
  have h2 : (G.map (eqToHom (baseChange_toOver C E)) :
      G.obj (C.baseChange E).toOver ⟶ G.obj (F.obj C.toOver)) ≫
      (𝟙 (G.obj (F.obj C.toOver)) ≫
        ((overPullbackCompIso s t hs).hom.app C.toOver :
          G.obj (F.obj C.toOver) ⟶ (Over.pullback t).obj C.toOver)) =
      (overBaseChangeIso s t hs C).hom :=
    congrArg (G.map (eqToHom (baseChange_toOver C E)) ≫ ·)
      (Category.id_comp ((overPullbackCompIso s t hs).hom.app C.toOver))
  exact (Functor.map_comp (CommGrp.forget (Over S)) _ _).trans
    ((congrArg₂ CategoryStruct.comp h1
      (Functor.map_comp (CommGrp.forget (Over S)) _ _)).trans h2)

private lemma mapCommGrpBaseChangeIso_naturality {K E : Type u} [Field K] [Field E] [Algebra K E]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E)) (t : S ⟶ Spec (.of K))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = t)
    {C D : AbelianVariety K} (g : C ⟶ D) :
    (Over.pullback s).mapCommGrp.map (Hom.baseChange g E).hom ≫
        (mapCommGrpBaseChangeIso s t hs D).hom =
      (mapCommGrpBaseChangeIso s t hs C).hom ≫ (Over.pullback t).mapCommGrp.map g.hom := by
  apply CommGrp.hom_ext
  change (CommGrp.forget (Over S)).map
      ((Over.pullback s).mapCommGrp.map (Hom.baseChange g E).hom ≫
        (mapCommGrpBaseChangeIso s t hs D).hom) =
    (CommGrp.forget (Over S)).map
      ((mapCommGrpBaseChangeIso s t hs C).hom ≫ (Over.pullback t).mapCommGrp.map g.hom)
  rw [Functor.map_comp, Functor.map_comp, forget_mapCommGrpBaseChangeIso_hom,
    forget_mapCommGrpBaseChangeIso_hom]
  exact overBaseChangeIso_naturality s t hs g

/-- Comparison of iterated base changes `(A.baseChange E).baseChange F ≅ A.baseChange F` in a
scalar tower `K → E → F` of fields. -/
private noncomputable def baseChangeTowerIso {K E F : Type u} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F] (A : AbelianVariety K) :
    (A.baseChange E).baseChange F ≅ A.baseChange F := by
  have hs : Spec.map (CommRingCat.ofHom (algebraMap E F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K E)) =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K E F]
  let eCG : CommGrp.mk ((A.baseChange E).baseChange F).toOver ≅
      CommGrp.mk (A.baseChange F).toOver :=
    eqToIso (commGrpMk_baseChange_toOver (A.baseChange E) F) ≪≫
      mapCommGrpBaseChangeIso _ _ hs A ≪≫
      (eqToIso (commGrpMk_baseChange_toOver A F)).symm
  exact
    { hom := InducedCategory.homMk eCG.hom
      inv := InducedCategory.homMk eCG.inv
      hom_inv_id := InducedCategory.hom_ext eCG.hom_inv_id
      inv_hom_id := InducedCategory.hom_ext eCG.inv_hom_id }

private lemma baseChangeTowerIso_toOverHom {K E F : Type u} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F] (A : AbelianVariety K) :
    Hom.toOverHom (baseChangeTowerIso (K := K) (E := E) (F := F) A).hom =
      eqToHom (baseChange_toOver (A.baseChange E) F) ≫
        (overBaseChangeIso (Spec.map (CommRingCat.ofHom (algebraMap E F)))
          (Spec.map (CommRingCat.ofHom (algebraMap K F))) (by
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
              ← IsScalarTower.algebraMap_eq K E F]) A).hom ≫
        eqToHom (baseChange_toOver A F).symm := by
  change (CommGrp.forget (Over (Spec (.of F)))).map
      (eqToHom (commGrpMk_baseChange_toOver (A.baseChange E) F) ≫
        (mapCommGrpBaseChangeIso _ _ _ A).hom ≫
        eqToHom (commGrpMk_baseChange_toOver A F).symm) = _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    forget_mapCommGrpBaseChangeIso_hom]
  rfl

private lemma baseChange_comp_baseChangeTowerIso {K E F : Type u} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    {A B : AbelianVariety K} (f : A ⟶ B) :
    Hom.baseChange (Hom.baseChange f E) F ≫
        (baseChangeTowerIso (K := K) (E := E) (F := F) B).hom =
      (baseChangeTowerIso (K := K) (E := E) (F := F) A).hom ≫ Hom.baseChange f F := by
  have hs : Spec.map (CommRingCat.ofHom (algebraMap E F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K E)) =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K E F]
  apply InducedCategory.hom_ext
  change (Hom.baseChange (Hom.baseChange f E) F).hom ≫
      (eqToHom (commGrpMk_baseChange_toOver (B.baseChange E) F) ≫
        (mapCommGrpBaseChangeIso _ _ hs B).hom ≫
        eqToHom (commGrpMk_baseChange_toOver B F).symm) =
    (eqToHom (commGrpMk_baseChange_toOver (A.baseChange E) F) ≫
        (mapCommGrpBaseChangeIso _ _ hs A).hom ≫
        eqToHom (commGrpMk_baseChange_toOver A F).symm) ≫
      (Hom.baseChange f F).hom
  rw [baseChange_hom_eq (K := E) (L := F) (Hom.baseChange f E),
    baseChange_hom_eq (K := K) (L := F) f]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc _ (mapCommGrpBaseChangeIso _ _ hs B).hom,
    mapCommGrpBaseChangeIso_naturality _ _ hs f, Category.assoc]

/-! ### Step 1: Spreading out from `AlgebraicClosure K` to a finite subextension -/

private abbrev FiniteSubext (K : Type u) [Field K] : Type u :=
  {E : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K E}

private noncomputable instance instPreorderFiniteSubext (K : Type u) [Field K] :
    Preorder (FiniteSubext K) :=
  Preorder.lift Subtype.val

private noncomputable instance instIsFilteredFiniteSubext (K : Type u) [Field K] :
    IsFiltered (FiniteSubext K) where
  cocone_objs E₁ E₂ := by
    have := E₁.2; have := E₂.2
    exact ⟨⟨E₁.1 ⊔ E₂.1, IntermediateField.finiteDimensional_sup E₁.1 E₂.1⟩,
      homOfLE (le_sup_left : E₁.1 ≤ E₁.1 ⊔ E₂.1),
      homOfLE (le_sup_right : E₂.1 ≤ E₁.1 ⊔ E₂.1), True.intro⟩
  cocone_maps {E₁ E₂} _ _ := ⟨E₂, 𝟙 E₂, Subsingleton.elim _ _⟩
  nonempty := ⟨⟨⊥, inferInstance⟩⟩

private noncomputable def finiteSubextRingOpDiagram (K : Type u) [Field K] :
    (FiniteSubext K)ᵒᵖ ⥤ CommRingCat.{u}ᵒᵖ where
  obj E := Opposite.op (CommRingCat.of E.unop.1)
  map {E₁ E₂} h := Quiver.Hom.op
    (CommRingCat.ofHom (IntermediateField.inclusion (leOfHom h.unop)).toRingHom)
  map_id _ := Quiver.Hom.unop_inj (by ext; rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (by ext; rfl)

private noncomputable def finiteSubextRingCocone (K : Type u) [Field K] :
    Cocone (finiteSubextRingOpDiagram K).leftOp :=
  Cocone.mk (CommRingCat.of (AlgebraicClosure K))
    { app := fun E ↦ CommRingCat.ofHom E.unop.unop.1.val.toRingHom
      naturality := fun _ _ _ ↦ by ext; rfl }

private noncomputable def isColimitFiniteSubextRingCocone (K : Type u) [Field K] :
    IsColimit (finiteSubextRingCocone K) := by
  refine isColimitOfReflects (forget CommRingCat.{u}) ?_
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro (x : AlgebraicClosure K)
    let S : Set (AlgebraicClosure K) := {x}
    have : Finite S := (Set.finite_singleton x).to_subtype
    let E : FiniteSubext K :=
      ⟨IntermediateField.adjoin K S,
        IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z⟩
    exact ⟨Opposite.op (Opposite.op E),
      (⟨x, IntermediateField.subset_adjoin K S rfl⟩ : E.1), rfl⟩
  · intro E (x : E.unop.unop.1) (y : E.unop.unop.1) hxy
    exact ⟨E, 𝟙 E, Subtype.ext hxy⟩

private lemma exists_retraction_finiteSubext {K : Type u} [Field K]
    {A B : AbelianVariety K} (f : B ⟶ A) {m : ℕ}
    (r_bar : A.baseChange (AlgebraicClosure K) ⟶ B.baseChange (AlgebraicClosure K))
    (hr_bar : Hom.baseChange f (AlgebraicClosure K) ≫ r_bar =
      mulBy (B.baseChange (AlgebraicClosure K)) m) :
    ∃ E : FiniteSubext K, ∃ r_E : A.baseChange E.1 ⟶ B.baseChange E.1,
      Hom.baseChange f E.1 ≫ r_E = mulBy (B.baseChange E.1) m := by
  let Ω := AlgebraicClosure K
  let D_ringOp := finiteSubextRingOpDiagram K
  let D_spec : (FiniteSubext K)ᵒᵖ ⥤ Scheme.{u} := D_ringOp ⋙ Scheme.Spec
  let c_ring : Cone D_ringOp := coneOfCoconeLeftOp (finiteSubextRingCocone K)
  let hc_ring : IsLimit c_ring :=
    isLimitConeOfCoconeLeftOp D_ringOp (isColimitFiniteSubextRingCocone K)
  let c_spec : Cone D_spec := Scheme.Spec.mapCone c_ring
  let hc_spec : IsLimit c_spec := isLimitOfPreserves Scheme.Spec hc_ring
  let D_overK : (FiniteSubext K)ᵒᵖ ⥤ Over (Spec (.of K)) :=
    { obj E := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K E.unop.1)))
      map {E₁ E₂} g := Over.homMk
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (leOfHom g.unop)).toRingHom)) (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have hc : (IntermediateField.inclusion (leOfHom g.unop)).toRingHom.comp
              (algebraMap K E₂.unop.1) = algebraMap K E₁.unop.1 :=
            RingHom.ext (IntermediateField.inclusion (leOfHom g.unop)).commutes
          rw [hc])
      map_id E := by ext; exact D_spec.map_id E
      map_comp g₁ g₂ := by ext; exact D_spec.map_comp g₁ g₂ }
  let c_overK : Cone D_overK :=
    { pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
      π :=
        { app E := Over.homMk (Spec.map (CommRingCat.ofHom E.unop.1.val.toRingHom)) (by
            change Spec.map _ ≫ Spec.map _ = Spec.map _
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
            have hc : E.unop.1.val.toRingHom.comp (algebraMap K E.unop.1) = algebraMap K Ω :=
              RingHom.ext E.unop.1.val.commutes
            rw [hc])
          naturality {E₁ E₂} g := by
            apply Over.OverMorphism.ext
            simpa [D_overK, D_spec, c_spec, c_ring, D_ringOp, finiteSubextRingOpDiagram,
              finiteSubextRingCocone] using c_spec.π.naturality g } }
  have : IsConnected (FiniteSubext K)ᵒᵖ := IsCofiltered.isConnected (FiniteSubext K)ᵒᵖ
  let hcone_iso : (Over.forget (Spec (.of K))).mapCone c_overK ≅ c_spec :=
    Cone.ext (Iso.refl _) fun E ↦ (Category.id_comp (c_spec.π.app E)).symm
  let hc_overK : IsLimit c_overK :=
    isLimitOfReflects (Over.forget (Spec (.of K))) (IsLimit.ofIsoLimit hc_spec hcone_iso.symm)
  let F_pb : Over (Spec (.of K)) ⥤ Scheme.{u} :=
    Over.pullback A.toOver.hom ⋙ Over.forget A.toScheme
  let D_A : (FiniteSubext K)ᵒᵖ ⥤ Scheme.{u} := D_overK ⋙ F_pb
  let c_A : Cone D_A := F_pb.mapCone c_overK
  let hc_A : IsLimit c_A := isLimitOfPreserves F_pb hc_overK
  have hAff : ∀ {i j : (FiniteSubext K)ᵒᵖ} (g : i ⟶ j), IsAffineHom (D_A.map g) := by
    intro i j g
    let φ_ring : CommRingCat.of j.unop.1 ⟶ CommRingCat.of i.unop.1 :=
      CommRingCat.ofHom (IntermediateField.inclusion (leOfHom g.unop)).toRingHom
    have : IsAffineHom (Spec.map φ_ring) := isAffineHom_of_isAffine (Spec.map φ_ring)
    have hpb : IsPullback (D_A.map g)
        (pullback.fst (D_overK.obj i).hom A.toOver.hom)
        (pullback.fst (D_overK.obj j).hom A.toOver.hom)
        (Spec.map φ_ring) := by
      refine IsPullback.of_right ?_ (by
          change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
          rw [pullback.lift_fst]; rfl)
        (IsPullback.of_hasPullback (D_overK.obj j).hom A.toOver.hom).flip
      have hsnd : D_A.map g ≫ pullback.snd (D_overK.obj j).hom A.toOver.hom =
          pullback.snd (D_overK.obj i).hom A.toOver.hom := by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
        exact pullback.lift_snd _ _ _
      have hcomm : Spec.map φ_ring ≫ (D_overK.obj j).hom = (D_overK.obj i).hom :=
        Over.w (D_overK.map g)
      refine IsPullback.of_iso (IsPullback.of_hasPullback (D_overK.obj i).hom A.toOver.hom).flip
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [hsnd]) (by simp) (by simp)
        (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, hcomm])
    exact MorphismProperty.of_isPullback hpb.flip inferInstance
  have hCpt : ∀ i : (FiniteSubext K)ᵒᵖ, CompactSpace (D_A.obj i) := by
    intro i; dsimp [D_A, F_pb, D_overK]
    exact QuasiCompact.compactSpace_of_compactSpace
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K i.unop.1))) A.toOver.hom)
  have hQS : ∀ i : (FiniteSubext K)ᵒᵖ, QuasiSeparatedSpace (D_A.obj i) := by
    intro i; dsimp [D_A, F_pb, D_overK]; infer_instance
  let sKΩ : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let symmΩ : c_A.pt ≅ (A.baseChange Ω).toScheme :=
    pullbackSymmetry sKΩ A.toOver.hom ≪≫ eqToIso (baseChange_toScheme A Ω).symm
  let a_map : c_A.pt ⟶ B.toScheme :=
    symmΩ.hom ≫ Hom.toSchemeHom r_bar ≫
      eqToHom (baseChange_toScheme B Ω) ≫ pullback.fst B.toOver.hom sKΩ
  let t_A : D_A ⟶ (Functor.const (FiniteSubext K)ᵒᵖ).obj (Spec (.of K)) :=
    { app E := pullback.fst (D_overK.obj E).hom A.toOver.hom ≫ (D_overK.obj E).hom
      naturality {E₁ E₂} g := by
        have h1 : D_A.map g ≫ pullback.fst (D_overK.obj E₂).hom A.toOver.hom =
            pullback.fst (D_overK.obj E₁).hom A.toOver.hom ≫ (D_overK.map g).left := by
          dsimp [D_A, F_pb, D_overK]; simp
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id, ← Category.assoc, h1, Category.assoc, Over.w (D_overK.map g)] }
  have ha_t : c_A.π ≫ t_A = (Functor.const _).map (a_map ≫ B.toOver.hom) := by
    ext E; dsimp [t_A, a_map, symmΩ]
    have hπ : c_A.π.app E ≫ pullback.fst (D_overK.obj E).hom A.toOver.hom =
        pullback.fst sKΩ A.toOver.hom ≫ (c_overK.π.app E).left := by
      dsimp [c_A, F_pb, c_overK, sKΩ]; simp
    rw [← Category.assoc, hπ, Category.assoc, Over.w (c_overK.π.app E)]
    dsimp [c_overK]
    simp only [Category.assoc, pullback.condition]
    rw [reassoc_of% (eqToHom_baseChange_snd B), Hom.toSchemeHom_comp_hom_assoc r_bar,
      ← eqToHom_baseChange_snd A]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (pullbackSymmetry_hom_comp_snd_assoc sKΩ A.toOver.hom sKΩ).symm
  obtain ⟨E_op, g_E, hg_fac, hg_over⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      D_A t_A B.toOver.hom c_A hc_A a_map ha_t
  let E : FiniteSubext K := E_op.unop
  let sKE : Spec (.of E.1) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K E.1))
  let sEΩ : Spec (.of Ω) ⟶ Spec (.of E.1) := Spec.map (CommRingCat.ofHom (algebraMap E.1 Ω))
  have hs_tower : sEΩ ≫ sKE = sKΩ := by
    dsimp only [sEΩ, sKE, sKΩ]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K E.1 Ω]
  let φ_pb : pullback A.toOver.hom sKE ⟶ pullback B.toOver.hom sKE :=
    pullback.lift ((pullbackSymmetry A.toOver.hom sKE).hom ≫ g_E)
      (pullback.snd A.toOver.hom sKE) (by
        rw [Category.assoc, hg_over]; dsimp [t_A, D_overK]
        exact pullbackSymmetry_hom_comp_fst_assoc A.toOver.hom sKE sKE)
  let φ_over_raw : (Over.pullback sKE).obj A.toOver ⟶ (Over.pullback sKE).obj B.toOver :=
    Over.homMk φ_pb (pullback.lift_snd _ _ _)
  let φ_over : (A.baseChange E.1).toOver ⟶ (B.baseChange E.1).toOver :=
    eqToHom (baseChange_toOver A E.1) ≫ φ_over_raw ≫ eqToHom (baseChange_toOver B E.1).symm
  let α := overPullbackCompIso sEΩ sKΩ hs_tower
  have hφ_bc :
      (Over.pullback sEΩ).map φ_over_raw ≫ α.hom.app B.toOver =
        α.hom.app A.toOver ≫ eqToHom (baseChange_toOver A Ω).symm ≫
          Hom.toOverHom r_bar ≫ eqToHom (baseChange_toOver B Ω) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have heqA : (eqToHom (baseChange_toOver A Ω).symm).left =
          eqToHom (baseChange_toScheme A Ω).symm := by simp
      have heqB : (eqToHom (baseChange_toOver B Ω)).left =
          eqToHom (baseChange_toScheme B Ω) := by simp
      have key : pullback.fst (pullback.snd A.toOver.hom sKE) sEΩ ≫
          (pullbackSymmetry A.toOver.hom sKE).hom =
          (pullbackLeftPullbackSndIso A.toOver.hom sKE sEΩ).hom ≫
            (pullback.congrHom rfl hs_tower).hom ≫
            (pullbackSymmetry sKΩ A.toOver.hom).inv ≫ c_A.π.app E_op := by
        apply pullback.hom_ext
        · have hcπ : c_A.π.app E_op ≫ pullback.fst sKE A.toOver.hom =
              pullback.fst sKΩ A.toOver.hom ≫ sEΩ :=
            pullback.lift_fst _ _ _
          simp only [Category.assoc]
          rw [hcπ, pullbackSymmetry_inv_comp_fst_assoc, pullback.congrHom_hom,
            pullback.lift_snd_assoc, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc,
            pullbackSymmetry_hom_comp_fst, pullback.condition]
        · have hcπ : c_A.π.app E_op ≫ pullback.snd sKE A.toOver.hom =
              pullback.snd sKΩ A.toOver.hom :=
            pullback.lift_snd _ _ _
          simp only [Category.assoc]
          rw [hcπ, pullbackSymmetry_inv_comp_snd, pullback.congrHom_hom,
            pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst,
            pullbackSymmetry_hom_comp_snd]
      have hLHS :
          ((Over.pullback sEΩ).map φ_over_raw ≫ α.hom.app B.toOver).left ≫
            pullback.fst B.toOver.hom sKΩ =
          pullback.fst (pullback.snd A.toOver.hom sKE) sEΩ ≫
            (pullbackSymmetry A.toOver.hom sKE).hom ≫ g_E := by
        simp only [Over.comp_left, α, overPullbackCompIso_hom_app_left,
          Over.pullback_map_left, Category.assoc, pullback.congrHom_hom]
        rw [pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst,
          ← Category.assoc]
        change (pullback.lift _ _ _ ≫
          pullback.fst ((Over.pullback sKE).obj B.toOver).hom sEΩ) ≫
            pullback.fst B.toOver.hom sKE = _
        rw [pullback.lift_fst, Category.assoc]
        change pullback.fst (pullback.snd A.toOver.hom sKE) sEΩ ≫
          (φ_pb ≫ pullback.fst B.toOver.hom sKE) = _
        rw [pullback.lift_fst]
      rw [hLHS, ← Category.assoc _ _ g_E, key]
      dsimp [a_map, symmΩ] at hg_fac
      simp only [Over.comp_left, heqA, heqB, α, overPullbackCompIso_hom_app_left,
        Category.assoc] at hg_fac ⊢
      rw [hg_fac]
      simp only [Iso.inv_hom_id_assoc]
      rfl
    · exact (Over.w _).trans (Over.w _).symm
  have h_zero : (η[(A.baseChange E.1).toOver] : _ ⟶ _) ≫ φ_over =
      η[(B.baseChange E.1).toOver] := by
    have : ∀ Z (q : Z ⟶ Spec (.of E.1)), Epi (pullback.fst q sEΩ) := fun Z q ↦ by
      change Epi (pullback.fst q (Spec.algebraMap E.1 Ω)); infer_instance
    apply (Over.pullback sEΩ).map_injective
    rw [← cancel_mono ((Over.pullback sEΩ).map (eqToHom (baseChange_toOver B E.1))),
        ← cancel_mono (α.hom.app B.toOver),
        ← cancel_epi (Functor.LaxMonoidal.ε (Over.pullback sEΩ))]
    have hη_hom : ∀ (C : AbelianVariety K),
        Functor.LaxMonoidal.ε (Over.pullback sEΩ) ≫
          ((Over.pullback sEΩ).map η[(C.baseChange E.1).toOver] ≫
            (Over.pullback sEΩ).map (eqToHom (baseChange_toOver C E.1))) ≫
          α.hom.app C.toOver =
        η[(C.baseChange Ω).toOver] ≫ eqToHom (baseChange_toOver C Ω) := by
      intro C
      rw [← Functor.map_comp, baseChange_one C E.1, baseChange_one C Ω]
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · have hε : ∀ {X Y : Scheme.{u}} (s : X ⟶ Y),
            (Functor.LaxMonoidal.ε (Over.pullback s)).left ≫
              pullback.fst (𝟙_ (Over Y)).hom s = s := by
          intro X Y s
          have hw := Over.w (Functor.LaxMonoidal.ε (Over.pullback s))
          have hcond := pullback.condition (f := (𝟙_ (Over Y)).hom) (g := s)
          change pullback.fst _ s ≫ 𝟙 Y = pullback.snd _ s ≫ s at hcond
          rw [Category.comp_id] at hcond
          rw [hcond, ← Category.assoc]
          change ((Functor.LaxMonoidal.ε (Over.pullback s)).left ≫
            ((Over.pullback s).obj (𝟙_ (Over Y))).hom) ≫ s = s
          rw [hw]; exact Category.id_comp s
        have hlift_eta : ∀ (L : Type u) [Field L] [Algebra K L],
            (Functor.LaxMonoidal.ε (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ≫
              (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map
                η[C.toOver]).left ≫
              pullback.fst C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
            Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ η[C.toOver].left := by
          intro L _ _
          have h1 : (Functor.LaxMonoidal.ε (Over.pullback (Spec.map (CommRingCat.ofHom
              (algebraMap K L)))) ≫ (Over.pullback (Spec.map (CommRingCat.ofHom
              (algebraMap K L)))).map η[C.toOver]).left =
              (Functor.LaxMonoidal.ε (Over.pullback (Spec.map (CommRingCat.ofHom
                (algebraMap K L))))).left ≫
              pullback.lift (pullback.fst _ _ ≫ η[C.toOver].left) (pullback.snd _ _)
                (by rw [Category.assoc, Over.w η[C.toOver], pullback.condition]) := rfl
          rw [h1, Category.assoc, pullback.lift_fst, reassoc_of% (hε _)]
        simp only [Over.comp_left, α, overPullbackCompIso_hom_app_left,
          Over.pullback_map_left, Category.assoc, pullback.congrHom_hom,
          pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
        rw [← Category.assoc (pullback.lift _ _ _)]
        change (Functor.LaxMonoidal.ε (Over.pullback sEΩ)).left ≫
          (pullback.lift _ _ _ ≫ pullback.fst ((Over.pullback sKE).obj C.toOver).hom sEΩ) ≫
            pullback.fst C.toOver.hom sKE =
          ((Functor.LaxMonoidal.ε (Over.pullback sKΩ) ≫
            (Over.pullback sKΩ).map η[C.toOver]).left) ≫ pullback.fst C.toOver.hom sKΩ
        rw [pullback.lift_fst, Category.assoc]
        have hE1 := hlift_eta E.1
        have hΩ1 := hlift_eta Ω
        rw [Over.comp_left, Category.assoc] at hE1
        dsimp only [sKE, sKΩ] at hs_tower ⊢
        rw [← Category.assoc (Functor.LaxMonoidal.ε (Over.pullback sEΩ)).left, hε sEΩ,
          Category.assoc]
        change sEΩ ≫ (Functor.LaxMonoidal.ε (Over.pullback (Spec.map (CommRingCat.ofHom
            (algebraMap K E.1))))).left ≫
          ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K E.1)))).map η[C.toOver]).left ≫
          pullback.fst C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K E.1))) = _
        rw [hE1, hΩ1, ← Category.assoc, hs_tower]
      · exact (Over.w _).trans (Over.w _).symm
    have hφ_simp :
        (Over.pullback sEΩ).map (η[(A.baseChange E.1).toOver] ≫ φ_over) ≫
          (Over.pullback sEΩ).map (eqToHom (baseChange_toOver B E.1)) =
        ((Over.pullback sEΩ).map η[(A.baseChange E.1).toOver] ≫
          (Over.pullback sEΩ).map (eqToHom (baseChange_toOver A E.1))) ≫
          (Over.pullback sEΩ).map φ_over_raw := by
      simp only [φ_over, ← Functor.map_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    rw [hφ_simp]
    have hηA := hη_hom A
    have hηB := hη_hom B
    simp only [Category.assoc] at hηA hηB ⊢
    rw [hφ_bc, reassoc_of% hηA, hηB]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Hom.one_hom_assoc r_bar]
  let r_E : A.baseChange E.1 ⟶ B.baseChange E.1 :=
    (Hom.equivPointed (A.baseChange E.1) (B.baseChange E.1)).symm ⟨φ_over, h_zero⟩
  refine ⟨E, r_E, ?_⟩
  apply hom_baseChange_injective Ω
  dsimp only
  rw [← cancel_mono (baseChangeTowerIso (K := K) (E := E.1) (F := Ω) B).hom]
  have hrE_bc : Hom.baseChange r_E Ω ≫ (baseChangeTowerIso (K := K) (E := E.1) (F := Ω) B).hom =
      (baseChangeTowerIso (K := K) (E := E.1) (F := Ω) A).hom ≫ r_bar := by
    apply Hom.toOverHom_injective
    rw [Hom.toOverHom_comp, Hom.toOverHom_comp, Hom.toOverHom_baseChange,
      baseChangeTowerIso_toOverHom A, baseChangeTowerIso_toOverHom B,
      Hom.toOverHom_equivPointed_symm_apply]
    simp only [φ_over, Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    have hnatB : (Over.pullback sEΩ).map (eqToHom (baseChange_toOver B E.1).symm) ≫
        (overBaseChangeIso sEΩ sKΩ hs_tower B).hom = α.hom.app B.toOver := by
      change (Over.pullback sEΩ).map (eqToHom (baseChange_toOver B E.1).symm) ≫
        ((Over.pullback sEΩ).map (eqToHom (baseChange_toOver B E.1)) ≫
          α.hom.app B.toOver) = α.hom.app B.toOver
      rw [← Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hnatA : (overBaseChangeIso sEΩ sKΩ hs_tower A).hom =
        (Over.pullback sEΩ).map (eqToHom (baseChange_toOver A E.1)) ≫ α.hom.app A.toOver := rfl
    change eqToHom (baseChange_toOver (A.baseChange E.1) Ω) ≫
      (Over.pullback sEΩ).map (eqToHom (baseChange_toOver A E.1)) ≫
      (Over.pullback sEΩ).map φ_over_raw ≫
      (Over.pullback sEΩ).map (eqToHom (baseChange_toOver B E.1).symm) ≫
      (overBaseChangeIso sEΩ sKΩ hs_tower B).hom ≫ eqToHom (baseChange_toOver B Ω).symm =
      eqToHom (baseChange_toOver (A.baseChange E.1) Ω) ≫
      (overBaseChangeIso sEΩ sKΩ hs_tower A).hom ≫ eqToHom (baseChange_toOver A Ω).symm ≫
      Hom.toOverHom r_bar
    rw [reassoc_of% hnatB, hnatA, Category.assoc,
      ← Category.assoc ((Over.pullback sEΩ).map φ_over_raw), hφ_bc]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [Hom.baseChange_comp, Category.assoc, hrE_bc,
    ← Category.assoc, baseChange_comp_baseChangeTowerIso,
    Category.assoc, hr_bar, baseChange_mulBy]
  simpa using (baseChange_comp_baseChangeTowerIso (K := K) (E := E.1) (F := Ω)
    (mulBy B m)).symm.trans (by rw [baseChange_mulBy, baseChange_mulBy])

/-! ### Step 2: Purely inseparable Frobenius descent -/

private lemma iterateRelativeFrobeniusCommGrpHom_naturality (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) {G H : CommGrp (Over S)} (g : G ⟶ H) :
    g ≫ S.iterateRelativeFrobeniusCommGrpHom p hS n H =
      S.iterateRelativeFrobeniusCommGrpHom p hS n G ≫
        (Over.pullback (S.iterateFrobenius p hS n)).mapCommGrp.map g := by
  apply CommGrp.hom_ext
  apply Over.OverMorphism.ext
  have hL : (g ≫ S.iterateRelativeFrobeniusCommGrpHom p hS n H).hom.hom.hom.left =
      g.hom.hom.hom.left ≫ H.X.hom.iterateRelativeFrobenius p hS n := by
    change g.hom.hom.hom.left ≫
      (S.iterateRelativeFrobeniusCommGrpHom p hS n H).hom.hom.hom.left = _
    rw [Scheme.iterateRelativeFrobeniusCommGrpHom_hom_hom_hom_left]; rfl
  have hR : (S.iterateRelativeFrobeniusCommGrpHom p hS n G ≫
      (Over.pullback (S.iterateFrobenius p hS n)).mapCommGrp.map g).hom.hom.hom.left =
      G.X.hom.iterateRelativeFrobenius p hS n ≫
        ((Over.pullback (S.iterateFrobenius p hS n)).map g.hom.hom.hom).left := by
    change (S.iterateRelativeFrobeniusCommGrpHom p hS n G).hom.hom.hom.left ≫ _ = _
    rw [Scheme.iterateRelativeFrobeniusCommGrpHom_hom_hom_hom_left]; rfl
  rw [hL, hR]
  apply pullback.hom_ext
  · simp [Scheme.iterateFrobenius_naturality _ (Scheme.natCast_eq_zero_of_hom H.X.hom hS)
      g.hom.hom.hom.left n]
  · simp [Over.w g.hom.hom.hom]

private lemma exists_retraction_of_purelyInseparable {K_sep L : Type u} [Field K_sep] [Field L]
    [Algebra K_sep L] [FiniteDimensional K_sep L] [IsPurelyInseparable K_sep L]
    {A B : AbelianVariety K_sep} (f : B ⟶ A) {m : ℕ} (hm : 0 < m)
    (r_L : A.baseChange L ⟶ B.baseChange L)
    (hr_L : Hom.baseChange f L ≫ r_L = mulBy (B.baseChange L) m) :
    ∃ (r_sep : A ⟶ B) (m₁ : ℕ), 0 < m₁ ∧ f ≫ r_sep = mulBy B m₁ := by
  let ⟨p, hp⟩ := ExpChar.exists K_sep
  have : ExpChar K_sep p := hp
  rcases hp with _ | ⟨hprime⟩
  · have : Algebra.IsSeparable K_sep L := inferInstance
    have hbij : Function.Bijective (algebraMap K_sep L) :=
      ⟨(algebraMap K_sep L).injective,
        IsPurelyInseparable.surjective_algebraMap_of_isSeparable K_sep L⟩
    let eKL : K_sep ≃+* L := RingEquiv.ofBijective (algebraMap K_sep L) hbij
    let sτ : Spec (.of K_sep) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom eKL.symm.toRingHom)
    have hsτ : sτ ≫ Spec.map (CommRingCat.ofHom (algebraMap K_sep L)) = 𝟙 (Spec (.of K_sep)) := by
      dsimp only [sτ]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hid : eKL.symm.toRingHom.comp (algebraMap K_sep L) = RingHom.id K_sep := by
        ext x; exact eKL.symm_apply_apply x
      rw [hid, CommRingCat.ofHom_id, Spec.map_id]
    let idIso : Over.pullback (𝟙 (Spec (.of K_sep))) ≅ 𝟭 (Over (Spec (.of K_sep))) :=
      NatIso.ofComponents
        (fun X ↦ Over.isoMk (asIso (pullback.fst X.hom (𝟙 _))) (by
          simpa using pullback.condition (f := X.hom) (g := 𝟙 _)))
        (fun _ ↦ Over.OverMorphism.ext (by simp))
    let tr (C : AbelianVariety K_sep) :
        (Over.pullback sτ).mapCommGrp.obj (CommGrp.mk (C.baseChange L).toOver) ≅
          CommGrp.mk C.toOver :=
      mapCommGrpBaseChangeIso sτ (𝟙 _) hsτ C ≪≫
        (Functor.mapCommGrpNatIso idIso).app (CommGrp.mk C.toOver) ≪≫
        Functor.mapCommGrpIdIso.app (CommGrp.mk C.toOver)
    have htr_nat : ∀ {C D : AbelianVariety K_sep} (g : C ⟶ D),
        (Over.pullback sτ).mapCommGrp.map (Hom.baseChange g L).hom ≫ (tr D).hom =
          (tr C).hom ≫ g.hom := by
      intro C D g
      dsimp only [tr, Iso.trans_hom]
      rw [← Category.assoc, mapCommGrpBaseChangeIso_naturality sτ (𝟙 _) hsτ g, Category.assoc]
      have hnat1 : (Over.pullback (𝟙 (Spec (.of K_sep)))).mapCommGrp.map g.hom ≫
          ((Functor.mapCommGrpNatIso idIso).app (CommGrp.mk D.toOver)).hom =
          ((Functor.mapCommGrpNatIso idIso).app (CommGrp.mk C.toOver)).hom ≫
          (𝟭 (Over (Spec (.of K_sep)))).mapCommGrp.map g.hom :=
        (Functor.mapCommGrpNatIso idIso).hom.naturality g.hom
      have hnat2 : (𝟭 (Over (Spec (.of K_sep)))).mapCommGrp.map g.hom ≫
          (Functor.mapCommGrpIdIso.app (CommGrp.mk D.toOver)).hom =
          (Functor.mapCommGrpIdIso.app (CommGrp.mk C.toOver)).hom ≫ g.hom :=
        Functor.mapCommGrpIdIso.hom.naturality g.hom
      rw [reassoc_of% hnat1, hnat2, Category.assoc, Category.assoc]
    let r_sep_cg : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver :=
      (tr A).inv ≫ (Over.pullback sτ).mapCommGrp.map r_L.hom ≫ (tr B).hom
    refine ⟨InducedCategory.homMk r_sep_cg, m, hm, ?_⟩
    apply InducedCategory.hom_ext
    change f.hom ≫ r_sep_cg = (mulBy B m).hom
    dsimp only [r_sep_cg]
    have hf_tr : f.hom ≫ (tr A).inv =
        (tr B).inv ≫ (Over.pullback sτ).mapCommGrp.map (Hom.baseChange f L).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, htr_nat f, Iso.inv_hom_id_assoc]
    have hcomp_hom : (Hom.baseChange f L).hom ≫ r_L.hom = (mulBy (B.baseChange L) m).hom := by
      rw [← hr_L]; rfl
    rw [← Category.assoc, hf_tr, Category.assoc, ← Category.assoc _ _ (tr B).hom,
      ← Functor.map_comp, hcomp_hom, ← baseChange_mulBy B L m, htr_nat (mulBy B m),
      Iso.inv_hom_id_assoc]
  · have : Fact p.Prime := ⟨hprime⟩
    let e := IsPurelyInseparable.exponent K_sep L
    let τ : L →+* K_sep := IsPurelyInseparable.iterateFrobenius K_sep L p (le_refl e)
    let S := Spec (CommRingCat.of K_sep)
    let hS : (p : Γ(S, ⊤)) = 0 := Scheme.natCast_spec_eq_zero (CommRingCat.of K_sep)
    let sτ : S ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom τ)
    have hsτ : sτ ≫ Spec.map (CommRingCat.ofHom (algebraMap K_sep L)) =
        S.iterateFrobenius p hS e := by
      dsimp only [sτ]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hτ : τ.comp (algebraMap K_sep L) = _root_.iterateFrobenius K_sep p e := by
        ext x; exact IsPurelyInseparable.iterateFrobenius_algebraMap L p (le_refl e) x
      rw [hτ]
      exact Scheme.Spec_map_iterateFrobenius (p := p) K_sep e
    let tr := mapCommGrpBaseChangeIso sτ (S.iterateFrobenius p hS e) hsτ
    let r_tw : (Over.pullback (S.iterateFrobenius p hS e)).mapCommGrp.obj (CommGrp.mk A.toOver) ⟶
        (Over.pullback (S.iterateFrobenius p hS e)).mapCommGrp.obj (CommGrp.mk B.toOver) :=
      (tr A).inv ≫ (Over.pullback sτ).mapCommGrp.map r_L.hom ≫ (tr B).hom
    let F_A := S.iterateRelativeFrobeniusCommGrpHom p hS e (CommGrp.mk A.toOver)
    let F_B := S.iterateRelativeFrobeniusCommGrpHom p hS e (CommGrp.mk B.toOver)
    let g := Module.finrank K_sep B.TangentSpace
    have hFB_eq : F_B.hom = S.iterateRelativeFrobeniusGrpHom p hS e (Grp.mk B.toOver) := by
      apply Grp.hom_ext
      apply Over.OverMorphism.ext
      rw [Scheme.iterateRelativeFrobeniusCommGrpHom_hom_hom_hom_left,
        Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left]
    have hdeg : TauCeti.GroupScheme.IsogenyOfDegree F_B.hom (p ^ (e * g)) := by
      rw [hFB_eq]
      have : SmoothOfRelativeDimension g (Grp.mk B.toOver).X.hom :=
        smoothOfRelativeDimension_finrank_tangentSpace B
      exact PaperLib.GroupScheme.isogenyOfDegree_iterateRelativeFrobeniusGrpHom
        S p hS e g (Grp.mk B.toOver)
    have : LocallyOfFinitePresentation F_B.hom.hom.hom.left := by
      have : Smooth (Grp.mk B.toOver).X.hom := AbelianVariety.smooth B
      have h1 : LocallyOfFinitePresentation
          (S.iterateRelativeFrobeniusGrpHom p hS e (Grp.mk B.toOver)).hom.hom.left :=
        PaperLib.GroupScheme.locallyOfFinitePresentation_iterateRelativeFrobeniusGrpHom
          S p hS e (Grp.mk B.toOver)
      rwa [← hFB_eq] at h1
    let V_B := TauCeti.GroupScheme.factorisationDual F_B hdeg
    let r_sep_cg : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver := F_A ≫ r_tw ≫ V_B
    have hmul_hom : ∀ (C : AbelianVariety K_sep) (n : ℕ),
        (mulBy C n).hom = (n : CategoryTheory.End (CommGrp.mk C.toOver)).asHom := by
      intro C n
      apply CommGrp.hom_ext
      rw [CommGrp.natCast_hom_hom_hom]
      change Hom.toOverHom (mulBy C n) = _
      have hind : ∀ k : ℕ, Hom.toOverHom (𝟙 C ^ k) = (𝟙 C.toOver) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, Hom.toOverHom_mul, ih, Hom.toOverHom_id]
      rw [mulBy_eq_zpow, zpow_natCast, hind]
    have hrtw : (Over.pullback (S.iterateFrobenius p hS e)).mapCommGrp.map f.hom ≫ r_tw =
        (m : CategoryTheory.End _).asHom := by
      dsimp only [r_tw]
      have hf_tr :
          (Over.pullback (S.iterateFrobenius p hS e)).mapCommGrp.map f.hom ≫ (tr A).inv =
          (tr B).inv ≫ (Over.pullback sτ).mapCommGrp.map (Hom.baseChange f L).hom := by
        rw [Iso.comp_inv_eq, Category.assoc, mapCommGrpBaseChangeIso_naturality _ _ hsτ f,
          Iso.inv_hom_id_assoc]
      have hcomp_hom : (Hom.baseChange f L).hom ≫ r_L.hom = (mulBy (B.baseChange L) m).hom := by
        rw [← hr_L]; rfl
      rw [← Category.assoc, hf_tr, Category.assoc, ← Category.assoc _ _ (tr B).hom,
        ← Functor.map_comp, hcomp_hom, ← baseChange_mulBy B L m,
        mapCommGrpBaseChangeIso_naturality _ _ hsτ (mulBy B m),
        Iso.inv_hom_id_assoc, hmul_hom B m, Functor.mapCommGrp_map_natCast]
    refine ⟨InducedCategory.homMk r_sep_cg, m * p ^ (e * g),
      Nat.mul_pos hm (pow_pos hprime.pos _), ?_⟩
    apply InducedCategory.hom_ext
    change f.hom ≫ F_A ≫ r_tw ≫ V_B = (mulBy B (m * p ^ (e * g) : ℕ)).hom
    rw [← Category.assoc, iterateRelativeFrobeniusCommGrpHom_naturality S p hS e f.hom,
      Category.assoc, ← Category.assoc _ r_tw V_B, hrtw]
    have hcomm_m : ∀ {G H : CommGrp (Over S)} (φ : G ⟶ H) (k : ℕ),
        φ ≫ (k : CategoryTheory.End H).asHom = (k : CategoryTheory.End G).asHom ≫ φ := by
      intro G H φ k
      have hkG : (k : CategoryTheory.End G) = k • (1 : CategoryTheory.End G) := by
        rw [nsmul_eq_mul, _root_.mul_one]
      have hkH : (k : CategoryTheory.End H) = k • (1 : CategoryTheory.End H) := by
        rw [nsmul_eq_mul, _root_.mul_one]
      rw [hkG, hkH, CategoryTheory.End.nsmul_asHom, CategoryTheory.End.nsmul_asHom,
        CategoryTheory.End.one_asHom, CategoryTheory.End.one_asHom,
        Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
    rw [← Category.assoc F_B, hcomm_m F_B m, Category.assoc,
      TauCeti.GroupScheme.comp_factorisationDual F_B hdeg, hmul_hom,
      mul_comm m (p ^ (e * g)), Nat.cast_mul, CategoryTheory.End.mul_asHom]

/-! ### Step 3: Finite Galois trace descent -/

/-- Two `K`-algebra homomorphisms from a normal extension `N / K` into any field `κ` differ by a
`K`-automorphism of `N`. -/
private lemma exists_aut_comp_eq_of_normal {K N κ : Type u} [Field K] [Field N] [Field κ]
    [Algebra K N] [Algebra K κ] [Normal K N] (i₁ i₂ : N →ₐ[K] κ) :
    ∃ σ : N ≃ₐ[K] N, i₁.comp σ.toAlgHom = i₂ := by
  let Ωκ := AlgebraicClosure κ
  let φKΩ : K →+* Ωκ := (algebraMap κ Ωκ).comp (algebraMap K κ)
  let _ : Algebra K Ωκ := φKΩ.toAlgebra
  let ι_κ : κ →ₐ[K] Ωκ :=
    { algebraMap κ Ωκ with commutes' := fun _ ↦ rfl }
  let j₁ : N →ₐ[K] Ωκ := ι_κ.comp i₁
  let j₂ : N →ₐ[K] Ωκ := ι_κ.comp i₂
  have hrange : ∀ x : N, j₂ x ∈ j₁.range := by
    intro x
    let P : K[X] := minpoly K x
    have hP_splits_N : (P.map (algebraMap K N)).Splits := Normal.splits ‹Normal K N› x
    obtain ⟨rootsN, hrootsN⟩ := Polynomial.splits_iff_exists_multiset.mp hP_splits_N
    have hj1 : j₁.toRingHom.comp (algebraMap K N) = algebraMap K Ωκ := RingHom.ext j₁.commutes
    have hj2 : j₂.toRingHom.comp (algebraMap K N) = algebraMap K Ωκ := RingHom.ext j₂.commutes
    have hmapΩ : P.map (algebraMap K Ωκ) = (P.map (algebraMap K N)).map j₁.toRingHom := by
      rw [Polynomial.map_map, hj1]
    have hlcoeff : (P.map (algebraMap K N)).leadingCoeff = 1 :=
      (minpoly.monic (Normal.isIntegral ‹Normal K N› x)).map (algebraMap K N)
    rw [hlcoeff, map_one, _root_.one_mul] at hrootsN
    have heval : Polynomial.eval (j₂ x) (P.map (algebraMap K Ωκ)) = 0 := by
      rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
        show Polynomial.aeval x P = 0 from minpoly.aeval K x, map_zero]
    rw [hmapΩ, hrootsN, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.mem_map] at heval
    obtain ⟨q, hq_mem, hq_zero⟩ := heval
    obtain ⟨p', hp'_mem, rfl⟩ := Multiset.mem_map.mp hq_mem
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp'_mem
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq_zero
    exact ⟨r, hq_zero.symm⟩
  have hrange_i : ∀ x : N, i₂ x ∈ i₁.range := fun x ↦ by
    obtain ⟨y, hy⟩ := hrange x
    exact ⟨y, (algebraMap κ Ωκ).injective hy⟩
  let e₁ : N ≃ₐ[K] i₁.range := AlgEquiv.ofInjective i₁ i₁.injective
  let i₂' : N →ₐ[K] i₁.range :=
    { toFun := fun x ↦ ⟨i₂ x, hrange_i x⟩
      map_one' := Subtype.ext i₂.map_one
      map_mul' := fun x y ↦ Subtype.ext (i₂.map_mul x y)
      map_zero' := Subtype.ext i₂.map_zero
      map_add' := fun x y ↦ Subtype.ext (i₂.map_add x y)
      commutes' := fun k ↦ Subtype.ext (i₂.commutes k) }
  let σ₀ : N →ₐ[K] N := e₁.symm.toAlgHom.comp i₂'
  let σ : N ≃ₐ[K] N := AlgEquiv.ofBijective σ₀ (AlgHom.normal_bijective K N N σ₀)
  refine ⟨σ, ?_⟩
  ext x
  exact congrArg Subtype.val (e₁.apply_symm_apply ⟨i₂ x, hrange_i x⟩)

private lemma spec_map_algEquiv_comp_algebraMap {K N : Type u} [Field K] [Field N] [Algebra K N]
    (σ : N ≃ₐ[K] N) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K N)) =
      Spec.map (CommRingCat.ofHom (algebraMap K N)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; ext x; exact σ.commutes x

/-- Action of `σ : N ≃ₐ[K] N` on `CommGrp.mk (C.baseChange N).toOver`. -/
private noncomputable def galoisTwistIso {K N : Type u} [Field K] [Field N] [Algebra K N]
    (C : AbelianVariety K) (σ : N ≃ₐ[K] N) :
    (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.obj
        (CommGrp.mk (C.baseChange N).toOver) ≅
      CommGrp.mk (C.baseChange N).toOver :=
  mapCommGrpBaseChangeIso (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap K N)))
    (spec_map_algEquiv_comp_algebraMap σ) C ≪≫
    (eqToIso (commGrpMk_baseChange_toOver C N)).symm

private noncomputable def galoisTwistOverIso {K N : Type u} [Field K] [Field N] [Algebra K N]
    (C : AbelianVariety K) (σ : N ≃ₐ[K] N) :
    (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).obj (C.baseChange N).toOver ≅
      (C.baseChange N).toOver :=
  overBaseChangeIso (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap K N)))
    (spec_map_algEquiv_comp_algebraMap σ) C ≪≫
    (eqToIso (baseChange_toOver C N)).symm

private lemma forget_galoisTwistIso_hom {K N : Type u} [Field K] [Field N] [Algebra K N]
    (C : AbelianVariety K) (σ : N ≃ₐ[K] N) :
    (galoisTwistIso C σ).hom.hom.hom.hom = (galoisTwistOverIso C σ).hom := by
  change (CommGrp.forget (Over (Spec (.of N)))).map
      ((mapCommGrpBaseChangeIso _ _ _ C).hom ≫
        eqToHom (commGrpMk_baseChange_toOver C N).symm) = _
  rw [Functor.map_comp, forget_mapCommGrpBaseChangeIso_hom, eqToHom_map]
  rfl

private lemma forget_galoisTwistIso_inv {K N : Type u} [Field K] [Field N] [Algebra K N]
    (C : AbelianVariety K) (σ : N ≃ₐ[K] N) :
    (galoisTwistIso C σ).inv.hom.hom.hom = (galoisTwistOverIso C σ).inv := by
  have hR : (galoisTwistOverIso C σ).inv ≫ (galoisTwistOverIso C σ).hom = 𝟙 _ :=
    (galoisTwistOverIso C σ).inv_hom_id
  have hL : (galoisTwistIso C σ).inv.hom.hom.hom ≫ (galoisTwistOverIso C σ).hom = 𝟙 _ := by
    have h1 := congrArg (fun φ : CommGrp.mk (C.baseChange N).toOver ⟶
        CommGrp.mk (C.baseChange N).toOver ↦ φ.hom.hom.hom) (galoisTwistIso C σ).inv_hom_id
    have h2 : ((galoisTwistIso C σ).inv ≫ (galoisTwistIso C σ).hom).hom.hom.hom =
        (galoisTwistIso C σ).inv.hom.hom.hom ≫ (galoisTwistOverIso C σ).hom :=
      congrArg ((galoisTwistIso C σ).inv.hom.hom.hom ≫ ·) (forget_galoisTwistIso_hom C σ)
    exact h2.symm.trans h1
  exact (cancel_mono (galoisTwistOverIso C σ).hom).mp (hL.trans hR.symm)

private lemma galoisTwistMap_fst {K N : Type u} [Field K] [Field N] [Algebra K N]
    (C : AbelianVariety K) (σ : N ≃ₐ[K] N) :
    (galoisTwistOverIso C σ).hom.left ≫
        eqToHom (baseChange_toScheme C N) ≫
        pullback.fst C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N))) =
      pullback.fst (C.baseChange N).toOver.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)) ≫
        eqToHom (baseChange_toScheme C N) ≫
        pullback.fst C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N))) := by
  dsimp only [galoisTwistOverIso, Iso.trans_hom, Over.comp_left]
  have heq : (eqToIso (baseChange_toOver C N)).symm.hom.left =
      eqToHom (baseChange_toScheme C N).symm := by simp
  rw [Category.assoc, heq, ← Category.assoc (eqToHom _),
    eqToHom_trans, eqToHom_refl, Category.id_comp, overBaseChangeIso_hom_left_fst]

private lemma galoisTwistMap_snd {K N : Type u} [Field K] [Field N] [Algebra K N]
    (C : AbelianVariety K) (σ : N ≃ₐ[K] N) :
    (galoisTwistOverIso C σ).hom.left ≫
        eqToHom (baseChange_toScheme C N) ≫
        pullback.snd C.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N))) =
      pullback.snd (C.baseChange N).toOver.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)) := by
  rw [eqToHom_baseChange_snd C]
  exact Over.w (galoisTwistOverIso C σ).hom

/-- Conjugation of an `N`-homomorphism `A.baseChange N ⟶ B.baseChange N` by `σ : N ≃ₐ[K] N`. -/
private noncomputable def galoisConj {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B : AbelianVariety K} (σ : N ≃ₐ[K] N)
    (u : A.baseChange N ⟶ B.baseChange N) :
    A.baseChange N ⟶ B.baseChange N :=
  InducedCategory.homMk <|
    (galoisTwistIso A σ).inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map u.hom ≫
      (galoisTwistIso B σ).hom

private lemma galoisConj_toOverHom {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B : AbelianVariety K} (σ : N ≃ₐ[K] N) (u : A.baseChange N ⟶ B.baseChange N) :
    Hom.toOverHom (galoisConj σ u) =
      (galoisTwistOverIso A σ).inv ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).map (Hom.toOverHom u) ≫
        (galoisTwistOverIso B σ).hom := by
  change (galoisTwistIso A σ).inv.hom.hom.hom ≫
      ((Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map
        u.hom).hom.hom.hom ≫
      (galoisTwistIso B σ).hom.hom.hom.hom = _
  rw [forget_galoisTwistIso_inv, forget_galoisTwistIso_hom]
  rfl

private lemma galoisConj_comp {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B C : AbelianVariety K} (σ : N ≃ₐ[K] N)
    (u : A.baseChange N ⟶ B.baseChange N) (v : B.baseChange N ⟶ C.baseChange N) :
    galoisConj σ (u ≫ v) = galoisConj σ u ≫ galoisConj σ v := by
  apply InducedCategory.hom_ext
  change (galoisTwistIso A σ).inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map (u.hom ≫ v.hom) ≫
      (galoisTwistIso C σ).hom =
    ((galoisTwistIso A σ).inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map u.hom ≫
      (galoisTwistIso B σ).hom) ≫
    ((galoisTwistIso B σ).inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map v.hom ≫
      (galoisTwistIso C σ).hom)
  rw [Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private lemma galoisConj_mul {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B : AbelianVariety K} (σ : N ≃ₐ[K] N)
    (u v : A.baseChange N ⟶ B.baseChange N) :
    galoisConj σ (u * v) = galoisConj σ u * galoisConj σ v := by
  apply InducedCategory.hom_ext
  have hcg : ∀ (w₁ w₂ : A.baseChange N ⟶ B.baseChange N),
      (w₁ * w₂).hom = w₁.hom + w₂.hom := by
    intro w₁ w₂; apply CommGrp.hom_ext
    rw [CommGrp.add_hom_hom_hom]; exact Hom.toOverHom_mul w₁ w₂
  have hmap_add : ∀ {G H : CommGrp (Over (Spec (.of N)))} (x y : G ⟶ H),
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map (x + y) =
        (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map x +
          (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map y := by
    intro G H x y; apply CommGrp.hom_ext
    rw [CommGrp.add_hom_hom_hom]
    exact Functor.map_mul (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom)))
      x.hom.hom.hom y.hom.hom.hom
  change (galoisTwistIso A σ).inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map (u * v).hom ≫
      (galoisTwistIso B σ).hom = (galoisConj σ u * galoisConj σ v).hom
  rw [hcg u v, hcg (galoisConj σ u) (galoisConj σ v), hmap_add, Preadditive.add_comp,
    Preadditive.comp_add]
  rfl

private lemma galoisConj_one {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B : AbelianVariety K} (σ : N ≃ₐ[K] N) :
    galoisConj σ (1 : A.baseChange N ⟶ B.baseChange N) = 1 := by
  apply InducedCategory.hom_ext
  have hcg1 : (1 : A.baseChange N ⟶ B.baseChange N).hom = 0 := by
    apply CommGrp.hom_ext; rw [CommGrp.zero_hom_hom_hom]; exact Hom.toOverHom_one
  have hmap_zero : ∀ {G H : CommGrp (Over (Spec (.of N)))},
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map
        (0 : G ⟶ H) = 0 := by
    intro G H; apply CommGrp.hom_ext; rw [CommGrp.zero_hom_hom_hom]
    exact Functor.map_one (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom)))
  change (galoisTwistIso A σ).inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapCommGrp.map
        (1 : A.baseChange N ⟶ B.baseChange N).hom ≫
      (galoisTwistIso B σ).hom = (1 : A.baseChange N ⟶ B.baseChange N).hom
  rw [hcg1, hmap_zero, Limits.zero_comp, Limits.comp_zero]

private noncomputable def galoisConjMonoidHom {K N : Type u} [Field K] [Field N] [Algebra K N]
    (A B : AbelianVariety K) (σ : N ≃ₐ[K] N) :
    (A.baseChange N ⟶ B.baseChange N) →* (A.baseChange N ⟶ B.baseChange N) where
  toFun := galoisConj σ
  map_one' := galoisConj_one σ
  map_mul' := galoisConj_mul σ

private lemma galoisTwist_comp_galoisConj_fst {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B : AbelianVariety K} (σ : N ≃ₐ[K] N) (u : A.baseChange N ⟶ B.baseChange N) :
    (galoisTwistOverIso A σ).hom.left ≫
        Hom.toSchemeHom (galoisConj σ u) ≫
        eqToHom (baseChange_toScheme B N) ≫
        pullback.fst B.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N))) =
      pullback.fst (A.baseChange N).toOver.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)) ≫
        Hom.toSchemeHom u ≫
        eqToHom (baseChange_toScheme B N) ≫
        pullback.fst B.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N))) := by
  have h1 : (galoisTwistOverIso A σ).hom ≫ Hom.toOverHom (galoisConj σ u) =
      (Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).map (Hom.toOverHom u) ≫
        (galoisTwistOverIso B σ).hom := by
    rw [galoisConj_toOverHom, Iso.hom_inv_id_assoc]
  have h1L := congrArg Over.Hom.left h1
  simp only [Over.comp_left] at h1L
  have hpb_fst :
      ((Over.pullback (Spec.map (CommRingCat.ofHom σ.toRingHom))).map (Hom.toOverHom u)).left ≫
        pullback.fst (B.baseChange N).toOver.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)) =
      pullback.fst (A.baseChange N).toOver.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)) ≫
        Hom.toSchemeHom u :=
    pullback.lift_fst _ _ _
  rw [← Category.assoc (galoisTwistOverIso A σ).hom.left, h1L, Category.assoc,
    galoisTwistMap_fst B σ, reassoc_of% hpb_fst]

private lemma hom_baseChange_ext_fst {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B : AbelianVariety K} (u v : A.baseChange N ⟶ B.baseChange N)
    (h : Hom.toSchemeHom u ≫ eqToHom (baseChange_toScheme B N) ≫
          pullback.fst B.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N))) =
        Hom.toSchemeHom v ≫ eqToHom (baseChange_toScheme B N) ≫
          pullback.fst B.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N)))) :
    u = v := by
  apply Hom.toOverHom_injective
  apply Over.OverMorphism.ext
  rw [← cancel_mono (eqToHom (baseChange_toScheme B N))]
  apply pullback.hom_ext
  · simpa only [Category.assoc] using h
  · rw [Category.assoc, Category.assoc, eqToHom_baseChange_snd B,
      Hom.toSchemeHom_comp_hom u, Hom.toSchemeHom_comp_hom v]

private lemma galoisConj_baseChange {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B : AbelianVariety K} (σ : N ≃ₐ[K] N) (g : A ⟶ B) :
    galoisConj σ (Hom.baseChange g N) = Hom.baseChange g N := by
  apply Hom.toOverHom_injective
  rw [galoisConj_toOverHom, Iso.inv_comp_eq]
  dsimp only [galoisTwistOverIso, Iso.trans_hom]
  rw [← Category.assoc, overBaseChangeIso_naturality _ _ (spec_map_algEquiv_comp_algebraMap σ) g,
    Category.assoc, Hom.toOverHom_baseChange]
  simp only [Iso.symm_hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Action compatibility `galoisConj (σ * τ) u = galoisConj σ (galoisConj τ u)`. -/
private lemma galoisConj_mul_apply {K N : Type u} [Field K] [Field N] [Algebra K N]
    {A B : AbelianVariety K} (σ τ : N ≃ₐ[K] N) (u : A.baseChange N ⟶ B.baseChange N) :
    galoisConj (σ * τ) u = galoisConj σ (galoisConj τ u) := by
  apply hom_baseChange_ext_fst
  have : IsIso (galoisTwistOverIso A (σ * τ)).hom.left :=
    ⟨(galoisTwistOverIso A (σ * τ)).inv.left,
      congrArg Over.Hom.left (galoisTwistOverIso A (σ * τ)).hom_inv_id,
      congrArg Over.Hom.left (galoisTwistOverIso A (σ * τ)).inv_hom_id⟩
  rw [← cancel_epi (galoisTwistOverIso A (σ * τ)).hom.left,
    galoisTwist_comp_galoisConj_fst (σ * τ) u]
  let sσ := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let sτ := Spec.map (CommRingCat.ofHom τ.toRingHom)
  let sστ := Spec.map (CommRingCat.ofHom (σ * τ).toRingHom)
  have hs_comp : sσ ≫ sτ = sστ := by
    dsimp only [sσ, sτ, sστ]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let α_στ : pullback (A.baseChange N).toOver.hom sστ ⟶
      pullback (A.baseChange N).toOver.hom sτ :=
    pullback.lift (pullback.fst (A.baseChange N).toOver.hom sστ)
      (pullback.snd (A.baseChange N).toOver.hom sστ ≫ sσ)
      (by rw [pullback.condition, Category.assoc, hs_comp])
  let ψ : pullback (A.baseChange N).toOver.hom sστ ⟶ pullback (A.baseChange N).toOver.hom sσ :=
    pullback.lift (α_στ ≫ (galoisTwistOverIso A τ).hom.left)
      (pullback.snd (A.baseChange N).toOver.hom sστ)
      (by
        have hw := Over.w (galoisTwistOverIso A τ).hom
        change (α_στ ≫ (galoisTwistOverIso A τ).hom.left) ≫ (A.baseChange N).toOver.hom = _
        rw [Category.assoc, hw]
        exact pullback.lift_snd _ _ _)
  have hψ_tw : ψ ≫ (galoisTwistOverIso A σ).hom.left = (galoisTwistOverIso A (σ * τ)).hom.left := by
    rw [← cancel_mono (eqToHom (baseChange_toScheme A N))]
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [galoisTwistMap_fst A σ, galoisTwistMap_fst A (σ * τ), ← Category.assoc ψ,
        pullback.lift_fst, Category.assoc, galoisTwistMap_fst A τ, ← Category.assoc α_στ,
        pullback.lift_fst]
    · simp only [Category.assoc]
      rw [galoisTwistMap_snd A σ, galoisTwistMap_snd A (σ * τ), pullback.lift_snd]
  rw [← hψ_tw, Category.assoc, galoisTwist_comp_galoisConj_fst σ (galoisConj τ u),
    ← Category.assoc ψ, pullback.lift_fst, Category.assoc,
    galoisTwist_comp_galoisConj_fst τ u, ← Category.assoc α_στ, pullback.lift_fst]

/-- Finite Galois trace descent of up-to-isogeny retractions from `N` to `K`. -/
private lemma exists_retraction_of_galois {K N : Type u} [Field K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N]
    {A B : AbelianVariety K} (f : B ⟶ A) {m₁ : ℕ} (hm₁ : 0 < m₁)
    (r_N : A.baseChange N ⟶ B.baseChange N)
    (hr_N : Hom.baseChange f N ≫ r_N = mulBy (B.baseChange N) m₁) :
    ∃ (r : A ⟶ B) (M : ℕ), 0 < M ∧ f ≫ r = mulBy B M := by
  classical
  have : Finite (N ≃ₐ[K] N) := Finite.of_fintype _
  let G := (N ≃ₐ[K] N)
  let R_N : A.baseChange N ⟶ B.baseChange N := ∏ σ : G, galoisConj σ r_N
  let d : ℕ := Fintype.card G
  have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨AlgEquiv.refl⟩
  let M : ℕ := d * m₁
  have hM_pos : 0 < M := Nat.mul_pos hd_pos hm₁
  have hR_inv : ∀ τ : G, galoisConj τ R_N = R_N := by
    intro τ
    change galoisConjMonoidHom A B τ (∏ σ : G, galoisConj σ r_N) = ∏ σ : G, galoisConj σ r_N
    rw [map_prod]
    simp only [galoisConjMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, ← galoisConj_mul_apply]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) (fun σ ↦ galoisConj (τ * σ) r_N)
      (fun σ ↦ galoisConj σ r_N) (fun _ ↦ rfl)
  have hR_ret : Hom.baseChange f N ≫ R_N = mulBy (B.baseChange N) M := by
    have hcomp_prod : ∀ (s : Finset G),
        Hom.baseChange f N ≫ (∏ σ ∈ s, galoisConj σ r_N) =
          ∏ σ ∈ s, (Hom.baseChange f N ≫ galoisConj σ r_N) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Hom.comp_mul, ih]
    dsimp only [R_N]
    rw [hcomp_prod]
    have hterm : ∀ σ : G,
        Hom.baseChange f N ≫ galoisConj σ r_N = mulBy (B.baseChange N) m₁ := by
      intro σ
      rw [← galoisConj_baseChange σ f, ← galoisConj_comp σ (Hom.baseChange f N) r_N, hr_N,
        ← baseChange_mulBy B N m₁, galoisConj_baseChange σ (mulBy B m₁), baseChange_mulBy]
    simp only [hterm, Finset.prod_const, Finset.card_univ]
    change (mulBy (B.baseChange N) m₁) ^ d = mulBy (B.baseChange N) (d * m₁ : ℕ)
    rw [mulBy_eq_zpow, mulBy_eq_zpow, Nat.cast_mul, mul_comm (d : ℤ) (m₁ : ℤ),
      zpow_mul, ← zpow_natCast]
  let p : Spec (.of N) ⟶ Spec (.of K) := Spec.algebraMap K N
  have hp_eq : p = Spec.map (CommRingCat.ofHom (algebraMap K N)) := rfl
  let φ_N : (Over.pullback p).obj A.toOver ⟶ (Over.pullback p).obj B.toOver :=
    eqToHom (baseChange_toOver A N).symm ≫ Hom.toOverHom R_N ≫ eqToHom (baseChange_toOver B N)
  have hφN_fst : φ_N.left ≫ pullback.fst B.toOver.hom p =
      eqToHom (baseChange_toScheme A N).symm ≫ Hom.toSchemeHom R_N ≫
        eqToHom (baseChange_toScheme B N) ≫ pullback.fst B.toOver.hom p := by
    have heqA : (eqToHom (baseChange_toOver A N).symm).left =
        eqToHom (baseChange_toScheme A N).symm := by simp
    have heqB : (eqToHom (baseChange_toOver B N)).left =
        eqToHom (baseChange_toScheme B N) := by simp
    simp only [φ_N, Over.comp_left, heqA, heqB, Category.assoc]
  have : Algebra.IsSeparable K N := IsGalois.to_isSeparable
  have : Algebra.IsGeometricallyReduced K N := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact TauCeti.isReduced_tensorProduct_of_isSeparable
  have : GeometricallyReduced p := inferInstance
  have : IsReduced (pullback p p) := GeometricallyReduced.isReduced_pullback_of_field p p
  have : GeometricallyReduced A.toOver.hom := by
    have : GeometricallyIntegral A.toOver.hom := A.geometricallyIntegral
    infer_instance
  let Z := pullback A.toOver.hom (pullback.fst p p ≫ p)
  have : IsReduced Z :=
    GeometricallyReduced.isReduced_pullback_of_field A.toOver.hom (pullback.fst p p ≫ p)
  have hdesc :
      pullback.mapSnd A.toOver.hom p _ (pullback.fst p p) rfl ≫ φ_N.left ≫
          pullback.fst B.toOver.hom p =
        pullback.mapSnd A.toOver.hom p _ (pullback.snd p p) pullback.condition.symm ≫ φ_N.left ≫
          pullback.fst B.toOver.hom p := by
    let u₁ : Z ⟶ B.toScheme :=
      pullback.mapSnd A.toOver.hom p _ (pullback.fst p p) rfl ≫ φ_N.left ≫
        pullback.fst B.toOver.hom p
    let u₂ : Z ⟶ B.toScheme :=
      pullback.mapSnd A.toOver.hom p _ (pullback.snd p p) pullback.condition.symm ≫ φ_N.left ≫
        pullback.fst B.toOver.hom p
    have hu_over : u₁ ≫ B.toOver.hom = u₂ ≫ B.toOver.hom := by
      have hw : φ_N.left ≫ pullback.snd B.toOver.hom p = pullback.snd A.toOver.hom p := Over.w φ_N
      have hcalc1 : u₁ ≫ B.toOver.hom =
          pullback.snd A.toOver.hom (pullback.fst p p ≫ p) ≫ pullback.fst p p ≫ p := by
        dsimp only [u₁]
        rw [Category.assoc, Category.assoc, pullback.condition (f := B.toOver.hom) (g := p),
          ← Category.assoc φ_N.left, hw,
          ← Category.assoc (pullback.mapSnd _ _ _ _ _), pullback.mapSnd_snd, Category.assoc]
      have hcalc2 : u₂ ≫ B.toOver.hom =
          pullback.snd A.toOver.hom (pullback.fst p p ≫ p) ≫ pullback.snd p p ≫ p := by
        dsimp only [u₂]
        rw [Category.assoc, Category.assoc, pullback.condition (f := B.toOver.hom) (g := p),
          ← Category.assoc φ_N.left, hw,
          ← Category.assoc (pullback.mapSnd _ _ _ _ _), pullback.mapSnd_snd, Category.assoc]
      rw [hcalc1, hcalc2]
      exact congrArg (pullback.snd A.toOver.hom (pullback.fst p p ≫ p) ≫ ·)
        (pullback.condition (f := p) (g := p))
    refine ext_of_fromSpecResidueField_eq u₁ u₂ B.toOver.hom Set.univ dense_univ ?_ hu_over
    intro z _
    let κ := Z.residueField z
    let jz : Spec κ ⟶ Z := Z.fromSpecResidueField z
    let proj_pp : Spec κ ⟶ pullback p p := jz ≫ pullback.snd A.toOver.hom (pullback.fst p p ≫ p)
    let s₁ : Spec κ ⟶ Spec (.of N) := proj_pp ≫ pullback.fst p p
    let s₂ : Spec κ ⟶ Spec (.of N) := proj_pp ≫ pullback.snd p p
    have hs₁₂ : s₁ ≫ p = s₂ ≫ p := by
      dsimp only [s₁, s₂]
      rw [Category.assoc, Category.assoc]
      exact congrArg (proj_pp ≫ ·) (pullback.condition (f := p) (g := p))
    let φK : K →+* κ := (Spec.preimage (s₁ ≫ p)).hom
    let _ : Algebra K κ := φK.toAlgebra
    let i₁ : N →ₐ[K] κ :=
      { (Spec.preimage s₁).hom with
        commutes' := fun k ↦ by
          change ((CommRingCat.ofHom (algebraMap K N) ≫ Spec.preimage s₁).hom) k = φK k
          rw [← Spec.preimage_map (CommRingCat.ofHom (algebraMap K N)), ← Spec.preimage_comp] }
    let i₂ : N →ₐ[K] κ :=
      { (Spec.preimage s₂).hom with
        commutes' := fun k ↦ by
          change ((CommRingCat.ofHom (algebraMap K N) ≫ Spec.preimage s₂).hom) k = φK k
          rw [← Spec.preimage_map (CommRingCat.ofHom (algebraMap K N)), ← Spec.preimage_comp,
            ← hp_eq, ← hs₁₂] }
    have : Normal K N := IsGalois.to_normal
    obtain ⟨σ, hσ⟩ := exists_aut_comp_eq_of_normal i₂ i₁
    have hs_rel : s₂ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = s₁ := by
      apply Spec.preimage_injective
      rw [Spec.preimage_comp, Spec.preimage_map]
      ext x
      exact AlgHom.congr_fun hσ x
    let q₁ : Spec κ ⟶ (A.baseChange N).toScheme :=
      jz ≫ pullback.mapSnd A.toOver.hom p _ (pullback.fst p p) rfl ≫
        eqToHom (baseChange_toScheme A N).symm
    let q₂ : Spec κ ⟶ (A.baseChange N).toScheme :=
      jz ≫ pullback.mapSnd A.toOver.hom p _ (pullback.snd p p) pullback.condition.symm ≫
        eqToHom (baseChange_toScheme A N).symm
    have hq₁_snd : q₁ ≫ (A.baseChange N).toOver.hom = s₁ := by
      dsimp only [q₁, s₁, proj_pp, p, Spec.algebraMap]
      rw [Category.assoc, Category.assoc, eqToHom_symm_baseChange_hom A,
        pullback.mapSnd_snd, Category.assoc]
    let jz_tw : Spec κ ⟶
        pullback (A.baseChange N).toOver.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)) :=
      pullback.lift q₁ s₂ (by rw [hq₁_snd, hs_rel])
    have hjz_tw_comp : jz_tw ≫ (galoisTwistOverIso A σ).hom.left = q₂ := by
      rw [← cancel_mono (eqToHom (baseChange_toScheme A N))]
      apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [galoisTwistMap_fst A σ, ← Category.assoc jz_tw, pullback.lift_fst]
        dsimp only [q₁, q₂, p, Spec.algebraMap]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          pullback.mapSnd_fst]
      · simp only [Category.assoc]
        rw [galoisTwistMap_snd A σ, pullback.lift_snd]
        dsimp only [q₂, s₂, proj_pp, p, Spec.algebraMap]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          pullback.mapSnd_snd]
    have hgoal_eq : (jz ≫ u₁ = jz ≫ u₂) ↔
        (q₁ ≫ Hom.toSchemeHom R_N ≫ eqToHom (baseChange_toScheme B N) ≫
            pullback.fst B.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N))) =
          q₂ ≫ Hom.toSchemeHom R_N ≫ eqToHom (baseChange_toScheme B N) ≫
            pullback.fst B.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K N)))) := by
      dsimp only [u₁, u₂, q₁, q₂]
      rw [hφN_fst]
      dsimp only [p, Spec.algebraMap]
      simp only [Category.assoc]
    rw [hgoal_eq, ← hjz_tw_comp, Category.assoc]
    conv_rhs => rw [← hR_inv σ]
    simp only [Category.assoc]
    rw [galoisTwist_comp_galoisConj_fst σ R_N, ← Category.assoc jz_tw, pullback.lift_fst]
    simp only [q₁, Category.assoc]
  let φ_K : A.toOver ⟶ B.toOver := TauCeti.descendHom p φ_N hdesc
  have hφK_pb : (Over.pullback p).map φ_K = φ_N :=
    TauCeti.pullback_map_descendHom p φ_N hdesc
  have hφK_zero : η[A.toOver] ≫ φ_K = η[B.toOver] := by
    have : ∀ W (q : W ⟶ Spec (.of K)), Epi (pullback.fst q p) := fun W q ↦ by infer_instance
    apply (Over.pullback p).map_injective
    rw [← cancel_epi (Functor.LaxMonoidal.ε (Over.pullback p)),
      Functor.map_comp, hφK_pb]
    have h1 : ∀ (C : AbelianVariety K),
        Functor.LaxMonoidal.ε (Over.pullback p) ≫ (Over.pullback p).map η[C.toOver] =
          η[(C.baseChange N).toOver] ≫ eqToHom (baseChange_toOver C N) := by
      intro C
      change Functor.LaxMonoidal.ε (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K N)))) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K N)))).map η[C.toOver] = _
      exact (baseChange_one C N).symm
    rw [← Category.assoc, h1 A, h1 B]
    simp only [φ_N, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Hom.one_hom_assoc R_N]
  let r : A ⟶ B := (Hom.equivPointed A B).symm ⟨φ_K, hφK_zero⟩
  have hr_bc : Hom.baseChange r N = R_N := by
    apply Hom.toOverHom_injective
    rw [Hom.toOverHom_baseChange, Hom.toOverHom_equivPointed_symm_apply]
    change eqToHom (baseChange_toOver A N) ≫ (Over.pullback p).map φ_K ≫
        eqToHom (baseChange_toOver B N).symm = Hom.toOverHom R_N
    rw [hφK_pb]
    simp only [φ_N, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  refine ⟨r, M, hM_pos, ?_⟩
  apply hom_baseChange_injective N
  dsimp only
  rw [Hom.baseChange_comp, hr_bc, hR_ret, baseChange_mulBy]

end Helpers

/-- Base-field descent of up-to-isogeny retractions from `AlgebraicClosure K` to an arbitrary
ground field `K`. -/
theorem exists_retraction_of_algebraicClosure {K : Type u} [Field K]
    {A B : AbelianVariety K} (ι : B ⟶ A)
    {m : ℕ} (hm : 0 < m)
    (r_bar : A.baseChange (AlgebraicClosure K) ⟶ B.baseChange (AlgebraicClosure K))
    (hr_bar : Hom.baseChange ι (AlgebraicClosure K) ≫ r_bar =
      mulBy (B.baseChange (AlgebraicClosure K)) m) :
    ∃ (r : A ⟶ B) (M : ℕ), 0 < M ∧ ι ≫ r = mulBy B M := by
  obtain ⟨E, r_E, hr_E⟩ := exists_retraction_finiteSubext ι r_bar hr_bar
  have : FiniteDimensional K E.1 := E.2
  let K_sep := separableClosure K E.1
  have : FiniteDimensional K K_sep := FiniteDimensional.left K K_sep E.1
  have : FiniteDimensional K_sep E.1 := FiniteDimensional.right K K_sep E.1
  have : Algebra.IsAlgebraic K E.1 := Algebra.IsAlgebraic.of_finite K E.1
  have : IsPurelyInseparable K_sep E.1 := separableClosure.isPurelyInseparable K E.1
  let tA := baseChangeTowerIso (K := K) (E := K_sep) (F := E.1) A
  let tB := baseChangeTowerIso (K := K) (E := K_sep) (F := E.1) B
  let r_E' : (A.baseChange K_sep).baseChange E.1 ⟶ (B.baseChange K_sep).baseChange E.1 :=
    tA.hom ≫ r_E ≫ tB.inv
  have hr_E' : Hom.baseChange (Hom.baseChange ι K_sep) E.1 ≫ r_E' =
      mulBy ((B.baseChange K_sep).baseChange E.1) m := by
    dsimp only [r_E']
    rw [← Category.assoc, baseChange_comp_baseChangeTowerIso, Category.assoc,
      ← Category.assoc _ r_E tB.inv, hr_E]
    rw [← cancel_mono tB.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa only [baseChange_mulBy] using
      (baseChange_comp_baseChangeTowerIso (K := K) (E := K_sep) (F := E.1) (mulBy B m)).symm
  obtain ⟨r_sep, m₁, hm₁, hr_sep⟩ :=
    exists_retraction_of_purelyInseparable (Hom.baseChange ι K_sep) hm r_E' hr_E'
  let Ω := AlgebraicClosure K
  let K_sep_Ω : IntermediateField K Ω := K_sep.map E.1.val
  let e_sep : K_sep ≃ₐ[K] K_sep_Ω := IntermediateField.equivMap K_sep E.1.val
  have : FiniteDimensional K K_sep_Ω := LinearEquiv.finiteDimensional e_sep.toLinearEquiv
  have : Algebra.IsSeparable K K_sep_Ω := AlgEquiv.Algebra.isSeparable e_sep
  let N := IntermediateField.normalClosure K K_sep_Ω Ω
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K K_sep_Ω Ω
  have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K K_sep_Ω Ω
  let j_sep_N : K_sep →ₐ[K] N :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure K_sep_Ω)).comp e_sep.toAlgHom
  let _ : Algebra K_sep N := j_sep_N.toRingHom.toAlgebra
  have : IsScalarTower K K_sep N :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (j_sep_N.commutes k).symm
  let nA := baseChangeTowerIso (K := K) (E := K_sep) (F := N) A
  let nB := baseChangeTowerIso (K := K) (E := K_sep) (F := N) B
  let r_N : A.baseChange N ⟶ B.baseChange N := nA.inv ≫ Hom.baseChange r_sep N ≫ nB.hom
  have hr_N : Hom.baseChange ι N ≫ r_N = mulBy (B.baseChange N) m₁ := by
    dsimp only [r_N]
    have hιN : Hom.baseChange ι N ≫ nA.inv =
        nB.inv ≫ Hom.baseChange (Hom.baseChange ι K_sep) N := by
      rw [Iso.comp_inv_eq, Category.assoc,
        baseChange_comp_baseChangeTowerIso (K := K) (E := K_sep) (F := N) ι,
        Iso.inv_hom_id_assoc]
    have hm1_tower : Hom.baseChange ((B.baseChange K_sep).mulBy (m₁ : ℤ)) N ≫ nB.hom =
        nB.hom ≫ (B.baseChange N).mulBy (m₁ : ℤ) := by
      rw [← baseChange_mulBy B K_sep (m₁ : ℤ),
        baseChange_comp_baseChangeTowerIso (K := K) (E := K_sep) (F := N) (mulBy B m₁),
        baseChange_mulBy]
    rw [← Category.assoc, hιN, Category.assoc, ← Category.assoc _ _ nB.hom,
      ← Hom.baseChange_comp, hr_sep, hm1_tower, Iso.inv_hom_id_assoc]
  exact exists_retraction_of_galois ι hm₁ r_N hr_N

end TauCeti.AlgebraicGeometry.AbelianVariety
