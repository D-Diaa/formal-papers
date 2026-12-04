module

public import PaperLib.AlgebraicGeometry.Stack.AlgSpacePoints
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.CommRingCat

/-!
# Small Étale Sites and Module Sheaves on Algebraic Spaces

Building on `PaperLib.AlgebraicGeometry.Stack.AlgSpacePoints`, this module constructs:
1. The small étale site `EtaleSite X : Type (u + 1)` (`SmallCategory`, `HasTerminal`,
   `HasPullbacks`, `HasBinaryProducts`) of any algebraic space `X : AlgSpace.{u}`, cancellation of
   étale morphisms (`EtaleSite.Hom.isEtale`), the étale Grothendieck topology
   `etaleSiteTopology X`, and the continuous pullback-preserving base-change functor
   `baseChangeSite f : EtaleSite X ⥤ EtaleSite Y` for every morphism `f : Y ⟶ X`.
2. Global functions `GlobalSections W`, contravariant functoriality `globalSectionsMap`, the scheme
   recovery ring equivalence `globalSectionsOfSchemeRingEquiv`, the structure ring presheaf
   `structurePresheaf X` and its direct étale sheaf property `isSheaf_structurePresheaf`, yielding
   `commRingCatSheaf X`, `ringCatSheaf X`, and functorial ring-sheaf morphisms
   `baseChangeCommRingHom f` and `baseChangeRingHom f`.
3. The symmetric monoidal closed Grothendieck abelian category `Modules X` of `𝒪_X`-modules on
   `EtaleSite X`, `structureModule X`, the adjoint pair `modulePullback f ⊣ modulePushforward f`,
   standard local finiteness predicates (`IsQuasicoherentMod`, `IsFiniteTypeMod`,
   `IsFinitePresentationMod`, `IsLocallyFreeMod`, `IsFiniteLocallyFreeMod`, `IsInvertibleMod`), and
   a concrete nontrivial witness over `Spec k`.

## Main declarations

- `AlgebraicGeometry.AlgSpace.EtaleSite`, `AlgebraicGeometry.AlgSpace.EtaleSite.Hom`,
  `AlgebraicGeometry.AlgSpace.EtaleSite.topObj`,
  `AlgebraicGeometry.AlgSpace.EtaleSite.pullbackObj`,
  `AlgebraicGeometry.AlgSpace.etaleSiteTopology`, `AlgebraicGeometry.AlgSpace.baseChangeSite`.
- `AlgebraicGeometry.AlgSpace.point_pullback_exists`,
  `AlgebraicGeometry.AlgSpace.hasPullbacks_etaleSite`,
  `AlgebraicGeometry.AlgSpace.coverPreserving_baseChangeSite`,
  `AlgebraicGeometry.AlgSpace.instIsContinuousBaseChangeSite`.
- `AlgebraicGeometry.AlgSpace.GlobalSections`, `AlgebraicGeometry.AlgSpace.globalSectionsMap`,
  `AlgebraicGeometry.AlgSpace.globalSectionsOfSchemeRingEquiv`,
  `AlgebraicGeometry.AlgSpace.structurePresheaf`,
  `AlgebraicGeometry.AlgSpace.isSheaf_structurePresheaf`,
  `AlgebraicGeometry.AlgSpace.commRingCatSheaf`, `AlgebraicGeometry.AlgSpace.ringCatSheaf`,
  `AlgebraicGeometry.AlgSpace.baseChangeCommRingHom`,
  `AlgebraicGeometry.AlgSpace.baseChangeRingHom`.
- `AlgebraicGeometry.AlgSpace.Modules`, `AlgebraicGeometry.AlgSpace.structureModule`,
  `AlgebraicGeometry.AlgSpace.commRingCatSheafObjRingEquiv`,
  `AlgebraicGeometry.AlgSpace.baseChangeSiteIdIso`,
  `AlgebraicGeometry.AlgSpace.baseChangeSiteEquivalenceOfIsIso`,
  `AlgebraicGeometry.AlgSpace.modulePushforward`,
  `AlgebraicGeometry.AlgSpace.modulePushforwardIdIso`,
  `AlgebraicGeometry.AlgSpace.modulePushforwardEquivalenceOfIsIso`,
  `AlgebraicGeometry.AlgSpace.modulePullback`,
  `AlgebraicGeometry.AlgSpace.modulePullbackPushforwardAdjunction`,
  `AlgebraicGeometry.AlgSpace.IsQuasicoherentMod`, `AlgebraicGeometry.AlgSpace.IsFiniteTypeMod`,
  `AlgebraicGeometry.AlgSpace.IsFinitePresentationMod`,
  `AlgebraicGeometry.AlgSpace.IsLocallyFreeMod`,
  `AlgebraicGeometry.AlgSpace.IsFiniteLocallyFreeMod`,
  `AlgebraicGeometry.AlgSpace.IsInvertibleMod`,
  `AlgebraicGeometry.AlgSpace.nontrivial_structureModule_ofScheme_spec`.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite ZeroObject
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped AlgebraicGeometry.AlgSpace

namespace AlgebraicGeometry.AlgSpace

universe u

/-! ### 1. Points of fiber products and étale morphism helpers -/

section EtaleHelpers

/-- Isomorphisms in `AlgSpace.{u}` satisfy `IsEtaleLocalHom P` whenever `@Etale ≤ P`. -/
theorem IsEtaleLocalHom.of_isIso {P : MorphismProperty Scheme.{u}} (hEt : @Etale.{u} ≤ P)
    {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    IsEtaleLocalHom P f := by
  obtain ⟨U, a, ha⟩ := Y.property.exists_etaleAtlas
  have hfIso : IsIso f.hom := inferInstanceAs (IsIso (AlgSpace.toPresheaf.map f))
  exact (isEtaleLocalHom_iff f).2
    ⟨U, a, ha, MorphismProperty.relative_monotone hEt _ (ha.comp_iso (asIso f.hom)).etale⟩

/-- First-projection base-change stability of `IsEtaleLocalHom P` in `AlgSpace.{u}`. -/
theorem IsEtaleLocalHom.pullback_fst {P : MorphismProperty Scheme.{u}}
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (hEt : @Etale.{u} ≤ P)
    {Y Z X : AlgSpace.{u}} (f : Y ⟶ X) {g : Z ⟶ X} (hg : IsEtaleLocalHom P g) :
    IsEtaleLocalHom P (Limits.pullback.fst f g) := by
  have heq : Limits.pullback.fst f g =
      (Limits.pullbackSymmetry f g).hom ≫ Limits.pullback.snd g f := by
    simp
  rw [heq]
  exact (IsEtaleLocalHom.of_isIso hEt (Limits.pullbackSymmetry f g).hom).comp
    (hg.pullback_snd hEt f)

/-- Cancellation of étale morphisms in `AlgSpace.{u}` (Stacks Lemma 66.16.6, Tag 03FN): if
`g ≫ f` and `f` are étale, then `g` is étale. -/
theorem IsEtaleHom.of_comp {Z Y X : AlgSpace.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (hgf : IsEtaleHom (g ≫ f)) (hf : IsEtaleHom f) : IsEtaleHom g := by
  obtain ⟨UZ, aZ, haZ, hPgf⟩ := (isEtaleLocalHom_iff _).1 ((isEtaleHom_iff _).1 hgf)
  obtain ⟨UY, aY, haY, hPf⟩ := (isEtaleLocalHom_iff _).1 ((isEtaleHom_iff _).1 hf)
  let rY := haY.relativelyRepresentable
  let W : Scheme.{u} := rY.pullback (aZ ≫ g.hom)
  let pUZ : W ⟶ UZ := rY.snd (aZ ≫ g.hom)
  let pUY : W ⟶ UY := rY.fst' (aZ ≫ g.hom)
  have hpUZ_et : Etale pUZ := haY.etale_snd (aZ ≫ g.hom)
  have hpUZ_surj : Surjective pUZ := haY.surjective_snd (aZ ≫ g.hom)
  have hpbY : IsPullback (yoneda.map pUY) (yoneda.map pUZ) aY (aZ ≫ g.hom) :=
    rY.isPullback' (aZ ≫ g.hom)
  let rX := X.property.representableDiagonal.relativelyRepresentable (aY ≫ f.hom)
  let PXF : Scheme.{u} := rX.pullback (aZ ≫ (g ≫ f).hom)
  let rXF_UY : PXF ⟶ UY := rX.fst' (aZ ≫ (g ≫ f).hom)
  let rXF_UZ : PXF ⟶ UZ := rX.snd (aZ ≫ (g ≫ f).hom)
  have hrXF_UZ_et : Etale rXF_UZ := hPf.property_snd (aZ ≫ (g ≫ f).hom)
  have hrXF_UY_et : Etale rXF_UY :=
    hPgf.property (aY ≫ f.hom) (yoneda.map rXF_UZ) rXF_UY
      (rX.isPullback' (aZ ≫ (g ≫ f).hom)).flip
  have hwX : yoneda.map pUY ≫ (aY ≫ f.hom) = yoneda.map pUZ ≫ (aZ ≫ (g ≫ f).hom) := by
    change yoneda.map pUY ≫ aY ≫ f.hom = yoneda.map pUZ ≫ aZ ≫ g.hom ≫ f.hom
    rw [← Category.assoc (yoneda.map pUY), hpbY.w]
    simp only [Category.assoc]
  let δ : W ⟶ PXF := rX.lift' pUY pUZ hwX
  have hδ_snd : δ ≫ rXF_UZ = pUZ := Functor.relativelyRepresentable.lift'_snd _ _ _ _
  have hδ_fst : δ ≫ rXF_UY = pUY := Functor.relativelyRepresentable.lift'_fst _ _ _ _
  have hδ_comp_et : Etale (δ ≫ rXF_UZ) := hδ_snd.symm ▸ hpUZ_et
  have hδ_et : Etale δ := Etale.of_comp δ rXF_UZ
  have hpUY_et : Etale pUY := hδ_fst ▸ inferInstanceAs (Etale (δ ≫ rXF_UY))
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  refine (isEtaleHom_iff g).2 ((isEtaleLocalHom_iff g).2
    ⟨W, yoneda.map pUZ ≫ aZ, haZ.yoneda_map_comp pUZ, ?_⟩)
  have heq : (yoneda.map pUZ ≫ aZ) ≫ g.hom = yoneda.map pUY ≫ aY := by
    rw [Category.assoc]
    exact hpbY.w.symm
  rw [heq]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map hpUY_et) haY.etale

/-- Joint surjectivity on `Point` for fiber products in `AlgSpace.{u}`: any two points of `Z₁` and
`Z₂` with equal image in `Point W` lift to a common point of `Limits.pullback g₁ g₂`. -/
theorem point_pullback_exists {Z₁ Z₂ W : AlgSpace.{u}} (g₁ : Z₁ ⟶ W) (g₂ : Z₂ ⟶ W)
    {p₁ : Point Z₁} {p₂ : Point Z₂} (hp : homPointMap g₁ p₁ = homPointMap g₂ p₂) :
    ∃ q : Point (Limits.pullback g₁ g₂),
      homPointMap (Limits.pullback.fst g₁ g₂) q = p₁ ∧
        homPointMap (Limits.pullback.snd g₁ g₂) q = p₂ := by
  induction p₁ using Point.ind with | h K₁ x₁ =>
  induction p₂ using Point.ind with | h K₂ x₂ =>
  rw [homPointMap_mkPoint, homPointMap_mkPoint, mkPoint_eq_iff] at hp
  obtain ⟨L, hL, i₁, i₂, heq⟩ := hp
  let _ : Field L := hL
  let F := AlgSpace.ofScheme
  have hcomm : (F.map (Spec.map i₁) ≫ x₁) ≫ g₁ = (F.map (Spec.map i₂) ≫ x₂) ≫ g₂ := by
    simpa only [Category.assoc] using heq
  let z : F.obj (Spec (.of L)) ⟶ Limits.pullback g₁ g₂ :=
    Limits.pullback.lift (F.map (Spec.map i₁) ≫ x₁) (F.map (Spec.map i₂) ≫ x₂) hcomm
  refine ⟨mkPoint L z, ?_, ?_⟩
  · rw [homPointMap_mkPoint, Limits.pullback.lift_fst, mkPoint_eq_iff]
    exact ⟨L, hL, 𝟙 _, i₁, by
      rw [_root_.AlgebraicGeometry.Spec.map_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩
  · rw [homPointMap_mkPoint, Limits.pullback.lift_snd, mkPoint_eq_iff]
    exact ⟨L, hL, 𝟙 _, i₂, by
      rw [_root_.AlgebraicGeometry.Spec.map_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩

end EtaleHelpers

/-! ### 2. Small étale site `EtaleSite X` and continuous base change -/

section SmallEtaleSite

/-- Objects of the small étale site `X_ét` of an algebraic space `X : AlgSpace.{u}` (Stacks Tag
03LT): algebraic spaces `U : AlgSpace.{u}` equipped with an étale structure morphism `U ⟶ X`. -/
structure EtaleSite (X : AlgSpace.{u}) : Type (u + 1) where
  /-- Underlying algebraic space. -/
  space : AlgSpace.{u}
  /-- Étale structure morphism `space ⟶ X`. -/
  hom : space ⟶ X
  /-- Proof that `hom` is étale. -/
  isEtale : IsEtaleHom hom

/-- Morphisms in `EtaleSite X` (Stacks Definition 66.18.1, Tag 03LT): morphisms of algebraic spaces
over `X`. Every such morphism is automatically étale (`EtaleSite.Hom.isEtale`). -/
@[ext]
structure EtaleSite.Hom {X : AlgSpace.{u}} (U V : EtaleSite X) : Type (u + 1) where
  /-- Underlying morphism in `AlgSpace.{u}`. -/
  mor : U.space ⟶ V.space
  /-- Triangle commutativity over `X`. -/
  w : mor ≫ V.hom = U.hom

/-- Small category structure on `EtaleSite X` in universe `u + 1`. -/
scoped instance instSmallCategoryEtaleSite (X : AlgSpace.{u}) : SmallCategory (EtaleSite X) where
  Hom := EtaleSite.Hom
  id U := ⟨𝟙 U.space, Category.id_comp U.hom⟩
  comp f g := ⟨f.mor ≫ g.mor, by rw [Category.assoc, g.w, f.w]⟩
  id_comp f := EtaleSite.Hom.ext (Category.id_comp f.mor)
  comp_id f := EtaleSite.Hom.ext (Category.comp_id f.mor)
  assoc f g h := EtaleSite.Hom.ext (Category.assoc f.mor g.mor h.mor)

theorem EtaleSite.hom_ext {X : AlgSpace.{u}} {U V : EtaleSite X} {f g : U ⟶ V}
    (h : f.mor = g.mor) : f = g :=
  EtaleSite.Hom.ext h

@[simp]
theorem EtaleSite.id_mor {X : AlgSpace.{u}} (U : EtaleSite X) :
    (𝟙 U : U ⟶ U).mor = 𝟙 U.space := by
  rfl

@[simp]
theorem EtaleSite.comp_mor {X : AlgSpace.{u}} {U V W : EtaleSite X} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).mor = f.mor ≫ g.mor := by
  rfl

/-- Every morphism in `EtaleSite X` is an étale morphism of algebraic spaces. -/
theorem EtaleSite.Hom.isEtale {X : AlgSpace.{u}} {U V : EtaleSite X} (f : U ⟶ V) :
    IsEtaleHom f.mor :=
  IsEtaleHom.of_comp f.mor V.hom (by rw [f.w]; exact U.isEtale) V.isEtale

/-- Forgetful functor `EtaleSite X ⥤ AlgSpace.{u}` sending `(U, h)` to `U`. -/
def EtaleSite.forgetSpace (X : AlgSpace.{u}) : EtaleSite X ⥤ AlgSpace.{u} where
  obj U := U.space
  map f := f.mor

/-- The identity étale space `(X, 𝟙 X)` in `EtaleSite X`. -/
def EtaleSite.topObj (X : AlgSpace.{u}) : EtaleSite X where
  space := X
  hom := 𝟙 X
  isEtale := (isEtaleHom_iff _).2 (isEtaleLocalHom_id (fun _ _ _ h ↦ h) X)

/-- `EtaleSite.topObj X` is terminal in `EtaleSite X`. -/
def EtaleSite.isTerminalTopObj (X : AlgSpace.{u}) : IsTerminal (EtaleSite.topObj X) :=
  IsTerminal.ofUniqueHom (fun U ↦ ⟨U.hom, Category.comp_id U.hom⟩)
    (fun _ m ↦ EtaleSite.hom_ext (by simpa [EtaleSite.topObj] using m.w))

scoped instance instHasTerminalEtaleSite (X : AlgSpace.{u}) : HasTerminal (EtaleSite X) :=
  (EtaleSite.isTerminalTopObj X).hasTerminal

/-- Explicit fiber product object `V₁ ×_U V₂` in `EtaleSite X`. -/
def EtaleSite.pullbackObj {X : AlgSpace.{u}} {V₁ V₂ U : EtaleSite X}
    (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) : EtaleSite X where
  space := Limits.pullback f₁.mor f₂.mor
  hom := Limits.pullback.fst f₁.mor f₂.mor ≫ V₁.hom
  isEtale :=
    (isEtaleHom_iff _).2 <|
      (IsEtaleLocalHom.pullback_fst (fun _ _ _ h ↦ h) f₁.mor
        ((isEtaleHom_iff _).1 f₂.isEtale)).comp ((isEtaleHom_iff _).1 V₁.isEtale)

/-- First projection `pullbackObj f₁ f₂ ⟶ V₁` in `EtaleSite X`. -/
def EtaleSite.pullbackFst {X : AlgSpace.{u}} {V₁ V₂ U : EtaleSite X}
    (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) : EtaleSite.pullbackObj f₁ f₂ ⟶ V₁ where
  mor := Limits.pullback.fst f₁.mor f₂.mor
  w := rfl

/-- Second projection `pullbackObj f₁ f₂ ⟶ V₂` in `EtaleSite X`. -/
def EtaleSite.pullbackSnd {X : AlgSpace.{u}} {V₁ V₂ U : EtaleSite X}
    (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) : EtaleSite.pullbackObj f₁ f₂ ⟶ V₂ where
  mor := Limits.pullback.snd f₁.mor f₂.mor
  w := by
    change Limits.pullback.snd f₁.mor f₂.mor ≫ V₂.hom =
      Limits.pullback.fst f₁.mor f₂.mor ≫ V₁.hom
    rw [← f₁.w, ← f₂.w, ← Category.assoc, ← Category.assoc, Limits.pullback.condition]

theorem EtaleSite.pullback_condition {X : AlgSpace.{u}} {V₁ V₂ U : EtaleSite X}
    (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) :
    EtaleSite.pullbackFst f₁ f₂ ≫ f₁ = EtaleSite.pullbackSnd f₁ f₂ ≫ f₂ :=
  EtaleSite.hom_ext Limits.pullback.condition

/-- `EtaleSite.pullbackObj f₁ f₂` is a pullback of `f₁` and `f₂` in `EtaleSite X`. -/
def EtaleSite.isLimitPullback {X : AlgSpace.{u}} {V₁ V₂ U : EtaleSite X}
    (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) :
    IsLimit (PullbackCone.mk (EtaleSite.pullbackFst f₁ f₂) (EtaleSite.pullbackSnd f₁ f₂)
      (EtaleSite.pullback_condition f₁ f₂)) :=
  PullbackCone.IsLimit.mk (EtaleSite.pullback_condition f₁ f₂)
    (fun s ↦
      EtaleSite.Hom.mk
        (Limits.pullback.lift s.fst.mor s.snd.mor (congrArg EtaleSite.Hom.mor s.condition))
        (by
          change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ V₁.hom = s.pt.hom
          rw [← Category.assoc, Limits.pullback.lift_fst, s.fst.w]))
    (fun _ ↦ EtaleSite.hom_ext (Limits.pullback.lift_fst _ _ _))
    (fun _ ↦ EtaleSite.hom_ext (Limits.pullback.lift_snd _ _ _))
    (fun _ _ hm₁ hm₂ ↦
      EtaleSite.hom_ext <|
        Limits.pullback.hom_ext
          ((congrArg EtaleSite.Hom.mor hm₁).trans (Limits.pullback.lift_fst _ _ _).symm)
          ((congrArg EtaleSite.Hom.mor hm₂).trans (Limits.pullback.lift_snd _ _ _).symm))

/-- The small étale site `EtaleSite X` has all pullbacks. -/
theorem hasPullbacks_etaleSite (X : AlgSpace.{u}) : HasPullbacks (EtaleSite X) :=
  ⟨fun F ↦
    let _ : HasLimit (cospan (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr)) :=
      HasLimit.mk
        { cone := _
          isLimit := EtaleSite.isLimitPullback (F.map WalkingCospan.Hom.inl)
            (F.map WalkingCospan.Hom.inr) }
    hasLimit_of_iso (diagramIsoCospan F).symm⟩

scoped instance instHasPullbacksEtaleSite (X : AlgSpace.{u}) : HasPullbacks (EtaleSite X) :=
  hasPullbacks_etaleSite X

scoped instance instHasBinaryProductsEtaleSite (X : AlgSpace.{u}) :
    HasBinaryProducts (EtaleSite X) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks (EtaleSite X)

/-- The étale Grothendieck topology on `EtaleSite X` (Stacks Tag 03LT): a sieve `S` on `U` is
covering if the family of point maps `|V| → |U|` for `(g : V ⟶ U) ∈ S` is jointly surjective. -/
def etaleSiteTopology (X : AlgSpace.{u}) : GrothendieckTopology (EtaleSite X) where
  sieves U :=
    {S : Sieve U |
      ∀ p : Point U.space, ∃ (V : EtaleSite X) (g : V ⟶ U),
        S g ∧ p ∈ Set.range (homPointMap g.mor)}
  top_mem' U p := ⟨U, 𝟙 U, trivial, p, by simp [EtaleSite.id_mor]⟩
  pullback_stable' {U₁ U₂} {S} h hS p₁ := by
    obtain ⟨V, g, hg, p₂, hp₂⟩ := hS (homPointMap h.mor p₁)
    obtain ⟨q, hq₁, _⟩ := point_pullback_exists h.mor g.mor hp₂.symm
    refine ⟨EtaleSite.pullbackObj h g, EtaleSite.pullbackFst h g, ?_, q, hq₁⟩
    change S (EtaleSite.pullbackFst h g ≫ h)
    rw [EtaleSite.pullback_condition]
    exact S.downward_closed hg (EtaleSite.pullbackSnd h g)
  transitive' {U} {S} hS R hR p := by
    obtain ⟨V, f, hf, q, hq⟩ := hS p
    obtain ⟨W, g, hg, r, hr⟩ := hR hf q
    exact ⟨W, g ≫ f, hg, r, by rw [EtaleSite.comp_mor, homPointMap_comp, Function.comp_apply, hr,
      hq]⟩

/-- Base-change functor `baseChangeSite f : EtaleSite X ⥤ EtaleSite Y` sending `(U, h)` to
`(U ×_X Y, pr₂)` along any morphism `f : Y ⟶ X` of algebraic spaces. -/
def baseChangeSite {Y X : AlgSpace.{u}} (f : Y ⟶ X) : EtaleSite X ⥤ EtaleSite Y where
  obj U :=
    { space := Limits.pullback U.hom f
      hom := Limits.pullback.snd U.hom f
      isEtale := (isEtaleHom_iff _).2 (((isEtaleHom_iff _).1 U.isEtale).pullback_snd
        (fun _ _ _ h ↦ h) f) }
  map {U₁ U₂} g :=
    EtaleSite.Hom.mk
      (Limits.pullback.map U₁.hom f U₂.hom f g.mor (𝟙 Y) (𝟙 X)
        (by rw [Category.comp_id, g.w]) (by rw [Category.id_comp, Category.comp_id]))
      (Limits.pullback.lift_snd _ _ _)
  map_id _ := EtaleSite.hom_ext (by apply Limits.pullback.hom_ext <;> simp)
  map_comp _ _ := EtaleSite.hom_ext (by apply Limits.pullback.hom_ext <;> simp)

private theorem baseChangeSitePreservesPullback {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    {U₁ U₂ W : EtaleSite X} (f₁ : U₁ ⟶ W) (f₂ : U₂ ⟶ W) :
    PreservesLimit (cospan f₁ f₂) (baseChangeSite f) := by
  refine preservesLimit_of_preserves_limit_cone (EtaleSite.isLimitPullback f₁ f₂) ?_
  let g₁ := (baseChangeSite f).map (EtaleSite.pullbackFst f₁ f₂)
  let g₂ := (baseChangeSite f).map (EtaleSite.pullbackSnd f₁ f₂)
  let pr₁ : ((baseChangeSite f).obj U₁).space ⟶ U₁.space := Limits.pullback.fst U₁.hom f
  let pr₂ : ((baseChangeSite f).obj U₂).space ⟶ U₂.space := Limits.pullback.fst U₂.hom f
  let prW : ((baseChangeSite f).obj W).space ⟶ W.space := Limits.pullback.fst W.hom f
  let prP : ((baseChangeSite f).obj (EtaleSite.pullbackObj f₁ f₂)).space ⟶
      (EtaleSite.pullbackObj f₁ f₂).space :=
    Limits.pullback.fst (EtaleSite.pullbackObj f₁ f₂).hom f
  have hpr₁ : pr₁ ≫ U₁.hom = ((baseChangeSite f).obj U₁).hom ≫ f :=
    Limits.pullback.condition (f := U₁.hom) (g := f)
  have hg₁ : g₁.mor ≫ pr₁ = prP ≫ (EtaleSite.pullbackFst f₁ f₂).mor := by
    dsimp only [g₁, baseChangeSite, pr₁, prP, EtaleSite.pullbackFst]
    exact Limits.pullback.lift_fst _ _ _
  have hg₂ : g₂.mor ≫ pr₂ = prP ≫ (EtaleSite.pullbackSnd f₁ f₂).mor := by
    dsimp only [g₂, baseChangeSite, pr₂, prP, EtaleSite.pullbackSnd]
    exact Limits.pullback.lift_fst _ _ _
  have hm₁ : ((baseChangeSite f).map f₁).mor ≫ prW = pr₁ ≫ f₁.mor := by
    dsimp only [baseChangeSite, pr₁, prW]
    exact Limits.pullback.lift_fst _ _ _
  have hm₂ : ((baseChangeSite f).map f₂).mor ≫ prW = pr₂ ≫ f₂.mor := by
    dsimp only [baseChangeSite, pr₂, prW]
    exact Limits.pullback.lift_fst _ _ _
  have hw : g₁ ≫ (baseChangeSite f).map f₁ = g₂ ≫ (baseChangeSite f).map f₂ := by
    dsimp only [g₁, g₂]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      EtaleSite.pullback_condition]
  let liftX (s : PullbackCone ((baseChangeSite f).map f₁) ((baseChangeSite f).map f₂)) :
      s.pt.space ⟶ (EtaleSite.pullbackObj f₁ f₂).space :=
    Limits.pullback.lift (s.fst.mor ≫ pr₁) (s.snd.mor ≫ pr₂) (by
      have hc := congrArg (fun m ↦ m.mor ≫ prW) s.condition
      change (s.fst.mor ≫ ((baseChangeSite f).map f₁).mor) ≫ prW =
        (s.snd.mor ≫ ((baseChangeSite f).map f₂).mor) ≫ prW at hc
      rw [Category.assoc, hm₁, Category.assoc, hm₂, ← Category.assoc, ← Category.assoc] at hc
      exact hc)
  have hLiftXFst (s : PullbackCone ((baseChangeSite f).map f₁) ((baseChangeSite f).map f₂)) :
      liftX s ≫ (EtaleSite.pullbackFst f₁ f₂).mor = s.fst.mor ≫ pr₁ :=
    Limits.pullback.lift_fst _ _ _
  have hLiftXSnd (s : PullbackCone ((baseChangeSite f).map f₁) ((baseChangeSite f).map f₂)) :
      liftX s ≫ (EtaleSite.pullbackSnd f₁ f₂).mor = s.snd.mor ≫ pr₂ :=
    Limits.pullback.lift_snd _ _ _
  let liftMor (s : PullbackCone ((baseChangeSite f).map f₁) ((baseChangeSite f).map f₂)) :
      s.pt.space ⟶ ((baseChangeSite f).obj (EtaleSite.pullbackObj f₁ f₂)).space :=
    Limits.pullback.lift (liftX s) s.pt.hom (by
      change liftX s ≫ (EtaleSite.pullbackFst f₁ f₂).mor ≫ U₁.hom = s.pt.hom ≫ f
      rw [← Category.assoc, hLiftXFst, Category.assoc, hpr₁, ← Category.assoc, s.fst.w])
  have hLiftPrP (s : PullbackCone ((baseChangeSite f).map f₁) ((baseChangeSite f).map f₂)) :
      liftMor s ≫ prP = liftX s :=
    Limits.pullback.lift_fst _ _ _
  have hLiftHom (s : PullbackCone ((baseChangeSite f).map f₁) ((baseChangeSite f).map f₂)) :
      liftMor s ≫ ((baseChangeSite f).obj (EtaleSite.pullbackObj f₁ f₂)).hom = s.pt.hom :=
    Limits.pullback.lift_snd _ _ _
  let hLim : IsLimit (PullbackCone.mk g₁ g₂ hw) :=
    PullbackCone.IsLimit.mk hw
      (fun s ↦ EtaleSite.Hom.mk (liftMor s) (hLiftHom s))
      (fun s ↦ EtaleSite.hom_ext <| by
        apply Limits.pullback.hom_ext
        · change (liftMor s ≫ g₁.mor) ≫ pr₁ = s.fst.mor ≫ pr₁
          rw [Category.assoc, hg₁, ← Category.assoc, hLiftPrP, hLiftXFst]
        · change (liftMor s ≫ g₁.mor) ≫ ((baseChangeSite f).obj U₁).hom = _
          rw [Category.assoc, g₁.w, hLiftHom]
          exact s.fst.w.symm)
      (fun s ↦ EtaleSite.hom_ext <| by
        apply Limits.pullback.hom_ext
        · change (liftMor s ≫ g₂.mor) ≫ pr₂ = s.snd.mor ≫ pr₂
          rw [Category.assoc, hg₂, ← Category.assoc, hLiftPrP, hLiftXSnd]
        · change (liftMor s ≫ g₂.mor) ≫ ((baseChangeSite f).obj U₂).hom = _
          rw [Category.assoc, g₂.w, hLiftHom]
          exact s.snd.w.symm)
      (fun s m hm₁' hm₂' ↦ EtaleSite.hom_ext <| by
        apply Limits.pullback.hom_ext
        · change m.mor ≫ prP = liftMor s ≫ prP
          rw [hLiftPrP]
          apply Limits.pullback.hom_ext
          · change (m.mor ≫ prP) ≫ (EtaleSite.pullbackFst f₁ f₂).mor = _
            have h1 := congrArg (fun k ↦ k.mor ≫ pr₁) hm₁'
            change (m.mor ≫ g₁.mor) ≫ pr₁ = s.fst.mor ≫ pr₁ at h1
            rw [Category.assoc, hg₁, ← Category.assoc] at h1
            exact h1.trans (hLiftXFst s).symm
          · change (m.mor ≫ prP) ≫ (EtaleSite.pullbackSnd f₁ f₂).mor = _
            have h2 := congrArg (fun k ↦ k.mor ≫ pr₂) hm₂'
            change (m.mor ≫ g₂.mor) ≫ pr₂ = s.snd.mor ≫ pr₂ at h2
            rw [Category.assoc, hg₂, ← Category.assoc] at h2
            exact h2.trans (hLiftXSnd s).symm
        · exact m.w.trans (hLiftHom s).symm)
  exact (isLimitMapConePullbackConeEquiv (baseChangeSite f)
    (EtaleSite.pullback_condition f₁ f₂)).symm hLim

/-- `baseChangeSite f` preserves pullbacks (`WalkingCospan`-shaped limits). -/
scoped instance instPreservesPullbacksBaseChangeSite {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    PreservesLimitsOfShape WalkingCospan (baseChangeSite f) :=
  ⟨fun {F} ↦
    let _ : PreservesLimit (cospan (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr))
        (baseChangeSite f) :=
      baseChangeSitePreservesPullback f (F.map WalkingCospan.Hom.inl)
        (F.map WalkingCospan.Hom.inr)
    preservesLimit_of_iso_diagram (baseChangeSite f) (diagramIsoCospan F).symm⟩

/-- `baseChangeSite f` preserves covering sieves in `etaleSiteTopology`. -/
theorem coverPreserving_baseChangeSite {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    CoverPreserving (etaleSiteTopology X) (etaleSiteTopology Y) (baseChangeSite f) where
  cover_preserve {U S} hS py := by
    let prU : ((baseChangeSite f).obj U).space ⟶ U.space := Limits.pullback.fst U.hom f
    have hprU : prU ≫ U.hom = ((baseChangeSite f).obj U).hom ≫ f := Limits.pullback.condition
    obtain ⟨V, g, hg, qv, hqv⟩ := hS (homPointMap prU py)
    obtain ⟨r, _, hr₂⟩ := point_pullback_exists g.mor prU hqv
    let ψ : Limits.pullback g.mor prU ⟶ ((baseChangeSite f).obj V).space :=
      Limits.pullback.lift
        (Limits.pullback.fst g.mor prU)
        (Limits.pullback.snd g.mor prU ≫ ((baseChangeSite f).obj U).hom)
        (by
          rw [Category.assoc, ← hprU, ← Category.assoc,
            ← Limits.pullback.condition (f := g.mor) (g := prU), Category.assoc, g.w])
    have hψ : ψ ≫ ((baseChangeSite f).map g).mor = Limits.pullback.snd g.mor prU := by
      apply Limits.pullback.hom_ext
      · change (ψ ≫ ((baseChangeSite f).map g).mor) ≫ prU = Limits.pullback.snd g.mor prU ≫ prU
        let prV : ((baseChangeSite f).obj V).space ⟶ V.space := Limits.pullback.fst V.hom f
        have hg_pr : ((baseChangeSite f).map g).mor ≫ prU = prV ≫ g.mor :=
          Limits.pullback.lift_fst _ _ _
        rw [Category.assoc, hg_pr, ← Category.assoc]
        exact (Limits.pullback.lift_fst_assoc _ _ _ g.mor).trans Limits.pullback.condition
      · change (ψ ≫ ((baseChangeSite f).map g).mor) ≫ ((baseChangeSite f).obj U).hom = _
        rw [Category.assoc, ((baseChangeSite f).map g).w]
        exact Limits.pullback.lift_snd _ _ _
    refine ⟨(baseChangeSite f).obj V, (baseChangeSite f).map g,
      ⟨V, g, 𝟙 _, hg, (Category.id_comp _).symm⟩, homPointMap ψ r, ?_⟩
    rw [← Function.comp_apply (f := homPointMap _), ← homPointMap_comp, hψ, hr₂]

/-- `baseChangeSite f` preserves 1-hypercovers between small étale Grothendieck topologies. -/
scoped instance instPreservesOneHypercoversBaseChangeSite {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    Functor.PreservesOneHypercovers.{u + 1} (baseChangeSite f)
      (etaleSiteTopology X) (etaleSiteTopology Y) :=
  Functor.PreservesOneHypercovers.of_coverPreserving (coverPreserving_baseChangeSite f)

/-- `baseChangeSite f` is continuous with respect to the small étale Grothendieck topologies. -/
scoped instance instIsContinuousBaseChangeSite {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    Functor.IsContinuous (baseChangeSite f) (etaleSiteTopology X) (etaleSiteTopology Y) :=
  Functor.isContinuous_of_preservesOneHypercovers.{u + 1} (baseChangeSite f)
    (etaleSiteTopology X) (etaleSiteTopology Y)

end SmallEtaleSite

/-! ### 3. Global functions and the structure sheaf on `EtaleSite X` -/

section StructureSheaf

/-- Global regular functions `Γ(W, 𝒪_W)` on an algebraic space `W : AlgSpace.{u}`, defined as
natural families `(T : Scheme.{u}) → W(T) → Γ(T, ⊤)` (Stacks Tag 03DU). -/
@[ext]
structure GlobalSections (W : AlgSpace.{u}) : Type (u + 1) where
  /-- Evaluation on `T`-points of `W`. -/
  val : ∀ (T : Scheme.{u}), W.obj.obj (op T) → Γ(T, ⊤)
  /-- Naturality along scheme morphisms `φ : T₂ ⟶ T₁`. -/
  property : ∀ ⦃T₁ T₂ : Scheme.{u}⦄ (φ : T₂ ⟶ T₁) (w : W.obj.obj (op T₁)),
    val T₂ (W.obj.map φ.op w) = φ.appTop.hom (val T₁ w)

/-- Pointwise commutative ring structure on `GlobalSections W`. -/
scoped instance instCommRingGlobalSections (W : AlgSpace.{u}) : CommRing (GlobalSections W) where
  zero := ⟨fun _ _ ↦ 0, fun _ _ φ _ ↦ by simp⟩
  one := ⟨fun _ _ ↦ 1, fun _ _ φ _ ↦ by simp⟩
  add a b := ⟨fun T w ↦ a.val T w + b.val T w, fun _ _ φ w ↦ by
    simp [a.property φ w, b.property φ w]⟩
  neg a := ⟨fun T w ↦ -a.val T w, fun _ _ φ w ↦ by simp [a.property φ w]⟩
  sub a b := ⟨fun T w ↦ a.val T w - b.val T w, fun _ _ φ w ↦ by
    simp [a.property φ w, b.property φ w]⟩
  mul a b := ⟨fun T w ↦ a.val T w * b.val T w, fun _ _ φ w ↦ by
    simp [a.property φ w, b.property φ w]⟩
  nsmul n a := ⟨fun T w ↦ n • a.val T w, fun _ _ φ w ↦ by simp [a.property φ w]⟩
  zsmul n a := ⟨fun T w ↦ n • a.val T w, fun _ _ φ w ↦ by simp [a.property φ w]⟩
  npow n a := ⟨fun T w ↦ a.val T w ^ n, fun _ _ φ w ↦ by simp [a.property φ w]⟩
  natCast n := ⟨fun _ _ ↦ n, fun _ _ φ _ ↦ by simp⟩
  intCast n := ⟨fun _ _ ↦ n, fun _ _ φ _ ↦ by simp⟩
  add_assoc a b c := by ext T w; exact add_assoc (a.val T w) (b.val T w) (c.val T w)
  zero_add a := by ext T w; exact zero_add (a.val T w)
  add_zero a := by ext T w; exact add_zero (a.val T w)
  nsmul_zero a := by ext T w; exact zero_smul ℕ (a.val T w)
  nsmul_succ n a := by ext T w; exact succ_nsmul (a.val T w) n
  sub_eq_add_neg a b := by ext T w; exact sub_eq_add_neg (a.val T w) (b.val T w)
  zsmul_zero' a := by ext T w; exact zero_smul ℤ (a.val T w)
  zsmul_succ' n a := by ext T w; exact SubNegMonoid.zsmul_succ' n (a.val T w)
  zsmul_neg' n a := by ext T w; exact SubNegMonoid.zsmul_neg' n (a.val T w)
  neg_add_cancel a := by ext T w; exact neg_add_cancel (a.val T w)
  add_comm a b := by ext T w; exact add_comm (a.val T w) (b.val T w)
  mul_assoc a b c := by ext T w; exact mul_assoc (a.val T w) (b.val T w) (c.val T w)
  one_mul a := by ext T w; exact one_mul (a.val T w)
  mul_one a := by ext T w; exact mul_one (a.val T w)
  npow_zero a := by ext T w; exact pow_zero (a.val T w)
  npow_succ n a := by ext T w; exact pow_succ (a.val T w) n
  left_distrib a b c := by ext T w; exact mul_add (a.val T w) (b.val T w) (c.val T w)
  right_distrib a b c := by ext T w; exact add_mul (a.val T w) (b.val T w) (c.val T w)
  zero_mul a := by ext T w; exact zero_mul (a.val T w)
  mul_zero a := by ext T w; exact mul_zero (a.val T w)
  mul_comm a b := by ext T w; exact mul_comm (a.val T w) (b.val T w)
  natCast_zero := by ext T _; exact Nat.cast_zero
  natCast_succ n := by ext T _; exact Nat.cast_succ n
  intCast_ofNat n := by ext T _; exact Int.cast_natCast n
  intCast_negSucc n := by ext T _; exact Int.cast_negSucc n

@[simp]
private lemma GlobalSections.zero_val {W : AlgSpace.{u}} (T : Scheme.{u})
    (w : W.obj.obj (op T)) : (0 : GlobalSections W).val T w = 0 :=
  rfl

@[simp]
private lemma GlobalSections.one_val {W : AlgSpace.{u}} (T : Scheme.{u})
    (w : W.obj.obj (op T)) : (1 : GlobalSections W).val T w = 1 :=
  rfl

@[simp]
private lemma GlobalSections.add_val {W : AlgSpace.{u}} (a b : GlobalSections W) (T : Scheme.{u})
    (w : W.obj.obj (op T)) : (a + b).val T w = a.val T w + b.val T w :=
  rfl

@[simp]
private lemma GlobalSections.mul_val {W : AlgSpace.{u}} (a b : GlobalSections W) (T : Scheme.{u})
    (w : W.obj.obj (op T)) : (a * b).val T w = a.val T w * b.val T w :=
  rfl

/-- Contravariant ring homomorphism `Γ(W₂, 𝒪_{W₂}) →+* Γ(W₁, 𝒪_{W₁})` induced by a morphism
`g : W₁ ⟶ W₂` of algebraic spaces. -/
def globalSectionsMap {W₁ W₂ : AlgSpace.{u}} (g : W₁ ⟶ W₂) :
    GlobalSections W₂ →+* GlobalSections W₁ where
  toFun s :=
    ⟨fun T w ↦ s.val T (g.hom.app (op T) w), fun T₁ T₂ φ w ↦ by
      have hg : g.hom.app (op T₂) (W₁.obj.map φ.op w) =
          W₂.obj.map φ.op (g.hom.app (op T₁) w) :=
        ConcreteCategory.congr_hom (g.hom.naturality φ.op) w
      dsimp only
      rw [hg]
      exact s.property φ (g.hom.app (op T₁) w)⟩
  map_one' := by ext T w; rfl
  map_mul' _ _ := by ext T w; rfl
  map_zero' := by ext T w; rfl
  map_add' _ _ := by ext T w; rfl

@[simp]
theorem globalSectionsMap_id (W : AlgSpace.{u}) :
    globalSectionsMap (𝟙 W) = RingHom.id (GlobalSections W) := by
  ext s T w
  simp [globalSectionsMap]

@[simp]
theorem globalSectionsMap_comp {W₁ W₂ W₃ : AlgSpace.{u}} (g₁ : W₁ ⟶ W₂) (g₂ : W₂ ⟶ W₃) :
    globalSectionsMap (g₁ ≫ g₂) = (globalSectionsMap g₁).comp (globalSectionsMap g₂) := by
  ext s T w
  simp [globalSectionsMap]

/-- Canonical ring isomorphism `GlobalSections (AlgSpace.ofScheme.obj S) ≃+* Γ(S, ⊤)` for every
scheme `S : Scheme.{u}`, given by the Yoneda lemma. -/
def globalSectionsOfSchemeRingEquiv (S : Scheme.{u}) :
    GlobalSections (AlgSpace.ofScheme.obj S) ≃+* Γ(S, ⊤) where
  toFun s := s.val S (𝟙 S)
  invFun r :=
    ⟨fun _ φ ↦ Scheme.Hom.appTop φ r, fun T₁ _ ψ φ ↦ by
      let φ' : T₁ ⟶ S := φ
      change Scheme.Hom.appTop (ψ ≫ φ') r = Scheme.Hom.appTop ψ (Scheme.Hom.appTop φ' r)
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]⟩
  left_inv s := by
    ext T φ
    have hmap : (AlgSpace.ofScheme.obj S).obj.map φ.op (𝟙 S) = φ := Category.comp_id φ
    simpa [hmap] using (s.property φ (𝟙 S)).symm
  right_inv r := by
    change Scheme.Hom.appTop (𝟙 S) r = r
    rw [Scheme.Hom.id_appTop]
    rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The structure presheaf of commutative rings `U ↦ Γ(U, 𝒪_U)` on `EtaleSite X`. -/
def structurePresheaf (X : AlgSpace.{u}) : (EtaleSite X)ᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj U := CommRingCat.of (GlobalSections U.unop.space)
  map f := CommRingCat.ofHom (globalSectionsMap f.unop.mor)
  map_id U := by
    apply CommRingCat.hom_ext
    exact globalSectionsMap_id U.unop.space
  map_comp f g := by
    apply CommRingCat.hom_ext
    exact globalSectionsMap_comp g.unop.mor f.unop.mor

private lemma exists_etale_scheme_pullback_hit {X : AlgSpace.{u}} {U : EtaleSite X}
    {S : Sieve U} (hS : S ∈ etaleSiteTopology X U) {T : Scheme.{u}}
    (u' : AlgSpace.ofScheme.obj T ⟶ U.space) (t : T) :
    ∃ (Z : Scheme.{u}) (φ : Z ⟶ T) (V : EtaleSite X) (f : V ⟶ U)
      (v : AlgSpace.ofScheme.obj Z ⟶ V.space),
      Etale φ ∧ S f ∧ v ≫ f.mor = AlgSpace.ofScheme.map φ ≫ u' ∧ t ∈ Set.range φ := by
  obtain ⟨V, f, hf, q, hq⟩ := hS (chartPointMap u' t)
  obtain ⟨W₀, b, hb, hEt⟩ := (isEtaleLocalHom_iff f.mor).1 ((isEtaleHom_iff f.mor).1 f.isEtale)
  let uHom : yoneda.obj T ⟶ U.space.obj := u'.hom
  let rU := U.space.property.representableDiagonal.relativelyRepresentable (b ≫ f.mor.hom)
  let Z : Scheme.{u} := rU.pullback uHom
  let φ : Z ⟶ T := rU.snd uHom
  let ψ : Z ⟶ W₀ := rU.fst' uHom
  have hφ_et : Etale φ := hEt.property_snd uHom
  let v : AlgSpace.ofScheme.obj Z ⟶ V.space := ⟨yoneda.map ψ ≫ b⟩
  have hv : v ≫ f.mor = AlgSpace.ofScheme.map φ ≫ u' := by
    apply AlgSpace.toPresheaf.map_injective
    change (yoneda.map ψ ≫ b) ≫ f.mor.hom = yoneda.map φ ≫ uHom
    rw [Category.assoc, rU.map_fst']
    exact rU.w uHom
  refine ⟨Z, φ, V, f, v, hφ_et, hf, hv, ?_⟩
  induction q using Point.ind with
  | h K x =>
    let xHom : yoneda.obj (Spec (.of K)) ⟶ V.space.obj := x.hom
    let rB := hb.relativelyRepresentable
    let Q : Scheme.{u} := rB.pullback xHom
    let pK : Q ⟶ Spec (.of K) := rB.snd xHom
    let pW : Q ⟶ W₀ := rB.fst' xHom
    have hpK_surj : Surjective pK := hb.surjective_snd xHom
    obtain ⟨q₀, _⟩ := hpK_surj.surj (IsLocalRing.closedPoint K)
    let K' : CommRingCat.{u} := Q.residueField q₀
    let jQ : Spec K' ⟶ Q := Q.fromSpecResidueField q₀
    have hrelQ : mkPoint K x = mkPoint K' (AlgSpace.ofScheme.map (jQ ≫ pW) ≫ ⟨b⟩) := by
      have hpt : mkPoint K x = homPointMap x (schemeToPoint (Spec (.of K)) (pK q₀)) := by
        let e := (Spec (.of K)).SpecToEquivOfField K (𝟙 (Spec (.of K)))
        have he1 : pK q₀ = e.1 := Subsingleton.elim _ _
        have he2 : Spec.map e.2 ≫ (Spec (.of K)).fromSpecResidueField e.1 =
            𝟙 (Spec (.of K)) :=
          ((Spec (.of K)).SpecToEquivOfField K).symm_apply_apply _
        rw [he1, schemeToPoint_eq, homPointMap_mkPoint, mkPoint_eq_iff]
        refine ⟨K, inferInstance, 𝟙 (CommRingCat.of K), e.2, ?_⟩
        rw [_root_.AlgebraicGeometry.Spec.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
          ← CategoryTheory.Functor.map_comp_assoc, he2, CategoryTheory.Functor.map_id,
          Category.id_comp]
      have hcommB : AlgSpace.ofScheme.map pK ≫ x = AlgSpace.ofScheme.map pW ≫ ⟨b⟩ := by
        apply AlgSpace.toPresheaf.map_injective
        change yoneda.map pK ≫ xHom = yoneda.map pW ≫ b
        rw [rB.map_fst']
        exact (rB.w xHom).symm
      rw [hpt, ← homPointMap_ofScheme_apply pK q₀, ← Function.comp_apply (f := homPointMap _),
        ← homPointMap_comp, hcommB, homPointMap_comp, Function.comp_apply, schemeToPoint_eq,
        homPointMap_mkPoint, homPointMap_mkPoint]
      rfl
    rw [hrelQ, homPointMap_mkPoint, chartPointMap_eq, mkPoint_eq_iff] at hq
    obtain ⟨L, hL, i₁, i₂, heqL⟩ := hq
    let _ : Field L := hL
    have hyon : yoneda.map (Spec.map i₁ ≫ (jQ ≫ pW)) ≫ (b ≫ f.mor.hom) =
        yoneda.map (Spec.map i₂ ≫ T.fromSpecResidueField t) ≫ uHom := by
      have h0 : (yoneda.map (Spec.map i₁) ≫ (yoneda.map (jQ ≫ pW) ≫ b) ≫ f.mor.hom) =
          yoneda.map (Spec.map i₂) ≫ yoneda.map (T.fromSpecResidueField t) ≫ uHom :=
        congrArg (fun m ↦ m.hom) heqL
      simpa only [yoneda.map_comp, Category.assoc] using h0
    let zL : Spec (.of L) ⟶ Z :=
      rU.lift' (Spec.map i₁ ≫ (jQ ≫ pW)) (Spec.map i₂ ≫ T.fromSpecResidueField t) hyon
    have hzφ : zL ≫ φ = Spec.map i₂ ≫ T.fromSpecResidueField t :=
      Functor.relativelyRepresentable.lift'_snd _ _ _ _
    let ptL : Spec (.of L) := IsLocalRing.closedPoint L
    refine ⟨zL ptL, ?_⟩
    have heval := congrArg (fun m : Spec (.of L) ⟶ T ↦ m ptL) hzφ
    simp only [Scheme.Hom.comp_apply] at heval
    exact heval.trans (Scheme.fromSpecResidueField_apply t ((Spec.map i₂) ptL))

/-- The structure presheaf `structurePresheaf X` is a sheaf for `etaleSiteTopology X`
(Stacks Tag 03LW). -/
theorem isSheaf_structurePresheaf (X : AlgSpace.{u}) :
    Presheaf.IsSheaf (etaleSiteTopology X) (structurePresheaf X) := by
  refine ((Presheaf.isSheaf_iff_isSheaf_forget (etaleSiteTopology X) (structurePresheaf X)
    (CategoryTheory.forget CommRingCat.{u + 1})).trans
    (CategoryTheory.isSheaf_iff_isSheaf_of_type (etaleSiteTopology X) _)).2 ?_
  intro U S hS x hx
  have : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget CommRingCat.{u}) :=
    inferInstance
  have hΓ : Presieve.IsSheaf Scheme.fppfTopology
      (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u}) :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).1 <|
      Presheaf.isSheaf_comp_of_isSheaf Scheme.fppfTopology Scheme.Γ.{u}
        (CategoryTheory.forget CommRingCat.{u}) Scheme.fppfTopology.isSheaf_Γ
  let factorSieve {T : Scheme.{u}} (u' : AlgSpace.ofScheme.obj T ⟶ U.space) : Sieve T :=
    { arrows := fun Z φ ↦ ∃ (V : EtaleSite X) (f : V ⟶ U) (_ : S f)
        (v : AlgSpace.ofScheme.obj Z ⟶ V.space), v ≫ f.mor = AlgSpace.ofScheme.map φ ≫ u'
      downward_closed := by
        rintro Z Z' φ ⟨V, f, hf, v, hv⟩ ψ
        exact ⟨V, f, hf, AlgSpace.ofScheme.map ψ ≫ v,
          by rw [Category.assoc, hv, CategoryTheory.Functor.map_comp, Category.assoc]⟩ }
  have hFactorMem {T : Scheme.{u}} (u' : AlgSpace.ofScheme.obj T ⟶ U.space) :
      factorSieve u' ∈ Scheme.fppfTopology T := by
    choose Z φ V f v hEt hf hv ht using exists_etale_scheme_pullback_hit hS u'
    have hcov : Presieve.ofArrows Z φ ∈ Scheme.fppfPrecoverage T := by
      rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
      exact ⟨fun t ↦ ⟨t, ht t⟩, fun t ↦ by have := hEt t; exact ⟨inferInstance, inferInstance⟩⟩
    have hmem : Sieve.ofArrows Z φ ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck hcov
    refine Scheme.fppfTopology.superset_covering ?_ hmem
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨t⟩
    exact ⟨V t, f t, hf t, v t, hv t⟩
  have hWellDef {T Z : Scheme.{u}} {u' : AlgSpace.ofScheme.obj T ⟶ U.space} {φ : Z ⟶ T}
      {V₁ V₂ : EtaleSite X} {f₁ : V₁ ⟶ U} {f₂ : V₂ ⟶ U} (hf₁ : S f₁) (hf₂ : S f₂)
      {v₁ : AlgSpace.ofScheme.obj Z ⟶ V₁.space} {v₂ : AlgSpace.ofScheme.obj Z ⟶ V₂.space}
      (hv₁ : v₁ ≫ f₁.mor = AlgSpace.ofScheme.map φ ≫ u')
      (hv₂ : v₂ ≫ f₂.mor = AlgSpace.ofScheme.map φ ≫ u') :
      (x f₁ hf₁).val Z (AlgSpace.homFromSchemeEquiv Z V₁.space v₁) =
        (x f₂ hf₂).val Z (AlgSpace.homFromSchemeEquiv Z V₂.space v₂) := by
    let P := EtaleSite.pullbackObj f₁ f₂
    let w : AlgSpace.ofScheme.obj Z ⟶ P.space :=
      Limits.pullback.lift v₁ v₂ (hv₁.trans hv₂.symm)
    have hcompat : (structurePresheaf X ⋙ CategoryTheory.forget CommRingCat.{u + 1}).map
          (EtaleSite.pullbackFst f₁ f₂).op (x f₁ hf₁) =
        (structurePresheaf X ⋙ CategoryTheory.forget CommRingCat.{u + 1}).map
          (EtaleSite.pullbackSnd f₁ f₂).op (x f₂ hf₂) :=
      hx (EtaleSite.pullbackFst f₁ f₂) (EtaleSite.pullbackSnd f₁ f₂) hf₁ hf₂
        (EtaleSite.pullback_condition f₁ f₂)
    have heval := congrArg
      (fun s : GlobalSections P.space ↦ s.val Z (AlgSpace.homFromSchemeEquiv Z P.space w))
      hcompat
    have hlhs : (globalSectionsMap (EtaleSite.pullbackFst f₁ f₂).mor (x f₁ hf₁)).val Z
          (AlgSpace.homFromSchemeEquiv Z P.space w) =
        (x f₁ hf₁).val Z (AlgSpace.homFromSchemeEquiv Z V₁.space v₁) := by
      change (x f₁ hf₁).val Z ((EtaleSite.pullbackFst f₁ f₂).mor.hom.app (op Z)
          (AlgSpace.homFromSchemeEquiv Z P.space w)) = _
      rw [← AlgSpace.homFromSchemeEquiv_postcomp]
      have hvw : w ≫ (EtaleSite.pullbackFst f₁ f₂).mor = v₁ := Limits.pullback.lift_fst _ _ _
      rw [hvw]
    have hrhs : (globalSectionsMap (EtaleSite.pullbackSnd f₁ f₂).mor (x f₂ hf₂)).val Z
          (AlgSpace.homFromSchemeEquiv Z P.space w) =
        (x f₂ hf₂).val Z (AlgSpace.homFromSchemeEquiv Z V₂.space v₂) := by
      change (x f₂ hf₂).val Z ((EtaleSite.pullbackSnd f₁ f₂).mor.hom.app (op Z)
          (AlgSpace.homFromSchemeEquiv Z P.space w)) = _
      rw [← AlgSpace.homFromSchemeEquiv_postcomp]
      have hvw : w ≫ (EtaleSite.pullbackSnd f₁ f₂).mor = v₂ := Limits.pullback.lift_snd _ _ _
      rw [hvw]
    exact hlhs.symm.trans (heval.trans hrhs)
  let locFam {T : Scheme.{u}} (u' : AlgSpace.ofScheme.obj T ⟶ U.space) :
      Presieve.FamilyOfElements (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u})
        (factorSieve u').arrows :=
    fun Z _ hφ ↦
      (x hφ.choose_spec.choose hφ.choose_spec.choose_spec.choose).val Z
        (AlgSpace.homFromSchemeEquiv Z hφ.choose.space
          hφ.choose_spec.choose_spec.choose_spec.choose)
  have hLocCompat {T : Scheme.{u}} (u' : AlgSpace.ofScheme.obj T ⟶ U.space) :
      (locFam u').Compatible := by
    intro Z₁ Z₂ Z₀ g₁ g₂ φ₁ φ₂ hφ₁ hφ₂ hcomm
    rcases hφ₁ with ⟨V₁, f₁, hf₁, v₁, hv₁⟩
    rcases hφ₂ with ⟨V₂, f₂, hf₂, v₂, hv₂⟩
    let mem₁ : (factorSieve u').arrows φ₁ := ⟨V₁, f₁, hf₁, v₁, hv₁⟩
    let mem₂ : (factorSieve u').arrows φ₂ := ⟨V₂, f₂, hf₂, v₂, hv₂⟩
    have heq₁ : locFam u' φ₁ mem₁ =
        (x f₁ hf₁).val Z₁ (AlgSpace.homFromSchemeEquiv Z₁ V₁.space v₁) :=
      hWellDef mem₁.choose_spec.choose_spec.choose hf₁
        mem₁.choose_spec.choose_spec.choose_spec.choose_spec hv₁
    have heq₂ : locFam u' φ₂ mem₂ =
        (x f₂ hf₂).val Z₂ (AlgSpace.homFromSchemeEquiv Z₂ V₂.space v₂) :=
      hWellDef mem₂.choose_spec.choose_spec.choose hf₂
        mem₂.choose_spec.choose_spec.choose_spec.choose_spec hv₂
    rw [heq₁, heq₂]
    change g₁.appTop.hom ((x f₁ hf₁).val Z₁ (AlgSpace.homFromSchemeEquiv Z₁ V₁.space v₁)) =
      g₂.appTop.hom ((x f₂ hf₂).val Z₂ (AlgSpace.homFromSchemeEquiv Z₂ V₂.space v₂))
    rw [← (x f₁ hf₁).property g₁, ← (x f₂ hf₂).property g₂, ← AlgSpace.homFromSchemeEquiv_precomp,
      ← AlgSpace.homFromSchemeEquiv_precomp]
    refine hWellDef (u' := u') (φ := g₁ ≫ φ₁) hf₁ hf₂ ?_ ?_
    · rw [Category.assoc, hv₁, CategoryTheory.Functor.map_comp, Category.assoc]
    · rw [Category.assoc, hv₂, hcomm, CategoryTheory.Functor.map_comp, Category.assoc]
  let glueVal (T : Scheme.{u}) (u₀ : U.space.obj.obj (op T)) : Γ(T, ⊤) :=
    let u' := (AlgSpace.homFromSchemeEquiv T U.space).symm u₀
    (hΓ _ (hFactorMem u')).amalgamate (locFam u') (hLocCompat u')
  have hGlueSpec {T Z : Scheme.{u}} (u' : AlgSpace.ofScheme.obj T ⟶ U.space) (φ : Z ⟶ T)
      {V : EtaleSite X} (f : V ⟶ U) (hf : S f) (v : AlgSpace.ofScheme.obj Z ⟶ V.space)
      (hv : v ≫ f.mor = AlgSpace.ofScheme.map φ ≫ u') :
      (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u}).map φ.op
          (glueVal T (AlgSpace.homFromSchemeEquiv T U.space u')) =
        (x f hf).val Z (AlgSpace.homFromSchemeEquiv Z V.space v) := by
    have hmem : (factorSieve u').arrows φ := ⟨V, f, hf, v, hv⟩
    have hamalg : (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u}).map φ.op
        ((hΓ _ (hFactorMem u')).amalgamate (locFam u') (hLocCompat u')) =
        locFam u' φ hmem :=
      (hΓ _ (hFactorMem u')).valid_glue (hLocCompat u') φ hmem
    dsimp only [glueVal]
    rw [Equiv.symm_apply_apply]
    exact hamalg.trans (hWellDef hmem.choose_spec.choose_spec.choose hf
      hmem.choose_spec.choose_spec.choose_spec.choose_spec hv)
  let s : GlobalSections U.space :=
    ⟨fun T u₀ ↦ glueVal T u₀, fun T₁ T₂ ψ u₀ ↦ by
      let u₁ := (AlgSpace.homFromSchemeEquiv T₁ U.space).symm u₀
      let u₂ := AlgSpace.ofScheme.map ψ ≫ u₁
      have hrew : U.space.obj.map ψ.op u₀ = AlgSpace.homFromSchemeEquiv T₂ U.space u₂ := by
        dsimp only [u₂]
        rw [AlgSpace.homFromSchemeEquiv_precomp, Equiv.apply_symm_apply]
      dsimp only
      rw [hrew]
      apply (hΓ _ (hFactorMem u₂)).isSeparatedFor.ext
      intro Z φ ⟨V, f, hf, v, hv⟩
      have h1 := hGlueSpec u₂ φ f hf v hv
      have h2 := hGlueSpec u₁ (φ ≫ ψ) f hf v
        (by dsimp only [u₂] at hv; rw [hv, CategoryTheory.Functor.map_comp, Category.assoc])
      have hu₁ : AlgSpace.homFromSchemeEquiv T₁ U.space u₁ = u₀ := Equiv.apply_symm_apply _ u₀
      rw [hu₁, op_comp, CategoryTheory.Functor.map_comp] at h2
      rw [h1]
      exact h2.symm⟩
  refine ⟨s, ?_, ?_⟩
  · intro V f hf
    apply GlobalSections.ext
    funext Z v₀
    let v := (AlgSpace.homFromSchemeEquiv Z V.space).symm v₀
    have hv₀ : AlgSpace.homFromSchemeEquiv Z V.space v = v₀ := Equiv.apply_symm_apply _ v₀
    have hspec := hGlueSpec (v ≫ f.mor) (𝟙 Z) f hf v
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
    have hid : (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u}).map (𝟙 Z).op
        (glueVal Z (AlgSpace.homFromSchemeEquiv Z U.space (v ≫ f.mor))) =
        glueVal Z (AlgSpace.homFromSchemeEquiv Z U.space (v ≫ f.mor)) := by
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [hid, hv₀] at hspec
    have hcomp : AlgSpace.homFromSchemeEquiv Z U.space (v ≫ f.mor) =
        f.mor.hom.app (op Z) v₀ := by
      rw [AlgSpace.homFromSchemeEquiv_postcomp, hv₀]
    change glueVal Z (f.mor.hom.app (op Z) v₀) = (x f hf).val Z v₀
    rw [← hcomp]
    exact hspec
  · intro s' hs'
    apply GlobalSections.ext
    funext T u₀
    let u' := (AlgSpace.homFromSchemeEquiv T U.space).symm u₀
    have hu₀ : AlgSpace.homFromSchemeEquiv T U.space u' = u₀ := Equiv.apply_symm_apply _ u₀
    apply (hΓ _ (hFactorMem u')).isSeparatedFor.ext
    intro Z φ ⟨V, f, hf, v, hv⟩
    have h1 := hGlueSpec u' φ f hf v hv
    change φ.appTop.hom (s'.val T u₀) =
      (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u}).map φ.op (glueVal T u₀)
    rw [← s'.property φ u₀, ← hu₀, ← AlgSpace.homFromSchemeEquiv_precomp, ← hv,
      AlgSpace.homFromSchemeEquiv_postcomp]
    have hs'eq : (x f hf).val Z (AlgSpace.homFromSchemeEquiv Z V.space v) =
        s'.val Z (f.mor.hom.app (op Z) (AlgSpace.homFromSchemeEquiv Z V.space v)) := by
      have h0 := hs' f hf
      exact (congrArg (fun t : GlobalSections V.space ↦
        t.val Z (AlgSpace.homFromSchemeEquiv Z V.space v)) h0).symm
    exact hs'eq.symm.trans h1.symm

/-- The structure sheaf of commutative rings `𝒪_X` on the small étale site `EtaleSite X`. -/
def commRingCatSheaf (X : AlgSpace.{u}) : Sheaf (etaleSiteTopology X) CommRingCat.{u + 1} :=
  ⟨structurePresheaf X, isSheaf_structurePresheaf X⟩

/-- Canonical ring isomorphism identifying sections of `commRingCatSheaf X` over `U : EtaleSite X`
with `GlobalSections U.space`. -/
def commRingCatSheafObjRingEquiv (X : AlgSpace.{u}) (U : EtaleSite X) :
    ((commRingCatSheaf X).obj.obj (op U) : Type (u + 1)) ≃+* GlobalSections U.space :=
  RingEquiv.refl (GlobalSections U.space)

/-- The structure sheaf of rings `𝒪_X` on `EtaleSite X`. -/
abbrev ringCatSheaf (X : AlgSpace.{u}) : Sheaf (etaleSiteTopology X) RingCat.{u + 1} :=
  TauCeti.SheafOfModules.ringCatSheaf (commRingCatSheaf X)

/-- Functorial morphism of structure sheaves of commutative rings
`𝒪_X ⟶ (baseChangeSite f)_* 𝒪_Y` induced by `f : Y ⟶ X`. -/
def baseChangeCommRingHom {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    commRingCatSheaf X ⟶
      ((baseChangeSite f).sheafPushforwardContinuous CommRingCat.{u + 1}
        (etaleSiteTopology X) (etaleSiteTopology Y)).obj (commRingCatSheaf Y) where
  hom :=
    { app := fun U ↦ CommRingCat.ofHom (globalSectionsMap
        (show ((baseChangeSite f).obj U.unop).space ⟶ U.unop.space from
          Limits.pullback.fst U.unop.hom f))
      naturality := fun U₁ U₂ g ↦ by
        apply CommRingCat.hom_ext
        ext s
        apply GlobalSections.ext
        funext T w
        let pr₁ : ((baseChangeSite f).obj U₁.unop).space ⟶ U₁.unop.space :=
          Limits.pullback.fst U₁.unop.hom f
        let pr₂ : ((baseChangeSite f).obj U₂.unop).space ⟶ U₂.unop.space :=
          Limits.pullback.fst U₂.unop.hom f
        have hfst : ((baseChangeSite f).map g.unop).mor ≫ pr₁ = pr₂ ≫ g.unop.mor := by
          dsimp only [baseChangeSite, pr₁, pr₂]
          exact Limits.pullback.lift_fst _ _ _
        dsimp only [commRingCatSheaf, structurePresheaf, Functor.sheafPushforwardContinuous,
          CommRingCat.comp_apply, CommRingCat.hom_ofHom, globalSectionsMap, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk]
        change s.val T ((pr₂ ≫ g.unop.mor).hom.app (op T) w) =
          s.val T ((((baseChangeSite f).map g.unop).mor ≫ pr₁).hom.app (op T) w)
        rw [hfst] }

/-- Functorial morphism of structure sheaves of rings `𝒪_X ⟶ (baseChangeSite f)_* 𝒪_Y` induced by
`f : Y ⟶ X`. -/
def baseChangeRingHom {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    ringCatSheaf X ⟶
      ((baseChangeSite f).sheafPushforwardContinuous RingCat.{u + 1}
        (etaleSiteTopology X) (etaleSiteTopology Y)).obj (ringCatSheaf Y) where
  hom := Functor.whiskerRight (baseChangeCommRingHom f).hom
    (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})

end StructureSheaf

/-! ### 4. Module sheaves `Modules X`, functoriality, and local finiteness -/

section ModuleSheaves

/-- The symmetric monoidal closed Grothendieck abelian category `Mod(X)` of `𝒪_X`-modules on the
small étale site `EtaleSite X` (Stacks Tag 03LT). -/
abbrev Modules (X : AlgSpace.{u}) : Type (u + 2) :=
  SheafOfModules.{u + 1} (ringCatSheaf X)

/-- Scoped monoidal category structure on `Modules X`. -/
scoped instance instMonoidalCategoryModules (X : AlgSpace.{u}) : MonoidalCategory (Modules X) :=
  TauCeti.SheafOfModules.monoidalCategory (commRingCatSheaf X)

/-- Scoped symmetric monoidal structure on `Modules X`. -/
scoped instance instSymmetricCategoryModules (X : AlgSpace.{u}) : SymmetricCategory (Modules X) :=
  TauCeti.SheafOfModules.symmetricCategory (commRingCatSheaf X)

/-- Scoped closed monoidal structure on `Modules X`. -/
scoped instance instMonoidalClosedModules (X : AlgSpace.{u}) : MonoidalClosed (Modules X) :=
  TauCeti.SheafOfModules.monoidalClosed (commRingCatSheaf X)

/-- Scoped additive tensor product structure on `Modules X`. -/
scoped instance instMonoidalPreadditiveModules (X : AlgSpace.{u}) :
    MonoidalPreadditive (Modules X) :=
  TauCeti.SheafOfModules.monoidalPreadditive (commRingCatSheaf X)

/-- The structure module `𝒪_X ∈ Mod(X)` (the monoidal unit). -/
abbrev structureModule (X : AlgSpace.{u}) : Modules X :=
  SheafOfModules.unit (ringCatSheaf X)

/-- Direct image functor `f_* : Mod(Y) ⥤ Mod(X)` along `f : Y ⟶ X`. -/
def modulePushforward {Y X : AlgSpace.{u}} (f : Y ⟶ X) : Modules Y ⥤ Modules X :=
  SheafOfModules.pushforward.{u + 1} (baseChangeRingHom f)

/-- Canonical natural isomorphism `baseChangeSite (𝟙 X) ≅ 𝟭 (EtaleSite X)` induced by first
projections `U ×_X X ⟶ U`. -/
def baseChangeSiteIdIso (X : AlgSpace.{u}) :
    baseChangeSite (𝟙 X) ≅ 𝟭 (EtaleSite X) :=
  NatIso.ofComponents
    (fun U ↦
      let pr : Limits.pullback U.hom (𝟙 X) ⟶ U.space := Limits.pullback.fst U.hom (𝟙 X)
      let sec : U.space ⟶ Limits.pullback U.hom (𝟙 X) :=
        Limits.pullback.lift (𝟙 U.space) U.hom (by simp)
      have h_pr_w : pr ≫ U.hom = Limits.pullback.snd U.hom (𝟙 X) :=
        (Limits.pullback.condition (f := U.hom) (g := 𝟙 X)).trans (Category.comp_id _)
      have h_pr_sec : pr ≫ sec = 𝟙 (Limits.pullback U.hom (𝟙 X)) := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
          exact h_pr_w
      have h_sec_pr : sec ≫ pr = 𝟙 U.space := Limits.pullback.lift_fst _ _ _
      { hom := EtaleSite.Hom.mk pr h_pr_w
        inv := EtaleSite.Hom.mk sec (Limits.pullback.lift_snd _ _ _)
        hom_inv_id := EtaleSite.hom_ext h_pr_sec
        inv_hom_id := EtaleSite.hom_ext h_sec_pr })
    (fun {U₁ U₂} g ↦
      have h_nat :
          Limits.pullback.map U₁.hom (𝟙 X) U₂.hom (𝟙 X) g.mor (𝟙 X) (𝟙 X)
            (by rw [Category.comp_id, g.w]) (Category.comp_id _) ≫
            Limits.pullback.fst U₂.hom (𝟙 X) =
          Limits.pullback.fst U₁.hom (𝟙 X) ≫ g.mor :=
        Limits.pullback.lift_fst _ _ _
      EtaleSite.hom_ext h_nat)

private def baseChangeSiteCompCancelIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) (g : X ⟶ Y)
    (hgf : g ≫ f = 𝟙 X) :
    𝟭 (EtaleSite X) ≅ baseChangeSite f ⋙ baseChangeSite g :=
  NatIso.ofComponents
    (fun U ↦
      let p₁ : Limits.pullback U.hom f ⟶ U.space := Limits.pullback.fst U.hom f
      let q₁ : Limits.pullback U.hom f ⟶ Y := Limits.pullback.snd U.hom f
      let p₂ : Limits.pullback q₁ g ⟶ Limits.pullback U.hom f := Limits.pullback.fst q₁ g
      let q₂ : Limits.pullback q₁ g ⟶ X := Limits.pullback.snd q₁ g
      let s₁ : U.space ⟶ Limits.pullback U.hom f :=
        Limits.pullback.lift (𝟙 U.space) (U.hom ≫ g) (by simp [Category.assoc, hgf])
      have hs₁_snd : s₁ ≫ q₁ = U.hom ≫ g := Limits.pullback.lift_snd _ _ _
      let s₂ : U.space ⟶ Limits.pullback q₁ g := Limits.pullback.lift s₁ U.hom hs₁_snd
      have hret_w : (p₂ ≫ p₁) ≫ U.hom = q₂ := by
        rw [Category.assoc, Limits.pullback.condition (f := U.hom) (g := f),
          ← Category.assoc, Limits.pullback.condition (f := q₁) (g := g),
          Category.assoc, hgf, Category.comp_id]
      have h_hom_inv : s₂ ≫ (p₂ ≫ p₁) = 𝟙 U.space := by
        rw [← Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
      have h_inv_hom : (p₂ ≫ p₁) ≫ s₂ = 𝟙 (Limits.pullback q₁ g) := by
        apply Limits.pullback.hom_ext
        · apply Limits.pullback.hom_ext
          · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst_assoc,
              Limits.pullback.lift_fst, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst_assoc,
              Limits.pullback.lift_snd, Category.id_comp,
              ← Category.assoc (p₂ ≫ p₁), hret_w]
            exact (Limits.pullback.condition (f := q₁) (g := g)).symm
        · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
          exact hret_w
      { hom := EtaleSite.Hom.mk s₂ (Limits.pullback.lift_snd _ _ _)
        inv := EtaleSite.Hom.mk (p₂ ≫ p₁) hret_w
        hom_inv_id := EtaleSite.hom_ext h_hom_inv
        inv_hom_id := EtaleSite.hom_ext h_inv_hom })
    (fun {U₁ U₂} h ↦
      let q₁ : Limits.pullback U₁.hom f ⟶ Y := Limits.pullback.snd U₁.hom f
      let q₂ : Limits.pullback U₂.hom f ⟶ Y := Limits.pullback.snd U₂.hom f
      let s₁ : U₁.space ⟶ Limits.pullback U₁.hom f :=
        Limits.pullback.lift (𝟙 U₁.space) (U₁.hom ≫ g) (by simp [Category.assoc, hgf])
      let s₂ : U₂.space ⟶ Limits.pullback U₂.hom f :=
        Limits.pullback.lift (𝟙 U₂.space) (U₂.hom ≫ g) (by simp [Category.assoc, hgf])
      let m₁ : Limits.pullback U₁.hom f ⟶ Limits.pullback U₂.hom f :=
        Limits.pullback.map U₁.hom f U₂.hom f h.mor (𝟙 Y) (𝟙 X)
          (by rw [Category.comp_id, h.w]) (by rw [Category.id_comp, Category.comp_id])
      let m₂ : Limits.pullback q₁ g ⟶ Limits.pullback q₂ g :=
        Limits.pullback.map q₁ g q₂ g m₁ (𝟙 X) (𝟙 Y)
          (by rw [Category.comp_id, Limits.pullback.lift_snd, Category.comp_id])
          (by rw [Category.id_comp, Category.comp_id])
      have hm₂_fst : m₂ ≫ Limits.pullback.fst q₂ g = Limits.pullback.fst q₁ g ≫ m₁ :=
        Limits.pullback.lift_fst _ _ _
      have hm₂_snd : m₂ ≫ Limits.pullback.snd q₂ g = Limits.pullback.snd q₁ g :=
        (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have hm₁_fst : m₁ ≫ Limits.pullback.fst U₂.hom f = Limits.pullback.fst U₁.hom f ≫ h.mor :=
        Limits.pullback.lift_fst _ _ _
      have hm₁_snd : m₁ ≫ q₂ = q₁ :=
        (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have hs₁_fst : s₁ ≫ Limits.pullback.fst U₁.hom f = 𝟙 U₁.space :=
        Limits.pullback.lift_fst _ _ _
      have hs₁_snd : s₁ ≫ q₁ = U₁.hom ≫ g :=
        Limits.pullback.lift_snd _ _ _
      have hs₂_fst : s₂ ≫ Limits.pullback.fst U₂.hom f = 𝟙 U₂.space :=
        Limits.pullback.lift_fst _ _ _
      have hs₂_snd : s₂ ≫ q₂ = U₂.hom ≫ g :=
        Limits.pullback.lift_snd _ _ _
      have hl_fst :
          (Limits.pullback.lift s₁ U₁.hom hs₁_snd ≫ m₂) ≫ Limits.pullback.fst q₂ g =
            s₁ ≫ m₁ := by
        rw [Category.assoc, hm₂_fst, ← Category.assoc, Limits.pullback.lift_fst]
      have h_nat :
          h.mor ≫ Limits.pullback.lift s₂ U₂.hom hs₂_snd =
            Limits.pullback.lift s₁ U₁.hom hs₁_snd ≫ m₂ := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst, hl_fst]
          apply Limits.pullback.hom_ext
          · rw [Category.assoc, hs₂_fst, Category.comp_id, Category.assoc, hm₁_fst,
              ← Category.assoc, hs₁_fst, Category.id_comp]
          · rw [Category.assoc, hs₂_snd, Category.assoc, hm₁_snd, hs₁_snd,
              ← Category.assoc, h.w]
        · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, hm₂_snd,
            Limits.pullback.lift_snd, h.w]
      EtaleSite.hom_ext h_nat)

/-- Every isomorphism `f : Y ⟶ X` of algebraic spaces induces an equivalence of small étale sites
`EtaleSite X ≌ EtaleSite Y` with functor `baseChangeSite f` and inverse `baseChangeSite (inv f)`. -/
def baseChangeSiteEquivalenceOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    EtaleSite X ≌ EtaleSite Y where
  functor := baseChangeSite f
  inverse := baseChangeSite (inv f)
  unitIso := baseChangeSiteCompCancelIso f (inv f) (IsIso.inv_hom_id f)
  counitIso := (baseChangeSiteCompCancelIso (inv f) f (IsIso.hom_inv_id f)).symm
  functor_unitIso_comp U :=
    let q₁ : Limits.pullback U.hom f ⟶ Y := Limits.pullback.snd U.hom f
    let q₂ : Limits.pullback q₁ (inv f) ⟶ X := Limits.pullback.snd q₁ (inv f)
    let s₁ : U.space ⟶ Limits.pullback U.hom f :=
      Limits.pullback.lift (𝟙 U.space) (U.hom ≫ inv f) (by simp)
    let s₂ : U.space ⟶ Limits.pullback q₁ (inv f) :=
      Limits.pullback.lift s₁ U.hom (Limits.pullback.lift_snd _ _ _)
    let m : Limits.pullback U.hom f ⟶ Limits.pullback q₂ f :=
      Limits.pullback.map U.hom f q₂ f s₂ (𝟙 Y) (𝟙 X)
        (by rw [Category.comp_id, Limits.pullback.lift_snd])
        (by rw [Category.id_comp, Category.comp_id])
    have h_tri :
        m ≫ (Limits.pullback.fst q₂ f ≫ Limits.pullback.fst q₁ (inv f)) =
          𝟙 (Limits.pullback U.hom f) := by
      have hm_fst : m ≫ Limits.pullback.fst q₂ f = Limits.pullback.fst U.hom f ≫ s₂ :=
        Limits.pullback.lift_fst _ _ _
      have hs₂_fst : s₂ ≫ Limits.pullback.fst q₁ (inv f) = s₁ :=
        Limits.pullback.lift_fst _ _ _
      rw [← Category.assoc, hm_fst, Category.assoc, hs₂_fst]
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp, ← Category.assoc,
          Limits.pullback.condition (f := U.hom) (g := f), Category.assoc, IsIso.hom_inv_id,
          Category.comp_id]
    EtaleSite.hom_ext h_tri

/-- Canonical natural isomorphism `modulePushforward (𝟙 X) ≅ 𝟭 (Modules X)`. -/
def modulePushforwardIdIso (X : AlgSpace.{u}) :
    modulePushforward (𝟙 X) ≅ 𝟭 (Modules X) := by
  let idHom : ringCatSheaf X ⟶
      ((𝟭 (EtaleSite X)).sheafPushforwardContinuous RingCat.{u + 1}
        (etaleSiteTopology X) (etaleSiteTopology X)).obj (ringCatSheaf X) :=
    𝟙 (ringCatSheaf X)
  refine SheafOfModules.pushforwardCongr₂ (ψ := idHom)
      (baseChangeRingHom (𝟙 X)) (baseChangeSiteIdIso X).symm ?_ ≪≫
    SheafOfModules.pushforwardId (ringCatSheaf X)
  ext U : 3
  apply RingCat.hom_ext
  ext s
  apply GlobalSections.ext
  funext T w
  dsimp only [idHom, baseChangeRingHom, baseChangeCommRingHom, baseChangeSiteIdIso,
    Iso.symm_hom, NatIso.ofComponents_inv_app, commRingCatSheaf, structurePresheaf,
    Functor.sheafPushforwardContinuousNatTrans, RingCat.comp_apply,
    RingCat.id_apply, Functor.whiskerRight_app]
  change s.val T ((Limits.pullback.lift (𝟙 U.unop.space) U.unop.hom _ ≫
      Limits.pullback.fst U.unop.hom (𝟙 X)).hom.app (op T) w) = s.val T w
  rw [Limits.pullback.lift_fst]
  rfl

private instance instIsContinuousBaseChangeEquivFunctor {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    [IsIso f] :
    (baseChangeSiteEquivalenceOfIsIso f).functor.IsContinuous
      (etaleSiteTopology X) (etaleSiteTopology Y) :=
  inferInstanceAs ((baseChangeSite f).IsContinuous (etaleSiteTopology X) (etaleSiteTopology Y))

private instance instIsContinuousBaseChangeEquivInverse {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    [IsIso f] :
    (baseChangeSiteEquivalenceOfIsIso f).inverse.IsContinuous
      (etaleSiteTopology Y) (etaleSiteTopology X) :=
  inferInstanceAs ((baseChangeSite (inv f)).IsContinuous
    (etaleSiteTopology Y) (etaleSiteTopology X))

private lemma baseChangeRingHom_equiv_H₁ {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    Functor.whiskerRight (NatTrans.op (baseChangeSiteEquivalenceOfIsIso f).counit)
      (ringCatSheaf Y).obj =
    (baseChangeRingHom (inv f)).hom ≫
      (baseChangeSiteEquivalenceOfIsIso f).inverse.op.whiskerLeft (baseChangeRingHom f).hom := by
  ext V : 2
  apply RingCat.hom_ext
  ext s
  apply GlobalSections.ext
  funext T w
  rfl

private lemma baseChangeRingHom_equiv_H₂ {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    (baseChangeRingHom f).hom ≫
      (baseChangeSiteEquivalenceOfIsIso f).functor.op.whiskerLeft
        (baseChangeRingHom (inv f)).hom ≫
      Functor.whiskerRight (NatTrans.op (baseChangeSiteEquivalenceOfIsIso f).unit)
        (ringCatSheaf X).obj = 𝟙 (ringCatSheaf X).obj := by
  ext U : 2
  apply RingCat.hom_ext
  ext s
  apply GlobalSections.ext
  funext T w
  let q₁ : Limits.pullback U.unop.hom f ⟶ Y := Limits.pullback.snd U.unop.hom f
  let pr₁ : Limits.pullback U.unop.hom f ⟶ U.unop.space := Limits.pullback.fst U.unop.hom f
  let pr₂ : Limits.pullback q₁ (inv f) ⟶ Limits.pullback U.unop.hom f :=
    Limits.pullback.fst q₁ (inv f)
  let s₁ : U.unop.space ⟶ Limits.pullback U.unop.hom f :=
    Limits.pullback.lift (𝟙 U.unop.space) (U.unop.hom ≫ inv f) (by simp)
  let s₂ : U.unop.space ⟶ Limits.pullback q₁ (inv f) :=
    Limits.pullback.lift s₁ U.unop.hom (Limits.pullback.lift_snd _ _ _)
  have hcan : s₂ ≫ pr₂ ≫ pr₁ = 𝟙 U.unop.space := by
    rw [← Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
  change s.val T ((s₂ ≫ pr₂ ≫ pr₁).hom.app (op T) w) = s.val T w
  rw [hcan]
  rfl

/-- Every isomorphism `f : Y ⟶ X` of algebraic spaces induces an equivalence of module categories
`Modules Y ≌ Modules X` whose forward functor is `modulePushforward f`. -/
def modulePushforwardEquivalenceOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    Modules Y ≌ Modules X :=
  SheafOfModules.pushforwardPushforwardEquivalence (baseChangeSiteEquivalenceOfIsIso f)
    (baseChangeRingHom f) (baseChangeRingHom (inv f))
    (baseChangeRingHom_equiv_H₁ f) (baseChangeRingHom_equiv_H₂ f)

/-- Unit natural isomorphism `𝟭 (Modules Y) ≅ modulePushforward f ⋙ modulePushforward (inv f)` for
an isomorphism `f : Y ⟶ X`. -/
def modulePushforwardUnitIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    𝟭 (Modules Y) ≅ modulePushforward f ⋙ modulePushforward (inv f) :=
  (modulePushforwardEquivalenceOfIsIso f).unitIso

/-- Counit natural isomorphism `modulePushforward (inv f) ⋙ modulePushforward f ≅ 𝟭 (Modules X)`
for an isomorphism `f : Y ⟶ X`. -/
def modulePushforwardCounitIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    modulePushforward (inv f) ⋙ modulePushforward f ≅ 𝟭 (Modules X) :=
  (modulePushforwardEquivalenceOfIsIso f).counitIso

scoped instance instIsEquivalenceModulePushforwardOfIsIso {Y X : AlgSpace.{u}}
    (f : Y ⟶ X) [IsIso f] : (modulePushforward f).IsEquivalence :=
  inferInstanceAs (modulePushforwardEquivalenceOfIsIso f).functor.IsEquivalence

/-- Additive structure on `modulePushforward f`. -/
scoped instance instAdditiveModulePushforward {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    (modulePushforward f).Additive :=
  inferInstanceAs (SheafOfModules.pushforward.{u + 1} (baseChangeRingHom f)).Additive

/-- `SheafOfModules.pushforward (baseChangeRingHom f)` is a right adjoint. -/
scoped instance instIsRightAdjointBaseChangePushforward {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    (SheafOfModules.pushforward.{u + 1} (baseChangeRingHom f)).IsRightAdjoint := by
  let ψ : (ringCatSheaf X).obj ⟶ (baseChangeSite f).op ⋙ (ringCatSheaf Y).obj :=
    (baseChangeRingHom f).hom
  have : (PresheafOfModules.pushforward.{u + 1} (baseChangeRingHom f).hom).IsRightAdjoint :=
    inferInstanceAs (PresheafOfModules.pushforward.{u + 1} ψ).IsRightAdjoint
  exact (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (baseChangeRingHom f)).isRightAdjoint

/-- Inverse image functor `f^* : Mod(X) ⥤ Mod(Y)` along `f : Y ⟶ X`. -/
def modulePullback {Y X : AlgSpace.{u}} (f : Y ⟶ X) : Modules X ⥤ Modules Y :=
  SheafOfModules.pullback.{u + 1} (baseChangeRingHom f)

/-- Fundamental adjunction `f^* ⊣ f_*` between `Mod(X)` and `Mod(Y)` along `f : Y ⟶ X`. -/
def modulePullbackPushforwardAdjunction {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    modulePullback f ⊣ modulePushforward f :=
  SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (baseChangeRingHom f)

/-- `modulePushforward f` is a right adjoint. -/
scoped instance instIsRightAdjointModulePushforward {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    (modulePushforward f).IsRightAdjoint :=
  (modulePullbackPushforwardAdjunction f).isRightAdjoint

/-- `modulePullback f` is a left adjoint. -/
scoped instance instIsLeftAdjointModulePullback {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    (modulePullback f).IsLeftAdjoint :=
  (modulePullbackPushforwardAdjunction f).isLeftAdjoint

/-- Additive structure on `modulePullback f`. -/
scoped instance instAdditiveModulePullback {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    (modulePullback f).Additive := by
  have : PreservesColimitsOfSize.{0, 0} (modulePullback f) :=
    (modulePullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  have : PreservesBinaryBiproducts (modulePullback f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (modulePullback f)
  exact Functor.additive_of_preservesBinaryBiproducts (modulePullback f)

private instance instFinalBaseChangeSiteOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    Functor.Final (baseChangeSite f) :=
  Functor.final_of_adjunction (baseChangeSiteEquivalenceOfIsIso f).symm.toAdjunction

/-- Canonical isomorphism `f^* 𝒪_X ≅ 𝒪_Y` in `Modules Y` along an isomorphism `f : Y ⟶ X`. -/
def modulePullbackStructureIsoOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    (modulePullback f).obj (structureModule X) ≅ structureModule Y := by
  let u := SheafOfModules.pullbackObjUnitToUnit (baseChangeRingHom f)
  have hu : IsIso u := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro M
    rw [← ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
        (baseChangeRingHom f)).homEquiv _ _).bijective.of_comp_iff',
      ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
    convert (SheafOfModules.bijective_pushforwardSections (baseChangeRingHom f) M).comp
      (SheafOfModules.unitHomEquiv M).bijective
    ext g : 1
    dsimp [u]
    rw [SheafOfModules.pushforwardSections_unitHomEquiv, EmbeddingLike.apply_eq_iff_eq,
      Adjunction.homEquiv_naturality_right,
      SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  exact @asIso _ _ _ _ u hu

/-- Canonical isomorphism `f_* 𝒪_Y ≅ 𝒪_X` in `Modules X` along an isomorphism `f : Y ⟶ X`. -/
def modulePushforwardStructureIsoOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    (modulePushforward f).obj (structureModule Y) ≅ structureModule X :=
  (modulePushforward f).mapIso (modulePullbackStructureIsoOfIsIso f).symm ≪≫
    (asIso (modulePullbackPushforwardAdjunction f).unit).symm.app (structureModule X)

/-- Canonical structure-sheaf unit morphism `𝒪_X ⟶ f_* 𝒪_Y` in `Modules X` along `f : Y ⟶ X`. -/
def moduleUnitToPushforward {Y X : AlgSpace.{u}} (f : Y ⟶ X) :
    structureModule X ⟶ (modulePushforward f).obj (structureModule Y) :=
  SheafOfModules.unitToPushforwardObjUnit (baseChangeRingHom f)

/-- `moduleUnitToPushforward f` is an isomorphism whenever `f` is an isomorphism. -/
scoped instance instIsIsoModuleUnitToPushforwardOfIsIso {Y X : AlgSpace.{u}} (f : Y ⟶ X)
    [IsIso f] : IsIso (moduleUnitToPushforward f) := by
  have hEq :
      moduleUnitToPushforward f =
        (modulePullbackPushforwardAdjunction f).unit.app (structureModule X) ≫
          (modulePushforward f).map (modulePullbackStructureIsoOfIsIso f).hom := by
    rw [← Adjunction.homEquiv_unit (modulePullbackPushforwardAdjunction f)
      (structureModule X) (structureModule Y) (modulePullbackStructureIsoOfIsIso f).hom]
    exact (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (baseChangeRingHom f)).symm
  rw [hEq]
  infer_instance

private lemma isIso_baseChangeRingHom_of_isIso {Y X : AlgSpace.{u}} (g : Y ⟶ X) [IsIso g] :
    IsIso (baseChangeRingHom g) := by
  have hApp : ∀ U : (EtaleSite X)ᵒᵖ, IsIso ((baseChangeCommRingHom g).hom.app U) := fun U ↦ by
    have hpr : IsIso (Limits.pullback.fst U.unop.hom g) := inferInstance
    let pr : ((baseChangeSite g).obj U.unop).space ⟶ U.unop.space :=
      Limits.pullback.fst U.unop.hom g
    let prInv : U.unop.space ⟶ ((baseChangeSite g).obj U.unop).space :=
      @inv _ _ _ _ (Limits.pullback.fst U.unop.hom g) hpr
    have hInvHom : prInv ≫ pr = 𝟙 U.unop.space :=
      @IsIso.inv_hom_id _ _ _ _ (Limits.pullback.fst U.unop.hom g) hpr
    have hHomInv : pr ≫ prInv = 𝟙 ((baseChangeSite g).obj U.unop).space :=
      @IsIso.hom_inv_id _ _ _ _ (Limits.pullback.fst U.unop.hom g) hpr
    refine ⟨CommRingCat.ofHom (globalSectionsMap prInv), ?_, ?_⟩
    · change CommRingCat.ofHom (globalSectionsMap pr) ≫
        CommRingCat.ofHom (globalSectionsMap prInv) = 𝟙 _
      rw [← CommRingCat.ofHom_comp, ← globalSectionsMap_comp, hInvHom, globalSectionsMap_id]
      rfl
    · change CommRingCat.ofHom (globalSectionsMap prInv) ≫
        CommRingCat.ofHom (globalSectionsMap pr) = 𝟙 _
      rw [← CommRingCat.ofHom_comp, ← globalSectionsMap_comp, hHomInv, globalSectionsMap_id]
      rfl
  have : IsIso (baseChangeCommRingHom g).hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf (etaleSiteTopology X) RingCat.{u + 1}).map
      (baseChangeRingHom g)) :=
    inferInstanceAs (IsIso (Functor.whiskerRight (baseChangeCommRingHom g).hom
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})))
  exact isIso_of_fully_faithful (sheafToPresheaf (etaleSiteTopology X) RingCat.{u + 1})
    (baseChangeRingHom g)

/-- Pushforward along an isomorphism of algebraic spaces preserves quasi-coherence. -/
theorem isQuasicoherent_modulePushforward_of_isIso {Y X : AlgSpace.{u}} (g : Y ⟶ X) [IsIso g]
    (M : Modules Y) [M.IsQuasicoherent] :
    ((modulePushforward g).obj M).IsQuasicoherent := by
  have : (baseChangeSite g).IsLeftAdjoint :=
    (baseChangeSiteEquivalenceOfIsIso g).toAdjunction.isLeftAdjoint
  have : (baseChangeSite g).IsCocontinuous (etaleSiteTopology X) (etaleSiteTopology Y) :=
    (Adjunction.isCocontinuous_iff_coverPreserving (etaleSiteTopology X) (etaleSiteTopology Y)
      (baseChangeSiteEquivalenceOfIsIso g).toAdjunction).2
      (coverPreserving_baseChangeSite (inv g))
  have : IsIso (baseChangeRingHom g) := isIso_baseChangeRingHom_of_isIso g
  exact SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint
    (baseChangeSite g) (baseChangeRingHom g) (modulePushforwardStructureIsoOfIsIso g)

/-- Quasi-coherent `𝒪_X`-modules on `X_ét`. -/
def IsQuasicoherentMod {X : AlgSpace.{u}} (M : Modules X) : Prop :=
  M.IsQuasicoherent

@[simp]
theorem isQuasicoherentMod_iff {X : AlgSpace.{u}} (M : Modules X) :
    IsQuasicoherentMod M ↔ M.IsQuasicoherent :=
  Iff.rfl

/-- Finite-type `𝒪_X`-modules on `X_ét`. -/
def IsFiniteTypeMod {X : AlgSpace.{u}} (M : Modules X) : Prop :=
  M.IsFiniteType

@[simp]
theorem isFiniteTypeMod_iff {X : AlgSpace.{u}} (M : Modules X) :
    IsFiniteTypeMod M ↔ M.IsFiniteType :=
  Iff.rfl

/-- Finitely presented `𝒪_X`-modules on `X_ét`. -/
def IsFinitePresentationMod {X : AlgSpace.{u}} (M : Modules X) : Prop :=
  M.IsFinitePresentation

@[simp]
theorem isFinitePresentationMod_iff {X : AlgSpace.{u}} (M : Modules X) :
    IsFinitePresentationMod M ↔ M.IsFinitePresentation :=
  Iff.rfl

/-- Locally free `𝒪_X`-modules on `X_ét`. -/
def IsLocallyFreeMod {X : AlgSpace.{u}} (M : Modules X) : Prop :=
  M.IsLocallyFree

@[simp]
theorem isLocallyFreeMod_iff {X : AlgSpace.{u}} (M : Modules X) :
    IsLocallyFreeMod M ↔ M.IsLocallyFree :=
  Iff.rfl

/-- Finite locally free (vector-bundle) `𝒪_X`-modules on `X_ét`. -/
def IsFiniteLocallyFreeMod {X : AlgSpace.{u}} (M : Modules X) : Prop :=
  M.IsLocallyFree ∧ M.IsFinitePresentation

@[simp]
theorem isFiniteLocallyFreeMod_iff {X : AlgSpace.{u}} (M : Modules X) :
    IsFiniteLocallyFreeMod M ↔ M.IsLocallyFree ∧ M.IsFinitePresentation :=
  Iff.rfl

/-- Invertible (line-bundle) `𝒪_X`-modules on `X_ét`. -/
def IsInvertibleMod {X : AlgSpace.{u}} (M : Modules X) : Prop :=
  TauCeti.SheafOfModules.IsInvertible M

@[simp]
theorem isInvertibleMod_iff {X : AlgSpace.{u}} (M : Modules X) :
    IsInvertibleMod M ↔ TauCeti.SheafOfModules.IsInvertible M :=
  Iff.rfl

/-- Concrete nontrivial witness on `Spec k`: for every field `k : Type u`, `structureModule` on
`AlgSpace.ofScheme.obj (Spec (.of k))` is nonzero, quasi-coherent, finite locally free, and
invertible, whereas `(0 : Modules S)` is quasi-coherent and finite locally free but not
invertible. -/
theorem nontrivial_structureModule_ofScheme_spec (k : Type u) [Field k] :
    let S := AlgSpace.ofScheme.obj (Spec (.of k))
    ¬ IsZero (structureModule S) ∧
      IsQuasicoherentMod (structureModule S) ∧
      IsFiniteLocallyFreeMod (structureModule S) ∧
      IsInvertibleMod (structureModule S) ∧
      ¬ IsInvertibleMod (0 : Modules S) := by
  intro S
  have : Nontrivial Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have : Nontrivial (GlobalSections S) :=
    (globalSectionsOfSchemeRingEquiv (Spec (.of k))).toEquiv.nontrivial
  have hNotZero : ¬ IsZero (structureModule S) := by
    intro hZ
    have h10 : ((structureModule S).unitHomEquiv (𝟙 (structureModule S))).val
          (op (EtaleSite.topObj S)) =
        ((structureModule S).unitHomEquiv 0).val (op (EtaleSite.topObj S)) :=
      congrArg (fun f ↦ ((structureModule S).unitHomEquiv f).val (op (EtaleSite.topObj S)))
        (hZ.eq_of_src (𝟙 _) 0)
    change (1 : GlobalSections S) = (0 : GlobalSections S) at h10
    exact one_ne_zero h10
  let trivCofan : Cofan (fun _ : PUnit.{u + 2} ↦ structureModule S) :=
    Cofan.mk (structureModule S) (fun _ ↦ 𝟙 (structureModule S))
  let hTrivColim : IsColimit trivCofan :=
    Cofan.IsColimit.mk trivCofan (fun s ↦ s.inj PUnit.unit)
      (fun s ⟨⟩ ↦ Category.id_comp _)
      (fun s m hm ↦ (Category.id_comp m).symm.trans (hm PUnit.unit))
  let eUnit : SheafOfModules.free (R := ringCatSheaf S) PUnit.{u + 2} ≅ structureModule S :=
    (SheafOfModules.isColimitFreeCofan (R := ringCatSheaf S) PUnit.{u + 2}).coconePointUniqueUpToIso
      hTrivColim
  have hInv : IsInvertibleMod (structureModule S) := by
    rw [isInvertibleMod_iff]
    exact TauCeti.SheafOfModules.IsInvertible.of_iso.{u + 1, u + 1, u + 1} eUnit
  have hLocFree : (structureModule S).IsLocallyFree := by
    have : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} (structureModule S) :=
      (isInvertibleMod_iff _).1 hInv
    infer_instance
  have hFP : (structureModule S).IsFinitePresentation := by
    have hFreeFP : (SheafOfModules.free (R := ringCatSheaf S) PUnit.{u + 2}).IsFinitePresentation :=
      TauCeti.SheafOfModules.isFinitePresentation_free.{u + 1, u + 1, u + 1}
        (R := ringCatSheaf S) PUnit.{u + 2}
    exact (SheafOfModules.isFinitePresentation (ringCatSheaf S)).prop_of_iso eUnit hFreeFP
  have hQC : IsQuasicoherentMod (structureModule S) :=
    (isQuasicoherentMod_iff _).2 inferInstance
  have hNotInvZero : ¬ IsInvertibleMod (0 : Modules S) := by
    intro h0
    rw [isInvertibleMod_iff] at h0
    have : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} (0 : Modules S) := h0
    have hIso : IsIso ((CategoryTheory.ihom.ev (0 : Modules S)).app (structureModule S)) :=
      SheafOfModules.isIso_evaluation_dual_of_isInvertible.{u + 1}
        (R := commRingCatSheaf S) (0 : Modules S)
    have hZ0 : IsZero ((tensorRight ((0 : Modules S).dual)).obj (0 : Modules S)) :=
      (tensorRight ((0 : Modules S).dual)).map_isZero (Limits.isZero_zero (Modules S))
    exact hNotZero (hZ0.of_iso (asIso ((CategoryTheory.ihom.ev (0 : Modules S)).app
      (structureModule S))).symm)
  exact ⟨hNotZero, hQC, ⟨hLocFree, hFP⟩, hInv, hNotInvZero⟩

end ModuleSheaves

end AlgebraicGeometry.AlgSpace
