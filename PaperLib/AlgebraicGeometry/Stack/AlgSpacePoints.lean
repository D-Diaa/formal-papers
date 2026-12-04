/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.IwanagaGorenstein

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Sites.Limits
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Fiber Products, Underlying Topological Spaces, and Morphism Classes of Algebraic Spaces

Building on `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}`, this module develops fiber
products, the underlying Zariski topological space of field-valued points, and scheme-representable
and étale-local morphism and object classes for algebraic spaces, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Closure of `IsAlgebraicSpace` under fiber products (`Limits.pullback`) in `SchemePresheaf.{u}`,
   yielding `HasPullbacks AlgSpace.{u}`, pullback creation by `AlgSpace.toPresheaf`, and pullback
   preservation by `AlgSpace.ofScheme`.
2. The underlying Zariski topological space `Point X` (`|X|`) of equivalence classes of
   field-valued points `Spec K ⟶ X`, functorial continuous maps `homPointMap f : Point Y → Point X`,
   and the canonical homeomorphism `schemePointHomeomorph S : S ≃ₜ Point (AlgSpace.ofScheme.obj S)`.
3. Canonical scheme-representable and étale-local morphism and object classes on `AlgSpace.{u}`,
   base-change and composition permanence, scheme compatibility, and concrete witnesses.

## Main definitions

- `AlgebraicGeometry.AlgSpace.ofSchemePullbackIso`: canonical isomorphism between the embedded
  scheme fiber product and the algebraic-space fiber product.
- `AlgebraicGeometry.AlgSpace.FieldPoint`, `AlgebraicGeometry.AlgSpace.FieldPoint.Rel`,
  `AlgebraicGeometry.AlgSpace.FieldPoint.setoid`, `AlgebraicGeometry.AlgSpace.Point`,
  `AlgebraicGeometry.AlgSpace.mkPoint`, `AlgebraicGeometry.AlgSpace.homPointMap`,
  `AlgebraicGeometry.AlgSpace.schemeToPoint`, `AlgebraicGeometry.AlgSpace.chartPointMap`,
  `AlgebraicGeometry.AlgSpace.IsOpenPointSet`, `AlgebraicGeometry.AlgSpace.schemePointEquiv`,
  `AlgebraicGeometry.AlgSpace.schemePointHomeomorph`: field-valued points, the underlying Zariski
  topological space `|X|`, functoriality, and the canonical scheme homeomorphism.
- `AlgebraicGeometry.AlgSpace.IsRepresentableHomProp`,
  `AlgebraicGeometry.AlgSpace.IsOpenImmersionHom`,
  `AlgebraicGeometry.AlgSpace.IsClosedImmersionHom`, `AlgebraicGeometry.AlgSpace.IsAffineHom`,
  `AlgebraicGeometry.AlgSpace.SchemeQuasiAffineHom`,
  `AlgebraicGeometry.AlgSpace.IsQuasiAffineHom`, `AlgebraicGeometry.AlgSpace.IsFiniteHom`:
  scheme-representable morphism properties on algebraic spaces.
- `AlgebraicGeometry.AlgSpace.IsEtaleLocalHom`, `AlgebraicGeometry.AlgSpace.IsEtaleHom`,
  `AlgebraicGeometry.AlgSpace.IsFlatHom`, `AlgebraicGeometry.AlgSpace.IsSmoothHom`,
  `AlgebraicGeometry.AlgSpace.IsLocallyOfFiniteTypeHom`,
  `AlgebraicGeometry.AlgSpace.IsLocallyOfFinitePresentationHom`,
  `AlgebraicGeometry.AlgSpace.IsSurjectiveHom`, `AlgebraicGeometry.AlgSpace.IsFaithfullyFlatHom`,
  `AlgebraicGeometry.AlgSpace.IsSeparatedHom`, `AlgebraicGeometry.AlgSpace.IsQuasiCompactHom`,
  `AlgebraicGeometry.AlgSpace.IsUniversallyClosedHom`, `AlgebraicGeometry.AlgSpace.IsProperHom`,
  `AlgebraicGeometry.AlgSpace.IsQcqsSpace`, `AlgebraicGeometry.AlgSpace.IsLocallyNoetherianSpace`,
  `AlgebraicGeometry.AlgSpace.IsNoetherianSpace`, `AlgebraicGeometry.AlgSpace.IsRegularSpace`,
  `AlgebraicGeometry.AlgSpace.IsGorensteinSpace`, `AlgebraicGeometry.AlgSpace.IsGorensteinHom`:
  étale-local morphism and object classes on algebraic spaces.

## Main results

- `AlgebraicGeometry.AlgSpace.representableDiagonal_of_isPullback`,
  `AlgebraicGeometry.AlgSpace.isAlgebraicSpace_pullback`,
  `AlgebraicGeometry.AlgSpace.hasPullbacks`: closure of algebraic spaces under fiber products and
  existence/creation/preservation of pullbacks in `AlgSpace.{u}`.
- `AlgebraicGeometry.AlgSpace.Point.ind`, `AlgebraicGeometry.AlgSpace.mkPoint_eq_iff`,
  `AlgebraicGeometry.AlgSpace.homPointMap_id`, `AlgebraicGeometry.AlgSpace.homPointMap_comp`,
  `AlgebraicGeometry.AlgSpace.isOpen_point_iff`,
  `AlgebraicGeometry.AlgSpace.continuous_homPointMap`,
  `AlgebraicGeometry.AlgSpace.homPointMap_ofScheme_apply`: Zariski topology, continuity, and
  natural scheme homeomorphism on `Point`.
- `AlgebraicGeometry.AlgSpace.isEtaleLocalHom_id`,
  `AlgebraicGeometry.AlgSpace.IsEtaleLocalHom.comp`,
  `AlgebraicGeometry.AlgSpace.IsEtaleLocalHom.pullback_snd`,
  `AlgebraicGeometry.AlgSpace.IsEtaleLocalHom.of_ofScheme`: identity, composition, base-change, and
  scheme-embedding permanence for étale-local morphism classes.
- `AlgebraicGeometry.AlgSpace.isEtaleHom_ofScheme_iff`,
  `AlgebraicGeometry.AlgSpace.isFlatHom_ofScheme_iff`,
  `AlgebraicGeometry.AlgSpace.isSmoothHom_ofScheme`,
  `AlgebraicGeometry.AlgSpace.isSurjectiveHom_ofScheme_iff`,
  `AlgebraicGeometry.AlgSpace.isOpenImmersionHom_ofScheme_iff`,
  `AlgebraicGeometry.AlgSpace.isClosedImmersionHom_ofScheme_iff`,
  `AlgebraicGeometry.AlgSpace.isAffineHom_ofScheme_iff`,
  `AlgebraicGeometry.AlgSpace.isRegularSpace_ofScheme_iff`,
  `AlgebraicGeometry.AlgSpace.exists_algSpace_morphism_witness`: scheme compatibility equivalences
  and concrete separation witness over a field.

## References

- D. Knutson, *Algebraic Spaces*, Lecture Notes in Math. **203**, Springer-Verlag, Berlin, 1971,
  `doi:10.1007/bfb0059750`.
- M. Artin, *Versal deformations and algebraic stacks*, Invent. Math. **27** (1974), 165–189,
  `doi:10.1007/bf01390174`.
- G. Laumon and L. Moret-Bailly, *Champs algébriques*, Ergeb. Math. Grenzgeb. (3) **39**,
  Springer-Verlag, Berlin, 2000, `doi:10.1007/978-3-540-24899-6`.
- B. Fantechi, L. Göttsche, L. Illusie, S. L. Kleiman, N. Nitsure, and A. Vistoli,
  *Fundamental Algebraic Geometry: Grothendieck's FGA Explained*, Math. Surveys Monogr. **123**,
  Amer. Math. Soc., Providence, RI, 2006, `doi:10.1090/surv/123`.
- M. Olsson, *Algebraic Spaces and Stacks*, Colloq. Publ. **62**, Amer. Math. Soc.,
  Providence, RI, 2016, `doi:10.1090/coll/062`.

## Tags

algebraic space, fiber product, Zariski topology, field-valued point, étale-local property
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace AlgebraicGeometry.AlgSpace

/-! ### 1. Fiber products of algebraic spaces -/

section FiberProducts

/-- If `X`, `Y`, and `S` in `SchemePresheaf.{u}` have representable diagonals and `P` is a pullback
of `f : X ⟶ S` and `g : Y ⟶ S`, then `P` has representable diagonal. -/
theorem representableDiagonal_of_isPullback {P X Y S : SchemePresheaf.{u}}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hpb : IsPullback p₁ p₂ f g)
    (hX : RepresentableDiagonal X) (hY : RepresentableDiagonal Y)
    (hS : RepresentableDiagonal S) :
    RepresentableDiagonal P := by
  rw [representableDiagonal_iff]
  intro T h T' k
  -- Step 1: Represent `T ×_X T'`, `T ×_Y T'`, and `T ×_S T'` by schemes `P₁`, `P₂`, and `PS`.
  let rX := hX.relativelyRepresentable (h ≫ p₁)
  let rY := hY.relativelyRepresentable (h ≫ p₂)
  let rS := hS.relativelyRepresentable (h ≫ p₁ ≫ f)
  let P₁ : Scheme.{u} := rX.pullback (k ≫ p₁)
  let P₂ : Scheme.{u} := rY.pullback (k ≫ p₂)
  let PS : Scheme.{u} := rS.pullback (k ≫ p₁ ≫ f)
  have hw₁ : yoneda.map (rX.fst' (k ≫ p₁)) ≫ (h ≫ p₁ ≫ f) =
      yoneda.map (rX.snd (k ≫ p₁)) ≫ (k ≫ p₁ ≫ f) := by
    rw [rX.map_fst', ← Category.assoc (rX.fst _), ← Category.assoc (rX.fst _ ≫ h)]
    simpa only [Category.assoc] using congrArg (· ≫ f) (rX.w (k ≫ p₁))
  have hw₂ : yoneda.map (rY.fst' (k ≫ p₂)) ≫ (h ≫ p₁ ≫ f) =
      yoneda.map (rY.snd (k ≫ p₂)) ≫ (k ≫ p₁ ≫ f) := by
    calc yoneda.map (rY.fst' (k ≫ p₂)) ≫ (h ≫ p₁ ≫ f)
        = (rY.fst (k ≫ p₂) ≫ (h ≫ p₂)) ≫ g := by
          rw [rY.map_fst', hpb.w]; simp only [Category.assoc]
      _ = (yoneda.map (rY.snd (k ≫ p₂)) ≫ (k ≫ p₂)) ≫ g := by rw [rY.w (k ≫ p₂)]
      _ = yoneda.map (rY.snd (k ≫ p₂)) ≫ (k ≫ p₁ ≫ f) := by
        rw [hpb.w]; simp only [Category.assoc]
  -- Step 2: Form the scheme fiber product `W = P₁ ×_{PS} P₂` and verify the cone identity.
  let u₁ : P₁ ⟶ PS := rS.lift' (rX.fst' (k ≫ p₁)) (rX.snd (k ≫ p₁)) hw₁
  let u₂ : P₂ ⟶ PS := rS.lift' (rY.fst' (k ≫ p₂)) (rY.snd (k ≫ p₂)) hw₂
  let W : Scheme.{u} := Limits.pullback u₁ u₂
  let fstW : W ⟶ T := Limits.pullback.fst u₁ u₂ ≫ rX.fst' (k ≫ p₁)
  let sndW : W ⟶ T' := Limits.pullback.fst u₁ u₂ ≫ rX.snd (k ≫ p₁)
  have hfT : Limits.pullback.snd u₁ u₂ ≫ rY.fst' (k ≫ p₂) = fstW := by
    have hcond := congrArg (· ≫ rS.fst' (k ≫ p₁ ≫ f))
      (Limits.pullback.condition (f := u₁) (g := u₂))
    simpa only [u₁, u₂, fstW, Category.assoc, Functor.relativelyRepresentable.lift'_fst] using
      hcond.symm
  have hsT' : Limits.pullback.snd u₁ u₂ ≫ rY.snd (k ≫ p₂) = sndW := by
    have hcond := congrArg (· ≫ rS.snd (k ≫ p₁ ≫ f))
      (Limits.pullback.condition (f := u₁) (g := u₂))
    simpa only [u₁, u₂, sndW, Category.assoc, Functor.relativelyRepresentable.lift'_snd] using
      hcond.symm
  have hcomm : yoneda.map fstW ≫ h = yoneda.map sndW ≫ k := by
    apply PullbackCone.IsLimit.hom_ext hpb.isLimit
    · change (yoneda.map fstW ≫ h) ≫ p₁ = (yoneda.map sndW ≫ k) ≫ p₁
      simp only [fstW, sndW, Functor.map_comp, Category.assoc, rX.map_fst']
      congr 1
      exact rX.w (k ≫ p₁)
    · change (yoneda.map fstW ≫ h) ≫ p₂ = (yoneda.map sndW ≫ k) ≫ p₂
      rw [← hfT, ← hsT']
      simp only [Functor.map_comp, Category.assoc, rY.map_fst']
      congr 1
      exact rY.w (k ≫ p₂)
  -- Step 3: Check the universal property of `yoneda.obj W` as `PullbackCone h k`.
  let pbX := rX.isPullback (k ≫ p₁)
  let pbY := rY.isPullback (k ≫ p₂)
  let pbS := rS.isPullback (k ≫ p₁ ≫ f)
  let pbW := (IsPullback.of_hasPullback u₁ u₂).map yoneda
  let liftCone (s : PullbackCone h k) : s.pt ⟶ yoneda.obj W :=
    pbW.lift
      (pbX.lift s.fst s.snd (by simp only [← Category.assoc, s.condition]))
      (pbY.lift s.fst s.snd (by simp only [← Category.assoc, s.condition]))
      (by
        apply pbS.hom_ext
        · have h1 : yoneda.map u₁ ≫ rS.fst (k ≫ p₁ ≫ f) = rX.fst (k ≫ p₁) := by
            rw [← rS.map_fst', ← yoneda.map_comp, Functor.relativelyRepresentable.lift'_fst,
              rX.map_fst']
          have h2 : yoneda.map u₂ ≫ rS.fst (k ≫ p₁ ≫ f) = rY.fst (k ≫ p₂) := by
            rw [← rS.map_fst', ← yoneda.map_comp, Functor.relativelyRepresentable.lift'_fst,
              rY.map_fst']
          simp only [Category.assoc, h1, h2, IsPullback.lift_fst]
        · have h1 : yoneda.map u₁ ≫ yoneda.map (rS.snd (k ≫ p₁ ≫ f)) =
              yoneda.map (rX.snd (k ≫ p₁)) := by
            rw [← yoneda.map_comp, Functor.relativelyRepresentable.lift'_snd]
          have h2 : yoneda.map u₂ ≫ yoneda.map (rS.snd (k ≫ p₁ ≫ f)) =
              yoneda.map (rY.snd (k ≫ p₂)) := by
            rw [← yoneda.map_comp, Functor.relativelyRepresentable.lift'_snd]
          simp only [Category.assoc, h1, h2, IsPullback.lift_snd])
  refine ⟨W, sndW, yoneda.map fstW, ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm liftCone ?_ ?_ ?_⟩⟩⟩
  · intro s
    simp only [liftCone, fstW, yoneda.map_comp, ← Category.assoc, IsPullback.lift_fst, rX.map_fst']
  · intro s
    simp only [liftCone, sndW, yoneda.map_comp, ← Category.assoc, IsPullback.lift_fst,
      IsPullback.lift_snd]
  · intro s m hm₁ hm₂
    apply pbW.hom_ext
    · apply pbX.hom_ext
      · simp only [liftCone, IsPullback.lift_fst]
        rw [Category.assoc, ← rX.map_fst', ← yoneda.map_comp]
        exact hm₁
      · simp only [liftCone, IsPullback.lift_fst, IsPullback.lift_snd]
        rw [Category.assoc, ← yoneda.map_comp]
        exact hm₂
    · apply pbY.hom_ext
      · simp only [liftCone, IsPullback.lift_snd, IsPullback.lift_fst]
        rw [Category.assoc, ← rY.map_fst', ← yoneda.map_comp, hfT]
        exact hm₁
      · simp only [liftCone, IsPullback.lift_snd]
        rw [Category.assoc, ← yoneda.map_comp, hsT']
        exact hm₂

private lemma isSheaf_pullback {X Y S : SchemePresheaf.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (hY : Presheaf.IsSheaf Scheme.fppfTopology Y)
    (hS : Presheaf.IsSheaf Scheme.fppfTopology S) :
    Presheaf.IsSheaf Scheme.fppfTopology (Limits.pullback f g) :=
  ObjectProperty.prop_limit (P := Presheaf.IsSheaf Scheme.fppfTopology) (cospan f g)
    (by rintro (_ | _ | _) <;> assumption)

private lemma etaleAtlas_pullback_factor {X Y S : SchemePresheaf.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (hS : RepresentableDiagonal S)
    {U V : Scheme.{u}} {a : yoneda.obj U ⟶ X} {b : yoneda.obj V ⟶ Y}
    (ha : EtaleAtlas a) (hb : EtaleAtlas b) :
    let rS := hS.relativelyRepresentable (a ≫ f)
    let W : Scheme.{u} := rS.pullback (b ≫ g)
    let c : yoneda.obj W ⟶ Limits.pullback f g :=
      Limits.pullback.lift (yoneda.map (rS.fst' (b ≫ g)) ≫ a)
        (yoneda.map (rS.snd (b ≫ g)) ≫ b)
        (by rw [rS.map_fst', Category.assoc, Category.assoc]; exact rS.w (b ≫ g))
    EtaleAtlas c := by
  intro rS W c
  let M : SchemePresheaf.{u} := Limits.pullback a (Limits.pullback.fst f g)
  let π₁ : M ⟶ Limits.pullback f g := Limits.pullback.snd a (Limits.pullback.fst f g)
  let π₂ : yoneda.obj W ⟶ M :=
    Limits.pullback.lift (yoneda.map (rS.fst' (b ≫ g))) c
      (by simp only [c, Limits.pullback.lift_fst])
  have hfac : π₂ ≫ π₁ = c := by simp only [π₂, π₁, Limits.pullback.lift_snd]
  have hpbM : IsPullback π₂ (yoneda.map (rS.snd (b ≫ g)))
      (π₁ ≫ Limits.pullback.snd f g) b := by
    have hw : yoneda.map (rS.snd (b ≫ g)) ≫ b = π₂ ≫ (π₁ ≫ Limits.pullback.snd f g) := by
      simp only [← Category.assoc, hfac, c, Limits.pullback.lift_snd]
    have ht : IsPullback (π₁ ≫ Limits.pullback.snd f g)
        (Limits.pullback.fst a (Limits.pullback.fst f g)) g (a ≫ f) :=
      ((IsPullback.of_hasPullback a (Limits.pullback.fst f g)).paste_vert
        (IsPullback.of_hasPullback f g)).flip
    have hs : IsPullback (yoneda.map (rS.snd (b ≫ g)))
        (π₂ ≫ Limits.pullback.fst a (Limits.pullback.fst f g)) (b ≫ g) (a ≫ f) := by
      have hfst : π₂ ≫ Limits.pullback.fst a (Limits.pullback.fst f g) = rS.fst (b ≫ g) := by
        simp only [π₂, Limits.pullback.lift_fst, rS.map_fst']
      rw [hfst]
      exact (rS.isPullback (b ≫ g)).flip
    exact (hs.of_bot hw ht).flip
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
  have hE₁ : MorphismProperty.presheaf @Etale.{u} π₁ :=
    (MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}).of_isPullback
      (IsPullback.of_hasPullback a (Limits.pullback.fst f g)) ha.etale
  have hS₁ : MorphismProperty.presheaf @Surjective.{u} π₁ :=
    (MorphismProperty.relative_isStableUnderBaseChange @Surjective.{u}).of_isPullback
      (IsPullback.of_hasPullback a (Limits.pullback.fst f g)) ha.surjective
  have hE₂ : MorphismProperty.presheaf @Etale.{u} π₂ :=
    (MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}).of_isPullback
      hpbM.flip hb.etale
  have hS₂ : MorphismProperty.presheaf @Surjective.{u} π₂ :=
    (MorphismProperty.relative_isStableUnderBaseChange @Surjective.{u}).of_isPullback
      hpbM.flip hb.surjective
  rw [← hfac]
  exact ⟨MorphismProperty.comp_mem _ _ _ hE₂ hE₁, MorphismProperty.comp_mem _ _ _ hS₂ hS₁⟩

/-- The presheaf pullback `Limits.pullback f g` of two morphisms between algebraic spaces is an
algebraic space. -/
theorem isAlgebraicSpace_pullback {X Y S : SchemePresheaf.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (hX : IsAlgebraicSpace X) (hY : IsAlgebraicSpace Y) (hS : IsAlgebraicSpace S) :
    IsAlgebraicSpace (Limits.pullback f g) where
  isSheaf := isSheaf_pullback f g hX.isSheaf hY.isSheaf hS.isSheaf
  representableDiagonal := representableDiagonal_of_isPullback
    (IsPullback.of_hasPullback f g)
    hX.representableDiagonal hY.representableDiagonal hS.representableDiagonal
  exists_etaleAtlas := by
    obtain ⟨U, a, ha⟩ := hX.exists_etaleAtlas
    obtain ⟨V, b, hb⟩ := hY.exists_etaleAtlas
    exact ⟨_, _, etaleAtlas_pullback_factor f g hS.representableDiagonal ha hb⟩

/-- `IsAlgebraicSpace` is closed under pullbacks (`WalkingCospan`-shaped limits) in
`SchemePresheaf.{u}`. -/
scoped instance instIsClosedUnderPullbacksIsAlgebraicSpace :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u}) WalkingCospan where
  limitsOfShape_le := by
    rintro P ⟨h⟩
    have := h.hasLimit
    let D := h.diag
    let e : D ≅ cospan (D.map WalkingCospan.Hom.inl) (D.map WalkingCospan.Hom.inr) :=
      diagramIsoCospan D
    have hlim : IsAlgebraicSpace (limit D) :=
      (isAlgebraicSpace_pullback _ _ (h.prop_diag_obj (.some .left))
        (h.prop_diag_obj (.some .right)) (h.prop_diag_obj .none)).of_iso
        (HasLimit.isoOfNatIso e).symm
    exact hlim.of_iso (h.isLimit.conePointUniqueUpToIso (limit.isLimit D)).symm

/-- Inclusion of algebraic spaces into scheme presheaves creates pullbacks. -/
scoped instance instCreatesPullbacksToPresheaf :
    CreatesLimitsOfShape WalkingCospan TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.{u} :=
  inferInstance

/-- The category of algebraic spaces `AlgSpace.{u}` has all pullbacks. -/
theorem hasPullbacks : HasPullbacks TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
  inferInstance

/-- Scoped `HasPullbacks` instance for `AlgSpace.{u}`. -/
scoped instance instHasPullbacksAlgSpace :
    HasPullbacks TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
  hasPullbacks

/-- Inclusion `AlgSpace.toPresheaf` preserves pullbacks. -/
scoped instance instPreservesPullbacksToPresheaf :
    PreservesLimitsOfShape WalkingCospan
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.{u} :=
  inferInstance

/-- The scheme embedding `AlgSpace.ofScheme` preserves pullbacks. -/
scoped instance instPreservesPullbacksOfScheme :
    PreservesLimitsOfShape WalkingCospan
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.{u} := by
  have hcomp : PreservesLimitsOfShape WalkingCospan
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.{u} ⋙
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.{u}) :=
    preservesLimitsOfShape_of_natIso
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofSchemeCompToPresheafIso.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.{u}
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.{u}

/-- Canonical isomorphism identifying the embedded fiber product of schemes with the fiber product
in `AlgSpace.{u}`. -/
@[expose] def ofSchemePullbackIso {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Limits.pullback f g) ≅
      Limits.pullback (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f)
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g) :=
  PreservesPullback.iso TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme f g

end FiberProducts

/-! ### 2. Underlying Zariski topological space `Point X` (`|X|`) -/

section UnderlyingSpace

/-- A field-valued point of an algebraic space `X : AlgSpace.{u}`: a field `K : Type u` together
with a morphism `Spec K ⟶ X`. -/
structure FieldPoint (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) : Type (u + 1) where
  /-- Underlying field carrier in `Type u`. -/
  field : Type u
  /-- Field structure on `field`. -/
  isFieldInst : Field field
  /-- Morphism `Spec (.of field) ⟶ X` in `AlgSpace.{u}`. -/
  mor : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of field)) ⟶ X

attribute [instance] FieldPoint.isFieldInst

/-- Two field-valued points `(K₁, x₁)` and `(K₂, x₂)` of `X` are equivalent if they agree after
pulling back to a common field extension `L : Type u`. -/
@[expose] def FieldPoint.Rel {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (p q : FieldPoint X) : Prop :=
  ∃ (L : Type u) (_ : Field L) (i₁ : CommRingCat.of p.field ⟶ CommRingCat.of L)
    (i₂ : CommRingCat.of q.field ⟶ CommRingCat.of L),
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map i₁) ≫ p.mor =
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map i₂) ≫ q.mor

private theorem FieldPoint.rel_refl {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (p : FieldPoint X) : FieldPoint.Rel p p :=
  ⟨p.field, p.isFieldInst, 𝟙 _, 𝟙 _, rfl⟩

private theorem FieldPoint.rel_symm {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    {p q : FieldPoint X} (h : FieldPoint.Rel p q) : FieldPoint.Rel q p := by
  obtain ⟨L, hL, i₁, i₂, heq⟩ := h
  exact ⟨L, hL, i₂, i₁, heq.symm⟩

private theorem FieldPoint.rel_trans {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    {p q r : FieldPoint X} (h₁ : FieldPoint.Rel p q) (h₂ : FieldPoint.Rel q r) :
    FieldPoint.Rel p r := by
  obtain ⟨L₁, hL₁, i₁, j₁, heq₁⟩ := h₁
  obtain ⟨L₂, hL₂, j₂, i₃, heq₂⟩ := h₂
  -- Step 1: Take the pushout ring `L₁ ⊗_{q.field} L₂`, which is nontrivial over a field.
  let R : CommRingCat.{u} := Limits.pushout j₁ j₂
  have hN : Nontrivial R :=
    CommRingCat.nontrivial_of_isPushout_of_isField
      (Field.toIsField (R := q.field)) (IsPushout.of_hasPushout j₁ j₂)
  -- Step 2: Quotient by a maximal ideal `m ⊂ R` to obtain a common field extension `R ⧸ m`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let fL : Field (R ⧸ m) := Ideal.Quotient.field m
  let π : R ⟶ CommRingCat.of (R ⧸ m) := CommRingCat.ofHom (Ideal.Quotient.mk m)
  have hmid : j₁ ≫ (Limits.pushout.inl j₁ j₂ ≫ π) = j₂ ≫ (Limits.pushout.inr j₁ j₂ ≫ π) := by
    simp only [← Category.assoc, Limits.pushout.condition]
  refine ⟨R ⧸ m, fL, i₁ ≫ (Limits.pushout.inl j₁ j₂ ≫ π), i₃ ≫ (Limits.pushout.inr j₁ j₂ ≫ π), ?_⟩
  let F := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme
  calc F.map (Spec.map (i₁ ≫ (Limits.pushout.inl j₁ j₂ ≫ π))) ≫ p.mor
      = F.map (Spec.map (Limits.pushout.inl j₁ j₂ ≫ π)) ≫ (F.map (Spec.map i₁) ≫ p.mor) := by
        rw [_root_.AlgebraicGeometry.Spec.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    _ = F.map (Spec.map (j₁ ≫ (Limits.pushout.inl j₁ j₂ ≫ π))) ≫ q.mor := by
        rw [heq₁, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          ← _root_.AlgebraicGeometry.Spec.map_comp]
    _ = F.map (Spec.map (Limits.pushout.inr j₁ j₂ ≫ π)) ≫ (F.map (Spec.map j₂) ≫ q.mor) := by
        rw [hmid, _root_.AlgebraicGeometry.Spec.map_comp, CategoryTheory.Functor.map_comp,
          Category.assoc]
    _ = F.map (Spec.map (i₃ ≫ (Limits.pushout.inr j₁ j₂ ≫ π))) ≫ r.mor := by
        rw [heq₂, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          ← _root_.AlgebraicGeometry.Spec.map_comp]

/-- The equivalence relation `Setoid (FieldPoint X)` on field-valued points of `X`. -/
def FieldPoint.setoid (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    Setoid (FieldPoint X) where
  r := FieldPoint.Rel
  iseqv := ⟨FieldPoint.rel_refl, FieldPoint.rel_symm, FieldPoint.rel_trans⟩

end UnderlyingSpace

end AlgebraicGeometry.AlgSpace

namespace PaperLib.AlgebraicGeometry.AlgSpace

open _root_.AlgebraicGeometry

/-- The underlying relation of `FieldPoint.setoid X` is `FieldPoint.Rel`. -/
theorem FieldPoint.setoid_r (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    (_root_.AlgebraicGeometry.AlgSpace.FieldPoint.setoid X).r =
      _root_.AlgebraicGeometry.AlgSpace.FieldPoint.Rel := by
  rfl

/-- Characterization of `FieldPoint.Rel p q`. -/
theorem FieldPoint.rel_iff {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (p q : _root_.AlgebraicGeometry.AlgSpace.FieldPoint X) :
    _root_.AlgebraicGeometry.AlgSpace.FieldPoint.Rel p q ↔
      ∃ (L : Type u) (_ : Field L) (i₁ : CommRingCat.of p.field ⟶ CommRingCat.of L)
        (i₂ : CommRingCat.of q.field ⟶ CommRingCat.of L),
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map i₁) ≫ p.mor =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map i₂) ≫ q.mor :=
  Iff.rfl

end PaperLib.AlgebraicGeometry.AlgSpace

namespace AlgebraicGeometry.AlgSpace

section UnderlyingSpace

/-- The underlying set of points `|X|` of an algebraic space `X` (Stacks Tag 03BT). -/
def Point (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) : Type (u + 1) :=
  Quotient (FieldPoint.setoid X)

/-- Canonical point in `Point X` represented by a morphism `Spec (.of K) ⟶ X` from a field `K`. -/
def mkPoint {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (K : Type u) [Field K]
    (x : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of K)) ⟶ X) : Point X :=
  Quotient.mk (FieldPoint.setoid X) ⟨K, inferInstance, x⟩

/-- Elimination principle for `Point X` into `Prop`. -/
theorem Point.ind {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    {motive : Point X → Prop}
    (h : ∀ (K : Type u) [Field K]
      (x : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of K)) ⟶ X),
      motive (mkPoint K x))
    (p : Point X) : motive p :=
  Quotient.inductionOn p fun q ↦ @h q.field q.isFieldInst q.mor

/-- Exact equality criterion for field-valued points `mkPoint K₁ x₁ = mkPoint K₂ x₂` in
`Point X`. -/
theorem mkPoint_eq_iff {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    {x₁ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of K₁)) ⟶ X}
    {x₂ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of K₂)) ⟶ X} :
    mkPoint K₁ x₁ = mkPoint K₂ x₂ ↔
      ∃ (L : Type u) (_ : Field L) (i₁ : CommRingCat.of K₁ ⟶ CommRingCat.of L)
        (i₂ : CommRingCat.of K₂ ⟶ CommRingCat.of L),
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map i₁) ≫ x₁ =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map i₂) ≫ x₂ :=
  Quotient.eq (r := FieldPoint.setoid X)

/-- Functorial map `|f| : |Y| → |X|` on underlying points induced by a morphism `f : Y ⟶ X` in
`AlgSpace.{u}`. -/
def homPointMap {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    Point Y → Point X :=
  Quotient.map (fun p ↦ ⟨p.field, p.isFieldInst, p.mor ≫ f⟩) fun p q ⟨L, hL, i₁, i₂, heq⟩ ↦
    ⟨L, hL, i₁, i₂, by rw [← Category.assoc, heq, Category.assoc]⟩

/-- `homPointMap f` acts on `mkPoint K y` by postcomposition with `f`. -/
@[simp]
theorem homPointMap_mkPoint {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X)
    (K : Type u) [Field K]
    (y : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of K)) ⟶ Y) :
    homPointMap f (mkPoint K y) = mkPoint K (y ≫ f) := by
  rfl

/-- `homPointMap` sends identity morphisms to `id`. -/
@[simp]
theorem homPointMap_id (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    homPointMap (𝟙 X) = id := by
  funext x
  refine Quotient.inductionOn x fun p ↦ ?_
  change mkPoint p.field (p.mor ≫ 𝟙 X) = Quotient.mk _ p
  rw [Category.comp_id]
  rfl

/-- `homPointMap` commutes with composition of morphisms in `AlgSpace.{u}`. -/
@[simp]
theorem homPointMap_comp {Z Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) :
    homPointMap (g ≫ f) = homPointMap f ∘ homPointMap g := by
  funext z
  refine Quotient.inductionOn z fun p ↦ ?_
  change mkPoint p.field (p.mor ≫ g ≫ f) = mkPoint p.field ((p.mor ≫ g) ≫ f)
  rw [Category.assoc]

/-- Canonical map sending a point `s : S` of a scheme `S` to `[Spec κ(s) ⟶ S]` in
`Point (AlgSpace.ofScheme.obj S)`. -/
@[expose] def schemeToPoint (S : Scheme.{u}) (s : S) :
    Point (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S) :=
  mkPoint (S.residueField s)
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (S.fromSpecResidueField s))

/-- For any morphism `a : AlgSpace.ofScheme.obj T ⟶ X` from a scheme `T`, sending `t : T` to
`homPointMap a (schemeToPoint T t)` gives a point of `X`. -/
@[expose] def chartPointMap {T : Scheme.{u}} {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ X) (t : T) : Point X :=
  homPointMap a (schemeToPoint T t)

/-- Formula for `schemeToPoint S s` as a residue-field point. -/
theorem schemeToPoint_eq (S : Scheme.{u}) (s : S) :
    schemeToPoint S s =
      mkPoint (S.residueField s)
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (S.fromSpecResidueField s)) := by
  rfl

/-- Formula for `chartPointMap a t` as a residue-field point postcomposed with `a`. -/
theorem chartPointMap_eq {T : Scheme.{u}} {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ X) (t : T) :
    chartPointMap a t =
      mkPoint (T.residueField t)
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
          (T.fromSpecResidueField t) ≫ a) := by
  rfl

/-- A subset `W : Set (Point X)` is Zariski open if its preimage under every scheme-representable
étale chart `a : ofScheme T ⟶ X` is open in `T` (Stacks Tag 03BW). -/
@[expose] def IsOpenPointSet {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (W : Set (Point X)) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ X),
    MorphismProperty.presheaf @Etale a.hom → IsOpen (chartPointMap a ⁻¹' W)

/-- The Zariski topological space structure on `Point X`. -/
scoped instance instTopologicalSpacePoint (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    TopologicalSpace (Point X) where
  IsOpen W := ∀ ⦃T : Scheme.{u}⦄
    (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ X),
    MorphismProperty.presheaf @Etale a.hom → IsOpen (chartPointMap a ⁻¹' W)
  isOpen_univ _ _ _ := isOpen_univ
  isOpen_inter _ _ h₁ h₂ _ a ha := (h₁ a ha).inter (h₂ a ha)
  isOpen_sUnion S hS _ a ha := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun W hW ↦ hS W hW a ha

/-- Characterization of open sets in `Point X` via `IsOpenPointSet`. -/
@[simp]
theorem isOpen_point_iff {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    {W : Set (Point X)} :
    IsOpen W ↔ IsOpenPointSet W :=
  Iff.rfl

/-- Functoriality of `schemeToPoint` under embedded morphisms of schemes. -/
@[simp]
theorem homPointMap_ofScheme_apply {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    homPointMap (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f) (schemeToPoint Y y) =
      schemeToPoint X (f y) := by
  apply Quotient.sound
  refine ⟨Y.residueField y, inferInstance, 𝟙 (Y.residueField y), f.residueFieldMap y, ?_⟩
  change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map (𝟙 (Y.residueField y))) ≫
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Y.fromSpecResidueField y) ≫
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f =
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map (f.residueFieldMap y)) ≫
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (X.fromSpecResidueField (f y))
  rw [_root_.AlgebraicGeometry.Spec.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

private lemma chartPointMap_comp_ofScheme {V U : Scheme.{u}}
    {X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (p : V ⟶ U) (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U ⟶ X) (v : V) :
    chartPointMap (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map p ≫ a) v =
      chartPointMap a (p v) := by
  simp only [chartPointMap, homPointMap_comp, Function.comp_apply, homPointMap_ofScheme_apply]

/-- Every morphism `f : Y ⟶ X` of algebraic spaces induces a continuous map
`homPointMap f : Point Y → Point X`. -/
theorem continuous_homPointMap {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) : Continuous (homPointMap f) := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_point_iff] at hW ⊢
  intro T a _
  -- Step 1: Pull back an étale atlas `b : yoneda.obj U ⟶ X` along `a ≫ f`.
  obtain ⟨U, b, hb⟩ := X.property.exists_etaleAtlas
  let r := hb.relativelyRepresentable
  let Z : Scheme.{u} := r.pullback (a.hom ≫ f.hom)
  let pT : Z ⟶ T := r.snd (a.hom ≫ f.hom)
  let pU : Z ⟶ U := r.fst' (a.hom ≫ f.hom)
  have hpT_etale : Etale pT := hb.etale_snd (a.hom ≫ f.hom)
  have hpT_surj : Surjective pT := hb.surjective_snd (a.hom ≫ f.hom)
  -- Step 2: Pull back openness of `W` on the chart `U` to `Z` via `pU`.
  let bSpace : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U ⟶ X := ⟨b⟩
  have hWU : IsOpen (chartPointMap bSpace ⁻¹' W) := hW bSpace hb.etale
  have hWZ : IsOpen (pU ⁻¹' (chartPointMap bSpace ⁻¹' W)) := hWU.preimage pU.continuous
  have hcomm : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map pU ≫ bSpace =
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map pT ≫ a ≫ f := by
    apply TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.map_injective
    change yoneda.map pU ≫ b = yoneda.map pT ≫ a.hom ≫ f.hom
    rw [r.map_fst']
    exact r.w (a.hom ≫ f.hom)
  -- Step 3: Descend openness from `Z` to `T` along the étale surjective open map `pT`.
  have hpre_eq : pU ⁻¹' (chartPointMap bSpace ⁻¹' W) =
      pT ⁻¹' (chartPointMap a ⁻¹' (homPointMap f ⁻¹' W)) := by
    ext z
    rw [Set.mem_preimage, Set.mem_preimage, ← chartPointMap_comp_ofScheme, hcomm,
      chartPointMap_comp_ofScheme]
    simp only [chartPointMap, homPointMap_comp, Function.comp_apply, Set.mem_preimage]
  have hpT_open : IsOpenMap pT := pT.isOpenMap
  have himg : pT '' (pT ⁻¹' (chartPointMap a ⁻¹' (homPointMap f ⁻¹' W))) =
      chartPointMap a ⁻¹' (homPointMap f ⁻¹' W) :=
    Set.image_preimage_eq _ hpT_surj.surj
  rw [← himg, ← hpre_eq]
  exact hpT_open _ hWZ

private def pointToScheme (S : Scheme.{u}) :
    Point (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S) → S :=
  Quotient.lift
    (fun p ↦ (S.SpecToEquivOfField p.field
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage p.mor)).1)
    fun p q ⟨L, hL, i₁, i₂, heq⟩ ↦ by
      let f₁ := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage p.mor
      let f₂ := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage q.mor
      have hf : Spec.map i₁ ≫ f₁ = Spec.map i₂ ≫ f₂ :=
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_injective (by
          simpa [f₁, f₂] using heq)
      have h1 := (S.SpecToEquivOfField p.field).symm_apply_apply f₁
      have h2 := (S.SpecToEquivOfField q.field).symm_apply_apply f₂
      rw [Scheme.SpecToEquivOfField_symm_apply] at h1 h2
      let ptL : Spec (.of L) := IsLocalRing.closedPoint L
      have eval_eq := congrArg (fun φ : Spec (.of L) ⟶ S ↦ φ ptL) hf
      rw [← h1, ← h2] at eval_eq
      simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at eval_eq
      exact eval_eq

/-- Canonical bijection between the underlying carrier of a scheme `S` and
`Point (AlgSpace.ofScheme.obj S)`. -/
def schemePointEquiv (S : Scheme.{u}) :
    S ≃ Point (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S) where
  toFun := schemeToPoint S
  invFun := pointToScheme S
  left_inv s := by
    dsimp only [schemeToPoint, mkPoint, pointToScheme, Quotient.lift_mk]
    rw [Functor.preimage_map]
    let pt : Spec (.of (S.residueField s)) := IsLocalRing.closedPoint (S.residueField s)
    have h := (S.SpecToEquivOfField (S.residueField s)).symm_apply_apply
      (S.fromSpecResidueField s)
    rw [Scheme.SpecToEquivOfField_symm_apply] at h
    have eval_eq := congrArg (fun φ : Spec (.of (S.residueField s)) ⟶ S ↦ φ pt) h
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at eval_eq
    exact eval_eq.trans (Scheme.fromSpecResidueField_apply s pt)
  right_inv x := by
    refine Quotient.inductionOn x fun p ↦ ?_
    let f := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage p.mor
    let xf := S.SpecToEquivOfField p.field f
    have hf : Spec.map xf.2 ≫ S.fromSpecResidueField xf.1 = f :=
      (S.SpecToEquivOfField p.field).symm_apply_apply f
    apply Quotient.sound
    refine ⟨p.field, p.isFieldInst, xf.2, 𝟙 (CommRingCat.of p.field), ?_⟩
    change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Spec.map xf.2) ≫
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (S.fromSpecResidueField xf.1) =
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
          (Spec.map (𝟙 (CommRingCat.of p.field))) ≫
        p.mor
    rw [_root_.AlgebraicGeometry.Spec.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← CategoryTheory.Functor.map_comp, hf, Functor.map_preimage]

/-- Canonical homeomorphism `S ≃ₜ Point (AlgSpace.ofScheme.obj S)` identifying the Zariski topology
of any scheme `S` with the algebraic-space Zariski topology on `Point (AlgSpace.ofScheme.obj S)`. -/
def schemePointHomeomorph (S : Scheme.{u}) :
    S ≃ₜ Point (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S) where
  toEquiv := schemePointEquiv S
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_point_iff] at hW
    have hid : MorphismProperty.presheaf @Etale
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (𝟙 S)).hom := by
      rw [TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
      exact MorphismProperty.relative_map (inferInstance : Etale (𝟙 S))
    have hopen := hW (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (𝟙 S)) hid
    have heq : chartPointMap (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (𝟙 S)) ⁻¹' W =
        schemeToPoint S ⁻¹' W := by
      ext s
      simp only [Set.mem_preimage, chartPointMap, CategoryTheory.Functor.map_id, homPointMap_id,
        id_eq]
    change IsOpen (schemeToPoint S ⁻¹' W)
    rwa [← heq]
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_point_iff]
    intro T a _
    let a₀ : T ⟶ S := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage a
    have ha₀ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map a₀ = a :=
      Functor.map_preimage _ a
    have heq : chartPointMap a ⁻¹' (pointToScheme S ⁻¹' U) = a₀ ⁻¹' U := by
      ext t
      rw [Set.mem_preimage, Set.mem_preimage, chartPointMap, ← ha₀, homPointMap_ofScheme_apply]
      change (schemePointEquiv S).symm (schemePointEquiv S (a₀ t)) ∈ U ↔ t ∈ a₀ ⁻¹' U
      rw [Equiv.symm_apply_apply, Set.mem_preimage]
    change IsOpen (chartPointMap a ⁻¹' (pointToScheme S ⁻¹' U))
    rw [heq]
    exact hU.preimage a₀.continuous

end UnderlyingSpace

end AlgebraicGeometry.AlgSpace

namespace PaperLib.AlgebraicGeometry.AlgSpace

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.AlgSpace

/-- Forward evaluation of `schemePointEquiv S`. -/
theorem schemePointEquiv_apply (S : _root_.AlgebraicGeometry.Scheme.{u}) (s : S) :
    _root_.AlgebraicGeometry.AlgSpace.schemePointEquiv S s =
      _root_.AlgebraicGeometry.AlgSpace.schemeToPoint S s := by
  rfl

/-- Forward evaluation of `schemePointHomeomorph S`. -/
theorem schemePointHomeomorph_apply (S : _root_.AlgebraicGeometry.Scheme.{u}) (s : S) :
    _root_.AlgebraicGeometry.AlgSpace.schemePointHomeomorph S s =
      _root_.AlgebraicGeometry.AlgSpace.schemeToPoint S s := by
  rfl

/-- Underlying equivalence of `schemePointHomeomorph S`. -/
theorem schemePointHomeomorph_toEquiv (S : _root_.AlgebraicGeometry.Scheme.{u}) :
    (_root_.AlgebraicGeometry.AlgSpace.schemePointHomeomorph S).toEquiv =
      _root_.AlgebraicGeometry.AlgSpace.schemePointEquiv S := by
  rfl

end PaperLib.AlgebraicGeometry.AlgSpace

namespace AlgebraicGeometry.AlgSpace

/-! ### 3. Morphism and object classes on `AlgSpace.{u}` -/

section MorphismAndObjectClasses

/-- A morphism `f : Y ⟶ X` in `AlgSpace.{u}` satisfies `IsRepresentableHomProp P` if `f` is
representable by schemes and every base change of `f` to a scheme satisfies `P`. -/
def IsRepresentableHomProp (P : MorphismProperty Scheme.{u})
    {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  MorphismProperty.presheaf P f.hom

/-- Open immersions of algebraic spaces (representable by open immersions of schemes). -/
def IsOpenImmersionHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsRepresentableHomProp @IsOpenImmersion f

/-- Closed immersions of algebraic spaces (representable by closed immersions of schemes). -/
def IsClosedImmersionHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsRepresentableHomProp @IsClosedImmersion f

/-- Affine morphisms of algebraic spaces (representable by affine morphisms of schemes). -/
def IsAffineHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsRepresentableHomProp @AlgebraicGeometry.IsAffineHom f

/-- Scheme morphism property characterizing quasi-affine morphisms of schemes (every pullback along
a morphism from an affine scheme is a quasi-affine scheme). -/
def SchemeQuasiAffineHom : MorphismProperty Scheme.{u} :=
  fun _ X f ↦ QuasiCompact f ∧ IsSeparated f ∧
    ∀ (R : CommRingCat.{u}) (g : Spec R ⟶ X), (Limits.pullback f g).IsQuasiAffine

/-- Quasi-affine morphisms of algebraic spaces (Stacks Tag 03W6). -/
def IsQuasiAffineHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsRepresentableHomProp SchemeQuasiAffineHom f

/-- Finite morphisms of algebraic spaces (representable by finite morphisms of schemes). -/
def IsFiniteHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsRepresentableHomProp @AlgebraicGeometry.IsFinite f

/-- Étale-local morphism property on `AlgSpace.{u}` (Stacks Lemma 66.16.3, Tag 036K): there exists
an étale atlas `a : h_U ⟶ Y` such that `a ≫ f.hom : h_U ⟶ X` is representable by `P`-morphisms of
schemes. -/
def IsEtaleLocalHom (P : MorphismProperty Scheme.{u})
    {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ Y.obj),
    EtaleAtlas a ∧ MorphismProperty.presheaf P (a ≫ f.hom)

/-- Étale morphisms of algebraic spaces. -/
def IsEtaleHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsEtaleLocalHom @Etale f

/-- Flat morphisms of algebraic spaces. -/
def IsFlatHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsEtaleLocalHom @Flat f

/-- Smooth morphisms of algebraic spaces. -/
def IsSmoothHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsEtaleLocalHom @Smooth f

/-- Morphisms locally of finite type between algebraic spaces. -/
def IsLocallyOfFiniteTypeHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) : Prop :=
  IsEtaleLocalHom @LocallyOfFiniteType f

/-- Morphisms locally of finite presentation between algebraic spaces. -/
def IsLocallyOfFinitePresentationHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) : Prop :=
  IsEtaleLocalHom @LocallyOfFinitePresentation f

/-- Surjective morphisms of algebraic spaces (`|Y| → |X|` is surjective, Stacks Tag 03BW). -/
def IsSurjectiveHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  Function.Surjective (homPointMap f)

/-- Faithfully flat morphisms of algebraic spaces (flat and surjective). -/
def IsFaithfullyFlatHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsFlatHom f ∧ IsSurjectiveHom f

/-- Separated morphisms of algebraic spaces: the relative diagonal `Y ⟶ Y ×_X Y` is a closed
immersion (Stacks Tag 03HK). -/
def IsSeparatedHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsClosedImmersionHom (Limits.pullback.diagonal f)

/-- Quasi-compact morphisms of algebraic spaces: every base change to an affine scheme admits an
étale atlas from a quasi-compact scheme (Stacks Tag 03G1). -/
def IsQuasiCompactHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  ∀ (R : CommRingCat.{u})
    (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec R) ⟶ X),
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ (Limits.pullback f g).obj),
      CompactSpace U ∧ EtaleAtlas a

/-- Universally closed morphisms of algebraic spaces: for every morphism `g : Z ⟶ X`, the
base-change map `|Y ×_X Z| → |Z|` is closed (Stacks Tag 03H3). -/
def IsUniversallyClosedHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) : Prop :=
  ∀ ⦃Z : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}⦄ (g : Z ⟶ X),
    IsClosedMap (homPointMap (Limits.pullback.snd f g))

/-- Proper morphisms of algebraic spaces: separated, quasi-compact, locally of finite type, and
universally closed (Stacks Tag 03YD). -/
def IsProperHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsSeparatedHom f ∧ IsQuasiCompactHom f ∧ IsLocallyOfFiniteTypeHom f ∧ IsUniversallyClosedHom f

/-- Quasi-compact and quasi-separated (qcqs) algebraic spaces (Stacks Tags 03G1 & 03GI). -/
def IsQcqsSpace (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) : Prop :=
  (∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ X.obj), CompactSpace U ∧ EtaleAtlas a) ∧
    MorphismProperty.presheaf @QuasiCompact (Limits.diag X.obj)

/-- Locally Noetherian algebraic spaces: every étale scheme chart is locally Noetherian
(Stacks Tag 03E9). -/
def IsLocallyNoetherianSpace (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) : Prop :=
  ∀ ⦃U : Scheme.{u}⦄ (a : yoneda.obj U ⟶ X.obj),
    MorphismProperty.presheaf @Etale a → IsLocallyNoetherian U

/-- Noetherian algebraic spaces: qcqs and locally Noetherian (Stacks Tag 03E9). -/
def IsNoetherianSpace (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) : Prop :=
  IsQcqsSpace X ∧ IsLocallyNoetherianSpace X

/-- Regular algebraic spaces: every étale scheme chart is a regular scheme (Stacks Tag 03E4). -/
def IsRegularSpace (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) : Prop :=
  ∀ ⦃U : Scheme.{u}⦄ (a : yoneda.obj U ⟶ X.obj),
    MorphismProperty.presheaf @Etale a → TauCeti.AlgebraicGeometry.IsRegular U

/-- Gorenstein algebraic spaces: locally Noetherian with Iwanaga--Gorenstein local rings on all
étale scheme charts (Stacks Tag 0AWX). -/
def IsGorensteinSpace (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) : Prop :=
  IsLocallyNoetherianSpace X ∧
    ∀ ⦃U : Scheme.{u}⦄ (a : yoneda.obj U ⟶ X.obj),
      MorphismProperty.presheaf @Etale a → ∀ x : U, TauCeti.IsIwanagaGorenstein (U.presheaf.stalk x)

/-- Gorenstein morphisms of algebraic spaces: flat, locally of finite presentation, with Gorenstein
geometric/field fibers (Stacks Tag 0C02). -/
def IsGorensteinHom {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) : Prop :=
  IsFlatHom f ∧ IsLocallyOfFinitePresentationHom f ∧
    ∀ (K : Type u) [Field K]
      (x : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of K)) ⟶ X),
      IsGorensteinSpace (Limits.pullback f x)

/-- Characterization of `IsRepresentableHomProp P f` in terms of `MorphismProperty.presheaf`. -/
theorem isRepresentableHomProp_iff {P : MorphismProperty Scheme.{u}}
    {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsRepresentableHomProp P f ↔ MorphismProperty.presheaf P f.hom :=
  Iff.rfl

/-- Characterization of `IsEtaleLocalHom P f` via an étale atlas on the source. -/
theorem isEtaleLocalHom_iff {P : MorphismProperty Scheme.{u}}
    {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsEtaleLocalHom P f ↔
      ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ Y.obj),
        EtaleAtlas a ∧ MorphismProperty.presheaf P (a ≫ f.hom) :=
  Iff.rfl

/-- Characterization of `IsEtaleHom f` as `IsEtaleLocalHom @Etale f`. -/
theorem isEtaleHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsEtaleHom f ↔ IsEtaleLocalHom @Etale f :=
  Iff.rfl

/-- Characterization of `IsFlatHom f` as `IsEtaleLocalHom @Flat f`. -/
theorem isFlatHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsFlatHom f ↔ IsEtaleLocalHom @Flat f :=
  Iff.rfl

/-- Characterization of `IsSmoothHom f` as `IsEtaleLocalHom @Smooth f`. -/
theorem isSmoothHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsSmoothHom f ↔ IsEtaleLocalHom @Smooth f :=
  Iff.rfl

/-- Characterization of `IsLocallyOfFiniteTypeHom f` as
`IsEtaleLocalHom @LocallyOfFiniteType f`. -/
theorem isLocallyOfFiniteTypeHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) :
    IsLocallyOfFiniteTypeHom f ↔ IsEtaleLocalHom @LocallyOfFiniteType f :=
  Iff.rfl

/-- Characterization of `IsLocallyOfFinitePresentationHom f` as
`IsEtaleLocalHom @LocallyOfFinitePresentation f`. -/
theorem isLocallyOfFinitePresentationHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) :
    IsLocallyOfFinitePresentationHom f ↔ IsEtaleLocalHom @LocallyOfFinitePresentation f :=
  Iff.rfl

/-- Characterization of `IsSurjectiveHom f` via surjectivity of `homPointMap f`. -/
theorem isSurjectiveHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsSurjectiveHom f ↔ Function.Surjective (homPointMap f) :=
  Iff.rfl

/-- Characterization of `IsFaithfullyFlatHom f` as flat and surjective. -/
theorem isFaithfullyFlatHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsFaithfullyFlatHom f ↔ IsFlatHom f ∧ IsSurjectiveHom f :=
  Iff.rfl

/-- Characterization of `IsSeparatedHom f` via closed-immersion relative diagonal. -/
theorem isSeparatedHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsSeparatedHom f ↔ IsClosedImmersionHom (Limits.pullback.diagonal f) :=
  Iff.rfl

/-- Characterization of `IsProperHom f` as separated, quasi-compact, locally of finite type, and
universally closed. -/
theorem isProperHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsProperHom f ↔
      IsSeparatedHom f ∧ IsQuasiCompactHom f ∧ IsLocallyOfFiniteTypeHom f ∧
        IsUniversallyClosedHom f :=
  Iff.rfl

/-- Characterization of `IsNoetherianSpace X` as qcqs and locally Noetherian. -/
theorem isNoetherianSpace_iff (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    IsNoetherianSpace X ↔ IsQcqsSpace X ∧ IsLocallyNoetherianSpace X :=
  Iff.rfl

/-- Characterization of `IsGorensteinSpace X` via locally Noetherian and Iwanaga–Gorenstein
chart stalks. -/
theorem isGorensteinSpace_iff (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    IsGorensteinSpace X ↔
      IsLocallyNoetherianSpace X ∧
        ∀ ⦃U : Scheme.{u}⦄ (a : yoneda.obj U ⟶ X.obj),
          MorphismProperty.presheaf @Etale a →
            ∀ x : U, TauCeti.IsIwanagaGorenstein (U.presheaf.stalk x) :=
  Iff.rfl

/-- Characterization of `IsGorensteinHom f` via flatness, local finite presentation, and
Gorenstein field fibers. -/
theorem isGorensteinHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    IsGorensteinHom f ↔
      IsFlatHom f ∧ IsLocallyOfFinitePresentationHom f ∧
        ∀ (K : Type u) [Field K]
          (x : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of K)) ⟶ X),
          IsGorensteinSpace (Limits.pullback f x) :=
  Iff.rfl

end MorphismAndObjectClasses

end AlgebraicGeometry.AlgSpace

namespace PaperLib.AlgebraicGeometry.AlgSpace

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.AlgSpace

/-- Characterization of `IsOpenImmersionHom f` as representability by scheme open immersions. -/
theorem isOpenImmersionHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.AlgSpace.IsOpenImmersionHom f ↔
      _root_.AlgebraicGeometry.AlgSpace.IsRepresentableHomProp @IsOpenImmersion f :=
  Iff.rfl

/-- Characterization of `IsClosedImmersionHom f` as representability by scheme closed
immersions. -/
theorem isClosedImmersionHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.AlgSpace.IsClosedImmersionHom f ↔
      _root_.AlgebraicGeometry.AlgSpace.IsRepresentableHomProp @IsClosedImmersion f :=
  Iff.rfl

/-- Characterization of `IsAffineHom f` as representability by affine scheme morphisms. -/
theorem isAffineHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.AlgSpace.IsAffineHom f ↔
      _root_.AlgebraicGeometry.AlgSpace.IsRepresentableHomProp
        @_root_.AlgebraicGeometry.IsAffineHom f :=
  Iff.rfl

/-- Characterization of `SchemeQuasiAffineHom f` on scheme morphisms. -/
theorem schemeQuasiAffineHom_iff {Y X : _root_.AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.AlgSpace.SchemeQuasiAffineHom f ↔
      QuasiCompact f ∧ IsSeparated f ∧
        ∀ (R : CommRingCat.{u}) (g : Spec R ⟶ X), (Limits.pullback f g).IsQuasiAffine :=
  Iff.rfl

/-- Characterization of `IsQuasiAffineHom f` as representability by `SchemeQuasiAffineHom`. -/
theorem isQuasiAffineHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.AlgSpace.IsQuasiAffineHom f ↔
      _root_.AlgebraicGeometry.AlgSpace.IsRepresentableHomProp
        _root_.AlgebraicGeometry.AlgSpace.SchemeQuasiAffineHom f :=
  Iff.rfl

/-- Characterization of `IsFiniteHom f` as representability by finite scheme morphisms. -/
theorem isFiniteHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.AlgSpace.IsFiniteHom f ↔
      _root_.AlgebraicGeometry.AlgSpace.IsRepresentableHomProp
        @_root_.AlgebraicGeometry.IsFinite f :=
  Iff.rfl

/-- Characterization of `IsQuasiCompactHom f` via quasi-compact étale atlases on affine
base changes. -/
theorem isQuasiCompactHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.AlgSpace.IsQuasiCompactHom f ↔
      ∀ (R : CommRingCat.{u})
        (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec R) ⟶ X),
        ∃ (U : _root_.AlgebraicGeometry.Scheme.{u})
          (a : yoneda.obj U ⟶ (Limits.pullback f g).obj),
          CompactSpace U ∧ EtaleAtlas a :=
  Iff.rfl

/-- Characterization of `IsUniversallyClosedHom f` via closedness of base-change point maps. -/
theorem isUniversallyClosedHom_iff {Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.AlgSpace.IsUniversallyClosedHom f ↔
      ∀ ⦃Z : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}⦄ (g : Z ⟶ X),
        IsClosedMap (_root_.AlgebraicGeometry.AlgSpace.homPointMap (Limits.pullback.snd f g)) :=
  Iff.rfl

/-- Characterization of `IsQcqsSpace X` via a quasi-compact étale atlas and quasi-compact
diagonal. -/
theorem isQcqsSpace_iff (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    _root_.AlgebraicGeometry.AlgSpace.IsQcqsSpace X ↔
      (∃ (U : _root_.AlgebraicGeometry.Scheme.{u}) (a : yoneda.obj U ⟶ X.obj),
          CompactSpace U ∧ EtaleAtlas a) ∧
        MorphismProperty.presheaf @QuasiCompact (Limits.diag X.obj) :=
  Iff.rfl

/-- Characterization of `IsLocallyNoetherianSpace X` on étale scheme charts. -/
theorem isLocallyNoetherianSpace_iff (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    _root_.AlgebraicGeometry.AlgSpace.IsLocallyNoetherianSpace X ↔
      ∀ ⦃U : _root_.AlgebraicGeometry.Scheme.{u}⦄ (a : yoneda.obj U ⟶ X.obj),
        MorphismProperty.presheaf @Etale a → IsLocallyNoetherian U :=
  Iff.rfl

/-- Characterization of `IsRegularSpace X` on étale scheme charts. -/
theorem isRegularSpace_iff (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    _root_.AlgebraicGeometry.AlgSpace.IsRegularSpace X ↔
      ∀ ⦃U : _root_.AlgebraicGeometry.Scheme.{u}⦄ (a : yoneda.obj U ⟶ X.obj),
        MorphismProperty.presheaf @Etale a → TauCeti.AlgebraicGeometry.IsRegular U :=
  Iff.rfl

end PaperLib.AlgebraicGeometry.AlgSpace

namespace AlgebraicGeometry.AlgSpace

/-! ### 4. Permanence, scheme compatibility, and witnesses -/

section PermanenceAndBridges

/-- Identity morphisms satisfy `IsEtaleLocalHom P` whenever `@Etale ≤ P`. -/
theorem isEtaleLocalHom_id {P : MorphismProperty Scheme.{u}} (hEt : @Etale.{u} ≤ P)
    (X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    IsEtaleLocalHom P (𝟙 X) := by
  obtain ⟨U, a, ha⟩ := X.property.exists_etaleAtlas
  refine ⟨U, a, ha, ?_⟩
  change MorphismProperty.presheaf P (a ≫ 𝟙 X.obj)
  rw [Category.comp_id]
  exact MorphismProperty.relative_monotone hEt _ ha.etale

/-- Composition closure of `IsEtaleLocalHom P` for multiplicative base-change-stable scheme morphism
properties `P`. -/
theorem IsEtaleLocalHom.comp {P : MorphismProperty Scheme.{u}}
    [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {Z Y X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    {g : Z ⟶ Y} {f : Y ⟶ X} (hg : IsEtaleLocalHom P g) (hf : IsEtaleLocalHom P f) :
    IsEtaleLocalHom P (g ≫ f) := by
  obtain ⟨UZ, aZ, haZ, hPg⟩ := hg
  obtain ⟨UY, aY, haY, hPf⟩ := hf
  -- Step 1: Pull back the étale atlas `aY : h_{UY} ⟶ Y` along `aZ ≫ g.hom : h_{UZ} ⟶ Y`.
  let rY := haY.relativelyRepresentable
  let W : Scheme.{u} := rY.pullback (aZ ≫ g.hom)
  let pUZ : W ⟶ UZ := rY.snd (aZ ≫ g.hom)
  let pUY : W ⟶ UY := rY.fst' (aZ ≫ g.hom)
  have hpUZ_et : Etale pUZ := haY.etale_snd (aZ ≫ g.hom)
  have hpUZ_surj : Surjective pUZ := haY.surjective_snd (aZ ≫ g.hom)
  have hpb : IsPullback (yoneda.map pUY) (yoneda.map pUZ) aY (aZ ≫ g.hom) :=
    rY.isPullback' (aZ ≫ g.hom)
  -- Step 2: `pUY : W ⟶ UY` is a base change of `aZ ≫ g.hom`, hence satisfies `P`.
  have hpUY_P : P pUY := hPg.property aY (yoneda.map pUZ) pUY hpb.flip
  have : P.IsStableUnderComposition := MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hPC : (MorphismProperty.presheaf P).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := P)
  -- Step 3: Compose `yoneda.map pUZ ≫ aZ` with `(g ≫ f).hom` via `yoneda.map pUY ≫ (aY ≫ f.hom)`.
  refine ⟨W, yoneda.map pUZ ≫ aZ, haZ.yoneda_map_comp pUZ, ?_⟩
  have heq : (yoneda.map pUZ ≫ aZ) ≫ (g ≫ f).hom = yoneda.map pUY ≫ (aY ≫ f.hom) := by
    calc (yoneda.map pUZ ≫ aZ) ≫ (g ≫ f).hom
        = (yoneda.map pUZ ≫ (aZ ≫ g.hom)) ≫ f.hom := by
          change (yoneda.map pUZ ≫ aZ) ≫ g.hom ≫ f.hom = _
          simp only [Category.assoc]
      _ = (yoneda.map pUY ≫ aY) ≫ f.hom := by rw [hpb.w]
      _ = yoneda.map pUY ≫ (aY ≫ f.hom) := by simp only [Category.assoc]
  rw [heq]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map hpUY_P) hPf

/-- Base-change permanence of `IsEtaleLocalHom P` along arbitrary morphisms in `AlgSpace.{u}`. -/
theorem IsEtaleLocalHom.pullback_snd {P : MorphismProperty Scheme.{u}}
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (hEt : @Etale.{u} ≤ P)
    {Y Z X : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} {f : Y ⟶ X} (hf : IsEtaleLocalHom P f)
    (g : Z ⟶ X) :
    IsEtaleLocalHom P (Limits.pullback.snd f g) := by
  obtain ⟨U, a, ha, hPf⟩ := hf
  obtain ⟨V, b, hb⟩ := Z.property.exists_etaleAtlas
  let rX := X.property.representableDiagonal.relativelyRepresentable (a ≫ f.hom)
  let W : Scheme.{u} := rX.pullback (b ≫ g.hom)
  let pV : W ⟶ V := rX.snd (b ≫ g.hom)
  have hpV_P : P pV := hPf.property_snd (b ≫ g.hom)
  let eIso : (Limits.pullback f g).obj ≅ Limits.pullback f.hom g.hom :=
    PreservesPullback.iso TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf f g
  let cXY : yoneda.obj W ⟶ Limits.pullback f.hom g.hom :=
    Limits.pullback.lift (yoneda.map (rX.fst' (b ≫ g.hom)) ≫ a) (yoneda.map pV ≫ b)
      (by rw [rX.map_fst', Category.assoc, Category.assoc]; exact rX.w (b ≫ g.hom))
  have hAtlas : EtaleAtlas cXY :=
    etaleAtlas_pullback_factor f.hom g.hom X.property.representableDiagonal ha hb
  have : P.IsStableUnderComposition := MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : (MorphismProperty.presheaf P).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := P)
  refine ⟨W, cXY ≫ eIso.inv, hAtlas.comp_iso eIso.symm, ?_⟩
  have heq : (cXY ≫ eIso.inv) ≫ (Limits.pullback.snd f g).hom = yoneda.map pV ≫ b := by
    have h1 : eIso.inv ≫ (Limits.pullback.snd f g).hom = Limits.pullback.snd f.hom g.hom :=
      PreservesPullback.iso_inv_snd TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf f g
    rw [Category.assoc, h1]
    exact Limits.pullback.lift_snd _ _ _
  rw [heq]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map hpV_P)
    (MorphismProperty.relative_monotone hEt _ hb.etale)

/-- Every scheme morphism `f₀ : Y₀ ⟶ X₀` satisfying `P` embeds via `AlgSpace.ofScheme` to a morphism
satisfying `IsEtaleLocalHom P`. -/
theorem IsEtaleLocalHom.of_ofScheme {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {Y₀ X₀ : Scheme.{u}} {f₀ : Y₀ ⟶ X₀} (hf₀ : P f₀) :
    IsEtaleLocalHom P (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f₀) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine ⟨Y₀, 𝟙 (yoneda.obj Y₀), EtaleAtlas.of_isIso (𝟙 (yoneda.obj Y₀)), ?_⟩
  change MorphismProperty.presheaf P (𝟙 (yoneda.obj Y₀) ≫ yoneda.map f₀)
  rw [Category.id_comp]
  exact MorphismProperty.relative_map hf₀

/-- Smooth morphisms of schemes embed to smooth morphisms of algebraic spaces. -/
theorem isSmoothHom_ofScheme {Y₀ X₀ : Scheme.{u}} (f₀ : Y₀ ⟶ X₀) [Smooth f₀] :
    IsSmoothHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f₀) :=
  IsEtaleLocalHom.of_ofScheme ‹Smooth f₀›

/-- Exact compatibility of `IsFlatHom` with `AlgebraicGeometry.Flat` on embedded schemes. -/
@[simp]
theorem isFlatHom_ofScheme_iff {Y₀ X₀ : Scheme.{u}} (f₀ : Y₀ ⟶ X₀) :
    IsFlatHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f₀) ↔ Flat f₀ := by
  constructor
  · rintro ⟨U, a, ha, hP⟩
    let a₀ : U ⟶ Y₀ := yoneda.preimage a
    have ha₀ : yoneda.map a₀ = a := yoneda.map_preimage a
    rw [← ha₀] at ha
    obtain ⟨het, hsurj⟩ := (etaleAtlas_yoneda_map_iff a₀).1 ha
    have hP' : MorphismProperty.presheaf @Flat (yoneda.map (a₀ ≫ f₀)) := by
      rw [yoneda.map_comp, ha₀]
      exact hP
    have hcomp : Flat (a₀ ≫ f₀) := MorphismProperty.of_relative_map hP'
    exact Flat.of_comp_surjective a₀ f₀
  · exact IsEtaleLocalHom.of_ofScheme

/-- Exact compatibility of `IsEtaleHom` with `AlgebraicGeometry.Etale` for morphisms of schemes
locally of finite presentation. -/
theorem isEtaleHom_ofScheme_iff {Y₀ X₀ : Scheme.{u}} (f₀ : Y₀ ⟶ X₀)
    [LocallyOfFinitePresentation f₀] :
    IsEtaleHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f₀) ↔ Etale f₀ := by
  constructor
  · rintro ⟨U, a, ha, hP⟩
    let a₀ : U ⟶ Y₀ := yoneda.preimage a
    have ha₀ : yoneda.map a₀ = a := yoneda.map_preimage a
    rw [← ha₀] at ha
    obtain ⟨het, hsurj⟩ := (etaleAtlas_yoneda_map_iff a₀).1 ha
    have hP' : MorphismProperty.presheaf @Etale (yoneda.map (a₀ ≫ f₀)) := by
      rw [yoneda.map_comp, ha₀]
      exact hP
    have hcomp : Etale (a₀ ≫ f₀) := MorphismProperty.of_relative_map hP'
    exact Etale.of_comp_surjective a₀ f₀
  · exact IsEtaleLocalHom.of_ofScheme

/-- Exact compatibility of `IsSurjectiveHom` with `AlgebraicGeometry.Surjective` on schemes. -/
@[simp]
theorem isSurjectiveHom_ofScheme_iff {Y₀ X₀ : Scheme.{u}} (f₀ : Y₀ ⟶ X₀) :
    IsSurjectiveHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f₀) ↔
      Surjective f₀ := by
  rw [IsSurjectiveHom, surjective_iff]
  constructor
  · intro h x
    obtain ⟨py, hpy⟩ := h (schemeToPoint X₀ x)
    let y : Y₀ := (schemePointEquiv Y₀).symm py
    have hy : schemeToPoint Y₀ y = py := (schemePointEquiv Y₀).apply_symm_apply py
    rw [← hy, homPointMap_ofScheme_apply] at hpy
    exact ⟨y, (schemePointEquiv X₀).injective hpy⟩
  · intro h px
    let x : X₀ := (schemePointEquiv X₀).symm px
    obtain ⟨y, hy⟩ := h x
    refine ⟨schemeToPoint Y₀ y, ?_⟩
    rw [homPointMap_ofScheme_apply, hy]
    exact (schemePointEquiv X₀).apply_symm_apply px

/-- Exact compatibility of `IsOpenImmersionHom` with `IsOpenImmersion` on embedded schemes. -/
@[simp]
theorem isOpenImmersionHom_ofScheme_iff {Y₀ X₀ : Scheme.{u}} (f₀ : Y₀ ⟶ X₀) :
    IsOpenImmersionHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f₀) ↔
      IsOpenImmersion f₀ :=
  ⟨fun h ↦ MorphismProperty.of_relative_map h, fun h ↦ MorphismProperty.relative_map h⟩

/-- Exact compatibility of `IsClosedImmersionHom` with `IsClosedImmersion` on embedded schemes. -/
@[simp]
theorem isClosedImmersionHom_ofScheme_iff {Y₀ X₀ : Scheme.{u}} (f₀ : Y₀ ⟶ X₀) :
    IsClosedImmersionHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f₀) ↔
      IsClosedImmersion f₀ :=
  ⟨fun h ↦ MorphismProperty.of_relative_map h, fun h ↦ MorphismProperty.relative_map h⟩

/-- Exact compatibility of `IsAffineHom` with `AlgebraicGeometry.IsAffineHom` on embedded
schemes. -/
@[simp]
theorem isAffineHom_ofScheme_iff {Y₀ X₀ : Scheme.{u}} (f₀ : Y₀ ⟶ X₀) :
    IsAffineHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f₀) ↔
      AlgebraicGeometry.IsAffineHom f₀ :=
  ⟨fun h ↦ MorphismProperty.of_relative_map h, fun h ↦ MorphismProperty.relative_map h⟩

/-- Exact compatibility of `IsRegularSpace` with `TauCeti.AlgebraicGeometry.IsRegular` on embedded
schemes. -/
@[simp]
theorem isRegularSpace_ofScheme_iff (S : Scheme.{u}) :
    IsRegularSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S) ↔
      TauCeti.AlgebraicGeometry.IsRegular S := by
  constructor
  · intro h
    have hid : MorphismProperty.presheaf @Etale (𝟙 (yoneda.obj S)) :=
      MorphismProperty.relative_map (inferInstance : Etale (𝟙 S))
    exact h (𝟙 _) hid
  · intro hS U a ha
    let a' : yoneda.obj U ⟶ yoneda.obj S := a
    let a₀ : U ⟶ S := yoneda.preimage a'
    have ha' : MorphismProperty.presheaf @Etale (yoneda.map a₀) := by
      dsimp only [a₀]
      rw [yoneda.map_preimage]
      exact ha
    have ha₀ : Etale a₀ := MorphismProperty.of_relative_map ha'
    exact TauCeti.AlgebraicGeometry.IsRegular.of_smooth a₀

/-- Concrete witness separating étale/open immersions from surjectivity: for any field `k : Type u`,
`id : Spec k ⟶ Spec k` is étale and surjective whereas `⊥_ Scheme ⟶ Spec k` is an étale open
immersion that is not surjective. -/
theorem exists_algSpace_morphism_witness (k : Type u) [Field k] :
    let S := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Spec (.of k))
    let E := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (⊥_ Scheme.{u})
    let ι : E ⟶ S := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
      (Limits.initial.to (Spec (.of k)))
    IsEtaleHom (𝟙 S) ∧ IsSurjectiveHom (𝟙 S) ∧
      IsEtaleHom ι ∧ IsOpenImmersionHom ι ∧ ¬ IsSurjectiveHom ι := by
  intro S E ι
  have h1 : IsEtaleHom (𝟙 S) := isEtaleLocalHom_id (fun _ _ _ h ↦ h) S
  have h2 : IsSurjectiveHom (𝟙 S) := by
    rw [IsSurjectiveHom, homPointMap_id]
    exact Function.surjective_id
  have h3 : IsEtaleHom ι := IsEtaleLocalHom.of_ofScheme (inferInstance : Etale _)
  have h4 : IsOpenImmersionHom ι := (isOpenImmersionHom_ofScheme_iff _).2 inferInstance
  have h5 : ¬ IsSurjectiveHom ι := by
    rw [isSurjectiveHom_ofScheme_iff, surjective_iff]
    intro hsurj
    obtain ⟨z, _⟩ := hsurj (IsLocalRing.closedPoint k : Spec (.of k))
    exact IsEmpty.false z
  exact ⟨h1, h2, h3, h4, h5⟩

end PermanenceAndBridges

end AlgebraicGeometry.AlgSpace
