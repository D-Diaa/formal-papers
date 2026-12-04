module

public import PaperLib.AlgebraicGeometry.Stack.AlgebraicStack
public import PaperLib.AlgebraicGeometry.ArtinModuli.LimitPreserving
public import PaperLib.AlgebraicGeometry.ArtinModuli.VersalHull
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Spf

/-!
# Stack-Level Artin Representability Axioms

This module formalizes Artin's global representability axioms for scheme pseudofunctors
`𝒳 : SchPseudofunctor.{u}` over `Spec ℤ` together with their supporting Rim–Schlessinger
2-fiber comparison and framed infinitesimal deformation constructions, building on
`PaperLib.AlgebraicGeometry.Stack.AlgebraicStack`,
`PaperLib.AlgebraicGeometry.ArtinModuli.LimitPreserving`,
`PaperLib.AlgebraicGeometry.ArtinModuli.VersalHull`, and
`TauCeti.AlgebraicGeometry.AdicThickeningSystem.Spf`.

## Main definitions

- `PaperLib.AlgebraicGeometry.ArtinModuli.IsLimitPreservingStack`: Artin's stack-level
  limit-preservation axiom on cofiltered affine scheme diagrams.
- `PaperLib.AlgebraicGeometry.ArtinModuli.stackRSComparison`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.HasStackRimSchlessinger`: the Rim–Schlessinger
  2-fiber comparison functor into `CategoricalPullback` (the iso-comma category) and
  Rim–Schlessinger homogeneity `(RS)` along square-zero surjections.
- `PaperLib.AlgebraicGeometry.ArtinModuli.artinAugSpec`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.artinHomSpec`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.framedStackDeformSetoid`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.stackDeformFunctor`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.HasFiniteDimStackTangentSpaces`: framed infinitesimal
  deformations of field-valued points over `ArtinLocalAlg Λ k` and finite-dimensionality of stack
  tangent spaces (Schlessinger `(H3)`).
- `PaperLib.AlgebraicGeometry.ArtinModuli.HasEffectiveFormalDeformations`: effectivity of
  compatible adic thickening systems over `Spf 𝔪_R` for complete Noetherian local rings `R`.
- `PaperLib.AlgebraicGeometry.ArtinModuli.IsStackFormallyVersalAt`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.IsStackFormallySmooth`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.HasOpenVersality`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.HasOpenFormalSmoothness`: formal versality at primes of
  affine schemes, formal smoothness along square-zero extensions, openness of formal versality
  (Stacks Tag 07X9), and openness of formal smoothness over finite-type `ℤ`-algebras.
- `PaperLib.AlgebraicGeometry.ArtinModuli.HasSmallFieldIsoClasses`: `u`-smallness of field-valued
  isomorphism classes.

## Main results

- `PaperLib.AlgebraicGeometry.ArtinModuli.isLimitPreservingStack_discrete_iff`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.instIsLimitPreservingStackDiscreteYoneda`:
  discrete limit-preservation dictionary and automatic instance for locally finitely presented
  representables.
- `PaperLib.AlgebraicGeometry.ArtinModuli.instHasStackRimSchlessingerDiscreteYonedaSpec`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.instHasEffectiveFormalDeformationsDiscreteYonedaSpec`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.instHasSmallFieldIsoClassesDiscreteSchPseudofunctor`:
  automatic instances for representable and discrete scheme pseudofunctors.
- `PaperLib.AlgebraicGeometry.ArtinModuli.isStackFormallyVersalAt_of_isStackFormallySmooth`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.HasOpenFormalSmoothness.toHasOpenVersality`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.isStackFormallySmooth_discrete_yoneda_id`,
  `PaperLib.AlgebraicGeometry.ArtinModuli.isStackFormallyVersalAt_discrete_yoneda_id`:
  Artin-ring small-extension reduction from formal smoothness to pointwise formal versality and
  tautological representable instances.

## References

- M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor of
  K. Kodaira)*, Univ. Tokyo Press / Princeton Univ. Press, 1969, pp. 21–71,
  `doi:10.1515/9781400871230-003`.
- M. Artin, *Versal deformations and algebraic stacks*, *Invent. Math.* **27** (1974), 165–189,
  `doi:10.1007/bf01390174`.
- G. Laumon and L. Moret-Bailly, *Champs algébriques*, Ergeb. Math. Grenzgeb. (3) **39**,
  Springer-Verlag, Berlin, 2000, ISBN `9783540657613`, `doi:10.1007/978-3-540-24899-6`.
- M. Olsson, *Algebraic Spaces and Stacks*, Amer. Math. Soc. Colloq. Publ. **62**, Amer. Math.
  Soc., Providence, RI, 2016, ISBN `9781470427986`, `doi:10.1090/coll/062`.
- M. Schlessinger, *Functors of Artin rings*, *Trans. Amer. Math. Soc.* **130** (1968),
  208–222, `doi:10.1090/s0002-9947-1968-0217093-3`.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace PaperLib.AlgebraicGeometry.ArtinModuli

open _root_.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor (IsoClass)
open TauCeti.AlgebraicGeometry
open TauCeti.Deformation
open scoped PaperLib.CategoryTheory.Pseudofunctor

attribute [local instance] uliftCategory

section StackAxioms

/-- **Artin's Limit-Preservation Axiom for Stacks**: `𝒳 : SchPseudofunctor.{u}` is limit
preserving if `colim_i 𝒳(D_i) ⥤ 𝒳(c.pt)` is an equivalence for every `u`-small cofiltered
affine scheme diagram `D` with limit cone `c`. -/
@[mk_iff]
class IsLimitPreservingStack (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Every object over `lim D` descends up to isomorphism to a finite stage `D_i`. -/
  essSurj : ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i : I, IsAffine (D.obj i)] (c : Cone D), IsLimit c →
    ∀ x : 𝒳.obj (.mk (op c.pt)), ∃ (i : I) (xi : 𝒳.obj (.mk (op (D.obj i)))),
      Nonempty ((𝒳.map (c.π.app i).op.toLoc).toFunctor.obj xi ≅ x)
  /-- Every morphism over `lim D` between pullbacks from `i` descends to some `j ⟶ i`. -/
  full : ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i : I, IsAffine (D.obj i)] (c : Cone D), IsLimit c →
    ∀ (i : I) (x y : 𝒳.obj (.mk (op (D.obj i))))
      (φ : (𝒳.map (c.π.app i).op.toLoc).toFunctor.obj x ⟶
        (𝒳.map (c.π.app i).op.toLoc).toFunctor.obj y),
      ∃ (j : I) (u : j ⟶ i)
        (φj : (𝒳.map (D.map u).op.toLoc).toFunctor.obj x ⟶
          (𝒳.map (D.map u).op.toLoc).toFunctor.obj y),
        pullHom φj (c.π.app j) (c.π.app i) (c.π.app i) (c.w u) (c.w u) = φ
  /-- Morphisms at `i` agreeing over `lim D` already agree at some refinement `j ⟶ i`. -/
  faithful : ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i : I, IsAffine (D.obj i)] (c : Cone D), IsLimit c →
    ∀ (i : I) (x y : 𝒳.obj (.mk (op (D.obj i)))) (φ₁ φ₂ : x ⟶ y),
      (𝒳.map (c.π.app i).op.toLoc).toFunctor.map φ₁ =
        (𝒳.map (c.π.app i).op.toLoc).toFunctor.map φ₂ →
      ∃ (j : I) (u : j ⟶ i),
        (𝒳.map (D.map u).op.toLoc).toFunctor.map φ₁ =
          (𝒳.map (D.map u).op.toLoc).toFunctor.map φ₂

/-- **Discrete limit-preservation dictionary**: `discreteSchPseudofunctor F` is limit preserving
as a stack if and only if `F` is limit preserving as a scheme presheaf. -/
@[grind =] theorem isLimitPreservingStack_discrete_iff (F : SchemePresheaf.{u}) :
    IsLimitPreservingStack (discreteSchPseudofunctor F) ↔ Spaces.IsLimitPreservingPresheaf F := by
  rw [Spaces.isLimitPreservingPresheaf_iff_forall_isLimit]
  constructor
  · intro h I _ _ D _ c hc
    refine ⟨fun ξ ↦ ?_, fun {i j} ξi ξj hξ ↦ ?_⟩
    · obtain ⟨i, xi, ⟨e⟩⟩ := h.essSurj D c hc (ULift.up (Discrete.mk ξ))
      exact ⟨i, xi.down.as, Discrete.eq_of_hom (e.hom : Discrete.mk _ ⟶ Discrete.mk _)⟩
    · let k := IsCofiltered.min i j
      let u : k ⟶ i := IsCofiltered.minToLeft i j
      let v : k ⟶ j := IsCofiltered.minToRight i j
      let x : (discreteSchPseudofunctor F).obj (.mk (op (D.obj k))) :=
        ULift.up (Discrete.mk (F.map (D.map u).op ξi))
      let y : (discreteSchPseudofunctor F).obj (.mk (op (D.obj k))) :=
        ULift.up (Discrete.mk (F.map (D.map v).op ξj))
      have hxy : F.map (c.π.app k).op x.down.as = F.map (c.π.app k).op y.down.as := by
        change F.map (c.π.app k).op (F.map (D.map u).op ξi) =
          F.map (c.π.app k).op (F.map (D.map v).op ξj)
        rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp, c.w u,
          ← CategoryTheory.Functor.map_comp_apply, ← op_comp, c.w v, hξ]
      obtain ⟨k', w, φ', -⟩ := h.full D c hc k x y
        (Discrete.eqToHom hxy : Discrete.mk _ ⟶ Discrete.mk _)
      have hφ' := Discrete.eq_of_hom (φ' : Discrete.mk _ ⟶ Discrete.mk _)
      exact ⟨k', w ≫ u, w ≫ v, by
        simpa only [D.map_comp, op_comp, CategoryTheory.Functor.map_comp_apply,
          discreteSchPseudofunctor_map_obj_down_as] using hφ'⟩
  · intro H
    refine
      { essSurj := fun {_ _ _} D _ c hc x ↦ ?_
        full := fun {_ _ _} D _ c hc i x y φ ↦ ?_
        faithful := fun {_ _ _} _ _ _ _ i _ _ φ₁ φ₂ _ ↦ ⟨i, 𝟙 i, by
          rw [@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance φ₁ φ₂]⟩ }
    · obtain ⟨i, ξi, hξi⟩ := (H D c hc).1 x.down.as
      exact ⟨i, ULift.up (Discrete.mk ξi),
        ⟨eqToIso (congrArg (fun z ↦ ULift.up (Discrete.mk z)) hξi)⟩⟩
    · obtain ⟨k, u, v, huv⟩ := (H D c hc).2 x.down.as y.down.as
        (Discrete.eq_of_hom (φ : Discrete.mk _ ⟶ Discrete.mk _))
      let w : IsCofiltered.eq u v ⟶ k := IsCofiltered.eqHom u v
      have heq : F.map (D.map (w ≫ u)).op x.down.as = F.map (D.map (w ≫ u)).op y.down.as := by
        calc F.map (D.map (w ≫ u)).op x.down.as
            = F.map (D.map w).op (F.map (D.map u).op x.down.as) := by
              rw [D.map_comp, op_comp, CategoryTheory.Functor.map_comp_apply]
          _ = F.map (D.map w).op (F.map (D.map v).op y.down.as) := by rw [huv]
          _ = F.map (D.map (w ≫ v)).op y.down.as := by
              rw [D.map_comp, op_comp, CategoryTheory.Functor.map_comp_apply]
          _ = F.map (D.map (w ≫ u)).op y.down.as := by rw [IsCofiltered.eq_condition u v]
      exact ⟨IsCofiltered.eq u v, w ≫ u,
        (Discrete.eqToHom heq : Discrete.mk _ ⟶ Discrete.mk _),
        @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _⟩

/-- Every scheme `X` locally of finite presentation over the terminal scheme defines a
limit-preserving discrete stack `discreteSchPseudofunctor (yoneda.obj X)`. -/
instance instIsLimitPreservingStackDiscreteYoneda (X : Scheme.{u})
    [LocallyOfFinitePresentation (terminal.from X)] :
    IsLimitPreservingStack (discreteSchPseudofunctor (yoneda.obj X)) :=
  (isLimitPreservingStack_discrete_iff (yoneda.obj X)).mpr
    (Spaces.isLimitPreservingPresheaf_yoneda_of_isTerminal (terminal.from X) terminalIsTerminal)

/-- Canonical Rim–Schlessinger 2-fiber comparison functor
`𝒳(Spec (A' ×_A B)) ⥤ CategoricalPullback ((Spec.map π)^*, (Spec.map g)^*)` into the
iso-comma (2-fiber product) category. -/
@[expose] noncomputable def stackRSComparison (𝒳 : SchPseudofunctor.{u})
    {A' A B : CommRingCat.{u}} (π : A' ⟶ A) (g : B ⟶ A) :
    𝒳.obj (.mk (op (Spec (Limits.pullback π g)))) ⥤
      CategoricalPullback (𝒳.map (Spec.map π).op.toLoc).toFunctor
        (𝒳.map (Spec.map g).op.toLoc).toFunctor where
  obj z :=
    { fst := (𝒳.map (Spec.map (Limits.pullback.fst π g)).op.toLoc).toFunctor.obj z
      snd := (𝒳.map (Spec.map (Limits.pullback.snd π g)).op.toLoc).toFunctor.obj z
      iso :=
        (Cat.Hom.toNatIso (𝒳.mapComp' (Spec.map (Limits.pullback.fst π g)).op.toLoc
            (Spec.map π).op.toLoc (Spec.map (Limits.pullback.fst π g ≫ π)).op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← Spec.map_comp]))).symm.app z ≪≫
          (Cat.Hom.toNatIso (𝒳.mapComp' (Spec.map (Limits.pullback.snd π g)).op.toLoc
            (Spec.map g).op.toLoc (Spec.map (Limits.pullback.fst π g ≫ π)).op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← Spec.map_comp,
              pullback.condition]))).app z }
  map {_ _} φ :=
    { fst := (𝒳.map (Spec.map (Limits.pullback.fst π g)).op.toLoc).toFunctor.map φ
      snd := (𝒳.map (Spec.map (Limits.pullback.snd π g)).op.toLoc).toFunctor.map φ
      w := by
        let e₁ := Cat.Hom.toNatIso (𝒳.mapComp' (Spec.map (Limits.pullback.fst π g)).op.toLoc
          (Spec.map π).op.toLoc (Spec.map (Limits.pullback.fst π g ≫ π)).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← Spec.map_comp]))
        let e₂ := Cat.Hom.toNatIso (𝒳.mapComp' (Spec.map (Limits.pullback.snd π g)).op.toLoc
          (Spec.map g).op.toLoc (Spec.map (Limits.pullback.fst π g ≫ π)).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← Spec.map_comp, pullback.condition]))
        let fπ := (Spec.map (Limits.pullback.fst π g ≫ π)).op.toLoc
        calc (𝒳.map (Spec.map π).op.toLoc).toFunctor.map
                ((𝒳.map (Spec.map (Limits.pullback.fst π g)).op.toLoc).toFunctor.map φ) ≫
              (e₁.inv.app _ ≫ e₂.hom.app _)
            = ((𝒳.map (Spec.map (Limits.pullback.fst π g)).op.toLoc ≫
                𝒳.map (Spec.map π).op.toLoc).toFunctor.map φ ≫ e₁.inv.app _) ≫
                e₂.hom.app _ := by rw [← Category.assoc]; rfl
          _ = e₁.inv.app _ ≫ ((𝒳.map fπ).toFunctor.map φ ≫ e₂.hom.app _) := by
                rw [e₁.inv.naturality φ, Category.assoc]
          _ = (e₁.inv.app _ ≫ e₂.hom.app _) ≫
                (𝒳.map (Spec.map g).op.toLoc).toFunctor.map
                  ((𝒳.map (Spec.map (Limits.pullback.snd π g)).op.toLoc).toFunctor.map φ) := by
                rw [e₂.hom.naturality φ, ← Category.assoc]; rfl }
  map_id _ := CategoricalPullback.hom_ext (CategoryTheory.Functor.map_id _ _)
    (CategoryTheory.Functor.map_id _ _)
  map_comp _ _ := CategoricalPullback.hom_ext (CategoryTheory.Functor.map_comp _ _ _)
    (CategoryTheory.Functor.map_comp _ _ _)

/-- The first component of `(stackRSComparison 𝒳 π g).obj z` is the pullback along
`Limits.pullback.fst π g`. -/
@[simp, grind =] theorem stackRSComparison_obj_fst (𝒳 : SchPseudofunctor.{u})
    {A' A B : CommRingCat.{u}} (π : A' ⟶ A) (g : B ⟶ A)
    (z : 𝒳.obj (.mk (op (Spec (Limits.pullback π g))))) :
    ((stackRSComparison 𝒳 π g).obj z).fst =
      (𝒳.map (Spec.map (Limits.pullback.fst π g)).op.toLoc).toFunctor.obj z := rfl

/-- The second component of `(stackRSComparison 𝒳 π g).obj z` is the pullback along
`Limits.pullback.snd π g`. -/
@[simp, grind =] theorem stackRSComparison_obj_snd (𝒳 : SchPseudofunctor.{u})
    {A' A B : CommRingCat.{u}} (π : A' ⟶ A) (g : B ⟶ A)
    (z : 𝒳.obj (.mk (op (Spec (Limits.pullback π g))))) :
    ((stackRSComparison 𝒳 π g).obj z).snd =
      (𝒳.map (Spec.map (Limits.pullback.snd π g)).op.toLoc).toFunctor.obj z := rfl

/-- The first component of `(stackRSComparison 𝒳 π g).map φ` is the pullback of `φ` along
`Limits.pullback.fst π g`. -/
@[simp, grind =] theorem stackRSComparison_map_fst (𝒳 : SchPseudofunctor.{u})
    {A' A B : CommRingCat.{u}} (π : A' ⟶ A) (g : B ⟶ A)
    {z₁ z₂ : 𝒳.obj (.mk (op (Spec (Limits.pullback π g))))} (φ : z₁ ⟶ z₂) :
    ((stackRSComparison 𝒳 π g).map φ).fst =
      (𝒳.map (Spec.map (Limits.pullback.fst π g)).op.toLoc).toFunctor.map φ := rfl

/-- The second component of `(stackRSComparison 𝒳 π g).map φ` is the pullback of `φ` along
`Limits.pullback.snd π g`. -/
@[simp, grind =] theorem stackRSComparison_map_snd (𝒳 : SchPseudofunctor.{u})
    {A' A B : CommRingCat.{u}} (π : A' ⟶ A) (g : B ⟶ A)
    {z₁ z₂ : 𝒳.obj (.mk (op (Spec (Limits.pullback π g))))} (φ : z₁ ⟶ z₂) :
    ((stackRSComparison 𝒳 π g).map φ).snd =
      (𝒳.map (Spec.map (Limits.pullback.snd π g)).op.toLoc).toFunctor.map φ := rfl

/-- **Rim–Schlessinger Homogeneity `(RS)`** (Stacks Tag 07WN): for every cospan `A' → A ← B`
in `CommRingCat.{u}` with `π : A' ⟶ A` surjective and square-zero, `stackRSComparison 𝒳 π g`
is an equivalence of categories. -/
@[mk_iff]
class HasStackRimSchlessinger (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Equivalence of `stackRSComparison 𝒳 π g` along every square-zero surjection `π`. -/
  isEquivalence : ∀ {A' A B : CommRingCat.{u}} (π : A' ⟶ A) (g : B ⟶ A),
    Function.Surjective π.hom → RingHom.ker π.hom ^ 2 = ⊥ →
      (stackRSComparison 𝒳 π g).IsEquivalence

/-- Every affine representable discrete stack `discreteSchPseudofunctor (yoneda.obj (Spec R))`
satisfies Rim–Schlessinger homogeneity `(RS)`. -/
instance instHasStackRimSchlessingerDiscreteYonedaSpec (R : CommRingCat.{u}) :
    HasStackRimSchlessinger (discreteSchPseudofunctor (yoneda.obj (Spec R))) where
  isEquivalence {A' A B} π g _ _ := by
    let 𝒳 := discreteSchPseudofunctor (yoneda.obj (Spec R))
    have hEss : (stackRSComparison 𝒳 π g).EssSurj := by
      refine ⟨fun t ↦ ?_⟩
      have heq : Spec.map π ≫ t.fst.down.as = Spec.map g ≫ t.snd.down.as := by
        simpa [𝒳, discreteSchPseudofunctor_map_obj_down_as] using
          Discrete.eq_of_hom (t.iso.hom : Discrete.mk _ ⟶ Discrete.mk _)
      have hring : Spec.preimage t.fst.down.as ≫ π = Spec.preimage t.snd.down.as ≫ g := by
        apply Spec.map_injective
        simpa only [Spec.map_comp, Spec.map_preimage] using heq
      let φ : R ⟶ Limits.pullback π g :=
        Limits.pullback.lift (Spec.preimage t.fst.down.as) (Spec.preimage t.snd.down.as) hring
      refine ⟨ULift.up (Discrete.mk (Spec.map φ)),
        ⟨CategoricalPullback.mkIso ?_ ?_ ?_⟩⟩
      · refine eqToIso (congrArg (fun f ↦ ULift.up (Discrete.mk f)) ?_)
        change Spec.map (Limits.pullback.fst π g) ≫ Spec.map φ = t.fst.down.as
        rw [← Spec.map_comp, Limits.pullback.lift_fst, Spec.map_preimage]
      · refine eqToIso (congrArg (fun f ↦ ULift.up (Discrete.mk f)) ?_)
        change Spec.map (Limits.pullback.snd π g) ≫ Spec.map φ = t.snd.down.as
        rw [← Spec.map_comp, Limits.pullback.lift_snd, Spec.map_preimage]
      · exact @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _
    have hFaith : (stackRSComparison 𝒳 π g).Faithful :=
      ⟨fun {_ _} {f₁ f₂} _ ↦
        @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance f₁ f₂⟩
    have hFull : (stackRSComparison 𝒳 π g).Full := by
      refine ⟨fun {z₁ z₂} φ ↦ ?_⟩
      have h1 : Spec.map (Limits.pullback.fst π g) ≫ z₁.down.as =
          Spec.map (Limits.pullback.fst π g) ≫ z₂.down.as := by
        have h := Discrete.eq_of_hom (φ.fst : Discrete.mk _ ⟶ Discrete.mk _)
        rw [stackRSComparison_obj_fst, stackRSComparison_obj_fst,
          discreteSchPseudofunctor_map_obj_down_as,
          discreteSchPseudofunctor_map_obj_down_as] at h
        exact h
      have h2 : Spec.map (Limits.pullback.snd π g) ≫ z₁.down.as =
          Spec.map (Limits.pullback.snd π g) ≫ z₂.down.as := by
        have h := Discrete.eq_of_hom (φ.snd : Discrete.mk _ ⟶ Discrete.mk _)
        rw [stackRSComparison_obj_snd, stackRSComparison_obj_snd,
          discreteSchPseudofunctor_map_obj_down_as,
          discreteSchPseudofunctor_map_obj_down_as] at h
        exact h
      have hring1 : Spec.preimage z₁.down.as ≫ Limits.pullback.fst π g =
          Spec.preimage z₂.down.as ≫ Limits.pullback.fst π g := by
        apply Spec.map_injective
        simpa only [Spec.map_comp, Spec.map_preimage] using h1
      have hring2 : Spec.preimage z₁.down.as ≫ Limits.pullback.snd π g =
          Spec.preimage z₂.down.as ≫ Limits.pullback.snd π g := by
        apply Spec.map_injective
        simpa only [Spec.map_comp, Spec.map_preimage] using h2
      have hz : z₁.down.as = z₂.down.as := by
        rw [← Spec.map_preimage z₁.down.as, ← Spec.map_preimage z₂.down.as]
        exact congrArg Spec.map (Limits.pullback.hom_ext hring1 hring2)
      refine ⟨eqToHom (congrArg (fun f ↦ ULift.up (Discrete.mk f)) hz),
        CategoricalPullback.hom_ext
          (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)
          (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)⟩
    exact { faithful := hFaith, full := hFull, essSurj := hEss }

/-- Scheme morphism `Spec k ⟶ Spec A` attached to the augmentation of `A : ArtinLocalAlg Λ k`. -/
@[expose] noncomputable def artinAugSpec {Λ : Type v} {k : Type u} [CommRing Λ] [Field k]
    [Algebra Λ k] (A : ArtinLocalAlg.{v, u} Λ k) :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A.obj.left) :=
  Spec.map (CommRingCat.ofHom A.augmentation.toRingHom)

/-- Scheme morphism `Spec B ⟶ Spec A` attached to `f : A ⟶ B` in `ArtinLocalAlg Λ k`. -/
@[expose] noncomputable def artinHomSpec {Λ : Type v} {k : Type u} [CommRing Λ] [Field k]
    [Algebra Λ k] {A B : ArtinLocalAlg.{v, u} Λ k} (f : A ⟶ B) :
    Spec (CommRingCat.of B.obj.left) ⟶ Spec (CommRingCat.of A.obj.left) :=
  Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom)

private lemma artinAugSpec_comp_artinHomSpec {Λ : Type v} {k : Type u} [CommRing Λ] [Field k]
    [Algebra Λ k] {A B : ArtinLocalAlg.{v, u} Λ k} (f : A ⟶ B) :
    artinAugSpec B ≫ artinHomSpec f = artinAugSpec A := by
  rw [artinAugSpec, artinHomSpec, artinAugSpec, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun a ↦ ArtinLocalAlg.augmentation_hom_apply f a))

/-- Setoid of framed deformations `(x, α : aug^* x ≅ x₀)` of `x₀ ∈ 𝒳(Spec k)` over
`A : ArtinLocalAlg.{v, u} Λ k`. -/
@[expose] def framedStackDeformSetoid {Λ : Type v} [CommRing Λ] (𝒳 : SchPseudofunctor.{u})
    {k : Type u} [Field k] [Algebra Λ k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k)))))
    (A : ArtinLocalAlg.{v, u} Λ k) :
    Setoid (Σ x : 𝒳.obj (.mk (op (Spec (CommRingCat.of A.obj.left)))),
      (𝒳.map (artinAugSpec A).op.toLoc).toFunctor.obj x ≅ x₀) where
  r p q := ∃ e : p.1 ≅ q.1,
    (𝒳.map (artinAugSpec A).op.toLoc).toFunctor.map e.hom ≫ q.2.hom = p.2.hom
  iseqv :=
    { refl := fun p ↦ ⟨Iso.refl p.1, by simp⟩
      symm := fun {p q} ⟨e, he⟩ ↦ ⟨e.symm, by
        rw [← he, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.symm_hom,
          e.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩
      trans := fun {p q r} ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁ ≪≫ e₂, by
        rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, Category.assoc, h₂, h₁]⟩ }

/-- **Framed Infinitesimal Deformation Functor** `Def_{𝒳, x₀}` on `ArtinLocalAlg.{v, u} Λ k`,
sending `A` to framed isomorphism classes of pairs `(x ∈ 𝒳(Spec A), α : aug^* x ≅ x₀)`. -/
@[expose] noncomputable def stackDeformFunctor (Λ : Type v) [CommRing Λ]
    (𝒳 : SchPseudofunctor.{u}) {k : Type u} [Field k] [Algebra Λ k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    ArtinLocalAlg.{v, u} Λ k ⥤ Type (u + 1) where
  obj A := _root_.Quotient (framedStackDeformSetoid 𝒳 x₀ A)
  map {A B} f := TypeCat.ofHom <| _root_.Quotient.lift (s := framedStackDeformSetoid 𝒳 x₀ A)
    (fun p ↦ _root_.Quotient.mk (framedStackDeformSetoid 𝒳 x₀ B)
      ⟨(𝒳.map (artinHomSpec f).op.toLoc).toFunctor.obj p.1,
        (Cat.Hom.toNatIso (𝒳.mapComp' (artinHomSpec f).op.toLoc (artinAugSpec B).op.toLoc
          (artinAugSpec A).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp,
            artinAugSpec_comp_artinHomSpec]))).symm.app p.1 ≪≫ p.2⟩)
    (fun p q ⟨e, he⟩ ↦ _root_.Quotient.sound
      ⟨(𝒳.map (artinHomSpec f).op.toLoc).toFunctor.mapIso e, by
        let eNat := Cat.Hom.toNatIso (𝒳.mapComp' (artinHomSpec f).op.toLoc
          (artinAugSpec B).op.toLoc (artinAugSpec A).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, artinAugSpec_comp_artinHomSpec]))
        calc (𝒳.map (artinAugSpec B).op.toLoc).toFunctor.map
                ((𝒳.map (artinHomSpec f).op.toLoc).toFunctor.map e.hom) ≫
              (eNat.inv.app q.1 ≫ q.2.hom)
            = ((𝒳.map (artinHomSpec f).op.toLoc ≫
                𝒳.map (artinAugSpec B).op.toLoc).toFunctor.map e.hom ≫
                eNat.inv.app q.1) ≫ q.2.hom := by rw [← Category.assoc]; rfl
          _ = eNat.inv.app p.1 ≫ ((𝒳.map (artinAugSpec A).op.toLoc).toFunctor.map e.hom ≫
                q.2.hom) := by rw [eNat.inv.naturality e.hom, Category.assoc]
          _ = eNat.inv.app p.1 ≫ p.2.hom := by rw [he]⟩)
  map_id A := ConcreteCategory.hom_ext _ _ fun q ↦ by
    induction q using _root_.Quotient.inductionOn with
    | h p =>
      apply _root_.Quotient.sound
      have hid : (artinHomSpec (𝟙 A)).op.toLoc =
          𝟙 (LocallyDiscrete.mk (op (Spec (CommRingCat.of A.obj.left)))) := by
        rw [← Quiver.Hom.id_toLoc, ← op_id, artinHomSpec, ← Spec.map_id]; congr 1
      suffices ∀ (u : LocallyDiscrete.mk (op (Spec (CommRingCat.of A.obj.left))) ⟶
          LocallyDiscrete.mk (op (Spec (CommRingCat.of A.obj.left))))
          (hcomp : u ≫ (artinAugSpec A).op.toLoc = (artinAugSpec A).op.toLoc), u = 𝟙 _ →
          (framedStackDeformSetoid 𝒳 x₀ A).r
            ⟨(𝒳.map u).toFunctor.obj p.1,
              (Cat.Hom.toNatIso (𝒳.mapComp' u (artinAugSpec A).op.toLoc
                (artinAugSpec A).op.toLoc hcomp)).symm.app p.1 ≪≫ p.2⟩ p from this _ _ hid
      rintro _ _ rfl
      refine ⟨(Cat.Hom.toNatIso (𝒳.mapId _)).app p.1, ?_⟩
      simpa only [Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso, Iso.app_hom, Iso.app_inv,
        Category.comp_id] using (congrArg (· ≫ p.2.hom)
          (𝒳.mapComp'_id_comp_inv_app (artinAugSpec A).op.toLoc p.1)).symm
  map_comp {A B C} f g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    induction q using _root_.Quotient.inductionOn with
    | h p =>
      apply _root_.Quotient.sound
      have hfg : artinHomSpec (f ≫ g) = artinHomSpec g ≫ artinHomSpec f := by
        rw [artinHomSpec, artinHomSpec, artinHomSpec, ← Spec.map_comp]; congr 1
      refine ⟨(Cat.Hom.toNatIso (𝒳.mapComp' (artinHomSpec f).op.toLoc (artinHomSpec g).op.toLoc
        (artinHomSpec (f ≫ g)).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hfg]))).app p.1, ?_⟩
      have hco := 𝒳.mapComp'₀₂₃_inv_app_assoc
        (artinHomSpec f).op.toLoc (artinHomSpec g).op.toLoc (artinAugSpec C).op.toLoc
        (artinHomSpec (f ≫ g)).op.toLoc (artinAugSpec B).op.toLoc (artinAugSpec A).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hfg])
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, artinAugSpec_comp_artinHomSpec])
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, artinAugSpec_comp_artinHomSpec]) p.1 p.2.hom
      simpa only [Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso, Iso.app_hom, Iso.app_inv,
        Category.id_comp, Category.assoc] using hco.symm

/-- **Finite-Dimensionality of Stack Tangent Spaces** (Schlessinger `(H3)` at every point,
measured via the split `k`-algebra deformation functor `stackDeformFunctor k 𝒳 x₀`). -/
@[mk_iff]
class HasFiniteDimStackTangentSpaces (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- `stackDeformFunctor k 𝒳 x₀` satisfies Schlessinger's `(H3)` for every `k` and `x₀`. -/
  hasSchlessingerH3 : ∀ (k : Type u) [Field k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))),
    HasSchlessingerH3 (stackDeformFunctor k 𝒳 x₀)

/-- **Effectivity of Formal Deformations** (Artin's Axiom `[2]` / Stacks Tag 07X5): every
compatible system over `AdicThickeningSystem.spf (IsLocalRing.maximalIdeal R)` for a complete
Noetherian local ring `R` algebraizes to an object over `Spec R`. -/
@[mk_iff]
class HasEffectiveFormalDeformations (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Every compatible formal object over `spf 𝔪_R` is effective over `Spec R`. -/
  effective : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R],
    let T := AdicThickeningSystem.spf (IsLocalRing.maximalIdeal R)
    let ρn (n : ℕ) : T.X n ⟶ Spec (CommRingCat.of R) :=
      (AdicThickeningSystem.spfToSpec (IsLocalRing.maximalIdeal R)).app n
    ∀ (x : ∀ n : ℕ, 𝒳.obj (.mk (op (T.X n))))
      (α : ∀ n : ℕ, (𝒳.map (T.ι n).op.toLoc).toFunctor.obj (x (n + 1)) ≅ x n),
      ∃ (xHat : 𝒳.obj (.mk (op (Spec (CommRingCat.of R)))))
        (e : ∀ n : ℕ, (𝒳.map (ρn n).op.toLoc).toFunctor.obj xHat ≅ x n),
        ∀ n : ℕ,
          (𝒳.mapComp' (ρn (n + 1)).op.toLoc (T.ι n).op.toLoc (ρn n).op.toLoc (by
            have hnat : T.ι n ≫ ρn (n + 1) = ρn n :=
              ((AdicThickeningSystem.spfToSpec (IsLocalRing.maximalIdeal R)).naturality n).trans
                (Category.comp_id _)
            rw [← Quiver.Hom.comp_toLoc, ← op_comp, hnat])).hom.toNatTrans.app xHat ≫
            (𝒳.map (T.ι n).op.toLoc).toFunctor.map (e (n + 1)).hom ≫ (α n).hom = (e n).hom

/-- Every affine representable discrete stack `discreteSchPseudofunctor (yoneda.obj (Spec R))`
has effective formal deformations over complete Noetherian local rings. -/
instance instHasEffectiveFormalDeformationsDiscreteYonedaSpec (R : CommRingCat.{u}) :
    HasEffectiveFormalDeformations (discreteSchPseudofunctor (yoneda.obj (Spec R))) where
  effective S _ _ _ _ x α := by
    let 𝔪 := IsLocalRing.maximalIdeal S
    let T := AdicThickeningSystem.spf 𝔪
    let f : T ⟶ AdicThickeningSystem.ofScheme.obj (Spec R) :=
      { app := fun n ↦ (x n).down.as
        naturality := fun n ↦ by
          have h := Discrete.eq_of_hom ((α n).hom : Discrete.mk _ ⟶ Discrete.mk _)
          change T.ι n ≫ (x (n + 1)).down.as = (x n).down.as at h
          exact h.trans (Category.comp_id _).symm }
    let φ : R ⟶ CommRingCat.of S := CommRingCat.ofHom
      (AdicThickeningSystem.spfHomEquiv (⊥ : Ideal R) 𝔪
        (f ≫ (AdicThickeningSystem.spfBotIso R).inv)).1
    let xHat : (discreteSchPseudofunctor (yoneda.obj (Spec R))).obj
        (.mk (op (Spec (CommRingCat.of S)))) :=
      ULift.up (Discrete.mk (Spec.map φ))
    have hcomp : AdicThickeningSystem.spfToSpec 𝔪 ≫
        AdicThickeningSystem.ofScheme.map (Spec.map φ) = f := by
      let φsub : { ψ : R →+* S // (⊥ : Ideal R) ≤ Ideal.comap ψ 𝔪 } :=
        AdicThickeningSystem.spfHomEquiv (⊥ : Ideal R) 𝔪
          (f ≫ (AdicThickeningSystem.spfBotIso R).inv)
      have hmap : AdicThickeningSystem.spfMap φsub.1 φsub.2 =
          f ≫ (AdicThickeningSystem.spfBotIso R).inv := by
        rw [← AdicThickeningSystem.spfHomEquiv_symm_apply]
        exact (AdicThickeningSystem.spfHomEquiv (⊥ : Ideal R) 𝔪).symm_apply_apply _
      have hfac := AdicThickeningSystem.spfMap_spfToSpec φsub.1 φsub.2
      rw [hmap, ← AdicThickeningSystem.spfBotIso_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id] at hfac
      exact hfac.symm
    refine ⟨xHat, fun n ↦ eqToIso (congrArg (fun g ↦ ULift.up (Discrete.mk g)) ?_),
      fun _ ↦ @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _⟩
    exact congrArg (fun k : T ⟶ AdicThickeningSystem.ofScheme.obj (Spec R) ↦ k.app n) hcomp

/-- Formal versality of `x ∈ 𝒳(Spec B)` at `𝔭 : PrimeSpectrum B` for surjections in
`ArtinLocalAlg.{0, u} ℤ κ(𝔭)`. -/
@[expose] def IsStackFormallyVersalAt (𝒳 : SchPseudofunctor.{u}) {B : Type u} [CommRing B]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B))))) (𝔭 : PrimeSpectrum B) : Prop :=
  let k := IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal)
  let κ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B k))
  ∀ {A' A : ArtinLocalAlg.{0, u} ℤ k} (π : A' ⟶ A),
    Function.Surjective π.hom.left.hom →
    ∀ (g : Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of B)),
      artinAugSpec A ≫ g = κ →
    ∀ (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of A'.obj.left)))))
      (α : (𝒳.map g.op.toLoc).toFunctor.obj x ≅
        (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.obj y'),
      ∃ (g' : Spec (CommRingCat.of A'.obj.left) ⟶ Spec (CommRingCat.of B))
        (hg' : artinHomSpec π ≫ g' = g)
        (β : (𝒳.map g'.op.toLoc).toFunctor.obj x ≅ y'),
        (𝒳.mapComp' g'.op.toLoc (artinHomSpec π).op.toLoc g.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'])).hom.toNatTrans.app x ≫
          (𝒳.map (artinHomSpec π).op.toLoc).toFunctor.map β.hom = α.hom

/-- Formal smoothness of `u ∈ 𝒳(U)` along all affine square-zero extensions
`Spec A ↪ Spec A'`. -/
@[expose] def IsStackFormallySmooth (𝒳 : SchPseudofunctor.{u}) {U : Scheme.{u}}
    (u : 𝒳.obj (.mk (op U))) : Prop :=
  ∀ {A' A : CommRingCat.{u}} (π : A' ⟶ A),
    Function.Surjective π.hom → RingHom.ker π.hom ^ 2 = ⊥ →
    ∀ (g : Spec A ⟶ U) (y' : 𝒳.obj (.mk (op (Spec A'))))
      (α : (𝒳.map g.op.toLoc).toFunctor.obj u ≅
        (𝒳.map (Spec.map π).op.toLoc).toFunctor.obj y'),
      ∃ (g' : Spec A' ⟶ U) (hg' : Spec.map π ≫ g' = g)
        (β : (𝒳.map g'.op.toLoc).toFunctor.obj u ≅ y'),
        (𝒳.mapComp' g'.op.toLoc (Spec.map π).op.toLoc g.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'])).hom.toNatTrans.app u ≫
          (𝒳.map (Spec.map π).op.toLoc).toFunctor.map β.hom = α.hom

private lemma lift_of_isStackFormallySmooth_sqZero {𝒳 : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} (hu : IsStackFormallySmooth 𝒳 u) {Λ : Type v} [CommRing Λ]
    {k : Type u} [Field k] [Algebra Λ k] {X Y : ArtinLocalAlg.{v, u} Λ k} (q : X ⟶ Y)
    (hsurj : Function.Surjective q.hom.left.hom)
    (hsq : RingHom.ker q.hom.left.hom.toRingHom ^ 2 = ⊥)
    (g : Spec (CommRingCat.of Y.obj.left) ⟶ U)
    (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of X.obj.left)))))
    (α : (𝒳.map g.op.toLoc).toFunctor.obj u ≅
      (𝒳.map (artinHomSpec q).op.toLoc).toFunctor.obj y') :
    ∃ (g' : Spec (CommRingCat.of X.obj.left) ⟶ U) (hg' : artinHomSpec q ≫ g' = g)
      (β : (𝒳.map g'.op.toLoc).toFunctor.obj u ≅ y'),
      (𝒳.mapComp' g'.op.toLoc (artinHomSpec q).op.toLoc g.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'])).hom.toNatTrans.app u ≫
        (𝒳.map (artinHomSpec q).op.toLoc).toFunctor.map β.hom = α.hom := by
  let π : CommRingCat.of X.obj.left ⟶ CommRingCat.of Y.obj.left :=
    CommRingCat.ofHom q.hom.left.hom.toRingHom
  have hπ_surj : Function.Surjective π.hom := hsurj
  have hπ_sq : RingHom.ker π.hom ^ 2 = ⊥ := hsq
  exact hu π hπ_surj hπ_sq g y' α

private lemma lift_of_isStackFormallySmooth_isIso {𝒳 : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} (hu : IsStackFormallySmooth 𝒳 u) {Λ : Type v} [CommRing Λ]
    {k : Type u} [Field k] [Algebra Λ k] {X Y : ArtinLocalAlg.{v, u} Λ k} (e : X ⟶ Y)
    [he : IsIso e] (g : Spec (CommRingCat.of Y.obj.left) ⟶ U)
    (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of X.obj.left)))))
    (α : (𝒳.map g.op.toLoc).toFunctor.obj u ≅
      (𝒳.map (artinHomSpec e).op.toLoc).toFunctor.obj y') :
    ∃ (g' : Spec (CommRingCat.of X.obj.left) ⟶ U) (hg' : artinHomSpec e ≫ g' = g)
      (β : (𝒳.map g'.op.toLoc).toFunctor.obj u ≅ y'),
      (𝒳.mapComp' g'.op.toLoc (artinHomSpec e).op.toLoc g.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'])).hom.toNatTrans.app u ≫
        (𝒳.map (artinHomSpec e).op.toLoc).toFunctor.map β.hom = α.hom := by
  have hbij := (ArtinLocalAlg.isIso_iff_bijective (f := e)).mp he
  have hker : RingHom.ker e.hom.left.hom.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
  have hsq : RingHom.ker e.hom.left.hom.toRingHom ^ 2 = ⊥ := by
    rw [hker, pow_two, Ideal.mul_bot]
  exact lift_of_isStackFormallySmooth_sqZero hu e hbij.2 hsq g y' α

private lemma lift_of_isStackFormallySmooth_isSmallExtension {𝒳 : SchPseudofunctor.{u}}
    {U : Scheme.{u}} {u : 𝒳.obj (.mk (op U))} (hu : IsStackFormallySmooth 𝒳 u)
    {Λ : Type v} [CommRing Λ] {k : Type u} [Field k] [Algebra Λ k]
    {X Y : ArtinLocalAlg.{v, u} Λ k} {q : X ⟶ Y}
    (hq : ArtinLocalAlg.IsSmallExtension q)
    (g : Spec (CommRingCat.of Y.obj.left) ⟶ U)
    (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of X.obj.left)))))
    (α : (𝒳.map g.op.toLoc).toFunctor.obj u ≅
      (𝒳.map (artinHomSpec q).op.toLoc).toFunctor.obj y') :
    ∃ (g' : Spec (CommRingCat.of X.obj.left) ⟶ U) (hg' : artinHomSpec q ≫ g' = g)
      (β : (𝒳.map g'.op.toLoc).toFunctor.obj u ≅ y'),
      (𝒳.mapComp' g'.op.toLoc (artinHomSpec q).op.toLoc g.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'])).hom.toNatTrans.app u ≫
        (𝒳.map (artinHomSpec q).op.toLoc).toFunctor.map β.hom = α.hom := by
  have hle : RingHom.ker q.hom.left.hom.toRingHom ≤ IsLocalRing.maximalIdeal X.obj.left := by
    rw [← ArtinLocalAlg.ker_augmentation X]
    intro r hr
    have hr' : q.hom.left.hom r = 0 := hr
    rw [RingHom.mem_ker, ← ArtinLocalAlg.augmentation_hom_apply q r, hr', map_zero]
  have hsq : RingHom.ker q.hom.left.hom.toRingHom ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two]
    exact (Ideal.mul_mono_left hle).trans hq.maximalIdeal_mul_ker.le
  exact lift_of_isStackFormallySmooth_sqZero hu q hq.surjective hsq g y' α

/-- Any formally smooth family `x ∈ 𝒳(Spec B)` is formally versal at every prime `𝔭` of `B`. -/
theorem isStackFormallyVersalAt_of_isStackFormallySmooth {𝒳 : SchPseudofunctor.{u}}
    {B : Type u} [CommRing B] {x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B))))}
    (hx : IsStackFormallySmooth 𝒳 x) (𝔭 : PrimeSpectrum B) :
    IsStackFormallyVersalAt 𝒳 x 𝔭 := by
  let k := IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal)
  intro (A' : ArtinLocalAlg.{0, u} ℤ k) (A : ArtinLocalAlg.{0, u} ℤ k) π hπ g _ y' α
  let P : ∀ {X Y : ArtinLocalAlg.{0, u} ℤ k}, (X ⟶ Y) → Prop := fun {X Y} q ↦
    ∀ (g : Spec (CommRingCat.of Y.obj.left) ⟶ Spec (CommRingCat.of B))
      (y' : 𝒳.obj (.mk (op (Spec (CommRingCat.of X.obj.left)))))
      (α : (𝒳.map g.op.toLoc).toFunctor.obj x ≅
        (𝒳.map (artinHomSpec q).op.toLoc).toFunctor.obj y'),
      ∃ (g' : Spec (CommRingCat.of X.obj.left) ⟶ Spec (CommRingCat.of B))
        (hg' : artinHomSpec q ≫ g' = g)
        (β : (𝒳.map g'.op.toLoc).toFunctor.obj x ≅ y'),
        (𝒳.mapComp' g'.op.toLoc (artinHomSpec q).op.toLoc g.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'])).hom.toNatTrans.app x ≫
          (𝒳.map (artinHomSpec q).op.toLoc).toFunctor.map β.hom = α.hom
  have hP : P π := by
    refine ArtinLocalAlg.of_surjective_of_isIso_of_isSmallExtension P ?_ ?_ ?_ hπ
    · intro X Y e he g₁ y₁ α₁
      exact lift_of_isStackFormallySmooth_isIso hx e g₁ y₁ α₁
    · intro X Y q hq g₁ y₁ α₁
      exact lift_of_isStackFormallySmooth_isSmallExtension hx hq g₁ y₁ α₁
    · intro X Y Z f₁ f₂ ih₁ ih₂ g₁ y₁ α₁
      have hf₁₂ : artinHomSpec f₂ ≫ artinHomSpec f₁ = artinHomSpec (f₁ ≫ f₂) := by
        rw [artinHomSpec, artinHomSpec, artinHomSpec, ← Spec.map_comp]; rfl
      let y₂ := (𝒳.map (artinHomSpec f₁).op.toLoc).toFunctor.obj y₁
      let eY := (Cat.Hom.toNatIso (𝒳.mapComp' (artinHomSpec f₁).op.toLoc
        (artinHomSpec f₂).op.toLoc (artinHomSpec (f₁ ≫ f₂)).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁₂]))).app y₁
      obtain ⟨g₂, hg₂, β₂, hβ₂⟩ := ih₂ g₁ y₂ (α₁ ≪≫ eY)
      obtain ⟨g', hg', β₁, hβ₁⟩ := ih₁ g₂ y₁ β₂
      have hg'_all : artinHomSpec (f₁ ≫ f₂) ≫ g' = g₁ := by
        rw [← hf₁₂, Category.assoc, hg', hg₂]
      refine ⟨g', hg'_all, β₁, ?_⟩
      have hp := 𝒳.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app
        g'.op.toLoc (artinHomSpec f₁).op.toLoc (artinHomSpec f₂).op.toLoc
        g₂.op.toLoc (artinHomSpec (f₁ ≫ f₂)).op.toLoc g₁.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'])
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁₂])
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'_all]) x
      have hnat := ((𝒳.mapComp' (artinHomSpec f₁).op.toLoc (artinHomSpec f₂).op.toLoc
        (artinHomSpec (f₁ ≫ f₂)).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁₂])).hom.toNatTrans.naturality
        β₁.hom)
      have hstep :
          ((𝒳.mapComp' g'.op.toLoc (artinHomSpec (f₁ ≫ f₂)).op.toLoc g₁.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg'_all])).hom.toNatTrans.app x ≫
            (𝒳.map (artinHomSpec (f₁ ≫ f₂)).op.toLoc).toFunctor.map β₁.hom) ≫ eY.hom =
          α₁.hom ≫ eY.hom := by
        dsimp only [Cat.Hom.toNatIso, Iso.app_hom, eY] at hnat ⊢
        have hmap :
            (𝒳.map (artinHomSpec f₁).op.toLoc ≫
              𝒳.map (artinHomSpec f₂).op.toLoc).toFunctor.map β₁.hom =
            (𝒳.map (artinHomSpec f₂).op.toLoc).toFunctor.map
              ((𝒳.map (artinHomSpec f₁).op.toLoc).toFunctor.map β₁.hom) := rfl
        rw [Category.assoc, hnat, ← Category.assoc, hp, Category.assoc, hmap,
          ← CategoryTheory.Functor.map_comp, hβ₁]
        exact hβ₂
      exact (cancel_mono eY.hom).mp hstep
  exact hP g y' α

/-- For any scheme `X`, the tautological section `𝟙 X` in `discreteSchPseudofunctor (yoneda.obj X)`
is formally smooth. -/
theorem isStackFormallySmooth_discrete_yoneda_id (X : Scheme.{u}) :
    IsStackFormallySmooth (discreteSchPseudofunctor (yoneda.obj X))
      (ULift.up (Discrete.mk (𝟙 X))) := by
  intro A' A π _ _ g y' α
  have hα : g ≫ 𝟙 X = Spec.map π ≫ y'.down.as := by
    have h := Discrete.eq_of_hom (α.hom : Discrete.mk _ ⟶ Discrete.mk _)
    rw [discreteSchPseudofunctor_map_obj_down_as] at h
    exact h
  refine ⟨y'.down.as, by simpa only [Category.comp_id] using hα.symm,
    eqToIso (congrArg (fun f ↦ ULift.up (Discrete.mk f)) (Category.comp_id y'.down.as)),
    @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _⟩

/-- For any affine scheme `Spec B`, the tautological section `𝟙 (Spec B)` in
`discreteSchPseudofunctor (yoneda.obj (Spec B))` is formally versal at every prime `𝔭`. -/
theorem isStackFormallyVersalAt_discrete_yoneda_id {B : Type u} [CommRing B]
    (𝔭 : PrimeSpectrum B) :
    IsStackFormallyVersalAt
      (discreteSchPseudofunctor (yoneda.obj (Spec (CommRingCat.of B))))
      (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of B))))) 𝔭 :=
  isStackFormallyVersalAt_of_isStackFormallySmooth
    (isStackFormallySmooth_discrete_yoneda_id (Spec (CommRingCat.of B))) 𝔭

/-- **Openness of Versality** (Artin's Axiom `[4]` / Stacks Tag 07X9): formal versality of
`x ∈ 𝒳(Spec B)` at `𝔭` over a finite-type `ℤ`-algebra `B` propagates to formal versality at
every prime `𝔮` of a principal open `D(f) ∋ 𝔭`. -/
@[mk_iff]
class HasOpenVersality (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Formal versality at `𝔭` propagates to `IsStackFormallyVersalAt` at every prime of some
  principal open `D(f) ∋ 𝔭`. -/
  open_versality : ∀ (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B))))) (𝔭 : PrimeSpectrum B),
    IsStackFormallyVersalAt 𝒳 x 𝔭 →
    ∃ f : B, f ∉ 𝔭.asIdeal ∧
      ∀ 𝔮 : PrimeSpectrum (Localization.Away f),
        IsStackFormallyVersalAt 𝒳
          ((𝒳.map (Spec.map (CommRingCat.ofHom
            (algebraMap B (Localization.Away f)))).op.toLoc).toFunctor.obj x) 𝔮

/-- **Openness of Formal Smoothness**: formal versality of `x ∈ 𝒳(Spec B)` at `𝔭` over a
finite-type `ℤ`-algebra `B` propagates to global formal smoothness (`IsStackFormallySmooth`) on
a principal open `D(f) ∋ 𝔭`. This strengthens `HasOpenVersality` by combining openness of
versality (Stacks Tag 07X9) with the passage from pointwise formal versality to formal smoothness
on an affine open. -/
@[mk_iff]
class HasOpenFormalSmoothness (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Formal versality at `𝔭` propagates to `IsStackFormallySmooth` on a principal open
  `D(f) ∋ 𝔭`. -/
  open_formal_smoothness : ∀ (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B))))) (𝔭 : PrimeSpectrum B),
    IsStackFormallyVersalAt 𝒳 x 𝔭 →
    ∃ f : B, f ∉ 𝔭.asIdeal ∧
      IsStackFormallySmooth 𝒳
        ((𝒳.map (Spec.map (CommRingCat.ofHom
          (algebraMap B (Localization.Away f)))).op.toLoc).toFunctor.obj x)

/-- Openness of formal smoothness implies openness of formal versality (`HasOpenVersality`). -/
theorem HasOpenFormalSmoothness.toHasOpenVersality (𝒳 : SchPseudofunctor.{u})
    [HasOpenFormalSmoothness 𝒳] : HasOpenVersality 𝒳 where
  open_versality B _ _ x 𝔭 hvers := by
    obtain ⟨f, hf, hsm⟩ := HasOpenFormalSmoothness.open_formal_smoothness B x 𝔭 hvers
    exact ⟨f, hf, fun 𝔮 ↦ isStackFormallyVersalAt_of_isStackFormallySmooth hsm 𝔮⟩

/-- **Smallness of field-valued isomorphism classes**: for every field `k : Type u`, the
isomorphism classes `IsoClass 𝒳 (Spec k)` form a `u`-small type (`Small.{u}`). This holds
automatically for every discrete presheaf `discreteSchPseudofunctor F` and every algebraic stack
with a `Scheme.{u}` smooth atlas, and rules out proper-class disjoint unions such as
`∐_{α : Type u} Spec ℤ`. -/
@[mk_iff]
class HasSmallFieldIsoClasses (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- For every field `k : Type u`, `IsoClass 𝒳 (Spec k)` is `u`-small. -/
  small_isoClass_spec_field :
    ∀ (k : Type u) [Field k], Small.{u} (IsoClass 𝒳 (Spec (CommRingCat.of k)))

/-- Every discrete scheme pseudofunctor `discreteSchPseudofunctor F` automatically has `u`-small
field-valued isomorphism classes. -/
instance instHasSmallFieldIsoClassesDiscreteSchPseudofunctor (F : SchemePresheaf.{u}) :
    HasSmallFieldIsoClasses (discreteSchPseudofunctor F) where
  small_isoClass_spec_field k _ := by
    let S := Spec (CommRingCat.of k)
    let e : IsoClass (discreteSchPseudofunctor F) S ≃ F.obj (op S) :=
      ((isoClassPresheafDiscreteSchIso F).app (op S)).toEquiv.trans Equiv.ulift
    exact small_of_injective e.injective

private example :
    let X : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
    let 𝒳 := discreteSchPseudofunctor (yoneda.obj X)
    let u : 𝒳.obj (.mk (op X)) := ULift.up (Discrete.mk (𝟙 X))
    Nontrivial (ULift.{u} ℤ) ∧ IsLimitPreservingStack 𝒳 ∧ HasStackRimSchlessinger 𝒳 ∧
      HasEffectiveFormalDeformations 𝒳 ∧ HasSmallFieldIsoClasses 𝒳 ∧
      IsStackFormallySmooth 𝒳 u ∧
      ∀ 𝔭 : PrimeSpectrum (ULift.{u} ℤ), IsStackFormallyVersalAt 𝒳 u 𝔭 := by
  intro X 𝒳 u
  have _ : LocallyOfFinitePresentation (terminal.from X) := by
    rw [terminal.hom_ext (terminal.from X) (terminalIsoIsTerminal specULiftZIsTerminal).inv]
    infer_instance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isStackFormallySmooth_discrete_yoneda_id _, isStackFormallyVersalAt_discrete_yoneda_id⟩

end StackAxioms

end PaperLib.AlgebraicGeometry.ArtinModuli
