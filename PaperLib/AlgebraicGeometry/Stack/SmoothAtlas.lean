module

public import PaperLib.AlgebraicGeometry.Stack.Groupoid
public import PaperLib.AlgebraicGeometry.Stack.Discrete
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.CategoryTheory.Sites.Over

import PaperLib.AlgebraicGeometry.Sites.Syntomic

/-!
# Smooth Atlases, Groupoid Stacks, and Artin's Stack Axiom

This module formalizes smooth atlases, groupoid stacks, and Artin's stack axiom over schemes
(unconditionally under standard Lean axioms): smooth surjective atlases on `SchemePresheaf` and
their étale-local sections, stacks in groupoids (`IsInGroupoids`, `IsStackInGroupoids`, Artin's
Axiom `[0]`), isomorphism and automorphism group sheaves on subcanonical sites, diagonal
representability, the discrete presheaf embedding
(`PaperLib.AlgebraicGeometry.Stack.discreteSchPseudofunctor`) and sheaf--stack dictionary, and the
maximal groupoid core (`corePseudofunctor`) on quasi-coherent sheaves (`QuasicoherentSheaf`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Stack.SmoothAtlas`,
  `PaperLib.AlgebraicGeometry.Stack.smoothAtlas_iff`: smooth atlases on `SchemePresheaf`.
* `PaperLib.AlgebraicGeometry.Stack.isomPresheafEquiv`,
  `PaperLib.AlgebraicGeometry.Stack.autGrpPresheaf`,
  `PaperLib.AlgebraicGeometry.Stack.autGrpPresheafForgetIso`: isomorphism equivalences and
  automorphism group presheaves for groupoid-valued pseudofunctors (`IsInGroupoids`).
* `PaperLib.AlgebraicGeometry.Stack.SatisfiesArtinStackAxiom`,
  `PaperLib.AlgebraicGeometry.Stack.totalHomPresheaf`,
  `PaperLib.AlgebraicGeometry.Stack.HasSchemeRepresentableDiagonal`,
  `PaperLib.AlgebraicGeometry.Stack.HasAlgSpaceDiagonal`: Artin's stack axiom `[0]`, total
  morphism presheaves on `Scheme`, and scheme/algebraic-space diagonal representability.
* `PaperLib.AlgebraicGeometry.Stack.liftCat`,
  `PaperLib.AlgebraicGeometry.Stack.discreteSchPseudofunctor`: universe-lifting functor on `Cat`
  and the discrete groupoid-valued scheme pseudofunctor (transparent aliases for
  `PaperLib.CategoryTheory.uliftCatFunctor` and
  `PaperLib.AlgebraicGeometry.presheafSchPseudofunctor`).
* `PaperLib.AlgebraicGeometry.Stack.coreAutMulEquiv`,
  `PaperLib.AlgebraicGeometry.Stack.fullyFaithfulAutMulEquiv`,
  `PaperLib.AlgebraicGeometry.Stack.moduleCatSelfEndMulEquiv`,
  `PaperLib.AlgebraicGeometry.Stack.unitQuasicoherentSheaf`,
  `PaperLib.AlgebraicGeometry.Stack.tildeSelfUnitQuasicoherentIso`,
  `PaperLib.AlgebraicGeometry.Stack.autCoreUnitQuasicoherentSheafMulEquivUnits`: canonical
  multiplicative identifications culminating in `Aut(𝒪_{Spec R}) ≃* Rˣ` in
  `corePseudofunctor Descent.qcohPseudofunctor`.

## Main results

* `PaperLib.AlgebraicGeometry.Stack.smoothAtlas_yoneda_map_iff`,
  `PaperLib.AlgebraicGeometry.Stack.etaleAtlas_toSmoothAtlas`,
  `PaperLib.AlgebraicGeometry.Stack.SmoothAtlas.comp_iso`,
  `PaperLib.AlgebraicGeometry.Stack.SmoothAtlas.yoneda_map_comp`,
  `PaperLib.AlgebraicGeometry.Stack.exists_smoothAtlas_of_isAlgebraicSpace`: smooth-atlas
  permanence and existence for algebraic spaces.
* `PaperLib.AlgebraicGeometry.Stack.exists_etale_sections_of_smooth_surjective`,
  `PaperLib.AlgebraicGeometry.Stack.SmoothAtlas.exists_etale_lifts`,
  `PaperLib.AlgebraicGeometry.Stack.SmoothAtlas.isLocallySurjective_etale`,
  `PaperLib.AlgebraicGeometry.Stack.SmoothAtlas.isLocallySurjective_fppf`,
  `PaperLib.AlgebraicGeometry.Stack.smoothAtlas_and_not_etaleAtlas_affineLine`: étale-local
  sections of smooth surjective morphisms, étale/fppf local surjectivity, and separation from
  étale atlases by `𝔸¹_k ⟶ Spec k`.
* `PaperLib.AlgebraicGeometry.Stack.isSheaf_sigmaPresheaf_presheafHom`,
  `PaperLib.AlgebraicGeometry.Stack.isSheaf_autGrpPresheaf`,
  `PaperLib.AlgebraicGeometry.Stack.satisfiesArtinStackAxiom_iff`,
  `PaperLib.AlgebraicGeometry.Stack.isSheaf_totalHomPresheaf`,
  `PaperLib.AlgebraicGeometry.Stack.HasSchemeRepresentableDiagonal.toHasAlgSpaceDiagonal`: sheaf
  properties of isomorphism, total morphism, and automorphism group presheaves on subcanonical
  sites, and diagonal representability implications.
* `PaperLib.AlgebraicGeometry.Stack.isPrestack_discreteSchPseudofunctor_iff`,
  `PaperLib.AlgebraicGeometry.Stack.isStack_discreteSchPseudofunctor_iff`,
  `PaperLib.AlgebraicGeometry.Stack.isStackInGroupoids_discreteSchPseudofunctor_iff`,
  `PaperLib.AlgebraicGeometry.Stack.hasSchemeRepresentableDiagonal_discreteSchPseudofunctor`,
  `PaperLib.AlgebraicGeometry.Stack.satisfiesArtinStackAxiom_discrete_of_isAlgebraicSpace`,
  `PaperLib.AlgebraicGeometry.Stack.hasSchemeRepresentableDiagonal_discrete_of_isAlgebraicSpace`:
  the sheaf--stack dictionary for `discreteSchPseudofunctor` and realization of algebraic spaces
  as fppf stacks in groupoids with scheme-representable diagonal.
* `PaperLib.AlgebraicGeometry.Stack.not_isDiscrete_coreQcohPseudofunctor_rat`,
  `PaperLib.AlgebraicGeometry.Stack.not_isInGroupoids_qcohPseudofunctor`: nontrivial non-discrete
  groupoid core witness over `ℚ` and non-groupoidality of `qcohPseudofunctor`.

## Implementation notes

* Reuses `IsInGroupoids`, `IsStackInGroupoids`, `corePseudofunctor`, `uliftCatFunctor`, and
  `presheafSchPseudofunctor` from `PaperLib.AlgebraicGeometry.Stack.Groupoid` and
  `PaperLib.AlgebraicGeometry.Stack.Discrete`.
* All public declarations live in `namespace PaperLib.AlgebraicGeometry.Stack`; the `ULift`
  groupoid instance is kept `private`, and the nontrivial rational automorphism witness
  `PaperLib.AlgebraicGeometry.Stack.instNontrivialAutCoreUnitQuasicoherentSheafRat` is marked
  `scoped`.

## References

* M. Artin, *Versal deformations and algebraic stacks*, Inventiones mathematicae (1974),
  doi:10.1007/bf01390174.
* G. Laumon and L. Moret-Bailly, *Champs algébriques* (2000), Springer, ISBN 9783540657613,
  doi:10.1007/978-3-540-24899-6.
* M. C. Olsson, *Logarithmic geometry and algebraic stacks*, Annales Scientifiques de l'École
  Normale Supérieure (2003), doi:10.1016/j.ansens.2002.11.001.
* M. Olsson, *Algebraic Spaces and Stacks* (2016), American Mathematical Society,
  ISBN 9781470427986, doi:10.1090/coll/062.
* A. Vistoli, *Intersection theory on algebraic stacks and on their moduli spaces*, Inventiones
  mathematicae (1989), doi:10.1007/bf01388892.
-/

public section

open CategoryTheory Limits Opposite Bicategory

namespace PaperLib.AlgebraicGeometry.Stack

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open PaperLib.CategoryTheory (uliftCatFunctor)
open PaperLib.CategoryTheory.Pseudofunctor
  (IsInGroupoids IsStackInGroupoids corePseudofunctor isStackInGroupoids_iff)
open PaperLib.AlgebraicGeometry
  (presheafSchPseudofunctor isPrestackFor_presheafSchPseudofunctor_iff
    isStackFor_presheafSchPseudofunctor_iff isPrestack_presheafSchPseudofunctor_iff
    isStack_presheafSchPseudofunctor_iff_isSheaf)
open scoped PaperLib.CategoryTheory PaperLib.CategoryTheory.Pseudofunctor

/-! ### 1. Smooth Atlases on `SchemePresheaf` and Étale Slicing -/

section SmoothAtlases

open TauCeti.AlgebraicGeometry.Spaces Polynomial

universe u

/-- A morphism `a : h_U ⟶ F` from the functor of points of a scheme `U` to a presheaf `F` on schemes
is a **smooth atlas** if `a` is representable by schemes and its base change along every morphism
`h_T ⟶ F` from a scheme is smooth and surjective. -/
@[mk_iff]
structure SmoothAtlas {F : SchemePresheaf.{u}} {U : Scheme.{u}} (a : yoneda.obj U ⟶ F) : Prop where
  /-- Every scheme base change of `a` is smooth. -/
  smooth : MorphismProperty.presheaf @Smooth a
  /-- Every scheme base change of `a` is surjective. -/
  surjective : MorphismProperty.presheaf @Surjective a

attribute [grind =] smoothAtlas_iff

namespace SmoothAtlas

variable {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}

/-- Every smooth atlas is relatively representable by schemes along `yoneda`. -/
theorem relativelyRepresentable (ha : SmoothAtlas a) : yoneda.relativelyRepresentable a :=
  ha.smooth.rep

/-- The base-changed projection `U ×_F T ⟶ T` of a smooth atlas along `g : h_T ⟶ F` is smooth. -/
theorem smooth_snd (ha : SmoothAtlas a) {T : Scheme.{u}} (g : yoneda.obj T ⟶ F) :
    Smooth (ha.relativelyRepresentable.snd g) :=
  ha.smooth.property_snd g

/-- The base-changed projection `U ×_F T ⟶ T` of a smooth atlas along `g : h_T ⟶ F` is
surjective. -/
theorem surjective_snd (ha : SmoothAtlas a) {T : Scheme.{u}} (g : yoneda.obj T ⟶ F) :
    Surjective (ha.relativelyRepresentable.snd g) :=
  ha.surjective.property_snd g

/-- A morphism `a : h_U ⟶ F` representable by schemes whose base-changed second projections are
all smooth and surjective is a smooth atlas. -/
theorem of_snd (hr : yoneda.relativelyRepresentable a)
    (hsm : ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ F), Smooth (hr.snd g))
    (hsurj : ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ F), Surjective (hr.snd g)) :
    SmoothAtlas a :=
  have : MorphismProperty.RespectsIso @Smooth.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  ⟨MorphismProperty.relative_of_snd hr hsm, MorphismProperty.relative_of_snd hr hsurj⟩

/-- Postcomposing a smooth atlas with an isomorphism of presheaves yields a smooth atlas. -/
theorem comp_iso (ha : SmoothAtlas a) {G : SchemePresheaf.{u}} (e : F ≅ G) :
    SmoothAtlas (a ≫ e.hom) :=
  ⟨(MorphismProperty.relative_respectsIso _).postcomp _ e.hom _ ha.smooth,
    (MorphismProperty.relative_respectsIso _).postcomp _ e.hom _ ha.surjective⟩

end SmoothAtlas

/-- Every étale atlas on a presheaf of schemes is a smooth atlas, since étale morphisms of schemes
are smooth. -/
theorem etaleAtlas_toSmoothAtlas {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) : SmoothAtlas a :=
  SmoothAtlas.of_snd ha.relativelyRepresentable
    (fun _ g ↦ have := ha.etale_snd g; inferInstance) fun _ g ↦ ha.surjective_snd g

/-- For any morphism of schemes `f : U ⟶ X`, the Yoneda morphism `h_U ⟶ h_X` is a smooth atlas if
and only if `f` is smooth and surjective. -/
@[simp, grind =]
theorem smoothAtlas_yoneda_map_iff {U X : Scheme.{u}} (f : U ⟶ X) :
    SmoothAtlas (yoneda.map f) ↔ Smooth f ∧ Surjective f :=
  ⟨fun ha ↦ ⟨MorphismProperty.of_relative_map ha.smooth,
      MorphismProperty.of_relative_map ha.surjective⟩,
    fun ⟨hf, hs⟩ ↦ ⟨MorphismProperty.relative_map hf, MorphismProperty.relative_map hs⟩⟩

/-- Any isomorphism `a : h_U ⟶ F` from a representable scheme presheaf is a smooth atlas. -/
theorem SmoothAtlas.of_isIso {F : SchemePresheaf.{u}} {U : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    [IsIso a] : SmoothAtlas a :=
  etaleAtlas_toSmoothAtlas (EtaleAtlas.of_isIso a)

/-- Precomposing a smooth atlas `a : h_U ⟶ F` with a smooth surjective morphism of schemes
`f : V ⟶ U` produces a smooth atlas `h_V ⟶ F`. -/
theorem SmoothAtlas.yoneda_map_comp {F : SchemePresheaf.{u}} {U V : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : SmoothAtlas a) (f : V ⟶ U) [Smooth f] [Surjective f] :
    SmoothAtlas (yoneda.map f ≫ a) := by
  have : MorphismProperty.IsStableUnderComposition @Smooth.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Smooth.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Smooth.{u})
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
  have hf := (smoothAtlas_yoneda_map_iff f).2 ⟨‹_›, ‹_›⟩
  exact ⟨MorphismProperty.comp_mem _ _ _ hf.smooth ha.smooth,
    MorphismProperty.comp_mem _ _ _ hf.surjective ha.surjective⟩

/-- Every algebraic space admits a smooth atlas (namely, any of its étale atlases). -/
theorem exists_smoothAtlas_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), SmoothAtlas a :=
  let ⟨U, a, ha⟩ := hF.exists_etaleAtlas; ⟨U, a, etaleAtlas_toSmoothAtlas ha⟩

/-- **Étale-local sections of smooth surjective morphisms**: for every smooth surjective morphism
of schemes `p : U ⟶ T`, there exist an étale covering family `{e i : W i ⟶ T}` in
`Scheme.etaleTopology T` and local sections `s i : W i ⟶ U` satisfying `s i ≫ p = e i`. -/
theorem exists_etale_sections_of_smooth_surjective {U T : Scheme.{u}} (p : U ⟶ T)
    [Smooth p] [Surjective p] :
    ∃ (ι : Type u) (W : ι → Scheme.{u}) (e : ∀ i, W i ⟶ T) (s : ∀ i, W i ⟶ U),
      (∀ i, Etale (e i)) ∧ Sieve.ofArrows W e ∈ Scheme.etaleTopology T ∧
        ∀ i, s i ≫ p = e i := by
  have hcov : ∀ t : T, ∃ (W : Scheme.{u}) (e : W ⟶ T) (s : W ⟶ U),
      Etale e ∧ t ∈ Set.range e ∧ s ≫ p = e :=
    fun t ↦ Scheme.exists_etale_comp_mem_range_of_smooth p (p.surjective t)
  choose W e s het ht hsp using hcov
  refine ⟨T, W, e, s, het, ?_, hsp⟩
  have hmem : Presieve.ofArrows W e ∈ (Scheme.precoverage @Etale) T :=
    (Scheme.ofArrows_mem_precoverage_iff @Etale).mpr ⟨fun t ↦ ⟨t, ht t⟩, het⟩
  simpa only [Sieve.ofArrows] using Precoverage.generate_mem_toGrothendieck hmem

/-- **Étale-local lifting along a smooth atlas**: for every smooth atlas `a : h_U ⟶ F`, every
scheme `T`, and every morphism `g : h_T ⟶ F`, there exist an étale covering family
`{e i : W i ⟶ T}` in `Scheme.etaleTopology T` and morphisms `u i : W i ⟶ U` such that
`yoneda.map (u i) ≫ a = yoneda.map (e i) ≫ g`. -/
theorem SmoothAtlas.exists_etale_lifts {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : SmoothAtlas a) {T : Scheme.{u}} (g : yoneda.obj T ⟶ F) :
    ∃ (ι : Type u) (W : ι → Scheme.{u}) (e : ∀ i, W i ⟶ T) (u : ∀ i, W i ⟶ U),
      (∀ i, Etale (e i)) ∧ Sieve.ofArrows W e ∈ Scheme.etaleTopology T ∧
        ∀ i, yoneda.map (u i) ≫ a = yoneda.map (e i) ≫ g := by
  let p := ha.relativelyRepresentable.snd g
  have : Smooth p := ha.smooth_snd g
  have : Surjective p := ha.surjective_snd g
  obtain ⟨ι, W, e, s, het, hmem, hsp⟩ := exists_etale_sections_of_smooth_surjective p
  refine ⟨ι, W, e, fun i ↦ s i ≫ ha.relativelyRepresentable.fst' g, het, hmem, fun i ↦ ?_⟩
  rw [Functor.map_comp, Category.assoc, ha.relativelyRepresentable.map_fst',
    ha.relativelyRepresentable.w g, ← Functor.map_comp_assoc, hsp]

/-- Every smooth atlas `a : h_U ⟶ F` is locally surjective in the big étale topology
`Scheme.etaleTopology`. -/
theorem SmoothAtlas.isLocallySurjective_etale {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : SmoothAtlas a) :
    Presheaf.IsLocallySurjective Scheme.etaleTopology a where
  imageSieve_mem {T} x := by
    obtain ⟨ι, W, e, u, -, hmem, heq⟩ := ha.exists_etale_lifts (yonedaEquiv.symm x)
    refine GrothendieckTopology.superset_covering Scheme.etaleTopology ?_ hmem
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Z f ⟨i⟩
    refine ⟨u i, ?_⟩
    have happ := congrArg (fun k ↦ k.app (op (W i)) (𝟙 (W i))) (heq i)
    have hrhs : (yoneda.map (e i) ≫ yonedaEquiv.symm x).app (op (W i)) (𝟙 (W i)) =
        F.map (e i).op x := by
      rw [← yonedaEquiv_apply, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    have hlhs : (yoneda.map (u i) ≫ a).app (op (W i)) (𝟙 (W i)) = a.app (op (W i)) (u i) := by
      simp [Category.id_comp]
    exact hlhs.symm.trans (happ.trans hrhs)

/-- Every smooth atlas `a : h_U ⟶ F` is locally surjective in `Scheme.fppfTopology`. -/
theorem SmoothAtlas.isLocallySurjective_fppf {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : SmoothAtlas a) :
    Presheaf.IsLocallySurjective Scheme.fppfTopology a where
  imageSieve_mem {T} x :=
    Scheme.etaleTopology_le_fppfTopology T (ha.isLocallySurjective_etale.imageSieve_mem x)

/-- Over any field `k`, the affine-line projection `π : Spec k[X] ⟶ Spec k` induces a smooth atlas
`yoneda.map π` that is **not** an étale atlas (positive relative dimension `1`, witnessed by
`Ω¹_{k[X]/k} ≃ₗ k[X] ≠ 0`). -/
theorem smoothAtlas_and_not_etaleAtlas_affineLine (k : Type u) [Field k] :
    let π : Spec (CommRingCat.of k[X]) ⟶ Spec (CommRingCat.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
    SmoothAtlas (yoneda.map π) ∧ ¬ EtaleAtlas (yoneda.map π) := by
  intro π
  have hsm_alg : Algebra.Smooth k k[X] :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have hsm : Smooth π :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hsm_alg)
  have hsurj : Surjective π := by
    let s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[X]) :=
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
    have hsπ : s ≫ π = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; ext x; simp
    exact ⟨fun p ↦ ⟨s p, congr($(hsπ).base p)⟩⟩
  have hnet : ¬ Etale π := by
    intro het
    have : Algebra.Etale k k[X] :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp het)
    have hsub : Subsingleton Ω[k[X]⁄k] := inferInstance
    let e := KaehlerDifferential.polynomialEquiv k
    exact one_ne_zero (α := k[X]) (e.symm.injective (hsub.elim (e.symm 1) (e.symm 0)))
  exact ⟨(smoothAtlas_yoneda_map_iff π).2 ⟨hsm, hsurj⟩,
    fun ha ↦ hnet ((etaleAtlas_yoneda_map_iff π).1 ha).1⟩

end SmoothAtlases

/-! ### 2. Groupoid-Valued Pseudofunctors, Stacks in Groupoids, and Isomorphism Sheaves -/

section GroupoidPseudofunctors

open _root_.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe v u v' u'

variable {C : Type u} [Category.{v} C]

/-- In a groupoid-valued pseudofunctor `𝒳`, every section of `𝒳.presheafHom x y` over
`T : Over S` is invertible, identifying `(𝒳.presheafHom x y).obj (op T)` with the type of
isomorphisms `(T.hom^* x) ≅ (T.hom^* y)`. -/
@[expose] noncomputable def isomPresheafEquiv (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [IsInGroupoids 𝒳] {S : C} (x y : 𝒳.obj (.mk (op S))) (T : Over S) :
    (𝒳.presheafHom x y).obj (op T) ≃
      ((𝒳.map (.toLoc T.hom.op)).toFunctor.obj x ≅
        (𝒳.map (.toLoc T.hom.op)).toFunctor.obj y) where
  toFun f := @asIso _ _ _ _ f (IsGroupoid.all_isIso f)
  invFun e := e.hom
  left_inv _ := rfl
  right_inv _ := by ext; rfl

/-- The underlying morphism of `isomPresheafEquiv 𝒳 x y T f` is `f`. -/
@[grind =]
theorem isomPresheafEquiv_apply_hom (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [IsInGroupoids 𝒳] {S : C} (x y : 𝒳.obj (.mk (op S))) (T : Over S)
    (f : (𝒳.presheafHom x y).obj (op T)) : (isomPresheafEquiv 𝒳 x y T f).hom = f := rfl

/-- The inverse of `isomPresheafEquiv 𝒳 x y T` sends an isomorphism `e` to `e.hom`. -/
@[grind =]
theorem isomPresheafEquiv_symm_apply (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [IsInGroupoids 𝒳] {S : C} (x y : 𝒳.obj (.mk (op S))) (T : Over S)
    (e : (𝒳.map (.toLoc T.hom.op)).toFunctor.obj x ≅ (𝒳.map (.toLoc T.hom.op)).toFunctor.obj y) :
    (isomPresheafEquiv 𝒳 x y T).symm e = e.hom := rfl

/-- Functoriality of `pullHom` with respect to composition of morphisms in fiber categories. -/
@[simp]
theorem pullHom_comp {𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {X₁ X₂ X₃ Y Y' : C} {M₁ : 𝒳.obj (.mk (op X₁))} {M₂ : 𝒳.obj (.mk (op X₂))}
    {M₃ : 𝒳.obj (.mk (op X₃))} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
    (φ : (𝒳.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (𝒳.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (𝒳.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (𝒳.map f₃.op.toLoc).toFunctor.obj M₃)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (hgf₁ : g ≫ f₁ = gf₁ := by cat_disch) (hgf₂ : g ≫ f₂ = gf₂ := by cat_disch)
    (hgf₃ : g ≫ f₃ = gf₃ := by cat_disch) :
    pullHom (φ ≫ ψ) g gf₁ gf₃ hgf₁ hgf₃ =
      pullHom φ g gf₁ gf₂ hgf₁ hgf₂ ≫ pullHom ψ g gf₂ gf₃ hgf₂ hgf₃ := by
  simp [pullHom, ← reassoc_of% Cat.Hom₂.comp_app]

/-- `pullHom` preserves identity morphisms on pullbacks. -/
@[simp]
theorem pullHom_id_hom {𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {X Y Y' : C} {M : 𝒳.obj (.mk (op X))} {f : Y ⟶ X}
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (hgf : g ≫ f = gf := by cat_disch) :
    pullHom (𝟙 ((𝒳.map f.op.toLoc).toFunctor.obj M)) g gf gf hgf hgf = 𝟙 _ := by
  simp [pullHom, ← Cat.Hom₂.comp_app]

/-- The **automorphism group presheaf** `Aut_S(x) : (Over S)ᵒᵖ ⥤ GrpCat` of an object
`x ∈ 𝒳(S)` in a `Cat`-valued pseudofunctor `𝒳`, sending `p : T ⟶ S` to `Aut(p^* x)` with group
structure compatible with `pullHom`. -/
@[expose] def autGrpPresheaf (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {S : C} (x : 𝒳.obj (.mk (op S))) :
    (Over S)ᵒᵖ ⥤ GrpCat.{v'} where
  obj T := GrpCat.of (Aut ((𝒳.map (.toLoc T.unop.hom.op)).toFunctor.obj x))
  map {T₁ T₂} p := GrpCat.ofHom
    { toFun e := .of
        { hom := pullHom e.asIso.hom p.unop.left T₂.unop.hom T₂.unop.hom
          inv := pullHom e.asIso.inv p.unop.left T₂.unop.hom T₂.unop.hom
          hom_inv_id := by
            rw [← pullHom_comp e.asIso.hom e.asIso.inv p.unop.left T₂.unop.hom T₂.unop.hom
              T₂.unop.hom, e.asIso.hom_inv_id, pullHom_id_hom p.unop.left T₂.unop.hom]
          inv_hom_id := by
            rw [← pullHom_comp e.asIso.inv e.asIso.hom p.unop.left T₂.unop.hom T₂.unop.hom
              T₂.unop.hom, e.asIso.inv_hom_id, pullHom_id_hom p.unop.left T₂.unop.hom] }
      map_one' := by ext; exact pullHom_id_hom p.unop.left T₂.unop.hom
      map_mul' e₁ e₂ := by
        ext
        exact pullHom_comp e₂.asIso.hom e₁.asIso.hom p.unop.left T₂.unop.hom T₂.unop.hom
          T₂.unop.hom }
  map_id _ := by ext e : 2; exact Aut.ext (Iso.ext (by simp))
  map_comp _ _ := by ext e : 2; exact Aut.ext (Iso.ext (by simp))

/-- Value of `autGrpPresheaf 𝒳 x` on an object `T : (Over S)ᵒᵖ`. -/
@[grind =]
theorem autGrpPresheaf_obj (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {S : C}
    (x : 𝒳.obj (.mk (op S))) (T : (Over S)ᵒᵖ) : (autGrpPresheaf 𝒳 x).obj T =
      GrpCat.of (Aut ((𝒳.map (.toLoc T.unop.hom.op)).toFunctor.obj x)) := rfl

/-- The forward morphism of an automorphism pulled back along `autGrpPresheaf 𝒳 x` is given by
`pullHom`. -/
@[simp, grind =]
theorem autGrpPresheaf_map_apply_asIso_hom (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {S : C} (x : 𝒳.obj (.mk (op S))) {T₁ T₂ : (Over S)ᵒᵖ} (p : T₁ ⟶ T₂)
    (e : Aut ((𝒳.map (.toLoc T₁.unop.hom.op)).toFunctor.obj x)) :
    (((autGrpPresheaf 𝒳 x).map p).hom e).asIso.hom =
      pullHom e.asIso.hom p.unop.left T₂.unop.hom T₂.unop.hom := rfl

/-- The inverse morphism of an automorphism pulled back along `autGrpPresheaf 𝒳 x` is given by
`pullHom`. -/
@[simp, grind =]
theorem autGrpPresheaf_map_apply_asIso_inv (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {S : C} (x : 𝒳.obj (.mk (op S))) {T₁ T₂ : (Over S)ᵒᵖ} (p : T₁ ⟶ T₂)
    (e : Aut ((𝒳.map (.toLoc T₁.unop.hom.op)).toFunctor.obj x)) :
    (((autGrpPresheaf 𝒳 x).map p).hom e).asIso.inv =
      pullHom e.asIso.inv p.unop.left T₂.unop.hom T₂.unop.hom := rfl

/-- When `𝒳` is valued in groupoids, the underlying type presheaf of `autGrpPresheaf 𝒳 x` is
naturally isomorphic to `𝒳.presheafHom x x`. -/
@[expose] noncomputable def autGrpPresheafForgetIso (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [IsInGroupoids 𝒳] {S : C} (x : 𝒳.obj (.mk (op S))) :
    autGrpPresheaf 𝒳 x ⋙ forget GrpCat.{v'} ≅ 𝒳.presheafHom x x :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso
      { toFun := fun e ↦ e.asIso.hom
        invFun := fun f ↦ .of (isomPresheafEquiv 𝒳 x x T.unop f)
        left_inv := fun _ ↦ Aut.ext (Iso.ext rfl)
        right_inv := fun _ ↦ rfl })
    (fun _ ↦ by ext (e : Aut ((𝒳.map (.toLoc _)).toFunctor.obj x)); rfl)

/-- The forward component of `autGrpPresheafForgetIso 𝒳 x` sends an automorphism `e` to its
underlying morphism `e.asIso.hom`. -/
@[grind =]
theorem autGrpPresheafForgetIso_hom_app_apply (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [IsInGroupoids 𝒳] {S : C} (x : 𝒳.obj (.mk (op S))) (T : (Over S)ᵒᵖ)
    (e : (autGrpPresheaf 𝒳 x ⋙ forget GrpCat.{v'}).obj T) :
    (autGrpPresheafForgetIso 𝒳 x).hom.app T e = e.asIso.hom := rfl

/-- The inverse component of `autGrpPresheafForgetIso 𝒳 x` upgrades a self-morphism `f` via
`isomPresheafEquiv 𝒳 x x`. -/
@[grind =]
theorem autGrpPresheafForgetIso_inv_app_apply (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [IsInGroupoids 𝒳] {S : C} (x : 𝒳.obj (.mk (op S))) (T : (Over S)ᵒᵖ)
    (f : (𝒳.presheafHom x x).obj T) :
    (autGrpPresheafForgetIso 𝒳 x).inv.app T f = .of (isomPresheafEquiv 𝒳 x x T.unop f) := rfl

/-- For any prestack `𝒳` over a subcanonical Grothendieck topology `J` on `C` and any objects
`x, y ∈ 𝒳(S)`, the total extension `Over.sigmaPresheaf (𝒳.presheafHom x y)` (`T ↦ Σ p : T ⟶ S,
(p^* x ⟶ p^* y)`) is a `J`-sheaf on `C`. -/
theorem isSheaf_sigmaPresheaf_presheafHom (J : GrothendieckTopology C) [J.Subcanonical]
    (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) [𝒳.IsPrestack J]
    {S : C} (x y : 𝒳.obj (.mk (op S))) :
    Presheaf.IsSheaf J (Over.sigmaPresheaf (𝒳.presheafHom x y)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  have hS : Presieve.IsSheaf J (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S)
  rw [← Over.isSheaf_over_iff_isSheaf_sigmaPresheaf J hS, ← isSheaf_iff_isSheaf_of_type]
  exact CategoryTheory.Pseudofunctor.IsPrestack.isSheaf J x y

/-- For any groupoid-valued `J`-prestack `𝒳` and any object `x ∈ 𝒳(S)`, the automorphism group
presheaf `autGrpPresheaf 𝒳 x` is a sheaf of groups on `(Over S, J.over S)`. -/
theorem isSheaf_autGrpPresheaf (J : GrothendieckTopology C)
    (𝒳 : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) [IsInGroupoids 𝒳] [𝒳.IsPrestack J]
    {S : C} (x : 𝒳.obj (.mk (op S))) :
    Presheaf.IsSheaf (J.over S) (autGrpPresheaf 𝒳 x) :=
  Presheaf.isSheaf_of_isSheaf_comp (J.over S) (autGrpPresheaf 𝒳 x) (forget GrpCat.{v'})
    ((Presheaf.isSheaf_of_iso_iff (autGrpPresheafForgetIso 𝒳 x)).2
      (CategoryTheory.Pseudofunctor.IsPrestack.isSheaf J x x))

end GroupoidPseudofunctors

/-! ### 3. Artin's Stack Axiom `[0]` and Diagonal Representability on `SchPseudofunctor` -/

section ArtinStackAxiom

universe u

/-- **Artin's Stack Axiom `[0]`**: a pseudofunctor `𝒳 : SchPseudofunctor.{u}` on schemes is a
stack in groupoids for the big `fppf` topology `Scheme.fppfTopology`. -/
abbrev SatisfiesArtinStackAxiom (𝒳 : SchPseudofunctor.{u}) : Prop :=
  IsStackInGroupoids 𝒳 Scheme.fppfTopology

/-- Artin's stack axiom `[0]` holds if and only if `𝒳` is an `fppf` stack and valued in
groupoids. -/
@[grind =]
theorem satisfiesArtinStackAxiom_iff (𝒳 : SchPseudofunctor.{u}) :
    SatisfiesArtinStackAxiom 𝒳 ↔ 𝒳.IsStack Scheme.fppfTopology ∧ IsInGroupoids 𝒳 :=
  isStackInGroupoids_iff 𝒳 Scheme.fppfTopology

/-- The **total morphism (or isomorphism) presheaf** on `Scheme.{u}` associated to two objects
`x, y ∈ 𝒳(S)` over a scheme `S`, sending `T` to `Σ p : T ⟶ S, (p^* x ⟶ p^* y)`. -/
@[expose] def totalHomPresheaf (𝒳 : SchPseudofunctor.{u}) {S : Scheme.{u}}
    (x y : 𝒳.obj (.mk (op S))) : SchemePresheaf.{u} :=
  Over.sigmaPresheaf (𝒳.presheafHom x y)

/-- Unfolds `totalHomPresheaf 𝒳 x y` to `Over.sigmaPresheaf (𝒳.presheafHom x y)`. -/
theorem totalHomPresheaf_def (𝒳 : SchPseudofunctor.{u}) {S : Scheme.{u}}
    (x y : 𝒳.obj (.mk (op S))) :
    totalHomPresheaf 𝒳 x y = Over.sigmaPresheaf (𝒳.presheafHom x y) := rfl

/-- Sections of `totalHomPresheaf 𝒳 x y` over `T : Scheme.{u}ᵒᵖ` are pairs `(p : T.unop ⟶ S, φ)`
with `φ` in `(𝒳.presheafHom x y).obj (op (Over.mk p))`. -/
@[simp, grind =]
theorem totalHomPresheaf_obj (𝒳 : SchPseudofunctor.{u}) {S : Scheme.{u}}
    (x y : 𝒳.obj (.mk (op S))) (T : Scheme.{u}ᵒᵖ) : (totalHomPresheaf 𝒳 x y).obj T =
      Σ p : T.unop ⟶ S, (𝒳.presheafHom x y).obj (op (Over.mk p)) := rfl

/-- When `𝒳` is a `J`-prestack on schemes for a subcanonical topology `J` (such as Zariski,
Nisnevich, étale, syntomic, fppf, or fpqc), `totalHomPresheaf 𝒳 x y` is a `J`-sheaf. -/
theorem isSheaf_totalHomPresheaf (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical]
    (𝒳 : SchPseudofunctor.{u}) [𝒳.IsPrestack J] {S : Scheme.{u}}
    (x y : 𝒳.obj (.mk (op S))) :
    Presheaf.IsSheaf J (totalHomPresheaf 𝒳 x y) :=
  isSheaf_sigmaPresheaf_presheafHom J 𝒳 x y

/-- A pseudofunctor `𝒳 : SchPseudofunctor.{u}` has **scheme-representable diagonal** if for every
scheme `S` and all objects `x, y ∈ 𝒳(S)`, the total morphism presheaf `totalHomPresheaf 𝒳 x y` on
`Scheme.{u}` is representable by a scheme. -/
@[mk_iff]
class HasSchemeRepresentableDiagonal (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Every total morphism presheaf `totalHomPresheaf 𝒳 x y` is representable by a scheme. -/
  isRepresentable_totalHomPresheaf :
    ∀ ⦃S : Scheme.{u}⦄ (x y : 𝒳.obj (.mk (op S))), (totalHomPresheaf 𝒳 x y).IsRepresentable

attribute [grind =] hasSchemeRepresentableDiagonal_iff

/-- A pseudofunctor `𝒳 : SchPseudofunctor.{u}` has **algebraic-space-representable diagonal** if
for every scheme `S` and all objects `x, y ∈ 𝒳(S)`, the total morphism presheaf
`totalHomPresheaf 𝒳 x y` is an algebraic space (`Spaces.IsAlgebraicSpace`). -/
@[mk_iff]
class HasAlgSpaceDiagonal (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- Every total morphism presheaf `totalHomPresheaf 𝒳 x y` is an algebraic space. -/
  isAlgebraicSpace_totalHomPresheaf :
    ∀ ⦃S : Scheme.{u}⦄ (x y : 𝒳.obj (.mk (op S))), Spaces.IsAlgebraicSpace (totalHomPresheaf 𝒳 x y)

attribute [grind =] hasAlgSpaceDiagonal_iff

/-- Every pseudofunctor with scheme-representable diagonal also has algebraic-space-representable
diagonal, since every representable scheme presheaf is an algebraic space. -/
theorem HasSchemeRepresentableDiagonal.toHasAlgSpaceDiagonal {𝒳 : SchPseudofunctor.{u}}
    (h : HasSchemeRepresentableDiagonal 𝒳) : HasAlgSpaceDiagonal 𝒳 where
  isAlgebraicSpace_totalHomPresheaf _ x y :=
    let := h.isRepresentable_totalHomPresheaf x y
    Spaces.IsAlgebraicSpace.of_isRepresentable (totalHomPresheaf 𝒳 x y)

/-- Automatic instance upgrading `HasSchemeRepresentableDiagonal` to `HasAlgSpaceDiagonal`. -/
instance (priority := 900) instHasAlgSpaceDiagonalOfHasSchemeRepresentableDiagonal
    (𝒳 : SchPseudofunctor.{u}) [h : HasSchemeRepresentableDiagonal 𝒳] :
    HasAlgSpaceDiagonal 𝒳 :=
  h.toHasAlgSpaceDiagonal

end ArtinStackAxiom

/-! ### 4. Discrete Presheaf Embedding and the Sheaf--Stack Dictionary -/

section LiftCat

universe w v u

attribute [local instance] uliftCategory

/-- Universe-lifting functor `Cat.{v, u} ⥤ Cat.{v, max u w}` raising object universes via `ULift`
while keeping morphism universes unchanged (alias of `uliftCatFunctor`). -/
abbrev liftCat : Cat.{v, u} ⥤ Cat.{v, max u w} :=
  uliftCatFunctor.{w, v, u}

/-- `ULift C` of a groupoid `C` is a groupoid. -/
private instance instIsGroupoidULift {C : Type u} [Category.{v} C] [IsGroupoid C] :
    IsGroupoid (ULift.{w} C) where
  all_isIso f := by
    have hf : IsIso (ULift.downFunctor.map f) := IsGroupoid.all_isIso _
    exact ⟨⟨hf.out.choose, hf.out.choose_spec.1, hf.out.choose_spec.2⟩⟩

end LiftCat

section DiscretePseudofunctor

universe u

attribute [local instance] uliftCategory

/-- The **discrete scheme pseudofunctor** `𝒟(F) : SchPseudofunctor.{u}` associated to a presheaf
of sets `F : SchemePresheaf.{u}`, sending `S` to the discrete category `ULift.{u + 1}
(Discrete (F(S)))` (alias of `presheafSchPseudofunctor`). -/
abbrev discreteSchPseudofunctor (F : SchemePresheaf.{u}) : SchPseudofunctor.{u} :=
  presheafSchPseudofunctor F

/-- Unfolds `discreteSchPseudofunctor F` to `(F ⋙ typeToCat ⋙ liftCat).toPseudofunctor'`. -/
theorem discreteSchPseudofunctor_def (F : SchemePresheaf.{u}) :
    discreteSchPseudofunctor F = (F ⋙ typeToCat.{u} ⋙ liftCat.{u + 1, u, u}).toPseudofunctor' :=
  rfl

/-- Fiber category of `discreteSchPseudofunctor F` at `S : LocallyDiscrete Scheme.{u}ᵒᵖ`. -/
@[grind =]
theorem discreteSchPseudofunctor_obj (F : SchemePresheaf.{u}) (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (discreteSchPseudofunctor F).obj S = Cat.of (ULift.{u + 1} (Discrete (F.obj S.as))) := rfl

/-- Pullback action of `discreteSchPseudofunctor F` along `f : T ⟶ S` agrees with `F.map f.op`. -/
@[grind =]
theorem discreteSchPseudofunctor_map_obj_down_as (F : SchemePresheaf.{u})
    {S T : Scheme.{u}} (f : T ⟶ S) (x : (discreteSchPseudofunctor F).obj (.mk (op S))) :
    (((discreteSchPseudofunctor F).map f.op.toLoc).toFunctor.obj x).down.as =
      F.map f.op x.down.as := rfl

/-- Every discrete scheme pseudofunctor `discreteSchPseudofunctor F` is valued in groupoids. -/
instance instIsInGroupoidsDiscreteSchPseudofunctor (F : SchemePresheaf.{u}) :
    IsInGroupoids (discreteSchPseudofunctor F) where
  isGroupoid S := inferInstanceAs (IsGroupoid (ULift.{u + 1} (Discrete (F.obj S.as))))

private lemma discrete_hom_subsingleton (F : SchemePresheaf.{u}) {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (M N : (discreteSchPseudofunctor F).obj S) : Subsingleton (M ⟶ N) :=
  ⟨fun f g ↦ @Subsingleton.elim (Discrete.mk M.down.as ⟶ Discrete.mk N.down.as) inferInstance f g⟩

private lemma discrete_eq_of_hom {F : SchemePresheaf.{u}} {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {M N : (discreteSchPseudofunctor F).obj S} (f : M ⟶ N) : M.down.as = N.down.as :=
  Discrete.eq_of_hom (f : Discrete.mk M.down.as ⟶ Discrete.mk N.down.as)

private def discrete_hom_of_eq {F : SchemePresheaf.{u}} {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {M N : (discreteSchPseudofunctor F).obj S} (h : M.down.as = N.down.as) : M ⟶ N :=
  (Discrete.eqToHom h : Discrete.mk M.down.as ⟶ Discrete.mk N.down.as)

/-- Sections of `presheafHom` for `discreteSchPseudofunctor F` over any `T : Over S` form a
`Subsingleton`. -/
instance instSubsingletonPresheafHomDiscreteSchPseudofunctor (F : SchemePresheaf.{u})
    {S : Scheme.{u}} (x y : (discreteSchPseudofunctor F).obj (.mk (op S))) (T : Over S) :
    Subsingleton (((discreteSchPseudofunctor F).presheafHom x y).obj (op T)) :=
  discrete_hom_subsingleton F _ _

/-- Sections of `presheafHom` on `discreteSchPseudofunctor F` at `x, y` over `p : T ⟶ S` exist if
and only if `F(p)(x) = F(p)(y)`. -/
@[grind =]
theorem nonempty_presheafHom_discreteSchPseudofunctor_iff (F : SchemePresheaf.{u})
    {S : Scheme.{u}} (x y : (discreteSchPseudofunctor F).obj (.mk (op S))) (T : Over S) :
    Nonempty (((discreteSchPseudofunctor F).presheafHom x y).obj (op T)) ↔
      F.map T.hom.op x.down.as = F.map T.hom.op y.down.as :=
  ⟨fun ⟨h⟩ ↦ discrete_eq_of_hom h, fun h ↦ ⟨discrete_hom_of_eq h⟩⟩

/-- For any sieve `R` on `S`, `discreteSchPseudofunctor F` satisfies `IsPrestackFor R.arrows` if
and only if `F` is separated for `R.arrows`. -/
theorem isPrestackFor_discreteSchPseudofunctor_iff (F : SchemePresheaf.{u})
    {S : Scheme.{u}} (R : Sieve S) :
    (discreteSchPseudofunctor F).IsPrestackFor R.arrows ↔ Presieve.IsSeparatedFor F R.arrows :=
  isPrestackFor_presheafSchPseudofunctor_iff F R.arrows

/-- For any sieve `R` on `S`, `discreteSchPseudofunctor F` satisfies effective descent
(`IsStackFor R.arrows`) if and only if `F` satisfies the sheaf condition `IsSheafFor F R.arrows`. -/
theorem isStackFor_discreteSchPseudofunctor_iff (F : SchemePresheaf.{u})
    {S : Scheme.{u}} (R : Sieve S) :
    (discreteSchPseudofunctor F).IsStackFor R.arrows ↔ Presieve.IsSheafFor F R.arrows :=
  isStackFor_presheafSchPseudofunctor_iff F R.arrows

/-- **Sheaf--prestack dictionary**: for any Grothendieck topology `J` on `Scheme.{u}`,
`discreteSchPseudofunctor F` is a `J`-prestack if and only if `F` is `J`-separated. -/
@[grind =]
theorem isPrestack_discreteSchPseudofunctor_iff (F : SchemePresheaf.{u})
    (J : GrothendieckTopology Scheme.{u}) :
    (discreteSchPseudofunctor F).IsPrestack J ↔ Presieve.IsSeparated J F :=
  isPrestack_presheafSchPseudofunctor_iff F J

/-- For any Grothendieck topology `J` on `Scheme.{u}`, `discreteSchPseudofunctor F` satisfies
`IsStack J` if and only if `F` is a `J`-sheaf. -/
@[grind =]
theorem isStack_discreteSchPseudofunctor_iff (F : SchemePresheaf.{u})
    (J : GrothendieckTopology Scheme.{u}) :
    (discreteSchPseudofunctor F).IsStack J ↔ Presheaf.IsSheaf J F :=
  isStack_presheafSchPseudofunctor_iff_isSheaf F J

/-- **Sheaf--stack dictionary**: for any Grothendieck topology `J` on `Scheme.{u}`,
`discreteSchPseudofunctor F` is a stack in groupoids for `J` if and only if `F` is a `J`-sheaf. -/
@[grind =]
theorem isStackInGroupoids_discreteSchPseudofunctor_iff (F : SchemePresheaf.{u})
    (J : GrothendieckTopology Scheme.{u}) :
    IsStackInGroupoids (discreteSchPseudofunctor F) J ↔ Presheaf.IsSheaf J F := by
  rw [isStackInGroupoids_iff, isStack_discreteSchPseudofunctor_iff]
  exact and_iff_left inferInstance

/-- Two sections of `totalHomPresheaf (discreteSchPseudofunctor F) x y` over `T` are equal if
their base morphisms `T ⟶ S` agree. -/
theorem totalHomPresheaf_discrete_ext {F : SchemePresheaf.{u}} {S T : Scheme.{u}}
    {x y : (discreteSchPseudofunctor F).obj (.mk (op S))}
    {p q : (totalHomPresheaf (discreteSchPseudofunctor F) x y).obj (op T)} (h : p.1 = q.1) :
    p = q := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩; dsimp at h; subst h
  exact congrArg (Sigma.mk p₁) (@Subsingleton.elim _ (discrete_hom_subsingleton F _ _) _ _)

/-- Whenever `F : SchemePresheaf.{u}` has scheme-representable diagonal
(`Spaces.RepresentableDiagonal F`), its discrete pseudofunctor `discreteSchPseudofunctor F` has
scheme-representable diagonal (`HasSchemeRepresentableDiagonal`). -/
theorem hasSchemeRepresentableDiagonal_discreteSchPseudofunctor {F : SchemePresheaf.{u}}
    (hrep : Spaces.RepresentableDiagonal F) :
    HasSchemeRepresentableDiagonal (discreteSchPseudofunctor F) where
  isRepresentable_totalHomPresheaf {S} x y := by
    have hdiag : yoneda.relativelyRepresentable (diag F) :=
      Spaces.representableDiagonal_iff_diag.mp hrep
    let gx : yoneda.obj S ⟶ F := yonedaEquiv.symm x.down.as
    let gy : yoneda.obj S ⟶ F := yonedaEquiv.symm y.down.as
    let gxy : yoneda.obj S ⟶ F ⨯ F := prod.lift gx gy
    have hpb : IsPullback (hdiag.fst gxy) (yoneda.map (hdiag.snd gxy)) (diag F) gxy :=
      hdiag.isPullback gxy
    have hw₁ : hdiag.fst gxy = yoneda.map (hdiag.snd gxy) ≫ gx := by
      have h := congrArg (· ≫ prod.fst) hpb.w
      rwa [Category.assoc, prod.lift_fst, Category.comp_id, Category.assoc, prod.lift_fst] at h
    have hw₂ : hdiag.fst gxy = yoneda.map (hdiag.snd gxy) ≫ gy := by
      have h := congrArg (· ≫ prod.snd) hpb.w
      rwa [Category.assoc, prod.lift_snd, Category.comp_id, Category.assoc, prod.lift_snd] at h
    have hto {T : Scheme.{u}} (u : T ⟶ hdiag.pullback gxy) :
        F.map (u ≫ hdiag.snd gxy).op x.down.as = F.map (u ≫ hdiag.snd gxy).op y.down.as := by
      have heq : yoneda.map (u ≫ hdiag.snd gxy) ≫ gx = yoneda.map (u ≫ hdiag.snd gxy) ≫ gy := by
        rw [Functor.map_comp, Category.assoc, ← hw₁, hw₂, ← Category.assoc, ← Functor.map_comp]
      have h1 := congrArg yonedaEquiv heq
      rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality] at h1
      simpa only [gx, gy, Equiv.apply_symm_apply] using h1
    have hinv {T : Scheme.{u}}
        (p : (totalHomPresheaf (discreteSchPseudofunctor F) x y).obj (op T)) :
        yonedaEquiv.symm (F.map p.1.op x.down.as) ≫ diag F = yoneda.map p.1 ≫ gxy := by
      have hxy_eq : F.map p.1.op x.down.as = F.map p.1.op y.down.as := discrete_eq_of_hom p.2
      apply prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.assoc, prod.lift_fst]
        exact yonedaEquiv_symm_map p.1.op x.down.as
      · rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.assoc, prod.lift_snd, hxy_eq]
        exact yonedaEquiv_symm_map p.1.op y.down.as
    let equivT (T : Scheme.{u}) :
        (T ⟶ hdiag.pullback gxy) ≃
          (totalHomPresheaf (discreteSchPseudofunctor F) x y).obj (op T) :=
      { toFun := fun u ↦ ⟨u ≫ hdiag.snd gxy, discrete_hom_of_eq (hto u)⟩
        invFun := fun p ↦ hdiag.lift (yonedaEquiv.symm (F.map p.1.op x.down.as)) p.1 (hinv p)
        left_inv := fun u ↦ by
          refine hdiag.hom_ext ?_ (hdiag.lift_snd _ _ _)
          rw [hdiag.lift_fst, hw₁, ← Functor.map_comp_assoc]
          exact yonedaEquiv_symm_map (u ≫ hdiag.snd gxy).op x.down.as
        right_inv := fun p ↦ totalHomPresheaf_discrete_ext (hdiag.lift_snd _ _ _) }
    have hrb : (totalHomPresheaf (discreteSchPseudofunctor F) x y).RepresentableBy
        (hdiag.pullback gxy) :=
      { homEquiv := fun {T} ↦ equivT T
        homEquiv_comp := fun {_ _} f u ↦
          totalHomPresheaf_discrete_ext (Category.assoc f u (hdiag.snd gxy)).symm }
    exact hrb.isRepresentable

/-- For every algebraic space `F`, its discrete pseudofunctor `discreteSchPseudofunctor F`
satisfies Artin's stack axiom `[0]` (`IsStackInGroupoids _ Scheme.fppfTopology`). -/
theorem satisfiesArtinStackAxiom_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) :
    SatisfiesArtinStackAxiom (discreteSchPseudofunctor F) :=
  (isStackInGroupoids_discreteSchPseudofunctor_iff F Scheme.fppfTopology).2 hF.isSheaf

/-- For every algebraic space `F`, its discrete pseudofunctor `discreteSchPseudofunctor F` has
scheme-representable diagonal. -/
theorem hasSchemeRepresentableDiagonal_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) :
    HasSchemeRepresentableDiagonal (discreteSchPseudofunctor F) :=
  hasSchemeRepresentableDiagonal_discreteSchPseudofunctor hF.representableDiagonal

end DiscretePseudofunctor

/-! ### 5. Maximal Groupoid Core and Non-Discrete Quasi-Coherent Witness -/

section CoreQcohWitness

universe u

/-- Canonical multiplicative equivalence `Aut (Core.mk X) ≃* Aut X` identifying automorphisms of
an object in `Core C` with automorphisms of `X` in `C`. -/
@[expose] def coreAutMulEquiv {C : Type*} [Category* C] (X : C) :
    Aut (Core.mk X) ≃* Aut X where
  toFun e := .of
    { hom := e.asIso.hom.iso.hom
      inv := e.asIso.inv.iso.hom
      hom_inv_id := congrArg (fun f : Core.mk X ⟶ Core.mk X ↦ f.iso.hom) e.asIso.hom_inv_id
      inv_hom_id := congrArg (fun f : Core.mk X ⟶ Core.mk X ↦ f.iso.hom) e.asIso.inv_hom_id }
  invFun e := .of (Core.isoMk e.asIso)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The forward morphism of `coreAutMulEquiv X e` is the underlying morphism of `e` in `C`. -/
@[simp, grind =]
theorem coreAutMulEquiv_apply_asIso_hom {C : Type*} [Category* C] (X : C) (e : Aut (Core.mk X)) :
    (coreAutMulEquiv X e).asIso.hom = e.asIso.hom.iso.hom := rfl

/-- The inverse `(coreAutMulEquiv X).symm` sends `e : Aut X` to the core automorphism with
underlying isomorphism `e.asIso`. -/
@[simp, grind =]
theorem coreAutMulEquiv_symm_apply_asIso_hom_iso {C : Type*} [Category* C] (X : C) (e : Aut X) :
    ((coreAutMulEquiv X).symm e).asIso.hom.iso = e.asIso := rfl

/-- Multiplicative equivalence `Aut X ≃* Aut (F.obj X)` induced by a fully faithful functor `F`. -/
@[expose] noncomputable def fullyFaithfulAutMulEquiv {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} (hF : F.FullyFaithful) (X : C) :
    Aut X ≃* Aut (F.obj X) where
  toFun e := .of (F.mapIso e.asIso)
  invFun e := .of (hF.preimageIso e.asIso)
  left_inv e := by ext; exact hF.preimage_map e.asIso.hom
  right_inv e := by ext; exact hF.map_preimage e.asIso.hom
  map_mul' _ _ := by ext; exact F.map_comp _ _

/-- Forward evaluation of `fullyFaithfulAutMulEquiv hF X` via `F.mapIso`. -/
@[simp, grind =]
theorem fullyFaithfulAutMulEquiv_apply {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} (hF : F.FullyFaithful) (X : C) (e : Aut X) :
    fullyFaithfulAutMulEquiv hF X e = .of (F.mapIso e.asIso) := rfl

/-- Inverse evaluation of `fullyFaithfulAutMulEquiv hF X` via `hF.preimageIso`. -/
@[simp, grind =]
theorem fullyFaithfulAutMulEquiv_symm_apply {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} (hF : F.FullyFaithful) (X : C) (e : Aut (F.obj X)) :
    (fullyFaithfulAutMulEquiv hF X).symm e = .of (hF.preimageIso e.asIso) := rfl

/-- Multiplicative equivalence `End (ModuleCat.of R R) ≃* R` evaluating an endomorphism at `1`. -/
@[expose] noncomputable def moduleCatSelfEndMulEquiv (R : Type u) [CommRing R] :
    End (ModuleCat.of R R) ≃* R where
  toFun e := e.asHom.hom 1
  invFun r := .of (ModuleCat.ofHom (LinearMap.mulLeft R r))
  left_inv e := by
    refine End.ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    change e.asHom.hom 1 * x = e.asHom.hom x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  right_inv r := mul_one r
  map_mul' e₁ e₂ := by
    change e₁.asHom.hom (e₂.asHom.hom 1) = e₁.asHom.hom 1 * e₂.asHom.hom 1
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- `moduleCatSelfEndMulEquiv R` evaluates an `R`-linear endomorphism of `R` at `1`. -/
@[simp, grind =]
theorem moduleCatSelfEndMulEquiv_apply (R : Type u) [CommRing R] (e : End (ModuleCat.of R R)) :
    moduleCatSelfEndMulEquiv R e = e.asHom.hom 1 := rfl

/-- The inverse `(moduleCatSelfEndMulEquiv R).symm` sends `r : R` to left multiplication by `r`. -/
@[simp, grind =]
theorem moduleCatSelfEndMulEquiv_symm_apply (R : Type u) [CommRing R] (r : R) :
    (moduleCatSelfEndMulEquiv R).symm r = .of (ModuleCat.ofHom (LinearMap.mulLeft R r)) := rfl

/-- The structure sheaf `𝒪_S` viewed as an object of `QuasicoherentSheaf S`. -/
@[expose] noncomputable def unitQuasicoherentSheaf (S : Scheme.{u}) : QuasicoherentSheaf S :=
  ⟨SheafOfModules.unit S.ringCatSheaf, inferInstance⟩

/-- The underlying `SheafOfModules` of `unitQuasicoherentSheaf S` is `SheafOfModules.unit`. -/
@[simp, grind =]
theorem unitQuasicoherentSheaf_obj (S : Scheme.{u}) :
    (unitQuasicoherentSheaf S).obj = SheafOfModules.unit S.ringCatSheaf := rfl

/-- Canonical isomorphism `R̃ ≅ 𝒪_{Spec R}` in `QuasicoherentSheaf (Spec R)`. -/
@[expose] noncomputable def tildeSelfUnitQuasicoherentIso (R : Type u) [CommRing R] :
    (tildeEquiv (R := CommRingCat.of R)).functor.obj
        (ModuleCat.of (CommRingCat.of R) (CommRingCat.of R)) ≅
      unitQuasicoherentSheaf (Spec (.of R)) :=
  ObjectProperty.isoMk _ (_root_.AlgebraicGeometry.tildeSelf (R := CommRingCat.of R))

/-- Over any affine scheme `Spec R`, the vertex automorphism group of `𝒪_{Spec R}` in the groupoid
core `corePseudofunctor Descent.qcohPseudofunctor` is canonically multiplicatively isomorphic to
the unit group `Rˣ`. -/
@[expose] noncomputable def autCoreUnitQuasicoherentSheafMulEquivUnits (R : Type u) [CommRing R] :
    Aut (Core.mk (unitQuasicoherentSheaf (Spec (.of R))) :
      (corePseudofunctor Descent.qcohPseudofunctor).obj (.mk (op (Spec (.of R))))) ≃* Rˣ :=
  (coreAutMulEquiv (C := QuasicoherentSheaf (Spec (CommRingCat.of R)))
    (unitQuasicoherentSheaf (Spec (CommRingCat.of R)))).trans
    ((Aut.autMulEquivOfIso (tildeSelfUnitQuasicoherentIso R).symm).trans
      ((fullyFaithfulAutMulEquiv (tildeEquiv (R := CommRingCat.of R)).fullyFaithfulFunctor
        (ModuleCat.of (CommRingCat.of R) (CommRingCat.of R))).symm.trans
        ((Aut.unitsEndEquivAut (ModuleCat.of (CommRingCat.of R) (CommRingCat.of R))).symm.trans
          (Units.mapEquiv (moduleCatSelfEndMulEquiv R)))))

/-- Explicit definition of `autCoreUnitQuasicoherentSheafMulEquivUnits`. -/
theorem autCoreUnitQuasicoherentSheafMulEquivUnits_def (R : Type u) [CommRing R] :
    autCoreUnitQuasicoherentSheafMulEquivUnits R =
      (coreAutMulEquiv (C := QuasicoherentSheaf (Spec (CommRingCat.of R)))
        (unitQuasicoherentSheaf (Spec (CommRingCat.of R)))).trans
        ((Aut.autMulEquivOfIso (tildeSelfUnitQuasicoherentIso R).symm).trans
          ((fullyFaithfulAutMulEquiv (tildeEquiv (R := CommRingCat.of R)).fullyFaithfulFunctor
            (ModuleCat.of (CommRingCat.of R) (CommRingCat.of R))).symm.trans
            ((Aut.unitsEndEquivAut (ModuleCat.of (CommRingCat.of R) (CommRingCat.of R))).symm.trans
              (Units.mapEquiv (moduleCatSelfEndMulEquiv R))))) := rfl

/-- **Non-discrete groupoid-valued witness**: over `Spec (ULift.{u} ℚ)`, the automorphism group of
`𝒪_{Spec ℚ}` in `corePseudofunctor Descent.qcohPseudofunctor` is `Nontrivial` (witnessed by the
distinct units `1 ≠ -1` in `ℚˣ`). -/
scoped instance instNontrivialAutCoreUnitQuasicoherentSheafRat :
    Nontrivial (Aut (Core.mk (unitQuasicoherentSheaf (Spec (.of (ULift.{u} ℚ)))) :
      (corePseudofunctor Descent.qcohPseudofunctor).obj
        (.mk (op (Spec (.of (ULift.{u} ℚ))))))) := by
  let e := autCoreUnitQuasicoherentSheafMulEquivUnits (ULift.{u} ℚ)
  have hne : (1 : (ULift.{u} ℚ)ˣ) ≠ -1 := fun h ↦ by
    have hq : (1 : ℚ) = -1 := congrArg (fun u : (ULift.{u} ℚ)ˣ ↦ u.val.down) h
    norm_num at hq
  exact ⟨⟨e.symm 1, e.symm (-1), fun h ↦ hne (e.symm.injective h)⟩⟩

/-- The fiber groupoid of `corePseudofunctor Descent.qcohPseudofunctor` over `Spec (ULift.{u} ℚ)`
is genuinely non-discrete (`¬ IsDiscrete`), since `𝒪_{Spec ℚ}` admits distinct automorphisms. -/
theorem not_isDiscrete_coreQcohPseudofunctor_rat :
    ¬ IsDiscrete ((corePseudofunctor Descent.qcohPseudofunctor).obj
      (.mk (op (Spec (.of (ULift.{u} ℚ)))))) := by
  intro hdisc
  obtain ⟨e₁, e₂, hne⟩ := (instNontrivialAutCoreUnitQuasicoherentSheafRat.{u}).exists_pair_ne
  have hsub : Subsingleton
      ((Core.mk (unitQuasicoherentSheaf (Spec (.of (ULift.{u} ℚ)))) :
          (corePseudofunctor Descent.qcohPseudofunctor).obj
            (.mk (op (Spec (.of (ULift.{u} ℚ)))))) ⟶
        Core.mk (unitQuasicoherentSheaf (Spec (.of (ULift.{u} ℚ))))) :=
    @IsDiscrete.subsingleton _ _ hdisc _ _
  exact hne (Aut.ext (Iso.ext (hsub.elim e₁.asIso.hom e₂.asIso.hom)))

/-- Negative `[Nontrivial]` witness for `IsInGroupoids`: the quasi-coherent module
pseudofunctor `Descent.qcohPseudofunctor.{u}` is **not** valued in groupoids (witnessed on
`Spec (ULift.{u} ℚ)` where `0 : 𝒪 ⟶ 𝒪` is not an isomorphism). -/
theorem not_isInGroupoids_qcohPseudofunctor :
    ¬ IsInGroupoids Descent.qcohPseudofunctor.{u} := fun h ↦ by
  have : Nonempty (Spec (.of (ULift.{u} ℚ))) := inferInstance
  exact Descent.qcohPseudofunctor_not_isGroupoid (Spec (.of (ULift.{u} ℚ)))
    (h.isGroupoid (.mk (op (Spec (.of (ULift.{u} ℚ))))))

end CoreQcohWitness

end PaperLib.AlgebraicGeometry.Stack
