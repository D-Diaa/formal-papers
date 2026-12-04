/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Sites.CoveringFlat.Examples
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Pullback

import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import TauCeti.CategoryTheory.Sites.Point.Representable

/-!
# Points of Sites, Covering-Flat Pullback, and Focal Local Sites

This module develops finite-limit preservation for cofiltered categories of elements, functorial
pullback of points along covering-flat functors and morphisms of sites, and the terminal-point and
right-adjoint characterizations of local sites directly on Mathlib's `Functor.Elements`,
`GrothendieckTopology.Point`, `GrothendieckTopology.IsLocalSite`, `Sheaf.Γ`, and covering-flat
site-morphism infrastructure, proved unconditionally under standard Lean axioms:

1. **Cofiltered categories of elements and finite-limit preservation**:
   For an arbitrary category `C` with finite limits (with no smallness assumption on `C`) and any
   functor `F : C ⥤ Type w`,
   `PaperLib.CategoryTheory.Functor.preservesFiniteLimits_of_isCofiltered_elements` constructs
   `PreservesFiniteLimits F` directly from cofilteredness of `F.Elements` by preserving terminal
   objects, binary products, and equalizers, yielding the biconditional
   `PaperLib.CategoryTheory.Functor.isCofiltered_elements_iff_nonempty_preservesFiniteLimits`
   alongside `[Nontrivial]` constant-functor witnesses
   (`PaperLib.CategoryTheory.not_preservesTerminal_const_bool` and
   `PaperLib.CategoryTheory.not_isCofiltered_elements_const_bool`).
2. **Pullback of points along covering-flat functors and morphisms of sites**:
   Generalizing `GrothendieckTopology.Point.comap` from `[RepresentablyFlat F]` to
   `[F.IsCoveringFlat K]`,
   `PaperLib.CategoryTheory.Functor.IsCoveringFlat.isCofiltered_comp_elements` shows that
   `(F ⋙ Φ.fiber).Elements` is cofiltered for every `Φ : K.Point.{w}`, assembling into
   `PaperLib.CategoryTheory.GrothendieckTopology.Point.comapOfIsCoveringFlat`,
   `PaperLib.CategoryTheory.GrothendieckTopology.Point.comapOfIsSiteMorphism`, and the
   category-of-points functor
   `PaperLib.CategoryTheory.GrothendieckTopology.Point.comapSiteMorphismFunctor` with identity and
   composition coherence, skyscraper and stalk compatibilities, subcanonical representable-stalk
   bridges (`TauCeti.CategoryTheory.Sites.Point.Representable`), and a `[Nontrivial]` pullback
   witness along `discreteBoolToWithTop` where `¬ RepresentablyFlat discreteBoolToWithTop`.
3. **Terminal focal points and right-adjoint characterization of local sites**:
   Every point of a site with terminal object assigns a singleton fiber to `⊤_ C`
   (`PaperLib.CategoryTheory.GrothendieckTopology.Point.uniqueFiberObjTerminal`), making
   `IsLocalSite.point.{w} J` terminal in `J.Point.{w}`
   (`PaperLib.CategoryTheory.GrothendieckTopology.IsLocalSite.isTerminalPoint`). Moreover, on any
   subcanonical site with terminal object and weak sheafification of `Type v`-presheaves, existence
   of a right adjoint to `Sheaf.Γ J (Type v)` forces `J.IsLocalSite`
   (`PaperLib.CategoryTheory.GrothendieckTopology.isLocalSite_of_globalSections_isLeftAdjoint`),
   yielding the three-way equivalence
   `PaperLib.CategoryTheory.GrothendieckTopology.isLocalSite_tfae` on small subcanonical sites
   and separating local from non-local subcanonical sites on
   `(WithTop BoolDiscrete, withTopDiscreteBoolTopology)`.

## Main definitions

All definitions below live in `PaperLib.CategoryTheory`:

* `GrothendieckTopology.Point.comapOfIsCoveringFlat`,
  `GrothendieckTopology.Point.comapOfIsSiteMorphism`: pullback of a site point along a
  covering-flat cover-preserving functor or morphism of sites.
* `GrothendieckTopology.Point.skyscraperSheafFunctorCompSheafPushforwardContinuousOfIsCoveringFlat`,
  `GrothendieckTopology.Point.sheafFiberComapOfIsCoveringFlatIso`,
  `GrothendieckTopology.Point.sheafFiberComapOfIsSiteMorphismIso`,
  `GrothendieckTopology.Point.yonedaCompSheafFiberComapOfIsCoveringFlatIso`,
  `GrothendieckTopology.Point.yonedaCompSheafFiberComapOfIsSiteMorphismIso`: skyscraper, stalk,
  and representable-stalk compatibility isomorphisms under covering-flat point pullback.
* `GrothendieckTopology.Point.comapSiteMorphismFunctor`: contravariant pullback functor
  `K.Point.{w} ⥤ J.Point.{w}` induced by a morphism of sites.
* `GrothendieckTopology.Point.uniqueFiberObjTerminal`: canonical singleton witness on
  `Φ.fiber.obj (⊤_ C)` without local smallness assumptions.
* `GrothendieckTopology.IsLocalSite.isTerminalPoint`: terminality of `IsLocalSite.point.{w} J` in
  `J.Point.{w}`.
* `withTopBoolPoint`, `instHasTerminalWithTopBoolDiscrete`,
  `instSubcanonicalWithTopDiscreteBoolTopology`: two distinct focal points and subcanonical
  terminal-object instances on `(WithTop BoolDiscrete, withTopDiscreteBoolTopology)`.

## Main results

All theorems and lemmas below live in `PaperLib.CategoryTheory`:

* `Functor.nonempty_unique_obj_of_isTerminal_of_isCofiltered_elements`,
  `Functor.preservesTerminal_of_isCofiltered_elements`,
  `Functor.preservesBinaryProducts_of_isCofiltered_elements`,
  `Functor.preservesEqualizers_of_isCofiltered_elements`,
  `Functor.preservesFiniteLimits_of_isCofiltered_elements`,
  `Functor.isCofiltered_elements_iff_nonempty_preservesFiniteLimits`,
  `not_preservesTerminal_const_bool`, `not_preservesFiniteLimits_const_bool`,
  `not_isCofiltered_elements_const_bool`, `exists_nontrivial_isCofiltered_elements_and_not`:
  finite-limit preservation from cofiltered categories of elements without smallness assumptions,
  and `[Nontrivial]` witnesses.
* `Functor.IsCoveringFlat.isCofiltered_comp_elements`,
  `GrothendieckTopology.Point.comapOfIsCoveringFlat_fiber`,
  `GrothendieckTopology.Point.comapOfIsSiteMorphism_def`,
  `GrothendieckTopology.Point.comapOfIsSiteMorphism_fiber`,
  `GrothendieckTopology.Point.comapSiteMorphismFunctor_def`,
  `GrothendieckTopology.Point.comapSiteMorphismFunctor_obj_fiber`,
  `GrothendieckTopology.Point.comapSiteMorphismFunctor_map_hom`,
  `GrothendieckTopology.Point.comapSiteMorphismFunctor_id`,
  `GrothendieckTopology.Point.comapSiteMorphismFunctor_comp`, `withTopBoolPoint_fiber`,
  `withTopBoolPoint_true_ne_false`, `comapSiteMorphismFunctor_discreteBoolToWithTop_ne`:
  functoriality and nontrivial separation for covering-flat pullback of points.
* `GrothendieckTopology.Point.nonempty_unique_fiber_obj_terminal`,
  `GrothendieckTopology.Point.subsingleton_fiber_obj_terminal`,
  `GrothendieckTopology.Point.nonempty_fiber_obj_terminal`,
  `GrothendieckTopology.isLocalSite_iff_jointly_surjective_coyoneda_terminal`,
  `GrothendieckTopology.isLocalSite_iff_exists_point_fiber_iso_shrinkCoyoneda`,
  `GrothendieckTopology.isLocalSite_of_globalSections_isLeftAdjoint`,
  `GrothendieckTopology.isLocalSite_tfae`,
  `GrothendieckTopology.isLocalSite_iff_globalSections_isLeftAdjoint`,
  `GrothendieckTopology.isLocalSite_iff_exists_fullyFaithful_rightAdjoint_globalSections`,
  `not_isLocalSite_withTopDiscreteBoolTopology`,
  `not_isLeftAdjoint_globalSections_withTopDiscreteBoolTopology`,
  `isEmpty_hom_withTopBoolPoint`, `isEmpty_isTerminal_point_withTopDiscreteBoolTopology`:
  fiber-functor and global-sections right-adjoint characterizations of local sites, and
  subcanonical non-local witnesses.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1*][sga-4-tome-1] (1972), Lecture Notes in Mathematics 269, Springer,
  Exposé IV, §§3.2, 4.9, 6–7, doi:10.1007/BFb0081551, Zbl 0234.00007.
* [P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*][Elephant] (2002),
  Oxford University Press, Vol. 1, Sections C2.3 and C3.6.
* [S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*][MM92] (1992), Springer Science & Business Media, Chapter VII.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tags 00XR, 00YK.

## Tags

sites, Grothendieck topology, points of a site, covering-flat, local site, global sections
-/

public section

universe w v v₁ v₂ v₃ v' u u₁ u₂ u₃ u'

open CategoryTheory CategoryTheory.Limits Opposite

namespace PaperLib.CategoryTheory

/-! ### 1. Cofiltered categories of elements and finite-limit preservation -/

section CofilteredElements

variable {C : Type u} [Category.{v} C]

private lemma eq_of_elements_comp_hom_eq {F : C ⥤ Type w} {z' z : F.Elements} {X : C}
    {x₁ x₂ : F.obj X} (v : z' ⟶ z) (g₁ : z ⟶ F.elementsMk X x₁) (g₂ : z ⟶ F.elementsMk X x₂)
    (h : v.hom ≫ g₁.hom = v.hom ≫ g₂.hom) : x₁ = x₂ := by
  calc
    x₁ = F.map (v.hom ≫ g₁.hom) z'.val := (v ≫ g₁).map_val.symm
    _ = F.map (v.hom ≫ g₂.hom) z'.val := by rw [h]
    _ = x₂ := (v ≫ g₂).map_val

/-- If `F : C ⥤ Type w` has a cofiltered category of elements, then `F` sends any terminal object
`T` of `C` to a singleton type (with no smallness assumption on `C`). -/
theorem Functor.nonempty_unique_obj_of_isTerminal_of_isCofiltered_elements (F : C ⥤ Type w)
    [IsCofiltered F.Elements] {T : C} (hT : IsTerminal T) : Nonempty (Unique (F.obj T)) := by
  obtain ⟨e₀⟩ := IsCofiltered.nonempty (C := F.Elements)
  refine ⟨{ default := F.map (hT.from e₀.obj) e₀.val, uniq := fun y ↦ ?_ }⟩
  obtain ⟨z, p₁, p₂, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (F.elementsMk T y)
      (F.elementsMk T (F.map (hT.from e₀.obj) e₀.val))
  have hp : p₁.hom = p₂.hom := hT.hom_ext _ _
  calc
    y = F.map p₁.hom z.val := p₁.map_val.symm
    _ = F.map p₂.hom z.val := by rw [hp]
    _ = F.map (hT.from e₀.obj) e₀.val := p₂.map_val

/-- Any functor `F : C ⥤ Type w` with cofiltered category of elements preserves terminal objects
(with no smallness assumption on `C`). -/
theorem Functor.preservesTerminal_of_isCofiltered_elements (F : C ⥤ Type w)
    [IsCofiltered F.Elements] [HasTerminal C] :
    PreservesLimit (CategoryTheory.Functor.empty.{0} C) F := by
  obtain ⟨hU⟩ :=
    Functor.nonempty_unique_obj_of_isTerminal_of_isCofiltered_elements F terminalIsTerminal
  exact preservesLimit_of_preserves_limit_cone terminalIsTerminal
    ((isLimitMapConeEmptyConeEquiv F (⊤_ C)).symm
      ((Types.isTerminalEquivUnique (F.obj (⊤_ C))).symm hU))

/-- Any functor `F : C ⥤ Type w` with cofiltered category of elements preserves binary products
(with no smallness assumption on `C`). -/
theorem Functor.preservesBinaryProducts_of_isCofiltered_elements (F : C ⥤ Type w)
    [IsCofiltered F.Elements] [HasBinaryProducts C] :
    PreservesLimitsOfShape (Discrete WalkingPair) F where
  preservesLimit {K} := by
    let X := K.obj ⟨WalkingPair.left⟩
    let Y := K.obj ⟨WalkingPair.right⟩
    suffices PreservesLimit (pair X Y) F from
      preservesLimit_of_iso_diagram F (diagramIsoPair K).symm
    apply preservesLimit_of_preserves_limit_cone (prodIsProd X Y)
    refine (isLimitMapConeBinaryFanEquiv F prod.fst prod.snd).symm ?_
    have hbij : Function.Bijective
        (fun p : F.obj (X ⨯ Y) ↦ (F.map prod.fst p, F.map prod.snd p)) := by
      refine ⟨fun p q hpq ↦ ?_, fun ⟨x₁, x₂⟩ ↦ ?_⟩
      · have h₁ : F.map prod.fst p = F.map prod.fst q := congrArg _root_.Prod.fst hpq
        have h₂ : F.map prod.snd p = F.map prod.snd q := congrArg _root_.Prod.snd hpq
        obtain ⟨z, g₁, g₂, -⟩ :=
          IsCofilteredOrEmpty.cone_objs (F.elementsMk (X ⨯ Y) p) (F.elementsMk (X ⨯ Y) q)
        let α₁ : z ⟶ F.elementsMk X (F.map prod.fst p) :=
          ⟨g₁.hom ≫ prod.fst, by simp [g₁.map_val]⟩
        let β₁ : z ⟶ F.elementsMk X (F.map prod.fst p) :=
          ⟨g₂.hom ≫ prod.fst, by simp [g₂.map_val, h₁]⟩
        obtain ⟨z', v₁, hv₁⟩ := IsCofilteredOrEmpty.cone_maps α₁ β₁
        have hv₁' : v₁.hom ≫ g₁.hom ≫ prod.fst = v₁.hom ≫ g₂.hom ≫ prod.fst :=
          congrArg CategoryTheory.Functor.Elements.Hom.hom hv₁
        let α₂ : z' ⟶ F.elementsMk Y (F.map prod.snd p) :=
          ⟨v₁.hom ≫ g₁.hom ≫ prod.snd, by simp [v₁.map_val, g₁.map_val]⟩
        let β₂ : z' ⟶ F.elementsMk Y (F.map prod.snd p) :=
          ⟨v₁.hom ≫ g₂.hom ≫ prod.snd, by simp [v₁.map_val, g₂.map_val, h₂]⟩
        obtain ⟨z'', v₂, hv₂⟩ := IsCofilteredOrEmpty.cone_maps α₂ β₂
        have hv₂' : v₂.hom ≫ v₁.hom ≫ g₁.hom ≫ prod.snd = v₂.hom ≫ v₁.hom ≫ g₂.hom ≫ prod.snd :=
          congrArg CategoryTheory.Functor.Elements.Hom.hom hv₂
        have heq : (v₂ ≫ v₁).hom ≫ g₁.hom = (v₂ ≫ v₁).hom ≫ g₂.hom := by
          apply prod.hom_ext
          · simpa only [CategoryTheory.Functor.Elements.comp_hom, Category.assoc] using
              v₂.hom ≫= hv₁'
          · simpa only [CategoryTheory.Functor.Elements.comp_hom, Category.assoc] using hv₂'
        exact eq_of_elements_comp_hom_eq (v₂ ≫ v₁) g₁ g₂ heq
      · obtain ⟨z, f₁, f₂, -⟩ :=
          IsCofilteredOrEmpty.cone_objs (F.elementsMk X x₁) (F.elementsMk Y x₂)
        refine ⟨F.map (prod.lift f₁.hom f₂.hom) z.val, _root_.Prod.ext ?_ ?_⟩
        · simpa [← CategoryTheory.comp_apply, ← F.map_comp] using f₁.map_val
        · simpa [← CategoryTheory.comp_apply, ← F.map_comp] using f₂.map_val
    let e := Equiv.ofBijective _ hbij
    refine IsLimit.ofIsoLimit (Types.binaryProductLimit (F.obj X) (F.obj Y))
      (BinaryFan.ext e.toIso.symm ?_ ?_)
    · ext p
      exact (congrArg _root_.Prod.fst (e.apply_symm_apply p)).symm
    · ext p
      exact (congrArg _root_.Prod.snd (e.apply_symm_apply p)).symm

/-- Any functor `F : C ⥤ Type w` with cofiltered category of elements preserves equalizers
(with no smallness assumption on `C`). -/
theorem Functor.preservesEqualizers_of_isCofiltered_elements (F : C ⥤ Type w)
    [IsCofiltered F.Elements] [HasEqualizers C] :
    PreservesLimitsOfShape WalkingParallelPair F where
  preservesLimit {K} := by
    let u₁ := K.map WalkingParallelPairHom.left
    let u₂ := K.map WalkingParallelPairHom.right
    suffices PreservesLimit (parallelPair u₁ u₂) F from
      preservesLimit_of_iso_diagram F (diagramIsoParallelPair K).symm
    apply preservesLimit_of_preserves_limit_cone (equalizerIsEqualizer u₁ u₂)
    refine (isLimitMapConeForkEquiv F (equalizer.condition u₁ u₂)).symm ?_
    refine Types.typeEqualizerOfUnique _ _ fun x hx ↦ ?_
    let α₁ : F.elementsMk _ x ⟶ F.elementsMk _ (F.map u₁ x) := ⟨u₁, rfl⟩
    let α₂ : F.elementsMk _ x ⟶ F.elementsMk _ (F.map u₁ x) := ⟨u₂, hx.symm⟩
    obtain ⟨z, v, hv⟩ := IsCofilteredOrEmpty.cone_maps α₁ α₂
    have hv' : v.hom ≫ u₁ = v.hom ≫ u₂ :=
      congrArg CategoryTheory.Functor.Elements.Hom.hom hv
    refine ⟨F.map (equalizer.lift v.hom hv') z.val, ?_, fun w hw ↦ ?_⟩
    · simpa [← CategoryTheory.comp_apply, ← F.map_comp] using v.map_val
    · obtain ⟨z₀, g₁, g₂, -⟩ :=
        IsCofilteredOrEmpty.cone_objs
          (F.elementsMk _ w) (F.elementsMk _ (F.map (equalizer.lift v.hom hv') z.val))
      have hw₂ : F.map (equalizer.ι u₁ u₂) (F.map (equalizer.lift v.hom hv') z.val) = x := by
        simpa [← CategoryTheory.comp_apply, ← F.map_comp] using v.map_val
      let β₁ : z₀ ⟶ F.elementsMk _ x :=
        ⟨g₁.hom ≫ equalizer.ι u₁ u₂, by simp [g₁.map_val, hw]⟩
      let β₂ : z₀ ⟶ F.elementsMk _ x :=
        ⟨g₂.hom ≫ equalizer.ι u₁ u₂, by simp [g₂.map_val, hw₂]⟩
      obtain ⟨z₁, q, hq⟩ := IsCofilteredOrEmpty.cone_maps β₁ β₂
      have hq' : q.hom ≫ g₁.hom = q.hom ≫ g₂.hom := by
        rw [← cancel_mono (equalizer.ι u₁ u₂)]
        have hq₀ : (q ≫ β₁).hom = (q ≫ β₂).hom :=
          congrArg CategoryTheory.Functor.Elements.Hom.hom hq
        simpa only [CategoryTheory.Functor.Elements.comp_hom, Category.assoc] using hq₀
      exact eq_of_elements_comp_hom_eq q g₁ g₂ hq'

/-- **Finite-Limit Preservation from Cofiltered Elements**:
For any category `C` with finite limits (without any smallness assumption on `C`) and any functor
`F : C ⥤ Type w`, if `F.Elements` is cofiltered then `F` preserves finite limits. -/
theorem Functor.preservesFiniteLimits_of_isCofiltered_elements (F : C ⥤ Type w)
    [HasFiniteLimits C] [IsCofiltered F.Elements] : PreservesFiniteLimits F := by
  have := preservesTerminal_of_isCofiltered_elements F
  have := preservesLimitsOfShape_pempty_of_preservesTerminal F
  have := preservesBinaryProducts_of_isCofiltered_elements F
  have := PreservesFiniteProducts.of_preserves_binary_and_terminal F
  have := preservesEqualizers_of_isCofiltered_elements F
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts F

/-- **Equivalence Between Cofiltered Elements and Finite-Limit Preservation**:
For any category `C` with finite limits (without smallness assumptions on `C`) and any functor
`F : C ⥤ Type w`, the category of elements `F.Elements` is cofiltered if and only if `F` preserves
finite limits. -/
theorem Functor.isCofiltered_elements_iff_nonempty_preservesFiniteLimits (F : C ⥤ Type w)
    [HasFiniteLimits C] : IsCofiltered F.Elements ↔ Nonempty (PreservesFiniteLimits F) :=
  ⟨fun _ ↦ ⟨preservesFiniteLimits_of_isCofiltered_elements F⟩,
    fun ⟨_⟩ ↦ F.isCofiltered_elements⟩

/-- On any category `C` with a terminal object, the constant two-element functor
`(Functor.const C).obj Bool` does not preserve the terminal object. -/
theorem not_preservesTerminal_const_bool (C : Type u) [Category.{v} C] [HasTerminal C] :
    ¬ PreservesLimit (CategoryTheory.Functor.empty.{0} C)
      ((CategoryTheory.Functor.const C).obj Bool) := by
  intro _
  let hU : Unique (((CategoryTheory.Functor.const C).obj Bool).obj (⊤_ C)) :=
    Types.isTerminalEquivUnique _
      (isLimitOfHasTerminalOfPreservesLimit ((CategoryTheory.Functor.const C).obj Bool))
  exact Bool.noConfusion ((hU.uniq true).trans (hU.uniq false).symm)

/-- On any category `C` with finite limits, the constant two-element functor
`(Functor.const C).obj Bool` does not preserve finite limits. -/
theorem not_preservesFiniteLimits_const_bool (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    ¬ Nonempty (PreservesFiniteLimits ((CategoryTheory.Functor.const C).obj Bool)) := by
  rintro ⟨_⟩
  exact not_preservesTerminal_const_bool C inferInstance

/-- On any category `C` with a terminal object, the category of elements of the constant
two-element functor `(Functor.const C).obj Bool` is not cofiltered. -/
theorem not_isCofiltered_elements_const_bool (C : Type u) [Category.{v} C] [HasTerminal C] :
    ¬ IsCofiltered ((CategoryTheory.Functor.const C).obj Bool).Elements := by
  intro _
  obtain ⟨z, p₁, p₂, -⟩ :=
    IsCofilteredOrEmpty.cone_objs
      (((CategoryTheory.Functor.const C).obj Bool).elementsMk (⊤_ C) true)
      (((CategoryTheory.Functor.const C).obj Bool).elementsMk (⊤_ C) false)
  have h₁ : z.val = true := p₁.map_val
  have h₂ : z.val = false := p₂.map_val
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- Combined `[Nontrivial]` positive and negative witness for cofilteredness of categories of
elements and finite-limit preservation on `Type`. -/
theorem exists_nontrivial_isCofiltered_elements_and_not :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Nontrivial C) (_ : HasFiniteLimits C)
      (F₁ F₂ : C ⥤ Type),
      IsCofiltered F₁.Elements ∧ Nonempty (PreservesFiniteLimits F₁) ∧
      ¬ IsCofiltered F₂.Elements ∧ ¬ Nonempty (PreservesFiniteLimits F₂) :=
  ⟨Type, inferInstance, ⟨PEmpty, PUnit, fun h ↦ PEmpty.elim (cast h.symm PUnit.unit)⟩,
    inferInstance, 𝟭 Type, (CategoryTheory.Functor.const Type).obj Bool,
    (𝟭 Type).isCofiltered_elements, ⟨inferInstance⟩,
    not_isCofiltered_elements_const_bool Type, not_preservesFiniteLimits_const_bool Type⟩

end CofilteredElements

/-! ### 2. Pullback of points along covering-flat functors and morphisms of sites -/

section PullbackPoints

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

private lemma comp_elements_map_eq {F : C ⥤ D}
    {K : CategoryTheory.GrothendieckTopology D} {Φ : K.Point.{w}}
    {X Y : D} {W U : C} {f : Y ⟶ X} {h : Y ⟶ F.obj W} {u : W ⟶ U} {g : X ⟶ F.obj U}
    {y : Φ.fiber.obj Y} {z : Φ.fiber.obj X} {a : Φ.fiber.obj (F.obj U)}
    (hcomm : h ≫ F.map u = f ≫ g) (hy : Φ.fiber.map f y = z) (hg : Φ.fiber.map g z = a) :
    (F ⋙ Φ.fiber).map u (Φ.fiber.map h y) = a := by
  calc
    (F ⋙ Φ.fiber).map u (Φ.fiber.map h y)
      = Φ.fiber.map (h ≫ F.map u) y := by simp
    _ = Φ.fiber.map (f ≫ g) y := by rw [hcomm]
    _ = Φ.fiber.map g (Φ.fiber.map f y) := by simp
    _ = Φ.fiber.map g z := by rw [hy]
    _ = a := hg

/-- **Cofilteredness of Pulled-Back Elements Along a Covering-Flat Functor**:
If `F : C ⥤ D` is covering-flat for a Grothendieck topology `K` on `D` and `Φ : K.Point.{w}` is a
point of `(D, K)`, then the category of elements `(F ⋙ Φ.fiber).Elements` is cofiltered. -/
theorem Functor.IsCoveringFlat.isCofiltered_comp_elements (F : C ⥤ D)
    {K : CategoryTheory.GrothendieckTopology D} [F.IsCoveringFlat K] (Φ : K.Point.{w}) :
    IsCofiltered (F ⋙ Φ.fiber).Elements where
  nonempty := by
    obtain ⟨e₀⟩ := IsCofiltered.nonempty (C := Φ.fiber.Elements)
    obtain ⟨_, _, ⟨s⟩, y, -⟩ :=
      Φ.jointly_surjective (F.nonemptyStructuredSieve e₀.obj)
        (CategoryTheory.Functor.IsCoveringFlat.nonempty_mem e₀.obj) e₀.val
    exact ⟨(F ⋙ Φ.fiber).elementsMk s.right (Φ.fiber.map s.hom y)⟩
  cone_objs a₁ a₂ := by
    obtain ⟨z, g₁, g₂, -⟩ :=
      IsCofilteredOrEmpty.cone_objs
        (Φ.fiber.elementsMk (F.obj a₁.obj) a₁.val)
        (Φ.fiber.elementsMk (F.obj a₂.obj) a₂.val)
    obtain ⟨_, f, ⟨W, u₁, u₂, h, hu₁, hu₂⟩, y, hy⟩ :=
      Φ.jointly_surjective (F.coneObjsStructuredSieve g₁.hom g₂.hom)
        (CategoryTheory.Functor.IsCoveringFlat.cone_objs_mem g₁.hom g₂.hom) z.val
    exact ⟨(F ⋙ Φ.fiber).elementsMk W (Φ.fiber.map h y),
      ⟨u₁, comp_elements_map_eq hu₁ hy g₁.map_val⟩,
      ⟨u₂, comp_elements_map_eq hu₂ hy g₂.map_val⟩, trivial⟩
  cone_maps a₁ a₂ u₁ u₂ := by
    let α₁ : Φ.fiber.elementsMk (F.obj a₁.obj) a₁.val ⟶
        Φ.fiber.elementsMk (F.obj a₂.obj) a₂.val := ⟨F.map u₁.hom, u₁.map_val⟩
    let α₂ : Φ.fiber.elementsMk (F.obj a₁.obj) a₁.val ⟶
        Φ.fiber.elementsMk (F.obj a₂.obj) a₂.val := ⟨F.map u₂.hom, u₂.map_val⟩
    obtain ⟨z, g, hg⟩ := IsCofilteredOrEmpty.cone_maps α₁ α₂
    have hg' : g.hom ≫ F.map u₁.hom = g.hom ≫ F.map u₂.hom :=
      congrArg CategoryTheory.Functor.Elements.Hom.hom hg
    obtain ⟨_, f, ⟨W, v, h, hv, hh⟩, y, hy⟩ :=
      Φ.jointly_surjective (F.coneMapsStructuredSieve g.hom u₁.hom u₂.hom)
        (CategoryTheory.Functor.IsCoveringFlat.cone_maps_mem g.hom hg') z.val
    exact ⟨(F ⋙ Φ.fiber).elementsMk W (Φ.fiber.map h y),
      ⟨v, comp_elements_map_eq hh hy g.map_val⟩, by ext; exact hv⟩

/-- If `F : C ⥤ D` is covering-flat for `K` and cover-preserving from `(C, J)` to `(D, K)`, then
any point `Φ` of `(D, K)` with initially small `(F ⋙ Φ.fiber).Elements` pulls back to a point of
`(C, J)` with fiber functor `F ⋙ Φ.fiber`. -/
@[expose]
def GrothendieckTopology.Point.comapOfIsCoveringFlat
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{w}) (F : C ⥤ D)
    [F.IsCoveringFlat K] {J : CategoryTheory.GrothendieckTopology C}
    (hF : CoverPreserving J K F) [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements] : J.Point.{w} where
  fiber := F ⋙ Φ.fiber
  isCofiltered := Functor.IsCoveringFlat.isCofiltered_comp_elements F Φ
  initiallySmall := inferInstance
  jointly_surjective {_} R hR x := by
    obtain ⟨_, _, ⟨W, g, h, hg, rfl⟩, y, rfl⟩ :=
      Φ.jointly_surjective (Sieve.functorPushforward F R) (hF.cover_preserve hR) x
    exact ⟨W, g, hg, Φ.fiber.map h y, by simp⟩

/-- The underlying fiber functor of `Φ.comapOfIsCoveringFlat F hF` is `F ⋙ Φ.fiber`. -/
@[simp, grind =]
lemma GrothendieckTopology.Point.comapOfIsCoveringFlat_fiber
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{w}) (F : C ⥤ D)
    [F.IsCoveringFlat K] {J : CategoryTheory.GrothendieckTopology C}
    (hF : CoverPreserving J K F) [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements] :
    (GrothendieckTopology.Point.comapOfIsCoveringFlat Φ F hF).fiber = F ⋙ Φ.fiber := rfl

/-- Specialization of `PaperLib.CategoryTheory.GrothendieckTopology.Point.comapOfIsCoveringFlat`
to morphisms of sites `[F.IsSiteMorphism J K]`. -/
@[expose]
def GrothendieckTopology.Point.comapOfIsSiteMorphism
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{w}) (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) [F.IsSiteMorphism J K]
    [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements] : J.Point.{w} :=
  GrothendieckTopology.Point.comapOfIsCoveringFlat Φ F
    (CategoryTheory.Functor.IsSiteMorphism.coverPreserving F J K)

/-- Definitional expansion of
`PaperLib.CategoryTheory.GrothendieckTopology.Point.comapOfIsSiteMorphism`. -/
lemma GrothendieckTopology.Point.comapOfIsSiteMorphism_def
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{w}) (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) [F.IsSiteMorphism J K]
    [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements] :
    GrothendieckTopology.Point.comapOfIsSiteMorphism Φ F J =
      GrothendieckTopology.Point.comapOfIsCoveringFlat Φ F
        (CategoryTheory.Functor.IsSiteMorphism.coverPreserving F J K) := rfl

/-- Underlying fiber functor of `comapOfIsSiteMorphism Φ F J` is `F ⋙ Φ.fiber`. -/
@[simp, grind =]
lemma GrothendieckTopology.Point.comapOfIsSiteMorphism_fiber
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{w}) (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) [F.IsSiteMorphism J K]
    [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements] :
    (GrothendieckTopology.Point.comapOfIsSiteMorphism Φ F J).fiber = F ⋙ Φ.fiber := rfl

/-- Compatibility of skyscraper sheaves with pushforward along a covering-flat cover-preserving
functor `F : C ⥤ D`: `(F^* Φ)_* ≅ F_s ∘ Φ_*` (note that `F.IsContinuous J K` is automatic from
`Functor.isContinuous_of_coverPreserving_of_isCoveringFlat`). -/
noncomputable def
    GrothendieckTopology.Point.skyscraperSheafFunctorCompSheafPushforwardContinuousOfIsCoveringFlat
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{w}) (F : C ⥤ D)
    [F.IsCoveringFlat K] {J : CategoryTheory.GrothendieckTopology C}
    (hF : CoverPreserving J K F) [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements]
    (A : Type u') [Category.{v'} A] [HasProducts.{w} A] [F.IsContinuous J K] :
    Φ.skyscraperSheafFunctor ⋙ F.sheafPushforwardContinuous A J K ≅
      (GrothendieckTopology.Point.comapOfIsCoveringFlat Φ F hF).skyscraperSheafFunctor :=
  Iso.refl _

open PaperLib.CategoryTheory.GrothendieckTopology.Point in
/-- Compatibility of sheaf stalk functors with sheaf pullback along a covering-flat
cover-preserving functor `F : C ⥤ D`: `(comapOfIsCoveringFlat Φ F hF).sheafFiber` identifies
naturally with `F.sheafPullback A J K ⋙ Φ.sheafFiber`. -/
noncomputable def GrothendieckTopology.Point.sheafFiberComapOfIsCoveringFlatIso
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{w}) (F : C ⥤ D)
    [F.IsCoveringFlat K] {J : CategoryTheory.GrothendieckTopology C}
    (hF : CoverPreserving J K F) [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements]
    (A : Type u') [Category.{v'} A] [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]
    [F.IsContinuous J K] [(F.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    (GrothendieckTopology.Point.comapOfIsCoveringFlat Φ F hF).sheafFiber ≅
      F.sheafPullback A J K ⋙ Φ.sheafFiber :=
  (conjugateIsoEquiv ((F.sheafAdjunctionContinuous A J K).comp Φ.skyscraperSheafAdjunction)
    (GrothendieckTopology.Point.comapOfIsCoveringFlat Φ F hF).skyscraperSheafAdjunction).symm
      (skyscraperSheafFunctorCompSheafPushforwardContinuousOfIsCoveringFlat Φ F hF A)

/-- Specialization of
`PaperLib.CategoryTheory.GrothendieckTopology.Point.sheafFiberComapOfIsCoveringFlatIso` to
morphisms of sites `[F.IsSiteMorphism J K]`. -/
noncomputable def GrothendieckTopology.Point.sheafFiberComapOfIsSiteMorphismIso
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{w}) (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) [F.IsSiteMorphism J K]
    [InitiallySmall.{w} (F ⋙ Φ.fiber).Elements]
    (A : Type u') [Category.{v'} A] [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]
    [(F.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    (GrothendieckTopology.Point.comapOfIsSiteMorphism Φ F J).sheafFiber ≅
      F.sheafPullback A J K ⋙ Φ.sheafFiber :=
  GrothendieckTopology.Point.sheafFiberComapOfIsCoveringFlatIso Φ F
    (CategoryTheory.Functor.IsSiteMorphism.coverPreserving F J K) A

/-- Bridge to `TauCeti.CategoryTheory.Sites.Point.Representable`: when `J` is subcanonical, the
stalk of the representable `J`-sheaf `J.yoneda.obj U` at `comapOfIsCoveringFlat Φ F hF`
identifies naturally with `Φ.fiber.obj (F.obj U)`. -/
noncomputable def GrothendieckTopology.Point.yonedaCompSheafFiberComapOfIsCoveringFlatIso
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{v₁}) (F : C ⥤ D)
    [F.IsCoveringFlat K] {J : CategoryTheory.GrothendieckTopology C} [J.Subcanonical]
    (hF : CoverPreserving J K F) [InitiallySmall.{v₁} (F ⋙ Φ.fiber).Elements] :
    J.yoneda ⋙ (GrothendieckTopology.Point.comapOfIsCoveringFlat Φ F hF).sheafFiber ≅
      F ⋙ Φ.fiber :=
  (GrothendieckTopology.Point.comapOfIsCoveringFlat Φ F hF).yonedaCompSheafFiberIso

/-- Specialization of
`PaperLib.CategoryTheory.GrothendieckTopology.Point.yonedaCompSheafFiberComapOfIsCoveringFlatIso`
to morphisms of sites `[F.IsSiteMorphism J K]` with `[J.Subcanonical]`. -/
noncomputable def GrothendieckTopology.Point.yonedaCompSheafFiberComapOfIsSiteMorphismIso
    {K : CategoryTheory.GrothendieckTopology D} (Φ : K.Point.{v₁}) (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) [J.Subcanonical] [F.IsSiteMorphism J K]
    [InitiallySmall.{v₁} (F ⋙ Φ.fiber).Elements] :
    J.yoneda ⋙ (GrothendieckTopology.Point.comapOfIsSiteMorphism Φ F J).sheafFiber ≅
      F ⋙ Φ.fiber :=
  (GrothendieckTopology.Point.comapOfIsSiteMorphism Φ F J).yonedaCompSheafFiberIso

private lemma point_ext {J : CategoryTheory.GrothendieckTopology C} {Φ₁ Φ₂ : J.Point.{w}}
    (h : Φ₁.fiber = Φ₂.fiber) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; cases h; rfl

/-- **Functorial Pullback on Categories of Points Along a Morphism of Sites**:
When `C` is `w`-locally small and `w`-small (in particular when `[SmallCategory C]` at `w = u₁`),
any morphism of sites `F : C ⥤ D` from `(D, K)` to `(C, J)` induces a functor
`K.Point.{w} ⥤ J.Point.{w}` sending `Φ` to `comapOfIsSiteMorphism Φ F J` and a morphism of points
`f : Φ₁ ⟶ Φ₂` (`f.hom : Φ₂.fiber ⟶ Φ₁.fiber`) to `⟨Functor.whiskerLeft F f.hom⟩`. -/
@[expose]
def GrothendieckTopology.Point.comapSiteMorphismFunctor (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) (K : CategoryTheory.GrothendieckTopology D)
    [F.IsSiteMorphism J K] [LocallySmall.{w} C] [Small.{w} C] :
    K.Point.{w} ⥤ J.Point.{w} where
  obj Φ :=
    have : InitiallySmall.{w} (F ⋙ Φ.fiber).Elements :=
      initiallySmall_of_essentiallySmall (F ⋙ Φ.fiber).Elements
    GrothendieckTopology.Point.comapOfIsSiteMorphism Φ F J
  map f := ⟨CategoryTheory.Functor.whiskerLeft F f.hom⟩

/-- Definitional expansion of
`PaperLib.CategoryTheory.GrothendieckTopology.Point.comapSiteMorphismFunctor` on objects. -/
lemma GrothendieckTopology.Point.comapSiteMorphismFunctor_def (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) (K : CategoryTheory.GrothendieckTopology D)
    [F.IsSiteMorphism J K] [LocallySmall.{w} C] [Small.{w} C] (Φ : K.Point.{w}) :
    have : InitiallySmall.{w} (F ⋙ Φ.fiber).Elements :=
      initiallySmall_of_essentiallySmall (F ⋙ Φ.fiber).Elements
    (GrothendieckTopology.Point.comapSiteMorphismFunctor.{w} F J K).obj Φ =
      GrothendieckTopology.Point.comapOfIsSiteMorphism Φ F J := rfl

/-- Underlying fiber functor of `(comapSiteMorphismFunctor F J K).obj Φ` is `F ⋙ Φ.fiber`. -/
@[simp, grind =]
lemma GrothendieckTopology.Point.comapSiteMorphismFunctor_obj_fiber (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) (K : CategoryTheory.GrothendieckTopology D)
    [F.IsSiteMorphism J K] [LocallySmall.{w} C] [Small.{w} C] (Φ : K.Point.{w}) :
    ((GrothendieckTopology.Point.comapSiteMorphismFunctor.{w} F J K).obj Φ).fiber =
      F ⋙ Φ.fiber := rfl

/-- Underlying natural transformation of `(comapSiteMorphismFunctor F J K).map f` is
`Functor.whiskerLeft F f.hom`. -/
@[simp, grind =]
lemma GrothendieckTopology.Point.comapSiteMorphismFunctor_map_hom (F : C ⥤ D)
    (J : CategoryTheory.GrothendieckTopology C) (K : CategoryTheory.GrothendieckTopology D)
    [F.IsSiteMorphism J K] [LocallySmall.{w} C] [Small.{w} C]
    {Φ₁ Φ₂ : K.Point.{w}} (f : Φ₁ ⟶ Φ₂) :
    ((GrothendieckTopology.Point.comapSiteMorphismFunctor.{w} F J K).map f).hom =
      CategoryTheory.Functor.whiskerLeft F f.hom := rfl

/-- Identity coherence for
`PaperLib.CategoryTheory.GrothendieckTopology.Point.comapSiteMorphismFunctor`. -/
@[simp]
theorem GrothendieckTopology.Point.comapSiteMorphismFunctor_id
    (J : CategoryTheory.GrothendieckTopology C) [LocallySmall.{w} C] [Small.{w} C] :
    GrothendieckTopology.Point.comapSiteMorphismFunctor.{w} (𝟭 C) J J = 𝟭 (J.Point.{w}) := by
  refine CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun _ ↦ eqToIso (point_ext rfl))
      (fun _ ↦ by ext; rfl))
    (fun _ ↦ point_ext rfl)

/-- Composition coherence for
`PaperLib.CategoryTheory.GrothendieckTopology.Point.comapSiteMorphismFunctor`. -/
theorem GrothendieckTopology.Point.comapSiteMorphismFunctor_comp
    (F : C ⥤ D) (G : D ⥤ E)
    (J : CategoryTheory.GrothendieckTopology C) (K : CategoryTheory.GrothendieckTopology D)
    (L : CategoryTheory.GrothendieckTopology E)
    [F.IsSiteMorphism J K] [G.IsSiteMorphism K L]
    [LocallySmall.{w} C] [Small.{w} C] [LocallySmall.{w} D] [Small.{w} D] :
    have := CategoryTheory.Functor.IsSiteMorphism.comp F G J K L
    GrothendieckTopology.Point.comapSiteMorphismFunctor.{w} (F ⋙ G) J L =
      GrothendieckTopology.Point.comapSiteMorphismFunctor.{w} G K L ⋙
        GrothendieckTopology.Point.comapSiteMorphismFunctor.{w} F J K := by
  have := CategoryTheory.Functor.IsSiteMorphism.comp F G J K L
  refine CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun _ ↦ eqToIso (point_ext rfl))
      (fun _ ↦ by ext; rfl))
    (fun _ ↦ point_ext rfl)

end PullbackPoints

/-! ### 3. Terminal focal points and right-adjoint characterization of local sites -/

section LocalSites

variable {C : Type u} [Category.{v} C] {J : CategoryTheory.GrothendieckTopology C}

/-- For any site `(C, J)` with a terminal object `⊤_ C` and any point `Φ : J.Point.{w}`, the fiber
`Φ.fiber.obj (⊤_ C)` is a singleton (with no smallness assumption on `C`). -/
theorem GrothendieckTopology.Point.nonempty_unique_fiber_obj_terminal [HasTerminal C]
    (Φ : J.Point.{w}) : Nonempty (Unique (Φ.fiber.obj (⊤_ C))) :=
  Functor.nonempty_unique_obj_of_isTerminal_of_isCofiltered_elements Φ.fiber terminalIsTerminal

/-- Canonical `Unique` witness on `Φ.fiber.obj (⊤_ C)` for any point `Φ : J.Point.{w}` of a site
with terminal object (without requiring `[LocallySmall.{w} C]`). -/
@[instance_reducible]
noncomputable def GrothendieckTopology.Point.uniqueFiberObjTerminal [HasTerminal C]
    (Φ : J.Point.{w}) : Unique (Φ.fiber.obj (⊤_ C)) :=
  Classical.choice (GrothendieckTopology.Point.nonempty_unique_fiber_obj_terminal Φ)

namespace GrothendieckTopology.Point

/-- `Subsingleton` property on `Φ.fiber.obj (⊤_ C)` for any point `Φ : J.Point.{w}`. -/
lemma subsingleton_fiber_obj_terminal [HasTerminal C]
    (Φ : J.Point.{w}) : Subsingleton (Φ.fiber.obj (⊤_ C)) :=
  (uniqueFiberObjTerminal Φ).instSubsingleton

/-- `Nonempty` property on `Φ.fiber.obj (⊤_ C)` for any point `Φ : J.Point.{w}`. -/
lemma nonempty_fiber_obj_terminal [HasTerminal C]
    (Φ : J.Point.{w}) : Nonempty (Φ.fiber.obj (⊤_ C)) :=
  ⟨(uniqueFiberObjTerminal Φ).default⟩

end GrothendieckTopology.Point

/-- **Terminality of the Canonical Focal Point**:
On any `w`-locally small local site `(C, J)`, the canonical point `IsLocalSite.point.{w} J` with
fiber functor `shrinkCoyoneda.obj (op (⊤_ C))` is a terminal object in the category of points
`J.Point.{w}`. -/
noncomputable def GrothendieckTopology.IsLocalSite.isTerminalPoint
    (J : CategoryTheory.GrothendieckTopology C) [LocallySmall.{w} C] [J.IsLocalSite] :
    IsTerminal (CategoryTheory.GrothendieckTopology.IsLocalSite.point.{w} J) :=
  IsTerminal.ofUniqueHom
    (fun Φ ↦
      ⟨shrinkCoyonedaEquiv.symm
        (GrothendieckTopology.Point.uniqueFiberObjTerminal Φ).default⟩)
    (fun Φ _ ↦ CategoryTheory.GrothendieckTopology.Point.hom_ext <|
      shrinkCoyonedaEquiv.injective <| by
        simpa only [Equiv.apply_symm_apply] using
          (GrothendieckTopology.Point.uniqueFiberObjTerminal Φ).uniq _)

/-- **Fiber-Functor Characterization of Local Sites**:
A site `(C, J)` with terminal object `⊤_ C` is local if and only if the corepresentable functor
`coyoneda.obj (op (⊤_ C))` carries every `J`-covering sieve to a jointly surjective family. -/
theorem GrothendieckTopology.isLocalSite_iff_jointly_surjective_coyoneda_terminal
    (J : CategoryTheory.GrothendieckTopology C) [HasTerminal C] :
    J.IsLocalSite ↔
      ∀ {X : C} (R : Sieve X), R ∈ J X → ∀ (x : ⊤_ C ⟶ X),
        ∃ (Y : C) (f : Y ⟶ X) (_ : R f) (y : ⊤_ C ⟶ Y),
          (coyoneda.obj (op (⊤_ C))).map f y = x := by
  refine ⟨fun _ {_} R hR x ↦
    ⟨⊤_ C, x, CategoryTheory.GrothendieckTopology.IsLocalSite.from_terminal_mem_of_mem J x hR,
      𝟙 (⊤_ C), Category.id_comp x⟩, fun h ↦ { eq_top_of_mem := fun S hS ↦ ?_ }⟩
  rw [← Sieve.id_mem_iff_eq_top]
  obtain ⟨_, f, hf, y, hy⟩ := h S hS (𝟙 (⊤_ C))
  have hyf : y ≫ f = 𝟙 (⊤_ C) := hy
  rw [← hyf]
  exact S.downward_closed hf y

/-- **Point-Existence Characterization of Local Sites**:
For a `w`-locally small site `(C, J)` with terminal object `⊤_ C`, `J` is local if and only if
`(C, J)` admits a point whose fiber functor is naturally isomorphic to
`shrinkCoyoneda.{w}.obj (op (⊤_ C))`. -/
theorem GrothendieckTopology.isLocalSite_iff_exists_point_fiber_iso_shrinkCoyoneda
    (J : CategoryTheory.GrothendieckTopology C) [HasTerminal C] [LocallySmall.{w} C] :
    J.IsLocalSite ↔
      ∃ Φ : J.Point.{w}, Nonempty (Φ.fiber ≅ shrinkCoyoneda.{w}.obj (op (⊤_ C))) := by
  refine ⟨fun _ ↦
    ⟨CategoryTheory.GrothendieckTopology.IsLocalSite.point.{w} J, ⟨Iso.refl _⟩⟩,
    fun ⟨Φ, ⟨e⟩⟩ ↦ ?_⟩
  rw [GrothendieckTopology.isLocalSite_iff_jointly_surjective_coyoneda_terminal]
  intro X R hR x
  obtain ⟨Y, f, hf, y₀, hy₀⟩ :=
    Φ.jointly_surjective R hR (e.inv.app X (shrinkCoyonedaObjObjEquiv.symm x))
  refine ⟨Y, f, hf, shrinkCoyonedaObjObjEquiv (e.hom.app Y y₀), ?_⟩
  apply shrinkCoyonedaObjObjEquiv.symm.injective
  have hmap :
      shrinkCoyonedaObjObjEquiv.symm (shrinkCoyonedaObjObjEquiv (e.hom.app Y y₀) ≫ f) =
        (shrinkCoyoneda.{w}.obj (op (⊤_ C))).map f (e.hom.app Y y₀) := by
    simpa only [Equiv.symm_apply_apply] using
      (shrinkCoyoneda_obj_map_shrinkCoyonedaObjObjEquiv_symm.{w} (X := op (⊤_ C)) f
        (shrinkCoyonedaObjObjEquiv (e.hom.app Y y₀))).symm
  calc
    shrinkCoyonedaObjObjEquiv.symm
        ((coyoneda.obj (op (⊤_ C))).map f (shrinkCoyonedaObjObjEquiv (e.hom.app Y y₀)))
      = (shrinkCoyoneda.{w}.obj (op (⊤_ C))).map f (e.hom.app Y y₀) := hmap
    _ = e.hom.app X (Φ.fiber.map f y₀) := (e.hom.naturality_apply f y₀).symm
    _ = e.hom.app X (e.inv.app X (shrinkCoyonedaObjObjEquiv.symm x)) := by rw [hy₀]
    _ = shrinkCoyonedaObjObjEquiv.symm x := e.inv_hom_id_app_apply X _

/-- **Right-Adjoint Characterization of Subcanonical Local Sites**:
If `(C, J)` is a subcanonical site with a terminal object and weak sheafification for
`Type v`-valued presheaves, and the global sections functor `Sheaf.Γ J (Type v)` admits a right
adjoint, then `(C, J)` is a local site (`J.IsLocalSite`). -/
theorem GrothendieckTopology.isLocalSite_of_globalSections_isLeftAdjoint
    (J : CategoryTheory.GrothendieckTopology C) [HasTerminal C] [J.Subcanonical]
    [HasWeakSheafify J (Type v)] [(Sheaf.Γ J (Type v)).IsLeftAdjoint] :
    J.IsLocalSite := by
  -- Step 1: Identify sections of `R(∅)` with functions `(⊤_ C ⟶ X) → PEmpty`.
  let R := (Sheaf.Γ J (Type v)).rightAdjoint
  let adj : Sheaf.Γ J (Type v) ⊣ R := Adjunction.ofIsLeftAdjoint (Sheaf.Γ J (Type v))
  let ℰ : Sheaf J (Type v) := R.obj PEmpty.{v + 1}
  have eSec (X : C) : ℰ.obj.obj (op X) ≃ ((⊤_ C ⟶ X) → PEmpty.{v + 1}) :=
    calc
      ℰ.obj.obj (op X)
        ≃ (CategoryTheory.yoneda.obj X ⟶ ℰ.obj) := yonedaEquiv.symm
      _ ≃ ((sheafToPresheaf J (Type v)).obj (J.yoneda.obj X) ⟶
            (sheafToPresheaf J (Type v)).obj ℰ) :=
          Iso.homCongr (J.yonedaCompSheafToPresheaf.symm.app X) (Iso.refl _)
      _ ≃ (J.yoneda.obj X ⟶ ℰ) := (fullyFaithfulSheafToPresheaf J (Type v)).homEquiv.symm
      _ ≃ ((Sheaf.Γ J (Type v)).obj (J.yoneda.obj X) ⟶ PEmpty.{v + 1}) :=
          (adj.homEquiv (J.yoneda.obj X) PEmpty.{v + 1}).symm
      _ ≃ ((⊤_ C ⟶ X) ⟶ PEmpty.{v + 1}) :=
          Iso.homCongr
            ((Sheaf.ΓNatIsoSheafSections J (Type v) terminalIsTerminal).app (J.yoneda.obj X))
            (Iso.refl _)
      _ ≃ ((⊤_ C ⟶ X) → PEmpty.{v + 1}) := TypeCat.homEquiv
  -- Step 2: Deduce `ℰ(⊤_ C)` is empty while every arrow in a non-top covering sieve of `⊤_ C`
  -- has empty `(⊤_ C ⟶ Y)` and hence a singleton `ℰ(Y)`.
  have hEmptyTop : IsEmpty (ℰ.obj.obj (op (⊤_ C))) :=
    ⟨fun s ↦ PEmpty.elim (eSec (⊤_ C) s (𝟙 (⊤_ C)))⟩
  refine { eq_top_of_mem := fun S hS ↦ ?_ }
  rw [← Sieve.id_mem_iff_eq_top]
  by_contra hId
  have hEmpHom : ∀ ⦃Y : C⦄ (f : Y ⟶ ⊤_ C), S f → IsEmpty (⊤_ C ⟶ Y) := by
    intro Y f hf
    refine ⟨fun g ↦ hId ?_⟩
    have hgf : g ≫ f = 𝟙 (⊤_ C) := terminalIsTerminal.hom_ext _ _
    rw [← hgf]
    exact S.downward_closed hf g
  have hUniq : ∀ ⦃Y : C⦄ (f : Y ⟶ ⊤_ C), S f → Nonempty (Unique (ℰ.obj.obj (op Y))) := by
    intro Y f hf
    have := hEmpHom f hf
    exact ⟨(eSec Y).unique⟩
  -- Step 3: Amalgamate the unique sections over `S` to contradict `ℰ(⊤_ C) = ∅`.
  let x : Presieve.FamilyOfElements ℰ.obj S.arrows :=
    fun _ f hf ↦ (Classical.choice (hUniq f hf)).default
  have hx : x.Compatible := by
    intro _ _ _ g₁ _ f₁ _ hf₁ _ _
    have hU := Classical.choice (hUniq (g₁ ≫ f₁) (S.downward_closed hf₁ g₁))
    exact (hU.uniq _).trans (hU.uniq _).symm
  have hsh : Presieve.IsSheaf J ℰ.obj := (isSheaf_iff_isSheaf_of_type J ℰ.obj).mp ℰ.2
  have hS' : Sieve.generate S.arrows ∈ J (⊤_ C) := by
    simpa only [Sieve.generate_sieve] using hS
  exact hEmptyTop.false ((hsh.isSheafFor S.arrows hS').amalgamate x hx)

end LocalSites

section SmallSubcanonicalLocalSites

variable {C : Type u} [SmallCategory C] (J : CategoryTheory.GrothendieckTopology C)
  [HasTerminal C] [J.Subcanonical]

/-- **Three-Way Equivalence for Small Subcanonical Local Sites**:
For a small subcanonical site `(C, J)` with a terminal object, the following are equivalent:
1. `(C, J)` is a local site (`J.IsLocalSite`);
2. the global sections functor `Sheaf.Γ J (Type u)` admits a right adjoint;
3. `Sheaf.Γ J (Type u)` admits a fully faithful right adjoint. -/
theorem GrothendieckTopology.isLocalSite_tfae :
    List.TFAE
      [ J.IsLocalSite
      , (Sheaf.Γ J (Type u)).IsLeftAdjoint
      , ∃ R : Type u ⥤ Sheaf J (Type u),
          Nonempty (Sheaf.Γ J (Type u) ⊣ R) ∧ R.Full ∧ R.Faithful ] := by
  tfae_have 1 → 3 := fun _ ↦
    ⟨CategoryTheory.GrothendieckTopology.IsLocalSite.coconstantSheaf.{u} J (Type u),
      ⟨CategoryTheory.GrothendieckTopology.IsLocalSite.ΓCoconstantSheafAdj J (Type u)⟩,
      inferInstance, inferInstance⟩
  tfae_have 3 → 2 := fun ⟨R, ⟨adj⟩, _, _⟩ ↦ ⟨R, ⟨adj⟩⟩
  tfae_have 2 → 1 := fun _ ↦ GrothendieckTopology.isLocalSite_of_globalSections_isLeftAdjoint J
  tfae_finish

/-- On a small subcanonical site `(C, J)` with terminal object, `J.IsLocalSite` holds if and only
if `Sheaf.Γ J (Type u)` admits a right adjoint. -/
theorem GrothendieckTopology.isLocalSite_iff_globalSections_isLeftAdjoint :
    J.IsLocalSite ↔ (Sheaf.Γ J (Type u)).IsLeftAdjoint :=
  (GrothendieckTopology.isLocalSite_tfae J).out 1 2

/-- On a small subcanonical site `(C, J)` with terminal object, `J.IsLocalSite` holds if and only
if `Sheaf.Γ J (Type u)` admits a fully faithful right adjoint. -/
theorem GrothendieckTopology.isLocalSite_iff_exists_fullyFaithful_rightAdjoint_globalSections :
    J.IsLocalSite ↔
      ∃ R : Type u ⥤ Sheaf J (Type u),
        Nonempty (Sheaf.Γ J (Type u) ⊣ R) ∧ R.Full ∧ R.Faithful :=
  (GrothendieckTopology.isLocalSite_tfae J).out 1 3

end SmallSubcanonicalLocalSites

/-! ### 4. Nontrivial separation witnesses on `WithTop BoolDiscrete` -/

section DiscreteBoolPointWitnesses

private lemma boolDiscrete_val_eq_of_hom {b₁ b₂ : BoolDiscrete}
    (f : (b₁ : WithTop BoolDiscrete) ⟶ (b₂ : WithTop BoolDiscrete)) :
    b₁.val = b₂.val :=
  congrArg BoolDiscrete.val (WithTop.coe_inj.mp (BoolDiscrete.eq_coe_of_hom f))

/-- For each `b : Bool`, `withTopBoolPoint b` is the point of
`(WithTop BoolDiscrete, withTopDiscreteBoolTopology)` with corepresentable fiber functor
`coyoneda.obj (op ((⟨b⟩ : BoolDiscrete) : WithTop BoolDiscrete))`. -/
@[expose]
def withTopBoolPoint (b : Bool) : withTopDiscreteBoolTopology.Point.{0} where
  fiber := coyoneda.obj (op ((⟨b⟩ : BoolDiscrete) : WithTop BoolDiscrete))
  jointly_surjective {X} R hR x := by
    cases X with
    | top =>
      rw [mem_withTopDiscreteBoolTopology_top_iff] at hR
      cases b with
      | false =>
        exact ⟨((⟨false⟩ : BoolDiscrete) : WithTop BoolDiscrete),
          withTopDiscreteBoolToTop ⟨false⟩, hR.2, 𝟙 _,
          Subsingleton.elim (α := ((⟨false⟩ : BoolDiscrete) : WithTop BoolDiscrete) ⟶ ⊤) _ _⟩
      | true =>
        exact ⟨((⟨true⟩ : BoolDiscrete) : WithTop BoolDiscrete),
          withTopDiscreteBoolToTop ⟨true⟩, hR.1, 𝟙 _,
          Subsingleton.elim (α := ((⟨true⟩ : BoolDiscrete) : WithTop BoolDiscrete) ⟶ ⊤) _ _⟩
    | coe a =>
      rw [mem_withTopDiscreteBoolTopology_coe_iff] at hR
      subst hR
      exact ⟨(a : WithTop BoolDiscrete), 𝟙 _, trivial, x, Category.comp_id x⟩

/-- The underlying fiber functor of `withTopBoolPoint b` is
`coyoneda.obj (op ((⟨b⟩ : BoolDiscrete) : WithTop BoolDiscrete))`. -/
@[simp, grind =]
lemma withTopBoolPoint_fiber (b : Bool) :
    (withTopBoolPoint b).fiber =
      coyoneda.obj (op ((⟨b⟩ : BoolDiscrete) : WithTop BoolDiscrete)) := rfl

/-- The two points `withTopBoolPoint true` and `withTopBoolPoint false` of
`(WithTop BoolDiscrete, withTopDiscreteBoolTopology)` are distinct. -/
theorem withTopBoolPoint_true_ne_false :
    withTopBoolPoint true ≠ withTopBoolPoint false := by
  intro h
  have hobj :
      (withTopBoolPoint true).fiber.obj ((⟨true⟩ : BoolDiscrete) : WithTop BoolDiscrete) =
        (withTopBoolPoint false).fiber.obj ((⟨true⟩ : BoolDiscrete) : WithTop BoolDiscrete) :=
    congrArg (fun Φ ↦ Φ.fiber.obj ((⟨true⟩ : BoolDiscrete) : WithTop BoolDiscrete)) h
  have hne : Nonempty
      ((withTopBoolPoint false).fiber.obj ((⟨true⟩ : BoolDiscrete) : WithTop BoolDiscrete)) :=
    hobj ▸ ⟨𝟙 _⟩
  obtain ⟨f⟩ := hne
  exact absurd (boolDiscrete_val_eq_of_hom f) (by decide)

/-- Nontrivial action of
`PaperLib.CategoryTheory.GrothendieckTopology.Point.comapSiteMorphismFunctor`
along `discreteBoolToWithTop` (where `¬ RepresentablyFlat discreteBoolToWithTop`): the distinct
points `withTopBoolPoint true` and `withTopBoolPoint false` pull back to distinct points of
`(Discrete Bool, GrothendieckTopology.trivial (Discrete Bool))`. -/
theorem comapSiteMorphismFunctor_discreteBoolToWithTop_ne :
    (GrothendieckTopology.Point.comapSiteMorphismFunctor.{0} discreteBoolToWithTop
      (CategoryTheory.GrothendieckTopology.trivial (Discrete Bool))
      withTopDiscreteBoolTopology).obj (withTopBoolPoint true) ≠
    (GrothendieckTopology.Point.comapSiteMorphismFunctor.{0} discreteBoolToWithTop
      (CategoryTheory.GrothendieckTopology.trivial (Discrete Bool))
      withTopDiscreteBoolTopology).obj (withTopBoolPoint false) := by
  intro h
  have hobj :
      (((GrothendieckTopology.Point.comapSiteMorphismFunctor.{0} discreteBoolToWithTop
        (CategoryTheory.GrothendieckTopology.trivial (Discrete Bool))
        withTopDiscreteBoolTopology).obj (withTopBoolPoint true)).fiber.obj ⟨true⟩) =
      (((GrothendieckTopology.Point.comapSiteMorphismFunctor.{0} discreteBoolToWithTop
        (CategoryTheory.GrothendieckTopology.trivial (Discrete Bool))
        withTopDiscreteBoolTopology).obj (withTopBoolPoint false)).fiber.obj ⟨true⟩) :=
    congrArg (fun Φ ↦ Φ.fiber.obj ⟨true⟩) h
  simp only [GrothendieckTopology.Point.comapSiteMorphismFunctor_obj_fiber,
    CategoryTheory.Functor.comp_obj, discreteBoolToWithTop_obj, withTopBoolPoint_fiber] at hobj
  have hne : Nonempty ((coyoneda.obj (op ((⟨false⟩ : BoolDiscrete) : WithTop BoolDiscrete))).obj
      ((⟨true⟩ : BoolDiscrete) : WithTop BoolDiscrete)) :=
    hobj ▸ ⟨𝟙 _⟩
  obtain ⟨f⟩ := hne
  exact absurd (boolDiscrete_val_eq_of_hom f) (by decide)

/-- `WithTop BoolDiscrete` has a terminal object (given by `⊤`). -/
instance instHasTerminalWithTopBoolDiscrete : HasTerminal (WithTop BoolDiscrete) :=
  (Limits.isTerminalTop : IsTerminal (⊤ : WithTop BoolDiscrete)).hasTerminal

/-- The joint-covering topology `withTopDiscreteBoolTopology` on `WithTop BoolDiscrete` is
subcanonical: every representable presheaf `yoneda.obj W` is a sheaf. -/
instance instSubcanonicalWithTopDiscreteBoolTopology :
    withTopDiscreteBoolTopology.Subcanonical := by
  refine CategoryTheory.GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _
    fun W X S hS x hx ↦ ?_
  cases X with
  | coe a =>
    rw [mem_withTopDiscreteBoolTopology_coe_iff] at hS
    subst hS
    exact Presieve.isSheafFor_top (CategoryTheory.yoneda.obj W) x hx
  | top =>
    rw [mem_withTopDiscreteBoolTopology_top_iff] at hS
    cases W with
    | coe b =>
      rcases b with ⟨_ | _⟩
      · exact absurd
          (boolDiscrete_val_eq_of_hom (x (withTopDiscreteBoolToTop ⟨true⟩) hS.1)) (by decide)
      · exact absurd
          (boolDiscrete_val_eq_of_hom (x (withTopDiscreteBoolToTop ⟨false⟩) hS.2)) (by decide)
    | top =>
      exact ⟨homOfLE le_top,
        fun Y _ _ ↦ Subsingleton.elim (α := Y ⟶ ⊤) _ _,
        fun _ _ ↦ Subsingleton.elim (α := (⊤ : WithTop BoolDiscrete) ⟶ ⊤) _ _⟩

/-- Even though `WithTop BoolDiscrete` is nontrivial with a terminal object and
`withTopDiscreteBoolTopology` is subcanonical, `(WithTop BoolDiscrete, withTopDiscreteBoolTopology)`
is **not** a local site. -/
theorem not_isLocalSite_withTopDiscreteBoolTopology :
    ¬ withTopDiscreteBoolTopology.IsLocalSite := by
  intro _
  let e : (⊤ : WithTop BoolDiscrete) ≅ ⊤_ WithTop BoolDiscrete :=
    Limits.isTerminalTop.uniqueUpToIso terminalIsTerminal
  have hSe :
      withTopBoolNonTopSieve.pullback e.inv ∈
        withTopDiscreteBoolTopology (⊤_ WithTop BoolDiscrete) :=
    withTopDiscreteBoolTopology.pullback_stable e.inv withTopBoolNonTopSieve_mem
  have htop : withTopBoolNonTopSieve.pullback e.inv = ⊤ :=
    CategoryTheory.GrothendieckTopology.IsLocalSite.eq_top_of_mem _ hSe
  rw [← Sieve.id_mem_iff_eq_top, Sieve.pullback_apply, Category.id_comp,
    withTopBoolNonTopSieve_apply] at htop
  exact htop (le_antisymm le_top (leOfHom e.hom))

/-- Consequently, the global sections functor `Sheaf.Γ withTopDiscreteBoolTopology Type` on the
subcanonical site `(WithTop BoolDiscrete, withTopDiscreteBoolTopology)` admits no right adjoint. -/
theorem not_isLeftAdjoint_globalSections_withTopDiscreteBoolTopology :
    ¬ (Sheaf.Γ withTopDiscreteBoolTopology Type).IsLeftAdjoint := by
  rw [← GrothendieckTopology.isLocalSite_iff_globalSections_isLeftAdjoint
    withTopDiscreteBoolTopology]
  exact not_isLocalSite_withTopDiscreteBoolTopology

/-- Whenever `b₁ ≠ b₂`, there is no morphism `withTopBoolPoint b₁ ⟶ withTopBoolPoint b₂` in
`withTopDiscreteBoolTopology.Point.{0}`. -/
theorem isEmpty_hom_withTopBoolPoint {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
    IsEmpty (withTopBoolPoint b₁ ⟶ withTopBoolPoint b₂) := by
  refine ⟨fun f ↦ ?_⟩
  let g := f.hom.app ((⟨b₂⟩ : BoolDiscrete) : WithTop BoolDiscrete) (𝟙 _)
  exact hne (boolDiscrete_val_eq_of_hom g)

/-- Every point `Φ : withTopDiscreteBoolTopology.Point.{0}` fails to be terminal in
`withTopDiscreteBoolTopology.Point.{0}`, separating local sites (which always possess a terminal
focal point) from non-local subcanonical sites. -/
theorem isEmpty_isTerminal_point_withTopDiscreteBoolTopology
    (Φ : withTopDiscreteBoolTopology.Point.{0}) :
    IsEmpty (IsTerminal Φ) := by
  refine ⟨fun hT ↦ ?_⟩
  obtain ⟨e₀⟩ := IsCofiltered.nonempty (C := Φ.fiber.Elements)
  let x₀ : Φ.fiber.obj ⊤ := Φ.fiber.map (homOfLE le_top) e₀.val
  obtain ⟨Y, _, hY, y, -⟩ :=
    Φ.jointly_surjective withTopBoolNonTopSieve withTopBoolNonTopSieve_mem x₀
  cases Y with
  | top => exact (withTopBoolNonTopSieve_apply _).mp hY rfl
  | coe b =>
    let f : withTopBoolPoint (!b.val) ⟶ Φ := hT.from (withTopBoolPoint (!b.val))
    let g := f.hom.app (b : WithTop BoolDiscrete) y
    exact Bool.not_ne_self b.val (boolDiscrete_val_eq_of_hom g)

end DiscreteBoolPointWitnesses

end PaperLib.CategoryTheory
