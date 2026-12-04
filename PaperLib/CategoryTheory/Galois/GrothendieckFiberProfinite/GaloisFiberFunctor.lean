module

public import PaperLib.CategoryTheory.Galois.GaloisClosure

import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.CategoryTheory.Galois.FiberFunctorIso
import TauCeti.CategoryTheory.Galois.Topology

/-!
# Grothendieck Galois Categories, Profinite Fundamental Groups, and Fiber Functor Equivalence

This module develops the unified Grothendieck–SGA 1 Exposé V framework for finite Galois
categories, fiber functors, profinite automorphism groups realized as cofiltered inverse limits
of finite discrete Galois automorphism groups, categorical equivalence with finite continuous
`G`-sets, and basepoint-change uniqueness up to inner conjugation, building on canonical
`Mathlib`, `TauCeti`, and `PaperLib` Galois-category carriers:

1. **Finite Galois fiber systems (`FiniteGaloisFiberSystem`)**:
   packages Grothendieck's categorical axioms `(G1)–(G6)` (finite limits, finite coproducts,
   finite-group quotients, monomorphism direct-summand splitting, and an exact conservative
   fiber functor `F : C ⥤ FintypeCat.{w}`), establishes equivalence with
   `PreGaloisCategory C` + `PreGaloisCategory.FiberFunctor F` (and `GaloisCategory C`), and
   derives strict initiality, balancedness, strong-epi/mono factorizations, and fiberwise
   reflection of monomorphisms, epimorphisms, and isomorphisms.
2. **Connected-component decompositions and degree arithmetic**:
   finite coproduct decomposition of every object into connected components with degree
   additivity, uniqueness of connected subobjects over a given fiber point, uniqueness of finite
   connected-component decompositions up to index permutation and componentwise isomorphism,
   and finite (co)product degree formulas.
3. **Galois coverings, Galois closures, and simply transitive actions**:
   existence of Galois covers and unique Galois closures for connected objects, simply transitive
   `Aut A`-action on `F.obj A`, and the cardinality criterion
   `IsGalois A ↔ Nat.card (Aut A) = Nat.card (F.obj A)`.
4. **Profinite cofiltered inverse limit identification (`profiniteAutEquivAutGaloisOp`,
   `profiniteAut_from_galoisObjects_cofiltered`)**:
   proves `IsCofiltered (PointedGaloisObject F)` (via `IsGalois (⊤_ C)`), endows `AutGalois F`
   with its natural subspace/product topology from finite discrete `Aut A.obj` with continuous
   surjective projections `AutGalois.π F A`, establishes `CompactSpace`, `T2Space`,
   `TotallyDisconnectedSpace`, and `IsTopologicalGroup` for both `Aut F` and `AutGalois F`, and
   constructs the continuous group isomorphism `Aut F ≃ₜ* (AutGalois F)ᵐᵒᵖ`.
5. **Equivalence with finite continuous `G`-sets (`finiteContinuousGSetsEquiv`,
   `finiteContinuousGSets_categoricalEquiv`)**:
   constructs `C ≌ ContAction FintypeCat.{w} (Aut F)`, transports it to any profinite
   fundamental group `G` (`IsFundamentalGroup F G`), and pairs it with the open-subgroup and
   open-normal-subgroup Galois correspondences.
6. **Basepoint-change isomorphism up to inner conjugation**:
   proves `Nonempty (F₁ ≅ F₂)` for any two fiber functors, constructs the continuous group
   isomorphism `basepointChangeAutEquiv : Aut F₁ ≃ₜ* Aut F₂` for each `e : F₁ ≅ F₂`, and proves
   that any two isomorphisms `e₁, e₂ : F₁ ≅ F₂` induce maps differing by an inner automorphism
   (both in `Aut F₂` and in `Aut F₁`).
7. **Non-vacuity and sharpness witnesses**:
   explicit `Action FintypeCat.{0} (Equiv.Perm (Fin 3))` witnesses (`stdPermThreeAction`,
   `regPermThreeAction`, `trivTwoPermThreeAction ≅ ⊤ ⨿ ⊤`) together with negative sharpness
   witnesses for both a non-conservative functor and a non-Galois category (`Discrete (Fin 2)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `CategoryTheory.GaloisFractionJoyal.FiniteGaloisFiberSystem`
- `CategoryTheory.GaloisFractionJoyal.connected_components_decomp`
- `CategoryTheory.GaloisFractionJoyal.connected_components_decomp_unique`
- `CategoryTheory.GaloisFractionJoyal.profiniteAutEquivAutGaloisOp`
- `CategoryTheory.GaloisFractionJoyal.profiniteAut_from_galoisObjects_cofiltered`
- `CategoryTheory.GaloisFractionJoyal.finiteContinuousGSetsEquiv`
- `CategoryTheory.GaloisFractionJoyal.finiteContinuousGSets_categoricalEquiv`
- `CategoryTheory.GaloisFractionJoyal.nonempty_fiberFunctor_iso`
- `CategoryTheory.GaloisFractionJoyal.isIso_natTrans_of_fiberFunctor`
- `CategoryTheory.GaloisFractionJoyal.basepointChangeAutEquiv`
- `CategoryTheory.GaloisFractionJoyal.basepointChangeAutEquiv_unique_up_to_inner_aut`
-/

public section

namespace CategoryTheory.GaloisFractionJoyal

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open CategoryTheory.GaloisCategory FintypeCatDiscrete

universe u₁ u₂ w

/-! ### 1. Grothendieck Finite Galois Fiber Systems -/

/-- A Grothendieck finite Galois fiber system `(C, F)` is a category `C` together with a functor
`F : C ⥤ FintypeCat.{w}` satisfying Grothendieck's exactness and finiteness axioms `(G1)–(G6)`:
finite limits, finite coproducts, finite-group quotients, monomorphism direct-summand splitting,
and exactness and conservativity of `F`. -/
def FiniteGaloisFiberSystem {C : Type u₁} [Category.{u₂, u₁} C]
    (F : C ⥤ FintypeCat.{w}) : Prop :=
  HasFiniteLimits C ∧
    HasFiniteCoproducts C ∧
    (∀ (G : Type u₂) [Group G] [Finite G], HasColimitsOfShape (SingleObj G) C) ∧
    (∀ {X Y : C} (i : X ⟶ Y) [Mono i],
      ∃ (Z : C) (u : Z ⟶ Y), Nonempty (IsColimit (BinaryCofan.mk i u))) ∧
    PreservesFiniteLimits F ∧
    PreservesFiniteCoproducts F ∧
    F.PreservesEpimorphisms ∧
    (∀ (G : Type u₂) [Group G] [Finite G], PreservesColimitsOfShape (SingleObj G) F) ∧
    F.ReflectsIsomorphisms

section FiniteGaloisFiberSystemAPI

variable {C : Type u₁} [Category.{u₂, u₁} C]

/-- Unfolding characterization of `FiniteGaloisFiberSystem F`. -/
theorem finiteGaloisFiberSystem_def (F : C ⥤ FintypeCat.{w}) :
    FiniteGaloisFiberSystem F ↔
      HasFiniteLimits C ∧
      HasFiniteCoproducts C ∧
      (∀ (G : Type u₂) [Group G] [Finite G], HasColimitsOfShape (SingleObj G) C) ∧
      (∀ {X Y : C} (i : X ⟶ Y) [Mono i],
        ∃ (Z : C) (u : Z ⟶ Y), Nonempty (IsColimit (BinaryCofan.mk i u))) ∧
      PreservesFiniteLimits F ∧
      PreservesFiniteCoproducts F ∧
      F.PreservesEpimorphisms ∧
      (∀ (G : Type u₂) [Group G] [Finite G], PreservesColimitsOfShape (SingleObj G) F) ∧
      F.ReflectsIsomorphisms :=
  Iff.rfl

/-- `C` admits all finite limits under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.hasFiniteLimits {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : HasFiniteLimits C :=
  h.1

/-- `C` admits all finite coproducts under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.hasFiniteCoproducts {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : HasFiniteCoproducts C :=
  h.2.1

/-- `C` admits finite-group quotients under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.hasQuotientsByFiniteGroups {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) (G : Type u₂) [Group G] [Finite G] :
    HasColimitsOfShape (SingleObj G) C :=
  h.2.2.1 G

/-- Every monomorphism splits onto a direct summand under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.monoInducesIsoOnDirectSummand {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) {X Y : C} (i : X ⟶ Y) [Mono i] :
    ∃ (Z : C) (u : Z ⟶ Y), Nonempty (IsColimit (BinaryCofan.mk i u)) :=
  h.2.2.2.1 i

/-- `F` preserves finite limits under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.preservesFiniteLimits {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : PreservesFiniteLimits F :=
  h.2.2.2.2.1

/-- `F` preserves finite coproducts under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.preservesFiniteCoproducts {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : PreservesFiniteCoproducts F :=
  h.2.2.2.2.2.1

/-- `F` preserves epimorphisms under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.preservesEpis {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : F.PreservesEpimorphisms :=
  h.2.2.2.2.2.2.1

/-- `F` preserves finite-group quotients under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.preservesQuotientsByFiniteGroups {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) (G : Type u₂) [Group G] [Finite G] :
    PreservesColimitsOfShape (SingleObj G) F :=
  h.2.2.2.2.2.2.2.1 G

/-- `F` reflects isomorphisms (is conservative) under a `FiniteGaloisFiberSystem`. -/
theorem FiniteGaloisFiberSystem.reflectsIsos {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : F.ReflectsIsomorphisms :=
  h.2.2.2.2.2.2.2.2

/-- Every `FiniteGaloisFiberSystem F` endows `C` with a `PreGaloisCategory` structure. -/
theorem FiniteGaloisFiberSystem.toPreGaloisCategory {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : PreGaloisCategory C := by
  have := h.hasFiniteLimits
  have := h.hasFiniteCoproducts
  exact
    { hasTerminal := inferInstance
      hasPullbacks := inferInstance
      hasFiniteCoproducts := h.hasFiniteCoproducts
      hasQuotientsByFiniteGroups := h.hasQuotientsByFiniteGroups
      monoInducesIsoOnDirectSummand := h.monoInducesIsoOnDirectSummand }

/-- Every `FiniteGaloisFiberSystem F` exhibits `F` as a `PreGaloisCategory.FiberFunctor`. -/
theorem FiniteGaloisFiberSystem.toFiberFunctor {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) :
    @PreGaloisCategory.FiberFunctor C _ h.toPreGaloisCategory F := by
  have := h.toPreGaloisCategory
  have := h.preservesFiniteLimits
  exact
    { preservesTerminalObjects := inferInstance
      preservesPullbacks := inferInstance
      preservesFiniteCoproducts := h.preservesFiniteCoproducts
      preservesEpis := h.preservesEpis
      preservesQuotientsByFiniteGroups := h.preservesQuotientsByFiniteGroups
      reflectsIsos := h.reflectsIsos }

/-- Every `FiniteGaloisFiberSystem F` (for any target universe `w`) implies `GaloisCategory C`,
by switching the target universe of `F` to `u₂` via `FintypeCat.uSwitch`. -/
theorem FiniteGaloisFiberSystem.toGaloisCategory {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : GaloisCategory C := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  have : FintypeCat.uSwitch.{w, u₂}.IsEquivalence :=
    FintypeCat.uSwitchEquivalence.{w, u₂}.isEquivalence_functor
  exact
    { toPreGaloisCategory := h.toPreGaloisCategory
      hasFiberFunctor := ⟨F ⋙ FintypeCat.uSwitch.{w, u₂}, inferInstance⟩ }

/-- Any `PreGaloisCategory C` equipped with a `PreGaloisCategory.FiberFunctor F` forms a
`FiniteGaloisFiberSystem F`. -/
theorem FiniteGaloisFiberSystem.of_fiberFunctor [PreGaloisCategory C]
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] : FiniteGaloisFiberSystem F :=
  ⟨inferInstance, inferInstance, fun _ _ _ ↦ inferInstance,
    fun i _ ↦ PreGaloisCategory.monoInducesIsoOnDirectSummand i,
    inferInstance, inferInstance, inferInstance, fun _ _ _ ↦ inferInstance, inferInstance⟩

/-- Characterization of `FiniteGaloisFiberSystem F` in terms of `PreGaloisCategory C` and
`PreGaloisCategory.FiberFunctor F`. -/
theorem finiteGaloisFiberSystem_iff (F : C ⥤ FintypeCat.{w}) :
    FiniteGaloisFiberSystem F ↔
      ∃ h : PreGaloisCategory C, Nonempty (@PreGaloisCategory.FiberFunctor C _ h F) :=
  ⟨fun h ↦ ⟨h.toPreGaloisCategory, ⟨h.toFiberFunctor⟩⟩,
    fun ⟨h, ⟨hF⟩⟩ ↦ @FiniteGaloisFiberSystem.of_fiberFunctor _ _ h F hF⟩

/-- Over a `PreGaloisCategory C`, `FiniteGaloisFiberSystem F` is equivalent to `F` admitting a
`PreGaloisCategory.FiberFunctor` structure. -/
@[simp]
theorem finiteGaloisFiberSystem_iff_fiberFunctor [PreGaloisCategory C]
    (F : C ⥤ FintypeCat.{w}) :
    FiniteGaloisFiberSystem F ↔ Nonempty (FiberFunctor F) :=
  ⟨fun h ↦ ⟨by convert h.toFiberFunctor⟩,
    fun ⟨hF⟩ ↦ @FiniteGaloisFiberSystem.of_fiberFunctor _ _ ‹_› F hF⟩

/-- `FiniteGaloisFiberSystem` is invariant under natural isomorphism of functors. -/
theorem FiniteGaloisFiberSystem.of_iso {F G : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) (e : F ≅ G) : FiniteGaloisFiberSystem G := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  have : FiberFunctor G := FiberFunctor.of_iso e
  exact FiniteGaloisFiberSystem.of_fiberFunctor G

/-- Natural isomorphism invariance of `FiniteGaloisFiberSystem`. -/
theorem finiteGaloisFiberSystem_congr {F G : C ⥤ FintypeCat.{w}} (e : F ≅ G) :
    FiniteGaloisFiberSystem F ↔ FiniteGaloisFiberSystem G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every category underlying a `FiniteGaloisFiberSystem` has strict initial objects. -/
theorem FiniteGaloisFiberSystem.hasStrictInitialObjects {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : HasStrictInitialObjects C := by
  have := h.toGaloisCategory
  exact inferInstance

/-- Every category underlying a `FiniteGaloisFiberSystem` is balanced. -/
theorem FiniteGaloisFiberSystem.balanced {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : Balanced C := by
  have := h.toGaloisCategory
  exact inferInstance

/-- Every category underlying a `FiniteGaloisFiberSystem` is a strong-epi category. -/
theorem FiniteGaloisFiberSystem.strongEpiCategory {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : StrongEpiCategory C := by
  have := h.toGaloisCategory
  exact inferInstance

/-- Every category underlying a `FiniteGaloisFiberSystem` admits strong-epi/mono factorizations. -/
theorem FiniteGaloisFiberSystem.hasStrongEpiMonoFactorisations {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : HasStrongEpiMonoFactorisations C := by
  have := h.toGaloisCategory
  exact inferInstance

/-- The fiber functor of a `FiniteGaloisFiberSystem` is faithful. -/
theorem FiniteGaloisFiberSystem.faithful {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : F.Faithful := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  exact inferInstance

/-- The fiber functor of a `FiniteGaloisFiberSystem` reflects monomorphisms. -/
theorem FiniteGaloisFiberSystem.reflectsMonomorphisms {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : F.ReflectsMonomorphisms := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  exact inferInstance

/-- The fiber functor of a `FiniteGaloisFiberSystem` reflects epimorphisms. -/
theorem FiniteGaloisFiberSystem.reflectsEpimorphisms {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) : F.ReflectsEpimorphisms := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  exact inferInstance

/-- In a `FiniteGaloisFiberSystem`, a morphism is monic iff its fiber map is injective. -/
theorem FiniteGaloisFiberSystem.mono_iff_injective {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) {X Y : C} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective (F.map f) := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  exact FiberFunctor.mono_iff_injective F f

/-- In a `FiniteGaloisFiberSystem`, a morphism is epic iff its fiber map is surjective. -/
theorem FiniteGaloisFiberSystem.epi_iff_surjective {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) {X Y : C} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective (F.map f) := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  exact FiberFunctor.epi_iff_surjective F f

/-- In a `FiniteGaloisFiberSystem`, a morphism is an isomorphism iff its fiber map is bijective. -/
theorem FiniteGaloisFiberSystem.isIso_iff_bijective {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) {X Y : C} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (F.map f) := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  exact FiberFunctor.isIso_iff_bijective F f

/-- In a `FiniteGaloisFiberSystem`, an object is initial iff its fiber is empty. -/
theorem FiniteGaloisFiberSystem.isInitial_iff_fiber_empty {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) (X : C) :
    Nonempty (IsInitial X) ↔ IsEmpty (F.obj X) := by
  have := h.toPreGaloisCategory
  have := h.toFiberFunctor
  exact initial_iff_fiber_empty F X

/-- Strict initiality in a `FiniteGaloisFiberSystem`: any morphism into an initial object is an
isomorphism. -/
theorem FiniteGaloisFiberSystem.isIso_of_isInitial {F : C ⥤ FintypeCat.{w}}
    (h : FiniteGaloisFiberSystem F) {X I : C} (hI : IsInitial I) (f : X ⟶ I) :
    IsIso f := by
  have := h.toGaloisCategory
  exact GaloisCategory.isIso_of_isInitial hI f

end FiniteGaloisFiberSystemAPI

/-! ### 2. Connected-Component Decomposition and Degree Arithmetic -/

section ConnectedDecomposition

variable {C : Type u₁} [Category.{u₂, u₁} C] [GaloisCategory C]

/-- Every object in a Galois category decomposes as a finite coproduct of connected objects,
with intrinsic degree equal to the sum of the component degrees. -/
theorem connected_components_decomp (X : C) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → C) (_ : ∐ f ≅ X),
      (∀ i, PreGaloisCategory.IsConnected (f i)) ∧
        GaloisCategory.degree X = ∑ i, GaloisCategory.degree (f i) := by
  obtain ⟨ι, hfin, f, e, hconn⟩ := has_decomp_connected_components' X
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨ι, inferInstance, f, e, hconn, ?_⟩
  rw [← degree_congr e, degree_sigma]

/-- Uniqueness of connected subobjects containing a given fiber point, including compatibility
of the triangle over `X`. -/
theorem connected_component_unique_over (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    {X A B : C} [PreGaloisCategory.IsConnected A] [PreGaloisCategory.IsConnected B]
    (a : F.obj A) (b : F.obj B) (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j]
    (h : F.map i a = F.map j b) :
    ∃ e : A ≅ B, F.map e.hom a = b ∧ e.hom ≫ j = i := by
  obtain ⟨e, he⟩ := connected_component_unique F a b i j h
  refine ⟨e, he, ?_⟩
  apply evaluation_injective_of_isConnected F A X a
  simp only [Functor.map_comp, FintypeCat.comp_apply, he, h]

/-- Helper: in a finite coproduct `∐ f`, every fiber point of `F.obj (∐ f)` lies in the image of
`F.map (Sigma.ι f i)` for a unique index `i`. -/
private theorem existsUnique_sigma_fiber (F : C ⥤ FintypeCat.{0}) [FiberFunctor F]
    {ι : Type*} [Finite ι] (f : ι → C) (z : F.obj (∐ f)) :
    ∃! i : ι, ∃ x : F.obj (f i), F.map (Sigma.ι f i) x = z := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e0 : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f' : Fin (Fintype.card ι) → C := fun j ↦ f (e0.symm j)
  let isoSigma : ∐ f' ≅ ∐ f := Sigma.whiskerEquiv e0.symm (fun _ ↦ Iso.refl _)
  let is : (F ⋙ FintypeCat.incl).obj (∐ f') ≅ Σ j, (F.obj (f' j)).obj :=
    PreservesCoproduct.iso (F ⋙ FintypeCat.incl) f' ≪≫
      Types.coproductIso (fun j ↦ (F.obj (f' j)).obj)
  let e : (Σ j, (F.obj (f' j)).obj) ≃ (F.obj (∐ f)).obj :=
    is.symm.toEquiv.trans (FintypeCat.equivEquivIso.symm (F.mapIso isoSigma))
  have he_mk : ∀ (j : Fin (Fintype.card ι)) (x : F.obj (f (e0.symm j))),
      e ⟨j, x⟩ = F.map (Sigma.ι f (e0.symm j)) x := by
    intro j x
    have h1 : (Types.coproductIso (fun k ↦ (F.obj (f' k)).obj)).inv ⟨j, x⟩ =
        Sigma.ι (fun k ↦ (F.obj (f' k)).obj) j x :=
      congr($(Types.coproductIso_mk_comp_inv (fun k ↦ (F.obj (f' k)).obj) j) x)
    have h2 : (PreservesCoproduct.iso (F ⋙ FintypeCat.incl) f').inv
        (Sigma.ι (fun k ↦ (F.obj (f' k)).obj) j x) =
        F.map (Sigma.ι f' j) x := by
      rw [PreservesCoproduct.inv_hom]
      exact congr($(ι_comp_sigmaComparison (F ⋙ FintypeCat.incl) f' j) x)
    have h3 : Sigma.ι f' j ≫ isoSigma.hom = Sigma.ι f (e0.symm j) := by
      simp [isoSigma, f']
    have h4 : F.map isoSigma.hom (F.map (Sigma.ι f' j) x) =
        F.map (Sigma.ι f (e0.symm j)) x := by
      have := congr($(F.congr_map h3) x)
      simpa using this
    change F.map isoSigma.hom
      ((PreservesCoproduct.iso (F ⋙ FintypeCat.incl) f').inv
        ((Types.coproductIso (fun k ↦ (F.obj (f' k)).obj)).inv ⟨j, x⟩)) = _
    rw [h1, h2, h4]
  rcases hpair : e.symm z with ⟨j₀, x₀⟩
  have hz : e ⟨j₀, x₀⟩ = z := by
    rw [← hpair, e.apply_symm_apply]
  refine ⟨e0.symm j₀, ⟨x₀, ?_⟩, ?_⟩
  · rw [← he_mk j₀ x₀, hz]
  · rintro i ⟨x, hx⟩
    obtain ⟨j, rfl⟩ := e0.symm.surjective i
    have hEq : e ⟨j, x⟩ = e ⟨j₀, x₀⟩ := by
      rw [he_mk j x, hx, hz]
    have hpair' : (⟨j, x⟩ : Σ k, (F.obj (f' k)).obj) = ⟨j₀, x₀⟩ := e.injective hEq
    exact congrArg e0.symm (congrArg Sigma.fst hpair')

/-- Helper matching each connected component of `∐ u` to a connected component of `∐ v` across
an isomorphism `φ : ∐ u ≅ ∐ v`. -/
private theorem connected_component_match (F : C ⥤ FintypeCat.{0}) [FiberFunctor F]
    {α β : Type*} [Finite α] [Finite β] (u : α → C) (v : β → C)
    [∀ a, PreGaloisCategory.IsConnected (u a)] [∀ b, PreGaloisCategory.IsConnected (v b)]
    (φ : ∐ u ≅ ∐ v) (a : α) :
    ∃ b : β, ∃ iso : u a ≅ v b, iso.hom ≫ Sigma.ι v b = Sigma.ι u a ≫ φ.hom := by
  obtain ⟨x⟩ := nonempty_fiber_of_isConnected F (u a)
  obtain ⟨b, ⟨y, hy⟩, _⟩ := existsUnique_sigma_fiber F v (F.map (Sigma.ι u a ≫ φ.hom) x)
  have hmono₁ : Mono (Sigma.ι u a ≫ φ.hom) := inferInstance
  have hmono₂ : Mono (Sigma.ι v b) := inferInstance
  obtain ⟨iso, _, hiso⟩ :=
    connected_component_unique_over F x y (Sigma.ι u a ≫ φ.hom) (Sigma.ι v b) hy.symm
  exact ⟨b, iso, hiso⟩

/-- Uniqueness of finite connected-component decompositions: any isomorphism `∐ f ≅ ∐ g`
between finite coproducts of connected objects induces a bijection `σ : ι ≃ κ` such that
`f i ≅ g (σ i)` for every `i`. -/
theorem connected_components_decomp_unique {ι κ : Type*} [Finite ι] [Finite κ]
    (f : ι → C) (g : κ → C)
    [∀ i, PreGaloisCategory.IsConnected (f i)] [∀ j, PreGaloisCategory.IsConnected (g j)]
    (e : ∐ f ≅ ∐ g) :
    ∃ σ : ι ≃ κ, ∀ i : ι, Nonempty (f i ≅ g (σ i)) := by
  classical
  let F : C ⥤ FintypeCat.{0} :=
    GaloisCategory.getFiberFunctor C ⋙ FintypeCat.uSwitch.{u₂, 0}
  have : FintypeCat.uSwitch.{u₂, 0}.IsEquivalence :=
    FintypeCat.uSwitchEquivalence.{u₂, 0}.isEquivalence_functor
  choose σ isoF hisoF using fun i ↦ connected_component_match F f g e i
  choose τ isoB hisoB using fun j ↦ connected_component_match F g f e.symm j
  have hleft : Function.LeftInverse τ σ := by
    intro i
    obtain ⟨x⟩ := nonempty_fiber_of_isConnected F (f i)
    have hcomp : (isoF i).hom ≫ (isoB (σ i)).hom ≫ Sigma.ι f (τ (σ i)) = Sigma.ι f i := by
      rw [hisoB (σ i), ← Category.assoc, hisoF i, Category.assoc, Iso.symm_hom,
        e.hom_inv_id, Category.comp_id]
    have hfib : F.map (Sigma.ι f (τ (σ i)))
        (F.map ((isoF i).hom ≫ (isoB (σ i)).hom) x) = F.map (Sigma.ι f i) x := by
      have := congr($(F.congr_map hcomp) x)
      simpa using this
    obtain ⟨k, _, hk⟩ := existsUnique_sigma_fiber F f (F.map (Sigma.ι f i) x)
    have h1 := hk (τ (σ i)) ⟨F.map ((isoF i).hom ≫ (isoB (σ i)).hom) x, hfib⟩
    have h2 := hk i ⟨x, rfl⟩
    exact h1.trans h2.symm
  have hright : Function.RightInverse τ σ := by
    intro j
    obtain ⟨y⟩ := nonempty_fiber_of_isConnected F (g j)
    have hcomp : (isoB j).hom ≫ (isoF (τ j)).hom ≫ Sigma.ι g (σ (τ j)) = Sigma.ι g j := by
      rw [hisoF (τ j), ← Category.assoc, hisoB j, Category.assoc, Iso.symm_hom,
        e.inv_hom_id, Category.comp_id]
    have hfib : F.map (Sigma.ι g (σ (τ j)))
        (F.map ((isoB j).hom ≫ (isoF (τ j)).hom) y) = F.map (Sigma.ι g j) y := by
      have := congr($(F.congr_map hcomp) y)
      simpa using this
    obtain ⟨k, _, hk⟩ := existsUnique_sigma_fiber F g (F.map (Sigma.ι g j) y)
    have h1 := hk (σ (τ j)) ⟨F.map ((isoB j).hom ≫ (isoF (τ j)).hom) y, hfib⟩
    have h2 := hk j ⟨y, rfl⟩
    exact h1.trans h2.symm
  exact ⟨⟨σ, τ, hleft, hright⟩, fun i ↦ ⟨isoF i⟩⟩

/-- Degree additivity on binary coproducts. -/
theorem degree_add_coprod (X Y : C) :
    GaloisCategory.degree (X ⨿ Y) = GaloisCategory.degree X + GaloisCategory.degree Y :=
  GaloisCategory.degree_coprod X Y

/-- Degree multiplicativity on binary products. -/
theorem degree_mul_prod (X Y : C) :
    GaloisCategory.degree (X ⨯ Y) = GaloisCategory.degree X * GaloisCategory.degree Y :=
  GaloisCategory.degree_prod X Y

/-- Degree additivity on finite coproducts. -/
theorem degree_sum_sigma {ι : Type*} [Fintype ι] (X : ι → C) :
    GaloisCategory.degree (∐ X) = ∑ i, GaloisCategory.degree (X i) :=
  GaloisCategory.degree_sigma X

/-- Degree multiplicativity on finite products. -/
theorem degree_prod_pi {ι : Type*} [Fintype ι] (X : ι → C) :
    GaloisCategory.degree (∏ᶜ X) = ∏ i, GaloisCategory.degree (X i) :=
  GaloisCategory.degree_pi X

/-- Fiber cardinality agrees with intrinsic degree for every fiber functor. -/
theorem degree_eq_card_fiber (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (X : C) :
    GaloisCategory.degree X = Nat.card (F.obj X) :=
  (GaloisCategory.card_fiber_eq_degree F X).symm

end ConnectedDecomposition

/-! ### 3. Galois Coverings, Galois Closures, and Simply Transitive Automorphism Actions -/

section GaloisCoveringsAndActions

variable {C : Type u₁} [Category.{u₂, u₁} C] [GaloisCategory C]

/-- Every connected object admits a Galois covering morphism (which is automatically epic). -/
theorem exists_galois_cover_epi_of_connected (X : C) [PreGaloisCategory.IsConnected X] :
    ∃ (A : C) (p : A ⟶ X), IsGalois A ∧ Epi p := by
  let F := GaloisCategory.getFiberFunctor C
  obtain ⟨A, p, hA⟩ := exists_hom_from_galois_of_connected F X
  have : IsGalois A := hA
  have : Nonempty (F.obj A) := nonempty_fiber_of_isConnected F A
  exact ⟨A, p, hA, epi_of_nonempty_of_isConnected F p⟩

/-- Every connected object admits a Galois closure `p : A ⟶ X` with `degree X ∣ degree A` and
`degree A ∣ (degree X).factorial`. -/
theorem exists_galoisClosure_of_connected (X : C) [PreGaloisCategory.IsConnected X] :
    ∃ (A : C) (p : A ⟶ X), IsGaloisClosure p ∧
      GaloisCategory.degree X ∣ GaloisCategory.degree A ∧
      GaloisCategory.degree A ∣ (GaloisCategory.degree X).factorial := by
  refine ⟨galoisClosure X, galoisClosureProj X, isGaloisClosure_galoisClosureProj X, ?_, ?_⟩
  · exact (isGaloisClosure_galoisClosureProj X).degree_dvd
  · exact (isGaloisClosure_galoisClosureProj X).degree_dvd_factorial

/-- Any two Galois closures of `X` are isomorphic over `X`. -/
theorem galoisClosure_unique_iso_over {A₁ A₂ X : C} {p₁ : A₁ ⟶ X} {p₂ : A₂ ⟶ X}
    (hp₁ : IsGaloisClosure p₁) (hp₂ : IsGaloisClosure p₂) :
    ∃ e : A₁ ≅ A₂, e.hom ≫ p₂ = p₁ :=
  hp₁.exists_iso_over hp₂

/-- Pointed uniqueness of Galois closures over `X`: once compatible fiber basepoints are fixed,
the isomorphism over `X` preserving basepoints is unique. -/
theorem galoisClosure_existsUnique_pointed_iso_over (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    {A₁ A₂ X : C} {p₁ : A₁ ⟶ X} {p₂ : A₂ ⟶ X}
    (hp₁ : IsGaloisClosure p₁) (hp₂ : IsGaloisClosure p₂)
    {a₁ : F.obj A₁} {a₂ : F.obj A₂} {x : F.obj X}
    (ha₁ : F.map p₁ a₁ = x) (ha₂ : F.map p₂ a₂ = x) :
    ∃! e : A₁ ≅ A₂, e.hom ≫ p₂ = p₁ ∧ F.map e.hom a₁ = a₂ :=
  hp₁.existsUnique_iso_over F hp₂ ha₁ ha₂

/-- For a Galois object `A`, the evaluation map `Aut A → F.obj A` at any fiber point `a` is
bijective (simply transitive action of `Aut A` on `F.obj A`). -/
theorem aut_action_bijective_of_isGalois (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (A : C) [IsGalois A] (a : F.obj A) :
    Function.Bijective (fun φ : Aut A ↦ F.map φ.asIso.hom a) :=
  evaluation_aut_bijective_of_isGalois F A a

/-- For a Galois object `A`, `Nat.card (Aut A) = Nat.card (F.obj A)`. -/
theorem card_aut_eq_card_fiber_of_isGalois (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (A : C) [IsGalois A] :
    Nat.card (Aut A) = Nat.card (F.obj A) := by
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected F A
  exact Nat.card_congr (evaluationEquivOfIsGalois F A a)

/-- Cardinality characterization of Galois objects via fiber size: a connected object `A` is
Galois iff `Nat.card (Aut A) = Nat.card (F.obj A)`. -/
theorem isGalois_iff_card_aut_eq_card_fiber (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (A : C) [PreGaloisCategory.IsConnected A] :
    IsGalois A ↔ Nat.card (Aut A) = Nat.card (F.obj A) := by
  rw [GaloisCategory.card_fiber_eq_degree F A]
  exact PreGaloisCategory.isGalois_iff_card_aut_eq_degree A

/-- Cardinality characterization of Galois objects via intrinsic degree. -/
theorem isGalois_iff_card_aut_eq_degree (A : C) [PreGaloisCategory.IsConnected A] :
    IsGalois A ↔ Nat.card (Aut A) = GaloisCategory.degree A :=
  PreGaloisCategory.isGalois_iff_card_aut_eq_degree A

end GaloisCoveringsAndActions

/-! ### 4. Profinite Cofiltered Inverse Limit Identification of `Aut F` -/

section ProfiniteInverseLimit

variable {C : Type u₁} [Category.{u₂, u₁} C] [GaloisCategory C]

/-- The category `PointedGaloisObject F` is nonempty: the terminal object `⊤_ C` is Galois
with nonempty fiber. -/
theorem pointedGaloisObject_nonempty (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] :
    Nonempty (PointedGaloisObject F) := by
  obtain ⟨t⟩ := nonempty_fiber_of_isConnected F (⊤_ C)
  exact ⟨⟨⊤_ C, t, inferInstance⟩⟩

/-- `PointedGaloisObject F` is cofiltered for any target universe `w` (combining product Galois
covers, equalization of parallel pointed maps, and nonemptiness from `⊤_ C`). -/
theorem isCofiltered_pointedGaloisObject (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] :
    IsCofiltered (PointedGaloisObject F) := by
  have : IsCofilteredOrEmpty (PointedGaloisObject F) :=
    { cone_objs := fun ⟨A, a, _⟩ ⟨B, b, _⟩ ↦ by
        obtain ⟨Z, f, z, hgal, hfz⟩ := exists_hom_from_galois_of_fiber F (A ⨯ B)
          ((fiberBinaryProductEquiv F A B).symm (a, b))
        refine ⟨⟨Z, z, hgal⟩, ⟨f ≫ prod.fst, ?_⟩, ⟨f ≫ prod.snd, ?_⟩, trivial⟩
        · simp only [F.map_comp, hfz, FintypeCat.comp_apply,
            fiberBinaryProductEquiv_symm_fst_apply]
        · simp only [F.map_comp, hfz, FintypeCat.comp_apply,
            fiberBinaryProductEquiv_symm_snd_apply]
      cone_maps := fun ⟨A, a, _⟩ ⟨B, b, _⟩ ⟨f, hf⟩ ⟨g, hg⟩ ↦ by
        obtain ⟨Z, h, z, hgal, hhz⟩ := exists_hom_from_galois_of_fiber F A a
        refine ⟨⟨Z, z, hgal⟩, ⟨h, hhz⟩, PointedGaloisObject.hom_ext ?_⟩
        apply evaluation_injective_of_isConnected F Z B z
        simp [hhz, hf, hg] }
  have : Nonempty (PointedGaloisObject F) := pointedGaloisObject_nonempty F
  exact IsCofiltered.mk

/-- Scoped `IsCofiltered` instance for `PointedGaloisObject F`. -/
scoped instance instIsCofilteredPointedGaloisObject (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] :
    IsCofiltered (PointedGaloisObject F) :=
  isCofiltered_pointedGaloisObject F

/-- The canonical coordinate embedding of the inverse limit `AutGalois F` into the product of
automorphism groups `∀ A : PointedGaloisObject F, Aut A.obj`. -/
@[expose]
noncomputable def autGaloisEmbedding (F : C ⥤ FintypeCat.{u₂}) :
    AutGalois F →* ∀ A : PointedGaloisObject F, Aut A.obj :=
  MonoidHom.mk' (fun x A ↦ AutGalois.π F A x)
    (fun x y ↦ funext fun A ↦ map_mul (AutGalois.π F A) x y)

@[simp]
theorem autGaloisEmbedding_apply (F : C ⥤ FintypeCat.{u₂}) (x : AutGalois F)
    (A : PointedGaloisObject F) :
    autGaloisEmbedding F x A = AutGalois.π F A x :=
  rfl

/-- The coordinate embedding `autGaloisEmbedding F` is injective. -/
theorem autGaloisEmbedding_injective (F : C ⥤ FintypeCat.{u₂}) :
    Function.Injective (autGaloisEmbedding F) := by
  intro x y h
  exact AutGalois.ext F (fun A ↦ congrFun h A)

/-- The natural profinite inverse-limit topology on `AutGalois F`, induced by the coordinate
projections `AutGalois.π F A` into the product of finite discrete automorphism groups
`Aut A.obj`. -/
@[expose, instance_reducible]
noncomputable def autGaloisTopologicalSpace (F : C ⥤ FintypeCat.{u₂}) :
    TopologicalSpace (AutGalois F) :=
  @TopologicalSpace.induced (AutGalois F) (∀ A : PointedGaloisObject F, Aut A.obj)
    (autGaloisEmbedding F) (@Pi.topologicalSpace _ _ fun _ ↦ ⊥)

/-- Scoped profinite inverse-limit topology on `AutGalois F`. -/
noncomputable scoped instance instTopologicalSpaceAutGalois (F : C ⥤ FintypeCat.{u₂}) :
    TopologicalSpace (AutGalois F) :=
  autGaloisTopologicalSpace F

/-- The range of `autGaloisEmbedding F` is the compatibility locus of the cofiltered inverse
system `(autGaloisSystem F)`. -/
theorem autGaloisEmbedding_range (F : C ⥤ FintypeCat.{u₂}) :
    Set.range (autGaloisEmbedding F) =
      ⋂ (A : PointedGaloisObject F) (B : PointedGaloisObject F) (f : A ⟶ B),
        {p : ∀ X : PointedGaloisObject F, Aut X.obj | autMapHom f.val (p A) = p B} := by
  ext p
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩ A B f
    exact x.property f
  · intro hp
    refine ⟨⟨p, fun {A B} f ↦ ?_⟩, ?_⟩
    · exact hp A B f
    · ext A
      rfl

/-- With the discrete topology on each finite group `Aut A.obj`, the coordinate embedding
`autGaloisEmbedding F` is a closed embedding into the compact totally disconnected Hausdorff
product `∀ A : PointedGaloisObject F, Aut A.obj`. -/
theorem autGaloisEmbedding_isClosedEmbedding (F : C ⥤ FintypeCat.{u₂}) :
    @Topology.IsClosedEmbedding (AutGalois F) (∀ A : PointedGaloisObject F, Aut A.obj)
      (autGaloisTopologicalSpace F) (@Pi.topologicalSpace _ _ fun _ ↦ ⊥)
      (autGaloisEmbedding F) := by
  let _ : ∀ A : PointedGaloisObject F, TopologicalSpace (Aut A.obj) := fun _ ↦ ⊥
  have _ : ∀ A : PointedGaloisObject F, DiscreteTopology (Aut A.obj) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ A : PointedGaloisObject F, T2Space (Aut A.obj) := fun _ ↦ inferInstance
  refine
    { eq_induced := rfl
      injective := autGaloisEmbedding_injective F
      isClosed_range := ?_ }
  rw [autGaloisEmbedding_range F]
  refine isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun f ↦ ?_
  have h1 : Continuous (fun p : ∀ X : PointedGaloisObject F, Aut X.obj ↦ autMapHom f.val (p A)) :=
    continuous_of_discreteTopology.comp (continuous_apply A)
  have h2 : Continuous (fun p : ∀ X : PointedGaloisObject F, Aut X.obj ↦ p B) :=
    continuous_apply B
  exact isClosed_eq h1 h2

/-- `AutGalois F` is compact under its inverse-limit topology. -/
theorem autGalois_compactSpace (F : C ⥤ FintypeCat.{u₂}) :
    CompactSpace (AutGalois F) := by
  let _ : ∀ A : PointedGaloisObject F, TopologicalSpace (Aut A.obj) := fun _ ↦ ⊥
  have _ : ∀ A : PointedGaloisObject F, DiscreteTopology (Aut A.obj) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ A : PointedGaloisObject F, Finite (Aut A.obj) := fun A ↦ inferInstance
  have _ : ∀ A : PointedGaloisObject F, CompactSpace (Aut A.obj) := fun _ ↦ inferInstance
  exact (autGaloisEmbedding_isClosedEmbedding F).compactSpace

/-- Scoped `CompactSpace` instance on `AutGalois F`. -/
scoped instance instCompactSpaceAutGalois (F : C ⥤ FintypeCat.{u₂}) :
    CompactSpace (AutGalois F) :=
  autGalois_compactSpace F

/-- `AutGalois F` is Hausdorff (`T2Space`) under its inverse-limit topology. -/
theorem autGalois_t2Space (F : C ⥤ FintypeCat.{u₂}) :
    T2Space (AutGalois F) := by
  let _ : ∀ A : PointedGaloisObject F, TopologicalSpace (Aut A.obj) := fun _ ↦ ⊥
  have _ : ∀ A : PointedGaloisObject F, DiscreteTopology (Aut A.obj) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ A : PointedGaloisObject F, T2Space (Aut A.obj) := fun _ ↦ inferInstance
  exact T2Space.of_injective_continuous (autGaloisEmbedding_injective F)
    (autGaloisEmbedding_isClosedEmbedding F).continuous

/-- Scoped `T2Space` instance on `AutGalois F`. -/
scoped instance instT2SpaceAutGalois (F : C ⥤ FintypeCat.{u₂}) :
    T2Space (AutGalois F) :=
  autGalois_t2Space F

/-- `AutGalois F` is totally disconnected under its inverse-limit topology. -/
theorem autGalois_totallyDisconnectedSpace (F : C ⥤ FintypeCat.{u₂}) :
    TotallyDisconnectedSpace (AutGalois F) := by
  let _ : ∀ A : PointedGaloisObject F, TopologicalSpace (Aut A.obj) := fun _ ↦ ⊥
  have _ : ∀ A : PointedGaloisObject F, DiscreteTopology (Aut A.obj) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ A : PointedGaloisObject F, TotallyDisconnectedSpace (Aut A.obj) :=
    fun _ ↦ inferInstance
  exact (autGaloisEmbedding_isClosedEmbedding F).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- Scoped `TotallyDisconnectedSpace` instance on `AutGalois F`. -/
scoped instance instTotallyDisconnectedSpaceAutGalois (F : C ⥤ FintypeCat.{u₂}) :
    TotallyDisconnectedSpace (AutGalois F) :=
  autGalois_totallyDisconnectedSpace F

/-- `AutGalois F` is a topological group under its inverse-limit topology. -/
theorem autGalois_isTopologicalGroup (F : C ⥤ FintypeCat.{u₂}) :
    IsTopologicalGroup (AutGalois F) := by
  let _ : ∀ A : PointedGaloisObject F, TopologicalSpace (Aut A.obj) := fun _ ↦ ⊥
  have _ : ∀ A : PointedGaloisObject F, DiscreteTopology (Aut A.obj) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ A : PointedGaloisObject F, IsTopologicalGroup (Aut A.obj) := fun _ ↦ inferInstance
  have hInd := (autGaloisEmbedding_isClosedEmbedding F).isInducing
  have _ : ContinuousMul (AutGalois F) := hInd.continuousMul (autGaloisEmbedding F)
  have _ : ContinuousInv (AutGalois F) := hInd.continuousInv (fun _ ↦ rfl)
  exact ⟨⟩

/-- Scoped `IsTopologicalGroup` instance on `AutGalois F`. -/
scoped instance instIsTopologicalGroupAutGalois (F : C ⥤ FintypeCat.{u₂}) :
    IsTopologicalGroup (AutGalois F) :=
  autGalois_isTopologicalGroup F

/-- Every canonical projection `AutGalois.π F A : AutGalois F →* Aut A.obj` is continuous
into the discrete group `Aut A.obj`. -/
theorem autGalois_pi_continuous (F : C ⥤ FintypeCat.{u₂}) (A : PointedGaloisObject F) :
    @Continuous (AutGalois F) (Aut A.obj) (autGaloisTopologicalSpace F) ⊥ (AutGalois.π F A) := by
  let _ : ∀ X : PointedGaloisObject F, TopologicalSpace (Aut X.obj) := fun _ ↦ ⊥
  exact (continuous_apply A).comp (autGaloisEmbedding_isClosedEmbedding F).continuous

/-- Every canonical projection `AutGalois.π F A : AutGalois F →* Aut A.obj` is surjective. -/
theorem autGalois_pi_surjective (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F]
    (A : PointedGaloisObject F) :
    Function.Surjective (AutGalois.π F A) :=
  AutGalois.π_surjective F A

omit [GaloisCategory C] in
/-- `Aut F` is a profinite topological group (compact, Hausdorff, totally disconnected
topological group) for any fiber functor `F : C ⥤ FintypeCat.{w}`. -/
theorem aut_profinite_properties (F : C ⥤ FintypeCat.{w}) :
    CompactSpace (Aut F) ∧ T2Space (Aut F) ∧ TotallyDisconnectedSpace (Aut F) ∧
      IsTopologicalGroup (Aut F) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `(AutGalois F)ᵐᵒᵖ` is a profinite topological group under the inverse-limit topology. -/
theorem autGaloisOp_profinite_properties (F : C ⥤ FintypeCat.{u₂}) :
    CompactSpace (AutGalois F)ᵐᵒᵖ ∧ T2Space (AutGalois F)ᵐᵒᵖ ∧
      TotallyDisconnectedSpace (AutGalois F)ᵐᵒᵖ ∧ IsTopologicalGroup (AutGalois F)ᵐᵒᵖ := by
  refine ⟨inferInstance, inferInstance, ?_, inferInstance⟩
  have htd : IsTotallyDisconnected (Set.univ : Set (AutGalois F)ᵐᵒᵖ) := by
    rw [← (MulOpposite.opHomeomorph (M := AutGalois F)).surjective.range_eq]
    exact (MulOpposite.opHomeomorph (M := AutGalois F)).isEmbedding.isTotallyDisconnected_range.mpr
      inferInstance
  exact ⟨htd⟩

/-- Continuity of the canonical isomorphism `autMulEquivAutGalois F : Aut F ≃* (AutGalois F)ᵐᵒᵖ`
into the profinite cofiltered inverse limit `(AutGalois F)ᵐᵒᵖ`. -/
theorem continuous_autMulEquivAutGalois (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F] :
    Continuous (autMulEquivAutGalois F) := by
  let _ : ∀ A : PointedGaloisObject F, TopologicalSpace (Aut A.obj) := fun _ ↦ ⊥
  have _ : ∀ A : PointedGaloisObject F, DiscreteTopology (Aut A.obj) := fun _ ↦ ⟨rfl⟩
  rw [continuous_induced_rng]
  change Continuous (fun σ : Aut F ↦ (autMulEquivAutGalois F σ).unop)
  rw [(autGaloisEmbedding_isClosedEmbedding F).isInducing.continuous_iff, continuous_pi_iff]
  intro A
  dsimp only [Function.comp_apply]
  have hfun : (fun σ : Aut F ↦ autGaloisEmbedding F (autMulEquivAutGalois F σ).unop A) =
      (fun σ : Aut F ↦ (evaluationEquivOfIsGalois F A.obj A.pt).symm (σ • A.pt)) := by
    funext σ
    apply (evaluationEquivOfIsGalois F A.obj A.pt).injective
    rw [Equiv.apply_symm_apply, autGaloisEmbedding_apply, evaluationEquivOfIsGalois_apply]
    have hpi := autMulEquivAutGalois_π F σ A.obj A.pt
    simpa [mulAction_def] using hpi
  rw [hfun]
  have hsmul : Continuous (fun σ : Aut F ↦ σ • A.pt) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  exact continuous_of_discreteTopology.comp hsmul

/-- **Profinite cofiltered inverse limit identification**: for any fiber functor
`F : C ⥤ FintypeCat.{u₂}` on a Galois category `C`, the topological automorphism group `Aut F`
is continuously and multiplicatively isomorphic to the profinite cofiltered inverse limit
`(AutGalois F)ᵐᵒᵖ = (lim_{A ∈ PointedGaloisObject F} Aut A)ᵐᵒᵖ` of finite discrete Galois
automorphism groups. -/
@[expose]
noncomputable def profiniteAutEquivAutGaloisOp
    (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F] :
    Aut F ≃ₜ* (AutGalois F)ᵐᵒᵖ where
  __ := autMulEquivAutGalois F
  continuous_toFun := continuous_autMulEquivAutGalois F
  continuous_invFun :=
    ((continuous_autMulEquivAutGalois F).homeoOfEquivCompactToT2
      (f := (autMulEquivAutGalois F).toEquiv)).symm.continuous

/-- Prop-level existence form of `profiniteAutEquivAutGaloisOp`: `Aut F` is continuously and
multiplicatively isomorphic to `(AutGalois F)ᵐᵒᵖ`. -/
theorem profiniteAut_from_galoisObjects_cofiltered
    (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F] :
    Nonempty (Aut F ≃ₜ* (AutGalois F)ᵐᵒᵖ) :=
  ⟨profiniteAutEquivAutGaloisOp F⟩

@[simp]
theorem profiniteAutEquivAutGaloisOp_apply
    (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F] (σ : Aut F) :
    profiniteAutEquivAutGaloisOp F σ = autMulEquivAutGalois F σ :=
  rfl

/-- Evaluating `profiniteAutEquivAutGaloisOp F σ` on the `A`-component recovers the action of
`σ` on the basepoint `A.pt`. -/
theorem profiniteAutEquivAutGaloisOp_pi
    (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F] (σ : Aut F) (A : C) [IsGalois A] (a : F.obj A) :
    F.map (AutGalois.π F ⟨A, a, inferInstance⟩
        (profiniteAutEquivAutGaloisOp F σ).unop).asIso.hom a =
      σ.asIso.hom.app A a :=
  autMulEquivAutGalois_π F σ A a

/-- Inverse evaluation of `profiniteAutEquivAutGaloisOp F` on a pointed Galois object. -/
@[simp]
theorem profiniteAutEquivAutGaloisOp_symm_app
    (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F] (x : AutGalois F) (A : C) [IsGalois A]
    (a : F.obj A) :
    ((profiniteAutEquivAutGaloisOp F).symm ⟨x⟩).asIso.hom.app A a =
      F.map (AutGalois.π F ⟨A, a, inferInstance⟩ x).asIso.hom a :=
  autMulEquivAutGalois_symm_app F x A a

/-- `profiniteAutEquivAutGaloisOp F` is a homeomorphism between compact totally disconnected
Hausdorff topological groups. -/
theorem profiniteAutEquivAutGaloisOp_isHomeomorph
    (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F] :
    IsHomeomorph (profiniteAutEquivAutGaloisOp F) :=
  (profiniteAutEquivAutGaloisOp F).toHomeomorph.isHomeomorph

/-- The kernel of the projection `σ ↦ AutGalois.π F A (profiniteAutEquivAutGaloisOp F σ).unop`
equals the point stabilizer `MulAction.stabilizer (Aut F) A.pt`. -/
theorem ker_pi_profiniteAut_eq_stabilizer (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F]
    (A : PointedGaloisObject F) (σ : Aut F) :
    AutGalois.π F A (profiniteAutEquivAutGaloisOp F σ).unop = 1 ↔
      σ ∈ MulAction.stabilizer (Aut F) A.pt := by
  cases A with
  | mk obj pt hG =>
    have : IsGalois obj := hG
    constructor
    · intro h
      have hpi := profiniteAutEquivAutGaloisOp_pi F σ obj pt
      rw [h] at hpi
      change σ • pt = pt
      rw [mulAction_def, ← hpi]
      simp
    · intro h
      apply (evaluationEquivOfIsGalois F obj pt).injective
      rw [evaluationEquivOfIsGalois_apply, evaluationEquivOfIsGalois_apply]
      have hpi := profiniteAutEquivAutGaloisOp_pi F σ obj pt
      rw [hpi]
      change σ • pt = _
      rw [h]
      simp

/-- The kernels of the projections onto finite discrete `Aut A.obj` over `PointedGaloisObject F`
form a neighborhood basis of `1` in `Aut F`. -/
theorem profiniteAut_nhds_one_hasBasis_ker_pi (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F] :
    (nhds (1 : Aut F)).HasBasis (fun _ : PointedGaloisObject F ↦ True)
      (fun A ↦ {σ : Aut F |
        AutGalois.π F A (profiniteAutEquivAutGaloisOp F σ).unop = 1}) := by
  convert nhds_one_has_basis_stabilizers F using 2 with A
  ext σ
  exact ker_pi_profiniteAut_eq_stabilizer F A σ

end ProfiniteInverseLimit

/-! ### 5. Equivalence with Finite Continuous `G`-Sets and Galois Correspondence -/

section CategoricalEquivalence

variable {C : Type u₁} [Category.{u₂, u₁} C] [GaloisCategory C]

/-- **Grothendieck's Main Equivalence Theorem**: every Galois category `C` with fiber functor
`F : C ⥤ FintypeCat.{w}` is equivalent to the category `ContAction FintypeCat.{w} (Aut F)` of
finite sets equipped with a continuous action of the profinite group `Aut F`. -/
@[expose]
noncomputable def finiteContinuousGSetsEquiv
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] :
    C ≌ ContAction FintypeCat.{w} (Aut F) :=
  (functorToContAction F).asEquivalence

/-- Prop-level existence form of Grothendieck's categorical equivalence `C ≌ ContAction
FintypeCat.{w} (Aut F)`. -/
theorem finiteContinuousGSets_categoricalEquiv
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] :
    Nonempty (C ≌ ContAction FintypeCat.{w} (Aut F)) :=
  ⟨finiteContinuousGSetsEquiv F⟩

/-- Forward functor of `finiteContinuousGSetsEquiv F`. -/
theorem finiteContinuousGSetsEquiv_functor
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] :
    (finiteContinuousGSetsEquiv F).functor = functorToContAction F :=
  rfl

@[simp]
theorem finiteContinuousGSetsEquiv_obj_V
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (X : C) :
    ((finiteContinuousGSetsEquiv F).functor.obj X).obj.V = F.obj X :=
  rfl

@[simp]
theorem finiteContinuousGSetsEquiv_map_hom
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {X Y : C} (f : X ⟶ Y) :
    ((finiteContinuousGSetsEquiv F).functor.map f).hom.hom = F.map f :=
  rfl

/-- Composing `finiteContinuousGSetsEquiv F` with the forgetful functor
`ContAction FintypeCat.{w} (Aut F) ⥤ FintypeCat.{w}` recovers `F` identically. -/
theorem finiteContinuousGSetsEquiv_comp_forget
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] :
    (finiteContinuousGSetsEquiv F).functor ⋙
      forget₂ (ContAction FintypeCat.{w} (Aut F)) FintypeCat.{w} = F :=
  rfl

/-- Transport of Grothendieck's equivalence to any profinite fundamental group `G` of `(C, F)`. -/
@[expose]
noncomputable def finiteContinuousGSetsEquivOfIsFundamentalGroup
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G] :
    C ≌ ContAction FintypeCat.{w} G :=
  (functorToContActionOfIsFundamentalGroup F G).asEquivalence

/-- Forward functor of `finiteContinuousGSetsEquivOfIsFundamentalGroup`. -/
theorem finiteContinuousGSetsEquivOfIsFundamentalGroup_functor
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G] :
    (finiteContinuousGSetsEquivOfIsFundamentalGroup F G).functor =
      functorToContActionOfIsFundamentalGroup F G :=
  rfl

/-- Pointed open-subgroup Galois correspondence: isomorphism classes of pointed connected
objects correspond order-isomorphically to open subgroups of `G`. -/
@[expose]
noncomputable def openSubgroupGaloisCorrespondence
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G] :
    ThinSkeleton (PointedConnectedObject F) ≃o OpenSubgroup G :=
  pointedGaloisCorrespondence F G

@[simp]
theorem openSubgroupGaloisCorrespondence_mk
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]
    (X : PointedConnectedObject F) :
    openSubgroupGaloisCorrespondence F G (ThinSkeleton.mk X) =
      openStabilizer F G X.obj X.pt :=
  pointedGaloisCorrespondence_mk F G X

/-- Normal Galois correspondence: isomorphism classes of Galois objects correspond
order-isomorphically to open normal subgroups of `G`. -/
@[expose]
noncomputable def openNormalSubgroupGaloisCorrespondence
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G] :
    ThinSkeleton (GaloisObject C) ≃o OpenNormalSubgroup G :=
  normalGaloisCorrespondence F G

@[simp]
theorem openNormalSubgroupGaloisCorrespondence_mk
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]
    (A : GaloisObject C) :
    openNormalSubgroupGaloisCorrespondence F G (ThinSkeleton.mk A) =
      galoisKernel F G A.obj :=
  normalGaloisCorrespondence_mk F G A

/-- For any Galois object `A` with fiber point `a`, the quotient `G ⧸ galoisKernel F G A` is
isomorphic to `(Aut A)ᵐᵒᵖ`. -/
@[expose]
noncomputable def galoisObjectQuotientAutOpEquiv
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]
    (A : C) [IsGalois A] (a : F.obj A) :
    (G ⧸ (galoisKernel F G A).toSubgroup) ≃* (Aut A)ᵐᵒᵖ :=
  quotientGaloisKernelMulEquivAutOp F G A a

/-- A connected object `X` is Galois iff the open stabilizer of a fiber point is normal in `G`. -/
theorem isGalois_iff_openStabilizer_normal
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (G : Type*) [Group G] [∀ Y, MulAction G (F.obj Y)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]
    {X : C} [PreGaloisCategory.IsConnected X] (x : F.obj X) :
    IsGalois X ↔ (openStabilizer F G X x).toSubgroup.Normal :=
  isGalois_iff_normal_openStabilizer F G x

end CategoricalEquivalence

/-! ### 6. Basepoint-Change Isomorphism Up to Inner Conjugation -/

section BasepointChange

variable {C : Type u₁} [Category.{u₂, u₁} C]

/-- Given a natural isomorphism `e : F₁ ≅ F₂` of functors to finite sets, conjugation along `e`
yields a continuous group isomorphism `Aut F₁ ≃ₜ* Aut F₂`. -/
noncomputable def basepointChangeAutEquiv {F₁ F₂ : C ⥤ FintypeCat.{w}} (e : F₁ ≅ F₂) :
    Aut F₁ ≃ₜ* Aut F₂ :=
  e.continuousConjAut

@[simp]
theorem basepointChangeAutEquiv_apply {F₁ F₂ : C ⥤ FintypeCat.{w}} (e : F₁ ≅ F₂)
    (σ : Aut F₁) :
    basepointChangeAutEquiv e σ = e.conjAut σ :=
  e.continuousConjAut_apply σ

@[simp]
theorem basepointChangeAutEquiv_symm_apply {F₁ F₂ : C ⥤ FintypeCat.{w}} (e : F₁ ≅ F₂)
    (τ : Aut F₂) :
    (basepointChangeAutEquiv e).symm τ = e.symm.conjAut τ :=
  e.continuousConjAut_symm_apply τ

/-- Explicit action of `basepointChangeAutEquiv e σ` on fibers. -/
theorem basepointChangeAutEquiv_hom_app_apply {F₁ F₂ : C ⥤ FintypeCat.{w}} (e : F₁ ≅ F₂)
    (σ : Aut F₁) (X : C) (x : F₂.obj X) :
    (basepointChangeAutEquiv e σ).asIso.hom.app X x =
      e.hom.app X (σ.asIso.hom.app X (e.inv.app X x)) := by
  simp [Iso.conjAut_apply]

/-- Identity basepoint change induces the identity topological group automorphism. -/
@[simp]
theorem basepointChangeAutEquiv_refl (F : C ⥤ FintypeCat.{w}) :
    basepointChangeAutEquiv (Iso.refl F) = ContinuousMulEquiv.refl (Aut F) := by
  ext σ X x
  simp

/-- Composition of basepoint-change isomorphisms corresponds to composition of induced
topological group isomorphisms. -/
theorem basepointChangeAutEquiv_trans {F₁ F₂ F₃ : C ⥤ FintypeCat.{w}}
    (e₁ : F₁ ≅ F₂) (e₂ : F₂ ≅ F₃) :
    basepointChangeAutEquiv (e₁ ≪≫ e₂) =
      (basepointChangeAutEquiv e₁).trans (basepointChangeAutEquiv e₂) := by
  ext σ X x
  simp

/-- Any two basepoint-change isomorphisms `e₁, e₂ : F₁ ≅ F₂` induce topological group
isomorphisms `Aut F₁ ≃ₜ* Aut F₂` differing by inner conjugation in `Aut F₂` by
`γ = Aut.of (e₁.symm ≪≫ e₂)`. -/
theorem basepointChangeAutEquiv_eq_conj_target {F₁ F₂ : C ⥤ FintypeCat.{w}}
    (e₁ e₂ : F₁ ≅ F₂) (σ : Aut F₁) :
    basepointChangeAutEquiv e₂ σ =
      MulAut.conj (Aut.of (e₁.symm ≪≫ e₂)) (basepointChangeAutEquiv e₁ σ) := by
  ext X x
  simp [MulAut.conj_apply]

/-- Any two basepoint-change isomorphisms `e₁, e₂ : F₁ ≅ F₂` induce topological group
isomorphisms `Aut F₁ ≃ₜ* Aut F₂` differing by inner conjugation in `Aut F₁` by
`δ = Aut.of (e₂ ≪≫ e₁.symm)`. -/
theorem basepointChangeAutEquiv_eq_conj_source {F₁ F₂ : C ⥤ FintypeCat.{w}}
    (e₁ e₂ : F₁ ≅ F₂) (σ : Aut F₁) :
    basepointChangeAutEquiv e₂ σ =
      basepointChangeAutEquiv e₁ (MulAut.conj (Aut.of (e₂ ≪≫ e₁.symm)) σ) := by
  have h1 := basepointChangeAutEquiv_eq_conj_target e₁ e₂ σ
  have h2 : basepointChangeAutEquiv e₁ (Aut.of (e₂ ≪≫ e₁.symm)) =
      Aut.of (e₁.symm ≪≫ e₂) := by
    ext X x
    simp
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, h2]
  exact h1

/-- **Basepoint-change uniqueness up to inner conjugation**: for any two natural isomorphisms
`e₁, e₂ : F₁ ≅ F₂` between fiber functors, the induced continuous group isomorphisms
`Aut F₁ ≃ₜ* Aut F₂` differ by an inner automorphism of `Aut F₂` (and equivalently by an inner
automorphism of `Aut F₁`). -/
theorem basepointChangeAutEquiv_unique_up_to_inner_aut {F₁ F₂ : C ⥤ FintypeCat.{w}}
    (e₁ e₂ : F₁ ≅ F₂) :
    (∃ γ : Aut F₂, ∀ σ : Aut F₁,
        basepointChangeAutEquiv e₂ σ = γ * basepointChangeAutEquiv e₁ σ * γ⁻¹) ∧
    (∃ δ : Aut F₁, ∀ σ : Aut F₁,
        basepointChangeAutEquiv e₂ σ = basepointChangeAutEquiv e₁ (δ * σ * δ⁻¹)) :=
  ⟨⟨Aut.of (e₁.symm ≪≫ e₂), fun σ ↦ basepointChangeAutEquiv_eq_conj_target e₁ e₂ σ⟩,
   ⟨Aut.of (e₂ ≪≫ e₁.symm), fun σ ↦ basepointChangeAutEquiv_eq_conj_source e₁ e₂ σ⟩⟩

variable [GaloisCategory C]

/-- Any two fiber functors on a Galois category are naturally isomorphic. -/
theorem nonempty_fiberFunctor_iso (F₁ F₂ : C ⥤ FintypeCat.{w})
    [FiberFunctor F₁] [FiberFunctor F₂] :
    Nonempty (F₁ ≅ F₂) :=
  FiberFunctor.nonempty_iso F₁ F₂

/-- Every natural transformation between fiber functors on a Galois category is a natural
isomorphism. -/
theorem isIso_natTrans_of_fiberFunctor {F₁ F₂ : C ⥤ FintypeCat.{w}}
    [FiberFunctor F₁] [FiberFunctor F₂] (η : F₁ ⟶ F₂) :
    IsIso η :=
  FiberFunctor.isIso η

/-- Any two fiber functors on a Galois category have continuously isomorphic profinite
automorphism groups. -/
theorem nonempty_aut_continuousMulEquiv (F₁ F₂ : C ⥤ FintypeCat.{w})
    [FiberFunctor F₁] [FiberFunctor F₂] :
    Nonempty (Aut F₁ ≃ₜ* Aut F₂) := by
  obtain ⟨e⟩ := nonempty_fiberFunctor_iso F₁ F₂
  exact ⟨basepointChangeAutEquiv e⟩

end BasepointChange

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `Action FintypeCat.{0} (Equiv.Perm (Fin 3))` with its forgetful functor is
a `FiniteGaloisFiberSystem`. -/
theorem finiteGaloisFiberSystem_actionPermThree :
    FiniteGaloisFiberSystem (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))) :=
  FiniteGaloisFiberSystem.of_fiberFunctor (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3)))

/-- `stdPermThreeAction` is connected, non-Galois, of degree `3`, with trivial automorphism group
of cardinality `1`. -/
theorem stdPermThreeAction_connected_nonGalois_witness :
    PreGaloisCategory.IsConnected stdPermThreeAction ∧
      ¬ IsGalois stdPermThreeAction ∧
      GaloisCategory.degree stdPermThreeAction = 3 ∧
      Nat.card (Aut stdPermThreeAction) = 1 :=
  ⟨inferInstance, not_isGalois_stdPermThreeAction,
    degree_stdPermThreeAction, card_aut_stdPermThreeAction⟩

/-- `regPermThreeAction` is Galois of degree `6`, with `Nat.card (Aut regPermThreeAction) = 6`,
and forms the Galois closure of `stdPermThreeAction`. -/
theorem regPermThreeAction_galois_closure_witness :
    IsGalois regPermThreeAction ∧
      GaloisCategory.degree regPermThreeAction = 6 ∧
      Nat.card (Aut regPermThreeAction) = 6 ∧
      IsGaloisClosure regToStdPermThreeHom :=
  ⟨inferInstance, degree_regPermThreeAction,
    by rw [card_aut_eq_degree_of_isGalois, degree_regPermThreeAction],
    isGaloisClosure_regToStdPermThreeHom⟩

/-- `trivTwoPermThreeAction` is disconnected of degree `2` and splits explicitly as the binary
coproduct `⊤ ⨿ ⊤` of two terminal objects. -/
theorem trivTwoPermThreeAction_coprod_top_iso :
    ¬ PreGaloisCategory.IsConnected trivTwoPermThreeAction ∧
      GaloisCategory.degree trivTwoPermThreeAction = 2 ∧
      Nonempty ((⊤_ Action FintypeCat.{0} (Equiv.Perm (Fin 3))) ⨿
        (⊤_ Action FintypeCat.{0} (Equiv.Perm (Fin 3))) ≅ trivTwoPermThreeAction) := by
  refine ⟨not_isConnected_trivTwoPermThreeAction, degree_trivTwoPermThreeAction, ?_⟩
  let C := Action FintypeCat.{0} (Equiv.Perm (Fin 3))
  let F := Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))
  let f₀ : (⊤_ C) ⟶ trivTwoPermThreeAction :=
    { hom := FintypeCat.homMk (fun _ ↦ (0 : Fin 2))
      comm := fun _ ↦ rfl }
  let f₁ : (⊤_ C) ⟶ trivTwoPermThreeAction :=
    { hom := FintypeCat.homMk (fun _ ↦ (1 : Fin 2))
      comm := fun _ ↦ rfl }
  let φ : (⊤_ C) ⨿ (⊤_ C) ⟶ trivTwoPermThreeAction := coprod.desc f₀ f₁
  have hsurj : Function.Surjective (F.map φ) := by
    intro x
    change Fin 2 at x
    fin_cases x
    · obtain ⟨t⟩ := nonempty_fiber_of_isConnected F (⊤_ C)
      refine ⟨F.map coprod.inl t, ?_⟩
      have h : F.map (coprod.inl ≫ φ) t = F.map f₀ t :=
        congr($(F.congr_map (coprod.inl_desc f₀ f₁)) t)
      rw [Functor.map_comp, FintypeCat.comp_apply] at h
      exact h
    · obtain ⟨t⟩ := nonempty_fiber_of_isConnected F (⊤_ C)
      refine ⟨F.map coprod.inr t, ?_⟩
      have h : F.map (coprod.inr ≫ φ) t = F.map f₁ t :=
        congr($(F.congr_map (coprod.inr_desc f₀ f₁)) t)
      rw [Functor.map_comp, FintypeCat.comp_apply] at h
      exact h
  have : Epi φ := (FiberFunctor.epi_iff_surjective F φ).mpr hsurj
  have : IsIso φ := (isIso_iff_degree_eq_of_epi φ).mpr (by
    rw [degree_coprod, degree_top, degree_trivTwoPermThreeAction])
  exact ⟨asIso φ⟩

/-- Comprehensive non-vacuity witness on `Action FintypeCat.{0} (Equiv.Perm (Fin 3))` combining
`FiniteGaloisFiberSystem`, `profiniteAut_from_galoisObjects_cofiltered`,
`finiteContinuousGSets_categoricalEquiv`, connected/non-Galois, Galois-closure, and
disconnected-splitting objects. -/
theorem exists_nontrivial_finiteGaloisFiberSystem_witness :
    let F := Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))
    FiniteGaloisFiberSystem F ∧
      Nontrivial (Aut F) ∧
      Nonempty (Aut F ≃ₜ* (AutGalois F)ᵐᵒᵖ) ∧
      Nonempty (Action FintypeCat.{0} (Equiv.Perm (Fin 3)) ≌
        ContAction FintypeCat.{0} (Aut F)) ∧
      PreGaloisCategory.IsConnected stdPermThreeAction ∧ ¬ IsGalois stdPermThreeAction ∧
      IsGalois regPermThreeAction ∧ IsGaloisClosure regToStdPermThreeHom ∧
      ¬ PreGaloisCategory.IsConnected trivTwoPermThreeAction := by
  let F := Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))
  have hnt : Nontrivial (Aut F) := by
    let g : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    let σ : Aut F := Aut.of (NatIso.ofComponents
      (fun X ↦
        { hom := (X.ρ g).asHom
          inv := (X.ρ g⁻¹).asHom
          hom_inv_id := by
            change (X.ρ g⁻¹ * X.ρ g).asHom = 𝟙 X.V
            rw [← map_mul, inv_mul_cancel, map_one]
            rfl
          inv_hom_id := by
            change (X.ρ g * X.ρ g⁻¹).asHom = 𝟙 X.V
            rw [← map_mul, mul_inv_cancel, map_one]
            rfl })
      (fun {X Y} f ↦ (f.comm g).symm))
    refine ⟨⟨σ, 1, ?_⟩⟩
    intro h
    have h0 : σ.asIso.hom.app stdPermThreeAction (0 : Fin 3) =
        (1 : Aut F).asIso.hom.app stdPermThreeAction (0 : Fin 3) := by
      rw [h]
    change (Equiv.swap (0 : Fin 3) 1) 0 = 0 at h0
    simp at h0
  exact ⟨finiteGaloisFiberSystem_actionPermThree, hnt,
    profiniteAut_from_galoisObjects_cofiltered F,
    finiteContinuousGSets_categoricalEquiv F,
    inferInstance, not_isGalois_stdPermThreeAction,
    inferInstance, isGaloisClosure_regToStdPermThreeHom,
    not_isConnected_trivTwoPermThreeAction⟩

/-- Negative sharpness witness (functor conservativity): the constant functor to `PUnit` on the
Galois category `Action FintypeCat.{0} (Equiv.Perm (Fin 3))` is NOT a `FiniteGaloisFiberSystem`
because it fails to reflect isomorphisms. -/
theorem not_finiteGaloisFiberSystem_constPUnit :
    ¬ FiniteGaloisFiberSystem
        ((Functor.const (Action FintypeCat.{0} (Equiv.Perm (Fin 3)))).obj
          (FintypeCat.of PUnit.{1})) := by
  intro h
  let G := (Functor.const (Action FintypeCat.{0} (Equiv.Perm (Fin 3)))).obj
    (FintypeCat.of PUnit.{1})
  have : G.ReflectsIsomorphisms := h.reflectsIsos
  let p : trivTwoPermThreeAction ⟶ ⊤_ Action FintypeCat.{0} (Equiv.Perm (Fin 3)) :=
    terminal.from trivTwoPermThreeAction
  have : IsIso (G.map p) := by
    change IsIso (𝟙 (FintypeCat.of PUnit.{1}))
    infer_instance
  have : IsIso p := isIso_of_reflects_iso p G
  have hdeg := degree_congr (asIso p)
  rw [degree_trivTwoPermThreeAction, degree_top] at hdeg
  omega

/-- Negative sharpness witness (category axioms): the discrete category on `Fin 2` has no
terminal object, so NO functor `F : Discrete (Fin 2) ⥤ FintypeCat.{0}` can satisfy
`FiniteGaloisFiberSystem F`. -/
theorem not_finiteGaloisFiberSystem_discreteFinTwo (F : Discrete (Fin 2) ⥤ FintypeCat.{0}) :
    ¬ FiniteGaloisFiberSystem F := by
  intro h
  have : HasFiniteLimits (Discrete (Fin 2)) := h.hasFiniteLimits
  let T : Discrete (Fin 2) := ⊤_ Discrete (Fin 2)
  have h0 : (0 : Fin 2) = T.as :=
    Discrete.eq_of_hom (terminal.from (Discrete.mk (0 : Fin 2)))
  have h1 : (1 : Fin 2) = T.as :=
    Discrete.eq_of_hom (terminal.from (Discrete.mk (1 : Fin 2)))
  have h01 : (0 : Fin 2) = 1 := h0.trans h1.symm
  exact absurd h01 (by decide)

end Witnesses

end CategoryTheory.GaloisFractionJoyal
