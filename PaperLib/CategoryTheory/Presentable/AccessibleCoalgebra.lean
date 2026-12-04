module

public import Mathlib.CategoryTheory.Monad.Products
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Accessible and Locally Presentable Categories of Comonad Coalgebras

Develops the accessibility and local presentability theory of Eilenberg–Moore coalgebras of
accessible comonads under standard Lean axioms, together with the special adjoint functor theorem
for cocontinuous functors out of locally presentable categories:

1. **Cocomplete accessible categories and cocontinuous left adjoints**: Any `κ`-accessible category
   admitting `{w, w}`-small colimits is locally `κ`-presentable, and any `{w, w}`-colimit-preserving
   functor out of a locally presentable category into a locally `w`-small category admits a right
   adjoint
   (`PaperLib.CategoryTheory.Functor.isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable`).
2. **Colimit creation and accessibility for `Comonad.forget`**: For any comonad `G` on `C`,
   `G.Coalgebra` inherits colimits and `κ`-filtered colimits from `C`, and `G.forget` is
   `κ`-accessible (in fact colimit-preserving).
3. **Constructive accessibility and local presentability of coalgebras**: We prove unconditionally
   under standard Lean axioms that `G.Coalgebra` is locally `u`-presentable (and `u`-accessible) for
   every accessible comonad on `Type u`, as well as for `Comonad.id` and `Comonad.prodComonad`, and
   verify sharpness via the partition comonad on `Type u` whose endofunctor fails accessibility and
   whose category of coalgebras fails to be accessible.

## Main definitions

- `PaperLib.CategoryTheory.Comonad.partitionComonad`: the partition comonad on `Type u` sending
  `X` to pointed subsets `{(S, a) | a ∈ S ⊆ X}`.

## Main results

- `isCardinalLocallyPresentable_of_isCardinalAccessibleCategory_of_hasColimitsOfSize` and
  `isLocallyPresentable_of_isAccessibleCategory_of_hasColimitsOfSize`
  (in `PaperLib.CategoryTheory`): a cocomplete accessible category is locally presentable.
- `PaperLib.CategoryTheory.Functor.isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable`:
  every `{w, w}`-colimit-preserving functor from a locally `w`-presentable category to a locally
  `w`-small category is a left adjoint.
- `PaperLib.CategoryTheory.Comonad.hasColimitsOfSize_coalgebra`,
  `PaperLib.CategoryTheory.Comonad.hasCardinalFilteredColimits_coalgebra`,
  `PaperLib.CategoryTheory.Comonad.isCardinalAccessible_forget`,
  `PaperLib.CategoryTheory.Comonad.isAccessible_forget`: cocompleteness and forgetful accessibility
  for Eilenberg–Moore categories of coalgebras.
- `PaperLib.CategoryTheory.Comonad.isLocallyPresentable_coalgebra_types`,
  `PaperLib.CategoryTheory.Comonad.isAccessibleCategory_coalgebra_types`,
  `PaperLib.CategoryTheory.Comonad.isAccessibleCategory_id_coalgebra`,
  `PaperLib.CategoryTheory.Comonad.isLocallyPresentable_id_coalgebra`,
  `PaperLib.CategoryTheory.Comonad.isAccessibleCategory_prodComonad_coalgebra`: constructive
  accessibility and local presentability theorems for coalgebras.
- `PaperLib.CategoryTheory.Comonad.not_isAccessible_partitionComonad`,
  `PaperLib.CategoryTheory.Comonad.not_isAccessibleCategory_partitionComonad_coalgebra`: sharpness
  witnesses showing that accessibility of the comonad is necessary.

## References

- P. Gabriel and F. Ulmer, *Lokal präsentierbare Kategorien*, Lecture Notes in Mathematics **221**,
  Springer-Verlag, Berlin, 1971, `doi:10.1007/bfb0059396`.
- M. Makkai and R. Paré, *Accessible Categories: The Foundations of Categorical Model Theory*,
  Contemporary Mathematics **104**, American Mathematical Society, 1989, `doi:10.1090/conm/104`.
- J. Adámek and J. Rosický, *Locally presentable and accessible categories*, London Mathematical
  Society Lecture Note Series **189**, Cambridge University Press, 1994,
  `doi:10.1017/cbo9780511600579`, `ISBN 0-521-42261-2`.
- L. Positselski, *The categories of corings and coalgebras over a ring are locally countably
  presentable*, Acta Mathematica Hungarica (2025), `doi:10.1007/s10474-025-01538-y`.
-/

public section

open CategoryTheory Limits Opposite ConcreteCategory Comonad

namespace PaperLib.CategoryTheory

universe w w' v v' u u'

section AccessibleAndLeftAdjoint

/-- Any `κ`-accessible category having all `{w, w}`-small colimits is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable_of_isCardinalAccessibleCategory_of_hasColimitsOfSize
    (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} C κ] [HasColimitsOfSize.{w, w} C] :
    IsCardinalLocallyPresentable.{w} C κ where

/-- Any `w`-accessible category having all `{w, w}`-small colimits is locally `w`-presentable. -/
theorem isLocallyPresentable_of_isAccessibleCategory_of_hasColimitsOfSize
    (C : Type u) [Category.{v} C] [IsAccessibleCategory.{w} C] [HasColimitsOfSize.{w, w} C] :
    IsLocallyPresentable.{w} C := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  exact ⟨κ, inferInstance,
    isCardinalLocallyPresentable_of_isCardinalAccessibleCategory_of_hasColimitsOfSize C κ⟩

/-- Every `{w, w}`-small-colimit-preserving functor from a locally `w`-presentable category `C` to
a locally `w`-small category `D` admits a right adjoint. -/
theorem Functor.isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [LocallySmall.{w} D]
    (F : C ⥤ D) [PreservesColimitsOfSize.{w, w} F] :
    F.IsLeftAdjoint := by
  -- Step 1: Set up the dense presheaf adjunction `L ⊣ R` and Kan-extension adjunction `L ⋙ F ⊣ H`.
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let A := SmallModel.{w} (isCardinalPresentable.{w} C κ).FullSubcategory
  let e := equivSmallModel.{w} (isCardinalPresentable.{w} C κ).FullSubcategory
  let J : A ⥤ C := e.inverse ⋙ (isCardinalPresentable.{w} C κ).ι
  have : J.IsDense := inferInstance
  let R : C ⥤ (Aᵒᵖ ⥤ Type w) := Presheaf.restrictedShrinkYoneda.{w} J
  let L : (Aᵒᵖ ⥤ Type w) ⥤ C := shrinkYoneda.{w}.leftKanExtension J
  let adj : L ⊣ R :=
    Presheaf.restrictedShrinkYonedaAdjunction.{w} (shrinkYoneda.{w}.leftKanExtensionUnit J)
  have : R.Full := inferInstance
  have : R.Faithful := inferInstance
  have : IsIso adj.counit := inferInstance
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : PreservesColimitsOfSize.{w, w} (L ⋙ F) := inferInstance
  let α₀ : J ⟶ shrinkYoneda.{w} ⋙ L := shrinkYoneda.{w}.leftKanExtensionUnit J
  have : IsIso α₀ := inferInstance
  let α : (J ⋙ F) ⟶ shrinkYoneda.{w} ⋙ (L ⋙ F) := Functor.whiskerRight α₀ F
  have : IsIso α := inferInstance
  have (P : Aᵒᵖ ⥤ Type w) :
      PreservesColimit ((Functor.Elements.π P).leftOp ⋙ shrinkYoneda.{w}) (L ⋙ F) :=
    inferInstance
  let hpt : (Functor.LeftExtension.mk (L ⋙ F) α).IsPointwiseLeftKanExtension :=
    Presheaf.isPointwiseLeftKanExtensionAlongShrinkYoneda α
  have : shrinkYoneda.{w}.HasPointwiseLeftKanExtension (J ⋙ F) :=
    fun P ↦ ⟨⟨_, hpt P⟩⟩
  have : (L ⋙ F).IsLeftKanExtension α := hpt.isLeftKanExtension
  let H : D ⥤ (Aᵒᵖ ⥤ Type w) := Presheaf.restrictedShrinkYoneda.{w} (J ⋙ F)
  let adjF : (L ⋙ F) ⊣ H := Presheaf.restrictedShrinkYonedaAdjunction.{w} α
  -- Step 2: Show `adj.unit.app (H.obj d)` is an isomorphism for every `d : D`.
  have hLη : ∀ P : Aᵒᵖ ⥤ Type w, IsIso (L.map (adj.unit.app P)) := fun P ↦ by
    have : IsIso (adj.counit.app (L.obj P)) := inferInstance
    exact IsIso.of_isIso_comp_right (L.map (adj.unit.app P)) (adj.counit.app (L.obj P))
  have hη_iso : ∀ d : D, IsIso (adj.unit.app (H.obj d)) := fun d ↦ by
    have hLη_H : IsIso (L.map (adj.unit.app (H.obj d))) := hLη (H.obj d)
    have hFLη_H : IsIso (F.map (L.map (adj.unit.app (H.obj d)))) := Functor.map_isIso F _
    have hLFη_H : IsIso ((L ⋙ F).map (adj.unit.app (H.obj d))) := hFLη_H
    let u : H.obj d ⟶ R.obj (L.obj (H.obj d)) := adj.unit.app (H.obj d)
    let r : R.obj (L.obj (H.obj d)) ⟶ H.obj d :=
      adjF.homEquiv _ d (CategoryTheory.inv ((L ⋙ F).map u) ≫
        (adjF.homEquiv _ d).symm (𝟙 (H.obj d)))
    have hr : u ≫ r = 𝟙 (H.obj d) := by
      dsimp [r]
      rw [← adjF.homEquiv_naturality_left, Functor.comp_map, IsIso.hom_inv_id_assoc,
        Equiv.apply_symm_apply]
    have hrl : r ≫ u = 𝟙 (R.obj (L.obj (H.obj d))) := by
      apply (adj.homEquiv _ (L.obj (H.obj d))).symm.injective
      rw [← cancel_epi (L.map u), ← adj.homEquiv_naturality_left_symm,
        ← adj.homEquiv_naturality_left_symm, ← Category.assoc, hr, Category.id_comp,
        Category.comp_id]
    exact ⟨⟨r, hr, hrl⟩⟩
  -- Step 3: Build `F ⊣ H ⋙ L` from `adj` and `adjF`.
  let G : D ⥤ C := H ⋙ L
  let hEquiv (c : C) (d : D) : (F.obj c ⟶ d) ≃ (c ⟶ G.obj d) :=
    { toFun := fun f ↦
        CategoryTheory.inv (adj.counit.app c) ≫
          L.map (adjF.homEquiv (R.obj c) d (F.map (adj.counit.app c) ≫ f))
      invFun := fun k ↦
        have : IsIso (adj.unit.app (H.obj d)) := hη_iso d
        F.map (CategoryTheory.inv (adj.counit.app c)) ≫
          (adjF.homEquiv (R.obj c) d).symm
            (R.map k ≫ CategoryTheory.inv (adj.unit.app (H.obj d)))
      left_inv := fun f ↦ by
        have : IsIso (adj.unit.app (H.obj d)) := hη_iso d
        dsimp
        set g1 := adjF.homEquiv (R.obj c) d (F.map (adj.counit.app c) ≫ f)
        have hnat : R.map (CategoryTheory.inv (adj.counit.app c)) = adj.unit.app (R.obj c) := by
          rw [R.map_inv]
          exact IsIso.inv_eq_of_inv_hom_id (adj.right_triangle_components c)
        rw [R.map_comp, Category.assoc, hnat, ← Functor.comp_map, ← Category.assoc,
          ← adj.unit.naturality g1, Functor.id_map, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id]
        dsimp [g1]
        rw [Equiv.symm_apply_apply, ← F.map_comp_assoc, IsIso.inv_hom_id, F.map_id,
          Category.id_comp]
      right_inv := fun k ↦ by
        have : IsIso (adj.unit.app (H.obj d)) := hη_iso d
        dsimp
        rw [← F.map_comp_assoc, IsIso.hom_inv_id, F.map_id, Category.id_comp,
          Equiv.apply_symm_apply]
        have : IsIso (L.map (adj.unit.app (H.obj d))) := hLη (H.obj d)
        have hinv : L.map (CategoryTheory.inv (adj.unit.app (H.obj d))) =
            adj.counit.app (L.obj (H.obj d)) := by
          rw [L.map_inv]
          exact IsIso.inv_eq_of_hom_inv_id (adj.left_triangle_components (H.obj d))
        have hnat_counit := adj.counit.naturality k
        dsimp [G] at hnat_counit
        rw [L.map_comp, hinv, hnat_counit, IsIso.inv_hom_id_assoc] }
  refine ⟨G, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := hEquiv
      homEquiv_naturality_left_symm := fun {c' c d} u k ↦ by
        have : IsIso (adj.unit.app (H.obj d)) := hη_iso d
        dsimp [hEquiv, G]
        have hinv : F.map (CategoryTheory.inv (adj.counit.app c')) ≫ F.map (L.map (R.map u)) =
            F.map u ≫ F.map (CategoryTheory.inv (adj.counit.app c)) := by
          rw [← F.map_comp, ← F.map_comp]
          congr 1
          have hcou := adj.counit.naturality u
          rw [Functor.id_map] at hcou
          rw [IsIso.inv_comp_eq, ← Functor.comp_map, ← Category.assoc, ← hcou, Category.assoc,
            IsIso.hom_inv_id, Category.comp_id]
        rw [R.map_comp, Category.assoc, adjF.homEquiv_naturality_left_symm, Functor.comp_map,
          ← reassoc_of% hinv]
      homEquiv_naturality_right := fun {c d d'} f v ↦ by
        dsimp [hEquiv, G]
        rw [← Category.assoc, adjF.homEquiv_naturality_right, L.map_comp, Category.assoc] }⟩⟩

end AccessibleAndLeftAdjoint

section CocompletenessAndForget

/-- If `C` has `{w, w'}`-small colimits, then `G.Coalgebra` has `{w, w'}`-small colimits for any
comonad `G` on `C`. -/
theorem Comonad.hasColimitsOfSize_coalgebra {C : Type u} [Category.{v} C] (G : Comonad C)
    [HasColimitsOfSize.{w', w} C] :
    HasColimitsOfSize.{w', w} G.Coalgebra where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun D ↦ hasColimit_of_comp_forget_hasColimit D }

/-- If `C` has `κ`-filtered colimits, then `G.Coalgebra` has `κ`-filtered colimits for any
comonad `G` on `C`. -/
theorem Comonad.hasCardinalFilteredColimits_coalgebra {C : Type u} [Category.{v} C] (G : Comonad C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasCardinalFilteredColimits.{w} C κ] :
    HasCardinalFilteredColimits.{w} G.Coalgebra κ where
  hasColimitsOfShape' J _ _ :=
    { has_colimit := fun D ↦ by
        have := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
        exact hasColimit_of_comp_forget_hasColimit D }

/-- The Eilenberg–Moore forgetful functor `G.forget : G.Coalgebra ⥤ C` is `κ`-accessible for every
regular cardinal `κ` (as it is a left adjoint and preserves all colimits). -/
theorem Comonad.isCardinalAccessible_forget {C : Type u} [Category.{v} C] (G : Comonad C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    G.forget.IsCardinalAccessible κ where
  preservesColimitOfShape _ _ _ := inferInstance

/-- The Eilenberg–Moore forgetful functor `G.forget : G.Coalgebra ⥤ C` is `w`-accessible. -/
theorem Comonad.isAccessible_forget {C : Type u} [Category.{v} C] (G : Comonad C) :
    G.forget.IsAccessible.{w} :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  ⟨Cardinal.aleph0.{w}, inferInstance, Comonad.isCardinalAccessible_forget G _⟩

end CocompletenessAndForget

section ConstructiveTypesAndBaseCases

private structure Subcoalg {G : Comonad (Type u)} (X : G.Coalgebra) where
  carrier : Set X.A
  closed : ∀ x ∈ carrier, ∃ y : G.obj carrier,
    G.map (TypeCat.ofHom (Subtype.val : carrier → X.A)) y = X.a x

private lemma Subcoalg.ext {G : Comonad (Type u)} {X : G.Coalgebra}
    {S₁ S₂ : Subcoalg X} (h : S₁.carrier = S₂.carrier) : S₁ = S₂ := by
  cases S₁
  cases S₂
  cases h
  rfl

private noncomputable def Subcoalg.structMap {G : Comonad (Type u)} {X : G.Coalgebra}
    (S : Subcoalg X) : (S.carrier : Type u) ⟶ G.obj S.carrier :=
  TypeCat.ofHom fun x ↦ (S.closed x.1 x.2).choose

private lemma Subcoalg.incl_h {G : Comonad (Type u)} {X : G.Coalgebra} (S : Subcoalg X) :
    S.structMap ≫ G.map (TypeCat.ofHom Subtype.val) =
      (TypeCat.ofHom Subtype.val : (S.carrier : Type u) ⟶ X.A) ≫ X.a := by
  ext x
  exact (S.closed x.1 x.2).choose_spec

private noncomputable def Subcoalg.splitMono_incl {G : Comonad (Type u)} {X : G.Coalgebra}
    (S : Subcoalg X) (hne : S.carrier.Nonempty) :
    SplitMono (TypeCat.ofHom (Subtype.val : S.carrier → X.A)) :=
  have : Nonempty S.carrier := ⟨⟨hne.some, hne.some_mem⟩⟩
  { retraction := TypeCat.ofHom (Function.invFun Subtype.val)
    id := ConcreteCategory.hom_ext _ _ fun x ↦
      Function.leftInverse_invFun Subtype.val_injective x }

private noncomputable def Subcoalg.toCoalgebra {G : Comonad (Type u)} {X : G.Coalgebra}
    (S : Subcoalg X) : G.Coalgebra where
  A := S.carrier
  a := S.structMap
  counit := by
    let ι : (S.carrier : Type u) ⟶ X.A := TypeCat.ofHom Subtype.val
    have : Mono ι := (CategoryTheory.mono_iff_injective ι).2 Subtype.val_injective
    have hβ : S.structMap ≫ G.map ι = ι ≫ X.a := Subcoalg.incl_h S
    rw [← cancel_mono ι, Category.assoc, ← Comonad.counit_naturality (Type u) G ι,
      reassoc_of% hβ, X.counit, Category.comp_id, Category.id_comp]
  coassoc := by
    by_cases hne : S.carrier.Nonempty
    · let ι : (S.carrier : Type u) ⟶ X.A := TypeCat.ofHom Subtype.val
      have : IsSplitMono ι := ⟨⟨S.splitMono_incl hne⟩⟩
      have : Mono (G.map (G.map ι)) := inferInstance
      have hβ : S.structMap ≫ G.map ι = ι ≫ X.a := Subcoalg.incl_h S
      rw [← cancel_mono (G.map (G.map ι)), Category.assoc,
        ← Comonad.delta_naturality (Type u) G ι, reassoc_of% hβ, X.coassoc, Category.assoc,
        ← G.map_comp, hβ, G.map_comp, reassoc_of% hβ]
    · ext x
      exact False.elim (hne ⟨x.1, x.2⟩)

private noncomputable def Subcoalg.incl {G : Comonad (Type u)} {X : G.Coalgebra}
    (S : Subcoalg X) : S.toCoalgebra ⟶ X where
  f := TypeCat.ofHom Subtype.val
  h := Subcoalg.incl_h S

private noncomputable def Subcoalg.homLE {G : Comonad (Type u)} {X : G.Coalgebra}
    {S₁ S₂ : Subcoalg X} (h : S₁.carrier ⊆ S₂.carrier) :
    S₁.toCoalgebra ⟶ S₂.toCoalgebra where
  f := TypeCat.ofHom (Set.inclusion h)
  h := by
    by_cases hne1 : S₁.carrier.Nonempty
    · let ι₂ : (S₂.carrier : Type u) ⟶ X.A := TypeCat.ofHom Subtype.val
      have : IsSplitMono ι₂ := ⟨⟨S₂.splitMono_incl (hne1.mono h)⟩⟩
      have : Mono (G.map ι₂) := inferInstance
      dsimp [Subcoalg.toCoalgebra]
      rw [← cancel_mono (G.map ι₂), Category.assoc, ← G.map_comp]
      have hincl : (TypeCat.ofHom (Set.inclusion h) :
          (S₁.carrier : Type u) ⟶ S₂.carrier) ≫ ι₂ = TypeCat.ofHom Subtype.val := rfl
      rw [hincl, Subcoalg.incl_h S₁, ← hincl, Category.assoc, ← Subcoalg.incl_h S₂,
        ← Category.assoc]
    · ext x
      exact False.elim (hne1 ⟨x.1, x.2⟩)

private structure SmallSubcoalg {G : Comonad (Type u)} (X : G.Coalgebra)
    (κ : Cardinal.{u}) where
  sub : Subcoalg X
  lt : HasCardinalLT sub.carrier κ

private instance {G : Comonad (Type u)} (X : G.Coalgebra) (κ : Cardinal.{u}) :
    Preorder (SmallSubcoalg X κ) where
  le S₁ S₂ := S₁.sub.carrier ⊆ S₂.sub.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2

private lemma isCardinalFiltered_smallSubcoalg {G : Comonad (Type u)} (X : G.Coalgebra)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalFiltered (SmallSubcoalg X κ) κ :=
  isCardinalFiltered_preorder (SmallSubcoalg X κ) κ fun {K} s hK ↦ by
    have hK' : HasCardinalLT K κ := (hasCardinalLT_iff_cardinal_mk_lt K κ).2 hK
    have hlt : HasCardinalLT (⋃ k : K, (s k).sub.carrier : Set X.A) κ :=
      hasCardinalLT_iUnion (fun k ↦ (s k).sub.carrier) hK' fun k ↦ (s k).lt
    let U : Subcoalg X :=
      { carrier := ⋃ k : K, (s k).sub.carrier
        closed := fun x hx ↦ by
          obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
          obtain ⟨y, hy⟩ := (s k).sub.closed x hk
          refine ⟨G.map (TypeCat.ofHom (Set.inclusion (Set.subset_iUnion _ k))) y, ?_⟩
          rw [← ConcreteCategory.comp_apply, ← G.map_comp]
          exact hy }
    exact ⟨⟨U, hlt⟩, fun k ↦ Set.subset_iUnion (fun i ↦ (s i).sub.carrier) k⟩

private noncomputable def subcoalgClosure {G : Comonad (Type u)} (X : G.Coalgebra)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ0 : Cardinal.aleph0.{u} < κ)
    [(G : Type u ⥤ Type u).IsCardinalAccessible κ]
    (A : Set X.A) (hA : HasCardinalLT A κ) : SmallSubcoalg X κ := by
  have : Small.{u} (HasCardinalLT.Set X.A κ) := inferInstance
  have : LocallySmall.{u} (HasCardinalLT.Set X.A κ) := inferInstance
  have : EssentiallySmall.{u} (HasCardinalLT.Set X.A κ) := inferInstance
  have := (G : Type u ⥤ Type u).preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall
    κ (HasCardinalLT.Set X.A κ)
  have hcol : IsColimit ((G : Type u ⥤ Type u).mapCocone (HasCardinalLT.Set.cocone X.A κ)) :=
    isColimitOfPreserves (G : Type u ⥤ Type u)
      (HasCardinalLT.Set.isColimitCocone X.A κ (Cardinal.IsRegular.aleph0_le Fact.out))
  have hex : ∀ x : X.A, ∃ (T : HasCardinalLT.Set X.A κ) (y : G.obj T.1),
      G.map (TypeCat.ofHom (Subtype.val : T.1 → X.A)) y = X.a x := fun x ↦ by
    obtain ⟨T, y, hy⟩ := Types.jointly_surjective_of_isColimit hcol (X.a x)
    exact ⟨T, y, hy⟩
  let T : X.A → HasCardinalLT.Set X.A κ := fun x ↦ (hex x).choose
  let step : Set X.A → Set X.A := fun S ↦ S ∪ ⋃ x : S, (T x.1).1
  let iter : ℕ → Set X.A := Nat.rec A fun _ S ↦ step S
  have hiter_lt : ∀ n : ℕ, HasCardinalLT ↥(iter n) κ := fun n ↦ by
    induction n with
    | zero => exact hA
    | succ n ih =>
      refine hasCardinalLT_union (Cardinal.IsRegular.aleph0_le Fact.out) ih ?_
      exact hasCardinalLT_iUnion (fun x : iter n ↦ (T x.1).1) ih fun x ↦ (T x.1).2
  have hnat_lt : HasCardinalLT ℕ κ := by
    simpa [HasCardinalLT, Cardinal.mk_nat] using hκ0
  have hU_lt : HasCardinalLT ↥(⋃ n : ℕ, iter n : Set X.A) κ :=
    hasCardinalLT_iUnion iter hnat_lt hiter_lt
  have hU_closed : ∀ x ∈ (⋃ n : ℕ, iter n : Set X.A), ∃ y : G.obj (⋃ n : ℕ, iter n : Set X.A),
      G.map (TypeCat.ofHom (Subtype.val : (⋃ n : ℕ, iter n : Set X.A) → X.A)) y = X.a x := by
    intro x hx
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 hx
    have hsub : (T x).1 ⊆ ⋃ m : ℕ, iter m := by
      intro z hz
      refine Set.mem_iUnion.2 ⟨n + 1, Or.inr ?_⟩
      exact Set.mem_iUnion.2 ⟨⟨x, hxn⟩, hz⟩
    let y0 : G.obj (T x).1 := (hex x).choose_spec.choose
    have hy0 : G.map (TypeCat.ofHom (Subtype.val : (T x).1 → X.A)) y0 = X.a x :=
      (hex x).choose_spec.choose_spec
    refine ⟨G.map (TypeCat.ofHom (Set.inclusion hsub)) y0, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← G.map_comp]
    exact hy0
  exact ⟨⟨⋃ n : ℕ, iter n, hU_closed⟩, hU_lt⟩

private lemma subset_subcoalgClosure {G : Comonad (Type u)} (X : G.Coalgebra)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ0 : Cardinal.aleph0.{u} < κ)
    [(G : Type u ⥤ Type u).IsCardinalAccessible κ]
    (A : Set X.A) (hA : HasCardinalLT A κ) :
    A ⊆ (subcoalgClosure X κ hκ0 A hA).sub.carrier := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨0, hx⟩

private lemma isCardinalPresentable_of_hasCardinalLT {G : Comonad (Type u)}
    (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [(G : Type u ⥤ Type u).IsCardinalAccessible κ]
    (A : G.Coalgebra) (hA : HasCardinalLT A.A κ) :
    IsCardinalPresentable A κ := by
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have := isFiltered_of_isCardinalFiltered J κ
  have := (G : Type u ⥤ Type u).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have hcolF : IsColimit (G.forget.mapCocone c) := isColimitOfPreserves G.forget hc
  have hcolGF : IsColimit ((G : Type u ⥤ Type u).mapCocone (G.forget.mapCocone c)) :=
    isColimitOfPreserves (G : Type u ⥤ Type u) hcolF
  have : IsCardinalPresentable A.A κ := hA.isCardinalPresentable
  refine ⟨fun g ↦ ?_, fun j f1 f2 hf ↦ ?_⟩
  · obtain ⟨j, f0, hf0⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcolF g.f
    have heq (x : A.A) :
        ((G : Type u ⥤ Type u).map (c.ι.app j).f) ((F.obj j).a (f0 x)) =
          ((G : Type u ⥤ Type u).map (c.ι.app j).f) ((G.map f0) (A.a x)) := by
      have h1 := ConcreteCategory.congr_hom (c.ι.app j).h (f0 x)
      have h2 := ConcreteCategory.congr_hom g.h x
      have h3 := ConcreteCategory.congr_hom hf0 x
      dsimp at h1 h2 h3 ⊢
      rw [h1, h3, ← h2]
      have hmap : G.map g.f = G.map f0 ≫ G.map (c.ι.app j).f := by
        rw [← G.map_comp]
        exact congrArg G.map hf0.symm
      exact ConcreteCategory.congr_hom hmap (A.a x)
    have hex : ∀ x : A.A, ∃ (k : J) (u : j ⟶ k),
        ((G : Type u ⥤ Type u).map (F.map u).f) ((F.obj j).a (f0 x)) =
          ((G : Type u ⥤ Type u).map (F.map u).f) ((G.map f0) (A.a x)) := fun x ↦ by
      obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcolGF _ _).1 (heq x)
      exact ⟨k, u, hu⟩
    let kx (x : A.A) : J := (hex x).choose
    let ux (x : A.A) : j ⟶ kx x := (hex x).choose_spec.choose
    have hux (x : A.A) := (hex x).choose_spec.choose_spec
    obtain ⟨m, am, b, hbm⟩ := IsCardinalFiltered.wideSpan ux hA
    refine ⟨m, {
      f := f0 ≫ (F.map b).f
      h := by
        ext x
        have hcomp := congrArg ((G : Type u ⥤ Type u).map (F.map (am x)).f) (hux x)
        have hmap (z) :
            ((G : Type u ⥤ Type u).map (F.map (am x)).f)
              (((G : Type u ⥤ Type u).map (F.map (ux x)).f) z) =
              ((G : Type u ⥤ Type u).map (F.map b).f) z := by
          have hhom : (F.map (ux x)).f ≫ (F.map (am x)).f = (F.map b).f := by
            have hfm : F.map (ux x) ≫ F.map (am x) = F.map b := by rw [← F.map_comp, hbm x]
            exact congrArg Coalgebra.Hom.f hfm
          rw [← ConcreteCategory.comp_apply, ← G.map_comp, hhom]
        rw [hmap, hmap] at hcomp
        have hFm := ConcreteCategory.congr_hom (F.map b).h (f0 x)
        dsimp at hFm ⊢
        rw [G.map_comp, ConcreteCategory.comp_apply, ← hFm, hcomp] }, ?_⟩
    ext x
    have hw := congrArg (fun q : F.obj j ⟶ c.pt ↦ q.f) (c.w b)
    have hhf := ConcreteCategory.congr_hom hf0 x
    dsimp at hw hhf ⊢
    rw [← ConcreteCategory.comp_apply, hw, hhf]
  · obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcolF f1.f f2.f
      (congrArg Coalgebra.Hom.f hf)
    exact ⟨k, a, Coalgebra.Hom.ext ha⟩

/-- Unconditional base case: for any accessible comonad `G` on `Type u`, the category of
coalgebras `G.Coalgebra` is locally `u`-presentable under standard Lean axioms. -/
theorem Comonad.isLocallyPresentable_coalgebra_types (G : Comonad (Type u))
    [(G : Type u ⥤ Type u).IsAccessible.{u}] :
    IsLocallyPresentable.{u} G.Coalgebra := by
  obtain ⟨κ, _, _⟩ := Functor.IsAccessible.exists_cardinal.{u} (F := (G : Type u ⥤ Type u))
  let κ' : Cardinal.{u} := max κ (Order.succ Cardinal.aleph0.{u})
  have : Fact κ'.IsRegular :=
    ⟨iteInduction (fun _ ↦ Cardinal.isRegular_succ le_rfl) (fun _ ↦ Fact.out)⟩
  have hκ'_le : κ ≤ κ' := le_max_left _ _
  have : (G : Type u ⥤ Type u).IsCardinalAccessible κ' :=
    Functor.isCardinalAccessible_of_le (G : Type u ⥤ Type u) hκ'_le
  have hκ0 : Cardinal.aleph0.{u} < κ' :=
    lt_of_lt_of_le (Order.lt_succ_iff.2 le_rfl) (le_max_right _ _)
  let P : ObjectProperty G.Coalgebra := fun A ↦ HasCardinalLT A.A κ'
  let Rep : Type u :=
    Σ (S : Set κ'.ord.ToType),
      { a : (S : Type u) ⟶ G.obj S //
        a ≫ G.ε.app S = 𝟙 (S : Type u) ∧ a ≫ G.δ.app S = a ≫ G.map a }
  let Q : ObjectProperty G.Coalgebra := ObjectProperty.ofObj fun x : Rep ↦
    { A := x.1
      a := x.2.1
      counit := x.2.2.1
      coassoc := x.2.2.2 }
  have hPQ : P ≤ Q.isoClosure := fun A hA ↦ by
    have hlt : Cardinal.mk A.A < Cardinal.mk κ'.ord.ToType := by
      simpa [Cardinal.card_ord] using (hasCardinalLT_iff_cardinal_mk_lt A.A κ').1 hA
    obtain ⟨f⟩ := (Cardinal.le_def _ _).1 (le_of_lt hlt)
    let e : A.A ≃ ↥(Set.range f) := Equiv.ofInjective f f.injective
    let eIso : A.A ≅ ↥(Set.range f) := e.toIso
    let a' : ↥(Set.range f) ⟶ G.obj ↥(Set.range f) :=
      eIso.inv ≫ A.a ≫ G.map eIso.hom
    have hco : a' ≫ G.ε.app _ = 𝟙 _ := by
      dsimp [a']
      rw [Category.assoc, Category.assoc, Comonad.counit_naturality (Type u) G eIso.hom,
        reassoc_of% A.counit, eIso.inv_hom_id]
    have hca : a' ≫ G.δ.app _ = a' ≫ G.map a' := by
      dsimp [a']
      rw [Category.assoc, Category.assoc, Comonad.delta_naturality (Type u) G eIso.hom,
        reassoc_of% A.coassoc, G.map_comp, G.map_comp, Category.assoc, Category.assoc,
        ← G.map_comp_assoc, eIso.hom_inv_id, G.map_id, Category.id_comp]
    refine ⟨_, ⟨⟨Set.range f, a', hco, hca⟩⟩, ⟨Coalgebra.isoMk eIso ?_⟩⟩
    dsimp [a']
    simp
  have : ObjectProperty.Small.{u} Q := inferInstance
  have : ObjectProperty.EssentiallySmall.{u} P := ⟨Q, inferInstance, hPQ⟩
  have hGen : P.IsCardinalFilteredGenerator κ' :=
    { le_isCardinalPresentable := fun A hA ↦ isCardinalPresentable_of_hasCardinalLT κ' A hA
      exists_colimitsOfShape := fun X ↦ by
        have := isCardinalFiltered_smallSubcoalg X κ'
        have := isFiltered_of_isCardinalFiltered (SmallSubcoalg X κ') κ'
        let D : SmallSubcoalg X κ' ⥤ G.Coalgebra :=
          { obj := fun S ↦ S.sub.toCoalgebra
            map := fun h ↦ Subcoalg.homLE h.le
            map_id := fun _ ↦ by ext; rfl
            map_comp := fun _ _ ↦ by ext; rfl }
        let c : Cocone D :=
          { pt := X
            ι :=
              { app := fun S ↦ S.sub.incl
                naturality := fun _ _ _ ↦ by ext; rfl } }
        have hcolF : IsColimit (G.forget.mapCocone c) := by
          refine Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) (fun S x₁ x₂ h ↦ ?_)
          · let hx := hasCardinalLT_of_finite ({x} : Set X.A) κ'
              (Cardinal.IsRegular.aleph0_le Fact.out)
            let Sx := subcoalgClosure X κ' hκ0 {x} hx
            have hmem : x ∈ Sx.sub.carrier :=
              subset_subcoalgClosure X κ' hκ0 {x} hx (Set.mem_singleton x)
            exact ⟨Sx, ⟨x, hmem⟩, rfl⟩
          · exact ⟨S, 𝟙 S, Subtype.ext h⟩
        have : ReflectsColimit D G.forget := inferInstance
        have hcol : IsColimit c := isColimitOfReflects G.forget hcolF
        exact ⟨SmallSubcoalg X κ', inferInstance, inferInstance,
          ⟨{ diag := D, ι := c.ι, isColimit := hcol, prop_diag_obj := fun S ↦ S.lt }⟩⟩ }
  have : HasCardinalFilteredGenerator G.Coalgebra κ' := hGen.hasCardinalFilteredGenerator
  have : HasColimitsOfSize.{u, u} G.Coalgebra := Comonad.hasColimitsOfSize_coalgebra G
  exact ⟨κ', inferInstance, {}⟩

/-- Unconditional base case: for any accessible comonad `G` on `Type u`, the category of
coalgebras `G.Coalgebra` is `u`-accessible under standard Lean axioms. -/
theorem Comonad.isAccessibleCategory_coalgebra_types (G : Comonad (Type u))
    [(G : Type u ⥤ Type u).IsAccessible.{u}] :
    IsAccessibleCategory.{u} G.Coalgebra := by
  have := Comonad.isLocallyPresentable_coalgebra_types G
  infer_instance

/-- Unconditional base case: for the identity comonad `Comonad.id C` on an accessible category
`C`, `(Comonad.id C).Coalgebra` is accessible under standard Lean axioms. -/
theorem Comonad.isAccessibleCategory_id_coalgebra (C : Type u) [Category.{v} C]
    [IsAccessibleCategory.{w} C] :
    IsAccessibleCategory.{w} (Comonad.id C).Coalgebra := by
  let e : (Comonad.id C).Coalgebra ≌ C :=
    { functor := (Comonad.id C).forget
      inverse :=
        { obj := fun X ↦ { A := X, a := 𝟙 X, counit := Category.id_comp _ }
          map := fun f ↦ { f := f, h := by dsimp [Comonad.id]; simp } }
      unitIso := NatIso.ofComponents
        (fun A ↦ Coalgebra.isoMk (Iso.refl _) (by
          have hc := A.counit
          dsimp [Comonad.id] at hc
          dsimp
          simpa [Comonad.id] using hc))
        (fun _ ↦ by ext; simp)
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp) }
  exact e.symm.isAccessibleCategory

/-- Unconditional base case: for the identity comonad `Comonad.id C` on a locally presentable
category `C`, `(Comonad.id C).Coalgebra` is locally presentable under standard Lean axioms. -/
theorem Comonad.isLocallyPresentable_id_coalgebra (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] :
    IsLocallyPresentable.{w} (Comonad.id C).Coalgebra := by
  have : IsAccessibleCategory.{w} (Comonad.id C).Coalgebra :=
    Comonad.isAccessibleCategory_id_coalgebra C
  have : HasColimitsOfSize.{w, w} (Comonad.id C).Coalgebra :=
    Comonad.hasColimitsOfSize_coalgebra (Comonad.id C)
  exact isLocallyPresentable_of_isAccessibleCategory_of_hasColimitsOfSize _

/-- Unconditional base case: for any product comonad `prodComonad X` on an accessible category `C`
with binary products, `(prodComonad X).Coalgebra` is accessible under standard Lean axioms. -/
theorem Comonad.isAccessibleCategory_prodComonad_coalgebra {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] [IsAccessibleCategory.{w} C] (X : C) :
    IsAccessibleCategory.{w} (prodComonad X).Coalgebra :=
  (coalgebraEquivOver X).symm.isAccessibleCategory

end ConstructiveTypesAndBaseCases

section PartitionSharpness

/-- The partition comonad on `Type u`: `partitionComonad.obj X` is the type of pointed subsets
`{(S, a) | S ⊆ X, a ∈ S}`, with counit `(S, a) ↦ a` and comultiplication sending `(S, a)` to the
singleton subset `{ (S, b) | b ∈ S }` pointed at `(S, a)`. Coalgebras are partitioned sets. -/
@[expose]
def Comonad.partitionComonad : Comonad (Type u) where
  obj X := { p : Set X × X // p.2 ∈ p.1 }
  map f := TypeCat.ofHom fun p ↦ ⟨(f '' p.1.1, f p.1.2), Set.mem_image_of_mem f p.2⟩
  map_id X := by
    ext ⟨⟨S, a⟩, ha⟩
    · simp
    · rfl
  map_comp f g := by
    ext ⟨⟨S, a⟩, ha⟩
    · simp [Set.image_image]
    · rfl
  ε :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ p.1.2
      naturality := fun _ _ _ ↦ rfl }
  δ :=
    { app := fun X ↦ TypeCat.ofHom fun p ↦ ⟨({ q | q.1.1 = p.1.1 }, p), rfl⟩
      naturality := fun X Y f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨S, a⟩, ha⟩ ↦
          Subtype.ext (_root_.Prod.ext ?_ rfl)
        ext ⟨⟨T, b⟩, hb⟩
        dsimp
        simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
        constructor
        · intro hT
          subst hT
          obtain ⟨a₀, ha₀, hb_eq⟩ := hb
          exact ⟨(S, a₀), ha₀, rfl, Subtype.ext (_root_.Prod.ext rfl hb_eq)⟩
        · rintro ⟨⟨S', a'⟩, ha', hS', hEq⟩
          have hfst := congrArg _root_.Prod.fst (congrArg Subtype.val hEq)
          dsimp at hfst hS'
          rw [← hfst, hS'] }
  left_counit _ := rfl
  right_counit X := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨S, a⟩, ha⟩ ↦
      Subtype.ext (_root_.Prod.ext ?_ rfl)
    ext b
    dsimp
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨⟨S', b'⟩, hb', hS', rfl⟩
      exact hS' ▸ hb'
    · intro hb
      exact ⟨(S, b), hb, rfl, rfl⟩
  coassoc X := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨S, a⟩, ha⟩ ↦
      Subtype.ext (_root_.Prod.ext ?_ rfl)
    ext ⟨⟨T, ⟨⟨S', b⟩, hb⟩⟩, hT⟩
    dsimp
    simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨⟨S'', c⟩, hc, hS'', hEq⟩
      have hfst := congrArg _root_.Prod.fst (congrArg Subtype.val hEq)
      dsimp at hfst hS''
      rw [← hfst, hS'']
    · intro hT_eq
      subst hT_eq
      have hS' : S' = S := hT
      exact ⟨(S', b), hb, hS', Subtype.ext (_root_.Prod.ext (by simp [hS']) rfl)⟩

/-- Underlying pair of `partitionComonad.map f p`. -/
@[simp]
lemma Comonad.partitionComonad_map_val {X Y : Type u} (f : X ⟶ Y)
    (p : Comonad.partitionComonad.obj X) :
    (Comonad.partitionComonad.map f p).1 = (f '' p.1.1, f p.1.2) :=
  rfl

/-- Evaluation of the counit `partitionComonad.ε` at `p`. -/
lemma Comonad.partitionComonad_counit_app_apply (X : Type u) (p : Comonad.partitionComonad.obj X) :
    Comonad.partitionComonad.ε.app X p = p.1.2 :=
  rfl

/-- Underlying pair of the comultiplication `partitionComonad.δ` at `p`. -/
lemma Comonad.partitionComonad_comul_app_val (X : Type u) (p : Comonad.partitionComonad.obj X) :
    (Comonad.partitionComonad.δ.app X p).1 = ({ q | q.1.1 = p.1.1 }, p) :=
  rfl

/-- Sharpness witness (functor level): `partitionComonad` fails to be `u`-accessible on `Type u`,
because the top pointed subset `(Set.univ, x₀)` of `κ.ord.ToType` does not factor through any
subset of cardinality strictly less than `κ`. -/
theorem Comonad.not_isAccessible_partitionComonad :
    ¬ (Comonad.partitionComonad.{u} : Type u ⥤ Type u).IsAccessible.{u} := by
  intro ⟨κ, hκ, _⟩
  let X : Type u := κ.ord.ToType
  have hne : Nonempty X := Ordinal.nonempty_toType_iff.2 hκ.out.ord_pos.ne'
  let x0 : X := hne.some
  let c := HasCardinalLT.Set.cocone X κ
  have hc : IsColimit c :=
    HasCardinalLT.Set.isColimitCocone X κ (Cardinal.IsRegular.aleph0_le Fact.out)
  have : Small.{u} (HasCardinalLT.Set X κ) := inferInstance
  have : LocallySmall.{u} (HasCardinalLT.Set X κ) := inferInstance
  have : EssentiallySmall.{u} (HasCardinalLT.Set X κ) := inferInstance
  have := (Comonad.partitionComonad.{u} : Type u ⥤ Type u)
    |>.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall
      κ (HasCardinalLT.Set X κ)
  have hcol : IsColimit ((Comonad.partitionComonad.{u} : Type u ⥤ Type u).mapCocone c) :=
    isColimitOfPreserves (Comonad.partitionComonad.{u} : Type u ⥤ Type u) hc
  let topPt : Comonad.partitionComonad.{u}.obj X := ⟨(Set.univ, x0), trivial⟩
  obtain ⟨⟨T, hT⟩, ⟨⟨S, t0⟩, ht0⟩, hEq⟩ := Types.jointly_surjective_of_isColimit hcol topPt
  have hUniv : (Subtype.val '' S : Set X) = Set.univ :=
    congrArg _root_.Prod.fst (congrArg Subtype.val hEq)
  have hT_univ : T = Set.univ := Set.eq_univ_iff_forall.2 fun x ↦ by
    have hx : x ∈ (Subtype.val '' S : Set X) := hUniv ▸ Set.mem_univ x
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hT_lt : HasCardinalLT ↥(Set.univ : Set X) κ := hT_univ ▸ hT
  have hmk : Cardinal.mk X < κ := by
    simpa [hasCardinalLT_iff_cardinal_mk_lt] using
      (hasCardinalLT_iff_of_equiv (Equiv.Set.univ X) κ).1 hT_lt
  have hX : Cardinal.mk X = κ := by simp [X, Cardinal.card_ord]
  exact lt_irrefl κ (hX ▸ hmk)

/-- Sharpness witness (coalgebra category level): `(partitionComonad.{u}).Coalgebra` fails to be
`u`-accessible (showing that the accessibility hypothesis on `G` in
`isAccessibleCategory_coalgebra_types` is essential even when `Type u` is locally presentable). -/
theorem Comonad.not_isAccessibleCategory_partitionComonad_coalgebra :
    ¬ IsAccessibleCategory.{u} (Comonad.partitionComonad.{u}).Coalgebra := by
  intro _
  obtain ⟨κ, _, _⟩ :=
    IsAccessibleCategory.exists_cardinal.{u} (Comonad.partitionComonad.{u}).Coalgebra
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator
    (Comonad.partitionComonad.{u}).Coalgebra κ
  let ι : Type u := Shrink.{u} (Subtype P)
  obtain ⟨μ, hμ, hμ_lt⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u}
    (fun i : ι ↦ ((equivShrink (Subtype P)).symm i).1.A)
  have : Fact μ.IsRegular := ⟨hμ⟩
  let X : Type u := μ.ord.ToType
  have hne : Nonempty X := Ordinal.nonempty_toType_iff.2 hμ.ord_pos.ne'
  let singlePart : (Comonad.partitionComonad.{u}).Coalgebra :=
    { A := X
      a := TypeCat.ofHom fun x ↦ ⟨(Set.univ, x), Set.mem_univ x⟩
      counit := rfl
      coassoc := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        dsimp
        refine Subtype.ext (_root_.Prod.ext ?_ rfl)
        change ({ q : Comonad.partitionComonad.obj X | q.1.1 = Set.univ }) =
          (TypeCat.ofHom fun x : X ↦ ⟨(Set.univ, x), Set.mem_univ x⟩) '' Set.univ
        ext ⟨⟨S, y⟩, hy⟩
        constructor
        · intro hS
          refine ⟨y, Set.mem_univ y, Subtype.ext (_root_.Prod.ext ?_ rfl)⟩
          exact hS.symm
        · rintro ⟨y', -, hEq⟩
          exact (congrArg _root_.Prod.fst (congrArg Subtype.val hEq)).symm }
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape singlePart
  have hcol : IsColimit (Comonad.partitionComonad.{u}.forget.mapCocone p.cocone) :=
    isColimitOfPreserves Comonad.partitionComonad.{u}.forget p.isColimit
  obtain ⟨j, a0, _⟩ := Types.jointly_surjective_of_isColimit hcol hne.some
  let f : p.diag.obj j ⟶ singlePart := p.ι.app j
  have hsurj : Function.Surjective f.f := fun x ↦ by
    have hcomp := congrArg (fun q : (Comonad.partitionComonad.{u}.obj X) ↦ q.1.1)
      (ConcreteCategory.congr_hom f.h a0)
    dsimp [singlePart] at hcomp
    have hx : x ∈ (f.f '' ((p.diag.obj j).a a0).1.1 : Set X) := hcomp.symm ▸ Set.mem_univ x
    obtain ⟨b, _, rfl⟩ := hx
    exact ⟨b, rfl⟩
  have hle : Cardinal.mk X ≤ Cardinal.mk (p.diag.obj j).A :=
    Cardinal.mk_le_of_surjective hsurj
  have hlt : HasCardinalLT (p.diag.obj j).A μ := by
    simpa using hμ_lt (equivShrink (Subtype P) ⟨p.diag.obj j, p.prop_diag_obj j⟩)
  have hlt' : Cardinal.mk (p.diag.obj j).A < μ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hlt
  have hX : Cardinal.mk X = μ := by simp [X, Cardinal.card_ord]
  exact not_lt_of_ge hle (hX.symm ▸ hlt')

end PartitionSharpness

end PaperLib.CategoryTheory
