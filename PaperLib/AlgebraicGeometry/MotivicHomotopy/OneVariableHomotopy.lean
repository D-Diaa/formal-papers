/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.MotivicHomotopy.ChainComponents
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint

import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# One-Variable Homotopy Invariance and Chain-Sheaf Stabilization

This module develops filtered colimit sections over function fields and stalks, one-variable
homotopy invariance for presheaves on `SmoothOver S`, the generic splitting and sheafification
comparison lemmas, finite Nisnevich subcoverings over Noetherian bases, and Balwe–Hogadi–Sawant's
theorem that the $\mathbb{A}^1$-chain limit sheaf $\mathcal{L}(F)$ is $\mathbb{A}^1$-invariant.

## Main declarations

* `AlgebraicGeometry.SmoothOver.openObj`, `openι`, `openHom`, `openA1Hom`, `NonemptyOpen`,
  `OpenNhds`, `genericSections`, `genericA1Sections`, `stalkSections`: open-subscheme helpers and
  filtered colimit sections over $k(X)$, $\mathbb{A}^1_{k(X)}$, and
  $\mathrm{Spec}\,\mathcal{O}_{X, x}$.
* `AlgebraicGeometry.SmoothOver.IsHomotopyInvariantInOneVariable`: a presheaf `G` on `Sm_S` is
  homotopy invariant in one variable if $G(k(X)) \to G(\mathbb{A}^1_{k(X)})$ is bijective for every
  smooth integral $X \in \mathrm{Sm}_S$.
* `AlgebraicGeometry.SmoothOver.exists_open_section_of_residueFieldIso`,
  `bijective_genericSectionsMap_toSheafify`, `bijective_toChainSheaf_genericSections`: generic
  splitting and bijectivity of $G(k(X)) \to \mathcal{S}(G)(k(X))$ for one-variable homotopy
  invariant Nisnevich sheaves.
* `AlgebraicGeometry.SmoothOver.exists_finset_isNisnevichCovering`,
  `isSheaf_colimit_presheaf_of_isFiltered`, `createsColimitChainSheafDiagram`,
  `exists_chainSheafIter_of_a1LimitSheaf`, `chainSheafIterToA1Limit_eq_iff`: finite Nisnevich
  subcoverings and sequential colimits of Nisnevich sheaves over Noetherian bases.
* `AlgebraicGeometry.SmoothOver.isA1Invariant_a1LimitSheaf`: Balwe–Hogadi–Sawant Theorem 2.13,
  showing $\mathcal{L}(F)$ is $\mathbb{A}^1$-invariant for every Nisnevich sheaf `F` over a
  Noetherian base.
-/

@[expose] public section

universe u v w

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

namespace SmoothOver

noncomputable section

/-! ### 1. Filtered Colimit Sections and One-Variable Homotopy Invariance -/

private lemma map_comp_apply {C : Type*} [Category* C] (F : C ⥤ Type v) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) : F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp]; rfl

private lemma nat_apply {C : Type*} [Category* C] {F G : C ⥤ Type v} (φ : F ⟶ G) {X Y : C}
    (f : X ⟶ Y) (x : F.obj X) : G.map f (φ.app X x) = φ.app Y (F.map f x) :=
  (congrArg (fun η ↦ η x) (φ.naturality f)).symm

/-- Every object of `SmoothOver S` over a Noetherian base scheme `S` is a Noetherian scheme. -/
theorem isNoetherian_forgetToScheme {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S) :
    IsNoetherian ((forgetToScheme S).obj X) :=
  @TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType _ _ ((forget S).obj X).hom
    (instLocallyOfFiniteTypeHom S X) (instQuasiCompactHom S X) inferInstance

/-- Extensionality for morphisms in `SmoothOver S` via `forgetToScheme S`. -/
theorem smoothOver_hom_ext {S : Scheme.{u}} {X Y : SmoothOver S} {f g : X ⟶ Y}
    (h : (forgetToScheme S).map f = (forgetToScheme S).map g) : f = g :=
  (forget S).map_injective (Over.OverMorphism.ext h)

/-- Over a Noetherian base scheme `S`, every open immersion `U.ι` into an object of `SmoothOver S`
is quasi-compact. -/
theorem openι_quasiCompact {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) : QuasiCompact U.ι := by
  have : IsNoetherian ((forgetToScheme S).obj X) := isNoetherian_forgetToScheme X
  exact inferInstance

/-- Open subscheme of `X : SmoothOver S` associated to an open subset `U` over a Noetherian base. -/
def openObj {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) : SmoothOver S :=
  @openSubscheme S X _ U.ι (inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι U)))
    (openι_quasiCompact X U)

/-- Canonical inclusion `openObj X U ⟶ X`. -/
def openι {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) : openObj X U ⟶ X :=
  @openSubschemeι S X _ U.ι (inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι U)))
    (openι_quasiCompact X U)

@[simp] theorem forget_obj_left_openObj {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) :
    ((forget S).obj (openObj X U)).left = U.toScheme := rfl

theorem forgetToScheme_obj_openObj {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) :
    (forgetToScheme S).obj (openObj X U) = U.toScheme := rfl

@[simp] theorem forget_map_left_openι {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) :
    ((forget S).map (openι X U)).left = U.ι := rfl

theorem forgetToScheme_map_openι {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) : (forgetToScheme S).map (openι X U) = U.ι := rfl

/-- The underlying scheme morphism of `openι X U` is an open immersion. -/
theorem openι_isOpenImmersion {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) :
    IsOpenImmersion ((forgetToScheme S).map (openι X U)) :=
  inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι U))

/-- The canonical open inclusion `openι X U` is a monomorphism in `SmoothOver S`. -/
theorem openι_mono {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) : Mono (openι X U) :=
  ⟨fun f g h ↦ by
    have : Mono ((forgetToScheme S).map (openι X U)) := inferInstanceAs (Mono U.ι)
    exact smoothOver_hom_ext ((cancel_mono ((forgetToScheme S).map (openι X U))).mp
      (by rw [← (forgetToScheme S).map_comp, ← (forgetToScheme S).map_comp, h]))⟩

/-- The inclusion `openι X ⊤ : openObj X ⊤ ⟶ X` is an isomorphism in `SmoothOver S`. -/
theorem openι_top_isIso {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S) :
    IsIso (openι X ⊤) := by
  have hiso : IsIso ((forgetToScheme S).map (openι X ⊤)) := by
    rw [forgetToScheme_map_openι, ← Scheme.topIso_hom]
    exact Iso.isIso_hom _
  let fInv : (forgetToScheme S).obj X ⟶ (forgetToScheme S).obj (openObj X ⊤) :=
    inv ((forgetToScheme S).map (openι X ⊤))
  have hw : ((forget S).map (openι X ⊤)).left ≫ ((forget S).obj X).hom =
      ((forget S).obj (openObj X ⊤)).hom := Over.w ((forget S).map (openι X ⊤))
  have hinv : fInv ≫ ((forget S).map (openι X ⊤)).left = 𝟙 _ :=
    IsIso.inv_hom_id ((forgetToScheme S).map (openι X ⊤))
  have hhom : ((forget S).map (openι X ⊤)).left ≫ fInv = 𝟙 _ :=
    IsIso.hom_inv_id ((forgetToScheme S).map (openι X ⊤))
  refine ⟨⟨homMk fInv ?_, smoothOver_hom_ext ?_, smoothOver_hom_ext ?_⟩⟩
  · exact (congrArg (fInv ≫ ·) hw.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((forget S).obj X).hom) hinv).trans
        (Category.id_comp _)))
  · rw [(forgetToScheme S).map_comp]; exact hhom
  · rw [(forgetToScheme S).map_comp]; exact hinv

/-- Inclusion morphism `openObj X U ⟶ openObj X V` for `U ≤ V`. -/
def openHom {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    {U V : ((forgetToScheme S).obj X).Opens} (h : U ≤ V) : openObj X U ⟶ openObj X V :=
  homMk (((forgetToScheme S).obj X).homOfLE h)
    ((congrArg (((forgetToScheme S).obj X).homOfLE h ≫ ·)
        (Over.w ((forget S).map (openι X V))).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((forget S).obj X).hom) (Scheme.homOfLE_ι _ h)).trans
          (Over.w ((forget S).map (openι X U))))))

@[simp] theorem openHom_comp_openι {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    {U V : ((forgetToScheme S).obj X).Opens} (h : U ≤ V) : openHom X h ≫ openι X V = openι X U :=
  smoothOver_hom_ext (Scheme.homOfLE_ι _ h)

@[simp] theorem openHom_refl {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) : openHom X (le_refl U) = 𝟙 (openObj X U) := by
  have := openι_mono X U
  exact (cancel_mono (openι X U)).mp (by rw [openHom_comp_openι, Category.id_comp])

@[simp] theorem openHom_comp {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    {U V W : ((forgetToScheme S).obj X).Opens} (hUV : U ≤ V) (hVW : V ≤ W) :
    openHom X hUV ≫ openHom X hVW = openHom X (le_trans hUV hVW) := by
  have := openι_mono X W
  exact (cancel_mono (openι X W)).mp (by rw [Category.assoc, openHom_comp_openι, openHom_comp_openι,
    openHom_comp_openι])

/-- Open inclusion on $\mathbb{A}^1$-cylinders `openObj X U ⨯ 𝔸¹ ⟶ openObj X V ⨯ 𝔸¹`. -/
def openA1Hom {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    {U V : ((forgetToScheme S).obj X).Opens} (h : U ≤ V) :
    openObj X U ⨯ affineLine S ⟶ openObj X V ⨯ affineLine S :=
  Limits.prod.map (openHom X h) (𝟙 (affineLine S))

@[simp] theorem openA1Hom_refl {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) : openA1Hom X (le_refl U) = 𝟙 _ := by
  dsimp only [openA1Hom]; rw [openHom_refl]; exact Limits.prod.map_id_id

@[simp] theorem openA1Hom_comp {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    {U V W : ((forgetToScheme S).obj X).Opens} (hUV : U ≤ V) (hVW : V ≤ W) :
    openA1Hom X hUV ≫ openA1Hom X hVW = openA1Hom X (le_trans hUV hVW) := by
  dsimp only [openA1Hom]; rw [Limits.prod.map_map, openHom_comp, Category.id_comp]

/-- Lift a morphism `f : Y ⟶ X` landing inside `U` to `Y ⟶ openObj X U`. -/
def openLiftHom {S : Scheme.{u}} [IsNoetherian S] {Y X : SmoothOver S} (f : Y ⟶ X)
    (U : ((forgetToScheme S).obj X).Opens) (h : ∀ y, (forgetToScheme S).map f y ∈ U) :
    Y ⟶ openObj X U :=
  have hsub : Set.range ((forgetToScheme S).map f) ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι]; exact h y
  let l : (forgetToScheme S).obj Y ⟶ U.toScheme :=
    @IsOpenImmersion.lift _ _ _ U.ι ((forgetToScheme S).map f) U.instIsOpenImmersionι hsub
  homMk l
    ((congrArg (l ≫ ·) (Over.w ((forget S).map (openι X U))).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((forget S).obj X).hom)
          (@IsOpenImmersion.lift_fac _ _ _ U.ι ((forgetToScheme S).map f)
            U.instIsOpenImmersionι hsub)).trans
          (Over.w ((forget S).map f)))))

/-- Composition of `openLiftHom` with `openι` recovers the original morphism. -/
@[simp] theorem openLiftHom_comp_openι {S : Scheme.{u}} [IsNoetherian S] {Y X : SmoothOver S}
    (f : Y ⟶ X) (U : ((forgetToScheme S).obj X).Opens) (h : ∀ y, (forgetToScheme S).map f y ∈ U) :
    openLiftHom f U h ≫ openι X U = f :=
  smoothOver_hom_ext (@IsOpenImmersion.lift_fac _ _ _ U.ι ((forgetToScheme S).map f)
    U.instIsOpenImmersionι _)

/-- Canonical isomorphism between objects of `SmoothOver S` whose open immersions into `Z` have
the same range. -/
def openObjIsoOfRangeEq {S : Scheme.{u}} {X Y Z : SmoothOver S}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion ((forgetToScheme S).map f)]
    [IsOpenImmersion ((forgetToScheme S).map g)]
    (h : Set.range ((forgetToScheme S).map f) = Set.range ((forgetToScheme S).map g)) : X ≅ Y where
  hom := homMk (IsOpenImmersion.isoOfRangeEq _ _ h).hom
    ((congrArg ((IsOpenImmersion.isoOfRangeEq ((forgetToScheme S).map f)
        ((forgetToScheme S).map g) h).hom ≫ ·) (Over.w ((forget S).map g)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((forget S).obj Z).hom)
          (IsOpenImmersion.isoOfRangeEq_hom_fac ((forgetToScheme S).map f)
            ((forgetToScheme S).map g) h)).trans (Over.w ((forget S).map f)))))
  inv := homMk (IsOpenImmersion.isoOfRangeEq _ _ h).inv
    ((congrArg ((IsOpenImmersion.isoOfRangeEq ((forgetToScheme S).map f)
        ((forgetToScheme S).map g) h).inv ≫ ·) (Over.w ((forget S).map f)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((forget S).obj Z).hom)
          (IsOpenImmersion.isoOfRangeEq_inv_fac ((forgetToScheme S).map f)
            ((forgetToScheme S).map g) h)).trans (Over.w ((forget S).map g)))))
  hom_inv_id := smoothOver_hom_ext (Iso.hom_inv_id _)
  inv_hom_id := smoothOver_hom_ext (Iso.inv_hom_id _)

/-- Compatibility of `openObjIsoOfRangeEq` with the open immersions into `Z`. -/
theorem openObjIsoOfRangeEq_hom_fac {S : Scheme.{u}} {X Y Z : SmoothOver S}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion ((forgetToScheme S).map f)]
    [IsOpenImmersion ((forgetToScheme S).map g)]
    (h : Set.range ((forgetToScheme S).map f) = Set.range ((forgetToScheme S).map g)) :
    (openObjIsoOfRangeEq f g h).hom ≫ g = f :=
  smoothOver_hom_ext (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h)

/-- Canonical isomorphism identifying `openObj X (U.ι ''ᵁ V)` with `openObj (openObj X U) V`. -/
def openObjImageIso {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) (V : ((forgetToScheme S).obj (openObj X U)).Opens) :
    openObj X (U.ι ''ᵁ V) ≅ openObj (openObj X U) V :=
  @openObjIsoOfRangeEq S _ _ _ (openι X (U.ι ''ᵁ V)) (openι (openObj X U) V ≫ openι X U)
    (openι_isOpenImmersion X (U.ι ''ᵁ V))
    (by
      have := openι_isOpenImmersion (openObj X U) V
      have := openι_isOpenImmersion X U
      rw [(forgetToScheme S).map_comp]; exact inferInstance)
    (by
      rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      let V' : U.toScheme.Opens := V
      change Set.range (U.ι ''ᵁ V').ι = U.ι '' Set.range V'.ι
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; rfl)

/-- Compatibility of `openObjImageIso` with the canonical open inclusions. -/
theorem openObjImageIso_hom_comp {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) (V : ((forgetToScheme S).obj (openObj X U)).Opens) :
    (openObjImageIso X U V).hom ≫ openι (openObj X U) V ≫ openι X U = openι X (U.ι ''ᵁ V) :=
  @openObjIsoOfRangeEq_hom_fac S _ _ _ (openι X (U.ι ''ᵁ V))
    (openι (openObj X U) V ≫ openι X U)
    (openι_isOpenImmersion X (U.ι ''ᵁ V))
    (by
      have := openι_isOpenImmersion (openObj X U) V
      have := openι_isOpenImmersion X U
      rw [(forgetToScheme S).map_comp]; exact inferInstance) _

/-- The type of nonempty open subsets of `(forgetToScheme S).obj X`. -/
abbrev NonemptyOpen {S : Scheme.{u}} (X : SmoothOver S) : Type u :=
  { U : ((forgetToScheme S).obj X).Opens // (U : Set ((forgetToScheme S).obj X)).Nonempty }

/-- The type of open neighborhoods of `x` in `(forgetToScheme S).obj X`. -/
abbrev OpenNhds {S : Scheme.{u}} (X : SmoothOver S) (x : (forgetToScheme S).obj X) : Type u :=
  { U : ((forgetToScheme S).obj X).Opens // x ∈ U }

/-- Unified filtered colimit setoid over a codirected family of morphisms in `SmoothOver S`. -/
def filteredSetoid {S : Scheme.{u}} {I : Type u} [Preorder I]
    (hcodir : ∀ i j : I, ∃ k : I, k ≤ i ∧ k ≤ j) (obj : I → SmoothOver S)
    (mor : ∀ {i j : I}, i ≤ j → (obj i ⟶ obj j))
    (hcomp : ∀ {i j k : I} (h1 : i ≤ j) (h2 : j ≤ k), mor h1 ≫ mor h2 = mor (le_trans h1 h2))
    (F : (SmoothOver S)ᵒᵖ ⥤ Type v) : Setoid (Σ i : I, F.obj (op (obj i))) where
  r a b := ∃ (k : I) (h1 : k ≤ a.1) (h2 : k ≤ b.1),
    F.map (mor h1).op a.2 = F.map (mor h2).op b.2
  iseqv :=
    ⟨fun a ↦ ⟨a.1, le_rfl, le_rfl, rfl⟩, fun ⟨k, h1, h2, h⟩ ↦ ⟨k, h2, h1, h.symm⟩,
     fun {a b c} ⟨k₁, h1, h2, eq₁⟩ ⟨k₂, h3, h4, eq₂⟩ ↦ by
       obtain ⟨k, hk1, hk2⟩ := hcodir k₁ k₂
       refine ⟨k, hk1.trans h1, hk2.trans h4, ?_⟩
       have step : ∀ {i j l} (h₁ : i ≤ j) (h₂ : j ≤ l) (x),
           F.map (mor (h₁.trans h₂)).op x = F.map (mor h₁).op (F.map (mor h₂).op x) :=
         fun h₁ h₂ x ↦ by rw [← map_comp_apply, ← op_comp, hcomp]
       rw [step hk1 h1, eq₁, ← step hk1 h2, step hk2 h4, ← eq₂, ← step hk2 h3]⟩

/-- Nonempty opens of an irreducible smooth scheme form a codirected preorder. -/
theorem codir_nonemptyOpen {S : Scheme.{u}} (X : SmoothOver S)
    [IrreducibleSpace ((forgetToScheme S).obj X)] (U V : NonemptyOpen X) :
    ∃ W : NonemptyOpen X, W ≤ U ∧ W ≤ V := by
  have h := (PreirreducibleSpace.isPreirreducible_univ (X := (forgetToScheme S).obj X))
    U.1.carrier V.1.carrier U.1.isOpen V.1.isOpen
    (by rw [Set.univ_inter]; exact U.2) (by rw [Set.univ_inter]; exact V.2)
  rw [Set.univ_inter] at h
  exact ⟨⟨U.1 ⊓ V.1, h⟩, Subtype.mk_le_mk.mpr inf_le_left, Subtype.mk_le_mk.mpr inf_le_right⟩

/-- Open neighborhoods of a point form a codirected preorder. -/
theorem codir_openNhds {S : Scheme.{u}} (X : SmoothOver S) (x : (forgetToScheme S).obj X)
    (U V : OpenNhds X x) : ∃ W : OpenNhds X x, W ≤ U ∧ W ≤ V :=
  ⟨⟨U.1 ⊓ V.1, U.2, V.2⟩, Subtype.mk_le_mk.mpr inf_le_left, Subtype.mk_le_mk.mpr inf_le_right⟩

/-- Sections $F(k(X)) = \varinjlim_{\emptyset \neq U \subseteq X} F(U)$ over the function field of a
smooth irreducible scheme `X`. -/
def genericSections {S : Scheme.{u}} [IsNoetherian S] (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] : Type (max u v) :=
  Quotient (filteredSetoid (codir_nonemptyOpen X) (fun U ↦ openObj X U.1)
    (fun h ↦ openHom X h) (fun h1 h2 ↦ openHom_comp X h1 h2) F)

/-- Constructor for `genericSections F X`. -/
def genericSections.mk {S : Scheme.{u}} [IsNoetherian S] {F : (SmoothOver S)ᵒᵖ ⥤ Type v}
    {X : SmoothOver S} [IrreducibleSpace ((forgetToScheme S).obj X)]
    (U : NonemptyOpen X) (s : F.obj (op (openObj X U.1))) : genericSections F X :=
  Quotient.mk _ ⟨U, s⟩

theorem genericSections.mk_eq_iff {S : Scheme.{u}} [IsNoetherian S]
    {F : (SmoothOver S)ᵒᵖ ⥤ Type v} {X : SmoothOver S}
    [IrreducibleSpace ((forgetToScheme S).obj X)]
    {U V : NonemptyOpen X} {a : F.obj (op (openObj X U.1))} {b : F.obj (op (openObj X V.1))} :
    genericSections.mk U a = genericSections.mk V b ↔
      ∃ (W : NonemptyOpen X) (hU : W.1 ≤ U.1) (hV : W.1 ≤ V.1),
        F.map (openHom X hU).op a = F.map (openHom X hV).op b := Quotient.eq

theorem genericSections.mk_restrict {S : Scheme.{u}} [IsNoetherian S]
    {F : (SmoothOver S)ᵒᵖ ⥤ Type v} {X : SmoothOver S}
    [IrreducibleSpace ((forgetToScheme S).obj X)]
    {U V : NonemptyOpen X} (h : U.1 ≤ V.1) (s : F.obj (op (openObj X V.1))) :
    genericSections.mk U (F.map (openHom X h).op s) = genericSections.mk V s :=
  genericSections.mk_eq_iff.mpr ⟨U, le_rfl, h, by rw [openHom_refl, op_id, F.map_id]; rfl⟩

/-- Map `F(k(X)) → G(k(X))` induced by a morphism of presheaves `φ : F ⟶ G`. -/
def genericSectionsMap {S : Scheme.{u}} [IsNoetherian S] {F G : (SmoothOver S)ᵒᵖ ⥤ Type v}
    (φ : F ⟶ G) (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] :
    genericSections F X → genericSections G X :=
  Quotient.map' (fun a ↦ ⟨a.1, φ.app (op (openObj X a.1.1)) a.2⟩) fun _ _ ⟨W, hU, hV, h⟩ ↦
    ⟨W, hU, hV, by rw [nat_apply, nat_apply, h]⟩

@[simp] theorem genericSectionsMap_mk {S : Scheme.{u}} [IsNoetherian S]
    {F G : (SmoothOver S)ᵒᵖ ⥤ Type v} (φ : F ⟶ G) (X : SmoothOver S)
    [IrreducibleSpace ((forgetToScheme S).obj X)]
    (U : NonemptyOpen X) (s : F.obj (op (openObj X U.1))) :
    genericSectionsMap φ X (genericSections.mk U s) =
      genericSections.mk U (φ.app (op (openObj X U.1)) s) := rfl

@[simp] theorem genericSectionsMap_comp {S : Scheme.{u}} [IsNoetherian S]
    {F G H : (SmoothOver S)ᵒᵖ ⥤ Type v} (φ : F ⟶ G) (ψ : G ⟶ H)
    (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] (x : genericSections F X) :
    genericSectionsMap (φ ≫ ψ) X x = genericSectionsMap ψ X (genericSectionsMap φ X x) := by
  induction x using Quotient.ind with | _ a => rfl

/-- Sections $F(\mathbb{A}^1_{k(X)}) = \varinjlim_{\emptyset \neq U \subseteq X}
F(U \times \mathbb{A}^1)$. -/
def genericA1Sections {S : Scheme.{u}} [IsNoetherian S] (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] : Type (max u v) :=
  Quotient (filteredSetoid (codir_nonemptyOpen X) (fun U ↦ openObj X U.1 ⨯ affineLine S)
    (fun h ↦ openA1Hom X h) (fun h1 h2 ↦ openA1Hom_comp X h1 h2) F)

/-- Constructor for `genericA1Sections F X`. -/
def genericA1Sections.mk {S : Scheme.{u}} [IsNoetherian S] {F : (SmoothOver S)ᵒᵖ ⥤ Type v}
    {X : SmoothOver S} [IrreducibleSpace ((forgetToScheme S).obj X)]
    (U : NonemptyOpen X) (s : F.obj (op (openObj X U.1 ⨯ affineLine S))) :
    genericA1Sections F X := Quotient.mk _ ⟨U, s⟩

theorem genericA1Sections.mk_eq_iff {S : Scheme.{u}} [IsNoetherian S]
    {F : (SmoothOver S)ᵒᵖ ⥤ Type v} {X : SmoothOver S}
    [IrreducibleSpace ((forgetToScheme S).obj X)] {U V : NonemptyOpen X}
    {a : F.obj (op (openObj X U.1 ⨯ affineLine S))}
    {b : F.obj (op (openObj X V.1 ⨯ affineLine S))} :
    genericA1Sections.mk U a = genericA1Sections.mk V b ↔
      ∃ (W : NonemptyOpen X) (hU : W.1 ≤ U.1) (hV : W.1 ≤ V.1),
        F.map (openA1Hom X hU).op a = F.map (openA1Hom X hV).op b := Quotient.eq

/-- Map `F(\mathbb{A}^1_{k(X)}) → G(\mathbb{A}^1_{k(X)})` induced by `φ : F ⟶ G`. -/
def genericA1SectionsMap {S : Scheme.{u}} [IsNoetherian S] {F G : (SmoothOver S)ᵒᵖ ⥤ Type v}
    (φ : F ⟶ G) (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] :
    genericA1Sections F X → genericA1Sections G X :=
  Quotient.map' (fun a ↦ ⟨a.1, φ.app (op (openObj X a.1.1 ⨯ affineLine S)) a.2⟩)
    fun _ _ ⟨W, hU, hV, h⟩ ↦ ⟨W, hU, hV, by rw [nat_apply, nat_apply, h]⟩

@[simp] theorem genericA1SectionsMap_mk {S : Scheme.{u}} [IsNoetherian S]
    {F G : (SmoothOver S)ᵒᵖ ⥤ Type v} (φ : F ⟶ G) (X : SmoothOver S)
    [IrreducibleSpace ((forgetToScheme S).obj X)]
    (U : NonemptyOpen X) (s : F.obj (op (openObj X U.1 ⨯ affineLine S))) :
    genericA1SectionsMap φ X (genericA1Sections.mk U s) =
      genericA1Sections.mk U (φ.app (op (openObj X U.1 ⨯ affineLine S)) s) := rfl

@[simp] theorem genericA1SectionsMap_comp {S : Scheme.{u}} [IsNoetherian S]
    {F G H : (SmoothOver S)ᵒᵖ ⥤ Type v} (φ : F ⟶ G) (ψ : G ⟶ H)
    (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] (x : genericA1Sections F X) :
    genericA1SectionsMap (φ ≫ ψ) X x =
      genericA1SectionsMap ψ X (genericA1SectionsMap φ X x) := by
  induction x using Quotient.ind with | _ a => rfl

/-- Projection pullback `F(k(X)) → F(\mathbb{A}^1_{k(X)})` induced by `U ⨯ 𝔸¹ ⟶ U`. -/
def genericA1Proj {S : Scheme.{u}} [IsNoetherian S] (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] :
    genericSections F X → genericA1Sections F X :=
  Quotient.map' (fun a ↦ ⟨a.1, F.map (Limits.prod.fst : openObj X a.1.1 ⨯ affineLine S ⟶ _).op a.2⟩)
    fun a b ⟨W, hU, hV, h⟩ ↦ ⟨W, hU, hV, by
      change F.map (openA1Hom X hU).op (F.map Limits.prod.fst.op a.2) =
        F.map (openA1Hom X hV).op (F.map Limits.prod.fst.op b.2)
      rw [← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp]
      change F.map (Limits.prod.map (openHom X hU) (𝟙 _) ≫ Limits.prod.fst).op a.2 =
        F.map (Limits.prod.map (openHom X hV) (𝟙 _) ≫ Limits.prod.fst).op b.2
      rw [Limits.prod.map_fst, Limits.prod.map_fst, op_comp, op_comp,
        map_comp_apply, map_comp_apply]
      dsimp only [openA1Hom] at h; rw [h]⟩

/-- Zero-section evaluation `F(\mathbb{A}^1_{k(X)}) → F(k(X))`. -/
def genericA1Zero {S : Scheme.{u}} [IsNoetherian S] (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] :
    genericA1Sections F X → genericSections F X :=
  Quotient.map' (fun a ↦ ⟨a.1, F.map (a1ZeroSection (openObj X a.1.1)).op a.2⟩)
    fun a b ⟨W, hU, hV, h⟩ ↦ ⟨W, hU, hV, by
      change F.map (openHom X hU).op (F.map (a1ZeroSection _).op a.2) =
        F.map (openHom X hV).op (F.map (a1ZeroSection _).op b.2)
      rw [← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp, a1ZeroSection_naturality,
        a1ZeroSection_naturality, op_comp, op_comp, map_comp_apply, map_comp_apply]
      dsimp only [openA1Hom] at h; rw [h]⟩

/-- One-section evaluation `F(\mathbb{A}^1_{k(X)}) → F(k(X))`. -/
def genericA1One {S : Scheme.{u}} [IsNoetherian S] (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (X : SmoothOver S) [IrreducibleSpace ((forgetToScheme S).obj X)] :
    genericA1Sections F X → genericSections F X :=
  Quotient.map' (fun a ↦ ⟨a.1, F.map (a1OneSection (openObj X a.1.1)).op a.2⟩)
    fun a b ⟨W, hU, hV, h⟩ ↦ ⟨W, hU, hV, by
      change F.map (openHom X hU).op (F.map (a1OneSection _).op a.2) =
        F.map (openHom X hV).op (F.map (a1OneSection _).op b.2)
      rw [← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp, a1OneSection_naturality,
        a1OneSection_naturality, op_comp, op_comp, map_comp_apply, map_comp_apply]
      dsimp only [openA1Hom] at h; rw [h]⟩

theorem genericA1Zero_genericA1Proj {S : Scheme.{u}} [IsNoetherian S]
    (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (X : SmoothOver S)
    [IrreducibleSpace ((forgetToScheme S).obj X)] (x : genericSections F X) :
    genericA1Zero F X (genericA1Proj F X x) = x := by
  induction x using Quotient.ind with
  | _ a =>
    refine Quotient.sound ⟨a.1, le_rfl, le_rfl, ?_⟩
    dsimp only; rw [openHom_refl, op_id, F.map_id]
    change F.map (a1ZeroSection (openObj X a.1.1)).op (F.map Limits.prod.fst.op a.2) = a.2
    rw [← map_comp_apply, ← op_comp, a1ZeroSection_fst, op_id, F.map_id]; rfl

theorem genericA1One_genericA1Proj {S : Scheme.{u}} [IsNoetherian S]
    (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (X : SmoothOver S)
    [IrreducibleSpace ((forgetToScheme S).obj X)] (x : genericSections F X) :
    genericA1One F X (genericA1Proj F X x) = x := by
  induction x using Quotient.ind with
  | _ a =>
    refine Quotient.sound ⟨a.1, le_rfl, le_rfl, ?_⟩
    dsimp only; rw [openHom_refl, op_id, F.map_id]
    change F.map (a1OneSection (openObj X a.1.1)).op (F.map Limits.prod.fst.op a.2) = a.2
    rw [← map_comp_apply, ← op_comp, a1OneSection_fst, op_id, F.map_id]; rfl

/-- The pullback `genericA1Proj F X : F(k(X)) → F(\mathbb{A}^1_{k(X)})` is always injective. -/
theorem injective_genericA1Proj {S : Scheme.{u}} [IsNoetherian S]
    (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (X : SmoothOver S)
    [IrreducibleSpace ((forgetToScheme S).obj X)] : Function.Injective (genericA1Proj F X) :=
  Function.LeftInverse.injective (genericA1Zero_genericA1Proj F X)

theorem genericA1Proj_naturality {S : Scheme.{u}} [IsNoetherian S]
    {F G : (SmoothOver S)ᵒᵖ ⥤ Type v} (φ : F ⟶ G) (X : SmoothOver S)
    [IrreducibleSpace ((forgetToScheme S).obj X)] (x : genericSections F X) :
    genericA1Proj G X (genericSectionsMap φ X x) =
      genericA1SectionsMap φ X (genericA1Proj F X x) := by
  induction x using Quotient.ind with
  | _ a =>
    refine Quotient.sound ⟨a.1, le_rfl, le_rfl, ?_⟩
    dsimp only; rw [openA1Hom_refl, op_id, G.map_id]; exact nat_apply φ Limits.prod.fst.op a.2

/-- Sections $F(\mathrm{Spec}\,\mathcal{O}_{X, x}) = \varinjlim_{x \in U \subseteq X} F(U)$ over
the local scheme at a point `x ∈ X`. -/
def stalkSections {S : Scheme.{u}} [IsNoetherian S] (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (X : SmoothOver S) (x : (forgetToScheme S).obj X) : Type (max u v) :=
  Quotient (filteredSetoid (codir_openNhds X x) (fun U ↦ openObj X U.1)
    (fun h ↦ openHom X h) (fun h1 h2 ↦ openHom_comp X h1 h2) F)

/-- Constructor for `stalkSections F X x`. -/
def stalkSections.mk {S : Scheme.{u}} [IsNoetherian S] {F : (SmoothOver S)ᵒᵖ ⥤ Type v}
    {X : SmoothOver S} {x : (forgetToScheme S).obj X}
    (U : OpenNhds X x) (s : F.obj (op (openObj X U.1))) : stalkSections F X x :=
  Quotient.mk _ ⟨U, s⟩

theorem stalkSections.mk_eq_iff {S : Scheme.{u}} [IsNoetherian S]
    {F : (SmoothOver S)ᵒᵖ ⥤ Type v} {X : SmoothOver S} {x : (forgetToScheme S).obj X}
    {U V : OpenNhds X x} {a : F.obj (op (openObj X U.1))} {b : F.obj (op (openObj X V.1))} :
    stalkSections.mk U a = stalkSections.mk V b ↔
      ∃ (W : OpenNhds X x) (hU : W.1 ≤ U.1) (hV : W.1 ≤ V.1),
        F.map (openHom X hU).op a = F.map (openHom X hV).op b := Quotient.eq

/-- Map `F(\mathcal{O}_{X, x}) → G(\mathcal{O}_{X, x})` induced by `φ : F ⟶ G`. -/
def stalkSectionsMap {S : Scheme.{u}} [IsNoetherian S] {F G : (SmoothOver S)ᵒᵖ ⥤ Type v}
    (φ : F ⟶ G) (X : SmoothOver S) (x : (forgetToScheme S).obj X) :
    stalkSections F X x → stalkSections G X x :=
  Quotient.map' (fun a ↦ ⟨a.1, φ.app (op (openObj X a.1.1)) a.2⟩) fun _ _ ⟨W, hU, hV, h⟩ ↦
    ⟨W, hU, hV, by rw [nat_apply, nat_apply, h]⟩

/-- A presheaf `G` on `SmoothOver S` is **homotopy invariant in one variable** if for every smooth
integral `X : SmoothOver S`, the pullback $G(k(X)) \to G(\mathbb{A}^1_{k(X)})$ is a bijection. -/
def IsHomotopyInvariantInOneVariable {S : Scheme.{u}} [IsNoetherian S]
    (G : (SmoothOver S)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)],
    Function.Bijective (genericA1Proj G X)

/-- Definitional unfolding of `SmoothOver.IsHomotopyInvariantInOneVariable`. -/
theorem isHomotopyInvariantInOneVariable_def {S : Scheme.{u}} [IsNoetherian S]
    (G : (SmoothOver S)ᵒᵖ ⥤ Type v) :
    IsHomotopyInvariantInOneVariable G =
      ∀ (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)],
        Function.Bijective (genericA1Proj G X) := rfl

theorem isHomotopyInvariantInOneVariable_iff_surjective {S : Scheme.{u}} [IsNoetherian S]
    (G : (SmoothOver S)ᵒᵖ ⥤ Type v) :
    IsHomotopyInvariantInOneVariable G ↔
      ∀ (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)],
        Function.Surjective (genericA1Proj G X) :=
  ⟨fun h X _ ↦ (h X).2, fun h X _ ↦ ⟨injective_genericA1Proj G X, h X⟩⟩

/-- Every $\mathbb{A}^1$-invariant presheaf on `SmoothOver S` is homotopy invariant in one
variable. -/
theorem IsA1Invariant.isHomotopyInvariantInOneVariable {S : Scheme.{u}} [IsNoetherian S]
    {G : (SmoothOver S)ᵒᵖ ⥤ Type v} (hG : IsA1Invariant G) :
    IsHomotopyInvariantInOneVariable G := by
  rw [isHomotopyInvariantInOneVariable_iff_surjective]
  intro X _ s; induction s using Quotient.ind with
  | _ a =>
    obtain ⟨t, ht⟩ := (hG (openObj X a.1.1)).2 a.2
    exact ⟨genericSections.mk a.1 t,
      genericA1Sections.mk_eq_iff.mpr ⟨a.1, le_rfl, le_rfl, congrArg _ ht⟩⟩

/-- If `G` is homotopy invariant in one variable, then `0`- and `1`-section evaluations agree on
`G(\mathbb{A}^1_{k(X)})`. -/
theorem IsHomotopyInvariantInOneVariable.genericA1Zero_eq_genericA1One {S : Scheme.{u}}
    [IsNoetherian S] {G : (SmoothOver S)ᵒᵖ ⥤ Type v} (hG : IsHomotopyInvariantInOneVariable G)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)]
    (h : genericA1Sections G X) : genericA1Zero G X h = genericA1One G X h := by
  obtain ⟨x, rfl⟩ := (hG X).2 h
  rw [genericA1Zero_genericA1Proj, genericA1One_genericA1Proj]

/-! ### 2. Generic Splitting, Finite Nisnevich Subcoverings, and Sequential Sheaf Colimits -/

/-- **Generic splitting lemma.** Let $p : Y \to Z$ be a morphism locally of finite type to an
integral scheme $Z$, and let $v \in Y$ lie over the generic point $\eta \in Z$ with an isomorphism
of residue fields $\kappa(\eta) \xrightarrow{\sim} \kappa(v)$. Then $p$ admits a section
$\sigma : U \to Y$ over a nonempty open subscheme $U \subseteq Z$ with $\sigma(\eta) = v$. -/
theorem exists_open_section_of_residueFieldIso {Z Y : Scheme.{u}} [IsIntegral Z]
    (p : Y ⟶ Z) [LocallyOfFiniteType p] (v : Y) (hpv : p v = genericPoint Z)
    [IsIso (p.residueFieldMap v)] :
    ∃ (U : Z.Opens) (hU : genericPoint Z ∈ U) (σ : U.toScheme ⟶ Y),
      σ ≫ p = U.ι ∧ σ ⟨genericPoint Z, hU⟩ = v := by
  have hrη_iso : IsIso (Z.residue (genericPoint Z)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨RingHom.injective (Z.residue (genericPoint Z)).hom, IsLocalRing.residue_surjective⟩
  let eη := eqToIso (congrArg Z.residueField hpv)
  let φ : Y.presheaf.stalk v ⟶ Z.presheaf.stalk (genericPoint Z) :=
    Y.residue v ≫ inv (p.residueFieldMap v) ≫ eη.hom ≫ inv (Z.residue (genericPoint Z))
  have hφ : p.stalkMap v ≫ φ =
      Z.presheaf.stalkSpecializes (Inseparable.of_eq hpv.symm).specializes ≫
        Scheme.Hom.stalkMap (𝟙 Z) (genericPoint Z) := by
    have hspec : ∀ {a b : Z} (hab : a = b),
        Z.presheaf.stalkSpecializes (Inseparable.of_eq hab.symm).specializes ≫
          Z.residue b = Z.residue a ≫ (eqToIso (congrArg Z.residueField hab)).hom := by
      rintro a _ rfl; simp
    apply (cancel_mono (Z.residue (genericPoint Z))).mp
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ← Category.assoc, ← Scheme.residue_residueFieldMap,
      Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]
    exact (by simp [Scheme.Hom.stalkMap_id, hspec hpv]; rfl : (_ ≫ _) ≫ _ = _).symm
  obtain ⟨U, hηU, σ, hσ_stalk, hσp⟩ :=
    spread_out_of_isGermInjective (𝟙 Z) p (x := genericPoint Z) hpv.symm φ hφ
  refine ⟨U, hηU, σ, by simpa using hσp, ?_⟩
  have h1 := congrArg (fun g : Spec (Z.presheaf.stalk (genericPoint Z)) ⟶ Y ↦
      g (IsLocalRing.closedPoint (Z.presheaf.stalk (genericPoint Z)))) hσ_stalk
  have h2 : (Spec.map φ) (IsLocalRing.closedPoint (Z.presheaf.stalk (genericPoint Z))) =
      IsLocalRing.closedPoint (Y.presheaf.stalk v) := by
    apply PrimeSpectrum.ext; ext x
    change φ x ∈ IsLocalRing.maximalIdeal _ ↔ x ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not,
      ← IsLocalRing.residue_eq_zero_iff]
    let ψ := inv (p.residueFieldMap v) ≫ eη.hom ≫ inv (Z.residue (genericPoint Z))
    exact ⟨fun hx ↦ (ConcreteCategory.bijective_of_isIso ψ).1 (hx.trans (map_zero _).symm),
      fun hx ↦ show ψ (Y.residue v x) = 0 from hx.symm ▸ map_zero _⟩
  change Y.fromSpecStalk v ((Spec.map φ)
    (IsLocalRing.closedPoint (Z.presheaf.stalk (genericPoint Z)))) =
    σ (U.fromSpecStalkOfMem (genericPoint Z) hηU
      (IsLocalRing.closedPoint (Z.presheaf.stalk (genericPoint Z)))) at h1
  rw [h2, Scheme.fromSpecStalk_closedPoint] at h1
  have h3 : U.fromSpecStalkOfMem (genericPoint Z) hηU
      (IsLocalRing.closedPoint (Z.presheaf.stalk (genericPoint Z))) = ⟨genericPoint Z, hηU⟩ :=
    U.ι.isOpenEmbedding.injective (by
      change (U.fromSpecStalkOfMem (genericPoint Z) hηU ≫ U.ι) _ = genericPoint Z
      rw [Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint])
  exact (h3 ▸ h1).symm

/-- For any presheaf `P` on `SmoothOver S` over a Noetherian base and any smooth integral `X`,
Nisnevich sheafification induces a bijection on function-field sections
`P(k(X)) ≃ a_Nis(P)(k(X))`. -/
theorem bijective_genericSectionsMap_toSheafify {S : Scheme.{u}} [IsNoetherian S]
    (P : (SmoothOver S)ᵒᵖ ⥤ Type (u + 1)) (X : SmoothOver S)
    [IsIntegral ((forgetToScheme S).obj X)] :
    Function.Bijective
      (genericSectionsMap (toSheafify (smoothNisnevichTopology S) P) X) := by
  classical
  let J := smoothNisnevichTopology S
  have := isNoetherian_forgetToScheme X
  have hcover : ∀ (U : NonemptyOpen X) (R : Sieve (openObj X U.1)), R ∈ J (openObj X U.1) →
      ∃ (W : NonemptyOpen X) (hW : W.1 ≤ U.1), R (openHom X hW) := by
    intro U R hR
    rw [mem_smoothNisnevichTopology_iff] at hR
    obtain ⟨ι, Y, f, hcov, hle⟩ := hR
    have hU_ne : Nonempty U.1.toScheme := U.2.to_subtype
    have hU_int : IsIntegral U.1.toScheme :=
      @isIntegral_of_isOpenImmersion _ _ U.1.ι U.1.instIsOpenImmersionι ‹_› hU_ne
    have : Nonempty ((forgetToScheme S).obj (openObj X U.1)) := hU_ne
    have : IsIntegral ((forgetToScheme S).obj (openObj X U.1)) := hU_int
    obtain ⟨hEt, hpts⟩ := isNisnevichCovering_iff.mp hcov
    obtain ⟨i, v, hfv, hiso⟩ := hpts (genericPoint ((forgetToScheme S).obj (openObj X U.1)))
    let fi : (forgetToScheme S).obj (Y i) ⟶ (forgetToScheme S).obj (openObj X U.1) :=
      (forgetToScheme S).map (f i)
    have : Etale fi := hEt i; have : IsIso (fi.residueFieldMap v) := hiso
    obtain ⟨V, hηV, σ, hσp, -⟩ := exists_open_section_of_residueFieldIso fi v hfv
    let V₀ : U.1.toScheme.Opens := V
    let W : ((forgetToScheme S).obj X).Opens := U.1.ι ''ᵁ V₀
    have hW_ne : (W : Set _).Nonempty := ⟨U.1.ι (genericPoint _), Set.mem_image_of_mem _ hηV⟩
    have hWU : W ≤ U.1 := by rintro _ ⟨u, _, rfl⟩; exact u.2
    let eWV := openObjImageIso X U.1 V
    have := openι_mono X U.1
    have hfac : eWV.hom ≫ openι (openObj X U.1) V = openHom X hWU :=
      (cancel_mono (openι X U.1)).mp (by
        rw [Category.assoc, openObjImageIso_hom_comp, openHom_comp_openι])
    have heWV_fac : (forgetToScheme S).map eWV.hom ≫ V.ι =
        (forgetToScheme S).map (openHom X hWU) := by
      have hVι : (forgetToScheme S).map (openι (openObj X U.1) V) = V.ι :=
        forgetToScheme_map_openι _ V
      rw [← hVι, ← (forgetToScheme S).map_comp, hfac]
    have hsec : ((forgetToScheme S).map eWV.hom ≫ σ) ≫ fi =
        (forgetToScheme S).map (openHom X hWU) :=
      (Category.assoc _ _ _).trans ((congrArg ((forgetToScheme S).map eWV.hom ≫ ·) hσp).trans
        heWV_fac)
    let g : openObj X W ⟶ Y i := homMk ((forgetToScheme S).map eWV.hom ≫ σ)
      ((congrArg (((forgetToScheme S).map eWV.hom ≫ σ) ≫ ·)
          (Over.w ((forget S).map (f i))).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ ((forget S).obj (openObj X U.1)).hom) hsec).trans
            (Over.w ((forget S).map (openHom X hWU))))))
    exact ⟨⟨W, hW_ne⟩, hWU, (smoothOver_hom_ext hsec : g ≫ f i = openHom X hWU) ▸
      R.downward_closed (hle _ (Sieve.ofArrows_mk Y f i)) g⟩
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        obtain ⟨W, hWa, hWb, hWeq⟩ := genericSections.mk_eq_iff.mp hxy
        let a' := P.map (openHom X hWa).op a.2
        let b' := P.map (openHom X hWb).op b.2
        have hEq_ab : (toSheafify J P).app (op (openObj X W.1)) a' =
            (toSheafify J P).app (op (openObj X W.1)) b' := by
          dsimp only [a', b']
          exact ((nat_apply (toSheafify J P) (openHom X hWa).op a.2).symm.trans hWeq).trans
            (nat_apply (toSheafify J P) (openHom X hWb).op b.2)
        obtain ⟨W', hW'W, hEq⟩ :=
          hcover W _ (Presheaf.equalizerSieve_mem J (toSheafify J P) a' b' hEq_ab)
        refine genericSections.mk_eq_iff.mpr ⟨W', hW'W.trans hWa, hW'W.trans hWb, ?_⟩
        have hEq' : P.map (openHom X hW'W).op a' = P.map (openHom X hW'W).op b' := hEq
        simpa only [a', b', ← map_comp_apply, ← op_comp, openHom_comp] using hEq'
  · induction y using Quotient.ind with
    | _ a =>
      obtain ⟨W, hWa, t, ht⟩ := hcover a.1 _ (Presheaf.imageSieve_mem J (toSheafify J P) a.2)
      exact ⟨genericSections.mk W t, genericSections.mk_eq_iff.mpr ⟨W, le_rfl, hWa, by
        rw [openHom_refl, op_id, (sheafify J P).map_id]; exact ht⟩⟩

/-- **Lemma `separable extension` (Section 2, line 529).** If `G` is a Nisnevich sheaf on
`SmoothOver S` that is homotopy invariant in one variable, then `G(k(X)) → \mathcal{S}(G)(k(X))`
is bijective for every smooth integral `X`. -/
theorem bijective_toChainSheaf_genericSections {S : Scheme.{u}} [IsNoetherian S]
    {G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))}
    (hG : IsHomotopyInvariantInOneVariable G.obj)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)] :
    Function.Bijective (genericSectionsMap (toChainSheaf G).hom X) := by
  have hcomp : genericSectionsMap (toChainSheaf G).hom X =
      genericSectionsMap (toSheafify (smoothNisnevichTopology S) (chainPresheaf G.obj)) X ∘
        genericSectionsMap (toChainPresheaf G.obj) X := by
    ext x; rw [toChainSheaf_hom_eq]; exact genericSectionsMap_comp _ _ X x
  rw [hcomp]
  refine (bijective_genericSectionsMap_toSheafify (chainPresheaf G.obj) X).comp ⟨?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        obtain ⟨W, hWa, hWb, hWeq⟩ := genericSections.mk_eq_iff.mp hxy
        have hrel : a1ChainRel G.obj (openObj X W.1)
            (G.obj.map (openHom X hWa).op a.2) (G.obj.map (openHom X hWb).op b.2) := by
          rwa [← toChainPresheaf_eq_iff, ← nat_apply, ← nat_apply]
        suffices hgen : ∀ u v, a1ChainRel G.obj (openObj X W.1) u v →
            genericSections.mk W u = genericSections.mk W v by
          have := hgen _ _ hrel
          rwa [genericSections.mk_restrict, genericSections.mk_restrict] at this
        intro u v huv; induction huv with
        | rel _ _ hstep =>
          obtain ⟨h, h0, h1⟩ := (a1ChainStep_iff G.obj (openObj X W.1) _ _).mp hstep
          rw [← h0, ← h1]; exact hG.genericA1Zero_eq_genericA1One X (genericA1Sections.mk W h)
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro y; induction y using Quotient.ind with
    | _ a =>
      obtain ⟨s, hs⟩ := toChainPresheaf_surjective G.obj (openObj X a.1.1) a.2
      exact ⟨genericSections.mk a.1 s, congrArg (genericSections.mk a.1) hs⟩

/-- Generic splitting on an irreducible closed subset `C ⊆ X` for an étale morphism `p : Y ⟶ X`
with a residue-field isomorphism at a point lying over the generic point of `C`. -/
theorem exists_open_section_on_closed_irred {X Y : Scheme.{u}} (p : Y ⟶ X) [Etale p]
    {C : Set X} (hC_irred : IsIrreducible C) (hC_closed : IsClosed C)
    (v : Y) (hpv : p v = hC_irred.genericPoint) (hiso : IsIso (p.residueFieldMap v)) :
    let Ucomp : X.Opens := ⟨Cᶜ, hC_closed.isOpen_compl⟩
    let Cred := reducedClosedComplement Ucomp.ι
    let ιC := reducedClosedComplementι Ucomp.ι
    ∃ (U' : Cred.Opens) (ηC : Cred) (hηU' : ηC ∈ U') (σ : U'.toScheme ⟶ Limits.pullback ιC p),
      ιC ηC = hC_irred.genericPoint ∧ σ ≫ Limits.pullback.fst ιC p = U'.ι ∧
      (σ ≫ Limits.pullback.snd ιC p) ⟨ηC, hηU'⟩ = v := by
  let Ucomp : X.Opens := ⟨Cᶜ, hC_closed.isOpen_compl⟩
  let Cred : Scheme.{u} := reducedClosedComplement Ucomp.ι
  let ιC : Cred ⟶ X := reducedClosedComplementι Ucomp.ι
  have hrangeC : Set.range ιC = C := by
    rw [range_reducedClosedComplementι, Scheme.Opens.range_ι]; exact compl_compl C
  have hC_gen_cl : closure {hC_irred.genericPoint} = C :=
    hC_irred.closure_genericPoint hC_closed
  have hηC : hC_irred.genericPoint ∈ C :=
    (congrArg (hC_irred.genericPoint ∈ ·) hC_gen_cl).mp (subset_closure rfl)
  obtain ⟨ηC, hηC_eq⟩ : hC_irred.genericPoint ∈ Set.range ιC := hrangeC.symm ▸ hηC
  have : IsIntegral Cred := by
    have : PreirreducibleSpace Cred := ⟨fun u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ ↦ by
      obtain ⟨u', hu', rfl⟩ := ιC.isClosedEmbedding.isInducing.isOpen_iff.mp hu
      obtain ⟨v', hv', rfl⟩ := ιC.isClosedEmbedding.isInducing.isOpen_iff.mp hv
      obtain ⟨z, hzC, hzu, hzv⟩ := hC_irred.2 u' v' hu' hv'
        ⟨ιC a, hrangeC ▸ ⟨a, rfl⟩, ha⟩ ⟨ιC b, hrangeC ▸ ⟨b, rfl⟩, hb⟩
      obtain ⟨w, rfl⟩ : z ∈ Set.range ιC := hrangeC ▸ hzC
      exact ⟨w, trivial, hzu, hzv⟩⟩
    have : IrreducibleSpace Cred := { toNonempty := ⟨ηC⟩ }
    exact isIntegral_of_irreducibleSpace_of_isReduced Cred
  let pC : Limits.pullback ιC p ⟶ Cred := Limits.pullback.fst _ _
  have hηC_gen : ηC = genericPoint Cred := IsGenericPoint.eq (by
    rw [IsGenericPoint, ιC.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
      Set.image_singleton, hηC_eq, hC_gen_cl, ← hrangeC, Set.preimage_range])
    (genericPoint_spec Cred)
  have : IsIso (ιC.residueFieldMap ηC) :=
    @Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks _ _ ιC
      (inferInstance : IsClosedImmersion ιC).toSurjectiveOnStalks _
  let e_η := eqToIso (congrArg X.residueField (hηC_eq.trans hpv.symm))
  let g_η : Spec (Y.residueField v) ⟶ Cred :=
    Spec.map (inv (ιC.residueFieldMap ηC) ≫ e_η.hom ≫ p.residueFieldMap v) ≫
      Cred.fromSpecResidueField ηC
  have hcomm : g_η ≫ ιC = Y.fromSpecResidueField v ≫ p := by
    dsimp only [g_η]
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id_assoc]
    have hspec : ∀ {a b : X} (hab : a = b),
        Spec.map (eqToIso (congrArg X.residueField hab)).hom ≫ X.fromSpecResidueField a =
          X.fromSpecResidueField b := by
      rintro a _ rfl; simp only [eqToIso_refl, Iso.refl_hom, Spec.map_id, Category.id_comp]
    rw [Spec.map_comp_assoc, hspec (hηC_eq.trans hpv.symm)]
  let pt : Spec (Y.residueField v) := ⟨⊥, Ideal.isPrime_bot⟩
  let w := Limits.pullback.lift g_η (Y.fromSpecResidueField v) hcomm pt
  have hpCw : pC w = genericPoint Cred := by
    rw [← hηC_gen]; change (Limits.pullback.lift g_η _ hcomm ≫ Limits.pullback.fst _ _) pt = ηC
    rw [Limits.pullback.lift_fst]; dsimp only [g_η]
    rw [Scheme.Hom.comp_apply]
    have hmem : Cred.fromSpecResidueField ηC
        (Spec.map (inv (ιC.residueFieldMap ηC) ≫ e_η.hom ≫ p.residueFieldMap v) pt) ∈
        Set.range (Cred.fromSpecResidueField ηC) := Set.mem_range_self _
    rwa [Scheme.range_fromSpecResidueField] at hmem
  have hsnd_w : Limits.pullback.snd ιC p w = v := by
    change (Limits.pullback.lift g_η _ hcomm ≫ Limits.pullback.snd _ _) pt = v
    rw [Limits.pullback.lift_snd]
    have hmem : Y.fromSpecResidueField v pt ∈ Set.range (Y.fromSpecResidueField v) :=
      Set.mem_range_self _
    rwa [Scheme.range_fromSpecResidueField] at hmem
  have : IsIso (p.residueFieldMap (Limits.pullback.snd ιC p w)) := by rwa [hsnd_w]
  have : IsIso (pC.residueFieldMap w) :=
    AlgebraicGeometry.Scheme.Pullback.isIso_residueFieldMap_fst w
  obtain ⟨U', hηU', σ, hσp, hσω⟩ := exists_open_section_of_residueFieldIso pC w hpCw
  refine ⟨U', ηC, hηC_gen.symm ▸ hηU', σ, hηC_eq, hσp, ?_⟩
  change Limits.pullback.snd ιC p (σ ⟨ηC, hηC_gen.symm ▸ hηU'⟩) = v
  rw [show (⟨ηC, hηC_gen.symm ▸ hηU'⟩ : U'.toScheme) = ⟨genericPoint Cred, hηU'⟩ from
    Subtype.ext hηC_gen, hσω, hsnd_w]

/-- Over a Noetherian base scheme `S`, every Nisnevich covering family of an object
`X : SmoothOver S` admits a finite Nisnevich subcovering. -/
theorem exists_finset_isNisnevichCovering {S : Scheme.{u}} [IsNoetherian S]
    {X : SmoothOver S} {ι : Type*} {Y : ι → SmoothOver S} (f : ∀ i, Y i ⟶ X)
    (hcov : IsNisnevichCovering f) :
    ∃ s : Finset ι, IsNisnevichCovering (fun i : s ↦ f i.1) := by
  classical
  have := isNoetherian_forgetToScheme X
  obtain ⟨hEt, hpts⟩ := isNisnevichCovering_iff.mp hcov
  suffices hZ : ∀ Z : Closeds ((forgetToScheme S).obj X),
      ∃ s : Finset ι, ∀ z ∈ Z.carrier, ∃ (i : s) (v : (forgetToScheme S).obj (Y i.1)),
        (forgetToScheme S).map (f i.1) v = z ∧
          IsIso (((forgetToScheme S).map (f i.1)).residueFieldMap v) by
    obtain ⟨s, hs⟩ := hZ ⊤
    exact ⟨s, isNisnevichCovering_iff.mpr ⟨fun i ↦ hEt i.1, fun x ↦ hs x trivial⟩⟩
  intro Z
  refine wellFounded_lt.induction (C := fun Z : Closeds ((forgetToScheme S).obj X) ↦
    ∃ s : Finset ι, ∀ z ∈ Z.carrier, ∃ (i : s) (v : (forgetToScheme S).obj (Y i.1)),
      (forgetToScheme S).map (f i.1) v = z ∧
        IsIso (((forgetToScheme S).map (f i.1)).residueFieldMap v)) Z fun Z ih ↦ ?_
  by_cases hZne : Z.carrier.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hZne
    have : NoetherianSpace Z.carrier := NoetherianSpace.set Z.carrier
    let C0 : Set Z.carrier := irreducibleComponent (⟨z₀, hz₀⟩ : Z.carrier)
    have hC0 : C0 ∈ irreducibleComponents Z.carrier :=
      irreducibleComponent_mem_irreducibleComponents _
    let C : Set ((forgetToScheme S).obj X) := Subtype.val '' C0
    have hC_irred : IsIrreducible C := hC0.1.image Subtype.val continuous_subtype_val.continuousOn
    have hC_closed : IsClosed C :=
      (Topology.IsClosedEmbedding.subtypeVal Z.isClosed).isClosedMap _
        (isClosed_of_mem_irreducibleComponents C0 hC0)
    let η := hC_irred.genericPoint
    have hC_gen_cl : closure {η} = C := hC_irred.closure_genericPoint hC_closed
    have hηC : η ∈ C := by rw [← hC_gen_cl]; exact subset_closure rfl
    have hηZ : η ∈ Z.carrier := by rcases hηC with ⟨⟨z, hz⟩, _, rfl⟩; exact hz
    obtain ⟨i₀, v₀, hfv₀, hiso₀⟩ := hpts η
    let Ucomp : ((forgetToScheme S).obj X).Opens := ⟨Cᶜ, hC_closed.isOpen_compl⟩
    let Cred := reducedClosedComplement Ucomp.ι
    let ιC := reducedClosedComplementι Ucomp.ι
    have hrangeC : Set.range ιC = C := by
      rw [range_reducedClosedComplementι, Scheme.Opens.range_ι]; exact compl_compl C
    have : Etale ((forgetToScheme S).map (f i₀)) := hEt i₀
    obtain ⟨U', ηC, hηU', σ, hηC_eq, hσp, -⟩ :=
      exists_open_section_on_closed_irred ((forgetToScheme S).map (f i₀)) hC_irred hC_closed v₀
        hfv₀ hiso₀
    let Z₁ : Closeds ((forgetToScheme S).obj X) :=
      ⟨closure (Z.carrier \ C) ∪ (ιC '' (U' : Set Cred)ᶜ),
        isClosed_closure.union (ιC.isClosedEmbedding.isClosedMap _ U'.isOpen.isClosed_compl)⟩
    have hZ₁_lt : Z₁ < Z := lt_of_le_of_ne (by
      rintro z (hz | ⟨y, _, rfl⟩)
      · exact Z.isClosed.closure_subset_iff.mpr Set.sdiff_subset hz
      · rcases (hrangeC ▸ Set.mem_range_self y : ιC y ∈ C) with ⟨⟨_, hw⟩, _, rfl⟩; exact hw)
      fun heq ↦ by
        rcases (heq.symm ▸ hηZ : η ∈ Z₁.carrier) with hcl | ⟨y, hy, hyη⟩
        · let K : Set ((forgetToScheme S).obj X) :=
            Subtype.val '' (⋃₀ (irreducibleComponents Z.carrier \ {C0}))
          have hK_closed : IsClosed K :=
            (Topology.IsClosedEmbedding.subtypeVal Z.isClosed).isClosedMap _
              ((NoetherianSpace.finite_irreducibleComponents.subset
                Set.sdiff_subset).isClosed_sUnion
                  fun D hD ↦ isClosed_of_mem_irreducibleComponents D hD.1)
          have hsubK : Z.carrier \ C ⊆ K := fun z ⟨hzZ, hzC⟩ ↦
            ⟨⟨z, hzZ⟩, ⟨irreducibleComponent ⟨z, hzZ⟩,
              ⟨irreducibleComponent_mem_irreducibleComponents _, fun he ↦
                hzC ⟨⟨z, hzZ⟩, he ▸ mem_irreducibleComponent, rfl⟩⟩,
              mem_irreducibleComponent⟩, rfl⟩
          have hηK : η ∈ K := hK_closed.closure_subset_iff.mpr hsubK hcl
          rcases hηK with ⟨y, ⟨D, ⟨hD_ic, hD_ne⟩, hηD⟩, hval⟩
          have hD_cl : IsClosed (Subtype.val '' D) :=
            (Topology.IsClosedEmbedding.subtypeVal Z.isClosed).isClosedMap _
              (isClosed_of_mem_irreducibleComponents D hD_ic)
          have hC_sub : C ⊆ Subtype.val '' D := by
            rw [← hC_gen_cl]
            exact hD_cl.closure_subset_iff.mpr
              (Set.singleton_subset_iff.mpr
                ⟨⟨η, hηZ⟩, (show (⟨η, hηZ⟩ : Z.carrier) = y from Subtype.ext hval.symm) ▸ hηD,
                  rfl⟩)
          have hC0_sub : C0 ⊆ D := fun x hx ↦ by
            obtain ⟨w, hwD, hwx⟩ := hC_sub ⟨x, hx, rfl⟩; exact Subtype.ext hwx ▸ hwD
          exact hD_ne (Set.Subset.antisymm (hC0.2 hD_ic.1 hC0_sub) hC0_sub)
        · exact hy (ιC.isClosedEmbedding.injective (hyη.trans hηC_eq.symm) ▸ hηU')
    obtain ⟨s, hs⟩ := ih Z₁ hZ₁_lt
    refine ⟨insert i₀ s, fun z hzZ ↦ ?_⟩
    by_cases hzZ₁ : z ∈ Z₁.carrier
    · obtain ⟨⟨i, hi⟩, v, hfv, hiso⟩ := hs z hzZ₁
      exact ⟨⟨i, Finset.mem_insert_of_mem hi⟩, v, hfv, hiso⟩
    · have hzC : z ∈ C := by by_contra h; exact hzZ₁ (Or.inl (subset_closure ⟨hzZ, h⟩))
      obtain ⟨y, rfl⟩ : z ∈ Set.range ιC := hrangeC ▸ hzC
      have hyU' : y ∈ U' := by by_contra h; exact hzZ₁ (Or.inr ⟨y, h, rfl⟩)
      let y' : U'.toScheme := ⟨y, hyU'⟩
      let k := σ ≫ Limits.pullback.snd ιC ((forgetToScheme S).map (f i₀))
      have hk_fac : k ≫ (forgetToScheme S).map (f i₀) = U'.ι ≫ ιC := by
        dsimp only [k]; rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hσp]
      refine ⟨⟨i₀, Finset.mem_insert_self i₀ s⟩, k y',
        by change (k ≫ (forgetToScheme S).map (f i₀)) y' = ιC y; rw [hk_fac]; rfl, ?_⟩
      have hiso1 : IsIso (ιC.residueFieldMap (U'.ι y')) :=
        @Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks _ _ ιC
          (inferInstance : IsClosedImmersion ιC).toSurjectiveOnStalks _
      have : IsOpenImmersion U'.ι := U'.instIsOpenImmersionι
      have hiso2 : IsIso (U'.ι.residueFieldMap y') := inferInstance
      have : IsIso ((k ≫ (forgetToScheme S).map (f i₀)).residueFieldMap y') := by
        rw [hk_fac, Scheme.residueFieldMap_comp]
        exact IsIso.comp_isIso' hiso1 hiso2
      exact Scheme.Hom.isIso_residueFieldMap_of_comp k ((forgetToScheme S).map (f i₀)) y'
  · exact ⟨∅, fun z hz ↦ False.elim (hZne ⟨z, hz⟩)⟩

private lemma exists_filtered_joint_hom {J : Type w} [SmallCategory J] [IsFiltered J]
    {ι : Type*} [Finite ι] {j₀ : J} (P : ι → ∀ {j : J}, (j₀ ⟶ j) → Prop)
    (hmono : ∀ {i j k} {u : j₀ ⟶ j} (v : j ⟶ k), P i u → P i (u ≫ v))
    (hex : ∀ i, ∃ (j : J) (u : j₀ ⟶ j), P i u) : ∃ (j : J) (u : j₀ ⟶ j), ∀ i, P i u := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices hS : ∀ s : Finset ι, ∃ (j : J) (u : j₀ ⟶ j), ∀ i ∈ s, P i u by
    obtain ⟨j, u, hu⟩ := hS Finset.univ; exact ⟨j, u, fun i ↦ hu i (Finset.mem_univ i)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨j₀, 𝟙 j₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert a s _ ih =>
    obtain ⟨k₁, u₁, hu₁⟩ := ih; obtain ⟨k₂, u₂, hu₂⟩ := hex a
    obtain ⟨k₃, q₁, q₂, hq⟩ := IsFiltered.span u₁ u₂
    refine ⟨k₃, u₁ ≫ q₁, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rw [hq]; exact hmono q₂ hu₂
    · exact hmono q₁ (hu₁ i hi')

/-- Over a Noetherian base scheme `S`, the presheaf colimit of any filtered diagram of Nisnevich
sheaves on `SmoothOver S` is already a Nisnevich sheaf. -/
theorem isSheaf_colimit_presheaf_of_isFiltered {S : Scheme.{u}} [IsNoetherian S]
    {J : Type w} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Sheaf (smoothNisnevichTopology S) (Type (max w (u + 1))))
    (c : Limits.Cocone (D ⋙ sheafToPresheaf (smoothNisnevichTopology S) (Type (max w (u + 1)))))
    (hc : Limits.IsColimit c) : Presheaf.IsSheaf (smoothNisnevichTopology S) c.pt := by
  classical
  rw [isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf (smoothNisnevichPrecoverage S).toGrothendieck c.pt
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  let evalColim (U : SmoothOver S) := Limits.isColimitOfPreserves ((evaluation _ _).obj (op U)) hc
  have hc_nat : ∀ (j : J) {U V : SmoothOver S} (g : V ⟶ U) (s : (D.obj j).obj.obj (op U)),
      c.pt.map g.op ((c.ι.app j).app (op U) s) =
        (c.ι.app j).app (op V) ((D.obj j).obj.map g.op s) := fun j _ _ g s ↦ nat_apply _ g.op s
  have hc_w : ∀ {a b : J} (u : a ⟶ b) (U : SmoothOver S) (s : (D.obj a).obj.obj (op U)),
      (c.ι.app b).app (op U) ((D.map u).hom.app (op U) s) = (c.ι.app a).app (op U) s :=
    fun u U s ↦ congrArg (fun η ↦ η.app (op U) s) (c.w u)
  have hcoeq : ∀ {j₀ : J} (U : SmoothOver S) (x₁ x₂ : (D.obj j₀).obj.obj (op U)),
      (c.ι.app j₀).app (op U) x₁ = (c.ι.app j₀).app (op U) x₂ →
      ∃ (k : J) (u : j₀ ⟶ k), (D.map u).hom.app (op U) x₁ = (D.map u).hom.app (op U) x₂ := by
    intro j₀ U x₁ x₂ heq
    obtain ⟨j, u₁, u₂, hu⟩ := (Limits.Types.FilteredColimit.isColimit_eq_iff _ (evalColim U)).mp heq
    change (D.map u₁).hom.app (op U) x₁ = (D.map u₂).hom.app (op U) x₂ at hu
    let v := IsFiltered.coeqHom u₁ u₂
    refine ⟨IsFiltered.coeq u₁ u₂, u₁ ≫ v, ?_⟩
    calc (D.map (u₁ ≫ v)).hom.app _ x₁ = (D.map v).hom.app _ ((D.map u₁).hom.app _ x₁) := by
          rw [D.map_comp]; rfl
      _ = (D.map v).hom.app _ ((D.map u₂).hom.app _ x₂) := congrArg _ hu
      _ = (D.map (u₂ ≫ v)).hom.app _ x₂ := by rw [D.map_comp]; rfl
      _ = (D.map (u₁ ≫ v)).hom.app _ x₂ := by rw [IsFiltered.coeq_condition u₁ u₂]
  have hfin : ∀ {X : SmoothOver S} {ι : Type (u + 1)} [Finite ι] {Y : ι → SmoothOver S}
      (f : ∀ i, Y i ⟶ X), IsNisnevichCovering f →
      Presieve.IsSheafFor c.pt (Presieve.ofArrows Y f) := by
    intro X ι hfinι Y f hcov
    have hEt := (isNisnevichCovering_iff.mp hcov).1
    have : ∀ i j, Limits.HasPullback (f i) (f j) := fun i j ↦
      have : Etale ((forget S).map (f i)).left := hEt i
      hasPullback_of_smooth_left (f i) (f j)
    have : (Presieve.ofArrows Y f).HasPairwisePullbacks :=
      ⟨fun {_ _} {g₁} h₁ {g₂} _ ↦ by
        have : Etale ((forget S).map g₁).left := by rcases h₁ with ⟨i⟩; exact hEt i
        exact hasPullback_of_smooth_left g₁ g₂⟩
    rw [Presieve.isSheafFor_arrows_iff_pullbacks]
    intro x hcompat
    let : Fintype ι := Fintype.ofFinite ι
    have hmem := ofArrows_mem_smoothNisnevichPrecoverage_iff.mpr hcov
    choose jOf yOf hyOf using fun i ↦
      Limits.Types.jointly_surjective_of_isColimit (evalColim (Y i)) (x i)
    obtain ⟨j₀, hα⟩ := IsFiltered.sup_objs_exists (Finset.univ.image jOf)
    let α (i : ι) : jOf i ⟶ j₀ := (hα (Finset.mem_image_of_mem jOf (Finset.mem_univ i))).some
    let y₀ (i : ι) := (D.map (α i)).hom.app (op (Y i)) (yOf i)
    have hy₀ (i : ι) : (c.ι.app j₀).app (op (Y i)) (y₀ i) = x i :=
      (hc_w (α i) (Y i) (yOf i)).trans (hyOf i)
    obtain ⟨j₃, u₀, hu₀⟩ := exists_filtered_joint_hom (ι := ι × ι) (j₀ := j₀)
      (fun p {j} u ↦
        (D.obj j).obj.map (Limits.pullback.fst (f p.1) (f p.2)).op
          ((D.map u).hom.app (op (Y p.1)) (y₀ p.1)) =
        (D.obj j).obj.map (Limits.pullback.snd (f p.1) (f p.2)).op
          ((D.map u).hom.app (op (Y p.2)) (y₀ p.2)))
      (fun {p _ _ u} v hp ↦ by
        have hs : ∀ i, (D.map (u ≫ v)).hom.app (op (Y i)) (y₀ i) =
            (D.map v).hom.app (op (Y i)) ((D.map u).hom.app (op (Y i)) (y₀ i)) := fun i ↦ by
          rw [D.map_comp]; rfl
        rw [hs p.1, hs p.2, nat_apply (D.map v).hom, nat_apply (D.map v).hom, hp])
      (fun ⟨i₁, i₂⟩ ↦ by
        obtain ⟨k, u, hu⟩ := hcoeq (Limits.pullback (f i₁) (f i₂))
          ((D.obj j₀).obj.map (Limits.pullback.fst (f i₁) (f i₂)).op (y₀ i₁))
          ((D.obj j₀).obj.map (Limits.pullback.snd (f i₁) (f i₂)).op (y₀ i₂))
          (by rw [← hc_nat j₀, ← hc_nat j₀, hy₀ i₁, hy₀ i₂]; exact hcompat i₁ i₂)
        exact ⟨k, u, by rwa [nat_apply (D.map u).hom, nat_apply (D.map u).hom]⟩)
    have hsh₃ : Presieve.IsSheafFor (D.obj j₃).obj (Presieve.ofArrows Y f) :=
      (Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange _).mp
        ((isSheaf_iff_isSheaf_of_type _ _).mp (D.obj j₃).2) _ hmem
    rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hsh₃
    obtain ⟨t₃, ht₃, -⟩ := hsh₃ (fun i ↦ (D.map u₀).hom.app (op (Y i)) (y₀ i))
      (fun i₁ i₂ ↦ hu₀ (i₁, i₂))
    refine ⟨(c.ι.app j₃).app (op X) t₃, fun i ↦ by
        rw [hc_nat j₃, ht₃ i]; exact (hc_w u₀ (Y i) (y₀ i)).trans (hy₀ i), fun t' ht' ↦ ?_⟩
    obtain ⟨k₁, s₁, hs₁⟩ := Limits.Types.jointly_surjective_of_isColimit (evalColim X) t'
    change (c.ι.app k₁).app (op X) s₁ = t' at hs₁
    let k := IsFiltered.max j₃ k₁
    let u₁ := (D.map (IsFiltered.leftToMax j₃ k₁)).hom.app (op X) t₃
    let u₂ := (D.map (IsFiltered.rightToMax j₃ k₁)).hom.app (op X) s₁
    obtain ⟨m, q, hq⟩ := exists_filtered_joint_hom (ι := ι) (j₀ := k)
      (fun i {m} q ↦ (D.obj m).obj.map (f i).op ((D.map q).hom.app (op X) u₁) =
        (D.obj m).obj.map (f i).op ((D.map q).hom.app (op X) u₂))
      (fun {_ _ _ q} r hqm ↦ by
        have hs : ∀ z, (D.map (q ≫ r)).hom.app (op X) z =
            (D.map r).hom.app (op X) ((D.map q).hom.app (op X) z) :=
          fun _ ↦ by rw [D.map_comp]; rfl
        rw [hs u₁, hs u₂, nat_apply (D.map r).hom, nat_apply (D.map r).hom, hqm])
      (fun i ↦ by
        have h1 : (c.ι.app k).app (op (Y i)) ((D.obj k).obj.map (f i).op u₁) = x i := by
          rw [← hc_nat k, hc_w _ X t₃, hc_nat j₃, ht₃ i]
          exact (hc_w u₀ (Y i) (y₀ i)).trans (hy₀ i)
        have h2 : (c.ι.app k).app (op (Y i)) ((D.obj k).obj.map (f i).op u₂) = x i := by
          rw [← hc_nat k, hc_w _ X s₁, hs₁, ht' i]
        obtain ⟨m, r, hr⟩ := hcoeq (Y i)
          ((D.obj k).obj.map (f i).op u₁) ((D.obj k).obj.map (f i).op u₂) (h1.trans h2.symm)
        exact ⟨m, r, by rwa [nat_apply (D.map r).hom, nat_apply (D.map r).hom]⟩)
    have hshm : Presieve.IsSheafFor (D.obj m).obj (Presieve.ofArrows Y f) :=
      (Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange _).mp
        ((isSheaf_iff_isSheaf_of_type _ _).mp (D.obj m).2) _ hmem
    rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hshm
    have hu_eq : (D.map q).hom.app (op X) u₁ = (D.map q).hom.app (op X) u₂ :=
      (hshm (fun i ↦ (D.obj m).obj.map (f i).op ((D.map q).hom.app (op X) u₁)) (fun _ _ ↦ by
        rw [← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp,
          Limits.pullback.condition])).unique (fun _ ↦ rfl) (fun i ↦ (hq i).symm)
    exact (((hc_w q X u₂).trans (hc_w _ X s₁)).trans hs₁).symm.trans
      ((congrArg ((c.ι.app m).app (op X)) hu_eq.symm).trans ((hc_w q X u₁).trans (hc_w _ X t₃)))
  intro X R hR
  obtain ⟨E, rfl⟩ := R.exists_eq_preZeroHypercover
  obtain ⟨s, hs⟩ := exists_finset_isNisnevichCovering E.f
    (ofArrows_mem_smoothNisnevichPrecoverage_iff.mp hR)
  rw [Presieve.isSheafFor_iff_generate]
  refine Presieve.isSheafFor_subsieve c.pt
    (S := Sieve.generate (Presieve.ofArrows (fun i : s ↦ E.X i.1) (fun i : s ↦ E.f i.1)))
    (Sieve.generate_mono (by rintro Z _ ⟨i⟩; exact ⟨i.1⟩)) fun W g ↦ ?_
  have : ∀ i : s, Limits.HasPullback (E.f i.1) g := fun i ↦
    have : Etale ((forget S).map (E.f i.1)).left := (isNisnevichCovering_iff.mp hs).1 i
    hasPullback_of_smooth_left (E.f i.1) g
  rw [← Sieve.pullbackArrows_comm, ← Presieve.isSheafFor_iff_generate, ← Presieve.ofArrows_pullback]
  exact hfin (fun i : s ↦ Limits.pullback.snd (E.f i.1) g)
    (ofArrows_mem_smoothNisnevichPrecoverage_iff.mp
      (Precoverage.IsStableUnderBaseChange.mem_coverings_of_isPullback
        (J := smoothNisnevichPrecoverage S) (fun i : s ↦ E.f i.1)
        (ofArrows_mem_smoothNisnevichPrecoverage_iff.mpr hs) g
        (fun i : s ↦ Limits.pullback.snd (E.f i.1) g) (fun i : s ↦ Limits.pullback.fst (E.f i.1) g)
        (fun i ↦ (IsPullback.of_hasPullback (E.f i.1) g).flip)))

/-- Over a Noetherian base scheme `S`, the forgetful functor from Nisnevich sheaves to presheaves
creates sequential colimits of the `chainSheafDiagram`. -/
@[instance_reducible]
noncomputable def createsColimitChainSheafDiagram {S : Scheme.{u}} [IsNoetherian S]
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    CreatesColimit (chainSheafDiagram F)
      (sheafToPresheaf (smoothNisnevichTopology S) (Type (u + 1))) :=
  Sheaf.createsColimitOfIsSheaf (chainSheafDiagram F)
    (fun c hc ↦ isSheaf_colimit_presheaf_of_isFiltered (chainSheafDiagram F) c hc)

/-- Every section of `(a1LimitSheaf F)(X)` over a Noetherian base lifts to some finite iterate
`(chainSheafIter F n)(X)`. -/
theorem exists_chainSheafIter_of_a1LimitSheaf {S : Scheme.{u}} [IsNoetherian S]
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (X : SmoothOver S)
    (s : (a1LimitSheaf F).obj.obj (op X)) :
    ∃ (n : ℕ) (t : (chainSheafIter F n).obj.obj (op X)),
      (chainSheafIterToA1Limit F n).hom.app (op X) t = s := by
  have := createsColimitChainSheafDiagram F
  exact Limits.Types.jointly_surjective_of_isColimit
    (Limits.isColimitOfPreserves ((evaluation _ _).obj (op X))
      (Limits.isColimitOfPreserves (sheafToPresheaf _ _) (Limits.colimit.isColimit _))) s

/-- Two sections in `(chainSheafIter F n)(X)` map to the same element of `(a1LimitSheaf F)(X)`
if and only if they agree in `(chainSheafIter F m)(X)` for some `m ≥ n`. -/
theorem chainSheafIterToA1Limit_eq_iff {S : Scheme.{u}} [IsNoetherian S]
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (X : SmoothOver S)
    {n : ℕ} {a b : (chainSheafIter F n).obj.obj (op X)} :
    (chainSheafIterToA1Limit F n).hom.app (op X) a =
        (chainSheafIterToA1Limit F n).hom.app (op X) b ↔
      ∃ (m : ℕ) (h : n ≤ m),
        (chainSheafTransition F h).hom.app (op X) a =
          (chainSheafTransition F h).hom.app (op X) b := by
  have := createsColimitChainSheafDiagram F
  have hcolim := Limits.isColimitOfPreserves
    ((evaluation (SmoothOver S)ᵒᵖ (Type (u + 1))).obj (op X))
    (Limits.isColimitOfPreserves (sheafToPresheaf (smoothNisnevichTopology S) (Type (u + 1)))
      (Limits.colimit.isColimit (chainSheafDiagram F)))
  refine ⟨fun heq ↦ ?_, fun ⟨m, h, heq⟩ ↦ ?_⟩
  · obtain ⟨m, f₁, _, hf⟩ := (Limits.Types.FilteredColimit.isColimit_eq_iff _ hcolim).mp heq
    exact ⟨m, leOfHom f₁, hf⟩
  · have hw := congrArg (fun η ↦ η.hom.app (op X))
      (chainSheafTransition_comp_chainSheafIterToA1Limit F h)
    exact (congrArg (fun f : (chainSheafIter F n).obj.obj (op X) ⟶
        (a1LimitSheaf F).obj.obj (op X) ↦ f a) hw.symm).trans
      ((congrArg ((chainSheafIterToA1Limit F m).hom.app (op X)) heq).trans
        (congrArg (fun f : (chainSheafIter F n).obj.obj (op X) ⟶
          (a1LimitSheaf F).obj.obj (op X) ↦ f b) hw))

/-- **Balwe–Hogadi–Sawant Theorem 2.13.** For any Nisnevich sheaf `F` on `SmoothOver S` over a
Noetherian base scheme `S`, the $\mathbb{A}^1$-limit sheaf $\mathcal{L}(F)$ is
$\mathbb{A}^1$-invariant. -/
theorem isA1Invariant_a1LimitSheaf {S : Scheme.{u}} [IsNoetherian S]
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    IsA1Invariant (a1LimitSheaf F).obj := by
  rw [isA1Invariant_iff]
  intro X h
  obtain ⟨n, hₙ, rfl⟩ := exists_chainSheafIter_of_a1LimitSheaf F (X ⨯ affineLine S) h
  let sₙ := (chainSheafIter F n).obj.map (a1ZeroSection X).op hₙ
  refine ⟨(chainSheafIterToA1Limit F n).hom.app (op X) sₙ, ?_⟩
  have hhom := toChainSheaf_map_eq_of_homotopy (chainSheafIter F n) (X ⨯ affineLine S)
    ((chainSheafIter F n).obj.map (a1MulHomotopy X).op hₙ)
  rw [← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp,
    a1ZeroSection_comp_a1MulHomotopy, a1OneSection_comp_a1MulHomotopy, op_id,
    (chainSheafIter F n).obj.map_id] at hhom
  have hstep : (chainSheafStep F n).hom.app (op (X ⨯ affineLine S))
      ((chainSheafIter F n).obj.map Limits.prod.fst.op sₙ) =
      (chainSheafStep F n).hom.app (op (X ⨯ affineLine S)) hₙ := by
    dsimp only [sₙ]; rw [← map_comp_apply, ← op_comp]; exact hhom
  have hfac := chainSheafStep_comp_chainSheafIterToA1Limit F n
  have hL : (chainSheafIterToA1Limit F (n + 1)).hom.app (op (X ⨯ affineLine S))
      ((chainSheafStep F n).hom.app (op (X ⨯ affineLine S))
        ((chainSheafIter F n).obj.map Limits.prod.fst.op sₙ)) =
      (a1LimitSheaf F).obj.map Limits.prod.fst.op
        ((chainSheafIterToA1Limit F n).hom.app (op X) sₙ) :=
    (congrArg (fun η : chainSheafIter F n ⟶ a1LimitSheaf F ↦
        η.hom.app (op (X ⨯ affineLine S))
          ((chainSheafIter F n).obj.map Limits.prod.fst.op sₙ)) hfac).trans
      (nat_apply (chainSheafIterToA1Limit F n).hom Limits.prod.fst.op sₙ).symm
  exact hL.symm.trans ((congrArg ((chainSheafIterToA1Limit F (n + 1)).hom.app _) hstep).trans
    (congrArg (fun η ↦ η.hom.app (op (X ⨯ affineLine S)) hₙ) hfac))

end

end SmoothOver

end AlgebraicGeometry
