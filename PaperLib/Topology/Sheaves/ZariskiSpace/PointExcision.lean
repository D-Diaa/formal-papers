module

public import PaperLib.Topology.Sheaves.SectionSupport.Pullback
public import PaperLib.Topology.Sheaves.ZariskiSpace.Basic
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.LocalCohomology.Basic
public import TauCeti.Topology.Sheaves.SupportedCohomology

import PaperLib.Topology.Sheaves.SectionSupport.Basic
import PaperLib.Topology.Sets.SpecializationClosure.Noetherian
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Algebra.Homology.Ext.AcyclicResolution
import TauCeti.CategoryTheory.Abelian.Injective.Resolution
import TauCeti.Topology.Sheaves.Flasque.Basic
import TauCeti.Topology.Sheaves.Flasque.Locality
import TauCeti.Topology.Sheaves.Functors

/-!
# Pullback Along Generalization-Stable Subsets and Grothendieck's Local Point-Excision Theorem

This module develops Grothendieck's local point-excision theory for sheaves of abelian groups on
quasi-sober Noetherian spaces (and in particular Zariski spaces):

1. **Sheaf and flasque permanence under generalization-stable pullback**: for a quasi-sober
   Noetherian space `X` and any subset `Y ⊆ X` stable under generalization
   (`StableUnderGeneralization Y`) with subspace inclusion `j : TopCat.of Y ⟶ X`, the presheaf
   pullback `(TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj` of any abelian sheaf `F`
   on `X` is already a sheaf
   (`PaperLib.TopCat.Sheaf.isSheaf_presheafPullback_of_stableUnderGeneralization`),
   and sheaf pullback preserves flasqueness
   (`PaperLib.TopCat.Sheaf.isFlasque_sheafPullback_of_stableUnderGeneralization`).
2. **Point-excision on supported sections**: for a closed point `p : X`
   (`hp : IsClosed ({p} : Set X)`) with generization locus
   `Y := PaperLib.TopologicalSpace.generizationLocus p` and focal point
   `p₀ := ⟨p, mem_generizationLocus_self p⟩`, pulling back global sections identifies
   `F.supportedSections ⟨{p}, hp⟩ ⊤` naturally with
   `((TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj F).supportedSections ⟨{p₀}, ...⟩ ⊤`
   (`PaperLib.CategoryTheory.Sheaf.supportedSectionsPointAddEquiv`,
   `PaperLib.CategoryTheory.Sheaf.supportedSectionsPointNatIso`).
3. **Point-excision on local cohomology**: using an injective resolution `I^•` of `F` on `X` and
   its flasque pullback `j⁻¹ I^•` on `X_p`, cohomology with point support identifies with local
   cohomology at `p₀` on `X_p` in every degree `i : ℕ`
   (`PaperLib.CategoryTheory.Sheaf.supportedHPointAddEquiv`).
4. **Disjoint closed union and finite closed-point vanishing**:
   `PaperLib.CategoryTheory.Sheaf.subsingleton_supportedH_sup_of_disjoint` and
   `PaperLib.CategoryTheory.Sheaf.subsingleton_supportedH_finset_of_closedPoints`,
   together with a concrete `[Nontrivial]` point-excision witness on `PrimeSpectrum ℤ`.

## Main declarations

- `PaperLib.TopCat.Sheaf.isSheaf_presheafPullback_of_stableUnderGeneralization`: presheaf pullback
  along a generalization-stable subset of a quasi-sober Noetherian space is already a sheaf.
- `PaperLib.TopCat.Sheaf.isFlasque_sheafPullback_of_stableUnderGeneralization`: sheaf pullback
  along a generalization-stable subset of a quasi-sober Noetherian space preserves flasqueness.
- `PaperLib.CategoryTheory.Sheaf.supportedSectionsPointAddEquiv`,
  `PaperLib.CategoryTheory.Sheaf.supportedSectionsPointNatIso`: natural point-excision isomorphism
  on sections supported at a closed point.
- `PaperLib.CategoryTheory.Sheaf.supportedHPointAddEquiv`: Grothendieck's local point-excision
  isomorphism $H^i_{\{p\}}(X, F) \simeq H^i_{\{p_0\}}(X_p, j^{-1} F)$ for all $i \in \mathbb{N}$.
- `PaperLib.CategoryTheory.Sheaf.subsingleton_supportedH_sup_of_disjoint`,
  `PaperLib.CategoryTheory.Sheaf.subsingleton_supportedH_finset_of_closedPoints`: vanishing of
  supported cohomology on disjoint closed unions and finite sets of closed points.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace PaperLib.TopologicalSpace

universe u

namespace PaperLib

namespace TopCat.Sheaf

open TopCat.Presheaf

section PullbackColimitHelpers

private lemma isFiltered_costructuredArrow {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (V : Opens Y₀) : IsFiltered (CostructuredArrow (Opens.map j).op (op V)) where
  cocone_objs A B := by
    refine ⟨CostructuredArrow.mk (Y := op (A.left.unop ⊓ B.left.unop))
        (homOfLE (le_inf A.hom.unop.le B.hom.unop.le :
          V ≤ (Opens.map j).obj (A.left.unop ⊓ B.left.unop))).op,
      CostructuredArrow.homMk (homOfLE inf_le_left).op (Subsingleton.elim _ _),
      CostructuredArrow.homMk (homOfLE inf_le_right).op (Subsingleton.elim _ _), True.intro⟩
  cocone_maps {A B} f g := ⟨B, 𝟙 B, by ext; exact Subsingleton.elim _ _⟩
  nonempty := ⟨CostructuredArrow.mk (Y := op (⊤ : Opens X))
    (homOfLE (le_top : V ≤ (Opens.map j).obj (⊤ : Opens X))).op⟩

private lemma presheaf_map_comp_apply {Y₀ : TopCat.{u}}
    (P : TopCat.Presheaf AddCommGrpCat.{u} Y₀) {A B C : Opens Y₀} (f : A ⟶ B) (g : B ⟶ C)
    (s : P.obj (op C)) : P.map f.op (P.map g.op s) = P.map (f ≫ g).op s := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp]

private lemma presheaf_map_congr {Y₀ : TopCat.{u}}
    (P : TopCat.Presheaf AddCommGrpCat.{u} Y₀) {A B : Opens Y₀} (f g : A ⟶ B)
    (s : P.obj (op B)) : P.map f.op s = P.map g.op s := by
  rw [Subsingleton.elim f g]

private noncomputable def pullbackUnitApp {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) (U : Opens X) :
    F.obj.obj (op U) ⟶
      ((TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj).obj
        (op ((Opens.map j).obj U)) :=
  ((Opens.map j).op.leftKanExtensionUnit F.obj).app (op U)

private noncomputable def pullbackSec {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) {U : Opens X} {V : Opens Y₀}
    (hUV : V ≤ (Opens.map j).obj U) (t : F.obj.obj (op U)) :
    ((TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj).obj (op V) :=
  (((TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj).map (homOfLE hUV).op)
    (pullbackUnitApp j F U t)

private lemma pullbackSec_zero {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) {U : Opens X} {V : Opens Y₀}
    (hUV : V ≤ (Opens.map j).obj U) : pullbackSec j F hUV 0 = 0 := by
  dsimp only [pullbackSec]
  rw [map_zero, map_zero]

private lemma pullbackSec_sub {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) {U : Opens X} {V : Opens Y₀}
    (hUV : V ≤ (Opens.map j).obj U) (t₁ t₂ : F.obj.obj (op U)) :
    pullbackSec j F hUV t₁ - pullbackSec j F hUV t₂ = pullbackSec j F hUV (t₁ - t₂) := by
  dsimp only [pullbackSec]
  rw [map_sub, map_sub]

private lemma pullbackSec_res_left {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) {U' U : Opens X} (hU'U : U' ≤ U) {V : Opens Y₀}
    (hUV' : V ≤ (Opens.map j).obj U') (hUV : V ≤ (Opens.map j).obj U)
    (t : F.obj.obj (op U)) :
    pullbackSec j F hUV' (F.obj.map (homOfLE hU'U).op t) = pullbackSec j F hUV t := by
  dsimp only [pullbackSec]
  let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj
  have hnat : F.obj.map (homOfLE hU'U).op ≫ pullbackUnitApp j F U' =
      pullbackUnitApp j F U ≫ P.map ((Opens.map j).map (homOfLE hU'U)).op :=
    ((Opens.map j).op.leftKanExtensionUnit F.obj).naturality (homOfLE hU'U).op
  have hnat_app := ConcreteCategory.congr_hom hnat t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat_app
  rw [hnat_app, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

private lemma pullbackSec_res_right {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) {U : Opens X} {V' V : Opens Y₀} (hV'V : V' ≤ V)
    (hUV : V ≤ (Opens.map j).obj U) (t : F.obj.obj (op U)) :
    ((TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj).map (homOfLE hV'V).op
        (pullbackSec j F hUV t) =
      pullbackSec j F (hV'V.trans hUV) t := by
  dsimp only [pullbackSec]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

private lemma pullbackSec_surjective {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) (V : Opens Y₀)
    (s : ((TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj).obj (op V)) :
    ∃ (U : Opens X) (hUV : V ≤ (Opens.map j).obj U) (t : F.obj.obj (op U)),
      pullbackSec j F hUV t = s := by
  have : IsFiltered (CostructuredArrow (Opens.map j).op (op V)) :=
    isFiltered_costructuredArrow j V
  have hc : IsColimit
      ((Functor.LeftExtension.mk _ ((Opens.map j).op.leftKanExtensionUnit F.obj)).coconeAt
        (op V)) :=
    Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (Opens.map j).op F.obj (op V)
  obtain ⟨⟨⟨U⟩, ⟨⟨⟩⟩, h⟩, t, ht⟩ := CategoryTheory.Limits.Concrete.isColimit_exists_rep _ hc s
  refine ⟨U, h.unop.le, t, ?_⟩
  have hhom : h = (homOfLE h.unop.le).op := Subsingleton.elim _ _
  dsimp only [pullbackSec, pullbackUnitApp]
  rw [← hhom]
  exact ht

private lemma pullbackSec_eq_iff {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) {U₁ U₂ : Opens X} {V : Opens Y₀}
    (h₁ : V ≤ (Opens.map j).obj U₁) (h₂ : V ≤ (Opens.map j).obj U₂)
    (t₁ : F.obj.obj (op U₁)) (t₂ : F.obj.obj (op U₂)) :
    pullbackSec j F h₁ t₁ = pullbackSec j F h₂ t₂ ↔
      ∃ (W : Opens X) (hWU₁ : W ≤ U₁) (hWU₂ : W ≤ U₂),
        V ≤ (Opens.map j).obj W ∧
          F.obj.map (homOfLE hWU₁).op t₁ = F.obj.map (homOfLE hWU₂).op t₂ := by
  constructor
  · intro heq
    have : IsFiltered (CostructuredArrow (Opens.map j).op (op V)) :=
      isFiltered_costructuredArrow j V
    have hc : IsColimit
        ((Functor.LeftExtension.mk _ ((Opens.map j).op.leftKanExtensionUnit F.obj)).coconeAt
          (op V)) :=
      Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (Opens.map j).op F.obj (op V)
    let A₁ : CostructuredArrow (Opens.map j).op (op V) :=
      CostructuredArrow.mk (Y := op U₁) (homOfLE h₁).op
    let A₂ : CostructuredArrow (Opens.map j).op (op V) :=
      CostructuredArrow.mk (Y := op U₂) (homOfLE h₂).op
    obtain ⟨B, f₁, f₂, hB⟩ :=
      CategoryTheory.Limits.Concrete.isColimit_exists_of_rep_eq _ hc (i := A₁) (j := A₂) t₁ t₂ heq
    exact ⟨B.left.unop, f₁.left.unop.le, f₂.left.unop.le, B.hom.unop.le, hB⟩
  · rintro ⟨W, hWU₁, hWU₂, hVW, ht⟩
    rw [← pullbackSec_res_left j F hWU₁ hVW h₁ t₁,
      ← pullbackSec_res_left j F hWU₂ hVW h₂ t₂, ht]

private lemma pullbackSec_eq_zero_iff {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) {U : Opens X} {V : Opens Y₀}
    (hUV : V ≤ (Opens.map j).obj U) (t : F.obj.obj (op U)) :
    pullbackSec j F hUV t = 0 ↔
      ∃ (W : Opens X) (hWU : W ≤ U),
        V ≤ (Opens.map j).obj W ∧ F.obj.map (homOfLE hWU).op t = 0 := by
  rw [← pullbackSec_zero j F hUV, pullbackSec_eq_iff]
  constructor
  · rintro ⟨W, hWU, _, hVW, ht⟩
    exact ⟨W, hWU, hVW, ht.trans (map_zero _)⟩
  · rintro ⟨W, hWU, hVW, ht⟩
    exact ⟨W, hWU, hWU, hVW, ht.trans (map_zero _).symm⟩

private lemma pullbackSec_sheafPullback_unit {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) (U : Opens X) (t : F.obj.obj (op U)) :
    (((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} j).symm.app F).hom.hom.app
        (op ((Opens.map j).obj U)))
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y₀)
        ((TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj)).app
          (op ((Opens.map j).obj U))
        (pullbackUnitApp j F U t)) =
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).unit.app F).hom).app
        (op U) t := by
  let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.presheaf
  let adj₀ := ((Opens.map j).op.lanAdjunction AddCommGrpCat.{u}).comp
    (sheafificationAdjunction (Opens.grothendieckTopology Y₀) AddCommGrpCat.{u})
  let iY := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let iX := Functor.id (CategoryTheory.Sheaf (Opens.grothendieckTopology Y₀) AddCommGrpCat.{u})
  let comm1 : iY ⋙ ((Opens.map j).op.lan ⋙
      presheafToSheaf (Opens.grothendieckTopology Y₀) AddCommGrpCat.{u}) ≅
      Functor.sheafPullbackConstruction.sheafPullback (Opens.map j) AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y₀) ⋙ iX :=
    Iso.refl _
  let comm2 : iX ⋙ (sheafToPresheaf (Opens.grothendieckTopology Y₀)
      AddCommGrpCat.{u} ⋙ (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (Opens.map j).op) ≅
      (Opens.map j).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y₀) ⋙ iY :=
    Iso.refl _
  have hunit₁ := Adjunction.map_restrictFullyFaithful_unit_app adj₀
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (Functor.FullyFaithful.id _) comm1 comm2 F
  let adj₁ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map j)
    AddCommGrpCat.{u} (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y₀)
  let adj₂ := (Opens.map j).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y₀)
  have hunit := iY.congr_map (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ F)
  rw [Functor.map_comp] at hunit
  have hunit₁_app := congrArg (fun φ ↦ φ.app (op U)) hunit₁
  simp only [adj₀, comm1, comm2, iY, iX, Adjunction.comp_unit_app, Iso.refl_hom,
    NatTrans.id_app, NatTrans.comp_app, Functor.whiskeringLeft_obj_map] at hunit₁_app
  have hunit_app := congrArg (fun φ ↦ φ.app (op U)) hunit
  dsimp only [NatTrans.comp_app] at hunit_app
  have h1 : (pullbackUnitApp j F U ≫
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y₀)
        ((TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj)).app
          (op ((Opens.map j).obj U))) ≫
      (((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} j).symm.app F).hom.hom.app
        (op ((Opens.map j).obj U))) =
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).unit.app F).hom).app
        (op U) := by
    have hu := (Opens.map j).op.lanAdjunction_unit AddCommGrpCat.{u}
    have hlan : pullbackUnitApp j F U =
        ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).unit.app
          F.presheaf).app (op U) :=
      congrArg (fun η ↦ (η.app F.obj).app (op U)) hu.symm
    rw [hlan]
    exact (congrArg (· ≫ _) hunit₁_app.symm).trans hunit_app
  exact ConcreteCategory.congr_hom h1 t

end PullbackColimitHelpers

/-! ### Sheaf and flasque permanence along generalization-stable subsets -/

section GeneralizationStablePullback

private lemma pullback_bot_eq_zero {X : TopCat.{u}} {Y : Set X}
    (F : X.Sheaf AddCommGrpCat.{u})
    (s : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).obj
        (op (⊥ : Opens (TopCat.of Y)))) : s = 0 := by
  let j : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨U, hU, t, rfl⟩ := pullbackSec_surjective j F ⊥ s
  have hbot : (⊥ : Opens (TopCat.of Y)) ≤ (Opens.map j).obj (⊥ : Opens X) := bot_le
  rw [← pullbackSec_res_left j F bot_le hbot hU t]
  have hsub : Subsingleton (F.obj.obj (op (⊥ : Opens X))) :=
    ((TopCat.Sheaf.isTerminalOfEmpty F).uniqueUpToIso
      (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)).isTerminal
      |>.addCommGroupIsoToAddEquiv).subsingleton
  rw [Subsingleton.elim (F.obj.map (homOfLE bot_le).op t) 0, pullbackSec_zero]

private lemma pullback_eq_zero_of_sup {X : TopCat.{u}} {Y : Set X}
    (F : X.Sheaf AddCommGrpCat.{u}) {V₁ V₂ : Opens (TopCat.of Y)}
    (s : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).obj
        (op (V₁ ⊔ V₂)))
    (h₁ : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).map
        (homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).op s = 0)
    (h₂ : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).map
        (homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).op s = 0) : s = 0 := by
  let j : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨U, hU, t, rfl⟩ := pullbackSec_surjective j F (V₁ ⊔ V₂) s
  rw [pullbackSec_res_right] at h₁ h₂
  obtain ⟨W₁, hW₁U, hV₁W₁, ht₁⟩ := (pullbackSec_eq_zero_iff j F _ t).mp h₁
  obtain ⟨W₂, hW₂U, hV₂W₂, ht₂⟩ := (pullbackSec_eq_zero_iff j F _ t).mp h₂
  have hWU : W₁ ⊔ W₂ ≤ U := sup_le hW₁U hW₂U
  have htW : F.obj.map (homOfLE hWU).op t = 0 := by
    refine F.eq_of_locally_eq₂ (homOfLE le_sup_left) (homOfLE le_sup_right) le_rfl _ _ ?_ ?_
    · rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp]
      exact ht₁.trans (map_zero _).symm
    · rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp]
      exact ht₂.trans (map_zero _).symm
  have hVW : V₁ ⊔ V₂ ≤ (Opens.map j).obj (W₁ ⊔ W₂) :=
    sup_le (hV₁W₁.trans ((Opens.map j).monotone le_sup_left))
      (hV₂W₂.trans ((Opens.map j).monotone le_sup_right))
  rw [← pullbackSec_res_left j F hWU hVW hU t, htW, pullbackSec_zero]

private lemma pullback_exists_gluing_sup {X : TopCat.{u}} [NoetherianSpace X] [QuasiSober X]
    {Y : Set X} (hY : StableUnderGeneralization Y) (F : X.Sheaf AddCommGrpCat.{u})
    {V₁ V₂ : Opens (TopCat.of Y)}
    (s₁ : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).obj
        (op V₁))
    (s₂ : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).obj
        (op V₂))
    (hcompat : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).map
        (homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).op s₁ =
      ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).map
        (homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).op s₂) :
    ∃ s : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).obj
        (op (V₁ ⊔ V₂)),
      ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).map
          (homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).op s = s₁ ∧
      ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).map
          (homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).op s = s₂ := by
  classical
  let j : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨U₁, hU₁, t₁, rfl⟩ := pullbackSec_surjective j F V₁ s₁
  obtain ⟨U₂, hU₂, t₂, rfl⟩ := pullbackSec_surjective j F V₂ s₂
  rw [pullbackSec_res_right, pullbackSec_res_right] at hcompat
  let t₁₂ : F.obj.obj (op (U₁ ⊓ U₂)) := F.obj.map (homOfLE inf_le_left).op t₁
  let t₂₁ : F.obj.obj (op (U₁ ⊓ U₂)) := F.obj.map (homOfLE inf_le_right).op t₂
  have hUV_inf : V₁ ⊓ V₂ ≤ (Opens.map j).obj (U₁ ⊓ U₂) :=
    le_inf (inf_le_left.trans hU₁) (inf_le_right.trans hU₂)
  rw [← pullbackSec_res_left j F inf_le_left hUV_inf _ t₁,
    ← pullbackSec_res_left j F inf_le_right hUV_inf _ t₂] at hcompat
  have h12 : pullbackSec j F hUV_inf t₁₂ = pullbackSec j F hUV_inf t₂₁ := hcompat
  rw [← sub_eq_zero, pullbackSec_sub, pullbackSec_eq_zero_iff] at h12
  obtain ⟨W, hWU, hVW, htW⟩ := h12
  let S : Set X := F.presheaf.sectionSupport (U₁ ⊓ U₂) (t₁₂ - t₂₁)
  have hSW : S ⊆ (W : Set X)ᶜ := by
    intro x hx hxW
    rcases hx with ⟨_, hgerm⟩
    apply hgerm
    rw [← F.presheaf.germ_res_apply (homOfLE hWU) x hxW (t₁₂ - t₂₁), htW, map_zero]
  have hcl_W : closure S ⊆ (W : Set X)ᶜ := closure_minimal hSW W.isOpen.isClosed_compl
  obtain ⟨Q, hQcl, hQeq⟩ :=
    PaperLib.TopologicalSpace.exists_finset_closure_singleton_eq_of_isClosed
      (X := X) isClosed_closure
  let Q₁ : Finset X := Q.filter fun q ↦ q ∉ Subtype.val '' (V₁ : Set (TopCat.of Y))
  let Q₂ : Finset X := Q.filter fun q ↦ q ∉ Subtype.val '' (V₂ : Set (TopCat.of Y))
  let C₁ : Set X := ⋃ q ∈ Q₁, closure ({q} : Set X)
  let C₂ : Set X := ⋃ q ∈ Q₂, closure ({q} : Set X)
  have hC₁_closed : IsClosed C₁ := Q₁.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hC₂_closed : IsClosed C₂ := Q₂.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hC₁_disj : C₁ ∩ (Subtype.val '' (V₁ : Set (TopCat.of Y))) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxC₁, y, hyV₁, hyx⟩ ↦ ?_
    obtain ⟨q, hqQ₁, hxq⟩ := mem_iUnion₂.mp hxC₁
    have hyq : (y : X) ∈ closure ({q} : Set X) := hyx ▸ hxq
    obtain ⟨W₁, hW₁_open, hW₁⟩ := isOpen_induced_iff.mp V₁.isOpen
    have hyW₁ : (y : X) ∈ W₁ := by
      have hmem : (y : ↥Y) ∈ (Subtype.val : ↥Y → X) ⁻¹' W₁ := by
        rw [hW₁]
        exact hyV₁
      exact hmem
    obtain ⟨z, hzW₁, hzq⟩ := mem_closure_iff.mp hyq W₁ hW₁_open hyW₁
    rw [mem_singleton_iff] at hzq
    rw [hzq] at hzW₁
    have hqY : q ∈ Y := hY (specializes_iff_mem_closure.mpr hyq) y.2
    have hqV₁ : (⟨q, hqY⟩ : TopCat.of Y) ∈ V₁ := by
      rw [← SetLike.mem_coe, ← hW₁]
      exact hzW₁
    exact (Finset.mem_filter.mp hqQ₁).2 ⟨⟨q, hqY⟩, hqV₁, rfl⟩
  have hC₂_disj : C₂ ∩ (Subtype.val '' (V₂ : Set (TopCat.of Y))) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxC₂, y, hyV₂, hyx⟩ ↦ ?_
    obtain ⟨q, hqQ₂, hxq⟩ := mem_iUnion₂.mp hxC₂
    have hyq : (y : X) ∈ closure ({q} : Set X) := hyx ▸ hxq
    obtain ⟨W₂, hW₂_open, hW₂⟩ := isOpen_induced_iff.mp V₂.isOpen
    have hyW₂ : (y : X) ∈ W₂ := by
      have hmem : (y : ↥Y) ∈ (Subtype.val : ↥Y → X) ⁻¹' W₂ := by
        rw [hW₂]
        exact hyV₂
      exact hmem
    obtain ⟨z, hzW₂, hzq⟩ := mem_closure_iff.mp hyq W₂ hW₂_open hyW₂
    rw [mem_singleton_iff] at hzq
    rw [hzq] at hzW₂
    have hqY : q ∈ Y := hY (specializes_iff_mem_closure.mpr hyq) y.2
    have hqV₂ : (⟨q, hqY⟩ : TopCat.of Y) ∈ V₂ := by
      rw [← SetLike.mem_coe, ← hW₂]
      exact hzW₂
    exact (Finset.mem_filter.mp hqQ₂).2 ⟨⟨q, hqY⟩, hqV₂, rfl⟩
  have hcl_eq : closure S = C₁ ∪ C₂ := by
    rw [hQeq]
    ext x
    simp only [C₁, C₂, Q₁, Q₂, mem_union, mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨q, hqQ, hxq⟩
      by_cases hq1 : q ∈ Subtype.val '' (V₁ : Set (TopCat.of Y))
      · right
        refine ⟨q, ⟨hqQ, fun hq2 ↦ ?_⟩, hxq⟩
        rcases hq1 with ⟨y₁, hy₁, rfl⟩
        rcases hq2 with ⟨y₂, hy₂, hy⟩
        have hy₁₂ : y₁ = y₂ := Subtype.ext hy.symm
        have hmemW : (y₁ : X) ∈ (W : Set X) := hVW ⟨hy₁, hy₁₂ ▸ hy₂⟩
        exact hcl_W (hQcl hqQ) hmemW
      · left
        exact ⟨q, ⟨hqQ, hq1⟩, hxq⟩
    · rintro (⟨q, ⟨hqQ, _⟩, hxq⟩ | ⟨q, ⟨hqQ, _⟩, hxq⟩) <;> exact ⟨q, hqQ, hxq⟩
  let U₁' : Opens X := ⟨(U₁ : Set X) \ C₁, U₁.isOpen.sdiff hC₁_closed⟩
  let U₂' : Opens X := ⟨(U₂ : Set X) \ C₂, U₂.isOpen.sdiff hC₂_closed⟩
  have hU₁'_le : U₁' ≤ U₁ := Set.sdiff_subset
  have hU₂'_le : U₂' ≤ U₂ := Set.sdiff_subset
  have hV₁U₁' : V₁ ≤ (Opens.map j).obj U₁' := fun y hy ↦
    ⟨hU₁ hy, fun hyC₁ ↦ (eq_empty_iff_forall_notMem.mp hC₁_disj) y.1 ⟨hyC₁, y, hy, rfl⟩⟩
  have hV₂U₂' : V₂ ≤ (Opens.map j).obj U₂' := fun y hy ↦
    ⟨hU₂ hy, fun hyC₂ ↦ (eq_empty_iff_forall_notMem.mp hC₂_disj) y.1 ⟨hyC₂, y, hy, rfl⟩⟩
  let t₁' : F.obj.obj (op U₁') := F.obj.map (homOfLE hU₁'_le).op t₁
  let t₂' : F.obj.obj (op U₂') := F.obj.map (homOfLE hU₂'_le).op t₂
  have hagree : F.obj.map (homOfLE (inf_le_left : U₁' ⊓ U₂' ≤ U₁')).op t₁' =
      F.obj.map (homOfLE (inf_le_right : U₁' ⊓ U₂' ≤ U₂')).op t₂' := by
    rw [← sub_eq_zero, ← F.sectionSupport_eq_empty_iff]
    have hsub :
        F.obj.map (homOfLE (inf_le_left : U₁' ⊓ U₂' ≤ U₁')).op t₁' -
          F.obj.map (homOfLE (inf_le_right : U₁' ⊓ U₂' ≤ U₂')).op t₂' =
          F.obj.map (homOfLE (inf_le_inf hU₁'_le hU₂'_le)).op (t₁₂ - t₂₁) := by
      rw [map_sub]
      simp only [t₁', t₂', t₁₂, t₂₁, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      rfl
    rw [hsub, F.presheaf.sectionSupport_map_le (inf_le_inf hU₁'_le hU₂'_le)]
    refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hx₁', hx₂'⟩ ↦ ?_
    have hxcl : x ∈ C₁ ∪ C₂ := hcl_eq ▸ subset_closure hxS
    rcases hxcl with hxC₁ | hxC₂
    · exact hx₁'.2 hxC₁
    · exact hx₂'.2 hxC₂
  let V_cov : Bool → Opens X := fun b ↦ cond b U₁' U₂'
  let sf_cov : ∀ b, F.obj.obj (op (V_cov b)) := fun b ↦ match b with | true => t₁' | false => t₂'
  have hsf_cov : IsCompatible F.obj V_cov sf_cov := by
    rintro (_ | _) (_ | _)
    · rfl
    · have h21_base :
          F.obj.map (homOfLE (le_inf inf_le_right inf_le_left : U₂' ⊓ U₁' ≤ U₁' ⊓ U₂')).op
              (F.obj.map (homOfLE (inf_le_right : U₁' ⊓ U₂' ≤ U₂')).op t₂') =
            F.obj.map (homOfLE (le_inf inf_le_right inf_le_left : U₂' ⊓ U₁' ≤ U₁' ⊓ U₂')).op
              (F.obj.map (homOfLE (inf_le_left : U₁' ⊓ U₂' ≤ U₁')).op t₁') :=
        congrArg _ hagree.symm
      have h21_l := presheaf_map_comp_apply F.obj
        (homOfLE (le_inf inf_le_right inf_le_left : U₂' ⊓ U₁' ≤ U₁' ⊓ U₂'))
        (homOfLE (inf_le_right : U₁' ⊓ U₂' ≤ U₂')) t₂'
      have h21_r := presheaf_map_comp_apply F.obj
        (homOfLE (le_inf inf_le_right inf_le_left : U₂' ⊓ U₁' ≤ U₁' ⊓ U₂'))
        (homOfLE (inf_le_left : U₁' ⊓ U₂' ≤ U₁')) t₁'
      have h21 : F.obj.map ((homOfLE (le_inf inf_le_right inf_le_left :
            U₂' ⊓ U₁' ≤ U₁' ⊓ U₂') ≫ homOfLE (inf_le_right : U₁' ⊓ U₂' ≤ U₂'))).op t₂' =
          F.obj.map ((homOfLE (le_inf inf_le_right inf_le_left :
            U₂' ⊓ U₁' ≤ U₁' ⊓ U₂') ≫ homOfLE (inf_le_left : U₁' ⊓ U₂' ≤ U₁'))).op t₁' :=
        h21_l.symm.trans (h21_base.trans h21_r)
      dsimp only [V_cov, sf_cov, cond]
      exact (presheaf_map_congr F.obj _ _ t₂').trans
        (h21.trans (presheaf_map_congr F.obj _ _ t₁'))
    · exact hagree
    · rfl
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' V_cov (U₁' ⊔ U₂')
    (fun b ↦ homOfLE (by cases b; exacts [le_sup_right, le_sup_left]))
    (le_iSup_iff.mpr fun _ h ↦ sup_le (h true) (h false)) sf_cov hsf_cov
  have hV_U' : V₁ ⊔ V₂ ≤ (Opens.map j).obj (U₁' ⊔ U₂') :=
    sup_le (hV₁U₁'.trans ((Opens.map j).monotone le_sup_left))
      (hV₂U₂'.trans ((Opens.map j).monotone le_sup_right))
  refine ⟨pullbackSec j F hV_U' t, ?_, ?_⟩
  · rw [pullbackSec_res_right, ← pullbackSec_res_left j F le_sup_left hV₁U₁' _ t, ht true,
      pullbackSec_res_left]
  · rw [pullbackSec_res_right, ← pullbackSec_res_left j F le_sup_right hV₂U₂' _ t, ht false,
      pullbackSec_res_left]

private lemma pullback_eq_zero_of_finset {X : TopCat.{u}} {Y : Set X}
    (F : X.Sheaf AddCommGrpCat.{u}) {ι : Type*} (V : ι → Opens (TopCat.of Y)) (J : Finset ι)
    (s : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).obj
        (op (J.sup V)))
    (hs : ∀ i (hi : i ∈ J), ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).map
        (homOfLE (Finset.le_sup hi)).op s = 0) : s = 0 := by
  classical
  let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u}
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj
  change ∀ i (hi : i ∈ J), P.map (homOfLE (Finset.le_sup hi)).op s = 0 at hs
  induction J using Finset.induction_on with
  | empty => exact pullback_bot_eq_zero F s
  | @insert a K ha ih =>
    have hsup : (insert a K).sup V = V a ⊔ K.sup V := Finset.sup_insert
    let s' : P.obj (op (V a ⊔ K.sup V)) := P.map (eqToHom hsup.symm).op s
    have hs'_eq : s = P.map (eqToHom hsup).op s' := by
      dsimp only [s']
      rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp]
      simp
    have h1 : P.map (homOfLE (le_sup_left : V a ≤ V a ⊔ K.sup V)).op s' = 0 := by
      dsimp only [s']
      rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp]
      exact hs a (Finset.mem_insert_self a K)
    have h2 : P.map (homOfLE (le_sup_right : K.sup V ≤ V a ⊔ K.sup V)).op s' = 0 := by
      refine ih _ fun i hi ↦ ?_
      dsimp only [s']
      rw [presheaf_map_comp_apply, presheaf_map_comp_apply,
        presheaf_map_congr P _ (homOfLE (Finset.le_sup (Finset.mem_insert_of_mem hi))),
        hs i (Finset.mem_insert_of_mem hi)]
    rw [hs'_eq, pullback_eq_zero_of_sup F s' h1 h2, map_zero]

private lemma pullback_finset_gluing {X : TopCat.{u}} [NoetherianSpace X] [QuasiSober X]
    {Y : Set X} (hY : StableUnderGeneralization Y) (F : X.Sheaf AddCommGrpCat.{u})
    {ι : Type u} (V : ι → Opens (TopCat.of Y))
    (sf : ∀ i, ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).obj
        (op (V i)))
    (hsf : IsCompatible ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj) V sf)
    (J : Finset ι) :
    ∃! s : ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).obj
        (op (J.sup V)),
      ∀ i (hi : i ∈ J), ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj).map
          (homOfLE (Finset.le_sup hi)).op s = sf i := by
  classical
  let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u}
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F.obj
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ hi ↦ absurd hi (Finset.notMem_empty _), fun t _ ↦ ?_⟩
    exact pullback_bot_eq_zero F t
  | @insert a K ha ih =>
    obtain ⟨sK, hsK, hsK_uniq⟩ := ih
    have hsK' : ∀ i (hi : i ∈ K), P.map (homOfLE (Finset.le_sup hi)).op sK = sf i := hsK
    have hsup : (insert a K).sup V = V a ⊔ K.sup V := Finset.sup_insert
    have hinf_eq : V a ⊓ K.sup V = K.sup (fun i ↦ V a ⊓ V i) := by
      ext y
      simp only [Opens.coe_inf, mem_inter_iff, SetLike.mem_coe, Finset.sup_eq_iSup,
        Opens.mem_iSup, exists_prop]
      exact ⟨fun ⟨hya, i, hi, hyi⟩ ↦ ⟨i, hi, hya, hyi⟩,
        fun ⟨i, hi, hya, hyi⟩ ↦ ⟨hya, i, hi, hyi⟩⟩
    have hcompatK :
        P.map (homOfLE (inf_le_left : V a ⊓ K.sup V ≤ V a)).op (sf a) =
          P.map (homOfLE (inf_le_right : V a ⊓ K.sup V ≤ K.sup V)).op sK := by
      rw [← sub_eq_zero]
      let d : P.obj (op (V a ⊓ K.sup V)) :=
        P.map (homOfLE (inf_le_left : V a ⊓ K.sup V ≤ V a)).op (sf a) -
          P.map (homOfLE (inf_le_right : V a ⊓ K.sup V ≤ K.sup V)).op sK
      let d' : P.obj (op (K.sup fun i ↦ V a ⊓ V i)) := P.map (eqToHom hinf_eq.symm).op d
      have hd_eq : d = P.map (eqToHom hinf_eq).op d' := by
        dsimp only [d']
        rw [presheaf_map_comp_apply, presheaf_map_congr P _ (𝟙 _), op_id, P.map_id,
          ConcreteCategory.id_apply]
      have hd'_zero : d' = 0 := by
        refine pullback_eq_zero_of_finset F (fun i ↦ V a ⊓ V i) K d' fun i hi ↦ ?_
        change P.map (homOfLE (Finset.le_sup (f := fun j ↦ V a ⊓ V j) hi)).op
          (P.map (eqToHom hinf_eq.symm).op
            (P.map (homOfLE (inf_le_left : V a ⊓ K.sup V ≤ V a)).op (sf a) -
              P.map (homOfLE (inf_le_right : V a ⊓ K.sup V ≤ K.sup V)).op sK)) = 0
        rw [presheaf_map_comp_apply, map_sub, presheaf_map_comp_apply, presheaf_map_comp_apply,
          presheaf_map_congr P _ (Opens.infLELeft (V a) (V i)),
          presheaf_map_congr P _ (Opens.infLERight (V a) (V i) ≫ homOfLE (Finset.le_sup hi)),
          ← presheaf_map_comp_apply, hsK' i hi, hsf a i, sub_self]
      have hd0 : d = 0 := by rw [hd_eq, hd'_zero, map_zero]
      exact hd0
    obtain ⟨s', hs'a, hs'K⟩ := pullback_exists_gluing_sup hY F (sf a) sK hcompatK
    let s : P.obj (op ((insert a K).sup V)) := P.map (eqToHom hsup).op s'
    refine ⟨s, fun i hi ↦ ?_, fun t ht ↦ ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hiK
      · dsimp only [s]
        rw [presheaf_map_comp_apply, presheaf_map_congr P _ (homOfLE le_sup_left)]
        exact hs'a
      · dsimp only [s]
        rw [presheaf_map_comp_apply, ← hsK i hiK, ← hs'K, presheaf_map_comp_apply,
          presheaf_map_congr P _ (homOfLE (Finset.le_sup hiK) ≫ homOfLE le_sup_right)]
    · let t' : P.obj (op (V a ⊔ K.sup V)) := P.map (eqToHom hsup.symm).op t
      have ht'a : P.map (homOfLE (le_sup_left : V a ≤ V a ⊔ K.sup V)).op t' = sf a := by
        dsimp only [t']
        rw [presheaf_map_comp_apply,
          presheaf_map_congr P _ (homOfLE (Finset.mem_insert_self a K |> Finset.le_sup))]
        exact ht a (Finset.mem_insert_self a K)
      have ht'K : P.map (homOfLE (le_sup_right : K.sup V ≤ V a ⊔ K.sup V)).op t' = sK := by
        refine hsK_uniq _ fun i hiK ↦ ?_
        change P.map (homOfLE (Finset.le_sup hiK)).op
          (P.map (homOfLE (le_sup_right : K.sup V ≤ V a ⊔ K.sup V)).op t') = sf i
        dsimp only [t']
        rw [presheaf_map_comp_apply, presheaf_map_comp_apply,
          presheaf_map_congr P _ (homOfLE (Finset.le_sup (Finset.mem_insert_of_mem hiK)))]
        exact ht i (Finset.mem_insert_of_mem hiK)
      have hdiff : t' - s' = 0 := by
        refine pullback_eq_zero_of_sup F (t' - s') ?_ ?_
        · rw [map_sub, ht'a, hs'a, sub_self]
        · rw [map_sub, ht'K, hs'K, sub_self]
      have ht'_eq : t' = s' := sub_eq_zero.mp hdiff
      dsimp only [s]
      rw [← ht'_eq]
      dsimp only [t']
      rw [presheaf_map_comp_apply, presheaf_map_congr P _ (𝟙 _), op_id, P.map_id,
        ConcreteCategory.id_apply]

/-- **Sheaf permanence under generalization-stable pullback**: if `X` is a quasi-sober Noetherian
space and `Y ⊆ X` is stable under generalization (`StableUnderGeneralization Y`), then for any
abelian sheaf `F` on `X`, the presheaf pullback
`(TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj` along `j : TopCat.of Y ⟶ X` is already
a sheaf. -/
theorem isSheaf_presheafPullback_of_stableUnderGeneralization
    {X : TopCat.{u}} [NoetherianSpace X] [QuasiSober X]
    {Y : Set X} (hY : StableUnderGeneralization Y) (F : X.Sheaf AddCommGrpCat.{u}) :
    ((TopCat.Presheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj
        F.obj).IsSheaf := by
  classical
  let j : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing P).mpr fun ι V sf hsf ↦ ?_
  have hnoethY : NoetherianSpace (TopCat.of Y) := inferInstanceAs (NoetherianSpace Y)
  have hcomp : IsCompact ((iSup V : Opens (TopCat.of Y)) : Set (TopCat.of Y)) :=
    NoetherianSpace.isCompact _
  obtain ⟨J, hJ⟩ := hcomp.elim_finite_subcover (fun i ↦ (V i : Set (TopCat.of Y)))
    (fun i ↦ (V i).isOpen) (by rw [Opens.coe_iSup])
  have hsup_eq : iSup V = J.sup V := by
    refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ le_iSup V i)
    intro y hy
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨hiJ, rfl⟩, hyi⟩ := hJ hy
    exact (Finset.le_sup (f := V) hiJ hyi : y ∈ J.sup V)
  obtain ⟨sJ, hsJ, hsJ_uniq⟩ := pullback_finset_gluing hY F V sf hsf J
  have hsJ' : ∀ i (hi : i ∈ J), P.map (homOfLE (Finset.le_sup hi)).op sJ = sf i := hsJ
  let s : P.obj (op (iSup V)) := P.map (eqToHom hsup_eq).op sJ
  refine ⟨s, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← sub_eq_zero]
    let d : P.obj (op (V i)) := P.map (Opens.leSupr V i).op s - sf i
    have hi_eq : V i = J.sup (fun k ↦ V i ⊓ V k) := by
      refine le_antisymm ?_ (Finset.sup_le fun k _ ↦ inf_le_left)
      intro y hyi
      have hy_sup : y ∈ J.sup V := hsup_eq ▸ (le_iSup V i hyi)
      simp only [Finset.sup_eq_iSup, Opens.mem_iSup, exists_prop] at hy_sup ⊢
      obtain ⟨k, hkJ, hyk⟩ := hy_sup
      exact ⟨k, hkJ, hyi, hyk⟩
    let d' : P.obj (op (J.sup fun k ↦ V i ⊓ V k)) := P.map (eqToHom hi_eq.symm).op d
    have hd_eq : d = P.map (eqToHom hi_eq).op d' := by
      dsimp only [d']
      rw [presheaf_map_comp_apply, presheaf_map_congr P _ (𝟙 _), op_id, P.map_id,
        ConcreteCategory.id_apply]
    have hd'_zero : d' = 0 := by
      refine pullback_eq_zero_of_finset F (fun k ↦ V i ⊓ V k) J d' fun k hkJ ↦ ?_
      change P.map (homOfLE (Finset.le_sup (f := fun m ↦ V i ⊓ V m) hkJ)).op
        (P.map (eqToHom hi_eq.symm).op
          (P.map (Opens.leSupr V i).op (P.map (eqToHom hsup_eq).op sJ) - sf i)) = 0
      rw [presheaf_map_comp_apply, map_sub, presheaf_map_comp_apply, presheaf_map_comp_apply,
        presheaf_map_congr P _ (Opens.infLERight (V i) (V k) ≫ homOfLE (Finset.le_sup hkJ)),
        ← presheaf_map_comp_apply, hsJ' k hkJ,
        presheaf_map_congr P _ (Opens.infLELeft (V i) (V k)),
        hsf i k, sub_self]
    have hd0 : d = 0 := by rw [hd_eq, hd'_zero, map_zero]
    exact hd0
  · let tJ : P.obj (op (J.sup V)) := P.map (eqToHom hsup_eq.symm).op t
    have htJ : ∀ i (hi : i ∈ J), P.map (homOfLE (Finset.le_sup hi)).op tJ = sf i := by
      intro i hi
      dsimp only [tJ]
      rw [presheaf_map_comp_apply, presheaf_map_congr P _ (Opens.leSupr V i)]
      exact ht i
    have htJ_eq : tJ = sJ := hsJ_uniq tJ htJ
    dsimp only [s]
    rw [← htJ_eq]
    dsimp only [tJ]
    rw [presheaf_map_comp_apply, presheaf_map_congr P _ (𝟙 _), op_id, P.map_id,
      ConcreteCategory.id_apply]

/-- **Flasqueness permanence under generalization-stable pullback**: if `X` is a quasi-sober
Noetherian space, `Y ⊆ X` is stable under generalization, and `F` is a flasque abelian sheaf on
`X`, then the sheaf pullback `((TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj F).obj` on
`TopCat.of Y` is flasque. -/
theorem isFlasque_sheafPullback_of_stableUnderGeneralization
    {X : TopCat.{u}} [NoetherianSpace X] [QuasiSober X]
    {Y : Set X} (hY : StableUnderGeneralization Y) (F : X.Sheaf AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque F.obj] :
    TopCat.Presheaf.IsFlasque ((TopCat.Sheaf.pullback AddCommGrpCat.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ X)).obj F).obj := by
  let j : TopCat.of Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj
  have hP : P.IsSheaf := isSheaf_presheafPullback_of_stableUnderGeneralization hY F
  have hP_fl : TopCat.Presheaf.IsFlasque P := by
    refine ⟨fun {V V'} i ↦ (AddCommGrpCat.epi_iff_surjective _).mpr fun s ↦ ?_⟩
    obtain ⟨U, hU, t, rfl⟩ := pullbackSec_surjective j F V'.unop s
    obtain ⟨g, hg⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
      (TopCat.Presheaf.IsFlasque.epi (F := F.obj) (homOfLE (le_top : U ≤ ⊤)).op) t
    let topX : Opens X := ⊤
    have hVtop : V.unop ≤ (Opens.map j).obj topX := le_top
    refine ⟨pullbackSec j F hVtop g, ?_⟩
    have hi : i = (homOfLE i.unop.le).op := Subsingleton.elim _ _
    rw [hi, pullbackSec_res_right, ← pullbackSec_res_left j F le_top hU _ g, hg]
  let e : P ≅ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj F).obj :=
    isoSheafify (Opens.grothendieckTopology (TopCat.of Y)) hP ≪≫
      (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u}).mapIso
        ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} j).symm.app F)
  exact @TopCat.Presheaf.IsFlasque.of_iso _ _ _ _ _ e hP_fl

end GeneralizationStablePullback

end TopCat.Sheaf

/-! ### Grothendieck's local point-excision theorem for supported sections and cohomology -/

namespace CategoryTheory.Sheaf

open TopCat.Presheaf _root_.TopCat.Sheaf _root_.PaperLib.TopCat.Sheaf _root_.CategoryTheory.Sheaf

section PointExcision

variable {X : TopCat.{u}} [NoetherianSpace X] [QuasiSober X]

/-- For a closed point `p` in a quasi-sober Noetherian space `X`, pulling back global sections
restricts to a bijection between `F.supportedSections ⟨{p}, hp⟩ ⊤` and the supported global
sections of `j⁻¹ F` at `⟨p, mem_generizationLocus_self p⟩`. -/
theorem bijective_pullbackGlobalSectionsAddHom_supportedSections
    (F : X.Sheaf AddCommGrpCat.{u}) {p : X} (hp : IsClosed ({p} : Set X)) :
    Function.Bijective
      (((TopCat.Sheaf.pullbackGlobalSectionsAddHom
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
            TopCat.of ↥(generizationLocus p) ⟶ X) F).comp
        (F.supportedSections ⟨{p}, hp⟩ ⊤).subtype).codRestrict
          (((TopCat.Sheaf.pullback AddCommGrpCat.{u}
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
              TopCat.of ↥(generizationLocus p) ⟶ X)).obj F).supportedSections
            ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
              isClosed_singleton_generizationLocus hp⟩ ⊤)
          fun s ↦ by
            rw [mem_supportedSections_iff_sectionSupport_subset,
              TopCat.Sheaf.sectionSupport_pullbackGlobalSectionsAddHom]
            intro q hq
            have hqs : s.1 ∈ F.supportedSections ⟨{p}, hp⟩ ⊤ := s.2
            rw [mem_supportedSections_iff_sectionSupport_subset] at hqs
            exact Set.mem_singleton_iff.mpr
              (Subtype.ext (Set.mem_singleton_iff.mp (hqs hq)))) := by
  classical
  let Y := generizationLocus p
  let j : TopCat.of ↥Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let p₀ : TopCat.of ↥Y := ⟨p, mem_generizationLocus_self p⟩
  let S_X : Closeds X := ⟨{p}, hp⟩
  let S_Y : Closeds (TopCat.of ↥Y) := ⟨{p₀}, isClosed_singleton_generizationLocus hp⟩
  let G := (TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj F
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ Subtype.ext ?_
    have hs0 : TopCat.Sheaf.pullbackGlobalSectionsAddHom j F s.1 = 0 := congrArg Subtype.val hs
    have hsupp0 : G.presheaf.sectionSupport ⊤
        (TopCat.Sheaf.pullbackGlobalSectionsAddHom j F s.1) = ∅ := by
      rw [hs0, G.presheaf.sectionSupport_zero]
    rw [TopCat.Sheaf.sectionSupport_pullbackGlobalSectionsAddHom] at hsupp0
    have hp_nmem : p ∉ F.presheaf.sectionSupport ⊤ s.1 := by
      intro hmem
      have : p₀ ∈ j ⁻¹' F.presheaf.sectionSupport ⊤ s.1 := hmem
      rw [hsupp0] at this
      exact this
    have hsub : F.presheaf.sectionSupport ⊤ s.1 ⊆ ({p} : Set X) :=
      (F.mem_supportedSections_iff_sectionSupport_subset S_X ⊤ s.1).mp s.2
    have hempty : F.presheaf.sectionSupport ⊤ s.1 = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      rcases Set.mem_singleton_iff.mp (hsub hx) with rfl
      exact hp_nmem hx
    exact (F.sectionSupport_eq_empty_iff ⊤ s.1).mp hempty
  · intro s
    let P := (TopCat.Presheaf.pullback AddCommGrpCat.{u} j).obj F.obj
    have hP : P.IsSheaf :=
      TopCat.Sheaf.isSheaf_presheafPullback_of_stableUnderGeneralization
        (stableUnderGeneralization_generizationLocus p) F
    let e_sheaf : P ≅ G.obj :=
      isoSheafify (Opens.grothendieckTopology (TopCat.of ↥Y)) hP ≪≫
        (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of ↥Y)) AddCommGrpCat.{u}).mapIso
          ((TopCat.Sheaf.pullbackIso AddCommGrpCat.{u} j).symm.app F)
    have h_e_sec : ∀ (U : Opens X) (hU : ⊤ ≤ (Opens.map j).obj U) (t : F.obj.obj (op U)),
        e_sheaf.hom.app (op ⊤) (pullbackSec j F hU t) =
          G.obj.map (homOfLE hU).op
            ((((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).unit.app
              F).hom).app (op U) t) := by
      intro U hU t
      dsimp only [pullbackSec]
      have hnat :
          P.map (homOfLE hU).op ≫ e_sheaf.hom.app (op (⊤ : Opens (TopCat.of ↥Y))) =
            e_sheaf.hom.app (op ((Opens.map j).obj U)) ≫ G.obj.map (homOfLE hU).op :=
        e_sheaf.hom.naturality (homOfLE hU).op
      have hnat_app := ConcreteCategory.congr_hom hnat (pullbackUnitApp j F U t)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat_app
      have hunit := pullbackSec_sheafPullback_unit j F U t
      exact hnat_app.trans (congrArg (G.obj.map (homOfLE hU).op) hunit)
    obtain ⟨U, hU, t, ht_eq⟩ := pullbackSec_surjective j F ⊤ (e_sheaf.inv.app (op ⊤) s.1)
    have hs_eq : s.1 = G.obj.map (homOfLE hU).op
        ((((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).unit.app
          F).hom).app (op U) t) := by
      have hinv := congrArg (fun x ↦ e_sheaf.hom.app (op ⊤) x) ht_eq
      rw [← ConcreteCategory.comp_apply, e_sheaf.inv_hom_id_app, ConcreteCategory.id_apply] at hinv
      exact hinv.symm.trans (h_e_sec U hU t)
    have hgerm_s : ∀ q' : TopCat.of ↥Y,
        G.presheaf.germ ⊤ q' True.intro s.1 =
          (TopCat.Sheaf.stalkPullbackIso j F q').hom (F.presheaf.germ U (j q') (hU trivial) t) := by
      intro q'
      rw [hs_eq]
      have hres := G.presheaf.germ_res_apply (homOfLE hU) q' (by trivial : q' ∈ (⊤ : Opens _))
        ((((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).unit.app
          F).hom).app (op U) t)
      rw [hres]
      exact (ConcreteCategory.congr_hom
        (TopCat.Sheaf.germ_stalkPullbackIso_hom j F q' U (hU trivial)) t).symm
    let S_U : Set X := F.presheaf.sectionSupport U t
    have hSU_Y : S_U ∩ Y ⊆ {p} := by
      rintro x ⟨⟨hxU, hxgerm⟩, hxY⟩
      by_contra hxp
      have hx_ne : (⟨x, hxY⟩ : TopCat.of ↥Y) ≠ p₀ := fun h ↦ hxp (congrArg Subtype.val h)
      have hs_supp : G.presheaf.sectionSupport ⊤ s.1 ⊆ ({p₀} : Set (TopCat.of ↥Y)) :=
        (G.mem_supportedSections_iff_sectionSupport_subset S_Y ⊤ s.1).mp s.2
      have h0 : G.presheaf.germ ⊤ ⟨x, hxY⟩ True.intro s.1 = 0 := by
        by_contra hne
        exact hx_ne (Set.mem_singleton_iff.mp (hs_supp ⟨True.intro, hne⟩))
      rw [hgerm_s ⟨x, hxY⟩] at h0
      have hinj : Function.Injective (TopCat.Sheaf.stalkPullbackIso j F ⟨x, hxY⟩).hom :=
        ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
      apply hxgerm
      apply hinj
      change (TopCat.Sheaf.stalkPullbackIso j F ⟨x, hxY⟩).hom
          (F.presheaf.germ U (j ⟨x, hxY⟩) hxU t) = _
      rw [h0, map_zero]
    obtain ⟨Q, hQcl, hQeq⟩ :=
      PaperLib.TopologicalSpace.exists_finset_closure_singleton_eq_of_isClosed
        (X := X) isClosed_closure
    have hS_closed_U : IsClosed (((↑) : U → X) ⁻¹' S_U) :=
      F.presheaf.isClosed_preimage_val_sectionSupport U t
    obtain ⟨K, hKclosed, hKe⟩ := isClosed_induced_iff.mp hS_closed_U
    have hSK : S_U ⊆ K := by
      intro x hx
      have hmem : (⟨x, F.presheaf.sectionSupport_subset U t hx⟩ : U) ∈
          ((↑) : U → X) ⁻¹' S_U := hx
      rw [← hKe] at hmem
      exact hmem
    have hcl_U : closure S_U ∩ (U : Set X) ⊆ S_U := by
      intro x ⟨hxcl, hxU⟩
      have hxK : x ∈ K := closure_minimal hSK hKclosed hxcl
      have hxpre : (⟨x, hxU⟩ : U) ∈ ((↑) : U → X) ⁻¹' K := hxK
      rw [hKe] at hxpre
      exact hxpre
    have hQ_Y : ∀ q ∈ Q, q ∈ Y → q = p := by
      intro q hqQ hqY
      have hqU : q ∈ (U : Set X) := hU (x := ⟨q, hqY⟩) trivial
      have hqSU : q ∈ S_U := hcl_U ⟨hQcl hqQ, hqU⟩
      exact Set.mem_singleton_iff.mp (hSU_Y ⟨hqSU, hqY⟩)
    let Q' : Finset X := Q.filter (· ≠ p)
    let C : Set X := ⋃ q ∈ Q', closure ({q} : Set X)
    have hC_closed : IsClosed C := Q'.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hp_nmem_C : p ∉ C := by
      intro hpC
      obtain ⟨q, hqQ', hpq⟩ := Set.mem_iUnion₂.mp hpC
      have hqY : q ∈ Y := mem_generizationLocus_iff.mpr hpq
      exact (Finset.mem_filter.mp hqQ').2 (hQ_Y q (Finset.mem_filter.mp hqQ').1 hqY)
    have hC_disj_Y : C ∩ Y = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyC, hyY⟩ ↦ ?_
      have hy_compl : y ∈ Cᶜ :=
        (nhdsKer_minimal (Set.singleton_subset_iff.mpr hp_nmem_C) hC_closed.isOpen_compl) hyY
      exact hy_compl hyC
    let U' : Opens X := ⟨(U : Set X) \ C, U.isOpen.sdiff hC_closed⟩
    have hU'_le : U' ≤ U := Set.sdiff_subset
    have hY_U' : Y ⊆ (U' : Set X) := fun y hyY ↦
      ⟨hU (x := ⟨y, hyY⟩) trivial,
        fun hyC ↦ (Set.eq_empty_iff_forall_notMem.mp hC_disj_Y) y ⟨hyC, hyY⟩⟩
    have hSX_U' : (S_X : Set X) ⊆ (U' : Set X) :=
      Set.singleton_subset_iff.mpr (hY_U' (mem_generizationLocus_self p))
    let t' : F.obj.obj (op U') := F.obj.map (homOfLE hU'_le).op t
    have hsupp_t' : F.presheaf.sectionSupport U' t' ⊆ (S_X : Set X) := by
      rw [F.presheaf.sectionSupport_map_le hU'_le]
      rintro x ⟨hxSU, hxU'⟩
      have hxcl : x ∈ ⋃ q ∈ Q, closure ({q} : Set X) := hQeq ▸ subset_closure hxSU
      obtain ⟨q, hqQ, hxq⟩ := Set.mem_iUnion₂.mp hxcl
      by_cases hqp : q = p
      · subst hqp
        rw [hp.closure_eq] at hxq
        exact hxq
      · exact False.elim (hxU'.2 (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hqp⟩, hxq⟩))
    let g : F.obj.obj (op (⊤ : Opens X)) := F.extendByZeroOfClosedSupport t' S_X hSX_U' hsupp_t'
    have hg_mem : g ∈ F.supportedSections S_X ⊤ := by
      rw [mem_supportedSections_iff_sectionSupport_subset,
        F.sectionSupport_extendByZeroOfClosedSupport]
      exact hsupp_t'
    refine ⟨⟨g, hg_mem⟩, Subtype.ext ?_⟩
    refine TopCat.Presheaf.section_ext G ⊤ _ _ fun q' _ ↦ ?_
    change G.presheaf.germ ⊤ q' True.intro (TopCat.Sheaf.pullbackGlobalSectionsAddHom j F g) =
      G.presheaf.germ ⊤ q' True.intro s.1
    rw [TopCat.Sheaf.germ_pullbackGlobalSectionsAddHom, hgerm_s q']
    congr 1
    have hqU' : j q' ∈ U' := hY_U' q'.2
    rw [← F.presheaf.germ_res_apply (homOfLE (le_top : U' ≤ ⊤)) (j q') hqU' g,
      F.map_extendByZeroOfClosedSupport_self]
    exact F.presheaf.germ_res_apply (homOfLE hU'_le) (j q') hqU' t

/-- Point-excision additive equivalence on global sections supported at a closed point `p`:
`F.supportedSections ⟨{p}, hp⟩ ⊤ ≃+ ((j⁻¹ F).supportedSections ⟨{p₀}, _⟩ ⊤)`. -/
@[expose]
noncomputable def supportedSectionsPointAddEquiv (F : X.Sheaf AddCommGrpCat.{u})
    {p : X} (hp : IsClosed ({p} : Set X)) :
    F.supportedSections ⟨{p}, hp⟩ ⊤ ≃+
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u}
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
            TopCat.of ↥(generizationLocus p) ⟶ X)).obj F).supportedSections
        ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
          isClosed_singleton_generizationLocus hp⟩ ⊤ :=
  AddEquiv.ofBijective _ (bijective_pullbackGlobalSectionsAddHom_supportedSections F hp)

/-- Evaluating `PaperLib.CategoryTheory.Sheaf.supportedSectionsPointAddEquiv` on `s` yields
`TopCat.Sheaf.pullbackGlobalSectionsAddHom`. -/
@[simp]
theorem coe_supportedSectionsPointAddEquiv_apply (F : X.Sheaf AddCommGrpCat.{u})
    {p : X} (hp : IsClosed ({p} : Set X))
    (s : F.supportedSections ⟨{p}, hp⟩ ⊤) :
    (supportedSectionsPointAddEquiv F hp s).1 =
      TopCat.Sheaf.pullbackGlobalSectionsAddHom
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of ↥(generizationLocus p) ⟶ X) F s.1 :=
  rfl

/-- Naturality of `PaperLib.CategoryTheory.Sheaf.supportedSectionsPointAddEquiv` in the
coefficient sheaf. -/
theorem supportedSectionsPointAddEquiv_naturality {F₁ F₂ : X.Sheaf AddCommGrpCat.{u}}
    (φ : F₁ ⟶ F₂) {p : X} (hp : IsClosed ({p} : Set X))
    (s : F₁.supportedSections ⟨{p}, hp⟩ ⊤) :
    (supportedSectionsPointAddEquiv F₂ hp
      ⟨φ.hom.app (op ⊤) s.1, F₁.map_mem_supportedSections φ s.2⟩).1 =
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u}
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
            TopCat.of ↥(generizationLocus p) ⟶ X)).map φ).hom.app (op ⊤)
        (supportedSectionsPointAddEquiv F₁ hp s).1 := by
  let j : TopCat.of ↥(generizationLocus p) ⟶ X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  rw [coe_supportedSectionsPointAddEquiv_apply, coe_supportedSectionsPointAddEquiv_apply,
    TopCat.Sheaf.pullbackGlobalSectionsAddHom_def, TopCat.Sheaf.pullbackGlobalSectionsAddHom_def]
  have hnat := congrArg (fun α ↦ α.hom.app (op (⊤ : Opens X)))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).unit_naturality φ)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, TopCat.Sheaf.pushforward_map] at hnat
  have happ := ConcreteCategory.congr_hom hnat s.1
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at happ
  exact happ.symm

/-- Natural isomorphism identifying global sections supported at a closed point `p` with global
sections of the pullback sheaf on `TopCat.of ↥(generizationLocus p)` supported at
`⟨p, mem_generizationLocus_self p⟩`. -/
@[expose]
noncomputable def supportedSectionsPointNatIso {p : X} (hp : IsClosed ({p} : Set X)) :
    supportedSectionsFunctor (X := X) ⟨{p}, hp⟩ ⋙
        (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op ⊤) ≅
      TopCat.Sheaf.pullback AddCommGrpCat.{u}
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
            TopCat.of ↥(generizationLocus p) ⟶ X) ⋙
        supportedSectionsFunctor
          (X := TopCat.of ↥(generizationLocus p))
          ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
            isClosed_singleton_generizationLocus hp⟩ ⋙
        (sheafSections (Opens.grothendieckTopology (TopCat.of ↥(generizationLocus p)))
          AddCommGrpCat.{u}).obj (op ⊤) :=
  NatIso.ofComponents (fun F ↦ (supportedSectionsPointAddEquiv F hp).toAddCommGrpIso)
    fun {F₁ F₂} φ ↦ by
      ext s
      apply Subtype.ext
      let S_X : Closeds X := ⟨{p}, hp⟩
      let S_Y : Closeds (TopCat.of ↥(generizationLocus p)) :=
        ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
          isClosed_singleton_generizationLocus hp⟩
      dsimp only [Functor.comp_map, AddEquiv.toAddCommGrpIso_hom, AddCommGrpCat.comp_apply]
      change (supportedSectionsPointAddEquiv F₂ hp
          (((supportedSectionsFunctor (X := X) S_X).map φ).hom.app (op ⊤) s)).1 =
        (((supportedSectionsFunctor (X := TopCat.of ↥(generizationLocus p)) S_Y).map
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u}
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
              TopCat.of ↥(generizationLocus p) ⟶ X)).map φ)).hom.app (op ⊤)
            (supportedSectionsPointAddEquiv F₁ hp s)).1
      rw [coe_supportedSectionsFunctor_map_hom_app_apply]
      have hl : ((supportedSectionsFunctor (X := X) S_X).map φ).hom.app (op ⊤) s =
          ⟨φ.hom.app (op ⊤) s.1, F₁.map_mem_supportedSections φ s.2⟩ :=
        Subtype.ext (coe_supportedSectionsFunctor_map_hom_app_apply S_X φ (op ⊤) s)
      rw [hl]
      exact supportedSectionsPointAddEquiv_naturality φ hp s

/-- Component evaluation of `supportedSectionsPointNatIso`. -/
@[simp]
theorem supportedSectionsPointNatIso_hom_app (F : X.Sheaf AddCommGrpCat.{u})
    {p : X} (hp : IsClosed ({p} : Set X)) :
    (supportedSectionsPointNatIso (X := X) hp).hom.app F =
      (supportedSectionsPointAddEquiv F hp).toAddCommGrpIso.hom :=
  rfl

private noncomputable def supportedHPointAddEquivAux {Y₀ X : TopCat.{u}} (j : Y₀ ⟶ X)
    (F : X.Sheaf AddCommGrpCat.{u}) (S_X : Closeds X) (S_Y : Closeds Y₀)
    (e_comp :
      supportedSectionsFunctor (X := X) S_X ⋙
          (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op ⊤) ≅
        TopCat.Sheaf.pullback AddCommGrpCat.{u} j ⋙
          supportedSectionsFunctor (X := Y₀) S_Y ⋙
          (sheafSections (Opens.grothendieckTopology Y₀) AddCommGrpCat.{u}).obj (op ⊤))
    (hfl : ∀ (I : InjectiveResolution F) (k : ℕ),
      TopCat.Presheaf.IsFlasque
        (((Opens.map j).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y₀)).obj
          (I.cocomplex.X k)).obj)
    (i : ℕ) :
    F.supportedH S_X ⊤ i ≃+
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj F).supportedH S_Y ⊤ i := by
  let pb := (Opens.map j).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y₀)
  let G_X := supportedSectionsFunctor (X := X) S_X ⋙
    (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op ⊤)
  let G_Y := supportedSectionsFunctor (X := Y₀) S_Y ⋙
    (sheafSections (Opens.grothendieckTopology Y₀) AddCommGrpCat.{u}).obj (op ⊤)
  have hG_X_add : G_X.Additive := by
    have : ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (op ⊤)).Additive :=
      Functor.additive_of_iso (sheafSectionsNatIsoEvaluation
        (J := Opens.grothendieckTopology X) (A := AddCommGrpCat.{u}) (X := ⊤)).symm
    exact inferInstance
  have hG_Y_add : G_Y.Additive := by
    have : ((sheafSections (Opens.grothendieckTopology Y₀) AddCommGrpCat.{u}).obj
        (op ⊤)).Additive :=
      Functor.additive_of_iso (sheafSectionsNatIsoEvaluation
        (J := Opens.grothendieckTopology Y₀) (A := AddCommGrpCat.{u}) (X := ⊤)).symm
    exact inferInstance
  let P_X := TauCeti.CategoryTheory.relativeFreeYonedaSheaf
    (Opens.grothendieckTopology X) (S_X.complInclusion ⊤)
  let P_Y := TauCeti.CategoryTheory.relativeFreeYonedaSheaf
    (Opens.grothendieckTopology Y₀) (S_Y.complInclusion ⊤)
  let R_X : (G_X ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy P_X :=
    { homEquiv := fun {K} ↦
        (TauCeti.CategoryTheory.relativeFreeYonedaSheafHomEquiv
          (Opens.grothendieckTopology X) (S_X.complInclusion ⊤) K).toEquiv.trans
          { toFun := fun x ↦ ⟨x.1, (K.mem_supportedSections_iff).mpr (AddMonoidHom.mem_ker.mp x.2)⟩
            invFun := fun x ↦ ⟨x.1, AddMonoidHom.mem_ker.mpr ((K.mem_supportedSections_iff).mp x.2)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      homEquiv_comp := fun {K₁ K₂} g f ↦ by
        apply Subtype.ext
        have hnat := TauCeti.CategoryTheory.relativeFreeYonedaSheafHomEquiv_naturality_right
          (Opens.grothendieckTopology X) (S_X.complInclusion ⊤) f g
        let s₁ : K₁.supportedSections S_X ⊤ :=
          ⟨(TauCeti.CategoryTheory.relativeFreeYonedaSheafHomEquiv
            (Opens.grothendieckTopology X) (S_X.complInclusion ⊤) K₁ f).1,
            (K₁.mem_supportedSections_iff).mpr (AddMonoidHom.mem_ker.mp
              (TauCeti.CategoryTheory.relativeFreeYonedaSheafHomEquiv
                (Opens.grothendieckTopology X) (S_X.complInclusion ⊤) K₁ f).2)⟩
        have hcoe := coe_supportedSectionsFunctor_map_hom_app_apply S_X g (op ⊤) s₁
        exact hnat.trans hcoe.symm }
  let R_Y : (G_Y ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy P_Y :=
    { homEquiv := fun {K} ↦
        (TauCeti.CategoryTheory.relativeFreeYonedaSheafHomEquiv
          (Opens.grothendieckTopology Y₀) (S_Y.complInclusion ⊤) K).toEquiv.trans
          { toFun := fun x ↦ ⟨x.1, (K.mem_supportedSections_iff).mpr (AddMonoidHom.mem_ker.mp x.2)⟩
            invFun := fun x ↦ ⟨x.1, AddMonoidHom.mem_ker.mpr ((K.mem_supportedSections_iff).mp x.2)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      homEquiv_comp := fun {K₁ K₂} g f ↦ by
        apply Subtype.ext
        have hnat := TauCeti.CategoryTheory.relativeFreeYonedaSheafHomEquiv_naturality_right
          (Opens.grothendieckTopology Y₀) (S_Y.complInclusion ⊤) f g
        let s₁ : K₁.supportedSections S_Y ⊤ :=
          ⟨(TauCeti.CategoryTheory.relativeFreeYonedaSheafHomEquiv
            (Opens.grothendieckTopology Y₀) (S_Y.complInclusion ⊤) K₁ f).1,
            (K₁.mem_supportedSections_iff).mpr (AddMonoidHom.mem_ker.mp
              (TauCeti.CategoryTheory.relativeFreeYonedaSheafHomEquiv
                (Opens.grothendieckTopology Y₀) (S_Y.complInclusion ⊤) K₁ f).2)⟩
        have hcoe := coe_supportedSectionsFunctor_map_hom_app_apply S_Y g (op ⊤) s₁
        exact hnat.trans hcoe.symm }
  let I : InjectiveResolution F := injectiveResolution F
  have hP_X : ∀ k m, Subsingleton (Abelian.Ext.{u} P_X (I.cocomplex.X k) (m + 1)) :=
    fun k m ↦ Abelian.Ext.subsingleton_of_injective _ _ m
  have e₁ : F.supportedH S_X ⊤ i ≃+
      ((G_X.mapHomologicalComplex _).obj I.cocomplex).homology i :=
    I.cocomplex.extAddEquivHomologyOfResolution (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀
      I.cocomplex_exactAt_succ hP_X G_X R_X i
  have hpb_limcol : PreservesFiniteLimits pb ∧ PreservesFiniteColimits pb :=
    ⟨inferInstance, inferInstance⟩
  have hpb_pres : pb.PreservesHomology := (pb.exact_tfae.out 4 3).mp hpb_limcol
  have hpb_mono : Mono (pb.map (I.ι.f 0)) := Functor.map_mono pb (I.ι.f 0)
  let K_Y : CochainComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology Y₀)
      AddCommGrpCat.{u}) ℕ := (pb.mapHomologicalComplex _).obj I.cocomplex
  have hP_Y : ∀ k m, Subsingleton (Abelian.Ext.{u} P_Y (K_Y.X k) (m + 1)) := fun k m ↦
    @relativeH'.subsingleton_succ_of_isFlasque Y₀ (K_Y.X k) (hfl I k) _ _ (S_Y.complInclusion ⊤) m
  have e₂ : (pb.obj F).supportedH S_Y ⊤ i ≃+
      ((G_Y.mapHomologicalComplex _).obj K_Y).homology i :=
    CochainComplex.extAddEquivHomologyOfResolution (K := K_Y) (pb.map (I.ι.f 0))
      (I.map_ι_f_zero_comp_d pb) (I.exact₀_map pb) (I.exactAt_succ_map pb) hP_Y G_Y R_Y i
  let e_cpx : (G_Y.mapHomologicalComplex (ComplexShape.up ℕ)).obj K_Y ≅
      (G_X.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
    (Functor.mapHomologicalComplexCompIso e_comp.symm (ComplexShape.up ℕ)).app I.cocomplex
  let e_hom : ((G_X.mapHomologicalComplex _).obj I.cocomplex).homology i ≃+
      ((G_Y.mapHomologicalComplex _).obj K_Y).homology i :=
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) i).mapIso
      e_cpx.symm).addCommGroupIsoToAddEquiv
  exact (e₁.trans e_hom).trans e₂.symm

/-- **Grothendieck's local point-excision theorem**: for a quasi-sober Noetherian space `X`, a
closed point `p : X` (`hp : IsClosed ({p} : Set X)`), and any abelian sheaf `F` on `X`,
cohomology supported at `{p}` on `X` is additively equivalent in every degree `i : ℕ` to
cohomology supported at `p₀ := ⟨p, mem_generizationLocus_self p⟩` of `j⁻¹ F` on
`X_p := TopCat.of ↥(generizationLocus p)`. -/
noncomputable def supportedHPointAddEquiv (F : X.Sheaf AddCommGrpCat.{u})
    {p : X} (hp : IsClosed ({p} : Set X)) (i : ℕ) :
    F.supportedH ⟨{p}, hp⟩ ⊤ i ≃+
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u}
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
            TopCat.of ↥(generizationLocus p) ⟶ X)).obj F).supportedH
        ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
          isClosed_singleton_generizationLocus hp⟩ ⊤ i :=
  supportedHPointAddEquivAux
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of ↥(generizationLocus p) ⟶ X)
    F ⟨{p}, hp⟩
    ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
      isClosed_singleton_generizationLocus hp⟩
    (supportedSectionsPointNatIso hp)
    (fun I k ↦ by
      have : TopCat.Presheaf.IsFlasque (I.cocomplex.X k).obj :=
        TauCeti.Topology.isFlasque_of_injective (I.cocomplex.X k)
      exact TopCat.Sheaf.isFlasque_sheafPullback_of_stableUnderGeneralization
        (stableUnderGeneralization_generizationLocus p) (I.cocomplex.X k))
    i

end PointExcision

section DisjointAndFiniteVanishing

variable {X : TopCat.{u}}

/-- Vanishing of supported cohomology on disjoint closed unions: if `Z₁` and `Z₂` are disjoint
closed subsets of `X` and both `F.supportedH Z₁ W n` and `F.supportedH Z₂ W n` are subsingletons,
then `F.supportedH (Z₁ ⊔ Z₂) W n` is also a subsingleton. -/
theorem subsingleton_supportedH_sup_of_disjoint (F : X.Sheaf AddCommGrpCat.{u})
    {Z₁ Z₂ : Closeds X} (hdisj : Disjoint (Z₁ : Set X) Z₂) {W : Opens X} {n : ℕ}
    (h₁ : Subsingleton (F.supportedH Z₁ W n)) (h₂ : Subsingleton (F.supportedH Z₂ W n)) :
    Subsingleton (F.supportedH (Z₁ ⊔ Z₂) W n) := by
  have hcov : W ≤ W ⊓ Z₁.compl ⊔ Z₂.compl := by
    intro x hxW
    by_cases hx₁ : x ∈ (Z₁ : Set X)
    · exact Opens.mem_sup.mpr (Or.inr fun hx₂ ↦ Set.disjoint_left.mp hdisj hx₁ hx₂)
    · exact Opens.mem_sup.mpr (Or.inl ⟨hxW, hx₁⟩)
  have hexc : F.supportedH Z₂ W n ≃+ F.supportedH Z₂ (W ⊓ Z₁.compl) n :=
    F.supportedHExcisionEquiv Z₂ inf_le_left hcov n
  have h₂' : Subsingleton (F.supportedH Z₂ (W ⊓ Z₁.compl) n) := hexc.symm.injective.subsingleton
  have hcompl_le : W ⊓ Z₁.compl ⊓ Z₂.compl ≤ (Z₁ ⊔ Z₂).compl := fun x ⟨⟨_, hx₁⟩, hx₂⟩ hx ↦ by
    rcases hx with hx₁' | hx₂'
    · exact hx₁ hx₁'
    · exact hx₂ hx₂'
  have htriv : Subsingleton (F.supportedH (Z₁ ⊔ Z₂) (W ⊓ Z₁.compl ⊓ Z₂.compl) n) :=
    F.subsingleton_supportedH_of_le_compl (Z₁ ⊔ Z₂) hcompl_le n
  have hres_zero : Subsingleton (F.supportedH (Z₁ ⊔ Z₂) (W ⊓ Z₁.compl) n) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    have hy0 : F.supportedHRestrict (Z₁ ⊔ Z₂) (inf_le_left : W ⊓ Z₁.compl ⊓ Z₂.compl ≤ W ⊓ Z₁.compl)
        n y = 0 := @Subsingleton.elim _ htriv _ _
    obtain ⟨z, rfl⟩ :=
      (F.exact_supportedHMap_supportedHRestrict (le_sup_right : Z₂ ≤ Z₁ ⊔ Z₂)
        (W ⊓ Z₁.compl) n y).mp hy0
    rw [@Subsingleton.elim _ h₂' z 0, map_zero]
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hx0 : F.supportedHRestrict (Z₁ ⊔ Z₂) (inf_le_left : W ⊓ Z₁.compl ≤ W) n x = 0 :=
    @Subsingleton.elim _ hres_zero _ _
  obtain ⟨z, rfl⟩ :=
    (F.exact_supportedHMap_supportedHRestrict (le_sup_left : Z₁ ≤ Z₁ ⊔ Z₂) W n x).mp hx0
  rw [@Subsingleton.elim _ h₁ z 0, map_zero]

/-- Vanishing of supported cohomology on a finite set of closed points: if `P : Finset X` consists
of closed points and `F.supportedH ⟨{p}, _⟩ W n` vanishes for every `p ∈ P`, then
`F.supportedH ⟨(P : Set X), _⟩ W n` vanishes. -/
theorem subsingleton_supportedH_finset_of_closedPoints (F : X.Sheaf AddCommGrpCat.{u})
    (P : Finset X) (hP : ∀ p ∈ P, IsClosed ({p} : Set X)) {W : Opens X} {n : ℕ}
    (hvan : ∀ p (hp : p ∈ P), Subsingleton (F.supportedH ⟨{p}, hP p hp⟩ W n)) :
    Subsingleton (F.supportedH ⟨(P : Set X), by
      simpa only [Set.biUnion_of_singleton] using
        P.finite_toSet.isClosed_biUnion fun p hp ↦ hP p hp⟩ W n) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have hbot : (⟨((∅ : Finset X) : Set X), by
        simpa only [Set.biUnion_of_singleton] using
          (∅ : Finset X).finite_toSet.isClosed_biUnion fun p hp ↦ hP p hp⟩ : Closeds X) = ⊥ :=
      Closeds.ext (by simp)
    rw [hbot]
    exact F.subsingleton_supportedH_of_le_compl ⊥ (fun _ _ hx ↦ hx) n
  | @insert a Q ha ih =>
    have hQ : ∀ p ∈ Q, IsClosed ({p} : Set X) := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have ha_cl : IsClosed ({a} : Set X) := hP a (Finset.mem_insert_self a Q)
    have hQ_cl : IsClosed (Q : Set X) := by
      simpa only [Set.biUnion_of_singleton] using
        Q.finite_toSet.isClosed_biUnion fun p hp ↦ hQ p hp
    have hsup :
        (⟨((insert a Q : Finset X) : Set X), by
          simpa only [Set.biUnion_of_singleton] using
            (insert a Q).finite_toSet.isClosed_biUnion fun p hp ↦ hP p hp⟩ : Closeds X) =
          ⟨{a}, ha_cl⟩ ⊔ ⟨(Q : Set X), hQ_cl⟩ :=
      Closeds.ext (by simp)
    rw [hsup]
    have hdisj : Disjoint ({a} : Set X) (Q : Set X) := Set.disjoint_singleton_left.mpr ha
    exact subsingleton_supportedH_sup_of_disjoint F hdisj
      (hvan a (Finset.mem_insert_self a Q))
      (ih hQ fun p hp ↦ hvan p (Finset.mem_insert_of_mem hp))

/-- Local point-excision form of finite closed-point union vanishing: in a quasi-sober Noetherian
space `X`, if `P : Finset X` consists of closed points and for every `p ∈ P` the local cohomology
at `p₀` of `j⁻¹ F` on `TopCat.of ↥(generizationLocus p)` vanishes in degree `n`, then
`F.supportedH ⟨(P : Set X), _⟩ ⊤ n` vanishes. -/
theorem subsingleton_supportedH_finset_of_generizationLocus [NoetherianSpace X] [QuasiSober X]
    (F : X.Sheaf AddCommGrpCat.{u}) (P : Finset X) (hP : ∀ p ∈ P, IsClosed ({p} : Set X))
    {n : ℕ}
    (hvan : ∀ p (hp : p ∈ P),
      Subsingleton (((TopCat.Sheaf.pullback AddCommGrpCat.{u}
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
            TopCat.of ↥(generizationLocus p) ⟶ X)).obj F).supportedH
        ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
          isClosed_singleton_generizationLocus (hP p hp)⟩ ⊤ n)) :
    Subsingleton (F.supportedH ⟨(P : Set X), by
      simpa only [Set.biUnion_of_singleton] using
        P.finite_toSet.isClosed_biUnion fun p hp ↦ hP p hp⟩ ⊤ n) :=
  subsingleton_supportedH_finset_of_closedPoints F P hP fun p hp ↦
    let _ : Subsingleton _ := hvan p hp
    (supportedHPointAddEquiv F (hP p hp) n).injective.subsingleton

end DisjointAndFiniteVanishing

section Witness

/-- Concrete `[Nontrivial]` point-excision witness on `PrimeSpectrum ℤ`: at a closed point `p`
above `2`, the generization locus `generizationLocus p` is a proper nontrivial subspace, and for
the skyscraper sheaf `F := skyscraperSheaf p (AddCommGrpCat.of ℤ)` both `F.supportedH S_X ⊤ 0` and
its local point-excision pullback `(j⁻¹ F).supportedH S_Y ⊤ 0` are nontrivial (while vanishing in
all positive degrees). -/
theorem exists_nontrivial_pointExcision_primeSpectrum_int :
    ∃ (p : TopCat.of (PrimeSpectrum ℤ)) (hp : IsClosed ({p} : Set (TopCat.of (PrimeSpectrum ℤ))))
      (F : (TopCat.of (PrimeSpectrum ℤ)).Sheaf AddCommGrpCat.{0}),
      Nontrivial ↥(generizationLocus p) ∧
        generizationLocus p ≠ Set.univ ∧
        Nontrivial (F.supportedH ⟨{p}, hp⟩ ⊤ 0) ∧
        Nontrivial (((TopCat.Sheaf.pullback AddCommGrpCat.{0}
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
              TopCat.of ↥(generizationLocus p) ⟶
                TopCat.of (PrimeSpectrum ℤ))).obj F).supportedH
          ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
            isClosed_singleton_generizationLocus hp⟩ ⊤ 0) ∧
        ∀ i : ℕ, Subsingleton (F.supportedH ⟨{p}, hp⟩ ⊤ (i + 1)) := by
  classical
  let X := TopCat.of (PrimeSpectrum ℤ)
  have h2ne : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  obtain ⟨m2, hm2_max, hm2_le⟩ := Ideal.exists_le_maximal _ h2ne
  let p : X := ⟨m2, hm2_max.isPrime⟩
  have hp : IsClosed ({p} : Set X) := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr hm2_max
  have h3ne : Ideal.span ({(3 : ℤ)} : Set ℤ) ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  obtain ⟨m3, hm3_max, hm3_le⟩ := Ideal.exists_le_maximal _ h3ne
  let q : X := ⟨m3, hm3_max.isPrime⟩
  let p0 : X := ⟨⊥, inferInstance⟩
  have hp0_mem : p0 ∈ generizationLocus p := by
    rw [mem_generizationLocus_iff, PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
    exact (bot_le : (⊥ : Ideal ℤ) ≤ m2)
  have hp0_ne : p0 ≠ p := by
    intro heq
    have hm_bot : m2 = ⊥ := (congrArg PrimeSpectrum.asIdeal heq).symm
    have hmem2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hm_bot ▸ hm2_le (Ideal.mem_span_singleton_self (2 : ℤ))
    exact absurd (Ideal.mem_bot.mp hmem2) (by decide)
  have hnt_locus : Nontrivial ↥(generizationLocus p) :=
    ⟨⟨⟨p0, hp0_mem⟩, ⟨p, mem_generizationLocus_self p⟩, fun h ↦ hp0_ne (congrArg Subtype.val h)⟩⟩
  have hq_nmem : q ∉ generizationLocus p := by
    intro hq
    rw [mem_generizationLocus_iff, PrimeSpectrum.closure_singleton,
      PrimeSpectrum.mem_zeroLocus] at hq
    have hle : m3 ≤ m2 := hq
    have hm_eq : m3 = m2 := hm3_max.eq_of_le hm2_max.ne_top hle
    have h2m3 : (2 : ℤ) ∈ m3 := hm_eq ▸ hm2_le (Ideal.mem_span_singleton_self (2 : ℤ))
    have h3m3 : (3 : ℤ) ∈ m3 := hm3_le (Ideal.mem_span_singleton_self (3 : ℤ))
    have h1m3 : (1 : ℤ) ∈ m3 := by
      have : (3 : ℤ) - 2 = 1 := by decide
      rw [← this]
      exact m3.sub_mem h3m3 h2m3
    exact hm3_max.ne_top (Ideal.eq_top_of_isUnit_mem m3 h1m3 isUnit_one)
  have hlocus_ne : generizationLocus p ≠ Set.univ := fun h ↦ hq_nmem (h ▸ Set.mem_univ q)
  let F : X.Sheaf AddCommGrpCat.{0} := skyscraperSheaf p (AddCommGrpCat.of ℤ)
  have hF_nt : Nontrivial (F.supportedH ⟨{p}, hp⟩ ⊤ 0) := by
    have hF_top_nt : Nontrivial (F.obj.obj (op ⊤)) := by
      let e : F.obj.obj (op ⊤) ≅ AddCommGrpCat.of ℤ :=
        eqToIso (ite_eq_left (by trivial : p ∈ (⊤ : Opens X)))
      exact e.symm.addCommGroupIsoToAddEquiv.injective.nontrivial
    have hker : F.supportedSections ⟨{p}, hp⟩ ⊤ = ⊤ := by
      refine eq_top_iff.mpr fun s _ ↦ ?_
      rw [mem_supportedSections_iff]
      have hsub : Subsingleton (F.obj.obj (op (⊤ ⊓ (⟨{p}, hp⟩ : Closeds X).compl))) := by
        have hp_nmem : p ∉ (⊤ ⊓ (⟨{p}, hp⟩ : Closeds X).compl : Opens X) := fun h ↦ h.2 rfl
        let e0 : F.obj.obj (op (⊤ ⊓ (⟨{p}, hp⟩ : Closeds X).compl)) ≅
            Limits.terminal AddCommGrpCat.{0} :=
          eqToIso (ite_eq_right hp_nmem)
        have hterm : IsTerminal (F.obj.obj (op (⊤ ⊓ (⟨{p}, hp⟩ : Closeds X).compl))) :=
          IsTerminal.ofIso Limits.terminalIsTerminal e0.symm
        exact ((hterm.uniqueUpToIso
          (AddCommGrpCat.isZero_of_subsingleton
            (AddCommGrpCat.of PUnit)).isTerminal).addCommGroupIsoToAddEquiv).subsingleton
      exact Subsingleton.elim _ _
    have hsec_nt : Nontrivial (F.supportedSections ⟨{p}, hp⟩ ⊤) := by
      rw [hker]
      obtain ⟨a, b, hab⟩ := hF_top_nt
      exact ⟨⟨⟨a, trivial⟩, ⟨b, trivial⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
    exact (F.supportedHZeroEquiv ⟨{p}, hp⟩ ⊤).symm.injective.nontrivial
  have hG_nt : Nontrivial (((TopCat.Sheaf.pullback AddCommGrpCat.{0}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ↥(generizationLocus p) ⟶ X)).obj F).supportedH
      ⟨{(⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))},
        isClosed_singleton_generizationLocus hp⟩ ⊤ 0) :=
    (supportedHPointAddEquiv F hp 0).injective.nontrivial
  have hvan : ∀ i : ℕ, Subsingleton (F.supportedH ⟨{p}, hp⟩ ⊤ (i + 1)) := fun i ↦ by
    have : TopCat.Presheaf.IsFlasque F.obj := TauCeti.Topology.isFlasque_skyscraperSheaf p _
    exact relativeH'.subsingleton_succ_of_isFlasque F _ i
  exact ⟨p, hp, F, hnt_locus, hlocus_ne, hF_nt, hG_nt, hvan⟩

end Witness

end CategoryTheory.Sheaf

end PaperLib
