module

public import PaperLib.CategoryTheory.Galois.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
import TauCeti.AlgebraicGeometry.FiniteEtale.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.RingTheory.Etale.Field

/-!
# Exactness of Base Change, Stalk Rank, and the Fundamental-Group Dictionary

This module establishes exactness of scheme pullback on finite étale schemes, identifies
categorical connectedness and intrinsic Galois degree with Zariski connectedness and flat stalk
rank, and develops Grothendieck's étale fundamental-group dictionary along morphisms of schemes:

1. **Exactness of base change**: along any scheme morphism `f : T ⟶ S`, `pullback f` preserves
   finite-group quotients (`preservesColimitsOfShape_singleObj_pullback`) and is exact
   (`instIsExactFunctorPullback`).
2. **Initiality, connectedness, and stalk rank**: characterizes initial, terminal, and connected
   objects (`nonempty_isInitial_iff_isEmpty`, `nonempty_isTerminal_iff_isIso`,
   `isConnected_iff_connectedSpace`), and on connected `S` proves `X.obj.hom.finrank s = degree X`
   (`finrank_eq_degree`) with global constancy and `Aut X` divisibility/Galois criteria.
3. **Fundamental-group dictionary and homotopy exactness**: identifies `mapAutFiber` with `piOne`
   (`mapAutFiber_eq_piOne`) and characterizes surjectivity, injectivity, categorical equivalence
   (`mapAutFiberContinuousMulEquiv`), triviality, and three-term homotopy exactness.
4. **Base-change witnesses**: contrasts `Spec ℂ ⟶ Spec ℝ` (non-full, non-surjective on `π₁`) with
   identity pullback `𝟙 S` (`instIsEquivalencePullbackId`).

## Main declarations

- `TauCeti.FiniteEtaleScheme.instIsExactFunctorPullback`,
  `TauCeti.FiniteEtaleScheme.preservesColimitsOfShape_singleObj_pullback`
- `TauCeti.FiniteEtaleScheme.isConnected_iff_connectedSpace`,
  `TauCeti.FiniteEtaleScheme.finrank_eq_degree`, `TauCeti.FiniteEtaleScheme.finrank_eq_finrank`,
  `TauCeti.FiniteEtaleScheme.card_aut_dvd_finrank`,
  `TauCeti.FiniteEtaleScheme.isGalois_iff_card_aut_eq_finrank`
- `TauCeti.FiniteEtaleScheme.mapAutFiber_eq_piOne`,
  `TauCeti.FiniteEtaleScheme.tfae_surjective_mapAutFiber`,
  `TauCeti.FiniteEtaleScheme.tfae_injective_mapAutFiber`,
  `TauCeti.FiniteEtaleScheme.isEquivalence_pullback_iff_bijective_mapAutFiber`,
  `TauCeti.FiniteEtaleScheme.mapAutFiberContinuousMulEquiv`,
  `TauCeti.FiniteEtaleScheme.range_mapAutFiber_eq_ker_mapAutFiber_iff`
- `TauCeti.FiniteEtaleScheme.not_connectedSpace_pullback_specRealComplex`,
  `TauCeti.FiniteEtaleScheme.not_surjective_mapAutFiber_realToComplex`,
  `TauCeti.FiniteEtaleScheme.instIsEquivalencePullbackId`
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open MonoidalCategory FintypeCatDiscrete

universe u

namespace TauCeti.FiniteEtaleScheme

/-! ### 1. Exactness of Base Change on Finite Étale Schemes -/

section ExactPullback
variable {S T : Scheme.{u}}

/-- Along any morphism of schemes `f : T ⟶ S`, `pullback f` preserves categorical quotients by
finite groups in `Type u`. -/
theorem preservesColimitsOfShape_singleObj_pullback_univ (f : T ⟶ S) {G : Type u} [Group G]
    [Finite G] : PreservesColimitsOfShape (SingleObj G) (pullback f) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨by
    let m : colimit (K ⋙ pullback f) ⟶ (pullback f).obj c.pt :=
      colimit.desc (K ⋙ pullback f) ((pullback f).mapCocone c)
    suffices IsIso m from IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext (asIso m))
    have hSheafIso : IsIso ((toSheaf T).map m) := by
      refine (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' T).jointlyReflectIsomorphisms
        (Type u)).isIso_iff _).mpr fun Φ ↦ ?_
      obtain ⟨Φ, ⟨t⟩⟩ := Φ
      let x : Spec (.of (SeparableClosure (T.residueField t))) ⟶ T :=
        (T.SpecToEquivOfField (SeparableClosure (T.residueField t))).invFun
          ⟨t, CommRingCat.ofHom (algebraMap (T.residueField t) _)⟩
      change IsIso ((toSheaf T ⋙ (Scheme.pointSmallEtale x).sheafFiber).map m)
      have hnat := (toSheafCompSheafFiberIso x).hom.naturality m
      let H₁ := isColimitOfPreserves (fiber x) (colimit.isColimit (K ⋙ pullback f))
      let H₂ : IsColimit ((fiber x).mapCocone ((pullback f).mapCocone c)) :=
        IsColimit.mapCoconeEquiv (pullbackCompFiberIso f x).symm
          (isColimitOfPreserves (fiber (x ≫ f)) hc)
      have hm_eq : (IsColimit.coconePointUniqueUpToIso H₁ H₂).hom = (fiber x).map m :=
        H₁.hom_ext fun j ↦ by
          simpa [m, ← Functor.map_comp] using IsColimit.comp_coconePointUniqueUpToIso_hom H₁ H₂ j
      have : IsIso ((fiber x).map m) := hm_eq ▸ inferInstance
      have : IsIso ((fiber x ⋙ FintypeCat.incl).map m) :=
        show IsIso (FintypeCat.incl.map ((fiber x).map m)) from inferInstance
      have : IsIso (((toSheaf T ⋙ (Scheme.pointSmallEtale x).sheafFiber).map m) ≫
          (toSheafCompSheafFiberIso x).hom.app _) := hnat ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ ((toSheafCompSheafFiberIso x).hom.app _)
    exact isIso_of_reflects_iso m (toSheaf T)⟩⟩

/-- Along any scheme morphism `f : T ⟶ S`, `pullback f` is an exact functor between pre-Galois
categories. -/
instance instIsExactFunctorPullback (f : T ⟶ S) :
    PreGaloisCategory.IsExactFunctor (pullback f) where
  preservesQuotientsByFiniteGroups _ := preservesColimitsOfShape_singleObj_pullback_univ f

/-- Base change `pullback f` preserves categorical quotients by universe-polymorphic finite
groups. -/
theorem preservesColimitsOfShape_singleObj_pullback (f : T ⟶ S) {G : Type*} [Group G] [Finite G] :
    PreservesColimitsOfShape (SingleObj G) (pullback f) := inferInstance

end ExactPullback

/-! ### 2. Topological Connectedness, Initiality, and Global Constancy of Stalk Rank -/

section InitialTerminalAndConnected
variable {S : Scheme.{u}}

/-- Every initial object of `FiniteEtaleScheme S` has empty underlying topological space. -/
theorem isEmpty_of_isInitial {X : FiniteEtaleScheme S} (hX : Limits.IsInitial X) :
    IsEmpty X.obj.left :=
  isInitial_iff_isEmpty.mp ⟨hX.isInitialObj ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S) X⟩

/-- Every finite étale `S`-scheme with empty underlying space is initial in
`FiniteEtaleScheme S`. -/
noncomputable def isInitialOfIsEmpty (X : FiniteEtaleScheme S) [IsEmpty X.obj.left] :
    Limits.IsInitial X :=
  let h₀ := (isInitial_iff_isEmpty.mpr ‹IsEmpty X.obj.left›).some
  { desc := fun s ↦ ObjectProperty.homMk (Over.homMk (h₀.to s.pt.obj.left) (h₀.hom_ext _ _))
    fac := fun _ j ↦ j.as.elim
    uniq := fun _ _ _ ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h₀.hom_ext _ _)) }

/-- `X : FiniteEtaleScheme S` is initial iff its underlying scheme is empty. -/
@[simp, grind =]
theorem nonempty_isInitial_iff_isEmpty (X : FiniteEtaleScheme S) :
    Nonempty (Limits.IsInitial X) ↔ IsEmpty X.obj.left :=
  ⟨fun ⟨hX⟩ ↦ isEmpty_of_isInitial hX, fun _ ↦ ⟨isInitialOfIsEmpty X⟩⟩

/-- Every terminal object of `FiniteEtaleScheme S` has an isomorphism as structure morphism. -/
theorem isIso_hom_of_isTerminal {X : FiniteEtaleScheme S} (hX : Limits.IsTerminal X) :
    IsIso X.obj.hom := by
  let e : X.obj ≅ Over.mk (𝟙 S) :=
    Limits.IsTerminal.uniqueUpToIso (hX.isTerminalObj (finiteEtaleSchemeProperty S).ι X)
      Over.mkIdTerminal
  have hw : e.hom.left ≫ (Over.mk (𝟙 S)).hom = X.obj.hom := Over.w e.hom
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  have : IsIso (Over.mk (𝟙 S)).hom := by change IsIso (𝟙 S); infer_instance
  exact hw ▸ IsIso.comp_isIso

/-- Every finite étale `S`-scheme with isomorphic structure morphism is terminal in
`FiniteEtaleScheme S`. -/
noncomputable def isTerminalOfIsIsoHom (X : FiniteEtaleScheme S) [IsIso X.obj.hom] :
    Limits.IsTerminal X :=
  Limits.IsTerminal.isTerminalOfObj (finiteEtaleSchemeProperty S).ι X
    (Over.mkIdTerminal.ofIso (Over.isoMk (asIso X.obj.hom).symm (by simp)))

/-- `X : FiniteEtaleScheme S` is terminal iff `X.obj.hom : X.obj.left ⟶ S` is an isomorphism. -/
@[simp, grind =]
theorem nonempty_isTerminal_iff_isIso (X : FiniteEtaleScheme S) :
    Nonempty (Limits.IsTerminal X) ↔ IsIso X.obj.hom :=
  ⟨fun ⟨hX⟩ ↦ isIso_hom_of_isTerminal hX, fun _ ↦ ⟨isTerminalOfIsIsoHom X⟩⟩

/-- On any base scheme `S`, `X : FiniteEtaleScheme S` is categorically connected iff its underlying
topological space `X.obj.left` is connected. -/
theorem isConnected_iff_connectedSpace (X : FiniteEtaleScheme S) :
    PreGaloisCategory.IsConnected X ↔ ConnectedSpace X.obj.left := by
  constructor
  · intro hX
    have hne : Nonempty X.obj.left :=
      not_isEmpty_iff.mp fun _ ↦ hX.notInitial (isInitialOfIsEmpty X)
    have hclopen (U_set : Set X.obj.left) (hU : IsClopen U_set) (hUne : U_set.Nonempty) :
        U_set = Set.univ := by
      obtain ⟨x₀, hx₀⟩ := hUne
      let U : X.obj.left.Opens := ⟨U_set, hU.isOpen⟩
      let ι : clopenSubscheme U hU.isClosed ⟶ X := clopenSubschemeι U hU.isClosed
      have hZ_notInit : Limits.IsInitial (clopenSubscheme U hU.isClosed) → False := fun hZ ↦ by
        obtain ⟨z₀, _⟩ : x₀ ∈ Set.range ι.hom.left :=
          (range_clopenSubschemeι_hom_left U hU.isClosed).symm ▸ hx₀
        exact (isEmpty_of_isInitial hZ).false z₀
      have : IsIso ι := hX.noTrivialComponent _ ι hZ_notInit
      have : Surjective ι.hom.left := inferInstance
      refine Set.univ_subset_iff.mp fun x _ ↦ ?_
      obtain ⟨z, rfl⟩ := ι.hom.left.surjective x
      have hz : ι.hom.left z ∈ Set.range ι.hom.left := ⟨z, rfl⟩
      rwa [range_clopenSubschemeι_hom_left] at hz
    exact
      { toPreconnectedSpace := ⟨fun u v hu hv huv ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩ ↦ by
          by_contra hdisj
          have huv_empty : u ∩ v = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨z, hz⟩ ↦
            hdisj ⟨z, Set.mem_univ z, hz⟩
          have hu_eq : u = vᶜ := Set.Subset.antisymm
            (fun z hzu hzv ↦ Set.eq_empty_iff_forall_notMem.mp huv_empty z ⟨hzu, hzv⟩)
            (fun z hzv ↦ (huv (Set.mem_univ z)).resolve_right hzv)
          have hu_univ : u = Set.univ := hclopen u ⟨hu_eq ▸ hv.isClosed_compl, hu⟩ ⟨x₁, hx₁⟩
          exact Set.eq_empty_iff_forall_notMem.mp huv_empty x₂ ⟨hu_univ ▸ Set.mem_univ x₂, hx₂⟩⟩
        toNonempty := hne }
  · intro _
    refine ⟨fun hI ↦ (isEmpty_of_isInitial hI).false (Classical.arbitrary X.obj.left),
      fun Z i _ hni ↦ ?_⟩
    obtain ⟨z₀⟩ : Nonempty Z.obj.left := not_isEmpty_iff.mp fun _ ↦ hni (isInitialOfIsEmpty Z)
    have hclopen : IsClopen (Set.range i.hom.left) :=
      ⟨i.hom.left.isClosedMap.isClosed_range, i.hom.left.isOpenMap.isOpen_range⟩
    have : Surjective i.hom.left := ⟨Set.range_eq_univ.mp (hclopen.eq_univ ⟨_, z₀, rfl⟩)⟩
    have : Epi i := epi_of_surjective i
    exact isIso_of_mono_of_epi i

/-- Every finite étale `S`-scheme with connected underlying space is categorically connected. -/
instance instIsConnectedOfConnectedSpace (X : FiniteEtaleScheme S) [ConnectedSpace X.obj.left] :
    PreGaloisCategory.IsConnected X := (isConnected_iff_connectedSpace X).mpr ‹_›

/-- Every categorically connected object of `FiniteEtaleScheme S` has connected underlying space. -/
theorem connectedSpace_of_isConnected (X : FiniteEtaleScheme S) [PreGaloisCategory.IsConnected X] :
    ConnectedSpace X.obj.left := (isConnected_iff_connectedSpace X).mp ‹_›

end InitialTerminalAndConnected

section StalkRank
variable {S : Scheme.{u}} [ConnectedSpace S]

/-- Over a connected scheme `S`, the flat stalk rank `X.obj.hom.finrank s` of any finite étale cover
`X` at any point `s : S` equals `GaloisCategory.degree X`. -/
@[simp, grind =]
theorem finrank_eq_degree (X : FiniteEtaleScheme S) (s : S) :
    X.obj.hom.finrank s = GaloisCategory.degree X := by
  let K := S.residueField s
  let Ω := AlgebraicClosure K
  let x : Spec (.of Ω) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ S.fromSpecResidueField s
  let p : Spec (.of Ω) := default
  have hxp : x p = s := S.fromSpecResidueField_apply s _
  rw [← GaloisCategory.card_fiber_eq_degree (fiber x) X, fiber_def, Functor.comp_obj]
  let W : FiniteEtaleScheme (Spec (.of Ω)) := (pullback x).obj X
  have hcard1 : Nat.card ((equivOfIsSepClosed Ω).functor.obj W) =
      Nat.card (Over.mk (𝟙 (Spec (.of Ω))) ⟶ W.obj) :=
    Nat.card_congr ((equivOfIsSepClosedFunctorCompInclIso Ω).app W).toEquiv
  let eTerm : Over.mk (𝟙 (Spec (.of Ω))) ≅ 𝟙_ (Over (Spec (.of Ω))) :=
    Limits.IsTerminal.uniqueUpToIso Over.mkIdTerminal CartesianMonoidalCategory.isTerminalTensorUnit
  let eW : W.obj ≅ Over.mk W.obj.hom := Over.isoMk (Iso.refl _) (Category.id_comp _)
  have hcard2 : Nat.card (Over.mk (𝟙 (Spec (.of Ω))) ⟶ W.obj) =
      Nat.card (𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk W.obj.hom) :=
    Nat.card_congr (Iso.homCongr eTerm.symm eW)
  have hcard3 : Nat.card (𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk W.obj.hom) = W.obj.hom.finrank p :=
    W.obj.hom.natCard_eq_finrank_of_etale p
  have hpb : IsPullback (Limits.pullback.fst X.obj.hom x) W.obj.hom X.obj.hom x :=
    IsPullback.of_hasPullback X.obj.hom x
  have hfin : W.obj.hom.finrank p = X.obj.hom.finrank s :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb p).trans (congrArg _ hxp)
  exact hfin.symm.trans (hcard3.symm.trans (hcard2.symm.trans hcard1.symm))

/-- Over a connected scheme `S`, the flat stalk rank of `X : FiniteEtaleScheme S` is constant. -/
theorem finrank_eq_finrank (X : FiniteEtaleScheme S) (s s' : S) :
    X.obj.hom.finrank s = X.obj.hom.finrank s' :=
  (finrank_eq_degree X s).trans (finrank_eq_degree X s').symm

/-- Over a connected scheme `S`, `X.obj.hom.finrank s = 0` iff `X.obj.left` is empty. -/
theorem finrank_eq_zero_iff_isEmpty (X : FiniteEtaleScheme S) (s : S) :
    X.obj.hom.finrank s = 0 ↔ IsEmpty X.obj.left := by
  rw [finrank_eq_degree, GaloisCategory.degree_eq_zero_iff, nonempty_isInitial_iff_isEmpty]

/-- Over a connected scheme `S`, `X.obj.hom.finrank s = 1` iff `X.obj.hom` is an isomorphism. -/
theorem finrank_eq_one_iff_isIso (X : FiniteEtaleScheme S) (s : S) :
    X.obj.hom.finrank s = 1 ↔ IsIso X.obj.hom := by
  rw [finrank_eq_degree, GaloisCategory.degree_eq_one_iff_isTerminal, nonempty_isTerminal_iff_isIso]

/-- Over a connected scheme `S`, for connected `X : FiniteEtaleScheme S` (`[IsConnected X]` or
`[ConnectedSpace X.obj.left]`), `Nat.card (Aut X)` divides `X.obj.hom.finrank s`. -/
theorem card_aut_dvd_finrank (X : FiniteEtaleScheme S) [PreGaloisCategory.IsConnected X] (s : S) :
    Nat.card (Aut X) ∣ X.obj.hom.finrank s :=
  finrank_eq_degree X s ▸ PreGaloisCategory.card_aut_dvd_degree X

/-- Over a connected scheme `S`, connected `X : FiniteEtaleScheme S` (`[IsConnected X]` or
`[ConnectedSpace X.obj.left]`) is Galois iff `Nat.card (Aut X) = X.obj.hom.finrank s`. -/
theorem isGalois_iff_card_aut_eq_finrank (X : FiniteEtaleScheme S)
    [PreGaloisCategory.IsConnected X] (s : S) :
    PreGaloisCategory.IsGalois X ↔ Nat.card (Aut X) = X.obj.hom.finrank s := by
  rw [finrank_eq_degree, PreGaloisCategory.isGalois_iff_card_aut_eq_degree]

end StalkRank

/-! ### 3. Fundamental-Group Dictionary and Homotopy Exactness -/

section PiOneGeneral
variable {S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

private theorem piOne_isoWhiskerRight {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {P P' : C₁ ⥤ C₂} (e : P ≅ P') {F : C₂ ⥤ FintypeCat.{u}} {G : C₁ ⥤ FintypeCat.{u}}
    (γ : P' ⋙ F ≅ G) :
    PreGaloisCategory.piOne P (Functor.isoWhiskerRight e F ≪≫ γ) =
      PreGaloisCategory.piOne P' γ := by
  ext σ Y z
  have hnat := ConcreteCategory.congr_hom (σ.asIso.hom.naturality (e.hom.app Y))
    (F.map (e.inv.app Y) (γ.inv.app Y z))
  simp only [FintypeCat.comp_apply] at hnat
  have hinv : F.map (e.hom.app Y) (F.map (e.inv.app Y) (γ.inv.app Y z)) = γ.inv.app Y z := by
    rw [← FintypeCat.comp_apply, ← F.map_comp, Iso.inv_hom_id_app, F.map_id, FintypeCat.id_apply]
  simp only [PreGaloisCategory.piOne_hom_app_apply, Iso.trans_hom, Iso.trans_inv,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv, NatTrans.comp_app,
    Functor.whiskerRight_app, FintypeCat.comp_apply]
  rw [← hnat, hinv]

/-- For any scheme morphism `f : T ⟶ S` and `h : x ≫ f = y`, `mapAutFiber f h` coincides with
`PreGaloisCategory.piOne (pullback f) _` along `pullbackCompFiberIso f x`. -/
theorem mapAutFiber_eq_piOne (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S}
    (h : x ≫ f = y) :
    mapAutFiber f h =
      PreGaloisCategory.piOne (pullback f)
        (pullbackCompFiberIso f x ≪≫ eqToIso (congrArg fiber h)) := by
  subst h
  ext σ X z
  have h1 := congrArg (fun φ : (fiber (x ≫ f)).obj X ⟶ (fiber (x ≫ f)).obj X ↦ φ z)
    (mapFiberIso_hom_app f σ.asIso X)
  simpa only [mapAutFiber_apply_asIso, PreGaloisCategory.piOne_hom_app_apply, Iso.trans_hom,
    Iso.trans_inv, eqToIso_refl, Iso.trans_refl, FintypeCat.comp_apply] using h1

/-- Along any morphism `f : T ⟶ S`, `pullback f` preserves categorically connected objects iff it
preserves connectedness of underlying topological spaces. -/
theorem preservesIsConnected_pullback_iff_preservesConnectedSpace (f : T ⟶ S) :
    PreGaloisCategory.PreservesIsConnected (pullback f) ↔
      ∀ X : FiniteEtaleScheme S,
        ConnectedSpace X.obj.left → ConnectedSpace (((pullback f).obj X).obj.left) :=
  ⟨fun h X hX ↦
    have : PreGaloisCategory.IsConnected X := (isConnected_iff_connectedSpace X).mpr hX
    (isConnected_iff_connectedSpace _).mp
      (@PreGaloisCategory.PreservesIsConnected.preserves _ _ _ _ (pullback f) h X inferInstance),
   fun h ↦ ⟨fun {X} hX ↦ (isConnected_iff_connectedSpace _).mpr
     (h X ((isConnected_iff_connectedSpace X).mp hX))⟩⟩

/-- `mapAutFiber f h` is injective iff it is a closed topological embedding. -/
theorem injective_mapAutFiber_iff_isClosedEmbedding (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Function.Injective (mapAutFiber f h) ↔ Topology.IsClosedEmbedding (mapAutFiber f h) :=
  (ProfiniteGrp.isClosedEmbedding_iff_injective (mapAutFiber f h)).symm

/-- Topological group isomorphism `Aut (fiber x) ≃ₜ* Aut (fiber y)` induced by `mapAutFiber f h`
whenever `pullback f` is an equivalence of categories (without connectedness assumptions). -/
noncomputable def mapAutFiberContinuousMulEquiv (f : T ⟶ S) [(pullback f).IsEquivalence]
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Aut (fiber x) ≃ₜ* Aut (fiber y) := by
  let E := (pullback f).asEquivalence
  let α : E.functor ⋙ fiber x ≅ fiber y :=
    pullbackCompFiberIso f x ≪≫ eqToIso (congrArg fiber h)
  let β : E.inverse ⋙ fiber y ≅ fiber x :=
    Functor.isoWhiskerLeft E.inverse α.symm ≪≫
      (Functor.associator E.inverse E.functor (fiber x)).symm ≪≫
      Functor.isoWhiskerRight E.counitIso (fiber x) ≪≫ Functor.leftUnitor (fiber x)
  let invMap : Aut (fiber y) →ₜ* Aut (fiber x) := PreGaloisCategory.piOne E.inverse β
  have hcomp_left : invMap.comp (mapAutFiber f h) = ContinuousMonoidHom.id (Aut (fiber x)) := by
    rw [mapAutFiber_eq_piOne f h]
    change (PreGaloisCategory.piOne E.inverse β).comp (PreGaloisCategory.piOne E.functor α) = _
    rw [← PreGaloisCategory.piOne_comp E.inverse E.functor α β]
    have hiso : (Functor.associator E.inverse E.functor (fiber x)).symm ≪≫
        Functor.isoWhiskerLeft E.inverse α ≪≫ β =
          Functor.isoWhiskerRight E.counitIso (fiber x) ≪≫ Functor.leftUnitor (fiber x) := by
      ext Z : 3; simp [β]
    rw [hiso, piOne_isoWhiskerRight E.counitIso (Functor.leftUnitor (fiber x)),
      PreGaloisCategory.piOne_id]
  have hcomp_right : (mapAutFiber f h).comp invMap = ContinuousMonoidHom.id (Aut (fiber y)) := by
    rw [mapAutFiber_eq_piOne f h]
    change (PreGaloisCategory.piOne E.functor α).comp (PreGaloisCategory.piOne E.inverse β) = _
    rw [← PreGaloisCategory.piOne_comp E.functor E.inverse β α]
    have hiso : (Functor.associator E.functor E.inverse (fiber y)).symm ≪≫
        Functor.isoWhiskerLeft E.functor β ≪≫ α =
          Functor.isoWhiskerRight E.unitIso.symm (fiber y) ≪≫ Functor.leftUnitor (fiber y) := by
      ext X : 3
      have htri : E.counitIso.hom.app (E.functor.obj X) = E.functor.map (E.unitIso.inv.app X) := by
        rw [← cancel_epi (E.functor.map (E.unitIso.hom.app X)), ← E.functor.map_comp,
          Iso.hom_inv_id_app, E.functor.map_id]
        exact E.functor_unitIso_comp X
      dsimp [β]
      rw [Category.id_comp, Category.id_comp, Category.comp_id, htri]
      have hnat := α.inv.naturality (E.unitIso.inv.app X)
      dsimp at hnat
      rw [← hnat, Category.assoc, α.inv_hom_id_app, Category.comp_id]
    rw [hiso, piOne_isoWhiskerRight E.unitIso.symm (Functor.leftUnitor (fiber y)),
      PreGaloisCategory.piOne_id]
  exact
    { toMulEquiv :=
        { toFun := mapAutFiber f h
          invFun := invMap
          left_inv := fun σ ↦ DFunLike.congr_fun hcomp_left σ
          right_inv := fun τ ↦ DFunLike.congr_fun hcomp_right τ
          map_mul' := map_mul (mapAutFiber f h) }
      continuous_toFun := (mapAutFiber f h).continuous
      continuous_invFun := invMap.continuous }

/-- Applying `mapAutFiberContinuousMulEquiv f h` to `σ : Aut (fiber x)` agrees with
`mapAutFiber f h σ`. -/
@[simp, grind =]
theorem mapAutFiberContinuousMulEquiv_apply (f : T ⟶ S) [(pullback f).IsEquivalence]
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) (σ : Aut (fiber x)) :
    mapAutFiberContinuousMulEquiv f h σ = mapAutFiber f h σ := by rfl

/-- Coercing `mapAutFiberContinuousMulEquiv f h` to a continuous monoid homomorphism recovers
`mapAutFiber f h`. -/
@[simp]
theorem toContinuousMonoidHom_mapAutFiberContinuousMulEquiv (f : T ⟶ S)
    [(pullback f).IsEquivalence] {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    (mapAutFiberContinuousMulEquiv f h : Aut (fiber x) →ₜ* Aut (fiber y)) = mapAutFiber f h := by
  ext σ; rfl

/-- `mapAutFiber f h` is right-inverse to `(mapAutFiberContinuousMulEquiv f h).symm`. -/
@[simp]
theorem mapAutFiber_mapAutFiberContinuousMulEquiv_symm (f : T ⟶ S) [(pullback f).IsEquivalence]
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) (τ : Aut (fiber y)) :
    mapAutFiber f h ((mapAutFiberContinuousMulEquiv f h).symm τ) = τ :=
  (mapAutFiberContinuousMulEquiv f h).apply_symm_apply τ

/-- `(mapAutFiberContinuousMulEquiv f h).symm` is left-inverse to `mapAutFiber f h`. -/
@[simp]
theorem mapAutFiberContinuousMulEquiv_symm_mapAutFiber (f : T ⟶ S) [(pullback f).IsEquivalence]
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) (σ : Aut (fiber x)) :
    (mapAutFiberContinuousMulEquiv f h).symm (mapAutFiber f h σ) = σ :=
  (mapAutFiberContinuousMulEquiv f h).symm_apply_apply σ

end PiOneGeneral

section PiOneConnected
variable {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Along `f : T ⟶ S` between connected schemes, `mapAutFiber f h` is surjective iff `pullback f`
is full. -/
theorem surjective_mapAutFiber_iff_full (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Function.Surjective (mapAutFiber f h) ↔ (pullback f).Full := by
  rw [mapAutFiber_eq_piOne f h]; exact PreGaloisCategory.surjective_piOne_iff_full (pullback f) _

/-- Along `f : T ⟶ S` between connected schemes, `mapAutFiber f h` is surjective iff `pullback f`
preserves categorically connected objects. -/
theorem surjective_mapAutFiber_iff_preservesIsConnected (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Function.Surjective (mapAutFiber f h) ↔
      PreGaloisCategory.PreservesIsConnected (pullback f) := by
  rw [mapAutFiber_eq_piOne f h]
  exact PreGaloisCategory.surjective_piOne_iff_preservesIsConnected (pullback f) _

/-- Along `f : T ⟶ S` between connected schemes, `mapAutFiber f h` is surjective iff base change
preserves Zariski connectedness of finite étale covers. -/
theorem surjective_mapAutFiber_iff_preservesConnectedSpace (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Function.Surjective (mapAutFiber f h) ↔
      ∀ X : FiniteEtaleScheme S,
        ConnectedSpace X.obj.left → ConnectedSpace (((pullback f).obj X).obj.left) :=
  (surjective_mapAutFiber_iff_preservesIsConnected f h).trans
    (preservesIsConnected_pullback_iff_preservesConnectedSpace f)

/-- Along `f : T ⟶ S` between connected schemes, `pullback f` is full iff it preserves Zariski
connectedness of finite étale covers. -/
theorem full_pullback_iff_preservesConnectedSpace (f : T ⟶ S) :
    (pullback f).Full ↔
      ∀ X : FiniteEtaleScheme S,
        ConnectedSpace X.obj.left → ConnectedSpace (((pullback f).obj X).obj.left) :=
  (PreGaloisCategory.full_iff_preservesIsConnected (pullback f)).trans
    (preservesIsConnected_pullback_iff_preservesConnectedSpace f)

/-- Four-way equivalence characterizing surjectivity of `mapAutFiber f h` along a morphism
`f : T ⟶ S` between connected schemes. -/
theorem tfae_surjective_mapAutFiber (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    List.TFAE
      [Function.Surjective (mapAutFiber f h),
        (pullback f).Full,
        PreGaloisCategory.PreservesIsConnected (pullback f),
        ∀ X : FiniteEtaleScheme S,
          ConnectedSpace X.obj.left → ConnectedSpace (((pullback f).obj X).obj.left)] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← surjective_mapAutFiber_iff_full f h, ← surjective_mapAutFiber_iff_preservesIsConnected f h,
    ← surjective_mapAutFiber_iff_preservesConnectedSpace f h, iff_self, and_self]

/-- Along `f : T ⟶ S` between connected schemes, `mapAutFiber f h` is injective iff every
`Y : FiniteEtaleScheme T` embeds monomorphically into `(pullback f).obj X` for some `X`. -/
theorem injective_mapAutFiber_iff_forall_mono (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Function.Injective (mapAutFiber f h) ↔
      ∀ Y : FiniteEtaleScheme T, ∃ (X : FiniteEtaleScheme S) (i : Y ⟶ (pullback f).obj X),
        Mono i := by
  rw [mapAutFiber_eq_piOne f h]; exact PreGaloisCategory.injective_piOne_iff_forall_mono _ _

/-- Along `f : T ⟶ S` between connected schemes, `mapAutFiber f h` is injective iff every connected
`Y : FiniteEtaleScheme T` is an epimorphic quotient of a connected component of `(pullback f).obj X`
for some Galois cover `X : FiniteEtaleScheme S`. -/
theorem injective_mapAutFiber_iff_forall_galois_subquotient (f : T ⟶ S)
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Function.Injective (mapAutFiber f h) ↔
      ∀ Y : FiniteEtaleScheme T, PreGaloisCategory.IsConnected Y →
        ∃ (X : FiniteEtaleScheme S) (_ : PreGaloisCategory.IsGalois X)
          (S₀ : FiniteEtaleScheme T) (_ : PreGaloisCategory.IsConnected S₀)
          (i : S₀ ⟶ (pullback f).obj X) (q : S₀ ⟶ Y), Mono i ∧ Epi q := by
  rw [mapAutFiber_eq_piOne f h]
  refine ⟨fun hinj Y hY ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨X, hX, S₀, hS₀, i, H, hi, ⟨u⟩⟩ :=
      (PreGaloisCategory.injective_piOne_iff_forall_galois_quotient_subobject (pullback f) _).mp
        hinj Y hY
    let q : S₀ ⟶ Y :=
      colimit.ι (SingleObj.functor (Aut.toEnd.comp H.subtype)) (SingleObj.star H) ≫ u.hom
    exact ⟨X, hX, S₀, hS₀.toIsConnected, i, q, hi, epi_of_nonempty_of_isConnected (fiber x) q⟩
  · refine (PreGaloisCategory.injective_piOne_iff_forall_galois_subquotient (pullback f) _).mpr
      fun Y hY ↦ ?_
    obtain ⟨X, hX, S₀, _, i, q, hi, _⟩ := hsub Y hY
    exact ⟨X, hX, S₀, i, q, hi, GaloisCategory.strongEpi_of_epi q⟩

/-- Along `f : T ⟶ S` between connected schemes, `mapAutFiber f h` is injective iff every connected
`Y : FiniteEtaleScheme T` is a subgroup quotient of a Galois connected component
`S₀ ↪ (pullback f).obj X` for some Galois `X : FiniteEtaleScheme S`. -/
theorem injective_mapAutFiber_iff_forall_galois_quotient_subobject (f : T ⟶ S)
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Function.Injective (mapAutFiber f h) ↔
      ∀ Y : FiniteEtaleScheme T, PreGaloisCategory.IsConnected Y →
        ∃ (X : FiniteEtaleScheme S) (_ : PreGaloisCategory.IsGalois X)
          (S₀ : FiniteEtaleScheme T) (_ : PreGaloisCategory.IsGalois S₀)
          (i : S₀ ⟶ (pullback f).obj X) (H : Subgroup (Aut S₀)),
          Mono i ∧ Nonempty (colimit (SingleObj.functor (Aut.toEnd.comp H.subtype)) ≅ Y) := by
  rw [mapAutFiber_eq_piOne f h]
  exact PreGaloisCategory.injective_piOne_iff_forall_galois_quotient_subobject (pullback f) _

/-- Four-way equivalence characterizing injectivity of `mapAutFiber f h` along a morphism
`f : T ⟶ S` between connected schemes. -/
theorem tfae_injective_mapAutFiber (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    List.TFAE
      [Function.Injective (mapAutFiber f h),
        Topology.IsClosedEmbedding (mapAutFiber f h),
        ∀ Y : FiniteEtaleScheme T,
          ∃ (X : FiniteEtaleScheme S) (i : Y ⟶ (pullback f).obj X), Mono i,
        ∀ Y : FiniteEtaleScheme T, PreGaloisCategory.IsConnected Y →
          ∃ (X : FiniteEtaleScheme S) (_ : PreGaloisCategory.IsGalois X)
            (S₀ : FiniteEtaleScheme T) (_ : PreGaloisCategory.IsGalois S₀)
            (i : S₀ ⟶ (pullback f).obj X) (H : Subgroup (Aut S₀)),
            Mono i ∧ Nonempty (colimit (SingleObj.functor (Aut.toEnd.comp H.subtype)) ≅ Y)] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← injective_mapAutFiber_iff_isClosedEmbedding f h, ← injective_mapAutFiber_iff_forall_mono f h,
    ← injective_mapAutFiber_iff_forall_galois_quotient_subobject f h, iff_self, and_self]

/-- Along `f : T ⟶ S` between connected schemes, `pullback f` is an equivalence of categories iff
`mapAutFiber f h` is bijective. -/
theorem isEquivalence_pullback_iff_bijective_mapAutFiber (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    (pullback f).IsEquivalence ↔ Function.Bijective (mapAutFiber f h) := by
  rw [mapAutFiber_eq_piOne f h]; exact PreGaloisCategory.isEquivalence_iff_bijective_piOne _ _

/-- Along `f : T ⟶ S` between connected schemes, `mapAutFiber f h = 1` iff `(pullback f).obj X` is
split-trivial for every `X : FiniteEtaleScheme S`. -/
theorem mapAutFiber_eq_one_iff_forall_isSplitTrivial (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T}
    {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    mapAutFiber f h = 1 ↔
      ∀ X : FiniteEtaleScheme S, PreGaloisCategory.IsSplitTrivial ((pullback f).obj X) := by
  rw [mapAutFiber_eq_piOne f h]; exact PreGaloisCategory.piOne_eq_one_iff_forall_isSplitTrivial _ _

/-- Along `f : T ⟶ S` between connected schemes, `mapAutFiber f h = 1` iff `(pullback f).obj X` is
split-trivial for every connected `X : FiniteEtaleScheme S`. -/
theorem mapAutFiber_eq_one_iff_forall_isConnected_isSplitTrivial (f : T ⟶ S)
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    mapAutFiber f h = 1 ↔
      ∀ X : FiniteEtaleScheme S,
        PreGaloisCategory.IsConnected X →
          PreGaloisCategory.IsSplitTrivial ((pullback f).obj X) := by
  rw [mapAutFiber_eq_piOne f h]
  exact PreGaloisCategory.piOne_eq_one_iff_forall_isConnected_isSplitTrivial (pullback f) _

end PiOneConnected

section HomotopyExactness
variable {S T U : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace U]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- For composable morphisms `U ⟶ T ⟶ S` with `S` and `U` connected,
`(mapAutFiber f hx).comp (mapAutFiber g hu) = 1` iff `(pullback (g ≫ f)).obj X` is split-trivial
for every `X : FiniteEtaleScheme S`. -/
theorem comp_mapAutFiber_eq_one_iff_forall_isSplitTrivial (g : U ⟶ T) (f : T ⟶ S)
    {u : Spec (.of Ω) ⟶ U} {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S}
    (hu : u ≫ g = x) (hx : x ≫ f = y) :
    (mapAutFiber f hx).comp (mapAutFiber g hu) = 1 ↔
      ∀ X : FiniteEtaleScheme S, PreGaloisCategory.IsSplitTrivial ((pullback (g ≫ f)).obj X) := by
  have hux : u ≫ g ≫ f = y := by rw [← Category.assoc, hu, hx]
  rw [← mapAutFiber_comp g f hu hx hux, mapAutFiber_eq_one_iff_forall_isSplitTrivial]

/-- Iterated-pullback form of `comp_mapAutFiber_eq_one_iff_forall_isSplitTrivial`. -/
theorem comp_mapAutFiber_eq_one_iff_forall_isSplitTrivial_comp (g : U ⟶ T) (f : T ⟶ S)
    {u : Spec (.of Ω) ⟶ U} {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S}
    (hu : u ≫ g = x) (hx : x ≫ f = y) :
    (mapAutFiber f hx).comp (mapAutFiber g hu) = 1 ↔
      ∀ X : FiniteEtaleScheme S,
        PreGaloisCategory.IsSplitTrivial ((pullback g).obj ((pullback f).obj X)) :=
  (comp_mapAutFiber_eq_one_iff_forall_isSplitTrivial g f hu hx).trans <|
    forall_congr' fun X ↦ PreGaloisCategory.isSplitTrivial_congr ((pullbackComp g f).app X)

variable [ConnectedSpace T]

/-- Monomorphic-embedding characterization of three-term homotopy exactness
`(mapAutFiber g hu).range = (mapAutFiber f hx).ker` along `U ⟶ T ⟶ S`. -/
theorem range_mapAutFiber_eq_ker_mapAutFiber_iff_forall_mono (g : U ⟶ T) (f : T ⟶ S)
    {u : Spec (.of Ω) ⟶ U} {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S}
    (hu : u ≫ g = x) (hx : x ≫ f = y) :
    (mapAutFiber g hu).range = (mapAutFiber f hx).ker ↔
      (∀ X : FiniteEtaleScheme S, PreGaloisCategory.IsSplitTrivial ((pullback (g ≫ f)).obj X)) ∧
        ∀ Y : FiniteEtaleScheme T, PreGaloisCategory.IsConnected Y →
          Nonempty (⊤_ (FiniteEtaleScheme U) ⟶ (pullback g).obj Y) →
            ∃ (X : FiniteEtaleScheme S) (i : Y ⟶ (pullback f).obj X), Mono i := by
  let α : pullback g ⋙ fiber u ≅ fiber x :=
    pullbackCompFiberIso g u ≪≫ eqToIso (congrArg fiber hu)
  let β : pullback f ⋙ fiber x ≅ fiber y :=
    pullbackCompFiberIso f x ≪≫ eqToIso (congrArg fiber hx)
  have hcomp_iff := comp_mapAutFiber_eq_one_iff_forall_isSplitTrivial g f hu hx
  rw [mapAutFiber_eq_piOne g hu, mapAutFiber_eq_piOne f hx] at hcomp_iff ⊢
  refine ⟨fun heq ↦ ?_, fun ⟨hsplit, hmono⟩ ↦
    (PreGaloisCategory.range_piOne_eq_ker_piOne_iff (pullback f) (pullback g) α β
      (hcomp_iff.mpr hsplit)).mpr hmono⟩
  have hcomp : (PreGaloisCategory.piOne (pullback f) β).comp
      (PreGaloisCategory.piOne (pullback g) α) = 1 :=
    ContinuousMonoidHom.ext fun σ ↦ by
      have hmem : PreGaloisCategory.piOne (pullback g) α σ ∈
          (PreGaloisCategory.piOne (pullback f) β).ker := by rw [← heq]; exact ⟨σ, rfl⟩
      exact MonoidHom.mem_ker.mp hmem
  exact ⟨hcomp_iff.mp hcomp,
    (PreGaloisCategory.range_piOne_eq_ker_piOne_iff (pullback f) (pullback g) α β hcomp).mp heq⟩

omit [ConnectedSpace U] in
private theorem exists_mono_pullback_of_ker_le_stabilizer (f : T ⟶ S)
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S}
    (β : pullback f ⋙ fiber x ≅ fiber y) {Y : FiniteEtaleScheme T}
    (hY : PreGaloisCategory.IsConnected Y) (y₀ : (fiber x).obj Y)
    (hker_le : (PreGaloisCategory.piOne (pullback f) β).toMonoidHom.ker ≤
      (PreGaloisCategory.openStabilizer (fiber x) (Aut (fiber x)) Y y₀).toSubgroup) :
    ∃ (Z : FiniteEtaleScheme S) (i : Y ⟶ (pullback f).obj Z), Mono i := by
  let ψ := PreGaloisCategory.piOne (pullback f) β
  let U_stab := PreGaloisCategory.openStabilizer (fiber x) (Aut (fiber x)) Y y₀
  obtain ⟨W, hW⟩ := (ProfiniteGrp.exists_openSubgroup_comap_eq_iff_ker_le ψ U_stab).mpr hker_le
  let Φ_S := functorToContAction (fiber y)
  let Φ_T := functorToContAction (fiber x)
  let R_f := ContAction.res FintypeCat.{u} ψ
  let e_f := PreGaloisCategory.functorToContActionCompIso (pullback f) β
  let i_map : Aut (fiber x) ⧸ U_stab.toSubgroup → Aut (fiber y) ⧸ W.toSubgroup :=
    Quotient.lift (fun σ ↦ (ψ σ : Aut (fiber y) ⧸ W.toSubgroup)) fun a b hab ↦
      Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
        have hmem : a⁻¹ * b ∈ W.comap ψ.toMonoidHom ψ.continuous :=
          hW ▸ QuotientGroup.leftRel_apply.mp hab
        change (ψ a)⁻¹ * ψ b ∈ W.toSubgroup
        rwa [← _root_.map_inv, ← map_mul]
  let j_act : ContAction.quotient.{u} U_stab ⟶ R_f.obj (ContAction.quotient.{u} W) :=
    ObjectProperty.homMk
      { hom := FintypeCat.homMk fun q ↦
          (ContAction.quotientEquiv.{u} W).symm (i_map (ContAction.quotientEquiv.{u} U_stab q))
        comm := fun σ ↦ FintypeCat.hom_ext _ _ fun q ↦
          (ContAction.quotientEquiv.{u} W).injective <| by
            let w_q : (ContAction.quotient.{u} W).obj.V :=
              (ContAction.quotientEquiv.{u} W).symm (i_map (ContAction.quotientEquiv.{u} U_stab q))
            change ContAction.quotientEquiv.{u} W ((ContAction.quotientEquiv.{u} W).symm
                (i_map (ContAction.quotientEquiv.{u} U_stab (σ • q)))) =
              ContAction.quotientEquiv.{u} W (ψ σ • w_q)
            rw [Equiv.apply_symm_apply, ContAction.quotientEquiv_smul,
              ContAction.quotientEquiv_smul, Equiv.apply_symm_apply]
            obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (ContAction.quotientEquiv.{u} U_stab q)
            rw [← ha]
            change (ψ (σ * a) : Aut (fiber y) ⧸ W.toSubgroup) =
              (ψ σ * ψ a : Aut (fiber y) ⧸ W.toSubgroup)
            rw [map_mul] }
  have hj_mono : Mono j_act := by
    let F_T := forget₂ (ContAction FintypeCat.{u} (Aut (fiber x))) FintypeCat.{u}
    refine F_T.mono_of_mono_map (ConcreteCategory.mono_of_injective _ fun q₁ q₂ hq ↦ ?_)
    apply (ContAction.quotientEquiv.{u} U_stab).injective
    have hq' := (ContAction.quotientEquiv.{u} W).symm.injective hq
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (ContAction.quotientEquiv.{u} U_stab q₁)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (ContAction.quotientEquiv.{u} U_stab q₂)
    rw [← ha, ← hb] at hq' ⊢
    change (ψ a : Aut (fiber y) ⧸ W.toSubgroup) = (ψ b : Aut (fiber y) ⧸ W.toSubgroup) at hq'
    rw [QuotientGroup.eq, ← _root_.map_inv, ← map_mul] at hq'
    have hmem : a⁻¹ * b ∈ W.comap ψ.toMonoidHom ψ.continuous := hq'
    rw [hW] at hmem; exact QuotientGroup.eq.mpr hmem
  have : PreGaloisCategory.IsConnected (Φ_T.obj Y) := (Φ_T.isConnected_obj_iff Y).mpr hY
  let Z := Φ_S.objPreimage (ContAction.quotient.{u} W)
  let uZ := Φ_S.objObjPreimageIso (ContAction.quotient.{u} W)
  let m₁ := (ContAction.isoQuotientStabilizer (Φ_T.obj Y) y₀).hom
  let m₂ := R_f.map uZ.inv
  let m₃ := (e_f.app Z).inv
  have hm : Mono (m₁ ≫ j_act ≫ m₂ ≫ m₃) := ⟨fun a b hab ↦ by
    simp only [← Category.assoc] at hab
    exact (cancel_mono m₁).mp (hj_mono.right_cancellation _ _
      ((cancel_mono m₂).mp ((cancel_mono m₃).mp hab)))⟩
  obtain ⟨i, hi⟩ := Φ_T.map_surjective (m₁ ≫ j_act ≫ m₂ ≫ m₃)
  exact ⟨Z, i, Φ_T.mono_of_mono_map (hi ▸ hm)⟩

/-- Three-term homotopy exactness along `g : U ⟶ T` and `f : T ⟶ S` between connected schemes:
`(mapAutFiber g hu).range = (mapAutFiber f hx).ker` iff `(pullback (g ≫ f)).obj X` is split-trivial
for all `X` and every connected `Y : FiniteEtaleScheme T` whose pullback to `U` admits a global
section receives a morphism `(pullback f).obj X ⟶ Y` from a connected `X : FiniteEtaleScheme S`. -/
theorem range_mapAutFiber_eq_ker_mapAutFiber_iff (g : U ⟶ T) (f : T ⟶ S)
    {u : Spec (.of Ω) ⟶ U} {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S}
    (hu : u ≫ g = x) (hx : x ≫ f = y) :
    (mapAutFiber g hu).range = (mapAutFiber f hx).ker ↔
      (∀ X : FiniteEtaleScheme S, PreGaloisCategory.IsSplitTrivial ((pullback (g ≫ f)).obj X)) ∧
        ∀ Y : FiniteEtaleScheme T, PreGaloisCategory.IsConnected Y →
          Nonempty (⊤_ (FiniteEtaleScheme U) ⟶ (pullback g).obj Y) →
            ∃ X : FiniteEtaleScheme S,
              PreGaloisCategory.IsConnected X ∧ Nonempty ((pullback f).obj X ⟶ Y) := by
  rw [range_mapAutFiber_eq_ker_mapAutFiber_iff_forall_mono g f hu hx]
  refine and_congr_right fun _ ↦ ?_
  let β : pullback f ⋙ fiber x ≅ fiber y :=
    pullbackCompFiberIso f x ≪≫ eqToIso (congrArg fiber hx)
  let ψ := PreGaloisCategory.piOne (pullback f) β
  constructor
  · intro hmono Y hY hsec
    obtain ⟨Z, i, _⟩ := hmono Y hY hsec
    obtain ⟨y₀⟩ := nonempty_fiber_of_isConnected (fiber x) Y
    let U_stab := PreGaloisCategory.openStabilizer (fiber x) (Aut (fiber x)) Y y₀
    have hker_le : ψ.toMonoidHom.ker ≤ U_stab.toSubgroup := fun σ hσ ↦ by
      have hψσ : ψ σ = 1 := MonoidHom.mem_ker.mp hσ
      apply (PreGaloisCategory.FiberFunctor.mono_iff_injective (fiber x) i).mp inferInstance
      rw [← mulAction_naturality]
      apply (FintypeCat.equivEquivIso.symm (β.app Z)).injective
      change β.hom.app Z (σ • (fiber x).map i y₀) = β.hom.app Z ((fiber x).map i y₀)
      rw [← PreGaloisCategory.piOne_smul_hom_app (pullback f) β σ,
        show piOne (pullback f) β = ψ from rfl, hψσ, one_smul]
    obtain ⟨W, hW⟩ := (ProfiniteGrp.exists_openSubgroup_comap_eq_iff_ker_le ψ U_stab).mpr hker_le
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one W.isOpen W.one_mem
    have hN_le (σ : Aut (fiber x)) (hσN : ψ σ ∈ N.toSubgroup) : σ • y₀ = y₀ := by
      have hσW : σ ∈ W.comap ψ.toMonoidHom ψ.continuous := hN hσN
      rwa [hW] at hσW
    let Φ_S := functorToContAction (fiber y)
    let Φ_T := functorToContAction (fiber x)
    let R_f := ContAction.res FintypeCat.{u} ψ
    let e_f := PreGaloisCategory.functorToContActionCompIso (pullback f) β
    let X_act := ContAction.quotient.{u} N.toOpenSubgroup
    have : N.toSubgroup.Normal := N.isNormal'
    let Q := Aut (fiber y) ⧸ N.toSubgroup
    let ψbar : Aut (fiber x) →* Q := (QuotientGroup.mk' N.toSubgroup).comp ψ.toMonoidHom
    let sQ : Setoid Q :=
      ⟨fun q₁ q₂ ↦ ∃ σ : Aut (fiber x), ψbar σ * q₁ = q₂,
        ⟨fun q ↦ ⟨1, by simp⟩,
          fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, by rw [← hσ, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
            one_mul]⟩,
          fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₂ * σ₁, by rw [map_mul, mul_assoc, h₁, h₂]⟩⟩⟩
    have horb_mem (q : Q) :
        ∃ σ : Aut (fiber x), ψbar σ * @Quotient.out Q sQ (@Quotient.mk' Q sQ q) = q :=
      @Quotient.exact' Q sQ _ _ (@Quotient.out_eq' Q sQ (@Quotient.mk' Q sQ q))
    let chooseH (q : Q) : Aut (fiber x) := Classical.choose (horb_mem q)
    have hchooseH (q : Q) : ψbar (chooseH q) * @Quotient.out Q sQ (@Quotient.mk' Q sQ q) = q :=
      Classical.choose_spec (horb_mem q)
    let μ : Q → (fiber x).obj Y := fun q ↦ chooseH q • y₀
    have hμ (σ : Aut (fiber x)) (q : Q) : μ (ψbar σ * q) = σ • μ q := by
      have horb_eq : @Quotient.mk' Q sQ (ψbar σ * q) = @Quotient.mk' Q sQ q :=
        @Quotient.sound' Q sQ _ _
          ⟨σ⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
      have heq_mul : ψbar (chooseH (ψbar σ * q)) * @Quotient.out Q sQ (@Quotient.mk' Q sQ q) =
          ψbar (σ * chooseH q) * @Quotient.out Q sQ (@Quotient.mk' Q sQ q) := by
        have h1 := hchooseH (ψbar σ * q); rw [horb_eq] at h1
        rw [h1, map_mul, mul_assoc, hchooseH q]
      have hq_eq : ((ψ (σ * chooseH q) : Aut (fiber y)) : Q) =
          (ψ (chooseH (ψbar σ * q)) : Aut (fiber y)) := (mul_right_cancel heq_mul).symm
      have hmemN : ψ ((σ * chooseH q)⁻¹ * chooseH (ψbar σ * q)) ∈ N.toSubgroup := by
        have hsub := QuotientGroup.eq.mp hq_eq; rwa [← _root_.map_inv, ← map_mul] at hsub
      calc chooseH (ψbar σ * q) • y₀
        _ = ((σ * chooseH q) * ((σ * chooseH q)⁻¹ * chooseH (ψbar σ * q))) • y₀ := by group
        _ = (σ * chooseH q) • (((σ * chooseH q)⁻¹ * chooseH (ψbar σ * q)) • y₀) := mul_smul _ _ _
        _ = σ • (chooseH q • y₀) := by rw [hN_le _ hmemN, mul_smul]
    let p_act : R_f.obj X_act ⟶ Φ_T.obj Y := ObjectProperty.homMk
      { hom := FintypeCat.homMk fun z ↦ μ (ContAction.quotientEquiv.{u} N.toOpenSubgroup z)
        comm := fun σ ↦ FintypeCat.hom_ext _ _ fun z ↦ by
          let z' : X_act.obj.V := z
          change μ (ContAction.quotientEquiv.{u} N.toOpenSubgroup (ψ σ • z')) =
            σ • μ (ContAction.quotientEquiv.{u} N.toOpenSubgroup z')
          rw [ContAction.quotientEquiv_smul]
          obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
            (ContAction.quotientEquiv.{u} N.toOpenSubgroup z')
          rw [← ha]; exact hμ σ (a : Q) }
    let X := Φ_S.objPreimage X_act
    let uX := Φ_S.objObjPreimageIso X_act
    obtain ⟨p, _⟩ := Φ_T.map_surjective ((e_f.app X).hom ≫ R_f.map uX.hom ≫ p_act)
    exact ⟨X, (Φ_S.isConnected_obj_iff X).mp (PreGaloisCategory.IsConnected.of_iso uX.symm), ⟨p⟩⟩
  · intro hdom Y hY hsec
    obtain ⟨X, hX, ⟨p⟩⟩ := hdom Y hY hsec
    obtain ⟨w₀⟩ := nonempty_fiber_of_isConnected (fiber y) X
    let z₀ : (fiber x).obj ((pullback f).obj X) := β.inv.app X w₀
    refine exists_mono_pullback_of_ker_le_stabilizer f β hY ((fiber x).map p z₀) fun σ hσ ↦ ?_
    have hψσ : ψ σ = 1 := MonoidHom.mem_ker.mp hσ
    have hz₀ : σ • z₀ = z₀ := (FintypeCat.equivEquivIso.symm (β.app X)).injective <| by
      change β.hom.app X (σ • z₀) = β.hom.app X z₀
      rw [← PreGaloisCategory.piOne_smul_hom_app (pullback f) β σ,
        show piOne (pullback f) β = ψ from rfl, hψσ, one_smul]
    have hnat := mulAction_naturality (fiber x) σ p z₀
    rwa [hz₀] at hnat

end HomotopyExactness

/-! ### 4. Non-Surjective Versus Equivalence Base-Change Witnesses -/

section BaseChangeWitnesses

/-- The quadratic field extension `ℝ → ℂ` is finite étale. -/
scoped instance instAlgebraEtaleRealComplex : Algebra.Etale ℝ ℂ :=
  Algebra.Etale.of_isSeparable ℝ ℂ

private noncomputable def specRealComplexOverIso :
    ((spec (.of ℝ)).obj (op (.of ℝ ℂ))).obj ≅ Over.mk (Spec.algebraMap ℝ ℂ) :=
  eqToIso (spec_obj_obj (.of ℝ) (op (.of ℝ ℂ))) ≪≫
    TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk (R := .of ℝ) (.of ℝ ℂ)

/-- The finite étale `Spec ℝ`-scheme `Spec ℂ` has connected underlying topological space. -/
theorem connectedSpace_specRealComplex :
    ConnectedSpace (((spec (.of ℝ)).obj (op (.of ℝ ℂ))).obj.left) :=
  let eScheme : ((spec (.of ℝ)).obj (op (.of ℝ ℂ))).obj.left ≅ Spec (.of ℂ) :=
    (Over.forget _).mapIso specRealComplexOverIso
  eScheme.inv.surjective.connectedSpace eScheme.inv.continuous

/-- The finite étale `Spec ℝ`-scheme `Spec ℂ` is connected in `FiniteEtaleScheme (Spec (.of ℝ))`. -/
theorem isConnected_specRealComplex :
    PreGaloisCategory.IsConnected ((spec (.of ℝ)).obj (op (.of ℝ ℂ))) :=
  (isConnected_iff_connectedSpace _).mpr connectedSpace_specRealComplex

/-- The finite étale `Spec ℝ`-scheme `Spec ℂ` has intrinsic Galois degree `2`. -/
theorem degree_specRealComplex :
    GaloisCategory.degree ((spec (.of ℝ)).obj (op (.of ℝ ℂ))) = 2 := by
  let p : Spec (.of ℝ) := default
  rw [← finrank_eq_degree _ p]
  have hfin :=
    (congrFun (TauCeti.finrank_eq_of_nonempty_iso_over ⟨specRealComplexOverIso.symm⟩) p).symm
  have hspec : (Over.mk (Spec.algebraMap ℝ ℂ)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) := rfl
  rw [hfin, hspec]
  exact (Scheme.Hom.finrank_SpecMap_algebraMap ℝ ℂ p).trans
    ((congrFun Module.rankAtStalk_eq_finrank_of_free p).trans Complex.finrank_real_complex)

/-- Pulling back the connected degree-`2` cover `Spec ℂ` over `Spec ℝ` along `Spec ℂ ⟶ Spec ℝ`
yields a finite étale `Spec ℂ`-scheme with disconnected underlying space. -/
theorem not_connectedSpace_pullback_specRealComplex :
    ¬ ConnectedSpace
      (((pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).obj
        ((spec (.of ℝ)).obj (op (.of ℝ ℂ)))).obj.left) := by
  intro hc
  let f : Spec (.of ℂ) ⟶ Spec (.of ℝ) := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  let X : FiniteEtaleScheme (Spec (.of ℝ)) := (spec (.of ℝ)).obj (op (.of ℝ ℂ))
  have : PreGaloisCategory.IsConnected ((pullback f).obj X) :=
    (isConnected_iff_connectedSpace _).mpr hc
  let x₀ : Spec (.of ℂ) ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
  have hsplit : PreGaloisCategory.IsSplitTrivial ((pullback f).obj X) :=
    (PreGaloisCategory.isSplitTrivial_iff_forall_aut_smul_eq (fiber x₀) _).mpr fun σ z ↦ by
      rw [Subsingleton.elim σ 1, one_smul]
  have hdeg1 : GaloisCategory.degree ((pullback f).obj X) = 1 :=
    (GaloisCategory.degree_eq_one_iff_isTerminal _).mpr
      ((PreGaloisCategory.isSplitTrivial_iff_isTerminal _).mp hsplit)
  rw [GaloisCategory.degree_obj (pullback f) X, degree_specRealComplex] at hdeg1
  omega

/-- Base change along `Spec ℂ ⟶ Spec ℝ` does not preserve connected finite étale covers. -/
theorem not_preservesIsConnected_pullback_realToComplex :
    ¬ PreGaloisCategory.PreservesIsConnected
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))) := by
  rw [preservesIsConnected_pullback_iff_preservesConnectedSpace]
  exact fun h ↦ not_connectedSpace_pullback_specRealComplex
    (h ((spec (.of ℝ)).obj (op (.of ℝ ℂ))) connectedSpace_specRealComplex)

/-- Base change along `Spec ℂ ⟶ Spec ℝ` is not a full functor on finite étale schemes. -/
theorem not_full_pullback_realToComplex :
    ¬ (pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).Full :=
  mt (PreGaloisCategory.full_iff_preservesIsConnected _).mp
    not_preservesIsConnected_pullback_realToComplex

/-- Along `f = Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) : Spec ℂ ⟶ Spec ℝ`, `mapAutFiber f h`
is not surjective for any compatible geometric points `h : x ≫ f = y` (including `rfl`). -/
theorem not_surjective_mapAutFiber_realToComplex {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {x : Spec (.of Ω) ⟶ Spec (.of ℂ)} {y : Spec (.of Ω) ⟶ Spec (.of ℝ)}
    (h : x ≫ Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) = y) :
    ¬ Function.Surjective (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) h) :=
  mt (surjective_mapAutFiber_iff_preservesIsConnected _ h).mp
    not_preservesIsConnected_pullback_realToComplex

/-- Pullback along `𝟙 S` on any scheme `S` is an equivalence of categories on
`FiniteEtaleScheme S`. -/
instance instIsEquivalencePullbackId (S : Scheme.{u}) : (pullback (𝟙 S)).IsEquivalence :=
  Functor.isEquivalence_of_iso pullbackId.symm

/-- Pullback along `𝟙 S` preserves Zariski connectedness of finite étale covers over `S`. -/
theorem preservesConnectedSpace_pullback_id (S : Scheme.{u}) (X : FiniteEtaleScheme S)
    (hX : ConnectedSpace X.obj.left) :
    ConnectedSpace (((pullback (𝟙 S)).obj X).obj.left) :=
  have h1 : PreGaloisCategory.IsConnected ((𝟭 (FiniteEtaleScheme S)).obj X) :=
    (isConnected_iff_connectedSpace X).mpr hX
  (isConnected_iff_connectedSpace _).mp
    (@PreGaloisCategory.IsConnected.of_iso _ _ _ _ (pullbackId.app X).symm h1)

/-- Over any scheme `S`, pullback along `𝟙 S` preserves connected covers. -/
instance instPreservesIsConnectedPullbackId (S : Scheme.{u}) :
    PreGaloisCategory.PreservesIsConnected (pullback (𝟙 S)) :=
  (preservesIsConnected_pullback_iff_preservesConnectedSpace (𝟙 S)).mpr
    (preservesConnectedSpace_pullback_id S)

end BaseChangeWitnesses

end TauCeti.FiniteEtaleScheme

end
