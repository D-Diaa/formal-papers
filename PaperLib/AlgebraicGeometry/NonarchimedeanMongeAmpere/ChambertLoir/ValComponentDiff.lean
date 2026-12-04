module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValComponentLift

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.AmplePositivity
import PaperLib.AlgebraicGeometry.Picard.Ample
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Exact Component Evaluation of `valSnapperSheaf` on Top Special-Fiber Points

Proves:
1. `exists_linearIndependent_sections_specialFiber`: lifting a `κ`-basis of `Γ(V, ℋ_V^n)` on
   a top special-fiber component `V` to global sections of `ℋ^n` on `𝒳` with `κ`-linearly
   independent residue-field coordinates at the generic point `z` of `V` in `𝒳_s`.
2. `fwdDiff_valChi_eq_valSnapperSheaf`: `d`-th forward difference of `m ↦ valChi(ℋ^m ⊗ 𝒬)`
   equals `valSnapperSheaf K 𝒳 d 𝒢 ht (fun _ ↦ ℋ)`.
3. `valSnapperSheaf_component_lower_bound` and `valSnapperSheaf_component_eval`: exact formula
   `valSnapperSheaf K 𝒳 d 𝒬_ξ ht_ξ ℒs =`
   `(-Real.log ‖π‖) * mult(ξ) * specialFiberPtSnapper(...)`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentBound
open AlgebraicGeometry.ValComponentLift
open scoped BigOperators TensorProduct ZeroObject

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

namespace AlgebraicGeometry.ValComponentDiff

section StalkAndSpecialFiberHelpers

private lemma germ_top_genericPoint_injective_of_invertible {V : Scheme.{u}} [IsIntegral V]
    (M : InvertibleSheaf V) :
    Function.Injective (M.obj.presheaf.germ ⊤ (genericPoint V) trivial) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine TopCat.Presheaf.section_ext (⟨M.obj.presheaf, M.obj.isSheaf⟩ : TopCat.Sheaf
    AddCommGrpCat V) ⊤ s 0 fun x hx ↦ ?_
  obtain ⟨U, tr, hxU⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
  have hgenU : genericPoint V ∈ U :=
    ((genericPoint_spec V).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hxU⟩
  let sU : Γ(M.obj, U) := M.obj.presheaf.map U.leTop.op s
  let c : Γ(V, U) := Scheme.Modules.trivializationCoordinate M.obj tr (𝟙 U) sU
  let tr_gen : Γ(M.obj, U) := Scheme.Modules.trivializationGenerator M.obj tr
  have hsU : sU = c • tr_gen := by
    simpa using
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        M.obj tr (𝟙 U) sU
  have hnv_gen : genericPoint V ∈ M.obj.nonvanishingLocus tr_gen := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact hgenU
  obtain ⟨eM⟩ := stalk_invertible_coord_equiv M (genericPoint V)
  have hu_gen : IsUnit (eM (M.obj.presheaf.germ U (genericPoint V) hgenU tr_gen)) :=
    isUnit_stalk_coord_of_mem_nonvanishingLocus M (genericPoint V) eM hgenU tr_gen hnv_gen
  have hsU_germ : M.obj.presheaf.germ U (genericPoint V) hgenU sU = 0 := by
    rw [← hs]
    exact ConcreteCategory.congr_hom (M.obj.presheaf.germ_res U.leTop (genericPoint V) hgenU) s
  have hc_mul : V.presheaf.germ U (genericPoint V) hgenU c *
      eM (M.obj.presheaf.germ U (genericPoint V) hgenU tr_gen) = 0 := by
    rw [hsU, M.obj.germ_smul] at hsU_germ
    have h1 := congrArg eM hsU_germ
    rw [eM.map_smul, smul_eq_mul, map_zero] at h1
    exact h1
  have hc_germ : V.presheaf.germ U (genericPoint V) hgenU c = 0 :=
    hu_gen.mul_left_eq_zero.mp hc_mul
  have hc0 : c = 0 :=
    germ_injective_of_isIntegral (X := V) (genericPoint V) hgenU (hc_germ.trans (map_zero _).symm)
  have hsU0 : sU = 0 := by rw [hsU, hc0, zero_smul]
  have hres_x : M.obj.presheaf.germ ⊤ x hx s = M.obj.presheaf.germ U x hxU sU :=
    (ConcreteCategory.congr_hom (M.obj.presheaf.germ_res U.leTop x hxU) s).symm
  rw [hres_x, hsU0, map_zero, map_zero]

private lemma maximalIdeal_le_nilradical_of_isMax {Y : Scheme.{u}} (z : Y) (hz : IsMax z) :
    IsLocalRing.maximalIdeal (Y.presheaf.stalk z) ≤ Ideal.radical ⊥ := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨_, hp_prime⟩ ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let η : U := ⟨z, hzU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  have hloc := hU.isLocalization_stalk η
  let p_η := (hU.primeIdealOf η).asIdeal
  let q_id : Ideal Γ(Y, U) := p.comap (algebraMap Γ(Y, U) (Y.presheaf.stalk z))
  have _ : q_id.IsPrime := hp_prime.comap _
  let q : PrimeSpectrum Γ(Y, U) := ⟨q_id, inferInstance⟩
  have hq_le : q_id ≤ p_η := fun r hr ↦ by
    by_contra hnot
    have hu : IsUnit (algebraMap Γ(Y, U) (Y.presheaf.stalk z) r) :=
      IsLocalization.map_units (Y.presheaf.stalk z) (⟨r, hnot⟩ : p_η.primeCompl)
    exact hp_prime.ne_top (Ideal.eq_top_of_isUnit_mem p hr hu)
  let w : U := hU.isoSpec.inv q
  have hqw : hU.primeIdealOf w = q := by
    change (hU.isoSpec.inv ≫ hU.isoSpec.hom) q = q
    rw [Iso.inv_hom_id]
    rfl
  have hsp_pt : q ⤳ hU.primeIdealOf η := (PrimeSpectrum.le_iff_specializes _ _).mp hq_le
  have hsp_U : w ⤳ η := by
    have h1 : hU.isoSpec.inv q ⤳ hU.isoSpec.inv (hU.primeIdealOf η) :=
      hsp_pt.map hU.isoSpec.inv.continuous
    have h2 : hU.isoSpec.inv (hU.primeIdealOf η) = η := by
      change (hU.isoSpec.hom ≫ hU.isoSpec.inv) η = η
      rw [Iso.hom_inv_id]
      rfl
    rwa [h2] at h1
  have hsp_Y : w.1 ⤳ z := hsp_U.map continuous_subtype_val
  have hle_zw : z ≤ w.1 := Scheme.le_iff_specializes.mpr hsp_Y
  have hle_wz : w.1 ≤ z := hz hle_zw
  have hsp_back : z ⤳ w.1 := Scheme.le_iff_specializes.mp hle_wz
  have hwz : w = η := Subtype.ext (hsp_Y.antisymm hsp_back).eq
  have hq_eq : q_id = p_η := by
    have := congrArg (fun x ↦ (hU.primeIdealOf x).asIdeal) hwz
    simpa [hqw] using this
  intro b hb
  obtain ⟨⟨r, s⟩, hrs⟩ := @IsLocalization.surj _ _ p_η.primeCompl _ _ _ hloc b
  have hs_u : IsUnit (algebraMap Γ(Y, U) (Y.presheaf.stalk z) s.1) :=
    IsLocalization.map_units (Y.presheaf.stalk z) s
  have hbr : algebraMap Γ(Y, U) (Y.presheaf.stalk z) r ∈
      IsLocalRing.maximalIdeal (Y.presheaf.stalk z) := by
    rw [← hrs]
    exact Ideal.mul_mem_right _ _ hb
  have hr_pη : r ∈ p_η := by
    by_contra hnot
    exact (IsLocalRing.mem_maximalIdeal _).mp hbr
      (@IsLocalization.map_units _ _ p_η.primeCompl _ _ _ hloc ⟨r, hnot⟩)
  have hr_q : r ∈ q_id := hq_eq.symm ▸ hr_pη
  have halg_mem : algebraMap Γ(Y, U) (Y.presheaf.stalk z) r ∈ p := hr_q
  rw [← hrs] at halg_mem
  have hmul := Ideal.mul_mem_right ((hs_u.unit⁻¹ : (Y.presheaf.stalk z)ˣ) : Y.presheaf.stalk z)
    p halg_mem
  simpa [mul_assoc] using hmul

private lemma isCoherent_vanishingIdeal {S : Scheme.{u}} [IsNoetherian S]
    (Z : TopologicalSpace.Closeds S) :
    (Scheme.IdealSheafData.vanishingIdeal Z).sheaf.IsCoherent := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  refine Scheme.Modules.isCoherent_of_isCoherent_sections I.sheaf fun U hU ↦ ?_
  have _ : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have _ : PreservesFiniteLimits (Scheme.Modules.sectionsFunctor U) :=
    inferInstanceAs (PreservesFiniteLimits
      (SheafOfModules.forget S.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  have _ : Mono ((Scheme.Modules.sectionsFunctor U).map I.sheafι) :=
    (Scheme.Modules.sectionsFunctor U).map_mono I.sheafι
  have hinj : Function.Injective ((Scheme.Modules.sectionsFunctor U).map I.sheafι).hom :=
    (ModuleCat.mono_iff_injective ((Scheme.Modules.sectionsFunctor U).map I.sheafι)).mp
      inferInstance
  let eU : ((Scheme.Modules.sectionsFunctor U).obj (𝟙_ S.Modules)) ≃ₗ[Γ(S, U)] Γ(S, U) :=
    LinearEquiv.refl Γ(S, U) Γ(S, U)
  let fU : ((Scheme.Modules.sectionsFunctor U).obj I.sheaf) →ₗ[Γ(S, U)] Γ(S, U) :=
    eU.toLinearMap.comp ((Scheme.Modules.sectionsFunctor U).map I.sheafι).hom
  let fU' : Γ(I.sheaf, U) →ₗ[Γ(S, U)] Γ(S, U) :=
    { toFun := fU
      map_add' := fU.map_add
      map_smul' := fun r x ↦ by
        change fU (r • x) = r • fU x
        exact fU.map_smul r x }
  have _ : Module.Finite Γ(S, U) Γ(I.sheaf, U) :=
    Module.Finite.of_injective fU' (eU.injective.comp hinj)
  exact Module.isCoherent_of_finite

private lemma baseRingToStructurePresheaf_app_top {R : Type u} [CommRing R]
    (V : Scheme.{u}) [V.Over (Spec (.of R))] (c : R) :
    (V.baseRingToStructurePresheaf R).app (op ⊤) c =
      (V ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c) := by
  rw [Scheme.baseRingToStructurePresheaf_app]
  have hid : (Opens.leTop (⊤ : V.Opens)).op = 𝟙 (Opposite.op (⊤ : V.Opens)) := rfl
  rw [ConcreteCategory.comp_apply, hid, V.presheaf.map_id]
  change (ConcreteCategory.hom (𝟙 Γ(V, ⊤)))
    (Scheme.Modules.baseRingToGlobalSections R V c) = _
  rw [Scheme.Modules.baseRingToGlobalSections_apply]
  rfl

private lemma germ_top_baseRingToStructurePresheaf {R : Type u} [CommRing R]
    (V : Scheme.{u}) [V.Over (Spec (.of R))] (x : V) (c : R) :
    V.presheaf.germ ⊤ x trivial ((V.baseRingToStructurePresheaf R).app (op ⊤) c) =
      algebraMap R (V.presheaf.stalk x) c := by
  rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
    Scheme.Modules.baseRingToGlobalSections_apply, baseRingToStructurePresheaf_app_top]

private lemma germ_top_smul_baseRing {R : Type u} [CommRing R]
    (V : Scheme.{u}) [V.Over (Spec (.of R))] (M : V.Modules) (x : V) (c : R) (s : Γ(M, ⊤)) :
    M.presheaf.germ ⊤ x trivial (c • s) =
      algebraMap R (V.presheaf.stalk x) c • M.presheaf.germ ⊤ x trivial s := by
  have hsm : (c • s : Γ(M, ⊤)) =
      ((V.baseRingToStructurePresheaf R).app (op ⊤) c) • s := rfl
  rw [hsm, M.germ_smul x ⊤ trivial ((V.baseRingToStructurePresheaf R).app (op ⊤) c) s,
    germ_top_baseRingToStructurePresheaf]

private lemma germ_ι_pushforward_smul {S V : Scheme.{u}} [IrreducibleSpace V]
    (ι : V ⟶ S) (E_V : V.Modules)
    (z : S) (hz : ι (genericPoint V) = z) :
    let N_V : S.Modules := (Scheme.Modules.pushforward ι).obj E_V
    let germ_ι_hom : N_V.presheaf.stalk z ⟶ E_V.presheaf.stalk (genericPoint V) :=
      (N_V.presheaf.stalkCongr (.of_eq hz.symm)).hom ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} ι.base E_V.presheaf (genericPoint V)
    let φ : S.presheaf.stalk z →+* V.presheaf.stalk (genericPoint V) :=
      ((S.presheaf.stalkCongr (.of_eq hz.symm)).hom ≫ ι.stalkMap (genericPoint V)).hom
    ∀ (a : S.presheaf.stalk z) (m : N_V.presheaf.stalk z),
      germ_ι_hom (a • m) = φ a • germ_ι_hom m := by
  subst hz
  intro N_V germ_ι_hom φ a m
  dsimp only [germ_ι_hom, φ]
  change (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} ι.base E_V.presheaf (genericPoint V))
      ((N_V.presheaf.stalkCongr (.of_eq rfl)).hom (a • m)) =
    ι.stalkMap (genericPoint V) ((S.presheaf.stalkCongr (.of_eq rfl)).hom a) •
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} ι.base E_V.presheaf (genericPoint V))
        ((N_V.presheaf.stalkCongr (.of_eq rfl)).hom m)
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    ConcreteCategory.id_apply]
  obtain ⟨U, hU, a₀, rfl⟩ := S.presheaf.exists_germ_eq a
  obtain ⟨W, hW, m₀, rfl⟩ := N_V.presheaf.exists_germ_eq m
  let UW : S.Opens := U ⊓ W
  have hzUW : ι (genericPoint V) ∈ UW := ⟨hU, hW⟩
  have hgenUW : genericPoint V ∈ ι ⁻¹ᵁ UW := hzUW
  let iU : UW ⟶ U := homOfLE inf_le_left
  let iW : UW ⟶ W := homOfLE inf_le_right
  rw [← S.presheaf.germ_res_apply iU (ι (genericPoint V)) hzUW a₀,
    ← N_V.presheaf.germ_res_apply iW (ι (genericPoint V)) hzUW m₀,
    ← N_V.germ_smul (ι (genericPoint V)) UW hzUW]
  have hpush : ∀ s : Γ(N_V, UW),
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} ι.base E_V.presheaf
        (genericPoint V)) (N_V.presheaf.germ UW (ι (genericPoint V)) hzUW s) =
        E_V.presheaf.germ (ι ⁻¹ᵁ UW) (genericPoint V) hgenUW s := fun s ↦
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} ι.base E_V.presheaf UW
        (genericPoint V) hzUW) s
  have hact : (S.presheaf.map iU.op a₀ • N_V.presheaf.map iW.op m₀ : Γ(N_V, UW)) =
      ι.app UW (S.presheaf.map iU.op a₀) •
        show Γ(E_V, ι ⁻¹ᵁ UW) from N_V.presheaf.map iW.op m₀ := rfl
  rw [hpush, hact, E_V.germ_smul (genericPoint V) (ι ⁻¹ᵁ UW) hgenUW, hpush]
  congr 1
  exact (Scheme.Hom.germ_stalkMap_apply ι UW (genericPoint V) hzUW
    (S.presheaf.map iU.op a₀)).symm

private lemma germ_ι_pushforward_top {S V : Scheme.{u}} [IrreducibleSpace V]
    (ι : V ⟶ S) (E_V : V.Modules)
    (z : S) (hz : ι (genericPoint V) = z) (s : Γ((Scheme.Modules.pushforward ι).obj E_V, ⊤)) :
    (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} ι.base E_V.presheaf (genericPoint V))
      (((Scheme.Modules.pushforward ι).obj E_V).presheaf.stalkCongr (.of_eq hz.symm) |>.hom
        (((Scheme.Modules.pushforward ι).obj E_V).presheaf.germ ⊤ z trivial s)) =
      E_V.presheaf.germ ⊤ (genericPoint V) trivial s := by
  subst hz
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    ConcreteCategory.id_apply]
  have hg := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} ι.base E_V.presheaf ⊤
      (genericPoint V) trivial) s
  exact hg

theorem exists_linearIndependent_sections_specialFiber (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℋ : InvertibleSheaf 𝒳) (hℋ : ℋ.IsVeryAmple (NormedField.valuationSubring K))
    (z : specialFiber (NormedField.valuationSubring K) 𝒳) (hz_max : IsMax z) :
    let R := NormedField.valuationSubring K
    let κ := IsLocalRing.ResidueField R
    let 𝒳s := specialFiber R 𝒳
    let fst : 𝒳s ⟶ 𝒳 := specialFiberFst R 𝒳
    let V := closedSubschemePt 𝒳s z
    let ι : V ⟶ 𝒳s := closedSubschemePtι 𝒳s z
    let _ : V.Over (Spec (.of κ)) := ⟨ι ≫ specialFiberSnd R 𝒳⟩
    let ℋ_s : InvertibleSheaf 𝒳s := (InvertibleSheaf.pullback fst).obj ℋ
    let ℋ_V : InvertibleSheaf V := (InvertibleSheaf.pullback ι).obj ℋ_s
    let _ : 𝒳s.Over (Spec (.of κ)) := ⟨specialFiberSnd R 𝒳⟩
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ σ : Fin (Module.finrank κ Γ((ℋ_V.npow n).obj, ⊤)) → Γ((ℋ.npow n).obj, ⊤),
        ∀ (e_n : ((InvertibleSheaf.pullback fst).obj (ℋ.npow n)).obj.presheaf.stalk z ≃ₗ[
            𝒳s.presheaf.stalk z] 𝒳s.presheaf.stalk z),
          LinearIndependent κ (fun idx ↦
            IsLocalRing.residue (𝒳s.presheaf.stalk z)
              (e_n (((InvertibleSheaf.pullback fst).obj
                (ℋ.npow n)).obj.presheaf.germ ⊤ z trivial
                (fst.pullbackSections (ℋ.npow n).obj ⊤ (σ idx))))) := by
  intro R κ 𝒳s fst V ι _ ℋ_s ℋ_V _
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let snd : 𝒳s ⟶ Spec (.of κ) := specialFiberSnd R 𝒳
  have hpb_s : IsPullback fst snd p𝒳 iκ := IsPullback.of_hasPullback p𝒳 iκ
  have _ : Flat p𝒳 := h𝒳.flat_model
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace p𝒳
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst :=
    MorphismProperty.of_isPullback hpb_s.flip ‹IsClosedImmersion iκ›
  have _ : IsProper (𝒳s ↘ Spec (.of κ)) :=
    MorphismProperty.of_isPullback hpb_s ‹IsProper p𝒳›
  have _ : CompactSpace 𝒳s := QuasiCompact.compactSpace_of_compactSpace (𝒳s ↘ Spec (.of κ))
  have _ : IsNoetherian 𝒳s :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (𝒳s ↘ Spec (.of κ))
  have _ : NoetherianSpace 𝒳s := inferInstance
  have _ : IsIntegral V := isIntegral_closedSubschemePt 𝒳s z
  have _ : IsClosedImmersion ι := isClosedImmersion_closedSubschemePtι 𝒳s z
  have _ : IsProper (V ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ ι (𝒳s ↘ Spec (.of κ)) inferInstance inferInstance
  let I : 𝒳s.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨closure ({z} : Set 𝒳s), isClosed_closure⟩
  have hℋ_s_ample : ℋ_s.IsAmple := InvertibleSheaf.isAmple_iff.mpr (by
    dsimp only [ℋ_s]
    rw [← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hℋ.isAmple).pullback_of_isClosedImmersion fst)
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : (𝟙_ 𝒳.Modules).IsCoherent := inferInstance
  have _ : 𝒳s.IsOkaCoherent := inferInstance
  have _ : I.sheaf.IsCoherent :=
    isCoherent_vanishingIdeal ⟨closure ({z} : Set 𝒳s), isClosed_closure⟩
  obtain ⟨m₀, hm₀⟩ :=
    ValSerre.serre_vanishing_of_isVeryAmple_valuation R (𝟙_ 𝒳.Modules) ℋ hℋ
  obtain ⟨m₁, hm₁⟩ := serre_vanishing_projective κ hℋ_s_ample I.sheaf
  refine ⟨max m₀ m₁, fun n hn ↦ ?_⟩
  have hn0 : m₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : m₁ ≤ n := le_trans (le_max_right _ _) hn
  let E_n : InvertibleSheaf 𝒳s := (InvertibleSheaf.pullback fst).obj (ℋ.npow n)
  let E_n_flf : FiniteLocallyFreeSheaf 𝒳s := (InvertibleSheaf.toFiniteLocallyFree 𝒳s).obj E_n
  have hH1_𝒳 : Subsingleton (Scheme.Modules.Cohomology (ℋ.npow n).obj 1) := by
    have e0 : (𝟙_ 𝒳.Modules) ⊗ (ℋ.npow n).obj ≅ (ℋ.npow n).obj := λ_ _
    exact (ProperFiniteness.subsingleton_cohomology_iff_of_iso e0 1).mp
      (hm₀ n hn0 1 zero_lt_one)
  have hsurj_fst : Function.Surjective (fst.pullbackSections (ℋ.npow n).obj ⊤) :=
    surjective_pullbackSections_specialFiber_of_subsingleton_cohomology_one
      𝒳 (ℋ.npow n) hH1_𝒳
  have hmk_En : LineBundleClass.mk E_n = LineBundleClass.mk (ℋ_s.npow n) := by
    dsimp only [E_n, ℋ_s]
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
      InvertibleSheaf.mk_npow, map_pow, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow]
  obtain ⟨eEn⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_En
  have hH1_I : Subsingleton (Scheme.Modules.Cohomology (E_n.obj ⊗ I.sheaf) 1) := by
    have eI : (I.sheaf ⊗ (ℋ_s.npow n).obj) ≅ (E_n.obj ⊗ I.sheaf) :=
      β_ I.sheaf (ℋ_s.npow n).obj ≪≫ whiskerRightIso eEn.symm I.sheaf
    exact (ProperFiniteness.subsingleton_cohomology_iff_of_iso eI 1).mp
      (hm₁ n hn1 1 zero_lt_one)
  have _ : E_n.obj.IsLocallyFree := E_n_flf.property.1
  have _ : E_n.obj.IsFiniteType := inferInstance
  let E_V : InvertibleSheaf V := (InvertibleSheaf.pullback ι).obj E_n
  have heq_NV : ((FiniteLocallyFreeSheaf.pullback ι).obj E_n_flf).obj = E_V.obj :=
    (FiniteLocallyFreeSheaf.pullback_obj_obj ι E_n_flf).trans rfl
  let rest_mor : E_n.obj ⟶ (Scheme.Modules.pushforward ι).obj E_V.obj :=
    (ρ_ E_n.obj).inv ≫
      E_n.obj ◁ SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom ≫
      (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso ι E_n_flf).hom ≫
      (Scheme.Modules.pushforward ι).map (eqToIso heq_NV).hom
  have hsurj_rest : Function.Surjective (Scheme.Modules.Hom.app rest_mor ⊤) := by
    have h1 := I.surjective_tensorRestriction_of_subsingleton_cohomology_one E_n.obj hH1_I
    have h2 : Function.Surjective (Scheme.Modules.Hom.app
        (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso ι E_n_flf).hom ⊤) :=
      (ConcreteCategory.bijective_of_isIso
        ((FiniteLocallyFreeSheaf.tensorPushforwardUnitIso ι E_n_flf).hom.app ⊤)).2
    have h3 : Function.Surjective (Scheme.Modules.Hom.app
        ((Scheme.Modules.pushforward ι).map (eqToIso heq_NV).hom) ⊤) :=
      (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pushforward ι).map (eqToIso heq_NV).hom).app ⊤)).2
    exact h3.comp (h2.comp h1)
  have hmk_EV : LineBundleClass.mk E_V = LineBundleClass.mk (ℋ_V.npow n) := by
    dsimp only [E_V, ℋ_V]
    rw [← LineBundleClass.pullback_mk, hmk_En, LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
      InvertibleSheaf.mk_npow, map_pow, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow]
  obtain ⟨eEV⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_EV
  let equiv_Γ : Γ(E_V.obj, ⊤) ≃ₗ[κ] Γ((ℋ_V.npow n).obj, ⊤) :=
    { toFun := fun s ↦ eEV.hom.app ⊤ s
      invFun := fun s ↦ eEV.inv.app ⊤ s
      left_inv := fun s ↦ by
        change (eEV.hom ≫ eEV.inv).app ⊤ s = s
        rw [eEV.hom_inv_id]; rfl
      right_inv := fun s ↦ by
        change (eEV.inv ≫ eEV.hom).app ⊤ s = s
        rw [eEV.inv_hom_id]; rfl
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun c s ↦ Scheme.Modules.Hom.app_smul eEV.hom _ s }
  have hfin_eq :
      Module.finrank κ Γ(E_V.obj, ⊤) = Module.finrank κ Γ((ℋ_V.npow n).obj, ⊤) :=
    equiv_Γ.finrank_eq
  let r := Module.finrank κ Γ((ℋ_V.npow n).obj, ⊤)
  let N_V : 𝒳s.Modules := (Scheme.Modules.pushforward ι).obj E_V.obj
  let rest_lin : Γ(E_n.obj, ⊤) →ₗ[κ] Γ(E_V.obj, ⊤) :=
    { toFun := fun s ↦ Scheme.Modules.Hom.app rest_mor ⊤ s
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun c s ↦ by
        have h1 : (c • s : Γ(E_n.obj, ⊤)) =
            ((𝒳s.baseRingToStructurePresheaf κ).app (op ⊤) c) • s := rfl
        have hfac : ι.appTop ((𝒳s.baseRingToStructurePresheaf κ).app (op ⊤) c) =
            (V.baseRingToStructurePresheaf κ).app (op ⊤) c := by
          rw [baseRingToStructurePresheaf_app_top, baseRingToStructurePresheaf_app_top]
          change ι.appTop (snd.appTop ((Scheme.ΓSpecIso (.of κ)).inv c)) =
            (ι ≫ snd).appTop ((Scheme.ΓSpecIso (.of κ)).inv c)
          rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
        let res_s : Γ(E_V.obj, ⊤) := Scheme.Modules.Hom.app rest_mor ⊤ s
        change (Scheme.Modules.Hom.app rest_mor ⊤ (c • s) : Γ(E_V.obj, ⊤)) =
          ((V.baseRingToStructurePresheaf κ).app (op ⊤) c) • res_s
        rw [h1, Scheme.Modules.Hom.app_smul]
        change (ι.appTop ((𝒳s.baseRingToStructurePresheaf κ).app (op ⊤) c)) • res_s = _
        rw [hfac] }
  have _ : IsNoetherian V :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of κ))
  have _ : V.IsOkaCoherent := inferInstance
  have _ : FiniteDimensional κ Γ(E_V.obj, ⊤) := by
    let e0 := Scheme.Modules.cohomologyZeroBaseLinearEquiv κ V E_V.obj
    have _ : E_V.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := E_V.obj)
    have _ : E_V.obj.IsCoherent := inferInstance
    have _ : FiniteDimensional κ (Scheme.Modules.Cohomology E_V.obj 0) :=
      finiteDimensional_cohomology_of_isProper κ E_V.obj 0
    let e0_sec : Scheme.Modules.Cohomology E_V.obj 0 ≃ₗ[κ] Γ(E_V.obj, ⊤) :=
      { toFun := fun x ↦ e0 x
        invFun := fun y ↦ e0.symm y
        left_inv := fun x ↦ e0.symm_apply_apply x
        right_inv := fun y ↦ e0.apply_symm_apply y
        map_add' := fun x y ↦ e0.map_add x y
        map_smul' := fun c x ↦ by
          have h := e0.map_smul c x
          refine h.trans ?_
          change Scheme.Modules.baseRingToGlobalSections κ V c • e0 x =
            (V.baseRingToStructurePresheaf κ).app (op ⊤) c • e0 x
          rw [baseRingToStructurePresheaf_app_top, Scheme.Modules.baseRingToGlobalSections_apply] }
    exact Module.Finite.equiv e0_sec
  let bV_basis := Module.finBasis κ Γ(E_V.obj, ⊤)
  let t : Fin r → Γ(E_V.obj, ⊤) := fun idx ↦ bV_basis (Fin.cast hfin_eq.symm idx)
  have ht_li : LinearIndependent κ t :=
    bV_basis.linearIndependent.comp _ (Fin.cast_injective hfin_eq.symm)
  have hlift : ∀ idx : Fin r, ∃ σ_i : Γ((ℋ.npow n).obj, ⊤),
      rest_lin (fst.pullbackSections (ℋ.npow n).obj ⊤ σ_i) = t idx := fun idx ↦ by
    obtain ⟨s_s, hs_s⟩ := hsurj_rest (t idx)
    obtain ⟨σ_i, hσ_i⟩ := hsurj_fst s_s
    refine ⟨σ_i, (by
      change Scheme.Modules.Hom.app rest_mor ⊤
        (fst.pullbackSections (ℋ.npow n).obj ⊤ σ_i) = t idx
      rw [hσ_i, hs_s])⟩
  choose σ hσ using hlift
  refine ⟨σ, fun e_n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have _ : IsEmpty (Fin r) := by rw [hr0]; exact Fin.isEmpty
    exact linearIndependent_empty_type
  · let A_s := 𝒳s.presheaf.stalk z
    have hι_gen : ι (genericPoint V) = z := closedSubschemePtι_genericPoint 𝒳s z
    let germ_ι_hom : N_V.presheaf.stalk z ⟶ E_V.obj.presheaf.stalk (genericPoint V) :=
      (N_V.presheaf.stalkCongr (.of_eq hι_gen.symm)).hom ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} ι.base E_V.obj.presheaf (genericPoint V)
    let φ : A_s →+* V.presheaf.stalk (genericPoint V) :=
      ((𝒳s.presheaf.stalkCongr (.of_eq hι_gen.symm)).hom ≫ ι.stalkMap (genericPoint V)).hom
    have hgerm_ι_top : ∀ s : Γ(N_V, ⊤),
        germ_ι_hom (N_V.presheaf.germ ⊤ z trivial s) =
          E_V.obj.presheaf.germ ⊤ (genericPoint V) trivial s :=
      germ_ι_pushforward_top ι E_V.obj z hι_gen
    have hgerm_ι_smul : ∀ (a : A_s) (m : N_V.presheaf.stalk z),
        germ_ι_hom (a • m) = φ a • germ_ι_hom m :=
      germ_ι_pushforward_smul ι E_V.obj z hι_gen
    have hφ_alg : ∀ c : κ,
        φ (algebraMap κ A_s c) = algebraMap κ (V.presheaf.stalk (genericPoint V)) c := by
      have hgen_alg : ∀ (z' : 𝒳s) (hz' : ι (genericPoint V) = z') (c : κ),
          ι.stalkMap (genericPoint V) ((𝒳s.presheaf.stalkCongr (.of_eq hz'.symm)).hom
            (algebraMap κ (𝒳s.presheaf.stalk z') c)) =
            algebraMap κ (V.presheaf.stalk (genericPoint V)) c := by
        rintro z' rfl c
        have hgen_id : ι.stalkMap (genericPoint V) ((𝒳s.presheaf.stalkCongr (.of_eq rfl)).hom
            (algebraMap κ (𝒳s.presheaf.stalk (ι (genericPoint V))) c)) =
            algebraMap κ (V.presheaf.stalk (genericPoint V)) c := by
          rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
            ConcreteCategory.id_apply]
          have hLHS : algebraMap κ (𝒳s.presheaf.stalk (ι (genericPoint V))) c =
              𝒳s.presheaf.germ ⊤ (ι (genericPoint V)) (Set.mem_univ _)
                (Scheme.Modules.baseRingToGlobalSections κ 𝒳s c) := by
            rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply]
          have hRHS : algebraMap κ (V.presheaf.stalk (genericPoint V)) c =
              V.presheaf.germ ⊤ (genericPoint V) (Set.mem_univ _)
                (Scheme.Modules.baseRingToGlobalSections κ V c) := by
            rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
              Scheme.baseRingToFunctionField_apply]
          rw [hLHS, hRHS]
          have hsm := ConcreteCategory.congr_hom
            (Scheme.Hom.germ_stalkMap ι ⊤ (genericPoint V) (Set.mem_univ _))
            (Scheme.Modules.baseRingToGlobalSections κ 𝒳s c)
          have happ : V.presheaf.germ (ι ⁻¹ᵁ ⊤) (genericPoint V) (Set.mem_univ _)
                (ι.app ⊤ (Scheme.Modules.baseRingToGlobalSections κ 𝒳s c)) =
              V.presheaf.germ ⊤ (genericPoint V) (Set.mem_univ _)
                (Scheme.Modules.baseRingToGlobalSections κ V c) := by
            have h1 : Scheme.Modules.baseRingToGlobalSections κ V c =
                ι.appTop (Scheme.Modules.baseRingToGlobalSections κ 𝒳s c) := by
              rw [Scheme.Modules.baseRingToGlobalSections_apply,
                Scheme.Modules.baseRingToGlobalSections_apply]
              change (ι ≫ snd).appTop ((Scheme.ΓSpecIso (.of κ)).inv c) =
                ι.appTop (snd.appTop ((Scheme.ΓSpecIso (.of κ)).inv c))
              rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
            rw [h1]
            rfl
          exact hsm.trans happ
        exact hgen_id
      exact hgen_alg z hι_gen
    have hφ_nil : ∀ a ∈ IsLocalRing.maximalIdeal A_s, φ a = 0 := by
      intro a ha
      obtain ⟨k, hk⟩ := maximalIdeal_le_nilradical_of_isMax z hz_max ha
      have hk0 : (φ a) ^ k = 0 := by
        rw [← map_pow, show a ^ k = 0 from hk, map_zero]
      by_contra hne
      exact pow_ne_zero k hne hk0
    obtain ⟨eEV_gen⟩ := stalk_invertible_coord_equiv E_V (genericPoint V)
    let w₀ : E_V.obj.presheaf.stalk (genericPoint V) :=
      germ_ι_hom (stalkMapLinear z rest_mor (e_n.symm 1))
    let c : V.presheaf.stalk (genericPoint V) := eEV_gen w₀
    let a : Fin r → A_s := fun idx ↦
      e_n (E_n.obj.presheaf.germ ⊤ z trivial (fst.pullbackSections (ℋ.npow n).obj ⊤ (σ idx)))
    have ha_coord : ∀ idx : Fin r,
        eEV_gen (E_V.obj.presheaf.germ ⊤ (genericPoint V) trivial (t idx)) = φ (a idx) * c := by
      intro idx
      have h_eq : E_n.obj.presheaf.germ ⊤ z trivial
          (fst.pullbackSections (ℋ.npow n).obj ⊤ (σ idx)) = a idx • e_n.symm 1 := by
        apply e_n.injective
        rw [e_n.map_smul, e_n.apply_symm_apply, smul_eq_mul, mul_one]
      have h1 := congrArg (stalkMapLinear z rest_mor) h_eq
      erw [stalkMapLinear_germ, map_smul] at h1
      change N_V.presheaf.germ ⊤ z trivial
          (rest_lin (fst.pullbackSections (ℋ.npow n).obj ⊤ (σ idx))) =
        a idx • stalkMapLinear z rest_mor (e_n.symm 1) at h1
      rw [hσ idx] at h1
      have h2'' : E_V.obj.presheaf.germ ⊤ (genericPoint V) trivial (t idx) =
          φ (a idx) • germ_ι_hom (stalkMapLinear z rest_mor (e_n.symm 1)) := by
        calc E_V.obj.presheaf.germ ⊤ (genericPoint V) trivial (t idx)
            = germ_ι_hom (N_V.presheaf.germ ⊤ z trivial (t idx)) := (hgerm_ι_top (t idx)).symm
          _ = germ_ι_hom (a idx • stalkMapLinear z rest_mor (e_n.symm 1)) :=
            congrArg germ_ι_hom h1
          _ = φ (a idx) • germ_ι_hom (stalkMapLinear z rest_mor (e_n.symm 1)) :=
            hgerm_ι_smul _ _
      have h3 := congrArg eEV_gen h2''
      rw [eEV_gen.map_smul, smul_eq_mul] at h3
      exact h3
    have hc_ne : c ≠ 0 := by
      intro hc0
      let i0 : Fin r := ⟨0, hr_pos⟩
      have h0 : E_V.obj.presheaf.germ ⊤ (genericPoint V) trivial (t i0) = 0 := by
        apply eEV_gen.injective
        rw [ha_coord i0, hc0, mul_zero, map_zero]
      have ht0 : t i0 = 0 :=
        germ_top_genericPoint_injective_of_invertible E_V (h0.trans (map_zero _).symm)
      exact ht_li.ne_zero i0 ht0
    rw [linearIndependent_iff']
    intro s α hα idx _
    have hterm_res : ∀ j ∈ s,
        IsLocalRing.residue A_s (algebraMap κ A_s (α j) * a j) =
          α j • IsLocalRing.residue A_s (a j) := fun j _ ↦ by
      rw [map_mul, Algebra.smul_def]
      rfl
    have hres_sum : IsLocalRing.residue A_s (∑ j ∈ s, algebraMap κ A_s (α j) * a j) = 0 := by
      rw [map_sum, Finset.sum_congr rfl hterm_res]
      exact hα
    have hmem_max :
        (∑ j ∈ s, algebraMap κ A_s (α j) * a j) ∈ IsLocalRing.maximalIdeal A_s :=
      Ideal.Quotient.eq_zero_iff_mem.mp hres_sum
    have hφ_sum : φ (∑ j ∈ s, algebraMap κ A_s (α j) * a j) = 0 := hφ_nil _ hmem_max
    have hmul_sum : (∑ j ∈ s,
        algebraMap κ (V.presheaf.stalk (genericPoint V)) (α j) * (φ (a j) * c)) = 0 := by
      calc (∑ j ∈ s, algebraMap κ (V.presheaf.stalk (genericPoint V)) (α j) * (φ (a j) * c))
          = (∑ j ∈ s, φ (algebraMap κ A_s (α j) * a j)) * c := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, hφ_alg, mul_assoc]
        _ = φ (∑ j ∈ s, algebraMap κ A_s (α j) * a j) * c := by rw [map_sum]
        _ = 0 := by rw [hφ_sum, zero_mul]
    have hgerm_sum :
        E_V.obj.presheaf.germ ⊤ (genericPoint V) trivial (∑ j ∈ s, α j • t j) = 0 := by
      apply eEV_gen.injective
      rw [map_sum, map_zero]
      have hterm : ∀ j ∈ s,
          eEV_gen (E_V.obj.presheaf.germ ⊤ (genericPoint V) trivial (α j • t j)) =
            algebraMap κ (V.presheaf.stalk (genericPoint V)) (α j) * (φ (a j) * c) :=
        fun j _ ↦ by
        rw [← ha_coord j, germ_top_smul_baseRing V E_V.obj (genericPoint V) (α j) (t j),
          eEV_gen.map_smul, smul_eq_mul]
        congr 1
        rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
          Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
          Scheme.baseRingToFunctionField_apply]
      rw [map_sum eEV_gen, Finset.sum_congr rfl hterm, hmul_sum]
    have hsec_sum : ∑ j ∈ s, α j • t j = 0 :=
      germ_top_genericPoint_injective_of_invertible E_V (hgerm_sum.trans (map_zero _).symm)
    exact (linearIndependent_iff'.mp ht_li) s α hsec_sum idx ‹idx ∈ s›

end StalkAndSpecialFiberHelpers

section FwdDiffValChi

/-- The `d`-th forward difference of `m ↦ valChi K 𝒳 d (ℋ^m ⊗ 𝒬)` equals
`valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ)`. -/
lemma fwdDiff_valChi_eq_valSnapperSheaf (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {d : ℕ} (hd : topologicalKrullDim (specialFiber (NormedField.valuationSubring K) 𝒳) ≤
      (d : WithBot ℕ∞))
    (ℋ : InvertibleSheaf 𝒳) (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬) :
    let R := NormedField.valuationSubring K
    have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
    have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
    have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
    ∀ m : ℕ,
      have _ : ((ℋ.npow m).obj ⊗ 𝒬).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) (ℋ.npow m) 𝒬
      fwdDiff (fun n ↦
        have _ : ((ℋ.npow n).obj ⊗ 𝒬).IsCoherent :=
          isCoherent_tensor_invertible_proj (R := R) (ℋ.npow n) 𝒬
        valChi K 𝒳 ((ℋ.npow n).obj ⊗ 𝒬)
          (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat ((ℋ.npow n).obj ⊗ 𝒬) q)
          (isBaseTorsion_tensor_invertible (ℋ.npow n) ht)) d m =
        valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ) := by
  intro R _ _ _
  have hcoh_pow : ∀ m : ℕ, ((ℋ.npow m).obj ⊗ 𝒬).IsCoherent := fun m ↦
    isCoherent_tensor_invertible_proj (R := R) (ℋ.npow m) 𝒬
  have hdim_𝒬 : topologicalKrullDim (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) ≤
      (d : WithBot ℕ∞) := by
    let emb := (specialFiberSupport R 𝒬).isClosed.isClosedEmbedding_subtypeVal
    refine le_trans (Order.krullDim_le_of_strictMono
      (fun C : IrreducibleCloseds (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) ↦
        (⟨Subtype.val '' C.carrier,
          C.isIrreducible'.image Subtype.val continuous_subtype_val.continuousOn,
          emb.isClosed_iff_image_isClosed.mp C.isClosed'⟩ :
          IrreducibleCloseds (specialFiber R 𝒳)))
      (fun C₁ C₂ hlt ↦ Subtype.val_injective.image_strictMono hlt)) hd
  let φ : ℕ → ℕ → ℝ := fun k m ↦
    let _ := hcoh_pow m
    valSnapperSheaf K 𝒳 k ((ℋ.npow m).obj ⊗ 𝒬)
      (isBaseTorsion_tensor_invertible (ℋ.npow m) ht) (fun _ ↦ ℋ)
  have htop_eq : ∀ m : ℕ, φ d m = valSnapperSheaf K 𝒳 d 𝒬 ht (fun _ ↦ ℋ) :=
    fun m ↦ by
      let _ := hcoh_pow m
      exact valSnapperSheaf_tensor_invertible_eq K 𝒳 (ℋ.npow m) 𝒬 ht hdim_𝒬
        (fun _ ↦ ℋ)
  have hstep : ∀ n m : ℕ, φ (n + 1) (m + 1) = φ n (m + 1) - φ n m := fun n m ↦ by
    dsimp only [φ]
    let _ := hcoh_pow (m + 1)
    let _ := hcoh_pow m
    have _ : (ℋ.dual.obj ⊗ ((ℋ.npow (m + 1)).obj ⊗ 𝒬)).IsCoherent :=
      isCoherent_tensor_invertible_proj (R := R) ℋ.dual ((ℋ.npow (m + 1)).obj ⊗ 𝒬)
    rw [valSnapperSheaf_succ K 𝒳 n ((ℋ.npow (m + 1)).obj ⊗ 𝒬)
      (isBaseTorsion_tensor_invertible (ℋ.npow (m + 1)) ht) (fun _ ↦ ℋ)]
    have hmk : LineBundleClass.mk (ℋ.dual.tensorProduct (ℋ.npow (m + 1))) =
        LineBundleClass.mk (ℋ.npow m) := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, InvertibleSheaf.mk_npow,
        InvertibleSheaf.mk_npow, pow_succ']
      simp only [← mul_assoc, inv_mul_cancel, one_mul]
    obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    have eF : ℋ.dual.obj ⊗ ((ℋ.npow (m + 1)).obj ⊗ 𝒬) ≅ (ℋ.npow m).obj ⊗ 𝒬 :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso ((InvertibleSheaf.tensorProductObjIso ℋ.dual _).symm ≪≫ eL) 𝒬
    have hcongr := valSnapperSheaf_congr_iso K 𝒳 n eF
      (isBaseTorsion_tensor_invertible ℋ.dual
        (isBaseTorsion_tensor_invertible (ℋ.npow (m + 1)) ht))
      (isBaseTorsion_tensor_invertible (ℋ.npow m) ht) (fun _ ↦ ℋ)
    change valSnapperSheaf K 𝒳 n ((ℋ.npow (m + 1)).obj ⊗ 𝒬) _ (fun _ ↦ ℋ) -
        valSnapperSheaf K 𝒳 n (ℋ.dual.obj ⊗ ((ℋ.npow (m + 1)).obj ⊗ 𝒬)) _
          (fun _ ↦ ℋ) = _
    rw [hcongr]
  have hφ0 : ∀ m : ℕ, φ 0 m =
      valChi K 𝒳 ((ℋ.npow m).obj ⊗ 𝒬)
        (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat ((ℋ.npow m).obj ⊗ 𝒬) q)
        (isBaseTorsion_tensor_invertible (ℋ.npow m) ht) := fun m ↦ by
    dsimp only [φ]
    let _ := hcoh_pow m
    exact valSnapperSheaf_zero K 𝒳 ((ℋ.npow m).obj ⊗ 𝒬)
      (isBaseTorsion_tensor_invertible (ℋ.npow m) ht) (fun _ ↦ ℋ)
  have hfwd : ∀ k m : ℕ,
      fwdDiff (fun n ↦
        let _ := hcoh_pow n
        valChi K 𝒳 ((ℋ.npow n).obj ⊗ 𝒬)
          (fun q ↦ moduleIsCoherent_cohomology_of_isProjective_flat ((ℋ.npow n).obj ⊗ 𝒬) q)
          (isBaseTorsion_tensor_invertible (ℋ.npow n) ht)) k m = φ k (m + k) := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [fwdDiff_zero, Nat.add_zero, hφ0 m]
    | succ k ih =>
      intro m
      rw [fwdDiff_succ, ih (m + 1), ih m]
      have heq1 : m + 1 + k = m + k + 1 := by omega
      have heq2 : m + (k + 1) = m + k + 1 := by omega
      rw [heq1, heq2, hstep k (m + k)]
  intro m _
  rw [hfwd d m, htop_eq (m + d)]

end FwdDiffValChi

end AlgebraicGeometry.ValComponentDiff
