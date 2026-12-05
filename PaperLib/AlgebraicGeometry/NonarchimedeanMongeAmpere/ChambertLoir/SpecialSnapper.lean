module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.FlatEuler
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ShilovPoint
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperKleiman
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FiberMultiplicity

import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProperCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection
import PaperLib.AlgebraicGeometry.Scheme.SpecialFiber.Topology
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.RingTheory.Length
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# Special-Fiber Ingredients for Top Snapper–Kleiman Intersections

Provides the main ingredients for decomposing top Snapper–Kleiman intersections along the special
fiber of a projective model:

- `snapperSheaf_eq_sum_stalk_length`: for a proper Noetherian `k`-scheme `Y` with
  `topologicalKrullDim Y ≤ d` and a coherent sheaf `F` on `Y`, expresses `snapperSheaf k d d F Ls`
  as the sum over `ξ ∈ maxPointFinset Y` of the stalk length of `F` at `ξ` times
  `closedSubschemePtSnapper k ξ d Ls`.
- `snapperIntersection_specialFiber_projective`: for a projective proper flat model `(𝒳, j)` of an
  integral `K`-variety `X` of dimension `d`, identifies `snapperIntersection K d (j^* ℒs)` with
  `snapperSheaf κ d d (𝟙_ 𝒳s.Modules)` on the special fiber `𝒳s`.
- `length_stalk_specialFiber_eq_fiberMultiplicity` and `length_stalk_unit_eq_self`: identify the
  stalk lengths of `𝟙_ 𝒳s.Modules` at maximal points of the special fiber with `fiberMultiplicity`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open scoped BigOperators ZeroObject

namespace AlgebraicGeometry

section ClosedSubschemeAndStalks

/-- Canonical reduced closed subscheme `closure {ξ}` of `Y` at a point `ξ : Y`. -/
noncomputable abbrev closedSubschemePt (Y : Scheme.{u}) (ξ : Y) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({ξ} : Set Y), isClosed_closure⟩).subscheme

/-- Closed immersion of `closedSubschemePt Y ξ` into `Y`. -/
noncomputable abbrev closedSubschemePtι (Y : Scheme.{u}) (ξ : Y) :
    closedSubschemePt Y ξ ⟶ Y :=
  (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({ξ} : Set Y), isClosed_closure⟩).subschemeι

lemma isClosedImmersion_closedSubschemePtι (Y : Scheme.{u}) (ξ : Y) :
    IsClosedImmersion (closedSubschemePtι Y ξ) :=
  inferInstance

lemma isIntegral_closedSubschemePt (Y : Scheme.{u}) (ξ : Y) :
    IsIntegral (closedSubschemePt Y ξ) :=
  Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal isIrreducible_singleton.closure

lemma closedSubschemePtι_genericPoint (Y : Scheme.{u}) (ξ : Y) :
    have _ := isIntegral_closedSubschemePt Y ξ
    closedSubschemePtι Y ξ (genericPoint (closedSubschemePt Y ξ)) = ξ :=
  Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton ξ

private lemma isZero_of_forall_subsingleton_stalk_ss {X : Scheme.{u}} (F : X.Modules)
    (h : ∀ x : X, Subsingleton (F.presheaf.stalk x)) : IsZero F := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U s
  change s = 0
  refine TopCat.Presheaf.section_ext (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U s 0 fun x _ ↦ ?_
  have _ := h x
  exact Subsingleton.elim _ _

private lemma not_isUnit_germ_congr {X : Scheme.{u}} (U : X.Opens) (s : Γ(X, U))
    {a b : X} (h : a = b) (ha : a ∈ U) (hb : b ∈ U) :
    ¬ IsUnit (X.presheaf.germ U a ha s) → ¬ IsUnit (X.presheaf.germ U b hb s) := by
  subst h; exact id

private lemma ker_le_comp_of_genericPoint_eq {𝒳' 𝒴' V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W]
    (ψ : 𝒴' ⟶ 𝒳') (ιV : V ⟶ 𝒳') (ιW : W ⟶ 𝒴')
    {ξ : 𝒳'} {η : 𝒴'} (hgenV : ιV (genericPoint V) = ξ) (hgenW : ιW (genericPoint W) = η)
    (hψη : ψ η = ξ) :
    ιV.ker ≤ (ιW ≫ ψ).ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U s hs ↦ ?_
  rw [RingHom.mem_ker]
  have hs0 : ιV.app U.1 s = 0 := RingHom.mem_ker.mp (ιV.ideal_ker_le U hs)
  have hmap_gen : (ιW ≫ ψ) (genericPoint W) = ξ := by
    rw [Scheme.Hom.comp_apply, hgenW, hψη]
  by_cases hξU : ξ ∈ U.1
  · have hgV : ιV (genericPoint V) ∈ U.1 := hgenV.symm ▸ hξU
    have hgW : (ιW ≫ ψ) (genericPoint W) ∈ U.1 := hmap_gen.symm ▸ hξU
    have hstV : ιV.stalkMap (genericPoint V)
        (𝒳'.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) = 0 := by
      rw [Scheme.Hom.germ_stalkMap_apply, hs0, map_zero]
    have hnuV : ¬ IsUnit (𝒳'.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) := fun hu ↦
      not_isUnit_zero (hstV ▸ hu.map (ιV.stalkMap (genericPoint V)).hom)
    have hnuW : ¬ IsUnit (𝒳'.presheaf.germ U.1 ((ιW ≫ ψ) (genericPoint W)) hgW s) :=
      not_isUnit_germ_congr U.1 s (hgenV.trans hmap_gen.symm) hgV hgW hnuV
    have hstW : (ιW ≫ ψ).stalkMap (genericPoint W)
        (𝒳'.presheaf.germ U.1 ((ιW ≫ ψ) (genericPoint W)) hgW s) = 0 := by
      by_contra hne
      have hu : IsUnit ((ιW ≫ ψ).stalkMap (genericPoint W)
          (𝒳'.presheaf.germ U.1 ((ιW ≫ ψ) (genericPoint W)) hgW s)) :=
        isUnit_iff_ne_zero.mpr hne
      exact hnuW (isUnit_of_map_unit ((ιW ≫ ψ).stalkMap (genericPoint W)).hom _ hu)
    rw [Scheme.Hom.germ_stalkMap_apply] at hstW
    have h0 : W.presheaf.germ ((ιW ≫ ψ) ⁻¹ᵁ U.1) (genericPoint W) hgW 0 = 0 := map_zero _
    exact germ_injective_of_isIntegral W (genericPoint W) hgW (hstW.trans h0.symm)
  · have hbot : (ιW ≫ ψ) ⁻¹ᵁ U.1 = ⊥ := by
      apply Opens.ext
      exact Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have hgen_mem : genericPoint W ∈ (ιW ≫ ψ) ⁻¹ᵁ U.1 :=
          ((genericPoint_spec W).mem_open_set_iff ((ιW ≫ ψ) ⁻¹ᵁ U.1).isOpen).mpr ⟨w, trivial, hw⟩
        exact hξU (hmap_gen ▸ hgen_mem)
    have hsub : Subsingleton Γ(W, (ιW ≫ ψ) ⁻¹ᵁ U.1) := hbot ▸ inferInstance
    exact Subsingleton.elim _ 0

private lemma iso_of_isClosedImmersion_genericPoint_eq {Y V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (ιV : V ⟶ Y) (ιW : W ⟶ Y)
    [IsClosedImmersion ιV] [IsClosedImmersion ιW]
    (hgen : ιV (genericPoint V) = ιW (genericPoint W)) :
    ∃ e : V ≅ W, e.hom ≫ ιW = ιV := by
  have hker₁ : ιW.ker ≤ (ιV ≫ 𝟙 Y).ker :=
    ker_le_comp_of_genericPoint_eq (𝟙 Y) ιW ιV rfl hgen rfl
  have hker₂ : ιV.ker ≤ (ιW ≫ 𝟙 Y).ker :=
    ker_le_comp_of_genericPoint_eq (𝟙 Y) ιV ιW rfl hgen.symm rfl
  let g : V ⟶ W := IsClosedImmersion.lift ιW (ιV ≫ 𝟙 Y) hker₁
  let h : W ⟶ V := IsClosedImmersion.lift ιV (ιW ≫ 𝟙 Y) hker₂
  have hg : g ≫ ιW = ιV :=
    (IsClosedImmersion.lift_fac ιW (ιV ≫ 𝟙 Y) hker₁).trans (Category.comp_id _)
  have hh : h ≫ ιV = ιW :=
    (IsClosedImmersion.lift_fac ιV (ιW ≫ 𝟙 Y) hker₂).trans (Category.comp_id _)
  have hgh : g ≫ h = 𝟙 V := (cancel_mono ιV).mp (by rw [Category.assoc, hh, hg, Category.id_comp])
  have hhg : h ≫ g = 𝟙 W := (cancel_mono ιW).mp (by rw [Category.assoc, hg, hh, Category.id_comp])
  exact ⟨⟨g, h, hgh, hhg⟩, hg⟩

private lemma cohomologyFinrank_pullback_of_isIso (k : Type u) [Field k] {V W : Scheme.{u}}
    [Scheme.Over V (Spec (.of k))] [Scheme.Over W (Spec (.of k))]
    (f : V ⟶ W) [IsIso f] [f.IsOver (Spec (.of k))] (q : ℕ) (a : LineBundleClass W) :
    PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank k q
        (LineBundleClass.pullback f a) =
      PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank k q a := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk,
    PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank_mk,
    PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank_mk]
  let eIso := asIso f
  let E₁ : V.Modules ≌ W.Modules := CategoryTheory.Equivalence.mk
    (Scheme.Modules.pushforward f) (Scheme.Modules.pushforward eIso.inv)
    ((Scheme.Modules.pushforwardId V).symm ≪≫
      Scheme.Modules.pushforwardCongr eIso.hom_inv_id.symm ≪≫
      (Scheme.Modules.pushforwardComp f eIso.inv).symm)
    (Scheme.Modules.pushforwardComp eIso.inv f ≪≫
      Scheme.Modules.pushforwardCongr eIso.inv_hom_id ≪≫
      Scheme.Modules.pushforwardId W)
  let natIso : Scheme.Modules.pullback f ≅ Scheme.Modules.pushforward eIso.inv :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).leftAdjointUniq E₁.symm.toAdjunction
  have he_inv : eIso.inv ≫ (V ↘ Spec (.of k)) = W ↘ Spec (.of k) :=
    (Iso.inv_comp_eq eIso).mpr (HomIsOver.comp_over (f := f) (S := Spec (.of k))).symm
  have _ : eIso.inv.IsOver (Spec (.of k)) := ⟨he_inv⟩
  let eMod : ((InvertibleSheaf.pullback f).obj L).obj ≅
      (Scheme.Modules.pushforward eIso.inv).obj L.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj f L) ≪≫ natIso.app L.obj
  exact (Scheme.Modules.finrank_cohomology_congr k eMod q).trans
    (Scheme.Hom.finrank_cohomology_pushforward eIso.inv k L.obj q)

private lemma snapperIntersection_pullback_eq_of_isIso (k : Type u) [Field k] {V W : Scheme.{u}}
    [Scheme.Over V (Spec (.of k))] [Scheme.Over W (Spec (.of k))]
    (f : V ⟶ W) [IsIso f] [f.IsOver (Spec (.of k))]
    {n : ℕ} (Ls : Fin n → InvertibleSheaf W) :
    snapperIntersection k n (fun j ↦ (InvertibleSheaf.pullback f).obj (Ls j)) =
      snapperIntersection k n Ls := by
  simp only [snapperIntersection_def, LineBundleClass.eulerCharThrough_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hprod : (∏ i ∈ S, (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (Ls i)))⁻¹) =
      LineBundleClass.pullback f (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹) := by
    simp only [← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
      map_prod, map_inv]
  rw [hprod]
  simp_rw [cohomologyFinrank_pullback_of_isIso]

lemma snapperIntersection_pullback_eq_of_genericPoint_eq (k : Type u) [Field k]
    {Y V W : Scheme.{u}} [Scheme.Over V (Spec (.of k))] [Scheme.Over W (Spec (.of k))]
    [IsIntegral V] [IsIntegral W]
    (ιV : V ⟶ Y) (ιW : W ⟶ Y) [IsClosedImmersion ιV] [IsClosedImmersion ιW]
    (h_over : ∀ e : V ≅ W, e.hom ≫ ιW = ιV → e.hom ≫ (W ↘ Spec (.of k)) = V ↘ Spec (.of k))
    (hgen : ιV (genericPoint V) = ιW (genericPoint W))
    {n : ℕ} (Ls : Fin n → InvertibleSheaf Y) :
    snapperIntersection k n (fun j ↦ (InvertibleSheaf.pullback ιV).obj (Ls j)) =
      snapperIntersection k n (fun j ↦ (InvertibleSheaf.pullback ιW).obj (Ls j)) := by
  obtain ⟨e, he⟩ := iso_of_isClosedImmersion_genericPoint_eq ιV ιW hgen
  have _ : e.hom.IsOver (Spec (.of k)) := ⟨h_over e he⟩
  have hcongr : ∀ j : Fin n,
      (InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback ιW).obj (Ls j)) ≅
        (InvertibleSheaf.pullback ιV).obj (Ls j) := fun j ↦
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V)
      (((Scheme.Modules.pullbackComp e.hom ιW).app (Ls j).obj) ≪≫
        ((Scheme.Modules.pullbackCongr he).app (Ls j).obj))
  rw [snapperIntersection_congr_iso k hcongr, snapperIntersection_pullback_eq_of_isIso k e.hom]

private lemma finite_stalk_of_isCoherent {Y : Scheme.{u}} (M : Y.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (x : Y) :
    Module.Finite (Y.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := M.moduleSectionStalk η
  have _ := M.isScalarTower_sectionStalk η
  have _ := M.finite_sections_of_isAffineOpen U hU
  have _ := hU.isLocalization_stalk η
  have _ := M.isLocalizedModule_germₗ η hU
  exact Module.Finite.of_isLocalizedModule (hU.primeIdealOf η).asIdeal.primeCompl (M.germₗ η)

private noncomputable def stalkMapLinear {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) : M.presheaf.stalk x →ₗ[Y.presheaf.stalk x] N.presheaf.stalk x where
  toFun := (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((Scheme.Modules.toPresheaf Y).map f)
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, r₀, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, m₀, rfl⟩ := M.presheaf.exists_germ_eq m
    let W : Y.Opens := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    let iU : W ⟶ U := homOfLE inf_le_left
    let iV : W ⟶ V := homOfLE inf_le_right
    rw [← Y.presheaf.germ_res_apply iU x hxW r₀, ← M.presheaf.germ_res_apply iV x hxW m₀,
      ← M.germ_smul x W hxW]
    simp only [RingHom.id_apply]
    have hnat (s : Γ(M, W)) :
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((Scheme.Modules.toPresheaf Y).map f)
          (M.presheaf.germ W x hxW s) =
        N.presheaf.germ W x hxW (f.app W s) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
        ((Scheme.Modules.toPresheaf Y).map f) s
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((Scheme.Modules.toPresheaf Y).map f) _ = _
    rw [hnat, hnat, Scheme.Modules.Hom.app_smul f, N.germ_smul x W hxW]

private lemma stalkMapLinear_germ {Y : Scheme.{u}} (x : Y) {M N : Y.Modules} (f : M ⟶ N)
    (U : Y.Opens) (hxU : x ∈ U) (s : Γ(M, U)) :
    stalkMapLinear x f (M.presheaf.germ U x hxU s) = N.presheaf.germ U x hxU (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    ((Scheme.Modules.toPresheaf Y).map f) s

private lemma stalkMapLinear_comp {Y : Scheme.{u}} (x : Y) {M N P : Y.Modules}
    (f : M ⟶ N) (g : N ⟶ P) :
    (stalkMapLinear x g).comp (stalkMapLinear x f) = stalkMapLinear x (f ≫ g) := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  change stalkMapLinear x g (stalkMapLinear x f _) = _
  rw [stalkMapLinear_germ, stalkMapLinear_germ, stalkMapLinear_germ]
  rfl

private lemma shortExact_sections_of_isQuasicoherent_ss {Y : Scheme.{u}}
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] (U : Y.Opens) (hU : IsAffineOpen U) :
    let fU : Γ(S.X₁, U) →ₗ[Γ(Y, U)] Γ(S.X₂, U) := ((Scheme.Modules.sectionsFunctor U).map S.f).hom
    let gU : Γ(S.X₂, U) →ₗ[Γ(Y, U)] Γ(S.X₃, U) := ((Scheme.Modules.sectionsFunctor U).map S.g).hom
    Function.Injective fU ∧ Function.Surjective gU ∧ Function.Exact fU gU := by
  let E := Scheme.Modules.sectionsFunctor U
  have _ : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget Y.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  have _ : E.Additive := E.additive_of_preserves_binary_products
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
  have _ : Epi S.g := hS.epi_g
  have hsurj : Function.Surjective (E.map S.g).hom :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen S.g U hU
  exact ⟨(ModuleCat.mono_iff_injective (E.map S.f)).mp hleft.2, hsurj,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map E)).mp hleft.1⟩

private lemma stalk_shortExact_linear {Y : Scheme.{u}}
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] (x : Y) :
    Function.Injective (stalkMapLinear x S.f) ∧
      Function.Surjective (stalkMapLinear x S.g) ∧
      Function.Exact (stalkMapLinear x S.f) (stalkMapLinear x S.g) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨hinjU, hsurjU, hexU⟩ := shortExact_sections_of_isQuasicoherent_ss hS U hU
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := S.X₁.moduleSectionStalk η
  let _ := S.X₂.moduleSectionStalk η
  let _ := S.X₃.moduleSectionStalk η
  have _ := S.X₁.isScalarTower_sectionStalk η
  have _ := S.X₂.isScalarTower_sectionStalk η
  have _ := S.X₃.isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have hloc₁ := S.X₁.isLocalizedModule_germₗ η hU
  have hloc₂ := S.X₂.isLocalizedModule_germₗ η hU
  have hloc₃ := S.X₃.isLocalizedModule_germₗ η hU
  let f := stalkMapLinear x S.f
  let g := stalkMapLinear x S.g
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨m, s⟩, hms⟩ := hloc₁.surj a
    have hm_zero : S.X₂.germₗ η (S.f.app U m) = 0 := by
      have h1 : f (S.X₁.germₗ η m) = S.X₂.germₗ η (S.f.app U m) := by
        rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact stalkMapLinear_germ x S.f U hxU m
      rw [← h1, ← hms]
      change f (algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1 • a) = 0
      rw [map_smul, ha, smul_zero]
    obtain ⟨c, hc⟩ := hloc₂.exists_of_eq (x₁ := S.f.app U m) (x₂ := 0) (by
      simpa [map_zero] using hm_zero)
    have hcm : c.1 • m = 0 := hinjU (by
      change S.f.app U (c.1 • m) = S.f.app U 0
      rw [Scheme.Modules.Hom.app_smul, map_zero]
      simpa [Submonoid.smul_def] using hc)
    have hmg : S.X₁.germₗ η m = 0 := by
      have h0 : S.X₁.germₗ η (c.1 • m) = 0 := by rw [hcm, map_zero]
      rw [map_smul] at h0
      exact ((Module.End.isUnit_iff _).mp (hloc₁.map_units c)).1 (by
        simpa [Submonoid.smul_def] using h0)
    rw [hmg] at hms
    exact ((Module.End.isUnit_iff _).mp (hloc₁.map_units s)).1 (by
      simpa [Submonoid.smul_def] using hms)
  have hg_surj : Function.Surjective g := by
    intro b
    obtain ⟨⟨m₃, s⟩, hms⟩ := hloc₃.surj b
    obtain ⟨m₂, hm₂⟩ := hsurjU m₃
    let u : (Y.presheaf.stalk x)ˣ :=
      (IsLocalization.map_units (Y.presheaf.stalk x) s).unit
    refine ⟨(u⁻¹ : (Y.presheaf.stalk x)ˣ) • S.X₂.germₗ η m₂, ?_⟩
    rw [Units.smul_def, map_smul]
    have hgm : g (S.X₂.germₗ η m₂) = S.X₃.germₗ η m₃ := by
      rw [← hm₂, Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact stalkMapLinear_germ x S.g U hxU m₂
    have hms' : (u : Y.presheaf.stalk x) • b = S.X₃.germₗ η m₃ := hms
    rw [hgm, ← hms', smul_smul, Units.inv_mul, one_smul]
  have hker : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    ext y
    constructor
    · intro hy
      obtain ⟨⟨m₂, s⟩, hms⟩ := hloc₂.surj y
      have hgm : S.X₃.germₗ η (S.g.app U m₂) = 0 := by
        have h1 : g (S.X₂.germₗ η m₂) = S.X₃.germₗ η (S.g.app U m₂) := by
          rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
          exact stalkMapLinear_germ x S.g U hxU m₂
        rw [← h1, ← hms]
        change g (algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1 • y) = 0
        rw [map_smul, hy, smul_zero]
      obtain ⟨c, hc⟩ := hloc₃.exists_of_eq (x₁ := S.g.app U m₂) (x₂ := 0) (by
        simpa [map_zero] using hgm)
      have hcg : ((Scheme.Modules.sectionsFunctor U).map S.g).hom (c.1 • m₂) = 0 := by
        change S.g.app U (c.1 • m₂) = 0
        rw [Scheme.Modules.Hom.app_smul]
        simpa [Submonoid.smul_def] using hc
      obtain ⟨m₁, hm₁⟩ := (hexU (c.1 • m₂)).mp hcg
      let u : (Y.presheaf.stalk x)ˣ :=
        (IsLocalization.map_units (Y.presheaf.stalk x) (c * s)).unit
      refine ⟨(u⁻¹ : (Y.presheaf.stalk x)ˣ) • S.X₁.germₗ η m₁, ?_⟩
      rw [Units.smul_def, map_smul]
      have hfm : f (S.X₁.germₗ η m₁) = S.X₂.germₗ η (c.1 • m₂) := by
        rw [← hm₁, Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact stalkMapLinear_germ x S.f U hxU m₁
      have hms' : (algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1) • y =
          S.X₂.germₗ η m₂ := hms
      rw [hfm, map_smul]
      change (↑u⁻¹ : Y.presheaf.stalk x) •
          ((algebraMap Γ(Y, U) (Y.presheaf.stalk x) c.1) • S.X₂.germₗ η m₂) = y
      have hu : algebraMap Γ(Y, U) (Y.presheaf.stalk x) c.1 *
          algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1 = (u : Y.presheaf.stalk x) := by
        rw [← map_mul]; rfl
      rw [← hms', smul_smul, smul_smul, mul_assoc, hu, Units.inv_mul, one_smul]
    · rintro ⟨z, rfl⟩
      change (g.comp f) z = 0
      rw [stalkMapLinear_comp, S.zero]
      obtain ⟨V, hxV, m₁, rfl⟩ := S.X₁.presheaf.exists_germ_eq z
      rw [stalkMapLinear_germ]
      simp [map_zero]
  exact ⟨hf_inj, hg_surj, hker⟩

private lemma stalk_length_toNat_add_of_shortExact {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent] {x : Y} (hx : IsMax x) :
    (Module.length (Y.presheaf.stalk x) (S.X₂.presheaf.stalk x)).toNat =
      (Module.length (Y.presheaf.stalk x) (S.X₁.presheaf.stalk x)).toNat +
        (Module.length (Y.presheaf.stalk x) (S.X₃.presheaf.stalk x)).toNat := by
  have hcoht : Order.coheight x = 0 := Order.coheight_eq_zero.mpr hx
  have _ : IsArtinianRing (Y.presheaf.stalk x) :=
    Scheme.isArtinianRing_stalk_of_coheight_eq_zero hcoht
  have _ : Module.Finite (Y.presheaf.stalk x) (S.X₁.presheaf.stalk x) :=
    finite_stalk_of_isCoherent S.X₁ x
  have _ : Module.Finite (Y.presheaf.stalk x) (S.X₂.presheaf.stalk x) :=
    finite_stalk_of_isCoherent S.X₂ x
  have _ : Module.Finite (Y.presheaf.stalk x) (S.X₃.presheaf.stalk x) :=
    finite_stalk_of_isCoherent S.X₃ x
  have hfin₁ : Module.length (Y.presheaf.stalk x) (S.X₁.presheaf.stalk x) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  have hfin₃ : Module.length (Y.presheaf.stalk x) (S.X₃.presheaf.stalk x) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  obtain ⟨hf_inj, hg_surj, hex⟩ := stalk_shortExact_linear hS x
  have hlen := Module.length_eq_add_of_exact (stalkMapLinear x S.f) (stalkMapLinear x S.g)
    hf_inj hg_surj hex
  rw [hlen, ENat.toNat_add hfin₁ hfin₃]

private lemma stalk_length_toNat_eq_zero_of_isZero {Y : Scheme.{u}} {F : Y.Modules}
    (hF : IsZero F) (x : Y) :
    (Module.length (Y.presheaf.stalk x) (F.presheaf.stalk x)).toNat = 0 := by
  have hFp : IsZero F.presheaf := (Scheme.Modules.toPresheaf Y).map_isZero hF
  have _ : Subsingleton (F.presheaf.stalk x) :=
    AddCommGrpCat.subsingleton_of_isZero
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_isZero hFp)
  simp

private lemma stalk_length_toNat_pushforward_eq_genericRank {Y Z : Scheme.{u}} [IsIntegral Z]
    (iZ : Z ⟶ Y) [IsClosedImmersion iZ] (G : Z.Modules) [G.IsCoherent] :
    (Module.length (Y.presheaf.stalk (iZ (genericPoint Z)))
      (((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk (iZ (genericPoint Z)))).toNat =
      genericRank G := by
  let η : Z := genericPoint Z
  let e : ((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk (iZ η) ≅ G.presheaf.stalk η :=
    @asIso _ _ _ _
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} iZ.base G.presheaf η)
      (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        AddCommGrpCat.{u} iZ.isClosedEmbedding.isInducing G.presheaf η)
  let σ : Y.presheaf.stalk (iZ η) →+* Z.functionField :=
    { toFun := (iZ.stalkMap η).hom
      map_zero' := (iZ.stalkMap η).hom.map_zero
      map_one' := (iZ.stalkMap η).hom.map_one
      map_add' := (iZ.stalkMap η).hom.map_add
      map_mul' := (iZ.stalkMap η).hom.map_mul }
  have _ : RingHomSurjective σ :=
    ⟨(inferInstance : SurjectiveOnStalks iZ).stalkMap_surjective η⟩
  have hsmul : ∀ (r : Y.presheaf.stalk (iZ η))
      (m : ((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk (iZ η)),
      e.hom.hom (r • m) = σ r • e.hom.hom m := by
    intro r m
    obtain ⟨U, hU, r₀, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hV, m₀, rfl⟩ := ((Scheme.Modules.pushforward iZ).obj G).presheaf.exists_germ_eq m
    let W : Y.Opens := U ⊓ V
    have hW : iZ η ∈ W := ⟨hU, hV⟩
    have hηW : η ∈ iZ ⁻¹ᵁ W := hW
    let iU : W ⟶ U := homOfLE inf_le_left
    let iV : W ⟶ V := homOfLE inf_le_right
    rw [← Y.presheaf.germ_res_apply iU (iZ η) hW r₀,
      ← ((Scheme.Modules.pushforward iZ).obj G).presheaf.germ_res_apply iV (iZ η) hW m₀,
      ← ((Scheme.Modules.pushforward iZ).obj G).germ_smul (iZ η) W hW]
    have hpush : ∀ s : Γ((Scheme.Modules.pushforward iZ).obj G, W),
        e.hom.hom (((Scheme.Modules.pushforward iZ).obj G).presheaf.germ W (iZ η) hW s) =
          G.presheaf.germ (iZ ⁻¹ᵁ W) η hηW s := fun s ↦
      ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} iZ.base G.presheaf W η hW) s
    have hact : (Y.presheaf.map iU.op r₀ •
        ((Scheme.Modules.pushforward iZ).obj G).presheaf.map iV.op m₀ :
          Γ((Scheme.Modules.pushforward iZ).obj G, W)) =
        iZ.app W (Y.presheaf.map iU.op r₀) •
          show Γ(G, iZ ⁻¹ᵁ W) from
            ((Scheme.Modules.pushforward iZ).obj G).presheaf.map iV.op m₀ := rfl
    rw [hpush, hact, G.germ_smul η (iZ ⁻¹ᵁ W) hηW, hpush]
    congr 1
    exact (Scheme.Hom.germ_stalkMap_apply iZ W η hW (Y.presheaf.map iU.op r₀)).symm
  let lmap : ((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk (iZ η) →ₛₗ[σ]
      G.presheaf.stalk (genericPoint Z) :=
    { toFun := e.hom.hom
      map_add' := e.hom.hom.map_add
      map_smul' := hsmul }
  have hbij : Function.Bijective lmap := ConcreteCategory.bijective_of_isIso e.hom
  let _ : Module.Finite Z.functionField (G.presheaf.stalk (genericPoint Z)) :=
    finite_stalk_of_isCoherent G (genericPoint Z)
  rw [LinearMap.length_eq_of_bijective lmap hbij, Module.length_eq_finrank]
  simp [genericRank_def]

end ClosedSubschemeAndStalks

section SnapperSheafSpecialDecomposition

/-- Finset of maximal points (coheight zero) of a Noetherian scheme `Y`. -/
noncomputable def maxPointFinset (Y : Scheme.{u}) [NoetherianSpace Y] : Finset Y :=
  (Scheme.finite_coheight_eq_zero_of_noetherianSpace Y).toFinset

@[simp]
lemma mem_maxPointFinset_iff {Y : Scheme.{u}} [NoetherianSpace Y] {x : Y} :
    x ∈ maxPointFinset Y ↔ IsMax x := by
  rw [maxPointFinset, Set.Finite.mem_toFinset]
  exact Order.coheight_eq_zero

/-- Top Snapper intersection of `Ls` pulled back to the reduced closed subscheme `closure {ξ}`. -/
@[expose]
noncomputable def closedSubschemePtSnapper (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (ξ : Y) (d : ℕ) (Ls : Fin d → InvertibleSheaf Y) : ℤ :=
  let _ : (closedSubschemePt Y ξ).Over (Spec (.of k)) :=
    ⟨closedSubschemePtι Y ξ ≫ (Y ↘ Spec (.of k))⟩
  snapperIntersection k d
    (fun j ↦ (InvertibleSheaf.pullback (closedSubschemePtι Y ξ)).obj (Ls j))

@[simp]
lemma closedSubschemePtSnapper_def (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (ξ : Y) (d : ℕ) (Ls : Fin d → InvertibleSheaf Y) :
    closedSubschemePtSnapper k ξ d Ls =
      (let _ : (closedSubschemePt Y ξ).Over (Spec (.of k)) :=
        ⟨closedSubschemePtι Y ξ ≫ (Y ↘ Spec (.of k))⟩
      snapperIntersection k d
        (fun j ↦ (InvertibleSheaf.pullback (closedSubschemePtι Y ξ)).obj (Ls j))) := rfl

private lemma subsingleton_stalk_pushforward_notMem_range {Z Y : Scheme.{u}}
    (iZ : Z ⟶ Y) [IsClosedImmersion iZ] (G : Z.Modules) {y : Y} (hy : y ∉ Set.range iZ) :
    Subsingleton (((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk y) := by
  refine @AddCommGrpCat.subsingleton_of_isZero _ ?_
  change IsZero (TopCat.Presheaf.stalk
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} iZ.base).obj
      ⟨G.presheaf, G.isSheaf⟩).obj y)
  refine TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range iZ.base
    ⟨G.presheaf, G.isSheaf⟩ ?_
  simpa [iZ.isClosedEmbedding.isClosed_range.closure_eq] using hy

lemma snapperSheaf_eq_sum_stalk_length (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] [NoetherianSpace Y]
    {d : ℕ} (hm : topologicalKrullDim Y ≤ (d : WithBot ℕ∞))
    (Z : Closeds Y) (F : Y.Modules) [F.IsCoherent] (hF : IsSupportedOn F Z)
    (Ls : Fin d → InvertibleSheaf Y) :
    snapperSheaf k d d F Ls =
      ∑ ξ ∈ maxPointFinset Y,
        ((Module.length (Y.presheaf.stalk ξ) (F.presheaf.stalk ξ)).toNat : ℤ) *
          closedSubschemePtSnapper k ξ d Ls := by
  classical
  have _ : IsNoetherian Y := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  revert F
  refine WellFoundedLT.induction
    (motive := fun Z : Closeds Y ↦
      ∀ (F : Y.Modules) [F.IsCoherent], IsSupportedOn F Z →
        snapperSheaf k d d F Ls =
          ∑ ξ ∈ maxPointFinset Y,
            ((Module.length (Y.presheaf.stalk ξ) (F.presheaf.stalk ξ)).toNat : ℤ) *
              closedSubschemePtSnapper k ξ d Ls)
    Z (fun Z ih F _ hF ↦ ?_)
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  let Z_red := (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
  let _ : Z_red.Over (Spec (.of k)) := ⟨iZ ≫ (Y ↘ Spec (.of k))⟩
  have _ : iZ.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsLocallyNoetherian Z_red := LocallyOfFiniteType.isLocallyNoetherian iZ
  have _ : IsProper (Z_red ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (iZ ≫ (Y ↘ Spec (.of k))))
  suffices hred : ∀ (G : Z_red.Modules) [G.IsCoherent],
      snapperSheaf k d d ((Scheme.Modules.pushforward iZ).obj G) Ls =
        ∑ ξ ∈ maxPointFinset Y,
          ((Module.length (Y.presheaf.stalk ξ)
            (((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk ξ)).toNat : ℤ) *
            closedSubschemePtSnapper k ξ d Ls by
    obtain ⟨N, hN⟩ := exists_iterUnitKer_isZero_of_isSupportedOn F Z hF
    have hback : ∀ r : ℕ, r ≤ N →
        snapperSheaf k d d (iterUnitKer iZ F (N - r)) Ls =
          ∑ ξ ∈ maxPointFinset Y,
            ((Module.length (Y.presheaf.stalk ξ)
              ((iterUnitKer iZ F (N - r)).presheaf.stalk ξ)).toNat : ℤ) *
              closedSubschemePtSnapper k ξ d Ls := by
      intro r
      induction r with
      | zero =>
        intro _
        rw [Nat.sub_zero, snapperSheaf_isZero k d d hN Ls]
        symm
        refine Finset.sum_eq_zero fun ξ _ ↦ ?_
        rw [stalk_length_toNat_eq_zero_of_isZero hN ξ, Nat.cast_zero, zero_mul]
      | succ r ihr =>
        intro hr
        have hstep : N - (r + 1) + 1 = N - r := by omega
        have _ : (iterUnitKer iZ F (N - (r + 1))).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (r + 1))
        have _ : ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (r + 1)))).IsCoherent :=
          Scheme.Modules.instIsCoherentPullbackObj iZ _
        have _ : ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (r + 1))))).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        have _ : (iterUnitKer iZ F (N - (r + 1) + 1)).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (r + 1) + 1)
        have _ : (kernel ((Scheme.Modules.pullbackPushforwardAdjunction iZ).unit.app
            (iterUnitKer iZ F (N - (r + 1))))).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (r + 1) + 1)
        have _ : ((𝟭 Y.Modules).obj (iterUnitKer iZ F (N - (r + 1)))).IsCoherent := ‹_›
        have _ : ((Scheme.Modules.pullback iZ ⋙ Scheme.Modules.pushforward iZ).obj
            (iterUnitKer iZ F (N - (r + 1)))).IsCoherent := ‹_›
        have hS := shortExact_iterUnitKer iZ F (N - (r + 1))
        have hadd := snapperSheaf_eq_add_of_shortExact k hm d hS Ls
        have ih_prev := ihr (by omega)
        rw [← hstep] at ih_prev
        have hQ := hred ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (r + 1))))
        change snapperSheaf k d d (iterUnitKer iZ F (N - (r + 1))) Ls =
          snapperSheaf k d d (iterUnitKer iZ F (N - (r + 1) + 1)) Ls +
          snapperSheaf k d d ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (r + 1))))) Ls at hadd
        rw [hadd, ih_prev, hQ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
        have hlen := congrArg (Nat.cast (R := ℤ))
          (stalk_length_toNat_add_of_shortExact hS (mem_maxPointFinset_iff.mp hξ))
        push_cast at hlen
        have hlen' : ((Module.length (Y.presheaf.stalk ξ)
            ((iterUnitKer iZ F (N - (r + 1))).presheaf.stalk ξ)).toNat : ℤ) =
          ((Module.length (Y.presheaf.stalk ξ)
            ((iterUnitKer iZ F (N - (r + 1) + 1)).presheaf.stalk ξ)).toNat : ℤ) +
          ((Module.length (Y.presheaf.stalk ξ)
            (((Scheme.Modules.pushforward iZ).obj ((Scheme.Modules.pullback iZ).obj
              (iterUnitKer iZ F (N - (r + 1))))).presheaf.stalk ξ)).toNat : ℤ) := hlen
        rw [hlen']
        ring
    have h0 := hback N le_rfl
    rwa [Nat.sub_self, iterUnitKer_zero] at h0
  intro G hG
  have hiZ_mem (z : Z_red) : iZ z ∈ (Z : Set Y) := by
    rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  have hiZ_range : Set.range iZ = (Z : Set Y) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  by_cases hZne : (Z : Set Y).Nonempty
  · by_cases hZirr : IsIrreducible (Z : Set Y)
    · have _ : IsIntegral Z_red :=
        Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZirr
      let ξ₀ : Y := iZ (genericPoint Z_red)
      have hZ_cl : closure ({ξ₀} : Set Y) = (Z : Set Y) := by
        have h1 : closure ({genericPoint Z_red} : Set Z_red) = Set.univ := genericPoint_spec Z_red
        have h2 : iZ.base '' Set.univ = (Z : Set Y) := by
          rw [Set.image_univ]; exact hiZ_range
        calc closure ({ξ₀} : Set Y)
            = closure (iZ.base '' {genericPoint Z_red}) := by rw [Set.image_singleton]
          _ = iZ.base '' closure ({genericPoint Z_red} : Set Z_red) :=
              iZ.isClosedEmbedding.closure_image_eq _
          _ = (Z : Set Y) := by rw [h1]; exact h2
      by_cases hmax : IsMax ξ₀
      · have hξ₀_mem : ξ₀ ∈ maxPointFinset Y := mem_maxPointFinset_iff.mpr hmax
        have hterm_zero : ∀ ξ ∈ maxPointFinset Y, ξ ≠ ξ₀ →
            ((Module.length (Y.presheaf.stalk ξ)
              (((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk ξ)).toNat : ℤ) *
              closedSubschemePtSnapper k ξ d Ls = 0 := by
          intro ξ hξ hne
          have hnot_mem : ξ ∉ Set.range iZ := by
            rw [hiZ_range, ← hZ_cl]
            intro hmem
            have hle : ξ ≤ ξ₀ := specializes_iff_mem_closure.mpr hmem
            have hge : ξ₀ ≤ ξ := mem_maxPointFinset_iff.mp hξ hle
            exact hne ((Scheme.le_iff_specializes.mp hle).antisymm
              (Scheme.le_iff_specializes.mp hge)).eq.symm
          have _ : Subsingleton (((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk ξ) :=
            subsingleton_stalk_pushforward_notMem_range iZ G hnot_mem
          simp
        rw [Finset.sum_eq_single ξ₀ hterm_zero (fun habs ↦ absurd hξ₀_mem habs)]
        have _ : ((Scheme.Modules.pushforward iZ).obj G).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ G
        rw [snapperSheaf_pushforward_of_isClosedImmersion k iZ d d G Ls]
        rw [stalk_length_toNat_pushforward_eq_genericRank iZ G]
        have _ : LocallyOfFiniteType (Z_red ↘ Spec (.of k)) := by
          rw [← HomIsOver.comp_over (f := iZ) (S := Spec (.of k))]
          infer_instance
        have _ : IsNoetherian Z_red :=
          TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (Z_red ↘ Spec (.of k))
        have _ : NoetherianSpace Z_red := inferInstance
        have hdimZ_le : topologicalKrullDim Z_red ≤ (d : WithBot ℕ∞) :=
          iZ.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hm
        have hdimZ_val : Z_red.varietyDim k ≤ d := by
          rw [Scheme.topologicalKrullDim_eq_varietyDim k] at hdimZ_le
          exact_mod_cast hdimZ_le
        let _ : (closedSubschemePt Y ξ₀).Over (Spec (.of k)) :=
          ⟨closedSubschemePtι Y ξ₀ ≫ (Y ↘ Spec (.of k))⟩
        have _ : IsIntegral (closedSubschemePt Y ξ₀) := isIntegral_closedSubschemePt Y ξ₀
        have _ : IsClosedImmersion (closedSubschemePtι Y ξ₀) :=
          isClosedImmersion_closedSubschemePtι Y ξ₀
        have _ : IsProper (Z_red ↘ Spec (.of k)) := by
          rw [← HomIsOver.comp_over (f := iZ) (S := Spec (.of k))]
          infer_instance
        have _ : IsProper ((closedSubschemePt Y ξ₀) ↘ Spec (.of k)) :=
          inferInstanceAs (IsProper (closedSubschemePtι Y ξ₀ ≫ (Y ↘ Spec (.of k))))
        rcases lt_or_eq_of_le hdimZ_val with hlt | heq
        · have htop_lt : topologicalKrullDim ((⊤ : Closeds Z_red) : Set Z_red) <
              (d : WithBot ℕ∞) := by
            refine lt_of_le_of_lt (topologicalKrullDim_subspace_le Z_red _) ?_
            rw [Scheme.topologicalKrullDim_eq_varietyDim k]
            exact_mod_cast hlt
          obtain ⟨e, he⟩ := iso_of_isClosedImmersion_genericPoint_eq
            iZ (closedSubschemePtι Y ξ₀) (closedSubschemePtι_genericPoint Y ξ₀).symm
          have _ : e.hom.IsOver (Spec (.of k)) := ⟨by
            change (e.hom ≫ closedSubschemePtι Y ξ₀) ≫ (Y ↘ Spec (.of k)) = _
            rw [he]; exact HomIsOver.comp_over⟩
          have hdim_cl_lt : (closedSubschemePt Y ξ₀).varietyDim k < d := by
            rw [← Scheme.varietyDim_eq_of_iso k e]; exact hlt
          rw [snapperSheaf_eq_zero_of_isSupportedOn k hdimZ_le ⊤ htop_lt G
            (isSupportedOn_top G) _, closedSubschemePtSnapper,
            snapperIntersection_eq_zero_of_varietyDim_lt k hdim_cl_lt, mul_zero]
        · have hpb_eq : snapperIntersection k d
              (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)) =
              closedSubschemePtSnapper k ξ₀ d Ls :=
            snapperIntersection_pullback_eq_of_genericPoint_eq k iZ (closedSubschemePtι Y ξ₀)
              (fun e he ↦ by
                rw [← HomIsOver.comp_over (f := closedSubschemePtι Y ξ₀), ← Category.assoc, he,
                  HomIsOver.comp_over])
              (closedSubschemePtι_genericPoint Y ξ₀).symm Ls
          rw [snapperSheaf_cutoff_eq k hdimZ_le
            (by rw [Scheme.topologicalKrullDim_eq_varietyDim k, heq]) d G _,
            snapperSheaf_eq_genericRank_mul k hdimZ_le heq G _,
            snapperSheaf_unit_eq_snapperIntersection, hpb_eq]
      · have hex_gt : ∃ w : Y, ξ₀ ≤ w ∧ ¬ w ≤ ξ₀ := by
          unfold IsMax at hmax
          push Not at hmax
          exact hmax
        obtain ⟨w, hle_w, hnot_le⟩ := hex_gt
        have hsub_cl : closure ({ξ₀} : Set Y) ⊂ closure ({w} : Set Y) := by
          refine ⟨specializes_iff_closure_subset.mp hle_w, fun hrev ↦ hnot_le ?_⟩
          exact specializes_iff_closure_subset.mpr hrev
        have hdim_cl_lt : topologicalKrullDim (Z : Set Y) < (d : WithBot ℕ∞) := by
          rw [← hZ_cl]
          have hleY : topologicalKrullDim (closure ({w} : Set Y)) ≤ topologicalKrullDim Y :=
            topologicalKrullDim_subspace_le Y _
          have hne_top : topologicalKrullDim (closure ({w} : Set Y)) ≠ ⊤ := fun htop ↦ by
            have hle_d := hleY.trans hm
            rw [htop, top_le_iff] at hle_d
            exact ENat.natCast_ne_top _ (WithBot.coe_inj.mp hle_d)
          have hlt := IsIrreducible.topologicalKrullDim_lt isIrreducible_singleton.closure
            isClosed_closure hsub_cl hne_top
          exact lt_of_lt_of_le hlt (hleY.trans hm)
        have _ : ((Scheme.Modules.pushforward iZ).obj G).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ G
        have hsupp : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj G) Z :=
          isSupportedOn_pushforward_of_isClosedImmersion iZ G Z hiZ_range.le
        rw [snapperSheaf_eq_zero_of_isSupportedOn k hm Z hdim_cl_lt _ hsupp Ls]
        symm
        refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
        have hnot_mem : ξ ∉ Set.range iZ := by
          rw [hiZ_range, ← hZ_cl]
          intro hmem
          have hle_ξ : ξ ≤ ξ₀ := specializes_iff_mem_closure.mpr hmem
          exact hnot_le ((mem_maxPointFinset_iff.mp hξ (hle_ξ.trans hle_w)).trans hle_ξ)
        have _ : Subsingleton (((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk ξ) :=
          subsingleton_stalk_pushforward_notMem_range iZ G hnot_mem
        simp
    · have hnotpre : ¬ IsPreirreducible (Z : Set Y) := fun hp ↦ hZirr ⟨hZne, hp⟩
      unfold IsPreirreducible at hnotpre
      push Not at hnotpre
      obtain ⟨u, v, hu, hv_open, hZu, hZv, huv⟩ := hnotpre
      let Z₁ : Closeds Y := ⟨(Z : Set Y) \ u, Z.isClosed.sdiff hu⟩
      let Z₂ : Closeds Y := ⟨(Z : Set Y) \ v, Z.isClosed.sdiff hv_open⟩
      have hZ₁_lt : Z₁ < Z := by
        refine lt_of_le_of_ne Set.sdiff_subset fun heq ↦ ?_
        obtain ⟨x, hxZ, hxu⟩ := hZu
        exact ((by rw [heq]; exact hxZ : x ∈ (Z₁ : Set Y))).2 hxu
      have hZ₂_lt : Z₂ < Z := by
        refine lt_of_le_of_ne Set.sdiff_subset fun heq ↦ ?_
        obtain ⟨x, hxZ, hxv⟩ := hZv
        exact ((by rw [heq]; exact hxZ : x ∈ (Z₂ : Set Y))).2 hxv
      let W₁ : Closeds Z_red := ⟨iZ ⁻¹' (Z₁ : Set Y), Z₁.isClosed.preimage iZ.continuous⟩
      let W₂ : Closeds Z_red := ⟨iZ ⁻¹' (Z₂ : Set Y), Z₂.isClosed.preimage iZ.continuous⟩
      have hW_union : W₁ ⊔ W₂ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        have hzZ : iZ z ∈ (Z : Set Y) := hiZ_mem z
        by_cases hzu : iZ z ∈ u
        · right
          refine ⟨hzZ, fun hzv ↦ ?_⟩
          exact Set.notMem_empty (iZ z) (huv ▸ ⟨hzZ, hzu, hzv⟩)
        · left; exact ⟨hzZ, hzu⟩
      let i₁ := (Scheme.IdealSheafData.vanishingIdeal W₁).subschemeι
      let η₁ := (Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app G
      have _ : Epi η₁ := epi_unit_app_of_isClosedImmersion i₁ G
      let S₁ : ShortComplex Z_red.Modules :=
        ShortComplex.mk (kernel.ι η₁) η₁ (kernel.condition η₁)
      have hS₁ : S₁.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel η₁) inferInstance inferInstance
      have _ : IsLocallyNoetherian (Scheme.IdealSheafData.vanishingIdeal W₁).subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian i₁
      have _ : ((Scheme.Modules.pullback i₁).obj G).IsCoherent :=
        Scheme.Modules.instIsCoherentPullbackObj i₁ G
      have _ : ((Scheme.Modules.pullback i₁ ⋙ Scheme.Modules.pushforward i₁).obj G).IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite i₁ _
      have _ : ((𝟭 Z_red.Modules).obj G).IsCoherent := hG
      have _ : (kernel η₁).IsCoherent := Scheme.Modules.instIsCoherentKernel η₁
      have _ : S₁.X₁.IsCoherent := ‹_›
      have _ : S₁.X₂.IsCoherent := hG
      have _ : S₁.X₃.IsCoherent := ‹_›
      have _ : IsAffineHom iZ := inferInstance
      have hpush_exact : (S₁.map (Scheme.Modules.pushforward iZ)).ShortExact :=
        iZ.shortExact_pushforward_of_isAffineHom hS₁
      have _ : (S₁.map (Scheme.Modules.pushforward iZ)).X₁.IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
      have _ : (S₁.map (Scheme.Modules.pushforward iZ)).X₂.IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
      have _ : (S₁.map (Scheme.Modules.pushforward iZ)).X₃.IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
      have hK_Z₂ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) Z₂ :=
        isSupportedOn_pushforward_of_isSupportedOn iZ
          (isSupportedOn_kernel_unit_of_union hW_union G) (Set.image_preimage_subset _ _)
      have hQ_Z₁ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj
          ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))) Z₁ := by
        have hQ_W₁ : IsSupportedOn
            ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G)) W₁ :=
          isSupportedOn_pushforward_of_isClosedImmersion i₁ _ W₁ (by
            rw [Scheme.IdealSheafData.range_subschemeι,
              Scheme.IdealSheafData.coe_support_vanishingIdeal])
        exact isSupportedOn_pushforward_of_isSupportedOn iZ hQ_W₁ (Set.image_preimage_subset _ _)
      have ihK := ih Z₂ hZ₂_lt ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) hK_Z₂
      have ihQ := ih Z₁ hZ₁_lt ((Scheme.Modules.pushforward iZ).obj
        ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))) hQ_Z₁
      have hadd := snapperSheaf_eq_add_of_shortExact k hm d hpush_exact Ls
      change snapperSheaf k d d ((Scheme.Modules.pushforward iZ).obj G) Ls =
        snapperSheaf k d d ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) Ls +
        snapperSheaf k d d ((Scheme.Modules.pushforward iZ).obj
          ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))) Ls at hadd
      rw [hadd, ihK, ihQ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      have hlen := congrArg (Nat.cast (R := ℤ))
        (stalk_length_toNat_add_of_shortExact hpush_exact (mem_maxPointFinset_iff.mp hξ))
      push_cast at hlen
      have hlen' : ((Module.length (Y.presheaf.stalk ξ)
          (((Scheme.Modules.pushforward iZ).obj G).presheaf.stalk ξ)).toNat : ℤ) =
        ((Module.length (Y.presheaf.stalk ξ)
          (((Scheme.Modules.pushforward iZ).obj (kernel η₁)).presheaf.stalk ξ)).toNat : ℤ) +
        ((Module.length (Y.presheaf.stalk ξ)
          (((Scheme.Modules.pushforward iZ).obj ((Scheme.Modules.pushforward i₁).obj
            ((Scheme.Modules.pullback i₁).obj G))).presheaf.stalk ξ)).toNat : ℤ) := hlen
      rw [hlen']
      ring
  · have hemp : IsEmpty Z_red := ⟨fun z ↦ hZne ⟨iZ z, hiZ_mem z⟩⟩
    have hGzero : IsZero ((Scheme.Modules.pushforward iZ).obj G) :=
      isZero_of_forall_subsingleton_stalk_ss _ fun y ↦ by
        refine subsingleton_stalk_pushforward_notMem_range iZ G ?_
        rintro ⟨z, rfl⟩
        exact hemp.elim z
    rw [snapperSheaf_isZero k d d hGzero Ls]
    symm
    refine Finset.sum_eq_zero fun ξ _ ↦ ?_
    rw [stalk_length_toNat_eq_zero_of_isZero hGzero ξ, Nat.cast_zero, zero_mul]

end SnapperSheafSpecialDecomposition

section SpecialFiberProjective

private lemma length_localization_atPrime_quotient {A : Type u} [CommRing A]
    (J : Ideal A) (q : Ideal (A ⧸ J)) [q.IsPrime] :
    (Module.length (Localization.AtPrime q) (Localization.AtPrime q)).toNat =
      (Module.length (Localization.AtPrime (q.comap (Ideal.Quotient.mk J)))
        (Localization.AtPrime (q.comap (Ideal.Quotient.mk J)) ⧸
          J.map (algebraMap A (Localization.AtPrime (q.comap (Ideal.Quotient.mk J)))))).toNat := by
  let p : Ideal A := q.comap (Ideal.Quotient.mk J)
  let Lq := Localization.AtPrime q
  let Lp := Localization.AtPrime p
  let Jp : Ideal Lp := J.map (algebraMap A Lp)
  let Q := Lp ⧸ Jp
  have hf_unit : ∀ s : p.primeCompl, IsUnit ((algebraMap (A ⧸ J) Lq).comp
      (Ideal.Quotient.mk J) s.1) := fun s ↦ by
    apply IsLocalization.map_units Lq ⟨Ideal.Quotient.mk J s.1, show Ideal.Quotient.mk J s.1 ∈
      q.primeCompl from s.2⟩
  let f₀ : Lp →+* Lq :=
    IsLocalization.lift hf_unit
  have hf₀_kill : ∀ a ∈ Jp, f₀ a = 0 := by
    have hle : Jp ≤ RingHom.ker f₀ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    exact fun a ha ↦ RingHom.mem_ker.mp (hle ha)
  let f : Q →+* Lq := Ideal.Quotient.lift Jp f₀ hf₀_kill
  let h : (A ⧸ J) →+* Q :=
    Ideal.Quotient.lift J ((Ideal.Quotient.mk Jp).comp (algebraMap A Lp)) fun a ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha
  have hg_unit : ∀ s : q.primeCompl, IsUnit (h s.1) := fun s ↦ by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective s.1
    have hrp : r ∈ p.primeCompl := by
      intro hrp
      exact s.2 (by rwa [← hr])
    have hu : IsUnit (algebraMap A Lp r) := IsLocalization.map_units Lp ⟨r, hrp⟩
    rw [← hr]
    change IsUnit (Ideal.Quotient.mk Jp (algebraMap A Lp r))
    exact hu.map (Ideal.Quotient.mk Jp)
  let g : Lq →+* Q := IsLocalization.lift hg_unit
  have hgf : g.comp f = RingHom.id Q := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext p.primeCompl
    ext a
    change g (Ideal.Quotient.lift Jp f₀ hf₀_kill (Ideal.Quotient.mk Jp (algebraMap A Lp a))) =
      Ideal.Quotient.mk Jp (algebraMap A Lp a)
    rw [Ideal.Quotient.lift_mk]
    dsimp only [f₀, g]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq]
    rfl
  have hfg : f.comp g = RingHom.id Lq := by
    apply IsLocalization.ringHom_ext q.primeCompl
    apply Ideal.Quotient.ringHom_ext
    ext a
    change f (IsLocalization.lift hg_unit (algebraMap (A ⧸ J) Lq (Ideal.Quotient.mk J a))) =
      algebraMap (A ⧸ J) Lq (Ideal.Quotient.mk J a)
    rw [IsLocalization.lift_eq]
    dsimp only [h]
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]
    change Ideal.Quotient.lift Jp f₀ hf₀_kill (Ideal.Quotient.mk Jp (algebraMap A Lp a)) = _
    rw [Ideal.Quotient.lift_mk]
    dsimp only [f₀]
    rw [IsLocalization.lift_eq]
    rfl
  let e : Q ≃+* Lq := RingEquiv.ofRingHom f g hfg hgf
  let _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let lmap₁ : Q →ₛₗ[e.toRingHom] Lq :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun r x ↦ e.map_mul r x }
  have hbij₁ : Function.Bijective lmap₁ := e.bijective
  have hlen₁ : Module.length Q Q = Module.length Lq Lq :=
    LinearMap.length_eq_of_bijective lmap₁ hbij₁
  let _ : RingHomSurjective (Ideal.Quotient.mk Jp) := ⟨Ideal.Quotient.mk_surjective⟩
  let lmap₂ : Q →ₛₗ[Ideal.Quotient.mk Jp] Q :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hlen₂ : Module.length Lp Q = Module.length Q Q :=
    LinearMap.length_eq_of_bijective lmap₂ Function.bijective_id
  rw [← hlen₁, ← hlen₂]

lemma residue_map_pt_eq_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of (IsLocalRing.ResidueField R))) (z : Z) :
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) (f z) = IsLocalRing.closedPoint R := by
  apply PrimeSpectrum.ext
  ext r
  change IsLocalRing.residue R r ∈ (f z).asIdeal ↔ r ∈ IsLocalRing.maximalIdeal R
  have hbot : (f z).asIdeal = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (f z).isPrime.ne_top
  rw [hbot, Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]

lemma topologicalKrullDim_specialFiber_le (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 𝒳s : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳s (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (fst : 𝒳s ⟶ 𝒳)
    (hpb_s : IsPullback fst
      (𝒳s ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K))))) :
    topologicalKrullDim 𝒳s ≤ (X.varietyDim K : WithBot ℕ∞) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let snd : 𝒳s ⟶ Spec (.of κ) := 𝒳s ↘ Spec (.of κ)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  have _ : IsProper snd := MorphismProperty.of_isPullback hpb_s h𝒳.isProper_model
  have _ : LocallyOfFiniteType p𝒳 := inferInstance
  have _ : LocallyOfFiniteType snd := inferInstance
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst := MorphismProperty.of_isPullback hpb_s.flip ‹IsClosedImmersion iκ›
  have _ : IsSeparated fst := inferInstance
  change Order.krullDim (IrreducibleCloseds 𝒳s) ≤ (X.varietyDim K : WithBot ℕ∞)
  rw [Order.krullDim, iSup_le_iff]
  intro c
  let C : IrreducibleCloseds 𝒳s := c (Fin.last c.length)
  obtain ⟨z, hz⟩ := QuasiSober.sober C.isIrreducible C.isClosed
  have hcl_z : closure ({z} : Set 𝒳s) = (C : Set 𝒳s) := isGenericPoint_def.mp hz
  have hξ : p𝒳 (fst z) = IsLocalRing.closedPoint R := by
    have hcomm : p𝒳 (fst z) = iκ (snd z) :=
      congrArg (fun f : 𝒳s ⟶ Spec (.of R) ↦ f z) hpb_s.w
    rw [hcomm]
    exact residue_map_pt_eq_closedPoint snd z
  obtain ⟨V, _, _, ι, _, hpropV, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξ
  have hdimV : V.varietyDim κ ≤ X.varietyDim K := by
    have htr_le := trdeg_residueField_le_varietyDim_of_model K h𝒳 hξ
    exact_mod_cast le_trans (le_of_eq htrV) htr_le
  let ι' : V ⟶ 𝒳s := hpb_s.lift ι (V ↘ Spec (.of κ)) hfacV
  have hι'_fst : ι' ≫ fst = ι := hpb_s.lift_fst _ _ _
  have _ : IsClosedImmersion ι' := by
    have _ : IsClosedImmersion (ι' ≫ fst) := by rw [hι'_fst]; infer_instance
    exact IsClosedImmersion.of_comp ι' fst
  have hι'_gen : ι' (genericPoint V) = z := by
    apply fst.isClosedEmbedding.injective
    change (ι' ≫ fst) (genericPoint V) = fst z
    rw [hι'_fst, hgenV]
  have hι'_range : Set.range ι' = (C : Set 𝒳s) := by
    rw [← hcl_z]
    have hcl_gen : closure ({genericPoint V} : Set V) = Set.univ := genericPoint_spec V
    rw [← Set.image_univ, ← hcl_gen,
      ← ι'.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous ι'.continuous]
    simp [hι'_gen]
  let c' : LTSeries (IrreducibleCloseds V) :=
    { length := c.length
      toFun := fun i ↦
        have hne : ((c i : Set 𝒳s)).Nonempty := (c i).isIrreducible.nonempty
        have hsub : (c i : Set 𝒳s) ⊆ Set.range ι' := by
          rw [hι'_range]
          exact c.monotone (Fin.le_last i)
        let v := (hsub hne.some_mem).choose
        have hv_mem : ι' v ∈ (c i : Set 𝒳s) := by
          have hv_eq : ι' v = hne.some := (hsub hne.some_mem).choose_spec
          rw [hv_eq]
          exact hne.some_mem
        ⟨ι' ⁻¹' (c i : Set 𝒳s),
          ⟨⟨v, hv_mem⟩, fun u v' hu hv huv₁ huv₂ ↦ by
            obtain ⟨U₁, hU₁, rfl⟩ := ι'.isClosedEmbedding.isInducing.isOpen_iff.mp hu
            obtain ⟨U₂, hU₂, rfl⟩ := ι'.isClosedEmbedding.isInducing.isOpen_iff.mp hv
            obtain ⟨w₁, hw₁, hw₁U⟩ := huv₁
            obtain ⟨w₂, hw₂, hw₂U⟩ := huv₂
            obtain ⟨y, hyc, hy₁, hy₂⟩ :=
              (c i).isIrreducible.isPreirreducible U₁ U₂ hU₁ hU₂
                ⟨ι' w₁, hw₁, hw₁U⟩ ⟨ι' w₂, hw₂, hw₂U⟩
            obtain ⟨w, rfl⟩ := hsub hyc
            exact ⟨w, hyc, hy₁, hy₂⟩⟩,
          (c i).isClosed.preimage ι'.continuous⟩
      step := fun i ↦ by
        have hlt := c.strictMono (Fin.castSucc_lt_succ (n := c.length) (i := i))
        change ι' ⁻¹' (c i.castSucc : Set 𝒳s) ⊂ ι' ⁻¹' (c i.succ : Set 𝒳s)
        refine ⟨Set.preimage_mono hlt.le, fun hrev ↦ hlt.not_ge ?_⟩
        intro x hx
        have hx_range : x ∈ Set.range ι' := by
          rw [hι'_range]
          exact c.monotone (Fin.le_last i.succ) hx
        obtain ⟨v, rfl⟩ := hx_range
        exact hrev hx }
  have hc'_le : (c'.length : WithBot ℕ∞) ≤ topologicalKrullDim V :=
    Order.LTSeries.length_le_krullDim c'
  rw [Scheme.topologicalKrullDim_eq_varietyDim κ] at hc'_le
  exact le_trans hc'_le (by exact_mod_cast hdimV)

lemma snapperIntersection_specialFiber_projective (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    {𝒳s : Scheme.{u}}
    [Scheme.Over 𝒳s (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    (fst : 𝒳s ⟶ 𝒳)
    (hpb_s : IsPullback fst
      (𝒳s ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K))))) :
    snapperIntersection K (X.varietyDim K) (fun i ↦ (InvertibleSheaf.pullback j).obj (ℒs i)) =
      snapperSheaf (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (X.varietyDim K) (X.varietyDim K) (𝟙_ 𝒳s.Modules)
        (fun i ↦ (InvertibleSheaf.pullback fst).obj (ℒs i)) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let snd : 𝒳s ⟶ Spec (.of κ) := 𝒳s ↘ Spec (.of κ)
  let d := X.varietyDim K
  have _ : Flat p𝒳 := h𝒳.flat_model
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  have _ : IsProper (X ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback h𝒳.isPullback h𝒳.isProper_model
  have _ : IsProper snd := MorphismProperty.of_isPullback hpb_s h𝒳.isProper_model
  have _ : LocallyOfFiniteType p𝒳 := inferInstance
  have _ : LocallyOfFiniteType snd := inferInstance
  have _ : IsNoetherian 𝒳s := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType snd
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have _ : NoetherianSpace 𝒳s := inferInstance
  have _ : NoetherianSpace X := inferInstance
  have hmX : topologicalKrullDim X ≤ d := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim K]
  have hm𝒳s : topologicalKrullDim 𝒳s ≤ d :=
    topologicalKrullDim_specialFiber_le K h𝒳 fst hpb_s
  have hpb_X : IsPullback j (X ↘ Spec (.of K)) p𝒳
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := h𝒳.isPullback
  rw [← snapperSheaf_unit_eq_snapperIntersection, snapperSheaf_def, snapperSheaf_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (∏ i ∈ S, (LineBundleClass.mk (ℒs i))⁻¹)
  have hprod_eq : ∀ {W : Scheme.{u}} (g : W ⟶ 𝒳),
      (∏ i ∈ S, (LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (ℒs i)))⁻¹) =
        LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) := fun g ↦ by
    have h1 : LineBundleClass.pullbackHom g (LineBundleClass.mk L) =
        LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) := by
      rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
    rw [← h1, hL, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_inv, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
  rw [hprod_eq j, hprod_eq fst, eulerCharTensorClass_mk, eulerCharTensorClass_mk]
  congr 1
  change Scheme.Modules.eulerCharBelow K X
      ((Scheme.Modules.pullback j).obj L.obj ⊗ 𝟙_ X.Modules) (d + 1) =
    Scheme.Modules.eulerCharBelow κ 𝒳s
      ((Scheme.Modules.pullback fst).obj L.obj ⊗ 𝟙_ 𝒳s.Modules) (d + 1)
  rw [Scheme.Modules.eulerCharBelow_congr K (ρ_ ((Scheme.Modules.pullback j).obj L.obj)) (d + 1),
    Scheme.Modules.eulerCharBelow_congr κ (ρ_ ((Scheme.Modules.pullback fst).obj L.obj)) (d + 1)]
  exact FlatEuler.eulerCharBelow_baseChange_eq L K hpb_X κ hpb_s hmX hm𝒳s

private lemma germ_stalkCongr_eq {X : Scheme.{u}} {U : X.Opens} {x y : X} (h : x = y)
    (hx : x ∈ U) (hy : y ∈ U) (s : Γ(X, U)) :
    (X.presheaf.stalkCongr (.of_eq h)).hom (X.presheaf.germ U x hx s) =
      X.presheaf.germ U y hy s := by
  subst h
  simp

private lemma germ_top_stalkMap_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (s : Γ(Y, ⊤)) :
    f.stalkMap x (Y.presheaf.germ ⊤ (f x) trivial s) =
      X.presheaf.germ ⊤ x trivial (f.appTop s) :=
  ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap f ⊤ x trivial) s

private noncomputable def stalkIsoOfSchemeIso {Y₁ Y₂ : Scheme.{u}} (e : Y₁ ≅ Y₂) (x : Y₁) :
    Y₂.presheaf.stalk (e.hom x) ≅ Y₁.presheaf.stalk x where
  hom := e.hom.stalkMap x
  inv := (Y₁.presheaf.stalkCongr (.of_eq (by
    change x = (e.hom ≫ e.inv) x
    simp))).hom ≫ e.inv.stalkMap (e.hom x)
  hom_inv_id := by
    have hx : x = e.inv (e.hom x) := by change x = (e.hom ≫ e.inv) x; simp
    have hpt := Scheme.Hom.stalkMap_congr_point e.hom x (e.inv (e.hom x)) hx
    rw [← Category.assoc, hpt, Category.assoc, Scheme.Hom.stalkMap_hom_inv]
    simp only [TopCat.Presheaf.stalkCongr_hom]
    exact (Y₂.presheaf.stalkSpecializes_comp _ _).trans (Y₂.presheaf.stalkSpecializes_refl _)
  inv_hom_id := by
    rw [Category.assoc, Scheme.Hom.stalkMap_inv_hom]
    simp only [TopCat.Presheaf.stalkCongr_hom]
    exact (Y₁.presheaf.stalkSpecializes_comp _ _).trans (Y₁.presheaf.stalkSpecializes_refl _)

lemma length_stalk_specialFiber_eq_fiberMultiplicity {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))]
    {z : (pullback (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme.{u})}
    (hmax : Maximal (fun w : 𝒳 ↦
      (𝒳 ↘ Spec (.of R)) w = IsLocalRing.closedPoint R)
      (pullback.fst (𝒳 ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) z)) :
    let iκ : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let 𝒳s : Scheme.{u} := pullback (𝒳 ↘ Spec (.of R)) iκ
    (Module.length (𝒳s.presheaf.stalk z) (𝒳s.presheaf.stalk z)).toNat =
      (𝒳 ↘ Spec (.of R)).fiberMultiplicity (pullback.fst (𝒳 ↘ Spec (.of R)) iκ z) := by
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let 𝒳s : Scheme.{u} := pullback p𝒳 iκ
  let fst : 𝒳s ⟶ 𝒳 := pullback.fst p𝒳 iκ
  let snd : 𝒳s ⟶ Spec (.of κ) := pullback.snd p𝒳 iκ
  let ξ : 𝒳 := fst z
  have hξ_s : p𝒳 ξ = IsLocalRing.closedPoint R := by
    have hw := congrArg (fun f : 𝒳s ⟶ Spec (.of R) ↦ f z) (IsPullback.of_hasPullback p𝒳 iκ).w
    change p𝒳 ξ = iκ (snd z) at hw
    rw [hw]
    exact residue_map_pt_eq_closedPoint snd z
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hξU, -⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ξ) isOpen_univ
  let U : 𝒳.Opens := U₀
  let W := U.toScheme
  have _ : IsAffine W := hU
  let A := Γ(W, ⊤)
  let eW : W ≅ Spec (.of A) := W.isoSpec
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (eW.inv ≫ U.ι ≫ p𝒳)
  let _ : Algebra R A := φ.hom.toAlgebra
  have heW_over : U.ι ≫ p𝒳 = eW.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [← Iso.inv_comp_eq, ← hφ]
    rfl
  let J : Ideal A := Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)
  have hpb_U : IsPullback (fst ∣_ U) ((fst ⁻¹ᵁ U).ι ≫ snd) (U.ι ≫ p𝒳) iκ :=
    (isPullback_morphismRestrict fst U).paste_vert (IsPullback.of_hasPullback p𝒳 iκ)
  have hpb_Spec : IsPullback ((fst ∣_ U) ≫ eW.hom) ((fst ⁻¹ᵁ U).ι ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) iκ := by
    refine hpb_U.of_iso (Iso.refl _) eW (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;>
      simp [heW_over]
  let eS : (fst ⁻¹ᵁ U).toScheme ≅ Spec (.of (A ⧸ J)) :=
    hpb_Spec.isoIsPullback _ _ (PaperLib.AlgebraicGeometry.isPullback_specSpecialFiberQuotient R A)
  have heS_hom : eS.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      (fst ∣_ U) ≫ eW.hom :=
    hpb_Spec.isoIsPullback_hom_fst _ _
      (PaperLib.AlgebraicGeometry.isPullback_specSpecialFiberQuotient R A)
  have hzU : z ∈ fst ⁻¹ᵁ U := hξU
  let z' : (fst ⁻¹ᵁ U).toScheme := ⟨z, hzU⟩
  let qPt : Spec (.of (A ⧸ J)) := eS.hom z'
  let pPt : Spec (.of A) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) qPt
  have _ : qPt.asIdeal.IsPrime := PrimeSpectrum.isPrime qPt
  have _ : pPt.asIdeal.IsPrime := PrimeSpectrum.isPrime pPt
  have hpPt_eq : pPt = eW.hom ⟨ξ, hξU⟩ := by
    change (eS.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) z' = _
    rw [heS_hom, Scheme.Hom.comp_apply]
    congr 1
    exact Subtype.ext (congrArg (fun f : (fst ⁻¹ᵁ U).toScheme ⟶ 𝒳 ↦ f z')
      (morphismRestrict_ι fst U))
  let eStalk_z' : (Spec (.of (A ⧸ J))).presheaf.stalk qPt ≅ 𝒳s.presheaf.stalk z :=
    stalkIsoOfSchemeIso eS z' ≪≫ (fst ⁻¹ᵁ U).stalkIso z'
  let eLq : Localization.AtPrime qPt.asIdeal ≃+* 𝒳s.presheaf.stalk z :=
    ((Spec.stalkIso (.of (A ⧸ J)) qPt).symm ≪≫ eStalk_z').commRingCatIsoToRingEquiv
  let eStalk_ξ : (Spec (.of A)).presheaf.stalk pPt ≅ 𝒳.presheaf.stalk ξ :=
    (Spec (.of A)).presheaf.stalkCongr (.of_eq hpPt_eq) ≪≫
      stalkIsoOfSchemeIso eW ⟨ξ, hξU⟩ ≪≫ U.stalkIso ⟨ξ, hξU⟩
  let eLp : Localization.AtPrime pPt.asIdeal ≃+* 𝒳.presheaf.stalk ξ :=
    ((Spec.stalkIso (.of A) pPt).symm ≪≫ eStalk_ξ).commRingCatIsoToRingEquiv
  have hp_base : (Spec.map (CommRingCat.ofHom (algebraMap R A))) pPt = p𝒳 ξ := by
    rw [hpPt_eq]
    exact congrArg (fun f : W ⟶ Spec (.of R) ↦ f ⟨ξ, hξU⟩) (by
      calc eW.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))
          = U.ι ≫ p𝒳 := heW_over.symm)
  have hcomp_stalk : (Spec.map (CommRingCat.ofHom (algebraMap R A))).stalkMap pPt ≫
        eStalk_ξ.hom =
      ((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_base)).hom ≫ p𝒳.stalkMap ξ := by
    let fR := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let ξU : U := ⟨ξ, hξU⟩
    let p_mid := fR (eW.hom ξU)
    have hmid : p_mid = p𝒳 ξ := by
      change (eW.hom ≫ fR) ξU = (U.ι ≫ p𝒳) ξU
      exact congrArg (fun f : W ⟶ Spec (.of R) ↦ f ξU) heW_over.symm
    have h1 : (eW.hom ≫ fR).stalkMap ξU = fR.stalkMap (eW.hom ξU) ≫ eW.hom.stalkMap ξU :=
      Scheme.Hom.stalkMap_comp eW.hom fR ξU
    have h2 : (U.ι ≫ p𝒳).stalkMap ξU = p𝒳.stalkMap ξ ≫ U.ι.stalkMap ξU :=
      Scheme.Hom.stalkMap_comp U.ι p𝒳 ξU
    have hc := Scheme.Hom.stalkMap_congr_point fR pPt (eW.hom ξU) hpPt_eq
    have hcongr := Scheme.Hom.stalkMap_congr_hom (eW.hom ≫ fR) (U.ι ≫ p𝒳) heW_over.symm ξU
    have hU_id : U.ι.stalkMap ξU ≫ (U.stalkIso ξU).hom = 𝟙 (𝒳.presheaf.stalk ξ) := by
      rw [← U.stalkIso_inv]
      exact (U.stalkIso ξU).inv_hom_id
    have h3 : fR.stalkMap (eW.hom ξU) ≫ (stalkIsoOfSchemeIso eW ξU).hom =
        ((Spec (.of R)).presheaf.stalkCongr (.of_eq hmid)).hom ≫
          p𝒳.stalkMap ξ ≫ U.ι.stalkMap ξU := by
      change fR.stalkMap (eW.hom ξU) ≫ eW.hom.stalkMap ξU = _
      rw [← h1, hcongr, h2]
      rfl
    have hp_mid : fR pPt = p_mid := congrArg fR hpPt_eq
    dsimp [eStalk_ξ]
    calc fR.stalkMap pPt ≫
          ((Spec (.of A)).presheaf.stalkCongr (.of_eq hpPt_eq)).hom ≫
            (stalkIsoOfSchemeIso eW ξU).hom ≫ (U.stalkIso ξU).hom
        = (fR.stalkMap pPt ≫ ((Spec (.of A)).presheaf.stalkCongr (.of_eq hpPt_eq)).hom) ≫
            (stalkIsoOfSchemeIso eW ξU).hom ≫ (U.stalkIso ξU).hom := rfl
      _ = (((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_mid)).hom ≫
            fR.stalkMap (eW.hom ξU)) ≫
            (stalkIsoOfSchemeIso eW ξU).hom ≫ (U.stalkIso ξU).hom := by
          rw [hc]
      _ = ((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_mid)).hom ≫
            (fR.stalkMap (eW.hom ξU) ≫ (stalkIsoOfSchemeIso eW ξU).hom) ≫
              (U.stalkIso ξU).hom := rfl
      _ = ((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_mid)).hom ≫
            (((Spec (.of R)).presheaf.stalkCongr (.of_eq hmid)).hom ≫
              p𝒳.stalkMap ξ ≫ U.ι.stalkMap ξU) ≫ (U.stalkIso ξU).hom := by
          rw [h3]
      _ = ((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_mid)).hom ≫
            ((Spec (.of R)).presheaf.stalkCongr (.of_eq hmid)).hom ≫
              p𝒳.stalkMap ξ ≫ U.ι.stalkMap ξU ≫ (U.stalkIso ξU).hom := rfl
      _ = ((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_mid)).hom ≫
            ((Spec (.of R)).presheaf.stalkCongr (.of_eq hmid)).hom ≫ p𝒳.stalkMap ξ := by
          erw [hU_id, Category.comp_id]
      _ = ((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_base)).hom ≫ p𝒳.stalkMap ξ := by
          change (((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_mid)).hom ≫
            ((Spec (.of R)).presheaf.stalkCongr (.of_eq hmid)).hom) ≫ p𝒳.stalkMap ξ = _
          simp only [TopCat.Presheaf.stalkCongr_hom]
          erw [TopCat.Presheaf.stalkSpecializes_comp]
  have heLp_R : eLp.toRingHom.comp (algebraMap R (Localization.AtPrime pPt.asIdeal)) =
      algebraMap R (𝒳.presheaf.stalk ξ) := by
    ext r
    have h1 : algebraMap R (Localization.AtPrime pPt.asIdeal) r =
        algebraMap A (Localization.AtPrime pPt.asIdeal) (algebraMap R A r) := rfl
    rw [RingHom.comp_apply, h1]
    change eStalk_ξ.hom ((Spec.stalkIso (.of A) pPt).inv
      (algebraMap A (Localization.AtPrime pPt.asIdeal) (algebraMap R A r))) = _
    have hstIso : (Spec.stalkIso (.of A) pPt).inv
        (algebraMap A (Localization.AtPrime pPt.asIdeal) (algebraMap R A r)) =
        (Spec (.of A)).presheaf.germ ⊤ pPt trivial
          ((Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r)) :=
      ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := .of A) (x := pPt))
        (algebraMap R A r)
    rw [hstIso]
    have hnat : (Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r) =
        (Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop
          ((Scheme.ΓSpecIso (.of R)).inv r) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) r
    rw [hnat, ← germ_top_stalkMap_apply
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) pPt ((Scheme.ΓSpecIso (.of R)).inv r)]
    have happ :
        eStalk_ξ.hom
          ((Spec.map (CommRingCat.ofHom (algebraMap R A))).stalkMap pPt
            ((Spec (.of R)).presheaf.germ ⊤
              ((Spec.map (CommRingCat.ofHom (algebraMap R A))) pPt) trivial
              ((Scheme.ΓSpecIso (.of R)).inv r))) =
        p𝒳.stalkMap ξ
          (((Spec (.of R)).presheaf.stalkCongr (.of_eq hp_base)).hom
            ((Spec (.of R)).presheaf.germ ⊤
              ((Spec.map (CommRingCat.ofHom (algebraMap R A))) pPt) trivial
              ((Scheme.ΓSpecIso (.of R)).inv r))) :=
      ConcreteCategory.congr_hom hcomp_stalk _
    rw [happ, germ_stalkCongr_eq hp_base trivial trivial ((Scheme.ΓSpecIso (.of R)).inv r),
      germ_top_stalkMap_apply p𝒳 ξ ((Scheme.ΓSpecIso (.of R)).inv r),
      Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
  change (Module.length (𝒳s.presheaf.stalk z) (𝒳s.presheaf.stalk z)).toNat =
    p𝒳.fiberMultiplicity ξ
  rw [GraphCompactification.fiberMultiplicity_eq_length_maximalIdeal_map 𝒳 hξ_s hmax]
  have hlenL := GaussLocalization.length_quotient_eq_of_ringEquiv eLp
    (J.map (algebraMap A (Localization.AtPrime pPt.asIdeal)))
  have hJ_eq : (J.map (algebraMap A (Localization.AtPrime pPt.asIdeal))).map eLp.toRingHom =
      (IsLocalRing.maximalIdeal R).map (algebraMap R (𝒳.presheaf.stalk ξ)) := by
    rw [Ideal.map_map, show J = (IsLocalRing.maximalIdeal R).map (algebraMap R A) from rfl,
      Ideal.map_map, RingHom.comp_assoc]
    change Ideal.map (eLp.toRingHom.comp (algebraMap R (Localization.AtPrime pPt.asIdeal)))
      (IsLocalRing.maximalIdeal R) = _
    rw [heLp_R]
  rw [hJ_eq] at hlenL
  have hlenQ := length_localization_atPrime_quotient J qPt.asIdeal
  change (Module.length (Localization.AtPrime qPt.asIdeal)
      (Localization.AtPrime qPt.asIdeal)).toNat =
    (Module.length (Localization.AtPrime pPt.asIdeal)
      (Localization.AtPrime pPt.asIdeal ⧸
        J.map (algebraMap A (Localization.AtPrime pPt.asIdeal)))).toNat at hlenQ
  have hlenR : (Module.length (Localization.AtPrime qPt.asIdeal)
      (Localization.AtPrime qPt.asIdeal)).toNat =
      (Module.length (𝒳s.presheaf.stalk z) (𝒳s.presheaf.stalk z)).toNat := by
    let _ : RingHomSurjective eLq.toRingHom := ⟨eLq.surjective⟩
    let lq : Localization.AtPrime qPt.asIdeal →ₛₗ[eLq.toRingHom] 𝒳s.presheaf.stalk z :=
      ⟨⟨eLq, eLq.map_add⟩, fun r x ↦ eLq.map_mul r x⟩
    exact congrArg ENat.toNat (LinearMap.length_eq_of_bijective lq eLq.bijective)
  rw [← hlenR, hlenQ]
  exact congrArg ENat.toNat hlenL

lemma length_stalk_unit_eq_self (Y : Scheme.{u}) (z : Y) :
    Module.length (Y.presheaf.stalk z) ((𝟙_ Y.Modules).presheaf.stalk z) =
      Module.length (Y.presheaf.stalk z) (Y.presheaf.stalk z) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let η : U := ⟨z, hzU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := (𝟙_ Y.Modules).moduleSectionStalk η
  have _ := (𝟙_ Y.Modules).isScalarTower_sectionStalk η
  let pU := (IsAffineOpen.primeIdealOf hU η).asIdeal
  have hlocS : IsLocalization pU.primeCompl (Y.presheaf.stalk z) := hU.isLocalization_stalk η
  have hlocM := (𝟙_ Y.Modules).isLocalizedModule_germₗ η hU
  let oneU : Γ((𝟙_ Y.Modules), U) := (1 : Γ(Y, U))
  let e₁ : (𝟙_ Y.Modules).presheaf.stalk z := (𝟙_ Y.Modules).germₗ η oneU
  let φ : Y.presheaf.stalk z →ₗ[Y.presheaf.stalk z] (𝟙_ Y.Modules).presheaf.stalk z :=
    LinearMap.toSpanSingleton (Y.presheaf.stalk z) ((𝟙_ Y.Modules).presheaf.stalk z) e₁
  have hbij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).mpr fun r hr ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨⟨a, s⟩, hrs⟩ := @IsLocalization.surj _ _ pU.primeCompl _ _ _ hlocS r
      have ha_smul : (algebraMap Γ(Y, U) (Y.presheaf.stalk z) a) • e₁ = 0 := by
        calc (algebraMap Γ(Y, U) (Y.presheaf.stalk z) a) • e₁
            = (algebraMap Γ(Y, U) (Y.presheaf.stalk z) s.1 * r) • e₁ := by rw [← hrs, mul_comm]
          _ = (algebraMap Γ(Y, U) (Y.presheaf.stalk z) s.1) • (r • e₁) := mul_smul _ _ _
          _ = 0 := by change _ • φ r = 0; rw [hr, smul_zero]
      have ha_germ : (𝟙_ Y.Modules).germₗ η (a • oneU) = 0 := by
        rw [map_smul, ← IsScalarTower.algebraMap_smul (Y.presheaf.stalk z) a e₁]; exact ha_smul
      obtain ⟨c, hc⟩ := hlocM.exists_of_eq (x₁ := a • oneU) (x₂ := 0) (by simpa using ha_germ)
      have hca : c.1 * a = 0 := by
        have hc' : c.1 * (a * 1) = c.1 * 0 := hc
        simpa [mul_one, mul_zero] using hc'
      have hca' : algebraMap Γ(Y, U) (Y.presheaf.stalk z) c.1 *
          algebraMap Γ(Y, U) (Y.presheaf.stalk z) a = 0 := by rw [← map_mul, hca, map_zero]
      have ha0 : algebraMap Γ(Y, U) (Y.presheaf.stalk z) a = 0 :=
        (@IsLocalization.map_units _ _ pU.primeCompl _ _ _ hlocS c).mul_right_eq_zero.mp hca'
      exact (@IsLocalization.map_units _ _ pU.primeCompl _ _ _ hlocS s).mul_left_eq_zero.mp
        (hrs.trans ha0)
    · obtain ⟨⟨a, s⟩, hms⟩ := hlocM.surj m
      let aR : Γ(Y, U) := a
      let u : (Y.presheaf.stalk z)ˣ :=
        (@IsLocalization.map_units _ _ pU.primeCompl _ _ _ hlocS s).unit
      refine ⟨(u⁻¹ : (Y.presheaf.stalk z)ˣ) * algebraMap Γ(Y, U) (Y.presheaf.stalk z) aR, ?_⟩
      change ((u⁻¹ : (Y.presheaf.stalk z)ˣ) * algebraMap Γ(Y, U) (Y.presheaf.stalk z) aR) • e₁ = m
      have h_eq : a = aR • oneU := (mul_one aR).symm
      have hsm : (algebraMap Γ(Y, U) (Y.presheaf.stalk z) s.1) • m =
          (algebraMap Γ(Y, U) (Y.presheaf.stalk z) aR) • e₁ := by
        have h1 : (𝟙_ Y.Modules).germₗ η a =
            (algebraMap Γ(Y, U) (Y.presheaf.stalk z) aR) • e₁ := by
          calc (𝟙_ Y.Modules).germₗ η a
              = (𝟙_ Y.Modules).germₗ η (aR • oneU) := congrArg _ h_eq
            _ = aR • e₁ := map_smul _ _ _
            _ = _ := (IsScalarTower.algebraMap_smul (Y.presheaf.stalk z) aR e₁).symm
        rw [← h1, IsScalarTower.algebraMap_smul]
        simpa [Submonoid.smul_def] using hms
      have hsm' : (u : (Y.presheaf.stalk z)ˣ) • m =
          (algebraMap Γ(Y, U) (Y.presheaf.stalk z) aR) • e₁ := hsm
      calc ((u⁻¹ : (Y.presheaf.stalk z)ˣ) * algebraMap Γ(Y, U) (Y.presheaf.stalk z) aR) • e₁
          = (u⁻¹ : (Y.presheaf.stalk z)ˣ) •
              ((algebraMap Γ(Y, U) (Y.presheaf.stalk z) aR) • e₁) := mul_smul _ _ _
        _ = (u⁻¹ : (Y.presheaf.stalk z)ˣ) • ((u : (Y.presheaf.stalk z)ˣ) • m) := by
              rw [← hsm']
        _ = m := inv_smul_smul u m
  exact (LinearMap.length_eq_of_bijective φ hbij).symm

end SpecialFiberProjective

end AlgebraicGeometry
