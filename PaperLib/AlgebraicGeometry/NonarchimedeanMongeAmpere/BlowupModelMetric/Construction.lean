module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Helpers
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor

import TauCeti.AlgebraicGeometry.Blowup.Flat

/-!
# Blowup Model Construction, Local Charts, and Generic-Fiber Identification

Constructs the blowup ideal sheaf `I = (ϖ^N) + im(φ ⊗ ℒ₁^∨)` on a proper flat `K°`-model
`(𝒳, j)`, shows that the blowup `(𝒳', j')` is again a proper flat `K°`-model, establishes local
trivializing charts and linear-combination lifts on `𝒳'`, and builds the twisted line bundle
`ℒ' = π^* ℒ₁ ⊗ E` with its generic-fiber isomorphism `blowupGenericFiberIso : j'^* ℒ' ≅ L`.

## Main declarations

- `AlgebraicGeometry.BlowupModelMetric.blowupIdeal`, `blowup_properFlatModel`: the blowup ideal
  sheaf and proper flat model structure on `Bl_I(𝒳)`.
- `AlgebraicGeometry.BlowupModelMetric.effectiveCartierSection`, `effectiveCartierIncl`,
  `blowupLineBundle`, `blowupLineBundleIncl`, `blowupLineBundleIncl_tensor`: twisted line bundle
  and canonical inclusion into `π^* ℒ₁`.
- `AlgebraicGeometry.BlowupModelMetric.blowup_local_chart`, `blowup_local_magic`,
  `exists_blowup_lifts`, `blowupGenericFiberIso`: local chart presentations, morphism lifts, and
  generic-fiber identification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

namespace BlowupModelMetric

section BlowupConstruction

/-- The ideal sheaf `I = (ϖ_𝒳^N) + im(φ ⊗ ℒ₁^∨)` on `𝒳` to be blown up. -/
noncomputable def blowupIdeal (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ) : 𝒳.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {(gmUniformizer K 𝒳 ϖ) ^ N}) ⊔
    (dualEvaluationMap φ).imageIdealSheaf

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma blowupIdeal_fg {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ) (U : 𝒳.affineOpens) :
    ((blowupIdeal K ϖ φ N).ideal U).FG := by
  rw [blowupIdeal, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  exact (Submodule.fg_span_singleton _).sup (dualEvaluationMap_imageIdealSheaf_fg φ U)

private lemma blowupIdeal_ideal_eq_span {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ) {U : 𝒳.affineOpens}
    {s₁ : Γ(ℒ₁.obj, U)} {s₂ : Γ(ℒ₂.obj, U)}
    (hs₁ : U.1 ≤ ℒ₁.obj.nonvanishingLocus s₁) (hs₂ : U.1 ≤ ℒ₂.obj.nonvanishingLocus s₂)
    {g : Γ(𝒳, U)} (hg : φ.app U s₂ = g • s₁) :
    (blowupIdeal K ϖ φ N).ideal U =
      Ideal.span {(𝒳.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (gmUniformizer K 𝒳 ϖ)) ^ N,
        g} := by
  rw [blowupIdeal, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
    Scheme.Modules.Hom.imageIdealSheaf_ideal, dualEvaluationMap_imageIdeal φ hs₁ hs₂ hg,
    ← Ideal.span_union, Set.singleton_union]
  congr 1
  ext r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, map_pow]

private lemma disjoint_basicOpen_blowupIdeal_support {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ) :
    Disjoint (𝒳.basicOpen (gmUniformizer K 𝒳 ϖ) : Set 𝒳)
      ((blowupIdeal K ϖ φ N).support : Set 𝒳) := by
  refine Set.disjoint_left.mpr fun x hx_basic hx_supp ↦ ?_
  have hx1 : x ∈ (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {(gmUniformizer K 𝒳 ϖ) ^ N})).support := by
    rw [blowupIdeal, Scheme.IdealSheafData.support_sup] at hx_supp
    exact hx_supp.1
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
    Scheme.mem_zeroLocus_iff] at hx1
  have hx_mem_U : x ∈ 𝒳.basicOpen
      (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (gmUniformizer K 𝒳 ϖ)) := by
    rw [𝒳.basicOpen_res]
    exact ⟨hxU, hx_basic⟩
  have hunit : IsUnit (𝒳.presheaf.germ U x hxU
      (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (gmUniformizer K 𝒳 ϖ))) :=
    (𝒳.mem_basicOpen _ x hxU).mp hx_mem_U
  have hpow_not : x ∉ 𝒳.zeroLocus (U := U)
      {𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ((gmUniformizer K 𝒳 ϖ) ^ N)} := by
    rw [Scheme.mem_zeroLocus_iff]
    intro hvan
    have hmem_max : 𝒳.presheaf.germ U x hxU
        (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ((gmUniformizer K 𝒳 ϖ) ^ N)) ∈
        IsLocalRing.maximalIdeal (𝒳.presheaf.stalk x) := by
      have h0 := hvan _ (Set.mem_singleton _)
      exact (IsLocalRing.mem_maximalIdeal _).mpr (mt (𝒳.mem_basicOpen _ x hxU).mpr h0)
    have hunitN : IsUnit (𝒳.presheaf.germ U x hxU
        (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ((gmUniformizer K 𝒳 ϖ) ^ N))) := by
      rw [map_pow, map_pow]
      exact hunit.pow N
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem_max hunitN)
  exact hpow_not (by
    rw [Scheme.mem_zeroLocus_iff]
    intro s hs
    exact hx1 s (Ideal.subset_span hs))

/-- Transport `E.sectionMk` to the invertible sheaf `hE.toInvertibleSheaf`. -/
noncomputable def effectiveCartierSection {𝒳' : Scheme.{u}} {E : 𝒳'.IdealSheafData}
    (hE : E.IsEffectiveCartier) {U : 𝒳'.Opens} (a : Γ(𝒳', U)) (ha : a ∈ E.sections U) :
    Γ(hE.toInvertibleSheaf.obj, U) :=
  (eqToIso hE.toInvertibleSheaf_obj).inv.app U (E.sectionMk a ha)

/-- The canonical inclusion `hE.toInvertibleSheaf.obj ⟶ 𝒪_{𝒳'}`. -/
noncomputable def effectiveCartierIncl {𝒳' : Scheme.{u}} {E : 𝒳'.IdealSheafData}
    (hE : E.IsEffectiveCartier) :
    hE.toInvertibleSheaf.obj ⟶ 𝟙_ 𝒳'.Modules :=
  (eqToIso hE.toInvertibleSheaf_obj).hom ≫ E.sheafι

/-- Applying the inclusion `effectiveCartierIncl hE` to `effectiveCartierSection hE a ha` recovers
the underlying section `a ∈ Γ(𝒳', W)`. -/
lemma effectiveCartierIncl_app_section {𝒳' : Scheme.{u}} {E : 𝒳'.IdealSheafData}
    (hE : E.IsEffectiveCartier) {W : 𝒳'.Opens} (a : Γ(𝒳', W)) (ha : a ∈ E.sections W) :
    (show Γ(𝒳', W) from (effectiveCartierIncl hE).app W (effectiveCartierSection hE a ha)) = a := by
  let iso : hE.toInvertibleSheaf.obj ≅ E.sheaf := eqToIso hE.toInvertibleSheaf_obj
  change E.sheafι.app W (iso.hom.app W (iso.inv.app W (E.sectionMk a ha))) = a
  have hcancel : iso.hom.app W (iso.inv.app W (E.sectionMk a ha)) = E.sectionMk a ha := by
    change (iso.inv.app W ≫ iso.hom.app W) (E.sectionMk a ha) = E.sectionMk a ha
    rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  rw [hcancel, E.sheafι_app_sectionMk]

/-- A local generator `h` of an effective Cartier divisor `E` on an affine open `𝒱` yields a
section of `hE.toInvertibleSheaf` nonvanishing on all of `𝒱`. -/
lemma le_nonvanishingLocus_effectiveCartierSection {𝒳' : Scheme.{u}}
    {E : 𝒳'.IdealSheafData} (hE : E.IsEffectiveCartier) {𝒱 : 𝒳'.affineOpens} {h : Γ(𝒳', 𝒱)}
    (hh : IsSMulRegular Γ(𝒳', 𝒱) h) (hE𝒱 : E.ideal 𝒱 = Ideal.span {h}) :
    𝒱.1 ≤ hE.toInvertibleSheaf.obj.nonvanishingLocus
      (effectiveCartierSection hE h (E.mem_sections_of_ideal_eq_span hE𝒱)) := by
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳' E.sheaf := hE.isInvertible_sheaf
  have h1 : 𝒱.1 ≤ E.sheaf.nonvanishingLocus
      (E.sectionMk h (E.mem_sections_of_ideal_eq_span hE𝒱)) :=
    (Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 𝒱.1)).mpr fun W' j ↦
      E.bijective_smul_map_sectionMk hh hE𝒱 j.le
  change 𝒱.1 ≤ hE.toInvertibleSheaf.obj.nonvanishingLocus
    ((eqToIso hE.toInvertibleSheaf_obj).symm.hom.app 𝒱.1
      (E.sectionMk h (E.mem_sections_of_ideal_eq_span hE𝒱)))
  rw [Scheme.Modules.nonvanishingLocus_hom_app (eqToIso hE.toInvertibleSheaf_obj).symm]
  exact h1

/-- Steps 1–2: Construct the blowup `𝒳' = Bl_I(𝒳)` as a proper flat model dominating `(𝒳, j)`. -/
lemma blowup_properFlatModel {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ϖ : NormedField.valuationSubring K) [IsLocalization.Away ϖ K]
    {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳} (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ) :
    let I := blowupIdeal K ϖ φ N
    let π := I.blowupToBase
    let _ : I.blowup.Over (Spec (.of (NormedField.valuationSubring K))) :=
      ⟨π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))⟩
    ∃ j' : X ⟶ I.blowup, j' ≫ π = j ∧ IsProperFlatModelOver K X I.blowup j' := by
  let R := NormedField.valuationSubring K
  let S : Scheme.{u} := Spec (.of R)
  let sK : Spec (.of K) ⟶ S := NormedField.specValuationSubringMap K
  let I : 𝒳.IdealSheafData := blowupIdeal K ϖ φ N
  let 𝒳' : Scheme.{u} := I.blowup
  let π : 𝒳' ⟶ 𝒳 := I.blowupToBase
  let _ : 𝒳'.Over S := ⟨π ≫ (𝒳 ↘ S)⟩
  have _ : IsProper (𝒳 ↘ S) := h𝒳.isProper_model
  have _ : Flat (𝒳 ↘ S) := h𝒳.flat_model
  have _ : IsProper π := I.isProper_blowupToBase (blowupIdeal_fg ϖ φ N)
  have hproper' : IsProper (𝒳' ↘ S) := inferInstanceAs (IsProper (π ≫ (𝒳 ↘ S)))
  have hflat' : Flat (𝒳' ↘ S) := I.flat_blowupToBase_comp (𝒳 ↘ S)
  let U_gen : 𝒳.Opens := 𝒳.basicOpen (gmUniformizer K 𝒳 ϖ)
  have hdisj : Disjoint (U_gen : Set 𝒳) (I.support : Set 𝒳) :=
    disjoint_basicOpen_blowupIdeal_support ϖ φ N
  have _ : IsIso (π ∣_ U_gen) := I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have _ : IsOpenImmersion j := h𝒳.isOpenImmersion_genericFiber
  have hj_range : Set.range j = (U_gen : Set 𝒳) := h𝒳.range_genericFiber (ϖ := ϖ)
  let j_U : X ⟶ U_gen.toScheme := IsOpenImmersion.lift U_gen.ι j (by rw [hj_range, U_gen.range_ι])
  have hj_U_ι : j_U ≫ U_gen.ι = j := IsOpenImmersion.lift_fac U_gen.ι j _
  let j' : X ⟶ 𝒳' := j_U ≫ inv (π ∣_ U_gen) ≫ (π ⁻¹ᵁ U_gen).ι
  have hj'π : j' ≫ π = j := by
    dsimp only [j']
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hj_U_ι]
  have hpb_j'j : IsPullback j' (𝟙 X) π j := by
    refine IsPullback.mk ⟨by rw [hj'π, Category.id_comp]⟩ ⟨?_⟩
    refine PullbackCone.IsLimit.mk (by rw [hj'π, Category.id_comp])
      (fun s ↦ s.snd)
      (fun s ↦ ?_)
      (fun s ↦ Category.comp_id s.snd)
      (fun s m _ hm₂ ↦ by simpa only [Category.comp_id] using hm₂)
    have hrange_fst : Set.range s.fst ⊆ ((π ⁻¹ᵁ U_gen).ι.opensRange : Set 𝒳') := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.opensRange_ι]
      change π (s.fst t) ∈ (U_gen : Set 𝒳)
      rw [← hj_range]
      exact ⟨s.snd t, congrArg (fun f : s.pt ⟶ 𝒳 ↦ f t) s.condition.symm⟩
    let fst_U : s.pt ⟶ (π ⁻¹ᵁ U_gen).toScheme :=
      IsOpenImmersion.lift (π ⁻¹ᵁ U_gen).ι s.fst (by simpa [Scheme.Opens.range_ι] using hrange_fst)
    have hfst_U_ι : fst_U ≫ (π ⁻¹ᵁ U_gen).ι = s.fst := IsOpenImmersion.lift_fac _ _ _
    have hcomp : fst_U ≫ (π ∣_ U_gen) = s.snd ≫ j_U := by
      rw [← cancel_mono U_gen.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, hfst_U_ι, hj_U_ι]
      exact s.condition
    have hfst_eq : fst_U = s.snd ≫ j_U ≫ inv (π ∣_ U_gen) := by
      rw [← cancel_mono (π ∣_ U_gen), Category.assoc, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
      exact hcomp
    calc
      s.snd ≫ j' = (s.snd ≫ j_U ≫ inv (π ∣_ U_gen)) ≫ (π ⁻¹ᵁ U_gen).ι := by
        simp [j', Category.assoc]
      _ = fst_U ≫ (π ⁻¹ᵁ U_gen).ι := by rw [hfst_eq]
      _ = s.fst := hfst_U_ι
  have hpb_j' : IsPullback j' (X ↘ Spec (.of K)) (𝒳' ↘ S) sK := by
    have hp := hpb_j'j.paste_vert h𝒳.isPullback
    rw [Category.id_comp] at hp
    exact hp
  exact ⟨j', hj'π, (isProperFlatModelOver_def ..).mpr ⟨hproper', hflat', hpb_j'⟩⟩

/-- The canonical inclusion `ι_E : (π^* ℒ₁ ⊗ E).obj ⟶ (π^* ℒ₁).obj`. -/
noncomputable def blowupLineBundleIncl {𝒳 𝒳' : Scheme.{u}} (π : 𝒳' ⟶ 𝒳)
    (ℒ₁ : InvertibleSheaf 𝒳) {E : 𝒳'.IdealSheafData} (hE : E.IsEffectiveCartier) :
    (((InvertibleSheaf.pullback π).obj ℒ₁).tensorProduct hE.toInvertibleSheaf).obj ⟶
      ((InvertibleSheaf.pullback π).obj ℒ₁).obj :=
  (ContinuousMetric.tensorObjIso ((InvertibleSheaf.pullback π).obj ℒ₁)
    hE.toInvertibleSheaf).hom ≫
    (((InvertibleSheaf.pullback π).obj ℒ₁).obj ◁ effectiveCartierIncl hE) ≫
    (ρ_ ((InvertibleSheaf.pullback π).obj ℒ₁).obj).hom

/-- Evaluating `blowupLineBundleIncl` on a pure tensor section `s ⊗ t` yields the action of the
underlying regular function `effectiveCartierIncl hE` of `t` on `s`. -/
@[simp]
lemma blowupLineBundleIncl_tensor {𝒳 𝒳' : Scheme.{u}} (π : 𝒳' ⟶ 𝒳)
    (ℒ₁ : InvertibleSheaf 𝒳) {E : 𝒳'.IdealSheafData} (hE : E.IsEffectiveCartier)
    (W : 𝒳'.Opens) (s : Γ(((InvertibleSheaf.pullback π).obj ℒ₁).obj, W))
    (t : Γ(hE.toInvertibleSheaf.obj, W)) :
    (blowupLineBundleIncl π ℒ₁ hE).app W (ContinuousMetric.tensorSection W s t) =
      (show Γ(𝒳', W) from (effectiveCartierIncl hE).app W t) • s := by
  let M₁ := ((InvertibleSheaf.pullback π).obj ℒ₁).obj
  have hsec := ContinuousMetric.tensorSection_eq_μ W s t
  have hcomp : (blowupLineBundleIncl π ℒ₁ hE).app W (ContinuousMetric.tensorSection W s t) =
      (ρ_ M₁).hom.app W
        ((M₁ ◁ effectiveCartierIncl hE).app W
          ((ContinuousMetric.tensorObjIso _ _).hom.app W
            (ContinuousMetric.tensorSection W s t))) := rfl
  rw [hcomp, hsec]
  have hcancel : (ContinuousMetric.tensorObjIso _ _).hom.app W
      ((ContinuousMetric.tensorObjIso _ _).inv.app W
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M₁ hE.toInvertibleSheaf.obj
          (s ⊗ₜ[Γ(𝒳', W)] t))) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M₁ hE.toInvertibleSheaf.obj
        (s ⊗ₜ[Γ(𝒳', W)] t) := by
    change ((ContinuousMetric.tensorObjIso _ _).inv.app W ≫
      (ContinuousMetric.tensorObjIso _ _).hom.app W) _ = _
    rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  rw [hcancel]
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) (𝟙 M₁)
      (effectiveCartierIncl hE))
    (s ⊗ₜ[Γ(𝒳', W)] t)
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.id_tensorHom] at hnat
  change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M₁ (𝟙_ 𝒳'.Modules)
      (s ⊗ₜ[Γ(𝒳', W)] (effectiveCartierIncl hE).app W t) =
    ((Scheme.Modules.sectionsFunctor W).map (M₁ ◁ effectiveCartierIncl hE))
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M₁ hE.toInvertibleSheaf.obj
        (s ⊗ₜ[Γ(𝒳', W)] t)) at hnat
  change (ρ_ M₁).hom.app W
    (((Scheme.Modules.sectionsFunctor W).map (M₁ ◁ effectiveCartierIncl hE))
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M₁ hE.toInvertibleSheaf.obj
        (s ⊗ₜ[Γ(𝒳', W)] t))) = _
  rw [← hnat]
  exact rightUnitor_hom_app_μ M₁ W s ((effectiveCartierIncl hE).app W t)

/-- The canonical blowup invertible sheaf `ℒ' = π^* ℒ₁ ⊗ E` on `Bl_I(𝒳)`. -/
noncomputable abbrev blowupLineBundle {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ) : InvertibleSheaf (blowupIdeal K ϖ φ N).blowup :=
  ((InvertibleSheaf.pullback (blowupIdeal K ϖ φ N).blowupToBase).obj ℒ₁).tensorProduct
    (blowupIdeal K ϖ φ N).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf

/-- Local trivializing chart on the blowup `𝒳' = Bl_I(𝒳)`. -/
lemma blowup_local_chart {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ)
    (x' : (blowupIdeal K ϖ φ N).blowup) (W : (blowupIdeal K ϖ φ N).blowup.Opens) (hx'W : x' ∈ W) :
    let I := blowupIdeal K ϖ φ N
    let π := I.blowupToBase
    let E := I.comap π
    ∃ (𝒰 : 𝒳.affineOpens) (s₁ : Γ(ℒ₁.obj, 𝒰)) (s₂ : Γ(ℒ₂.obj, 𝒰)) (g : Γ(𝒳, 𝒰))
      (𝒱 : I.blowup.affineOpens) (_ : 𝒱.1 ≤ W) (_ : 𝒱.1 ≤ π ⁻¹ᵁ 𝒰.1) (h : Γ(I.blowup, 𝒱)),
      π x' ∈ 𝒰.1 ∧ x' ∈ 𝒱.1 ∧
      𝒰.1 ≤ ℒ₁.obj.nonvanishingLocus s₁ ∧ 𝒰.1 ≤ ℒ₂.obj.nonvanishingLocus s₂ ∧
      φ.app 𝒰 s₂ = g • s₁ ∧
      IsSMulRegular Γ(I.blowup, 𝒱) h ∧ E.ideal 𝒱 = Ideal.span {h} := by
  let I := blowupIdeal K ϖ φ N
  let π := I.blowupToBase
  let E := I.comap π
  have hE : E.IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
  obtain ⟨V₁, tr₁, hx₁⟩ := Scheme.Modules.exists_mem_trivialization ℒ₁.obj (π x')
  obtain ⟨V₂, tr₂, hx₂⟩ := Scheme.Modules.exists_mem_trivialization ℒ₂.obj (π x')
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := V₁ ⊓ V₂) ⟨hx₁, hx₂⟩
  let 𝒰 : 𝒳.affineOpens := ⟨U, hU⟩
  let s₁ : Γ(ℒ₁.obj, 𝒰.1) := ℒ₁.obj.presheaf.map (homOfLE (hUV.trans inf_le_left) : 𝒰.1 ⟶ V₁).op
    (Scheme.Modules.trivializationGenerator ℒ₁.obj tr₁)
  let s₂ : Γ(ℒ₂.obj, 𝒰.1) := ℒ₂.obj.presheaf.map (homOfLE (hUV.trans inf_le_right) : 𝒰.1 ⟶ V₂).op
    (Scheme.Modules.trivializationGenerator ℒ₂.obj tr₂)
  have hs₁ : 𝒰.1 ≤ ℒ₁.obj.nonvanishingLocus s₁ := fun y hy ↦ by
    dsimp only [s₁]
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact ⟨hy, (hUV hy).1⟩
  have hs₂ : 𝒰.1 ≤ ℒ₂.obj.nonvanishingLocus s₂ := fun y hy ↦ by
    dsimp only [s₂]
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact ⟨hy, (hUV hy).2⟩
  obtain ⟨g, hg⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hs₁ (φ.app 𝒰 s₂)
  obtain ⟨𝒱, h𝒱le, hx'𝒱, h, hh, hE𝒱⟩ :=
    hE.exists_eq_span_singleton_le (W ⊓ π ⁻¹ᵁ 𝒰.1) ⟨hx'W, hxU⟩
  exact ⟨𝒰, s₁, s₂, g, 𝒱, h𝒱le.trans inf_le_left, h𝒱le.trans inf_le_right, h,
    hxU, hx'𝒱, hs₁, hs₂, hg.symm, hh, hE𝒱⟩

/-- Local magic equations on a blowup chart: `a₁ * h = π^*(ϖ^N)`, `a₂ * h = π^* g`, and
`b₁ * a₁ + b₂ * a₂ = 1`. -/
lemma blowup_local_magic {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ)
    {𝒰 : 𝒳.affineOpens} {s₁ : Γ(ℒ₁.obj, 𝒰)} {s₂ : Γ(ℒ₂.obj, 𝒰)} {g : Γ(𝒳, 𝒰)}
    {𝒱 : (blowupIdeal K ϖ φ N).blowup.affineOpens}
    (h𝒱𝒰 : 𝒱.1 ≤ (blowupIdeal K ϖ φ N).blowupToBase ⁻¹ᵁ 𝒰.1)
    {h : Γ((blowupIdeal K ϖ φ N).blowup, 𝒱)}
    (hs₁ : 𝒰.1 ≤ ℒ₁.obj.nonvanishingLocus s₁) (hs₂ : 𝒰.1 ≤ ℒ₂.obj.nonvanishingLocus s₂)
    (hg : φ.app 𝒰 s₂ = g • s₁) (hh : IsSMulRegular Γ((blowupIdeal K ϖ φ N).blowup, 𝒱) h)
    (hE𝒱 : ((blowupIdeal K ϖ φ N).comap (blowupIdeal K ϖ φ N).blowupToBase).ideal 𝒱 =
      Ideal.span {h}) :
    let I := blowupIdeal K ϖ φ N
    let π := I.blowupToBase
    ∃ (a₁ a₂ b₁ b₂ : Γ(I.blowup, 𝒱)),
      a₁ * h = I.blowup.presheaf.map (homOfLE (le_top : 𝒱.1 ≤ ⊤)).op
        (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) ∧
      a₂ * h = π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g ∧
      b₁ * a₁ + b₂ * a₂ = 1 := by
  let I := blowupIdeal K ϖ φ N
  let 𝒳' := I.blowup
  let π := I.blowupToBase
  let ϖ𝒳 := gmUniformizer K 𝒳 ϖ
  let u₁ : Γ(𝒳', 𝒱) := π.appLE 𝒰.1 𝒱.1 h𝒱𝒰
    ((𝒳.presheaf.map (homOfLE (le_top : 𝒰.1 ≤ ⊤)).op ϖ𝒳) ^ N)
  let u₂ : Γ(𝒳', 𝒱) := π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g
  let u₁' : Γ(𝒳', 𝒱) := 𝒳'.presheaf.map (homOfLE (le_top : 𝒱.1 ≤ ⊤)).op (π.appTop (ϖ𝒳 ^ N))
  have hE_eq : Ideal.span {h} = Ideal.span {u₁, u₂} := by
    rw [← hE𝒱, I.ideal_comap_of_le π 𝒰 𝒱 h𝒱𝒰,
      blowupIdeal_ideal_eq_span ϖ φ N hs₁ hs₂ hg, Ideal.map_span]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, u₁, u₂]
    tauto
  have hϖ_eq : u₁ = u₁' := by
    dsimp only [u₁, u₁']
    rw [← map_pow]
    have h1 := ConcreteCategory.congr_hom (π.naturality (homOfLE (le_top : 𝒰.1 ≤ ⊤)).op)
      (ϖ𝒳 ^ N)
    have h2 := congrArg (𝒳'.presheaf.map (homOfLE h𝒱𝒰).op) h1
    change 𝒳'.presheaf.map (homOfLE h𝒱𝒰).op
        (π.app 𝒰.1 (𝒳.presheaf.map (homOfLE (le_top : 𝒰.1 ≤ ⊤)).op (ϖ𝒳 ^ N))) =
      (𝒳'.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op ≫
        𝒳'.presheaf.map (homOfLE h𝒱𝒰).op) (π.appTop (ϖ𝒳 ^ N)) at h2
    rw [← Functor.map_comp, ← op_comp] at h2
    exact h2
  rw [hϖ_eq] at hE_eq
  have hu₁_mem : u₁' ∈ Ideal.span {h} := by
    rw [hE_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hu₂_mem : u₂ ∈ Ideal.span {h} := by
    rw [hE_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton'.mp hu₁_mem
  obtain ⟨a₂, ha₂⟩ := Ideal.mem_span_singleton'.mp hu₂_mem
  have hh_mem : h ∈ Ideal.span {u₁', u₂} := by
    rw [← hE_eq]; exact Ideal.mem_span_singleton_self h
  rw [Ideal.mem_span_pair] at hh_mem
  obtain ⟨b₁, b₂, hb⟩ := hh_mem
  refine ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, ?_⟩
  apply hh
  change h * (b₁ * a₁ + b₂ * a₂) = h * 1
  calc
    h * (b₁ * a₁ + b₂ * a₂) = b₁ * (a₁ * h) + b₂ * (a₂ * h) := by ring
    _ = b₁ * u₁' + b₂ * u₂ := by rw [ha₁, ha₂]
    _ = h := hb
    _ = h * 1 := (mul_one h).symm

/-- Nonvanishing of `π.pullbackSectionsLE ℒ.obj 𝒰 𝒱 h𝒱𝒰 s` on `𝒱` when `s` is nonvanishing on
`𝒰`. -/
lemma le_nonvanishingLocus_pullbackSectionsLE {𝒳 𝒳' : Scheme.{u}} (π : 𝒳' ⟶ 𝒳)
    (ℒ : InvertibleSheaf 𝒳) {𝒰 : 𝒳.Opens} {𝒱 : 𝒳'.Opens} (h𝒱𝒰 : 𝒱 ≤ π ⁻¹ᵁ 𝒰)
    {s : Γ(ℒ.obj, 𝒰)} (hs : 𝒰 ≤ ℒ.obj.nonvanishingLocus s) :
    𝒱 ≤ ((InvertibleSheaf.pullback π).obj ℒ).obj.nonvanishingLocus
      (π.pullbackSectionsLE ℒ.obj 𝒰 𝒱 h𝒱𝒰 s) := fun y hy ↦ by
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  change y ∈ ((Scheme.Modules.pullback π).obj ℒ.obj).nonvanishingLocus _
  rw [Scheme.Modules.nonvanishingLocus_map]
  exact ⟨hy, mem_nonvanishingLocus_pullbackSections π ℒ s (hs (h𝒱𝒰 hy))⟩

/-- Step 4: `blowupLineBundleIncl` is injective on sections over every open `W`. -/
lemma blowupLineBundleIncl_injective {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ) (W : (blowupIdeal K ϖ φ N).blowup.Opens) :
    Function.Injective
      ((blowupLineBundleIncl (blowupIdeal K ϖ φ N).blowupToBase ℒ₁
        (blowupIdeal K ϖ φ N).isEffectiveCartier_comap_blowupToBase).app W) := by
  let I := blowupIdeal K ϖ φ N; let π := I.blowupToBase; let E := I.comap π
  have hE : E.IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
  let ℒ' := blowupLineBundle ϖ φ N; let ι_E := blowupLineBundleIncl π ℒ₁ hE
  intro t₁ t₂ ht
  refine TopCat.Presheaf.IsSheaf.section_ext ℒ'.obj.isSheaf fun x' hx'W ↦ ?_
  obtain ⟨𝒰, s₁, _, _, 𝒱, h𝒱W, h𝒱𝒰, h, _, hx'𝒱, hs₁, _, _, hh, hE𝒱⟩ :=
    blowup_local_chart ϖ φ N x' W hx'W
  refine ⟨𝒱.1, h𝒱W, hx'𝒱, ?_⟩
  let s₁' : Γ(((InvertibleSheaf.pullback π).obj ℒ₁).obj, 𝒱.1) :=
    π.pullbackSectionsLE ℒ₁.obj 𝒰.1 𝒱.1 h𝒱𝒰 s₁
  have hs₁' : 𝒱.1 ≤ ((InvertibleSheaf.pullback π).obj ℒ₁).obj.nonvanishingLocus s₁' :=
    le_nonvanishingLocus_pullbackSectionsLE π ℒ₁ h𝒱𝒰 hs₁
  let σ : Γ(ℒ'.obj, 𝒱.1) :=
    ContinuousMetric.tensorSection 𝒱.1 s₁'
      (effectiveCartierSection hE h (E.mem_sections_of_ideal_eq_span hE𝒱))
  have hσ : 𝒱.1 ≤ ℒ'.obj.nonvanishingLocus σ := fun y hy ↦
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem (hs₁' hy)
      (le_nonvanishingLocus_effectiveCartierSection hE hh hE𝒱 hy)
  obtain ⟨r₁, hr₁⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hσ
    (ℒ'.obj.presheaf.map (homOfLE h𝒱W).op t₁)
  obtain ⟨r₂, hr₂⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hσ
    (ℒ'.obj.presheaf.map (homOfLE h𝒱W).op t₂)
  dsimp only at hr₁ hr₂
  rw [← hr₁, ← hr₂]
  congr 1
  have hres_eq := congrArg (((InvertibleSheaf.pullback π).obj ℒ₁).obj.presheaf.map
    (homOfLE h𝒱W).op) ht
  rw [hom_app_naturality ι_E (homOfLE h𝒱W), hom_app_naturality ι_E (homOfLE h𝒱W),
    ← hr₁, ← hr₂, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul] at hres_eq
  dsimp only [ι_E, σ] at hres_eq
  rw [blowupLineBundleIncl_tensor, effectiveCartierIncl_app_section, smul_smul, smul_smul]
    at hres_eq
  have hmul : r₁ * h = r₂ * h :=
    Scheme.Modules.injective_smul_of_le_nonvanishingLocus hs₁' hres_eq
  exact hh (show h * r₁ = h * r₂ by rw [mul_comm, hmul, mul_comm])

/-- Step 5: Construct the lifts `α₁ : π^* ℒ₁ ⟶ ℒ'` and `α₂ : π^* ℒ₂ ⟶ ℒ'` along `ι_E`. -/
lemma exists_blowup_lifts {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ) :
    ∃ (α₁ : ((InvertibleSheaf.pullback (blowupIdeal K ϖ φ N).blowupToBase).obj ℒ₁).obj ⟶
        (blowupLineBundle ϖ φ N).obj)
      (α₂ : ((InvertibleSheaf.pullback (blowupIdeal K ϖ φ N).blowupToBase).obj ℒ₂).obj ⟶
        (blowupLineBundle ϖ φ N).obj),
      α₁ ≫ blowupLineBundleIncl (blowupIdeal K ϖ φ N).blowupToBase ℒ₁
          (blowupIdeal K ϖ φ N).isEffectiveCartier_comap_blowupToBase =
        scalarEndo ((blowupIdeal K ϖ φ N).blowupToBase.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))
          ((InvertibleSheaf.pullback (blowupIdeal K ϖ φ N).blowupToBase).obj ℒ₁).obj ∧
      α₂ ≫ blowupLineBundleIncl (blowupIdeal K ϖ φ N).blowupToBase ℒ₁
          (blowupIdeal K ϖ φ N).isEffectiveCartier_comap_blowupToBase =
        (Scheme.Modules.pullback (blowupIdeal K ϖ φ N).blowupToBase).map φ := by
  let I := blowupIdeal K ϖ φ N; let 𝒳' := I.blowup; let π := I.blowupToBase
  let E := I.comap π; have hE : E.IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
  let ℒ' := ((InvertibleSheaf.pullback π).obj ℒ₁).tensorProduct hE.toInvertibleSheaf
  let ι_E := blowupLineBundleIncl π ℒ₁ hE
  have hι_E_inj : ∀ W : 𝒳'.Opens, Function.Injective (ι_E.app W) :=
    blowupLineBundleIncl_injective ϖ φ N
  let β₁ : ((InvertibleSheaf.pullback π).obj ℒ₁).obj ⟶
      ((InvertibleSheaf.pullback π).obj ℒ₁).obj :=
    scalarEndo (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) ((InvertibleSheaf.pullback π).obj ℒ₁).obj
  let β₂ : ((InvertibleSheaf.pullback π).obj ℒ₂).obj ⟶
      ((InvertibleSheaf.pullback π).obj ℒ₁).obj :=
    (Scheme.Modules.pullback π).map φ
  have hglue_lift : ∀ {M : 𝒳'.Modules} (β : M ⟶ ((InvertibleSheaf.pullback π).obj ℒ₁).obj),
      (∀ (x' : 𝒳') (W : 𝒳'.Opens) (hx'W : x' ∈ W) (t : Γ(M, W)),
        ∃ (V : 𝒳'.Opens) (hVW : V ≤ W), x' ∈ V ∧
          ∃ s : Γ(ℒ'.obj, V), ι_E.app V s = β.app V (M.presheaf.map (homOfLE hVW).op t)) →
      ∀ (W : 𝒳'.Opens) (t : Γ(M, W)), ∃ s : Γ(ℒ'.obj, W), ι_E.app W s = β.app W t := by
    intro M β hloc W t
    choose V hVW hxV s hs using fun x : W ↦ hloc x.1 W x.2 t
    have hcov : W ≤ ⨆ x : W, V x := fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
    have hcompat : ∀ x y : W,
        ℒ'.obj.presheaf.map (homOfLE (inf_le_left : V x ⊓ V y ≤ V x)).op (s x) =
        ℒ'.obj.presheaf.map (homOfLE (inf_le_right : V x ⊓ V y ≤ V y)).op (s y) := by
      intro x y
      apply hι_E_inj (V x ⊓ V y)
      rw [← hom_app_naturality ι_E (homOfLE inf_le_left),
        ← hom_app_naturality ι_E (homOfLE inf_le_right), hs x, hs y,
        hom_app_naturality β (homOfLE inf_le_left),
        hom_app_naturality β (homOfLE inf_le_right)]
      congr 1
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      rfl
    obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing'
      (⟨ℒ'.obj.presheaf, ℒ'.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat 𝒳')
      V W (fun x ↦ homOfLE (hVW x)) hcov s hcompat
    refine ⟨z, TopCat.Presheaf.IsSheaf.section_ext
      ((InvertibleSheaf.pullback π).obj ℒ₁).obj.isSheaf fun y hy ↦ ?_⟩
    refine ⟨V ⟨y, hy⟩, hVW ⟨y, hy⟩, hxV ⟨y, hy⟩, ?_⟩
    rw [hom_app_naturality ι_E (homOfLE (hVW ⟨y, hy⟩)), hz ⟨y, hy⟩, hs ⟨y, hy⟩,
      hom_app_naturality β (homOfLE (hVW ⟨y, hy⟩))]
  obtain ⟨α₁, hα₁⟩ := liftAlongInjective ι_E hι_E_inj β₁ (hglue_lift β₁ fun x' W hx'W t ↦ by
    obtain ⟨𝒰, s₁, s₂, g, 𝒱, h𝒱W, h𝒱𝒰, h, _, hx'𝒱, hs₁, hs₂, hg, hh, hE𝒱⟩ :=
      blowup_local_chart ϖ φ N x' W hx'W
    obtain ⟨a₁, _, _, _, ha₁, _, _⟩ := blowup_local_magic ϖ φ N h𝒱𝒰 hs₁ hs₂ hg hh hE𝒱
    let s₁' : Γ(((InvertibleSheaf.pullback π).obj ℒ₁).obj, 𝒱.1) :=
      π.pullbackSectionsLE ℒ₁.obj 𝒰.1 𝒱.1 h𝒱𝒰 s₁
    have hs₁' : 𝒱.1 ≤ ((InvertibleSheaf.pullback π).obj ℒ₁).obj.nonvanishingLocus s₁' :=
      le_nonvanishingLocus_pullbackSectionsLE π ℒ₁ h𝒱𝒰 hs₁
    obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hs₁'
      (((InvertibleSheaf.pullback π).obj ℒ₁).obj.presheaf.map (homOfLE h𝒱W).op t)
    dsimp only at hr
    let σ : Γ(ℒ'.obj, 𝒱.1) :=
      ContinuousMetric.tensorSection 𝒱.1 s₁'
        (effectiveCartierSection hE h (E.mem_sections_of_ideal_eq_span hE𝒱))
    refine ⟨𝒱.1, h𝒱W, hx'𝒱, (r * a₁) • σ, ?_⟩
    rw [Scheme.Modules.Hom.app_smul]
    dsimp only [ι_E, σ]
    rw [blowupLineBundleIncl_tensor, effectiveCartierIncl_app_section, smul_smul, ← hr,
      scalarEndo_app, smul_smul, mul_assoc, ha₁, mul_comm])
  obtain ⟨α₂, hα₂⟩ := liftAlongInjective ι_E hι_E_inj β₂ (hglue_lift β₂ fun x' W hx'W t ↦ by
    obtain ⟨𝒰, s₁, s₂, g, 𝒱, h𝒱W, h𝒱𝒰, h, _, hx'𝒱, hs₁, hs₂, hg, hh, hE𝒱⟩ :=
      blowup_local_chart ϖ φ N x' W hx'W
    obtain ⟨_, a₂, _, _, _, ha₂, _⟩ := blowup_local_magic ϖ φ N h𝒱𝒰 hs₁ hs₂ hg hh hE𝒱
    let s₁' : Γ(((InvertibleSheaf.pullback π).obj ℒ₁).obj, 𝒱.1) :=
      π.pullbackSectionsLE ℒ₁.obj 𝒰.1 𝒱.1 h𝒱𝒰 s₁
    let s₂' : Γ(((InvertibleSheaf.pullback π).obj ℒ₂).obj, 𝒱.1) :=
      π.pullbackSectionsLE ℒ₂.obj 𝒰.1 𝒱.1 h𝒱𝒰 s₂
    have hs₂' : 𝒱.1 ≤ ((InvertibleSheaf.pullback π).obj ℒ₂).obj.nonvanishingLocus s₂' :=
      le_nonvanishingLocus_pullbackSectionsLE π ℒ₂ h𝒱𝒰 hs₂
    obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hs₂'
      (((InvertibleSheaf.pullback π).obj ℒ₂).obj.presheaf.map (homOfLE h𝒱W).op t)
    dsimp only at hr
    let σ : Γ(ℒ'.obj, 𝒱.1) :=
      ContinuousMetric.tensorSection 𝒱.1 s₁'
        (effectiveCartierSection hE h (E.mem_sections_of_ideal_eq_span hE𝒱))
    refine ⟨𝒱.1, h𝒱W, hx'𝒱, (r * a₂) • σ, ?_⟩
    rw [Scheme.Modules.Hom.app_smul]
    dsimp only [ι_E, σ]
    rw [blowupLineBundleIncl_tensor, effectiveCartierIncl_app_section, smul_smul, ← hr,
      Scheme.Modules.Hom.app_smul]
    have hnat : β₂.app 𝒱.1 s₂' = (π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g) • s₁' :=
      (Scheme.Hom.pullbackSectionsLE_naturality π ℒ₂.obj 𝒰.1 𝒱.1 h𝒱𝒰 φ s₂).trans (by
        rw [hg, map_smulₛₗ]; rfl)
    rw [hnat, smul_smul, mul_assoc, ha₂])
  exact ⟨α₁, α₂, hα₁, hα₂⟩

/-- Step 6: Pulling back `blowupLineBundleIncl` to the generic fiber `X` is an isomorphism. -/
lemma isIso_pullback_blowupLineBundleIncl {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ϖ : NormedField.valuationSubring K} [IsLocalization.Away ϖ K]
    {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳} (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ)
    {j' : X ⟶ (blowupIdeal K ϖ φ N).blowup} (hj'π : j' ≫ (blowupIdeal K ϖ φ N).blowupToBase = j) :
    IsIso ((Scheme.Modules.pullback j').map
      (blowupLineBundleIncl (blowupIdeal K ϖ φ N).blowupToBase ℒ₁
        (blowupIdeal K ϖ φ N).isEffectiveCartier_comap_blowupToBase)) := by
  let I := blowupIdeal K ϖ φ N; let 𝒳' := I.blowup; let π := I.blowupToBase
  let E := I.comap π; have hE : E.IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
  have hj_range : Set.range j = (𝒳.basicOpen (gmUniformizer K 𝒳 ϖ) : Set 𝒳) :=
    h𝒳.range_genericFiber (ϖ := ϖ)
  have hdisj := disjoint_basicOpen_blowupIdeal_support ϖ φ N
  have hE_top : E.comap j' = ⊤ := by
    dsimp only [E]
    rw [← Scheme.IdealSheafData.comap_comp, hj'π, Scheme.IdealSheafData.comap_eq_top_iff]
    refine top_unique fun x _ ↦ ?_
    change j x ∈ I.support.compl
    exact Set.disjoint_left.mp hdisj (hj_range ▸ Set.mem_range_self x)
  have hE_top_ec : (E.comap j').IsEffectiveCartier := by
    rw [hE_top]; exact Scheme.IdealSheafData.isEffectiveCartier_top X
  have _ : IsIso (E.pullbackSheafHom j') := E.isIso_pullbackSheafHom j' hE hE_top_ec
  have _ : IsIso (E.comap j').sheafι := by
    rw [hE_top]; exact Scheme.IdealSheafData.isIso_sheafι_top
  have _ : IsIso ((Scheme.Modules.pullback j').map E.sheafι) := by
    have hcomp_iso : IsIso ((Scheme.Modules.pullback j').map E.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso j').hom) := by
      rw [← E.pullbackSheafHom_sheafι j']
      infer_instance
    exact IsIso.of_isIso_comp_right _ (Scheme.Modules.pullbackObjUnitIso j').hom
  have _ : IsIso ((Scheme.Modules.pullback j').map (effectiveCartierIncl hE)) := by
    have hmap : (Scheme.Modules.pullback j').map (effectiveCartierIncl hE) =
        (Scheme.Modules.pullback j').map (eqToIso hE.toInvertibleSheaf_obj).hom ≫
        (Scheme.Modules.pullback j').map E.sheafι :=
      Functor.map_comp _ _ _
    rw [hmap]
    infer_instance
  let M₁ := ((InvertibleSheaf.pullback π).obj ℒ₁).obj
  let O' : 𝒳'.Modules := 𝟙_ 𝒳'.Modules
  have hδ : IsIso ((Scheme.Modules.pullback j').map (M₁ ◁ effectiveCartierIncl hE)) := by
    have hnat := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback j')
      (𝟙 M₁) (effectiveCartierIncl hE)
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom,
      MonoidalCategory.id_tensorHom] at hnat
    have _ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j') M₁
        hE.toInvertibleSheaf.obj) :=
      Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent j' M₁ hE.toInvertibleSheaf.obj
    have _ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j') M₁ O') :=
      Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent j' M₁ O'
    have hcomp : IsIso ((Scheme.Modules.pullback j').map (M₁ ◁ effectiveCartierIncl hE) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j') M₁ O') := by
      rw [← hnat]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j') M₁ O')
  have hι_map : (Scheme.Modules.pullback j').map (blowupLineBundleIncl π ℒ₁ hE) =
      (Scheme.Modules.pullback j').map
        (ContinuousMetric.tensorObjIso ((InvertibleSheaf.pullback π).obj ℒ₁)
          hE.toInvertibleSheaf).hom ≫
      (Scheme.Modules.pullback j').map (M₁ ◁ effectiveCartierIncl hE) ≫
      (Scheme.Modules.pullback j').map (ρ_ M₁).hom := by
    simp only [blowupLineBundleIncl, M₁, Functor.map_comp]
  rw [hι_map]
  infer_instance

/-- Generic-fiber isomorphism `j'^* ℒ' ≅ L` twisting `e₁` by `ϖ^{-N}`. -/
noncomputable def blowupGenericFiberIso {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ϖ : NormedField.valuationSubring K} [IsLocalization.Away ϖ K]
    (hϖ_ne : (ϖ : K) ≠ 0)
    {L : InvertibleSheaf X} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L)
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ)
    {j' : X ⟶ (blowupIdeal K ϖ φ N).blowup}
    (hj'π : j' ≫ (blowupIdeal K ϖ φ N).blowupToBase = j) :
    (InvertibleSheaf.pullback j').obj (blowupLineBundle ϖ φ N) ≅ L :=
  let ι_iso : (InvertibleSheaf.pullback j').obj (blowupLineBundle ϖ φ N) ≅
      (InvertibleSheaf.pullback j').obj
        ((InvertibleSheaf.pullback (blowupIdeal K ϖ φ N).blowupToBase).obj ℒ₁) :=
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
      (@asIso _ _ _ _ _ (isIso_pullback_blowupLineBundleIncl h𝒳 φ N hj'π))
  ι_iso ≪≫ pullbackDominationIso hj'π ℒ₁ ≪≫ e₁ ≪≫
    scalarAut ((Units.mk0 (ϖ : K) hϖ_ne) ^ N)⁻¹ L

end BlowupConstruction

end BlowupModelMetric

end AlgebraicGeometry
