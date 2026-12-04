module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Induced

/-!
# Generic-Fiber Localization and Domination Functoriality on Proper Flat Models

Under standard Lean axioms, generic-fiber and domination-functoriality infrastructure for proper
flat models over the
valuation ring `K°` of a nontrivially valued ultrametric field `K`:

1. **Uniformizer localization and generic-fiber openness**: choosing `ϖ ∈ K°` with `0 < ‖ϖ‖ < 1`
   gives `IsLocalization.Away ϖ K`, making `Spec K ⟶ Spec K°` an open immersion onto `D(ϖ)`.
   Consequently, the generic-fiber morphism `j : X ⟶ 𝒳` of any proper flat model is a
   quasi-compact open immersion whose restriction to every affine open `U ⊆ 𝒳` is the localization
   away from `ϖ|_U`, and `j.app U` and `j.pullbackSections ℒ.obj U` are injective on every open
   `U ⊆ 𝒳`.
2. **Reduction-center norm bound and domination functoriality**: every regular function near
   `reductionCenter h𝒳 p` pulls back to a function of evaluation norm `≤ 1` at `p`, and
   morphisms `π : 𝒳' ⟶ 𝒳` between proper flat models commute with `reductionLift` and
   `reductionCenter`, preserving both `IsInducedByModel` and `IsVerticallyNefOver`.

## Main declarations

- `AlgebraicGeometry.exists_uniformizer_isLocalization_away`,
  `isOpenImmersion_specValSubringMap`, `range_specValuationSubringMap`, `gmUniformizer`:
  pseudo-uniformizer localization and model uniformizer sections.
- `AlgebraicGeometry.IsProperFlatModelOver.isOpenImmersion_genericFiber`,
  `IsProperFlatModelOver.quasiCompact_genericFiber`,
  `IsProperFlatModelOver.range_genericFiber`,
  `IsProperFlatModelOver.isLocalization_away_app`,
  `IsProperFlatModelOver.app_injective`,
  `mem_nonvanishingLocus_pullbackSections`,
  `IsProperFlatModelOver.pullbackSections_injective`: generic-fiber openness, away-localization,
  and section pullback injectivity.
- `AlgebraicGeometry.evalNorm_pullback_le_one_of_mem_reductionCenter`,
  `reductionLift_comp_of_domination`, `reductionCenter_map_of_domination`,
  `pullbackDominationIso`, `IsInducedByModel.stab_pullback`,
  `IsVerticallyNefOver.stab_pullback`: reduction-center norm bounds and domination functoriality.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

section Uniformizer

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]

/-- On a nontrivially valued ultrametric field `K`, there exists a nonzero element `ϖ ∈ K°`
with `0 < ‖ϖ‖ < 1` such that `K` is the localization of `K°` away from `ϖ`. -/
theorem exists_uniformizer_isLocalization_away :
    ∃ ϖ : NormedField.valuationSubring K,
      0 < ‖(ϖ : K)‖ ∧ ‖(ϖ : K)‖ < 1 ∧ ϖ ≠ 0 ∧ IsLocalization.Away ϖ K := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    linarith
  have hcinv_pos : 0 < ‖c⁻¹‖ := by
    rw [norm_inv]
    exact inv_pos.mpr (zero_lt_one.trans hc)
  have hcinv_lt : ‖c⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hc
  let ϖ : NormedField.valuationSubring K := ⟨c⁻¹, hcinv_lt.le⟩
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    have hc0' : c⁻¹ = 0 := congrArg Subtype.val h0
    rw [hc0', norm_zero] at hcinv_pos
    exact lt_irrefl 0 hcinv_pos
  refine ⟨ϖ, hcinv_pos, hcinv_lt, hϖ_ne, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit ((ϖ : K) ^ n)
    exact (isUnit_iff_ne_zero.mpr (by simpa [ϖ] using inv_ne_zero hc0)).pow n
  · intro z
    obtain ⟨n, hn⟩ :=
      exists_pow_lt_of_lt_one (show (0 : ℝ) < (max 1 ‖z‖)⁻¹ by positivity) hcinv_lt
    have hmul : ‖(ϖ : K) ^ n * z‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      by_cases hz : ‖z‖ = 0
      · rw [hz, mul_zero]; exact zero_le_one
      · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
        have hle : (max 1 ‖z‖)⁻¹ ≤ ‖z‖⁻¹ := inv_anti₀ hz_pos (le_max_right 1 ‖z‖)
        have hlt' : ‖(ϖ : K)‖ ^ n < ‖z‖⁻¹ := hn.trans_le hle
        exact (mul_le_mul_of_nonneg_right hlt'.le hz_pos.le).trans (by rw [inv_mul_cancel₀ hz])
    exact ⟨(⟨(ϖ : K) ^ n * z, hmul⟩, ⟨ϖ ^ n, n, rfl⟩), mul_comm z _⟩
  · intro x y hxy
    have hxy' : x = y := Subtype.ext hxy
    exact ⟨⟨1, 0, pow_zero ϖ⟩, by simp [hxy']⟩

/-- For a nontrivially valued ultrametric field `K`, `Spec K ⟶ Spec K°` is an open immersion. -/
theorem isOpenImmersion_specValSubringMap :
    IsOpenImmersion (NormedField.specValuationSubringMap K) := by
  obtain ⟨ϖ, -, -, -, hloc⟩ := exists_uniformizer_isLocalization_away K
  rw [NormedField.specValuationSubringMap_def]
  change IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap (NormedField.valuationSubring K) K)))
  exact IsOpenImmersion.of_isLocalization ϖ

/-- The range of `Spec K ⟶ Spec K°` is the basic open `D(ϖ)` for any `ϖ ∈ K°` with
`IsLocalization.Away ϖ K`. -/
theorem range_specValuationSubringMap {ϖ : NormedField.valuationSubring K}
    [hloc : IsLocalization.Away ϖ K] :
    Set.range (NormedField.specValuationSubringMap K) =
      ((Spec (.of (NormedField.valuationSubring K))).basicOpen
        ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ) : Set _) := by
  let R := NormedField.valuationSubring K
  let e : Localization.Away ϖ ≃ₐ[R] K :=
    (IsLocalization.algEquiv (Submonoid.powers ϖ) K (Localization.Away ϖ)).symm
  have hcomp : algebraMap R K = e.toAlgHom.toRingHom.comp (algebraMap R (Localization.Away ϖ)) :=
    e.toAlgHom.comp_algebraMap.symm
  have _ : IsIso (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)) := by
    have _ : IsIso (CommRingCat.ofHom e.toAlgHom.toRingHom) :=
      inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  rw [NormedField.specValuationSubringMap_def]
  change Set.range (Spec.map (CommRingCat.ofHom (algebraMap R K))) = _
  have hmap : Spec.map (CommRingCat.ofHom (algebraMap R K)) =
      Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ϖ))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hcomp]
  rw [hmap]
  ext x
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hsurj : Function.Surjective (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)) :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
      (asIso (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom))))).surjective
  rw [hsurj.range_eq, Set.image_univ]
  let R' : CommRingCat := .of (NormedField.valuationSubring K)
  change x ∈ (Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away ϖ)))).opensRange ↔ _
  rw [Scheme.Hom.opensRange_localizationAway, basicOpen_eq_of_affine]
  rfl

/-- The pullback of an element `ϖ ∈ K°` along `𝒳 ↘ Spec K°` as a global regular function on `𝒳`. -/
@[expose] noncomputable def gmUniformizer (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) : Γ(𝒳, ⊤) :=
  (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop
    ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ)

end Uniformizer

section GenericFiber

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
  [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}

/-- Over a nontrivially valued ultrametric field `K`, the generic-fiber inclusion `j : X ⟶ 𝒳` of a
proper flat model is an open immersion. -/
theorem IsProperFlatModelOver.isOpenImmersion_genericFiber
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) : IsOpenImmersion j := by
  have _ : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValSubringMap K
  exact MorphismProperty.of_isPullback h𝒳.isPullback.flip inferInstance

/-- The generic-fiber inclusion `j : X ⟶ 𝒳` of a proper flat model is quasi-compact. -/
theorem IsProperFlatModelOver.quasiCompact_genericFiber
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) : QuasiCompact j :=
  MorphismProperty.of_isPullback h𝒳.isPullback.flip inferInstance

/-- The range of the generic-fiber inclusion `j : X ⟶ 𝒳` of a proper flat model is the basic open
`D(ϖ_𝒳)` for any `ϖ ∈ K°` with `IsLocalization.Away ϖ K`. -/
theorem IsProperFlatModelOver.range_genericFiber
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ϖ : NormedField.valuationSubring K}
    [IsLocalization.Away ϖ K] :
    Set.range j = (𝒳.basicOpen (gmUniformizer K 𝒳 ϖ) : Set 𝒳) := by
  have hrange : Set.range j =
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ⁻¹'
        Set.range (NormedField.specValuationSubringMap K) := by
    rw [← h𝒳.isPullback.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
      Set.range_comp]
    have hsurj : Function.Surjective h𝒳.isPullback.isoPullback.hom :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso h𝒳.isPullback.isoPullback)).surjective
    rw [hsurj.range_eq, Set.image_univ]
    exact Scheme.Pullback.range_fst _ _
  rw [hrange, range_specValuationSubringMap K (ϖ := ϖ)]
  exact congrArg SetLike.coe (Scheme.Hom.preimage_basicOpen
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
    ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ))

/-- On every affine open `U` of a proper flat model `𝒳`, for any `ϖ ∈ K°` with
`IsLocalization.Away ϖ K`, the generic-fiber restriction `j.app U : Γ(𝒳, U) ⟶ Γ(X, j ⁻¹ᵁ U)` is
the localization away from `ϖ_𝒳|_U`. -/
theorem IsProperFlatModelOver.isLocalization_away_app
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ϖ : NormedField.valuationSubring K}
    [IsLocalization.Away ϖ K] (U : 𝒳.affineOpens) :
    @IsLocalization.Away Γ(𝒳, U) _
      (𝒳.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (gmUniformizer K 𝒳 ϖ))
      Γ(X, j ⁻¹ᵁ U) _ (j.app U).hom.toAlgebra := by
  have _ : IsOpenImmersion j := h𝒳.isOpenImmersion_genericFiber
  let ϖU : Γ(𝒳, U) := 𝒳.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (gmUniformizer K 𝒳 ϖ)
  have himg : j ''ᵁ (j ⁻¹ᵁ U) = 𝒳.basicOpen ϖU := by
    apply SetLike.coe_injective
    change Set.image j (j ⁻¹' (U : Set 𝒳)) = (𝒳.basicOpen ϖU : Set 𝒳)
    rw [Set.image_preimage_eq_inter_range, h𝒳.range_genericFiber (ϖ := ϖ)]
    have hres := 𝒳.basicOpen_res (gmUniformizer K 𝒳 ϖ) (homOfLE (le_top : U.1 ≤ ⊤)).op
    exact (congrArg SetLike.coe hres).symm
  have hloc := U.2.isLocalization_basicOpen ϖU
  let e1 : Γ(𝒳, 𝒳.basicOpen ϖU) ≅ Γ(𝒳, j ''ᵁ (j ⁻¹ᵁ U)) :=
    𝒳.presheaf.mapIso (eqToIso himg).op
  let e : Γ(𝒳, 𝒳.basicOpen ϖU) ≅ Γ(X, j ⁻¹ᵁ U) := e1 ≪≫ j.appIso (j ⁻¹ᵁ U)
  have hcomm : 𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le ϖU)).op ≫ e.hom = j.app U := by
    rw [← cancel_mono (j.appIso (j ⁻¹ᵁ U)).inv]
    simp only [e, e1, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Scheme.Hom.app_appIso_inv, Functor.mapIso_hom]
    rw [← Functor.map_comp]
    exact congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)
  have hcomm_apply : ∀ a : Γ(𝒳, U),
      e.hom (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le ϖU)).op a) = j.app U a := fun a ↦
    congrArg (fun φ : Γ(𝒳, U) ⟶ Γ(X, j ⁻¹ᵁ U) ↦ φ a) hcomm
  let _ := (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le ϖU)).op).hom.toAlgebra
  have _ : IsLocalization.Away ϖU Γ(𝒳, 𝒳.basicOpen ϖU) := hloc
  let _ := (j.app U).hom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have hu : IsUnit (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le ϖU)).op a) :=
      IsLocalization.map_units Γ(𝒳, 𝒳.basicOpen ϖU) ⟨a, ha⟩
    change IsUnit (j.app U a)
    rw [← hcomm_apply a]
    exact hu.map e.hom.hom
  · intro z
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers ϖU) (e.inv z)
    refine ⟨(a, s), ?_⟩
    have hz' := congrArg e.hom hz
    have hez : e.hom (e.inv z) = z := by
      change (e.inv ≫ e.hom) z = z; rw [Iso.inv_hom_id]; rfl
    rw [map_mul, hez] at hz'
    change z * e.hom (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le ϖU)).op s.1) =
      e.hom (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le ϖU)).op a) at hz'
    rw [hcomm_apply, hcomm_apply] at hz'
    exact hz'
  · intro x y hxy
    have hxy' : 𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le ϖU)).op x =
        𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le ϖU)).op y := by
      apply (ConcreteCategory.bijective_of_isIso e.hom).1
      rw [hcomm_apply, hcomm_apply]
      exact hxy
    exact IsLocalization.exists_of_eq (M := Submonoid.powers ϖU) (S := Γ(𝒳, 𝒳.basicOpen ϖU)) hxy'

/-- On every open `U ⊆ 𝒳` of a proper flat model, `j.app U : Γ(𝒳, U) ⟶ Γ(X, j ⁻¹ᵁ U)` is
injective. -/
theorem IsProperFlatModelOver.app_injective (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (U : 𝒳.Opens) : Function.Injective (j.app U) := by
  obtain ⟨ϖ, -, -, hϖ_ne, hloc⟩ := exists_uniformizer_isLocalization_away K
  have _ : Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.flat_model
  have hϖ_reg : IsSMulRegular (NormedField.valuationSubring K) ϖ := fun _ _ h ↦
    mul_left_cancel₀ hϖ_ne h
  have haff : ∀ V : 𝒳.affineOpens, Function.Injective (j.app V) := fun V ↦ by
    let ϖV : Γ(𝒳, V) := 𝒳.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (gmUniformizer K 𝒳 ϖ)
    have hreg : IsSMulRegular Γ(𝒳, V) ϖV :=
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).isSMulRegular_map_appTop
        (Scheme.isSMulRegular_ΓSpecIso_inv hϖ_reg) V
    have hlocV := h𝒳.isLocalization_away_app (ϖ := ϖ) V
    let _ := (j.app V).hom.toAlgebra
    have _ : IsLocalization.Away ϖV Γ(X, j ⁻¹ᵁ V) := hlocV
    have hinj := (IsLocalization.injective_iff_isRegular (Submonoid.powers ϖV)
      (S := Γ(X, j ⁻¹ᵁ V))).mpr (by
        rintro ⟨_, n, rfl⟩
        exact ((Commute.isRegular_iff (Commute.all _)).mpr hreg.isLeftRegular).pow n)
    simpa [RingHom.algebraMap_toAlgebra] using hinj
  intro a b hab
  refine 𝒳.IsSheaf.section_ext fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  replace hVU : V ≤ U := hVU
  refine ⟨V, hVU, hxV, haff ⟨V, hV⟩ ?_⟩
  have h1 := ConcreteCategory.congr_hom (j.naturality (homOfLE hVU).op) a
  have h2 := ConcreteCategory.congr_hom (j.naturality (homOfLE hVU).op) b
  change j.app V (𝒳.presheaf.map (homOfLE hVU).op a) =
    X.presheaf.map ((Opens.map j.base).map (homOfLE hVU)).op (j.app U a) at h1
  change j.app V (𝒳.presheaf.map (homOfLE hVU).op b) =
    X.presheaf.map ((Opens.map j.base).map (homOfLE hVU)).op (j.app U b) at h2
  rw [h1, h2, hab]

/-- Pulling back a local section of an invertible sheaf preserves nonvanishing points. -/
theorem mem_nonvanishingLocus_pullbackSections {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (L : InvertibleSheaf Z) {V : Z.Opens} (s : Γ(L.obj, V)) {y : Y}
    (hφy : φ y ∈ L.obj.nonvanishingLocus s) :
    y ∈ ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus
      (φ.pullbackSections L.obj V s) := by
  let M : Y.Modules := (Scheme.Modules.pullback φ).obj L.obj
  obtain ⟨V_Y, t_Y, hyV⟩ := Scheme.Modules.exists_mem_trivialization M y
  let g_Y : Γ(M, V_Y) := Scheme.Modules.trivializationGenerator M t_Y
  obtain ⟨U_Z, hUZ, hφyUZ, hUZ_le⟩ := exists_isAffineOpen_mem_and_subset hφy
  obtain ⟨U_Y, hUY, hyUY, hUY_le⟩ :=
    exists_isAffineOpen_mem_and_subset (U := V_Y ⊓ φ ⁻¹ᵁ U_Z) ⟨hyV, hφyUZ⟩
  have hUY_VY : U_Y ≤ V_Y := hUY_le.trans inf_le_left
  have hUY_UZ : U_Y ≤ φ ⁻¹ᵁ U_Z := hUY_le.trans inf_le_right
  have hUZ_V : U_Z ≤ V := hUZ_le.trans (L.obj.nonvanishingLocus_le s)
  have hspan_Z : Submodule.span Γ(Z, U_Z) {L.obj.presheaf.map (homOfLE hUZ_V).op s} = ⊤ :=
    (Submodule.span_singleton_eq_top_iff _ _).mpr <|
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hUZ_le)
  let f : (U_Y : Scheme) ⟶ Z := U_Y.ι ≫ φ
  have hf_pre : f ⁻¹ᵁ U_Z = ⊤ := top_unique fun z _ ↦ hUY_UZ z.2
  have _ : IsAffine U_Y := hUY
  have hspan_f := f.span_singleton_pullbackSections_eq_top L.obj hUZ
    (by rw [hf_pre]; exact isAffineOpen_top _) hspan_Z
  let g_top : Γ((Scheme.Modules.pullback U_Y.ι).obj M, ⊤) :=
    U_Y.ι.pullbackSectionsLE M U_Y ⊤ (by simp) (M.presheaf.map (homOfLE hUY_VY).op g_Y)
  have htop_le : ⊤ ≤ f ⁻¹ᵁ U_Z := hf_pre.ge
  obtain ⟨c, hc⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hspan_f
    (((Scheme.Modules.pullback f).obj L.obj).presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U_Z ≤ ⊤)).op
      (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ g_top))
  have hc_top := congrArg (((Scheme.Modules.pullback f).obj L.obj).presheaf.map
    (homOfLE htop_le).op) hc
  rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    show homOfLE htop_le ≫ homOfLE (le_top : f ⁻¹ᵁ U_Z ≤ ⊤) = 𝟙 ⊤ from Subsingleton.elim _ _,
    op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hc_top
  have hinv := congrArg (((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤) hc_top
  rw [Scheme.Modules.Hom.app_smul] at hinv
  have hcomp_id : ((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤
      (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ g_top) = g_top := by
    change (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ ≫
      ((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤) g_top = g_top
    rw [← Scheme.Modules.Hom.comp_app, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
      Scheme.Modules.Hom.id_app]
    rfl
  rw [hcomp_id, ← Scheme.Hom.pullbackSectionsLE_apply,
    Scheme.Hom.pullbackSectionsLE_comp φ L.obj U_Z U_Y.ι U_Y hUY_UZ (by simp),
    Scheme.Hom.pullbackSectionsLE_map φ L.obj V U_Y (hUY_UZ.trans (Set.preimage_mono hUZ_V))
      (homOfLE hUZ_V) hUY_UZ s] at hinv
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    (U_Y.ι.appLE U_Y ⊤ U_Y.ι_preimage_self.ge)).2
    (U_Y.toScheme.presheaf.map (homOfLE htop_le).op c)
  have hsmul : a • φ.pullbackSectionsLE L.obj V U_Y (hUY_UZ.trans (Set.preimage_mono hUZ_V)) s =
      M.presheaf.map (homOfLE hUY_VY).op g_Y :=
    (Scheme.Modules.bijective_pullbackSectionsLE_ι M U_Y ⊤ rfl).1
      (by rw [map_smulₛₗ, ha]; exact hinv)
  change y ∈ M.nonvanishingLocus (φ.pullbackSections L.obj V s)
  have hy_pre : y ∈ φ ⁻¹ᵁ V := L.obj.nonvanishingLocus_le s hφy
  rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hy_pre]
  have hgerm := congrArg (M.presheaf.germ U_Y y hyUY) hsmul
  rw [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply,
    Scheme.Hom.pullbackSectionsLE_apply, TopCat.Presheaf.germ_res_apply] at hgerm
  have hgY : y ∈ M.nonvanishingLocus g_Y := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hyV
  refine (Submodule.span_singleton_eq_top_iff _ _).mpr fun z ↦ ?_
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp
    ((Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hyV).mp hgY) z
  exact ⟨r * Y.presheaf.germ U_Y y hyUY a, by rw [mul_smul, hgerm, hr]⟩

/-- For any invertible sheaf `ℒ` on a proper flat model `𝒳` and any open `U ⊆ 𝒳`, the pullback
section map `j.pullbackSections ℒ.obj U` is injective. -/
theorem IsProperFlatModelOver.pullbackSections_injective
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳) (U : 𝒳.Opens) :
    Function.Injective (j.pullbackSections ℒ.obj U) := by
  intro t₁ t₂ ht
  refine TopCat.Presheaf.IsSheaf.section_ext ℒ.obj.isSheaf fun x hx ↦ ?_
  obtain ⟨W, tr, hxW⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj x
  let V : 𝒳.Opens := U ⊓ W
  have hxV : x ∈ V := ⟨hx, hxW⟩
  let sV : Γ(ℒ.obj, V) :=
    ℒ.obj.presheaf.map (homOfLE inf_le_right : V ⟶ W).op
      (Scheme.Modules.trivializationGenerator ℒ.obj tr)
  have hV_nv : V ≤ ℒ.obj.nonvanishingLocus sV := by
    intro y hy
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact ⟨hy, hy.2⟩
  obtain ⟨r₁, hr₁⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hV_nv
    (ℒ.obj.presheaf.map (homOfLE inf_le_left : V ⟶ U).op t₁)
  obtain ⟨r₂, hr₂⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hV_nv
    (ℒ.obj.presheaf.map (homOfLE inf_le_left : V ⟶ U).op t₂)
  dsimp only at hr₁ hr₂
  have hpb_eq : j.app V r₁ • j.pullbackSections ℒ.obj V sV =
      j.app V r₂ • j.pullbackSections ℒ.obj V sV := by
    rw [← map_smulₛₗ, ← map_smulₛₗ, hr₁, hr₂,
      ← Scheme.Hom.pullbackSections_restrict j ℒ.obj U (homOfLE inf_le_left) t₁,
      ← Scheme.Hom.pullbackSections_restrict j ℒ.obj U (homOfLE inf_le_left) t₂, ht]
  have hV_pb_nv : j ⁻¹ᵁ V ≤ ((InvertibleSheaf.pullback j).obj ℒ).obj.nonvanishingLocus
      (j.pullbackSections ℒ.obj V sV) := fun y hy ↦
    mem_nonvanishingLocus_pullbackSections j ℒ sV (hV_nv hy)
  have hr_eq : r₁ = r₂ := h𝒳.app_injective V
    (Scheme.Modules.injective_smul_of_le_nonvanishingLocus hV_pb_nv hpb_eq)
  exact ⟨V, inf_le_left, hxV, by rw [← hr₁, ← hr₂, hr_eq]⟩

end GenericFiber

section NormBoundAndDomination

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

private lemma appLE_eq_of_eq {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (U : B.Opens)
    (V : A.Opens) (hU : V ≤ f ⁻¹ᵁ U) (hV : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hU = g.appLE U V hV := by
  subst h; rfl

private lemma appLE_top_top {A B : Scheme.{u}} (f : A ⟶ B) :
    f.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = f.appTop := by
  change f.app ⊤ ≫ A.presheaf.map (𝟙 (op (⊤ : A.Opens))) = f.app ⊤
  simp only [Opens.map_top, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

private lemma fromSpecResidueField_appLE {Y : Scheme.{u}} (x : Y) (U : Y.Opens) (hxU : x ∈ U)
    (hU : ⊤ ≤ (Y.fromSpecResidueField x) ⁻¹ᵁ U) :
    (Y.fromSpecResidueField x).appLE U ⊤ hU =
      Y.evaluation U x hxU ≫ (Scheme.ΓSpecIso (Y.residueField x)).inv := by
  have hst : ⊤ ≤ (Y.fromSpecStalk x) ⁻¹ᵁ U := fun z _ ↦
    (IsLocalRing.specializes_closedPoint z).mem_open ((Y.fromSpecStalk x) ⁻¹ᵁ U).isOpen <| by
      change Y.fromSpecStalk x (IsLocalRing.closedPoint _) ∈ U
      rw [Scheme.fromSpecStalk_closedPoint]
      exact hxU
  have hcomp : (Y.fromSpecResidueField x).appLE U ⊤ hU =
      (Y.fromSpecStalk x).appLE U ⊤ hst ≫ (Spec.map (Y.residue x)).appTop := by
    rw [← appLE_top_top (Spec.map (Y.residue x))]
    exact (Scheme.Hom.appLE_comp_appLE (Spec.map (Y.residue x)) (Y.fromSpecStalk x)
      U ⊤ ⊤ hst (fun _ _ ↦ trivial)).symm
  rw [hcomp]
  have h1 : (Y.fromSpecStalk x).appLE U ⊤ hst =
      Y.presheaf.germ U x hxU ≫ (Scheme.ΓSpecIso (Y.presheaf.stalk x)).inv := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hxU, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← op_comp,
      show homOfLE hst ≫ homOfLE le_top = 𝟙 ⊤ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h1, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, ← Category.assoc]
  rfl

/-- Any regular function on an open `𝒰 ⊆ 𝒳` containing `reductionCenter h𝒳 p` pulls back to a
function on `j ⁻¹ᵁ 𝒰` of evaluation seminorm at most `1` at `p`. -/
theorem evalNorm_pullback_le_one_of_mem_reductionCenter
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (p : X.BerkovichAnalytification K)
    {𝒰 : 𝒳.Opens} (u : Γ(𝒳, 𝒰)) (hmem𝒰 : reductionCenter h𝒳 p ∈ 𝒰) :
    X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 u) p ≤ 1 := by
  let ℓ := reductionLift h𝒳 p
  have hmem𝒰' : IsLocalRing.closedPoint p.valuationSubring ∈ ℓ ⁻¹ᵁ 𝒰 := by
    rw [reductionCenter_def] at hmem𝒰
    exact hmem𝒰
  have hpre_top : ℓ ⁻¹ᵁ 𝒰 = ⊤ := top_unique fun z _ ↦
    (IsLocalRing.specializes_closedPoint z).mem_open (ℓ ⁻¹ᵁ 𝒰).isOpen hmem𝒰'
  let r : CommRingCat.of p.valuationSubring :=
    (Scheme.ΓSpecIso (.of p.valuationSubring)).hom (ℓ.appLE 𝒰 ⊤ hpre_top.ge u)
  have hp_mem : p.point ∈ j ⁻¹ᵁ 𝒰 := mem_of_reductionCenter_mem h𝒳 hmem𝒰
  rw [X.evalNorm_of_mem (j.app 𝒰 u) hp_mem]
  have hev_eq : X.evaluation (j ⁻¹ᵁ 𝒰) p.point hp_mem (j.app 𝒰 u) =
      (r : X.residueField p.point) := by
    let α : CommRingCat.of p.valuationSubring ⟶ X.residueField p.point :=
      CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))
    let φ : Spec (X.residueField p.point) ⟶ Spec (.of p.valuationSubring) := Spec.map α
    have hfac : φ ≫ ℓ = X.fromSpecResidueField p.point ≫ j := reductionLift_fac_left h𝒳 p
    have hfrom_pre : (X.fromSpecResidueField p.point) ⁻¹ᵁ (j ⁻¹ᵁ 𝒰) = ⊤ :=
      top_unique fun z _ ↦ by
        change (X.fromSpecResidueField p.point z) ∈ j ⁻¹ᵁ 𝒰
        rw [Scheme.fromSpecResidueField_apply]
        exact hp_mem
    have hφℓ_app : (X.fromSpecResidueField p.point).appLE (j ⁻¹ᵁ 𝒰) ⊤ hfrom_pre.ge (j.app 𝒰 u) =
        φ.appTop (ℓ.appLE 𝒰 ⊤ hpre_top.ge u) := by
      have hL : (X.fromSpecResidueField p.point ≫ j).appLE 𝒰 ⊤
          (by rw [Scheme.Hom.comp_preimage]; exact hfrom_pre.ge) =
          j.app 𝒰 ≫ (X.fromSpecResidueField p.point).appLE (j ⁻¹ᵁ 𝒰) ⊤ hfrom_pre.ge := by
        simp [Scheme.Hom.appLE]
      have hR : (φ ≫ ℓ).appLE 𝒰 ⊤
          (by rw [Scheme.Hom.comp_preimage, hpre_top]; exact fun _ _ ↦ trivial) =
          ℓ.appLE 𝒰 ⊤ hpre_top.ge ≫ φ.appTop := by
        rw [← appLE_top_top φ]
        exact (Scheme.Hom.appLE_comp_appLE φ ℓ 𝒰 ⊤ ⊤ hpre_top.ge (fun _ _ ↦ trivial)).symm
      have hcongr := appLE_eq_of_eq hfac.symm 𝒰 ⊤
        (by rw [Scheme.Hom.comp_preimage]; exact hfrom_pre.ge)
        (by rw [Scheme.Hom.comp_preimage, hpre_top]; exact fun _ _ ↦ trivial)
      have happ := ConcreteCategory.congr_hom (hL.symm.trans (hcongr.trans hR)) u
      simpa using happ
    have hΓ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality α)
      (ℓ.appLE 𝒰 ⊤ hpre_top.ge u)
    have htop : (Scheme.ΓSpecIso (X.residueField p.point)).hom
        ((X.fromSpecResidueField p.point).appLE (j ⁻¹ᵁ 𝒰) ⊤ hfrom_pre.ge (j.app 𝒰 u)) =
        (r : X.residueField p.point) := by
      rw [hφℓ_app]
      exact hΓ
    have hev : (X.fromSpecResidueField p.point).appLE (j ⁻¹ᵁ 𝒰) ⊤ hfrom_pre.ge ≫
        (Scheme.ΓSpecIso (X.residueField p.point)).hom =
        X.evaluation (j ⁻¹ᵁ 𝒰) p.point hp_mem := by
      rw [fromSpecResidueField_appLE p.point (j ⁻¹ᵁ 𝒰) hp_mem hfrom_pre.ge, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [← htop]
    exact (ConcreteCategory.congr_hom hev (j.app 𝒰 u)).symm
  rw [hev_eq]
  exact r.2

/-- A morphism `π : 𝒳' ⟶ 𝒳` between proper flat models over `Spec K°` compatible with the
generic-fiber inclusions commutes with `reductionLift`. -/
theorem reductionLift_comp_of_domination {X 𝒳 𝒳' : Scheme.{u}} [X.Over (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳) (hj : j' ≫ π = j)
    (hπ : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))))
    (p : X.BerkovichAnalytification K) :
    reductionLift h𝒳' p ≫ π = reductionLift h𝒳 p := by
  have hvc : ValuativeCriterion (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    (IsProper.eq_valuativeCriterion ▸ h𝒳.isProper_model).1.1.1
  let sq : ValuativeCommSq (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    { R := p.valuationSubring
      K := X.residueField p.point
      i₁ := X.fromSpecResidueField p.point ≫ j
      i₂ := Spec.map (CommRingCat.ofHom p.baseToValuationSubring)
      commSq := ⟨by
        rw [← reductionLift_fac_left h𝒳 p, Category.assoc, reductionLift_fac_right h𝒳 p]⟩ }
  have _ : Subsingleton sq.commSq.LiftStruct :=
    (ValuativeCriterion.iff.mp hvc).2 sq
  let L₁ : sq.commSq.LiftStruct :=
    { l := reductionLift h𝒳' p ≫ π
      fac_left := by rw [← Category.assoc, reductionLift_fac_left h𝒳' p, Category.assoc, hj]
      fac_right := by rw [Category.assoc, hπ, reductionLift_fac_right h𝒳' p] }
  let L₂ : sq.commSq.LiftStruct :=
    { l := reductionLift h𝒳 p
      fac_left := reductionLift_fac_left h𝒳 p
      fac_right := reductionLift_fac_right h𝒳 p }
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim L₁ L₂)

/-- A morphism `π : 𝒳' ⟶ 𝒳` between proper flat models over `Spec K°` compatible with the
generic-fiber inclusions maps `reductionCenter h𝒳' p` to `reductionCenter h𝒳 p`. -/
theorem reductionCenter_map_of_domination {X 𝒳 𝒳' : Scheme.{u}} [X.Over (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳) (hj : j' ≫ π = j)
    (hπ : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))))
    (p : X.BerkovichAnalytification K) :
    π (reductionCenter h𝒳' p) = reductionCenter h𝒳 p := by
  rw [reductionCenter_def, reductionCenter_def]
  exact congrArg (fun f : Spec (.of p.valuationSubring) ⟶ 𝒳 ↦
    f (IsLocalRing.closedPoint p.valuationSubring))
    (reductionLift_comp_of_domination h𝒳 h𝒳' π hj hπ p)

/-- Canonical isomorphism `j'^* (π^* ℒ) ≅ j^* ℒ` induced by `j' ≫ π = j`. -/
@[expose] noncomputable def pullbackDominationIso {X 𝒳 𝒳' : Scheme.{u}}
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'} {π : 𝒳' ⟶ 𝒳} (hj : j' ≫ π = j) (ℒ : InvertibleSheaf 𝒳) :
    (InvertibleSheaf.pullback j').obj ((InvertibleSheaf.pullback π).obj ℒ) ≅
      (InvertibleSheaf.pullback j).obj ℒ :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
    ((Scheme.Modules.pullbackComp j' π).app ℒ.obj ≪≫
      (Scheme.Modules.pullbackCongr hj).app ℒ.obj)

/-- A metric induced by a model line bundle `ℒ` on `(𝒳, j)` is also induced by `π^* ℒ` along any
`Spec K°`-morphism `π : 𝒳' ⟶ 𝒳` between proper flat models satisfying `j' ≫ π = j`. -/
theorem IsInducedByModel.stab_pullback {X 𝒳 𝒳' : Scheme.{u}} [X.Over (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳) (hj : j' ≫ π = j)
    (hπ : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))))
    {ℒ : InvertibleSheaf 𝒳} {L : InvertibleSheaf X}
    {e : (InvertibleSheaf.pullback j).obj ℒ ≅ L}
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 ℒ e m) :
    IsInducedByModel h𝒳' ((InvertibleSheaf.pullback π).obj ℒ)
      (pullbackDominationIso hj ℒ ≪≫ e) m := by
  refine isInducedByModel_of_exists h𝒳' _ _ _ fun p ↦ ?_
  obtain ⟨𝒰, tr, hx𝒰⟩ :=
    Scheme.Modules.exists_mem_trivialization ℒ.obj (reductionCenter h𝒳 p)
  let s : Γ(ℒ.obj, 𝒰) := Scheme.Modules.trivializationGenerator ℒ.obj tr
  have hs : reductionCenter h𝒳 p ∈ ℒ.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hx𝒰
  have hred : π (reductionCenter h𝒳' p) = reductionCenter h𝒳 p :=
    reductionCenter_map_of_domination h𝒳 h𝒳' π hj hπ p
  have hs' : reductionCenter h𝒳' p ∈
      ((InvertibleSheaf.pullback π).obj ℒ).obj.nonvanishingLocus
        (π.pullbackSections ℒ.obj 𝒰 s) :=
    mem_nonvanishingLocus_pullbackSections π ℒ s (hred.symm ▸ hs)
  refine ⟨π ⁻¹ᵁ 𝒰, π.pullbackSections ℒ.obj 𝒰 s, hs', ?_⟩
  have hpre : j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰) = j ⁻¹ᵁ 𝒰 := by
    rw [← Scheme.Hom.comp_preimage, hj]
  let s_pb : Γ(((InvertibleSheaf.pullback j).obj ℒ).obj, j ⁻¹ᵁ 𝒰) :=
    j.pullbackSections ℒ.obj 𝒰 s
  have hcomp_app : (pullbackDominationIso hj ℒ).hom.hom.app (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰))
      (j'.pullbackSections ((InvertibleSheaf.pullback π).obj ℒ).obj (π ⁻¹ᵁ 𝒰)
        (π.pullbackSections ℒ.obj 𝒰 s)) =
      ((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map (homOfLE hpre.le).op s_pb := by
    have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom π ℒ.obj 𝒰 j' (π ⁻¹ᵁ 𝒰) le_rfl le_rfl s
    have h2 := Scheme.Hom.pullbackSectionsLE_congr (j' ≫ π) ℒ.obj 𝒰 (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰)) le_rfl hj s
    have h3 : j'.pullbackSections ((Scheme.Modules.pullback π).obj ℒ.obj) (π ⁻¹ᵁ 𝒰)
        (π.pullbackSections ℒ.obj 𝒰 s) =
        j'.pullbackSectionsLE ((Scheme.Modules.pullback π).obj ℒ.obj) (π ⁻¹ᵁ 𝒰)
          (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰)) le_rfl (π.pullbackSectionsLE ℒ.obj 𝒰 (π ⁻¹ᵁ 𝒰) le_rfl s) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
      change _ = ((Scheme.Modules.pullback j').obj _).presheaf.map (𝟙 _)
        (j'.pullbackSections _ _ (((Scheme.Modules.pullback π).obj _).presheaf.map (𝟙 _) _))
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl
    change ((Scheme.Modules.pullbackCongr hj).hom.app ℒ.obj).app (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰))
        (((Scheme.Modules.pullbackComp j' π).hom.app ℒ.obj).app (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰))
          (j'.pullbackSections ((Scheme.Modules.pullback π).obj ℒ.obj) (π ⁻¹ᵁ 𝒰)
            (π.pullbackSections ℒ.obj 𝒰 s))) =
      ((Scheme.Modules.pullback j).obj ℒ.obj).presheaf.map (homOfLE hpre.le).op
        (j.pullbackSections ℒ.obj 𝒰 s)
    rw [h3, h1, h2, Scheme.Hom.pullbackSectionsLE_apply]
  change m.norm (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰))
      (e.hom.hom.app (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰))
        ((pullbackDominationIso hj ℒ).hom.hom.app (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰))
          (j'.pullbackSections ((InvertibleSheaf.pullback π).obj ℒ).obj (π ⁻¹ᵁ 𝒰)
            (π.pullbackSections ℒ.obj 𝒰 s)))) p = 1
  rw [hcomp_app]
  have hnat : e.hom.hom.app (j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰))
      (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map (homOfLE hpre.le).op s_pb) =
      L.obj.presheaf.map (homOfLE hpre.le).op (e.hom.hom.app (j ⁻¹ᵁ 𝒰) s_pb) :=
    e.hom.hom.mapPresheaf.naturality_apply (homOfLE hpre.le).op s_pb
  rw [hnat]
  have hp_mem : p.point ∈ j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰) := mem_of_reductionCenter_mem h𝒳'
    (((InvertibleSheaf.pullback π).obj ℒ).obj.nonvanishingLocus_le _ hs')
  rw [m.norm_res hpre.le _ p hp_mem]
  exact (isInducedByModel_iff ..).mp hm p 𝒰 s hs

/-- Vertical nefness pulls back along any morphism `π : 𝒳' ⟶ 𝒳` over `Spec K°`. -/
theorem IsVerticallyNefOver.stab_pullback {𝒳 𝒳' : Scheme.{u}}
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    (π : 𝒳' ⟶ 𝒳)
    (hπ : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))))
    {ℒ : InvertibleSheaf 𝒳} (hℒ : IsVerticallyNefOver K 𝒳 ℒ) :
    IsVerticallyNefOver K 𝒳' ((InvertibleSheaf.pullback π).obj ℒ) := by
  rw [isVerticallyNefOver_iff]
  intro C _ _ _ _ hdim f hf
  rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk π ℒ,
    TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback]
  exact (isVerticallyNefOver_iff ..).mp hℒ C hdim (f ≫ π) (by rw [Category.assoc, hπ, hf])

end NormBoundAndDomination

end AlgebraicGeometry
