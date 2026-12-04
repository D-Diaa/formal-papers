module

public import PaperLib.AlgebraicGeometry.LineBundle.SectionRing.Localization

/-!
# Open Chart Immersions into `Proj` and the Canonical Ample Embedding

Let $X$ be a quasi-compact and quasi-separated scheme and let $\mathcal{L}$ be an invertible
$\mathcal{O}_X$-module with global graded section ring
$R(X, \mathcal{L}) = \bigoplus_{n \ge 0} \Gamma(X, \mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L}))$.

This module establishes the open immersion and gluing part of
Theorem:

* for any positive degree $d \ge 1$ and homogeneous global section $t \in R(X, \mathcal{L})_d$
  whose nonvanishing locus $X_t$ is affine, the chart morphism
  $\iota_{\mathcal{L}, t} : X_t \to \mathrm{Proj}\,R(X, \mathcal{L})$
  (`InvertibleSheaf.homogeneousProjChartImmersion`) is an open immersion onto $D_+(t)$
  (`InvertibleSheaf.homogeneousProjChartIso`), compatible across all chart intersections
  $X_{t_1} \cap X_{t_2} = X_{t_1 t_2}$, with degree-one specialization
  $\iota_{\mathcal{L}, s} : X_s \to \mathrm{Proj}\,R(X, \mathcal{L})$
  (`InvertibleSheaf.sectionProjChartImmersion`, `InvertibleSheaf.sectionProjChartIso`);
* when $\mathcal{L}$ is ample (`L.IsAmple`), gluing the affine nonvanishing charts produces a
  canonical quasi-compact open immersion
  $j_{\mathcal{L}} : X \hookrightarrow \mathrm{Proj}\,R(X, \mathcal{L})$
  (`InvertibleSheaf.ampleOpenImmersionToProj`) whose restriction to every affine nonvanishing locus
  $X_t$ ($t \in R(X, \mathcal{L})_d$, $d \ge 1$) is the chart isomorphism
  $X_t \xrightarrow{\sim} D_+(t)$;
* on $\mathbb{P}^1_K$ over any field $K$, the target projective scheme
  $\mathrm{Proj}\,R(\mathbb{P}^1_K, \mathcal{O}(1))$ is nontrivial
  (`InvertibleSheaf.instNontrivialProjGlobalSectionRingProjectiveLine`).

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.map_homogeneousLocalizationAwayRingEquiv`: restriction
  compatibility of `homogeneousLocalizationAwayRingEquiv` with `HomogeneousLocalization.awayMap`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousProjChartImmersion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousProjChartImmersion_def`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.isOpenImmersion_homogeneousProjChartImmersion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.opensRange_homogeneousProjChartImmersion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousProjChartIso`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousProjChartIso_hom_ι`: open chart immersions
  and chart isomorphisms $X_t \cong D_+(t)$.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionProjChartImmersion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionProjChartImmersion_def`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.isOpenImmersion_sectionProjChartImmersion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.opensRange_sectionProjChartImmersion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionProjChartIso`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionProjChartIso_hom_ι`: degree-one chart
  immersions and chart isomorphisms $X_s \cong D_+(\tilde{s})$.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isAffineOpen_homogeneousNonvanishingLocus_inf`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homOfLE_homogeneousProjChartImmersion_left`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homOfLE_homogeneousProjChartImmersion_eq`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousProjChartImmersion_preimage_basicOpen`:
  intersection affineness, overlap compatibility, and basic-open preimages.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.ampleOpenImmersionToProj`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.ampleOpenImmersionToProj_comp_ι`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.ampleOpenImmersionToProj_preimage_basicOpen`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.ampleOpenImmersionToProj_morphismRestrict`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.isIso_ampleOpenImmersionToProj_morphismRestrict`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.isOpenImmersion_ampleOpenImmersionToProj`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.quasiCompact_ampleOpenImmersionToProj`: canonical
  quasi-compact open immersion $j_{\mathcal{L}} : X \hookrightarrow
  \mathrm{Proj}\,R(X, \mathcal{L})$ for ample $\mathcal{L}$ and its chart restrictions.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.instNontrivialProjGlobalSectionRingProjectiveLine`:
  domain-authentic `[Nontrivial]` witness on $\mathbb{P}^1_K$.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace DirectSum

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

/-! ### Open chart immersions into `Proj` and the ample canonical embedding -/

section ProjOpenImmersion

variable {X : Scheme.{u}}

/-- Compatibility of `homogeneousLocalizationAwayRingEquiv` with `HomogeneousLocalization.awayMap`
along `x = t₁ * t₂`: restricting regular functions from `X_{t₁}` to `X_{t₁ * t₂} = X_{t₁} ⊓ X_{t₂}`
intertwines the two homogeneous localization maps. -/
theorem map_homogeneousLocalizationAwayRingEquiv [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d₁ d₂ : ℕ} {t₁ t₂ x : L.globalSectionRing}
    (ht₁ : t₁ ∈ L.globalSectionRingGrading d₁) (ht₂ : t₂ ∈ L.globalSectionRingGrading d₂)
    (hx : x = t₁ * t₂) :
    (X.presheaf.map
        (homOfLE (by
          rw [hx, L.homogeneousNonvanishingLocus_mul ht₁ ht₂]
          exact inf_le_left) :
          L.homogeneousNonvanishingLocus (d₁ + d₂) x ⟶
            L.homogeneousNonvanishingLocus d₁ t₁).op).hom.comp
      (homogeneousLocalizationAwayRingEquiv L ht₁).toRingHom =
      (homogeneousLocalizationAwayRingEquiv L
          (hx ▸ SetLike.mul_mem_graded ht₁ ht₂)).toRingHom.comp
        (HomogeneousLocalization.awayMap L.globalSectionRingGrading ht₂ hx) := by
  subst hx
  let ht₁₂ : t₁ * t₂ ∈ L.globalSectionRingGrading (d₁ + d₂) := SetLike.mul_mem_graded ht₁ ht₂
  let U₁ := L.homogeneousNonvanishingLocus d₁ t₁
  let U₁₂ := L.homogeneousNonvanishingLocus (d₁ + d₂) (t₁ * t₂)
  let i : U₁₂ ⟶ U₁ := homOfLE ((L.homogeneousNonvanishingLocus_mul ht₁ ht₂).le.trans inf_le_left)
  ext z
  obtain ⟨k, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective L.globalSectionRingGrading ht₁ z
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    homogeneousLocalizationAwayRingEquiv_mk, HomogeneousLocalization.awayMap_mk]
  apply L.eq_homogeneousSectionRatio_of_smul_pow_eq ht₁₂
  have hq₁ := L.homogeneousSectionRatio_smul_pow ht₁ k ha
  have hres_i := congrArg (L.gradedSymmetricAlgebra.obj.restrictGradedSections i) hq₁
  have hsmul_res : L.gradedSymmetricAlgebra.obj.restrictGradedSections i
      ((L.homogeneousSectionRatio ht₁ k ha) •
        (L.gradedSymmetricAlgebra.obj.restrictGradedSections U₁.leTop t₁) ^ k) =
      (X.presheaf.map i.op (L.homogeneousSectionRatio ht₁ k ha)) •
        (L.gradedSymmetricAlgebra.obj.restrictGradedSections U₁₂.leTop t₁) ^ k := by
    rw [Algebra.smul_def, map_mul, CommMon.restrictGradedSections_algebraMap,
      ← Algebra.smul_def, map_pow, ← RingHom.comp_apply,
      ← CommMon.restrictGradedSections_comp, Subsingleton.elim (i ≫ U₁.leTop) U₁₂.leTop]
  rw [hsmul_res, ← RingHom.comp_apply, ← CommMon.restrictGradedSections_comp,
    Subsingleton.elim (i ≫ U₁.leTop) U₁₂.leTop] at hres_i
  rw [map_mul, map_pow, ← hres_i, map_mul, mul_pow, smul_mul_assoc]

/-- **Homogeneous projective chart open immersion**: on a quasi-compact quasi-separated scheme `X`,
for any positive degree `d > 0` and homogeneous global section `t ∈ L.globalSectionRingGrading d`
whose nonvanishing locus `X_t` is affine, the composite
$X_t \xrightarrow{\sim} \mathrm{Spec}\,\Gamma(X, X_t) \xrightarrow{\sim}
\mathrm{Spec}\,R(X, \mathcal{L})_{(t)} \hookrightarrow \mathrm{Proj}\,R(X, \mathcal{L})$ is an open
immersion with open range $D_+(t)$. -/
@[expose]
noncomputable def homogeneousProjChartImmersion [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    (L.homogeneousNonvanishingLocus d t).toScheme ⟶ Proj L.globalSectionRingGrading :=
  h_aff.isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (homogeneousLocalizationAwayRingEquiv L ht).toRingHom) ≫
    Proj.awayι L.globalSectionRingGrading t ht hd

/-- Definitional expansion of `InvertibleSheaf.homogeneousProjChartImmersion`. -/
theorem homogeneousProjChartImmersion_def [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    L.homogeneousProjChartImmersion hd ht h_aff =
      h_aff.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (homogeneousLocalizationAwayRingEquiv L ht).toRingHom) ≫
        Proj.awayι L.globalSectionRingGrading t ht hd := rfl

private lemma isIso_specMap_homogeneousLocalizationAwayRingEquiv
    [CompactSpace X] [QuasiSeparatedSpace X] (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) :
    IsIso (Spec.map (CommRingCat.ofHom
      (homogeneousLocalizationAwayRingEquiv L ht).toRingHom)) := by
  have : IsIso (CommRingCat.ofHom (homogeneousLocalizationAwayRingEquiv L ht).toRingHom) :=
    ⟨⟨CommRingCat.ofHom (homogeneousLocalizationAwayRingEquiv L ht).symm.toRingHom,
      CommRingCat.hom_ext (RingHom.ext fun x ↦
        (homogeneousLocalizationAwayRingEquiv L ht).symm_apply_apply x),
      CommRingCat.hom_ext (RingHom.ext fun x ↦
        (homogeneousLocalizationAwayRingEquiv L ht).apply_symm_apply x)⟩⟩
  infer_instance

/-- Every chart morphism `homogeneousProjChartImmersion` is an open immersion. -/
instance isOpenImmersion_homogeneousProjChartImmersion [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    IsOpenImmersion (L.homogeneousProjChartImmersion hd ht h_aff) := by
  have := isIso_specMap_homogeneousLocalizationAwayRingEquiv L ht
  rw [homogeneousProjChartImmersion_def]
  infer_instance

/-- The open range of `homogeneousProjChartImmersion` is
`Proj.basicOpen L.globalSectionRingGrading t`. -/
@[simp, grind =]
theorem opensRange_homogeneousProjChartImmersion [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    (L.homogeneousProjChartImmersion hd ht h_aff).opensRange =
      Proj.basicOpen L.globalSectionRingGrading t := by
  have := isIso_specMap_homogeneousLocalizationAwayRingEquiv L ht
  change (h_aff.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (homogeneousLocalizationAwayRingEquiv L ht).toRingHom) ≫
      Proj.awayι L.globalSectionRingGrading t ht hd).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
    Proj.opensRange_awayι]

/-- Explicit chart scheme isomorphism $X_t \cong D_+(t)$ onto the open subscheme
`(Proj.basicOpen L.globalSectionRingGrading t).toScheme`. -/
noncomputable def homogeneousProjChartIso [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    (L.homogeneousNonvanishingLocus d t).toScheme ≅
      (Proj.basicOpen L.globalSectionRingGrading t).toScheme :=
  h_aff.isoSpec ≪≫
    @asIso _ _ _ _
      (Spec.map (CommRingCat.ofHom (homogeneousLocalizationAwayRingEquiv L ht).toRingHom))
      (isIso_specMap_homogeneousLocalizationAwayRingEquiv L ht) ≪≫
    (Proj.basicOpenIsoSpec L.globalSectionRingGrading t ht hd).symm

/-- `homogeneousProjChartIso` followed by the open inclusion `D_+(t) ↪ Proj R(X, L)` equals
`homogeneousProjChartImmersion`. -/
@[reassoc (attr := simp)]
theorem homogeneousProjChartIso_hom_ι [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    (homogeneousProjChartIso L hd ht h_aff).hom ≫
        (Proj.basicOpen L.globalSectionRingGrading t).ι =
      L.homogeneousProjChartImmersion hd ht h_aff := by
  simp only [homogeneousProjChartIso, homogeneousProjChartImmersion_def, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, Category.assoc, Proj.basicOpenIsoSpec_inv_ι]

/-- **Degree-one chart open immersion (`thm:lb-section-ring-localization`(b))**: when `X_s =
L.obj.nonvanishingLocus s` is affine for `s ∈ Γ(L.obj, ⊤)`, the induced morphism
$\iota_{\mathcal{L}, s} : X_s \to \mathrm{Proj}\,R(X, \mathcal{L})$ is an open immersion with open
range $D_+(\tilde{s})$. -/
@[expose]
noncomputable def sectionProjChartImmersion [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (h_aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    (L.obj.nonvanishingLocus s).toScheme ⟶ Proj L.globalSectionRingGrading :=
  (X.isoOfEq (L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm).hom ≫
    L.homogeneousProjChartImmersion Nat.one_pos (L.toGlobalDegreeOneSection_mem_grade_one s)
      ((L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm ▸ h_aff)

/-- Definitional expansion of `InvertibleSheaf.sectionProjChartImmersion`. -/
theorem sectionProjChartImmersion_def [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (h_aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    L.sectionProjChartImmersion s h_aff =
      (X.isoOfEq (L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm).hom ≫
        L.homogeneousProjChartImmersion Nat.one_pos (L.toGlobalDegreeOneSection_mem_grade_one s)
          ((L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm ▸ h_aff) := rfl

/-- Every degree-one chart morphism `sectionProjChartImmersion` is an open immersion. -/
instance isOpenImmersion_sectionProjChartImmersion [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (h_aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    IsOpenImmersion (L.sectionProjChartImmersion s h_aff) := by
  rw [sectionProjChartImmersion_def]
  infer_instance

/-- The open range of `sectionProjChartImmersion` is $D_+(\tilde{s})$. -/
@[simp, grind =]
theorem opensRange_sectionProjChartImmersion [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (h_aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    (L.sectionProjChartImmersion s h_aff).opensRange =
      Proj.basicOpen L.globalSectionRingGrading (L.toGlobalDegreeOneSection s) := by
  change ((X.isoOfEq (L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm).hom ≫
      L.homogeneousProjChartImmersion Nat.one_pos (L.toGlobalDegreeOneSection_mem_grade_one s)
        ((L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm ▸ h_aff)).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, opensRange_homogeneousProjChartImmersion]

/-- Explicit chart scheme isomorphism $X_s \cong D_+(\tilde{s})$. -/
noncomputable def sectionProjChartIso [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (h_aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    (L.obj.nonvanishingLocus s).toScheme ≅
      (Proj.basicOpen L.globalSectionRingGrading (L.toGlobalDegreeOneSection s)).toScheme :=
  X.isoOfEq (L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm ≪≫
    homogeneousProjChartIso L Nat.one_pos (L.toGlobalDegreeOneSection_mem_grade_one s)
      ((L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm ▸ h_aff)

/-- `sectionProjChartIso` followed by the open inclusion `D_+(s̃) ↪ Proj R(X, L)` equals
`sectionProjChartImmersion`. -/
@[reassoc]
theorem sectionProjChartIso_hom_ι [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (h_aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    (sectionProjChartIso L s h_aff).hom ≫
        (Proj.basicOpen L.globalSectionRingGrading (L.toGlobalDegreeOneSection s)).ι =
      L.sectionProjChartImmersion s h_aff := by
  rw [sectionProjChartIso, Iso.trans_hom, Category.assoc, homogeneousProjChartIso_hom_ι,
    sectionProjChartImmersion_def]

/-- For an affine open `X_{t₁}` and any homogeneous `t₂ ∈ R_{d₂}`, the intersection
`X_{t₁} ⊓ X_{t₂}` is a basic open inside `X_{t₁}`, hence is also an affine open of `X`. -/
theorem isAffineOpen_homogeneousNonvanishingLocus_inf (L : InvertibleSheaf X) {d₁ d₂ : ℕ}
    {t₁ t₂ : L.globalSectionRing}
    (h_aff₁ : IsAffineOpen (L.homogeneousNonvanishingLocus d₁ t₁)) :
    IsAffineOpen (L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂) := by
  let U₁ := L.homogeneousNonvanishingLocus d₁ t₁
  let t₂_U₁ : Γ(L.gradedSymmetricAlgebra.obj.X d₂, U₁) :=
    (L.gradedSymmetricAlgebra.obj.X d₂).presheaf.map U₁.leTop.op (t₂ d₂)
  have hcov (x : U₁) : ∃ r : Γ(X, U₁), (x : X) ∈ X.basicOpen r ∧
      IsAffineOpen (X.basicOpen r ⊓ L.homogeneousNonvanishingLocus d₂ t₂) := by
    obtain ⟨T, tr, hxT⟩ :=
      Scheme.Modules.exists_mem_trivialization (L.gradedSymmetricAlgebra.obj.X d₂) x.1
    obtain ⟨r, hr_le, hxr⟩ := h_aff₁.exists_basicOpen_le (⟨x.1, hxT⟩ : T) x.2
    let W := X.basicOpen r
    have hWU₁ : W ≤ U₁ := X.basicOpen_le r
    let f_W : Γ(X, W) := Scheme.Modules.trivializationCoordinate
      (L.gradedSymmetricAlgebra.obj.X d₂) tr (homOfLE hr_le)
      ((L.gradedSymmetricAlgebra.obj.X d₂).presheaf.map (homOfLE hWU₁).op t₂_U₁)
    have hbo : W ⊓ L.homogeneousNonvanishingLocus d₂ t₂ = X.basicOpen f_W := by
      have h1 : W ⊓ L.homogeneousNonvanishingLocus d₂ t₂ =
          (L.gradedSymmetricAlgebra.obj.X d₂).nonvanishingLocus
            ((L.gradedSymmetricAlgebra.obj.X d₂).presheaf.map (homOfLE hWU₁).op t₂_U₁) := by
        dsimp only [t₂_U₁]
        rw [← Functor.map_comp_apply, ← op_comp,
          Subsingleton.elim (homOfLE hWU₁ ≫ U₁.leTop) W.leTop,
          Scheme.Modules.nonvanishingLocus_map, homogeneousNonvanishingLocus_def]
      exact h1.trans (Scheme.Modules.nonvanishingLocus_eq_basicOpen tr (homOfLE hr_le) _)
    exact ⟨r, hxr, hbo.symm ▸ (h_aff₁.basicOpen r).basicOpen f_W⟩
  choose r hxr haff_r using hcov
  have hspan : Ideal.span (Set.range r) = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
    let pt : Spec Γ(X, U₁) := ⟨P, hPmax.isPrime⟩
    let y : X := h_aff₁.fromSpec.base pt
    have hyU₁ : y ∈ U₁ := h_aff₁.opensRange_fromSpec.le ⟨pt, rfl⟩
    let u : U₁ := ⟨y, hyU₁⟩
    have hy_bo : y ∈ X.basicOpen (r u) := hxr u
    have hpt_bo : pt ∈ h_aff₁.fromSpec ⁻¹ᵁ X.basicOpen (r u) := hy_bo
    rw [h_aff₁.fromSpec_preimage_basicOpen] at hpt_bo
    exact hpt_bo (hle (Ideal.subset_span ⟨u, rfl⟩))
  let W := U₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂
  let j : W ⟶ U₁ := homOfLE inf_le_left
  let sW : Set Γ(X, W) := Set.range fun u : U₁ ↦ X.presheaf.map j.op (r u)
  have hspanW : Ideal.span sW = ⊤ := by
    have himg : sW = (X.presheaf.map j.op).hom '' Set.range r := by
      ext g; simp [sW]
    rw [himg, ← Ideal.map_span, hspan, Ideal.map_top]
  refine isAffineOpen_of_isAffineOpen_basicOpen W sW hspanW ?_
  rintro _ ⟨u, rfl⟩
  rw [X.basicOpen_res, inf_right_comm, inf_eq_right.mpr (X.basicOpen_le (r u))]
  exact haff_r u

/-- Left overlap compatibility of homogeneous projective chart immersions: on
`X_{t₁ * t₂} = X_{t₁} ⊓ X_{t₂}`, the restriction of `ι_{L, t₁}` agrees with `ι_{L, t₁ * t₂}`. -/
theorem homOfLE_homogeneousProjChartImmersion_left [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) {t₁ t₂ : L.globalSectionRing}
    (ht₁ : t₁ ∈ L.globalSectionRingGrading d₁) (ht₂ : t₂ ∈ L.globalSectionRingGrading d₂)
    (h_aff₁ : IsAffineOpen (L.homogeneousNonvanishingLocus d₁ t₁))
    (h_aff₁₂ : IsAffineOpen (L.homogeneousNonvanishingLocus (d₁ + d₂) (t₁ * t₂))) :
    X.homOfLE ((L.homogeneousNonvanishingLocus_mul ht₁ ht₂).le.trans inf_le_left) ≫
        L.homogeneousProjChartImmersion hd₁ ht₁ h_aff₁ =
      L.homogeneousProjChartImmersion (hd₁.trans_le (Nat.le_add_right d₁ d₂))
        (SetLike.mul_mem_graded ht₁ ht₂) h_aff₁₂ := by
  let U₁ := L.homogeneousNonvanishingLocus d₁ t₁
  let U₁₂ := L.homogeneousNonvanishingLocus (d₁ + d₂) (t₁ * t₂)
  have hle : U₁₂ ≤ U₁ := (L.homogeneousNonvanishingLocus_mul ht₁ ht₂).le.trans inf_le_left
  have hmap_spec : X.homOfLE hle ≫ h_aff₁.isoSpec.hom =
      h_aff₁₂.isoSpec.hom ≫ Spec.map (X.presheaf.map (homOfLE hle).op) := by
    rw [← cancel_mono h_aff₁.fromSpec, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec,
      X.homOfLE_ι, Category.assoc, IsAffineOpen.map_fromSpec h_aff₁ h_aff₁₂ (homOfLE hle).op,
      IsAffineOpen.isoSpec_hom_fromSpec]
  have hcomm_cat :
      CommRingCat.ofHom (homogeneousLocalizationAwayRingEquiv L ht₁).toRingHom ≫
        X.presheaf.map (homOfLE hle).op =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap L.globalSectionRingGrading ht₂ rfl) ≫
        CommRingCat.ofHom
          (homogeneousLocalizationAwayRingEquiv L (SetLike.mul_mem_graded ht₁ ht₂)).toRingHom :=
    CommRingCat.hom_ext (L.map_homogeneousLocalizationAwayRingEquiv ht₁ ht₂ rfl)
  rw [homogeneousProjChartImmersion_def, homogeneousProjChartImmersion_def,
    ← Category.assoc (X.homOfLE hle), hmap_spec, Category.assoc, ← Spec.map_comp_assoc,
    hcomm_cat, Spec.map_comp_assoc, Proj.SpecMap_awayMap_awayι]

/-- Symmetric overlap compatibility: on `X_{t₁} ⊓ X_{t₂}`, the restrictions of `ι_{L, t₁}` and
`ι_{L, t₂}` coincide. -/
theorem homOfLE_homogeneousProjChartImmersion_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {t₁ t₂ : L.globalSectionRing}
    (ht₁ : t₁ ∈ L.globalSectionRingGrading d₁) (ht₂ : t₂ ∈ L.globalSectionRingGrading d₂)
    (h_aff₁ : IsAffineOpen (L.homogeneousNonvanishingLocus d₁ t₁))
    (h_aff₂ : IsAffineOpen (L.homogeneousNonvanishingLocus d₂ t₂)) :
    X.homOfLE (inf_le_left :
        L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂ ≤ _) ≫
      L.homogeneousProjChartImmersion hd₁ ht₁ h_aff₁ =
    X.homOfLE (inf_le_right :
        L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂ ≤ _) ≫
      L.homogeneousProjChartImmersion hd₂ ht₂ h_aff₂ := by
  have hinf_aff : IsAffineOpen
      (L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂) :=
    L.isAffineOpen_homogeneousNonvanishingLocus_inf h_aff₁
  have hcomm_inf :
      L.homogeneousNonvanishingLocus d₂ t₂ ⊓ L.homogeneousNonvanishingLocus d₁ t₁ =
        L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂ :=
    inf_comm _ _
  have haff₁₂ : IsAffineOpen (L.homogeneousNonvanishingLocus (d₁ + d₂) (t₁ * t₂)) :=
    (L.homogeneousNonvanishingLocus_mul ht₁ ht₂).symm ▸ hinf_aff
  have haff₂₁ : IsAffineOpen (L.homogeneousNonvanishingLocus (d₂ + d₁) (t₂ * t₁)) :=
    ((L.homogeneousNonvanishingLocus_mul ht₂ ht₁).trans hcomm_inf).symm ▸ hinf_aff
  have hl := L.homOfLE_homogeneousProjChartImmersion_left hd₁ ht₁ ht₂ h_aff₁ haff₁₂
  have hr := L.homOfLE_homogeneousProjChartImmersion_left hd₂ ht₂ ht₁ h_aff₂ haff₂₁
  let eL : (L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂).toScheme ≅
      (L.homogeneousNonvanishingLocus (d₁ + d₂) (t₁ * t₂)).toScheme :=
    X.isoOfEq (L.homogeneousNonvanishingLocus_mul ht₁ ht₂).symm
  let eR : (L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂).toScheme ≅
      (L.homogeneousNonvanishingLocus (d₂ + d₁) (t₂ * t₁)).toScheme :=
    X.isoOfEq ((L.homogeneousNonvanishingLocus_mul ht₂ ht₁).trans hcomm_inf).symm
  have hfacL : eL.hom ≫
      X.homOfLE ((L.homogeneousNonvanishingLocus_mul ht₁ ht₂).le.trans inf_le_left) =
      X.homOfLE inf_le_left := by
    rw [← cancel_mono (L.homogeneousNonvanishingLocus d₁ t₁).ι]
    simp [eL]
  have hfacR : eR.hom ≫
      X.homOfLE ((L.homogeneousNonvanishingLocus_mul ht₂ ht₁).le.trans inf_le_left) =
      X.homOfLE inf_le_right := by
    rw [← cancel_mono (L.homogeneousNonvanishingLocus d₂ t₂).ι]
    simp [eR]
  rw [← hfacL, Category.assoc, hl, ← hfacR, Category.assoc, hr]
  have hgen : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
      (x₁ x₂ : L.globalSectionRing) (hx : x₁ = x₂)
      (hx₁ : x₁ ∈ L.globalSectionRingGrading m₁) (hx₂ : x₂ ∈ L.globalSectionRingGrading m₂)
      (ha₁ : IsAffineOpen (L.homogeneousNonvanishingLocus m₁ x₁))
      (ha₂ : IsAffineOpen (L.homogeneousNonvanishingLocus m₂ x₂))
      (f₁ : (L.homogeneousNonvanishingLocus d₁ t₁ ⊓
          L.homogeneousNonvanishingLocus d₂ t₂).toScheme ⟶
        (L.homogeneousNonvanishingLocus m₁ x₁).toScheme)
      (f₂ : (L.homogeneousNonvanishingLocus d₁ t₁ ⊓
          L.homogeneousNonvanishingLocus d₂ t₂).toScheme ⟶
        (L.homogeneousNonvanishingLocus m₂ x₂).toScheme)
      (hf₁ : f₁ ≫ (L.homogeneousNonvanishingLocus m₁ x₁).ι =
        (L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂).ι)
      (hf₂ : f₂ ≫ (L.homogeneousNonvanishingLocus m₂ x₂).ι =
        (L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂).ι),
      f₁ ≫ L.homogeneousProjChartImmersion hm₁ hx₁ ha₁ =
        f₂ ≫ L.homogeneousProjChartImmersion hm₂ hx₂ ha₂ := by
    rintro m₁ _ rfl hm₁ hm₂ x₁ _ rfl hx₁ hx₂ ha₁ ha₂ f₁ f₂ hf₁ hf₂
    have hf : f₁ = f₂ := by
      rw [← cancel_mono (L.homogeneousNonvanishingLocus m₁ x₁).ι, hf₁, hf₂]
    rw [hf]
  exact hgen (d₁ + d₂) (d₂ + d₁) (add_comm d₁ d₂) _ _ (t₁ * t₂) (t₂ * t₁) (mul_comm t₁ t₂)
    _ _ haff₁₂ haff₂₁ eL.hom eR.hom (X.isoOfEq_hom_ι _) (X.isoOfEq_hom_ι _)

/-- Preimage of `Proj.basicOpen` under a single affine homogeneous chart immersion `ι_{L, t₀}`:
`ι_{L, t₀} ⁻¹ᵁ D_+(t) = X_{t₀}.ι ⁻¹ᵁ X_t`. -/
theorem homogeneousProjChartImmersion_preimage_basicOpen [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d₀ d : ℕ} (hd₀ : 0 < d₀) (hd : 0 < d)
    {t₀ t : L.globalSectionRing}
    (ht₀ : t₀ ∈ L.globalSectionRingGrading d₀) (ht : t ∈ L.globalSectionRingGrading d)
    (haff₀ : IsAffineOpen (L.homogeneousNonvanishingLocus d₀ t₀)) :
    L.homogeneousProjChartImmersion hd₀ ht₀ haff₀ ⁻¹ᵁ
      Proj.basicOpen L.globalSectionRingGrading t =
      (L.homogeneousNonvanishingLocus d₀ t₀).ι ⁻¹ᵁ L.homogeneousNonvanishingLocus d t := by
  let U₀ := L.homogeneousNonvanishingLocus d₀ t₀
  let elem := HomogeneousLocalization.Away.isLocalizationElem ht₀ ht
  let q : Γ(X, U₀) := homogeneousLocalizationAwayRingEquiv L ht₀ elem
  have hpre_away : Proj.awayι L.globalSectionRingGrading t₀ ht₀ hd₀ ⁻¹ᵁ
      Proj.basicOpen L.globalSectionRingGrading t = PrimeSpectrum.basicOpen elem :=
    Proj.awayι_preimage_basicOpen L.globalSectionRingGrading ht₀ hd₀ ht hd
  have hpre_spec : Spec.map (CommRingCat.ofHom
      (homogeneousLocalizationAwayRingEquiv L ht₀).toRingHom) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen elem :
          (Spec (.of (HomogeneousLocalization.Away L.globalSectionRingGrading t₀))).Opens) =
      (PrimeSpectrum.basicOpen q : (Spec Γ(X, U₀)).Opens) :=
    SpecMap_preimage_basicOpen
      (CommRingCat.ofHom (homogeneousLocalizationAwayRingEquiv L ht₀).toRingHom) elem
  have hpre_iso : haff₀.isoSpec.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen q : (Spec Γ(X, U₀)).Opens) =
      U₀.ι ⁻¹ᵁ X.basicOpen q :=
    Scheme.Opens.toSpecΓ_preimage_basicOpen U₀ q
  rw [homogeneousProjChartImmersion_def, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    hpre_away, hpre_spec, hpre_iso]
  have hdeg_comm : d₀ • d = d • d₀ := (nsmul_eq_mul d₀ d).trans
    ((Nat.mul_comm d₀ d).trans (nsmul_eq_mul d d₀).symm)
  have htd₀ : t ^ d₀ ∈ L.globalSectionRingGrading (d • d₀) :=
    hdeg_comm ▸ SetLike.pow_mem_graded d₀ ht
  have hq_eq : q • (L.gradedSymmetricAlgebra.obj.restrictGradedSections U₀.leTop t₀) ^ d =
      (L.gradedSymmetricAlgebra.obj.restrictGradedSections U₀.leTop t) ^ d₀ := by
    dsimp only [q, elem, HomogeneousLocalization.Away.isLocalizationElem]
    rw [homogeneousLocalizationAwayRingEquiv_mk]
    exact (L.homogeneousSectionRatio_smul_pow ht₀ d htd₀).trans (map_pow _ t d₀)
  have ht₀_U₀ : L.gradedSymmetricAlgebra.obj.restrictGradedSections U₀.leTop t₀ ∈
      L.gradedSectionRingGrading U₀ d₀ := by
    rw [← CommMon.restrictGradedSectionsGradedHom_apply, gradedSectionRingGrading_def]
    exact (L.gradedSymmetricAlgebra.obj.restrictGradedSectionsGradedHom U₀.leTop).map_mem ht₀
  have ht_U₀ : L.gradedSymmetricAlgebra.obj.restrictGradedSections U₀.leTop t ∈
      L.gradedSectionRingGrading U₀ d := by
    rw [← CommMon.restrictGradedSectionsGradedHom_apply, gradedSectionRingGrading_def]
    exact (L.gradedSymmetricAlgebra.obj.restrictGradedSectionsGradedHom U₀.leTop).map_mem ht
  obtain ⟨t₀_d, ht₀_d_pow, ht₀_d_nv⟩ :=
    L.nonvanishingLocus_pow_of_mem_gradedSectionRingGrading U₀ ht₀_U₀ d
  have ht₀_d_eq : (L.gradedSymmetricAlgebra.obj.X (d • d₀)).nonvanishingLocus t₀_d = U₀ := by
    rw [ht₀_d_nv, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne',
      CommMon.restrictGradedSections_apply, Scheme.Modules.nonvanishingLocus_map]
    exact inf_idem _
  obtain ⟨t_d₀, ht_d₀_pow, ht_d₀_nv⟩ :=
    L.nonvanishingLocus_pow_of_mem_gradedSectionRingGrading U₀ ht_U₀ d₀
  have ht_d₀_eq : (L.gradedSymmetricAlgebra.obj.X (d₀ • d)).nonvanishingLocus t_d₀ =
      U₀ ⊓ L.homogeneousNonvanishingLocus d t := by
    rw [ht_d₀_nv, ite_eq_right_iff.mpr fun h ↦ absurd h hd₀.ne',
      CommMon.restrictGradedSections_apply, Scheme.Modules.nonvanishingLocus_map,
      homogeneousNonvanishingLocus_def]
  have hcomp := congrArg (· (d • d₀)) hq_eq
  change (q • (L.gradedSymmetricAlgebra.obj.restrictGradedSections U₀.leTop t₀) ^ d) (d • d₀) =
    ((L.gradedSymmetricAlgebra.obj.restrictGradedSections U₀.leTop t) ^ d₀) (d • d₀) at hcomp
  rw [ht₀_d_pow, ← DirectSum.of_smul,
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U₀)), ht_d₀_pow] at hcomp
  have hnv_lhs : (L.gradedSymmetricAlgebra.obj.X (d • d₀)).nonvanishingLocus (q • t₀_d) =
      X.basicOpen q := by
    rw [Scheme.Modules.nonvanishingLocus_smul, ht₀_d_eq]
    exact inf_eq_left.mpr (X.basicOpen_le q)
  have hnv_rhs : (L.gradedSymmetricAlgebra.obj.X (d • d₀)).nonvanishingLocus
      (DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U₀)) (d₀ • d) t_d₀ (d • d₀)) =
      U₀ ⊓ L.homogeneousNonvanishingLocus d t := by
    refine Eq.trans ?_ ht_d₀_eq
    have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
        (w : Γ(L.gradedSymmetricAlgebra.obj.X m₁, U₀)),
        (L.gradedSymmetricAlgebra.obj.X m₂).nonvanishingLocus
          (DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U₀)) m₁ w m₂) =
        (L.gradedSymmetricAlgebra.obj.X m₁).nonvanishingLocus w := by
      rintro m₁ _ rfl w
      rw [DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U₀))]
    exact hcast (d₀ • d) (d • d₀) hdeg_comm t_d₀
  have hbo : X.basicOpen q = U₀ ⊓ L.homogeneousNonvanishingLocus d t :=
    hnv_lhs.symm.trans ((congrArg _ hcomp).trans hnv_rhs)
  ext y
  change y.1 ∈ X.basicOpen q ↔ y.1 ∈ L.homogeneousNonvanishingLocus d t
  rw [hbo]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨y.2, h⟩⟩

/-- Index type of all affine homogeneous nonvanishing charts `(d, t)` (`d > 0`, `t ∈ R(X, L)_d`,
`IsAffineOpen X_t`) of an invertible sheaf `L`. -/
private abbrev AffineHomogeneousChartIndex (L : InvertibleSheaf X) : Type u :=
  { dt : Σ _ : ℕ, L.globalSectionRing //
    0 < dt.1 ∧ dt.2 ∈ L.globalSectionRingGrading dt.1 ∧
      IsAffineOpen (L.homogeneousNonvanishingLocus dt.1 dt.2) }

private lemma iSup_affineHomogeneousChart_eq_top (L : InvertibleSheaf X) (hL : L.IsAmple) :
    (⨆ idx : AffineHomogeneousChartIndex L,
      L.homogeneousNonvanishingLocus idx.1.1 idx.1.2) = ⊤ := by
  refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
  obtain ⟨d, hd, hsec⟩ := (isAmple_iff.mp hL).exists_pos_forall_mk_eq x
  let L_d : InvertibleSheaf X := ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
  have hmk : LineBundleClass.mk L_d = LineBundleClass.mk L ^ d := by
    have hobj : L_d.obj = (L.symmetricPower d).obj := L.gradedSymmetricAlgebra_obj_X d
    exact (LineBundleClass.mk_eq_mk_iff.mpr ⟨eqToIso hobj⟩).trans (L.mk_symmetricPower d)
  obtain ⟨s₀, hxs₀, hs₀_aff⟩ := hsec L_d hmk
  let t : L.globalSectionRing :=
    DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d s₀
  have ht_mem : t ∈ L.globalSectionRingGrading d :=
    L.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading d s₀
  have hUt : L.homogeneousNonvanishingLocus d t = L_d.obj.nonvanishingLocus s₀ := by
    rw [homogeneousNonvanishingLocus_def,
      DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤))]
  exact ⟨⟨⟨d, t⟩, hd, ht_mem, hUt.symm ▸ hs₀_aff⟩, hUt.symm ▸ hxs₀⟩

private noncomputable def ampleHomogeneousOpenCover (L : InvertibleSheaf X) (hL : L.IsAmple) :
    X.OpenCover :=
  X.openCoverOfIsOpenCover
    (fun idx : AffineHomogeneousChartIndex L ↦
      L.homogeneousNonvanishingLocus idx.1.1 idx.1.2)
    (iSup_affineHomogeneousChart_eq_top L hL)

private theorem ampleHomogeneousOpenCover_glue_cond [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (idx₁ idx₂ : (ampleHomogeneousOpenCover L hL).I₀) :
    Limits.pullback.fst ((ampleHomogeneousOpenCover L hL).f idx₁)
        ((ampleHomogeneousOpenCover L hL).f idx₂) ≫
      L.homogeneousProjChartImmersion idx₁.2.1 idx₁.2.2.1 idx₁.2.2.2 =
    Limits.pullback.snd ((ampleHomogeneousOpenCover L hL).f idx₁)
        ((ampleHomogeneousOpenCover L hL).f idx₂) ≫
      L.homogeneousProjChartImmersion idx₂.2.1 idx₂.2.2.1 idx₂.2.2.2 := by
  let a₁ : AffineHomogeneousChartIndex L := idx₁
  let a₂ : AffineHomogeneousChartIndex L := idx₂
  let U₁ := L.homogeneousNonvanishingLocus a₁.1.1 a₁.1.2
  let U₂ := L.homogeneousNonvanishingLocus a₂.1.1 a₂.1.2
  let P := isPullback_opens_inf U₁ U₂
  refine (cancel_epi P.isoPullback.hom).mp ?_
  change P.isoPullback.hom ≫ Limits.pullback.fst _ _ ≫
      L.homogeneousProjChartImmersion a₁.2.1 a₁.2.2.1 a₁.2.2.2 =
    P.isoPullback.hom ≫ Limits.pullback.snd _ _ ≫
      L.homogeneousProjChartImmersion a₂.2.1 a₂.2.2.1 a₂.2.2.2
  rw [P.isoPullback_hom_fst_assoc, P.isoPullback_hom_snd_assoc]
  exact L.homOfLE_homogeneousProjChartImmersion_eq a₁.2.1 a₂.2.1 a₁.2.2.1 a₂.2.2.1
    a₁.2.2.2 a₂.2.2.2

/-- **Canonical quasi-compact open immersion into `Proj` for an ample invertible sheaf
(`thm:lb-section-ring-localization`(b))**: when `hL : L.IsAmple`, gluing the affine chart open
immersions $\iota_{\mathcal{L}, t} : X_t \to \mathrm{Proj}\,R(X, \mathcal{L})$ yields a canonical
quasi-compact open immersion $j_{\mathcal{L}} : X \hookrightarrow \mathrm{Proj}\,R(X, \mathcal{L})$.
-/
noncomputable def ampleOpenImmersionToProj (L : InvertibleSheaf X) (hL : L.IsAmple) :
    X ⟶ Proj L.globalSectionRingGrading :=
  let _ : CompactSpace X := (isAmple_iff.mp hL).compactSpace
  let _ : QuasiSeparatedSpace X := (isAmple_iff.mp hL).quasiSeparatedSpace
  (ampleHomogeneousOpenCover L hL).glueMorphisms
    (fun idx ↦ L.homogeneousProjChartImmersion idx.2.1 idx.2.2.1 idx.2.2.2)
    (ampleHomogeneousOpenCover_glue_cond L hL)

/-- On every affine homogeneous nonvanishing locus `X_t` (`t ∈ R(X, L)_d`, `d > 0`),
`ampleOpenImmersionToProj` restricts via `X_t.ι` to `homogeneousProjChartImmersion`. -/
@[reassoc]
theorem ampleOpenImmersionToProj_comp_ι [hc : CompactSpace X] [hq : QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (hL : L.IsAmple) {d : ℕ}
    (hd : 0 < d) {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    (L.homogeneousNonvanishingLocus d t).ι ≫ ampleOpenImmersionToProj L hL =
      L.homogeneousProjChartImmersion hd ht h_aff := by
  obtain rfl : hc = (isAmple_iff.mp hL).compactSpace := Subsingleton.elim _ _
  obtain rfl : hq = (isAmple_iff.mp hL).quasiSeparatedSpace := Subsingleton.elim _ _
  let idx : AffineHomogeneousChartIndex L := ⟨⟨d, t⟩, hd, ht, h_aff⟩
  exact (ampleHomogeneousOpenCover L hL).ι_glueMorphisms
    (fun i ↦ @homogeneousProjChartImmersion X (isAmple_iff.mp hL).compactSpace
      (isAmple_iff.mp hL).quasiSeparatedSpace L i.1.1 i.2.1 i.1.2 i.2.2.1 i.2.2.2)
    (@ampleHomogeneousOpenCover_glue_cond X (isAmple_iff.mp hL).compactSpace
      (isAmple_iff.mp hL).quasiSeparatedSpace L hL) idx

/-- For every positive-degree homogeneous element `t ∈ R(X, L)_d` (`d > 0`), the preimage of
`Proj.basicOpen L.globalSectionRingGrading t` under `ampleOpenImmersionToProj L hL` equals `X_t`. -/
theorem ampleOpenImmersionToProj_preimage_basicOpen (L : InvertibleSheaf X) (hL : L.IsAmple)
    {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) :
    ampleOpenImmersionToProj L hL ⁻¹ᵁ Proj.basicOpen L.globalSectionRingGrading t =
      L.homogeneousNonvanishingLocus d t := by
  have : CompactSpace X := (isAmple_iff.mp hL).compactSpace
  have : QuasiSeparatedSpace X := (isAmple_iff.mp hL).quasiSeparatedSpace
  ext x
  obtain ⟨idx, y, rfl⟩ := (ampleHomogeneousOpenCover L hL).exists_eq x
  let a : AffineHomogeneousChartIndex L := idx
  have hpre := L.homogeneousProjChartImmersion_preimage_basicOpen
    a.2.1 hd a.2.2.1 ht a.2.2.2
  have hmem := SetLike.ext_iff.mp hpre y
  dsimp only [ampleHomogeneousOpenCover, Scheme.openCoverOfIsOpenCover_f] at *
  change ((L.homogeneousNonvanishingLocus a.1.1 a.1.2).ι ≫
      ampleOpenImmersionToProj L hL) y ∈
    Proj.basicOpen L.globalSectionRingGrading t ↔
    (L.homogeneousNonvanishingLocus a.1.1 a.1.2).ι y ∈
      L.homogeneousNonvanishingLocus d t
  rw [ampleOpenImmersionToProj_comp_ι L hL a.2.1 a.2.2.1 a.2.2.2]
  exact hmem

/-- Over every affine homogeneous nonvanishing locus `X_t` (`t ∈ R(X, L)_d`, `d > 0`),
`ampleOpenImmersionToProj` restricts over `D_+(t)` to `homogeneousProjChartIso`. -/
theorem ampleOpenImmersionToProj_morphismRestrict [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    (ampleOpenImmersionToProj L hL) ∣_ Proj.basicOpen L.globalSectionRingGrading t =
      (X.isoOfEq (ampleOpenImmersionToProj_preimage_basicOpen L hL hd ht)).hom ≫
        (homogeneousProjChartIso L hd ht h_aff).hom := by
  rw [← cancel_mono (Proj.basicOpen L.globalSectionRingGrading t).ι, morphismRestrict_ι,
    Category.assoc, homogeneousProjChartIso_hom_ι,
    ← Scheme.isoOfEq_hom_ι X (ampleOpenImmersionToProj_preimage_basicOpen L hL hd ht),
    Category.assoc, ampleOpenImmersionToProj_comp_ι L hL hd ht h_aff]

/-- Over every affine homogeneous nonvanishing locus `X_t` (`t ∈ R(X, L)_d`, `d > 0`), the
morphism restriction `(ampleOpenImmersionToProj L hL) ∣_ D_+(t)` is an isomorphism. -/
theorem isIso_ampleOpenImmersionToProj_morphismRestrict (L : InvertibleSheaf X) (hL : L.IsAmple)
    {d : ℕ} (hd : 0 < d) {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d)
    (h_aff : IsAffineOpen (L.homogeneousNonvanishingLocus d t)) :
    IsIso ((ampleOpenImmersionToProj L hL) ∣_ Proj.basicOpen L.globalSectionRingGrading t) := by
  have : CompactSpace X := (isAmple_iff.mp hL).compactSpace
  have : QuasiSeparatedSpace X := (isAmple_iff.mp hL).quasiSeparatedSpace
  rw [ampleOpenImmersionToProj_morphismRestrict L hL hd ht h_aff]
  infer_instance

/-- When `hL : L.IsAmple`, `ampleOpenImmersionToProj L hL` is an open immersion. -/
instance isOpenImmersion_ampleOpenImmersionToProj (L : InvertibleSheaf X) (hL : L.IsAmple) :
    IsOpenImmersion (ampleOpenImmersionToProj L hL) := by
  let U : AffineHomogeneousChartIndex L → (Proj L.globalSectionRingGrading).Opens :=
    fun idx ↦ Proj.basicOpen L.globalSectionRingGrading idx.1.2
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion) U ?_ fun idx ↦ ?_
  · rintro _ ⟨x, rfl⟩
    have hx_top : x ∈ (⨆ idx : AffineHomogeneousChartIndex L,
        L.homogeneousNonvanishingLocus idx.1.1 idx.1.2) := by
      rw [iSup_affineHomogeneousChart_eq_top L hL]
      trivial
    obtain ⟨idx, hx_idx⟩ := Opens.mem_iSup.mp hx_top
    rw [← ampleOpenImmersionToProj_preimage_basicOpen L hL idx.2.1 idx.2.2.1] at hx_idx
    exact Opens.mem_iSup.mpr ⟨idx, hx_idx⟩
  · have := isIso_ampleOpenImmersionToProj_morphismRestrict L hL idx.2.1 idx.2.2.1 idx.2.2.2
    infer_instance

/-- When `hL : L.IsAmple`, `ampleOpenImmersionToProj L hL` is quasi-compact. -/
instance quasiCompact_ampleOpenImmersionToProj (L : InvertibleSheaf X) (hL : L.IsAmple) :
    QuasiCompact (ampleOpenImmersionToProj L hL) := by
  have := (isAmple_iff.mp hL).compactSpace
  exact quasiCompact_of_compactSpace (ampleOpenImmersionToProj L hL)

end ProjOpenImmersion

/-! ### Domain-authentic nontriviality witnesses -/

section Witnesses

/-- On the projective line `ℙ¹_K` over any field `K`, the target projective scheme
`Proj (ℒ(1).globalSectionRingGrading)` of the ample open immersion of `𝒪(1)` is nontrivial. -/
scoped instance instNontrivialProjGlobalSectionRingProjectiveLine (K : Type u) [Field K] :
    Nontrivial
      (Proj (globalSectionRingGrading
        (⟨Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1, inferInstance⟩ :
            InvertibleSheaf (projectiveLine K)))) := by
  let P1 := projectiveLine K
  let L1 : InvertibleSheaf P1 :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1,
      inferInstance⟩
  have hL1 : L1.IsAmple := isAmple_iff.mpr (projectiveLine.isAmple_twistingSheaf_one K)
  let j := ampleOpenImmersionToProj L1 hL1
  let pt₀ : Spec (.of (Polynomial K)) :=
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))).base default
  refine ⟨⟨j.base ((projectiveLine.polynomialChartι K 0).base pt₀),
    j.base (projectiveLine.infinity K), fun heq ↦ ?_⟩⟩
  have hinj := j.isOpenEmbedding.injective heq
  exact projectiveLine.infinity_notMem_range_polynomialChartι K ⟨pt₀, hinj⟩

end Witnesses

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end
