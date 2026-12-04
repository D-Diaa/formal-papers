module

public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Basic

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Tautological Evaluation Epimorphisms, Global Generation, and Relative Ampleness

For a graded quasi-coherent algebra `A` on a scheme `X`, this module establishes the universal
tautological evaluation epimorphisms and the affine-local global generation and ampleness of the
twisting sheaves `𝒪_{Proj_X(A)}(n)` on `A.relativeProj`:

* The tautological evaluation `p_A^* A_1 ⟶ 𝒪_{Proj_X(A)}(1)` is an epimorphism whenever degree-one
  standard opens cover every chart of `A`, and `p_A^* A_j ⟶ 𝒪_{Proj_X(A)}(n)` is an epimorphism for
  all `j > 0` with `(j : ℤ) = n` when `A` is generated in degree one.
* When `A` is generated in degree one, `𝒪_{Proj_X(A)}(n)` (`n : ℕ`) is globally generated on every
  affine-base preimage `p_A⁻¹(U)` (and globally on `Proj_X(A)` when `X` is affine). If moreover
  `⨁ k, Γ(A_k, U)` is finitely generated over `Γ(A₀, U)` on every affine open `U`, then
  `[𝒪_{Proj_X(A)}(n)]` (`n > 0`) is ample on `p_A⁻¹(U)` (and globally when `X` is affine).
* Over `Spec ℚ` for the rank-two trivial symmetric algebra (`Proj_X(A) ≅ ℙ¹_ℚ`), the twists
  `n = 1`, `0`, `-1` sharply separate global generation and ampleness.

## Main declarations

* `CategoryTheory.CommMon.relChartOpen`, `CategoryTheory.CommMon.relChartSection`,
  `CategoryTheory.CommMon.relChartRes`: affine-chart restriction helpers for sections of
  `𝒪_{Proj_X(A)}(n)` and regular functions on `Proj_X(A)`.
* `AlgebraicGeometry.Proj.toTwistingSheaf_pow_eq_chartGenerator`,
  `AlgebraicGeometry.Proj.smul_toTwistingSheaf_eq_of_chartSectionsLinearEquiv_symm`: affine-chart
  identification of degree-`j` power sections with chart basis generators.
* `CategoryTheory.CommMon.epi_pullbackToRelativeProjTwistingSheaf_one_of_iSup_eq_top`,
  `CategoryTheory.CommMon.epi_pullbackToRelativeProjTwistingSheaf_of_pos`: universal tautological
  evaluation epimorphisms.
* `CategoryTheory.CommMon.isGloballyGenerated_restrict_relativeProjTwistingInvertibleSheaf`,
  `CategoryTheory.CommMon.isGloballyGenerated_relativeProjTwistingInvertibleSheaf`,
  `CategoryTheory.CommMon.isAmple_pullback_preimage_relativeProjTwistingClass`,
  `CategoryTheory.CommMon.isAmple_relativeProjTwistingClass`: affine-local and affine-base global
  generation and ampleness of twisting sheaves.
* `CategoryTheory.CommMon.isGloballyGenerated_and_isAmple_specRatRankTwo_one`,
  `CategoryTheory.CommMon.isGloballyGenerated_and_not_isAmple_specRatRankTwo_zero`,
  `CategoryTheory.CommMon.not_isGloballyGenerated_and_not_isAmple_specRatRankTwo_neg_one`,
  `CategoryTheory.CommMon.positivity_trichotomy_specRatRankTwo`: three-way separating positivity
  witness over `Spec ℚ`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry DirectSum Opposite TopologicalSpace

universe u

namespace CategoryTheory.CommMon

/-! ### Universal tautological epimorphisms, global generation, and relative ampleness -/

section TautologicalEpiAndPositivity

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

/-- Preimage of an open subset `W ⊆ Proj_X(A)` along the affine-chart immersion
`Proj (⨁ k, Γ(A_k, U)) ⟶ Proj_X(A)`. -/
noncomputable abbrev relChartOpen (W : A.relativeProj.Opens) (U : X.AffineZariskiSite) :
    (Proj (A.gradedSectionsGrading U.toOpens)).Opens :=
  colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ W

/-- Restriction of a section of `𝒪_{Proj_X(A)}(n)` on `W` to the affine chart
`Proj (⨁ k, Γ(A_k, U))` via the gluing projection `π U`. -/
noncomputable def relChartSection {W : A.relativeProj.Opens} (n : ℤ)
    (U : X.AffineZariskiSite) (s : Γ(A.relativeProjTwistingSheaf n, W)) :
    Γ(Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) n, relChartOpen A W U) :=
  ((A.relativeProjTwistingSheafGlueData n).π U).app W s

/-- Definitional expansion of `CategoryTheory.CommMon.relChartSection`. -/
theorem relChartSection_def {W : A.relativeProj.Opens} (n : ℤ)
    (U : X.AffineZariskiSite) (s : Γ(A.relativeProjTwistingSheaf n, W)) :
    relChartSection A n U s = ((A.relativeProjTwistingSheafGlueData n).π U).app W s := by rfl

/-- Pullback of a regular function on `W ⊆ Proj_X(A)` along the affine-chart immersion
`Proj (⨁ k, Γ(A_k, U)) ⟶ Proj_X(A)`. -/
noncomputable def relChartRes {W : A.relativeProj.Opens} (U : X.AffineZariskiSite)
    (r : Γ(A.relativeProj, W)) :
    Γ(Proj (A.gradedSectionsGrading U.toOpens), relChartOpen A W U) :=
  (colimit.ι A.relativeProjGluingData.functor U).app W r

/-- Definitional expansion of `CategoryTheory.CommMon.relChartRes`. -/
theorem relChartRes_def {W : A.relativeProj.Opens} (U : X.AffineZariskiSite)
    (r : Γ(A.relativeProj, W)) :
    relChartRes A U r = (colimit.ι A.relativeProjGluingData.functor U).app W r := by rfl

/-- `relChartSection` is semilinear over `relChartRes` with respect to scalar multiplication by
regular functions on `W`. -/
@[simp]
theorem relChartSection_smul {W : A.relativeProj.Opens} (n : ℤ) (U : X.AffineZariskiSite)
    (r : Γ(A.relativeProj, W)) (s : Γ(A.relativeProjTwistingSheaf n, W)) :
    relChartSection A n U (r • s) = relChartRes A U r • relChartSection A n U s :=
  Scheme.Modules.Hom.app_smul _ r s

/-- `relChartSection` commutes with restriction along open inclusions `W' ⟶ W` in `Proj_X(A)`. -/
theorem relChartSection_res {W W' : A.relativeProj.Opens} (n : ℤ) (U : X.AffineZariskiSite)
    (i : W' ⟶ W) (s : Γ(A.relativeProjTwistingSheaf n, W)) :
    relChartSection A n U ((A.relativeProjTwistingSheaf n).presheaf.map i.op s) =
      (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) n).presheaf.map
        ((Opens.map (colimit.ι A.relativeProjGluingData.functor U).base).map i).op
        (relChartSection A n U s) :=
  NatTrans.naturality_apply ((A.relativeProjTwistingSheafGlueData n).π U).mapPresheaf i.op s

/-- When `W` is contained in the open image of the chart over `U`, `relChartRes` is bijective on
sections over `W`. -/
theorem bijective_relChartRes {W : A.relativeProj.Opens} (U : X.AffineZariskiSite)
    (hW : W ≤ (colimit.ι A.relativeProjGluingData.functor U).opensRange) :
    Function.Bijective (relChartRes A U (W := W)) := by
  have : IsOpenImmersion (colimit.ι A.relativeProjGluingData.functor U) :=
    A.isOpenImmersion_relativeProjCover_f U
  have : IsIso ((colimit.ι A.relativeProjGluingData.functor U).app W) :=
    (colimit.ι A.relativeProjGluingData.functor U).isIso_app W hW
  exact ConcreteCategory.bijective_of_isIso ((colimit.ι A.relativeProjGluingData.functor U).app W)

/-- When `W` is contained in the open image of the chart over `U`, `relChartSection` is bijective
on sections of `𝒪_{Proj_X(A)}(n)` over `W`. -/
theorem bijective_relChartSection {W : A.relativeProj.Opens} (n : ℤ) (U : X.AffineZariskiSite)
    (hW : W ≤ (colimit.ι A.relativeProjGluingData.functor U).opensRange) :
    Function.Bijective (relChartSection A n U (W := W)) :=
  (A.relativeProjTwistingSheafGlueData n).bijective_π_app
    (A.bijective_relativeProjTwistingSheafGlueData_map_app n) hW

private lemma relChartSection_pullbackToRelativeProjTwistingSheaf_res {j : ℕ} {n : ℤ}
    (h : (j : ℤ) = n) (U : X.AffineZariskiSite)
    {W' : A.relativeProj.Opens} (i : W' ⟶ A.relativeProjToBase ⁻¹ᵁ U.toOpens)
    (a : Γ(A.X j, U.toOpens)) :
    relChartSection A n U ((A.pullbackToRelativeProjTwistingSheaf h).app W'
        (((Scheme.Modules.pullback A.relativeProjToBase).obj (A.X j)).presheaf.map i.op
          (A.relativeProjToBase.pullbackSections (A.X j) U.toOpens a))) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) h
        (relChartOpen A W' U) ⟨DirectSum.of _ j a, A.of_mem_gradedSectionsGrading j a⟩ := by
  have hnat : (A.pullbackToRelativeProjTwistingSheaf h).app W'
        (((Scheme.Modules.pullback A.relativeProjToBase).obj (A.X j)).presheaf.map i.op
          (A.relativeProjToBase.pullbackSections (A.X j) U.toOpens a)) =
      (A.relativeProjTwistingSheaf n).presheaf.map i.op
        ((A.pullbackToRelativeProjTwistingSheaf h).app (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
          (A.relativeProjToBase.pullbackSections (A.X j) U.toOpens a)) :=
    NatTrans.naturality_apply (A.pullbackToRelativeProjTwistingSheaf h).mapPresheaf i.op
      (A.relativeProjToBase.pullbackSections (A.X j) U.toOpens a)
  refine (congrArg (relChartSection A n U) hnat).trans ?_
  refine (relChartSection_res A n U i _).trans ?_
  refine (congrArg _
    (A.π_app_pullbackToRelativeProjTwistingSheaf_app_pullbackSections h U a)).trans ?_
  exact Proj.res_toTwistingSheaf h _ _

/-- On any open subset `V ≤ D_+(g)` of `Proj 𝒜`, the canonical section of `𝒪(n)` attached to a
degree-`j` element `r = g ^ j` (`(j : ℤ) = n`) equals the local chart generator of `𝒪(n)` on `V`. -/
theorem _root_.AlgebraicGeometry.Proj.toTwistingSheaf_pow_eq_chartGenerator
    {R : Type u} {σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {j : ℕ} {n : ℤ} (h : (j : ℤ) = n)
    (g : 𝒜 1) {r : 𝒜 j} (hr : (r : R) = (g : R) ^ j)
    {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 (g : R)) :
    Proj.toTwistingSheaf 𝒜 h V r =
      Proj.twistingSheaf.chartGenerator n (g : R) g.2 V hV := by
  subst h
  have hbasic := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := 𝒜) j r g.2
  have hone : HomogeneousLocalization.Away.mk 𝒜 g.2 j (r : R)
      (by simpa only [smul_eq_mul, mul_one] using r.2) = 1 := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers (g : R))
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
    change Localization.mk (r : R) ⟨(g : R) ^ j,
      Submonoid.pow_mem _ (Submonoid.mem_powers (g : R)) j⟩ = 1
    rw [hr]
    exact Localization.mk_self ⟨(g : R) ^ j,
      Submonoid.pow_mem _ (Submonoid.mem_powers (g : R)) j⟩
  rw [hone, map_one, one_smul] at hbasic
  have hres := congrArg ((Proj.twistingSheaf 𝒜 (j : ℤ)).presheaf.map (homOfLE hV).op) hbasic
  rwa [Proj.res_toTwistingSheaf, Proj.twistingSheaf.res_chartGenerator] at hres

/-- Multiplying `Proj.toTwistingSheaf 𝒜 h V r` (for `r = g ^ j`, `(j : ℤ) = n`) by the coordinate
of `s` under `chartSectionsLinearEquiv.symm` recovers `s` on `V ≤ D_+(g)`. -/
theorem _root_.AlgebraicGeometry.Proj.smul_toTwistingSheaf_eq_of_chartSectionsLinearEquiv_symm
    {R : Type u} {σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {j : ℕ} {n : ℤ} (h : (j : ℤ) = n)
    (g : 𝒜 1) {r : 𝒜 j} (hr : (r : R) = (g : R) ^ j)
    {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 (g : R))
    (c : Γ(Proj 𝒜, V)) (s : Γ(Proj.twistingSheaf 𝒜 n, V))
    (hc : c = (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) n (g : R) g.2 V hV).symm s) :
    c • Proj.toTwistingSheaf 𝒜 h V r = s := by
  rw [Proj.toTwistingSheaf_pow_eq_chartGenerator h g hr hV, hc,
    ← Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
  exact (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) n (g : R) g.2 V hV).apply_symm_apply s

private theorem epi_pullbackToRelativeProjTwistingSheaf_aux {j : ℕ} {n : ℤ} (hj : 0 < j)
    (h : (j : ℤ) = n)
    (hcov : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤) :
    Epi (A.pullbackToRelativeProjTwistingSheaf h) := by
  let P := A.relativeProj
  let p := A.relativeProjToBase
  let ψ := A.pullbackToRelativeProjTwistingSheaf h
  have : CategoryTheory.Sheaf.IsLocallySurjective
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf P).map ψ) := by
    constructor
    intro W₀ s₀ x hxW₀
    obtain ⟨U, y, hyx⟩ := A.relativeProjCover.exists_eq x
    let 𝒜 := A.gradedSectionsGrading U.toOpens
    have hy_top : y ∈ (⊤ : (Proj 𝒜).Opens) := Opens.mem_top y
    rw [← hcov U.toOpens U.2] at hy_top
    obtain ⟨f, hyf⟩ := Opens.mem_iSup.mp hy_top
    have hfj_mem : (f : ⨁ k, Γ(A.X k, U.toOpens)) ^ j ∈ 𝒜 j := by
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded j f.2
    obtain ⟨aj, haj⟩ := DirectSum.mem_summand.mp hfj_mem
    let rj : 𝒜 j := ⟨DirectSum.of _ j aj, A.of_mem_gradedSectionsGrading j aj⟩
    have hrj_eq : (rj : ⨁ k, Γ(A.X k, U.toOpens)) = (f : ⨁ k, Γ(A.X k, U.toOpens)) ^ j := haj
    have hy_pow : y ∈ Proj.basicOpen 𝒜 ((f : ⨁ k, Γ(A.X k, U.toOpens)) ^ j) := by
      rwa [Proj.basicOpen_pow 𝒜 (f : ⨁ k, Γ(A.X k, U.toOpens)) j hj]
    let Df : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (f : ⨁ k, Γ(A.X k, U.toOpens))
    let ιU : Proj 𝒜 ⟶ P := colimit.ι A.relativeProjGluingData.functor U
    have : IsOpenImmersion ιU := A.isOpenImmersion_relativeProjCover_f U
    let W : P.Opens := ιU ''ᵁ Df
    have hxW : x ∈ W := by
      refine hyx ▸ ⟨y, ?_, rfl⟩
      rwa [Proj.basicOpen_pow 𝒜 (f : ⨁ k, Γ(A.X k, U.toOpens)) j hj] at hy_pow
    have hWU : W ≤ p ⁻¹ᵁ U.toOpens := by
      rintro _ ⟨z, -, rfl⟩
      have hfac := A.relativeProjCover_f_relativeProjToBase U
      have hz : ((A.relativeProjCover.f U ≫ A.relativeProjToBase).base z) ∈ U.toOpens := by
        rw [hfac]
        exact U.2.opensRange_fromSpec.le ⟨(Proj.toSpecCoeff 𝒜).base z, rfl⟩
      exact hz
    let W' : P.Opens := W₀ ⊓ W
    have hxW' : x ∈ W' := ⟨hxW₀, hxW⟩
    let iW₀ : W' ⟶ W₀ := homOfLE inf_le_left
    let iUW' : W' ⟶ p ⁻¹ᵁ U.toOpens := homOfLE (inf_le_right.trans hWU)
    let Vc : (Proj 𝒜).Opens := relChartOpen A W' U
    have hVc_le : Vc ≤ Df := by
      intro z hz
      obtain ⟨z', hz', heq⟩ := hz.2
      exact (ιU.isOpenEmbedding.injective heq) ▸ hz'
    have hW'_range : W' ≤ ιU.opensRange :=
      inf_le_right.trans (Set.image_subset_range _ _)
    have hbij_reg : Function.Bijective (relChartRes A U (W := W')) :=
      bijective_relChartRes A U hW'_range
    have hbij_π : Function.Bijective (relChartSection A n U (W := W')) :=
      bijective_relChartSection A n U hW'_range
    let s_W' : Γ(A.relativeProjTwistingSheaf n, W') :=
      (A.relativeProjTwistingSheaf n).presheaf.map iW₀.op s₀
    let s_chart : Γ(Proj.twistingSheaf 𝒜 n, Vc) := relChartSection A n U s_W'
    let r_chart : Γ(Proj 𝒜, Vc) :=
      (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) n f.1 f.2 Vc hVc_le).symm s_chart
    obtain ⟨r_P, hr_P⟩ := hbij_reg.2 r_chart
    let t : Γ((Scheme.Modules.pullback p).obj (A.X j), W') :=
      r_P • ((Scheme.Modules.pullback p).obj (A.X j)).presheaf.map iUW'.op
        (p.pullbackSections (A.X j) U.toOpens aj)
    refine ⟨W', iW₀, ⟨t, ?_⟩, hxW'⟩
    apply hbij_π.1
    refine (congrArg (relChartSection A n U) (Scheme.Modules.Hom.app_smul ψ r_P _)).trans ?_
    refine (relChartSection_smul A n U r_P _).trans ?_
    refine (congrArg₂ (· • ·) hr_P
      (relChartSection_pullbackToRelativeProjTwistingSheaf_res A h U iUW' aj)).trans ?_
    exact Proj.smul_toTwistingSheaf_eq_of_chartSectionsLinearEquiv_symm h f hrj_eq hVc_le
      r_chart s_chart rfl
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf P).epi_of_epi_map
    (CategoryTheory.Sheaf.epi_of_isLocallySurjective _)

/-- **Universal tautological epimorphism in degree one.** If over every affine open `U` of `X` the
standard opens `D_+(f)` (`f ∈ Γ(A₁, U)`) cover `Proj (⨁ k, Γ(A_k, U))`, then the tautological
evaluation morphism `p_A^* A_1 ⟶ 𝒪_{Proj_X(A)}(1)` is an epimorphism of `𝒪_{Proj_X(A)}`-modules. -/
theorem epi_pullbackToRelativeProjTwistingSheaf_one_of_iSup_eq_top
    (hcov : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤) :
    Epi (A.pullbackToRelativeProjTwistingSheaf (@Nat.cast_one ℤ _)) :=
  epi_pullbackToRelativeProjTwistingSheaf_aux A Nat.one_pos (@Nat.cast_one ℤ _) hcov

/-- **Universal tautological epimorphism in all positive degrees.** When `A` is generated in degree
one, for every positive integer `j > 0` and `n : ℤ` with `(j : ℤ) = n`, the tautological evaluation
morphism `p_A^* A_j ⟶ 𝒪_{Proj_X(A)}(n)` is an epimorphism of `𝒪_{Proj_X(A)}`-modules. -/
theorem epi_pullbackToRelativeProjTwistingSheaf_of_pos (hA : A.IsGeneratedInDegreeOne)
    {j : ℕ} {n : ℤ} (hj : 0 < j) (h : (j : ℤ) = n) :
    Epi (A.pullbackToRelativeProjTwistingSheaf h) :=
  epi_pullbackToRelativeProjTwistingSheaf_aux A hj h fun U hU ↦
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp hA U hU)

private lemma isGloballyGenerated_pullback {Y₁ Y₂ : Scheme.{u}} (f : Y₁ ⟶ Y₂)
    {L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y₂} (hL : L.IsGloballyGenerated) :
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L).IsGloballyGenerated := by
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff] at hL ⊢
  intro y
  obtain ⟨s, hfy⟩ := hL (f.base y)
  have hs : ((Scheme.Modules.pullback f).obj L.obj).nonvanishingLocus
      (f.pullbackSections L.obj ⊤ s) = f ⁻¹ᵁ L.obj.nonvanishingLocus s :=
    Scheme.Modules.nonvanishingLocus_pullbackSections f L.obj ⊤ s
  exact ⟨f.pullbackSections L.obj ⊤ s, hs.symm ▸ hfy⟩

private noncomputable def chartPreimageIso (U' : X.AffineZariskiSite) :
    Proj (A.gradedSectionsGrading U'.toOpens) ≅
      (A.relativeProjToBase ⁻¹ᵁ U'.toOpens).toScheme :=
  (A.relativeProjCover.f U').isoOpensRange ≪≫
    A.relativeProj.isoOfEq (A.relativeProjToBase_preimage U').symm

private lemma chartPreimageIso_hom_ι (U' : X.AffineZariskiSite) :
    (chartPreimageIso A U').hom ≫ (A.relativeProjToBase ⁻¹ᵁ U'.toOpens).ι =
      A.relativeProjCover.f U' :=
  (Category.assoc _ _ _).trans
    ((congrArg ((A.relativeProjCover.f U').isoOpensRange.hom ≫ ·)
        (Scheme.isoOfEq_hom_ι _ _)).trans
      (A.relativeProjCover.f U').isoOpensRange_hom_ι)

private noncomputable def pullbackChartPreimageTwistingIso (U' : X.AffineZariskiSite)
    (n : ℤ) :
    (Scheme.Modules.pullback (chartPreimageIso A U').hom).obj
        ((Scheme.Modules.pullback (A.relativeProjToBase ⁻¹ᵁ U'.toOpens).ι).obj
          (A.relativeProjTwistingSheaf n)) ≅
      Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) n :=
  (Scheme.Modules.pullbackComp (chartPreimageIso A U').hom
      (A.relativeProjToBase ⁻¹ᵁ U'.toOpens).ι).app
      (A.relativeProjTwistingSheaf n) ≪≫
    (Scheme.Modules.pullbackCongr (chartPreimageIso_hom_ι A U')).app
      (A.relativeProjTwistingSheaf n) ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U')).app
      (A.relativeProjTwistingSheaf n)).symm ≪≫
    A.restrictRelativeProjTwistingSheafIso n U'

/-- **Affine-local global generation of nonnegative twisting sheaves.** When `A` is generated in
degree one, for every affine open `U` of `X` and every `n : ℕ`, the restriction of
`𝒪_{Proj_X(A)}(n)` to `p_A⁻¹(U)` is globally generated. -/
theorem isGloballyGenerated_restrict_relativeProjTwistingInvertibleSheaf
    (hA : A.IsGeneratedInDegreeOne) {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ) :
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (A.relativeProjToBase ⁻¹ᵁ U).ι).obj
      (A.relativeProjTwistingInvertibleSheaf hA n)).IsGloballyGenerated := by
  let V := A.relativeProjToBase ⁻¹ᵁ U
  let LV := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback V.ι).obj
    (A.relativeProjTwistingInvertibleSheaf hA n)
  let e := chartPreimageIso A (⟨U, hU⟩ : X.AffineZariskiSite)
  have hcov : ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤ :=
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp hA U hU)
  have hProj : TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated
      ⟨Proj.twistingSheaf (A.gradedSectionsGrading U) n,
        Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (fun f : A.gradedSectionsGrading U 1 ↦ (f : ⨁ k, Γ(A.X k, U)))
          (fun f ↦ f.2) hcov n⟩ :=
    Proj.isGloballyGenerated_twistingSheaf
      (fun f : A.gradedSectionsGrading U 1 ↦ (f : ⨁ k, Γ(A.X k, U)))
      (fun f ↦ f.2) hcov n
  have hPullHom : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj
      LV).IsGloballyGenerated :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_of_iso
      (pullbackChartPreimageTwistingIso A (⟨U, hU⟩ : X.AffineZariskiSite) n)).mpr hProj
  have hPullInv : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj LV)).IsGloballyGenerated :=
    isGloballyGenerated_pullback e.inv hPullHom
  exact (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_of_iso
    ((Scheme.Modules.pullbackComp e.inv e.hom).app LV.obj ≪≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id).app LV.obj ≪≫
      (Scheme.Modules.pullbackId V.toScheme).app LV.obj)).mp hPullInv

/-- **Global generation of nonnegative twisting sheaves over an affine base.** When `X` is affine
and `A` is generated in degree one, `𝒪_{Proj_X(A)}(n)` is globally generated on `Proj_X(A)` for
every `n : ℕ`. -/
theorem isGloballyGenerated_relativeProjTwistingInvertibleSheaf [IsAffine X]
    (hA : A.IsGeneratedInDegreeOne) (n : ℕ) :
    (A.relativeProjTwistingInvertibleSheaf hA n).IsGloballyGenerated := by
  let L := A.relativeProjTwistingInvertibleSheaf hA n
  have htop := A.isGloballyGenerated_restrict_relativeProjTwistingInvertibleSheaf hA
    (isAffineOpen_top X) n
  have hinv := isGloballyGenerated_pullback A.relativeProj.topIso.inv htop
  have hfac : A.relativeProj.topIso.inv ≫ (A.relativeProjToBase ⁻¹ᵁ (⊤ : X.Opens)).ι =
      𝟙 A.relativeProj := A.relativeProj.toIso_inv_ι
  exact (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_of_iso
    ((Scheme.Modules.pullbackComp A.relativeProj.topIso.inv
        (A.relativeProjToBase ⁻¹ᵁ (⊤ : X.Opens)).ι).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr hfac).app L.obj ≪≫
      (Scheme.Modules.pullbackId A.relativeProj).app L.obj)).mp hinv

/-- **Affine-local ampleness of positive twisting sheaves.** When `A` is generated in degree one and
`⨁ k, Γ(A_k, U)` is finitely generated as a `Γ(A₀, U)`-algebra over every affine open `U` of `X`,
for every affine open `U` of `X` and every positive integer `n > 0`, the restricted Picard class
`[𝒪_{Proj_X(A)}(n)]|_{p_A⁻¹(U)}` is ample on `p_A⁻¹(U)`. -/
theorem isAmple_pullback_preimage_relativeProjTwistingClass
    (hA : A.IsGeneratedInDegreeOne)
    (hFT : ∀ U : X.Opens, IsAffineOpen U →
      Algebra.FiniteType (A.gradedSectionsGrading U 0) (⨁ k, Γ(A.X k, U)))
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (hn : 0 < n) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (A.relativeProjToBase ⁻¹ᵁ U).ι
      (A.relativeProjTwistingClass hA n)).IsAmple := by
  let e := chartPreimageIso A (⟨U, hU⟩ : X.AffineZariskiSite)
  have hcov : ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤ :=
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp hA U hU)
  have hFT_U : Algebra.FiniteType (A.gradedSectionsGrading U 0) (⨁ k, Γ(A.X k, U)) := hFT U hU
  have hqc : QuasiCompact (Proj.toSpecCoeff (A.gradedSectionsGrading U)) :=
    Proj.quasiCompact_toSpecCoeff (A.gradedSectionsGrading U)
  have hcomp : CompactSpace (Proj (A.gradedSectionsGrading U)) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff (A.gradedSectionsGrading U))
  have hProj : (TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ⟨Proj.twistingSheaf (A.gradedSectionsGrading U) n,
        Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (fun f : A.gradedSectionsGrading U 1 ↦ (f : ⨁ k, Γ(A.X k, U)))
          (fun f ↦ f.2) hcov n⟩).IsAmple :=
    Proj.isAmple_twistingSheaf
      (fun f : A.gradedSectionsGrading U 1 ↦ (f : ⨁ k, Γ(A.X k, U)))
      (fun f ↦ f.2) hcov hn
  have hmk_eq : TauCeti.AlgebraicGeometry.LineBundleClass.pullback e.hom
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (A.relativeProjToBase ⁻¹ᵁ U).ι
        (A.relativeProjTwistingClass hA n)) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ⟨Proj.twistingSheaf (A.gradedSectionsGrading U) n,
          Proj.isInvertible_twistingSheaf_of_iSup_eq_top
            (fun f : A.gradedSectionsGrading U 1 ↦ (f : ⨁ k, Γ(A.X k, U)))
            (fun f ↦ f.2) hcov n⟩ := by
    rw [relativeProjTwistingClass_def, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
      ⟨pullbackChartPreimageTwistingIso A (⟨U, hU⟩ : X.AffineZariskiSite) n⟩
  have hAmpleChart : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback e.hom
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (A.relativeProjToBase ⁻¹ᵁ U).ι
        (A.relativeProjTwistingClass hA n))).IsAmple :=
    hmk_eq.symm ▸ hProj
  have hAmplePre := hAmpleChart.pullback_of_isAffineHom e.inv
  have hcomp : TauCeti.AlgebraicGeometry.LineBundleClass.pullback e.inv
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback e.hom
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (A.relativeProjToBase ⁻¹ᵁ U).ι
          (A.relativeProjTwistingClass hA n))) =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback (A.relativeProjToBase ⁻¹ᵁ U).ι
        (A.relativeProjTwistingClass hA n) :=
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp e.inv e.hom _).trans
      ((congrArg (fun f ↦ TauCeti.AlgebraicGeometry.LineBundleClass.pullback f _)
          e.inv_hom_id).trans
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id _))
  exact hcomp ▸ hAmplePre

/-- **Ampleness of positive twisting sheaves over an affine base.** When `X` is affine, `A` is
generated in degree one, and `⨁ k, Γ(A_k, U)` is finitely generated over `Γ(A₀, U)` on affine opens
`U`, `[𝒪_{Proj_X(A)}(n)]` is ample on `Proj_X(A)` for every positive integer `n > 0`. -/
theorem isAmple_relativeProjTwistingClass [IsAffine X]
    (hA : A.IsGeneratedInDegreeOne)
    (hFT : ∀ U : X.Opens, IsAffineOpen U →
      Algebra.FiniteType (A.gradedSectionsGrading U 0) (⨁ k, Γ(A.X k, U)))
    {n : ℕ} (hn : 0 < n) :
    (A.relativeProjTwistingClass hA n).IsAmple := by
  have htop := A.isAmple_pullback_preimage_relativeProjTwistingClass hA hFT (isAffineOpen_top X) hn
  have hinv := htop.pullback_of_isAffineHom A.relativeProj.topIso.inv
  have hcomp : TauCeti.AlgebraicGeometry.LineBundleClass.pullback A.relativeProj.topIso.inv
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (A.relativeProjToBase ⁻¹ᵁ (⊤ : X.Opens)).ι (A.relativeProjTwistingClass hA n)) =
      A.relativeProjTwistingClass hA n :=
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp A.relativeProj.topIso.inv
      (A.relativeProjToBase ⁻¹ᵁ (⊤ : X.Opens)).ι (A.relativeProjTwistingClass hA n)).trans
      ((congrArg (fun f ↦ TauCeti.AlgebraicGeometry.LineBundleClass.pullback f
          (A.relativeProjTwistingClass hA n)) A.relativeProj.toIso_inv_ι).trans
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id _))
  exact hcomp ▸ hinv

end TautologicalEpiAndPositivity

/-! ### Three-way positivity separation witness over `Spec ℚ` -/

section SeparatingWitness

private noncomputable abbrev specRatRankTwoSheaf :
    TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of ℚ)) :=
  ⟨tilde (R := .of ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ)), inferInstance⟩

private noncomputable abbrev specRatRankTwoAlgebra :
    CommMon (GradedObject ℕ (Spec (.of ℚ)).Modules) :=
  ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra (Spec (.of ℚ))).obj specRatRankTwoSheaf).obj

private lemma isGeneratedInDegreeOne_specRatRankTwoAlgebra :
    specRatRankTwoAlgebra.IsGeneratedInDegreeOne :=
  (Spec (.of ℚ)).isGeneratedInDegreeOne_gradedSymmetricAlgebra specRatRankTwoSheaf

private lemma finiteType_gradeZero_specRatRankTwoAlgebra (U : (Spec (.of ℚ)).Opens)
    (hU : IsAffineOpen U) :
    Algebra.FiniteType (specRatRankTwoAlgebra.gradedSectionsGrading U 0)
      (⨁ k, Γ(specRatRankTwoAlgebra.X k, U)) := by
  have hfin_mod : Module.Finite ℚ (ModuleCat.of ℚ (Fin 2 → ℚ)) := inferInstance
  have hft_sheaf : (specRatRankTwoSheaf.obj : (Spec (.of ℚ)).Modules).IsFiniteType :=
    ModuleCat.isFiniteType_tilde (R := .of ℚ) (M := ModuleCat.of ℚ (Fin 2 → ℚ))
  have hfin_sec : Module.Finite Γ(Spec (.of ℚ), U)
      ((Scheme.Modules.sectionsFunctor U).obj (specRatRankTwoSheaf.obj : (Spec (.of ℚ)).Modules)) :=
    Scheme.Modules.finite_sections_of_isAffineOpen
      (specRatRankTwoSheaf.obj : (Spec (.of ℚ)).Modules) U hU
  have hft_base : Algebra.FiniteType Γ(Spec (.of ℚ), U)
      (⨁ k, Γ(specRatRankTwoAlgebra.X k, U)) :=
    Algebra.FiniteType.equiv inferInstance
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv specRatRankTwoSheaf hU)
  exact TauCeti.GradedAlgebra.finiteType_gradeZero_left
    (specRatRankTwoAlgebra.gradedSectionsGrading U)

private lemma not_isAmple_specRatRankTwo_zero :
    ¬ (specRatRankTwoAlgebra.relativeProjTwistingInvertibleSheaf
      isGeneratedInDegreeOne_specRatRankTwoAlgebra 0).IsAmple := by
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_iff,
    ← relativeProjTwistingClass_def, relativeProjTwistingClass_zero]
  intro h1
  have hp1 : (1 : TauCeti.AlgebraicGeometry.LineBundleClass
      (TauCeti.AlgebraicGeometry.projectiveLine ℚ)).IsAmple := by
    have hp := h1.pullback_of_isAffineHom
      (Scheme.projectiveBundleSpecModuleIso ℚ (Fin 2 → ℚ)).inv
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_one
      (Scheme.projectiveBundleSpecModuleIso ℚ (Fin 2 → ℚ)).inv) ▸ hp
  exact TauCeti.AlgebraicGeometry.projectiveLine.not_isAmple_one ℚ hp1

/-- Over `X = Spec ℚ` for the rank-two trivial symmetric algebra `Sym_{𝒪_X}(𝒪_X ⊕ 𝒪_X)`, the
tautological twisting sheaf `𝒪(1)` is both globally generated and ample. -/
theorem isGloballyGenerated_and_isAmple_specRatRankTwo_one :
    let E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of ℚ)) :=
      ⟨tilde (R := .of ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ)), inferInstance⟩
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra (Spec (.of ℚ))).obj E).obj
    let hA := (Spec (.of ℚ)).isGeneratedInDegreeOne_gradedSymmetricAlgebra E
    (A.relativeProjTwistingInvertibleSheaf hA 1).IsGloballyGenerated ∧
      (A.relativeProjTwistingInvertibleSheaf hA 1).IsAmple := by
  refine ⟨specRatRankTwoAlgebra.isGloballyGenerated_relativeProjTwistingInvertibleSheaf
      isGeneratedInDegreeOne_specRatRankTwoAlgebra 1, ?_⟩
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_iff, ← relativeProjTwistingClass_def]
  exact specRatRankTwoAlgebra.isAmple_relativeProjTwistingClass
    isGeneratedInDegreeOne_specRatRankTwoAlgebra
    finiteType_gradeZero_specRatRankTwoAlgebra Nat.one_pos

/-- Over `X = Spec ℚ` for `Sym_{𝒪_X}(𝒪_X ⊕ 𝒪_X)`, the degree-zero twisting sheaf `𝒪(0)` is globally
generated but not ample. -/
theorem isGloballyGenerated_and_not_isAmple_specRatRankTwo_zero :
    let E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of ℚ)) :=
      ⟨tilde (R := .of ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ)), inferInstance⟩
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra (Spec (.of ℚ))).obj E).obj
    let hA := (Spec (.of ℚ)).isGeneratedInDegreeOne_gradedSymmetricAlgebra E
    (A.relativeProjTwistingInvertibleSheaf hA 0).IsGloballyGenerated ∧
      ¬ (A.relativeProjTwistingInvertibleSheaf hA 0).IsAmple :=
  ⟨specRatRankTwoAlgebra.isGloballyGenerated_relativeProjTwistingInvertibleSheaf
      isGeneratedInDegreeOne_specRatRankTwoAlgebra 0,
    not_isAmple_specRatRankTwo_zero⟩

/-- Over `X = Spec ℚ` for `Sym_{𝒪_X}(𝒪_X ⊕ 𝒪_X)`, the negative twisting sheaf `𝒪(-1)` is neither
globally generated nor ample. -/
theorem not_isGloballyGenerated_and_not_isAmple_specRatRankTwo_neg_one :
    let E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of ℚ)) :=
      ⟨tilde (R := .of ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ)), inferInstance⟩
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra (Spec (.of ℚ))).obj E).obj
    let hA := (Spec (.of ℚ)).isGeneratedInDegreeOne_gradedSymmetricAlgebra E
    ¬ (A.relativeProjTwistingInvertibleSheaf hA (-1)).IsGloballyGenerated ∧
      ¬ (A.relativeProjTwistingInvertibleSheaf hA (-1)).IsAmple := by
  have h1 : (specRatRankTwoAlgebra.relativeProjTwistingClass
      isGeneratedInDegreeOne_specRatRankTwoAlgebra 1).IsAmple :=
    specRatRankTwoAlgebra.isAmple_relativeProjTwistingClass
      isGeneratedInDegreeOne_specRatRankTwoAlgebra
      finiteType_gradeZero_specRatRankTwoAlgebra Nat.one_pos
  have h0 : ¬ (specRatRankTwoAlgebra.relativeProjTwistingClass
      isGeneratedInDegreeOne_specRatRankTwoAlgebra 0).IsAmple := by
    intro h0'
    rw [relativeProjTwistingClass_def] at h0'
    exact not_isAmple_specRatRankTwo_zero
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_iff.mpr h0')
  have hmul : specRatRankTwoAlgebra.relativeProjTwistingClass
      isGeneratedInDegreeOne_specRatRankTwoAlgebra 1 *
      specRatRankTwoAlgebra.relativeProjTwistingClass
        isGeneratedInDegreeOne_specRatRankTwoAlgebra (-1) =
      specRatRankTwoAlgebra.relativeProjTwistingClass
        isGeneratedInDegreeOne_specRatRankTwoAlgebra 0 := by
    rw [← relativeProjTwistingClass_add, add_neg_cancel]
  refine ⟨fun hgg ↦ h0 ?_, fun hamp ↦ h0 ?_⟩
  · rw [← hmul, specRatRankTwoAlgebra.relativeProjTwistingClass_def
      isGeneratedInDegreeOne_specRatRankTwoAlgebra (-1)]
    exact h1.mul_of_isGloballyGenerated hgg
  · rw [← hmul, specRatRankTwoAlgebra.relativeProjTwistingClass_def
      isGeneratedInDegreeOne_specRatRankTwoAlgebra (-1)]
    exact h1.mul (TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_iff.mp hamp)

/-- **Three-way separating positivity witness** over `X = Spec ℚ` on `A = Sym_{𝒪_X}(𝒪_X ⊕ 𝒪_X)`
(`Proj_X(A) ≅ ℙ¹_ℚ`): `𝒪(1)` is globally generated and ample, `𝒪(0)` is globally generated and not
ample, and `𝒪(-1)` is neither globally generated nor ample. -/
theorem positivity_trichotomy_specRatRankTwo :
    let E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of ℚ)) :=
      ⟨tilde (R := .of ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ)), inferInstance⟩
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra (Spec (.of ℚ))).obj E).obj
    let hA := (Spec (.of ℚ)).isGeneratedInDegreeOne_gradedSymmetricAlgebra E
    ((A.relativeProjTwistingInvertibleSheaf hA 1).IsGloballyGenerated ∧
      (A.relativeProjTwistingInvertibleSheaf hA 1).IsAmple) ∧
    ((A.relativeProjTwistingInvertibleSheaf hA 0).IsGloballyGenerated ∧
      ¬ (A.relativeProjTwistingInvertibleSheaf hA 0).IsAmple) ∧
    (¬ (A.relativeProjTwistingInvertibleSheaf hA (-1)).IsGloballyGenerated ∧
      ¬ (A.relativeProjTwistingInvertibleSheaf hA (-1)).IsAmple) :=
  ⟨isGloballyGenerated_and_isAmple_specRatRankTwo_one,
    isGloballyGenerated_and_not_isAmple_specRatRankTwo_zero,
    not_isGloballyGenerated_and_not_isAmple_specRatRankTwo_neg_one⟩

end SeparatingWitness

end CategoryTheory.CommMon
