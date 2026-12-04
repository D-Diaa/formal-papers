module

public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Basic
import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Positivity
import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback

/-!
# Projective-Bundle Collapse for Invertible Sheaves

Let $X$ be a scheme and let $\mathcal{L}$ be an invertible $\mathcal{O}_X$-module. Because
$\mathcal{L}$ is locally free of rank one, its Grothendieck projective bundle
$p_{\mathcal{L}} : \mathbb{P}_X(\mathcal{L}) \to X$ collapses to an isomorphism of schemes, and
the tautological twisting sheaves $\mathcal{O}_{\mathbb{P}_X(\mathcal{L})}(n)$ correspond under
$p_{\mathcal{L}}$ to the tensor powers $\mathcal{L}^{\otimes n}$ for all $n \in \mathbb{Z}$.

This module establishes:

* the scheme isomorphism $p_{\mathcal{L}} : \mathbb{P}_X(\mathcal{L}) \xrightarrow{\sim} X$
  (`AlgebraicGeometry.Scheme.isIso_projectiveBundleToBase_invertible`,
  `AlgebraicGeometry.Scheme.projectiveBundleInvertibleIso`);
* the canonical isomorphism of invertible sheaves
  $p_{\mathcal{L}}^* \mathcal{L} \cong \mathcal{O}_{\mathbb{P}_X(\mathcal{L})}(1)$
  (`AlgebraicGeometry.Scheme.pullbackProjectiveBundleTwistingOneIso`);
* the Picard-group pullback identities $p_{\mathcal{L}}^*([\mathcal{L}]) = [\mathcal{O}(1)]$
  (`AlgebraicGeometry.Scheme.pullback_projectiveBundleToBase_mk`) and
  $(p_{\mathcal{L}}^{-1})^*([\mathcal{O}(n)]) = [\mathcal{L}]^n$ for every $n \in \mathbb{Z}$
  (`AlgebraicGeometry.Scheme.pullback_projectiveBundleInvertibleIso_inv_twistingClass_one`,
  `AlgebraicGeometry.Scheme.pullback_projectiveBundleInvertibleIso_inv_twistingClass`).

## Main declarations

* `AlgebraicGeometry.Scheme.isIso_projectiveBundleToBase_invertible`,
  `AlgebraicGeometry.Scheme.projectiveBundleInvertibleIso`: collapse of the projective bundle of an
  invertible sheaf to an isomorphism over the base scheme.
* `AlgebraicGeometry.Scheme.pullbackProjectiveBundleTwistingOneIso`,
  `AlgebraicGeometry.Scheme.pullback_projectiveBundleToBase_mk`,
  `AlgebraicGeometry.Scheme.pullback_projectiveBundleInvertibleIso_inv_twistingClass_one`,
  `AlgebraicGeometry.Scheme.pullback_projectiveBundleInvertibleIso_inv_twistingClass`:
  identification of tautological twisting sheaves and Picard classes under collapse.
* `AlgebraicGeometry.Scheme.nontrivial_projectiveBundle_trivial_specIntPoly`: nontriviality witness
  for the projective bundle of the trivial invertible sheaf on `Spec ℤ[X]`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace DirectSum

universe u

/-! ### Collapse of the projective bundle of an invertible sheaf -/

namespace AlgebraicGeometry.Scheme

section ProjectiveBundleCollapse

open TauCeti.AlgebraicGeometry

private theorem isIso_projToSpec_self (R : Type u) [CommRing R] :
    IsIso (TauCeti.SymmetricAlgebra.projToSpec R R) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R R
  let f : SymmetricAlgebra R R := SymmetricAlgebra.ι R R 1
  have hf1 : f ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R R 1
  have hspan : Submodule.span R (Set.range fun _ : Unit ↦ (1 : R)) = ⊤ :=
    eq_top_iff.mpr fun r _ ↦ by simp
  have hcov :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R R (fun _ : Unit ↦ (1 : R)) hspan
  rw [ciSup_unique] at hcov
  let ι_f := Proj.awayι 𝒜 f hf1 Nat.one_pos
  have hrange : ι_f.opensRange = ⊤ := (Proj.opensRange_awayι 𝒜 f hf1 Nat.one_pos).trans hcov
  have : IsIso ι_f := isIso_of_isOpenImmersion_of_opensRange_eq_top ι_f hrange
  let ev : SymmetricAlgebra R R →ₐ[R] R := SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R)
  have hev_f : ev f = 1 := by simp [ev, f]
  have hf_unit : IsUnit (ev.toRingHom f) := hev_f.symm ▸ isUnit_one
  let φ : R →+* HomogeneousLocalization.Away 𝒜 f :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap R (𝒜 0))
  let ψ : HomogeneousLocalization.Away 𝒜 f →+* R :=
    HomogeneousLocalization.Away.lift 𝒜 ev.toRingHom hf_unit
  have hψφ : ψ.comp φ = RingHom.id R := by
    ext r
    have hfrom : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f) =
        algebraMap (𝒜 0) (HomogeneousLocalization.Away 𝒜 f) := rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, hfrom,
      HomogeneousLocalization.Away.lift_algebraMap, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
    rfl
  have hφψ : φ.comp ψ = RingHom.id _ := by
    refine RingHom.ext fun z ↦ HomogeneousLocalization.val_injective (Submonoid.powers f) ?_
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf1 z
    have ha' : a ∈ 𝒜 n := by rwa [nsmul_one] at ha
    have ha_span : a ∈ Submodule.span R ({f ^ n} : Set (SymmetricAlgebra R R)) := by
      have hle : 𝒜 n ≤ Submodule.span R ({f ^ n} : Set (SymmetricAlgebra R R)) := by
        dsimp only [𝒜]
        rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span_of_span R R
          (fun _ : Unit ↦ (1 : R)) hspan n, Submodule.span_le]
        rintro _ ⟨l, rfl, rfl⟩
        rw [List.map_const', List.prod_replicate]
        exact Submodule.subset_span rfl
      exact hle ha'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha_span
    have ha_val : a = algebraMap R (SymmetricAlgebra R R) c * f ^ n := by
      rw [← hc, Algebra.smul_def]
    have hψ_z : ψ (HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha) = c := by
      rw [HomogeneousLocalization.Away.lift_mk, ha_val]
      have hev_prod : ev.toRingHom (algebraMap R (SymmetricAlgebra R R) c * f ^ n) = c := by
        change ev (algebraMap R (SymmetricAlgebra R R) c * f ^ n) = c
        rw [map_mul, AlgHom.commutes, map_pow, hev_f, one_pow, mul_one]
        rfl
      have hu : hf_unit.unit = 1 := Units.ext hev_f
      rw [hev_prod, hu, one_pow, inv_one, Units.val_one, mul_one]
    rw [RingHom.comp_apply, RingHom.id_apply, hψ_z, HomogeneousLocalization.Away.val_mk]
    change Localization.mk (algebraMap R (𝒜 0) c : SymmetricAlgebra R R) 1 =
      Localization.mk a ⟨f ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers f) n⟩
    rw [SetLike.GradeZero.coe_algebraMap, ha_val, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have hiso_ring : IsIso (CommRingCat.ofHom φ) :=
    ⟨⟨CommRingCat.ofHom ψ, CommRingCat.hom_ext hψφ, CommRingCat.hom_ext hφψ⟩⟩
  have hiso_spec : IsIso (Spec.map (CommRingCat.ofHom φ)) := inferInstance
  have hcomp := TauCeti.SymmetricAlgebra.awayι_projToSpec R R hf1 Nat.one_pos
  change ι_f ≫ TauCeti.SymmetricAlgebra.projToSpec R R = Spec.map (CommRingCat.ofHom φ) at hcomp
  exact IsIso.of_isIso_fac_left hcomp

/-- For any scheme `X` and any invertible sheaf `L : InvertibleSheaf X`, the structure projection
`X.projectiveBundleToBase L.toQuasicoherent : X.projectiveBundle L.toQuasicoherent ⟶ X` is an
isomorphism of schemes. -/
instance isIso_projectiveBundleToBase_invertible (X : Scheme.{u}) (L : InvertibleSheaf X) :
    IsIso (X.projectiveBundleToBase L.toQuasicoherent) := by
  have hcov (x : X) : ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      Nonempty (((Modules.sectionsFunctor U).obj (L.obj : X.Modules)) ≃ₗ[Γ(X, U)] Γ(X, U)) := by
    obtain ⟨V, t, hxV⟩ := Modules.exists_mem_trivialization L.obj x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
    exact ⟨U, hxU, hU, ⟨Modules.trivializationCoordinate L.obj t (homOfLE hUV)⟩⟩
  choose U hxU hU he using hcov
  have htop : ⨆ x : X, U x = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms _) _ htop]
  intro x
  obtain ⟨e⟩ := he x
  have : IsIso (TauCeti.SymmetricAlgebra.projToSpec Γ(X, U x)
      ((Modules.sectionsFunctor (U x)).obj (L.toQuasicoherent.obj : X.Modules))) := by
    have hproj := Proj.symmetricAlgebraMapIso_hom_projToSpec Γ(X, U x) e.symm
    change (Proj.symmetricAlgebraMapIso Γ(X, U x) e.symm).hom ≫
        TauCeti.SymmetricAlgebra.projToSpec Γ(X, U x) Γ(X, U x) =
      TauCeti.SymmetricAlgebra.projToSpec Γ(X, U x)
        ((Modules.sectionsFunctor (U x)).obj (L.toQuasicoherent.obj : X.Modules)) at hproj
    rw [← hproj]
    exact IsIso.comp_isIso' (Proj.symmetricAlgebraMapIso Γ(X, U x) e.symm).isIso_hom
      (isIso_projToSpec_self Γ(X, U x))
  have hpb₁ := (X.isPullback_projectiveBundleChart L.toQuasicoherent (hU x)).flip
  have hpb₂ := (isPullback_morphismRestrict (X.projectiveBundleToBase L.toQuasicoherent) (U x)).flip
  let eTop := IsPullback.isoIsPullback _ _ hpb₂ hpb₁
  have hfac := IsPullback.isoIsPullback_hom_snd _ _ hpb₂ hpb₁
  rw [MorphismProperty.isomorphisms.iff, ← hfac]
  exact IsIso.comp_isIso' eTop.isIso_hom (IsIso.comp_isIso' inferInstance (hU x).isoSpec.isIso_inv)

/-- Canonical scheme isomorphism `X.projectiveBundle L.toQuasicoherent ≅ X` for an invertible sheaf
`L : InvertibleSheaf X`, whose forward morphism is `X.projectiveBundleToBase L.toQuasicoherent`. -/
@[expose]
noncomputable def projectiveBundleInvertibleIso (X : Scheme.{u}) (L : InvertibleSheaf X) :
    X.projectiveBundle L.toQuasicoherent ≅ X :=
  asIso (X.projectiveBundleToBase L.toQuasicoherent)

/-- Definitional expansion of `Scheme.projectiveBundleInvertibleIso`. -/
theorem projectiveBundleInvertibleIso_def (X : Scheme.{u}) (L : InvertibleSheaf X) :
    X.projectiveBundleInvertibleIso L = asIso (X.projectiveBundleToBase L.toQuasicoherent) := rfl

/-- The forward morphism of `X.projectiveBundleInvertibleIso L` is
`X.projectiveBundleToBase L.toQuasicoherent`. -/
@[simp, grind =]
theorem projectiveBundleInvertibleIso_hom (X : Scheme.{u}) (L : InvertibleSheaf X) :
    (X.projectiveBundleInvertibleIso L).hom = X.projectiveBundleToBase L.toQuasicoherent := rfl

section RelativeProjPullbackOne

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

private noncomputable def pullbackToRelativeProjTwistingOne :
    (Modules.pullback A.relativeProjToBase).obj (A.X 1) ⟶ A.relativeProjTwistingSheaf 1 :=
  ((Modules.pullbackPushforwardAdjunction A.relativeProjToBase).homEquiv
    (A.X 1) (A.relativeProjTwistingSheaf 1)).symm
    (A.relativeProjToTwistingSheaf (@Nat.cast_one ℤ _))

private lemma pullbackToRelativeProjTwistingOne_pullbackSections (V : X.Opens) (a : Γ(A.X 1, V)) :
    (pullbackToRelativeProjTwistingOne A).app (A.relativeProjToBase ⁻¹ᵁ V)
      (A.relativeProjToBase.pullbackSections (A.X 1) V a) =
      (A.relativeProjToTwistingSheaf (@Nat.cast_one ℤ _)).app V a := by
  let adj := Modules.pullbackPushforwardAdjunction A.relativeProjToBase
  let ψ := pullbackToRelativeProjTwistingOne A
  have hunit : A.relativeProjToTwistingSheaf (@Nat.cast_one ℤ _) =
      adj.unit.app (A.X 1) ≫ (Modules.pushforward A.relativeProjToBase).map ψ :=
    ((adj.homEquiv (A.X 1) (A.relativeProjTwistingSheaf 1)).apply_symm_apply _).symm.trans
      (Adjunction.homEquiv_unit adj (A.X 1) (A.relativeProjTwistingSheaf 1) ψ)
  have happ := congrArg (fun φ ↦ φ.app V a) hunit
  simp only [Modules.Hom.comp_app, Modules.pushforward_map_app] at happ
  exact (congrArg (ψ.app (A.relativeProjToBase ⁻¹ᵁ V))
    (A.relativeProjToBase.pullbackSections_apply (A.X 1) V a)).trans happ.symm

private lemma relChartSection_pullbackToRelativeProjTwistingOne_res (U : X.AffineZariskiSite)
    {W' : A.relativeProj.Opens} (i : W' ⟶ A.relativeProjToBase ⁻¹ᵁ U.toOpens)
    (a : Γ(A.X 1, U.toOpens)) :
    CommMon.relChartSection A 1 U ((pullbackToRelativeProjTwistingOne A).app W'
      (((Modules.pullback A.relativeProjToBase).obj (A.X 1)).presheaf.map i.op
        (A.relativeProjToBase.pullbackSections (A.X 1) U.toOpens a))) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) (@Nat.cast_one ℤ _)
        (CommMon.relChartOpen A W' U) ⟨DirectSum.of _ 1 a, A.of_mem_gradedSectionsGrading 1 a⟩ := by
  have hnat : (pullbackToRelativeProjTwistingOne A).app W'
      (((Modules.pullback A.relativeProjToBase).obj (A.X 1)).presheaf.map i.op
        (A.relativeProjToBase.pullbackSections (A.X 1) U.toOpens a)) =
      (A.relativeProjTwistingSheaf 1).presheaf.map i.op
        ((pullbackToRelativeProjTwistingOne A).app (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
          (A.relativeProjToBase.pullbackSections (A.X 1) U.toOpens a)) :=
    NatTrans.naturality_apply (pullbackToRelativeProjTwistingOne A).mapPresheaf i.op
      (A.relativeProjToBase.pullbackSections (A.X 1) U.toOpens a)
  refine (congrArg (CommMon.relChartSection A 1 U) hnat).trans ?_
  refine (CommMon.relChartSection_res A 1 U i _).trans ?_
  refine (congrArg _ (congrArg (CommMon.relChartSection A 1 U)
    (pullbackToRelativeProjTwistingOne_pullbackSections A U.toOpens a))).trans ?_
  exact (congrArg _ ((CommMon.relChartSection_def A 1 U _).trans
    (A.π_app_relativeProjToTwistingSheaf_app (@Nat.cast_one ℤ _) U a))).trans
    (Proj.res_toTwistingSheaf (@Nat.cast_one ℤ _) _ _)

private theorem epi_pullbackToRelativeProjTwistingOne
    (hcov : ∀ (U : X.Opens) (_ : IsAffineOpen U),
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤) :
    Epi (pullbackToRelativeProjTwistingOne A) := by
  let P := A.relativeProj
  let p := A.relativeProjToBase
  let ψ := pullbackToRelativeProjTwistingOne A
  have : Sheaf.IsLocallySurjective
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf P).map ψ) := by
    constructor
    intro W₀ s₀ x hxW₀
    obtain ⟨U_aff, y₀, hyx⟩ := A.relativeProjCover.exists_eq x
    let U : X.AffineZariskiSite := U_aff
    let 𝒜 := A.gradedSectionsGrading U.toOpens
    let y : Proj 𝒜 := y₀
    have hy_top : y ∈ (⊤ : (Proj 𝒜).Opens) := trivial
    rw [← hcov U.toOpens U.2] at hy_top
    obtain ⟨f, hyf⟩ := Opens.mem_iSup.mp hy_top
    obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp f.2
    let f' : 𝒜 1 := ⟨DirectSum.of _ 1 a, A.of_mem_gradedSectionsGrading 1 a⟩
    have hf'_eq : (f' : ⨁ n, Γ(A.X n, U.toOpens)) = f := ha
    have hyf' : y ∈ Proj.basicOpen 𝒜 f' := hf'_eq.symm ▸ hyf
    let Df : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 f'
    let ιU : Proj 𝒜 ⟶ P := colimit.ι A.relativeProjGluingData.functor U
    have : IsOpenImmersion ιU := A.isOpenImmersion_relativeProjCover_f U
    let W : P.Opens := ιU ''ᵁ Df
    have hxW : x ∈ W := hyx ▸ ⟨y, hyf', rfl⟩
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
    let Vc : (Proj 𝒜).Opens := CommMon.relChartOpen A W' U
    have hVc_le : Vc ≤ Df := by
      intro z hz
      obtain ⟨z', hz', heq⟩ := hz.2
      exact (ιU.isOpenEmbedding.injective heq) ▸ hz'
    have hW'_range : W' ≤ (colimit.ι A.relativeProjGluingData.functor U).opensRange :=
      inf_le_right.trans (Set.image_subset_range _ _)
    have hbij_reg : Function.Bijective (CommMon.relChartRes A U (W := W')) :=
      CommMon.bijective_relChartRes A U hW'_range
    have hbij_π : Function.Bijective (CommMon.relChartSection A 1 U (W := W')) :=
      CommMon.bijective_relChartSection A 1 U hW'_range
    let s_W' : Γ(A.relativeProjTwistingSheaf 1, W') :=
      (A.relativeProjTwistingSheaf 1).presheaf.map iW₀.op s₀
    let s_chart : Γ(Proj.twistingSheaf 𝒜 1, Vc) := CommMon.relChartSection A 1 U s_W'
    let r_chart : Γ(Proj 𝒜, Vc) :=
      (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) 1 f'.1 f'.2 Vc hVc_le).symm s_chart
    obtain ⟨r_P, hr_P⟩ := hbij_reg.2 r_chart
    let t : Γ((Modules.pullback p).obj (A.X 1), W') :=
      r_P • ((Modules.pullback p).obj (A.X 1)).presheaf.map iUW'.op
        (p.pullbackSections (A.X 1) U.toOpens a)
    refine ⟨W', iW₀, ⟨t, ?_⟩, hxW'⟩
    apply hbij_π.1
    refine (congrArg (CommMon.relChartSection A 1 U) (Modules.Hom.app_smul ψ r_P _)).trans ?_
    refine (CommMon.relChartSection_smul A 1 U r_P _).trans ?_
    refine (congrArg₂ (· • ·) hr_P
      (relChartSection_pullbackToRelativeProjTwistingOne_res A U iUW' a)).trans ?_
    exact Proj.smul_toTwistingSheaf_eq_of_chartSectionsLinearEquiv_symm (@Nat.cast_one ℤ _)
      f' (pow_one _).symm hVc_le r_chart s_chart rfl
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf P).epi_of_epi_map
    (Sheaf.epi_of_isLocallySurjective _)

end RelativeProjPullbackOne

/-- Canonical isomorphism of invertible sheaves $p_{\mathcal{L}}^* \mathcal{L} \cong
\mathcal{O}_{\mathbb{P}_X(\mathcal{L})}(1)$ on `X.projectiveBundle L.toQuasicoherent`. -/
noncomputable def pullbackProjectiveBundleTwistingOneIso (X : Scheme.{u}) (L : InvertibleSheaf X) :
    (InvertibleSheaf.pullback (X.projectiveBundleToBase L.toQuasicoherent)).obj L ≅
      X.projectiveBundleTwistingInvertibleSheaf L.toQuasicoherent 1 := by
  let A := L.gradedSymmetricAlgebra.obj
  let p := X.projectiveBundleToBase L.toQuasicoherent
  have hepi : Epi (pullbackToRelativeProjTwistingOne A) :=
    epi_pullbackToRelativeProjTwistingOne A
      (X.iSup_basicOpen_gradedSymmetricAlgebra_eq_top L.toQuasicoherent)
  have hinv_dom : SheafOfModules.isInvertible (X.projectiveBundle L.toQuasicoherent)
      ((Modules.pullback p).obj (A.X 1)) :=
    SheafOfModules.isInvertible_pullback p (A.X 1)
  have hinv_cod : SheafOfModules.isInvertible (X.projectiveBundle L.toQuasicoherent)
      (X.projectiveBundleTwistingSheaf L.toQuasicoherent 1) :=
    X.isInvertible_projectiveBundleTwistingSheaf L.toQuasicoherent 1
  have hiso : IsIso (pullbackToRelativeProjTwistingOne A) :=
    @Modules.isIso_of_epi_of_isInvertible (X.projectiveBundle L.toQuasicoherent)
      ((Modules.pullback p).obj (A.X 1)) (X.projectiveBundleTwistingSheaf L.toQuasicoherent 1)
      hinv_dom hinv_cod (pullbackToRelativeProjTwistingOne A) hepi
  exact ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.pullback_obj_obj p L) ≪≫
      (Modules.pullback p).mapIso L.degreeOneComponentIso ≪≫
      @asIso _ _ _ _ (pullbackToRelativeProjTwistingOne A) hiso)

/-- Pulling back `[L] ∈ Pic(X)` along `X.projectiveBundleToBase L.toQuasicoherent` yields the
tautological twisting class `[𝒪(1)]` on `X.projectiveBundle L.toQuasicoherent`. -/
theorem pullback_projectiveBundleToBase_mk (X : Scheme.{u}) (L : InvertibleSheaf X) :
    LineBundleClass.pullback (X.projectiveBundleToBase L.toQuasicoherent) (LineBundleClass.mk L) =
      X.projectiveBundleTwistingClass L.toQuasicoherent 1 := by
  rw [LineBundleClass.pullback_mk, projectiveBundleTwistingClass_def]
  exact LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(SheafOfModules.isInvertible _).ι.mapIso (X.pullbackProjectiveBundleTwistingOneIso L)⟩

/-- Pulling back the tautological twisting class `[𝒪(1)]` along `(X.projectiveBundleInvertibleIso
L).inv : X ⟶ X.projectiveBundle L.toQuasicoherent` recovers `[L] ∈ Pic(X)`. -/
theorem pullback_projectiveBundleInvertibleIso_inv_twistingClass_one (X : Scheme.{u})
    (L : InvertibleSheaf X) :
    LineBundleClass.pullback (X.projectiveBundleInvertibleIso L).inv
        (X.projectiveBundleTwistingClass L.toQuasicoherent 1) =
      LineBundleClass.mk L := by
  rw [← X.pullback_projectiveBundleToBase_mk L, LineBundleClass.pullback_comp,
    ← projectiveBundleInvertibleIso_hom, Iso.inv_hom_id, LineBundleClass.pullback_id]

/-- For every integer `n : ℤ`, pulling back `[𝒪(n)]` along `(X.projectiveBundleInvertibleIso L).inv`
identifies `[𝒪(n)]` with `[L] ^ n` in `Pic(X)`. -/
@[simp, grind =]
theorem pullback_projectiveBundleInvertibleIso_inv_twistingClass (X : Scheme.{u})
    (L : InvertibleSheaf X) (n : ℤ) :
    LineBundleClass.pullback (X.projectiveBundleInvertibleIso L).inv
        (X.projectiveBundleTwistingClass L.toQuasicoherent n) =
      LineBundleClass.mk L ^ n := by
  rw [X.projectiveBundleTwistingClass_eq_zpow L.toQuasicoherent n,
    ← LineBundleClass.pullbackHom_apply, map_zpow, LineBundleClass.pullbackHom_apply,
    X.pullback_projectiveBundleInvertibleIso_inv_twistingClass_one L]

end ProjectiveBundleCollapse

section Witnesses

/-- On the affine line `Spec ℤ[X]`, the projective bundle of the trivial invertible sheaf is a
nontrivial scheme (having at least two distinct points corresponding to `(0)` and `(X)`). -/
theorem nontrivial_projectiveBundle_trivial_specIntPoly :
    Nontrivial
      ((Spec (.of (Polynomial ℤ))).projectiveBundle
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial
          (Spec (.of (Polynomial ℤ)))).toQuasicoherent) := by
  let X₀ := Spec (.of (Polynomial ℤ))
  let L₀ := TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X₀
  let e := X₀.projectiveBundleInvertibleIso L₀
  let p₀ : X₀ := ⟨⊥, ⟨bot_ne_top, fun h ↦ by simpa only [Ideal.mem_bot, mul_eq_zero] using h⟩⟩
  let p₁ : X₀ := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  have hp : p₀ ≠ p₁ := fun h ↦ by
    have hX : Polynomial.X ∈ (⊥ : Ideal (Polynomial ℤ)) := by
      have h' : (⊥ : Ideal (Polynomial ℤ)) = Ideal.span {Polynomial.X} :=
        congrArg PrimeSpectrum.asIdeal h
      rw [h']
      exact Ideal.subset_span rfl
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)
  refine ⟨⟨e.inv.base p₀, e.inv.base p₁, fun h ↦ hp ?_⟩⟩
  have hinv (x : X₀) : e.hom.base (e.inv.base x) = x := by
    have h1 := congrArg (fun f : X₀ ⟶ X₀ ↦ f.base x) e.inv_hom_id
    simpa only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply,
      Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.id_apply] using h1
  exact (hinv p₀).symm.trans ((congrArg e.hom.base h).trans (hinv p₁))

end Witnesses

end AlgebraicGeometry.Scheme

end
