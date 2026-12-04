module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.Basic
public import PaperLib.AlgebraicGeometry.TangentPositivity.BundlePicard

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Splitting Projectively Trivial Vector Bundles of Arbitrary Rank

This module completes the splitting of projectively trivial fixed-rank vector bundles on a smooth
projective variety `Y` over `K = \overline{K}`:

1. `picard_freeProjBundle_decomp`: every invertible sheaf on
   `Y.projectiveBundle (freeQcoh Y n)` (`n ≥ 1`) has Picard class
   `π₀^* [L] * (α^* [𝒪_{ℙⁿ}(1)]) ^ k` for some `L : InvertibleSheaf Y` and `k : ℤ`.
2. `exists_lineSum_iso_of_isProjectivelyTrivial`: every projectively trivial `G : FixedRank Y r`
   (`r ≥ 1`) is isomorphic to `FixedRank.lineSum M r` for some `M : InvertibleSheaf Y`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite Order Polynomial
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

section PicardDecomposition

/-- Every invertible sheaf on `ℙ_Y(𝒪_Y^{⊕(n+1)})` (`n ≥ 1`) splits in `Pic` as a pullback
from `Y` twisted by an integer power of `α^* 𝒪_{ℙⁿ_K}(1)`. -/
theorem picard_freeProjBundle_decomp (K : Type u) [Field K] [IsAlgClosed K]
    (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [hY : Y.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [NeZero n] (M : InvertibleSheaf (Y.projectiveBundle (freeQcoh Y n))) :
    ∃ (L : InvertibleSheaf Y) (k : ℤ),
      LineBundleClass.mk M =
        LineBundleClass.pullback (Y.projectiveBundleToBase (freeQcoh Y n))
            (LineBundleClass.mk L) *
          (LineBundleClass.pullback (freeProjMap Y K n)
            (LineBundleClass.mk (projectiveSpaceTwistingOne K n))) ^ k := by
  have _ : IsIntegral Y := hY.toIsSmoothVarietyOver.toIsIntegral
  have _ : AlgebraicGeometry.IsNoetherian Y := Scheme.IsVarietyOver.isNoetherian K
  have _ : IsRegular Y := Scheme.IsSmoothVarietyOver.isRegular K
  have ⟨hP_int, hP_noeth, hP_reg⟩ := freeBundle_smooth_properties K Y n
  let P := Y.projectiveBundle (freeQcoh Y n)
  let π₀ := Y.projectiveBundleToBase (freeQcoh Y n)
  let α := freeProjMap Y K n
  have _ : Flat π₀ := flat_freeProjToBase K Y n
  have _ : Flat α := flat_freeProjMap K Y n
  have _ : IsNormalScheme P :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular P
    isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : IsNormalScheme Y :=
    have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Y
    isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : IsIntegral (projectiveSpace K n) := inferInstance
  have _ : AlgebraicGeometry.IsNoetherian (projectiveSpace K n) := inferInstance
  have _ : IsRegular (projectiveSpace K n) := inferInstance
  have _ : IsNormalScheme (projectiveSpace K n) := inferInstance
  let W := α ⁻¹ᵁ projectiveSpaceBasicOpen K n 0
  have _ : Nonempty W := nonempty_freeBundle_open_zero K Y n
  have _ : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have _ : AlgebraicGeometry.IsNoetherian W.toScheme := inferInstance
  have _ : IsNormalScheme W.toScheme := IsNormalScheme.opens W
  let c := (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular P).symm
    (Additive.ofMul (LineBundleClass.mk M))
  obtain ⟨c_Y, hc_Y⟩ := flatClassGroupPullback_proj_open_surjective n hP_int hP_noeth hP_reg
    W rfl (SchemeWeilDivisor.restrictClassGroup W c)
  have hker : c - SchemeWeilDivisor.flatClassGroupPullback π₀ c_Y ∈
      (SchemeWeilDivisor.restrictClassGroup W).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero, ← hc_Y]
    change (SchemeWeilDivisor.flatClassGroupPullback (W.ι ≫ π₀)) c_Y = _
    rw [SchemeWeilDivisor.flatClassGroupPullback_comp, AddMonoidHom.comp_apply,
      SchemeWeilDivisor.flatClassGroupPullback_opens_ι W]
  obtain ⟨p₀, hp₀_set, hp₀_ram⟩ :=
    codimensionOnePoint_notMem_basicOpen_zero_unique K Y n hP_int hP_noeth hP_reg
  let g₀ : (WeilDivisor.OrderSystem.ofScheme P).ClassGroup :=
    (WeilDivisor.OrderSystem.ofScheme P).divisorClass (WeilDivisor.ofPoint p₀)
  have hmem_zmult : c - SchemeWeilDivisor.flatClassGroupPullback π₀ c_Y ∈
      AddSubgroup.zmultiples g₀ := by
    have hclos : AddSubgroup.closure
        (⇑(WeilDivisor.OrderSystem.ofScheme P).divisorClass ∘ WeilDivisor.ofPoint ''
          {z : CodimensionOnePoint P | (z : P) ∉ W}) ≤
        AddSubgroup.zmultiples g₀ := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      have hzp : z = p₀ := by
        have hmem : z ∈ {w : CodimensionOnePoint P | (w : P) ∉ W} := hz
        rw [hp₀_set, Set.mem_singleton_iff] at hmem
        exact hmem
      subst hzp
      exact AddSubgroup.mem_zmultiples g₀
    rw [SchemeWeilDivisor.ker_restrictClassGroup_eq_closure] at hker
    exact hclos hker
  obtain ⟨k₀, hk₀⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem_zmult
  let d₀ : (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).ClassGroup :=
    (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).divisorClass
      (WeilDivisor.ofPoint (projectiveSpaceHyperplane K n))
  have hg₀_eq : g₀ = SchemeWeilDivisor.flatClassGroupPullback α d₀ := by
    dsimp only [g₀, d₀]
    rw [SchemeWeilDivisor.flatClassGroupPullback_divisorClass, hp₀_ram]
  have hc_eq : c = SchemeWeilDivisor.flatClassGroupPullback π₀ c_Y +
      k₀ • SchemeWeilDivisor.flatClassGroupPullback α d₀ := by
    rw [← hg₀_eq, hk₀, add_comm, sub_add_cancel]
  have hpic := congrArg (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular P) hc_eq
  rw [AddEquiv.apply_symm_apply, map_add, map_zsmul,
    weilClassGroupEquivPicardOfRegular_flatPullback π₀ c_Y,
    weilClassGroupEquivPicardOfRegular_flatPullback α d₀] at hpic
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective
    (Additive.toMul (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular Y c_Y))
  obtain ⟨k₁, hk₁⟩ := exists_zsmul_eq_projectiveSpaceTwistingOne K n
    (Scheme.CartierDivisor.weilClassGroupEquivPicardOfRegular (projectiveSpace K n) d₀)
  refine ⟨L, k₀ * k₁, ?_⟩
  have hpic' : Additive.ofMul (LineBundleClass.mk M) =
      Additive.ofMul (LineBundleClass.pullback π₀ (LineBundleClass.mk L)) +
        (k₀ * k₁) • Additive.ofMul (LineBundleClass.pullback α
          (LineBundleClass.mk (projectiveSpaceTwistingOne K n))) := by
    rw [hpic, ← hL]
    congr 1
    rw [hk₁, toMul_zsmul, toMul_ofMul, ← LineBundleClass.pullbackHom_apply, map_zpow,
      LineBundleClass.pullbackHom_apply, ← toMul_ofMul (LineBundleClass.pullback α _),
      ← toMul_zsmul, ofMul_toMul, smul_smul, toMul_ofMul]
  simpa only [toMul_add, toMul_zsmul, toMul_ofMul, ofMul_toMul] using congrArg Additive.toMul hpic'

end PicardDecomposition

section BundleSplitting

private lemma localizationsMap_comp_id' {A B σ τ : Type u}
    [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
    [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (g : ℬ →+*ᵍ 𝒜)
    (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map g)
    (hgf : g.comp f = GradedRingHom.id 𝒜) (m : ℤ) (z : ProjectiveSpectrum 𝒜)
    {p : ProjectiveSpectrum.comap f hf (ProjectiveSpectrum.comap g hg z) ∈
      (⊤ : (Proj 𝒜).Opens)}
    (s : Γ(Proj.twistingSheaf 𝒜 m, ⊤)) :
    ProjectiveSpectrum.TwistingSheaf.localizationsMap g hg z
        (ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf
          (ProjectiveSpectrum.comap g hg z) (s.1 ⟨_, p⟩)) =
      s.1 ⟨z, trivial⟩ := by
  have h1 := DFunLike.congr_fun
    (ProjectiveSpectrum.TwistingSheaf.localizationsMap_comp f hf g hg z).symm (s.1 ⟨_, p⟩)
  refine h1.trans ?_
  have key : ∀ (k : 𝒜 →+*ᵍ 𝒜) (hk : HomogeneousIdeal.irrelevant 𝒜 ≤
        (HomogeneousIdeal.irrelevant 𝒜).map k) (hkid : k = GradedRingHom.id 𝒜)
      (q : ProjectiveSpectrum.comap k hk z ∈ (⊤ : (Proj 𝒜).Opens)),
      ProjectiveSpectrum.TwistingSheaf.localizationsMap k hk z (s.1 ⟨_, q⟩) =
        s.1 ⟨z, trivial⟩ := by
    rintro k hk rfl q
    exact ProjectiveSpectrum.TwistingSheaf.localizationsMap_id z (s.1 ⟨z, trivial⟩)
  exact key (g.comp f) (HomogeneousIdeal.irrelevant_le_map_comp hf hg) hgf p

private lemma twistingSheafMap_bijective_top_of_inv' {A B σ τ : Type u}
    [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
    [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜) (hφψ : φ.comp ψ = GradedRingHom.id ℬ)
    (hψφ : ψ.comp φ = GradedRingHom.id 𝒜)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hψ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map ψ)
    (m : ℤ) :
    Function.Bijective ((Proj.twistingSheafMap φ hφ m).app (⊤ : (Proj 𝒜).Opens)) := by
  refine ⟨fun s₁ s₂ hs ↦ ?_, fun t ↦ ?_⟩
  · refine Proj.twistingSheaf.ext fun y ↦ ?_
    have hy := congrArg
      (fun u : Γ(Proj.twistingSheaf ℬ m, Proj.map φ hφ ⁻¹ᵁ (⊤ : (Proj 𝒜).Opens)) ↦
        ProjectiveSpectrum.TwistingSheaf.localizationsMap ψ hψ y.1
          (u.1 ⟨ProjectiveSpectrum.comap ψ hψ y.1,
            (trivial : ProjectiveSpectrum.comap ψ hψ y.1 ∈
              Proj.map φ hφ ⁻¹ᵁ (⊤ : (Proj 𝒜).Opens))⟩))
      hs
    rw [Proj.twistingSheafMap_app] at hy
    erw [Proj.twistingSheaf.comap_apply, Proj.twistingSheaf.comap_apply] at hy
    erw [localizationsMap_comp_id' φ hφ ψ hψ hψφ m y.1 s₁,
      localizationsMap_comp_id' φ hφ ψ hψ hψφ m y.1 s₂] at hy
    exact hy
  · let s : Γ(Proj.twistingSheaf 𝒜 m, ⊤) :=
      Proj.twistingSheaf.comap ψ hψ (U := Proj.map φ hφ ⁻¹ᵁ (⊤ : (Proj 𝒜).Opens))
        (V := (⊤ : (Proj 𝒜).Opens)) (fun _ _ ↦ trivial) t
    refine ⟨s, Proj.twistingSheaf.ext fun z ↦ ?_⟩
    rw [Proj.twistingSheafMap_app]
    erw [Proj.twistingSheaf.comap_apply, Proj.twistingSheaf.comap_apply]
    have h1 := DFunLike.congr_fun
      (ProjectiveSpectrum.TwistingSheaf.localizationsMap_comp ψ hψ φ hφ z.1).symm
      (t.1 ⟨_, trivial⟩)
    refine h1.trans ?_
    have key : ∀ (k : ℬ →+*ᵍ ℬ) (hk : HomogeneousIdeal.irrelevant ℬ ≤
          (HomogeneousIdeal.irrelevant ℬ).map k) (hkid : k = GradedRingHom.id ℬ)
        (q : ProjectiveSpectrum.comap k hk z.1 ∈
          Proj.map φ hφ ⁻¹ᵁ (⊤ : (Proj 𝒜).Opens)),
        ProjectiveSpectrum.TwistingSheaf.localizationsMap k hk z.1 (t.1 ⟨_, q⟩) = t.1 z := by
      rintro k hk rfl q
      exact ProjectiveSpectrum.TwistingSheaf.localizationsMap_id z.1 (t.1 z)
    exact key (φ.comp ψ) (HomogeneousIdeal.irrelevant_le_map_comp hψ hφ) hφψ _

private noncomputable def symSectionsGradedHomLocal' {Y : Scheme.{u}}
    (E : QuasicoherentSheaf Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U)
        ((Scheme.Modules.sectionsFunctor U).obj (E.obj : Y.Modules)) →+*ᵍ
      (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj E).obj).gradedSectionsGrading
        U where
  __ := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).toRingHom
  map_mem hx :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff E hU _ _).mpr hx

private noncomputable def symSectionsGradedHomInvLocal' {Y : Scheme.{u}}
    (E : QuasicoherentSheaf Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj E).obj).gradedSectionsGrading
        U →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U)
        ((Scheme.Modules.sectionsFunctor U).obj (E.obj : Y.Modules)) where
  __ := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).symm.toRingHom
  map_mem {_ x} hx :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff E hU _ _).mp <| by
      convert hx using 1
      exact (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).apply_symm_apply x

private lemma symSections_hw {Y : Scheme.{u}}
    (GQ : QuasicoherentSheaf Y) (U : Y.AffineZariskiSite) :
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj GQ).obj
    let ℬ := A.gradedSectionsGrading U.toOpens
    (⊤ : (Proj ℬ).Opens) =
      colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens) :=
  (top_unique fun x _ ↦ by
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj GQ).obj
    change (colimit.ι A.relativeProjGluingData.functor U).base x ∈
      A.relativeProjToBase ⁻¹ᵁ U.toOpens
    rw [A.relativeProjToBase_preimage U]
    exact Set.mem_range_self x).symm

private lemma symSections_hψ_irr {Y : Scheme.{u}}
    (GQ : QuasicoherentSheaf Y) (U : Y.AffineZariskiSite) :
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj GQ).obj
    let R := Γ(Y, U.toOpens)
    let M := (Scheme.Modules.sectionsFunctor U.toOpens).obj GQ.obj
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
    let ℬ := A.gradedSectionsGrading U.toOpens
    HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant ℬ).map (symSectionsGradedHomInvLocal' GQ U.2) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ U.2).symm.surjective

private lemma symSections_hpre {Y : Scheme.{u}}
    (GQ : QuasicoherentSheaf Y) (U : Y.AffineZariskiSite) :
    let R := Γ(Y, U.toOpens)
    let M := (Scheme.Modules.sectionsFunctor U.toOpens).obj GQ.obj
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj GQ).obj
    let ℬ := A.gradedSectionsGrading U.toOpens
    (⊤ : (Proj 𝒜).Opens) =
      Proj.map (symSectionsGradedHomInvLocal' GQ U.2) (symSections_hψ_irr GQ U) ⁻¹ᵁ
        (⊤ : (Proj ℬ).Opens) :=
  (top_unique fun _ _ ↦ trivial).symm

private noncomputable def pushforwardTwistingSectionsAddHom {Y : Scheme.{u}}
    (GQ : QuasicoherentSheaf Y) (U : Y.AffineZariskiSite) (k : ℤ) :
    ((Scheme.Modules.sectionsFunctor U.toOpens).obj
        ((Scheme.Modules.pushforward (Y.projectiveBundleToBase GQ)).obj
          (Y.projectiveBundleTwistingSheaf GQ k))) →+
      Γ(Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U.toOpens)
        ((Scheme.Modules.sectionsFunctor U.toOpens).obj GQ.obj)) k, ⊤) :=
  let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj GQ).obj
  let Uo := U.toOpens
  let R := Γ(Y, Uo)
  let M := (Scheme.Modules.sectionsFunctor Uo).obj GQ.obj
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let ℬ := A.gradedSectionsGrading Uo
  let πU := ((A.relativeProjTwistingSheafGlueData k).π U).app (A.relativeProjToBase ⁻¹ᵁ Uo)
  let resW := (Proj.twistingSheaf ℬ k).presheaf.map (eqToHom (symSections_hw GQ U)).op
  let ψ := symSectionsGradedHomInvLocal' GQ U.2
  let resψ := (Proj.twistingSheaf 𝒜 k).presheaf.map (eqToHom (symSections_hpre GQ U)).op
  let Tψ := (Proj.twistingSheafMap ψ (symSections_hψ_irr GQ U) k).app (⊤ : (Proj ℬ).Opens)
  resψ.hom.comp (Tψ.hom.comp (resW.hom.comp πU.hom))

private lemma pushforwardTwistingSectionsAddHom_bijective {Y : Scheme.{u}}
    (GQ : QuasicoherentSheaf Y) (U : Y.AffineZariskiSite) (k : ℤ) :
    Function.Bijective (pushforwardTwistingSectionsAddHom GQ U k) := by
  let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj GQ).obj
  let Uo := U.toOpens
  have hUo : IsAffineOpen Uo := U.2
  let R := Γ(Y, Uo)
  let M := (Scheme.Modules.sectionsFunctor Uo).obj GQ.obj
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let ℬ := A.gradedSectionsGrading Uo
  let πU := ((A.relativeProjTwistingSheafGlueData k).π U).app (A.relativeProjToBase ⁻¹ᵁ Uo)
  have hπbij : Function.Bijective πU :=
    (A.relativeProjTwistingSheafGlueData k).bijective_π_app
      (A.bijective_relativeProjTwistingSheafGlueData_map_app k)
      (A.relativeProjToBase_preimage U).le
  have hresW_bij : Function.Bijective
      ((Proj.twistingSheaf ℬ k).presheaf.map (eqToHom (symSections_hw GQ U)).op) := by
    have key : ∀ {V₁ V₂ : (Proj ℬ).Opens} (h : V₁ = V₂),
        Function.Bijective ((Proj.twistingSheaf ℬ k).presheaf.map (eqToHom h).op) := by
      rintro V₁ _ rfl; simpa using Function.bijective_id
    exact key (symSections_hw GQ U)
  let φ := symSectionsGradedHomLocal' GQ hUo
  let ψ := symSectionsGradedHomInvLocal' GQ hUo
  have hφψ : φ.comp ψ = GradedRingHom.id ℬ := GradedRingHom.ext fun x ↦
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ hUo).apply_symm_apply x
  have hψφ : ψ.comp φ = GradedRingHom.id 𝒜 := GradedRingHom.ext fun x ↦
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ hUo).symm_apply_apply x
  have hφ_irr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ hUo).surjective
  have hψ_irr := symSections_hψ_irr GQ U
  have hresψ_bij : Function.Bijective
      ((Proj.twistingSheaf 𝒜 k).presheaf.map (eqToHom (symSections_hpre GQ U)).op) := by
    have key : ∀ {V₁ V₂ : (Proj 𝒜).Opens} (h : V₁ = V₂),
        Function.Bijective ((Proj.twistingSheaf 𝒜 k).presheaf.map (eqToHom h).op) := by
      rintro V₁ _ rfl; simpa using Function.bijective_id
    exact key (symSections_hpre GQ U)
  have hTψ_bij : Function.Bijective
      ((Proj.twistingSheafMap ψ hψ_irr k).app (⊤ : (Proj ℬ).Opens)) :=
    twistingSheafMap_bijective_top_of_inv' ψ φ hψφ hφψ hψ_irr hφ_irr k
  exact hresψ_bij.comp (hTψ_bij.comp (hresW_bij.comp hπbij))

private lemma symSections_resψ_Tψ_resW_smul {R : Type u} [CommRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    {B : Type u} [CommRing B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]
    {W₀ : (Proj ℬ).Opens} (hW : (⊤ : (Proj ℬ).Opens) = W₀)
    (ψ : ℬ →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
    (hψ_irr : HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ≤
      (HomogeneousIdeal.irrelevant ℬ).map ψ)
    (hcomm : ∀ r : R, ψ (algebraMap R B r) = algebraMap R (_root_.SymmetricAlgebra R M) r)
    (k : ℤ) (r : R)
    (y x : Γ(Proj.twistingSheaf ℬ k, W₀))
    (hy : ∀ w : W₀, y.1 w = Localization.mk (algebraMap R B r) 1 * x.1 w) :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
    let resW := (Proj.twistingSheaf ℬ k).presheaf.map (eqToHom hW).op
    let hpre : (⊤ : (Proj 𝒜).Opens) = Proj.map ψ hψ_irr ⁻¹ᵁ (⊤ : (Proj ℬ).Opens) :=
      (top_unique fun _ _ ↦ trivial).symm
    let resψ := (Proj.twistingSheaf 𝒜 k).presheaf.map (eqToHom hpre).op
    let Tψ := (Proj.twistingSheafMap ψ hψ_irr k).app (⊤ : (Proj ℬ).Opens)
    resψ (Tψ (resW y)) =
      (Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜) r) • resψ (Tψ (resW x)) := by
  intro 𝒜 resW hpre resψ Tψ
  refine Proj.twistingSheaf.ext fun (z : (⊤ : (Proj 𝒜).Opens)) ↦ ?_
  let z₀ : (⊤ : (Proj 𝒜).Opens) := ⟨z.1, trivial⟩
  let z' : Proj.map ψ hψ_irr ⁻¹ᵁ (⊤ : (Proj ℬ).Opens) := ⟨z.1, trivial⟩
  let z'' : (⊤ : (Proj ℬ).Opens) := ⟨ProjectiveSpectrum.comap ψ hψ_irr z.1, trivial⟩
  have hresA_apply : ∀ {V₁ V₂ : (Proj 𝒜).Opens} (h : V₁ = V₂)
      (t : Γ(Proj.twistingSheaf 𝒜 k, V₂)) (a : V₁),
      ((Proj.twistingSheaf 𝒜 k).presheaf.map (eqToHom h).op t).1 a =
        t.1 ⟨a.1, h ▸ a.2⟩ := by
    rintro V₁ _ rfl t a; rfl
  have hresB_apply : ∀ {V₁ V₂ : (Proj ℬ).Opens} (h : V₁ = V₂)
      (t : Γ(Proj.twistingSheaf ℬ k, V₂)) (a : V₁),
      ((Proj.twistingSheaf ℬ k).presheaf.map (eqToHom h).op t).1 a =
        t.1 ⟨a.1, h ▸ a.2⟩ := by
    rintro V₁ _ rfl t a; rfl
  have hT_z : ∀ t : Γ(Proj.twistingSheaf ℬ k, ⊤),
      (resψ (Tψ t)).1 z = ProjectiveSpectrum.TwistingSheaf.localizationsMap ψ hψ_irr z.1
        (t.1 z'') := by
    intro t
    refine (hresA_apply hpre (Tψ t) z₀).trans ?_
    have hcom : Tψ = AddCommGrpCat.ofHom
        (Proj.twistingSheaf.comap ψ hψ_irr (U := (⊤ : (Proj ℬ).Opens)) Set.Subset.rfl) :=
      Proj.twistingSheafMap_app ψ hψ_irr (⊤ : (Proj ℬ).Opens)
    rw [hcom]
    exact Proj.twistingSheaf.comap_apply ψ hψ_irr Set.Subset.rfl t z'
  have hres_mul : (resW y).1 z'' =
      Localization.mk (algebraMap R B r) 1 * (resW x).1 z'' :=
    (hresB_apply hW y z'').trans
      ((hy ⟨z''.1, hW ▸ trivial⟩).trans
        (congrArg (Localization.mk (algebraMap R B r) 1 * ·) (hresB_apply hW x z'').symm))
  have hrhs := Proj.twistingSheaf.smul_apply
    (Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜) r) (resψ (Tψ (resW x))) z
  have hmk1 : ProjectiveSpectrum.TwistingSheaf.localizationsMap ψ hψ_irr z.1
      (Localization.mk (algebraMap R B r)
        (1 : (ProjectiveSpectrum.comap ψ hψ_irr z.1).asHomogeneousIdeal.toIdeal.primeCompl)) =
      Localization.mk (algebraMap R (_root_.SymmetricAlgebra R M) r) 1 :=
    (ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk ψ hψ_irr z.1 (algebraMap R B r) 1).trans
      (congrArg₂ Localization.mk (hcomm r) (Subtype.ext (map_one ψ)))
  have hbase : ((Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜) r).1 z).val =
      Localization.mk (algebraMap R (_root_.SymmetricAlgebra R M) r) 1 :=
    TauCeti.SymmetricAlgebra.val_baseRingToGlobalSections_apply r z
  refine (hT_z (resW y)).trans ?_
  refine Eq.trans ?_ hrhs.symm
  refine (congrArg (ProjectiveSpectrum.TwistingSheaf.localizationsMap ψ hψ_irr z.1)
    hres_mul).trans ?_
  refine (map_mul (ProjectiveSpectrum.TwistingSheaf.localizationsMap ψ hψ_irr z.1) _ _).trans ?_
  exact congrArg₂ (· * ·) (hmk1.trans hbase.symm) (hT_z (resW x)).symm

private lemma relProj_chart_app_val {Y : Scheme.{u}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (U : Y.AffineZariskiSite) (r : Γ(Y, U.toOpens))
    (x : colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ
      (A.relativeProjToBase ⁻¹ᵁ U.toOpens)) :
    (((colimit.ι A.relativeProjGluingData.functor U ≫
        A.relativeProjToBase).app U.toOpens r).1 x).val =
      Localization.mk (algebraMap Γ(Y, U.toOpens)
        (DirectSum ℕ fun m ↦ Γ(A.X m, U.toOpens)) r) 1 := by
  rw [Scheme.Hom.app_eq_appLE]
  exact Proj.val_appLE_apply U.2 _ _ (A.relativeProjCover_f_relativeProjToBase U) le_rfl r x

private lemma relProj_resψ_Tψ_resW_smul {Y : Scheme.{u}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (U : Y.AffineZariskiSite) {M : Type u} [AddCommGroup M] [Module Γ(Y, U.toOpens) M]
    (hW : (⊤ : (Proj (A.gradedSectionsGrading U.toOpens)).Opens) =
      colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens))
    (ψ : A.gradedSectionsGrading U.toOpens →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U.toOpens) M)
    (hψ_irr : HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U.toOpens) M) ≤
      (HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U.toOpens)).map ψ)
    (hcomm : ∀ c : Γ(Y, U.toOpens),
      ψ (algebraMap Γ(Y, U.toOpens) (DirectSum ℕ fun m ↦ Γ(A.X m, U.toOpens)) c) =
        algebraMap Γ(Y, U.toOpens) (_root_.SymmetricAlgebra Γ(Y, U.toOpens) M) c)
    (k : ℤ) (r : Γ(Y, U.toOpens))
    (s : (Scheme.Modules.sectionsFunctor U.toOpens).obj
      ((Scheme.Modules.pushforward A.relativeProjToBase).obj
        (A.relativeProjTwistingSheaf k))) :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U.toOpens) M
    let ℬ := A.gradedSectionsGrading U.toOpens
    let πU := ((A.relativeProjTwistingSheafGlueData k).π U).app
      (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
    let resW := (Proj.twistingSheaf ℬ k).presheaf.map (eqToHom hW).op
    let hpre : (⊤ : (Proj 𝒜).Opens) = Proj.map ψ hψ_irr ⁻¹ᵁ (⊤ : (Proj ℬ).Opens) :=
      (top_unique fun _ _ ↦ trivial).symm
    let resψ := (Proj.twistingSheaf 𝒜 k).presheaf.map (eqToHom hpre).op
    let Tψ := (Proj.twistingSheafMap ψ hψ_irr k).app (⊤ : (Proj ℬ).Opens)
    resψ (Tψ (resW (πU (r • s)))) = r • resψ (Tψ (resW (πU s))) := by
  intro 𝒜 ℬ πU resW hpre resψ Tψ
  let s0 : Γ(A.relativeProjTwistingSheaf k, A.relativeProjToBase ⁻¹ᵁ U.toOpens) := s
  let W₀ : (Proj ℬ).Opens :=
    colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
  let πUs : Γ(Proj.twistingSheaf ℬ k, W₀) := πU s0
  let πUrs : Γ(Proj.twistingSheaf ℬ k, W₀) := πU (r • s)
  let rU : Γ(Proj ℬ, W₀) :=
    (colimit.ι A.relativeProjGluingData.functor U ≫ A.relativeProjToBase).app U.toOpens r
  have hsmul_proj : r • s = A.relativeProjToBase.app U.toOpens r • s0 :=
    TauCeti.AlgebraicGeometry.pushforward_obj_smul
      A.relativeProjToBase (A.relativeProjTwistingSheaf k) r s
  have h1 := Scheme.Modules.Hom.app_smul ((A.relativeProjTwistingSheafGlueData k).π U)
    (A.relativeProjToBase.app U.toOpens r) s0
  have h2 := TauCeti.AlgebraicGeometry.pushforward_obj_smul
    (colimit.ι A.relativeProjGluingData.functor U)
    ((A.relativeProjTwistingSheafGlueData k).obj U)
    (A.relativeProjToBase.app U.toOpens r) (πU s0)
  have hy : ∀ w : W₀, πUrs.1 w =
      Localization.mk (algebraMap Γ(Y, U.toOpens)
        (DirectSum ℕ fun m ↦ Γ(A.X m, U.toOpens)) r) 1 * πUs.1 w := by
    intro w
    let fU := colimit.ι A.relativeProjGluingData.functor U
    have hcomp_eq : (fU.app (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
        (A.relativeProjToBase.app U.toOpens r) : Γ(Proj ℬ, W₀)) = rU :=
      (ConcreteCategory.congr_hom (Scheme.Hom.comp_app fU A.relativeProjToBase U.toOpens) r).symm
    have hπ : πUrs = rU • πUs :=
      ((congrArg πU hsmul_proj).trans h1).trans
        (h2.trans (congrArg (fun z : Γ(Proj ℬ, W₀) ↦ z • πUs) hcomp_eq))
    rw [hπ]
    refine (Proj.twistingSheaf.smul_apply rU πUs w).trans ?_
    exact congrArg (· * πUs.1 w) (relProj_chart_app_val A U r w)
  have hmain := symSections_resψ_Tψ_resW_smul ℬ hW ψ hψ_irr hcomm k r πUrs πUs hy
  exact hmain.trans
    (Scheme.Modules.base_smul_globalSections Γ(Y, U.toOpens) (Proj 𝒜) _ r _).symm

private lemma pushforwardTwistingSectionsAddHom_map_smul {Y : Scheme.{u}}
    (GQ : QuasicoherentSheaf Y) (U : Y.AffineZariskiSite) (k : ℤ)
    (r : Γ(Y, U.toOpens))
    (s : (Scheme.Modules.sectionsFunctor U.toOpens).obj
      ((Scheme.Modules.pushforward (Y.projectiveBundleToBase GQ)).obj
        (Y.projectiveBundleTwistingSheaf GQ k))) :
    pushforwardTwistingSectionsAddHom GQ U k (r • s) =
      r • pushforwardTwistingSectionsAddHom GQ U k s :=
  relProj_resψ_Tψ_resW_smul ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj GQ).obj U
    (symSections_hw GQ U) (symSectionsGradedHomInvLocal' GQ U.2) (symSections_hψ_irr GQ U)
    (fun c ↦
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv GQ U.2).symm.commutes c)
    k r s

private noncomputable def pushforwardTwistingSectionsLinearEquiv {Y : Scheme.{u}}
    (GQ : QuasicoherentSheaf Y) (U : Y.AffineZariskiSite) (k : ℤ) :
    ((Scheme.Modules.sectionsFunctor U.toOpens).obj
        ((Scheme.Modules.pushforward (Y.projectiveBundleToBase GQ)).obj
          (Y.projectiveBundleTwistingSheaf GQ k))) ≃ₗ[Γ(Y, U.toOpens)]
      Γ(Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U.toOpens)
        ((Scheme.Modules.sectionsFunctor U.toOpens).obj GQ.obj)) k, ⊤) :=
  LinearEquiv.ofBijective
    { toFun := pushforwardTwistingSectionsAddHom GQ U k
      map_add' := (pushforwardTwistingSectionsAddHom GQ U k).map_add
      map_smul' := pushforwardTwistingSectionsAddHom_map_smul GQ U k }
    (pushforwardTwistingSectionsAddHom_bijective GQ U k)

private lemma exists_rat_free_affineOpen {Y : Scheme.{u}} [Nonempty Y] {r : ℕ}
    (G : FixedRank Y r) (L : InvertibleSheaf Y) :
    ∃ (U : Y.AffineZariskiSite) (_ : Nonempty U.toOpens) (V_L : Y.Opens)
      (_ : U.toOpens ≤ V_L),
      Nonempty ((Scheme.Modules.sectionsFunctor U.toOpens).obj G.obj.obj ≃ₗ[Γ(Y, U.toOpens)]
        (Fin r → Γ(Y, U.toOpens))) ∧
      Nonempty (_root_.SheafOfModules.free (R := Y.ringCatSheaf.over V_L) PUnit ≅
        L.obj.over V_L) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨V_G, hyVG, σ, _, _⟩ := G.obj.exists_generatingSections y
  obtain ⟨V_L, t_L, hyVL⟩ := Scheme.Modules.exists_mem_trivialization L.obj y
  obtain ⟨U, hU, hyU, hUVW⟩ :=
    exists_isAffineOpen_mem_and_subset (U := V_G ⊓ V_L) ⟨hyVG, hyVL⟩
  have hUV_G : U ≤ V_G := hUVW.trans inf_le_left
  have hUV_L : U ≤ V_L := hUVW.trans inf_le_right
  have hcard : Nat.card σ.I = r := by
    rw [← G.obj.rank_apply_eq_natCard hyVG σ, G.rank_apply]
  have hFin : Fintype σ.I := Fintype.ofFinite σ.I
  have hcard' : Fintype.card σ.I = Fintype.card (Fin r) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  let eI : σ.I ≃ Fin r := Fintype.equivOfCardEq hcard'
  let eOverV : G.obj.obj.over V_G ≅ _root_.SheafOfModules.free σ.I := (asIso σ.π).symm
  let W_ov : Over V_G := Over.mk (homOfLE hUV_G)
  let ev_iso := (SheafOfModules.evaluation (Y.ringCatSheaf.over V_G) (op W_ov)).mapIso eOverV ≪≫
    TauCeti.SheafOfModules.evaluationFreeIso (R := Y.sheaf.over V_G) σ.I (op W_ov)
  let eSec : (Scheme.Modules.sectionsFunctor U).obj G.obj.obj ≃ₗ[Γ(Y, U)]
      (σ.I → Γ(Y, U)) :=
    { toLinearMap := ev_iso.hom.hom
      invFun := ev_iso.inv.hom
      left_inv := fun x ↦ ConcreteCategory.congr_hom ev_iso.hom_inv_id x
      right_inv := fun y ↦ ConcreteCategory.congr_hom ev_iso.inv_hom_id y }
  let b_lin : (Scheme.Modules.sectionsFunctor U).obj G.obj.obj ≃ₗ[Γ(Y, U)]
      (Fin r → Γ(Y, U)) :=
    eSec.trans (LinearEquiv.funCongrLeft Γ(Y, U) Γ(Y, U) eI.symm)
  exact ⟨⟨U, hU⟩, ⟨⟨y, hyU⟩⟩, V_L, hUV_L, ⟨b_lin⟩, ⟨t_L⟩⟩

private noncomputable def sectionsLinearEquivOfOverIso {Y : Scheme.{u}} {A B : Y.Modules}
    {U V : Y.Opens} (hUV : U ≤ V) (e : A.over V ≅ B.over V) :
    (Scheme.Modules.sectionsFunctor U).obj A ≃ₗ[Γ(Y, U)]
      (Scheme.Modules.sectionsFunctor U).obj B :=
  let W_ov : Over V := Over.mk (homOfLE hUV)
  let ev_iso := (SheafOfModules.evaluation (Y.ringCatSheaf.over V) (op W_ov)).mapIso e
  { toLinearMap := ev_iso.hom.hom
    invFun := ev_iso.inv.hom
    left_inv := fun x ↦ ConcreteCategory.congr_hom ev_iso.hom_inv_id x
    right_inv := fun y ↦ ConcreteCategory.congr_hom ev_iso.inv_hom_id y }

private noncomputable def sectionsTensorInvertibleLinearEquiv {Y : Scheme.{u}}
    (M : Y.Modules) (L : InvertibleSheaf Y) {U V_L : Y.Opens} (hUV : U ≤ V_L)
    (t_L : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over V_L) PUnit ≅ L.obj.over V_L) :
    (Scheme.Modules.sectionsFunctor U).obj (M ⊗ L.obj) ≃ₗ[Γ(Y, U)]
      (Scheme.Modules.sectionsFunctor U).obj M :=
  let eL : (Scheme.Modules.pullback V_L.ι).obj L.obj ≅ 𝟙_ V_L.toScheme.Modules :=
    ((Scheme.Modules.restrictFunctorIsoPullback V_L.ι).app L.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t_L).symm
  let ePull : (Scheme.Modules.pullback V_L.ι).obj (M ⊗ L.obj) ≅
      (Scheme.Modules.pullback V_L.ι).obj M :=
    ((Scheme.Modules.pullbackTensorRightIso V_L.ι L.obj).app M) ≪≫
      whiskerLeftIso ((Scheme.Modules.pullback V_L.ι).obj M) eL ≪≫
      (ρ_ ((Scheme.Modules.pullback V_L.ι).obj M))
  let eRest : (M ⊗ L.obj).restrict V_L.ι ≅ M.restrict V_L.ι :=
    ((Scheme.Modules.restrictFunctorIsoPullback V_L.ι).app (M ⊗ L.obj)) ≪≫ ePull ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback V_L.ι).app M).symm
  let eOver : (M ⊗ L.obj).over V_L ≅ M.over V_L :=
    ((Scheme.Modules.overEquiv V_L).unitIso.app ((M ⊗ L.obj).over V_L)) ≪≫
      (Scheme.Modules.overEquiv V_L).inverse.mapIso
        (((Scheme.Modules.overFunctorEquiv V_L).app (M ⊗ L.obj)) ≪≫ eRest ≪≫
          ((Scheme.Modules.overFunctorEquiv V_L).app M).symm) ≪≫
      ((Scheme.Modules.overEquiv V_L).unitIso.app (M.over V_L)).symm
  sectionsLinearEquivOfOverIso hUV eOver

private noncomputable def pushforward_pullback_iso_of_iso {X Y Z : Scheme.{u}}
    (π_X : X ⟶ Z) (π_Y : Y ⟶ Z) (e : X ≅ Y) (he : e.inv ≫ π_X = π_Y) (F : X.Modules) :
    (Scheme.Modules.pushforward π_Y).obj ((Scheme.Modules.pullback e.inv).obj F) ≅
      (Scheme.Modules.pushforward π_X).obj F :=
  let eqv : Y.Modules ≌ X.Modules :=
    CategoryTheory.Equivalence.mk
      (Scheme.Modules.pushforward e.inv) (Scheme.Modules.pushforward e.hom)
      ((Scheme.Modules.pushforwardId Y).symm ≪≫
        (Scheme.Modules.pushforwardCongr e.inv_hom_id.symm) ≪≫
        (Scheme.Modules.pushforwardComp e.inv e.hom).symm)
      ((Scheme.Modules.pushforwardComp e.hom e.inv) ≪≫
        (Scheme.Modules.pushforwardCongr e.hom_inv_id) ≪≫
        (Scheme.Modules.pushforwardId X))
  let hadj_pb : Scheme.Modules.pullback e.inv ≅ Scheme.Modules.pushforward e.hom :=
    (Scheme.Modules.pullbackPushforwardAdjunction e.inv).leftAdjointUniq eqv.symm.toAdjunction
  have hcomp : e.hom ≫ π_Y = π_X := by rw [← he, Iso.hom_inv_id_assoc]
  ((Scheme.Modules.pushforward π_Y).mapIso (hadj_pb.app F)) ≪≫
    (Scheme.Modules.pushforwardComp e.hom π_Y).app F ≪≫
    (Scheme.Modules.pushforwardCongr hcomp).app F

private lemma isIso_freeQcoh_eq_of_eq {Y : Scheme.{u}} {n r : ℕ} (hrn : n + 1 = r) :
    (toQuasicoherent Y).obj (FixedRank.free Y r).obj = freeQcoh Y n := by
  have hfin : Fin r = Fin (n + 1) := congrArg Fin hrn.symm
  refine ObjectProperty.FullSubcategory.ext ?_
  change (FixedRank.free Y r).obj.obj = (freeQcoh Y n).obj
  rw [FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj, hfin]

private lemma twisting_degree_eq_one_of_linearEquiv {R : Type u} [CommRing R] [IsDomain R]
    {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin (n + 1)) R M) {k : ℤ}
    (e : (Fin (n + 1) → R) ≃ₗ[R]
      Γ(Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) k, ⊤)) :
    k = 1 := by
  have _ : Nontrivial (Fin (n + 1)) := ⟨⟨0, ⟨1, by omega⟩, fun h ↦ by
    have h0 := congrArg Fin.val h
    simp at h0⟩⟩
  by_cases hneg : k < 0
  · exfalso
    have heq0 : ∀ s : Γ(Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) k, ⊤), s = 0 :=
      TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hneg b
    let x0 : Fin (n + 1) → R := fun _ ↦ 1
    have hx0 : e x0 = 0 := heq0 (e x0)
    have h0 : x0 = 0 := e.injective (hx0.trans (map_zero e).symm)
    have h1 : (1 : R) = 0 := congrFun h0 0
    exact one_ne_zero h1
  · have hk0 : 0 ≤ k := not_lt.mp hneg
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    let eSym := TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop m b
    let eAlg := _root_.SymmetricAlgebra.equivMvPolynomial b
    let eqv : SymmetricAlgebra R M ≃ₗ[R] MvPolynomial (Fin (n + 1)) R := eAlg.toLinearEquiv
    let eMv : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M m ≃ₗ[R]
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R m :=
      { toFun := fun x ↦ ⟨eqv x.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          exact (_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
            R M b m x.1).mpr x.2⟩
        invFun := fun y ↦ ⟨eqv.symm y.1, by
          rw [← _root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
            R M b m (eqv.symm y.1)]
          change (eAlg (eAlg.symm y.1)).IsHomogeneous m
          rw [eAlg.apply_symm_apply]
          exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp y.2⟩
        map_add' := fun x y ↦ Subtype.ext (eqv.map_add x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (eqv.map_smul c x.1)
        left_inv := fun x ↦ Subtype.ext (eqv.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eqv.apply_symm_apply y.1) }
    let eTotal : (Fin (n + 1) → R) ≃ₗ[R]
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R m :=
      e.trans (eSym.symm.trans eMv)
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · have hm : m = 0 := by omega
      subst hm
      exfalso
      let e0 : R ≃ₗ[R] MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0 :=
        { toFun := fun r ↦ ⟨MvPolynomial.C r,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_C (Fin (n + 1)) r)⟩
          invFun := fun p ↦ p.1.coeff 0
          map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
          map_smul' := fun c a ↦ Subtype.ext (by simp [Algebra.smul_def])
          left_inv := fun r ↦ by simp
          right_inv := fun p ↦ Subtype.ext <| by
            have hp : MvPolynomial.IsHomogeneous p.1 0 :=
              (MvPolynomial.mem_homogeneousSubmodule _ _).mp p.2
            refine MvPolynomial.ext _ _ fun d ↦ ?_
            by_cases hd : d = 0
            · subst hd; simp
            · have hp0 : p.1.coeff d = 0 := by
                by_contra hne
                have hdeg : d.sum (fun _ c ↦ c) = 0 := by
                  simpa [Finsupp.weight_apply] using hp hne
                apply hd
                refine Finsupp.ext fun i ↦ ?_
                by_cases hi : d i = 0
                · exact hi
                · have hle : d i ≤ d.sum (fun _ c ↦ c) :=
                    Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
                      (Finsupp.mem_support_iff.mpr hi)
                  omega
              simp [MvPolynomial.coeff_C, Ne.symm hd, hp0] }
      let eRank : (Fin (n + 1) → R) ≃ₗ[R] (Fin 1 → R) :=
        eTotal.trans (e0.symm.trans (LinearEquiv.funUnique (Fin 1) R R).symm)
      have hfr := eRank.finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin] at hfr
      omega
    · rfl
    · exfalso
      let i0 : Fin (n + 1) := ⟨0, by omega⟩
      let i1 : Fin (n + 1) := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := fun h ↦ by
        have h0 := congrArg Fin.val h
        simp [i0, i1] at h0
      let exp : Fin (n + 2) → (Fin (n + 1) →₀ ℕ) :=
        Fin.snoc (fun i ↦ Finsupp.single i m)
          (Finsupp.single i0 (m - 1) + Finsupp.single i1 1)
      let mon : Fin (n + 2) → MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R m :=
        fun j ↦ ⟨MvPolynomial.monomial (exp j) (1 : R),
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
            refine MvPolynomial.isHomogeneous_monomial (1 : R) ?_
            rcases Fin.lastCases (motive := fun k ↦ (∃ i : Fin (n + 1), i.castSucc = k) ∨
                Fin.last (n + 1) = k) (Or.inr rfl) (fun i ↦ Or.inl ⟨i, rfl⟩) j with
              ⟨i, rfl⟩ | rfl
            · simp [exp, Finsupp.degree_single]
            · dsimp only [exp]
              rw [Fin.snoc_last, map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩
      have hexp_inj : Function.Injective exp := by
        intro a b hab
        rcases Fin.lastCases (motive := fun k ↦ (∃ i : Fin (n + 1), i.castSucc = k) ∨
            Fin.last (n + 1) = k) (Or.inr rfl) (fun i ↦ Or.inl ⟨i, rfl⟩) a with
          ⟨ia, rfl⟩ | rfl <;>
        rcases Fin.lastCases (motive := fun k ↦ (∃ i : Fin (n + 1), i.castSucc = k) ∨
            Fin.last (n + 1) = k) (Or.inr rfl) (fun i ↦ Or.inl ⟨i, rfl⟩) b with
          ⟨ib, rfl⟩ | rfl
        · have heq := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f ia) hab
          simp only [exp, Fin.snoc_castSucc, Finsupp.single_apply] at heq
          by_cases hia : ib = ia
          · subst hia; rfl
          · simp [hia] at heq; omega
        · have heq := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i1) hab
          simp only [exp, Fin.snoc_castSucc, Fin.snoc_last, Finsupp.add_apply,
            Finsupp.single_apply, hi01, ↓reduceIte, zero_add] at heq
          by_cases hia : ia = i1
          · simp [hia] at heq; omega
          · simp [hia] at heq
        · have heq := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i1) hab
          simp only [exp, Fin.snoc_castSucc, Fin.snoc_last, Finsupp.add_apply,
            Finsupp.single_apply, hi01, ↓reduceIte, zero_add] at heq
          by_cases hib : ib = i1
          · simp [hib] at heq; omega
          · simp [hib] at heq
        · rfl
      have hli_mon : LinearIndependent R (fun j ↦ eTotal.symm (mon j)) := by
        refine (Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_)
        have hc' := congrArg (fun x ↦ (eTotal x).1) hc
        rw [map_sum, map_zero] at hc'
        simp_rw [map_smul, LinearEquiv.apply_symm_apply] at hc'
        have hc'' := congrArg (MvPolynomial.coeffAddMonoidHom (exp j)) hc'
        simp only [map_sum, AddSubmonoidClass.coe_finsetSum] at hc''
        change (∑ x : Fin (n + 2), (c x • (mon x).1).coeff (exp j)) = 0 at hc''
        rw [Finset.sum_eq_single j] at hc''
        · simpa [mon, MvPolynomial.coeff_monomial] using hc''
        · intro k _ hkj
          have hne : exp k ≠ exp j := fun h ↦ hkj (hexp_inj h)
          simp [mon, MvPolynomial.coeff_monomial, hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hcard := hli_mon.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hcard
      omega

/-- Every projectively trivial fixed-rank vector bundle `G` of rank `r ≥ 1` on a smooth
projective variety `Y` over `K = \overline{K}` splits as `L^{\oplus r}` for some invertible sheaf
`L` on `Y`. -/
theorem exists_lineSum_iso_of_isProjectivelyTrivial (K : Type u) [Field K] [IsAlgClosed K]
    (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [hY : Y.IsSmoothProjectiveVarietyOver K]
    (r : ℕ) (hr : 1 ≤ r) (G : FixedRank Y r) (hG : G.IsProjectivelyTrivial) :
    ∃ L : InvertibleSheaf Y, Nonempty (G ≅ FixedRank.lineSum L r) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact exists_lineSum_iso_of_rank_one G
  · have hr2' : 2 ≤ r := hr2
    let n : ℕ := r - 1
    have hn : 1 ≤ n := by omega
    have hrn : n + 1 = r := by omega
    have _ : NeZero n := ⟨by omega⟩
    let GQ : QuasicoherentSheaf Y := (toQuasicoherent Y).obj G.obj
    let FQ : QuasicoherentSheaf Y := freeQcoh Y n
    have hq_eq : (toQuasicoherent Y).obj (FixedRank.free Y r).obj = FQ :=
      isIso_freeQcoh_eq_of_eq hrn
    obtain ⟨φ⟩ := (FixedRank.isProjectivelyTrivial_iff).mp hG
    let ψ : Over.mk (Y.projectiveBundleToBase GQ) ≅ Over.mk (Y.projectiveBundleToBase FQ) :=
      φ ≪≫ Over.isoMk (Y.projectiveBundleCongr (eqToIso hq_eq.symm))
        (Y.projectiveBundleCongr_hom_toBase (eqToIso hq_eq.symm))
    let eProj : Y.projectiveBundle GQ ≅ Y.projectiveBundle FQ := (Over.forget Y).mapIso ψ
    let P := Y.projectiveBundle FQ
    let π₀ := Y.projectiveBundleToBase FQ
    let π_G := Y.projectiveBundleToBase GQ
    have he_inv : eProj.inv ≫ π_G = π₀ := Over.w ψ.inv
    let T₁ : InvertibleSheaf (Y.projectiveBundle GQ) :=
      Y.projectiveBundleTwistingInvertibleSheaf GQ 1
    let M : InvertibleSheaf P := (InvertibleSheaf.pullback eProj.inv).obj T₁
    have hpush_M : (Scheme.Modules.pushforward π₀).obj M.obj ≅
        (Scheme.Modules.pushforward π_G).obj T₁.obj :=
      pushforward_pullback_iso_of_iso π_G π₀ eProj he_inv T₁.obj
    have hG_iso_M : G.obj.obj ≅ (Scheme.Modules.pushforward π₀).obj M.obj :=
      pushforwardProjectiveBundleTwistingOneIso hr2' G ≪≫ hpush_M.symm
    obtain ⟨L, k, hpic⟩ := picard_freeProjBundle_decomp K Y n M
    have htw : LineBundleClass.pullback (freeProjMap Y K n)
        (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) =
        Y.projectiveBundleTwistingClass FQ 1 := by
      rw [LineBundleClass.pullback_mk, Scheme.projectiveBundleTwistingClass_def,
        LineBundleClass.mk_eq_mk_iff]
      exact ⟨(ObjectProperty.ι _).mapIso (pullbackTwistingOneFreeProjMapIso Y K n)⟩
    have hpic_M : LineBundleClass.mk M =
        LineBundleClass.mk (((InvertibleSheaf.pullback π₀).obj L).tensorProduct
          (Y.projectiveBundleTwistingInvertibleSheaf FQ k)) := by
      rw [hpic, htw, ← Y.projectiveBundleTwistingClass_eq_zpow FQ k,
        Scheme.projectiveBundleTwistingClass_def, LineBundleClass.pullback_mk,
        LineBundleClass.mk_tensorProduct]
    have hpic_M' : LineBundleClass.mk M =
        LineBundleClass.mk ((Y.projectiveBundleTwistingInvertibleSheaf FQ k).tensorProduct
          ((InvertibleSheaf.pullback π₀).obj L)) := by
      refine hpic_M.trans ?_
      rw [LineBundleClass.mk_eq_mk_iff]
      exact ⟨(ObjectProperty.ι _).mapIso (InvertibleSheaf.tensorProductComm _ _)⟩
    rw [LineBundleClass.mk_eq_mk_iff] at hpic_M'
    obtain ⟨eM0⟩ := hpic_M'
    let eM_sw : M.obj ≅ Y.projectiveBundleTwistingSheaf FQ k ⊗
        (Scheme.Modules.pullback π₀).obj L.obj :=
      eM0 ≪≫ InvertibleSheaf.tensorProductObjIso
        (Y.projectiveBundleTwistingInvertibleSheaf FQ k)
        ((InvertibleSheaf.pullback π₀).obj L) ≪≫
        eqToIso (by rw [InvertibleSheaf.pullback_obj_obj]; rfl)
    have _ : QuasiCompact π₀ := Y.quasiCompact_projectiveBundleToBase FQ
    have _ : QuasiSeparated π₀ := inferInstance
    let hPF : (Scheme.Modules.pushforward π₀).obj (Y.projectiveBundleTwistingSheaf FQ k) ⊗
        L.obj ≅ (Scheme.Modules.pushforward π₀).obj M.obj :=
      projectionFormulaIso π₀ (Y.projectiveBundleTwistingSheaf FQ k) L ≪≫
        (Scheme.Modules.pushforward π₀).mapIso eM_sw.symm
    let eG_pf : G.obj.obj ≅
        (Scheme.Modules.pushforward π₀).obj (Y.projectiveBundleTwistingSheaf FQ k) ⊗ L.obj :=
      hG_iso_M ≪≫ hPF.symm
    have _ : Nonempty Y := by
      obtain ⟨pt, _⟩ := exists_ratPoint_of_isSmoothVarietyOver K Y
      exact ⟨pt.base (IsLocalRing.closedPoint K)⟩
    obtain ⟨U, hU_ne, V_L, hUL, ⟨eG⟩, ⟨t_L⟩⟩ := exists_rat_free_affineOpen G L
    have _ : IsIntegral Y := hY.toIsSmoothVarietyOver.toIsIntegral
    have _ : IsDomain Γ(Y, U.toOpens) := IsIntegral.component_integral U.toOpens
    let eSec_G : (Scheme.Modules.sectionsFunctor U.toOpens).obj G.obj.obj ≃ₗ[Γ(Y, U.toOpens)]
        (Scheme.Modules.sectionsFunctor U.toOpens).obj
          ((Scheme.Modules.pushforward π₀).obj (Y.projectiveBundleTwistingSheaf FQ k)) :=
      let ev_iso := (Scheme.Modules.sectionsFunctor U.toOpens).mapIso eG_pf
      let e1 : (Scheme.Modules.sectionsFunctor U.toOpens).obj G.obj.obj ≃ₗ[Γ(Y, U.toOpens)]
          (Scheme.Modules.sectionsFunctor U.toOpens).obj
            ((Scheme.Modules.pushforward π₀).obj
              (Y.projectiveBundleTwistingSheaf FQ k) ⊗ L.obj) :=
        { toLinearMap := ev_iso.hom.hom
          invFun := ev_iso.inv.hom
          left_inv := fun x ↦ ConcreteCategory.congr_hom ev_iso.hom_inv_id x
          right_inv := fun y ↦ ConcreteCategory.congr_hom ev_iso.inv_hom_id y }
      e1.trans (sectionsTensorInvertibleLinearEquiv
        ((Scheme.Modules.pushforward π₀).obj (Y.projectiveBundleTwistingSheaf FQ k)) L hUL t_L)
    let eRank : (Fin (n + 1) → Γ(Y, U.toOpens)) ≃ₗ[Γ(Y, U.toOpens)]
        Γ(Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, U.toOpens)
          ((Scheme.Modules.sectionsFunctor U.toOpens).obj FQ.obj)) k, ⊤) :=
      (LinearEquiv.funCongrLeft Γ(Y, U.toOpens) Γ(Y, U.toOpens) (finCongr hrn.symm)).trans
        (eG.symm.trans (eSec_G.trans (pushforwardTwistingSectionsLinearEquiv FQ U k)))
    let b : Module.Basis (Fin (n + 1)) Γ(Y, U.toOpens)
        ((Scheme.Modules.sectionsFunctor U.toOpens).obj FQ.obj) :=
      (TauCeti.SheafOfModules.freeBasis (R := Y.sheaf) (ULift.{u} (Fin (n + 1)))
        (op U.toOpens)).reindex Equiv.ulift
    have hk_eq : k = 1 := twisting_degree_eq_one_of_linearEquiv hn b eRank
    subst hk_eq
    let _ : (FixedRank.free Y (n + 1)).IsProjectivelyTrivial :=
      FixedRank.isProjectivelyTrivial_free Y (n + 1)
    let G_pf : G.obj.obj ≅
        ((Scheme.Modules.pushforward π₀).obj (Y.projectiveBundleTwistingSheaf FQ 1)) ⊗ L.obj :=
      eG_pf
    have hFree_eq : ((toQuasicoherent Y).obj (FixedRank.free Y (n + 1)).obj) = FQ :=
      isIso_freeQcoh_eq_of_eq rfl
    let eOne := pushforwardProjectiveBundleTwistingOneIso (by omega : 2 ≤ n + 1)
      (FixedRank.free Y (n + 1))
    let ePush : (Scheme.Modules.pushforward (Y.projectiveBundleToBase
          ((toQuasicoherent Y).obj (FixedRank.free Y (n + 1)).obj))).obj
          (Y.projectiveBundleTwistingSheaf
            ((toQuasicoherent Y).obj (FixedRank.free Y (n + 1)).obj) 1) ≅
        (Scheme.Modules.pushforward π₀).obj (Y.projectiveBundleTwistingSheaf FQ 1) :=
      eqToIso (by rw [hFree_eq])
    let eG_line : G.obj.obj ≅ (FixedRank.free Y (n + 1)).obj.obj ⊗ L.obj :=
      G_pf ≪≫ whiskerRightIso (eOne ≪≫ ePush).symm L.obj
    refine ⟨L, ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ ?_)⟩⟩
    exact eG_line ≪≫
      whiskerRightIso
        (eqToIso (congrArg (fun m ↦ (FixedRank.free Y m).obj.obj) hrn)) L.obj ≪≫
      eqToIso (FixedRank.lineSum_obj_obj L r).symm

end BundleSplitting

end AlgebraicGeometry
