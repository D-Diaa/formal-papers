module

public import PaperLib.AlgebraicGeometry.Singularity.Surface.ChowLemma
public import PaperLib.AlgebraicGeometry.Singularity.Surface.ModificationCohomology
public import PaperLib.AlgebraicGeometry.Singularity.Surface.ProjectiveFiniteness

import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Finiteness of Resolution Cohomology via Chow's Lemma

This module proves Grothendieck's finiteness theorem for the structure-sheaf cohomology of a good
surface resolution `R : AlgebraicGeometry.GoodSurfaceResolution ι` without using any
`megatheorem`:
* `H^q(\widetilde{X}, \mathcal{O}_{\widetilde{X}})` is finitely generated over
  `\Gamma(X, \mathcal{O}_X)` for every `q : ℕ`;
* `H^q(\widetilde{X}, \mathcal{O}_{\widetilde{X}})` is finite-dimensional over `ℂ` for every
  `q ≥ 1`.

The proof combines Chow's lemma (`exists_isProjectiveOver_modification`), Serre finiteness on
projective schemes (`finite_cohomology_of_isProjectiveOver`), base change of projectivity
(`isProjectiveOver_baseChange`), finiteness of the modification centre
(`finite_centre_of_isModification_resolution`), and Mayer–Vietoris induction over affine
neighbourhoods of the centre.

## Main declarations

* `PaperLib.AlgebraicGeometry.finite_cohomology_unit_goodSurfaceResolution`
* `PaperLib.AlgebraicGeometry.exists_pow_smul_eq_zero_cohomology_unit_goodSurfaceResolution`
* `PaperLib.AlgebraicGeometry.finiteDimensional_cohomology_unit_goodSurfaceResolution`

## References

* A. Grothendieck, *Éléments de géométrie algébrique III (Première partie)*, Publ. Math. IHÉS
  11 (1961), Théorème 3.2.1.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.2 and Exercise
  III.8.1.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace PaperLib.AlgebraicGeometry

noncomputable section

section OpenUnitPullback

private lemma exists_pow_smul_mem_range_of_isIso_basicOpen {Y U : Scheme.{0}}
    [IsAffine U] [CompactSpace Y] [QuasiSeparatedSpace Y] (g : Y ⟶ U)
    (a : Γ(U, ⊤)) (hiso : IsIso (g ∣_ U.basicOpen a)) (b : Γ(Y, ⊤)) :
    ∃ (k : ℕ) (r : Γ(U, ⊤)), g.appTop (a ^ k) * b = g.appTop r := by
  have hiso_app : IsIso (g.app (U.basicOpen a)) :=
    isIso_app_of_isIso_morphismRestrict g hiso
  have hpre_eq : g ⁻¹ᵁ U.basicOpen a = Y.basicOpen (g.appTop a) :=
    Scheme.Hom.preimage_basicOpen g a
  have hlocA : IsLocalization.Away a Γ(U, U.basicOpen a) :=
    (isAffineOpen_top U).isLocalization_basicOpen a
  have hlocB := isLocalizedModule_cohomologyOnResLinear_basicOpen
    (𝟙_ Y.Modules) (g.appTop a) 0
  let b_res : Γ(Y, g ⁻¹ᵁ U.basicOpen a) := Y.presheaf.map (homOfLE le_top).op b
  obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso (g.app (U.basicOpen a))).2 b_res
  obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (.powers a) u
  let x0 : Γ(Y, ⊤) := g.appTop a ^ m * b - g.appTop r
  have hres_eq : Y.presheaf.map (homOfLE le_top).op x0 = (0 : Γ(Y, g ⁻¹ᵁ U.basicOpen a)) := by
    rw [map_sub, map_mul, map_pow, sub_eq_zero]
    have h1 : Y.presheaf.map (homOfLE le_top).op (g.appTop a) =
        g.app (U.basicOpen a) (U.presheaf.map (homOfLE le_top).op a) :=
      (ConcreteCategory.congr_hom (g.naturality (homOfLE (le_top : U.basicOpen a ≤ ⊤)).op) a).symm
    have h2 : Y.presheaf.map (homOfLE le_top).op (g.appTop r) =
        g.app (U.basicOpen a) (U.presheaf.map (homOfLE le_top).op r) :=
      (ConcreteCategory.congr_hom (g.naturality (homOfLE (le_top : U.basicOpen a ≤ ⊤)).op) r).symm
    rw [h1, h2]
    change g.app (U.basicOpen a) (U.presheaf.map (homOfLE le_top).op a) ^ m * b_res = _
    rw [← hu, ← map_pow, ← map_mul]
    congr 1
    change (algebraMap Γ(U, ⊤) Γ(U, U.basicOpen a)) a ^ m * u =
      algebraMap Γ(U, ⊤) Γ(U, U.basicOpen a) r
    simpa [mul_comm] using hr
  let x0' : Γ(𝟙_ Y.Modules, ⊤) := x0
  have hker_loc : cohomologyOnResLinear (𝟙_ Y.Modules) 0
      (le_top : Y.basicOpen (g.appTop a) ≤ ⊤)
      ((cohomologyOnZeroEquiv (𝟙_ Y.Modules) ⊤).symm x0') = 0 := by
    apply (cohomologyOnZeroEquiv (𝟙_ Y.Modules) _).injective
    rw [map_zero, cohomologyOnResLinear_apply, cohomologyOnZeroEquiv_cohomologyOnRes,
      AddEquiv.apply_symm_apply]
    have hcast : ∀ (V₁ V₂ : Y.Opens) (hV : V₁ = V₂) (z : Γ(Y, ⊤)),
        Y.presheaf.map (homOfLE le_top : V₁ ⟶ ⊤).op z = 0 →
        Y.presheaf.map (homOfLE le_top : V₂ ⟶ ⊤).op z = 0 := by
      rintro V₁ _ rfl z hz; exact hz
    exact hcast _ _ hpre_eq x0 hres_eq
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers (g.appTop a))
      (cohomologyOnResLinear (𝟙_ Y.Modules) 0 (le_top : Y.basicOpen (g.appTop a) ≤ ⊤))).mp hker_loc
  have hk' : g.appTop a ^ k * x0 = 0 := by
    change (g.appTop a ^ k) • (cohomologyOnZeroEquiv (𝟙_ Y.Modules) ⊤).symm x0' = 0 at hk
    have h1 := congrArg (cohomologyOnZeroEquiv (𝟙_ Y.Modules) ⊤) hk
    rw [cohomologyOnZeroEquiv_smul, AddEquiv.apply_symm_apply, map_zero] at h1
    have htop : Y.presheaf.map (⊤ : Y.Opens).leTop.op = 𝟙 _ := by
      change Y.presheaf.map (𝟙 _) = 𝟙 _; exact CategoryTheory.Functor.map_id _ _
    rw [htop] at h1
    exact h1
  refine ⟨k + m, a ^ k * r, ?_⟩
  rw [map_mul, map_pow, map_pow, pow_add, mul_assoc]
  exact sub_eq_zero.mp (by simpa [x0, mul_sub] using hk')

/-- If the two base-ring maps into `Γ(X, ⊤)` agree along `algebraMap R S`, then `R`, `S`, and
`Cohomology M n` form a scalar tower. -/
private lemma isScalarTower_cohomology_of_baseRing_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {X : Scheme.{0}} [X.Over (Spec (.of R))] [X.Over (Spec (.of S))]
    (M : X.Modules) (n : ℕ)
    (h : ∀ r : R, baseRingToGlobalSections S X (algebraMap R S r) =
      baseRingToGlobalSections R X r) :
    IsScalarTower R S (Cohomology M n) :=
  IsScalarTower.of_algebraMap_smul fun r v ↦ by
    rw [base_smul_cohomology, base_smul_cohomology, h]

/-- If `Y` is projective over a Noetherian `ℂ`-algebra `A` with maximal ideal `mx` of finite
codimension, and `Y.basicOpen (baseRingToGlobalSections A Y a)` is affine for every `a ∈ mx`,
then `H^{n+1}(Y, 𝒪_Y)` is finite-dimensional over `ℂ`. -/
private lemma finiteDimensional_cohomology_succ_of_isAffineOpen_basicOpen
    {A : Type} [CommRing A] [IsNoetherianRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {Y : Scheme.{0}} [Y.Over (Spec (.of ℂ))] [Y.Over (Spec (.of A))]
    [Y.IsProjectiveOver A] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (mx : Ideal A) [mx.IsMaximal]
    (hsc : ∀ c : ℂ, baseRingToGlobalSections A Y (algebraMap ℂ A c) =
      baseRingToGlobalSections ℂ Y c)
    (haff : ∀ a ∈ mx, IsAffineOpen (Y.basicOpen (baseRingToGlobalSections A Y a)))
    (n : ℕ) :
    FiniteDimensional ℂ (Cohomology (𝟙_ Y.Modules) (n + 1)) := by
  have hfin_Hn : Module.Finite A (Cohomology (𝟙_ Y.Modules) (n + 1)) :=
    finite_cohomology_of_isProjectiveOver (R := A) (𝟙_ Y.Modules) (n + 1)
  have htower : IsScalarTower ℂ A (Cohomology (𝟙_ Y.Modules) (n + 1)) :=
    isScalarTower_cohomology_of_baseRing_eq (𝟙_ Y.Modules) (n + 1) hsc
  have hkill : ∀ a ∈ mx,
      ∀ v : Cohomology (𝟙_ Y.Modules) (n + 1), ∃ k : ℕ, a ^ k • v = 0 := by
    intro a ha v
    have hsub := subsingleton_cohomologyOn_succ_of_isAffineOpen (𝟙_ Y.Modules) (haff a ha) n
    have hloc :=
      isLocalizedModule_cohomologyOnResLinear_comp_cohomologyOnTopLinearEquiv_symm
        (𝟙_ Y.Modules) (baseRingToGlobalSections A Y a) (n + 1)
    have hv0 : (cohomologyOnResLinear (𝟙_ Y.Modules) (n + 1)
        (le_top : Y.basicOpen (baseRingToGlobalSections A Y a) ≤ ⊤) ∘ₗ
        (cohomologyOnTopLinearEquiv (𝟙_ Y.Modules) (n + 1)).symm.toLinearMap)
        v = 0 := Subsingleton.elim _ _
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalizedModule.eq_zero_iff (.powers (baseRingToGlobalSections A Y a)) _).mp hv0
    refine ⟨k, ?_⟩
    rw [base_smul_cohomology, map_pow]
    exact hk
  exact finiteDimensional_of_moduleFinite_of_pow_smul_eq_zero mx hkill

/-- On an isolated affine patch `W` around `x ∈ π.centre` (with `W ∩ π.centre = {x}`), the
pullback `H^k(W, 𝒪) → H^k(π⁻¹ W, 𝒪)` has finite-dimensional kernel and cokernel over `ℂ` for all
`k`. -/
private lemma finDim_unitPullback_localPatch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : AlgebraicGeometry.GoodSurfaceResolution ι)
    {Z : Scheme.{0}} [Z.Over (Spec (.of Γ(R.base, ⊤)))]
    [Z.IsProjectiveOver Γ(R.base, ⊤)]
    (π : Z ⟶ R.resolution) [IsModification π]
    (hπ_base : π ≫ R.morphism ≫ R.base.isoSpec.hom = (Z ↘ Spec (.of Γ(R.base, ⊤))))
    [Z.Over (Spec (.of ℂ))] [π.IsOver (Spec (.of ℂ))]
    {W : R.resolution.Opens} (hW_aff : IsAffineOpen W) {x : R.resolution} (hxW : x ∈ W)
    (hx_cl : IsClosed ({x} : Set R.resolution))
    (hW_iso : ∀ y ∈ W, y ≠ x → y ∈ π.isoLocus) :
    ∀ k, FiniteDimensional ℂ (LinearMap.ker (unitPullbackLinear π W k)) ∧
      FiniteDimensional ℂ
        (cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ W) ⧸
          LinearMap.range (unitPullbackLinear π W k)) := by
  let _ : R.resolution.Over (Spec (.of Γ(R.base, ⊤))) := ⟨R.morphism ≫ R.base.isoSpec.hom⟩
  have hπ_overB : π.IsOver (Spec (.of Γ(R.base, ⊤))) := ⟨hπ_base⟩
  have hW_aff' : IsAffine W.toScheme := hW_aff
  let A : Type := Γ(W.toScheme, ⊤)
  let _ : W.toScheme.Over (Spec (.of ℂ)) := ⟨W.ι ≫ (R.resolution ↘ Spec (.of ℂ))⟩
  let _ : (π ⁻¹ᵁ W).toScheme.Over (Spec (.of ℂ)) :=
    ⟨(π ⁻¹ᵁ W).ι ≫ (Z ↘ Spec (.of ℂ))⟩
  have hπW_overC : (π ∣_ W).IsOver (Spec (.of ℂ)) := ⟨by
    change (π ∣_ W) ≫ W.ι ≫ (R.resolution ↘ Spec (.of ℂ)) =
      (π ⁻¹ᵁ W).ι ≫ (Z ↘ Spec (.of ℂ))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over π (Spec (.of ℂ))]⟩
  let _ : Algebra ℂ A := (baseRingToGlobalSections ℂ W.toScheme).toAlgebra
  have hA_noeth : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W.toScheme⟩
  have hW_lft : LocallyOfFiniteType (W.toScheme ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (W.ι ≫ (R.resolution ↘ Spec (.of ℂ))); infer_instance
  have hA_ft : Algebra.FiniteType ℂ A := algebraFiniteType_globalSections (X := W.toScheme)
  -- Step 1: `(π ⁻¹ᵁ W).toScheme` is projective over `A`.
  let _ : W.toScheme.Over (Spec (.of Γ(R.base, ⊤))) :=
    ⟨W.ι ≫ (R.resolution ↘ Spec (.of Γ(R.base, ⊤)))⟩
  let _ : Algebra Γ(R.base, ⊤) A :=
    (baseRingToGlobalSections Γ(R.base, ⊤) W.toScheme).toAlgebra
  let _ : (π ⁻¹ᵁ W).toScheme.Over (Spec (.of A)) :=
    ⟨(π ∣_ W) ≫ W.toScheme.isoSpec.hom⟩
  have hW_map : W.ι ≫ (R.resolution ↘ Spec (.of Γ(R.base, ⊤))) =
      W.toScheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(R.base, ⊤) A)) := by
    have hnat := Scheme.isoSpec_hom_naturality (W.toScheme ↘ Spec (.of Γ(R.base, ⊤)))
    change (W.toScheme ↘ Spec (.of Γ(R.base, ⊤))) = _
    rw [← cancel_mono (Spec (.of Γ(R.base, ⊤))).isoSpec.hom, Category.assoc]
    refine hnat.symm.trans ?_
    rw [Scheme.isoSpec_Spec_hom]
    have happ : (W.toScheme ↘ Spec (.of Γ(R.base, ⊤))).appTop =
        (Scheme.ΓSpecIso (.of Γ(R.base, ⊤))).hom ≫
          (CommRingCat.ofHom (algebraMap Γ(R.base, ⊤) A) :
            CommRingCat.of Γ(R.base, ⊤) ⟶ Γ(W.toScheme, ⊤)) := by
      ext r
      change (W.toScheme ↘ Spec (.of Γ(R.base, ⊤))).appTop r =
        baseRingToGlobalSections Γ(R.base, ⊤) W.toScheme ((Scheme.ΓSpecIso _).hom r)
      rw [baseRingToGlobalSections_apply]
      change _ = ((Scheme.ΓSpecIso (.of Γ(R.base, ⊤))).hom ≫
        (Scheme.ΓSpecIso (.of Γ(R.base, ⊤))).inv ≫
        (W.toScheme ↘ Spec (.of Γ(R.base, ⊤))).appTop) r
      rw [Iso.hom_inv_id_assoc]
    rw [happ]
    exact congrArg (W.toScheme.isoSpec.hom ≫ ·) (Spec.map_comp _ _)
  let P : Scheme.{0} :=
    pullback (Z ↘ Spec (.of Γ(R.base, ⊤)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(R.base, ⊤) A)))
  let _ : P.Over (Spec (.of A)) := ⟨pullback.snd _ _⟩
  have hP_proj : P.IsProjectiveOver A :=
    isProjectiveOver_baseChange (IsPullback.of_hasPullback _ _)
  have hcomm_j : (π ⁻¹ᵁ W).ι ≫ (Z ↘ Spec (.of Γ(R.base, ⊤))) =
      ((π ∣_ W) ≫ W.toScheme.isoSpec.hom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(R.base, ⊤) A)) := by
    rw [Category.assoc, ← hW_map, ← Category.assoc, morphismRestrict_ι, Category.assoc,
      comp_over π (Spec (.of Γ(R.base, ⊤)))]
  let j : (π ⁻¹ᵁ W).toScheme ⟶ P :=
    pullback.lift (π ⁻¹ᵁ W).ι ((π ∣_ W) ≫ W.toScheme.isoSpec.hom) hcomm_j
  have hj_fst : j ≫ pullback.fst _ _ = (π ⁻¹ᵁ W).ι := pullback.lift_fst _ _ _
  have hj_snd : j ≫ pullback.snd _ _ = (π ∣_ W) ≫ W.toScheme.isoSpec.hom :=
    pullback.lift_snd _ _ _
  have hj_over : j.IsOver (Spec (.of A)) := ⟨hj_snd⟩
  have hRes_sep : IsSeparated (R.resolution ↘ Spec (.of Γ(R.base, ⊤))) := by
    change IsSeparated (R.morphism ≫ R.base.isoSpec.hom); infer_instance
  let fDiag : P ⟶ pullback (R.resolution ↘ Spec (.of Γ(R.base, ⊤)))
      (R.resolution ↘ Spec (.of Γ(R.base, ⊤))) :=
    pullback.lift (pullback.fst _ _ ≫ π)
      (pullback.snd _ _ ≫ W.toScheme.isoSpec.inv ≫ W.ι) (by
        rw [Category.assoc, comp_over π (Spec (.of Γ(R.base, ⊤))), Category.assoc, Category.assoc,
          hW_map, Iso.inv_hom_id_assoc, pullback.condition]; rfl)
  have hfDiag_fst : fDiag ≫ pullback.fst _ _ = pullback.fst _ _ ≫ π := pullback.lift_fst _ _ _
  have hfDiag_snd : fDiag ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ W.toScheme.isoSpec.inv ≫ W.ι := pullback.lift_snd _ _ _
  have hPB_W := isPullback_morphismRestrict π W
  have hPB_j : IsPullback j ((π ∣_ W) ≫ W.ι) fDiag
      (pullback.diagonal (R.resolution ↘ Spec (.of Γ(R.base, ⊤)))) := by
    refine IsPullback.mk ⟨?_⟩ ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, hfDiag_fst, ← Category.assoc, hj_fst, Category.assoc,
          pullback.diagonal_fst, Category.comp_id, morphismRestrict_ι]
      · rw [Category.assoc, hfDiag_snd, ← Category.assoc, hj_snd, Category.assoc,
          Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, pullback.diagonal_snd,
          Category.comp_id]
    · intro s
      have h1 : (s.fst ≫ pullback.fst _ _) ≫ π = s.snd := by
        have := congrArg (· ≫ pullback.fst _ _) s.condition
        rw [Category.assoc, hfDiag_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id,
          ← Category.assoc] at this
        exact this
      have h2 : (s.fst ≫ pullback.snd _ _ ≫ W.toScheme.isoSpec.inv) ≫ W.ι = s.snd := by
        have := congrArg (· ≫ pullback.snd _ _) s.condition
        rw [Category.assoc, hfDiag_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id,
          ← Category.assoc, ← Category.assoc] at this
        exact this
      exact hPB_W.lift (s.fst ≫ pullback.snd _ _ ≫ W.toScheme.isoSpec.inv)
        (s.fst ≫ pullback.fst _ _) (h2.trans h1.symm)
    · intro s
      apply pullback.hom_ext
      · rw [Category.assoc, hj_fst]; exact hPB_W.lift_snd _ _ _
      · rw [Category.assoc, hj_snd, ← Category.assoc, hPB_W.lift_fst, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · intro s
      rw [← Category.assoc, hPB_W.lift_fst]
      have := congrArg (· ≫ pullback.snd _ _) s.condition
      rw [Category.assoc, hfDiag_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id,
        ← Category.assoc, ← Category.assoc] at this
      exact this
    · intro s m hm1 _
      apply (cancel_mono (π ⁻¹ᵁ W).ι).mp
      have := congrArg (· ≫ pullback.fst _ _) hm1
      rw [Category.assoc, hj_fst] at this
      exact this.trans (hPB_W.lift_snd _ _ _).symm
  have hj_ci : IsClosedImmersion j := MorphismProperty.of_isPullback hPB_j.flip inferInstance
  have hpreW_proj : (π ⁻¹ᵁ W).toScheme.IsProjectiveOver A :=
    Scheme.IsProjectiveOver.of_isClosedImmersion A j
  have hZ_noeth : NoetherianSpace Z := by
    have : IsNoetherianRing Γ(R.base, ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top R.base⟩
    have : IsLocallyNoetherian (Spec (.of Γ(R.base, ⊤))) := inferInstance
    have : LocallyOfFiniteType (Z ↘ Spec (.of Γ(R.base, ⊤))) := inferInstance
    have : QuasiCompact (Z ↘ Spec (.of Γ(R.base, ⊤))) := inferInstance
    have : IsLocallyNoetherian Z :=
      LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of Γ(R.base, ⊤)))
    have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (.of Γ(R.base, ⊤)))
    have : IsNoetherian Z := ⟨⟩
    infer_instance
  have hpreW_noeth : NoetherianSpace (π ⁻¹ᵁ W).toScheme :=
    (π ⁻¹ᵁ W).isOpenEmbedding.isInducing.noetherianSpace
  have hpreW_compact : CompactSpace (π ⁻¹ᵁ W).toScheme :=
    isCompact_univ_iff.mp (NoetherianSpace.isCompact _)
  have hpreW_qs : QuasiSeparatedSpace (π ⁻¹ᵁ W).toScheme :=
    ⟨fun _ _ _ _ _ _ ↦ NoetherianSpace.isCompact _⟩
  -- Step 2: Maximal ideal `mx ⊂ A` and basic-open isomorphisms away from `x`.
  let xW : W.toScheme := ⟨x, hxW⟩
  let pxW : PrimeSpectrum A := W.toScheme.isoSpec.hom xW
  let mx : Ideal A := pxW.asIdeal
  have hmx_prime : mx.IsPrime := pxW.isPrime
  have hmx_max : mx.IsMaximal := by
    change pxW.asIdeal.IsMaximal
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have hxW_cl : IsClosed ({xW} : Set W.toScheme) := by
      have : ({xW} : Set W.toScheme) = W.ι ⁻¹' {x} := by
        ext y; exact ⟨fun hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl,
          fun hy ↦ Set.mem_singleton_iff.mpr (Subtype.ext hy)⟩
      rw [this]; exact hx_cl.preimage W.ι.continuous
    have himg : ({pxW} : Set (PrimeSpectrum A)) = W.toScheme.isoSpec.hom.homeomorph '' {xW} := by
      simp only [Set.image_singleton, Scheme.Hom.homeomorph_apply]; rfl
    rw [himg]; exact W.toScheme.isoSpec.hom.homeomorph.isClosedMap _ hxW_cl
  have hbase_eq : ∀ a : A,
      baseRingToGlobalSections A (π ⁻¹ᵁ W).toScheme a = (π ∣_ W).appTop a := fun a ↦ by
    rw [baseRingToGlobalSections_apply]
    change (((Scheme.ΓSpecIso Γ(W.toScheme, ⊤)).inv ≫
      ((π ∣_ W) ≫ W.toScheme.isoSpec.hom).appTop).hom) a = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    change (((Scheme.ΓSpecIso Γ(W.toScheme, ⊤)).inv ≫ W.toScheme.toSpecΓ.appTop) ≫
      (π ∣_ W).appTop).hom a = _
    rw [Scheme.toSpecΓ_appTop W.toScheme, Iso.inv_hom_id, Category.id_comp]
  have hbasic_iso : ∀ a ∈ mx, IsIso ((π ∣_ W) ∣_ W.toScheme.basicOpen a) := by
    intro a ha
    let Ua : R.resolution.Opens := W.ι ''ᵁ W.toScheme.basicOpen a
    have hUa_le : Ua ≤ π.isoLocus := by
      rintro y ⟨⟨y', hyW⟩, hy_mem, rfl⟩
      have hne : y' ≠ x := by
        intro heq; subst heq
        have hmem : pxW ∈ PrimeSpectrum.basicOpen a := by
          have hpre := Scheme.map_PrimeSpectrum_basicOpen_of_affine W.toScheme a
          change xW ∈ W.toScheme.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a
          rw [hpre]; exact hy_mem
        exact hmem ha
      exact hW_iso y' hyW hne
    have hpre_iso : IsIso (π ∣_ Ua) := (π.le_isoLocus_iff).mp hUa_le
    exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict π W (W.toScheme.basicOpen a) ≪≫
        morphismRestrictEq π rfl)).mpr hpre_iso
  have htop_comm : W.topIso.hom ≫ π.app W ≫ (π ⁻¹ᵁ W).topIso.inv = (π ∣_ W).appTop :=
    topIso_hom_comp_app_comp_topIso_inv π W
  -- Step 3: Handle `k = 0` and `k = n + 1`.
  intro k
  cases k with
  | zero =>
      have hker0 : FiniteDimensional ℂ (LinearMap.ker (unitPullbackLinear π W 0)) := by
        have hdom : IsDominant (π ∣_ W) := by
          have hηW : genericPoint R.resolution ∈ W :=
            genericPoint_mem_of_nonempty_open W.isOpen ⟨x, hxW⟩
          have hηiso : genericPoint R.resolution ∈ π.isoLocus :=
            genericPoint_mem_of_nonempty_open π.isoLocus.isOpen
              (IsModification.dense_isoLocus π).nonempty
          have : Nonempty W.toScheme := ⟨xW⟩
          have : IrreducibleSpace W.toScheme := IsOpenImmersion.irreducibleSpace W.ι
          rw [isDominant_iff]
          refine (π.isoLocus.isOpen.preimage W.ι.continuous).dense
            ⟨⟨genericPoint R.resolution, hηW⟩, hηiso⟩ |>.mono ?_
          rintro ⟨y, hyW⟩ hyI
          have hIso := (π.le_isoLocus_iff).mp (le_rfl : π.isoLocus ≤ π.isoLocus)
          let z0 : Z := (π ⁻¹ᵁ π.isoLocus).ι (inv (π ∣_ π.isoLocus) ⟨y, hyI⟩)
          have hz0_map : π z0 = y := by
            have h1 := congrArg (fun f : (π ⁻¹ᵁ π.isoLocus).toScheme ⟶ R.resolution ↦
                f (inv (π ∣_ π.isoLocus) ⟨y, hyI⟩))
              (morphismRestrict_ι π π.isoLocus).symm
            have h2 := congrArg
              (fun f : π.isoLocus.toScheme ⟶ π.isoLocus.toScheme ↦ f ⟨y, hyI⟩)
              (IsIso.inv_hom_id (π ∣_ π.isoLocus))
            exact h1.trans (congrArg π.isoLocus.ι h2)
          refine ⟨⟨z0, by change π z0 ∈ W; rw [hz0_map]; exact hyW⟩, Subtype.ext ?_⟩
          have h3 := congrArg (fun f : (π ⁻¹ᵁ W).toScheme ⟶ R.resolution ↦
              f ⟨z0, by change π z0 ∈ W; rw [hz0_map]; exact hyW⟩) (morphismRestrict_ι π W)
          exact h3.trans hz0_map
        have hstdom : IsSchemeTheoreticallyDominant (π ∣_ W) :=
          IsSchemeTheoreticallyDominant.of_isDominant (π ∣_ W)
        have h_appTop_inj : Function.Injective (π ∣_ W).appTop :=
          (isSchemeTheoreticallyDominant_iff_appTop_injective (π ∣_ W)).mp hstdom
        have h_app_inj : Function.Injective (π.app W) := fun r s hrs ↦ by
          apply (ConcreteCategory.bijective_of_isIso W.topIso.inv).1
          apply h_appTop_inj
          have hfac : ∀ u, (π ∣_ W).appTop (W.topIso.inv u) =
              (π ⁻¹ᵁ W).topIso.inv (π.app W u) := fun u ↦ by
            have h1 := ConcreteCategory.congr_hom htop_comm (W.topIso.inv u)
            rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
              ← ConcreteCategory.comp_apply W.topIso.inv W.topIso.hom,
              Iso.inv_hom_id, ConcreteCategory.id_apply] at h1
            exact h1.symm
          rw [hfac r, hfac s, hrs]
        have hinj : Function.Injective (unitPullbackLinear π W 0) := fun u v huv ↦ by
          apply (cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W).injective
          apply h_app_inj
          have hu := unitPullbackLinear_zero_equiv π W
            (cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W u)
          have hv := unitPullbackLinear_zero_equiv π W
            (cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W v)
          simp only [AddEquiv.symm_apply_apply] at hu hv
          rw [← hu, ← hv, huv]
        have : Subsingleton (LinearMap.ker (unitPullbackLinear π W 0)) :=
          Subsingleton.intro fun a b ↦ Subtype.ext (hinj (a.2.trans b.2.symm))
        exact Module.Finite.of_finite
      have hcoker0 : FiniteDimensional ℂ
          (cohomologyOn (𝟙_ Z.Modules) 0 (π ⁻¹ᵁ W) ⧸
            LinearMap.range (unitPullbackLinear π W 0)) := by
        let B : Type := Γ((π ⁻¹ᵁ W).toScheme, ⊤)
        let f0 : A →+* B := (π ∣_ W).appTop.hom
        let _ : Algebra A B := f0.toAlgebra
        let _ : Algebra ℂ B := (baseRingToGlobalSections ℂ (π ⁻¹ᵁ W).toScheme).toAlgebra
        have htower : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun c ↦
          (appTop_baseRingToGlobalSections (π ∣_ W) c).symm
        have hfin_H0 : Module.Finite A (Cohomology (𝟙_ (π ⁻¹ᵁ W).toScheme.Modules) 0) :=
          finite_cohomology_of_isProjectiveOver (R := A) (𝟙_ (π ⁻¹ᵁ W).toScheme.Modules) 0
        have hfin_B : Module.Finite A B := by
          let e0Add : Cohomology (𝟙_ (π ⁻¹ᵁ W).toScheme.Modules) 0 ≃+ B :=
            cohomologyZeroEquiv (𝟙_ (π ⁻¹ᵁ W).toScheme.Modules)
          let e0 : Cohomology (𝟙_ (π ⁻¹ᵁ W).toScheme.Modules) 0 ≃ₗ[A] B :=
            { toFun := e0Add
              invFun := e0Add.symm
              left_inv := e0Add.left_inv
              right_inv := e0Add.right_inv
              map_add' := e0Add.map_add
              map_smul' := fun a x ↦ by
                change cohomologyZeroEquiv (𝟙_ (π ⁻¹ᵁ W).toScheme.Modules)
                  (baseRingToGlobalSections A (π ⁻¹ᵁ W).toScheme a • x) = f0 a * _
                rw [hbase_eq a, ← cohomologyZeroLinearEquiv_apply,
                  (cohomologyZeroLinearEquiv (𝟙_ (π ⁻¹ᵁ W).toScheme.Modules)).map_smul,
                  cohomologyZeroLinearEquiv_apply]
                rfl }
          exact Module.Finite.equiv e0
        let Rng : Submodule A B := LinearMap.range (Algebra.linearMap A B)
        have hfin_Q : Module.Finite A (B ⧸ Rng) := Module.Finite.quotient A Rng
        have hkill_Q : ∀ a ∈ mx, ∀ q : B ⧸ Rng, ∃ k : ℕ, a ^ k • q = 0 := by
          intro a ha q
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Rng q
          obtain ⟨k, r, hr⟩ := exists_pow_smul_mem_range_of_isIso_basicOpen (π ∣_ W) a
            (hbasic_iso a ha) b
          refine ⟨k, ?_⟩
          change Submodule.Quotient.mk (a ^ k • b) = (0 : B ⧸ Rng)
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨r, hr.symm⟩
        have hfin_Q_C : FiniteDimensional ℂ (B ⧸ Rng) :=
          finiteDimensional_of_moduleFinite_of_pow_smul_eq_zero mx hkill_Q
        let eZ0Add : cohomologyOn (𝟙_ Z.Modules) 0 (π ⁻¹ᵁ W) ≃+ B :=
          (cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ W)).trans
            (π ⁻¹ᵁ W).topIso.symm.commRingCatIsoToRingEquiv.toAddEquiv
        let eZ0 : cohomologyOn (𝟙_ Z.Modules) 0 (π ⁻¹ᵁ W) ≃ₗ[ℂ] B :=
          { toFun := eZ0Add, invFun := eZ0Add.symm,
            left_inv := eZ0Add.left_inv, right_inv := eZ0Add.right_inv,
            map_add' := eZ0Add.map_add,
            map_smul' := fun c x ↦ by
              change (π ⁻¹ᵁ W).topIso.inv
                (cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ W) (c • x)) =
                baseRingToGlobalSections ℂ (π ⁻¹ᵁ W).toScheme c * _
              rw [base_smul_cohomologyOn, cohomologyOnZeroEquiv_smul]
              let z0 : Γ(Z, π ⁻¹ᵁ W) := cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ W) x
              change (π ⁻¹ᵁ W).topIso.inv
                (Z.presheaf.map (π ⁻¹ᵁ W).leTop.op (baseRingToGlobalSections ℂ Z c) * z0) =
                baseRingToGlobalSections ℂ (π ⁻¹ᵁ W).toScheme c * (π ⁻¹ᵁ W).topIso.inv z0
              rw [map_mul]; congr 1
              have hfac : Z.presheaf.map (π ⁻¹ᵁ W).leTop.op ≫ (π ⁻¹ᵁ W).topIso.inv =
                  (π ⁻¹ᵁ W).ι.appTop := by
                rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop]
                exact (Z.presheaf.map_comp _ _).symm
              have : (π ⁻¹ᵁ W).ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
              rw [← ConcreteCategory.comp_apply, hfac]
              exact appTop_baseRingToGlobalSections (π ⁻¹ᵁ W).ι c }
        have hRng_eq : Rng.restrictScalars ℂ =
            (LinearMap.range (unitPullbackLinear π W 0)).map eZ0.toLinearMap := by
          ext b
          simp only [Submodule.restrictScalars_mem, Rng, LinearMap.mem_range,
            Submodule.mem_map, LinearEquiv.coe_coe]
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨unitPullbackLinear π W 0
              ((cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W).symm (W.topIso.hom a)),
              ⟨_, rfl⟩, ?_⟩
            change (π ⁻¹ᵁ W).topIso.inv
              (cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ W) _) = f0 a
            rw [unitPullbackLinear_zero_equiv]; exact ConcreteCategory.congr_hom htop_comm a
          · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
            refine ⟨W.topIso.inv (cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W u), ?_⟩
            change f0 (W.topIso.inv (cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W u)) =
              (π ⁻¹ᵁ W).topIso.inv (cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ W) _)
            have hu := unitPullbackLinear_zero_equiv π W
              (cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W u)
            simp only [AddEquiv.symm_apply_apply] at hu; rw [hu]
            have htc := ConcreteCategory.congr_hom htop_comm
              (W.topIso.inv (cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W u))
            simp only [ConcreteCategory.comp_apply] at htc
            have hhi : W.topIso.hom
                (W.topIso.inv (cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W u)) =
                cohomologyOnZeroEquiv (𝟙_ R.resolution.Modules) W u :=
              ConcreteCategory.congr_hom W.topIso.inv_hom_id _
            rw [hhi] at htc
            exact htc.symm
        let eqQ : (cohomologyOn (𝟙_ Z.Modules) 0 (π ⁻¹ᵁ W) ⧸
            LinearMap.range (unitPullbackLinear π W 0)) ≃ₗ[ℂ]
            (B ⧸ Rng.restrictScalars ℂ) :=
          LinearEquiv.ofBijective
            (Submodule.mapQ _ _ eZ0.toLinearMap
              (fun x hx ↦ by rw [hRng_eq]; exact ⟨x, hx, rfl⟩))
            ⟨fun q1 q2 hq ↦ by
              obtain ⟨x1, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
              obtain ⟨x2, rfl⟩ := Submodule.Quotient.mk_surjective _ q2
              change Submodule.Quotient.mk (eZ0 x1) = Submodule.Quotient.mk (eZ0 x2) at hq
              rw [Submodule.Quotient.eq] at hq ⊢; rw [← map_sub, hRng_eq] at hq
              rcases hq with ⟨y, hy, hy_eq⟩; exact eZ0.injective hy_eq ▸ hy,
             fun q ↦ by
              obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
              exact ⟨Submodule.Quotient.mk (eZ0.symm b), by
                change Submodule.Quotient.mk (eZ0 (eZ0.symm b)) = _; simp⟩⟩
        have : FiniteDimensional ℂ (B ⧸ Rng.restrictScalars ℂ) := hfin_Q_C
        exact Module.Finite.equiv eqQ.symm
      exact ⟨hker0, hcoker0⟩
  | succ n =>
      have hW_sub :=
        subsingleton_cohomologyOn_succ_of_isAffineOpen (𝟙_ R.resolution.Modules) hW_aff n
      have hker_n : FiniteDimensional ℂ (LinearMap.ker (unitPullbackLinear π W (n + 1))) :=
        Module.Finite.of_finite
      have hsc : ∀ c : ℂ,
          baseRingToGlobalSections A (π ⁻¹ᵁ W).toScheme (algebraMap ℂ A c) =
            baseRingToGlobalSections ℂ (π ⁻¹ᵁ W).toScheme c := fun c ↦
        (hbase_eq (algebraMap ℂ A c)).trans (appTop_baseRingToGlobalSections (π ∣_ W) c)
      have haff_basic : ∀ a ∈ mx,
          IsAffineOpen ((π ⁻¹ᵁ W).toScheme.basicOpen
            (baseRingToGlobalSections A (π ⁻¹ᵁ W).toScheme a)) := by
        intro a ha
        rw [hbase_eq a]
        change IsAffineOpen ((π ⁻¹ᵁ W).toScheme.basicOpen ((π ∣_ W).app ⊤ a))
        rw [← Scheme.Hom.preimage_basicOpen (π ∣_ W) a]
        have : IsAffine (W.toScheme.basicOpen a).toScheme :=
          (isAffineOpen_top W.toScheme).basicOpen a
        have := hbasic_iso a ha
        exact IsAffine.of_isIso ((π ∣_ W) ∣_ W.toScheme.basicOpen a)
      have hfin_H_C :
          FiniteDimensional ℂ (Cohomology (𝟙_ (π ⁻¹ᵁ W).toScheme.Modules) (n + 1)) :=
        finiteDimensional_cohomology_succ_of_isAffineOpen_basicOpen mx hsc haff_basic n
      have hι_pre_over : (π ⁻¹ᵁ W).ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
      have hfin_on :
          FiniteDimensional ℂ (cohomologyOn (𝟙_ Z.Modules) (n + 1) (π ⁻¹ᵁ W)) :=
        Module.Finite.equiv (cohomologyOnOpenEquivUnit (π ⁻¹ᵁ W) (n + 1)).symm
      exact ⟨hker_n, Module.Finite.quotient ℂ _⟩

/-- Helper turning a `Γ(X, ⊤)`-linear map between `ℂ`-modules (with `ℂ` acting via
`baseRingToGlobalSections ℂ X`) into a `ℂ`-linear map. -/
private def toBaseLinear {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module Γ(X, ⊤) M] [Module Γ(X, ⊤) N]
    [Module ℂ M] [Module ℂ N]
    (hM : ∀ (c : ℂ) (x : M), c • x = baseRingToGlobalSections ℂ X c • x)
    (hN : ∀ (c : ℂ) (y : N), c • y = baseRingToGlobalSections ℂ X c • y)
    (f : M →ₗ[Γ(X, ⊤)] N) : M →ₗ[ℂ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by simp only [RingHom.id_apply, hM, hN, f.map_smul]

/-- Inductive gluing over the finite set `π.centre`: on `⊤ : R.resolution.Opens`, the unit
pullback map `H^k(\widetilde{X}, 𝒪) → H^k(Z, 𝒪)` has finite-dimensional kernel and cokernel
over `ℂ` in every degree `k : ℕ`. -/
private lemma finDim_unitPullback_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : AlgebraicGeometry.GoodSurfaceResolution ι)
    {Z : Scheme.{0}} [Z.Over (Spec (.of Γ(R.base, ⊤)))]
    [Z.IsProjectiveOver Γ(R.base, ⊤)] [IsIntegral Z]
    (π : Z ⟶ R.resolution) [IsModification π]
    (hπ_base : π ≫ R.morphism ≫ R.base.isoSpec.hom = (Z ↘ Spec (.of Γ(R.base, ⊤))))
    [Z.Over (Spec (.of ℂ))] [π.IsOver (Spec (.of ℂ))] :
    ∀ k, FiniteDimensional ℂ (LinearMap.ker (unitPullbackLinear π ⊤ k)) ∧
      FiniteDimensional ℂ
        (cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ ⊤) ⧸
          LinearMap.range (unitPullbackLinear π ⊤ k)) := by
  classical
  have hfin_centre : π.centre.Finite := finite_centre_of_isModification_resolution R π
  let Cfin : Finset R.resolution := hfin_centre.toFinset
  have hCfin_mem : ∀ x, x ∈ Cfin ↔ x ∈ π.centre := fun x ↦ hfin_centre.mem_toFinset
  have hinj_mv0 : ∀ {X : Scheme.{0}} (U V : X.Opens),
      Function.Injective (mayerVietorisToProdLinear (𝟙_ X.Modules) U V 0) := by
    intro X U V a b hab
    apply (cohomologyOnZeroEquiv (𝟙_ X.Modules) (U ⊔ V)).injective
    have ha1 := congrArg (fun p ↦ cohomologyOnZeroEquiv (𝟙_ X.Modules) U p.1) hab
    have ha2 := congrArg (fun p ↦ cohomologyOnZeroEquiv (𝟙_ X.Modules) V p.2) hab
    simp only [mayerVietorisToProdLinear_apply, cohomologyOnZeroEquiv_cohomologyOnRes] at ha1 ha2
    exact X.sheaf.eq_of_locally_eq₂ (homOfLE le_sup_left) (homOfLE le_sup_right) le_rfl _ _
      ha1 ha2
  have hqs_res : ∀ (U : R.resolution.Opens), IsQuasiSeparated (U : Set R.resolution) :=
    fun _ _ _ _ _ _ _ _ _ ↦ NoetherianSpace.isCompact _
  have hind : ∀ (S : Finset R.resolution), (∀ x ∈ S, x ∈ π.centre) →
      ∃ U : R.resolution.Opens,
        (U : Set R.resolution) = (π.isoLocus : Set R.resolution) ∪ ↑S ∧
        ∀ k, FiniteDimensional ℂ (LinearMap.ker (unitPullbackLinear π U k)) ∧
          FiniteDimensional ℂ
            (cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U) ⧸
              LinearMap.range (unitPullbackLinear π U k)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨π.isoLocus, by simp, fun k ↦ ?_⟩
        have hbij := bijective_unitPullbackLinear_of_le_isoLocus π
          (NoetherianSpace.isCompact _) (hqs_res _) le_rfl k
        have : Subsingleton (LinearMap.ker (unitPullbackLinear π π.isoLocus k)) :=
          ⟨fun a b ↦ Subtype.ext (hbij.1 (a.2.trans b.2.symm))⟩
        have : Subsingleton (cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ π.isoLocus) ⧸
            LinearMap.range (unitPullbackLinear π π.isoLocus k)) :=
          ⟨fun a b ↦ by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
            obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
            exact (Submodule.Quotient.eq _).mpr (hbij.2 (x - y))⟩
        exact ⟨Module.Finite.of_finite, Module.Finite.of_finite⟩
    | @insert x S hxS ih =>
        intro hS
        have hxC : x ∈ π.centre := hS x (Finset.mem_insert_self x S)
        obtain ⟨U, hU_set, hU_fin⟩ := ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy)
        have hx_cl : IsClosed ({x} : Set R.resolution) :=
          (coheight_eq_two_of_mem_centre R π hxC).2
        have hother_cl : IsClosed (π.centre \ {x}) := by
          rw [show π.centre \ {x} = ⋃ y ∈ π.centre \ {x}, ({y} : Set R.resolution) by
            ext z; simp]
          exact (hfin_centre.sdiff).isClosed_biUnion fun y hy ↦
            (coheight_eq_two_of_mem_centre R π hy.1).2
        obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, hW_sub⟩ :=
          R.resolution.isBasis_affineOpens.exists_subset_of_mem_open
            (by simp : x ∈ (π.centre \ {x})ᶜ) hother_cl.isOpen_compl
        have hW_iso : ∀ y ∈ W, y ≠ x → y ∈ π.isoLocus := fun y hyW hne ↦ by
          by_contra hnot
          exact hW_sub hyW ⟨by rwa [Scheme.Hom.centre_def], hne⟩
        have hW_fin := finDim_unitPullback_localPatch R π hπ_base hW_aff hxW hx_cl hW_iso
        have hUW_le : U ⊓ W ≤ π.isoLocus := by
          intro y ⟨hyU, hyW⟩
          by_cases hne : y = x
          · exfalso; subst hne
            rcases (hU_set ▸ hyU : y ∈ (π.isoLocus : Set R.resolution) ∪ ↑S) with
              hyI | hyS'
            · exact (Scheme.Hom.centre_def π ▸ hxC) hyI
            · exact hxS hyS'
          · exact hW_iso y hyW hne
        have hUW_bij : ∀ k, Function.Bijective (unitPullbackLinear π (U ⊓ W) k) := fun k ↦
          bijective_unitPullbackLinear_of_le_isoLocus π
            (NoetherianSpace.isCompact _) (hqs_res _) hUW_le k
        have hU_mem : ∀ y, y ∈ U ↔ y ∈ π.isoLocus ∨ y ∈ S := fun y ↦ by
          change y ∈ (U : Set R.resolution) ↔ _; rw [hU_set]; rfl
        have hsup_set : ((U ⊔ W : R.resolution.Opens) : Set R.resolution) =
            (π.isoLocus : Set R.resolution) ∪ ↑(insert x S) := by
          ext y
          simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, Finset.coe_insert,
            Set.mem_insert_iff, hU_mem]
          constructor
          · rintro ((hyI | hyS) | hyW)
            · exact Or.inl hyI
            · exact Or.inr (Or.inr hyS)
            · by_cases hne : y = x
              · exact Or.inr (Or.inl hne)
              · exact Or.inl (hW_iso y hyW hne)
          · rintro (hyI | (rfl | hyS))
            · exact Or.inl (Or.inl hyI)
            · exact Or.inr hxW
            · exact Or.inl (Or.inr hyS)
        refine ⟨U ⊔ W, hsup_set, ?_⟩
        have hsmul_open : ∀ {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
            (V : X.Opens) (k : ℕ) (c : ℂ) (x : cohomologyOn (𝟙_ X.Modules) k V),
            c • x = baseRingToGlobalSections ℂ X c • x := fun {X} _ V k c x ↦
          base_smul_cohomologyOn (𝟙_ X.Modules) ℂ k V c x
        have hsmul_prod : ∀ {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
            (U₁ U₂ : X.Opens) (k : ℕ) (c : ℂ)
            (p : cohomologyOn (𝟙_ X.Modules) k U₁ × cohomologyOn (𝟙_ X.Modules) k U₂),
            c • p = baseRingToGlobalSections ℂ X c • p := fun U₁ U₂ k c p ↦
          Prod.ext (hsmul_open U₁ k c p.1) (hsmul_open U₂ k c p.2)
        let f := fun k ↦ toBaseLinear (hsmul_open (U ⊔ W) k) (hsmul_prod U W k)
          (mayerVietorisToProdLinear (𝟙_ R.resolution.Modules) U W k)
        let g := fun k ↦ toBaseLinear (hsmul_prod U W k) (hsmul_open (U ⊓ W) k)
          (mayerVietorisFromProdLinear (𝟙_ R.resolution.Modules) U W k)
        let h := fun k ↦
          toBaseLinear (hsmul_open (U ⊓ W) k) (hsmul_open (U ⊔ W) (k + 1))
            (mayerVietorisδLinear (𝟙_ R.resolution.Modules) U W k (k + 1) rfl)
        let f' := fun k ↦ toBaseLinear (hsmul_open (π ⁻¹ᵁ U ⊔ π ⁻¹ᵁ W) k)
          (hsmul_prod (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k)
          (mayerVietorisToProdLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k)
        let g' := fun k ↦ toBaseLinear (hsmul_prod (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k)
          (hsmul_open (π ⁻¹ᵁ U ⊓ π ⁻¹ᵁ W) k)
          (mayerVietorisFromProdLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k)
        let h' := fun k ↦
          toBaseLinear (hsmul_open (π ⁻¹ᵁ U ⊓ π ⁻¹ᵁ W) k)
            (hsmul_open (π ⁻¹ᵁ U ⊔ π ⁻¹ᵁ W) (k + 1))
            (mayerVietorisδLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k (k + 1) rfl)
        let α : (k : ℕ) → cohomologyOn (𝟙_ R.resolution.Modules) k (U ⊔ W) →ₗ[ℂ]
            cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U ⊔ π ⁻¹ᵁ W) :=
          fun k ↦ unitPullbackLinear π (U ⊔ W) k
        let β := fun k ↦ (unitPullbackLinear π U k).prodMap (unitPullbackLinear π W k)
        let γ : (k : ℕ) → cohomologyOn (𝟙_ R.resolution.Modules) k (U ⊓ W) →ₗ[ℂ]
            cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U ⊓ π ⁻¹ᵁ W) :=
          fun k ↦ unitPullbackLinear π (U ⊓ W) k
        refine mayerVietoris_finDim_step f g h f' g' h' α β γ
          (hinj_mv0 U W) (hinj_mv0 (π ⁻¹ᵁ U) (π ⁻¹ᵁ W))
          (fun k ↦ exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear _ U W k)
          (fun k ↦ exact_mayerVietorisFromProdLinear_mayerVietorisδLinear _ U W k)
          (fun k ↦ exact_mayerVietorisδLinear_mayerVietorisToProdLinear _ U W k)
          (fun k ↦ exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear _
            (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k)
          (fun k ↦ exact_mayerVietorisFromProdLinear_mayerVietorisδLinear _
            (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k)
          (fun k ↦ exact_mayerVietorisδLinear_mayerVietorisToProdLinear _
            (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k)
          (fun k y ↦ by
            change mayerVietorisToProdLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k (α k y) =
              (unitPullbackLinear π U k
                  (mayerVietorisToProdLinear (𝟙_ R.resolution.Modules) U W k y).1,
                unitPullbackLinear π W k
                  (mayerVietorisToProdLinear (𝟙_ R.resolution.Modules) U W k y).2)
            rw [mayerVietorisToProdLinear_apply, mayerVietorisToProdLinear_apply]
            exact Prod.ext (unitPullbackLinear_res π le_sup_left k y)
              (unitPullbackLinear_res π le_sup_right k y))
          (fun k p ↦ by
            change mayerVietorisFromProdLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k
                (unitPullbackLinear π U k p.1, unitPullbackLinear π W k p.2) =
              γ k (mayerVietorisFromProdLinear (𝟙_ R.resolution.Modules) U W k p)
            rw [mayerVietorisFromProdLinear_apply, mayerVietorisFromProdLinear_apply, map_sub]
            exact congrArg₂ (· - ·) (unitPullbackLinear_res π inf_le_left k p.1)
              (unitPullbackLinear_res π inf_le_right k p.2))
          (fun k y ↦ by
            change mayerVietorisδLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ U) (π ⁻¹ᵁ W) k (k + 1) rfl
                (γ k y) =
              α (k + 1)
                (mayerVietorisδLinear (𝟙_ R.resolution.Modules) U W k (k + 1) rfl y)
            rw [mayerVietorisδLinear_apply, mayerVietorisδLinear_apply]
            exact unitPullbackLinear_mayerVietorisδ π U W k y)
          hUW_bij (fun k ↦ ?_) (fun k ↦ ?_)
        · have := (hU_fin k).1; have := (hW_fin k).1
          let eKer : LinearMap.ker (β k) ≃ₗ[ℂ]
              LinearMap.ker (unitPullbackLinear π U k) ×
              LinearMap.ker (unitPullbackLinear π W k) :=
            { toFun := fun p ↦
                (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
              invFun := fun q ↦ ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          exact Module.Finite.equiv eKer.symm
        · have := (hU_fin k).2; have := (hW_fin k).2
          let invL : (cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U) ⧸
              LinearMap.range (unitPullbackLinear π U k)) →ₗ[ℂ]
              ((cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U) ×
                  cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ W)) ⧸ LinearMap.range (β k)) :=
            Submodule.liftQ (LinearMap.range (unitPullbackLinear π U k))
              ((Submodule.mkQ (LinearMap.range (β k))).comp (LinearMap.inl ℂ _ _)) (by
                rintro _ ⟨u, rfl⟩
                rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply,
                  Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                exact ⟨(u, 0), by simp [β]⟩)
          let invR : (cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ W) ⧸
              LinearMap.range (unitPullbackLinear π W k)) →ₗ[ℂ]
              ((cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U) ×
                  cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ W)) ⧸ LinearMap.range (β k)) :=
            Submodule.liftQ (LinearMap.range (unitPullbackLinear π W k))
              ((Submodule.mkQ (LinearMap.range (β k))).comp (LinearMap.inr ℂ _ _)) (by
                rintro _ ⟨w, rfl⟩
                rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inr_apply,
                  Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                exact ⟨(0, w), by simp [β]⟩)
          let eCoker :
              ((cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U) ×
                  cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ W)) ⧸
                LinearMap.range (β k)) ≃ₗ[ℂ]
              (cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U) ⧸
                  LinearMap.range (unitPullbackLinear π U k)) ×
              (cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ W) ⧸
                  LinearMap.range (unitPullbackLinear π W k)) :=
            { toFun := Submodule.liftQ (LinearMap.range (β k))
                ((Submodule.mkQ _).prodMap (Submodule.mkQ _)) (by
                  rintro _ ⟨⟨u, w⟩, rfl⟩
                  exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩)
                    ((Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩))
              invFun := fun q ↦ invL q.1 + invR q.2
              left_inv := fun q ↦ by
                obtain ⟨⟨u, w⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
                change Submodule.Quotient.mk (u, 0) + Submodule.Quotient.mk (0, w) = _
                rw [← Submodule.Quotient.mk_add]; simp
              right_inv := fun ⟨q1, q2⟩ ↦ by
                obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
                obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q2
                simp [invL, invR]
              map_add' := map_add _
              map_smul' := map_smul _ }
          exact Module.Finite.equiv eCoker.symm
  obtain ⟨Utop, hUtop_set, hUtop_fin⟩ := hind Cfin fun x hx ↦ (hCfin_mem x).mp hx
  have hUtop_eq : Utop = ⊤ := by
    ext x
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    change x ∈ (Utop : Set R.resolution)
    rw [hUtop_set]
    by_cases hx : x ∈ π.isoLocus
    · exact Or.inl hx
    · exact Or.inr ((hCfin_mem x).mpr (by rwa [Scheme.Hom.centre_def]))
  subst hUtop_eq
  exact hUtop_fin

end OpenUnitPullback

/-! ### 5. Main public finiteness theorems for good surface resolutions -/

section MainFiniteness

private lemma baseRingToGlobalSections_resolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : AlgebraicGeometry.GoodSurfaceResolution ι) (b : Γ(R.base, ⊤)) :
    let : R.resolution.Over (Spec (.of Γ(R.base, ⊤))) := ⟨R.morphism ≫ R.base.isoSpec.hom⟩
    baseRingToGlobalSections Γ(R.base, ⊤) R.resolution b = R.morphism.appTop b := by
  dsimp only
  let _ : R.resolution.Over (Spec (.of Γ(R.base, ⊤))) := ⟨R.morphism ≫ R.base.isoSpec.hom⟩
  rw [baseRingToGlobalSections_apply]
  change (((Scheme.ΓSpecIso (.of Γ(R.base, ⊤))).inv ≫
    (R.morphism ≫ R.base.isoSpec.hom).appTop).hom) b = _
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  change (((Scheme.ΓSpecIso (.of Γ(R.base, ⊤))).inv ≫ R.base.toSpecΓ.appTop) ≫
    R.morphism.appTop).hom b = _
  have hinv : (Scheme.ΓSpecIso (.of Γ(R.base, ⊤))).inv ≫
      (Scheme.ΓSpecIso Γ(R.base, ⊤)).hom = 𝟙 _ :=
    (Scheme.ΓSpecIso Γ(R.base, ⊤)).inv_hom_id
  rw [Scheme.toSpecΓ_appTop R.base, hinv, Category.id_comp]

/-- **Grothendieck Finiteness for Good Surface Resolutions**: for every good surface resolution
`R : GoodSurfaceResolution ι` and every degree `q : ℕ`, the structure-sheaf cohomology
`H^q(\widetilde{X}, \mathcal{O}_{\widetilde{X}})` is finitely generated as a
`\Gamma(X, \mathcal{O}_X)`-module (acting through `R.morphism.appTop`). -/
theorem finite_cohomology_unit_goodSurfaceResolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : AlgebraicGeometry.GoodSurfaceResolution ι) (q : ℕ) :
    let : R.resolution.Over (Spec (.of Γ(R.base, ⊤))) := ⟨R.morphism ≫ R.base.isoSpec.hom⟩
    Module.Finite Γ(R.base, ⊤) (Cohomology (𝟙_ R.resolution.Modules) q) := by
  let _ : R.resolution.Over (Spec (.of Γ(R.base, ⊤))) := ⟨R.morphism ≫ R.base.isoSpec.hom⟩
  have hres_proper : IsProper (R.resolution ↘ Spec (.of Γ(R.base, ⊤))) := by
    change IsProper (R.morphism ≫ R.base.isoSpec.hom); infer_instance
  obtain ⟨Z, _, hZ_proj, hZ_int, π, hπ_overB, hπ_mod⟩ :=
    exists_isProjectiveOver_modification (R := Γ(R.base, ⊤)) (X := R.resolution)
  let _ : Z.Over (Spec (.of ℂ)) := ⟨π ≫ (R.resolution ↘ Spec (.of ℂ))⟩
  have hπ_overC : π.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hB_noeth : IsNoetherianRing Γ(R.base, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top R.base⟩
  have hZ_fin : Module.Finite Γ(R.base, ⊤) (Cohomology (𝟙_ Z.Modules) q) :=
    finite_cohomology_of_isProjectiveOver (R := Γ(R.base, ⊤)) (𝟙_ Z.Modules) q
  have hker_finC : FiniteDimensional ℂ (LinearMap.ker (unitPullbackLinear π ⊤ q)) :=
    (finDim_unitPullback_top R π (comp_over π (Spec (.of Γ(R.base, ⊤)))) q).1
  let φ : Cohomology (𝟙_ R.resolution.Modules) q →ₗ[Γ(R.base, ⊤)]
      Cohomology (𝟙_ Z.Modules) q :=
    { toFun := fun x ↦
        cohomologyMap (pullbackObjUnitIso π).hom q
          (π.cohomologyPullback (𝟙_ R.resolution.Modules) q x)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, base_smul_cohomology]
        rw [π.cohomologyPullback_smul]
        have hcomp : π.appTop (baseRingToGlobalSections Γ(R.base, ⊤) R.resolution r) =
            baseRingToGlobalSections Γ(R.base, ⊤) Z r := by
          have h := Scheme.Modules.app_baseRingToStructurePresheaf Γ(R.base, ⊤) π ⊤ r
          change π.appTop
              ((R.resolution.baseRingToStructurePresheaf Γ(R.base, ⊤)).app (op ⊤) r) =
            (Z.baseRingToStructurePresheaf Γ(R.base, ⊤)).app (op ⊤) r at h
          rw [Scheme.baseRingToStructurePresheaf_app_top,
            Scheme.baseRingToStructurePresheaf_app_top] at h
          simpa using h
        rw [hcomp, ← coe_cohomologyMapLinear]
        exact (cohomologyMapLinear (pullbackObjUnitIso π).hom q).map_smul _ _ }
  let eR := cohomologyOnTopBaseLinearEquiv (𝟙_ R.resolution.Modules) ℂ q
  let eZ := cohomologyOnTopBaseLinearEquiv (𝟙_ Z.Modules) ℂ q
  have hcomm : ∀ y : cohomologyOn (𝟙_ R.resolution.Modules) q ⊤,
      eZ (unitPullbackLinear π ⊤ q y) = φ (eR y) := fun y ↦ by
    let yZ : cohomologyOn (𝟙_ Z.Modules) q ⊤ := unitPullbackLinear π ⊤ q y
    change eZ yZ = φ (eR y)
    rw [cohomologyOnTopBaseLinearEquiv_apply, cohomologyOnTopBaseLinearEquiv_apply]
    dsimp only [yZ]
    rw [unitPullbackLinear_apply]
    let u : cohomologyOn ((Scheme.Modules.pullback π).obj (𝟙_ R.resolution.Modules)) q ⊤ :=
      π.cohomologyOnPullback (𝟙_ R.resolution.Modules) q ⊤ y
    have h1 := cohomologyOnTopIso_hom_cohomologyOnMap _ (pullbackObjUnitIso π).hom q u
    rw [cohomologyFunctor_map] at h1
    have h2 := π.cohomologyOnTopIso_hom_cohomologyOnPullback (𝟙_ R.resolution.Modules) q y
    exact h1.trans (congrArg (cohomologyMap (pullbackObjUnitIso π).hom q) h2)
  have hker_eq : ∀ x : Cohomology (𝟙_ R.resolution.Modules) q,
      φ x = 0 ↔ unitPullbackLinear π ⊤ q (eR.symm x) = 0 := fun x ↦ by
    have hx := hcomm (eR.symm x)
    rw [eR.apply_symm_apply] at hx
    rw [← hx]
    exact ⟨fun h0 ↦ eZ.injective (h0.trans (map_zero eZ).symm),
      fun h0 ↦ by rw [h0]; exact map_zero eZ⟩
  have hker_finB : Module.Finite Γ(R.base, ⊤) (LinearMap.ker φ) := by
    let _ : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    have htower_res :
        IsScalarTower ℂ Γ(R.base, ⊤) (Cohomology (𝟙_ R.resolution.Modules) q) :=
      IsScalarTower.of_algebraMap_smul fun c x ↦ by
        rw [base_smul_cohomology, base_smul_cohomology, baseRingToGlobalSections_resolution]
        change R.morphism.appTop (baseRingToGlobalSections ℂ R.base c) • x = _
        rw [appTop_baseRingToGlobalSections R.morphism c]
    let eKer : LinearMap.ker φ ≃ₗ[ℂ] LinearMap.ker (unitPullbackLinear π ⊤ q) :=
      { toFun := fun x ↦ ⟨eR.symm x.1, (hker_eq x.1).mp x.2⟩
        invFun := fun y ↦
          ⟨eR y.1, (hker_eq (eR y.1)).mpr (by rw [eR.symm_apply_apply]; exact y.2)⟩
        left_inv := fun x ↦ Subtype.ext (eR.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eR.symm_apply_apply y.1)
        map_add' := fun x y ↦ Subtype.ext (map_add eR.symm x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul eR.symm c x.1) }
    have hfinC : FiniteDimensional ℂ (LinearMap.ker φ) := Module.Finite.equiv eKer.symm
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℂ) (M := LinearMap.ker φ)
    refine Module.Finite.of_fg_top ⟨S, eq_top_iff.mpr fun z _ ↦ ?_⟩
    have hz : z ∈ Submodule.span ℂ (S : Set (LinearMap.ker φ)) := by
      rw [hS]; exact Submodule.mem_top
    exact Submodule.span_le_restrictScalars ℂ Γ(R.base, ⊤) (S : Set (LinearMap.ker φ)) hz
  have hrange_finB : Module.Finite Γ(R.base, ⊤) (LinearMap.range φ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range φ))
  have hquot_finB : Module.Finite Γ(R.base, ⊤)
      (Cohomology (𝟙_ R.resolution.Modules) q ⧸ LinearMap.ker φ) :=
    Module.Finite.equiv φ.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker φ)

/-- Every function vanishing at `R.singularity` acts locally nilpotently on the higher cohomology
`H^{n+1}(\widetilde{X}, \mathcal{O}_{\widetilde{X}})` of a good surface resolution. -/
theorem exists_pow_smul_eq_zero_cohomology_unit_goodSurfaceResolution {ι : Type*}
    [Fintype ι] [DecidableEq ι] (R : AlgebraicGeometry.GoodSurfaceResolution ι) (n : ℕ)
    {a : Γ(R.base, ⊤)} (ha : a ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (v : Cohomology (𝟙_ R.resolution.Modules) (n + 1)) :
    ∃ k : ℕ, R.morphism.appTop a ^ k • v = 0 := by
  have hbasic_le : R.base.basicOpen a ≤ R.puncturedOpen := by
    intro y hy
    change y ≠ R.singularity
    intro heq; subst heq
    have hmem : R.base.isoSpec.hom R.singularity ∈ PrimeSpectrum.basicOpen a := by
      have hpre := Scheme.map_PrimeSpectrum_basicOpen_of_affine R.base a
      change R.singularity ∈ R.base.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a
      rw [hpre]; exact hy
    exact hmem ha
  have hiso_a : IsIso (R.morphism ∣_ R.base.basicOpen a) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
      R.isIso_away_from_singularity hbasic_le
  have haff_pre : IsAffineOpen (R.resolution.basicOpen (R.morphism.appTop a)) := by
    change IsAffineOpen (R.resolution.basicOpen (R.morphism.app ⊤ a))
    rw [← Scheme.Hom.preimage_basicOpen R.morphism a]
    have : IsAffine (R.base.basicOpen a).toScheme := (isAffineOpen_top R.base).basicOpen a
    exact IsAffine.of_isIso (R.morphism ∣_ R.base.basicOpen a)
  have hsub :=
    subsingleton_cohomologyOn_succ_of_isAffineOpen (𝟙_ R.resolution.Modules) haff_pre n
  have hloc := isLocalizedModule_cohomologyOnResLinear_comp_cohomologyOnTopLinearEquiv_symm
    (𝟙_ R.resolution.Modules) (R.morphism.appTop a) (n + 1)
  have hv0 : (cohomologyOnResLinear (𝟙_ R.resolution.Modules) (n + 1)
      (le_top : R.resolution.basicOpen (R.morphism.appTop a) ≤ ⊤) ∘ₗ
      (cohomologyOnTopLinearEquiv (𝟙_ R.resolution.Modules) (n + 1)).symm.toLinearMap)
      v = 0 := Subsingleton.elim _ _
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers (R.morphism.appTop a)) _).mp hv0
  exact ⟨k, hk⟩

/-- **Higher Resolution Cohomology is Finite-Dimensional over `ℂ`**: for every good surface
resolution `R : GoodSurfaceResolution ι` and every `n : ℕ`,
`H^{n+1}(\widetilde{X}, \mathcal{O}_{\widetilde{X}})` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_cohomology_unit_goodSurfaceResolution {ι : Type*}
    [Fintype ι] [DecidableEq ι] (R : AlgebraicGeometry.GoodSurfaceResolution ι) (n : ℕ) :
    FiniteDimensional ℂ (Cohomology (𝟙_ R.resolution.Modules) (n + 1)) := by
  let _ : R.resolution.Over (Spec (.of Γ(R.base, ⊤))) := ⟨R.morphism ≫ R.base.isoSpec.hom⟩
  let _ : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  have hB_noeth : IsNoetherianRing Γ(R.base, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top R.base⟩
  have hB_ft : Algebra.FiniteType ℂ Γ(R.base, ⊤) :=
    algebraFiniteType_globalSections (X := R.base)
  let p0 : PrimeSpectrum Γ(R.base, ⊤) := R.base.isoSpec.hom R.singularity
  let m : Ideal Γ(R.base, ⊤) := p0.asIdeal
  have hm_prime : m.IsPrime := p0.isPrime
  have hm_max : m.IsMaximal := by
    change p0.asIdeal.IsMaximal
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have himg : ({p0} : Set (PrimeSpectrum Γ(R.base, ⊤))) =
        R.base.isoSpec.hom.homeomorph '' {R.singularity} := by
      simp only [Set.image_singleton, Scheme.Hom.homeomorph_apply]; rfl
    rw [himg]; exact R.base.isoSpec.hom.homeomorph.isClosedMap _ R.singularity_isClosed
  have hfinB : Module.Finite Γ(R.base, ⊤) (Cohomology (𝟙_ R.resolution.Modules) (n + 1)) :=
    finite_cohomology_unit_goodSurfaceResolution R (n + 1)
  have htower :
      IsScalarTower ℂ Γ(R.base, ⊤) (Cohomology (𝟙_ R.resolution.Modules) (n + 1)) :=
    IsScalarTower.of_algebraMap_smul fun c v ↦ by
      rw [base_smul_cohomology, base_smul_cohomology, baseRingToGlobalSections_resolution]
      change R.morphism.appTop (baseRingToGlobalSections ℂ R.base c) • v = _
      rw [appTop_baseRingToGlobalSections R.morphism c]
  have hkill : ∀ a ∈ m,
      ∀ v : Cohomology (𝟙_ R.resolution.Modules) (n + 1), ∃ k : ℕ, a ^ k • v = 0 := by
    intro a ha v
    obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_cohomology_unit_goodSurfaceResolution R n ha v
    exact ⟨k, by
      rw [base_smul_cohomology, map_pow, baseRingToGlobalSections_resolution]; exact hk⟩
  exact finiteDimensional_of_moduleFinite_of_pow_smul_eq_zero m hkill

end MainFiniteness

end

end PaperLib.AlgebraicGeometry
