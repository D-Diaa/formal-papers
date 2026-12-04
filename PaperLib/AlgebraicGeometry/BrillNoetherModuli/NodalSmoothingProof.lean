module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.TwoChartCurve
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NormalSheafSections
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalTangentMap
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalCurveLift
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalSmoothingGeneric
public import PaperLib.AlgebraicGeometry.Moduli.NodalSmoothingNondeg
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalSmoothingNormal
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import PaperLib.AlgebraicGeometry.ProjectiveSpace.TwistingSheaf

/-!
# Hartshorne–Hirschowitz Unobstructed Nodal Curve Smoothing (Final Assembly)

This module combines the five pillars of the Hartshorne–Hirschowitz smoothing proof into the
complete proof under standard Lean axioms `hartshorneHirschowitz_nodal_smoothing_proof`:

1. **Two-chart positioning** (`TwoChartCurve.exists_two_chart_projective_embedding`): apply a
   projective automorphism of `ℙʳ_k` so that `X` is covered by the first two charts `U₀ ⊔ U₁ = ⊤`
   with `Sing(X) ⊆ U₀`, while preserving non-degeneracy, degree, and unobstructedness.
2. **Smoothing first-order normal section**
   (`NodalTangentMap.exists_global_smoothing_normal_section`):
   from `H¹(X, N_{X/ℙʳ_k}) = 0` and nodal tangent surjectivity, produce a glued global normal
   section `(ξ₀, ξ₁)` that smooths every node of `X` at first order.
3. **Formal lifting** (`FormalCurveLift.exists_gluedFormalCurveLift`): lift `(ξ₀, ξ₁)` to a
   compatible inverse system `L` of flat Artin deformations over `k[t]/(tⁿ)`.
4. **Algebraization and generic smoothness** (`FormalCurveAlgebraize.formalCurveAlgebraization`,
   `NodalSmoothingGeneric.smoothOfRelativeDimension_one_genericFiber`): form the homogeneous ideal
   `J = formalHomogIdeal L` over `R = k⟦t⟧` and prove that `𝒳 = Proj (R[Z]/J) ↪ ℙʳ_R` has special
   fiber isomorphic to `X` and smooth 1-dimensional generic fiber over `K = Frac(k⟦t⟧)`.
5. **Generic invariants, non-degeneracy, and unobstructedness**
   (`NodalSmoothingNondeg.genericFiber_prestable_curve_genus_nondeg`,
   `NodalSmoothingNormal.isUnobstructedInProjectiveSpace_genericFiber`): establish that `π` is a
   `PrestableFamily`, transport all invariants from `Proj J_K` to `(genericFiber R K π).left` along
   `projBaseChangeIso K J`, and deduce genus `g`, degree `d`, non-degeneracy, and unobstructedness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial PowerSeries Module
open scoped _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open _root_.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.BrillNoetherModuli
open PaperLib.AlgebraicGeometry.ProjectiveSpace (bijective_pullbackSectionsLE_of_iso)
open PaperLib.AlgebraicGeometry.Moduli (finrank_cohomology_trivial_eq_of_iso_over
  eulerCharBelow_pullback_eq_of_iso_over genericFiber_prestable_curve_genus_nondeg
  projSpaceLinearAut)

universe u

private lemma isNonDegenerateProjectiveEmbedding_of_iso_comp
    {K : Type u} [Field K] {r : ℕ} {d : ℤ}
    {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))]
    (e : Y ≅ X) (he : e.hom ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K))
    (j : X ⟶ projectiveSpace K r)
    (hnd : IsNonDegenerateProjectiveEmbedding K r d j) :
    IsNonDegenerateProjectiveEmbedding K r d (e.hom ≫ j) := by
  have _ : IsClosedImmersion j := hnd.1
  have _ : j.IsOver (Spec (.of K)) := hnd.2.1
  have _ : IsClosedImmersion (e.hom ≫ j) := inferInstance
  have hOver : (e.hom ≫ j).IsOver (Spec (.of K)) :=
    ⟨by rw [Category.assoc, comp_over j (Spec (.of K)), he]⟩
  have hdeg : ((InvertibleSheaf.pullback (e.hom ≫ j)).obj
      (projectiveSpaceTwistingOne K r)).eulerDegree K = d := by
    let O1 := (projectiveSpaceTwistingOne K r).obj
    let M1 : X.Modules := (Scheme.Modules.pullback j).obj O1
    have hM1_flf : Scheme.Modules.isFiniteLocallyFree X M1 :=
      ((InvertibleSheaf.toFiniteLocallyFree X).obj
        ((InvertibleSheaf.pullback j).obj (projectiveSpaceTwistingOne K r))).property
    have _ : M1.IsQuasicoherent :=
      let F : _root_.SheafOfModules X.ringCatSheaf := M1
      have _ : F.IsLocallyFree := hM1_flf.1
      inferInstanceAs F.IsQuasicoherent
    let eM1 : (Scheme.Modules.pullback e.hom).obj M1 ≅
        ((InvertibleSheaf.pullback (e.hom ≫ j)).obj (projectiveSpaceTwistingOne K r)).obj :=
      (Scheme.Modules.pullbackComp e.hom j).app O1
    let eO : (Scheme.Modules.pullback e.hom).obj (InvertibleSheaf.trivial X).obj ≅
        (InvertibleSheaf.trivial Y).obj :=
      (Scheme.Modules.pullback e.hom).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
        Scheme.Modules.pullbackObjUnitIso e.hom ≪≫ (InvertibleSheaf.trivialObjIsoUnit Y).symm
    have hχ1 : Scheme.Modules.eulerCharBelow K Y
          ((InvertibleSheaf.pullback (e.hom ≫ j)).obj (projectiveSpaceTwistingOne K r)).obj 2 =
        Scheme.Modules.eulerCharBelow K X
          ((InvertibleSheaf.pullback j).obj (projectiveSpaceTwistingOne K r)).obj 2 := by
      rw [← Scheme.Modules.eulerCharBelow_congr K eM1 2,
        eulerCharBelow_pullback_eq_of_iso_over e he M1 2]
      rfl
    have hχ0 : Scheme.Modules.eulerCharBelow K Y (InvertibleSheaf.trivial Y).obj 2 =
        Scheme.Modules.eulerCharBelow K X (InvertibleSheaf.trivial X).obj 2 := by
      rw [← Scheme.Modules.eulerCharBelow_congr K eO 2,
        eulerCharBelow_pullback_eq_of_iso_over e he (InvertibleSheaf.trivial X).obj 2]
    rw [InvertibleSheaf.eulerDegree_def, hχ1, hχ0, ← InvertibleSheaf.eulerDegree_def]
    exact hnd.2.2.1
  have hinj : Function.Injective
      ((e.hom ≫ j).pullbackSectionsLE (projectiveSpaceTwistingOne K r).obj ⊤ ⊤ le_rfl) := by
    let O1 := (projectiveSpaceTwistingOne K r).obj
    intro s₁ s₂ hs
    apply hnd.2.2.2
    apply (bijective_pullbackSectionsLE_of_iso e ((Scheme.Modules.pullback j).obj O1)).1
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackComp e.hom j).hom.app O1).app ⊤)).1
    have h1 := j.pullbackSectionsLE_comp_hom O1 ⊤ e.hom ⊤ le_rfl le_rfl s₁
    have h2 := j.pullbackSectionsLE_comp_hom O1 ⊤ e.hom ⊤ le_rfl le_rfl s₂
    exact h1.trans (hs.trans h2.symm)
  exact ⟨inferInstance, hOver, hdeg, hinj⟩

private lemma isUnobstructedInProjectiveSpace_of_iso_comp
    {K : Type u} [Field K] {r : ℕ}
    {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))]
    (e : Y ≅ X) (he : e.hom ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K))
    (j : X ⟶ projectiveSpace K r)
    (hflf_j : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback j).obj j.ker.sheaf))
    (hunob : IsUnobstructedInProjectiveSpace K r j) :
    IsUnobstructedInProjectiveSpace K r (e.hom ≫ j) := by
  have _ : IsSchemeTheoreticallyDominant e.hom :=
    ⟨IsClosedImmersion.isIso_iff_ker_eq_bot.mp inferInstance⟩
  have hker_eq : (e.hom ≫ j).ker = j.ker :=
    Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant e.hom j
  have _ : j.normalSheaf.IsQuasicoherent :=
    let F : _root_.SheafOfModules X.ringCatSheaf := j.normalSheaf
    have _ : F.IsLocallyFree := (isFiniteLocallyFree_normalSheaf_of_conormal j hflf_j).1
    inferInstanceAs F.IsQuasicoherent
  let eN : (Scheme.Modules.pullback e.hom).obj j.normalSheaf ≅ (e.hom ≫ j).normalSheaf :=
    normalBaseChangeIsoOfConormal j (e.hom ≫ j) e.hom hflf_j
      (conormalPullbackIsoOfKerEq e.hom j (e.hom ≫ j) rfl hker_eq)
  have hN_sub : Subsingleton (Scheme.Modules.Cohomology (e.hom ≫ j).normalSheaf 1) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso K eN 1).toEquiv.subsingleton_congr.mp
      (subsingleton_cohomology_one_pullback_of_iso_over e he j.normalSheaf hunob.1)
  have _ : Smooth (projectiveSpace K r ↘ Spec (.of K)) := smooth_projectiveSpace K r
  let ΩP : FiniteLocallyFreeSheaf (projectiveSpace K r) :=
    FiniteLocallyFreeSheaf.relativeDifferentials K (projectiveSpace K r)
  have hTP_eq : (FiniteLocallyFreeSheaf.dual ΩP).obj = (projectiveSpace K r).tangentSheaf K := by
    rw [FiniteLocallyFreeSheaf.dual_obj]
    dsimp only [ΩP]
    rw [FiniteLocallyFreeSheaf.relativeDifferentials_obj, Scheme.tangentSheaf_def]
  have hTP_flf : Scheme.Modules.isFiniteLocallyFree (projectiveSpace K r)
      ((projectiveSpace K r).tangentSheaf K) :=
    hTP_eq ▸ (FiniteLocallyFreeSheaf.dual ΩP).property
  have hMT_flf : Scheme.Modules.isFiniteLocallyFree X
      ((Scheme.Modules.pullback j).obj ((projectiveSpace K r).tangentSheaf K)) := by
    have h := ((FiniteLocallyFreeSheaf.pullback j).obj ⟨_, hTP_flf⟩).property
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  have _ : ((Scheme.Modules.pullback j).obj
      ((projectiveSpace K r).tangentSheaf K)).IsQuasicoherent :=
    let F : _root_.SheafOfModules X.ringCatSheaf :=
      (Scheme.Modules.pullback j).obj ((projectiveSpace K r).tangentSheaf K)
    have _ : F.IsLocallyFree := hMT_flf.1
    inferInstanceAs F.IsQuasicoherent
  let eT : (Scheme.Modules.pullback e.hom).obj
        ((Scheme.Modules.pullback j).obj ((projectiveSpace K r).tangentSheaf K)) ≅
      (Scheme.Modules.pullback (e.hom ≫ j)).obj ((projectiveSpace K r).tangentSheaf K) :=
    (Scheme.Modules.pullbackComp e.hom j).app ((projectiveSpace K r).tangentSheaf K)
  have hT_sub : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (e.hom ≫ j)).obj ((projectiveSpace K r).tangentSheaf K)) 1) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso K eT 1).toEquiv.subsingleton_congr.mp
      (subsingleton_cohomology_one_pullback_of_iso_over e he _ hunob.2)
  exact ⟨hN_sub, hT_sub⟩

/-- **Complete proof under standard Lean axioms of Hartshorne–Hirschowitz unobstructed nodal curve
smoothing**:
over an algebraically closed field `k`, every unobstructed non-degenerate prestable curve
`i : X ↪ ℙʳ_k` (`r ≥ 3`) of degree `d` and arithmetic genus `g` admits a flat projective DVR
smoothing over `R = k⟦t⟧` with residue field `k`, special fiber isomorphic to `X`, and smooth
proper generic fiber of genus `g` with an unobstructed non-degenerate degree-`d` projective
embedding into `ℙʳ_{Frac(R)}`. -/
theorem hartshorneHirschowitz_nodal_smoothing_proof
    (k : Type u) [Field k] [IsAlgClosed k]
    {r : ℕ} (hr : 3 ≤ r) (d : ℤ) (g : ℕ)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (hg : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - (g : ℤ))
    {i : X ⟶ projectiveSpace k r}
    (hnd : IsNonDegenerateProjectiveEmbedding k r d i)
    (hunob : IsUnobstructedInProjectiveSpace k r i) :
    ∃ (R : CommRingCat.{u}) (hDom : IsDomain R) (hDVR : IsDiscreteValuationRing R),
      have _ : IsDomain R := hDom
      have _ : IsDiscreteValuationRing R := hDVR
      ∃ (eκ : IsLocalRing.ResidueField R ≃+* k)
        (𝒳 : Scheme.{u}) (π : 𝒳 ⟶ Spec (.of R)),
        PrestableFamily π ∧
        let _ : 𝒳.Over (Spec (.of R)) := ⟨π⟩
        ∃ (I : 𝒳 ⟶ projectiveSpace R r),
          IsClosedImmersion I ∧ I.IsOver (Spec (.of R)) ∧
          (∃ e₀ : (specialFiber R π).left ≅ X,
            e₀.hom ≫ (X ↘ Spec (.of k)) =
              (specialFiber R π).hom ≫ Spec.map (CommRingCat.ofHom eκ.symm.toRingHom)) ∧
          let _ : (genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R))) :=
            ⟨(genericFiber R (FractionRing R) π).hom⟩
          ∃ (hη_curve : (genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)),
            have _ := hη_curve
            ∃ (hη_dvr : ∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
                IsDiscreteValuationRing
                  ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)),
              have _ := hη_dvr
              have _ := finiteDimensional_cohomology_one_trivial_of_isProper (FractionRing R)
                (Scheme.IsCurveOver.topologicalKrullDim_eq_one
                  (X := (genericFiber R (FractionRing R) π).left) (FractionRing R))
              (genericFiber R (FractionRing R) π).left.genus (FractionRing R) = g ∧
              ∃ (iη : (genericFiber R (FractionRing R) π).left ⟶
                  projectiveSpace (FractionRing R) r),
                IsNonDegenerateProjectiveEmbedding (FractionRing R) r d iη ∧
                IsUnobstructedInProjectiveSpace (FractionRing R) r iη := by
  have _ : NeZero r := ⟨by omega⟩
  have hr2 : 2 ≤ r := by omega
  -- Step 1: Position `X` via a projective automorphism so `U₀ ⊔ U₁ = ⊤` and `Sing(X) ⊆ U₀`.
  obtain ⟨eLin, hnd', hunob', hcov', hsing_sub', _, _⟩ :=
    exists_two_chart_projective_embedding k (by omega) hnd hunob
  let i' : X ⟶ projectiveSpace k r := i ≫ (projSpaceLinearAut k r eLin).hom
  have _ : IsClosedImmersion i' := hnd'.1
  have _ : i'.IsOver (Spec (.of k)) := hnd'.2.1
  -- Step 2: LCI chart ideals, Čech surjectivity, and a node-smoothing global normal section.
  obtain ⟨_, _, hreg₀⟩ := nodal_chart_hypotheses_and_lci hr2 i' 0
  obtain ⟨_, _, hreg₁⟩ := nodal_chart_hypotheses_and_lci hr2 i' 1
  have hcech := (twoChartNormal_gluing_and_cech i' hcov').2 hunob'.1
  obtain ⟨ξ₀, ξ₁, hξ_glued, hsm⟩ :=
    exists_global_smoothing_normal_section hr2 i' hunob' hcov' hsing_sub'
  -- Step 3: Lift to all orders over `k[t]/(tⁿ)`.
  obtain ⟨L⟩ := exists_gluedFormalCurveLift (twoChartOverlap_ker_eq i').2.2 hreg₀ hreg₁ hcech
    ξ₀ ξ₁ hξ_glued
  -- Step 4: Algebraize over `R = k⟦t⟧` and verify smoothness of the generic fiber.
  let R : CommRingCat.{u} := CommRingCat.of (PowerSeries k)
  let K := FractionRing R
  let J := formalHomogIdeal L
  let 𝒳 := Proj J.quotientGrading
  let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let I : 𝒳 ⟶ projectiveSpace R r := projClosedImmersion J
  let eκ : IsLocalRing.ResidueField R ≃+* k := PowerSeries.residueFieldOfPowerSeries
  let J_K := baseChangeHomogIdeal K J
  let 𝒳_K := Proj J_K.quotientGrading
  obtain ⟨_, hflat_π, _, hI_cl, hI_over, hcov_X, _, ⟨e₀, he₀_over⟩, _⟩ :=
    formalCurveAlgebraization i' hcov' L
  obtain ⟨_, hsm1_K, hsm1_gen⟩ :=
    smoothOfRelativeDimension_one_genericFiber hr2 i' hcov' hsing_sub' L hsm
  -- Step 5: Prestability, generic curve invariants, non-degeneracy, and unobstructedness on `𝒳_K`.
  obtain ⟨hPre_π, hK_curve, _, hgenus_K, hnd_K⟩ :=
    genericFiber_prestable_curve_genus_nondeg d g hg i' hnd' hcov' L hsm1_K
  have hunob_K : IsUnobstructedInProjectiveSpace K r (projClosedImmersion J_K) :=
    isUnobstructedInProjectiveSpace_genericFiber i' hcov' hunob' hreg₀ hreg₁ L
  -- Step 6: Transport all generic-fiber properties from `𝒳_K` to `Y = (genericFiber R K π).left`.
  let Y := (genericFiber R K π).left
  let _ : Y.Over (Spec (.of K)) := ⟨(genericFiber R K π).hom⟩
  let eK : 𝒳_K ≅ Y := projBaseChangeIso K J
  have heK_inv : eK.inv ≫ (𝒳_K ↘ Spec (.of K)) = Y ↘ Spec (.of K) := by
    rw [← projBaseChangeIso_hom_genericFiber_hom K J, Iso.inv_hom_id_assoc]
    rfl
  have _ : 𝒳_K.IsCurveOver K := hK_curve
  have _ : IsProper (𝒳_K ↘ Spec (.of K)) := inferInstance
  have _ : IsProper (Y ↘ Spec (.of K)) := by
    have h1 : IsProper (eK.inv ≫ (𝒳_K ↘ Spec (.of K))) := inferInstance
    rwa [heK_inv] at h1
  have _ : ConnectedSpace Y := eK.hom.homeomorph.connectedSpace_iff.mp inferInstance
  have _ : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) := hsm1_gen
  have _ : Smooth (Y ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of K))
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have _ : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) :=
    isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of K))
  have _ : IsIntegral Y := isIntegral_of_connected_of_isRegularLocalRing_stalk Y
  have hdim_Y : topologicalKrullDim Y = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (Y ↘ Spec (.of K))
  have hη_curve : Y.IsCurveOver K := ⟨hdim_Y⟩
  have _ : Y.IsCurveOver K := hη_curve
  have hη_dvr : ∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk y.1) :=
    fun y => isDiscreteValuationRing_stalk_of_smooth K y
  have _ := finiteDimensional_cohomology_one_trivial_of_isProper K hdim_Y
  have hgenus_Y : Y.genus K = g := by
    rw [Scheme.genus_def, finrank_cohomology_trivial_eq_of_iso_over eK.symm heK_inv 1,
      ← Scheme.genus_def]
    exact hgenus_K
  let iη : Y ⟶ projectiveSpace K r := eK.inv ≫ projClosedImmersion J_K
  have hnd_Y : IsNonDegenerateProjectiveEmbedding K r d iη :=
    isNonDegenerateProjectiveEmbedding_of_iso_comp eK.symm heK_inv (projClosedImmersion J_K) hnd_K
  have hker_eq := specialFiber_projClosedImmersion_ker_eq i' hcov' L
  have hlci₀ : IsLocallyRegularIdeal
      ((J.toIdeal.map (TauCeti.dehomogenize 0)).map
        (MvPolynomial.map (PowerSeries.constantCoeff (R := k)))) := by
    rw [specialFiber_dehomogenize_eq_ker_chartHom i' J hker_eq 0]; exact hreg₀
  have hlci₁ : IsLocallyRegularIdeal
      ((J.toIdeal.map (TauCeti.dehomogenize 1)).map
        (MvPolynomial.map (PowerSeries.constantCoeff (R := k)))) := by
    rw [specialFiber_dehomogenize_eq_ker_chartHom i' J hker_eq 1]; exact hreg₁
  have hflf_𝒳 : Scheme.Modules.isFiniteLocallyFree 𝒳
      ((Scheme.Modules.pullback (projClosedImmersion J)).obj (projClosedImmersion J).ker.sheaf) :=
    PaperLib.AlgebraicGeometry.BrillNoetherModuli.isFiniteLocallyFree_pullback_ker_sheaf_of_ideal
      (PowerSeries.constantCoeff (R := k))
      (fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)
      (by
        ext f
        rw [RingHom.mem_ker, ← not_iff_not, IsLocalRing.notMem_maximalIdeal,
          PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero])
      J hflat_π {0, 1}
      (by rw [iSup_insert, iSup_singleton]; exact hcov_X)
      (by
        rintro j (rfl | rfl)
        · exact hlci₀
        · exact hlci₁)
  have hinj_K : ∀ ch : Fin (r + 1), Function.Injective
      (((J.toIdeal.map (TauCeti.dehomogenize ch)).subtype.restrictScalars
        (PowerSeries k)).lTensor K) :=
    fun ch => Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hflf_K : Scheme.Modules.isFiniteLocallyFree 𝒳_K
      ((Scheme.Modules.pullback (projClosedImmersion J_K)).obj
        (projClosedImmersion J_K).ker.sheaf) :=
    isFiniteLocallyFree_conormal_of_pullback (projClosedImmersion J) (projClosedImmersion J_K)
      (projBaseChangeMap K J) hflf_𝒳 (projConormalBaseChangeIso K J hinj_K)
  have hunob_Y : IsUnobstructedInProjectiveSpace K r iη :=
    isUnobstructedInProjectiveSpace_of_iso_comp eK.symm heK_inv (projClosedImmersion J_K)
      hflf_K hunob_K
  exact ⟨R, inferInstance, inferInstance, eκ, 𝒳, π, hPre_π, I, hI_cl, hI_over, ⟨e₀, he₀_over⟩,
    hη_curve, hη_dvr, hgenus_Y, iη, hnd_Y, hunob_Y⟩

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
