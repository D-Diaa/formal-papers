/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.DivisorBaseChange

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import PaperLib.AlgebraicGeometry.Cohomology.DifferentialsBaseChange
import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
import PaperLib.AlgebraicGeometry.Descent.MorphismProperties
import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.CanonicalDivisor
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
import PaperLib.AlgebraicGeometry.MinimalModelProgram.CrepantModification
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded.IdealPrincipalization
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiberRegularitySpreading
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# Field Base Change of Valuative Multiplier Ideals and Model Descent to `FractionRing A`

This module proves that valuative multiplier ideals on smooth algebraic varieties in characteristic
zero commute with arbitrary extensions of base fields `F ↪ K`:
`X.multiplierIdeal K (I_F.comap π) c = (X_F.multiplierIdeal F I_F c).comap π`,
and uses this to descend any integral model `M : X.ModelOver K A` (with `A ⊆ K` finitely
generated over `ℤ`) to a smooth integral model `M_F : X_F.ModelOver F A_F` over the fraction field
`F = FractionRing A` preserving both multiplier-ideal non-equality and closed-fiber generic
reductions.

## Main results

- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.multiplierIdeal_fieldBaseChange`:
  field base change `𝒥(X, I_F.comap π, c) = 𝒥(X_F, I_F, c).comap π` in characteristic zero.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_fractionRing_model_transfer`:
  descent of a smooth integral model `(X, M, I, I_A)` over `A ⊆ K` to `(X_F, M_F, I_F, I_AF)` over
  `A_F ⊆ FractionRing A`.

## References

- Heisuke Hironaka, *Resolution of singularities of an algebraic variety over a field of
  characteristic zero. I, II*, Ann. of Math. (2) **79** (1964), 109–203 and 205–326,
  DOI `10.2307/1970486` / `10.2307/1970547`.
- Robert Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`, §9.2–§9.3.
- Nobuo Hara and Ken-ichi Yoshida, *A generalization of tight closure and multiplier ideals*,
  Trans. Amer. Math. Soc. **355** (2003), no. 8, 3143–3174,
  DOI `10.1090/S0002-9947-03-03285-9`, §6.1.
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

open _root_.AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open scoped TensorProduct

/-! ### 4. Field Base Change of Valuative Multiplier Ideals -/

section MultiplierFieldBaseChange

private lemma surjective_specMap_field {F K : Type u} [Field F] [Field K] [Algebra F K] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
  rw [surjective_iff]
  intro x
  refine ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext ?_⟩
  have _ : x.asIdeal.IsPrime := x.isPrime
  have _ : ((Spec.map (CommRingCat.ofHom (algebraMap F K)))
      ⟨⊥, inferInstance⟩).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  exact (Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm

private lemma isModification_baseChange_field {F K : Type u} [Field F] [PerfectField F]
    [Field K] [Algebra F K] {X_F Y_F X Y_K : Scheme.{u}}
    [Scheme.Over X_F (Spec (.of F))] [Scheme.Over Y_F (Spec (.of F))]
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y_K (Spec (.of K))]
    (f_F : Y_F ⟶ X_F) [f_F.IsOver (Spec (.of F))] [IsModification f_F]
    (π : X ⟶ X_F)
    (HX : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (π_Y : Y_K ⟶ Y_F) (f_K : Y_K ⟶ X) [f_K.IsOver (Spec (.of K))]
    (HY : IsPullback π_Y f_K f_F π) :
    IsModification f_K := by
  have _ : IsProper f_K := MorphismProperty.of_isPullback HY inferInstance
  have _ : UniversallyOpen (Spec.map (CommRingCat.ofHom (algebraMap F K))) :=
    universallyOpen_specMap_field
  have _ : UniversallyOpen π := MorphismProperty.of_isPullback HX.flip inferInstance
  have hopen_π : IsOpenMap π.base := π.isOpenMap
  have HY_spec : IsPullback π_Y (Y_K ↘ Spec (.of K)) (Y_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
    have h1 := HY.paste_vert HX
    rwa [comp_over f_K, comp_over f_F] at h1
  have _ : UniversallyOpen π_Y := MorphismProperty.of_isPullback HY_spec.flip inferInstance
  have hopen_πY : IsOpenMap π_Y.base := π_Y.isOpenMap
  obtain ⟨U, hUd, hfUd, _⟩ := IsModification.exists_isIso_morphismRestrict (f := f_F)
  refine ⟨⟨π ⁻¹ᵁ U, hUd.preimage hopen_π, ?_,
    Embedded.isIso_morphismRestrict_of_isPullback HY.flip U⟩⟩
  have hpre_eq :
      (f_K ⁻¹ᵁ (π ⁻¹ᵁ U) : Set Y_K) = π_Y ⁻¹' (f_F ⁻¹ᵁ U : Set Y_F) :=
    Set.ext fun z ↦ by
      change π (f_K z) ∈ U ↔ f_F (π_Y z) ∈ U
      exact (congrArg (fun g : Y_K ⟶ X_F ↦ g z) HY.w) ▸ Iff.rfl
  rw [hpre_eq]
  exact hfUd.preimage hopen_πY

/-- **Field base change of valuative multiplier ideals in characteristic zero**: for any extension
`F ↪ K` of characteristic-zero fields, smooth integral separated variety `X_F / F`, cartesian base
change `π : X ⟶ X_F` with `X` integral, nonzero ideal sheaf `I_F` on `X_F`, and `c ≥ 0`,
`X.multiplierIdeal K (I_F.comap π) c = (X_F.multiplierIdeal F I_F c).comap π`. -/
@[megatheorem_corollary]
theorem multiplierIdeal_fieldBaseChange (F K : Type u) [Field F] [CharZero F]
    [Field K] [CharZero K] [Algebra F K]
    {X_F X : Scheme.{u}} [X_F.Over (Spec (.of F))] [IsIntegral X_F] [IsNormalScheme X_F]
    [IsNoetherian X_F] [X_F.IsSmoothVarietyOver F]
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K]
    (π : X ⟶ X_F)
    (HX : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    {I_F : X_F.IdealSheafData} (hI_F : I_F ≠ ⊥) {c : ℝ} (hc0 : 0 ≤ c) :
    X.multiplierIdeal K (I_F.comap π) c = (X_F.multiplierIdeal F I_F c).comap π := by
  classical
  have _ : Surjective (Spec.map (CommRingCat.ofHom (algebraMap F K))) :=
    surjective_specMap_field
  have _ : Surjective π := MorphismProperty.of_isPullback HX.flip inferInstance
  have _ : IsDominant π := inferInstance
  obtain ⟨Y_F, _, f_F, _, _, E_F, _, _, _, hB_F_nc', hEF_supp⟩ :=
    hironaka_logResolution F X_F I_F (dense_support_compl_of_ne_bot_of_isIntegral hI_F)
  have hY_F_int : IsIntegral Y_F := IsDesingularization.isIntegral_source f_F
  have _ : Smooth (Y_F ↘ Spec (.of F)) := hB_F_nc'.smooth_over
  have _ : IsRegular Y_F := hB_F_nc'.isRegular
  have _ : IsProper f_F := inferInstance
  have hcomp_F_over : (Y_F ↘ Spec (.of F)) = f_F ≫ (X_F ↘ Spec (.of F)) :=
    (CategoryTheory.comp_over f_F (Spec (.of F))).symm
  have _ : IsSeparated (Y_F ↘ Spec (.of F)) := by rw [hcomp_F_over]; infer_instance
  have _ : QuasiCompact (Y_F ↘ Spec (.of F)) := by rw [hcomp_F_over]; infer_instance
  have _ : LocallyOfFiniteType (Y_F ↘ Spec (.of F)) := by rw [hcomp_F_over]; infer_instance
  have _ : Scheme.IsVarietyOver F (X := Y_F) := ⟨hY_F_int⟩
  have _ : Y_F.IsSmoothVarietyOver F := ⟨⟩
  have ⟨_, _⟩ := Scheme.isNormalScheme_and_isNoetherian_of_isSmoothVarietyOver F Y_F
  have hIfF_ec : (I_F.comap f_F).IsEffectiveCartier :=
    IsPrincipalization.isEffectiveCartier_comap (I := I_F) (f := f_F)
  -- Construct `Y_K := Y_F ×_{X_F} X`
  let Y_K : Scheme.{u} := pullback f_F π
  let π_Y : Y_K ⟶ Y_F := pullback.fst f_F π
  let f_K : Y_K ⟶ X := pullback.snd f_F π
  have HY : IsPullback π_Y f_K f_F π := IsPullback.of_hasPullback f_F π
  let _ : Y_K.Over (Spec (.of K)) := ⟨f_K ≫ (X ↘ Spec (.of K))⟩
  have _ : f_K.IsOver (Spec (.of K)) := ⟨rfl⟩
  have HY_spec : IsPullback π_Y (Y_K ↘ Spec (.of K)) (Y_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
    have h1 := HY.paste_vert HX
    rwa [comp_over f_F] at h1
  have _ : Smooth (Y_K ↘ Spec (.of K)) := MorphismProperty.of_isPullback HY_spec inferInstance
  have _ : IsRegular Y_K := IsRegular.of_smooth (Y_K ↘ Spec (.of K))
  have _ : IsModification f_K := isModification_baseChange_field f_F π HX π_Y f_K HY
  have _ : IsSeparated (Y_K ↘ Spec (.of K)) := by
    change IsSeparated (f_K ≫ (X ↘ Spec (.of K)))
    exact inferInstance
  have _ : QuasiCompact (Y_K ↘ Spec (.of K)) := by
    change QuasiCompact (f_K ≫ (X ↘ Spec (.of K)))
    exact inferInstance
  have _ : LocallyOfFiniteType (Y_K ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (f_K ≫ (X ↘ Spec (.of K)))
    exact inferInstance
  have _ : IsDesingularization f_K := {}
  have _ : IsIntegral Y_K := IsDesingularization.isIntegral_source f_K
  have _ : Scheme.IsVarietyOver K (X := Y_K) := ⟨inferInstance⟩
  have _ : Y_K.IsSmoothVarietyOver K := ⟨⟩
  have ⟨_, _⟩ := Scheme.isNormalScheme_and_isNoetherian_of_isSmoothVarietyOver K Y_K
  have _ : Surjective π_Y := MorphismProperty.of_isPullback HY_spec.flip inferInstance
  have _ : IsDominant π_Y := inferInstance
  -- Compare log-resolution data on `Y_F` and `Y_K`
  let I_K := I_F.comap π
  let E_K := E_F.comap π_Y
  have hIfK_eq : I_K.comap f_K = (I_F.comap f_F).comap π_Y := by
    dsimp only [I_K]
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, HY.w]
  have hIfK_ec : (I_K.comap f_K).IsEffectiveCartier := by
    rw [hIfK_eq]
    exact hIfF_ec.comap_of_isDominant π_Y
  have hEK_supp : f_K.exceptionalLocus ⊆ (E_K.support : Set Y_K) := by
    intro y hy
    have hπy_exc : π_Y y ∈ f_F.exceptionalLocus := by
      intro hmax
      have _ : IsIso (f_F ∣_ f_F.maxIsoOpen) := f_F.isIso_morphismRestrict_maxIsoOpen
      have _ : IsIso (f_K ∣_ (π ⁻¹ᵁ f_F.maxIsoOpen)) :=
        Embedded.isIso_morphismRestrict_of_isPullback HY.flip f_F.maxIsoOpen
      have hfy : f_K y ∈ π ⁻¹ᵁ f_F.maxIsoOpen := by
        change π (f_K y) ∈ f_F.maxIsoOpen
        have hcomm : π (f_K y) = f_F (π_Y y) :=
          congrArg (fun g : Y_K ⟶ X_F ↦ g y) HY.w.symm
        rwa [hcomm]
      exact hy ((f_K.le_maxIsoOpen_iff.mpr inferInstance) hfy)
    have hmem : π_Y y ∈ (E_F.support : Set Y_F) := hEF_supp.symm ▸ hπy_exc
    change y ∈ ((E_F.comap π_Y).support : Set Y_K)
    rw [Scheme.IdealSheafData.support_comap]
    exact hmem
  have hB_K_nc : ((I_K.comap f_K) * E_K).radical.IsNormalCrossings K := by
    rw [hIfK_eq, show (I_F.comap f_F).comap π_Y * E_F.comap π_Y =
        ((I_F.comap f_F) * E_F).comap π_Y from (Scheme.IdealSheafData.comap_mul _ _ _).symm,
      radical_comap_eq_comap_radical_of_isNormalCrossings π_Y HY_spec hB_F_nc']
    exact isNormalCrossings_comap_fieldBaseChange π_Y HY_spec hB_F_nc'
  -- Compatible canonical divisors on `(X_F, Y_F)` and their pullbacks on `(X, Y_K)`
  obtain ⟨K_XF, hKXF⟩ :=
    PaperLib.AlgebraicGeometry.Divisor.exists_isCanonicalDivisor_of_smooth F (X := X_F)
  obtain ⟨K_YF, hcomp_F⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField f_F hKXF
  have hlp_XF :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      F (X := X_F) hcomp_F.1
  have hlp_YF :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      F (X := Y_F) hcomp_F.2.1
  let C_XF : Scheme.CartierDivisor X_F := hlp_XF.cartierDivisorOfIsNormalScheme
  let C_YF : Scheme.CartierDivisor Y_F := hlp_YF.cartierDivisorOfIsNormalScheme
  have hCXF_w : C_XF.toWeilDivisor = K_XF :=
    SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_XF
  have hCYF_w : C_YF.toWeilDivisor = K_YF :=
    SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_YF
  have hRC_XF : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_XF + 0) := by
    rw [add_zero]
    exact ⟨(1 : ℝ) ⊗ₜ[ℤ] C_XF, by simp [hCXF_w]⟩
  let C_XK : Scheme.CartierDivisor X := Scheme.CartierDivisor.pullback π C_XF
  let C_YK : Scheme.CartierDivisor Y_K := Scheme.CartierDivisor.pullback π_Y C_YF
  let K_XK : SchemeWeilDivisor X := C_XK.toWeilDivisor
  let K_YK : SchemeWeilDivisor Y_K := C_YK.toWeilDivisor
  have hRC_XK : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_XK + 0) := by
    rw [add_zero]
    exact ⟨(1 : ℝ) ⊗ₜ[ℤ] C_XK, by simp [K_XK]⟩
  have hcomp_K : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f_K K_XK K_YK :=
    isCompatibleCanonicalDivisor_pullback_fieldBaseChange f_F π HX π_Y f_K HY C_XF C_YF
      (by rwa [hCXF_w, hCYF_w])
  -- Apply `multiplierIdeal_eq_of_logResolution_data` on both `X_F` and `X`
  have hform_F := multiplierIdeal_eq_of_logResolution_data F f_F hEF_supp.symm.subset hB_F_nc'
    hIfF_ec hRC_XF hcomp_F hc0
  have hform_K := multiplierIdeal_eq_of_logResolution_data K f_K hEK_supp hB_K_nc
    hIfK_ec hRC_XK hcomp_K hc0
  -- Express both infima as pushforwards of effective Cartier ideal sheaves `D_F` and `D_K`
  let S_F := hIfF_ec.toCartierDivisor.toWeilDivisor.support
  let S_K := hIfK_ec.toCartierDivisor.toWeilDivisor.support
  let m_F : CodimensionOnePoint Y_F → ℕ := fun y ↦
    (⌊c * ((WeilDivisor.coeff hIfF_ec.toCartierDivisor.toWeilDivisor y).toNat : ℝ) + 1 -
      SchemeWeilDivisor.logDiscrepancy f_F K_XF 0 hRC_XF K_YF y⌋).toNat
  let m_K : CodimensionOnePoint Y_K → ℕ := fun y ↦
    (⌊c * ((WeilDivisor.coeff hIfK_ec.toCartierDivisor.toWeilDivisor y).toNat : ℝ) + 1 -
      SchemeWeilDivisor.logDiscrepancy f_K K_XK 0 hRC_XK K_YK y⌋).toNat
  let D_F : Scheme.CartierDivisor Y_F :=
    ∑ y ∈ S_F, m_F y • (primeDivisorIdeal_isEffectiveCartier y).toCartierDivisor
  let D_K : Scheme.CartierDivisor Y_K :=
    ∑ y ∈ S_K, m_K y • (primeDivisorIdeal_isEffectiveCartier y).toCartierDivisor
  have hDF_eff : D_F.IsEffective := by
    rw [Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme]
    intro z
    change (0 : ℤ) ≤ D_F.toWeilDivisor z
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    refine Finset.sum_nonneg fun y _ ↦ ?_
    rw [map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
      primeDivisorIdeal_toCartierDivisor_toWeilDivisor]
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (by
      change (0 : ℤ) ≤ WeilDivisor.coeff (WeilDivisor.ofPoint y) z
      by_cases hyz : z = y
      · subst hyz; simp [WeilDivisor.coeff_ofPoint_self]
      · simp [WeilDivisor.coeff_ofPoint_of_ne hyz])
  have hDK_eff : D_K.IsEffective := by
    rw [Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme]
    intro z
    change (0 : ℤ) ≤ D_K.toWeilDivisor z
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    refine Finset.sum_nonneg fun y _ ↦ ?_
    rw [map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
      primeDivisorIdeal_toCartierDivisor_toWeilDivisor]
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (by
      change (0 : ℤ) ≤ WeilDivisor.coeff (WeilDivisor.ofPoint y) z
      by_cases hyz : z = y
      · subst hyz; simp [WeilDivisor.coeff_ofPoint_self]
      · simp [WeilDivisor.coeff_ofPoint_of_ne hyz])
  -- Prove `CartierDivisor.pullback π_Y D_F = D_K` by comparing Weil coefficients
  have hDK_eq_pb : Scheme.CartierDivisor.pullback π_Y D_F = D_K := by
    apply Scheme.CartierDivisor.toWeilDivisorHom_injective
    rw [Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply]
    have hCIf_pb : hIfK_ec.toCartierDivisor =
        Scheme.CartierDivisor.pullback π_Y hIfF_ec.toCartierDivisor :=
      (hIfK_ec.toCartierDivisor_congr (hIfF_ec.comap_of_isDominant π_Y) hIfK_eq).trans
        (hIfF_ec.toCartierDivisor_comap_of_isDominant π_Y)
    have hCrel_pb : C_YK - Scheme.CartierDivisor.pullback f_K C_XK =
        Scheme.CartierDivisor.pullback π_Y (C_YF - Scheme.CartierDivisor.pullback f_F C_XF) := by
      rw [map_sub]
      congr 1
      change Scheme.CartierDivisor.pullback f_K (Scheme.CartierDivisor.pullback π C_XF) =
        Scheme.CartierDivisor.pullback π_Y (Scheme.CartierDivisor.pullback f_F C_XF)
      rw [← AddMonoidHom.comp_apply, ← Scheme.CartierDivisor.pullback_comp,
        ← AddMonoidHom.comp_apply, ← Scheme.CartierDivisor.pullback_comp]
      have hpb_congr : ∀ {g₁ g₂ : Y_K ⟶ X_F} [IsDominant g₁] [IsDominant g₂],
          g₁ = g₂ → Scheme.CartierDivisor.pullback g₁ C_XF =
            Scheme.CartierDivisor.pullback g₂ C_XF := by
        intro g₁ g₂ _ _ h; subst h; rfl
      exact hpb_congr HY.w.symm
    have hlogD_F : ∀ y : CodimensionOnePoint Y_F,
        SchemeWeilDivisor.logDiscrepancy f_F K_XF 0 hRC_XF K_YF y =
          1 + (WeilDivisor.coeff (C_YF - Scheme.CartierDivisor.pullback f_F C_XF).toWeilDivisor y :
            ℝ) := fun y ↦ by
      have hpb : SchemeRealWeilDivisor.pullbackRCartier f_F
          (WeilDivisor.toRealWeilDivisor K_XF + 0) hRC_XF =
          WeilDivisor.toRealWeilDivisor
            (Scheme.CartierDivisor.pullback f_F C_XF).toWeilDivisor := by
        rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f_F hRC_XF
          (C := (1 : ℝ) ⊗ₜ[ℤ] C_XF) (by simp [hCXF_w]),
          Scheme.RealCartierDivisor.pullback_tmul,
          Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
      have hw : (C_YF - Scheme.CartierDivisor.pullback f_F C_XF).toWeilDivisor =
          K_YF - (Scheme.CartierDivisor.pullback f_F C_XF).toWeilDivisor := by
        rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
          Scheme.CartierDivisor.toWeilDivisorHom_apply,
          Scheme.CartierDivisor.toWeilDivisorHom_apply, hCYF_w]
      rw [SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply, hpb, hw]
      simp only [WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.coeff_sub, Int.cast_sub]; rfl
    have hlogD_K : ∀ y : CodimensionOnePoint Y_K,
        SchemeWeilDivisor.logDiscrepancy f_K K_XK 0 hRC_XK K_YK y =
          1 + (WeilDivisor.coeff (C_YK - Scheme.CartierDivisor.pullback f_K C_XK).toWeilDivisor y :
            ℝ) := fun y ↦ by
      have hpb : SchemeRealWeilDivisor.pullbackRCartier f_K
          (WeilDivisor.toRealWeilDivisor K_XK + 0) hRC_XK =
          WeilDivisor.toRealWeilDivisor
            (Scheme.CartierDivisor.pullback f_K C_XK).toWeilDivisor := by
        rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f_K hRC_XK
          (C := (1 : ℝ) ⊗ₜ[ℤ] C_XK) (by simp [K_XK]),
          Scheme.RealCartierDivisor.pullback_tmul,
          Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
      have hw : (C_YK - Scheme.CartierDivisor.pullback f_K C_XK).toWeilDivisor =
          K_YK - (Scheme.CartierDivisor.pullback f_K C_XK).toWeilDivisor := by
        rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
          Scheme.CartierDivisor.toWeilDivisorHom_apply,
          Scheme.CartierDivisor.toWeilDivisorHom_apply]
      rw [SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply, hpb, hw]
      simp only [WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.coeff_sub, Int.cast_sub]; rfl
    have hDF_coeff : ∀ z : CodimensionOnePoint Y_F,
        WeilDivisor.coeff D_F.toWeilDivisor z = if z ∈ S_F then (m_F z : ℤ) else 0 := by
      intro z
      change D_F.toWeilDivisor z = if z ∈ S_F then (m_F z : ℤ) else 0
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum,
        show (∑ y ∈ S_F, (Scheme.CartierDivisor.toWeilDivisorHom (X := Y_F))
          (m_F y • (primeDivisorIdeal_isEffectiveCartier y).toCartierDivisor)) =
          ∑ y ∈ S_F, m_F y • WeilDivisor.ofPoint y from Finset.sum_congr rfl fun y _ ↦ by
            rw [map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
              primeDivisorIdeal_toCartierDivisor_toWeilDivisor],
        Finsupp.coe_finsetSum, Finset.sum_apply]
      have hterm : ∀ y ∈ S_F, (m_F y • WeilDivisor.ofPoint y) z =
          if y = z then (m_F z : ℤ) else 0 := fun y _ ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
        change (m_F y : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint y) z = _
        by_cases hyz : y = z
        · subst hyz; simp [WeilDivisor.coeff_ofPoint_self]
        · simp [hyz, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hyz)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hDK_coeff : ∀ z : CodimensionOnePoint Y_K,
        WeilDivisor.coeff D_K.toWeilDivisor z = if z ∈ S_K then (m_K z : ℤ) else 0 := by
      intro z
      change D_K.toWeilDivisor z = if z ∈ S_K then (m_K z : ℤ) else 0
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum,
        show (∑ y ∈ S_K, (Scheme.CartierDivisor.toWeilDivisorHom (X := Y_K))
          (m_K y • (primeDivisorIdeal_isEffectiveCartier y).toCartierDivisor)) =
          ∑ y ∈ S_K, m_K y • WeilDivisor.ofPoint y from Finset.sum_congr rfl fun y _ ↦ by
            rw [map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
              primeDivisorIdeal_toCartierDivisor_toWeilDivisor],
        Finsupp.coe_finsetSum, Finset.sum_apply]
      have hterm : ∀ y ∈ S_K, (m_K y • WeilDivisor.ofPoint y) z =
          if y = z then (m_K z : ℤ) else 0 := fun y _ ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
        change (m_K y : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint y) z = _
        by_cases hyz : y = z
        · subst hyz; simp [WeilDivisor.coeff_ofPoint_self]
        · simp [hyz, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hyz)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    ext y_K
    rw [hDK_coeff y_K]
    rcases coeff_toWeilDivisor_pullback_fieldBaseChange π_Y HY_spec D_F y_K with
      ⟨hco0, hpb0⟩ | ⟨hco1, hpb1⟩
    · rw [hpb0]
      rcases coeff_toWeilDivisor_pullback_fieldBaseChange π_Y HY_spec hIfF_ec.toCartierDivisor y_K
        with ⟨-, hIf0⟩ | ⟨hco1', -⟩
      · have hnot : y_K ∉ S_K := by
          simp only [S_K, Finsupp.mem_support_iff, not_not]
          change WeilDivisor.coeff hIfK_ec.toCartierDivisor.toWeilDivisor y_K = 0
          rw [hCIf_pb]; exact hIf0
        simp [hnot]
      · exact absurd (hco0.symm.trans hco1') (by decide)
    · rw [hpb1, hDF_coeff ⟨π_Y y_K.1, hco1⟩]
      have hIf_eq : WeilDivisor.coeff hIfK_ec.toCartierDivisor.toWeilDivisor y_K =
          WeilDivisor.coeff hIfF_ec.toCartierDivisor.toWeilDivisor ⟨π_Y y_K.1, hco1⟩ := by
        rw [hCIf_pb]
        rcases coeff_toWeilDivisor_pullback_fieldBaseChange π_Y HY_spec hIfF_ec.toCartierDivisor
          y_K with ⟨hco0', -⟩ | ⟨hco1', heq⟩
        · exact absurd (hco0'.symm.trans hco1) (by decide)
        · exact heq
      have hrel_eq :
          WeilDivisor.coeff (C_YK - Scheme.CartierDivisor.pullback f_K C_XK).toWeilDivisor y_K =
            WeilDivisor.coeff (C_YF - Scheme.CartierDivisor.pullback f_F C_XF).toWeilDivisor
              ⟨π_Y y_K.1, hco1⟩ := by
        rw [hCrel_pb]
        rcases coeff_toWeilDivisor_pullback_fieldBaseChange π_Y HY_spec
          (C_YF - Scheme.CartierDivisor.pullback f_F C_XF) y_K with
          ⟨hco0', -⟩ | ⟨hco1', heq⟩
        · exact absurd (hco0'.symm.trans hco1) (by decide)
        · exact heq
      have hmem_iff :
          y_K ∈ S_K ↔ (⟨π_Y y_K.1, hco1⟩ : CodimensionOnePoint Y_F) ∈ S_F := by
        simp only [S_K, S_F, Finsupp.mem_support_iff]
        change WeilDivisor.coeff hIfK_ec.toCartierDivisor.toWeilDivisor y_K ≠ 0 ↔ _
        rw [hIf_eq]; rfl
      have hm_eq : m_K y_K = m_F ⟨π_Y y_K.1, hco1⟩ := by
        simp only [m_K, m_F, hIf_eq, hlogD_K, hlogD_F, hrel_eq]
      by_cases hmem : (⟨π_Y y_K.1, hco1⟩ : CodimensionOnePoint Y_F) ∈ S_F
      · simp [hmem, hmem_iff.mpr hmem, hm_eq]
      · simp [hmem, show y_K ∉ S_K from fun h ↦ hmem (hmem_iff.mp h)]
  have hDK_ideal : hDK_eff.idealSheaf = hDF_eff.idealSheaf.comap π_Y := by
    have hcongr := hDK_eff.idealSheaf_congr (hDF_eff.pullback π_Y) hDK_eq_pb.symm
    rwa [hDF_eff.idealSheaf_pullback π_Y] at hcongr
  rw [hform_K, hform_F, ← map_iInf_idealSheaf f_K, ← map_iInf_idealSheaf f_F,
    iInf_primeDivisorIdeal_pow_eq_idealSheaf S_K m_K,
    iInf_primeDivisorIdeal_pow_eq_idealSheaf S_F m_F, hDK_ideal]
  exact idealSheaf_map_comap_baseChange π HX f_F π_Y f_K HY hDF_eff.idealSheaf

end MultiplierFieldBaseChange

/-! ### 5. Descent of Integral Models to the Fraction Field of `A` -/

section ModelTransfer

private lemma smooth_ringHom_of_tensor_field {F K R S : Type u} [Field F] [Field K]
    [Algebra F K] [CommRing R] [CommRing S] [Algebra F R] [Algebra K S]
    (e : K ⊗[F] R ≃+* S) (he_K : ∀ k : K, e (k ⊗ₜ[F] 1) = algebraMap K S k)
    (hS : (algebraMap K S).Smooth) : (algebraMap F R).Smooth := by
  have hsm_S : Algebra.Smooth K S := (RingHom.smooth_algebraMap (R := K) (S := S)).mp hS
  let e_alg : K ⊗[F] R ≃ₐ[K] S := AlgEquiv.ofRingEquiv (f := e) he_K
  have hsm_ten : Algebra.Smooth K (K ⊗[F] R) := Algebra.Smooth.of_equiv e_alg.symm
  have hsm_F : Algebra.Smooth F R := smooth_of_tensor_field F K R hsm_ten
  exact (RingHom.smooth_algebraMap (R := F) (S := R)).mpr hsm_F

private lemma ringChar_eq_of_ringHom {F₁ F₂ : Type u} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) : ringChar F₁ = ringChar F₂ := by
  let _ : Algebra F₁ F₂ := φ.toAlgebra
  exact ringChar.eq_iff.mpr ((Algebra.charP_iff F₁ F₂ (ringChar F₂)).mpr (ringChar.charP F₂))

/-- **Integral model descent to the fraction field of `A`**: given a smooth integral model
`(X, M, I, I_A)` over a finitely generated `ℤ`-subalgebra `A ⊆ K` with `[CharZero K]`, descend it
to a smooth integral model `(X_F, M_F, I_F, I_AF)` over a finitely generated `ℤ`-subalgebra
`A_F ⊆ F` with `IsFractionRing A_F F` and ring isomorphism `eA : A ≃+* A_F`, preserving both
multiplier-ideal non-equality and generic-reduction non-equality at corresponding closed points of
`Spec A` and `Spec A_F`. -/
@[megatheorem_corollary]
theorem exists_fractionRing_model_transfer (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [X.IsSmoothVarietyOver K]
    (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ (F : Type u) (_ : Field F) (_ : CharZero F) (A_F : Subalgebra ℤ F) (eA : A ≃+* A_F)
      (_ : A_F.FG) (_ : IsFractionRing A_F F)
      (X_F : Scheme.{u}) (_ : X_F.Over (Spec (.of F)))
      (_ : IsIntegral X_F) (_ : IsNormalScheme X_F) (_ : IsNoetherian X_F)
      (_ : X_F.IsSmoothVarietyOver F)
      (M_F : X_F.ModelOver F A_F) (I_F : X_F.IdealSheafData) (_ : I_F ≠ ⊥)
      (I_AF : M_F.model.IdealSheafData) (_ : M_F.IsIdealModel I_F I_AF),
      let eSpec : Spec (.of A) ⟶ Spec (.of A_F) := Spec.map (CommRingCat.ofHom eA.symm.toRingHom)
      (∀ t : Spec (.of A),
        (IsClosed ({t} : Set (Spec (.of A))) →
          IsClosed ({eSpec t} : Set (Spec (.of A_F)))) ∧
        (∀ a_F : A_F, t ∈ PrimeSpectrum.basicOpen (eA.symm a_F) →
          eSpec t ∈ PrimeSpectrum.basicOpen a_F) ∧
        Scheme.specResidueChar t = Scheme.specResidueChar (eSpec t)) ∧
      (∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
        X.multiplierIdeal K I α ≠ X.multiplierIdeal K I β →
          X_F.multiplierIdeal F I_F α ≠ X_F.multiplierIdeal F I_F β) ∧
      (∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ (t : Spec (.of A)),
        M_F.genericReduction (X_F.multiplierIdeal F I_F α) (eSpec t) ≠
          M_F.genericReduction (X_F.multiplierIdeal F I_F β) (eSpec t) →
            M.genericReduction (X.multiplierIdeal K I α) t ≠
              M.genericReduction (X.multiplierIdeal K I β) t) := by
  classical
  let F_sub : Subfield K := Subfield.closure (A : Set K)
  let F : Type u := ↥F_sub
  let _ : Algebra F K := F_sub.subtype.toAlgebra
  have _ : CharZero F :=
    ⟨fun m n h ↦ Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val h)⟩
  let A_F : Subalgebra ℤ F :=
    { carrier := {x : F | x.1 ∈ A}
      mul_mem' := fun hx hy ↦ A.mul_mem hx hy
      one_mem' := A.one_mem
      add_mem' := fun hx hy ↦ A.add_mem hx hy
      zero_mem' := A.zero_mem
      algebraMap_mem' := fun z ↦ by
        change F_sub.subtype (algebraMap ℤ F z) ∈ A
        rw [eq_intCast, map_intCast]
        exact intCast_mem A z }
  let eA : A ≃+* A_F :=
    { toFun := fun a ↦ ⟨⟨a.1, Subfield.subset_closure a.2⟩, a.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eSpec : Spec (.of A) ⟶ Spec (.of A_F) := Spec.map (CommRingCat.ofHom eA.symm.toRingHom)
  have hAF_fg : A_F.FG := by
    obtain ⟨s, hs⟩ := hA
    let sF : Finset F := s.attach.image fun x ↦
      ⟨x.1, Subfield.subset_closure (by rw [← hs]; exact Algebra.subset_adjoin x.2)⟩
    refine ⟨sF, le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      rintro y hy
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp hy
      change x ∈ A
      rw [← hs]
      exact Algebra.subset_adjoin hx
    · intro y hy
      have hy' : y.1 ∈ Algebra.adjoin ℤ (s : Set K) := hs.symm ▸ hy
      have hmem : ∀ z : K, z ∈ Algebra.adjoin ℤ (s : Set K) →
          ∀ hz : z ∈ F_sub, (⟨z, hz⟩ : F) ∈ Algebra.adjoin ℤ (sF : Set F) := by
        intro z hz
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
        · intro x hx hxf
          exact Algebra.subset_adjoin (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
        · intro n hnf
          have hsub : (⟨algebraMap ℤ K n, hnf⟩ : F) = algebraMap ℤ F n := by
            apply Subtype.ext
            change (n : K) = F_sub.subtype (n : F)
            exact (map_intCast F_sub.subtype n).symm
          rw [hsub]
          exact Subalgebra.algebraMap_mem _ n
        · intro a b ha hb iha ihb hab
          have ha' : a ∈ F_sub := Subfield.subset_closure (hs.symm ▸ ha)
          have hb' : b ∈ F_sub := Subfield.subset_closure (hs.symm ▸ hb)
          exact Subalgebra.add_mem _ (iha ha') (ihb hb')
        · intro a b ha hb iha ihb hab
          have ha' : a ∈ F_sub := Subfield.subset_closure (hs.symm ▸ ha)
          have hb' : b ∈ F_sub := Subfield.subset_closure (hs.symm ▸ hb)
          exact Subalgebra.mul_mem _ (iha ha') (ihb hb')
      exact hmem y.1 hy' y.2
  have hAF_frac : IsFractionRing A_F F := by
    refine
      { map_units := fun d ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
          nonZeroDivisors.ne_zero d.2 (Subtype.ext h0)
        surj := fun x ↦ ?_
        exists_of_eq := fun {a b} hab ↦ ⟨1, by simp [Subtype.ext hab]⟩ }
    let S_frac : Subfield K :=
      { carrier := {z : K | ∃ a d : A, d ≠ 0 ∧ z * d.1 = a.1}
        mul_mem' := by
          rintro u v ⟨a, d, hd, hu⟩ ⟨b, e, he, hv⟩
          refine ⟨a * b, d * e, mul_ne_zero hd he, ?_⟩
          change (u * v) * (d.1 * e.1) = a.1 * b.1
          calc (u * v) * (d.1 * e.1) = (u * d.1) * (v * e.1) := by ring
            _ = a.1 * b.1 := by rw [hu, hv]
        one_mem' := ⟨1, 1, one_ne_zero, one_mul 1⟩
        add_mem' := by
          rintro u v ⟨a, d, hd, hu⟩ ⟨b, e, he, hv⟩
          refine ⟨a * e + b * d, d * e, mul_ne_zero hd he, ?_⟩
          change (u + v) * (d.1 * e.1) = a.1 * e.1 + b.1 * d.1
          calc (u + v) * (d.1 * e.1) = u * d.1 * e.1 + v * e.1 * d.1 := by ring
            _ = a.1 * e.1 + b.1 * d.1 := by rw [hu, hv]
        zero_mem' := ⟨0, 1, one_ne_zero, zero_mul 1⟩
        neg_mem' := by
          rintro u ⟨a, d, hd, hu⟩
          refine ⟨-a, d, hd, ?_⟩
          change (-u) * d.1 = -a.1
          rw [neg_mul, hu]
        inv_mem' := by
          rintro u ⟨a, d, hd, hu⟩
          by_cases ha0 : a = 0
          · have hu0 : u = 0 := by
              have hd' : (d : K) ≠ 0 := fun h ↦ hd (Subtype.ext h)
              have : u * d.1 = 0 := by simpa [ha0] using hu
              exact (mul_eq_zero.mp this).resolve_right hd'
            refine ⟨0, 1, one_ne_zero, by simp [hu0]⟩
          · refine ⟨d, a, ha0, ?_⟩
            have ha' : (a : K) ≠ 0 := fun h ↦ ha0 (Subtype.ext h)
            have hu0 : u ≠ 0 := fun h ↦ ha' (by simpa [h] using hu.symm)
            calc u⁻¹ * a.1 = u⁻¹ * (u * d.1) := by rw [hu]
              _ = d.1 := inv_mul_cancel_left₀ hu0 d.1 }
    have hle : F_sub ≤ S_frac := Subfield.closure_le.mpr fun a ha ↦
      ⟨⟨a, ha⟩, 1, one_ne_zero, mul_one a⟩
    obtain ⟨a, d, hd0, hzd⟩ := hle x.2
    refine ⟨⟨eA a, ⟨eA d, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
      hd0 (eA.injective (h0.trans (map_zero _).symm))⟩⟩, Subtype.ext hzd⟩
  have _ : IsIso eSpec := by
    change IsIso (Spec.map eA.symm.toCommRingCatIso.hom)
    infer_instance
  let proj_F : M.model ⟶ Spec (.of A_F) := M.proj ≫ eSpec
  let X_F : Scheme.{u} :=
    pullback proj_F (Spec.map (CommRingCat.ofHom (algebraMap A_F F)))
  let _ : X_F.Over (Spec (.of F)) := ⟨pullback.snd _ _⟩
  let M_F : X_F.ModelOver F A_F :=
    { model := M.model
      proj := proj_F
      locallyOfFiniteType := inferInstance
      quasiCompact := inferInstance
      genericIso := Iso.refl X_F
      genericIso_over := by rw [Iso.refl_hom, Category.id_comp]; rfl }
  -- Construct the base-change morphism `π : X ⟶ X_F` and its pullback square
  have hspec_comm :
      Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ eSpec =
        Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A_F F)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have hlift_w : M.toModel ≫ proj_F =
      ((X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap F K))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A_F F)) := by
    rw [Category.assoc, ← hspec_comm, ← Category.assoc, M.isPullback_toModel.w, Category.assoc]
  let π : X ⟶ X_F := pullback.lift M.toModel
    ((X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap F K))) hlift_w
  have hπ_toModel : π ≫ M_F.toModel = M.toModel := by
    simp [M_F, Scheme.ModelOver.toModel, π]
  have HX : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
    have hbig : IsPullback M.toModel (X ↘ Spec (.of K)) proj_F
        (Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A_F F))) := by
      rw [← hspec_comm]
      exact M.isPullback_toModel.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso eSpec)
        (by simp) (by simp) (by simp [proj_F]) (by simp)
    have hright : IsPullback M_F.toModel (X_F ↘ Spec (.of F)) proj_F
        (Spec.map (CommRingCat.ofHom (algebraMap A_F F))) := M_F.isPullback_toModel
    have hπ_fst : π ≫ M_F.toModel = M.toModel := hπ_toModel
    have hπ_snd : π ≫ (X_F ↘ Spec (.of F)) =
        (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap F K)) :=
      pullback.lift_snd _ _ _
    exact IsPullback.of_right (by simpa only [hπ_fst] using hbig) hπ_snd hright
  -- Establish all geometric properties of `X_F / F` by descent along `Spec K ⟶ Spec F`
  have _ : Surjective (Spec.map (CommRingCat.ofHom (algebraMap F K))) :=
    surjective_specMap_field
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField F) (algebraMap F K)
  have _ : Surjective π := MorphismProperty.of_isPullback HX.flip inferInstance
  have _ : QuasiCompact (X_F ↘ Spec (.of F)) :=
    MorphismProperty.of_isPullback M_F.isPullback_toModel inferInstance
  have _ : LocallyOfFiniteType (X_F ↘ Spec (.of F)) :=
    MorphismProperty.of_isPullback M_F.isPullback_toModel inferInstance
  have _ : Smooth (X_F ↘ Spec (.of F)) := by
    refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth)
      (fun U : X_F.affineOpens ↦ U) (iSup_affineOpens_eq_top X_F) fun U ↦ ?_
    have _ : IsAffineHom π := MorphismProperty.of_isPullback HX.flip inferInstance
    have hpre_aff : IsAffineOpen (π ⁻¹ᵁ U.1) := IsAffineHom.isAffine_preimage U.1 U.2
    let φF : F →+* Γ(X_F, U.1) :=
      ((Scheme.ΓSpecIso (.of F)).inv ≫ (X_F ↘ Spec (.of F)).appLE ⊤ U.1 le_top).hom
    let φK : K →+* Γ(X, π ⁻¹ᵁ U.1) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫
        (X ↘ Spec (.of K)).appLE ⊤ (π ⁻¹ᵁ U.1) le_top).hom
    obtain ⟨e, -, he_K⟩ := pullbackAffineOpenTensorEquiv₂ HX U
    have hsm_X_app : ((X ↘ Spec (.of K)).appLE ⊤ (π ⁻¹ᵁ U.1) le_top).hom.Smooth :=
      HasRingHomProperty.appLE (P := @Smooth) (X ↘ Spec (.of K)) inferInstance
        ⟨⊤, isAffineOpen_top (Spec (.of K))⟩ ⟨π ⁻¹ᵁ U.1, hpre_aff⟩ le_top
    have hsm_φK : φK.Smooth := RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective
        (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.bijective)
      hsm_X_app
    have hsm_φF : φF.Smooth :=
      @smooth_ringHom_of_tensor_field F K Γ(X_F, U.1) Γ(X, π ⁻¹ᵁ U.1)
        _ _ _ _ _ φF.toAlgebra φK.toAlgebra e he_K hsm_φK
    change ((X_F ↘ Spec (.of F)).appLE ⊤ U.1 le_top).hom.Smooth
    have heq : ((X_F ↘ Spec (.of F)).appLE ⊤ U.1 le_top).hom =
        φF.comp (Scheme.ΓSpecIso (.of F)).hom.hom := by
      ext z
      change _ = ((X_F ↘ Spec (.of F)).appLE ⊤ U.1 le_top).hom
        ((Scheme.ΓSpecIso (.of F)).inv ((Scheme.ΓSpecIso (.of F)).hom z))
      rw [Iso.hom_inv_id_apply]
    rw [heq]
    exact RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective
        (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv.bijective)
      hsm_φF
  have _ : IsSeparated (X_F ↘ Spec (.of F)) := by
    have hsep_pb : IsSeparated (pullback.snd (X_F ↘ Spec (.of F))
        (Spec.map (CommRingCat.ofHom (algebraMap F K)))) := by
      have h2 : pullback.snd (X_F ↘ Spec (.of F))
          (Spec.map (CommRingCat.ofHom (algebraMap F K))) =
          HX.isoPullback.inv ≫ (X ↘ Spec (.of K)) :=
        (Iso.eq_inv_comp _).mpr HX.isoPullback_hom_snd
      rw [h2]; exact inferInstance
    exact (AlgebraicGeometry.isSeparated_pullback_snd_iff_of_fpqc (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))).mp hsep_pb
  have _ : IsRegular X_F := IsRegular.of_smooth (X_F ↘ Spec (.of F))
  have _ : IsReduced X_F := inferInstance
  have _ : IrreducibleSpace X_F := (irreducibleSpace_def X_F).mpr <| by
    change IsIrreducible (Set.univ : Set X_F)
    rw [← π.surjective.range_eq, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ X).image π.base π.continuous.continuousOn
  have _ : IsIntegral X_F := isIntegral_of_irreducibleSpace_of_isReduced X_F
  have _ : Scheme.IsVarietyOver F (X := X_F) := ⟨inferInstance⟩
  have _ : X_F.IsSmoothVarietyOver F := ⟨⟩
  have ⟨_, _⟩ := Scheme.isNormalScheme_and_isNoetherian_of_isSmoothVarietyOver F X_F
  -- Ideal sheaf `I_F` on `X_F`
  let I_F : X_F.IdealSheafData := I_A.comap M_F.toModel
  have hIF_comap : I_F.comap π = I := by
    dsimp only [I_F]
    rw [← Scheme.IdealSheafData.comap_comp, hπ_toModel]
    exact hmod
  have hIF_ne : I_F ≠ ⊥ := fun h0 ↦
    hI_bot (by rw [← hIF_comap, h0, Scheme.IdealSheafData.comap_bot])
  -- Point-level and fiber-level transfer
  have hpt : ∀ t : Spec (.of A),
      (IsClosed ({t} : Set (Spec (.of A))) →
        IsClosed ({eSpec t} : Set (Spec (.of A_F)))) ∧
      (∀ a_F : A_F, t ∈ PrimeSpectrum.basicOpen (eA.symm a_F) →
        eSpec t ∈ PrimeSpectrum.basicOpen a_F) ∧
      Scheme.specResidueChar t = Scheme.specResidueChar (eSpec t) := fun t ↦ by
    refine ⟨fun ht ↦ ?_, fun a_F hta ↦ ?_, ?_⟩
    · have himg : eSpec.homeomorph '' ({t} : Set (Spec (.of A))) = {eSpec t} :=
        Set.image_singleton
      rw [← himg]
      exact eSpec.homeomorph.isClosedMap _ ht
    · change eA.symm a_F ∉ t.asIdeal
      exact hta
    · simp only [Scheme.specResidueChar_def]
      exact (ringChar_eq_of_ringHom (eSpec.residueFieldMap t).hom).symm
  have hmult : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      X.multiplierIdeal K I α ≠ X.multiplierIdeal K I β →
        X_F.multiplierIdeal F I_F α ≠ X_F.multiplierIdeal F I_F β := by
    intro α β hα hβ hne heq
    apply hne
    rw [← hIF_comap, multiplierIdeal_fieldBaseChange F K π HX hIF_ne hα,
      multiplierIdeal_fieldBaseChange F K π HX hIF_ne hβ, heq]
  have hgen : ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ (t : Spec (.of A)),
      M_F.genericReduction (X_F.multiplierIdeal F I_F α) (eSpec t) ≠
        M_F.genericReduction (X_F.multiplierIdeal F I_F β) (eSpec t) →
          M.genericReduction (X.multiplierIdeal K I α) t ≠
            M.genericReduction (X.multiplierIdeal K I β) t := fun α β hα hβ t hne heq ↦ by
    have _ : IsIso (eSpec.residueFieldMap t) := inferInstance
    have _ : IsIso (Spec.map (eSpec.residueFieldMap t)) := inferInstance
    have hpb_M : IsPullback (M.proj.fiberι t) (M.proj.fiberToSpecResidueField t) M.proj
        ((Spec (.of A)).fromSpecResidueField t) :=
      IsPullback.of_hasPullback M.proj ((Spec (.of A)).fromSpecResidueField t)
    have hpb_t : IsPullback (M.proj.fiberι t)
        (M.proj.fiberToSpecResidueField t ≫ Spec.map (eSpec.residueFieldMap t))
        M_F.proj ((Spec (.of A_F)).fromSpecResidueField (eSpec t)) := by
      refine hpb_M.of_iso (Iso.refl _) (Iso.refl _)
        (asIso (Spec.map (eSpec.residueFieldMap t))) (asIso eSpec)
        (by simp) (by simp) (by simp [M_F, proj_F]) ?_
      simp [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    have hpb_MF : IsPullback (M_F.proj.fiberι (eSpec t))
        (M_F.proj.fiberToSpecResidueField (eSpec t))
        M_F.proj ((Spec (.of A_F)).fromSpecResidueField (eSpec t)) :=
      IsPullback.of_hasPullback M_F.proj ((Spec (.of A_F)).fromSpecResidueField (eSpec t))
    let e_t : M.fiber t ≅ M_F.fiber (eSpec t) := hpb_t.isoIsPullback _ _ hpb_MF
    have het_fac : e_t.hom ≫ M_F.proj.fiberι (eSpec t) = M.proj.fiberι t :=
      hpb_t.isoIsPullback_hom_fst _ _ hpb_MF
    have hred_eq : ∀ c : ℝ, 0 ≤ c →
        M.genericReduction (X.multiplierIdeal K I c) t =
          (M_F.genericReduction (X_F.multiplierIdeal F I_F c) (eSpec t)).comap e_t.hom :=
      fun c hc ↦ by
      rw [Scheme.ModelOver.genericReduction_def, Scheme.ModelOver.genericReduction_def,
        ← hIF_comap, multiplierIdeal_fieldBaseChange F K π HX hIF_ne hc,
        ← hπ_toModel, Scheme.IdealSheafData.map_comp,
        idealSheaf_map_comap_fieldBaseChange π HX _,
        ← het_fac, Scheme.IdealSheafData.comap_comp]
    apply hne
    have hcomap_eq :
        (M_F.genericReduction (X_F.multiplierIdeal F I_F α) (eSpec t)).comap e_t.hom =
          (M_F.genericReduction (X_F.multiplierIdeal F I_F β) (eSpec t)).comap e_t.hom := by
      rw [← hred_eq α hα, ← hred_eq β hβ, heq]
    have hcancel := congrArg (fun J ↦ J.comap e_t.inv) hcomap_eq
    simpa only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id] using hcancel
  exact ⟨F, inferInstance, inferInstance, A_F, eA, hAF_fg, hAF_frac, X_F, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, M_F, I_F, hIF_ne, I_A, rfl,
    hpt, hmult, hgen⟩

end ModelTransfer

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities

