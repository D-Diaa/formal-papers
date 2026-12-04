/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeAlgebraCutout
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateDifferentialPullback

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeAlgebraCutout
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCorrBridge

/-!
# Unconditional Castelnuovo Hecke Cutout and Weight-Two Non-Degeneracy Assembly

This module bridges the unconditional rational Hecke algebra cutout of `HeckeAlgebraCutout`
into the Castelnuovo correspondence semisimplicity and Tate differential pullback framework under
standard Lean axioms:

1. **Unconditional `hGal`-free Castelnuovo cutout**
   (`mem_castelnuovo_primeToLevelEllHeckeAlgebraRat_iff`,
   `heckeEll_mem_castelnuovo_primeToLevelEllHeckeAlgebraRat`,
   `exists_idempotent_and_heckeEll_cutout_unconditional`): identifies the two constructions of the
   prime-to-`M ℓ` rational Hecke algebra on `S₂(Γ₁(M))`, transfers `T_ℓ ∈ 𝕋'ℚ(M, 2)` and the
   primitive idempotent `e_f ∈ 𝕋'ℚ(M, 2)` unconditionally without any external Galois-conjugacy
   hypothesis, and establishes discriminant annihilation `e_f * (A_ℓ² - 4 ⟨ℓ⟩ ℓ) = 0` whenever
   `a_ℓ(f)² = 4 χ_f(ℓ) ℓ`.
2. **Unconditional Frobenius scalarization and weight-two Coleman–Edixhoven assembly**
   (`corrZeroToEnd_verschiebungCorr_eq_relVerschiebungEnd`,
   `modCurve_degenerate_frobenius_power_unconditional`,
   `modCurve_degenerate_frobenius_power_of_hecke_spans_unconditional`,
   `coleman_edixhoven_weight_two_of_rosati_and_pullback`,
   `coleman_edixhoven_weight_two_of_hecke_spans_and_pullback`): identifies the correspondence
   Verschiebung endomorphism with `relVerschiebungEnd`, proves the unconditional degenerate
   Frobenius power identities on `CorrZero` over `ModCurveFunctionField (auxLevel N ℓ) ℓ`, and
   wires them directly into
   `TateDifferentialPullback.coleman_edixhoven_weight_two_of_castelnuovo_corrZero`.

## References

* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of the
  Mathematical Society of Japan **11**, Princeton Univ. Press (1971), Ch. 3 and Ch. 7.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), §5.8 and §6.5.
-/

public section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup HeckeRing.GL2
open Matrix.SpecialLinearGroup ModularForm
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open PowerSeries TauCeti TauCeti.AlgebraicGeometry UpperHalfPlane
open scoped MatrixGroups ModularForm NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoHeckeCutout

/-! ### 1. Unconditional Prime-to-`M ℓ` Rational Hecke Cutout Bridge -/

section UnconditionalCutout

/-- The two constructions of the prime-to-`M ℓ` rational Hecke algebra on `S₂(Γ₁(M))` in
`HeckeAlgebraCutout` and `CastelnuovoSemisimplicity` have identical underlying sets of
`ℂ`-endomorphisms. -/
theorem mem_castelnuovo_primeToLevelEllHeckeAlgebraRat_iff (M ℓ : ℕ) [NeZero M]
    (T : Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) :
    T ∈ HeckeAlgebraCutout.primeToLevelEllHeckeAlgebraRat M ℓ ↔
      T ∈ CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ := by
  constructor
  · intro hT
    induction hT using Algebra.adjoin_induction with
    | mem g hg =>
      refine primeToLevelEllHeckeAlgebraInt_le_rat M ℓ ?_
      rcases hg with ⟨⟨q, hq, hqMℓ⟩, rfl⟩ | ⟨u, rfl⟩
      · exact heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ
      · exact diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u
    | algebraMap r =>
      exact (CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ).algebraMap_mem r
    | add x y _ _ ihx ihy =>
      exact (CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ).add_mem ihx ihy
    | mul x y _ _ ihx ihy =>
      exact (CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ).mul_mem ihx ihy
  · intro hT
    have hint_le : ∀ S ∈ primeToLevelEllHeckeAlgebraInt M ℓ,
        S ∈ HeckeAlgebraCutout.primeToLevelEllHeckeAlgebraRat M ℓ := by
      intro S hS
      induction hS using Algebra.adjoin_induction with
      | mem g hg =>
        rcases hg with ⟨⟨q, hq, hqMℓ⟩, rfl⟩ | ⟨u, rfl⟩
        · exact Algebra.subset_adjoin (Or.inl ⟨⟨q, hq, hqMℓ⟩, rfl⟩)
        · exact HeckeAlgebraCutout.diamondOpCusp_mem_primeToLevelEllHeckeAlgebraRat M ℓ u
      | algebraMap z =>
        have hz : algebraMap ℤ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) z =
            algebraMap ℚ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)) (z : ℚ) := by
          ext f : 1
          change z • f = ((z : ℚ) : ℂ) • f
          rw [Rat.cast_intCast, Int.cast_smul_eq_zsmul]
        rw [hz]
        exact (HeckeAlgebraCutout.primeToLevelEllHeckeAlgebraRat M ℓ).algebraMap_mem (z : ℚ)
      | add x y _ _ ihx ihy =>
        exact (HeckeAlgebraCutout.primeToLevelEllHeckeAlgebraRat M ℓ).add_mem ihx ihy
      | mul x y _ _ ihx ihy =>
        exact (HeckeAlgebraCutout.primeToLevelEllHeckeAlgebraRat M ℓ).mul_mem ihx ihy
    induction hT using Algebra.adjoin_induction with
    | mem S hS => exact hint_le S hS
    | algebraMap r =>
      exact (HeckeAlgebraCutout.primeToLevelEllHeckeAlgebraRat M ℓ).algebraMap_mem r
    | add x y _ _ ihx ihy =>
      exact (HeckeAlgebraCutout.primeToLevelEllHeckeAlgebraRat M ℓ).add_mem ihx ihy
    | mul x y _ _ ihx ihy =>
      exact (HeckeAlgebraCutout.primeToLevelEllHeckeAlgebraRat M ℓ).mul_mem ihx ihy

/-- Unconditional membership of `T_ℓ` in `CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat`.
-/
theorem heckeEll_mem_castelnuovo_primeToLevelEllHeckeAlgebraRat (M ℓ : ℕ) [NeZero M]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    @heckeTCuspNat M _ 2 ℓ ⟨hℓ.ne_zero⟩ ∈
      CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ :=
  (mem_castelnuovo_primeToLevelEllHeckeAlgebraRat_iff M ℓ _).mp
    (HeckeAlgebraCutout.heckeEll_mem_primeToLevelEllHeckeAlgebraRat M ℓ hℓ hℓM)

/-- **Unconditional `hGal`-Free Castelnuovo Hecke Cutout**: for any weight-`2` cuspidal newform
`f` of level `N ∣ M` and prime `ℓ ∤ M`, there exist `e_f, A_ℓ` in
`CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ` such that `e_f` is an idempotent
fixing `oldspaceEigenform f hNM` and annihilating its Hecke kernel, `e_f * T_ℓ = e_f * A_ℓ`, and
whenever `a_ℓ(f)² = 4 χ_f(ℓ) ℓ` we have `e_f * (A_ℓ² - 4 ⟨ℓ⟩ ℓ) = 0`. -/
theorem exists_idempotent_and_heckeEll_cutout_unconditional {N M ℓ : ℕ} [NeZero N] [NeZero M]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (f : Newform N 2) (hNM : N ∣ M) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ∃ e_f A_ℓ : CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ,
      e_f * e_f = e_f ∧
      e_f.1 (oldspaceEigenform f hNM) = oldspaceEigenform f hNM ∧
      (∀ x : CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ,
        x.1 (oldspaceEigenform f hNM) = 0 → e_f * x = 0) ∧
      e_f.1 * heckeTCuspNat 2 ℓ = e_f.1 * A_ℓ.1 ∧
      ((qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
        4 * (f.χ (ZMod.unitOfCoprime ℓ
          ((hℓ.coprime_iff_not_dvd.mpr hℓM).coprime_dvd_right hNM)) : ℂ) * (ℓ : ℂ) →
        e_f * (A_ℓ ^ 2 - 4 * diamondEllRat M ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM) *
          (ℓ : CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ)) = 0) := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨e_f, he_idem, he_fix, he_ann⟩ := exists_oldspace_idempotent_rat ℓ f hNM
  let A_ℓ : CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ :=
    ⟨heckeTCuspNat 2 ℓ, heckeEll_mem_castelnuovo_primeToLevelEllHeckeAlgebraRat M ℓ hℓ hℓM⟩
  have hcut : e_f.1 * heckeTCuspNat 2 ℓ = e_f.1 * A_ℓ.1 := rfl
  refine ⟨e_f, A_ℓ, he_idem, he_fix, he_ann, hcut, fun hdeg ↦ ?_⟩
  exact idempotent_mul_discriminant_eq_zero hℓ hℓM f hNM e_f A_ℓ he_fix he_ann hcut hdeg

/-- Direct transfer of `HeckeAlgebraCutout.exists_idempotent_mul_discriminant_eq_zero` into
`CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ`. -/
theorem exists_idempotent_mul_discriminant_eq_zero_castelnuovo {N M ℓ : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (f : Newform N 2)
    (hdisc : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.coprime_iff_not_dvd.mpr hℓM).coprime_dvd_right hNM)) : ℂ) * (ℓ : ℂ)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let A_ℓ : CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ :=
      ⟨heckeTCuspNat 2 ℓ, heckeEll_mem_castelnuovo_primeToLevelEllHeckeAlgebraRat M ℓ hℓ hℓM⟩
    ∃ e_f : CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ,
      e_f * e_f = e_f ∧
      e_f.1 (oldspaceEigenform f hNM) = oldspaceEigenform f hNM ∧
      e_f * (A_ℓ ^ 2 - 4 * diamondEllRat M ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM) *
        (ℓ : CastelnuovoSemisimplicity.primeToLevelEllHeckeAlgebraRat M ℓ)) = 0 := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨e, he_mem, he_idem, he_fix, he_disc⟩ :=
    HeckeAlgebraCutout.exists_idempotent_mul_discriminant_eq_zero hNM hℓ hℓM f hdisc
  refine ⟨⟨e, (mem_castelnuovo_primeToLevelEllHeckeAlgebraRat_iff M ℓ e).mp he_mem⟩,
    Subtype.ext he_idem, ?_, ?_⟩
  · have hfold : oldspaceEigenform f hNM =
        _root_.CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM) f.toCuspForm := by
      change TauCeti.CuspForm.levelRaise 1
        (Gamma1_map_le_conjAct_scaleGL_of_dvd (by simpa only [one_mul] using hNM)) f.toCuspForm = _
      exact _root_.CuspForm.levelRaise_one _ f.toCuspForm
    rw [hfold]
    exact he_fix
  · apply Subtype.ext
    exact he_disc

end UnconditionalCutout

/-! ### 2. Verschiebung Identification and Unconditional Degenerate Frobenius Scalarization -/

section UnconditionalScalarization

private theorem geomRelFrobeniusAlgHom_eq_relFrobAlgHom {ℓ : ℕ} [Fact ℓ.Prime] {F : Type*}
    [Field F] [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (hex : IsIntegrallyClosedIn (ZMod ℓ) F) :
    geomRelFrobeniusAlgHom hF hex = relFrobAlgHom hF hex := by
  let j := RingEquiv.ofBijective
    (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  ext z
  obtain ⟨t, rfl⟩ := j.surjective z
  refine TensorProduct.inductionOn t (fun a c ↦ ?_)
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
  have h1 : geomRelFrobeniusAlgHom hF hex (j (a ⊗ₜ[ZMod ℓ] c)) =
      j ((a ^ ℓ) ⊗ₜ[ZMod ℓ] c) := by
    change j ((Algebra.TensorProduct.map (zmodFrobeniusAlgHom (ℓ := ℓ) (F := F))
      (AlgHom.id (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)))) (j.symm (j (a ⊗ₜ[ZMod ℓ] c)))) = _
    rw [RingEquiv.symm_apply_apply]; rfl
  exact h1.trans (relFrobAlgHom_algebraMap hF hex a c).symm

/-- Unconditional identification of `corrZeroToEnd hF hex (verschiebungCorr hF hex)` with
`ModularCorrBridge.relVerschiebungEnd hF hex` on `GeomPicZero hF hex`. -/
theorem corrZeroToEnd_verschiebungCorr_eq_relVerschiebungEnd {ℓ : ℕ} [Fact ℓ.Prime] {F : Type*}
    [Field F] [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (hex : IsIntegrallyClosedIn (ZMod ℓ) F) :
    corrZeroToEnd hF hex (verschiebungCorr hF hex) = relVerschiebungEnd hF hex := by
  let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
  let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
    (GeomFunctionField (ZMod ℓ) F hF hex)
  let hFbar := isFunctionField_geomFunctionField hF hex
  have h1 : corrZeroToEnd hF hex (verschiebungCorr hF hex) =
      algHomNormPicZero hFbar hFbar (geomRelFrobeniusAlgHom hF hex) := by
    change spanPicZeroEnd hFbar hFbar (AlgHom.id _ _) (geomRelFrobeniusAlgHom hF hex) = _
    rw [spanPicZeroEnd_eq_comp, algHomConormPicZero_id, AddMonoidHom.comp_id]
  rw [h1, algHomNormPicZero_congr hFbar hFbar (geomRelFrobeniusAlgHom_eq_relFrobAlgHom hF hex)]
  have heq_equiv : (AlgEquiv.ofInjectiveField (relFrobAlgHom hF hex)).toRingEquiv =
      (relFrobEquivRange hF hex).toRingEquiv :=
    RingEquiv.ext fun _ ↦ Subtype.ext rfl
  refine AddMonoidHom.ext fun x ↦ ?_
  change (Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl _)
      (AlgEquiv.ofInjectiveField (relFrobAlgHom hF hex)).toRingEquiv _ hFbar _).symm
      (Divisor.normDegreeZeroClassGroup (relFrobAlgHom hF hex).fieldRange _ hFbar x) =
    (Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl _)
      (relFrobEquivRange hF hex).toRingEquiv _ hFbar _).symm
      (Divisor.normDegreeZeroClassGroup (relFrobAlgHom hF hex).fieldRange _ hFbar x)
  simp_rw [heq_equiv]

/-- **Unconditional `hGal`-Free Degenerate Frobenius Power Identity on
`ModCurveFunctionField (auxLevel N ℓ) ℓ`**: removes the Galois-conjugacy hypothesis `hGal` from
`CastelnuovoSemisimplicity.modCurve_degenerate_frobenius_power` via
`exists_idempotent_and_heckeEll_cutout_unconditional`. -/
theorem modCurve_degenerate_frobenius_power_unconditional {N ℓ : ℕ} [NeZero N] [hℓ : Fact ℓ.Prime]
    (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)]
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    (redFull : HidaFamily.fullHeckeAlgebraInt (auxLevel N ℓ) 2 →+* CorrZero hF hex)
    (hstar_frob : star (frobCorr hF hex) = verschiebungCorr hF hex)
    (hstar_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      star (restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩) =
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
          fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ _⟩ *
      restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩)
    (hstar_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      star (restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩) =
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⁻¹⟩)
    (hcomm_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ *
          frobCorr hF hex =
      frobCorr hF hex *
        restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩)
    (hcomm_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ * frobCorr hF hex =
      frobCorr hF hex * restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩)
    (hes : frobCorr hF hex ^ 2 -
      redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 ℓ ⟨hℓ.out.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt (auxLevel N ℓ) 2 hℓ.out⟩ *
          frobCorr hF hex +
      restrictFullHeckeHom redFull
        (diamondEllInt (auxLevel N ℓ) ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
          (ℓ : CorrZero hF hex) = 0) :
    let M := auxLevel N ℓ
    let hNM := (auxLevel_spec N ℓ hℓ.out hℓN).2.1
    let s := totientExponent M
    5 ≤ M ∧ 4 ≤ s ∧ Even s ∧ IsAffine (ModCurveBase M ℓ) ∧
      ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ),
        0 < N₁ ∧
        E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
        restrictFullHeckeHom redFull E₁ * frobCorr hF hex ^ s =
          (ℓ ^ (s / 2) : ℕ) • restrictFullHeckeHom redFull E₁ := by
  obtain ⟨h5, hNM, hℓM⟩ := auxLevel_spec N ℓ hℓ.out hℓN
  obtain ⟨haff, _⟩ := isAffine_and_smooth_modCurveBase (auxLevel N ℓ) ℓ (by omega) hℓM
  obtain ⟨h4s, hevens, _, _⟩ :=
    totientExponent_spec (auxLevel N ℓ) ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓM)
  obtain ⟨e_f, A_ℓ, he_idem, he_fix, _, hcut, hdisc_imp⟩ :=
    exists_idempotent_and_heckeEll_cutout_unconditional hℓ.out hℓM f hNM
  have hdisc := hdisc_imp hdeg
  have hfrob_norm : star (frobCorr hF hex) * frobCorr hF hex = (ℓ : CorrZero hF hex) ∧
      frobCorr hF hex * star (frobCorr hF hex) = (ℓ : CorrZero hF hex) := by
    rw [hstar_frob]; exact verschiebungCorr_mul_frobCorr hF hex
  obtain ⟨_, _, _, N₁, E₁, hN₁, hE₁_f, hE₁_frob⟩ :=
    castelnuovo_frobenius_scalarization_and_integral_power hℓ.out hℓM f hNM e_f A_ℓ he_idem he_fix
      hcut hdisc d' hd'_pos redFull (frobCorr hF hex) hfrob_norm hstar_hecke hstar_diamond
      hcomm_hecke hcomm_diamond hes
  exact ⟨h5, h4s, hevens, haff, N₁, E₁, hN₁, hE₁_f, hE₁_frob⟩

/-- **Unconditional `hGal`-Free Degenerate Frobenius Power Identity from Hecke Spans**: removes
`hGal` from `HeckeCorrRepresentation.modCurve_degenerate_frobenius_power_of_hecke_spans`. -/
theorem modCurve_degenerate_frobenius_power_of_hecke_spans_unconditional {N ℓ : ℕ} [NeZero N]
    [hℓ : Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)]
    (hstar_span : ∀ {E : Type} [Field E] [Algebra (AlgebraicClosure (ZMod ℓ)) E]
      (hE : IsFunctionField (AlgebraicClosure (ZMod ℓ)) E)
      (ι₁ ι₂ : GeomFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ) hF hex
        →ₐ[AlgebraicClosure (ZMod ℓ)] E)
      [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E],
      star (mkSpanCorr hF hex hE ι₁ ι₂) = mkSpanCorr hF hex hE ι₂ ι₁)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    {R₀ : Type*} [Ring R₀]
    (red : R₀ →+* CorrZero hF hex)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 (auxLevel N ℓ)).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod (auxLevel N ℓ))ˣ → R₀)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime),
      act (T₀ q) = @heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod (auxLevel N ℓ))ˣ, act (D₀ u) = diamondOpCusp 2 u)
    (hD_red : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      red (D₀ u) = modCurveDiamondCorr (auxLevel N ℓ) ℓ
        (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex u)
    (hT_spans : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod ℓ) E)
        (hE : IsFunctionField (ZMod ℓ) E) (hexE : IsIntegrallyClosedIn (ZMod ℓ) E)
        (ι₁ ι₂ : ModCurveFunctionField (auxLevel N ℓ) ℓ →ₐ[ZMod ℓ] E)
        (_ : FiniteDimensional ι₁.fieldRange E) (_ : FiniteDimensional ι₂.fieldRange E)
        (w : E ≃ₐ[ZMod ℓ] E),
        w.toAlgHom.comp ι₁ = ι₂ ∧
        w.toAlgHom.comp ι₂ = ι₁.comp
          (modCurveDiamondAut (auxLevel N ℓ) ℓ
            (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega)
            (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
              fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))).toAlgHom ∧
        red (T₀ q) = baseChangeSpanCorr hF hex hE hexE ι₂ ι₁)
    (hes : frobCorr hF hex ^ 2 -
      red (T₀ ℓ) * frobCorr hF hex +
      modCurveDiamondCorr (auxLevel N ℓ) ℓ
        (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex
        (ZMod.unitOfCoprime ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
        (ℓ : CorrZero hF hex) = 0) :
    let M := auxLevel N ℓ
    let hNM := (auxLevel_spec N ℓ hℓ.out hℓN).2.1
    let s := totientExponent M
    let redFull :=
      fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
    5 ≤ M ∧ 4 ≤ s ∧ Even s ∧ IsAffine (ModCurveBase M ℓ) ∧
      ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ),
        0 < N₁ ∧
        E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
        restrictFullHeckeHom redFull E₁ * frobCorr hF hex ^ s =
          (ℓ ^ (s / 2) : ℕ) • restrictFullHeckeHom redFull E₁ := by
  have h4 : 4 ≤ auxLevel N ℓ := by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega
  let redFull :=
    fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
  have hredT (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ) :
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ =
        red (T₀ q) :=
    restrictFullHeckeHom_of_commuting_faithful_hecke red act hact_inj T₀ D₀ (fun q ↦ red (T₀ q))
      hT_act hD_act (fun _ _ ↦ rfl) hq hqMℓ
  have hredD (u : (ZMod (auxLevel N ℓ))ˣ) :
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2 u,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ =
        modCurveDiamondCorr (auxLevel N ℓ) ℓ h4 hF hex u :=
    restrictFullHeckeHom_of_commuting_faithful_diamond red act hact_inj T₀ D₀
      (modCurveDiamondCorr (auxLevel N ℓ) ℓ h4 hF hex) hT_act hD_act hD_red u
  have hstar_frob : star (frobCorr hF hex) = verschiebungCorr hF hex := by
    let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
    let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ) hF hex)
    exact hstar_span (isFunctionField_geomFunctionField hF hex)
      (geomRelFrobeniusAlgHom hF hex) (AlgHom.id _ _)
  have hstar_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      star (restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2 u,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩) =
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2 u⁻¹,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⁻¹⟩ := fun u ↦ by
    rw [hredD u, hredD u⁻¹]
    let _ := finiteDimensional_algEquiv_fieldRange
      (geomBaseChangeAut hF hex (modCurveDiamondAut (auxLevel N ℓ) ℓ h4 u))
    let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ) hF hex)
    exact (hstar_span (isFunctionField_geomFunctionField hF hex)
      (geomBaseChangeAut hF hex (modCurveDiamondAut (auxLevel N ℓ) ℓ h4 u)).toAlgHom
      (AlgHom.id _ _)).trans (modCurveDiamondCorr_transpose_eq_inv (auxLevel N ℓ) ℓ h4 hF hex u)
  have hstar_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      star (restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩) =
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2
          (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
            fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ _⟩ *
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ := by
    intro q hq hqMℓ
    obtain ⟨E, _, _, hE, hexE, ι₁, ι₂, _, _, w, hw₁, hw₂, hTq⟩ := hT_spans q hq hqMℓ
    let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hE hexE ι₁
    let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hE hexE ι₂
    rw [hredT q hq hqMℓ, hredD, hTq]
    have hst : star (baseChangeSpanCorr hF hex hE hexE ι₂ ι₁) =
        baseChangeSpanCorr hF hex hE hexE ι₁ ι₂ :=
      hstar_span (isFunctionField_geomFunctionField hE hexE)
        (geomBaseChangeAlgHom hF hex hE hexE ι₂)
        (geomBaseChangeAlgHom hF hex hE hexE ι₁)
    rw [hst, (baseChangeSpanCorr_transpose_of_dual_involution hF hex hE hexE ι₁ ι₂ w _ hw₁ hw₂).2]
    change autCorr hF hex _ * _ = autCorr hF hex _ * _
    rw [modCurveDiamondAut_inv]
  have hcomm_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ *
          frobCorr hF hex =
      frobCorr hF hex *
        restrictFullHeckeHom (ℓ := ℓ) redFull
          ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
            heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ := by
    intro q hq hqMℓ
    obtain ⟨E, _, _, hE, hexE, ι₁, ι₂, _, _, _, _, _, hTq⟩ := hT_spans q hq hqMℓ
    rw [hredT q hq hqMℓ, hTq]
    exact baseChangeSpanCorr_comm_frobCorr hF hex hE hexE ι₂ ι₁
  have hcomm_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2 u,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ * frobCorr hF hex =
      frobCorr hF hex *
        restrictFullHeckeHom (ℓ := ℓ) redFull
          ⟨diamondOpCusp 2 u,
            diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ := fun u ↦ by
    rw [hredD u]
    exact modCurveDiamondCorr_comm_frobCorr (auxLevel N ℓ) ℓ h4 hF hex u
  have hes' : frobCorr hF hex ^ 2 -
      redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 ℓ ⟨hℓ.out.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt (auxLevel N ℓ) 2 hℓ.out⟩ *
          frobCorr hF hex +
      restrictFullHeckeHom redFull
        (diamondEllInt (auxLevel N ℓ) ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
          (ℓ : CorrZero hF hex) = 0 := by
    have hTℓ : redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 ℓ ⟨hℓ.out.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt (auxLevel N ℓ) 2 hℓ.out⟩ = red (T₀ ℓ) :=
      fullHeckeAlgebraIntHomOfFaithful_hecke red act hact_inj T₀ D₀
        (fun q ↦ red (T₀ q)) hT_act hD_act (fun _ _ ↦ rfl) hℓ.out
    have hDℓ : restrictFullHeckeHom redFull
        (diamondEllInt (auxLevel N ℓ) ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) =
        modCurveDiamondCorr (auxLevel N ℓ) ℓ h4 hF hex
          (ZMod.unitOfCoprime ℓ
            (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) :=
      hredD _
    rw [hTℓ, hDℓ]
    exact hes
  exact modCurve_degenerate_frobenius_power_unconditional hℓN f hdeg hF hex d' hd'_pos redFull
    hstar_frob hstar_hecke hstar_diamond hcomm_hecke hcomm_diamond hes'

end UnconditionalScalarization

/-! ### 3. Weight-Two Coleman–Edixhoven Assembly from Rosati Positivity and Pullback -/

section WeightTwoAssembly

private theorem corrZeroToEnd_relVerschiebungEnd_pow_rel {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type*}
    [Field F] [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (hex : IsIntegrallyClosedIn (ZMod ℓ) F) [StarRing (CorrZero hF hex)]
    (d' : CorrZero hF hex →+ ℤ) (hd'_pos : ∀ ζ : CorrZero hF hex, ζ ≠ 0 → 0 < d' (star ζ * ζ))
    (ξ : CorrZero hF hex) {s : ℕ} (hs : Even s)
    (hrel : ξ * frobCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • ξ) :
    corrZeroToEnd hF hex ξ * relVerschiebungEnd hF hex ^ s =
      (ℓ ^ (s / 2) : ℕ) • corrZeroToEnd hF hex ξ := by
  obtain ⟨hVF, hFV⟩ := verschiebungCorr_mul_frobCorr hF hex
  have hv := verschiebung_pow_of_frob_pow_of_castelnuovo_pos d' hd'_pos hℓ.out hs
    (frobCorr hF hex) (verschiebungCorr hF hex) ξ hVF hFV hrel
  have h := congrArg (corrZeroToEnd hF hex) hv
  rw [map_mul, map_pow, corrZeroToEnd_verschiebungCorr_eq_relVerschiebungEnd hF hex,
    map_nsmul] at h
  exact h

/-- **End-to-End Weight-Two Coleman–Edixhoven Non-Degeneracy from Rosati Positivity and Regular
Differential Pullback**: given a weight-`2` cuspidal newform `f` of level `N` and prime `ℓ ∤ N`,
if the auxiliary modular curve `Y₁(auxLevel N ℓ)_{𝔽_ℓ}` satisfies (a) function-field domain and
exact-constant hypotheses, (b) Weil–Roquette Rosati positivity on `CorrZero`, (c) a full Hecke
reduction homomorphism `redFull` satisfying Rosati transpose, Frobenius commutativity, and the
Eichler–Shimura congruence `hes`, and (d) the regular differential pullback data of
`TateDifferentialPullback`, then `a_ℓ(f)² ≠ 4 χ_f(ℓ) ℓ`. -/
theorem coleman_edixhoven_weight_two_of_rosati_and_pullback
    {N ℓ : ℕ} [NeZero N] [hℓ : Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)]
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    (redFull : HidaFamily.fullHeckeAlgebraInt (auxLevel N ℓ) 2 →+* CorrZero hF hex)
    (hstar_frob : star (frobCorr hF hex) = verschiebungCorr hF hex)
    (hstar_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      star (restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩) =
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2
        (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
          fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ _⟩ *
      restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩)
    (hstar_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      star (restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩) =
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u⁻¹,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⁻¹⟩)
    (hcomm_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ *
          frobCorr hF hex =
      frobCorr hF hex *
        restrictFullHeckeHom redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩)
    (hcomm_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ * frobCorr hF hex =
      frobCorr hF hex * restrictFullHeckeHom redFull ⟨diamondOpCusp 2 u,
        diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩)
    (hes : frobCorr hF hex ^ 2 -
      redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 ℓ ⟨hℓ.out.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt (auxLevel N ℓ) 2 hℓ.out⟩ *
          frobCorr hF hex +
      restrictFullHeckeHom redFull
        (diamondEllInt (auxLevel N ℓ) ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
          (ℓ : CorrZero hF hex) = 0)
    {K_mod : Type} [Field K_mod] [PerfectField K_mod] [IsAlgClosed K_mod] [Algebra (ZMod ℓ) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ)]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K_mod)
    {Q_q Q_s Q_inf : Place K_mod
      (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ),
      g ∈ Q_q.integers ↔
        (coeffFrobeniusEquiv ℓ (ModCurveFunctionField (auxLevel N ℓ) ℓ) K_mod)^[
          4 * Nat.totient (auxLevel N ℓ)] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ),
      g ∈ Q_inf.integers ↔
        coeffFrobeniusEquiv ℓ (ModCurveFunctionField (auxLevel N ℓ) ℓ) K_mod g ∈ Q_inf.integers)
    (badPts : Finset
      (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))))
    {L K F₀ : Type*} [Field L] [CharZero L] [Field K] [CharZero K] [IsAlgClosed K]
    [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F₀)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (red_div : Divisor K (FractionRing (K ⊗[L] F₀)) →+
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ)))
    (hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red_div C)
    (hred_prin : ∀ u : (FractionRing (K ⊗[L] F₀))ˣ,
      ∃ u' : (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))ˣ,
        Divisor.principal (isFunctionField_fractionRing_tensorProduct hF K_mod) u' =
          red_div (Divisor.principal hFE₀ u))
    (emb : (TauCeti.CoefficientField f)⟦X⟧ →+* K) (hemb_inj : Function.Injective emb)
    {e B₀ : ℕ} (he : 1 ≤ e)
    (hlift_S : ∀ S : Finset
        (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))),
      Disjoint S badPts →
      Divisor.dim (WeilDivisor.ofFinset S :
        Divisor K_mod
          (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))) = 1 →
      ∃ B_lift : Divisor K (FractionRing (K ⊗[L] F₀)),
        Divisor.degree B_lift = genus K (FractionRing (K ⊗[L] F₀)) ∧
        (∀ Q ∈ B_lift.support, derK (a_unif Q) = 0) ∧
        red_div B_lift = WeilDivisor.ofFinset S ∧
        ∀ (A : Divisor K (FractionRing (K ⊗[L] F₀))),
          0 ≤ A → red_div A = WeilDivisor.ofFinset S → ∀ Q ∈ A.support,
            ∃ h_Q V_Q : (CoeffRingAtPrime f ℓ)⟦X⟧, PowerSeries.constantCoeff V_Q = 0 ∧
              (ℓ : K) ^ B₀ *
                  (weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
                    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
                    derK (a_unif Q)) =
                emb ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) h_Q).subst
                    (PowerSeries.map (coeffRingAtPrimeHom f ℓ) ((ℓ : CoeffRingAtPrime f ℓ) • V_Q)) *
                  d⁄dX (PowerSeries.map (coeffRingAtPrimeHom f ℓ)
                    ((ℓ : CoeffRingAtPrime f ℓ) • V_Q))))
    (hpull_hecke : ∀ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ),
      0 < N₁ →
      E₁.1 (oldspaceEigenform f (auxLevel_spec N ℓ hℓ.out hℓN).2.1) =
        (N₁ : ℂ) • oldspaceEigenform f (auxLevel_spec N ℓ hℓ.out hℓN).2.1 →
      ∃ (D_q_mod D_s_mod : Divisor K_mod
          (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ)))
        (hdeg_qm : Divisor.degree D_q_mod = 0) (hdeg_sm : Divisor.degree D_s_mod = 0)
        (D_q_lift D_s_lift : Divisor K (FractionRing (K ⊗[L] F₀))),
        Divisor.degree D_q_lift = 0 ∧ Divisor.degree D_s_lift = 0 ∧
        red_div D_q_lift = D_q_mod ∧ red_div D_s_lift = D_s_mod ∧
        picZeroMk D_q_mod hdeg_qm =
          (geomEndToColemanCorrZero hF hex eK
            (corrZeroToEnd hF hex (restrictFullHeckeHom redFull E₁))).toEnd K_mod
            (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf)
              (by simp [hQq, hQinf])) ∧
        picZeroMk D_s_mod hdeg_sm =
          (geomEndToColemanCorrZero hF hex eK
            (corrZeroToEnd hF hex (restrictFullHeckeHom redFull E₁))).toEnd K_mod
            (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf)
              (by simp [hQs, hQinf])) ∧
        (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_q_lift =
          emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
            ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
              algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst (X ^ e) *
              d⁄dX (X ^ e))) ∧
        (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_s_lift =
          emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
            ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
              algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst
                  ((X ^ e) ^ (ℓ ^ (4 * Nat.totient (auxLevel N ℓ)))) *
              d⁄dX ((X ^ e) ^ (ℓ ^ (4 * Nat.totient (auxLevel N ℓ))))))) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) := by
  intro hdeg
  obtain ⟨_, hNM, _⟩ := auxLevel_spec N ℓ hℓ.out hℓN
  obtain ⟨_, _, hevens, _, N₁, E₁, hN₁, hE₁_f, hE₁_frob⟩ :=
    modCurve_degenerate_frobenius_power_unconditional hℓN f hdeg hF hex d' hd'_pos redFull
      hstar_frob hstar_hecke hstar_diamond hcomm_hecke hcomm_diamond hes
  have hrel_V := corrZeroToEnd_relVerschiebungEnd_pow_rel hF hex d' hd'_pos
    (restrictFullHeckeHom redFull E₁) hevens hE₁_frob
  obtain ⟨D_q_mod, D_s_mod, hdeg_qm, hdeg_sm, D_q_lift, D_s_lift, hdeg_ql, hdeg_sl,
      hred_Dq, hred_Ds, hDq_mod, hDs_mod, hcusp_q, hcusp_s⟩ :=
    hpull_hecke N₁ E₁ hN₁ hE₁_f
  exact coleman_edixhoven_weight_two_of_castelnuovo_corrZero hℓN hNM f hF hex eK
    (corrZeroToEnd hF hex (restrictFullHeckeHom redFull E₁)) hrel_V hQq hQs hQinf hshift hinf
    hdeg_qm hdeg_sm hDq_mod hDs_mod badPts hF₀ hFE₀ derK x_unif a_unif ht_unif ω hω_reg red_div
    hred_nonneg hred_prin D_q_lift D_s_lift hdeg_ql hdeg_sl hred_Dq hred_Ds emb hemb_inj hN₁ he
    hlift_S hcusp_q hcusp_s hdeg

/-- **End-to-End Weight-Two Coleman–Edixhoven Non-Degeneracy from Hecke Spans and Pullback**:
discharges `redFull`, Rosati transpose, and Frobenius commutativity automatically from a faithful
characteristic-`0` Hecke lift reducing to dual-involution Hecke spans on `Y₁(auxLevel N ℓ)_{𝔽_ℓ}`
and invokes `coleman_edixhoven_weight_two_of_castelnuovo_corrZero`. -/
theorem coleman_edixhoven_weight_two_of_hecke_spans_and_pullback
    {N ℓ : ℕ} [NeZero N] [hℓ : Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)]
    (hstar_span : ∀ {E : Type} [Field E] [Algebra (AlgebraicClosure (ZMod ℓ)) E]
      (hE : IsFunctionField (AlgebraicClosure (ZMod ℓ)) E)
      (ι₁ ι₂ : GeomFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ) hF hex
        →ₐ[AlgebraicClosure (ZMod ℓ)] E)
      [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E],
      star (mkSpanCorr hF hex hE ι₁ ι₂) = mkSpanCorr hF hex hE ι₂ ι₁)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    {R₀ : Type*} [Ring R₀]
    (red : R₀ →+* CorrZero hF hex)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 (auxLevel N ℓ)).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod (auxLevel N ℓ))ˣ → R₀)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime),
      act (T₀ q) = @heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod (auxLevel N ℓ))ˣ, act (D₀ u) = diamondOpCusp 2 u)
    (hD_red : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      red (D₀ u) = modCurveDiamondCorr (auxLevel N ℓ) ℓ
        (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex u)
    (hT_spans : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod ℓ) E)
        (hE : IsFunctionField (ZMod ℓ) E) (hexE : IsIntegrallyClosedIn (ZMod ℓ) E)
        (ι₁ ι₂ : ModCurveFunctionField (auxLevel N ℓ) ℓ →ₐ[ZMod ℓ] E)
        (_ : FiniteDimensional ι₁.fieldRange E) (_ : FiniteDimensional ι₂.fieldRange E)
        (w : E ≃ₐ[ZMod ℓ] E),
        w.toAlgHom.comp ι₁ = ι₂ ∧
        w.toAlgHom.comp ι₂ = ι₁.comp
          (modCurveDiamondAut (auxLevel N ℓ) ℓ
            (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega)
            (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
              fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))).toAlgHom ∧
        red (T₀ q) = baseChangeSpanCorr hF hex hE hexE ι₂ ι₁)
    (hes : frobCorr hF hex ^ 2 -
      red (T₀ ℓ) * frobCorr hF hex +
      modCurveDiamondCorr (auxLevel N ℓ) ℓ
        (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex
        (ZMod.unitOfCoprime ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
        (ℓ : CorrZero hF hex) = 0)
    {K_mod : Type} [Field K_mod] [PerfectField K_mod] [IsAlgClosed K_mod] [Algebra (ZMod ℓ) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ)]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K_mod)
    {Q_q Q_s Q_inf : Place K_mod
      (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ),
      g ∈ Q_q.integers ↔
        (coeffFrobeniusEquiv ℓ (ModCurveFunctionField (auxLevel N ℓ) ℓ) K_mod)^[
          4 * Nat.totient (auxLevel N ℓ)] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ),
      g ∈ Q_inf.integers ↔
        coeffFrobeniusEquiv ℓ (ModCurveFunctionField (auxLevel N ℓ) ℓ) K_mod g ∈ Q_inf.integers)
    (badPts : Finset
      (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))))
    {L K F₀ : Type*} [Field L] [CharZero L] [Field K] [CharZero K] [IsAlgClosed K]
    [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F₀)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (red_div : Divisor K (FractionRing (K ⊗[L] F₀)) →+
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ)))
    (hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red_div C)
    (hred_prin : ∀ u : (FractionRing (K ⊗[L] F₀))ˣ,
      ∃ u' : (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))ˣ,
        Divisor.principal (isFunctionField_fractionRing_tensorProduct hF K_mod) u' =
          red_div (Divisor.principal hFE₀ u))
    (emb : (TauCeti.CoefficientField f)⟦X⟧ →+* K) (hemb_inj : Function.Injective emb)
    {e B₀ : ℕ} (he : 1 ≤ e)
    (hlift_S : ∀ S : Finset
        (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))),
      Disjoint S badPts →
      Divisor.dim (WeilDivisor.ofFinset S :
        Divisor K_mod
          (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ))) = 1 →
      ∃ B_lift : Divisor K (FractionRing (K ⊗[L] F₀)),
        Divisor.degree B_lift = genus K (FractionRing (K ⊗[L] F₀)) ∧
        (∀ Q ∈ B_lift.support, derK (a_unif Q) = 0) ∧
        red_div B_lift = WeilDivisor.ofFinset S ∧
        ∀ (A : Divisor K (FractionRing (K ⊗[L] F₀))),
          0 ≤ A → red_div A = WeilDivisor.ofFinset S → ∀ Q ∈ A.support,
            ∃ h_Q V_Q : (CoeffRingAtPrime f ℓ)⟦X⟧, PowerSeries.constantCoeff V_Q = 0 ∧
              (ℓ : K) ^ B₀ *
                  (weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
                    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
                    derK (a_unif Q)) =
                emb ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) h_Q).subst
                    (PowerSeries.map (coeffRingAtPrimeHom f ℓ) ((ℓ : CoeffRingAtPrime f ℓ) • V_Q)) *
                  d⁄dX (PowerSeries.map (coeffRingAtPrimeHom f ℓ)
                    ((ℓ : CoeffRingAtPrime f ℓ) • V_Q))))
    (hpull_hecke : ∀ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ),
      0 < N₁ →
      E₁.1 (oldspaceEigenform f (auxLevel_spec N ℓ hℓ.out hℓN).2.1) =
        (N₁ : ℂ) • oldspaceEigenform f (auxLevel_spec N ℓ hℓ.out hℓN).2.1 →
      ∃ (D_q_mod D_s_mod : Divisor K_mod
          (FractionRing (K_mod ⊗[ZMod ℓ] ModCurveFunctionField (auxLevel N ℓ) ℓ)))
        (hdeg_qm : Divisor.degree D_q_mod = 0) (hdeg_sm : Divisor.degree D_s_mod = 0)
        (D_q_lift D_s_lift : Divisor K (FractionRing (K ⊗[L] F₀))),
        Divisor.degree D_q_lift = 0 ∧ Divisor.degree D_s_lift = 0 ∧
        red_div D_q_lift = D_q_mod ∧ red_div D_s_lift = D_s_mod ∧
        picZeroMk D_q_mod hdeg_qm =
          (geomEndToColemanCorrZero hF hex eK
            (corrZeroToEnd hF hex
              (restrictFullHeckeHom
                (fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act)
                E₁))).toEnd K_mod
            (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf)
              (by simp [hQq, hQinf])) ∧
        picZeroMk D_s_mod hdeg_sm =
          (geomEndToColemanCorrZero hF hex eK
            (corrZeroToEnd hF hex
              (restrictFullHeckeHom
                (fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act)
                E₁))).toEnd K_mod
            (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf)
              (by simp [hQs, hQinf])) ∧
        (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_q_lift =
          emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
            ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
              algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst (X ^ e) *
              d⁄dX (X ^ e))) ∧
        (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_s_lift =
          emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
            ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
              algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
                (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst
                  ((X ^ e) ^ (ℓ ^ (4 * Nat.totient (auxLevel N ℓ)))) *
              d⁄dX ((X ^ e) ^ (ℓ ^ (4 * Nat.totient (auxLevel N ℓ))))))) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) := by
  intro hdeg
  obtain ⟨_, hNM, _⟩ := auxLevel_spec N ℓ hℓ.out hℓN
  let redFull := fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
  obtain ⟨_, _, hevens, _, N₁, E₁, hN₁, hE₁_f, hE₁_frob⟩ :=
    modCurve_degenerate_frobenius_power_of_hecke_spans_unconditional hℓN f hdeg hF hex hstar_span
      d' hd'_pos red act hact_inj T₀ D₀ hT_act hD_act hD_red hT_spans hes
  have hrel_V := corrZeroToEnd_relVerschiebungEnd_pow_rel hF hex d' hd'_pos
    (restrictFullHeckeHom redFull E₁) hevens hE₁_frob
  obtain ⟨D_q_mod, D_s_mod, hdeg_qm, hdeg_sm, D_q_lift, D_s_lift, hdeg_ql, hdeg_sl,
      hred_Dq, hred_Ds, hDq_mod, hDs_mod, hcusp_q, hcusp_s⟩ :=
    hpull_hecke N₁ E₁ hN₁ hE₁_f
  exact coleman_edixhoven_weight_two_of_castelnuovo_corrZero hℓN hNM f hF hex eK
    (corrZeroToEnd hF hex (restrictFullHeckeHom redFull E₁)) hrel_V hQq hQs hQinf hshift hinf
    hdeg_qm hdeg_sm hDq_mod hDs_mod badPts hF₀ hFE₀ derK x_unif a_unif ht_unif ω hω_reg red_div
    hred_nonneg hred_prin D_q_lift D_s_lift hdeg_ql hdeg_sl hred_Dq hred_Ds emb hemb_inj hN₁ he
    hlift_S hcusp_q hcusp_s hdeg

end WeightTwoAssembly

end PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoHeckeCutout
