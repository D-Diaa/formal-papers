/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.FormalTubeLifting
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HorizontalPairingAdjoint
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularKaehlerDescent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Kähler–Weil Laurent and Power-Series Evaluation

This module establishes the universal comparison between Weil differential leading coefficients
and Kähler differential pullbacks along formal Laurent-series and power-series points, together
with formal Tate cusp eigen-pairing identities under standard Lean axioms:

1. **Kähler–Weil evaluation on formal Laurent and power series** (`kaehlerToWeilDiff`,
   `weilDiffLeadingCoeff_mul_derK_eq_kaehlerBaseChangeToLaurentDerivOver`,
   `weilDiffLeadingCoeff_mul_derK_eq_kaehlerBaseChangeToPowerSeriesDerivOver`): links
   `weilDiffLeadingCoeff ... ω * formalLaurentCharZeroDeriv L a_Q` to
   `kaehlerBaseChangeToLaurentDerivOver` and unconditionally to
   `powerSeriesToFormalLaurentCharZero L (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q
   ω_alg)`.
2. **Expansion chain rules and formal Tate cusp eigen-pairings** (`laurentExpandAlgHom`,
   `hasSubst_X_pow`, `kaehlerBaseChangeToPowerSeriesDerivOver_comp_subst`,
   `kaehlerBaseChangeToLaurentDerivOver_comp_expand`, `horizontalDivisorPairing_tateCusp_eigen`,
   `horizontalDivisorPairing_tateCusp_pair_eigen`): discharges both cusp pairing identities
   `hcusp_q` and `hcusp_s` simultaneously.

## References

* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton Univ. Press (1985), Chs. 2 and 4.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Chs. 3 and 4.
-/

public section

open AlgebraicGeometry CategoryTheory HeckeRing.GL2 IsDedekindDomain
open Matrix.SpecialLinearGroup Polynomial PowerSeries TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting
open PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
open PaperLib.GaloisRepresentation.ModularNewform.ModularDvrModel
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open scoped BigOperators IntermediateField KaehlerDifferential LaurentSeries MatrixGroups
  ModularForm NumberField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

universe u v


section KaehlerWeilEvaluationAndTateCusp

/-- Base-changed `K_f`-linear Laurent pullback `(K_f ⊗[R] Ω[A⁄R]) →ₗ[K_f] LaurentSeries L` along
an `R`-algebra homomorphism `φ : A →ₐ[R] LaurentSeries L` over a field extension `L / K_f`. -/
noncomputable def kaehlerBaseChangeToLaurentDerivOver {R K_f A L : Type*} [CommRing R] [Field K_f]
    [CommRing A] [Field L] [Algebra R A] [Algebra R K_f] [Algebra K_f L] [Algebra R L]
    [IsScalarTower R K_f L] (φ : A →ₐ[R] LaurentSeries L) :
    (K_f ⊗[R] Ω[A⁄R]) →ₗ[K_f] LaurentSeries L :=
  (kaehlerToLaurentDerivOver φ).liftBaseChange K_f

@[simp]
theorem kaehlerBaseChangeToLaurentDerivOver_tmul {R K_f A L : Type*} [CommRing R] [Field K_f]
    [CommRing A] [Field L] [Algebra R A] [Algebra R K_f] [Algebra K_f L] [Algebra R L]
    [IsScalarTower R K_f L] (φ : A →ₐ[R] LaurentSeries L) (c : K_f) (ω₀ : Ω[A⁄R]) :
    kaehlerBaseChangeToLaurentDerivOver φ (c ⊗ₜ[R] ω₀) =
      c • kaehlerToLaurentDerivOver φ ω₀ := by
  rw [kaehlerBaseChangeToLaurentDerivOver, LinearMap.liftBaseChange_tmul]

/-- Compatibility between `kaehlerBaseChangeToLaurentDerivOver` and
`kaehlerBaseChangeToLaurentDeriv` when `φ` is the base change of
`qExp_A : A →ₐ[R] LaurentSeries K_f`
along `K_f →+* L`. -/
theorem kaehlerBaseChangeToLaurentDerivOver_map {R K_f A L : Type*} [CommRing R] [Field K_f]
    [CommRing A] [Field L] [Algebra R A] [Algebra R K_f] [Algebra K_f L] [Algebra R L]
    [IsScalarTower R K_f L] (qExp_A : A →ₐ[R] LaurentSeries K_f) (ω_alg : K_f ⊗[R] Ω[A⁄R]) :
    let φ : A →ₐ[R] LaurentSeries L :=
      { (HahnSeries.mapRingHom (algebraMap K_f L)).comp qExp_A.toRingHom with
        commutes' := fun r ↦ by
          change HahnSeries.mapRingHom (algebraMap K_f L) (qExp_A (algebraMap R A r)) =
            algebraMap R (LaurentSeries L) r
          rw [qExp_A.commutes]
          ext n
          simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff,
            HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
            HahnSeries.C_apply, HahnSeries.coeff_single, IsScalarTower.algebraMap_apply R K_f L]
          split_ifs <;> simp }
    kaehlerBaseChangeToLaurentDerivOver φ ω_alg =
      HahnSeries.mapRingHom (algebraMap K_f L) (kaehlerBaseChangeToLaurentDeriv qExp_A ω_alg) := by
  dsimp only
  let φ : A →ₐ[R] LaurentSeries L :=
    { (HahnSeries.mapRingHom (algebraMap K_f L)).comp qExp_A.toRingHom with
      commutes' := fun r ↦ by
        change HahnSeries.mapRingHom (algebraMap K_f L) (qExp_A (algebraMap R A r)) =
          algebraMap R (LaurentSeries L) r
        rw [qExp_A.commutes]
        ext n
        simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff,
          HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
          HahnSeries.C_apply, HahnSeries.coeff_single, IsScalarTower.algebraMap_apply R K_f L]
        split_ifs <;> simp }
  induction ω_alg using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul c ω₀ =>
    rw [kaehlerBaseChangeToLaurentDerivOver_tmul, kaehlerBaseChangeToLaurentDeriv_tmul]
    have hω : kaehlerToLaurentDerivOver φ ω₀ =
        HahnSeries.mapRingHom (algebraMap K_f L) (kaehlerToLaurentDerivOver qExp_A ω₀) := by
      have hmem : ω₀ ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨a, rfl⟩
        rw [kaehlerToLaurentDerivOver_D, kaehlerToLaurentDerivOver_D]
        ext n
        simp [φ, LaurentSeries.derivative_apply, HahnSeries.mapRingHom_apply]
      · simp
      · intro u v _ _ hu hv; rw [map_add, map_add, map_add, hu, hv]
      · intro a u _ hu
        rw [kaehlerToLaurentDerivOver_smul, kaehlerToLaurentDerivOver_smul, map_mul, hu]
        rfl
    rw [hω]
    ext n
    simp only [HahnSeries.coeff_smul, HahnSeries.mapRingHom_apply, HahnSeries.map_coeff,
      Algebra.smul_def, map_mul]
    rfl

/-- Compatibility between `kaehlerBaseChangeToLaurentDerivOver` and
`kaehlerBaseChangeToPowerSeriesDerivOver` for `W⟦X⟧`-valued points `φ_Q : A →ₐ[R] W⟦X⟧`. -/
theorem kaehlerBaseChangeToLaurentDerivOver_powerSeries {R K_f A W L : Type*} [CommRing R]
    [Field K_f] [CommRing A] [CommRing W] [Field L] [Algebra R A] [Algebra R K_f] [Algebra R W]
    [Algebra K_f L] [Algebra R L] [IsScalarTower R K_f L]
    (φ_W : W →+* L) (hφ_R : ∀ r : R, φ_W (algebraMap R W r) = algebraMap R L r)
    (φ_Q : A →ₐ[R] W⟦X⟧) (ω_alg : K_f ⊗[R] Ω[A⁄R]) :
    let φ_L : A →ₐ[R] LaurentSeries L :=
      { ((HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map φ_W)).comp φ_Q.toRingHom with
        commutes' := fun r ↦ by
          change HahnSeries.ofPowerSeries ℤ L
            (PowerSeries.map φ_W (φ_Q (algebraMap R A r))) =
            algebraMap R (LaurentSeries L) r
          rw [φ_Q.commutes, PowerSeries.algebraMap_apply, PowerSeries.map_C, hφ_R,
            HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply] }
    kaehlerBaseChangeToLaurentDerivOver φ_L ω_alg =
      HahnSeries.ofPowerSeries ℤ L
        (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q ω_alg) := by
  dsimp only
  let φ_L : A →ₐ[R] LaurentSeries L :=
    { ((HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map φ_W)).comp φ_Q.toRingHom with
      commutes' := fun r ↦ by
        change HahnSeries.ofPowerSeries ℤ L
          (PowerSeries.map φ_W (φ_Q (algebraMap R A r))) =
          algebraMap R (LaurentSeries L) r
        rw [φ_Q.commutes, PowerSeries.algebraMap_apply, PowerSeries.map_C, hφ_R,
          HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply] }
  induction ω_alg using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul c ω₀ =>
    rw [kaehlerBaseChangeToLaurentDerivOver_tmul, kaehlerBaseChangeToPowerSeriesDerivOver_tmul]
    have hω : kaehlerToLaurentDerivOver φ_L ω₀ =
        HahnSeries.ofPowerSeries ℤ L
          (PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver φ_Q ω₀)) := by
      have hmem : ω₀ ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨a, rfl⟩
        rw [kaehlerToLaurentDerivOver_D, kaehlerToPowerSeriesDerivOver_D,
          powerSeries_map_derivative]
        change LaurentSeries.derivative L
            (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map φ_W (φ_Q a))) =
          HahnSeries.ofPowerSeries ℤ L (d⁄dX (PowerSeries.map φ_W (φ_Q a)))
        rw [← PowerSeries.coe_derivative]
      · simp
      · intro u v _ _ hu hv; rw [map_add, map_add, map_add, map_add, hu, hv]
      · intro a u _ hu
        rw [kaehlerToLaurentDerivOver_smul, kaehlerToPowerSeriesDerivOver_smul, map_mul, map_mul,
          hu]
        rfl
    rw [hω]
    ext n
    cases n with
    | ofNat k =>
      simp only [HahnSeries.coeff_smul, Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_smul]
    | negSucc k =>
      simp only [HahnSeries.coeff_smul]
      have h0 : ∀ P : L⟦X⟧, (HahnSeries.ofPowerSeries ℤ L P).coeff (Int.negSucc k) = 0 := fun P ↦
        (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨P, rfl⟩) _ (Int.negSucc_lt_zero k)
      rw [h0, h0, smul_zero]

/-- **Power-Series Chain Rule for `kaehlerBaseChangeToPowerSeriesDerivOver`**: composing
`ψ : A →ₐ[R] W⟦X⟧` with a zero-constant-term substitution `X ↦ g` pulls every base-changed Kähler
differential `ω_alg : K_f ⊗[R] Ω[A⁄R]` back by `(h).subst (map φ_W g) * d⁄dX (map φ_W g)`. -/
theorem kaehlerBaseChangeToPowerSeriesDerivOver_comp_subst {R K_f A W L : Type*} [CommRing R]
    [Field K_f] [CommRing A] [CommRing W] [Field L] [Algebra R A] [Algebra R K_f] [Algebra R W]
    [Algebra K_f L] [Algebra R L] [IsScalarTower R K_f L]
    (φ_W : W →+* L) (hφ_R : ∀ r : R, φ_W (algebraMap R W r) = algebraMap R L r)
    (ψ : A →ₐ[R] W⟦X⟧) {g : W⟦X⟧} (hg0 : PowerSeries.constantCoeff g = 0)
    (ω_alg : K_f ⊗[R] Ω[A⁄R]) :
    have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
    kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
        (((PowerSeries.substAlgHom hg).restrictScalars R).comp ψ) ω_alg =
      (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R ψ ω_alg).subst (PowerSeries.map φ_W g) *
        d⁄dX (PowerSeries.map φ_W g) := by
  have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hgL : PowerSeries.HasSubst (PowerSeries.map φ_W g) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hg0, map_zero])
  dsimp only
  induction ω_alg using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, map_add, PowerSeries.subst_add hgL, add_mul, ih₁, ih₂]
  | tmul c ω₀ =>
    have hmap : PowerSeries.map φ_W ((kaehlerToPowerSeriesDerivOver ψ ω₀).subst g) =
        (PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver ψ ω₀)).subst (PowerSeries.map φ_W g) :=
      PowerSeries.map_subst hg _
    rw [kaehlerBaseChangeToPowerSeriesDerivOver_tmul,
      kaehlerBaseChangeToPowerSeriesDerivOver_tmul,
      kaehlerToPowerSeriesDerivOver_comp_subst ψ hg ω₀, map_mul, hmap,
      powerSeries_map_derivative, ← smul_mul_assoc]
    congr 1
    have hsmul : ∀ P : L⟦X⟧, (c • P).subst (PowerSeries.map φ_W g) =
        c • (P.subst (PowerSeries.map φ_W g)) := fun P ↦ by
      rw [← PowerSeries.coe_substAlgHom hgL]
      have hsc : c • P = algebraMap L L⟦X⟧ (algebraMap K_f L c) * P := by
        rw [← Algebra.smul_def, ← IsScalarTower.algebraMap_smul L c P]
      have hsc2 : c • (PowerSeries.substAlgHom hgL P) =
          algebraMap L L⟦X⟧ (algebraMap K_f L c) * PowerSeries.substAlgHom hgL P := by
        rw [← Algebra.smul_def, ← IsScalarTower.algebraMap_smul L c _]
      rw [hsc, hsc2, map_mul, AlgHom.commutes]
    exact (hsmul _).symm

/-- Canonical `K`-Weil differential attached to a `K_f`-rational Kähler differential
`ω_alg : K_f ⊗[R] Ω[A⁄R]` via `ι_E : A →ₐ[R] E_K` and the separating-element-independent
Kähler–Weil comparison equivalence. -/
noncomputable def kaehlerToWeilDiff {R K_f A : Type*} {K E_K : Type*} [CommRing R] [Field K_f]
    [CommRing A] [Field K] [CharZero K] [Field E_K]
    [Algebra R A] [Algebra R K_f] [Algebra K_f K] [Algebra R K] [IsScalarTower R K_f K]
    [Algebra K E_K] [Algebra R E_K] [IsScalarTower R K E_K]
    (hFE : IsFunctionField K E_K) (hex : IsIntegrallyClosedIn K E_K)
    (ι_E : A →ₐ[R] E_K) (ω_alg : K_f ⊗[R] Ω[A⁄R]) : ↥(weilDifferentialSpace K E_K) :=
  let _ : PerfectField K := PerfectField.ofCharZero
  let hx_ex := hFE.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hx_ex.choose_spec.2
  kaehlerDifferentialEquivWeilDifferentialOfSeparating hFE hex hx_ex.choose_spec.1
    (kaehlerBaseChangeMap (K := K_f) (E := K) ι_E ((1 : K) ⊗ₜ[K_f] ω_alg))

/-- `kaehlerToWeilDiff` is computed identically using ANY separating element `t` of `E_K / K`. -/
theorem kaehlerToWeilDiff_eq_of_separating {R K_f A : Type*} {K E_K : Type*} [CommRing R]
    [Field K_f] [CommRing A] [Field K] [CharZero K] [Field E_K]
    [Algebra R A] [Algebra R K_f] [Algebra K_f K] [Algebra R K] [IsScalarTower R K_f K]
    [Algebra K E_K] [Algebra R E_K] [IsScalarTower R K E_K]
    (hFE : IsFunctionField K E_K) (hex : IsIntegrallyClosedIn K E_K)
    (ι_E : A →ₐ[R] E_K) (ω_alg : K_f ⊗[R] Ω[A⁄R]) {t : E_K} (htr : Transcendental K t)
    [Algebra.IsSeparable K⟮t⟯ E_K] :
    kaehlerToWeilDiff hFE hex ι_E ω_alg =
      kaehlerDifferentialEquivWeilDifferentialOfSeparating hFE hex htr
        (kaehlerBaseChangeMap (K := K_f) (E := K) ι_E ((1 : K) ⊗ₜ[K_f] ω_alg)) := by
  let _ : PerfectField K := PerfectField.ofCharZero
  let hx_ex := hFE.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hx_ex.choose_spec.2
  dsimp only [kaehlerToWeilDiff]
  rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_eq hFE hex hx_ex.choose_spec.1 htr]

/-- Helper `R`-algebra lift `A →ₐ[R] FractionRing (FormalLaurentCharZero L ⊗[L] F₀)` from
`ι_F₀ : A →ₐ[R] F₀`. -/
@[expose]
noncomputable def liftAlgHomToConstExt {R A : Type*} {L : Type u} {F₀ : Type*} [CommRing R]
    [CommRing A] [Field L] [Field F₀] [Algebra R A] [Algebra R L] [Algebra L F₀] [Algebra R F₀]
    (ι_F₀ : A →ₐ[R] F₀)
    (hι_R : ∀ r : R, algebraMap L F₀ (algebraMap R L r) = algebraMap R F₀ r) :
    let K := FormalLaurentCharZero L
    let E_K := FractionRing (K ⊗[L] F₀)
    let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
    let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
    A →ₐ[R] E_K :=
  let K := FormalLaurentCharZero L
  let E_K := FractionRing (K ⊗[L] F₀)
  let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
  let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
  { ((algebraMap (K ⊗[L] F₀) E_K).comp
      (Algebra.TensorProduct.includeRight : F₀ →ₐ[L] K ⊗[L] F₀).toRingHom).comp ι_F₀.toRingHom with
    commutes' := fun r ↦ by
      change algebraMap (K ⊗[L] F₀) E_K ((1 : K) ⊗ₜ[L] ι_F₀ (algebraMap R A r)) =
        algebraMap (K ⊗[L] F₀) E_K (algebraMap L K (algebraMap R L r) ⊗ₜ[L] (1 : F₀))
      rw [ι_F₀.commutes, ← hι_R r, ← mul_one (algebraMap L F₀ _), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one] }

@[simp]
theorem liftAlgHomToConstExt_apply {R A : Type*} {L : Type u} {F₀ : Type*} [CommRing R]
    [CommRing A] [Field L] [Field F₀] [Algebra R A] [Algebra R L] [Algebra L F₀] [Algebra R F₀]
    (ι_F₀ : A →ₐ[R] F₀)
    (hι_R : ∀ r : R, algebraMap L F₀ (algebraMap R L r) = algebraMap R F₀ r) (a : A) :
    liftAlgHomToConstExt ι_F₀ hι_R a =
      algebraMap (FormalLaurentCharZero L ⊗[L] F₀) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))
        ((1 : FormalLaurentCharZero L) ⊗ₜ[L] ι_F₀ a) := rfl

private theorem coord_kaehlerD_eq_derivativeOfSeparating {K E_K : Type*} [Field K] [Field E_K]
    [Algebra K E_K] {t : E_K} (htr : Transcendental K t) [Algebra.IsSeparable K⟮t⟯ E_K]
    (x : E_K) :
    (kaehlerBasisOfSeparating htr).coord () (KaehlerDifferential.D K E_K x) =
      derivativeOfSeparating htr x := by
  rw [← derivativeOfSeparating_smul_D htr x, LinearMap.map_smul, smul_eq_mul,
    ← kaehlerBasisOfSeparating_apply htr (), Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]

private theorem kaehlerBaseChangeMap_coord_mem_integers {R K_f A K E_K : Type*} [CommRing R]
    [Field K_f] [CommRing A] [Field K] [Field E_K]
    [Algebra R A] [Algebra R K_f] [Algebra K_f K] [Algebra R K] [IsScalarTower R K_f K]
    [Algebra K E_K] [Algebra R E_K] [IsScalarTower R K E_K]
    (ι_E : A →ₐ[R] E_K) {Q : Place K E_K} [Algebra.IsSeparable K Q.ResidueField]
    {t : E_K} (ht_Q : Q.ord t = 1)
    (htr : Transcendental K t) [Algebra.IsSeparable K⟮t⟯ E_K]
    (hQ_int : ∀ a : A, ι_E a ∈ Q.integers) (c : K_f) (u : Ω[A⁄R]) :
    (kaehlerBasisOfSeparating htr).coord ()
      (kaehlerBaseChangeMap (K := K_f) (E := K) ι_E ((1 : K) ⊗ₜ[K_f] (c ⊗ₜ[R] u))) ∈
        Q.integers := by
  have hmem_u : u ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_u
  · rintro _ ⟨b, rfl⟩
    rw [kaehlerBaseChangeMap_tmul_D, one_mul, ← algebraMap_smul E_K, LinearMap.map_smul,
      smul_eq_mul, coord_kaehlerD_eq_derivativeOfSeparating]
    exact mul_mem (Q.algebraMap_mem_integers _)
      (Q.derivativeOfSeparating_mem_integers ht_Q htr (hQ_int b))
  · rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, LinearMap.map_zero, LinearMap.map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add]
    exact add_mem hx hy
  · intro b x _ hx
    rw [kaehlerBaseChangeMap_tmul_smul, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hQ_int b) hx

/-- Core induction for Kähler–Weil evaluation: works with abstract typeclass parameters (avoiding
local `let` algebra unfolding) and simultaneously handles both formal Laurent-series and
power-series evaluations. -/
private theorem coeff_zero_kaehlerBaseChangeMap_mul_derK
    {R K_f A K E_K : Type*} [CommRing R] [Field K_f] [CommRing A] [Field K] [Field E_K]
    [Algebra R A] [Algebra R K_f] [Algebra K_f K] [Algebra R K] [IsScalarTower R K_f K]
    [Algebra K E_K] [Algebra R E_K] [IsScalarTower R K E_K]
    (derK : K → K) (ι_E : A →ₐ[R] E_K) {Q : Place K E_K} (hQ : Q.degree = 1)
    [Algebra.IsSeparable K Q.ResidueField] {t : E_K} (ht_Q : Q.ord t = 1)
    (htr : Transcendental K t) [Algebra.IsSeparable K⟮t⟯ E_K] (a_Q : K)
    (Ψ : A →+* K) (δ : Ω[A⁄R] →+ K)
    (hδ_D : ∀ b : A, δ (KaehlerDifferential.D R A b) = derK (Ψ b))
    (hδ_smul : ∀ (a : A) (u : Ω[A⁄R]), δ (a • u) = Ψ a * δ u)
    (hQ_int : ∀ a : A, ι_E a ∈ Q.integers)
    (hQ_val : ∀ a : A, Q.valuation (ι_E a - algebraMap K E_K (Ψ a)) < 1)
    (hder : ∀ b : A,
      (Q.laurentSeriesExpansion hQ ht_Q (derivativeOfSeparating htr (ι_E b))).coeff 0 * derK a_Q =
        derK (Ψ b))
    (c : K_f) (μ : Ω[A⁄R]) :
    (Q.laurentSeriesExpansion hQ ht_Q
        ((kaehlerBasisOfSeparating htr).coord ()
          (kaehlerBaseChangeMap (K := K_f) (E := K) ι_E
            ((1 : K) ⊗ₜ[K_f] (c ⊗ₜ[R] μ))))).coeff 0 * derK a_Q =
      algebraMap K_f K c * δ μ := by
  have hexp_mul : ∀ x y : E_K,
      Q.laurentSeriesExpansion hQ ht_Q (x * y) =
        Q.laurentSeriesExpansion hQ ht_Q x * Q.laurentSeriesExpansion hQ ht_Q y :=
    (Q.laurentSeriesExpansion hQ ht_Q).map_mul'
  have hexp_add : ∀ x y : E_K,
      Q.laurentSeriesExpansion hQ ht_Q (x + y) =
        Q.laurentSeriesExpansion hQ ht_Q x + Q.laurentSeriesExpansion hQ ht_Q y :=
    (Q.laurentSeriesExpansion hQ ht_Q).map_add'
  have hexp_zero : Q.laurentSeriesExpansion hQ ht_Q 0 = 0 :=
    (Q.laurentSeriesExpansion hQ ht_Q).toRingHom.map_zero
  have hmem : μ ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨b, rfl⟩
    rw [kaehlerBaseChangeMap_tmul_D, one_mul, ← algebraMap_smul E_K, LinearMap.map_smul,
      coord_kaehlerD_eq_derivativeOfSeparating, smul_eq_mul,
      hexp_mul, AlgHom.commutes,
      TauCeti.LaurentSeries.coeff_algebraMap_mul, mul_assoc, hder b, hδ_D b]
  · rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, LinearMap.map_zero, LinearMap.map_zero,
      hexp_zero, HahnSeries.coeff_zero, zero_mul, map_zero, mul_zero]
  · intro u v _ _ hu hv
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add,
      hexp_add, HahnSeries.coeff_add, add_mul, map_add, mul_add, hu, hv]
  · intro a u _ hu
    rw [kaehlerBaseChangeMap_tmul_smul, LinearMap.map_smul, smul_eq_mul, hδ_smul]
    have hsm_int := kaehlerBaseChangeMap_coord_mem_integers ι_E ht_Q htr hQ_int c u
    rw [coeff_zero_laurentSeriesExpansion_mul hQ ht_Q (hQ_int a) hsm_int, mul_assoc, hu,
      coeff_zero_laurentSeriesExpansion_of_valuation_sub_lt_one hQ ht_Q (hQ_val a),
      ← mul_assoc, mul_comm (Ψ a), mul_assoc]

/-- **Universal Kähler-to-Weil Laurent Evaluation Theorem**: for any regular Weil differential
`ω := kaehlerToWeilDiff ... ω_alg` coming from `ω_alg : K_f ⊗[R] Ω[A⁄R]` on
`E_K = FractionRing (FormalLaurentCharZero L ⊗[L] F₀)`, and ANY affine degree-one place `Q`
centered at `φ : A →ₐ[R] LaurentSeries L`,
`weilDiffLeadingCoeff ... ht_Q ω * derK a_Q` equals the Laurent pullback of `ω_alg` along `φ`.
-/
theorem weilDiffLeadingCoeff_mul_derK_eq_kaehlerBaseChangeToLaurentDerivOver
    {R K_f A : Type*} {L : Type u} {F₀ : Type*} [CommRing R] [Field K_f] [CommRing A]
    [Field L] [CharZero L] [Field F₀] [Algebra R A] [Algebra R K_f] [Algebra K_f L]
    [Algebra R L] [IsScalarTower R K_f L] [Algebra L F₀] [Algebra R F₀]
    [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (ι_F₀ : A →ₐ[R] F₀)
    (hι_R : ∀ r : R, algebraMap L F₀ (algebraMap R L r) = algebraMap R F₀ r)
    (φ : A →ₐ[R] LaurentSeries L)
    {Q : Place (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    (hQ : Q.degree = 1)
    (hQ_center : ∀ a : A,
      algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _ ((1 : FormalLaurentCharZero L) ⊗ₜ[L] ι_F₀ a) ∈
        Q.integers ∧
      Q.valuation
          (algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _
              ((1 : FormalLaurentCharZero L) ⊗ₜ[L] ι_F₀ a) -
            algebraMap (FormalLaurentCharZero L) _
              (algebraMap (LaurentSeries L) (FormalLaurentCharZero L) (φ a))) < 1)
    {x_Q : F₀} {a_Q : FormalLaurentCharZero L}
    (ht_Q : Q.ord (algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _
        ((1 : FormalLaurentCharZero L) ⊗ₜ[L] x_Q) -
      algebraMap (FormalLaurentCharZero L) _ a_Q) = 1)
    (ω_alg : K_f ⊗[R] Ω[A⁄R])
    (hω_reg :
      let K := FormalLaurentCharZero L
      let E_K := FractionRing (K ⊗[L] F₀)
      let _ : Algebra K_f K := ((algebraMap L K).comp (algebraMap K_f L)).toAlgebra
      let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
      have _ : IsScalarTower R K_f K :=
        IsScalarTower.of_algebraMap_eq fun r ↦ by
          change algebraMap L K (algebraMap R L r) =
            algebraMap L K (algebraMap K_f L (algebraMap R K_f r))
          rw [← IsScalarTower.algebraMap_apply R K_f L]
      let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
      (kaehlerToWeilDiff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
        (liftAlgHomToConstExt ι_F₀ hι_R) ω_alg : Module.Dual K _) ∈
        weilDifferentialFiltration (0 : Divisor K E_K)) :
    let K := FormalLaurentCharZero L
    let _ : Algebra K_f K := ((algebraMap L K).comp (algebraMap K_f L)).toAlgebra
    let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
    have _ : IsScalarTower R K_f K :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        change algebraMap L K (algebraMap R L r) =
          algebraMap L K (algebraMap K_f L (algebraMap R K_f r))
        rw [← IsScalarTower.algebraMap_apply R K_f L]
    let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
    weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed hQ ht_Q
        (kaehlerToWeilDiff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
          (liftAlgHomToConstExt ι_F₀ hι_R) ω_alg) *
      formalLaurentCharZeroDeriv L a_Q =
    algebraMap (LaurentSeries L) K (kaehlerBaseChangeToLaurentDerivOver φ ω_alg) := by
  let K := FormalLaurentCharZero L
  let E_K := FractionRing (K ⊗[L] F₀)
  let _ : Algebra K_f K := ((algebraMap L K).comp (algebraMap K_f L)).toAlgebra
  let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
  have _ : IsScalarTower R K_f K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap L K (algebraMap R L r) =
        algebraMap L K (algebraMap K_f L (algebraMap R K_f r))
      rw [← IsScalarTower.algebraMap_apply R K_f L]
  let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
  let ι_E : A →ₐ[R] E_K := liftAlgHomToConstExt ι_F₀ hι_R
  dsimp only
  let _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hFE₀
  let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE₀ ht_Q).2
  let _ := Q.isSeparable_residueField_of_degree_eq_one hQ
  let htr := Q.transcendental_of_ord_ne_zero (by rw [ht_Q]; exact one_ne_zero)
  rw [weilDiffLeadingCoeff_mul_derK_eq_laurentCoeff_zero hF₀ hFE₀
    isIntegrallyClosedIn_of_isAlgClosed (formalLaurentCharZeroDeriv L) hQ ht_Q _ hω_reg,
    kaehlerToWeilDiff_eq_of_separating hFE₀ isIntegrallyClosedIn_of_isAlgClosed ι_E ω_alg htr,
    coord_kaehlerDifferentialEquivWeilDifferentialOfSeparating]
  have hQ_int : ∀ a : A, ι_E a ∈ Q.integers := fun a ↦ by
    dsimp only [ι_E]; rw [liftAlgHomToConstExt_apply]; exact (hQ_center a).1
  have hQ_val : ∀ a : A,
      Q.valuation (ι_E a - algebraMap K E_K (algebraMap (LaurentSeries L) K (φ a))) < 1 :=
    fun a ↦ by dsimp only [ι_E]; rw [liftAlgHomToConstExt_apply]; exact (hQ_center a).2
  have hexp_add : ∀ x y : E_K,
      Q.laurentSeriesExpansion hQ ht_Q (x + y) =
        Q.laurentSeriesExpansion hQ ht_Q x + Q.laurentSeriesExpansion hQ ht_Q y :=
    (Q.laurentSeriesExpansion hQ ht_Q).map_add'
  clear hω_reg
  induction ω_alg using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [TensorProduct.tmul_add (m := (1 : K)) u₁ u₂, LinearMap.map_add, LinearMap.map_add,
      hexp_add, HahnSeries.coeff_add, add_mul, LinearMap.map_add, RingHom.map_add, ih₁, ih₂]
  | tmul c ω₀ =>
    rw [kaehlerBaseChangeToLaurentDerivOver_tmul]
    let Ψ : A →+* K := (algebraMap (LaurentSeries L) K).comp φ.toRingHom
    let δ : Ω[A⁄R] →+ K :=
      (algebraMap (LaurentSeries L) K).toAddMonoidHom.comp
        (kaehlerToLaurentDerivOver φ).toAddMonoidHom
    have hmain := coeff_zero_kaehlerBaseChangeMap_mul_derK (formalLaurentCharZeroDeriv L) ι_E
      hQ ht_Q htr a_Q Ψ δ
      (fun b ↦ by
        change algebraMap (LaurentSeries L) K (kaehlerToLaurentDerivOver φ
          (KaehlerDifferential.D R A b)) = _
        rw [kaehlerToLaurentDerivOver_D]
        exact (formalLaurentCharZeroDeriv_algebraMap L (φ b)).symm)
      (fun a u ↦ by
        change algebraMap (LaurentSeries L) K (kaehlerToLaurentDerivOver φ (a • u)) = _
        rw [kaehlerToLaurentDerivOver_smul, RingHom.map_mul]; rfl)
      hQ_int hQ_val
      (fun b ↦ by
        dsimp only [ι_E]; rw [liftAlgHomToConstExt_apply]
        exact coeff_zero_derivativeOfSeparating_mul_derK hF₀ hFE₀ (formalLaurentCharZeroDeriv L)
          hQ ht_Q (hQ_center b).2)
      c ω₀
    rw [hmain]
    change algebraMap L K (algebraMap K_f L c) *
        algebraMap (LaurentSeries L) K (kaehlerToLaurentDerivOver φ ω₀) =
      algebraMap (LaurentSeries L) K (c • kaehlerToLaurentDerivOver φ ω₀)
    rw [← algebraMap_smul L c, ← HahnSeries.C_mul_eq_smul, RingHom.map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply L (LaurentSeries L) K]
    congr 1
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    rfl

/-- **Unconditional Power-Series Kähler-to-Weil Evaluation (Component 2 Core)**: for any regular
Weil differential `ω := kaehlerToWeilDiff ... ω_alg` with uniform `ℓ`-denominator bound
`(ℓ : K_f) ^ B₀ • ω_alg = 1 ⊗ₜ[R] ω₀` (`ℓ ≠ 0`), and ANY affine degree-one place `Q` centered at a
`W⟦X⟧`-valued point `φ_Q : A →ₐ[R] W⟦X⟧` via `powerSeriesToFormalLaurentCharZero L`,
`weilDiffLeadingCoeff ... ht_Q ω * formalLaurentCharZeroDeriv L a_Q` equals
`powerSeriesToFormalLaurentCharZero L (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q ω_alg)`.
-/
theorem weilDiffLeadingCoeff_mul_derK_eq_kaehlerBaseChangeToPowerSeriesDerivOver
    {R K_f A W : Type*} {L : Type u} {F₀ : Type*} [CommRing R] [Field K_f] [CommRing A]
    [CommRing W] [Field L] [CharZero L] [Field F₀]
    [Algebra R A] [Algebra R K_f] [Algebra R W] [Algebra K_f L] [Algebra R L]
    [IsScalarTower R K_f L] [Algebra L F₀] [Algebra R F₀]
    [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (φ_W : W →+* L) (hφ_R : ∀ r : R, φ_W (algebraMap R W r) = algebraMap R L r)
    (ι_F₀ : A →ₐ[R] F₀)
    (hι_R : ∀ r : R, algebraMap L F₀ (algebraMap R L r) = algebraMap R F₀ r)
    (φ_Q : A →ₐ[R] W⟦X⟧)
    {Q : Place (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    (hQ : Q.degree = 1)
    (hQ_center : ∀ a : A,
      algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _ ((1 : FormalLaurentCharZero L) ⊗ₜ[L] ι_F₀ a) ∈
        Q.integers ∧
      Q.valuation
          (algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _
              ((1 : FormalLaurentCharZero L) ⊗ₜ[L] ι_F₀ a) -
            algebraMap (FormalLaurentCharZero L) _
              (powerSeriesToFormalLaurentCharZero L (PowerSeries.map φ_W (φ_Q a)))) < 1)
    {x_Q : F₀} {a_Q : FormalLaurentCharZero L}
    (ht_Q : Q.ord (algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _
        ((1 : FormalLaurentCharZero L) ⊗ₜ[L] x_Q) -
      algebraMap (FormalLaurentCharZero L) _ a_Q) = 1)
    {ω_alg : K_f ⊗[R] Ω[A⁄R]} {ℓ B₀ : ℕ} (hℓ0 : ℓ ≠ 0) {ω₀ : Ω[A⁄R]}
    (hω₀ : (ℓ : K_f) ^ B₀ • ω_alg = 1 ⊗ₜ[R] ω₀)
    (hω_reg :
      let K := FormalLaurentCharZero L
      let E_K := FractionRing (K ⊗[L] F₀)
      let _ : Algebra K_f K := ((algebraMap L K).comp (algebraMap K_f L)).toAlgebra
      let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
      have _ : IsScalarTower R K_f K :=
        IsScalarTower.of_algebraMap_eq fun r ↦ by
          change algebraMap L K (algebraMap R L r) =
            algebraMap L K (algebraMap K_f L (algebraMap R K_f r))
          rw [← IsScalarTower.algebraMap_apply R K_f L]
      let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
      (kaehlerToWeilDiff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
        (liftAlgHomToConstExt ι_F₀ hι_R) ω_alg : Module.Dual K _) ∈
        weilDifferentialFiltration (0 : Divisor K E_K)) :
    let K := FormalLaurentCharZero L
    let _ : Algebra K_f K := ((algebraMap L K).comp (algebraMap K_f L)).toAlgebra
    let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
    have _ : IsScalarTower R K_f K :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        change algebraMap L K (algebraMap R L r) =
          algebraMap L K (algebraMap K_f L (algebraMap R K_f r))
        rw [← IsScalarTower.algebraMap_apply R K_f L]
    let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
    weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed hQ ht_Q
        (kaehlerToWeilDiff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
          (liftAlgHomToConstExt ι_F₀ hι_R) ω_alg) *
      formalLaurentCharZeroDeriv L a_Q =
    powerSeriesToFormalLaurentCharZero L
      (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q ω_alg) := by
  let K := FormalLaurentCharZero L
  let E_K := FractionRing (K ⊗[L] F₀)
  let _ : Algebra K_f K := ((algebraMap L K).comp (algebraMap K_f L)).toAlgebra
  let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
  have _ : IsScalarTower R K_f K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap L K (algebraMap R L r) =
        algebraMap L K (algebraMap K_f L (algebraMap R K_f r))
      rw [← IsScalarTower.algebraMap_apply R K_f L]
  let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
  let ι_E : A →ₐ[R] E_K := liftAlgHomToConstExt ι_F₀ hι_R
  dsimp only
  let _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hFE₀
  let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE₀ ht_Q).2
  let _ := Q.isSeparable_residueField_of_degree_eq_one hQ
  let htr := Q.transcendental_of_ord_ne_zero (by rw [ht_Q]; exact one_ne_zero)
  have hpow_ne : (ℓ : K) ^ B₀ ≠ 0 := pow_ne_zero B₀ (Nat.cast_ne_zero.mpr hℓ0)
  apply mul_left_cancel₀ hpow_ne
  rw [weilDiffLeadingCoeff_mul_derK_eq_laurentCoeff_zero hF₀ hFE₀
    isIntegrallyClosedIn_of_isAlgClosed (formalLaurentCharZeroDeriv L) hQ ht_Q _ hω_reg,
    kaehlerToWeilDiff_eq_of_separating hFE₀ isIntegrallyClosedIn_of_isAlgClosed ι_E ω_alg htr,
    coord_kaehlerDifferentialEquivWeilDifferentialOfSeparating]
  have hnsmul_ω : (ℓ ^ B₀ : ℕ) • ω_alg = 1 ⊗ₜ[R] ω₀ := by
    rw [← Nat.cast_smul_eq_nsmul K_f, Nat.cast_pow, hω₀]
  have hQ_int : ∀ a : A, ι_E a ∈ Q.integers := fun a ↦ by
    dsimp only [ι_E]; rw [liftAlgHomToConstExt_apply]; exact (hQ_center a).1
  have hQ_val : ∀ a : A,
      Q.valuation (ι_E a -
        algebraMap K E_K (powerSeriesToFormalLaurentCharZero L (PowerSeries.map φ_W (φ_Q a)))) <
          1 := fun a ↦ by
    dsimp only [ι_E]; rw [liftAlgHomToConstExt_apply]; exact (hQ_center a).2
  have hLHS : (ℓ : K) ^ B₀ * ((Q.laurentSeriesExpansion hQ ht_Q
        ((kaehlerBasisOfSeparating htr).coord ()
          (kaehlerBaseChangeMap (K := K_f) (E := K) ι_E ((1 : K) ⊗ₜ[K_f] ω_alg)))).coeff 0 *
        formalLaurentCharZeroDeriv L a_Q) =
      (Q.laurentSeriesExpansion hQ ht_Q
        ((kaehlerBasisOfSeparating htr).coord ()
          (kaehlerBaseChangeMap (K := K_f) (E := K) ι_E
            ((1 : K) ⊗ₜ[K_f] (1 ⊗ₜ[R] ω₀))))).coeff 0 *
        formalLaurentCharZeroDeriv L a_Q := by
    have hcoeff_nsmul : ∀ (n : ℕ) (S : K⸨X⸩), n • S.coeff 0 = (n • S).coeff 0 := fun n S ↦ by
      rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, HahnSeries.coeff_smul]
    have hns_exp : ∀ (n : ℕ) (x : E_K),
        n • Q.laurentSeriesExpansion hQ ht_Q x = Q.laurentSeriesExpansion hQ ht_Q (n • x) :=
      fun n x ↦ ((Q.laurentSeriesExpansion hQ ht_Q).toRingHom.toAddMonoidHom.map_nsmul n x).symm
    have hns_coord : ∀ (n : ℕ) (x : Ω[E_K⁄K]),
        n • (kaehlerBasisOfSeparating htr).coord () x =
          (kaehlerBasisOfSeparating htr).coord () (n • x) :=
      fun n x ↦ (((kaehlerBasisOfSeparating htr).coord ()).toAddMonoidHom.map_nsmul n x).symm
    have hns_bc : ∀ (n : ℕ) (x : K ⊗[K_f] (K_f ⊗[R] Ω[A⁄R])),
        n • kaehlerBaseChangeMap (K := K_f) (E := K) ι_E x =
          kaehlerBaseChangeMap (K := K_f) (E := K) ι_E (n • x) :=
      fun n x ↦ ((kaehlerBaseChangeMap (K := K_f) (E := K) ι_E).toAddMonoidHom.map_nsmul n x).symm
    have hns_tmul : (ℓ ^ B₀ : ℕ) • ((1 : K) ⊗ₜ[K_f] ω_alg) = (1 : K) ⊗ₜ[K_f] (1 ⊗ₜ[R] ω₀) := by
      rw [← Nat.cast_smul_eq_nsmul K_f, ← TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul,
        hnsmul_ω]
    rw [← mul_assoc, ← Nat.cast_pow, ← nsmul_eq_mul, hcoeff_nsmul, hns_exp, hns_coord, hns_bc,
      hns_tmul]
  have hRHS : (ℓ : K) ^ B₀ *
        powerSeriesToFormalLaurentCharZero L
          (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q ω_alg) =
      powerSeriesToFormalLaurentCharZero L
        (PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver φ_Q ω₀)) := by
    have hns_ps : ∀ (n : ℕ) (x : K_f ⊗[R] Ω[A⁄R]),
        n • kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q x =
          kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q (n • x) :=
      fun n x ↦ ((kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q).toAddMonoidHom.map_nsmul
        n x).symm
    rw [← Nat.cast_pow, ← nsmul_eq_mul, ← map_nsmul (powerSeriesToFormalLaurentCharZero L),
      hns_ps, hnsmul_ω, kaehlerBaseChangeToPowerSeriesDerivOver_tmul, one_smul]
  rw [hLHS, hRHS]
  let Ψ : A →+* K :=
    ((powerSeriesToFormalLaurentCharZero L).comp (PowerSeries.map φ_W)).comp φ_Q.toRingHom
  let δ : Ω[A⁄R] →+ K :=
    ((powerSeriesToFormalLaurentCharZero L).comp (PowerSeries.map φ_W)).toAddMonoidHom.comp
      (kaehlerToPowerSeriesDerivOver φ_Q).toAddMonoidHom
  have hmain := coeff_zero_kaehlerBaseChangeMap_mul_derK (formalLaurentCharZeroDeriv L) ι_E
    hQ ht_Q htr a_Q Ψ δ
    (fun b ↦ by
      change powerSeriesToFormalLaurentCharZero L
        (PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver φ_Q
          (KaehlerDifferential.D R A b))) = _
      rw [kaehlerToPowerSeriesDerivOver_D, powerSeries_map_derivative]
      exact (formalLaurentCharZeroDeriv_powerSeries L (PowerSeries.map φ_W (φ_Q b))).symm)
    (fun a u ↦ by
      change powerSeriesToFormalLaurentCharZero L
        (PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver φ_Q (a • u))) = _
      rw [kaehlerToPowerSeriesDerivOver_smul, RingHom.map_mul, RingHom.map_mul]; rfl)
    hQ_int hQ_val
    (fun b ↦ by
      dsimp only [ι_E]; rw [liftAlgHomToConstExt_apply]
      exact coeff_zero_derivativeOfSeparating_mul_derK hF₀ hFE₀ (formalLaurentCharZeroDeriv L)
        hQ ht_Q (hQ_center b).2)
    (1 : K_f) ω₀
  rw [map_one, one_mul] at hmain
  exact hmain

/-- `R`-algebra endomorphism `q ↦ q ^ m` (`LaurentSeries.expand L m`) on `LaurentSeries L`. -/
noncomputable def laurentExpandAlgHom {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (m : ℕ+) : LaurentSeries L →ₐ[R] LaurentSeries L where
  __ := (LaurentSeries.expand L m).toRingHom
  commutes' r := by
    change LaurentSeries.expand L m (algebraMap R (LaurentSeries L) r) =
      algebraMap R (LaurentSeries L) r
    ext n
    by_cases h0 : n = 0
    · subst h0
      have hmul : (0 : ℤ) = (m : ℕ) * (0 : ℤ) := by simp
      rw [hmul, LaurentSeries.coeff_expand_mul]
      rfl
    · by_cases hd : ((m : ℕ) : ℤ) ∣ n
      · obtain ⟨k, rfl⟩ := hd
        rw [LaurentSeries.coeff_expand_mul]
        have hk0 : k ≠ 0 := fun h ↦ h0 (by simp [h])
        simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C, h0, hk0]
      · rw [LaurentSeries.coeff_expand_of_not_dvd m _ hd]
        simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C, h0]

/-- Formal derivative chain rule for `LaurentSeries.expand L m`:
`(expand m f)' = expand m (f') * (m · X^{m-1})`. -/
theorem laurentSeries_derivative_expand {L : Type*} [Field L] (m : ℕ+) (f : LaurentSeries L) :
    LaurentSeries.derivative L (LaurentSeries.expand L m f) =
      LaurentSeries.expand L m (LaurentSeries.derivative L f) *
        HahnSeries.single ((m : ℤ) - 1) (m : L) := by
  ext n
  rw [LaurentSeries.coeff_derivative, mul_comm, HahnSeries.coeff_single_mul]
  by_cases hd : ((m : ℕ) : ℤ) ∣ (n + 1)
  · obtain ⟨k, hk⟩ := hd
    have hsub : n - ((m : ℤ) - 1) = (m : ℕ) * (k - 1) := by
      have : n + 1 = (m : ℤ) * k := by simpa using hk
      linarith
    rw [hk, LaurentSeries.coeff_expand_mul, hsub, LaurentSeries.coeff_expand_mul,
      LaurentSeries.coeff_derivative, show k - 1 + 1 = k by ring]
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; ring
  · have hd' : ¬ ((m : ℕ) : ℤ) ∣ (n - ((m : ℤ) - 1)) := by
      intro ⟨k, hk⟩
      apply hd
      refine ⟨k + 1, ?_⟩
      have : n - ((m : ℤ) - 1) = (m : ℤ) * k := by simpa using hk
      linarith
    rw [LaurentSeries.coeff_expand_of_not_dvd m _ hd,
      LaurentSeries.coeff_expand_of_not_dvd m _ hd']
    simp

/-- **Laurent Expansion Chain Rule for Kähler Pullbacks**: composing `φ : A →ₐ[R] LaurentSeries L`
with `q ↦ q ^ m` pulls `ω_alg` back by `expand m (h) * (m · q^{m-1})`. -/
theorem kaehlerBaseChangeToLaurentDerivOver_comp_expand {R K_f A L : Type*} [CommRing R]
    [Field K_f] [CommRing A] [Field L] [Algebra R A] [Algebra R K_f] [Algebra K_f L] [Algebra R L]
    [IsScalarTower R K_f L] (φ : A →ₐ[R] LaurentSeries L) (m : ℕ+) (ω_alg : K_f ⊗[R] Ω[A⁄R]) :
    kaehlerBaseChangeToLaurentDerivOver ((laurentExpandAlgHom m).comp φ) ω_alg =
      LaurentSeries.expand L m (kaehlerBaseChangeToLaurentDerivOver φ ω_alg) *
        HahnSeries.single ((m : ℤ) - 1) (m : L) := by
  induction ω_alg using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, map_add, add_mul, ih₁, ih₂]
  | tmul c ω₀ =>
    rw [kaehlerBaseChangeToLaurentDerivOver_tmul, kaehlerBaseChangeToLaurentDerivOver_tmul]
    have hω : kaehlerToLaurentDerivOver ((laurentExpandAlgHom m).comp φ) ω₀ =
        LaurentSeries.expand L m (kaehlerToLaurentDerivOver φ ω₀) *
          HahnSeries.single ((m : ℤ) - 1) (m : L) := by
      have hmem : ω₀ ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨a, rfl⟩
        rw [kaehlerToLaurentDerivOver_D, kaehlerToLaurentDerivOver_D]
        exact laurentSeries_derivative_expand m (φ a)
      · simp
      · intro u v _ _ hu hv; rw [map_add, map_add, map_add, add_mul, hu, hv]
      · intro a u _ hu
        rw [kaehlerToLaurentDerivOver_smul, kaehlerToLaurentDerivOver_smul, map_mul, hu, mul_assoc]
        rfl
    rw [hω, ← algebraMap_smul L c, ← algebraMap_smul L c, ← smul_mul_assoc]
    congr 1
    ext n
    by_cases hd : ((m : ℕ) : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hd
      simp [LaurentSeries.coeff_expand_mul]
    · simp [LaurentSeries.coeff_expand_of_not_dvd m _ hd]

/-- On a power series `P : L⟦X⟧`, `expand m P * (m · X^{m-1})` coincides with the power series
`P.subst (X ^ m) * d⁄dX (X ^ m)`. -/
theorem laurentExpand_ofPowerSeries_mul_deriv {L : Type*} [Field L] (m : ℕ+) (P : L⟦X⟧) :
    LaurentSeries.expand L m (HahnSeries.ofPowerSeries ℤ L P) *
        HahnSeries.single ((m : ℤ) - 1) (m : L) =
      HahnSeries.ofPowerSeries ℤ L (P.subst (PowerSeries.X ^ (m : ℕ)) *
        d⁄dX (PowerSeries.X ^ (m : ℕ))) := by
  have hm0 : (m : ℕ) ≠ 0 := m.ne_zero
  have hexp : LaurentSeries.expand L m (HahnSeries.ofPowerSeries ℤ L P) =
      HahnSeries.ofPowerSeries ℤ L (P.subst (PowerSeries.X ^ (m : ℕ))) := by
    rw [← PowerSeries.expand_apply (m : ℕ) hm0 P]
    ext n
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff]
      by_cases hd : (m : ℕ) ∣ k
      · obtain ⟨j, rfl⟩ := hd
        rw [PowerSeries.coeff_expand_mul, Nat.cast_mul, LaurentSeries.coeff_expand_mul,
          HahnSeries.ofPowerSeries_apply_coeff]
      · have hdZ : ¬ ((m : ℕ) : ℤ) ∣ (k : ℤ) := fun h ↦ hd (Int.ofNat_dvd.mp h)
        rw [PowerSeries.coeff_expand_of_not_dvd (m : ℕ) hm0 P hd,
          LaurentSeries.coeff_expand_of_not_dvd m _ hdZ]
    | negSucc k =>
      have hR : (HahnSeries.ofPowerSeries ℤ L (PowerSeries.expand (m : ℕ) hm0 P)).coeff
          (Int.negSucc k) = 0 :=
        (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) _ (Int.negSucc_lt_zero k)
      rw [hR]
      by_cases hd : ((m : ℕ) : ℤ) ∣ Int.negSucc k
      · obtain ⟨j, hj⟩ := hd
        rw [hj, LaurentSeries.coeff_expand_mul]
        have hjneg : j < 0 := by nlinarith [m.pos, Int.negSucc_lt_zero k]
        exact (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨P, rfl⟩) j hjneg
      · exact LaurentSeries.coeff_expand_of_not_dvd m _ hd
  have hder : HahnSeries.single ((m : ℤ) - 1) (m : L) =
      HahnSeries.ofPowerSeries ℤ L (d⁄dX (PowerSeries.X ^ (m : ℕ))) := by
    rw [PowerSeries.derivative_X_pow]
    ext n
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, HahnSeries.coeff_single]
      have hm1 : ((m : ℤ) - 1) = (((m : ℕ) - 1 : ℕ) : ℤ) := by
        have := m.pos; omega
      rw [hm1, Int.ofNat_inj]
      split_ifs <;> simp
    | negSucc k =>
      have h0 : (HahnSeries.ofPowerSeries ℤ L
          (PowerSeries.C (m : L) * (PowerSeries.X : L⟦X⟧) ^ ((m : ℕ) - 1))).coeff
          (Int.negSucc k) = 0 :=
        (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) _ (Int.negSucc_lt_zero k)
      rw [h0, HahnSeries.coeff_single_of_ne]
      have := m.pos; omega
  rw [hexp, hder, map_mul]

/-- Any positive power `X ^ n` (`n ≠ 0`) has zero constant term and hence admits power-series
substitution. -/
theorem hasSubst_X_pow {W : Type*} [CommRing W] {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.HasSubst ((PowerSeries.X : W⟦X⟧) ^ n) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hn])

/-- **Unconditional Formal Tate Cusp Eigen-Pairing Formula (`powerSeriesToFormalLaurentCharZero`)**:
given a `K_f`-rational differential `ω_alg` with uniform `ℓ`-denominator bound `B₀` whose
pullback along `φ_tate : A →ₐ[R] W⟦X⟧` equals the newform power series `∑ a_{k+1}(f) q^k`, a
positive scaling `m : ℕ+`, a place `Q_m` centered at `(substAlgHom (X ^ m)) ∘ φ_tate`, a constant
cusp place `Q_inf` (`derK (a_unif Q_inf) = 0`), and an adjoint correspondence `T` acting on `ω` with
eigenvalue `N₁`, we obtain the exact horizontal pairing formula for
`T.divEnd (ofPoint Q_m - ofPoint Q_inf)`. -/
theorem horizontalDivisorPairing_tateCusp_eigen
    {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] (f : HeckeRing.GL2.Newform N 2)
    {A W : Type*} {L F₀ : Type} [CommRing A] [CommRing W] [Field L] [CharZero L] [Field F₀]
    [Algebra (CoeffRingAtPrime f ℓ) A] [Algebra (CoeffRingAtPrime f ℓ) W]
    [Algebra (TauCeti.CoefficientField f) L] [Algebra L F₀]
    [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (φ_W : W →+* L)
    (hφ_R : ∀ r : CoeffRingAtPrime f ℓ,
      φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
        algebraMap (TauCeti.CoefficientField f) L (coeffRingAtPrimeHom f ℓ r))
    (x_unif : Place (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) → F₀)
    (a_unif : Place (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) → FormalLaurentCharZero L)
    (ht_unif : ∀ Q : Place (FormalLaurentCharZero L)
        (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)),
      Q.ord (algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _
        ((1 : FormalLaurentCharZero L) ⊗ₜ[L] x_unif Q) -
      algebraMap (FormalLaurentCharZero L) _ (a_unif Q)) = 1) :
    let R := CoeffRingAtPrime f ℓ
    let K_f := TauCeti.CoefficientField f
    let K := FormalLaurentCharZero L
    let E_K := FractionRing (K ⊗[L] F₀)
    let _ : Algebra R K_f := (coeffRingAtPrimeHom f ℓ).toAlgebra
    let _ : Algebra R L := ((algebraMap K_f L).comp (coeffRingAtPrimeHom f ℓ)).toAlgebra
    let _ : IsScalarTower R K_f L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra R F₀ := ((algebraMap L F₀).comp (algebraMap R L)).toAlgebra
    let _ : Algebra K_f K := ((algebraMap L K).comp (algebraMap K_f L)).toAlgebra
    let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
    let _ : IsScalarTower R K_f K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
    ∀ (ι_F₀ : A →ₐ[R] F₀) (φ_tate : A →ₐ[R] W⟦X⟧) (ω_alg : K_f ⊗[R] Ω[A⁄R])
      {B₀ : ℕ} {ω₀ : Ω[A⁄R]},
      (ℓ : K_f) ^ B₀ • ω_alg = 1 ⊗ₜ[R] ω₀ →
      let ω := kaehlerToWeilDiff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
        (liftAlgHomToConstExt ι_F₀ (fun _ ↦ rfl)) ω_alg
      (ω : Module.Dual K _) ∈ weilDifferentialFiltration (0 : Divisor K E_K) →
      kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_tate ω_alg =
        PowerSeries.map φ_W (PowerSeries.mk fun k ↦
          algebraMap R W (algebraMap (𝓞 K_f) R
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))) →
      ∀ (m : ℕ+) (Q_m Q_inf : Place K E_K),
        (∀ a : A,
          algebraMap (K ⊗[L] F₀) E_K ((1 : K) ⊗ₜ[L] ι_F₀ a) ∈ Q_m.integers ∧
          Q_m.valuation (algebraMap (K ⊗[L] F₀) E_K ((1 : K) ⊗ₜ[L] ι_F₀ a) -
            algebraMap K E_K (powerSeriesToFormalLaurentCharZero L
              (PowerSeries.map φ_W
                ((((PowerSeries.substAlgHom (hasSubst_X_pow (W := W) m.ne_zero)).restrictScalars
                  R).comp φ_tate) a)))) < 1) →
        formalLaurentCharZeroDeriv L (a_unif Q_inf) = 0 →
        ∀ (T : HorizontalPairingAdjoint hF₀ hFE₀ (formalLaurentCharZeroDeriv L)
            x_unif a_unif ht_unif) (N₁ : ℕ),
          T.diffEnd ω = (N₁ : K) • ω →
          horizontalDivisorPairing hFE₀ (formalLaurentCharZeroDeriv L) x_unif a_unif ht_unif ω
              (T.divEnd (WeilDivisor.ofPoint Q_m - WeilDivisor.ofPoint Q_inf)) =
            powerSeriesToFormalLaurentCharZero L ((N₁ : L) •
              ((PowerSeries.map φ_W (PowerSeries.mk fun k ↦
                algebraMap R W
                  (algebraMap (𝓞 K_f) R
                    (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))))).subst
                      (PowerSeries.X ^ (m : ℕ)) *
                d⁄dX (PowerSeries.X ^ (m : ℕ)))) := by
  intro R K_f K E_K _ _ _ _ _ _ _ _ ι_F₀ φ_tate ω_alg B₀ ω₀ hω₀ ω hω_reg hqexp m Q_m Q_inf
    hQm hQinf T N₁ heig
  rw [T.pairing_eigen hω_reg heig, map_sub, horizontalDivisorPairing_ofPoint,
    horizontalDivisorPairing_ofPoint, hQinf, mul_zero, sub_zero]
  have hm0 : PowerSeries.constantCoeff ((PowerSeries.X : W⟦X⟧) ^ (m : ℕ)) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow m.ne_zero]
  have heval := weilDiffLeadingCoeff_mul_derK_eq_kaehlerBaseChangeToPowerSeriesDerivOver
    hF₀ hFE₀ φ_W hφ_R ι_F₀ (fun _ ↦ rfl)
    (((PowerSeries.substAlgHom (hasSubst_X_pow (W := W) m.ne_zero)).restrictScalars R).comp φ_tate)
    (Q_m.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) hQm (ht_unif Q_m)
    (Fact.out : ℓ.Prime).ne_zero hω₀ hω_reg
  dsimp only at heval
  rw [show kaehlerToWeilDiff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
    (liftAlgHomToConstExt ι_F₀ (fun _ ↦ rfl)) ω_alg = ω from rfl] at heval
  rw [heval, kaehlerBaseChangeToPowerSeriesDerivOver_comp_subst φ_W hφ_R φ_tate hm0 ω_alg,
    hqexp, map_pow, PowerSeries.map_X, ← nsmul_eq_mul,
    ← map_nsmul (powerSeriesToFormalLaurentCharZero L), ← Nat.cast_smul_eq_nsmul L]

/-- **Simultaneous Unconditional Discharge of `hcusp_q` and `hcusp_s`** for
`FormalTubeLifting.coleman_edixhoven_weight_two_of_laurent_kaehler`: applying
`horizontalDivisorPairing_tateCusp_eigen` at `m = e` and `m = e * ℓ ^ (4 * Nat.totient M)`
produces both formal Tate cusp pairing identities simultaneously. -/
theorem horizontalDivisorPairing_tateCusp_pair_eigen
    {N M ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] (f : HeckeRing.GL2.Newform N 2)
    {A W : Type*} {L F₀ : Type} [CommRing A] [CommRing W] [Field L] [CharZero L] [Field F₀]
    [Algebra (CoeffRingAtPrime f ℓ) A] [Algebra (CoeffRingAtPrime f ℓ) W]
    [Algebra (TauCeti.CoefficientField f) L] [Algebra L F₀]
    [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (φ_W : W →+* L)
    (hφ_R : ∀ r : CoeffRingAtPrime f ℓ,
      φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
        algebraMap (TauCeti.CoefficientField f) L (coeffRingAtPrimeHom f ℓ r))
    (x_unif : Place (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) → F₀)
    (a_unif : Place (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) → FormalLaurentCharZero L)
    (ht_unif : ∀ Q : Place (FormalLaurentCharZero L)
        (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)),
      Q.ord (algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _
        ((1 : FormalLaurentCharZero L) ⊗ₜ[L] x_unif Q) -
      algebraMap (FormalLaurentCharZero L) _ (a_unif Q)) = 1) :
    let R := CoeffRingAtPrime f ℓ
    let K_f := TauCeti.CoefficientField f
    let K := FormalLaurentCharZero L
    let E_K := FractionRing (K ⊗[L] F₀)
    let _ : Algebra R K_f := (coeffRingAtPrimeHom f ℓ).toAlgebra
    let _ : Algebra R L := ((algebraMap K_f L).comp (coeffRingAtPrimeHom f ℓ)).toAlgebra
    let _ : IsScalarTower R K_f L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra R F₀ := ((algebraMap L F₀).comp (algebraMap R L)).toAlgebra
    let _ : Algebra K_f K := ((algebraMap L K).comp (algebraMap K_f L)).toAlgebra
    let _ : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
    let _ : IsScalarTower R K_f K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra R (K ⊗[L] F₀) := Algebra.TensorProduct.leftAlgebra
    ∀ (ι_F₀ : A →ₐ[R] F₀) (φ_tate : A →ₐ[R] W⟦X⟧) (ω_alg : K_f ⊗[R] Ω[A⁄R])
      {B₀ : ℕ} {ω₀ : Ω[A⁄R]},
      (ℓ : K_f) ^ B₀ • ω_alg = 1 ⊗ₜ[R] ω₀ →
      let ω := kaehlerToWeilDiff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
        (liftAlgHomToConstExt ι_F₀ (fun _ ↦ rfl)) ω_alg
      (ω : Module.Dual K _) ∈ weilDifferentialFiltration (0 : Divisor K E_K) →
      kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_tate ω_alg =
        PowerSeries.map φ_W (PowerSeries.mk fun k ↦
          algebraMap R W (algebraMap (𝓞 K_f) R
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))) →
      ∀ {e : ℕ} (he : 1 ≤ e) (Q_q Q_s Q_inf : Place K E_K),
        let s := 4 * Nat.totient M
        (∀ a : A,
          algebraMap (K ⊗[L] F₀) E_K ((1 : K) ⊗ₜ[L] ι_F₀ a) ∈ Q_q.integers ∧
          Q_q.valuation (algebraMap (K ⊗[L] F₀) E_K ((1 : K) ⊗ₜ[L] ι_F₀ a) -
            algebraMap K E_K (powerSeriesToFormalLaurentCharZero L
              (PowerSeries.map φ_W
                ((((PowerSeries.substAlgHom (hasSubst_X_pow (W := W) (Nat.pos_iff_ne_zero.mp
                  he))).restrictScalars R).comp φ_tate) a)))) < 1) →
        (∀ a : A,
          algebraMap (K ⊗[L] F₀) E_K ((1 : K) ⊗ₜ[L] ι_F₀ a) ∈ Q_s.integers ∧
          Q_s.valuation (algebraMap (K ⊗[L] F₀) E_K ((1 : K) ⊗ₜ[L] ι_F₀ a) -
            algebraMap K E_K (powerSeriesToFormalLaurentCharZero L
              (PowerSeries.map φ_W
                ((((PowerSeries.substAlgHom (hasSubst_X_pow (W := W)
                  (Nat.mul_pos he (pow_pos (Fact.out : ℓ.Prime).pos s)).ne')).restrictScalars
                    R).comp φ_tate) a)))) < 1) →
        formalLaurentCharZeroDeriv L (a_unif Q_inf) = 0 →
        ∀ (T : HorizontalPairingAdjoint hF₀ hFE₀ (formalLaurentCharZeroDeriv L)
            x_unif a_unif ht_unif) (N₁ : ℕ),
          T.diffEnd ω = (N₁ : K) • ω →
          horizontalDivisorPairing hFE₀ (formalLaurentCharZeroDeriv L) x_unif a_unif ht_unif ω
              (T.divEnd (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf)) =
            powerSeriesToFormalLaurentCharZero L ((N₁ : L) •
              ((PowerSeries.map φ_W (PowerSeries.mk fun k ↦
                algebraMap R W
                  (algebraMap (𝓞 K_f) R
                    (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))))).subst
                      (PowerSeries.X ^ e) *
                d⁄dX (PowerSeries.X ^ e))) ∧
          horizontalDivisorPairing hFE₀ (formalLaurentCharZeroDeriv L) x_unif a_unif ht_unif ω
              (T.divEnd (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf)) =
            powerSeriesToFormalLaurentCharZero L ((N₁ : L) •
              ((PowerSeries.map φ_W (PowerSeries.mk fun k ↦
                algebraMap R W
                  (algebraMap (𝓞 K_f) R
                    (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))))).subst
                    ((PowerSeries.X ^ e) ^ (ℓ ^ s)) *
                d⁄dX ((PowerSeries.X ^ e) ^ (ℓ ^ s)))) := by
  intro R K_f K E_K _ _ _ _ _ _ _ _ ι_F₀ φ_tate ω_alg B₀ ω₀ hω₀ ω hω_reg hqexp e he Q_q Q_s Q_inf
    s hQq hQs hQinf T N₁ heig
  let me : ℕ+ := ⟨e, he⟩
  let ms : ℕ+ := ⟨e * ℓ ^ s, Nat.mul_pos he (pow_pos (Fact.out : ℓ.Prime).pos s)⟩
  refine ⟨?_, ?_⟩
  · exact horizontalDivisorPairing_tateCusp_eigen f hF₀ hFE₀ φ_W hφ_R x_unif a_unif ht_unif
      ι_F₀ φ_tate ω_alg hω₀ hω_reg hqexp me Q_q Q_inf hQq hQinf T N₁ heig
  · have h := horizontalDivisorPairing_tateCusp_eigen f hF₀ hFE₀ φ_W hφ_R x_unif a_unif ht_unif
      ι_F₀ φ_tate ω_alg hω₀ hω_reg hqexp ms Q_s Q_inf hQs hQinf T N₁ heig
    simpa only [ms, PNat.mk_coe, pow_mul] using h

end KaehlerWeilEvaluationAndTateCusp

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
