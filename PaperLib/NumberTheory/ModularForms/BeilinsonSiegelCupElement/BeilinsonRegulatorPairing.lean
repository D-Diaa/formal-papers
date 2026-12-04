/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.BeilinsonRegulatorForm
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy

/-!
# Archimedean Beilinson Regulator Pairing on Modular Curves

This module proves Petersson integrability of the archimedean regulator differential form
`PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm` against weight-2 cusp forms and
constructs the Petersson-type Beilinson regulator pairing
`PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing`, together with its full linearity,
bimultiplicativity, and pullback API.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing`: the Petersson-type pairing of
  `beilinsonRegulatorForm` against a weight-2 cusp form `f : CuspForm (H.map (mapGL ℝ)) 2`.

## Main results

* `PaperLib.NumberTheory.ModularForms.integrableOn_petersson_beilinsonRegulatorForm`: Petersson
  integrability over `ModularGroup.fd` against any weight-2 cusp form.
* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_symm`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_add_right`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_smul_right`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_mul_left`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_mul_right`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_comap`: skew-symmetry,
  `ℂ`-linearity in the cusp form, bimultiplicativity, and congruence pullback compatibility.

## References

* [A. A. Beilinson, *Higher regulators and values of L-functions*][beilinson1985] (1985),
  J. Soviet Math. 30, 2036--2070.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
-/

public section

open scoped ComplexConjugate MatrixGroups ModularForm UpperHalfPlane OnePoint Topology
open scoped Manifold Pointwise ConjAct
open Complex Filter Asymptotics MeasureTheory
open TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient

namespace PaperLib.NumberTheory.ModularForms

/-! ### Integrability and Petersson Pairing against Weight-2 Cusp Forms -/

private theorem continuous_beilinsonRegulatorForm_slash {H : Subgroup SL(2, ℤ)}
    {u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ,
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ,
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (δ : SL(2, ℤ)) :
    Continuous (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ) := by
  have hfn : (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ) = fun τ : ℍ ↦
      beilinsonRegulatorForm u₁ u₂ (δ • τ) *
        UpperHalfPlane.denom (δ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ) := by
    ext τ
    rw [_root_.ModularForm.SL_slash_apply]
  rw [hfn]
  have hcont_smul : Continuous (fun τ : ℍ ↦ δ • τ) := by
    change Continuous (fun τ : ℍ ↦ ((δ : GL (Fin 2) ℝ) • τ))
    fun_prop
  have hcont_den : Continuous (fun τ : ℍ ↦
      UpperHalfPlane.denom (δ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ)) := by
    refine Continuous.zpow₀ ?_ (-2) (fun τ ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ τ))
    exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
  exact ((beilinsonRegulatorForm_continuous hu₁ hu₂).comp hcont_smul).mul hcont_den

private theorem beilinsonRegulatorForm_slash_isBigO {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ,
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ,
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (δ : SL(2, ℤ)) :
    (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ) =O[UpperHalfPlane.atImInfty]
      (fun τ : ℍ ↦ τ.im + 1) := by
  have : DiscreteTopology (H.map sl2zToPSL2R) :=
    (Subgroup.isCofinite_map_sl2zToPSL2R H).discreteTopology
  have hcusp : (H.map sl2zToPSL2R).IsCuspPoint (sl2zToPSL2R δ • (∞ : OnePoint ℝ)) :=
    Subgroup.isCuspPoint_map_sl2zToPSL2R_smul_infty H δ
  obtain ⟨D, _, hD_sc⟩ := Subgroup.IsCuspPoint.exists_cuspDatum hcusp
    (σ := (sl2zToPSL2R δ)⁻¹) (inv_smul_smul (sl2zToPSL2R δ) (∞ : OnePoint ℝ))
  have ha₁ := unitFn_cusp_asymptotics D hu₁
  have ha₂ := unitFn_cusp_asymptotics D hu₂
  have hsc_inv : D.scaling⁻¹ = sl2zToPSL2R δ := by rw [hD_sc, inv_inv]
  have hsmul_eq (τ : ℍ) : (D.scaling⁻¹ • τ : ℍ) = δ • τ := by
    rw [hsc_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  have hsd_eq (τ : ℍ) :
      UpperHalfPlane.denom (δ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ) =
        Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ := by
    have hsd : Matrix.ProjectiveSpecialLinearGroup.smulDeriv (sl2zToPSL2R δ) τ =
        (UpperHalfPlane.denom
          (Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℝ))) (τ : ℂ) ^ 2)⁻¹ := by
      rw [sl2zToPSL2R_apply]
      exact Matrix.SpecialLinearGroup.smulDeriv_coe (δ : SL(2, ℝ)) τ
    rw [hsc_inv, hsd, zpow_neg]
    norm_cast
  have hform_eq (τ : ℍ) : (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ) τ =
      (Real.log ‖unitFn u₁ ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖ : ℂ) *
        ((deriv (unitFn u₂) ((D.scaling⁻¹ • τ : ℍ) : ℂ) /
            unitFn u₂ ((D.scaling⁻¹ • τ : ℍ) : ℂ)) *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ) -
      (Real.log ‖unitFn u₂ ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖ : ℂ) *
        ((deriv (unitFn u₁) ((D.scaling⁻¹ • τ : ℍ) : ℂ) /
            unitFn u₁ ((D.scaling⁻¹ • τ : ℍ) : ℂ)) *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ) := by
    rw [_root_.ModularForm.SL_slash_apply, beilinsonRegulatorForm_def, hsmul_eq τ, hsd_eq τ]
    ring
  have hlog₁ : (fun τ : ℍ ↦ (Real.log ‖unitFn u₁ ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖ : ℂ)) =O[
      UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ τ.im + 1) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp ha₁.1
    exact Asymptotics.isBigO_iff.mpr ⟨C, by simpa only [Complex.norm_real] using hC⟩
  have hlog₂ : (fun τ : ℍ ↦ (Real.log ‖unitFn u₂ ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖ : ℂ)) =O[
      UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ τ.im + 1) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp ha₂.1
    exact Asymptotics.isBigO_iff.mpr ⟨C, by simpa only [Complex.norm_real] using hC⟩
  have hprod₁ :
      (fun τ : ℍ ↦ (Real.log ‖unitFn u₁ ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖ : ℂ) *
        ((deriv (unitFn u₂) ((D.scaling⁻¹ • τ : ℍ) : ℂ) /
            unitFn u₂ ((D.scaling⁻¹ • τ : ℍ) : ℂ)) *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ)) =O[
        UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ τ.im + 1) := by
    simpa only [mul_one] using hlog₁.mul ha₂.2
  have hprod₂ :
      (fun τ : ℍ ↦ (Real.log ‖unitFn u₂ ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖ : ℂ) *
        ((deriv (unitFn u₁) ((D.scaling⁻¹ • τ : ℍ) : ℂ) /
            unitFn u₁ ((D.scaling⁻¹ • τ : ℍ) : ℂ)) *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ)) =O[
        UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ τ.im + 1) := by
    simpa only [mul_one] using hlog₂.mul ha₁.2
  exact (hprod₁.sub hprod₂).congr' (Eventually.of_forall fun τ ↦ (hform_eq τ).symm)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Integrability of `petersson 2 (beilinsonRegulatorForm u₁ u₂ ∣[2] δ) (⇑f ∣[2] δ)` over the
standard fundamental domain `ModularGroup.fd` for any weight-2 cusp form `f` and any `δ ∈ SL(2, ℤ)`.
-/
theorem integrableOn_petersson_beilinsonRegulatorForm {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ,
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ,
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (δ : SL(2, ℤ)) :
    IntegrableOn
      (fun τ ↦ UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ)
        (⇑f ∣[(2 : ℤ)] δ) τ)
      ModularGroup.fd volume := by
  let fδ := CuspForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ δ)
  have hfδ_coe : (⇑fδ : ℍ → ℂ) = ⇑f ∣[(2 : ℤ)] δ := rfl
  have hcont_f : Continuous (⇑f ∣[(2 : ℤ)] δ) := by
    rw [← hfδ_coe]
    exact ModularFormClass.continuous fδ
  have hcont : Continuous (fun τ : ℍ ↦
      UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ)
        (⇑f ∣[(2 : ℤ)] δ) τ) :=
    UpperHalfPlane.petersson_continuous 2
      (continuous_beilinsonRegulatorForm_slash hu₁ hu₂ δ) hcont_f
  have : (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ δ)⁻¹ •
      (H.map (Matrix.SpecialLinearGroup.mapGL ℝ))).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv,
      Matrix.SpecialLinearGroup.map_mapGL] using
      Subgroup.IsArithmetic.conj (H.map (Matrix.SpecialLinearGroup.mapGL ℝ))
        (Matrix.SpecialLinearGroup.mapGL ℚ δ)⁻¹
  obtain ⟨c, hc_pos, hdec⟩ := CuspFormClass.exp_decay_atImInfty' fδ
  have hdec' : (⇑f ∣[(2 : ℤ)] δ) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (-c * τ.im) := by
    rwa [← hfδ_coe]
  have him_pos : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, (1 : ℝ) ≤ τ.im := by
    rw [Filter.eventually_iff, UpperHalfPlane.atImInfty_mem]
    exact ⟨1, fun _ hz ↦ hz⟩
  have hplus_im : (fun τ : ℍ ↦ τ.im + 1) =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ τ.im) :=
    IsBigO.of_bound 2 (by
      filter_upwards [him_pos] with τ hτ
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg τ.im_pos.le]
      linarith)
  have hreg_im : (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ) =O[UpperHalfPlane.atImInfty]
      (fun τ : ℍ ↦ τ.im) :=
    (beilinsonRegulatorForm_slash_isBigO hu₁ hu₂ δ).trans hplus_im
  have hconj_reg :
      (fun τ : ℍ ↦ conj ((beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ) τ)) =O[
        UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ τ.im) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hreg_im
    exact Asymptotics.isBigO_iff.mpr ⟨C, by simpa only [RCLike.norm_conj] using hC⟩
  have him_sq : (fun τ : ℍ ↦ (τ.im : ℂ) ^ (2 : ℤ)) =O[UpperHalfPlane.atImInfty]
      (fun τ : ℍ ↦ τ.im ^ (2 : ℕ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ by
      simp [Real.norm_of_nonneg τ.im_pos.le])
  have hpet_prod :
      (fun τ : ℍ ↦ UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ)
          (⇑f ∣[(2 : ℤ)] δ) τ) =O[UpperHalfPlane.atImInfty]
        (fun τ : ℍ ↦ τ.im * Real.exp (-c * τ.im) * τ.im ^ (2 : ℕ)) := by
    have hmul := (hconj_reg.mul hdec').mul him_sq
    refine hmul.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp [UpperHalfPlane.petersson]
  have htend_zero : Tendsto (fun τ : ℍ ↦ τ.im * Real.exp (-c * τ.im) * τ.im ^ (2 : ℕ))
      UpperHalfPlane.atImInfty (𝓝 0) := by
    have hc_tend : Tendsto (fun τ : ℍ ↦ c * τ.im) UpperHalfPlane.atImInfty atTop :=
      tendsto_const_nhds.pos_mul_atTop hc_pos Filter.tendsto_comap
    have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hc_tend
    have hsc := (tendsto_const_nhds (x := c⁻¹ ^ 3)).mul h3
    rw [mul_zero] at hsc
    refine hsc.congr fun τ ↦ ?_
    dsimp only [Function.comp_apply]
    have hne : c ≠ 0 := hc_pos.ne'
    rw [neg_mul]
    have hc_inv : c⁻¹ ^ 3 * (c * τ.im) ^ 3 = τ.im ^ 3 := by
      calc
        c⁻¹ ^ 3 * (c * τ.im) ^ 3 = (c⁻¹ * c) ^ 3 * τ.im ^ 3 := by ring
        _ = τ.im ^ 3 := by rw [inv_mul_cancel₀ hne, one_pow, one_mul]
    calc
      c⁻¹ ^ 3 * ((c * τ.im) ^ 3 * Real.exp (-(c * τ.im)))
        = (c⁻¹ ^ 3 * (c * τ.im) ^ 3) * Real.exp (-(c * τ.im)) := by ring
      _ = τ.im * Real.exp (-(c * τ.im)) * τ.im ^ (2 : ℕ) := by rw [hc_inv]; ring
  have hpet_bigO :
      (fun τ : ℍ ↦ UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ)
          (⇑f ∣[(2 : ℤ)] δ) τ) =O[UpperHalfPlane.atImInfty]
        (fun τ : ℍ ↦ τ.im ^ (0 : ℝ)) := by
    refine (hpet_prod.trans (htend_zero.isBigO_one ℝ)).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun τ ↦ by simp)
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_fundamental_domain_of_isBigO hcont hpet_bigO
  exact IntegrableOn.of_bound ModularGroup.volume_fd_lt_top hcont.aestronglyMeasurable.restrict C
    (ae_restrict_of_forall_mem ModularGroup.isClosed_fd.measurableSet fun τ hτ ↦ by
      simpa using hC τ hτ)

/-- The archimedean **Beilinson regulator pairing** between a pair of modular units
`u₁, u₂ ∈ (MeromorphicFunction X_H)ˣ` and a weight-2 cusp form `f ∈ S₂(H)`:
the coset sum over `SL₂(ℤ) ⧸ H · {±I}` of the Petersson pairing of `beilinsonRegulatorForm u₁ u₂`
against `f`. -/
noncomputable def beilinsonRegulatorPairing {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ H.withCenter,
    UpperHalfPlane.peterssonInner 2 ModularGroup.fd
      (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] (q.out)⁻¹)
      (⇑f ∣[(2 : ℤ)] (q.out)⁻¹)

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing`. -/
theorem beilinsonRegulatorPairing_def {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u₁ u₂ f =
      ∑ q : SL(2, ℤ) ⧸ H.withCenter,
        UpperHalfPlane.peterssonInner 2 ModularGroup.fd
          (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] (q.out)⁻¹)
          (⇑f ∣[(2 : ℤ)] (q.out)⁻¹) := by
  rfl

/-- Skew-symmetry of `beilinsonRegulatorPairing` in its two modular unit arguments. -/
theorem beilinsonRegulatorPairing_symm {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u₁ u₂ f = -beilinsonRegulatorPairing u₂ u₁ f := by
  rw [beilinsonRegulatorPairing_def, beilinsonRegulatorPairing_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [beilinsonRegulatorForm_symm u₁ u₂, SlashAction.neg_slash,
    UpperHalfPlane.peterssonInner_neg_left]

/-- Vanishing of `beilinsonRegulatorPairing` on the diagonal `u₁ = u₂`. -/
@[simp]
theorem beilinsonRegulatorPairing_self {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u u f = 0 := by
  have h := beilinsonRegulatorPairing_symm u u f
  exact CharZero.eq_neg_self_iff.mp h

@[simp]
theorem beilinsonRegulatorPairing_one_left {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing 1 u₂ f = 0 := by
  simp [beilinsonRegulatorPairing_def]

@[simp]
theorem beilinsonRegulatorPairing_one_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u₁ 1 f = 0 := by
  simp [beilinsonRegulatorPairing_def]

@[simp]
theorem beilinsonRegulatorPairing_zero_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    beilinsonRegulatorPairing u₁ u₂ 0 = 0 := by
  simp [beilinsonRegulatorPairing_def]

@[simp]
theorem beilinsonRegulatorPairing_neg_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u₁ u₂ (-f) = -beilinsonRegulatorPairing u₁ u₂ f := by
  rw [beilinsonRegulatorPairing_def, beilinsonRegulatorPairing_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_neg, SlashAction.neg_slash, UpperHalfPlane.peterssonInner_neg_right]

/-- Additivity of `beilinsonRegulatorPairing` in the weight-2 cusp form `f`. -/
theorem beilinsonRegulatorPairing_add_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ,
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ,
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f₁ f₂ : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u₁ u₂ (f₁ + f₂) =
      beilinsonRegulatorPairing u₁ u₂ f₁ + beilinsonRegulatorPairing u₁ u₂ f₂ := by
  rw [beilinsonRegulatorPairing_def, beilinsonRegulatorPairing_def, beilinsonRegulatorPairing_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_add, SlashAction.add_slash,
    UpperHalfPlane.peterssonInner_add_right 2 ModularGroup.fd
      (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] (q.out)⁻¹)
      (⇑f₁ ∣[(2 : ℤ)] (q.out)⁻¹) (⇑f₂ ∣[(2 : ℤ)] (q.out)⁻¹)
      (integrableOn_petersson_beilinsonRegulatorForm hu₁ hu₂ f₁ _)
      (integrableOn_petersson_beilinsonRegulatorForm hu₁ hu₂ f₂ _)]

/-- `ℂ`-linearity of `beilinsonRegulatorPairing` in the weight-2 cusp form `f`. -/
theorem beilinsonRegulatorPairing_smul_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (c : ℂ) (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u₁ u₂ (c • f) = c * beilinsonRegulatorPairing u₁ u₂ f := by
  rw [beilinsonRegulatorPairing_def, beilinsonRegulatorPairing_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_smul, _root_.ModularForm.SL_smul_slash, UpperHalfPlane.peterssonInner_smul_right]

/-- Left multiplicativity of `beilinsonRegulatorPairing` in the first modular unit argument. -/
theorem beilinsonRegulatorPairing_mul_left {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {u₁ u₂ v : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ,
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ,
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv : ∀ τ : ℍ,
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing (u₁ * u₂) v f =
      beilinsonRegulatorPairing u₁ v f + beilinsonRegulatorPairing u₂ v f := by
  rw [beilinsonRegulatorPairing_def, beilinsonRegulatorPairing_def, beilinsonRegulatorPairing_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [beilinsonRegulatorForm_mul_left hu₁ hu₂ hv, SlashAction.add_slash,
    UpperHalfPlane.peterssonInner_add_left 2 ModularGroup.fd
      (beilinsonRegulatorForm u₁ v ∣[(2 : ℤ)] (q.out)⁻¹)
      (beilinsonRegulatorForm u₂ v ∣[(2 : ℤ)] (q.out)⁻¹)
      (⇑f ∣[(2 : ℤ)] (q.out)⁻¹)
      (integrableOn_petersson_beilinsonRegulatorForm hu₁ hv f _)
      (integrableOn_petersson_beilinsonRegulatorForm hu₂ hv f _)]

/-- Right multiplicativity of `beilinsonRegulatorPairing` in the second modular unit argument. -/
theorem beilinsonRegulatorPairing_mul_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {u v₁ v₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv₁ : ∀ τ : ℍ,
      (v₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv₂ : ∀ τ : ℍ,
      (v₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u (v₁ * v₂) f =
      beilinsonRegulatorPairing u v₁ f + beilinsonRegulatorPairing u v₂ f := by
  rw [beilinsonRegulatorPairing_symm, beilinsonRegulatorPairing_mul_left hv₁ hv₂ hu,
    neg_add, ← beilinsonRegulatorPairing_symm u v₁, ← beilinsonRegulatorPairing_symm u v₂]

/-- Left inversion law for `beilinsonRegulatorPairing`. -/
theorem beilinsonRegulatorPairing_inv_left {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {u v : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv : ∀ τ : ℍ,
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u⁻¹ v f = -beilinsonRegulatorPairing u v f := by
  have hsum : beilinsonRegulatorPairing u v f + beilinsonRegulatorPairing u⁻¹ v f = 0 := by
    rw [← beilinsonRegulatorPairing_mul_left hu (unit_holo_inv hu) hv, mul_inv_cancel,
      beilinsonRegulatorPairing_one_left]
  exact eq_neg_of_add_eq_zero_right hsum

/-- Right inversion law for `beilinsonRegulatorPairing`. -/
theorem beilinsonRegulatorPairing_inv_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {u v : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv : ∀ τ : ℍ,
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u v⁻¹ f = -beilinsonRegulatorPairing u v f := by
  rw [beilinsonRegulatorPairing_symm, beilinsonRegulatorPairing_inv_left hv hu, neg_neg,
    beilinsonRegulatorPairing_symm]

private theorem cuspForm_weight_two_slash_mem_withCenter {H : Subgroup SL(2, ℤ)}
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {γ : SL(2, ℤ)} (hγ : γ ∈ H.withCenter) :
    (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := by
  obtain ⟨γ', hγ', rfl | rfl⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
  · exact SlashInvariantFormClass.SL_slash_eq f _ hγ'
  · have hcoe : ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = -1 :=
      Matrix.SpecialLinearGroup.mapGL_neg_one
    rw [← mul_neg_one γ', SlashAction.slash_mul,
      _root_.ModularForm.SL_slash (γ := (-1 : SL(2, ℤ))), hcoe, _root_.ModularForm.slash_neg_one,
      SlashInvariantFormClass.SL_slash_eq f _ hγ']
    ext τ
    simp

private theorem peterssonInner_beilinson_slash_inv_out {H : Subgroup SL(2, ℤ)}
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (δ : SL(2, ℤ)) :
    UpperHalfPlane.peterssonInner 2 ModularGroup.fd
        (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)]
          ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ H.withCenter).out)⁻¹)
        (⇑f ∣[(2 : ℤ)] ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ H.withCenter).out)⁻¹) =
      UpperHalfPlane.peterssonInner 2 ModularGroup.fd
        (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ⁻¹) (⇑f ∣[(2 : ℤ)] δ⁻¹) := by
  have hmem : ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ H.withCenter).out)⁻¹ * δ ∈ H.withCenter :=
    QuotientGroup.eq.mp (Quotient.out_eq _)
  have hreg : (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)]
      (((QuotientGroup.mk δ : SL(2, ℤ) ⧸ H.withCenter).out)⁻¹ * δ)) ∣[(2 : ℤ)] δ⁻¹ =
      beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ⁻¹ := by
    rw [beilinsonRegulatorForm_slash u₁ u₂ hmem]
  have hf : (⇑f ∣[(2 : ℤ)]
      (((QuotientGroup.mk δ : SL(2, ℤ) ⧸ H.withCenter).out)⁻¹ * δ)) ∣[(2 : ℤ)] δ⁻¹ =
      ⇑f ∣[(2 : ℤ)] δ⁻¹ := by
    rw [cuspForm_weight_two_slash_mem_withCenter f hmem]
  have hcancel : ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ H.withCenter).out)⁻¹ * δ * δ⁻¹ =
      ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ H.withCenter).out)⁻¹ := by group
  rw [← SlashAction.slash_mul, hcancel] at hreg hf
  rw [hreg, hf]

/-- Pullback compatibility of `beilinsonRegulatorPairing` under finite-index subgroup inclusion
`Δ ≤ H`: restricting `f` and pulling back `u₁, u₂` multiplies the pairing by `[H·{±I} : Δ·{±I}]`.
-/
theorem beilinsonRegulatorPairing_comap {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex]
    (h : Δ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R)
    (hle : Δ.map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤
      H.map (Matrix.SpecialLinearGroup.mapGL ℝ))
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing
        (Units.map (Subgroup.compactifiedQuotientComap h).toMonoidHom u₁)
        (Units.map (Subgroup.compactifiedQuotientComap h).toMonoidHom u₂)
        (CuspForm.restrict hle f) =
      (Δ.withCenter.relIndex H.withCenter : ℂ) * beilinsonRegulatorPairing u₁ u₂ f := by
  have hle' : Δ ≤ H :=
    (Subgroup.map_le_map_iff_of_injective Matrix.SpecialLinearGroup.mapGL_injective).mp hle
  have hwc : Δ.withCenter ≤ H.withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨hle'.trans H.le_withCenter, H.center_le_withCenter⟩
  let _ : Fintype (H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter) := Fintype.ofFinite _
  have key (p : SL(2, ℤ) ⧸ H.withCenter)
      (i : H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter) :
      UpperHalfPlane.peterssonInner 2 ModularGroup.fd
          (beilinsonRegulatorForm
            (Units.map (Subgroup.compactifiedQuotientComap h).toMonoidHom u₁)
            (Units.map (Subgroup.compactifiedQuotientComap h).toMonoidHom u₂) ∣[(2 : ℤ)]
              (((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹)
          (⇑(CuspForm.restrict hle f) ∣[(2 : ℤ)]
            (((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹) =
        UpperHalfPlane.peterssonInner 2 ModularGroup.fd
          (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] (p.out)⁻¹)
          (⇑f ∣[(2 : ℤ)] (p.out)⁻¹) := by
    induction i using QuotientGroup.induction_on with
    | H γ =>
      have hsymm : (Subgroup.quotientEquivProdOfLE hwc).symm (p, QuotientGroup.mk γ) =
          (QuotientGroup.mk (p.out * (γ : SL(2, ℤ))) : SL(2, ℤ) ⧸ Δ.withCenter) := rfl
      rw [hsymm, peterssonInner_beilinson_slash_inv_out,
        beilinsonRegulatorForm_comap h u₁ u₂, CuspForm.coe_restrict, mul_inv_rev,
        SlashAction.slash_mul, SlashAction.slash_mul,
        beilinsonRegulatorForm_slash u₁ u₂ (H.withCenter.inv_mem γ.2),
        cuspForm_weight_two_slash_mem_withCenter f (H.withCenter.inv_mem γ.2)]
  rw [beilinsonRegulatorPairing_def, beilinsonRegulatorPairing_def,
    ← (Subgroup.quotientEquivProdOfLE hwc).symm.sum_comp, Fintype.sum_prod_type]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

private theorem beilinsonRegulatorPairing_Gamma3_integrable_witness :
    let H := _root_.CongruenceSubgroup.Gamma 3
    ∃ (hr₁ : ∀ s : Fin 2 → ℤ, ![(1 : ℝ) / 3, 0] ≠ fun i ↦ (s i : ℝ))
      (hcr₁ : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![(1 : ℝ) / 3, 0] ≠ fun i ↦ (s i : ℝ))
      (hinv₁ : ∀ γ ∈ H, ∀ τ : ℍ,
        smoothedSiegelFunction 5 ![(1 : ℝ) / 3, 0] ↑(γ • τ) =
          smoothedSiegelFunction 5 ![(1 : ℝ) / 3, 0] τ)
      (hr₂ : ∀ s : Fin 2 → ℤ, ![0, (1 : ℝ) / 3] ≠ fun i ↦ (s i : ℝ))
      (hcr₂ : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![0, (1 : ℝ) / 3] ≠ fun i ↦ (s i : ℝ))
      (hinv₂ : ∀ γ ∈ H, ∀ τ : ℍ,
        smoothedSiegelFunction 5 ![0, (1 : ℝ) / 3] ↑(γ • τ) =
          smoothedSiegelFunction 5 ![0, (1 : ℝ) / 3] τ),
      ∀ (f : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
        IntegrableOn
          (fun τ ↦ UpperHalfPlane.petersson 2
            (beilinsonRegulatorForm
              (smoothedSiegelUnit hr₁ hcr₁ hinv₁)
              (smoothedSiegelUnit hr₂ hcr₂ hinv₂) ∣[(2 : ℤ)] (1 : SL(2, ℤ)))
            (⇑f ∣[(2 : ℤ)] (1 : SL(2, ℤ))) τ)
          ModularGroup.fd volume ∧
        beilinsonRegulatorPairing
            (smoothedSiegelUnit hr₁ hcr₁ hinv₁ * smoothedSiegelUnit hr₂ hcr₂ hinv₂)
            (smoothedSiegelUnit hr₂ hcr₂ hinv₂) f =
          beilinsonRegulatorPairing
            (smoothedSiegelUnit hr₁ hcr₁ hinv₁)
            (smoothedSiegelUnit hr₂ hcr₂ hinv₂) f := by
  have hc5 : IsCoprime (5 : ℤ) 6 := by decide
  have hr₁ : ∀ s : Fin 2 → ℤ, ![(1 : ℝ) / 3, 0] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (1 : ℝ) / 3 = (s 0 : ℝ) := by simpa using congrFun hs 0
    have h1 : (1 : ℤ) = 3 * s 0 := by exact_mod_cast (by linarith : (1 : ℝ) = 3 * s 0)
    omega
  have hcr₁ : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![(1 : ℝ) / 3, 0] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (5 : ℝ) / 3 = (s 0 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul, div_eq_mul_inv, mul_assoc] using congrFun hs 0
    have h1 : (5 : ℤ) = 3 * s 0 := by exact_mod_cast (by linarith : (5 : ℝ) = 3 * s 0)
    omega
  have hinv₁ : ∀ γ ∈ _root_.CongruenceSubgroup.Gamma 3, ∀ τ : ℍ,
      smoothedSiegelFunction 5 ![(1 : ℝ) / 3, 0] ↑(γ • τ) =
        smoothedSiegelFunction 5 ![(1 : ℝ) / 3, 0] τ := by
    intro γ hγ τ
    have hvec : (fun i : Fin 2 ↦ ((![1, 0] i : ℤ) : ℝ) / (3 : ℕ)) = ![(1 : ℝ) / 3, 0] := by
      ext i; fin_cases i <;> norm_num
    rw [← hvec]
    exact smoothedSiegelFunction_smul_of_mem_Gamma (N := 3) hc5 ![1, 0]
      (by rintro ⟨⟨k, hk⟩, -⟩; norm_num at hk; omega) hγ τ
  have hr₂ : ∀ s : Fin 2 → ℤ, ![0, (1 : ℝ) / 3] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (1 : ℝ) / 3 = (s 1 : ℝ) := by simpa using congrFun hs 1
    have h1 : (1 : ℤ) = 3 * s 1 := by exact_mod_cast (by linarith : (1 : ℝ) = 3 * s 1)
    omega
  have hcr₂ : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![0, (1 : ℝ) / 3] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (5 : ℝ) / 3 = (s 1 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul, div_eq_mul_inv, mul_assoc] using congrFun hs 1
    have h1 : (5 : ℤ) = 3 * s 1 := by exact_mod_cast (by linarith : (5 : ℝ) = 3 * s 1)
    omega
  have hinv₂ : ∀ γ ∈ _root_.CongruenceSubgroup.Gamma 3, ∀ τ : ℍ,
      smoothedSiegelFunction 5 ![0, (1 : ℝ) / 3] ↑(γ • τ) =
        smoothedSiegelFunction 5 ![0, (1 : ℝ) / 3] τ := by
    intro γ hγ τ
    have hvec : (fun i : Fin 2 ↦ ((![0, 1] i : ℤ) : ℝ) / (3 : ℕ)) = ![0, (1 : ℝ) / 3] := by
      ext i; fin_cases i <;> norm_num
    rw [← hvec]
    exact smoothedSiegelFunction_smul_of_mem_Gamma (N := 3) hc5 ![0, 1]
      (by rintro ⟨-, ⟨k, hk⟩⟩; norm_num at hk; omega) hγ τ
  refine ⟨hr₁, hcr₁, hinv₁, hr₂, hcr₂, hinv₂, fun f ↦ ?_⟩
  have hu₁ := smoothedSiegelUnit_holo_ne_zero hr₁ hcr₁ hinv₁
  have hu₂ := smoothedSiegelUnit_holo_ne_zero hr₂ hcr₂ hinv₂
  refine ⟨integrableOn_petersson_beilinsonRegulatorForm hu₁ hu₂ f 1, ?_⟩
  rw [beilinsonRegulatorPairing_mul_left hu₁ hu₂ hu₂ f, beilinsonRegulatorPairing_self, add_zero]

end PaperLib.NumberTheory.ModularForms
