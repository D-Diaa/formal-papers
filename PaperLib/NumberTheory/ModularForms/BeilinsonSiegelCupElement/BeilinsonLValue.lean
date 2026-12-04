/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.BeilinsonRegulatorNorm
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.KatoNormRelation
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Diamond
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Map
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform

import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Holomorphic
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import TauCeti.NumberTheory.ModularForms.LFunction.Period
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Hecke
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
import TauCeti.NumberTheory.ModularForms.Petersson.Trace

/-!
# Beilinson Regulator Pairing, Hecke Euler Factors, and L-Value Bridge

This module connects `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing`
(`BeilinsonRegulatorNorm.lean`) and the Kato norm relations (`KatoNormRelation.lean`) to Hecke
eigenvalues, diamond operators, modular symbols periods, and modular-form `L`-values via
`TauCeti`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.degreeZeroUnitBinaryForm`: the constant binary form `1`
  of degree `0`, corresponding to weight `k = 2`.

## Main results

* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_infUpper0ScaleComap`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_comap_invScale`: scaling
  invariance and Hecke trace computation yielding `⟨l⟩⁻¹ T_l` on weight-2 cusp forms.
* `beilinsonRegulatorPairing_katoEulerFactor_of_mem_cuspFormCharSpace` in
  `PaperLib.NumberTheory.ModularForms`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_katoEulerFactor_at_prime`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_katoNorm_step2_coprime`: Kato
  Euler factor identity `-l * (1 - a_l(f^*) l⁻¹ + χ^*(l) l⁻¹)` at a good prime `l ∤ M * N`.
* `PaperLib.NumberTheory.ModularForms.periodMap_k2_zero_infty_eq_L`,
  `PaperLib.NumberTheory.ModularForms.periodMap_heckeTCuspNat_zero_infty`,
  `PaperLib.NumberTheory.ModularForms.periodMap_diamondOpCusp_zero_infty`: weight-2 modular
  symbols period map at `{∞, 0}` and its Hecke/diamond equivariance.
* `PaperLib.NumberTheory.ModularForms.periodMap_katoEulerFactor_at_prime`,
  `PaperLib.NumberTheory.ModularForms.newform_L_eulerProduct_and_katoEulerFactor`: period-map and
  newform `L`-function Euler-product bridge matching the conjugate Kato Euler factor at `s = 1`.

## References

* [A. A. Beilinson, *Higher regulators and values of L-functions*][beilinson1985] (1985),
  J. Soviet Math. 30, 2036--2070.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
-/

public noncomputable section

open Complex Filter MeasureTheory ModularGroup UpperHalfPlane TauCeti
open _root_.CongruenceSubgroup hiding Gamma
open PaperLib.CongruenceSubgroup PaperLib.MilnorK
open TauCeti.RiemannSurface _root_.Subgroup.CompactifiedQuotient
open HeckeRing.GL2 HeckeRing.GLn Matrix Matrix.SpecialLinearGroup

open scoped ComplexConjugate MatrixGroups ModularForm OnePoint Pointwise Real Topology

namespace PaperLib.NumberTheory.ModularForms

/-! ### Scaling invariance and Hecke operator compatibility -/

section ScaleAndHecke

private lemma val_det_inv_scaleGL_pos (l : ℕ) [NeZero l] :
    0 < (((TauCeti.scaleGL l)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val]
  exact inv_pos.mpr TauCeti.val_det_scaleGL_pos

private lemma adjugate_map_natDiagGL_one_l (l : ℕ) [NeZero l] :
    (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (HeckeRing.GLn.natDiagGL 2 ![1, l])).adjugate = TauCeti.scaleGL l := by
  have hlpos : 0 < l := NeZero.pos l
  apply Units.ext
  ext i j
  have h1 : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (HeckeRing.GLn.natDiagGL 2 ![1, l]) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 0; 0, (l : ℝ)] := by
    ext a b
    rw [Matrix.GeneralLinearGroup.map_apply,
      HeckeRing.GLn.natDiagGL_coe 2 ![1, l] (fun t ↦ by fin_cases t <;> simp [hlpos])]
    fin_cases a <;> fin_cases b <;> simp
  rw [Matrix.GeneralLinearGroup.coe_adjugate, h1, Matrix.adjugate_fin_two_of, TauCeti.coe_scaleGL]
  fin_cases i <;> fin_cases j <;> simp

private lemma beilinsonRegulatorForm_infUpper0ScaleComap (M N l : ℕ)
    [NeZero l] (hlM : Nat.Coprime l M)
    {u₁ u₂ : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    beilinsonRegulatorForm
        (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₁)
        (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₂) =
      (beilinsonRegulatorForm u₁ u₂) ∣[(2 : ℤ)] (TauCeti.scaleGL l)⁻¹ := by
  have hunitFn : ∀ (u : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ) (τ : ℍ),
      unitFn (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u) (τ : ℂ) =
        unitFn u (((TauCeti.scaleGL l)⁻¹ • τ : ℍ) : ℂ) := by
    intro u τ
    simp only [unitFn_apply_coe, MeromorphicFunction.finitePart_def, Units.coe_map,
      MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      gammaMNInfUpper0ScaleComap_apply_ofQuotient]
  have hderiv : ∀ (u : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ)
      (_hu : ∀ τ : ℍ, (u : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) (τ : ℍ),
      deriv (unitFn (Units.map
        (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u)) (τ : ℂ) =
        (l : ℂ)⁻¹ * deriv (unitFn u) (((TauCeti.scaleGL l)⁻¹ • τ : ℍ) : ℂ) := by
    intro u hu τ
    let us := Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u
    have hev : unitFn us =ᶠ[𝓝 (τ : ℂ)] fun w ↦ unitFn u (w / (l : ℂ)) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simpa [us, TauCeti.coe_inv_scaleGL_smul] using hunitFn u ⟨w, hw⟩
    have hdiv : HasDerivAt (fun w : ℂ ↦ w / (l : ℂ)) (l : ℂ)⁻¹ (τ : ℂ) := by
      simpa using (hasDerivAt_id (τ : ℂ)).div_const (l : ℂ)
    have hdu := (unitFn_differentiableAt hu ((TauCeti.scaleGL l)⁻¹ • τ)).hasDerivAt
    have hcomp := hdu.comp_of_eq (τ : ℂ) hdiv (by simp [TauCeti.coe_inv_scaleGL_smul])
    have heq : (fun w : ℂ ↦ unitFn u (w / (l : ℂ))) = unitFn u ∘ fun w ↦ w / (l : ℂ) := rfl
    rw [hev.deriv_eq, heq, hcomp.deriv, TauCeti.coe_inv_scaleGL_smul]
    ring
  funext τ
  rw [beilinsonRegulatorForm_def, hunitFn u₁ τ, hunitFn u₂ τ, hderiv u₁ hu₁ τ, hderiv u₂ hu₂ τ,
    _root_.ModularForm.slash_apply_of_det_pos 2 (val_det_inv_scaleGL_pos l),
      beilinsonRegulatorForm_def]
  have hdet : (((TauCeti.scaleGL l)⁻¹ : GL (Fin 2) ℝ).det : ℝ) = (l : ℝ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, TauCeti.val_det_scaleGL]
  have hden : UpperHalfPlane.denom (TauCeti.scaleGL l)⁻¹ τ = 1 := by
    rw [UpperHalfPlane.denom, TauCeti.coe_inv_scaleGL]
    simp
  rw [hdet, abs_of_pos (inv_pos.mpr (by exact_mod_cast NeZero.pos l)), hden]
  simp only [Int.reduceSub, zpow_one, _root_.one_zpow, Complex.ofReal_inv,
    Complex.ofReal_natCast, _root_.zpow_neg]
  ring

private lemma conjAct_inv_scaleGL_GammaMN_inf_GammaUpper0 (M N l : ℕ) [NeZero l]
    (hlM : Nat.Coprime l M) (hlN : Nat.Coprime l N) :
    ConjAct.toConjAct (TauCeti.scaleGL l)⁻¹ •
        ((GammaMN M N ⊓ GammaUpper0 l).map (mapGL ℝ)) =
      (GammaMN M N ⊓ Gamma0 l).map (mapGL ℝ) := by
  have hle₁ : (GammaMN M N ⊓ Gamma0 l).map (mapGL ℝ) ≤
      ConjAct.toConjAct (TauCeti.scaleGL l)⁻¹ •
        ((GammaMN M N ⊓ GammaUpper0 l).map (mapGL ℝ)) := by
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨hδMN, hδ0⟩ := Subgroup.mem_inf.mp hδ
    obtain ⟨c, hc⟩ := mem_Gamma0_iff_dvd.mp hδ0
    let γ := TauCeti.conjScale l δ c hc
    have hγMN : γ ∈ GammaMN M N := by
      rw [mem_GammaMN_iff, mem_GammaUpper1_iff_dvd_upperRow, mem_Gamma1_iff_dvd_lowerRow]
      obtain ⟨hMN_u, hMN_l⟩ := mem_GammaMN_iff.mp hδMN
      obtain ⟨h00, h01⟩ := mem_GammaUpper1_iff_dvd_upperRow.mp hMN_u
      obtain ⟨h10, h11⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hMN_l
      refine ⟨⟨by simpa [γ] using h00, ?_⟩, ⟨?_, by simpa [γ] using h11⟩⟩
      · simpa [γ] using dvd_mul_of_dvd_right h01 (l : ℤ)
      · have hNdc : (N : ℤ) ∣ (l : ℤ) * c := hc ▸ h10
        exact (Int.isCoprime_iff_nat_coprime.mpr
          (by simpa using hlN.symm)).dvd_of_dvd_mul_left hNdc
          |>.elim fun k hk ↦ ⟨k, by simpa [γ] using hk⟩
    have hγU0 : γ ∈ GammaUpper0 l := by
      rw [mem_GammaUpper0_iff_dvd]
      simp [γ]
    rw [TauCeti.mem_conjAct_inv_scaleGL_iff]
    exact ⟨γ, ⟨hγMN, hγU0⟩, (TauCeti.mapGL_conjScale δ c hc).symm⟩
  have hle₂ : ConjAct.toConjAct (TauCeti.scaleGL l)⁻¹ •
      ((GammaMN M N ⊓ GammaUpper0 l).map (mapGL ℝ)) ≤
      (GammaMN M N ⊓ Gamma0 l).map (mapGL ℝ) := by
    rw [← Subgroup.pointwise_smul_le_pointwise_smul_iff
      (a := (ConjAct.toConjAct (TauCeti.scaleGL l)⁻¹)⁻¹), inv_smul_smul]
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hγMN, hγU0⟩ := Subgroup.mem_inf.mp hγ
    obtain ⟨b, hb⟩ := mem_GammaUpper0_iff_dvd.mp hγU0
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
    rw [hb] at hdet
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, b; (l : ℤ) * γ 1 0, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet⟩
    have hconj : (TauCeti.scaleGL l)⁻¹ * mapGL ℝ γ * TauCeti.scaleGL l = mapGL ℝ δ := by
      have hb' : ((γ 0 1 : ℤ) : ℝ) = (l : ℝ) * (b : ℝ) := by exact_mod_cast hb
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      apply Units.ext
      ext i j
      rw [Units.val_mul, Units.val_mul, Matrix.SpecialLinearGroup.coe_mapGL_int,
        Matrix.SpecialLinearGroup.coe_mapGL_int, TauCeti.coe_scaleGL]
      fin_cases i <;> fin_cases j <;>
        simp [δ, Matrix.mul_apply, Fin.sum_univ_two, hb', mul_comm]
    have hδMN : δ ∈ GammaMN M N := by
      rw [mem_GammaMN_iff, mem_GammaUpper1_iff_dvd_upperRow, mem_Gamma1_iff_dvd_lowerRow]
      obtain ⟨hMN_u, hMN_l⟩ := mem_GammaMN_iff.mp hγMN
      obtain ⟨h00, h01⟩ := mem_GammaUpper1_iff_dvd_upperRow.mp hMN_u
      obtain ⟨h10, h11⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hMN_l
      refine ⟨⟨by simpa [δ] using h00, ?_⟩, ⟨?_, by simpa [δ] using h11⟩⟩
      · have hMlb : (M : ℤ) ∣ (l : ℤ) * b := hb ▸ h01
        exact (Int.isCoprime_iff_nat_coprime.mpr
          (by simpa using hlM.symm)).dvd_of_dvd_mul_left hMlb
          |>.elim fun k hk ↦ ⟨k, by simpa [δ] using hk⟩
      · simpa [δ] using dvd_mul_of_dvd_right h10 (l : ℤ)
    have hδ0 : δ ∈ Gamma0 l := by
      rw [mem_Gamma0_iff_dvd]
      simp [δ]
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ConjAct.smul_def]
    exact ⟨δ, ⟨hδMN, hδ0⟩, by simpa using hconj.symm⟩
  exact le_antisymm hle₂ hle₁

private lemma exists_mul_GammaMN_inf_Gamma0_eq_of_mem_Gamma1 (M N l : ℕ)
    (hcop : Nat.Coprime l (M * N)) {δ : SL(2, ℤ)}
    (hδ : δ ∈ Gamma1 N) :
    ∃ x ∈ GammaMN M N,
      ∃ g ∈ Gamma1 N ⊓ Gamma0 l, x * g = δ := by
  let e : ZMod (M * N * l) ≃+* ZMod (M * N) × ZMod l := ZMod.chineseRemainder hcop.symm
  let matZ : Matrix (Fin 2) (Fin 2) (ZMod (M * N * l)) :=
    Matrix.of fun i j ↦ e.symm (if i = j then 1 else 0, ((δ i j : ℤ) : ZMod l))
  have hdet_matZ : matZ.det = 1 := by
    apply e.injective
    have h00 : e (matZ 0 0) = (1, (δ 0 0 : ZMod l)) := e.apply_symm_apply _
    have h01 : e (matZ 0 1) = (0, (δ 0 1 : ZMod l)) := e.apply_symm_apply _
    have h10 : e (matZ 1 0) = (0, (δ 1 0 : ZMod l)) := e.apply_symm_apply _
    have h11 : e (matZ 1 1) = (1, (δ 1 1 : ZMod l)) := e.apply_symm_apply _
    rw [Matrix.det_fin_two matZ, map_sub, map_mul, map_mul, h00, h01, h10, h11, map_one]
    have hdetδ : ((δ 0 0 : ℤ) : ZMod l) * (δ 1 1 : ZMod l) -
        ((δ 0 1 : ℤ) : ZMod l) * (δ 1 0 : ZMod l) = 1 := by
      have h1 := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one δ
      exact_mod_cast congrArg (Int.cast (R := ZMod l)) h1
    ext <;> simp [hdetδ]
  obtain ⟨x, hx⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := M * N * l)
    ⟨matZ, hdet_matZ⟩
  have hxeq : ∀ i j, ((x i j : ℤ) : ZMod (M * N * l)) = matZ i j := fun i j ↦ by
    have h := congrArg (fun A : SL(2, ZMod (M * N * l)) ↦
      ((A : Matrix (Fin 2) (Fin 2) (ZMod (M * N * l))) i j)) hx
    simpa using h
  have hxMN : x ∈ _root_.CongruenceSubgroup.Gamma (M * N) := by
    rw [Gamma_mem']
    ext i j
    have h_int : ((x i j : ℤ) : ZMod (M * N)) =
        (e ((x i j : ℤ) : ZMod (M * N * l))).1 := by
      rw [map_intCast]
      rfl
    have h_lhs : (((SpecialLinearGroup.map (Int.castRingHom (ZMod (M * N))) x :
        SL(2, ZMod (M * N))) : Matrix (Fin 2) (Fin 2) (ZMod (M * N))) i j) =
        ((x i j : ℤ) : ZMod (M * N)) := by
      simp
    have h_rhs : (((1 : SL(2, ZMod (M * N))) : Matrix (Fin 2) (Fin 2) (ZMod (M * N))) i j) =
        (if i = j then 1 else 0) := by
      simp [Matrix.one_apply]
    change (((SpecialLinearGroup.map (Int.castRingHom (ZMod (M * N))) x :
        SL(2, ZMod (M * N))) : Matrix (Fin 2) (Fin 2) (ZMod (M * N))) i j) =
        (((1 : SL(2, ZMod (M * N))) : Matrix (Fin 2) (Fin 2) (ZMod (M * N))) i j)
    rw [h_lhs, h_rhs, h_int, hxeq i j]
    simp only [matZ, Matrix.of_apply, e.apply_symm_apply]
  have hxl : ∀ i j, ((x i j : ℤ) : ZMod l) = ((δ i j : ℤ) : ZMod l) := fun i j ↦ by
    have h_int : ((x i j : ℤ) : ZMod l) =
        (e ((x i j : ℤ) : ZMod (M * N * l))).2 := by
      rw [map_intCast]
      rfl
    rw [h_int, hxeq i j]
    simp only [matZ, Matrix.of_apply, e.apply_symm_apply]
  have hx_mem : x ∈ GammaMN M N := gamma_mul_le_gammaMN M N hxMN
  have hg_mem1 : x⁻¹ * δ ∈ Gamma1 N :=
    (Gamma1 N).mul_mem ((Gamma1 N).inv_mem (GammaMN_le_Gamma1 M N hx_mem)) hδ
  have hg_mem0 : x⁻¹ * δ ∈ Gamma0 l := by
    rw [mem_Gamma0_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h10 : (((x⁻¹ * δ : SL(2, ℤ)) 1 0 : ℤ) : ZMod l) =
        ((-(x 1 0 : ℤ) : ZMod l) * ((δ 0 0 : ℤ) : ZMod l) +
          ((x 0 0 : ℤ) : ZMod l) * ((δ 1 0 : ℤ) : ZMod l)) := by
      rw [show ((x⁻¹ * δ : SL(2, ℤ)) 1 0) =
          ((x⁻¹ * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 from rfl,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      change (((x⁻¹ 1 0 * δ 0 0 + x⁻¹ 1 1 * δ 1 0 : ℤ) : ℤ) : ZMod l) = _
      rw [Matrix.SpecialLinearGroup.inv_apply_one_zero,
        Matrix.SpecialLinearGroup.inv_apply_one_one]
      push_cast
      ring
    rw [h10, ← hxl 0 0, ← hxl 1 0]
    ring
  exact ⟨x, hx_mem, x⁻¹ * δ, ⟨hg_mem1, hg_mem0⟩, by group⟩

/-- **Scaling and Hecke compatibility of the Beilinson regulator pairing**:
pulling back both units of `X(GammaMN M N)` along `gammaMNInfUpper0ScaleComap` (`τ ↦ τ / l`)
transfers across to the Hecke-diamond operator `⟨l⟩⁻¹ T_l` on `f : S₂(Γ₁(N))`. -/
theorem beilinsonRegulatorPairing_infUpper0ScaleComap (M N l : ℕ) [NeZero M] [NeZero N]
    [NeZero l] (hlM : Nat.Coprime l M) (hlN : Nat.Coprime l N)
    {u₁ u₂ : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    beilinsonRegulatorPairing
        (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₁)
        (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₂)
        (CuspForm.restrict (Subgroup.map_mono (inf_le_left.trans (GammaMN_le_Gamma1 M N))) f) =
      beilinsonRegulatorPairing u₁ u₂
        (CuspForm.restrict (Subgroup.map_mono (GammaMN_le_Gamma1 M N))
          (diamondOpCusp 2 (ZMod.unitOfCoprime l hlN)⁻¹ (heckeTCuspNat 2 l f))) := by
  let H := GammaMN M N
  let H' := GammaMN M N ⊓ GammaUpper0 l
  let H_conj := GammaMN M N ⊓ Gamma0 l
  have hH_conj_fin : H_conj.FiniteIndex :=
    Subgroup.finiteIndex_of_le (le_inf ((gamma_mul_le_gammaMN M N).trans'
      (Gamma_le_Gamma_of_dvd (dvd_mul_right _ _))) ((Gamma_le_Gamma0 l).trans'
        (Gamma_le_Gamma_of_dvd (dvd_mul_left _ _))))
  let u₁' := Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₁
  let u₂' := Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₂
  have hu₁' : ∀ τ : ℍ, (u₁' : MeromorphicFunction (H'.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁' : MeromorphicFunction (H'.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := fun τ ↦ by
    simpa [u₁', gammaMNInfUpper0ScaleComap_apply_ofQuotient] using hu₁ ((TauCeti.scaleGL l)⁻¹ • τ)
  have hu₂' : ∀ τ : ℍ, (u₂' : MeromorphicFunction (H'.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂' : MeromorphicFunction (H'.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := fun τ ↦ by
    simpa [u₂', gammaMNInfUpper0ScaleComap_apply_ofQuotient] using hu₂ ((TauCeti.scaleGL l)⁻¹ • τ)
  let S' : Set ℍ := ⋃ q : SL(2, ℤ) ⧸ H'.withCenter, (q.out)⁻¹ • fdo
  have hS' : MeasureTheory.IsFundamentalDomain
      (H'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S' volume :=
    isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter H'
  have hconj_eq : ConjAct.toConjAct (TauCeti.scaleGL l)⁻¹ • H'.map (mapGL ℝ) =
      H_conj.map (mapGL ℝ) :=
    conjAct_inv_scaleGL_GammaMN_inf_GammaUpper0 M N l hlM hlN
  have hconj_sym : ConjAct.toConjAct ((TauCeti.scaleGL l)⁻¹)⁻¹ • H_conj.map (mapGL ℝ) =
      H'.map (mapGL ℝ) := by
    rw [inv_inv, ← hconj_eq, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have hS_conj : MeasureTheory.IsFundamentalDomain
      (H_conj.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      ((TauCeti.scaleGL l)⁻¹ • S') volume :=
    ModularGroup.isFundamentalDomain_smul_of_inv_conjAct_eq hconj_sym hS'
  have h_le_conj : H_conj ≤ H := inf_le_left
  let S_H : Set ℍ := ⋃ q : SL(2, ℤ) ⧸ H.withCenter, (q.out)⁻¹ • fdo
  have hS_H : MeasureTheory.IsFundamentalDomain
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S_H volume :=
    isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter H
  let SGL := (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
    (HeckeRing.GLn.natDiagGL 2 ![1, l])).adjugate
  have hSGL : SGL = TauCeti.scaleGL l := adjugate_map_natDiagGL_one_l l
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) :=
    ConjAct.toConjAct SGL⁻¹ • (Gamma1 N).map (mapGL ℝ)
  have h𝒢_inf : H_conj.map (mapGL ℝ) = 𝒢 ⊓ H.map (mapGL ℝ) := by
    refine le_antisymm (le_inf ?_ (Subgroup.map_mono h_le_conj)) ?_
    · dsimp only [𝒢]
      rw [hSGL, ← hconj_eq]
      exact Subgroup.pointwise_smul_le_pointwise_smul_iff.2
        (Subgroup.map_mono (inf_le_left.trans (GammaMN_le_Gamma1 M N)))
    · rintro _ ⟨h𝒢x, ⟨γ, hγH, rfl⟩⟩
      change mapGL ℝ γ ∈ 𝒢 at h𝒢x
      dsimp only [𝒢] at h𝒢x
      rw [hSGL, TauCeti.mem_conjAct_inv_scaleGL_iff] at h𝒢x
      obtain ⟨δ, _hδ1, hδeq⟩ := h𝒢x
      have h10 : ((mapGL ℝ δ * TauCeti.scaleGL l : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (γ 1 0 : ℝ) := by
        have hmul : mapGL ℝ δ * TauCeti.scaleGL l = TauCeti.scaleGL l * mapGL ℝ γ := by
          rw [hδeq, inv_mul_cancel_right]
        simp [hmul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.coe_scaleGL]
      have h10' : (γ 1 0 : ℤ) = (l : ℤ) * (δ 1 0 : ℤ) := by
        have : ((δ 1 0 : ℤ) : ℝ) * (l : ℝ) = (γ 1 0 : ℝ) := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.coe_scaleGL] using h10
        exact_mod_cast (this.symm.trans (mul_comm _ _))
      have hγ0 : γ ∈ Gamma0 l := mem_Gamma0_iff_dvd.mpr ⟨δ 1 0, h10'⟩
      exact ⟨γ, ⟨hγH, hγ0⟩, rfl⟩
  have hfin_conj_H : (H_conj.map (mapGL ℝ)).IsFiniteRelIndex (H.map (mapGL ℝ)) :=
    (@Subgroup.isFiniteRelIndex_of_finiteIndex _ _ H_conj H hH_conj_fin).map (mapGL ℝ)
  have hfin_𝒢_H : 𝒢.IsFiniteRelIndex (H.map (mapGL ℝ)) := by
    have hinf_fin : (𝒢 ⊓ H.map (mapGL ℝ)).IsFiniteRelIndex (H.map (mapGL ℝ)) :=
      h𝒢_inf ▸ hfin_conj_H
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex] at hinf_fin ⊢
    exact @Subgroup.finiteIndex_of_le _ _ _ _ hinf_fin
      (Subgroup.subgroupOf_mono (H.map (mapGL ℝ)) (inf_le_left : 𝒢 ⊓ H.map (mapGL ℝ) ≤ 𝒢))
  have hfin_𝒢_G1 : 𝒢.IsFiniteRelIndex ((Gamma1 N).map (mapGL ℝ)) := by
    simpa [𝒢, SGL] using
      HeckeRing.GL2.isFiniteRelIndex_adjugate_natDiagGL (N := N) (n := l) hlN
  let ι := (H.map (mapGL ℝ)) ⧸ 𝒢.subgroupOf (H.map (mapGL ℝ))
  let _instFin : Fintype ι := Fintype.ofFinite ι
  let eH := Subgroup.equivMapOfInjective H (mapGL ℝ) Matrix.SpecialLinearGroup.mapGL_injective
  let γ : ι → SL(2, ℤ) := fun q ↦ ((eH.symm q.out : H) : SL(2, ℤ))⁻¹
  have hγ : ∀ i : ι, γ i ∈ H := fun i ↦ H.inv_mem (eH.symm i.out).2
  have hneg : (-1 : SL(2, ℤ)) ∈ H → (-1 : SL(2, ℤ)) ∈ H_conj := fun h ↦
    ⟨h, mem_Gamma0_iff_dvd.mpr (by simp)⟩
  have hbij_SL : Function.Bijective (fun i : ι ↦
      (QuotientGroup.mk ⟨(γ i)⁻¹, H.le_withCenter (H.inv_mem (hγ i))⟩ :
        H.withCenter ⧸ H_conj.withCenter.subgroupOf H.withCenter)) := by
    have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) → GL (Fin 2) ℝ) :=
      Matrix.SpecialLinearGroup.mapGL_injective
    have key : ∀ y : H.map (mapGL ℝ),
        ((eH.symm y : H) : SL(2, ℤ)) ∈ H_conj ↔ (y : GL (Fin 2) ℝ) ∈ 𝒢 := by
      intro y
      have hy : mapGL ℝ ((eH.symm y : H) : SL(2, ℤ)) = y := by
        rw [← Subgroup.coe_equivMapOfInjective_apply H (mapGL ℝ) hinj, MulEquiv.apply_symm_apply]
      rw [← Subgroup.mem_map_iff_mem hinj, h𝒢_inf, Subgroup.mem_inf, hy]
      exact and_iff_left y.2
    let E : ι ≃ H ⧸ H_conj.subgroupOf H := Quotient.congr eH.symm.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_inv,
        ← map_mul, key]
    have hE : (fun i : ι ↦ (QuotientGroup.mk ⟨(γ i)⁻¹, H.inv_mem (hγ i)⟩ :
        H ⧸ H_conj.subgroupOf H)) = E := by
      funext i
      have hsub : (⟨(γ i)⁻¹, H.inv_mem (hγ i)⟩ : H) = eH.symm i.out := by
        ext; simp [γ]
      rw [hsub]
      conv_rhs => rw [← QuotientGroup.out_eq' i]
      rfl
    have hbij_H : Function.Bijective (fun i : ι ↦
        (QuotientGroup.mk ⟨(γ i)⁻¹, H.inv_mem (hγ i)⟩ : H ⧸ H_conj.subgroupOf H)) := by
      rw [hE]
      exact E.bijective
    refine ⟨fun i₁ i₂ hii' ↦ hbij_H.1 (QuotientGroup.eq.mpr ?_), fun q ↦ ?_⟩
    · have hx : ((γ i₁)⁻¹)⁻¹ * (γ i₂)⁻¹ ∈ H ⊓ H_conj.withCenter :=
        ⟨H.mul_mem (H.inv_mem (H.inv_mem (hγ i₁))) (H.inv_mem (hγ i₂)),
          Subgroup.mem_subgroupOf.mp
            ((QuotientGroup.eq (s := H_conj.withCenter.subgroupOf _)).mp hii')⟩
      rwa [Subgroup.inf_withCenter_eq_of_le h_le_conj hneg] at hx
    · obtain ⟨x, hx, hsign⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp q.out.2
      obtain ⟨i, hi⟩ := hbij_H.2 (QuotientGroup.mk ⟨x, hx⟩)
      have hix : ((γ i)⁻¹)⁻¹ * x ∈ H_conj := by
        have := (QuotientGroup.eq (s := H_conj.subgroupOf H)).mp hi
        rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at this
      refine ⟨i, ?_⟩
      rw [← QuotientGroup.out_eq' q]
      refine QuotientGroup.eq.mpr (Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr ⟨_, hix, ?_⟩)
      rw [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      rcases hsign with hsign | hsign <;> rw [hsign]
      · exact Or.inl rfl
      · exact Or.inr (mul_neg _ _)
  obtain ⟨hS_conj', hdisj, hmeas⟩ :=
    isFundamentalDomain_iUnion_smul_of_transversal h_le_conj γ hγ hbij_SL
  have hscale_grp : H_conj.map (mapGL ℝ) ≤ 𝒢 := h𝒢_inf.trans_le inf_le_left
  let F₀ : CuspForm 𝒢 2 := CuspForm.translate f SGL
  let F_conj : CuspForm (H_conj.map (mapGL ℝ)) 2 := CuspForm.restrict hscale_grp F₀
  have hform_scale := beilinsonRegulatorForm_infUpper0ScaleComap M N l hlM
    (fun τ ↦ (hu₁ τ).2) (fun τ ↦ (hu₂ τ).2)
  have hstep1 : beilinsonRegulatorPairing u₁' u₂'
        (CuspForm.restrict (Subgroup.map_mono (inf_le_left.trans (GammaMN_le_Gamma1 M N))) f) =
      UpperHalfPlane.peterssonInner 2 ((TauCeti.scaleGL l)⁻¹ • S')
        (beilinsonRegulatorForm u₁ u₂) ⇑F_conj := by
    rw [beilinsonRegulatorPairing_eq_peterssonInner_of_isFundamentalDomain hu₁' hu₂' _ hS',
      hform_scale]
    have hf_slash : ⇑(CuspForm.restrict
        (Subgroup.map_mono ((inf_le_left : H' ≤ H).trans (GammaMN_le_Gamma1 M N))) f) =
        ⇑F_conj ∣[(2 : ℤ)] (TauCeti.scaleGL l)⁻¹ := by
      funext τ
      rw [CuspForm.coe_restrict, CuspForm.coe_restrict, CuspForm.coe_translate, hSGL,
        ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [hf_slash,
      UpperHalfPlane.peterssonInner_slash_slash_of_det_pos 2 (val_det_inv_scaleGL_pos l)]
    simp
  have hu₁_conj : ∀ τ : ℍ, ((Units.map (Subgroup.compactifiedQuotientComap
      (Subgroup.map_mono h_le_conj)).toRingHom.toMonoidHom u₁) :
      MeromorphicFunction (H_conj.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      ((Units.map (Subgroup.compactifiedQuotientComap
      (Subgroup.map_mono h_le_conj)).toRingHom.toMonoidHom u₁) :
      MeromorphicFunction (H_conj.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := fun τ ↦ by
    simpa [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk] using hu₁ τ
  have hu₂_conj : ∀ τ : ℍ, ((Units.map (Subgroup.compactifiedQuotientComap
      (Subgroup.map_mono h_le_conj)).toRingHom.toMonoidHom u₂) :
      MeromorphicFunction (H_conj.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      ((Units.map (Subgroup.compactifiedQuotientComap
      (Subgroup.map_mono h_le_conj)).toRingHom.toMonoidHom u₂) :
      MeromorphicFunction (H_conj.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := fun τ ↦ by
    simpa [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk] using hu₂ τ
  have hinv_conj : ∀ (g : H_conj.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (τ : ℍ),
      UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑F_conj
        ((g : PSL(2, ℤ)) • τ) =
      UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑F_conj τ := by
    intro g τ
    rw [← beilinsonRegulatorForm_comap (Subgroup.map_mono h_le_conj) u₁ u₂]
    exact petersson_beilinsonRegulatorForm_psl_smul_of_mem _ _ F_conj g τ
  have hstep2 : UpperHalfPlane.peterssonInner 2 ((TauCeti.scaleGL l)⁻¹ • S')
        (beilinsonRegulatorForm u₁ u₂) ⇑F_conj =
      UpperHalfPlane.peterssonInner 2 (⋃ i : ι, γ i • S_H)
        (beilinsonRegulatorForm u₁ u₂) ⇑F_conj := by
    rw [UpperHalfPlane.peterssonInner_def, UpperHalfPlane.peterssonInner_def]
    exact hS_conj.setIntegral_eq hS_conj' hinv_conj
  have htr_coe : ⇑(CuspForm.trace (H.map (mapGL ℝ)) F₀) = ∑ i : ι, ⇑F_conj ∣[(2 : ℤ)] γ i := by
    rw [CuspForm.coe_trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq_eq : (i.out : GL (Fin 2) ℝ)⁻¹ =
        Matrix.SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) (γ i)) := by
      have h1 : (γ i)⁻¹ = ((eH.symm i.out : H) : SL(2, ℤ)) := by simp [γ]
      have h2 : mapGL ℝ (γ i)⁻¹ = (i.out : GL (Fin 2) ℝ) := by
        rw [h1, ← Subgroup.coe_equivMapOfInjective_apply H (mapGL ℝ)
          Matrix.SpecialLinearGroup.mapGL_injective, MulEquiv.apply_symm_apply]
      rw [← h2, ← map_inv, inv_inv]
      rfl
    conv_lhs => rw [← Quotient.out_eq i]
    rw [SlashInvariantForm.quotientFunc_mk, _root_.ModularForm.SL_slash, CuspForm.coe_restrict,
      hq_eq]
  have hint_γ : ∀ i : ι, IntegrableOn
      (UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑F_conj)
      (γ i • S_H) volume := fun i ↦ by
    rw [Set.smul_set_iUnion,
      show (⋃ q : SL(2, ℤ) ⧸ H.withCenter, γ i • ((q.out)⁻¹ • fdo)) =
        ⋃ q ∈ (Finset.univ : Finset (SL(2, ℤ) ⧸ H.withCenter)), (γ i * (q.out)⁻¹) • fdo by
        ext τ; simp [← mul_smul]]
    refine integrableOn_finset_iUnion.mpr fun q _ ↦ ?_
    have hcomp := integrableOn_petersson_beilinsonRegulatorForm_smul_fdo hu₁_conj hu₂_conj F_conj
      (γ i * (q.out)⁻¹)
    rwa [beilinsonRegulatorForm_comap (Subgroup.map_mono h_le_conj) u₁ u₂] at hcomp
  have hint_slash : ∀ i : ι, IntegrableOn
      (fun τ ↦ UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂)
        (⇑F_conj ∣[(2 : ℤ)] γ i) τ) S_H volume := fun i ↦ by
    have hinv : beilinsonRegulatorForm u₁ u₂ =
        beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] γ i :=
      (beilinsonRegulatorForm_slash u₁ u₂ (H.le_withCenter (hγ i))).symm
    have hcomp : (fun τ ↦ UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂)
        (⇑F_conj ∣[(2 : ℤ)] γ i) τ) =
        (UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑F_conj) ∘ (γ i • ·) := by
      funext τ
      rw [Function.comp_apply]
      conv_lhs => rw [hinv]
      exact UpperHalfPlane.petersson_slash_SL 2 _ _ (γ i) τ
    rw [hcomp]
    have hi := hint_γ i
    rw [← Set.image_smul, (measurePreserving_smul (γ i) volume).integrableOn_image
      (measurableEmbedding_const_smul (γ i))] at hi
    exact hi
  have htr_eq : CuspForm.trace (H.map (mapGL ℝ)) F₀ =
      CuspForm.restrict (Subgroup.map_mono (GammaMN_le_Gamma1 M N))
        (diamondOpCusp 2 (ZMod.unitOfCoprime l hlN)⁻¹ (heckeTCuspNat 2 l f)) := by
    have hcop : Nat.Coprime l (M * N) := hlM.mul_right hlN
    have hmul : ∀ h ∈ (Gamma1 N).map (mapGL ℝ), ∃ a ∈ H.map (mapGL ℝ), ∃ g ∈ 𝒢, a * g = h := by
      rintro _ ⟨δ, hδ, rfl⟩
      obtain ⟨a, ha, g, hg, rfl⟩ := exists_mul_GammaMN_inf_Gamma0_eq_of_mem_Gamma1 M N l hcop hδ
      refine ⟨mapGL ℝ a, ⟨a, ha, rfl⟩, mapGL ℝ g, ?_, (map_mul _ a g).symm⟩
      dsimp only [𝒢]
      rw [hSGL, TauCeti.mem_conjAct_inv_scaleGL_iff]
      obtain ⟨c, hc⟩ := mem_Gamma0_iff_dvd.mp hg.2
      have h10 : (N : ℤ) ∣ (l : ℤ) * c := hc ▸ (mem_Gamma1_iff_dvd_lowerRow.mp hg.1).1
      have hNc : (N : ℤ) ∣ c :=
        (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hlN.symm)).dvd_of_dvd_mul_left h10
      have hconj_g : TauCeti.conjScale l g c hc ∈ Gamma1 N :=
        mem_Gamma1_of_dvd_lowerRow (by simpa using hNc)
          (by simpa using (mem_Gamma1_iff_dvd_lowerRow.mp hg.1).2)
      exact ⟨TauCeti.conjScale l g c hc, hconj_g, (TauCeti.mapGL_conjScale g c hc).symm⟩
    have hr := CuspForm.restrict_trace (Subgroup.map_mono (GammaMN_le_Gamma1 M N)) hmul F₀
    rw [← hr]
    congr 1
    dsimp only [F₀, SGL]
    exact HeckeRing.GL2.trace_translate_adjugate_natDiagGL_eq_diamondOpCusp_heckeTCuspNat
      2 hlN f
  rw [hstep1, hstep2, UpperHalfPlane.peterssonInner_def, integral_iUnion_fintype hmeas hdisj hint_γ,
    ← htr_eq, beilinsonRegulatorPairing_eq_peterssonInner_of_isFundamentalDomain hu₁ hu₂ _ hS_H,
    htr_coe, UpperHalfPlane.peterssonInner_sum_right 2 S_H Finset.univ _ _ fun i _ ↦ hint_slash i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv : beilinsonRegulatorForm u₁ u₂ =
      beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] γ i :=
    (beilinsonRegulatorForm_slash u₁ u₂ (H.le_withCenter (hγ i))).symm
  conv_rhs => rw [hinv]
  rw [UpperHalfPlane.peterssonInner_slash_slash_SL, UpperHalfPlane.peterssonInner_def]

/-- **Scaling compatibility through `gammaMNInvScaleComap`**: pulling back along
`gammaMNInvScaleComap` at level `GammaMN M' N` (`l * M ∣ M'`) introduces the finite index
`[(GammaMN M N ⊓ GammaUpper0 l).withCenter : (GammaMN M' N).withCenter]` and applies `⟨l⟩⁻¹ T_l`. -/
theorem beilinsonRegulatorPairing_comap_invScale (M N l M' : ℕ) [NeZero M] [NeZero N]
    [NeZero l] [NeZero M'] (hM' : l * M ∣ M') (hlM : Nat.Coprime l M) (hlN : Nat.Coprime l N)
    {u₁ u₂ : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    have hsub : (GammaMN M' N).map (mapGL ℝ) ≤
        (Gamma1 N).map (mapGL ℝ) :=
      Subgroup.map_mono (GammaMN_le_Gamma1 M' N)
    beilinsonRegulatorPairing
        (Units.map (gammaMNInvScaleComap hM').toRingHom.toMonoidHom u₁)
        (Units.map (gammaMNInvScaleComap hM').toRingHom.toMonoidHom u₂)
        (CuspForm.restrict hsub f) =
      (((GammaMN M' N).withCenter.relIndex
          (GammaMN M N ⊓ GammaUpper0 l).withCenter : ℕ) : ℂ) *
        beilinsonRegulatorPairing u₁ u₂
          (CuspForm.restrict (Subgroup.map_mono (GammaMN_le_Gamma1 M N))
            (diamondOpCusp 2 (ZMod.unitOfCoprime l hlN)⁻¹ (heckeTCuspNat 2 l f))) := by
  have hle_SL : GammaMN M' N ≤
      GammaMN M N ⊓ GammaUpper0 l := by
    refine le_inf (GammaMN_le_GammaMN_of_dvd (dvd_of_mul_left_dvd hM') dvd_rfl) ?_
    intro γ hγ
    rw [mem_GammaUpper0_iff_dvd]
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_of_mul_right_dvd hM'))
      (mem_GammaUpper1_iff_dvd_upperRow.mp (GammaMN_le_GammaUpper1 M' N hγ)).2
  have hmap : (GammaMN M' N).map sl2zToPSL2R ≤
      (GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R :=
    Subgroup.map_mono hle_SL
  have hle : (GammaMN M' N).map (mapGL ℝ) ≤
      (GammaMN M N ⊓ GammaUpper0 l).map (mapGL ℝ) :=
    Subgroup.map_mono hle_SL
  have hcomp : ∀ u : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ,
      Units.map (gammaMNInvScaleComap hM').toRingHom.toMonoidHom u =
        Units.map (Subgroup.compactifiedQuotientComap hmap).toRingHom.toMonoidHom
          (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u) := by
    intro u
    ext : 1
    apply _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    intro τ
    simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, gammaMNInvScaleComap_apply_ofQuotient,
      Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk, gammaMNInfUpper0ScaleComap_apply_ofQuotient]
  intro hsub
  rw [hcomp u₁, hcomp u₂]
  have hres : CuspForm.restrict hsub f =
      CuspForm.restrict hle
        (CuspForm.restrict (Subgroup.map_mono (inf_le_left.trans (GammaMN_le_Gamma1 M N))) f) := by
    ext τ
    rfl
  rw [hres, beilinsonRegulatorPairing_comap hmap hle,
    beilinsonRegulatorPairing_infUpper0ScaleComap M N l hlM hlN hu₁ hu₂ f]

end ScaleAndHecke

/-! ### Kato Euler factor at a good prime -/

section KatoEulerFactor

/-- **Kato Euler factor identity on `cuspFormCharSpace 2 χ` Hecke eigenvectors**:
for `l` coprime to `M * N` and `f ∈ cuspFormCharSpace 2 χ` with `heckeTCuspNat 2 l f = a_l • f`,
the scaled regulator combination produces `-l * (1 - (χ(l)⁻¹ * a_l) l⁻¹ + χ(l)⁻¹ l⁻¹)`. -/
theorem beilinsonRegulatorPairing_katoEulerFactor_of_mem_cuspFormCharSpace
    (M N l : ℕ) [NeZero M] [NeZero N] [NeZero l] (hlM : Nat.Coprime l M)
    (hlN : Nat.Coprime l N) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2}
    (hfχ : f ∈ cuspFormCharSpace 2 χ) (a_l : ℂ) (hfT : heckeTCuspNat 2 l f = a_l • f)
    {u₁ u₂ : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    let hsub : (GammaMN M N).map (mapGL ℝ) ≤
        (Gamma1 N).map (mapGL ℝ) :=
      Subgroup.map_mono (GammaMN_le_Gamma1 M N)
    let hsub' : (GammaMN M N ⊓ GammaUpper0 l).map (mapGL ℝ) ≤
        (Gamma1 N).map (mapGL ℝ) :=
      Subgroup.map_mono (inf_le_left.trans (GammaMN_le_Gamma1 M N))
    beilinsonRegulatorPairing
        (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₁)
        (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₂)
        (CuspForm.restrict hsub' f) -
      (l : ℂ) * beilinsonRegulatorPairing u₁ u₂ (CuspForm.restrict hsub f) -
      beilinsonRegulatorPairing u₁ u₂
        (CuspForm.restrict hsub (diamondOpCusp 2 (ZMod.unitOfCoprime l hlN)⁻¹ f)) =
      (-(l : ℂ)) * (1 - ((χ (ZMod.unitOfCoprime l hlN) : ℂ)⁻¹ * a_l) * (l : ℂ)⁻¹ +
        (χ (ZMod.unitOfCoprime l hlN) : ℂ)⁻¹ * (l : ℂ)⁻¹) *
        beilinsonRegulatorPairing u₁ u₂ (CuspForm.restrict hsub f) := by
  intro hsub hsub'
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hdiam : diamondOpCusp 2 (ZMod.unitOfCoprime l hlN)⁻¹ f =
      (χ (ZMod.unitOfCoprime l hlN) : ℂ)⁻¹ • f := by
    rw [TauCeti.diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 χ _ hfχ, map_inv,
      Units.val_inv_eq_inv_val]
  have hT_diam : diamondOpCusp 2 (ZMod.unitOfCoprime l hlN)⁻¹ (heckeTCuspNat 2 l f) =
      ((χ (ZMod.unitOfCoprime l hlN) : ℂ)⁻¹ * a_l) • f := by
    rw [hfT, map_smul, hdiam, smul_smul, mul_comm]
  have hres_smul : ∀ (c : ℂ) (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2),
      CuspForm.restrict hsub (c • g) = c • CuspForm.restrict hsub g := fun c g ↦ by
    ext τ
    simp
  rw [beilinsonRegulatorPairing_infUpper0ScaleComap M N l hlM hlN hu₁ hu₂ f, hT_diam, hdiam,
    hres_smul, hres_smul, beilinsonRegulatorPairing_smul_right,
    beilinsonRegulatorPairing_smul_right]
  field_simp [hl0]
  ring

/-- **Kato Euler factor identity at a good prime `l ∤ M * N` on `EigenformAwayFromLevel N 2`**:
combining `beilinsonRegulatorPairing_infUpper0ScaleComap` with
`EigenformAwayFromLevel.eigenvalue_eq_mul_conj` (`a_l(f^*) = conj (a_l(f)) = χ(l)⁻¹ a_l(f)`)
yields `-l * (1 - a_l(f^*) l⁻¹ + χ^*(l) l⁻¹)`. -/
theorem beilinsonRegulatorPairing_katoEulerFactor_at_prime
    (M N l : ℕ) [NeZero M] [NeZero N] [NeZero l] (hl : Nat.Prime l)
    (hlM : Nat.Coprime l M) (hlN : Nat.Coprime l N)
    (f : HeckeRing.GL2.EigenformAwayFromLevel N 2)
    {u₁ u₂ : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    let hsub : (GammaMN M N).map (mapGL ℝ) ≤
        (Gamma1 N).map (mapGL ℝ) :=
      Subgroup.map_mono (GammaMN_le_Gamma1 M N)
    let hsub' : (GammaMN M N ⊓ GammaUpper0 l).map (mapGL ℝ) ≤
        (Gamma1 N).map (mapGL ℝ) :=
      Subgroup.map_mono (inf_le_left.trans (GammaMN_le_Gamma1 M N))
    beilinsonRegulatorPairing
        (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₁)
        (Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom u₂)
        (CuspForm.restrict hsub' f.toCuspForm) -
      (l : ℂ) * beilinsonRegulatorPairing u₁ u₂ (CuspForm.restrict hsub f.toCuspForm) -
      beilinsonRegulatorPairing u₁ u₂
        (CuspForm.restrict hsub (diamondOpCusp 2 (ZMod.unitOfCoprime l hlN)⁻¹ f.toCuspForm)) =
      (-(l : ℂ)) * (1 - conj (f.eigenvalue ⟨l, hl.pos⟩ hlN) * (l : ℂ)⁻¹ +
        (f.χ (ZMod.unitOfCoprime l hlN) : ℂ)⁻¹ * (l : ℂ)⁻¹) *
        beilinsonRegulatorPairing u₁ u₂ (CuspForm.restrict hsub f.toCuspForm) := by
  have heig : heckeTCuspNat 2 l f.toCuspForm = f.eigenvalue ⟨l, hl.pos⟩ hlN • f.toCuspForm := by
    have h := congrArg Subtype.val
      (f.heckeRingHomCuspCharSpace_heckeTGeneratorGamma0_eq_smul
        (x := ⟨f.toCuspForm, f.mem_charSpace⟩) rfl rfl hl hlN)
    rw [HeckeRing.GL2.coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 2 f.χ hl] at h
    exact h
  have hconj : (f.χ (ZMod.unitOfCoprime l hlN) : ℂ)⁻¹ * f.eigenvalue ⟨l, hl.pos⟩ hlN =
      conj (f.eigenvalue ⟨l, hl.pos⟩ hlN) := by
    have hmul := f.eigenvalue_eq_mul_conj hl hlN
    have hu : (f.χ (ZMod.unitOfCoprime l hlN) : ℂ) ≠ 0 := Units.ne_zero _
    conv_lhs => rw [hmul]
    rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  simpa only [hconj] using
    beilinsonRegulatorPairing_katoEulerFactor_of_mem_cuspFormCharSpace M N l hlM hlN
      f.mem_charSpace (f.eigenvalue ⟨l, hl.pos⟩ hlN) heig hu₁ hu₂

/-- **Regulator pairing of the coprime Kato norm identity (`katoNorm_step2_coprime_GammaUpper0`)**:
pairing the norm-pushed Siegel cup `{N_{H'/H}(u₁a_scaled), u₂}` with `f` transfers via
`beilinsonRegulatorPairing_milnorNorm_left` to `{u₁a_scaled, comap u₂}` against `restrict f`,
while the constant sign term `(-1)^E` vanishes by `beilinsonRegulatorPairing_neg_one_pow_left`. -/
theorem beilinsonRegulatorPairing_katoNorm_step2_coprime
    (M N l : ℕ) [NeZero M] [NeZero N] [NeZero l] (_hl : Nat.Prime l)
    (hcop : Nat.Coprime l (M * N)) {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁)
    (hu₁a : ∀ τ : ℍ, (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀ :
      MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀ :
        MeromorphicFunction
          ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁ :
      MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁ :
        MeromorphicFunction
          ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm ((GammaMN M N).map (mapGL ℝ)) 2) :
    have hlM : Nat.Coprime l M := hcop.coprime_dvd_right (dvd_mul_right M N)
    let u₁a_scaled := Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toRingHom.toMonoidHom
      (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
    let u₂ := gammaMNUnitRight M N hd6 a₁ ha₁ hda₁
    ∀ (norm_u₁a : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ),
      (norm_u₁a : MeromorphicFunction _) = subgroupFunctionFieldNorm
        (inf_le_left : GammaMN M N ⊓ GammaUpper0 l ≤ GammaMN M N)
        (u₁a_scaled : MeromorphicFunction _) →
      beilinsonRegulatorPairing norm_u₁a u₂ f -
        ((l + 1 : ℕ) : ℂ) * beilinsonRegulatorPairing (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀) u₂ f +
        beilinsonRegulatorPairing (Units.map (algebraMap ℂ
          (MeromorphicFunction
            ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
          (((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2)) ^ (l + 1))) u₂ f =
      beilinsonRegulatorPairing u₁a_scaled
        (Units.map (gammaMNInfUpper0Comap M N l).toRingHom.toMonoidHom u₂)
        (CuspForm.restrict (Subgroup.map_mono inf_le_left) f) -
        ((l + 1 : ℕ) : ℂ) *
          beilinsonRegulatorPairing (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀) u₂ f := by
  intro hlM u₁a_scaled u₂ norm_u₁a hnorm
  have hK : _root_.CongruenceSubgroup.Gamma (l * M * N) ≤
      GammaMN M N ⊓ GammaUpper0 l :=
    le_inf ((gamma_mul_le_gammaMN M N).trans' (Gamma_le_Gamma_of_dvd (by
      rw [mul_assoc]; exact dvd_mul_left _ _)))
      ((Gamma_le_GammaUpper0 l).trans' (Gamma_le_Gamma_of_dvd (by
        rw [mul_assoc]; exact dvd_mul_right _ _)))
  have hu₁s : ∀ τ : ℍ, (u₁a_scaled : MeromorphicFunction
      ((GammaMN M N ⊓ GammaUpper0 l).map
        sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁a_scaled : MeromorphicFunction
        ((GammaMN M N ⊓ GammaUpper0 l).map
          sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := fun τ ↦ by
    simpa [u₁a_scaled, gammaMNInfUpper0ScaleComap_apply_ofQuotient] using
      hu₁a ((TauCeti.scaleGL l)⁻¹ • τ)
  have hcomap_eq : Units.map (Subgroup.compactifiedQuotientComap
        (Subgroup.map_mono (inf_le_left :
          GammaMN M N ⊓ GammaUpper0 l ≤
            GammaMN M N))).toRingHom.toMonoidHom u₂ =
      Units.map (gammaMNInfUpper0Comap M N l).toRingHom.toMonoidHom u₂ := by
    ext : 1
    apply _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    intro τ
    simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
      gammaMNInfUpper0Comap_apply_ofQuotient]
  rw [beilinsonRegulatorPairing_const_left _ (by simp) u₂ f, add_zero,
    beilinsonRegulatorPairing_milnorNorm_left (l * M * N) hK inf_le_left hu₁s hu₂ hnorm f,
    hcomap_eq]

end KatoEulerFactor

/-! ### Modular symbols period map and `L`-function Euler-product bridge -/

section PeriodAndLValueBridge

/-- The constant binary form `1` of degree `0` in `homogeneousSubmodule (Fin 2) R 0`,
corresponding to weight `k = 2` (`w = 0`) in `TauCeti.ModularSymbols.periodMap`. -/
@[expose] def degreeZeroUnitBinaryForm (R : Type*) [CommRing R] :
    MvPolynomial.homogeneousSubmodule (Fin 2) R 0 :=
  ⟨1, MvPolynomial.isHomogeneous_one (Fin 2) R⟩

@[simp]
theorem coe_degreeZeroUnitBinaryForm (R : Type*) [CommRing R] :
    (degreeZeroUnitBinaryForm R : MvPolynomial (Fin 2) R) = 1 := rfl

/-- **Weight-2 period value at `L(f, 1)`**: evaluating `TauCeti.ModularSymbols.periodMap` on
`symbol (Gamma1 N) ∞ 0 1` produces `(-2πi)⁻¹ * ModularForm.L _ f 1`. -/
theorem periodMap_k2_zero_infty_eq_L (R : Type*) [CommRing R] [Algebra R ℂ] (N : ℕ) [NeZero N]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    TauCeti.ModularSymbols.periodMap R (Gamma1 N)
        (by decide : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2) f
        (TauCeti.ModularSymbols.symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
          (degreeZeroUnitBinaryForm R)) =
      (-2 * Real.pi * Complex.I)⁻¹ *
        _root_.ModularForm.L (by decide : (0 : ℤ) < 2) f 1 := by
  rw [TauCeti.ModularSymbols.periodMap_symbol]
  have hfun : TauCeti.ModularSymbols.periodIntegrand (R := R) f (degreeZeroUnitBinaryForm R) =
      fun τ ↦ f τ * (τ : ℂ) ^ 0 := by
    funext τ
    simp [TauCeti.ModularSymbols.periodIntegrand_apply]
  rw [hfun, TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L (by decide : (0 : ℤ) < 2) f 0]
  simp

/-- **Hecke equivariance of the weight-2 `L`-value period**: evaluating `periodMap` at
`heckeTSymbol R 0 N n (symbol (Gamma1 N) ∞ 0 1)` computes `(-2πi)⁻¹ * L(T_n f, 1)`. -/
theorem periodMap_heckeTCuspNat_zero_infty (R : Type*) [CommRing R] [Algebra R ℂ]
    (N n : ℕ) [NeZero N] [NeZero n]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    TauCeti.ModularSymbols.periodMap R (Gamma1 N)
        (by decide : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2) f
        (TauCeti.ModularSymbols.heckeTSymbol R 0 N n
          (TauCeti.ModularSymbols.symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
            (degreeZeroUnitBinaryForm R))) =
      (-2 * Real.pi * Complex.I)⁻¹ *
        _root_.ModularForm.L (by decide : (0 : ℤ) < 2) (heckeTCuspNat 2 n f) 1 := by
  have h1 := DFunLike.congr_fun
    (TauCeti.ModularSymbols.periodMap_heckeTCuspNat (R := R) N n
      (by decide : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2) f)
    (TauCeti.ModularSymbols.symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
      (degreeZeroUnitBinaryForm R))
  rw [LinearMap.comp_apply] at h1
  rw [← h1, periodMap_k2_zero_infty_eq_L]

/-- **Diamond equivariance of the weight-2 `L`-value period**: evaluating `periodMap` at
`diamondSymbol R 0 N d (symbol (Gamma1 N) ∞ 0 1)` computes `(-2πi)⁻¹ * L(⟨d⟩ f, 1)`. -/
theorem periodMap_diamondOpCusp_zero_infty (R : Type*) [CommRing R] [Algebra R ℂ]
    (N : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    TauCeti.ModularSymbols.periodMap R (Gamma1 N)
        (by decide : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2) f
        (TauCeti.ModularSymbols.diamondSymbol R 0 N d
          (TauCeti.ModularSymbols.symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
            (degreeZeroUnitBinaryForm R))) =
      (-2 * Real.pi * Complex.I)⁻¹ *
        _root_.ModularForm.L (by decide : (0 : ℤ) < 2) (diamondOpCusp 2 d f) 1 := by
  have h1 := DFunLike.congr_fun
    (TauCeti.ModularSymbols.periodMap_diamondOpCusp (R := R) N d
      (by decide : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2) f)
    (TauCeti.ModularSymbols.symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
      (degreeZeroUnitBinaryForm R))
  rw [LinearMap.comp_apply] at h1
  rw [← h1, periodMap_k2_zero_infty_eq_L]

/-- **Period-map and Euler-factor relation for good weight-2 eigenforms**: on
`EigenformAwayFromLevel N 2` at a prime `l ∤ N`, the `L`-value Euler factor `1 - a_l l⁻¹ + χ(l) l⁻¹`
scales the period map at `{∞, 0}` via `T_l` and `⟨l⟩`, and its complex conjugate equals the dual
Kato Euler factor `1 - conj(a_l) l⁻¹ + χ(l)⁻¹ l⁻¹` from
`beilinsonRegulatorPairing_katoEulerFactor_at_prime`. -/
theorem periodMap_katoEulerFactor_at_prime (N l : ℕ) [NeZero N] [NeZero l]
    (hl : Nat.Prime l) (hlN : Nat.Coprime l N)
    (f : HeckeRing.GL2.EigenformAwayFromLevel N 2) :
    let d := ZMod.unitOfCoprime l hlN
    let sym := TauCeti.ModularSymbols.symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
      (degreeZeroUnitBinaryForm ℂ)
    let pMap := TauCeti.ModularSymbols.periodMap ℂ (Gamma1 N)
      (by decide : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2) f.toCuspForm
    pMap sym - (l : ℂ)⁻¹ • pMap (TauCeti.ModularSymbols.heckeTSymbol ℂ 0 N l sym) +
        (l : ℂ)⁻¹ • pMap (TauCeti.ModularSymbols.diamondSymbol ℂ 0 N d sym) =
      (1 - f.eigenvalue ⟨l, hl.pos⟩ hlN * (l : ℂ)⁻¹ + (f.χ d : ℂ) * (l : ℂ)⁻¹) *
        ((-2 * Real.pi * Complex.I)⁻¹ *
          _root_.ModularForm.L (by decide : (0 : ℤ) < 2) f.toCuspForm 1) ∧
    conj (1 - f.eigenvalue ⟨l, hl.pos⟩ hlN * (l : ℂ)⁻¹ + (f.χ d : ℂ) * (l : ℂ)⁻¹) =
      1 - conj (f.eigenvalue ⟨l, hl.pos⟩ hlN) * (l : ℂ)⁻¹ + (f.χ d : ℂ)⁻¹ * (l : ℂ)⁻¹ := by
  intro d sym pMap
  have heig : heckeTCuspNat 2 l f.toCuspForm = f.eigenvalue ⟨l, hl.pos⟩ hlN • f.toCuspForm := by
    have h := congrArg Subtype.val
      (f.heckeRingHomCuspCharSpace_heckeTGeneratorGamma0_eq_smul
        (x := ⟨f.toCuspForm, f.mem_charSpace⟩) rfl rfl hl hlN)
    rw [HeckeRing.GL2.coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 2 f.χ hl] at h
    exact h
  have hdiam : diamondOpCusp 2 d f.toCuspForm = (f.χ d : ℂ) • f.toCuspForm :=
    TauCeti.diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 f.χ d f.mem_charSpace
  have hL_smul : ∀ (c : ℂ),
      _root_.ModularForm.L (by decide : (0 : ℤ) < 2) (c • f.toCuspForm) 1 =
        c * _root_.ModularForm.L (by decide : (0 : ℤ) < 2) f.toCuspForm 1 := by
    intro c
    have hΛ := _root_.ModularForm.L_apply_of_ne_zero (by decide : (0 : ℤ) < 2) (c • f.toCuspForm)
      (by norm_num : (1 : ℂ) ≠ 0)
    have hΛ₀ := _root_.ModularForm.L_apply_of_ne_zero (by decide : (0 : ℤ) < 2) f.toCuspForm
      (by norm_num : (1 : ℂ) ≠ 0)
    have hΛ_sm : _root_.ModularForm.Λ (by decide : (0 : ℤ) < 2) (c • f.toCuspForm) 1 =
        c * _root_.ModularForm.Λ (by decide : (0 : ℤ) < 2) f.toCuspForm 1 := by
      simp [CuspForm.Λ_eq_mellin, mellin, smul_eq_mul, MeasureTheory.integral_const_mul]
    rw [hΛ, hΛ₀, hΛ_sm]
    ring
  refine ⟨?_, ?_⟩
  · simp only [pMap, sym, periodMap_k2_zero_infty_eq_L, periodMap_heckeTCuspNat_zero_infty,
      periodMap_diamondOpCusp_zero_infty, heig, hdiam, hL_smul, smul_eq_mul]
    ring
  · have hnorm : ‖(f.χ d : ℂ)‖ = 1 := by
      have h := DirichletCharacter.unit_norm_eq_one (MulChar.ofUnitHom f.χ) d
      rwa [MulChar.ofUnitHom_coe] at h
    have hconjχ : conj (f.χ d : ℂ) = (f.χ d : ℂ)⁻¹ :=
      (Complex.inv_eq_conj hnorm).symm
    simp only [map_add, map_sub, map_one, map_mul, map_inv₀, Complex.conj_natCast, hconjχ]

/-- **Newform Euler-product and Kato regulator bridge**: for a weight-2 newform `f : Newform N 2`,
its `L`-function admits the convergent Euler product `Newform.L_eulerProduct_hasProd` on
`2 < s.re`, and at any good prime `l ∤ M * N` the regulator combination of
`beilinsonRegulatorPairing_katoEulerFactor_at_prime` captures the conjugate `s = 1` Euler factor
`1 - conj(a_l(f)) l⁻¹ + (χ(l))⁻¹ l⁻¹` matching the conjugate of the `L`-function's `l`-Euler
factor. -/
theorem newform_L_eulerProduct_and_katoEulerFactor (M N : ℕ) [NeZero M] [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (l : Nat.Primes)
    (hlM : Nat.Coprime l.val M) (hlN : Nat.Coprime l.val N)
    {u₁ u₂ : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    have _ : NeZero l.val := ⟨l.prop.ne_zero⟩
    let hsub : (GammaMN M N).map (mapGL ℝ) ≤
        (Gamma1 N).map (mapGL ℝ) :=
      Subgroup.map_mono (GammaMN_le_Gamma1 M N)
    let hsub' : (GammaMN M N ⊓ GammaUpper0 l.val).map
        (mapGL ℝ) ≤ (Gamma1 N).map (mapGL ℝ) :=
      Subgroup.map_mono (inf_le_left.trans (GammaMN_le_Gamma1 M N))
    (∀ {s : ℂ}, ((2 : ℤ) : ℝ) / 2 + 1 < s.re →
      HasProd (fun p : Nat.Primes ↦
          (1 - (qExpansion 1 f.toCuspForm).coeff p.val * (p.val : ℂ) ^ (-s) +
            f.dirichletLift p.val * (p.val : ℂ) ^ ((2 : ℤ) - 1) * (p.val : ℂ) ^ (-2 * s))⁻¹)
        (_root_.ModularForm.L (by decide : (0 : ℤ) < 2) f.toCuspForm s)) ∧
    beilinsonRegulatorPairing
        (Units.map (gammaMNInfUpper0ScaleComap M N l.val hlM).toRingHom.toMonoidHom u₁)
        (Units.map (gammaMNInfUpper0ScaleComap M N l.val hlM).toRingHom.toMonoidHom u₂)
        (CuspForm.restrict hsub' f.toCuspForm) -
      (l.val : ℂ) * beilinsonRegulatorPairing u₁ u₂ (CuspForm.restrict hsub f.toCuspForm) -
      beilinsonRegulatorPairing u₁ u₂
        (CuspForm.restrict hsub
          (diamondOpCusp 2 (ZMod.unitOfCoprime l.val hlN)⁻¹ f.toCuspForm)) =
      (-(l.val : ℂ)) *
        conj (1 - (qExpansion 1 f.toCuspForm).coeff l.val * (l.val : ℂ) ^ (-1 : ℂ) +
          f.dirichletLift l.val * (l.val : ℂ) ^ ((2 : ℤ) - 1) * (l.val : ℂ) ^ (-2 * (1 : ℂ))) *
        beilinsonRegulatorPairing u₁ u₂ (CuspForm.restrict hsub f.toCuspForm) := by
  let _ : NeZero l.val := ⟨l.prop.ne_zero⟩
  refine ⟨fun {s} hs ↦ f.L_eulerProduct_hasProd (by decide : (0 : ℤ) < 2) hs, ?_⟩
  have h1 := beilinsonRegulatorPairing_katoEulerFactor_at_prime M N l.val l.prop hlM hlN
    f.toEigenformAwayFromLevel hu₁ hu₂
  have heig : f.toEigenformAwayFromLevel.eigenvalue ⟨l.val, l.prop.pos⟩ hlN =
      (qExpansion 1 f.toCuspForm).coeff l.val := by
    conv_lhs =>
      rw [← f.toEigenform_toEigenformAwayFromLevel,
        f.toEigenform.toEigenformAwayFromLevel_eigenvalue ⟨l.val, l.prop.pos⟩ hlN,
        f.toEigenform_eigenvalue_eq_qExpansion_coeff ⟨l.val, l.prop.pos⟩]
    rfl
  have hχ : f.dirichletLift l.val = f.χ (ZMod.unitOfCoprime l.val hlN) :=
    f.dirichletLift_apply_of_coprime hlN
  have hconj_eul : conj (1 - (qExpansion 1 f.toCuspForm).coeff l.val * (l.val : ℂ) ^ (-1 : ℂ) +
        f.dirichletLift l.val * (l.val : ℂ) ^ ((2 : ℤ) - 1) * (l.val : ℂ) ^ (-2 * (1 : ℂ))) =
      1 - conj (f.toEigenformAwayFromLevel.eigenvalue ⟨l.val, l.prop.pos⟩ hlN) * (l.val : ℂ)⁻¹ +
        (f.toEigenformAwayFromLevel.χ (ZMod.unitOfCoprime l.val hlN) : ℂ)⁻¹ * (l.val : ℂ)⁻¹ := by
    have hl0 : (l.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.prop.ne_zero
    have hpow : (l.val : ℂ) ^ ((2 : ℤ) - 1) * (l.val : ℂ) ^ (-2 * (1 : ℂ)) = (l.val : ℂ)⁻¹ := by
      rw [show (2 : ℤ) - 1 = 1 by decide, zpow_one, show (-2 : ℂ) * 1 = ((-2 : ℤ) : ℂ) by norm_num,
        Complex.cpow_intCast, ← zpow_one_add₀ hl0]
      simp
    have hc1 : (l.val : ℂ) ^ (-1 : ℂ) = (l.val : ℂ)⁻¹ := by
      rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, _root_.zpow_neg_one]
    have hnorm : ‖(f.χ (ZMod.unitOfCoprime l.val hlN) : ℂ)‖ = 1 := by
      have h := DirichletCharacter.unit_norm_eq_one (MulChar.ofUnitHom f.χ)
        (ZMod.unitOfCoprime l.val hlN)
      rwa [MulChar.ofUnitHom_coe] at h
    have hconjχ : conj (f.χ (ZMod.unitOfCoprime l.val hlN) : ℂ) =
        (f.χ (ZMod.unitOfCoprime l.val hlN) : ℂ)⁻¹ :=
      (Complex.inv_eq_conj hnorm).symm
    rw [mul_assoc, hpow, hc1, hχ, ← heig]
    simp only [map_add, map_sub, map_one, map_mul, map_inv₀, Complex.conj_natCast, hconjχ]
  rw [hconj_eul]
  exact h1

end PeriodAndLValueBridge

/-! ### Non-degenerate concrete witnesses -/

section Witnesses

private def cuspDatumInftyGammaMN (N : ℕ) [NeZero N] :
    ((GammaMN N N).map sl2zToPSL2R).CuspDatum :=
  let D := TauCeti.cuspDatumInftyGamma N
  { cusp := D.cusp
    scaling := D.scaling
    generator := ⟨D.generator.1, Subgroup.map_mono (f := sl2zToPSL2R)
      (GammaMN_self N).ge D.generator.2⟩
    width := D.width
    width_pos := D.width_pos
    zpowers_generator := by
      have heq : (GammaMN N N).map sl2zToPSL2R =
          (_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R :=
        congrArg _ (GammaMN_self N)
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
      have h := SetLike.ext_iff.mp D.zpowers_generator ⟨x, heq ▸ hx⟩
      simpa [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff] using h
    scaling_mul_generator_mul_inv := D.scaling_mul_generator_mul_inv }

private lemma cuspDatumInftyGammaMN_scaling (N : ℕ) [NeZero N] :
    (cuspDatumInftyGammaMN N).scaling = 1 :=
  TauCeti.cuspDatumInftyGamma_scaling N

private lemma cuspDatumInftyGammaMN_width (N : ℕ) [NeZero N] :
    (cuspDatumInftyGammaMN N).width = N :=
  TauCeti.cuspDatumInftyGamma_width N

/-- Concrete level-3 / prime-2 witness verifying that the Beilinson regulator pairing vanishes
identically on the sign term `(-1)^E` of `katoNorm_step2_coprime_GammaUpper0` while
`cuspLogRegulator E (katoSiegelCup 3 3 ...)` is nonzero (`24 * log 3 ≠ 0`). -/
private theorem beilinsonRegulatorPairing_levelThree_norm_witness :
    let hc : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    have ha : ¬ ((3 : ℕ) : ℤ) ∣ 1 := by norm_num
    have hca : ¬ ((3 : ℕ) : ℤ) ∣ 5 * 1 := by norm_num
    let D := TauCeti.cuspDatumInftyGamma 3
    let E : ((GammaMN 3 3).map sl2zToPSL2R).CuspDatum :=
      { cusp := D.cusp
        scaling := D.scaling
        generator := ⟨D.generator.1, Subgroup.map_mono (f := sl2zToPSL2R)
          (GammaMN_self 3).ge D.generator.2⟩
        width := D.width
        width_pos := D.width_pos
        zpowers_generator := by
          have heq : (GammaMN 3 3).map sl2zToPSL2R =
              (_root_.CongruenceSubgroup.Gamma 3).map sl2zToPSL2R :=
            congrArg _ (GammaMN_self 3)
          ext ⟨x, hx⟩
          simp only [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
          have h := SetLike.ext_iff.mp D.zpowers_generator ⟨x, heq ▸ hx⟩
          simpa [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff] using h
        scaling_mul_generator_mul_inv := D.scaling_mul_generator_mul_inv }
    cuspLogRegulator E (katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca) = 24 * Real.log 3 ∧
      cuspLogRegulator E (katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca) ≠ 0 ∧
      ∀ f : CuspForm ((GammaMN 3 3).map (mapGL ℝ)) 2,
        beilinsonRegulatorPairing (Units.map (algebraMap ℂ
          (MeromorphicFunction
            ((GammaMN 3 3).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
          (((-1 : ℂˣ) ^ ((5 : ℤ) * (5 - 1) * ((2 : ℤ) - 1) / 2)) ^ (2 + 1)))
          (gammaMNUnitRight 3 3 hc 1 ha hca) f = 0 := by
  intro hc ha hca D E
  have hσ : E.scaling = 1 := TauCeti.cuspDatumInftyGamma_scaling 3
  have hw : E.width = 3 := TauCeti.cuspDatumInftyGamma_width 3
  have hcalc := cuspLogRegulator_katoSiegelCup_infty_eval (M := 3) (N := 3) E hσ hc hc
    (by decide) (by decide) ha hca ha hca
  have hfract53 : Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 / 3 :=
    Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 1, by norm_num⟩
  have hord_eval : -((E.width / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) *
      bernoulliFun 2 (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) -
      bernoulliFun 2 (Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))))) = 2 := by
    rw [hw, hfract53, bernoulliFun_two, bernoulliFun_two]
    norm_num
  have hsin1 : Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    simp [Real.sin_pi_div_three]
  have hsin5 : Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) =
      -(Real.sqrt 3 / 2) := by
    have h53 : Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) =
        2 * Real.pi - Real.pi / 3 := by push_cast; ring
    rw [h53, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hlog_eval : Real.log ((2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))|) ^
        ((5 : ℤ).natAbs ^ 2) /
      (2 * |Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))|)) =
      12 * Real.log 3 := by
    rw [hsin1, hsin5, abs_neg, abs_of_nonneg (by positivity)]
    have hval : 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 := by ring
    rw [hval]
    have hpos : Real.sqrt 3 ≠ 0 := by positivity
    have h25 : (5 : ℤ).natAbs ^ 2 = 25 := by decide
    rw [h25, pow_succ, mul_div_cancel_right₀ _ hpos, Real.log_pow, Real.log_sqrt (by norm_num)]
    push_cast
    ring
  have hreg : cuspLogRegulator E (katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca) =
      24 * Real.log 3 := by
    rw [hcalc, hord_eval, hlog_eval]
    ring
  have hne : cuspLogRegulator E (katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca) ≠ 0 := by
    rw [hreg]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  refine ⟨hreg, hne, fun f ↦ beilinsonRegulatorPairing_const_left _ (by simp) _ f⟩

/-- Concrete arithmetic verification of the Kato Euler-factor identity
`-l * (1 - a_l(f^*) l⁻¹ + χ^*(l) l⁻¹)` at `l = 2` and of the weight-2 `periodMap` / `L(f, 1)`
formula on `Gamma1 11`. -/
private theorem katoEulerFactor_arithmetic_and_period_witness :
    (∀ (a χ : ℂ), (-(2 : ℂ)) * (1 - a * (2 : ℂ)⁻¹ + χ * (2 : ℂ)⁻¹) = -2 + a - χ) ∧
      ∀ (f : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2),
        TauCeti.ModularSymbols.periodMap ℂ (Gamma1 11)
            (by decide : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2) f
            (TauCeti.ModularSymbols.symbol (Gamma1 11) ∞
              ((0 : ℚ) : OnePoint ℚ) (degreeZeroUnitBinaryForm ℂ)) =
          (-2 * Real.pi * Complex.I)⁻¹ *
            _root_.ModularForm.L (by decide : (0 : ℤ) < 2) f 1 := by
  refine ⟨fun a χ ↦ ?_, fun f ↦ periodMap_k2_zero_infty_eq_L ℂ 11 f⟩
  ring

private lemma log_sin_pi_div_five_pos :
    0 < Real.log
      ((2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ))|) ^ ((7 : ℤ).natAbs ^ 2) /
        (2 * |Real.sin (Real.pi * (((7 : ℤ) * 1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ))|)) := by
  let θ : ℝ := Real.pi / 5
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθpi2 : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi2⟩
  have h23 : Real.sin (3 * θ) = Real.sin (2 * θ) := by
    rw [show (3 : ℝ) * θ = Real.pi - 2 * θ by dsimp [θ]; ring, Real.sin_pi_sub]
  have hpoly : Real.sin θ * (4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1) = 0 := by
    have h3 : Real.sin (3 * θ) = Real.sin (2 * θ + θ) := by ring_nf
    rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul] at h23
    linear_combination h23
  have hquad : 4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left hsin_pos.ne'
  have hcos_lt : Real.cos θ < 5 / 6 := by
    by_contra! hge
    have hmul : 0 < (Real.cos θ - 5 / 6) * (4 * Real.cos θ + 4 / 3) + 1 / 9 := by positivity
    linarith [show (Real.cos θ - 5 / 6) * (4 * Real.cos θ + 4 / 3) + 1 / 9 =
      4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1 by ring]
  have hsq : 11 / 9 < (2 * |Real.sin θ|) ^ 2 := by
    rw [abs_of_pos hsin_pos]
    nlinarith [Real.sin_sq_add_cos_sq θ, hcos_lt]
  have hpos : 0 < 2 * |Real.sin θ| := by positivity
  have hx1 : 1 < 2 * |Real.sin θ| :=
    (sq_lt_sq₀ (by norm_num) hpos.le).mp (by linarith)
  have hx8 : 2 < (2 * |Real.sin θ|) ^ 8 := by
    have h2 : (2 * |Real.sin θ|) ^ 8 = ((2 * |Real.sin θ|) ^ 2) ^ 4 := by ring
    rw [h2]
    have hpow : (11 / 9 : ℝ) ^ 4 < ((2 * |Real.sin θ|) ^ 2) ^ 4 := by gcongr
    linarith [show (2 : ℝ) < (11 / 9 : ℝ) ^ 4 by norm_num]
  have hnum_gt : 2 < (2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ))|) ^
      ((7 : ℤ).natAbs ^ 2) := by
    have hθ_eq : Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = θ := by
      dsimp [θ]; push_cast; ring
    have hpow49 : (2 * |Real.sin θ|) ^ 8 ≤ (2 * |Real.sin θ|) ^ ((7 : ℤ).natAbs ^ 2) :=
      pow_le_pow_right₀ hx1.le (by decide)
    rw [hθ_eq]
    linarith
  have hsin7 : Real.sin (Real.pi * (((7 : ℤ) * 1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) =
      -Real.sin (2 * Real.pi / 5) := by
    rw [show Real.pi * (((7 : ℤ) * 1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) =
      2 * Real.pi / 5 + Real.pi by push_cast; ring, Real.sin_add_pi]
  have hden_pos : 0 < 2 * |Real.sin (Real.pi * (((7 : ℤ) * 1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ))| := by
    rw [hsin7, abs_neg]
    have h25 : 0 < Real.sin (2 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [abs_of_pos h25]
    positivity
  have hden_le : 2 * |Real.sin (Real.pi * (((7 : ℤ) * 1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ))| ≤ 2 := by
    have hle1 := Real.abs_sin_le_one (Real.pi * (((7 : ℤ) * 1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ))
    linarith
  exact Real.log_pos ((one_lt_div hden_pos).mpr (lt_of_le_of_lt hden_le hnum_gt))

private lemma log_sin_pi_div_seven_neg :
    Real.log
      ((2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ))|) ^ ((5 : ℤ).natAbs ^ 2) /
        (2 * |Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ))|)) < 0 := by
  have hsin_pi7_pos : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_pi7_lt : Real.sin (Real.pi / 7) < 1 / 2 := by
    have hm := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 7 < Real.pi / 6)
    rwa [Real.sin_pi_div_six] at hm
  have hnum_pos : 0 < (2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ))|) ^
      ((5 : ℤ).natAbs ^ 2) := by
    rw [show Real.pi * ((1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) = Real.pi / 7 by push_cast; ring,
      abs_of_pos hsin_pi7_pos]
    positivity
  have hnum_lt : (2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ))|) ^
      ((5 : ℤ).natAbs ^ 2) < 1 := by
    rw [show Real.pi * ((1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) = Real.pi / 7 by push_cast; ring,
      abs_of_pos hsin_pi7_pos]
    refine pow_lt_one₀ (by positivity) (by linarith) (by decide)
  have hsin57 : Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) =
      Real.sin (2 * Real.pi / 7) := by
    rw [show Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) =
      Real.pi - 2 * Real.pi / 7 by push_cast; ring, Real.sin_pi_sub]
  have hsin27_gt : 1 / 2 < Real.sin (2 * Real.pi / 7) := by
    have hm := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 6 < 2 * Real.pi / 7)
    rwa [Real.sin_pi_div_six] at hm
  have hden_gt : 1 < 2 * |Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ))| := by
    rw [hsin57, abs_of_pos (by linarith)]
    linarith
  exact Real.log_neg (div_pos hnum_pos (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))

/-- Concrete non-degenerate level-5 and level-7 witnesses verifying `-I ∉ Γ(N, N)`, even-sign
exponent cancellation for `l = 5, 11`, nonvanishing cusp log-regulators and tame symbols at `∞`,
ramified `l = 5` norm invariance (`X(5, 25) → X(5, 5)` and `X(25, 5) → X(5, 5)`), coprime
`l = 11` norm relation at `M = N = 5`, and the `l = 11` Euler-factor polynomial identity. -/
private theorem kato_levelFiveSeven_norm_and_euler_witness :
    let hc7 : IsCoprime (7 : ℤ) 6 := ⟨1, -1, by norm_num⟩
    let hc5 : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    have ha5 : ¬ (5 : ℤ) ∣ 1 := by decide
    have hca5 : ¬ (5 : ℤ) ∣ 7 * 1 := by decide
    have ha7 : ¬ (7 : ℤ) ∣ 1 := by decide
    have hca7 : ¬ (7 : ℤ) ∣ 5 * 1 := by decide
    let E5 := cuspDatumInftyGammaMN 5
    let E7 := cuspDatumInftyGammaMN 7
    (-1 : SL(2, ℤ)) ∉ GammaMN 5 5 ∧
      (-1 : SL(2, ℤ)) ∉ GammaMN 7 7 ∧
      ((-1 : ℂˣ) ^ ((7 : ℤ) * (7 - 1) * ((5 : ℤ) - 1) / 2) = 1 ∧
        (-1 : ℂˣ) ^ ((7 : ℤ) * (7 - 1) * ((11 : ℤ) - 1) / 2) = 1 ∧
        (-1 : ℂˣ) ^ ((5 : ℤ) * (5 - 1) * ((5 : ℤ) - 1) / 2) = 1 ∧
        (-1 : ℂˣ) ^ ((5 : ℤ) * (5 - 1) * ((11 : ℤ) - 1) / 2) = 1) ∧
      cuspLogRegulator E5 (katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5) ≠ 0 ∧
      Real.log ‖(PowerSeries.residueFieldOfPowerSeries
        ((TauCeti.tameSymbol (PowerSeries ℂ) (LaurentSeries ℂ)
          (Units.map (laurentQExpansion E5).toMonoidHom
            (gammaMNUnitLeft 5 5 hc7 1 ha5 hca5))
          (Units.map (laurentQExpansion E5).toMonoidHom
            (gammaMNUnitRight 5 5 hc7 1 ha5 hca5)) :
            (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
          IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ ≠ 0 ∧
      cuspLogRegulator E7 (katoSiegelCup 7 7 hc5 hc5 1 1 ha7 hca7 ha7 hca7) ≠ 0 ∧
      Real.log ‖(PowerSeries.residueFieldOfPowerSeries
        ((TauCeti.tameSymbol (PowerSeries ℂ) (LaurentSeries ℂ)
          (Units.map (laurentQExpansion E7).toMonoidHom
            (gammaMNUnitLeft 7 7 hc5 1 ha7 hca7))
          (Units.map (laurentQExpansion E7).toMonoidHom
            (gammaMNUnitRight 7 7 hc5 1 ha7 hca7)) :
            (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
          IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ ≠ 0 ∧
      meromorphicComapMilnorNorm (5 * (5 * 5))
          (gamma_mul_le_gammaMN 5 (5 * 5))
          (GammaMN_le_GammaMN_of_dvd (dvd_refl 5) (dvd_mul_left 5 5))
          (katoSiegelCup 5 (5 * 5) hc7 hc7 1 1 ha5 hca5
            (not_dvd_mul_left_of_not_dvd ha5) (not_dvd_mul_left_of_not_dvd hca5)) =
        katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5 ∧
      meromorphicComapMilnorNorm ((5 * 5) * 5)
          (gamma_mul_le_gammaMN (5 * 5) 5)
          (GammaMN_le_GammaMN_of_dvd (dvd_mul_left 5 5) (dvd_refl 5))
          (katoSiegelCup (5 * 5) 5 hc7 hc7 1 1
            (not_dvd_mul_left_of_not_dvd ha5) (not_dvd_mul_left_of_not_dvd hca5) ha5 hca5) =
        katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5 ∧
      meromorphicComapMilnorNorm (5 * (11 * 5))
          (gamma_mul_le_gammaMN 5 (11 * 5))
          (GammaMN_le_GammaMN_of_dvd (dvd_refl 5) (dvd_mul_left 5 11))
          (katoSiegelCup 5 (11 * 5) hc7 hc7 1 1 ha5 hca5
            (not_dvd_mul_left_of_not_dvd ha5) (not_dvd_mul_left_of_not_dvd hca5)) =
        katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5 -
          katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5 +
          MilnorKTheory.symbol₂ (gammaMNUnitLeft 5 5 hc7 1 ha5 hca5)
            (Units.map (algebraMap ℂ (MeromorphicFunction
              ((GammaMN 5 5).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
              ((-1 : ℂˣ) ^ ((7 : ℤ) * (7 - 1) * ((11 : ℤ) - 1) / 2))) ∧
      (∀ a χ : ℂ, (-(11 : ℂ)) * (1 - a * (11 : ℂ)⁻¹ + χ * (11 : ℂ)⁻¹) = -11 + a - χ) := by
  intro hc7 hc5 ha5 hca5 ha7 hca7 E5 E7
  have hneg5 : (-1 : SL(2, ℤ)) ∉ GammaMN 5 5 := by
    rw [neg_one_mem_GammaMN_iff]; decide
  have hneg7 : (-1 : SL(2, ℤ)) ∉ GammaMN 7 7 := by
    rw [neg_one_mem_GammaMN_iff]; decide
  have hsgn7_5 : (-1 : ℂˣ) ^ ((7 : ℤ) * (7 - 1) * ((5 : ℤ) - 1) / 2) = 1 := by
    norm_num
  have hsgn7_11 : (-1 : ℂˣ) ^ ((7 : ℤ) * (7 - 1) * ((11 : ℤ) - 1) / 2) = 1 := by
    norm_num
  have hsgn5_5 : (-1 : ℂˣ) ^ ((5 : ℤ) * (5 - 1) * ((5 : ℤ) - 1) / 2) = 1 := by
    norm_num
  have hsgn5_11 : (-1 : ℂˣ) ^ ((5 : ℤ) * (5 - 1) * ((11 : ℤ) - 1) / 2) = 1 := by
    norm_num
  have hreg5 : cuspLogRegulator E5 (katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5) ≠ 0 := by
    have hcalc := cuspLogRegulator_katoSiegelCup_infty_eval (M := 5) (N := 5) E5
      (cuspDatumInftyGammaMN_scaling 5) hc7 hc7 (by decide) (by decide) ha5 hca5 ha5 hca5
    have hfract75 : Int.fract ((((7 : ℤ) * 1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) = 2 / 5 :=
      Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 1, by norm_num⟩
    have hord5 : -((E5.width / 2) * (((7 : ℤ).natAbs ^ 2 : ℝ) *
        bernoulliFun 2 (((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) -
        bernoulliFun 2 (Int.fract ((((7 : ℤ) * 1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ))))) = -1 := by
      rw [cuspDatumInftyGammaMN_width 5, hfract75, bernoulliFun_two, bernoulliFun_two]
      norm_num
    rw [hcalc, hord5]
    linarith [log_sin_pi_div_five_pos]
  have htame5 : Real.log ‖(PowerSeries.residueFieldOfPowerSeries
      ((TauCeti.tameSymbol (PowerSeries ℂ) (LaurentSeries ℂ)
        (Units.map (laurentQExpansion E5).toMonoidHom
          (gammaMNUnitLeft 5 5 hc7 1 ha5 hca5))
        (Units.map (laurentQExpansion E5).toMonoidHom
          (gammaMNUnitRight 5 5 hc7 1 ha5 hca5)) :
          (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
        IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ ≠ 0 := by
    rw [← cuspLogRegulator_symbol₂_eq_tameSymbol, ← katoSiegelCup_def]
    exact hreg5
  have hreg7 : cuspLogRegulator E7 (katoSiegelCup 7 7 hc5 hc5 1 1 ha7 hca7 ha7 hca7) ≠ 0 := by
    have hcalc := cuspLogRegulator_katoSiegelCup_infty_eval (M := 7) (N := 7) E7
      (cuspDatumInftyGammaMN_scaling 7) hc5 hc5 (by decide) (by decide) ha7 hca7 ha7 hca7
    have hfract57 : Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) = 5 / 7 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    have hord7 : -((E7.width / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) *
        bernoulliFun 2 (((1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) -
        bernoulliFun 2 (Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ))))) = -4 := by
      rw [cuspDatumInftyGammaMN_width 7, hfract57, bernoulliFun_two, bernoulliFun_two]
      norm_num
    rw [hcalc, hord7]
    linarith [log_sin_pi_div_seven_neg]
  have htame7 : Real.log ‖(PowerSeries.residueFieldOfPowerSeries
      ((TauCeti.tameSymbol (PowerSeries ℂ) (LaurentSeries ℂ)
        (Units.map (laurentQExpansion E7).toMonoidHom
          (gammaMNUnitLeft 7 7 hc5 1 ha7 hca7))
        (Units.map (laurentQExpansion E7).toMonoidHom
          (gammaMNUnitRight 7 7 hc5 1 ha7 hca7)) :
          (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
        IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ ≠ 0 := by
    rw [← cuspLogRegulator_symbol₂_eq_tameSymbol, ← katoSiegelCup_def]
    exact hreg7
  have hramR : meromorphicComapMilnorNorm (5 * (5 * 5))
      (gamma_mul_le_gammaMN 5 (5 * 5))
      (GammaMN_le_GammaMN_of_dvd (dvd_refl 5) (dvd_mul_left 5 5))
      (katoSiegelCup 5 (5 * 5) hc7 hc7 1 1 ha5 hca5
        (not_dvd_mul_left_of_not_dvd ha5) (not_dvd_mul_left_of_not_dvd hca5)) =
      katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5 :=
    katoNorm_right_of_dvd_of_even_sign (dvd_refl 5) (by decide) hneg5 hc7 hc7 (by decide)
      (Or.inl ⟨2, by decide⟩) 1 1 (by decide) ha5 hca5 ha5 hca5
  have hramL : meromorphicComapMilnorNorm ((5 * 5) * 5)
      (gamma_mul_le_gammaMN (5 * 5) 5)
      (GammaMN_le_GammaMN_of_dvd (dvd_mul_left 5 5) (dvd_refl 5))
      (katoSiegelCup (5 * 5) 5 hc7 hc7 1 1
        (not_dvd_mul_left_of_not_dvd ha5) (not_dvd_mul_left_of_not_dvd hca5) ha5 hca5) =
      katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5 :=
    katoNorm_left_of_dvd_of_even_sign (dvd_refl 5) (by decide) hneg5 hc7 hc7 (by decide)
      (Or.inl ⟨2, by decide⟩) 1 1 (by decide) ha5 hca5 ha5 hca5
  have hcop11 : meromorphicComapMilnorNorm (5 * (11 * 5))
      (gamma_mul_le_gammaMN 5 (11 * 5))
      (GammaMN_le_GammaMN_of_dvd (dvd_refl 5) (dvd_mul_left 5 11))
      (katoSiegelCup 5 (11 * 5) hc7 hc7 1 1 ha5 hca5
        (not_dvd_mul_left_of_not_dvd ha5) (not_dvd_mul_left_of_not_dvd hca5)) =
      katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5 -
        katoSiegelCup 5 5 hc7 hc7 1 1 ha5 hca5 ha5 hca5 +
        MilnorKTheory.symbol₂ (gammaMNUnitLeft 5 5 hc7 1 ha5 hca5)
          (Units.map (algebraMap ℂ (MeromorphicFunction
            ((GammaMN 5 5).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
            ((-1 : ℂˣ) ^ ((7 : ℤ) * (7 - 1) * ((11 : ℤ) - 1) / 2))) :=
    katoNorm_right_coprime (by decide) (by decide) hneg5 hc7 hc7 (by decide) 1 1 1
      (by decide) (by decide) ha5 hca5 ha5 hca5
  refine ⟨hneg5, hneg7, ⟨hsgn7_5, hsgn7_11, hsgn5_5, hsgn5_11⟩, hreg5, htame5, hreg7, htame7,
    hramR, hramL, hcop11, fun a χ ↦ by ring⟩

end Witnesses

end PaperLib.NumberTheory.ModularForms

end
