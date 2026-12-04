/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods.CosetUnfolding

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Primitive
import TauCeti.NumberTheory.ModularForms.Newforms.Fields
import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import TauCeti.NumberTheory.ModularForms.QExpansion.Positive

/-!
# Analytic Continuation to $s = 0$ and High-Weight Critical Period Synthesis

Under standard Lean axioms, this submodule combines the Rankin–Selberg strip unfolding of
`dampedCosetIntegral` with the Hecke twisted-divisor convolution identity, analytically continues
across `dampedDom` to $s = 0$, and synthesizes nonzero parity periods $\Omega_+$, $\Omega_-$ for
weights $k \ge 4$ (`\label{sec:esk-period-synthesis}`).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 MeasureTheory
open Matrix Matrix.SpecialLinearGroup ModularForm Set
open UpperHalfPlane hiding I
open PaperLib.ModularForm
open scoped ComplexConjugate LSeries.notation MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

/-! ### 3. Analytic Continuation to $s = 0$ and Synthesis of $\Omega_+, \Omega_-$ ($k \ge 4$) -/

private lemma lseries_mul_natCast_pow {f : ℕ → ℂ} (m : ℕ) (s : ℂ) :
    LSeries (fun n ↦ f n * (n : ℂ) ^ m) s = LSeries f (s - (m : ℂ)) := by
  simp only [LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, div_eq_mul_inv, div_eq_mul_inv,
      mul_assoc, ← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_natCast (n : ℂ) m,
      ← Complex.cpow_add _ _ hnC]
    congr 2
    ring

private lemma lseriesSummable_mul_natCast_pow {f : ℕ → ℂ} (m : ℕ) {s : ℂ}
    (hs : LSeriesSummable f (s - (m : ℂ))) :
    LSeriesSummable (fun n ↦ f n * (n : ℂ) ^ m) s := by
  refine hs.congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, div_eq_mul_inv, div_eq_mul_inv,
      mul_assoc, ← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_natCast (n : ℂ) m,
      ← Complex.cpow_add _ _ hnC]
    congr 2
    ring

private theorem exists_period_of_parity {N : ℕ} [NeZero N] {k : ℕ}
    (hk4 : 4 ≤ k) (hk0 : 0 < (k : ℤ))
    (f : HeckeRing.GL2.Newform N (k : ℤ))
    {sgn : ℂ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ Ω : ℂ, Ω ≠ 0 ∧
      ∀ {j : ℕ}, 1 ≤ j → j ≤ k - 1 → (-1 : ℂ) ^ j = sgn →
        (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
            ModularForm.L hk0 f.toCuspForm (j : ℂ)) / Ω ∈
          TauCeti.CoefficientField f := by
  let K := TauCeti.CoefficientField f
  obtain ⟨q, hq_fact, ψ_q, _, hqN, hψ_prim, hψ_ne1, hψ_neg1, _, hψ_rat⟩ :=
    exists_aux_quadratic_char N hsgn
  have hq : q.Prime := hq_fact.out
  let _ : NeZero q := ⟨hq.ne_zero⟩
  set M : ℕ := q * N
  let _ : NeZero M := ⟨mul_ne_zero hq.ne_zero (NeZero.ne N)⟩
  let _ : NeZero (N * (M * M)) :=
    ⟨mul_ne_zero (NeZero.ne N) (mul_ne_zero (NeZero.ne M) (NeZero.ne M))⟩
  have hqM : q ∣ M := dvd_mul_right q N
  have hNM : N ∣ M := dvd_mul_left N q
  set χ_Fc : DirichletCharacter ℂ M := f.conj.dirichletLift.changeLevel hNM
  set φ_char : DirichletCharacter ℂ M := ψ_q.changeLevel hqM
  set ψ_H : DirichletCharacter ℂ M := χ_Fc * φ_char⁻¹
  have hφ_ne1 : φ_char ≠ 1 := fun h1 ↦
    hψ_ne1 ((DirichletCharacter.changeLevel_eq_one_iff hqM).mp h1)
  have hψ_H_ne1 : ψ_H ≠ 1 := by
    obtain ⟨u₀, hu₀⟩ := MulChar.ne_one_iff.mp hψ_ne1
    let cr := Nat.chineseRemainder hqN (u₀ : ZMod q).val 1
    have hn_q : (cr.1 : ZMod q) = (u₀ : ZMod q) :=
      ((ZMod.natCast_eq_natCast_iff cr.1 (u₀ : ZMod q).val q).mpr cr.2.1).trans
        (ZMod.natCast_zmod_val (u₀ : ZMod q))
    have hn_N : (cr.1 : ZMod N) = 1 :=
      ((ZMod.natCast_eq_natCast_iff cr.1 1 N).mpr cr.2.2).trans Nat.cast_one
    have hcop_q : cr.1.Coprime q := by
      rw [← ZMod.isUnit_iff_coprime, hn_q]
      exact u₀.isUnit
    have hcop_N : cr.1.Coprime N := by
      rw [← ZMod.isUnit_iff_coprime, hn_N]
      exact isUnit_one
    have hcop_M : cr.1.Coprime M := Nat.Coprime.mul_right hcop_q hcop_N
    have hu_M : IsUnit (cr.1 : ZMod M) := (ZMod.isUnit_iff_coprime cr.1 M).mpr hcop_M
    have hχ_z : χ_Fc (cr.1 : ZMod M) = 1 := by
      rw [DirichletCharacter.changeLevel_natCast_of_coprime hNM _ hcop_M, hn_N, map_one]
    have hφ_z : φ_char (cr.1 : ZMod M) = ψ_q (u₀ : ZMod q) := by
      rw [DirichletCharacter.changeLevel_natCast_of_coprime hqM _ hcop_M, hn_q]
    intro h1
    have hval := congrFun (congrArg DFunLike.coe h1) (cr.1 : ZMod M)
    simp only [ψ_H, MulChar.mul_apply, MulChar.one_apply hu_M, hχ_z, one_mul,
      MulChar.inv_apply_eq_inv', hφ_z] at hval
    exact hu₀ (inv_eq_one.mp hval)
  have hunit_prod : φ_char.toUnitHom * ψ_H.toUnitHom =
      f.conj.χ.comp (ZMod.unitsMap hNM) := by
    ext u
    simp only [MonoidHom.mul_apply, Units.val_mul, MulChar.coe_toUnitHom, ψ_H, MulChar.mul_apply,
      MulChar.inv_apply_eq_inv', χ_Fc, DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe,
      MonoidHom.comp_apply, HeckeRing.GL2.Newform.dirichletLift_def]
    have hφu : φ_char (u : ZMod M) ≠ 0 := by
      rw [← MulChar.coe_toUnitHom]
      exact Units.ne_zero _
    calc φ_char (u : ZMod M) * ((f.conj.χ (ZMod.unitsMap hNM u) : ℂ) * (φ_char (u : ZMod M))⁻¹)
        = (f.conj.χ (ZMod.unitsMap hNM u) : ℂ) *
            (φ_char (u : ZMod M) * (φ_char (u : ZMod M))⁻¹) := by ring
      _ = (f.conj.χ (ZMod.unitsMap hNM u) : ℂ) := by rw [mul_inv_cancel₀ hφu, mul_one]
  have hψ_q_K : ∀ b : ZMod q, ψ_q b ∈ K :=
    fun b ↦ (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ K) (hψ_rat b)
  have hψ_H_K : ∀ a : ZMod M, ψ_H a ∈ K := fun a ↦ by
    simp only [ψ_H, MulChar.mul_apply, MulChar.inv_apply_eq_inv']
    refine K.mul_mem ?_ (K.inv_mem ?_)
    · by_cases ha : IsUnit a
      · obtain ⟨u, rfl⟩ := ha
        simp only [χ_Fc, DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe,
          MonoidHom.comp_apply, MulChar.coe_toUnitHom, HeckeRing.GL2.Newform.dirichletLift_def,
          HeckeRing.GL2.Newform.χ_conj, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
        exact K.inv_mem (TauCeti.char_mem_CoefficientField f _)
      · rw [MulChar.map_nonunit _ ha]
        exact K.zero_mem
    · by_cases ha : IsUnit a
      · obtain ⟨u, rfl⟩ := ha
        simp only [φ_char, DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe,
          MonoidHom.comp_apply, MulChar.coe_toUnitHom]
        exact hψ_q_K _
      · rw [MulChar.map_nonunit _ ha]
        exact K.zero_mem
  set F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) :=
    CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM) f.conj.toCuspForm
  have hF_char : F ∈ TauCeti.cuspFormCharSpace (k : ℤ) (φ_char.toUnitHom * ψ_H.toUnitHom) := by
    rw [hunit_prod]
    exact TauCeti.CuspForm.restrict_mem_cuspFormCharSpace f.conj.χ hNM f.conj.mem_charSpace
  set g_tw := CuspForm.twist ψ_H ⟨M, by ring⟩ (dvd_mul_left (M * M) N) f.toCuspForm
  set Pf : ℂ := CuspForm.peterssonInnerCosets f.conj.toCuspForm f.conj.toCuspForm
  set I_M : ℕ := (Gamma1 M).withCenter.relIndex (Gamma0 M).withCenter
  set L_tw : ℂ := ModularForm.L hk0 g_tw ((k - 1 : ℕ) : ℂ)
  set G_sum : ℂ := _root_.gaussSum ψ_q⁻¹ ZMod.stdAddChar
  set D_arch : ℂ := (I_M : ℂ) * ((4 * Real.pi : ℝ) : ℂ) ^ (-((k - 1 : ℕ) : ℂ)) *
    Complex.Gamma ((k - 1 : ℕ) : ℂ) * L_tw
  have hG_sum_ne : G_sum ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hψ_prim.inv (ZMod.isPrimitive_stdAddChar q)
  have hPf_ne : Pf ≠ 0 :=
    mt (CuspForm.peterssonInnerCosets_self_eq_zero f.conj.toCuspForm).mp f.conj.ne_zero
  have hIM_ne : (I_M : ℂ) ≠ 0 := by
    let _ : Fintype
        ((Gamma0 M).withCenter ⧸ (Gamma1 M).withCenter.subgroupOf (Gamma0 M).withCenter) :=
      Fintype.ofFinite _
    have hpos : 0 < I_M := by
      dsimp [I_M]
      rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have h4pi_ne : ((4 * Real.pi : ℝ) : ℂ) ^ (-((k - 1 : ℕ) : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))]
    exact Complex.exp_ne_zero _
  have hGam_k1_ne : Complex.Gamma ((k - 1 : ℕ) : ℂ) ≠ 0 := by
    have hk_eq : ((k - 1 : ℕ) : ℂ) = ((k - 2 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : k - 1 = (k - 2) + 1)
    rw [hk_eq, Complex.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hL_tw_ne : L_tw ≠ 0 := L_twist_ne_zero hk4 hk0 f ψ_H
  have hD_arch_ne : D_arch ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hIM_ne h4pi_ne) hGam_k1_ne) hL_tw_ne
  set Ω : ℂ := G_sum * Pf / D_arch
  have hΩ_ne : Ω ≠ 0 := div_ne_zero (mul_ne_zero hG_sum_ne hPf_ne) hD_arch_ne
  refine ⟨Ω, hΩ_ne, ?_⟩
  intro j hj hjk hpar_j
  have hkj1 : 1 ≤ k - j := by omega
  have h1_prim : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    (DirichletCharacter.isPrimitive_def _).mpr
      (Nat.eq_one_of_dvd_one (DirichletCharacter.conductor_dvd_level _))
  have hpar_ψq : ψ_q (-1) = (-1 : ℂ) ^ j := hψ_neg1.trans hpar_j.symm
  have hpar_φ : φ_char (-1) = (-1 : ℂ) ^ j := by
    rw [DirichletCharacter.changeLevel_apply_neg_one hqM]
    exact hpar_ψq
  have hpar_H₂ : ψ_H (-1) * (1 : DirichletCharacter ℂ 1) (-1) = (-1 : ℂ) ^ (k - j) := by
    have h1_neg : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
      rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
    have hχ_neg : χ_Fc (-1) = (-1 : ℂ) ^ k := by
      rw [DirichletCharacter.changeLevel_apply_neg_one hNM]
      exact newform_dirichletLift_neg_one f.conj
    rw [h1_neg, mul_one]
    simp only [ψ_H, MulChar.mul_apply, MulChar.inv_apply_eq_inv', hχ_neg, hpar_φ]
    have hkj_add : k = (k - j) + j := by omega
    conv_lhs => rw [hkj_add, pow_add, mul_inv_cancel_right₀ (pow_ne_zero j (by norm_num))]
  have h1M_dvd : 1 * (M * 1) ∣ M := by simp
  set H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ) :=
    normEisensteinRaise ψ_H (1 : DirichletCharacter ℂ 1) 1 h1M_dvd (k - j) hkj1
  have hH₂_char : H₂ ∈ TauCeti.modFormCharSpace ((k - j : ℕ) : ℤ) ψ_H.toUnitHom := by
    have hm := normEisensteinRaise_mem_charSpace ψ_H (1 : DirichletCharacter ℂ 1) 1
      (k - j) hkj1 h1M_dvd
    have hch : (ψ_H.changeLevel
        ((dvd_mul_right M 1).trans ((dvd_mul_left (M * 1) 1).trans h1M_dvd)) *
      (1 : DirichletCharacter ℂ 1).changeLevel
        ((dvd_mul_left 1 M).trans ((dvd_mul_left (M * 1) 1).trans h1M_dvd))).toUnitHom =
      ψ_H.toUnitHom := by
      rw [DirichletCharacter.changeLevel_self, DirichletCharacter.changeLevel_one, mul_one]
    rwa [hch] at hm
  have h1_K : ∀ b : ZMod 1, (1 : DirichletCharacter ℂ 1) b ∈ K := fun b ↦ by
    rw [Subsingleton.elim b 1, map_one]
    exact K.one_mem
  have hH₂_coeff_K : ∀ n : ℕ, (qExpansion 1 H₂).coeff n ∈ K :=
    normEisensteinRaise_coeff_mem_field K ψ_H (1 : DirichletCharacter ℂ 1) 1 (k - j) hkj1
      h1M_dvd (Or.inl hψ_H_ne1) hpar_H₂ h1_prim hψ_H_K h1_K
  set W₀ := TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ_char
  let lhsFn : ℂ → ℂ := fun s ↦ dampedCosetIntegral F W₀ j H₂ s
  let rhsFn : ℂ → ℂ := fun s ↦
    2 * (I_M : ℂ) * ((4 * Real.pi : ℝ) : ℂ) ^ (-(((k - 1 : ℕ) : ℂ) + s)) *
      Complex.Gamma (((k - 1 : ℕ) : ℂ) + s) *
      ModularForm.L hk0 g_tw (((k - 1 : ℕ) : ℂ) + s) *
      ModularForm.L hk0 f.toCuspForm ((j : ℂ) + s)
  have hlhs_diff : DifferentiableOn ℂ lhsFn dampedDom :=
    differentiableOn_dampedCosetIntegral F W₀ j hj H₂
  have hrhs_diff : DifferentiableOn ℂ rhsFn dampedDom := by
    intro s hs
    have hs_re : -1 / 5 < s.re := hs
    have hk4_r : (4 : ℝ) ≤ k := mod_cast hk4
    have hlin1 : DifferentiableAt ℂ (fun z : ℂ ↦ ((k - 1 : ℕ) : ℂ) + z) s :=
      (differentiableAt_const _).add differentiableAt_id
    have hlin2 : DifferentiableAt ℂ (fun z : ℂ ↦ (j : ℂ) + z) s :=
      (differentiableAt_const _).add differentiableAt_id
    have hcpow_d : DifferentiableAt ℂ
        (fun z : ℂ ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (-(((k - 1 : ℕ) : ℂ) + z))) s :=
      (hlin1.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity))))
    have hgam_d : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (((k - 1 : ℕ) : ℂ) + z)) s := by
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp s hlin1
      have hre_eq := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re] at hre_eq
      have hk1_r : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have hL1_d : DifferentiableAt ℂ
        (fun z : ℂ ↦ ModularForm.L hk0 g_tw (((k - 1 : ℕ) : ℂ) + z)) s :=
      (CuspForm.differentiable_L hk0 g_tw (((k - 1 : ℕ) : ℂ) + s)).comp s hlin1
    have hL2_d : DifferentiableAt ℂ
        (fun z : ℂ ↦ ModularForm.L hk0 f.toCuspForm ((j : ℂ) + z)) s :=
      (CuspForm.differentiable_L hk0 f.toCuspForm ((j : ℂ) + s)).comp s hlin2
    exact (((((differentiableAt_const _).mul hcpow_d).mul hgam_d).mul hL1_d).mul hL2_d)
      |>.differentiableWithinAt
  have hreal_eq : ∀ {σ : ℝ}, 2 * (k : ℝ) + 2 < σ → lhsFn (σ : ℂ) = rhsFn (σ : ℂ) := by
    intro σ hσ
    dsimp only [lhsFn, rhsFn]
    rw [dampedCosetIntegral_real_unfold (by omega : 1 ≤ k) hj hjk F φ_char hφ_ne1 hpar_φ
      ψ_H H₂ hF_char hH₂_char hσ]
    set s' : ℂ := ((k - 1 : ℕ) : ℂ) + (σ : ℂ)
    set e : ℕ := k - j - 1
    let a : ℕ → ℂ := fun n ↦ (qExpansion 1 f.toCuspForm).coeff n
    let etaF : ℕ → ℂ := fun d ↦ f.dirichletLift d * (d : ℂ) ^ (k - 1)
    have hF_qexp_conj : ∀ n : ℕ, conj ((qExpansion 1 F).coeff n) = a n := fun n ↦ by
      have hΓN := TauCeti.one_mem_strictPeriods_Gamma1_map N
      have h1 : F = TauCeti.CuspForm.levelRaise 1
          (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (by rw [one_mul]; exact hNM))
          f.conj.toCuspForm := (CuspForm.levelRaise_one _ _).symm
      rw [h1, TauCeti.CuspForm.qExpansion_levelRaise_coeff hΓN, ite_eq_left (one_dvd n),
        Nat.div_one, HeckeRing.GL2.Newform.qExpansion_conj, PowerSeries.coeff_map,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hH₂_pos : ∀ {n : ℕ}, n ≠ 0 →
        (qExpansion 1 H₂).coeff n =
          DirichletCharacter.twistedDivisorSum e ψ_H (1 : DirichletCharacter ℂ 1) n := by
      intro n hn
      rw [normEisensteinRaise_coeff_pos ψ_H (1 : DirichletCharacter ℂ 1) 1 (k - j) hkj1
        h1M_dvd (Or.inl hψ_H_ne1) hpar_H₂ h1_prim hn, ite_eq_left (one_dvd n), Nat.div_one]
    have hs'_re_gt : (((k : ℤ) : ℝ) + 1) / 2 < s'.re := by
      simp only [s', Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Int.cast_natCast]
      linarith
    have hs_sub_eq : s' - (e : ℂ) = (j : ℂ) + (σ : ℂ) := by
      simp only [s', e]
      have hnat : (k - 1 : ℕ) = (k - j - 1) + j := by omega
      rw [hnat]
      push_cast
      ring
    have hjs_re_gt : (((k : ℤ) : ℝ) + 1) / 2 < ((j : ℂ) + (σ : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Int.cast_natCast]
      linarith
    have hgtw_coeff : (fun n : ℕ ↦ (qExpansion 1 g_tw).coeff n) = a * ↗ψ_H := by
      ext n
      rw [CuspForm.qExpansion_twist_coeff, Pi.mul_apply, mul_comm]
    have hsum1 : LSeriesSummable (a * ↗ψ_H) s' := by
      have hs := CuspForm.LSeriesSummable_qExpansion_coeff g_tw hs'_re_gt
      rwa [strictWidthInfty_Gamma1, hgtw_coeff] at hs
    have ha1_eq : a * ↗(1 : DirichletCharacter ℂ 1) = a := by
      ext n
      simp only [Pi.mul_apply]
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one, mul_one]
    have hsum2 : LSeriesSummable (a * ↗(1 : DirichletCharacter ℂ 1)) (s' - (e : ℂ)) := by
      rw [ha1_eq, hs_sub_eq]
      have hs := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hjs_re_gt
      rwa [strictWidthInfty_Gamma1] at hs
    have heta_char_eq : ∀ {n : ℕ}, n ≠ 0 →
        (etaF * ↗ψ_H * ↗(1 : DirichletCharacter ℂ 1)) n =
          φ_char⁻¹ n * (n : ℂ) ^ (k - 1) := by
      intro n _
      simp only [Pi.mul_apply, etaF]
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one, mul_one]
      by_cases hu : IsUnit (n : ZMod M)
      · have hcop_M : n.Coprime M := (ZMod.isUnit_iff_coprime n M).mp hu
        have hcop_N : n.Coprime N := hcop_M.coprime_dvd_right hNM
        have hχ_Fc_n : χ_Fc n = (f.dirichletLift n)⁻¹ := by
          rw [DirichletCharacter.changeLevel_natCast_of_coprime hNM _ hcop_M,
            f.conj.dirichletLift_def, f.dirichletLift_apply_of_coprime hcop_N]
          have huN : IsUnit (n : ZMod N) := (ZMod.isUnit_iff_coprime n N).mpr hcop_N
          rw [← huN.unit_spec, MulChar.ofUnitHom_coe, HeckeRing.GL2.Newform.χ_conj,
            MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
          have hunit_eq : huN.unit = ZMod.unitOfCoprime n hcop_N := by
            ext
            simp [ZMod.coe_unitOfCoprime]
          rw [hunit_eq]
        have hf_ne : f.dirichletLift n ≠ 0 := by
          rw [f.dirichletLift_apply_of_coprime hcop_N]
          exact Units.ne_zero _
        simp only [ψ_H, MulChar.mul_apply, hχ_Fc_n]
        calc f.dirichletLift n * (n : ℂ) ^ (k - 1) * ((f.dirichletLift n)⁻¹ * φ_char⁻¹ n)
            = (f.dirichletLift n * (f.dirichletLift n)⁻¹) * (φ_char⁻¹ n * (n : ℂ) ^ (k - 1)) := by
                ring
          _ = φ_char⁻¹ n * (n : ℂ) ^ (k - 1) := by rw [mul_inv_cancel₀ hf_ne, one_mul]
      · simp only [ψ_H, MulChar.mul_apply, MulChar.map_nonunit φ_char⁻¹ hu, mul_zero, zero_mul]
    have h2s_sub : (2 * s' - (e : ℂ)) - ((k - 1 : ℕ) : ℂ) = (j : ℂ) + 2 * (σ : ℂ) := by
      simp only [s', e]
      have hnat : 2 * (k - 1) = (k - j - 1) + (k - 1) + j := by omega
      have hcast : (2 : ℂ) * ((k - 1 : ℕ) : ℂ) =
          ((k - j - 1 : ℕ) : ℂ) + ((k - 1 : ℕ) : ℂ) + (j : ℂ) := by exact_mod_cast hnat
      linear_combination hcast
    have hsum_φ : LSeriesSummable ↗(φ_char⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) := by
      refine DirichletCharacter.LSeriesSummable_of_one_lt_re φ_char⁻¹ ?_
      simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
      have hj1 : (1 : ℝ) ≤ j := mod_cast hj
      linarith
    have hsum_eta : LSeriesSummable (etaF * ↗ψ_H * ↗(1 : DirichletCharacter ℂ 1))
        (2 * s' - (e : ℂ)) := by
      refine (LSeriesSummable_congr (2 * s' - (e : ℂ)) fun {n} hn ↦ (heta_char_eq hn).symm).mp ?_
      refine lseriesSummable_mul_natCast_pow (k - 1) ?_
      rwa [h2s_sub]
    have hFH_congr : ∀ {n : ℕ}, n ≠ 0 →
        conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n =
          a n * DirichletCharacter.twistedDivisorSum e ψ_H (1 : DirichletCharacter ℂ 1) n :=
      fun {n} hn ↦ by rw [hF_qexp_conj n, hH₂_pos hn]
    have hsum_div : LSeriesSummable
        (fun n ↦ a n * DirichletCharacter.twistedDivisorSum e ψ_H (1 : DirichletCharacter ℂ 1) n)
        s' := by
      refine (LSeriesSummable_congr s' fun {n} hn ↦ hFH_congr hn).mp ?_
      have hsumF_s : LSeriesSummable (fun n ↦ (qExpansion 1 F).coeff n)
          (((k : ℝ) + 1 : ℝ) : ℂ) := by
        have hc := CuspForm.LSeriesSummable_qExpansion_coeff F (s := (((k : ℝ) + 1 : ℝ) : ℂ))
          (by
            simp only [Int.cast_natCast, Complex.ofReal_add, Complex.ofReal_natCast,
              Complex.ofReal_one, Complex.add_re, Complex.natCast_re, Complex.one_re,
              half_lt_self_iff]
            positivity)
        rwa [strictWidthInfty_Gamma1] at hc
      have hsumH_s : LSeriesSummable (fun n ↦ (qExpansion 1 H₂).coeff n)
          ((((k - j : ℕ) : ℝ) + 2 : ℝ) : ℂ) := by
        have habs := ModularForm.abscissaOfAbsConv_qExpansion_coeff_le H₂
        rw [strictWidthInfty_Gamma1] at habs
        refine LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs.trans_lt ?_)
        exact_mod_cast (by simp : (((k - j : ℕ) : ℤ) : ℝ) + 1 < ((k - j : ℕ) : ℝ) + 2)
      set CF : ℝ := tsum (fun m ↦ ‖LSeries.term (fun r ↦ (qExpansion 1 F).coeff r)
        (((k : ℝ) + 1 : ℝ) : ℂ) m‖)
      have hF_bd : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 F).coeff n‖ * (n : ℝ) ^ (-((k : ℝ) + 1)) ≤
          CF := fun n hn ↦ by
        have ht : ‖(qExpansion 1 F).coeff n‖ * (n : ℝ) ^ (-((k : ℝ) + 1)) =
            ‖LSeries.term (fun r ↦ (qExpansion 1 F).coeff r) (((k : ℝ) + 1 : ℝ) : ℂ) n‖ := by
          rw [LSeries.norm_term_eq]
          simp only [hn, ↓reduceIte, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
            div_eq_mul_inv]
        rw [ht]
        exact Summable.le_tsum hsumF_s.norm n fun _ _ ↦ norm_nonneg _
      refine Summable.of_norm ((hsumH_s.norm.mul_left CF).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
        simp only [hn, ↓reduceIte, norm_mul, RCLike.norm_conj, Complex.ofReal_re]
        have hn1 : (1 : ℝ) ≤ n := mod_cast Nat.pos_of_ne_zero hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hF_le : ‖(qExpansion 1 F).coeff n‖ ≤ CF * (n : ℝ) ^ ((k : ℝ) + 1) := by
          have h := mul_le_mul_of_nonneg_right (hF_bd n hn)
            (Real.rpow_nonneg hn_pos.le ((k : ℝ) + 1))
          rwa [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h
        have hexp_le : ((k : ℝ) + 1) + (-s'.re) ≤ -(((k - j : ℕ) : ℝ) + 2) := by
          simp only [s', Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
          have hkj : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : j ≤ k)]
            linarith [show (1 : ℝ) ≤ j from mod_cast hj]
          linarith
        rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
        calc ‖(qExpansion 1 F).coeff n‖ * ‖(qExpansion 1 H₂).coeff n‖ * (n : ℝ) ^ (-s'.re)
            ≤ (CF * (n : ℝ) ^ ((k : ℝ) + 1)) * ‖(qExpansion 1 H₂).coeff n‖ * (n : ℝ) ^ (-s'.re) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hF_le (norm_nonneg _)) (by positivity)
          _ = CF * ‖(qExpansion 1 H₂).coeff n‖ *
                ((n : ℝ) ^ ((k : ℝ) + 1) * (n : ℝ) ^ (-s'.re)) := by ring
          _ = CF * ‖(qExpansion 1 H₂).coeff n‖ * ((n : ℝ) ^ (((k : ℝ) + 1) + (-s'.re))) := by
              rw [← Real.rpow_add hn_pos ((k : ℝ) + 1) (-s'.re)]
          _ ≤ CF * ‖(qExpansion 1 H₂).coeff n‖ * ((n : ℝ) ^ (-(((k - j : ℕ) : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le)
                (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _))
          _ = CF * (‖(qExpansion 1 H₂).coeff n‖ / (n : ℝ) ^ (((k - j : ℕ) : ℝ) + 2)) := by
              rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_assoc]
    have hconv := BeilinsonZeta.rankinEisensteinConv_hecke_twistedDivisorSum e
      ψ_H (1 : DirichletCharacter ℂ 1) (newform_coeff_mul_eq_sum_gcd (by omega : 1 ≤ k) f)
      hsum1 hsum2 hsum_eta hsum_div
    have hlhs_eta : LSeries (etaF * ↗ψ_H * ↗(1 : DirichletCharacter ℂ 1)) (2 * s' - (e : ℂ)) =
        LSeries ↗(φ_char⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) := by
      rw [LSeries_congr (fun {n} hn ↦ heta_char_eq hn) (2 * s' - (e : ℂ)),
        lseries_mul_natCast_pow (k - 1), h2s_sub]
    have hlhs_div : LSeries (fun n ↦ conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n)
        s' = LSeries
          (fun n ↦ a n * DirichletCharacter.twistedDivisorSum e ψ_H (1 : DirichletCharacter ℂ 1) n)
          s' :=
      LSeries_congr (fun {n} hn ↦ hFH_congr hn) s'
    have hrhs_1 : LSeries (a * ↗ψ_H) s' = ModularForm.L hk0 g_tw s' := by
      rw [← hgtw_coeff, ← cuspForm_L_eq_LSeries_of_lt_re hk0 g_tw hs'_re_gt]
    have hrhs_2 : LSeries (a * ↗(1 : DirichletCharacter ℂ 1)) (s' - (e : ℂ)) =
        ModularForm.L hk0 f.toCuspForm ((j : ℂ) + (σ : ℂ)) := by
      rw [ha1_eq, hs_sub_eq, ← cuspForm_L_eq_LSeries_of_lt_re hk0 f.toCuspForm hjs_re_gt]
    rw [hlhs_eta, ← hlhs_div, hrhs_1, hrhs_2] at hconv
    calc 2 * (I_M : ℂ) * LSeries ↗(φ_char⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) *
          ((4 * Real.pi : ℝ) : ℂ) ^ (-s') * Complex.Gamma s' *
          LSeries (fun n ↦ conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n) s'
        = 2 * (I_M : ℂ) * ((4 * Real.pi : ℝ) : ℂ) ^ (-s') * Complex.Gamma s' *
            (LSeries ↗(φ_char⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) * LSeries
              (fun n ↦ conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n) s') := by
          ring
      _ = 2 * (I_M : ℂ) * ((4 * Real.pi : ℝ) : ℂ) ^ (-s') * Complex.Gamma s' *
            ModularForm.L hk0 g_tw s' *
            ModularForm.L hk0 f.toCuspForm ((j : ℂ) + (σ : ℂ)) := by
          rw [hconv]
          ring
  have hconv_dom : Convex ℝ dampedDom := by
    intro x hx y hy a b ha hb hab
    simp only [mem_dampedDom_iff, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have hax : a * (-1 / 5 : ℝ) < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
      have hby : b * (-1 / 5 : ℝ) ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have hz₀_mem : ((2 * k + 3 : ℕ) : ℂ) ∈ dampedDom := by
    simp only [mem_dampedDom_iff, Complex.natCast_re]
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] ((2 * k + 3 : ℕ) : ℂ), lhsFn z = rhsFn z := by
    let uSeq : ℕ → ℝ := fun m ↦ (2 * (k : ℝ) + 3) + ((m : ℝ) + 1)⁻¹
    have htend : Tendsto (fun m : ℕ ↦ (uSeq m : ℂ)) atTop (𝓝 ((2 * k + 3 : ℕ) : ℂ)) := by
      have hreal : Tendsto uSeq atTop (𝓝 ((2 * k + 3 : ℕ) : ℝ)) := by
        have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hcast : (((2 * k + 3 : ℕ) : ℝ)) = (2 * (k : ℝ) + 3) + 0 := by
          push_cast
          ring
        rw [hcast]
        exact tendsto_const_nhds.add h0
      exact (Complex.ofReal_natCast (2 * k + 3)) ▸
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
    have hne_z₀ : ∀ m : ℕ, (uSeq m : ℂ) ≠ ((2 * k + 3 : ℕ) : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Complex.natCast_re, uSeq] at hre
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      have hcast : (((2 * k + 3 : ℕ) : ℝ)) = 2 * (k : ℝ) + 3 := by push_cast; ring
      linarith
    have htend_nhds : Tendsto (fun m : ℕ ↦ (uSeq m : ℂ)) atTop
        (𝓝[≠] ((2 * k + 3 : ℕ) : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall hne_z₀⟩
    refine htend_nhds.frequently (Frequently.of_forall fun m ↦ hreal_eq ?_)
    dsimp [uSeq]
    have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    linarith
  have heq_zero : lhsFn 0 = rhsFn 0 :=
    (hlhs_diff.analyticOnNhd isOpen_dampedDom).eqOn_of_preconnected_of_frequently_eq
      (hrhs_diff.analyticOnNhd isOpen_dampedDom) hconv_dom.isPreconnected hz₀_mem hfreq
      (by simp [mem_dampedDom_iff]; norm_num)
  have hlhs0 : lhsFn 0 =
      (2 * (-2 * Real.pi * Complex.I) ^ j / (Complex.Gamma (j : ℂ) * (q : ℂ) ^ j) * G_sum) *
        peterssonCuspMod F
          (((algImprimitiveEisenstein ψ_q hqM j hj).mul H₂).mcast (by omega) rfl) := by
    dsimp only [lhsFn]
    rw [dampedCosetIntegral_zero F φ_char j hj hjk H₂]
    set c_E : ℂ := 2 * (-2 * Real.pi * Complex.I) ^ j /
      (((j - 1).factorial : ℂ) * (q : ℂ) ^ j) * G_sum
    have hraw : rawCharEisenstein φ_char j hj = c_E • algImprimitiveEisenstein ψ_q hqM j hj :=
      rawCharEisenstein_eq_smul_algImprimitive ψ_q hqM hψ_prim hψ_ne1 j hj hpar_ψq
    have hmcast_smul : (((c_E • algImprimitiveEisenstein ψ_q hqM j hj).mul H₂).mcast
        (by omega : (j : ℤ) + ((k - j : ℕ) : ℤ) = k) rfl) =
        c_E • (((algImprimitiveEisenstein ψ_q hqM j hj).mul H₂).mcast (by omega) rfl) := by
      ext τ
      simp [mul_assoc]
    have hgam_j : ((j - 1).factorial : ℂ) = Complex.Gamma (j : ℂ) := by
      have hj_eq : (j : ℂ) = ((j - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (by omega : j = (j - 1) + 1)
      rw [hj_eq, Complex.Gamma_nat_eq_factorial]
    rw [hraw, hmcast_smul, peterssonCuspMod_smul_right]
    dsimp only [c_E]
    rw [hgam_j]
  have hrhs0 : rhsFn 0 = 2 * D_arch * ModularForm.L hk0 f.toCuspForm (j : ℂ) := by
    dsimp only [rhsFn, D_arch, L_tw]
    simp only [add_zero]
    ring
  set G_alg : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) :=
    ((algImprimitiveEisenstein ψ_q hqM j hj).mul H₂).mcast (by omega) rfl
  have hG_alg_char : G_alg ∈ TauCeti.modFormCharSpace (k : ℤ)
      (f.conj.χ.comp (ZMod.unitsMap hNM)) := by
    have hE1_char := algImprimitiveEisenstein_mem_charSpace ψ_q hqM j hj
    have hprod_char := modFormCharSpace_mul hE1_char hH₂_char
    rw [hunit_prod] at hprod_char
    have hk_eq : (j : ℤ) + ((k - j : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [TauCeti.mem_modFormCharSpace_iff_nebentypus] at hprod_char ⊢
    intro g
    have hg := hprod_char g
    ext τ
    have hpt := congrFun hg τ
    simpa only [G_alg, ModularForm.SL_slash_apply, ModularForm.coe_mcast, hk_eq] using hpt
  have hG_alg_coeff : ∀ m : ℕ, (qExpansion 1 G_alg).coeff m ∈ K := by
    intro m
    have hcoe : (⇑G_alg : ℍ → ℂ) = ⇑((algImprimitiveEisenstein ψ_q hqM j hj).mul H₂) := rfl
    rw [show (qExpansion 1 G_alg).coeff m =
        (qExpansion 1 ((algImprimitiveEisenstein ψ_q hqM j hj).mul H₂)).coeff m from
      congrArg (fun u : ℍ → ℂ ↦ (qExpansion 1 u).coeff m) hcoe]
    exact qExpansion_mul_coeff_mem_field K (algImprimitiveEisenstein ψ_q hqM j hj) H₂
      (algImprimitiveEisenstein_coeff_mem_field K ψ_q hqM hψ_prim hψ_ne1 j hj hpar_ψq hψ_q_K)
      hH₂_coeff_K m
  set α_j : ℂ := peterssonCuspMod F G_alg / Pf
  have hα_mem : α_j ∈ K :=
    peterssonCuspMod_div_self_mem_coefficientField hq hqN hk4 f hG_alg_char hG_alg_coeff
  have hpet_eq : peterssonCuspMod F G_alg = α_j * Pf := div_mul_cancel₀ _ hPf_ne |>.symm
  rw [hlhs0, hrhs0, hpet_eq] at heq_zero
  have hgam_j_ne : Complex.Gamma (j : ℂ) ≠ 0 := by
    have hj_eq : (j : ℂ) = ((j - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (by omega : j = (j - 1) + 1)
    rw [hj_eq, Complex.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pi_ne : (-2 * Real.pi * Complex.I) ^ j ≠ 0 :=
    pow_ne_zero j (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hq_pow_ne : (q : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hratio_eq :
      (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
          ModularForm.L hk0 f.toCuspForm (j : ℂ)) / Ω =
        α_j / (q : ℂ) ^ j := by
    dsimp only [Ω]
    have hlin : 2 * D_arch * ModularForm.L hk0 f.toCuspForm (j : ℂ) *
        (Complex.Gamma (j : ℂ) * (q : ℂ) ^ j) =
        2 * (-2 * Real.pi * Complex.I) ^ j * G_sum * (α_j * Pf) := by
      have h := congrArg (· * (Complex.Gamma (j : ℂ) * (q : ℂ) ^ j)) heq_zero.symm
      rwa [show (2 * (-2 * Real.pi * Complex.I) ^ j / (Complex.Gamma (j : ℂ) * (q : ℂ) ^ j) *
            G_sum) * (α_j * Pf) * (Complex.Gamma (j : ℂ) * (q : ℂ) ^ j) =
          (2 * (-2 * Real.pi * Complex.I) ^ j / (Complex.Gamma (j : ℂ) * (q : ℂ) ^ j) *
            (Complex.Gamma (j : ℂ) * (q : ℂ) ^ j)) * G_sum * (α_j * Pf) by ring,
        div_mul_cancel₀ _ (mul_ne_zero hgam_j_ne hq_pow_ne)] at h
    apply eq_of_sub_eq_zero
    field_simp [h2pi_ne, hG_sum_ne, hPf_ne, hD_arch_ne, hq_pow_ne]
    linear_combination (1 / (2 : ℂ)) * hlin
  rw [hratio_eq]
  exact K.div_mem hα_mem (K.pow_mem (K.natCast_mem q) j)

/-- Existence of nonzero periods $\Omega_+, \Omega_- \in \mathbb{C}$ rationalizing all critical
$L$-values of a weight-$k$ newform for $k \ge 4$. -/
theorem exists_periods_of_four_le {N : ℕ} [NeZero N] {k : ℕ}
    (hk4 : 4 ≤ k) (hk0 : 0 < (k : ℤ))
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ∃ Ω_plus Ω_minus : ℂ,
      Ω_plus ≠ 0 ∧ Ω_minus ≠ 0 ∧
      ∀ {j : ℕ}, 1 ≤ j → j ≤ k - 1 →
        (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
            ModularForm.L hk0 f.toCuspForm (j : ℂ)) /
          (if Even j then Ω_plus else Ω_minus) ∈ TauCeti.CoefficientField f := by
  obtain ⟨Ω_plus, hΩ_plus_ne, hΩ_plus⟩ := exists_period_of_parity hk4 hk0 f (Or.inl rfl)
  obtain ⟨Ω_minus, hΩ_minus_ne, hΩ_minus⟩ := exists_period_of_parity hk4 hk0 f (Or.inr rfl)
  refine ⟨Ω_plus, Ω_minus, hΩ_plus_ne, hΩ_minus_ne, ?_⟩
  intro j hj hjk
  by_cases hev : Even j
  · rw [ite_eq_left hev]
    exact hΩ_plus hj hjk (hev.neg_one_pow)
  · rw [ite_eq_right hev]
    have hodd : Odd j := Nat.not_even_iff_odd.mp hev
    exact hΩ_minus hj hjk (hodd.neg_one_pow)

end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
