/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods.RankinUnfolding

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Coset–Ray Bijection and Strip Unfolding of Damped Coset Integrals

Under standard Lean axioms, this submodule bijects coprime $\Gamma_0(M)$-shifted lattice vectors
with signed rays over $\Gamma_\infty \backslash \Gamma_0(M)$ and unfolds `dampedCosetIntegral` for
$\sigma > 2 k + 2$ into the relative index $[\Gamma_0(M)^{\pm} : \Gamma_1(M)^{\pm}]$, the auxiliary
Dirichlet series $L(\varphi^{-1}, j + 2\sigma)$, and the Mellin–Dirichlet convolution series
(`\label{sec:esk-coset-unfolding}`).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 MeasureTheory
open Matrix Matrix.SpecialLinearGroup ModularForm Set
open UpperHalfPlane hiding I
open scoped ComplexConjugate ENNReal LSeries.notation Manifold MatrixGroups ModularForm NNReal
  Pointwise Real Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

/-! ### 1. Coset–Ray Parametrization of $\Gamma_0(M)$-Shifted Lattice Sums -/

private lemma sl2_neg_mul (A B : SL(2, ℤ)) : (-A) * B = -(A * B) :=
  Subtype.ext (Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma sl2_mul_neg (A B : SL(2, ℤ)) : A * (-B) = -(A * B) :=
  Subtype.ext (Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma sl2_neg_inv (A : SL(2, ℤ)) : (-A)⁻¹ = -A⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [sl2_neg_mul, sl2_mul_neg, neg_neg, mul_inv_cancel])

private lemma pslMk_neg (A : SL(2, ℤ)) :
    (QuotientGroup.mk (-A) : PSL(2, ℤ)) = QuotientGroup.mk A :=
  QuotientGroup.eq.mpr (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr
    (Or.inr (by rw [sl2_neg_inv, sl2_neg_mul, inv_mul_cancel])))

private lemma sl2_mul_entry (A B : SL(2, ℤ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change ((A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private def G0Proj (M : ℕ) : Subgroup PSL(2, ℤ) :=
  (Gamma0 M).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

private def mkG0Proj {M : ℕ} (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) : G0Proj M :=
  ⟨QuotientGroup.mk γ, Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩⟩

private def T_G0Proj (M : ℕ) : G0Proj M :=
  mkG0Proj ModularGroup.T (by simp [Gamma0_mem, ModularGroup.coe_T])

private def HInftyProj (M : ℕ) : Subgroup (G0Proj M) :=
  Subgroup.zpowers (T_G0Proj M)

private lemma T_G0Proj_zpow_smul (M : ℕ) (n : ℤ) (w : ℍ) :
    ((((T_G0Proj M) ^ n : G0Proj M) : PSL(2, ℤ)) • w) = (n : ℝ) +ᵥ w := by
  have hcoe : (((T_G0Proj M) ^ n : G0Proj M) : PSL(2, ℤ)) =
      (QuotientGroup.mk (ModularGroup.T ^ n) : PSL(2, ℤ)) := by
    rw [Subgroup.coe_zpow, T_G0Proj, mkG0Proj, ← QuotientGroup.mk_zpow]
  rw [hcoe, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
    TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]

private lemma isFundamentalDomain_openUnitStrip (M : ℕ) :
    IsFundamentalDomain (HInftyProj M) openUnitStrip (volume : Measure ℍ) := by
  refine ⟨measurableSet_openUnitStrip.nullMeasurableSet, ?_, ?_⟩
  · have hnull : (volume : Measure ℍ) (⋃ m : ℤ, {w : ℍ | w.re = (m : ℝ)}) = 0 :=
      measure_iUnion_null fun m ↦ TauCeti.UpperHalfPlane.volume_setOf_re_eq (m : ℝ)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
    let n : ℤ := -Int.floor w.re
    refine ⟨⟨(T_G0Proj M) ^ n, Subgroup.zpow_mem_zpowers _ n⟩, ?_⟩
    change (((T_G0Proj M) ^ n : G0Proj M) : PSL(2, ℤ)) • w ∈ openUnitStrip
    rw [T_G0Proj_zpow_smul]
    have hlo : (Int.floor w.re : ℝ) < w.re := lt_of_le_of_ne (Int.floor_le w.re)
      (fun heq ↦ hw (Set.mem_iUnion.mpr ⟨Int.floor w.re, heq.symm⟩))
    have hhi : w.re < (Int.floor w.re : ℝ) + 1 := Int.lt_floor_add_one w.re
    simp only [mem_openUnitStrip_iff, UpperHalfPlane.vadd_re, n, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  · intro g₁ g₂ hne
    obtain ⟨n₁, hn₁⟩ := Subgroup.mem_zpowers_iff.mp g₁.2
    obtain ⟨n₂, hn₂⟩ := Subgroup.mem_zpowers_iff.mp g₂.2
    have hnne : n₁ ≠ n₂ := fun h ↦ hne (Subtype.ext (by rw [← hn₁, ← hn₂, h]))
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
    obtain ⟨w₁, ⟨hw₁0, hw₁1⟩, rfl⟩ := hz₁
    obtain ⟨w₂, ⟨hw₂0, hw₂1⟩, heq⟩ := hz₂
    change (((g₂ : G0Proj M) : PSL(2, ℤ)) • w₂) = (((g₁ : G0Proj M) : PSL(2, ℤ)) • w₁) at heq
    rw [← hn₂, T_G0Proj_zpow_smul, ← hn₁, T_G0Proj_zpow_smul] at heq
    have hre := congrArg UpperHalfPlane.re heq
    simp only [UpperHalfPlane.vadd_re] at hre
    have hdiff : |(n₁ : ℝ) - (n₂ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hint : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| :=
      mod_cast Int.one_le_abs (sub_ne_zero.mpr hnne)
    linarith

private def gamma0Domain (M : ℕ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ (Gamma0 M).withCenter, ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)

private lemma measurableSet_gamma0Domain (M : ℕ) : MeasurableSet (gamma0Domain M) :=
  MeasurableSet.iUnion fun q ↦ (ModularGroup.isOpen_smul_fdo (q.out)⁻¹).measurableSet

private lemma pairwise_disjoint_gamma0Domain_pieces (M : ℕ) :
    Pairwise fun q₁ q₂ : SL(2, ℤ) ⧸ (Gamma0 M).withCenter ↦
      Disjoint (((q₁.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ))
        (((q₂.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) := by
  intro q₁ q₂ hne
  refine ModularGroup.disjoint_smul_fdo (fun h ↦ hne ?_) (fun h ↦ hne ?_)
  · rw [inv_inv] at h
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, mul_inv_eq_one.mp h]
  · rw [inv_inv] at h
    have hq : q₁.out = -q₂.out := by
      calc q₁.out = q₁.out * (q₂.out)⁻¹ * q₂.out := by group
        _ = (-1 : SL(2, ℤ)) * q₂.out := by rw [h]
        _ = -q₂.out := by rw [sl2_neg_mul, one_mul]
    have hmem : (q₁.out)⁻¹ * q₂.out ∈ (Gamma0 M).withCenter := by
      rw [hq, sl2_neg_inv, sl2_neg_mul, inv_mul_cancel]
      exact Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr
        ⟨1, (Gamma0 M).one_mem, Or.inr rfl⟩
    exact (Quotient.out_eq q₁).symm.trans ((QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq q₂))

private lemma sl2_inv_entries (A : SL(2, ℤ)) :
    (A⁻¹ : SL(2, ℤ)) 0 0 = A 1 1 ∧ (A⁻¹ : SL(2, ℤ)) 0 1 = -A 0 1 ∧
      (A⁻¹ : SL(2, ℤ)) 1 0 = -A 1 0 ∧ (A⁻¹ : SL(2, ℤ)) 1 1 = A 0 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
  have hmul : (A : Matrix (Fin 2) (Fin 2) ℤ) * B = 1 := Matrix.ext fun i j ↦ by
    fin_cases i
    · fin_cases j
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hdet
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        ring
    · fin_cases j
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hdet
  have hBdet : B.det = 1 := by
    simp only [B, Matrix.det_fin_two_of]
    linear_combination hdet
  rw [show A⁻¹ = (⟨B, hBdet⟩ : SL(2, ℤ)) from inv_eq_of_mul_eq_one_right (Subtype.ext hmul)]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma T_zpow_mul_row_one (m : ℤ) (X : SL(2, ℤ)) :
    (ModularGroup.T ^ m * X) 1 0 = X 1 0 ∧ (ModularGroup.T ^ m * X) 1 1 = X 1 1 := by
  have h10 : (ModularGroup.T ^ m) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ m) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
  rw [sl2_mul_entry, sl2_mul_entry, h10, h11]
  omega

private lemma eq_T_zpow_of_row_one {A : SL(2, ℤ)} (h10 : A 1 0 = 0) (h11 : A 1 1 = 1) :
    A = ModularGroup.T ^ (A 0 1) := by
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
  rw [h10, h11, mul_one, mul_zero, sub_zero] at hdet
  ext i j
  fin_cases i
  · fin_cases j
    · simp [ModularGroup.coe_T_zpow, hdet]
    · simp [ModularGroup.coe_T_zpow]
  · fin_cases j
    · simp [ModularGroup.coe_T_zpow, h10]
    · simp [ModularGroup.coe_T_zpow, h11]

private lemma mul_eq_T_zpow_of_inv_row_eq {X Z : SL(2, ℤ)}
    (hc : X 1 0 = Z⁻¹ 1 0) (hd : X 1 1 = Z⁻¹ 1 1) : X * Z = ModularGroup.T ^ ((X * Z) 0 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := sl2_inv_entries Z⁻¹
  have hZ : Z = (Z⁻¹)⁻¹ := (inv_inv Z).symm
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one Z⁻¹
  refine eq_T_zpow_of_row_one ?_ ?_
  · rw [hZ, sl2_mul_entry, h00, h10, hc, hd]
    ring
  · rw [hZ, sl2_mul_entry, h01, h11, hc, hd]
    linear_combination hdet

private lemma quotient_HInftyProj_eq_iff_inv_row {M : ℕ} {γ₁ γ₂ : SL(2, ℤ)}
    (hγ₁ : γ₁ ∈ Gamma0 M) (hγ₂ : γ₂ ∈ Gamma0 M) :
    (QuotientGroup.mk (mkG0Proj γ₁ hγ₁) : G0Proj M ⧸ HInftyProj M) =
      QuotientGroup.mk (mkG0Proj γ₂ hγ₂) ↔
    (γ₁⁻¹ 1 0 = γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = γ₂⁻¹ 1 1) ∨
      (γ₁⁻¹ 1 0 = -γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = -γ₂⁻¹ 1 1) := by
  rw [QuotientGroup.eq, HInftyProj, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hval : (QuotientGroup.mk (γ₁⁻¹ * γ₂) : PSL(2, ℤ)) =
        QuotientGroup.mk (ModularGroup.T ^ n) := by
      have h1 := congrArg Subtype.val hn.symm
      rwa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, T_G0Proj, mkG0Proj, mkG0Proj,
        mkG0Proj, ← QuotientGroup.mk_zpow, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at h1
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp
      (QuotientGroup.eq.mp hval) with h1 | hneg
    · have h3 : ModularGroup.T ^ n = γ₁⁻¹ * γ₂ := (eq_of_inv_mul_eq_one h1).symm
      have heq : γ₂⁻¹ = ModularGroup.T ^ (-n) * γ₁⁻¹ := by
        calc γ₂⁻¹ = (γ₁⁻¹ * γ₂)⁻¹ * γ₁⁻¹ := by group
          _ = ModularGroup.T ^ (-n) * γ₁⁻¹ := by rw [← h3, _root_.zpow_neg]
      have hrow := T_zpow_mul_row_one (-n) γ₁⁻¹
      exact Or.inl ⟨((congrArg (fun B : SL(2, ℤ) ↦ B 1 0) heq).trans hrow.1).symm,
        ((congrArg (fun B : SL(2, ℤ) ↦ B 1 1) heq).trans hrow.2).symm⟩
    · have h3 : -(γ₁⁻¹ * γ₂) = ModularGroup.T ^ n := by
        have hmul := (congrArg (γ₁⁻¹ * γ₂ * ·) hneg).symm
        rwa [← mul_assoc, mul_inv_cancel, one_mul, sl2_mul_neg, mul_one] at hmul
      have h4 : (γ₁⁻¹ * γ₂)⁻¹ = -(ModularGroup.T ^ (-n)) := by
        have hinv := congrArg Inv.inv h3
        rw [sl2_neg_inv, ← _root_.zpow_neg] at hinv
        exact neg_eq_iff_eq_neg.mp hinv
      have heq : γ₂⁻¹ = -(ModularGroup.T ^ (-n) * γ₁⁻¹) := by
        calc γ₂⁻¹ = (γ₁⁻¹ * γ₂)⁻¹ * γ₁⁻¹ := by group
          _ = -(ModularGroup.T ^ (-n) * γ₁⁻¹) := by rw [h4, sl2_neg_mul]
      have hrow := T_zpow_mul_row_one (-n) γ₁⁻¹
      have hc0 := (congrArg (fun B : SL(2, ℤ) ↦ B 1 0) heq).trans (congrArg Neg.neg hrow.1)
      have hd0 := (congrArg (fun B : SL(2, ℤ) ↦ B 1 1) heq).trans (congrArg Neg.neg hrow.2)
      exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
    · have hMT := mul_eq_T_zpow_of_inv_row_eq hc hd
      refine ⟨(γ₁⁻¹ * γ₂) 0 1, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, T_G0Proj, mkG0Proj, ← QuotientGroup.mk_zpow, ← hMT]
      simp [mkG0Proj, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    · let Y : SL(2, ℤ) := -γ₂
      have hY_inv : Y⁻¹ = -γ₂⁻¹ := sl2_neg_inv γ₂
      have hMT := mul_eq_T_zpow_of_inv_row_eq (X := γ₁⁻¹) (Z := Y)
        (hc.trans (congrArg (fun B : SL(2, ℤ) ↦ B 1 0) hY_inv.symm))
        (hd.trans (congrArg (fun B : SL(2, ℤ) ↦ B 1 1) hY_inv.symm))
      refine ⟨(γ₁⁻¹ * Y) 0 1, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, T_G0Proj, mkG0Proj, ← QuotientGroup.mk_zpow, ← hMT]
      simp [mkG0Proj, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        show (QuotientGroup.mk Y : PSL(2, ℤ)) = QuotientGroup.mk γ₂ from pslMk_neg γ₂]

private def sl2BezoutGamma0 {M : ℕ} (m r : ℤ)
    (hcop_mr : Nat.Coprime m.natAbs r.natAbs) (hcop_rM : Nat.Coprime r.natAbs M) : SL(2, ℤ) :=
  ⟨Matrix.of ![![Int.gcdB (m * (M : ℤ)) r, -Int.gcdA (m * (M : ℤ)) r], ![m * (M : ℤ), r]], by
    let c₀ : ℤ := m * (M : ℤ)
    have hcop : Nat.Coprime c₀.natAbs r.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.Coprime.mul_left hcop_mr hcop_rM.symm
    have hgcd : (Int.gcd c₀ r : ℤ) = 1 := mod_cast (show Nat.gcd c₀.natAbs r.natAbs = 1 from hcop)
    simp only [Matrix.det_fin_two_of]
    linear_combination (Int.gcd_eq_gcd_ab c₀ r).symm.trans hgcd⟩

private lemma sl2BezoutGamma0_mem {M : ℕ} (m r : ℤ)
    (hcop_mr : Nat.Coprime m.natAbs r.natAbs) (hcop_rM : Nat.Coprime r.natAbs M) :
    sl2BezoutGamma0 m r hcop_mr hcop_rM ∈ Gamma0 M := by
  rw [Gamma0_mem]
  change ((m * (M : ℤ) : ℤ) : ZMod M) = 0
  simp

private def cosetRepSL2 {M : ℕ} (c : G0Proj M ⧸ HInftyProj M) : SL(2, ℤ) :=
  Classical.choose (Subgroup.mem_map.mp (c.out : G0Proj M).2)

private lemma cosetRepSL2_mem {M : ℕ} (c : G0Proj M ⧸ HInftyProj M) :
    cosetRepSL2 c ∈ Gamma0 M :=
  (Classical.choose_spec (Subgroup.mem_map.mp (c.out : G0Proj M).2)).1

private lemma cosetRepSL2_mk_eq {M : ℕ} (c : G0Proj M ⧸ HInftyProj M) :
    (QuotientGroup.mk (cosetRepSL2 c) : PSL(2, ℤ)) = (c.out : G0Proj M) :=
  (Classical.choose_spec (Subgroup.mem_map.mp (c.out : G0Proj M).2)).2

private lemma quotient_mkG0Proj_cosetRepSL2 {M : ℕ} (c : G0Proj M ⧸ HInftyProj M) :
    (QuotientGroup.mk (mkG0Proj (cosetRepSL2 c) (cosetRepSL2_mem c)) :
      G0Proj M ⧸ HInftyProj M) = c := by
  rw [show mkG0Proj (cosetRepSL2 c) (cosetRepSL2_mem c) = c.out from
    Subtype.ext (cosetRepSL2_mk_eq c)]
  exact QuotientGroup.out_eq' c

private lemma cosetRep_inv_coprime {M : ℕ} (c : G0Proj M ⧸ HInftyProj M) :
    let mat : SL(2, ℤ) := (cosetRepSL2 c)⁻¹
    ((mat 1 0 / (M : ℤ)) * (M : ℤ) = mat 1 0) ∧
      Nat.Coprime (mat 1 0 / (M : ℤ)).natAbs (mat 1 1).natAbs ∧
      Nat.Coprime (mat 1 1).natAbs M ∧ ((mat 1 0 / (M : ℤ), mat 1 1) ≠ (0, 0)) := by
  intro mat
  have hmat : mat ∈ Gamma0 M := (Gamma0 M).inv_mem (cosetRepSL2_mem c)
  have huM : (mat 1 0 / (M : ℤ)) * (M : ℤ) = mat 1 0 :=
    Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hmat))
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one mat
  have hcop_prod : Nat.Coprime ((mat 1 0 / (M : ℤ)).natAbs * M) (mat 1 1).natAbs := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have heq_abs : (mat 1 0 / (M : ℤ)).natAbs * M = (mat 1 0).natAbs := by
      have h := congrArg Int.natAbs huM
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [heq_abs, ← Int.natCast_dvd_natCast]
    have hd1 : (Nat.gcd (mat 1 0).natAbs (mat 1 1).natAbs : ℤ) ∣ mat 1 0 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd (mat 1 0).natAbs (mat 1 1).natAbs : ℤ) ∣ mat 1 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd_comb :=
      dvd_sub (dvd_mul_of_dvd_right hd2 (mat 0 0)) (dvd_mul_of_dvd_right hd1 (mat 0 1))
    rwa [show mat 0 0 * mat 1 1 - mat 0 1 * mat 1 0 = 1 from hdet] at hd_comb
  refine ⟨huM, hcop_prod.coprime_dvd_left (dvd_mul_right _ _),
    (hcop_prod.coprime_dvd_left (dvd_mul_left _ _)).symm, fun h0 ↦ ?_⟩
  obtain ⟨hu0, hv0⟩ := Prod.mk.inj h0
  have hd10 : mat 1 0 = 0 := by rw [← huM, hu0, zero_mul]
  rw [hd10, hv0, mul_zero, mul_zero, sub_zero] at hdet
  omega

private def sgnInt (b : Bool) (g : ℕ) : ℤ :=
  if b then (g : ℤ) else -(g : ℤ)

@[simp] private lemma sgnInt_true (g : ℕ) : sgnInt true g = (g : ℤ) := rfl

@[simp] private lemma sgnInt_false (g : ℕ) : sgnInt false g = -(g : ℤ) := rfl

private lemma sgnInt_ne_zero (b : Bool) {g : ℕ} (hg : 0 < g) : sgnInt b g ≠ 0 := by
  cases b
  · exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hg.ne')
  · exact Int.natCast_ne_zero.mpr hg.ne'

private lemma natAbs_sgnInt (b : Bool) (g : ℕ) : (sgnInt b g).natAbs = g := by
  cases b
  · simp
  · simp

private def cosetRayMap (M : ℕ)
    (x : Bool × {g : ℕ // 0 < g ∧ Nat.Coprime g M} × (G0Proj M ⧸ HInftyProj M)) :
    {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs M} :=
  ⟨(sgnInt x.1 x.2.1.1 * ((cosetRepSL2 x.2.2)⁻¹ 1 0 / (M : ℤ)),
      sgnInt x.1 x.2.1.1 * ((cosetRepSL2 x.2.2)⁻¹ 1 1)), by
    obtain ⟨_, _, hcop_vM, huv_ne⟩ := cosetRep_inv_coprime x.2.2
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h0
      have hs := sgnInt_ne_zero x.1 x.2.1.2.1
      exact huv_ne (Prod.ext ((mul_eq_zero.mp h1).resolve_left hs)
        ((mul_eq_zero.mp h2).resolve_left hs))
    · rw [Int.natAbs_mul, natAbs_sgnInt]
      exact Nat.Coprime.mul_left x.2.1.2.2 hcop_vM⟩

private def cosetInv {M : ℕ} (c : G0Proj M ⧸ HInftyProj M) : SL(2, ℤ) :=
  (cosetRepSL2 c)⁻¹

private theorem cosetRayMap_bijective (M : ℕ) [NeZero M] :
    Function.Bijective (cosetRayMap M) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b₁, g₁, c₁⟩ ⟨b₂, g₂, c₂⟩ heq
    obtain ⟨hm_eq, hr_eq⟩ := Prod.mk.inj (Subtype.ext_iff.mp heq)
    let δ₁ : SL(2, ℤ) := (cosetRepSL2 c₁)⁻¹
    let δ₂ : SL(2, ℤ) := (cosetRepSL2 c₂)⁻¹
    obtain ⟨huM₁, hcop₁, _, huv_ne₁⟩ := cosetRep_inv_coprime c₁
    obtain ⟨huM₂, hcop₂, _, _⟩ := cosetRep_inv_coprime c₂
    have hg_eq : g₁.1 = g₂.1 := by
      have hg₁ : Nat.gcd (sgnInt b₁ g₁.1 * (δ₁ 1 0 / (M : ℤ))).natAbs
          (sgnInt b₁ g₁.1 * (δ₁ 1 1)).natAbs = g₁.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₁.gcd_eq_one,
          mul_one]
      have hg₂ : Nat.gcd (sgnInt b₂ g₂.1 * (δ₂ 1 0 / (M : ℤ))).natAbs
          (sgnInt b₂ g₂.1 * (δ₂ 1 1)).natAbs = g₂.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₂.gcd_eq_one,
          mul_one]
      exact hg₁.symm.trans
        ((congrArg₂ (fun a b : ℤ ↦ Nat.gcd a.natAbs b.natAbs) hm_eq hr_eq).trans hg₂)
    have hg_sub : g₁ = g₂ := Subtype.ext hg_eq
    subst hg_sub
    have hs_ne := sgnInt_ne_zero b₁ g₁.2.1
    by_cases hb : b₁ = b₂
    · subst hb
      have hu_eq : δ₁ 1 0 / (M : ℤ) = δ₂ 1 0 / (M : ℤ) := mul_left_cancel₀ hs_ne hm_eq
      have hv_eq : δ₁ 1 1 = δ₂ 1 1 := mul_left_cancel₀ hs_ne hr_eq
      have hc10 : δ₁ 1 0 = δ₂ 1 0 := by rw [← huM₁, hu_eq, huM₂]
      have hc_eq : c₁ = c₂ := by
        rw [← quotient_mkG0Proj_cosetRepSL2 c₁, ← quotient_mkG0Proj_cosetRepSL2 c₂]
        exact (quotient_HInftyProj_eq_iff_inv_row (cosetRepSL2_mem c₁) (cosetRepSL2_mem c₂)).mpr
          (Or.inl ⟨hc10, hv_eq⟩)
      subst hc_eq
      rfl
    · have hs_neg : sgnInt b₂ g₁.1 = -sgnInt b₁ g₁.1 := by
        cases b₁
        · cases b₂
          · exact False.elim (hb rfl)
          · simp
        · cases b₂
          · simp
          · exact False.elim (hb rfl)
      change sgnInt b₁ g₁.1 * (δ₁ 1 0 / (M : ℤ)) = sgnInt b₂ g₁.1 * (δ₂ 1 0 / (M : ℤ)) at hm_eq
      change sgnInt b₁ g₁.1 * (δ₁ 1 1) = sgnInt b₂ g₁.1 * (δ₂ 1 1) at hr_eq
      rw [hs_neg, neg_mul] at hm_eq hr_eq
      have hu_neg : δ₁ 1 0 / (M : ℤ) = -(δ₂ 1 0 / (M : ℤ)) := mul_left_cancel₀ hs_ne (by linarith)
      have hv_neg : δ₁ 1 1 = -(δ₂ 1 1) := mul_left_cancel₀ hs_ne (by linarith)
      have hc10 : δ₁ 1 0 = -(δ₂ 1 0) := by rw [← huM₁, hu_neg, neg_mul, huM₂]
      have hc_eq : c₁ = c₂ := by
        rw [← quotient_mkG0Proj_cosetRepSL2 c₁, ← quotient_mkG0Proj_cosetRepSL2 c₂]
        exact (quotient_HInftyProj_eq_iff_inv_row (cosetRepSL2_mem c₁) (cosetRepSL2_mem c₂)).mpr
          (Or.inr ⟨hc10, hv_neg⟩)
      subst hc_eq
      have hu0 : (cosetRepSL2 c₁)⁻¹ 1 0 / (M : ℤ) =
          -((cosetRepSL2 c₁)⁻¹ 1 0 / (M : ℤ)) := hu_neg
      have hv0 : (cosetRepSL2 c₁)⁻¹ 1 1 = -((cosetRepSL2 c₁)⁻¹ 1 1) := hv_neg
      exact False.elim (huv_ne₁ (Prod.ext (by omega) (by omega)))
  · intro p
    let g : ℕ := Nat.gcd p.1.1.natAbs p.1.2.natAbs
    have hg_pos : 0 < g := by
      by_cases hm : p.1.1 = 0
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr fun hr ↦ p.2.1 (Prod.ext hm hr))
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hm)
    have hg_cop : Nat.Coprime g M := p.2.2.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    let m' : ℤ := p.1.1 / (g : ℤ)
    let r' : ℤ := p.1.2 / (g : ℤ)
    have hm_eq : (g : ℤ) * m' = p.1.1 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hr_eq : (g : ℤ) * r' = p.1.2 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    have hcop_mr : Nat.Coprime m'.natAbs r'.natAbs := by
      have h1 : g * Nat.gcd m'.natAbs r'.natAbs = g := by
        rw [← Nat.gcd_mul_left,
          show g * m'.natAbs = p.1.1.natAbs by rw [← hm_eq, Int.natAbs_mul, Int.natAbs_natCast],
          show g * r'.natAbs = p.1.2.natAbs by rw [← hr_eq, Int.natAbs_mul, Int.natAbs_natCast]]
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm))
    have hcop_rM : Nat.Coprime r'.natAbs M := p.2.2.coprime_dvd_left <| by
      rw [← hr_eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    let γ₀ : SL(2, ℤ) := sl2BezoutGamma0 m' r' hcop_mr hcop_rM
    have hγ₀_inv : γ₀⁻¹ ∈ Gamma0 M :=
      (Gamma0 M).inv_mem (sl2BezoutGamma0_mem m' r' hcop_mr hcop_rM)
    let c : G0Proj M ⧸ HInftyProj M := QuotientGroup.mk (mkG0Proj γ₀⁻¹ hγ₀_inv)
    have hrow := (quotient_HInftyProj_eq_iff_inv_row hγ₀_inv (cosetRepSL2_mem c)).mp
      (quotient_mkG0Proj_cosetRepSL2 c).symm
    rw [inv_inv, show γ₀ 1 0 = m' * (M : ℤ) from rfl, show γ₀ 1 1 = r' from rfl] at hrow
    have hM0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne M)
    rcases hrow with ⟨hc10, hc11⟩ | ⟨hc10, hc11⟩
    · refine ⟨(true, ⟨g, hg_pos, hg_cop⟩, c), Subtype.ext ?_⟩
      dsimp only [cosetRayMap, sgnInt_true]
      rw [show (cosetRepSL2 c)⁻¹ 1 0 / (M : ℤ) = m' by rw [← hc10, Int.mul_ediv_cancel _ hM0],
        ← hc11]
      exact Prod.ext hm_eq hr_eq
    · refine ⟨(false, ⟨g, hg_pos, hg_cop⟩, c), Subtype.ext ?_⟩
      dsimp only [cosetRayMap, sgnInt_false]
      have hu : (cosetRepSL2 c)⁻¹ 1 0 / (M : ℤ) = -m' := by
        rw [show (cosetRepSL2 c)⁻¹ 1 0 = (-m') * (M : ℤ) by linarith, Int.mul_ediv_cancel _ hM0]
      rw [hu, show (cosetRepSL2 c)⁻¹ 1 1 = -r' by linarith]
      exact Prod.ext (by linarith [hm_eq]) (by linarith [hr_eq])

private def cosetRayEquiv (M : ℕ) [NeZero M] :
    Bool × {g : ℕ // 0 < g ∧ Nat.Coprime g M} × (G0Proj M ⧸ HInftyProj M) ≃
      {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs M} :=
  Equiv.ofBijective (cosetRayMap M) (cosetRayMap_bijective M)

private lemma cosetRayEquiv_coe (M : ℕ) [NeZero M]
    (b : Bool) (g : {g : ℕ // 0 < g ∧ Nat.Coprime g M}) (c : G0Proj M ⧸ HInftyProj M) :
    ((cosetRayEquiv M (b, g, c)).1) =
      (sgnInt b g.1 * ((cosetRepSL2 c)⁻¹ 1 0 / (M : ℤ)),
        sgnInt b g.1 * ((cosetRepSL2 c)⁻¹ 1 1)) :=
  rfl

private lemma isUnit_intCast_imp_coprime_natAbs {M : ℕ} [NeZero M] {r : ℤ}
    (hu : IsUnit (r : ZMod M)) : Nat.Coprime r.natAbs M := by
  obtain ⟨u, hu_eq⟩ := hu
  have hmul : (r : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
    rw [← hu_eq, Units.mul_inv]
  set b : ℤ := (((u⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ)
  have hb : (b : ZMod M) = ((u⁻¹ : (ZMod M)ˣ) : ZMod M) := by
    simp [b]
  rw [← hb, ← Int.cast_mul, ← Int.cast_one] at hmul
  have hdvd : (M : ℤ) ∣ 1 - r * b := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp hmul
  refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
  rw [← Int.natCast_dvd_natCast, Nat.cast_one]
  have hd1 : (Nat.gcd r.natAbs M : ℤ) ∣ r := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (Nat.gcd r.natAbs M : ℤ) ∣ (M : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hcomb := dvd_add (hd2.trans hdvd) (dvd_mul_of_dvd_left hd1 b)
  rwa [sub_add_cancel] at hcomb

private def latRayVec (M : ℕ) (p : {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs M}) :
    Fin 2 → ℤ :=
  ![p.1.1 * (M : ℤ), p.1.2]

private lemma latRayVec_injective (M : ℕ) [NeZero M] : Function.Injective (latRayVec M) := by
  have hM0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne M)
  intro p₁ p₂ heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  simp only [latRayVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Subtype.ext (Prod.ext (mul_right_cancel₀ hM0 h0) h1)

private def cosetLatTerm {M : ℕ} (φ : DirichletCharacter ℂ M) (j : ℕ) (σ : ℝ) (w : ℍ)
    (c : G0Proj M ⧸ HInftyProj M) : ℂ :=
  φ⁻¹ ((cosetInv c 1 1 : ℤ) : ZMod M) *
    ((((cosetInv c • w).im : ℝ) : ℂ) ^ (σ : ℂ)) *
    (UpperHalfPlane.denom (cosetInv c) w) ^ (-(j : ℤ))

private lemma ray_lseries_factor_eq {M : ℕ} (φ : DirichletCharacter ℂ M) (j : ℕ) (σ : ℝ)
    (g : {g : ℕ // 0 < g ∧ Nat.Coprime g M}) :
    φ⁻¹ (g.1 : ZMod M) * ((g.1 : ℂ) ^ (-(j : ℤ))) * normSqCpow (g.1 : ℂ) (σ : ℂ) =
      LSeries.term ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) g.1 := by
  have hg0 : g.1 ≠ 0 := g.2.1.ne'
  have hg_pos : (0 : ℝ) < g.1 := Nat.cast_pos.mpr g.2.1
  have hgC : (g.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
  rw [LSeries.term_of_ne_zero hg0, div_eq_mul_inv, ← Complex.cpow_neg, mul_assoc]
  congr 1
  rw [← Complex.cpow_intCast (g.1 : ℂ) (-(j : ℤ)), Int.cast_neg, Int.cast_natCast,
    normSqCpow_def, ite_eq_right hgC, Complex.cpow_def_of_ne_zero hgC,
    Complex.cpow_def_of_ne_zero hgC, ← Complex.exp_add]
  congr 1
  have hns : Complex.normSq (g.1 : ℂ) = (g.1 : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast, Complex.normSq_ofReal, sq]
  have hlogC : Complex.log (g.1 : ℂ) = (Real.log (g.1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hg_pos.le]
  rw [hns, Real.log_pow, hlogC]
  simp only [Nat.cast_ofNat]
  push_cast
  ring

private lemma im_mul_normSqCpow_denom (σ : ℝ) (w : ℍ) (mat : SL(2, ℤ)) :
    (w.im : ℂ) ^ (σ : ℂ) * normSqCpow (UpperHalfPlane.denom mat w) (σ : ℂ) =
      (((mat • w).im : ℝ) : ℂ) ^ (σ : ℂ) := by
  set D := UpperHalfPlane.denom mat w
  have hD : D ≠ 0 := UpperHalfPlane.denom_ne_zero mat w
  have hns_pos : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD
  rw [ModularGroup.im_smul_eq_div_normSq,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos w.im_pos hns_pos).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr w.im_pos.ne'),
    normSqCpow_def, ite_eq_right hD, ← Complex.exp_add,
    ← Complex.ofReal_log (div_pos w.im_pos hns_pos).le, ← Complex.ofReal_log w.im_pos.le,
    Real.log_div w.im_pos.ne' hns_pos.ne']
  congr 1
  push_cast
  ring

private lemma dampedLat_ray_eval {M : ℕ} [NeZero M]
    (φ : DirichletCharacter ℂ M) (j : ℕ) (hpar : φ (-1) = (-1 : ℂ) ^ j) (σ : ℝ) (w : ℍ)
    (b : Bool) (g : {g : ℕ // 0 < g ∧ Nat.Coprime g M}) (c : G0Proj M ⧸ HInftyProj M) :
    let v := latRayVec M (cosetRayEquiv M (b, g, c))
    (w.im : ℂ) ^ (σ : ℂ) *
        (TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ ((↑) ∘ v) *
          (latPoint w v) ^ (-(j : ℤ)) * normSqCpow (latPoint w v) (σ : ℂ)) =
      LSeries.term ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) g.1 * cosetLatTerm φ j σ w c := by
  intro v
  set mat : SL(2, ℤ) := cosetInv c
  obtain ⟨huM, _, _, _⟩ := cosetRep_inv_coprime c
  have huM' : (mat 1 0 / (M : ℤ)) * (M : ℤ) = mat 1 0 := huM
  have hdvd_mat : (M : ℤ) ∣ mat 1 0 := ⟨mat 1 0 / (M : ℤ), by rw [mul_comm, huM']⟩
  have hv_eq : v = ![sgnInt b g.1 * mat 1 0, sgnInt b g.1 * mat 1 1] := by
    have hcoe := cosetRayEquiv_coe M b g c
    have hfst : (cosetRayEquiv M (b, g, c)).1.1 = sgnInt b g.1 * (mat 1 0 / (M : ℤ)) :=
      congrArg Prod.fst hcoe
    have hsnd : (cosetRayEquiv M (b, g, c)).1.2 = sgnInt b g.1 * mat 1 1 :=
      congrArg Prod.snd hcoe
    ext i
    fin_cases i
    · simp [v, latRayVec, hfst, mul_assoc, huM']
    · simp [v, latRayVec, hsnd]
  have h1_apply : ∀ z : ZMod 1, (1 : DirichletCharacter ℂ 1) z = 1 := fun z ↦ by
    rw [Subsingleton.elim z 1, map_one]
  have hW₀_v : TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ ((↑) ∘ v) =
      φ⁻¹ (sgnInt b g.1 : ZMod M) * φ⁻¹ (mat 1 1 : ZMod M) := by
    rw [hv_eq, TauCeti.EisensteinSeries.charWeight_intCast (1 : DirichletCharacter ℂ 1) φ
      (by simp : 1 * M ∣ M), h1_apply, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ite_eq_left (dvd_mul_of_dvd_right hdvd_mat _), Int.cast_mul, map_mul]
  have hlat_eq : latPoint w v = (sgnInt b g.1 : ℂ) * UpperHalfPlane.denom mat w := by
    rw [hv_eq]
    simp only [latPoint_def, UpperHalfPlane.denom, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_mul]
    change (sgnInt b g.1 : ℂ) * (mat 1 0 : ℂ) * (w : ℂ) + (sgnInt b g.1 : ℂ) * (mat 1 1 : ℂ) =
      (sgnInt b g.1 : ℂ) * ((mat 1 0 : ℂ) * (w : ℂ) + (mat 1 1 : ℂ))
    ring
  have hsign_prod : φ⁻¹ (sgnInt b g.1 : ZMod M) *
      ((sgnInt b g.1 : ℂ) * UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
      normSqCpow ((sgnInt b g.1 : ℂ) * UpperHalfPlane.denom mat w) (σ : ℂ) =
      (φ⁻¹ (g.1 : ZMod M) * ((g.1 : ℂ) ^ (-(j : ℤ))) * normSqCpow (g.1 : ℂ) (σ : ℂ)) *
        ((UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
          normSqCpow (UpperHalfPlane.denom mat w) (σ : ℂ)) := by
    cases b
    · simp only [sgnInt_false, Int.cast_neg, Int.cast_natCast, neg_mul]
      have hneg_z : ((-1 : ZMod M) * (g.1 : ZMod M)) = -(g.1 : ZMod M) := by ring
      rw [← hneg_z, map_mul, mul_assoc (φ⁻¹ (-1 : ZMod M) * φ⁻¹ (g.1 : ZMod M)),
        zpow_mul_normSqCpow_neg j ((g.1 : ℂ) * UpperHalfPlane.denom mat w),
        mul_zpow, normSqCpow_mul]
      have hφ_neg1 : φ⁻¹ (-1 : ZMod M) * (-1 : ℂ) ^ j = 1 := by
        rw [MulChar.inv_apply_eq_inv', hpar, inv_mul_cancel₀ (pow_ne_zero j (by norm_num))]
      calc (φ⁻¹ (-1 : ZMod M) * φ⁻¹ (g.1 : ZMod M)) *
            ((-1 : ℂ) ^ j *
              (((g.1 : ℂ) ^ (-(j : ℤ)) * (UpperHalfPlane.denom mat w) ^ (-(j : ℤ))) *
              (normSqCpow (g.1 : ℂ) (σ : ℂ) * normSqCpow (UpperHalfPlane.denom mat w) (σ : ℂ))))
          = (φ⁻¹ (-1 : ZMod M) * (-1 : ℂ) ^ j) *
              ((φ⁻¹ (g.1 : ZMod M) * (g.1 : ℂ) ^ (-(j : ℤ)) * normSqCpow (g.1 : ℂ) (σ : ℂ)) *
                ((UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
                  normSqCpow (UpperHalfPlane.denom mat w) (σ : ℂ))) := by ring
        _ = _ := by rw [hφ_neg1, one_mul]
    · simp only [sgnInt_true, Int.cast_natCast, mul_zpow, normSqCpow_mul]
      ring
  rw [hW₀_v, hlat_eq]
  have hassoc : (w.im : ℂ) ^ (σ : ℂ) *
      ((φ⁻¹ (sgnInt b g.1 : ZMod M) * φ⁻¹ (mat 1 1 : ZMod M)) *
        ((sgnInt b g.1 : ℂ) * UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
        normSqCpow ((sgnInt b g.1 : ℂ) * UpperHalfPlane.denom mat w) (σ : ℂ)) =
      (w.im : ℂ) ^ (σ : ℂ) * φ⁻¹ (mat 1 1 : ZMod M) *
        (φ⁻¹ (sgnInt b g.1 : ZMod M) *
          ((sgnInt b g.1 : ℂ) * UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
          normSqCpow ((sgnInt b g.1 : ℂ) * UpperHalfPlane.denom mat w) (σ : ℂ)) := by ring
  rw [hassoc, hsign_prod, ray_lseries_factor_eq φ j σ g]
  calc (w.im : ℂ) ^ (σ : ℂ) * φ⁻¹ (mat 1 1 : ZMod M) *
        (LSeries.term ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) g.1 *
          ((UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
            normSqCpow (UpperHalfPlane.denom mat w) (σ : ℂ)))
      = LSeries.term ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) g.1 *
          (φ⁻¹ (mat 1 1 : ZMod M) *
            ((w.im : ℂ) ^ (σ : ℂ) * normSqCpow (UpperHalfPlane.denom mat w) (σ : ℂ)) *
            (UpperHalfPlane.denom mat w) ^ (-(j : ℤ))) := by ring
    _ = LSeries.term ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) g.1 * cosetLatTerm φ j σ w c := by
        rw [im_mul_normSqCpow_denom σ w mat]
        rfl

private lemma tsum_bool_const (C : ℂ) : (∑' _ : Bool, C) = 2 * C := by
  rw [tsum_fintype, Fintype.sum_bool, ← two_mul]

private lemma summable_and_tsum_bool_prod_mul {α β : Type*}
    {a : α → ℂ} {b : β → ℂ} {x₀ : α} (hx₀ : a x₀ = 1)
    (hsum : Summable fun p : Bool × α × β ↦ ‖a p.2.1 * b p.2.2‖) :
    Summable (fun z : β ↦ ‖b z‖) ∧
      (∑' p : Bool × α × β, a p.2.1 * b p.2.2) =
        2 * (∑' x : α, a x) * (∑' z : β, b z) := by
  have hc_sum : Summable (fun z : β ↦ ‖b z‖) := by
    have hsub := hsum.comp_injective
      (fun (z₁ z₂ : β) h ↦ (Prod.mk.inj ((Prod.mk.inj h).2)).2 :
        Function.Injective (fun z ↦ (true, x₀, z)))
    refine hsub.congr fun z ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hx₀, one_mul]
  refine ⟨hc_sum, ?_⟩
  have hsum_cplx := hsum.of_norm
  have hsum_yz : ∀ _ : Bool, Summable (fun y : α × β ↦ a y.1 * b y.2) :=
    fun s ↦ hsum_cplx.comp_injective (i := fun y ↦ (s, y)) fun _ _ h ↦ (Prod.mk.inj h).2
  rw [hsum_cplx.tsum_prod' hsum_yz]
  dsimp only
  rw [tsum_bool_const]
  have hyz_split : (∑' y : α × β, a y.1 * b y.2) = (∑' x : α, a x) * (∑' z : β, b z) := by
    rw [(hsum_yz true).tsum_prod' fun x ↦
      (hsum_yz true).comp_injective (i := fun z ↦ (x, z)) fun _ _ h ↦ (Prod.mk.inj h).2]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]
  rw [hyz_split, ← mul_assoc]

private theorem dampedLat_charWeight_eq_lseries_mul_tsum {M : ℕ} [NeZero M]
    (φ : DirichletCharacter ℂ M) (j : ℕ) (hj : 1 ≤ j)
    (hpar : φ (-1) = (-1 : ℂ) ^ j) {σ : ℝ} (hσ : 1 < σ) (w : ℍ) :
    (Summable fun c : G0Proj M ⧸ HInftyProj M ↦
      ‖φ⁻¹ ((cosetInv c 1 1 : ℤ) : ZMod M) *
          ((((cosetInv c • w).im : ℝ) : ℂ) ^ (σ : ℂ)) *
          (UpperHalfPlane.denom (cosetInv c) w) ^ (-(j : ℤ))‖) ∧
    dampedLat (TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ)
        j w (σ : ℂ) =
      2 * LSeries ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) *
        ∑' c : G0Proj M ⧸ HInftyProj M,
          φ⁻¹ ((cosetInv c 1 1 : ℤ) : ZMod M) *
            ((((cosetInv c • w).im : ℝ) : ℂ) ^ (σ : ℂ)) *
            (UpperHalfPlane.denom (cosetInv c) w) ^ (-(j : ℤ)) := by
  set W₀ := TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ
  have h2_lt : 2 < (j : ℝ) + 2 * ((σ : ℂ)).re := by
    simp only [Complex.ofReal_re]
    have hj1 : (1 : ℝ) ≤ j := mod_cast hj
    linarith
  have hsum_lat := summable_norm_dampedLatTerm W₀ j w h2_lt
  have hι_inj := latRayVec_injective M
  have h1_apply : ∀ z : ZMod 1, (1 : DirichletCharacter ℂ 1) z = 1 := fun z ↦ by
    rw [Subsingleton.elim z 1, map_one]
  have hW₀_int : ∀ v : Fin 2 → ℤ,
      W₀ ((↑) ∘ v) = if (M : ℤ) ∣ v 0 then φ⁻¹ (v 1 : ZMod M) else 0 := fun v ↦ by
    dsimp only [W₀]
    rw [TauCeti.EisensteinSeries.charWeight_intCast (1 : DirichletCharacter ℂ 1) φ
      (by simp : 1 * M ∣ M) v, h1_apply, one_mul]
  have hsupp : Function.support
      (fun v : Fin 2 → ℤ ↦
        W₀ ((↑) ∘ v) * (latPoint w v) ^ (-(j : ℤ)) * normSqCpow (latPoint w v) (σ : ℂ)) ⊆
      Set.range (latRayVec M) := by
    intro v hv
    rw [Function.mem_support] at hv
    have hv_ne0 : v ≠ 0 := fun h0 ↦ hv (by simp [h0])
    have hdvd0 : (M : ℤ) ∣ v 0 := by
      by_contra hnd
      exact hv (by simp [hW₀_int v, hnd])
    have hu1 : IsUnit (v 1 : ZMod M) := by
      by_contra hnu
      exact hv (by simp [hW₀_int v, MulChar.map_nonunit φ⁻¹ hnu])
    have hcop1 : Nat.Coprime (v 1).natAbs M := isUnit_intCast_imp_coprime_natAbs hu1
    have hpair_ne : (v 0 / (M : ℤ), v 1) ≠ (0, 0) := fun hp0 ↦ by
      obtain ⟨hq0, hv10⟩ := Prod.mk.inj hp0
      have hv00 : v 0 = 0 := by rw [← Int.ediv_mul_cancel hdvd0, hq0, zero_mul]
      refine hv_ne0 (funext fun i ↦ ?_)
      fin_cases i
      · exact hv00
      · exact hv10
    refine ⟨⟨(v 0 / (M : ℤ), v 1), hpair_ne, hcop1⟩, ?_⟩
    ext i
    fin_cases i
    · simp [latRayVec, Int.ediv_mul_cancel hdvd0]
    · simp [latRayVec]
  set s₂ : ℂ := (j : ℂ) + 2 * (σ : ℂ)
  have hsum_triple : Summable (fun x : Bool × {g : ℕ // 0 < g ∧ Nat.Coprime g M} ×
      (G0Proj M ⧸ HInftyProj M) ↦
        ‖LSeries.term ↗(φ⁻¹) s₂ x.2.1.1 * cosetLatTerm φ j σ w x.2.2‖) := by
    have hs1 := (hsum_lat.comp_injective hι_inj).comp_injective (cosetRayEquiv M).injective
    have hs2 := hs1.mul_left ‖(w.im : ℂ) ^ (σ : ℂ)‖
    refine hs2.congr fun ⟨b, g, c⟩ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← norm_mul, dampedLat_ray_eval φ j hpar σ w b g c]
  obtain ⟨hc_sum, hprod_eq⟩ := summable_and_tsum_bool_prod_mul
    (a := fun g : {g : ℕ // 0 < g ∧ Nat.Coprime g M} ↦ LSeries.term ↗(φ⁻¹) s₂ g.1)
    (b := cosetLatTerm φ j σ w)
    (x₀ := ⟨1, one_pos, Nat.coprime_one_left M⟩)
    (by simp [LSeries.term]) hsum_triple
  refine ⟨hc_sum, ?_⟩
  rw [dampedLat_def, ← tsum_mul_left]
  have hsupp' : Function.support
      (fun v : Fin 2 → ℤ ↦
        (w.im : ℂ) ^ (σ : ℂ) *
          (W₀ ((↑) ∘ v) * (latPoint w v) ^ (-(j : ℤ)) * normSqCpow (latPoint w v) (σ : ℂ))) ⊆
      Set.range (latRayVec M) := fun v hv ↦ hsupp (right_ne_zero_of_mul hv)
  rw [← hι_inj.tsum_eq hsupp', ← (cosetRayEquiv M).tsum_eq]
  have hcongr_tr : (fun x : Bool × {g : ℕ // 0 < g ∧ Nat.Coprime g M} ×
      (G0Proj M ⧸ HInftyProj M) ↦
        (w.im : ℂ) ^ (σ : ℂ) *
          (W₀ ((↑) ∘ latRayVec M (cosetRayEquiv M x)) *
            (latPoint w (latRayVec M (cosetRayEquiv M x))) ^ (-(j : ℤ)) *
            normSqCpow (latPoint w (latRayVec M (cosetRayEquiv M x))) (σ : ℂ))) =
      fun x ↦ LSeries.term ↗(φ⁻¹) s₂ x.2.1.1 * cosetLatTerm φ j σ w x.2.2 :=
    funext fun ⟨b, g, c⟩ ↦ dampedLat_ray_eval φ j hpar σ w b g c
  rw [hcongr_tr, hprod_eq]
  have hsupp_L : Function.support (LSeries.term ↗(φ⁻¹) s₂) ⊆
      Set.range (Subtype.val : {g : ℕ // 0 < g ∧ Nat.Coprime g M} → ℕ) := by
    intro n hn
    rw [Function.mem_support] at hn
    have hn0 : n ≠ 0 := fun h0 ↦ hn (by simp [h0])
    have hu_n : IsUnit (n : ZMod M) := by
      by_contra hnu
      exact hn (by simp [LSeries.term_of_ne_zero hn0, MulChar.map_nonunit φ⁻¹ hnu])
    have hcop_n : Nat.Coprime n M := by
      simpa using isUnit_intCast_imp_coprime_natAbs (M := M) (r := (n : ℤ)) (by simpa using hu_n)
    exact ⟨⟨n, Nat.pos_of_ne_zero hn0, hcop_n⟩, rfl⟩
  rw [Subtype.val_injective.tsum_eq hsupp_L]
  rfl

/-! ### 2. Coset–Strip Unfolding of `dampedCosetIntegral` for $\sigma > 2 k + 2$ -/

private lemma unit_complex_conj_mul_self {N : ℕ} [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (u : (ZMod N)ˣ) :
    conj (χ u : ℂ) * (χ u : ℂ) = 1 := by
  have hpow : (χ u : ℂ) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hn : ‖(χ u : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]

private lemma gamma0_petersson_dampedLat_unfold {M : ℕ} [NeZero M] {k j : ℕ}
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k - 1)
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    (φ : DirichletCharacter ℂ M) (hpar : φ (-1) = (-1 : ℂ) ^ j)
    (ψ_H : DirichletCharacter ℂ M)
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ))
    (hF_char : F ∈ TauCeti.cuspFormCharSpace (k : ℤ) (φ.toUnitHom * ψ_H.toUnitHom))
    (hH₂_char : H₂ ∈ TauCeti.modFormCharSpace ((k - j : ℕ) : ℤ) ψ_H.toUnitHom)
    {σ : ℝ} (hσ : 2 * (k : ℝ) + 2 < σ) :
    let W₀ := TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ
    let Φ : ℍ → ℂ := fun w ↦ UpperHalfPlane.petersson (k : ℤ) ⇑F
      (fun z ↦ dampedLat W₀ j z (σ : ℂ) * H₂ z) w
    (∀ {β : SL(2, ℤ)}, β ∈ (Gamma0 M).withCenter → ∀ w : ℍ, Φ (β • w) = Φ w) ∧
      IntegrableOn Φ (gamma0Domain M) volume ∧
      (∫ w in gamma0Domain M, Φ w) =
        2 * LSeries ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) *
          (((4 * Real.pi : ℝ) : ℂ) ^ (-(((k - 1 : ℕ) : ℂ) + (σ : ℂ))) *
            Complex.Gamma (((k - 1 : ℕ) : ℂ) + (σ : ℂ)) *
            LSeries (fun n ↦ conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n)
              (((k - 1 : ℕ) : ℂ) + (σ : ℂ))) := by
  intro W₀ Φ
  have hσ1 : 1 < σ := by
    linarith
  let G_σ : ℍ → ℂ := fun z ↦ dampedLat W₀ j z (σ : ℂ) * H₂ z
  let K₀ : ℍ → ℂ := fun z ↦
    UpperHalfPlane.petersson (k : ℤ) ⇑F (fun u ↦ (u.im : ℂ) ^ (σ : ℂ) * H₂ u) z
  have hK₀_cont : Continuous K₀ := by
    have him_c : Continuous fun u : ℍ ↦ (u.im : ℂ) ^ (σ : ℂ) := by
      have heq : (fun u : ℍ ↦ (u.im : ℂ) ^ (σ : ℂ)) =
          fun u : ℍ ↦ Complex.exp ((Real.log u.im : ℂ) * (σ : ℂ)) := funext fun u ↦ by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr u.im_ne_zero),
          ← Complex.ofReal_log u.im_pos.le]
      rw [heq]
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (UpperHalfPlane.continuous_im.log fun u ↦ u.im_ne_zero)).mul continuous_const)
    exact UpperHalfPlane.petersson_continuous (k : ℤ) (ModularFormClass.continuous F)
      (him_c.mul (ModularFormClass.continuous H₂))
  have hF_neb := (TauCeti.mem_cuspFormCharSpace_iff_nebentypus (k : ℤ)
    (φ.toUnitHom * ψ_H.toUnitHom) F).mp hF_char
  have hH₂_neb := (TauCeti.mem_modFormCharSpace_iff_nebentypus ((k - j : ℕ) : ℤ)
    ψ_H.toUnitHom H₂).mp hH₂_char
  have h1_one : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 := fun x ↦ by
    rw [Subsingleton.elim x 1, map_one]
  have hΦ_gamma0 : ∀ {g : SL(2, ℤ)} (_ : g ∈ Gamma0 M) (w : ℍ), Φ (g • w) = Φ w := by
    intro g hg w
    set ug : (ZMod M)ˣ := (Gamma0Map M).toHomUnits ⟨g, hg⟩
    have hug_coe : (ug : ZMod M) = (g 1 1 : ZMod M) := by
      rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    have hFg : (⇑F ∣[(k : ℤ)] g) w =
        (((φ.toUnitHom * ψ_H.toUnitHom) ug : ℂˣ) : ℂ) * F w := by
      have h1 := congrFun (hF_neb ⟨g, hg⟩) w
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      exact h1
    have hH₂g : (⇑H₂ ∣[((k - j : ℕ) : ℤ)] g) w = ((ψ_H.toUnitHom ug : ℂˣ) : ℂ) * H₂ w := by
      have h1 := congrFun (hH₂_neb ⟨g, hg⟩) w
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      exact h1
    have hlat_g : ((fun u ↦ dampedLat W₀ j u (σ : ℂ)) ∣[(j : ℤ)] g) w =
        ((φ.toUnitHom ug : ℂˣ) : ℂ) * dampedLat W₀ j w (σ : ℂ) := by
      rw [dampedLat_slash_apply]
      dsimp only
      rw [dampedLat_def, dampedLat_def]
      have hsw : ∀ a : Fin 2 → ZMod M,
          shiftedWeight W₀ g a = ((φ.toUnitHom ug : ℂˣ) : ℂ) * W₀ a := fun a ↦ by
        have hch := TauCeti.EisensteinSeries.charWeight_vecMul_map_inv
          (1 : DirichletCharacter ℂ 1) φ (by simp : 1 * M ∣ M) hg a
        rw [h1_one, one_mul, ← hug_coe, ← MulChar.coe_toUnitHom] at hch
        exact hch
      simp_rw [hsw, mul_assoc, tsum_mul_left]
      ring
    have hGg : (G_σ ∣[(k : ℤ)] g) w =
        (((φ.toUnitHom * ψ_H.toUnitHom) ug : ℂˣ) : ℂ) * G_σ w := by
      have hk_eq : (k : ℤ) = (j : ℤ) + ((k - j : ℕ) : ℤ) := by omega
      have hsplit : (G_σ ∣[(k : ℤ)] g) w =
          ((fun u ↦ dampedLat W₀ j u (σ : ℂ)) ∣[(j : ℤ)] g) w *
            (⇑H₂ ∣[((k - j : ℕ) : ℤ)] g) w := by
        simp only [G_σ, ModularForm.SL_slash_apply]
        conv_lhs => rw [hk_eq, neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero g w)]
        ring
      rw [hsplit, hlat_g, hH₂g, MonoidHom.mul_apply, Units.val_mul]
      dsimp only [G_σ]
      ring
    change UpperHalfPlane.petersson (k : ℤ) ⇑F G_σ (g • w) =
      UpperHalfPlane.petersson (k : ℤ) ⇑F G_σ w
    rw [← UpperHalfPlane.petersson_slash_SL (k : ℤ) ⇑F G_σ g w]
    simp only [UpperHalfPlane.petersson, hFg, hGg, map_mul]
    calc (conj (((φ.toUnitHom * ψ_H.toUnitHom) ug : ℂˣ) : ℂ) * conj (F w)) *
          ((((φ.toUnitHom * ψ_H.toUnitHom) ug : ℂˣ) : ℂ) * G_σ w) * (w.im : ℂ) ^ (k : ℤ)
        = (conj (((φ.toUnitHom * ψ_H.toUnitHom) ug : ℂˣ) : ℂ) *
            (((φ.toUnitHom * ψ_H.toUnitHom) ug : ℂˣ) : ℂ)) *
            (conj (F w) * G_σ w * (w.im : ℂ) ^ (k : ℤ)) := by ring
      _ = conj (F w) * G_σ w * (w.im : ℂ) ^ (k : ℤ) := by
          rw [unit_complex_conj_mul_self (φ.toUnitHom * ψ_H.toUnitHom) ug, one_mul]
  have hΦ_wc : ∀ {β : SL(2, ℤ)} (_ : β ∈ (Gamma0 M).withCenter) (w : ℍ), Φ (β • w) = Φ w := by
    intro β hβ w
    rcases Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hβ with ⟨g, hg, rfl | rfl⟩
    · exact hΦ_gamma0 hg w
    · have hsm : (-g) • w = g • w := by
        rw [← UpperHalfPlane.pslMk_smul (-g) w, pslMk_neg g,
          UpperHalfPlane.pslMk_smul g w]
      rw [hsm]
      exact hΦ_gamma0 hg w
  have hK₀_delta : ∀ (c : G0Proj M ⧸ HInftyProj M) (w : ℍ),
      K₀ (cosetInv c • w) =
        conj (F w) *
          ((φ⁻¹ ((cosetInv c 1 1 : ℤ) : ZMod M) *
            ((((cosetInv c • w).im : ℝ) : ℂ) ^ (σ : ℂ)) *
            (UpperHalfPlane.denom (cosetInv c) w) ^ (-(j : ℤ))) * H₂ w) *
          (w.im : ℂ) ^ (k : ℤ) := fun c w ↦ by
    set mat : SL(2, ℤ) := cosetInv c
    have hmat : mat ∈ Gamma0 M := (Gamma0 M).inv_mem (cosetRepSL2_mem c)
    set umat : (ZMod M)ˣ := (Gamma0Map M).toHomUnits ⟨mat, hmat⟩
    have humat_coe : (umat : ZMod M) = (mat 1 1 : ZMod M) := by
      rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    have hFmat : (⇑F ∣[(k : ℤ)] mat) w =
        ((φ.toUnitHom umat : ℂ) * (ψ_H.toUnitHom umat : ℂ)) * F w := by
      have h1 := congrFun (hF_neb ⟨mat, hmat⟩) w
      simp only [Pi.smul_apply, smul_eq_mul, MonoidHom.mul_apply, Units.val_mul] at h1
      exact h1
    have hH₂mat : (⇑H₂ ∣[((k - j : ℕ) : ℤ)] mat) w = (ψ_H.toUnitHom umat : ℂ) * H₂ w := by
      have h1 := congrFun (hH₂_neb ⟨mat, hmat⟩) w
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      exact h1
    have hconj_φ : conj (φ.toUnitHom umat : ℂ) = φ⁻¹ (mat 1 1 : ZMod M) := by
      have h1 := unit_complex_conj_mul_self φ.toUnitHom umat
      rw [← humat_coe, MulChar.inv_apply_eq_inv', MulChar.coe_toUnitHom]
      exact eq_inv_of_mul_eq_one_left h1
    have hconj_ψ : conj (ψ_H.toUnitHom umat : ℂ) * (ψ_H.toUnitHom umat : ℂ) = 1 :=
      unit_complex_conj_mul_self ψ_H.toUnitHom umat
    have hk_eq : (k : ℤ) = (j : ℤ) + ((k - j : ℕ) : ℤ) := by omega
    dsimp only [K₀]
    rw [← UpperHalfPlane.petersson_slash_SL (k : ℤ) ⇑F
      (fun u ↦ (u.im : ℂ) ^ (σ : ℂ) * H₂ u) mat w]
    simp only [UpperHalfPlane.petersson, hFmat, ModularForm.SL_slash_apply]
    have hzpow : (UpperHalfPlane.denom mat w) ^ (-(k : ℤ)) =
        (UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
          (UpperHalfPlane.denom mat w) ^ (-((k - j : ℕ) : ℤ)) := by
      rw [hk_eq, neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero mat w)]
    rw [hzpow]
    have hrhs_H₂ : H₂ (mat • w) * (UpperHalfPlane.denom mat w) ^ (-((k - j : ℕ) : ℤ)) =
        (ψ_H.toUnitHom umat : ℂ) * H₂ w := by
      simpa only [ModularForm.SL_slash_apply] using hH₂mat
    calc conj ((φ.toUnitHom umat : ℂ) * (ψ_H.toUnitHom umat : ℂ) * F w) *
          ((((mat • w).im : ℂ) ^ (σ : ℂ) * H₂ (mat • w)) *
            ((UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
              (UpperHalfPlane.denom mat w) ^ (-((k - j : ℕ) : ℤ)))) *
          (w.im : ℂ) ^ (k : ℤ)
        = conj (φ.toUnitHom umat : ℂ) * conj (ψ_H.toUnitHom umat : ℂ) * conj (F w) *
            (((mat • w).im : ℂ) ^ (σ : ℂ) * (UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) *
              (H₂ (mat • w) * (UpperHalfPlane.denom mat w) ^ (-((k - j : ℕ) : ℤ)))) *
            (w.im : ℂ) ^ (k : ℤ) := by
          simp only [map_mul]
          ring
      _ = conj (φ.toUnitHom umat : ℂ) * (conj (ψ_H.toUnitHom umat : ℂ) * (ψ_H.toUnitHom umat : ℂ)) *
            conj (F w) *
            (((mat • w).im : ℂ) ^ (σ : ℂ) * (UpperHalfPlane.denom mat w) ^ (-(j : ℤ)) * H₂ w) *
            (w.im : ℂ) ^ (k : ℤ) := by
          rw [hrhs_H₂]
          ring
      _ = _ := by
          rw [hconj_ψ, mul_one, hconj_φ]
          ring
  have hΦ_series : ∀ w : ℍ,
      (Summable fun c : G0Proj M ⧸ HInftyProj M ↦ ‖K₀ (cosetInv c • w)‖) ∧
      Φ w = 2 * LSeries ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) *
        ∑' c : G0Proj M ⧸ HInftyProj M, K₀ (cosetInv c • w) := fun w ↦ by
    obtain ⟨hc_sum, hlat_eq⟩ := dampedLat_charWeight_eq_lseries_mul_tsum φ j hj hpar hσ1 w
    refine ⟨?_, ?_⟩
    · refine (hc_sum.mul_left (‖F w‖ * ‖H₂ w‖ * w.im ^ (k : ℤ))).congr fun c ↦ ?_
      rw [hK₀_delta c w]
      simp only [norm_mul, RCLike.norm_conj, Complex.norm_zpow,
        Complex.norm_real, Real.norm_of_nonneg w.im_pos.le]
      ring
    · dsimp only [Φ, UpperHalfPlane.petersson]
      rw [hlat_eq]
      simp_rw [hK₀_delta _ w]
      rw [tsum_mul_right, tsum_mul_left, tsum_mul_right]
      ring
  obtain ⟨hK₀_int, hK₀_strip_val⟩ := strip_petersson_im_cpow_eq hk hj hjk F H₂ hσ
  have hK₀_HInfty : ∀ (h : HInftyProj M) (z : ℍ), K₀ (h • z) = K₀ z := fun h z ↦ by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.2
    change K₀ ((((h : G0Proj M) : PSL(2, ℤ)) • z)) = K₀ z
    rw [← hn, T_G0Proj_zpow_smul]
    let A : SL(2, ℤ) := ModularGroup.T ^ n
    have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, n], ![0, 1]] :=
      ModularGroup.coe_T_zpow n
    have hTn : A ∈ Gamma1 M := by simp [Gamma1_mem, hA]
    have hsm : A • z = (n : ℝ) +ᵥ z := by
      rw [← UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
        TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]
    have hdenA : UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z = 1 := by
      simp [UpperHalfPlane.denom, hA]
    have hF_per : F ((n : ℝ) +ᵥ z) = F z := by
      have h1 := congrFun (SlashInvariantFormClass.SL_slash_eq F A hTn) z
      rwa [ModularForm.SL_slash_apply, hsm, hdenA, _root_.one_zpow, mul_one] at h1
    have hH₂_per : H₂ ((n : ℝ) +ᵥ z) = H₂ z := by
      have h1 := congrFun (SlashInvariantFormClass.SL_slash_eq H₂ A hTn) z
      rwa [ModularForm.SL_slash_apply, hsm, hdenA, _root_.one_zpow, mul_one] at h1
    simp [K₀, UpperHalfPlane.petersson, hF_per, hH₂_per, UpperHalfPlane.vadd_im]
  let hFD_G0 : IsFundamentalDomain (G0Proj M) (gamma0Domain M) (volume : Measure ℍ) :=
    ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma0 M)
  let hFD_H : IsFundamentalDomain (HInftyProj M)
      (⋃ c : G0Proj M ⧸ HInftyProj M, ((c.out : G0Proj M))⁻¹ • gamma0Domain M)
      (volume : Measure ℍ) :=
    hFD_G0.subgroup_iUnion_out_inv_smul (HInftyProj M)
  have hsmul_c : ∀ (c : G0Proj M ⧸ HInftyProj M) (w : ℍ),
      cosetInv c • w = ((c.out : G0Proj M))⁻¹ • w := fun c w ↦ by
    change cosetInv c • w = ((((c.out : G0Proj M)⁻¹ : G0Proj M) : PSL(2, ℤ)) • w)
    have hmk : (QuotientGroup.mk (cosetInv c) : PSL(2, ℤ)) =
        (((c.out : G0Proj M)⁻¹ : G0Proj M) : PSL(2, ℤ)) := by
      dsimp only [cosetInv]
      rw [QuotientGroup.mk_inv, cosetRepSL2_mk_eq c, Subgroup.coe_inv]
    rw [← hmk, UpperHalfPlane.pslMk_smul]
  have haedisj : Pairwise fun c₁ c₂ : G0Proj M ⧸ HInftyProj M ↦ AEDisjoint (volume : Measure ℍ)
      (((c₁.out : G0Proj M))⁻¹ • gamma0Domain M) (((c₂.out : G0Proj M))⁻¹ • gamma0Domain M) :=
    fun c₁ c₂ hne ↦ hFD_G0.aedisjoint fun hinv ↦ hne <| by
      rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, inv_injective hinv]
  have hK₀_c_cont : ∀ c : G0Proj M ⧸ HInftyProj M,
      Continuous fun w : ℍ ↦ K₀ (cosetInv c • w) := fun c ↦
    hK₀_cont.comp (show Continuous fun w : ℍ ↦ mapGL ℝ (cosetInv c) • w from
      continuous_const_smul _)
  have hlint_sum : (∑' c : G0Proj M ⧸ HInftyProj M,
      ∫⁻ w in gamma0Domain M, ‖K₀ (cosetInv c • w)‖ₑ) =
      ∫⁻ z in openUnitStrip, ‖K₀ z‖ₑ := by
    have hc_lint : ∀ c : G0Proj M ⧸ HInftyProj M,
        ∫⁻ w in gamma0Domain M, ‖K₀ (cosetInv c • w)‖ₑ =
          ∫⁻ z in ((c.out : G0Proj M))⁻¹ • gamma0Domain M, ‖K₀ z‖ₑ := fun c ↦ by
      simp_rw [hsmul_c c]
      rw [(measurePreserving_smul ((c.out : G0Proj M))⁻¹ (volume : Measure ℍ)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z ↦ ‖K₀ z‖ₑ) (gamma0Domain M), Set.image_smul]
    simp_rw [hc_lint]
    rw [← lintegral_iUnion₀
      (fun c ↦ (measurableSet_gamma0Domain M).nullMeasurableSet.smul _) haedisj]
    exact hFD_H.setLIntegral_eq (isFundamentalDomain_openUnitStrip M) (fun z ↦ ‖K₀ z‖ₑ)
      fun h z ↦ by rw [hK₀_HInfty h z]
  have hlint_ne_top : (∑' c : G0Proj M ⧸ HInftyProj M,
      ∫⁻ w in gamma0Domain M, ‖K₀ (cosetInv c • w)‖ₑ) ≠ ⊤ := by
    rw [hlint_sum]
    exact hK₀_int.2.ne
  have htsum_int_G0 : IntegrableOn
      (fun w : ℍ ↦ ∑' c : G0Proj M ⧸ HInftyProj M, K₀ (cosetInv c • w))
      (gamma0Domain M) volume := by
    refine ⟨(Measurable.tsum fun c ↦ (hK₀_c_cont c).measurable).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    have hle : (∫⁻ w in gamma0Domain M,
        ‖∑' c : G0Proj M ⧸ HInftyProj M, K₀ (cosetInv c • w)‖ₑ) ≤
        ∑' c : G0Proj M ⧸ HInftyProj M,
          ∫⁻ w in gamma0Domain M, ‖K₀ (cosetInv c • w)‖ₑ := by
      rw [← lintegral_tsum fun c ↦ (hK₀_c_cont c).measurable.eNorm.aemeasurable]
      refine lintegral_mono fun w ↦ ?_
      have hnw : ‖∑' c, K₀ (cosetInv c • w)‖ ≤ ∑' c, ‖K₀ (cosetInv c • w)‖ :=
        norm_tsum_le_tsum_norm (hΦ_series w).1
      calc ‖∑' c, K₀ (cosetInv c • w)‖ₑ
          = ENNReal.ofReal ‖∑' c, K₀ (cosetInv c • w)‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (∑' c, ‖K₀ (cosetInv c • w)‖) := ENNReal.ofReal_le_ofReal hnw
        _ = ∑' c, ENNReal.ofReal ‖K₀ (cosetInv c • w)‖ :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hΦ_series w).1
        _ = ∑' c, ‖K₀ (cosetInv c • w)‖ₑ :=
            tsum_congr fun _ ↦ ofReal_norm _
    exact hle.trans_lt hlint_ne_top.lt_top
  have hΦ_int_G0 : IntegrableOn Φ (gamma0Domain M) volume :=
    IntegrableOn.congr_fun
      (htsum_int_G0.const_mul (2 * LSeries ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ))))
      (fun w _ ↦ (hΦ_series w).2.symm) (measurableSet_gamma0Domain M)
  have hK₀_int_H : IntegrableOn K₀
      (⋃ c : G0Proj M ⧸ HInftyProj M, ((c.out : G0Proj M))⁻¹ • gamma0Domain M) volume :=
    (hFD_H.integrableOn_iff (isFundamentalDomain_openUnitStrip M) hK₀_HInfty).mpr hK₀_int
  refine ⟨hΦ_wc, hΦ_int_G0, ?_⟩
  have hcongr_Φ : EqOn Φ
      (fun w ↦ 2 * LSeries ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) *
        ∑' c : G0Proj M ⧸ HInftyProj M, K₀ (cosetInv c • w))
      (gamma0Domain M) := fun w _ ↦ (hΦ_series w).2
  rw [setIntegral_congr_fun (measurableSet_gamma0Domain M) hcongr_Φ,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_tsum
      (fun c ↦ (hK₀_c_cont c).aestronglyMeasurable.restrict) hlint_ne_top,
    ← hK₀_strip_val]
  congr 1
  have hc_int_eq : ∀ c : G0Proj M ⧸ HInftyProj M,
      (∫ w in gamma0Domain M, K₀ (cosetInv c • w)) =
        ∫ z in ((c.out : G0Proj M))⁻¹ • gamma0Domain M, K₀ z := fun c ↦ by
    simp_rw [hsmul_c c]
    rw [← Set.image_smul,
      (measurePreserving_smul ((c.out : G0Proj M))⁻¹ (volume : Measure ℍ)).setIntegral_image_emb
        (measurableEmbedding_const_smul _) K₀ (gamma0Domain M)]
  simp_rw [hc_int_eq]
  rw [← MeasureTheory.integral_iUnion_ae
    (fun c ↦ (measurableSet_gamma0Domain M).nullMeasurableSet.smul _) haedisj hK₀_int_H]
  exact hFD_H.setIntegral_eq (isFundamentalDomain_openUnitStrip M) hK₀_HInfty

private lemma coset_sum_fd_eq_relIndex_mul_gamma0Domain {M : ℕ} [NeZero M] {Φ : ℍ → ℂ}
    (hΦ_wc : ∀ {β : SL(2, ℤ)}, β ∈ (Gamma0 M).withCenter → ∀ w : ℍ, Φ (β • w) = Φ w)
    (hΦ_int_G0 : IntegrableOn Φ (gamma0Domain M) volume) :
    (∑ q : SL(2, ℤ) ⧸ (Gamma1 M).withCenter, ∫ τ in ModularGroup.fd, Φ ((q.out)⁻¹ • τ)) =
      (((Gamma1 M).withCenter.relIndex (Gamma0 M).withCenter : ℕ) : ℂ) *
        ∫ w in gamma0Domain M, Φ w := by
  have hwc : (Gamma1 M).withCenter ≤ (Gamma0 M).withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨(Gamma1_in_Gamma0 M).trans (Gamma0 M).le_withCenter,
      (Gamma0 M).center_le_withCenter⟩
  let : Fintype
      ((Gamma0 M).withCenter ⧸ (Gamma1 M).withCenter.subgroupOf (Gamma0 M).withCenter) :=
    Fintype.ofFinite _
  have hquot_pt : ∀ (p : SL(2, ℤ) ⧸ (Gamma0 M).withCenter)
      (i : (Gamma0 M).withCenter ⧸ (Gamma1 M).withCenter.subgroupOf (Gamma0 M).withCenter)
      (τ : ℍ),
      Φ ((((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹ • τ) =
        Φ ((p.out)⁻¹ • τ) := by
    intro p i τ
    induction i using QuotientGroup.induction_on with
    | H γ =>
      set q : SL(2, ℤ) ⧸ (Gamma1 M).withCenter :=
        (Subgroup.quotientEquivProdOfLE hwc).symm (p, QuotientGroup.mk γ)
      have hq_eq : q = QuotientGroup.mk (p.out * (γ : SL(2, ℤ))) := rfl
      have hmem1 : (q.out)⁻¹ * (p.out * (γ : SL(2, ℤ))) ∈ (Gamma1 M).withCenter :=
        QuotientGroup.eq.mp ((Quotient.out_eq q).trans hq_eq)
      have hβ : (q.out)⁻¹ * p.out ∈ (Gamma0 M).withCenter := by
        have h1 : (q.out)⁻¹ * p.out =
            ((q.out)⁻¹ * (p.out * (γ : SL(2, ℤ)))) * ((γ : SL(2, ℤ)))⁻¹ := by
          rw [mul_assoc (q.out)⁻¹, mul_inv_cancel_right]
        rw [h1]
        exact (Gamma0 M).withCenter.mul_mem (hwc hmem1) ((Gamma0 M).withCenter.inv_mem γ.2)
      have hmul_smul : (q.out)⁻¹ • τ = ((q.out)⁻¹ * p.out) • ((p.out)⁻¹ • τ) := by
        rw [← mul_smul, mul_inv_cancel_right]
      rw [hmul_smul]
      exact hΦ_wc hβ _
  rw [← (Subgroup.quotientEquivProdOfLE hwc).symm.sum_comp, Fintype.sum_prod_type]
  have hinner_p : ∀ p : SL(2, ℤ) ⧸ (Gamma0 M).withCenter,
      (∑ i : (Gamma0 M).withCenter ⧸ (Gamma1 M).withCenter.subgroupOf (Gamma0 M).withCenter,
        ∫ τ in ModularGroup.fd,
          Φ ((((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹ • τ)) =
      (((Gamma1 M).withCenter.relIndex (Gamma0 M).withCenter : ℕ) : ℂ) *
        ∫ w in ((p.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ), Φ w := fun p ↦ by
    have hconst_i : ∀ i, (∫ τ in ModularGroup.fd,
        Φ ((((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹ • τ)) =
        ∫ τ in ModularGroup.fd, Φ ((p.out)⁻¹ • τ) := fun i ↦
      setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hquot_pt p i τ
    simp_rw [hconst_i]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.relIndex,
      Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    congr 1
    rw [setIntegral_congr_set ModularGroup.fd_ae_eq_fdo, ← Set.image_smul,
      (measurePreserving_smul ((p.out : SL(2, ℤ)))⁻¹ (volume : Measure ℍ)).setIntegral_image_emb
        (measurableEmbedding_const_smul _) Φ ModularGroup.fdo]
  simp_rw [hinner_p]
  rw [← Finset.mul_sum]
  congr 1
  have hbi : gamma0Domain M =
      ⋃ p ∈ (Finset.univ : Finset (SL(2, ℤ) ⧸ (Gamma0 M).withCenter)),
        ((p.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ) := by
    simp [gamma0Domain]
  rw [hbi]
  exact (MeasureTheory.integral_biUnion_finset Finset.univ
    (fun p _ ↦ (ModularGroup.isOpen_smul_fdo (p.out)⁻¹).measurableSet)
    (fun p _ q _ hne ↦ pairwise_disjoint_gamma0Domain_pieces M hne)
    (fun p _ ↦ hΦ_int_G0.mono_set fun _ hz ↦ Set.mem_iUnion.mpr ⟨p, hz⟩)).symm

private lemma petersson_dampedEisenstein_slash_eq {M : ℕ} [NeZero M] {k j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k - 1)
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    (W₀ : (Fin 2 → ZMod M) → ℂ) (hsum_W₀ : ∑ a, W₀ a = 0)
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ))
    {σ : ℝ} (hσ1 : 1 < σ) (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.petersson (k : ℤ) (⇑F ∣[(k : ℤ)] γ)
        (fun z ↦ dampedEisenstein (shiftedWeight W₀ γ) j z (σ : ℂ) *
          (⇑H₂ ∣[((k - j : ℕ) : ℤ)] γ) z) τ =
      UpperHalfPlane.petersson (k : ℤ) ⇑F
        (fun z ↦ dampedLat W₀ j z (σ : ℂ) * H₂ z) (γ • τ) := by
  have hsw0 : ∑ a, shiftedWeight W₀ γ a = 0 := by rw [sum_shiftedWeight, hsum_W₀]
  have hdE : ∀ z : ℍ, dampedEisenstein (shiftedWeight W₀ γ) j z (σ : ℂ) =
      ((fun u ↦ dampedLat W₀ j u (σ : ℂ)) ∣[(j : ℤ)] γ) z := fun z ↦ by
    rw [dampedEisenstein_eq_dampedLat (shiftedWeight W₀ γ) hsw0 j hj z
      (by simpa using hσ1), dampedLat_slash_apply]
  have hmul_slash : ∀ z : ℍ,
      ((fun u ↦ dampedLat W₀ j u (σ : ℂ)) ∣[(j : ℤ)] γ) z *
        (⇑H₂ ∣[((k - j : ℕ) : ℤ)] γ) z =
        ((fun u ↦ dampedLat W₀ j u (σ : ℂ) * H₂ u) ∣[(k : ℤ)] γ) z := fun z ↦ by
    have hk_eq : (k : ℤ) = (j : ℤ) + ((k - j : ℕ) : ℤ) := by omega
    simp only [ModularForm.SL_slash_apply]
    conv_rhs => rw [hk_eq, neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero γ z)]
    ring
  have hfun : (fun z ↦ dampedEisenstein (shiftedWeight W₀ γ) j z (σ : ℂ) *
      (⇑H₂ ∣[((k - j : ℕ) : ℤ)] γ) z) =
      ((fun u ↦ dampedLat W₀ j u (σ : ℂ) * H₂ u) ∣[(k : ℤ)] γ) :=
    funext fun z ↦ by rw [hdE z, hmul_slash z]
  rw [hfun]
  exact UpperHalfPlane.petersson_slash_SL (k : ℤ) ⇑F
    (fun u ↦ dampedLat W₀ j u (σ : ℂ) * H₂ u) γ τ

/-- Exact Rankin–Selberg unfolding of `dampedCosetIntegral` on the real half-line
$\sigma > 2 k + 2$ into the index factor $[\Gamma_0(M)^{\pm} : \Gamma_1(M)^{\pm}]$, the auxiliary
Dirichlet series $L(\varphi^{-1}, j + 2\sigma)$, and the Mellin–Dirichlet convolution series. -/
theorem dampedCosetIntegral_real_unfold {M : ℕ} [NeZero M] {k j : ℕ}
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k - 1)
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    (φ : DirichletCharacter ℂ M) (hφ1 : φ ≠ 1) (hpar : φ (-1) = (-1 : ℂ) ^ j)
    (ψ_H : DirichletCharacter ℂ M)
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ))
    (hF_char : F ∈ TauCeti.cuspFormCharSpace (k : ℤ) (φ.toUnitHom * ψ_H.toUnitHom))
    (hH₂_char : H₂ ∈ TauCeti.modFormCharSpace ((k - j : ℕ) : ℤ) ψ_H.toUnitHom)
    {σ : ℝ} (hσ : 2 * (k : ℝ) + 2 < σ) :
    dampedCosetIntegral F
        (TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ)
        j H₂ (σ : ℂ) =
      2 * (((Gamma1 M).withCenter.relIndex (Gamma0 M).withCenter : ℕ) : ℂ) *
        LSeries ↗(φ⁻¹) ((j : ℂ) + 2 * (σ : ℂ)) *
        ((4 * Real.pi : ℝ) : ℂ) ^ (-(((k - 1 : ℕ) : ℂ) + (σ : ℂ))) *
        Complex.Gamma (((k - 1 : ℕ) : ℂ) + (σ : ℂ)) *
        LSeries (fun n ↦ conj ((qExpansion 1 F).coeff n) * (qExpansion 1 H₂).coeff n)
          (((k - 1 : ℕ) : ℂ) + (σ : ℂ)) := by
  set W₀ := TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ
  have hσ1 : 1 < σ := by
    linarith
  have hsum_W₀ : ∑ a, W₀ a = 0 :=
    TauCeti.EisensteinSeries.sum_charWeight_eq_zero (1 : DirichletCharacter ℂ 1) φ
      (by simp : 1 * M ∣ M) (Or.inr hφ1)
  obtain ⟨hΦ_wc, hΦ_int_G0, hΦ_G0_val⟩ :=
    gamma0_petersson_dampedLat_unfold hk hj hjk F φ hpar ψ_H H₂ hF_char hH₂_char hσ
  rw [dampedCosetIntegral_def]
  have hsum_q : (∑ q : SL(2, ℤ) ⧸ (Gamma1 M).withCenter,
      ∫ τ in ModularGroup.fd,
        UpperHalfPlane.petersson (k : ℤ) (⇑F ∣[(k : ℤ)] (q.out)⁻¹)
          (fun z ↦ dampedEisenstein (shiftedWeight W₀ (q.out)⁻¹) j z (σ : ℂ) *
            (⇑H₂ ∣[((k - j : ℕ) : ℤ)] (q.out)⁻¹) z) τ) =
      ∑ q : SL(2, ℤ) ⧸ (Gamma1 M).withCenter, ∫ τ in ModularGroup.fd,
        UpperHalfPlane.petersson (k : ℤ) ⇑F
          (fun z ↦ dampedLat W₀ j z (σ : ℂ) * H₂ z) ((q.out)⁻¹ • τ) :=
    Finset.sum_congr rfl fun q _ ↦
      setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet
        fun τ _ ↦ petersson_dampedEisenstein_slash_eq hj hjk F W₀ hsum_W₀ H₂ hσ1 (q.out)⁻¹ τ
  rw [hsum_q, coset_sum_fd_eq_relIndex_mul_gamma0Domain hΦ_wc hΦ_int_G0, hΦ_G0_val]
  ring

end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
