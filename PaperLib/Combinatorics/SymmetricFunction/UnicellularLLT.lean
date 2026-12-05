/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.UnicellularLLTSymmetry
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SymmetricFunction.Jack.ThomaBase
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Palindromicity, $\omega$-Duality, and Linear-Relation Transfer for Unicellular LLT Functions

Building on the symmetry and Carlsson--Mellit plethystic identity for
`SimpleGraph.IsNaturalUnitInterval.unicellularLLTSymFun`, this module establishes:

1. **Palindromicity** of the chromatic quasisymmetric function:
   $q^{|E|} X_G(X; q^{-1}) = X_G(X; q)$ whenever $q q^{-1} = 1$.
2. **$\omega$-duality** of the unicellular LLT symmetric function:
   $\omega(L_G(X; q)) = q^{|E|} L_G(X; q^{-1})$.
3. **Linear-relation transfer**: any homogeneous $R$-linear relation among chromatic
   quasisymmetric functions of natural unit-interval graphs lifts verbatim to their unicellular
   LLT symmetric functions over an integral-domain $\mathbb{Q}$-algebra when $q^k \ne 1$ for
   all $k \ge 1$.

## Main declarations

- `SimpleGraph.IsNaturalUnitInterval.chromaticSymFun_palindromic`
- `SimpleGraph.IsNaturalUnitInterval.omega_unicellularLLTSymFun`
- `SimpleGraph.IsNaturalUnitInterval.sum_smul_unicellularLLTSymFun_eq_zero_of_chromaticSymFun`
-/

public section

namespace SimpleGraph

open DirectSum Finset MvPolynomial TauCeti

section Helpers

private theorem chromaticQuasisymPoly_eq_filter {V : Type*} [Fintype V] [Preorder V]
    (R : Type*) [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) [Fintype (V → Fin M)]
    [DecidablePred fun κ : V → Fin M ↦ ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v] :
    G.chromaticQuasisymPoly R q M =
      ∑ κ ∈ (Finset.univ : Finset (V → Fin M)).filter
          (fun κ : V → Fin M ↦ ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v),
        (q ^ G.coloringAscents κ) • coloringMonomial R κ := by
  rw [chromaticQuasisymPoly_def]
  congr 1
  ext κ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private abbrev QRat : Type := RatFunc ℚ

private noncomputable def qX : QRat := RatFunc.X

private theorem qX_eq : qX = algebraMap (Polynomial ℚ) QRat Polynomial.X :=
  RatFunc.algebraMap_X.symm

private theorem qX_ne_zero : qX ≠ 0 := RatFunc.X_ne_zero

private theorem qX_pow_injective : Function.Injective (fun n : ℕ ↦ qX ^ n) := by
  intro a b hab
  dsimp only at hab
  rw [qX_eq, ← map_pow, ← map_pow] at hab
  have hpoly := IsFractionRing.injective (Polynomial ℚ) QRat hab
  simpa using congrArg Polynomial.natDegree hpoly

private theorem qX_pow_ne_one {k : ℕ} (hk : k ≠ 0) : qX ^ k ≠ 1 := fun h ↦
  hk (qX_pow_injective (by simpa using h))

private theorem laurentToQRat_injective :
    Function.Injective
      (TauCeti.laurentEval (R := ℤ) (Units.mk0 qX qX_ne_zero)).toRingHom := by
  let u : QRatˣ := Units.mk0 qX qX_ne_zero
  let φ : LaurentPolynomial ℤ →+* QRat := (TauCeti.laurentEval (R := ℤ) u).toRingHom
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_contra hne
  let k : ℕ := p.coeff.support.sup Int.natAbs
  let qpoly : Polynomial ℚ :=
    ∑ m ∈ p.coeff.support, Polynomial.C ((p.coeff m : ℚ)) * Polynomial.X ^ (m + k).toNat
  have hmap : algebraMap (Polynomial ℚ) QRat qpoly = qX ^ k * φ p := by
    have hp_sum : p = ∑ m ∈ p.coeff.support,
        LaurentPolynomial.C (p.coeff m) * LaurentPolynomial.T m := by
      ext a
      simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
      simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
      rw [Finset.sum_apply', Finset.sum_eq_single a, Finsupp.single_eq_same]
      · intro b _ hb
        exact Finsupp.single_eq_of_ne' hb
      · intro ha
        rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp ha]
    have hφ_sum : φ p = ∑ m ∈ p.coeff.support,
        algebraMap ℚ QRat (p.coeff m : ℚ) * (u ^ m : QRat) := by
      conv_lhs => rw [hp_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul]
      change TauCeti.laurentEval (R := ℤ) u (LaurentPolynomial.C (p.coeff m)) *
          TauCeti.laurentEval (R := ℤ) u (LaurentPolynomial.T m) = _
      rw [AlgHom.apply_laurentPolynomial_C, TauCeti.laurentEval_T, eq_intCast (algebraMap ℤ QRat),
        ← map_intCast (algebraMap ℚ QRat), Units.val_zpow_eq_zpow_val]
    rw [hφ_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m.natAbs ≤ k := Finset.le_sup hm
    have hnonneg : 0 ≤ m + (k : ℤ) := by omega
    have htoNat : ((m + (k : ℤ)).toNat : ℤ) = m + k := Int.toNat_of_nonneg hnonneg
    rw [map_mul, map_pow, ← qX_eq, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) QRat,
      ← Polynomial.algebraMap_eq]
    have hu_pow : qX ^ (k : ℤ) * (u ^ m : QRat) = qX ^ (m + (k : ℤ)).toNat := by
      have hu : (u : QRat) = qX := rfl
      conv_lhs => rw [hu, ← zpow_add₀ qX_ne_zero, add_comm, ← htoNat, zpow_natCast]
    rw [← zpow_natCast qX k, mul_left_comm, hu_pow]
  rw [hp, mul_zero] at hmap
  have hq0 : qpoly = 0 :=
    IsFractionRing.injective (Polynomial ℚ) QRat (hmap.trans (map_zero _).symm)
  have hcoeff_ne : p.coeff ≠ 0 :=
    fun h ↦ hne (LaurentPolynomial.ext fun a ↦ congrFun (congrArg DFunLike.coe h) a)
  obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr hcoeff_ne
  have hm₀_nonneg : 0 ≤ m₀ + (k : ℤ) := by have : m₀.natAbs ≤ k := Finset.le_sup hm₀; omega
  have hcoeff0 : qpoly.coeff (m₀ + k).toNat = (p.coeff m₀ : ℚ) := by
    have hcoeff_sum : qpoly.coeff (m₀ + k).toNat =
        ∑ m ∈ p.coeff.support,
          (Polynomial.C (p.coeff m : ℚ) * Polynomial.X ^ (m + k).toNat).coeff (m₀ + k).toNat :=
      map_sum (Polynomial.lcoeff ℚ (m₀ + k).toNat) _ _
    rw [hcoeff_sum, Finset.sum_eq_single m₀]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
    · intro m hm hne_m
      have hm_nonneg : 0 ≤ m + (k : ℤ) := by have : m.natAbs ≤ k := Finset.le_sup hm; omega
      have hne_nat : (m + (k : ℤ)).toNat ≠ (m₀ + (k : ℤ)).toNat := fun h ↦
        hne_m (by have h1 := congrArg Int.ofNat h; omega)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h
      · exact absurd h hne_nat.symm
      · exact mul_zero _
    · intro hnot; exact False.elim (hnot hm₀)
  rw [hq0, Polynomial.coeff_zero] at hcoeff0
  have h0 : p.coeff m₀ = 0 := Int.cast_eq_zero.mp hcoeff0.symm
  exact Finsupp.mem_support_iff.mp hm₀ h0

end Helpers

section PalindromicityAndDuality

/-- **Palindromicity of $X_G(X; q)$**: for every finite natural unit-interval graph $G$ and
$q, q^{-1}$ with $q q^{-1} = 1$, $q^{|E|} X_G(X; q^{-1}) = X_G(X; q)$. -/
theorem IsNaturalUnitInterval.chromaticSymFun_palindromic {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommRing R] {q qInv : R} (hq : q * qInv = 1)
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsNaturalUnitInterval) :
    q ^ G.edgeFinset.card • hG.chromaticSymFun R qInv = hG.chromaticSymFun R q := by
  classical
  refine TauCeti.SymmetricFunction.ext_specialization fun M ↦ ?_
  rw [map_smul, IsNaturalUnitInterval.specialization_chromaticSymFun,
    IsNaturalUnitInterval.specialization_chromaticSymFun]
  have hrev_sym : MvPolynomial.rename Fin.revPerm (G.chromaticQuasisymPoly R q M) =
      G.chromaticQuasisymPoly R q M :=
    hG.chromaticQuasisymPoly_isSymmetric R q M Fin.revPerm
  rw [← hrev_sym, chromaticQuasisymPoly_eq_filter R qInv G M,
    chromaticQuasisymPoly_eq_filter R q G M, Finset.smul_sum, map_sum]
  refine Finset.sum_bij (fun κ _ ↦ Fin.rev ∘ κ) ?_ ?_ ?_ ?_
  · intro κ hκ
    rw [Finset.mem_filter] at hκ ⊢
    exact ⟨Finset.mem_univ _, fun u v huv h ↦ hκ.2 huv (Fin.rev_injective h)⟩
  · intro κ₁ _ κ₂ _ h
    funext v
    exact Fin.rev_injective (congrFun h v)
  · intro κ' hκ'
    rw [Finset.mem_filter] at hκ'
    refine ⟨Fin.rev ∘ κ', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun u v huv h ↦ hκ'.2 huv (Fin.rev_injective h)⟩, ?_⟩
    funext v; simp
  · intro κ hκ
    rw [Finset.mem_filter] at hκ
    have hasc_sum : G.coloringAscents κ + G.coloringAscents (Fin.rev ∘ κ) = G.edgeFinset.card := by
      let E := (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2
      have hE_card : E.card = G.edgeFinset.card := by
        refine Finset.card_bij (fun p _ ↦ s(p.1, p.2))
          (fun p hp ↦ G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2)
          (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact absurd (lt_trans (Finset.mem_filter.mp h₁).2.1
                (Finset.mem_filter.mp h₂).2.1) (lt_irrefl _))
          fun e he ↦ by
            induction e using Sym2.ind with
            | _ u v =>
              rw [G.mem_edgeFinset] at he
              rcases lt_trichotomy u v with hlt | rfl | hgt
              · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he⟩, rfl⟩
              · exact (G.loopless.irrefl _ he).elim
              · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, he.symm⟩,
                  Sym2.eq_swap⟩
      have hEpart : E = E.filter (fun p ↦ κ p.1 < κ p.2) ∪
          E.filter (fun p ↦ κ p.2 < κ p.1) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy (κ p.1) (κ p.2) with hlt | heq | hgt
          · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
          · exact (hκ.2 h2 heq).elim
          · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hEdisj : Disjoint (E.filter fun p ↦ κ p.1 < κ p.2)
          (E.filter fun p ↦ κ p.2 < κ p.1) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← hE_card, hEpart, Finset.card_union_of_disjoint hEdisj,
        coloringAscents_def, coloringAscents_def]
      congr 1
      · congr 1; ext p; simp [E]; tauto
      · congr 1; ext p; simp [E, Fin.rev_lt_rev]; tauto
    have hpow : q ^ G.edgeFinset.card * qInv ^ G.coloringAscents κ =
        q ^ G.coloringAscents (Fin.rev ∘ κ) := by
      have h1 : q ^ G.edgeFinset.card =
          q ^ G.coloringAscents (Fin.rev ∘ κ) * q ^ G.coloringAscents κ := by
        rw [← pow_add, add_comm, hasc_sum]
      calc q ^ G.edgeFinset.card * qInv ^ G.coloringAscents κ
          = q ^ G.coloringAscents (Fin.rev ∘ κ) * (q * qInv) ^ G.coloringAscents κ := by
            rw [h1, mul_pow, mul_assoc]
        _ = q ^ G.coloringAscents (Fin.rev ∘ κ) := by rw [hq, one_pow, mul_one]
    have hmon : MvPolynomial.rename Fin.revPerm (coloringMonomial R (Fin.rev ∘ κ)) =
        coloringMonomial R κ := by
      simp [coloringMonomial_def, map_prod]
    rw [map_smul, hmon, smul_smul, hpow]

/-- **$\omega$-duality for unicellular LLT symmetric functions**: for every finite natural
unit-interval graph $G$ and $q, q^{-1}$ with $q q^{-1} = 1$,
\[
  \omega(L_G(X; q)) = q^{|E|} L_G(X; q^{-1}).
\] -/
theorem IsNaturalUnitInterval.omega_unicellularLLTSymFun {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommRing R] {q qInv : R} (hq : q * qInv = 1) {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsNaturalUnitInterval) :
    TauCeti.SymmetricFunction.omega R (hG.unicellularLLTSymFun R q) =
      q ^ G.edgeFinset.card • hG.unicellularLLTSymFun R qInv := by
  have hQRat :
      TauCeti.SymmetricFunction.omega QRat (hG.unicellularLLTSymFun QRat qX) =
        qX ^ G.edgeFinset.card • hG.unicellularLLTSymFun QRat qX⁻¹ := by
    have hq_comm :
        TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX =
          (TauCeti.SymmetricFunction.omega QRat).toAlgHom.comp
            ((TauCeti.SymmetricFunction.scaleAlgEnd QRat (-qX)).comp
              (TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX⁻¹)) := by
      rw [PaperLib.SymmetricFunction.algHom_ext_psum]
      intro k hk
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        TauCeti.SymmetricFunction.qSubOnePlethysm_of_stablePsum,
        TauCeti.SymmetricFunction.scaleAlgEnd_of, map_smul,
        TauCeti.SymmetricFunction.omega_of_stablePsum, smul_smul]
      congr 1
      have hpow1 : (-1 : QRat) ^ (k - 1) * (-qX) ^ k = -qX ^ k := by
        rw [neg_pow qX k, ← mul_assoc, ← pow_add, show k - 1 + k = 2 * k - 1 by omega]
        have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
        rw [hodd.neg_one_pow]
        ring
      calc qX ^ k - 1
          = (qX⁻¹ ^ k - 1) * (-qX ^ k) := by
              rw [inv_pow, mul_neg, sub_mul, inv_mul_cancel₀ (pow_ne_zero _ qX_ne_zero), one_mul]
              ring
        _ = (qX⁻¹ ^ k - 1) * ((-1) ^ (k - 1) * (-qX) ^ k) := by rw [hpow1]
        _ = (qX⁻¹ ^ k - 1) * (-qX) ^ k * (-1) ^ (k - 1) := by ring
    have hq_omega_comm : ∀ x : TauCeti.SymmetricFunction QRat,
        TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX (TauCeti.SymmetricFunction.omega QRat x) =
          TauCeti.SymmetricFunction.omega QRat
            (TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX x) := by
      intro x
      have halg : (TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX).comp
            (TauCeti.SymmetricFunction.omega QRat).toAlgHom =
          (TauCeti.SymmetricFunction.omega QRat).toAlgHom.comp
            (TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX) := by
        rw [PaperLib.SymmetricFunction.algHom_ext_psum]
        intro k hk
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          TauCeti.SymmetricFunction.omega_of_stablePsum,
          TauCeti.SymmetricFunction.qSubOnePlethysm_of_stablePsum, map_smul]
        rw [smul_comm]
      exact AlgHom.congr_fun halg x
    apply TauCeti.SymmetricFunction.qSubOnePlethysm_injective (fun _ hk ↦ qX_pow_ne_one hk)
    rw [hq_omega_comm, IsNaturalUnitInterval.qSubOnePlethysm_unicellularLLTSymFun, map_smul,
      map_smul (TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX)]
    have hrhs := AlgHom.congr_fun hq_comm (hG.unicellularLLTSymFun QRat qX⁻¹)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hrhs
    rw [hrhs, IsNaturalUnitInterval.qSubOnePlethysm_unicellularLLTSymFun, map_smul]
    conv_rhs =>
      rw [IsNaturalUnitInterval.chromaticSymFun_def,
        TauCeti.SymmetricFunction.scaleAlgEnd_of, ← IsNaturalUnitInterval.chromaticSymFun_def]
    rw [map_smul, smul_smul, map_smul, smul_smul]
    have hmul : (-qX) ^ Fintype.card V * (qX⁻¹ - 1) ^ Fintype.card V =
        (qX - 1) ^ Fintype.card V := by
      rw [← mul_pow, neg_mul, mul_sub, mul_one, mul_inv_cancel₀ qX_ne_zero]
      ring_nf
    rw [mul_assoc, mul_comm ((qX⁻¹ - 1) ^ Fintype.card V), hmul,
      mul_comm (qX ^ G.edgeFinset.card), ← smul_smul]
    conv_rhs =>
      rw [← map_smul (TauCeti.SymmetricFunction.omega QRat),
        IsNaturalUnitInterval.chromaticSymFun_palindromic QRat (mul_inv_cancel₀ qX_ne_zero) hG]
  let uQRat : QRatˣ := Units.mk0 qX qX_ne_zero
  let emb : LaurentPolynomial ℤ →+* QRat := (TauCeti.laurentEval (R := ℤ) uQRat).toRingHom
  have hemb_T1 : emb (LaurentPolynomial.T 1) = qX := by
    change TauCeti.laurentEval (R := ℤ) uQRat (LaurentPolynomial.T 1) = qX
    rw [TauCeti.laurentEval_T, zpow_one]
    rfl
  have hemb_Tm1 : emb (LaurentPolynomial.T (-1)) = qX⁻¹ := by
    change TauCeti.laurentEval (R := ℤ) uQRat (LaurentPolynomial.T (-1)) = qX⁻¹
    rw [TauCeti.laurentEval_T, zpow_neg_one]
    rfl
  have hLau :
      TauCeti.SymmetricFunction.omega (LaurentPolynomial ℤ)
          (hG.unicellularLLTSymFun (LaurentPolynomial ℤ) (LaurentPolynomial.T 1)) =
        (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ G.edgeFinset.card •
          hG.unicellularLLTSymFun (LaurentPolynomial ℤ) (LaurentPolynomial.T (-1)) := by
    apply TauCeti.SymmetricFunction.mapSymFun_injective laurentToQRat_injective
    rw [TauCeti.SymmetricFunction.mapSymFun_omega,
      IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun, hemb_T1, hQRat,
      Algebra.smul_def, Algebra.smul_def, map_mul]
    have hC : TauCeti.SymmetricFunction.mapSymFun emb
          (algebraMap (LaurentPolynomial ℤ) (TauCeti.SymmetricFunction (LaurentPolynomial ℤ))
            ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ G.edgeFinset.card)) =
        algebraMap QRat (TauCeti.SymmetricFunction QRat) (qX ^ G.edgeFinset.card) :=
      TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
        rw [TauCeti.SymmetricFunction.specialization_mapSymFun, AlgHom.commutes, AlgHom.commutes,
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
        simp only [map_pow, hemb_T1]
    rw [hC, IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun, hemb_Tm1]
  let uR : Rˣ := ⟨q, qInv, hq, mul_comm q qInv ▸ hq⟩
  let ev : LaurentPolynomial ℤ →+* R := (TauCeti.laurentEval (R := ℤ) uR).toRingHom
  have hev_T1 : ev (LaurentPolynomial.T 1) = q := by
    change TauCeti.laurentEval (R := ℤ) uR (LaurentPolynomial.T 1) = q
    rw [TauCeti.laurentEval_T, zpow_one]
  have hev_Tm1 : ev (LaurentPolynomial.T (-1)) = qInv := by
    change TauCeti.laurentEval (R := ℤ) uR (LaurentPolynomial.T (-1)) = qInv
    rw [TauCeti.laurentEval_T, zpow_neg_one]
    rfl
  have hmap := congrArg (TauCeti.SymmetricFunction.mapSymFun ev) hLau
  rw [TauCeti.SymmetricFunction.mapSymFun_omega,
    IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun, hev_T1, Algebra.smul_def,
    map_mul] at hmap
  have hC : TauCeti.SymmetricFunction.mapSymFun ev
        (algebraMap (LaurentPolynomial ℤ) (TauCeti.SymmetricFunction (LaurentPolynomial ℤ))
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ G.edgeFinset.card)) =
      algebraMap R (TauCeti.SymmetricFunction R) (q ^ G.edgeFinset.card) :=
    TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
      rw [TauCeti.SymmetricFunction.specialization_mapSymFun, AlgHom.commutes, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
      simp only [map_pow, hev_T1]
  rw [hC, IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun, hev_Tm1,
    ← Algebra.smul_def] at hmap
  exact hmap

/-- Any homogeneous $R$-linear relation among chromatic quasisymmetric functions of natural
unit-interval graphs on $n$ vertices lifts verbatim to their unicellular LLT symmetric functions
whenever $R$ is an integral-domain $\mathbb{Q}$-algebra and $q^k \ne 1$ for all $k \ge 1$. -/
theorem IsNaturalUnitInterval.sum_smul_unicellularLLTSymFun_eq_zero_of_chromaticSymFun
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {q : R}
    (hq : ∀ k : ℕ, k ≠ 0 → q ^ k ≠ 1) {ι : Type*} (s : Finset ι) {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).IsNaturalUnitInterval) (n : ℕ)
    (hn : ∀ i ∈ s, Fintype.card (V i) = n) (c : ι → R)
    (hsum : ∑ i ∈ s, c i • (hG i).chromaticSymFun R q = 0) :
    ∑ i ∈ s, c i • (hG i).unicellularLLTSymFun R q = 0 := by
  apply TauCeti.SymmetricFunction.qSubOnePlethysm_injective hq
  rw [map_zero, map_sum]
  have hterm : ∀ i ∈ s,
      TauCeti.SymmetricFunction.qSubOnePlethysm R q
          (c i • (hG i).unicellularLLTSymFun R q) =
        (q - 1) ^ n • (c i • (hG i).chromaticSymFun R q) := fun i hi ↦ by
    rw [map_smul, IsNaturalUnitInterval.qSubOnePlethysm_unicellularLLTSymFun, hn i hi, smul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, hsum, smul_zero]

end PalindromicityAndDuality

end SimpleGraph
