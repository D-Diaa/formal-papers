/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.LaurentSeries
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.HasseOrdinaryLocus
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.IgusaDiamondAction
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzPadicRing
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzWeightCongruence

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.ModularForms.EisensteinCongruence
import PaperLib.NumberTheory.Padics.KubotaLeopoldt
import PaperLib.RingTheory.FormalGroup.Verschiebung
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
import TauCeti.RingTheory.FormalGroup.NSMul.Basic

/-!
# Integral Tate Curve, `p`-Adic `q`-Expansion Principle, and Weight Congruence Corollaries

This module constructs the integral Weierstrass Tate curve `tateCurve` over `R⟦q⟧` (and
`tateLaurentCurve` over `R⸨q⸩`), proves that its formal group is `p`-ordinary for every prime `p`
and every commutative ring `R`, builds the `p`-adic completion `PadicLaurentSeries T` of Laurent
series over `KatzBaseRing T`, and proves Katz's `p`-adic `q`-expansion principle on
`KatzModularRing T`.

## Main definitions

* `PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.PadicQExpansionPrinciple`:
  * `nodalCurve`: the split multiplicative nodal cubic `y^2 + x y = x^3` over `R`.
  * `tateCurve`: the integral Weierstrass Tate curve `y^2 + x y = x^3 + a_4(q) x + a_6(q)` over
    `PowerSeries R`.
  * `tateLaurentCurve`: the base-changed Tate curve over `LaurentSeries R`.
  * `PadicLaurentSeries`: the `p`-adically complete ring `\varprojlim_m (T.base m)⸨q⸩`.
  * `KatzQExpHom`: a compatible system of `T.base m`-algebra `q`-expansion maps
    `KatzModRingLevel T m →+* LaurentSeries (T.base m)`.

## Main results

* `isUnit_hasseInvariantElliptic_tateCurve`, `isOrdinary_tateCurve`, `isOrdinary_tateLaurentCurve`:
  the Tate curve has unit Hasse invariant and is `p`-ordinary for all `p ≥ 1` and all `R`.
* `isUnit_delta_tateLaurentCurve`, `isElliptic_tateLaurentCurve`: the Tate curve is elliptic over
  `LaurentSeries R`.
* `KatzQExpHom.level_injective`, `KatzQExpHom.qExpHom_injective`: mod-`p` `q`-expansion
  injectivity implies injectivity at every level `m` and on `KatzModularRing T`.
* `katz_padic_qExpansion_principle`: `q(f) ∈ p^m \widehat{W⸨q⸩} ↔ f ∈ p^m V`.
* `katz_weight_congruence_of_qExpansion_odd`, `katz_weight_congruence_of_qExpansion_two`:
  weight congruences deduced from `q`-expansion congruences.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular Functions of
  One Variable III*, Lecture Notes in Math. 350, Springer, 1973, 69–190.
* N. M. Katz, *Higher congruences between modular forms*, Ann. of Math. (2) 101 (1975), 332–367.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, Ch. V.
-/

public section

namespace PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.PadicQExpansionPrinciple

open HasseOrdinaryLocus IgusaDiamondAction KatzPadicRing
  KatzWeightCongruence

/-! ### 1. Integral Weierstrass Tate Curve and Ordinariness -/

section TateCurve

/-- The split multiplicative nodal Weierstrass cubic `y^2 + x y = x^3` over `R`. -/
noncomputable def nodalCurve (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨1, 0, 0, 0, 0⟩

@[scoped simp]
theorem nodalCurve_a₁ (R : Type*) [CommRing R] : (nodalCurve R).a₁ = 1 := by
  simp [nodalCurve]

@[scoped simp]
theorem nodalCurve_a₂ (R : Type*) [CommRing R] : (nodalCurve R).a₂ = 0 := by
  simp [nodalCurve]

@[scoped simp]
theorem nodalCurve_a₃ (R : Type*) [CommRing R] : (nodalCurve R).a₃ = 0 := by
  simp [nodalCurve]

@[scoped simp]
theorem nodalCurve_a₄ (R : Type*) [CommRing R] : (nodalCurve R).a₄ = 0 := by
  simp [nodalCurve]

@[scoped simp]
theorem nodalCurve_a₆ (R : Type*) [CommRing R] : (nodalCurve R).a₆ = 0 := by
  simp [nodalCurve]

private lemma mvCoeff_X_mul {σ R : Type*} [CommRing R] (s : σ)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X s * f) =
      if 1 ≤ d s then MvPowerSeries.coeff (d - Finsupp.single s 1) f else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  by_cases h : 1 ≤ d s
  · simp only [h, ↓reduceIte]
    have hsum : Finsupp.single s 1 + (d - Finsupp.single s 1) = d := by
      ext t
      by_cases ht : t = s
      · subst ht; simp; omega
      · simp [ht]
    have hmem : (Finsupp.single s 1, d - Finsupp.single s 1) ∈
        Finset.HasAntidiagonal.antidiagonal d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum
    rw [Finset.sum_eq_single (Finsupp.single s 1, d - Finsupp.single s 1)]
    · simp [MvPowerSeries.coeff_X]
    · intro p hp hne
      rw [MvPowerSeries.coeff_X]
      split_ifs with h1
      · exfalso
        apply hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal, h1] at hp
        ext1
        · exact h1
        · exact add_left_cancel (hp.trans hsum.symm)
      · simp
    · intro habs
      exact absurd hmem habs
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [MvPowerSeries.coeff_X]
    split_ifs with h1
    · exfalso
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hds := congrFun (congrArg DFunLike.coe hp) s
      simp [h1] at hds
      omega
    · simp

private lemma nodalCurve_formalWCoeff {R : Type*} [CommRing R] (n : ℕ) :
    (nodalCurve R).formalWCoeff n = if n < 3 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hlt | hge
    · simp [hlt, WeierstrassCurve.formalWCoeff_eq_zero_of_lt _ hlt]
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simp [WeierstrassCurve.formalWCoeff_three]
      · rw [WeierstrassCurve.formalWCoeff_recurrence _ hgt]
        have hrec := ih (n - 1) (by omega)
        rw [nodalCurve_a₁, nodalCurve_a₂, nodalCurve_a₃, nodalCurve_a₄, nodalCurve_a₆]
        simp [hrec, show ¬ (n < 3) by omega, show ¬ (n - 1 < 3) by omega]

private lemma nodalCurve_formalSlope_coeff {R : Type*} [CommRing R] (d : (Unit ⊕ Unit) →₀ ℕ) :
    MvPowerSeries.coeff d (nodalCurve R).formalSlope =
      if 2 ≤ d (Sum.inl ()) + d (Sum.inr ()) then 1 else 0 := by
  rw [WeierstrassCurve.coeff_formalSlope, WeierstrassCurve.coeff_formalW, nodalCurve_formalWCoeff]
  by_cases h : 2 ≤ d (Sum.inl ()) + d (Sum.inr ())
  · simp [h, show ¬ (d (Sum.inl ()) + d (Sum.inr ()) + 1 < 3) by omega]
  · simp [h, show d (Sum.inl ()) + d (Sum.inr ()) + 1 < 3 by omega]

private lemma nodalCurve_formalSlope_mul {R : Type*} [CommRing R] :
    (1 - MvPowerSeries.X (Sum.inl ())) * (1 - MvPowerSeries.X (Sum.inr ())) *
      (nodalCurve R).formalSlope =
      MvPowerSeries.X (Sum.inl ()) ^ 2 +
          MvPowerSeries.X (Sum.inl ()) * MvPowerSeries.X (Sum.inr ()) +
        MvPowerSeries.X (Sum.inr ()) ^ 2 -
        MvPowerSeries.X (Sum.inl ()) ^ 2 * MvPowerSeries.X (Sum.inr ()) -
        MvPowerSeries.X (Sum.inl ()) * MvPowerSeries.X (Sum.inr ()) ^ 2 := by
  ext d
  have hexp : ((1 - MvPowerSeries.X (Sum.inl ())) * (1 - MvPowerSeries.X (Sum.inr ())) *
      (nodalCurve R).formalSlope) =
      (nodalCurve R).formalSlope - MvPowerSeries.X (Sum.inl ()) * (nodalCurve R).formalSlope -
        MvPowerSeries.X (Sum.inr ()) * (nodalCurve R).formalSlope +
        MvPowerSeries.X (Sum.inl ()) *
          (MvPowerSeries.X (Sum.inr ()) * (nodalCurve R).formalSlope) := by
    ring
  have hrhs :
      MvPowerSeries.coeff d
        (MvPowerSeries.X (Sum.inl ()) ^ 2 +
          MvPowerSeries.X (Sum.inl ()) * MvPowerSeries.X (Sum.inr ()) +
          MvPowerSeries.X (Sum.inr ()) ^ 2 -
          MvPowerSeries.X (Sum.inl ()) ^ 2 * MvPowerSeries.X (Sum.inr ()) -
          MvPowerSeries.X (Sum.inl ()) * MvPowerSeries.X (Sum.inr ()) ^ 2) =
      (if d (Sum.inl ()) = 2 ∧ d (Sum.inr ()) = 0 then (1 : R) else 0) +
      (if d (Sum.inl ()) = 1 ∧ d (Sum.inr ()) = 1 then (1 : R) else 0) +
      (if d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 2 then (1 : R) else 0) -
      (if d (Sum.inl ()) = 2 ∧ d (Sum.inr ()) = 1 then (1 : R) else 0) -
      (if d (Sum.inl ()) = 1 ∧ d (Sum.inr ()) = 2 then (1 : R) else 0) := by
    simp only [map_add, map_sub]
    have hmul_c (p q : ℕ) : MvPowerSeries.coeff d
        (MvPowerSeries.X (Sum.inl ()) ^ p * MvPowerSeries.X (Sum.inr ()) ^ q :
          MvPowerSeries (Unit ⊕ Unit) R) =
        if d (Sum.inl ()) = p ∧ d (Sum.inr ()) = q then (1 : R) else 0 := by
      have hpow : (MvPowerSeries.X (Sum.inl ()) ^ p * MvPowerSeries.X (Sum.inr ()) ^ q :
          MvPowerSeries (Unit ⊕ Unit) R) =
          MvPowerSeries.monomial
            (Finsupp.single (Sum.inl ()) p + Finsupp.single (Sum.inr ()) q) 1 := by
        simp [MvPowerSeries.X_def, MvPowerSeries.monomial_pow, MvPowerSeries.monomial_mul_monomial]
      rw [hpow, MvPowerSeries.coeff_monomial]
      have heq : d = Finsupp.single (Sum.inl ()) p + Finsupp.single (Sum.inr ()) q ↔
          d (Sum.inl ()) = p ∧ d (Sum.inr ()) = q := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · simpa using congrFun (congrArg DFunLike.coe h) (Sum.inl ())
          · simpa using congrFun (congrArg DFunLike.coe h) (Sum.inr ())
        · rintro ⟨hp, hq⟩
          ext x
          rcases x with ⟨⟩ | ⟨⟩
          · simpa using hp
          · simpa using hq
      simp [heq]
    have hpow1 : MvPowerSeries.coeff d (MvPowerSeries.X (Sum.inl ()) ^ 2 :
        MvPowerSeries (Unit ⊕ Unit) R) =
        if d (Sum.inl ()) = 2 ∧ d (Sum.inr ()) = 0 then (1 : R) else 0 := by
      simpa using hmul_c 2 0
    have hpow2 : MvPowerSeries.coeff d (MvPowerSeries.X (Sum.inr ()) ^ 2 :
        MvPowerSeries (Unit ⊕ Unit) R) =
        if d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 2 then (1 : R) else 0 := by
      simpa using hmul_c 0 2
    have h11 := hmul_c 1 1
    have h21 := hmul_c 2 1
    have h12 := hmul_c 1 2
    simp only [pow_one] at h11 h21 h12
    rw [hpow1, h11, hpow2, h21, h12]
  rw [hexp, hrhs]
  simp only [map_add, map_sub, mvCoeff_X_mul, nodalCurve_formalSlope_coeff,
    Finsupp.tsub_apply, Finsupp.single_apply]
  rcases hA : d (Sum.inl ()) with _ | _ | _ | a <;>
    rcases hB : d (Sum.inr ()) with _ | _ | _ | b <;>
    simp only [zero_add, Std.le_refl, ↓reduceIte, tsub_self, reduceCtorEq, tsub_zero,
      le_add_iff_nonneg_left, zero_le, add_tsub_cancel_right, OfNat.one_ne_ofNat,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, and_true,
      Nat.add_eq_right, add_zero, Nat.reduceEqDiff, sub_self, Nat.reduceAdd,
      le_add_iff_nonneg_right, Nat.one_le_ofNat, Nat.add_one_sub_one, sub_sub_cancel_left,
      OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero] <;>
    (try split_ifs) <;>
    first | omega | ring

/-- Explicit formal group law `F(X, Y) = X + Y - X Y` of the split multiplicative nodal
curve `y^2 + x y = x^3`. -/
theorem nodalCurve_formalGroup_toPowerSeries (R : Type*) [CommRing R] :
    (nodalCurve R).formalGroup.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  rw [WeierstrassCurve.formalGroup_toPowerSeries]
  let X₀ : MvPowerSeries (Unit ⊕ Unit) R := MvPowerSeries.X (Sum.inl ())
  let X₁ : MvPowerSeries (Unit ⊕ Unit) R := MvPowerSeries.X (Sum.inr ())
  let T : MvPowerSeries (Unit ⊕ Unit) R := (nodalCurve R).formalThirdRoot
  have hT_eq : T = -X₀ - X₁ - (nodalCurve R).formalSlope := by
    dsimp [T]
    rw [WeierstrassCurve.formalThirdRoot_def, nodalCurve_a₁, nodalCurve_a₂, nodalCurve_a₃,
      nodalCurve_a₄, nodalCurve_a₆]
    have hunit : (1 : MvPowerSeries (Unit ⊕ Unit) R).invOfUnit (1 : Rˣ) = 1 := by
      have hmul := MvPowerSeries.mul_invOfUnit (1 : MvPowerSeries (Unit ⊕ Unit) R) 1 (by simp)
      simpa using hmul
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero, mul_zero]
    rw [hunit, mul_one]
  have hT_const : MvPowerSeries.constantCoeff T = 0 := by
    rw [hT_eq]
    simp only [X₀, X₁, map_sub, map_neg, MvPowerSeries.constantCoeff_X, neg_zero, sub_zero,
      zero_sub]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, nodalCurve_formalSlope_coeff]
    simp
  have hsubst_T : MvPowerSeries.HasSubst (fun _ : Unit ↦ T) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hT_const
  have hden : (nodalCurve R).formalInverseDenom = 1 - PowerSeries.X := by
    rw [WeierstrassCurve.formalInverseDenom_def, nodalCurve_a₁, nodalCurve_a₃]
    simp
  have hinv_eq : (1 - PowerSeries.X : PowerSeries R) * (nodalCurve R).formalInverse =
      -PowerSeries.X := by
    rw [WeierstrassCurve.formalInverse_def, hden]
    have hmul := PowerSeries.mul_invOfUnit (1 - PowerSeries.X : PowerSeries R) 1 (by simp)
    calc
      (1 - PowerSeries.X : PowerSeries R) *
          -(PowerSeries.X * (1 - PowerSeries.X : PowerSeries R).invOfUnit 1)
        = -(PowerSeries.X *
            ((1 - PowerSeries.X : PowerSeries R) *
              (1 - PowerSeries.X : PowerSeries R).invOfUnit 1)) := by ring
      _ = -PowerSeries.X := by rw [hmul, mul_one]
  have hadd_mul : (1 - T) * (nodalCurve R).formalAdd = -T := by
    rw [WeierstrassCurve.formalAdd_def]
    have hsub := congrArg (MvPowerSeries.substAlgHom hsubst_T) hinv_eq
    simp only [map_mul, map_sub, map_one, map_neg, MvPowerSeries.coe_substAlgHom] at hsub
    have hX : (MvPowerSeries.subst (fun _ : Unit ↦ T) (PowerSeries.X : PowerSeries R)) = T :=
      MvPowerSeries.subst_X hsubst_T ()
    rwa [hX] at hsub
  have hlaw_mul : (1 - T) * (X₀ + X₁ - X₀ * X₁) = -T := by
    have hs := nodalCurve_formalSlope_mul (R := R)
    rw [hT_eq]
    calc
      (1 - (-X₀ - X₁ - (nodalCurve R).formalSlope)) * (X₀ + X₁ - X₀ * X₁)
        = (1 + X₀ + X₁) * (X₀ + X₁ - X₀ * X₁) +
            (X₀ + X₁ - X₀ * X₁) * (nodalCurve R).formalSlope := by ring
      _ = (X₀ + X₁ + (nodalCurve R).formalSlope) +
            ((1 + X₀ + X₁) * (X₀ + X₁ - X₀ * X₁) - (X₀ + X₁) -
              (1 - X₀) * (1 - X₁) * (nodalCurve R).formalSlope) := by ring
      _ = -(-X₀ - X₁ - (nodalCurve R).formalSlope) := by
            rw [hs]
            ring
  have hu : IsUnit (1 - T) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hT_const, sub_zero]
    exact isUnit_one
  have hadd_eq : (nodalCurve R).formalAdd = X₀ + X₁ - X₀ * X₁ :=
    hu.mul_left_cancel (hadd_mul.trans hlaw_mul.symm)
  rw [hadd_eq]
  simp only [map_sub, map_add, map_mul]
  rw [MvPowerSeries.rename_X, MvPowerSeries.rename_X,
    TauCeti.unitSumUnitEquivFinTwo_inl, TauCeti.unitSumUnitEquivFinTwo_inr]

private lemma powerSeries_subst_neg_X {R : Type*} [CommRing R] {τ : Type*} {S : Type*}
    [CommRing S] [Algebra R S] (a : MvPowerSeries τ S) (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (-PowerSeries.X : PowerSeries R) = -a := by
  rw [← neg_one_smul R (PowerSeries.X : PowerSeries R), PowerSeries.subst_smul ha,
    PowerSeries.subst_X ha, neg_one_smul]

private lemma hasSubst_neg_X (R : Type*) [CommRing R] :
    PowerSeries.HasSubst (-PowerSeries.X : PowerSeries R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero
    (by change PowerSeries.constantCoeff (-PowerSeries.X : PowerSeries R) = 0; simp)

/-- Explicit isomorphism `(nodalCurve R).formalGroup ≃ FormalGroup.𝔾ₘ` given by `T ↦ -T`. -/
noncomputable def nodalCurveFormalGroupIsoGm (R : Type*) [CommRing R] :
    TauCeti.FormalGroupIso (nodalCurve R).formalGroup FormalGroup.𝔾ₘ where
  toHom :=
    { toPowerSeries := -PowerSeries.X
      zero_constantCoeff := by simp
      hom := by
        have h1 : PowerSeries.HasSubst (nodalCurve R).formalGroup.toPowerSeries :=
          PowerSeries.HasSubst.of_constantCoeff_zero (by
            rw [nodalCurve_formalGroup_toPowerSeries]
            simp [MvPowerSeries.constantCoeff_X])
        have h2 : MvPowerSeries.HasSubst
            (fun i : Fin 2 ↦ (PowerSeries.toMvPowerSeries i) (-PowerSeries.X : PowerSeries R)) :=
          MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
            simp [MvPowerSeries.constantCoeff_X]
        rw [powerSeries_subst_neg_X _ h1, nodalCurve_formalGroup_toPowerSeries,
          FormalGroup.𝔾ₘ_toPowerSeries]
        simp only [MvPowerSeries.subst_add h2, MvPowerSeries.subst_mul h2,
          MvPowerSeries.subst_X h2]
        have heq0 : (PowerSeries.toMvPowerSeries (0 : Fin 2)) (-PowerSeries.X : PowerSeries R) =
            -MvPowerSeries.X 0 := by simp [map_neg]
        have heq1 : (PowerSeries.toMvPowerSeries (1 : Fin 2)) (-PowerSeries.X : PowerSeries R) =
            -MvPowerSeries.X 1 := by simp [map_neg]
        rw [heq0, heq1]
        ring }
  invHom :=
    { toPowerSeries := -PowerSeries.X
      zero_constantCoeff := by simp
      hom := by
        have h1 : PowerSeries.HasSubst (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries :=
          PowerSeries.HasSubst.of_constantCoeff_zero (by
            rw [FormalGroup.𝔾ₘ_toPowerSeries]
            simp [MvPowerSeries.constantCoeff_X])
        have h2 : MvPowerSeries.HasSubst
            (fun i : Fin 2 ↦ (PowerSeries.toMvPowerSeries i) (-PowerSeries.X : PowerSeries R)) :=
          MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
            simp [MvPowerSeries.constantCoeff_X]
        rw [powerSeries_subst_neg_X _ h1, FormalGroup.𝔾ₘ_toPowerSeries,
          nodalCurve_formalGroup_toPowerSeries]
        simp only [MvPowerSeries.subst_sub h2, MvPowerSeries.subst_add h2,
          MvPowerSeries.subst_mul h2, MvPowerSeries.subst_X h2]
        have heq0 : (PowerSeries.toMvPowerSeries (0 : Fin 2)) (-PowerSeries.X : PowerSeries R) =
            -MvPowerSeries.X 0 := by simp [map_neg]
        have heq1 : (PowerSeries.toMvPowerSeries (1 : Fin 2)) (-PowerSeries.X : PowerSeries R) =
            -MvPowerSeries.X 1 := by simp [map_neg]
        rw [heq0, heq1]
        ring }
  left_inv := by
    ext f n
    have hX := hasSubst_neg_X R
    simp only [Function.comp_apply, id_eq]
    change (PowerSeries.coeff n)
      (PowerSeries.subst (-PowerSeries.X) (PowerSeries.subst (-PowerSeries.X) f)) =
      (PowerSeries.coeff n) f
    rw [PowerSeries.subst_comp_subst_apply hX hX, powerSeries_subst_neg_X _ hX, neg_neg,
      PowerSeries.X_subst]
  right_inv := by
    ext f n
    have hX := hasSubst_neg_X R
    simp only [Function.comp_apply, id_eq]
    change (PowerSeries.coeff n)
      (PowerSeries.subst (-PowerSeries.X) (PowerSeries.subst (-PowerSeries.X) f)) =
      (PowerSeries.coeff n) f
    rw [PowerSeries.subst_comp_subst_apply hX hX, powerSeries_subst_neg_X _ hX, neg_neg,
      PowerSeries.X_subst]

/-- Exact Hasse invariant of `nodalCurve R` at any `p ≥ 1`: `A(nodalCurve R) = (-1)^(p - 1)`. -/
theorem hasseInvariantElliptic_nodalCurve (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    hasseInvariantElliptic (nodalCurve R) p = (-1 : R) ^ (p - 1) := by
  let e := nodalCurveFormalGroupIsoGm R
  have hcomp := congrArg TauCeti.FormalGroupHom.toPowerSeries (e.toHom.comp_nsmulHom p)
  rw [TauCeti.FormalGroupHom.comp_toPowerSeries, TauCeti.FormalGroupHom.comp_toPowerSeries,
    FormalGroup.nsmulHom_toPowerSeries, FormalGroup.nsmulHom_toPowerSeries] at hcomp
  have he_to : e.toHom.toPowerSeries = (-PowerSeries.X : PowerSeries R) := rfl
  rw [he_to] at hcomp
  have hX := hasSubst_neg_X R
  have hns : PowerSeries.HasSubst ((nodalCurve R).formalGroup.nsmulSeries p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (by change PowerSeries.constantCoeff ((nodalCurve R).formalGroup.nsmulSeries p) = 0
          exact FormalGroup.constantCoeff_nsmulSeries (nodalCurve R).formalGroup p)
  have hlhs : PowerSeries.subst ((nodalCurve R).formalGroup.nsmulSeries p) (-PowerSeries.X) =
      -((nodalCurve R).formalGroup.nsmulSeries p) :=
    powerSeries_subst_neg_X (R := R) _ hns
  have hrhs : PowerSeries.subst (-PowerSeries.X) ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries p) =
      (1 - PowerSeries.X : PowerSeries R) ^ p - 1 := by
    rw [FormalGroup.nsmulSeries_𝔾ₘ]
    rw [← PowerSeries.coe_substAlgHom hX]
    simp only [map_sub, map_pow, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hX]
    ring
  rw [hlhs, hrhs] at hcomp
  have hnsmul : (nodalCurve R).formalGroup.nsmulSeries p =
      1 - (1 - PowerSeries.X : PowerSeries R) ^ p := by
    rw [← neg_neg ((nodalCurve R).formalGroup.nsmulSeries p), hcomp]
    ring
  rw [hasseInvariantElliptic, FormalGroup.hasseInvariant_def, hnsmul, map_sub]
  have hp0 : p ≠ 0 := by omega
  have hcoeff1 : PowerSeries.coeff p (1 : PowerSeries R) = 0 := by
    simp [PowerSeries.coeff_one, hp0]
  have hcoeff_pow :
      PowerSeries.coeff p ((1 - PowerSeries.X : PowerSeries R) ^ p) = (-1 : R) ^ p := by
    rw [sub_eq_add_neg, add_pow, map_sum, Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [neg_eq_neg_one_mul (PowerSeries.X : PowerSeries R), mul_pow,
        ← map_one (PowerSeries.C (R := R)), ← map_neg, ← map_pow,
        PowerSeries.coeff_C_mul_X_pow]
      simp
    · intro b hb hne
      have hb_le : b ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hpb_ne : p ≠ p - b := by omega
      rw [one_pow, one_mul, neg_eq_neg_one_mul (PowerSeries.X : PowerSeries R), mul_pow,
        mul_assoc, mul_comm (PowerSeries.X ^ (p - b)), ← mul_assoc]
      have hC : (-1 : PowerSeries R) ^ (p - b) * (p.choose b : PowerSeries R) =
          PowerSeries.C ((-1 : R) ^ (p - b) * (p.choose b : R)) := by
        rw [← map_one (PowerSeries.C (R := R)), ← map_neg, ← map_pow,
          ← map_natCast (PowerSeries.C (R := R)), ← map_mul]
      rw [hC, PowerSeries.coeff_C_mul_X_pow]
      simp [hpb_ne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ p)) hmem
  rw [hcoeff1, zero_sub, hcoeff_pow]
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  conv_lhs => rw [hp_eq]
  rw [pow_succ]
  ring

/-- Divisor power sum `s_k(q) = \sum_{n \ge 1} \sigma_k(n) q^n` in `R⟦q⟧`. -/
noncomputable def tateDivSum (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ d ∈ n.divisors, (d : R) ^ k

@[scoped simp]
theorem tateDivSum_coeff (R : Type*) [CommRing R] (k n : ℕ) :
    PowerSeries.coeff n (tateDivSum R k) =
      if n = 0 then 0 else ∑ d ∈ n.divisors, (d : R) ^ k := by
  simp [tateDivSum]

@[scoped simp]
theorem tateDivSum_constantCoeff (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.constantCoeff (tateDivSum R k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, tateDivSum_coeff]
  simp

private lemma twelve_dvd_five_pow3_add_seven_pow5 (d : ℕ) :
    (12 : ℤ) ∣ 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 := by
  have h3 : (3 : ℤ) ∣ 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 := by
    have hd : (d : ℤ) % 3 = 0 ∨ (d : ℤ) % 3 = 1 ∨ (d : ℤ) % 3 = 2 := by omega
    rcases hd with h | h | h <;>
      · have hmod : (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) % 3 = 0 := by
          simp [pow_succ, Int.add_emod, Int.mul_emod, h]
        exact Int.dvd_of_emod_eq_zero hmod
  have h4 : (4 : ℤ) ∣ 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 := by
    have hd : (d : ℤ) % 4 = 0 ∨ (d : ℤ) % 4 = 1 ∨ (d : ℤ) % 4 = 2 ∨ (d : ℤ) % 4 = 3 := by omega
    rcases hd with h | h | h | h <;>
      · have hmod : (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) % 4 = 0 := by
          simp [pow_succ, Int.add_emod, Int.mul_emod, h]
        exact Int.dvd_of_emod_eq_zero hmod
  have hcop : IsCoprime (3 : ℤ) 4 := by decide
  simpa using hcop.mul_dvd h3 h4

private lemma twelve_dvd_sum_tateA6 (n : ℕ) :
    (12 : ℤ) ∣ 5 * (∑ d ∈ n.divisors, (d : ℤ) ^ 3) + 7 * (∑ d ∈ n.divisors, (d : ℤ) ^ 5) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ ↦ twelve_dvd_five_pow3_add_seven_pow5 d

/-- Integer coefficient `(5 \sigma_3(n) + 7 \sigma_5(n)) / 12` appearing in `a_6(q)` of the
integral Weierstrass Tate curve. -/
def tateA6Coeff (n : ℕ) : ℤ :=
  (5 * (∑ d ∈ n.divisors, (d : ℤ) ^ 3) + 7 * (∑ d ∈ n.divisors, (d : ℤ) ^ 5)) / 12

@[scoped simp]
theorem tateA6Coeff_one : tateA6Coeff 1 = 1 := by
  decide

/-- The integral Weierstrass Tate curve `y^2 + x y = x^3 + a_4(q) x + a_6(q)` over `R⟦q⟧`. -/
noncomputable def tateCurve (R : Type*) [CommRing R] : WeierstrassCurve (PowerSeries R) where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := -(5 * tateDivSum R 3)
  a₆ := -(PowerSeries.mk fun n ↦ if n = 0 then 0 else (tateA6Coeff n : R))

/-- The Tate curve base-changed to the Laurent series ring `R⸨q⸩ = LaurentSeries R`. -/
noncomputable def tateLaurentCurve (R : Type*) [CommRing R] : WeierstrassCurve (LaurentSeries R) :=
  (tateCurve R).map (HahnSeries.ofPowerSeries ℤ R)

@[scoped simp]
theorem tateCurve_constantCoeff (R : Type*) [CommRing R] :
    (tateCurve R).map PowerSeries.constantCoeff = nodalCurve R := by
  ext <;> simp [tateCurve, nodalCurve]

/-- The Tate curve over `R⟦q⟧` has unit Hasse invariant for every `p ≥ 1`. -/
theorem isUnit_hasseInvariantElliptic_tateCurve (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    IsUnit (hasseInvariantElliptic (tateCurve R) p) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← hasseInvariantElliptic_map,
    tateCurve_constantCoeff, hasseInvariantElliptic_nodalCurve R hp]
  exact (IsUnit.neg isUnit_one).pow (p - 1)

/-- The Tate curve over `R⟦q⟧` is `p`-ordinary for every `p ≥ 1`. -/
theorem isOrdinary_tateCurve (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    (tateCurve R).formalGroup.IsOrdinary p :=
  (isOrdinary_elliptic_iff_isUnit_hasseInvariant _ p).mpr
    (isUnit_hasseInvariantElliptic_tateCurve R hp)

/-- The Tate curve over `R⸨q⸩` is `p`-ordinary for every `p ≥ 1`. -/
theorem isOrdinary_tateLaurentCurve (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    (tateLaurentCurve R).formalGroup.IsOrdinary p := by
  rw [isOrdinary_elliptic_iff_isUnit_hasseInvariant, tateLaurentCurve, hasseInvariantElliptic_map]
  exact (HahnSeries.ofPowerSeries ℤ R).isUnit_map (isUnit_hasseInvariantElliptic_tateCurve R hp)

@[scoped simp]
theorem constantCoeff_delta_tateCurve (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tateCurve R).Δ = 0 := by
  rw [← WeierstrassCurve.map_Δ, tateCurve_constantCoeff]
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, nodalCurve]

@[scoped simp]
theorem coeff_one_delta_tateCurve (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (tateCurve R).Δ = 1 := by
  have ha1 : (tateCurve R).a₁ = 1 := rfl
  have ha2 : (tateCurve R).a₂ = 0 := rfl
  have ha3 : (tateCurve R).a₃ = 0 := rfl
  have ha4_0 : PowerSeries.constantCoeff (tateCurve R).a₄ = 0 := by simp [tateCurve]
  have ha6_0 : PowerSeries.constantCoeff (tateCurve R).a₆ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change PowerSeries.coeff 0 (-(PowerSeries.mk fun n ↦ if n = 0 then (0 : R) else _)) = 0
    simp
  have ha6_1 : PowerSeries.coeff 1 (tateCurve R).a₆ = -1 := by
    change PowerSeries.coeff 1 (-(PowerSeries.mk fun n ↦ if n = 0 then (0 : R) else _)) = -1
    simp
  have hb2 : (tateCurve R).b₂ = 1 := by
    simp [WeierstrassCurve.b₂, ha1, ha2]
  have hb4_0 : PowerSeries.constantCoeff (tateCurve R).b₄ = 0 := by
    simp [WeierstrassCurve.b₄, ha1, ha3, ha4_0]
  have hb6_0 : PowerSeries.constantCoeff (tateCurve R).b₆ = 0 := by
    simp [WeierstrassCurve.b₆, ha3, ha6_0]
  have hc_mul_zero {f g : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0)
      (hg : PowerSeries.constantCoeff g = 0) :
      PowerSeries.coeff 1 (f * g) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp only [Finset.sum_singleton]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hf, hg, zero_mul, mul_zero, add_zero]
  have hb8_1 : PowerSeries.coeff 1 (tateCurve R).b₈ = -1 := by
    rw [WeierstrassCurve.b₈, ha1, ha2, ha3]
    simp only [one_mul, mul_zero, zero_mul, add_zero, sub_zero, map_sub, sq]
    rw [ha6_1, hc_mul_zero ha4_0 ha4_0, sub_zero]
  have hb4_cub : PowerSeries.coeff 1 ((tateCurve R).b₄ ^ 3) = 0 := by
    rw [pow_succ']
    exact hc_mul_zero hb4_0 (by rw [map_pow, hb4_0, zero_pow (by decide)])
  have hb6_sq : PowerSeries.coeff 1 ((tateCurve R).b₆ ^ 2) = 0 := by
    rw [sq]
    exact hc_mul_zero hb6_0 hb6_0
  have hb46 : PowerSeries.coeff 1 ((tateCurve R).b₄ * (tateCurve R).b₆) = 0 :=
    hc_mul_zero hb4_0 hb6_0
  rw [WeierstrassCurve.Δ, hb2]
  simp only [one_pow, neg_mul, one_mul, mul_one, map_add, map_sub, map_neg]
  rw [show (8 : PowerSeries R) * (tateCurve R).b₄ ^ 3 = (8 : ℕ) • (tateCurve R).b₄ ^ 3 by simp,
    show (27 : PowerSeries R) * (tateCurve R).b₆ ^ 2 = (27 : ℕ) • (tateCurve R).b₆ ^ 2 by simp,
    mul_assoc (9 : PowerSeries R),
    show (9 : PowerSeries R) * ((tateCurve R).b₄ * (tateCurve R).b₆) =
      (9 : ℕ) • ((tateCurve R).b₄ * (tateCurve R).b₆) by simp]
  simp only [map_nsmul, hb8_1, hb4_cub, hb6_sq, hb46]
  ring

/-- The discriminant `Δ(tateLaurentCurve R)` is a unit in `R⸨q⸩`. -/
theorem isUnit_delta_tateLaurentCurve (R : Type*) [CommRing R] :
    IsUnit (tateLaurentCurve R).Δ := by
  let u : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (tateCurve R).Δ
  have hfac : (tateCurve R).Δ = PowerSeries.X * u := by
    ext n
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n => simp [u, PowerSeries.coeff_succ_X_mul]
  have hu : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [u]
  rw [tateLaurentCurve, WeierstrassCurve.map_Δ, hfac, map_mul, HahnSeries.ofPowerSeries_X]
  have hq : IsUnit (HahnSeries.single (1 : ℤ) (1 : R)) :=
    ⟨⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1,
        by simp [HahnSeries.single_mul_single], by simp [HahnSeries.single_mul_single]⟩, rfl⟩
  exact hq.mul ((HahnSeries.ofPowerSeries ℤ R).isUnit_map hu)

/-- For every commutative ring `R`, `tateLaurentCurve R` is a genuine elliptic curve over
`R⸨q⸩`. -/
theorem isElliptic_tateLaurentCurve (R : Type*) [CommRing R] :
    (tateLaurentCurve R).IsElliptic :=
  (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_delta_tateLaurentCurve R)

end TateCurve

/-! ### 2. `p`-Adic Laurent Series Completion `\widehat{W⸨q⸩}` -/

section PadicLaurentSeries

/-- Ring homomorphism `LaurentSeries R →+* LaurentSeries S` induced coefficientwise by
`f : R →+* S`. -/
noncomputable def laurentMapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

@[scoped simp]
theorem laurentMapHom_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : LaurentSeries R) (k : ℤ) :
    (laurentMapHom f x).coeff k = f (x.coeff k) :=
  HahnSeries.map_coeff x f k

@[scoped simp]
theorem laurentMapHom_id (R : Type*) [CommRing R] :
    laurentMapHom (RingHom.id R) = RingHom.id (LaurentSeries R) := by
  ext x k
  simp

theorem laurentMapHom_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    (laurentMapHom g).comp (laurentMapHom f) = laurentMapHom (g.comp f) := by
  ext x k
  simp

private lemma laurentSeries_natCast_coeff {R : Type*} [CommRing R] (n : ℕ) (k : ℤ) :
    ((n : LaurentSeries R)).coeff k = if k = 0 then (n : R) else 0 := by
  rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := R)), HahnSeries.C_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

private lemma laurentSeries_natCast_pow_mul_coeff {R : Type*} [CommRing R] (p m : ℕ)
    (y : LaurentSeries R) (k : ℤ) :
    ((p : LaurentSeries R) ^ m * y).coeff k = (p : R) ^ m * y.coeff k := by
  have hC : ((p : LaurentSeries R) ^ m) = HahnSeries.C ((p : R) ^ m) := by
    rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := R)), ← map_pow]
  rw [hC, HahnSeries.C_mul_eq_smul]
  simp [smul_eq_mul]

private lemma laurentSeries_exists_of_coeff_mem_span {R : Type*} [CommRing R] (c : R)
    (y : LaurentSeries R) (hy : ∀ k : ℤ, y.coeff k ∈ Ideal.span {c}) :
    y ∈ Ideal.span {(HahnSeries.C (Γ := ℤ) (R := R) c)} := by
  classical
  have hq : ∀ k : ℤ, ∃ q : R, y.coeff k = c * q ∧ (y.coeff k = 0 → q = 0) := fun k ↦ by
    by_cases hk : y.coeff k = 0
    · exact ⟨0, by simp [hk], fun _ ↦ rfl⟩
    · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hy k)
      exact ⟨q, hq, fun h ↦ absurd h hk⟩
  choose q hq_eq hq_zero using hq
  have hsupp : (Function.support q).IsPWO := by
    refine y.isPWO_support'.mono fun k hk ↦ ?_
    rw [Function.mem_support] at hk ⊢
    exact fun h0 ↦ hk (hq_zero k h0)
  let z : LaurentSeries R := HahnSeries.mk q hsupp
  refine Ideal.mem_span_singleton.mpr ⟨z, ?_⟩
  ext k
  rw [HahnSeries.C_mul_eq_smul]
  simp [z, smul_eq_mul, hq_eq k]

private lemma laurentMapHom_baseTrans_ker {p : ℕ} (T : PadicIgusaTower p) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (y : LaurentSeries (T.base m₂)) :
    laurentMapHom (T.baseTrans h) y = 0 ↔
      y ∈ Ideal.span {(p : LaurentSeries (T.base m₂)) ^ m₁} := by
  constructor
  · intro hy
    have hcoeff : ∀ k : ℤ, y.coeff k ∈ Ideal.span {(p : T.base m₂) ^ m₁} := fun k ↦ by
      have hk := congrArg (fun s : LaurentSeries (T.base m₁) ↦ s.coeff k) hy
      rw [laurentMapHom_coeff, HahnSeries.coeff_zero] at hk
      exact (T.baseTrans_ker h (y.coeff k)).mp hk
    have hC := laurentSeries_exists_of_coeff_mem_span ((p : T.base m₂) ^ m₁) y hcoeff
    rwa [map_pow, map_natCast] at hC
  · intro hy
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
    ext k
    rw [laurentMapHom_coeff, laurentSeries_natCast_pow_mul_coeff, map_mul, map_pow, map_natCast,
      T.base_natCast_pow_eq_zero m₁, zero_mul, HahnSeries.coeff_zero]

private lemma laurentSeries_base_p_flat {p : ℕ} (T : PadicIgusaTower p) {m k : ℕ} (hk : k ≤ m)
    (y : LaurentSeries (T.base m)) (hy : (p : LaurentSeries (T.base m)) ^ k * y = 0) :
    y ∈ Ideal.span {(p : LaurentSeries (T.base m)) ^ (m - k)} := by
  have hcoeff : ∀ j : ℤ, y.coeff j ∈ Ideal.span {(p : T.base m) ^ (m - k)} := fun j ↦ by
    have hj := congrArg (fun s : LaurentSeries (T.base m) ↦ s.coeff j) hy
    rw [laurentSeries_natCast_pow_mul_coeff, HahnSeries.coeff_zero] at hj
    exact T.base_p_flat hk (y.coeff j) hj
  have hC := laurentSeries_exists_of_coeff_mem_span ((p : T.base m) ^ (m - k)) y hcoeff
  rwa [map_pow, map_natCast] at hC

/-- The `p`-adically complete ring `\widehat{W⸨q⸩} = \varprojlim_m (T.base m)⸨q⸩` of
`p`-adic Laurent series over `KatzBaseRing T`. -/
@[ext]
structure PadicLaurentSeries {p : ℕ} (T : PadicIgusaTower p) where
  /-- Component in `(T.base m)⸨q⸩` at truncation `p^m`. -/
  val : ∀ m : ℕ, LaurentSeries (T.base m)
  /-- Compatibility under `laurentMapHom (T.baseTrans h)` for `m₁ ≤ m₂`. -/
  compat : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂), laurentMapHom (T.baseTrans h) (val m₂) = val m₁

namespace PadicLaurentSeries

noncomputable instance instCommRing {p : ℕ} (T : PadicIgusaTower p) :
    CommRing (PadicLaurentSeries T) where
  add a b := ⟨fun m ↦ a.val m + b.val m, fun h ↦ by rw [map_add, a.compat h, b.compat h]⟩
  zero := ⟨fun _ ↦ 0, fun _ ↦ by rw [map_zero]⟩
  neg a := ⟨fun m ↦ -a.val m, fun h ↦ by rw [map_neg, a.compat h]⟩
  sub a b := ⟨fun m ↦ a.val m - b.val m, fun h ↦ by rw [map_sub, a.compat h, b.compat h]⟩
  mul a b := ⟨fun m ↦ a.val m * b.val m, fun h ↦ by rw [map_mul, a.compat h, b.compat h]⟩
  one := ⟨fun _ ↦ 1, fun _ ↦ by rw [map_one]⟩
  nsmul k a := ⟨fun m ↦ k • a.val m, fun h ↦ by rw [map_nsmul, a.compat h]⟩
  zsmul k a := ⟨fun m ↦ k • a.val m, fun h ↦ by rw [map_zsmul, a.compat h]⟩
  add_assoc _ _ _ := PadicLaurentSeries.ext (funext fun m ↦ add_assoc _ _ _)
  zero_add _ := PadicLaurentSeries.ext (funext fun m ↦ zero_add _)
  add_zero _ := PadicLaurentSeries.ext (funext fun m ↦ add_zero _)
  nsmul_zero _ := PadicLaurentSeries.ext (funext fun m ↦ zero_nsmul _)
  nsmul_succ _ _ := PadicLaurentSeries.ext (funext fun m ↦ succ_nsmul _ _)
  zsmul_zero' _ := PadicLaurentSeries.ext (funext fun m ↦ zero_zsmul _)
  zsmul_succ' n a := PadicLaurentSeries.ext (funext fun m ↦ by
    change ((n.succ : ℕ) : ℤ) • a.val m = (n : ℤ) • a.val m + a.val m
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := PadicLaurentSeries.ext (funext fun m ↦ by
    change Int.negSucc n • a.val m = -(((n.succ : ℕ) : ℤ) • a.val m)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  sub_eq_add_neg _ _ := PadicLaurentSeries.ext (funext fun m ↦ sub_eq_add_neg _ _)
  neg_add_cancel _ := PadicLaurentSeries.ext (funext fun m ↦ neg_add_cancel _)
  add_comm _ _ := PadicLaurentSeries.ext (funext fun m ↦ add_comm _ _)
  mul_assoc _ _ _ := PadicLaurentSeries.ext (funext fun m ↦ mul_assoc _ _ _)
  one_mul _ := PadicLaurentSeries.ext (funext fun m ↦ one_mul _)
  mul_one _ := PadicLaurentSeries.ext (funext fun m ↦ mul_one _)
  zero_mul _ := PadicLaurentSeries.ext (funext fun m ↦ zero_mul _)
  mul_zero _ := PadicLaurentSeries.ext (funext fun m ↦ mul_zero _)
  left_distrib _ _ _ := PadicLaurentSeries.ext (funext fun m ↦ left_distrib _ _ _)
  right_distrib _ _ _ := PadicLaurentSeries.ext (funext fun m ↦ right_distrib _ _ _)
  mul_comm _ _ := PadicLaurentSeries.ext (funext fun m ↦ mul_comm _ _)

@[scoped simp]
theorem val_zero {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) :
    (0 : PadicLaurentSeries T).val m = 0 :=
  rfl

@[scoped simp]
theorem val_one {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) :
    (1 : PadicLaurentSeries T).val m = 1 :=
  rfl

@[scoped simp]
theorem val_add {p : ℕ} {T : PadicIgusaTower p} (a b : PadicLaurentSeries T) (m : ℕ) :
    (a + b).val m = a.val m + b.val m :=
  rfl

@[scoped simp]
theorem val_sub {p : ℕ} {T : PadicIgusaTower p} (a b : PadicLaurentSeries T) (m : ℕ) :
    (a - b).val m = a.val m - b.val m :=
  rfl

@[scoped simp]
theorem val_mul {p : ℕ} {T : PadicIgusaTower p} (a b : PadicLaurentSeries T) (m : ℕ) :
    (a * b).val m = a.val m * b.val m :=
  rfl

/-- Canonical projection `\widehat{W⸨q⸩} →+* (T.base m)⸨q⸩`. -/
noncomputable def proj {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) :
    PadicLaurentSeries T →+* LaurentSeries (T.base m) where
  toFun s := s.val m
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[scoped simp]
theorem proj_apply {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) (s : PadicLaurentSeries T) :
    proj m s = s.val m := by
  simp [proj]

/-- Canonical ring embedding `W⸨q⸩ →+* \widehat{W⸨q⸩}`. -/
noncomputable def ofLaurentSeries {p : ℕ} (T : PadicIgusaTower p) :
    LaurentSeries (KatzBaseRing T) →+* PadicLaurentSeries T where
  toFun s :=
    { val := fun m ↦ laurentMapHom (KatzBaseRing.proj m) s
      compat := fun h ↦ by
        ext k
        simp [KatzBaseRing.baseTrans_proj] }
  map_one' := PadicLaurentSeries.ext (funext fun m ↦ by simp)
  map_mul' _ _ := PadicLaurentSeries.ext (funext fun m ↦ by simp)
  map_zero' := PadicLaurentSeries.ext (funext fun m ↦ by simp)
  map_add' _ _ := PadicLaurentSeries.ext (funext fun m ↦ by simp)

theorem ofLaurentSeries_injective {p : ℕ} (T : PadicIgusaTower p) :
    Function.Injective (ofLaurentSeries T) := fun s₁ s₂ h ↦ by
  ext k m
  have hk := congrArg (fun s : PadicLaurentSeries T ↦ (s.val m).coeff k) h
  simpa [ofLaurentSeries, KatzBaseRing.proj_apply] using hk

/-- Kernel of `proj m : \widehat{W⸨q⸩} →+* (T.base m)⸨q⸩` equals `p^m \widehat{W⸨q⸩}`. -/
theorem proj_ker {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) (s : PadicLaurentSeries T) :
    proj m s = 0 ↔ s ∈ Ideal.span {(p : PadicLaurentSeries T) ^ m} := by
  constructor
  · intro hs
    have hdiv : ∀ k : ℕ, ∃ h : LaurentSeries (T.base (k + m)),
        s.val (k + m) = (p : LaurentSeries (T.base (k + m))) ^ m * h := fun k ↦ by
      have h0 : laurentMapHom (T.baseTrans (Nat.le_add_left m k)) (s.val (k + m)) = 0 := by
        rw [s.compat (Nat.le_add_left m k), ← proj_apply, hs]
      exact Ideal.mem_span_singleton.mp
        ((laurentMapHom_baseTrans_ker T (Nat.le_add_left m k) _).mp h0)
    choose h hh using hdiv
    let gVal : ∀ k : ℕ, LaurentSeries (T.base k) :=
      fun k ↦ laurentMapHom (T.baseTrans (Nat.le_add_right k m)) (h k)
    have hg_compat : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂),
        laurentMapHom (T.baseTrans hk) (gVal k₂) = gVal k₁ := by
      intro k₁ k₂ hk
      have hk_add : k₁ + m ≤ k₂ + m := Nat.add_le_add_right hk m
      have h_mul : (p : LaurentSeries (T.base (k₁ + m))) ^ m *
          (h k₁ - laurentMapHom (T.baseTrans hk_add) (h k₂)) = 0 := by
        rw [mul_sub, ← hh k₁]
        have hcomp := s.compat hk_add
        rw [hh k₂, map_mul, map_pow, map_natCast] at hcomp
        rw [← hcomp, sub_self]
      have hmem := laurentSeries_base_p_flat T (Nat.le_add_left m k₁) _ h_mul
      rw [Nat.add_sub_cancel] at hmem
      have hzero : laurentMapHom (T.baseTrans (Nat.le_add_right k₁ m))
          (h k₁ - laurentMapHom (T.baseTrans hk_add) (h k₂)) = 0 :=
        (laurentMapHom_baseTrans_ker T (Nat.le_add_right k₁ m) _).mpr hmem
      rw [map_sub] at hzero
      have hcomp1 : laurentMapHom (T.baseTrans (Nat.le_add_right k₁ m))
          (laurentMapHom (T.baseTrans hk_add) (h k₂)) =
          laurentMapHom (T.baseTrans ((Nat.le_add_right k₁ m).trans hk_add)) (h k₂) := by
        rw [← RingHom.comp_apply, laurentMapHom_comp, T.baseTrans_comp]
      have hcomp2 : laurentMapHom (T.baseTrans hk) (gVal k₂) =
          laurentMapHom (T.baseTrans (hk.trans (Nat.le_add_right k₂ m))) (h k₂) := by
        dsimp [gVal]
        rw [← RingHom.comp_apply, laurentMapHom_comp, T.baseTrans_comp]
      rw [hcomp1.trans hcomp2.symm] at hzero
      exact (sub_eq_zero.mp hzero).symm
    refine Ideal.mem_span_singleton.mpr
      ⟨⟨gVal, hg_compat⟩, PadicLaurentSeries.ext (funext fun k ↦ ?_)⟩
    change s.val k = ((p : PadicLaurentSeries T) ^ m * ⟨gVal, hg_compat⟩).val k
    rw [val_mul]
    have hp_val : ((p : PadicLaurentSeries T) ^ m).val k = (p : LaurentSeries (T.base k)) ^ m := by
      rw [← proj_apply, map_pow, map_natCast]
    rw [hp_val]
    have hcomp := s.compat (Nat.le_add_right k m)
    rw [hh k, map_mul, map_pow, map_natCast] at hcomp
    exact hcomp.symm
  · intro hs
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [map_mul, map_pow, map_natCast]
    ext j
    rw [laurentSeries_natCast_pow_mul_coeff, T.base_natCast_pow_eq_zero m, zero_mul,
      HahnSeries.coeff_zero]

end PadicLaurentSeries

end PadicLaurentSeries

/-! ### 3. Katz's `p`-Adic `q`-Expansion Principle and Weight Congruence Corollaries -/

section QExpansionPrinciple

/-- Compatible family of mod-`p^m` `q`-expansion homomorphisms `q_m : V_m →+* (T.base m)⸨q⸩`
from `KatzModRingLevel T m` to `LaurentSeries (T.base m)`. -/
@[ext]
structure KatzQExpHom {p : ℕ} (T : PadicIgusaTower p) where
  /-- Level-`m` `q`-expansion homomorphism `V_m →+* (T.base m)⸨q⸩`. -/
  level : ∀ m : ℕ, KatzModRingLevel T m →+* LaurentSeries (T.base m)
  /-- Compatibility with vertical transitions `V_{m₂} →+* V_{m₁}` and `T.baseTrans`. -/
  compat : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂),
    (laurentMapHom (T.baseTrans h)).comp (level m₂) =
      (level m₁).comp (KatzModRingLevel.vert h)

namespace KatzQExpHom

theorem level_compat {p : ℕ} {T : PadicIgusaTower p} (q : KatzQExpHom T) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (x : KatzModRingLevel T m₂) :
    laurentMapHom (T.baseTrans h) (q.level m₂ x) = q.level m₁ (KatzModRingLevel.vert h x) :=
  congrArg (· x) (q.compat h)

/-- **Mod-`p` to mod-`p^m` `q`-expansion injectivity**: if `q.level 1` is injective on `V_1`,
then `q.level m` is injective on `V_m` for every `m : ℕ`. -/
theorem level_injective {p : ℕ} {T : PadicIgusaTower p} (q : KatzQExpHom T)
    (hq₁ : Function.Injective (q.level 1)) (m : ℕ) :
    Function.Injective (q.level m) := by
  induction m with
  | zero =>
    intro x y _
    have hx0 : x = 0 := by
      rw [← one_mul x, ← pow_zero (p : KatzModRingLevel T 0),
        KatzModRingLevel.natCast_pow_eq_zero T 0, zero_mul]
    have hy0 : y = 0 := by
      rw [← one_mul y, ← pow_zero (p : KatzModRingLevel T 0),
        KatzModRingLevel.natCast_pow_eq_zero T 0, zero_mul]
    exact hx0.trans hy0.symm
  | succ m ih =>
    intro x y hxy
    rw [← sub_eq_zero] at hxy ⊢
    rw [← map_sub] at hxy
    let d := x - y
    change d = 0
    have hvert : KatzModRingLevel.vert (Nat.le_succ m) d = 0 := by
      apply ih
      rw [map_zero, ← q.level_compat (Nat.le_succ m), hxy, map_zero]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
      ((KatzModRingLevel.vert_ker (Nat.le_succ m) d).mp hvert)
    have hmul0 : (p : LaurentSeries (T.base (m + 1))) ^ m * q.level (m + 1) u = 0 := by
      rw [← map_natCast (q.level (m + 1)), ← map_pow, ← map_mul, ← hu]
      exact hxy
    have hu_mem := laurentSeries_base_p_flat T (Nat.le_add_right m 1) (q.level (m + 1) u) hmul0
    rw [Nat.add_sub_cancel_left] at hu_mem
    have hred1 : q.level 1 (KatzModRingLevel.vert (Nat.le_add_left 1 m) u) = 0 := by
      rw [← q.level_compat (Nat.le_add_left 1 m)]
      exact (laurentMapHom_baseTrans_ker T (Nat.le_add_left 1 m) _).mpr hu_mem
    have hu_vert1 : KatzModRingLevel.vert (Nat.le_add_left 1 m) u = 0 := by
      apply hq₁
      rwa [map_zero]
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp
      ((KatzModRingLevel.vert_ker (Nat.le_add_left 1 m) u).mp hu_vert1)
    calc
      d = (p : KatzModRingLevel T (m + 1)) ^ m * ((p : KatzModRingLevel T (m + 1)) ^ 1 * v) := by
            rw [← hv, ← hu]
      _ = (p : KatzModRingLevel T (m + 1)) ^ (m + 1) * v := by
            rw [← mul_assoc, ← pow_add]
      _ = 0 := by
            rw [KatzModRingLevel.natCast_pow_eq_zero, zero_mul]

/-- Induced `q`-expansion ring homomorphism `V →+* \widehat{W⸨q⸩}`. -/
noncomputable def qExpHom {p : ℕ} {T : PadicIgusaTower p} (q : KatzQExpHom T) :
    KatzModularRing T →+* PadicLaurentSeries T where
  toFun f :=
    { val := fun m ↦ q.level m (f.val m)
      compat := fun h ↦ by rw [q.level_compat h, f.compat h] }
  map_one' := PadicLaurentSeries.ext (funext fun m ↦ by
    simp [KatzModularRing.val_one, PadicLaurentSeries.val_one])
  map_mul' _ _ := PadicLaurentSeries.ext (funext fun m ↦ by
    simp [KatzModularRing.val_mul, PadicLaurentSeries.val_mul])
  map_zero' := PadicLaurentSeries.ext (funext fun m ↦ by
    simp [KatzModularRing.val_zero, PadicLaurentSeries.val_zero])
  map_add' _ _ := PadicLaurentSeries.ext (funext fun m ↦ by
    simp [KatzModularRing.val_add, PadicLaurentSeries.val_add])

@[scoped simp]
theorem proj_qExpHom {p : ℕ} {T : PadicIgusaTower p} (q : KatzQExpHom T) (m : ℕ)
    (f : KatzModularRing T) :
    PadicLaurentSeries.proj m (qExpHom q f) = q.level m (KatzModularRing.proj m f) := by
  simp [qExpHom, PadicLaurentSeries.proj_apply, KatzModularRing.proj_apply]

/-- **`q`-Expansion Injectivity on `KatzModularRing T`**: if `q.level 1` is injective on `V_1`,
then `qExpHom q : V →+* \widehat{W⸨q⸩}` is injective. -/
theorem qExpHom_injective {p : ℕ} {T : PadicIgusaTower p} (q : KatzQExpHom T)
    (hq₁ : Function.Injective (q.level 1)) :
    Function.Injective (qExpHom q) := fun f g hfg ↦ by
  ext m
  exact q.level_injective hq₁ m (congrArg (fun s : PadicLaurentSeries T ↦ s.val m) hfg)

end KatzQExpHom

/-- **Katz's `p`-Adic `q`-Expansion Principle**: if `q.level 1` is injective on `V_1`, then for
every `f : KatzModularRing T` and `m : ℕ`, `f` is divisible by `p^m` in `V` if and only if its
`q`-expansion `q(f)` is divisible by `p^m` in `\widehat{W⸨q⸩}`. -/
theorem katz_padic_qExpansion_principle {p : ℕ} {T : PadicIgusaTower p} (q : KatzQExpHom T)
    (hq₁ : Function.Injective (q.level 1)) (m : ℕ) (f : KatzModularRing T) :
    KatzQExpHom.qExpHom q f ∈ Ideal.span {(p : PadicLaurentSeries T) ^ m} ↔
      f ∈ Ideal.span {(p : KatzModularRing T) ^ m} := by
  rw [← PadicLaurentSeries.proj_ker T m, KatzQExpHom.proj_qExpHom,
    ← KatzModularRing.proj_ker T m]
  exact ⟨fun h ↦ q.level_injective hq₁ m (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

theorem qExpHom_not_mem_span_one_iff {p : ℕ} {T : PadicIgusaTower p} (q : KatzQExpHom T)
    (hq₁ : Function.Injective (q.level 1)) (f : KatzModularRing T) :
    KatzModularRing.proj 1 f ≠ 0 ↔
      KatzQExpHom.qExpHom q f ∉ Ideal.span {(p : PadicLaurentSeries T) ^ 1} :=
  not_congr ((KatzModularRing.proj_ker T 1 f).trans
    (katz_padic_qExpansion_principle q hq₁ 1 f).symm)

/-- **Katz's Weight Congruence from `q`-Expansions (odd primes)**: for any odd prime `p` and
`m ≥ 1`, if `f₁, f₂ : KatzModularRing T` have integer weights `k₁, k₂ : ℤ` with
`q(f₁) - q(f₂) ∈ p^m \widehat{W⸨q⸩}` and `q(f₁) ∉ p \widehat{W⸨q⸩}`, then
`(p - 1) p^{m - 1} ∣ (k₁ - k₂)`. -/
theorem katz_weight_congruence_of_qExpansion_odd {p : ℕ} {T : PadicIgusaTower p}
    [Fact p.Prime] (hp2 : p ≠ 2) (q : KatzQExpHom T) (hq₁ : Function.Injective (q.level 1))
    {m : ℕ} (hm : 1 ≤ m) {f₁ f₂ : KatzModularRing T} {k₁ k₂ : ℤ}
    (hq_prim : KatzQExpHom.qExpHom q f₁ ∉ Ideal.span {(p : PadicLaurentSeries T) ^ 1})
    (hw₁ : IsIntWeight f₁ k₁) (hw₂ : IsIntWeight f₂ k₂)
    (hq_congr : KatzQExpHom.qExpHom q f₁ - KatzQExpHom.qExpHom q f₂ ∈
      Ideal.span {(p : PadicLaurentSeries T) ^ m}) :
    (((p - 1) * p ^ (m - 1) : ℕ) : ℤ) ∣ (k₁ - k₂) := by
  have hf_prim : KatzModularRing.proj 1 f₁ ≠ 0 :=
    (qExpHom_not_mem_span_one_iff q hq₁ f₁).mpr hq_prim
  have hf_congr : f₁ - f₂ ∈ Ideal.span {(p : KatzModularRing T) ^ m} := by
    rw [← katz_padic_qExpansion_principle q hq₁ m (f₁ - f₂), map_sub]
    exact hq_congr
  exact katz_weight_congruence_odd hp2 hm hf_prim hw₁ hw₂ hf_congr

/-- **Katz's Weight Congruence from `q`-Expansions (`p = 2`)**: for `m ≥ 2`, if
`f₁, f₂ : KatzModularRing T` have integer weights `k₁, k₂ : ℤ` with
`q(f₁) - q(f₂) ∈ 2^m \widehat{W⸨q⸩}` and `q(f₁) ∉ 2 \widehat{W⸨q⸩}`, then
`2^{m - 2} ∣ (k₁ - k₂)` and `2 ∣ (k₁ - k₂)`. -/
theorem katz_weight_congruence_of_qExpansion_two {T : PadicIgusaTower 2}
    (q : KatzQExpHom T) (hq₁ : Function.Injective (q.level 1))
    {m : ℕ} (hm : 2 ≤ m) {f₁ f₂ : KatzModularRing T} {k₁ k₂ : ℤ}
    (hq_prim : KatzQExpHom.qExpHom q f₁ ∉ Ideal.span {(2 : PadicLaurentSeries T) ^ 1})
    (hw₁ : IsIntWeight f₁ k₁) (hw₂ : IsIntWeight f₂ k₂)
    (hq_congr : KatzQExpHom.qExpHom q f₁ - KatzQExpHom.qExpHom q f₂ ∈
      Ideal.span {(2 : PadicLaurentSeries T) ^ m}) :
    ((2 ^ (m - 2) : ℕ) : ℤ) ∣ (k₁ - k₂) ∧ (2 : ℤ) ∣ (k₁ - k₂) := by
  have hf_prim : KatzModularRing.proj 1 f₁ ≠ 0 :=
    (qExpHom_not_mem_span_one_iff q hq₁ f₁).mpr hq_prim
  have hf_congr : f₁ - f₂ ∈ Ideal.span {((2 : ℕ) : KatzModularRing T) ^ m} := by
    rw [← katz_padic_qExpansion_principle q hq₁ m (f₁ - f₂), map_sub]
    exact hq_congr
  exact katz_weight_congruence_two hm hf_prim hw₁ hw₂ hf_congr

end QExpansionPrinciple

/-! ### 4. Non-Vacuity, Eisenstein, and Kubota–Leopoldt Witnesses -/

section Witnesses

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/- Non-vacuity witness: `E_4` has `5`-integral `q`-expansion coefficients congruent to `1 (mod 5)`
(since `4 = 5 - 1`) via `ModularForm.padicInt_dvd_lift_eisensteinCoeffRat_of_sub_one_dvd`, and
`tateLaurentCurve ℤ_[5]` is a genuine `5`-ordinary elliptic curve over `ℤ_[5]⸨q⸩`. -/
example (m : ℕ) (hm : 1 ≤ m) :
    (5 : ℤ_[5]) ∣
      Padic.lift (ModularForm.eisensteinCoeffRat 4 m : ℚ_[5])
        (ModularForm.norm_eisensteinCoeffRat_padic_le_one (p := 5) (by decide) (by decide)
          (by decide) m) ∧
    (tateLaurentCurve ℤ_[5]).IsElliptic ∧
    (tateLaurentCurve ℤ_[5]).formalGroup.IsOrdinary 5 :=
  ⟨ModularForm.padicInt_dvd_lift_eisensteinCoeffRat_of_sub_one_dvd (p := 5) (k := 4) (m := m)
      (by decide) (by decide) (by decide) hm,
    isElliptic_tateLaurentCurve ℤ_[5],
    isOrdinary_tateLaurentCurve ℤ_[5] (by decide)⟩

/- Kummer-congruence witness: for `p = 5`, `k = 2`, `k' = 6` (`2 ≡ 6 [MOD φ(5)]`),
`AbstractMeasure.norm_one_sub_p_pow_mul_bernoulli_div_sub_le` matches the weight-congruence
modulus `(5 - 1) 5^0 = 4`. -/
example :
    ‖(1 - (5 : ℚ_[5]) ^ (2 - 1)) * (bernoulli 2 : ℚ_[5]) / 2 -
      (1 - (5 : ℚ_[5]) ^ (6 - 1)) * (bernoulli 6 : ℚ_[5]) / 6‖ ≤ (5 : ℝ)⁻¹ := by
  have h := AbstractMeasure.norm_one_sub_p_pow_mul_bernoulli_div_sub_le (p := 5) (n := 1)
    (k := 2) (k' := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h.2.2

end Witnesses

end PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.PadicQExpansionPrinciple
