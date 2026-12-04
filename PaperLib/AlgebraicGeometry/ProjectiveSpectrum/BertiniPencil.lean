/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.ZeroDimPoints
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth
import PaperLib.AlgebraicGeometry.Singularity.AlgebraicThomSard
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.Regular.Permutability
import PaperLib.RingTheory.Regular.Transformation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.SerreCondition.Basic

/-!
# Bertini / Thom–Sard Complete-Intersection Slicing in Projective Space

Characteristic-zero Bertini / Thom–Sard perturbation of homogeneous regular sequences in
`K[X_0, ..., X_n]` over algebraically closed fields:
1. Irrelevant saturation of homogeneous ideals extended by a positive-degree regular element
   (`isSaturated_of_isRegular_snoc`) and affine chart transfer of height and radicality.
2. Generic Jacobian smoothness at minimal primes of radical polynomial ideals in characteristic
   zero via separable derivation vanishing (`exists_jacobianMinor_notMem_of_isRadical_charZero`).
3. One-step Bertini pencil slicing (`exists_bertini_pencil_isRadical`), iterated
   complete-intersection perturbation (`exists_reduced_completeIntersection_perturbation`), and
   concrete witnesses.

## Main declarations

* `MvPolynomial.isSaturated_of_isRegular_snoc`
* `MvPolynomial.exists_bertini_pencil_isRadical`
* `MvPolynomial.exists_reduced_completeIntersection_perturbation`
* `MvPolynomial.isSaturated_and_isRadical_projLine_rat`
-/

@[expose] public section

open Finset RingTheory.Sequence AlgebraicGeometry.Parahoric PaperLib.MvPolynomial
open scoped Matrix

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Affine chart transfer of height and radicality -/

section ChartTransfer

variable {K : Type*} [Field K] {n : ℕ}

private noncomputable def homogToPoly (m : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  aeval (m.insertNth Polynomial.X fun j ↦ Polynomial.C (X j) * Polynomial.X)

private lemma homogToPoly_of_isHomogeneous (m : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    homogToPoly m p = Polynomial.C (TauCeti.dehomogenize m p) * Polynomial.X ^ d := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_deg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hs)
  rw [TauCeti.dehomogenize_monomial, monomial_eq, monomial_eq, map_mul, map_mul, homogToPoly,
    algHom_C, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    map_prod, Fin.prod_univ_succAbove _ m, map_pow, aeval_X, Fin.insertNth_apply_same, map_prod]
  have hprod : (∏ j : Fin n, aeval (m.insertNth (α := fun _ ↦ Polynomial (MvPolynomial (Fin n) K))
      Polynomial.X fun j ↦ Polynomial.C (X j : MvPolynomial (Fin n) K) * Polynomial.X)
      ((X (m.succAbove j) : MvPolynomial (Fin (n + 1)) K) ^ s (m.succAbove j))) =
      Polynomial.C (∏ j : Fin n, (X j : MvPolynomial (Fin n) K) ^
        (Finsupp.equivFunOnFinite.symm (s ∘ m.succAbove)) j) *
      Polynomial.X ^ (∑ j : Fin n, s (m.succAbove j)) := by
    simp only [map_pow, aeval_X, Fin.insertNth_apply_succAbove, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, map_prod]
    rfl
  have hsum_deg : s m + ∑ j : Fin n, s (m.succAbove j) = d := by
    rw [← hs_deg, Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ m]
  rw [hprod, map_prod, ← hsum_deg, pow_add, show Polynomial.C (C (p.coeff s)) =
    algebraMap K (Polynomial (MvPolynomial (Fin n) K)) (p.coeff s) from rfl]
  ring

private noncomputable def dehomogAwayFwd (m : Fin (n + 1)) :
    Localization.Away (X m : MvPolynomial (Fin (n + 1)) K) →ₐ[K]
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) :=
  let Pm := Polynomial (MvPolynomial (Fin n) K)
  let Lt := Localization.Away (Polynomial.X : Pm)
  IsLocalization.liftAlgHom (M := Submonoid.powers (X m : MvPolynomial (Fin (n + 1)) K))
    (f := (IsScalarTower.toAlgHom K Pm Lt).comp (homogToPoly m)) (by
      rintro ⟨_, k, rfl⟩; rw [map_pow]
      have hu_t : IsUnit ((algebraMap Pm Lt).comp (homogToPoly m).toRingHom (X m)) := by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, homogToPoly,
          aeval_X, Fin.insertNth_apply_same]
        exact IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Pm)
      exact hu_t.pow k)

private noncomputable def dehomogAwayEquiv (m : Fin (n + 1)) :
    Localization.Away (X m : MvPolynomial (Fin (n + 1)) K) ≃ₐ[K]
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) := by
  let T := MvPolynomial (Fin (n + 1)) K; let Tm := MvPolynomial (Fin n) K
  let Pm := Polynomial Tm
  let LX := Localization.Away (X m : T); let Lt := Localization.Away (Polynomial.X : Pm)
  let fwd : LX →ₐ[K] Lt := dehomogAwayFwd m
  let tX : LX := algebraMap T LX (X m)
  have htX_unit : IsUnit tX := IsLocalization.Away.algebraMap_isUnit (X m : T)
  let tX_inv : LX := ↑htX_unit.unit⁻¹
  let ψTm : Tm →ₐ[K] LX := aeval fun j ↦ algebraMap T LX (X (m.succAbove j)) * tX_inv
  let ψPm : Pm →ₐ[K] LX := Polynomial.eval₂AlgHom ψTm tX fun _ ↦ Commute.all _ _
  have hψC : ∀ q : Tm, ψPm (Polynomial.C q) = ψTm q := fun q ↦ by
    change Polynomial.eval₂ ψTm.toRingHom tX (Polynomial.C q) = ψTm q; exact Polynomial.eval₂_C _ _
  have hψX : ψPm Polynomial.X = tX := by
    change Polynomial.eval₂ ψTm.toRingHom tX Polynomial.X = tX; exact Polynomial.eval₂_X _ _
  let bwd : Lt →ₐ[K] LX :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (Polynomial.X : Pm)) (f := ψPm) (by
      rintro ⟨_, k, rfl⟩; rw [map_pow, hψX]; exact htX_unit.pow k)
  have hfwd_eq : ∀ p : T, fwd (algebraMap T LX p) = algebraMap Pm Lt (homogToPoly m p) := fun p ↦ by
    change IsLocalization.lift _ (algebraMap T LX p) = _; rw [IsLocalization.lift_eq]; rfl
  have hbwd_eq : ∀ q : Pm, bwd (algebraMap Pm Lt q) = ψPm q := fun q ↦ by
    change IsLocalization.lift _ (algebraMap Pm Lt q) = _; rw [IsLocalization.lift_eq]; rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Pm))
    ext1
    · ext j
      have h2 : fwd tX_inv * algebraMap Pm Lt Polynomial.X = 1 := by
        have hmul : fwd tX_inv * fwd tX = 1 := by
          rw [← map_mul, show tX_inv * tX = 1 from htX_unit.val_inv_mul, map_one]
        rwa [show fwd tX = algebraMap Pm Lt Polynomial.X by
          rw [hfwd_eq]; simp [homogToPoly]] at hmul
      change fwd (bwd (algebraMap Pm Lt (Polynomial.C (X j)))) =
        algebraMap Pm Lt (Polynomial.C (X j))
      rw [hbwd_eq, hψC, show ψTm (X j) = algebraMap T LX (X (m.succAbove j)) * tX_inv from
        aeval_X _ j, map_mul, hfwd_eq]
      simp only [homogToPoly, aeval_X, Fin.insertNth_apply_succAbove, map_mul]
      rw [mul_assoc, mul_comm (algebraMap Pm Lt Polynomial.X), h2, mul_one]
    · change fwd (bwd (algebraMap Pm Lt Polynomial.X)) = algebraMap Pm Lt Polynomial.X
      rw [hbwd_eq, hψX, hfwd_eq]; simp [homogToPoly]
  · apply IsLocalization.algHom_ext (Submonoid.powers (X m : T))
    ext i; refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i
    · change bwd (fwd (algebraMap T LX (X m))) = algebraMap T LX (X m)
      rw [hfwd_eq]; simp [homogToPoly, hbwd_eq, hψX, tX]
    · change bwd (fwd (algebraMap T LX (X (m.succAbove j)))) =
        algebraMap T LX (X (m.succAbove j))
      rw [hfwd_eq, show homogToPoly m (X (m.succAbove j)) = Polynomial.C (X j) * Polynomial.X by
        simp [homogToPoly], map_mul, map_mul, hbwd_eq, hbwd_eq, hψC, hψX,
        show ψTm (X j) = algebraMap T LX (X (m.succAbove j)) * tX_inv from aeval_X _ j,
        mul_assoc, show tX_inv * tX = 1 from htX_unit.val_inv_mul, mul_one]

private lemma dehomogAwayEquiv_algebraMap (m : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) K) :
    dehomogAwayEquiv m (algebraMap _ (Localization.Away (X m)) p) =
      algebraMap (Polynomial (MvPolynomial (Fin n) K))
        (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)))
        (homogToPoly m p) := by
  change dehomogAwayFwd m (algebraMap _ _ p) = _
  change IsLocalization.lift _ (algebraMap _ _ p) = _
  rw [IsLocalization.lift_eq]; rfl

private lemma map_dehomogAwayEquiv_homogeneous (m : Fin (n + 1))
    (J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)) :
    (J.toIdeal.map (algebraMap _ (Localization.Away (X m)))).map
        (dehomogAwayEquiv m).toRingHom =
      (J.toIdeal.map (TauCeti.dehomogenize m)).map
        ((algebraMap (Polynomial (MvPolynomial (Fin n) K))
          (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)))).comp
          Polynomial.C) := by
  let T := MvPolynomial (Fin (n + 1)) K; let Pm := Polynomial (MvPolynomial (Fin n) K)
  let LX := Localization.Away (X m : T); let Lt := Localization.Away (Polynomial.X : Pm)
  have hu_t : IsUnit (algebraMap Pm Lt Polynomial.X) :=
    IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Pm)
  have hfwd_hom : ∀ {p : T} {d : ℕ}, p.IsHomogeneous d →
      dehomogAwayEquiv m (algebraMap T LX p) =
        algebraMap Pm Lt (Polynomial.C (TauCeti.dehomogenize m p)) *
          algebraMap Pm Lt Polynomial.X ^ d := fun hp ↦ by
    rw [dehomogAwayEquiv_algebraMap, homogToPoly_of_isHomogeneous m hp, map_mul, map_pow]
  apply le_antisymm
  · rw [Ideal.map_map, Ideal.map_le_iff_le_comap]; intro p hp
    rw [Ideal.mem_comap, ← sum_homogeneousComponent p, map_sum]
    refine Ideal.sum_mem _ fun d _ ↦ ?_
    have hdp := homogeneousComponent_mem_of_mem J.isHomogeneous hp d
    change dehomogAwayEquiv m (algebraMap T LX (homogeneousComponent d p)) ∈ _
    rw [hfwd_hom (homogeneousComponent_isHomogeneous d p)]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hdp))
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]; intro p hp
    rw [Ideal.mem_comap, Ideal.mem_comap, ← sum_homogeneousComponent p, map_sum, map_sum]
    refine Ideal.sum_mem _ fun d _ ↦ ?_
    have hdp := homogeneousComponent_mem_of_mem J.isHomogeneous hp d
    have hpow_u : IsUnit (algebraMap Pm Lt Polynomial.X ^ d) := hu_t.pow d
    have hmem_lhs : algebraMap Pm Lt
        (Polynomial.C (TauCeti.dehomogenize m (homogeneousComponent d p))) *
        algebraMap Pm Lt Polynomial.X ^ d ∈
        (J.toIdeal.map (algebraMap T LX)).map (dehomogAwayEquiv m).toRingHom := by
      rw [← hfwd_hom (homogeneousComponent_isHomogeneous d p)]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hdp)
    simpa [mul_assoc, hpow_u.mul_val_inv, mul_one] using
      Ideal.mul_mem_right (↑hpow_u.unit⁻¹ : Lt) _ hmem_lhs

private lemma ringKrullDim_mvPoly_fin (F : Type*) [Field F] (k : ℕ) :
    ringKrullDim (MvPolynomial (Fin k) F) = (k : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma height_le_height_map_dehomogenize (m : Fin (n + 1))
    (J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)) :
    J.toIdeal.height ≤ (J.toIdeal.map (TauCeti.dehomogenize m)).height := by
  let T := MvPolynomial (Fin (n + 1)) K; let Tm := MvPolynomial (Fin n) K
  let Pm := Polynomial Tm
  let LX := Localization.Away (X m : T); let Lt := Localization.Away (Polynomial.X : Pm)
  rw [(J.toIdeal.map (TauCeti.dehomogenize m)).height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP ↦ ?_
  have hP_prime : P.IsPrime := hP.1.1
  let Ppoly : Ideal Pm := P.map Polynomial.C
  have eQuot : Pm ⧸ Ppoly ≃+* Polynomial (Tm ⧸ P) :=
    (Ideal.polynomialQuotientEquivQuotientPolynomial P).symm
  have hPpoly_prime : Ppoly.IsPrime := by
    have : IsDomain (Tm ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP_prime
    exact (Ideal.Quotient.isDomain_iff_prime Ppoly).mp (eQuot.isDomain_iff.mpr inferInstance)
  have hdisj : Disjoint (Submonoid.powers (Polynomial.X : Pm) : Set Pm) (Ppoly : Set Pm) := by
    rw [Ideal.disjoint_powers_iff_notMem_of_isPrime]
    exact fun hX ↦ hP_prime.ne_top
      (Ideal.eq_top_of_isUnit_mem P (by simpa using (Ideal.mem_map_C_iff.mp hX) 1) isUnit_one)
  let PL : Ideal Lt := Ppoly.map (algebraMap Pm Lt)
  have hPL_prime : PL.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ Ppoly hPpoly_prime hdisj
  have hPL_ht : PL.height = Ppoly.height := by
    rw [← IsLocalization.height_under (Submonoid.powers (Polynomial.X : Pm)) PL,
      IsLocalization.under_map_of_isPrime_disjoint _ _ hPpoly_prime hdisj]
  have hPpoly_ht : Ppoly.height = P.height := by
    have h1 := Ideal.height_add_ringKrullDim_quotient_of_finiteType K Ppoly
    have h2 := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_mvPoly_fin K n,
      ringKrullDim_eq_of_ringEquiv eQuot, Polynomial.ringKrullDim_of_isNoetherianRing] at h1
    rw [ringKrullDim_mvPoly_fin K n] at h2
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (Tm ⧸ P) = d :=
      ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg K (Tm ⧸ P)⟩
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hPpoly_prime.ne_top)
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hP_prime.ne_top)
    rw [hd, ← ha] at h1; rw [hd, ← hb] at h2
    have ha_eq : a + d + 1 = n + 1 := by exact_mod_cast h1
    have hb_eq : b + d = n := by exact_mod_cast h2
    rw [← ha, ← hb]; exact_mod_cast (by omega : a = b)
  let QX : Ideal LX := PL.comap (dehomogAwayEquiv m).toRingHom
  have : QX.IsPrime := Ideal.comap_isPrime _ PL
  have hQX_ht : QX.height = PL.height := RingEquiv.height_comap (dehomogAwayEquiv m).toRingEquiv PL
  have hQ_ht : (QX.under T).height = P.height := by
    rw [IsLocalization.height_under (Submonoid.powers (X m : T)) QX, hQX_ht, hPL_ht, hPpoly_ht]
  have hJQ : J.toIdeal ≤ QX.under T := by
    have hmap_le : (J.toIdeal.map (algebraMap T LX)).map (dehomogAwayEquiv m).toRingHom ≤ PL := by
      rw [map_dehomogAwayEquiv_homogeneous m J, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_mono hP.1.2)
    exact fun x hx ↦ hmap_le (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
  exact hQ_ht ▸ Ideal.height_mono hJQ

private lemma isRadical_map_dehomogenize (m : Fin (n + 1))
    {J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)}
    (hrad : J.toIdeal.IsRadical) :
    (J.toIdeal.map (TauCeti.dehomogenize m)).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced] at hrad ⊢
  have : IsReduced (MvPolynomial (Fin (n + 1)) K ⧸ J.toIdeal) := hrad
  have : IsReduced (Localization.Away (Ideal.Quotient.mk J.toIdeal (X m))) :=
    isReduced_localizationPreserves
      (Submonoid.powers (Ideal.Quotient.mk J.toIdeal (X m)))
      (Localization.Away (Ideal.Quotient.mk J.toIdeal (X m))) hrad
  have : IsReduced (HomogeneousLocalization.Away J.quotientGrading
      (Ideal.Quotient.mk J.toIdeal (X m))) :=
    isReduced_of_injective (algebraMap _ _) (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (J.awayEquivDehomogenize m).symm.toRingHom
    (J.awayEquivDehomogenize m).symm.injective

private lemma sup_pow_le_pow_sup_pow {R : Type*} [CommSemiring R] (I J : Ideal R)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (I ⊔ J) ^ (a + b - 1) ≤ I ^ a ⊔ J ^ b := by
  suffices h : ∀ k a b : ℕ, 1 ≤ a → 1 ≤ b → a + b - 1 = k → (I ⊔ J) ^ k ≤ I ^ a ⊔ J ^ b from
    h (a + b - 1) a b ha hb rfl
  intro k; induction k with
  | zero => intro _ _ _ _ _; omega
  | succ k ih =>
    intro a b ha' hb' hk
    rw [pow_succ' (I ⊔ J) k, Ideal.sup_mul]
    refine sup_le ?_ ?_
    · rcases eq_or_lt_of_le ha' with rfl | ha_gt
      · rw [pow_one]; exact le_sup_of_le_left Ideal.mul_le_left
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        calc I * (I ⊔ J) ^ k ≤ I * (I ^ a' ⊔ J ^ b) :=
              Ideal.mul_mono_right (ih a' b (by omega) hb' (by omega))
          _ = I * I ^ a' ⊔ I * J ^ b := Ideal.mul_sup _ _ _
          _ ≤ I ^ (a' + 1) ⊔ J ^ b := by
            rw [pow_succ' I a']; exact sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right)
    · rcases eq_or_lt_of_le hb' with rfl | hb_gt
      · rw [pow_one]; exact le_sup_of_le_right Ideal.mul_le_left
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        calc J * (I ⊔ J) ^ k ≤ J * (I ^ a ⊔ J ^ b') :=
              Ideal.mul_mono_right (ih a b' ha' (by omega) (by omega))
          _ = J * I ^ a ⊔ J * J ^ b' := Ideal.mul_sup _ _ _
          _ ≤ I ^ a ⊔ J ^ (b' + 1) := by
            rw [pow_succ' J b']; exact sup_le (le_sup_of_le_left Ideal.mul_le_right) le_sup_right

private lemma isRadical_of_isSaturated_of_forall_dehomogenize
    {J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)}
    (hsat : J.IsSaturated)
    (hdeh : ∀ m : Fin (n + 1), (J.toIdeal.map (TauCeti.dehomogenize m)).IsRadical) :
    J.toIdeal.IsRadical := by
  classical
  intro p hp
  rw [← sum_homogeneousComponent p]
  refine J.toIdeal.sum_mem fun d _ ↦ ?_
  rcases homogeneousComponent_mem_of_mem J.isHomogeneous.radical hp d with ⟨k, hdp_k⟩
  choose N hN using fun m : Fin (n + 1) ↦
    MvPolynomial.exists_X_pow_mul_mem_of_dehomogenize_mem J m
      (homogeneousComponent_isHomogeneous d p)
      (hdeh m ⟨k, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hdp_k⟩)
  let M : ℕ := (∑ m : Fin (n + 1), N m) + 1
  have hfin_pow : ∀ S : Finset (Fin (n + 1)), S.Nonempty →
      (S.sup fun m ↦ Ideal.span {(X m : MvPolynomial (Fin (n + 1)) K)}) ^ ((∑ m ∈ S, N m) + 1) ≤
        S.sup fun m ↦ Ideal.span {(X m : MvPolynomial (Fin (n + 1)) K) ^ (N m + 1)} := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a => simp [Ideal.span_singleton_pow]
    | cons a S haS hSne ih =>
      rw [Finset.sum_cons, Finset.sup_cons, Finset.sup_cons]
      have hpow : (Ideal.span {(X a : MvPolynomial (Fin (n + 1)) K)} ⊔
          S.sup fun m ↦ Ideal.span {X m}) ^ (N a + ∑ m ∈ S, N m + 1) ≤
          Ideal.span {X a} ^ (N a + 1) ⊔
            (S.sup fun m ↦ Ideal.span {X m}) ^ (∑ m ∈ S, N m + 1) := by
        have h := sup_pow_le_pow_sup_pow (Ideal.span {(X a : MvPolynomial (Fin (n + 1)) K)})
          (S.sup fun m ↦ Ideal.span {X m}) (a := N a + 1) (b := ∑ m ∈ S, N m + 1)
          (Nat.succ_pos _) (Nat.succ_pos _)
        rwa [show (N a + 1) + (∑ m ∈ S, N m + 1) - 1 = N a + ∑ m ∈ S, N m + 1 by omega] at h
      exact hpow.trans (sup_le_sup (by rw [Ideal.span_singleton_pow]) ih)
  have hM_mul : ∀ g ∈ (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K) ^ M :
      HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)),
      g * homogeneousComponent d p ∈ J.toIdeal := fun g hg ↦ by
    have hspan_le : Ideal.span (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)) ≤
        (Finset.univ : Finset (Fin (n + 1))).sup fun m ↦ Ideal.span {X m} :=
      Ideal.span_le.mpr fun _ ⟨m, hm⟩ ↦ hm ▸
        (Finset.le_sup (f := fun m : Fin (n + 1) ↦ Ideal.span {X m}) (Finset.mem_univ m))
          (Ideal.mem_span_singleton_self _)
    have hg' := hfin_pow Finset.univ Finset.univ_nonempty
      ((Ideal.pow_right_mono (MvPolynomial.irrelevant_le_span_X.trans hspan_le) M) hg)
    have hle : ((Finset.univ : Finset (Fin (n + 1))).sup fun m ↦
        Ideal.span {(X m : MvPolynomial (Fin (n + 1)) K) ^ (N m + 1)}) ≤
        J.toIdeal.colon {homogeneousComponent d p} :=
      Finset.sup_le fun m _ ↦ (Ideal.span_singleton_le_iff_mem _).mpr <|
        Submodule.mem_colon_singleton.mpr (by
          rw [smul_eq_mul, _root_.pow_succ', mul_assoc]; exact J.toIdeal.mul_mem_left (X m) (hN m))
    exact Submodule.mem_colon_singleton.mp (hle hg')
  have hsat_mem : homogeneousComponent d p ∈ J.irrelevantSaturation :=
    HomogeneousIdeal.mem_irrelevantSaturation_iff.mpr ⟨M, hM_mul⟩
  rwa [HomogeneousIdeal.isSaturated_iff_irrelevantSaturation_eq_self.mp hsat] at hsat_mem

end ChartTransfer

/-! ### 2. Generic Jacobian smoothness in characteristic zero -/

section GenericJacobianSmoothness

private lemma det_submatrix_id_ne_zero_of_rank_ge {K : Type*} [Field K] {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) K) (hrank : s ≤ M.rank) :
    ∃ col : Fin s ↪ Fin n, (M.submatrix id col).det ≠ 0 := by
  obtain ⟨r, col, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank
  let er : Fin s ≃ Fin s :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, by simp⟩)
  refine ⟨col, fun h0 ↦ hdet ?_⟩
  rw [show M.submatrix r col = (M.submatrix id col).submatrix er id by ext i j; rfl]
  have hperm : ((M.submatrix id col).submatrix er id).det =
      Equiv.Perm.sign er * (M.submatrix id col).det := by
    simpa using Matrix.det_permute er (M.submatrix id col)
  rw [hperm, h0, mul_zero]

private lemma derivation_eq_zero_of_isIntegral_charZero {K F L : Type*}
    [Field K] [Field F] [Field L] [CharZero K] [Algebra K F] [Algebra K L] [Algebra F L]
    (D : Derivation K L L) (hDF : ∀ x : F, D (algebraMap F L x) = 0)
    {α : L} (hint : IsIntegral F α) : D α = 0 := by
  have hD_aeval : ∀ p : Polynomial F,
      D (Polynomial.aeval α p) = Polynomial.aeval α p.derivative * D α := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂, add_mul]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        D.leibniz, hDF c, smul_zero, add_zero, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]; ring
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hq_ne : Polynomial.aeval α (minpoly F α).derivative ≠ 0 :=
    (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval F α)
  exact (mul_eq_zero.mp (by rw [← hD_aeval, minpoly.aeval, map_zero])).resolve_left hq_ne

private noncomputable def dirDerivation {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) K) L] [IsScalarTower K (MvPolynomial (Fin n) K) L]
    (v : Fin n → L) : Derivation K (MvPolynomial (Fin n) K) L where
  toFun p := ∑ j : Fin n, algebraMap (MvPolynomial (Fin n) K) L (pderiv j p) * v j
  map_add' p q := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [RingHom.id_apply, Algebra.smul_def (R := K) (A := L), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(pderiv j).map_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]; ring
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change ∑ j : Fin n, algebraMap (MvPolynomial (Fin n) K) L (pderiv j (p * q)) * v j =
      p • (∑ j : Fin n, algebraMap (MvPolynomial (Fin n) K) L (pderiv j q) * v j) +
        q • (∑ j : Fin n, algebraMap (MvPolynomial (Fin n) K) L (pderiv j p) * v j)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Algebra.smul_def, Finset.mul_sum, mul_assoc]

private lemma dirDerivation_apply {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) K) L] [IsScalarTower K (MvPolynomial (Fin n) K) L]
    (v : Fin n → L) (p : MvPolynomial (Fin n) K) :
    dirDerivation (K := K) v p =
      ∑ j : Fin n, algebraMap (MvPolynomial (Fin n) K) L (pderiv j p) * v j := rfl

private lemma exists_jacobianMinor_notMem_of_isRadical_charZero
    {K : Type*} [Field K] [CharZero K] {n s : ℕ}
    (g : Fin s → MvPolynomial (Fin n) K)
    (hrad : (Ideal.ofList (List.ofFn g)).IsRadical)
    {P : Ideal (MvPolynomial (Fin n) K)} (hP : P ∈ (Ideal.ofList (List.ofFn g)).minimalPrimes)
    (hP_ht : P.height = s) :
    ∃ col : Fin s ↪ Fin n, jacobianMinor g col ∉ P := by
  classical
  have hP_prime : P.IsPrime := hP.1.1
  let R := MvPolynomial (Fin n) K; let I : Ideal R := Ideal.ofList (List.ofFn g)
  let Q := R ⧸ P; let L := FractionRing Q
  let φ : R →ₐ[K] L := (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K P)
  have halg_RL : ∀ p : R, algebraMap R L p = φ p := fun _ ↦ rfl
  have hφ_ker : ∀ p : R, φ p = 0 ↔ p ∈ P := fun p ↦ by
    change algebraMap Q L (Ideal.Quotient.mk P p) = 0 ↔ p ∈ P
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q L), Ideal.Quotient.eq_zero_iff_mem]
  have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  let S : Finset (Ideal R) := hfin.toFinset
  have hI_eq_inf : I = ⨅ P' ∈ S, P' := by
    conv_lhs => rw [show I = I.radical from hrad.radical.symm, ← Ideal.sInf_minimalPrimes]
    rw [sInf_eq_iInf]
    exact iInf_congr fun P' ↦ iInf_congr_Prop hfin.mem_toFinset.symm fun _ ↦ rfl
  obtain ⟨u, hu_other, hu_notP⟩ := MvPolynomial.exists_mem_other_minimalPrimes_notMem hP hfin
  have hu_mul : ∀ p ∈ P, u * p ∈ I := fun p hp ↦ by
    rw [hI_eq_inf]; simp only [Ideal.mem_iInf]; intro P' hP'S
    by_cases hEq : P' = P
    · rw [hEq]; exact Ideal.mul_mem_left P u hp
    · exact Ideal.mul_mem_right p P' (hu_other P' (Finset.mem_erase.mpr ⟨hEq, hP'S⟩))
  let JL : Matrix (Fin s) (Fin n) L := Matrix.of fun i j ↦ φ (pderiv j (g i))
  obtain ⟨t, η, hη_inj, hη_int⟩ := exists_integral_inj_algHom_of_fg K Q
  have ht_eq : s + t = n := by
    have hdim_Q : ringKrullDim Q = (t : WithBot ℕ∞) := by
      simpa [Nat.card_eq_fintype_card] using
        TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial η.toRingHom hη_inj hη_int
    have hadd := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
    rw [hP_ht, hdim_Q, ringKrullDim_mvPoly_fin K n] at hadd; exact_mod_cast hadd
  choose z hz using fun l : Fin t ↦ Ideal.Quotient.mk_surjective (η (X l))
  let Ψ : LinearMap.ker JL.mulVecLin →ₗ[L] (Fin t → L) :=
    { toFun := fun v l ↦ ∑ j : Fin n, φ (pderiv j (z l)) * v.1 j
      map_add' := fun v w ↦ by ext l; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext l; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv_ker
    let Dv : Derivation K R L := dirDerivation (K := K) v.1
    have hv_zero : ∀ l : Fin t, Dv (z l) = 0 := fun l ↦ by
      rw [show Dv (z l) = dirDerivation (K := K) v.1 (z l) from rfl, dirDerivation_apply]
      exact congr_fun (LinearMap.mem_ker.mp hv_ker) l
    have hDv_I : ∀ p ∈ I, Dv p = 0 := fun p hp ↦ by
      have hI_span : I = Ideal.span (Set.range g) := by
        rw [show I = Ideal.ofList (List.ofFn g) from rfl, Ideal.ofList]
        congr 1; ext r; simp [List.mem_ofFn]
      rw [hI_span] at hp
      refine (Submodule.span_induction (p := fun p _ ↦ p ∈ P ∧ Dv p = 0)
        (fun _ hx ↦ by
          rcases hx with ⟨i, rfl⟩
          have hv_i : (JL.mulVec v.1) i = 0 := congr_fun (LinearMap.mem_ker.mp v.2) i
          exact ⟨hP.1.2 (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)), by
            rw [show Dv (g i) = dirDerivation (K := K) v.1 (g i) from rfl, dirDerivation_apply]
            simp only [JL, Matrix.mulVec, dotProduct, Matrix.of_apply] at hv_i
            exact hv_i⟩)
        ⟨P.zero_mem, map_zero Dv⟩
        (fun _ _ _ _ hx hy ↦ ⟨P.add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩)
        (fun r x _ hx ↦ ⟨Ideal.mul_mem_left P r hx.1, by
          rw [smul_eq_mul, Dv.leibniz, hx.2, smul_zero, zero_add, Algebra.smul_def, halg_RL,
            (hφ_ker x).mpr hx.1, zero_mul]⟩) hp).2
    have hDv_P : ∀ p ∈ P, Dv p = 0 := fun p hp ↦ by
      have h0 : Dv (u * p) = 0 := hDv_I (u * p) (hu_mul p hp)
      rw [Dv.leibniz, Algebra.smul_def, Algebra.smul_def, halg_RL, halg_RL,
        (hφ_ker p).mpr hp, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left fun hu0 ↦ hu_notP ((hφ_ker u).mp hu0)
    let DQ : Derivation K Q L :=
      { toLinearMap := Submodule.liftQ (P.restrictScalars K) Dv.toLinearMap fun p hp ↦ hDv_P p hp
        map_one_eq_zero' := Dv.map_one_eq_zero
        leibniz' := fun x y ↦ by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Dv (p * q) = _
          rw [Dv.leibniz, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
            halg_RL, halg_RL]; rfl }
    let DL : Derivation K L L :=
      Derivation.extendLocalization (nonZeroDivisors Q) (fun y ↦ IsLocalization.map_units L y) DQ
    have hDL_mk : ∀ p : R, DL (φ p) = Dv p := fun p ↦ by
      change DL (algebraMap Q L (Ideal.Quotient.mk P p)) = Dv p
      rw [Derivation.extendLocalization_algebraMap]; rfl
    have hDL_η : ∀ h : MvPolynomial (Fin t) K, DL (algebraMap Q L (η h)) = 0 := fun h ↦ by
      induction h using MvPolynomial.induction_on with
      | C c =>
        rw [show algebraMap Q L (η (C c)) = algebraMap K L c by
          rw [← MvPolynomial.algebraMap_eq, η.commutes, ← IsScalarTower.algebraMap_apply K Q L],
          Derivation.map_algebraMap]
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_zero]
      | mul_X p l hp =>
        rw [map_mul, map_mul, DL.leibniz, hp, smul_zero, add_zero,
          show DL (algebraMap Q L (η (X l))) = 0 by
            rw [← hz l]; exact (hDL_mk (z l)).trans (hv_zero l), smul_zero]
    let A := MvPolynomial (Fin t) K; let F := FractionRing A
    let ι_FL : F →+* L := IsFractionRing.map (A := A) (K := F) (B := Q) (L := L) hη_inj
    have hι_eq : ∀ a : A, ι_FL (algebraMap A F a) = algebraMap Q L (η a) := IsLocalization.map_eq _
    let _ : Algebra F L := ι_FL.toAlgebra
    have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap Q L (Ideal.Quotient.mk P (C c)) = ι_FL (algebraMap A F (C c))
      rw [hι_eq, ← MvPolynomial.algebraMap_eq (R := K) (σ := Fin t), η.commutes]; rfl
    have hDL_F : ∀ x : F, DL (algebraMap F L x) = 0 := fun x ↦ by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      have hb0 : algebraMap F L (algebraMap A F b) ≠ 0 := by
        change ι_FL (algebraMap A F b) ≠ 0
        rw [hι_eq, map_ne_zero_iff _ (IsFractionRing.injective Q L)]
        exact fun h0 ↦ (mem_nonZeroDivisors_iff_ne_zero.mp hb) (hη_inj (h0.trans (map_zero η).symm))
      have h0 := congrArg DL (show algebraMap F L (algebraMap A F b) *
          algebraMap F L (algebraMap A F a / algebraMap A F b) =
          algebraMap F L (algebraMap A F a) by
        rw [← map_mul, mul_div_cancel₀ _ (by
          rw [map_ne_zero_iff _ (IsFractionRing.injective A F)]
          exact mem_nonZeroDivisors_iff_ne_zero.mp hb)])
      rw [DL.leibniz, show DL (algebraMap F L (algebraMap A F a)) = 0 by
            change DL (ι_FL _) = 0; rw [hι_eq]; exact hDL_η a,
        show DL (algebraMap F L (algebraMap A F b)) = 0 by
            change DL (ι_FL _) = 0; rw [hι_eq]; exact hDL_η b, smul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hb0
    apply Subtype.ext; ext j
    have hint_j : IsIntegral F (φ (X j)) := by
      obtain ⟨p, hp_monic, hp_eval⟩ := hη_int (Ideal.Quotient.mk P (X j))
      refine ⟨p.map (algebraMap A F), hp_monic.map _, ?_⟩
      change Polynomial.eval₂ ι_FL (φ (X j)) (p.map (algebraMap A F)) = 0
      rw [Polynomial.eval₂_map, show ι_FL.comp (algebraMap A F) = (algebraMap Q L).comp η.toRingHom
        from RingHom.ext hι_eq]
      change Polynomial.eval₂ ((algebraMap Q L).comp η.toRingHom)
        (algebraMap Q L (Ideal.Quotient.mk P (X j))) p = 0
      rw [← Polynomial.hom_eval₂, hp_eval, map_zero]
    have hDv_Xj : Dv (X j) = v.1 j := by
      rw [show Dv (X j) = dirDerivation (K := K) v.1 (X j) from rfl, dirDerivation_apply]
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [pderiv_X, Pi.single_eq_of_ne hj'.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp
    exact hDv_Xj.symm.trans
      ((hDL_mk (X j)).symm.trans (derivation_eq_zero_of_isIntegral_charZero DL hDL_F hint_j))
  have hker_le : Module.finrank L (LinearMap.ker JL.mulVecLin) ≤ t := by
    simpa [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hΨ_inj
  have hrank_add : JL.rank + Module.finrank L (LinearMap.ker JL.mulVecLin) = n := by
    rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨col, hdet_id⟩ := det_submatrix_id_ne_zero_of_rank_ge JL (by omega)
  refine ⟨col, fun hmem ↦ hdet_id ?_⟩
  have hφ_det : φ (jacobianMinor g col) = (JL.submatrix id col)ᵀ.det := by
    change φ.toRingHom (jacobianMinor g col) = _; rw [jacobianMinor_def, RingHom.map_det]; rfl
  rw [← Matrix.det_transpose, ← hφ_det]; exact (hφ_ker _).mpr hmem

end GenericJacobianSmoothness

/-! ### 3. Bertini / Thom–Sard pencil slicing and iterated perturbation -/

section BertiniMain

private lemma isHomogeneous_ofList {K : Type*} [Field K] {n : ℕ}
    {rs : List (MvPolynomial (Fin (n + 1)) K)}
    (hrs : ∀ r ∈ rs, ∃ d : ℕ, r.IsHomogeneous d) :
    Ideal.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) (Ideal.ofList rs) :=
  Ideal.homogeneous_span _ _ fun r hr ↦ hrs r hr

private lemma map_ofList_eq {R S : Type*} [CommSemiring R] [CommSemiring S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (φ : F) (rs : List R) :
    (Ideal.ofList rs).map φ = Ideal.ofList (rs.map φ) := by
  rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext y; simp

private lemma height_ofList_of_isRegular {K : Type*} [Field K] {n : ℕ}
    {rs : List (MvPolynomial (Fin (n + 1)) K)}
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) rs) :
    (Ideal.ofList rs).height = rs.length :=
  (TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_isRegular hreg).height_eq fun htop ↦
    hreg.top_ne_smul (by rw [Ideal.smul_eq_mul, Ideal.mul_top, htop])

private lemma one_le_deg_of_isRegular {K : Type*} [Field K] {n : ℕ}
    {rs : List (MvPolynomial (Fin (n + 1)) K)}
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) rs)
    {r : MvPolynomial (Fin (n + 1)) K} (hr : r ∈ rs) {d : ℕ} (hd : r.IsHomogeneous d) :
    1 ≤ d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  obtain ⟨c, rfl⟩ : ∃ c : K, r = C c := by
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hd
    exact ⟨r.coeff 0, hd⟩
  by_cases hc : c = 0
  · subst hc; rw [map_zero] at hr
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hr
    have hreg0 : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸
        (Ideal.ofList u • (⊤ : Submodule (MvPolynomial (Fin (n + 1)) K)
          (MvPolynomial (Fin (n + 1)) K)))) (0 : MvPolynomial (Fin (n + 1)) K) :=
      ((isWeaklyRegular_cons_iff _ 0 v).mp
        ((isWeaklyRegular_append_iff _ u (0 :: v)).mp hreg.toIsWeaklyRegular).2).1
    have htop_ne : (⊤ : Submodule (MvPolynomial (Fin (n + 1)) K)
        (MvPolynomial (Fin (n + 1)) K)) ≠ Ideal.ofList u • ⊤ := fun heq ↦
      hreg.top_ne_smul (top_unique (heq.le.trans (Submodule.smul_mono_left
        (Ideal.span_mono fun _ hx ↦ List.mem_append_left _ hx)))).symm
    have : Nontrivial (MvPolynomial (Fin (n + 1)) K ⧸
        (Ideal.ofList u • (⊤ : Submodule (MvPolynomial (Fin (n + 1)) K)
          (MvPolynomial (Fin (n + 1)) K)))) := Submodule.Quotient.nontrivial_iff.mpr htop_ne.symm
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (MvPolynomial (Fin (n + 1)) K ⧸
        (Ideal.ofList u • (⊤ : Submodule (MvPolynomial (Fin (n + 1)) K)
          (MvPolynomial (Fin (n + 1)) K))))
    exact hxy (hreg0 (by simp))
  · exact hreg.top_ne_smul (by
      rw [Ideal.smul_eq_mul, Ideal.mul_top,
        Ideal.eq_top_of_isUnit_mem (Ideal.ofList rs) (Ideal.subset_span hr)
          (IsUnit.map C (isUnit_iff_ne_zero.mpr hc))])

/-- If a homogeneous ideal `I` of `K[X_0, ..., X_n]` equals `Ideal.ofList rs` and `rs ++ [q]` is a
regular sequence with `q` homogeneous of positive degree `e ≥ 1`, then `I` is saturated. -/
theorem isSaturated_of_isRegular_snoc {K : Type*} [Field K] {n : ℕ}
    {I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)}
    {rs : List (MvPolynomial (Fin (n + 1)) K)} {q : MvPolynomial (Fin (n + 1)) K} {e : ℕ}
    (hI : I.toIdeal = Ideal.ofList rs) (hq : q.IsHomogeneous e) (he : 1 ≤ e)
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (rs ++ [q])) :
    I.IsSaturated := by
  let T := MvPolynomial (Fin (n + 1)) K
  intro x hx
  have hq_irr : q ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    change ((_root_.DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) q 0 :
      homogeneousSubmodule (Fin (n + 1)) K 0) : T) = 0
    erw [decomposition.decompose'_apply]
    rw [homogeneousComponent_of_mem hq]
    simp [show 0 ≠ e by omega]
  have hreg_q : IsSMulRegular (T ⧸ (Ideal.ofList rs • (⊤ : Submodule T T))) q :=
    (isWeaklyRegular_singleton_iff _ q).mp
      ((isWeaklyRegular_append_iff _ rs [q]).mp hreg.toIsWeaklyRegular).2
  have hsmul : (Ideal.ofList rs • (⊤ : Submodule T T)) = Ideal.ofList rs := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hx0 := hreg_q (show q • (Submodule.Quotient.mk x :
      T ⧸ (Ideal.ofList rs • (⊤ : Submodule T T))) = q • 0 by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hsmul]
    exact hI ▸ hx q hq_irr)
  rw [Submodule.Quotient.mk_eq_zero, hsmul] at hx0
  change x ∈ I.toIdeal; rwa [hI]

private lemma ofList_append_singleton_eq_span_snoc {R : Type*} [CommRing R] {s : ℕ}
    (g : Fin s → R) (h : R) :
    Ideal.ofList (List.ofFn g ++ [h]) = Ideal.span (Set.range (Fin.snoc g h)) := by
  rw [Ideal.ofList]; congr 1; ext x
  simp only [List.mem_append, List.mem_ofFn, List.mem_singleton, Set.mem_range]
  refine ⟨fun h' ↦ h'.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by rw [Fin.snoc_castSucc, hi]⟩)
      (fun hx ↦ ⟨Fin.last s, by rw [Fin.snoc_last, hx]⟩),
    fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (Or.inr (by rw [Fin.snoc_last]))
      (fun j ↦ Or.inl ⟨j, by rw [Fin.snoc_castSucc]⟩) i⟩

private lemma pderiv_inr_rename_inl {K : Type*} [CommSemiring K] {n : ℕ}
    (m : Fin (n + 1)) (p : MvPolynomial (Fin n) K) :
    pderiv (Sum.inr m) (rename (Sum.inl : Fin n → Fin n ⊕ Fin (n + 1)) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X p j hp => simp [map_mul, Derivation.leibniz, hp, pderiv_X]

private lemma exists_bertini_prime_avoid_poly
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n s : ℕ}
    (m : Fin (n + 1)) (gm : Fin s → MvPolynomial (Fin n) K) (fm qm : MvPolynomial (Fin n) K)
    (k : ℕ) {P0 : Ideal (MvPolynomial (Fin n) K)} (col : Fin s ↪ Fin n) :
    let ψParam : MvPolynomial (Fin n ⊕ Fin (n + 1)) K :=
      X (Sum.inr m) + ∑ j : Fin n, X (Sum.inr (m.succAbove j)) * X (Sum.inl j) ^ k
    let Φm : Fin (s + 1) → MvPolynomial (Fin n ⊕ Fin (n + 1)) K :=
      Fin.snoc (fun j ↦ rename Sum.inl (gm j)) (rename Sum.inl fm - ψParam * rename Sum.inl qm)
    let ψDeh (a : Fin (n + 1) → K) : MvPolynomial (Fin n) K :=
      C (a m) + ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k
    ∃ H : MvPolynomial (Fin (n + 1)) K, H ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a H ≠ 0 →
        (∀ Q ∈ (P0 ⊔ Ideal.span {jacobianMinor gm col}).minimalPrimes, qm ∉ Q →
          fm - ψDeh a * qm ∉ Q) ∧
        (∀ x : Fin n → K, eval x (jacobianMinor gm col) ≠ 0 → eval x qm ≠ 0 →
          (∀ j : Fin s, eval x (gm j) = 0) → eval x (fm - ψDeh a * qm) = 0 →
          (verticalJacobian Φm x a).rank = s + 1) := by
  classical
  intro ψParam Φm ψDeh
  let Tm := MvPolynomial (Fin n) K; let MP0 : Tm := jacobianMinor gm col
  let B0 : Ideal Tm := P0 ⊔ Ideal.span {MP0}
  have hfin_Q : B0.minimalPrimes.Finite := B0.finite_minimalPrimes_of_isNoetherianRing
  let SQ : Finset (Ideal Tm) := hfin_Q.toFinset.filter fun Q ↦ qm ∉ Q
  have hQ_poly : ∀ Q ∈ SQ, ∃ hQ : MvPolynomial (Fin (n + 1)) K, hQ ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a hQ ≠ 0 → fm - ψDeh a * qm ∉ Q := by
    intro Q hQS
    have hQmin : Q ∈ B0.minimalPrimes := hfin_Q.mem_toFinset.mp (Finset.mem_filter.mp hQS).1
    have : Q.IsPrime := hQmin.1.1
    have hqm_van : qm ∉ vanishingIdeal K (zeroLocus K Q) := by
      rw [IsPrime.vanishingIdeal_zeroLocus Q]; exact (Finset.mem_filter.mp hQS).2
    rw [mem_vanishingIdeal_iff] at hqm_van; push Not at hqm_van
    obtain ⟨xQ, hxQ_Q, hxQ_qm⟩ := hqm_van
    simp only [aeval_eq_eval] at hxQ_qm
    let hQ : MvPolynomial (Fin (n + 1)) K :=
      C (eval xQ fm) - (X m + ∑ j : Fin n, X (m.succAbove j) * C (xQ j ^ k)) * C (eval xQ qm)
    have hhQ_ne : hQ ≠ 0 := fun h0 ↦ by
      have hcoeff : hQ.coeff (Finsupp.single m 1) = 0 := by rw [h0]; rfl
      have hsum_c : (∑ j : Fin n, (X (m.succAbove j) : MvPolynomial (Fin (n + 1)) K) *
          C (xQ j ^ k)).coeff (Finsupp.single m 1) = 0 := by
        rw [coeff_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [mul_comm, coeff_C_mul, coeff_X]
        have hne : Finsupp.single (m.succAbove j) 1 ≠ Finsupp.single m 1 := fun heq ↦ by
          have := congrArg (fun e : Fin (n + 1) →₀ ℕ ↦ e m) heq
          simp [(Fin.succAbove_ne m j).symm] at this
        simp [hne]
      have hsingle_ne : (0 : Fin (n + 1) →₀ ℕ) ≠ Finsupp.single m 1 := fun h ↦ by
        have := congrArg (fun e : Fin (n + 1) →₀ ℕ ↦ e m) h; simp at this
      have hadd_c : ((X m : MvPolynomial (Fin (n + 1)) K) + ∑ j : Fin n,
          X (m.succAbove j) * C (xQ j ^ k)).coeff (Finsupp.single m 1) = 1 := by
        have hsplit : ((X m : MvPolynomial (Fin (n + 1)) K) + ∑ j : Fin n,
            X (m.succAbove j) * C (xQ j ^ k)).coeff (Finsupp.single m 1) =
            (X m : MvPolynomial (Fin (n + 1)) K).coeff (Finsupp.single m 1) +
            (∑ j : Fin n, X (m.succAbove j) * C (xQ j ^ k)).coeff (Finsupp.single m 1) := rfl
        rw [hsplit, hsum_c, add_zero, coeff_X]; simp
      simp only [hQ, coeff_sub, coeff_C, mul_comm _ (C (eval xQ qm)), coeff_C_mul, hadd_c,
        hsingle_ne, ↓reduceIte, zero_sub, mul_one] at hcoeff
      exact hxQ_qm (neg_eq_zero.mp hcoeff)
    refine ⟨hQ, hhQ_ne, fun a ha hmem ↦ ha ?_⟩
    exact (show eval a hQ = eval xQ (fm - ψDeh a * qm) by simp [hQ, ψDeh, mul_comm]).trans
      (by simpa [aeval_eq_eval] using hxQ_Q _ hmem)
  choose hQ hhQ_ne hhQ_ok using hQ_poly
  have hΦm_smooth : ∀ (x : Fin n → K) (a : Fin (n + 1) → K),
      eval (Sum.elim x a) (rename Sum.inl (MP0 * qm)) ≠ 0 →
      (∀ i, eval (Sum.elim x a) (Φm i) = 0) → IsJacobianSmoothAt Φm (Sum.elim x a) := by
    intro x a hopen hzero
    rw [eval_rename] at hopen
    have hopen' : eval x MP0 * eval x qm ≠ 0 := by simpa [Function.comp_def] using hopen
    rw [isJacobianSmoothAt_iff, TauCeti.mem_affineZeroLocus]
    refine ⟨hzero, le_antisymm (TauCeti.jacobiMatrixAt Φm (Sum.elim x a)).rank_le_card_height ?_⟩
    rw [Fintype.card_fin, Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let cEmb : Fin (s + 1) ↪ Fin n ⊕ Fin (n + 1) :=
      { toFun := Fin.snoc (α := fun _ ↦ Fin n ⊕ Fin (n + 1)) (Sum.inl ∘ col) (Sum.inr m)
        inj' := fun i₁ i₂ ↦ by
          refine Fin.lastCases ?_ (fun i₁' ↦ ?_) i₁
          · refine Fin.lastCases (fun _ ↦ rfl) (fun i₂' h ↦ ?_) i₂
            simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at h
            exact (Sum.inr_ne_inl h).elim
          · refine Fin.lastCases (fun h ↦ ?_) (fun i₂' h ↦ ?_) i₂
            · simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at h
              exact (Sum.inl_ne_inr h).elim
            · simp only [Fin.snoc_castSucc, Function.comp_apply] at h
              exact congrArg Fin.castSucc (col.injective (Sum.inl.inj h)) }
    have hc_last : cEmb (Fin.last s) = Sum.inr m :=
      Fin.snoc_last (α := fun _ ↦ Fin n ⊕ Fin (n + 1)) (Sum.inr m) (Sum.inl ∘ col)
    have hc_cast : ∀ i : Fin s, cEmb i.castSucc = Sum.inl (col i) := fun i ↦
      Fin.snoc_castSucc (α := fun _ ↦ Fin n ⊕ Fin (n + 1)) (Sum.inr m) (Sum.inl ∘ col) i
    refine ⟨Function.Embedding.refl _, cEmb, ?_⟩
    let A : Matrix (Fin (s + 1)) (Fin (s + 1)) K :=
      (TauCeti.jacobiMatrixAt Φm (Sum.elim x a)).submatrix (Function.Embedding.refl _) cEmb
    have hcol_last : ∀ i : Fin s, A i.castSucc (Fin.last s) = 0 := fun i ↦ by
      simp only [A, Matrix.submatrix_apply, Function.Embedding.refl_apply, hc_last,
        TauCeti.jacobiMatrixAt_apply, Φm, Fin.snoc_castSucc, pderiv_inr_rename_inl, map_zero]
    have hlast_last : A (Fin.last s) (Fin.last s) = - eval x qm := by
      simp only [A, Matrix.submatrix_apply, Function.Embedding.refl_apply, hc_last,
        TauCeti.jacobiMatrixAt_apply, Φm, Fin.snoc_last, map_sub, Derivation.leibniz,
        smul_eq_mul, pderiv_inr_rename_inl]
      have hψ1 : pderiv (Sum.inr m) ψParam = 1 := by
        simp only [ψParam, map_add, pderiv_X_self, map_sum, Derivation.leibniz, smul_eq_mul]
        rw [Finset.sum_eq_zero fun j _ ↦ by
          rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne (by simp), pderiv_X,
            Pi.single_eq_of_ne (by simp [Fin.succAbove_ne])]; simp, add_zero]
      rw [hψ1, mul_zero, zero_add, mul_one, map_zero, zero_sub, eval_rename]; rfl
    rw [Matrix.det_succ_column A (Fin.last s), Fin.sum_univ_castSucc,
      Finset.sum_eq_zero fun i _ ↦ by rw [hcol_last i, mul_zero, zero_mul], zero_add, hlast_last]
    have hsub_det :
        (A.submatrix (Fin.last s).succAbove (Fin.last s).succAbove).det = eval x MP0 := by
      rw [← Matrix.det_transpose, show MP0 = jacobianMinor gm col from rfl,
        jacobianMinor_def, RingHom.map_det]
      congr 1; ext i j
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.succAbove_last, A,
        Function.Embedding.refl_apply, hc_cast, TauCeti.jacobiMatrixAt_apply, Φm, Fin.snoc_castSucc,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      have hpd := pderiv_rename (f := (Sum.inl : Fin n → Fin n ⊕ Fin (n + 1)))
        Sum.inl_injective (col i) (gm j)
      rw [hpd, eval_rename]; rfl
    rw [hsub_det]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (neg_ne_zero.mpr (right_ne_zero_of_mul hopen'))) (left_ne_zero_of_mul hopen')
  obtain ⟨hTS, hhTS_ne, hhTS_ok⟩ :=
    exists_ne_zero_verticalJacobian_rank_eq Φm (rename Sum.inl (MP0 * qm)) hΦm_smooth
  refine ⟨hTS * ∏ Q ∈ SQ.attach, hQ Q.1 Q.2,
    mul_ne_zero hhTS_ne (Finset.prod_ne_zero_iff.mpr fun Q _ ↦ hhQ_ne Q.1 Q.2), fun a ha ↦ ?_⟩
  simp only [map_mul, map_prod] at ha
  refine ⟨fun Q hQmin hqm_notQ ↦ ?_, fun x hxM hxq hgx hfx ↦ ?_⟩
  · have hQS : Q ∈ SQ := Finset.mem_filter.mpr ⟨hfin_Q.mem_toFinset.mpr hQmin, hqm_notQ⟩
    exact hhQ_ok Q hQS a fun h0 ↦
      ha (by rw [Finset.prod_eq_zero (Finset.mem_attach SQ ⟨Q, hQS⟩) h0, mul_zero])
  · have haeval_inl : ∀ p : Tm, aeval (Sum.elim X (C ∘ a)) (rename Sum.inl p) = p := fun p ↦ by
      rw [aeval_rename, show Sum.elim X (C ∘ a) ∘ Sum.inl = X from rfl, aeval_X_left_apply]
    have hΦm_aeval : ∀ i, aeval (Sum.elim X (C ∘ a)) (Φm i) =
        Fin.snoc (α := fun _ ↦ Tm) gm (fm - ψDeh a * qm) i := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Φm, Fin.snoc_last, map_sub, map_mul, haeval_inl, ψParam, map_add, map_sum,
          map_pow, aeval_X, Sum.elim_inr, Sum.elim_inl, Function.comp_apply, ψDeh]
      · simp only [Φm, Fin.snoc_castSucc, haeval_inl]
    have hΦ0 : ∀ i : Fin (s + 1), eval (Sum.elim x a) (Φm i) = 0 := fun i ↦ by
      rw [← eval_aeval_sumElim_X_C, hΦm_aeval i]
      exact Fin.lastCases (by simpa using hfx) (fun j ↦ by simpa using hgx j) i
    simpa using hhTS_ok a (left_ne_zero_of_mul ha) x
      (by rw [eval_rename]; simpa [Function.comp_def] using mul_ne_zero hxM hxq) hΦ0

private lemma isRadical_dehomog_of_bertini_good
    {K : Type*} [Field K] [IsAlgClosed K] {n s : ℕ} (m : Fin (n + 1))
    (gm : Fin s → MvPolynomial (Fin n) K) (fm qm : MvPolynomial (Fin n) K)
    (k : ℕ) (a : Fin (n + 1) → K)
    (hIgm_unm : (Ideal.ofList (List.ofFn gm)).IsHeightUnmixed s)
    (hfin_P0 : (Ideal.ofList (List.ofFn gm)).minimalPrimes.Finite)
    (colP0 : ∀ P0 ∈ hfin_P0.toFinset, Fin s ↪ Fin n)
    (hcolP0 : ∀ P0 (h : P0 ∈ hfin_P0.toFinset), jacobianMinor gm (colP0 P0 h) ∉ P0)
    (hgood : ∀ P0 (h : P0 ∈ hfin_P0.toFinset),
      (∀ Q ∈ (P0 ⊔ Ideal.span {jacobianMinor gm (colP0 P0 h)}).minimalPrimes, qm ∉ Q →
        fm - (C (a m) + ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k) * qm ∉ Q) ∧
      (∀ x : Fin n → K, eval x (jacobianMinor gm (colP0 P0 h)) ≠ 0 → eval x qm ≠ 0 →
        (∀ j : Fin s, eval x (gm j) = 0) →
        eval x (fm - (C (a m) + ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k) * qm) = 0 →
        (verticalJacobian (Fin.snoc (fun j ↦ rename Sum.inl (gm j))
          (rename Sum.inl fm - (X (Sum.inr m) + ∑ j : Fin n, X (Sum.inr (m.succAbove j)) *
            X (Sum.inl j) ^ k) * rename Sum.inl qm)) x a).rank = s + 1))
    (hht_Ia : ((s + 1 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (Fin.snoc gm (fm - (C (a m) +
        ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k) * qm)))).height)
    (hht_Iaq : ((s + 2 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (Fin.snoc gm (fm - (C (a m) +
        ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k) * qm))) ⊔ Ideal.span {qm}).height) :
    (Ideal.span (Set.range (Fin.snoc gm (fm - (C (a m) +
      ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k) * qm)))).IsRadical := by
  classical
  let Tm := MvPolynomial (Fin n) K
  let ψDeh : Tm := C (a m) + ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ k
  let fs : Fin (s + 1) → Tm := Fin.snoc gm (fm - ψDeh * qm)
  let Iam : Ideal Tm := Ideal.span (Set.range fs)
  change Iam.IsRadical
  change ((s + 1 : ℕ) : ℕ∞) ≤ Iam.height at hht_Ia
  change ((s + 2 : ℕ) : ℕ∞) ≤ (Iam ⊔ Ideal.span {qm}).height at hht_Iaq
  by_cases hIam_top : Iam = ⊤
  · rw [hIam_top]; intro _ _; exact Submodule.mem_top
  have hIam_ofList : Iam = Ideal.ofList (List.ofFn gm ++ [fm - ψDeh * qm]) :=
    (ofList_append_singleton_eq_span_snoc gm _).symm
  have hIam_ht_le : ((List.ofFn gm ++ [fm - ψDeh * qm]).length : ℕ∞) ≤ Iam.height := by
    simpa [List.length_append, List.length_ofFn] using hht_Ia
  have hcm_quot : TauCeti.Ring.IsCohenMacaulay (Tm ⧸ Iam) := by
    rw [hIam_ofList] at hIam_top hIam_ht_le ⊢
    exact TauCeti.Ring.IsCohenMacaulay.quotient_ofList_of_le_height hIam_top hIam_ht_le
  have hIam_unm : Iam.IsHeightUnmixed (s + 1) := by
    rw [hIam_ofList] at hIam_top hIam_ht_le ⊢
    simpa using TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_le_height hIam_top hIam_ht_le
  rw [Ideal.isRadical_iff_quotient_reduced,
    TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one]
  refine ⟨?_, TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hcm_quot 1⟩
  rw [Ring.satisfiesSerreR_iff]; intro Pbar hPbar_prime hPbar_ht
  let P : Ideal Tm := Pbar.comap (Ideal.Quotient.mk Iam)
  have hP_prime : P.IsPrime := Ideal.comap_isPrime _ Pbar
  have hP_min : P ∈ Iam.minimalPrimes := (Ideal.minimalPrimes_eq_comap (I := Iam)).symm ▸
    ⟨Pbar, Ideal.height_eq_zero_iff.mp (le_antisymm (by simpa using hPbar_ht) bot_le), rfl⟩
  have hP_ht : P.height = (s + 1 : ℕ) := hIam_unm.height_eq_of_mem_minimalPrimes hP_min
  have hqm_notP : qm ∉ P := fun hqmP ↦ by
    have h1 := hht_Iaq.trans (Ideal.height_mono
      (sup_le hP_min.1.2 ((Ideal.span_singleton_le_iff_mem P).mpr hqmP)))
    rw [hP_ht] at h1; have : s + 2 ≤ s + 1 := by exact_mod_cast h1
    omega
  obtain ⟨P0, hP0_min, hP0_le⟩ := Ideal.exists_minimalPrimes_le
    ((show Ideal.ofList (List.ofFn gm) ≤ Iam by
      rw [hIam_ofList]; exact Ideal.span_mono fun _ h ↦ List.mem_append_left _ h).trans hP_min.1.2)
  have hP0S : P0 ∈ hfin_P0.toFinset := hfin_P0.mem_toFinset.mpr hP0_min
  obtain ⟨hAvoid, hTS⟩ := hgood P0 hP0S
  have hMP0_notP : jacobianMinor gm (colP0 P0 hP0S) ∉ P := fun hMP ↦ by
    obtain ⟨Q, hQ_min, hQ_le⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hP0_le ((Ideal.span_singleton_le_iff_mem P).mpr hMP))
    have : Q.IsPrime := hQ_min.1.1; have : P0.IsPrime := hP0_min.1.1
    have hP0_lt_Q : P0 < Q := lt_of_le_of_ne (le_sup_left.trans hQ_min.1.2) fun heq ↦ by
      have hmem := hQ_min.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      rw [← heq] at hmem; exact hcolP0 P0 hP0S hmem
    have hQ_ge : (s + 1 : ℕ∞) ≤ Q.height := by
      have hlt := Ideal.height_strict_mono_of_isPrime hP0_lt_Q
      rw [hIgm_unm.height_eq_of_mem_minimalPrimes hP0_min] at hlt
      exact Order.add_one_le_of_lt hlt
    have hQ_eq_P : Q = P := by
      by_contra hne
      have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hQ_le hne)
      rw [hP_ht] at hlt; exact lt_irrefl _ (lt_of_le_of_lt hQ_ge hlt)
    exact hAvoid Q hQ_min (hQ_eq_P ▸ hqm_notP)
      (hQ_eq_P ▸ hP_min.1.2 (Ideal.subset_span ⟨Fin.last s, Fin.snoc_last _ _⟩))
  have hprod_van : jacobianMinor gm (colP0 P0 hP0S) * qm ∉ vanishingIdeal K (zeroLocus K P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus P]; exact hP_prime.mul_notMem hMP0_notP hqm_notP
  rw [mem_vanishingIdeal_iff] at hprod_van; push Not at hprod_van
  obtain ⟨x, hxP, hx_prod⟩ := hprod_van
  simp only [aeval_eq_eval, map_mul, mul_ne_zero_iff] at hx_prod
  have hgx : ∀ j : Fin s, eval x (gm j) = 0 := fun j ↦ by
    simpa [aeval_eq_eval] using hxP (gm j)
      (hP_min.1.2 (Ideal.subset_span ⟨j.castSucc, Fin.snoc_castSucc _ _ _⟩))
  have hfx : eval x (fm - ψDeh * qm) = 0 := by
    simpa [aeval_eq_eval] using
      hxP _ (hP_min.1.2 (Ideal.subset_span ⟨Fin.last s, Fin.snoc_last _ _⟩))
  obtain ⟨col', hdet_id⟩ :=
    det_submatrix_id_ne_zero_of_rank_ge _ (hTS x hx_prod.1 hx_prod.2 hgx hfx).ge
  have haeval_inl : ∀ p : Tm, aeval (Sum.elim X (C ∘ a)) (rename Sum.inl p) = p := fun p ↦ by
    rw [aeval_rename, show Sum.elim X (C ∘ a) ∘ Sum.inl = X from rfl, aeval_X_left_apply]
  have hΦm_aeval : (fun i ↦ aeval (Sum.elim X (C ∘ a))
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n ⊕ Fin (n + 1)) K)
        (fun j ↦ rename Sum.inl (gm j))
        (rename Sum.inl fm - (X (Sum.inr m) + ∑ j : Fin n, X (Sum.inr (m.succAbove j)) *
          X (Sum.inl j) ^ k) * rename Sum.inl qm) i)) = fs := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [fs, Fin.snoc_last, map_sub, map_mul, haeval_inl, map_add, map_sum, map_pow,
        aeval_X, Sum.elim_inr, Sum.elim_inl, Function.comp_apply, ψDeh]
    · simp only [fs, Fin.snoc_castSucc, haeval_inl]
  have hjac_notP : jacobianMinor fs col' ∉ P := fun hmem ↦ hdet_id (by
    have heval0 : eval x (jacobianMinor fs col') = 0 := by simpa [aeval_eq_eval] using hxP _ hmem
    rw [← Matrix.det_transpose]; convert heval0 using 1
    rw [jacobianMinor_def, RingHom.map_det]; congr 1; ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      verticalJacobian_apply_eq_eval_pderiv_aeval, congr_fun hΦm_aeval,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply])
  exact isRegularLocalRing_of_jacobianMinor_notMem fs Pbar col' hjac_notP

private lemma exists_chart_bertini_poly
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n s : ℕ}
    (g : Fin s → MvPolynomial (Fin (n + 1)) K) (d : Fin s → ℕ)
    (f q : MvPolynomial (Fin (n + 1)) K) (b e : ℕ) (he : 1 ≤ e) (heb : e ≤ b)
    (hg : ∀ j, (g j).IsHomogeneous (d j)) (hf : f.IsHomogeneous b) (hq : q.IsHomogeneous e)
    (hd_pos : ∀ j, 1 ≤ d j)
    (hreg_a : ∀ a : Fin (n + 1) → K,
      IsRegular (MvPolynomial (Fin (n + 1)) K)
        (List.ofFn g ++ [f - (∑ l : Fin (n + 1), C (a l) * X l ^ (b - e)) * q, q]))
    (hIg_ht : (Ideal.ofList (List.ofFn g)).height = s)
    (hrad : (Ideal.ofList (List.ofFn g)).IsRadical) (m : Fin (n + 1)) :
    ∃ Hm : MvPolynomial (Fin (n + 1)) K, Hm ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a Hm ≠ 0 →
        ((Ideal.ofList (List.ofFn g ++
          [f - (∑ l : Fin (n + 1), C (a l) * X l ^ (b - e)) * q])).map
            (TauCeti.dehomogenize m)).IsRadical := by
  classical
  let T := MvPolynomial (Fin (n + 1)) K; let Tm := MvPolynomial (Fin n) K
  let ψOf (a : Fin (n + 1) → K) : T := ∑ l : Fin (n + 1), C (a l) * X l ^ (b - e)
  have hfq_hom : ∀ a, (f - ψOf a * q).IsHomogeneous b := fun a ↦ by
    have hψ_hom : (ψOf a).IsHomogeneous (b - e) :=
      IsHomogeneous.sum _ _ _ fun l _ ↦ (isHomogeneous_X_pow l (b - e)).C_mul (a l)
    have hmul := hψ_hom.mul hq; rw [Nat.sub_add_cancel heb] at hmul; exact hf.sub hmul
  let Ig_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn g), isHomogeneous_ofList fun r hr ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hg j⟩⟩
  let gm : Fin s → Tm := fun j ↦ TauCeti.dehomogenize m (g j)
  let fm : Tm := TauCeti.dehomogenize m f; let qm : Tm := TauCeti.dehomogenize m q
  let Igm : Ideal Tm := Ideal.ofList (List.ofFn gm)
  have hIgm_eq : Ig_hom.toIdeal.map (TauCeti.dehomogenize m) = Igm := by
    rw [show Ig_hom.toIdeal = Ideal.ofList (List.ofFn g) from rfl, map_ofList_eq, List.map_ofFn]
    rfl
  by_cases hIgm_top : Igm = ⊤
  · refine ⟨1, one_ne_zero, fun a _ ↦ ?_⟩
    have htop : (Ideal.ofList (List.ofFn g ++ [f - ψOf a * q])).map
        (TauCeti.dehomogenize m) = ⊤ :=
      top_unique (hIgm_top ▸ hIgm_eq ▸ Ideal.map_mono (Ideal.span_mono (by simp)))
    rw [htop]; intro _ _; exact Submodule.mem_top
  have hIgm_rad : Igm.IsRadical := hIgm_eq ▸ isRadical_map_dehomogenize m hrad
  have hIgm_ht_le : (s : ℕ∞) ≤ Igm.height :=
    hIgm_eq ▸ hIg_ht ▸ height_le_height_map_dehomogenize m Ig_hom
  have hIgm_unm : Igm.IsHeightUnmixed s := by
    simpa [List.length_ofFn] using TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_le_height
      hIgm_top (by simpa [List.length_ofFn] using hIgm_ht_le)
  have hfin_P0 : Igm.minimalPrimes.Finite := Igm.finite_minimalPrimes_of_isNoetherianRing
  choose colP0 hcolP0 using fun P0 (hP0S : P0 ∈ hfin_P0.toFinset) ↦
    exists_jacobianMinor_notMem_of_isRadical_charZero gm hIgm_rad
      (hfin_P0.mem_toFinset.mp hP0S)
      (hIgm_unm.height_eq_of_mem_minimalPrimes (hfin_P0.mem_toFinset.mp hP0S))
  choose HP0 hHP0_ne hHP0_ok using fun P0 (h : P0 ∈ hfin_P0.toFinset) ↦
    exists_bertini_prime_avoid_poly m gm fm qm (b - e) (P0 := P0) (colP0 P0 h)
  let Hm : MvPolynomial (Fin (n + 1)) K := ∏ P0 ∈ hfin_P0.toFinset.attach, HP0 P0.1 P0.2
  refine ⟨Hm, Finset.prod_ne_zero_iff.mpr fun P0 _ ↦ hHP0_ne P0.1 P0.2, fun a ha ↦ ?_⟩
  have hψ_deh : TauCeti.dehomogenize m (ψOf a) =
      C (a m) + ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ (b - e) := by
    simp only [ψOf, Fin.sum_univ_succAbove _ m, map_add, map_sum, map_mul, map_pow,
      TauCeti.dehomogenize_X, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      one_pow, mul_one, algHom_C, MvPolynomial.algebraMap_eq]
  have hIam_eq : (Ideal.ofList (List.ofFn g ++ [f - ψOf a * q])).map (TauCeti.dehomogenize m) =
      Ideal.span (Set.range (Fin.snoc gm (fm - (C (a m) +
        ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ (b - e)) * qm))) := by
    rw [map_ofList_eq, List.map_append, List.map_ofFn, List.map_cons, List.map_nil, map_sub,
      map_mul, hψ_deh]
    exact ofList_append_singleton_eq_span_snoc gm _
  rw [hIam_eq]
  let Ia_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn g ++ [f - ψOf a * q]), isHomogeneous_ofList fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hg j⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨b, hfq_hom a⟩⟩
  have hreg_Ia : IsRegular T (List.ofFn g ++ [f - ψOf a * q]) :=
    (hreg_a a).sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
      (List.sublist_append_left (List.ofFn g ++ [f - ψOf a * q]) [q] |>.trans
        (by simp [ψOf, List.append_assoc])) fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hd_pos j, hg j⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨b, le_trans he heb, hfq_hom a⟩
          · rcases List.mem_singleton.mp hr with rfl; exact ⟨e, he, hq⟩
  have hht_Ia : ((s + 1 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (Fin.snoc gm (fm - (C (a m) +
        ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ (b - e)) * qm)))).height := by
    rw [← hIam_eq, ← show Ia_hom.toIdeal.height = ((s + 1 : ℕ) : ℕ∞) by
      simpa [Ia_hom] using height_ofList_of_isRegular hreg_Ia]
    exact height_le_height_map_dehomogenize m Ia_hom
  let Iaq_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn g ++ [f - ψOf a * q, q]), isHomogeneous_ofList fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hg j⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨b, hfq_hom a⟩
        · rcases List.mem_singleton.mp hr with rfl; exact ⟨e, hq⟩⟩
  have hht_Iaq : ((s + 2 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (Fin.snoc gm (fm - (C (a m) +
        ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ (b - e)) * qm))) ⊔ Ideal.span {qm}).height := by
    have hmap_eq : Iaq_hom.toIdeal.map (TauCeti.dehomogenize m) =
        Ideal.span (Set.range (Fin.snoc gm (fm - (C (a m) +
          ∑ j : Fin n, C (a (m.succAbove j)) * X j ^ (b - e)) * qm))) ⊔ Ideal.span {qm} := by
      have hlist : List.ofFn g ++ [f - ψOf a * q, q] = (List.ofFn g ++ [f - ψOf a * q]) ++ [q] := by
        simp [List.append_assoc]
      rw [show Iaq_hom.toIdeal = Ideal.ofList (List.ofFn g ++ [f - ψOf a * q, q]) from rfl,
        hlist, Ideal.ofList_append, Ideal.map_sup, hIam_eq, Ideal.ofList_singleton,
        Ideal.map_span, Set.image_singleton]
    rw [← hmap_eq, ← show Iaq_hom.toIdeal.height = ((s + 2 : ℕ) : ℕ∞) by
      simpa [Iaq_hom] using height_ofList_of_isRegular (hreg_a a)]
    exact height_le_height_map_dehomogenize m Iaq_hom
  exact isRadical_dehomog_of_bertini_good m gm fm qm (b - e) a hIgm_unm hfin_P0 colP0 hcolP0
    (fun P0 hP0S ↦ hHP0_ok P0 hP0S a fun h0 ↦ ha (by
      simp only [Hm, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨P0, hP0S⟩) h0)) hht_Ia hht_Iaq

/-- **One-step Bertini / Thom–Sard pencil slicing**: over an algebraically closed field `K` of
characteristic zero, if `(g_0, ..., g_{s-1}, f, q)` (`1 ≤ e ≤ b`) is a homogeneous regular
sequence in `K[X_0, ..., X_n]` with `(g_0, ..., g_{s-1})` radical, then there exists a homogeneous
form `ψ` of degree `b - e` such that `(g_0, ..., g_{s-1}, f - ψ * q, q)` remains regular and
`(g_0, ..., g_{s-1}, f - ψ * q)` is radical. -/
theorem exists_bertini_pencil_isRadical
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n s : ℕ}
    (g : Fin s → MvPolynomial (Fin (n + 1)) K) (d : Fin s → ℕ)
    (f q : MvPolynomial (Fin (n + 1)) K) (b e : ℕ) (he : 1 ≤ e) (heb : e ≤ b)
    (hg : ∀ j, (g j).IsHomogeneous (d j)) (hf : f.IsHomogeneous b) (hq : q.IsHomogeneous e)
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn g ++ [f, q]))
    (hrad : (Ideal.ofList (List.ofFn g)).IsRadical) :
    ∃ ψ : MvPolynomial (Fin (n + 1)) K,
      ψ.IsHomogeneous (b - e) ∧
      IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn g ++ [f - ψ * q, q]) ∧
      (Ideal.ofList (List.ofFn g ++ [f - ψ * q])).IsRadical := by
  classical
  let T := MvPolynomial (Fin (n + 1)) K
  have hd_pos : ∀ j : Fin s, 1 ≤ d j := fun j ↦
    one_le_deg_of_isRegular hreg (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)) (hg j)
  have hb_pos : 1 ≤ b := le_trans he heb
  have hrs_pos : ∀ r ∈ List.ofFn g ++ [f, q],
      ∃ k ≥ 1, r ∈ homogeneousSubmodule (Fin (n + 1)) K k := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hd_pos j, hg j⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨b, hb_pos, hf⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨e, he, hq⟩
  let ψOf (a : Fin (n + 1) → K) : T := ∑ l : Fin (n + 1), C (a l) * X l ^ (b - e)
  have hψ_hom : ∀ a, (ψOf a).IsHomogeneous (b - e) := fun a ↦
    IsHomogeneous.sum _ _ _ fun l _ ↦ (isHomogeneous_X_pow l (b - e)).C_mul (a l)
  have hfq_hom : ∀ a, (f - ψOf a * q).IsHomogeneous b := fun a ↦ by
    have hmul := (hψ_hom a).mul hq; rw [Nat.sub_add_cancel heb] at hmul; exact hf.sub hmul
  have hreg_a : ∀ a, IsRegular T (List.ofFn g ++ [f - ψOf a * q, q]) := fun a ↦ by
    have h1 : IsRegular T (List.ofFn g ++ [q, f]) :=
      hreg.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
        ((List.Perm.swap q f []).append_left (List.ofFn g)) hrs_pos
    have hz : -(ψOf a * q) ∈ Ideal.ofList (List.ofFn g ++ [q]) :=
      Submodule.neg_mem _ (Ideal.mul_mem_left _ _
        (Ideal.subset_span (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
    have h2 : IsRegular T (List.ofFn g ++ [q, f - ψOf a * q]) := by
      have h1' : IsRegular T ((List.ofFn g ++ [q]) ++ [f]) := by simpa [List.append_assoc] using h1
      simpa [List.append_assoc, sub_eq_add_neg] using
        (isRegular_append_add_cons_iff T (List.ofFn g ++ [q]) [] f hz).mpr h1'
    refine h2.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
      ((List.Perm.swap (f - ψOf a * q) q []).append_left (List.ofFn g)) fun r hr ↦ ?_
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hd_pos j, hg j⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨e, he, hq⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨b, hb_pos, hfq_hom a⟩
  have hIg_ht : (Ideal.ofList (List.ofFn g)).height = s := by
    simpa [List.length_ofFn] using height_ofList_of_isRegular
      (hreg.sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
        (List.sublist_append_left _ _) hrs_pos)
  choose Hm hHm_ne hHm_ok using
    exists_chart_bertini_poly g d f q b e he heb hg hf hq hd_pos hreg_a hIg_ht hrad
  let H : MvPolynomial (Fin (n + 1)) K := ∏ m : Fin (n + 1), Hm m
  have hex_a : ∃ a : Fin (n + 1) → K, eval a H ≠ 0 := by
    by_contra hall; push Not at hall
    exact (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hHm_ne m) (MvPolynomial.funext fun a ↦ hall a)
  obtain ⟨a, ha⟩ := hex_a
  refine ⟨ψOf a, hψ_hom a, hreg_a a, ?_⟩
  let Ia_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn g ++ [f - ψOf a * q]), isHomogeneous_ofList fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hg j⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨b, hfq_hom a⟩⟩
  exact isRadical_of_isSaturated_of_forall_dehomogenize
    (isSaturated_of_isRegular_snoc (I := Ia_hom) rfl hq he
      (by simpa [List.append_assoc] using hreg_a a))
    fun m ↦ hHm_ok m a fun h0 ↦ ha (by
      simp only [H, map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ m) h0)

private lemma exists_perturbation_prefix
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (a : Fin (n + 1) → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (a i)) (ha_pos : ∀ i, 1 ≤ a i)
    (k : Fin (n + 1)) (hdeg_ge : ∀ j : Fin n, ¬ j.1 < k.1 → a k ≤ a (k.succAbove j))
    (hreg_base : IsRegular (MvPolynomial (Fin (n + 1)) K)
      (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [f k]))
    (hrad : (Ideal.ofList (List.ofFn fun i : Fin k.1 ↦ f ⟨i.1, lt_trans i.2 k.2⟩)).IsRadical)
    (m : ℕ) (hkm : k.1 ≤ m) (hmn : m ≤ n) :
    ∃ ψm : Fin m → MvPolynomial (Fin (n + 1)) K,
      (∀ j : Fin m, j.1 < k.1 → ψm j = 0) ∧
      (∀ j : Fin m, (ψm j).IsHomogeneous (a (k.succAbove ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) - a k)) ∧
      let gm : Fin m → MvPolynomial (Fin (n + 1)) K :=
        fun j ↦ f (k.succAbove ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) - ψm j * f k
      let tail : Fin (n - m) → MvPolynomial (Fin (n + 1)) K :=
        fun j ↦ f (k.succAbove ⟨m + j.1, by omega⟩)
      IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn gm ++ List.ofFn tail ++ [f k]) ∧
      (Ideal.ofList (List.ofFn gm)).IsRadical := by
  let T := MvPolynomial (Fin (n + 1)) K
  obtain ⟨t, rfl⟩ : ∃ t, m = k.1 + t := ⟨m - k.1, by omega⟩
  induction t with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ isHomogeneous_zero _ _ _, ?_, ?_⟩
    · have hcat : List.ofFn (fun j : Fin (k.1 + 0) ↦
          f (k.succAbove ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) - 0 * f k) ++
          List.ofFn (fun j : Fin (n - (k.1 + 0)) ↦ f (k.succAbove ⟨k.1 + 0 + j.1, by omega⟩)) =
          List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) := by
        apply List.ext_getElem (by simp; omega); intro i hi₁ hi₂
        by_cases hik : i < k.1
        · rw [List.getElem_append_left (by rw [List.length_ofFn]; omega)]; simp
        · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn, add_zero]; congr 2; ext; dsimp; omega
      change IsRegular T (_ ++ [f k]); rw [hcat]; exact hreg_base
    · convert hrad using 2
      apply List.ext_getElem (by simp); intro i hi₁ _
      simp only [List.getElem_ofFn, zero_mul, sub_zero]; congr 1
      exact Fin.succAbove_of_castSucc_lt k ⟨i, lt_of_lt_of_le (by simpa using hi₁) hmn⟩
        (by simpa [Fin.lt_def] using hi₁)
  | succ t ih =>
    have hmn' : k.1 + t ≤ n := by omega
    obtain ⟨ψm, hψ_lt, hψ_hom, hreg_m, hrad_m⟩ := ih (by omega) hmn'
    let s := k.1 + t; have hs_lt : s < n := by omega
    let gm : Fin s → T := fun j ↦ f (k.succAbove ⟨j.1, lt_of_lt_of_le j.2 hmn'⟩) - ψm j * f k
    let f_next : T := f (k.succAbove ⟨s, hs_lt⟩)
    let rest : Fin (n - (s + 1)) → T := fun j ↦ f (k.succAbove ⟨s + 1 + j.1, by omega⟩)
    have hgm_hom : ∀ j : Fin s,
        (gm j).IsHomogeneous (a (k.succAbove ⟨j.1, lt_of_lt_of_le j.2 hmn'⟩)) := fun j ↦ by
      by_cases hjk : j.1 < k.1
      · simp only [gm, hψ_lt j hjk, zero_mul, sub_zero]; exact hf _
      · have hmul := (hψ_hom j).mul (hf k)
        rw [Nat.sub_add_cancel (hdeg_ge ⟨j.1, lt_of_lt_of_le j.2 hmn'⟩ hjk)] at hmul
        exact (hf _).sub hmul
    have htail_split : List.ofFn (fun j : Fin (n - s) ↦ f (k.succAbove ⟨s + j.1, by omega⟩)) =
        f_next :: List.ofFn rest := by
      apply List.ext_getElem (by simp; omega); intro i _ _
      cases i with
      | zero => simp [f_next]
      | succ i =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ, rest]; congr 2; ext; dsimp; omega
    have hreg_split : IsRegular T (List.ofFn gm ++ f_next :: List.ofFn rest ++ [f k]) := by
      change IsRegular T (List.ofFn gm ++
        List.ofFn (fun j : Fin (n - s) ↦ f (k.succAbove ⟨s + j.1, by omega⟩)) ++ [f k]) at hreg_m
      rwa [htail_split] at hreg_m
    have hall_pos : ∀ r ∈ List.ofFn gm ++ f_next :: List.ofFn rest ++ [f k],
        ∃ d ≥ 1, r ∈ homogeneousSubmodule (Fin (n + 1)) K d := fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hgm_hom j⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨_, ha_pos _, hf _⟩
          · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hf _⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨_, ha_pos _, hf k⟩
    have hsub : List.Sublist (List.ofFn gm ++ [f_next, f k])
        (List.ofFn gm ++ f_next :: List.ofFn rest ++ [f k]) := by
      rw [List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl _)
        (List.Sublist.cons_cons f_next (List.sublist_append_right _ _))
    have hreg_step : IsRegular T (List.ofFn gm ++ [f_next, f k]) :=
      hreg_split.sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K) hsub hall_pos
    have hak_le : a k ≤ a (k.succAbove ⟨s, hs_lt⟩) := hdeg_ge ⟨s, hs_lt⟩ (by dsimp [s]; omega)
    obtain ⟨ψ_next, hψ_next_hom, _, hrad_next⟩ := exists_bertini_pencil_isRadical gm
      (fun j ↦ a (k.succAbove ⟨j.1, lt_of_lt_of_le j.2 hmn'⟩))
      f_next (f k) (a (k.succAbove ⟨s, hs_lt⟩)) (a k) (ha_pos k) hak_le
      hgm_hom (hf _) (hf k) hreg_step hrad_m
    let ψm' : Fin (s + 1) → T := Fin.snoc (α := fun _ ↦ T) ψm ψ_next
    have hgm'_eq : List.ofFn (fun j : Fin (s + 1) ↦
        f (k.succAbove ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) - ψm' j * f k) =
        List.ofFn gm ++ [f_next - ψ_next * f k] := by
      apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append,
        List.length_singleton])
      intro i hi₁ _; rw [List.getElem_ofFn]
      by_cases his : i < s
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact his), List.getElem_ofFn]
        have hsnoc : ψm' ⟨i, by omega⟩ = ψm ⟨i, his⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ T) ψ_next ψm ⟨i, his⟩
        rw [hsnoc]
      · have hi_eq : i = s := by rw [List.length_ofFn] at hi₁; omega
        subst hi_eq
        rw [List.getElem_append_right (by rw [List.length_ofFn])]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
        have hsnoc : ψm' (Fin.last s) = ψ_next :=
          Fin.snoc_last (α := fun _ ↦ T) ψ_next ψm
        exact congrArg (fun x ↦ f_next - x * f k) hsnoc
    refine ⟨ψm', fun j hj ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
    · refine Fin.lastCases (fun hj ↦ by dsimp [Fin.last, s] at hj; omega)
        (fun j' hj ↦ (Fin.snoc_castSucc (α := fun _ ↦ T) ψ_next ψm j').trans (hψ_lt j' hj)) j hj
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · change (Fin.snoc (α := fun _ ↦ T) ψm ψ_next (Fin.last s)).IsHomogeneous _
        rw [Fin.snoc_last (α := fun _ ↦ T) ψ_next ψm]
        exact hψ_next_hom
      · change (Fin.snoc (α := fun _ ↦ T) ψm ψ_next j'.castSucc).IsHomogeneous _
        rw [Fin.snoc_castSucc (α := fun _ ↦ T) ψ_next ψm j']
        exact hψ_hom j'
    · have hreg_p1 : IsRegular T ((List.ofFn gm ++ [f k]) ++ f_next :: List.ofFn rest) :=
        hreg_split.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
          (by rw [List.append_assoc, List.append_assoc]
              exact (List.perm_append_comm.trans (by simp)).append_left (List.ofFn gm)) hall_pos
      have hz : -(ψ_next * f k) ∈ Ideal.ofList (List.ofFn gm ++ [f k]) :=
        Submodule.neg_mem _ (Ideal.mul_mem_left _ _
          (Ideal.subset_span (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
      have hreg_p2 :
          IsRegular T ((List.ofFn gm ++ [f k]) ++ (f_next - ψ_next * f k) :: List.ofFn rest) := by
        simpa [sub_eq_add_neg] using
          (isRegular_append_add_cons_iff T (List.ofFn gm ++ [f k]) (List.ofFn rest) f_next hz).mpr
            hreg_p1
      have hfn_hom : (f_next - ψ_next * f k).IsHomogeneous (a (k.succAbove ⟨s, hs_lt⟩)) := by
        have hmul := hψ_next_hom.mul (hf k)
        rw [Nat.sub_add_cancel hak_le] at hmul; exact (hf _).sub hmul
      have hreg_p3 :
          IsRegular T ((List.ofFn gm ++ [f_next - ψ_next * f k]) ++ List.ofFn rest ++ [f k]) :=
        hreg_p2.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
          (by simp only [List.append_assoc, List.cons_append, List.nil_append]
              exact List.Perm.append_left (List.ofFn gm) (List.perm_append_comm (l₁ := [f k])
                (l₂ := (f_next - ψ_next * f k) :: List.ofFn rest))) fun r hr ↦ by
          rcases List.mem_append.mp hr with hr | hr
          · rcases List.mem_append.mp hr with hr | hr
            · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hgm_hom j⟩
            · rcases List.mem_singleton.mp hr with rfl; exact ⟨_, ha_pos _, hf k⟩
          · rcases List.mem_cons.mp hr with rfl | hr
            · exact ⟨_, ha_pos _, hfn_hom⟩
            · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hf _⟩
      exact hgm'_eq.symm ▸ hreg_p3
    · exact hgm'_eq.symm ▸ hrad_next

/-- **Iterated Bertini perturbation for homogeneous complete intersections**: over an algebraically
closed field `K` of characteristic zero, given a homogeneous regular sequence
`f : Fin (n + 1) → K[X_0, ..., X_n]` of nondecreasing degrees `a` and an index `k : Fin (n + 1)`
such that the prefix `(f_0, ..., f_{k-1})` generates a radical ideal, there exist homogeneous forms
`ψ_i` of degree `a i - a k` (with `ψ_i = 0` for `i < k`) such that the perturbed codimension-`n`
sequence `g_j = f_{k.succAbove j} - ψ_{k.succAbove j} * f_k` satisfies:
1. `List.ofFn g ++ [f k]` and `List.ofFn g` are regular sequences;
2. `Ideal.ofList (List.ofFn g) ⊔ Ideal.span {f k} = Ideal.ofList (List.ofFn f)`;
3. `Ideal.ofList (List.ofFn g)` is radical and saturated (as a homogeneous ideal). -/
theorem exists_reduced_completeIntersection_perturbation
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (a : Fin (n + 1) → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (a i)) (ha : Monotone a)
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (k : Fin (n + 1))
    (hrad : (Ideal.ofList (List.ofFn fun i : Fin k.1 ↦ f ⟨i.1, lt_trans i.2 k.2⟩)).IsRadical) :
    ∃ ψ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K,
      (∀ i, i ≠ k → (ψ i).IsHomogeneous (a i - a k)) ∧
      (∀ i, i < k → ψ i = 0) ∧
      let g : Fin n → MvPolynomial (Fin (n + 1)) K :=
        fun j ↦ f (k.succAbove j) - ψ (k.succAbove j) * f k
      IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn g ++ [f k]) ∧
      IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn g) ∧
      Ideal.ofList (List.ofFn g) ⊔ Ideal.span {f k} = Ideal.ofList (List.ofFn f) ∧
      (Ideal.ofList (List.ofFn g)).IsRadical ∧
      ∃ I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K),
        I.toIdeal = Ideal.ofList (List.ofFn g) ∧ I.IsSaturated := by
  classical
  let T := MvPolynomial (Fin (n + 1)) K
  have ha_pos : ∀ i : Fin (n + 1), 1 ≤ a i := fun i ↦
    one_le_deg_of_isRegular hreg (List.mem_ofFn.mpr ⟨i, rfl⟩) (hf i)
  have hperm_f : (List.ofFn f).Perm (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [f k]) := by
    have hfin : (List.finRange (n + 1)).Perm ((List.finRange n).map k.succAbove ++ [k]) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_finRange (n + 1)) ?_).mpr fun i ↦ ?_
      · rw [List.nodup_append]
        refine ⟨(List.nodup_finRange n).map k.succAbove_right_injective, List.nodup_singleton k,
          fun x hx y hy ↦ ?_⟩
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_singleton.mp hy]; exact Fin.succAbove_ne k j
      · simp only [List.mem_finRange, List.mem_append, List.mem_map, List.mem_singleton, true_iff]
        exact Fin.succAboveCases k (Or.inr rfl) (fun j ↦ Or.inl ⟨j, trivial, rfl⟩) i
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    simpa [List.map_map, Function.comp_def] using hfin.map f
  have hreg_base : IsRegular T (List.ofFn (fun j : Fin n ↦ f (k.succAbove j)) ++ [f k]) :=
    hreg.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K) hperm_f fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a i, ha_pos i, hf i⟩
  have hdeg_ge : ∀ j : Fin n, ¬ j.1 < k.1 → a k ≤ a (k.succAbove j) := fun j hj ↦ by
    apply ha; rw [Fin.succAbove_of_le_castSucc k j (by simp [Fin.le_def]; omega)]
    exact Fin.le_def.mpr (by simp; omega)
  obtain ⟨ψn, hψn_lt, hψn_hom, hreg_n, hrad_n⟩ :=
    exists_perturbation_prefix f a hf ha_pos k hdeg_ge hreg_base hrad n
      (Nat.le_of_lt_succ k.2) le_rfl
  let ψ : Fin (n + 1) → T := k.insertNth (α := fun _ ↦ T) 0 ψn
  have hψ_sa : ∀ j : Fin n, ψ (k.succAbove j) = ψn j :=
    Fin.insertNth_apply_succAbove (α := fun _ ↦ T) k 0 ψn
  have htail_nil :
      List.ofFn (fun j : Fin (n - n) ↦ f (k.succAbove ⟨n + j.1, by omega⟩)) = [] := by simp
  have hreg_gn : IsRegular T
      (List.ofFn (fun j : Fin n ↦ f (k.succAbove j) - ψ (k.succAbove j) * f k) ++ [f k]) := by
    simpa [htail_nil, hψ_sa] using hreg_n
  have hg_hom : ∀ j : Fin n,
      (f (k.succAbove j) - ψ (k.succAbove j) * f k).IsHomogeneous (a (k.succAbove j)) := fun j ↦ by
    by_cases hjk : j.1 < k.1
    · rw [hψ_sa, hψn_lt j hjk, zero_mul, sub_zero]; exact hf _
    · have hmul := (hψn_hom j).mul (hf k); rw [Nat.sub_add_cancel (hdeg_ge j hjk)] at hmul
      rw [hψ_sa]; exact (hf _).sub hmul
  let Ig_hom : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨Ideal.ofList (List.ofFn fun j : Fin n ↦ f (k.succAbove j) - ψ (k.succAbove j) * f k),
      isHomogeneous_ofList fun r hr ↦ by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a (k.succAbove j), hg_hom j⟩⟩
  refine ⟨ψ,
    fun i hi ↦ by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; rw [hψ_sa]; exact hψn_hom j,
    fun i hi ↦ by
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_lt hi)
      rw [← hj, hψ_sa]; apply hψn_lt j
      by_contra hge; push Not at hge
      have hsucc := Fin.succAbove_of_le_castSucc k j (by simpa [Fin.le_def] using hge)
      rw [hsucc] at hj
      have hval : j.1 + 1 = i.1 := by simpa using congrArg Fin.val hj
      have hik : i.1 < k.1 := hi
      omega,
    hreg_gn, hreg_gn.sublist_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K)
      (List.sublist_append_left _ _) fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨_, ha_pos _, hg_hom j⟩
        · rcases List.mem_singleton.mp hr with rfl; exact ⟨a k, ha_pos k, hf k⟩,
    ?_, by simpa [hψ_sa] using hrad_n,
    ⟨Ig_hom, rfl, isSaturated_of_isRegular_snoc rfl (hf k) (ha_pos k) hreg_gn⟩⟩
  rw [Ideal.ofList_eq_of_perm hperm_f, Ideal.ofList_append, Ideal.ofList_singleton]
  refine le_antisymm (sup_le (Ideal.span_le.mpr fun r hr ↦ ?_) le_sup_right)
    (sup_le (Ideal.span_le.mpr fun r hr ↦ ?_) le_sup_right)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (f k))))
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    rw [show f (k.succAbove j) = (f (k.succAbove j) - ψ (k.succAbove j) * f k) +
      ψ (k.succAbove j) * f k by ring]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (f k))))

/-! ### 4. Concrete `[Nontrivial]` witness over `ℚ` -/

/-- Over `ℚ`, the coordinate sequence `[X 0, X 1]` in `ℚ[X_0, X_1]` is a regular sequence of
length `2`, and the homogeneous ideal `Ideal.ofList [X 0]` cut out by its prefix is nontrivial,
prime, radical, and saturated via `isSaturated_of_isRegular_snoc`. -/
theorem isSaturated_and_isRadical_projLine_rat :
    IsRegular (MvPolynomial (Fin 2) ℚ) [X (R := ℚ) (0 : Fin 2), X (R := ℚ) (1 : Fin 2)] ∧
    Nontrivial (MvPolynomial (Fin 2) ℚ ⧸ Ideal.ofList [X (R := ℚ) (0 : Fin 2)]) ∧
    (Ideal.ofList [X (R := ℚ) (0 : Fin 2)]).IsRadical ∧
    ∃ I : HomogeneousIdeal (homogeneousSubmodule (Fin 2) ℚ),
      I.toIdeal = Ideal.ofList [X (R := ℚ) (0 : Fin 2)] ∧ I.IsSaturated := by
  let T := MvPolynomial (Fin 2) ℚ
  let I : HomogeneousIdeal (homogeneousSubmodule (Fin 2) ℚ) :=
    ⟨Ideal.ofList [X (R := ℚ) (0 : Fin 2)], isHomogeneous_ofList fun r hr ↦ by
      rcases List.mem_singleton.mp hr with rfl; exact ⟨1, isHomogeneous_X ℚ 0⟩⟩
  have hreg : IsRegular T [X (R := ℚ) (0 : Fin 2), X (R := ℚ) (1 : Fin 2)] := by
    simpa using isRegular_map_X (R := ℚ) [(0 : Fin 2), (1 : Fin 2)] (by decide)
  let φ : T →ₐ[ℚ] Polynomial ℚ := aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℚ)
  have hφ0 : φ (X (R := ℚ) (0 : Fin 2)) = 0 := by
    change aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℚ) (X 0) = 0
    rw [aeval_X, Matrix.cons_val_zero]
  have hφ1 : φ (X (R := ℚ) (1 : Fin 2)) = Polynomial.X := by
    change aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℚ) (X 1) = Polynomial.X
    rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hker : RingHom.ker φ.toRingHom = I.toIdeal := by
    apply le_antisymm
    · intro p hp
      have hmk : Ideal.Quotient.mk I.toIdeal p =
          Polynomial.aeval (Ideal.Quotient.mk I.toIdeal (X 1)) (φ p) := by
        have hcomp : (Polynomial.aeval (Ideal.Quotient.mk I.toIdeal (X 1))).comp φ =
            Ideal.Quotient.mkₐ ℚ I.toIdeal := by
          apply algHom_ext; intro i; fin_cases i
          · simp only [Fin.zero_eta, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
            rw [hφ0, map_zero]
            exact (Ideal.Quotient.eq_zero_iff_mem.mpr (by
              rw [show I.toIdeal = Ideal.ofList [X (R := ℚ) (0 : Fin 2)] from rfl,
                Ideal.ofList_singleton]
              exact Ideal.mem_span_singleton_self _)).symm
          · simp only [Fin.mk_one, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
            rw [hφ1, Polynomial.aeval_X]
        exact (AlgHom.congr_fun hcomp p).symm
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hp
      rw [hp, map_zero] at hmk
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    · rw [show I.toIdeal = Ideal.ofList [X (R := ℚ) (0 : Fin 2)] from rfl, Ideal.ofList_singleton,
        Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
      exact hφ0
  have hprime : I.toIdeal.IsPrime := hker ▸ RingHom.ker_isPrime φ.toRingHom
  exact ⟨hreg, Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top, hprime.isRadical,
    ⟨I, rfl, isSaturated_of_isRegular_snoc rfl (isHomogeneous_X ℚ 1) le_rfl hreg⟩⟩

end BertiniMain

end MvPolynomial
