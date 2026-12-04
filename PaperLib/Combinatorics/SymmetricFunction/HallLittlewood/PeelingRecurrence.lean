/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.PlethysticScale
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.CoinversionFormula
public import PaperLib.Combinatorics.SymmetricFunction.DualCauchy

import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Macdonald Peeling Recurrence and Dominance Triangularity for `Q_μ`

Develops Macdonald's Lagrange-interpolation peeling recurrence for the normalized dual
Hall–Littlewood polynomials $Q_\mu(x; t)$ and proves unitriangularity of $Q_\mu(t)$ in the
generating basis $(q_\xi(t))_{\xi \trianglerighteq \mu}$ over $\mathbb{Z}[t]$ along with the
multiplicity identity $b_D(t) [n - \ell(D)]_t! = (1 - t)^{\ell(D)} v_D(n; t)$.

## Main declarations

- `HallLittlewood.hlB_mul_qFactorial_eq`
- `HallLittlewood.stableHallLittlewoodQ_eq_sum_qGenPartDeg`
-/

public section

namespace HallLittlewood

open TauCeti DirectSum Finset MvPolynomial Equiv
open scoped Polynomial
open YoungDiagram (ofPartition card_ofPartition)
section PeelingAndTriangularity

private theorem natDegree_prod_one_sub_C_mul_X_le {K : Type*} [CommRing K] {ι : Type*}
    (s : Finset ι) (a : ι → K) :
    (∏ j ∈ s, (1 - Polynomial.C (a j) * Polynomial.X)).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    calc ((1 - Polynomial.C (a j) * Polynomial.X) *
            ∏ x ∈ s, (1 - Polynomial.C (a x) * Polynomial.X)).natDegree
        ≤ (1 - Polynomial.C (a j) * Polynomial.X).natDegree +
            (∏ x ∈ s, (1 - Polynomial.C (a x) * Polynomial.X)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + s.card := Nat.add_le_add ((Polynomial.natDegree_sub_le _ _).trans (by
          simp only [Polynomial.natDegree_one, zero_le, sup_of_le_right]
          exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X_le]))) ih
      _ = s.card + 1 := add_comm _ _

private theorem coeff_card_prod_one_sub_C_mul_X {K : Type*} [CommRing K] {ι : Type*}
    (s : Finset ι) (a : ι → K) :
    (∏ j ∈ s, (1 - Polynomial.C (a j) * Polynomial.X)).coeff s.card = ∏ j ∈ s, (-a j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    set P : Polynomial K := ∏ k ∈ s, (1 - Polynomial.C (a k) * Polynomial.X)
    have hdeg : P.natDegree ≤ s.card := natDegree_prod_one_sub_C_mul_X_le s a
    have hmul : (1 - Polynomial.C (a j) * Polynomial.X) * P =
        P - Polynomial.C (a j) * (Polynomial.X * P) := by ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg), zero_sub, ih, neg_mul]

private noncomputable def polyToPowerSeries (K : Type*) [Semiring K] :
    Polynomial K →+* PowerSeries K where
  toFun := Polynomial.toPowerSeries
  map_one' := Polynomial.coe_one
  map_mul' := Polynomial.coe_mul
  map_zero' := Polynomial.coe_zero
  map_add' := Polynomial.coe_add

private abbrev HLFrac (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℤ[X])

private noncomputable def hlVar (n : ℕ) (i : Fin n) : HLFrac n :=
  algebraMap (MvPolynomial (Fin n) ℤ[X]) (HLFrac n) (X i)

private noncomputable def hlParam (n : ℕ) : HLFrac n :=
  algebraMap ℤ[X] (HLFrac n) Polynomial.X

private theorem hlFrac_poly_inj (n : ℕ) :
    Function.Injective (algebraMap ℤ[X] (HLFrac n)) := fun a b hab ↦ by
  have h : (C a : MvPolynomial (Fin n) ℤ[X]) = C b :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℤ[X]) (HLFrac n) (by
      simpa only [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] using hab)
  simpa using congrArg MvPolynomial.constantCoeff h

private theorem hlVar_ne_zero (n : ℕ) (i : Fin n) : hlVar n i ≠ 0 := fun h ↦
  X_ne_zero i (IsFractionRing.injective (MvPolynomial (Fin n) ℤ[X]) (HLFrac n)
    (by simpa only [hlVar, map_zero] using h))

private theorem hlVar_injective (n : ℕ) : Function.Injective (hlVar n) := fun i j hij ↦ by
  by_contra hne
  have heq : (X i : MvPolynomial (Fin n) ℤ[X]) = X j :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℤ[X]) (HLFrac n) hij
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℤ[X] ↦ p.coeff (Finsupp.single i 1)) heq
  simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at hc
  exact hne hc.symm

private theorem hlVar_sub_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hlVar n i - hlVar n j ≠ 0 :=
  sub_ne_zero.mpr ((hlVar_injective n).ne hij)

private theorem inv_hlVar_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ (hlVar n i)⁻¹) :=
  fun _ _ h ↦ hlVar_injective n (inv_injective h)

private theorem one_sub_hlParam_ne_zero (n : ℕ) : 1 - hlParam n ≠ 0 := fun h0 ↦ by
  have hz : (1 - Polynomial.X : ℤ[X]) = 0 :=
    hlFrac_poly_inj n (by simpa [hlParam] using h0)
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hz
  simp at hc

private noncomputable def hlWeight (n : ℕ) (i : Fin n) : HLFrac n :=
  (1 - hlParam n) *
    ∏ j ∈ univ.erase i, (hlVar n i - hlParam n * hlVar n j) / (hlVar n i - hlVar n j)

private theorem poly_lagrange_hlWeight (n : ℕ) :
    (∏ j : Fin n, (1 - Polynomial.C (hlParam n * hlVar n j) * Polynomial.X) -
      Polynomial.C (hlParam n ^ n) *
        ∏ j : Fin n, (1 - Polynomial.C (hlVar n j) * Polynomial.X)) =
      ∑ i : Fin n, Polynomial.C (hlWeight n i) *
        ∏ j ∈ univ.erase i, (1 - Polynomial.C (hlVar n j) * Polynomial.X) := by
  rcases n with _ | m
  · simp
  · set P₁ : Polynomial (HLFrac (m + 1)) :=
      ∏ j : Fin (m + 1), (1 - Polynomial.C (hlParam (m + 1) * hlVar (m + 1) j) * Polynomial.X)
    set P₂ : Polynomial (HLFrac (m + 1)) := Polynomial.C (hlParam (m + 1) ^ (m + 1)) *
      ∏ j : Fin (m + 1), (1 - Polynomial.C (hlVar (m + 1) j) * Polynomial.X)
    set Q : Polynomial (HLFrac (m + 1)) := ∑ i : Fin (m + 1), Polynomial.C (hlWeight (m + 1) i) *
      ∏ j ∈ univ.erase i, (1 - Polynomial.C (hlVar (m + 1) j) * Polynomial.X)
    have hdeg1 : P₁.natDegree ≤ m + 1 := by
      simpa only [card_univ, Fintype.card_fin] using
        natDegree_prod_one_sub_C_mul_X_le univ (fun j ↦ hlParam (m + 1) * hlVar (m + 1) j)
    have hdeg2 : P₂.natDegree ≤ m + 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by
        simpa only [card_univ, Fintype.card_fin] using
          natDegree_prod_one_sub_C_mul_X_le univ (hlVar (m + 1)))
    have hcoeffP : (P₁ - P₂).coeff (m + 1) = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hc1 : P₁.coeff (m + 1) =
          ∏ j : Fin (m + 1), (-(hlParam (m + 1) * hlVar (m + 1) j)) := by
        simpa only [card_univ, Fintype.card_fin] using
          coeff_card_prod_one_sub_C_mul_X univ (fun j ↦ hlParam (m + 1) * hlVar (m + 1) j)
      have hc2 : (∏ j : Fin (m + 1), (1 - Polynomial.C (hlVar (m + 1) j) * Polynomial.X)).coeff
          (m + 1) = ∏ j : Fin (m + 1), (-hlVar (m + 1) j) := by
        simpa only [card_univ, Fintype.card_fin] using
          coeff_card_prod_one_sub_C_mul_X univ (hlVar (m + 1))
      rw [hc1, hc2]
      have hp : (∏ j : Fin (m + 1), (-(hlParam (m + 1) * hlVar (m + 1) j))) =
          hlParam (m + 1) ^ (m + 1) * ∏ j : Fin (m + 1), (-hlVar (m + 1) j) := by
        simp_rw [show ∀ j, -(hlParam (m + 1) * hlVar (m + 1) j) =
            hlParam (m + 1) * (-hlVar (m + 1) j) from fun j ↦ by ring,
          Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
      rw [hp, sub_self]
    have hdegL : (P₁ - P₂).natDegree < m + 1 := by
      have hle : (P₁ - P₂).natDegree ≤ m + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hne0 : P₁ - P₂ ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at heq; exact Nat.succ_ne_zero m heq.symm
      exact Polynomial.leadingCoeff_ne_zero.mpr hne0 (by
        rw [Polynomial.leadingCoeff, heq, hcoeffP])
    have hdegR : Q.natDegree < m + 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.succ_pos m, fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_⟩
      have hcard : (univ.erase i : Finset (Fin (m + 1))).card = m := by
        rw [Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]
      exact (natDegree_prod_one_sub_C_mul_X_le (univ.erase i) (hlVar (m + 1))).trans_lt
        (by rw [hcard]; exact Nat.lt_succ_self m)
    have hdegDiff : ((P₁ - P₂) - Q).natDegree < Fintype.card (Fin (m + 1)) := by
      rw [Fintype.card_fin]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hdegL hdegR)
    refine sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (inv_hlVar_injective (m + 1)) (fun k ↦ ?_) hdegDiff)
    have hk0 : hlVar (m + 1) k ≠ 0 := hlVar_ne_zero (m + 1) k
    have hevP2 : P₂.eval (hlVar (m + 1) k)⁻¹ = 0 := by
      simp only [P₂, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      rw [Finset.prod_eq_zero (mem_univ k) (by simp [mul_inv_cancel₀ hk0]), mul_zero]
    have hevP1 : P₁.eval (hlVar (m + 1) k)⁻¹ = (1 - hlParam (m + 1)) *
        ∏ j ∈ univ.erase k, (1 - hlParam (m + 1) * hlVar (m + 1) j * (hlVar (m + 1) k)⁻¹) := by
      simp only [P₁, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← Finset.mul_prod_erase univ _ (mem_univ k), mul_assoc, mul_inv_cancel₀ hk0, mul_one]
    have hevQ : Q.eval (hlVar (m + 1) k)⁻¹ = hlWeight (m + 1) k *
        ∏ j ∈ univ.erase k, (1 - hlVar (m + 1) j * (hlVar (m + 1) k)⁻¹) := by
      dsimp only [Q]
      have hev_sum :
          (∑ i : Fin (m + 1), Polynomial.C (hlWeight (m + 1) i) *
            ∏ j ∈ univ.erase i, (1 - Polynomial.C (hlVar (m + 1) j) * Polynomial.X)).eval
              (hlVar (m + 1) k)⁻¹ =
          ∑ i : Fin (m + 1), (Polynomial.C (hlWeight (m + 1) i) *
            ∏ j ∈ univ.erase i, (1 - Polynomial.C (hlVar (m + 1) j) * Polynomial.X)).eval
              (hlVar (m + 1) k)⁻¹ := by
        have hgen : ∀ (s : Finset (Fin (m + 1)))
            (g : Fin (m + 1) → Polynomial (HLFrac (m + 1))) (z : HLFrac (m + 1)),
            (∑ i ∈ s, g i).eval z = ∑ i ∈ s, (g i).eval z := fun s g z ↦ by
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        exact hgen univ _ _
      rw [hev_sum]
      refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_)
        (fun hk ↦ absurd (mem_univ k) hk)).trans ?_
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, mem_univ k⟩)
          (by simp [mul_inv_cancel₀ hk0]), mul_zero]
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [Polynomial.eval_sub, Polynomial.eval_sub, hevP2, sub_zero, hevP1, hevQ, sub_eq_zero,
      hlWeight, mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg ((1 - hlParam (m + 1)) * ·) (Finset.prod_congr rfl fun j hj ↦ ?_)
    have hsub := hlVar_sub_ne_zero (Finset.mem_erase.mp hj).1.symm
    field_simp [hk0, hsub]

private theorem mk_aeval_qGenHL {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [CommRing S] [Algebra R S] (y : σ → S) (t : R) :
    PowerSeries.mk (fun r ↦ aeval y (qGenHL σ R r t)) =
      (∏ j : σ, (1 - PowerSeries.C (algebraMap R S t * y j) * PowerSeries.X)) *
        (∏ j : σ, PowerSeries.mk fun b ↦ y j ^ b) := by
  set t' : S := algebraMap R S t
  have hC_mul (a b : S) : PowerSeries.C (a * b) = PowerSeries.C a * PowerSeries.C b :=
    map_mul PowerSeries.C a b
  have hes : (∏ j : σ, (1 - PowerSeries.C (t' * y j) * PowerSeries.X)) =
      PowerSeries.mk fun a ↦ (-t') ^ a * aeval y (esymm σ R a) := by
    have hmap := congrArg
      (PowerSeries.map (aeval (fun j ↦ t' * y j) : MvPolynomial σ S →ₐ[S] S).toRingHom)
      (mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (σ := σ) S)
    ext a
    have ha := congrArg (PowerSeries.coeff a) hmap
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_mul, map_pow, map_neg, map_one,
      map_prod, map_sub, PowerSeries.map_C, PowerSeries.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X] at ha
    simp_rw [← hC_mul] at ha
    have he : aeval (fun j ↦ t' * y j) (esymm σ S a) = t' ^ a * aeval y (esymm σ R a) := by
      rw [esymm, esymm, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [map_prod, map_prod]
      simp_rw [aeval_X]
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
    rw [he] at ha
    rw [← ha, PowerSeries.coeff_mk, neg_pow, neg_pow t' a]
    ring
  rw [hes, ← mk_aeval_hsymm_eq_prod_mk_pow (R := R) y]
  ext r
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, qGenHL_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_mul, aeval_C, neg_pow, neg_pow ((algebraMap R S) t), map_mul, map_pow, map_neg, map_one,
    map_mul, map_pow]
  ring

private theorem aeval_hlVar_qGenHL {n r : ℕ} (hr : 1 ≤ r) :
    aeval (hlVar n) (qGenHL (Fin n) ℤ[X] r Polynomial.X) =
      ∑ i : Fin n, hlWeight n i * hlVar n i ^ r := by
  set H : PowerSeries (HLFrac n) := ∏ j : Fin n, PowerSeries.mk fun b ↦ hlVar n j ^ b
  have hid := congrArg (fun p : Polynomial (HLFrac n) ↦ polyToPowerSeries (HLFrac n) p * H)
    (poly_lagrange_hlWeight n)
  simp only [map_sub, map_mul, map_prod, map_sum, map_one, sub_mul, sum_mul] at hid
  have hps_C (a : HLFrac n) : polyToPowerSeries (HLFrac n) (Polynomial.C a) = PowerSeries.C a :=
    Polynomial.coe_C a
  have hps_X : polyToPowerSeries (HLFrac n) Polynomial.X = PowerSeries.X := Polynomial.coe_X
  have hC_mul (a b : HLFrac n) : PowerSeries.C (a * b) = PowerSeries.C a * PowerSeries.C b :=
    map_mul PowerSeries.C a b
  simp_rw [hps_C, hps_X, ← hC_mul] at hid
  have hl1 : (∏ j : Fin n, (1 - PowerSeries.C (hlParam n * hlVar n j) * PowerSeries.X)) * H =
      PowerSeries.mk fun m ↦ aeval (hlVar n) (qGenHL (Fin n) ℤ[X] m Polynomial.X) :=
    (mk_aeval_qGenHL (hlVar n) Polynomial.X).symm
  have hl2 : PowerSeries.C (hlParam n ^ n) *
      (∏ j : Fin n, (1 - PowerSeries.C (hlVar n j) * PowerSeries.X)) * H =
      PowerSeries.C (hlParam n ^ n) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have hprod : (∏ j : Fin n, ((1 - PowerSeries.C (hlVar n j) * PowerSeries.X) *
        PowerSeries.mk fun b ↦ hlVar n j ^ b)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        rw [mul_comm, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one]
    rw [hprod, mul_one]
  have hrhs (i : Fin n) :
      PowerSeries.C (hlWeight n i) *
          (∏ j ∈ univ.erase i, (1 - PowerSeries.C (hlVar n j) * PowerSeries.X)) * H =
        PowerSeries.C (hlWeight n i) * PowerSeries.mk fun m ↦ hlVar n i ^ m := by
    have hH : H = (PowerSeries.mk fun m ↦ hlVar n i ^ m) *
        ∏ j ∈ univ.erase i, PowerSeries.mk fun b ↦ hlVar n j ^ b :=
      (Finset.mul_prod_erase univ (fun j ↦ PowerSeries.mk fun b ↦ hlVar n j ^ b)
        (mem_univ i)).symm
    rw [mul_assoc, hH,
      ← mul_assoc (∏ j ∈ univ.erase i, (1 - PowerSeries.C (hlVar n j) * PowerSeries.X)),
      mul_comm (∏ j ∈ univ.erase i, (1 - PowerSeries.C (hlVar n j) * PowerSeries.X)),
      mul_assoc (PowerSeries.mk fun m ↦ hlVar n i ^ m), ← Finset.prod_mul_distrib]
    have hprod : (∏ j ∈ univ.erase i, ((1 - PowerSeries.C (hlVar n j) * PowerSeries.X) *
        PowerSeries.mk fun b ↦ hlVar n j ^ b)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        rw [mul_comm, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one]
    rw [hprod, mul_one]
  rw [hl1, hl2] at hid
  simp_rw [hrhs] at hid
  have hc := congrArg (PowerSeries.coeff r) hid
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C,
    ite_eq_right (Nat.pos_iff_ne_zero.mp hr), sub_zero, map_sum] at hc
  refine hc.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [PowerSeries.coeff_C_mul]

private theorem aeval_succAbove_qGenHL {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (y : Fin (n + 1) → S) (t : R) (i : Fin (n + 1)) (m : ℕ) :
    aeval (y ∘ i.succAbove) (qGenHL (Fin n) R m t) =
      aeval y (qGenHL (Fin (n + 1)) R m t) +
        ∑ a ∈ Finset.Icc 1 m,
          (algebraMap R S t - 1) * algebraMap R S t ^ (a - 1) * y i ^ a *
            aeval y (qGenHL (Fin (n + 1)) R (m - a) t) := by
  set t' : S := algebraMap R S t
  set Qy : PowerSeries S := PowerSeries.mk fun r ↦ aeval y (qGenHL (Fin (n + 1)) R r t)
  set Qs : PowerSeries S := PowerSeries.mk fun r ↦ aeval (y ∘ i.succAbove) (qGenHL (Fin n) R r t)
  set F : PowerSeries S :=
    (1 - PowerSeries.C (y i) * PowerSeries.X) * PowerSeries.mk fun a ↦ (t' * y i) ^ a
  have hsplit : Qy =
      ((1 - PowerSeries.C (t' * y i) * PowerSeries.X) * PowerSeries.mk fun b ↦ y i ^ b) * Qs := by
    dsimp only [Qy, Qs]
    rw [mk_aeval_qGenHL, mk_aeval_qGenHL, Fin.prod_univ_succAbove _ i,
      Fin.prod_univ_succAbove _ i]
    dsimp only [Function.comp_def]
    ring
  have hQs : Qs = F * Qy := by
    have h1 := congrArg (F * ·) hsplit
    have hF1 : F * ((1 - PowerSeries.C (t' * y i) * PowerSeries.X) *
        PowerSeries.mk fun b ↦ y i ^ b) = 1 := by
      calc F * ((1 - PowerSeries.C (t' * y i) * PowerSeries.X) *
            PowerSeries.mk fun b ↦ y i ^ b)
          = ((PowerSeries.mk fun a ↦ (t' * y i) ^ a) *
              (1 - PowerSeries.C (t' * y i) * PowerSeries.X)) *
            ((PowerSeries.mk fun b ↦ y i ^ b) * (1 - PowerSeries.C (y i) * PowerSeries.X)) := by
            dsimp only [F]; ring
        _ = 1 * 1 := by
            rw [powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one,
              powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one]
        _ = 1 := mul_one 1
    rw [← mul_assoc, hF1, one_mul] at h1
    exact h1.symm
  have hcF (a : ℕ) : PowerSeries.coeff a F =
      if a = 0 then 1 else (t' - 1) * t' ^ (a - 1) * y i ^ a := by
    have hmul : F = (PowerSeries.mk fun k ↦ (t' * y i) ^ k) -
        PowerSeries.C (y i) * (PowerSeries.X * PowerSeries.mk fun k ↦ (t' * y i) ^ k) := by
      dsimp only [F]; ring
    rw [hmul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    rcases a with _ | a
    · simp [PowerSeries.coeff_zero_X_mul]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, pow_succ, mul_pow]
      ring
  have hcm := congrArg (PowerSeries.coeff m) hQs
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hcm
  simp only [Nat.sub_zero, hcF, ↓reduceIte, one_mul] at hcm
  rw [hcm, add_comm]
  refine congrArg₂ (· + ·) (by simp [Qy]) ?_
  refine Finset.sum_bij (fun x _ ↦ x + 1)
    (fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (mem_range.mp hx)⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun a ha ↦ ⟨a - 1, mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp ha).1⟩)
    (fun x _ ↦ ?_)
  simp [Qy]

/-- **Relation between $b_D(t)$ and $v_D(n; t)$**: for $D.\mathrm{colLen}(0) \le n$,
$b_D(t) \cdot [n - D.\mathrm{colLen}(0)]_t! = (1 - t)^{D.\mathrm{colLen}(0)} v_D(n; t)$. -/
theorem hlB_mul_qFactorial_eq (R : Type*) [CommRing R] {n : ℕ} {D : YoungDiagram}
    (hD : D.colLen 0 ≤ n) (t : R) :
    hlB D t * QAnalogue.qFactorial t (n - D.colLen 0) =
      (1 - t) ^ D.colLen 0 * hlMultiplicity R n D t := by
  rw [hlB_def, hlMultiplicity_def]
  have hrange : range (D.rowLen 0 + 1) = insert 0 (Finset.Icc 1 (D.rowLen 0)) := by
    ext k; simp only [mem_range, mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.prod_insert (by simp), hlPartMult_eq_sub_colLen hD 0, ite_eq_left rfl]
  have hprod : (∏ i ∈ Finset.Icc 1 (D.rowLen 0),
        QAnalogue.qFactorial t (D.colLen (i - 1) - D.colLen i)) =
      ∏ k ∈ Finset.Icc 1 (D.rowLen 0), QAnalogue.qFactorial t (hlPartMult n D k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [hlPartMult_eq_sub_colLen hD k, ite_eq_right (by omega)]
  rw [hprod]
  ring

private theorem nat_eq_of_lt_iff {a b : ℕ} (h : ∀ k : ℕ, k < a ↔ k < b) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd ((h a).mpr hab) (lt_irrefl a)
  · rfl
  · exact absurd ((h b).mp hab) (lt_irrefl b)

private def rowTail (D : YoungDiagram) : YoungDiagram where
  cells := (D.cells.filter fun p ↦ 0 < p.1).image fun p ↦ (p.1 - 1, p.2)
  isLowerSet := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hle hmem ↦ by
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      YoungDiagram.mem_cells] at hmem ⊢
    obtain ⟨⟨a, b⟩, ⟨hab, hpos⟩, heq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have h1 : a₂ ≤ a - 1 := hle.1
    have h2 : b₂ ≤ b := hle.2
    exact ⟨(a₂ + 1, b₂), ⟨D.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, h2⟩) hab,
      Nat.succ_pos _⟩, rfl⟩

private theorem mem_rowTail_iff {D : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ rowTail D ↔ (i + 1, j) ∈ D := by
  change (i, j) ∈ ((D.cells.filter fun p ↦ 0 < p.1).image fun p ↦ (p.1 - 1, p.2)) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, hpos⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rwa [Nat.sub_add_cancel hpos]
  · intro hmem
    exact ⟨(i + 1, j), ⟨hmem, Nat.succ_pos _⟩, rfl⟩

private theorem rowLen_rowTail (D : YoungDiagram) (i : ℕ) :
    (rowTail D).rowLen i = D.rowLen (i + 1) :=
  nat_eq_of_lt_iff fun j ↦ by
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen, mem_rowTail_iff]

private theorem colLen_rowTail (D : YoungDiagram) (j : ℕ) :
    (rowTail D).colLen j = D.colLen j - 1 :=
  nat_eq_of_lt_iff fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_rowTail_iff, YoungDiagram.mem_iff_lt_colLen]
    omega

private theorem card_rowTail_add (D : YoungDiagram) (hD : 1 ≤ D.colLen 0) :
    (rowTail D).card + D.rowLen 0 = D.card := by
  have hcol : (rowTail D).colLen 0 ≤ D.colLen 0 - 1 := by rw [colLen_rowTail]
  rw [(rowTail D).card_eq_sum_range_rowLen hcol, D.card_eq_sum_range_rowLen le_rfl]
  have hsplit : ∑ i ∈ range (D.colLen 0), D.rowLen i =
      D.rowLen 0 + ∑ i ∈ range (D.colLen 0 - 1), D.rowLen (i + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hD, Finset.sum_range_succ']
    rw [add_comm]
  rw [hsplit]
  simp_rw [rowLen_rowTail]
  omega

private theorem rowLens_eq_cons_rowTail {D : YoungDiagram} (hD : 1 ≤ D.colLen 0) :
    D.rowLens = D.rowLen 0 :: (rowTail D).rowLens := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [List.length_cons, YoungDiagram.length_rowLens, YoungDiagram.length_rowLens,
      colLen_rowTail]
    omega
  · have hget (μ : YoungDiagram) (k : ℕ) (hk : k < μ.rowLens.length) :
        μ.rowLens[k] = μ.rowLen k := by
      rw [← μ.getD_rowLens k, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        Option.getD_some]
    rw [hget D i hi1]
    rcases i with _ | j
    · rfl
    · simp only [List.getElem_cons_succ]
      rw [hget (rowTail D) j (by simpa [List.length_cons] using hi2), rowLen_rowTail]

private theorem parts_shapePartition_eq_cons {D : YoungDiagram} (hD : 1 ≤ D.colLen 0) :
    (shapePartition D).parts =
      D.rowLen 0 ::ₘ (shapePartition (rowTail D)).parts := by
  rw [← toPartition_eq_shapePartition D, YoungDiagram.toPartition_parts,
    ← toPartition_eq_shapePartition (rowTail D), YoungDiagram.toPartition_parts,
    rowLens_eq_cons_rowTail hD]
  rfl

private noncomputable def swapSuccFin {n : ℕ} (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  (Equiv.swap 0 i) j.succ

private theorem swapSuccFin_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (swapSuccFin i) := fun _ _ h ↦
  Fin.succ_injective (n := n) ((Equiv.swap 0 i).injective h)

private theorem swapSuccFin_ne {n : ℕ} (i : Fin (n + 1)) (j : Fin n) : swapSuccFin i j ≠ i := by
  intro h
  have h0 := (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  exact Fin.succ_ne_zero j h0

private theorem prod_swapSuccFin {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin (n + 1))
    (g : Fin (n + 1) → M) :
    (∏ j : Fin n, g (swapSuccFin i j)) = ∏ k ∈ univ.erase i, g k :=
  Finset.prod_bij (fun j _ ↦ swapSuccFin i j)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨swapSuccFin_ne i j, mem_univ _⟩)
    (fun _ _ _ _ h ↦ swapSuccFin_injective i h)
    (fun k hk ↦ by
      have hne : (Equiv.swap 0 i) k ≠ 0 := fun h0 ↦
        (Finset.mem_erase.mp hk).1 (by
          have := congrArg (Equiv.swap 0 i) h0
          simpa [Equiv.swap_apply_left] using this)
      obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne
      refine ⟨j, mem_univ _, ?_⟩
      dsimp only [swapSuccFin]
      rw [← hj, Equiv.swap_apply_self])
    (fun _ _ ↦ rfl)

private theorem aeval_swapSuccFin_of_isSymmetric {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ} (i : Fin (n + 1)) (y : Fin (n + 1) → S)
    {p : MvPolynomial (Fin n) R} (hp : p.IsSymmetric) :
    aeval (y ∘ swapSuccFin i) p = aeval (y ∘ i.succAbove) p := by
  have he1 : Function.Bijective (fun j : Fin n ↦
      (⟨swapSuccFin i j, swapSuccFin_ne i j⟩ : {k : Fin (n + 1) // k ≠ i})) := by
    refine ⟨fun _ _ h ↦ swapSuccFin_injective i (congrArg Subtype.val h), fun ⟨k, hk⟩ ↦ ?_⟩
    have hne : (Equiv.swap 0 i) k ≠ 0 := fun h0 ↦ hk (by
      have := congrArg (Equiv.swap 0 i) h0
      simpa [Equiv.swap_apply_left] using this)
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne
    exact ⟨j, Subtype.ext (by simp [swapSuccFin, ← hj])⟩
  have he2 : Function.Bijective (fun j : Fin n ↦
      (⟨i.succAbove j, i.succAbove_ne j⟩ : {k : Fin (n + 1) // k ≠ i})) :=
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
      fun ⟨k, hk⟩ ↦ by
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
        exact ⟨j, Subtype.ext hj⟩⟩
  let π : Equiv.Perm (Fin n) := (Equiv.ofBijective _ he1).trans (Equiv.ofBijective _ he2).symm
  have hπ (j : Fin n) : i.succAbove (π j) = swapSuccFin i j :=
    congrArg Subtype.val ((Equiv.ofBijective _ he2).apply_symm_apply (Equiv.ofBijective _ he1 j))
  have hcomp : y ∘ swapSuccFin i = (y ∘ i.succAbove) ∘ ⇑π := funext fun j ↦ by simp [hπ j]
  rw [hcomp, ← aeval_rename, hp π]

private theorem sign_swap_zero {n : ℕ} (i : Fin (n + 1)) :
    (Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) i) : ℤ) = if i = 0 then 1 else -1 := by
  by_cases hi : i = 0
  · subst hi; simp
  · rw [ite_eq_right hi, Equiv.Perm.sign_swap (Ne.symm hi)]; rfl

private theorem alternant_staircase_succ {R : Type*} [CommRing R] (n : ℕ) :
    alternant (Fin (n + 1)) R (fun j : Fin (n + 1) ↦ n + 1 - 1 - (j : ℕ)) =
      (∏ j : Fin n, (X 0 - X j.succ)) *
        rename Fin.succ (alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) := by
  rw [alternant_staircase_eq_prod, alternant_staircase_eq_prod, Fin.prod_univ_succ, map_prod]
  congr 1
  · exact Finset.prod_bij (fun j hj ↦ j.pred (Fin.pos_iff_ne_zero.mp (mem_Ioi.mp hj)))
      (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg Fin.succ h)
      (fun j _ ↦ ⟨j.succ, mem_Ioi.mpr (Fin.succ_pos j), by simp⟩) (fun _ _ ↦ by simp)
  · exact Finset.prod_congr rfl fun i _ ↦ by
      rw [map_prod]
      exact Finset.prod_bij (fun j hj ↦
          j.pred (Fin.pos_iff_ne_zero.mp ((Fin.zero_le _).trans_lt (mem_Ioi.mp hj))))
        (fun j hj ↦ mem_Ioi.mpr (by
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]; exact mem_Ioi.mp hj))
        (fun _ _ _ _ h ↦ by simpa using congrArg Fin.succ h)
        (fun j hj ↦ ⟨j.succ, mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (mem_Ioi.mp hj)), by simp⟩)
        (fun _ _ ↦ by simp)

private theorem hlKernel_succ_eq (R : Type*) [CommRing R] (n : ℕ) (t : R) :
    hlKernel (n + 1) t =
      (∏ j : Fin n, (X 0 - C t * X j.succ)) *
        rename Fin.succ (hlKernel n t) := by
  rw [hlKernel_def, Fin.prod_univ_succ, hlKernel_def, map_prod]
  congr 1
  · exact Finset.prod_bij (fun b hb ↦ b.pred (Fin.pos_iff_ne_zero.mp (mem_Ioi.mp hb)))
      (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg Fin.succ h)
      (fun j _ ↦ ⟨j.succ, mem_Ioi.mpr (Fin.succ_pos j), by simp⟩)
      (fun b _ ↦ by simp only [Fin.succ_pred])
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [map_prod]
    exact Finset.prod_bij
      (fun v hv ↦ v.pred (Fin.pos_iff_ne_zero.mp ((Fin.zero_le _).trans_lt (mem_Ioi.mp hv))))
      (fun v hv ↦ mem_Ioi.mpr
        (by rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]; exact mem_Ioi.mp hv))
      (fun _ _ _ _ h ↦ by simpa using congrArg Fin.succ h)
      (fun v hv ↦ ⟨v.succ, mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (mem_Ioi.mp hv)), by simp⟩)
      (fun v _ ↦ by simp only [map_sub, map_mul, rename_X, rename_C, Fin.succ_pred])

private theorem aeval_hallLittlewoodQ_peel {n : ℕ} {D : YoungDiagram}
    (hD1 : 1 ≤ D.colLen 0) (hDn : D.colLen 0 ≤ n + 1) :
    algebraMap (MvPolynomial (Fin (n + 1)) ℤ[X]) (HLFrac (n + 1))
        (hallLittlewoodQ ℤ[X] (n + 1) D Polynomial.X) =
      ∑ i : Fin (n + 1),
        hlWeight (n + 1) i * hlVar (n + 1) i ^ D.rowLen 0 *
          aeval (hlVar (n + 1) ∘ i.succAbove)
            (hallLittlewoodQ ℤ[X] n (rowTail D) Polynomial.X) := by
  set K := HLFrac (n + 1)
  set φ : MvPolynomial (Fin (n + 1)) ℤ[X] →+* K :=
    algebraMap (MvPolynomial (Fin (n + 1)) ℤ[X]) K
  set t : K := hlParam (n + 1)
  set x : Fin (n + 1) → K := hlVar (n + 1)
  set D' := rowTail D
  have hD'n : D'.colLen 0 ≤ n := by rw [colLen_rowTail]; omega
  have hren_aeval (i : Fin (n + 1)) :
      φ.comp (rename (⇑(Equiv.swap 0 i) ∘ Fin.succ)).toRingHom =
        (aeval (x ∘ swapSuccFin i)).toRingHom :=
    MvPolynomial.ringHom_ext
      (fun c ↦ by
        change φ ((rename (⇑(Equiv.swap 0 i) ∘ Fin.succ)) (C c)) =
          aeval (x ∘ swapSuccFin i) (C c)
        rw [rename_C, aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply])
      (fun j ↦ by
        change φ ((rename (⇑(Equiv.swap 0 i) ∘ Fin.succ)) (X j)) =
          aeval (x ∘ swapSuccFin i) (X j)
        rw [rename_X, aeval_X]
        dsimp only [K, φ, x, hlVar, swapSuccFin]; rfl)
  have hsymm_lhs :
      φ (hlSymmetrizer ℤ[X] (n + 1) D Polynomial.X) =
        algebraMap ℤ[X] K (hlMultiplicity ℤ[X] (n + 1) D Polynomial.X) *
          φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) *
          φ (hallLittlewoodP ℤ[X] (n + 1) D Polynomial.X) := by
    have h := congrArg φ (hlMultiplicity_mul_alternant_mul_hallLittlewoodP ℤ[X] hDn Polynomial.X)
    simpa only [map_mul, φ, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      using h.symm
  have hsymm_rhs :
      φ (hlSymmetrizer ℤ[X] (n + 1) D Polynomial.X) =
        ∑ i : Fin (n + 1), (if i = 0 then (1 : K) else -1) *
          x i ^ D.rowLen 0 * (∏ k ∈ univ.erase i, (x i - t * x k)) *
          aeval (x ∘ swapSuccFin i) (hlSymmetrizer ℤ[X] n D' Polynomial.X) := by
    rw [hlSymmetrizer_def, skewSymmetrize_def, map_sum,
      ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm (e : Equiv.Perm (Fin n)) :
        φ (Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (i, e)) •
            rename (Equiv.Perm.decomposeFin.symm (i, e))
              ((∏ a : Fin (n + 1), X a ^ D.rowLen a) * hlKernel (n + 1) Polynomial.X)) =
          ((if i = 0 then (1 : K) else -1) * x i ^ D.rowLen 0 *
              ∏ k ∈ univ.erase i, (x i - t * x k)) *
            ((Equiv.Perm.sign e : K) *
              aeval (x ∘ swapSuccFin i)
                (rename e ((∏ j : Fin n, (X j : MvPolynomial (Fin n) ℤ[X]) ^ D'.rowLen j) *
                  hlKernel (R := ℤ[X]) n Polynomial.X))) := by
      set σ := Equiv.Perm.decomposeFin.symm (i, e)
      rw [Units.smul_def, map_zsmul, zsmul_eq_mul, Equiv.Perm.decomposeFin.symm_sign,
        Units.val_mul, Int.cast_mul, map_mul, map_mul]
      have hsign : (↑(if i = 0 then (1 : ℤˣ) else -1) : K) = if i = 0 then 1 else -1 := by
        split_ifs <;> simp
      have hmon : φ (rename σ (∏ a : Fin (n + 1), X a ^ D.rowLen a)) =
          x i ^ D.rowLen 0 * ∏ j : Fin n, x (swapSuccFin i (e j)) ^ D'.rowLen j := by
        rw [map_prod, map_prod, Fin.prod_univ_succ]
        congr 1
        · rw [map_pow, rename_X, Equiv.Perm.decomposeFin_symm_apply_zero, map_pow, Fin.val_zero]
          rfl
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [map_pow, rename_X, Equiv.Perm.decomposeFin_symm_apply_succ, Fin.val_succ, map_pow]
          dsimp only [K, φ, x, hlVar, swapSuccFin, D']
          rw [rowLen_rowTail]
      have hker : φ (rename σ (hlKernel (n + 1) Polynomial.X)) =
          (∏ k ∈ univ.erase i, (x i - t * x k)) *
            aeval (x ∘ swapSuccFin i)
              (rename e (hlKernel (R := ℤ[X]) n (Polynomial.X : ℤ[X]))) := by
        rw [hlKernel_succ_eq ℤ[X] n Polynomial.X, map_mul, map_mul, map_prod, map_prod,
          rename_rename]
        have hcomp : (⇑σ ∘ Fin.succ) = ((⇑(Equiv.swap 0 i) ∘ Fin.succ) ∘ ⇑e) := funext fun j ↦
          Equiv.Perm.decomposeFin_symm_apply_succ e i j
        rw [hcomp, ← rename_rename (⇑e) (⇑(Equiv.swap 0 i) ∘ Fin.succ)]
        change _ * (φ.comp (rename (⇑(Equiv.swap 0 i) ∘ Fin.succ)).toRingHom)
          (rename e (hlKernel (R := ℤ[X]) n (Polynomial.X : ℤ[X]))) = _
        rw [hren_aeval i]
        congr 1
        rw [← prod_swapSuccFin i (fun k ↦ x i - t * x k),
          ← Equiv.prod_comp e (fun k ↦ x i - t * x (swapSuccFin i k))]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [map_sub, map_sub, map_mul, map_mul, rename_X, rename_X, rename_C]
        dsimp only [σ]
        rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
        dsimp only [K, φ, x, t, hlVar, hlParam, swapSuccFin]
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rw [hsign, hmon, hker, map_mul, map_mul]
      have haev_mon : aeval (x ∘ swapSuccFin i)
            (rename e (∏ j : Fin n, (X j : MvPolynomial (Fin n) ℤ[X]) ^ D'.rowLen j)) =
          ∏ j : Fin n, x (swapSuccFin i (e j)) ^ D'.rowLen j := by
        simp [map_prod]
      rw [haev_mon]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [hlSymmetrizer_def, skewSymmetrize_def, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Units.smul_def, map_zsmul, zsmul_eq_mul]
  have falt_rel (i : Fin (n + 1)) :
      (if i = 0 then (1 : K) else -1) *
          φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) =
        (∏ k ∈ univ.erase i, (x i - x k)) *
          aeval (x ∘ swapSuccFin i) (alternant (Fin n) ℤ[X] (fun j ↦ n - 1 - (j : ℕ))) := by
    have hren := congrArg (fun p ↦ φ (rename (Equiv.swap 0 i) p))
      (alternant_staircase_succ (R := ℤ[X]) n)
    rw [rename_alternant, Units.smul_def, map_zsmul, zsmul_eq_mul, sign_swap_zero] at hren
    have hl_sign : (↑(if i = 0 then (1 : ℤ) else -1) : K) = if i = 0 then 1 else -1 := by
      split_ifs <;> simp
    rw [hl_sign] at hren
    refine hren.trans ?_
    rw [map_mul, map_mul, map_prod]
    congr 1
    · rw [← prod_swapSuccFin i (fun k ↦ x i - x k), map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_sub, map_sub, rename_X, rename_X, Equiv.swap_apply_left]
      rfl
    · rw [rename_rename]
      exact RingHom.congr_fun (hren_aeval i) (alternant (Fin n) ℤ[X] fun j ↦ n - 1 - (j : ℕ))
  have hQ_eq (i : Fin (n + 1)) :
      aeval (x ∘ swapSuccFin i) (hallLittlewoodP ℤ[X] n D' Polynomial.X) =
        aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X) :=
    aeval_swapSuccFin_of_isSymmetric i x (isSymmetric_hallLittlewoodP ℤ[X] n D' Polynomial.X)
  have hB_D : algebraMap ℤ[X] K (hlB D Polynomial.X) *
      algebraMap ℤ[X] K (QAnalogue.qFactorial Polynomial.X (n + 1 - D.colLen 0)) =
      (1 - t) ^ D.colLen 0 * algebraMap ℤ[X] K (hlMultiplicity ℤ[X] (n + 1) D Polynomial.X) := by
    have h := congrArg (algebraMap ℤ[X] K) (hlB_mul_qFactorial_eq ℤ[X] hDn Polynomial.X)
    simpa only [map_mul, map_pow, map_sub, map_one, t, hlParam] using h
  have hB_D' : algebraMap ℤ[X] K (hlB D' Polynomial.X) *
      algebraMap ℤ[X] K (QAnalogue.qFactorial Polynomial.X (n - D'.colLen 0)) =
      (1 - t) ^ D'.colLen 0 * algebraMap ℤ[X] K (hlMultiplicity ℤ[X] n D' Polynomial.X) := by
    have h := congrArg (algebraMap ℤ[X] K) (hlB_mul_qFactorial_eq ℤ[X] hD'n Polynomial.X)
    simpa only [map_mul, map_pow, map_sub, map_one, t, hlParam] using h
  have hmul_ne : algebraMap ℤ[X] K (hlMultiplicity ℤ[X] (n + 1) D Polynomial.X) ≠ 0 := fun h0 ↦
    hlMultiplicityPoly_ne_zero (n + 1) D
      (hlFrac_poly_inj (n + 1) (by simpa [hlMultiplicityPoly_def] using h0))
  have hqfac_ne :
      algebraMap ℤ[X] K (QAnalogue.qFactorial Polynomial.X (n + 1 - D.colLen 0)) ≠ 0 := fun h0 ↦
    (QAnalogue.monic_polyQFactorial ℤ (n + 1 - D.colLen 0)).ne_zero
      (hlFrac_poly_inj (n + 1) (by simpa [QAnalogue.polyQFactorial_def] using h0))
  have halt_ne : φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) ≠ 0 :=
    fun h0 ↦ alternant_ne_zero_of_injective (injective_staircase (n + 1))
      (IsFractionRing.injective (MvPolynomial (Fin (n + 1)) ℤ[X]) K
        (by simpa only [map_zero] using h0))
  have h1t : 1 - t ≠ 0 := one_sub_hlParam_ne_zero (n + 1)
  have hcol_eq : n - D'.colLen 0 = n + 1 - D.colLen 0 := by rw [colLen_rowTail]; omega
  have hpow_col : (1 - t) ^ D.colLen 0 = (1 - t) * (1 - t) ^ D'.colLen 0 := by
    rw [colLen_rowTail, ← Nat.sub_add_cancel hD1, pow_succ', Nat.add_sub_cancel]
  have hsymm_eq := hsymm_lhs.symm.trans hsymm_rhs
  have hRHS_i (i : Fin (n + 1)) :
      (if i = 0 then (1 : K) else -1) * x i ^ D.rowLen 0 *
          (∏ k ∈ univ.erase i, (x i - t * x k)) *
          aeval (x ∘ swapSuccFin i) (hlSymmetrizer ℤ[X] n D' Polynomial.X) =
        hlWeight (n + 1) i / (1 - t) * x i ^ D.rowLen 0 *
          φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) *
          algebraMap ℤ[X] K (hlMultiplicity ℤ[X] n D' Polynomial.X) *
          aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X) := by
    have hsm := congrArg (aeval (x ∘ swapSuccFin i))
      (hlMultiplicity_mul_alternant_mul_hallLittlewoodP ℤ[X] hD'n Polynomial.X)
    simp only [map_mul, aeval_C] at hsm
    rw [← hsm, hQ_eq i, hlWeight, mul_div_cancel_left₀ _ h1t]
    have hprod_eq : (∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j)) *
        (∏ k ∈ univ.erase i, (x i - x k)) = ∏ k ∈ univ.erase i, (x i - t * x k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k hk ↦
        div_mul_cancel₀ _ (hlVar_sub_ne_zero (Finset.mem_erase.mp hk).1.symm)
    have hsq : (if i = 0 then (1 : K) else -1) * (if i = 0 then (1 : K) else -1) = 1 := by
      split_ifs <;> norm_num
    rw [← hprod_eq]
    calc (if i = 0 then (1 : K) else -1) * x i ^ D.rowLen 0 *
            ((∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j)) *
              (∏ k ∈ univ.erase i, (x i - x k))) *
            (algebraMap ℤ[X] K (hlMultiplicity ℤ[X] n D' Polynomial.X) *
              aeval (x ∘ swapSuccFin i) (alternant (Fin n) ℤ[X] (fun j ↦ n - 1 - (j : ℕ))) *
              aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X))
        = (∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j)) * x i ^ D.rowLen 0 *
            ((if i = 0 then (1 : K) else -1) *
              ((∏ k ∈ univ.erase i, (x i - x k)) *
                aeval (x ∘ swapSuccFin i) (alternant (Fin n) ℤ[X] (fun j ↦ n - 1 - (j : ℕ))))) *
            algebraMap ℤ[X] K (hlMultiplicity ℤ[X] n D' Polynomial.X) *
            aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X) := by ring
      _ = (∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j)) * x i ^ D.rowLen 0 *
            ((if i = 0 then (1 : K) else -1) * ((if i = 0 then (1 : K) else -1) *
              φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))))) *
            algebraMap ℤ[X] K (hlMultiplicity ℤ[X] n D' Polynomial.X) *
            aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X) := by
              rw [← falt_rel i]
      _ = _ := by
          linear_combination ((∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j)) *
            x i ^ D.rowLen 0 * φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) *
            algebraMap ℤ[X] K (hlMultiplicity ℤ[X] n D' Polynomial.X) *
            aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X)) * hsq
  simp_rw [hRHS_i] at hsymm_eq
  rw [hallLittlewoodQ_def, map_mul, ← MvPolynomial.algebraMap_eq,
    show φ (algebraMap ℤ[X] (MvPolynomial (Fin (n + 1)) ℤ[X]) (hlB D Polynomial.X)) =
      algebraMap ℤ[X] K (hlB D Polynomial.X) from (IsScalarTower.algebraMap_apply _ _ _ _).symm]
  simp_rw [hallLittlewoodQ_def, map_mul, aeval_C]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hmul_ne halt_ne) hqfac_ne) ?_
  calc algebraMap ℤ[X] K (hlMultiplicity ℤ[X] (n + 1) D Polynomial.X) *
        φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) *
        algebraMap ℤ[X] K (QAnalogue.qFactorial Polynomial.X (n + 1 - D.colLen 0)) *
        (algebraMap ℤ[X] K (hlB D Polynomial.X) *
          φ (hallLittlewoodP ℤ[X] (n + 1) D Polynomial.X))
      = (algebraMap ℤ[X] K (hlMultiplicity ℤ[X] (n + 1) D Polynomial.X) *
          φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) *
          φ (hallLittlewoodP ℤ[X] (n + 1) D Polynomial.X)) *
          (algebraMap ℤ[X] K (hlB D Polynomial.X) *
            algebraMap ℤ[X] K (QAnalogue.qFactorial Polynomial.X (n + 1 - D.colLen 0))) := by ring
    _ = (∑ i : Fin (n + 1), hlWeight (n + 1) i / (1 - t) * x i ^ D.rowLen 0 *
            φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) *
            algebraMap ℤ[X] K (hlMultiplicity ℤ[X] n D' Polynomial.X) *
            aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X)) *
          ((1 - t) * (1 - t) ^ D'.colLen 0 *
            algebraMap ℤ[X] K (hlMultiplicity ℤ[X] (n + 1) D Polynomial.X)) := by
        rw [hsymm_eq, hB_D, hpow_col]
    _ = algebraMap ℤ[X] K (hlMultiplicity ℤ[X] (n + 1) D Polynomial.X) *
          φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) *
          ∑ i : Fin (n + 1), hlWeight (n + 1) i * x i ^ D.rowLen 0 *
            (((1 - t) ^ D'.colLen 0 *
              algebraMap ℤ[X] K (hlMultiplicity ℤ[X] n D' Polynomial.X)) *
              aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [h1t]
    _ = algebraMap ℤ[X] K (hlMultiplicity ℤ[X] (n + 1) D Polynomial.X) *
          φ (alternant (Fin (n + 1)) ℤ[X] (fun j ↦ n + 1 - 1 - (j : ℕ))) *
          algebraMap ℤ[X] K (QAnalogue.qFactorial Polynomial.X (n + 1 - D.colLen 0)) *
          ∑ i : Fin (n + 1), hlWeight (n + 1) i * x i ^ D.rowLen 0 *
            (algebraMap ℤ[X] K (hlB D' Polynomial.X) *
              aeval (x ∘ i.succAbove) (hallLittlewoodP ℤ[X] n D' Polynomial.X)) := by
        simp_rw [← hB_D', hcol_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

private theorem sum_take_le_of_pairwise {L : List ℕ} (hL : List.Pairwise (· ≥ ·) L) :
    ∀ (k : ℕ) (S : Multiset ℕ), S ≤ (L : Multiset ℕ) → S.card ≤ k →
      S.sum ≤ (L.take k).sum := by
  induction L with
  | nil =>
    intro k S hS _
    have h0 : S = 0 := Multiset.le_zero.mp hS
    simp [h0]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hL
    intro k S hS hk
    rcases k with _ | k'
    · have h0 : S = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      simp [h0]
    · rw [List.take_succ_cons, List.sum_cons]
      by_cases haS : a ∈ S
      · obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem haS
        rw [show ((a :: t : List ℕ) : Multiset ℕ) = a ::ₘ (t : Multiset ℕ) from rfl,
          Multiset.cons_le_cons_iff] at hS
        rw [Multiset.card_cons] at hk
        rw [Multiset.sum_cons]
        exact Nat.add_le_add_left (ih ht k' S' hS (Nat.succ_le_succ_iff.mp hk)) a
      · have hSt : S ≤ (t : Multiset ℕ) := Multiset.le_iff_count.mpr fun x ↦ by
          by_cases hx : x = a
          · subst hx; simp [Multiset.count_eq_zero.mpr haS]
          · have hxc := Multiset.le_iff_count.mp hS x
            rwa [show ((a :: t : List ℕ) : Multiset ℕ) = a ::ₘ (t : Multiset ℕ) from rfl,
              Multiset.count_cons_of_ne hx] at hxc
        rcases eq_or_ne S 0 with rfl | hSne
        · simp
        · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hSne
          obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hx
          have hxt : x ∈ t :=
            Multiset.mem_coe.mp (Multiset.mem_of_le hSt (Multiset.mem_cons_self _ _))
          have hS't : S' ≤ (t : Multiset ℕ) := (Multiset.le_cons_self S' x).trans hSt
          rw [Multiset.card_cons] at hk
          rw [Multiset.sum_cons]
          exact Nat.add_le_add (ha x hxt) (ih ht k' S' hS't (Nat.succ_le_succ_iff.mp hk))

private theorem multiset_sum_filter_pos (s : Multiset ℕ) : (s.filter (0 < ·)).sum = s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases ha : 0 < a
    · simp [ha, ih]
    · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
      simp [ha0, ih]

private theorem prod_qGenHL_filter_pos (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommRing R]
    (s : Multiset ℕ) (t : R) :
    ((s.filter (0 < ·)).map fun a ↦ qGenHL σ R a t).prod =
      (s.map fun a ↦ qGenHL σ R a t).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases ha : 0 < a
    · simp [ha, ih]
    · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
      simp [ha0, ih]

private theorem sum_filter_lt_eq_sum_take (L : List ℕ) (p : ℕ) :
    (∑ j ∈ univ.filter (fun j : Fin L.length ↦ (j : ℕ) < p), L[j]) = (L.take p).sum := by
  induction L generalizing p with
  | nil => simp
  | cons a t ih =>
    rcases p with _ | p'
    · simp
    · rw [List.take_succ_cons, List.sum_cons, Finset.sum_filter]
      change (∑ j : Fin (t.length + 1), if (j : ℕ) < p' + 1 then (a :: t)[j] else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.getElem_fin,
        List.getElem_cons_zero, Fin.val_succ, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      congr 1
      rw [← ih p', Finset.sum_filter]
      simp [Fin.getElem_fin]

private def partitionCast {a b : ℕ} (h : a = b) : a.Partition ≃ b.Partition where
  toFun μ := ⟨μ.parts, μ.parts_pos, μ.parts_sum.trans h⟩
  invFun μ := ⟨μ.parts, μ.parts_pos, μ.parts_sum.trans h.symm⟩
  left_inv _ := Nat.Partition.ext rfl
  right_inv _ := Nat.Partition.ext rfl

private theorem hallLittlewoodQ_eq_sum_qGenPartDeg_aux :
    ∀ (k n : ℕ) (_ : k ≤ n) (D : YoungDiagram), D.colLen 0 = k →
      ∃ c : D.card.Partition → ℤ[X],
        (∀ ξ, ¬ ξ.Dominates (shapePartition D) → c ξ = 0) ∧
        c (shapePartition D) = 1 ∧
        hallLittlewoodQ ℤ[X] n D Polynomial.X =
          ∑ ξ : D.card.Partition, c ξ • qGenPartHL (Fin n) ℤ[X] ξ Polynomial.X := by
  intro k
  induction k with
  | zero =>
    intro n _ D hD0
    have hDbot : D = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hp' := YoungDiagram.mem_iff_lt_colLen.mp
        (D.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩) (by simpa using hp))
      omega)
    subst hDbot
    have hcard0 : (⊥ : YoungDiagram).card = 0 := by rw [YoungDiagram.card, YoungDiagram.cells_bot,
      Finset.card_empty]
    refine ⟨fun _ ↦ 1, fun ξ hnd ↦ ?_, rfl, ?_⟩
    · have hsub : ∀ ξ₁ ξ₂ : (⊥ : YoungDiagram).card.Partition, ξ₁ = ξ₂ := fun ξ₁ ξ₂ ↦
        Nat.Partition.ext (by
          have h1 : ξ₁.parts.sum = 0 := ξ₁.parts_sum.trans hcard0
          have h2 : ξ₂.parts.sum = 0 := ξ₂.parts_sum.trans hcard0
          have he (ξ : (⊥ : YoungDiagram).card.Partition) (hs : ξ.parts.sum = 0) :
              ξ.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
            have hle := Multiset.le_sum_of_mem ha
            have hpos := ξ.parts_pos ha
            omega
          rw [he ξ₁ h1, he ξ₂ h2])
      exact absurd (hsub ξ (shapePartition ⊥) ▸ Nat.Partition.dominates_refl _) hnd
    · have hPbot : hallLittlewoodP ℤ[X] n ⊥ Polynomial.X = 1 := by
        have hmul := hlMultiplicity_mul_alternant_mul_hallLittlewoodP ℤ[X]
          (by simp : (⊥ : YoungDiagram).colLen 0 ≤ n) Polynomial.X
        have hmult :
            hlMultiplicity ℤ[X] n ⊥ Polynomial.X = QAnalogue.qFactorial Polynomial.X n := by
          rw [hlMultiplicity_def, YoungDiagram.rowLen_bot, zero_add, Finset.range_one,
            Finset.prod_singleton, hlPartMult_eq_sub_colLen (by simp) 0, ite_eq_left rfl,
            YoungDiagram.colLen_bot, Nat.sub_zero]
        have hsym : hlSymmetrizer ℤ[X] n ⊥ Polynomial.X =
            C (QAnalogue.qFactorial Polynomial.X n) *
              alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) := by
          rw [hlSymmetrizer_def]
          simp only [YoungDiagram.rowLen_bot, pow_zero, Finset.prod_const_one, one_mul]
          exact skewSymmetrize_hlKernel n Polynomial.X
        have hne : C (QAnalogue.qFactorial (Polynomial.X : ℤ[X]) n) *
            alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) ≠ 0 :=
          mul_ne_zero (fun hc ↦ (QAnalogue.monic_polyQFactorial ℤ n).ne_zero
            (by simpa [QAnalogue.polyQFactorial_def] using MvPolynomial.C_eq_zero.mp hc))
            (alternant_ne_zero_of_injective (injective_staircase n))
        rw [hmult, hsym] at hmul
        exact mul_left_cancel₀ hne (hmul.trans (mul_one _).symm)
      rw [hallLittlewoodQ_def, hlB_bot, map_one, one_mul, hPbot]
      have huniq : (univ : Finset (⊥ : YoungDiagram).card.Partition) = {shapePartition ⊥} := by
        ext ξ; simp only [mem_univ, mem_singleton, true_iff]
        exact Nat.Partition.ext (by
          have he (p : (⊥ : YoungDiagram).card.Partition) : p.parts = 0 :=
            Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
              have hle := Multiset.le_sum_of_mem ha
              have hpos := p.parts_pos ha
              have hs := p.parts_sum.trans hcard0
              omega
          rw [he ξ, he (shapePartition ⊥)])
      rw [huniq, Finset.sum_singleton, one_smul, qGenPartHL_def]
      have h0 : (shapePartition (⊥ : YoungDiagram)).parts = 0 :=
        Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
          have := Multiset.le_sum_of_mem ha
          have := (shapePartition ⊥).parts_pos ha
          have := (shapePartition ⊥).parts_sum.trans hcard0
          omega
      rw [h0]
      simp
  | succ k ih =>
    intro n hkn D hD0
    rcases n with _ | m
    · omega
    have hD1 : 1 ≤ D.colLen 0 := by omega
    have hDn : D.colLen 0 ≤ m + 1 := hD0.symm ▸ hkn
    set D' := rowTail D
    have hD'0 : D'.colLen 0 = k := by rw [colLen_rowTail, hD0, Nat.add_sub_cancel]
    obtain ⟨c', hc'_dom, hc'_self, hc'_eq⟩ := ih m (Nat.succ_le_succ_iff.mp hkn) D' hD'0
    set r : ℕ := D.rowLen 0
    have hr_pos : 1 ≤ r := by
      have hmem : (0, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hcard : D'.card + r = D.card := card_rowTail_add D hD1
    let cTerm : ℕ → ℤ[X] := fun a ↦
      if a = 0 then 1 else (Polynomial.X - 1) * Polynomial.X ^ (a - 1)
    let L : D'.card.Partition → List ℕ := fun η ↦ η.parts.sort (· ≥ ·)
    let Fset (η : D'.card.Partition) :=
      Fintype.piFinset (fun j : Fin (L η).length ↦ range ((L η)[j] + 1))
    let partOf (η : D'.card.Partition) (f : Fin (L η).length → ℕ)
        (hf : f ∈ Fset η) : D.card.Partition :=
      { parts := (r + ∑ j : Fin (L η).length, f j) ::ₘ
          ((List.ofFn fun j : Fin (L η).length ↦ (L η)[j] - f j : Multiset ℕ).filter (0 < ·))
        parts_pos := by
          intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha'
          · omega
          · exact (Multiset.mem_filter.mp ha').2
        parts_sum := by
          rw [Multiset.sum_cons, multiset_sum_filter_pos, Multiset.sum_coe, List.sum_ofFn]
          have hle (j : Fin (L η).length) : f j ≤ (L η)[j] :=
            Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp hf j))
          have hsum_add : (∑ j : Fin (L η).length, f j) +
              ∑ j : Fin (L η).length, ((L η)[j] - f j) =
              ∑ j : Fin (L η).length, (L η)[j] := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_cancel' (hle j)
          simp_rw [Fin.getElem_fin] at hsum_add ⊢
          rw [add_assoc, hsum_add, Fin.sum_univ_getElem (L η), ← Multiset.sum_coe,
            Multiset.sort_eq, η.parts_sum, add_comm]
          exact hcard }
    have hpart_dom (η : D'.card.Partition) (hη : η.Dominates (shapePartition D'))
        (f : Fin (L η).length → ℕ) (hf : f ∈ Fset η) :
        (partOf η f hf).Dominates (shapePartition D) := by
      rw [Nat.Partition.dominates_iff]
      intro p
      rcases p with _ | p'
      · simp
      · have hsortD : (shapePartition D).parts.sort (· ≥ ·) =
            r :: (shapePartition D').parts.sort (· ≥ ·) := by
          rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
            ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
            ofPartition_shapePartition, ofPartition_shapePartition]
          exact rowLens_eq_cons_rowTail hD1
        rw [hsortD, List.take_succ_cons, List.sum_cons]
        have hdom_p' : (List.take p' ((shapePartition D').parts.sort (· ≥ ·))).sum ≤
            (List.take p' (L η)).sum := Nat.Partition.dominates_iff.mp hη p'
        let T : Finset (Fin (L η).length) := univ.filter fun j ↦ (j : ℕ) < p'
        let S : Multiset ℕ := (r + ∑ j, f j) ::ₘ
          ((T.val.map fun j ↦ (L η)[j] - f j).filter (0 < ·))
        have hST : S ≤ (partOf η f hf).parts := by
          dsimp only [S, partOf]
          rw [Multiset.cons_le_cons_iff]
          refine Multiset.filter_le_filter _ ?_
          rw [List.ofFn_eq_map]
          have hfin : (↑((List.finRange (L η).length).map fun j ↦ (L η)[j] - f j) : Multiset ℕ) =
              Multiset.map (fun j ↦ (L η)[j] - f j) (univ : Finset (Fin (L η).length)).val := by
            rw [← Multiset.map_coe]; rfl
          rw [hfin]
          exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ T))
        have hScard : S.card ≤ p' + 1 := by
          rw [Multiset.card_cons]
          have hTf : ((T.val.map fun j ↦ (L η)[j] - f j).filter (0 < ·)).card ≤ T.card :=
            (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)
          have hTle : T.card ≤ p' := by
            calc T.card = (T.image fun j : Fin (L η).length ↦ (j : ℕ)).card :=
                  (Finset.card_image_of_injective T fun _ _ h ↦ Fin.ext h).symm
              _ ≤ (range p').card := Finset.card_le_card fun x hx ↦ by
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
                  exact mem_range.mpr (Finset.mem_filter.mp hj).2
              _ = p' := card_range p'
          omega
        have hSsum : r + (List.take p' (L η)).sum ≤ S.sum := by
          dsimp only [S]
          rw [Multiset.sum_cons, multiset_sum_filter_pos,
            ← Finset.sum_eq_multiset_sum (s := T) (f := fun j ↦ (L η)[j] - f j),
            ← sum_filter_lt_eq_sum_take]
          have hle (j : Fin (L η).length) : f j ≤ (L η)[j] :=
            Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp hf j))
          have hsub : ∑ j ∈ T, f j ≤ ∑ j : Fin (L η).length, f j :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have hadd : (∑ j ∈ T, f j) + ∑ j ∈ T, ((L η)[j] - f j) = ∑ j ∈ T, (L η)[j] := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_cancel' (hle j)
          dsimp only [T] at hsub hadd ⊢
          omega
        have hpart_sort : S ≤ ((partOf η f hf).parts.sort (· ≥ ·) : Multiset ℕ) := by
          rwa [Multiset.sort_eq]
        exact (Nat.add_le_add_left hdom_p' r).trans
          (hSsum.trans (sum_take_le_of_pairwise (Multiset.pairwise_sort _ (· ≥ ·))
            (p' + 1) S hpart_sort hScard))
    have hpart_self (η : D'.card.Partition) (f : Fin (L η).length → ℕ) (hf : f ∈ Fset η)
        (heq : partOf η f hf = shapePartition D) :
        η = shapePartition D' ∧ f = 0 := by
      have hparts := congrArg Nat.Partition.parts heq
      have hmem : r + ∑ j, f j ∈ (shapePartition D).parts := by
        rw [← hparts]; dsimp only [partOf]; exact Multiset.mem_cons_self _ _
      have hle_r : r + ∑ j, f j ≤ r := by
        rw [← toPartition_eq_shapePartition D, YoungDiagram.toPartition_parts] at hmem
        have hget := Multiset.mem_coe.mp hmem
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hget
        have hlen : D.rowLens[idx] = D.rowLen idx := by
          rw [← D.getD_rowLens idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
            Option.getD_some]
        rw [← hidx_eq, hlen]
        exact D.rowLen_anti 0 idx (Nat.zero_le idx)
      have hf0 : f = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero <| by
        have := Finset.single_le_sum (f := fun j ↦ f j) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
        omega
      refine ⟨?_, hf0⟩
      rw [parts_shapePartition_eq_cons hD1] at hparts
      dsimp only [partOf, r] at hparts
      rw [hf0] at hparts
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, Nat.sub_zero] at hparts
      rw [Multiset.cons_inj_right] at hparts
      have hfilt : ((List.ofFn fun j : Fin (L η).length ↦ (L η)[j] : Multiset ℕ).filter
          (0 < ·)) = η.parts := by
        have hall :
            ∀ a ∈ (List.ofFn fun j : Fin (L η).length ↦ (L η)[j] : Multiset ℕ), 0 < a := by
          intro a ha
          have haL : a ∈ L η := by
            obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
            exact List.getElem_mem j.isLt
          exact η.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp haL)
        rw [Multiset.filter_eq_self.mpr hall]
        have hget : (List.ofFn fun j : Fin (L η).length ↦ (L η)[j]) = L η := by
          simp_rw [Fin.getElem_fin]; exact List.ofFn_getElem
        rw [hget]
        exact Multiset.sort_eq η.parts (· ≥ ·)
      exact Nat.Partition.ext (hfilt.symm.trans hparts)
    let c : D.card.Partition → ℤ[X] := fun ξ ↦
      ∑ η : D'.card.Partition, c' η * ∑ f ∈ (Fset η).attach,
        if partOf η f.1 f.2 = ξ then ∏ j : Fin (L η).length, cTerm (f.1 j) else 0
    refine ⟨c, fun ξ hnd ↦ ?_, ?_, ?_⟩
    · refine Finset.sum_eq_zero fun η _ ↦ ?_
      by_cases hη : η.Dominates (shapePartition D')
      · rw [Finset.sum_eq_zero fun f _ ↦ ite_eq_right
          (fun heq : partOf η f.1 f.2 = ξ ↦ hnd (heq ▸ hpart_dom η hη f.1 f.2)), mul_zero]
      · rw [hc'_dom η hη, zero_mul]
    · dsimp only [c]
      refine (Finset.sum_eq_single (shapePartition D') (fun η _ hη ↦ ?_)
        (fun h ↦ absurd (mem_univ _) h)).trans ?_
      · rw [Finset.sum_eq_zero fun f _ ↦ ite_eq_right
          (fun heq : partOf η f.1 f.2 = shapePartition D ↦ hη (hpart_self η f.1 f.2 heq).1),
          mul_zero]
      · rw [hc'_self, one_mul]
        have h0mem : (0 : Fin (L (shapePartition D')).length → ℕ) ∈ Fset (shapePartition D') :=
          Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr (Nat.succ_pos _)
        refine (Finset.sum_eq_single ⟨0, h0mem⟩ (fun f _ hf ↦ ?_)
          (fun h ↦ absurd (mem_attach _ _) h)).trans ?_
        · exact ite_eq_right fun heq : partOf _ f.1 f.2 = shapePartition D ↦
            hf (Subtype.ext (hpart_self _ f.1 f.2 heq).2)
        · rw [ite_eq_left]
          · exact Finset.prod_eq_one fun _ _ ↦ rfl
          · exact Nat.Partition.ext (by
              rw [parts_shapePartition_eq_cons hD1]
              dsimp only [partOf, r]
              simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, Nat.sub_zero]
              rw [Multiset.cons_inj_right]
              have hall : ∀ a ∈ (List.ofFn fun j : Fin (L (shapePartition D')).length ↦
                  (L (shapePartition D'))[j] : Multiset ℕ), 0 < a := fun a ha ↦ by
                obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
                exact (shapePartition D').parts_pos ((Multiset.mem_sort (· ≥ ·)).mp
                  (List.getElem_mem j.isLt))
              rw [Multiset.filter_eq_self.mpr hall]
              have hget : (List.ofFn fun j : Fin (L (shapePartition D')).length ↦
                  (L (shapePartition D'))[j]) = L (shapePartition D') := by
                simp_rw [Fin.getElem_fin]; exact List.ofFn_getElem
              rw [hget]
              exact Multiset.sort_eq _ _)
    · set K := HLFrac (m + 1)
      set φ : MvPolynomial (Fin (m + 1)) ℤ[X] →+* K :=
        algebraMap (MvPolynomial (Fin (m + 1)) ℤ[X]) K
      set x : Fin (m + 1) → K := hlVar (m + 1)
      refine IsFractionRing.injective (MvPolynomial (Fin (m + 1)) ℤ[X]) K ?_
      change φ (hallLittlewoodQ ℤ[X] (m + 1) D Polynomial.X) =
        φ (∑ ξ : D.card.Partition, c ξ • qGenPartHL (Fin (m + 1)) ℤ[X] ξ Polynomial.X)
      rw [aeval_hallLittlewoodQ_peel hD1 hDn]
      have hax (p : MvPolynomial (Fin (m + 1)) ℤ[X]) : aeval (hlVar (m + 1)) p = φ p :=
        RingHom.congr_fun (MvPolynomial.ringHom_ext
          (fun c ↦ by
            dsimp only [K, φ]
            change aeval (hlVar (m + 1)) (C c) =
              algebraMap (MvPolynomial (Fin (m + 1)) ℤ[X]) (HLFrac (m + 1)) (C c)
            rw [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply])
          (fun k ↦ by
            change (aeval (hlVar (m + 1))) (X k) = φ (X k)
            rw [aeval_X]; rfl)) p
      have hterm_η (i : Fin (m + 1)) (η : D'.card.Partition) :
          aeval (x ∘ i.succAbove) (qGenPartHL (Fin m) ℤ[X] η Polynomial.X) =
            ∑ f ∈ (Fset η).attach,
              algebraMap ℤ[X] K (∏ j : Fin (L η).length, cTerm (f.1 j)) *
                x i ^ (∑ j : Fin (L η).length, f.1 j) *
                φ (∏ j : Fin (L η).length, qGenHL (Fin (m + 1)) ℤ[X] ((L η)[j] - f.1 j)
                  Polynomial.X) := by
        conv_lhs => rw [qGenPartHL_def, ← Multiset.sort_eq η.parts (· ≥ ·)]
        change aeval (x ∘ i.succAbove) (((L η : Multiset ℕ).map fun s ↦
          qGenHL (Fin m) ℤ[X] s Polynomial.X).prod) = _
        have hL : L η = List.ofFn fun j : Fin (L η).length ↦ (L η)[j] := by
          simp_rw [Fin.getElem_fin]; exact List.ofFn_getElem.symm
        conv_lhs => rw [hL]
        rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, map_prod]
        have hfac (j : Fin (L η).length) :
            aeval (x ∘ i.succAbove) (qGenHL (Fin m) ℤ[X] (L η)[j] Polynomial.X) =
              ∑ a ∈ range ((L η)[j] + 1),
                algebraMap ℤ[X] K (cTerm a) * x i ^ a *
                  φ (qGenHL (Fin (m + 1)) ℤ[X] ((L η)[j] - a) Polynomial.X) := by
          rw [aeval_succAbove_qGenHL, Finset.sum_range_succ']
          dsimp only [cTerm]
          simp only [Nat.sub_zero, ↓reduceIte, map_one, pow_zero, one_mul]
          rw [add_comm]
          refine congrArg₂ (· + ·) ?_ (hax _)
          refine (Finset.sum_bij (fun a _ ↦ a + 1)
            (fun a ha ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (mem_range.mp ha)⟩)
            (fun _ _ _ _ h ↦ Nat.succ.inj h)
            (fun a ha ↦ ⟨a - 1, mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega),
              Nat.sub_add_cancel (Finset.mem_Icc.mp ha).1⟩)
            (fun a _ ↦ ?_)).symm
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_mul, map_sub,
            map_one, map_pow]
          rw [← hax _]
        change (∏ j : Fin (L η).length,
          aeval (x ∘ i.succAbove) (qGenHL (Fin m) ℤ[X] (L η)[j] Polynomial.X)) = _
        rw [Finset.prod_congr rfl (fun j _ ↦ hfac j), Finset.prod_sum]
        refine Finset.sum_bij
          (fun p hp ↦ ⟨fun j ↦ p j (mem_univ j),
            Fintype.mem_piFinset.mpr fun j ↦ (Finset.mem_pi.mp hp) j (mem_univ j)⟩)
          (fun _ _ ↦ Finset.mem_attach (Fset η) _)
          (fun _ _ _ _ h ↦ by funext j _; exact congrFun (congrArg Subtype.val h) j)
          (fun f _ ↦ ⟨fun j _ ↦ f.1 j,
            Finset.mem_pi.mpr fun j _ ↦ Fintype.mem_piFinset.mp f.2 j, Subtype.ext rfl⟩)
          (fun p _ ↦ ?_)
        simp only [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
        · exact Finset.prod_attach (univ : Finset (Fin (L η).length))
            (fun j ↦ algebraMap ℤ[X] K (cTerm (p j (mem_univ j))))
        · exact congrArg (x i ^ ·) (Finset.sum_attach (univ : Finset (Fin (L η).length))
            (fun j ↦ p j (mem_univ j)))
        · exact Finset.prod_attach (univ : Finset (Fin (L η).length))
            (fun j ↦ φ (qGenHL (Fin (m + 1)) ℤ[X] ((L η)[j] - p j (mem_univ j)) Polynomial.X))
      have hpeel_D' (i : Fin (m + 1)) :
          aeval (hlVar (m + 1) ∘ i.succAbove) (hallLittlewoodQ ℤ[X] m (rowTail D) Polynomial.X) =
            ∑ η : D'.card.Partition, algebraMap ℤ[X] K (c' η) *
              aeval (x ∘ i.succAbove) (qGenPartHL (Fin m) ℤ[X] η Polynomial.X) := by
        change aeval (x ∘ i.succAbove) (hallLittlewoodQ ℤ[X] m D' Polynomial.X) = _
        rw [hc'_eq, map_sum]
        refine Finset.sum_congr rfl fun η _ ↦ by rw [map_smul, Algebra.smul_def]
      simp_rw [hpeel_D', hterm_η, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hmid : (∑ η : D'.card.Partition, ∑ i : Fin (m + 1), ∑ f ∈ (Fset η).attach,
            hlWeight (m + 1) i * hlVar (m + 1) i ^ D.rowLen 0 *
              (algebraMap ℤ[X] K (c' η) *
                (algebraMap ℤ[X] K (∏ j : Fin (L η).length, cTerm (f.1 j)) *
                  x i ^ (∑ j : Fin (L η).length, f.1 j) *
                  φ (∏ j : Fin (L η).length,
                    qGenHL (Fin (m + 1)) ℤ[X] ((L η)[j] - f.1 j) Polynomial.X)))) =
          ∑ η : D'.card.Partition, ∑ f ∈ (Fset η).attach,
            algebraMap ℤ[X] K (c' η * ∏ j : Fin (L η).length, cTerm (f.1 j)) *
              φ (qGenPartHL (Fin (m + 1)) ℤ[X] (partOf η f.1 f.2) Polynomial.X) := by
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hinner : (∑ i : Fin (m + 1), hlWeight (m + 1) i * hlVar (m + 1) i ^ D.rowLen 0 *
              (algebraMap ℤ[X] K (c' η) *
                (algebraMap ℤ[X] K (∏ j : Fin (L η).length, cTerm (f.1 j)) *
                  x i ^ (∑ j : Fin (L η).length, f.1 j) *
                  φ (∏ j : Fin (L η).length,
                    qGenHL (Fin (m + 1)) ℤ[X] ((L η)[j] - f.1 j) Polynomial.X)))) =
            algebraMap ℤ[X] K (c' η * ∏ j : Fin (L η).length, cTerm (f.1 j)) *
              φ (qGenPartHL (Fin (m + 1)) ℤ[X] (partOf η f.1 f.2) Polynomial.X) := by
          have hpull : (∑ i : Fin (m + 1), hlWeight (m + 1) i * hlVar (m + 1) i ^ D.rowLen 0 *
                (algebraMap ℤ[X] K (c' η) *
                  (algebraMap ℤ[X] K (∏ j : Fin (L η).length, cTerm (f.1 j)) *
                    x i ^ (∑ j : Fin (L η).length, f.1 j) *
                    φ (∏ j : Fin (L η).length,
                      qGenHL (Fin (m + 1)) ℤ[X] ((L η)[j] - f.1 j) Polynomial.X)))) =
              algebraMap ℤ[X] K (c' η * ∏ j : Fin (L η).length, cTerm (f.1 j)) *
                (∑ i : Fin (m + 1), hlWeight (m + 1) i *
                  hlVar (m + 1) i ^ (r + ∑ j : Fin (L η).length, f.1 j)) *
                φ (∏ j : Fin (L η).length,
                  qGenHL (Fin (m + 1)) ℤ[X] ((L η)[j] - f.1 j) Polynomial.X) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change _ * x i ^ r * _ = _
            rw [map_mul, pow_add]; ring
          rw [hpull, ← aeval_hlVar_qGenHL (by omega : 1 ≤ r + ∑ j, f.1 j),
            hax _, mul_assoc, ← map_mul]
          congr 2
          rw [qGenPartHL_def]
          change _ = (((r + ∑ j, f.1 j) ::ₘ
            ((List.ofFn fun j : Fin (L η).length ↦ (L η)[j] - f.1 j : Multiset ℕ).filter
              (0 < ·))).map fun s ↦ qGenHL (Fin (m + 1)) ℤ[X] s Polynomial.X).prod
          rw [Multiset.map_cons, Multiset.prod_cons, prod_qGenHL_filter_pos,
            Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
          dsimp only [Function.comp_def]
        exact hinner
      have hrhs : φ (∑ ξ : D.card.Partition,
            c ξ • qGenPartHL (Fin (m + 1)) ℤ[X] ξ Polynomial.X) =
          ∑ ξ : D.card.Partition, ∑ η : D'.card.Partition, ∑ f ∈ (Fset η).attach,
            if partOf η f.1 f.2 = ξ then
              algebraMap ℤ[X] K (c' η) *
                algebraMap ℤ[X] K (∏ j : Fin (L η).length, cTerm (f.1 j)) *
                φ (qGenPartHL (Fin (m + 1)) ℤ[X] ξ Polynomial.X)
            else 0 := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [smul_eq_C_mul, map_mul, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply]
        dsimp only [c]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> simp [mul_assoc]
      rw [hmid, hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte, map_mul]

/-- **Dominance triangularity of $Q_\mu(t)$ in $(q_\xi(t))_{\xi \vdash d}$**:
$Q_\mu(t) = \sum_{\xi \trianglerighteq \mu} c_{\mu,\xi}(t) q_\xi(t)$ in
$\Lambda_{\mathbb{Z}[t]}^d$ with $c_{\mu,\mu}(t) = 1$. -/
theorem stableHallLittlewoodQ_eq_sum_qGenPartDeg {d : ℕ} (μ : d.Partition) :
    ∃ c : d.Partition → ℤ[X],
      (∀ ξ : d.Partition, ¬ ξ.Dominates μ → c ξ = 0) ∧
      c μ = 1 ∧
      stableHallLittlewoodQ ℤ[X] μ Polynomial.X =
        ∑ ξ : d.Partition, c ξ • stableQGenPartDeg ℤ[X] ξ Polynomial.X := by
  have hcol : (ofPartition μ).colLen 0 ≤ d := by
    rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.card_parts_le
  obtain ⟨c', hc'_dom, hc'_self, hc'_eq⟩ := hallLittlewoodQ_eq_sum_qGenPartDeg_aux
    ((ofPartition μ).colLen 0) d hcol (ofPartition μ) rfl
  let e := partitionCast (card_ofPartition μ)
  have he_shape : e (shapePartition (ofPartition μ)) = μ := Nat.Partition.ext <| by
    change (shapePartition (ofPartition μ)).parts = μ.parts
    rw [← toPartition_eq_shapePartition, YoungDiagram.toPartition_parts,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  let c : d.Partition → ℤ[X] := fun ξ ↦ c' (e.symm ξ)
  refine ⟨c, fun ξ hnd ↦ hc'_dom (e.symm ξ) ?_, ?_, ?_⟩
  · intro hdom
    apply hnd
    rw [Nat.Partition.dominates_iff] at hdom ⊢
    simpa [he_shape, e, partitionCast] using hdom
  · have hsymm : e.symm μ = shapePartition (ofPartition μ) :=
      (Equiv.symm_apply_eq e).mpr he_shape.symm
    simpa [c, hsymm] using hc'_self
  · refine stableSymmetricProj_injective_of_le (le_rfl : d ≤ d) (Subtype.ext ?_)
    rw [coe_stableSymmetricProj_stableHallLittlewoodQ, map_sum, Submodule.coe_sum, hc'_eq]
    refine (Equiv.sum_comp e.symm fun ξ ↦
      c' ξ • qGenPartHL (Fin d) ℤ[X] ξ Polynomial.X).symm.trans ?_
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableQGenPartDeg]
    congr 1
    simp [qGenPartHL_def, e, partitionCast]

end PeelingAndTriangularity

end HallLittlewood
