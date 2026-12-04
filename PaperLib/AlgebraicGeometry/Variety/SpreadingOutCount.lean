/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import TauCeti.RingTheory.KrullDimension.FiniteType

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.NoetherNormalization

/-!
# Uniform Spreading-Out Point Bounds over Prime Fields via Noether Normalization

This module establishes the classical spreading-out point-counting bound for systems of integer
polynomial equations (and quasi-affine nonvanishing conditions) reduced modulo primes `p`: if the
rational coordinate ring `ℚ[X₀, ..., X_{n-1}] / I_ℚ` has Krull dimension at most `d`, then there
exists a uniform constant `C : ℕ` independent of `p` such that the number of `𝔽_p`-rational
solutions is at most `C * p ^ d` for every prime `p`.

## Main declarations

* `MvPolynomial.exists_const_card_commonZero_le_pow_of_ringKrullDim_le`: uniform `C * p ^ d`
  `Finset.card` bound on `𝔽_p`-solutions of an integer polynomial system whose rational quotient has
  Krull dimension at most `d`.
* `MvPolynomial.exists_const_natCard_commonZero_le_pow_of_ringKrullDim_le`: `Nat.card` form of the
  uniform `C * p ^ d` bound.
* `MvPolynomial.exists_const_card_commonZero_ne_le_pow_of_ringKrullDim_le`,
  `MvPolynomial.exists_const_natCard_commonZero_ne_le_pow_of_ringKrullDim_le`: quasi-affine
  corollaries for systems with an additional nonvanishing polynomial constraint `g ≠ 0` modeled via
  the Rabinowitsch relation `z * g - 1`.
* `MvPolynomial.ringKrullDim_quotient_hyperbola_le_one`,
  `MvPolynomial.card_commonZero_hyperbola_le`: positive witness for `X₀ * X₁ - 1 = 0` in `𝔸²`.
* `MvPolynomial.card_commonZero_x0_eq_prime`,
  `MvPolynomial.not_exists_const_card_commonZero_x0_le_pow_zero`: sharpness witness showing that
  the line `X₀ = 0` in `𝔸²` has `p` points over `𝔽_p` and cannot satisfy a `C * p ^ 0` bound.
-/

@[expose] public section

namespace MvPolynomial

open Polynomial

private noncomputable def awayToRat (M : ℕ) (hM : 0 < M) :
    Localization.Away (M : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (g := Int.castRingHom ℚ) (M : ℤ)
    (isUnit_iff_ne_zero.mpr (by simpa using hM.ne'))

private lemma awayToRat_algebraMap (M : ℕ) (hM : 0 < M) (z : ℤ) :
    awayToRat M hM (algebraMap ℤ (Localization.Away (M : ℤ)) z) = (z : ℚ) :=
  IsLocalization.Away.lift_eq (g := Int.castRingHom ℚ) (M : ℤ) _ z

private lemma awayToRat_injective (M : ℕ) (hM : 0 < M) :
    Function.Injective (awayToRat M hM) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro z hz
  obtain ⟨k, a, hza⟩ := IsLocalization.Away.surj (M : ℤ) z
  have ha : (a : ℚ) = 0 := by
    have h := congrArg (awayToRat M hM) hza
    rw [map_mul, map_pow, hz, zero_mul, awayToRat_algebraMap] at h
    exact h.symm
  have ha0 : a = 0 := Int.cast_eq_zero.mp ha
  rw [ha0, map_zero] at hza
  exact ((IsLocalization.Away.algebraMap_isUnit (M : ℤ)).pow k).mul_left_eq_zero.mp hza

private lemma awayToRat_comp_algebraMap (M : ℕ) (hM : 0 < M) :
    (awayToRat M hM).comp (algebraMap ℤ (Localization.Away (M : ℤ))) = Int.castRingHom ℚ := by
  ext z
  exact awayToRat_algebraMap M hM z

private lemma exists_awayToRat_eq_of_den_dvd {M : ℕ} (hM : 0 < M) {q : ℚ} (hq : q.den ∣ M) :
    ∃ r : Localization.Away (M : ℤ), awayToRat M hM r = q := by
  obtain ⟨c, hc⟩ := hq
  refine ⟨algebraMap ℤ (Localization.Away (M : ℤ)) (q.num * c) *
    IsLocalization.Away.invSelf (M : ℤ), ?_⟩
  have hinv : (M : ℚ) * awayToRat M hM (IsLocalization.Away.invSelf (M : ℤ)) = 1 := by
    have h := congrArg (awayToRat M hM) (IsLocalization.Away.mul_invSelf (M : ℤ))
    rw [map_mul, awayToRat_algebraMap, map_one] at h
    simpa using h
  have hinv' : awayToRat M hM (IsLocalization.Away.invSelf (M : ℤ)) = (M : ℚ)⁻¹ :=
    eq_inv_of_mul_eq_one_right hinv
  have hc0 : (c : ℚ) ≠ 0 := by
    have : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact hM.ne' hc
    exact_mod_cast this
  rw [map_mul, awayToRat_algebraMap, hinv']
  push_cast
  rw [hc]
  push_cast
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  calc
    (q.num : ℚ) * (c : ℚ) * ((q.den : ℚ) * (c : ℚ))⁻¹
        = (q.num : ℚ) / (q.den : ℚ) := by field_simp
    _ = q := q.num_div_den

private lemma exists_mvPolynomial_away_lift {α : Type*} {M : ℕ} (hM : 0 < M)
    (f : MvPolynomial α ℚ) (hf : ∀ μ ∈ f.support, (f.coeff μ).den ∣ M) :
    ∃ fₘ : MvPolynomial α (Localization.Away (M : ℤ)),
      MvPolynomial.map (awayToRat M hM) fₘ = f := by
  classical
  have hcoeff : ∀ μ ∈ f.support, ∃ r : Localization.Away (M : ℤ),
      awayToRat M hM r = f.coeff μ :=
    fun μ hμ ↦ exists_awayToRat_eq_of_den_dvd hM (hf μ hμ)
  refine ⟨∑ μ ∈ f.support, MvPolynomial.monomial μ
    (if hμ : μ ∈ f.support then Classical.choose (hcoeff μ hμ) else 0), ?_⟩
  simp only [map_sum, MvPolynomial.map_monomial]
  rw [Finset.sum_congr rfl fun μ hμ ↦ ?_, f.support_sum_monomial_coeff]
  split_ifs
  rw [Classical.choose_spec (hcoeff μ hμ)]

private lemma exists_monic_polynomial_mvPolynomial_away_lift {α : Type*} {M : ℕ} (hM : 0 < M)
    (P : Polynomial (MvPolynomial α ℚ)) (hP : P.Monic)
    (hden : ∀ t ≤ P.natDegree, ∀ μ ∈ (P.coeff t).support, ((P.coeff t).coeff μ).den ∣ M) :
    ∃ Pₘ : Polynomial (MvPolynomial α (Localization.Away (M : ℤ))),
      Pₘ.Monic ∧ Pₘ.natDegree = P.natDegree ∧
      Pₘ.map (MvPolynomial.map (awayToRat M hM)) = P := by
  classical
  have hlift : ∀ t (ht : t ≤ P.natDegree),
      ∃ cₘ : MvPolynomial α (Localization.Away (M : ℤ)),
        MvPolynomial.map (awayToRat M hM) cₘ = P.coeff t :=
    fun t ht ↦ exists_mvPolynomial_away_lift hM (P.coeff t) (hden t ht)
  let Pₘ : Polynomial (MvPolynomial α (Localization.Away (M : ℤ))) :=
    ∑ t ∈ Finset.range (P.natDegree + 1), Polynomial.monomial t
      (if ht : t ≤ P.natDegree then Classical.choose (hlift t ht) else 0)
  have hmap : Pₘ.map (MvPolynomial.map (awayToRat M hM)) = P := by
    simp only [Pₘ, Polynomial.map_sum, Polynomial.map_monomial]
    rw [Finset.sum_congr rfl fun t ht ↦ ?_, ← P.as_sum_range_C_mul_X_pow]
    have ht' : t ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    split_ifs
    rw [Classical.choose_spec (hlift t ht'), Polynomial.C_mul_X_pow_eq_monomial]
  have hinj : Function.Injective (MvPolynomial.map (awayToRat M hM) :
      MvPolynomial α (Localization.Away (M : ℤ)) →+* MvPolynomial α ℚ) :=
    MvPolynomial.map_injective _ (awayToRat_injective M hM)
  have hdeg : Pₘ.natDegree = P.natDegree := by
    rw [← hmap, Polynomial.natDegree_map_eq_of_injective hinj]
  have hmonic : Pₘ.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply hinj
    rw [map_one]
    have hcoeff_eq : MvPolynomial.map (awayToRat M hM) (Pₘ.coeff P.natDegree) =
        (Pₘ.map (MvPolynomial.map (awayToRat M hM))).coeff P.natDegree := by
      simp
    rw [hcoeff_eq, hmap]
    exact hP.leadingCoeff
  exact ⟨Pₘ, hmonic, hdeg, hmap⟩

private noncomputable def prodDenMvPoly {α : Type*} (f : MvPolynomial α ℚ) : ℕ :=
  ∏ μ ∈ f.support, (f.coeff μ).den

private lemma prodDenMvPoly_pos {α : Type*} (f : MvPolynomial α ℚ) : 0 < prodDenMvPoly f :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Rat.den_nz _)

private lemma den_dvd_prodDenMvPoly {α : Type*} (f : MvPolynomial α ℚ) {μ : α →₀ ℕ}
    (hμ : μ ∈ f.support) : (f.coeff μ).den ∣ prodDenMvPoly f :=
  Finset.dvd_prod_of_mem _ hμ

private lemma card_filter_le_of_subsingleton {n m d : ℕ}
    (v : Fin m → MvPolynomial (Fin n) ℤ)
    (hsub : Subsingleton (MvPolynomial (Fin n) ℚ ⧸
      Ideal.span (Set.range fun j ↦ MvPolynomial.map (Int.castRingHom ℚ) (v j)))) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      (Finset.univ.filter (fun x : Fin n → ZMod p ↦
        ∀ j : Fin m, MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0)).card ≤ C * p ^ d := by
  classical
  let Iℚ : Ideal (MvPolynomial (Fin n) ℚ) :=
    Ideal.span (Set.range fun j ↦ MvPolynomial.map (Int.castRingHom ℚ) (v j))
  have hone : (1 : MvPolynomial (Fin n) ℚ) ∈ Iℚ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact Subsingleton.elim _ _
  rw [Ideal.mem_span_range_iff_exists_fun] at hone
  obtain ⟨q, hq⟩ := hone
  let M : ℕ := ∏ j : Fin m, prodDenMvPoly (q j)
  have hM : 0 < M :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (prodDenMvPoly_pos (q j)).ne')
  have hqlift : ∀ j : Fin m, ∃ qₘ : MvPolynomial (Fin n) (Localization.Away (M : ℤ)),
      MvPolynomial.map (awayToRat M hM) qₘ = q j := fun j ↦
    exists_mvPolynomial_away_lift hM (q j) fun μ hμ ↦
      (den_dvd_prodDenMvPoly (q j) hμ).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  choose qₘ hqₘ using hqlift
  have hsum_away :
      ∑ j : Fin m,
        qₘ j * MvPolynomial.map (algebraMap ℤ (Localization.Away (M : ℤ))) (v j) = 1 := by
    apply MvPolynomial.map_injective _ (awayToRat_injective M hM)
    simp only [map_sum, map_mul, map_one, hqₘ, MvPolynomial.map_map,
      awayToRat_comp_algebraMap]
    exact hq
  refine ⟨M ^ n, fun p hp ↦ ?_⟩
  by_cases hpM : p ∣ M
  · have hp_le : p ≤ M := Nat.le_of_dvd hM hpM
    have hcard_univ : (Finset.univ : Finset (Fin n → ZMod p)).card = p ^ n := by
      simp [ZMod.card]
    calc
      (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n → ZMod p)).card :=
        Finset.card_filter_le _ _
      _ = p ^ n := hcard_univ
      _ ≤ M ^ n := Nat.pow_le_pow_left hp_le n
      _ ≤ M ^ n * p ^ d := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos d)
  · have hunit : IsUnit (Int.castRingHom (ZMod p) (M : ℤ)) := by
      rw [isUnit_iff_ne_zero]
      change ((M : ℤ) : ZMod p) ≠ 0
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact hpM
    let φₚ : Localization.Away (M : ℤ) →+* ZMod p := IsLocalization.Away.lift (M : ℤ) hunit
    have hcomp : φₚ.comp (algebraMap ℤ (Localization.Away (M : ℤ))) = Int.castRingHom (ZMod p) :=
      IsLocalization.Away.lift_comp _ _
    have hsum_p :
        ∑ j : Fin m, MvPolynomial.map φₚ (qₘ j) *
          MvPolynomial.map (Int.castRingHom (ZMod p)) (v j) = 1 := by
      have h := congrArg (MvPolynomial.map φₚ) hsum_away
      simpa [map_sum, map_mul, MvPolynomial.map_map, hcomp] using h
    have hempty : Finset.univ.filter (fun x : Fin n → ZMod p ↦
        ∀ j : Fin m, MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      have hev := congrArg (MvPolynomial.eval x) hsum_p
      simp only [map_sum, map_mul, map_one] at hev
      have hzero : (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.map φₚ (qₘ j)) *
          MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hx j, mul_zero]
      rw [hzero] at hev
      exact zero_ne_one hev
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_filter_le_of_away_lift {n m s d M : ℕ}
    (v : Fin m → MvPolynomial (Fin n) ℤ) (hs : s ≤ d) (hM : 0 < M)
    (hₘ : Fin s → MvPolynomial (Fin n) (Localization.Away (M : ℤ)))
    (Pₘ : Fin n → Polynomial (MvPolynomial (Fin s) (Localization.Away (M : ℤ))))
    (qₘ : Fin n → Fin m → MvPolynomial (Fin n) (Localization.Away (M : ℤ)))
    (hPₘ_monic : ∀ i : Fin n, (Pₘ i).Monic)
    (hid_away : ∀ i : Fin n,
      Polynomial.eval (MvPolynomial.X i)
        ((Pₘ i).map (MvPolynomial.aeval hₘ).toRingHom) =
      ∑ j : Fin m,
        qₘ i j * MvPolynomial.map (algebraMap ℤ (Localization.Away (M : ℤ))) (v j)) :
    ∀ (p : ℕ) [Fact p.Prime],
      (Finset.univ.filter (fun x : Fin n → ZMod p ↦
        ∀ j : Fin m, MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0)).card ≤
        max (M ^ n) (∏ i : Fin n, (Pₘ i).natDegree) * p ^ d := by
  classical
  intro p hp
  by_cases hpM : p ∣ M
  · have hp_le : p ≤ M := Nat.le_of_dvd hM hpM
    have hcard_univ : (Finset.univ : Finset (Fin n → ZMod p)).card = p ^ n := by
      simp [ZMod.card]
    calc
      (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n → ZMod p)).card :=
        Finset.card_filter_le _ _
      _ = p ^ n := hcard_univ
      _ ≤ M ^ n := Nat.pow_le_pow_left hp_le n
      _ ≤ max (M ^ n) (∏ i : Fin n, (Pₘ i).natDegree) := le_max_left _ _
      _ ≤ max (M ^ n) (∏ i : Fin n, (Pₘ i).natDegree) * p ^ d :=
        Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos d)
  · have hunit : IsUnit (Int.castRingHom (ZMod p) (M : ℤ)) := by
      rw [isUnit_iff_ne_zero]
      change ((M : ℤ) : ZMod p) ≠ 0
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact hpM
    let φₚ : Localization.Away (M : ℤ) →+* ZMod p := IsLocalization.Away.lift (M : ℤ) hunit
    have hcomp : φₚ.comp (algebraMap ℤ (Localization.Away (M : ℤ))) = Int.castRingHom (ZMod p) :=
      IsLocalization.Away.lift_comp _ _
    let hₚ : Fin s → MvPolynomial (Fin n) (ZMod p) := fun k ↦ MvPolynomial.map φₚ (hₘ k)
    let Pₚ : Fin n → Polynomial (MvPolynomial (Fin s) (ZMod p)) :=
      fun i ↦ (Pₘ i).map (MvPolynomial.map φₚ)
    let σₚ : MvPolynomial (Fin s) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
      MvPolynomial.aeval hₚ
    have hσₚ_comm :
        (MvPolynomial.map φₚ).comp (MvPolynomial.aeval hₘ).toRingHom =
          σₚ.toRingHom.comp (MvPolynomial.map φₚ) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [σₚ]
      · intro k
        simp [σₚ, hₚ]
    have hid_p : ∀ i : Fin n,
        Polynomial.eval (MvPolynomial.X i) ((Pₚ i).map σₚ.toRingHom) =
          ∑ j : Fin m, MvPolynomial.map φₚ (qₘ i j) *
            MvPolynomial.map (Int.castRingHom (ZMod p)) (v j) := by
      intro i
      have h1 := congrArg (MvPolynomial.map φₚ) (hid_away i)
      have hlhs : MvPolynomial.map φₚ
          (Polynomial.eval (MvPolynomial.X i)
            ((Pₘ i).map (MvPolynomial.aeval hₘ).toRingHom)) =
          Polynomial.eval (MvPolynomial.X i) ((Pₚ i).map σₚ.toRingHom) := by
        rw [Polynomial.eval_map, Polynomial.hom_eval₂, hσₚ_comm, ← Polynomial.eval_map,
          ← Polynomial.map_map]
        simp [Pₚ]
      have hrhs : MvPolynomial.map φₚ
          (∑ j : Fin m, qₘ i j *
            MvPolynomial.map (algebraMap ℤ (Localization.Away (M : ℤ))) (v j)) =
          ∑ j : Fin m, MvPolynomial.map φₚ (qₘ i j) *
            MvPolynomial.map (Int.castRingHom (ZMod p)) (v j) := by
        simp only [map_sum, map_mul, MvPolynomial.map_map, hcomp]
      rw [hlhs, hrhs] at h1
      exact h1
    let rootsAt : (Fin s → ZMod p) → Fin n → Finset (ZMod p) := fun y i ↦
      ((Pₚ i).map (MvPolynomial.eval y)).roots.toFinset
    have hmonic_eval : ∀ (y : Fin s → ZMod p) (i : Fin n),
        ((Pₚ i).map (MvPolynomial.eval y)).Monic :=
      fun y i ↦ ((hPₘ_monic i).map _).map _
    have hdeg_eval : ∀ (y : Fin s → ZMod p) (i : Fin n),
        ((Pₚ i).map (MvPolynomial.eval y)).natDegree = (Pₘ i).natDegree := fun y i ↦ by
      rw [((hPₘ_monic i).map (MvPolynomial.map φₚ)).natDegree_map,
        (hPₘ_monic i).natDegree_map]
    let Sₚ := Finset.univ.filter (fun x : Fin n → ZMod p ↦
      ∀ j : Fin m, MvPolynomial.eval x
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0)
    have hsub_union : Sₚ ⊆ Finset.univ.biUnion
        (fun y : Fin s → ZMod p ↦ Fintype.piFinset fun i ↦ rootsAt y i) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      let y : Fin s → ZMod p := fun k ↦ MvPolynomial.eval x (hₚ k)
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hmonic_eval y i).ne_zero,
        Polynomial.IsRoot]
      have hev_zero : MvPolynomial.eval x
          (Polynomial.eval (MvPolynomial.X i) ((Pₚ i).map σₚ.toRingHom)) = 0 := by
        rw [hid_p i, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_mul, hx.2 j, mul_zero]
      have hev_eq : MvPolynomial.eval x
          (Polynomial.eval (MvPolynomial.X i) ((Pₚ i).map σₚ.toRingHom)) =
          Polynomial.eval (x i) ((Pₚ i).map (MvPolynomial.eval y)) := by
        have hcomp_eval : (MvPolynomial.eval x).comp σₚ.toRingHom =
            (MvPolynomial.eval y : MvPolynomial (Fin s) (ZMod p) →+* ZMod p) := by
          apply MvPolynomial.ringHom_ext
          · intro r
            simp [σₚ]
          · intro k
            simp [σₚ, y]
        change (MvPolynomial.eval x : MvPolynomial (Fin n) (ZMod p) →+* ZMod p)
            (Polynomial.eval (MvPolynomial.X i) ((Pₚ i).map σₚ.toRingHom)) = _
        rw [Polynomial.eval_map, Polynomial.hom_eval₂, hcomp_eval, ← Polynomial.eval_map]
        simp
      rw [← hev_eq]
      exact hev_zero
    have hcard_fiber : ∀ y : Fin s → ZMod p,
        (Fintype.piFinset fun i ↦ rootsAt y i).card ≤ ∏ i : Fin n, (Pₘ i).natDegree := by
      intro y
      rw [Fintype.card_piFinset]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      calc
        (rootsAt y i).card ≤ ((Pₚ i).map (MvPolynomial.eval y)).roots.card :=
          Multiset.toFinset_card_le _
        _ ≤ ((Pₚ i).map (MvPolynomial.eval y)).natDegree :=
          Polynomial.card_roots' _
        _ = (Pₘ i).natDegree := hdeg_eval y i
    have hcard_S : Sₚ.card ≤ (∏ i : Fin n, (Pₘ i).natDegree) * p ^ s := by
      calc
        Sₚ.card ≤ (Finset.univ.biUnion
            (fun y : Fin s → ZMod p ↦ Fintype.piFinset fun i ↦ rootsAt y i)).card :=
          Finset.card_le_card hsub_union
        _ ≤ ∑ y : Fin s → ZMod p, (Fintype.piFinset fun i ↦ rootsAt y i).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _y : Fin s → ZMod p, ∏ i : Fin n, (Pₘ i).natDegree :=
          Finset.sum_le_sum fun y _ ↦ hcard_fiber y
        _ = Fintype.card (Fin s → ZMod p) * ∏ i : Fin n, (Pₘ i).natDegree := by
          simp
        _ = (∏ i : Fin n, (Pₘ i).natDegree) * p ^ s := by
          rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_comm]
    calc
      Sₚ.card ≤ (∏ i : Fin n, (Pₘ i).natDegree) * p ^ s := hcard_S
      _ ≤ max (M ^ n) (∏ i : Fin n, (Pₘ i).natDegree) * p ^ d :=
        mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hp.out.pos hs)
          (Nat.zero_le _) (Nat.zero_le _)

/-- **Uniform spreading-out point-counting bound (`Finset.card` version).**
Given integer polynomials `v : Fin m → MvPolynomial (Fin n) ℤ`, if the rational coordinate ring
`ℚ[X₀, ..., X_{n-1}] / I_ℚ` generated by `v` has Krull dimension at most `d`, then there exists a
constant `C : ℕ` such that for every prime `p`, the number of `𝔽_p`-rational common zeros of `v`
is at most `C * p ^ d`. -/
theorem exists_const_card_commonZero_le_pow_of_ringKrullDim_le {n m d : ℕ}
    (v : Fin m → MvPolynomial (Fin n) ℤ)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℚ ⧸
      Ideal.span (Set.range fun j ↦ MvPolynomial.map (Int.castRingHom ℚ) (v j))) ≤ d) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      (Finset.univ.filter (fun x : Fin n → ZMod p ↦
        ∀ j : Fin m, MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0)).card ≤ C * p ^ d := by
  classical
  let Iℚ : Ideal (MvPolynomial (Fin n) ℚ) :=
    Ideal.span (Set.range fun j ↦ MvPolynomial.map (Int.castRingHom ℚ) (v j))
  let Aℚ := MvPolynomial (Fin n) ℚ ⧸ Iℚ
  rcases subsingleton_or_nontrivial Aℚ with hsub | hnt
  · exact card_filter_le_of_subsingleton v hsub
  · obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℚ Aℚ
    have hs_dim : ringKrullDim Aℚ = Nat.card (Fin s) :=
      TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj hint
    have hs_le : s ≤ d := by
      rw [hs_dim, Nat.card_fin] at hdim
      exact_mod_cast hdim
    have hsurj := Ideal.Quotient.mk_surjective (I := Iℚ)
    have hlift_g : ∀ k : Fin s, ∃ f : MvPolynomial (Fin n) ℚ,
        Ideal.Quotient.mk Iℚ f = g (MvPolynomial.X k) :=
      fun k ↦ hsurj (g (MvPolynomial.X k))
    choose h hh using hlift_g
    let σ : MvPolynomial (Fin s) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ := MvPolynomial.aeval h
    have hcomp_g : (Ideal.Quotient.mkₐ ℚ Iℚ).comp σ = g := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [σ, hh k]
    have hint_X : ∀ i : Fin n, ∃ P : Polynomial (MvPolynomial (Fin s) ℚ),
        P.Monic ∧ Polynomial.eval₂ g.toRingHom (Ideal.Quotient.mk Iℚ (MvPolynomial.X i)) P = 0 :=
      fun i ↦ hint (Ideal.Quotient.mk Iℚ (MvPolynomial.X i))
    choose P hP_monic hP_eval using hint_X
    have hmem_I : ∀ i : Fin n,
        Polynomial.eval (MvPolynomial.X i) ((P i).map σ.toRingHom) ∈ Iℚ := by
      intro i
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hev : Ideal.Quotient.mk Iℚ (Polynomial.eval (MvPolynomial.X i) ((P i).map σ.toRingHom)) =
          Polynomial.eval₂ ((Ideal.Quotient.mk Iℚ).comp σ.toRingHom)
            (Ideal.Quotient.mk Iℚ (MvPolynomial.X i)) (P i) := by
        rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      rw [hev]
      have hring : (Ideal.Quotient.mk Iℚ).comp σ.toRingHom = g.toRingHom :=
        congrArg AlgHom.toRingHom hcomp_g
      rw [hring]
      exact hP_eval i
    have hspan_i : ∀ i : Fin n, ∃ q : Fin m → MvPolynomial (Fin n) ℚ,
        ∑ j : Fin m, q j * MvPolynomial.map (Int.castRingHom ℚ) (v j) =
          Polynomial.eval (MvPolynomial.X i) ((P i).map σ.toRingHom) := by
      intro i
      exact (Ideal.mem_span_range_iff_exists_fun).mp (hmem_I i)
    choose q hq using hspan_i
    let Mh : ℕ := ∏ k : Fin s, prodDenMvPoly (h k)
    let MP : ℕ := ∏ i : Fin n, ∏ t ∈ Finset.range ((P i).natDegree + 1),
      prodDenMvPoly ((P i).coeff t)
    let Mq : ℕ := ∏ i : Fin n, ∏ j : Fin m, prodDenMvPoly (q i j)
    let M : ℕ := Mh * MP * Mq
    have hMh_pos : 0 < Mh :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (prodDenMvPoly_pos (h k)).ne')
    have hMP_pos : 0 < MP := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun t _ ↦ (prodDenMvPoly_pos ((P i).coeff t)).ne')
    have hMq_pos : 0 < Mq := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (prodDenMvPoly_pos (q i j)).ne')
    have hM : 0 < M := mul_pos (mul_pos hMh_pos hMP_pos) hMq_pos
    have hhlift : ∀ k : Fin s, ∃ hₘ : MvPolynomial (Fin n) (Localization.Away (M : ℤ)),
        MvPolynomial.map (awayToRat M hM) hₘ = h k := fun k ↦
      exists_mvPolynomial_away_lift hM (h k) fun μ hμ ↦
        (den_dvd_prodDenMvPoly (h k) hμ).trans
          ((Finset.dvd_prod_of_mem _ (Finset.mem_univ k)).trans
            ((dvd_mul_right Mh MP).trans (dvd_mul_right _ Mq)))
    choose hₘ hhₘ using hhlift
    have hPlift : ∀ i : Fin n, ∃ Pₘ : Polynomial (MvPolynomial (Fin s) (Localization.Away (M : ℤ))),
        Pₘ.Monic ∧ Pₘ.natDegree = (P i).natDegree ∧
        Pₘ.map (MvPolynomial.map (awayToRat M hM)) = P i := fun i ↦
      exists_monic_polynomial_mvPolynomial_away_lift hM (P i) (hP_monic i) fun t ht μ hμ ↦
        (den_dvd_prodDenMvPoly ((P i).coeff t) hμ).trans
          ((Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).trans
            ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans
              ((dvd_mul_left MP Mh).trans (dvd_mul_right _ Mq))))
    choose Pₘ hPₘ_monic _ hPₘ_map using hPlift
    have hqlift : ∀ i : Fin n, ∀ j : Fin m,
        ∃ qₘ : MvPolynomial (Fin n) (Localization.Away (M : ℤ)),
          MvPolynomial.map (awayToRat M hM) qₘ = q i j := fun i j ↦
      exists_mvPolynomial_away_lift hM (q i j) fun μ hμ ↦
        (den_dvd_prodDenMvPoly (q i j) hμ).trans
          ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
            ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_left Mq _)))
    choose qₘ hqₘ using fun i ↦ hqlift i
    let σₘ : MvPolynomial (Fin s) (Localization.Away (M : ℤ)) →ₐ[Localization.Away (M : ℤ)]
        MvPolynomial (Fin n) (Localization.Away (M : ℤ)) := MvPolynomial.aeval hₘ
    have hσ_comm :
        (MvPolynomial.map (awayToRat M hM)).comp σₘ.toRingHom =
          σ.toRingHom.comp (MvPolynomial.map (awayToRat M hM)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [σₘ, σ]
      · intro k
        simp [σₘ, σ, hhₘ k]
    have hid_away : ∀ i : Fin n,
        Polynomial.eval (MvPolynomial.X i) ((Pₘ i).map σₘ.toRingHom) =
          ∑ j : Fin m, qₘ i j *
            MvPolynomial.map (algebraMap ℤ (Localization.Away (M : ℤ))) (v j) := by
      intro i
      apply MvPolynomial.map_injective _ (awayToRat_injective M hM)
      have hlhs : MvPolynomial.map (awayToRat M hM)
          (Polynomial.eval (MvPolynomial.X i) ((Pₘ i).map σₘ.toRingHom)) =
          Polynomial.eval (MvPolynomial.X i) ((P i).map σ.toRingHom) := by
        rw [Polynomial.eval_map, Polynomial.hom_eval₂, hσ_comm, ← Polynomial.eval_map,
          ← Polynomial.map_map, hPₘ_map i]
        simp
      have hrhs : MvPolynomial.map (awayToRat M hM)
          (∑ j : Fin m, qₘ i j *
            MvPolynomial.map (algebraMap ℤ (Localization.Away (M : ℤ))) (v j)) =
          ∑ j : Fin m, q i j * MvPolynomial.map (Int.castRingHom ℚ) (v j) := by
        simp only [map_sum, map_mul, hqₘ, MvPolynomial.map_map, awayToRat_comp_algebraMap]
      rw [hlhs, hrhs, hq i]
    exact ⟨max (M ^ n) (∏ i : Fin n, (Pₘ i).natDegree),
      card_filter_le_of_away_lift v hs_le hM hₘ Pₘ qₘ hPₘ_monic hid_away⟩

/-- **Uniform spreading-out point-counting bound (`Nat.card` version).**
Given integer polynomials `v : Fin m → MvPolynomial (Fin n) ℤ`, if the rational coordinate ring
`ℚ[X₀, ..., X_{n-1}] / I_ℚ` generated by `v` has Krull dimension at most `d`, then there exists a
constant `C : ℕ` such that for every prime `p`, the cardinality `Nat.card` of the set of
`𝔽_p`-rational common zeros of `v` is at most `C * p ^ d`. -/
theorem exists_const_natCard_commonZero_le_pow_of_ringKrullDim_le {n m d : ℕ}
    (v : Fin m → MvPolynomial (Fin n) ℤ)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℚ ⧸
      Ideal.span (Set.range fun j ↦ MvPolynomial.map (Int.castRingHom ℚ) (v j))) ≤ d) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      Nat.card {x : Fin n → ZMod p // ∀ j : Fin m, MvPolynomial.eval x
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0} ≤ C * p ^ d := by
  obtain ⟨C, hC⟩ := exists_const_card_commonZero_le_pow_of_ringKrullDim_le v hdim
  refine ⟨C, fun p hp ↦ ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hC p

/-- **Quasi-affine uniform spreading-out point-counting bound (`Finset.card` version).**
Given integer polynomials `v : Fin m → MvPolynomial (Fin n) ℤ` and `g : MvPolynomial (Fin n) ℤ`,
adjoin an auxiliary variable `X (Fin.last n)` and the Rabinowitsch relation
`X (Fin.last n) * g - 1`. If the resulting rational quotient ring in `n + 1` variables has Krull
dimension at most `d`, then there exists `C : ℕ` such that for every prime `p`, the number of
`𝔽_p`-rational common zeros of `v` where `g ≠ 0` is at most `C * p ^ d`. -/
theorem exists_const_card_commonZero_ne_le_pow_of_ringKrullDim_le {n m d : ℕ}
    (v : Fin m → MvPolynomial (Fin n) ℤ) (g : MvPolynomial (Fin n) ℤ)
    (hdim : ringKrullDim (MvPolynomial (Fin (n + 1)) ℚ ⧸
      Ideal.span (Set.range fun j ↦ MvPolynomial.map (Int.castRingHom ℚ)
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (n + 1)) ℤ)
          (fun k ↦ MvPolynomial.rename Fin.castSucc (v k))
          (MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc g - 1) j))) ≤ d) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      (Finset.univ.filter (fun x : Fin n → ZMod p ↦
        (∀ j : Fin m, MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0) ∧
        MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p)) g) ≠ 0)).card ≤ C * p ^ d := by
  let w : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℤ :=
    Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (n + 1)) ℤ)
      (fun k ↦ MvPolynomial.rename Fin.castSucc (v k))
      (MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc g - 1)
  obtain ⟨C, hC⟩ := exists_const_card_commonZero_le_pow_of_ringKrullDim_le w hdim
  refine ⟨C, fun p hp ↦ ?_⟩
  let S₁ := Finset.univ.filter (fun x : Fin n → ZMod p ↦
    (∀ j : Fin m, MvPolynomial.eval x
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0) ∧
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p)) g) ≠ 0)
  let S₂ := Finset.univ.filter (fun y : Fin (n + 1) → ZMod p ↦
    ∀ j : Fin (m + 1), MvPolynomial.eval y
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (w j)) = 0)
  let φ : (Fin n → ZMod p) → (Fin (n + 1) → ZMod p) := fun x ↦
    Fin.snoc x (MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p)) g))⁻¹
  have hcard : S₁.card ≤ S₂.card := by
    refine Finset.card_le_card_of_injOn φ (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h12 ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
      cases j using Fin.lastCases with
      | last =>
        simp only [w, Fin.snoc_last, map_sub, map_mul, MvPolynomial.map_X, map_one,
          MvPolynomial.map_rename, MvPolynomial.eval_X, MvPolynomial.eval_rename]
        have hcomp : φ x ∘ Fin.castSucc = x := by
          ext i
          simp [φ]
        rw [hcomp]
        simp only [φ, Fin.snoc_last, inv_mul_cancel₀ hx.2.2, sub_self]
      | cast k =>
        simp only [w, Fin.snoc_castSucc, MvPolynomial.map_rename, MvPolynomial.eval_rename]
        have hcomp : φ x ∘ Fin.castSucc = x := by
          ext i
          simp [φ]
        rw [hcomp]
        exact hx.2.1 k
    · ext i
      have h12' := congrFun h12 i.castSucc
      simpa [φ] using h12'
  exact hcard.trans (hC p)

/-- **Quasi-affine uniform spreading-out point-counting bound (`Nat.card` version).** -/
theorem exists_const_natCard_commonZero_ne_le_pow_of_ringKrullDim_le {n m d : ℕ}
    (v : Fin m → MvPolynomial (Fin n) ℤ) (g : MvPolynomial (Fin n) ℤ)
    (hdim : ringKrullDim (MvPolynomial (Fin (n + 1)) ℚ ⧸
      Ideal.span (Set.range fun j ↦ MvPolynomial.map (Int.castRingHom ℚ)
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (n + 1)) ℤ)
          (fun k ↦ MvPolynomial.rename Fin.castSucc (v k))
          (MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc g - 1) j))) ≤ d) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      Nat.card {x : Fin n → ZMod p //
        (∀ j : Fin m, MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (v j)) = 0) ∧
        MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p)) g) ≠ 0} ≤ C * p ^ d := by
  obtain ⟨C, hC⟩ := exists_const_card_commonZero_ne_le_pow_of_ringKrullDim_le v g hdim
  refine ⟨C, fun p hp ↦ ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hC p

/-- Positive witness: the hyperbola `X₀ * X₁ - 1` in `𝔸²` defines a rational coordinate ring of
Krull dimension at most `1`. -/
theorem ringKrullDim_quotient_hyperbola_le_one :
    ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span (Set.range fun j : Fin 1 ↦ MvPolynomial.map (Int.castRingHom ℚ)
        (![MvPolynomial.X 0 * MvPolynomial.X 1 - 1] j))) ≤ 1 := by
  let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
  have hrange : Set.range (fun j : Fin 1 ↦ MvPolynomial.map (Int.castRingHom ℚ)
      (![MvPolynomial.X 0 * MvPolynomial.X 1 - 1] j)) = {f} := by
    ext x
    simp [f]
  rw [hrange]
  have hf0 : f ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval 0) h
    simp [f] at this
  have hle := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (Ideal.span {f}))
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero hf0)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at hle
  rcases eq_or_ne (ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f})) ⊥ with hbot | hnbot
  · simp [hbot]
  · lift ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}) to ℕ∞ using hnbot with k
    cases k with
    | top =>
      exact absurd hle (by decide)
    | coe k =>
      have h' : ((k + 1 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by simpa using WithBot.coe_le_coe.mp hle
      have hk : k + 1 ≤ 2 := Nat.cast_le.mp h'
      have hk1 : k ≤ 1 := by omega
      exact_mod_cast hk1

/-- Positive witness: for every prime `p`, the hyperbola `X₀ * X₁ - 1 = 0` in `𝔸²(𝔽_p)` has at
most `1 * p ^ 1` solutions (in fact `p - 1 ≤ p`). -/
theorem card_commonZero_hyperbola_le (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter (fun x : Fin 2 → ZMod p ↦
      ∀ j : Fin 1, MvPolynomial.eval x
        (MvPolynomial.map (Int.castRingHom (ZMod p))
          (![MvPolynomial.X 0 * MvPolynomial.X 1 - 1] j)) = 0)).card ≤ 1 * p ^ 1 := by
  rw [one_mul, pow_one]
  let S := Finset.univ.filter (fun x : Fin 2 → ZMod p ↦
    ∀ j : Fin 1, MvPolynomial.eval x
      (MvPolynomial.map (Int.castRingHom (ZMod p))
        (![MvPolynomial.X 0 * MvPolynomial.X 1 - 1] j)) = 0)
  have hinj : Set.InjOn (fun x : Fin 2 → ZMod p ↦ x 0) S := by
    intro x₁ hx₁ x₂ hx₂ h0
    dsimp only at h0
    rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
    have h1 := hx₁.2 0
    have h2 := hx₂.2 0
    simp only [Matrix.cons_val_zero, map_sub, map_mul, MvPolynomial.map_X, map_one,
      MvPolynomial.eval_X, sub_eq_zero] at h1 h2
    have hx1_ne : x₁ 0 ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at h1
      exact zero_ne_one h1
    ext i
    fin_cases i
    · exact h0
    · have hmul : x₁ 0 * x₁ 1 = x₁ 0 * x₂ 1 := by
        calc
          x₁ 0 * x₁ 1 = 1 := h1
          _ = x₂ 0 * x₂ 1 := h2.symm
          _ = x₁ 0 * x₂ 1 := by rw [h0]
      exact mul_left_cancel₀ hx1_ne hmul
  calc
    S.card ≤ (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_le_card_of_injOn (fun x ↦ x 0) (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = p := by rw [Finset.card_univ, ZMod.card]

/-- Sharpness witness: for every prime `p`, the line `X₀ = 0` in `𝔸²(𝔽_p)` has exactly `p`
solutions. -/
theorem card_commonZero_x0_eq_prime (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter (fun x : Fin 2 → ZMod p ↦
      ∀ j : Fin 1, MvPolynomial.eval x
        (MvPolynomial.map (Int.castRingHom (ZMod p))
          (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)] j)) = 0)).card = p := by
  let S := Finset.univ.filter (fun x : Fin 2 → ZMod p ↦
    ∀ j : Fin 1, MvPolynomial.eval x
      (MvPolynomial.map (Int.castRingHom (ZMod p))
        (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)] j)) = 0)
  have hcard : S.card = (Finset.univ : Finset (ZMod p)).card := by
    refine Finset.card_bij (fun x _ ↦ x 1) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h1 ↦ ?_) (fun y _ ↦ ?_)
    · rw [Finset.mem_filter] at hx₁ hx₂
      have h0₁ := hx₁.2 0
      have h0₂ := hx₂.2 0
      simp only [Matrix.cons_val_zero, MvPolynomial.map_X, MvPolynomial.eval_X] at h0₁ h0₂
      ext i
      fin_cases i
      · exact h0₁.trans h0₂.symm
      · exact h1
    · refine ⟨![0, y], Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩, rfl⟩
      fin_cases j
      simp
  rw [hcard, Finset.card_univ, ZMod.card]

/-- Sharpness witness: the line `X₀ = 0` in `𝔸²` (of Krull dimension `1`) cannot satisfy a
uniform `C * p ^ 0` bound across all primes `p`. -/
theorem not_exists_const_card_commonZero_x0_le_pow_zero :
    ¬ ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      (Finset.univ.filter (fun x : Fin 2 → ZMod p ↦
        ∀ j : Fin 1, MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom (ZMod p))
            (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)] j)) = 0)).card ≤ C * p ^ 0 := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (C + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hle := hC p
  rw [card_commonZero_x0_eq_prime p, pow_zero, mul_one] at hle
  omega

end MvPolynomial
