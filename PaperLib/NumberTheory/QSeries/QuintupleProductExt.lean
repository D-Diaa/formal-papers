/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.PiTopology

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QSeries.TwoDissection
import Mathlib.Algebra.DualNumber

/-!
# Watson's Quintuple Product Identity and First Differential Specialization

Formalization of Watson's quintuple product identity over an arbitrary commutative ring `R`
equipped with a Hausdorff topology under standard Lean axioms, together with its differential
specialization at $z = 1$ via dual numbers.

## Main definitions

* `PaperLib.PowerSeries.quintupleOneSeries`: the differential specialization series
  $Q_1(X) = \sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$ in `R⟦X⟧`.

## Main results

* `PaperLib.PowerSeries.quintuple_product`: Watson's quintuple product identity
  $(z - 1) (X; X)_\infty (z X; X)_\infty (z^{-1} X; X)_\infty (z^2 X; X^2)_\infty
  (z^{-2} X; X^2)_\infty = \sum_{k \in \mathbb{Z}} (z^{1 - 3k} - z^{3k}) X^{k(3k-1)/2}$
  in `R⟦X⟧` under `PowerSeries.WithPiTopology` for any `z : Rˣ`.
* `PaperLib.PowerSeries.quintupleOneSeries_def`, `PaperLib.PowerSeries.coeff_quintupleOneSeries`,
  `PaperLib.PowerSeries.coeff_quintupleOneSeries_pentagonal`,
  `PaperLib.PowerSeries.constantCoeff_quintupleOneSeries`,
  `PaperLib.PowerSeries.coeff_quintupleOneSeries_eq_zero`,
  `PaperLib.PowerSeries.map_quintupleOneSeries`,
  `PaperLib.PowerSeries.hasSum_quintupleOneSeries`,
  `PaperLib.PowerSeries.quintupleOneSeries_eq_tsum`,
  `PaperLib.PowerSeries.isUnit_quintupleOneSeries`: API for `quintupleOneSeries`.
* `PaperLib.PowerSeries.quintupleOneSeries_mul_expand_two_sq`: differential specialization
  $Q_1(X) (X^2; X^2)_\infty^2 = (X; X)_\infty^5$ over any commutative ring `R`.

## References

* G. N. Watson, *Theorems Stated by Ramanujan (VII): Theorems on Continued Fractions*,
  J. London Math. Soc. s1-4 (1929), 39–48, `doi:10.1112/jlms/s1-4.1.39`.
* L. Carlitz and M. V. Subbarao, *A Simple Proof of the Quintuple Product Identity*,
  Proc. Amer. Math. Soc. 32 (1972), 42–44, `doi:10.1090/s0002-9939-1972-0289316-2`.
* S. Cooper, *The quintuple product identity*, Int. J. Number Theory 2 (2006), 115–161,
  `doi:10.1142/s1793042106000401`.
* B. C. Berndt, *Number Theory in the Spirit of Ramanujan*, AMS Student Mathematical Library 34,
  2006, `doi:10.1090/stml/034`.
* M. D. Hirschhorn, *The Power of q*, Developments in Mathematics 49, Springer, 2017,
  `doi:10.1007/978-3-319-57762-3`.
-/

public section

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

namespace PaperLib.PowerSeries

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri m

private lemma tri_add_tri_pred (m : ℕ) : m * (m + 1) / 2 + m * (m - 1) / 2 = m * m := by
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    have h1 := two_mul_tri (m + 1); have h2 := two_mul_tri m
    have h3 : (m + 1) * (m + 1 + 1) + (m + 1) * m = 2 * ((m + 1) * (m + 1)) := by ring
    omega

private lemma tri_add_tri_succ (m : ℕ) :
    m * (m + 1) / 2 + (m + 1) * (m + 2) / 2 = (m + 1) * (m + 1) := by
  have h1 := two_mul_tri m; have h2 := two_mul_tri (m + 1)
  rw [show (m + 1) * (m + 2) = (m + 1) * (m + 1 + 1) by ring] at h2 ⊢
  have h3 : m * (m + 1) + (m + 1) * (m + 1 + 1) = 2 * ((m + 1) * (m + 1)) := by ring
  omega

private lemma neg_one_pow_tri_add_tri_pred {R : Type*} [Ring R] (m : ℕ) :
    (-1 : R) ^ (m * (m + 1) / 2) * (-1 : R) ^ (m * (m - 1) / 2) = (-1 : R) ^ m := by
  rw [← pow_add, tri_add_tri_pred]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [(show Even ((r + r) * (r + r)) from ⟨2 * r * r, by ring⟩).neg_one_pow,
      (show Even (r + r) from ⟨r, rfl⟩).neg_one_pow]
  · rw [(show Odd ((2 * r + 1) * (2 * r + 1)) from ⟨2 * r * r + 2 * r, by ring⟩).neg_one_pow,
      (show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow]

private lemma neg_one_pow_tri_add_tri_succ {R : Type*} [Ring R] (m : ℕ) :
    (-1 : R) ^ (m * (m + 1) / 2) * (-1 : R) ^ ((m + 1) * (m + 2) / 2) = (-1 : R) ^ (m + 1) := by
  rw [← pow_add, tri_add_tri_succ]
  rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr, (show Even ((r + r) * (r + r)) from ⟨2 * r * r, by ring⟩).neg_one_pow,
      (show Even (r + r) from ⟨r, rfl⟩).neg_one_pow]
  · rw [hr, (show Odd ((2 * r + 1) * (2 * r + 1)) from ⟨2 * r * r + 2 * r, by ring⟩).neg_one_pow,
      (show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow]

private lemma triZ_recover_pent (k : ℤ) :
    (let n := pentagonal k
     let s := Nat.sqrt (24 * n + 1)
     if s % 6 = 5 then (((s + 1) / 6 : ℕ) : ℤ) else -(((s - 1) / 6 : ℕ) : ℤ)) = k := by
  dsimp only
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast]
    rcases m with _ | m'
    · have h0 : pentagonal 0 = 0 := by have := two_mul_natCast_pentagonal 0; omega
      simp [h0]
    · have hp' := two_mul_natCast_pentagonal (m' + 1 : ℕ)
      have hsq : 24 * pentagonal (m' + 1 : ℕ) + 1 = (6 * m' + 5) * (6 * m' + 5) := by
        zify; push_cast at hp' ⊢; linarith
      rw [hsq, Nat.sqrt_eq]
      have hmod : (6 * m' + 5) % 6 = 5 := by omega
      simp only [hmod, ↓reduceIte]; omega
  | negSucc m =>
    have hp := two_mul_natCast_pentagonal (Int.negSucc m)
    have hsq : 24 * pentagonal (Int.negSucc m) + 1 = (6 * m + 7) * (6 * m + 7) := by
      zify; rw [Int.negSucc_eq] at hp ⊢; linarith
    rw [hsq, Nat.sqrt_eq]
    have hmod : (6 * m + 7) % 6 ≠ 5 := by omega
    simp only [hmod, ↓reduceIte, Int.negSucc_eq]; omega

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma hasSum_of_injective_coeff {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {f : R⟦X⟧} {e : ι → ℕ} (he : Function.Injective e)
    (h0 : ∀ n, n ∉ Set.range e → coeff n f = 0) :
    HasSum (fun k ↦ C (coeff (e k) f) * (X : R⟦X⟧) ^ e k) f := by
  change HasSum ((fun n ↦ C (coeff n f) * (X : R⟦X⟧) ^ n) ∘ e) f
  rw [he.hasSum_iff fun n hn ↦ by simp [h0 n hn]]
  simpa [monomial_eq_C_mul_X_pow] using f.hasSum_of_monomials_self

private def triZ (m : ℤ) : ℕ := (m * (m - 1) / 2).toNat

private lemma two_mul_natCast_triZ (m : ℤ) : 2 * (triZ m : ℤ) = m * (m - 1) := by
  have hnn : 0 ≤ m * (m - 1) / 2 := by
    rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [show (2 * k) * (2 * k - 1) = (k * (2 * k - 1)) * 2 by ring,
        Int.mul_ediv_cancel _ (by decide)]
      rcases lt_trichotomy k 0 with hk | rfl | hk <;> [nlinarith; simp; nlinarith]
    · rw [show (2 * k + 1) * (2 * k + 1 - 1) = ((2 * k + 1) * k) * 2 by ring,
        Int.mul_ediv_cancel _ (by decide)]
      rcases lt_trichotomy k 0 with hk | rfl | hk <;> [nlinarith; simp; nlinarith]
  rw [triZ, Int.toNat_of_nonneg hnn]
  exact Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self m)

private lemma natAbs_le_triZ_add_one (m : ℤ) : m.natAbs ≤ triZ m + 1 := by
  have h := two_mul_natCast_triZ m
  zify
  rcases le_total m 0 with hm | hm
  · rw [abs_of_nonpos hm]; nlinarith [sq_nonneg (2 * m + 1)]
  · rw [abs_of_nonneg hm]; nlinarith [sq_nonneg (2 * m - 3)]

private lemma natAbs_le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  zify
  rcases le_total k 0 with hk | hk
  · rw [abs_of_nonpos hk]; nlinarith [sq_nonneg (2 * k + 1)]
  · rw [abs_of_nonneg hk]; nlinarith [sq_nonneg (2 * k - 1)]

private lemma summable_smul_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    (c : ℤ → R) (e : ℤ → ℕ) (C₀ : ℕ) (he : ∀ k : ℤ, k.natAbs ≤ e k + C₀) :
    Summable fun k : ℤ ↦ c k • (X : R⟦X⟧) ^ e k := by
  rw [WithPiTopology.summable_iff_summable_coeff]; intro d
  refine summable_of_ne_finset_zero
    (s := Finset.Icc (-((d + C₀ : ℕ) : ℤ)) ((d + C₀ : ℕ) : ℤ)) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hgt : d < e k := by have := he k; omega
  simp [smul_eq_C_mul, hgt.ne]

private lemma coeff_tsum_smul_X_pow {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (c : ℤ → R) (e : ℤ → ℕ) (d : ℕ) (B : ℤ)
    (hB : ∀ k : ℤ, k ∉ Finset.Icc (-B) B → d < e k)
    (hg : Summable fun k : ℤ ↦ c k • (X : R⟦X⟧) ^ e k) :
    coeff d (∑' k : ℤ, c k • (X : R⟦X⟧) ^ e k) =
      ∑ k ∈ Finset.Icc (-B) B, coeff d (c k • (X : R⟦X⟧) ^ e k) := by
  have hc : HasSum (fun k : ℤ ↦ coeff d (c k • (X : R⟦X⟧) ^ e k))
      (coeff d (∑' k : ℤ, c k • (X : R⟦X⟧) ^ e k)) :=
    ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hg.hasSum) d
  exact hc.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    simp [smul_eq_C_mul, (hB k hk).ne])

private lemma dvd_unit_mul_qPochhammer_mul_qBinom_sub_one' {R : Type*} [CommRing R] (q : R)
    {M N j : ℕ} (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    q ^ (M + 1) ∣ (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
      (qPochhammer q q N * qBinom q (2 * N) j - 1) := by
  have dvd_sub_one : ∀ (a : R) (d : ℕ), a ∣ qPochhammer a q d - 1 := fun a d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [qPochhammer_succ_right, show qPochhammer a q d * (1 - a * q ^ d) - 1 =
        (qPochhammer a q d - 1) - a * (qPochhammer a q d * q ^ d) by ring]
      exact dvd_sub ih (dvd_mul_right a _)
  have dvd_self : ∀ {m : ℕ}, M ≤ m → q ^ (M + 1) ∣ qPochhammer q q m - qPochhammer q q M :=
    fun {m} hMm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
      rw [qPochhammer_add, ← mul_sub_one, ← pow_succ']
      exact dvd_mul_of_dvd_right (dvd_sub_one (q ^ (M + 1)) d) _
  have hmul : (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
        (qPochhammer q q N * qBinom q (2 * N) j - 1) =
      qPochhammer q q N * qPochhammer q q (2 * N) -
        qPochhammer q q j * qPochhammer q q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1; rw [← qBinom_mul_qPochhammer_mul_qPochhammer q hj]; ring
  rw [hmul]; set P := qPochhammer q q M
  rw [show qPochhammer q q N * qPochhammer q q (2 * N) -
      qPochhammer q q j * qPochhammer q q (2 * N - j) =
      (qPochhammer q q N - P) * qPochhammer q q (2 * N) + P * (qPochhammer q q (2 * N) - P) -
      (qPochhammer q q j - P) * qPochhammer q q (2 * N - j) -
      P * (qPochhammer q q (2 * N - j) - P) by ring]
  exact dvd_sub (dvd_sub (dvd_add
    (dvd_mul_of_dvd_left (dvd_self hMN) _)
    (dvd_mul_of_dvd_right (dvd_self (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (dvd_self hMj) _))
    (dvd_mul_of_dvd_right (dvd_self hMj') _)

private lemma X_pow_dvd_tprod_sub_prod_range {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1)
    (d N : ℕ) (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma quintuple_aux_A {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (z : Rˣ) :
    (C (z : R) - 1) * pentagonalSeries R *
        (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) =
      ∑' m : ℤ, (((m + 1).negOnePow : R) * (((z : Rˣ) ^ m : Rˣ) : R)) •
        (X : R⟦X⟧) ^ triZ m := by
  ext n
  set cM : ℤ → R := fun m ↦ ((m + 1).negOnePow : R) * (((z : Rˣ) ^ m : Rˣ) : R)
  set fM : ℤ → R⟦X⟧ := fun m ↦ cM m • (X : R⟦X⟧) ^ triZ m
  have hfM_sum : Summable fM := summable_smul_X_pow cM triZ 1 natAbs_le_triZ_add_one
  set N : ℕ := 2 * n + 2
  set a : R⟦X⟧ := -C (z : R) * X
  set b : R⟦X⟧ := -C ((z⁻¹ : Rˣ) : R)
  have hab : a * b = X := by
    dsimp only [a, b]
    calc (-C (z : R) * X) * (-C ((z⁻¹ : Rˣ) : R))
        = (C (z : R) * C ((z⁻¹ : Rˣ) : R)) * X := by ring
      _ = C ((z : R) * ((z⁻¹ : Rˣ) : R)) * X := by rw [← map_mul]
      _ = X := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  have hprod_eq : qPochhammer (X : R⟦X⟧) X N *
      (∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1)) *
        (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ i)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (qPochhammer (X : R⟦X⟧) X N * qBinom X (2 * N) (N + k).toNat) * jacobiTerm a b k := by
    have h := prod_one_add_mul_one_add_eq_sum_Icc a b N
    rw [hab] at h
    have hcongr : (∏ i ∈ Finset.range N, (1 + a * (X : R⟦X⟧) ^ i) * (1 + b * X ^ i)) =
        ∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1)) *
          (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [a, b]; rw [pow_succ']; ring
    rw [← hcongr, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hjac_dvd : ∀ k : ℤ, k ∉ Finset.Icc (-(n + 1 : ℤ)) (n + 1) →
      (X : R⟦X⟧) ^ (n + 1) ∣ jacobiTerm a b k := by
    intro k hk; rw [Finset.mem_Icc] at hk
    cases k with
    | ofNat r =>
      rw [Int.ofNat_eq_natCast] at hk ⊢
      have hr : n + 2 ≤ r := by omega
      have hle : n + 1 ≤ r * (r + 1) / 2 := by have := two_mul_tri r; nlinarith
      rw [jacobiTerm_natCast]
      dsimp only [a, b]; rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hle) _) _
    | negSucc r =>
      rw [Int.negSucc_eq] at hk
      have hr : n + 1 ≤ r := by omega
      have hle : n + 1 ≤ r * (r + 1) / 2 := by have := two_mul_tri r; nlinarith
      rw [jacobiTerm_negSucc]
      dsimp only [a, b]; rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hle) _) _
  have hdvd1 : (X : R⟦X⟧) ^ (n + 1) ∣
      qPochhammer (X : R⟦X⟧) X N *
        (∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1)) *
          (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ i)) -
        ∑ k ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1), jacobiTerm a b k := by
    have hsub : Finset.Icc (-(n + 1 : ℤ)) (n + 1) ⊆ Finset.Icc (-(N : ℤ)) N :=
      Finset.Icc_subset_Icc (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    rw [hprod_eq, ← Finset.sum_sdiff hsub, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine dvd_add (Finset.dvd_sum fun k hk ↦
      dvd_mul_of_dvd_right (hjac_dvd k (Finset.mem_sdiff.mp hk).2) _) (Finset.dvd_sum fun k hk ↦ ?_)
    rw [← sub_one_mul]
    set j : ℕ := (N + k).toNat
    have hk' := Finset.mem_Icc.mp hk
    have hj_le : j ≤ 2 * N := by dsimp only [j, N]; omega
    have hnj : n + 1 ≤ j := by dsimp only [j, N]; omega
    have hnj' : n + 1 ≤ 2 * N - j := by dsimp only [j, N]; omega
    have hdvd_X := (pow_dvd_pow (X : R⟦X⟧) (Nat.le_succ (n + 1))).trans
      (dvd_unit_mul_qPochhammer_mul_qBinom_sub_one' (X : R⟦X⟧)
        (by dsimp only [N]; omega) hnj hnj' hj_le)
    have hcc : ∀ m : ℕ, constantCoeff (qPochhammer (X : R⟦X⟧) X m) = 1 := fun m ↦ by
      rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp
    have hw_unit : IsUnit (qPochhammer (X : R⟦X⟧) X j * qPochhammer (X : R⟦X⟧) X (2 * N - j)) := by
      rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
    obtain ⟨v, hv⟩ := hw_unit.exists_right_inv
    have hdvd_diff : X ^ (n + 1) ∣ qPochhammer (X : R⟦X⟧) X N * qBinom X (2 * N) j - 1 := by
      have h1 := dvd_mul_of_dvd_left hdvd_X v
      rwa [mul_right_comm, hv, one_mul] at h1
    exact dvd_mul_of_dvd_left hdvd_diff _
  have hterm_shift : ∀ k : ℤ, C (z : R) * jacobiTerm a b k =
      (((k + 2).negOnePow : R) * (((z : Rˣ) ^ (k + 1) : Rˣ) : R)) •
        (X : R⟦X⟧) ^ triZ (k + 1) := fun k ↦ by
    rw [smul_eq_C_mul, Int.coe_negOnePow]
    cases k with
    | ofNat r =>
      simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast]
      dsimp only [a, b]
      rw [mul_pow, neg_pow (C (z : R)), neg_pow (C ((z⁻¹ : Rˣ) : R)), ← map_pow, ← map_pow]
      have hz : (z : R) * (z : R) ^ (r * (r + 1) / 2) * ((z⁻¹ : Rˣ) : R) ^ (r * (r - 1) / 2) =
          (((z : Rˣ) ^ ((r : ℤ) + 1) : Rˣ) : R) := by
        rw [← pow_succ', ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
        have h1 := two_mul_tri r; have h2 := two_mul_tri_pred r
        congr 2
        rcases r with _ | r
        · simp
        · rw [Nat.add_sub_cancel] at h2 ⊢
          have hdiff : (r + 1) * (r + 1 + 1) = (r + 1) * r + 2 * (r + 1) := by ring
          omega
      have hexp : r * (r + 1) / 2 = triZ ((r : ℤ) + 1) := by
        have h1 := two_mul_tri r; have h2 := two_mul_natCast_triZ ((r : ℤ) + 1)
        have h3 : ((r : ℤ) + 1) * (((r : ℤ) + 1) - 1) = ((r * (r + 1) : ℕ) : ℤ) := by
          push_cast; ring
        omega
      calc C (z : R) * ((-1 : R⟦X⟧) ^ (r * (r + 1) / 2) * C ((z : R) ^ (r * (r + 1) / 2)) *
            X ^ (r * (r + 1) / 2) *
            ((-1 : R⟦X⟧) ^ (r * (r - 1) / 2) * C (((z⁻¹ : Rˣ) : R) ^ (r * (r - 1) / 2))))
          = ((-1 : R⟦X⟧) ^ (r * (r + 1) / 2) * (-1 : R⟦X⟧) ^ (r * (r - 1) / 2)) *
              (C (z : R) * C ((z : R) ^ (r * (r + 1) / 2)) *
                C (((z⁻¹ : Rˣ) : R) ^ (r * (r - 1) / 2))) *
              X ^ (r * (r + 1) / 2) := by ring
        _ = (-1 : R⟦X⟧) ^ r * C (((z : Rˣ) ^ ((r : ℤ) + 1) : Rˣ) : R) *
              X ^ triZ ((r : ℤ) + 1) := by
            rw [neg_one_pow_tri_add_tri_pred, ← map_mul, ← map_mul, hz, hexp]
        _ = C ((-1 : R) ^ ((r : ℤ) + 2).natAbs * (((z : Rˣ) ^ ((r : ℤ) + 1) : Rˣ) : R)) *
              X ^ triZ ((r : ℤ) + 1) := by
            rw [show ((r : ℤ) + 2) = ((r + 2 : ℕ) : ℤ) from rfl, Int.natAbs_natCast,
              map_mul, map_pow, map_neg, map_one,
              show r + 2 = r + 2 * 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    | negSucc r =>
      simp only [jacobiTerm_negSucc]
      dsimp only [a, b]
      rw [mul_pow, neg_pow (C (z : R)), neg_pow (C ((z⁻¹ : Rˣ) : R)), ← map_pow, ← map_pow]
      have hz : (z : R) * (z : R) ^ (r * (r + 1) / 2) *
            ((z⁻¹ : Rˣ) : R) ^ ((r + 1) * (r + 2) / 2) =
          (((z : Rˣ) ^ (Int.negSucc r + 1) : Rˣ) : R) := by
        rw [← pow_succ', ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
        have h1 := two_mul_tri r; have h2 := two_mul_tri (r + 1)
        have hdiff : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
        congr 2; rw [Int.negSucc_eq]; omega
      have hexp : r * (r + 1) / 2 = triZ (Int.negSucc r + 1) := by
        have h1 := two_mul_tri r; have h2 := two_mul_natCast_triZ (Int.negSucc r + 1)
        have h3 : (Int.negSucc r + 1) * (Int.negSucc r + 1 - 1) = ((r * (r + 1) : ℕ) : ℤ) := by
          rw [Int.negSucc_eq]; push_cast; ring
        omega
      have hneg1 : (-1 : R) ^ (Int.negSucc r + 2).natAbs = (-1 : R) ^ (r + 1) := by
        rcases r with _ | r'
        · simp
        · rw [show (Int.negSucc (r' + 1) + 2).natAbs = r' by omega,
            show r' + 1 + 1 = r' + 2 by omega, pow_add, neg_one_sq, mul_one]
      calc C (z : R) * ((-1 : R⟦X⟧) ^ (r * (r + 1) / 2) * C ((z : R) ^ (r * (r + 1) / 2)) *
            X ^ (r * (r + 1) / 2) *
            ((-1 : R⟦X⟧) ^ ((r + 1) * (r + 2) / 2) *
              C (((z⁻¹ : Rˣ) : R) ^ ((r + 1) * (r + 2) / 2))))
          = ((-1 : R⟦X⟧) ^ (r * (r + 1) / 2) * (-1 : R⟦X⟧) ^ ((r + 1) * (r + 2) / 2)) *
              (C (z : R) * C ((z : R) ^ (r * (r + 1) / 2)) *
                C (((z⁻¹ : Rˣ) : R) ^ ((r + 1) * (r + 2) / 2))) *
              X ^ (r * (r + 1) / 2) := by ring
        _ = (-1 : R⟦X⟧) ^ (r + 1) * C (((z : Rˣ) ^ (Int.negSucc r + 1) : Rˣ) : R) *
              X ^ triZ (Int.negSucc r + 1) := by
            rw [neg_one_pow_tri_add_tri_succ, ← map_mul, ← map_mul, hz, hexp]
        _ = C ((-1 : R) ^ (Int.negSucc r + 2).natAbs *
              (((z : Rˣ) ^ (Int.negSucc r + 1) : Rˣ) : R)) *
              X ^ triZ (Int.negSucc r + 1) := by
            rw [map_mul, hneg1, map_pow, map_neg, map_one]
  have hprod_rewrite : C (z : R) * (qPochhammer (X : R⟦X⟧) X N *
      (∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1)) *
        (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ i))) =
      (C (z : R) - 1) * (∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range (N - 1), (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1))) := by
    rw [Finset.prod_mul_distrib, qPochhammer_self_eq_prod_range,
      ← Finset.mul_prod_erase (Finset.range N)
        (fun i ↦ 1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ i)
        (Finset.mem_range.mpr (Nat.zero_lt_succ (2 * n + 1))),
      pow_zero, mul_one, Finset.erase_eq,
      show Finset.range N \ {0} = Finset.Ico 1 N by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
        omega]
    have hshift : (∏ i ∈ Finset.Ico 1 N, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ i)) =
        ∏ i ∈ Finset.range (N - 1), (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1)) := by
      refine Finset.prod_nbij' (· - 1) (· + 1)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega)
        (fun i _ ↦ by omega)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi; congr 3; omega)
    have hcz : C (z : R) * (1 - C ((z⁻¹ : Rˣ) : R)) = C (z : R) - 1 := by
      rw [mul_sub, mul_one, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [hshift]
    calc C (z : R) * ((∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1))) *
          ((∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1))) *
            ((1 - C ((z⁻¹ : Rˣ) : R)) *
              ∏ i ∈ Finset.range (N - 1), (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1)))))
        = (C (z : R) * (1 - C ((z⁻¹ : Rˣ) : R))) *
            (∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1))) *
            (∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1))) *
            (∏ i ∈ Finset.range (N - 1), (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1))) := by
          ring
      _ = _ := by rw [hcz]
  have hdvd_fin : (X : R⟦X⟧) ^ (n + 1) ∣
      (C (z : R) - 1) * (∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range (N - 1), (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1))) -
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n + 2),
        (((m + 1).negOnePow : R) * (((z : Rˣ) ^ m : Rˣ) : R)) • (X : R⟦X⟧) ^ triZ m := by
    have hsum_shift : C (z : R) * (∑ k ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1), jacobiTerm a b k) =
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n + 2),
          (((m + 1).negOnePow : R) * (((z : Rˣ) ^ m : Rˣ) : R)) • (X : R⟦X⟧) ^ triZ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (· + 1) (· - 1)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun k _ ↦ by omega)
        (fun m _ ↦ by omega)
        (fun k _ ↦ by rw [add_assoc k 1 1, one_add_one_eq_two]; exact hterm_shift k)
    rw [← hprod_rewrite, ← hsum_shift, ← mul_sub]
    exact dvd_mul_of_dvd_right hdvd1 _
  have hdvd_inf : (X : R⟦X⟧) ^ (n + 1) ∣
      (C (z : R) - 1) * pentagonalSeries R *
        (∏' i : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1))) *
        (∏' i : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1))) -
      (C (z : R) - 1) * (∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range (N - 1), (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1))) := by
    have hdvd_c : ∀ w : R, ∀ M : ℕ, ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : R⟦X⟧) ^ (d + 1) ∣ (1 - C w * (X : R⟦X⟧) ^ (i + 1)) - 1 := fun w _ d ↦
      ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _)⟩
    have h0 := X_pow_dvd_tprod_sub_prod_range
      (by simpa only [map_one, one_mul] using hdvd_c 1 N) n N fun i hi ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))
    rw [WithPiTopology.tprod_one_sub_X_pow] at h0
    have h1 := X_pow_dvd_tprod_sub_prod_range (hdvd_c (z : R) N) n N fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _)
    have h2 := X_pow_dvd_tprod_sub_prod_range (hdvd_c ((z⁻¹ : Rˣ) : R) (N - 1)) n (N - 1)
      fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _)
    set P0 := pentagonalSeries R
    set P1 := ∏' i : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1))
    set P2 := ∏' i : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1))
    set Q0 := ∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1))
    set Q1 := ∏ i ∈ Finset.range N, (1 - C (z : R) * (X : R⟦X⟧) ^ (i + 1))
    set Q2 := ∏ i ∈ Finset.range (N - 1), (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1))
    rw [show (C (z : R) - 1) * P0 * P1 * P2 - (C (z : R) - 1) * Q0 * Q1 * Q2 =
      (C (z : R) - 1) * ((P0 - Q0) * (P1 * P2) + Q0 * ((P1 - Q1) * P2 + Q1 * (P2 - Q2))) by ring]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left h0 _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)) _)) _
  have hdvd_tot := dvd_add hdvd_inf hdvd_fin
  rw [sub_add_sub_cancel] at hdvd_tot
  rw [coeff_eq_of_X_pow_dvd_sub hdvd_tot, map_sum]
  symm
  refine (coeff_tsum_smul_X_pow cM triZ n (n + 2 : ℤ) (fun m hm ↦ ?_) hfM_sum).trans
    (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hm ↦ ?_).symm
  · rw [Finset.mem_Icc] at hm
    have h2 := two_mul_natCast_triZ m
    zify; rcases not_and_or.mp hm with hlt | hgt <;> nlinarith
  · rw [Finset.mem_Icc] at hm
    have h2 := two_mul_natCast_triZ m
    have hgt : n < triZ m := by zify; rcases not_and_or.mp hm with hlt | hgt <;> nlinarith
    simp [smul_eq_C_mul, hgt.ne]

private lemma quintuple_aux_B {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (z : Rˣ) :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        (∏' n : ℕ, (1 - C ((z : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∑' n : ℤ, ((n.negOnePow : R) * (((z : Rˣ) ^ (2 * n) : Rˣ) : R)) •
        (X : R⟦X⟧) ^ (n.natAbs ^ 2) := by
  have hjtp := jacobi_triple_product (a := -C ((z : R) ^ 2) * (X : R⟦X⟧))
    (b := -C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧)) (by simp) (by simp)
  have hab : (-C ((z : R) ^ 2) * (X : R⟦X⟧)) * (-C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧)) =
      X ^ 2 := by
    calc (-C ((z : R) ^ 2) * (X : R⟦X⟧)) * (-C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧))
        = (C ((z : R) ^ 2) * C (((z⁻¹ : Rˣ) : R) ^ 2)) * X ^ 2 := by ring
      _ = X ^ 2 := by
          rw [← map_mul, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            one_pow, map_one, one_mul]
  rw [hab] at hjtp
  have h1 : (∏' n : ℕ, (1 + (-C ((z : R) ^ 2) * (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2) ^ n)) =
      ∏' n : ℕ, (1 - C ((z : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1)) :=
    tprod_congr fun n ↦ by
      calc 1 + (-C ((z : R) ^ 2) * (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2) ^ n
          = 1 - C ((z : R) ^ 2) * (X * (X ^ 2) ^ n) := by ring
        _ = 1 - C ((z : R) ^ 2) * X ^ (2 * n + 1) := by rw [← pow_mul, ← pow_succ']
  have h2 : (∏' n : ℕ, (1 + (-C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2) ^ n)) =
      ∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1)) :=
    tprod_congr fun n ↦ by
      calc 1 + (-C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2) ^ n
          = 1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * (X * (X ^ 2) ^ n) := by ring
        _ = 1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * X ^ (2 * n + 1) := by rw [← pow_mul, ← pow_succ']
  have h0 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 2) ^ (n + 1))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    rw [expand_pentagonalSeries_eq_tprod]; exact tprod_congr fun n ↦ by rw [← pow_mul]
  rw [h0, h1, h2] at hjtp
  rw [hjtp]; refine tsum_congr fun k ↦ ?_
  rw [smul_eq_C_mul]
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, Int.natAbs_natCast]
    rw [mul_pow, mul_pow, neg_pow (C ((z : R) ^ 2)), neg_pow (C (((z⁻¹ : Rˣ) : R) ^ 2)),
      ← map_pow, ← map_pow]
    have hz : ((z : R) ^ 2) ^ (m * (m + 1) / 2) * (((z⁻¹ : Rˣ) : R) ^ 2) ^ (m * (m - 1) / 2) =
        (((z : Rˣ) ^ (2 * (m : ℤ)) : Rˣ) : R) := by
      rw [← pow_mul, ← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
      have h1 := two_mul_tri m; have h2 := two_mul_tri_pred m
      congr 2
      rcases m with _ | m
      · simp
      · rw [Nat.add_sub_cancel] at h2 ⊢; push_cast [h1, h2]; ring
    have hexp : m * (m + 1) / 2 + m * (m - 1) / 2 = m ^ 2 := by
      rw [tri_add_tri_pred, sq]
    calc (-1 : R⟦X⟧) ^ (m * (m + 1) / 2) * C (((z : R) ^ 2) ^ (m * (m + 1) / 2)) *
          X ^ (m * (m + 1) / 2) *
          ((-1 : R⟦X⟧) ^ (m * (m - 1) / 2) * C ((((z⁻¹ : Rˣ) : R) ^ 2) ^ (m * (m - 1) / 2)) *
            X ^ (m * (m - 1) / 2))
        = ((-1 : R⟦X⟧) ^ (m * (m + 1) / 2) * (-1 : R⟦X⟧) ^ (m * (m - 1) / 2)) *
            (C (((z : R) ^ 2) ^ (m * (m + 1) / 2)) *
              C ((((z⁻¹ : Rˣ) : R) ^ 2) ^ (m * (m - 1) / 2))) *
            (X ^ (m * (m + 1) / 2) * X ^ (m * (m - 1) / 2)) := by ring
      _ = (-1 : R⟦X⟧) ^ m * C (((z : Rˣ) ^ (2 * (m : ℤ)) : Rˣ) : R) * X ^ (m ^ 2) := by
          rw [neg_one_pow_tri_add_tri_pred, ← map_mul, hz, ← pow_add, hexp]
      _ = C (((((m : ℤ).negOnePow : ℤ) : R) * (((z : Rˣ) ^ (2 * (m : ℤ)) : Rˣ) : R))) *
            X ^ (m ^ 2) := by
          rw [Int.coe_negOnePow (R := R), Int.natAbs_natCast, map_mul, map_pow, map_neg, map_one]
  | negSucc m =>
    simp only [jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one]
    rw [mul_pow, mul_pow, neg_pow (C ((z : R) ^ 2)), neg_pow (C (((z⁻¹ : Rˣ) : R) ^ 2)),
      ← map_pow, ← map_pow]
    have hz : ((z : R) ^ 2) ^ (m * (m + 1) / 2) *
          (((z⁻¹ : Rˣ) : R) ^ 2) ^ ((m + 1) * (m + 2) / 2) =
        (((z : Rˣ) ^ (2 * Int.negSucc m) : Rˣ) : R) := by
      rw [← pow_mul, ← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
      have h1 := two_mul_tri m; have h2 := two_mul_tri (m + 1)
      have hdiff : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      congr 2; rw [Int.negSucc_eq]; omega
    have hexp : m * (m + 1) / 2 + (m + 1) * (m + 2) / 2 = (m + 1) ^ 2 := by
      rw [tri_add_tri_succ, sq]
    calc (-1 : R⟦X⟧) ^ (m * (m + 1) / 2) * C (((z : R) ^ 2) ^ (m * (m + 1) / 2)) *
          X ^ (m * (m + 1) / 2) *
          ((-1 : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
            C ((((z⁻¹ : Rˣ) : R) ^ 2) ^ ((m + 1) * (m + 2) / 2)) *
            X ^ ((m + 1) * (m + 2) / 2))
        = ((-1 : R⟦X⟧) ^ (m * (m + 1) / 2) * (-1 : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2)) *
            (C (((z : R) ^ 2) ^ (m * (m + 1) / 2)) *
              C ((((z⁻¹ : Rˣ) : R) ^ 2) ^ ((m + 1) * (m + 2) / 2))) *
            (X ^ (m * (m + 1) / 2) * X ^ ((m + 1) * (m + 2) / 2)) := by ring
      _ = (-1 : R⟦X⟧) ^ (m + 1) * C (((z : Rˣ) ^ (2 * Int.negSucc m) : Rˣ) : R) *
            X ^ ((m + 1) ^ 2) := by
          rw [neg_one_pow_tri_add_tri_succ, ← map_mul, hz, ← pow_add, hexp]
      _ = C (((((Int.negSucc m).negOnePow : ℤ) : R) *
            (((z : Rˣ) ^ (2 * Int.negSucc m) : Rˣ) : R))) * X ^ ((m + 1) ^ 2) := by
          rw [Int.coe_negOnePow (R := R), Int.natAbs_negSucc, Nat.succ_eq_add_one,
            map_mul, map_pow, map_neg, map_one]

private lemma coeff_monomial_mul_monomial {R : Type*} [CommRing R] (a b : R) (e₁ e₂ d : ℕ) :
    coeff d ((a • (X : R⟦X⟧) ^ e₁) * (b • (X : R⟦X⟧) ^ e₂)) =
      if e₁ + e₂ = d then a * b else 0 := by
  have hmul : (a • (X : R⟦X⟧) ^ e₁) * (b • (X : R⟦X⟧) ^ e₂) = C (a * b) * X ^ (e₁ + e₂) := by
    calc (a • (X : R⟦X⟧) ^ e₁) * (b • (X : R⟦X⟧) ^ e₂)
        = C a * X ^ e₁ * (C b * X ^ e₂) := by rw [smul_eq_C_mul, smul_eq_C_mul]
      _ = (C a * C b) * (X ^ e₁ * X ^ e₂) := by ring
      _ = C (a * b) * X ^ (e₁ + e₂) := by rw [← map_mul, pow_add]
  rw [hmul, coeff_C_mul_X_pow]
  by_cases h : e₁ + e₂ = d
  · rw [show d = e₁ + e₂ from h.symm]
  · simp [h, Ne.symm h]

/-- **Watson's quintuple product identity** in `R⟦X⟧` under `PowerSeries.WithPiTopology` over
any commutative ring `R` equipped with a Hausdorff topology and any unit `z : Rˣ`. -/
theorem quintuple_product {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (z : Rˣ) :
    (C (z : R) - 1) * pentagonalSeries R *
        (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((z : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∑' k : ℤ, ((((z⁻¹ : Rˣ) ^ (3 * k - 1) : Rˣ) : R) - (((z : Rˣ) ^ (3 * k) : Rˣ) : R)) •
        (X : R⟦X⟧) ^ (pentagonal k) := by
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  have hL : ((C (z : R) - 1) * pentagonalSeries R *
      (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1)))) * E2 =
      (∑' m : ℤ, (((m + 1).negOnePow : R) * (((z : Rˣ) ^ m : Rˣ) : R)) •
        (X : R⟦X⟧) ^ triZ m) *
      (∑' n : ℤ, ((n.negOnePow : R) * (((z : Rˣ) ^ (2 * n) : Rˣ) : R)) •
        (X : R⟦X⟧) ^ (n.natAbs ^ 2)) := by
    rw [← quintuple_aux_A z, ← quintuple_aux_B z]; ring
  rw [hL]
  ext d
  set cA : ℤ → R := fun m ↦ ((m + 1).negOnePow : R) * (((z : Rˣ) ^ m : Rˣ) : R)
  set cB : ℤ → R := fun n ↦ (n.negOnePow : R) * (((z : Rˣ) ^ (2 * n) : Rˣ) : R)
  set cR1 : ℤ → R := fun k ↦ (((z⁻¹ : Rˣ) ^ (3 * k - 1) : Rˣ) : R)
  set cR2 : ℤ → R := fun k ↦ (((z : Rˣ) ^ (3 * k) : Rˣ) : R)
  set cP : ℤ → R := fun r ↦ (r.negOnePow : R)
  set fA : ℤ → R⟦X⟧ := fun m ↦ cA m • (X : R⟦X⟧) ^ triZ m
  set fB : ℤ → R⟦X⟧ := fun n ↦ cB n • (X : R⟦X⟧) ^ (n.natAbs ^ 2)
  set fR1 : ℤ → R⟦X⟧ := fun k ↦ cR1 k • (X : R⟦X⟧) ^ (pentagonal k)
  set fR2 : ℤ → R⟦X⟧ := fun k ↦ cR2 k • (X : R⟦X⟧) ^ (pentagonal k)
  set fP : ℤ → R⟦X⟧ := fun r ↦ cP r • (X : R⟦X⟧) ^ (2 * pentagonal r)
  have hfA_sum : Summable fA := summable_smul_X_pow cA triZ 1 natAbs_le_triZ_add_one
  have hfB_sum : Summable fB := summable_smul_X_pow cB (fun n ↦ n.natAbs ^ 2) 0
    fun n ↦ by nlinarith [Int.natAbs_sq n]
  have hfR_sum : Summable fun k : ℤ ↦ (cR1 k - cR2 k) • (X : R⟦X⟧) ^ (pentagonal k) :=
    summable_smul_X_pow (fun k ↦ cR1 k - cR2 k) pentagonal 0 natAbs_le_pentagonal
  have hE2_tsum : E2 = ∑' r : ℤ, fP r := by
    have h1 := congrArg (expand 2 (NeZero.ne 2))
      ((WithPiTopology.hasSum_pentagonalSeries R).tsum_eq.symm)
    rw [expand_tsum (WithPiTopology.hasSum_pentagonalSeries R).summable 2 (NeZero.ne 2)] at h1
    dsimp only [E2]; rw [h1]; refine tsum_congr fun r ↦ ?_
    simp [fP, cP, smul_eq_C_mul, expand_X, ← pow_mul, mul_comm 2]
  have hfP_sum : Summable fP := summable_smul_X_pow cP (fun r ↦ 2 * pentagonal r) 0
    fun r ↦ by have := natAbs_le_pentagonal r; omega
  set B : ℤ := d + 2
  have hcA : ∀ e : ℕ, e ≤ d → coeff e (∑' m : ℤ, fA m) =
      ∑ m ∈ Finset.Icc (-B) B, coeff e (fA m) := fun e hed ↦
    coeff_tsum_smul_X_pow cA triZ e B (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; have := natAbs_le_triZ_add_one m
      dsimp only [B] at hm; omega) hfA_sum
  have hcB : ∀ e : ℕ, e ≤ d → coeff e (∑' n : ℤ, fB n) =
      ∑ n ∈ Finset.Icc (-B) B, coeff e (fB n) := fun e hed ↦
    coeff_tsum_smul_X_pow cB (fun n ↦ n.natAbs ^ 2) e B (fun n hm ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      by_contra hle; push Not at hle
      have hle' : (n : ℤ) ^ 2 ≤ e := by zify at hle; rw [← sq_abs]; exact hle
      dsimp only [B] at hm; rcases hm with hm | hm <;> nlinarith) hfB_sum
  have hcR : ∀ e : ℕ, e ≤ d → coeff e (∑' k : ℤ, (fR1 k - fR2 k)) =
      ∑ k ∈ Finset.Icc (-B) B, coeff e (fR1 k - fR2 k) := fun e hed ↦ by
    have hrw : (fun k : ℤ ↦ (cR1 k - cR2 k) • (X : R⟦X⟧) ^ (pentagonal k)) =
        fun k : ℤ ↦ fR1 k - fR2 k := funext fun k ↦ sub_smul (cR1 k) (cR2 k) _
    have h := coeff_tsum_smul_X_pow (fun k ↦ cR1 k - cR2 k) pentagonal e B (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; have := natAbs_le_pentagonal k; dsimp only [B] at hk; omega)
      hfR_sum
    rw [hrw] at h
    exact h.trans (Finset.sum_congr rfl fun k _ ↦ by rw [sub_smul])
  have hcP : ∀ e : ℕ, e ≤ d → coeff e (∑' r : ℤ, fP r) =
      ∑ r ∈ Finset.Icc (-(2 * B + 2)) (2 * B + 3), coeff e (fP r) := fun e hed ↦
    coeff_tsum_smul_X_pow cP (fun r ↦ 2 * pentagonal r) e (2 * B + 2) (fun r hr ↦ by
      rw [Finset.mem_Icc] at hr; have := natAbs_le_pentagonal r; dsimp only [B] at hr; omega)
      hfP_sum |>.trans (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
        fun r _ hr ↦ by
          rw [Finset.mem_Icc] at hr; have := natAbs_le_pentagonal r; dsimp only [B] at hr
          have hgt : e < 2 * pentagonal r := by omega
          simp [smul_eq_C_mul, hgt.ne])
  have hLHS_sum : coeff d ((∑' m : ℤ, fA m) * (∑' n : ℤ, fB n)) =
      ∑ m ∈ Finset.Icc (-B) B, ∑ n ∈ Finset.Icc (-B) B, coeff d (fA m * fB n) := by
    rw [coeff_mul]
    have hcongr : ∑ p ∈ Finset.antidiagonal d,
        coeff p.1 (∑' m : ℤ, fA m) * coeff p.2 (∑' n : ℤ, fB n) =
        ∑ p ∈ Finset.antidiagonal d,
          (∑ m ∈ Finset.Icc (-B) B, coeff p.1 (fA m)) *
          (∑ n ∈ Finset.Icc (-B) B, coeff p.2 (fB n)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [hcA p.1 (by omega), hcB p.2 (by omega)]
    rw [hcongr]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← coeff_mul]
  have hRHS_sum : coeff d ((∑' k : ℤ, (cR1 k - cR2 k) • (X : R⟦X⟧) ^ (pentagonal k)) * E2) =
      ∑ k ∈ Finset.Icc (-B) B,
        ∑ r ∈ Finset.Icc (-(2 * B + 2)) (2 * B + 3), coeff d ((fR1 k - fR2 k) * fP r) := by
    have hrw : (∑' k : ℤ, (cR1 k - cR2 k) • (X : R⟦X⟧) ^ (pentagonal k)) =
        ∑' k : ℤ, (fR1 k - fR2 k) := by
      refine tsum_congr fun k ↦ ?_
      simp [fR1, fR2, sub_smul]
    rw [hrw, hE2_tsum, coeff_mul]
    have hcongr : ∑ p ∈ Finset.antidiagonal d,
        coeff p.1 (∑' k : ℤ, (fR1 k - fR2 k)) * coeff p.2 (∑' r : ℤ, fP r) =
        ∑ p ∈ Finset.antidiagonal d,
          (∑ k ∈ Finset.Icc (-B) B, coeff p.1 (fR1 k - fR2 k)) *
          (∑ r ∈ Finset.Icc (-(2 * B + 2)) (2 * B + 3), coeff p.2 (fP r)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [hcR p.1 (by omega), hcP p.2 (by omega)]
    rw [hcongr]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← coeff_mul]
  rw [hLHS_sum, hRHS_sum]
  have hvan_AB : ∀ m n : ℤ, (m ∉ Finset.Icc (-B) B ∨ n ∉ Finset.Icc (-B) B) →
      coeff d (fA m * fB n) = 0 := by
    intro m n hmn
    have hgt : d < triZ m + n.natAbs ^ 2 := by
      rcases hmn with hm | hn
      · rw [Finset.mem_Icc] at hm
        have := natAbs_le_triZ_add_one m; dsimp only [B] at hm; omega
      · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        by_contra hle; push Not at hle
        have hle' : (triZ m : ℤ) + n ^ 2 ≤ d := by zify at hle; rw [← sq_abs]; exact hle
        dsimp only [B] at hn; rcases hn with hn | hn <;> nlinarith
    simp only [fA, fB]
    rw [coeff_monomial_mul_monomial, ite_eq_right]
    intro heq; omega
  have hbox_swap : (∑ m ∈ Finset.Icc (-B) B, ∑ n ∈ Finset.Icc (-B) B, coeff d (fA m * fB n)) =
      ∑ j ∈ Finset.Icc (-(3 * B)) (3 * B + 2),
        ∑ n ∈ Finset.Icc (-B) B, coeff d (fA (j - 2 * n) * fB n) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    set T := Finset.Icc (-(3 * B)) (3 * B + 2) ×ˢ Finset.Icc (-B) B
    set φ : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1 - 2 * q.2, q.2)
    have hinj : Set.InjOn φ (T : Set (ℤ × ℤ)) := fun q₁ _ q₂ _ h ↦ by
      simp only [φ, Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
    have hsub : Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B ⊆ T.image φ := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, T, φ]
      exact ⟨(p.1 + 2 * p.2, p.2), ⟨⟨by omega, by omega⟩, hp.2⟩, by ext <;> simp⟩
    rw [Finset.sum_subset hsub (fun p _ hp ↦ by
      simp only [Finset.mem_product] at hp
      exact hvan_AB p.1 p.2 (not_and_or.mp hp)), Finset.sum_image hinj]
  rw [hbox_swap]
  have hsplit_mod3 : ∀ g : ℤ → R,
      (∑ j ∈ Finset.Icc (-(3 * B)) (3 * B + 2), g j) =
      (∑ k ∈ Finset.Icc (-B) B, g (3 * k)) +
      (∑ k ∈ Finset.Icc (-B) B, g (1 - 3 * k)) +
      (∑ k ∈ Finset.Icc (-B) B, g (3 * k + 2)) := by
    intro g
    set s0 := (Finset.Icc (-B) B).image (fun k : ℤ ↦ 3 * k)
    set s1 := (Finset.Icc (-B) B).image (fun k : ℤ ↦ 1 - 3 * k)
    set s2 := (Finset.Icc (-B) B).image (fun k : ℤ ↦ 3 * k + 2)
    have hunion : Finset.Icc (-(3 * B)) (3 * B + 2) = s0 ∪ s1 ∪ s2 := by
      ext j; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, s0, s1, s2]
      constructor
      · intro hj
        have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · left; left; exact ⟨j / 3, ⟨by omega, by omega⟩, by omega⟩
        · left; right; exact ⟨(1 - j) / 3, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨(j - 2) / 3, ⟨by omega, by omega⟩, by omega⟩
      · rintro ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> omega
    have hd01 : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      simp only [Finset.mem_image, s0, s1] at h0 h1
      obtain ⟨a, _, rfl⟩ := h0; obtain ⟨b, _, hb⟩ := h1; omega
    have hd012 : Disjoint (s0 ∪ s1) s2 := by
      rw [Finset.disjoint_left]; intro x h01 h2
      simp only [Finset.mem_union, Finset.mem_image, s0, s1, s2] at h01 h2
      rcases h01 with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;> obtain ⟨b, _, hb⟩ := h2 <;> omega
    rw [hunion, Finset.sum_union hd012, Finset.sum_union hd01,
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      Finset.sum_image (fun x _ y _ h ↦ by omega)]
  rw [hsplit_mod3]
  set S := Finset.Icc (-(2 * B + 2)) (2 * B + 3)
  have hwiden_bij : ∀ c : ℤ, ∀ φ ψ : ℤ → ℤ,
      (∀ n, ψ (φ n) = n) → (∀ r, φ (ψ r) = r) →
      (∀ n ∈ Finset.Icc (-B) B, φ n ∈ S) →
      (∑ n ∈ Finset.Icc (-B) B, coeff d (fA (c - 2 * n) * fB n)) =
      ∑ r ∈ S, coeff d (fA (c - 2 * ψ r) * fB (ψ r)) := by
    intro c φ ψ h1 h2 hmap
    have hinj : Set.InjOn ψ (S : Set ℤ) := fun r₁ _ r₂ _ h ↦ by
      have := congrArg φ h; rwa [h2, h2] at this
    have hsub : Finset.Icc (-B) B ⊆ S.image ψ := fun n hn ↦
      Finset.mem_image.mpr ⟨φ n, hmap n hn, h1 n⟩
    rw [Finset.sum_subset hsub (fun n _ hn ↦ hvan_AB (c - 2 * n) n (Or.inr hn)),
      Finset.sum_image hinj]
  have hkill2 : (∑ k ∈ Finset.Icc (-B) B,
      ∑ n ∈ Finset.Icc (-B) B, coeff d (fA (3 * k + 2 - 2 * n) * fB n)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hwiden_bij (3 * k + 2) (· - k) (· + k) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)]
    refine Finset.sum_involution (fun r _ ↦ 1 - r) (fun r _ ↦ ?_) (fun r _ h ↦ by omega)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega) (fun r _ ↦ by omega)
    dsimp only [fA, fB, cA, cB]
    rw [coeff_monomial_mul_monomial, coeff_monomial_mul_monomial]
    have hexp : triZ (3 * k + 2 - 2 * (1 - r + k)) + (1 - r + k).natAbs ^ 2 =
        triZ (3 * k + 2 - 2 * (r + k)) + (r + k).natAbs ^ 2 := by
      have h1 := two_mul_natCast_triZ (3 * k + 2 - 2 * (1 - r + k))
      have h2 := two_mul_natCast_triZ (3 * k + 2 - 2 * (r + k))
      zify; rw [sq_abs, sq_abs]; linarith
    rw [hexp]; split_ifs
    · have hz : (((z : Rˣ) ^ (3 * k + 2 - 2 * (1 - r + k)) : Rˣ) : R) *
          (((z : Rˣ) ^ (2 * (1 - r + k)) : Rˣ) : R) =
          (((z : Rˣ) ^ (3 * k + 2 - 2 * (r + k)) : Rˣ) : R) *
          (((z : Rˣ) ^ (2 * (r + k)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2; ring
      have hsign : (((3 * k + 2 - 2 * (1 - r + k) + 1).negOnePow : R) *
          ((1 - r + k).negOnePow : R)) =
          -(((3 * k + 2 - 2 * (r + k) + 1).negOnePow : R) * ((r + k).negOnePow : R)) := by
        rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_neg, ← Units.val_mul, ← Units.val_mul,
          ← Int.negOnePow_add, ← Int.negOnePow_add]
        have hmul : ((3 * k + 2 - 2 * (1 - r + k) + 1 + (1 - r + k)).negOnePow *
            (3 * k + 2 - 2 * (r + k) + 1 + (r + k)).negOnePow : ℤˣ) = -1 := by
          rw [← Int.negOnePow_add,
            show (3 * k + 2 - 2 * (1 - r + k) + 1 + (1 - r + k)) +
              (3 * k + 2 - 2 * (r + k) + 1 + (r + k)) = 2 * (2 * k + 2) + 1 by ring,
            Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one, one_mul]
        rcases Int.units_eq_one_or ((3 * k + 2 - 2 * (r + k) + 1 + (r + k)).negOnePow) with hv | hv
        · rw [hv, mul_one] at hmul; rw [hmul, hv]; simp
        · rw [hv, mul_neg_one, neg_inj] at hmul; rw [hmul, hv]; simp
      have hre : ∀ s₁ z₁ s₂ z₂ s₃ z₃ s₄ z₄ : R,
          (s₁ * z₁) * (s₂ * z₂) + (s₃ * z₃) * (s₄ * z₄) =
            (s₁ * s₂) * (z₁ * z₂) + (s₃ * s₄) * (z₃ * z₄) := fun _ _ _ _ _ _ _ _ ↦ by ring
      rw [hre, hsign, hz, neg_mul, add_neg_cancel]
    · simp
  have hmatch0 : (∑ k ∈ Finset.Icc (-B) B,
      ∑ n ∈ Finset.Icc (-B) B, coeff d (fA (3 * k - 2 * n) * fB n)) =
      ∑ k ∈ Finset.Icc (-B) B, ∑ r ∈ S, coeff d ((-fR2 k) * fP r) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hwiden_bij (3 * k) (fun n ↦ k - n) (fun r ↦ k - r) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [fA, fB, fR2, fP, cA, cB, cR2, cP]
    rw [neg_mul, map_neg, coeff_monomial_mul_monomial, coeff_monomial_mul_monomial]
    have hexp : triZ (3 * k - 2 * (k - r)) + (k - r).natAbs ^ 2 =
        pentagonal k + 2 * pentagonal r := by
      have h1 := two_mul_natCast_triZ (3 * k - 2 * (k - r))
      have h2 := two_mul_natCast_pentagonal k
      have h3 := two_mul_natCast_pentagonal r
      zify; rw [sq_abs]; linarith
    rw [hexp]; split_ifs
    · have hz : (((z : Rˣ) ^ (3 * k - 2 * (k - r)) : Rˣ) : R) *
          (((z : Rˣ) ^ (2 * (k - r)) : Rˣ) : R) =
          (((z : Rˣ) ^ (3 * k) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have hsign : (((3 * k - 2 * (k - r) + 1).negOnePow : R) * ((k - r).negOnePow : R)) =
          -((r.negOnePow : R)) := by
        rw [← Int.cast_mul, ← Int.cast_neg, ← Units.val_mul, ← Int.negOnePow_add]
        have heq : 3 * k - 2 * (k - r) + 1 + (k - r) = r + (2 * k + 1) := by ring
        rw [heq, Int.negOnePow_add, show (2 * k + 1 : ℤ) = 2 * k + 1 from rfl,
          Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one, one_mul, Units.val_mul,
          Units.val_neg, Units.val_one, mul_neg_one, Int.cast_neg]
      have hre : ∀ a b c d : R, (a * b) * (c * d) = (a * c) * (b * d) := fun _ _ _ _ ↦ by ring
      rw [hre, hsign, hz, neg_mul, mul_comm]
    · simp
  have hmatch1 : (∑ k ∈ Finset.Icc (-B) B,
      ∑ n ∈ Finset.Icc (-B) B, coeff d (fA (1 - 3 * k - 2 * n) * fB n)) =
      ∑ k ∈ Finset.Icc (-B) B, ∑ r ∈ S, coeff d (fR1 k * fP r) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hwiden_bij (1 - 3 * k) (· + k) (· - k) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [fA, fB, fR1, fP, cA, cB, cR1, cP]
    rw [coeff_monomial_mul_monomial, coeff_monomial_mul_monomial]
    have hexp : triZ (1 - 3 * k - 2 * (r - k)) + (r - k).natAbs ^ 2 =
        pentagonal k + 2 * pentagonal r := by
      have h1 := two_mul_natCast_triZ (1 - 3 * k - 2 * (r - k))
      have h2 := two_mul_natCast_pentagonal k
      have h3 := two_mul_natCast_pentagonal r
      zify; rw [sq_abs]; linarith
    rw [hexp]; split_ifs
    · have hz : (((z : Rˣ) ^ (1 - 3 * k - 2 * (r - k)) : Rˣ) : R) *
          (((z : Rˣ) ^ (2 * (r - k)) : Rˣ) : R) =
          (((z⁻¹ : Rˣ) ^ (3 * k - 1) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add, inv_zpow, ← zpow_neg]
        congr 2; ring
      have hsign : (((1 - 3 * k - 2 * (r - k) + 1).negOnePow : R) * ((r - k).negOnePow : R)) =
          (r.negOnePow : R) := by
        rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
        have heq : 1 - 3 * k - 2 * (r - k) + 1 + (r - k) = (-r : ℤ) + 2 * (1 - k) := by ring
        rw [heq, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, Int.negOnePow_neg]
      rw [mul_mul_mul_comm, hz, hsign, mul_comm]
    · simp
  rw [hmatch0, hmatch1, hkill2, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← map_add, add_comm, ← add_mul, ← sub_eq_add_neg]

private lemma C_eps_mul_tprod {K : Type*} [CommRing K] [TopologicalSpace K] [T2Space K]
    (eps : K) (g h : ℕ → K⟦X⟧)
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1)
    (hh : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ h i - 1)
    (heq : ∀ i, C eps * g i = C eps * h i) :
    C eps * (∏' i : ℕ, g i) = C eps * (∏' i : ℕ, h i) := by
  ext d
  choose Bg hBg using hg
  choose Bh hBh using hh
  let N := max (Bg d) (Bh d)
  have h1 := X_pow_dvd_tprod_sub_prod_range (fun k ↦ ⟨Bg k, hBg k⟩) d N
    fun i hi ↦ hBg d i (le_trans (le_max_left _ _) hi)
  have h2 := X_pow_dvd_tprod_sub_prod_range (fun k ↦ ⟨Bh k, hBh k⟩) d N
    fun i hi ↦ hBh d i (le_trans (le_max_right _ _) hi)
  have h1' : X ^ (d + 1) ∣ C eps * (∏' i : ℕ, g i) - C eps * (∏ i ∈ Finset.range N, g i) := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right h1 _
  have h2' : X ^ (d + 1) ∣ C eps * (∏' i : ℕ, h i) - C eps * (∏ i ∈ Finset.range N, h i) := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right h2 _
  rw [coeff_eq_of_X_pow_dvd_sub h1', coeff_eq_of_X_pow_dvd_sub h2']
  congr 1
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih, mul_assoc,
      mul_comm (∏ i ∈ Finset.range m, h i), ← mul_assoc, heq m, mul_assoc, mul_comm (h m)]

private lemma C_eps_mul_tprod_one_sub {K : Type*} [CommRing K] [TopologicalSpace K] [T2Space K]
    (eps : K) (c : ℕ) (hc : c ≠ 0) (b : ℕ) (u v : K) (huv : eps * u = eps * v) :
    C eps * (∏' n : ℕ, (1 - C u * (X : K⟦X⟧) ^ (c * n + b))) =
      C eps * (∏' n : ℕ, (1 - C v * (X : K⟦X⟧) ^ (c * n + b))) := by
  have hdvd : ∀ w : K, ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : K⟦X⟧) ^ (d + 1) ∣ (1 - C w * (X : K⟦X⟧) ^ (c * i + b)) - 1 := fun w d ↦
    ⟨d + 1, fun i hi ↦ by
      have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : K⟦X⟧) (by omega)) _)⟩
  exact C_eps_mul_tprod eps _ _ (hdvd u) (hdvd v) fun n ↦ by
    rw [mul_sub, mul_one, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, huv]

section QuintupleOneDefs
variable (R : Type*) [CommRing R]

/-- Series $Q_1(X) = \sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$ arising from the
differential specialization $z = 1 + \varepsilon$ of Watson's quintuple product identity. -/
@[expose] noncomputable def quintupleOneSeries : R⟦X⟧ :=
  mk fun n ↦
    let s := Nat.sqrt (24 * n + 1)
    let k : ℤ := if s % 6 = 5 then (((s + 1) / 6 : ℕ) : ℤ) else -(((s - 1) / 6 : ℕ) : ℤ)
    if pentagonal k = n then 1 - 6 * (k : R) else 0

/-- Defining coefficient formula for `PaperLib.PowerSeries.quintupleOneSeries`. -/
lemma quintupleOneSeries_def :
    quintupleOneSeries R = mk fun n ↦
      let s := Nat.sqrt (24 * n + 1)
      let k : ℤ := if s % 6 = 5 then (((s + 1) / 6 : ℕ) : ℤ) else -(((s - 1) / 6 : ℕ) : ℤ)
      if pentagonal k = n then 1 - 6 * (k : R) else 0 := rfl

/-- Coefficient extraction for `PaperLib.PowerSeries.quintupleOneSeries`. -/
lemma coeff_quintupleOneSeries (n : ℕ) :
    coeff n (quintupleOneSeries R) =
      let s := Nat.sqrt (24 * n + 1)
      let k : ℤ := if s % 6 = 5 then (((s + 1) / 6 : ℕ) : ℤ) else -(((s - 1) / 6 : ℕ) : ℤ)
      if pentagonal k = n then 1 - 6 * (k : R) else 0 := coeff_mk n _

/-- Coefficient of `quintupleOneSeries R` at `pentagonal k` for `k : ℤ`. -/
@[simp, grind =] lemma coeff_quintupleOneSeries_pentagonal (k : ℤ) :
    coeff (pentagonal k) (quintupleOneSeries R) = 1 - 6 * (k : R) := by
  rw [coeff_quintupleOneSeries]; dsimp only; rw [triZ_recover_pent]; simp

/-- Constant coefficient of `quintupleOneSeries R`. -/
@[simp, grind =] lemma constantCoeff_quintupleOneSeries :
    constantCoeff (quintupleOneSeries R) = 1 := by
  have h0 : pentagonal 0 = 0 := by have := two_mul_natCast_pentagonal 0; omega
  simpa [h0] using coeff_quintupleOneSeries_pentagonal R 0

/-- Vanishing of coefficients of `quintupleOneSeries R` outside `Set.range pentagonal`. -/
lemma coeff_quintupleOneSeries_eq_zero {n : ℕ} (hn : n ∉ Set.range pentagonal) :
    coeff n (quintupleOneSeries R) = 0 := by
  rw [coeff_quintupleOneSeries]; dsimp only
  split_ifs with _ h2 h2
  · exact absurd ⟨_, h2⟩ hn
  · rfl
  · exact absurd ⟨_, h2⟩ hn
  · rfl

/-- Bilateral series expansion of `quintupleOneSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_quintupleOneSeries [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (1 - 6 * (k : R)) • (X : R⟦X⟧) ^ pentagonal k)
      (quintupleOneSeries R) := by
  simpa [smul_eq_C_mul] using hasSum_of_injective_coeff
    (f := quintupleOneSeries R) pentagonal_injective
    fun n hn ↦ coeff_quintupleOneSeries_eq_zero R hn

/-- Bilateral `tsum` representation of `quintupleOneSeries R` in `PowerSeries.WithPiTopology`. -/
theorem quintupleOneSeries_eq_tsum [TopologicalSpace R] [T2Space R] :
    quintupleOneSeries R = ∑' k : ℤ, (1 - 6 * (k : R)) • (X : R⟦X⟧) ^ pentagonal k :=
  (hasSum_quintupleOneSeries R).tsum_eq.symm

/-- `quintupleOneSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_quintupleOneSeries : IsUnit (quintupleOneSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_quintupleOneSeries]; exact isUnit_one

end QuintupleOneDefs

/-- Ring homomorphisms preserve `PaperLib.PowerSeries.quintupleOneSeries`. -/
lemma map_quintupleOneSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (quintupleOneSeries R) = quintupleOneSeries S := by
  ext n; rw [coeff_map, coeff_quintupleOneSeries, coeff_quintupleOneSeries]; dsimp only
  split_ifs <;> simp [map_sub, map_mul, map_ofNat, map_intCast]

private lemma dual_add_eps_mul (a₁ b₁ a₂ b₂ : ℤ) :
    (TrivSqZeroExt.inl a₁ + TrivSqZeroExt.inl b₁ * (DualNumber.eps : DualNumber ℤ)) *
      (TrivSqZeroExt.inl a₂ + TrivSqZeroExt.inl b₂ * DualNumber.eps) =
      TrivSqZeroExt.inl (a₁ * a₂) +
        TrivSqZeroExt.inl (a₁ * b₂ + b₁ * a₂) * DualNumber.eps := by
  apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.fst_eps,
      DualNumber.snd_eps, zsmul_eq_mul, op_smul_eq_mul, Int.cast_id, smul_zero, add_zero,
      zero_add] <;>
    ring

private lemma dual_one_add_eps_pow (a : ℤ) (m : ℕ) :
    (1 + TrivSqZeroExt.inl a * (DualNumber.eps : DualNumber ℤ)) ^ m =
      1 + TrivSqZeroExt.inl (m * a) * DualNumber.eps := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← TrivSqZeroExt.inl_one, dual_add_eps_mul]
    congr 1; congr 2; push_cast; ring

private lemma dual_eps_sq : (DualNumber.eps : DualNumber ℤ) ^ 2 = 0 := by
  rw [sq, DualNumber.eps_mul_eps]

private lemma snd_coeff_eps_mul_map (n : ℕ) (f : ℤ⟦X⟧) :
    TrivSqZeroExt.snd (coeff n (C (DualNumber.eps : DualNumber ℤ) *
      map (TrivSqZeroExt.inlHom ℤ ℤ) f)) = coeff n f := by
  rw [coeff_C_mul, coeff_map, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
    TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl]
  simp

private lemma quintupleOneSeries_mul_expand_two_sq_int :
    quintupleOneSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 =
      pentagonalSeries ℤ ^ 5 := by
  let D := DualNumber ℤ
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  let eps : D := DualNumber.eps
  have huv : (1 + eps) * (1 - eps) = 1 := by
    rw [← sq_sub_sq, one_pow, dual_eps_sq, sub_zero]
  let z : Dˣ := ⟨1 + eps, 1 - eps, huv, mul_comm (1 + eps) (1 - eps) ▸ huv⟩
  have hz_val : (z : D) = 1 + eps := rfl
  have hz_inv : ((z⁻¹ : Dˣ) : D) = 1 - eps := rfl
  have hz_zpow : ∀ m : ℤ, (((z : Dˣ) ^ m : Dˣ) : D) = 1 + TrivSqZeroExt.inl m * eps := fun m ↦ by
    cases m with
    | ofNat n => simpa [z] using dual_one_add_eps_pow 1 n
    | negSucc n =>
      rw [Int.negSucc_eq, ← Nat.cast_succ, ← neg_one_mul ((n + 1 : ℕ) : ℤ), zpow_mul, zpow_neg_one,
        zpow_natCast, Units.val_pow_eq_pow_val, hz_inv, sub_eq_add_neg,
        show -(eps : D) = TrivSqZeroExt.inl (-1) * eps by
          rw [TrivSqZeroExt.inl_neg, TrivSqZeroExt.inl_one, neg_one_mul]]
      simpa [Int.negSucc_eq] using dual_one_add_eps_pow (-1) (n + 1)
  have hqtp := quintuple_product z
  have hRHS : (∑' k : ℤ, ((((z⁻¹ : Dˣ) ^ (3 * k - 1) : Dˣ) : D) -
      (((z : Dˣ) ^ (3 * k) : Dˣ) : D)) • (X : D⟦X⟧) ^ pentagonal k) =
      C eps * quintupleOneSeries D := by
    rw [quintupleOneSeries_eq_tsum, ← (hasSum_quintupleOneSeries D).summable.tsum_mul_left (C eps)]
    refine tsum_congr fun k ↦ ?_
    have hz1 : (((z⁻¹ : Dˣ) ^ (3 * k - 1) : Dˣ) : D) = 1 + TrivSqZeroExt.inl (1 - 3 * k) * eps := by
      rw [inv_zpow, ← zpow_neg, show -(3 * k - 1) = 1 - 3 * k by ring]; exact hz_zpow (1 - 3 * k)
    have hz2 : (((z : Dˣ) ^ (3 * k) : Dˣ) : D) = 1 + TrivSqZeroExt.inl (3 * k) * eps :=
      hz_zpow (3 * k)
    rw [hz1, hz2, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← TrivSqZeroExt.inl_sub,
      show (1 - 3 * k) - 3 * k = 1 - 6 * k by ring]
    have hinl : (1 - 6 * (k : D)) = TrivSqZeroExt.inl (1 - 6 * k) := by
      rw [← TrivSqZeroExt.inl_one, show (6 : D) = TrivSqZeroExt.inl 6 from rfl,
        show (k : D) = TrivSqZeroExt.inl k from rfl, ← TrivSqZeroExt.inl_mul,
        ← TrivSqZeroExt.inl_sub]
    rw [hinl, mul_comm]
  have hLHS : (C (z : D) - 1) * pentagonalSeries D *
      (∏' n : ℕ, (1 - C (z : D) * (X : D⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z⁻¹ : Dˣ) : D) * (X : D⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - C (((z⁻¹ : Dˣ) : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))) =
      C eps * pentagonalSeries D ^ 3 * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) ^ 2 := by
    have hcz : C (z : D) - 1 = C eps := by rw [hz_val, map_add, map_one, add_sub_cancel_left]
    have heps_p0 : eps * (1 + eps) = eps := by
      rw [mul_add, mul_one, ← sq, dual_eps_sq, add_zero]
    have heps_m0 : eps * (1 - eps) = eps := by
      rw [mul_sub, mul_one, ← sq, dual_eps_sq, sub_zero]
    have heps_p : eps * (1 + eps) = eps * 1 := heps_p0.trans (mul_one eps).symm
    have heps_m : eps * (1 - eps) = eps * 1 := heps_m0.trans (mul_one eps).symm
    have heps_p2 : eps * (1 + eps) ^ 2 = eps * 1 := by
      rw [sq, ← mul_assoc, heps_p0, heps_p]
    have heps_m2 : eps * (1 - eps) ^ 2 = eps * 1 := by
      rw [sq, ← mul_assoc, heps_m0, heps_m]
    have hp1 : C eps * (∏' n : ℕ, (1 - C (z : D) * (X : D⟦X⟧) ^ (n + 1))) =
        C eps * pentagonalSeries D := by
      simpa only [one_mul, map_one, WithPiTopology.tprod_one_sub_X_pow] using
        C_eps_mul_tprod_one_sub eps 1 one_ne_zero 1 (z : D) 1 (hz_val ▸ heps_p)
    have hp2 : C eps * (∏' n : ℕ, (1 - C ((z⁻¹ : Dˣ) : D) * (X : D⟦X⟧) ^ (n + 1))) =
        C eps * pentagonalSeries D := by
      simpa only [one_mul, map_one, WithPiTopology.tprod_one_sub_X_pow] using
        C_eps_mul_tprod_one_sub eps 1 one_ne_zero 1 ((z⁻¹ : Dˣ) : D) 1 (hz_inv ▸ heps_m)
    have hp3 : C eps * (∏' n : ℕ, (1 - C ((z : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))) =
        C eps * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) := by
      simpa only [map_one, one_mul] using
        C_eps_mul_tprod_one_sub eps 2 (NeZero.ne 2) 1 ((z : D) ^ 2) 1 (hz_val ▸ heps_p2)
    have hp4 : C eps * (∏' n : ℕ, (1 - C (((z⁻¹ : Dˣ) : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))) =
        C eps * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) := by
      simpa only [map_one, one_mul] using
        C_eps_mul_tprod_one_sub eps 2 (NeZero.ne 2) 1 (((z⁻¹ : Dˣ) : D) ^ 2) 1 (hz_inv ▸ heps_m2)
    set P0 := pentagonalSeries D
    set P1 := ∏' n : ℕ, (1 - C (z : D) * (X : D⟦X⟧) ^ (n + 1))
    set P2 := ∏' n : ℕ, (1 - C ((z⁻¹ : Dˣ) : D) * (X : D⟦X⟧) ^ (n + 1))
    set P3 := ∏' n : ℕ, (1 - C ((z : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))
    set P4 := ∏' n : ℕ, (1 - C (((z⁻¹ : Dˣ) : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))
    set Q := ∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))
    calc (C (z : D) - 1) * P0 * P1 * P2 * P3 * P4
        = P0 * (C eps * P1) * P2 * P3 * P4 := by rw [hcz]; ring
      _ = P0 ^ 2 * (C eps * P2) * P3 * P4 := by rw [hp1]; ring
      _ = P0 ^ 3 * (C eps * P3) * P4 := by rw [hp2]; ring
      _ = P0 ^ 3 * Q * (C eps * P4) := by rw [hp3]; ring
      _ = C eps * P0 ^ 3 * Q ^ 2 := by rw [hp4]; ring
  rw [hLHS, hRHS] at hqtp
  have hmul := congrArg (· * expand 2 (NeZero.ne 2) (pentagonalSeries D) ^ 2) hqtp
  have hL2 : (C eps * pentagonalSeries D ^ 3 * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) ^ 2) *
      expand 2 (NeZero.ne 2) (pentagonalSeries D) ^ 2 = C eps * pentagonalSeries D ^ 5 := by
    calc (C eps * pentagonalSeries D ^ 3 * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) ^ 2) *
          expand 2 (NeZero.ne 2) (pentagonalSeries D) ^ 2
        = C eps * pentagonalSeries D ^ 3 *
            ((∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) *
              expand 2 (NeZero.ne 2) (pentagonalSeries D)) ^ 2 := by ring
      _ = C eps * pentagonalSeries D ^ 5 := by
          rw [tprod_one_sub_odd_mul_expand_two]; ring
  rw [hL2] at hmul
  ext n
  let φ : ℤ →+* D := TrivSqZeroExt.inlHom ℤ ℤ
  have hn := congrArg (fun f : D⟦X⟧ ↦ TrivSqZeroExt.snd (coeff n f)) hmul
  have hmapP : pentagonalSeries D = map φ (pentagonalSeries ℤ) :=
    (map_pentagonalSeries φ).symm
  have hmapQ : quintupleOneSeries D = map φ (quintupleOneSeries ℤ) :=
    (map_quintupleOneSeries φ).symm
  rw [mul_assoc (C eps), hmapP, hmapQ, ← map_expand, ← map_pow (map φ) _ 2,
    ← map_mul, ← map_pow (map φ) _ 5, snd_coeff_eps_mul_map,
    snd_coeff_eps_mul_map] at hn
  exact hn.symm

/-- Differential specialization of Watson's quintuple product identity at $z = 1$:
$Q_1(X) (X^2; X^2)_\infty^2 = (X; X)_\infty^5$ over any commutative ring `R`. -/
theorem quintupleOneSeries_mul_expand_two_sq (R : Type*) [CommRing R] :
    quintupleOneSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      pentagonalSeries R ^ 5 := by
  have h := congrArg (map (Int.castRingHom R)) quintupleOneSeries_mul_expand_two_sq_int
  simpa only [map_mul, map_pow, map_expand, map_quintupleOneSeries,
    map_pentagonalSeries] using h

end PaperLib.PowerSeries
