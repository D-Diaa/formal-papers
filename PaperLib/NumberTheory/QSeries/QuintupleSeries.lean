module

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Watson's Quintuple Product Identity, Euler's Fifth Power Identity, and Congruences

This module develops Watson's quintuple product identity, Euler's pentagonal fifth-power identity,
auxiliary theta-pentagonal product identities, and prime-power Freshman's Dream congruences for
`PowerSeries.pentagonalSeries`:

1. **Quintic theta series** (`PowerSeries.quinticThetaSeries`):
   the formal power series $\sum_{m \in \mathbb{Z}} (6m + 1) X^{m(3m+1)/2} =
   \sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$ over any commutative ring `R`, with full
   coefficient, `HasSum`/`tsum`, base-change, and unit APIs.
2. **Watson's quintuple product identity and Euler's fifth-power identity**:
   proved algebraically over `LaurentPolynomial ℤ` via finite $q$-binomial cutoffs and
   `PowerSeries.jacobi_triple_product`, yielding `PowerSeries.quintuple_tprod_eq_tsum` for any
   unit `u : Rˣ` and `PowerSeries.pentagonalSeries_pow_five_eq_expand_two_sq_mul_quinticThetaSeries`
   over any commutative ring `R`.
3. **Signed pentagonal and theta identities**:
   `PowerSeries.signedPentagonalSeries_mul_pentagonalSeries_mul_expand_four`,
   `PowerSeries.pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two`, and
   `PowerSeries.expand_two_pentagonalSeries_sq_eq_expand_two_phi_mul_expand_four`.
4. **Prime-power Freshman's Dream congruences**:
   `PowerSeries.expand_pentagonalSeries_pow_prime_mod`,
   `PowerSeries.map_intCastRingHom_zmod_pow_prime_of_eq`,
   `PowerSeries.expand_pentagonalSeries_pow_prime_pow_mod`, and
   `PowerSeries.expand_pentagonalSeries_pow_prime_pow_mul_mod`.
5. **Low-degree coefficient evaluations**:
   `PowerSeries.quinticThetaSeries_low_coeffs`.

## Main declarations

* `PowerSeries.quinticThetaSeries`, `PowerSeries.quinticThetaSeries_def`,
  `PowerSeries.coeff_quinticThetaSeries`, `PowerSeries.coeff_quinticThetaSeries_pentagonal`,
  `PowerSeries.coeff_quinticThetaSeries_pentagonal_neg`,
  `PowerSeries.constantCoeff_quinticThetaSeries`, `PowerSeries.coeff_quinticThetaSeries_eq_zero`,
  `PowerSeries.map_quinticThetaSeries`, `PowerSeries.hasSum_quinticThetaSeries`,
  `PowerSeries.quinticThetaSeries_eq_tsum`, `PowerSeries.isUnit_quinticThetaSeries`.
* `PowerSeries.quintuple_tprod_eq_tsum`,
  `PowerSeries.pentagonalSeries_pow_five_eq_expand_two_sq_mul_quinticThetaSeries`.
* `PowerSeries.signedPentagonalSeries_mul_pentagonalSeries_mul_expand_four`,
  `PowerSeries.pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two`,
  `PowerSeries.expand_two_pentagonalSeries_sq_eq_expand_two_phi_mul_expand_four`.
* `PowerSeries.expand_pentagonalSeries_pow_prime_mod`,
  `PowerSeries.map_intCastRingHom_zmod_pow_prime_of_eq`,
  `PowerSeries.expand_pentagonalSeries_pow_prime_pow_mod`,
  `PowerSeries.expand_pentagonalSeries_pow_prime_pow_mul_mod`.
* `PowerSeries.quinticThetaSeries_low_coeffs`.
-/

public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma tri_add_tri_succ (m : ℕ) :
    m * (m + 1) / 2 + (m + 1) * (m + 2) / 2 = (m + 1) * (m + 1) := by
  have h1 := two_mul_tri m; have h2 := two_mul_tri (m + 1)
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_; rw [Nat.mul_add, h1, h2]; ring

private lemma tri_succ_sub_tri (m : ℕ) :
    (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) - ((m * (m + 1) / 2 : ℕ) : ℤ) = m + 1 := by
  have h1 := congrArg ((↑) : ℕ → ℤ) (two_mul_tri m)
  have h2 := congrArg ((↑) : ℕ → ℤ) (two_mul_tri (m + 1))
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  refine Int.eq_of_mul_eq_mul_left (a := 2) (by norm_num) ?_
  rw [mul_sub, show m + 2 = m + 1 + 1 by rfl, h2, h1]
  push_cast; ring

private lemma two_mul_half_pred_int (j : ℤ) : 2 * (j * (j - 1) / 2) = j * (j - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp j.even_mul_pred_self)

private lemma two_mul_toNat_half_pred_int (j : ℤ) :
    2 * ((j * (j - 1) / 2).toNat : ℤ) = j * (j - 1) := by
  have h0 : 0 ≤ j * (j - 1) := by
    rcases le_or_gt j 0 with hj | hj
    · exact mul_nonneg_of_nonpos_of_nonpos hj (by omega)
    · exact mul_nonneg hj.le (by omega)
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by norm_num)), two_mul_half_pred_int]

private lemma half_pred_add_sq_eq {a b : ℤ} {n : ℕ}
    (h : a * (a - 1) + 2 * b ^ 2 = 2 * (n : ℤ)) :
    (a * (a - 1) / 2).toNat + b.natAbs ^ 2 = n := by
  have h2a := two_mul_toNat_half_pred_int a
  have hsq : |b| ^ 2 = b ^ 2 := sq_abs b
  zify; linarith

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 : coeff n (f - g) = 0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h0; exact h0

private lemma dvd_mul_congr {A : Type*} [CommRing A] {m a₁ a₂ b₁ b₂ : A}
    (ha : m ∣ a₁ - a₂) (hb : m ∣ b₁ - b₂) : m ∣ a₁ * b₁ - a₂ * b₂ := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private lemma dvd_sub_of_dvd_sub_left {A : Type*} [CommRing A] {m s a b : A}
    (ha : m ∣ s - a) (hb : m ∣ s - b) : m ∣ b - a := by
  rw [show b - a = (s - a) - (s - b) by ring]; exact dvd_sub ha hb

private lemma hasSum_of_injective_coeff {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {f : R⟦X⟧} {e : ι → ℕ} (he : Function.Injective e)
    (h0 : ∀ n, n ∉ Set.range e → coeff n f = 0) :
    HasSum (fun k ↦ C (coeff (e k) f) * (X : R⟦X⟧) ^ e k) f := by
  change HasSum ((fun n ↦ C (coeff n f) * (X : R⟦X⟧) ^ n) ∘ e) f
  rw [he.hasSum_iff fun n hn ↦ by simp [h0 n hn]]
  simpa [monomial_eq_C_mul_X_pow] using f.hasSum_of_monomials_self

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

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

private lemma X_pow_dvd_tprod_one_sub_C_mul_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (a : R) (e : ℕ → ℕ) (he : ∀ i, i ≤ e i) (d N : ℕ) (hN : d + 1 ≤ N) :
    (X : R⟦X⟧) ^ (d + 1) ∣
      (∏' i : ℕ, (1 - C a * (X : R⟦X⟧) ^ e i)) -
        ∏ i ∈ Finset.range N, (1 - C a * (X : R⟦X⟧) ^ e i) :=
  X_pow_dvd_tprod_sub_prod_range
    (fun m ↦ ⟨m + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right
        (pow_dvd_pow (X : R⟦X⟧) (hi.trans (he i))) _)⟩)
    d N fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right
        (pow_dvd_pow (X : R⟦X⟧) ((hN.trans hi).trans (he i))) _)

private lemma X_pow_dvd_pentagonalSeries_sub_qPochhammer {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (d M : ℕ) (hM : d + 1 ≤ M) :
    (X : R⟦X⟧) ^ (d + 1) ∣ pentagonalSeries R - qPochhammer (X : R⟦X⟧) X M := by
  rw [← WithPiTopology.tprod_one_sub_X_pow R, qPochhammer_self_eq_prod_range]
  have h := X_pow_dvd_tprod_one_sub_C_mul_X_pow (1 : R) (fun i ↦ i + 1)
    (fun i ↦ Nat.le_succ i) d M hM
  simpa only [map_one, one_mul] using h

private lemma X_pow_dvd_expand_two_sub_prod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (d N : ℕ) (hN : d + 1 ≤ N) :
    (X : R⟦X⟧) ^ (d + 1) ∣
      expand 2 (NeZero.ne 2) (pentagonalSeries R) -
        ∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) := by
  rw [expand_pentagonalSeries_eq_tprod (NeZero.ne 2)]
  have h := X_pow_dvd_tprod_one_sub_C_mul_X_pow (1 : R) (fun i ↦ 2 * (i + 1))
    (fun i ↦ by omega) d N hN
  simpa only [map_one, one_mul] using h

private lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) :
    expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  rw [expand_mul]

private lemma expand_congr_arg {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) (f : R⟦X⟧) : expand a ha f = expand b hb f := by
  subst hab; rfl

private lemma pentagonal_le_self_abs (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h2 := two_mul_natCast_pentagonal k
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : (1 : ℤ) ≤ k.natAbs :=
      Int.ofNat_le.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
    have hsq : (k.natAbs : ℤ) * (3 * k.natAbs - 1) ≤ k * (3 * k - 1) := by
      rcases le_or_gt 0 k with h | h
      · rw [Int.natAbs_of_nonneg h]
      · rw [Int.ofNat_natAbs_of_nonpos h.le]; nlinarith
    exact Int.ofNat_le.mp (by nlinarith)

/-! ### Part 1: Quintic Theta Series -/

section QuinticTheta
variable (R : Type*) [CommRing R]

/-- Quintic theta series $\sum_{m \in \mathbb{Z}} (6m + 1) X^{m(3m+1)/2} =
\sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$ in `R⟦X⟧`. -/
noncomputable def quinticThetaSeries : R⟦X⟧ :=
  mk fun n ↦
    let s := Nat.sqrt (24 * n + 1)
    if s * s = 24 * n + 1 then if s % 6 = 1 then (s : R) else -(s : R) else 0

/-- Defining coefficient formula for `PowerSeries.quinticThetaSeries`. -/
lemma quinticThetaSeries_def :
    quinticThetaSeries R = mk fun n ↦
      let s := Nat.sqrt (24 * n + 1)
      if s * s = 24 * n + 1 then if s % 6 = 1 then (s : R) else -(s : R) else 0 := by rfl

/-- Coefficient extraction for `PowerSeries.quinticThetaSeries`. -/
lemma coeff_quinticThetaSeries (n : ℕ) :
    coeff n (quinticThetaSeries R) =
      let s := Nat.sqrt (24 * n + 1)
      if s * s = 24 * n + 1 then if s % 6 = 1 then (s : R) else -(s : R) else 0 := by
  exact coeff_mk n _

private lemma twentyFour_mul_pentagonal_add_one (k : ℤ) :
    ((24 * pentagonal k + 1 : ℕ) : ℤ) = (6 * k - 1) ^ 2 := by
  have h := two_mul_natCast_pentagonal k; push_cast; linear_combination 12 * h

/-- Coefficient of `quinticThetaSeries R` at `pentagonal k = k * (3 * k - 1) / 2`. -/
@[simp, grind =] lemma coeff_quinticThetaSeries_pentagonal (k : ℤ) :
    coeff (pentagonal k) (quinticThetaSeries R) = (1 - 6 * k : R) := by
  rw [coeff_quinticThetaSeries]; dsimp only
  have hsqz := twentyFour_mul_pentagonal_add_one k
  by_cases hk : 0 < k
  · set m : ℕ := (6 * k - 1).toNat
    have hm : (m : ℤ) = 6 * k - 1 := Int.toNat_of_nonneg (by omega)
    have hmul : 24 * pentagonal k + 1 = m * m := Int.ofNat.inj (by
      calc ((24 * pentagonal k + 1 : ℕ) : ℤ) = (6 * k - 1) ^ 2 := hsqz
        _ = ((m * m : ℕ) : ℤ) := by push_cast; rw [hm, sq])
    have hsqrt : Nat.sqrt (24 * pentagonal k + 1) = m := by rw [hmul, Nat.sqrt_eq]
    have hmod : m % 6 ≠ 1 := by
      have hk' : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk.le).symm
      omega
    rw [hsqrt, ite_eq_left_iff.mpr fun hne ↦ absurd hmul.symm hne,
      ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hmod, ← Int.cast_natCast (R := R) m, hm,
      ← Int.cast_neg]
    push_cast; ring
  · set m : ℕ := (1 - 6 * k).toNat
    have hm : (m : ℤ) = 1 - 6 * k := Int.toNat_of_nonneg (by omega)
    have hmul : 24 * pentagonal k + 1 = m * m := Int.ofNat.inj (by
      calc ((24 * pentagonal k + 1 : ℕ) : ℤ) = (6 * k - 1) ^ 2 := hsqz
        _ = (1 - 6 * k) ^ 2 := by ring
        _ = ((m * m : ℕ) : ℤ) := by push_cast; rw [hm, sq])
    have hsqrt : Nat.sqrt (24 * pentagonal k + 1) = m := by rw [hmul, Nat.sqrt_eq]
    have hmod : m % 6 = 1 := by
      have hk' : -k = ((-k).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      omega
    rw [hsqrt, ite_eq_left_iff.mpr fun hne ↦ absurd hmul.symm hne,
      ite_eq_left_iff.mpr fun hne ↦ absurd hmod hne, ← Int.cast_natCast (R := R) m, hm]
    push_cast; ring

/-- Coefficient of `quinticThetaSeries R` at `pentagonal (-m) = m * (3 * m + 1) / 2`. -/
lemma coeff_quinticThetaSeries_pentagonal_neg (m : ℤ) :
    coeff (pentagonal (-m)) (quinticThetaSeries R) = (6 * m + 1 : R) := by
  rw [coeff_quinticThetaSeries_pentagonal]; push_cast; ring

/-- Constant coefficient of `quinticThetaSeries R`. -/
@[simp, grind =] lemma constantCoeff_quinticThetaSeries :
    constantCoeff (quinticThetaSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simpa [pentagonal_def] using coeff_quinticThetaSeries_pentagonal R 0

/-- Vanishing of non-pentagonal coefficients of `quinticThetaSeries R`. -/
lemma coeff_quinticThetaSeries_eq_zero {n : ℕ} (h : n ∉ Set.range pentagonal) :
    coeff n (quinticThetaSeries R) = 0 := by
  rw [coeff_quinticThetaSeries]; dsimp only
  by_cases hsq : Nat.sqrt (24 * n + 1) * Nat.sqrt (24 * n + 1) = 24 * n + 1
  · exfalso
    set s := Nat.sqrt (24 * n + 1)
    have h2 : s % 2 = 1 := by
      by_contra h0
      have hd2 : 2 ∣ s * s := (Nat.dvd_of_mod_eq_zero (by omega)).mul_right s
      rw [hsq] at hd2; omega
    have h3 : s % 3 ≠ 0 := fun h0 ↦ by
      have hd2 : 3 ∣ s * s := (Nat.dvd_of_mod_eq_zero h0).mul_right s
      rw [hsq] at hd2; omega
    have hmod6 : s % 6 = 1 ∨ s % 6 = 5 := by omega
    rcases hmod6 with hm1 | hm5
    · set m : ℕ := s / 6
      have hs : s = 6 * m + 1 := by omega
      have hp := two_mul_natCast_pentagonal_neg (m : ℤ)
      have hn : (n : ℤ) = pentagonal (-(m : ℤ)) := by
        have hsqz : ((s * s : ℕ) : ℤ) = 24 * (n : ℤ) + 1 := by exact_mod_cast hsq
        rw [hs] at hsqz; push_cast at hsqz; linarith
      exact h ⟨-(m : ℤ), by exact_mod_cast hn.symm⟩
    · set k : ℕ := s / 6 + 1
      have hs : (s : ℤ) = 6 * (k : ℤ) - 1 := by omega
      have hp := two_mul_natCast_pentagonal (k : ℤ)
      have hn : (n : ℤ) = pentagonal (k : ℤ) := by
        have hsqz : ((s * s : ℕ) : ℤ) = 24 * (n : ℤ) + 1 := by exact_mod_cast hsq
        rw [Nat.cast_mul, hs] at hsqz; linarith
      exact h ⟨(k : ℤ), by exact_mod_cast hn.symm⟩
  · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hsq

/-- Bilateral series expansion of `quinticThetaSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_quinticThetaSeries [TopologicalSpace R] :
    HasSum (fun m : ℤ ↦ (6 * m + 1 : R) • (X : R⟦X⟧) ^ pentagonal (-m))
      (quinticThetaSeries R) := by
  have h := hasSum_of_injective_coeff (f := quinticThetaSeries R)
    (pentagonal_injective.comp neg_injective) fun n hn ↦
      coeff_quinticThetaSeries_eq_zero R fun ⟨k, hk⟩ ↦ hn ⟨-k, by simpa using hk⟩
  convert h using 2 with m
  change (6 * m + 1 : R) • (X : R⟦X⟧) ^ pentagonal (-m) =
    C (coeff (pentagonal (-m)) (quinticThetaSeries R)) * (X : R⟦X⟧) ^ pentagonal (-m)
  rw [coeff_quinticThetaSeries_pentagonal_neg, smul_eq_C_mul]

/-- `tsum` representation of `quinticThetaSeries R` in `PowerSeries.WithPiTopology`. -/
theorem quinticThetaSeries_eq_tsum [TopologicalSpace R] [T2Space R] :
    quinticThetaSeries R =
      ∑' m : ℤ, (6 * m + 1 : R) • (X : R⟦X⟧) ^ pentagonal (-m) :=
  (hasSum_quinticThetaSeries R).tsum_eq.symm

/-- `quinticThetaSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_quinticThetaSeries : IsUnit (quinticThetaSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_quinticThetaSeries]; exact isUnit_one

end QuinticTheta

/-- Base-change compatibility for `PowerSeries.quinticThetaSeries`. -/
@[simp] theorem map_quinticThetaSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (quinticThetaSeries R) = quinticThetaSeries S := by
  ext n; rw [coeff_map, coeff_quinticThetaSeries, coeff_quinticThetaSeries]
  dsimp only; split_ifs <;> simp

/-! ### Part 2: Watson's Quintuple Product Identity and Euler's Fifth-Power Identity -/

section QuintupleProof

open LaurentPolynomial (T)

private abbrev LP := LaurentPolynomial ℤ

private lemma lp_coeff_zero (r : ℤ) : (0 : LP).coeff r = 0 := rfl

private lemma lp_coeff_sub (p q : LP) (r : ℤ) : (p - q).coeff r = p.coeff r - q.coeff r := rfl

private lemma lp_coeff_smul (a : ℤ) (p : LP) (r : ℤ) : (a • p).coeff r = a * p.coeff r := rfl

private lemma lp_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LP) (r : ℤ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ (n * n) = (-1 : ℤ) ^ n := by
  have h := congrArg (fun u : ℤˣ ↦ (u : ℤ)) (Int.negOnePow_mul_self (n : ℤ))
  rw [← Nat.cast_mul, Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast] at h
  exact h

private lemma neg_C_T_pow (k : ℤ) (v : ℕ) :
    (-C (T k) : LP⟦X⟧) ^ v = C (((-1 : ℤ) ^ v) • T (v * k)) := by
  rw [neg_pow, ← map_pow C, LaurentPolynomial.T_pow, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, map_mul, map_pow, map_neg, map_one]

private lemma neg_C_T_mul_X_pow (u : ℕ) (s : ℤ) :
    (-C (T s) * (X : LP⟦X⟧)) ^ u = C (((-1 : ℤ) ^ u) • T (u * s)) * X ^ u := by
  rw [mul_pow, neg_C_T_pow]

private lemma jacobiTerm_quintuple_A (j : ℤ) :
    jacobiTerm (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) (-j) =
      C ((j.negOnePow : ℤ) • T j) * (X : LP⟦X⟧) ^ (j * (j - 1) / 2).toNat := by
  cases j with
  | ofNat n =>
    rcases n with _ | m
    · simp
    · have hm : -(Int.ofNat (m + 1)) = Int.negSucc m := rfl
      rw [hm, jacobiTerm_negSucc, neg_C_T_mul_X_pow, neg_C_T_pow]
      have hexp : ((Int.ofNat (m + 1) * (Int.ofNat (m + 1) - 1)) / 2).toNat =
          m * (m + 1) / 2 := by
        have h2a := two_mul_toNat_half_pred_int (Int.ofNat (m + 1))
        have h2t := congrArg ((↑) : ℕ → ℤ) (two_mul_tri m)
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h2t
        refine (Nat.cast_inj (R := ℤ)).mp ?_
        simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at h2a ⊢
        linarith
      have hT : ((m * (m + 1) / 2 : ℕ) : ℤ) * (-1) + (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) * 1 =
          m + 1 := by linarith [tri_succ_sub_tri m]
      have hsign : (-1 : ℤ) ^ (m * (m + 1) / 2) * (-1 : ℤ) ^ ((m + 1) * (m + 2) / 2) =
          ((Int.ofNat (m + 1)).negOnePow : ℤ) := by
        rw [← pow_add, tri_add_tri_succ, neg_one_pow_mul_self, Int.ofNat_eq_natCast,
          ← Int.coe_negOnePow_natCast]
      rw [hexp, mul_right_comm _ (X ^ (m * (m + 1) / 2)), ← map_mul, smul_mul_smul_comm,
        ← LaurentPolynomial.T_add, hT, hsign, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
  | negSucc m =>
    have hm : -(Int.negSucc m) = ((m + 1 : ℕ) : ℤ) := by omega
    rw [hm, jacobiTerm_natCast, neg_C_T_mul_X_pow, neg_C_T_pow]
    have hexp : (Int.negSucc m * (Int.negSucc m - 1) / 2).toNat = (m + 1) * (m + 2) / 2 := by
      have h2a := two_mul_toNat_half_pred_int (Int.negSucc m)
      have h2t := congrArg ((↑) : ℕ → ℤ) (two_mul_tri (m + 1))
      rw [Nat.cast_mul, Nat.cast_ofNat, show m + 1 + 1 = m + 2 by rfl,
        Nat.cast_mul (m + 1), Nat.cast_add m 1, Nat.cast_add m 2, Nat.cast_one,
        Nat.cast_ofNat] at h2t
      refine (Nat.cast_inj (R := ℤ)).mp ?_
      rw [Int.negSucc_eq] at h2a ⊢
      linarith
    have hT : (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) * (-1) +
        (((m + 1) * (m + 1 - 1) / 2 : ℕ) : ℤ) * 1 = Int.negSucc m := by
      rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, Int.negSucc_eq]
      linarith [tri_succ_sub_tri m]
    have hsign : (-1 : ℤ) ^ ((m + 1) * (m + 2) / 2) * (-1 : ℤ) ^ ((m + 1) * (m + 1 - 1) / 2) =
        ((Int.negSucc m).negOnePow : ℤ) := by
      rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, ← pow_add, add_comm, tri_add_tri_succ,
        neg_one_pow_mul_self, ← Int.coe_negOnePow_natCast, ← Int.negOnePow_neg, Nat.cast_add,
        Nat.cast_one, ← Int.negSucc_eq]
    rw [hexp, mul_right_comm _ (X ^ ((m + 1) * (m + 2) / 2)), ← map_mul, smul_mul_smul_comm,
      ← LaurentPolynomial.T_add, hT, hsign]

private lemma jacobiTerm_quintuple_B (m : ℤ) :
    jacobiTerm (-C (T 2) * (X : LP⟦X⟧)) (-C (T (-2)) * X) m =
      C ((m.negOnePow : ℤ) • T (2 * m)) * (X : LP⟦X⟧) ^ (m.natAbs ^ 2) := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, neg_C_T_mul_X_pow, neg_C_T_mul_X_pow]
    have hpow : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
      rcases n with _ | r
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm (r + 1) r, add_comm]; exact tri_add_tri_succ r
    have hT : ((n * (n + 1) / 2 : ℕ) : ℤ) * 2 + ((n * (n - 1) / 2 : ℕ) : ℤ) * (-2) = 2 * n := by
      rcases n with _ | r
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm (r + 1) r, Nat.add_assoc r 1 1, Nat.cast_add,
          Nat.cast_one]
        linarith [tri_succ_sub_tri r]
    have hsign : (-1 : ℤ) ^ (n * (n + 1) / 2) * (-1 : ℤ) ^ (n * (n - 1) / 2) =
        ((n : ℤ).negOnePow : ℤ) := by
      rw [← pow_add, hpow, neg_one_pow_mul_self, ← Int.coe_negOnePow_natCast]
    rw [mul_mul_mul_comm, ← map_mul, smul_mul_smul_comm, ← LaurentPolynomial.T_add, hsign,
      ← pow_add (X : LP⟦X⟧), hpow, hT, Int.natAbs_natCast, sq]
  | negSucc n =>
    rw [jacobiTerm_negSucc, neg_C_T_mul_X_pow, neg_C_T_mul_X_pow]
    have hpow : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) * (n + 1) := tri_add_tri_succ n
    have hT : ((n * (n + 1) / 2 : ℕ) : ℤ) * 2 + (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) * (-2) =
        2 * Int.negSucc n := by
      rw [Int.negSucc_eq]; linarith [tri_succ_sub_tri n]
    have hsign : (-1 : ℤ) ^ (n * (n + 1) / 2) * (-1 : ℤ) ^ ((n + 1) * (n + 2) / 2) =
        ((Int.negSucc n).negOnePow : ℤ) := by
      rw [← pow_add, hpow, neg_one_pow_mul_self, ← Int.coe_negOnePow_natCast, ← Int.negOnePow_neg,
        Nat.cast_add, Nat.cast_one, ← Int.negSucc_eq]
    rw [mul_mul_mul_comm, ← map_mul, smul_mul_smul_comm, ← LaurentPolynomial.T_add, hsign,
      ← pow_add (X : LP⟦X⟧), hpow, hT, Int.natAbs_negSucc, Nat.succ_eq_add_one, sq]

private lemma succ_le_half_pred_mul (d : ℕ) {j : ℤ}
    (hj : j ∉ Finset.Icc (-(d + 1 : ℤ)) (d + 1)) :
    d + 1 ≤ (j * (j - 1) / 2).toNat := by
  rw [Finset.mem_Icc, not_and_or] at hj
  have : 2 * (d + 1 : ℤ) ≤ j * (j - 1) := by rcases hj with hlt | hgt <;> nlinarith
  have h2a := two_mul_toNat_half_pred_int j
  omega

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
  exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_self hMN) _)
    (dvd_mul_of_dvd_right (dvd_self (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (dvd_self hMj) _)) (dvd_mul_of_dvd_right (dvd_self hMj') _)

private lemma X_pow_dvd_A0_cutoff_sub_sum (d N : ℕ) (hN : 2 * d + 3 ≤ N) :
    (X : LP⟦X⟧) ^ (d + 1) ∣
      qPochhammer (X : LP⟦X⟧) X N *
          (∏ i ∈ Finset.range N, (1 - C (T 1) * (X : LP⟦X⟧) ^ i)) *
          (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) -
        ∑ j ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
          C ((j.negOnePow : ℤ) • T j) * (X : LP⟦X⟧) ^ (j * (j - 1) / 2).toNat := by
  have hprod :
      qPochhammer (X : LP⟦X⟧) X N *
          (∏ i ∈ Finset.range N, (1 - C (T 1) * (X : LP⟦X⟧) ^ i)) *
          (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (qPochhammer (X : LP⟦X⟧) X N * qBinom X (2 * N) (N + k).toNat) *
            jacobiTerm (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) k := by
    have h := prod_one_add_mul_one_add_eq_sum_Icc (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) N
    have hab : (-C (T (-1)) * (X : LP⟦X⟧)) * (-C (T 1)) = X := by
      rw [neg_mul, neg_mul, mul_neg, neg_neg, mul_right_comm, ← map_mul, ← LaurentPolynomial.T_add,
        neg_add_cancel, LaurentPolynomial.T_zero, map_one, one_mul]
    rw [hab] at h
    have hL : (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1)) *
          (1 - C (T 1) * (X : LP⟦X⟧) ^ i)) =
        ∏ i ∈ Finset.range N, (1 + (-C (T (-1)) * (X : LP⟦X⟧)) * X ^ i) *
          (1 + (-C (T 1)) * X ^ i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [neg_mul, neg_mul, mul_assoc, ← pow_succ']; ring
    rw [← hL, Finset.prod_mul_distrib] at h
    rw [show qPochhammer (X : LP⟦X⟧) X N *
        (∏ i ∈ Finset.range N, (1 - C (T 1) * (X : LP⟦X⟧) ^ i)) *
        (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) =
      qPochhammer (X : LP⟦X⟧) X N *
        ((∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 - C (T 1) * (X : LP⟦X⟧) ^ i))) by ring, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum :
      (∑ j ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
          C ((j.negOnePow : ℤ) • T j) * (X : LP⟦X⟧) ^ (j * (j - 1) / 2).toNat) =
        ∑ k ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
          jacobiTerm (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) k :=
    Finset.sum_nbij' Neg.neg Neg.neg
      (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun j _ ↦ neg_neg j) (fun k _ ↦ neg_neg k) fun j _ ↦ (jacobiTerm_quintuple_A j).symm
  have hdvd_jac : ∀ k : ℤ, k ∉ Finset.Icc (-(d + 1 : ℤ)) (d + 1) →
      (X : LP⟦X⟧) ^ (d + 1) ∣ jacobiTerm (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) k := by
    intro k hk
    have hnk : -k ∉ Finset.Icc (-(d + 1 : ℤ)) (d + 1) := by rw [Finset.mem_Icc] at hk ⊢; omega
    have hj := jacobiTerm_quintuple_A (-k); rw [neg_neg] at hj; rw [hj]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (X : LP⟦X⟧) (succ_le_half_pred_mul d hnk)) _
  have hdvd1 : (X : LP⟦X⟧) ^ (d + 1) ∣
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (qPochhammer (X : LP⟦X⟧) X N * qBinom X (2 * N) (N + k).toNat) *
          jacobiTerm (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) k) -
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          jacobiTerm (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ ↦ ?_; rw [← sub_one_mul]
    by_cases hk : k ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1)
    · set m : ℕ := (N + k).toNat
      have hk' := Finset.mem_Icc.mp hk
      have hm : (m : ℤ) = N + k := Int.toNat_of_nonneg (by omega)
      have hdvd_X := dvd_unit_mul_qPochhammer_mul_qBinom_sub_one' (X : LP⟦X⟧)
        (by omega : d ≤ N) (by omega : d ≤ m)
        (by omega : d ≤ 2 * N - m) (by omega : m ≤ 2 * N)
      have hcc : ∀ s : ℕ, constantCoeff (qPochhammer (X : LP⟦X⟧) X s) = 1 := fun s ↦ by
        rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp
      obtain ⟨u, hu⟩ : IsUnit (qPochhammer (X : LP⟦X⟧) X m *
          qPochhammer (X : LP⟦X⟧) X (2 * N - m)) := by
        rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
      rw [← hu] at hdvd_X
      have hdvd_diff : (X : LP⟦X⟧) ^ (d + 1) ∣
          qPochhammer (X : LP⟦X⟧) X N * qBinom X (2 * N) m - 1 := by
        have h' := dvd_mul_of_dvd_right hdvd_X ((u⁻¹ : (LP⟦X⟧)ˣ) : LP⟦X⟧)
        rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h'
      exact dvd_mul_of_dvd_left hdvd_diff _
    · exact dvd_mul_of_dvd_right (hdvd_jac k hk) _
  have hdvd2 : (X : LP⟦X⟧) ^ (d + 1) ∣
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          jacobiTerm (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) k) -
        ∑ k ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
          jacobiTerm (-C (T (-1)) * (X : LP⟦X⟧)) (-C (T 1)) k := by
    have hsub : Finset.Icc (-(d + 1 : ℤ)) (d + 1) ⊆ Finset.Icc (-(N : ℤ)) N :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    exact Finset.dvd_sum fun k hk ↦ hdvd_jac k (Finset.mem_sdiff.mp hk).2
  rw [hprod, hsum]; simpa only [sub_add_sub_cancel] using dvd_add hdvd1 hdvd2

private lemma X_pow_natAbs_sq_dvd_jacobiTerm {R : Type*} [CommRing R]
    {a b : R⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (m : ℤ) :
    (X : R⟦X⟧) ^ (m.natAbs * m.natAbs) ∣ jacobiTerm a b m := by
  have haX : (X : R⟦X⟧) ∣ a := by
    rw [← pow_one (X : R⟦X⟧), X_pow_dvd_iff]; intro k hk
    obtain rfl : k = 0 := by omega
    simpa using ha
  have hbX : (X : R⟦X⟧) ∣ b := by
    rw [← pow_one (X : R⟦X⟧), X_pow_dvd_iff]; intro k hk
    obtain rfl : k = 0 := by omega
    simpa using hb
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, jacobiTerm_natCast]
    have hpow : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
      rcases n with _ | r
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm (r + 1) r, add_comm]; exact tri_add_tri_succ r
    rw [← hpow, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd haX _) (pow_dvd_pow_of_dvd hbX _)
  | negSucc n =>
    rw [Int.natAbs_negSucc, Nat.succ_eq_add_one, jacobiTerm_negSucc, ← tri_add_tri_succ n,
      pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd haX _) (pow_dvd_pow_of_dvd hbX _)

private lemma X_pow_dvd_triple_cutoff_sub_sum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (u : Rˣ) (d N : ℕ) (hN : 2 * d + 3 ≤ N) :
    (X : R⟦X⟧) ^ (d + 1) ∣
      (∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (2 * (i + 1)))) *
          (∏ i ∈ Finset.range N, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * i + 1))) *
          (∏ i ∈ Finset.range N, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * i + 1))) -
        ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
          jacobiTerm (-C ((u : R) ^ 2) * (X : R⟦X⟧)) (-C (((u⁻¹ : Rˣ) : R) ^ 2) * X) m := by
  set a : R⟦X⟧ := -C ((u : R) ^ 2) * X
  set b : R⟦X⟧ := -C (((u⁻¹ : Rˣ) : R) ^ 2) * X
  have ha : constantCoeff a = 0 := by simp [a]
  have hb : constantCoeff b = 0 := by simp [b]
  have hab : a * b = X ^ 2 := by
    dsimp only [a, b]
    rw [neg_mul, neg_mul, neg_mul, mul_neg, neg_neg, mul_mul_mul_comm, ← map_mul, ← mul_pow,
      Units.mul_inv, one_pow, map_one, one_mul, sq]
  have hjtp := jacobi_triple_product ha hb
  rw [hab] at hjtp
  have hp0 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 2) ^ (n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) := tprod_congr fun n ↦ by rw [← pow_mul]
  have hp1 : (∏' n : ℕ, (1 + a * ((X : R⟦X⟧) ^ 2) ^ n)) =
      ∏' n : ℕ, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1)) := tprod_congr fun n ↦ by
    rw [show a * ((X : R⟦X⟧) ^ 2) ^ n = -(C ((u : R) ^ 2) * X ^ (2 * n + 1)) by
      simp only [a, ← pow_mul]; rw [pow_add, pow_one]; ring, ← sub_eq_add_neg]
  have hp2 : (∏' n : ℕ, (1 + b * ((X : R⟦X⟧) ^ 2) ^ n)) =
      ∏' n : ℕ, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1)) := tprod_congr fun n ↦ by
    rw [show b * ((X : R⟦X⟧) ^ 2) ^ n = -(C (((u⁻¹ : Rˣ) : R) ^ 2) * X ^ (2 * n + 1)) by
      simp only [b, ← pow_mul]; rw [pow_add, pow_one]; ring, ← sub_eq_add_neg]
  rw [hp0, hp1, hp2] at hjtp
  have hd0 := X_pow_dvd_tprod_one_sub_C_mul_X_pow (1 : R) (fun i ↦ 2 * (i + 1))
    (fun i ↦ by omega) d N (by omega)
  simp only [map_one, one_mul] at hd0
  have hd1 := X_pow_dvd_tprod_one_sub_C_mul_X_pow ((u : R) ^ 2) (fun i ↦ 2 * i + 1)
    (fun i ↦ by omega) d N (by omega)
  have hd2 := X_pow_dvd_tprod_one_sub_C_mul_X_pow (((u⁻¹ : Rˣ) : R) ^ 2) (fun i ↦ 2 * i + 1)
    (fun i ↦ by omega) d N (by omega)
  have hd_prod := dvd_mul_congr (dvd_mul_congr hd0 hd1) hd2
  rw [hjtp] at hd_prod
  have hd_sum : (X : R⟦X⟧) ^ (d + 1) ∣
      (∑' m : ℤ, jacobiTerm a b m) - ∑ m ∈ Finset.Icc (-(d : ℤ)) d, jacobiTerm a b m := by
    rw [X_pow_dvd_iff]; intro e he
    rw [map_sub, sub_eq_zero, coeff_tsum_jacobiTerm ha hb e, map_sum, map_sum]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hm ↦ ?_
    have hgt : e < m.natAbs := by rw [Finset.mem_Icc] at hm; omega
    have hne : e + 1 ≤ m.natAbs * m.natAbs := by nlinarith
    exact X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) hne).trans
      (X_pow_natAbs_sq_dvd_jacobiTerm ha hb m)) e (Nat.lt_succ_self e)
  exact dvd_sub_of_dvd_sub_left hd_sum hd_prod

private lemma X_pow_dvd_triple_cutoff_sub_sum_disc {R : Type*} [CommRing R] (u : Rˣ)
    (d N : ℕ) (hN : 2 * d + 3 ≤ N) :
    (X : R⟦X⟧) ^ (d + 1) ∣
      (∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (2 * (i + 1)))) *
          (∏ i ∈ Finset.range N, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * i + 1))) *
          (∏ i ∈ Finset.range N, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * i + 1))) -
        ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
          jacobiTerm (-C ((u : R) ^ 2) * (X : R⟦X⟧)) (-C (((u⁻¹ : Rˣ) : R) ^ 2) * X) m := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  exact X_pow_dvd_triple_cutoff_sub_sum u d N hN

private lemma X_pow_dvd_B_cutoff_sub_sum (d N : ℕ) (hN : 2 * d + 3 ≤ N) :
    (X : LP⟦X⟧) ^ (d + 1) ∣
      (∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
          (∏ i ∈ Finset.range N, (1 - C (T 2) * (X : LP⟦X⟧) ^ (2 * i + 1))) *
          (∏ i ∈ Finset.range N, (1 - C (T (-2)) * (X : LP⟦X⟧) ^ (2 * i + 1))) -
        ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
          C ((m.negOnePow : ℤ) • T (2 * m)) * (X : LP⟦X⟧) ^ (m.natAbs ^ 2) := by
  let uT : LPˣ := ⟨T 1, T (-1), by rw [← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero], by rw [← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero]⟩
  have h := X_pow_dvd_triple_cutoff_sub_sum_disc uT d N hN
  have hu2 : (uT : LP) ^ 2 = T 2 := by
    change (T 1 : LP) ^ 2 = T 2; rw [LaurentPolynomial.T_pow]; simp
  have hum2 : ((uT⁻¹ : LPˣ) : LP) ^ 2 = T (-2) := by
    change (T (-1) : LP) ^ 2 = T (-2); rw [LaurentPolynomial.T_pow]; simp
  rw [hu2, hum2] at h
  have hsum : (∑ m ∈ Finset.Icc (-(d : ℤ)) d,
      jacobiTerm (-C (T 2) * (X : LP⟦X⟧)) (-C (T (-2)) * X) m) =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
        C ((m.negOnePow : ℤ) • T (2 * m)) * (X : LP⟦X⟧) ^ (m.natAbs ^ 2) :=
    Finset.sum_congr rfl fun m _ ↦ jacobiTerm_quintuple_B m
  rwa [hsum] at h

private lemma sum_Icc_T_sub_T_eq (d : ℕ) (r k₀ c : ℤ)
    (hT : ∀ k : ℤ, (T (3 * k) - T (1 - 3 * k) : LP).coeff r = if k = k₀ then c else 0) :
    (∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ t ∈ Finset.Icc (-(d : ℤ)) d,
        if 2 * pentagonal t + pentagonal k = d
        then (t.negOnePow : ℤ) * (T (3 * k) - T (1 - 3 * k) : LP).coeff r else 0) =
      ∑ t ∈ Finset.Icc (-(d : ℤ)) d,
        if 2 * pentagonal t + pentagonal k₀ = d then c * (t.negOnePow : ℤ) else 0 := by
  simp_rw [hT]
  by_cases hk0 : k₀ ∈ Finset.Icc (-(d : ℤ)) d
  · rw [Finset.sum_eq_single k₀]
    · exact Finset.sum_congr rfl fun t _ ↦ by
        split_ifs with _ h <;> first | exact absurd rfl h | ring
    · intro k _ hkne; simp [hkne]
    · intro hnot; exact absurd hk0 hnot
  · rw [Finset.sum_eq_zero]
    · symm; refine Finset.sum_eq_zero fun t _ ↦ ?_
      have := pentagonal_le_self_abs k₀; rw [Finset.mem_Icc] at hk0
      simp [show 2 * pentagonal t + pentagonal k₀ ≠ d by omega]
    · intro k _; by_cases hkk0 : k = k₀
      · exfalso; exact hk0 (hkk0 ▸ ‹_›)
      · simp [hkk0]

private lemma sum_half_pred_eq_pentagonal_sum (d : ℕ) (r k₀ c : ℤ) (f g : ℤ → ℤ)
    (hgf : ∀ m, g (f m) = m) (hfg : ∀ t, f (g t) = t)
    (hexp : ∀ m, ((r - 2 * m) * (r - 2 * m - 1) / 2).toNat + m.natAbs ^ 2 =
      2 * pentagonal (f m) + pentagonal k₀)
    (hsign : ∀ m, ((r - m).negOnePow : ℤ) = c * ((f m).negOnePow : ℤ)) :
    (∑ m ∈ Finset.Icc (-(d : ℤ)) d,
        if ((r - 2 * m) * (r - 2 * m - 1) / 2).toNat + m.natAbs ^ 2 = d
        then ((r - m).negOnePow : ℤ) else 0) =
      ∑ t ∈ Finset.Icc (-(d : ℤ)) d,
        if 2 * pentagonal t + pentagonal k₀ = d then c * (t.negOnePow : ℤ) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' f g ?_ ?_ (fun m _ ↦ hgf m) (fun t _ ↦ hfg t) fun m _ ↦ hsign m
  · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hle := pentagonal_le_self_abs (f m); rw [hexp m] at hm; exact ⟨⟨by omega, by omega⟩, hm.2⟩
  · intro t ht; rw [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    have hsq : (g t).natAbs ^ 2 ≤ d := by have := hexp (g t); rw [hfg t] at this; omega
    have hle : (g t).natAbs ≤ d := by nlinarith
    have := hexp (g t); rw [hfg t] at this; exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma coeff_A0_sum_mul_B_sum (d : ℕ) :
    coeff d
        ((∑ j ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
            C ((j.negOnePow : ℤ) • T j) * (X : LP⟦X⟧) ^ (j * (j - 1) / 2).toNat) *
          (∑ m ∈ Finset.Icc (-(d : ℤ)) d,
            C ((m.negOnePow : ℤ) • T (2 * m)) * (X : LP⟦X⟧) ^ (m.natAbs ^ 2))) =
      coeff d
        ((∑ t ∈ Finset.Icc (-(d : ℤ)) d,
            C ((t.negOnePow : ℤ) • (1 : LP)) * (X : LP⟦X⟧) ^ (2 * pentagonal t)) *
          (∑ k ∈ Finset.Icc (-(d : ℤ)) d,
            C (T (3 * k) - T (1 - 3 * k)) * (X : LP⟦X⟧) ^ pentagonal k)) := by
  ext r
  have hLHS :
      (coeff d
          ((∑ j ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
              C ((j.negOnePow : ℤ) • T j) * (X : LP⟦X⟧) ^ (j * (j - 1) / 2).toNat) *
            (∑ m ∈ Finset.Icc (-(d : ℤ)) d,
              C ((m.negOnePow : ℤ) • T (2 * m)) * (X : LP⟦X⟧) ^ (m.natAbs ^ 2)))).coeff r =
        ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
          if ((r - 2 * m) * (r - 2 * m - 1) / 2).toNat + m.natAbs ^ 2 = d
          then ((r - m).negOnePow : ℤ) else 0 := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, map_sum, lp_coeff_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hterm : ∀ j : ℤ,
        (coeff d
            ((C ((j.negOnePow : ℤ) • (T j : LP)) * (X : LP⟦X⟧) ^ (j * (j - 1) / 2).toNat) *
              (C ((m.negOnePow : ℤ) • (T (2 * m) : LP)) *
                (X : LP⟦X⟧) ^ (m.natAbs ^ 2)))).coeff r =
          if (j * (j - 1) / 2).toNat + m.natAbs ^ 2 = d ∧ j + 2 * m = r
          then ((j + m).negOnePow : ℤ) else 0 := fun j ↦ by
      rw [show (C ((j.negOnePow : ℤ) • (T j : LP)) *
              (X : LP⟦X⟧) ^ (j * (j - 1) / 2).toNat) *
            (C ((m.negOnePow : ℤ) • (T (2 * m) : LP)) * (X : LP⟦X⟧) ^ (m.natAbs ^ 2)) =
          C (((j + m).negOnePow : ℤ) • (T (j + 2 * m) : LP)) *
            (X : LP⟦X⟧) ^ ((j * (j - 1) / 2).toNat + m.natAbs ^ 2) by
        rw [mul_mul_mul_comm, ← map_mul, smul_mul_smul_comm, ← LaurentPolynomial.T_add,
          ← Units.val_mul, ← Int.negOnePow_add, ← pow_add]]
      rw [coeff_C_mul_X_pow]
      by_cases hd_eq : d = (j * (j - 1) / 2).toNat + m.natAbs ^ 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd_eq h, lp_coeff_smul, LaurentPolynomial.T_apply]
        by_cases hjr : j + 2 * m = r
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjr h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd_eq.symm, hjr⟩ h, mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjr,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hjr, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd_eq, lp_coeff_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hd_eq]
    simp_rw [hterm]
    by_cases hj_mem : r - 2 * m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1)
    · rw [Finset.sum_eq_single (r - 2 * m)]
      · simp [sub_add_cancel, show r - 2 * m + m = r - m by ring]
      · intro j _ hjne; simp [show j + 2 * m ≠ r from fun h ↦ hjne (by omega)]
      · intro hnot; exact absurd hj_mem hnot
    · rw [Finset.sum_eq_zero]
      · have hgt := succ_le_half_pred_mul d hj_mem
        simp [show ((r - 2 * m) * (r - 2 * m - 1) / 2).toNat + m.natAbs ^ 2 ≠ d by omega]
      · intro j _; by_cases hjr : j + 2 * m = r
        · exfalso; exact hj_mem (by rwa [show r - 2 * m = j by omega])
        · simp [hjr]
  have hRHS :
      (coeff d
          ((∑ t ∈ Finset.Icc (-(d : ℤ)) d,
              C ((t.negOnePow : ℤ) • (1 : LP)) * (X : LP⟦X⟧) ^ (2 * pentagonal t)) *
            (∑ k ∈ Finset.Icc (-(d : ℤ)) d,
              C (T (3 * k) - T (1 - 3 * k)) * (X : LP⟦X⟧) ^ pentagonal k))).coeff r =
        ∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ t ∈ Finset.Icc (-(d : ℤ)) d,
          if 2 * pentagonal t + pentagonal k = d
          then (t.negOnePow : ℤ) * (T (3 * k) - T (1 - 3 * k) : LP).coeff r else 0 := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, map_sum, lp_coeff_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show (C ((t.negOnePow : ℤ) • (1 : LP)) * (X : LP⟦X⟧) ^ (2 * pentagonal t)) *
          (C (T (3 * k) - T (1 - 3 * k) : LP) * (X : LP⟦X⟧) ^ pentagonal k) =
        C ((t.negOnePow : ℤ) • (T (3 * k) - T (1 - 3 * k) : LP)) *
          (X : LP⟦X⟧) ^ (2 * pentagonal t + pentagonal k) by
      rw [mul_mul_mul_comm, ← map_mul, smul_mul_assoc, one_mul, ← pow_add]]
    rw [coeff_C_mul_X_pow]
    by_cases hd_eq : 2 * pentagonal t + pentagonal k = d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd_eq.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hd_eq h, lp_coeff_smul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd_eq,
        ite_eq_right_iff.mpr fun h ↦ absurd h hd_eq, lp_coeff_zero]
  rw [hLHS, hRHS]
  have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hmod with hr0 | hr1 | hr2
  · obtain ⟨k₀, hr⟩ : ∃ k₀ : ℤ, r = 3 * k₀ := ⟨r / 3, by omega⟩
    rw [sum_Icc_T_sub_T_eq d r k₀ 1 fun k ↦ by
      rw [lp_coeff_sub, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
      have hne : 1 - 3 * k ≠ r := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_zero]
      split_ifs with h1 h2 <;> first | rfl | omega]
    exact sum_half_pred_eq_pentagonal_sum d r k₀ 1 (k₀ - ·) (k₀ - ·)
      (fun _ ↦ by ring) (fun _ ↦ by ring)
      (fun m ↦ half_pred_add_sq_eq (by
        have hp1 := two_mul_natCast_pentagonal (k₀ - m)
        have hp2 := two_mul_natCast_pentagonal k₀
        push_cast; rw [hr]; linear_combination -2 * hp1 - hp2))
      fun m ↦ by rw [hr, show 3 * k₀ - m = 2 * k₀ + (k₀ - m) by ring, Int.negOnePow_add,
        Int.negOnePow_two_mul, one_mul, one_mul]
  · obtain ⟨k₀, hr⟩ : ∃ k₀ : ℤ, r = 1 - 3 * k₀ := ⟨-(r / 3), by omega⟩
    rw [sum_Icc_T_sub_T_eq d r k₀ (-1) fun k ↦ by
      rw [lp_coeff_sub, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
      have hne : 3 * k ≠ r := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_sub]
      split_ifs with h1 h2 <;> first | rfl | omega]
    exact sum_half_pred_eq_pentagonal_sum d r k₀ (-1) (· + k₀) (· - k₀)
      (fun _ ↦ by ring) (fun _ ↦ by ring)
      (fun m ↦ half_pred_add_sq_eq (by
        have hp1 := two_mul_natCast_pentagonal (m + k₀)
        have hp2 := two_mul_natCast_pentagonal k₀
        push_cast; rw [hr]; linear_combination -2 * hp1 - hp2))
      fun m ↦ by
        rw [hr, show 1 - 3 * k₀ - m = (1 - 2 * k₀) + (-(m + k₀)) by ring, Int.negOnePow_add,
          show (1 - 2 * k₀ : ℤ) = 1 + 2 * (-k₀) by ring, Int.negOnePow_add,
          Int.negOnePow_one, Int.negOnePow_two_mul, mul_one, Int.negOnePow_neg]
        simp
  · obtain ⟨k₀, hr⟩ : ∃ k₀ : ℤ, r = 3 * k₀ + 2 := ⟨r / 3, by omega⟩
    have hRHS' :
        (∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ t ∈ Finset.Icc (-(d : ℤ)) d,
            if 2 * pentagonal t + pentagonal k = d
            then (t.negOnePow : ℤ) * (T (3 * k) - T (1 - 3 * k) : LP).coeff r else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      have hcoeff : (T (3 * k) - T (1 - 3 * k) : LP).coeff r = 0 := by
        rw [lp_coeff_sub, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
        split_ifs <;> omega
      rw [hcoeff, mul_zero, ite_self]
    rw [hRHS', ← Finset.sum_filter]
    refine Finset.sum_involution (fun m _ ↦ 2 * k₀ + 1 - m) ?_ ?_ ?_ ?_
    · intro m _
      rw [show r - (2 * k₀ + 1 - m) = (r - m) + (2 * (m - k₀ - 1) + 1) by ring,
        Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one,
        one_mul, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]; omega
    · intro m _ _; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hexp : ((r - 2 * (2 * k₀ + 1 - m)) * (r - 2 * (2 * k₀ + 1 - m) - 1) / 2).toNat +
            (2 * k₀ + 1 - m).natAbs ^ 2 =
          ((r - 2 * m) * (r - 2 * m - 1) / 2).toNat + m.natAbs ^ 2 := by
        apply half_pred_add_sq_eq
        have h2a := two_mul_toNat_half_pred_int (r - 2 * m)
        have hsq : |m| ^ 2 = m ^ 2 := sq_abs m
        push_cast; rw [hr] at h2a ⊢; linear_combination -h2a - 2 * hsq
      have hle : (2 * k₀ + 1 - m).natAbs ≤ d := by
        have : (2 * k₀ + 1 - m).natAbs ^ 2 ≤ d := by omega
        nlinarith
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro m _; ring

private lemma X_pow_dvd_expand_two_sub_sum (d : ℕ) :
    (X : LP⟦X⟧) ^ (d + 1) ∣
      expand 2 (NeZero.ne 2) (pentagonalSeries LP) -
        ∑ t ∈ Finset.Icc (-(d : ℤ)) d,
          C ((t.negOnePow : ℤ) • (1 : LP)) * (X : LP⟦X⟧) ^ (2 * pentagonal t) := by
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
  by_cases hdiv : 2 ∣ e
  · obtain ⟨q, hq⟩ := hdiv; rw [hq, coeff_expand_mul]
    by_cases hpen : q ∈ Set.range pentagonal
    · obtain ⟨t0, ht0⟩ := hpen
      have ht0_mem : t0 ∈ Finset.Icc (-(d : ℤ)) d := by
        have := pentagonal_le_self_abs t0; rw [Finset.mem_Icc]; omega
      rw [← ht0, coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single t0]
      · rw [coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zsmul_eq_mul, mul_one]
      · intro t _ hne; rw [coeff_C_mul_X_pow, ite_eq_right_iff]
        intro h; exact absurd (pentagonal_injective (by omega : pentagonal t = pentagonal t0)) hne
      · intro hnot; exact absurd ht0_mem hnot
    · rw [coeff_pentagonalSeries_eq_zero LP hpen, Finset.sum_eq_zero]; intro t _
      rw [coeff_C_mul_X_pow, ite_eq_right_iff]; intro h; exact absurd ⟨t, by omega⟩ hpen
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hdiv, Finset.sum_eq_zero]; intro t _
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]; intro h; exact absurd ⟨pentagonal t, h⟩ hdiv

private lemma lp_dvd_expand_two_sub_prod (d N : ℕ) (hN : d + 1 ≤ N) :
    (X : LP⟦X⟧) ^ (d + 1) ∣
      expand 2 (NeZero.ne 2) (pentagonalSeries LP) -
        ∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1))) := by
  let : TopologicalSpace LP := ⊥
  have : DiscreteTopology LP := ⟨rfl⟩
  exact X_pow_dvd_expand_two_sub_prod d N hN

private lemma coeff_cutoff_bridge {R : Type*} [CommRing R] {d : ℕ}
    {A_prod A_sum B_prod B_sum E2 E2_prod E2_sum R_sum : R⟦X⟧}
    (hA : X ^ (d + 1) ∣ A_prod - A_sum) (hB : X ^ (d + 1) ∣ B_prod - B_sum)
    (hE2s : X ^ (d + 1) ∣ E2 - E2_sum) (hE2p : X ^ (d + 1) ∣ E2 - E2_prod)
    (hsum : coeff d (A_sum * B_sum) = coeff d (E2_sum * R_sum)) :
    coeff d (A_prod * B_prod) = coeff d (E2_prod * R_sum) := by
  have hAB := dvd_mul_congr hA hB
  have hE2 : X ^ (d + 1) ∣ E2_prod * R_sum - E2_sum * R_sum := by
    rw [← sub_mul]; exact dvd_mul_of_dvd_left (dvd_sub_of_dvd_sub_left hE2s hE2p) R_sum
  exact (coeff_eq_of_X_pow_dvd_sub hAB).trans (hsum.trans (coeff_eq_of_X_pow_dvd_sub hE2).symm)

private lemma coeff_A0_cutoff_mul_B_cutoff (d N : ℕ) (hN : 2 * d + 3 ≤ N) :
    coeff d
        (qPochhammer (X : LP⟦X⟧) X N *
          (∏ i ∈ Finset.range N, (1 - C (T 1) * (X : LP⟦X⟧) ^ i)) *
          (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) *
          ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
            (∏ i ∈ Finset.range N, (1 - C (T 2) * (X : LP⟦X⟧) ^ (2 * i + 1))) *
            (∏ i ∈ Finset.range N, (1 - C (T (-2)) * (X : LP⟦X⟧) ^ (2 * i + 1))))) =
      coeff d
        ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
          ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
            C (T (3 * k) - T (1 - 3 * k)) * (X : LP⟦X⟧) ^ pentagonal k) :=
  coeff_cutoff_bridge (X_pow_dvd_A0_cutoff_sub_sum d N hN)
    (X_pow_dvd_B_cutoff_sub_sum d N hN) (X_pow_dvd_expand_two_sub_sum d)
    (lp_dvd_expand_two_sub_prod d N (by omega)) (coeff_A0_sum_mul_B_sum d)

private lemma eq_zero_of_one_sub_T_mul_eq_zero (h : LP) (h0 : (1 - T 1) * h = 0) : h = 0 := by
  have hrec : ∀ r : ℤ, h.coeff r = h.coeff (r - 1) := fun r ↦ by
    have hcoeff := congrArg (fun p : LP ↦ p.coeff r) h0
    rw [sub_mul, one_mul, lp_coeff_sub, lp_coeff_zero, sub_eq_zero] at hcoeff
    have hT : (T 1 * h).coeff r = h.coeff (r - 1) := by
      change (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) * h).coeff r = h.coeff (r - 1)
      rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
    rwa [hT] at hcoeff
  have hshift : ∀ (n : ℕ) (a : ℤ), h.coeff (a + n) = h.coeff a := fun n a ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hrec (a + n + 1), add_sub_cancel_right, ih]
  ext r; rw [lp_coeff_zero]
  by_cases hs : h.coeff.support = ∅
  · by_contra hr; have hmem := Finsupp.mem_support_iff.mpr hr; rw [hs] at hmem; simp at hmem
  · have hne : h.coeff.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    set a : ℤ := h.coeff.support.min' hne - 1
    have ha0 : h.coeff a = 0 := by
      by_contra ha; have hmin := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr ha); omega
    rcases le_or_gt r a with hra | hra
    · by_contra hr; have hmin := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hr); omega
    · rw [show r = a + ((r - a).toNat : ℤ) by omega, hshift, ha0]

private noncomputable def quinticFactor (k : ℤ) : LP :=
  if 0 < k then -(T (1 - 3 * k) : LP) * ∑ i ∈ Finset.range (6 * k.toNat - 1), (T (i : ℤ) : LP)
  else (T (3 * k) : LP) * ∑ i ∈ Finset.range (6 * (-k).toNat + 1), (T (i : ℤ) : LP)

private lemma one_sub_T_mul_quinticFactor (k : ℤ) :
    (1 - T 1) * quinticFactor k = T (3 * k) - T (1 - 3 * k) := by
  have hgeom : ∀ n : ℕ, (1 - T 1 : LP) * ∑ i ∈ Finset.range n, (T (i : ℤ) : LP) =
      1 - T (n : ℤ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
        show (1 - T 1 : LP) * T (n : ℤ) = T (n : ℤ) - T ((n + 1 : ℕ) : ℤ) by
          rw [sub_mul, one_mul, ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one, add_comm 1]]
      ring
  dsimp only [quinticFactor]
  split_ifs with hk
  · rw [show (1 - T 1 : LP) * (-(T (1 - 3 * k) : LP) *
          ∑ i ∈ Finset.range (6 * k.toNat - 1), (T (i : ℤ) : LP)) =
        -(T (1 - 3 * k) : LP) *
          ((1 - T 1 : LP) * ∑ i ∈ Finset.range (6 * k.toNat - 1), (T (i : ℤ) : LP)) by ring,
      hgeom, neg_mul, mul_sub, mul_one, ← LaurentPolynomial.T_add,
      show ((6 * k.toNat - 1 : ℕ) : ℤ) = 6 * k - 1 by omega,
      show 1 - 3 * k + (6 * k - 1) = 3 * k by ring]
    ring
  · rw [show (1 - T 1 : LP) * ((T (3 * k) : LP) *
          ∑ i ∈ Finset.range (6 * (-k).toNat + 1), (T (i : ℤ) : LP)) =
        (T (3 * k) : LP) *
          ((1 - T 1 : LP) * ∑ i ∈ Finset.range (6 * (-k).toNat + 1), (T (i : ℤ) : LP)) by ring,
      hgeom, mul_sub, mul_one, ← LaurentPolynomial.T_add,
      show ((6 * (-k).toNat + 1 : ℕ) : ℤ) = 1 - 6 * k by omega,
      show 3 * k + (1 - 6 * k) = 1 - 3 * k by ring]

private lemma eval1_quinticFactor (k : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (quinticFactor k) = 1 - 6 * k := by
  let ev1 : LP →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  change ev1 (quinticFactor k) = 1 - 6 * k
  have hevT : ∀ m : ℤ, ev1 (T m) = 1 := fun m ↦ by simp [ev1]
  dsimp only [quinticFactor]
  split_ifs with hk
  · rw [map_mul, map_neg, map_sum, hevT]
    simp_rw [hevT, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; omega
  · rw [map_mul, map_sum, hevT]
    simp_rw [hevT, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; omega

/-- **Formal Watson quintuple product identity** in `R⟦X⟧` for any unit `u : Rˣ`. -/
theorem quintuple_tprod_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (u : Rˣ) :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C (u : R) * (X : R⟦X⟧) ^ n)) *
      (∏' n : ℕ, (1 - C ((u⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∑' k : ℤ, (((u ^ (3 * k) : Rˣ) : R) - ((u ^ (1 - 3 * k) : Rˣ) : R)) •
        (X : R⟦X⟧) ^ pentagonal k := by
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set P0 := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))
  set P1 := ∏' n : ℕ, (1 - C (u : R) * (X : R⟦X⟧) ^ n)
  set P2 := ∏' n : ℕ, (1 - C ((u⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))
  set P3 := ∏' n : ℕ, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))
  set P4 := ∏' n : ℕ, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))
  set S := ∑' k : ℤ, (((u ^ (3 * k) : Rˣ) : R) - ((u ^ (1 - 3 * k) : Rˣ) : R)) •
    (X : R⟦X⟧) ^ pentagonal k
  have hmul : P0 * P1 * P2 * P3 * P4 * E2 = E2 * S := by
    ext d
    set N := 2 * d + 3
    let φ : LP →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) u
    have hφ1 : φ (T 1) = (u : R) := by simp [φ]
    have hφm1 : φ (T (-1)) = ((u⁻¹ : Rˣ) : R) := by simp [φ]
    have hφ2 : φ (T 2) = (u : R) ^ 2 := by rw [LaurentPolynomial.eval₂_T]; simp
    have hφm2 : φ (T (-2)) = ((u⁻¹ : Rˣ) : R) ^ 2 := by
      rw [LaurentPolynomial.eval₂_T, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        ← inv_pow, Units.val_pow_eq_pow_val]
    have hφT : ∀ m : ℤ, φ (T m) = ((u ^ m : Rˣ) : R) := fun m ↦ by simp [φ]
    have hd0 : (X : R⟦X⟧) ^ (d + 1) ∣ P0 - qPochhammer (X : R⟦X⟧) X N := by
      rw [qPochhammer_self_eq_prod_range]
      have h := X_pow_dvd_tprod_one_sub_C_mul_X_pow (1 : R) (fun i ↦ i + 1)
        (fun i ↦ Nat.le_succ i) d N (by omega)
      simpa only [map_one, one_mul] using h
    have hd1 : (X : R⟦X⟧) ^ (d + 1) ∣
        P1 - ∏ i ∈ Finset.range N, (1 - C (u : R) * (X : R⟦X⟧) ^ i) :=
      X_pow_dvd_tprod_one_sub_C_mul_X_pow (u : R) (fun i ↦ i) (fun _ ↦ le_rfl) d N (by omega)
    have hd2 : (X : R⟦X⟧) ^ (d + 1) ∣
        P2 - ∏ i ∈ Finset.range N, (1 - C ((u⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1)) :=
      X_pow_dvd_tprod_one_sub_C_mul_X_pow ((u⁻¹ : Rˣ) : R) (fun i ↦ i + 1)
        (fun i ↦ Nat.le_succ i) d N (by omega)
    have hd3 : (X : R⟦X⟧) ^ (d + 1) ∣
        P3 - ∏ i ∈ Finset.range N, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * i + 1)) :=
      X_pow_dvd_tprod_one_sub_C_mul_X_pow ((u : R) ^ 2) (fun i ↦ 2 * i + 1)
        (fun i ↦ by omega) d N (by omega)
    have hd4 : (X : R⟦X⟧) ^ (d + 1) ∣
        P4 - ∏ i ∈ Finset.range N, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * i + 1)) :=
      X_pow_dvd_tprod_one_sub_C_mul_X_pow (((u⁻¹ : Rˣ) : R) ^ 2) (fun i ↦ 2 * i + 1)
        (fun i ↦ by omega) d N (by omega)
    have hdE2 : (X : R⟦X⟧) ^ (d + 1) ∣
        E2 - ∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) :=
      X_pow_dvd_expand_two_sub_prod (R := R) d N (by omega)
    have hdL : (X : R⟦X⟧) ^ (d + 1) ∣ P0 * P1 * P2 * P3 * P4 * E2 -
        map φ
          (qPochhammer (X : LP⟦X⟧) X N *
            (∏ i ∈ Finset.range N, (1 - C (T 1) * (X : LP⟦X⟧) ^ i)) *
            (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) *
            ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
              (∏ i ∈ Finset.range N, (1 - C (T 2) * (X : LP⟦X⟧) ^ (2 * i + 1))) *
              (∏ i ∈ Finset.range N, (1 - C (T (-2)) * (X : LP⟦X⟧) ^ (2 * i + 1))))) := by
      clear_value E2 P0 P1 P2 P3 P4
      have hleft : P0 * P1 * P2 * P3 * P4 * E2 = P0 * P1 * P2 * (E2 * P3 * P4) := by ring
      have hright : map φ
          (qPochhammer (X : LP⟦X⟧) X N *
            (∏ i ∈ Finset.range N, (1 - C (T 1) * (X : LP⟦X⟧) ^ i)) *
            (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) *
            ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
              (∏ i ∈ Finset.range N, (1 - C (T 2) * (X : LP⟦X⟧) ^ (2 * i + 1))) *
              (∏ i ∈ Finset.range N, (1 - C (T (-2)) * (X : LP⟦X⟧) ^ (2 * i + 1))))) =
          (qPochhammer (X : R⟦X⟧) X N *
            (∏ i ∈ Finset.range N, (1 - C (u : R) * (X : R⟦X⟧) ^ i)) *
            (∏ i ∈ Finset.range N, (1 - C ((u⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (i + 1)))) *
            ((∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (2 * (i + 1)))) *
              (∏ i ∈ Finset.range N, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * i + 1))) *
              (∏ i ∈ Finset.range N, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * i + 1))))
          := by
        simp only [map_mul, map_qPochhammer, map_X, map_prod, map_sub, map_one, map_C, map_pow,
          hφ1, hφm1, hφ2, hφm2]
      rw [hleft, hright]
      exact dvd_mul_congr (dvd_mul_congr (dvd_mul_congr hd0 hd1) hd2)
        (dvd_mul_congr (dvd_mul_congr hdE2 hd3) hd4)
    have hS_hasSum : HasSum (fun k : ℤ ↦ (((u ^ (3 * k) : Rˣ) : R) -
        ((u ^ (1 - 3 * k) : Rˣ) : R)) • (X : R⟦X⟧) ^ pentagonal k)
        (mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          (((u ^ (3 * k) : Rˣ) : R) - ((u ^ (1 - 3 * k) : Rˣ) : R)) •
            (X : R⟦X⟧) ^ pentagonal k)) := by
      rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk, map_sum]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      rw [map_smul, coeff_X_pow]
      have := pentagonal_le_self_abs k; rw [Finset.mem_Icc] at hk
      simp [show n ≠ pentagonal k by omega]
    have hdS : (X : R⟦X⟧) ^ (d + 1) ∣ S -
        ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
          C (((u ^ (3 * k) : Rˣ) : R) - ((u ^ (1 - 3 * k) : Rˣ) : R)) *
            (X : R⟦X⟧) ^ pentagonal k := by
      rw [X_pow_dvd_iff]; intro e he
      rw [map_sub, sub_eq_zero, show S = mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          (((u ^ (3 * k) : Rˣ) : R) - ((u ^ (1 - 3 * k) : Rˣ) : R)) •
            (X : R⟦X⟧) ^ pentagonal k) from hS_hasSum.tsum_eq, coeff_mk, map_sum, map_sum]
      simp_rw [smul_eq_C_mul]
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦ ?_
      rw [coeff_C_mul_X_pow]
      have := pentagonal_le_self_abs k; rw [Finset.mem_Icc] at hk
      simp [show e ≠ pentagonal k by omega]
    have hdR : (X : R⟦X⟧) ^ (d + 1) ∣ E2 * S -
        map φ
          ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
            ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
              C (T (3 * k) - T (1 - 3 * k)) * (X : LP⟦X⟧) ^ pentagonal k) := by
      clear_value E2 S
      simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_X, map_sum, map_C, hφT]
      simp_rw [← map_sub (C : R →+* R⟦X⟧)]
      exact dvd_mul_congr hdE2 hdS
    have hmid := congrArg φ (coeff_A0_cutoff_mul_B_cutoff d N le_rfl)
    rw [← coeff_map, ← coeff_map] at hmid
    exact (coeff_eq_of_X_pow_dvd_sub hdL).trans (hmid.trans (coeff_eq_of_X_pow_dvd_sub hdR).symm)
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_left_cancel ?_
  calc E2 * (P0 * P1 * P2 * P3 * P4) = P0 * P1 * P2 * P3 * P4 * E2 := by ring
    _ = E2 * S := hmul

private lemma coeff_A1_cutoff_mul_B_cutoff (d N : ℕ) (hN : 2 * d + 3 ≤ N) :
    coeff d
        (qPochhammer (X : LP⟦X⟧) X N *
          (∏ i ∈ Finset.range (N - 1), (1 - C (T 1) * (X : LP⟦X⟧) ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) *
          ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
            (∏ i ∈ Finset.range N, (1 - C (T 2) * (X : LP⟦X⟧) ^ (2 * i + 1))) *
            (∏ i ∈ Finset.range N, (1 - C (T (-2)) * (X : LP⟦X⟧) ^ (2 * i + 1))))) =
      coeff d
        ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
          ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
            C (quinticFactor k) * (X : LP⟦X⟧) ^ pentagonal k) := by
  have hsplit : (∏ i ∈ Finset.range N, (1 - C (T 1) * (X : LP⟦X⟧) ^ i)) =
      C (1 - T 1) * ∏ i ∈ Finset.range (N - 1), (1 - C (T 1) * (X : LP⟦X⟧) ^ (i + 1)) := by
    rw [show N = (N - 1) + 1 by omega, Finset.prod_range_succ']; simp [mul_comm]
  have hQ : (∑ k ∈ Finset.Icc (-(d : ℤ)) d,
        C (T (3 * k) - T (1 - 3 * k)) * (X : LP⟦X⟧) ^ pentagonal k) =
      C (1 - T 1) * ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
        C (quinticFactor k) * (X : LP⟦X⟧) ^ pentagonal k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← map_mul, one_sub_T_mul_quinticFactor]
  have hcut := coeff_A0_cutoff_mul_B_cutoff d N hN
  rw [hsplit, hQ] at hcut
  have hpull1 :
      qPochhammer (X : LP⟦X⟧) X N *
          (C (1 - T 1) * ∏ i ∈ Finset.range (N - 1), (1 - C (T 1) * (X : LP⟦X⟧) ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) *
          ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
            (∏ i ∈ Finset.range N, (1 - C (T 2) * (X : LP⟦X⟧) ^ (2 * i + 1))) *
            (∏ i ∈ Finset.range N, (1 - C (T (-2)) * (X : LP⟦X⟧) ^ (2 * i + 1)))) =
        C (1 - T 1) * (qPochhammer (X : LP⟦X⟧) X N *
          (∏ i ∈ Finset.range (N - 1), (1 - C (T 1) * (X : LP⟦X⟧) ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) *
          ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
            (∏ i ∈ Finset.range N, (1 - C (T 2) * (X : LP⟦X⟧) ^ (2 * i + 1))) *
            (∏ i ∈ Finset.range N, (1 - C (T (-2)) * (X : LP⟦X⟧) ^ (2 * i + 1))))) := by ring
  have hpull2 :
      (∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
          (C (1 - T 1) * ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
            C (quinticFactor k) * (X : LP⟦X⟧) ^ pentagonal k) =
        C (1 - T 1) * ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
          ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
            C (quinticFactor k) * (X : LP⟦X⟧) ^ pentagonal k) := by ring
  rw [hpull1, hpull2, coeff_C_mul, coeff_C_mul, ← sub_eq_zero, ← mul_sub] at hcut
  have hz := eq_zero_of_one_sub_T_mul_eq_zero _ hcut
  rwa [sub_eq_zero] at hz

private lemma pentagonalSeries_pow_five_int :
    pentagonalSeries ℤ ^ 5 =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * quinticThetaSeries ℤ := by
  set P := pentagonalSeries ℤ
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)
  set Qodd := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))
  have hcore : P ^ 3 * (E2 * Qodd ^ 2) = E2 * quinticThetaSeries ℤ := by
    ext d; set N := 2 * d + 3
    let ev1 : LP →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
    have hev1 := congrArg ev1 (coeff_A1_cutoff_mul_B_cutoff d N le_rfl)
    rw [← coeff_map, ← coeff_map] at hev1
    have hmap_L : map ev1
        (qPochhammer (X : LP⟦X⟧) X N *
          (∏ i ∈ Finset.range (N - 1), (1 - C (T 1) * (X : LP⟦X⟧) ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 - C (T (-1)) * (X : LP⟦X⟧) ^ (i + 1))) *
          ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
            (∏ i ∈ Finset.range N, (1 - C (T 2) * (X : LP⟦X⟧) ^ (2 * i + 1))) *
            (∏ i ∈ Finset.range N, (1 - C (T (-2)) * (X : LP⟦X⟧) ^ (2 * i + 1))))) =
        (qPochhammer (X : ℤ⟦X⟧) X N * qPochhammer X X (N - 1) * qPochhammer X X N) *
          ((∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1)))) *
            (∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1))) ^ 2) := by
      simp only [map_mul, map_X, map_prod, map_sub, map_one, map_C, map_pow,
        qPochhammer_self_eq_prod_range, sq, ev1, LaurentPolynomial.eval₂_T, one_zpow,
        Units.val_one, one_mul, mul_assoc]
    have hmap_R : map ev1
        ((∏ i ∈ Finset.range N, (1 - (X : LP⟦X⟧) ^ (2 * (i + 1)))) *
          ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
            C (quinticFactor k) * (X : LP⟦X⟧) ^ pentagonal k) =
        (∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1)))) *
          ∑ k ∈ Finset.Icc (-(d : ℤ)) d, C (1 - 6 * k : ℤ) * (X : ℤ⟦X⟧) ^ pentagonal k := by
      simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_X, map_sum, map_C]
      congr 2; funext k; rw [eval1_quinticFactor, map_sub, map_one, map_mul]
    have hdE2 := X_pow_dvd_expand_two_sub_prod (R := ℤ) d N (by omega)
    have hdQodd : (X : ℤ⟦X⟧) ^ (d + 1) ∣
        Qodd - ∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1)) := by
      have h := X_pow_dvd_tprod_one_sub_C_mul_X_pow (1 : ℤ) (fun i ↦ 2 * i + 1)
        (fun i ↦ by omega) d N (by omega)
      simpa only [map_one, one_mul] using h
    have hdQ : (X : ℤ⟦X⟧) ^ (d + 1) ∣ quinticThetaSeries ℤ -
        ∑ k ∈ Finset.Icc (-(d : ℤ)) d, C (1 - 6 * k : ℤ) * (X : ℤ⟦X⟧) ^ pentagonal k := by
      rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
      by_cases hpen : e ∈ Set.range pentagonal
      · obtain ⟨k0, hk0⟩ := hpen
        have hk0_mem : k0 ∈ Finset.Icc (-(d : ℤ)) d := by
          have := pentagonal_le_self_abs k0; rw [Finset.mem_Icc]; omega
        rw [← hk0, coeff_quinticThetaSeries_pentagonal, Finset.sum_eq_single k0]
        · rw [coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; simp
        · intro k _ hne; rw [coeff_C_mul_X_pow, ite_eq_right_iff]
          intro h; exact absurd (pentagonal_injective h.symm) hne
        · intro hnot; exact absurd hk0_mem hnot
      · rw [coeff_quinticThetaSeries_eq_zero ℤ hpen, Finset.sum_eq_zero]; intro k _
        rw [coeff_C_mul_X_pow, ite_eq_right_iff]; intro h; exact absurd ⟨k, h.symm⟩ hpen
    have hdL : (X : ℤ⟦X⟧) ^ (d + 1) ∣ P ^ 3 * (E2 * Qodd ^ 2) -
        (qPochhammer (X : ℤ⟦X⟧) X N * qPochhammer X X (N - 1) * qPochhammer X X N) *
          ((∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1)))) *
            (∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1))) ^ 2) := by
      have hPN := X_pow_dvd_pentagonalSeries_sub_qPochhammer (R := ℤ) d N (by omega)
      have hPN1 := X_pow_dvd_pentagonalSeries_sub_qPochhammer (R := ℤ) d (N - 1) (by omega)
      rw [pow_succ (P : ℤ⟦X⟧) 2, sq (P : ℤ⟦X⟧), sq Qodd, sq (∏ i ∈ Finset.range N, _)]
      exact dvd_mul_congr (dvd_mul_congr (dvd_mul_congr hPN hPN1) hPN)
        (dvd_mul_congr hdE2 (dvd_mul_congr hdQodd hdQodd))
    rw [hmap_L, hmap_R] at hev1
    rw [coeff_eq_of_X_pow_dvd_sub hdL, coeff_eq_of_X_pow_dvd_sub (dvd_mul_congr hdE2 hdQ), hev1]
  have hmulE2 := congrArg (· * E2) hcore
  have hPQ : Qodd * E2 = P := tprod_one_sub_odd_mul_expand_two
  calc P ^ 5 = P ^ 3 * (Qodd * E2) ^ 2 := by rw [hPQ]; ring
    _ = P ^ 3 * (E2 * Qodd ^ 2) * E2 := by ring
    _ = E2 * quinticThetaSeries ℤ * E2 := hmulE2
    _ = E2 ^ 2 * quinticThetaSeries ℤ := by ring

/-- **Euler's pentagonal fifth-power identity**: over any commutative ring `R`,
$(X; X)_\infty^5 = (X^2; X^2)_\infty^2 \sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$. -/
theorem pentagonalSeries_pow_five_eq_expand_two_sq_mul_quinticThetaSeries
    (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 5 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 * quinticThetaSeries R := by
  have hint := pentagonalSeries_pow_five_int
  have hmap := congrArg (map (Int.castRingHom R)) hint
  simpa only [map_pow, map_mul, map_expand, map_pentagonalSeries, map_quinticThetaSeries] using hmap

end QuintupleProof

/-! ### Part 3: Signed Pentagonal and Theta Identities -/

section ClassicalThetaIdentities

/-- Signed pentagonal product identity:
`signedPentagonalSeries R * pentagonalSeries R * expand 4 _ (pentagonalSeries R) =
  expand 2 _ (pentagonalSeries R) ^ 3`. -/
theorem signedPentagonalSeries_mul_pentagonalSeries_mul_expand_four
    (R : Type*) [CommRing R] :
    signedPentagonalSeries R * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hS : signedPentagonalSeries R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * E2 := by
    rw [signedPentagonalSeries_def, tprod_one_add_odd_mul_expand_two]
  have hP : pentagonalSeries R = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E2 :=
    (tprod_one_sub_odd_mul_expand_two (R := R)).symm
  calc signedPentagonalSeries R * pentagonalSeries R * E4
      = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E4) * E2 ^ 2 := by rw [hS, hP]; ring
    _ = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) * E4) * E2 ^ 2 := by
        rw [tprod_one_add_odd_mul_tprod_one_sub_odd]
    _ = E2 ^ 3 := by rw [tprod_one_sub_four_add_two_mul_expand_four]; ring

/-- Quadratic pentagonal identity $(X; X)_\infty^2 = \varphi(-X) (X^2; X^2)_\infty$ in `R⟦X⟧`. -/
theorem pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two
    (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 =
      rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  have hP : pentagonalSeries R = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E2 :=
    (tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have hphi : rescale (-1) (ramanujanPhi R) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 * E2 := rescale_neg_one_ramanujanPhi_eq_tprod
  calc pentagonalSeries R ^ 2
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 * E2) * E2 := by rw [hP]; ring
    _ = rescale (-1) (ramanujanPhi R) * E2 := by rw [hphi]

/-- Dilated pentagonal identity $(X^2; X^2)_\infty^2 = \varphi(-X^2) (X^4; X^4)_\infty$ in
`R⟦X⟧`. -/
theorem expand_two_pentagonalSeries_sq_eq_expand_two_phi_mul_expand_four
    (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have h := congrArg (expand 2 (NeZero.ne 2))
    (pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two R)
  rw [map_pow, map_mul, expand_expand_eq] at h
  exact h

end ClassicalThetaIdentities

/-! ### Part 4: Freshman's Dream Prime-Power Congruences -/

section FreshmanCongruences

private lemma charP_powerSeries_zmod (p : ℕ) : CharP ((ZMod p)⟦X⟧) p :=
  ⟨fun k ↦ by
    rw [← map_natCast C, ← CharP.cast_eq_zero_iff (ZMod p) p]
    exact ⟨fun h ↦ by simpa using congrArg constantCoeff h, fun h ↦ by simp [h]⟩⟩

private lemma expand_pentagonalSeries_pow_prime_zmod {p l : ℕ} (hp : p.Prime)
    [TopologicalSpace (ZMod p)] [T2Space (ZMod p)] (hl : l ≠ 0) :
    expand l hl (pentagonalSeries (ZMod p)) ^ p =
      expand (l * p) (mul_ne_zero hl hp.ne_zero) (pentagonalSeries (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hch : CharP ((ZMod p)⟦X⟧) p := charP_powerSeries_zmod p
  rw [expand_pentagonalSeries_eq_tprod, expand_pentagonalSeries_eq_tprod]
  ext d; set N := d + 1
  have hP1 := X_pow_dvd_tprod_one_sub_C_mul_X_pow (1 : ZMod p) (fun n ↦ l * (n + 1))
    (fun n ↦ Nat.le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)))
    d N le_rfl
  simp only [map_one, one_mul] at hP1
  have hP2 := X_pow_dvd_tprod_one_sub_C_mul_X_pow (1 : ZMod p) (fun n ↦ l * p * (n + 1))
    (fun n ↦ Nat.le_trans (Nat.le_succ n)
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mul_ne_zero hl hp.ne_zero))))
    d N le_rfl
  simp only [map_one, one_mul] at hP2
  have hfin : (∏ n ∈ Finset.range N, (1 - (X : (ZMod p)⟦X⟧) ^ (l * (n + 1)))) ^ p =
      ∏ n ∈ Finset.range N, (1 - (X : (ZMod p)⟦X⟧) ^ (l * p * (n + 1))) := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [sub_pow_char, one_pow, ← pow_mul, mul_right_comm l (n + 1) p]
  rw [coeff_eq_of_X_pow_dvd_sub (hP1.trans (sub_dvd_pow_sub_pow _ _ p)),
    coeff_eq_of_X_pow_dvd_sub hP2, hfin]

/-- Freshman's Dream congruence modulo prime `p`:
`expand l (pentagonalSeries ℤ) ^ p ≡ expand (l * p) (pentagonalSeries ℤ) (mod p)`. -/
theorem expand_pentagonalSeries_pow_prime_mod {p l : ℕ} (hp : p.Prime) (hl : l ≠ 0) :
    map (Int.castRingHom (ZMod p)) (expand l hl (pentagonalSeries ℤ) ^ p) =
      map (Int.castRingHom (ZMod p))
        (expand (l * p) (mul_ne_zero hl hp.ne_zero) (pentagonalSeries ℤ)) := by
  let : TopologicalSpace (ZMod p) := ⊥
  have : DiscreteTopology (ZMod p) := ⟨rfl⟩
  rw [map_pow, map_expand, map_expand, map_pentagonalSeries]
  exact expand_pentagonalSeries_pow_prime_zmod hp hl

/-- Lifting a congruence modulo `m` to a `p`-th power congruence modulo `m * p` when `p` is prime
and `p ∣ m`. -/
theorem map_intCastRingHom_zmod_pow_prime_of_eq {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    {f g : ℤ⟦X⟧}
    (h : map (Int.castRingHom (ZMod m)) f = map (Int.castRingHom (ZMod m)) g) :
    map (Int.castRingHom (ZMod (m * p))) (f ^ p) =
      map (Int.castRingHom (ZMod (m * p))) (g ^ p) := by
  have hdvd : ∀ n : ℕ, (m : ℤ) ∣ coeff n (f - g) := fun n ↦ by
    have hn := congrArg (coeff n) h; rw [coeff_map, coeff_map] at hn
    simp only [eq_intCast] at hn; rw [map_sub]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hn.symm
  let q : ℤ⟦X⟧ := mk fun n ↦ coeff n (f - g) / (m : ℤ)
  have hfg : f - g = C (m : ℤ) * q := by
    ext n; rw [coeff_C_mul, coeff_mk]; exact (Int.mul_ediv_cancel' (hdvd n)).symm
  have hdvd_pow : (m * p : ℤ) ∣ (m : ℤ) ^ p := by
    have hmp : m * p ∣ m ^ p := calc
      m * p ∣ m * m := mul_dvd_mul_left m hpm
      _ = m ^ 2 := (sq m).symm
      _ ∣ m ^ p := pow_dvd_pow m hp.two_le
    exact_mod_cast hmp
  have h1 : C ((m * p : ℕ) : ℤ) ∣ (f - g) ^ p := by
    rw [hfg, mul_pow, ← map_pow]; obtain ⟨c, hc⟩ := hdvd_pow
    exact ⟨C c * q ^ p, by push_cast; rw [hc, map_mul]; ring⟩
  have h2 : C ((m * p : ℕ) : ℤ) ∣ (p : ℤ⟦X⟧) * (f - g) := by
    rw [hfg]; refine ⟨q, ?_⟩
    rw [← map_natCast C p, ← mul_assoc, ← map_mul]; simp [mul_comm]
  have hdvd_diff := hp.dvd_add_pow_sub_pow_of_dvd (f - g) g h1 h2
  rw [sub_add_cancel] at hdvd_diff
  ext n; rw [coeff_map, coeff_map]; simp only [eq_intCast]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨r, hr⟩ := hdvd_diff; have hrn := congrArg (coeff n) hr
  rw [map_sub, coeff_C_mul] at hrn; push_cast at hrn ⊢
  exact ⟨-(coeff n r), by linarith⟩

private lemma map_intCastRingHom_zmod_of_dvd {a b : ℕ} (hab : a ∣ b) {f g : ℤ⟦X⟧}
    (h : map (Int.castRingHom (ZMod b)) f = map (Int.castRingHom (ZMod b)) g) :
    map (Int.castRingHom (ZMod a)) f = map (Int.castRingHom (ZMod a)) g := by
  ext n; have hn := congrArg (coeff n) h
  rw [coeff_map, coeff_map] at hn ⊢; simp only [eq_intCast] at hn ⊢
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hn ⊢
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hab) hn

/-- Prime-power Freshman's Dream congruence modulo `p ^ k` (`1 ≤ k`):
`expand l (pentagonalSeries ℤ) ^ p ^ k ≡ expand (l * p) (pentagonalSeries ℤ) ^ p ^ (k - 1)
(mod p ^ k)`. -/
theorem expand_pentagonalSeries_pow_prime_pow_mod {p k l : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hl : l ≠ 0) :
    map (Int.castRingHom (ZMod (p ^ k))) (expand l hl (pentagonalSeries ℤ) ^ p ^ k) =
      map (Int.castRingHom (ZMod (p ^ k)))
        (expand (l * p) (mul_ne_zero hl hp.ne_zero) (pentagonalSeries ℤ) ^ p ^ (k - 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa only [pow_one, Nat.sub_self, pow_zero] using
      map_intCastRingHom_zmod_of_dvd (dvd_of_eq (pow_one p))
        (expand_pentagonalSeries_pow_prime_mod hp hl)
  | succ k hk ih =>
    have hstep := map_intCastRingHom_zmod_pow_prime_of_eq hp
      (dvd_pow_self p (by omega : k ≠ 0)) ih
    have hstep' := map_intCastRingHom_zmod_of_dvd (dvd_of_eq (pow_succ p k).symm) hstep
    rw [← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ] at hstep'
    rwa [show k - 1 + 1 = k + 1 - 1 by omega] at hstep'

/-- Iterated prime-power Freshman's Dream congruence modulo `p ^ (k - s + 1)` (`s ≤ k`):
`expand l (pentagonalSeries ℤ) ^ (p ^ k * m) ≡
  expand (l * p ^ s) (pentagonalSeries ℤ) ^ (p ^ (k - s) * m) (mod p ^ (k - s + 1))`. -/
theorem expand_pentagonalSeries_pow_prime_pow_mul_mod {p k l s : ℕ} (m : ℕ) (hp : p.Prime)
    (hl : l ≠ 0) (hsk : s ≤ k) :
    map (Int.castRingHom (ZMod (p ^ (k - s + 1))))
        (expand l hl (pentagonalSeries ℤ) ^ (p ^ k * m)) =
      map (Int.castRingHom (ZMod (p ^ (k - s + 1))))
        (expand (l * p ^ s) (mul_ne_zero hl (pow_ne_zero s hp.ne_zero))
          (pentagonalSeries ℤ) ^ (p ^ (k - s) * m)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hih := map_intCastRingHom_zmod_of_dvd
      (pow_dvd_pow p (by omega : k - (s + 1) + 1 ≤ k - s + 1)) (ih (by omega))
    have hstep := expand_pentagonalSeries_pow_prime_pow_mod (l := l * p ^ s) hp
      (by omega : 1 ≤ k - (s + 1) + 1) (mul_ne_zero hl (pow_ne_zero s hp.ne_zero))
    have hpow := congrArg (· ^ m) hstep
    rw [← RingHom.map_pow, ← RingHom.map_pow, ← pow_mul, ← pow_mul] at hpow
    have he1 : p ^ (k - (s + 1) + 1) * m = p ^ (k - s) * m := by
      rw [show k - (s + 1) + 1 = k - s by omega]
    have he2 : p ^ (k - (s + 1) + 1 - 1) * m = p ^ (k - (s + 1)) * m := by
      rw [show k - (s + 1) + 1 - 1 = k - (s + 1) by omega]
    rw [he1, he2] at hpow
    refine hih.trans (hpow.trans ?_)
    congr 2
    exact expand_congr_arg _ _ (by ring) _

end FreshmanCongruences

/-! ### Part 5: Concrete Low-Coefficient Witness -/

section Witnesses

/-- Non-vacuity witness: the first four coefficients of `PowerSeries.quinticThetaSeries R` are
`1, -5, 7, 0`. -/
theorem quinticThetaSeries_low_coeffs (R : Type*) [CommRing R] :
    coeff 0 (quinticThetaSeries R) = 1 ∧ coeff 1 (quinticThetaSeries R) = -5 ∧
      coeff 2 (quinticThetaSeries R) = 7 ∧ coeff 3 (quinticThetaSeries R) = 0 := by
  refine ⟨by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_quinticThetaSeries], ?_, ?_, ?_⟩
  · have h := coeff_quinticThetaSeries_pentagonal R 1
    rw [show pentagonal 1 = 1 by rw [pentagonal_def]; norm_num] at h
    rw [h]; push_cast; ring
  · have h := coeff_quinticThetaSeries_pentagonal_neg R 1
    rw [show pentagonal (-1) = 2 by rw [pentagonal_def]; norm_num] at h
    rw [h]; push_cast; ring
  · refine coeff_quinticThetaSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_
    have h2 := two_mul_natCast_pentagonal k; rw [hk] at h2
    have hk4 : k.natAbs ≤ 3 := (pentagonal_le_self_abs k).trans_eq hk
    rcases Int.natAbs_eq k with hpos | hneg <;>
      · have : k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Witnesses

end PowerSeries
