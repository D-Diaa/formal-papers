module

public import PaperLib.Analysis.HigherOrderSelfAdjoint.Basic
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Bézout Power Recovery for Higher-Order Self-Adjoint Operators and Isometries

Given positive integer exponents `r, s ≥ 1` and orders `m, l : ℕ`, we compute the monic greatest
common divisor and Bézout identity for the cyclotomic power polynomials `(X ^ r - 1) ^ m` and
`(X ^ s - 1) ^ l`, showing that their monic greatest common divisor in `ℂ[X]` is
`(X ^ Nat.gcd r s - 1) ^ min m l`. Evaluating this polynomial Bézout identity at elementary
operators on `H →L[ℂ] H` yields power-descent theorems for `m`-isometries (unconditionally) and
for `m`-self-adjoint and odd-power skew `m`-self-adjoint operators (under invertibility of `T`),
together with consecutive-power corollaries and the `2 × 2` Jordan sharpness witness showing that
invertibility cannot be dropped in the `m`-self-adjoint case.

## Main declarations

* `Polynomial.dvd_X_pow_sub_one_pow_and_iff`, `Polynomial.exists_bezout_X_pow_sub_one_pow`,
  `Polynomial.gcd_X_pow_sub_one_pow`, `Polynomial.associated_gcd_X_pow_sub_one_pow`: universal
  divisibility, Bézout identity, monic `gcd` formula, and `EuclideanDomain.gcd` association for
  `(X ^ r - 1) ^ m` and `(X ^ s - 1) ^ l`.
* `ContinuousLinearMap.IsMIsometry.pow_gcd`, `ContinuousLinearMap.IsMIsometry.of_pow_coprime`,
  `ContinuousLinearMap.IsMIsometry.of_pow_and_pow_succ`: unconditional Bézout power recovery for
  `m`-isometries.
* `ContinuousLinearMap.IsMSelfAdjoint.pow_gcd`,
  `ContinuousLinearMap.IsMSelfAdjoint.of_pow_coprime`,
  `ContinuousLinearMap.IsMSelfAdjoint.of_pow_and_pow_succ`,
  `ContinuousLinearMap.IsSkewMSelfAdjoint.pow_gcd_of_odd`: Bézout power recovery for invertible
  `m`-self-adjoint and odd-exponent skew `m`-self-adjoint operators.
* `ContinuousLinearMap.isMSelfAdjoint_one_jordanNilpotentTwo_sq_and_cube`,
  `ContinuousLinearMap.not_isUnit_jordanNilpotentTwo`: necessity of invertibility for consecutive
  powers of `m`-self-adjoint operators witnessed by `jordanNilpotentTwo`.
-/

public section

noncomputable section

open scoped Polynomial

namespace Polynomial

/-! ## Greatest common divisor and Bézout identity for cyclotomic power polynomials -/

section CyclotomicGCD

private lemma sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    x - 1 ∣ x ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : x ^ (k + 1) - 1 = x * (x ^ k - 1) + (x - 1) := by rw [pow_succ']; ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih x) dvd_rfl

private lemma X_pow_sub_one_dvd_of_dvd {R : Type*} [CommRing R] {d n : ℕ} (hdn : d ∣ n) :
    (X ^ d - 1 : R[X]) ∣ X ^ n - 1 := by
  rcases hdn with ⟨k, rfl⟩
  rw [pow_mul]
  exact sub_one_dvd_pow_sub_one (X ^ d) k

private lemma X_pow_sub_one_dvd_sub_mod (R : Type*) [CommRing R] (r s : ℕ) :
    (X ^ r - 1 : R[X]) ∣ (X ^ s - 1) - (X ^ (s % r) - 1) := by
  have hs : (X : R[X]) ^ s = (X ^ r) ^ (s / r) * X ^ (s % r) := by
    conv_lhs => rw [← Nat.div_add_mod s r]
    rw [pow_add, pow_mul]
  have h : (X ^ s - 1 : R[X]) - (X ^ (s % r) - 1) =
      X ^ (s % r) * ((X ^ r) ^ (s / r) - 1) := by
    rw [hs]; ring
  rw [h]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one (X ^ r) (s / r)) _

private lemma exists_bezout_X_pow_sub_one (R : Type*) [CommRing R] (r s : ℕ) :
    ∃ u v : R[X], u * (X ^ r - 1) + v * (X ^ s - 1) = X ^ Nat.gcd r s - 1 := by
  induction r, s using Nat.gcd.induction with
  | H0 s => exact ⟨0, 1, by simp⟩
  | H1 r s _ ih =>
    obtain ⟨u, v, huv⟩ := ih
    obtain ⟨w, hw⟩ := X_pow_sub_one_dvd_sub_mod R r s
    refine ⟨v - u * w, u, ?_⟩
    have hrem : (X ^ (s % r) - 1 : R[X]) = (X ^ s - 1) - (X ^ r - 1) * w := by
      calc (X ^ (s % r) - 1 : R[X])
          = (X ^ s - 1) - ((X ^ s - 1) - (X ^ (s % r) - 1)) := by ring
        _ = (X ^ s - 1) - (X ^ r - 1) * w := by rw [hw]
    calc (v - u * w) * (X ^ r - 1) + u * (X ^ s - 1)
        = u * ((X ^ s - 1) - (X ^ r - 1) * w) + v * (X ^ r - 1) := by ring
      _ = u * (X ^ (s % r) - 1) + v * (X ^ r - 1) := by rw [← hrem]
      _ = X ^ Nat.gcd r s - 1 := by rw [huv, ← Nat.gcd_rec]

private lemma isCoprime_X_pow_sub_one_derivative {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    IsCoprime (X ^ n - 1 : K[X]) (derivative (X ^ n - 1)) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX : X * (X : K[X]) ^ (n - 1) = X ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  refine ⟨-1, C (n : K)⁻¹ * X, ?_⟩
  rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero]
  calc (-1 : K[X]) * (X ^ n - 1) + C (n : K)⁻¹ * X * (C (n : K) * X ^ (n - 1))
      = -(X ^ n - 1) + (C (n : K)⁻¹ * C (n : K)) * (X * X ^ (n - 1)) := by ring
    _ = -(X ^ n - 1) + 1 * X ^ n := by rw [← C_mul, inv_mul_cancel₀ hn0, C_1, hX]
    _ = 1 := by ring

private lemma isCoprime_of_isCoprime_mul_derivative {R : Type*} [CommRing R] {g h : R[X]}
    (hc : IsCoprime (g * h) (derivative (g * h))) : IsCoprime g h := by
  obtain ⟨u, v, huv⟩ := hc
  rw [derivative_mul] at huv
  refine ⟨u * h + v * derivative h, v * derivative g, ?_⟩
  calc (u * h + v * derivative h) * g + v * derivative g * h
      = u * (g * h) + v * (derivative g * h + g * derivative h) := by ring
    _ = 1 := huv

private lemma exists_bezout_X_pow_sub_one_pow_le {K : Type*} [Field K] [CharZero K]
    {r s : ℕ} (hr : 1 ≤ r) {m l : ℕ} (hml : m ≤ l) :
    ∃ p q : K[X], p * (X ^ r - 1) ^ m + q * (X ^ s - 1) ^ l =
      (X ^ Nat.gcd r s - 1) ^ m := by
  let t := Nat.gcd r s
  have ht0 : t ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have hft_ne : (X ^ t - 1 : K[X]) ≠ 0 := (monic_X_pow_sub_one ht0).ne_zero
  obtain ⟨gr, hgr⟩ := X_pow_sub_one_dvd_of_dvd (R := K) (Nat.gcd_dvd_left r s)
  obtain ⟨gs, hgs⟩ := X_pow_sub_one_dvd_of_dvd (R := K) (Nat.gcd_dvd_right r s)
  obtain ⟨u, v, huv⟩ := exists_bezout_X_pow_sub_one K r s
  have hcop_gr_gs : IsCoprime gr gs := by
    refine ⟨u, v, mul_left_cancel₀ hft_ne ?_⟩
    calc (X ^ t - 1) * (u * gr + v * gs)
        = u * ((X ^ t - 1) * gr) + v * ((X ^ t - 1) * gs) := by ring
      _ = u * (X ^ r - 1) + v * (X ^ s - 1) := by rw [← hgr, ← hgs]
      _ = (X ^ t - 1) * 1 := by rw [huv, mul_one]
  have hcop_gr_ft : IsCoprime gr (X ^ t - 1) := by
    have hmul : gr * (X ^ t - 1) = X ^ r - 1 := by rw [mul_comm, ← hgr]
    exact isCoprime_of_isCoprime_mul_derivative (hmul ▸ isCoprime_X_pow_sub_one_derivative hr)
  have hcop_pow : IsCoprime (gr ^ m) (gs ^ l * (X ^ t - 1) ^ (l - m)) :=
    ((hcop_gr_gs.pow_right.mul_right hcop_gr_ft.pow_right)).pow_left
  obtain ⟨p, q, hpq⟩ := hcop_pow
  refine ⟨p, q, ?_⟩
  have hfr_m : (X ^ r - 1 : K[X]) ^ m = gr ^ m * (X ^ t - 1) ^ m := by
    rw [hgr, mul_pow, mul_comm]
  have hfs_l : (X ^ s - 1 : K[X]) ^ l =
      (gs ^ l * (X ^ t - 1) ^ (l - m)) * (X ^ t - 1) ^ m := by
    calc (X ^ s - 1 : K[X]) ^ l
        = gs ^ l * (X ^ t - 1) ^ l := by rw [hgs, mul_pow, mul_comm]
      _ = gs ^ l * ((X ^ t - 1) ^ (l - m) * (X ^ t - 1) ^ m) := by
          rw [← pow_add, Nat.sub_add_cancel hml]
      _ = (gs ^ l * (X ^ t - 1) ^ (l - m)) * (X ^ t - 1) ^ m := by ring
  calc p * (X ^ r - 1) ^ m + q * (X ^ s - 1) ^ l
      = (p * gr ^ m + q * (gs ^ l * (X ^ t - 1) ^ (l - m))) * (X ^ t - 1) ^ m := by
        rw [hfr_m, hfs_l]; ring
    _ = (X ^ t - 1) ^ m := by rw [hpq, one_mul]

private lemma exists_bezout_X_pow_sub_one_pow_field (K : Type*) [Field K] [CharZero K]
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (m l : ℕ) :
    ∃ p q : K[X], p * (X ^ r - 1) ^ m + q * (X ^ s - 1) ^ l =
      (X ^ Nat.gcd r s - 1) ^ min m l := by
  rcases le_total m l with hml | hlm
  · rw [min_eq_left hml]
    exact exists_bezout_X_pow_sub_one_pow_le hr hml
  · rw [min_eq_right hlm, Nat.gcd_comm]
    obtain ⟨p, q, hpq⟩ := exists_bezout_X_pow_sub_one_pow_le (K := K) hs hlm
    exact ⟨q, p, by rw [add_comm, hpq]⟩

/-- Over a field `K` of characteristic zero, a polynomial divides both `(X ^ r - 1) ^ m` and
`(X ^ s - 1) ^ l` (`1 ≤ r`, `1 ≤ s`) if and only if it divides
`(X ^ Nat.gcd r s - 1) ^ min m l`. -/
theorem dvd_X_pow_sub_one_pow_and_iff {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (m l : ℕ) (d : K[X]) :
    d ∣ (X ^ r - 1) ^ m ∧ d ∣ (X ^ s - 1) ^ l ↔
      d ∣ (X ^ Nat.gcd r s - 1) ^ min m l := by
  constructor
  · rintro ⟨hdr, hds⟩
    obtain ⟨p, q, hpq⟩ := exists_bezout_X_pow_sub_one_pow_field K hr hs m l
    rw [← hpq]
    exact dvd_add (dvd_mul_of_dvd_right hdr p) (dvd_mul_of_dvd_right hds q)
  · intro hd
    have hdr : (X ^ Nat.gcd r s - 1 : K[X]) ^ min m l ∣ (X ^ r - 1) ^ m :=
      (pow_dvd_pow_of_dvd (X_pow_sub_one_dvd_of_dvd (Nat.gcd_dvd_left r s)) (min m l)).trans
        (pow_dvd_pow _ (Nat.min_le_left m l))
    have hds : (X ^ Nat.gcd r s - 1 : K[X]) ^ min m l ∣ (X ^ s - 1) ^ l :=
      (pow_dvd_pow_of_dvd (X_pow_sub_one_dvd_of_dvd (Nat.gcd_dvd_right r s)) (min m l)).trans
        (pow_dvd_pow _ (Nat.min_le_right m l))
    exact ⟨hd.trans hdr, hd.trans hds⟩

/-- Bézout's identity for cyclotomic power polynomials in `ℂ[X]`: for `r, s ≥ 1` and `m, l : ℕ`,
there exist `p, q : ℂ[X]` with
`p * (X ^ r - 1) ^ m + q * (X ^ s - 1) ^ l = (X ^ Nat.gcd r s - 1) ^ min m l`. -/
theorem exists_bezout_X_pow_sub_one_pow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (m l : ℕ) :
    ∃ p q : ℂ[X], p * (X ^ r - 1) ^ m + q * (X ^ s - 1) ^ l =
      (X ^ Nat.gcd r s - 1) ^ min m l :=
  exists_bezout_X_pow_sub_one_pow_field ℂ hr hs m l

/-- In `ℂ[X]`, the monic greatest common divisor of `(X ^ r - 1) ^ m` and `(X ^ s - 1) ^ l`
(`1 ≤ r`, `1 ≤ s`) equals `(X ^ Nat.gcd r s - 1) ^ min m l`. -/
theorem gcd_X_pow_sub_one_pow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (m l : ℕ) :
    gcd ((X ^ r - 1 : ℂ[X]) ^ m) ((X ^ s - 1) ^ l) =
      (X ^ Nat.gcd r s - 1) ^ min m l := by
  have ht0 : Nat.gcd r s ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have hmonic : ((X ^ Nat.gcd r s - 1 : ℂ[X]) ^ min m l).Monic :=
    (monic_X_pow_sub_one ht0).pow (min m l)
  have hdvd₁ : gcd ((X ^ r - 1 : ℂ[X]) ^ m) ((X ^ s - 1) ^ l) ∣
      (X ^ Nat.gcd r s - 1) ^ min m l :=
    (dvd_X_pow_sub_one_pow_and_iff hr hs m l _).mp ⟨gcd_dvd_left _ _, gcd_dvd_right _ _⟩
  obtain ⟨hd_r, hd_s⟩ := (dvd_X_pow_sub_one_pow_and_iff hr hs m l
    ((X ^ Nat.gcd r s - 1 : ℂ[X]) ^ min m l)).mpr dvd_rfl
  rw [gcd_eq_normalize hdvd₁ (dvd_gcd hd_r hd_s), hmonic.normalize_eq_self]

/-- In `ℂ[X]`, `EuclideanDomain.gcd ((X ^ r - 1) ^ m) ((X ^ s - 1) ^ l)` (`1 ≤ r`, `1 ≤ s`) is
associated to `(X ^ Nat.gcd r s - 1) ^ min m l`. -/
theorem associated_gcd_X_pow_sub_one_pow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (m l : ℕ) :
    Associated (EuclideanDomain.gcd ((X ^ r - 1 : ℂ[X]) ^ m) ((X ^ s - 1) ^ l))
      ((X ^ Nat.gcd r s - 1) ^ min m l) := by
  have hdvd₁ : EuclideanDomain.gcd ((X ^ r - 1 : ℂ[X]) ^ m) ((X ^ s - 1) ^ l) ∣
      (X ^ Nat.gcd r s - 1) ^ min m l :=
    (dvd_X_pow_sub_one_pow_and_iff hr hs m l _).mp
      ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩
  obtain ⟨hd_r, hd_s⟩ := (dvd_X_pow_sub_one_pow_and_iff hr hs m l
    ((X ^ Nat.gcd r s - 1 : ℂ[X]) ^ min m l)).mpr dvd_rfl
  exact associated_of_dvd_dvd hdvd₁ (EuclideanDomain.dvd_gcd hd_r hd_s)

end CyclotomicGCD

end Polynomial

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

/-! ## Bézout power recovery for `m`-isometries -/

section IsometryPowerRecovery

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma aeval_X_pow_sub_one_pow_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (M : E →L[ℂ] E) (q n : ℕ) :
    Polynomial.aeval M ((Polynomial.X ^ q - 1 : ℂ[X]) ^ n) = (M ^ q - 1) ^ n := by
  rw [map_pow, map_sub, map_pow, Polynomial.aeval_X, map_one]

/-- Bézout power recovery for `m`-isometries: if `T ^ r` is an `m`-isometry and `T ^ s` is an
`l`-isometry (`1 ≤ r`, `1 ≤ s`), then `T ^ Nat.gcd r s` is a `min m l`-isometry. -/
theorem IsMIsometry.pow_gcd {T : H →L[ℂ] H} {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {m l : ℕ} (hTr : (T ^ r).IsMIsometry m) (hTs : (T ^ s).IsMIsometry l) :
    (T ^ Nat.gcd r s).IsMIsometry (min m l) := by
  let M : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := elementaryMul (star T) T
  have hdefect : ∀ q n : ℕ, (T ^ q).mIsometryDefect n = ((M ^ q - 1) ^ n) 1 := fun q n ↦ by
    rw [mIsometryDefect_eq_elementaryMul_sub_one_pow, elementaryMul_pow, star_pow]
  rw [isMIsometry_iff_mIsometryDefect, hdefect] at hTr hTs ⊢
  obtain ⟨p, q, hpq⟩ := Polynomial.exists_bezout_X_pow_sub_one_pow hr hs m l
  have heval := congrArg (fun f : ℂ[X] ↦ (Polynomial.aeval M f) (1 : H →L[ℂ] H)) hpq
  simp only [map_add, map_mul, aeval_X_pow_sub_one_pow_apply, add_apply, mul_def, comp_apply]
    at heval
  rw [← heval, hTr, hTs, map_zero, map_zero, add_zero]

/-- If `T ^ r` is an `m`-isometry and `T ^ s` is an `l`-isometry for coprime positive exponents
`r, s ≥ 1`, then `T` is a `min m l`-isometry. -/
theorem IsMIsometry.of_pow_coprime {T : H →L[ℂ] H} {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hrs : Nat.Coprime r s) {m l : ℕ} (hTr : (T ^ r).IsMIsometry m)
    (hTs : (T ^ s).IsMIsometry l) : T.IsMIsometry (min m l) := by
  simpa [hrs.gcd_eq_one] using hTr.pow_gcd hr hs hTs

/-- If two consecutive positive powers `T ^ r` and `T ^ (r + 1)` (`1 ≤ r`) are `m`-isometries,
then `T` is an `m`-isometry. -/
theorem IsMIsometry.of_pow_and_pow_succ {T : H →L[ℂ] H} {r : ℕ} (hr : 1 ≤ r) {m : ℕ}
    (h1 : (T ^ r).IsMIsometry m) (h2 : (T ^ (r + 1)).IsMIsometry m) : T.IsMIsometry m := by
  have hcop : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r)
  simpa using h1.of_pow_coprime hr (by omega) hcop h2

end IsometryPowerRecovery

/-! ## Bézout power recovery for invertible `m`-self-adjoint and skew `m`-self-adjoint operators -/

section SelfAdjointPowerRecovery

private lemma isUnit_I_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : IsUnit T) : IsUnit (Complex.I • T) := by
  let u := hT.unit
  refine ⟨⟨Complex.I • (u : E →L[ℂ] E), (-Complex.I) • (↑u⁻¹ : E →L[ℂ] E), ?_, ?_⟩,
    congrArg (Complex.I • ·) hT.unit_spec⟩
  · rw [smul_mul_smul_comm, mul_neg, Complex.I_mul_I, neg_neg, one_smul, Units.mul_inv]
  · rw [smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_smul, Units.inv_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isMSelfAdjoint_neg_one_pow_smul_iff {S : H →L[ℂ] H} (k m : ℕ) :
    (((-1 : ℂ) ^ k) • S).IsMSelfAdjoint m ↔ S.IsMSelfAdjoint m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', neg_one_mul, neg_smul, isMSelfAdjoint_neg_iff, ih]

private lemma isSkewMSelfAdjoint_pow_iff_of_odd {T : H →L[ℂ] H} {n : ℕ} (hn : Odd n) (m : ℕ) :
    (T ^ n).IsSkewMSelfAdjoint m ↔ ((Complex.I • T) ^ n).IsMSelfAdjoint m := by
  rcases hn with ⟨k, rfl⟩
  have hI : Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
    rw [pow_add, pow_one, pow_mul, Complex.I_sq]
  rw [smul_pow, hI, mul_smul, isMSelfAdjoint_neg_one_pow_smul_iff, isSkewMSelfAdjoint_iff]

/-- Bézout power recovery for invertible `m`-self-adjoint operators: if `T` is invertible in
`H →L[ℂ] H`, `T ^ r` is `m`-self-adjoint, and `T ^ s` is `l`-self-adjoint (`1 ≤ r`, `1 ≤ s`),
then `T ^ Nat.gcd r s` is `min m l`-self-adjoint. -/
theorem IsMSelfAdjoint.pow_gcd {T : H →L[ℂ] H} (hT : IsUnit T) {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) {m l : ℕ} (hTr : (T ^ r).IsMSelfAdjoint m)
    (hTs : (T ^ s).IsMSelfAdjoint l) : (T ^ Nat.gcd r s).IsMSelfAdjoint (min m l) := by
  let u := hT.unit
  have hu : (u : H →L[ℂ] H) = T := hT.unit_spec
  let R : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := elementaryMul 1 T
  let R_inv : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := elementaryMul 1 (↑u⁻¹ : H →L[ℂ] H)
  let A : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := elementaryMul (star T) (↑u⁻¹ : H →L[ℂ] H)
  have hu_comm : Commute T (↑u⁻¹ : H →L[ℂ] H) := by
    rw [← hu, commute_iff_eq, Units.mul_inv, Units.inv_mul]
  have hRA : Commute R A := commute_elementaryMul (Commute.one_left (star T)) hu_comm
  have hR_left_inv : R_inv * R = 1 := by
    ext X x
    simp only [R_inv, R, mul_apply_eq_comp, elementaryMul_apply_apply, one_def, id_apply]
    change X ((T * (↑u⁻¹ : H →L[ℂ] H)) x) = X x
    rw [← hu, Units.mul_inv]; rfl
  have hRA_mul : R * A = elementaryMul (star T) 1 := by
    ext X x
    simp only [R, A, mul_apply_eq_comp, elementaryMul_apply_apply, one_def, id_apply]
    change star T (X (((↑u⁻¹ : H →L[ℂ] H) * T) x)) = star T (X x)
    rw [← hu, Units.inv_mul]; rfl
  have hgen : ∀ q : ℕ, genDerivation (star (T ^ q)) (T ^ q) = R ^ q * (A ^ q - 1) := fun q ↦ by
    have hL : (R * A) ^ q = elementaryMul (star (T ^ q)) 1 := by
      rw [hRA_mul, elementaryMul_pow, star_pow, one_pow]
    have hRq : R ^ q = elementaryMul 1 (T ^ q) := by rw [elementaryMul_pow, one_pow]
    rw [mul_sub, mul_one, ← hRA.mul_pow, hL, hRq]
    ext X x
    simp only [genDerivation_apply_apply, sub_apply, elementaryMul_apply_apply, one_def, id_apply]
  have hdefect : ∀ q n : ℕ,
      (T ^ q).mSelfAdjointDefect n = (R ^ (q * n)) (((A ^ q - 1) ^ n) 1) := fun q n ↦ by
    have hcomm_qn : Commute (R ^ q) (A ^ q - 1) :=
      ((hRA.pow_left q).pow_right q).sub_right (Commute.one_right _)
    rw [mSelfAdjointDefect_eq_genDerivation_pow, hgen q, hcomm_qn.mul_pow, ← pow_mul, mul_def,
      comp_apply]
  have hR_pow_inj : ∀ k : ℕ, ∀ X : H →L[ℂ] H, (R ^ k) X = 0 → X = 0 := by
    intro k X hX
    induction k with
    | zero => simpa using hX
    | succ k ih =>
      apply ih
      have hstep := congrArg R_inv hX
      rw [pow_succ', mul_def, comp_apply, ← comp_apply, ← mul_def, hR_left_inv, one_def, id_apply,
        map_zero] at hstep
      exact hstep
  rw [isMSelfAdjoint_iff, hdefect] at hTr hTs ⊢
  have hAr : ((A ^ r - 1) ^ m) 1 = 0 := hR_pow_inj (r * m) _ hTr
  have hAs : ((A ^ s - 1) ^ l) 1 = 0 := hR_pow_inj (s * l) _ hTs
  obtain ⟨p, q, hpq⟩ := Polynomial.exists_bezout_X_pow_sub_one_pow hr hs m l
  have heval := congrArg (fun f : ℂ[X] ↦ (Polynomial.aeval A f) (1 : H →L[ℂ] H)) hpq
  simp only [map_add, map_mul, aeval_X_pow_sub_one_pow_apply, add_apply, mul_def, comp_apply]
    at heval
  have hAt : ((A ^ Nat.gcd r s - 1) ^ min m l) 1 = 0 := by
    rw [← heval, hAr, hAs, map_zero, map_zero, add_zero]
  rw [hAt, map_zero]

/-- If `T` is invertible and `T ^ r`, `T ^ s` are `m`-self-adjoint and `l`-self-adjoint for
coprime positive exponents `r, s ≥ 1`, then `T` is `min m l`-self-adjoint. -/
theorem IsMSelfAdjoint.of_pow_coprime {T : H →L[ℂ] H} (hT : IsUnit T) {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : Nat.Coprime r s) {m l : ℕ}
    (hTr : (T ^ r).IsMSelfAdjoint m) (hTs : (T ^ s).IsMSelfAdjoint l) :
    T.IsMSelfAdjoint (min m l) := by
  simpa [hrs.gcd_eq_one] using hTr.pow_gcd hT hr hs hTs

/-- If `T` is invertible and two consecutive positive powers `T ^ r` and `T ^ (r + 1)` (`1 ≤ r`)
are `m`-self-adjoint, then `T` is `m`-self-adjoint. -/
theorem IsMSelfAdjoint.of_pow_and_pow_succ {T : H →L[ℂ] H} (hT : IsUnit T) {r : ℕ}
    (hr : 1 ≤ r) {m : ℕ} (h1 : (T ^ r).IsMSelfAdjoint m)
    (h2 : (T ^ (r + 1)).IsMSelfAdjoint m) : T.IsMSelfAdjoint m := by
  have hcop : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r)
  simpa using h1.of_pow_coprime hT hr (by omega) hcop h2

/-- Bézout power recovery for invertible skew `m`-self-adjoint operators at odd exponents: if `T`
is invertible, `r` and `s` are odd, `T ^ r` is skew `m`-self-adjoint, and `T ^ s` is skew
`l`-self-adjoint, then `T ^ Nat.gcd r s` is skew `min m l`-self-adjoint. -/
theorem IsSkewMSelfAdjoint.pow_gcd_of_odd {T : H →L[ℂ] H} (hT : IsUnit T) {r s : ℕ}
    (hr : Odd r) (hs : Odd s) {m l : ℕ} (hTr : (T ^ r).IsSkewMSelfAdjoint m)
    (hTs : (T ^ s).IsSkewMSelfAdjoint l) :
    (T ^ Nat.gcd r s).IsSkewMSelfAdjoint (min m l) := by
  have hr1 : 1 ≤ r := by rcases hr with ⟨k, rfl⟩; omega
  have hs1 : 1 ≤ s := by rcases hs with ⟨k, rfl⟩; omega
  have hodd_gcd : Odd (Nat.gcd r s) := hr.of_dvd_nat (Nat.gcd_dvd_left r s)
  rw [isSkewMSelfAdjoint_pow_iff_of_odd hr] at hTr
  rw [isSkewMSelfAdjoint_pow_iff_of_odd hs] at hTs
  rw [isSkewMSelfAdjoint_pow_iff_of_odd hodd_gcd]
  exact hTr.pow_gcd (isUnit_I_smul hT) hr1 hs1 hTs

end SelfAdjointPowerRecovery

/-! ## Necessity of invertibility for consecutive powers -/

section BenchmarkWitness

/-- Necessity of invertibility in consecutive-power recovery for `m`-self-adjoint operators:
`jordanNilpotentTwo ^ 2` and `jordanNilpotentTwo ^ 3` are both `1`-self-adjoint, whereas
`jordanNilpotentTwo` itself is not `1`-self-adjoint. -/
theorem isMSelfAdjoint_one_jordanNilpotentTwo_sq_and_cube :
    (jordanNilpotentTwo ^ 2).IsMSelfAdjoint 1 ∧
      (jordanNilpotentTwo ^ 3).IsMSelfAdjoint 1 ∧
      ¬ jordanNilpotentTwo.IsMSelfAdjoint 1 := by
  have h2 : (jordanNilpotentTwo ^ 2).IsMSelfAdjoint 1 := by
    rw [jordanNilpotentTwo_sq]
    exact isMSelfAdjoint_zero (le_refl 1)
  have h3 : (jordanNilpotentTwo ^ 3).IsMSelfAdjoint 1 := by
    have hcube : jordanNilpotentTwo ^ 3 = 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, jordanNilpotentTwo_sq, zero_mul]
    rw [hcube]
    exact isMSelfAdjoint_zero (le_refl 1)
  exact ⟨h2, h3, not_isMSelfAdjoint_one_jordanNilpotentTwo⟩

/-- The `2 × 2` Jordan nilpotent shift `jordanNilpotentTwo` is not invertible in
`EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
theorem not_isUnit_jordanNilpotentTwo : ¬ IsUnit jordanNilpotentTwo := by
  intro hu
  obtain ⟨h2, h3, hnot⟩ := isMSelfAdjoint_one_jordanNilpotentTwo_sq_and_cube
  exact hnot (h2.of_pow_and_pow_succ hu (by decide) h3)

end BenchmarkWitness

end ContinuousLinearMap

end
