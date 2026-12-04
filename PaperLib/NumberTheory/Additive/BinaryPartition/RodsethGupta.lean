module

public import PaperLib.NumberTheory.Additive.BinaryPartition.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Cartier

/-!
# Congruences of Rødseth–Gupta and Hirschhorn–Loxton, and the Churchhouse Valuation

This module establishes the classical $2$-adic arithmetic of the binary partition function $b(n)$
(`PaperLib.Nat.binaryPartition`):

1. **Modulo-$8$ generating series identities**: in `(ZMod 8)⟦X⟧`,
   `(1 - X) ^ 3 * (thueMorseSeries (ZMod 8)) ^ 2 = 1 + 3 * X`,
   `(1 - X) ^ 4 * (thueMorseSeries (ZMod 8)) ^ 2 = 1 + 2 * X + 5 * X ^ 2`, and
   `(binaryPartitionSeries (ZMod 8)) ^ 2 = 1 + 2 * X + 5 * X ^ 2`.
2. **Rødseth–Gupta congruence**: for all $s \ge 1$ and $n \in \mathbb{N}$,
   $2^{\lfloor (3s + 4) / 2 \rfloor} \mid b(2^{s+2} n) - b(2^s n)$, proved directly via the
   Cartier operator $\Lambda(G) = \mathcal{C}_2^0(r G)$ on $\mathbb{Z}\llbracket X \rrbracket$.
3. **Hirschhorn–Loxton congruences modulo $16$ and $32$**: exact formulas in `ZMod 32` and
   `ZMod 16` for $b(16n)$, $b(16n + 4)$, $b(16n + 12)$, $b(8n + 2)$, $b(8n + 6)$, and
   $b(16n + 8)$.
4. **Churchhouse $2$-adic valuation theorem and Thue–Morse second-difference formula**:
   for all $n \ge 2$, $(b(n)).\mathrm{factorization}\ 2$ is $2$ if $\lfloor n / 2 \rfloor$ has
   odd $2$-adic valuation and $1$ otherwise, equivalently $4 \mid b(n)$ iff
   $\mathrm{Odd}((n / 2).\mathrm{factorization}\ 2)$, and
   $2 \cdot v_2(b(n)) = |\varepsilon_{\mathrm{TM}}(n) - 2\varepsilon_{\mathrm{TM}}(n - 1) +
   \varepsilon_{\mathrm{TM}}(n - 2)|$.

## Main declarations

- `PaperLib.Nat.one_sub_X_pow_three_mul_thueMorseSeries_sq_zmod8`,
  `PaperLib.Nat.one_sub_X_pow_four_mul_thueMorseSeries_sq_zmod8`,
  `PaperLib.Nat.binaryPartitionSeries_sq_zmod8`: generating-series identities in `(ZMod 8)⟦X⟧`.
- `PaperLib.Nat.two_pow_dvd_binaryPartition_sub`, `PaperLib.Nat.binaryPartition_two_pow_mul_modEq`:
  Rødseth–Gupta congruence $b(2^{s+2} n) \equiv b(2^s n) \pmod{2^{\lfloor (3s+4)/2 \rfloor}}$.
- `PaperLib.Nat.binaryPartition_sixteen_mul_zmod32`,
  `PaperLib.Nat.binaryPartition_sixteen_mul_add_four_zmod32`,
  `PaperLib.Nat.binaryPartition_sixteen_mul_add_twelve_zmod32`,
  `PaperLib.Nat.binaryPartition_eight_mul_add_two_zmod16`,
  `PaperLib.Nat.binaryPartition_eight_mul_add_six_zmod16`,
  `PaperLib.Nat.binaryPartition_sixteen_mul_add_eight_zmod16`: Hirschhorn–Loxton congruences.
- `PaperLib.Nat.factorization_two_binaryPartition_two_mul`,
  `PaperLib.Nat.factorization_two_binaryPartition`,
  `PaperLib.Nat.four_dvd_binaryPartition_iff`, `PaperLib.Nat.thueMorseSign_mul_pred`,
  `PaperLib.Nat.two_mul_factorization_two_binaryPartition`: repaired Churchhouse $2$-adic valuation
  theorem and Thue–Morse second-difference identity.
-/

public section

open PowerSeries (X)

namespace PaperLib.Nat

open _root_.Nat

/-! ### Modulo-8 generating series identities -/

private lemma map_mk_one {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (PowerSeries.mk 1 : PowerSeries R) = PowerSeries.mk 1 := by
  ext n; simp

private lemma zmod_powerSeries_ofNat_eq_zero (m : ℕ) [m.AtLeastTwo] :
    (ofNat(m) : PowerSeries (ZMod m)) = 0 := by
  rw [← map_ofNat (PowerSeries.C : ZMod m →+* PowerSeries (ZMod m)), ← Nat.cast_ofNat,
    ZMod.natCast_self, map_zero]

private lemma isUnit_of_constantCoeff_eq_one {R : Type*} [CommRing R] {F : PowerSeries R}
    (h : F.constantCoeff = 1) : IsUnit F := by
  rw [PowerSeries.isUnit_iff_constantCoeff, h]; exact isUnit_one

private lemma natCast_mul_map_eq_of_map_eq (d k : ℕ) {P Q : PowerSeries ℤ}
    (h : PowerSeries.map (Int.castRingHom (ZMod d)) P =
      PowerSeries.map (Int.castRingHom (ZMod d)) Q) :
    (k : PowerSeries (ZMod (k * d))) * PowerSeries.map (Int.castRingHom (ZMod (k * d))) P =
      (k : PowerSeries (ZMod (k * d))) * PowerSeries.map (Int.castRingHom (ZMod (k * d))) Q := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at hn
  have hdvd : (d : ℤ) ∣ P.coeff n - Q.coeff n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hn, sub_self]
  have hdvd' : ((k * d : ℕ) : ℤ) ∣ (k : ℤ) * P.coeff n - (k : ℤ) * Q.coeff n := by
    rw [Nat.cast_mul, ← mul_sub]; exact mul_dvd_mul_left (k : ℤ) hdvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, sub_eq_zero] at hdvd'
  have hcast : ∀ R : PowerSeries ℤ,
      ((k : PowerSeries (ZMod (k * d))) *
        PowerSeries.map (Int.castRingHom (ZMod (k * d))) R).coeff n =
        (k : ZMod (k * d)) * (R.coeff n : ZMod (k * d)) := fun R ↦ by
    rw [← nsmul_eq_mul, map_nsmul, PowerSeries.coeff_map, Int.coe_castRingHom, nsmul_eq_mul]
  rw [hcast P, hcast Q]; exact hdvd'

private lemma expand_two_eq_sq_zmod2 (F : PowerSeries (ZMod 2)) :
    PowerSeries.expand 2 two_ne_zero F = F ^ 2 := by
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfr : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by ext x; fin_cases x <;> rfl
  simpa [hfr] using PowerSeries.map_frobenius_expand (R := ZMod 2) (p := 2) two_ne_zero (f := F)

/-- Modulo-8 generating-series identity `(1 - X) ^ 3 * (thueMorseSeries (ZMod 8)) ^ 2 = 1 + 3 * X`
in `(ZMod 8)⟦X⟧`. -/
theorem one_sub_X_pow_three_mul_thueMorseSeries_sq_zmod8 :
    (1 - X) ^ 3 * (thueMorseSeries (ZMod 8)) ^ 2 = 1 + 3 * X := by
  let U : PowerSeries ℤ := PowerSeries.mk fun n ↦ if TauCeti.thueMorse n then (1 : ℤ) else 0
  let V : PowerSeries ℤ := (1 - X) * U
  have hT : thueMorseSeries ℤ = PowerSeries.mk 1 - 2 * U := by
    ext n
    rw [coeff_thueMorseSeries, TauCeti.thueMorseSign_def, map_sub, PowerSeries.coeff_mk,
      Pi.one_apply, show (2 : PowerSeries ℤ) * U = 2 • U from by rw [nsmul_eq_mul]; rfl,
      map_nsmul, PowerSeries.coeff_mk]
    cases TauCeti.thueMorse n <;> simp
  have hmul1 : (1 - X : PowerSeries ℤ) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  have hsq : ((1 - X) * thueMorseSeries ℤ) ^ 2 = 1 - 4 * (V - V ^ 2) := by
    have h1T : (1 - X) * thueMorseSeries ℤ = 1 - 2 * V := by
      rw [hT, mul_sub, hmul1]; ring
    rw [h1T]; ring
  let f2 := Int.castRingHom (ZMod 2)
  let U2 : PowerSeries (ZMod 2) := PowerSeries.map f2 U
  let V2 : PowerSeries (ZMod 2) := PowerSeries.map f2 V
  let E2 : PowerSeries (ZMod 2) := PowerSeries.expand 2 two_ne_zero (PowerSeries.mk 1)
  have h1E2 : (1 - X) * E2 = PowerSeries.mk 1 := by
    ext n; have hm1 : (-1 : ZMod 2) = 1 := by decide
    rw [PowerSeries.coeff_mk, Pi.one_apply, sub_mul, one_mul, map_sub]
    cases n with
    | zero => simp [E2]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, sub_eq_add_neg, neg_eq_neg_one_mul, hm1, one_mul]
      by_cases hk : 2 ∣ k
      · simp [E2, PowerSeries.coeff_expand, hk, show ¬ 2 ∣ k + 1 by omega]
      · simp [E2, PowerSeries.coeff_expand, hk, show 2 ∣ k + 1 by omega]
  have hU2 : U2 = (1 + X) * PowerSeries.expand 2 two_ne_zero U2 + X * E2 := by
    ext m; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hX : (X * E2).coeff (2 * k) = 0 := by
        cases k with
        | zero => simp
        | succ j =>
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul]
          exact PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)
      have h1X : ((1 + X) * PowerSeries.expand 2 two_ne_zero U2).coeff (2 * k) = U2.coeff k := by
        rw [add_mul, one_mul, map_add, PowerSeries.coeff_expand_mul]
        cases k with
        | zero => simp
        | succ j =>
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), add_zero]
      rw [map_add, hX, add_zero, h1X]; simp [U2, U, f2, TauCeti.thueMorse_two_mul]
    · have hX : (X * E2).coeff (2 * k + 1) = 1 := by rw [PowerSeries.coeff_succ_X_mul]; simp [E2]
      have h1X : ((1 + X) * PowerSeries.expand 2 two_ne_zero U2).coeff (2 * k + 1) =
          U2.coeff k := by
        rw [add_mul, one_mul, map_add,
          PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), zero_add,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul]
      rw [map_add, hX, h1X]
      simp only [U2, U, f2, PowerSeries.coeff_map, PowerSeries.coeff_mk, Int.coe_castRingHom,
        TauCeti.thueMorse_two_mul_add_one]
      cases TauCeti.thueMorse k <;> decide
  have hV2 : V2 = PowerSeries.expand 2 two_ne_zero V2 + X * PowerSeries.mk 1 := by
    have hV2' : V2 = (1 - X) * U2 := by
      dsimp [V2, V, U2]; rw [map_mul, map_sub, map_one, PowerSeries.map_X]
    have h1X2 : (1 - X : PowerSeries (ZMod 2)) * (1 + X) =
        PowerSeries.expand 2 two_ne_zero (1 - X) := by
      simp only [map_sub, map_one, PowerSeries.expand_X]; ring
    calc V2 = (1 - X) * ((1 + X) * PowerSeries.expand 2 two_ne_zero U2 + X * E2) := by
          rw [hV2']; nth_rw 1 [hU2]
      _ = ((1 - X) * (1 + X)) * PowerSeries.expand 2 two_ne_zero U2 + X * ((1 - X) * E2) := by
          ring
      _ = PowerSeries.expand 2 two_ne_zero V2 + X * PowerSeries.mk 1 := by
          rw [h1X2, h1E2, ← map_mul, hV2']
  have hmod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (V - V ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (X * PowerSeries.mk 1) := by
    calc PowerSeries.map (Int.castRingHom (ZMod 2)) (V - V ^ 2) = V2 - V2 ^ 2 := by simp [V2, f2]
      _ = PowerSeries.map (Int.castRingHom (ZMod 2)) (X * PowerSeries.mk 1) := by
          rw [← expand_two_eq_sq_zmod2 V2]; nth_rw 1 [hV2]
          rw [map_mul, PowerSeries.map_X, map_mk_one]; ring
  have h4eq : (4 : PowerSeries (ZMod 8)) *
      (PowerSeries.map (Int.castRingHom (ZMod 8)) V -
        PowerSeries.map (Int.castRingHom (ZMod 8)) V ^ 2) = 4 * (X * PowerSeries.mk 1) := by
    simpa [map_mk_one] using natCast_mul_map_eq_of_map_eq 2 4 hmod2
  have hsq8 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 8))) hsq
  simp only [map_pow, map_mul, map_sub, map_one, PowerSeries.map_X, map_thueMorseSeries,
    map_ofNat] at hsq8
  have hmul8 : (1 - X : PowerSeries (ZMod 8)) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one (ZMod 8)
  have hz8 : (8 : PowerSeries (ZMod 8)) = 0 := zmod_powerSeries_ofNat_eq_zero 8
  rw [← sub_eq_zero]
  calc (1 - X : PowerSeries (ZMod 8)) ^ 3 * (thueMorseSeries (ZMod 8)) ^ 2 - (1 + 3 * X)
      = (1 - X) * (((1 - X) * thueMorseSeries (ZMod 8)) ^ 2) - (1 + 3 * X) := by ring
    _ = (1 - X) - 4 * X * ((1 - X) * PowerSeries.mk 1) - (1 + 3 * X) := by
          rw [hsq8, h4eq]; ring
    _ = -(8 * X) := by rw [hmul8]; ring
    _ = 0 := by rw [hz8, zero_mul, neg_zero]

/-- Modulo-8 generating-series identity
`(1 - X) ^ 4 * (thueMorseSeries (ZMod 8)) ^ 2 = 1 + 2 * X + 5 * X ^ 2` in `(ZMod 8)⟦X⟧`. -/
theorem one_sub_X_pow_four_mul_thueMorseSeries_sq_zmod8 :
    (1 - X) ^ 4 * (thueMorseSeries (ZMod 8)) ^ 2 = 1 + 2 * X + 5 * X ^ 2 := by
  have hz8 : (8 : PowerSeries (ZMod 8)) = 0 := zmod_powerSeries_ofNat_eq_zero 8
  rw [← sub_eq_zero]
  calc (1 - X : PowerSeries (ZMod 8)) ^ 4 * (thueMorseSeries (ZMod 8)) ^ 2 -
        (1 + 2 * X + 5 * X ^ 2)
      = (1 - X) * ((1 - X) ^ 3 * (thueMorseSeries (ZMod 8)) ^ 2) - (1 + 2 * X + 5 * X ^ 2) := by
          ring
    _ = -(8 * X ^ 2) := by rw [one_sub_X_pow_three_mul_thueMorseSeries_sq_zmod8]; ring
    _ = 0 := by rw [hz8, zero_mul, neg_zero]

/-- Modulo-8 generating-series identity
`(binaryPartitionSeries (ZMod 8)) ^ 2 = 1 + 2 * X + 5 * X ^ 2` in `(ZMod 8)⟦X⟧`. -/
theorem binaryPartitionSeries_sq_zmod8 :
    (binaryPartitionSeries (ZMod 8)) ^ 2 = 1 + 2 * X + 5 * X ^ 2 := by
  have hz8 : (8 : PowerSeries (ZMod 8)) = 0 := zmod_powerSeries_ofNat_eq_zero 8
  have hQ2 : (1 + 2 * X + 5 * X ^ 2 : PowerSeries (ZMod 8)) ^ 2 = (1 - X) ^ 4 := by
    rw [← sub_eq_zero]
    calc (1 + 2 * X + 5 * X ^ 2 : PowerSeries (ZMod 8)) ^ 2 - (1 - X) ^ 4
        = 8 * (X + X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4) := by ring
      _ = 0 := by rw [hz8, zero_mul]
  have hmul := congrArg (· * (binaryPartitionSeries (ZMod 8)) ^ 2)
    one_sub_X_pow_four_mul_thueMorseSeries_sq_zmod8
  have hTB : (thueMorseSeries (ZMod 8)) ^ 2 * (binaryPartitionSeries (ZMod 8)) ^ 2 = 1 := by
    rw [← mul_pow, thueMorseSeries_mul_binaryPartitionSeries, one_pow]
  have hQB : (1 + 2 * X + 5 * X ^ 2 : PowerSeries (ZMod 8)) ^ 2 =
      (1 + 2 * X + 5 * X ^ 2) * (binaryPartitionSeries (ZMod 8)) ^ 2 := by
    rw [hQ2]
    calc (1 - X : PowerSeries (ZMod 8)) ^ 4
        = ((1 - X) ^ 4 * (thueMorseSeries (ZMod 8)) ^ 2) *
            (binaryPartitionSeries (ZMod 8)) ^ 2 := by rw [mul_assoc, hTB, mul_one]
      _ = (1 + 2 * X + 5 * X ^ 2) * (binaryPartitionSeries (ZMod 8)) ^ 2 := by simpa using hmul
  have hQ0 : (1 + 2 * X + 5 * X ^ 2 : PowerSeries (ZMod 8)).constantCoeff = 1 := by
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.constantCoeff_X,
      mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact ((isUnit_of_constantCoeff_eq_one hQ0).mul_right_inj.mp
    (by simpa [pow_two] using hQB)).symm

/-! ### Rødseth–Gupta congruence via Cartier operators -/

private noncomputable def rSeries : PowerSeries ℤ := PowerSeries.mk 1

private noncomputable def vSeries : PowerSeries ℤ := X * rSeries ^ 2

private lemma one_sub_X_mul_rSeries : (1 - X) * rSeries = 1 := by
  rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ

private lemma coeff_rSeries_sq (n : ℕ) : (rSeries ^ 2).coeff n = (n + 1 : ℤ) := by
  rw [pow_two, PowerSeries.coeff_mul]; simp [rSeries]

private lemma coeff_vSeries (n : ℕ) : vSeries.coeff n = (n : ℤ) := by
  cases n with | zero => simp [vSeries] | succ k => simp [vSeries, coeff_rSeries_sq]

private lemma rSeries_sq_eq : rSeries ^ 2 = rSeries + vSeries := by
  ext n; rw [coeff_rSeries_sq, map_add, show rSeries.coeff n = 1 from by simp [rSeries],
    coeff_vSeries]; ring

private lemma vSeries_sq_eq :
    vSeries ^ 2 = (4 * vSeries + 1) * PowerSeries.expand 2 two_ne_zero vSeries := by
  have hexp_r : (1 - X ^ 2) * PowerSeries.expand 2 two_ne_zero rSeries = 1 := by
    simpa using congrArg (PowerSeries.expand 2 two_ne_zero) one_sub_X_mul_rSeries
  have h1X_r : ((1 + X) * rSeries) ^ 2 = 4 * vSeries + 1 := by
    have h2 : (1 + X) * rSeries = 2 * rSeries - 1 := by
      calc (1 + X) * rSeries = (2 - (1 - X)) * rSeries := by ring
        _ = 2 * rSeries - 1 := by rw [sub_mul, one_sub_X_mul_rSeries]
    rw [h2]; calc (2 * rSeries - 1) ^ 2 = 4 * (rSeries ^ 2 - rSeries) + 1 := by ring
      _ = 4 * vSeries + 1 := by rw [rSeries_sq_eq]; ring
  calc vSeries ^ 2
      = (X * rSeries ^ 2) ^ 2 *
          ((1 - X ^ 2) * PowerSeries.expand 2 two_ne_zero rSeries) ^ 2 := by
        rw [hexp_r, one_pow, mul_one, vSeries]
    _ = ((1 - X) * rSeries) ^ 2 * ((1 + X) * rSeries) ^ 2 *
          (X ^ 2 * (PowerSeries.expand 2 two_ne_zero rSeries) ^ 2) := by ring
    _ = (4 * vSeries + 1) * PowerSeries.expand 2 two_ne_zero vSeries := by
        rw [one_sub_X_mul_rSeries, one_pow, one_mul, h1X_r]; simp [vSeries]

private lemma vSeries_pow_four_eq :
    vSeries ^ 4 = (16 * vSeries ^ 3 + 20 * vSeries ^ 2 + 8 * vSeries + 1) *
      PowerSeries.expand 4 (by decide) vSeries := by
  have h22 : PowerSeries.expand 2 two_ne_zero (PowerSeries.expand 2 two_ne_zero vSeries) =
      PowerSeries.expand 4 (by decide) vSeries := by
    rw [← PowerSeries.expand_mul 2 two_ne_zero 2 two_ne_zero]
  have hexp4 : (PowerSeries.expand 2 two_ne_zero vSeries) ^ 2 =
      (4 * PowerSeries.expand 2 two_ne_zero vSeries + 1) *
        PowerSeries.expand 4 (by decide) vSeries := by
    simpa only [map_mul, map_pow, map_add, map_ofNat, map_one, h22] using
      congrArg (PowerSeries.expand 2 two_ne_zero) vSeries_sq_eq
  calc vSeries ^ 4 = (vSeries ^ 2) ^ 2 := by ring
    _ = (4 * vSeries + 1) ^ 2 * (PowerSeries.expand 2 two_ne_zero vSeries) ^ 2 := by
        rw [vSeries_sq_eq]; ring
    _ = (4 * vSeries + 1) * (4 * ((4 * vSeries + 1) * PowerSeries.expand 2 two_ne_zero vSeries) +
          (4 * vSeries + 1)) * PowerSeries.expand 4 (by decide) vSeries := by rw [hexp4]; ring
    _ = (16 * vSeries ^ 3 + 20 * vSeries ^ 2 + 8 * vSeries + 1) *
          PowerSeries.expand 4 (by decide) vSeries := by rw [← vSeries_sq_eq]; ring

private noncomputable def HSeries (s : ℕ) : PowerSeries ℤ :=
  PowerSeries.cartier ℤ (2 ^ s) 0 (binaryPartitionSeries ℤ)

private lemma coeff_HSeries (s n : ℕ) :
    (HSeries s).coeff n = (binaryPartition (2 ^ s * n) : ℤ) := by simp [HSeries]

private noncomputable def lambdaOp : PowerSeries ℤ →ₗ[ℤ] PowerSeries ℤ where
  toFun G := PowerSeries.cartier ℤ 2 0 (rSeries * G)
  map_add' F G := by simp [mul_add]
  map_smul' c F := by
    simp only [RingHom.id_apply]; rw [mul_smul_comm]
    exact (PowerSeries.cartier ℤ 2 0).map_smul c (rSeries * F)

private lemma lambdaOp_apply (G : PowerSeries ℤ) :
    lambdaOp G = PowerSeries.cartier ℤ 2 0 (rSeries * G) := rfl

private lemma lambdaOp_ofNat_mul (c : ℕ) [c.AtLeastTwo] (F : PowerSeries ℤ) :
    lambdaOp (ofNat(c) * F) = ofNat(c) * lambdaOp F := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul lambdaOp (ofNat(c) : ℕ) F

private lemma cartier_two_zero_ofNat_mul (c : ℕ) [c.AtLeastTwo] (F : PowerSeries ℤ) :
    PowerSeries.cartier ℤ 2 0 (ofNat(c) * F) = ofNat(c) * PowerSeries.cartier ℤ 2 0 F := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
    map_nsmul (PowerSeries.cartier ℤ 2 0) (ofNat(c) : ℕ) F

private noncomputable def FSeries : ℕ → PowerSeries ℤ
  | 0 => 1
  | s + 1 => lambdaOp (FSeries s)

private lemma FSeries_succ (s : ℕ) : FSeries (s + 1) = lambdaOp (FSeries s) := rfl

private lemma HSeries_eq_FSeries_mul (s : ℕ) : HSeries s = FSeries s * HSeries 0 := by
  have hH0_eq : HSeries 0 = binaryPartitionSeries ℤ := by simp [HSeries]
  have hH0 : HSeries 0 = rSeries * PowerSeries.expand 2 two_ne_zero (HSeries 0) := by
    calc HSeries 0 = rSeries * ((1 - X) * binaryPartitionSeries ℤ) := by
          rw [← mul_assoc, mul_comm rSeries, one_sub_X_mul_rSeries, one_mul, hH0_eq]
      _ = rSeries * PowerSeries.expand 2 two_ne_zero (HSeries 0) := by
          rw [one_sub_X_mul_binaryPartitionSeries, hH0_eq]
  induction s with
  | zero => simp [FSeries]
  | succ s ih =>
    have hHs : HSeries (s + 1) = PowerSeries.cartier ℤ 2 0 (HSeries s) := by
      ext n; simp [HSeries, pow_succ, mul_assoc]
    rw [hHs, ih, FSeries_succ, lambdaOp_apply]; nth_rw 1 [hH0]
    rw [show FSeries s * (rSeries * PowerSeries.expand 2 two_ne_zero (HSeries 0)) =
        PowerSeries.expand 2 two_ne_zero (HSeries 0) * (rSeries * FSeries s) by ring,
      PowerSeries.cartier_expand_mul 2 0 two_ne_zero two_pos, mul_comm]

private lemma cartier_two_zero_vSeries : PowerSeries.cartier ℤ 2 0 vSeries = 2 * vSeries := by
  ext n; rw [PowerSeries.coeff_cartier, add_zero, coeff_vSeries,
    show (2 : PowerSeries ℤ) * vSeries = (2 : ℕ) • vSeries by simp [nsmul_eq_mul],
    map_nsmul, coeff_vSeries]; push_cast; ring

private lemma cartier_two_zero_rSeries_mul_vSeries :
    PowerSeries.cartier ℤ 2 0 (rSeries * vSeries) = 4 * rSeries * vSeries - vSeries := by
  have hrv : ∀ m : ℕ, 2 * (rSeries * vSeries).coeff m = (m : ℤ) * (m + 1) := by
    intro m; induction m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
      have hv0 : vSeries.constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_vSeries]; rfl
      rw [hv0, mul_zero]; rfl
    | succ k ih =>
      have hdiff : (rSeries * vSeries).coeff (k + 1) - (rSeries * vSeries).coeff k =
          vSeries.coeff (k + 1) := by
        have h := congrArg (PowerSeries.coeff (k + 1)) (by
          calc (1 - X) * (rSeries * vSeries) = ((1 - X) * rSeries) * vSeries :=
                (mul_assoc _ _ _).symm
            _ = vSeries := by rw [one_sub_X_mul_rSeries, one_mul])
        simpa [sub_mul, one_mul, PowerSeries.coeff_succ_X_mul] using h
      rw [coeff_vSeries] at hdiff
      calc 2 * (rSeries * vSeries).coeff (k + 1)
          = 2 * (rSeries * vSeries).coeff k +
              2 * ((rSeries * vSeries).coeff (k + 1) - (rSeries * vSeries).coeff k) := by ring
        _ = (k : ℤ) * (k + 1) + 2 * ↑(k + 1) := by rw [ih, hdiff]
        _ = ↑(k + 1) * (↑(k + 1) + 1) := by push_cast; ring
  ext n; apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [PowerSeries.coeff_cartier, add_zero, hrv (2 * n), map_sub, coeff_vSeries]
  have h4 : (4 * rSeries * vSeries : PowerSeries ℤ).coeff n = 4 * (rSeries * vSeries).coeff n := by
    rw [mul_assoc, show (4 : PowerSeries ℤ) * (rSeries * vSeries) = (4 : ℕ) • (rSeries * vSeries)
      by simp [nsmul_eq_mul], map_nsmul, nsmul_eq_mul]; rfl
  rw [h4, mul_sub, mul_left_comm 2 4, hrv n]; push_cast; ring

private lemma cartier_two_zero_vSeries_pow_add_two (k : ℕ) :
    PowerSeries.cartier ℤ 2 0 (vSeries ^ (k + 2)) =
      4 * vSeries * PowerSeries.cartier ℤ 2 0 (vSeries ^ (k + 1)) +
        vSeries * PowerSeries.cartier ℤ 2 0 (vSeries ^ k) := by
  have hpow : vSeries ^ (k + 2) =
      PowerSeries.expand 2 two_ne_zero vSeries * (4 * vSeries ^ (k + 1) + vSeries ^ k) := by
    calc vSeries ^ (k + 2) = vSeries ^ 2 * vSeries ^ k := by ring
      _ = PowerSeries.expand 2 two_ne_zero vSeries * (4 * vSeries ^ (k + 1) + vSeries ^ k) := by
          rw [vSeries_sq_eq]; ring
  rw [hpow, PowerSeries.cartier_expand_mul 2 0 two_ne_zero two_pos, map_add,
    cartier_two_zero_ofNat_mul 4]; ring

private lemma lambdaOp_vSeries_pow_add_two (k : ℕ) :
    lambdaOp (vSeries ^ (k + 2)) =
      4 * vSeries * lambdaOp (vSeries ^ (k + 1)) + vSeries * lambdaOp (vSeries ^ k) := by
  have hpow : rSeries * vSeries ^ (k + 2) =
      PowerSeries.expand 2 two_ne_zero vSeries *
        (4 * (rSeries * vSeries ^ (k + 1)) + rSeries * vSeries ^ k) := by
    calc rSeries * vSeries ^ (k + 2) = rSeries * vSeries ^ 2 * vSeries ^ k := by ring
      _ = PowerSeries.expand 2 two_ne_zero vSeries *
            (4 * (rSeries * vSeries ^ (k + 1)) + rSeries * vSeries ^ k) := by
          rw [vSeries_sq_eq]; ring
  rw [lambdaOp_apply, hpow, PowerSeries.cartier_expand_mul 2 0 two_ne_zero two_pos, map_add,
    cartier_two_zero_ofNat_mul 4]; simp only [lambdaOp_apply]; ring

private lemma lambdaOp_rSeries_mul_vSeries_pow (k : ℕ) :
    lambdaOp (rSeries * vSeries ^ k) =
      lambdaOp (vSeries ^ k) + PowerSeries.cartier ℤ 2 0 (vSeries ^ (k + 1)) := by
  rw [lambdaOp_apply, lambdaOp_apply, ← mul_assoc, ← pow_two, rSeries_sq_eq, add_mul, map_add,
    show vSeries * vSeries ^ k = vSeries ^ (k + 1) by ring]

private lemma lambdaOp_one : lambdaOp 1 = rSeries := by ext n; simp [lambdaOp_apply, rSeries]

private lemma lambdaOp_rSeries : lambdaOp rSeries = rSeries + 2 * vSeries := by
  simpa [lambdaOp_one, cartier_two_zero_vSeries] using lambdaOp_rSeries_mul_vSeries_pow 0

private lemma lambdaOp_vSeries : lambdaOp vSeries = 4 * rSeries * vSeries - vSeries := by
  simpa [lambdaOp_apply] using cartier_two_zero_rSeries_mul_vSeries

private lemma cartier_two_zero_vSeries_pows :
    PowerSeries.cartier ℤ 2 0 (vSeries ^ 2) = 8 * vSeries ^ 2 + vSeries ∧
      PowerSeries.cartier ℤ 2 0 (vSeries ^ 3) = 32 * vSeries ^ 3 + 6 * vSeries ^ 2 ∧
      PowerSeries.cartier ℤ 2 0 (vSeries ^ 4) =
        128 * vSeries ^ 4 + 32 * vSeries ^ 3 + vSeries ^ 2 := by
  have h2 : PowerSeries.cartier ℤ 2 0 (vSeries ^ 2) = 8 * vSeries ^ 2 + vSeries := by
    have h := cartier_two_zero_vSeries_pow_add_two 0
    simp only [zero_add, pow_zero, pow_one, PowerSeries.cartier_one 2 0 two_ne_zero, ↓reduceIte,
      mul_one, cartier_two_zero_vSeries] at h
    rw [h]; ring
  have h3 : PowerSeries.cartier ℤ 2 0 (vSeries ^ 3) = 32 * vSeries ^ 3 + 6 * vSeries ^ 2 := by
    have h := cartier_two_zero_vSeries_pow_add_two 1
    simp only [show 1 + 2 = 3 by rfl, show 1 + 1 = 2 by rfl, pow_one, h2,
      cartier_two_zero_vSeries] at h
    rw [h]; ring
  have h4 : PowerSeries.cartier ℤ 2 0 (vSeries ^ 4) =
      128 * vSeries ^ 4 + 32 * vSeries ^ 3 + vSeries ^ 2 := by
    have h := cartier_two_zero_vSeries_pow_add_two 2
    simp only [show 2 + 2 = 4 by rfl, show 2 + 1 = 3 by rfl, h3, h2] at h; rw [h]; ring
  exact ⟨h2, h3, h4⟩

private lemma lambdaOp_vSeries_pows :
    lambdaOp (vSeries ^ 2) = 16 * rSeries * vSeries ^ 2 + rSeries * vSeries - 4 * vSeries ^ 2 ∧
      lambdaOp (vSeries ^ 3) =
        64 * rSeries * vSeries ^ 3 + 8 * rSeries * vSeries ^ 2 - 16 * vSeries ^ 3 - vSeries ^ 2 ∧
      lambdaOp (vSeries ^ 4) =
        256 * rSeries * vSeries ^ 4 + 48 * rSeries * vSeries ^ 3 + rSeries * vSeries ^ 2 -
          64 * vSeries ^ 4 - 8 * vSeries ^ 3 := by
  have h2 : lambdaOp (vSeries ^ 2) =
      16 * rSeries * vSeries ^ 2 + rSeries * vSeries - 4 * vSeries ^ 2 := by
    have h := lambdaOp_vSeries_pow_add_two 0
    simp only [zero_add, pow_zero, pow_one, lambdaOp_one, lambdaOp_vSeries] at h; rw [h]; ring
  have h3 : lambdaOp (vSeries ^ 3) =
      64 * rSeries * vSeries ^ 3 + 8 * rSeries * vSeries ^ 2 - 16 * vSeries ^ 3 - vSeries ^ 2 := by
    have h := lambdaOp_vSeries_pow_add_two 1
    simp only [show 1 + 2 = 3 by rfl, show 1 + 1 = 2 by rfl, pow_one, h2, lambdaOp_vSeries] at h
    rw [h]; ring
  have h4 : lambdaOp (vSeries ^ 4) =
      256 * rSeries * vSeries ^ 4 + 48 * rSeries * vSeries ^ 3 + rSeries * vSeries ^ 2 -
        64 * vSeries ^ 4 - 8 * vSeries ^ 3 := by
    have h := lambdaOp_vSeries_pow_add_two 2
    simp only [show 2 + 2 = 4 by rfl, show 2 + 1 = 3 by rfl, h3, h2] at h; rw [h]; ring
  exact ⟨h2, h3, h4⟩

private lemma lambdaOp_lambdaOp_expand_four_mul (f g : PowerSeries ℤ) :
    lambdaOp (lambdaOp (PowerSeries.expand 4 (by decide) f * g)) = f * lambdaOp (lambdaOp g) := by
  have hstep : ∀ a b : PowerSeries ℤ,
      lambdaOp (PowerSeries.expand 2 two_ne_zero a * b) = a * lambdaOp b := fun a b ↦ by
    rw [lambdaOp_apply, lambdaOp_apply,
      show rSeries * (PowerSeries.expand 2 two_ne_zero a * b) =
        PowerSeries.expand 2 two_ne_zero a * (rSeries * b) by ring,
      PowerSeries.cartier_expand_mul 2 0 two_ne_zero two_pos]
  have h42 : PowerSeries.expand 4 (by decide) f =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.expand 2 two_ne_zero f) := by
    rw [← PowerSeries.expand_mul 2 two_ne_zero 2 two_ne_zero]
  rw [h42, hstep, hstep]

private lemma FSeries_one : FSeries 1 = rSeries := by rw [FSeries_succ, FSeries, lambdaOp_one]

private lemma FSeries_three : FSeries 3 = rSeries + 8 * rSeries * vSeries := by
  rw [FSeries_succ, FSeries_succ, FSeries_one, lambdaOp_rSeries, map_add, lambdaOp_ofNat_mul 2,
    lambdaOp_rSeries, lambdaOp_vSeries]; ring

private noncomputable def MPoly : ℕ → Polynomial ℤ
  | 0 => 1 + 8 * Polynomial.X
  | 1 => 24 * Polynomial.X + 128 * Polynomial.X ^ 2
  | 2 => 22 * Polynomial.X + 544 * Polynomial.X ^ 2 + 2048 * Polynomial.X ^ 3
  | 3 => 8 * Polynomial.X + 896 * Polynomial.X ^ 2 + 11264 * Polynomial.X ^ 3 +
      32768 * Polynomial.X ^ 4
  | k + 4 => 16 * Polynomial.X * MPoly (k + 3) + 20 * Polynomial.X * MPoly (k + 2) +
      8 * Polynomial.X * MPoly (k + 1) + Polynomial.X * MPoly k

private lemma lambdaOp_rSeries_mul_vSeries :
    lambdaOp (rSeries * vSeries) = 4 * rSeries * vSeries + 8 * vSeries ^ 2 := by
  rw [show rSeries * vSeries = rSeries * vSeries ^ 1 by ring, lambdaOp_rSeries_mul_vSeries_pow,
    pow_one, lambdaOp_vSeries, cartier_two_zero_vSeries_pows.1]; ring

private lemma lambdaOp_lambdaOp_rSeries_mul_vSeries_pow (k : ℕ) :
    lambdaOp (lambdaOp (rSeries * vSeries ^ k)) = rSeries * Polynomial.aeval vSeries (MPoly k) := by
  have hC2 : lambdaOp (rSeries * vSeries ^ 2) =
      16 * rSeries * vSeries ^ 2 + rSeries * vSeries + 2 * vSeries ^ 2 + 32 * vSeries ^ 3 := by
    rw [lambdaOp_rSeries_mul_vSeries_pow, lambdaOp_vSeries_pows.1,
      cartier_two_zero_vSeries_pows.2.1]; ring
  have hC3 : lambdaOp (rSeries * vSeries ^ 3) =
      64 * rSeries * vSeries ^ 3 + 8 * rSeries * vSeries ^ 2 + 16 * vSeries ^ 3 +
        128 * vSeries ^ 4 := by
    rw [lambdaOp_rSeries_mul_vSeries_pow, lambdaOp_vSeries_pows.2.1,
      cartier_two_zero_vSeries_pows.2.2]; ring
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | k
    · rw [pow_zero, mul_one, MPoly, lambdaOp_rSeries, map_add, lambdaOp_ofNat_mul 2,
        lambdaOp_rSeries, lambdaOp_vSeries]
      simp [map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X]; ring
    · rw [pow_one, MPoly, lambdaOp_rSeries_mul_vSeries, map_add, mul_assoc 4, lambdaOp_ofNat_mul 4,
        lambdaOp_ofNat_mul 8, lambdaOp_rSeries_mul_vSeries, lambdaOp_vSeries_pows.1]
      simp [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]; ring
    · rw [MPoly]; conv_lhs =>
        rw [hC2, map_add, map_add, map_add, mul_assoc 16, lambdaOp_ofNat_mul 16,
          lambdaOp_ofNat_mul 2, lambdaOp_ofNat_mul 32, hC2, lambdaOp_rSeries_mul_vSeries,
          lambdaOp_vSeries_pows.1, lambdaOp_vSeries_pows.2.1]
      simp [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]; ring
    · rw [MPoly]; conv_lhs =>
        rw [hC3, map_add, map_add, map_add, mul_assoc 64, mul_assoc 8, lambdaOp_ofNat_mul 64,
          lambdaOp_ofNat_mul 8, lambdaOp_ofNat_mul 16, lambdaOp_ofNat_mul 128, hC3, hC2,
          lambdaOp_vSeries_pows.2.1, lambdaOp_vSeries_pows.2.2]
      simp [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]; ring
    · have hpow : rSeries * vSeries ^ (k + 4) = PowerSeries.expand 4 (by decide) vSeries *
          (16 * (rSeries * vSeries ^ (k + 3)) + 20 * (rSeries * vSeries ^ (k + 2)) +
            8 * (rSeries * vSeries ^ (k + 1)) + rSeries * vSeries ^ k) := by
        calc rSeries * vSeries ^ (k + 4) = rSeries * vSeries ^ 4 * vSeries ^ k := by ring
          _ = PowerSeries.expand 4 (by decide) vSeries *
                (16 * (rSeries * vSeries ^ (k + 3)) + 20 * (rSeries * vSeries ^ (k + 2)) +
                  8 * (rSeries * vSeries ^ (k + 1)) + rSeries * vSeries ^ k) := by
              rw [vSeries_pow_four_eq]; ring
      rw [hpow, lambdaOp_lambdaOp_expand_four_mul]; simp only [map_add, lambdaOp_ofNat_mul]
      rw [ih (k + 3) (by omega), ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega),
        MPoly]
      simp [map_add, map_mul, map_ofNat, Polynomial.aeval_X]; ring

private lemma MPoly_coeff_zero {k : ℕ} (hk : 1 ≤ k) : (MPoly k).coeff 0 = 0 := by
  rcases k with _ | _ | _ | _ | k
  · omega
  all_goals simp [MPoly]

private lemma MPoly_one_coeff_ge (j : ℕ) (hj : 3 ≤ j) : (MPoly 1).coeff j = 0 := by
  rw [MPoly, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  simp [show 1 ≠ j by omega, show j ≠ 2 by omega]

private lemma two_pow_dvd_MPoly_coeff {k j : ℕ} (hk : 1 ≤ k) (hj : k ≤ j) :
    (2 ^ (4 * j + 3 - 4 * k) : ℤ) ∣ (MPoly k).coeff j := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | k
    · omega
    · rw [MPoly, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
      rcases eq_or_ne j 1 with rfl | hj1; · norm_num
      rcases eq_or_ne j 2 with rfl | hj2; · norm_num
      simp [hj1.symm, hj2]
    · rw [MPoly, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
      rcases eq_or_ne j 2 with rfl | hj2; · norm_num
      rcases eq_or_ne j 3 with rfl | hj3; · norm_num
      simp [show (1 : ℕ) ≠ j by omega, hj2, hj3]
    · rw [MPoly, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
      rcases eq_or_ne j 3 with rfl | hj3; · norm_num
      rcases eq_or_ne j 4 with rfl | hj4; · norm_num
      simp [show (1 : ℕ) ≠ j by omega, show j ≠ 2 by omega, hj3, hj4]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [MPoly, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X_mul]
      have hdvd {a : ℕ} (b : ℕ) {x : ℤ} (h : a ≤ b) (hx : (2 ^ b : ℤ) ∣ x) :
          (2 ^ a : ℤ) ∣ x := (pow_dvd_pow (2 : ℤ) h).trans hx
      have h3 : (2 ^ (4 * (i + 1) + 3 - 4 * (k + 4)) : ℤ) ∣ 16 * (MPoly (k + 3)).coeff i := by
        refine hdvd (4 + (4 * i + 3 - 4 * (k + 3))) (by omega) ?_
        rw [pow_add, show (2 ^ 4 : ℤ) = 16 by norm_num]
        exact mul_dvd_mul_left 16 (ih (k + 3) (by omega) (j := i) (by omega) (by omega))
      have h2 : (2 ^ (4 * (i + 1) + 3 - 4 * (k + 4)) : ℤ) ∣ 20 * (MPoly (k + 2)).coeff i := by
        refine hdvd (2 + (4 * i + 3 - 4 * (k + 2))) (by omega) ?_
        rw [pow_add, show (20 : ℤ) = 2 ^ 2 * 5 by norm_num, mul_assoc]
        exact mul_dvd_mul_left (2 ^ 2)
          (dvd_mul_of_dvd_right (ih (k + 2) (by omega) (j := i) (by omega) (by omega)) 5)
      have h1 : (2 ^ (4 * (i + 1) + 3 - 4 * (k + 4)) : ℤ) ∣ 8 * (MPoly (k + 1)).coeff i := by
        rcases k with _ | k'
        · rw [zero_add, MPoly_one_coeff_ge i (by omega), mul_zero]; exact dvd_zero _
        · refine hdvd (3 + (4 * i + 3 - 4 * (k' + 2))) (by omega) ?_
          rw [pow_add, show (2 ^ 3 : ℤ) = 8 by norm_num]
          exact mul_dvd_mul_left 8 (ih (k' + 2) (by omega) (j := i) (by omega) (by omega))
      have h0 : (2 ^ (4 * (i + 1) + 3 - 4 * (k + 4)) : ℤ) ∣ (MPoly k).coeff i := by
        rcases k with _ | _ | k'
        · rw [MPoly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
            Polynomial.coeff_X]
          simp [show i ≠ 0 by omega, show (1 : ℕ) ≠ i by omega]
        · rw [MPoly_one_coeff_ge i (by omega)]; exact dvd_zero _
        · exact hdvd (4 * i + 3 - 4 * (k' + 2)) (by omega)
            (ih (k' + 2) (by omega) (j := i) (by omega) (by omega))
      exact dvd_add (dvd_add (dvd_add h3 h2) h1) h0

private lemma support_pos_of_coeff_zero {P : Polynomial ℤ} (hP0 : P.coeff 0 = 0) :
    ∀ i ∈ P.support, 1 ≤ i := fun i hi ↦ by
  by_contra h0; have hi0 : i = 0 := by omega
  subst hi0; exact (Polynomial.mem_support_iff.mp hi) hP0

private lemma aeval_eq_sum_support_smul (P : Polynomial ℤ) :
    Polynomial.aeval vSeries P = ∑ i ∈ P.support, P.coeff i • vSeries ^ i := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  exact Finset.sum_congr rfl fun i _ ↦ (Algebra.smul_def _ _).symm

private lemma exists_poly_FSeries_sub (m : ℕ) (hm : 1 ≤ m) :
    ∃ P : Polynomial ℤ, P.coeff 0 = 0 ∧
      (∀ j, 1 ≤ j → (2 ^ (3 * m + 4 * (j - 1)) : ℤ) ∣ P.coeff j) ∧
      FSeries (2 * m + 1) - FSeries (2 * m - 1) = rSeries * Polynomial.aeval vSeries P := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · refine ⟨8 * Polynomial.X, by simp, fun j hj ↦ ?_, ?_⟩
      · rcases eq_or_ne j 1 with rfl | hj1; · norm_num
        rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, ite_eq_right (by omega), mul_zero]
        exact dvd_zero _
      · rw [show 2 * 1 + 1 = 3 by rfl, show 2 * 1 - 1 = 1 by rfl, FSeries_three, FSeries_one]
        simp [map_mul, map_ofNat, Polynomial.aeval_X]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨P, hP0, hPdvd, hPF⟩ := ih k (by omega) (by omega)
      let Q : Polynomial ℤ := ∑ i ∈ P.support, Polynomial.C (P.coeff i) * MPoly i
      have hsupp := support_pos_of_coeff_zero hP0
      refine ⟨Q, ?_, ?_, ?_⟩
      · simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        exact Finset.sum_eq_zero fun i hi ↦ by rw [MPoly_coeff_zero (hsupp i hi), mul_zero]
      · intro j hj
        simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hi1 := hsupp i hi
        rcases le_or_gt i j with hij | hji
        · rw [show 3 * (k + 1) + 4 * (j - 1) = (3 * k + 4 * (i - 1)) + (4 * j + 3 - 4 * i) by
            omega, pow_add]
          exact mul_dvd_mul (hPdvd i hi1) (two_pow_dvd_MPoly_coeff hi1 hij)
        · exact ((pow_dvd_pow (2 : ℤ) (by omega :
            3 * (k + 1) + 4 * (j - 1) ≤ 3 * k + 4 * (i - 1))).trans (hPdvd i hi1)).mul_right _
      · have hstep : FSeries (2 * (k + 1) + 1) - FSeries (2 * (k + 1) - 1) =
            lambdaOp (lambdaOp (FSeries (2 * k + 1) - FSeries (2 * k - 1))) := by
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
            show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, FSeries_succ, FSeries_succ, map_sub]
          conv_lhs =>
            arg 2; rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, FSeries_succ, FSeries_succ]
          rw [← map_sub]
        rw [hstep, hPF, aeval_eq_sum_support_smul, Finset.mul_sum]
        simp_rw [mul_smul_comm, map_sum, map_smul, lambdaOp_lambdaOp_rSeries_mul_vSeries_pow]
        simp only [Q, map_sum, map_mul, Polynomial.aeval_C, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [zsmul_eq_mul, eq_intCast]; ring

private lemma dvd_coeff_smul_of_dvd {d c : ℤ} {G : PowerSeries ℤ} (h : d ∣ c) (n : ℕ) :
    d ∣ (c • G).coeff n := by
  rw [map_smul, smul_eq_mul]; exact dvd_mul_of_dvd_left h _

private lemma two_pow_dvd_coeff_FSeries_sub {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (2 ^ ((3 * s + 4) / 2) : ℤ) ∣ (FSeries (s + 2) - FSeries s).coeff n := by
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · rw [show (3 * (2 * k) + 4) / 2 = 3 * k + 2 by omega]
    obtain ⟨P, hP0, hPdvd, hPF⟩ := exists_poly_FSeries_sub k (by omega)
    have hstep : FSeries (2 * k + 2) - FSeries (2 * k) =
        lambdaOp (FSeries (2 * k + 1) - FSeries (2 * k - 1)) := by
      have hk' : FSeries (2 * k) = lambdaOp (FSeries (2 * k - 1)) := by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, FSeries_succ]
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, FSeries_succ, hk', ← map_sub]
    rw [hstep, hPF, aeval_eq_sum_support_smul, Finset.mul_sum]
    simp_rw [mul_smul_comm, map_sum, map_smul]
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi1 := support_pos_of_coeff_zero hP0 i hi
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [pow_one, lambdaOp_rSeries_mul_vSeries,
        show (4 : PowerSeries ℤ) * rSeries * vSeries + 8 * vSeries ^ 2 =
            (4 : ℤ) • (rSeries * vSeries + 2 * vSeries ^ 2) by rw [zsmul_eq_mul]; ring,
        smul_smul, show P.coeff 1 * 4 = 4 * P.coeff 1 by ring]
      refine dvd_coeff_smul_of_dvd ?_ n
      have h1 := hPdvd 1 le_rfl; rw [Nat.sub_self, mul_zero, add_zero] at h1
      rw [show 3 * k + 2 = 2 + 3 * k by omega, pow_add, show (2 ^ 2 : ℤ) = 4 by norm_num]
      exact mul_dvd_mul_left 4 h1
    · exact dvd_coeff_smul_of_dvd
        ((pow_dvd_pow (2 : ℤ) (by omega : 3 * k + 2 ≤ 3 * k + 4 * (i - 1))).trans (hPdvd i hi1)) n
  · rw [show (3 * (2 * k + 1) + 4) / 2 = 3 * (k + 1) by omega]
    obtain ⟨P, hP0, hPdvd, hPF⟩ := exists_poly_FSeries_sub (k + 1) (by omega)
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      show 2 * k + 1 = 2 * (k + 1) - 1 by omega, hPF, aeval_eq_sum_support_smul, Finset.mul_sum]
    simp_rw [mul_smul_comm, map_sum]
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi1 := support_pos_of_coeff_zero hP0 i hi
    exact dvd_coeff_smul_of_dvd
      ((pow_dvd_pow (2 : ℤ) (by omega : 3 * (k + 1) ≤ 3 * (k + 1) + 4 * (i - 1))).trans
        (hPdvd i hi1)) n

/-- **Rødseth–Gupta congruence** (divisibility form): for every $s \ge 1$ and $n \in \mathbb{N}$,
$2^{\lfloor (3s + 4) / 2 \rfloor}$ divides $b(2^{s+2} n) - b(2^s n)$ in $\mathbb{Z}$. -/
theorem two_pow_dvd_binaryPartition_sub {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (2 ^ ((3 * s + 4) / 2) : ℤ) ∣
      (binaryPartition (2 ^ (s + 2) * n) : ℤ) - binaryPartition (2 ^ s * n) := by
  have hH : HSeries (s + 2) - HSeries s = (FSeries (s + 2) - FSeries s) * HSeries 0 := by
    rw [HSeries_eq_FSeries_mul (s + 2), HSeries_eq_FSeries_mul s, sub_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) hH
  rw [map_sub, coeff_HSeries, coeff_HSeries, PowerSeries.coeff_mul] at hcoeff
  rw [hcoeff]
  exact Finset.dvd_sum fun ij _ ↦
    dvd_mul_of_dvd_left (two_pow_dvd_coeff_FSeries_sub hs ij.1) _

/-- **Rødseth–Gupta congruence** (modular-equivalence form): for every $s \ge 1$ and
$n \in \mathbb{N}$,
$b(2^{s+2} n) \equiv b(2^s n) \pmod{2^{\lfloor (3s + 4) / 2 \rfloor}}$. -/
theorem binaryPartition_two_pow_mul_modEq {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    binaryPartition (2 ^ (s + 2) * n) ≡
      binaryPartition (2 ^ s * n) [MOD 2 ^ ((3 * s + 4) / 2)] := by
  rw [← Int.natCast_modEq_iff]
  exact (Int.modEq_iff_dvd.mpr (two_pow_dvd_binaryPartition_sub hs n)).symm

/-! ### Hirschhorn–Loxton congruences modulo 16 and 32 -/

private lemma map_cartier {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q r : ℕ)
    (F : PowerSeries R) :
    PowerSeries.map f (PowerSeries.cartier R q r F) =
      PowerSeries.cartier S q r (PowerSeries.map f F) := by ext n; simp

private lemma cartier_comp_cartier {R : Type*} [CommRing R] (p q a b : ℕ) (F : PowerSeries R) :
    PowerSeries.cartier R p b (PowerSeries.cartier R q a F) =
      PowerSeries.cartier R (q * p) (q * b + a) F := by
  ext n; simp only [PowerSeries.coeff_cartier]; ring_nf

private lemma cartier_two_expand_add {R : Type*} [CommRing R] (A B : PowerSeries R) :
    PowerSeries.cartier R 2 0
        (PowerSeries.expand 2 two_ne_zero A + X * PowerSeries.expand 2 two_ne_zero B) = A ∧
      PowerSeries.cartier R 2 1
        (PowerSeries.expand 2 two_ne_zero A + X * PowerSeries.expand 2 two_ne_zero B) = B := by
  constructor <;> ext n
  · rw [map_add, map_add, PowerSeries.coeff_cartier, PowerSeries.coeff_cartier, add_zero,
      PowerSeries.coeff_expand_mul]
    cases n with
    | zero => simp
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), add_zero]
  · rw [map_add, map_add, PowerSeries.coeff_cartier, PowerSeries.coeff_cartier,
      PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul]

private lemma expand_two_pow_succ (k : ℕ) (F : PowerSeries ℤ) :
    PowerSeries.expand (2 ^ (k + 1)) (pow_ne_zero (k + 1) two_ne_zero) F =
      PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero)
        (PowerSeries.expand 2 two_ne_zero F) := by
  simpa only [← pow_succ] using
    PowerSeries.expand_mul (2 ^ k) (pow_ne_zero k two_ne_zero) 2 two_ne_zero F

private noncomputable def PPoly : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => PPoly k * PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) ((1 + X) ^ (k + 1))

private lemma one_sub_X_pow_mul_cartier_B (k r : ℕ) (hr : r < 2 ^ k) :
    (1 - X) ^ k * PowerSeries.cartier ℤ (2 ^ k) r (binaryPartitionSeries ℤ) =
      PowerSeries.cartier ℤ (2 ^ k) r (PPoly k) * binaryPartitionSeries ℤ := by
  have hmain : ∀ m : ℕ, (1 - X ^ (2 ^ m) : PowerSeries ℤ) ^ m * binaryPartitionSeries ℤ =
      PPoly m * PowerSeries.expand (2 ^ m) (pow_ne_zero m two_ne_zero)
        (binaryPartitionSeries ℤ) := by
    intro m; induction m with
    | zero => rw [PPoly, pow_zero, one_mul]; ext n; simp
    | succ m ih =>
      have hsq : (1 - X ^ (2 ^ (m + 1)) : PowerSeries ℤ) =
          (1 + X ^ (2 ^ m)) * (1 - X ^ (2 ^ m)) := by rw [pow_succ, mul_two, pow_add]; ring
      have hstep : (1 - X ^ (2 ^ m) : PowerSeries ℤ) *
            PowerSeries.expand (2 ^ m) (pow_ne_zero m two_ne_zero) (binaryPartitionSeries ℤ) =
          PowerSeries.expand (2 ^ (m + 1)) (pow_ne_zero (m + 1) two_ne_zero)
            (binaryPartitionSeries ℤ) := by
        have h1 : (1 - X ^ (2 ^ m) : PowerSeries ℤ) =
            PowerSeries.expand (2 ^ m) (pow_ne_zero m two_ne_zero) (1 - X) := by simp
        rw [h1, ← map_mul, one_sub_X_mul_binaryPartitionSeries, ← expand_two_pow_succ]
      calc (1 - X ^ (2 ^ (m + 1)) : PowerSeries ℤ) ^ (m + 1) * binaryPartitionSeries ℤ
          = (1 + X ^ (2 ^ m)) ^ (m + 1) * (1 - X ^ (2 ^ m)) *
              ((1 - X ^ (2 ^ m)) ^ m * binaryPartitionSeries ℤ) := by
            rw [hsq, mul_pow, pow_succ (1 - X ^ (2 ^ m)) m]; ring
        _ = (PPoly m * PowerSeries.expand (2 ^ m) (pow_ne_zero m two_ne_zero)
              ((1 + X) ^ (m + 1))) *
              ((1 - X ^ (2 ^ m)) * PowerSeries.expand (2 ^ m) (pow_ne_zero m two_ne_zero)
                (binaryPartitionSeries ℤ)) := by
            rw [ih]; simp only [map_pow, map_add, map_one, PowerSeries.expand_X]; ring
        _ = PPoly (m + 1) * PowerSeries.expand (2 ^ (m + 1)) (pow_ne_zero (m + 1) two_ne_zero)
              (binaryPartitionSeries ℤ) := by rw [hstep, PPoly]
  have hcar := congrArg (PowerSeries.cartier ℤ (2 ^ k) r) (hmain k)
  have hexp : (1 - X ^ (2 ^ k) : PowerSeries ℤ) ^ k =
      PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) ((1 - X) ^ k) := by simp
  rw [hexp, PowerSeries.cartier_expand_mul _ _ _ hr, mul_comm (PPoly k),
    PowerSeries.cartier_expand_mul _ _ _ hr, mul_comm (binaryPartitionSeries ℤ)] at hcar
  exact hcar

private lemma cartier_poly_reductions :
    PowerSeries.cartier ℤ 4 2 (PPoly 2) = 2 ∧
      PowerSeries.cartier ℤ 8 2 (PPoly 3) = 2 + 6 * X ∧
      PowerSeries.cartier ℤ 8 6 (PPoly 3) = 6 + 2 * X ∧
      PowerSeries.cartier ℤ 16 4 (PPoly 4) = 4 + 40 * X + 20 * X ^ 2 ∧
      PowerSeries.cartier ℤ 16 12 (PPoly 4) = 20 + 40 * X + 4 * X ^ 2 ∧
      PowerSeries.cartier ℤ 16 8 (PPoly 4) = 10 + 44 * X + 10 * X ^ 2 := by
  have h1X0 : PowerSeries.cartier ℤ 2 0 (1 + X : PowerSeries ℤ) = 1 := by
    simpa using (cartier_two_expand_add (1 : PowerSeries ℤ) 1).1
  have hstep1 : ∀ G : PowerSeries ℤ,
      PowerSeries.cartier ℤ 2 0 ((1 + X) * PowerSeries.expand 2 two_ne_zero G) = G := fun G ↦ by
    rw [mul_comm, PowerSeries.cartier_expand_mul 2 0 two_ne_zero two_pos, h1X0, mul_one]
  have hsq1X : (1 + X : PowerSeries ℤ) ^ 2 =
      PowerSeries.expand 2 two_ne_zero (1 + X) + X * PowerSeries.expand 2 two_ne_zero 2 := by
    simp only [map_add, map_one, map_ofNat, PowerSeries.expand_X]; ring
  have hstep2_0 : ∀ G : PowerSeries ℤ,
      PowerSeries.cartier ℤ 2 0 ((1 + X) ^ 2 * PowerSeries.expand 2 two_ne_zero G) =
        (1 + X) * G := fun G ↦ by
    rw [mul_comm, PowerSeries.cartier_expand_mul 2 0 two_ne_zero two_pos, hsq1X,
      (cartier_two_expand_add _ _).1, mul_comm]
  have hstep2_1 : ∀ G : PowerSeries ℤ,
      PowerSeries.cartier ℤ 2 1 ((1 + X) ^ 2 * PowerSeries.expand 2 two_ne_zero G) =
        2 * G := fun G ↦ by
    rw [mul_comm, PowerSeries.cartier_expand_mul 2 1 two_ne_zero one_lt_two, hsq1X,
      (cartier_two_expand_add _ _).2, mul_comm]
  have he4 : ∀ G : PowerSeries ℤ,
      PowerSeries.expand (2 ^ 2) (pow_ne_zero 2 two_ne_zero) G =
        PowerSeries.expand 2 two_ne_zero (PowerSeries.expand 2 two_ne_zero G) := fun G ↦ by
    simpa only [pow_two] using PowerSeries.expand_mul 2 two_ne_zero 2 two_ne_zero G
  have he8 : ∀ G : PowerSeries ℤ,
      PowerSeries.expand (2 ^ 3) (pow_ne_zero 3 two_ne_zero) G =
        PowerSeries.expand 2 two_ne_zero
          (PowerSeries.expand 2 two_ne_zero (PowerSeries.expand 2 two_ne_zero G)) := fun G ↦ by
    rw [expand_two_pow_succ, he4]
  have hP1 : PPoly 1 = 1 + X := by simp [PPoly]
  have hP2 : PPoly 2 = (1 + X) * PowerSeries.expand 2 two_ne_zero ((1 + X) ^ 2) := by
    rw [PPoly, hP1]; rfl
  have hP3 : PPoly 3 = (1 + X) * PowerSeries.expand 2 two_ne_zero
      ((1 + X) ^ 2 * PowerSeries.expand 2 two_ne_zero ((1 + X) ^ 3)) := by
    rw [PPoly, hP2, he4, mul_assoc, ← map_mul]
  have hP4 : PPoly 4 = (1 + X) * PowerSeries.expand 2 two_ne_zero
      ((1 + X) ^ 2 * PowerSeries.expand 2 two_ne_zero
        ((1 + X) ^ 3 * PowerSeries.expand 2 two_ne_zero ((1 + X) ^ 4))) := by
    rw [PPoly, hP3, he8, mul_assoc, ← map_mul, mul_assoc ((1 + X) ^ 2), ← map_mul]
  have hc4_2 : PowerSeries.cartier ℤ 4 2 (PPoly 2) = 2 := by
    rw [← cartier_comp_cartier 2 2 0 1, hP2, hstep1]; simpa using hstep2_1 1
  have hc8_23 : PowerSeries.cartier ℤ 8 2 (PPoly 3) = 2 + 6 * X ∧
      PowerSeries.cartier ℤ 8 6 (PPoly 3) = 6 + 2 * X := by
    have hc42 : PowerSeries.cartier ℤ 4 2 (PPoly 3) = 2 * (1 + X) ^ 3 := by
      rw [← cartier_comp_cartier 2 2 0 1, hP3, hstep1, hstep2_1]
    have h2X3 : 2 * (1 + X : PowerSeries ℤ) ^ 3 =
        PowerSeries.expand 2 two_ne_zero (2 + 6 * X) +
          X * PowerSeries.expand 2 two_ne_zero (6 + 2 * X) := by
      simp only [map_add, map_mul, map_ofNat, PowerSeries.expand_X]; ring
    exact ⟨by rw [← cartier_comp_cartier 2 4 2 0, hc42, h2X3, (cartier_two_expand_add _ _).1],
      by rw [← cartier_comp_cartier 2 4 2 1, hc42, h2X3, (cartier_two_expand_add _ _).2]⟩
  have hc4_0 : PowerSeries.cartier ℤ 4 0 (PPoly 4) =
      (1 + X) ^ 4 * PowerSeries.expand 2 two_ne_zero ((1 + X) ^ 4) := by
    rw [← cartier_comp_cartier 2 2 0 0, hP4, hstep1, hstep2_0]; ring
  have h4p : (1 + X : PowerSeries ℤ) ^ 4 =
      PowerSeries.expand 2 two_ne_zero (1 + 6 * X + X ^ 2) +
        X * PowerSeries.expand 2 two_ne_zero (4 + 4 * X) := by
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X]; ring
  have hc8_0 : PowerSeries.cartier ℤ 8 0 (PPoly 4) = (1 + X) ^ 4 * (1 + 6 * X + X ^ 2) := by
    rw [← cartier_comp_cartier 2 4 0 0, hc4_0, mul_comm,
      PowerSeries.cartier_expand_mul 2 0 two_ne_zero two_pos, h4p,
      (cartier_two_expand_add _ _).1, mul_comm]
  have hc8_4 : PowerSeries.cartier ℤ 8 4 (PPoly 4) = (1 + X) ^ 4 * (4 + 4 * X) := by
    rw [← cartier_comp_cartier 2 4 0 1, hc4_0, mul_comm,
      PowerSeries.cartier_expand_mul 2 1 two_ne_zero one_lt_two, h4p,
      (cartier_two_expand_add _ _).2, mul_comm]
  have hc16_4_12 : PowerSeries.cartier ℤ 16 4 (PPoly 4) = 4 + 40 * X + 20 * X ^ 2 ∧
      PowerSeries.cartier ℤ 16 12 (PPoly 4) = 20 + 40 * X + 4 * X ^ 2 := by
    have h5 : (1 + X : PowerSeries ℤ) ^ 4 * (4 + 4 * X) =
        PowerSeries.expand 2 two_ne_zero (4 + 40 * X + 20 * X ^ 2) +
          X * PowerSeries.expand 2 two_ne_zero (20 + 40 * X + 4 * X ^ 2) := by
      simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]; ring
    exact ⟨by rw [← cartier_comp_cartier 2 8 4 0, hc8_4, h5, (cartier_two_expand_add _ _).1],
      by rw [← cartier_comp_cartier 2 8 4 1, hc8_4, h5, (cartier_two_expand_add _ _).2]⟩
  have hc16_8 : PowerSeries.cartier ℤ 16 8 (PPoly 4) = 10 + 44 * X + 10 * X ^ 2 := by
    have h6 : (1 + X : PowerSeries ℤ) ^ 4 * (1 + 6 * X + X ^ 2) =
        PowerSeries.expand 2 two_ne_zero (1 + 31 * X + 31 * X ^ 2 + X ^ 3) +
          X * PowerSeries.expand 2 two_ne_zero (10 + 44 * X + 10 * X ^ 2) := by
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X]; ring
    rw [← cartier_comp_cartier 2 8 0 1, hc8_0, h6, (cartier_two_expand_add _ _).2]
  exact ⟨hc4_2, hc8_23.1, hc8_23.2, hc16_4_12.1, hc16_4_12.2, hc16_8⟩

private lemma isUnit_one_sub_X_pow (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit ((1 - X : PowerSeries R) ^ k) :=
  IsUnit.pow k (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))

private lemma binaryPartition_cartier_zmod {k r c q : ℕ} (hr : r < 2 ^ k) {P Q : PowerSeries ℤ}
    (hcar : PowerSeries.cartier ℤ (2 ^ k) r (PPoly k) = P)
    (h8 : (1 - X : PowerSeries (ZMod 8)) ^ k * (thueMorseSeries (ZMod 8)) ^ 2 =
      PowerSeries.map (Int.castRingHom (ZMod 8)) Q)
    (hpoly : PowerSeries.map (Int.castRingHom (ZMod (c * 8))) P =
      (q : PowerSeries (ZMod (c * 8))) *
        ((c : PowerSeries (ZMod (c * 8))) *
          PowerSeries.map (Int.castRingHom (ZMod (c * 8))) Q)) (n : ℕ) :
    (binaryPartition (2 ^ k * n + r) : ZMod (c * 8)) = (q * c : ℕ) * TauCeti.thueMorseSign n := by
  have hm8 : PowerSeries.map (Int.castRingHom (ZMod 8)) ((1 - X) ^ k * thueMorseSeries ℤ) =
      PowerSeries.map (Int.castRingHom (ZMod 8)) (Q * binaryPartitionSeries ℤ) := by
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, map_thueMorseSeries,
      map_binaryPartitionSeries]
    calc (1 - X : PowerSeries (ZMod 8)) ^ k * thueMorseSeries (ZMod 8)
        = (1 - X) ^ k * (thueMorseSeries (ZMod 8)) ^ 2 * binaryPartitionSeries (ZMod 8) := by
          rw [mul_assoc, pow_two, mul_assoc (thueMorseSeries (ZMod 8)),
            thueMorseSeries_mul_binaryPartitionSeries, mul_one]
      _ = PowerSeries.map (Int.castRingHom (ZMod 8)) Q * binaryPartitionSeries (ZMod 8) := by
          rw [h8]
  have hm := natCast_mul_map_eq_of_map_eq 8 c hm8
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, map_thueMorseSeries,
    map_binaryPartitionSeries] at hm
  have hZ := one_sub_X_pow_mul_cartier_B k r hr
  rw [hcar] at hZ
  have hM := congrArg (PowerSeries.map (Int.castRingHom (ZMod (c * 8)))) hZ
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, map_cartier,
    map_binaryPartitionSeries] at hM
  have hser : (1 - X : PowerSeries (ZMod (c * 8))) ^ k *
      PowerSeries.cartier (ZMod (c * 8)) (2 ^ k) r (binaryPartitionSeries (ZMod (c * 8))) =
      (1 - X) ^ k * (((q * c : ℕ) : PowerSeries (ZMod (c * 8))) *
        thueMorseSeries (ZMod (c * 8))) := by
    rw [hM, hpoly]
    calc (q : PowerSeries (ZMod (c * 8))) *
          (c * PowerSeries.map (Int.castRingHom (ZMod (c * 8))) Q) *
          binaryPartitionSeries (ZMod (c * 8))
        = q * (c * (PowerSeries.map (Int.castRingHom (ZMod (c * 8))) Q *
            binaryPartitionSeries (ZMod (c * 8)))) := by ring
      _ = (q : PowerSeries (ZMod (c * 8))) *
            ((1 - X : PowerSeries (ZMod (c * 8))) ^ k * (c * thueMorseSeries (ZMod (c * 8)))) := by
          rw [← hm]; ring
      _ = (1 - X) ^ k * (((q * c : ℕ) : PowerSeries (ZMod (c * 8))) *
            thueMorseSeries (ZMod (c * 8))) := by push_cast; ring
  have hunit := (isUnit_one_sub_X_pow (ZMod (c * 8)) k).mul_right_inj.mp hser
  have hcoeff := congrArg (PowerSeries.coeff n) hunit
  rw [PowerSeries.coeff_cartier, coeff_binaryPartitionSeries, ← nsmul_eq_mul (q * c), map_nsmul,
    coeff_thueMorseSeries, nsmul_eq_mul] at hcoeff
  simpa using hcoeff

/-- Hirschhorn–Loxton congruence modulo $32$ at multiples of $16$:
$b(16n) \equiv b(4n) \pmod{32}$. -/
theorem binaryPartition_sixteen_mul_zmod32 (n : ℕ) :
    (binaryPartition (16 * n) : ZMod 32) = binaryPartition (4 * n) := by
  have hdvd : (32 : ℤ) ∣ (binaryPartition (16 * n) : ℤ) - binaryPartition (4 * n) := by
    simpa [show (32 : ℤ) = 2 ^ ((3 * 2 + 4) / 2) by norm_num] using
      two_pow_dvd_binaryPartition_sub (s := 2) (by decide) n
  have h0 : (((binaryPartition (16 * n) : ℤ) - binaryPartition (4 * n) : ℤ) : ZMod 32) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mpr hdvd
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at h0; exact h0

/-- Hirschhorn–Loxton congruence modulo $32$ at $16n + 4$:
$b(16n + 4) \equiv 4 \varepsilon_{\mathrm{TM}}(n) \pmod{32}$. -/
theorem binaryPartition_sixteen_mul_add_four_zmod32 (n : ℕ) :
    (binaryPartition (16 * n + 4) : ZMod 32) = 4 * TauCeti.thueMorseSign n := by
  have h8 : (1 - X : PowerSeries (ZMod 8)) ^ 4 * (thueMorseSeries (ZMod 8)) ^ 2 =
      PowerSeries.map (Int.castRingHom (ZMod 8)) (1 + 2 * X + 5 * X ^ 2) := by
    simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X] using
      one_sub_X_pow_four_mul_thueMorseSeries_sq_zmod8
  have hz32 : (32 : PowerSeries (ZMod 32)) = 0 := zmod_powerSeries_ofNat_eq_zero 32
  have hpoly : PowerSeries.map (Int.castRingHom (ZMod (4 * 8))) (4 + 40 * X + 20 * X ^ 2) =
      ((1 : ℕ) : PowerSeries (ZMod (4 * 8))) * (((4 : ℕ) : PowerSeries (ZMod (4 * 8))) *
        PowerSeries.map (Int.castRingHom (ZMod (4 * 8))) (1 + 2 * X + 5 * X ^ 2)) := by
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X, Nat.cast_one,
      Nat.cast_ofNat, one_mul]
    rw [← sub_eq_zero]
    calc (4 + 40 * X + 20 * X ^ 2 : PowerSeries (ZMod 32)) - 4 * (1 + 2 * X + 5 * X ^ 2)
        = 32 * X := by ring
      _ = 0 := by rw [hz32, zero_mul]
  simpa using binaryPartition_cartier_zmod (k := 4) (r := 4) (c := 4) (q := 1) (by decide)
    cartier_poly_reductions.2.2.2.1 h8 hpoly n

/-- Hirschhorn–Loxton congruence modulo $32$ at $16n + 12$:
$b(16n + 12) \equiv 20 \varepsilon_{\mathrm{TM}}(n) \pmod{32}$. -/
theorem binaryPartition_sixteen_mul_add_twelve_zmod32 (n : ℕ) :
    (binaryPartition (16 * n + 12) : ZMod 32) = 20 * TauCeti.thueMorseSign n := by
  have h8 : (1 - X : PowerSeries (ZMod 8)) ^ 4 * (thueMorseSeries (ZMod 8)) ^ 2 =
      PowerSeries.map (Int.castRingHom (ZMod 8)) (1 + 2 * X + 5 * X ^ 2) := by
    simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X] using
      one_sub_X_pow_four_mul_thueMorseSeries_sq_zmod8
  have hz32 : (32 : PowerSeries (ZMod 32)) = 0 := zmod_powerSeries_ofNat_eq_zero 32
  have hpoly : PowerSeries.map (Int.castRingHom (ZMod (4 * 8))) (20 + 40 * X + 4 * X ^ 2) =
      ((5 : ℕ) : PowerSeries (ZMod (4 * 8))) * (((4 : ℕ) : PowerSeries (ZMod (4 * 8))) *
        PowerSeries.map (Int.castRingHom (ZMod (4 * 8))) (1 + 2 * X + 5 * X ^ 2)) := by
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X, Nat.cast_ofNat]
    rw [← sub_eq_zero]
    calc (20 + 40 * X + 4 * X ^ 2 : PowerSeries (ZMod 32)) - 5 * (4 * (1 + 2 * X + 5 * X ^ 2))
        = -(32 * (3 * X ^ 2)) := by ring
      _ = 0 := by rw [hz32, zero_mul, neg_zero]
  simpa using binaryPartition_cartier_zmod (k := 4) (r := 12) (c := 4) (q := 5) (by decide)
    cartier_poly_reductions.2.2.2.2.1 h8 hpoly n

/-- Hirschhorn–Loxton congruence modulo $16$ at $8n + 2$:
$b(8n + 2) \equiv 2 \varepsilon_{\mathrm{TM}}(n) \pmod{16}$. -/
theorem binaryPartition_eight_mul_add_two_zmod16 (n : ℕ) :
    (binaryPartition (8 * n + 2) : ZMod 16) = 2 * TauCeti.thueMorseSign n := by
  have h8 : (1 - X : PowerSeries (ZMod 8)) ^ 3 * (thueMorseSeries (ZMod 8)) ^ 2 =
      PowerSeries.map (Int.castRingHom (ZMod 8)) (1 + 3 * X) := by
    simpa only [map_add, map_mul, map_one, map_ofNat, PowerSeries.map_X] using
      one_sub_X_pow_three_mul_thueMorseSeries_sq_zmod8
  have hpoly : PowerSeries.map (Int.castRingHom (ZMod (2 * 8))) (2 + 6 * X) =
      ((1 : ℕ) : PowerSeries (ZMod (2 * 8))) * (((2 : ℕ) : PowerSeries (ZMod (2 * 8))) *
        PowerSeries.map (Int.castRingHom (ZMod (2 * 8))) (1 + 3 * X)) := by
    simp only [map_add, map_mul, map_one, map_ofNat, PowerSeries.map_X, Nat.cast_one,
      Nat.cast_ofNat]; ring
  simpa using binaryPartition_cartier_zmod (k := 3) (r := 2) (c := 2) (q := 1) (by decide)
    cartier_poly_reductions.2.1 h8 hpoly n

/-- Hirschhorn–Loxton congruence modulo $16$ at $8n + 6$:
$b(8n + 6) \equiv 6 \varepsilon_{\mathrm{TM}}(n) \pmod{16}$. -/
theorem binaryPartition_eight_mul_add_six_zmod16 (n : ℕ) :
    (binaryPartition (8 * n + 6) : ZMod 16) = 6 * TauCeti.thueMorseSign n := by
  have h8 : (1 - X : PowerSeries (ZMod 8)) ^ 3 * (thueMorseSeries (ZMod 8)) ^ 2 =
      PowerSeries.map (Int.castRingHom (ZMod 8)) (1 + 3 * X) := by
    simpa only [map_add, map_mul, map_one, map_ofNat, PowerSeries.map_X] using
      one_sub_X_pow_three_mul_thueMorseSeries_sq_zmod8
  have hz16 : (16 : PowerSeries (ZMod 16)) = 0 := zmod_powerSeries_ofNat_eq_zero 16
  have hpoly : PowerSeries.map (Int.castRingHom (ZMod (2 * 8))) (6 + 2 * X) =
      ((3 : ℕ) : PowerSeries (ZMod (2 * 8))) * (((2 : ℕ) : PowerSeries (ZMod (2 * 8))) *
        PowerSeries.map (Int.castRingHom (ZMod (2 * 8))) (1 + 3 * X)) := by
    simp only [map_add, map_mul, map_one, map_ofNat, PowerSeries.map_X, Nat.cast_ofNat]
    rw [← sub_eq_zero]
    calc (6 + 2 * X : PowerSeries (ZMod 16)) - 3 * (2 * (1 + 3 * X)) = -(16 * X) := by ring
      _ = 0 := by rw [hz16, zero_mul, neg_zero]
  simpa using binaryPartition_cartier_zmod (k := 3) (r := 6) (c := 2) (q := 3) (by decide)
    cartier_poly_reductions.2.2.1 h8 hpoly n

/-- Hirschhorn–Loxton congruence modulo $16$ at $16n + 8$:
$b(16n + 8) \equiv b(4n + 2) + 8 \pmod{16}$. -/
theorem binaryPartition_sixteen_mul_add_eight_zmod16 (n : ℕ) :
    (binaryPartition (16 * n + 8) : ZMod 16) = binaryPartition (4 * n + 2) + 8 := by
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2))
      ((1 + X ^ 2) * binaryPartitionSeries ℤ) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) ((1 - X) ^ 3) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_one, PowerSeries.map_X,
      map_binaryPartitionSeries, binaryPartitionSeries_eq_one_add_X_of_charP]
    have hz2 : (2 : PowerSeries (ZMod 2)) = 0 := zmod_powerSeries_ofNat_eq_zero 2
    rw [← sub_eq_zero]
    calc (1 + X ^ 2 : PowerSeries (ZMod 2)) * (1 + X) - (1 - X) ^ 3
        = 2 * (2 * X - X ^ 2 + X ^ 3) := by ring
      _ = 0 := by rw [hz2, zero_mul]
  have h8 : (8 : PowerSeries (ZMod 16)) * ((1 + X ^ 2) * binaryPartitionSeries (ZMod 16)) =
      8 * (1 - X) ^ 3 := by
    simpa only [map_mul, map_pow, map_add, map_sub, map_one, PowerSeries.map_X,
      map_binaryPartitionSeries, Nat.cast_ofNat] using natCast_mul_map_eq_of_map_eq 2 8 h2
  have hZ16 := one_sub_X_pow_mul_cartier_B 4 8 (by decide)
  rw [show (2 ^ 4 : ℕ) = 16 from rfl, cartier_poly_reductions.2.2.2.2.2] at hZ16
  have hZ4 := one_sub_X_pow_mul_cartier_B 2 2 (by decide)
  rw [show (2 ^ 2 : ℕ) = 4 from rfl, cartier_poly_reductions.1] at hZ4
  have hdiffZ : (1 - X : PowerSeries ℤ) ^ 4 *
      (PowerSeries.cartier ℤ 16 8 (binaryPartitionSeries ℤ) -
        PowerSeries.cartier ℤ 4 2 (binaryPartitionSeries ℤ)) =
      ((10 + 44 * X + 10 * X ^ 2) - 2 * (1 - X) ^ 2) * binaryPartitionSeries ℤ := by
    calc (1 - X : PowerSeries ℤ) ^ 4 *
          (PowerSeries.cartier ℤ 16 8 (binaryPartitionSeries ℤ) -
            PowerSeries.cartier ℤ 4 2 (binaryPartitionSeries ℤ))
        = (1 - X) ^ 4 * PowerSeries.cartier ℤ 16 8 (binaryPartitionSeries ℤ) -
            (1 - X) ^ 2 * ((1 - X) ^ 2 * PowerSeries.cartier ℤ 4 2 (binaryPartitionSeries ℤ)) := by
          ring
      _ = ((10 + 44 * X + 10 * X ^ 2) - 2 * (1 - X) ^ 2) * binaryPartitionSeries ℤ := by
          rw [hZ16, hZ4]; ring
  have hdiff16 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 16))) hdiffZ
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, PowerSeries.map_X,
    map_cartier, map_binaryPartitionSeries] at hdiff16
  have hz16 : (16 : PowerSeries (ZMod 16)) = 0 := zmod_powerSeries_ofNat_eq_zero 16
  have hpoly : ((10 + 44 * X + 10 * X ^ 2) - 2 * (1 - X) ^ 2 : PowerSeries (ZMod 16)) =
      8 * (1 + X ^ 2) := by
    rw [← sub_eq_zero]
    calc ((10 + 44 * X + 10 * X ^ 2) - 2 * (1 - X) ^ 2 : PowerSeries (ZMod 16)) - 8 * (1 + X ^ 2)
        = 16 * (3 * X) := by ring
      _ = 0 := by rw [hz16, zero_mul]
  have hmk16 : (1 - X : PowerSeries (ZMod 16)) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one (ZMod 16)
  rw [hpoly, mul_assoc, h8,
    show (8 : PowerSeries (ZMod 16)) * (1 - X) ^ 3 = (1 - X) ^ 4 * (8 * PowerSeries.mk 1) by
      calc (8 : PowerSeries (ZMod 16)) * (1 - X) ^ 3
          = 8 * (1 - X) ^ 3 * ((1 - X) * PowerSeries.mk 1) := by rw [hmk16, mul_one]
        _ = (1 - X) ^ 4 * (8 * PowerSeries.mk 1) := by ring] at hdiff16
  have hser := (isUnit_one_sub_X_pow (ZMod 16) 4).mul_right_inj.mp hdiff16
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [map_sub, PowerSeries.coeff_cartier, PowerSeries.coeff_cartier,
    coeff_binaryPartitionSeries, coeff_binaryPartitionSeries,
    show (8 : PowerSeries (ZMod 16)) * PowerSeries.mk 1 =
      (8 : ℕ) • (PowerSeries.mk 1 : PowerSeries (ZMod 16)) by simp [nsmul_eq_mul],
    map_nsmul, PowerSeries.coeff_mk, Pi.one_apply, nsmul_eq_mul, mul_one,
    sub_eq_iff_eq_add] at hcoeff
  simpa [add_comm] using hcoeff

/-! ### Repaired Churchhouse 2-adic valuation theorem and Thue–Morse second difference -/

private lemma factorization_two_eq_of_two_pow_dvd {a k : ℕ} (ha : a ≠ 0) (hdvd : 2 ^ k ∣ a)
    (hndvd : ¬ 2 ^ (k + 1) ∣ a) : a.factorization 2 = k := by
  have hle : k ≤ a.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp hdvd
  have hlt : ¬ k + 1 ≤ a.factorization 2 :=
    mt (Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr hndvd
  omega

private lemma thueMorseSign_cases (k : ℕ) :
    TauCeti.thueMorseSign k = 1 ∨ TauCeti.thueMorseSign k = -1 := by
  rw [TauCeti.thueMorseSign_def]; cases TauCeti.thueMorse k <;> simp

private lemma factorization_two_eq_one_of_zmod16 {a c q : ℕ} (ha : a ≠ 0)
    (hc : c = 2 ∨ c = 6) (h : (a : ZMod 16) = c * TauCeti.thueMorseSign q) :
    a.factorization 2 = 1 := by
  have hsign : (a : ZMod 16) = c ∨ (a : ZMod 16) = -c := by
    rcases thueMorseSign_cases q with hs | hs <;> [left; right] <;> simpa [hs] using h
  have hval : a % 4 = 2 := by
    rcases hc with rfl | rfl <;> rcases hsign with h | h <;>
      have hm := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at hm
    · have hv : ((2 : ℕ) : ZMod 16).val = 2 := by decide
      omega
    · have hv : (-((2 : ℕ) : ZMod 16)).val = 14 := by decide
      omega
    · have hv : ((6 : ℕ) : ZMod 16).val = 6 := by decide
      omega
    · have hv : (-((6 : ℕ) : ZMod 16)).val = 10 := by decide
      omega
  exact factorization_two_eq_of_two_pow_dvd ha (by omega) (by omega)

private lemma factorization_two_eq_two_of_zmod32 {a c m : ℕ} (ha : a ≠ 0)
    (hc : c = 4 ∨ c = 20) (h : (a : ZMod 32) = c * TauCeti.thueMorseSign m) :
    a.factorization 2 = 2 := by
  have hsign : (a : ZMod 32) = c ∨ (a : ZMod 32) = -c := by
    rcases thueMorseSign_cases m with hs | hs <;> [left; right] <;> simpa [hs] using h
  have hval : a % 8 = 4 := by
    rcases hc with rfl | rfl <;> rcases hsign with h | h <;>
      have hm := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at hm
    · have hv : ((4 : ℕ) : ZMod 32).val = 4 := by decide
      omega
    · have hv : (-((4 : ℕ) : ZMod 32)).val = 28 := by decide
      omega
    · have hv : ((20 : ℕ) : ZMod 32).val = 20 := by decide
      omega
    · have hv : (-((20 : ℕ) : ZMod 32)).val = 12 := by decide
      omega
  exact factorization_two_eq_of_two_pow_dvd ha (by omega) (by omega)

/-- **Repaired Churchhouse 2-adic valuation theorem** at even arguments: for all $n \ge 1$,
the multiplicity of $2$ in $b(2n)$ equals $2$ if $n.\mathrm{factorization}\ 2$ is odd, and
$1$ if it is even. -/
theorem factorization_two_binaryPartition_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (binaryPartition (2 * n)).factorization 2 = if Odd (n.factorization 2) then 2 else 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · have hih := ih q (by omega) (by omega)
        have hmod : binaryPartition (8 * q) % 8 = binaryPartition (2 * q) % 8 := by
          simpa [Nat.ModEq] using binaryPartition_two_pow_mul_modEq (s := 1) le_rfl q
        have h12 : (binaryPartition (2 * q)).factorization 2 = 1 ∨
            (binaryPartition (2 * q)).factorization 2 = 2 := by
          rw [hih]; split_ifs <;> simp
        have hfac : (binaryPartition (8 * q)).factorization 2 =
            (binaryPartition (2 * q)).factorization 2 := by
          rcases h12 with h1 | h2
          · have h2d : 2 ^ 1 ∣ binaryPartition (2 * q) :=
              (Nat.prime_two.pow_dvd_iff_le_factorization (binaryPartition_ne_zero _)).mpr
                (by omega)
            have h4nd : ¬ 2 ^ 2 ∣ binaryPartition (2 * q) :=
              mt (Nat.prime_two.pow_dvd_iff_le_factorization (binaryPartition_ne_zero _)).mp
                (by omega)
            have h4m : binaryPartition (8 * q) % 4 = 2 := by
              rw [← Nat.mod_mod_of_dvd (binaryPartition (8 * q)) (by decide : 4 ∣ 8), hmod,
                Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
              omega
            rw [h1]
            exact factorization_two_eq_of_two_pow_dvd (binaryPartition_ne_zero _) (by omega)
              (by omega)
          · have h4d : 2 ^ 2 ∣ binaryPartition (2 * q) :=
              (Nat.prime_two.pow_dvd_iff_le_factorization (binaryPartition_ne_zero _)).mpr
                (by omega)
            have h8nd : ¬ 2 ^ 3 ∣ binaryPartition (2 * q) :=
              mt (Nat.prime_two.pow_dvd_iff_le_factorization (binaryPartition_ne_zero _)).mp
                (by omega)
            rw [h2]
            exact factorization_two_eq_of_two_pow_dvd (binaryPartition_ne_zero _) (by omega)
              (by omega)
        have hmul4 : (2 * (2 * q)).factorization 2 = q.factorization 2 + 2 := by
          rw [show 2 * (2 * q) = 2 ^ 2 * q by ring,
            Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
            Nat.factorization_pow_self Nat.prime_two]; ring
        have hodd : Odd (q.factorization 2 + 2) ↔ Odd (q.factorization 2) := by simp [Nat.odd_add]
        rw [show 2 * (2 * (2 * q)) = 8 * q by ring, hfac, hih, hmul4]
        simp only [hodd]
      · have hfac2 : (2 * (2 * q + 1)).factorization 2 = 1 := by
          rw [Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
            Nat.prime_two.factorization_self,
            Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
        have hodd : Odd ((2 * (2 * q + 1)).factorization 2) := by rw [hfac2]; exact odd_one
        simp only [hodd, ↓reduceIte]
        rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
        · rw [show 2 * (2 * (2 * (2 * m) + 1)) = 16 * m + 4 by ring]
          exact factorization_two_eq_two_of_zmod32 (binaryPartition_ne_zero _) (Or.inl rfl)
            (binaryPartition_sixteen_mul_add_four_zmod32 m)
        · rw [show 2 * (2 * (2 * (2 * m + 1) + 1)) = 16 * m + 12 by ring]
          exact factorization_two_eq_two_of_zmod32 (binaryPartition_ne_zero _) (Or.inr rfl)
            (binaryPartition_sixteen_mul_add_twelve_zmod32 m)
    · have hfac0 : (2 * k + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      have hneven : ¬ Odd ((2 * k + 1).factorization 2) := by rw [hfac0]; exact Nat.not_odd_zero
      simp only [hneven, ↓reduceIte]
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · rw [show 2 * (2 * (2 * q) + 1) = 8 * q + 2 by ring]
        exact factorization_two_eq_one_of_zmod16 (binaryPartition_ne_zero _) (Or.inl rfl)
          (binaryPartition_eight_mul_add_two_zmod16 q)
      · rw [show 2 * (2 * (2 * q + 1) + 1) = 8 * q + 6 by ring]
        exact factorization_two_eq_one_of_zmod16 (binaryPartition_ne_zero _) (Or.inr rfl)
          (binaryPartition_eight_mul_add_six_zmod16 q)

/-- **Repaired Churchhouse 2-adic valuation theorem**: for every $n \ge 2$, the multiplicity of
$2$ in $b(n)$ is $2$ if $(n / 2).\mathrm{factorization}\ 2$ is odd, and $1$ otherwise. -/
theorem factorization_two_binaryPartition {n : ℕ} (hn : 2 ≤ n) :
    (binaryPartition n).factorization 2 = if Odd ((n / 2).factorization 2) then 2 else 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right _ two_pos]; exact factorization_two_binaryPartition_two_mul (by omega)
  · rw [binaryPartition_two_mul_add_one, show (2 * m + 1) / 2 = m by omega]
    exact factorization_two_binaryPartition_two_mul (by omega)

/-- Divisibility by $4$ criterion for $b(n)$: for every $n \ge 2$, $4 \mid b(n)$ if and only if
$(n / 2).\mathrm{factorization}\ 2$ is odd. -/
theorem four_dvd_binaryPartition_iff {n : ℕ} (hn : 2 ≤ n) :
    4 ∣ binaryPartition n ↔ Odd ((n / 2).factorization 2) := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, Nat.prime_two.pow_dvd_iff_le_factorization (binaryPartition_ne_zero n),
    factorization_two_binaryPartition hn]
  split_ifs with h <;> simp [h]

/-- Adjacent product formula for the Thue–Morse sign sequence: for all $m \ge 1$,
$\varepsilon_{\mathrm{TM}}(m)\,\varepsilon_{\mathrm{TM}}(m - 1) = (-1)^{v_2(m) + 1}$. -/
theorem thueMorseSign_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.thueMorseSign m * TauCeti.thueMorseSign (m - 1) =
      (-1 : ℤ) ^ (m.factorization 2 + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have hfac : (2 * k).factorization 2 = k.factorization 2 + 1 := by
        rw [Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
          Nat.prime_two.factorization_self]; ring
      rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, TauCeti.thueMorseSign_two_mul,
        TauCeti.thueMorseSign_two_mul_add_one, mul_neg, ih k (by omega) hk, hfac, _root_.pow_succ',
        neg_one_mul]
      ring
    · have hfac : (2 * k + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [show 2 * k + 1 - 1 = 2 * k by omega, TauCeti.thueMorseSign_two_mul_add_one,
        TauCeti.thueMorseSign_two_mul, neg_mul, ← pow_two, TauCeti.thueMorseSign_sq, hfac,
        zero_add, pow_one]

/-- Thue–Morse second-difference formula for the $2$-adic valuation of $b(n)$: for every $n \ge 2$,
$2 \cdot (b(n)).\mathrm{factorization}\ 2 =
|\varepsilon_{\mathrm{TM}}(n) - 2\varepsilon_{\mathrm{TM}}(n - 1) +
\varepsilon_{\mathrm{TM}}(n - 2)|$. -/
theorem two_mul_factorization_two_binaryPartition {n : ℕ} (hn : 2 ≤ n) :
    (2 * (binaryPartition n).factorization 2 : ℤ) =
      |TauCeti.thueMorseSign n - 2 * TauCeti.thueMorseSign (n - 1) +
        TauCeti.thueMorseSign (n - 2)| := by
  have hval : (2 * (binaryPartition n).factorization 2 : ℤ) =
      |(-1 : ℤ) ^ ((n / 2).factorization 2 + 1) + 3| := by
    rw [factorization_two_binaryPartition hn]
    split_ifs with hodd
    · rw [hodd.add_one.neg_one_pow]; norm_num
    · rw [(Nat.not_odd_iff_even.mp hodd).add_one.neg_one_pow]; norm_num
  have habs : ∀ m : ℕ, 1 ≤ m →
      |TauCeti.thueMorseSign m + 3 * TauCeti.thueMorseSign (m - 1)| =
        |(-1 : ℤ) ^ (m.factorization 2 + 1) + 3| := fun m hm ↦ by
    have hsq : TauCeti.thueMorseSign (m - 1) * TauCeti.thueMorseSign (m - 1) = 1 := by
      rw [← pow_two, TauCeti.thueMorseSign_sq]
    calc |TauCeti.thueMorseSign m + 3 * TauCeti.thueMorseSign (m - 1)|
        = |(TauCeti.thueMorseSign m * TauCeti.thueMorseSign (m - 1) + 3) *
            TauCeti.thueMorseSign (m - 1)| := by
          congr 1; calc TauCeti.thueMorseSign m + 3 * TauCeti.thueMorseSign (m - 1)
              = TauCeti.thueMorseSign m *
                  (TauCeti.thueMorseSign (m - 1) * TauCeti.thueMorseSign (m - 1)) +
                  3 * TauCeti.thueMorseSign (m - 1) := by rw [hsq]; ring
            _ = (TauCeti.thueMorseSign m * TauCeti.thueMorseSign (m - 1) + 3) *
                  TauCeti.thueMorseSign (m - 1) := by ring
      _ = |(-1 : ℤ) ^ (m.factorization 2 + 1) + 3| := by
          rw [abs_mul, TauCeti.abs_thueMorseSign, mul_one, thueMorseSign_mul_pred hm]
  rw [hval]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right _ two_pos, show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
      show 2 * m - 2 = 2 * (m - 1) by omega, TauCeti.thueMorseSign_two_mul,
      TauCeti.thueMorseSign_two_mul_add_one, TauCeti.thueMorseSign_two_mul,
      ← habs m (by omega)]
    congr 1; ring
  · have hsq : TauCeti.thueMorseSign m * TauCeti.thueMorseSign m = 1 := by
      rw [← pow_two, TauCeti.thueMorseSign_sq]
    rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - 1 = 2 * m by omega,
      show 2 * m + 1 - 2 = 2 * (m - 1) + 1 by omega, TauCeti.thueMorseSign_two_mul_add_one,
      TauCeti.thueMorseSign_two_mul, TauCeti.thueMorseSign_two_mul_add_one]
    have hmul : -TauCeti.thueMorseSign m - 2 * TauCeti.thueMorseSign m +
        -TauCeti.thueMorseSign (m - 1) =
        -((TauCeti.thueMorseSign m * TauCeti.thueMorseSign (m - 1) + 3) *
          TauCeti.thueMorseSign m) := by
      calc -TauCeti.thueMorseSign m - 2 * TauCeti.thueMorseSign m + -TauCeti.thueMorseSign (m - 1)
          = -(TauCeti.thueMorseSign (m - 1) *
              (TauCeti.thueMorseSign m * TauCeti.thueMorseSign m) +
              3 * TauCeti.thueMorseSign m) := by rw [hsq]; ring
        _ = -((TauCeti.thueMorseSign m * TauCeti.thueMorseSign (m - 1) + 3) *
              TauCeti.thueMorseSign m) := by ring
    rw [hmul, abs_neg, abs_mul, TauCeti.abs_thueMorseSign, mul_one,
      thueMorseSign_mul_pred (by omega)]

end PaperLib.Nat
