module

public import PaperLib.RingTheory.PowerSeries.ContinuedFraction
public import Mathlib.RingTheory.MvPowerSeries.Equiv

import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Formal Generalized Continued Fractions in Multivariate Power Series Rings

This module develops formal generalized continued fractions
$$a_0 + \frac{b_0}{a_1 + \frac{b_1}{a_2 + \cdots}}$$
in multivariate formal power series rings `MvPowerSeries σ A` over arbitrary index types `σ` and
commutative rings `A` (and commutative semirings where appropriate), reusing the general tail,
convergent, and continuant API (`PowerSeries.cfTail`, `PowerSeries.cfConv`, `PowerSeries.cfNum`,
`PowerSeries.cfDen`, `PowerSeries.cfNumInt`, `PowerSeries.cfDenInt`) from
`PaperLib.RingTheory.PowerSeries.ContinuedFraction`.

Whenever every partial denominator `a k` has unit constant coefficient and every partial numerator
`b k` satisfies `(r : ℕ∞) ≤ (b k).weightedOrder w` for an arbitrary weight function `w : σ → ℕ`
(or `(r : ℕ∞) ≤ (b k).order` for total degree), all finite tails and continuant denominators are
units in `MvPowerSeries σ A`, every finite tail and convergent admits a continuant quotient
representation, and finite tails stabilize in `weightedOrder w` (resp. `order`). The multivariate
formal limit
`MvPowerSeries.cfLimit a b := fun d ↦ coeff d (PowerSeries.cfConv a b (d.degree + 1))`
agrees with `PowerSeries.cfConv a b m` below weighted degree `r * (m + 1)` (resp. total degree
`r * (m + 1)`), agrees with `PowerSeries.cfTail a b m t` below weighted degree `r * m` (resp. total
degree `r * m`), satisfies the shift equation, is uniquely characterized by the tail-sequence
recurrence, and is functorial under `MvPowerSeries.map`, `MvPowerSeries.rename`,
`MvPowerSeries.subst`, and `PowerSeries.toMvPowerSeries`.

## Main declarations

* `MvPowerSeries.isUnit_cfTail`, `MvPowerSeries.isUnit_cfConv`, `MvPowerSeries.isUnit_cfNum`,
  `MvPowerSeries.isUnit_cfDen`, `MvPowerSeries.isUnit_tail_cfNumInt_add`,
  `MvPowerSeries.isUnit_tail_cfDenInt_add`, `MvPowerSeries.isUnit_tail_cfNum_add`,
  `MvPowerSeries.isUnit_tail_cfDen_add`: unit preservation in `MvPowerSeries σ A`.
* `MvPowerSeries.cfTail_eq_mul_inv`, `MvPowerSeries.cfTail_succ_succ_eq_mul_inv`,
  `MvPowerSeries.cfConv_eq_cfNum_mul_inv_cfDen`, `MvPowerSeries.cfConv_succ_sub_cfConv`:
  continuant quotient formulas and Euler--Wallis convergent differences.
* `MvPowerSeries.le_weightedOrder_cfTail_sub_of_le_weightedOrder`,
  `MvPowerSeries.le_weightedOrder_cfTail_sub`, `MvPowerSeries.coeff_cfTail_eq_of_lt_weight`,
  `MvPowerSeries.le_weightedOrder_cfConv_sub`, `MvPowerSeries.coeff_cfConv_eq_of_lt_weight`,
  `MvPowerSeries.le_order_cfTail_sub_of_le_order`, `MvPowerSeries.le_order_cfTail_sub`,
  `MvPowerSeries.coeff_cfTail_eq_of_lt_degree`, `MvPowerSeries.le_order_cfConv_sub`,
  `MvPowerSeries.coeff_cfConv_eq_of_lt_degree`: weighted-order and total-order stabilization.
* `MvPowerSeries.cfLimit`, `MvPowerSeries.cfLimit_def`, `MvPowerSeries.coeff_cfLimit`,
  `MvPowerSeries.constantCoeff_cfLimit`, `MvPowerSeries.isUnit_cfLimit`,
  `MvPowerSeries.le_weightedOrder_cfLimit_sub_cfConv`,
  `MvPowerSeries.le_order_cfLimit_sub_cfConv`, `MvPowerSeries.coeff_cfLimit_eq_coeff_cfConv`,
  `MvPowerSeries.le_weightedOrder_cfLimit_sub_cfTail`,
  `MvPowerSeries.le_order_cfLimit_sub_cfTail`, `MvPowerSeries.coeff_cfLimit_eq_coeff_cfTail`:
  multivariate formal continued-fraction limit and order-`r` approximation.
* `MvPowerSeries.cfLimit_eq_add_mul_inv`, `MvPowerSeries.cfLimit_eq_cfTail_cfLimit_shift`,
  `MvPowerSeries.eq_cfLimit_of_shift`, `MvPowerSeries.eq_cfLimit_shift_of_shift`,
  `MvPowerSeries.cfLimit_unique`, `MvPowerSeries.eq_cfLimit_const_of_eq_add_mul_inv`:
  shift equation and tail-sequence uniqueness.
* `MvPowerSeries.map_cfTail`, `MvPowerSeries.map_cfConv`, `MvPowerSeries.map_cfLimit`,
  `MvPowerSeries.rename_cfTail`, `MvPowerSeries.rename_cfConv`, `MvPowerSeries.rename_cfLimit`,
  `MvPowerSeries.subst_cfTail`, `MvPowerSeries.subst_cfConv`, `MvPowerSeries.subst_cfLimit`,
  `MvPowerSeries.toMvPowerSeries_cfTail`, `MvPowerSeries.toMvPowerSeries_cfConv`,
  `MvPowerSeries.toMvPowerSeries_cfLimit`: functoriality and univariate embedding bridge.
-/

@[expose] public section

noncomputable section

namespace MvPowerSeries

section CommSemiring

variable {σ A : Type*} [CommSemiring A]

/-- Constant coefficient of `PowerSeries.cfTail a b 0 t` is `constantCoeff t`. -/
@[simp, grind =]
theorem constantCoeff_cfTail_zero (a b : ℕ → MvPowerSeries σ A) (t : MvPowerSeries σ A) :
    constantCoeff (PowerSeries.cfTail a b 0 t) = constantCoeff t := rfl

/-- When `constantCoeff (b 0) = 0`, the constant coefficient of `PowerSeries.cfTail a b (m + 1) t`
equals `constantCoeff (a 0)` regardless of the tail `t`. -/
theorem constantCoeff_cfTail_succ {a b : ℕ → MvPowerSeries σ A}
    (hb0 : constantCoeff (b 0) = 0) (m : ℕ) (t : MvPowerSeries σ A) :
    constantCoeff (PowerSeries.cfTail a b (m + 1) t) = constantCoeff (a 0) := by
  simp [PowerSeries.cfTail_succ, hb0]

/-- When `constantCoeff (b 0) = 0`, every convergent `PowerSeries.cfConv a b m` has constant
coefficient `constantCoeff (a 0)`. -/
theorem constantCoeff_cfConv {a b : ℕ → MvPowerSeries σ A}
    (hb0 : constantCoeff (b 0) = 0) (m : ℕ) :
    constantCoeff (PowerSeries.cfConv a b m) = constantCoeff (a 0) := by
  cases m with
  | zero => rfl
  | succ m => exact constantCoeff_cfTail_succ hb0 m (a (m + 1))

/-- When every `b k` has zero constant coefficient, the constant coefficient of
`PowerSeries.cfNum a b m` is `∏ k ∈ Finset.range (m + 1), constantCoeff (a k)`. -/
theorem constantCoeff_cfNum {a b : ℕ → MvPowerSeries σ A}
    (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    constantCoeff (PowerSeries.cfNum a b m) = ∏ k ∈ Finset.range (m + 1), constantCoeff (a k) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [PowerSeries.cfNum_one, Finset.prod_range_succ, hb 0]
  | more m _ ih1 =>
    rw [PowerSeries.cfNum_succ_succ, map_add, map_mul, map_mul, hb (m + 1), zero_mul, add_zero,
      ih1, mul_comm, ← Finset.prod_range_succ]

/-- When every `b k` has zero constant coefficient, the constant coefficient of
`PowerSeries.cfDen a b m` is `∏ k ∈ Finset.range m, constantCoeff (a (k + 1))`. -/
theorem constantCoeff_cfDen {a b : ℕ → MvPowerSeries σ A}
    (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    constantCoeff (PowerSeries.cfDen a b m) =
      ∏ k ∈ Finset.range m, constantCoeff (a (k + 1)) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [PowerSeries.cfDen_succ_eq_cfNum_shift, constantCoeff_cfNum (fun k ↦ hb (k + 1))]

/-- The formal limit of the generalized continued fraction `a 0 + b 0 / (a 1 + b 1 / ...)` in
`MvPowerSeries σ A`, defined at each multi-index `d : σ →₀ ℕ` by extracting the `d`-th
coefficient of `PowerSeries.cfConv a b (d.degree + 1)`. -/
def cfLimit (a b : ℕ → MvPowerSeries σ A) : MvPowerSeries σ A :=
  fun d ↦ coeff d (PowerSeries.cfConv a b (d.degree + 1))

/-- Definitional expansion of `MvPowerSeries.cfLimit`. -/
theorem cfLimit_def (a b : ℕ → MvPowerSeries σ A) :
    cfLimit a b = fun d ↦ coeff d (PowerSeries.cfConv a b (d.degree + 1)) := rfl

/-- Coefficient extraction for `MvPowerSeries.cfLimit`. -/
@[simp, grind =]
theorem coeff_cfLimit (a b : ℕ → MvPowerSeries σ A) (d : σ →₀ ℕ) :
    coeff d (cfLimit a b) = coeff d (PowerSeries.cfConv a b (d.degree + 1)) := rfl

/-- When `constantCoeff (b 0) = 0`, the constant coefficient of `cfLimit a b` equals
`constantCoeff (a 0)`. -/
theorem constantCoeff_cfLimit {a b : ℕ → MvPowerSeries σ A}
    (hb0 : constantCoeff (b 0) = 0) :
    constantCoeff (cfLimit a b) = constantCoeff (a 0) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cfLimit,
    show (0 : σ →₀ ℕ).degree = 0 by simp, zero_add,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_cfConv hb0]

end CommSemiring

section UnitQuotient

variable {σ A : Type*} [CommRing A]

/-- Unit preservation for finite tails: if `a 0` and `t` have unit constant coefficients and
`constantCoeff (b 0) = 0`, then `PowerSeries.cfTail a b m t` is a unit in `MvPowerSeries σ A`. -/
theorem isUnit_cfTail {a b : ℕ → MvPowerSeries σ A}
    (ha0 : IsUnit (constantCoeff (a 0))) (hb0 : constantCoeff (b 0) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    IsUnit (PowerSeries.cfTail a b m t) := by
  rw [isUnit_iff_constantCoeff]
  cases m with
  | zero => exact ht
  | succ m => rwa [constantCoeff_cfTail_succ hb0]

/-- Unit preservation for finite convergents in `MvPowerSeries σ A`. -/
theorem isUnit_cfConv {a b : ℕ → MvPowerSeries σ A}
    (ha0 : IsUnit (constantCoeff (a 0))) (hb0 : constantCoeff (b 0) = 0) (m : ℕ) :
    IsUnit (PowerSeries.cfConv a b m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cfConv hb0]
  exact ha0

/-- Numerator continuants are units in `MvPowerSeries σ A` when every `a k` has a unit constant
coefficient and every `b k` has zero constant coefficient. -/
theorem isUnit_cfNum {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    IsUnit (PowerSeries.cfNum a b m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cfNum hb]
  exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun k _ ↦ ha k

/-- Denominator continuants are units in `MvPowerSeries σ A` when every `a k` has a unit constant
coefficient and every `b k` has zero constant coefficient. -/
theorem isUnit_cfDen {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    IsUnit (PowerSeries.cfDen a b m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cfDen hb]
  exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun k _ ↦ ha (k + 1)

/-- The integer-indexed continuant tail numerator `t * N_m + b_m * N_{m-1}` is a unit in
`MvPowerSeries σ A`. -/
theorem isUnit_tail_cfNumInt_add {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    IsUnit (t * PowerSeries.cfNumInt a b (m : ℤ) +
      b m * PowerSeries.cfNumInt a b ((m : ℤ) - 1)) := by
  rw [isUnit_iff_constantCoeff, map_add, map_mul, map_mul, hb m, zero_mul, add_zero,
    PowerSeries.cfNumInt_natCast]
  exact ht.mul (isUnit_iff_constantCoeff.mp (isUnit_cfNum ha hb m))

/-- The integer-indexed continuant tail denominator `t * D_m + b_m * D_{m-1}` is a unit in
`MvPowerSeries σ A`. -/
theorem isUnit_tail_cfDenInt_add {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    IsUnit (t * PowerSeries.cfDenInt a b (m : ℤ) +
      b m * PowerSeries.cfDenInt a b ((m : ℤ) - 1)) := by
  rw [isUnit_iff_constantCoeff, map_add, map_mul, map_mul, hb m, zero_mul, add_zero,
    PowerSeries.cfDenInt_natCast]
  exact ht.mul (isUnit_iff_constantCoeff.mp (isUnit_cfDen ha hb m))

/-- The natural-indexed continuant tail numerator `t * N_{m+1} + b_{m+1} * N_m` is a unit in
`MvPowerSeries σ A`. -/
theorem isUnit_tail_cfNum_add {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    IsUnit (t * PowerSeries.cfNum a b (m + 1) + b (m + 1) * PowerSeries.cfNum a b m) := by
  have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  simpa only [hsub, PowerSeries.cfNumInt_natCast] using
    isUnit_tail_cfNumInt_add ha hb ht (m + 1)

/-- The natural-indexed continuant tail denominator `t * D_{m+1} + b_{m+1} * D_m` is a unit in
`MvPowerSeries σ A`. -/
theorem isUnit_tail_cfDen_add {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    IsUnit (t * PowerSeries.cfDen a b (m + 1) + b (m + 1) * PowerSeries.cfDen a b m) := by
  have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  simpa only [hsub, PowerSeries.cfDenInt_natCast] using
    isUnit_tail_cfDenInt_add ha hb ht (m + 1)

/-- Continuant quotient formula for `PowerSeries.cfTail a b (m + 1) t` in `MvPowerSeries σ A`
using integer-indexed continuants (valid for all `m : ℕ`). -/
theorem cfTail_eq_mul_inv {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    PowerSeries.cfTail a b (m + 1) t =
      (t * PowerSeries.cfNumInt a b (m : ℤ) + b m * PowerSeries.cfNumInt a b ((m : ℤ) - 1)) *
        Ring.inverse (t * PowerSeries.cfDenInt a b (m : ℤ) +
          b m * PowerSeries.cfDenInt a b ((m : ℤ) - 1)) := by
  induction m generalizing a b with
  | zero =>
    have htu : IsUnit t := isUnit_iff_constantCoeff.mpr ht
    simp only [PowerSeries.cfTail_succ, PowerSeries.cfTail_zero, Nat.cast_zero,
      PowerSeries.cfNumInt_zero, zero_sub, PowerSeries.cfNumInt_neg_one, mul_one,
      PowerSeries.cfDenInt_zero, PowerSeries.cfDenInt_neg_one, mul_zero, add_zero]
    rw [add_mul, mul_assoc t (a 0) (Ring.inverse t), mul_comm (a 0) (Ring.inverse t),
      ← mul_assoc t (Ring.inverse t) (a 0), Ring.mul_inverse_cancel t htu, one_mul]
  | succ m ih =>
    let a' : ℕ → MvPowerSeries σ A := fun k ↦ a (k + 1)
    let b' : ℕ → MvPowerSeries σ A := fun k ↦ b (k + 1)
    have ha' : ∀ k, IsUnit (constantCoeff (a' k)) := fun k ↦ ha (k + 1)
    have hb' : ∀ k, constantCoeff (b' k) = 0 := fun k ↦ hb (k + 1)
    let N' := t * PowerSeries.cfNumInt a' b' (m : ℤ) +
      b' m * PowerSeries.cfNumInt a' b' ((m : ℤ) - 1)
    let D' := t * PowerSeries.cfDenInt a' b' (m : ℤ) +
      b' m * PowerSeries.cfDenInt a' b' ((m : ℤ) - 1)
    have hN' : IsUnit N' := isUnit_tail_cfNumInt_add ha' hb' ht m
    have hD' : IsUnit D' := isUnit_tail_cfDenInt_add ha' hb' ht m
    have hden_eq : t * PowerSeries.cfDenInt a b ((m + 1 : ℕ) : ℤ) +
        b (m + 1) * PowerSeries.cfDenInt a b (((m + 1 : ℕ) : ℤ) - 1) = N' := by
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsub, PowerSeries.cfDenInt_natCast, PowerSeries.cfDenInt_natCast,
        PowerSeries.cfDen_succ_eq_cfNum_shift]
      rw [← PowerSeries.cfDenInt_natCast a b m,
        PowerSeries.cfDenInt_eq_cfNumInt_shift_sub_one a b m]
      simp only [N', a', b', PowerSeries.cfNumInt_natCast]
    have hnum_eq : t * PowerSeries.cfNumInt a b ((m + 1 : ℕ) : ℤ) +
        b (m + 1) * PowerSeries.cfNumInt a b (((m + 1 : ℕ) : ℤ) - 1) = a 0 * N' + b 0 * D' := by
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsub, PowerSeries.cfNumInt_natCast, PowerSeries.cfNumInt_natCast,
        PowerSeries.cfNum_succ_eq_shift]
      rw [← PowerSeries.cfNumInt_natCast a b m, PowerSeries.cfNumInt_eq_shift_sub_one a b m]
      simp only [N', D', a', b', PowerSeries.cfNumInt_natCast, PowerSeries.cfDenInt_natCast]
      ring
    have htail : PowerSeries.cfTail a' b' (m + 1) t = N' * Ring.inverse D' := ih ha' hb'
    rw [PowerSeries.cfTail_succ, hden_eq, hnum_eq]
    change a 0 + b 0 * Ring.inverse (PowerSeries.cfTail a' b' (m + 1) t) =
      (a 0 * N' + b 0 * D') * Ring.inverse N'
    rw [htail, Ring.inverse_mul (Or.inl hN'), Ring.inverse_inverse hD']
    calc
      a 0 + b 0 * (D' * Ring.inverse N')
        = a 0 * (N' * Ring.inverse N') + b 0 * (D' * Ring.inverse N') := by
          rw [Ring.mul_inverse_cancel N' hN', mul_one]
      _ = (a 0 * N' + b 0 * D') * Ring.inverse N' := by ring

/-- Natural-indexed continuant quotient formula for `PowerSeries.cfTail a b (m + 2) t` in
`MvPowerSeries σ A`. -/
theorem cfTail_succ_succ_eq_mul_inv {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    PowerSeries.cfTail a b (m + 2) t =
      (t * PowerSeries.cfNum a b (m + 1) + b (m + 1) * PowerSeries.cfNum a b m) *
        Ring.inverse (t * PowerSeries.cfDen a b (m + 1) +
          b (m + 1) * PowerSeries.cfDen a b m) := by
  have h := cfTail_eq_mul_inv ha hb ht (m + 1)
  have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  simpa only [hsub, PowerSeries.cfNumInt_natCast, PowerSeries.cfDenInt_natCast] using h

/-- Every convergent `PowerSeries.cfConv a b m` equals the continuant quotient `N_m * D_m⁻¹` in
`MvPowerSeries σ A`. -/
theorem cfConv_eq_cfNum_mul_inv_cfDen {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    PowerSeries.cfConv a b m =
      PowerSeries.cfNum a b m * Ring.inverse (PowerSeries.cfDen a b m) := by
  cases m with
  | zero => simp [PowerSeries.cfConv_zero]
  | succ m =>
    rw [PowerSeries.cfConv_def, cfTail_eq_mul_inv ha hb (ha (m + 1)) m, ← PowerSeries.cfNumInt_succ,
      ← PowerSeries.cfDenInt_succ, PowerSeries.cfNumInt_natCast, PowerSeries.cfDenInt_natCast]

/-- Exact Euler--Wallis difference formula between consecutive convergents in `MvPowerSeries σ A`.
-/
theorem cfConv_succ_sub_cfConv {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    PowerSeries.cfConv a b (m + 1) - PowerSeries.cfConv a b m =
      (-1) ^ m * (∏ k ∈ Finset.range (m + 1), b k) *
        Ring.inverse (PowerSeries.cfDen a b m) * Ring.inverse (PowerSeries.cfDen a b (m + 1)) := by
  have hDm : IsUnit (PowerSeries.cfDen a b m) := isUnit_cfDen ha hb m
  have hDm1 : IsUnit (PowerSeries.cfDen a b (m + 1)) := isUnit_cfDen ha hb (m + 1)
  rw [cfConv_eq_cfNum_mul_inv_cfDen ha hb (m + 1), cfConv_eq_cfNum_mul_inv_cfDen ha hb m,
    ← PowerSeries.cfNum_succ_mul_cfDen_sub]
  calc
    PowerSeries.cfNum a b (m + 1) * Ring.inverse (PowerSeries.cfDen a b (m + 1)) -
        PowerSeries.cfNum a b m * Ring.inverse (PowerSeries.cfDen a b m)
      = PowerSeries.cfNum a b (m + 1) *
            (PowerSeries.cfDen a b m * Ring.inverse (PowerSeries.cfDen a b m)) *
            Ring.inverse (PowerSeries.cfDen a b (m + 1)) -
          PowerSeries.cfNum a b m *
            (PowerSeries.cfDen a b (m + 1) * Ring.inverse (PowerSeries.cfDen a b (m + 1))) *
            Ring.inverse (PowerSeries.cfDen a b m) := by
          rw [Ring.mul_inverse_cancel _ hDm, Ring.mul_inverse_cancel _ hDm1, mul_one, mul_one]
    _ = (PowerSeries.cfNum a b (m + 1) * PowerSeries.cfDen a b m -
            PowerSeries.cfNum a b m * PowerSeries.cfDen a b (m + 1)) *
          Ring.inverse (PowerSeries.cfDen a b m) *
          Ring.inverse (PowerSeries.cfDen a b (m + 1)) := by ring

end UnitQuotient

section Stabilization

variable {σ A : Type*} [CommRing A]

private lemma add_mul_inv_sub_add_mul_inv {u v x y : MvPowerSeries σ A}
    (hx : IsUnit x) (hy : IsUnit y) :
    (u + v * Ring.inverse x) - (u + v * Ring.inverse y) =
      v * (y - x) * Ring.inverse x * Ring.inverse y := by
  calc
    (u + v * Ring.inverse x) - (u + v * Ring.inverse y)
      = v * (y * Ring.inverse y) * Ring.inverse x -
          v * (x * Ring.inverse x) * Ring.inverse y := by
          rw [Ring.mul_inverse_cancel x hx, Ring.mul_inverse_cancel y hy]
          ring
    _ = v * (y - x) * Ring.inverse x * Ring.inverse y := by ring

private lemma constantCoeff_eq_zero_of_pos_le_weightedOrder (w : σ → ℕ)
    {f : MvPowerSeries σ A} {r : ℕ} (hr : 1 ≤ r) (hf : (r : ℕ∞) ≤ f.weightedOrder w) :
    constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  apply coeff_eq_zero_of_lt_weightedOrder w
  refine lt_of_lt_of_le ?_ hf
  simp only [map_zero]
  exact Nat.cast_pos.mpr hr

/-- Weighted-order contraction for `PowerSeries.cfTail`: for any weight function `w : σ → ℕ`, if
every `b k` has zero constant coefficient and `w`-weighted order at least `r`, and `t₁ - t₂` has
`w`-weighted order at least `s`, then `PowerSeries.cfTail a b m t₁ - PowerSeries.cfTail a b m t₂`
has `w`-weighted order at least `s + r * m`. -/
theorem le_weightedOrder_cfTail_sub_of_le_weightedOrder (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r s : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb0 : ∀ k, constantCoeff (b k) = 0)
    (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    {t₁ t₂ : MvPowerSeries σ A} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂))
    (hs : (s : ℕ∞) ≤ (t₁ - t₂).weightedOrder w) (m : ℕ) :
    ((s + r * m : ℕ) : ℕ∞) ≤
      (PowerSeries.cfTail a b m t₁ - PowerSeries.cfTail a b m t₂).weightedOrder w := by
  induction m generalizing a b with
  | zero => simpa using hs
  | succ m ih =>
    let a' : ℕ → MvPowerSeries σ A := fun k ↦ a (k + 1)
    let b' : ℕ → MvPowerSeries σ A := fun k ↦ b (k + 1)
    have h1 : IsUnit (PowerSeries.cfTail a' b' m t₁) := isUnit_cfTail (ha 1) (hb0 1) ht₁ m
    have h2 : IsUnit (PowerSeries.cfTail a' b' m t₂) := isUnit_cfTail (ha 1) (hb0 1) ht₂ m
    have hih : ((s + r * m : ℕ) : ℕ∞) ≤
        (PowerSeries.cfTail a' b' m t₂ - PowerSeries.cfTail a' b' m t₁).weightedOrder w := by
      rw [← weightedOrder_neg, neg_sub]
      exact ih (fun k ↦ ha (k + 1)) (fun k ↦ hb0 (k + 1)) (fun k ↦ hb (k + 1))
    rw [PowerSeries.cfTail_succ, PowerSeries.cfTail_succ, add_mul_inv_sub_add_mul_inv h1 h2]
    have hstep : ((s + r * (m + 1) : ℕ) : ℕ∞) ≤
        (b 0 * (PowerSeries.cfTail a' b' m t₂ -
          PowerSeries.cfTail a' b' m t₁)).weightedOrder w := by
      rw [show s + r * (m + 1) = r + (s + r * m) by ring, Nat.cast_add]
      exact (add_le_add (hb 0) hih).trans (le_weightedOrder_mul w)
    exact hstep.trans ((le_self_add.trans (le_weightedOrder_mul w)).trans
      (le_self_add.trans (le_weightedOrder_mul w)))

/-- Weighted-order stabilization for finite tails: any two unit-constant-term tails `t₁, t₂`
produce depth-`m` tails whose difference has `w`-weighted order at least `r * m`. -/
theorem le_weightedOrder_cfTail_sub (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    {t₁ t₂ : MvPowerSeries σ A} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂))
    (m : ℕ) :
    ((r * m : ℕ) : ℕ∞) ≤
      (PowerSeries.cfTail a b m t₁ - PowerSeries.cfTail a b m t₂).weightedOrder w := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hb0 : ∀ k, constantCoeff (b k) = 0 :=
      fun k ↦ constantCoeff_eq_zero_of_pos_le_weightedOrder w hr (hb k)
    simpa only [zero_add] using
      le_weightedOrder_cfTail_sub_of_le_weightedOrder w (s := 0) ha hb0 hb ht₁ ht₂ (by simp) m

/-- Coefficientwise weighted-order stabilization for finite tails: for any two unit-constant-term
tails `t₁, t₂`, `PowerSeries.cfTail a b m t₁` and `PowerSeries.cfTail a b m t₂` agree at every
multi-index `d` with `d.weight w < r * m`. -/
theorem coeff_cfTail_eq_of_lt_weight (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    {t₁ t₂ : MvPowerSeries σ A} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂))
    (m : ℕ) {d : σ →₀ ℕ} (hd : d.weight w < r * m) :
    coeff d (PowerSeries.cfTail a b m t₁) = coeff d (PowerSeries.cfTail a b m t₂) := by
  have hsub := coeff_eq_zero_of_lt_weightedOrder w
    (lt_of_lt_of_le (Nat.cast_lt.mpr hd) (le_weightedOrder_cfTail_sub w ha hb ht₁ ht₂ m))
  rwa [map_sub, sub_eq_zero] at hsub

/-- Weighted-order stabilization for convergents: whenever `m ≤ n`, the difference
`PowerSeries.cfConv a b n - PowerSeries.cfConv a b m` has `w`-weighted order at least
`r * (m + 1)`. -/
theorem le_weightedOrder_cfConv_sub (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    {m n : ℕ} (hmn : m ≤ n) :
    ((r * (m + 1) : ℕ) : ℕ∞) ≤
      (PowerSeries.cfConv a b n - PowerSeries.cfConv a b m).weightedOrder w := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    cases k with
    | zero => simp
    | succ k =>
      have hb0 : ∀ j, constantCoeff (b j) = 0 :=
        fun j ↦ constantCoeff_eq_zero_of_pos_le_weightedOrder w hr (hb j)
      let a' : ℕ → MvPowerSeries σ A := fun j ↦ a (m + j)
      let b' : ℕ → MvPowerSeries σ A := fun j ↦ b (m + j)
      rw [PowerSeries.cfConv_add, PowerSeries.cfConv_def]
      have ht₁ : IsUnit (constantCoeff (PowerSeries.cfConv a' b' (k + 1))) := by
        rw [constantCoeff_cfConv (hb0 m)]
        exact ha m
      have hdiff : (r : ℕ∞) ≤ (PowerSeries.cfConv a' b' (k + 1) - a m).weightedOrder w := by
        rw [PowerSeries.cfConv_succ]
        have hsub : a' 0 + b' 0 *
              Ring.inverse (PowerSeries.cfConv (fun j ↦ a' (j + 1)) (fun j ↦ b' (j + 1)) k) -
            a m =
            b m * Ring.inverse
              (PowerSeries.cfConv (fun j ↦ a' (j + 1)) (fun j ↦ b' (j + 1)) k) := by
          simp [a', b']
        rw [hsub]
        exact (hb m).trans (le_self_add.trans (le_weightedOrder_mul w))
      have hord := le_weightedOrder_cfTail_sub_of_le_weightedOrder w ha hb0 hb ht₁ (ha m) hdiff m
      rwa [show r + r * m = r * (m + 1) by ring] at hord

/-- Coefficientwise weighted-order stabilization for convergents: if `m ≤ n`, then
`PowerSeries.cfConv a b n` and `PowerSeries.cfConv a b m` agree at every multi-index `d` with
`d.weight w < r * (m + 1)`. -/
theorem coeff_cfConv_eq_of_lt_weight (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    {m n : ℕ} (hmn : m ≤ n) {d : σ →₀ ℕ} (hd : d.weight w < r * (m + 1)) :
    coeff d (PowerSeries.cfConv a b n) = coeff d (PowerSeries.cfConv a b m) := by
  have hsub := coeff_eq_zero_of_lt_weightedOrder w
    (lt_of_lt_of_le (Nat.cast_lt.mpr hd) (le_weightedOrder_cfConv_sub w ha hb hmn))
  rwa [map_sub, sub_eq_zero] at hsub

/-- Consecutive convergents `PowerSeries.cfConv a b (m + 1)` and `PowerSeries.cfConv a b m` agree
at every multi-index `d` with `d.weight w < r * (m + 1)`. -/
theorem coeff_cfConv_succ_eq_of_lt_weight (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    (m : ℕ) {d : σ →₀ ℕ} (hd : d.weight w < r * (m + 1)) :
    coeff d (PowerSeries.cfConv a b (m + 1)) = coeff d (PowerSeries.cfConv a b m) :=
  coeff_cfConv_eq_of_lt_weight w ha hb (Nat.le_succ m) hd

/-- Total-order contraction for `PowerSeries.cfTail`: if every `b k` has zero constant coefficient
and order at least `r`, and `t₁ - t₂` has order at least `s`, then
`PowerSeries.cfTail a b m t₁ - PowerSeries.cfTail a b m t₂` has order at least `s + r * m`. -/
theorem le_order_cfTail_sub_of_le_order {a b : ℕ → MvPowerSeries σ A} {r s : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb0 : ∀ k, constantCoeff (b k) = 0)
    (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    {t₁ t₂ : MvPowerSeries σ A} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂))
    (hs : (s : ℕ∞) ≤ (t₁ - t₂).order) (m : ℕ) :
    ((s + r * m : ℕ) : ℕ∞) ≤
      (PowerSeries.cfTail a b m t₁ - PowerSeries.cfTail a b m t₂).order :=
  le_weightedOrder_cfTail_sub_of_le_weightedOrder (fun _ ↦ 1) ha hb0 hb ht₁ ht₂ hs m

/-- Total-order stabilization for finite tails: any two unit-constant-term tails `t₁, t₂` produce
depth-`m` tails whose difference has order at least `r * m`. -/
theorem le_order_cfTail_sub {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    {t₁ t₂ : MvPowerSeries σ A} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂))
    (m : ℕ) :
    ((r * m : ℕ) : ℕ∞) ≤ (PowerSeries.cfTail a b m t₁ - PowerSeries.cfTail a b m t₂).order :=
  le_weightedOrder_cfTail_sub (fun _ ↦ 1) ha hb ht₁ ht₂ m

/-- Coefficientwise total-order stabilization for finite tails: for any two unit-constant-term tails
`t₁, t₂`, `PowerSeries.cfTail a b m t₁` and `PowerSeries.cfTail a b m t₂` agree at every
multi-index `d` with `d.degree < r * m`. -/
theorem coeff_cfTail_eq_of_lt_degree {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    {t₁ t₂ : MvPowerSeries σ A} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂))
    (m : ℕ) {d : σ →₀ ℕ} (hd : d.degree < r * m) :
    coeff d (PowerSeries.cfTail a b m t₁) = coeff d (PowerSeries.cfTail a b m t₂) := by
  rw [Finsupp.degree_eq_weight_one] at hd
  exact coeff_cfTail_eq_of_lt_weight (fun _ ↦ 1) ha hb ht₁ ht₂ m hd

/-- Total-order stabilization for convergents: whenever `m ≤ n`, the difference
`PowerSeries.cfConv a b n - PowerSeries.cfConv a b m` has order at least `r * (m + 1)`. -/
theorem le_order_cfConv_sub {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    {m n : ℕ} (hmn : m ≤ n) :
    ((r * (m + 1) : ℕ) : ℕ∞) ≤ (PowerSeries.cfConv a b n - PowerSeries.cfConv a b m).order :=
  le_weightedOrder_cfConv_sub (fun _ ↦ 1) ha hb hmn

/-- Coefficientwise total-order stabilization for convergents: if `m ≤ n`, then
`PowerSeries.cfConv a b n` and `PowerSeries.cfConv a b m` agree at every multi-index `d` with
`d.degree < r * (m + 1)`. -/
theorem coeff_cfConv_eq_of_lt_degree {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    {m n : ℕ} (hmn : m ≤ n) {d : σ →₀ ℕ} (hd : d.degree < r * (m + 1)) :
    coeff d (PowerSeries.cfConv a b n) = coeff d (PowerSeries.cfConv a b m) := by
  rw [Finsupp.degree_eq_weight_one] at hd
  exact coeff_cfConv_eq_of_lt_weight (fun _ ↦ 1) ha hb hmn hd

/-- Consecutive convergents `PowerSeries.cfConv a b (m + 1)` and `PowerSeries.cfConv a b m` agree
at every multi-index `d` with `d.degree < r * (m + 1)`. -/
theorem coeff_cfConv_succ_eq_of_lt_degree {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    (m : ℕ) {d : σ →₀ ℕ} (hd : d.degree < r * (m + 1)) :
    coeff d (PowerSeries.cfConv a b (m + 1)) = coeff d (PowerSeries.cfConv a b m) :=
  coeff_cfConv_eq_of_lt_degree ha hb (Nat.le_succ m) hd

end Stabilization

section Limit

variable {σ A : Type*} [CommRing A]

/-- When `a 0` has a unit constant coefficient and `constantCoeff (b 0) = 0`, `cfLimit a b` is a
unit in `MvPowerSeries σ A`. -/
theorem isUnit_cfLimit {a b : ℕ → MvPowerSeries σ A}
    (ha0 : IsUnit (constantCoeff (a 0))) (hb0 : constantCoeff (b 0) = 0) :
    IsUnit (cfLimit a b) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cfLimit hb0]
  exact ha0

/-- Under `constantCoeff (b k) = 0`, the `d`-th coefficient of `cfLimit a b` already stabilizes at
`PowerSeries.cfConv a b m` whenever `d.degree ≤ m` (equivalently `d.degree < m + 1`). -/
theorem coeff_cfLimit_eq_coeff_cfConv_of_degree_le {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {m : ℕ} {d : σ →₀ ℕ} (hd : d.degree ≤ m) :
    coeff d (cfLimit a b) = coeff d (PowerSeries.cfConv a b m) := by
  have hb_ord : ∀ k, (1 : ℕ∞) ≤ (b k).order :=
    fun k ↦ one_le_order_iff_constCoeff_eq_zero.mpr (hb k)
  rw [coeff_cfLimit]
  rcases le_total m (d.degree + 1) with hle | hle
  · exact coeff_cfConv_eq_of_lt_degree ha hb_ord hle (by omega)
  · exact (coeff_cfConv_eq_of_lt_degree ha hb_ord hle (by omega)).symm

/-- Weighted-order coefficient stabilization of `cfLimit` against finite convergents: for any
weight function `w : σ → ℕ`, if `d.weight w < r * (m + 1)`, then
`coeff d (cfLimit a b) = coeff d (PowerSeries.cfConv a b m)`. -/
theorem coeff_cfLimit_eq_coeff_cfConv_of_lt_weight (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    {m : ℕ} {d : σ →₀ ℕ} (hd : d.weight w < r * (m + 1)) :
    coeff d (cfLimit a b) = coeff d (PowerSeries.cfConv a b m) := by
  have hr : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hd
  have hb0 : ∀ k, constantCoeff (b k) = 0 :=
    fun k ↦ constantCoeff_eq_zero_of_pos_le_weightedOrder w hr (hb k)
  rcases le_total m (d.degree + 1) with hle | hle
  · rw [coeff_cfLimit]
    exact coeff_cfConv_eq_of_lt_weight w ha hb hle hd
  · exact coeff_cfLimit_eq_coeff_cfConv_of_degree_le ha hb0 (by omega)

/-- Weighted-order approximation of `cfLimit a b` by its `m`-th convergent:
`cfLimit a b - PowerSeries.cfConv a b m` has `w`-weighted order at least `r * (m + 1)`. -/
theorem le_weightedOrder_cfLimit_sub_cfConv (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    (m : ℕ) :
    ((r * (m + 1) : ℕ) : ℕ∞) ≤ (cfLimit a b - PowerSeries.cfConv a b m).weightedOrder w :=
  nat_le_weightedOrder w fun d hd ↦ by
    rw [map_sub, coeff_cfLimit_eq_coeff_cfConv_of_lt_weight w ha hb hd, sub_self]

/-- Coefficient stabilization of `cfLimit` against finite convergents in total degree: for every
`d : σ →₀ ℕ` with `d.degree < r * (m + 1)`,
`coeff d (cfLimit a b) = coeff d (PowerSeries.cfConv a b m)`. -/
theorem coeff_cfLimit_eq_coeff_cfConv {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    {m : ℕ} {d : σ →₀ ℕ} (hd : d.degree < r * (m + 1)) :
    coeff d (cfLimit a b) = coeff d (PowerSeries.cfConv a b m) := by
  rw [Finsupp.degree_eq_weight_one] at hd
  exact coeff_cfLimit_eq_coeff_cfConv_of_lt_weight (fun _ ↦ 1) ha hb hd

/-- Total-order approximation of `cfLimit a b` by its `m`-th convergent:
`cfLimit a b - PowerSeries.cfConv a b m` has order at least `r * (m + 1)`. -/
theorem le_order_cfLimit_sub_cfConv {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order) (m : ℕ) :
    ((r * (m + 1) : ℕ) : ℕ∞) ≤ (cfLimit a b - PowerSeries.cfConv a b m).order :=
  le_weightedOrder_cfLimit_sub_cfConv (fun _ ↦ 1) ha hb m

/-- Weighted-order coefficient stabilization of `cfLimit` against any unit-constant-term tail: for
every `d : σ →₀ ℕ` with `d.weight w < r * m`,
`coeff d (cfLimit a b) = coeff d (PowerSeries.cfTail a b m t)`. -/
theorem coeff_cfLimit_eq_coeff_cfTail_of_lt_weight (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t))
    {m : ℕ} {d : σ →₀ ℕ} (hd : d.weight w < r * m) :
    coeff d (cfLimit a b) = coeff d (PowerSeries.cfTail a b m t) := by
  have hd' : d.weight w < r * (m + 1) :=
    lt_of_lt_of_le hd (Nat.mul_le_mul_left r (Nat.le_succ m))
  rw [coeff_cfLimit_eq_coeff_cfConv_of_lt_weight w ha hb hd', PowerSeries.cfConv_def]
  exact coeff_cfTail_eq_of_lt_weight w ha hb (ha m) ht m hd

/-- Weighted-order approximation of `cfLimit a b` by any unit-constant-term depth-`m` tail. -/
theorem le_weightedOrder_cfLimit_sub_cfTail (w : σ → ℕ)
    {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).weightedOrder w)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    ((r * m : ℕ) : ℕ∞) ≤ (cfLimit a b - PowerSeries.cfTail a b m t).weightedOrder w :=
  nat_le_weightedOrder w fun d hd ↦ by
    rw [map_sub, coeff_cfLimit_eq_coeff_cfTail_of_lt_weight w ha hb ht hd, sub_self]

/-- Total-order coefficient stabilization of `cfLimit` against any unit-constant-term tail: for
every `d : σ →₀ ℕ` with `d.degree < r * m`,
`coeff d (cfLimit a b) = coeff d (PowerSeries.cfTail a b m t)`. -/
theorem coeff_cfLimit_eq_coeff_cfTail {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t))
    {m : ℕ} {d : σ →₀ ℕ} (hd : d.degree < r * m) :
    coeff d (cfLimit a b) = coeff d (PowerSeries.cfTail a b m t) := by
  rw [Finsupp.degree_eq_weight_one] at hd
  exact coeff_cfLimit_eq_coeff_cfTail_of_lt_weight (fun _ ↦ 1) ha hb ht hd

/-- Total-order approximation of `cfLimit a b` by any unit-constant-term depth-`m` tail. -/
theorem le_order_cfLimit_sub_cfTail {a b : ℕ → MvPowerSeries σ A} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, (r : ℕ∞) ≤ (b k).order)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    ((r * m : ℕ) : ℕ∞) ≤ (cfLimit a b - PowerSeries.cfTail a b m t).order :=
  le_weightedOrder_cfLimit_sub_cfTail (fun _ ↦ 1) ha hb ht m

/-- **Shift equation** for the formal continued-fraction limit in `MvPowerSeries σ A`:
`cfLimit a b = a 0 + b 0 * Ring.inverse (cfLimit (a ∘ succ) (b ∘ succ))`. -/
theorem cfLimit_eq_add_mul_inv {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) :
    cfLimit a b =
      a 0 + b 0 * Ring.inverse (cfLimit (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))) := by
  have hb_ord : ∀ k, (1 : ℕ∞) ≤ (b k).order :=
    fun k ↦ one_le_order_iff_constCoeff_eq_zero.mpr (hb k)
  let a' : ℕ → MvPowerSeries σ A := fun k ↦ a (k + 1)
  let b' : ℕ → MvPowerSeries σ A := fun k ↦ b (k + 1)
  have ha' : ∀ k, IsUnit (constantCoeff (a' k)) := fun k ↦ ha (k + 1)
  have hb'_ord : ∀ k, (1 : ℕ∞) ≤ (b' k).order := fun k ↦ hb_ord (k + 1)
  ext d
  set n := d.degree
  have h1 : coeff d (cfLimit a b) = coeff d (PowerSeries.cfConv a b (n + 2)) :=
    coeff_cfLimit_eq_coeff_cfConv_of_degree_le ha hb (by omega)
  rw [h1, PowerSeries.cfConv_succ]
  have huL : IsUnit (cfLimit a' b') := isUnit_cfLimit (ha 1) (hb 1)
  have huC : IsUnit (PowerSeries.cfConv a' b' (n + 1)) := isUnit_cfConv (ha 1) (hb 1) (n + 1)
  have hdiff : ((n + 2 : ℕ) : ℕ∞) ≤
      (cfLimit a' b' - PowerSeries.cfConv a' b' (n + 1)).order := by
    have h := le_order_cfLimit_sub_cfConv ha' hb'_ord (n + 1)
    rwa [one_mul] at h
  have hsub_ord : ((n + 3 : ℕ) : ℕ∞) ≤
      ((a 0 + b 0 * Ring.inverse (PowerSeries.cfConv a' b' (n + 1))) -
        (a 0 + b 0 * Ring.inverse (cfLimit a' b'))).order := by
    rw [add_mul_inv_sub_add_mul_inv huC huL]
    have hmul : ((n + 3 : ℕ) : ℕ∞) ≤
        (b 0 * (cfLimit a' b' - PowerSeries.cfConv a' b' (n + 1))).order := by
      rw [show n + 3 = 1 + (n + 2) by omega, Nat.cast_add, Nat.cast_one]
      exact (add_le_add (hb_ord 0) hdiff).trans le_order_mul
    exact hmul.trans ((le_self_add.trans le_order_mul).trans (le_self_add.trans le_order_mul))
  have hzero := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : d.degree < n + 3))
    hsub_ord)
  rwa [map_sub, sub_eq_zero] at hzero

/-- **Tail-sequence uniqueness**: if `g : ℕ → MvPowerSeries σ A` satisfies
`g k = a k + b k * Ring.inverse (g (k + 1))` for all `k`, then `g 0 = cfLimit a b`. -/
theorem eq_cfLimit_of_shift {a b g : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    (hg : ∀ k, g k = a k + b k * Ring.inverse (g (k + 1))) :
    g 0 = cfLimit a b := by
  have hb_ord : ∀ k, (1 : ℕ∞) ≤ (b k).order :=
    fun k ↦ one_le_order_iff_constCoeff_eq_zero.mpr (hb k)
  have hgu : ∀ k, IsUnit (constantCoeff (g k)) := fun k ↦ by
    rw [hg k, map_add, map_mul, hb k, zero_mul, add_zero]
    exact ha k
  ext d
  rw [PowerSeries.eq_cfTail_of_shift a b g hg (d.degree + 1)]
  exact (coeff_cfLimit_eq_coeff_cfTail ha hb_ord (hgu (d.degree + 1)) (by omega)).symm

/-- Tail-sequence uniqueness at every index `k`: if `g j = a j + b j * Ring.inverse (g (j + 1))`
for all `j`, then `g k = cfLimit (fun j ↦ a (k + j)) (fun j ↦ b (k + j))`. -/
theorem eq_cfLimit_shift_of_shift {a b g : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    (hg : ∀ k, g k = a k + b k * Ring.inverse (g (k + 1))) (k : ℕ) :
    g k = cfLimit (fun j ↦ a (k + j)) (fun j ↦ b (k + j)) := by
  have h := eq_cfLimit_of_shift (a := fun j ↦ a (k + j)) (b := fun j ↦ b (k + j))
    (g := fun j ↦ g (k + j)) (fun j ↦ ha (k + j)) (fun j ↦ hb (k + j))
    (fun j ↦ by simpa only [Nat.add_assoc] using hg (k + j))
  simpa using h

/-- Uniqueness of tail sequences: any two sequences `g₁, g₂ : ℕ → MvPowerSeries σ A` satisfying the
shift recurrence `g k = a k + b k * Ring.inverse (g (k + 1))` coincide everywhere. -/
theorem cfLimit_unique {a b g₁ g₂ : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    (hg₁ : ∀ k, g₁ k = a k + b k * Ring.inverse (g₁ (k + 1)))
    (hg₂ : ∀ k, g₂ k = a k + b k * Ring.inverse (g₂ (k + 1))) :
    g₁ = g₂ :=
  funext fun k ↦
    (eq_cfLimit_shift_of_shift ha hb hg₁ k).trans (eq_cfLimit_shift_of_shift ha hb hg₂ k).symm

/-- Iterated shift identity:
`cfLimit a b = PowerSeries.cfTail a b m (cfLimit (a ∘ (m + ·)) (b ∘ (m + ·)))`. -/
theorem cfLimit_eq_cfTail_cfLimit_shift {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    cfLimit a b =
      PowerSeries.cfTail a b m (cfLimit (fun j ↦ a (m + j)) (fun j ↦ b (m + j))) := by
  let g : ℕ → MvPowerSeries σ A := fun k ↦ cfLimit (fun j ↦ a (k + j)) (fun j ↦ b (k + j))
  have hg : ∀ k, g k = a k + b k * Ring.inverse (g (k + 1)) := fun k ↦ by
    have hshift := cfLimit_eq_add_mul_inv (a := fun j ↦ a (k + j)) (b := fun j ↦ b (k + j))
      (fun j ↦ ha (k + j)) (fun j ↦ hb (k + j))
    simpa only [g, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using hshift
  simpa [g] using PowerSeries.eq_cfTail_of_shift a b g hg m

/-- Fixed-point characterization for constant partial sequences: if `α` has unit constant
coefficient and `constantCoeff β = 0`, then any `h : MvPowerSeries σ A` satisfying
`h = α + β * Ring.inverse h` equals `cfLimit (fun _ ↦ α) (fun _ ↦ β)`. -/
theorem eq_cfLimit_const_of_eq_add_mul_inv {α β h : MvPowerSeries σ A}
    (hα : IsUnit (constantCoeff α)) (hβ : constantCoeff β = 0)
    (hh : h = α + β * Ring.inverse h) :
    h = cfLimit (fun _ ↦ α) (fun _ ↦ β) :=
  eq_cfLimit_of_shift (g := fun _ ↦ h) (fun _ ↦ hα) (fun _ ↦ hβ) (fun _ ↦ hh)

end Limit

section Functoriality

variable {σ A : Type*} [CommRing A]

private theorem mapHom_cfTail {τ B : Type*} [CommRing B]
    (Φ : MvPowerSeries σ A →+* MvPowerSeries τ B)
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    Φ (PowerSeries.cfTail a b m t) =
      PowerSeries.cfTail (fun k ↦ Φ (a k)) (fun k ↦ Φ (b k)) m (Φ t) := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
    have hu : IsUnit (PowerSeries.cfTail (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m t) :=
      isUnit_cfTail (ha 1) (hb 1) ht m
    rw [PowerSeries.cfTail_succ, PowerSeries.cfTail_succ, map_add, map_mul,
      hu.map_ringInverse Φ, ih (fun k ↦ ha (k + 1)) (fun k ↦ hb (k + 1))]

/-- Functoriality of `PowerSeries.cfTail` under `MvPowerSeries.map f` for a ring homomorphism
`f : A →+* B`. -/
theorem map_cfTail {B : Type*} [CommRing B] (f : A →+* B)
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    MvPowerSeries.map f (PowerSeries.cfTail a b m t) =
      PowerSeries.cfTail (fun k ↦ MvPowerSeries.map f (a k))
        (fun k ↦ MvPowerSeries.map f (b k)) m (MvPowerSeries.map f t) :=
  mapHom_cfTail (MvPowerSeries.map f) ha hb ht m

/-- Functoriality of `PowerSeries.cfConv` under `MvPowerSeries.map f` for a ring homomorphism
`f : A →+* B`. -/
theorem map_cfConv {B : Type*} [CommRing B] (f : A →+* B)
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    MvPowerSeries.map f (PowerSeries.cfConv a b m) =
      PowerSeries.cfConv (fun k ↦ MvPowerSeries.map f (a k))
        (fun k ↦ MvPowerSeries.map f (b k)) m :=
  map_cfTail f ha hb (ha m) m

/-- Functoriality of `MvPowerSeries.cfLimit` under `MvPowerSeries.map f` for a ring homomorphism
`f : A →+* B`. -/
theorem map_cfLimit {B : Type*} [CommRing B] (f : A →+* B)
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) :
    MvPowerSeries.map f (cfLimit a b) =
      cfLimit (fun k ↦ MvPowerSeries.map f (a k)) (fun k ↦ MvPowerSeries.map f (b k)) := by
  ext d
  rw [coeff_map, coeff_cfLimit, coeff_cfLimit, ← coeff_map, map_cfConv f ha hb]

/-- Functoriality of `PowerSeries.cfTail` under `MvPowerSeries.rename φ` for a finite-fiber
variable map `φ : σ → τ`. -/
theorem rename_cfTail {τ : Type*} (φ : σ → τ) [Filter.TendstoCofinite φ]
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    rename φ (PowerSeries.cfTail a b m t) =
      PowerSeries.cfTail (fun k ↦ rename φ (a k)) (fun k ↦ rename φ (b k)) m (rename φ t) :=
  mapHom_cfTail (rename φ).toRingHom ha hb ht m

/-- Functoriality of `PowerSeries.cfConv` under `MvPowerSeries.rename φ` for a finite-fiber
variable map `φ : σ → τ`. -/
theorem rename_cfConv {τ : Type*} (φ : σ → τ) [Filter.TendstoCofinite φ]
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    rename φ (PowerSeries.cfConv a b m) =
      PowerSeries.cfConv (fun k ↦ rename φ (a k)) (fun k ↦ rename φ (b k)) m :=
  rename_cfTail φ ha hb (ha m) m

/-- Functoriality of `MvPowerSeries.cfLimit` under `MvPowerSeries.rename φ` for a finite-fiber
variable map `φ : σ → τ`. -/
theorem rename_cfLimit {τ : Type*} (φ : σ → τ) [Filter.TendstoCofinite φ]
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) :
    rename φ (cfLimit a b) =
      cfLimit (fun k ↦ rename φ (a k)) (fun k ↦ rename φ (b k)) := by
  have ha' : ∀ k, IsUnit (constantCoeff (rename φ (a k))) := fun k ↦ by
    rw [constantCoeff_rename]
    exact ha k
  have hb' : ∀ k, constantCoeff (rename φ (b k)) = 0 := fun k ↦ by
    rw [constantCoeff_rename]
    exact hb k
  let g : ℕ → MvPowerSeries τ A :=
    fun k ↦ rename φ (cfLimit (fun j ↦ a (k + j)) (fun j ↦ b (k + j)))
  have hg : ∀ k, g k = rename φ (a k) + rename φ (b k) * Ring.inverse (g (k + 1)) := fun k ↦ by
    let ak := fun j ↦ a (k + j)
    let bk := fun j ↦ b (k + j)
    have hshift := cfLimit_eq_add_mul_inv (a := ak) (b := bk)
      (fun j ↦ ha (k + j)) (fun j ↦ hb (k + j))
    have hu : IsUnit (cfLimit (fun j ↦ ak (j + 1)) (fun j ↦ bk (j + 1))) :=
      isUnit_cfLimit (ha (k + 1)) (hb (k + 1))
    have hmap := congrArg ((rename (R := A) φ).toRingHom) hshift
    rw [map_add, map_mul, hu.map_ringInverse (rename φ).toRingHom] at hmap
    simpa [g, ak, bk, Nat.add_assoc, Nat.add_comm 1] using hmap
  simpa [g] using eq_cfLimit_of_shift ha' hb' hg

/-- Functoriality of `PowerSeries.cfTail` under `MvPowerSeries.subst g` when `g` is substitutable
with vanishing constant coefficients. -/
theorem subst_cfTail {τ B : Type*} [CommRing B] [Algebra A B]
    {g : σ → MvPowerSeries τ B} (hg : HasSubst g)
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : MvPowerSeries σ A} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    subst g (PowerSeries.cfTail a b m t) =
      PowerSeries.cfTail (fun k ↦ subst g (a k)) (fun k ↦ subst g (b k)) m (subst g t) := by
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply] using
    mapHom_cfTail (substAlgHom (R := A) hg).toRingHom ha hb ht m

/-- Functoriality of `PowerSeries.cfConv` under `MvPowerSeries.subst g` when `g` is substitutable.
-/
theorem subst_cfConv {τ B : Type*} [CommRing B] [Algebra A B]
    {g : σ → MvPowerSeries τ B} (hg : HasSubst g)
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    subst g (PowerSeries.cfConv a b m) =
      PowerSeries.cfConv (fun k ↦ subst g (a k)) (fun k ↦ subst g (b k)) m :=
  subst_cfTail hg ha hb (ha m) m

/-- Functoriality of `MvPowerSeries.cfLimit` under `MvPowerSeries.subst g` when `g` is
substitutable and every component `g i` has zero constant coefficient. -/
theorem subst_cfLimit {τ B : Type*} [CommRing B] [Algebra A B]
    {g : σ → MvPowerSeries τ B} (hg : HasSubst g) (hg0 : ∀ i, constantCoeff (g i) = 0)
    {a b : ℕ → MvPowerSeries σ A}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) :
    subst g (cfLimit a b) =
      cfLimit (fun k ↦ subst g (a k)) (fun k ↦ subst g (b k)) := by
  have ha' : ∀ k, IsUnit (constantCoeff (subst g (a k))) := fun k ↦ by
    rw [constantCoeff_subst_of_constantCoeff_zero hg hg0]
    exact (ha k).map (algebraMap A B)
  have hb' : ∀ k, constantCoeff (subst g (b k)) = 0 := fun k ↦ by
    rw [constantCoeff_subst_of_constantCoeff_zero hg hg0, hb k, map_zero]
  let h : ℕ → MvPowerSeries τ B :=
    fun k ↦ subst g (cfLimit (fun j ↦ a (k + j)) (fun j ↦ b (k + j)))
  have hh : ∀ k, h k = subst g (a k) + subst g (b k) * Ring.inverse (h (k + 1)) := fun k ↦ by
    let ak := fun j ↦ a (k + j)
    let bk := fun j ↦ b (k + j)
    have hshift := cfLimit_eq_add_mul_inv (a := ak) (b := bk)
      (fun j ↦ ha (k + j)) (fun j ↦ hb (k + j))
    have hu : IsUnit (cfLimit (fun j ↦ ak (j + 1)) (fun j ↦ bk (j + 1))) :=
      isUnit_cfLimit (ha (k + 1)) (hb (k + 1))
    have hmap := congrArg ((substAlgHom (R := A) hg).toRingHom) hshift
    rw [map_add, map_mul, hu.map_ringInverse (substAlgHom (R := A) hg).toRingHom] at hmap
    simpa [h, ak, bk, Nat.add_assoc, Nat.add_comm 1, substAlgHom_apply] using hmap
  simpa [h] using eq_cfLimit_of_shift ha' hb' hh

/-- Functoriality of `PowerSeries.cfTail` under the single-variable embedding
`PowerSeries.toMvPowerSeries i`. -/
theorem toMvPowerSeries_cfTail (i : σ) {a b : ℕ → PowerSeries A}
    (ha : ∀ k, IsUnit (PowerSeries.constantCoeff (a k)))
    (hb : ∀ k, PowerSeries.constantCoeff (b k) = 0)
    {t : PowerSeries A} (ht : IsUnit (PowerSeries.constantCoeff t)) (m : ℕ) :
    PowerSeries.toMvPowerSeries i (PowerSeries.cfTail a b m t) =
      PowerSeries.cfTail (fun k ↦ PowerSeries.toMvPowerSeries i (a k))
        (fun k ↦ PowerSeries.toMvPowerSeries i (b k)) m (PowerSeries.toMvPowerSeries i t) :=
  rename_cfTail (fun _ : Unit ↦ i) ha hb ht m

/-- Functoriality of `PowerSeries.cfConv` under the single-variable embedding
`PowerSeries.toMvPowerSeries i`. -/
theorem toMvPowerSeries_cfConv (i : σ) {a b : ℕ → PowerSeries A}
    (ha : ∀ k, IsUnit (PowerSeries.constantCoeff (a k)))
    (hb : ∀ k, PowerSeries.constantCoeff (b k) = 0) (m : ℕ) :
    PowerSeries.toMvPowerSeries i (PowerSeries.cfConv a b m) =
      PowerSeries.cfConv (fun k ↦ PowerSeries.toMvPowerSeries i (a k))
        (fun k ↦ PowerSeries.toMvPowerSeries i (b k)) m :=
  rename_cfConv (fun _ : Unit ↦ i) ha hb m

/-- Embedding bridge between `PowerSeries.cfLimit` and `MvPowerSeries.cfLimit` along
`PowerSeries.toMvPowerSeries i`. -/
theorem toMvPowerSeries_cfLimit (i : σ) {a b : ℕ → PowerSeries A}
    (ha : ∀ k, IsUnit (PowerSeries.constantCoeff (a k)))
    (hb : ∀ k, PowerSeries.constantCoeff (b k) = 0) :
    PowerSeries.toMvPowerSeries i (PowerSeries.cfLimit a b) =
      cfLimit (fun k ↦ PowerSeries.toMvPowerSeries i (a k))
        (fun k ↦ PowerSeries.toMvPowerSeries i (b k)) := by
  have ha' : ∀ k, IsUnit (constantCoeff (PowerSeries.toMvPowerSeries i (a k))) := fun k ↦ by
    rw [PowerSeries.toMvPowerSeries_apply, constantCoeff_rename]
    exact ha k
  have hb' : ∀ k, constantCoeff (PowerSeries.toMvPowerSeries i (b k)) = 0 := fun k ↦ by
    rw [PowerSeries.toMvPowerSeries_apply, constantCoeff_rename]
    exact hb k
  let g : ℕ → MvPowerSeries σ A :=
    fun k ↦ PowerSeries.toMvPowerSeries i (PowerSeries.cfLimit (fun j ↦ a (k + j))
      (fun j ↦ b (k + j)))
  have hg : ∀ k, g k = PowerSeries.toMvPowerSeries i (a k) +
      PowerSeries.toMvPowerSeries i (b k) * Ring.inverse (g (k + 1)) := fun k ↦ by
    let ak := fun j ↦ a (k + j)
    let bk := fun j ↦ b (k + j)
    have hshift := PowerSeries.cfLimit_eq_add_mul_inv (a := ak) (b := bk)
      (fun j ↦ ha (k + j)) (fun j ↦ hb (k + j))
    have hu : IsUnit (PowerSeries.cfLimit (fun j ↦ ak (j + 1)) (fun j ↦ bk (j + 1))) :=
      PowerSeries.isUnit_cfLimit (ha (k + 1)) (hb (k + 1))
    have hmap := congrArg ((PowerSeries.toMvPowerSeries (σ := σ) i).toRingHom) hshift
    rw [map_add, map_mul, hu.map_ringInverse (PowerSeries.toMvPowerSeries (σ := σ) i).toRingHom]
      at hmap
    simpa [g, ak, bk, Nat.add_assoc, Nat.add_comm 1] using hmap
  simpa [g] using eq_cfLimit_of_shift ha' hb' hg

/-- Over `Unit`, `MvPowerSeries.cfLimit` coincides identically with `PowerSeries.cfLimit`. -/
theorem cfLimit_unit_eq_powerSeries (a b : ℕ → PowerSeries A) :
    cfLimit a b = PowerSeries.cfLimit a b := by
  refine PowerSeries.ext fun n ↦ ?_
  change coeff (Finsupp.single () n) (cfLimit a b) =
    PowerSeries.coeff n (PowerSeries.cfLimit a b)
  rw [coeff_cfLimit, Finsupp.degree_single, PowerSeries.coeff_cfLimit]
  rfl

end Functoriality

section Witnesses

private lemma antidiag_fin_two (d : Fin 2 →₀ ℕ) (S : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)))
    (hS : ∀ p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ),
      p ∈ S ↔ p.1 0 + p.2 0 = d 0 ∧ p.1 1 + p.2 1 = d 1) :
    Finset.antidiagonal d = S := by
  ext p
  rw [Finset.mem_antidiagonal, hS, Finsupp.ext_iff, Fin.forall_fin_two]
  rfl

private lemma coeff_mul_single_zero_one (f g : MvPowerSeries (Fin 2) ℤ) :
    coeff (Finsupp.single 0 1) (f * g) =
      coeff 0 f * coeff (Finsupp.single 0 1) g +
        coeff (Finsupp.single 0 1) f * coeff 0 g := by
  classical
  rw [coeff_mul]
  have hsub : Finset.antidiagonal (Finsupp.single (0 : Fin 2) 1) =
      {(0, Finsupp.single 0 1), (Finsupp.single 0 1, 0)} := by
    refine antidiag_fin_two _ _ fun ⟨u, v⟩ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finsupp.ext_iff,
      Fin.forall_fin_two, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Fin.isValue]
    norm_num
    omega
  rw [hsub, Finset.sum_pair (by simp [Finsupp.ext_iff])]

private lemma coeff_mul_single_one_one (f g : MvPowerSeries (Fin 2) ℤ) :
    coeff (Finsupp.single 1 1) (f * g) =
      coeff 0 f * coeff (Finsupp.single 1 1) g +
        coeff (Finsupp.single 1 1) f * coeff 0 g := by
  classical
  rw [coeff_mul]
  have hsub : Finset.antidiagonal (Finsupp.single (1 : Fin 2) 1) =
      {(0, Finsupp.single 1 1), (Finsupp.single 1 1, 0)} := by
    refine antidiag_fin_two _ _ fun ⟨u, v⟩ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finsupp.ext_iff,
      Fin.forall_fin_two, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Fin.isValue]
    norm_num
    omega
  rw [hsub, Finset.sum_pair (by simp [Finsupp.ext_iff])]

private lemma coeff_mul_single_zero_two (f g : MvPowerSeries (Fin 2) ℤ) :
    coeff (Finsupp.single 0 2) (f * g) =
      coeff 0 f * coeff (Finsupp.single 0 2) g +
        coeff (Finsupp.single 0 1) f * coeff (Finsupp.single 0 1) g +
        coeff (Finsupp.single 0 2) f * coeff 0 g := by
  classical
  rw [coeff_mul]
  have hsub : Finset.antidiagonal (Finsupp.single (0 : Fin 2) 2) =
      {(0, Finsupp.single 0 2), (Finsupp.single 0 1, Finsupp.single 0 1),
        (Finsupp.single 0 2, 0)} := by
    refine antidiag_fin_two _ _ fun ⟨u, v⟩ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finsupp.ext_iff,
      Fin.forall_fin_two, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Fin.isValue]
    norm_num
    omega
  rw [hsub, Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two]),
    Finset.sum_pair (by simp [Finsupp.ext_iff, Fin.forall_fin_two])]
  ring

private lemma coeff_mul_single_one_two (f g : MvPowerSeries (Fin 2) ℤ) :
    coeff (Finsupp.single 1 2) (f * g) =
      coeff 0 f * coeff (Finsupp.single 1 2) g +
        coeff (Finsupp.single 1 1) f * coeff (Finsupp.single 1 1) g +
        coeff (Finsupp.single 1 2) f * coeff 0 g := by
  classical
  rw [coeff_mul]
  have hsub : Finset.antidiagonal (Finsupp.single (1 : Fin 2) 2) =
      {(0, Finsupp.single 1 2), (Finsupp.single 1 1, Finsupp.single 1 1),
        (Finsupp.single 1 2, 0)} := by
    refine antidiag_fin_two _ _ fun ⟨u, v⟩ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finsupp.ext_iff,
      Fin.forall_fin_two, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Fin.isValue]
    norm_num
    omega
  rw [hsub, Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two]),
    Finset.sum_pair (by simp [Finsupp.ext_iff, Fin.forall_fin_two])]
  ring

private lemma coeff_mul_single_zero_add_one (f g : MvPowerSeries (Fin 2) ℤ) :
    coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (f * g) =
      coeff 0 f * coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g +
        coeff (Finsupp.single 0 1) f * coeff (Finsupp.single 1 1) g +
        coeff (Finsupp.single 1 1) f * coeff (Finsupp.single 0 1) g +
        coeff (Finsupp.single 0 1 + Finsupp.single 1 1) f * coeff 0 g := by
  classical
  rw [coeff_mul]
  have hsub : Finset.antidiagonal (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) =
      {(0, Finsupp.single 0 1 + Finsupp.single 1 1),
        (Finsupp.single 0 1, Finsupp.single 1 1),
        (Finsupp.single 1 1, Finsupp.single 0 1),
        (Finsupp.single 0 1 + Finsupp.single 1 1, 0)} := by
    refine antidiag_fin_two _ _ fun ⟨u, v⟩ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finsupp.ext_iff,
      Fin.forall_fin_two, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Fin.isValue]
    norm_num
    omega
  rw [hsub, Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two]),
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two]),
    Finset.sum_pair (by simp [Finsupp.ext_iff, Fin.forall_fin_two])]
  ring

/-- Concrete `[Nontrivial]` bivariate positive witness over `MvPowerSeries (Fin 2) ℤ`: the constant
continued fraction `g = cfLimit (fun _ ↦ 1) (fun _ ↦ -(X 0 + X 1))` satisfies the quadratic
equation `(1 - g) * g = X 0 + X 1` and has exact low-degree multi-index coefficients. -/
theorem cfLimit_one_neg_X_add_X_int :
    let g : MvPowerSeries (Fin 2) ℤ := cfLimit (fun _ ↦ 1) (fun _ ↦ -(X 0 + X 1))
    (1 - g) * g = X 0 + X 1 ∧
      coeff 0 g = 1 ∧
      coeff (Finsupp.single 0 1) g = -1 ∧
      coeff (Finsupp.single 1 1) g = -1 ∧
      coeff (Finsupp.single 0 2) g = -1 ∧
      coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g = -2 ∧
      coeff (Finsupp.single 1 2) g = -1 := by
  intro g
  have ha : ∀ _ : ℕ, IsUnit (constantCoeff (1 : MvPowerSeries (Fin 2) ℤ)) := fun _ ↦ by
    rw [constantCoeff_one]; exact isUnit_one
  have hb : ∀ _ : ℕ, constantCoeff (-(X 0 + X 1 : MvPowerSeries (Fin 2) ℤ)) = 0 := fun _ ↦ by
    simp
  have hshift : g = 1 + (-(X 0 + X 1)) * Ring.inverse g := cfLimit_eq_add_mul_inv ha hb
  have hgu : IsUnit g := isUnit_cfLimit (ha 0) (hb 0)
  have hquad : (1 - g) * g = X 0 + X 1 := by
    have hmul : g * g = g - (X 0 + X 1) := by
      calc
        g * g = (1 + (-(X 0 + X 1)) * Ring.inverse g) * g := congrArg (· * g) hshift
        _ = g + (-(X 0 + X 1)) * (Ring.inverse g * g) := by ring
        _ = g - (X 0 + X 1) := by rw [Ring.inverse_mul_cancel g hgu, mul_one]; ring
    linear_combination -hmul
  have hconst : constantCoeff g = 1 := by
    rw [constantCoeff_cfLimit (hb 0), constantCoeff_one]
  have hc0 : coeff 0 g = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, hconst]
  have hc10 : coeff (Finsupp.single 0 1) g = -1 := by
    have h := congrArg (coeff (Finsupp.single 0 1)) hquad
    rw [coeff_mul_single_zero_one] at h
    classical
    simp [hconst, coeff_one, coeff_X, Finsupp.ext_iff, Fin.forall_fin_two,
      Finsupp.single_apply, Fin.isValue] at h
    omega
  have hc01 : coeff (Finsupp.single 1 1) g = -1 := by
    have h := congrArg (coeff (Finsupp.single 1 1)) hquad
    rw [coeff_mul_single_one_one] at h
    classical
    simp [hconst, coeff_one, coeff_X, Finsupp.ext_iff, Fin.forall_fin_two,
      Finsupp.single_apply, Fin.isValue] at h
    omega
  have hc20 : coeff (Finsupp.single 0 2) g = -1 := by
    have h := congrArg (coeff (Finsupp.single 0 2)) hquad
    rw [coeff_mul_single_zero_two] at h
    classical
    simp [hconst, hc10, coeff_one, coeff_X, Finsupp.ext_iff, Fin.forall_fin_two,
      Finsupp.single_apply, Fin.isValue] at h
    omega
  have hc11 : coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g = -2 := by
    have h := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hquad
    rw [coeff_mul_single_zero_add_one] at h
    classical
    simp [hconst, hc10, hc01, coeff_one, coeff_X, Finsupp.ext_iff,
      Finsupp.single_apply, Fin.isValue] at h
    omega
  have hc02 : coeff (Finsupp.single 1 2) g = -1 := by
    have h := congrArg (coeff (Finsupp.single 1 2)) hquad
    rw [coeff_mul_single_one_two] at h
    classical
    simp [hconst, hc01, coeff_one, coeff_X, Finsupp.ext_iff, Fin.forall_fin_two,
      Finsupp.single_apply, Fin.isValue] at h
    omega
  exact ⟨hquad, hc0, hc10, hc01, hc20, hc11, hc02⟩

/-- Concrete weighted-order stabilization witness over `MvPowerSeries (Fin 2) ℤ` with non-uniform
weights `w = ![2, 0]` (where `X 1` has weight `0`): for `a _ = 1 + X 1` and `b _ = X 0`,
`cfLimit a b` agrees with `PowerSeries.cfConv a b 1` at every multi-index `d` with `d.weight w < 4`
(in particular at `Finsupp.single 0 1 + Finsupp.single 1 5`, whose total degree `6` exceeds `4`). -/
theorem cfLimit_weighted_stabilization_int :
    let w : Fin 2 → ℕ := ![2, 0]
    let a : ℕ → MvPowerSeries (Fin 2) ℤ := fun _ ↦ 1 + X 1
    let b : ℕ → MvPowerSeries (Fin 2) ℤ := fun _ ↦ X 0
    (∀ d : Fin 2 →₀ ℕ, d.weight w < 4 →
      coeff d (cfLimit a b) = coeff d (PowerSeries.cfConv a b 1)) ∧
      coeff (Finsupp.single 0 1 + Finsupp.single 1 5) (cfLimit a b) =
        coeff (Finsupp.single 0 1 + Finsupp.single 1 5) (PowerSeries.cfConv a b 1) := by
  intro w a b
  have ha : ∀ _ : ℕ, IsUnit (constantCoeff (1 + X 1 : MvPowerSeries (Fin 2) ℤ)) := fun _ ↦ by
    rw [map_add, constantCoeff_one, constantCoeff_X, add_zero]
    exact isUnit_one
  have hb : ∀ _ : ℕ, (2 : ℕ∞) ≤ (X 0 : MvPowerSeries (Fin 2) ℤ).weightedOrder w := fun _ ↦ by
    rw [X_def, weightedOrder_monomial_of_ne_zero w one_ne_zero, Finsupp.weight_single]
    simp [w]
  refine ⟨fun d hd ↦ coeff_cfLimit_eq_coeff_cfConv_of_lt_weight w ha hb (m := 1) hd, ?_⟩
  apply coeff_cfLimit_eq_coeff_cfConv_of_lt_weight w ha hb (m := 1)
  simp [w, Finsupp.weight_single]

/-- Concrete total-order-`2` stabilization witness over `MvPowerSeries (Fin 2) ℤ`: for `a _ = 1`
and `b _ = X 0 * X 1`, `cfLimit a b` agrees with `PowerSeries.cfConv a b 1 = 1 + X 0 * X 1` at
every multi-index `d` of total degree `< 4`. -/
theorem cfLimit_one_X_mul_X_int :
    ∀ d : Fin 2 →₀ ℕ, d.degree < 4 →
      coeff d (cfLimit (fun _ : ℕ ↦ (1 : MvPowerSeries (Fin 2) ℤ))
        (fun _ : ℕ ↦ (X 0 : MvPowerSeries (Fin 2) ℤ) * X 1)) =
      coeff d (1 + (X 0 : MvPowerSeries (Fin 2) ℤ) * X 1) := by
  have ha : ∀ _ : ℕ, IsUnit (constantCoeff (1 : MvPowerSeries (Fin 2) ℤ)) := fun _ ↦ by
    rw [constantCoeff_one]; exact isUnit_one
  have hb : ∀ _ : ℕ, (2 : ℕ∞) ≤ ((X 0 : MvPowerSeries (Fin 2) ℤ) * X 1).order := fun _ ↦ by
    have hX0 : (1 : ℕ∞) ≤ (X 0 : MvPowerSeries (Fin 2) ℤ).order :=
      one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X 0)
    have hX1 : (1 : ℕ∞) ≤ (X 1 : MvPowerSeries (Fin 2) ℤ).order :=
      one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X 1)
    exact (show (2 : ℕ∞) = 1 + 1 by norm_num).symm.trans_le
      ((add_le_add hX0 hX1).trans le_order_mul)
  intro d hd
  rw [coeff_cfLimit_eq_coeff_cfConv ha hb (m := 1) hd]
  simp [PowerSeries.cfConv_succ]

/-- Sharpness witness for the unit-constant-term hypothesis: in `MvPowerSeries (Fin 2) ℤ`, when
`a 0 = 1`, `a (k + 1) = X 0` (a non-unit), and `b _ = X 0 + X 1`, the convergent
`PowerSeries.cfConv a b 1` hits `Ring.inverse (X 0) = 0` and disagrees with
`PowerSeries.cfNum a b 1 * Ring.inverse (PowerSeries.cfDen a b 1)`. -/
theorem cfConv_one_ne_cfNum_mul_inv_cfDen_nonunit_int :
    let a : ℕ → MvPowerSeries (Fin 2) ℤ := fun k ↦ if k = 0 then 1 else X 0
    let b : ℕ → MvPowerSeries (Fin 2) ℤ := fun _ ↦ X 0 + X 1
    ¬ IsUnit (PowerSeries.cfDen a b 1) ∧
      PowerSeries.cfConv a b 1 ≠
        PowerSeries.cfNum a b 1 * Ring.inverse (PowerSeries.cfDen a b 1) := by
  intro a b
  have hX : ¬ IsUnit (X 0 : MvPowerSeries (Fin 2) ℤ) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hinvX : Ring.inverse (X 0 : MvPowerSeries (Fin 2) ℤ) = 0 := Ring.inverse_non_unit (X 0) hX
  refine ⟨by simpa [a] using hX, ?_⟩
  have hconv : PowerSeries.cfConv a b 1 = 1 := by
    simp [PowerSeries.cfConv_succ, a, b, hinvX]
  have hquot : PowerSeries.cfNum a b 1 * Ring.inverse (PowerSeries.cfDen a b 1) = 0 := by
    simp [PowerSeries.cfDen_one, a, hinvX]
  rw [hconv, hquot]
  exact one_ne_zero

/-- Sharpness witness for `constantCoeff (b k) = 0`: in `MvPowerSeries (Fin 2) ℤ`, when `a _ = 1`
and `b _ = -1`, the convergents oscillate (`0 ↦ 1`, `1 ↦ 0`, `2 ↦ 1`), failing even
constant-coefficient stabilization. -/
theorem cfConv_oscillates_of_unit_partial_num_int :
    let a : ℕ → MvPowerSeries (Fin 2) ℤ := fun _ ↦ 1
    let b : ℕ → MvPowerSeries (Fin 2) ℤ := fun _ ↦ -1
    PowerSeries.cfConv a b 0 = 1 ∧
      PowerSeries.cfConv a b 1 = 0 ∧
      PowerSeries.cfConv a b 2 = 1 ∧
      coeff 0 (PowerSeries.cfConv a b 1) ≠ coeff 0 (PowerSeries.cfConv a b 0) := by
  intro a b
  have h0 : PowerSeries.cfConv a b 0 = 1 := rfl
  have h1 : PowerSeries.cfConv a b 1 = 0 := by
    simp [PowerSeries.cfConv_succ, a, b]
  have h2 : PowerSeries.cfConv a b 2 = 1 := by
    rw [PowerSeries.cfConv_succ]
    change (1 : MvPowerSeries (Fin 2) ℤ) + (-1) * Ring.inverse (PowerSeries.cfConv a b 1) = 1
    rw [h1, Ring.inverse_zero, mul_zero, add_zero]
  refine ⟨h0, h1, h2, ?_⟩
  rw [h0, h1]
  simp

end Witnesses

end MvPowerSeries
