module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Formal Modular $q$-Units, Kato's $c$-Smoothed Siegel Units, and Cyclotomic Norm Laws

Under standard Lean axioms, this module develops the algebraic $q$-expansion theory of modular
Euler--Siegel units, logarithmic $q$-derivatives, weight-$2$ Eisenstein $q$-series, Hecke $U_p$ and
$V_p$ operators, and cyclotomic norm compatibility following K. Kato (2004), *Astérisque* **295**,
§§1.1--2.5 (Prop. 1.3, Thm. 1.4, Prop. 2.3) and D. Kubert & S. Lang (1981), *Modular Units*, Ch. 2.

## Main declarations

* `eulerQInvSeries`, `eulerQFactor`: formal $1$-unit $1 - a X^d$ in `(PowerSeries R)ˣ`.
* `qLogDeriv`, `qLogDerivAddHom`, `qLogDerivMulHom`, `coeff_qLogDeriv_eulerQFactor`: logarithmic
  $q$-derivative and divisor-power expansion.
* `FormalQUnit`, `eisensteinQSeries`, `eisensteinQSeriesAddHom`, `eisensteinQSeriesMulHom`:
  Laurent $q$-unit group $q^{\mathrm{ord}} \cdot u(q)$ and weight-$2$ Eisenstein homomorphism.
* `upSeries`, `vpSeries`, `vpSeriesUnit`, `vpFormalQUnit`, `smoothedEulerQFactor`,
  `eulerInfiniteQUnit`, `smoothedDivisorSum`, `smoothedEulerProduct`: Hecke and $c$-smoothing.
* `prod_eulerQFactor_primitiveRoot`, `prod_smoothedEulerQFactor_primitiveRoot`: Kato Prop. 2.3.
* `integralSiegelQUnitC7N5`, `cyclotomicThreeQUnit`, `not_isUnit_two_sub_X_int`,
  `not_twelve_mul_dvd_siegelSmoothedOrdNum_of_not_coprime_six`: producers and sharpness.
-/

@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.SiegelFormalUnit

/-! ### 1. Formal $1$-unit Euler--Siegel factors and geometric-series inverses -/

section EulerQFactor

variable (R : Type*) [CommRing R]

/-- Explicit geometric formal power series inverse of `1 - a • X ^ d` over `R`. -/
noncomputable def eulerQInvSeries (d : ℕ) (a : R) : PowerSeries R :=
  if d = 0 then 1 else PowerSeries.mk fun n => if d ∣ n then a ^ (n / d) else 0

/-- At `d = 0`, `eulerQInvSeries R 0 a` evaluates to `1`. -/
@[scoped simp] theorem eulerQInvSeries_zero (a : R) : eulerQInvSeries R 0 a = 1 := by
  simp [eulerQInvSeries]

/-- For `0 < d`, `eulerQInvSeries R d a` is given by divisor-quotient powers of `a`. -/
theorem eulerQInvSeries_of_pos {d : ℕ} (hd : 0 < d) (a : R) :
    eulerQInvSeries R d a = PowerSeries.mk fun n => if d ∣ n then a ^ (n / d) else 0 := by
  rw [eulerQInvSeries, ite_eq_right hd.ne']

/-- Coefficient formula for `eulerQInvSeries R d a` when `0 < d`. -/
theorem coeff_eulerQInvSeries_of_pos {d : ℕ} (hd : 0 < d) (a : R) (n : ℕ) :
    PowerSeries.coeff n (eulerQInvSeries R d a) = if d ∣ n then a ^ (n / d) else 0 := by
  rw [eulerQInvSeries_of_pos R hd a, PowerSeries.coeff_mk]

/-- The constant coefficient of `eulerQInvSeries R d a` is always `1`. -/
@[scoped simp] theorem constantCoeff_eulerQInvSeries (d : ℕ) (a : R) :
    PowerSeries.constantCoeff (eulerQInvSeries R d a) = 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eulerQInvSeries_of_pos R hd a 0]
    simp

/-- Strictly positive coefficients of `eulerQInvSeries R d a` below degree `d` vanish. -/
theorem coeff_eulerQInvSeries_eq_zero_of_lt {d n : ℕ} (hn : 0 < n) (hnd : n < d) (a : R) :
    PowerSeries.coeff n (eulerQInvSeries R d a) = 0 := by
  rw [coeff_eulerQInvSeries_of_pos R (hn.trans hnd) a n]
  exact ite_eq_right (Nat.not_dvd_of_pos_of_lt hn hnd)

/-- Expresses `eulerQInvSeries R d a` for `d ≠ 0` via `PowerSeries.expand`. -/
theorem eulerQInvSeries_eq_expand_geom {d : ℕ} (hd : d ≠ 0) (a : R) :
    eulerQInvSeries R d a = PowerSeries.expand d hd (PowerSeries.mk fun m => a ^ m) := by
  ext n
  rw [coeff_eulerQInvSeries_of_pos R (Nat.pos_of_ne_zero hd) a n, PowerSeries.coeff_expand]
  split_ifs with hdn
  · rw [PowerSeries.coeff_mk]
  · rfl

/-- Degree-`1` geometric-series identity `(1 - a • X) * ∑_{m ≥ 0} a ^ m X ^ m = 1`. -/
theorem one_sub_smul_X_mul_geom (a : R) :
    (1 - a • PowerSeries.X : PowerSeries R) * (PowerSeries.mk fun m => a ^ m) = 1 := by
  ext n
  rw [sub_mul, one_mul, PowerSeries.smul_eq_C_mul, mul_assoc]
  cases n with
  | zero => simp
  | succ m =>
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), pow_succ',
      sub_self]

/-- Right-inverse identity `(1 - a • X ^ d) * eulerQInvSeries R d a = 1` for `0 < d`. -/
theorem one_sub_smul_X_pow_mul_eulerQInvSeries {d : ℕ} (hd : 0 < d) (a : R) :
    (1 - a • PowerSeries.X ^ d : PowerSeries R) * eulerQInvSeries R d a = 1 := by
  rw [eulerQInvSeries_eq_expand_geom R hd.ne' a]
  have hexp : (1 - a • PowerSeries.X ^ d : PowerSeries R) =
      PowerSeries.expand d hd.ne' (1 - a • PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.expand_smul, PowerSeries.expand_X]
  rw [hexp, ← map_mul, one_sub_smul_X_mul_geom R a, map_one]

/-- Left-inverse identity `eulerQInvSeries R d a * (1 - a • X ^ d) = 1` for `0 < d`. -/
theorem eulerQInvSeries_mul_one_sub_smul_X_pow {d : ℕ} (hd : 0 < d) (a : R) :
    eulerQInvSeries R d a * (1 - a • PowerSeries.X ^ d : PowerSeries R) = 1 := by
  rw [mul_comm]
  exact one_sub_smul_X_pow_mul_eulerQInvSeries R hd a

/-- Formal $1$-unit Euler--Siegel factor `1 - a • X ^ d` in `(PowerSeries R)ˣ` (`1` at `d = 0`). -/
noncomputable def eulerQFactor (d : ℕ) (a : R) : (PowerSeries R)ˣ :=
  if hd : d = 0 then 1
  else
    { val := 1 - a • PowerSeries.X ^ d
      inv := eulerQInvSeries R d a
      val_inv := one_sub_smul_X_pow_mul_eulerQInvSeries R (Nat.pos_of_ne_zero hd) a
      inv_val := eulerQInvSeries_mul_one_sub_smul_X_pow R (Nat.pos_of_ne_zero hd) a }

/-- At `d = 0`, `eulerQFactor R 0 a` is `1`. -/
@[scoped simp] theorem eulerQFactor_zero_left (a : R) : eulerQFactor R 0 a = 1 := by
  simp [eulerQFactor]

/-- For `0 < d`, `(eulerQFactor R d a : PowerSeries R) = 1 - a • X ^ d`. -/
theorem val_eulerQFactor {d : ℕ} (hd : 0 < d) (a : R) :
    ((eulerQFactor R d a : (PowerSeries R)ˣ) : PowerSeries R) = 1 - a • PowerSeries.X ^ d := by
  simp [eulerQFactor, hd.ne']

/-- The underlying inverse series of `eulerQFactor R d a` is `eulerQInvSeries R d a`. -/
@[scoped simp] theorem val_inv_eulerQFactor (d : ℕ) (a : R) :
    (((eulerQFactor R d a)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = eulerQInvSeries R d a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [eulerQFactor, dite_eq_right hd.ne']
    rfl

/-- At `a = 0`, `eulerQFactor R d 0 = 1` for every `d : ℕ`. -/
@[scoped simp] theorem eulerQFactor_zero_right (d : ℕ) : eulerQFactor R d 0 = 1 := by
  ext1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [val_eulerQFactor R hd 0]
    simp

/-- Every `eulerQFactor R d a` has constant coefficient `1`. -/
@[scoped simp] theorem constantCoeff_eulerQFactor (d : ℕ) (a : R) :
    PowerSeries.constantCoeff (eulerQFactor R d a : PowerSeries R) = 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [val_eulerQFactor R hd a, map_sub, map_one, PowerSeries.constantCoeff_smul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hd.ne', smul_zero, sub_zero]

/-- Explicit coefficient formula for `eulerQFactor R d a` when `0 < d`. -/
theorem coeff_eulerQFactor_of_pos {d : ℕ} (hd : 0 < d) (a : R) (n : ℕ) :
    PowerSeries.coeff n (eulerQFactor R d a : PowerSeries R) =
      if n = 0 then 1 else if n = d then -a else 0 := by
  rw [val_eulerQFactor R hd a, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_smul,
    PowerSeries.coeff_X_pow, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hd.ne]
  · rw [ite_eq_right hn0, ite_eq_right hn0, zero_sub]
    split_ifs with hnd
    · ring
    · ring

/-- Strictly positive coefficients of `eulerQFactor R d a` below degree `d` vanish. -/
theorem coeff_eulerQFactor_eq_zero_of_lt {d n : ℕ} (hn : 0 < n) (hnd : n < d) (a : R) :
    PowerSeries.coeff n (eulerQFactor R d a : PowerSeries R) = 0 := by
  rw [coeff_eulerQFactor_of_pos R (hn.trans hnd) a n, ite_eq_right hn.ne', ite_eq_right hnd.ne]

/-- Functoriality of `eulerQFactor` along any ring homomorphism `φ : R →+* S`. -/
theorem map_eulerQFactor {S : Type*} [CommRing S] (φ : R →+* S) (d : ℕ) (a : R) :
    Units.map (PowerSeries.map φ : PowerSeries R →* PowerSeries S) (eulerQFactor R d a) =
      eulerQFactor S d (φ a) := by
  ext1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · change PowerSeries.map φ (eulerQFactor R d a : PowerSeries R) =
      (eulerQFactor S d (φ a) : PowerSeries S)
    rw [val_eulerQFactor R hd a, val_eulerQFactor S hd (φ a), map_sub, map_one,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, map_pow,
      PowerSeries.map_X]

end EulerQFactor

/-! ### 2. Logarithmic $q$-derivative homomorphism and divisor-power expansion -/

section QLogDeriv

variable {R : Type*} [CommRing R]

/-- Logarithmic $q$-derivative `X * (d/dX u) * u⁻¹` of a unit `u : (PowerSeries R)ˣ`. -/
noncomputable def qLogDeriv (u : (PowerSeries R)ˣ) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative (u : PowerSeries R) * u.inv

/-- Unfolding `qLogDeriv u` in terms of `((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)`. -/
theorem qLogDeriv_def (u : (PowerSeries R)ˣ) :
    qLogDeriv u = PowerSeries.X * PowerSeries.derivative (u : PowerSeries R) *
      ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := rfl

/-- Clearing `u⁻¹` in `qLogDeriv u` recovers `X * derivative u`. -/
theorem qLogDeriv_mul_val (u : (PowerSeries R)ˣ) :
    qLogDeriv u * (u : PowerSeries R) =
      PowerSeries.X * PowerSeries.derivative (u : PowerSeries R) := by
  rw [qLogDeriv_def, mul_assoc, Units.inv_mul, mul_one]

/-- The constant term of `qLogDeriv u` vanishes for every `u : (PowerSeries R)ˣ`. -/
@[scoped simp] theorem constantCoeff_qLogDeriv (u : (PowerSeries R)ˣ) :
    PowerSeries.constantCoeff (qLogDeriv u) = 0 := by
  rw [qLogDeriv_def, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_mul]

/-- Shifted coefficient formula for `qLogDeriv u` at `n + 1`. -/
theorem coeff_succ_qLogDeriv (u : (PowerSeries R)ˣ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (qLogDeriv u) = PowerSeries.coeff n
      (PowerSeries.derivative (u : PowerSeries R) *
        ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by
  rw [qLogDeriv_def, mul_assoc, PowerSeries.coeff_succ_X_mul]

/-- `qLogDeriv` maps `1` to `0`. -/
@[scoped simp] theorem qLogDeriv_one : qLogDeriv (1 : (PowerSeries R)ˣ) = 0 := by
  rw [qLogDeriv_def, Units.val_one, PowerSeries.derivative_one, mul_zero, zero_mul]

/-- Multiplicative-to-additive law `qLogDeriv (u * v) = qLogDeriv u + qLogDeriv v`. -/
theorem qLogDeriv_mul (u v : (PowerSeries R)ˣ) :
    qLogDeriv (u * v) = qLogDeriv u + qLogDeriv v := by
  apply Units.mul_left_inj (u * v) |>.mp
  rw [qLogDeriv_mul_val, add_mul, Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hu : qLogDeriv u * ((u : PowerSeries R) * (v : PowerSeries R)) =
      (qLogDeriv u * (u : PowerSeries R)) * (v : PowerSeries R) := by ring
  have hv : qLogDeriv v * ((u : PowerSeries R) * (v : PowerSeries R)) =
      (qLogDeriv v * (v : PowerSeries R)) * (u : PowerSeries R) := by ring
  rw [hu, hv, qLogDeriv_mul_val, qLogDeriv_mul_val]
  ring

end QLogDeriv

/-- Bundled additive homomorphism `Additive ((PowerSeries R)ˣ) →+ PowerSeries R`. -/
noncomputable def qLogDerivAddHom (R : Type*) [CommRing R] :
    Additive ((PowerSeries R)ˣ) →+ PowerSeries R where
  toFun u := qLogDeriv (Additive.toMul u)
  map_zero' := qLogDeriv_one
  map_add' u v := qLogDeriv_mul (Additive.toMul u) (Additive.toMul v)

/-- Bundled multiplicative homomorphism `(PowerSeries R)ˣ →* Multiplicative (PowerSeries R)`. -/
noncomputable def qLogDerivMulHom (R : Type*) [CommRing R] :
    (PowerSeries R)ˣ →* Multiplicative (PowerSeries R) :=
  AddMonoidHom.toMultiplicativeRight (qLogDerivAddHom R)

section QLogDerivHomLaws

variable {R : Type*} [CommRing R]

/-- Evaluating `qLogDerivAddHom R` on `Additive.ofMul u` yields `qLogDeriv u`. -/
@[scoped simp] theorem qLogDerivAddHom_ofMul (u : (PowerSeries R)ˣ) :
    qLogDerivAddHom R (Additive.ofMul u) = qLogDeriv u := rfl

/-- Unwrapping `qLogDerivMulHom R u` yields `qLogDeriv u`. -/
@[scoped simp] theorem toAdd_qLogDerivMulHom (u : (PowerSeries R)ˣ) :
    Multiplicative.toAdd (qLogDerivMulHom R u) = qLogDeriv u := rfl

/-- Inversion law `qLogDeriv u⁻¹ = -qLogDeriv u`. -/
@[scoped simp] theorem qLogDeriv_inv (u : (PowerSeries R)ˣ) : qLogDeriv u⁻¹ = -qLogDeriv u :=
  map_neg (qLogDerivAddHom R) (Additive.ofMul u)

/-- Division law `qLogDeriv (u / v) = qLogDeriv u - qLogDeriv v`. -/
theorem qLogDeriv_div (u v : (PowerSeries R)ˣ) : qLogDeriv (u / v) = qLogDeriv u - qLogDeriv v :=
  map_sub (qLogDerivAddHom R) (Additive.ofMul u) (Additive.ofMul v)

/-- Natural-number power rule `qLogDeriv (u ^ n) = n • qLogDeriv u`. -/
theorem qLogDeriv_npow (u : (PowerSeries R)ˣ) (n : ℕ) : qLogDeriv (u ^ n) = n • qLogDeriv u :=
  map_nsmul (qLogDerivAddHom R) n (Additive.ofMul u)

/-- Integer power rule `qLogDeriv (u ^ m) = m • qLogDeriv u` for all `m : ℤ`. -/
theorem qLogDeriv_zpow (u : (PowerSeries R)ˣ) (m : ℤ) : qLogDeriv (u ^ m) = m • qLogDeriv u :=
  map_zsmul (qLogDerivAddHom R) m (Additive.ofMul u)

/-- Finite-product rule for `qLogDeriv` over any `Finset`. -/
theorem qLogDeriv_prod {ι : Type*} (s : Finset ι) (f : ι → (PowerSeries R)ˣ) :
    qLogDeriv (∏ i ∈ s, f i) = ∑ i ∈ s, qLogDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => rw [Finset.prod_insert his, qLogDeriv_mul, ih, Finset.sum_insert his]

/-- Naturality of `qLogDeriv` under coefficientwise ring homomorphisms `φ : R →+* S`. -/
theorem map_qLogDeriv {S : Type*} [CommRing S] (φ : R →+* S) (u : (PowerSeries R)ˣ) :
    PowerSeries.map φ (qLogDeriv u) =
      qLogDeriv (Units.map (PowerSeries.map φ : PowerSeries R →* PowerSeries S) u) := by
  have hder : PowerSeries.map φ (PowerSeries.derivative (u : PowerSeries R)) =
      PowerSeries.derivative (PowerSeries.map φ (u : PowerSeries R)) := by
    ext n
    simp [PowerSeries.coeff_derivative]
  rw [qLogDeriv_def, qLogDeriv_def, map_mul, map_mul, PowerSeries.map_X, hder]
  rfl

end QLogDerivHomLaws

/-- Simplifies `qLogDeriv (eulerQFactor R d a)` to `-(d : R) • (eulerQInvSeries R d a - 1)`. -/
theorem qLogDeriv_eulerQFactor_eq_smul_sub (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) (a : R) :
    qLogDeriv (eulerQFactor R d a) = -(d : R) • (eulerQInvSeries R d a - 1) := by
  rw [qLogDeriv_def, val_eulerQFactor R hd a, val_inv_eulerQFactor R d a, map_sub,
    PowerSeries.derivative_one, zero_sub, Derivation.map_smul, PowerSeries.derivative_pow,
    PowerSeries.derivative_X, mul_one]
  have hXpow : (PowerSeries.X : PowerSeries R) * ((d : PowerSeries R) * PowerSeries.X ^ (d - 1)) =
      (d : PowerSeries R) * PowerSeries.X ^ d := by
    calc
      (PowerSeries.X : PowerSeries R) * ((d : PowerSeries R) * PowerSeries.X ^ (d - 1)) =
          (d : PowerSeries R) * (PowerSeries.X ^ (d - 1) * PowerSeries.X) := by ring
      _ = (d : PowerSeries R) * PowerSeries.X ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hgeom : (a • PowerSeries.X ^ d : PowerSeries R) * eulerQInvSeries R d a =
      eulerQInvSeries R d a - 1 := by
    have h1 := one_sub_smul_X_pow_mul_eulerQInvSeries R hd a
    rw [sub_mul, one_mul] at h1
    linear_combination -h1
  calc
    PowerSeries.X * -(a • (↑d * PowerSeries.X ^ (d - 1))) * eulerQInvSeries R d a =
        -(PowerSeries.C (d : R) *
          ((a • PowerSeries.X ^ d : PowerSeries R) * eulerQInvSeries R d a)) := by
      rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
      calc
        PowerSeries.X * -(PowerSeries.C a * (↑d * PowerSeries.X ^ (d - 1))) *
            eulerQInvSeries R d a = -(PowerSeries.C a *
              (PowerSeries.X * (↑d * PowerSeries.X ^ (d - 1))) * eulerQInvSeries R d a) := by ring
        _ = -(PowerSeries.C (d : R) *
            ((PowerSeries.C a * PowerSeries.X ^ d) * eulerQInvSeries R d a)) := by
          rw [hXpow, map_natCast]
          ring
    _ = -(d : R) • (eulerQInvSeries R d a - 1) := by
      rw [hgeom, ← PowerSeries.smul_eq_C_mul, neg_smul]

/-- Explicit `PowerSeries.mk` divisor-power expansion of `qLogDeriv (eulerQFactor R d a)`. -/
theorem qLogDeriv_eulerQFactor_eq_mk (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) (a : R) :
    qLogDeriv (eulerQFactor R d a) = -PowerSeries.mk fun n =>
      if n = 0 then 0 else if d ∣ n then (d : R) * a ^ (n / d) else 0 := by
  ext n
  rw [qLogDeriv_eulerQFactor_eq_smul_sub R hd a, map_neg, PowerSeries.coeff_mk, neg_smul,
    map_neg, PowerSeries.coeff_smul, map_sub, coeff_eulerQInvSeries_of_pos R hd a n,
    PowerSeries.coeff_one, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ite_eq_right hn0, ite_eq_right hn0, sub_zero]
    split_ifs with hdn
    · ring
    · ring

/-- Positive-degree `n`-th coefficient formula for `qLogDeriv (eulerQFactor R d a)`. -/
theorem coeff_qLogDeriv_eulerQFactor (R : Type*) [CommRing R] {d n : ℕ} (hd : 0 < d)
    (hn : 0 < n) (a : R) :
    PowerSeries.coeff n (qLogDeriv (eulerQFactor R d a)) =
      if d ∣ n then -(d : R) * a ^ (n / d) else 0 := by
  rw [qLogDeriv_eulerQFactor_eq_mk R hd a, map_neg, PowerSeries.coeff_mk, ite_eq_right hn.ne']
  split_ifs with hdn
  · ring
  · ring

/-- Divisor-multiple `(m * d)`-th coefficient formula for `qLogDeriv (eulerQFactor R d a)`. -/
theorem coeff_mul_qLogDeriv_eulerQFactor (R : Type*) [CommRing R] {d m : ℕ} (hd : 0 < d)
    (hm : 0 < m) (a : R) :
    PowerSeries.coeff (m * d) (qLogDeriv (eulerQFactor R d a)) = -(d : R) * a ^ m := by
  rw [coeff_qLogDeriv_eulerQFactor R hd (Nat.mul_pos hm hd) a, ite_eq_left (dvd_mul_left d m),
    Nat.mul_div_cancel m hd]

/-- Non-divisible coefficients of `qLogDeriv (eulerQFactor R d a)` vanish. -/
theorem coeff_qLogDeriv_eulerQFactor_of_not_dvd (R : Type*) [CommRing R] {d n : ℕ} (hd : 0 < d)
    (hnd : ¬ d ∣ n) (a : R) :
    PowerSeries.coeff n (qLogDeriv (eulerQFactor R d a)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hnd (dvd_zero d)).elim
  · rw [coeff_qLogDeriv_eulerQFactor R hd hn a, ite_eq_right hnd]

/-! ### 3. Formal Laurent $q$-units and weight-$2$ Eisenstein $q$-series -/

/-- Formal Laurent $q$-unit `q ^ ord · oneUnit(q)` over a commutative ring `R`. -/
structure FormalQUnit (R : Type*) [CommRing R] where
  /-- Leading integer $q$-adic valuation `m` in `q ^ m · u(q)`. -/
  ord : ℤ
  /-- Invertible formal power-series factor `u(q) ∈ (PowerSeries R)ˣ`. -/
  oneUnit : (PowerSeries R)ˣ

namespace FormalQUnit

section GroupOps

variable {R : Type*} [CommRing R]

/-- Extensionality for `FormalQUnit R`. -/
theorem ext {g h : FormalQUnit R} (hord : g.ord = h.ord) (hu : g.oneUnit = h.oneUnit) : g = h := by
  cases g
  cases h
  congr

/-- Equality of `FormalQUnit R` elements reduces to equality of `ord` and `oneUnit`. -/
theorem ext_iff {g h : FormalQUnit R} : g = h ↔ g.ord = h.ord ∧ g.oneUnit = h.oneUnit :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨hord, hu⟩ => ext hord hu⟩

/-- Identity element `(0, 1)` of `FormalQUnit R`. -/
noncomputable scoped instance instOneFormalQUnit : One (FormalQUnit R) := ⟨⟨0, 1⟩⟩

/-- Multiplication `(m₁ + m₂, u₁ * u₂)` on `FormalQUnit R`. -/
noncomputable scoped instance instMulFormalQUnit : Mul (FormalQUnit R) :=
  ⟨fun g h => ⟨g.ord + h.ord, g.oneUnit * h.oneUnit⟩⟩

/-- Inversion `(-m, u⁻¹)` on `FormalQUnit R`. -/
noncomputable scoped instance instInvFormalQUnit : Inv (FormalQUnit R) :=
  ⟨fun g => ⟨-g.ord, g.oneUnit⁻¹⟩⟩

/-- Division `(m₁ - m₂, u₁ / u₂)` on `FormalQUnit R`. -/
noncomputable scoped instance instDivFormalQUnit : Div (FormalQUnit R) :=
  ⟨fun g h => ⟨g.ord - h.ord, g.oneUnit / h.oneUnit⟩⟩

/-- Natural-number power `(n • m, u ^ n)` on `FormalQUnit R`. -/
noncomputable scoped instance instPowNatFormalQUnit : Pow (FormalQUnit R) ℕ :=
  ⟨fun g n => ⟨n • g.ord, g.oneUnit ^ n⟩⟩

/-- Integer power `(k • m, u ^ k)` on `FormalQUnit R`. -/
noncomputable scoped instance instPowIntFormalQUnit : Pow (FormalQUnit R) ℤ :=
  ⟨fun g k => ⟨k • g.ord, g.oneUnit ^ k⟩⟩

/-- Abelian group structure on `FormalQUnit R` representing Laurent $q$-units `q ^ ord · u`. -/
noncomputable scoped instance instCommGroupFormalQUnit : CommGroup (FormalQUnit R) where
  mul_assoc a b c := ext (add_assoc a.ord b.ord c.ord) (mul_assoc a.oneUnit b.oneUnit c.oneUnit)
  one_mul a := ext (zero_add a.ord) (one_mul a.oneUnit)
  mul_one a := ext (add_zero a.ord) (mul_one a.oneUnit)
  mul_comm a b := ext (add_comm a.ord b.ord) (mul_comm a.oneUnit b.oneUnit)
  npow n a := a ^ n
  npow_zero a := ext (zero_nsmul a.ord) (pow_zero a.oneUnit)
  npow_succ n a := ext (succ_nsmul a.ord n) (pow_succ a.oneUnit n)
  zpow k a := a ^ k
  zpow_zero' a := ext (zero_zsmul a.ord) (zpow_zero a.oneUnit)
  zpow_succ' n a := by
    refine ext ?_ ?_
    · change ((n + 1 : ℕ) : ℤ) • a.ord = (n : ℤ) • a.ord + a.ord
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
    · change a.oneUnit ^ ((n + 1 : ℕ) : ℤ) = a.oneUnit ^ (n : ℤ) * a.oneUnit
      rw [Nat.cast_add, Nat.cast_one, zpow_add_one]
  zpow_neg' n a := by
    refine ext ?_ (zpow_negSucc a.oneUnit n)
    change Int.negSucc n • a.ord = -(((n + 1 : ℕ) : ℤ) • a.ord)
    rw [← neg_zsmul]
    rfl
  inv_mul_cancel a := ext (neg_add_cancel a.ord) (inv_mul_cancel a.oneUnit)
  div_eq_mul_inv a b := ext (sub_eq_add_neg a.ord b.ord) (div_eq_mul_inv a.oneUnit b.oneUnit)

@[scoped simp] theorem ord_one : (1 : FormalQUnit R).ord = 0 := rfl

@[scoped simp] theorem oneUnit_one : (1 : FormalQUnit R).oneUnit = 1 := rfl

@[scoped simp] theorem ord_mul (g h : FormalQUnit R) : (g * h).ord = g.ord + h.ord := rfl

@[scoped simp]
theorem oneUnit_mul (g h : FormalQUnit R) : (g * h).oneUnit = g.oneUnit * h.oneUnit := rfl

@[scoped simp] theorem ord_inv (g : FormalQUnit R) : g⁻¹.ord = -g.ord := rfl

@[scoped simp] theorem oneUnit_inv (g : FormalQUnit R) : g⁻¹.oneUnit = g.oneUnit⁻¹ := rfl

@[scoped simp] theorem ord_div (g h : FormalQUnit R) : (g / h).ord = g.ord - h.ord := rfl

@[scoped simp]
theorem oneUnit_div (g h : FormalQUnit R) : (g / h).oneUnit = g.oneUnit / h.oneUnit := rfl

@[scoped simp] theorem ord_npow (g : FormalQUnit R) (n : ℕ) : (g ^ n).ord = n • g.ord := rfl

@[scoped simp]
theorem oneUnit_npow (g : FormalQUnit R) (n : ℕ) : (g ^ n).oneUnit = g.oneUnit ^ n := rfl

@[scoped simp] theorem ord_zpow (g : FormalQUnit R) (k : ℤ) : (g ^ k).ord = k • g.ord := rfl

@[scoped simp]
theorem oneUnit_zpow (g : FormalQUnit R) (k : ℤ) : (g ^ k).oneUnit = g.oneUnit ^ k := rfl

end GroupOps

/-- Order-zero embedding of `(PowerSeries R)ˣ` into `FormalQUnit R`. -/
noncomputable def ofOneUnit (R : Type*) [CommRing R] : (PowerSeries R)ˣ →* FormalQUnit R where
  toFun u := ⟨0, u⟩
  map_one' := rfl
  map_mul' _ _ := ext (zero_add 0).symm rfl

/-- Pure monomial $q$-power `q ^ m` in `FormalQUnit R`. -/
noncomputable def qMonomial (R : Type*) [CommRing R] (m : ℤ) : FormalQUnit R := ⟨m, 1⟩

/-- Every `g : FormalQUnit R` decomposes as `qMonomial R g.ord * ofOneUnit R g.oneUnit`. -/
theorem eq_qMonomial_mul_ofOneUnit {R : Type*} [CommRing R] (g : FormalQUnit R) :
    g = qMonomial R g.ord * ofOneUnit R g.oneUnit :=
  ext (add_zero g.ord).symm (one_mul g.oneUnit).symm

/-- Coefficientwise base-change homomorphism `FormalQUnit R →* FormalQUnit S`. -/
noncomputable def map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    FormalQUnit R →* FormalQUnit S where
  toFun g := ⟨g.ord, Units.map (PowerSeries.map φ : PowerSeries R →* PowerSeries S) g.oneUnit⟩
  map_one' := ext rfl (map_one _)
  map_mul' g h := ext rfl (map_mul _ g.oneUnit h.oneUnit)

end FormalQUnit

open scoped FormalQUnit

section EisensteinQSeries

variable {R : Type*} [CommRing R]

/-- Weight-$2$ Eisenstein logarithmic $q$-series `C g.ord + qLogDeriv g.oneUnit`. -/
noncomputable def eisensteinQSeries (g : FormalQUnit R) : PowerSeries R :=
  PowerSeries.C (g.ord : R) + qLogDeriv g.oneUnit

/-- The constant coefficient of `eisensteinQSeries g` recovers `(g.ord : R)`. -/
@[scoped simp] theorem constantCoeff_eisensteinQSeries (g : FormalQUnit R) :
    PowerSeries.constantCoeff (eisensteinQSeries g) = (g.ord : R) := by
  rw [eisensteinQSeries, map_add, PowerSeries.constantCoeff_C, constantCoeff_qLogDeriv, add_zero]

/-- For `0 < n`, `coeff n (eisensteinQSeries g) = coeff n (qLogDeriv g.oneUnit)`. -/
theorem coeff_eisensteinQSeries_of_pos (g : FormalQUnit R) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (eisensteinQSeries g) = PowerSeries.coeff n (qLogDeriv g.oneUnit) := by
  rw [eisensteinQSeries, map_add, PowerSeries.coeff_C_of_ne_zero hn.ne', zero_add]

/-- `eisensteinQSeries` maps `1` to `0`. -/
@[scoped simp] theorem eisensteinQSeries_one : eisensteinQSeries (1 : FormalQUnit R) = 0 := by
  rw [eisensteinQSeries, FormalQUnit.ord_one, Int.cast_zero, map_zero, FormalQUnit.oneUnit_one,
    qLogDeriv_one, add_zero]

/-- `eisensteinQSeries` converts multiplication in `FormalQUnit R` into addition. -/
theorem eisensteinQSeries_mul (g h : FormalQUnit R) :
    eisensteinQSeries (g * h) = eisensteinQSeries g + eisensteinQSeries h := by
  rw [eisensteinQSeries, eisensteinQSeries, eisensteinQSeries, FormalQUnit.ord_mul, Int.cast_add,
    map_add, FormalQUnit.oneUnit_mul, qLogDeriv_mul]
  ring

end EisensteinQSeries

/-- Bundled additive homomorphism `Additive (FormalQUnit R) →+ PowerSeries R`. -/
noncomputable def eisensteinQSeriesAddHom (R : Type*) [CommRing R] :
    Additive (FormalQUnit R) →+ PowerSeries R where
  toFun g := eisensteinQSeries (Additive.toMul g)
  map_zero' := eisensteinQSeries_one
  map_add' g h := eisensteinQSeries_mul (Additive.toMul g) (Additive.toMul h)

/-- Bundled multiplicative homomorphism `FormalQUnit R →* Multiplicative (PowerSeries R)`. -/
noncomputable def eisensteinQSeriesMulHom (R : Type*) [CommRing R] :
    FormalQUnit R →* Multiplicative (PowerSeries R) :=
  AddMonoidHom.toMultiplicativeRight (eisensteinQSeriesAddHom R)

section EisensteinQSeriesLaws

variable {R : Type*} [CommRing R]

/-- `eisensteinQSeries` negates on inverses. -/
@[scoped simp] theorem eisensteinQSeries_inv (g : FormalQUnit R) :
    eisensteinQSeries g⁻¹ = -eisensteinQSeries g :=
  map_neg (eisensteinQSeriesAddHom R) (Additive.ofMul g)

/-- `eisensteinQSeries` converts integer powers `g ^ m` into `m • eisensteinQSeries g`. -/
theorem eisensteinQSeries_zpow (g : FormalQUnit R) (m : ℤ) :
    eisensteinQSeries (g ^ m) = m • eisensteinQSeries g :=
  map_zsmul (eisensteinQSeriesAddHom R) m (Additive.ofMul g)

/-- Finite-product rule for `eisensteinQSeries` over any `Finset`. -/
theorem eisensteinQSeries_prod {ι : Type*} (s : Finset ι) (f : ι → FormalQUnit R) :
    eisensteinQSeries (∏ i ∈ s, f i) = ∑ i ∈ s, eisensteinQSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, eisensteinQSeries_mul, ih, Finset.sum_insert his]

/-- Base-change naturality of `eisensteinQSeries` under `φ : R →+* S`. -/
theorem map_eisensteinQSeries {S : Type*} [CommRing S] (φ : R →+* S) (g : FormalQUnit R) :
    PowerSeries.map φ (eisensteinQSeries g) = eisensteinQSeries (FormalQUnit.map φ g) := by
  rw [eisensteinQSeries, eisensteinQSeries, map_add, PowerSeries.map_C, map_intCast, map_qLogDeriv]
  rfl

end EisensteinQSeriesLaws

/-! ### 4. Hecke $U_p, V_p$ operators, infinite $q$-products, and $c$-smoothed divisor sums -/

section HeckeAndSmoothing

variable {R : Type*} [CommRing R]

/-- Formal Hecke `U_p` operator on `PowerSeries R`, extracting every `p`-th Fourier coefficient. -/
noncomputable def upSeries (p : ℕ) : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun n => PowerSeries.coeff (p * n) f
  map_add' _ _ := by
    ext n
    simp
  map_smul' _ _ := by
    ext n
    simp

/-- Coefficient formula for `upSeries p f`. -/
@[scoped simp] theorem coeff_upSeries (p : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (upSeries p f) = PowerSeries.coeff (p * n) f :=
  PowerSeries.coeff_mk n (fun k => PowerSeries.coeff (p * k) f)

/-- The constant coefficient is preserved by `upSeries p`. -/
@[scoped simp] theorem constantCoeff_upSeries (p : ℕ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (upSeries p f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_upSeries, mul_zero]
  exact PowerSeries.coeff_zero_eq_constantCoeff_apply f

/-- Formal Hecke/Frobenius `V_p` endomorphism on `PowerSeries R` (`X ↦ X ^ p` for `p ≥ 1`). -/
noncomputable def vpSeries (p : ℕ) : PowerSeries R →ₐ[R] PowerSeries R :=
  if hp : p = 0 then
    { toRingHom := PowerSeries.C.comp PowerSeries.constantCoeff
      commutes' := fun _ => rfl }
  else PowerSeries.expand p hp

/-- For `0 < p`, `vpSeries p` coincides with `PowerSeries.expand p hp.ne'`. -/
theorem vpSeries_of_pos {p : ℕ} (hp : 0 < p) (f : PowerSeries R) :
    vpSeries p f = PowerSeries.expand p hp.ne' f := by simp [vpSeries, hp.ne']

/-- Coefficient of `vpSeries p f` at `p * n` when `0 < p`. -/
theorem coeff_vpSeries_mul {p : ℕ} (hp : 0 < p) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (p * n) (vpSeries p f) = PowerSeries.coeff n f := by
  rw [vpSeries_of_pos hp f, PowerSeries.coeff_expand_mul]

/-- Coefficient of `vpSeries p f` vanishes when `¬ p ∣ n` and `0 < p`. -/
theorem coeff_vpSeries_of_not_dvd {p n : ℕ} (hp : 0 < p) (hnp : ¬ p ∣ n) (f : PowerSeries R) :
    PowerSeries.coeff n (vpSeries p f) = 0 := by
  rw [vpSeries_of_pos hp f]
  exact PowerSeries.coeff_expand_of_not_dvd p hp.ne' f hnp

/-- Left-inverse relation `U_p (V_p f) = f` on `PowerSeries R` for `0 < p`. -/
@[scoped simp] theorem upSeries_vpSeries {p : ℕ} (hp : 0 < p) (f : PowerSeries R) :
    upSeries p (vpSeries p f) = f := by
  ext n
  rw [coeff_upSeries, coeff_vpSeries_mul hp f n]

/-- Frobenius projection identity `U_p (V_p f * g) = f * U_p g` on `PowerSeries R` for `0 < p`. -/
theorem upSeries_vpSeries_mul {p : ℕ} (hp : 0 < p) (f g : PowerSeries R) :
    upSeries p (vpSeries p f * g) = f * upSeries p g := by
  ext n
  rw [coeff_upSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let emb : ℕ × ℕ → ℕ × ℕ := fun kl => (p * kl.1, p * kl.2)
  have hinj : Set.InjOn emb ↑(Finset.antidiagonal n) := by
    rintro ⟨k₁, l₁⟩ _ ⟨k₂, l₂⟩ _ heq
    dsimp [emb] at heq
    injection heq with hk hl
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp hk) (Nat.eq_of_mul_eq_mul_left hp hl)
  have hsub : (Finset.antidiagonal n).image emb ⊆ Finset.antidiagonal (p * n) := by
    intro ij hij
    rcases Finset.mem_image.mp hij with ⟨⟨k, l⟩, hkl, rfl⟩
    rw [Finset.mem_antidiagonal] at hkl ⊢
    dsimp [emb]
    rw [← mul_add, hkl]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun kl _ => ?_
    dsimp [emb]
    rw [coeff_vpSeries_mul hp f kl.1, coeff_upSeries]
  · rintro ⟨i, j⟩ hij hnotmem
    rw [Finset.mem_antidiagonal] at hij
    have hnotdvd : ¬ p ∣ i := by
      rintro ⟨k, rfl⟩
      have hpj : p ∣ j :=
        (Nat.dvd_add_right (dvd_mul_right p k)).mp (hij.symm ▸ dvd_mul_right p n)
      rcases hpj with ⟨l, rfl⟩
      apply hnotmem
      refine Finset.mem_image.mpr ⟨(k, l), ?_, rfl⟩
      rw [Finset.mem_antidiagonal]
      exact Nat.eq_of_mul_eq_mul_left hp (by rw [mul_add, hij])
    rw [coeff_vpSeries_of_not_dvd hp hnotdvd f, zero_mul]

/-- Multiplicative endomorphism `vpSeriesUnit p` on `(PowerSeries R)ˣ` induced by `vpSeries p`. -/
noncomputable def vpSeriesUnit (p : ℕ) : (PowerSeries R)ˣ →* (PowerSeries R)ˣ :=
  Units.map (vpSeries (R := R) p).toMonoidHom

/-- Coercion of `vpSeriesUnit p u` to `PowerSeries R` equals `vpSeries p u`. -/
@[scoped simp] theorem val_vpSeriesUnit (p : ℕ) (u : (PowerSeries R)ˣ) :
    ((vpSeriesUnit p u : (PowerSeries R)ˣ) : PowerSeries R) = vpSeries p (u : PowerSeries R) := rfl

/-- Action of `vpSeriesUnit p` (`0 < p`) on `eulerQFactor R d a`. -/
theorem vpSeriesUnit_eulerQFactor {p : ℕ} (hp : 0 < p) (d : ℕ) (a : R) :
    vpSeriesUnit p (eulerQFactor R d a) = eulerQFactor R (p * d) a := by
  ext1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [val_vpSeriesUnit, val_eulerQFactor R hd a, val_eulerQFactor R (Nat.mul_pos hp hd) a,
      vpSeries_of_pos hp, map_sub, map_one, PowerSeries.expand_smul, map_pow, PowerSeries.expand_X,
      ← pow_mul]

/-- Intertwining law `qLogDeriv (vpSeriesUnit p u) = p • vpSeries p (qLogDeriv u)`. -/
theorem qLogDeriv_vpSeriesUnit (p : ℕ) (u : (PowerSeries R)ˣ) :
    qLogDeriv (vpSeriesUnit p u) = p • vpSeries p (qLogDeriv u) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [zero_smul, qLogDeriv_def, val_vpSeriesUnit]
    have hzero : vpSeries 0 (u : PowerSeries R) =
        PowerSeries.C (PowerSeries.constantCoeff (u : PowerSeries R)) := rfl
    rw [hzero, PowerSeries.derivative_C, mul_zero, zero_mul]
  · rw [qLogDeriv_def, val_vpSeriesUnit]
    have hinv : (((vpSeriesUnit p u)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
        vpSeries p (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by
      rw [← map_inv (vpSeriesUnit p) u]
      rfl
    rw [hinv, vpSeries_of_pos hp (u : PowerSeries R), PowerSeries.expand_apply,
      PowerSeries.derivative_subst (PowerSeries.HasSubst.X_pow hp.ne'),
      ← PowerSeries.expand_apply p hp.ne', ← vpSeries_of_pos hp, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one]
    have hXpow : (PowerSeries.X : PowerSeries R) *
          ((p : PowerSeries R) * PowerSeries.X ^ (p - 1)) =
        (p : PowerSeries R) * vpSeries p PowerSeries.X := by
      rw [vpSeries_of_pos hp, PowerSeries.expand_X]
      calc
        (PowerSeries.X : PowerSeries R) * ((p : PowerSeries R) * PowerSeries.X ^ (p - 1)) =
            (p : PowerSeries R) * (PowerSeries.X ^ (p - 1) * PowerSeries.X) := by ring
        _ = (p : PowerSeries R) * PowerSeries.X ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [nsmul_eq_mul, qLogDeriv_def, map_mul, map_mul]
    set du : PowerSeries R := vpSeries p (PowerSeries.derivative (u : PowerSeries R))
    set iu : PowerSeries R := vpSeries p (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R))
    calc
      (PowerSeries.X : PowerSeries R) * (du * ((p : PowerSeries R) * PowerSeries.X ^ (p - 1))) *
          iu =
          ((PowerSeries.X : PowerSeries R) * ((p : PowerSeries R) * PowerSeries.X ^ (p - 1))) *
            du * iu := by ring
      _ = (p : PowerSeries R) * (vpSeries p PowerSeries.X * du * iu) := by
        rw [hXpow]
        ring

/-- Frobenius substitution `q ↦ q ^ p` on `FormalQUnit R`. -/
noncomputable def vpFormalQUnit (p : ℕ) : FormalQUnit R →* FormalQUnit R where
  toFun g := ⟨(p : ℤ) * g.ord, vpSeriesUnit p g.oneUnit⟩
  map_one' := FormalQUnit.ext (mul_zero _) (map_one _)
  map_mul' g h :=
    FormalQUnit.ext (mul_add (p : ℤ) g.ord h.ord) (map_mul (vpSeriesUnit p) g.oneUnit h.oneUnit)

/-- Intertwining of `eisensteinQSeries` with `vpFormalQUnit p`. -/
theorem eisensteinQSeries_vpFormalQUnit (p : ℕ) (g : FormalQUnit R) :
    eisensteinQSeries (vpFormalQUnit p g) = p • vpSeries p (eisensteinQSeries g) := by
  rw [eisensteinQSeries, eisensteinQSeries, map_add, smul_add]
  have hord : PowerSeries.C (((vpFormalQUnit p g).ord : ℤ) : R) =
      p • vpSeries p (PowerSeries.C (g.ord : R)) := by
    change PowerSeries.C (((p : ℤ) * g.ord : ℤ) : R) = p • vpSeries p (PowerSeries.C (g.ord : R))
    have hC : vpSeries p (PowerSeries.C (g.ord : R)) = PowerSeries.C (g.ord : R) := by
      rw [← PowerSeries.algebraMap_eq]
      exact (vpSeries (R := R) p).commutes (g.ord : R)
    rw [hC, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, map_mul, map_natCast]
  rw [hord]
  congr 1
  exact qLogDeriv_vpSeriesUnit p g.oneUnit

end HeckeAndSmoothing

/-- Kato's $c$-smoothed Euler--Siegel $1$-unit factor in `(PowerSeries R)ˣ`. -/
noncomputable def smoothedEulerQFactor (R : Type*) [CommRing R] (c d : ℕ) (a : R) :
    (PowerSeries R)ˣ :=
  eulerQFactor R d a ^ (c ^ 2) * (eulerQFactor R (c * d) (a ^ c))⁻¹

/-- Logarithmic $q$-derivative decomposition of `smoothedEulerQFactor R c d a`. -/
theorem qLogDeriv_smoothedEulerQFactor (R : Type*) [CommRing R] (c d : ℕ) (a : R) :
    qLogDeriv (smoothedEulerQFactor R c d a) =
      (c ^ 2) • qLogDeriv (eulerQFactor R d a) - qLogDeriv (eulerQFactor R (c * d) (a ^ c)) := by
  rw [smoothedEulerQFactor, qLogDeriv_mul, qLogDeriv_npow, qLogDeriv_inv, sub_eq_add_neg]

/-- Exact Fourier-coefficient formula for `qLogDeriv (smoothedEulerQFactor R c d a)`. -/
theorem coeff_qLogDeriv_smoothedEulerQFactor (R : Type*) [CommRing R] {c d n : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < n) (a : R) :
    PowerSeries.coeff n (qLogDeriv (smoothedEulerQFactor R c d a)) =
      (if d ∣ n then -((c : R) ^ 2 * (d : R)) * a ^ (n / d) else 0) +
        (if c * d ∣ n then ((c * d : ℕ) : R) * a ^ (n / d) else 0) := by
  rw [qLogDeriv_smoothedEulerQFactor, map_sub, map_nsmul, coeff_qLogDeriv_eulerQFactor R hd hn a,
    coeff_qLogDeriv_eulerQFactor R (Nat.mul_pos hc hd) hn (a ^ c), nsmul_eq_mul, Nat.cast_pow,
    sub_eq_add_neg]
  congr 1
  · split_ifs with hdn
    · ring
    · ring
  · split_ifs with hcdn
    · rcases hcdn with ⟨k, rfl⟩
      have hdiv1 : c * d * k / (c * d) = k := Nat.mul_div_cancel_left k (Nat.mul_pos hc hd)
      have hdiv2 : c * d * k / d = c * k := by
        rw [mul_comm c d, mul_assoc]
        exact Nat.mul_div_cancel_left (c * k) hd
      rw [hdiv1, hdiv2, ← pow_mul]
      ring
    · ring

/-- Partial Euler product `∏ d ∈ Finset.Icc 1 M, eulerQFactor R d (b d)` in `(PowerSeries R)ˣ`. -/
noncomputable def eulerTruncQUnit (R : Type*) [CommRing R] (b : ℕ → R) (M : ℕ) :
    (PowerSeries R)ˣ :=
  ∏ d ∈ Finset.Icc 1 M, eulerQFactor R d (b d)

private theorem eulerTruncQUnit_succ (R : Type*) [CommRing R] (b : ℕ → R) (M : ℕ) :
    eulerTruncQUnit R b (M + 1) =
      eulerTruncQUnit R b M * eulerQFactor R (M + 1) (b (M + 1)) := by
  rw [eulerTruncQUnit, eulerTruncQUnit]
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp)]
  exact mul_comm _ _

private theorem coeff_mul_eq_of_lt {R : Type*} [CommRing R] {f g : PowerSeries R} {d n : ℕ}
    (hnd : n < d) (hg0 : PowerSeries.constantCoeff g = 1)
    (hglt : ∀ k, 0 < k → k < d → PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * g) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, mul_one]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hj0 : 0 < j := by
      by_contra h
      exact hne (Prod.ext (by omega) (by omega))
    rw [hglt j hj0 (by omega), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr (add_zero n))).elim

/-- Degree stabilization of `eulerTruncQUnit R b M` for `n ≤ M`. -/
theorem coeff_val_eulerTruncQUnit_eq_of_le (R : Type*) [CommRing R] (b : ℕ → R) {n M : ℕ}
    (hnM : n ≤ M) :
    PowerSeries.coeff n (eulerTruncQUnit R b M : PowerSeries R) =
      PowerSeries.coeff n (eulerTruncQUnit R b n : PowerSeries R) := by
  induction M, hnM using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [eulerTruncQUnit_succ, Units.val_mul,
      coeff_mul_eq_of_lt (Nat.lt_succ_of_le hnk) (constantCoeff_eulerQFactor R (k + 1) _)]
    · exact ih
    · exact fun j hj0 hjk => coeff_eulerQFactor_eq_zero_of_lt R hj0 hjk (b (k + 1))

/-- Degree stabilization of `(eulerTruncQUnit R b M)⁻¹` for `n ≤ M`. -/
theorem coeff_inv_eulerTruncQUnit_eq_of_le (R : Type*) [CommRing R] (b : ℕ → R) {n M : ℕ}
    (hnM : n ≤ M) :
    PowerSeries.coeff n (((eulerTruncQUnit R b M)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      PowerSeries.coeff n (((eulerTruncQUnit R b n)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
  induction M, hnM using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    have hinv : (((eulerTruncQUnit R b (k + 1))⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
        (((eulerTruncQUnit R b k)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
          eulerQInvSeries R (k + 1) (b (k + 1)) := by
      rw [eulerTruncQUnit_succ, mul_inv_rev, Units.val_mul, mul_comm, val_inv_eulerQFactor]
    rw [hinv, coeff_mul_eq_of_lt (Nat.lt_succ_of_le hnk)
      (constantCoeff_eulerQInvSeries R (k + 1) (b (k + 1)))]
    · exact ih
    · exact fun j hj0 hjk => coeff_eulerQInvSeries_eq_zero_of_lt R hj0 hjk (b (k + 1))

/-- Right-inverse identity for the coefficientwise-stabilized infinite Euler--Siegel series. -/
theorem eulerInfinite_val_mul_inv (R : Type*) [CommRing R] (b : ℕ → R) :
    (PowerSeries.mk fun n => PowerSeries.coeff n (eulerTruncQUnit R b n : PowerSeries R)) *
      (PowerSeries.mk fun n => PowerSeries.coeff n
        (((eulerTruncQUnit R b n)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul]
  have hcongr :
      ∑ ij ∈ Finset.antidiagonal n,
        PowerSeries.coeff ij.1
            (PowerSeries.mk fun k => PowerSeries.coeff k (eulerTruncQUnit R b k : PowerSeries R)) *
          PowerSeries.coeff ij.2
            (PowerSeries.mk fun k => PowerSeries.coeff k
              (((eulerTruncQUnit R b k)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) =
      ∑ ij ∈ Finset.antidiagonal n,
        PowerSeries.coeff ij.1 (eulerTruncQUnit R b n : PowerSeries R) *
          PowerSeries.coeff ij.2
            (((eulerTruncQUnit R b n)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ← coeff_val_eulerTruncQUnit_eq_of_le R b (by omega : ij.1 ≤ n),
      ← coeff_inv_eulerTruncQUnit_eq_of_le R b (by omega : ij.2 ≤ n)]
  rw [hcongr, ← PowerSeries.coeff_mul, Units.mul_inv]

/-- Convergent formal infinite Euler--Siegel $1$-unit product `∏_{d ≥ 1} (1 - b d • X ^ d)`. -/
noncomputable def eulerInfiniteQUnit (R : Type*) [CommRing R] (b : ℕ → R) :
    (PowerSeries R)ˣ where
  val := PowerSeries.mk fun n => PowerSeries.coeff n (eulerTruncQUnit R b n : PowerSeries R)
  inv := PowerSeries.mk fun n =>
    PowerSeries.coeff n (((eulerTruncQUnit R b n)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)
  val_inv := eulerInfinite_val_mul_inv R b
  inv_val := (mul_comm _ _).trans (eulerInfinite_val_mul_inv R b)

/-- Up to degree `M`, `eulerInfiniteQUnit R b` agrees with `eulerTruncQUnit R b M`. -/
theorem coeff_eulerInfiniteQUnit_eq_trunc (R : Type*) [CommRing R] (b : ℕ → R) {n M : ℕ}
    (hnM : n ≤ M) :
    PowerSeries.coeff n (eulerInfiniteQUnit R b : PowerSeries R) =
      PowerSeries.coeff n (eulerTruncQUnit R b M : PowerSeries R) := by
  rw [eulerInfiniteQUnit, Units.val_mk, PowerSeries.coeff_mk]
  exact (coeff_val_eulerTruncQUnit_eq_of_le R b hnM).symm

/-- Up to degree `M`, `(eulerInfiniteQUnit R b)⁻¹` agrees with `(eulerTruncQUnit R b M)⁻¹`. -/
theorem coeff_inv_eulerInfiniteQUnit_eq_trunc (R : Type*) [CommRing R] (b : ℕ → R) {n M : ℕ}
    (hnM : n ≤ M) :
    PowerSeries.coeff n (((eulerInfiniteQUnit R b)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      PowerSeries.coeff n (((eulerTruncQUnit R b M)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
  rw [eulerInfiniteQUnit, Units.inv_mk, PowerSeries.coeff_mk]
  exact (coeff_inv_eulerTruncQUnit_eq_of_le R b hnM).symm

/-- At degree `n`, `qLogDeriv (eulerInfiniteQUnit R b)` matches `eulerTruncQUnit R b n`. -/
theorem coeff_qLogDeriv_eulerInfiniteQUnit_eq_trunc (R : Type*) [CommRing R] (b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (qLogDeriv (eulerInfiniteQUnit R b)) =
      PowerSeries.coeff n (qLogDeriv (eulerTruncQUnit R b n)) := by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_qLogDeriv,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_qLogDeriv]
  | succ k =>
    rw [coeff_succ_qLogDeriv, coeff_succ_qLogDeriv, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      coeff_eulerInfiniteQUnit_eq_trunc R b (by omega : ij.1 + 1 ≤ k + 1),
      coeff_inv_eulerInfiniteQUnit_eq_trunc R b (by omega : ij.2 ≤ k + 1)]

/-- Divisor-sum Fourier expansion of `qLogDeriv (eulerInfiniteQUnit R b)` for `0 < n`. -/
theorem coeff_qLogDeriv_eulerInfiniteQUnit (R : Type*) [CommRing R] (b : ℕ → R) {n : ℕ}
    (hn : 0 < n) :
    PowerSeries.coeff n (qLogDeriv (eulerInfiniteQUnit R b)) =
      -∑ d ∈ n.divisors, (d : R) * (b d) ^ (n / d) := by
  rw [coeff_qLogDeriv_eulerInfiniteQUnit_eq_trunc R b n, eulerTruncQUnit, qLogDeriv_prod, map_sum]
  have hsum : ∑ d ∈ Finset.Icc 1 n, PowerSeries.coeff n (qLogDeriv (eulerQFactor R d (b d))) =
      ∑ d ∈ Finset.Icc 1 n, (if d ∣ n then -(d : R) * (b d) ^ (n / d) else 0) :=
    Finset.sum_congr rfl fun d hd =>
      coeff_qLogDeriv_eulerQFactor R (Finset.mem_Icc.mp hd).1 hn (b d)
  rw [hsum, ← Finset.sum_filter]
  have hdiv : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hn.ne'⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, Nat.le_of_dvd hn h.1⟩, h.1⟩⟩
  rw [hdiv]
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib]

/-- Kato's $c$-smoothed divisor sum `c ^ 2 * σ₁(n) - ∑_{d ∣ n, c ∣ d} d`. -/
def smoothedDivisorSum (c n : ℕ) : ℤ :=
  (c : ℤ) ^ 2 * (∑ d ∈ n.divisors, (d : ℤ)) - ∑ d ∈ n.divisors.filter (fun d => c ∣ d), (d : ℤ)

/-- Kato's $c$-smoothed infinite Euler--Siegel $1$-unit product in `(PowerSeries R)ˣ`. -/
noncomputable def smoothedEulerProduct (R : Type*) [CommRing R] (c : ℕ) (a : R) :
    (PowerSeries R)ˣ :=
  eulerInfiniteQUnit R (fun d => a ^ d) ^ (c ^ 2) *
    (vpSeriesUnit c (eulerInfiniteQUnit R (fun d => (a ^ c) ^ d)))⁻¹

/-- Exact Fourier-coefficient formula for `qLogDeriv (smoothedEulerProduct R c a)`. -/
theorem coeff_qLogDeriv_smoothedEulerProduct (R : Type*) [CommRing R] {c n : ℕ}
    (hc : 0 < c) (hn : 0 < n) (a : R) :
    PowerSeries.coeff n (qLogDeriv (smoothedEulerProduct R c a)) =
      -(smoothedDivisorSum c n : R) * a ^ n := by
  rw [smoothedEulerProduct, qLogDeriv_mul, qLogDeriv_npow, qLogDeriv_inv, qLogDeriv_vpSeriesUnit,
    map_add, map_neg, map_nsmul, map_nsmul, coeff_qLogDeriv_eulerInfiniteQUnit R _ hn,
    nsmul_eq_mul, nsmul_eq_mul]
  have hfirst : ∑ d ∈ n.divisors, (d : R) * (a ^ d) ^ (n / d) =
      (∑ d ∈ n.divisors, (d : R)) * a ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← pow_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  rw [hfirst]
  have hsecond : (c : R) * PowerSeries.coeff n
        (vpSeries c (qLogDeriv (eulerInfiniteQUnit R (fun d => (a ^ c) ^ d)))) =
      -(∑ d ∈ n.divisors.filter (fun d => c ∣ d), (d : R)) * a ^ n := by
    by_cases hcn : c ∣ n
    · rcases hcn with ⟨m, rfl⟩
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      rw [coeff_vpSeries_mul hc _ m, coeff_qLogDeriv_eulerInfiniteQUnit R _ hm]
      have hbij : ∑ k ∈ m.divisors, (k : R) * ((a ^ c) ^ k) ^ (m / k) =
          (∑ k ∈ m.divisors, (k : R)) * a ^ (c * m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← pow_mul, ← pow_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hk).1]
      have hfilt : ∑ d ∈ (c * m).divisors.filter (fun d => c ∣ d), (d : R) =
          (c : R) * ∑ k ∈ m.divisors, (k : R) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun k _ => c * k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨Nat.mul_dvd_mul_left c (Nat.mem_divisors.mp hk).1, hn.ne'⟩, dvd_mul_right c k⟩
        · exact fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hc heq
        · intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rcases hd.2 with ⟨k, rfl⟩
          exact ⟨k, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hc hd.1.1, hm.ne'⟩, rfl⟩
        · intro k _
          push_cast
          rfl
      rw [hbij, hfilt]
      ring
    · rw [coeff_vpSeries_of_not_dvd hc hcn, mul_zero]
      have hemp : n.divisors.filter (fun d => c ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun d hd hcd => hcn (dvd_trans hcd (Nat.mem_divisors.mp hd).1)
      rw [hemp, Finset.sum_empty, neg_zero, zero_mul]
  rw [hsecond, smoothedDivisorSum]
  push_cast
  ring

/-- Specialization at `a = 1` of `coeff_qLogDeriv_smoothedEulerProduct`. -/
theorem coeff_qLogDeriv_smoothedEulerProduct_one (R : Type*) [CommRing R] {c n : ℕ}
    (hc : 0 < c) (hn : 0 < n) :
    PowerSeries.coeff n (qLogDeriv (smoothedEulerProduct R c 1)) =
      -(smoothedDivisorSum c n : R) := by
  rw [coeff_qLogDeriv_smoothedEulerProduct R hc hn 1, one_pow, mul_one]

/-! ### 5. Kato's cyclotomic root norm law (Proposition 2.3) -/

section CyclotomicNormLaw

private theorem natDegree_prod_X_sub_C_le {A : Type*} [CommRing A] (f : ℕ → A) (m : ℕ) :
    (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (f j))).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add ih (Polynomial.natDegree_X_sub_C_le (f k)))

private theorem reflect_one_X_sub_C {A : Type*} [CommRing A] (c : A) :
    Polynomial.reflect 1 (Polynomial.X - Polynomial.C c) = 1 - Polynomial.C c * Polynomial.X := by
  rw [sub_eq_add_neg, Polynomial.reflect_add, Polynomial.reflect_one_X, ← map_neg Polynomial.C c,
    Polynomial.reflect_C (-c) 1, pow_one, map_neg Polynomial.C c, neg_mul, ← sub_eq_add_neg]

private theorem reflect_prod_X_sub_C {A : Type*} [CommRing A] (f : ℕ → A) (m : ℕ) :
    Polynomial.reflect m (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (f j))) =
      ∏ j ∈ Finset.range m, (1 - Polynomial.C (f j) * Polynomial.X) := by
  induction m with
  | zero => simp [Polynomial.reflect_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      Polynomial.reflect_mul _ _ (natDegree_prod_X_sub_C_le f k)
        (Polynomial.natDegree_X_sub_C_le (f k)),
      ih, reflect_one_X_sub_C]

/-- Polynomial cyclotomic norm factorization `∏_{j=0}^{p-1} (1 - ζ^j X) = 1 - X^p`. -/
theorem prod_one_sub_C_pow_mul_X {A : Type*} [CommRing A] [IsDomain A] {p : ℕ} (hp : 0 < p)
    {ζ : A} (hζ : IsPrimitiveRoot ζ p) :
    ∏ j ∈ Finset.range p, (1 - Polynomial.C (ζ ^ j) * Polynomial.X) = 1 - Polynomial.X ^ p := by
  classical
  have hnth : Polynomial.nthRootsFinset p (1 : A) = (Finset.range p).image (fun j => ζ ^ j) := by
    ext η
    rw [Polynomial.mem_nthRootsFinset hp, Finset.mem_image]
    constructor
    · intro hη
      obtain ⟨j, hj, rfl⟩ := @IsPrimitiveRoot.eq_pow_of_pow_eq_one A _ _ p ⟨hp.ne'⟩ ζ η hζ hη
      exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · rintro ⟨j, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hmonic :
      ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ j)) = Polynomial.X ^ p - 1 := by
    rw [Polynomial.X_pow_sub_one_eq_prod hp hζ, hnth, Finset.prod_image hζ.injOn_pow]
  have hrefl := congrArg (Polynomial.reflect p) hmonic
  rw [reflect_prod_X_sub_C (fun j => ζ ^ j) p] at hrefl
  have hrhs :
      Polynomial.reflect p (Polynomial.X ^ p - 1 : Polynomial A) = 1 - Polynomial.X ^ p := by
    rw [sub_eq_add_neg, Polynomial.reflect_add, Polynomial.reflect_monomial p p,
      Polynomial.revAt_le le_rfl, tsub_self, pow_zero, ← map_one Polynomial.C,
      ← map_neg Polynomial.C (1 : A), Polynomial.reflect_C (-1 : A) p,
      map_neg Polynomial.C (1 : A), map_one Polynomial.C, neg_one_mul, ← sub_eq_add_neg]
  rwa [hrhs] at hrefl

/-- **Kato's cyclotomic root norm law** (Kato 2004, Proposition 2.3). -/
theorem prod_eulerQFactor_primitiveRoot {A : Type*} [CommRing A] [IsDomain A] {p : ℕ}
    (hp : 0 < p) {ζ : A} (hζ : IsPrimitiveRoot ζ p) (d : ℕ) (a : A) :
    ∏ j ∈ Finset.range p, eulerQFactor A d (ζ ^ j * a) = eulerQFactor A (p * d) (a ^ p) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · ext1
    change ((Units.coeHom (PowerSeries A)) (∏ j ∈ Finset.range p, eulerQFactor A d (ζ ^ j * a))) =
      (eulerQFactor A (p * d) (a ^ p) : PowerSeries A)
    rw [map_prod, val_eulerQFactor A (Nat.mul_pos hp hd) (a ^ p)]
    let φ : Polynomial A →+* PowerSeries A :=
      Polynomial.eval₂RingHom PowerSeries.C (a • PowerSeries.X ^ d)
    have heval := congrArg φ (prod_one_sub_C_pow_mul_X hp hζ)
    rw [map_prod, map_sub, map_one, map_pow] at heval
    have hterm : ∀ j ∈ Finset.range p, φ (1 - Polynomial.C (ζ ^ j) * Polynomial.X) =
        (Units.coeHom (PowerSeries A)) (eulerQFactor A d (ζ ^ j * a)) := by
      intro j _
      change _ = (eulerQFactor A d (ζ ^ j * a) : PowerSeries A)
      rw [val_eulerQFactor A hd (ζ ^ j * a)]
      dsimp [φ]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, ← mul_assoc,
        ← map_mul]
    rw [Finset.prod_congr rfl hterm] at heval
    have hX : φ Polynomial.X = a • PowerSeries.X ^ d := Polynomial.eval₂_X _ _
    rw [hX, smul_pow, ← pow_mul, mul_comm d p] at heval
    exact heval

/-- Cyclotomic norm compatibility for Kato's $c$-smoothed factors when `Nat.Coprime c p`. -/
theorem prod_smoothedEulerQFactor_primitiveRoot {A : Type*} [CommRing A] [IsDomain A] {c p : ℕ}
    (hp : 0 < p) (hcp : Nat.Coprime c p) {ζ : A} (hζ : IsPrimitiveRoot ζ p) (d : ℕ) (a : A) :
    ∏ j ∈ Finset.range p, smoothedEulerQFactor A c d (ζ ^ j * a) =
      smoothedEulerQFactor A c (p * d) (a ^ p) := by
  simp only [smoothedEulerQFactor, Finset.prod_mul_distrib]
  have hpow1 : ∏ x ∈ Finset.range p, eulerQFactor A d (ζ ^ x * a) ^ (c ^ 2) =
      (∏ x ∈ Finset.range p, eulerQFactor A d (ζ ^ x * a)) ^ (c ^ 2) :=
    Finset.prod_pow (Finset.range p) (c ^ 2) (fun x => eulerQFactor A d (ζ ^ x * a))
  rw [hpow1, prod_eulerQFactor_primitiveRoot hp hζ d a, Finset.prod_inv_distrib]
  congr 2
  have hrew : ∀ j ∈ Finset.range p,
      eulerQFactor A (c * d) ((ζ ^ j * a) ^ c) = eulerQFactor A (c * d) ((ζ ^ c) ^ j * a ^ c) := by
    intro j _
    rw [mul_pow, ← pow_mul, mul_comm j c, pow_mul]
  rw [Finset.prod_congr rfl hrew,
    prod_eulerQFactor_primitiveRoot hp (hζ.pow_of_coprime c hcp) (c * d) (a ^ c)]
  have hmul : p * (c * d) = c * (p * d) := by ring
  have hpow : (a ^ c) ^ p = (a ^ p) ^ c := by rw [← pow_mul, mul_comm c p, pow_mul]
  rw [hmul, hpow]

/-- Logarithmic $q$-derivative trace form of Kato's Proposition 2.3. -/
theorem sum_qLogDeriv_eulerQFactor_primitiveRoot {A : Type*} [CommRing A] [IsDomain A] {p : ℕ}
    (hp : 0 < p) {ζ : A} (hζ : IsPrimitiveRoot ζ p) (d : ℕ) (a : A) :
    ∑ j ∈ Finset.range p, qLogDeriv (eulerQFactor A d (ζ ^ j * a)) =
      p • vpSeries p (qLogDeriv (eulerQFactor A d (a ^ p))) := by
  rw [← qLogDeriv_prod, prod_eulerQFactor_primitiveRoot hp hζ d a,
    ← vpSeriesUnit_eulerQFactor hp d (a ^ p), qLogDeriv_vpSeriesUnit]

end CyclotomicNormLaw

/-! ### 6. Level-$N$ Siegel units, concrete producers, and sharpness -/

section ConcreteProducersAndSharpness

/-- Numerator of the $q_N$-adic cuspidal order of ${}_c g_{r/N, 0}$ over $12 N$. -/
def siegelSmoothedOrdNum (c N r : ℕ) : ℤ :=
  let r' : ℤ := ((c * r) % N : ℕ)
  6 * ((c : ℤ) ^ 2 * (r : ℤ) ^ 2 - r' ^ 2) -
    6 * (N : ℤ) * ((c : ℤ) ^ 2 * (r : ℤ) - r') + ((c : ℤ) ^ 2 - 1) * (N : ℤ) ^ 2

/-- Integer cuspidal $q_N$-adic order of Kato's $c$-smoothed Siegel unit ${}_c g_{r/N, 0}$. -/
def siegelSmoothedOrd (c N r : ℕ) : ℤ :=
  if N = 0 then 0 else siegelSmoothedOrdNum c N r / (12 * (N : ℤ))

/-- Exact criterion: `12 ∣ (c^2 - 1)` in `ℤ` if and only if `Nat.Coprime c 6`. -/
theorem twelve_dvd_sq_sub_one_iff_coprime_six (c : ℕ) :
    (12 : ℤ) ∣ ((c : ℤ) ^ 2 - 1) ↔ Nat.Coprime c 6 := by
  have hmod : c % 6 < 6 := Nat.mod_lt c (by omega)
  have hdiv : c = 6 * (c / 6) + c % 6 := (Nat.div_add_mod c 6).symm
  set q := c / 6
  set r := c % 6
  rw [hdiv]
  interval_cases r
  · refine ⟨fun ⟨k, hk⟩ => ?_, fun hcop => ?_⟩
    · push_cast at hk
      have hpar : (6 * (q : ℤ) + 0) ^ 2 - 1 = 36 * (q : ℤ) ^ 2 - 1 := by ring
      omega
    · have hd2 : 2 ∣ Nat.gcd (6 * q + 0) 6 := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop.gcd_eq_one] at hd2
      omega
  · refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show (6 * q + 1) % 6 = 1 by omega]
      decide
    · refine ⟨3 * (q : ℤ) ^ 2 + (q : ℤ), ?_⟩
      push_cast
      ring
  · refine ⟨fun ⟨k, hk⟩ => ?_, fun hcop => ?_⟩
    · push_cast at hk
      have hpar : (6 * (q : ℤ) + 2) ^ 2 - 1 = 36 * (q : ℤ) ^ 2 + 24 * (q : ℤ) + 3 := by ring
      omega
    · have hd2 : 2 ∣ Nat.gcd (6 * q + 2) 6 := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop.gcd_eq_one] at hd2
      omega
  · refine ⟨fun ⟨k, hk⟩ => ?_, fun hcop => ?_⟩
    · push_cast at hk
      have hmod3 : (6 * (q : ℤ) + 3) ^ 2 - 1 = 36 * (q : ℤ) ^ 2 + 36 * (q : ℤ) + 8 := by ring
      omega
    · have hd3 : 3 ∣ Nat.gcd (6 * q + 3) 6 := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop.gcd_eq_one] at hd3
      omega
  · refine ⟨fun ⟨k, hk⟩ => ?_, fun hcop => ?_⟩
    · push_cast at hk
      have hpar : (6 * (q : ℤ) + 4) ^ 2 - 1 = 36 * (q : ℤ) ^ 2 + 48 * (q : ℤ) + 15 := by ring
      omega
    · have hd2 : 2 ∣ Nat.gcd (6 * q + 4) 6 := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop.gcd_eq_one] at hd2
      omega
  · refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show (6 * q + 5) % 6 = 5 by omega]
      decide
    · refine ⟨3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 2, ?_⟩
      push_cast
      ring

private theorem even_mul_pred_int (x : ℤ) : (2 : ℤ) ∣ x * (x - 1) := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨k * (2 * k + 1), by ring⟩

/-- `siegelSmoothedOrdNum c N r - (c^2 - 1) * N^2` is always divisible by `12 * N`. -/
theorem twelve_mul_dvd_siegelSmoothedOrdNum_sub (c N r : ℕ) :
    (12 * (N : ℤ)) ∣ (siegelSmoothedOrdNum c N r - ((c : ℤ) ^ 2 - 1) * (N : ℤ) ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | _
  · refine ⟨0, ?_⟩
    simp only [siegelSmoothedOrdNum, Nat.mod_zero, Nat.cast_zero, Nat.cast_mul]
    ring
  · set k : ℕ := c * r / N
    set r' : ℕ := c * r % N
    have hdiv : (c : ℤ) * (r : ℤ) = (N : ℤ) * (k : ℤ) + (r' : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (c * r) N).symm
    obtain ⟨u, hu⟩ := even_mul_pred_int (k : ℤ)
    obtain ⟨v, hv⟩ := even_mul_pred_int (c : ℤ)
    refine ⟨u * (N : ℤ) + (k : ℤ) * (r' : ℤ) - v * (r : ℤ), ?_⟩
    dsimp [siegelSmoothedOrdNum]
    change 6 * ((c : ℤ) ^ 2 * (r : ℤ) ^ 2 - (r' : ℤ) ^ 2) -
        6 * (N : ℤ) * ((c : ℤ) ^ 2 * (r : ℤ) - (r' : ℤ)) +
        ((c : ℤ) ^ 2 - 1) * (N : ℤ) ^ 2 - ((c : ℤ) ^ 2 - 1) * (N : ℤ) ^ 2 =
      12 * (N : ℤ) * (u * (N : ℤ) + (k : ℤ) * (r' : ℤ) - v * (r : ℤ))
    have hc2r2 : (c : ℤ) ^ 2 * (r : ℤ) ^ 2 = ((N : ℤ) * (k : ℤ) + (r' : ℤ)) ^ 2 := by
      rw [← mul_pow, hdiv]
    have hc2 : (c : ℤ) ^ 2 = 2 * v + (c : ℤ) := by linear_combination hv
    have hk2 : (k : ℤ) ^ 2 = 2 * u + (k : ℤ) := by linear_combination hu
    have hc2r : (c : ℤ) ^ 2 * (r : ℤ) = 2 * v * (r : ℤ) + ((N : ℤ) * (k : ℤ) + (r' : ℤ)) := by
      rw [hc2, add_mul, hdiv]
    rw [hc2r2, hc2r]
    linear_combination 6 * (N : ℤ) ^ 2 * hk2

/-- Whenever `Nat.Coprime c 6`, `12 * N` divides `siegelSmoothedOrdNum c N r`. -/
theorem twelve_mul_dvd_siegelSmoothedOrdNum {c N r : ℕ} (hc : Nat.Coprime c 6) :
    (12 * (N : ℤ)) ∣ siegelSmoothedOrdNum c N r := by
  have h1 : (12 * (N : ℤ)) ∣ ((c : ℤ) ^ 2 - 1) * (N : ℤ) ^ 2 := by
    obtain ⟨m, hm⟩ := (twelve_dvd_sq_sub_one_iff_coprime_six c).mpr hc
    exact ⟨m * (N : ℤ), by linear_combination (N : ℤ) ^ 2 * hm⟩
  have hsum := dvd_add (twelve_mul_dvd_siegelSmoothedOrdNum_sub c N r) h1
  rwa [sub_add_cancel] at hsum

/-- Level-$N$ $1$-unit Siegel $q_N$-product in `(PowerSeries R)ˣ`. -/
noncomputable def siegelOneUnit (R : Type*) [CommRing R] (N r : ℕ) : (PowerSeries R)ˣ :=
  eulerInfiniteQUnit R (fun d => if d % N = r then 1 else 0) *
    eulerInfiniteQUnit R (fun d => if d % N = N - r then 1 else 0)

/-- Kato's level-$N$ $c$-smoothed Siegel formal $q_N$-unit `${}_c g_{r/N, 0} ∈ FormalQUnit R`. -/
noncomputable def smoothedSiegelQUnit (R : Type*) [CommRing R] (c N r : ℕ) : FormalQUnit R where
  ord := siegelSmoothedOrd c N r
  oneUnit := siegelOneUnit R N r ^ (c ^ 2) * (siegelOneUnit R N ((c * r) % N))⁻¹

/-- **Concrete Producer 1**: Integral $(c = 7, N = 5, r = 1)$ Siegel unit in `FormalQUnit ℤ`. -/
noncomputable def integralSiegelQUnitC7N5 : FormalQUnit ℤ := smoothedSiegelQUnit ℤ 7 5 1

/-- The cuspidal $q_5$-adic order of `integralSiegelQUnitC7N5` equals `1`. -/
theorem ord_integralSiegelQUnitC7N5 : integralSiegelQUnitC7N5.ord = 1 := by decide

/-- Non-zero constant Fourier coefficient (`1`) of `eisensteinQSeries integralSiegelQUnitC7N5`. -/
theorem constantCoeff_eisenstein_integralSiegelQUnitC7N5 :
    PowerSeries.constantCoeff (eisensteinQSeries integralSiegelQUnitC7N5) = 1 := by
  rw [constantCoeff_eisensteinQSeries, ord_integralSiegelQUnitC7N5, Int.cast_one]

/-- Explicit non-zero $q_5^1$ Fourier coefficient (`-49`) of `integralSiegelQUnitC7N5`. -/
theorem coeff_one_eisenstein_integralSiegelQUnitC7N5 :
    PowerSeries.coeff 1 (eisensteinQSeries integralSiegelQUnitC7N5) = -49 := by
  rw [coeff_eisensteinQSeries_of_pos _ Nat.one_pos]
  dsimp [integralSiegelQUnitC7N5, smoothedSiegelQUnit, siegelOneUnit]
  rw [qLogDeriv_mul, qLogDeriv_npow, qLogDeriv_inv, qLogDeriv_mul, qLogDeriv_mul]
  simp only [map_add, map_neg, map_nsmul]
  rw [coeff_qLogDeriv_eulerInfiniteQUnit ℤ _ Nat.one_pos,
    coeff_qLogDeriv_eulerInfiniteQUnit ℤ _ Nat.one_pos,
    coeff_qLogDeriv_eulerInfiniteQUnit ℤ _ Nat.one_pos,
    coeff_qLogDeriv_eulerInfiniteQUnit ℤ _ Nat.one_pos, Nat.divisors_one]
  norm_num

/-- Explicit non-zero $q_5^2$ Fourier coefficient (`-47`) of `integralSiegelQUnitC7N5`. -/
theorem coeff_two_eisenstein_integralSiegelQUnitC7N5 :
    PowerSeries.coeff 2 (eisensteinQSeries integralSiegelQUnitC7N5) = -47 := by
  have h2 : 0 < 2 := by decide
  rw [coeff_eisensteinQSeries_of_pos _ h2]
  dsimp [integralSiegelQUnitC7N5, smoothedSiegelQUnit, siegelOneUnit]
  rw [qLogDeriv_mul, qLogDeriv_npow, qLogDeriv_inv, qLogDeriv_mul, qLogDeriv_mul]
  simp only [map_add, map_neg, map_nsmul]
  rw [coeff_qLogDeriv_eulerInfiniteQUnit ℤ _ h2, coeff_qLogDeriv_eulerInfiniteQUnit ℤ _ h2,
    coeff_qLogDeriv_eulerInfiniteQUnit ℤ _ h2, coeff_qLogDeriv_eulerInfiniteQUnit ℤ _ h2]
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hdiv2]
  norm_num

/-- Degree-$2$ cyclotomic extension `ℚ[X] / (Φ₃(X))` generated by a primitive cube root. -/
abbrev CyclotomicThreeField : Type := AdjoinRoot (Polynomial.cyclotomic 3 ℚ)

/-- Canonical primitive cube root of unity `ζ₃` in `CyclotomicThreeField`. -/
noncomputable def zetaThree : CyclotomicThreeField := AdjoinRoot.root (Polynomial.cyclotomic 3 ℚ)

/-- The $3$-rd cyclotomic polynomial over `ℚ` has exact degree `2`. -/
theorem degree_cyclotomic_three_rat : (Polynomial.cyclotomic 3 ℚ).degree = 2 := by
  rw [Polynomial.degree_cyclotomic, show Nat.totient 3 = 2 by decide]
  rfl

private theorem degree_cyclotomic_three_rat_pos : 0 < (Polynomial.cyclotomic 3 ℚ).degree := by
  rw [degree_cyclotomic_three_rat]
  decide

private theorem injective_algebraMap_cyclotomicThreeField :
    Function.Injective (algebraMap ℚ CyclotomicThreeField) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos (Polynomial.cyclotomic.monic 3 ℚ)
    degree_cyclotomic_three_rat_pos

/-- `CyclotomicThreeField = AdjoinRoot (cyclotomic 3 ℚ)` is an integral domain. -/
theorem isDomain_cyclotomicThreeField : IsDomain CyclotomicThreeField :=
  (AdjoinRoot.isField_iff_irreducible.mpr
    (Polynomial.cyclotomic.irreducible_rat (by decide))).isDomain

/-- `zetaThree` is a primitive $3$-rd root of unity in `CyclotomicThreeField`. -/
theorem isPrimitiveRoot_zetaThree : IsPrimitiveRoot zetaThree 3 := by
  have hdom : IsDomain CyclotomicThreeField := isDomain_cyclotomicThreeField
  have hchar : CharZero CyclotomicThreeField := by
    refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (algebraMap ℚ CyclotomicThreeField), ← map_zero (algebraMap ℚ _)] at hn
    exact Nat.cast_eq_zero.mp (injective_algebraMap_cyclotomicThreeField hn)
  have hroot : Polynomial.IsRoot (Polynomial.cyclotomic 3 CyclotomicThreeField) zetaThree := by
    rw [← Polynomial.map_cyclotomic 3 (AdjoinRoot.of (Polynomial.cyclotomic 3 ℚ))]
    exact AdjoinRoot.isRoot_root (Polynomial.cyclotomic 3 ℚ)
  exact (@Polynomial.isRoot_cyclotomic_iff_charZero 3 CyclotomicThreeField _ hdom hchar
    zetaThree (by decide)).mp hroot

/-- **Concrete Producer 2**: $7$-smoothed cyclotomic Siegel $q$-unit family over `ℚ(ζ₃)`. -/
noncomputable def cyclotomicThreeQUnit (j : ℕ) (a : CyclotomicThreeField) :
    FormalQUnit CyclotomicThreeField where
  ord := 1
  oneUnit := smoothedEulerQFactor CyclotomicThreeField 7 1 (zetaThree ^ j * a)

/-- $3$-fold cyclotomic norm compatibility in `FormalQUnit CyclotomicThreeField`. -/
theorem prod_cyclotomicThreeQUnit_eq_vpFormalQUnit (a : CyclotomicThreeField) :
    ∏ j ∈ Finset.range 3, cyclotomicThreeQUnit j a =
      vpFormalQUnit 3 (cyclotomicThreeQUnit 0 (a ^ 3)) := by
  refine FormalQUnit.ext ?_ ?_
  · have hord : (∏ j ∈ Finset.range 3, cyclotomicThreeQUnit j a).ord =
        ∑ _j ∈ Finset.range 3, (1 : ℤ) := by
      simp [Finset.range_add_one, cyclotomicThreeQUnit]
    rw [hord]
    change ∑ _j ∈ Finset.range 3, (1 : ℤ) = (3 : ℤ) * 1
    decide
  · have hone : (∏ j ∈ Finset.range 3, cyclotomicThreeQUnit j a).oneUnit =
        ∏ j ∈ Finset.range 3,
          smoothedEulerQFactor CyclotomicThreeField 7 1 (zetaThree ^ j * a) := by
      simp [Finset.range_add_one, cyclotomicThreeQUnit]
    rw [hone]
    have hnorm :=
      @prod_smoothedEulerQFactor_primitiveRoot CyclotomicThreeField _
        isDomain_cyclotomicThreeField 7 3 (by decide) (by decide) zetaThree
        isPrimitiveRoot_zetaThree 1 a
    rw [hnorm]
    change smoothedEulerQFactor CyclotomicThreeField 7 3 (a ^ 3) =
      vpSeriesUnit 3 (smoothedEulerQFactor CyclotomicThreeField 7 1 (zetaThree ^ 0 * a ^ 3))
    rw [pow_zero, one_mul]
    have h3 : 0 < 3 := by decide
    simp only [smoothedEulerQFactor, map_mul, map_pow, map_inv]
    rw [vpSeriesUnit_eulerQFactor h3 1 (a ^ 3), vpSeriesUnit_eulerQFactor h3 7 ((a ^ 3) ^ 7)]

/-- Non-vanishing $q^1$ Fourier coefficient of `eisensteinQSeries (cyclotomicThreeQUnit 1 1)`. -/
theorem coeff_one_eisenstein_cyclotomicThreeQUnit_ne_zero :
    PowerSeries.coeff 1 (eisensteinQSeries (cyclotomicThreeQUnit 1 1)) ≠ 0 := by
  rw [coeff_eisensteinQSeries_of_pos _ Nat.one_pos]
  dsimp [cyclotomicThreeQUnit]
  rw [coeff_qLogDeriv_smoothedEulerQFactor CyclotomicThreeField (by decide) Nat.one_pos
    Nat.one_pos (zetaThree ^ 1 * 1)]
  have hnd : ¬ (7 * 1 ∣ 1) := by decide
  rw [ite_eq_left (dvd_refl 1), ite_eq_right hnd, Nat.div_self Nat.one_pos, add_zero,
    pow_one, mul_one, pow_one]
  intro hzero
  have hdom : IsDomain CyclotomicThreeField := isDomain_cyclotomicThreeField
  have h49 : (-((7 : CyclotomicThreeField) ^ 2 * (1 : CyclotomicThreeField))) ≠ 0 := by
    intro hc0
    have hcast : algebraMap ℚ CyclotomicThreeField (-49 : ℚ) =
        -((7 : CyclotomicThreeField) ^ 2 * (1 : CyclotomicThreeField)) := by
      rw [map_neg, show (49 : ℚ) = 7 ^ 2 * 1 by norm_num, map_mul, map_pow, map_ofNat, map_one]
    have h0 : algebraMap ℚ CyclotomicThreeField (-49 : ℚ) =
        algebraMap ℚ CyclotomicThreeField 0 := by rw [hcast, hc0, map_zero]
    have hrat : (-49 : ℚ) = 0 := injective_algebraMap_cyclotomicThreeField h0
    norm_num at hrat
  have hz0 : zetaThree = 0 :=
    (@mul_eq_zero CyclotomicThreeField _ _ _ _).mp hzero |>.resolve_left h49
  exact isPrimitiveRoot_zetaThree.ne_zero (by decide) hz0

/-- **Sharpness 1**: `(2 - X : PowerSeries ℤ)` is not a unit in `PowerSeries ℤ`. -/
theorem not_isUnit_two_sub_X_int : ¬ IsUnit (2 - PowerSeries.X : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hconst : PowerSeries.constantCoeff (2 - PowerSeries.X : PowerSeries ℤ) = 2 := by
    rw [map_sub, map_ofNat, PowerSeries.constantCoeff_X, sub_zero]
  rw [hconst, Int.isUnit_iff]
  omega

/-- Equivalent unit-carrier sharpness: no `u : (PowerSeries ℤ)ˣ` has underlying series `2 - X`. -/
theorem forall_val_unit_ne_two_sub_X_int (u : (PowerSeries ℤ)ˣ) :
    (u : PowerSeries ℤ) ≠ 2 - PowerSeries.X :=
  fun heq => not_isUnit_two_sub_X_int (heq ▸ u.isUnit)

/-- **Sharpness 2a**: Without $c$-smoothing, the valuation `1 / 12 : ℚ` is non-integral. -/
theorem forall_intCast_ne_one_div_twelve (m : ℤ) : (m : ℚ) ≠ (1 : ℚ) / 12 := by
  intro hm
  have h12 : (12 : ℚ) * (m : ℚ) = 1 := by
    rw [hm]
    norm_num
  have hint : 12 * m = 1 := by exact_mod_cast h12
  omega

/-- **Sharpness 2b**: When `¬ Nat.Coprime c 6` and `Nat.Coprime N 6` (`0 < N`), `12 * N` fails to
divide `siegelSmoothedOrdNum c N r`. -/
theorem not_twelve_mul_dvd_siegelSmoothedOrdNum_of_not_coprime_six {c N r : ℕ}
    (hN : 0 < N) (hN6 : Nat.Coprime N 6) (hc : ¬ Nat.Coprime c 6) :
    ¬ ((12 * (N : ℤ)) ∣ siegelSmoothedOrdNum c N r) := by
  intro hdvd
  have hdiff := dvd_sub hdvd (twelve_mul_dvd_siegelSmoothedOrdNum_sub c N r)
  rw [sub_sub_cancel] at hdiff
  rcases hdiff with ⟨k, hk⟩
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hk' : ((c : ℤ) ^ 2 - 1) * (N : ℤ) = 12 * k := by
    apply mul_right_cancel₀ hN0
    linear_combination hk
  have hdvd12N : (12 : ℤ) ∣ (N : ℤ) * ((c : ℤ) ^ 2 - 1) := ⟨k, by linear_combination hk'⟩
  have hcop12 : IsCoprime (12 : ℤ) (N : ℤ) := by
    have h6 : IsCoprime (6 : ℤ) (N : ℤ) := Nat.Coprime.isCoprime hN6.symm
    have h2 : IsCoprime (2 : ℤ) (N : ℤ) :=
      Nat.Coprime.isCoprime (Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) hN6.symm)
    simpa [show (2 : ℤ) * 6 = 12 by norm_num] using IsCoprime.mul_left h2 h6
  exact hc ((twelve_dvd_sq_sub_one_iff_coprime_six c).mp (hcop12.dvd_of_dvd_mul_left hdvd12N))

/-- Concrete level-$5$ sharpness at `c = 2` and `c = 3`: `60` divides neither numerator. -/
theorem not_sixty_dvd_siegelSmoothedOrdNum_two_and_three :
    ¬ ((60 : ℤ) ∣ siegelSmoothedOrdNum 2 5 1) ∧ ¬ ((60 : ℤ) ∣ siegelSmoothedOrdNum 3 5 1) :=
  ⟨by
    simpa using not_twelve_mul_dvd_siegelSmoothedOrdNum_of_not_coprime_six
      (c := 2) (N := 5) (r := 1) (by decide) (by decide) (by decide),
   by
    simpa using not_twelve_mul_dvd_siegelSmoothedOrdNum_of_not_coprime_six
      (c := 3) (N := 5) (r := 1) (by decide) (by decide) (by decide)⟩

end ConcreteProducersAndSharpness

end NumberTheory.Iwasawa.KatoSyntomic.SiegelFormalUnit
