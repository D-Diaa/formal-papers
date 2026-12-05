module

public import PaperLib.Analysis.QCalculus.ContinuousHermite
public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Al-Salam--Chihara, Big $q$-Hermite, and Dual Continuous $q$-Hermite Polynomials

Characteristic-free polynomial and scalar theory of the Al-Salam--Chihara subfamily of the
Askey--Wilson hierarchy over any commutative ring `R`, together with its formal power series
generating equations and algebraic $q$-binomial convolution orthogonality:

1. **Al-Salam--Chihara and dual Al-Salam--Chihara polynomials**: `alSalamChiharaPoly` and
   `dualAlSalamChiharaPoly` in $R[X]$, together with their scalar evaluations `alSalamChihara`
   and `dualAlSalamChihara`, base cases, three-term recurrences, degree bounds $\deg \le n$,
   leading-slot coefficient $2^n$ for `alSalamChiharaPoly`, ring-homomorphism equivariance, and
   concrete $n = 2$ evaluations.
2. **Big $q$-Hermite and continuous $q$-Hermite specializations**: `bigQHermitePoly`,
   `bigQHermite`, `dualBigQHermitePoly`, `dualBigQHermite`, `dualContinuousQHermitePoly`, and
   `dualContinuousQHermite`, together with polynomial and scalar bridge identities connecting
   `QCalculus.continuousQHermitePoly` and `QCalculus.continuousQHermite` to the zero-parameter
   Al-Salam--Chihara polynomials.
3. **Formal power series functional equations**: over any field `K` with $q^{k + 1} \ne 1$ for
   all $k$, the generating series $F(T) = \sum_{n \ge 0} Q_n(x \mid a, b, q) / (q; q)_n \, T^n$
   and $G(T) = \sum_{n \ge 0} \hat{Q}_n(x \mid a, b, q) / (q; q)_n \, T^n$ satisfy
   $(1 - 2 x T + T^2) F(T) = (1 - a T)(1 - b T) F(q T)$,
   $(1 - a T)(1 - b T) G(T) = (1 - 2 x T + T^2) G(q T)$, and $F(T) G(T) = 1$.
4. **Algebraic $q$-binomial orthogonality**: over any commutative ring `R`,
   $\sum_{j = 0}^n \binom{n}{j}_q P_j \hat{P}_{n - j} = \delta_{n, 0}$ for the Al-Salam--Chihara,
   big $q$-Hermite, and continuous $q$-Hermite families, both as scalar evaluations in `R` and as
   polynomials in $R[X]$.

## Main declarations

* `QCalculus.alSalamChiharaPoly`, `QCalculus.alSalamChiharaPoly_zero`,
  `QCalculus.alSalamChiharaPoly_one`, `QCalculus.alSalamChiharaPoly_two`,
  `QCalculus.alSalamChiharaPoly_succ_succ`, `QCalculus.natDegree_alSalamChiharaPoly_le`,
  `QCalculus.coeff_alSalamChiharaPoly_self`, `QCalculus.map_alSalamChiharaPoly`.
* `QCalculus.alSalamChihara`, `QCalculus.alSalamChihara_def`, `QCalculus.alSalamChihara_zero`,
  `QCalculus.alSalamChihara_one`, `QCalculus.alSalamChihara_succ_succ`,
  `QCalculus.map_alSalamChihara`.
* `QCalculus.dualAlSalamChiharaPoly`, `QCalculus.dualAlSalamChiharaPoly_zero`,
  `QCalculus.dualAlSalamChiharaPoly_one`, `QCalculus.dualAlSalamChiharaPoly_two`,
  `QCalculus.dualAlSalamChiharaPoly_succ_succ`, `QCalculus.natDegree_dualAlSalamChiharaPoly_le`,
  `QCalculus.map_dualAlSalamChiharaPoly`.
* `QCalculus.dualAlSalamChihara`, `QCalculus.dualAlSalamChihara_def`,
  `QCalculus.dualAlSalamChihara_zero`, `QCalculus.dualAlSalamChihara_one`,
  `QCalculus.dualAlSalamChihara_succ_succ`, `QCalculus.map_dualAlSalamChihara`,
  `QCalculus.map_bigQHermitePoly`, `QCalculus.map_bigQHermite`,
  `QCalculus.map_dualBigQHermitePoly`, `QCalculus.map_dualBigQHermite`,
  `QCalculus.map_dualContinuousQHermitePoly`, `QCalculus.map_dualContinuousQHermite`.
* `QCalculus.bigQHermitePoly`, `QCalculus.bigQHermitePoly_def`, `QCalculus.bigQHermitePoly_zero`,
  `QCalculus.bigQHermitePoly_one`, `QCalculus.bigQHermitePoly_succ_succ`,
  `QCalculus.natDegree_bigQHermitePoly_le`, `QCalculus.bigQHermite`, `QCalculus.bigQHermite_def`,
  `QCalculus.bigQHermite_eq_eval`, `QCalculus.bigQHermite_zero`, `QCalculus.bigQHermite_one`,
  `QCalculus.bigQHermite_succ_succ`.
* `QCalculus.dualBigQHermitePoly`, `QCalculus.dualBigQHermitePoly_def`,
  `QCalculus.dualBigQHermitePoly_zero`, `QCalculus.dualBigQHermitePoly_one`,
  `QCalculus.dualBigQHermitePoly_succ_succ`, `QCalculus.natDegree_dualBigQHermitePoly_le`,
  `QCalculus.dualBigQHermite`, `QCalculus.dualBigQHermite_def`,
  `QCalculus.dualBigQHermite_eq_eval`, `QCalculus.dualBigQHermite_zero`,
  `QCalculus.dualBigQHermite_one`, `QCalculus.dualBigQHermite_succ_succ`.
* `QCalculus.dualContinuousQHermitePoly`, `QCalculus.dualContinuousQHermitePoly_def`,
  `QCalculus.dualContinuousQHermitePoly_zero`, `QCalculus.dualContinuousQHermitePoly_one`,
  `QCalculus.dualContinuousQHermitePoly_two`, `QCalculus.dualContinuousQHermitePoly_succ_succ`,
  `QCalculus.natDegree_dualContinuousQHermitePoly_le`, `QCalculus.dualContinuousQHermite`,
  `QCalculus.dualContinuousQHermite_def`, `QCalculus.dualContinuousQHermite_eq_eval`,
  `QCalculus.dualContinuousQHermite_zero`, `QCalculus.dualContinuousQHermite_one`,
  `QCalculus.dualContinuousQHermite_succ_succ`.
* `QCalculus.continuousQHermitePoly_eq_alSalamChiharaPoly`,
  `QCalculus.continuousQHermite_eq_alSalamChihara`,
  `QCalculus.continuousQHermitePoly_eq_bigQHermitePoly`,
  `QCalculus.continuousQHermite_eq_bigQHermite`,
  `QCalculus.dualContinuousQHermitePoly_eq_dualBigQHermitePoly`,
  `QCalculus.dualContinuousQHermite_eq_dualBigQHermite`.
* `QCalculus.alSalamChihara_gf_eq`, `QCalculus.dualAlSalamChihara_gf_eq`,
  `QCalculus.alSalamChihara_gf_mul_dual_eq_one`.
* `QCalculus.sum_qBinom_alSalamChihara_mul_dual`, `QCalculus.sum_qBinom_bigQHermite_mul_dual`,
  `QCalculus.sum_qBinom_continuousQHermite_mul_dual`,
  `QCalculus.sum_C_qBinom_mul_alSalamChiharaPoly_mul_dual`,
  `QCalculus.sum_C_qBinom_mul_bigQHermitePoly_mul_dual`,
  `QCalculus.sum_C_qBinom_mul_continuousQHermitePoly_mul_dual`.
* `QCalculus.alSalamChihara_two`, `QCalculus.dualAlSalamChihara_two`,
  `QCalculus.dualContinuousQHermite_two`, `QCalculus.continuousQHermite_dual_two`.
-/

public section

namespace QCalculus

open Finset Polynomial

/-! ### Al-Salam--Chihara and Dual Al-Salam--Chihara Polynomials -/

section AlSalamChiharaDefs

variable {R : Type*} [CommRing R]

/-- The $n$-th Al-Salam--Chihara polynomial $Q_n(X \mid a, b, q) \in R[X]$ over a commutative
ring `R`, defined by $Q_0 = 1$, $Q_1 = 2 X - (a + b)$, and
$Q_{n + 2} = (2 X - (a + b) q^{n + 1}) Q_{n + 1} - (1 - a b q^n)(1 - q^{n + 1}) Q_n$. -/
@[expose] noncomputable def alSalamChiharaPoly (q a b : R) : ℕ → R[X]
  | 0 => 1
  | 1 => 2 * X - C (a + b)
  | n + 2 =>
      (2 * X - C ((a + b) * q ^ (n + 1))) * alSalamChiharaPoly q a b (n + 1) -
        C ((1 - a * b * q ^ n) * (1 - q ^ (n + 1))) * alSalamChiharaPoly q a b n

/-- Base case $Q_0(X \mid a, b, q) = 1$ in $R[X]$. -/
@[simp, grind =] theorem alSalamChiharaPoly_zero (q a b : R) :
    alSalamChiharaPoly q a b 0 = 1 := rfl

/-- Linear Al-Salam--Chihara polynomial $Q_1(X \mid a, b, q) = 2 X - (a + b)$ in $R[X]$. -/
@[simp, grind =] theorem alSalamChiharaPoly_one (q a b : R) :
    alSalamChiharaPoly q a b 1 = 2 * X - C (a + b) := rfl

/-- Three-term recurrence step for `alSalamChiharaPoly` in $R[X]$. -/
@[grind =] theorem alSalamChiharaPoly_succ_succ (q a b : R) (n : ℕ) :
    alSalamChiharaPoly q a b (n + 2) =
      (2 * X - C ((a + b) * q ^ (n + 1))) * alSalamChiharaPoly q a b (n + 1) -
        C ((1 - a * b * q ^ n) * (1 - q ^ (n + 1))) * alSalamChiharaPoly q a b n := rfl

/-- Quadratic Al-Salam--Chihara polynomial $Q_2(X \mid a, b, q)$ in $R[X]$. -/
theorem alSalamChiharaPoly_two (q a b : R) :
    alSalamChiharaPoly q a b 2 =
      (2 * X - C ((a + b) * q)) * (2 * X - C (a + b)) - C ((1 - a * b) * (1 - q)) := by
  simp [alSalamChiharaPoly_succ_succ]

/-- Degree upper bound $\deg(Q_n(X \mid a, b, q)) \le n$ in any commutative ring `R`. -/
theorem natDegree_alSalamChiharaPoly_le (q a b : R) (n : ℕ) :
    (alSalamChiharaPoly q a b n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [alSalamChiharaPoly_one]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
    rw [← C_ofNat]
    exact (natDegree_C_mul_le 2 X).trans natDegree_X_le
  | more n ih0 ih1 =>
    rw [alSalamChiharaPoly_succ_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have hlin : (2 * X - C ((a + b) * q ^ (n + 1))).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
        rw [← C_ofNat]
        exact (natDegree_C_mul_le 2 X).trans natDegree_X_le
      exact natDegree_mul_le.trans (by omega)
    · exact (natDegree_C_mul_le _ _).trans (by omega)

/-- Leading-slot coefficient: the $X^n$-coefficient of $Q_n(X \mid a, b, q)$ is $2^n$ in any
commutative ring `R`. -/
@[simp, grind =] theorem coeff_alSalamChiharaPoly_self (q a b : R) (n : ℕ) :
    (alSalamChiharaPoly q a b n).coeff n = 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [alSalamChiharaPoly_one, coeff_sub, ← C_ofNat, coeff_C_mul, coeff_X_one, coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.one_ne_zero), mul_one, sub_zero, pow_one]
  | more n _ ih1 =>
    rw [alSalamChiharaPoly_succ_succ, sub_mul, mul_assoc, ← C_ofNat, coeff_sub, coeff_sub,
      coeff_C_mul, coeff_X_mul, ih1, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt
        ((natDegree_alSalamChiharaPoly_le q a b (n + 1)).trans_lt (by omega)),
      mul_zero, sub_zero, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt
        ((natDegree_alSalamChiharaPoly_le q a b n).trans_lt (by omega)),
      mul_zero, sub_zero, ← pow_succ']

/-- The $n$-th Al-Salam--Chihara polynomial $Q_n(x \mid a, b, q)$ evaluated at $x \in R$. -/
@[expose] noncomputable def alSalamChihara (n : ℕ) (q x a b : R) : R :=
  (alSalamChiharaPoly q a b n).eval x

/-- Defining polynomial evaluation formula for `QCalculus.alSalamChihara`. -/
theorem alSalamChihara_def (n : ℕ) (q x a b : R) :
    alSalamChihara n q x a b = (alSalamChiharaPoly q a b n).eval x := rfl

/-- Base case $Q_0(x \mid a, b, q) = 1$. -/
@[simp, grind =] theorem alSalamChihara_zero (q x a b : R) :
    alSalamChihara 0 q x a b = 1 := by
  simp [alSalamChihara_def]

/-- Linear evaluation $Q_1(x \mid a, b, q) = 2 x - (a + b)$. -/
@[simp, grind =] theorem alSalamChihara_one (q x a b : R) :
    alSalamChihara 1 q x a b = 2 * x - (a + b) := by
  simp [alSalamChihara_def]

/-- Three-term recurrence step for `alSalamChihara`. -/
@[grind =] theorem alSalamChihara_succ_succ (n : ℕ) (q x a b : R) :
    alSalamChihara (n + 2) q x a b =
      (2 * x - (a + b) * q ^ (n + 1)) * alSalamChihara (n + 1) q x a b -
        (1 - a * b * q ^ n) * (1 - q ^ (n + 1)) * alSalamChihara n q x a b := by
  simp [alSalamChihara_def, alSalamChiharaPoly_succ_succ]

/-- The $n$-th dual Al-Salam--Chihara polynomial $\hat{Q}_n(X \mid a, b, q) \in R[X]$ over a
commutative ring `R`, defined by $\hat{Q}_0 = 1$, $\hat{Q}_1 = (a + b) - 2 X$, and
$\hat{Q}_{n + 2} = ((a + b) - 2 q^{n + 1} X) \hat{Q}_{n + 1} -
(a b - q^n)(1 - q^{n + 1}) \hat{Q}_n$. -/
@[expose] noncomputable def dualAlSalamChiharaPoly (q a b : R) : ℕ → R[X]
  | 0 => 1
  | 1 => C (a + b) - 2 * X
  | n + 2 =>
      (C (a + b) - 2 * C (q ^ (n + 1)) * X) * dualAlSalamChiharaPoly q a b (n + 1) -
        C ((a * b - q ^ n) * (1 - q ^ (n + 1))) * dualAlSalamChiharaPoly q a b n

/-- Base case $\hat{Q}_0(X \mid a, b, q) = 1$ in $R[X]$. -/
@[simp, grind =] theorem dualAlSalamChiharaPoly_zero (q a b : R) :
    dualAlSalamChiharaPoly q a b 0 = 1 := rfl

/-- Linear dual Al-Salam--Chihara polynomial $\hat{Q}_1(X \mid a, b, q) = (a + b) - 2 X$ in
$R[X]$. -/
@[simp, grind =] theorem dualAlSalamChiharaPoly_one (q a b : R) :
    dualAlSalamChiharaPoly q a b 1 = C (a + b) - 2 * X := rfl

/-- Three-term recurrence step for `dualAlSalamChiharaPoly` in $R[X]$. -/
@[grind =] theorem dualAlSalamChiharaPoly_succ_succ (q a b : R) (n : ℕ) :
    dualAlSalamChiharaPoly q a b (n + 2) =
      (C (a + b) - 2 * C (q ^ (n + 1)) * X) * dualAlSalamChiharaPoly q a b (n + 1) -
        C ((a * b - q ^ n) * (1 - q ^ (n + 1))) * dualAlSalamChiharaPoly q a b n := rfl

/-- Quadratic dual Al-Salam--Chihara polynomial $\hat{Q}_2(X \mid a, b, q)$ in $R[X]$. -/
theorem dualAlSalamChiharaPoly_two (q a b : R) :
    dualAlSalamChiharaPoly q a b 2 =
      (C (a + b) - 2 * C q * X) * (C (a + b) - 2 * X) - C ((a * b - 1) * (1 - q)) := by
  simp [dualAlSalamChiharaPoly_succ_succ]

/-- Degree upper bound $\deg(\hat{Q}_n(X \mid a, b, q)) \le n$ in any commutative ring `R`. -/
theorem natDegree_dualAlSalamChiharaPoly_le (q a b : R) (n : ℕ) :
    (dualAlSalamChiharaPoly q a b n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [dualAlSalamChiharaPoly_one]
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
    rw [← C_ofNat]
    exact (natDegree_C_mul_le 2 X).trans natDegree_X_le
  | more n ih0 ih1 =>
    rw [dualAlSalamChiharaPoly_succ_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have hlin : (C (a + b) - 2 * C (q ^ (n + 1)) * X).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
        rw [← C_ofNat, ← map_mul]
        exact (natDegree_C_mul_le _ X).trans natDegree_X_le
      exact natDegree_mul_le.trans (by omega)
    · exact (natDegree_C_mul_le _ _).trans (by omega)

/-- The $n$-th dual Al-Salam--Chihara polynomial $\hat{Q}_n(x \mid a, b, q)$ evaluated at
$x \in R$. -/
@[expose] noncomputable def dualAlSalamChihara (n : ℕ) (q x a b : R) : R :=
  (dualAlSalamChiharaPoly q a b n).eval x

/-- Defining polynomial evaluation formula for `QCalculus.dualAlSalamChihara`. -/
theorem dualAlSalamChihara_def (n : ℕ) (q x a b : R) :
    dualAlSalamChihara n q x a b = (dualAlSalamChiharaPoly q a b n).eval x := rfl

/-- Base case $\hat{Q}_0(x \mid a, b, q) = 1$. -/
@[simp, grind =] theorem dualAlSalamChihara_zero (q x a b : R) :
    dualAlSalamChihara 0 q x a b = 1 := by
  simp [dualAlSalamChihara_def]

/-- Linear evaluation $\hat{Q}_1(x \mid a, b, q) = (a + b) - 2 x$. -/
@[simp, grind =] theorem dualAlSalamChihara_one (q x a b : R) :
    dualAlSalamChihara 1 q x a b = (a + b) - 2 * x := by
  simp [dualAlSalamChihara_def]

/-- Three-term recurrence step for `dualAlSalamChihara`. -/
@[grind =] theorem dualAlSalamChihara_succ_succ (n : ℕ) (q x a b : R) :
    dualAlSalamChihara (n + 2) q x a b =
      ((a + b) - 2 * x * q ^ (n + 1)) * dualAlSalamChihara (n + 1) q x a b -
        (a * b - q ^ n) * (1 - q ^ (n + 1)) * dualAlSalamChihara n q x a b := by
  simp only [dualAlSalamChihara_def, dualAlSalamChiharaPoly_succ_succ, eval_sub, eval_mul, eval_C,
    eval_X, eval_ofNat]
  ring

end AlSalamChiharaDefs

/-! ### Big $q$-Hermite, Dual Continuous $q$-Hermite, and Bridges -/

section Subfamilies

variable {R : Type*} [CommRing R]

/-- The $n$-th big $q$-Hermite polynomial $h_n(X \mid a, q) = Q_n(X \mid a, 0, q)$ in $R[X]$. -/
@[expose] noncomputable def bigQHermitePoly (q a : R) (n : ℕ) : R[X] :=
  alSalamChiharaPoly q a 0 n

/-- Definitional specialization formula for `QCalculus.bigQHermitePoly`. -/
theorem bigQHermitePoly_def (q a : R) (n : ℕ) :
    bigQHermitePoly q a n = alSalamChiharaPoly q a 0 n := rfl

/-- Base case $h_0(X \mid a, q) = 1$ in $R[X]$. -/
@[simp, grind =] theorem bigQHermitePoly_zero (q a : R) :
    bigQHermitePoly q a 0 = 1 := by
  simp [bigQHermitePoly_def]

/-- Linear big $q$-Hermite polynomial $h_1(X \mid a, q) = 2 X - a$ in $R[X]$. -/
@[simp, grind =] theorem bigQHermitePoly_one (q a : R) :
    bigQHermitePoly q a 1 = 2 * X - C a := by
  simp [bigQHermitePoly_def]

/-- Three-term recurrence step for `bigQHermitePoly` in $R[X]$. -/
@[grind =] theorem bigQHermitePoly_succ_succ (q a : R) (n : ℕ) :
    bigQHermitePoly q a (n + 2) =
      (2 * X - C (a * q ^ (n + 1))) * bigQHermitePoly q a (n + 1) -
        C (1 - q ^ (n + 1)) * bigQHermitePoly q a n := by
  simp [bigQHermitePoly_def, alSalamChiharaPoly_succ_succ]

/-- Degree upper bound $\deg(h_n(X \mid a, q)) \le n$ in any commutative ring `R`. -/
theorem natDegree_bigQHermitePoly_le (q a : R) (n : ℕ) :
    (bigQHermitePoly q a n).natDegree ≤ n :=
  natDegree_alSalamChiharaPoly_le q a 0 n

/-- The $n$-th big $q$-Hermite polynomial $h_n(x \mid a, q) = Q_n(x \mid a, 0, q)$ evaluated at
$x \in R$. -/
@[expose] noncomputable def bigQHermite (n : ℕ) (q x a : R) : R :=
  alSalamChihara n q x a 0

/-- Definitional specialization formula for `QCalculus.bigQHermite`. -/
theorem bigQHermite_def (n : ℕ) (q x a : R) :
    bigQHermite n q x a = alSalamChihara n q x a 0 := rfl

/-- Polynomial evaluation representation for `QCalculus.bigQHermite`. -/
theorem bigQHermite_eq_eval (n : ℕ) (q x a : R) :
    bigQHermite n q x a = (bigQHermitePoly q a n).eval x := rfl

/-- Base case $h_0(x \mid a, q) = 1$. -/
@[simp, grind =] theorem bigQHermite_zero (q x a : R) :
    bigQHermite 0 q x a = 1 := by
  simp [bigQHermite_def]

/-- Linear evaluation $h_1(x \mid a, q) = 2 x - a$. -/
@[simp, grind =] theorem bigQHermite_one (q x a : R) :
    bigQHermite 1 q x a = 2 * x - a := by
  simp [bigQHermite_def]

/-- Three-term recurrence step for `bigQHermite`. -/
@[grind =] theorem bigQHermite_succ_succ (n : ℕ) (q x a : R) :
    bigQHermite (n + 2) q x a =
      (2 * x - a * q ^ (n + 1)) * bigQHermite (n + 1) q x a -
        (1 - q ^ (n + 1)) * bigQHermite n q x a := by
  simp [bigQHermite_def, alSalamChihara_succ_succ]

/-- The $n$-th dual big $q$-Hermite polynomial $\hat{h}_n(X \mid a, q) = \hat{Q}_n(X \mid a, 0, q)$
in $R[X]$. -/
@[expose] noncomputable def dualBigQHermitePoly (q a : R) (n : ℕ) : R[X] :=
  dualAlSalamChiharaPoly q a 0 n

/-- Definitional specialization formula for `QCalculus.dualBigQHermitePoly`. -/
theorem dualBigQHermitePoly_def (q a : R) (n : ℕ) :
    dualBigQHermitePoly q a n = dualAlSalamChiharaPoly q a 0 n := rfl

/-- Base case $\hat{h}_0(X \mid a, q) = 1$ in $R[X]$. -/
@[simp, grind =] theorem dualBigQHermitePoly_zero (q a : R) :
    dualBigQHermitePoly q a 0 = 1 := by
  simp [dualBigQHermitePoly_def]

/-- Linear dual big $q$-Hermite polynomial $\hat{h}_1(X \mid a, q) = a - 2 X$ in $R[X]$. -/
@[simp, grind =] theorem dualBigQHermitePoly_one (q a : R) :
    dualBigQHermitePoly q a 1 = C a - 2 * X := by
  simp [dualBigQHermitePoly_def]

/-- Three-term recurrence step for `dualBigQHermitePoly` in $R[X]$. -/
@[grind =] theorem dualBigQHermitePoly_succ_succ (q a : R) (n : ℕ) :
    dualBigQHermitePoly q a (n + 2) =
      (C a - 2 * C (q ^ (n + 1)) * X) * dualBigQHermitePoly q a (n + 1) +
        C (q ^ n * (1 - q ^ (n + 1))) * dualBigQHermitePoly q a n := by
  simp only [dualBigQHermitePoly_def, dualAlSalamChiharaPoly_succ_succ, add_zero, mul_zero,
    zero_sub, neg_mul, map_neg, sub_neg_eq_add]

/-- Degree upper bound $\deg(\hat{h}_n(X \mid a, q)) \le n$ in any commutative ring `R`. -/
theorem natDegree_dualBigQHermitePoly_le (q a : R) (n : ℕ) :
    (dualBigQHermitePoly q a n).natDegree ≤ n :=
  natDegree_dualAlSalamChiharaPoly_le q a 0 n

/-- The $n$-th dual big $q$-Hermite polynomial $\hat{h}_n(x \mid a, q) = \hat{Q}_n(x \mid a, 0, q)$
evaluated at $x \in R$. -/
@[expose] noncomputable def dualBigQHermite (n : ℕ) (q x a : R) : R :=
  dualAlSalamChihara n q x a 0

/-- Definitional specialization formula for `QCalculus.dualBigQHermite`. -/
theorem dualBigQHermite_def (n : ℕ) (q x a : R) :
    dualBigQHermite n q x a = dualAlSalamChihara n q x a 0 := rfl

/-- Polynomial evaluation representation for `QCalculus.dualBigQHermite`. -/
theorem dualBigQHermite_eq_eval (n : ℕ) (q x a : R) :
    dualBigQHermite n q x a = (dualBigQHermitePoly q a n).eval x := rfl

/-- Base case $\hat{h}_0(x \mid a, q) = 1$. -/
@[simp, grind =] theorem dualBigQHermite_zero (q x a : R) :
    dualBigQHermite 0 q x a = 1 := by
  simp [dualBigQHermite_def]

/-- Linear evaluation $\hat{h}_1(x \mid a, q) = a - 2 x$. -/
@[simp, grind =] theorem dualBigQHermite_one (q x a : R) :
    dualBigQHermite 1 q x a = a - 2 * x := by
  simp [dualBigQHermite_def]

/-- Three-term recurrence step for `dualBigQHermite`. -/
@[grind =] theorem dualBigQHermite_succ_succ (n : ℕ) (q x a : R) :
    dualBigQHermite (n + 2) q x a =
      (a - 2 * x * q ^ (n + 1)) * dualBigQHermite (n + 1) q x a +
        q ^ n * (1 - q ^ (n + 1)) * dualBigQHermite n q x a := by
  simp only [dualBigQHermite_def, dualAlSalamChihara_succ_succ, mul_zero, add_zero, zero_sub,
    neg_mul, sub_neg_eq_add]

/-- The $n$-th dual continuous $q$-Hermite polynomial
$b_n(X \mid q) = \hat{Q}_n(X \mid 0, 0, q)$ in $R[X]$. -/
@[expose] noncomputable def dualContinuousQHermitePoly (q : R) (n : ℕ) : R[X] :=
  dualAlSalamChiharaPoly q 0 0 n

/-- Definitional specialization formula for `QCalculus.dualContinuousQHermitePoly`. -/
theorem dualContinuousQHermitePoly_def (q : R) (n : ℕ) :
    dualContinuousQHermitePoly q n = dualAlSalamChiharaPoly q 0 0 n := rfl

/-- Base case $b_0(X \mid q) = 1$ in $R[X]$. -/
@[simp, grind =] theorem dualContinuousQHermitePoly_zero (q : R) :
    dualContinuousQHermitePoly q 0 = 1 := by
  simp [dualContinuousQHermitePoly_def]

/-- Linear dual continuous $q$-Hermite polynomial $b_1(X \mid q) = -2 X$ in $R[X]$. -/
@[simp, grind =] theorem dualContinuousQHermitePoly_one (q : R) :
    dualContinuousQHermitePoly q 1 = -(2 * X) := by
  simp [dualContinuousQHermitePoly_def]

/-- Three-term recurrence step for `dualContinuousQHermitePoly` in $R[X]$. -/
@[grind =] theorem dualContinuousQHermitePoly_succ_succ (q : R) (n : ℕ) :
    dualContinuousQHermitePoly q (n + 2) =
      -(2 * C (q ^ (n + 1)) * X) * dualContinuousQHermitePoly q (n + 1) +
        C (q ^ n * (1 - q ^ (n + 1))) * dualContinuousQHermitePoly q n := by
  simp only [dualContinuousQHermitePoly_def, dualAlSalamChiharaPoly_succ_succ, add_zero, map_zero,
    zero_sub, mul_zero, neg_mul, map_neg, sub_neg_eq_add]

/-- Quadratic dual continuous $q$-Hermite polynomial $b_2(X \mid q) = 4 q X^2 + (1 - q)$ in
$R[X]$. -/
theorem dualContinuousQHermitePoly_two (q : R) :
    dualContinuousQHermitePoly q 2 = 4 * C q * X ^ 2 + C (1 - q) := by
  rw [dualContinuousQHermitePoly_succ_succ, dualContinuousQHermitePoly_one,
    dualContinuousQHermitePoly_zero, zero_add, pow_one, pow_zero, one_mul, mul_one]
  ring

/-- Degree upper bound $\deg(b_n(X \mid q)) \le n$ in any commutative ring `R`. -/
theorem natDegree_dualContinuousQHermitePoly_le (q : R) (n : ℕ) :
    (dualContinuousQHermitePoly q n).natDegree ≤ n :=
  natDegree_dualAlSalamChiharaPoly_le q 0 0 n

/-- The $n$-th dual continuous $q$-Hermite polynomial
$b_n(x \mid q) = \hat{Q}_n(x \mid 0, 0, q)$ evaluated at $x \in R$. -/
@[expose] noncomputable def dualContinuousQHermite (n : ℕ) (q x : R) : R :=
  dualAlSalamChihara n q x 0 0

/-- Definitional specialization formula for `QCalculus.dualContinuousQHermite`. -/
theorem dualContinuousQHermite_def (n : ℕ) (q x : R) :
    dualContinuousQHermite n q x = dualAlSalamChihara n q x 0 0 := rfl

/-- Polynomial evaluation representation for `QCalculus.dualContinuousQHermite`. -/
theorem dualContinuousQHermite_eq_eval (n : ℕ) (q x : R) :
    dualContinuousQHermite n q x = (dualContinuousQHermitePoly q n).eval x := rfl

/-- Base case $b_0(x \mid q) = 1$. -/
@[simp, grind =] theorem dualContinuousQHermite_zero (q x : R) :
    dualContinuousQHermite 0 q x = 1 := by
  simp [dualContinuousQHermite_def]

/-- Linear evaluation $b_1(x \mid q) = -2 x$. -/
@[simp, grind =] theorem dualContinuousQHermite_one (q x : R) :
    dualContinuousQHermite 1 q x = -(2 * x) := by
  simp [dualContinuousQHermite_def]

/-- Three-term recurrence step for `dualContinuousQHermite`. -/
@[grind =] theorem dualContinuousQHermite_succ_succ (n : ℕ) (q x : R) :
    dualContinuousQHermite (n + 2) q x =
      -(2 * x * q ^ (n + 1)) * dualContinuousQHermite (n + 1) q x +
        q ^ n * (1 - q ^ (n + 1)) * dualContinuousQHermite n q x := by
  simp only [dualContinuousQHermite_def, dualAlSalamChihara_succ_succ, add_zero, zero_sub,
    mul_zero, neg_mul, sub_neg_eq_add]

/-- Bridge identity identifying the continuous $q$-Hermite polynomial $H_n(X \mid q)$ with the
zero-parameter Al-Salam--Chihara polynomial $Q_n(X \mid 0, 0, q)$ in $R[X]$. -/
theorem continuousQHermitePoly_eq_alSalamChiharaPoly (q : R) (n : ℕ) :
    continuousQHermitePoly q n = alSalamChiharaPoly q 0 0 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [continuousQHermitePoly_succ_succ, alSalamChiharaPoly_succ_succ, ih0, ih1]
    simp

/-- Bridge identity identifying the continuous $q$-Hermite evaluation $H_n(x \mid q)$ with
$Q_n(x \mid 0, 0, q)$. -/
theorem continuousQHermite_eq_alSalamChihara (n : ℕ) (q x : R) :
    continuousQHermite n q x = alSalamChihara n q x 0 0 := by
  rw [continuousQHermite_def, alSalamChihara_def, continuousQHermitePoly_eq_alSalamChiharaPoly]

/-- Specialization identity $H_n(X \mid q) = h_n(X \mid 0, q)$ in $R[X]$. -/
theorem continuousQHermitePoly_eq_bigQHermitePoly (q : R) (n : ℕ) :
    continuousQHermitePoly q n = bigQHermitePoly q 0 n :=
  continuousQHermitePoly_eq_alSalamChiharaPoly q n

/-- Specialization identity $H_n(x \mid q) = h_n(x \mid 0, q)$. -/
theorem continuousQHermite_eq_bigQHermite (n : ℕ) (q x : R) :
    continuousQHermite n q x = bigQHermite n q x 0 :=
  continuousQHermite_eq_alSalamChihara n q x

/-- Specialization identity $b_n(X \mid q) = \hat{h}_n(X \mid 0, q)$ in $R[X]$. -/
theorem dualContinuousQHermitePoly_eq_dualBigQHermitePoly (q : R) (n : ℕ) :
    dualContinuousQHermitePoly q n = dualBigQHermitePoly q 0 n := rfl

/-- Specialization identity $b_n(x \mid q) = \hat{h}_n(x \mid 0, q)$. -/
theorem dualContinuousQHermite_eq_dualBigQHermite (n : ℕ) (q x : R) :
    dualContinuousQHermite n q x = dualBigQHermite n q x 0 := rfl

/-- Concrete $n = 2$ evaluation $b_2(x \mid q) = 4 q x^2 + (1 - q)$. -/
theorem dualContinuousQHermite_two (q x : R) :
    dualContinuousQHermite 2 q x = 4 * q * x ^ 2 + (1 - q) := by
  rw [dualContinuousQHermite_succ_succ, dualContinuousQHermite_one,
    dualContinuousQHermite_zero]
  ring

/-- Concrete $n = 2$ evaluation $H_2(x \mid q) = 4 x^2 - (1 - q)$ and
$b_2(x \mid q) = 4 q x^2 + (1 - q)$. -/
theorem continuousQHermite_dual_two (q x : R) :
    continuousQHermite 2 q x = 4 * x ^ 2 - (1 - q) ∧
      dualContinuousQHermite 2 q x = 4 * q * x ^ 2 + (1 - q) :=
  ⟨continuousQHermite_two q x, dualContinuousQHermite_two q x⟩

/-- Concrete $n = 2$ evaluation of `dualAlSalamChihara`. -/
theorem dualAlSalamChihara_two (q x a b : R) :
    dualAlSalamChihara 2 q x a b =
      ((a + b) - 2 * x * q) * ((a + b) - 2 * x) - (a * b - 1) * (1 - q) := by
  simp [dualAlSalamChihara_succ_succ]

/-- Concrete $n = 2$ evaluation of `alSalamChihara` and `dualAlSalamChihara`. -/
theorem alSalamChihara_two (q x a b : R) :
    alSalamChihara 2 q x a b = (2 * x - (a + b) * q) * (2 * x - (a + b)) - (1 - a * b) * (1 - q) ∧
      dualAlSalamChihara 2 q x a b =
        ((a + b) - 2 * x * q) * ((a + b) - 2 * x) - (a * b - 1) * (1 - q) :=
  ⟨by simp [alSalamChihara_succ_succ], dualAlSalamChihara_two q x a b⟩

end Subfamilies

/-! ### Ring Homomorphism Equivariance -/

section RingHomMap

/-- Ring homomorphisms commute with `alSalamChiharaPoly`. -/
theorem map_alSalamChiharaPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q a b : R) (n : ℕ) :
    (alSalamChiharaPoly q a b n).map f = alSalamChiharaPoly (f q) (f a) (f b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [alSalamChiharaPoly_one, alSalamChiharaPoly_one]
    simp
  | more n ih0 ih1 =>
    rw [alSalamChiharaPoly_succ_succ, alSalamChiharaPoly_succ_succ]
    simp [ih0, ih1]

/-- Ring homomorphisms commute with `alSalamChihara`. -/
theorem map_alSalamChihara {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (q x a b : R) :
    f (alSalamChihara n q x a b) = alSalamChihara n (f q) (f x) (f a) (f b) := by
  rw [alSalamChihara_def, alSalamChihara_def, ← Polynomial.eval_map_apply,
    map_alSalamChiharaPoly]

/-- Ring homomorphisms commute with `dualAlSalamChiharaPoly`. -/
theorem map_dualAlSalamChiharaPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q a b : R) (n : ℕ) :
    (dualAlSalamChiharaPoly q a b n).map f = dualAlSalamChiharaPoly (f q) (f a) (f b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [dualAlSalamChiharaPoly_one, dualAlSalamChiharaPoly_one]
    simp
  | more n ih0 ih1 =>
    rw [dualAlSalamChiharaPoly_succ_succ, dualAlSalamChiharaPoly_succ_succ]
    simp [ih0, ih1]

/-- Ring homomorphisms commute with `dualAlSalamChihara`. -/
theorem map_dualAlSalamChihara {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (q x a b : R) :
    f (dualAlSalamChihara n q x a b) = dualAlSalamChihara n (f q) (f x) (f a) (f b) := by
  rw [dualAlSalamChihara_def, dualAlSalamChihara_def, ← Polynomial.eval_map_apply,
    map_dualAlSalamChiharaPoly]

/-- Ring homomorphisms commute with `bigQHermitePoly`. -/
theorem map_bigQHermitePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q a : R) (n : ℕ) :
    (bigQHermitePoly q a n).map f = bigQHermitePoly (f q) (f a) n := by
  simpa only [bigQHermitePoly_def, map_zero] using map_alSalamChiharaPoly f q a 0 n

/-- Ring homomorphisms commute with `bigQHermite`. -/
theorem map_bigQHermite {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (q x a : R) :
    f (bigQHermite n q x a) = bigQHermite n (f q) (f x) (f a) := by
  simpa only [bigQHermite_def, map_zero] using map_alSalamChihara f n q x a 0

/-- Ring homomorphisms commute with `dualBigQHermitePoly`. -/
theorem map_dualBigQHermitePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q a : R) (n : ℕ) :
    (dualBigQHermitePoly q a n).map f = dualBigQHermitePoly (f q) (f a) n := by
  simpa only [dualBigQHermitePoly_def, map_zero] using map_dualAlSalamChiharaPoly f q a 0 n

/-- Ring homomorphisms commute with `dualBigQHermite`. -/
theorem map_dualBigQHermite {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (q x a : R) :
    f (dualBigQHermite n q x a) = dualBigQHermite n (f q) (f x) (f a) := by
  simpa only [dualBigQHermite_def, map_zero] using map_dualAlSalamChihara f n q x a 0

/-- Ring homomorphisms commute with `dualContinuousQHermitePoly`. -/
theorem map_dualContinuousQHermitePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q : R) (n : ℕ) :
    (dualContinuousQHermitePoly q n).map f = dualContinuousQHermitePoly (f q) n := by
  simpa only [dualContinuousQHermitePoly_def, map_zero] using
    map_dualAlSalamChiharaPoly f q 0 0 n

/-- Ring homomorphisms commute with `dualContinuousQHermite`. -/
theorem map_dualContinuousQHermite {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (q x : R) :
    f (dualContinuousQHermite n q x) = dualContinuousQHermite n (f q) (f x) := by
  simpa only [dualContinuousQHermite_def, map_zero] using map_dualAlSalamChihara f n q x 0 0

end RingHomMap

/-! ### Formal Power Series Functional Equations and Convolution Orthogonality -/

section GeneratingSeriesAndOrthogonality

private lemma qPochhammer_self_ne_zero_of_pow_succ_ne_one {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, q ^ (k + 1) ≠ 1) (n : ℕ) : TauCeti.qPochhammer q q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  exact fun k _ h ↦ hq k (by rw [pow_succ', h])

private lemma powerSeries_eq_one_of_eq_rescale {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, q ^ (k + 1) ≠ 1) {H : PowerSeries K} (h0 : PowerSeries.coeff 0 H = 1)
    (hfix : H = PowerSeries.rescale q H) : H = 1 := by
  ext n
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n))]
    have hn := congrArg (PowerSeries.coeff (n + 1)) hfix
    rw [PowerSeries.coeff_rescale] at hn
    have hfac : (1 - q ^ (n + 1)) * PowerSeries.coeff (n + 1) H = 0 := by
      rw [sub_mul, one_mul, ← hn, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hq n).symm)

private lemma coeff_quad_mul {K : Type*} [Field K] (c₁ c₂ : K) (H : PowerSeries K) :
    let Q : PowerSeries K :=
      1 - PowerSeries.C c₁ * PowerSeries.X + PowerSeries.C c₂ * PowerSeries.X ^ 2
    PowerSeries.coeff 0 (Q * H) = PowerSeries.coeff 0 H ∧
      PowerSeries.coeff 1 (Q * H) = PowerSeries.coeff 1 H - c₁ * PowerSeries.coeff 0 H ∧
      ∀ n : ℕ, PowerSeries.coeff (n + 2) (Q * H) =
        PowerSeries.coeff (n + 2) H - c₁ * PowerSeries.coeff (n + 1) H +
          c₂ * PowerSeries.coeff n H := by
  intro Q
  have hQ : Q * H = H - PowerSeries.C c₁ * (PowerSeries.X * H) +
      PowerSeries.C c₂ * (PowerSeries.X ^ 2 * H) := by simp only [Q]; ring
  refine ⟨?_, ?_, fun n ↦ ?_⟩ <;>
    simp only [hQ, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_X_mul, pow_two, mul_assoc, mul_zero, sub_zero, add_zero]

private lemma gf_eq_of_quad_rec {K : Type*} [Field K] {q : K} (hq : ∀ k : ℕ, q ^ (k + 1) ≠ 1)
    (c₁ c₂ d₁ d₂ : K) (f : ℕ → K) (hf0 : f 0 = 1) (hf1 : f 1 = c₁ - d₁)
    (hf2 : ∀ n : ℕ, f (n + 2) =
      (c₁ - d₁ * q ^ (n + 1)) * f (n + 1) - (c₂ - d₂ * q ^ n) * (1 - q ^ (n + 1)) * f n) :
    let H : PowerSeries K := PowerSeries.mk fun n ↦ f n / TauCeti.qPochhammer q q n
    (1 - PowerSeries.C c₁ * PowerSeries.X + PowerSeries.C c₂ * PowerSeries.X ^ 2) * H =
      (1 - PowerSeries.C d₁ * PowerSeries.X + PowerSeries.C d₂ * PowerSeries.X ^ 2) *
        PowerSeries.rescale q H := by
  intro H
  have hqp := qPochhammer_self_ne_zero_of_pow_succ_ne_one hq
  obtain ⟨hL0, hL1, hLn⟩ := coeff_quad_mul c₁ c₂ H
  obtain ⟨hR0, hR1, hRn⟩ := coeff_quad_mul d₁ d₂ (PowerSeries.rescale q H)
  ext n
  rcases n with _ | _ | n
  · rw [hL0, hR0, PowerSeries.coeff_rescale, pow_zero, one_mul]
  · rw [hL1, hR1, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, pow_zero, pow_one, one_mul]
    simp only [H, PowerSeries.coeff_mk, hf0, hf1, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
      div_one]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hq 0).symm)
    field_simp [h1q]
    ring
  · rw [hLn n, hRn n, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale]
    simp only [H, PowerSeries.coeff_mk, hf2, TauCeti.qPochhammer_succ, ← pow_succ']
    have h1q1 : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (hq n).symm
    have h1q2 : 1 - q ^ (n + 2) ≠ 0 := sub_ne_zero.mpr (hq (n + 1)).symm
    field_simp [hqp n, h1q1, h1q2]
    ring

/-- Formal power series functional equation for the Al-Salam--Chihara generating series
$F(T) = \sum_{n \ge 0} \frac{Q_n(x \mid a, b, q)}{(q; q)_n} T^n$:
$(1 - 2 x T + T^2) F(T) = (1 - a T) (1 - b T) F(q T)$. -/
theorem alSalamChihara_gf_eq {K : Type*} [Field K] {q : K} (hq : ∀ k : ℕ, q ^ (k + 1) ≠ 1)
    (x a b : K) :
    let F : PowerSeries K :=
      PowerSeries.mk fun n ↦ alSalamChihara n q x a b / TauCeti.qPochhammer q q n
    (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) * F =
      (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) *
        PowerSeries.rescale q F := by
  intro F
  rw [show (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) =
      1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.C 1 * PowerSeries.X ^ 2 by simp,
    show (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) =
      1 - PowerSeries.C (a + b) * PowerSeries.X + PowerSeries.C (a * b) * PowerSeries.X ^ 2 by
      simp only [map_add, map_mul]; ring]
  exact gf_eq_of_quad_rec hq (2 * x) 1 (a + b) (a * b) (fun n ↦ alSalamChihara n q x a b)
    (alSalamChihara_zero q x a b) (alSalamChihara_one q x a b)
    (fun n ↦ alSalamChihara_succ_succ n q x a b)

/-- Formal power series functional equation for the dual Al-Salam--Chihara generating series
$G(T) = \sum_{n \ge 0} \frac{\hat{Q}_n(x \mid a, b, q)}{(q; q)_n} T^n$:
$(1 - a T) (1 - b T) G(T) = (1 - 2 x T + T^2) G(q T)$. -/
theorem dualAlSalamChihara_gf_eq {K : Type*} [Field K] {q : K} (hq : ∀ k : ℕ, q ^ (k + 1) ≠ 1)
    (x a b : K) :
    let G : PowerSeries K :=
      PowerSeries.mk fun n ↦ dualAlSalamChihara n q x a b / TauCeti.qPochhammer q q n
    (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) * G =
      (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.rescale q G := by
  intro G
  rw [show (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) =
      1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.C 1 * PowerSeries.X ^ 2 by simp,
    show (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) =
      1 - PowerSeries.C (a + b) * PowerSeries.X + PowerSeries.C (a * b) * PowerSeries.X ^ 2 by
      simp only [map_add, map_mul]; ring]
  exact gf_eq_of_quad_rec hq (a + b) (a * b) (2 * x) 1 (fun n ↦ dualAlSalamChihara n q x a b)
    (dualAlSalamChihara_zero q x a b) (dualAlSalamChihara_one q x a b)
    (fun n ↦ by rw [dualAlSalamChihara_succ_succ, one_mul])

/-- Product identity $F(T) G(T) = 1$ for the Al-Salam--Chihara and dual Al-Salam--Chihara formal
generating series over any field `K` with `∀ k, q ^ (k + 1) ≠ 1`. -/
theorem alSalamChihara_gf_mul_dual_eq_one {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, q ^ (k + 1) ≠ 1) (x a b : K) :
    (PowerSeries.mk fun n ↦ alSalamChihara n q x a b / TauCeti.qPochhammer q q n) *
      (PowerSeries.mk fun n ↦ dualAlSalamChihara n q x a b / TauCeti.qPochhammer q q n) = 1 := by
  let F : PowerSeries K :=
    PowerSeries.mk fun n ↦ alSalamChihara n q x a b / TauCeti.qPochhammer q q n
  let G : PowerSeries K :=
    PowerSeries.mk fun n ↦ dualAlSalamChihara n q x a b / TauCeti.qPochhammer q q n
  let P₁ : PowerSeries K := 1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2
  let P₂ : PowerSeries K :=
    (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)
  have hmul : (P₁ * P₂) * (F * G) = (P₁ * P₂) * PowerSeries.rescale q (F * G) := by
    calc
      (P₁ * P₂) * (F * G) = (P₁ * F) * (P₂ * G) := by ring
      _ = (P₂ * PowerSeries.rescale q F) * (P₁ * PowerSeries.rescale q G) := by
        dsimp only [P₁, P₂, F, G]
        rw [alSalamChihara_gf_eq hq x a b, dualAlSalamChihara_gf_eq hq x a b]
      _ = (P₁ * P₂) * PowerSeries.rescale q (F * G) := by rw [map_mul]; ring
  have hne : P₁ * P₂ ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    simp [P₁, P₂] at hc
  exact powerSeries_eq_one_of_eq_rescale hq (by rw [PowerSeries.coeff_mul]; simp)
    (mul_left_cancel₀ hne hmul)

private lemma qBinom_conv_of_gf_mul_eq_one {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, q ^ (k + 1) ≠ 1) (f g : ℕ → K)
    (hfg : (PowerSeries.mk fun n ↦ f n / TauCeti.qPochhammer q q n) *
        (PowerSeries.mk fun n ↦ g n / TauCeti.qPochhammer q q n) = 1) (n : ℕ) :
    ∑ j ∈ range (n + 1), QAnalogue.qBinom q n j * f j * g (n - j) = if n = 0 then 1 else 0 := by
  have hqp := qPochhammer_self_ne_zero_of_pow_succ_ne_one hq
  have hcn := congrArg (fun S ↦ TauCeti.qPochhammer q q n * PowerSeries.coeff n S) hfg
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_one, PowerSeries.coeff_mk] at hcn
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k ↦ (f j / TauCeti.qPochhammer q q j) * (g k / TauCeti.qPochhammer q q k)) n,
    Finset.mul_sum] at hcn
  have hleft : (∑ j ∈ range (n + 1), TauCeti.qPochhammer q q n *
      ((f j / TauCeti.qPochhammer q q j) * (g (n - j) / TauCeti.qPochhammer q q (n - j)))) =
      ∑ j ∈ range (n + 1), QAnalogue.qBinom q n j * f j * g (n - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [QCalculus.qBinom_eq_qPochhammer_div hjn (hqp j) (hqp (n - j))]
    field_simp [hqp j, hqp (n - j)]
  rw [hleft] at hcn
  rw [hcn]
  split_ifs with hn <;> simp [hn]

private lemma eq_zero_of_infinite_eval_domain {A : Type*} [CommRing A] [IsDomain A]
    {P : A[X]} {f : ℕ → A} (hf : Function.Injective f) (h : ∀ k : ℕ, P.eval (f k) = 0) :
    P = 0 := by
  classical
  by_contra hP
  have hsub : Set.range f ⊆ (P.roots.toFinset : Set A) := by
    rintro _ ⟨k, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, h k]
  exact (Set.infinite_range_of_injective hf) (Set.Finite.subset (Finset.finite_toSet _) hsub)

private lemma eval₂_eq_zero_of_forall_nat {A : Type*} [CommRing A] (ψ : A →+* ℚ) {P : A[X]}
    (h : ∀ m : ℕ, Polynomial.eval₂ ψ (m : ℚ) P = 0) (c : ℕ) : ψ (P.coeff c) = 0 := by
  have hmap : P.map ψ = 0 := eq_zero_of_infinite_eval_domain Nat.cast_injective fun m ↦ by
    rw [Polynomial.eval_map]
    exact h m
  simpa [Polynomial.coeff_map] using congrArg (fun Q : ℚ[X] ↦ Q.coeff c) hmap

private noncomputable def evalPoly1 {S : Type*} [CommRing S] (x₀ : S) : ℤ[X] →+* S :=
  Polynomial.eval₂RingHom (Int.castRingHom S) x₀

private noncomputable def evalPoly2 {S : Type*} [CommRing S] (x₀ a₀ : S) : (ℤ[X])[X] →+* S :=
  Polynomial.eval₂RingHom (evalPoly1 x₀) a₀

private noncomputable def evalPoly3 {S : Type*} [CommRing S] (x₀ a₀ b₀ : S) :
    ((ℤ[X])[X])[X] →+* S :=
  Polynomial.eval₂RingHom (evalPoly2 x₀ a₀) b₀

private noncomputable def evalPoly4 {S : Type*} [CommRing S] (q₀ x₀ a₀ b₀ : S) :
    (((ℤ[X])[X])[X])[X] →+* S :=
  Polynomial.eval₂RingHom (evalPoly3 x₀ a₀ b₀) q₀

private noncomputable def poly4Q : (((ℤ[X])[X])[X])[X] := Polynomial.X

private noncomputable def poly4B : (((ℤ[X])[X])[X])[X] := Polynomial.C Polynomial.X

private noncomputable def poly4A : (((ℤ[X])[X])[X])[X] := Polynomial.C (Polynomial.C Polynomial.X)

private noncomputable def poly4X : (((ℤ[X])[X])[X])[X] :=
  Polynomial.C (Polynomial.C (Polynomial.C Polynomial.X))

private lemma rat_inv_nat_add_two_pow_succ_ne_one (k m : ℕ) :
    (((k + 2 : ℕ) : ℚ)⁻¹) ^ (m + 1) ≠ 1 := by
  have hk1 : (1 : ℚ) < ((k + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 < k + 2)
  exact (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hk1) (Nat.succ_ne_zero m)).ne

private lemma evalPoly4_alSalamChihara_conv {S : Type*} [CommRing S] (n : ℕ) (q₀ x₀ a₀ b₀ : S) :
    evalPoly4 q₀ x₀ a₀ b₀
      ((∑ j ∈ range (n + 1), QAnalogue.qBinom poly4Q n j *
          alSalamChihara j poly4Q poly4X poly4A poly4B *
          dualAlSalamChihara (n - j) poly4Q poly4X poly4A poly4B) -
        (if n = 0 then (1 : (((ℤ[X])[X])[X])[X]) else 0)) =
      (∑ j ∈ range (n + 1), QAnalogue.qBinom q₀ n j * alSalamChihara j q₀ x₀ a₀ b₀ *
        dualAlSalamChihara (n - j) q₀ x₀ a₀ b₀) - (if n = 0 then (1 : S) else 0) := by
  simp only [map_sub, map_sum, map_mul, QAnalogue.map_qBinom, map_alSalamChihara,
    map_dualAlSalamChihara]
  rw [show evalPoly4 q₀ x₀ a₀ b₀ poly4Q = q₀ by simp [evalPoly4, poly4Q],
    show evalPoly4 q₀ x₀ a₀ b₀ poly4B = b₀ by simp [evalPoly4, evalPoly3, poly4B],
    show evalPoly4 q₀ x₀ a₀ b₀ poly4A = a₀ by simp [evalPoly4, evalPoly3, evalPoly2, poly4A],
    show evalPoly4 q₀ x₀ a₀ b₀ poly4X = x₀ by
      simp [evalPoly4, evalPoly3, evalPoly2, evalPoly1, poly4X]]
  congr 1
  split_ifs <;> simp

/-- Algebraic $q$-binomial convolution identity for the Al-Salam--Chihara and dual
Al-Salam--Chihara polynomials over any commutative ring `R`:
$\sum_{j = 0}^n \binom{n}{j}_q Q_j(x \mid a, b, q) \hat{Q}_{n - j}(x \mid a, b, q) =
\delta_{n, 0}$. -/
theorem sum_qBinom_alSalamChihara_mul_dual {R : Type*} [CommRing R] (n : ℕ) (q x a b : R) :
    ∑ j ∈ range (n + 1), QAnalogue.qBinom q n j * alSalamChihara j q x a b *
      dualAlSalamChihara (n - j) q x a b = if n = 0 then 1 else 0 := by
  let P : (((ℤ[X])[X])[X])[X] :=
    (∑ j ∈ range (n + 1), QAnalogue.qBinom poly4Q n j *
        alSalamChihara j poly4Q poly4X poly4A poly4B *
        dualAlSalamChihara (n - j) poly4Q poly4X poly4A poly4B) -
      (if n = 0 then (1 : (((ℤ[X])[X])[X])[X]) else 0)
  have hP0 : P = 0 := by
    have hq3 : ∀ mx ma mb c₃ : ℕ,
        evalPoly3 (mx : ℚ) (ma : ℚ) (mb : ℚ) (P.coeff c₃) = 0 := fun mx ma mb c₃ ↦ by
      have hmap : P.map (evalPoly3 (mx : ℚ) (ma : ℚ) (mb : ℚ)) = 0 := by
        refine eq_zero_of_infinite_eval_domain
          (inv_injective.comp (Nat.cast_injective.comp (add_left_injective 2))) fun k ↦ ?_
        rw [Polynomial.eval_map]
        change evalPoly4 (((k + 2 : ℕ) : ℚ)⁻¹) (mx : ℚ) (ma : ℚ) (mb : ℚ) P = 0
        rw [evalPoly4_alSalamChihara_conv, qBinom_conv_of_gf_mul_eq_one
          (rat_inv_nat_add_two_pow_succ_ne_one k) _ _
          (alSalamChihara_gf_mul_dual_eq_one (rat_inv_nat_add_two_pow_succ_ne_one k)
            (mx : ℚ) (ma : ℚ) (mb : ℚ)) n, sub_self]
      simpa [Polynomial.coeff_map] using congrArg (fun Q : ℚ[X] ↦ Q.coeff c₃) hmap
    have hq2 : ∀ mx ma c₃ c₂ : ℕ,
        evalPoly2 (mx : ℚ) (ma : ℚ) ((P.coeff c₃).coeff c₂) = 0 := fun mx ma c₃ c₂ ↦
      eval₂_eq_zero_of_forall_nat (evalPoly2 (mx : ℚ) (ma : ℚ)) (fun mb ↦ hq3 mx ma mb c₃) c₂
    have hq1 : ∀ mx c₃ c₂ c₁ : ℕ,
        evalPoly1 (mx : ℚ) (((P.coeff c₃).coeff c₂).coeff c₁) = 0 := fun mx c₃ c₂ c₁ ↦
      eval₂_eq_zero_of_forall_nat (evalPoly1 (mx : ℚ)) (fun ma ↦ hq2 mx ma c₃ c₂) c₁
    ext c₃ c₂ c₁ c₀
    exact Int.cast_injective (α := ℚ) (by
      simpa using eval₂_eq_zero_of_forall_nat (Int.castRingHom ℚ)
        (fun mx ↦ by simpa [evalPoly1] using hq1 mx c₃ c₂ c₁) c₀)
  have hfin := congrArg (evalPoly4 q x a b) hP0
  rw [map_zero, evalPoly4_alSalamChihara_conv, sub_eq_zero] at hfin
  exact hfin

/-- Algebraic $q$-binomial convolution identity for the big $q$-Hermite and dual big $q$-Hermite
polynomials over any commutative ring `R`. -/
theorem sum_qBinom_bigQHermite_mul_dual {R : Type*} [CommRing R] (n : ℕ) (q x a : R) :
    ∑ j ∈ range (n + 1), QAnalogue.qBinom q n j * bigQHermite j q x a *
      dualBigQHermite (n - j) q x a = if n = 0 then 1 else 0 := by
  simpa only [bigQHermite_def, dualBigQHermite_def] using
    sum_qBinom_alSalamChihara_mul_dual n q x a 0

/-- Algebraic $q$-binomial convolution identity for the continuous $q$-Hermite and dual
continuous $q$-Hermite polynomials over any commutative ring `R`. -/
theorem sum_qBinom_continuousQHermite_mul_dual {R : Type*} [CommRing R] (n : ℕ) (q x : R) :
    ∑ j ∈ range (n + 1), QAnalogue.qBinom q n j * continuousQHermite j q x *
      dualContinuousQHermite (n - j) q x = if n = 0 then 1 else 0 := by
  simp only [continuousQHermite_eq_alSalamChihara, dualContinuousQHermite_def]
  exact sum_qBinom_alSalamChihara_mul_dual n q x 0 0

private lemma alSalamChihara_C_X {R : Type*} [CommRing R] (j : ℕ) (q a b : R) :
    alSalamChihara j (C q) X (C a) (C b) = alSalamChiharaPoly q a b j := by
  rw [alSalamChihara_def, ← map_alSalamChiharaPoly C q a b j, Polynomial.eval_map,
    Polynomial.eval₂_C_X]

private lemma dualAlSalamChihara_C_X {R : Type*} [CommRing R] (j : ℕ) (q a b : R) :
    dualAlSalamChihara j (C q) X (C a) (C b) = dualAlSalamChiharaPoly q a b j := by
  rw [dualAlSalamChihara_def, ← map_dualAlSalamChiharaPoly C q a b j, Polynomial.eval_map,
    Polynomial.eval₂_C_X]

/-- Polynomial-ring $q$-binomial convolution identity for `alSalamChiharaPoly` and
`dualAlSalamChiharaPoly` in $R[X]$. -/
theorem sum_C_qBinom_mul_alSalamChiharaPoly_mul_dual {R : Type*} [CommRing R] (n : ℕ)
    (q a b : R) :
    ∑ j ∈ range (n + 1), C (QAnalogue.qBinom q n j) * alSalamChiharaPoly q a b j *
      dualAlSalamChiharaPoly q a b (n - j) = if n = 0 then 1 else 0 := by
  have h := sum_qBinom_alSalamChihara_mul_dual n (C q) X (C a) (C b)
  simp only [← QAnalogue.map_qBinom C q n, alSalamChihara_C_X, dualAlSalamChihara_C_X] at h
  exact h

/-- Polynomial-ring $q$-binomial convolution identity for `bigQHermitePoly` and
`dualBigQHermitePoly` in $R[X]$. -/
theorem sum_C_qBinom_mul_bigQHermitePoly_mul_dual {R : Type*} [CommRing R] (n : ℕ)
    (q a : R) :
    ∑ j ∈ range (n + 1), C (QAnalogue.qBinom q n j) * bigQHermitePoly q a j *
      dualBigQHermitePoly q a (n - j) = if n = 0 then 1 else 0 := by
  simpa only [bigQHermitePoly_def, dualBigQHermitePoly_def, map_zero] using
    sum_C_qBinom_mul_alSalamChiharaPoly_mul_dual n q a 0

/-- Polynomial-ring $q$-binomial convolution identity for `continuousQHermitePoly` and
`dualContinuousQHermitePoly` in $R[X]$. -/
theorem sum_C_qBinom_mul_continuousQHermitePoly_mul_dual {R : Type*} [CommRing R] (n : ℕ)
    (q : R) :
    ∑ j ∈ range (n + 1), C (QAnalogue.qBinom q n j) * continuousQHermitePoly q j *
      dualContinuousQHermitePoly q (n - j) = if n = 0 then 1 else 0 := by
  simp only [continuousQHermitePoly_eq_alSalamChiharaPoly, dualContinuousQHermitePoly_def]
  exact sum_C_qBinom_mul_alSalamChiharaPoly_mul_dual n q 0 0

end GeneratingSeriesAndOrthogonality

end QCalculus
