module

public import PaperLib.Algebra.Vertex.Conformal
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# Zero Modes, Zhu's Torus Modes, and Weight-Two Quasi-Primary Closure

This module develops zero modes, Zhu's exponential-coordinate torus modes, and a universal
weight-$2$ quasi-primary self-product closure theorem on formal vertex algebras
(`TauCeti.FormalVertexAxioms`), extending `PaperLib.Algebra.Vertex.Conformal`:

1. **Logarithmic power series unit & torus mode coefficients
   (`PaperLib.Algebra.Vertex.PowerSeries.logOneAddDivX`,
   `PaperLib.Algebra.Vertex.PowerSeries.torusModeCoeff`)**: Over any $\mathbb{Q}$-algebra $R$,
   constructs the power series unit
   $L(u) = \log(1 + u) / u = \sum_{n \ge 0} \frac{(-1)^n}{n+1} u^n \in R[[u]]^\times$, proves the
   differential vanishing identity for $[u^p](L(u)^{-p-1} (1+u)^{-1})$ ($p \ge 1$), defines
   `torusModeCoeff R Δ m n` as the $u^n$-coefficient of $L(u)^m (1 + u)^{\Delta - 1}$, and computes
   low-order coefficients.
2. **Zero modes & torus translation
   (`PaperLib.Algebra.Vertex.FormalVertexAxioms.zeroMode`,
   `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusTranslation`)**: Over any commutative ring $R$,
   defines $o_\Delta(a) = a_{(\Delta - 1)} \in \mathrm{End}_R(V)$ for integer weight
   $\Delta \in \mathbb{Z}$ and $L[-1] = \kappa (T + L_0)$, proving $o_0(\lvert 0\rangle) =
   \mathrm{id}_V$, $o_2(\omega) = L_0$, $[L_0, o_\Delta(a)] = 0$, and
   $o_{\Delta+1}(\kappa T a) + o_\Delta(\kappa L_0 a) = 0$ when $L_0 a = \Delta a$.
3. **Zhu's torus modes (`PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff`,
   `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusVirasoroMode`)**: Over any $\mathbb{Q}$-algebra
   $R$ and unit scaling $\kappa \in R^\times$, uniformly defines $a[m] \in \mathrm{End}_R(V)$ for
   all $m \in \mathbb{Z}$ via pointwise finite truncation of
   $\kappa^{-m-1} \sum_{n \ge 0} c_{\Delta,m,n}\, a_{(m+n)}$, proves
   $\lvert 0\rangle[m] = \delta_{m,-1} \mathrm{id}_V$, computes $\omega[m]\omega$ and the shifted
   Virasoro relations for $v = \omega - \frac{c}{24}\lvert 0\rangle$, and derives
   $h[-1]h = h_{(-1)}h - \frac{k}{12}\lvert 0\rangle$ for weight-$1$ Heisenberg vectors with
   $h_{(1)}h = k\lvert 0\rangle$ (together with field-division specializations over
   characteristic-zero fields).
4. **Weight-2 quasi-primary closure & descendant identity**: Proves via $L_0$-eigenspace separation
   and the $[L_1, v_{(0)}] = 2 v_{(1)}$ commutator identity that any weight-$2$ quasi-primary state
   $v$ over a characteristic-zero field $K$ whose nonnegative self-products lie in
   $\mathrm{span}_K(\{\lvert 0\rangle\} \cup \{T^k v \mid k \in \mathbb{N}\})$ satisfies the
   universal two-parameter $(a, b)$ self-product relations $v_{(0)} v = a\, T v$,
   $v_{(1)} v = 2 a\, v$, $v_{(2)} v = 0$, $v_{(3)} v = b\lvert 0\rangle$, and $v_{(m)} v = 0$ for
   $m \ge 4$, together with the descendant identity $(T u)_{(2)}(T u) = -2 u_{(0)} u$.

## Main declarations

- `PaperLib.Algebra.Vertex.PowerSeries.logOneAddDivX`,
  `PaperLib.Algebra.Vertex.PowerSeries.logOneAddDivXUnit`,
  `PaperLib.Algebra.Vertex.PowerSeries.torusModeCoeff`.
- `PaperLib.Algebra.Vertex.FormalVertexAxioms.zeroMode`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.zeroMode_def`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.zeroMode_apply`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.zeroMode_vacuum`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.zeroMode_conformalVector`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusTranslation`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.zeroMode_torusTranslation_apply`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.map_zeroMode`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.map_zeroMode`.
- `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_vacuum`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_conformalVector_zero`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_conformalVector_one`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_conformalVector_two`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_conformalVector_three`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_conformalVector_ge_four`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_virasoroShifted`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_neg_one_apply_self_weight_one`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff_neg_one_apply_self_weight_one_field`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusVirasoroMode`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.map_torusNcoeff`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.map_torusNcoeff`.
- `PaperLib.Algebra.Vertex.FormalVertexAxioms.exists_ncoeff_apply_self_eq_of_isQuasiPrimary_two`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.ncoeff_two_translation_self`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.ncoeff_zero_eq_zero_of_ncoeff_two_translation_self`.

## References

- Y. Zhu, *Modular invariance of characters of vertex operator algebras*,
  J. Amer. Math. Soc. 9 (1996), 237–302, doi:10.1090/s0894-0347-96-00182-8.
- V. G. Kac, *Vertex Algebras for Beginners*, AMS University Lecture Series 10, 1998,
  doi:10.1090/ulect/010.
- C. Dong, H. Li, and G. Mason, *Twisted representations of vertex operator algebras*,
  Math. Ann. 310 (1998), 571–600, doi:10.1007/s002080050161.
- E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, AMS Mathematical Surveys
  and Monographs 88, 2004, doi:10.1090/surv/088.
- J. Lepowsky and H. Li, *Introduction to Vertex Operator Algebras and Their Representations*,
  Birkhäuser, 2004, doi:10.1007/978-0-8176-8186-9.
-/

public section

noncomputable section

open Finset TauCeti VertexOperator
open scoped VertexOperator

namespace PaperLib.Algebra.Vertex

/-! ### 1. Logarithmic power series unit and torus mode coefficients -/

namespace PowerSeries

open _root_.PowerSeries

section LogOneAddDivX

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal power series $\log(1 + X) / X = \sum_{n \ge 0} \frac{(-1)^n}{n + 1} X^n$ over a
$\mathbb{Q}$-algebra $R$. -/
def logOneAddDivX : R⟦X⟧ :=
  mk fun n ↦ algebraMap ℚ R ((-1 : ℚ) ^ n / (n + 1))

variable {R}

/-- The $n$-th coefficient of `logOneAddDivX R` is $(-1)^n / (n + 1)$. -/
@[simp]
theorem coeff_logOneAddDivX (n : ℕ) :
    coeff n (logOneAddDivX R) = algebraMap ℚ R ((-1 : ℚ) ^ n / (n + 1)) := by
  rw [logOneAddDivX, coeff_mk]

/-- The constant coefficient of `logOneAddDivX R` is $1$. -/
@[simp]
theorem constantCoeff_logOneAddDivX : constantCoeff (logOneAddDivX R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logOneAddDivX]
  simp

/-- Multiplying `logOneAddDivX R` by `X` recovers `_root_.PowerSeries.log R`. -/
theorem X_mul_logOneAddDivX : X * logOneAddDivX R = log R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_logOneAddDivX, coeff_log]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [pow_add]
    ring

/-- Since its constant coefficient is $1$, `logOneAddDivX R` is a unit in $R[[X]]$. -/
theorem isUnit_logOneAddDivX : IsUnit (logOneAddDivX R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

variable (R) in
/-- The formal power series unit $\log(1 + X) / X \in R[[X]]^\times$. -/
def logOneAddDivXUnit : (R⟦X⟧)ˣ where
  val := logOneAddDivX R
  inv := invOfUnit (logOneAddDivX R) 1
  val_inv := mul_invOfUnit (logOneAddDivX R) 1 (by simp)
  inv_val := invOfUnit_mul (logOneAddDivX R) 1 (by simp)

/-- Coercing `logOneAddDivXUnit R` to $R[[X]]$ recovers `logOneAddDivX R`. -/
@[simp]
theorem coe_logOneAddDivXUnit : (logOneAddDivXUnit R : R⟦X⟧) = logOneAddDivX R := by
  rfl

/-- Every integer power of `logOneAddDivXUnit R` has constant coefficient $1$. -/
@[simp]
theorem constantCoeff_logOneAddDivXUnit_zpow (m : ℤ) :
    constantCoeff ((logOneAddDivXUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 := by
  have hinv : constantCoeff (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 := by
    have h := congrArg (constantCoeff (R := R)) (logOneAddDivXUnit R).mul_inv
    rw [map_mul, map_one, coe_logOneAddDivXUnit, constantCoeff_logOneAddDivX, one_mul] at h
    exact h
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow,
      coe_logOneAddDivXUnit, constantCoeff_logOneAddDivX, one_pow]
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow, hinv, one_pow]

/-- The $0$-th coefficient of any integer power of `logOneAddDivXUnit R` is $1$. -/
@[simp]
theorem coeff_zero_logOneAddDivXUnit_zpow (m : ℤ) :
    coeff 0 ((logOneAddDivXUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_logOneAddDivXUnit_zpow]

private theorem derivative_log_eq_binomialSeries_neg_one :
    d⁄dX (log R) = binomialSeries R (-1 : ℤ) := by
  ext n
  rw [derivative_log, coeff_mk, binomialSeries_coeff, show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl,
    Ring.choose_neg, Nat.cast_one, add_sub_cancel_left, Ring.choose_natCast, Nat.choose_self]
  simp only [Nat.cast_one, smul_eq_mul, mul_one, Units.smul_def, Int.coe_negOnePow_natCast,
    zsmul_eq_mul]
  push_cast
  rfl

private theorem derivative_inv_logOneAddDivXUnit :
    d⁄dX (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
      -(d⁄dX (logOneAddDivX R) * (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) ^ 2) := by
  let uinv : R⟦X⟧ := ((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ)
  have hu : logOneAddDivX R * uinv = 1 := (logOneAddDivXUnit R).mul_inv
  have h0 : d⁄dX (logOneAddDivX R * uinv) = 0 := by rw [hu, derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
  have hmul := congrArg (uinv * ·) h0
  rw [mul_zero, mul_add, ← mul_assoc, mul_comm uinv (logOneAddDivX R), hu, one_mul,
    add_eq_zero_iff_eq_neg] at hmul
  rw [hmul, sq]
  ring

private theorem coeff_torusMode_vacuum_neg_aux (p : ℕ) (hp : 1 ≤ p) :
    coeff p ((((logOneAddDivXUnit R ^ (-(p : ℤ) - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) *
      binomialSeries R (-1 : ℤ)) = 0 := by
  let uinv : R⟦X⟧ := ((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ)
  have hu : (logOneAddDivX R) * uinv = 1 := (logOneAddDivXUnit R).mul_inv
  have hlog : logOneAddDivX R + X * d⁄dX (logOneAddDivX R) = binomialSeries R (-1 : ℤ) := by
    have hd := congrArg (fun f : R⟦X⟧ ↦ d⁄dX f) (X_mul_logOneAddDivX (R := R))
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
      derivative_log_eq_binomialSeries_neg_one, add_comm] at hd
    exact hd
  have hpow : d⁄dX (uinv ^ p) = (p : ℕ) • (uinv ^ (p - 1) * d⁄dX uinv) := by
    rw [derivative_pow, nsmul_eq_mul, mul_assoc]
  have hrel : (p : ℕ) • (uinv ^ (p + 1) * binomialSeries R (-1 : ℤ)) =
      (p : ℕ) • (uinv ^ p) - X * d⁄dX (uinv ^ p) := by
    rw [hpow, derivative_inv_logOneAddDivXUnit]
    have hp1 : p + 1 = (p - 1) + 2 := by omega
    calc
      (p : ℕ) • (uinv ^ (p + 1) * binomialSeries R (-1 : ℤ))
          = (p : ℕ) • (uinv ^ (p + 1) * (logOneAddDivX R + X * d⁄dX (logOneAddDivX R))) := by
              rw [hlog]
      _ = (p : ℕ) • (uinv ^ p * (uinv * logOneAddDivX R) +
            X * (d⁄dX (logOneAddDivX R) * uinv ^ (p + 1))) := by
            congr 1; rw [pow_succ]; ring
      _ = (p : ℕ) • (uinv ^ p + X * (d⁄dX (logOneAddDivX R) * uinv ^ (p - 1 + 2))) := by
            rw [mul_comm uinv (logOneAddDivX R), hu, mul_one, hp1]
      _ = (p : ℕ) • (uinv ^ p) -
            X * ((p : ℕ) • (uinv ^ (p - 1) * -(d⁄dX (logOneAddDivX R) * uinv ^ 2))) := by
            rw [smul_add, pow_add, mul_neg, smul_neg, mul_neg, sub_neg_eq_add]
            congr 1
            simp only [nsmul_eq_mul]
            ring
  have hcoeff := congrArg (coeff (R := R) p) hrel
  have hp_sub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  rw [map_nsmul, map_sub, map_nsmul, hp_sub, coeff_succ_X_mul, _root_.PowerSeries.coeff_derivative,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm _ (((p - 1 : ℕ) : R) + 1),
    sub_self] at hcoeff
  have hupow : ((logOneAddDivXUnit R ^ (-(p : ℤ) - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) = uinv ^ (p + 1) := by
    rw [show -(p : ℤ) - 1 = -((p + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val]
  rw [hupow]
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hp, ← map_natCast (algebraMap ℚ R)] at hcoeff
  have hmul := congrArg (algebraMap ℚ R (p : ℚ)⁻¹ * ·) hcoeff
  rwa [mul_zero, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)), map_one, one_mul] at hmul

variable (R) in
/-- The $n$-th coefficient of $(\log(1 + u) / u)^m (1 + u)^{\Delta - 1}$ in $R[[u]]$, used to
express Zhu's torus modes $a[m]$ uniformly for all $m \in \mathbb{Z}$. -/
def torusModeCoeff (Δ m : ℤ) (n : ℕ) : R :=
  coeff n
    (((logOneAddDivXUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) * binomialSeries R (Δ - 1))

variable (R) in
/-- Definitional formula for `PaperLib.Algebra.Vertex.PowerSeries.torusModeCoeff`. -/
theorem torusModeCoeff_def (Δ m : ℤ) (n : ℕ) :
    torusModeCoeff R Δ m n =
      coeff n (((logOneAddDivXUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) * binomialSeries R (Δ - 1)) := by
  rfl

/-- For every weight $\Delta \in \mathbb{Z}$ and mode $m \in \mathbb{Z}$, the $0$-th torus mode
coefficient is $1$. -/
@[simp]
theorem torusModeCoeff_zero (Δ m : ℤ) : torusModeCoeff R Δ m 0 = 1 := by
  rw [torusModeCoeff_def, coeff_zero_eq_constantCoeff, map_mul,
    constantCoeff_logOneAddDivXUnit_zpow, binomialSeries_constantCoeff, mul_one]

/-- At $m = 0$, `torusModeCoeff R Δ 0 n` reduces to the binomial coefficient
$\binom{\Delta - 1}{n}$. -/
@[simp]
theorem torusModeCoeff_zero_left (Δ : ℤ) (n : ℕ) :
    torusModeCoeff R Δ 0 n = Ring.choose (Δ - 1) n • (1 : R) := by
  rw [torusModeCoeff_def, zpow_zero, Units.val_one, one_mul, binomialSeries_coeff]

/-- Vacuum vanishing identity for `torusModeCoeff`: for every integer $p \ge 1$, the $p$-th
coefficient of $(\log(1 + u)/u)^{-p-1} (1 + u)^{-1}$ vanishes. -/
theorem torusModeCoeff_neg_succ_weight_zero (p : ℕ) (hp : 1 ≤ p) :
    torusModeCoeff R 0 (-(p : ℤ) - 1) p = 0 := by
  simpa [torusModeCoeff_def] using coeff_torusMode_vacuum_neg_aux (R := R) p hp

private theorem coeff_one_inv_logOneAddDivXUnit :
    coeff 1 (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = algebraMap ℚ R (2⁻¹ : ℚ) := by
  have h := congrArg (coeff (R := R) 1) (logOneAddDivXUnit R).mul_inv
  rw [coe_logOneAddDivXUnit, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    coeff i (logOneAddDivX R) * coeff j (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)),
    sum_range_succ, sum_range_one, coeff_one] at h
  simp only [Nat.sub_zero, Nat.sub_self, one_ne_zero, ↓reduceIte, coeff_logOneAddDivX,
    pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, zero_add, div_one, map_one, one_mul,
    show coeff 0 (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 by
      simpa using coeff_zero_logOneAddDivXUnit_zpow (R := R) (-1), mul_one] at h
  have h2 : algebraMap ℚ R ((-1 : ℚ) / (1 + 1)) = -(algebraMap ℚ R (2⁻¹ : ℚ)) := by
    rw [← map_neg]; congr 1; norm_num
  rw [h2] at h
  linear_combination h

private theorem coeff_two_inv_logOneAddDivXUnit :
    coeff 2 (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = algebraMap ℚ R (-12⁻¹ : ℚ) := by
  have h := congrArg (coeff (R := R) 2) (logOneAddDivXUnit R).mul_inv
  rw [coe_logOneAddDivXUnit, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    coeff i (logOneAddDivX R) * coeff j (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)),
    sum_range_succ, sum_range_succ, sum_range_one, coeff_one] at h
  simp only [Nat.sub_zero, Nat.sub_one, Nat.sub_self, Nat.pred_succ, OfNat.ofNat_ne_zero,
    ↓reduceIte, coeff_logOneAddDivX, pow_zero, pow_one, pow_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_add, div_one, map_one, one_mul,
    show coeff 0 (((logOneAddDivXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 by
      simpa using coeff_zero_logOneAddDivXUnit_zpow (R := R) (-1), mul_one] at h
  rw [coeff_one_inv_logOneAddDivXUnit] at h
  have hrat : algebraMap ℚ R ((-1 : ℚ) / (1 + 1)) * algebraMap ℚ R (2⁻¹ : ℚ) +
      algebraMap ℚ R ((-1 : ℚ) * (-1) / (2 + 1)) = algebraMap ℚ R (12⁻¹ : ℚ) := by
    rw [← map_mul, ← map_add]; congr 1; norm_num
  rw [add_assoc, hrat] at h
  rw [map_neg]
  linear_combination h

omit [Algebra ℚ R] in
private theorem coeff_binomialSeries_one (n : ℕ) :
    coeff n (binomialSeries R (1 : ℤ)) = if n = 0 ∨ n = 1 then 1 else 0 := by
  rw [binomialSeries_coeff]
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr (by omega), show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

/-- At weight $\Delta = 2$ and $m = 0$, `torusModeCoeff R 2 0 1 = 1` and
`torusModeCoeff R 2 0 n = 0` for $n \ge 2$. -/
theorem torusModeCoeff_weight_two_zero (n : ℕ) :
    torusModeCoeff R 2 0 n = if n = 0 ∨ n = 1 then 1 else 0 := by
  rw [torusModeCoeff_zero_left, show (2 : ℤ) - 1 = 1 by rfl, ← binomialSeries_coeff (R := ℤ),
    coeff_binomialSeries_one]

/-- Low-order coefficients at $\Delta = 2$ and $m = 1$: `c_{2,1,1} = 1/2`. -/
theorem torusModeCoeff_weight_two_one_one :
    torusModeCoeff R 2 1 1 = algebraMap ℚ R (2⁻¹ : ℚ) := by
  rw [torusModeCoeff_def, zpow_one, coe_logOneAddDivXUnit, show (2 : ℤ) - 1 = 1 by rfl,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      coeff i (logOneAddDivX R) * coeff j (binomialSeries R (1 : ℤ))),
    sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, coeff_logOneAddDivX, coeff_binomialSeries_one,
    or_true, true_or, ↓reduceIte, mul_one, ← map_add]
  congr 1
  norm_num

/-- At $\Delta = 2$ and $m = 1$, the second coefficient is $-1/6$. -/
theorem torusModeCoeff_weight_two_one_two :
    torusModeCoeff R 2 1 2 = algebraMap ℚ R (-6⁻¹ : ℚ) := by
  rw [torusModeCoeff_def, zpow_one, coe_logOneAddDivXUnit, show (2 : ℤ) - 1 = 1 by rfl,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      coeff i (logOneAddDivX R) * coeff j (binomialSeries R (1 : ℤ))),
    sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_one, Nat.sub_self, Nat.pred_succ, coeff_logOneAddDivX,
    coeff_binomialSeries_one]
  norm_num
  rw [← map_neg, ← map_neg, ← map_add]
  congr 1
  norm_num

/-- At $\Delta = 2$ and $m = 2$, the first coefficient vanishes (`torusModeCoeff R 2 2 1 = 0`). -/
theorem torusModeCoeff_weight_two_two_one : torusModeCoeff R 2 2 1 = 0 := by
  rw [torusModeCoeff_def, show (2 : ℤ) - 1 = 1 by rfl, show (2 : ℤ) = (2 : ℕ) by rfl,
    zpow_natCast, Units.val_pow_eq_pow_val, coe_logOneAddDivXUnit, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      coeff i (logOneAddDivX R * logOneAddDivX R) * coeff j (binomialSeries R (1 : ℤ))),
    sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, coeff_binomialSeries_one, or_true, true_or, ↓reduceIte,
    mul_one]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      coeff i (logOneAddDivX R) * coeff j (logOneAddDivX R)) 0,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      coeff i (logOneAddDivX R) * coeff j (logOneAddDivX R)) 1,
    sum_range_one]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    coeff_logOneAddDivX]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
  convert map_zero (algebraMap ℚ R)
  norm_num

/-- At $\Delta = 1$ and $m = -1$, the first coefficient is $1/2$. -/
theorem torusModeCoeff_weight_one_neg_one_one :
    torusModeCoeff R 1 (-1) 1 = algebraMap ℚ R (2⁻¹ : ℚ) := by
  rw [torusModeCoeff_def, show (1 : ℤ) - 1 = 0 by rfl, binomialSeries_zero, mul_one,
    zpow_neg_one, coeff_one_inv_logOneAddDivXUnit]

/-- At $\Delta = 1$ and $m = -1$, the second coefficient is $-1/12$. -/
theorem torusModeCoeff_weight_one_neg_one_two :
    torusModeCoeff R 1 (-1) 2 = algebraMap ℚ R (-12⁻¹ : ℚ) := by
  rw [torusModeCoeff_def, show (1 : ℤ) - 1 = 0 by rfl, binomialSeries_zero, mul_one,
    zpow_neg_one, coeff_two_inv_logOneAddDivXUnit]

end LogOneAddDivX

end PowerSeries

/-! ### 2. Zero modes and torus translation -/

namespace FormalVertexAxioms

open TauCeti.FormalVertexAxioms

section ZeroMode

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The **zero mode** $o_\Delta(a) = a_{(\Delta - 1)} \in \mathrm{End}_R(V)$ of a state $a \in V$
of integer conformal weight $\Delta \in \mathbb{Z}$. -/
def zeroMode (A : FormalVertexAxioms R V) (Δ : ℤ) (a : V) : Module.End R V :=
  (A.field a)[[Δ - 1]]

/-- Definitional formula for `PaperLib.Algebra.Vertex.FormalVertexAxioms.zeroMode`. -/
lemma zeroMode_def (A : FormalVertexAxioms R V) (Δ : ℤ) (a : V) :
    zeroMode A Δ a = (A.field a)[[Δ - 1]] := by
  rfl

/-- Evaluation of the zero mode `zeroMode A Δ a` on a state $v \in V$. -/
@[grind =]
theorem zeroMode_apply (A : FormalVertexAxioms R V) (Δ : ℤ) (a v : V) :
    zeroMode A Δ a v = ((A.field a)[[Δ - 1]]) v := by
  rfl

/-- The zero mode of $0$ vanishes. -/
@[simp, grind =]
theorem zeroMode_zero (A : FormalVertexAxioms R V) (Δ : ℤ) : zeroMode A Δ 0 = 0 := by
  simp [zeroMode_def]

/-- The zero mode is additive in the state $a$. -/
@[simp, grind =]
theorem zeroMode_add (A : FormalVertexAxioms R V) (Δ : ℤ) (a b : V) :
    zeroMode A Δ (a + b) = zeroMode A Δ a + zeroMode A Δ b := by
  simp [zeroMode_def]

/-- The zero mode respects negation in the state $a$. -/
@[simp, grind =]
theorem zeroMode_neg (A : FormalVertexAxioms R V) (Δ : ℤ) (a : V) :
    zeroMode A Δ (-a) = -zeroMode A Δ a := by
  simp [zeroMode_def]

/-- The zero mode respects subtraction in the state $a$. -/
@[simp, grind =]
theorem zeroMode_sub (A : FormalVertexAxioms R V) (Δ : ℤ) (a b : V) :
    zeroMode A Δ (a - b) = zeroMode A Δ a - zeroMode A Δ b := by
  simp [zeroMode_def]

/-- The zero mode is $R$-linear in the state $a$. -/
@[simp, grind =]
theorem zeroMode_smul (A : FormalVertexAxioms R V) (Δ : ℤ) (r : R) (a : V) :
    zeroMode A Δ (r • a) = r • zeroMode A Δ a := by
  simp [zeroMode_def]

/-- The weight-$0$ zero mode of the vacuum vector $\lvert 0\rangle$ is the identity endomorphism. -/
@[simp, grind =]
theorem zeroMode_vacuum (A : FormalVertexAxioms R V) :
    zeroMode A 0 A.vacuum = 1 := by
  simp [zeroMode_def]

/-- For every nonzero integer weight $\Delta \ne 0$, the zero mode of $\lvert 0\rangle$ vanishes. -/
theorem zeroMode_vacuum_of_ne (A : FormalVertexAxioms R V) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    zeroMode A Δ A.vacuum = 0 := by
  rw [zeroMode_def, A.ncoeff_field_vacuum_of_ne (by omega)]

/-- At weight $2$, the zero mode of any state $\omega$ coincides with $L_0 = \omega_{(1)}$. -/
theorem zeroMode_conformalVector (A : FormalVertexAxioms R V) (ω : V) :
    zeroMode A 2 ω = A.virasoroMode ω 0 := by
  simp [zeroMode_def, virasoroMode_def]

/-- Action of the weight-$(\Delta + 1)$ zero mode on a translated state $T a$:
$o_{\Delta + 1}(T a) = -\Delta\, o_\Delta(a)$. -/
theorem zeroMode_translation (A : FormalVertexAxioms R V) (Δ : ℤ) (a : V) :
    zeroMode A (Δ + 1) (A.translation a) = (-Δ) • zeroMode A Δ a := by
  rw [zeroMode_def, add_sub_cancel_right, A.ncoeff_field_translation, zeroMode_def]

/-- Exact cancellation $o_{\Delta + 1}(T a) + o_\Delta(\Delta a) = 0$ for any $a \in V$ and
$\Delta \in \mathbb{Z}$. -/
theorem zeroMode_translation_add_smul (A : FormalVertexAxioms R V) (Δ : ℤ) (a : V) :
    zeroMode A (Δ + 1) (A.translation a) + zeroMode A Δ ((Δ : R) • a) = 0 := by
  rw [zeroMode_translation, zeroMode_smul, Int.cast_smul_eq_zsmul R Δ, neg_smul, neg_add_cancel]

/-- The **torus translation operator** $L[-1] = \kappa (T + L_0) \in \mathrm{End}_R(V)$ for
scaling parameter $\kappa \in R$ and state $\omega \in V$. -/
def torusTranslation (A : FormalVertexAxioms R V) (κ : R) (ω : V) : Module.End R V :=
  κ • (A.translation + A.virasoroMode ω 0)

/-- Definitional formula for `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusTranslation`. -/
lemma torusTranslation_def (A : FormalVertexAxioms R V) (κ : R) (ω : V) :
    torusTranslation A κ ω = κ • (A.translation + A.virasoroMode ω 0) := by
  rfl

/-- Evaluation of `torusTranslation A κ ω` on a state $v \in V$. -/
@[grind =]
theorem torusTranslation_apply (A : FormalVertexAxioms R V) (κ : R) (ω v : V) :
    torusTranslation A κ ω v = κ • (A.translation v + A.virasoroMode ω 0 v) := by
  rfl

/-- The torus translation operator annihilates the vacuum vector $\lvert 0\rangle$. -/
@[simp]
theorem torusTranslation_vacuum (A : FormalVertexAxioms R V) (κ : R) (ω : V) :
    torusTranslation A κ ω A.vacuum = 0 := by
  simp [torusTranslation_def]

/-- When $a$ has conformal weight $\Delta$, $L[-1] a = \kappa (T a + \Delta a)$. -/
theorem torusTranslation_apply_of_hasConformalWeight (A : FormalVertexAxioms R V) (κ : R)
    {ω a : V} {Δ : R} (ha : A.HasConformalWeight ω a Δ) :
    torusTranslation A κ ω a = κ • (A.translation a + Δ • a) := by
  rw [torusTranslation_apply, hasConformalWeight_iff.mp ha]

/-- Zero-mode annihilation of $T a + L_0 a$: if $L_0 a = \Delta a$ for $\Delta \in \mathbb{Z}$,
then $o_{\Delta + 1}(T a) + o_\Delta(L_0 a) = 0$. -/
theorem zeroMode_translation_add_virasoroMode_zero (A : FormalVertexAxioms R V)
    {ω a : V} {Δ : ℤ} (ha : A.HasConformalWeight ω a (Δ : R)) :
    zeroMode A (Δ + 1) (A.translation a) + zeroMode A Δ (A.virasoroMode ω 0 a) = 0 := by
  rw [hasConformalWeight_iff.mp ha, zeroMode_translation_add_smul A Δ a]

/-- **Vanishing of $o(L[-1] a)$**: if $a \in V$ has integer conformal weight $\Delta$ with respect
to $\omega$, then splitting $L[-1] a = \kappa T a + \kappa L_0 a$ into its weight-$(\Delta + 1)$
and weight-$\Delta$ components yields $o_{\Delta + 1}(\kappa T a) + o_\Delta(\kappa L_0 a) = 0$. -/
theorem zeroMode_torusTranslation_apply (A : FormalVertexAxioms R V) (κ : R)
    {ω a : V} {Δ : ℤ} (ha : A.HasConformalWeight ω a (Δ : R)) :
    zeroMode A (Δ + 1) (κ • A.translation a) + zeroMode A Δ (κ • A.virasoroMode ω 0 a) = 0 := by
  rw [zeroMode_smul, zeroMode_smul, ← smul_add,
    zeroMode_translation_add_virasoroMode_zero A ha, smul_zero]

/-- Over a $\mathbb{Q}$-algebra $R$, if $\omega$ is a conformal vector and $a$ has integer
conformal weight $\Delta$, then $L_0$ commutes with the zero mode $o_\Delta(a)$. -/
theorem HasConformalWeight.commute_virasoroMode_zero_zeroMode [Algebra ℚ R]
    {A : FormalVertexAxioms R V} {ω a : V} {c : R} {Δ : ℤ} (hω : A.IsConformalVector ω c)
    (ha : A.HasConformalWeight ω a (Δ : R)) :
    Commute (A.virasoroMode ω 0) (zeroMode A Δ a) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, zeroMode_def,
    ha.lie_virasoroMode_zero_ncoeff hω (Δ - 1)]
  simp

end ZeroMode

/-! ### 3. Zhu's torus modes and shifted Virasoro relations -/

section TorusModes

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

private theorem finite_support_torusNcoeff (A : FormalVertexAxioms R V) (Δ m : ℤ) (a v : V) :
    (Function.support fun n : ℕ ↦
      PowerSeries.torusModeCoeff R Δ m n • ((A.field a)[[m + n]]) v).Finite := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero v
  refine (finite_toSet (range (N + m.natAbs))).subset fun n hn ↦ ?_
  rw [mem_coe, mem_range]; by_contra! hge
  exact hn (by dsimp only; rw [hN _ (by omega), smul_zero])

/-- **Zhu's torus mode** $a[m] \in \mathrm{End}_R(V)$ of a state $a \in V$ of integer conformal
weight $\Delta \in \mathbb{Z}$ with unit scaling parameter $\kappa \in R^\times$, defined over any
$\mathbb{Q}$-algebra $R$ for all $m \in \mathbb{Z}$ from
$Y[a, z] = Y(\mathrm{e}^{\kappa z L_0} a, \mathrm{e}^{\kappa z} - 1) = \sum_{m \in \mathbb{Z}}
a[m] z^{-m-1}$ via pointwise finite truncation of
$\kappa^{-m-1} \sum_{n \ge 0} c_{\Delta,m,n}\, a_{(m+n)}$. -/
def torusNcoeff (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a : V) (m : ℤ) :
    Module.End R V where
  toFun v := ((κ ^ (-m - 1) : Rˣ) : R) • ∑ᶠ n : ℕ,
    PowerSeries.torusModeCoeff R Δ m n • ((A.field a)[[m + n]]) v
  map_add' v w := by
    simp only [map_add]
    have hfun : (fun n : ℕ ↦ PowerSeries.torusModeCoeff R Δ m n •
        (((A.field a)[[m + n]]) v + ((A.field a)[[m + n]]) w)) =
        (fun n : ℕ ↦ PowerSeries.torusModeCoeff R Δ m n • ((A.field a)[[m + n]]) v +
          PowerSeries.torusModeCoeff R Δ m n • ((A.field a)[[m + n]]) w) :=
      funext fun n ↦ smul_add _ _ _
    rw [hfun, finsum_add_distrib (finite_support_torusNcoeff A Δ m a v)
      (finite_support_torusNcoeff A Δ m a w), smul_add]
  map_smul' r v := by
    simp only [map_smul, RingHom.id_apply]
    have hfun : (fun n : ℕ ↦ PowerSeries.torusModeCoeff R Δ m n •
        (r • ((A.field a)[[m + n]]) v)) =
        (fun n : ℕ ↦ r • (PowerSeries.torusModeCoeff R Δ m n • ((A.field a)[[m + n]]) v)) :=
      funext fun n ↦ smul_comm _ r _
    rw [hfun, ← smul_finsum' r (finite_support_torusNcoeff A Δ m a v), smul_comm]

/-- Definitional formula for `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusNcoeff`. -/
lemma torusNcoeff_def (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a : V) (m : ℤ) (v : V) :
    torusNcoeff A κ Δ a m v =
      ((κ ^ (-m - 1) : Rˣ) : R) • ∑ᶠ n : ℕ,
        PowerSeries.torusModeCoeff R Δ m n • ((A.field a)[[m + n]]) v := by
  rfl

/-- Evaluation of Zhu's torus mode `torusNcoeff A κ Δ a m` on a vector $v \in V$. -/
@[grind =]
theorem torusNcoeff_apply (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a : V) (m : ℤ) (v : V) :
    torusNcoeff A κ Δ a m v =
      ((κ ^ (-m - 1) : Rˣ) : R) • ∑ᶠ n : ℕ,
        PowerSeries.torusModeCoeff R Δ m n • ((A.field a)[[m + n]]) v := by
  rfl

/-- Finite-cutoff evaluation of `torusNcoeff A κ Δ a m v` whenever $a_{(m+n)} v = 0$ for all
$n \ge M$. -/
theorem torusNcoeff_eq_sum (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a : V) (m : ℤ) (v : V)
    {M : ℕ} (hM : ∀ n : ℕ, M ≤ n → ((A.field a)[[m + n]]) v = 0) :
    torusNcoeff A κ Δ a m v =
      ((κ ^ (-m - 1) : Rˣ) : R) • ∑ n ∈ range M,
        PowerSeries.torusModeCoeff R Δ m n • ((A.field a)[[m + n]]) v := by
  rw [torusNcoeff_apply, finsum_eq_sum_of_support_subset _ (s := range M)]
  intro n hn
  rw [mem_coe, mem_range]; by_contra! hge
  exact hn (by dsimp only; rw [hM n hge, smul_zero])

/-- Zhu's torus mode of $0$ vanishes. -/
@[simp, grind =]
theorem torusNcoeff_zero_left (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (m : ℤ) :
    torusNcoeff A κ Δ 0 m = 0 := by
  ext v
  simp [torusNcoeff_apply]

/-- Zhu's torus mode is additive in the state $a$. -/
@[simp, grind =]
theorem torusNcoeff_add_left (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a b : V) (m : ℤ) :
    torusNcoeff A κ Δ (a + b) m = torusNcoeff A κ Δ a m + torusNcoeff A κ Δ b m := by
  ext v
  obtain ⟨N₁, hN₁⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨N₂, hN₂⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero v
  let M := max N₁ N₂ + m.natAbs
  have h1 : ∀ n : ℕ, M ≤ n → ((A.field a)[[m + n]]) v = 0 := fun n hn ↦
    hN₁ _ (by have := le_max_left N₁ N₂; dsimp only [M] at hn; omega)
  have h2 : ∀ n : ℕ, M ≤ n → ((A.field b)[[m + n]]) v = 0 := fun n hn ↦
    hN₂ _ (by have := le_max_right N₁ N₂; dsimp only [M] at hn; omega)
  rw [LinearMap.add_apply,
    torusNcoeff_eq_sum A κ Δ (a + b) m v (M := M) (fun n hn ↦ by
      simp only [map_add, Pi.add_apply, LinearMap.add_apply, h1 n hn, h2 n hn, add_zero]),
    torusNcoeff_eq_sum A κ Δ a m v (M := M) h1,
    torusNcoeff_eq_sum A κ Δ b m v (M := M) h2,
    ← smul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [map_add, Pi.add_apply, LinearMap.add_apply, smul_add]

/-- Zhu's torus mode respects negation in the state $a$. -/
@[simp, grind =]
theorem torusNcoeff_neg_left (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a : V) (m : ℤ) :
    torusNcoeff A κ Δ (-a) m = -torusNcoeff A κ Δ a m := by
  ext v
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero v
  let M := N + m.natAbs
  have h1 : ∀ n : ℕ, M ≤ n → ((A.field a)[[m + n]]) v = 0 := fun n hn ↦
    hN _ (by dsimp only [M] at hn; omega)
  rw [LinearMap.neg_apply,
    torusNcoeff_eq_sum A κ Δ (-a) m v (M := M) (fun n hn ↦ by simp [h1 n hn]),
    torusNcoeff_eq_sum A κ Δ a m v (M := M) h1,
    ← smul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  simp

/-- Zhu's torus mode respects subtraction in the state $a$. -/
@[simp, grind =]
theorem torusNcoeff_sub_left (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a b : V) (m : ℤ) :
    torusNcoeff A κ Δ (a - b) m = torusNcoeff A κ Δ a m - torusNcoeff A κ Δ b m := by
  rw [sub_eq_add_neg, torusNcoeff_add_left, torusNcoeff_neg_left, ← sub_eq_add_neg]

/-- Zhu's torus mode is $R$-linear in the state $a$. -/
@[simp, grind =]
theorem torusNcoeff_smul_left (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (r : R) (a : V)
    (m : ℤ) : torusNcoeff A κ Δ (r • a) m = r • torusNcoeff A κ Δ a m := by
  ext v
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero v
  let M := N + m.natAbs
  have h1 : ∀ n : ℕ, M ≤ n → ((A.field a)[[m + n]]) v = 0 := fun n hn ↦
    hN _ (by dsimp only [M] at hn; omega)
  rw [LinearMap.smul_apply,
    torusNcoeff_eq_sum A κ Δ (r • a) m v (M := M) (fun n hn ↦ by simp [h1 n hn]),
    torusNcoeff_eq_sum A κ Δ a m v (M := M) h1]
  simp_rw [map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_comm _ r]
  rw [← smul_sum, smul_comm]

/-- Every nonnegative torus mode $a[m]$ ($m \ge 0$) annihilates the vacuum vector
$\lvert 0\rangle$. -/
@[simp, grind =]
theorem torusNcoeff_apply_vacuum_of_nonneg (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a : V)
    {m : ℤ} (hm : 0 ≤ m) : torusNcoeff A κ Δ a m A.vacuum = 0 := by
  rw [torusNcoeff_eq_sum A κ Δ a m A.vacuum (M := 0) (fun n _ ↦
    A.ncoeff_field_apply_vacuum_of_nonneg a (m + n) (by omega))]
  simp

/-- The $(-1)$-torus mode of $a$ applied to the vacuum vector recovers $a$:
$a[-1]\lvert 0\rangle = a$. -/
@[simp, grind =]
theorem torusNcoeff_neg_one_apply_vacuum (A : FormalVertexAxioms R V) (κ : Rˣ) (Δ : ℤ) (a : V) :
    torusNcoeff A κ Δ a (-1) A.vacuum = a := by
  rw [torusNcoeff_eq_sum A κ Δ a (-1) A.vacuum (M := 1) (fun n hn ↦
    A.ncoeff_field_apply_vacuum_of_nonneg a (-1 + n) (by omega))]
  simp

/-- If $a_{(k)} b = 0$ for all $k \ge m$, then $a[m] b = 0$. -/
theorem torusNcoeff_apply_eq_zero_of_forall_ncoeff_apply_eq_zero (A : FormalVertexAxioms R V)
    (κ : Rˣ) (Δ : ℤ) {a b : V} {m : ℤ} (h : ∀ k : ℤ, m ≤ k → ((A.field a)[[k]]) b = 0) :
    torusNcoeff A κ Δ a m b = 0 := by
  rw [torusNcoeff_eq_sum A κ Δ a m b (M := 0) (fun n _ ↦ h _ (by omega))]
  simp

/-- **Torus mode of the vacuum**: $\lvert 0\rangle[m] = \delta_{m,-1}\,\mathrm{id}_V$ for all
$m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem torusNcoeff_vacuum (A : FormalVertexAxioms R V) (κ : Rˣ) (m : ℤ) :
    torusNcoeff A κ 0 A.vacuum m = if m = -1 then 1 else 0 := by
  ext v
  split_ifs with hm
  · subst hm
    rw [torusNcoeff_eq_sum A κ 0 A.vacuum (-1) v (M := 1) (fun n hn ↦ by
      rw [A.ncoeff_field_vacuum_of_ne (by omega), LinearMap.zero_apply])]
    simp
  · rw [LinearMap.zero_apply]
    rcases lt_or_gt_of_ne hm with hm | hm
    · let p : ℕ := (-m - 1).toNat
      have hp : 1 ≤ p := by omega
      have hm_eq : m = -(p : ℤ) - 1 := by omega
      rw [torusNcoeff_eq_sum A κ 0 A.vacuum m v (M := p + 1) (fun n hn ↦ by
        rw [A.ncoeff_field_vacuum_of_ne (by omega), LinearMap.zero_apply])]
      rw [sum_eq_single p (fun n _ hn ↦ by
        rw [A.ncoeff_field_vacuum_of_ne (by omega), LinearMap.zero_apply, smul_zero])
        (fun hmem ↦ absurd (mem_range.mpr (Nat.lt_succ_self p)) hmem)]
      rw [hm_eq, PowerSeries.torusModeCoeff_neg_succ_weight_zero p hp, zero_smul, smul_zero]
    · rw [torusNcoeff_eq_sum A κ 0 A.vacuum m v (M := 0) (fun n _ ↦ by
        rw [A.ncoeff_field_vacuum_of_ne (by omega), LinearMap.zero_apply])]
      simp

/-- At weight $2$ and $m = 0$, $a[0] = \kappa^{-1} (a_{(0)} + a_{(1)})$ for any $a \in V$. -/
theorem torusNcoeff_zero_weight_two (A : FormalVertexAxioms R V) (κ : Rˣ) (a : V) :
    torusNcoeff A κ 2 a 0 = ((κ⁻¹ : Rˣ) : R) • ((A.field a)[[0]] + (A.field a)[[1]]) := by
  ext v
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero v
  let M := 2 + N
  have h1 : ∀ n : ℕ, M ≤ n → ((A.field a)[[0 + n]]) v = 0 := fun n hn ↦
    hN _ (by dsimp only [M] at hn; omega)
  rw [torusNcoeff_eq_sum A κ 2 a 0 v (M := M) h1, sum_range_add, sum_range_succ, sum_range_one]
  have htail : ∑ n ∈ range N,
      PowerSeries.torusModeCoeff R 2 0 (2 + n) • ((A.field a)[[0 + ↑(2 + n)]]) v = 0 :=
    sum_eq_zero fun n _ ↦ by
      rw [PowerSeries.torusModeCoeff_weight_two_zero, ite_eq_right_iff.mpr (by omega), zero_smul]
  rw [htail, add_zero, PowerSeries.torusModeCoeff_zero, PowerSeries.torusModeCoeff_weight_two_zero,
    ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr rfl)).elim), one_smul, one_smul, zero_add,
    Nat.cast_zero, Nat.cast_one, zero_add, show (-0 - 1 : ℤ) = -1 by rfl, zpow_neg_one,
    LinearMap.smul_apply, LinearMap.add_apply]

/-- For a conformal vector $\omega$ and unit scaling $\kappa \in R^\times$,
$\omega[0] = \kappa^{-2} L[-1]$. -/
theorem torusNcoeff_conformalVector_zero {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) :
    torusNcoeff A κ 2 ω 0 = (((κ ^ 2)⁻¹ : Rˣ) : R) • torusTranslation A (κ : R) ω := by
  rw [torusNcoeff_zero_weight_two A κ ω, hω.ncoeff_zero_eq_translation,
    show (1 : ℤ) = 0 + 1 by rfl, ← virasoroMode_def, torusTranslation_def, smul_smul]
  congr 1
  rw [sq, mul_inv, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

/-- For a conformal vector $\omega$ of central charge $c$ and any $\kappa \in R^\times$,
$\omega[1] \omega = \kappa^{-2} (2\omega - \frac{c}{12}\lvert 0\rangle)$. -/
theorem torusNcoeff_conformalVector_one {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) :
    torusNcoeff A κ 2 ω 1 ω =
      (((κ ^ 2)⁻¹ : Rˣ) : R) • ((2 : R) • ω - (algebraMap ℚ R (12⁻¹ : ℚ) * c) • A.vacuum) := by
  rw [torusNcoeff_eq_sum A κ 2 ω 1 ω (M := 3) (fun n hn ↦
    hω.ncoeff_apply_self_eq_zero_of_ge_four (by omega))]
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero,
    show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) + 2 = 3 by rfl,
    PowerSeries.torusModeCoeff_zero,
    PowerSeries.torusModeCoeff_weight_two_one_one,
    PowerSeries.torusModeCoeff_weight_two_one_two,
    hω.ncoeff_one_apply_self, hω.ncoeff_two_apply_self, hω.ncoeff_three_apply_self,
    smul_zero, add_zero, show (-1 - 1 : ℤ) = -2 by rfl, zpow_neg, zpow_ofNat, smul_smul]
  have hsc : algebraMap ℚ R (-6⁻¹ : ℚ) * (algebraMap ℚ R (2⁻¹ : ℚ) * c) =
      -(algebraMap ℚ R (12⁻¹ : ℚ) * c) := by
    rw [← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
    congr 2
    norm_num
  rw [hsc, neg_smul, ← sub_eq_add_neg, one_mul]

/-- For a conformal vector $\omega$, $\omega[2]\omega = 0$. -/
theorem torusNcoeff_conformalVector_two {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) :
    torusNcoeff A κ 2 ω 2 ω = 0 := by
  rw [torusNcoeff_eq_sum A κ 2 ω 2 ω (M := 2) (fun n hn ↦
    hω.ncoeff_apply_self_eq_zero_of_ge_four (by omega))]
  rw [sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, show (2 : ℤ) + 1 = 3 by rfl,
    PowerSeries.torusModeCoeff_zero, PowerSeries.torusModeCoeff_weight_two_two_one,
    zero_smul, hω.ncoeff_two_apply_self, smul_zero]

/-- For a conformal vector $\omega$ of central charge $c$ and $\kappa \in R^\times$,
$\omega[3]\omega = \frac{c}{2\kappa^4} \lvert 0\rangle$. -/
theorem torusNcoeff_conformalVector_three {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) :
    torusNcoeff A κ 2 ω 3 ω =
      (algebraMap ℚ R (2⁻¹ : ℚ) * c * (((κ ^ 4)⁻¹ : Rˣ) : R)) • A.vacuum := by
  rw [torusNcoeff_eq_sum A κ 2 ω 3 ω (M := 1) (fun n hn ↦
    hω.ncoeff_apply_self_eq_zero_of_ge_four (by omega))]
  rw [sum_range_one]
  simp only [Nat.cast_zero, add_zero, PowerSeries.torusModeCoeff_zero,
    hω.ncoeff_three_apply_self, show (-3 - 1 : ℤ) = -4 by rfl, zpow_neg, zpow_ofNat, smul_smul]
  congr 1
  ring

/-- For a conformal vector $\omega$ and every integer $m \ge 4$, $\omega[m]\omega = 0$. -/
theorem torusNcoeff_conformalVector_ge_four {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) {m : ℤ} (hm : 4 ≤ m) :
    torusNcoeff A κ 2 ω m ω = 0 :=
  torusNcoeff_apply_eq_zero_of_forall_ncoeff_apply_eq_zero A κ 2 fun k hk ↦
    hω.ncoeff_apply_self_eq_zero_of_ge_four (by omega)

/-- The **torus Virasoro mode**
$L[n] = \kappa^2 (\omega[n + 1] - \frac{c}{24} \lvert 0\rangle[n + 1]) \in \mathrm{End}_R(V)$
associated with a conformal vector $\omega$ of central charge $c$ and unit scaling
$\kappa \in R^\times$. -/
def torusVirasoroMode (A : FormalVertexAxioms R V) (κ : Rˣ) (ω : V) (c : R) (n : ℤ) :
    Module.End R V :=
  ((κ : R) ^ 2) •
    (torusNcoeff A κ 2 ω (n + 1) -
      (algebraMap ℚ R (24⁻¹ : ℚ) * c) • torusNcoeff A κ 0 A.vacuum (n + 1))

/-- Definitional formula for `PaperLib.Algebra.Vertex.FormalVertexAxioms.torusVirasoroMode`. -/
lemma torusVirasoroMode_def (A : FormalVertexAxioms R V) (κ : Rˣ) (ω : V) (c : R) (n : ℤ) :
    torusVirasoroMode A κ ω c n =
      ((κ : R) ^ 2) •
        (torusNcoeff A κ 2 ω (n + 1) -
          (algebraMap ℚ R (24⁻¹ : ℚ) * c) • torusNcoeff A κ 0 A.vacuum (n + 1)) := by
  rfl

/-- Evaluation of `torusVirasoroMode A κ ω c n` on a vector $x \in V$. -/
@[simp, grind =]
theorem torusVirasoroMode_apply (A : FormalVertexAxioms R V) (κ : Rˣ) (ω : V) (c : R) (n : ℤ)
    (x : V) :
    torusVirasoroMode A κ ω c n x =
      ((κ : R) ^ 2) •
        (torusNcoeff A κ 2 ω (n + 1) x -
          (algebraMap ℚ R (24⁻¹ : ℚ) * c) • torusNcoeff A κ 0 A.vacuum (n + 1) x) := by
  rfl

/-- The $(-1)$-st torus Virasoro mode $L[-1]$ coincides with `torusTranslation A (κ : R) ω`
when $\omega$ is a conformal vector. -/
theorem torusVirasoroMode_neg_one {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) :
    torusVirasoroMode A κ ω c (-1) = torusTranslation A (κ : R) ω := by
  rw [torusVirasoroMode_def, neg_add_cancel, torusNcoeff_vacuum, ite_eq_right_iff.mpr (by omega),
    smul_zero, sub_zero, torusNcoeff_conformalVector_zero hω κ, smul_smul,
    ← Units.val_pow_eq_pow_val, Units.mul_inv, one_smul]

/-- Creation identity in torus Virasoro indexing:
$L[-2]\lvert 0\rangle = \kappa^2 (\omega - \frac{c}{24}\lvert 0\rangle)$. -/
theorem torusVirasoroMode_neg_two_apply_vacuum (A : FormalVertexAxioms R V) (κ : Rˣ) (ω : V)
    (c : R) :
    torusVirasoroMode A κ ω c (-2) A.vacuum =
      ((κ : R) ^ 2) • (ω - (algebraMap ℚ R (24⁻¹ : ℚ) * c) • A.vacuum) := by
  rw [torusVirasoroMode_apply, show (-2 : ℤ) + 1 = -1 by rfl, torusNcoeff_neg_one_apply_vacuum,
    torusNcoeff_vacuum, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_apply_eq_self]

/-- **Shifted Virasoro torus mode relations**: for a conformal vector $\omega$ of central charge
$c$, unit scaling $\kappa \in R^\times$, and $v = \omega - \frac{c}{24}\lvert 0\rangle$, the torus
modes $v[m]v := \omega[m]v - \frac{c}{24} \lvert 0\rangle[m]v$ satisfy
$v[0]v = \kappa^{-2} L[-1] v$, $v[1]v = 2\kappa^{-2} v$, $v[2]v = 0$,
$v[3]v = \frac{c}{2\kappa^4} \lvert 0\rangle$, and $v[m]v = 0$ for all $m \ge 4$. -/
theorem torusNcoeff_virasoroShifted {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) :
    let v := ω - (algebraMap ℚ R (24⁻¹ : ℚ) * c) • A.vacuum
    let vMode (m : ℤ) :=
      torusNcoeff A κ 2 ω m v -
        (algebraMap ℚ R (24⁻¹ : ℚ) * c) • torusNcoeff A κ 0 A.vacuum m v
    vMode 0 = (((κ ^ 2)⁻¹ : Rˣ) : R) • torusTranslation A (κ : R) ω v ∧
      vMode 1 = (2 * (((κ ^ 2)⁻¹ : Rˣ) : R)) • v ∧
      vMode 2 = 0 ∧
      vMode 3 = (algebraMap ℚ R (2⁻¹ : ℚ) * c * (((κ ^ 4)⁻¹ : Rˣ) : R)) • A.vacuum ∧
      ∀ m : ℤ, 4 ≤ m → vMode m = 0 := by
  intro v vMode
  have hv_vac (m : ℤ) (hm : 0 ≤ m) : torusNcoeff A κ 0 A.vacuum m v = 0 := by
    rw [torusNcoeff_vacuum, ite_eq_right_iff.mpr (by omega), LinearMap.zero_apply]
  have hv_om (m : ℤ) (hm : 0 ≤ m) : torusNcoeff A κ 2 ω m v = torusNcoeff A κ 2 ω m ω := by
    dsimp only [v]
    rw [map_sub, map_smul, torusNcoeff_apply_vacuum_of_nonneg A κ 2 ω hm, smul_zero, sub_zero]
  have hvMode_eq (m : ℤ) (hm : 0 ≤ m) : vMode m = torusNcoeff A κ 2 ω m ω := by
    dsimp only [vMode]
    rw [hv_vac m hm, smul_zero, sub_zero, hv_om m hm]
  refine ⟨?_, ?_, ?_, ?_, fun m hm ↦ ?_⟩
  · rw [hvMode_eq 0 (le_refl 0), torusNcoeff_conformalVector_zero hω κ]
    have hL : torusTranslation A (κ : R) ω v = torusTranslation A (κ : R) ω ω := by
      dsimp only [v]
      rw [map_sub, map_smul, torusTranslation_vacuum, smul_zero, sub_zero]
    rw [hL, LinearMap.smul_apply]
  · rw [hvMode_eq 1 (by omega), torusNcoeff_conformalVector_one hω κ]
    dsimp only [v]
    simp_rw [smul_sub, smul_smul]
    congr 1
    · congr 1
      ring
    · congr 1
      have h24 : (2 : R) * algebraMap ℚ R (24⁻¹ : ℚ) = algebraMap ℚ R (12⁻¹ : ℚ) := by
        rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
        congr 1
        norm_num
      calc
        (((κ ^ 2)⁻¹ : Rˣ) : R) * (algebraMap ℚ R (12⁻¹ : ℚ) * c)
            = (((κ ^ 2)⁻¹ : Rˣ) : R) * ((2 : R) * algebraMap ℚ R (24⁻¹ : ℚ) * c) := by rw [h24]
        _ = 2 * (((κ ^ 2)⁻¹ : Rˣ) : R) * (algebraMap ℚ R (24⁻¹ : ℚ) * c) := by ring
  · rw [hvMode_eq 2 (by omega), torusNcoeff_conformalVector_two hω κ]
  · rw [hvMode_eq 3 (by omega), torusNcoeff_conformalVector_three hω κ]
  · rw [hvMode_eq m (by omega), torusNcoeff_conformalVector_ge_four hω κ hm]

/-- On the shifted conformal vector $v = \omega - \frac{c}{24}\lvert 0\rangle$, $L[0] v = 2 v$. -/
theorem torusVirasoroMode_zero_apply_virasoroShifted {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) :
    let v := ω - (algebraMap ℚ R (24⁻¹ : ℚ) * c) • A.vacuum
    torusVirasoroMode A κ ω c 0 v = (2 : R) • v := by
  intro v
  have h1 := (torusNcoeff_virasoroShifted hω κ).2.1
  rw [torusVirasoroMode_apply, zero_add]
  dsimp only [v] at h1 ⊢
  rw [h1, smul_smul, mul_comm (2 : R), ← mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_inv,
    one_mul]

/-- On the shifted conformal vector $v = \omega - \frac{c}{24}\lvert 0\rangle$, $L[1] v = 0$. -/
theorem torusVirasoroMode_one_apply_virasoroShifted {A : FormalVertexAxioms R V} {ω : V} {c : R}
    (hω : A.IsConformalVector ω c) (κ : Rˣ) :
    let v := ω - (algebraMap ℚ R (24⁻¹ : ℚ) * c) • A.vacuum
    torusVirasoroMode A κ ω c 1 v = 0 := by
  intro v
  have h2 := (torusNcoeff_virasoroShifted hω κ).2.2.1
  rw [torusVirasoroMode_apply, show (1 : ℤ) + 1 = 2 by rfl]
  dsimp only [v] at h2 ⊢
  rw [h2, smul_zero]

/-- **Weight-$1$ Heisenberg torus mode shift**: for any weight-$1$ state $h \in V$ satisfying
$h_{(0)} h = 0$, $h_{(1)} h = k \lvert 0\rangle$, and $h_{(n)} h = 0$ for all $n \ge 2$, one has
$h[-1]h = h_{(-1)}h - \frac{k}{12}\lvert 0\rangle$ for any unit scaling $\kappa \in R^\times$. -/
theorem torusNcoeff_neg_one_apply_self_weight_one (A : FormalVertexAxioms R V) (κ : Rˣ) {h : V}
    {k : R} (h0 : ((A.field h)[[0]]) h = 0)
    (h1 : ((A.field h)[[1]]) h = k • A.vacuum)
    (hge : ∀ n : ℕ, 2 ≤ n → ((A.field h)[[n]]) h = 0) :
    torusNcoeff A κ 1 h (-1) h =
      ((A.field h)[[-1]]) h - (algebraMap ℚ R (12⁻¹ : ℚ) * k) • A.vacuum := by
  rw [torusNcoeff_eq_sum A κ 1 h (-1) h (M := 3) (fun n hn ↦ by
    have hk : 2 ≤ n - 1 := by omega
    simpa [show (-1 : ℤ) + n = ↑(n - 1) by omega] using hge (n - 1) hk)]
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero,
    show (-1 : ℤ) + 1 = 0 by rfl, show (-1 : ℤ) + 2 = 1 by rfl,
    PowerSeries.torusModeCoeff_zero, one_smul,
    PowerSeries.torusModeCoeff_weight_one_neg_one_one,
    PowerSeries.torusModeCoeff_weight_one_neg_one_two,
    h0, h1, smul_zero, add_zero, neg_neg, sub_self, zpow_zero, Units.val_one]
  rw [smul_smul, map_neg, neg_mul, neg_smul, sub_eq_add_neg]

end TorusModes

section TorusModesField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Field-division specialization of `torusNcoeff_conformalVector_one`:
$\omega[1]\omega = \kappa^{-2} (2\omega - \frac{c}{12}\lvert 0\rangle)$. -/
theorem torusNcoeff_conformalVector_one_field {A : FormalVertexAxioms K V} {ω : V} {c : K}
    (hω : A.IsConformalVector ω c) (κ : Kˣ) :
    torusNcoeff A κ 2 ω 1 ω = ((κ : K) ^ 2)⁻¹ • ((2 : K) • ω - (c / 12) • A.vacuum) := by
  have hsc : algebraMap ℚ K (12⁻¹ : ℚ) * c = c / 12 := by
    rw [map_inv₀, map_ofNat, inv_mul_eq_div]
  rw [torusNcoeff_conformalVector_one hω κ, hsc]
  simp

/-- Field-division specialization of `torusNcoeff_conformalVector_three`:
$\omega[3]\omega = \frac{c}{2\kappa^4} \lvert 0\rangle$. -/
theorem torusNcoeff_conformalVector_three_field {A : FormalVertexAxioms K V} {ω : V} {c : K}
    (hω : A.IsConformalVector ω c) (κ : Kˣ) :
    torusNcoeff A κ 2 ω 3 ω = (c / (2 * (κ : K) ^ 4)) • A.vacuum := by
  rw [torusNcoeff_conformalVector_three hω κ]
  congr 1
  rw [map_inv₀, map_ofNat, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  field_simp

/-- Field-division specialization of `torusNcoeff_neg_one_apply_self_weight_one`:
for $h_{(0)} h = 0$, $h_{(1)} h = k \lvert 0\rangle$, and $h_{(n)} h = 0$ ($n \ge 2$),
$h[-1] h = h_{(-1)} h - \frac{k}{12} \lvert 0\rangle$. -/
theorem torusNcoeff_neg_one_apply_self_weight_one_field (A : FormalVertexAxioms K V) (κ : Kˣ)
    {h : V} {k : K} (h0 : ((A.field h)[[0]]) h = 0)
    (h1 : ((A.field h)[[1]]) h = k • A.vacuum)
    (hge : ∀ n : ℕ, 2 ≤ n → ((A.field h)[[n]]) h = 0) :
    torusNcoeff A κ 1 h (-1) h = ((A.field h)[[-1]]) h - (k / 12) • A.vacuum := by
  rw [torusNcoeff_neg_one_apply_self_weight_one A κ h0 h1 hge]
  have hsc : algebraMap ℚ K (12⁻¹ : ℚ) * k = k / 12 := by
    rw [map_inv₀, map_ofNat, inv_mul_eq_div]
  rw [hsc]

end TorusModesField

/-! ### 4. Weight-2 quasi-primary closure and descendant identity -/

section WeightTwoClosure

private lemma eq_zero_of_sum_eigenvectors_ne {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] {T : Module.End K V} {s : Finset ι} {y : ι → V} {lam : ι → K} {μ : K}
    (hs : ∀ i ∈ s, T (y i) = lam i • y i) (hne : ∀ i ∈ s, lam i ≠ μ)
    (hT : T (∑ i ∈ s, y i) = μ • ∑ i ∈ s, y i) :
    ∑ i ∈ s, y i = 0 := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | @insert a s ha ih =>
    have ha_mem : a ∈ insert a s := mem_insert_self a s
    have hs' : ∀ i ∈ s, T (y i) = lam i • y i := fun i hi ↦ hs i (mem_insert_of_mem hi)
    have hne' : ∀ i ∈ s, lam i ≠ μ := fun i hi ↦ hne i (mem_insert_of_mem hi)
    let z : ι → V := fun i ↦ (lam i - lam a) • y i
    have hz_eig : ∀ i ∈ s, T (z i) = lam i • z i := fun i hi ↦ by
      dsimp only [z]
      rw [map_smul, hs' i hi, smul_comm]
    have hsum_z : ∑ i ∈ s, z i = (μ - lam a) • ∑ i ∈ insert a s, y i := by
      have hdiff : T (∑ i ∈ insert a s, y i) - lam a • ∑ i ∈ insert a s, y i =
          (μ - lam a) • ∑ i ∈ insert a s, y i := by
        rw [hT, sub_smul]
      rw [sum_insert ha, map_add, hs a ha_mem, map_sum, smul_add, smul_sum,
        add_sub_add_left_eq_sub, ← sum_sub_distrib] at hdiff
      have hcongr : ∑ i ∈ s, (T (y i) - lam a • y i) = ∑ i ∈ s, z i :=
        sum_congr rfl fun i hi ↦ by rw [hs' i hi, ← sub_smul]
      rw [hcongr, ← sum_insert ha] at hdiff
      exact hdiff
    have hzT : T (∑ i ∈ s, z i) = μ • ∑ i ∈ s, z i := by
      rw [hsum_z, map_smul, hT, smul_comm]
    have hz0 : ∑ i ∈ s, z i = 0 := ih hz_eig hne' hzT
    rw [hsum_z] at hz0
    exact (smul_eq_zero.mp hz0).resolve_left (sub_ne_zero.mpr (hne a ha_mem).symm)

private lemma eq_eigenvector_of_sum_eigenvectors {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] {T : Module.End K V} {s : Finset ι} {y : ι → V} {lam : ι → K} {a : ι}
    (ha : a ∈ s) (hs : ∀ i ∈ s, T (y i) = lam i • y i)
    (hinj : ∀ i ∈ s, i ≠ a → lam i ≠ lam a)
    (hT : T (∑ i ∈ s, y i) = lam a • ∑ i ∈ s, y i) :
    ∑ i ∈ s, y i = y a := by
  classical
  have hsplit : ∑ i ∈ s, y i = y a + ∑ i ∈ s.erase a, y i := by
    rw [add_comm, sum_erase_add _ _ ha]
  have herase : ∑ i ∈ s.erase a, y i = 0 := by
    refine eq_zero_of_sum_eigenvectors_ne (T := T)
      (fun i hi ↦ hs i (mem_of_mem_erase hi))
      (fun i hi ↦ hinj i (mem_of_mem_erase hi) (ne_of_mem_erase hi)) ?_
    have hsub : ∑ i ∈ s.erase a, y i = ∑ i ∈ s, y i - y a := by
      rw [hsplit, add_sub_cancel_left]
    rw [hsub, map_sub, hT, hs a ha, smul_sub]
  rw [hsplit, herase, add_zero]

private lemma mem_span_insert_translation_pow_eigenvector {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω v x : V} {c μ : K}
    (hω : A.IsConformalVector ω c) (hv : A.HasConformalWeight ω v 2)
    (hx_span : x ∈ Submodule.span K (Set.insert A.vacuum (Set.range fun k : ℕ ↦
      (A.translation ^ k) v)))
    (hx_wt : A.HasConformalWeight ω x μ) :
    (μ = 0 → ∃ β : K, x = β • A.vacuum) ∧
    (μ = 2 → ∃ γ : K, x = γ • v) ∧
    (μ = 3 → ∃ α : K, x = α • A.translation v) ∧
    (μ = 1 ∨ (∃ n : ℕ, 4 ≤ n ∧ μ = 3 - (n : K)) → x = 0) := by
  classical
  change x ∈ Submodule.span K (insert A.vacuum (Set.range fun k : ℕ ↦ (A.translation ^ k) v))
    at hx_span
  rw [Submodule.mem_span_insert] at hx_span
  obtain ⟨c₀, z, hz_span, rfl⟩ := hx_span
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz_span
  obtain ⟨g, rfl⟩ := hz_span
  let I : Finset (Option ℕ) := insert none (g.support.image some)
  let y : Option ℕ → V
    | none => c₀ • A.vacuum
    | some k => g k • (A.translation ^ k) v
  let lam : Option ℕ → K
    | none => 0
    | some k => (2 : K) + (k : K)
  have hsum_eq : c₀ • A.vacuum + g.sum (fun k r ↦ r • (A.translation ^ k) v) =
      ∑ i ∈ I, y i := by
    rw [Finsupp.sum, sum_insert (by simp), sum_image (fun a _ b _ hab ↦ Option.some.inj hab)]
  have hTk_wt (k : ℕ) : A.HasConformalWeight ω ((A.translation ^ k) v) (2 + (k : K)) := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact ih.translation hω
  have hs_eig : ∀ i ∈ I, A.virasoroMode ω 0 (y i) = lam i • y i := by
    intro i _
    rcases i with _ | k
    · change A.virasoroMode ω 0 (c₀ • A.vacuum) = (0 : K) • (c₀ • A.vacuum)
      simp
    · change A.virasoroMode ω 0 (g k • (A.translation ^ k) v) =
        ((2 : K) + (k : K)) • (g k • (A.translation ^ k) v)
      rw [map_smul, hasConformalWeight_iff.mp (hTk_wt k), smul_comm]
  have hT_x : A.virasoroMode ω 0 (∑ i ∈ I, y i) = μ • ∑ i ∈ I, y i := by
    rw [← hsum_eq]
    exact hasConformalWeight_iff.mp hx_wt
  have hlam_inj (i j : Option ℕ) (hij : i ≠ j) : lam i ≠ lam j := by
    rcases i with _ | k₁ <;> rcases j with _ | k₂
    · exact (hij rfl).elim
    · dsimp only [lam]
      exact_mod_cast (by omega : (0 : ℤ) ≠ 2 + (k₂ : ℤ))
    · dsimp only [lam]
      exact_mod_cast (by omega : (2 : ℤ) + (k₁ : ℤ) ≠ 0)
    · dsimp only [lam]
      intro heq
      apply hij
      congr 1
      exact Nat.cast_injective (add_left_cancel heq)
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_, fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · subst hμ
    have hnone := eq_eigenvector_of_sum_eigenvectors (T := A.virasoroMode ω 0)
      (a := none) (mem_insert_self _ _) hs_eig (fun i _ hne ↦ hlam_inj i none hne) hT_x
    exact ⟨c₀, by rw [hsum_eq, hnone]⟩
  · subst hμ
    by_cases h0 : some 0 ∈ I
    · have h0' := eq_eigenvector_of_sum_eigenvectors (T := A.virasoroMode ω 0)
        (a := some 0) h0 hs_eig (fun i _ hne ↦ hlam_inj i (some 0) hne)
        (by simpa [lam] using hT_x)
      exact ⟨g 0, by rw [hsum_eq, h0']; simp [y]⟩
    · have hzero := eq_zero_of_sum_eigenvectors_ne (T := A.virasoroMode ω 0) hs_eig
        (fun i hi ↦ by
          rcases i with _ | k <;> dsimp only [lam]
          · norm_num
          · intro heq
            have hk0 : (k : K) = 0 := by linear_combination heq
            have hk0' : k = 0 := Nat.cast_eq_zero.mp hk0
            subst hk0'
            exact h0 hi) hT_x
      exact ⟨0, by rw [hsum_eq, hzero, zero_smul]⟩
  · subst hμ
    by_cases h1 : some 1 ∈ I
    · have h1' := eq_eigenvector_of_sum_eigenvectors (T := A.virasoroMode ω 0)
        (a := some 1) h1 hs_eig (fun i _ hne ↦ hlam_inj i (some 1) hne)
        (by simpa [lam, show (2 : K) + 1 = 3 by norm_num] using hT_x)
      exact ⟨g 1, by rw [hsum_eq, h1']; simp [y]⟩
    · have hzero := eq_zero_of_sum_eigenvectors_ne (T := A.virasoroMode ω 0) hs_eig
        (fun i hi ↦ by
          rcases i with _ | k <;> dsimp only [lam]
          · norm_num
          · intro heq
            have hk1 : (k : K) = (1 : ℕ) := by
              rw [Nat.cast_one]
              linear_combination heq
            have hk1' : k = 1 := Nat.cast_injective hk1
            subst hk1'
            exact h1 hi) hT_x
      exact ⟨0, by rw [hsum_eq, hzero, zero_smul]⟩
  · rw [hsum_eq]
    refine eq_zero_of_sum_eigenvectors_ne (T := A.virasoroMode ω 0) hs_eig (fun i _ ↦ ?_) hT_x
    rcases hμ with rfl | ⟨n, hn, rfl⟩
    · rcases i with _ | k <;> dsimp only [lam]
      · exact zero_ne_one
      · exact_mod_cast (by omega : (2 : ℤ) + (k : ℤ) ≠ 1)
    · rcases i with _ | k <;> dsimp only [lam]
      · exact_mod_cast (by omega : (0 : ℤ) ≠ 3 - (n : ℤ))
      · exact_mod_cast (by omega : (2 : ℤ) + (k : ℤ) ≠ 3 - (n : ℤ))

section FieldClosure

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Weight-$2$ quasi-primary self-product closure theorem**: in a formal vertex algebra over a
field $K$ of characteristic zero with conformal vector $\omega$ of central charge $c$, if $v \in V$
is quasi-primary of conformal weight $2$ and every nonnegative self-product $v_{(m)} v$
($m \in \mathbb{N}$) lies in the span of $\{\lvert 0\rangle\} \cup \{T^k v \mid k \in \mathbb{N}\}$,
then there exist $a, b \in K$ such that $v_{(0)} v = a\, T v$, $v_{(1)} v = (2 a)\, v$,
$v_{(2)} v = 0$, $v_{(3)} v = b \lvert 0\rangle$, and $v_{(m)} v = 0$ for all $m \ge 4$. -/
theorem exists_ncoeff_apply_self_eq_of_isQuasiPrimary_two {A : FormalVertexAxioms K V}
    {ω v : V} {c : K} (hω : A.IsConformalVector ω c) (hv : A.IsQuasiPrimary ω v 2)
    (hspan : ∀ m : ℕ, ((A.field v)[[m]]) v ∈
      Submodule.span K
        (Set.insert A.vacuum (Set.range fun k : ℕ ↦ (A.translation ^ k) v))) :
    ∃ a b : K,
      ((A.field v)[[0]]) v = a • A.translation v ∧
      ((A.field v)[[1]]) v = (2 * a) • v ∧
      ((A.field v)[[2]]) v = 0 ∧
      ((A.field v)[[3]]) v = b • A.vacuum ∧
      ∀ m : ℕ, 4 ≤ m → ((A.field v)[[m]]) v = 0 := by
  have hwt (m : ℕ) : A.HasConformalWeight ω (((A.field v)[[m]]) v) (3 - (m : K)) := by
    have hw := hv.hasConformalWeight.ncoeff_apply hω hv.hasConformalWeight (m : ℤ)
    convert hw using 1
    push_cast
    ring
  obtain ⟨α, h0⟩ :=
    (mem_span_insert_translation_pow_eigenvector hω hv.hasConformalWeight (hspan 0)
      (by simpa using hwt 0)).2.2.1 rfl
  have h2 : ((A.field v)[[2]]) v = 0 :=
    (mem_span_insert_translation_pow_eigenvector hω hv.hasConformalWeight (hspan 2)
      (by convert hwt 2 using 1; norm_num)).2.2.2 (Or.inl rfl)
  obtain ⟨β, h3⟩ :=
    (mem_span_insert_translation_pow_eigenvector hω hv.hasConformalWeight (hspan 3)
      (by convert hwt 3 using 1; norm_num)).1 rfl
  have hge4 (m : ℕ) (hm : 4 ≤ m) : ((A.field v)[[m]]) v = 0 :=
    (mem_span_insert_translation_pow_eigenvector hω hv.hasConformalWeight (hspan m)
      (hwt m)).2.2.2 (Or.inr ⟨m, hm, rfl⟩)
  have hcomm := (A.isQuasiPrimary_iff_lie_virasoroMode hω v 2).mp hv 1 (by simp) 0
  have hcomm_app := LinearMap.congr_fun hcomm v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hv.virasoroMode_one_apply, map_zero, sub_zero, LinearMap.smul_apply,
    show ((0 : ℤ) : ℤ) = (0 : ℕ) by rfl, h0, map_smul,
    ← hω.virasoroMode_neg_one_eq_translation] at hcomm_app
  have hL1Lm1 : A.virasoroMode ω 1 (A.virasoroMode ω (-1) v) = (4 : K) • v := by
    have hsl := LinearMap.congr_fun hω.lie_virasoroMode_one_neg_one v
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      hv.virasoroMode_one_apply, map_zero, sub_zero, LinearMap.smul_apply,
      hasConformalWeight_iff.mp hv.hasConformalWeight, ← Int.cast_smul_eq_zsmul K, smul_smul]
      at hsl
    rw [hsl]
    norm_num
  rw [hL1Lm1, smul_smul] at hcomm_app
  simp only [Int.cast_one, Int.cast_zero, Nat.cast_zero, add_zero] at hcomm_app
  rw [show ((1 + 1 : K) * 2 - 1 - 0 - 1) = 2 by norm_num] at hcomm_app
  have h1 : ((A.field v)[[1]]) v = (2 * α) • v := by
    have hmul := congrArg ((2 : K)⁻¹ • ·) hcomm_app
    rw [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hmul
    rw [← hmul]
    congr 1
    ring
  refine ⟨α, β, ?_, h1, h2, ?_, hge4⟩
  · simpa using h0
  · simpa using h3

end FieldClosure

section GeneralClosure

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Every conformal vector $\omega$ itself satisfies the span-closure hypothesis of
`exists_ncoeff_apply_self_eq_of_isQuasiPrimary_two`. -/
theorem IsConformalVector.ncoeff_apply_self_mem_span_translation_pow [Algebra ℚ R]
    {A : FormalVertexAxioms R V} {ω : V} {c : R} (hω : A.IsConformalVector ω c) (m : ℕ) :
    ((A.field ω)[[m]]) ω ∈
      Submodule.span R (Set.insert A.vacuum (Set.range fun k : ℕ ↦ (A.translation ^ k) ω)) := by
  match m with
  | 0 =>
    rw [Nat.cast_zero, hω.ncoeff_zero_eq_translation]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨1, by simp⟩)
  | 1 =>
    rw [Nat.cast_one, hω.ncoeff_one_apply_self]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, by simp⟩))
  | 2 =>
    rw [Nat.cast_ofNat, hω.ncoeff_two_apply_self]
    exact Submodule.zero_mem _
  | 3 =>
    rw [Nat.cast_ofNat, hω.ncoeff_three_apply_self]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  | m + 4 =>
    rw [hω.ncoeff_apply_self_eq_zero_of_ge_four (by omega)]
    exact Submodule.zero_mem _

/-- **Descendant identity**: if $v = T u$ for a state $u \in V$ satisfying
$u_{(1)} u = K_u \lvert 0\rangle$, then $v_{(2)} v = -2 u_{(0)} u$. -/
theorem ncoeff_two_translation_self (A : FormalVertexAxioms R V) {u v : V}
    (hv : v = A.translation u) {K_u : R} (hu : ((A.field u)[[1]]) u = K_u • A.vacuum) :
    ((A.field v)[[2]]) v = -(2 : R) • ((A.field u)[[0]]) u := by
  subst hv
  have hcov := A.translation_ncoeff_apply u u 1
  rw [hu, map_smul, A.translation_vacuum, smul_zero, A.ncoeff_field_translation,
    LinearMap.smul_apply, neg_smul, one_smul, show (1 : ℤ) - 1 = 0 by rfl] at hcov
  have hu1T : ((A.field u)[[1]]) (A.translation u) = ((A.field u)[[0]]) u := by
    rw [add_comm, ← sub_eq_add_neg] at hcov
    exact sub_eq_zero.mp hcov.symm
  rw [A.ncoeff_field_translation, LinearMap.smul_apply, show (2 : ℤ) - 1 = 1 by rfl, hu1T,
    ← Int.cast_smul_eq_zsmul R, Int.cast_neg, Int.cast_ofNat]

/-- Over a $\mathbb{Q}$-algebra $R$, if $v = T u$ satisfies both $u_{(1)} u = K_u \lvert 0\rangle$
and $v_{(2)} v = 0$, then $u_{(0)} u = 0$. -/
theorem ncoeff_zero_eq_zero_of_ncoeff_two_translation_self [Algebra ℚ R]
    (A : FormalVertexAxioms R V) {u v : V} (hv : v = A.translation u) {K_u : R}
    (hu : ((A.field u)[[1]]) u = K_u • A.vacuum) (hv2 : ((A.field v)[[2]]) v = 0) :
    ((A.field u)[[0]]) u = 0 := by
  have hid := ncoeff_two_translation_self A hv hu
  rw [hv2, neg_smul] at hid
  have h2 : (2 : R) • ((A.field u)[[0]]) u = 0 := neg_eq_zero.mp hid.symm
  have hmul := congrArg (algebraMap ℚ R (2⁻¹ : ℚ) • ·) h2
  rw [smul_zero, smul_smul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul] at hmul
  simpa using hmul

end GeneralClosure

/-! ### 5. Non-vacuity witness on polynomial vertex algebra -/

section Witness

open Polynomial

/-- Active `[Nontrivial]` witness for `exists_ncoeff_apply_self_eq_of_isQuasiPrimary_two` on
`Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])` with conformal vector $\omega = 0$
and $v = 0$. -/
theorem exists_ncoeff_apply_self_eq_witness_zero_derivation_polynomial_rat :
    ∃ a b : ℚ,
      (((Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).field 0)[[0]]) 0 =
        a • (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).translation 0 ∧
      (((Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).field 0)[[1]]) 0 =
        (2 * a) • 0 ∧
      (((Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).field 0)[[2]]) 0 = 0 ∧
      (((Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).field 0)[[3]]) 0 =
        b • (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).vacuum ∧
      ∀ m : ℕ, 4 ≤ m →
        (((Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).field 0)[[m]]) 0 = 0 :=
  exists_ncoeff_apply_self_eq_of_isQuasiPrimary_two
    isConformalVector_zero_zero_derivation_polynomial_rat
    isConformalVector_zero_zero_derivation_polynomial_rat.isQuasiPrimary
    (fun m ↦
      IsConformalVector.ncoeff_apply_self_mem_span_translation_pow
        isConformalVector_zero_zero_derivation_polynomial_rat m)

end Witness

end WeightTwoClosure

end FormalVertexAxioms

/-! ### 6. Morphism and equivalence intertwining -/

section Morphisms

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Formal vertex algebra homomorphisms intertwine zero modes. -/
@[simp, grind =]
theorem FormalVertexHom.map_zeroMode {A : FormalVertexAxioms R V}
    {B : FormalVertexAxioms R W} (f : FormalVertexHom A B) (Δ : ℤ) (a v : V) :
    f (FormalVertexAxioms.zeroMode A Δ a v) = FormalVertexAxioms.zeroMode B Δ (f a) (f v) :=
  f.map_ncoeff a v (Δ - 1)

/-- Formal vertex algebra equivalences intertwine zero modes. -/
@[simp, grind =]
theorem FormalVertexEquiv.map_zeroMode {A : FormalVertexAxioms R V}
    {B : FormalVertexAxioms R W} (e : FormalVertexEquiv A B) (Δ : ℤ) (a v : V) :
    e (FormalVertexAxioms.zeroMode A Δ a v) = FormalVertexAxioms.zeroMode B Δ (e a) (e v) :=
  e.map_ncoeff a v (Δ - 1)

/-- Formal vertex algebra homomorphisms intertwine Zhu's torus modes. -/
@[simp, grind =]
theorem FormalVertexHom.map_torusNcoeff [Algebra ℚ R] {A : FormalVertexAxioms R V}
    {B : FormalVertexAxioms R W} (f : FormalVertexHom A B) (κ : Rˣ) (Δ : ℤ) (a : V) (m : ℤ)
    (v : V) :
    f (FormalVertexAxioms.torusNcoeff A κ Δ a m v) =
      FormalVertexAxioms.torusNcoeff B κ Δ (f a) m (f v) := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero v
  let M := N + m.natAbs
  have h1 : ∀ n : ℕ, M ≤ n → ((A.field a)[[m + n]]) v = 0 := fun n hn ↦
    hN _ (by dsimp only [M] at hn; omega)
  rw [FormalVertexAxioms.torusNcoeff_eq_sum A κ Δ a m v (M := M) h1,
    FormalVertexAxioms.torusNcoeff_eq_sum B κ Δ (f a) m (f v) (M := M) (fun n hn ↦ by
      rw [← f.map_ncoeff, h1 n hn, map_zero]),
    map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, f.map_ncoeff]

/-- Formal vertex algebra equivalences intertwine Zhu's torus modes. -/
@[simp, grind =]
theorem FormalVertexEquiv.map_torusNcoeff [Algebra ℚ R] {A : FormalVertexAxioms R V}
    {B : FormalVertexAxioms R W} (e : FormalVertexEquiv A B) (κ : Rˣ) (Δ : ℤ) (a : V) (m : ℤ)
    (v : V) :
    e (FormalVertexAxioms.torusNcoeff A κ Δ a m v) =
      FormalVertexAxioms.torusNcoeff B κ Δ (e a) m (e v) := by
  simpa only [FormalVertexEquiv.coe_toFormalVertexHom] using
    e.toFormalVertexHom.map_torusNcoeff κ Δ a m v

end Morphisms

end PaperLib.Algebra.Vertex
