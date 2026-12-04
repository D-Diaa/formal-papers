module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Serre–Tate Differential Jets, Unit-Rescaled Period Frames, and Cauchy Jet Heights

This module develops an algebraic differential-jet formalism for formal power series
$R\llbracket X \rrbracket$, inspired by the Serre–Tate $q$-expansion calculus of N. M. Katz
(1978), *p-adic L-functions for CM fields*, Invent. Math. 49, 199–297, K.-W. Lan (2013),
*Arithmetic Compactifications of PEL-Type Shimura Varieties*, LMS Monogr. 36, Princeton Univ.
Press, and E. Eischen, M. Harris, J.-S. Li, and C. M. Skinner (2020), Forum Math. Pi 8, e9.

1. **Serre–Tate invariant differential operators**: Over any commutative ring $R$, `stTheta`
   realizes $q \frac{d}{dq} = (1 + X)\frac{d}{dX}$ on $R\llbracket X \rrbracket$ without division,
   satisfying the Leibniz rule `stTheta_mul`, character eigenfunction law `stTheta_one_add_X_pow`,
   antidiagonal generalised Leibniz expansion `iterStJet_mul`, and integral triangular expansion
   `iterStJet_eq_sum_divPowCoeff` in `divPowCoeff` with diagonal weight `stJetWeight_diag`.
2. **Matrix-block period frames and jet congruences**: `PelJetFrame` models an abstract triple
   of invertible matrix blocks in $\mathrm{GL}_a(R) \times \mathrm{GL}_b(R) \times
   \mathrm{GL}_a(R)$ (an algebraic proxy rather than a geometric Kodaira–Spencer map), inducing
   `ksLinEquiv` and the unit determinant character `pelPeriodScale` with cocycle law
   `pelPeriodScale_compPelFrame`, ideal invariance under unit rescaling
   (`normGaussManinJet_mem_ideal_iff`, `normDivPowJet_mem_ideal_iff`), and polynomial jet
   congruences `normPolyJet_qFinSeries_mem_ideal`.
3. **Divided-power Cauchy jet heights**: `jetL1Height` over `cauchyConv` satisfies
   `jetL1Height_mul_le`, `jetL1Height_mul_eq_of_nonneg`, and `jetL1Height_iterate_stTheta_le`.
4. **Concrete examples and sharpness**: Non-diagonal $\mathrm{GL}_2$ frames over
   $\mathbb{Z}/9\mathbb{Z}$ and $\mathbb{Z}/25\mathbb{Z}$ and sharpness examples illustrate
   the necessity of the hypotheses.
-/

@[expose] public section

namespace NumberTheory.ShimuraVarieties.IntegralJetBound

/-! ### 1. Serre–Tate invariant derivation and divided-power jet combinatorics -/

/-- The Serre–Tate invariant differential operator $\theta_{\mathrm{ST}} = (1 + X)\frac{d}{dX}$ on
$R\llbracket X \rrbracket$, defined on coefficients by
$[X^n](\theta_{\mathrm{ST}} f) = (n + 1)[X^{n+1}]f + n[X^n]f$ over any commutative ring $R$. -/
noncomputable def stTheta (R : Type*) [CommRing R] : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun n =>
    ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f + (n : R) * PowerSeries.coeff n f
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    ring
  map_smul' c f := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    ring

/-- Exact coefficient law for the Serre–Tate invariant derivation `stTheta`. -/
@[scoped simp]
theorem coeff_stTheta {R : Type*} [CommRing R] (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (stTheta R f) =
      ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f + (n : R) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n
    (fun k => ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) f + (k : R) * PowerSeries.coeff k f)

/-- Evaluating `stTheta R f` at $X = 0$ extracts the linear Taylor coefficient $[X^1]f$. -/
@[scoped simp]
theorem constantCoeff_stTheta {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.constantCoeff (stTheta R f) = PowerSeries.coeff 1 f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stTheta]
  push_cast
  ring

/-- Identification of `stTheta R f` with $(1 + X) \cdot \frac{d}{dX} f$ in
$R\llbracket X \rrbracket$. -/
theorem stTheta_eq_mul_derivative {R : Type*} [CommRing R] (f : PowerSeries R) :
    stTheta R f = (1 + PowerSeries.X) * PowerSeries.derivative f := by
  ext n
  cases n with
  | zero =>
    rw [coeff_stTheta, add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
      PowerSeries.coeff_zero_X_mul]
    push_cast
    ring
  | succ m =>
    rw [coeff_stTheta, add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- The Serre–Tate derivation annihilates scalar power series `PowerSeries.C c`. -/
@[scoped simp]
theorem stTheta_C {R : Type*} [CommRing R] (c : R) : stTheta R (PowerSeries.C c) = 0 := by
  rw [stTheta_eq_mul_derivative, PowerSeries.derivative_C, mul_zero]

/-- The Serre–Tate derivation annihilates `1`. -/
@[scoped simp]
theorem stTheta_one {R : Type*} [CommRing R] : stTheta R (1 : PowerSeries R) = 0 := by
  rw [stTheta_eq_mul_derivative, PowerSeries.derivative_one, mul_zero]

/-- On $X = q - 1$, `stTheta` evaluates to $1 + X = q$. -/
@[scoped simp]
theorem stTheta_X {R : Type*} [CommRing R] :
    stTheta R (PowerSeries.X : PowerSeries R) = 1 + PowerSeries.X := by
  rw [stTheta_eq_mul_derivative, PowerSeries.derivative_X, mul_one]

/-- The torus coordinate $q = 1 + X$ is an eigenfunction of `stTheta` of weight $1$. -/
theorem stTheta_one_add_X {R : Type*} [CommRing R] :
    stTheta R (1 + PowerSeries.X : PowerSeries R) = 1 + PowerSeries.X := by
  rw [map_add, stTheta_one, stTheta_X, zero_add]

/-- Leibniz derivation law for `stTheta` over any commutative ring $R$. -/
theorem stTheta_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    stTheta R (f * g) = stTheta R f * g + f * stTheta R g := by
  rw [stTheta_eq_mul_derivative, stTheta_eq_mul_derivative, stTheta_eq_mul_derivative,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- Power derivation rule for `stTheta` on successor exponents $m + 1$. -/
theorem stTheta_pow_succ {R : Type*} [CommRing R] (f : PowerSeries R) (m : ℕ) :
    stTheta R (f ^ (m + 1)) = ((m + 1 : ℕ) : R) • (f ^ m * stTheta R f) := by
  induction m with
  | zero => rw [pow_one, pow_zero, one_mul, Nat.zero_add, Nat.cast_one, one_smul]
  | succ k ih =>
    rw [pow_succ f (k + 1), stTheta_mul, ih, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, map_natCast, map_natCast]
    push_cast
    ring

/-- Character eigenfunction law $q \frac{d}{dq}(q^m) = m q^m$ for $q = 1 + X$ over any
commutative ring $R$ and every exponent $m \in \mathbb{N}$. -/
theorem stTheta_one_add_X_pow {R : Type*} [CommRing R] (m : ℕ) :
    stTheta R ((1 + PowerSeries.X : PowerSeries R) ^ m) =
      (m : R) • (1 + PowerSeries.X : PowerSeries R) ^ m := by
  induction m with
  | zero => rw [pow_zero, stTheta_one, Nat.cast_zero, zero_smul]
  | succ k ih =>
    rw [pow_succ, stTheta_mul, ih, stTheta_one_add_X, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, map_natCast, map_natCast]
    push_cast
    ring

/-- Iterated `stTheta` commutes with addition of formal power series. -/
theorem iterate_stTheta_add {R : Type*} [CommRing R] (r : ℕ) (f g : PowerSeries R) :
    ((stTheta R)^[r]) (f + g) = ((stTheta R)^[r]) f + ((stTheta R)^[r]) g := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Iterated `stTheta` commutes with subtraction of formal power series. -/
theorem iterate_stTheta_sub {R : Type*} [CommRing R] (r : ℕ) (f g : PowerSeries R) :
    ((stTheta R)^[r]) (f - g) = ((stTheta R)^[r]) f - ((stTheta R)^[r]) g := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Iterated `stTheta` commutes with scalar multiplication over $R$. -/
theorem iterate_stTheta_smul {R : Type*} [CommRing R] (r : ℕ) (c : R) (f : PowerSeries R) :
    ((stTheta R)^[r]) (c • f) = c • ((stTheta R)^[r]) f := by
  induction r with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

/-- Iterated character eigenfunction law: $(\theta_{\mathrm{ST}})^r((1 + X)^m) = m^r (1 + X)^m$. -/
theorem iterate_stTheta_one_add_X_pow {R : Type*} [CommRing R] (r m : ℕ) :
    ((stTheta R)^[r]) ((1 + PowerSeries.X : PowerSeries R) ^ m) =
      ((m : R) ^ r) • (1 + PowerSeries.X : PowerSeries R) ^ m := by
  induction r with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, stTheta_one_add_X_pow, smul_smul, pow_succ]

/-- Generalised Leibniz formula for iterated `stTheta` on $R\llbracket X \rrbracket$, summed over
`Finset.antidiagonal r` with zero natural-number subtraction. -/
theorem iterate_stTheta_mul {R : Type*} [CommRing R] (r : ℕ) (f g : PowerSeries R) :
    ((stTheta R)^[r]) (f * g) =
      ∑ p ∈ Finset.antidiagonal r,
        (Nat.choose r p.1 : R) • (((stTheta R)^[p.1]) f * ((stTheta R)^[p.2]) g) := by
  induction r with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Function.iterate_zero_apply,
      Function.iterate_zero_apply, Function.iterate_zero_apply, Nat.choose_self,
      Nat.cast_one, one_smul]
  | succ k ih =>
    cases k with
    | zero =>
      rw [Function.iterate_one, stTheta_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul,
        Function.iterate_zero_apply]
      exact add_comm _ _
    | succ m =>
      rw [Function.iterate_succ_apply' _ (m + 1), ih, map_sum]
      have hstep :
          (∑ x ∈ Finset.antidiagonal (m + 1),
            stTheta R ((Nat.choose (m + 1) x.1 : R) •
              (((stTheta R)^[x.1]) f * ((stTheta R)^[x.2]) g))) =
          (∑ x ∈ Finset.antidiagonal (m + 1),
            (Nat.choose (m + 1) x.1 : R) •
              (((stTheta R)^[x.1 + 1]) f * ((stTheta R)^[x.2]) g)) +
          (∑ x ∈ Finset.antidiagonal (m + 1),
            (Nat.choose (m + 1) x.1 : R) •
              (((stTheta R)^[x.1]) f * ((stTheta R)^[x.2 + 1]) g)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, stTheta_mul, smul_add, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      rw [hstep, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
      simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul]
      have hmid :
          (∑ p ∈ Finset.antidiagonal m,
            (Nat.choose (m + 1) p.1 : R) •
              (((stTheta R)^[p.1 + 1]) f * ((stTheta R)^[p.2 + 1]) g)) +
          (∑ p ∈ Finset.antidiagonal m,
            (Nat.choose (m + 1) (p.1 + 1) : R) •
              (((stTheta R)^[p.1 + 1]) f * ((stTheta R)^[p.2 + 1]) g)) =
          ∑ p ∈ Finset.antidiagonal m,
            (Nat.choose (m + 2) (p.1 + 1) : R) •
              (((stTheta R)^[p.1 + 1]) f * ((stTheta R)^[p.2 + 1]) g) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ (m + 1) p.1]
      rw [← hmid]
      abel

/-- Integral coefficient-shift transition grid `stGridWeight r n k` governing the expansion
$[X^n]((\theta_{\mathrm{ST}})^r f) = \sum_{k=0}^r \mathrm{stGridWeight}(r, n, k)\, [X^{n+k}]f$. -/
def stGridWeight : ℕ → ℕ → ℕ → ℕ := fun r n k =>
  match r, k with
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, 0 => n * stGridWeight r n 0
  | r + 1, k + 1 => (n + 1) * stGridWeight r (n + 1) k + n * stGridWeight r n (k + 1)

/-- Strict upper-triangularity: `stGridWeight r n k = 0` whenever $r < k$. -/
theorem stGridWeight_eq_zero_of_lt {r n k : ℕ} (hrk : r < k) : stGridWeight r n k = 0 := by
  induction r generalizing n k with
  | zero =>
    cases k with
    | zero => exact absurd hrk (Nat.lt_irrefl 0)
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => exact absurd hrk (Nat.not_lt_zero (m + 1))
    | succ j =>
      have hmj : m < j := Nat.lt_of_succ_lt_succ hrk
      change (n + 1) * stGridWeight m (n + 1) j + n * stGridWeight m n (j + 1) = 0
      rw [ih hmj, ih (Nat.lt_succ_of_lt hmj), mul_zero, mul_zero, add_zero]

/-- Diagonal factorial law: $n! \cdot \mathrm{stGridWeight}(r, n, r) = (n + r)!$. -/
theorem stGridWeight_diag_mul_factorial (r n : ℕ) :
    Nat.factorial n * stGridWeight r n r = Nat.factorial (n + r) := by
  induction r generalizing n with
  | zero =>
    change Nat.factorial n * 1 = Nat.factorial (n + 0)
    rw [Nat.add_zero, mul_one]
  | succ m ih =>
    change Nat.factorial n *
      ((n + 1) * stGridWeight m (n + 1) m + n * stGridWeight m n (m + 1)) =
      Nat.factorial (n + (m + 1))
    rw [stGridWeight_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero, add_zero, ← mul_assoc,
      mul_comm (Nat.factorial n) (n + 1), ← Nat.factorial_succ, ih (n + 1),
      Nat.add_right_comm n 1 m, Nat.add_assoc]

/-- Master integral coefficient expansion for $(\theta_{\mathrm{ST}})^r f$ at degree $n$. -/
theorem coeff_iterate_stTheta_eq_sum {R : Type*} [CommRing R] (r n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (((stTheta R)^[r]) f) =
      ∑ k ∈ Finset.range (r + 1), (stGridWeight r n k : R) * PowerSeries.coeff (n + k) f := by
  induction r generalizing n with
  | zero =>
    change PowerSeries.coeff n f = ∑ k ∈ Finset.range 1,
      (stGridWeight 0 n k : R) * PowerSeries.coeff (n + k) f
    rw [Finset.range_one, Finset.sum_singleton]
    change PowerSeries.coeff n f = ((1 : ℕ) : R) * PowerSeries.coeff (n + 0) f
    rw [Nat.cast_one, one_mul, Nat.add_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_stTheta, ih (n + 1), ih n,
      Finset.sum_range_succ' _ (m + 1)]
    have hsplit :
        (∑ k ∈ Finset.range (m + 1),
          (stGridWeight (m + 1) n (k + 1) : R) * PowerSeries.coeff (n + (k + 1)) f) =
        ((n + 1 : ℕ) : R) * (∑ k ∈ Finset.range (m + 1),
          (stGridWeight m (n + 1) k : R) * PowerSeries.coeff (n + 1 + k) f) +
        (n : R) * (∑ k ∈ Finset.range (m + 1),
          (stGridWeight m n (k + 1) : R) * PowerSeries.coeff (n + (k + 1)) f) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (((n + 1) * stGridWeight m (n + 1) k +
          n * stGridWeight m n (k + 1) : ℕ) : R) * PowerSeries.coeff (n + (k + 1)) f = _
      rw [show n + (k + 1) = n + 1 + k by omega]
      push_cast
      ring
    have htail :
        (n : R) * (∑ k ∈ Finset.range (m + 1),
          (stGridWeight m n (k + 1) : R) * PowerSeries.coeff (n + (k + 1)) f) +
        (stGridWeight (m + 1) n 0 : R) * PowerSeries.coeff (n + 0) f =
        (n : R) * (∑ k ∈ Finset.range (m + 1),
          (stGridWeight m n k : R) * PowerSeries.coeff (n + k) f) := by
      change _ + ((n * stGridWeight m n 0 : ℕ) : R) * PowerSeries.coeff (n + 0) f = _
      rw [Nat.cast_mul, mul_assoc, ← mul_add]
      congr 1
      rw [← Finset.sum_range_succ' (fun k =>
        (stGridWeight m n k : R) * PowerSeries.coeff (n + k) f) (m + 1),
        Finset.sum_range_succ, stGridWeight_eq_zero_of_lt (Nat.lt_succ_self m),
        Nat.cast_zero, zero_mul, add_zero]
    rw [hsplit, add_assoc, htail]

/-- Origin triangular Stirling-type weight `stJetWeight r k := stGridWeight r 0 k`. -/
def stJetWeight (r k : ℕ) : ℕ := stGridWeight r 0 k

/-- Diagonal factorial identity: the leading weight `stJetWeight r r` equals $r!$. -/
@[scoped simp]
theorem stJetWeight_diag (r : ℕ) : stJetWeight r r = Nat.factorial r := by
  have h := stGridWeight_diag_mul_factorial r 0
  rwa [Nat.factorial_zero, one_mul, zero_add] at h

/-- The $r$-th iterated Serre–Tate Gauss–Manin jet at the origin $X = 0$ ($q = 1$). -/
noncomputable def iterStJet (R : Type*) [CommRing R] (r : ℕ) (f : PowerSeries R) : R :=
  PowerSeries.constantCoeff (((stTheta R)^[r]) f)

/-- Alias for `PowerSeries.coeff r` viewed as divided-power Taylor jet extraction
$[X^r]f$ without factorial denominators. -/
noncomputable def divPowCoeff (R : Type*) [CommRing R] (r : ℕ) : PowerSeries R →ₗ[R] R :=
  PowerSeries.coeff r

/-- Applying `divPowCoeff R r` extracts `PowerSeries.coeff r f`. -/
@[scoped simp]
theorem divPowCoeff_apply {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) :
    divPowCoeff R r f = PowerSeries.coeff r f := rfl

/-- Divided-power Taylor extraction at order $r$ sends $X^r$ to $1$. -/
@[scoped simp]
theorem divPowCoeff_X_pow_self {R : Type*} [CommRing R] (r : ℕ) :
    divPowCoeff R r ((PowerSeries.X : PowerSeries R) ^ r) = 1 := by simp [divPowCoeff]

/-- At order $0$, `iterStJet R 0 f` coincides with `divPowCoeff R 0 f`. -/
@[scoped simp]
theorem iterStJet_zero {R : Type*} [CommRing R] (f : PowerSeries R) :
    iterStJet R 0 f = divPowCoeff R 0 f := by
  rw [iterStJet, Function.iterate_zero_apply, divPowCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- At order $1$, `iterStJet R 1 f` extracts `divPowCoeff R 1 f`. -/
@[scoped simp]
theorem iterStJet_one {R : Type*} [CommRing R] (f : PowerSeries R) :
    iterStJet R 1 f = divPowCoeff R 1 f := by
  rw [iterStJet, Function.iterate_one, constantCoeff_stTheta, divPowCoeff_apply]

/-- Additivity of `iterStJet R r`. -/
theorem iterStJet_add {R : Type*} [CommRing R] (r : ℕ) (f g : PowerSeries R) :
    iterStJet R r (f + g) = iterStJet R r f + iterStJet R r g := by
  simp only [iterStJet, iterate_stTheta_add, map_add]

/-- Subtraction linearity of `iterStJet R r`. -/
theorem iterStJet_sub {R : Type*} [CommRing R] (r : ℕ) (f g : PowerSeries R) :
    iterStJet R r (f - g) = iterStJet R r f - iterStJet R r g := by
  simp only [iterStJet, iterate_stTheta_sub, map_sub]

/-- On $q$-monomials $(1 + X)^m$, the $r$-th Serre–Tate jet evaluates to $m^r$. -/
@[scoped simp]
theorem iterStJet_one_add_X_pow {R : Type*} [CommRing R] (r m : ℕ) :
    iterStJet R r ((1 + PowerSeries.X : PowerSeries R) ^ m) = (m : R) ^ r := by
  rw [iterStJet, iterate_stTheta_one_add_X_pow, PowerSeries.constantCoeff_smul, map_pow,
    map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
    smul_eq_mul, mul_one]

/-- Generalised Leibniz jet formula at the Serre–Tate origin over `Finset.antidiagonal r`
with zero natural-number subtraction. -/
theorem iterStJet_mul {R : Type*} [CommRing R] (r : ℕ) (f g : PowerSeries R) :
    iterStJet R r (f * g) =
      ∑ p ∈ Finset.antidiagonal r,
        (Nat.choose r p.1 : R) * iterStJet R p.1 f * iterStJet R p.2 g := by
  rw [iterStJet, iterate_stTheta_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.constantCoeff_smul, map_mul, smul_eq_mul, ← mul_assoc]
  rfl

/-- Exact integral triangularity expressing `iterStJet R r f` in terms of `divPowCoeff`. -/
theorem iterStJet_eq_sum_divPowCoeff {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) :
    iterStJet R r f =
      ∑ k ∈ Finset.range (r + 1), (stJetWeight r k : R) * divPowCoeff R k f := by
  rw [iterStJet, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_iterate_stTheta_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zero_add, stJetWeight, divPowCoeff_apply]

/-- Leading divided-power decomposition: `iterStJet R r f` splits into $(r! : R) \cdot [X^r]f$
plus an integral combination of strictly lower divided-power Taylor coefficients $k < r$. -/
theorem iterStJet_eq_divPow_lead {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) :
    iterStJet R r f =
      (Nat.factorial r : R) * divPowCoeff R r f +
        ∑ k ∈ Finset.range r, (stJetWeight r k : R) * divPowCoeff R k f := by
  rw [iterStJet_eq_sum_divPowCoeff, Finset.sum_range_succ, stJetWeight_diag, add_comm]

/-- Evaluating `iterStJet R r` on the pure monomial $X^r$ yields $(r! : R)$. -/
@[scoped simp]
theorem iterStJet_X_pow_self {R : Type*} [CommRing R] (r : ℕ) :
    iterStJet R r ((PowerSeries.X : PowerSeries R) ^ r) = (Nat.factorial r : R) := by
  rw [iterStJet_eq_divPow_lead, divPowCoeff_X_pow_self, mul_one]
  have hlow : ∑ k ∈ Finset.range r,
      (stJetWeight r k : R) * divPowCoeff R k ((PowerSeries.X : PowerSeries R) ^ r) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [divPowCoeff_apply, PowerSeries.coeff_X_pow,
      ite_eq_right (ne_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hlow, add_zero]

/-- Higher monomials $X^m$ with $r < m$ have vanishing Serre–Tate jet of order $r$. -/
theorem iterStJet_X_pow_of_lt {R : Type*} [CommRing R] {r m : ℕ} (hrm : r < m) :
    iterStJet R r ((PowerSeries.X : PowerSeries R) ^ m) = 0 := by
  rw [iterStJet_eq_sum_divPowCoeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkm : k ≠ m := ne_of_lt (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hrm)
  rw [divPowCoeff_apply, PowerSeries.coeff_X_pow, ite_eq_right hkm, mul_zero]

/-! ### 2. Jet filtration, matrix-block period frames, and polynomial congruences -/

/-- The order-$r$ mod-$I$ Serre–Tate jet congruence ideal in $R\llbracket X \rrbracket$. -/
noncomputable def truncJetIdeal {R : Type*} [CommRing R] (I : Ideal R) (r : ℕ) :
    Ideal (PowerSeries R) :=
  ⟨⟨⟨{f : PowerSeries R | ∀ n ≤ r, PowerSeries.coeff n f ∈ I},
      fun {f g} hf hg n hn => by
        rw [map_add]
        exact I.add_mem (hf n hn) (hg n hn)⟩,
    fun n _ => by
      rw [map_zero]
      exact I.zero_mem⟩,
    fun h {f} hf n hn => by
      rw [smul_eq_mul, PowerSeries.coeff_mul]
      refine I.sum_mem fun p hp => ?_
      have hp2 : p.2 ≤ r :=
        le_trans (Nat.le_add_left p.2 p.1) (Finset.mem_antidiagonal.mp hp ▸ hn)
      exact I.mul_mem_left (PowerSeries.coeff p.1 h) (hf p.2 hp2)⟩

/-- Membership criterion for `truncJetIdeal I r`. -/
theorem mem_truncJetIdeal_iff {R : Type*} [CommRing R] {I : Ideal R} {r : ℕ}
    {f : PowerSeries R} :
    f ∈ truncJetIdeal I r ↔ ∀ n ≤ r, PowerSeries.coeff n f ∈ I := Iff.rfl

/-- Every monomial $X^{r + 1}$ lies in `truncJetIdeal I r` for any ideal $I \trianglelefteq R$. -/
theorem X_pow_succ_mem_truncJetIdeal {R : Type*} [CommRing R] (I : Ideal R) (r : ℕ) :
    (PowerSeries.X : PowerSeries R) ^ (r + 1) ∈ truncJetIdeal I r := by
  rw [mem_truncJetIdeal_iff]
  intro n hn
  rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega : n ≠ r + 1)]
  exact I.zero_mem

/-- Action of `stTheta` on the jet filtration: `f ∈ truncJetIdeal I (r + 1)` implies
`stTheta R f ∈ truncJetIdeal I r`. -/
theorem stTheta_mem_truncJetIdeal {R : Type*} [CommRing R] {I : Ideal R} {r : ℕ}
    {f : PowerSeries R} (hf : f ∈ truncJetIdeal I (r + 1)) :
    stTheta R f ∈ truncJetIdeal I r := by
  rw [mem_truncJetIdeal_iff] at hf ⊢
  intro n hn
  rw [coeff_stTheta]
  exact I.add_mem (I.mul_mem_left _ (hf (n + 1) (Nat.add_le_add_right hn 1)))
    (I.mul_mem_left _ (hf n (Nat.le_succ_of_le hn)))

/-- Abstract matrix-block period frame over $R$, packaged as a triple in
$\mathrm{GL}_a(R) \times \mathrm{GL}_b(R) \times \mathrm{GL}_a(R)$.
Its determinant character `pelPeriodScale` provides scalar unit rescalings for univariate
power-series jets; note that `ksMatrix` has rank $a$ rather than a geometric unitary
Kodaira–Spencer rank $a \cdot b$. -/
@[scoped ext]
structure PelJetFrame (R : Type*) [CommRing R] (a b : ℕ) where
  /-- First invertible matrix block $\Omega_+ \in \mathrm{GL}_a(R)$. -/
  holPeriod : Matrix.GeneralLinearGroup (Fin a) R
  /-- Second invertible matrix block $\Omega_- \in \mathrm{GL}_b(R)$. -/
  antiPeriod : Matrix.GeneralLinearGroup (Fin b) R
  /-- Third invertible matrix block $\mathrm{KS} \in \mathrm{GL}_a(R)$. -/
  ksMatrix : Matrix.GeneralLinearGroup (Fin a) R

/-- Identity PEL period frame with trivial period and Kodaira–Spencer matrices. -/
def idPelFrame (R : Type*) [CommRing R] (a b : ℕ) : PelJetFrame R a b where
  holPeriod := 1
  antiPeriod := 1
  ksMatrix := 1

/-- Change-of-basis composition of two integral PEL period frames. -/
def compPelFrame {R : Type*} [CommRing R] {a b : ℕ}
    (P₁ P₂ : PelJetFrame R a b) : PelJetFrame R a b where
  holPeriod := P₁.holPeriod * P₂.holPeriod
  antiPeriod := P₁.antiPeriod * P₂.antiPeriod
  ksMatrix := P₁.ksMatrix * P₂.ksMatrix

/-- Inverse of an integral PEL period frame via matrix-unit inversion in $\mathrm{GL}$. -/
def invPelFrame {R : Type*} [CommRing R] {a b : ℕ} (P : PelJetFrame R a b) : PelJetFrame R a b where
  holPeriod := P.holPeriod⁻¹
  antiPeriod := P.antiPeriod⁻¹
  ksMatrix := P.ksMatrix⁻¹

/-- Canonical `Inhabited` instance on `PelJetFrame R a b` witnessed by `idPelFrame`. -/
scoped instance instFrameInhabited {R : Type*} [CommRing R] {a b : ℕ} :
    Inhabited (PelJetFrame R a b) where
  default := idPelFrame R a b

/-- Group structure on `PelJetFrame R a b` under change of integral PEL basis. -/
scoped instance instFrameGroup {R : Type*} [CommRing R] {a b : ℕ} :
    Group (PelJetFrame R a b) where
  mul := compPelFrame
  one := idPelFrame R a b
  inv := invPelFrame
  mul_assoc P₁ P₂ P₃ := PelJetFrame.ext
    (mul_assoc P₁.holPeriod P₂.holPeriod P₃.holPeriod)
    (mul_assoc P₁.antiPeriod P₂.antiPeriod P₃.antiPeriod)
    (mul_assoc P₁.ksMatrix P₂.ksMatrix P₃.ksMatrix)
  one_mul P := PelJetFrame.ext (one_mul P.holPeriod) (one_mul P.antiPeriod) (one_mul P.ksMatrix)
  mul_one P := PelJetFrame.ext (mul_one P.holPeriod) (mul_one P.antiPeriod) (mul_one P.ksMatrix)
  inv_mul_cancel P := PelJetFrame.ext
    (inv_mul_cancel P.holPeriod) (inv_mul_cancel P.antiPeriod) (inv_mul_cancel P.ksMatrix)

/-- Left-inverse cancellation for `invPelFrame` and `compPelFrame`. -/
@[scoped simp]
theorem compPelFrame_inv_left {R : Type*} [CommRing R] {a b : ℕ} (P : PelJetFrame R a b) :
    compPelFrame (invPelFrame P) P = idPelFrame R a b := inv_mul_cancel P

/-- Invertible $R$-linear equivalence $(R^a) \simeq_R (R^a)$ induced by `ksMatrix`. -/
def ksLinEquiv {R : Type*} [CommRing R] {a b : ℕ} (P : PelJetFrame R a b) :
    (Fin a → R) ≃ₗ[R] (Fin a → R) :=
  (Matrix.GeneralLinearGroup.toLin P.ksMatrix).toLinearEquiv

/-- Composition law for `ksLinEquiv` under `compPelFrame`. -/
theorem ksLinEquiv_compPelFrame {R : Type*} [CommRing R] {a b : ℕ}
    (P₁ P₂ : PelJetFrame R a b) :
    ksLinEquiv (compPelFrame P₁ P₂) = (ksLinEquiv P₂).trans (ksLinEquiv P₁) := by
  ext v i
  simp [ksLinEquiv, compPelFrame, Matrix.mulVec_mulVec]

/-- Period-normalized unitary PEL weight factor
$(\det \Omega_+)^{k_+} (\det \Omega_-)^{-k_-} (\det \mathrm{KS})^r \in R^\times$. -/
def pelPeriodScale {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) : Rˣ :=
  (Matrix.GeneralLinearGroup.det P.holPeriod) ^ kPos *
    ((Matrix.GeneralLinearGroup.det P.antiPeriod)⁻¹) ^ kNeg *
    (Matrix.GeneralLinearGroup.det P.ksMatrix) ^ r

/-- On the identity PEL frame, `pelPeriodScale` is $1 \in R^\times$. -/
@[scoped simp]
theorem pelPeriodScale_idPelFrame {R : Type*} [CommRing R] (a b kPos kNeg r : ℕ) :
    pelPeriodScale (idPelFrame R a b) kPos kNeg r = 1 := by simp [pelPeriodScale, idPelFrame]

/-- Determinant cocycle law under change of integral PEL basis across `compPelFrame P₁ P₂` for
arbitrary (possibly non-commuting) matrix blocks in $\mathrm{GL}_a(R)$ and $\mathrm{GL}_b(R)$. -/
theorem pelPeriodScale_compPelFrame {R : Type*} [CommRing R] {a b : ℕ}
    (P₁ P₂ : PelJetFrame R a b) (kPos kNeg r : ℕ) :
    pelPeriodScale (compPelFrame P₁ P₂) kPos kNeg r =
      pelPeriodScale P₁ kPos kNeg r * pelPeriodScale P₂ kPos kNeg r := by
  simp only [pelPeriodScale, compPelFrame, map_mul, mul_inv, mul_pow]
  ac_rfl

/-- Bigraded weight-and-order additivity of `pelPeriodScale` for a fixed PEL frame $P$. -/
theorem pelPeriodScale_add_weights {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (k₁ k₂ l₁ l₂ r₁ r₂ : ℕ) :
    pelPeriodScale P (k₁ + k₂) (l₁ + l₂) (r₁ + r₂) =
      pelPeriodScale P k₁ l₁ r₁ * pelPeriodScale P k₂ l₂ r₂ := by
  simp only [pelPeriodScale, pow_add]
  ac_rfl

/-- Compatibility of `pelPeriodScale` with frame inversion `invPelFrame`. -/
@[scoped simp]
theorem pelPeriodScale_invPelFrame {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) :
    pelPeriodScale (invPelFrame P) kPos kNeg r = (pelPeriodScale P kPos kNeg r)⁻¹ := by
  refine mul_eq_one_iff_eq_inv.mp ?_
  rw [← pelPeriodScale_compPelFrame, compPelFrame_inv_left, pelPeriodScale_idPelFrame]

/-- Normalized Arakelov–Gauss–Manin jet evaluation scaling `iterStJet R r f` by the unit inverse
`((pelPeriodScale P kPos kNeg r)⁻¹ : Rˣ).val`. -/
noncomputable def normGaussManinJet {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (f : PowerSeries R) : R :=
  ((pelPeriodScale P kPos kNeg r)⁻¹ : Rˣ).val * iterStJet R r f

/-- Normalized divided-power Taylor jet evaluation scaling `divPowCoeff R r f` by
`((pelPeriodScale P kPos kNeg r)⁻¹ : Rˣ).val`. -/
noncomputable def normDivPowJet {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (f : PowerSeries R) : R :=
  ((pelPeriodScale P kPos kNeg r)⁻¹ : Rˣ).val * divPowCoeff R r f

/-- Subtraction linearity of `normGaussManinJet`. -/
theorem normGaussManinJet_sub {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (f g : PowerSeries R) :
    normGaussManinJet P kPos kNeg r (f - g) =
      normGaussManinJet P kPos kNeg r f - normGaussManinJet P kPos kNeg r g := by
  rw [normGaussManinJet, normGaussManinJet, normGaussManinJet, iterStJet_sub, mul_sub]

/-- Subtraction linearity of `normDivPowJet`. -/
theorem normDivPowJet_sub {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (f g : PowerSeries R) :
    normDivPowJet P kPos kNeg r (f - g) =
      normDivPowJet P kPos kNeg r f - normDivPowJet P kPos kNeg r g := by
  rw [normDivPowJet, normDivPowJet, normDivPowJet, map_sub, mul_sub]

/-- Contravariant transformation law for `normGaussManinJet` under `compPelFrame P₁ P₂`. -/
theorem normGaussManinJet_compPelFrame {R : Type*} [CommRing R] {a b : ℕ}
    (P₁ P₂ : PelJetFrame R a b) (kPos kNeg r : ℕ) (f : PowerSeries R) :
    normGaussManinJet (compPelFrame P₁ P₂) kPos kNeg r f =
      ((pelPeriodScale P₂ kPos kNeg r)⁻¹ : Rˣ).val * normGaussManinJet P₁ kPos kNeg r f := by
  rw [normGaussManinJet, normGaussManinJet, pelPeriodScale_compPelFrame, mul_inv,
    Units.val_mul, mul_comm (((pelPeriodScale P₁ kPos kNeg r)⁻¹ : Rˣ).val), mul_assoc]

/-- **Bilinear Period-Normalized Gauss–Manin Leibniz Formula** across additive weights
$(k_1 + k_2, l_1 + l_2)$ and antidiagonal jet orders. -/
theorem normGaussManinJet_mul {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (k₁ k₂ l₁ l₂ r : ℕ) (f g : PowerSeries R) :
    normGaussManinJet P (k₁ + k₂) (l₁ + l₂) r (f * g) =
      ∑ p ∈ Finset.antidiagonal r, (Nat.choose r p.1 : R) *
        normGaussManinJet P k₁ l₁ p.1 f * normGaussManinJet P k₂ l₂ p.2 g := by
  rw [normGaussManinJet, iterStJet_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pelPeriodScale_add_weights, mul_inv, Units.val_mul,
    normGaussManinJet, normGaussManinJet]
  ring

/-- **Bilinear Period-Normalized Divided-Power Product Formula** across additive weights. -/
theorem normDivPowJet_mul {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (k₁ k₂ l₁ l₂ r : ℕ) (f g : PowerSeries R) :
    normDivPowJet P (k₁ + k₂) (l₁ + l₂) r (f * g) =
      ∑ p ∈ Finset.antidiagonal r,
        normDivPowJet P k₁ l₁ p.1 f * normDivPowJet P k₂ l₂ p.2 g := by
  rw [normDivPowJet, divPowCoeff_apply, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pelPeriodScale_add_weights, mul_inv, Units.val_mul,
    normDivPowJet, normDivPowJet, divPowCoeff_apply, divPowCoeff_apply]
  ring

/-- Elementary ideal-membership normalization `iterStJet R r f ∈ L ↔ iterStJet R r f • 1 ∈ L`. -/
theorem iterStJet_mem_ideal_iff_smul_one {R : Type*} [CommRing R] (L : Ideal R) (r : ℕ)
    (f : PowerSeries R) :
    iterStJet R r f ∈ L ↔ iterStJet R r f • (1 : R) ∈ L := by rw [smul_eq_mul, mul_one]

/-- Scaling by any unit $u \in R^\times$ preserves membership in every $R$-submodule
$\Lambda \le M$. -/
theorem units_smul_mem_submodule_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Rˣ) (Λ : Submodule R M) (v : M) :
    u.val • v ∈ Λ ↔ v ∈ Λ := by
  constructor
  · intro hmem
    have hback := Λ.smul_mem (u⁻¹ : Rˣ).val hmem
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hback
  · exact fun hmem => Λ.smul_mem u.val hmem

/-- Multiplying by any unit $u \in R^\times$ preserves membership in every ideal
$L \trianglelefteq R$. -/
theorem units_mul_mem_ideal_iff {R : Type*} [CommRing R] (u : Rˣ) (L : Ideal R) (x : R) :
    u.val * x ∈ L ↔ x ∈ L := by
  have h := units_smul_mem_submodule_iff u L x
  rwa [smul_eq_mul] at h

/-- Submodule lattice invariance under `pelPeriodScale`: scaling by the inverse period unit
preserves membership in every $R$-submodule $\Lambda \le M$. -/
theorem pelPeriodScale_smul_mem_submodule_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {a b : ℕ} (P : PelJetFrame R a b) (kPos kNeg r : ℕ)
    (Λ : Submodule R M) (v : M) :
    ((pelPeriodScale P kPos kNeg r)⁻¹ : Rˣ).val • v ∈ Λ ↔ v ∈ Λ :=
  units_smul_mem_submodule_iff (pelPeriodScale P kPos kNeg r)⁻¹ Λ v

/-- Unit-rescaling ideal invariance (iterated Serre–Tate jet form): for every ideal
$L \trianglelefteq R$, `normGaussManinJet P kPos kNeg r f ∈ L` holds if and only if
`iterStJet R r f ∈ L`. -/
theorem normGaussManinJet_mem_ideal_iff {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (L : Ideal R) (f : PowerSeries R) :
    normGaussManinJet P kPos kNeg r f ∈ L ↔ iterStJet R r f ∈ L :=
  units_mul_mem_ideal_iff (pelPeriodScale P kPos kNeg r)⁻¹ L (iterStJet R r f)

/-- Unit-rescaling ideal invariance (divided-power form): for every ideal $L \trianglelefteq R$,
`normDivPowJet P kPos kNeg r f ∈ L` holds if and only if `divPowCoeff R r f ∈ L`. -/
theorem normDivPowJet_mem_ideal_iff {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (L : Ideal R) (f : PowerSeries R) :
    normDivPowJet P kPos kNeg r f ∈ L ↔ divPowCoeff R r f ∈ L :=
  units_mul_mem_ideal_iff (pelPeriodScale P kPos kNeg r)⁻¹ L (divPowCoeff R r f)

/-- Leading congruence between normalized Gauss–Manin jets and normalized divided-power jets when
lower Taylor coefficients $k < r$ lie in $L \trianglelefteq R$. -/
theorem normGaussManinJet_sub_fac_divPow_mem {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (L : Ideal R) (f : PowerSeries R)
    (hlow : ∀ k < r, divPowCoeff R k f ∈ L) :
    normGaussManinJet P kPos kNeg r f -
      (Nat.factorial r : R) * normDivPowJet P kPos kNeg r f ∈ L := by
  have hdiff : normGaussManinJet P kPos kNeg r f -
      (Nat.factorial r : R) * normDivPowJet P kPos kNeg r f =
      ((pelPeriodScale P kPos kNeg r)⁻¹ : Rˣ).val *
        (∑ k ∈ Finset.range r, (stJetWeight r k : R) * divPowCoeff R k f) := by
    rw [normGaussManinJet, normDivPowJet, iterStJet_eq_divPow_lead]
    ring
  rw [hdiff]
  exact L.mul_mem_left _ (L.sum_mem fun k hk => L.mul_mem_left _ (hlow k (Finset.mem_range.mp hk)))

/-- Small-order equivalence ($r!$ invertible in $R$, e.g. $r < p$ over $p$-adic rings): if lower
coefficients $k < r$ lie in $L$ and $(r! : R)$ is a unit, then `normGaussManinJet` lies in $L$
if and only if `normDivPowJet` lies in $L$. -/
theorem normGaussManinJet_iff_divPow_of_unit {R : Type*} [CommRing R]
    {a b : ℕ} (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (L : Ideal R) (f : PowerSeries R)
    (hlow : ∀ k < r, divPowCoeff R k f ∈ L) (hunit : IsUnit (Nat.factorial r : R)) :
    normGaussManinJet P kPos kNeg r f ∈ L ↔ normDivPowJet P kPos kNeg r f ∈ L := by
  have hrel := normGaussManinJet_sub_fac_divPow_mem P kPos kNeg r L f hlow
  rcases hunit with ⟨u, hu⟩
  constructor
  · intro hgm
    have hfac : (Nat.factorial r : R) * normDivPowJet P kPos kNeg r f ∈ L := by
      have hsub := L.sub_mem hgm hrel
      rwa [sub_sub_cancel] at hsub
    rw [← hu] at hfac
    have hinv := L.mul_mem_left (u⁻¹ : Rˣ).val hfac
    rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hinv
  · intro hdp
    have hsum := L.add_mem hrel (L.mul_mem_left (Nat.factorial r : R) hdp)
    rwa [sub_add_cancel] at hsum

/-- Mod-$I$ finite-order Serre–Tate jet congruence under degree-$r$ coefficient congruence. -/
theorem iterStJet_sub_mem_of_coeff {R : Type*} [CommRing R] (I : Ideal R) (r : ℕ)
    {f g : PowerSeries R} (hfg : ∀ n ≤ r, PowerSeries.coeff n (f - g) ∈ I) :
    iterStJet R r f - iterStJet R r g ∈ I := by
  rw [← iterStJet_sub, iterStJet_eq_sum_divPowCoeff]
  exact I.sum_mem fun k hk => I.mul_mem_left _ (hfg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Mod-$I$ normalized Gauss–Manin jet congruence under degree-$r$ coefficient congruence. -/
theorem normGaussManinJet_sub_mem_of_coeff {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (I : Ideal R) {f g : PowerSeries R}
    (hfg : ∀ n ≤ r, PowerSeries.coeff n (f - g) ∈ I) :
    normGaussManinJet P kPos kNeg r f - normGaussManinJet P kPos kNeg r g ∈ I := by
  rw [← normGaussManinJet_sub, normGaussManinJet_mem_ideal_iff, iterStJet_sub]
  exact iterStJet_sub_mem_of_coeff I r hfg

/-- Mod-$I$ normalized divided-power jet congruence under degree-$r$ coefficient congruence. -/
theorem normDivPowJet_sub_mem_of_coeff {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (I : Ideal R) {f g : PowerSeries R}
    (hfg : ∀ n ≤ r, PowerSeries.coeff n (f - g) ∈ I) :
    normDivPowJet P kPos kNeg r f - normDivPowJet P kPos kNeg r g ∈ I := by
  rw [← normDivPowJet_sub, normDivPowJet_mem_ideal_iff, divPowCoeff_apply]
  exact hfg r (le_refl r)

/-- Polynomial differential operator $Q(\theta_{\mathrm{ST}}) : R\llbracket X \rrbracket \to_R
R\llbracket X \rrbracket$ attached to $Q \in R[T]$. -/
noncomputable def stPolyOp (R : Type*) [CommRing R] (Q : Polynomial R) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := Q.sum fun e c => c • (((stTheta R)^[e]) f)
  map_add' f g := by
    simp only [Polynomial.sum_def, iterate_stTheta_add, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Polynomial.sum_def, iterate_stTheta_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Monomial specialization: for $Q(T) = T^r$, `stPolyOp R (Polynomial.X ^ r)` equals
`((stTheta R)^[r])`. -/
theorem stPolyOp_X_pow {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) :
    stPolyOp R (Polynomial.X ^ r) f = ((stTheta R)^[r]) f := by
  change ((Polynomial.X ^ r : Polynomial R).sum fun e c => c • (((stTheta R)^[e]) f)) = _
  rw [Polynomial.X_pow_eq_monomial, Polynomial.sum_monomial_index, one_smul]
  exact zero_smul R _

/-- Multiplicativity of polynomial Serre–Tate differential operators:
$(P \cdot Q)(\theta_{\mathrm{ST}}) f = P(\theta_{\mathrm{ST}})(Q(\theta_{\mathrm{ST}}) f)$. -/
theorem stPolyOp_mul {R : Type*} [CommRing R] (P Q : Polynomial R) (f : PowerSeries R) :
    stPolyOp R (P * Q) f = stPolyOp R P (stPolyOp R Q f) := by
  have hadd : ∀ (A B : Polynomial R) (h : PowerSeries R),
      stPolyOp R (A + B) h = stPolyOp R A h + stPolyOp R B h := fun A B h => by
    change ((A + B).sum fun e c => c • (((stTheta R)^[e]) h)) = _
    exact Polynomial.sum_add_index A B _ (fun _ => zero_smul R _) (fun _ c₁ c₂ => add_smul c₁ c₂ _)
  have hmon : ∀ (r : ℕ) (c : R) (h : PowerSeries R),
      stPolyOp R (Polynomial.monomial r c) h = c • (((stTheta R)^[r]) h) := fun r c h => by
    change ((Polynomial.monomial r c).sum fun e a => a • (((stTheta R)^[e]) h)) = _
    rw [Polynomial.sum_monomial_index]
    exact zero_smul R _
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => rw [add_mul, hadd, hadd, ih₁, ih₂]
  | monomial r c =>
    rw [hmon]
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ihQ₁ ihQ₂ =>
      rw [mul_add, hadd, ihQ₁, ihQ₂, hadd, iterate_stTheta_add, smul_add]
    | monomial s d =>
      rw [Polynomial.monomial_mul_monomial, hmon, hmon, iterate_stTheta_smul,
        Function.iterate_add_apply, smul_smul]

/-- Spectral evaluation of $Q(\theta_{\mathrm{ST}})$ on $q$-monomials $(1 + X)^m$. -/
theorem stPolyOp_one_add_X_pow {R : Type*} [CommRing R] (Q : Polynomial R) (m : ℕ) :
    stPolyOp R Q ((1 + PowerSeries.X : PowerSeries R) ^ m) =
      (Q.eval (m : R)) • (1 + PowerSeries.X : PowerSeries R) ^ m := by
  change (Q.sum fun e c => c • (((stTheta R)^[e]) ((1 + PowerSeries.X : PowerSeries R) ^ m))) = _
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [iterate_stTheta_one_add_X_pow, smul_smul]

/-- Finite Serre–Tate $q$-expansion $\sum_{m \in s} c_m (1 + X)^m \in R\llbracket X \rrbracket$. -/
noncomputable def qFinSeries (R : Type*) [CommRing R] (s : Finset ℕ) (c : ℕ → R) :
    PowerSeries R :=
  ∑ m ∈ s, c m • (1 + PowerSeries.X : PowerSeries R) ^ m

/-- Evaluating `qFinSeries R s c` at $X = 0$ sums the coefficients over $s$. -/
@[scoped simp]
theorem constantCoeff_qFinSeries {R : Type*} [CommRing R] (s : Finset ℕ) (c : ℕ → R) :
    PowerSeries.constantCoeff (qFinSeries R s c) = ∑ m ∈ s, c m := by
  rw [qFinSeries, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PowerSeries.constantCoeff_smul, map_pow, map_add, PowerSeries.constantCoeff_one,
    PowerSeries.constantCoeff_X, add_zero, one_pow, smul_eq_mul, mul_one]

/-- Exact spectral formula at $X = 0$: evaluating $Q(\theta_{\mathrm{ST}})$ on
$\sum_{m \in s} c_m (1 + X)^m$ at $X = 0$ yields $\sum_{m \in s} c_m Q(m)$. -/
theorem constantCoeff_stPolyOp_qFinSeries {R : Type*} [CommRing R] (Q : Polynomial R)
    (s : Finset ℕ) (c : ℕ → R) :
    PowerSeries.constantCoeff (stPolyOp R Q (qFinSeries R s c)) =
      ∑ m ∈ s, c m * Q.eval (m : R) := by
  rw [qFinSeries, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, stPolyOp_one_add_X_pow, PowerSeries.constantCoeff_smul,
    PowerSeries.constantCoeff_smul, map_pow, map_add, PowerSeries.constantCoeff_one,
    PowerSeries.constantCoeff_X, add_zero, one_pow, smul_eq_mul, smul_eq_mul, mul_one]

/-- Period-normalized polynomial Gauss–Manin jet evaluation scaling
`PowerSeries.constantCoeff (stPolyOp R Q f)` by `(pelPeriodScale P kPos kNeg r)⁻¹`. -/
noncomputable def normPolyJet {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (Q : Polynomial R) (f : PowerSeries R) : R :=
  ((pelPeriodScale P kPos kNeg r)⁻¹ : Rˣ).val * PowerSeries.constantCoeff (stPolyOp R Q f)

/-- Specialization of `normPolyJet` at $Q(T) = T^r$ recovers `normGaussManinJet`. -/
@[scoped simp]
theorem normPolyJet_X_pow_eq {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (f : PowerSeries R) :
    normPolyJet P kPos kNeg r (Polynomial.X ^ r) f = normGaussManinJet P kPos kNeg r f := by
  rw [normPolyJet, stPolyOp_X_pow, normGaussManinJet, iterStJet]

/-- Ideal invariance for `normPolyJet` under unit rescaling. -/
theorem normPolyJet_mem_ideal_iff {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (I : Ideal R) (Q : Polynomial R)
    (f : PowerSeries R) :
    normPolyJet P kPos kNeg r Q f ∈ I ↔
      PowerSeries.constantCoeff (stPolyOp R Q f) ∈ I :=
  units_mul_mem_ideal_iff (pelPeriodScale P kPos kNeg r)⁻¹ I
    (PowerSeries.constantCoeff (stPolyOp R Q f))

/-- Polynomial jet congruence: whenever $Q(m) \in I$ for all $m \in s$, both the raw and
period-rescaled polynomial jets of $\sum_{m \in s} c_m (1 + X)^m$ lie in $I$. -/
theorem normPolyJet_qFinSeries_mem_ideal {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelJetFrame R a b) (kPos kNeg r : ℕ) (I : Ideal R) (Q : Polynomial R)
    (s : Finset ℕ) (c : ℕ → R) (hQ : ∀ m ∈ s, Q.eval (m : R) ∈ I) :
    PowerSeries.constantCoeff (stPolyOp R Q (qFinSeries R s c)) ∈ I ∧
      normPolyJet P kPos kNeg r Q (qFinSeries R s c) ∈ I := by
  have hraw : PowerSeries.constantCoeff (stPolyOp R Q (qFinSeries R s c)) ∈ I := by
    rw [constantCoeff_stPolyOp_qFinSeries]
    exact I.sum_mem fun m hm => I.mul_mem_left (c m) (hQ m hm)
  exact ⟨hraw, (normPolyJet_mem_ideal_iff P kPos kNeg r I Q (qFinSeries R s c)).mpr hraw⟩

/-- Mod-$9$ cubic Kummer congruence over the Artinian Witt-type ring $\mathbb{Z}/9\mathbb{Z}$:
for any PEL frame $P$ and finite $q$-expansion, the normalized Kummer jet for $Q(T) = T^3 - T$
lies in $(3) \trianglelefteq \mathbb{Z}/9\mathbb{Z}$. -/
theorem kummer_cubic_jet_mem_span_three {a b : ℕ}
    (P : PelJetFrame (ZMod 9) a b) (kPos kNeg r : ℕ) (s : Finset ℕ) (c : ℕ → ZMod 9) :
    normPolyJet P kPos kNeg r (Polynomial.X ^ 3 - Polynomial.X)
      (qFinSeries (ZMod 9) s c) ∈ Ideal.span {(3 : ZMod 9)} := by
  refine (normPolyJet_qFinSeries_mem_ideal P kPos kNeg r
    (Ideal.span {(3 : ZMod 9)}) (Polynomial.X ^ 3 - Polynomial.X) s c ?_).2
  intro m _
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Ideal.mem_span_singleton]
  generalize (m : ZMod 9) = x
  fin_cases x
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-! ### 3. Truncated divided-power Cauchy convolution and Arakelov jet height bounds -/

/-- Divided-power Cauchy convolution $(u \star v)_n = \sum_{(i, j) \in \mathrm{antidiag}(n)}
u_i v_j$ over any commutative semiring $R$. -/
def cauchyConv {R : Type*} [CommSemiring R] (u v : ℕ → R) (n : ℕ) : R :=
  ∑ p ∈ Finset.antidiagonal n, u p.1 * v p.2

/-- Exact match between `PowerSeries.coeff n (f * g)` and `cauchyConv`. -/
@[scoped simp]
theorem coeff_mul_eq_cauchyConv {R : Type*} [CommSemiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      cauchyConv (fun k => PowerSeries.coeff k f) (fun k => PowerSeries.coeff k g) n :=
  PowerSeries.coeff_mul n f g

/-- Commutativity of Cauchy convolution over any commutative semiring $R$. -/
theorem cauchyConv_comm {R : Type*} [CommSemiring R] (u v : ℕ → R) (n : ℕ) :
    cauchyConv u v n = cauchyConv v u n := by
  rw [cauchyConv, cauchyConv, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => mul_comm (u p.2) (v p.1)

/-- Associativity of Cauchy convolution via `PowerSeries.mk` multiplication. -/
theorem cauchyConv_assoc {R : Type*} [CommSemiring R] (u v w : ℕ → R) (n : ℕ) :
    cauchyConv (cauchyConv u v) w n = cauchyConv u (cauchyConv v w) n := by
  simpa using congrArg (PowerSeries.coeff n)
    (mul_assoc (PowerSeries.mk u) (PowerSeries.mk v) (PowerSeries.mk w))

/-- Truncated $L^1$ divided-power Cauchy jet height $\sum_{n=0}^N |v_n| \in \mathbb{Q}$. -/
def jetL1Height (v : ℕ → ℚ) (N : ℕ) : ℚ := ∑ n ∈ Finset.range (N + 1), |v n|

/-- Non-negativity of `jetL1Height`. -/
theorem jetL1Height_nonneg (v : ℕ → ℚ) (N : ℕ) : 0 ≤ jetL1Height v N :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Faithfulness up to truncation order $N$: `jetL1Height v N = 0 ↔ ∀ n ≤ N, v n = 0`. -/
theorem jetL1Height_eq_zero_iff (v : ℕ → ℚ) (N : ℕ) :
    jetL1Height v N = 0 ↔ ∀ n ≤ N, v n = 0 := by
  rw [jetL1Height, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ⟨fun h n hn => abs_eq_zero.mp (h n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))),
    fun h n hn => abs_eq_zero.mpr (h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))⟩

/-- Monotonicity of `jetL1Height` with respect to truncation degree $M \le N$. -/
theorem jetL1Height_mono (v : ℕ → ℚ) {M N : ℕ} (hMN : M ≤ N) :
    jetL1Height v M ≤ jetL1Height v N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hMN 1))
    (fun _ _ _ => abs_nonneg _)

/-- Triangle inequality for `jetL1Height`. -/
theorem jetL1Height_add_le (u v : ℕ → ℚ) (N : ℕ) :
    jetL1Height (fun n => u n + v n) N ≤ jetL1Height u N + jetL1Height v N := by
  rw [jetL1Height, jetL1Height, jetL1Height, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => abs_add_le (u n) (v n)

/-- Scalar homogeneity of `jetL1Height`. -/
theorem jetL1Height_smul (c : ℚ) (v : ℕ → ℚ) (N : ℕ) :
    jetL1Height (fun n => c * v n) N = |c| * jetL1Height v N := by
  rw [jetL1Height, jetL1Height, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => abs_mul c (v n)

private theorem pairwiseDisjoint_antidiagonal (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) Finset.antidiagonal := by
  intro m _ n _ hmn
  change Disjoint (Finset.antidiagonal m) (Finset.antidiagonal n)
  rw [Finset.disjoint_left]
  exact fun p hpm hpn => hmn ((Finset.mem_antidiagonal.mp hpm).symm.trans
    (Finset.mem_antidiagonal.mp hpn))

private theorem biUnion_antidiagonal_subset_product (N : ℕ) :
    (Finset.range (N + 1)).biUnion Finset.antidiagonal ⊆
      Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hpn⟩
  rw [Finset.mem_range] at hn
  rw [Finset.mem_antidiagonal] at hpn
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨by omega, by omega⟩

/-- Submultiplicativity of `jetL1Height` under `cauchyConv`. -/
theorem jetL1Height_cauchyConv_le (u v : ℕ → ℚ) (N : ℕ) :
    jetL1Height (cauchyConv u v) N ≤ jetL1Height u N * jetL1Height v N := by
  calc
    jetL1Height (cauchyConv u v) N ≤
        ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal n, |u p.1| * |v p.2| :=
      Finset.sum_le_sum fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun _ _ => le_of_eq (abs_mul _ _))
    _ = ∑ p ∈ (Finset.range (N + 1)).biUnion Finset.antidiagonal, |u p.1| * |v p.2| :=
      (Finset.sum_biUnion (pairwiseDisjoint_antidiagonal N)).symm
    _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), |u p.1| * |v p.2| :=
      Finset.sum_le_sum_of_subset_of_nonneg (biUnion_antidiagonal_subset_product N)
        (fun p _ _ => mul_nonneg (abs_nonneg (u p.1)) (abs_nonneg (v p.2)))
    _ = jetL1Height u N * jetL1Height v N := by
      rw [jetL1Height, jetL1Height, Finset.sum_mul_sum, ← Finset.sum_product']

/-- **Submultiplicativity of Divided-Power Arakelov Jet Heights** on `PowerSeries ℚ`. -/
theorem jetL1Height_mul_le (f g : PowerSeries ℚ) (N : ℕ) :
    jetL1Height (fun n => PowerSeries.coeff n (f * g)) N ≤
      jetL1Height (fun n => PowerSeries.coeff n f) N *
        jetL1Height (fun n => PowerSeries.coeff n g) N := by
  have heq : (fun n => PowerSeries.coeff n (f * g)) =
      cauchyConv (fun k => PowerSeries.coeff k f) (fun k => PowerSeries.coeff k g) :=
    funext fun n => coeff_mul_eq_cauchyConv f g n
  rw [heq]
  exact jetL1Height_cauchyConv_le _ _ N

/-- Exact multiplicativity of `jetL1Height` on non-negative finite-degree power series when
$\mathrm{deg}_f + \mathrm{deg}_g \le N$. -/
theorem jetL1Height_mul_eq_of_nonneg (f g : PowerSeries ℚ) (degF degG N : ℕ)
    (hf_nonneg : ∀ n, 0 ≤ PowerSeries.coeff n f) (hg_nonneg : ∀ n, 0 ≤ PowerSeries.coeff n g)
    (hf_deg : ∀ n, degF < n → PowerSeries.coeff n f = 0)
    (hg_deg : ∀ n, degG < n → PowerSeries.coeff n g = 0) (hdeg : degF + degG ≤ N) :
    jetL1Height (fun n => PowerSeries.coeff n (f * g)) N =
      jetL1Height (fun n => PowerSeries.coeff n f) N *
        jetL1Height (fun n => PowerSeries.coeff n g) N := by
  have hprod_nonneg : ∀ n, 0 ≤ PowerSeries.coeff n (f * g) := fun n => by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hf_nonneg p.1) (hg_nonneg p.2)
  have hlhs : jetL1Height (fun n => PowerSeries.coeff n (f * g)) N =
      ∑ p ∈ (Finset.range (N + 1)).biUnion Finset.antidiagonal,
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g := by
    rw [jetL1Height, Finset.sum_biUnion (pairwiseDisjoint_antidiagonal N)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [abs_of_nonneg (hprod_nonneg n), PowerSeries.coeff_mul]
  have hf_abs : jetL1Height (fun n => PowerSeries.coeff n f) N =
      ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n f :=
    Finset.sum_congr rfl fun n _ => abs_of_nonneg (hf_nonneg n)
  have hg_abs : jetL1Height (fun n => PowerSeries.coeff n g) N =
      ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n g :=
    Finset.sum_congr rfl fun n _ => abs_of_nonneg (hg_nonneg n)
  rw [hlhs, hf_abs, hg_abs, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_subset (biUnion_antidiagonal_subset_product N) fun p _ hp_not => ?_
  have hgt : N < p.1 + p.2 := by
    by_contra hnot
    exact hp_not (Finset.mem_biUnion.mpr ⟨p.1 + p.2,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hnot)),
      Finset.mem_antidiagonal.mpr rfl⟩)
  by_cases hp1 : degF < p.1
  · rw [hf_deg p.1 hp1, zero_mul]
  · rw [hg_deg p.2 (by omega), mul_zero]

/-- Arakelov Cauchy derivative growth inequality for `stTheta ℚ` at order $N$. -/
theorem jetL1Height_stTheta_le (f : PowerSeries ℚ) (N : ℕ) :
    jetL1Height (fun n => PowerSeries.coeff n (stTheta ℚ f)) N ≤
      (2 * ((N + 1 : ℕ) : ℚ)) * jetL1Height (fun n => PowerSeries.coeff n f) (N + 1) := by
  have hterm : jetL1Height (fun n => PowerSeries.coeff n (stTheta ℚ f)) N ≤
      ((N + 1 : ℕ) : ℚ) * (∑ n ∈ Finset.range (N + 1), |PowerSeries.coeff (n + 1) f|) +
      ((N + 1 : ℕ) : ℚ) * jetL1Height (fun n => PowerSeries.coeff n f) N := by
    rw [jetL1Height, jetL1Height, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_range] at hn
    have hn1 : ((n + 1 : ℕ) : ℚ) ≤ ((N + 1 : ℕ) : ℚ) := by exact_mod_cast hn
    have hn0 : (n : ℚ) ≤ ((N + 1 : ℕ) : ℚ) := by exact_mod_cast le_of_lt hn
    have hc1 : |((n + 1 : ℕ) : ℚ)| = ((n + 1 : ℕ) : ℚ) := abs_of_nonneg (Nat.cast_nonneg (n + 1))
    have hc0 : |(n : ℚ)| = (n : ℚ) := abs_of_nonneg (Nat.cast_nonneg n)
    have hcoeff : |PowerSeries.coeff n (stTheta ℚ f)| ≤
        ((n + 1 : ℕ) : ℚ) * |PowerSeries.coeff (n + 1) f| +
          (n : ℚ) * |PowerSeries.coeff n f| := by
      rw [coeff_stTheta]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, hc1, hc0]
    have hb1 := mul_le_mul_of_nonneg_right hn1 (abs_nonneg (PowerSeries.coeff (n + 1) f))
    have hb0 := mul_le_mul_of_nonneg_right hn0 (abs_nonneg (PowerSeries.coeff n f))
    linarith
  have hshift : (∑ n ∈ Finset.range (N + 1), |PowerSeries.coeff (n + 1) f|) ≤
      jetL1Height (fun n => PowerSeries.coeff n f) (N + 1) := by
    rw [jetL1Height, Finset.sum_range_succ' (fun k => |PowerSeries.coeff k f|) (N + 1)]
    linarith [abs_nonneg (PowerSeries.coeff 0 f)]
  have hbase := jetL1Height_mono (fun n => PowerSeries.coeff n f) (Nat.le_add_right N 1)
  have hpos : (0 : ℚ) ≤ ((N + 1 : ℕ) : ℚ) := Nat.cast_nonneg (N + 1)
  nlinarith

/-- Iterated Arakelov Cauchy jet bound for $r$-fold Serre–Tate differentiation on
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem jetL1Height_iterate_stTheta_le (r : ℕ) (f : PowerSeries ℚ) (N : ℕ) :
    jetL1Height (fun n => PowerSeries.coeff n (((stTheta ℚ)^[r]) f)) N ≤
      (2 * ((N + r : ℕ) : ℚ)) ^ r *
        jetL1Height (fun n => PowerSeries.coeff n f) (N + r) := by
  induction r generalizing N with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul, Nat.add_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 := jetL1Height_stTheta_le (((stTheta ℚ)^[m]) f) N
    have h2 := ih (N + 1)
    rw [show N + 1 + m = N + (m + 1) by omega] at h2
    have hfac_le : 2 * ((N + 1 : ℕ) : ℚ) ≤ 2 * ((N + (m + 1) : ℕ) : ℚ) := by
      have hnat : ((N + 1 : ℕ) : ℚ) ≤ ((N + (m + 1) : ℕ) : ℚ) := by
        exact_mod_cast (by omega : N + 1 ≤ N + (m + 1))
      linarith
    have hpow_nonneg : (0 : ℚ) ≤ (2 * ((N + (m + 1) : ℕ) : ℚ)) ^ m *
        jetL1Height (fun n => PowerSeries.coeff n f) (N + (m + 1)) :=
      mul_nonneg (pow_nonneg (by positivity) m) (jetL1Height_nonneg _ _)
    calc
      jetL1Height (fun n => PowerSeries.coeff n (stTheta ℚ (((stTheta ℚ)^[m]) f))) N ≤
          (2 * ((N + 1 : ℕ) : ℚ)) *
            jetL1Height (fun n => PowerSeries.coeff n (((stTheta ℚ)^[m]) f)) (N + 1) := h1
      _ ≤ (2 * ((N + 1 : ℕ) : ℚ)) * ((2 * ((N + (m + 1) : ℕ) : ℚ)) ^ m *
            jetL1Height (fun n => PowerSeries.coeff n f) (N + (m + 1))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (2 * ((N + (m + 1) : ℕ) : ℚ)) * ((2 * ((N + (m + 1) : ℕ) : ℚ)) ^ m *
            jetL1Height (fun n => PowerSeries.coeff n f) (N + (m + 1))) :=
        mul_le_mul_of_nonneg_right hfac_le hpow_nonneg
      _ = (2 * ((N + (m + 1) : ℕ) : ℚ)) ^ (m + 1) *
            jetL1Height (fun n => PowerSeries.coeff n f) (N + (m + 1)) := by
        rw [← mul_assoc, ← pow_succ']

/-! ### 4. Rank-two Artinian ground producers and sharpness obstructions -/

/-- Entrywise equality criterion for $2 \times 2$ matrices indexed by `Fin 2`. -/
theorem matTwoEq {R : Type*} (A B : Matrix (Fin 2) (Fin 2) R) (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- First non-diagonal ground matrix in $\mathrm{GL}_2(\mathbb{Z}/9\mathbb{Z})$. -/
def glMat9a : Matrix.GeneralLinearGroup (Fin 2) (ZMod 9) :=
  ⟨Matrix.of ![![1, 1], ![0, 2]], Matrix.of ![![1, 4], ![0, 5]],
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide),
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide)⟩

/-- Second non-diagonal ground matrix in $\mathrm{GL}_2(\mathbb{Z}/9\mathbb{Z})$. -/
def glMat9b : Matrix.GeneralLinearGroup (Fin 2) (ZMod 9) :=
  ⟨Matrix.of ![![2, 1], ![3, 1]], Matrix.of ![![8, 1], ![3, 7]],
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide),
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide)⟩

/-- Third non-diagonal ground matrix in $\mathrm{GL}_2(\mathbb{Z}/9\mathbb{Z})$. -/
def glMat9c : Matrix.GeneralLinearGroup (Fin 2) (ZMod 9) :=
  ⟨Matrix.of ![![5, 1], ![1, 1]], Matrix.of ![![7, 2], ![2, 8]],
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide),
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide)⟩

/-- First closed signature-$(2, 2)$ PEL period frame over $\mathbb{Z}/9\mathbb{Z}$. -/
def pelFrame9a : PelJetFrame (ZMod 9) 2 2 := ⟨glMat9a, glMat9b, glMat9c⟩

/-- Second closed signature-$(2, 2)$ PEL period frame over $\mathbb{Z}/9\mathbb{Z}$. -/
def pelFrame9b : PelJetFrame (ZMod 9) 2 2 := ⟨glMat9b, glMat9c, glMat9a⟩

/-- First non-diagonal ground matrix in $\mathrm{GL}_2(\mathbb{Z}/25\mathbb{Z})$. -/
def glMat25a : Matrix.GeneralLinearGroup (Fin 2) (ZMod 25) :=
  ⟨Matrix.of ![![1, 1], ![0, 2]], Matrix.of ![![1, 12], ![0, 13]],
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide),
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide)⟩

/-- Second non-diagonal ground matrix in $\mathrm{GL}_2(\mathbb{Z}/25\mathbb{Z})$. -/
def glMat25b : Matrix.GeneralLinearGroup (Fin 2) (ZMod 25) :=
  ⟨Matrix.of ![![2, 1], ![5, 3]], Matrix.of ![![3, 24], ![20, 2]],
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide),
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide)⟩

/-- Third non-diagonal ground matrix in $\mathrm{GL}_2(\mathbb{Z}/25\mathbb{Z})$. -/
def glMat25c : Matrix.GeneralLinearGroup (Fin 2) (ZMod 25) :=
  ⟨Matrix.of ![![3, 1], ![2, 2]], Matrix.of ![![13, 6], ![12, 7]],
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide),
    matTwoEq _ _ (by decide) (by decide) (by decide) (by decide)⟩

/-- First closed signature-$(2, 2)$ PEL period frame over $\mathbb{Z}/25\mathbb{Z}$. -/
def pelFrame25a : PelJetFrame (ZMod 25) 2 2 := ⟨glMat25a, glMat25b, glMat25c⟩

/-- Second closed signature-$(2, 2)$ PEL period frame over $\mathbb{Z}/25\mathbb{Z}$. -/
def pelFrame25b : PelJetFrame (ZMod 25) 2 2 := ⟨glMat25b, glMat25c, glMat25a⟩

/-- Off-diagonal non-scalar verification for `pelFrame9a` and `glMat9a`, `glMat9b`, `glMat9c`. -/
theorem pelFrame9a_offDiag_entries :
    (pelFrame9a.holPeriod : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 1 = 1 ∧
      (pelFrame9a.antiPeriod : Matrix (Fin 2) (Fin 2) (ZMod 9)) 1 0 = 3 ∧
      (pelFrame9a.ksMatrix : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 1 = 1 ∧
      (glMat9a : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 1 +
        (glMat9b : Matrix (Fin 2) (Fin 2) (ZMod 9)) 1 0 +
        (glMat9c : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 0 = 0 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Distinctness and non-commutativity of `pelFrame9a` and `pelFrame9b`. -/
theorem pelFrame9b_entries_and_noncomm :
    (pelFrame9b.holPeriod : Matrix (Fin 2) (Fin 2) (ZMod 9)) 1 0 = 3 ∧
      (pelFrame9b.antiPeriod : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 0 = 5 ∧
      (pelFrame9b.ksMatrix : Matrix (Fin 2) (Fin 2) (ZMod 9)) 1 1 = 2 ∧
      compPelFrame pelFrame9a pelFrame9b ≠ compPelFrame pelFrame9b pelFrame9a := by
  refine ⟨by decide, by decide, by decide, fun hcomm => ?_⟩
  have hval : (glMat9a.val * glMat9b.val) 0 0 = (glMat9b.val * glMat9a.val) 0 0 :=
    congrArg (fun P => (P.holPeriod : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 0) hcomm
  have h52 : (glMat9a.val * glMat9b.val) 0 0 = 5 ∧ (glMat9b.val * glMat9a.val) 0 0 = 2 :=
    ⟨by decide, by decide⟩
  rw [h52.1, h52.2] at hval
  exact absurd hval (by decide)

/-- Explicit ground evaluation of `ksLinEquiv`, `pelPeriodScale`, `normGaussManinJet`, and
`normDivPowJet` on `pelFrame9a` at weight $(1, 1)$ and jet order $1$. -/
theorem pelFrame9a_scale_and_jets :
    ksLinEquiv pelFrame9a ![0, 1] 0 = 1 ∧
      (pelPeriodScale pelFrame9a 1 1 1).val = 1 ∧
      normGaussManinJet pelFrame9a 1 1 1 ((1 + PowerSeries.X : PowerSeries (ZMod 9)) ^ 2) = 2 ∧
      normDivPowJet pelFrame9a 1 1 1 (PowerSeries.X : PowerSeries (ZMod 9)) = 1 := by
  have hks : ksLinEquiv pelFrame9a ![0, 1] 0 = 1 := by
    simp [ksLinEquiv, pelFrame9a, glMat9c, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdetA : (Matrix.GeneralLinearGroup.det glMat9a).val = 2 := by
    simp only [Matrix.GeneralLinearGroup.val_det_apply]
    decide
  have hb_unit : Matrix.GeneralLinearGroup.det glMat9b =
      { val := 8, inv := 8, val_inv := by decide, inv_val := by decide } := by
    ext
    simp only [Matrix.GeneralLinearGroup.val_det_apply]
    decide
  have hdetC : (Matrix.GeneralLinearGroup.det glMat9c).val = 4 := by
    simp only [Matrix.GeneralLinearGroup.val_det_apply]
    decide
  have hscale : (pelPeriodScale pelFrame9a 1 1 1).val = 1 := by
    simp only [pelPeriodScale, pelFrame9a, pow_one, hb_unit, Units.val_mul, hdetA, hdetC]
    decide
  have hscale_unit : pelPeriodScale pelFrame9a 1 1 1 = 1 := Units.ext hscale
  have hgm :
      normGaussManinJet pelFrame9a 1 1 1 ((1 + PowerSeries.X : PowerSeries (ZMod 9)) ^ 2) = 2 := by
    rw [normGaussManinJet, hscale_unit, inv_one, Units.val_one, one_mul,
      iterStJet_one_add_X_pow, pow_one]
    rfl
  have hdp : normDivPowJet pelFrame9a 1 1 1 (PowerSeries.X : PowerSeries (ZMod 9)) = 1 := by
    rw [normDivPowJet, hscale_unit, inv_one, Units.val_one, one_mul, divPowCoeff_apply,
      PowerSeries.coeff_one_X]
  exact ⟨hks, hscale, hgm, hdp⟩

/-- Off-diagonal non-scalar verification and non-commutativity for `pelFrame25a` and
`pelFrame25b` over $\mathbb{Z}/25\mathbb{Z}$. -/
theorem pelFrame25_entries_and_noncomm :
    (pelFrame25a.holPeriod : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 1 +
      (pelFrame25a.antiPeriod : Matrix (Fin 2) (Fin 2) (ZMod 25)) 1 0 +
      (pelFrame25a.ksMatrix : Matrix (Fin 2) (Fin 2) (ZMod 25)) 1 0 = 8 ∧
    (pelFrame25b.holPeriod : Matrix (Fin 2) (Fin 2) (ZMod 25)) 1 0 +
      (pelFrame25b.antiPeriod : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 0 +
      (pelFrame25b.ksMatrix : Matrix (Fin 2) (Fin 2) (ZMod 25)) 1 1 = 10 ∧
    (glMat25a : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 1 +
      (glMat25b : Matrix (Fin 2) (Fin 2) (ZMod 25)) 1 0 +
      (glMat25c : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 0 = 9 ∧
    compPelFrame pelFrame25a pelFrame25b ≠ compPelFrame pelFrame25b pelFrame25a := by
  refine ⟨by decide, by decide, by decide, fun hcomm => ?_⟩
  have hval : (glMat25a.val * glMat25b.val) 0 0 = (glMat25b.val * glMat25a.val) 0 0 :=
    congrArg (fun P => (P.holPeriod : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 0) hcomm
  have h72 : (glMat25a.val * glMat25b.val) 0 0 = 7 ∧ (glMat25b.val * glMat25a.val) 0 0 = 2 :=
    ⟨by decide, by decide⟩
  rw [h72.1, h72.2] at hval
  exact absurd hval (by decide)

/-- Explicit ground evaluation of `pelPeriodScale`, `normGaussManinJet`, and `normDivPowJet` on
`pelFrame25a` at weight $(1, 1)$ and jet order $1$, where the period scale is $8$ with unit
inverse $22 \in (\mathbb{Z}/25\mathbb{Z})^\times$. -/
theorem pelFrame25a_scale_and_jets :
    (pelPeriodScale pelFrame25a 1 1 1).val = 8 ∧
      normGaussManinJet pelFrame25a 1 1 1 ((1 + PowerSeries.X : PowerSeries (ZMod 25)) ^ 2) = 19 ∧
      normDivPowJet pelFrame25a 1 1 1 (PowerSeries.X : PowerSeries (ZMod 25)) = 22 := by
  have hdetA : (Matrix.GeneralLinearGroup.det glMat25a).val = 2 := by
    simp only [Matrix.GeneralLinearGroup.val_det_apply]
    decide
  have hb : Matrix.GeneralLinearGroup.det glMat25b = 1 := by
    ext
    simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    decide
  have hdetC : (Matrix.GeneralLinearGroup.det glMat25c).val = 4 := by
    simp only [Matrix.GeneralLinearGroup.val_det_apply]
    decide
  have hscale : (pelPeriodScale pelFrame25a 1 1 1).val = 8 := by
    simp only [pelPeriodScale, pelFrame25a, pow_one, hb, inv_one, Units.val_mul, Units.val_one,
      hdetA, hdetC]
    decide
  have hscale_eq : pelPeriodScale pelFrame25a 1 1 1 =
      { val := 8, inv := 22, val_inv := by decide, inv_val := by decide } :=
    Units.ext hscale
  have hgm : normGaussManinJet pelFrame25a 1 1 1
      ((1 + PowerSeries.X : PowerSeries (ZMod 25)) ^ 2) = 19 := by
    rw [normGaussManinJet, hscale_eq, iterStJet_one_add_X_pow, pow_one]
    decide
  have hdp : normDivPowJet pelFrame25a 1 1 1 (PowerSeries.X : PowerSeries (ZMod 25)) = 22 := by
    rw [normDivPowJet, hscale_eq, divPowCoeff_apply, PowerSeries.coeff_one_X, mul_one]
    rfl
  exact ⟨hscale, hgm, hdp⟩

/-- **Sharpness Obstruction 1 (Characteristic-$p$ Raw Derivative Vanishing vs. Divided-Power
Faithfulness)**: over $\mathbb{Z}/3\mathbb{Z}$, `iterStJet (ZMod 3) 3 (X ^ 3) = 0` ($3! = 6 = 0$),
whereas `divPowCoeff (ZMod 3) 3 (X ^ 3) = 1 ≠ 0`. -/
theorem charThree_raw_jet_vanishing_obstruction :
    iterStJet (ZMod 3) 3 ((PowerSeries.X : PowerSeries (ZMod 3)) ^ 3) = 0 ∧
      divPowCoeff (ZMod 3) 3 ((PowerSeries.X : PowerSeries (ZMod 3)) ^ 3) = 1 ∧
      divPowCoeff (ZMod 3) 3 ((PowerSeries.X : PowerSeries (ZMod 3)) ^ 3) ≠
        iterStJet (ZMod 3) 3 ((PowerSeries.X : PowerSeries (ZMod 3)) ^ 3) := by
  have hraw : iterStJet (ZMod 3) 3 ((PowerSeries.X : PowerSeries (ZMod 3)) ^ 3) = 0 := by
    rw [iterStJet_X_pow_self]
    decide
  have hdp : divPowCoeff (ZMod 3) 3 ((PowerSeries.X : PowerSeries (ZMod 3)) ^ 3) = 1 :=
    divPowCoeff_X_pow_self 3
  refine ⟨hraw, hdp, ?_⟩
  rw [hdp, hraw]
  decide

/-- **Sharpness Obstruction 2 (Non-Unit Ramified Period Denominator Loss)**: over
$\mathbb{Z}/9\mathbb{Z}$, scaling by $\omega = 3$ (`¬ IsUnit 3`) maps $1 \notin (3)$ into $(3)$,
destroying bijective ideal-lattice preservation. -/
theorem ramified_period_zmodNine_obstruction :
    ¬ IsUnit (3 : ZMod 9) ∧
      ∃ x : ZMod 9,
        (3 : ZMod 9) * x ∈ Ideal.span {(3 : ZMod 9)} ∧
          x ∉ Ideal.span {(3 : ZMod 9)} := by
  have hnot_one : (1 : ZMod 9) ∉ Ideal.span {(3 : ZMod 9)} := by
    rw [Ideal.mem_span_singleton]
    rintro ⟨y, hy⟩
    fin_cases y
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
  have hnot_unit : ¬ IsUnit (3 : ZMod 9) := by
    rintro ⟨u, hu⟩
    apply hnot_one
    rw [Ideal.mem_span_singleton]
    refine ⟨(u⁻¹ : (ZMod 9)ˣ).val, ?_⟩
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨hnot_unit, 1, ?_, hnot_one⟩
  rw [mul_one]
  exact Ideal.subset_span rfl

/-- **Sharpness Obstruction 3 (Strict Truncation-Degree Necessity)**: over $\mathbb{Z}/5\mathbb{Z}$,
$f = 1 + X + X^2$ and $g = 1 + X$ agree up to degree $1$ (`iterStJet` agrees at order $1$), yet
$[X^2](f - g) = 1 \neq 0$ forces `iterStJet (ZMod 5) 2 f ≠ iterStJet (ZMod 5) 2 g`. -/
theorem trunc_degree_one_zmodFive_obstruction :
    PowerSeries.coeff 0 ((1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries (ZMod 5)) -
        (1 + PowerSeries.X)) = 0 ∧
      PowerSeries.coeff 1 ((1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries (ZMod 5)) -
        (1 + PowerSeries.X)) = 0 ∧
      iterStJet (ZMod 5) 1 (1 + PowerSeries.X + PowerSeries.X ^ 2) =
        iterStJet (ZMod 5) 1 (1 + PowerSeries.X) ∧
      iterStJet (ZMod 5) 2 (1 + PowerSeries.X + PowerSeries.X ^ 2) ≠
        iterStJet (ZMod 5) 2 (1 + PowerSeries.X) := by
  have hdiff :
      (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries (ZMod 5)) - (1 + PowerSeries.X) =
        PowerSeries.X ^ 2 := by ring
  have hc0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries (ZMod 5)) ^ 2) = 0 := by simp
  have hc1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries (ZMod 5)) ^ 2) = 0 := by simp
  have hj1 : iterStJet (ZMod 5) 1 (1 + PowerSeries.X + PowerSeries.X ^ 2) =
      iterStJet (ZMod 5) 1 (1 + PowerSeries.X) := by
    rw [← sub_eq_zero, ← iterStJet_sub, hdiff, iterStJet_X_pow_of_lt (by decide : 1 < 2)]
  have hj2 : iterStJet (ZMod 5) 2 (1 + PowerSeries.X + PowerSeries.X ^ 2) ≠
      iterStJet (ZMod 5) 2 (1 + PowerSeries.X) := by
    intro heq
    have hzero : iterStJet (ZMod 5) 2 ((PowerSeries.X : PowerSeries (ZMod 5)) ^ 2) = 0 := by
      rw [← hdiff, iterStJet_sub, heq, sub_self]
    rw [iterStJet_X_pow_self] at hzero
    exact absurd hzero (by decide)
  rw [hdiff]
  exact ⟨hc0, hc1, hj1, hj2⟩

/-- **Cauchy Jet Height Sharpness**: over $\mathbb{Q}$, both $\mathrm{deg}_f + \mathrm{deg}_g \le N$
and coefficient non-negativity are necessary for equality in `jetL1Height_mul_le`. -/
theorem jetL1Height_equality_hypotheses_sharp :
    jetL1Height (fun n =>
        PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X))) 1 <
      jetL1Height (fun n => PowerSeries.coeff n (1 + PowerSeries.X : PowerSeries ℚ)) 1 *
        jetL1Height (fun n => PowerSeries.coeff n (1 + PowerSeries.X : PowerSeries ℚ)) 1 ∧
    jetL1Height (fun n =>
        PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X))) 2 <
      jetL1Height (fun n => PowerSeries.coeff n (1 + PowerSeries.X : PowerSeries ℚ)) 2 *
        jetL1Height (fun n => PowerSeries.coeff n (1 - PowerSeries.X : PowerSeries ℚ)) 2 := by
  have h1 :
      jetL1Height (fun n => PowerSeries.coeff n (1 + PowerSeries.X : PowerSeries ℚ)) 1 = 2 := by
    simp only [jetL1Height, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_zero_X, PowerSeries.coeff_one_X]
    norm_num
  have hprod1 : (1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X) =
      1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 := by ring
  have hl1 : jetL1Height (fun n =>
      PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℚ) * (1 + PowerSeries.X))) 1 = 3 := by
    rw [hprod1]
    simp only [jetL1Height, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_zero_X, PowerSeries.coeff_one_X, PowerSeries.coeff_X_pow]
    norm_num
  have hp2 :
      jetL1Height (fun n => PowerSeries.coeff n (1 + PowerSeries.X : PowerSeries ℚ)) 2 = 2 := by
    simp only [jetL1Height, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    norm_num
  have hm2 :
      jetL1Height (fun n => PowerSeries.coeff n (1 - PowerSeries.X : PowerSeries ℚ)) 2 = 2 := by
    simp only [jetL1Height, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
    norm_num
  have hprod2 : (1 + PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X) =
      1 - PowerSeries.X ^ 2 := by ring
  have hl2 : jetL1Height (fun n =>
      PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X))) 2 = 2 := by
    rw [hprod2]
    simp only [jetL1Height, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    norm_num
  constructor
  · rw [hl1, h1]
    norm_num
  · rw [hl2, hp2, hm2]
    norm_num

end NumberTheory.ShimuraVarieties.IntegralJetBound

end
