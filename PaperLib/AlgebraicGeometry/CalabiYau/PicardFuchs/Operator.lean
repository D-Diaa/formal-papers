module

public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The Euler Logarithmic Derivative and the Dwork Quintic Picard–Fuchs Operator

Mirror symmetry for smooth quintic Calabi–Yau threefolds in `ℙ⁴` begins with the Euler logarithmic
derivative `θ = X · d/dX` on univariate formal power series `R⟦X⟧`, the Dwork quintic period
multinomials `aₙ = (5 n)! / (n!)⁵`, the fundamental holomorphic period series `ϖ_{0,R}`, and the
fourth-order Picard–Fuchs operator `ℒ_{PF,R} = θ⁴ - X · Q_PF(θ)` with maximal unipotent monodromy
at `z = 0` and conifold discriminant `σ_PF(z) = 1 - 3125 z`.

## Main declarations

- `PowerSeries.eulerTheta`, `PowerSeries.eulerTheta_mul`, `PowerSeries.coeff_pow_eulerTheta`,
  `PowerSeries.coeff_aeval_eulerTheta`, `PowerSeries.eulerTheta_X_mul_subst_exp`.
- `AlgebraicGeometry.quinticPeriodCoeff`, `AlgebraicGeometry.quinticPeriodCoeff_mul_factorial_pow`,
  `AlgebraicGeometry.factorial_pow_five_dvd`,
  `AlgebraicGeometry.quinticPeriodCoeff_eq_factorial_div`,
  `AlgebraicGeometry.quinticPeriodCoeff_succ_mul`, `AlgebraicGeometry.quinticPeriodSeries`,
  `AlgebraicGeometry.isUnit_quinticPeriodSeries`.
- `AlgebraicGeometry.quinticPicardFuchsPoly`, `AlgebraicGeometry.quinticIndicialPoly`,
  `AlgebraicGeometry.quinticConifoldPoly`, `AlgebraicGeometry.quinticPicardFuchsOp`,
  `AlgebraicGeometry.quinticPicardFuchsOp_quinticPeriodSeries`,
  `AlgebraicGeometry.quinticPicardFuchsOp_eq_zero_iff`,
  `AlgebraicGeometry.quinticPicardFuchsOp_X_ne_zero`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

/-! ### 1. The Euler logarithmic derivative on formal power series -/

namespace PowerSeries

section CommRing

variable (R : Type*) [CommRing R]

/-- The Euler logarithmic derivative `θ(f) = X · df/dX` on univariate formal power series `R⟦X⟧`
over a commutative ring `R`, bundled as an `R`-linear endomorphism. -/
noncomputable def eulerTheta : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  LinearMap.mulLeft R (X : R⟦X⟧) ∘ₗ (derivative (R := R)).toLinearMap

variable {R}

/-- Definitional expansion of `PowerSeries.eulerTheta` as `X * d/dX`. -/
theorem eulerTheta_def (f : R⟦X⟧) : eulerTheta R f = X * d⁄dX f := rfl

/-- The `n`-th coefficient of `θ(f)` is `n • [Xⁿ](f)`. -/
@[simp, grind =]
theorem coeff_eulerTheta (n : ℕ) (f : R⟦X⟧) :
    coeff n (eulerTheta R f) = n • coeff n f := by
  cases n with
  | zero => simp [eulerTheta_def]
  | succ n =>
    rw [eulerTheta_def, coeff_succ_X_mul, coeff_derivative]
    simp [nsmul_eq_mul, mul_comm]

/-- The Euler logarithmic derivative `θ(f)` always has zero constant term. -/
@[simp, grind =]
theorem constantCoeff_eulerTheta (f : R⟦X⟧) :
    constantCoeff (eulerTheta R f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerTheta, zero_smul]

/-- The Euler logarithmic derivative annihilates constant power series `C r`. -/
@[simp]
theorem eulerTheta_C (r : R) : eulerTheta R (C r) = 0 := by simp [eulerTheta_def]

/-- The Euler logarithmic derivative annihilates `1`. -/
@[simp]
theorem eulerTheta_one : eulerTheta R (1 : R⟦X⟧) = 0 := by simp [eulerTheta_def]

/-- The Euler logarithmic derivative fixes the indeterminate `X`. -/
@[simp]
theorem eulerTheta_X : eulerTheta R (X : R⟦X⟧) = X := by simp [eulerTheta_def]

/-- Leibniz derivation rule for `PowerSeries.eulerTheta` on products in `R⟦X⟧`. -/
theorem eulerTheta_mul (f g : R⟦X⟧) :
    eulerTheta R (f * g) = f * eulerTheta R g + g * eulerTheta R f := by
  rw [eulerTheta_def, eulerTheta_def, eulerTheta_def, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

/-- Iterating `PowerSeries.eulerTheta` `k` times multiplies `[Xⁿ](f)` by `n ^ k`. -/
@[simp, grind =]
theorem coeff_pow_eulerTheta (k n : ℕ) (f : R⟦X⟧) :
    coeff n ((eulerTheta R ^ k) f) = (n ^ k) • coeff n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coeff_eulerTheta, ih, ← mul_nsmul, ← pow_succ]

/-- Evaluating an integer polynomial `P ∈ ℤ[X]` at `eulerTheta R` scales the `n`-th coefficient of
every power series `f ∈ R⟦X⟧` by `P(n) ∈ ℤ`. -/
@[simp, grind =]
theorem coeff_aeval_eulerTheta (P : ℤ[X]) (n : ℕ) (f : R⟦X⟧) :
    coeff n ((Polynomial.aeval (eulerTheta R) P) f) = P.eval (n : ℤ) • coeff n f := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      map_zsmul, coeff_pow_eulerTheta]
    rw [← natCast_zsmul, smul_smul]
    push_cast
    rfl

/-- Naturality of `PowerSeries.eulerTheta` under ring homomorphisms of coefficients. -/
@[simp]
theorem map_eulerTheta {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    map φ (eulerTheta R f) = eulerTheta S (map φ f) := by
  ext n
  simp

end CommRing

section ExpJacobian

/-- Logarithmic derivative of `X * exp(u)` over a commutative `ℚ`-algebra `A`: for any series
`u ∈ A⟦X⟧` with zero constant term, `θ(X exp(u)) = (1 + θ(u)) * (X exp(u))`. -/
theorem eulerTheta_X_mul_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A] {u : A⟦X⟧}
    (hu : constantCoeff u = 0) :
    eulerTheta A (X * (exp A).subst u) = (1 + eulerTheta A u) * (X * (exp A).subst u) := by
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  rw [eulerTheta_mul, eulerTheta_X, eulerTheta_def ((exp A).subst u), derivative_subst hsub,
    derivative_exp, eulerTheta_def u]
  ring

end ExpJacobian

end PowerSeries

/-! ### 2. Dwork quintic period multinomials and the Picard–Fuchs operator -/

namespace AlgebraicGeometry

section QuinticPeriodCoeff

/-- The `n`-th Dwork quintic period multinomial coefficient `aₙ = (5 n)! / (n!)⁵ ∈ ℕ`, defined
without natural-number division as the four-factor binomial product
`∏_{j=0}^3 ((j + 2) n).choose n = C(2n, n) C(3n, n) C(4n, n) C(5n, n)`. -/
def quinticPeriodCoeff (n : ℕ) : ℕ := ∏ j ∈ Finset.range 4, ((j + 2) * n).choose n

/-- Definitional binomial-product expansion of `quinticPeriodCoeff`. -/
theorem quinticPeriodCoeff_def (n : ℕ) :
    quinticPeriodCoeff n = ∏ j ∈ Finset.range 4, ((j + 2) * n).choose n := rfl

/-- Exact multinomial factorization `aₙ · (n!)⁵ = (5 n)!` in `ℕ`. -/
theorem quinticPeriodCoeff_mul_factorial_pow (n : ℕ) :
    quinticPeriodCoeff n * n.factorial ^ 5 = (5 * n).factorial := by
  simp only [quinticPeriodCoeff, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    Nat.reduceAdd]
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 3 * n)
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 4 * n)
  have h5 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 5 * n)
  rw [show 2 * n - n = n by omega] at h2
  rw [show 3 * n - n = 2 * n by omega] at h3
  rw [show 4 * n - n = 3 * n by omega] at h4
  rw [show 5 * n - n = 4 * n by omega] at h5
  calc
    (2 * n).choose n * (3 * n).choose n * (4 * n).choose n * (5 * n).choose n * n.factorial ^ 5
      = (((2 * n).choose n * n.factorial * n.factorial) * (3 * n).choose n * n.factorial *
          (4 * n).choose n * n.factorial * (5 * n).choose n * n.factorial) := by ring
    _ = (((3 * n).choose n * n.factorial * (2 * n).factorial) *
          (4 * n).choose n * n.factorial * (5 * n).choose n * n.factorial) := by rw [h2]; ring
    _ = (((4 * n).choose n * n.factorial * (3 * n).factorial) *
          (5 * n).choose n * n.factorial) := by rw [h3]; ring
    _ = ((5 * n).choose n * n.factorial * (4 * n).factorial) := by rw [h4]; ring
    _ = (5 * n).factorial := h5

/-- For every `n ∈ ℕ`, `(n!)⁵` divides `(5 n)!` in `ℕ`. -/
theorem factorial_pow_five_dvd (n : ℕ) : n.factorial ^ 5 ∣ (5 * n).factorial :=
  ⟨quinticPeriodCoeff n, by rw [← quinticPeriodCoeff_mul_factorial_pow, mul_comm]⟩

/-- Division-form characterization `quinticPeriodCoeff n = (5 * n)! / (n!)⁵`, exact without
truncation because `(n!)⁵ ∣ (5 n)!` and `(n!)⁵ > 0`. -/
theorem quinticPeriodCoeff_eq_factorial_div (n : ℕ) :
    quinticPeriodCoeff n = (5 * n).factorial / n.factorial ^ 5 := by
  rw [← quinticPeriodCoeff_mul_factorial_pow,
    Nat.mul_div_cancel _ (pow_pos (Nat.factorial_pos n) 5)]

/-- Initial Dwork quintic period coefficient `a₀ = 1`. -/
@[simp, grind =]
theorem quinticPeriodCoeff_zero : quinticPeriodCoeff 0 = 1 := by simp [quinticPeriodCoeff]

/-- Exact integer recurrence `(n + 1)⁴ a_{n+1} = 5 (5n + 1)(5n + 2)(5n + 3)(5n + 4) aₙ` for the
Dwork quintic period coefficients. -/
theorem quinticPeriodCoeff_succ_mul (n : ℕ) :
    (n + 1) ^ 4 * quinticPeriodCoeff (n + 1) =
      5 * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) * quinticPeriodCoeff n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (n + 1) * n.factorial ^ 5 by positivity)
  have lhs_eq :
      (n + 1) ^ 4 * quinticPeriodCoeff (n + 1) * ((n + 1) * n.factorial ^ 5) =
        (5 * n + 5).factorial := by
    calc
      (n + 1) ^ 4 * quinticPeriodCoeff (n + 1) * ((n + 1) * n.factorial ^ 5)
        = quinticPeriodCoeff (n + 1) * ((n + 1) * n.factorial) ^ 5 := by ring
      _ = quinticPeriodCoeff (n + 1) * (n + 1).factorial ^ 5 := by rw [Nat.factorial_succ]
      _ = (5 * (n + 1)).factorial := quinticPeriodCoeff_mul_factorial_pow (n + 1)
      _ = (5 * n + 5).factorial := by ring_nf
  rw [lhs_eq]
  simp only [Nat.factorial_succ]
  calc
    (5 * n + 4 + 1) * ((5 * n + 3 + 1) * ((5 * n + 2 + 1) *
        ((5 * n + 1 + 1) * ((5 * n + 1) * (5 * n).factorial))))
      = 5 * (n + 1) * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) *
          (quinticPeriodCoeff n * n.factorial ^ 5) := by
        rw [← quinticPeriodCoeff_mul_factorial_pow n]; ring
    _ = 5 * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) * quinticPeriodCoeff n *
          ((n + 1) * n.factorial ^ 5) := by ring

/-- First quintic period coefficient `a₁ = 5! = 120`, deduced from `quinticPeriodCoeff_succ_mul`. -/
@[simp, grind =]
theorem quinticPeriodCoeff_one : quinticPeriodCoeff 1 = 120 := by
  simpa [quinticPeriodCoeff_zero] using quinticPeriodCoeff_succ_mul 0

/-- Second quintic period coefficient `a₂ = 10! / (2!)⁵ = 113400`, deduced from
`quinticPeriodCoeff_succ_mul`. -/
@[simp, grind =]
theorem quinticPeriodCoeff_two : quinticPeriodCoeff 2 = 113400 := by
  have h := quinticPeriodCoeff_succ_mul 1
  rw [quinticPeriodCoeff_one] at h
  linarith

/-- Every Dwork quintic period coefficient satisfies `1 ≤ aₙ`. -/
theorem one_le_quinticPeriodCoeff (n : ℕ) : 1 ≤ quinticPeriodCoeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_contra hlt
    have h0 : quinticPeriodCoeff (n + 1) = 0 := by omega
    have hrec := quinticPeriodCoeff_succ_mul n
    rw [h0, mul_zero] at hrec
    have hpos : 0 < 5 * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) *
        quinticPeriodCoeff n := by positivity
    omega

/-- Strict step growth `aₙ < a_{n+1}` of the Dwork quintic period coefficients. -/
theorem quinticPeriodCoeff_lt_succ (n : ℕ) :
    quinticPeriodCoeff n < quinticPeriodCoeff (n + 1) := by
  have han : 1 ≤ quinticPeriodCoeff n := one_le_quinticPeriodCoeff n
  have hpoly : (n + 1) ^ 4 < 5 * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) := by
    nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]
  have hmul : (n + 1) ^ 4 * quinticPeriodCoeff n < (n + 1) ^ 4 * quinticPeriodCoeff (n + 1) := by
    rw [quinticPeriodCoeff_succ_mul]
    exact Nat.mul_lt_mul_of_pos_right hpoly (by omega)
  exact (Nat.mul_lt_mul_left (by positivity)).mp hmul

/-- Strict monotonicity of `quinticPeriodCoeff` on `ℕ`. -/
theorem quinticPeriodCoeff_strictMono : StrictMono quinticPeriodCoeff :=
  strictMono_nat_of_lt_succ quinticPeriodCoeff_lt_succ

end QuinticPeriodCoeff

section PicardFuchsOperator

/-- The fundamental Dwork quintic period series `ϖ_{0,R}(X) = ∑_{n ≥ 0} aₙ Xⁿ ∈ R⟦X⟧` over a
commutative ring `R`. -/
def quinticPeriodSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (quinticPeriodCoeff n : R)

/-- Definitional power-series construction of `quinticPeriodSeries`. -/
theorem quinticPeriodSeries_def (R : Type*) [CommRing R] :
    quinticPeriodSeries R = PowerSeries.mk fun n ↦ (quinticPeriodCoeff n : R) := rfl

/-- The `n`-th coefficient of `quinticPeriodSeries R` is `(aₙ : R)`. -/
@[simp, grind =]
theorem coeff_quinticPeriodSeries {R : Type*} [CommRing R] (n : ℕ) :
    (quinticPeriodSeries R).coeff n = (quinticPeriodCoeff n : R) := PowerSeries.coeff_mk _ _

/-- The fundamental Dwork quintic period series has constant term `1`. -/
@[simp, grind =]
theorem constantCoeff_quinticPeriodSeries (R : Type*) [CommRing R] :
    (quinticPeriodSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_quinticPeriodSeries,
    quinticPeriodCoeff_zero, Nat.cast_one]

/-- Over every commutative ring `R`, the fundamental quintic period series `ϖ_{0,R}` has constant
term `1` and is therefore a unit in `R⟦X⟧`. -/
theorem isUnit_quinticPeriodSeries (R : Type*) [CommRing R] :
    IsUnit (quinticPeriodSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_quinticPeriodSeries]; exact isUnit_one)

/-- Base-change naturality of `quinticPeriodSeries` under ring homomorphisms. -/
@[simp]
theorem map_quinticPeriodSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (quinticPeriodSeries R) = quinticPeriodSeries S := by
  ext n
  simp

/-- The degree-`4` polynomial `Q_PF(T) = 5(5T + 1)(5T + 2)(5T + 3)(5T + 4) ∈ ℤ[X]` governing the
shifted part of the Dwork quintic Picard–Fuchs operator. -/
noncomputable def quinticPicardFuchsPoly : ℤ[X] :=
  5 * (5 * Polynomial.X + 1) * (5 * Polynomial.X + 2) *
    (5 * Polynomial.X + 3) * (5 * Polynomial.X + 4)

/-- Definitional factored form of `quinticPicardFuchsPoly`. -/
theorem quinticPicardFuchsPoly_def :
    quinticPicardFuchsPoly =
      5 * (5 * Polynomial.X + 1) * (5 * Polynomial.X + 2) *
        (5 * Polynomial.X + 3) * (5 * Polynomial.X + 4) :=
  rfl

/-- Expanded monomial form `Q_PF(T) = 3125 T⁴ + 6250 T³ + 4375 T² + 1250 T + 120` in `ℤ[X]`. -/
theorem quinticPicardFuchsPoly_eq_expanded :
    quinticPicardFuchsPoly =
      3125 * Polynomial.X ^ 4 + 6250 * Polynomial.X ^ 3 +
        4375 * Polynomial.X ^ 2 + 1250 * Polynomial.X + 120 := by
  rw [quinticPicardFuchsPoly_def]
  ring

/-- Evaluation of `quinticPicardFuchsPoly` at an integer `m`. -/
@[simp, grind =]
theorem eval_quinticPicardFuchsPoly (m : ℤ) :
    quinticPicardFuchsPoly.eval m =
      5 * (5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) := by
  simp [quinticPicardFuchsPoly]

/-- The indicial polynomial `I_PF(T) = T⁴ ∈ ℤ[X]` of the quintic Picard–Fuchs operator at the
maximal unipotent monodromy point `z = 0`. -/
noncomputable def quinticIndicialPoly : ℤ[X] := Polynomial.X ^ 4

/-- Definitional formula `quinticIndicialPoly = X ^ 4`. -/
theorem quinticIndicialPoly_def : quinticIndicialPoly = Polynomial.X ^ 4 := rfl

/-- Evaluation of `quinticIndicialPoly` at an integer `m`. -/
@[simp, grind =]
theorem eval_quinticIndicialPoly (m : ℤ) :
    quinticIndicialPoly.eval m = m ^ 4 := by simp [quinticIndicialPoly]

/-- Maximal unipotent root characterization at `z = 0`: `I_PF(m) = 0 ↔ m = 0` over any integral
domain `R` via `Polynomial.aeval`. -/
theorem aeval_quinticIndicialPoly_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    Polynomial.aeval x quinticIndicialPoly = 0 ↔ x = 0 := by simp [quinticIndicialPoly]

/-- The principal symbol (conifold discriminant) polynomial `σ_PF(z) = 1 - 3125 z ∈ ℤ[X]` of the
Dwork quintic Picard–Fuchs operator. -/
noncomputable def quinticConifoldPoly : ℤ[X] := 1 - 3125 * Polynomial.X

/-- Definitional formula `quinticConifoldPoly = 1 - 3125 * X`. -/
theorem quinticConifoldPoly_def : quinticConifoldPoly = 1 - 3125 * Polynomial.X := rfl

/-- Conifold locus characterization over `ℚ`: `σ_PF(z) = 0 ↔ z = 1 / 3125 = 5⁻⁵`. -/
theorem aeval_quinticConifoldPoly_eq_zero_iff (z : ℚ) :
    Polynomial.aeval z quinticConifoldPoly = 0 ↔ z = 1 / 3125 := by
  simp only [quinticConifoldPoly, map_sub, map_one, map_mul, Polynomial.aeval_X, map_ofNat]
  constructor <;> intro h <;> linarith

/-- The fourth-order Dwork quintic Picard–Fuchs differential operator
`ℒ_{PF,R}(f) = θ⁴(f) - X · Q_PF(θ)(f)` on `R⟦X⟧` over a commutative ring `R`. -/
noncomputable def quinticPicardFuchsOp (R : Type*) [CommRing R] : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  PowerSeries.eulerTheta R ^ 4 -
    LinearMap.mulLeft R (PowerSeries.X : R⟦X⟧) ∘ₗ
      Polynomial.aeval (PowerSeries.eulerTheta R) quinticPicardFuchsPoly

/-- Definitional pointwise expansion of `quinticPicardFuchsOp`. -/
theorem quinticPicardFuchsOp_def {R : Type*} [CommRing R] (f : R⟦X⟧) :
    quinticPicardFuchsOp R f =
      (PowerSeries.eulerTheta R ^ 4) f -
        PowerSeries.X * (Polynomial.aeval (PowerSeries.eulerTheta R) quinticPicardFuchsPoly) f :=
  rfl

/-- The degree-`0` coefficient of `ℒ_{PF,R}(f)` always vanishes. -/
@[simp, grind =]
theorem coeff_zero_quinticPicardFuchsOp {R : Type*} [CommRing R] (f : R⟦X⟧) :
    (quinticPicardFuchsOp R f).coeff 0 = 0 := by
  rw [quinticPicardFuchsOp_def, map_sub, PowerSeries.coeff_pow_eulerTheta]
  simp

/-- The constant term of `ℒ_{PF,R}(f)` always vanishes. -/
@[simp, grind =]
theorem constantCoeff_quinticPicardFuchsOp {R : Type*} [CommRing R] (f : R⟦X⟧) :
    (quinticPicardFuchsOp R f).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_quinticPicardFuchsOp]

/-- Recurrence formula for the `(n + 1)`-st coefficient of `ℒ_{PF,R}(f)`. -/
@[simp, grind =]
theorem coeff_succ_quinticPicardFuchsOp {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    (quinticPicardFuchsOp R f).coeff (n + 1) =
      ((n + 1) ^ 4) • f.coeff (n + 1) - quinticPicardFuchsPoly.eval (n : ℤ) • f.coeff n := by
  simp [quinticPicardFuchsOp_def]

/-- Universal Picard–Fuchs annihilation: over every commutative ring `R`, the Dwork quintic period
series `ϖ_{0,R}` satisfies `ℒ_{PF,R}(ϖ_{0,R}) = 0`. -/
@[simp]
theorem quinticPicardFuchsOp_quinticPeriodSeries (R : Type*) [CommRing R] :
    quinticPicardFuchsOp R (quinticPeriodSeries R) = 0 := by
  ext (_ | n)
  · simp
  · rw [coeff_succ_quinticPicardFuchsOp, coeff_quinticPeriodSeries, coeff_quinticPeriodSeries,
      map_zero, eval_quinticPicardFuchsPoly]
    have hrec := congrArg (Nat.cast (R := R)) (quinticPeriodCoeff_succ_mul n)
    push_cast at hrec ⊢
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    exact sub_eq_zero.mpr hrec

/-- Non-triviality witness for `quinticPicardFuchsOp`: over any nontrivial commutative ring `R`,
`ℒ_{PF,R}(X) ≠ 0` (its linear coefficient is `1⁴ = 1 ≠ 0`). -/
theorem quinticPicardFuchsOp_X_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    quinticPicardFuchsOp R PowerSeries.X ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp at h1

/-- Rank-`1` uniqueness of the holomorphic Picard–Fuchs solution space over any commutative
`ℚ`-algebra `A`: a formal power series `f ∈ A⟦X⟧` satisfies `ℒ_{PF,A}(f) = 0` if and only if
`f = C(f(0)) · ϖ_{0,A}`. -/
theorem quinticPicardFuchsOp_eq_zero_iff {A : Type*} [CommRing A] [Algebra ℚ A] (f : A⟦X⟧) :
    quinticPicardFuchsOp A f = 0 ↔
      f = PowerSeries.C (PowerSeries.constantCoeff f) * quinticPeriodSeries A := by
  rw [← sub_eq_zero (a := f)]
  set g := f - PowerSeries.C f.constantCoeff * quinticPeriodSeries A
  have hg_op : quinticPicardFuchsOp A g = quinticPicardFuchsOp A f := by
    simp [g, ← PowerSeries.smul_eq_C_mul, quinticPicardFuchsOp_quinticPeriodSeries]
  rw [← hg_op]
  refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, map_zero]⟩
  ext n
  rw [map_zero]
  induction n with
  | zero => simp [g, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n ih =>
    have hgn := congrArg (PowerSeries.coeff (n + 1)) hg
    rw [map_zero, coeff_succ_quinticPicardFuchsOp, ih, smul_zero, sub_zero] at hgn
    have hunit : ((n + 1 : ℚ) ^ 4) ≠ 0 := by positivity
    calc
      g.coeff (n + 1)
        = algebraMap ℚ A (((n + 1 : ℚ) ^ 4)⁻¹ * ((n + 1 : ℚ) ^ 4)) * g.coeff (n + 1) := by
          rw [inv_mul_cancel₀ hunit, map_one, one_mul]
      _ = algebraMap ℚ A (((n + 1 : ℚ) ^ 4)⁻¹) * (((n + 1) ^ 4) • g.coeff (n + 1)) := by
          simp [nsmul_eq_mul, mul_assoc]
      _ = 0 := by rw [hgn, mul_zero]

end PicardFuchsOperator

end AlgebraicGeometry
