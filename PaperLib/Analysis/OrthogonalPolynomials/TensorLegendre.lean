module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Probability-Orthonormal and Multivariate Tensor-Product Legendre Chaos

Bridges `PaperLib.Polynomial.legendre` with `Polynomial.jacobiPoly K 0 0 n`, constructs the
probability-orthonormal Legendre functions on `[a, b]` against
`TauCeti.Probability.uniformMeasure a b`, establishes their symmetric three-term Bonnet recurrence
and tridiagonal coordinate-multiplication matrix, and develops the multivariate tensor-product
Legendre polynomial chaos basis on `Fin d → ℝ` against the product uniform measure (orthonormality,
Parseval mean/second-moment/variance identities, sparse coordinate matrices, affine Gram coercivity
and eigenvalue bounds, offline-online linear surrogate evaluation, and concrete witnesses).

## Main declarations

* **Bridge & `[-1, 1]` orthogonality**: `Polynomial.legendre_map_eq_jacobiPoly`,
  `Polynomial.aeval_legendre_eq_eval_jacobiPoly`, `Polynomial.integral_aeval_legendre_mul`.
* **Univariate probability-orthonormal Legendre basis**: `Polynomial.probLegendreFun`,
  `Polynomial.probLegendreFun_def`, `Polynomial.probLegendreFun_zero`,
  `Polynomial.probLegendreFun_one`, `Polynomial.probLegendreFun_two`,
  `Polynomial.probLegendreFun_symm_eq`, `Polynomial.probLegendreFun_neg_sqrt_three_one`,
  `Polynomial.probLegendreFun_neg_sqrt_three_two`, `Polynomial.continuous_probLegendreFun`,
  `Polynomial.measurable_probLegendreFun`, `Polynomial.integrable_probLegendreFun_uniformMeasure`,
  `Polynomial.integrable_probLegendreFun_mul_uniformMeasure`,
  `Polynomial.integral_probLegendreFun_mul_uniformMeasure`,
  `Polynomial.integral_probLegendreFun_uniformMeasure`,
  `Polynomial.variance_probLegendreFun_uniformMeasure`.
* **Three-term recurrence & tridiagonal coordinate matrix**: `Polynomial.probLegendreRecCoeff`,
  `Polynomial.probLegendreRecCoeff_def`, `Polynomial.probLegendreRecCoeff_pos`,
  `Polynomial.mul_probLegendreFun_zero`, `Polynomial.mul_probLegendreFun_succ`,
  `Polynomial.mul_probLegendreFun`, `Polynomial.probLegendreCoordMatrix`,
  `Polynomial.probLegendreCoordMatrix_def`, `Polynomial.probLegendreCoordMatrix_comm`,
  `Polynomial.probLegendreCoordMatrix_eq`, `Polynomial.probLegendreCoordMatrix_diag`,
  `Polynomial.probLegendreCoordMatrix_succ_right`, `Polynomial.probLegendreCoordMatrix_succ_left`,
  `Polynomial.probLegendreCoordMatrix_eq_zero_of_one_lt_abs_sub`,
  `Polynomial.probLegendreCoordMatrix_neg_sqrt_three_diag`,
  `Polynomial.probLegendreCoordMatrix_neg_sqrt_three_zero_one`.
* **Multivariate tensor-product Legendre chaos**: `Polynomial.tensorProbLegendreFun`,
  `Polynomial.tensorProbLegendreFun_def`, `Polynomial.tensorProbLegendreFun_zero`,
  `Polynomial.continuous_tensorProbLegendreFun`, `Polynomial.measurable_tensorProbLegendreFun`,
  `Polynomial.integrable_tensorProbLegendreFun_pi`,
  `Polynomial.integrable_tensorProbLegendreFun_mul_pi`,
  `Polynomial.integral_tensorProbLegendreFun_mul_pi`,
  `Polynomial.integral_tensorProbLegendreFun_pi`,
  `Polynomial.integral_sum_tensorProbLegendreFun_pi`,
  `Polynomial.integral_sq_sum_tensorProbLegendreFun_pi`,
  `Polynomial.integral_sq_sub_mean_sum_tensorProbLegendreFun_pi`,
  `Polynomial.variance_sum_tensorProbLegendreFun_pi`,
  `Polynomial.tensorProbLegendreCoordMatrix`, `Polynomial.tensorProbLegendreCoordMatrix_def`,
  `Polynomial.tensorProbLegendreCoordMatrix_comm`, `Polynomial.tensorProbLegendreCoordMatrix_eq`,
  `Polynomial.tensorProbLegendreCoordMatrix_eq_ite`,
  `Polynomial.tensorProbLegendreCoordMatrix_eq_zero_of_ne`,
  `Polynomial.tensorProbLegendreAffineGram`, `Polynomial.tensorProbLegendreAffineGram_def`,
  `Polynomial.tensorProbLegendreAffineGram_comm`,
  `Polynomial.tensorProbLegendreAffineGram_eq_integral`,
  `Polynomial.sum_tensorProbLegendreAffineGram_quadratic`,
  `Polynomial.le_sum_tensorProbLegendreAffineGram_quadratic`,
  `Polynomial.sum_tensorProbLegendreAffineGram_quadratic_le`,
  `Polynomial.sum_tensorProbLegendreAffineGram_quadratic_pos`,
  `Polynomial.map_sum_smul_tensorProbLegendreFun`,
  `Polynomial.linearFunctional_sum_smul_tensorProbLegendreFun`.
* **Witnesses**: `Polynomial.card_principalLatticeFinset_two_six`,
  `Polynomial.exists_bivariate_pce_variance_pos`, `Polynomial.exists_bivariate_affineGram_pos`.
-/

@[expose] public section

open PaperLib.Polynomial

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Nat

namespace Polynomial

/-! ### 1. Bridge Between Classical Legendre and Jacobi Polynomials -/

section LegendreJacobiBridge

/-- Over any characteristic-zero field `K`, mapping `PaperLib.Polynomial.legendre n ∈ ℚ[X]` along
`algebraMap ℚ K` yields `Polynomial.jacobiPoly K 0 0 n`. -/
theorem legendre_map_eq_jacobiPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (legendre n).map (algebraMap ℚ K) = jacobiPoly K 0 0 n := by
  have hode_q := one_sub_X_sq_mul_iterate_derivative_legendre n
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode_q
  have hode_map := congrArg (Polynomial.map (algebraMap ℚ K)) hode_q
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_zero, Polynomial.map_X, Polynomial.map_C,
    ← derivative_map] at hode_map
  have h2 : algebraMap ℚ K 2 = 2 := map_ofNat _ 2
  have hn : algebraMap ℚ K ((n : ℚ) * (n + 1)) = (n : K) * ((n : K) + 1) := by
    simp only [map_mul, map_add, map_natCast, map_one]
  rw [h2, hn] at hode_map
  have hode : (1 - X ^ 2) * ((legendre n).map (algebraMap ℚ K)).derivative.derivative +
      (C ((0 : K) - 0) - C ((0 : K) + 0 + 2) * X) *
        ((legendre n).map (algebraMap ℚ K)).derivative +
      C ((n : K) * ((n : K) + 0 + 0 + 1)) * (legendre n).map (algebraMap ℚ K) = 0 := by
    simpa only [sub_self, map_zero, zero_sub, zero_add, add_zero, neg_mul,
      ← sub_eq_add_neg] using hode_map
  have hreg : ∀ k < n, (k : K) + (n : K) + 0 + 0 + 1 ≠ 0 := fun k _ ↦ by
    have hcast : ((k + n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simpa [Nat.cast_add] using hcast
  have hmul := eq_C_mul_jacobiPoly_of_ode (0 : K) (0 : K) n hreg
    (natDegree_map_legendre (R := K) n).le hode
  have hev := congrArg (eval (1 : K)) hmul
  have hP1 : ((legendre n).map (algebraMap ℚ K)).eval 1 = 1 := by
    rw [eval_map, ← aeval_def, aeval_one_legendre]
  have hJ1 : (jacobiPoly K 0 0 n).eval 1 = 1 := by
    rw [eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  rw [hP1, eval_mul, eval_C, hJ1, mul_one] at hev
  rw [hmul, ← hev, map_one, one_mul]

/-- Real evaluation of `PaperLib.Polynomial.legendre n` agrees with `Polynomial.jacobiPoly ℝ 0 0 n`.
-/
theorem aeval_legendre_eq_eval_jacobiPoly (n : ℕ) (x : ℝ) :
    aeval x (legendre n) = (jacobiPoly ℝ 0 0 n).eval x := by
  rw [← legendre_map_eq_jacobiPoly ℝ n, eval_map, aeval_def]

/-- Real `L²([-1, 1])` orthogonality and squared norm of classical Legendre polynomials. -/
theorem integral_aeval_legendre_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, aeval x (legendre m) * aeval x (legendre n) =
      if m = n then 2 / (2 * n + 1 : ℝ) else 0 := by
  simp_rw [aeval_legendre_eq_eval_jacobiPoly]
  split_ifs with hmn
  · subst hmn
    have hsq := integral_jacobiPoly_sq (α := 0) (β := 0) (by norm_num) (by norm_num) m
      (Or.inr (by norm_num))
    simp only [Real.rpow_zero, one_mul, add_zero, zero_add, Real.rpow_one, sq] at hsq
    rw [hsq, Real.Gamma_nat_eq_factorial]
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp [hfac]
  · simpa only [Real.rpow_zero, one_mul] using
      integral_jacobiPoly_mul_eq_zero (α := 0) (β := 0) (by norm_num) (by norm_num) hmn

end LegendreJacobiBridge

/-! ### 2. Univariate Probability-Orthonormal Legendre Functions on `[a, b]` -/

section UnivariateProbLegendre

private lemma neg_sqrt_three_lt_sqrt_three : -Real.sqrt 3 < Real.sqrt 3 := by
  have h : 0 < Real.sqrt 3 := by positivity
  linarith

/-- The `n`-th probability-orthonormal Legendre function on `[a, b]`:
`ψ_n(x) = √(2n + 1) * P_n((2x - (a + b)) / (b - a))`. -/
noncomputable def probLegendreFun (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * n + 1 : ℝ) * aeval ((2 * x - (a + b)) / (b - a)) (legendre n)

/-- Definitional formula for `Polynomial.probLegendreFun`. -/
theorem probLegendreFun_def (a b : ℝ) (n : ℕ) (x : ℝ) :
    probLegendreFun a b n x =
      Real.sqrt (2 * n + 1 : ℝ) * aeval ((2 * x - (a + b)) / (b - a)) (legendre n) := rfl

/-- The degree-0 probability-orthonormal Legendre function is identically `1`. -/
@[simp, grind =]
theorem probLegendreFun_zero (a b x : ℝ) : probLegendreFun a b 0 x = 1 := by
  simp [probLegendreFun_def]

/-- Degree-1 probability-orthonormal Legendre function on `[a, b]`. -/
theorem probLegendreFun_one (a b x : ℝ) :
    probLegendreFun a b 1 x = Real.sqrt 3 * ((2 * x - (a + b)) / (b - a)) := by
  rw [probLegendreFun_def, legendre_one, aeval_X]; norm_num

/-- Degree-2 probability-orthonormal Legendre function on `[a, b]`. -/
theorem probLegendreFun_two (a b x : ℝ) :
    probLegendreFun a b 2 x =
      Real.sqrt 5 * (3 / 2 * ((2 * x - (a + b)) / (b - a)) ^ 2 - 1 / 2) := by
  rw [probLegendreFun_def, legendre_two]
  simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, map_div₀, map_ofNat, map_one]; norm_num

/-- On a symmetric interval `[-c, c]`, the affine argument simplifies to `x / c`. -/
theorem probLegendreFun_symm_eq (c : ℝ) (n : ℕ) (x : ℝ) :
    probLegendreFun (-c) c n x = Real.sqrt (2 * n + 1 : ℝ) * aeval (x / c) (legendre n) := by
  rw [probLegendreFun_def]
  have harg : (2 * x - (-c + c)) / (c - -c) = x / c := by
    by_cases hc : c = 0
    · simp [hc]
    · field_simp [hc]; ring
  rw [harg]

/-- On the unit-variance interval `[-√3, √3]`, the degree-1 basis function is `x`. -/
@[simp]
theorem probLegendreFun_neg_sqrt_three_one (x : ℝ) :
    probLegendreFun (-Real.sqrt 3) (Real.sqrt 3) 1 x = x := by
  rw [probLegendreFun_symm_eq, legendre_one, aeval_X]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  norm_num; field_simp [h3]

/-- On `[-√3, √3]`, the degree-2 basis function is `(√5 / 2) * (x² - 1)`. -/
theorem probLegendreFun_neg_sqrt_three_two (x : ℝ) :
    probLegendreFun (-Real.sqrt 3) (Real.sqrt 3) 2 x = Real.sqrt 5 / 2 * (x ^ 2 - 1) := by
  rw [probLegendreFun_symm_eq, legendre_two]
  simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, map_div₀, map_ofNat, map_one,
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num; ring

/-- Every `probLegendreFun a b n` is continuous on `ℝ`. -/
theorem continuous_probLegendreFun (a b : ℝ) (n : ℕ) : Continuous (probLegendreFun a b n) := by
  have hpoly : Continuous fun x : ℝ ↦ aeval ((2 * x - (a + b)) / (b - a)) (legendre n) := by
    simp_rw [aeval_legendre_eq_eval_jacobiPoly]
    exact (jacobiPoly ℝ 0 0 n).continuous.comp
      (((continuous_const.mul continuous_id).sub continuous_const).div_const _)
  exact continuous_const.mul hpoly

/-- Every `probLegendreFun a b n` is measurable. -/
theorem measurable_probLegendreFun (a b : ℝ) (n : ℕ) : Measurable (probLegendreFun a b n) :=
  (continuous_probLegendreFun a b n).measurable

private lemma integrable_of_continuous_uniformMeasure {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (uniformMeasure a b) :=
  integrable_uniformMeasure (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

/-- Every `probLegendreFun a b n` is integrable against `uniformMeasure a b`. -/
theorem integrable_probLegendreFun_uniformMeasure (a b : ℝ) (n : ℕ) :
    Integrable (probLegendreFun a b n) (uniformMeasure a b) :=
  integrable_of_continuous_uniformMeasure (continuous_probLegendreFun a b n)

/-- Every product `probLegendreFun a b m * probLegendreFun a b n` is integrable against
`uniformMeasure a b`. -/
theorem integrable_probLegendreFun_mul_uniformMeasure (a b : ℝ) (m n : ℕ) :
    Integrable (fun x ↦ probLegendreFun a b m x * probLegendreFun a b n x) (uniformMeasure a b) :=
  integrable_of_continuous_uniformMeasure
    ((continuous_probLegendreFun a b m).mul (continuous_probLegendreFun a b n))

private lemma integrable_id_mul_probLegendreFun_mul_uniformMeasure (a b : ℝ) (m n : ℕ) :
    Integrable (fun x ↦ x * probLegendreFun a b m x * probLegendreFun a b n x)
      (uniformMeasure a b) :=
  integrable_of_continuous_uniformMeasure
    ((continuous_id.mul (continuous_probLegendreFun a b m)).mul (continuous_probLegendreFun a b n))

/-- **Univariate orthonormality** of `probLegendreFun a b` under `uniformMeasure a b` for
`a < b`. -/
theorem integral_probLegendreFun_mul_uniformMeasure {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ x, probLegendreFun a b m x * probLegendreFun a b n x ∂uniformMeasure a b =
      if m = n then 1 else 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba.ne'
  rw [integral_uniformMeasure hab.le, smul_eq_mul]
  have hrew : (fun x : ℝ ↦ probLegendreFun a b m x * probLegendreFun a b n x) =
      fun x ↦ (Real.sqrt (2 * m + 1 : ℝ) * Real.sqrt (2 * n + 1 : ℝ)) *
        (aeval ((2 / (b - a)) * x - (a + b) / (b - a)) (legendre m) *
          aeval ((2 / (b - a)) * x - (a + b) / (b - a)) (legendre n)) := by
    ext x; simp only [probLegendreFun_def]
    rw [show (2 * x - (a + b)) / (b - a) = (2 / (b - a)) * x - (a + b) / (b - a) by
      field_simp [hba_ne]]; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun u : ℝ ↦ aeval u (legendre m) * aeval u (legendre n))
    (a := a) (b := b) (c := 2 / (b - a)) (d := (a + b) / (b - a)) (by positivity)
  have hlo : 2 / (b - a) * a - (a + b) / (b - a) = -1 := by field_simp [hba_ne]; ring
  have hhi : 2 / (b - a) * b - (a + b) / (b - a) = 1 := by field_simp [hba_ne]; ring
  rw [hlo, hhi, smul_eq_mul, integral_aeval_legendre_mul] at hsub
  rw [hsub]
  split_ifs with hmn
  · subst hmn
    have h2m : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt h2m.le]; field_simp [hba_ne, h2m.ne']
  · simp

/-- Exact mean of `probLegendreFun a b n` under `uniformMeasure a b`. -/
theorem integral_probLegendreFun_uniformMeasure {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∫ x, probLegendreFun a b n x ∂uniformMeasure a b = if n = 0 then 1 else 0 := by
  simpa only [probLegendreFun_zero, mul_one] using
    integral_probLegendreFun_mul_uniformMeasure hab n 0

/-- Exact variance of `probLegendreFun a b n` under `uniformMeasure a b` (`0` for `n = 0`, `1`
for `n ≥ 1`). -/
theorem variance_probLegendreFun_uniformMeasure {a b : ℝ} (hab : a < b) (n : ℕ) :
    variance (probLegendreFun a b n) (uniformMeasure a b) = if n = 0 then 0 else 1 := by
  have _ : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  rw [variance_eq_integral (measurable_probLegendreFun a b n).aemeasurable,
    integral_probLegendreFun_uniformMeasure hab n]
  split_ifs with hn
  · subst hn; simp
  · simp only [sub_zero, sq]
    simpa [hn] using integral_probLegendreFun_mul_uniformMeasure hab n n

end UnivariateProbLegendre

/-! ### 3. Three-Term Recurrence and Tridiagonal Coordinate-Multiplication Matrix -/

section TridiagonalRecurrence

/-- Symmetric off-diagonal Bonnet recurrence coefficient for probability-orthonormal Legendre
functions on `[a, b]`: `β_n(a, b) = ((b - a) / 2) * (n + 1) / √((2n + 1)(2n + 3))`. -/
noncomputable def probLegendreRecCoeff (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / 2) * ((n + 1 : ℝ) / Real.sqrt ((2 * n + 1 : ℝ) * (2 * n + 3 : ℝ)))

/-- Definitional formula for `Polynomial.probLegendreRecCoeff`. -/
theorem probLegendreRecCoeff_def (a b : ℝ) (n : ℕ) :
    probLegendreRecCoeff a b n =
      ((b - a) / 2) * ((n + 1 : ℝ) / Real.sqrt ((2 * n + 1 : ℝ) * (2 * n + 3 : ℝ))) := rfl

/-- Strict positivity of `probLegendreRecCoeff a b n` whenever `a < b`. -/
theorem probLegendreRecCoeff_pos {a b : ℝ} (hab : a < b) (n : ℕ) :
    0 < probLegendreRecCoeff a b n := by
  rw [probLegendreRecCoeff_def]; have hba : 0 < b - a := sub_pos.mpr hab; positivity

/-- Degree-0 coordinate multiplication identity for `probLegendreFun a b` (`a ≠ b`). -/
theorem mul_probLegendreFun_zero {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    x * probLegendreFun a b 0 x =
      ((a + b) / 2) * probLegendreFun a b 0 x +
        probLegendreRecCoeff a b 0 * probLegendreFun a b 1 x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [probLegendreFun_zero, probLegendreFun_one, probLegendreRecCoeff_def]
  norm_num; field_simp [hba, h3]; ring

/-- Three-term symmetric Bonnet multiplication recurrence for `probLegendreFun a b (n + 1)`
whenever `a ≠ b`. -/
theorem mul_probLegendreFun_succ {a b : ℝ} (hab : a ≠ b) (n : ℕ) (x : ℝ) :
    x * probLegendreFun a b (n + 1) x =
      probLegendreRecCoeff a b n * probLegendreFun a b n x +
        ((a + b) / 2) * probLegendreFun a b (n + 1) x +
        probLegendreRecCoeff a b (n + 1) * probLegendreFun a b (n + 2) x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  have h5 : (0 : ℝ) < 2 * (n : ℝ) + 5 := by positivity
  have hs1 : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs3 : Real.sqrt (2 * (n : ℝ) + 3) ≠ 0 := (Real.sqrt_pos.mpr h3).ne'
  have hs5 : Real.sqrt (2 * (n : ℝ) + 5) ≠ 0 := (Real.sqrt_pos.mpr h5).ne'
  have hsq3 : Real.sqrt (2 * (n : ℝ) + 3) ^ 2 = 2 * (n : ℝ) + 3 := Real.sq_sqrt h3.le
  simp only [probLegendreFun_def, probLegendreRecCoeff_def, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  generalize hξ : (2 * x - (a + b)) / (b - a) = ξ
  have hx : x = (a + b) / 2 + ((b - a) / 2) * ξ := by rw [← hξ]; field_simp [hba]; ring
  have hbonnet := aeval_legendre_mul_add_two (R := ℝ) n ξ
  rw [show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 by ring,
    show 2 * ((n : ℝ) + 1) + 3 = 2 * (n : ℝ) + 5 by ring,
    show 2 * ((n : ℝ) + 2) + 1 = 2 * (n : ℝ) + 5 by ring,
    show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
    Real.sqrt_mul h1.le, Real.sqrt_mul h3.le, hx]
  field_simp [hs1, hs3, hs5]
  linear_combination (b - a) * (ξ * aeval ξ (legendre (n + 1)) * hsq3 - hbonnet)

/-- Unified three-term Bonnet multiplication recurrence for `probLegendreFun a b n` (`a ≠ b`). -/
theorem mul_probLegendreFun {a b : ℝ} (hab : a ≠ b) (n : ℕ) (x : ℝ) :
    x * probLegendreFun a b n x =
      (if n = 0 then 0 else probLegendreRecCoeff a b (n - 1) * probLegendreFun a b (n - 1) x) +
        ((a + b) / 2) * probLegendreFun a b n x +
        probLegendreRecCoeff a b n * probLegendreFun a b (n + 1) x := by
  cases n with
  | zero => simpa using mul_probLegendreFun_zero hab x
  | succ k => simpa using mul_probLegendreFun_succ hab k x

/-- Univariate coordinate-multiplication Galerkin matrix entry
`M_{m, n}(a, b) = ∫ x, x * ψ_m(x) * ψ_n(x) ∂(uniformMeasure a b)`. -/
noncomputable def probLegendreCoordMatrix (a b : ℝ) (m n : ℕ) : ℝ :=
  ∫ x, x * probLegendreFun a b m x * probLegendreFun a b n x ∂uniformMeasure a b

/-- Definitional formula for `Polynomial.probLegendreCoordMatrix`. -/
theorem probLegendreCoordMatrix_def (a b : ℝ) (m n : ℕ) :
    probLegendreCoordMatrix a b m n =
      ∫ x, x * probLegendreFun a b m x * probLegendreFun a b n x ∂uniformMeasure a b := rfl

/-- Symmetry of the univariate coordinate-multiplication matrix in `(m, n)`. -/
theorem probLegendreCoordMatrix_comm (a b : ℝ) (m n : ℕ) :
    probLegendreCoordMatrix a b m n = probLegendreCoordMatrix a b n m := by
  simp only [probLegendreCoordMatrix_def]; congr 1; ext x; ring

/-- Exact closed-form tridiagonal evaluation of `probLegendreCoordMatrix a b m n` for `a < b`. -/
theorem probLegendreCoordMatrix_eq {a b : ℝ} (hab : a < b) (m n : ℕ) :
    probLegendreCoordMatrix a b m n =
      if m = n then (a + b) / 2
      else if m + 1 = n then probLegendreRecCoeff a b m
      else if n + 1 = m then probLegendreRecCoeff a b n
      else 0 := by
  rw [probLegendreCoordMatrix_def]
  let f1 : ℝ → ℝ := fun x ↦ if m = 0 then 0 else probLegendreRecCoeff a b (m - 1) *
    (probLegendreFun a b (m - 1) x * probLegendreFun a b n x)
  let f2 : ℝ → ℝ := fun x ↦ ((a + b) / 2) * (probLegendreFun a b m x * probLegendreFun a b n x)
  let f3 : ℝ → ℝ := fun x ↦ probLegendreRecCoeff a b m *
    (probLegendreFun a b (m + 1) x * probLegendreFun a b n x)
  have hmul : (fun x ↦ x * probLegendreFun a b m x * probLegendreFun a b n x) =
      fun x ↦ (f1 x + f2 x) + f3 x := by
    ext x; dsimp only [f1, f2, f3]; rw [mul_probLegendreFun hab.ne m x]; split_ifs <;> ring
  have hint1 : Integrable f1 (uniformMeasure a b) := by
    dsimp only [f1]; split_ifs
    · exact integrable_zero _ _ _
    · exact (integrable_probLegendreFun_mul_uniformMeasure a b (m - 1) n).const_mul _
  have hint2 : Integrable f2 (uniformMeasure a b) :=
    (integrable_probLegendreFun_mul_uniformMeasure a b m n).const_mul _
  have hint3 : Integrable f3 (uniformMeasure a b) :=
    (integrable_probLegendreFun_mul_uniformMeasure a b (m + 1) n).const_mul _
  have hint12 : Integrable (fun x ↦ f1 x + f2 x) (uniformMeasure a b) := hint1.add hint2
  rw [hmul, integral_add hint12 hint3, integral_add hint1 hint2]
  have hI1 : ∫ x, f1 x ∂uniformMeasure a b =
      if n + 1 = m then probLegendreRecCoeff a b n else 0 := by
    dsimp only [f1]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp only [hm0, ↓reduceIte, integral_const_mul,
        integral_probLegendreFun_mul_uniformMeasure hab (m - 1) n]
      by_cases hnm : n + 1 = m
      · have hsub : m - 1 = n := by omega
        simp [hnm, hsub]
      · have hne : m - 1 ≠ n := by omega
        simp [hnm, hne]
  have hI2 : ∫ x, f2 x ∂uniformMeasure a b = if m = n then (a + b) / 2 else 0 := by
    dsimp only [f2]
    rw [integral_const_mul, integral_probLegendreFun_mul_uniformMeasure hab m n]
    split_ifs <;> ring
  have hI3 : ∫ x, f3 x ∂uniformMeasure a b =
      if m + 1 = n then probLegendreRecCoeff a b m else 0 := by
    dsimp only [f3]
    rw [integral_const_mul, integral_probLegendreFun_mul_uniformMeasure hab (m + 1) n]
    split_ifs <;> ring
  rw [hI1, hI2, hI3]
  by_cases h1 : m = n
  · subst h1; simp
  · by_cases h2 : m + 1 = n
    · simp [h1, h2, show ¬(n + 1 = m) by omega]
    · by_cases h3 : n + 1 = m <;> simp [h1, h2, h3]

/-- Diagonal entry of `probLegendreCoordMatrix a b` equals the midpoint `(a + b) / 2`. -/
theorem probLegendreCoordMatrix_diag {a b : ℝ} (hab : a < b) (n : ℕ) :
    probLegendreCoordMatrix a b n n = (a + b) / 2 := by
  simp [probLegendreCoordMatrix_eq hab]

/-- Superdiagonal entry `(n, n + 1)` of `probLegendreCoordMatrix a b`. -/
theorem probLegendreCoordMatrix_succ_right {a b : ℝ} (hab : a < b) (n : ℕ) :
    probLegendreCoordMatrix a b n (n + 1) = probLegendreRecCoeff a b n := by
  rw [probLegendreCoordMatrix_eq hab]; simp

/-- Subdiagonal entry `(n + 1, n)` of `probLegendreCoordMatrix a b`. -/
theorem probLegendreCoordMatrix_succ_left {a b : ℝ} (hab : a < b) (n : ℕ) :
    probLegendreCoordMatrix a b (n + 1) n = probLegendreRecCoeff a b n := by
  rw [probLegendreCoordMatrix_comm, probLegendreCoordMatrix_succ_right hab]

/-- Tridiagonal sparsity: `probLegendreCoordMatrix a b m n = 0` whenever `1 < |(m : ℤ) - n|`. -/
theorem probLegendreCoordMatrix_eq_zero_of_one_lt_abs_sub {a b : ℝ} (hab : a < b) {m n : ℕ}
    (h : 1 < |(m : ℤ) - n|) : probLegendreCoordMatrix a b m n = 0 := by
  rw [probLegendreCoordMatrix_eq hab]
  have h1 : m ≠ n := by rintro rfl; simp at h
  have h2 : m + 1 ≠ n := by rintro rfl; push_cast at h; simp at h
  have h3 : n + 1 ≠ m := by rintro rfl; push_cast at h; simp at h
  simp [h1, h2, h3]

/-- On `[-√3, √3]`, all diagonal entries of `probLegendreCoordMatrix` vanish. -/
theorem probLegendreCoordMatrix_neg_sqrt_three_diag (n : ℕ) :
    probLegendreCoordMatrix (-Real.sqrt 3) (Real.sqrt 3) n n = 0 := by
  rw [probLegendreCoordMatrix_diag neg_sqrt_three_lt_sqrt_three]; ring

/-- On `[-√3, √3]`, the `(0, 1)` coordinate-multiplication entry equals `1`. -/
theorem probLegendreCoordMatrix_neg_sqrt_three_zero_one :
    probLegendreCoordMatrix (-Real.sqrt 3) (Real.sqrt 3) 0 1 = 1 := by
  rw [probLegendreCoordMatrix_succ_right neg_sqrt_three_lt_sqrt_three 0, probLegendreRecCoeff_def]
  norm_num

end TridiagonalRecurrence

/-! ### 4. Multivariate Tensor-Product Legendre Chaos on `Fin d → ℝ` -/

section MultivariateTensorLegendre

variable {d : ℕ}

/-- Multivariate tensor-product probability-orthonormal Legendre basis function on `Fin d → ℝ`:
`Ψ_α(y) = ∏ j : Fin d, probLegendreFun (a j) (b j) (α j) (y j)`. -/
noncomputable def tensorProbLegendreFun (a b : Fin d → ℝ) (α : Fin d → ℕ)
    (y : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, probLegendreFun (a j) (b j) (α j) (y j)

/-- Definitional formula for `Polynomial.tensorProbLegendreFun`. -/
theorem tensorProbLegendreFun_def (a b : Fin d → ℝ) (α : Fin d → ℕ) (y : Fin d → ℝ) :
    tensorProbLegendreFun a b α y =
      ∏ j : Fin d, probLegendreFun (a j) (b j) (α j) (y j) := rfl

/-- The zero multi-index basis function `Ψ_0` is identically `1`. -/
@[simp, grind =]
theorem tensorProbLegendreFun_zero (a b : Fin d → ℝ) (y : Fin d → ℝ) :
    tensorProbLegendreFun a b 0 y = 1 := by
  simp [tensorProbLegendreFun_def]

/-- Every multivariate tensor-product Legendre function `Ψ_α` is continuous on `Fin d → ℝ`. -/
theorem continuous_tensorProbLegendreFun (a b : Fin d → ℝ) (α : Fin d → ℕ) :
    Continuous (tensorProbLegendreFun a b α) := by
  unfold tensorProbLegendreFun
  exact continuous_finsetProd _ fun j _ ↦
    (continuous_probLegendreFun (a j) (b j) (α j)).comp (continuous_apply j)

/-- Every multivariate tensor-product Legendre function `Ψ_α` is measurable. -/
theorem measurable_tensorProbLegendreFun (a b : Fin d → ℝ) (α : Fin d → ℕ) :
    Measurable (tensorProbLegendreFun a b α) :=
  (continuous_tensorProbLegendreFun a b α).measurable

private lemma tensorProbLegendreFun_mul_eq_prod (a b : Fin d → ℝ)
    (α β : Fin d → ℕ) (y : Fin d → ℝ) :
    tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y =
      ∏ j : Fin d,
        probLegendreFun (a j) (b j) (α j) (y j) * probLegendreFun (a j) (b j) (β j) (y j) := by
  simp only [tensorProbLegendreFun_def, Finset.prod_mul_distrib]

private lemma coord_mul_tensorProbLegendreFun_mul_eq_prod (a b : Fin d → ℝ)
    (j : Fin d) (α β : Fin d → ℕ) (y : Fin d → ℝ) :
    y j * tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y =
      ∏ i : Fin d,
        (fun x : ℝ ↦ if i = j then
          x * probLegendreFun (a i) (b i) (α i) x * probLegendreFun (a i) (b i) (β i) x
        else probLegendreFun (a i) (b i) (α i) x * probLegendreFun (a i) (b i) (β i) x) (y i) := by
  rw [mul_assoc, tensorProbLegendreFun_mul_eq_prod,
    ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ probLegendreFun (a i) (b i) (α i) (y i) * probLegendreFun (a i) (b i) (β i) (y i))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  have herase : ∏ i ∈ Finset.univ.erase j,
      (if i = j then
        y i * probLegendreFun (a i) (b i) (α i) (y i) * probLegendreFun (a i) (b i) (β i) (y i)
      else
        probLegendreFun (a i) (b i) (α i) (y i) * probLegendreFun (a i) (b i) (β i) (y i)) =
      ∏ i ∈ Finset.univ.erase j,
        (probLegendreFun (a i) (b i) (α i) (y i) * probLegendreFun (a i) (b i) (β i) (y i)) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [herase]; ring

/-- Integrability of `Ψ_α` under the product uniform measure on `∏ [a_j, b_j]`. -/
theorem integrable_tensorProbLegendreFun_pi (a b : Fin d → ℝ) (α : Fin d → ℕ) :
    Integrable (tensorProbLegendreFun a b α)
      (Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)) :=
  Integrable.fintype_prod fun j ↦ integrable_probLegendreFun_uniformMeasure (a j) (b j) (α j)

/-- Integrability of `Ψ_α * Ψ_β` under the product uniform measure on `∏ [a_j, b_j]`. -/
theorem integrable_tensorProbLegendreFun_mul_pi (a b : Fin d → ℝ) (α β : Fin d → ℕ) :
    Integrable (fun y ↦ tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y)
      (Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)) := by
  simp_rw [tensorProbLegendreFun_mul_eq_prod]
  exact Integrable.fintype_prod
    (f := fun j x ↦ probLegendreFun (a j) (b j) (α j) x * probLegendreFun (a j) (b j) (β j) x)
    fun j ↦ integrable_probLegendreFun_mul_uniformMeasure (a j) (b j) (α j) (β j)

private lemma integrable_coord_mul_tensorProbLegendreFun_mul_pi (a b : Fin d → ℝ)
    (j : Fin d) (α β : Fin d → ℕ) :
    Integrable (fun y ↦ y j * tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y)
      (Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)) := by
  simp_rw [coord_mul_tensorProbLegendreFun_mul_eq_prod a b j α β]
  refine Integrable.fintype_prod (f := fun i x ↦ if i = j then
      x * probLegendreFun (a i) (b i) (α i) x * probLegendreFun (a i) (b i) (β i) x
    else probLegendreFun (a i) (b i) (α i) x * probLegendreFun (a i) (b i) (β i) x) fun i ↦ ?_
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact integrable_id_mul_probLegendreFun_mul_uniformMeasure (a j) (b j) (α j) (β j)
  · simp only [hij, ↓reduceIte]
    exact integrable_probLegendreFun_mul_uniformMeasure (a i) (b i) (α i) (β i)

/-- **Multivariate orthonormality** of the tensor-product Legendre chaos basis under the product
uniform measure whenever `∀ j, a j < b j`. -/
theorem integral_tensorProbLegendreFun_mul_pi {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) (α β : Fin d → ℕ) :
    ∫ y, tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y
        ∂(Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)) =
      if α = β then 1 else 0 := by
  simp_rw [tensorProbLegendreFun_mul_eq_prod]
  rw [integral_fintype_prod_eq_prod
    (f := fun j x ↦ probLegendreFun (a j) (b j) (α j) x * probLegendreFun (a j) (b j) (β j) x)]
  simp_rw [fun j ↦ integral_probLegendreFun_mul_uniformMeasure (hab j) (α j) (β j)]
  split_ifs with hαβ
  · subst hαβ; simp
  · have ⟨j, hj⟩ : ∃ j, α j ≠ β j := Function.ne_iff.mp hαβ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Mean of a single tensor-product Legendre basis function `Ψ_α`. -/
theorem integral_tensorProbLegendreFun_pi {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) (α : Fin d → ℕ) :
    ∫ y, tensorProbLegendreFun a b α y
        ∂(Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)) =
      if α = 0 then 1 else 0 := by
  simpa only [tensorProbLegendreFun_zero, mul_one] using
    integral_tensorProbLegendreFun_mul_pi hab α 0

/-- **Mean identity** for a finite Legendre polynomial chaos expansion `∑ α ∈ S, c α * Ψ_α(y)`. -/
theorem integral_sum_tensorProbLegendreFun_pi {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) :
    ∫ y, (∑ α ∈ S, c α * tensorProbLegendreFun a b α y)
        ∂(Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)) =
      if 0 ∈ S then c 0 else 0 := by
  rw [integral_finsetSum S fun α _ ↦ (integrable_tensorProbLegendreFun_pi a b α).const_mul (c α)]
  simp_rw [integral_const_mul, integral_tensorProbLegendreFun_pi hab]
  simp [Finset.sum_ite_eq']

/-- **Parseval second-moment identity** for a finite Legendre polynomial chaos expansion. -/
theorem integral_sq_sum_tensorProbLegendreFun_pi {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) :
    ∫ y, (∑ α ∈ S, c α * tensorProbLegendreFun a b α y) ^ 2
        ∂(Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)) =
      ∑ α ∈ S, (c α) ^ 2 := by
  let μ := Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)
  have hexp : (fun y : Fin d → ℝ ↦ (∑ α ∈ S, c α * tensorProbLegendreFun a b α y) ^ 2) =
      fun y ↦ ∑ α ∈ S, ∑ β ∈ S,
        (c α * c β) * (tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y) := by
    ext y; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  change ∫ y, (∑ α ∈ S, c α * tensorProbLegendreFun a b α y) ^ 2 ∂μ = ∑ α ∈ S, (c α) ^ 2
  rw [hexp, integral_finsetSum S]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [integral_finsetSum S fun β _ ↦
      (integrable_tensorProbLegendreFun_mul_pi a b α β).const_mul (c α * c β)]
    simp_rw [integral_const_mul, integral_tensorProbLegendreFun_mul_pi hab]
    rw [Finset.sum_eq_single α]
    · simp [sq]
    · intro β _ hβα; simp [Ne.symm hβα]
    · intro hna; exact absurd hα hna
  · intro α _
    exact integrable_finsetSum S fun β _ ↦
      (integrable_tensorProbLegendreFun_mul_pi a b α β).const_mul (c α * c β)

/-- **Parseval variance identity** (centered second moment) for a finite Legendre chaos expansion
containing the constant mode `0 ∈ S`. -/
theorem integral_sq_sub_mean_sum_tensorProbLegendreFun_pi {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) {S : Finset (Fin d → ℕ)} (h0 : 0 ∈ S) (c : (Fin d → ℕ) → ℝ) :
    ∫ y, ((∑ α ∈ S, c α * tensorProbLegendreFun a b α y) - c 0) ^ 2
        ∂(Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)) =
      ∑ α ∈ S.erase 0, (c α) ^ 2 := by
  have hsub : (fun y : Fin d → ℝ ↦
      ((∑ α ∈ S, c α * tensorProbLegendreFun a b α y) - c 0) ^ 2) =
      fun y ↦ (∑ α ∈ S.erase 0, c α * tensorProbLegendreFun a b α y) ^ 2 := by
    ext y
    rw [← Finset.add_sum_erase S (fun α ↦ c α * tensorProbLegendreFun a b α y) h0,
      tensorProbLegendreFun_zero, mul_one, add_sub_cancel_left]
  rw [hsub, integral_sq_sum_tensorProbLegendreFun_pi hab (S.erase 0) c]

/-- Exact `ProbabilityTheory.variance` of a finite Legendre chaos expansion with `0 ∈ S`. -/
theorem variance_sum_tensorProbLegendreFun_pi {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) {S : Finset (Fin d → ℕ)} (h0 : 0 ∈ S) (c : (Fin d → ℕ) → ℝ) :
    variance (fun y ↦ ∑ α ∈ S, c α * tensorProbLegendreFun a b α y)
        (Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)) =
      ∑ α ∈ S.erase 0, (c α) ^ 2 := by
  have _ : ∀ j : Fin d, IsProbabilityMeasure (uniformMeasure (a j) (b j)) :=
    fun j ↦ isProbabilityMeasure_uniformMeasure (hab j)
  have hmeas : Measurable (fun y ↦ ∑ α ∈ S, c α * tensorProbLegendreFun a b α y) :=
    Finset.measurable_sum S fun α _ ↦
      measurable_const.mul (measurable_tensorProbLegendreFun a b α)
  rw [variance_eq_integral hmeas.aemeasurable, integral_sum_tensorProbLegendreFun_pi hab S c,
    ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
    integral_sq_sub_mean_sum_tensorProbLegendreFun_pi hab h0 c]

/-- Multivariate coordinate-multiplication Galerkin matrix entry in coordinate `j : Fin d`. -/
noncomputable def tensorProbLegendreCoordMatrix (a b : Fin d → ℝ) (j : Fin d)
    (α β : Fin d → ℕ) : ℝ :=
  ∫ y, y j * tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y
    ∂(Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i))

/-- Definitional formula for `Polynomial.tensorProbLegendreCoordMatrix`. -/
theorem tensorProbLegendreCoordMatrix_def (a b : Fin d → ℝ) (j : Fin d)
    (α β : Fin d → ℕ) :
    tensorProbLegendreCoordMatrix a b j α β =
      ∫ y, y j * tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y
        ∂(Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)) := rfl

/-- Symmetry of the multivariate coordinate-multiplication matrix in `(α, β)`. -/
theorem tensorProbLegendreCoordMatrix_comm (a b : Fin d → ℝ) (j : Fin d)
    (α β : Fin d → ℕ) :
    tensorProbLegendreCoordMatrix a b j α β = tensorProbLegendreCoordMatrix a b j β α := by
  simp only [tensorProbLegendreCoordMatrix_def]; congr 1; ext y; ring

/-- Factorization of `tensorProbLegendreCoordMatrix` into the `j`-th univariate tridiagonal
matrix entry times Kronecker deltas in all remaining coordinates `i ≠ j`. -/
theorem tensorProbLegendreCoordMatrix_eq {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (j : Fin d) (α β : Fin d → ℕ) :
    tensorProbLegendreCoordMatrix a b j α β =
      probLegendreCoordMatrix (a j) (b j) (α j) (β j) *
        ∏ i ∈ Finset.univ.erase j, if α i = β i then (1 : ℝ) else 0 := by
  rw [tensorProbLegendreCoordMatrix_def]
  simp_rw [coord_mul_tensorProbLegendreFun_mul_eq_prod a b j α β]
  rw [integral_fintype_prod_eq_prod (f := fun i x ↦ if i = j then
      x * probLegendreFun (a i) (b i) (α i) x * probLegendreFun (a i) (b i) (β i) x
    else probLegendreFun (a i) (b i) (α i) x * probLegendreFun (a i) (b i) (β i) x),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
  exact integral_probLegendreFun_mul_uniformMeasure (hab i) (α i) (β i)

/-- Equivalent conditional form of `tensorProbLegendreCoordMatrix_eq`. -/
theorem tensorProbLegendreCoordMatrix_eq_ite {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (j : Fin d) (α β : Fin d → ℕ) :
    tensorProbLegendreCoordMatrix a b j α β =
      if ∀ i, i ≠ j → α i = β i then probLegendreCoordMatrix (a j) (b j) (α j) (β j) else 0 := by
  rw [tensorProbLegendreCoordMatrix_eq hab j α β]
  split_ifs with hall
  · rw [Finset.prod_eq_one fun i hi ↦ by simp [hall i (Finset.ne_of_mem_erase hi)], mul_one]
  · push Not at hall
    rcases hall with ⟨i, hij, hne⟩
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by simp [hne]),
      mul_zero]

/-- **Multivariate sparsity**: `tensorProbLegendreCoordMatrix a b j α β` vanishes unless
`α i = β i` for every `i ≠ j` and `|(α j : ℤ) - β j| ≤ 1`. -/
theorem tensorProbLegendreCoordMatrix_eq_zero_of_ne {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {j : Fin d} {α β : Fin d → ℕ}
    (h : (∃ i, i ≠ j ∧ α i ≠ β i) ∨ 1 < |(α j : ℤ) - β j|) :
    tensorProbLegendreCoordMatrix a b j α β = 0 := by
  rw [tensorProbLegendreCoordMatrix_eq_ite hab j α β]
  rcases h with ⟨i, hij, hne⟩ | hdist
  · exact ite_eq_right_iff.mpr fun hall ↦ absurd (hall i hij) hne
  · split_ifs
    · exact probLegendreCoordMatrix_eq_zero_of_one_lt_abs_sub (hab j) hdist
    · rfl

/-- Galerkin Gram matrix entry for an affine parameter field `μ₀ + ∑ j, σ_j y_j` in the
tensor-product Legendre chaos basis. -/
noncomputable def tensorProbLegendreAffineGram (a b : Fin d → ℝ) (μ₀ : ℝ)
    (σ : Fin d → ℝ) (α β : Fin d → ℕ) : ℝ :=
  μ₀ * (if α = β then 1 else 0) + ∑ j : Fin d, σ j * tensorProbLegendreCoordMatrix a b j α β

/-- Definitional formula for `Polynomial.tensorProbLegendreAffineGram`. -/
theorem tensorProbLegendreAffineGram_def (a b : Fin d → ℝ) (μ₀ : ℝ)
    (σ : Fin d → ℝ) (α β : Fin d → ℕ) :
    tensorProbLegendreAffineGram a b μ₀ σ α β =
      μ₀ * (if α = β then 1 else 0) +
        ∑ j : Fin d, σ j * tensorProbLegendreCoordMatrix a b j α β := rfl

/-- Symmetry of the affine chaos Gram matrix in `(α, β)`. -/
theorem tensorProbLegendreAffineGram_comm (a b : Fin d → ℝ) (μ₀ : ℝ)
    (σ : Fin d → ℝ) (α β : Fin d → ℕ) :
    tensorProbLegendreAffineGram a b μ₀ σ α β = tensorProbLegendreAffineGram a b μ₀ σ β α := by
  simp only [tensorProbLegendreAffineGram_def, eq_comm (a := α) (b := β),
    tensorProbLegendreCoordMatrix_comm]

private lemma affine_mul_tensorProbLegendreFun_mul_eq (a b : Fin d → ℝ) (μ₀ : ℝ)
    (σ : Fin d → ℝ) (α β : Fin d → ℕ) (y : Fin d → ℝ) :
    (μ₀ + ∑ j : Fin d, σ j * y j) *
        tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y =
      μ₀ * (tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y) +
        ∑ j : Fin d, σ j *
          (y j * tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y) := by
  rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma integrable_affine_mul_tensorProbLegendreFun_mul_pi (a b : Fin d → ℝ)
    (μ₀ : ℝ) (σ : Fin d → ℝ) (α β : Fin d → ℕ) :
    Integrable (fun y ↦ (μ₀ + ∑ j : Fin d, σ j * y j) *
        tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y)
      (Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)) := by
  simp_rw [affine_mul_tensorProbLegendreFun_mul_eq]
  exact ((integrable_tensorProbLegendreFun_mul_pi a b α β).const_mul μ₀).add
    (integrable_finsetSum _ fun j _ ↦
      (integrable_coord_mul_tensorProbLegendreFun_mul_pi a b j α β).const_mul (σ j))

private lemma affine_mul_sq_sum_eq (a b : Fin d → ℝ) (μ₀ : ℝ) (σ : Fin d → ℝ)
    (S : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → ℝ) (y : Fin d → ℝ) :
    (μ₀ + ∑ j : Fin d, σ j * y j) * (∑ α ∈ S, v α * tensorProbLegendreFun a b α y) ^ 2 =
      ∑ α ∈ S, ∑ β ∈ S, (v α * v β) * ((μ₀ + ∑ j : Fin d, σ j * y j) *
        tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y) := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring

/-- Integral representation of `tensorProbLegendreAffineGram` against the affine field
`y ↦ μ₀ + ∑ j, σ_j y_j`. -/
theorem tensorProbLegendreAffineGram_eq_integral {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (μ₀ : ℝ) (σ : Fin d → ℝ) (α β : Fin d → ℕ) :
    tensorProbLegendreAffineGram a b μ₀ σ α β =
      ∫ y, (μ₀ + ∑ j : Fin d, σ j * y j) *
          tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y
        ∂(Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)) := by
  let μ := Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)
  have hintj : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun y ↦ σ j *
      (y j * tensorProbLegendreFun a b α y * tensorProbLegendreFun a b β y)) μ :=
    fun j _ ↦ (integrable_coord_mul_tensorProbLegendreFun_mul_pi a b j α β).const_mul (σ j)
  change tensorProbLegendreAffineGram a b μ₀ σ α β = ∫ y, _ ∂μ
  simp_rw [affine_mul_tensorProbLegendreFun_mul_eq]
  rw [integral_add ((integrable_tensorProbLegendreFun_mul_pi a b α β).const_mul μ₀)
      (integrable_finsetSum _ hintj),
    integral_const_mul, integral_finsetSum _ hintj]
  simp_rw [integral_const_mul]
  rw [tensorProbLegendreAffineGram_def, integral_tensorProbLegendreFun_mul_pi hab α β]; rfl

/-- Exact quadratic-form representation of `tensorProbLegendreAffineGram`. -/
theorem sum_tensorProbLegendreAffineGram_quadratic {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (μ₀ : ℝ) (σ : Fin d → ℝ)
    (S : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → ℝ) :
    ∑ α ∈ S, ∑ β ∈ S, v α * tensorProbLegendreAffineGram a b μ₀ σ α β * v β =
      ∫ y, (μ₀ + ∑ j : Fin d, σ j * y j) *
          (∑ α ∈ S, v α * tensorProbLegendreFun a b α y) ^ 2
        ∂(Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)) := by
  simp_rw [affine_mul_sq_sum_eq]
  rw [integral_finsetSum S]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finsetSum S fun β _ ↦
      (integrable_affine_mul_tensorProbLegendreFun_mul_pi a b μ₀ σ α β).const_mul (v α * v β)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [integral_const_mul, ← tensorProbLegendreAffineGram_eq_integral hab μ₀ σ α β]; ring
  · intro α _
    exact integrable_finsetSum S fun β _ ↦
      (integrable_affine_mul_tensorProbLegendreFun_mul_pi a b μ₀ σ α β).const_mul (v α * v β)

private lemma ae_mem_Icc_pi_uniformMeasure {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∀ᵐ y ∂(Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)),
      ∀ j : Fin d, y j ∈ Set.Icc (a j) (b j) := by
  have _ : ∀ i : Fin d, IsProbabilityMeasure (uniformMeasure (a i) (b i)) :=
    fun i ↦ isProbabilityMeasure_uniformMeasure (hab i)
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval (fun i : Fin d ↦ uniformMeasure (a i) (b i)) j)
    |>.quasiMeasurePreserving.ae (ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦
      Set.Ioc_subset_Icc_self hx)

private lemma integrable_affine_mul_sq_sum_pi (a b : Fin d → ℝ) (μ₀ : ℝ) (σ : Fin d → ℝ)
    (S : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → ℝ) :
    Integrable (fun y ↦ (μ₀ + ∑ j : Fin d, σ j * y j) *
        (∑ α ∈ S, v α * tensorProbLegendreFun a b α y) ^ 2)
      (Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)) := by
  simp_rw [affine_mul_sq_sum_eq]
  exact integrable_finsetSum S fun α _ ↦ integrable_finsetSum S fun β _ ↦
    (integrable_affine_mul_tensorProbLegendreFun_mul_pi a b μ₀ σ α β).const_mul (v α * v β)

/-- **Lower eigenvalue / coercivity bound** for the affine chaos Gram matrix. -/
theorem le_sum_tensorProbLegendreAffineGram_quadratic {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {μ₀ c_min : ℝ} {σ : Fin d → ℝ}
    (hmin : ∀ y : Fin d → ℝ, (∀ j, y j ∈ Set.Icc (a j) (b j)) →
      c_min ≤ μ₀ + ∑ j : Fin d, σ j * y j)
    (S : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → ℝ) :
    c_min * ∑ α ∈ S, (v α) ^ 2 ≤
      ∑ α ∈ S, ∑ β ∈ S, v α * tensorProbLegendreAffineGram a b μ₀ σ α β * v β := by
  rw [sum_tensorProbLegendreAffineGram_quadratic hab μ₀ σ S v,
    ← integral_sq_sum_tensorProbLegendreFun_pi hab S v, ← integral_const_mul]
  have hsq : Integrable (fun y ↦ (∑ α ∈ S, v α * tensorProbLegendreFun a b α y) ^ 2)
      (Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)) := by
    simpa using integrable_affine_mul_sq_sum_pi a b 1 0 S v
  refine integral_mono_ae (hsq.const_mul c_min) (integrable_affine_mul_sq_sum_pi a b μ₀ σ S v) ?_
  filter_upwards [ae_mem_Icc_pi_uniformMeasure hab] with y hy
  exact mul_le_mul_of_nonneg_right (hmin y hy) (sq_nonneg _)

/-- **Upper eigenvalue bound** for the affine chaos Gram matrix. -/
theorem sum_tensorProbLegendreAffineGram_quadratic_le {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {μ₀ c_max : ℝ} {σ : Fin d → ℝ}
    (hmax : ∀ y : Fin d → ℝ, (∀ j, y j ∈ Set.Icc (a j) (b j)) →
      μ₀ + ∑ j : Fin d, σ j * y j ≤ c_max)
    (S : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → ℝ) :
    ∑ α ∈ S, ∑ β ∈ S, v α * tensorProbLegendreAffineGram a b μ₀ σ α β * v β ≤
      c_max * ∑ α ∈ S, (v α) ^ 2 := by
  rw [sum_tensorProbLegendreAffineGram_quadratic hab μ₀ σ S v,
    ← integral_sq_sum_tensorProbLegendreFun_pi hab S v, ← integral_const_mul]
  have hsq : Integrable (fun y ↦ (∑ α ∈ S, v α * tensorProbLegendreFun a b α y) ^ 2)
      (Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)) := by
    simpa using integrable_affine_mul_sq_sum_pi a b 1 0 S v
  refine integral_mono_ae (integrable_affine_mul_sq_sum_pi a b μ₀ σ S v) (hsq.const_mul c_max) ?_
  filter_upwards [ae_mem_Icc_pi_uniformMeasure hab] with y hy
  exact mul_le_mul_of_nonneg_right (hmax y hy) (sq_nonneg _)

/-- **Strict positive definiteness** of the affine chaos Gram matrix when `0 < c_min` bounds the
affine field from below on `∏ [a_j, b_j]` and `v` is nonzero on `S`. -/
theorem sum_tensorProbLegendreAffineGram_quadratic_pos {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {μ₀ c_min : ℝ} (hc : 0 < c_min) {σ : Fin d → ℝ}
    (hmin : ∀ y : Fin d → ℝ, (∀ j, y j ∈ Set.Icc (a j) (b j)) →
      c_min ≤ μ₀ + ∑ j : Fin d, σ j * y j)
    {S : Finset (Fin d → ℕ)} {v : (Fin d → ℕ) → ℝ} (hv : ∃ α ∈ S, v α ≠ 0) :
    0 < ∑ α ∈ S, ∑ β ∈ S, v α * tensorProbLegendreAffineGram a b μ₀ σ α β * v β := by
  rcases hv with ⟨α₀, hα₀, hv₀⟩
  have hsum_pos : 0 < ∑ α ∈ S, (v α) ^ 2 :=
    Finset.sum_pos' (fun α _ ↦ sq_nonneg (v α)) ⟨α₀, hα₀, sq_pos_of_ne_zero hv₀⟩
  exact lt_of_lt_of_le (mul_pos hc hsum_pos)
    (le_sum_tensorProbLegendreAffineGram_quadratic hab hmin S v)

/-- **Offline-online surrogate evaluation** for any linear map `L : V →ₗ[ℝ] W` applied to a
vector-valued Legendre polynomial chaos expansion `u(y) = ∑ α ∈ S, Ψ_α(y) • u_α`. -/
theorem map_sum_smul_tensorProbLegendreFun {V W : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (a b : Fin d → ℝ) (S : Finset (Fin d → ℕ))
    (u : (Fin d → ℕ) → V) (y : Fin d → ℝ) :
    L (∑ α ∈ S, tensorProbLegendreFun a b α y • u α) =
      ∑ α ∈ S, tensorProbLegendreFun a b α y • L (u α) := by
  simp only [map_sum, LinearMap.map_smul]

/-- **Offline-online scalar functional evaluation**: applying `L : V →ₗ[ℝ] ℝ` to a polynomial
chaos expansion reduces to the finite dot product `∑ α ∈ S, L (u α) * Ψ_α(y)`. -/
theorem linearFunctional_sum_smul_tensorProbLegendreFun {V : Type*}
    [AddCommMonoid V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ) (a b : Fin d → ℝ)
    (S : Finset (Fin d → ℕ)) (u : (Fin d → ℕ) → V) (y : Fin d → ℝ) :
    L (∑ α ∈ S, tensorProbLegendreFun a b α y • u α) =
      ∑ α ∈ S, L (u α) * tensorProbLegendreFun a b α y := by
  rw [map_sum_smul_tensorProbLegendreFun]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_eq_mul, mul_comm]

end MultivariateTensorLegendre

/-! ### 5. Concrete Nontriviality Witnesses (`d = 2, k = 6`, `[-√3, √3]²`) -/

section Witnesses

/-- The principal simplicial multi-index lattice for `d = 2` variables and total degree `k = 6`
has cardinality `C(8, 6) = 28`. -/
theorem card_principalLatticeFinset_two_six :
    (MvPolynomial.principalLatticeFinset 2 6).card = 28 := by
  rw [MvPolynomial.card_principalLatticeFinset]; decide

/-- Concrete nontriviality witness on `[-√3, √3]²` with `d = 2, k = 6`: the chaos expansion
`f(y) = 1 + 2 y_0 + 3 y_1` in `principalLatticeFinset 2 6` has mean `1` and variance `13 > 0`. -/
theorem exists_bivariate_pce_variance_pos :
    ∃ c : (Fin 2 → ℕ) → ℝ,
      let a : Fin 2 → ℝ := fun _ ↦ -Real.sqrt 3
      let b : Fin 2 → ℝ := fun _ ↦ Real.sqrt 3
      let S := MvPolynomial.principalLatticeFinset 2 6
      let μ := Measure.pi fun j : Fin 2 ↦ uniformMeasure (a j) (b j)
      (∫ y, (∑ α ∈ S, c α * tensorProbLegendreFun a b α y) ∂μ = 1) ∧
      (variance (fun y ↦ ∑ α ∈ S, c α * tensorProbLegendreFun a b α y) μ = 13) ∧
      (0 < variance (fun y ↦ ∑ α ∈ S, c α * tensorProbLegendreFun a b α y) μ) := by
  classical
  let e0 : Fin 2 → ℕ := Pi.single 0 1
  let e1 : Fin 2 → ℕ := Pi.single 1 1
  let c : (Fin 2 → ℕ) → ℝ :=
    fun α ↦ if α = 0 then 1 else if α = e0 then 2 else if α = e1 then 3 else 0
  refine ⟨c, ?_⟩; dsimp only
  have hab : ∀ _ : Fin 2, -Real.sqrt 3 < Real.sqrt 3 := fun _ ↦ neg_sqrt_three_lt_sqrt_three
  have h0S : (0 : Fin 2 → ℕ) ∈ MvPolynomial.principalLatticeFinset 2 6 := by
    rw [MvPolynomial.mem_principalLatticeFinset_iff]; simp
  have he0S : e0 ∈ MvPolynomial.principalLatticeFinset 2 6 := by
    rw [MvPolynomial.mem_principalLatticeFinset_iff]; simp [e0]
  have he1S : e1 ∈ MvPolynomial.principalLatticeFinset 2 6 := by
    rw [MvPolynomial.mem_principalLatticeFinset_iff]; simp [e1]
  have he0_ne_0 : e0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e0] at this
  have he1_ne_0 : e1 ≠ 0 := fun h ↦ by have := congrFun h 1; simp [e1] at this
  have he1_ne_e0 : e1 ≠ e0 := fun h ↦ by have := congrFun h 0; simp [e0, e1] at this
  have hvar : variance (fun y ↦ ∑ α ∈ MvPolynomial.principalLatticeFinset 2 6,
      c α * tensorProbLegendreFun (fun _ ↦ -Real.sqrt 3) (fun _ ↦ Real.sqrt 3) α y)
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) = 13 := by
    rw [variance_sum_tensorProbLegendreFun_pi hab h0S c]
    have hsub : ∑ α ∈ (MvPolynomial.principalLatticeFinset 2 6).erase 0, (c α) ^ 2 =
        ∑ α ∈ ({e0, e1} : Finset (Fin 2 → ℕ)), (c α) ^ 2 := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro α hα; simp only [Finset.mem_insert, Finset.mem_singleton] at hα
        rcases hα with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨he0_ne_0, he0S⟩
        · exact Finset.mem_erase.mpr ⟨he1_ne_0, he1S⟩
      · intro α hα hna
        have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna
        simp [c, hα0, hna.1, hna.2]
    rw [hsub, Finset.sum_pair he1_ne_e0.symm]
    simp [c, he0_ne_0, he1_ne_0, he1_ne_e0]; norm_num
  refine ⟨?_, hvar, by linarith⟩
  rw [integral_sum_tensorProbLegendreFun_pi hab _ c, ite_eq_left_iff.mpr (fun h ↦ absurd h0S h)]
  simp [c]

/-- Concrete positive-definiteness witness for `tensorProbLegendreAffineGram` on `[-√3, √3]²`
with `d = 2, k = 6`, mean conductivity `μ₀ = 5`, and perturbations `σ = (1, 1)`. -/
theorem exists_bivariate_affineGram_pos :
    let a : Fin 2 → ℝ := fun _ ↦ -Real.sqrt 3
    let b : Fin 2 → ℝ := fun _ ↦ Real.sqrt 3
    let S := MvPolynomial.principalLatticeFinset 2 6
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    ∀ v : (Fin 2 → ℕ) → ℝ, (∃ α ∈ S, v α ≠ 0) →
      0 < ∑ α ∈ S, ∑ β ∈ S, v α * tensorProbLegendreAffineGram a b 5 σ α β * v β := by
  intro a b S σ v hv
  have hab : ∀ j : Fin 2, a j < b j := fun _ ↦ neg_sqrt_three_lt_sqrt_three
  have hsqrt_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine sum_tensorProbLegendreAffineGram_quadratic_pos hab (c_min := 1) (by norm_num) ?_ hv
  intro y hy
  have hy0 : -Real.sqrt 3 ≤ y 0 := (hy 0).1
  have hy1 : -Real.sqrt 3 ≤ y 1 := (hy 1).1
  rw [Fin.sum_univ_two]; dsimp only [σ]; linarith

end Witnesses

end Polynomial
