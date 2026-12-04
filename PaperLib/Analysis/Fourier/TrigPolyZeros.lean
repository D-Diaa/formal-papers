module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.NormNum

/-!
# Identity Theorems for Trigonometric Polynomials and Planar Circle Coincidence

Passing to the complex unit circle $\{z \in \mathbb{C} : |z| = 1\}$ via Euler's exponential map
$\theta \mapsto e^{i\theta}$ converts every finite real trigonometric polynomial of order at most
$N$ into $e^{-i N \theta} P(e^{i\theta})$ where $P \in \mathbb{C}[X]$ has degree at most $2N$.
Because $\theta \mapsto e^{i\theta}$ is injective on any interval $[u, v] \subseteq \mathbb{R}$ of
length $v - u < 2\pi$ (and more generally on any subset on which it is injective), any finite
trigonometric polynomial with infinitely many zeros on such a set vanishes identically on
$\mathbb{R}$ and has all of its constant, cosine, and sine coefficients equal to zero. This module
develops the resulting finite-root bound, infinite-zero identity theorem, coefficient uniqueness,
low-degree harmonic specializations, and planar complex circle coincidence rigidity.

## Main declarations

* `Real.trigPoly`, `Real.trigPoly_def`, `Real.trigPoly_zero`, `Real.trigPoly_succ`,
  `Real.trigPoly_add_two_pi`, `Real.continuous_trigPoly`: real trigonometric polynomials of order
  `N` and their basic algebraic, periodicity, and continuity properties.
* `Real.trigPolyToComplexPoly`, `Real.natDegree_trigPolyToComplexPoly_le`,
  `Real.eval_trigPolyToComplexPoly_exp`, `Real.trigPoly_eq_zero_iff_eval_exp_eq_zero`,
  `Real.trigPolyToComplexPoly_eq_zero_iff`: conversion to a complex polynomial of degree at most
  `2 * N` on the unit circle and exact coefficient vanishing characterization.
* `Complex.injOn_exp_mul_I_Icc`, `Complex.injOn_exp_mul_I_Ioo`,
  `Complex.injOn_exp_mul_I_neg_pi_div_two_pi_div_two`: injectivity of `θ ↦ Complex.exp (θ * I)`
  on intervals of length `< 2 * π`.
* `Real.finite_zeros_trigPoly_on_Icc`, `Real.ncard_zeros_trigPoly_on_Icc_le`,
  `Real.eq_zero_of_trigPoly_eq_zero_on_infinite_injOn`,
  `Real.eq_zero_of_trigPoly_eq_zero_on_infinite_Icc`, `Real.forall_trigPoly_eq_zero_iff`:
  finite root bound, infinite-zero identity theorem, and global coefficient uniqueness.
* `Real.eq_zero_of_add_cos_add_sin_eq_zero`, `Complex.eq_zero_of_add_cos_add_sin_eq_zero`,
  `Complex.eq_zero_of_cos_add_sin_eq_zero_Ioo`,
  `Real.eq_zero_of_cos_sq_add_sin_sq_add_sin_mul_cos_eq_zero`,
  `Real.eq_zero_of_even_trig_deg_four_eq_zero`,
  `Real.eq_zero_of_sq_second_harmonic_eq_second_harmonic`: low-degree harmonic coefficient
  extraction corollaries.
* `Complex.eq_of_three_mem_sphere`, `Complex.eq_of_closedBall_norm_add_mul_eq_iff`,
  `Complex.eq_zero_of_forall_unit_norm_add_smul_eq`: three-point Euclidean circle uniqueness,
  disk level-set rigidity, and rotational shift vanishing.
* `Real.sin_zero_and_pi_div_two_witness`, `Real.cos_two_mul_sub_cos_sq_add_sin_sq`:
  concrete non-vacuity and identical-vanishing witnesses.
-/

@[expose] public section

namespace Real

/-! ### 1. Real Trigonometric Polynomials and Complex Polynomial Lifts -/

/-- The real trigonometric polynomial of order `N` with constant term `a₀` and cosine and sine
coefficient sequences `a, b : ℕ → ℝ`, evaluated at `θ : ℝ`:
`a₀ + ∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * θ) + b k * Real.sin (k * θ))`. -/
noncomputable def trigPoly (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a₀ + ∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * θ) + b k * Real.sin (k * θ))

/-- Definitional unfolding of `Real.trigPoly N a₀ a b θ`. -/
theorem trigPoly_def (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly N a₀ a b θ =
      a₀ + ∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * θ) + b k * Real.sin (k * θ)) := rfl

/-- Evaluation of `Real.trigPoly` at order `N = 0`. -/
@[simp, grind =]
theorem trigPoly_zero (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly 0 a₀ a b θ = a₀ := by simp [trigPoly]

/-- Inductive step incrementing the order of `Real.trigPoly` from `N` to `N + 1`. -/
theorem trigPoly_succ (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly (N + 1) a₀ a b θ =
      trigPoly N a₀ a b θ +
        (a (N + 1) * Real.cos ((N + 1 : ℕ) * θ) + b (N + 1) * Real.sin ((N + 1 : ℕ) * θ)) := by
  rw [trigPoly_def, trigPoly_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), add_assoc]

/-- Every finite real trigonometric polynomial is `2π`-periodic. -/
theorem trigPoly_add_two_pi (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly N a₀ a b (θ + 2 * Real.pi) = trigPoly N a₀ a b θ := by
  simp only [trigPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (k : ℝ) * (θ + 2 * Real.pi) = k * θ + k * (2 * Real.pi) := by ring
  rw [hk, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Every finite real trigonometric polynomial is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_trigPoly (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    Continuous (trigPoly N a₀ a b) := by
  unfold trigPoly
  fun_prop

/-- The univariate complex polynomial lift `P_{N, a₀, a, b} ∈ ℂ[X]` of degree at most `2 * N`
associated to `Real.trigPoly N a₀ a b`:
`a₀ * X ^ N + ∑ k ∈ Finset.Icc 1 N, (((a k - I * b k) / 2) * X ^ (N + k) +
  ((a k + I * b k) / 2) * X ^ (N - k))`. -/
noncomputable def trigPolyToComplexPoly (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) : Polynomial ℂ :=
  Polynomial.C (a₀ : ℂ) * Polynomial.X ^ N +
    ∑ k ∈ Finset.Icc 1 N,
      (Polynomial.C (((a k : ℂ) - Complex.I * (b k : ℂ)) / 2) * Polynomial.X ^ (N + k) +
        Polynomial.C (((a k : ℂ) + Complex.I * (b k : ℂ)) / 2) * Polynomial.X ^ (N - k))

/-- Definitional unfolding of `Real.trigPolyToComplexPoly N a₀ a b`. -/
theorem trigPolyToComplexPoly_def (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    trigPolyToComplexPoly N a₀ a b =
      Polynomial.C (a₀ : ℂ) * Polynomial.X ^ N +
        ∑ k ∈ Finset.Icc 1 N,
          (Polynomial.C (((a k : ℂ) - Complex.I * (b k : ℂ)) / 2) * Polynomial.X ^ (N + k) +
            Polynomial.C (((a k : ℂ) + Complex.I * (b k : ℂ)) / 2) * Polynomial.X ^ (N - k)) := rfl

/-- Evaluation of `Real.trigPolyToComplexPoly` at order `N = 0`. -/
@[simp, grind =]
theorem trigPolyToComplexPoly_zero (a₀ : ℝ) (a b : ℕ → ℝ) :
    trigPolyToComplexPoly 0 a₀ a b = Polynomial.C (a₀ : ℂ) := by simp [trigPolyToComplexPoly]

/-- The degree of `Real.trigPolyToComplexPoly N a₀ a b` is at most `2 * N`. -/
theorem natDegree_trigPolyToComplexPoly_le (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    (trigPolyToComplexPoly N a₀ a b).natDegree ≤ 2 * N := by
  rw [trigPolyToComplexPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_C_mul_X_pow_le (a₀ : ℂ) N |>.trans (by omega)
  · refine Polynomial.natDegree_sum_le _ _ |>.trans (Finset.sup_le fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_X_pow_le _ (N + k) |>.trans (by omega)
    · exact Polynomial.natDegree_C_mul_X_pow_le _ (N - k) |>.trans (by omega)

/-- Evaluating `Real.trigPolyToComplexPoly N a₀ a b` at `e^{iθ}` yields
`e^{i N θ} * trigPoly N a₀ a b θ`. -/
theorem eval_trigPolyToComplexPoly_exp (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    (trigPolyToComplexPoly N a₀ a b).eval (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) * (trigPoly N a₀ a b θ : ℂ) := by
  have hexp_pow : ∀ m : ℕ,
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ m = Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
    intro m
    rw [← Complex.exp_nat_mul, mul_assoc]
  rw [trigPolyToComplexPoly_def, trigPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Complex.ofReal_add, Complex.ofReal_sum, mul_add, hexp_pow N, mul_comm (a₀ : ℂ), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, hexp_pow (N + k), hexp_pow (N - k)]
  have hcos : ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) =
      (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) +
        Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    rfl
  have hsin : ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) =
      (Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) -
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    push_cast
    rfl
  have hplus : Complex.exp (((N : ℂ) + (k : ℂ)) * (θ : ℂ) * Complex.I) =
      Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hminus : Complex.exp (((N - k : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    have hNk : ((N - k : ℕ) : ℂ) + (k : ℂ) = (N : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel hk.2
    linear_combination (θ : ℂ) * Complex.I * hNk
  have hneg : Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) =
      (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hkne : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  push_cast [hcos, hsin]
  rw [hplus, hneg]
  apply mul_right_cancel₀ hkne
  calc
    (((a k : ℂ) - Complex.I * (b k : ℂ)) / 2 *
        (Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) +
      ((a k : ℂ) + Complex.I * (b k : ℂ)) / 2 *
        Complex.exp (((N - k : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
    _ = ((a k : ℂ) - Complex.I * (b k : ℂ)) / 2 *
          Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) ^ 2 +
        ((a k : ℂ) + Complex.I * (b k : ℂ)) / 2 *
          (Complex.exp (((N - k : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) := by ring
    _ = ((a k : ℂ) - Complex.I * (b k : ℂ)) / 2 *
          Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) ^ 2 +
        ((a k : ℂ) + Complex.I * (b k : ℂ)) / 2 *
          Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) := by rw [hminus]
    _ = Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
        ((a k : ℂ) *
          ((Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) + 1) / 2) +
        (b k : ℂ) *
          ((1 - Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * Complex.I / 2)) := by ring
    _ = (Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
        ((a k : ℂ) *
          ((Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) +
            (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))⁻¹) / 2) +
        (b k : ℂ) *
          (((Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))⁻¹ -
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * Complex.I / 2))) *
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        have hinv : (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))⁻¹ *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) = 1 := inv_mul_cancel₀ hkne
        linear_combination (-Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
          ((a k : ℂ) + (b k : ℂ) * Complex.I) / 2) * hinv

/-- A real trigonometric polynomial vanishes at `θ` if and only if its complex polynomial lift
vanishes at `e^{iθ}`. -/
theorem trigPoly_eq_zero_iff_eval_exp_eq_zero (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly N a₀ a b θ = 0 ↔
      (trigPolyToComplexPoly N a₀ a b).eval (Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
  rw [eval_trigPolyToComplexPoly_exp, mul_eq_zero,
    or_iff_right (Complex.exp_ne_zero _), Complex.ofReal_eq_zero]

/-- Coefficient of `X ^ N` in `Real.trigPolyToComplexPoly N a₀ a b`. -/
@[simp, grind =]
theorem coeff_trigPolyToComplexPoly_self (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    (trigPolyToComplexPoly N a₀ a b).coeff N = (a₀ : ℂ) := by
  rw [trigPolyToComplexPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Polynomial.finsetSum_coeff]
  suffices ∑ k ∈ Finset.Icc 1 N,
      (Polynomial.C (((a k : ℂ) - Complex.I * (b k : ℂ)) / 2) * Polynomial.X ^ (N + k) +
        Polynomial.C (((a k : ℂ) + Complex.I * (b k : ℂ)) / 2) * Polynomial.X ^ (N - k)).coeff N =
        0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

/-- Coefficient of `X ^ (N + k)` in `Real.trigPolyToComplexPoly N a₀ a b` for `1 ≤ k ≤ N`. -/
theorem coeff_trigPolyToComplexPoly_add {N k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    (a₀ : ℝ) (a b : ℕ → ℝ) :
    (trigPolyToComplexPoly N a₀ a b).coeff (N + k) =
      ((a k : ℂ) - Complex.I * (b k : ℂ)) / 2 := by
  have hk_bounds := Finset.mem_Icc.mp hk
  rw [trigPolyToComplexPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    ite_eq_right_iff.mpr (by omega), zero_add, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single k]
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), ite_eq_right_iff.mpr (by omega), add_zero]
  · intro j hj hjk
    have hj_bounds := Finset.mem_Icc.mp hj
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
  · intro hnot
    exact False.elim (hnot hk)

/-- Coefficient of `X ^ (N - k)` in `Real.trigPolyToComplexPoly N a₀ a b` for `1 ≤ k ≤ N`. -/
theorem coeff_trigPolyToComplexPoly_sub {N k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    (a₀ : ℝ) (a b : ℕ → ℝ) :
    (trigPolyToComplexPoly N a₀ a b).coeff (N - k) =
      ((a k : ℂ) + Complex.I * (b k : ℂ)) / 2 := by
  have hk_bounds := Finset.mem_Icc.mp hk
  rw [trigPolyToComplexPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    ite_eq_right_iff.mpr (by omega), zero_add, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single k]
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), zero_add]
  · intro j hj hjk
    have hj_bounds := Finset.mem_Icc.mp hj
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
  · intro hnot
    exact False.elim (hnot hk)

/-- The complex polynomial lift `Real.trigPolyToComplexPoly N a₀ a b` vanishes in `ℂ[X]` if and
only if `a₀ = 0` and `a k = 0 ∧ b k = 0` for every `k ∈ Finset.Icc 1 N`. -/
@[simp, grind =]
theorem trigPolyToComplexPoly_eq_zero_iff (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    trigPolyToComplexPoly N a₀ a b = 0 ↔
      a₀ = 0 ∧ ∀ k ∈ Finset.Icc 1 N, a k = 0 ∧ b k = 0 := by
  constructor
  · intro hp
    refine ⟨?_, fun k hk ↦ ?_⟩
    · have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff N) hp
      simpa using h0
    · have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N + k)) hp
      have h2 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - k)) hp
      rw [coeff_trigPolyToComplexPoly_add hk, Polynomial.coeff_zero] at h1
      rw [coeff_trigPolyToComplexPoly_sub hk, Polynomial.coeff_zero] at h2
      have ha_c : (a k : ℂ) = 0 := by linear_combination h1 + h2
      have hb_c : (b k : ℂ) = 0 := by
        have hI : Complex.I * (b k : ℂ) = 0 := by linear_combination h2 - h1
        exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
      exact ⟨Complex.ofReal_eq_zero.mp ha_c, Complex.ofReal_eq_zero.mp hb_c⟩
  · rintro ⟨ha₀, hab⟩
    rw [trigPolyToComplexPoly_def, ha₀, Complex.ofReal_zero, map_zero, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hak, hbk⟩ := hab k hk
    simp [hak, hbk]

end Real

/-! ### 2. Unit-Circle Injectivity, Finite Root Bound, and Identity Theorem -/

namespace Complex

/-- For any `u v : ℝ` with `v - u < 2 * Real.pi`, the map `θ ↦ Complex.exp (θ * Complex.I)` is
injective on `Set.Icc u v`. -/
theorem injOn_exp_mul_I_Icc {u v : ℝ} (huv : v - u < 2 * Real.pi) :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc u v) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨m, hm⟩ := heq
  have hm_real : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
    have him : ((θ₁ : ℂ) * Complex.I).im = (((θ₂ : ℂ) * Complex.I +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im) := congrArg Complex.im hm
    simpa [add_mul, mul_assoc] using him
  have hdiff : |(m : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    calc
      |(m : ℝ)| * (2 * Real.pi) = |(m : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
      _ = |θ₁ - θ₂| := by rw [show θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) by linarith]
      _ ≤ v - u := abs_sub_le_iff.mpr ⟨by linarith [hθ₁.2, hθ₂.1], by linarith [hθ₁.1, hθ₂.2]⟩
      _ < 2 * Real.pi := huv
  have hm_lt : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hm_int : |m| < 1 := by exact_mod_cast hm_lt
  have hm0 : m = 0 := Int.abs_lt_one_iff.mp hm_int
  have hm0_r : (m : ℝ) = 0 := by exact_mod_cast hm0
  rw [hm0_r, zero_mul, add_zero] at hm_real
  exact hm_real

/-- For any `u v : ℝ` with `v - u < 2 * Real.pi`, the map `θ ↦ Complex.exp (θ * Complex.I)` is
injective on `Set.Ioo u v`. -/
theorem injOn_exp_mul_I_Ioo {u v : ℝ} (huv : v - u < 2 * Real.pi) :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (Set.Ioo u v) :=
  (injOn_exp_mul_I_Icc huv).mono Set.Ioo_subset_Icc_self

/-- The map `θ ↦ Complex.exp (θ * Complex.I)` is injective on `[-(Real.pi / 2), Real.pi / 2]`. -/
theorem injOn_exp_mul_I_neg_pi_div_two_pi_div_two :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
  injOn_exp_mul_I_Icc (by linarith [Real.pi_pos])

end Complex

namespace Real

/-- If a real trigonometric polynomial of order `N` has at least one nonzero coefficient among
`a₀` and `a k, b k` (`1 ≤ k ≤ N`), then its zero set inside `[u, v]` with `v - u < 2 * Real.pi`
is finite. -/
theorem finite_zeros_trigPoly_on_Icc {N : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ} {u v : ℝ}
    (huv : v - u < 2 * Real.pi)
    (hne : ¬(a₀ = 0 ∧ ∀ k ∈ Finset.Icc 1 N, a k = 0 ∧ b k = 0)) :
    {θ ∈ Set.Icc u v | trigPoly N a₀ a b θ = 0}.Finite := by
  have hp_ne : trigPolyToComplexPoly N a₀ a b ≠ 0 := by
    rwa [ne_eq, trigPolyToComplexPoly_eq_zero_iff]
  have hroots : {z : ℂ | Polynomial.IsRoot (trigPolyToComplexPoly N a₀ a b) z}.Finite :=
    Polynomial.finite_setOfPred_isRoot hp_ne
  have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      {θ ∈ Set.Icc u v | trigPoly N a₀ a b θ = 0} :=
    (Complex.injOn_exp_mul_I_Icc huv).mono fun θ hθ ↦ hθ.1
  have himg_sub : (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) ''
      {θ ∈ Set.Icc u v | trigPoly N a₀ a b θ = 0} ⊆
      {z : ℂ | Polynomial.IsRoot (trigPolyToComplexPoly N a₀ a b) z} := by
    rintro z ⟨θ, ⟨_, hθ⟩, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← trigPoly_eq_zero_iff_eval_exp_eq_zero]
    exact hθ
  exact Set.Finite.of_finite_image (hroots.subset himg_sub) hinj

/-- If a real trigonometric polynomial of order `N` has at least one nonzero coefficient among
`a₀` and `a k, b k` (`1 ≤ k ≤ N`), then it has at most `2 * N` zeros in `[u, v]` whenever
`v - u < 2 * Real.pi`. -/
theorem ncard_zeros_trigPoly_on_Icc_le {N : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ} {u v : ℝ}
    (huv : v - u < 2 * Real.pi)
    (hne : ¬(a₀ = 0 ∧ ∀ k ∈ Finset.Icc 1 N, a k = 0 ∧ b k = 0)) :
    ({θ ∈ Set.Icc u v | trigPoly N a₀ a b θ = 0}).ncard ≤ 2 * N := by
  have hp_ne : trigPolyToComplexPoly N a₀ a b ≠ 0 := by
    rwa [ne_eq, trigPolyToComplexPoly_eq_zero_iff]
  classical
  have hroots_fin :
      ((trigPolyToComplexPoly N a₀ a b).roots.toFinset : Set ℂ).Finite :=
    (trigPolyToComplexPoly N a₀ a b).roots.toFinset.finite_toSet
  have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      {θ ∈ Set.Icc u v | trigPoly N a₀ a b θ = 0} :=
    (Complex.injOn_exp_mul_I_Icc huv).mono fun θ hθ ↦ hθ.1
  have hmaps : ∀ θ ∈ {θ ∈ Set.Icc u v | trigPoly N a₀ a b θ = 0},
      Complex.exp ((θ : ℂ) * Complex.I) ∈
        ((trigPolyToComplexPoly N a₀ a b).roots.toFinset : Set ℂ) := by
    intro θ hθ
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
      Polynomial.IsRoot.def, ← trigPoly_eq_zero_iff_eval_exp_eq_zero]
    exact hθ.2
  calc
    ({θ ∈ Set.Icc u v | trigPoly N a₀ a b θ = 0}).ncard
        ≤ ((trigPolyToComplexPoly N a₀ a b).roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard_of_injOn _ hmaps hinj hroots_fin
    _ = (trigPolyToComplexPoly N a₀ a b).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (trigPolyToComplexPoly N a₀ a b).roots :=
          Multiset.toFinset_card_le _
    _ ≤ (trigPolyToComplexPoly N a₀ a b).natDegree := Polynomial.card_roots' _
    _ ≤ 2 * N := natDegree_trigPolyToComplexPoly_le N a₀ a b

/-- Identity theorem on arbitrary injective sets: if `Real.trigPoly N a₀ a b` vanishes on an
infinite set `F ⊆ ℝ` on which `θ ↦ Complex.exp (θ * I)` is injective, then `a₀ = 0`, all
coefficients `a k` and `b k` (`1 ≤ k ≤ N`) vanish, and `Real.trigPoly N a₀ a b` vanishes identically
on `ℝ`. -/
theorem eq_zero_of_trigPoly_eq_zero_on_infinite_injOn {N : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ}
    {F : Set ℝ} (hF : F.Infinite)
    (hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) F)
    (hzero : ∀ θ ∈ F, trigPoly N a₀ a b θ = 0) :
    a₀ = 0 ∧ (∀ k ∈ Finset.Icc 1 N, a k = 0 ∧ b k = 0) ∧
      ∀ θ : ℝ, trigPoly N a₀ a b θ = 0 := by
  have himg_inf : ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' F).Infinite :=
    hF.image hinj
  have hroots_inf : {z : ℂ | Polynomial.IsRoot (trigPolyToComplexPoly N a₀ a b) z}.Infinite := by
    refine himg_inf.mono ?_
    rintro z ⟨θ, hθ, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← trigPoly_eq_zero_iff_eval_exp_eq_zero]
    exact hzero θ hθ
  have hp_zero : trigPolyToComplexPoly N a₀ a b = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ hroots_inf
  obtain ⟨ha₀, hab⟩ := (trigPolyToComplexPoly_eq_zero_iff N a₀ a b).mp hp_zero
  refine ⟨ha₀, hab, fun θ ↦ ?_⟩
  rw [trigPoly_def, ha₀, zero_add]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨hak, hbk⟩ := hab k hk
  simp [hak, hbk]

/-- Identity theorem on intervals of length `< 2 * π`: if `F ⊆ Set.Icc u v` is infinite with
`v - u < 2 * Real.pi` and `Real.trigPoly N a₀ a b` vanishes on `F`, then `a₀ = 0`, all
coefficients `a k` and `b k` (`1 ≤ k ≤ N`) vanish, and `Real.trigPoly N a₀ a b` vanishes identically
on `ℝ`. -/
theorem eq_zero_of_trigPoly_eq_zero_on_infinite_Icc {N : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ}
    {u v : ℝ} (huv : v - u < 2 * Real.pi) {F : Set ℝ} (hF_sub : F ⊆ Set.Icc u v)
    (hF_inf : F.Infinite) (hzero : ∀ θ ∈ F, trigPoly N a₀ a b θ = 0) :
    a₀ = 0 ∧ (∀ k ∈ Finset.Icc 1 N, a k = 0 ∧ b k = 0) ∧
      ∀ θ : ℝ, trigPoly N a₀ a b θ = 0 :=
  eq_zero_of_trigPoly_eq_zero_on_infinite_injOn hF_inf
    ((Complex.injOn_exp_mul_I_Icc huv).mono hF_sub) hzero

/-- Global coefficient uniqueness for `Real.trigPoly`: a real trigonometric polynomial of order `N`
vanishes identically on `ℝ` if and only if `a₀ = 0` and `a k = 0 ∧ b k = 0` for all
`k ∈ Finset.Icc 1 N`. -/
theorem forall_trigPoly_eq_zero_iff (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    (∀ θ : ℝ, trigPoly N a₀ a b θ = 0) ↔
      a₀ = 0 ∧ ∀ k ∈ Finset.Icc 1 N, a k = 0 ∧ b k = 0 := by
  constructor
  · intro hzero
    have hres := eq_zero_of_trigPoly_eq_zero_on_infinite_Icc (u := -1) (v := 1)
      (by linarith [Real.pi_gt_three]) (Set.Subset.refl _)
      (Set.Icc_infinite (by norm_num)) (fun θ _ ↦ hzero θ)
    exact ⟨hres.1, hres.2.1⟩
  · rintro ⟨ha₀, hab⟩ θ
    rw [trigPoly_def, ha₀, zero_add]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hak, hbk⟩ := hab k hk
    simp [hak, hbk]

/-! ### 3. Low-Degree Harmonic Coefficient Extraction -/

/-- If `c₀ + c₁ * Real.cos θ + c₂ * Real.sin θ = 0` for all `θ ∈ F`, where `F ⊆ Set.Icc u v` is
infinite and `v - u < 2 * Real.pi`, then `c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0`. -/
theorem eq_zero_of_add_cos_add_sin_eq_zero {u v : ℝ} (huv : v - u < 2 * Real.pi)
    {F : Set ℝ} (hF_sub : F ⊆ Set.Icc u v) (hF_inf : F.Infinite)
    {c₀ c₁ c₂ : ℝ} (hzero : ∀ θ ∈ F, c₀ + c₁ * Real.cos θ + c₂ * Real.sin θ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let a : ℕ → ℝ := fun k ↦ if k = 1 then c₁ else 0
  let b : ℕ → ℝ := fun k ↦ if k = 1 then c₂ else 0
  have htp : ∀ θ ∈ F, trigPoly 1 c₀ a b θ = 0 := by
    intro θ hθ
    rw [trigPoly_def]
    simpa [a, b, add_assoc] using hzero θ hθ
  obtain ⟨hc₀, hab, _⟩ := eq_zero_of_trigPoly_eq_zero_on_infinite_Icc huv hF_sub hF_inf htp
  obtain ⟨hc₁, hc₂⟩ := hab 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  exact ⟨hc₀, by simpa [a] using hc₁, by simpa [b] using hc₂⟩

/-- If `c₁ * Real.cos θ ^ 2 + c₂ * Real.sin θ ^ 2 + c₃ * (Real.sin θ * Real.cos θ) = 0` for all
`θ ∈ F`, where `F ⊆ Set.Icc u v` is infinite and `v - u < 2 * Real.pi`, then
`c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0` (and the quadratic form vanishes for all `θ : ℝ`). -/
theorem eq_zero_of_cos_sq_add_sin_sq_add_sin_mul_cos_eq_zero {u v : ℝ}
    (huv : v - u < 2 * Real.pi) {F : Set ℝ} (hF_sub : F ⊆ Set.Icc u v)
    (hF_inf : F.Infinite) {c₁ c₂ c₃ : ℝ}
    (hzero : ∀ θ ∈ F, c₁ * Real.cos θ ^ 2 + c₂ * Real.sin θ ^ 2 +
      c₃ * (Real.sin θ * Real.cos θ) = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  let a₀ : ℝ := (c₁ + c₂) / 2
  let a : ℕ → ℝ := fun k ↦ if k = 2 then (c₁ - c₂) / 2 else 0
  let b : ℕ → ℝ := fun k ↦ if k = 2 then c₃ / 2 else 0
  have htp : ∀ θ ∈ F, trigPoly 2 a₀ a b θ = 0 := by
    intro θ hθ
    have hcos_sq : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
      rw [Real.cos_sq, add_div, two_mul]
    have hsin_sq : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
      rw [Real.sin_sq_eq_half_sub]
      ring
    have hsin_cos : Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 := by
      rw [Real.sin_two_mul]
      ring
    have hsum : trigPoly 2 a₀ a b θ =
        c₁ * Real.cos θ ^ 2 + c₂ * Real.sin θ ^ 2 + c₃ * (Real.sin θ * Real.cos θ) := by
      rw [trigPoly_def, show Finset.Icc 1 2 = {1, 2} from by decide,
        Finset.sum_pair (by decide)]
      simp only [a₀, a, b, Nat.cast_one, one_mul, Nat.cast_ofNat]
      norm_num
      rw [hcos_sq, hsin_sq, hsin_cos]
      ring
    rw [hsum]
    exact hzero θ hθ
  obtain ⟨ha₀, hab, _⟩ := eq_zero_of_trigPoly_eq_zero_on_infinite_Icc huv hF_sub hF_inf htp
  obtain ⟨ha2, hb2⟩ := hab 2 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
  dsimp [a, b] at ha2 hb2
  norm_num at ha2 hb2
  dsimp [a₀] at ha₀
  refine ⟨by linarith, by linarith, by linarith⟩

/-- If `c₀ + c₁ * Real.cos (2 * θ) + s₁ * Real.sin (2 * θ) + c₂ * Real.cos (4 * θ) +
s₂ * Real.sin (4 * θ) = 0` for all `θ ∈ F`, where `F ⊆ Set.Icc u v` is infinite and
`v - u < 2 * Real.pi`, then `c₀ = 0 ∧ c₁ = 0 ∧ s₁ = 0 ∧ c₂ = 0 ∧ s₂ = 0`. -/
theorem eq_zero_of_even_trig_deg_four_eq_zero {u v : ℝ} (huv : v - u < 2 * Real.pi)
    {F : Set ℝ} (hF_sub : F ⊆ Set.Icc u v) (hF_inf : F.Infinite)
    {c₀ c₁ s₁ c₂ s₂ : ℝ}
    (hzero : ∀ θ ∈ F, c₀ + c₁ * Real.cos (2 * θ) + s₁ * Real.sin (2 * θ) +
      c₂ * Real.cos (4 * θ) + s₂ * Real.sin (4 * θ) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ s₁ = 0 ∧ c₂ = 0 ∧ s₂ = 0 := by
  let a : ℕ → ℝ := fun k ↦ if k = 2 then c₁ else if k = 4 then c₂ else 0
  let b : ℕ → ℝ := fun k ↦ if k = 2 then s₁ else if k = 4 then s₂ else 0
  have htp : ∀ θ ∈ F, trigPoly 4 c₀ a b θ = 0 := by
    intro θ hθ
    rw [trigPoly_def, show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, a, b, Nat.cast_ofNat]
    norm_num
    linear_combination hzero θ hθ
  obtain ⟨hc₀, hab, _⟩ := eq_zero_of_trigPoly_eq_zero_on_infinite_Icc huv hF_sub hF_inf htp
  obtain ⟨ha2, hb2⟩ := hab 2 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  obtain ⟨ha4, hb4⟩ := hab 4 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
  dsimp [a, b] at ha2 hb2 ha4 hb4
  exact ⟨hc₀, by simpa using ha2, by simpa using hb2, by simpa using ha4, by simpa using hb4⟩

/-- Squared second-harmonic equality: if `(A + B * Real.cos (2 * θ) + C * Real.sin (2 * θ)) ^ 2 =
D₀ + D₁ * Real.cos (2 * θ) + D₂ * Real.sin (2 * θ)` for all `θ ∈ F` with `F ⊆ Set.Icc u v`
infinite and `v - u < 2 * Real.pi`, then `B = 0 ∧ C = 0 ∧ D₁ = 0 ∧ D₂ = 0 ∧ A ^ 2 = D₀`. -/
theorem eq_zero_of_sq_second_harmonic_eq_second_harmonic {u v : ℝ}
    (huv : v - u < 2 * Real.pi) {F : Set ℝ} (hF_sub : F ⊆ Set.Icc u v)
    (hF_inf : F.Infinite) {A B C D₀ D₁ D₂ : ℝ}
    (heq : ∀ θ ∈ F, (A + B * Real.cos (2 * θ) + C * Real.sin (2 * θ)) ^ 2 =
      D₀ + D₁ * Real.cos (2 * θ) + D₂ * Real.sin (2 * θ)) :
    B = 0 ∧ C = 0 ∧ D₁ = 0 ∧ D₂ = 0 ∧ A ^ 2 = D₀ := by
  have hzero : ∀ θ ∈ F, (A ^ 2 + (B ^ 2 + C ^ 2) / 2 - D₀) +
      (2 * A * B - D₁) * Real.cos (2 * θ) + (2 * A * C - D₂) * Real.sin (2 * θ) +
      ((B ^ 2 - C ^ 2) / 2) * Real.cos (4 * θ) + (B * C) * Real.sin (4 * θ) = 0 := by
    intro θ hθ
    have hcos_sq : Real.cos (2 * θ) ^ 2 = (1 + Real.cos (4 * θ)) / 2 := by
      have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [h4, Real.cos_sq]
      ring
    have hsin_sq : Real.sin (2 * θ) ^ 2 = (1 - Real.cos (4 * θ)) / 2 := by
      have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [h4, Real.sin_sq_eq_half_sub]
      ring
    have hsin_cos : 2 * Real.sin (2 * θ) * Real.cos (2 * θ) = Real.sin (4 * θ) := by
      have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [h4, Real.sin_two_mul (2 * θ)]
    have hdiff : (A + B * Real.cos (2 * θ) + C * Real.sin (2 * θ)) ^ 2 -
        (D₀ + D₁ * Real.cos (2 * θ) + D₂ * Real.sin (2 * θ)) = 0 :=
      sub_eq_zero.mpr (heq θ hθ)
    linear_combination hdiff - B ^ 2 * hcos_sq - C ^ 2 * hsin_sq - B * C * hsin_cos
  obtain ⟨hc0, hc1, hs1, hc2, hs2⟩ :=
    eq_zero_of_even_trig_deg_four_eq_zero huv hF_sub hF_inf hzero
  have hBC : B = 0 ∧ C = 0 := by
    rcases mul_eq_zero.mp hs2 with hB | hC
    · have hC2 : C ^ 2 = 0 := by
        have hB2 : B ^ 2 = 0 := by simp [hB]
        linarith [hc2, hB2]
      exact ⟨hB, sq_eq_zero_iff.mp hC2⟩
    · have hB2 : B ^ 2 = 0 := by
        have hC2 : C ^ 2 = 0 := by simp [hC]
        linarith [hc2, hC2]
      exact ⟨sq_eq_zero_iff.mp hB2, hC⟩
  obtain ⟨hB, hC⟩ := hBC
  have hB2 : B ^ 2 = 0 := by simp [hB]
  have hC2 : C ^ 2 = 0 := by simp [hC]
  have hAB : A * B = 0 := by simp [hB]
  have hAC : A * C = 0 := by simp [hC]
  refine ⟨hB, hC, by linarith [hc1, hAB], by linarith [hs1, hAC],
    by linarith [hc0, hB2, hC2]⟩

end Real

namespace Complex

/-- Complex-coefficient first-harmonic identity theorem: if `c₀ + c₁ * Real.cos θ +
c₂ * Real.sin θ = 0` for all `θ ∈ F`, where `F ⊆ Set.Icc u v` is infinite and `v - u < 2 * Real.pi`,
then `c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0`. -/
theorem eq_zero_of_add_cos_add_sin_eq_zero {u v : ℝ} (huv : v - u < 2 * Real.pi)
    {F : Set ℝ} (hF_sub : F ⊆ Set.Icc u v) (hF_inf : F.Infinite)
    {c₀ c₁ c₂ : ℂ}
    (hzero : ∀ θ ∈ F, c₀ + c₁ * (Real.cos θ : ℂ) + c₂ * (Real.sin θ : ℂ) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hre : ∀ θ ∈ F, c₀.re + c₁.re * Real.cos θ + c₂.re * Real.sin θ = 0 := by
    intro θ hθ
    have h := congrArg Complex.re (hzero θ hθ)
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h
  have him : ∀ θ ∈ F, c₀.im + c₁.im * Real.cos θ + c₂.im * Real.sin θ = 0 := by
    intro θ hθ
    have h := congrArg Complex.im (hzero θ hθ)
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h
  obtain ⟨hr0, hr1, hr2⟩ := Real.eq_zero_of_add_cos_add_sin_eq_zero huv hF_sub hF_inf hre
  obtain ⟨hi0, hi1, hi2⟩ := Real.eq_zero_of_add_cos_add_sin_eq_zero huv hF_sub hF_inf him
  exact ⟨Complex.ext hr0 hi0, Complex.ext hr1 hi1, Complex.ext hr2 hi2⟩

/-- Two-term complex first-harmonic identity theorem on any nonempty open interval `(α, β)`:
if `c₁ * Real.cos θ + c₂ * Real.sin θ = 0` for all `θ ∈ Set.Ioo α β` with `α < β`, then
`c₁ = 0 ∧ c₂ = 0`. -/
theorem eq_zero_of_cos_add_sin_eq_zero_Ioo {α β : ℝ} (hαβ : α < β) {c₁ c₂ : ℂ}
    (hzero : ∀ θ ∈ Set.Ioo α β, c₁ * (Real.cos θ : ℂ) + c₂ * (Real.sin θ : ℂ) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let β' : ℝ := min β (α + 1)
  have hαβ' : α < β' := lt_min hαβ (by linarith)
  have hsub : Set.Ioo α β' ⊆ Set.Icc α β' := Set.Ioo_subset_Icc_self
  have hlen : β' - α < 2 * Real.pi := by
    have h1 : β' ≤ α + 1 := min_le_right _ _
    linarith [Real.pi_gt_three]
  have hinf : (Set.Ioo α β').Infinite := Set.Ioo_infinite hαβ'
  have hzero' : ∀ θ ∈ Set.Ioo α β',
      (0 : ℂ) + c₁ * (Real.cos θ : ℂ) + c₂ * (Real.sin θ : ℂ) = 0 := by
    intro θ hθ
    rw [zero_add]
    exact hzero θ ⟨hθ.1, lt_of_lt_of_le hθ.2 (min_le_left _ _)⟩
  obtain ⟨_, hc₁, hc₂⟩ := eq_zero_of_add_cos_add_sin_eq_zero hlen hsub hinf hzero'
  exact ⟨hc₁, hc₂⟩

/-! ### 4. Planar Complex Circle Coincidence and Rotational Shift Rigidity -/

/-- Three-point uniqueness of Euclidean circles in `ℂ`: if three pairwise distinct points
`w₁, w₂, w₃ : ℂ` satisfy `‖wⱼ - c₁‖ = R₁` and `‖wⱼ - c₂‖ = R₂` for `R₁, R₂ : ℝ`, then
`c₁ = c₂ ∧ R₁ = R₂`. -/
theorem eq_of_three_mem_sphere {c₁ c₂ : ℂ} {R₁ R₂ : ℝ}
    {w₁ w₂ w₃ : ℂ} (h₁₂ : w₁ ≠ w₂) (h₂₃ : w₂ ≠ w₃) (h₁₃ : w₁ ≠ w₃)
    (hw₁₁ : ‖w₁ - c₁‖ = R₁) (hw₂₁ : ‖w₂ - c₁‖ = R₁) (hw₃₁ : ‖w₃ - c₁‖ = R₁)
    (hw₁₂ : ‖w₁ - c₂‖ = R₂) (hw₂₂ : ‖w₂ - c₂‖ = R₂) (hw₃₂ : ‖w₃ - c₂‖ = R₂) :
    c₁ = c₂ ∧ R₁ = R₂ := by
  have hc : c₁ = c₂ := by
    by_contra hcne
    let d : ℂ := c₂ - c₁
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hcne)
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let e : ℂ := star d / (‖d‖ : ℂ)
    have he_norm : ‖e‖ = 1 := by
      rw [show e = star d / (‖d‖ : ℂ) from rfl, norm_div, norm_star,
        Complex.norm_real, Real.norm_of_nonneg hd_norm_pos.le, div_self hd_norm_pos.ne']
    let u₁ : ℂ := e * (w₁ - c₁)
    let u₂ : ℂ := e * (w₂ - c₁)
    let u₃ : ℂ := e * (w₃ - c₁)
    have hu_norm : ∀ (u w : ℂ), u = e * (w - c₁) → ‖w - c₁‖ = R₁ → ‖u‖ = R₁ := by
      intro u w rfl hw
      rw [norm_mul, he_norm, one_mul, hw]
    have hu₁_norm : ‖u₁‖ = R₁ := hu_norm u₁ w₁ rfl hw₁₁
    have hu₂_norm : ‖u₂‖ = R₁ := hu_norm u₂ w₂ rfl hw₂₁
    have hu₃_norm : ‖u₃‖ = R₁ := hu_norm u₃ w₃ rfl hw₃₁
    have hline : ∀ w : ℂ, ‖w - c₁‖ = R₁ → ‖w - c₂‖ = R₂ →
        (e * (w - c₁)).re = (R₁ ^ 2 - R₂ ^ 2 + ‖d‖ ^ 2) / (2 * ‖d‖) := by
      intro w hw1 hw2
      have hsub1 : Complex.normSq (w - c₁) = R₁ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hw1]
      have hsub2 : Complex.normSq (w - c₁ - d) = R₂ ^ 2 := by
        rw [show w - c₁ - d = w - c₂ by simp [d], Complex.normSq_eq_norm_sq, hw2]
      have hre_d : 2 * ((w - c₁) * star d).re = R₁ ^ 2 - R₂ ^ 2 + ‖d‖ ^ 2 := by
        have hns : Complex.normSq (w - c₁ - d) =
            Complex.normSq (w - c₁) + Complex.normSq d - 2 * ((w - c₁) * star d).re := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rw [hsub1, hsub2, Complex.normSq_eq_norm_sq] at hns
        linarith
      have he_re : (e * (w - c₁)).re = ((w - c₁) * star d).re / ‖d‖ := by
        simp only [e, div_mul_eq_mul_div, mul_comm (star d) (w - c₁)]
        rw [Complex.div_ofReal_re]
      rw [he_re]
      have hd_ne_r : ‖d‖ ≠ 0 := hd_norm_pos.ne'
      field_simp [hd_ne_r]
      linarith [hre_d]
    set x₀ : ℝ := (R₁ ^ 2 - R₂ ^ 2 + ‖d‖ ^ 2) / (2 * ‖d‖)
    have hx₁ : u₁.re = x₀ := hline w₁ hw₁₁ hw₁₂
    have hx₂ : u₂.re = x₀ := hline w₂ hw₂₁ hw₂₂
    have hx₃ : u₃.re = x₀ := hline w₃ hw₃₁ hw₃₂
    have him_sq : u₁.im ^ 2 = R₁ ^ 2 - x₀ ^ 2 ∧ u₂.im ^ 2 = R₁ ^ 2 - x₀ ^ 2 ∧
        u₃.im ^ 2 = R₁ ^ 2 - x₀ ^ 2 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← Complex.sq_norm_sub_sq_re, hu₁_norm, hx₁]
      · rw [← Complex.sq_norm_sub_sq_re, hu₂_norm, hx₂]
      · rw [← Complex.sq_norm_sub_sq_re, hu₃_norm, hx₃]
    have him_eq : ∀ u v : ℂ, u.re = x₀ → v.re = x₀ → u.im ^ 2 = R₁ ^ 2 - x₀ ^ 2 →
        v.im ^ 2 = R₁ ^ 2 - x₀ ^ 2 → u = v ∨ u.im = -v.im := by
      intro u v hu_re hv_re hu_im hv_im
      have hsq : u.im ^ 2 = v.im ^ 2 := hu_im.trans hv_im.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inl (Complex.ext (hu_re.trans hv_re.symm) h)
      · exact Or.inr h
    have he_ne : e ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at he_norm
      norm_num at he_norm
    have hu₁₂ : u₁ ≠ u₂ := fun h ↦ h₁₂ <| by
      have hsub := mul_left_cancel₀ he_ne h
      exact sub_left_inj.mp hsub
    have hu₂₃ : u₂ ≠ u₃ := fun h ↦ h₂₃ <| by
      have hsub := mul_left_cancel₀ he_ne h
      exact sub_left_inj.mp hsub
    have hu₁₃ : u₁ ≠ u₃ := fun h ↦ h₁₃ <| by
      have hsub := mul_left_cancel₀ he_ne h
      exact sub_left_inj.mp hsub
    have h12_neg : u₁.im = -u₂.im :=
      (him_eq u₁ u₂ hx₁ hx₂ him_sq.1 him_sq.2.1).resolve_left hu₁₂
    have h13_neg : u₁.im = -u₃.im :=
      (him_eq u₁ u₃ hx₁ hx₃ him_sq.1 him_sq.2.2).resolve_left hu₁₃
    have h23_eq : u₂ = u₃ := Complex.ext (hx₂.trans hx₃.symm) (by linarith)
    exact hu₂₃ h23_eq
  refine ⟨hc, ?_⟩
  rw [← hw₁₁, ← hw₁₂, hc]

/-- Disk level-set rigidity: if `0 < ρ`, `0 < a`, `0 < r₁`, `0 < r₂`, the strict annular
inequalities `‖z₁‖ - r₁ * ρ < a < ‖z₁‖ + r₁ * ρ` hold, and the circle `‖z₁ + r₁ * w‖ = a`
coincides with `‖z₂ + r₂ * w‖ = a` on the closed disk `‖w‖ ≤ ρ`, then `r₁ = r₂ ∧ z₁ = z₂`. -/
theorem eq_of_closedBall_norm_add_mul_eq_iff {ρ a r₁ r₂ : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {z₁ z₂ : ℂ}
    (hlo : ‖z₁‖ - r₁ * ρ < a) (hhi : a < ‖z₁‖ + r₁ * ρ)
    (hiff : ∀ w : ℂ, ‖w‖ ≤ ρ → (‖z₁ + (r₁ : ℂ) * w‖ = a ↔ ‖z₂ + (r₂ : ℂ) * w‖ = a)) :
    r₁ = r₂ ∧ z₁ = z₂ := by
  let c₁ : ℂ := -z₁ / (r₁ : ℂ)
  let c₂ : ℂ := -z₂ / (r₂ : ℂ)
  let R₁ : ℝ := a / r₁
  let R₂ : ℝ := a / r₂
  have hR₁ : 0 < R₁ := div_pos ha hr₁
  have hc₁_norm : ‖c₁‖ = ‖z₁‖ / r₁ := by
    rw [show c₁ = -z₁ / (r₁ : ℂ) from rfl, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr₁.le]
  have hdist_lt : |‖c₁‖ - R₁| < ρ := by
    rw [hc₁_norm, abs_lt]
    constructor
    · have h1 : a / r₁ < (‖z₁‖ + r₁ * ρ) / r₁ := div_lt_div_of_pos_right hhi hr₁
      rw [add_div, mul_div_cancel_left₀ _ hr₁.ne'] at h1
      change -ρ < ‖z₁‖ / r₁ - R₁
      dsimp [R₁]
      linarith
    · have h1 : (‖z₁‖ - r₁ * ρ) / r₁ < a / r₁ := div_lt_div_of_pos_right hlo hr₁
      rw [sub_div, mul_div_cancel_left₀ _ hr₁.ne'] at h1
      change ‖z₁‖ / r₁ - R₁ < ρ
      dsimp [R₁]
      linarith
  have hbase_sq : (‖c₁‖ - R₁) ^ 2 < ρ ^ 2 := by
    rw [← sq_abs (‖c₁‖ - R₁)]
    exact pow_lt_pow_left₀ hdist_lt (abs_nonneg _) (by decide)
  let u₀ : ℂ := if c₁ = 0 then 1 else c₁ / (‖c₁‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    by_cases hc0 : c₁ = 0
    · simp [u₀, hc0]
    · have hpos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc0
      have hu0_eq : u₀ = c₁ / (‖c₁‖ : ℂ) := by simp [u₀, hc0]
      rw [hu0_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have hc₁_eq : c₁ = (‖c₁‖ : ℂ) * u₀ := by
    by_cases hc0 : c₁ = 0
    · simp [hc0]
    · simp only [u₀, hc0, ↓reduceIte]
      have hne : (‖c₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc0).ne'
      field_simp [hne]
  let pt : ℝ → ℂ := fun ψ ↦ c₁ - (R₁ : ℂ) * (u₀ * Complex.exp ((ψ : ℂ) * Complex.I))
  have hpt_dist₁ : ∀ ψ : ℝ, ‖pt ψ - c₁‖ = R₁ := by
    intro ψ
    have hexp_norm : ‖Complex.exp ((ψ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ψ
    calc
      ‖pt ψ - c₁‖ = ‖-((R₁ : ℂ) * (u₀ * Complex.exp ((ψ : ℂ) * Complex.I)))‖ := by
        simp [pt]
      _ = ‖(R₁ : ℂ)‖ * (‖u₀‖ * ‖Complex.exp ((ψ : ℂ) * Complex.I)‖) := by
        rw [norm_neg, norm_mul, norm_mul]
      _ = R₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le, hu₀_norm, hexp_norm]; ring
  have hpt_norm_sq : ∀ ψ : ℝ, ‖pt ψ‖ ^ 2 =
      (‖c₁‖ - R₁) ^ 2 + 2 * ‖c₁‖ * R₁ * (1 - Real.cos ψ) := by
    intro ψ
    have hpt_rew : pt ψ = ((‖c₁‖ : ℂ) - (R₁ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) * u₀ := by
      dsimp [pt]
      calc
        c₁ - (R₁ : ℂ) * (u₀ * Complex.exp ((ψ : ℂ) * Complex.I))
            = (‖c₁‖ : ℂ) * u₀ - (R₁ : ℂ) * (u₀ * Complex.exp ((ψ : ℂ) * Complex.I)) := by
              rw [← hc₁_eq]
        _ = ((‖c₁‖ : ℂ) - (R₁ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) * u₀ := by ring
    rw [hpt_rew, norm_mul, hu₀_norm, mul_one, ← Complex.normSq_eq_norm_sq]
    have hsub : ((‖c₁‖ : ℂ) - (R₁ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)).re =
        ‖c₁‖ - R₁ * Real.cos ψ := by
      simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : ((‖c₁‖ : ℂ) - (R₁ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)).im =
        -(R₁ * Real.sin ψ) := by
      simp [Complex.exp_mul_I, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hsub, him]
    have hpy := Real.cos_sq_add_sin_sq ψ
    linear_combination R₁ ^ 2 * hpy
  let δ : ℝ := min (Real.pi / 4) (Real.sqrt ((ρ ^ 2 - (‖c₁‖ - R₁) ^ 2) /
      (2 * ‖c₁‖ * R₁ + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (by positivity) (Real.sqrt_pos.mpr ?_)
    exact div_pos (sub_pos.mpr hbase_sq) (by positivity)
  have hpt_le : ∀ ψ : ℝ, |ψ| ≤ δ → ‖pt ψ‖ ≤ ρ := by
    intro ψ hψ
    have hcos_ge : 1 - Real.cos ψ ≤ ψ ^ 2 / 2 := by
      have hhalf : 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 := by
        have hcos := Real.cos_two_mul' (ψ / 2)
        have hpy := Real.cos_sq_add_sin_sq (ψ / 2)
        have h2 : 2 * (ψ / 2) = ψ := by ring
        rw [h2] at hcos
        linarith
      have hsin_le : Real.sin (ψ / 2) ^ 2 ≤ (ψ / 2) ^ 2 := Real.sin_sq_le_sq
      linarith [hhalf, hsin_le]
    have hψ_sq : ψ ^ 2 ≤ (ρ ^ 2 - (‖c₁‖ - R₁) ^ 2) / (2 * ‖c₁‖ * R₁ + 1) := by
      have hle_sqrt : |ψ| ≤ Real.sqrt ((ρ ^ 2 - (‖c₁‖ - R₁) ^ 2) / (2 * ‖c₁‖ * R₁ + 1)) :=
        hψ.trans (min_le_right _ _)
      calc
        ψ ^ 2 = |ψ| ^ 2 := (sq_abs ψ).symm
        _ ≤ (Real.sqrt ((ρ ^ 2 - (‖c₁‖ - R₁) ^ 2) / (2 * ‖c₁‖ * R₁ + 1))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hle_sqrt 2
        _ = (ρ ^ 2 - (‖c₁‖ - R₁) ^ 2) / (2 * ‖c₁‖ * R₁ + 1) :=
            Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hbase_sq.le) (by positivity))
    have hsq_le : ‖pt ψ‖ ^ 2 ≤ ρ ^ 2 := by
      rw [hpt_norm_sq ψ]
      have h1 : 2 * ‖c₁‖ * R₁ * (1 - Real.cos ψ) ≤ 2 * ‖c₁‖ * R₁ * (ψ ^ 2 / 2) := by
        gcongr
      have h2 : 2 * ‖c₁‖ * R₁ * (ψ ^ 2 / 2) ≤ (2 * ‖c₁‖ * R₁ + 1) * ψ ^ 2 := by
        have hmul : ‖c₁‖ * R₁ * ψ ^ 2 ≤ (2 * ‖c₁‖ * R₁ + 1) * ψ ^ 2 := by
          gcongr
          linarith [mul_nonneg (norm_nonneg c₁) hR₁.le]
        linarith
      have h3 : (2 * ‖c₁‖ * R₁ + 1) * ψ ^ 2 ≤ ρ ^ 2 - (‖c₁‖ - R₁) ^ 2 := by
        have hpos : 0 < 2 * ‖c₁‖ * R₁ + 1 := by positivity
        exact (le_div_iff₀' hpos).mp hψ_sq
      linarith
    nlinarith [norm_nonneg (pt ψ), hρ]
  have hpt_mem₂ : ∀ ψ : ℝ, |ψ| ≤ δ → ‖pt ψ - c₂‖ = R₂ := by
    intro ψ hψ
    have hw_le : ‖pt ψ‖ ≤ ρ := hpt_le ψ hψ
    have h1 : ‖z₁ + (r₁ : ℂ) * pt ψ‖ = a := by
      have heq : z₁ + (r₁ : ℂ) * pt ψ = (r₁ : ℂ) * (pt ψ - c₁) := by
        have hr1ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
        simp only [c₁]
        field_simp [hr1ne]
        ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le, hpt_dist₁ ψ]
      change r₁ * (a / r₁) = a
      field_simp [hr₁.ne']
    have h2 : ‖z₂ + (r₂ : ℂ) * pt ψ‖ = a := (hiff (pt ψ) hw_le).mp h1
    have heq2 : z₂ + (r₂ : ℂ) * pt ψ = (r₂ : ℂ) * (pt ψ - c₂) := by
      have hr2ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
      simp only [c₂]
      field_simp [hr2ne]
      ring
    rw [heq2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂.le] at h2
    exact (eq_div_iff hr₂.ne').mpr (by linarith)
  have hpt_inj : ∀ ψ₁ ψ₂ : ℝ, |ψ₁| ≤ δ → |ψ₂| ≤ δ → pt ψ₁ = pt ψ₂ → ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂ hψ₁ hψ₂ hpt_eq
    have hδ_le : δ ≤ Real.pi / 4 := min_le_left _ _
    have hIcc₁ : ψ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [abs_le.mp hψ₁]
    have hIcc₂ : ψ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [abs_le.mp hψ₂]
    have hR1ne : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
    have hu0ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu₀_norm
      norm_num at hu₀_norm
    have hexp_eq : Complex.exp ((ψ₁ : ℂ) * Complex.I) = Complex.exp ((ψ₂ : ℂ) * Complex.I) := by
      have hsub : (R₁ : ℂ) * (u₀ * Complex.exp ((ψ₁ : ℂ) * Complex.I)) =
          (R₁ : ℂ) * (u₀ * Complex.exp ((ψ₂ : ℂ) * Complex.I)) := by
        linear_combination -hpt_eq
      exact mul_left_cancel₀ hu0ne (mul_left_cancel₀ hR1ne hsub)
    exact Complex.injOn_exp_mul_I_neg_pi_div_two_pi_div_two hIcc₁ hIcc₂ hexp_eq
  have hneg_δ : |-δ| ≤ δ := by rw [abs_neg, abs_of_pos hδ_pos]
  have hzero_δ : |(0 : ℝ)| ≤ δ := by rw [abs_zero]; exact hδ_pos.le
  have hpos_δ : |δ| ≤ δ := by rw [abs_of_pos hδ_pos]
  have h12 : pt (-δ) ≠ pt 0 := fun h ↦ by linarith [hpt_inj (-δ) 0 hneg_δ hzero_δ h]
  have h23 : pt 0 ≠ pt δ := fun h ↦ by linarith [hpt_inj 0 δ hzero_δ hpos_δ h]
  have h13 : pt (-δ) ≠ pt δ := fun h ↦ by linarith [hpt_inj (-δ) δ hneg_δ hpos_δ h]
  obtain ⟨hc_eq, hR_eq⟩ := eq_of_three_mem_sphere h12 h23 h13
    (hpt_dist₁ (-δ)) (hpt_dist₁ 0) (hpt_dist₁ δ)
    (hpt_mem₂ (-δ) hneg_δ) (hpt_mem₂ 0 hzero_δ) (hpt_mem₂ δ hpos_δ)
  have hr_eq : r₁ = r₂ := by
    have hdiv : a / r₁ = a / r₂ := hR_eq
    field_simp [hr₁.ne', hr₂.ne'] at hdiv
    nlinarith
  refine ⟨hr_eq, ?_⟩
  subst hr_eq
  have hc_eq' : -z₁ / (r₁ : ℂ) = -z₂ / (r₁ : ℂ) := hc_eq
  have hr1ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  exact neg_inj.mp (div_left_inj₀ hr1ne |>.mp hc_eq')

/-- Rotational invariance forces vanishing shift: if `0 < r`, `w₀ ≠ 0`, and
`‖z + (r : ℂ) * (lam * w₀)‖ = a` for all `lam : ℂ` with `‖lam‖ = 1`, then `z = 0 ∧ r * ‖w₀‖ = a`. -/
theorem eq_zero_of_forall_unit_norm_add_smul_eq {r a : ℝ} (hr : 0 < r)
    {z w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hconst : ∀ lam : ℂ, ‖lam‖ = 1 → ‖z + (r : ℂ) * (lam * w₀)‖ = a) :
    z = 0 ∧ r * ‖w₀‖ = a := by
  have h1 : ‖z + (r : ℂ) * w₀‖ = a := by simpa using hconst 1 norm_one
  have hm1 : ‖z - (r : ℂ) * w₀‖ = a := by simpa [sub_eq_add_neg] using hconst (-1) (by simp)
  have hi : ‖z + (r : ℂ) * (Complex.I * w₀)‖ = a := hconst Complex.I norm_I
  have hmi : ‖z - (r : ℂ) * (Complex.I * w₀)‖ = a := by
    simpa [sub_eq_add_neg] using hconst (-Complex.I) (by simp)
  have hre : 4 * r * (star z * w₀).re = 0 := by
    have hdiff : Complex.normSq (z + (r : ℂ) * w₀) = Complex.normSq (z - (r : ℂ) * w₀) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1, hm1]
    have hre_id : Complex.normSq (z + (r : ℂ) * w₀) - Complex.normSq (z - (r : ℂ) * w₀) =
        4 * r * (star z * w₀).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    linarith [sub_eq_zero.mpr hdiff, hre_id]
  have him : 4 * r * (star z * w₀).im = 0 := by
    have hdiff : Complex.normSq (z + (r : ℂ) * (Complex.I * w₀)) =
        Complex.normSq (z - (r : ℂ) * (Complex.I * w₀)) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hi, hmi]
    have him_id : Complex.normSq (z + (r : ℂ) * (Complex.I * w₀)) -
        Complex.normSq (z - (r : ℂ) * (Complex.I * w₀)) = -4 * r * (star z * w₀).im := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    linarith [sub_eq_zero.mpr hdiff, him_id]
  have hre0 : (star z * w₀).re = 0 := (mul_eq_zero.mp hre).resolve_left (by positivity)
  have him0 : (star z * w₀).im = 0 := (mul_eq_zero.mp him).resolve_left (by positivity)
  have hz_star0 : star z = 0 := (mul_eq_zero.mp (Complex.ext hre0 him0)).resolve_right hw₀
  have hz0 : z = 0 := star_eq_zero.mp hz_star0
  refine ⟨hz0, ?_⟩
  rw [hz0, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h1
  exact h1

end Complex

/-! ### 5. Concrete Positive and Negative Witnesses -/

namespace Real

/-- Negative witness showing that finitely many zeros of a trigonometric polynomial on
`[-(Real.pi / 2), Real.pi / 2]` do not force identical vanishing: `Real.sin` vanishes at `0` in
`[-(Real.pi / 2), Real.pi / 2]` yet `Real.sin (Real.pi / 2) = 1 ≠ 0`. -/
theorem sin_zero_and_pi_div_two_witness :
    (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧ Real.sin 0 = 0 ∧
      Real.sin (Real.pi / 2) = 1 ∧ Real.sin (Real.pi / 2) ≠ 0 :=
  ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    Real.sin_zero, Real.sin_pi_div_two, by simp⟩

/-- Positive identity witness on `ℝ`: the second-degree real trigonometric identity
`Real.cos (2 * θ) - Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0` holds for all `θ : ℝ`. -/
theorem cos_two_mul_sub_cos_sq_add_sin_sq (θ : ℝ) :
    Real.cos (2 * θ) - Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 := by
  rw [Real.cos_two_mul']; ring

end Real

end
