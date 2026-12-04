module

public import PaperLib.NumberTheory.GaussSum.WeightedGaussSum.Basic

/-!
# Power-Weighted Exponential Sums, Cayley Reciprocal-Sine Polynomials, and Trigonometric Sums

This module develops the differentiation and generating-function machinery linking power-weighted
exponential sums over $k$-th roots of unity to Bernoulli polynomials, Euler-operator rational
functions, and even reciprocal-sine sums over reduced residues modulo $k$, formalized under
standard Lean axioms:

1. **Euler-operator differentiation numerators & Leibniz formula**: defines
   `PaperLib.Polynomial.eulerKernelNum`, evaluates
   `iteratedDeriv n (fun z ↦ (Complex.exp z - 1)⁻¹) w` when `Complex.exp w ≠ 1` with continuity
   (`PaperLib.Complex.tendsto_iteratedDeriv_inv_exp_sub_one`), and proves Leibniz differentiation
   formulas for `∑ j ∈ Icc 1 (k - 1), j^r * exp(±2π i m j / k)` and arbitrary nontrivial $k$-th
   roots of unity.
2. **Low-degree root-of-unity exponential sums**: closed forms for
   `∑ j ∈ Icc 1 (k - 1), j^r * α^j` and `j^r * (α⁻¹)^j` for `r = 1, 2, 3, 4` when `α^k = 1`,
   `α ≠ 1`.
3. **Cayley ratio, $Y$-polynomial identity & Bernoulli-root collapse**: defines
   `PaperLib.Complex.cayleySinRatio` and `PaperLib.Polynomial.sinSqDerivPoly`, proves
   `PaperLib.Polynomial.eulerKernelNum_two_mul_sub_one_eq_sinSqDerivPoly`, and derives
   `PaperLib.Complex.sum_bernoulli_eval_mul_root` via formal power series.
4. **Even reciprocal-sine sums, $Y$-power sums & reflection vanishing**: evaluates
   `∑_{(m,k)=1} P_p(sin⁻²(πm/k))` via `PaperLib.DirichletCharacter.LFunction_one_two_mul`, proves
   Jordan totient rationality for general `p ≥ 1`, gives explicit formulas for `sin⁻²ᵖ(πm/k)` and
   `Y(m)^p` (`p = 1, 2, 3, 4`), and proves odd-cosine/cotangent reflection vanishing.

## Main definitions

- `PaperLib.Polynomial.eulerKernelNum`: Euler-operator differentiation numerator polynomials in
  `ℚ[X]`.
- `PaperLib.Complex.cayleySinRatio`: Cayley rational map `z ↦ -4 * z / (z - 1) ^ 2`.
- `PaperLib.Polynomial.sinSqDerivPoly`: recursive $Y$-polynomials `P_p(Y) ∈ ℚ[Y]`.

## Main results

- `PaperLib.Polynomial.eulerKernelNum_def`, `PaperLib.Polynomial.eulerKernelNum_zero`,
  `PaperLib.Polynomial.eulerKernelNum_succ`, `PaperLib.Polynomial.eulerKernelNum_one`,
  `PaperLib.Polynomial.eulerKernelNum_two`, `PaperLib.Polynomial.eulerKernelNum_three`.
- `PaperLib.Complex.iteratedDeriv_inv_exp_sub_one`,
  `PaperLib.Complex.tendsto_iteratedDeriv_inv_exp_sub_one`,
  `PaperLib.Complex.sum_Icc_pow_mul_exp_eq_iteratedDeriv`,
  `PaperLib.Complex.sum_Icc_pow_mul_exp_neg_eq_iteratedDeriv`,
  `PaperLib.Complex.sum_Icc_pow_mul_root_eq_eulerKernelNum`,
  `PaperLib.Complex.sum_Icc_pow_mul_inv_root_eq_eulerKernelNum`.
- `PaperLib.Complex.sum_Icc_one_mul_root`, `PaperLib.Complex.sum_Icc_one_mul_inv_root`,
  `PaperLib.Complex.sum_Icc_one_mul_inv_root_eq_neg_mul`,
  `PaperLib.Complex.sum_Icc_sq_mul_root`, `PaperLib.Complex.sum_Icc_sq_mul_inv_root`,
  `PaperLib.Complex.sum_Icc_sq_mul_inv_root_eq_sub`,
  `PaperLib.Complex.sum_Icc_cube_mul_root`, `PaperLib.Complex.sum_Icc_cube_mul_inv_root`,
  `PaperLib.Complex.sum_Icc_pow_four_mul_root`,
  `PaperLib.Complex.sum_Icc_pow_four_mul_inv_root`.
- `PaperLib.Complex.cayleySinRatio_def`, `PaperLib.Complex.cayleySinRatio_zero`,
  `PaperLib.Complex.cayleySinRatio_one`, `PaperLib.Complex.cayleySinRatio_inv`,
  `PaperLib.Complex.cayleySinRatio_exp`, `PaperLib.Complex.cayleySinRatio_exp_two_pi_mul_div`.
- `PaperLib.Polynomial.sinSqDerivPoly_def`, `PaperLib.Polynomial.sinSqDerivPoly_zero`,
  `PaperLib.Polynomial.sinSqDerivPoly_one`, `PaperLib.Polynomial.sinSqDerivPoly_succ`,
  `PaperLib.Polynomial.sinSqDerivPoly_two`, `PaperLib.Polynomial.sinSqDerivPoly_three`,
  `PaperLib.Polynomial.sinSqDerivPoly_four`, `PaperLib.Polynomial.sinSqDerivPoly_eval_zero`,
  `PaperLib.Polynomial.sinSqDerivPoly_ne_zero`, `PaperLib.Polynomial.sinSqDerivPoly_natDegree`,
  `PaperLib.Polynomial.sinSqDerivPoly_leadingCoeff`,
  `PaperLib.Polynomial.eulerKernelNum_two_mul_sub_one_eq_sinSqDerivPoly`.
- `PaperLib.Complex.sum_range_bernoulli_eval_mul_root`,
  `PaperLib.Complex.sum_bernoulli_eval_mul_root`,
  `PaperLib.Complex.sum_coprime_aeval_sinSqDerivPoly_eq_LFunction`,
  `PaperLib.Real.sum_coprime_aeval_sinSqDerivPoly`,
  `PaperLib.Real.exists_coeffs_sum_coprime_inv_sin_pow`.
- `PaperLib.Real.sum_coprime_inv_sin_sq`, `PaperLib.Real.sum_coprime_inv_sin_pow_four`,
  `PaperLib.Real.sum_coprime_inv_sin_pow_six`, `PaperLib.Real.sum_coprime_inv_sin_pow_eight`,
  `PaperLib.Complex.sum_coprime_root_Y_pow_one`, `PaperLib.Complex.sum_coprime_root_Y_pow_two`,
  `PaperLib.Complex.sum_coprime_root_Y_pow_three`,
  `PaperLib.Complex.sum_coprime_root_Y_pow_four`,
  `PaperLib.Real.sum_coprime_cos_pow_div_sin_pow_eq_zero`,
  `PaperLib.Real.sum_coprime_cot_eq_zero`.

## References

- E. Alkan, *Values of Dirichlet $L$-functions, Gauss sums and trigonometric sums*, Ramanujan J.
  **26** (2011), no. 3, 375–398, `doi:10.1007/s11139-010-9292-8`.
- E. Alkan, *On the mean square average of special values of $L$-functions*, J. Number Theory
  **131** (2011), no. 8, 1470–1485, `doi:10.1016/j.jnt.2011.02.013`.
- B. C. Berndt and R. J. Evans, *Sums of Gauss, Eisenstein, Jacobi, Jacobsthal, and Brewer*,
  Illinois J. Math. **23** (1979), no. 3, 374–437, `doi:10.1215/ijm/1256048104`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer-Verlag, New York, 1990, `ISBN 0-387-97329-X`,
  `doi:10.1007/978-1-4757-2103-4`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, New York, 1976,
  `ISBN 978-1-4419-2805-4`, `doi:10.1007/978-1-4757-5579-4`.
-/

public section

open scoped Real Topology

namespace PaperLib.Polynomial

/-! ### Euler-operator derivative numerators -/

section EulerKernelNum

/-- Numerator polynomials `N_n(X) ∈ ℚ[X]` for the iterated derivatives of `(e^w - 1)⁻¹`,
satisfying `(d^n / dw^n) (e^w - 1)⁻¹ = N_n(e^w) / (e^w - 1)^(n + 1)`. -/
noncomputable def eulerKernelNum : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
    Polynomial.X *
      ((Polynomial.X - 1) * Polynomial.derivative (eulerKernelNum n) -
        ((n + 1 : ℕ) : Polynomial ℚ) * eulerKernelNum n)

/-- Unfolded recursive definition of `PaperLib.Polynomial.eulerKernelNum`. -/
theorem eulerKernelNum_def (n : ℕ) :
    eulerKernelNum n =
      match n with
      | 0 => 1
      | m + 1 =>
        Polynomial.X *
          ((Polynomial.X - 1) * Polynomial.derivative (eulerKernelNum m) -
            ((m + 1 : ℕ) : Polynomial ℚ) * eulerKernelNum m) := by
  cases n <;> rfl

/-- Base case `eulerKernelNum 0 = 1`. -/
@[simp, grind =] theorem eulerKernelNum_zero : eulerKernelNum 0 = 1 := by rfl

/-- Step recurrence for `PaperLib.Polynomial.eulerKernelNum`. -/
@[grind =]
theorem eulerKernelNum_succ (n : ℕ) :
    eulerKernelNum (n + 1) =
      Polynomial.X *
        ((Polynomial.X - 1) * Polynomial.derivative (eulerKernelNum n) -
          ((n + 1 : ℕ) : Polynomial ℚ) * eulerKernelNum n) := by rfl

/-- Explicit evaluation `eulerKernelNum 1 = -X`. -/
@[simp, grind =]
theorem eulerKernelNum_one : eulerKernelNum 1 = -Polynomial.X := by
  rw [eulerKernelNum_succ, eulerKernelNum_zero]; simp

/-- Explicit evaluation `eulerKernelNum 2 = X ^ 2 + X`. -/
@[simp, grind =]
theorem eulerKernelNum_two : eulerKernelNum 2 = Polynomial.X ^ 2 + Polynomial.X := by
  rw [eulerKernelNum_succ, eulerKernelNum_one]; simp; ring

/-- Explicit evaluation `eulerKernelNum 3 = -X ^ 3 - 4 * X ^ 2 - X`. -/
@[simp, grind =]
theorem eulerKernelNum_three :
    eulerKernelNum 3 = -Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 - Polynomial.X := by
  rw [eulerKernelNum_succ, eulerKernelNum_two]; simp; ring

private lemma hasDerivAt_aeval_poly_div_pow (N : Polynomial ℚ) (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w N / (w - 1) ^ (m + 1))
      (Polynomial.aeval z
          ((Polynomial.X - 1) * N.derivative - ((m + 1 : ℕ) : Polynomial ℚ) * N) /
        (z - 1) ^ (m + 2))
      z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hden : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (z - 1) ^ m) z := by
    refine ((hasDerivAt_pow (m + 1) (z - 1)).comp z ((hasDerivAt_id z).sub_const 1)).congr_deriv ?_
    simp [Nat.cast_add_one]
  refine ((N.hasDerivAt_aeval z).div hden (pow_ne_zero (m + 1) hsub)).congr_deriv ?_
  simp only [map_mul, map_sub, map_one, Polynomial.aeval_X, map_natCast]
  rw [show (z - 1) ^ (m + 1) = (z - 1) ^ m * (z - 1) by rw [pow_succ],
    show (z - 1) ^ (m + 2) = (z - 1) ^ m * (z - 1) ^ 2 by rw [pow_add]]
  field_simp [hsub, pow_ne_zero m hsub]

end EulerKernelNum

end PaperLib.Polynomial

namespace PaperLib.Complex

open _root_.Complex

/-! ### Iterated derivatives of `(exp w - 1)⁻¹` and Leibniz differentiation formula -/

section ExpSubOneIteratedDeriv

private lemma isOpen_exp_ne_one : IsOpen {z : ℂ | Complex.exp z ≠ 1} :=
  continuous_exp.isOpen_preimage {1}ᶜ isOpen_compl_singleton

private lemma contDiffAt_inv_exp_sub_one (n : ℕ) {w : ℂ} (hw : Complex.exp w ≠ 1) :
    ContDiffAt ℂ n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) w :=
  (contDiff_exp.contDiffAt.sub contDiffAt_const).inv (sub_ne_zero.mpr hw)

/-- Every iterated derivative of `z ↦ (Complex.exp z - 1)⁻¹` away from `2π i ℤ` is a rational
function of `Complex.exp w` with numerator `PaperLib.Polynomial.eulerKernelNum n`. -/
theorem iteratedDeriv_inv_exp_sub_one (n : ℕ) {w : ℂ} (hw : Complex.exp w ≠ 1) :
    iteratedDeriv n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) w =
      Polynomial.aeval (Complex.exp w) (Polynomial.eulerKernelNum n) /
        (Complex.exp w - 1) ^ (n + 1) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have heq :
        iteratedDeriv n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) =ᶠ[𝓝 w]
          fun z : ℂ ↦ Polynomial.aeval (Complex.exp z) (Polynomial.eulerKernelNum n) /
            (Complex.exp z - 1) ^ (n + 1) := by
      filter_upwards [isOpen_exp_ne_one.mem_nhds hw] with z hz
      exact ih hz
    have hd :
        HasDerivAt
          (fun z : ℂ ↦ Polynomial.aeval (Complex.exp z) (Polynomial.eulerKernelNum n) /
            (Complex.exp z - 1) ^ (n + 1))
          (Polynomial.aeval (Complex.exp w) (Polynomial.eulerKernelNum (n + 1)) /
            (Complex.exp w - 1) ^ (n + 2))
          w := by
      refine ((Polynomial.hasDerivAt_aeval_poly_div_pow (Polynomial.eulerKernelNum n) n hw).comp
        w (Complex.hasDerivAt_exp w)).congr_deriv ?_
      rw [Polynomial.eulerKernelNum_succ]
      simp only [map_mul, Polynomial.aeval_X]; ring
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]

/-- Continuity of each iterated derivative of `z ↦ (Complex.exp z - 1)⁻¹` away from
`2π i ℤ`. -/
theorem tendsto_iteratedDeriv_inv_exp_sub_one (n : ℕ) {w₀ : ℂ} (hw₀ : Complex.exp w₀ ≠ 1) :
    Filter.Tendsto (iteratedDeriv n (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹)) (𝓝 w₀)
      (𝓝 (iteratedDeriv n (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) w₀)) := by
  have heq :
      iteratedDeriv n (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) =ᶠ[𝓝 w₀]
        fun w : ℂ ↦ Polynomial.aeval (Complex.exp w) (Polynomial.eulerKernelNum n) /
          (Complex.exp w - 1) ^ (n + 1) := by
    filter_upwards [isOpen_exp_ne_one.mem_nhds hw₀] with z hz
    exact iteratedDeriv_inv_exp_sub_one n hz
  rw [Filter.tendsto_congr' heq, iteratedDeriv_inv_exp_sub_one n hw₀]
  exact (((Polynomial.eulerKernelNum n).differentiable_aeval.continuous.comp
      continuous_exp).continuousAt.div
    ((continuous_exp.sub continuous_const).pow (n + 1)).continuousAt
    (pow_ne_zero (n + 1) (sub_ne_zero.mpr hw₀)))

private lemma exp_two_pi_I_mul_div_ne_one {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : ¬ (k : ℤ) ∣ m) :
    Complex.exp (2 * π * I * m / k) ≠ 1 := by
  intro h
  obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq' := congrArg (fun z : ℂ ↦ z * (k : ℂ)) hq
  rw [div_mul_cancel₀ _ hkC] at hq'
  have hmul : (m : ℂ) = (k : ℂ) * (q : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hq'
  exact hm ⟨q, by exact_mod_cast hmul⟩

private lemma exp_k_mul_two_pi_I_div {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    Complex.exp ((k : ℂ) * (2 * π * I * m / k)) = 1 := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (k : ℂ) * (2 * π * I * m / k) = (m : ℂ) * (2 * π * I) by field_simp [hkC]]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- Leibniz differentiation formula for power-weighted exponential sums: for `1 ≤ k`, `1 ≤ r`,
and `¬ (k : ℤ) ∣ m`, `∑ j ∈ Icc 1 (k - 1), j^r * exp(2π i m j / k)` equals
`∑ j ∈ Icc 1 r, (r.choose j) * k^j * iteratedDeriv (r - j) (fun w ↦ (exp w - 1)⁻¹) (2π i m / k)`.
-/
theorem sum_Icc_pow_mul_exp_eq_iteratedDeriv {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {m : ℤ}
    (hm : ¬ (k : ℤ) ∣ m) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ r * Complex.exp (2 * π * I * m * j / k) =
      ∑ j ∈ Finset.Icc 1 r, (r.choose j : ℂ) * (k : ℂ) ^ j *
        iteratedDeriv (r - j) (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) (2 * π * I * m / k) := by
  let w₀ : ℂ := 2 * π * I * m / k
  have hw₀ : Complex.exp w₀ ≠ 1 := exp_two_pi_I_mul_div_ne_one hk hm
  let F : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range k, Complex.exp ((j : ℂ) * w)
  have hF_deriv : iteratedDeriv r F w₀ =
      ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ r * Complex.exp (2 * π * I * m * j / k) := by
    dsimp only [F]
    rw [iteratedDeriv_fun_sum (fun j _ ↦ by fun_prop),
      show Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    have h0 : iteratedDeriv r (fun w : ℂ ↦ Complex.exp (((0 : ℕ) : ℂ) * w)) w₀ = 0 := by
      simp [iteratedDeriv_const, ite_eq_right (by omega : r ≠ 0)]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congrFun (iteratedDeriv_comp_const_mul (Complex.contDiff_exp (n := r)) (j : ℂ)) w₀,
      iteratedDeriv_eq_iterate, iter_deriv_exp]
    congr 2; dsimp only [w₀]; ring
  have heq : F =ᶠ[𝓝 w₀] fun w ↦ (Complex.exp ((k : ℂ) * w) - 1) * (Complex.exp w - 1)⁻¹ := by
    filter_upwards [isOpen_exp_ne_one.mem_nhds hw₀] with w hw
    refine (eq_mul_inv_iff_mul_eq₀ (sub_ne_zero.mpr hw)).mpr ?_
    dsimp only [F]
    simp_rw [Complex.exp_nat_mul]
    rw [geom_sum_mul, ← Complex.exp_nat_mul]
  have hF_leibniz : iteratedDeriv r F w₀ =
      ∑ j ∈ Finset.Icc 1 r, (r.choose j : ℂ) * (k : ℂ) ^ j *
        iteratedDeriv (r - j) (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) w₀ := by
    rw [heq.iteratedDeriv_eq r,
      iteratedDeriv_fun_mul (by fun_prop) (contDiffAt_inv_exp_sub_one r hw₀),
      show Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    have h0 : iteratedDeriv 0 (fun w : ℂ ↦ Complex.exp ((k : ℂ) * w) - 1) w₀ = 0 := by
      simp [w₀, exp_k_mul_two_pi_I_div hk m]
    rw [h0, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hsub : iteratedDeriv j (fun w : ℂ ↦ Complex.exp ((k : ℂ) * w) - 1) w₀ =
        iteratedDeriv j (fun w : ℂ ↦ Complex.exp ((k : ℂ) * w)) w₀ := by
      rw [show (fun w : ℂ ↦ Complex.exp ((k : ℂ) * w) - 1) =
        (fun w : ℂ ↦ Complex.exp ((k : ℂ) * w)) - (fun _ ↦ (1 : ℂ)) from rfl,
        iteratedDeriv_sub (by fun_prop) contDiffAt_const, iteratedDeriv_const,
        ite_eq_right (by omega : j ≠ 0), sub_zero]
    rw [hsub, congrFun (iteratedDeriv_comp_const_mul (Complex.contDiff_exp (n := j)) (k : ℂ)) w₀,
      iteratedDeriv_eq_iterate, iter_deriv_exp, exp_k_mul_two_pi_I_div hk m, mul_one]
  exact hF_deriv.symm.trans hF_leibniz

private lemma inv_exp_neg_sub_one {w : ℂ} (hw : Complex.exp w ≠ 1) :
    (Complex.exp (-w) - 1)⁻¹ = -1 - (Complex.exp w - 1)⁻¹ := by
  have h1 : Complex.exp w - 1 ≠ 0 := sub_ne_zero.mpr hw
  rw [Complex.exp_neg]
  have h2 : (Complex.exp w)⁻¹ - 1 ≠ 0 := fun h0 ↦
    hw (by simpa using congrArg Inv.inv (sub_eq_zero.mp h0))
  field_simp [h1, h2, Complex.exp_ne_zero w]; ring

private lemma iteratedDeriv_inv_exp_sub_one_neg {n : ℕ} (hn : 1 ≤ n) {w : ℂ}
    (hw : Complex.exp w ≠ 1) :
    iteratedDeriv n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) (-w) =
      (-1 : ℂ) ^ (n + 1) * iteratedDeriv n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) w := by
  have heq : (fun z : ℂ ↦ (Complex.exp (-z) - 1)⁻¹) =ᶠ[𝓝 w]
      fun z : ℂ ↦ -1 - (Complex.exp z - 1)⁻¹ := by
    filter_upwards [isOpen_exp_ne_one.mem_nhds hw] with z hz
    exact inv_exp_neg_sub_one hz
  have hL := iteratedDeriv_comp_neg n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) w
  rw [smul_eq_mul] at hL
  have hR : iteratedDeriv n (fun z : ℂ ↦ (Complex.exp (-z) - 1)⁻¹) w =
      -iteratedDeriv n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) w := by
    rw [heq.iteratedDeriv_eq n, iteratedDeriv_const_sub (by omega : 0 < n), iteratedDeriv_neg]
  have hmul := congrArg ((-1 : ℂ) ^ n * ·) (hL.symm.trans hR)
  rw [← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, one_mul,
    show (-1 : ℂ) ^ n * -iteratedDeriv n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) w =
      (-1 : ℂ) ^ (n + 1) * iteratedDeriv n (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) w by
      rw [pow_succ]; ring] at hmul
  exact hmul

/-- Conjugate Leibniz differentiation formula for power-weighted exponential sums. -/
theorem sum_Icc_pow_mul_exp_neg_eq_iteratedDeriv {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {m : ℤ}
    (hm : ¬ (k : ℤ) ∣ m) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ r * Complex.exp (-2 * π * I * m * j / k) =
      -(k : ℂ) ^ r +
        ∑ j ∈ Finset.Icc 1 r, (r.choose j : ℂ) * (-1 : ℂ) ^ (r - j + 1) * (k : ℂ) ^ j *
          iteratedDeriv (r - j) (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) (2 * π * I * m / k) := by
  have hpos := sum_Icc_pow_mul_exp_eq_iteratedDeriv hk hr (fun h ↦ hm (Int.dvd_neg.mp h))
  have hL :
      ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ r * Complex.exp (-2 * π * I * m * j / k) =
        ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ r * Complex.exp (2 * π * I * (-m : ℤ) * j / k) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (2 : ℂ) * π * I * ((-m : ℤ) : ℂ) * j / k = -(2 * π * I * m * j / k) by
        push_cast; ring, show (-2 : ℂ) * π * I * m * j / k = -(2 * π * I * m * j / k) by ring]
  have hw₀ : Complex.exp (2 * π * I * m / k) ≠ 1 := exp_two_pi_I_mul_div_ne_one hk hm
  rw [hL, hpos, show (2 : ℂ) * π * I * ((-m : ℤ) : ℂ) / k = -(2 * π * I * m / k) by push_cast; ring,
    show Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have htop :
      (r.choose r : ℂ) * (k : ℂ) ^ r *
          iteratedDeriv (r - r) (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) (-(2 * π * I * m / k)) =
        -(k : ℂ) ^ r +
          (r.choose r : ℂ) * (-1 : ℂ) ^ (r - r + 1) * (k : ℂ) ^ r *
            iteratedDeriv (r - r) (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) (2 * π * I * m / k) := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
      inv_exp_neg_sub_one hw₀]
    ring
  rw [htop, add_assoc]
  refine congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_))
  rw [Finset.mem_Icc] at hj
  rw [iteratedDeriv_inv_exp_sub_one_neg (by omega : 1 ≤ r - j) hw₀]; ring

private lemma exists_exp_eq_of_pow_eq_one {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1)
    (hne : α ≠ 1) : ∃ m : ℤ, ¬ (k : ℤ) ∣ m ∧ α = Complex.exp (2 * π * I * m / k) := by
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega : k ≠ 0)] at hpow; exact zero_ne_one hpow
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
    (by rw [Complex.exp_nat_mul, Complex.exp_log hα0, hpow])
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_exp : α = Complex.exp (2 * π * I * m / k) := by
    rw [← Complex.exp_log hα0]
    congr 1; apply mul_left_cancel₀ hkC; rw [hm]; field_simp [hkC]
  refine ⟨m, ?_, hα_exp⟩
  rintro ⟨q, rfl⟩
  apply hne
  rw [hα_exp, show 2 * π * I * (((k : ℤ) * q : ℤ) : ℂ) / k = (q : ℂ) * (2 * π * I) by
    push_cast; field_simp [hkC]]
  exact Complex.exp_int_mul_two_pi_mul_I q

/-- Leibniz formula for power-weighted exponential sums at an arbitrary nontrivial $k$-th root of
unity `α`, expressed in terms of `PaperLib.Polynomial.eulerKernelNum`. -/
theorem sum_Icc_pow_mul_root_eq_eulerKernelNum {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {α : ℂ}
    (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ r * α ^ j =
      ∑ j ∈ Finset.Icc 1 r, (r.choose j : ℂ) * (k : ℂ) ^ j *
        (Polynomial.aeval α (Polynomial.eulerKernelNum (r - j)) / (α - 1) ^ (r - j + 1)) := by
  obtain ⟨m, hm, rfl⟩ := exists_exp_eq_of_pow_eq_one hk hpow hne
  have h := sum_Icc_pow_mul_exp_eq_iteratedDeriv hk hr hm
  have hw₀ : Complex.exp (2 * π * I * m / k) ≠ 1 := exp_two_pi_I_mul_div_ne_one hk hm
  simp_rw [← Complex.exp_nat_mul,
    show ∀ j : ℕ, (j : ℂ) * (2 * π * I * m / k) = 2 * π * I * m * j / k by intro j; ring, h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [iteratedDeriv_inv_exp_sub_one (r - j) hw₀]

/-- Conjugate Leibniz formula for power-weighted sums of `α⁻¹` at an arbitrary nontrivial $k$-th
root of unity `α`. -/
theorem sum_Icc_pow_mul_inv_root_eq_eulerKernelNum {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {α : ℂ}
    (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ r * (α⁻¹) ^ j =
      -(k : ℂ) ^ r +
        ∑ j ∈ Finset.Icc 1 r, (r.choose j : ℂ) * (-1 : ℂ) ^ (r - j + 1) * (k : ℂ) ^ j *
          (Polynomial.aeval α (Polynomial.eulerKernelNum (r - j)) / (α - 1) ^ (r - j + 1)) := by
  obtain ⟨m, hm, rfl⟩ := exists_exp_eq_of_pow_eq_one hk hpow hne
  have h := sum_Icc_pow_mul_exp_neg_eq_iteratedDeriv hk hr hm
  have hw₀ : Complex.exp (2 * π * I * m / k) ≠ 1 := exp_two_pi_I_mul_div_ne_one hk hm
  simp_rw [← Complex.exp_neg, ← Complex.exp_nat_mul,
    show ∀ j : ℕ, (j : ℂ) * -(2 * π * I * m / k) = -2 * π * I * m * j / k by intro j; ring, h]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [iteratedDeriv_inv_exp_sub_one _ hw₀]

end ExpSubOneIteratedDeriv

/-! ### Low-degree closed forms for root-of-unity power-weighted sums -/

section LowDegreeRootSums

private lemma sub_one_ne_zero {α : ℂ} (hne : α ≠ 1) : α - 1 ≠ 0 := sub_ne_zero.mpr hne

private lemma inv_pow_eq_one {k : ℕ} {α : ℂ} (hpow : α ^ k = 1) : (α⁻¹) ^ k = 1 := by
  rw [inv_pow, hpow, inv_one]

private lemma ne_zero_of_pow_eq_one {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1) : α ≠ 0 :=
  fun h0 ↦ by rw [h0, zero_pow (by omega : k ≠ 0)] at hpow; exact zero_ne_one hpow

private lemma sum_Icc_one_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 2, f j = f 1 + f 2 := by
  rw [show (Finset.Icc 1 2 : Finset ℕ) = insert 1 {2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_Icc_one_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 3, f j = f 1 + f 2 + f 3 := by
  rw [show (Finset.Icc 1 3 : Finset ℕ) = insert 1 (insert 2 {3}) from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private lemma sum_Icc_one_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 4, f j = f 1 + f 2 + f 3 + f 4 := by
  rw [show (Finset.Icc 1 4 : Finset ℕ) = insert 1 (insert 2 (insert 3 {4})) from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]

/-- Closed form for `∑ j ∈ Icc 1 (k - 1), j * α ^ j` when `α ^ k = 1`, `α ≠ 1`, and `1 ≤ k`. -/
theorem sum_Icc_one_mul_root {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * α ^ j = (k : ℂ) / (α - 1) := by
  have h := sum_Icc_pow_mul_root_eq_eulerKernelNum hk (r := 1) le_rfl hpow hne
  norm_num [Finset.Icc_self] at h
  rw [h, div_eq_mul_inv]

/-- Closed form for `∑ j ∈ Icc 1 (k - 1), j * (α⁻¹) ^ j` as `-k - k / (α - 1)`. -/
theorem sum_Icc_one_mul_inv_root {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * (α⁻¹) ^ j = -(k : ℂ) - (k : ℂ) / (α - 1) := by
  rw [sum_Icc_one_mul_root hk (inv_pow_eq_one hpow) (inv_ne_one.mpr hne)]
  field_simp [ne_zero_of_pow_eq_one hk hpow, sub_one_ne_zero hne,
    sub_one_ne_zero (inv_ne_one.mpr hne)]
  ring

/-- Alternate closed form `∑ j ∈ Icc 1 (k - 1), j * (α⁻¹) ^ j = -k * α / (α - 1)`. -/
theorem sum_Icc_one_mul_inv_root_eq_neg_mul {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1)
    (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * (α⁻¹) ^ j = -(k : ℂ) * α / (α - 1) := by
  rw [sum_Icc_one_mul_inv_root hk hpow hne]; field_simp [sub_one_ne_zero hne]; ring

/-- Closed form for `∑ j ∈ Icc 1 (k - 1), j ^ 2 * α ^ j` when `α ^ k = 1`, `α ≠ 1`, `1 ≤ k`. -/
theorem sum_Icc_sq_mul_root {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 2 * α ^ j =
      (k : ℂ) ^ 2 / (α - 1) - 2 * (k : ℂ) * α / (α - 1) ^ 2 := by
  have h := sum_Icc_pow_mul_root_eq_eulerKernelNum hk (r := 2) (by decide) hpow hne
  rw [sum_Icc_one_two] at h
  norm_num [Polynomial.eulerKernelNum_zero, Polynomial.eulerKernelNum_one] at h
  rw [h]; ring

/-- Closed form for `∑ j ∈ Icc 1 (k - 1), j ^ 2 * (α⁻¹) ^ j` as `-k^2*α/(α-1) - 2*k*α/(α-1)^2`.
-/
theorem sum_Icc_sq_mul_inv_root {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 2 * (α⁻¹) ^ j =
      -(k : ℂ) ^ 2 * α / (α - 1) - 2 * (k : ℂ) * α / (α - 1) ^ 2 := by
  rw [sum_Icc_sq_mul_root hk (inv_pow_eq_one hpow) (inv_ne_one.mpr hne)]
  field_simp [ne_zero_of_pow_eq_one hk hpow, sub_one_ne_zero hne,
    sub_one_ne_zero (inv_ne_one.mpr hne)]
  ring

/-- Alternate closed form for `∑ j ∈ Icc 1 (k - 1), j ^ 2 * (α⁻¹) ^ j` separating `-k^2`. -/
theorem sum_Icc_sq_mul_inv_root_eq_sub {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1)
    (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 2 * (α⁻¹) ^ j =
      -(k : ℂ) ^ 2 - (k : ℂ) ^ 2 / (α - 1) - 2 * (k : ℂ) * α / (α - 1) ^ 2 := by
  rw [sum_Icc_sq_mul_inv_root hk hpow hne]; field_simp [sub_one_ne_zero hne]; ring

/-- Closed form for `∑ j ∈ Icc 1 (k - 1), j ^ 3 * α ^ j` when `α ^ k = 1`, `α ≠ 1`, `1 ≤ k`. -/
theorem sum_Icc_cube_mul_root {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 3 * α ^ j =
      (k : ℂ) ^ 3 / (α - 1) - 3 * (k : ℂ) ^ 2 * α / (α - 1) ^ 2 +
        3 * (k : ℂ) * (α + α ^ 2) / (α - 1) ^ 3 := by
  have h := sum_Icc_pow_mul_root_eq_eulerKernelNum hk (r := 3) (by decide) hpow hne
  rw [sum_Icc_one_three] at h
  norm_num [Polynomial.eulerKernelNum_zero, Polynomial.eulerKernelNum_one,
    Polynomial.eulerKernelNum_two] at h
  rw [h]; ring

/-- Closed form for `∑ j ∈ Finset.Icc 1 (k - 1), j ^ 3 * (α⁻¹) ^ j`. -/
theorem sum_Icc_cube_mul_inv_root {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1)
    (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 3 * (α⁻¹) ^ j =
      -(k : ℂ) ^ 3 * α / (α - 1) - 3 * (k : ℂ) ^ 2 * α / (α - 1) ^ 2 -
        3 * (k : ℂ) * (α + α ^ 2) / (α - 1) ^ 3 := by
  rw [sum_Icc_cube_mul_root hk (inv_pow_eq_one hpow) (inv_ne_one.mpr hne)]
  field_simp [ne_zero_of_pow_eq_one hk hpow, sub_one_ne_zero hne,
    sub_one_ne_zero (inv_ne_one.mpr hne)]
  ring

/-- Closed form for `∑ j ∈ Icc 1 (k - 1), j ^ 4 * α ^ j` when `α ^ k = 1`, `α ≠ 1`, `1 ≤ k`. -/
theorem sum_Icc_pow_four_mul_root {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1)
    (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 4 * α ^ j =
      (k : ℂ) ^ 4 / (α - 1) - 4 * (k : ℂ) ^ 3 * α / (α - 1) ^ 2 +
        6 * (k : ℂ) ^ 2 * (α + α ^ 2) / (α - 1) ^ 3 -
        4 * (k : ℂ) * (α + 4 * α ^ 2 + α ^ 3) / (α - 1) ^ 4 := by
  have h := sum_Icc_pow_mul_root_eq_eulerKernelNum hk (r := 4) (by decide) hpow hne
  rw [sum_Icc_one_four] at h
  norm_num [Polynomial.eulerKernelNum_zero, Polynomial.eulerKernelNum_one,
    Polynomial.eulerKernelNum_two, Polynomial.eulerKernelNum_three,
    show Nat.choose 4 2 = 6 from rfl] at h
  simp only [map_ofNat] at h
  rw [h]; ring

/-- Closed form for `∑ j ∈ Finset.Icc 1 (k - 1), j ^ 4 * (α⁻¹) ^ j`. -/
theorem sum_Icc_pow_four_mul_inv_root {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hpow : α ^ k = 1)
    (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 4 * (α⁻¹) ^ j =
      -(k : ℂ) ^ 4 * α / (α - 1) - 4 * (k : ℂ) ^ 3 * α / (α - 1) ^ 2 -
        6 * (k : ℂ) ^ 2 * (α + α ^ 2) / (α - 1) ^ 3 -
        4 * (k : ℂ) * (α + 4 * α ^ 2 + α ^ 3) / (α - 1) ^ 4 := by
  rw [sum_Icc_pow_four_mul_root hk (inv_pow_eq_one hpow) (inv_ne_one.mpr hne)]
  field_simp [ne_zero_of_pow_eq_one hk hpow, sub_one_ne_zero hne,
    sub_one_ne_zero (inv_ne_one.mpr hne)]
  ring

end LowDegreeRootSums

/-! ### Cayley sine-squared ratio -/

section CayleySinRatio

/-- The Cayley rational function `Y(z) = -4 * z / (z - 1) ^ 2`, which evaluates at
`z = exp(2 * θ * I)` to `sin(θ)⁻²`. -/
noncomputable def cayleySinRatio (z : ℂ) : ℂ := -4 * z / (z - 1) ^ 2

/-- Unfolded definition of `PaperLib.Complex.cayleySinRatio`. -/
theorem cayleySinRatio_def (z : ℂ) : cayleySinRatio z = -4 * z / (z - 1) ^ 2 := by rfl

/-- Evaluation of `PaperLib.Complex.cayleySinRatio` at `0`. -/
@[simp, grind =] theorem cayleySinRatio_zero : cayleySinRatio 0 = 0 := by simp [cayleySinRatio_def]

/-- Evaluation of `PaperLib.Complex.cayleySinRatio` at `1` (totalized `0`). -/
@[simp, grind =] theorem cayleySinRatio_one : cayleySinRatio 1 = 0 := by simp [cayleySinRatio_def]

/-- Inversion symmetry `cayleySinRatio z⁻¹ = cayleySinRatio z` for nonzero `z`. -/
theorem cayleySinRatio_inv {z : ℂ} (hz : z ≠ 0) : cayleySinRatio z⁻¹ = cayleySinRatio z := by
  by_cases hz1 : z = 1
  · simp [hz1]
  · simp only [cayleySinRatio_def]
    have h2 : z⁻¹ - 1 ≠ 0 := fun h ↦ hz1 (by simpa using congrArg Inv.inv (sub_eq_zero.mp h))
    field_simp [hz, sub_ne_zero.mpr hz1, h2]; ring

/-- Evaluation of `PaperLib.Complex.cayleySinRatio` on `Complex.exp (2 * θ * I)` for
`Real.sin θ ≠ 0`. -/
theorem cayleySinRatio_exp {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    cayleySinRatio (Complex.exp (2 * θ * I)) = ((Real.sin θ : ℂ) ^ 2)⁻¹ := by
  have hsinC : (Complex.sin (θ : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin
  have hexp2 : Complex.exp (2 * (θ : ℂ) * I) = Complex.exp ((θ : ℂ) * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hden : (Complex.exp (2 * (θ : ℂ) * I) - 1) ^ 2 =
      -4 * Complex.exp (2 * (θ : ℂ) * I) * (Complex.sin (θ : ℂ)) ^ 2 := by
    have hdiff : Complex.exp (2 * (θ : ℂ) * I) - 1 =
        Complex.exp ((θ : ℂ) * I) * (2 * I * Complex.sin (θ : ℂ)) := by
      rw [hexp2, sq, Complex.exp_mul_I]
      have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
      linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ) - (Complex.sin (θ : ℂ) ^ 2) * hI2
    rw [hdiff, mul_pow, ← hexp2, mul_pow, mul_pow, Complex.I_sq]; ring
  rw [cayleySinRatio_def, hden, ← Complex.ofReal_sin]
  field_simp [Complex.exp_ne_zero _, hsinC]

/-- Specialization of `PaperLib.Complex.cayleySinRatio_exp` to `θ = π * m / k` for
`1 ≤ m < k`. -/
theorem cayleySinRatio_exp_two_pi_mul_div {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    cayleySinRatio (Complex.exp (2 * π * I * m / k)) = ((Real.sin (π * m / k) : ℂ) ^ 2)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (π * m / k) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hk_pos).mpr
      (by have : (m : ℝ) < k := Nat.cast_lt.mpr hmk; nlinarith [Real.pi_pos]))
  rw [show (2 : ℂ) * π * I * m / k = 2 * ((π * m / k : ℝ) : ℂ) * I by push_cast; ring,
    cayleySinRatio_exp hsin_pos.ne']

end CayleySinRatio

end PaperLib.Complex

namespace PaperLib.Polynomial

/-! ### Recursive `sinSqDerivPoly` polynomials and the $Y$-polynomial identity -/

section SinSqDerivPoly

/-- Recursive polynomial family `P_p(Y) ∈ ℚ[Y]` satisfying
`R_{2p-1}(z) = ((-1)^(p+1) / 2^(2p)) * P_p(Y(z))` where `Y(z) = -4z / (z - 1)^2`. -/
noncomputable def sinSqDerivPoly : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => Polynomial.X
  | p + 2 =>
    4 * Polynomial.X ^ 2 * (Polynomial.X - 1) *
      Polynomial.derivative (Polynomial.derivative (sinSqDerivPoly (p + 1))) +
    (6 * Polynomial.X ^ 2 - 4 * Polynomial.X) *
      Polynomial.derivative (sinSqDerivPoly (p + 1))

/-- Unfolded recursive definition of `PaperLib.Polynomial.sinSqDerivPoly`. -/
theorem sinSqDerivPoly_def (p : ℕ) :
    sinSqDerivPoly p =
      match p with
      | 0 => 0
      | 1 => Polynomial.X
      | q + 2 =>
        4 * Polynomial.X ^ 2 * (Polynomial.X - 1) *
          Polynomial.derivative (Polynomial.derivative (sinSqDerivPoly (q + 1))) +
        (6 * Polynomial.X ^ 2 - 4 * Polynomial.X) *
          Polynomial.derivative (sinSqDerivPoly (q + 1)) := by
  rcases p with _ | _ | q <;> rfl

/-- Base case `sinSqDerivPoly 0 = 0`. -/
@[simp, grind =] theorem sinSqDerivPoly_zero : sinSqDerivPoly 0 = 0 := by rfl

/-- Base case `sinSqDerivPoly 1 = X`. -/
@[simp, grind =] theorem sinSqDerivPoly_one : sinSqDerivPoly 1 = Polynomial.X := by rfl

/-- Step recurrence for `PaperLib.Polynomial.sinSqDerivPoly` at `p ≥ 1`. -/
@[grind =]
theorem sinSqDerivPoly_succ {p : ℕ} (hp : 1 ≤ p) :
    sinSqDerivPoly (p + 1) =
      4 * Polynomial.X ^ 2 * (Polynomial.X - 1) *
        Polynomial.derivative (Polynomial.derivative (sinSqDerivPoly p)) +
      (6 * Polynomial.X ^ 2 - 4 * Polynomial.X) *
        Polynomial.derivative (sinSqDerivPoly p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rfl

/-- Explicit evaluation `sinSqDerivPoly 2 = 6 * X ^ 2 - 4 * X`. -/
@[simp, grind =]
theorem sinSqDerivPoly_two :
    sinSqDerivPoly 2 = 6 * Polynomial.X ^ 2 - 4 * Polynomial.X := by
  rw [sinSqDerivPoly_succ (by decide), sinSqDerivPoly_one]; simp

/-- Explicit evaluation `sinSqDerivPoly 3 = 120 * X ^ 3 - 120 * X ^ 2 + 16 * X`. -/
@[simp, grind =]
theorem sinSqDerivPoly_three :
    sinSqDerivPoly 3 = 120 * Polynomial.X ^ 3 - 120 * Polynomial.X ^ 2 + 16 * Polynomial.X := by
  rw [sinSqDerivPoly_succ (by decide), sinSqDerivPoly_two]
  simp [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
    map_ofNat]; ring

/-- Explicit evaluation
`sinSqDerivPoly 4 = 5040 * X ^ 4 - 6720 * X ^ 3 + 2016 * X ^ 2 - 64 * X`. -/
@[simp, grind =]
theorem sinSqDerivPoly_four :
    sinSqDerivPoly 4 =
      5040 * Polynomial.X ^ 4 - 6720 * Polynomial.X ^ 3 +
        2016 * Polynomial.X ^ 2 - 64 * Polynomial.X := by
  rw [sinSqDerivPoly_succ (by decide), sinSqDerivPoly_three]
  simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, map_ofNat]; ring

/-- Every `sinSqDerivPoly p` vanishes at `0`. -/
@[simp, grind =]
theorem sinSqDerivPoly_eval_zero (p : ℕ) : (sinSqDerivPoly p).eval 0 = 0 := by
  rcases p with _ | _ | q
  · simp
  · simp
  · rw [sinSqDerivPoly_succ (by omega)]; simp

open _root_.Polynomial in
private lemma sinSqDerivPoly_deg_lead :
    ∀ {p : ℕ}, 1 ≤ p →
      sinSqDerivPoly p ≠ 0 ∧ (sinSqDerivPoly p).natDegree = p ∧
        (sinSqDerivPoly p).leadingCoeff = ((2 * p - 1).factorial : ℚ) := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => exact ⟨X_ne_zero, natDegree_X, leadingCoeff_X⟩
  | succ p hp ih =>
    rcases ih with ⟨_, hdeg, hlead⟩
    rcases eq_or_lt_of_le hp with rfl | hp2
    · rw [sinSqDerivPoly_two]
      have hcoeff2 : (6 * X ^ 2 - 4 * X : Polynomial ℚ).coeff 2 = 6 := by
        simp [coeff_X_pow, coeff_X]
      have hne2 : (6 * X ^ 2 - 4 * X : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
        rw [h0, coeff_zero] at hcoeff2; norm_num at hcoeff2
      have hdeg2 : (6 * X ^ 2 - 4 * X : Polynomial ℚ).natDegree = 2 :=
        le_antisymm (by compute_degree!) (le_natDegree_of_ne_zero (by rw [hcoeff2]; norm_num))
      refine ⟨hne2, hdeg2, ?_⟩
      rw [leadingCoeff, hdeg2, hcoeff2]; norm_num [Nat.factorial]
    · rw [sinSqDerivPoly_succ hp]
      set Q := sinSqDerivPoly p
      set A : Polynomial ℚ :=
        4 * X ^ 2 * (X - 1) * Q.derivative.derivative + (6 * X ^ 2 - 4 * X) * Q.derivative
      have hdeg_d1 : Q.derivative.natDegree ≤ p - 1 :=
        (natDegree_derivative_le Q).trans (by rw [hdeg])
      have hdeg_d2 : Q.derivative.derivative.natDegree ≤ p - 2 :=
        (natDegree_derivative_le Q.derivative).trans (by omega)
      have hdeg_t1 : (4 * X ^ 2 * (X - 1) * Q.derivative.derivative).natDegree ≤ p + 1 := by
        refine natDegree_mul_le.trans ?_
        have h3 : (4 * X ^ 2 * (X - 1) : Polynomial ℚ).natDegree ≤ 3 := by compute_degree!
        omega
      have hdeg_t2 : ((6 * X ^ 2 - 4 * X) * Q.derivative).natDegree ≤ p + 1 := by
        refine natDegree_mul_le.trans ?_
        have h2 : (6 * X ^ 2 - 4 * X : Polynomial ℚ).natDegree ≤ 2 := by compute_degree!
        omega
      have hdegA_le : A.natDegree ≤ p + 1 := (natDegree_add_le _ _).trans (max_le hdeg_t1 hdeg_t2)
      have hexp : A =
          4 * (X ^ 3 * Q.derivative.derivative) - 4 * (X ^ 2 * Q.derivative.derivative) +
            (6 * (X ^ 2 * Q.derivative) - 4 * (X ^ 1 * Q.derivative)) := by
        dsimp only [A]; ring
      have hcoeff_top : A.coeff (p + 1) = ((2 * (p + 1) - 1).factorial : ℚ) := by
        rw [hexp, coeff_add, coeff_sub, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul,
          coeff_ofNat_mul, coeff_ofNat_mul, coeff_X_pow_mul', coeff_X_pow_mul',
          coeff_X_pow_mul', coeff_X_pow_mul']
        have h1 : 1 ≤ p + 1 := by omega
        have h2 : 2 ≤ p + 1 := by omega
        have h3 : 3 ≤ p + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, coeff_derivative,
          show p + 1 - 3 = p - 2 by omega, show p + 1 - 2 = p - 1 by omega,
          show p + 1 - 1 = p by omega,
          coeff_eq_zero_of_natDegree_lt (by omega : Q.derivative.derivative.natDegree < p - 1),
          coeff_eq_zero_of_natDegree_lt (by omega : Q.derivative.natDegree < p)]
        rw [show p - 2 + 1 + 1 = p by omega, show p - 1 + 1 = p by omega,
          show Q.coeff p = Q.leadingCoeff by rw [← hdeg, leadingCoeff], hlead,
          show 2 * (p + 1) - 1 = (2 * p - 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
          show 2 * p - 1 + 1 + 1 = 2 * p + 1 by omega, show 2 * p - 1 + 1 = 2 * p by omega]
        push_cast [show 1 ≤ p by omega, show 2 ≤ p by omega]; ring
      have htop_ne : A.coeff (p + 1) ≠ 0 := by
        rw [hcoeff_top]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdegA : A.natDegree = p + 1 := le_antisymm hdegA_le (le_natDegree_of_ne_zero htop_ne)
      refine ⟨fun h0 ↦ htop_ne (by rw [h0, coeff_zero]), hdegA, ?_⟩
      rw [leadingCoeff, hdegA, hcoeff_top]

/-- For `1 ≤ p`, `PaperLib.Polynomial.sinSqDerivPoly p` is nonzero. -/
theorem sinSqDerivPoly_ne_zero {p : ℕ} (hp : 1 ≤ p) : sinSqDerivPoly p ≠ 0 :=
  (sinSqDerivPoly_deg_lead hp).1

/-- For `1 ≤ p`, `(PaperLib.Polynomial.sinSqDerivPoly p).natDegree = p`. -/
theorem sinSqDerivPoly_natDegree {p : ℕ} (hp : 1 ≤ p) : (sinSqDerivPoly p).natDegree = p :=
  (sinSqDerivPoly_deg_lead hp).2.1

/-- For `1 ≤ p`, `(PaperLib.Polynomial.sinSqDerivPoly p).leadingCoeff = ((2 * p - 1)! : ℚ)`. -/
theorem sinSqDerivPoly_leadingCoeff {p : ℕ} (hp : 1 ≤ p) :
    (sinSqDerivPoly p).leadingCoeff = ((2 * p - 1).factorial : ℚ) :=
  (sinSqDerivPoly_deg_lead hp).2.2

private lemma hasDerivAt_cayleySinRatio {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt Complex.cayleySinRatio (4 * (z + 1) / (z - 1) ^ 3) z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hden : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ 2) (2 * (z - 1)) z := by
    refine ((hasDerivAt_pow 2 (z - 1)).comp z ((hasDerivAt_id z).sub_const 1)).congr_deriv ?_
    simp
  have hdiv := ((hasDerivAt_id z).const_mul (-4 : ℂ)).div hden (pow_ne_zero 2 hsub)
  refine hdiv.congr_deriv ?_
  simp only [id_eq]
  field_simp [hsub]; ring

private lemma hasDerivAt_cayley_U {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt (fun w : ℂ ↦ (w + 1) / (w - 1)) (-2 / (z - 1) ^ 2) z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  refine (((hasDerivAt_id z).add_const 1).div ((hasDerivAt_id z).sub_const 1) hsub).congr_deriv ?_
  simp only [id_eq]; field_simp [hsub]; ring

private lemma eulerOp_twice_aeval_cayleySinRatio (Q : Polynomial ℚ) {z : ℂ} (hz : z ≠ 1) :
    z * deriv (fun w : ℂ ↦ w * deriv (fun u : ℂ ↦ Polynomial.aeval (Complex.cayleySinRatio u) Q) w)
        z =
      -(1 / 4 : ℂ) * Polynomial.aeval (Complex.cayleySinRatio z)
        (4 * Polynomial.X ^ 2 * (Polynomial.X - 1) * Q.derivative.derivative +
          (6 * Polynomial.X ^ 2 - 4 * Polynomial.X) * Q.derivative) := by
  have hfirst : ∀ {w : ℂ}, w ≠ 1 →
      w * deriv (fun u : ℂ ↦ Polynomial.aeval (Complex.cayleySinRatio u) Q) w =
        -((w + 1) / (w - 1)) * Complex.cayleySinRatio w *
          Polynomial.aeval (Complex.cayleySinRatio w) Q.derivative := fun {w} hw ↦ by
    have hd := (Q.hasDerivAt_aeval (Complex.cayleySinRatio w)).comp w (hasDerivAt_cayleySinRatio hw)
    change HasDerivAt (fun u : ℂ ↦ Polynomial.aeval (Complex.cayleySinRatio u) Q) _ w at hd
    rw [hd.deriv, Complex.cayleySinRatio_def]
    field_simp [sub_ne_zero.mpr hw]
  have heq : (fun w : ℂ ↦ w * deriv (fun u : ℂ ↦ Polynomial.aeval (Complex.cayleySinRatio u) Q) w)
      =ᶠ[𝓝 z] fun w : ℂ ↦ -((w + 1) / (w - 1)) * Complex.cayleySinRatio w *
        Polynomial.aeval (Complex.cayleySinRatio w) Q.derivative := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact hfirst hw
  have hprod := ((hasDerivAt_cayley_U hz).neg.mul (hasDerivAt_cayleySinRatio hz)).mul
    ((Q.derivative.hasDerivAt_aeval (Complex.cayleySinRatio z)).comp z
      (hasDerivAt_cayleySinRatio hz))
  change HasDerivAt (fun w : ℂ ↦ -((w + 1) / (w - 1)) * Complex.cayleySinRatio w *
    Polynomial.aeval (Complex.cayleySinRatio w) Q.derivative) _ z at hprod
  rw [heq.deriv_eq, hprod.deriv]
  simp only [map_one, map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X,
    Pi.neg_apply, Pi.mul_apply, Function.comp_apply, Complex.cayleySinRatio_def]
  field_simp [sub_ne_zero.mpr hz]; ring

/-- The $Y$-polynomial identity: for `1 ≤ p` and `z ≠ 1`,
`aeval z (eulerKernelNum (2 * p - 1)) / (z - 1) ^ (2 * p) =`
`((-1)^(p+1) / 2^(2p)) * aeval (cayleySinRatio z) (sinSqDerivPoly p)`. -/
theorem eulerKernelNum_two_mul_sub_one_eq_sinSqDerivPoly {p : ℕ} (hp : 1 ≤ p) {z : ℂ}
    (hz : z ≠ 1) :
    Polynomial.aeval z (Polynomial.eulerKernelNum (2 * p - 1)) / (z - 1) ^ (2 * p) =
      (-1 : ℂ) ^ (p + 1) / (2 : ℂ) ^ (2 * p) *
        Polynomial.aeval (Complex.cayleySinRatio z) (Polynomial.sinSqDerivPoly p) := by
  induction p, hp using Nat.le_induction generalizing z with
  | base =>
    norm_num [Polynomial.eulerKernelNum_one, Polynomial.sinSqDerivPoly_one,
      Complex.cayleySinRatio_def]
    ring
  | succ p hp ih =>
    have hstep1 : ∀ {w : ℂ}, w ≠ 1 →
        w * deriv (fun u : ℂ ↦
          Polynomial.aeval u (Polynomial.eulerKernelNum (2 * p - 1)) / (u - 1) ^ (2 * p)) w =
          Polynomial.aeval w (Polynomial.eulerKernelNum (2 * p)) / (w - 1) ^ (2 * p + 1) := by
      intro w hw
      have hd := hasDerivAt_aeval_poly_div_pow (Polynomial.eulerKernelNum (2 * p - 1))
        (2 * p - 1) hw
      rw [show 2 * p - 1 + 1 = 2 * p by omega, show 2 * p - 1 + 2 = 2 * p + 1 by omega] at hd
      rw [hd.deriv, show 2 * p = (2 * p - 1) + 1 by omega, Polynomial.eulerKernelNum_succ]
      simp only [map_mul, map_sub, map_natCast, Polynomial.aeval_X]
      rw [show 2 * p - 1 + 1 = 2 * p by omega]
      ring
    have hstep2 :
        z * deriv (fun w : ℂ ↦
          Polynomial.aeval w (Polynomial.eulerKernelNum (2 * p)) / (w - 1) ^ (2 * p + 1)) z =
          Polynomial.aeval z (Polynomial.eulerKernelNum (2 * (p + 1) - 1)) /
            (z - 1) ^ (2 * (p + 1)) := by
      have hd := hasDerivAt_aeval_poly_div_pow (Polynomial.eulerKernelNum (2 * p)) (2 * p) hz
      rw [hd.deriv, show 2 * (p + 1) - 1 = 2 * p + 1 by omega,
        show 2 * (p + 1) = 2 * p + 2 by omega, Polynomial.eulerKernelNum_succ]
      simp only [map_mul, Polynomial.aeval_X]; ring
    have heq_mid :
        (fun w : ℂ ↦ Polynomial.aeval w (Polynomial.eulerKernelNum (2 * p)) / (w - 1) ^ (2 * p + 1))
          =ᶠ[𝓝 z]
          fun w : ℂ ↦ ((-1 : ℂ) ^ (p + 1) / (2 : ℂ) ^ (2 * p)) *
            (w * deriv (fun u : ℂ ↦ Polynomial.aeval (Complex.cayleySinRatio u)
              (Polynomial.sinSqDerivPoly p)) w) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      have heq_w :
          (fun u : ℂ ↦ Polynomial.aeval u (Polynomial.eulerKernelNum (2 * p - 1)) /
              (u - 1) ^ (2 * p)) =ᶠ[𝓝 w]
            fun u : ℂ ↦ (-1 : ℂ) ^ (p + 1) / (2 : ℂ) ^ (2 * p) *
              Polynomial.aeval (Complex.cayleySinRatio u) (Polynomial.sinSqDerivPoly p) := by
        filter_upwards [isOpen_ne.mem_nhds hw] with u hu
        exact ih hu
      rw [← hstep1 hw, heq_w.deriv_eq, deriv_const_mul_field']; ring
    rw [← hstep2, heq_mid.deriv_eq, deriv_const_mul_field',
      mul_left_comm z ((-1 : ℂ) ^ (p + 1) / (2 : ℂ) ^ (2 * p)),
      eulerOp_twice_aeval_cayleySinRatio (Polynomial.sinSqDerivPoly p) hz,
      Polynomial.sinSqDerivPoly_succ hp,
      show (-1 : ℂ) ^ (p + 1 + 1) = (-1 : ℂ) ^ (p + 1) * (-1) by rw [pow_succ],
      show (2 : ℂ) ^ (2 * (p + 1)) = (2 : ℂ) ^ (2 * p) * 4 by rw [mul_add, pow_add]; norm_num]
    ring

end SinSqDerivPoly

end PaperLib.Polynomial

namespace PaperLib.Complex

open _root_.Complex

/-! ### Bernoulli-root collapse via formal power series -/

section BernoulliRootCollapse

private lemma rescale_C_eq (a c : ℂ) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n; cases n <;> simp [PowerSeries.coeff_rescale]

private lemma rescale_exp_pow (a : ℂ) (j : ℕ) :
    (PowerSeries.rescale a (PowerSeries.exp ℂ)) ^ j =
      PowerSeries.rescale ((j : ℂ) * a) (PowerSeries.exp ℂ) := by
  induction j with
  | zero => ext n; simp
  | succ j ih =>
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add, Nat.cast_add_one, add_mul, one_mul]

private lemma inv_exp_mul_exp_sub_one_powerSeries {α : ℂ} (hα0 : α ≠ 0) (hne : α ≠ 1) :
    PowerSeries.mk (fun m : ℕ ↦
        (Polynomial.aeval α (Polynomial.eulerKernelNum m) / (α - 1) ^ (m + 1)) /
          (m.factorial : ℂ)) *
      (PowerSeries.C α * PowerSeries.exp ℂ - 1) = 1 := by
  let w₀ : ℂ := Complex.log α
  have hw₀_exp : Complex.exp w₀ = α := Complex.exp_log hα0
  have hw₀ : Complex.exp w₀ ≠ 1 := by rwa [hw₀_exp]
  ext m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hlocal :
      ((fun z : ℂ ↦ (Complex.exp (w₀ + z) - 1)⁻¹) * (fun z : ℂ ↦ α * Complex.exp z - 1)) =ᶠ[𝓝 0]
        fun _ ↦ (1 : ℂ) := by
    filter_upwards [(isOpen_exp_ne_one.preimage (by fun_prop : Continuous fun z ↦ w₀ + z)).mem_nhds
      (by simpa using hw₀)] with z hz
    have hz' : Complex.exp (w₀ + z) ≠ 1 := hz
    rw [Pi.mul_apply,
      show α * Complex.exp z = Complex.exp (w₀ + z) by rw [Complex.exp_add, hw₀_exp],
      inv_mul_cancel₀ (sub_ne_zero.mpr hz')]
  have hd1 : ContDiffAt ℂ m (fun z : ℂ ↦ (Complex.exp (w₀ + z) - 1)⁻¹) 0 :=
    (by fun_prop : ContDiffAt ℂ m (fun z ↦ Complex.exp (w₀ + z) - 1) 0).inv
      (sub_ne_zero.mpr (by simpa using hw₀))
  have hm_deriv := (hlocal.iteratedDeriv_eq m).symm
  rw [iteratedDeriv_const, iteratedDeriv_mul hd1 (by fun_prop)] at hm_deriv
  have hmfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hterm :
      ∑ i ∈ Finset.range (m + 1),
          (Polynomial.aeval α (Polynomial.eulerKernelNum i) / (α - 1) ^ (i + 1) /
            (i.factorial : ℂ)) *
            PowerSeries.coeff (m - i) (PowerSeries.C α * PowerSeries.exp ℂ - 1) =
        (∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℂ) *
              iteratedDeriv i (fun z : ℂ ↦ (Complex.exp (w₀ + z) - 1)⁻¹) 0 *
              iteratedDeriv (m - i) (fun z : ℂ ↦ α * Complex.exp z - 1) 0) /
          (m.factorial : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Finset.mem_range_succ_iff.mp hi
    have h1 : iteratedDeriv i (fun z : ℂ ↦ (Complex.exp (w₀ + z) - 1)⁻¹) 0 =
        Polynomial.aeval α (Polynomial.eulerKernelNum i) / (α - 1) ^ (i + 1) := by
      have hc := congrFun (iteratedDeriv_comp_const_add i (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) w₀) 0
      rw [hc, add_zero, iteratedDeriv_inv_exp_sub_one i hw₀, hw₀_exp]
    have h2 : iteratedDeriv (m - i) (fun z : ℂ ↦ α * Complex.exp z - 1) 0 =
        if m - i = 0 then α - 1 else α := by
      rcases eq_or_ne (m - i) 0 with h0 | hpos
      · simp [h0]
      · rw [ite_eq_right hpos, show (fun z : ℂ ↦ α * Complex.exp z - 1) =
          (fun z : ℂ ↦ α * Complex.exp z) - (fun _ ↦ (1 : ℂ)) from rfl,
          iteratedDeriv_sub (by fun_prop) contDiffAt_const, iteratedDeriv_const,
          ite_eq_right hpos, sub_zero, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
          Complex.iter_deriv_exp, Complex.exp_zero, mul_one]
    have hcoeff_r :
        PowerSeries.coeff (m - i) (PowerSeries.C α * PowerSeries.exp ℂ - 1) =
          (if m - i = 0 then α - 1 else α) * ((m - i).factorial : ℂ)⁻¹ := by
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp, PowerSeries.coeff_one]
      split_ifs with h0 <;> simp [h0, one_div]
    have hchoose : (m.choose i : ℂ) / (m.factorial : ℂ) =
        ((i.factorial : ℂ) * ((m - i).factorial : ℂ))⁻¹ := by
      have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hmif : ((m - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.choose_eq_factorial_div_factorial him,
        Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial him)
          (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))),
        Nat.cast_mul]
      field_simp [hmfact, hif, hmif]
    rw [h1, h2, hcoeff_r]
    calc _ = (Polynomial.aeval α (Polynomial.eulerKernelNum i) / (α - 1) ^ (i + 1)) *
            (if m - i = 0 then α - 1 else α) * ((i.factorial : ℂ) * ((m - i).factorial : ℂ))⁻¹ := by
          ring
      _ = _ := by rw [← hchoose]; ring
  simp only [PowerSeries.coeff_mk] at hterm ⊢
  rw [hterm, ← hm_deriv]
  split_ifs with hm0 <;> simp [hm0]

/-- Bernoulli-root collapse over `Finset.range k` for all `1 ≤ n`. -/
theorem sum_range_bernoulli_eval_mul_root {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {α : ℂ}
    (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.range k, (((Polynomial.bernoulli n).eval ((j : ℚ) / k) : ℚ) : ℂ) * α ^ j =
      (n : ℂ) / (k : ℂ) ^ (n - 1) *
        (Polynomial.aeval α (Polynomial.eulerKernelNum (n - 1)) / (α - 1) ^ n) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega : k ≠ 0)] at hpow; exact zero_ne_one hpow
  let S : PowerSeries ℂ := ∑ j ∈ Finset.range k, PowerSeries.C (α ^ j) *
    PowerSeries.mk fun m ↦
      Polynomial.aeval ((j : ℂ) / k) ((1 / (m.factorial : ℚ)) • Polynomial.bernoulli m)
  let q : PowerSeries ℂ := PowerSeries.C α * PowerSeries.rescale (1 / (k : ℂ)) (PowerSeries.exp ℂ)
  have hS_exp : S * (PowerSeries.exp ℂ - 1) = PowerSeries.X * ∑ j ∈ Finset.range k, q ^ j := by
    dsimp only [S]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, Polynomial.bernoulli_generating_function ((j : ℂ) / k)]
    dsimp only [q]
    rw [mul_pow, ← map_pow, rescale_exp_pow,
      show (j : ℂ) / k = (j : ℂ) * (1 / (k : ℂ)) by ring, mul_left_comm]
  have hqk : q ^ k = PowerSeries.exp ℂ := by
    dsimp only [q]
    rw [mul_pow, ← map_pow, hpow, map_one, one_mul, rescale_exp_pow,
      mul_one_div_cancel hkC, PowerSeries.rescale_one, RingHom.id_apply]
  have hexp_ne : PowerSeries.exp ℂ - 1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0; simp at h1
  have hSq : S * (q - 1) = PowerSeries.X := mul_right_cancel₀ hexp_ne <| by
    rw [mul_right_comm S (q - 1), hS_exp, mul_assoc, geom_sum_mul, hqk]
  let U : PowerSeries ℂ := PowerSeries.mk fun m : ℕ ↦
    (Polynomial.aeval α (Polynomial.eulerKernelNum m) / (α - 1) ^ (m + 1)) / (m.factorial : ℂ)
  have hUr : PowerSeries.rescale (1 / (k : ℂ)) U * (q - 1) = 1 := by
    have hm := congrArg (PowerSeries.rescale (1 / (k : ℂ)))
      (inv_exp_mul_exp_sub_one_powerSeries hα0 hne)
    rwa [map_mul, map_sub, map_one, map_mul, rescale_C_eq] at hm
  have hSU : S = PowerSeries.X * PowerSeries.rescale (1 / (k : ℂ)) U := by
    calc S = S * (PowerSeries.rescale (1 / (k : ℂ)) U * (q - 1)) := by rw [hUr, mul_one]
      _ = (S * (q - 1)) * PowerSeries.rescale (1 / (k : ℂ)) U := by ring
      _ = PowerSeries.X * PowerSeries.rescale (1 / (k : ℂ)) U := by rw [hSq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hSU
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale] at hcoeff
  have hL : PowerSeries.coeff (m + 1) S =
      (∑ j ∈ Finset.range k,
          (((Polynomial.bernoulli (m + 1)).eval ((j : ℚ) / k) : ℚ) : ℂ) * α ^ j) /
        ((m + 1).factorial : ℂ) := by
    dsimp only [S]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrat : (j : ℂ) / k = algebraMap ℚ ℂ ((j : ℚ) / k) := by simp
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Polynomial.smul_eq_C_mul,
      map_mul, Polynomial.aeval_C, hrat,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
    push_cast; ring
  rw [hL, PowerSeries.coeff_mk] at hcoeff
  have hm1f : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hres := congrArg (fun x : ℂ ↦ x * ((m + 1).factorial : ℂ)) hcoeff
  rw [div_mul_cancel₀ _ hm1f] at hres
  rw [hres, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_succ, one_div_pow]
  push_cast; field_simp [hmf, pow_ne_zero m hkC]

/-- Bernoulli-root collapse over `Finset.Icc 1 k` for all `2 ≤ n` and `1 ≤ k` with
`α ^ k = 1`, `α ≠ 1`. -/
theorem sum_bernoulli_eval_mul_root {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {α : ℂ}
    (hpow : α ^ k = 1) (hne : α ≠ 1) :
    ∑ j ∈ Finset.Icc 1 k, (((Polynomial.bernoulli n).eval ((j : ℚ) / k) : ℚ) : ℂ) * α ^ j =
      (n : ℂ) / (k : ℂ) ^ (n - 1) *
        (Polynomial.aeval α (Polynomial.eulerKernelNum (n - 1)) / (α - 1) ^ n) := by
  rw [← sum_range_bernoulli_eval_mul_root hk (by omega : 1 ≤ n) hpow hne,
    show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    show Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Finset.sum_insert (by simp)]
  congr 1
  rw [Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero, pow_zero, mul_one,
    div_self (Nat.cast_ne_zero.mpr (by omega)), Polynomial.bernoulli_eval_one, hpow, mul_one,
    bernoulli_eq_bernoulli'_of_ne_one (by omega : n ≠ 1)]

end BernoulliRootCollapse

/-! ### Even reciprocal-sine sums, $Y$-power sums, and reflection vanishing -/

section CoprimeTrigSums

/-- Evaluation of `∑_{1 ≤ m < k, (m, k) = 1} P_p(sin⁻²(π m / k))` in terms of `L(2p, 1)`. -/
theorem sum_coprime_aeval_sinSqDerivPoly_eq_LFunction {k p : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hp : 1 ≤ p) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        Polynomial.aeval (((Real.sin (π * m / k) ^ 2)⁻¹ : ℝ) : ℂ) (Polynomial.sinSqDerivPoly p) =
      2 * ((2 * p - 1).factorial : ℂ) / (π : ℂ) ^ (2 * p) * (k : ℂ) ^ (2 * p) *
        (1 : DirichletCharacter ℂ k).LFunction ((2 * p : ℕ) : ℂ) := by
  have hk1 : 1 ≤ k := by omega
  have h2p : 2 ≤ 2 * p := by omega
  have hL := DirichletCharacter.sum_binom_bernoulli_mul_weightedGaussSum_eq_LFunction (r := 2 * p)
    (1 : DirichletCharacter ℂ k) (by omega) (by simp [MulChar.one_apply isUnit_one.neg])
  rw [DirichletCharacter.sum_binom_bernoulli_mul_weightedGaussSum_eq_bernoulli_eval_of_two_le
    h2p (1 : DirichletCharacter ℂ k)] at hL
  have hram :
      ∑ j ∈ Finset.Icc 1 k,
          (((Polynomial.bernoulli (2 * p)).eval ((j : ℚ) / k) : ℚ) : ℂ) *
            DirichletCharacter.gaussSumAt (1 : DirichletCharacter ℂ k) j =
        ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
          ((2 * p : ℂ) / (k : ℂ) ^ (2 * p - 1) *
            ((-1 : ℂ) ^ (p + 1) / (2 : ℂ) ^ (2 * p) *
              Polynomial.aeval (((Real.sin (π * m / k) ^ 2)⁻¹ : ℝ) : ℂ)
                (Polynomial.sinSqDerivPoly p))) := by
    have hg : ∀ j : ℕ, DirichletCharacter.gaussSumAt (1 : DirichletCharacter ℂ k) j =
        ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
          (Complex.exp (2 * π * I * m / k)) ^ j := fun j ↦ by
      rw [← ZMod.ramanujanSumAt_eq_gaussSumAt_one, ZMod.ramanujanSumAt_def]
      have hs : (Finset.Icc 1 k).filter (Nat.Coprime · k) =
          (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hm1, hmk⟩, hcop⟩ ↦ ⟨⟨hm1, ?_⟩, hcop⟩,
          fun ⟨⟨hm1, hmk⟩, hcop⟩ ↦ ⟨⟨hm1, le_trans hmk (Nat.sub_le k 1)⟩, hcop⟩⟩
        by_contra hlt; have hmeq : m = k := by omega
        subst hmeq; exact absurd ((Nat.coprime_self m).mp hcop) (by omega)
      rw [hs]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hg, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hndvd : ¬ (k : ℤ) ∣ (m : ℤ) := fun ⟨q, hq⟩ ↦ by
      have : (0 : ℤ) < m := by omega
      have : (m : ℤ) < k := by omega
      have : 0 < q := by nlinarith
      nlinarith
    have hpow : (Complex.exp (2 * π * I * m / k)) ^ k = 1 := by
      rw [← Complex.exp_nat_mul]; exact exp_k_mul_two_pi_I_div hk1 m
    have hne : Complex.exp (2 * π * I * m / k) ≠ 1 := exp_two_pi_I_mul_div_ne_one hk1 hndvd
    rw [sum_bernoulli_eval_mul_root hk1 h2p hpow hne,
      Polynomial.eulerKernelNum_two_mul_sub_one_eq_sinSqDerivPoly hp hne,
      cayleySinRatio_exp_two_pi_mul_div hm.1.1 (by omega : m < k)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [hram, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc] at hL
  have hne_coeff :
      (2 * (p : ℂ)) / (k : ℂ) ^ (2 * p - 1) * ((-1 : ℂ) ^ (p + 1) / (2 : ℂ) ^ (2 * p)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega)))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))
      (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
  apply mul_left_cancel₀ hne_coeff
  rw [← hL, show I ^ (2 * p) = (-1 : ℂ) ^ p by rw [pow_mul, Complex.I_sq],
    show ((2 * p).factorial : ℂ) = (2 * (p : ℂ)) * ((2 * p - 1).factorial : ℂ) by
      rw [show 2 * p = (2 * p - 1) + 1 by omega, Nat.factorial_succ]
      push_cast [show 1 ≤ 2 * p by omega]; ring]
  simp only [MulChar.one_apply isUnit_one.neg]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (-1 : ℂ) ^ (p + 1) = -((-1 : ℂ) ^ p) by rw [pow_succ]; ring]
  field_simp [hkC, hpiC, hpC, pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0),
    pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [show (k : ℂ) ^ (2 * p) = (k : ℂ) * (k : ℂ) ^ (2 * p - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * p), pow_succ'],
    show (2 : ℂ) ^ (2 * p) = 2 * (2 : ℂ) ^ (2 * p - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * p), pow_succ']]
  ring_nf
  rw [show (-1 : ℂ) ^ (p * 2) = 1 by rw [mul_comm, pow_mul]; norm_num]
  ring

end CoprimeTrigSums

end PaperLib.Complex

namespace PaperLib.Real

section CoprimeTrigSums

private lemma sum_coprime_aeval_sinSqDerivPoly_eq_real {k : ℕ} (P : Polynomial ℚ) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        Polynomial.aeval (((Real.sin (π * m / k) ^ 2)⁻¹ : ℝ) : ℂ) P =
      ((∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
          Polynomial.aeval (Real.sin (π * m / k) ^ 2)⁻¹ P : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]; rfl

/-- Evaluation of `∑_{1 ≤ m < k, (m, k) = 1} P_p(sin⁻²(π m / k))` in terms of `jordanTotient`. -/
theorem sum_coprime_aeval_sinSqDerivPoly {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        Polynomial.aeval (Real.sin (π * m / k) ^ 2)⁻¹ (Polynomial.sinSqDerivPoly p) =
      (2 : ℝ) ^ (2 * p - 1) * (-1 : ℝ) ^ (p + 1) * (bernoulli (2 * p) : ℝ) / p *
        (ArithmeticFunction.jordanTotient (2 * p) k : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have hC := Complex.sum_coprime_aeval_sinSqDerivPoly_eq_LFunction hk hp
  have hL := DirichletCharacter.LFunction_one_two_mul (k := k) (m := p) (by omega)
  rw [show 2 * ((2 * p - 1).factorial : ℂ) / (π : ℂ) ^ (2 * p) * (k : ℂ) ^ (2 * p) *
      (1 : DirichletCharacter ℂ k).LFunction ((2 * p : ℕ) : ℂ) =
    2 * ((2 * p - 1).factorial : ℂ) *
      ((k : ℂ) ^ (2 * p) / (π : ℂ) ^ (2 * p) *
        (1 : DirichletCharacter ℂ k).LFunction (2 * (p : ℂ))) by
      rw [Nat.cast_mul, Nat.cast_ofNat]; ring,
    hL, sum_coprime_aeval_sinSqDerivPoly_eq_real] at hC
  have hfac : ((2 * p).factorial : ℂ) = (2 * (p : ℂ)) * ((2 * p - 1).factorial : ℂ) := by
    rw [show 2 * p = (2 * p - 1) + 1 by omega, Nat.factorial_succ]
    push_cast [show 1 ≤ 2 * p by omega]; ring
  rw [hfac] at hC
  have hR : ((2 * ((2 * p - 1).factorial : ℂ) *
      ((-1 : ℂ) ^ (p + 1) * (2 : ℂ) ^ (2 * p - 1) * (bernoulli (2 * p) : ℂ) /
        (2 * (p : ℂ) * ((2 * p - 1).factorial : ℂ)) *
        (ArithmeticFunction.jordanTotient (2 * p) k : ℂ)))) =
      (((2 : ℝ) ^ (2 * p - 1) * (-1 : ℝ) ^ (p + 1) * (bernoulli (2 * p) : ℝ) / p *
        (ArithmeticFunction.jordanTotient (2 * p) k : ℝ) : ℝ) : ℂ) := by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * p - 1)),
      Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]
  exact Complex.ofReal_injective (hC.trans hR)

private lemma exists_coeffs_sum_coprime_inv_sin_pow_aux :
    ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ → ℚ, ∀ {k : ℕ}, 2 ≤ k →
      ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k), (Real.sin (π * m / k) ^ (2 * p))⁻¹ =
        ∑ i ∈ Finset.Icc 1 p, (c i : ℝ) * (ArithmeticFunction.jordanTotient (2 * i) k : ℝ) := by
  classical
  intro p hp
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    set P := Polynomial.sinSqDerivPoly p
    set L : ℚ := P.leadingCoeff
    have hL_R : (L : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.sinSqDerivPoly_ne_zero hp))
    let rp : ℚ := (2 : ℚ) ^ (2 * p - 1) * (-1 : ℚ) ^ (p + 1) * bernoulli (2 * p) / p
    let cSub : ℕ → ℕ → ℚ := fun q i ↦
      if hq : 1 ≤ q ∧ q < p then (if i ≤ q then Classical.choose (ih q hq.2 hq.1) i else 0) else 0
    have hcSub : ∀ q ∈ Finset.Icc 1 (p - 1), ∀ {k : ℕ}, 2 ≤ k →
        ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
            (Real.sin (π * m / k) ^ (2 * q))⁻¹ =
          ∑ i ∈ Finset.Icc 1 (p - 1),
            (cSub q i : ℝ) * (ArithmeticFunction.jordanTotient (2 * i) k : ℝ) := by
      intro q hq k hk
      rw [Finset.mem_Icc] at hq
      rw [Classical.choose_spec (ih q (by omega) hq.1) (k := k) hk]
      have hsub : Finset.Icc 1 q ⊆ Finset.Icc 1 (p - 1) := Finset.Icc_subset_Icc_right (by omega)
      rw [← Finset.sum_subset hsub (fun i hi hni ↦ by
        simp only [Finset.mem_Icc] at hi hni
        simp [cSub, show ¬ i ≤ q by omega])]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      simp only [cSub]
      split_ifs <;> first | rfl | omega
    let c : ℕ → ℚ := fun i ↦
      if i = p then rp / L else -∑ q ∈ Finset.Icc 1 (p - 1), (P.coeff q / L) * cSub q i
    refine ⟨c, fun {k} hk ↦ ?_⟩
    have hpoly : ∀ x : ℝ, Polynomial.aeval x (Polynomial.sinSqDerivPoly p) =
        (L : ℝ) * x ^ p + ∑ q ∈ Finset.Icc 1 (p - 1), (P.coeff q : ℝ) * x ^ q := fun x ↦ by
      change Polynomial.aeval x P = _
      rw [Polynomial.aeval_eq_sum_range, Polynomial.sinSqDerivPoly_natDegree hp,
        show Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) by
          ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show P.coeff 0 = 0 by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.sinSqDerivPoly_eval_zero],
        show P.coeff p = L by
          dsimp only [L]; rw [← Polynomial.sinSqDerivPoly_natDegree hp, Polynomial.leadingCoeff]]
      simp [Algebra.smul_def]
    have hsum := sum_coprime_aeval_sinSqDerivPoly hk hp
    simp_rw [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    have hdiv :
        (L : ℝ) * ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
            (Real.sin (π * m / k) ^ (2 * p))⁻¹ =
          (rp : ℝ) * (ArithmeticFunction.jordanTotient (2 * p) k : ℝ) -
            ∑ q ∈ Finset.Icc 1 (p - 1), (P.coeff q : ℝ) *
              ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
                (Real.sin (π * m / k) ^ (2 * q))⁻¹ := by
      have h1 : ∀ t, ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
          ((Real.sin (π * m / k) ^ 2)⁻¹) ^ t =
          ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
            (Real.sin (π * m / k) ^ (2 * t))⁻¹ := fun t ↦
        Finset.sum_congr rfl fun m _ ↦ by rw [inv_pow, ← pow_mul]
      simp_rw [Finset.mul_sum, ← Finset.mul_sum, h1] at hsum
      dsimp only [rp]; push_cast; rw [← hsum]; ring
    have hmain :
        ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
            (Real.sin (π * m / k) ^ (2 * p))⁻¹ =
          ((rp / L : ℚ) : ℝ) * (ArithmeticFunction.jordanTotient (2 * p) k : ℝ) -
            ∑ q ∈ Finset.Icc 1 (p - 1), ((P.coeff q / L : ℚ) : ℝ) *
              ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
                (Real.sin (π * m / k) ^ (2 * q))⁻¹ := by
      apply mul_left_cancel₀ hL_R
      rw [hdiv, mul_sub, Finset.mul_sum]
      push_cast; field_simp [hL_R]
    rw [hmain]
    have hsub :
        ∑ q ∈ Finset.Icc 1 (p - 1), ((P.coeff q / L : ℚ) : ℝ) *
            ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
              (Real.sin (π * m / k) ^ (2 * q))⁻¹ =
          ∑ i ∈ Finset.Icc 1 (p - 1),
            ((∑ q ∈ Finset.Icc 1 (p - 1), (P.coeff q / L) * cSub q i : ℚ) : ℝ) *
              (ArithmeticFunction.jordanTotient (2 * i) k : ℝ) := by
      calc _ = ∑ q ∈ Finset.Icc 1 (p - 1), ∑ i ∈ Finset.Icc 1 (p - 1),
              ((P.coeff q / L * cSub q i : ℚ) : ℝ) *
                (ArithmeticFunction.jordanTotient (2 * i) k : ℝ) := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [hcSub q hq hk, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast; ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast; rw [Finset.sum_mul]
    rw [hsub, show Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have htop : (c p : ℝ) * (ArithmeticFunction.jordanTotient (2 * p) k : ℝ) =
        ((rp / L : ℚ) : ℝ) * (ArithmeticFunction.jordanTotient (2 * p) k : ℝ) := by
      dsimp only [c]; simp
    rw [htop, sub_eq_add_neg]; congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    dsimp only [c]; rw [ite_eq_right (by omega : i ≠ p), Rat.cast_neg, neg_mul]

/-- For every `p ≥ 1`, `∑_{1 ≤ m < k, (m, k) = 1} sin⁻(2p)(π m / k)` is a `ℚ`-linear
combination of `J_2(k), ..., J_{2p}(k)` with coefficients independent of `k ≥ 2`. -/
theorem exists_coeffs_sum_coprime_inv_sin_pow {p : ℕ} (hp : 1 ≤ p) :
    ∃ c : Fin p → ℚ, ∀ {k : ℕ}, 2 ≤ k →
      ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k), (Real.sin (π * m / k) ^ (2 * p))⁻¹ =
        ∑ i : Fin p, (c i : ℝ) * (ArithmeticFunction.jordanTotient (2 * (i.1 + 1)) k : ℝ) := by
  obtain ⟨c, hc⟩ := exists_coeffs_sum_coprime_inv_sin_pow_aux p hp
  refine ⟨fun i ↦ c (i.1 + 1), fun {k} hk ↦ ?_⟩
  dsimp only
  rw [hc hk, Fin.sum_univ_eq_sum_range (fun i ↦ (c (i + 1) : ℝ) *
    (ArithmeticFunction.jordanTotient (2 * (i + 1)) k : ℝ))]
  refine (Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
      by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_coprime_aeval_sinSqDerivPoly_of_LFunction {k p : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hp : 1 ≤ p) {rhs : ℂ}
    (hL : (k : ℂ) ^ (2 * p) / (π : ℂ) ^ (2 * p) *
      (1 : DirichletCharacter ℂ k).LFunction ((2 * p : ℕ) : ℂ) = rhs)
    {rhsR : ℝ} (hrhs : (2 * ((2 * p - 1).factorial : ℂ)) * rhs = (rhsR : ℂ)) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        Polynomial.aeval (Real.sin (π * m / k) ^ 2)⁻¹ (Polynomial.sinSqDerivPoly p) = rhsR := by
  have hC := Complex.sum_coprime_aeval_sinSqDerivPoly_eq_LFunction hk hp
  rw [show 2 * ((2 * p - 1).factorial : ℂ) / (π : ℂ) ^ (2 * p) * (k : ℂ) ^ (2 * p) *
      (1 : DirichletCharacter ℂ k).LFunction ((2 * p : ℕ) : ℂ) =
    2 * ((2 * p - 1).factorial : ℂ) *
      ((k : ℂ) ^ (2 * p) / (π : ℂ) ^ (2 * p) *
        (1 : DirichletCharacter ℂ k).LFunction ((2 * p : ℕ) : ℂ)) by ring,
    hL, hrhs, sum_coprime_aeval_sinSqDerivPoly_eq_real] at hC
  exact Complex.ofReal_injective hC

/-- Explicit evaluation for `p = 1` (`2 ≤ k`):
`∑_{1 ≤ m < k, (m, k) = 1} sin⁻²(π m / k) = J_2(k) / 3`. -/
theorem sum_coprime_inv_sin_sq {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k), (Real.sin (π * m / k) ^ 2)⁻¹ =
      (ArithmeticFunction.jordanTotient 2 k : ℝ) / 3 := by
  have : NeZero k := ⟨by omega⟩
  have hR := sum_coprime_aeval_sinSqDerivPoly_of_LFunction hk (p := 1) le_rfl
    (DirichletCharacter.LFunction_one_two (k := k))
    (rhsR := (ArithmeticFunction.jordanTotient 2 k : ℝ) / 3) (by push_cast; norm_num; ring)
  simpa [Polynomial.sinSqDerivPoly_one] using hR

/-- Explicit evaluation for `p = 2` (`2 ≤ k`):
`∑_{1 ≤ m < k, (m, k) = 1} sin⁻⁴(π m / k) = J_4(k) / 45 + 2 / 9 * J_2(k)`. -/
theorem sum_coprime_inv_sin_pow_four {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k), (Real.sin (π * m / k) ^ 4)⁻¹ =
      (ArithmeticFunction.jordanTotient 4 k : ℝ) / 45 +
        2 / 9 * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have hR := sum_coprime_aeval_sinSqDerivPoly_of_LFunction hk (p := 2) (by decide)
    (DirichletCharacter.LFunction_one_four (k := k))
    (rhsR := 2 / 15 * (ArithmeticFunction.jordanTotient 4 k : ℝ))
    (by push_cast; norm_num [Nat.factorial]; ring)
  simp only [Polynomial.sinSqDerivPoly_two, map_sub, map_mul, map_ofNat, map_pow,
    Polynomial.aeval_X, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inv_pow, ← pow_mul] at hR
  norm_num [sum_coprime_inv_sin_sq hk] at hR; linarith

/-- Explicit evaluation for `p = 3` (`2 ≤ k`):
`∑_{1 ≤ m < k, (m, k) = 1} sin⁻⁶(π m / k) = 2/945 * J_6(k) + 1/45 * J_4(k) + 8/45 * J_2(k)`. -/
theorem sum_coprime_inv_sin_pow_six {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k), (Real.sin (π * m / k) ^ 6)⁻¹ =
      2 / 945 * (ArithmeticFunction.jordanTotient 6 k : ℝ) +
        1 / 45 * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
        8 / 45 * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have hR := sum_coprime_aeval_sinSqDerivPoly_of_LFunction hk (p := 3) (by decide)
    (DirichletCharacter.LFunction_one_six (k := k))
    (rhsR := 16 / 63 * (ArithmeticFunction.jordanTotient 6 k : ℝ))
    (by push_cast; norm_num [Nat.factorial]; ring)
  simp only [Polynomial.sinSqDerivPoly_three, map_add, map_sub, map_mul, map_ofNat, map_pow,
    Polynomial.aeval_X, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← inv_pow, ← pow_mul] at hR
  norm_num [sum_coprime_inv_sin_sq hk, sum_coprime_inv_sin_pow_four hk] at hR; linarith

/-- Explicit evaluation for `p = 4` (`2 ≤ k`):
`∑_{1 ≤ m < k, (m, k) = 1} sin⁻⁸(π m / k) =`
`1/4725 * J_8(k) + 8/2835 * J_6(k) + 14/675 * J_4(k) + 16/105 * J_2(k)`. -/
theorem sum_coprime_inv_sin_pow_eight {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k), (Real.sin (π * m / k) ^ 8)⁻¹ =
      1 / 4725 * (ArithmeticFunction.jordanTotient 8 k : ℝ) +
        8 / 2835 * (ArithmeticFunction.jordanTotient 6 k : ℝ) +
        14 / 675 * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
        16 / 105 * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have hR := sum_coprime_aeval_sinSqDerivPoly_of_LFunction hk (p := 4) (by decide)
    (DirichletCharacter.LFunction_one_eight (k := k))
    (rhsR := 16 / 15 * (ArithmeticFunction.jordanTotient 8 k : ℝ))
    (by push_cast; norm_num [Nat.factorial]; ring)
  simp only [Polynomial.sinSqDerivPoly_four, map_sub, map_add, map_mul, map_ofNat, map_pow,
    Polynomial.aeval_X, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← inv_pow, ← pow_mul] at hR
  norm_num [sum_coprime_inv_sin_sq hk, sum_coprime_inv_sin_pow_four hk,
    sum_coprime_inv_sin_pow_six hk] at hR
  linarith

end CoprimeTrigSums

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

section CoprimeYPowers

private lemma sum_coprime_root_Y_pow_eq {k : ℕ} (hk : 2 ≤ k) (p : ℕ) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        (Complex.exp (2 * π * I * m / k) / (Complex.exp (2 * π * I * m / k) - 1) ^ 2) ^ p =
      (-1 / 4 : ℂ) ^ p *
        ((∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
          (Real.sin (π * m / k) ^ (2 * p))⁻¹ : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  have hY : Complex.exp (2 * π * I * m / k) / (Complex.exp (2 * π * I * m / k) - 1) ^ 2 =
      (-1 / 4 : ℂ) * ((Real.sin (π * m / k) ^ 2)⁻¹ : ℝ) := by
    have hcay := cayleySinRatio_exp_two_pi_mul_div hm.1.1 (by omega : m < k)
    rw [cayleySinRatio_def] at hcay
    rw [Complex.ofReal_inv, Complex.ofReal_pow, ← hcay]; ring
  rw [hY, mul_pow, ← Complex.ofReal_pow, inv_pow, ← pow_mul]

/-- Sum of `Y(m) = exp(2π i m / k) / (exp(2π i m / k) - 1)^2` over `1 ≤ m < k`, `(m, k) = 1`. -/
theorem sum_coprime_root_Y_pow_one {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        Complex.exp (2 * π * I * m / k) / (Complex.exp (2 * π * I * m / k) - 1) ^ 2 =
      -(ArithmeticFunction.jordanTotient 2 k : ℂ) / 12 := by
  have h := sum_coprime_root_Y_pow_eq hk 1
  simp only [pow_one, mul_one] at h
  rw [h, Real.sum_coprime_inv_sin_sq hk]; push_cast; ring

/-- Sum of `Y(m)^2` over `1 ≤ m < k`, `(m, k) = 1`. -/
theorem sum_coprime_root_Y_pow_two {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        (Complex.exp (2 * π * I * m / k) / (Complex.exp (2 * π * I * m / k) - 1) ^ 2) ^ 2 =
      (ArithmeticFunction.jordanTotient 4 k : ℂ) / 720 +
        (ArithmeticFunction.jordanTotient 2 k : ℂ) / 72 := by
  rw [sum_coprime_root_Y_pow_eq hk 2, show 2 * 2 = 4 from rfl,
    Real.sum_coprime_inv_sin_pow_four hk]; push_cast; ring

/-- Sum of `Y(m)^3` over `1 ≤ m < k`, `(m, k) = 1`. -/
theorem sum_coprime_root_Y_pow_three {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        (Complex.exp (2 * π * I * m / k) / (Complex.exp (2 * π * I * m / k) - 1) ^ 2) ^ 3 =
      -(ArithmeticFunction.jordanTotient 6 k : ℂ) / 30240 -
        (ArithmeticFunction.jordanTotient 4 k : ℂ) / 2880 -
        (ArithmeticFunction.jordanTotient 2 k : ℂ) / 360 := by
  rw [sum_coprime_root_Y_pow_eq hk 3, show 2 * 3 = 6 from rfl,
    Real.sum_coprime_inv_sin_pow_six hk]; push_cast; ring

/-- Sum of `Y(m)^4` over `1 ≤ m < k`, `(m, k) = 1`. -/
theorem sum_coprime_root_Y_pow_four {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        (Complex.exp (2 * π * I * m / k) / (Complex.exp (2 * π * I * m / k) - 1) ^ 2) ^ 4 =
      (ArithmeticFunction.jordanTotient 8 k : ℂ) / 1209600 +
        (ArithmeticFunction.jordanTotient 6 k : ℂ) / 90720 +
        7 * (ArithmeticFunction.jordanTotient 4 k : ℂ) / 86400 +
        (ArithmeticFunction.jordanTotient 2 k : ℂ) / 1680 := by
  rw [sum_coprime_root_Y_pow_eq hk 4, show 2 * 4 = 8 from rfl,
    Real.sum_coprime_inv_sin_pow_eight hk]; push_cast; ring

end CoprimeYPowers

end PaperLib.Complex

namespace PaperLib.Real

section ReflectionVanishing

private lemma coprime_sub_left_iff {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) :
    (k - m).Coprime k ↔ m.Coprime k := by
  have : NeZero k := ⟨by omega⟩
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, Nat.cast_sub hm, ZMod.natCast_self,
    zero_sub, IsUnit.neg_iff]

/-- Reflection vanishing for odd cosine powers over reduced residues modulo `k ≥ 2`:
`∑_{1 ≤ m < k, (m, k) = 1} cos(π m / k)^a / sin(π m / k)^b = 0` for odd `a` and any `b`. -/
theorem sum_coprime_cos_pow_div_sin_pow_eq_zero {k a : ℕ} (b : ℕ) (hk : 2 ≤ k) (ha : Odd a) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
        Real.cos (π * m / k) ^ a / Real.sin (π * m / k) ^ b = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbij :
      ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
          Real.cos (π * m / k) ^ a / Real.sin (π * m / k) ^ b =
        ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k),
          -(Real.cos (π * m / k) ^ a / Real.sin (π * m / k) ^ b) := by
    refine Finset.sum_bij' (fun m _ ↦ k - m) (fun m _ ↦ k - m) ?_ ?_ ?_ ?_ fun m hm ↦ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, (coprime_sub_left_iff (by omega) (by omega)).mpr hm.2⟩
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, (coprime_sub_left_iff (by omega) (by omega)).mpr hm.2⟩
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm; omega
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have harg : π * ((k - m : ℕ) : ℝ) / k = π - π * m / k := by
        rw [Nat.cast_sub (by omega : m ≤ k)]; field_simp [hkR]
      rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, ha.neg_pow, neg_div, neg_neg]
  rw [Finset.sum_neg_distrib] at hbij; linarith

/-- Reflection vanishing for cotangent sums over reduced residues modulo `k ≥ 2`:
`∑_{1 ≤ m < k, (m, k) = 1} cot(π m / k) = 0`. -/
theorem sum_coprime_cot_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    ∑ m ∈ (Finset.Icc 1 (k - 1)).filter (Nat.Coprime · k), Real.cot (π * m / k) = 0 := by
  have h := sum_coprime_cos_pow_div_sin_pow_eq_zero 1 hk odd_one
  simpa [Real.cot_eq_cos_div_sin] using h

end ReflectionVanishing

end PaperLib.Real
