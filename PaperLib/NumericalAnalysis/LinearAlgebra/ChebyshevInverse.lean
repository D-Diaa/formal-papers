module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev Matrix Inverse Approximation and Axelsson Spectral-Norm Bounds

Shifted Chebyshev polynomial approximations to the inverse $X^{-1}$ of a real symmetric positive
definite matrix $X$ whose spectrum lies in $[\mu', \ell']$ ($0 < \mu' \le \ell'$), together with
the rescaled approximation on general $[\mu, \ell]$, the matrix-vector product evaluator via the
Chebyshev three-term recurrence, Axelsson's geometric spectral-norm error bound, and sharp `Fin 2`
non-vacuity and boundary-violation witnesses.

## Main declarations

- `Matrix.chebyshevInvCoeff`, `Matrix.chebyshevInvCoeff_zero`, `Matrix.chebyshevInvCoeff_succ`,
  `Matrix.chebyshevInvCoeff_scaled`: Chebyshev series coefficients $c_k(\mu', \ell')$ for
  $\lambda^{-1}$ on $[\mu', \ell']$.
- `Matrix.chebyshevInvPoly`, `Matrix.chebyshevInvPoly_eval`,
  `Matrix.natDegree_chebyshevInvPoly_le`: shifted Chebyshev inverse polynomial of degree at most
  `K`.
- `Matrix.chebyshev_T_geom_partialSum_eq`, `Matrix.hasSum_chebyshevInvCoeff_mul_T`,
  `Matrix.abs_inv_sub_chebyshevInvPoly_eval_le`, `Matrix.abs_inv_sub_chebyshevInv_eval_le`:
  finite telescoping identity, infinite Chebyshev expansion of $\lambda^{-1}$, and Axelsson's
  uniform scalar error bound on $[\mu', \ell']$.
- `Matrix.chebyshevAffineMat`, `Matrix.chebyshevInvApprox`, `Matrix.chebyshevInvApproxScaled`,
  `Matrix.chebyshevInvApprox_eq_aeval`, `Matrix.chebyshevInvApproxScaled_eq_chebyshevInvApprox`:
  shifted matrix Chebyshev inverse approximant and its rescaled counterpart on $[\mu, \ell]$.
- `Matrix.chebyshevVecIter`, `Matrix.chebyshevInvMulVec`, `Matrix.chebyshevInvMulVecScaled`,
  `Matrix.chebyshevInvMulVec_eq_mulVec`, `Matrix.chebyshevInvMulVecScaled_eq_mulVec`:
  matrix-vector product evaluators via the Chebyshev three-term recurrence and their exact
  equivalence with matrix-vector multiplication.
- `Matrix.IsHermitian.smul_one_le_iff_le_eigenvalues`,
  `Matrix.IsHermitian.le_smul_one_iff_eigenvalues_le`,
  `Matrix.IsHermitian.smul_one_le_iff_le_minEigenvalue`,
  `Matrix.IsHermitian.le_smul_one_iff_maxEigenvalue_le`,
  `Matrix.IsHermitian.l2_opNorm_inv_le_of_smul_one_le`,
  `Matrix.l2_opNorm_inv_sub_chebyshevInvApprox_le_of_eigenvalues`,
  `Matrix.l2_opNorm_inv_sub_chebyshevInvApprox_le`,
  `Matrix.l2_opNorm_inv_sub_chebyshevInvApprox_le_of_extremeEigenvalues`,
  `Matrix.l2_opNorm_inv_sub_chebyshevInvApproxScaled_le`,
  `Matrix.l2_opNorm_inv_sub_chebyshevInvApproxScaled_le_div`: Loewner-order spectral bridges and
  Axelsson's matrix spectral-norm bounds.
- `Matrix.chebyshevInvApprox_fin_two_diag_witness`,
  `Matrix.chebyshevInvApprox_fin_two_nondiag_witness`,
  `Matrix.chebyshevInvApprox_fin_two_sharpness_witness`: concrete `Fin 2` equality-attaining
  non-vacuity witnesses (`diagonal ![1, 4]` at `K = 0, 1, 2` and a non-diagonal symmetric witness)
  and hypothesis-violation sharpness counterexamples.
-/

@[expose] public section

namespace Matrix

open Filter Polynomial
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### Chebyshev Inverse Coefficients and Scalar Polynomials -/

section ChebyshevInvCoeff

/-- The $k$-th Chebyshev series coefficient for $\lambda^{-1}$ on $[\mu', \ell']$:
$$c_k(\mu', \ell') = \frac{2}{\sqrt{\ell' \mu'}}
  \left(\frac{\sqrt{\mu'/\ell'} - 1}{\sqrt{\mu'/\ell'} + 1}\right)^k.$$ -/
noncomputable def chebyshevInvCoeff (μ' ℓ' : ℝ) (k : ℕ) : ℝ :=
  (2 / Real.sqrt (ℓ' * μ')) *
    ((Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)) ^ k

/-- Definitional expansion of `Matrix.chebyshevInvCoeff`. -/
theorem chebyshevInvCoeff_def (μ' ℓ' : ℝ) (k : ℕ) :
    chebyshevInvCoeff μ' ℓ' k =
      (2 / Real.sqrt (ℓ' * μ')) *
        ((Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)) ^ k := rfl

/-- Zeroth Chebyshev inverse coefficient $c_0(\mu', \ell') = 2 / \sqrt{\ell' \mu'}$. -/
@[simp, grind =]
theorem chebyshevInvCoeff_zero (μ' ℓ' : ℝ) :
    chebyshevInvCoeff μ' ℓ' 0 = 2 / Real.sqrt (ℓ' * μ') := by
  simp [chebyshevInvCoeff_def]

/-- Geometric recurrence $c_{k+1}(\mu', \ell') = c_k(\mu', \ell') \cdot
\frac{\sqrt{\mu'/\ell'} - 1}{\sqrt{\mu'/\ell'} + 1}$. -/
@[simp, grind =]
theorem chebyshevInvCoeff_succ (μ' ℓ' : ℝ) (k : ℕ) :
    chebyshevInvCoeff μ' ℓ' (k + 1) =
      chebyshevInvCoeff μ' ℓ' k * ((Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)) := by
  simp [chebyshevInvCoeff_def, pow_succ, mul_assoc]

/-- Degenerate endpoint $\mu' = \ell' > 0$: $c_0(\mu', \mu') = 2 / \mu'$. -/
theorem chebyshevInvCoeff_self_zero {μ' : ℝ} (hμ : 0 < μ') :
    chebyshevInvCoeff μ' μ' 0 = 2 / μ' := by
  rw [chebyshevInvCoeff_zero, ← sq, Real.sqrt_sq hμ.le]

/-- Degenerate endpoint $\mu' = \ell' > 0$: $c_k(\mu', \mu') = 0$ for every $k \ge 1$. -/
theorem chebyshevInvCoeff_self {μ' : ℝ} (hμ : 0 < μ') {k : ℕ} (hk : 1 ≤ k) :
    chebyshevInvCoeff μ' μ' k = 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [chebyshevInvCoeff_def, div_self hμ.ne', Real.sqrt_one, sub_self, zero_div,
    zero_pow hk0, mul_zero]

private lemma sqrt_div_mul_sqrt_div {μ' ℓ' : ℝ} (hμ : 0 < μ') (hℓ : 0 < ℓ') :
    Real.sqrt (μ' / ℓ') * Real.sqrt (ℓ' / μ') = 1 := by
  rw [← Real.sqrt_mul (div_pos hμ hℓ).le, div_mul_div_cancel₀ hℓ.ne', div_self hμ.ne',
    Real.sqrt_one]

private lemma ratio_eq_neg_ratio {μ' ℓ' : ℝ} (hμ : 0 < μ') (hℓ : 0 < ℓ') :
    (Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1) =
      -((Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1)) := by
  have hs_pos : 0 < Real.sqrt (μ' / ℓ') := Real.sqrt_pos.mpr (div_pos hμ hℓ)
  have ht_pos : 0 < Real.sqrt (ℓ' / μ') := Real.sqrt_pos.mpr (div_pos hℓ hμ)
  have hmul : Real.sqrt (μ' / ℓ') * Real.sqrt (ℓ' / μ') = 1 := sqrt_div_mul_sqrt_div hμ hℓ
  field_simp [hs_pos.ne', ht_pos.ne']
  linear_combination 2 * hmul

/-- Alternating sign representation of `Matrix.chebyshevInvCoeff` in terms of
$q = \frac{\sqrt{\ell'/\mu'} - 1}{\sqrt{\ell'/\mu'} + 1}$ for $0 < \mu', \ell'$. -/
theorem chebyshevInvCoeff_eq_neg_one_pow_mul {μ' ℓ' : ℝ} (hμ : 0 < μ') (hℓ : 0 < ℓ') (k : ℕ) :
    chebyshevInvCoeff μ' ℓ' k =
      (-1 : ℝ) ^ k * ((2 / Real.sqrt (ℓ' * μ')) *
        ((Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1)) ^ k) := by
  rw [chebyshevInvCoeff_def, ratio_eq_neg_ratio hμ hℓ, neg_eq_neg_one_mul, mul_pow]
  ring

/-- Magnitude of `Matrix.chebyshevInvCoeff` when $0 < \mu' \le \ell'$. -/
theorem abs_chebyshevInvCoeff {μ' ℓ' : ℝ} (hμ : 0 < μ') (hμℓ : μ' ≤ ℓ') (k : ℕ) :
    |chebyshevInvCoeff μ' ℓ' k| =
      (2 / Real.sqrt (ℓ' * μ')) *
        ((Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1)) ^ k := by
  have hℓ : 0 < ℓ' := hμ.trans_le hμℓ
  have hq_nonneg : 0 ≤ (Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1) := by
    have h1 : 1 ≤ Real.sqrt (ℓ' / μ') := by
      rw [Real.le_sqrt (by norm_num) (div_pos hℓ hμ).le, one_pow, le_div_iff₀ hμ, one_mul]
      exact hμℓ
    exact div_nonneg (sub_nonneg.mpr h1) (by positivity)
  rw [chebyshevInvCoeff_eq_neg_one_pow_mul hμ hℓ, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hq_nonneg k))]

/-- Scaling invariance of the Chebyshev inverse coefficients under $\mu \mapsto \mu / (2\ell)$,
$\ell \mapsto 1 / 2$ for every $\ell > 0$. -/
theorem chebyshevInvCoeff_scaled (μ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) :
    (1 / (2 * ℓ)) * chebyshevInvCoeff (μ / (2 * ℓ)) (1 / 2) k = chebyshevInvCoeff μ ℓ k := by
  rw [chebyshevInvCoeff_def, chebyshevInvCoeff_def]
  have hratio : (μ / (2 * ℓ)) / (1 / 2 : ℝ) = μ / ℓ := by field_simp [hℓ.ne']
  rw [hratio]
  by_cases hμ : 0 ≤ μ
  · have harg : (1 / 2 : ℝ) * (μ / (2 * ℓ)) = (ℓ * μ) / (2 * ℓ) ^ 2 := by
      field_simp [hℓ.ne']
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (μ / (2 * ℓ))) = Real.sqrt (ℓ * μ) / (2 * ℓ) := by
      rw [harg, Real.sqrt_div (mul_nonneg hℓ.le hμ), Real.sqrt_sq (by linarith)]
    rw [hsqrt]
    by_cases hprod : Real.sqrt (ℓ * μ) = 0
    · simp [hprod]
    · field_simp [hℓ.ne', hprod]
  · have hle : μ ≤ 0 := le_of_not_ge hμ
    have hs1 : Real.sqrt ((1 / 2 : ℝ) * (μ / (2 * ℓ))) = 0 :=
      Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg hle (by positivity)))
    have hs2 : Real.sqrt (ℓ * μ) = 0 :=
      Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonneg_of_nonpos hℓ.le hle)
    rw [hs1, hs2]
    simp

end ChebyshevInvCoeff

section ScalarPolynomial

/-- Degree-$\le K$ shifted Chebyshev polynomial approximating $\lambda^{-1}$ on $[\mu', \ell']$:
$$p_K(\lambda) = \frac{c_0}{2} + \sum_{k=1}^{K} c_k \,
  T_k\!\left(\frac{2\lambda - (\ell' + \mu')}{\ell' - \mu'}\right).$$ -/
noncomputable def chebyshevInvPoly (K : ℕ) (μ' ℓ' : ℝ) : ℝ[X] :=
  Polynomial.C (chebyshevInvCoeff μ' ℓ' 0 / 2) +
    ∑ k ∈ Finset.Icc 1 K,
      Polynomial.C (chebyshevInvCoeff μ' ℓ' k) *
        (Chebyshev.T ℝ k).comp
          (Polynomial.C (2 / (ℓ' - μ')) * (Polynomial.X - Polynomial.C ((ℓ' + μ') / 2)))

/-- Definitional expansion of `Matrix.chebyshevInvPoly`. -/
theorem chebyshevInvPoly_def (K : ℕ) (μ' ℓ' : ℝ) :
    chebyshevInvPoly K μ' ℓ' =
      Polynomial.C (chebyshevInvCoeff μ' ℓ' 0 / 2) +
        ∑ k ∈ Finset.Icc 1 K,
          Polynomial.C (chebyshevInvCoeff μ' ℓ' k) *
            (Chebyshev.T ℝ k).comp
              (Polynomial.C (2 / (ℓ' - μ')) * (Polynomial.X - Polynomial.C ((ℓ' + μ') / 2))) := rfl

/-- Constant degree-`0` shifted Chebyshev inverse polynomial. -/
@[simp, grind =]
theorem chebyshevInvPoly_zero (μ' ℓ' : ℝ) :
    chebyshevInvPoly 0 μ' ℓ' = Polynomial.C (chebyshevInvCoeff μ' ℓ' 0 / 2) := by
  simp [chebyshevInvPoly_def]

/-- Inductive step adding the `(K + 1)`-st shifted Chebyshev term to `Matrix.chebyshevInvPoly`. -/
@[simp, grind =]
theorem chebyshevInvPoly_succ (K : ℕ) (μ' ℓ' : ℝ) :
    chebyshevInvPoly (K + 1) μ' ℓ' =
      chebyshevInvPoly K μ' ℓ' +
        Polynomial.C (chebyshevInvCoeff μ' ℓ' (K + 1)) *
          (Chebyshev.T ℝ (K + 1)).comp
            (Polynomial.C (2 / (ℓ' - μ')) * (Polynomial.X - Polynomial.C ((ℓ' + μ') / 2))) := by
  rw [chebyshevInvPoly_def, chebyshevInvPoly_def, Finset.sum_Icc_succ_top (by omega), add_assoc]
  push_cast
  rfl

/-- Pointwise evaluation formula for `Matrix.chebyshevInvPoly`. -/
theorem chebyshevInvPoly_eval (K : ℕ) (μ' ℓ' lam : ℝ) :
    (chebyshevInvPoly K μ' ℓ').eval lam =
      chebyshevInvCoeff μ' ℓ' 0 / 2 +
        ∑ k ∈ Finset.Icc 1 K,
          chebyshevInvCoeff μ' ℓ' k *
            (Chebyshev.T ℝ k).eval ((2 * lam - (ℓ' + μ')) / (ℓ' - μ')) := by
  rw [chebyshevInvPoly_def, eval_add, eval_C, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C]
  congr 2
  ring

/-- Degree bound $\deg(p_K) \le K$ for `Matrix.chebyshevInvPoly`. -/
theorem natDegree_chebyshevInvPoly_le (K : ℕ) (μ' ℓ' : ℝ) :
    (chebyshevInvPoly K μ' ℓ').natDegree ≤ K := by
  rw [chebyshevInvPoly_def]
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
  have haff : (Polynomial.C (2 / (ℓ' - μ')) *
      (Polynomial.X - Polynomial.C ((ℓ' + μ') / 2))).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp, Chebyshev.natDegree_T ℝ k, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left k haff).trans (by simpa using hk_le)

end ScalarPolynomial

/-! ### Exact Telescoping Identity and Axelsson's Scalar Error Bound -/

section ScalarAxelsson

/-- Exact finite telescoping identity for the Chebyshev–Poisson kernel partial sum: for all
$r, z \in \mathbb{R}$ and $N \in \mathbb{N}$,
$$(1 - 2 r z + r^2) \left(\frac{1}{2} + \sum_{k=1}^{N} r^k T_k(z)\right)
  = \frac{1 - r^2}{2} - r^{N+1} T_{N+1}(z) + r^{N+2} T_N(z).$$ -/
theorem chebyshev_T_geom_partialSum_eq (r z : ℝ) (N : ℕ) :
    (1 - 2 * r * z + r ^ 2) *
        (1 / 2 + ∑ k ∈ Finset.Icc 1 N, r ^ k * (Chebyshev.T ℝ k).eval z) =
      (1 - r ^ 2) / 2 - r ^ (N + 1) * (Chebyshev.T ℝ (N + 1)).eval z +
        r ^ (N + 2) * (Chebyshev.T ℝ N).eval z := by
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty, add_zero, zero_add,
      Nat.cast_zero, Chebyshev.T_one, Chebyshev.T_zero, eval_X, eval_one, pow_one, mul_one]
    ring
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, mul_add, ih]
    have hrec : (Chebyshev.T ℝ ((N : ℤ) + 2)).eval z =
        2 * z * (Chebyshev.T ℝ ((N : ℤ) + 1)).eval z - (Chebyshev.T ℝ (N : ℤ)).eval z := by
      rw [Chebyshev.T_add_two ℝ (N : ℤ), eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    rw [show ((N + 1 : ℕ) : ℤ) + 1 = (N : ℤ) + 2 by omega,
      show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by omega, hrec]
    ring

private lemma chebyshev_denom_identity {μ' ℓ' lam : ℝ} (hμ : 0 < μ') (hμℓ : μ' < ℓ') :
    let r := (Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)
    let z := (2 * lam - (ℓ' + μ')) / (ℓ' - μ')
    1 - 2 * r * z + r ^ 2 = 4 * lam / (ℓ' * (Real.sqrt (μ' / ℓ') + 1) ^ 2) ∧
      (2 / Real.sqrt (ℓ' * μ')) * ((1 - r ^ 2) / 2) =
        4 / (ℓ' * (Real.sqrt (μ' / ℓ') + 1) ^ 2) := by
  dsimp only
  have hℓ : 0 < ℓ' := hμ.trans hμℓ
  have hsub : ℓ' - μ' ≠ 0 := sub_ne_zero.mpr hμℓ.ne'
  have hs_pos : 0 < Real.sqrt (μ' / ℓ') := Real.sqrt_pos.mpr (div_pos hμ hℓ)
  have hs1 : Real.sqrt (μ' / ℓ') + 1 ≠ 0 := by positivity
  have hs_sq : Real.sqrt (μ' / ℓ') ^ 2 = μ' / ℓ' := Real.sq_sqrt (div_pos hμ hℓ).le
  have hprod_sqrt : Real.sqrt (ℓ' * μ') = ℓ' * Real.sqrt (μ' / ℓ') := by
    rw [show ℓ' * μ' = ℓ' ^ 2 * (μ' / ℓ') by field_simp [hℓ.ne'],
      Real.sqrt_mul (sq_nonneg ℓ'), Real.sqrt_sq hℓ.le]
  have hp_pos : 0 < Real.sqrt (ℓ' * μ') := Real.sqrt_pos.mpr (mul_pos hℓ hμ)
  refine ⟨?_, ?_⟩
  · have hs2 : ℓ' * Real.sqrt (μ' / ℓ') ^ 2 = μ' := by
      rw [hs_sq]
      field_simp [hℓ.ne']
    have hnum : (1 - 2 * ((Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)) *
        ((2 * lam - (ℓ' + μ')) / (ℓ' - μ')) +
        ((Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)) ^ 2) *
        (ℓ' * (Real.sqrt (μ' / ℓ') + 1) ^ 2) = 4 * lam := by
      field_simp [hs1, hsub]
      linear_combination (4 * ℓ' - 4 * lam) * hs2
    exact (eq_div_iff (by positivity)).mpr hnum
  · rw [hprod_sqrt]
    field_simp [hs1, hs_pos.ne', hℓ.ne']
    ring

private lemma chebyshev_partialSum_sub_inv_eq {μ' ℓ' lam : ℝ} (hμ : 0 < μ') (hμℓ : μ' < ℓ')
    (hlam : 0 < lam) (N : ℕ) :
    let r := (Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)
    let z := (2 * lam - (ℓ' + μ')) / (ℓ' - μ')
    (chebyshevInvPoly N μ' ℓ').eval lam - lam⁻¹ =
      (2 / Real.sqrt (ℓ' * μ')) *
        (r ^ (N + 2) * (Chebyshev.T ℝ N).eval z -
          r ^ (N + 1) * (Chebyshev.T ℝ (N + 1)).eval z) /
        (1 - 2 * r * z + r ^ 2) := by
  dsimp only
  set r : ℝ := (Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)
  set z : ℝ := (2 * lam - (ℓ' + μ')) / (ℓ' - μ')
  have hℓ : 0 < ℓ' := hμ.trans hμℓ
  obtain ⟨hden_eq, hnum_eq⟩ := chebyshev_denom_identity (lam := lam) hμ hμℓ
  have hden_pos : 0 < 1 - 2 * r * z + r ^ 2 := by
    rw [hden_eq]
    have hs_pos : 0 < Real.sqrt (μ' / ℓ') := Real.sqrt_pos.mpr (div_pos hμ hℓ)
    positivity
  have hpoly : (chebyshevInvPoly N μ' ℓ').eval lam =
      (2 / Real.sqrt (ℓ' * μ')) *
        (1 / 2 + ∑ k ∈ Finset.Icc 1 N, r ^ k * (Chebyshev.T ℝ k).eval z) := by
    rw [chebyshevInvPoly_eval, chebyshevInvCoeff_zero, mul_add, Finset.mul_sum]
    simp only [chebyshevInvCoeff_def, r, z]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpoly]
  have hid := chebyshev_T_geom_partialSum_eq r z N
  have hinv : (2 / Real.sqrt (ℓ' * μ')) * ((1 - r ^ 2) / 2) / (1 - 2 * r * z + r ^ 2) =
      lam⁻¹ := by
    rw [hnum_eq, hden_eq]
    have hs_add : Real.sqrt (μ' / ℓ') + 1 ≠ 0 := by positivity
    field_simp [hℓ.ne', hs_add, hlam.ne']
  set S : ℝ := (2 / Real.sqrt (ℓ' * μ')) *
    (1 / 2 + ∑ k ∈ Finset.Icc 1 N, r ^ k * (Chebyshev.T ℝ k).eval z)
  have hmul_id : (1 - 2 * r * z + r ^ 2) * S =
      (2 / Real.sqrt (ℓ' * μ')) * ((1 - r ^ 2) / 2) +
        (2 / Real.sqrt (ℓ' * μ')) *
          (r ^ (N + 2) * (Chebyshev.T ℝ N).eval z -
            r ^ (N + 1) * (Chebyshev.T ℝ (N + 1)).eval z) := by
    dsimp only [S]
    linear_combination (2 / Real.sqrt (ℓ' * μ')) * hid
  have hdiff : S - (2 / Real.sqrt (ℓ' * μ')) * ((1 - r ^ 2) / 2) / (1 - 2 * r * z + r ^ 2) =
      ((1 - 2 * r * z + r ^ 2) * S - (2 / Real.sqrt (ℓ' * μ')) * ((1 - r ^ 2) / 2)) /
        (1 - 2 * r * z + r ^ 2) := by
    field_simp [hden_pos.ne']
  rw [← hinv, hdiff, hmul_id, add_sub_cancel_left]

private lemma z_mem_Icc_of_mem_Icc {μ' ℓ' lam : ℝ} (hμℓ : μ' < ℓ')
    (hlam : lam ∈ Set.Icc μ' ℓ') :
    |(2 * lam - (ℓ' + μ')) / (ℓ' - μ')| ≤ 1 := by
  have hsub : 0 < ℓ' - μ' := sub_pos.mpr hμℓ
  rw [abs_div, abs_of_pos hsub, div_le_one hsub, abs_le]
  exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩

private lemma q_mem_Ico {μ' ℓ' : ℝ} (hμ : 0 < μ') (hμℓ : μ' < ℓ') :
    let q := (Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1)
    0 < q ∧ q < 1 := by
  dsimp only
  have hℓ : 0 < ℓ' := hμ.trans hμℓ
  have h1 : 1 < Real.sqrt (ℓ' / μ') := by
    rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hμ]
    exact hμℓ
  refine ⟨div_pos (sub_pos.mpr h1) (by positivity), ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

private lemma tendsto_chebyshevInvPoly_eval {μ' ℓ' lam : ℝ} (hμ : 0 < μ') (hμℓ : μ' < ℓ')
    (hlam : lam ∈ Set.Icc μ' ℓ') :
    Tendsto (fun N ↦ (chebyshevInvPoly N μ' ℓ').eval lam) atTop (𝓝 lam⁻¹) := by
  have hℓ : 0 < ℓ' := hμ.trans hμℓ
  have hlam_pos : 0 < lam := hμ.trans_le hlam.1
  set r : ℝ := (Real.sqrt (μ' / ℓ') - 1) / (Real.sqrt (μ' / ℓ') + 1)
  set q : ℝ := (Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1)
  set z : ℝ := (2 * lam - (ℓ' + μ')) / (ℓ' - μ')
  obtain ⟨hq_pos, hq_lt⟩ := q_mem_Ico hμ hμℓ
  have hr_abs : |r| = q := by
    rw [show r = -q from ratio_eq_neg_ratio hμ hℓ, abs_neg, abs_of_pos hq_pos]
  have hz_abs : |z| ≤ 1 := z_mem_Icc_of_mem_Icc hμℓ hlam
  obtain ⟨hden_eq, _⟩ := chebyshev_denom_identity (lam := lam) hμ hμℓ
  have hden_pos : 0 < 1 - 2 * r * z + r ^ 2 := by
    rw [hden_eq]
    have hs_pos : 0 < Real.sqrt (μ' / ℓ') := Real.sqrt_pos.mpr (div_pos hμ hℓ)
    positivity
  set C : ℝ := (2 / Real.sqrt (ℓ' * μ')) * (q + 1) / (1 - 2 * r * z + r ^ 2)
  have hrem_bound : ∀ N : ℕ, ‖(chebyshevInvPoly N μ' ℓ').eval lam - lam⁻¹‖ ≤ C * q ^ (N + 1) := by
    intro N
    rw [Real.norm_eq_abs, chebyshev_partialSum_sub_inv_eq hμ hμℓ hlam_pos N, abs_div,
      abs_of_pos hden_pos, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt (ℓ' * μ'))]
    have hTN : |(Chebyshev.T ℝ N).eval z| ≤ 1 := Chebyshev.abs_eval_T_real_le_one N hz_abs
    have hTN1 : |(Chebyshev.T ℝ (N + 1)).eval z| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one (N + 1) hz_abs
    have hnum : |r ^ (N + 2) * (Chebyshev.T ℝ N).eval z -
        r ^ (N + 1) * (Chebyshev.T ℝ (N + 1)).eval z| ≤ (q + 1) * q ^ (N + 1) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow, hr_abs, pow_succ', mul_assoc]
      calc q * (q ^ (N + 1) * |(Chebyshev.T ℝ N).eval z|) +
            q ^ (N + 1) * |(Chebyshev.T ℝ (N + 1)).eval z|
          ≤ q * (q ^ (N + 1) * 1) + q ^ (N + 1) * 1 := by gcongr
        _ = (q + 1) * q ^ (N + 1) := by ring
    calc (2 / Real.sqrt (ℓ' * μ')) * |r ^ (N + 2) * (Chebyshev.T ℝ N).eval z -
          r ^ (N + 1) * (Chebyshev.T ℝ (N + 1)).eval z| / (1 - 2 * r * z + r ^ 2)
        ≤ (2 / Real.sqrt (ℓ' * μ')) * ((q + 1) * q ^ (N + 1)) / (1 - 2 * r * z + r ^ 2) := by
          gcongr
      _ = C * q ^ (N + 1) := by simp only [C]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hrem_bound ?_
  have hpow : Tendsto (fun N : ℕ ↦ q ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).comp (tendsto_add_atTop_nat 1)
  simpa using hpow.const_mul C

/-- Infinite Chebyshev series representation of $\lambda^{-1}$ on $[\mu', \ell']$ for
$0 < \mu' < \ell'$. -/
theorem hasSum_chebyshevInvCoeff_mul_T {μ' ℓ' lam : ℝ} (hμ : 0 < μ') (hμℓ : μ' < ℓ')
    (hlam : lam ∈ Set.Icc μ' ℓ') :
    HasSum (fun k : ℕ ↦
      if k = 0 then chebyshevInvCoeff μ' ℓ' 0 / 2
      else chebyshevInvCoeff μ' ℓ' k * (Chebyshev.T ℝ k).eval ((2 * lam - (ℓ' + μ')) / (ℓ' - μ')))
      lam⁻¹ := by
  have hℓ : 0 < ℓ' := hμ.trans hμℓ
  set z : ℝ := (2 * lam - (ℓ' + μ')) / (ℓ' - μ')
  set q : ℝ := (Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1)
  obtain ⟨hq_pos, hq_lt⟩ := q_mem_Ico hμ hμℓ
  have hz_abs : |z| ≤ 1 := z_mem_Icc_of_mem_Icc hμℓ hlam
  let f : ℕ → ℝ := fun k ↦
    if k = 0 then chebyshevInvCoeff μ' ℓ' 0 / 2
    else chebyshevInvCoeff μ' ℓ' k * (Chebyshev.T ℝ k).eval z
  have hsum : Summable f := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left
      (2 / Real.sqrt (ℓ' * μ'))) fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [f, ↓reduceIte, chebyshevInvCoeff_zero, pow_zero, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 / Real.sqrt (ℓ' * μ') / 2)]
      linarith [show (0 : ℝ) < 2 / Real.sqrt (ℓ' * μ') by positivity]
    · simp only [f, hk0, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_chebyshevInvCoeff hμ hμℓ.le]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (pow_nonneg hq_pos.le k))
        (Chebyshev.abs_eval_T_real_le_one k hz_abs)
  rw [hsum.hasSum_iff_tendsto_nat]
  have hshift : (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), f k) =
      fun N : ℕ ↦ (chebyshevInvPoly N μ' ℓ').eval lam := by
    ext N
    rw [Finset.sum_range_succ', show f 0 = chebyshevInvCoeff μ' ℓ' 0 / 2 by simp [f],
      chebyshevInvPoly_eval, add_comm]
    congr 1
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext; simp,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    dsimp only [f]
    simp only [hk, ↓reduceIte, add_comm 1 k, z, Nat.cast_add, Nat.cast_one]
  have ht := tendsto_chebyshevInvPoly_eval hμ hμℓ hlam
  rw [← hshift] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp ht

private lemma one_sub_two_div_sqrt_add_one {μ' ℓ' : ℝ} (hμ : 0 < μ') (hμℓ : μ' ≤ ℓ') :
    1 - 2 / (Real.sqrt (ℓ' / μ') + 1) = (Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1) := by
  have hℓ : 0 < ℓ' := hμ.trans_le hμℓ
  have hden : Real.sqrt (ℓ' / μ') + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- **Axelsson's scalar Chebyshev inverse approximation bound**: for $0 < \mu' \le \ell'$,
$\lambda \in [\mu', \ell']$, and $K \in \mathbb{N}$,
$$\left|\lambda^{-1} - p_K(\lambda)\right|
  \le \frac{\sqrt{\ell'/\mu'} - 1}{\sqrt{\ell' \mu'}}
      \left(1 - \frac{2}{\sqrt{\ell'/\mu'} + 1}\right)^K.$$ -/
theorem abs_inv_sub_chebyshevInvPoly_eval_le {μ' ℓ' lam : ℝ} (hμ : 0 < μ') (hμℓ : μ' ≤ ℓ')
    (hlam : lam ∈ Set.Icc μ' ℓ') (K : ℕ) :
    |lam⁻¹ - (chebyshevInvPoly K μ' ℓ').eval lam| ≤
      ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) *
        (1 - 2 / (Real.sqrt (ℓ' / μ') + 1)) ^ K := by
  rw [one_sub_two_div_sqrt_add_one hμ hμℓ]
  rcases eq_or_lt_of_le hμℓ with rfl | hlt
  · have hlam_eq : lam = μ' := le_antisymm hlam.2 hlam.1
    rw [hlam_eq, div_self hμ.ne', Real.sqrt_one, sub_self, zero_div, zero_div, zero_pow_eq,
      mul_ite, mul_one, mul_zero, chebyshevInvPoly_eval, chebyshevInvCoeff_self_zero hμ]
    have hsum0 : ∑ k ∈ Finset.Icc 1 K, chebyshevInvCoeff μ' μ' k *
        (Chebyshev.T ℝ k).eval ((2 * μ' - (μ' + μ')) / (μ' - μ')) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [chebyshevInvCoeff_self hμ (Finset.mem_Icc.mp hk).1, zero_mul]
    rw [hsum0, add_zero, show 2 / μ' / 2 = μ'⁻¹ by ring, sub_self, abs_zero]
    split_ifs <;> norm_num
  · have hℓ : 0 < ℓ' := hμ.trans hlt
    set q : ℝ := (Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1)
    set z : ℝ := (2 * lam - (ℓ' + μ')) / (ℓ' - μ')
    obtain ⟨hq_pos, hq_lt⟩ := q_mem_Ico hμ hlt
    have hz_abs : |z| ≤ 1 := z_mem_Icc_of_mem_Icc hlt hlam
    have h1q : 1 - q = 2 / (Real.sqrt (ℓ' / μ') + 1) := by
      have hden : Real.sqrt (ℓ' / μ') + 1 ≠ 0 := by positivity
      simp only [q]
      field_simp [hden]
      ring
    have hpref : (2 / Real.sqrt (ℓ' * μ')) * (q ^ (K + 1) / (1 - q)) =
        ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) * q ^ K := by
      have hden : Real.sqrt (ℓ' / μ') + 1 ≠ 0 := by positivity
      have hp_ne : Real.sqrt (ℓ' * μ') ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hℓ hμ)).ne'
      rw [h1q, pow_succ']
      simp only [q]
      field_simp [hden, hp_ne]
    have htail : ∀ N : ℕ, K ≤ N →
        |(chebyshevInvPoly N μ' ℓ').eval lam - (chebyshevInvPoly K μ' ℓ').eval lam| ≤
          ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) * q ^ K := by
      intro N hKN
      rw [chebyshevInvPoly_eval, chebyshevInvPoly_eval, add_sub_add_left_eq_sub]
      have hsplit : ∑ k ∈ Finset.Icc 1 N, chebyshevInvCoeff μ' ℓ' k * (Chebyshev.T ℝ k).eval z -
          ∑ k ∈ Finset.Icc 1 K, chebyshevInvCoeff μ' ℓ' k * (Chebyshev.T ℝ k).eval z =
          ∑ k ∈ Finset.Icc (K + 1) N,
            chebyshevInvCoeff μ' ℓ' k * (Chebyshev.T ℝ k).eval z := by
        have hIcc : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
            simp only [Finset.mem_Icc] at hk1 hk2; omega
        rw [hIcc, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hsplit]
      have hsum_le : |∑ k ∈ Finset.Icc (K + 1) N,
          chebyshevInvCoeff μ' ℓ' k * (Chebyshev.T ℝ k).eval z| ≤
          (2 / Real.sqrt (ℓ' * μ')) * ∑ k ∈ Finset.Icc (K + 1) N, q ^ k := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_chebyshevInvCoeff hμ hlt.le]
        exact mul_le_of_le_one_right (mul_nonneg (by positivity) (pow_nonneg hq_pos.le k))
          (Chebyshev.abs_eval_T_real_le_one k hz_abs)
      have hgeom : ∑ k ∈ Finset.Icc (K + 1) N, q ^ k ≤ q ^ (K + 1) / (1 - q) := by
        rw [show Finset.Icc (K + 1) N = Finset.Ico (K + 1) (N + 1) by ext; simp,
          Finset.sum_Ico_eq_sum_range]
        have hsum_shift : ∑ j ∈ Finset.range (N + 1 - (K + 1)), q ^ (K + 1 + j) =
            q ^ (K + 1) * ∑ j ∈ Finset.range (N + 1 - (K + 1)), q ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ pow_add q (K + 1) j
        have hgeom_sum : ∑ j ∈ Finset.range (N + 1 - (K + 1)), q ^ j ≤ (1 - q)⁻¹ := by
          rw [geom_sum_eq hq_lt.ne, div_le_iff_of_neg (sub_neg.mpr hq_lt)]
          have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
          have hinv : (1 - q)⁻¹ * (q - 1) = -1 := by
            rw [show q - 1 = -(1 - q) by ring, mul_neg, inv_mul_cancel₀ h1q_pos.ne']
          rw [hinv]
          linarith [pow_nonneg hq_pos.le (N + 1 - (K + 1))]
        rw [hsum_shift, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hgeom_sum (pow_nonneg hq_pos.le (K + 1))
      calc |∑ k ∈ Finset.Icc (K + 1) N, chebyshevInvCoeff μ' ℓ' k * (Chebyshev.T ℝ k).eval z|
          ≤ (2 / Real.sqrt (ℓ' * μ')) * ∑ k ∈ Finset.Icc (K + 1) N, q ^ k := hsum_le
        _ ≤ (2 / Real.sqrt (ℓ' * μ')) * (q ^ (K + 1) / (1 - q)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) * q ^ K := hpref
    have htend : Tendsto (fun N : ℕ ↦
        |(chebyshevInvPoly N μ' ℓ').eval lam - (chebyshevInvPoly K μ' ℓ').eval lam|)
        atTop (𝓝 |lam⁻¹ - (chebyshevInvPoly K μ' ℓ').eval lam|) :=
      ((tendsto_chebyshevInvPoly_eval hμ hlt hlam).sub_const _).abs
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨K, htail⟩)

/-- Expanded scalar form of Axelsson's Chebyshev inverse error bound on $[\mu', \ell']$. -/
theorem abs_inv_sub_chebyshevInv_eval_le {μ' ℓ' lam : ℝ} (hμ : 0 < μ') (hμℓ : μ' ≤ ℓ')
    (hlam : lam ∈ Set.Icc μ' ℓ') (K : ℕ) :
    |lam⁻¹ - (chebyshevInvCoeff μ' ℓ' 0 / 2 +
      ∑ k ∈ Finset.Icc 1 K,
        chebyshevInvCoeff μ' ℓ' k *
          (Chebyshev.T ℝ k).eval ((2 * lam - (ℓ' + μ')) / (ℓ' - μ')))| ≤
      ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) *
        (1 - 2 / (Real.sqrt (ℓ' / μ') + 1)) ^ K := by
  rw [← chebyshevInvPoly_eval]
  exact abs_inv_sub_chebyshevInvPoly_eval_le hμ hμℓ hlam K

end ScalarAxelsson

/-! ### Matrix Chebyshev Inverse Approximant and Scaling Invariance -/

section AffineMat

variable {n : Type*} [DecidableEq n]

/-- Affine matrix rescaling mapping $[\mu', \ell']$ onto $[-1, 1]$:
$$Z'(\mu', \ell', X) = \frac{2}{\ell' - \mu'} \left(X - \frac{\ell' + \mu'}{2} I\right).$$ -/
noncomputable def chebyshevAffineMat (μ' ℓ' : ℝ) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (2 / (ℓ' - μ')) • (X - ((ℓ' + μ') / 2) • (1 : Matrix n n ℝ))

/-- Definitional expansion of `Matrix.chebyshevAffineMat`. -/
theorem chebyshevAffineMat_def (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevAffineMat μ' ℓ' X =
      (2 / (ℓ' - μ')) • (X - ((ℓ' + μ') / 2) • (1 : Matrix n n ℝ)) := rfl

/-- At a degenerate interval $\mu' = \ell'$, `Matrix.chebyshevAffineMat` vanishes. -/
@[simp, grind =]
theorem chebyshevAffineMat_self (μ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevAffineMat μ' μ' X = 0 := by
  simp [chebyshevAffineMat_def]

/-- Transposition commutes with `Matrix.chebyshevAffineMat`. -/
@[simp, grind =]
theorem chebyshevAffineMat_transpose (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    (chebyshevAffineMat μ' ℓ' X)ᵀ = chebyshevAffineMat μ' ℓ' Xᵀ := by
  simp [chebyshevAffineMat_def, transpose_smul, transpose_sub, transpose_one]

/-- Symmetry preservation for `Matrix.chebyshevAffineMat`. -/
theorem isSymm_chebyshevAffineMat {μ' ℓ' : ℝ} {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (chebyshevAffineMat μ' ℓ' X).IsSymm := by
  rw [IsSymm, chebyshevAffineMat_transpose, hX.eq]

/-- Hermitian preservation for `Matrix.chebyshevAffineMat`. -/
theorem isHermitian_chebyshevAffineMat {μ' ℓ' : ℝ} {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    (chebyshevAffineMat μ' ℓ' X).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_chebyshevAffineMat hX.isSymm)

/-- Rescaling invariance of `Matrix.chebyshevAffineMat` for any $\ell \ne 0$:
$$Z'\!\left(\frac{\mu}{2\ell}, \frac{1}{2}, \frac{1}{2\ell} X\right) = Z'(\mu, \ell, X).$$ -/
theorem chebyshevAffineMat_scaled (μ : ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (X : Matrix n n ℝ) :
    chebyshevAffineMat (μ / (2 * ℓ)) (1 / 2) ((1 / (2 * ℓ)) • X) =
      chebyshevAffineMat μ ℓ X := by
  rw [chebyshevAffineMat_def, chebyshevAffineMat_def]
  rcases eq_or_ne μ ℓ with rfl | hne
  · have h0 : (1 / 2 : ℝ) - μ / (2 * μ) = 0 := by field_simp [hℓ]; ring
    rw [h0]
    simp
  · have hsub : ℓ - μ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsub' : (1 / 2 : ℝ) - μ / (2 * ℓ) ≠ 0 := by
      rw [show (1 / 2 : ℝ) - μ / (2 * ℓ) = (ℓ - μ) / (2 * ℓ) by field_simp [hℓ]]
      exact div_ne_zero hsub (mul_ne_zero two_ne_zero hℓ)
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 2
    · field_simp [hℓ, hsub, hsub']
    · field_simp [hℓ, hsub, hsub']

/-- Evaluation of `Matrix.chebyshevAffineMat` on a diagonal matrix. -/
theorem chebyshevAffineMat_diagonal {μ' ℓ' : ℝ} (d : n → ℝ) :
    chebyshevAffineMat μ' ℓ' (diagonal d) =
      diagonal (fun i ↦ (2 * d i - (ℓ' + μ')) / (ℓ' - μ')) := by
  ext i j
  simp [chebyshevAffineMat_def]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

end AffineMat

section MatrixApprox

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix polynomial evaluation form of `Matrix.chebyshevAffineMat`. -/
theorem chebyshevAffineMat_eq_aeval (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevAffineMat μ' ℓ' X =
      Polynomial.aeval X
        (Polynomial.C (2 / (ℓ' - μ')) * (Polynomial.X - Polynomial.C ((ℓ' + μ') / 2))) := by
  rw [chebyshevAffineMat_def]
  simp only [map_mul, map_sub, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

/-- Bridge to `Polynomial.chebyshevAffineMap` from `ChebyshevSmoother`:
`chebyshevAffineMat μ' ℓ' X = aeval X (-Polynomial.chebyshevAffineMap μ' ℓ')`. -/
theorem chebyshevAffineMat_eq_aeval_neg_chebyshevAffineMap (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevAffineMat μ' ℓ' X =
      Polynomial.aeval X (-Polynomial.chebyshevAffineMap μ' ℓ') := by
  rw [chebyshevAffineMat_eq_aeval]
  congr 1
  rw [Polynomial.chebyshevAffineMap_def, mul_sub, ← C_mul, neg_sub]
  congr 2
  ring

/-- Order-`K` shifted matrix Chebyshev inverse approximant on $[\mu', \ell']$:
$$P_K(\mu', \ell', X) = \frac{c_0(\mu', \ell')}{2} I
  + \sum_{k=1}^{K} c_k(\mu', \ell') \, T_k\bigl(Z'(\mu', \ell', X)\bigr).$$ -/
noncomputable def chebyshevInvApprox (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (chebyshevInvCoeff μ' ℓ' 0 / 2) • (1 : Matrix n n ℝ) +
    ∑ k ∈ Finset.Icc 1 K,
      chebyshevInvCoeff μ' ℓ' k • Polynomial.aeval (chebyshevAffineMat μ' ℓ' X) (Chebyshev.T ℝ k)

/-- Definitional expansion of `Matrix.chebyshevInvApprox`. -/
theorem chebyshevInvApprox_def (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevInvApprox K μ' ℓ' X =
      (chebyshevInvCoeff μ' ℓ' 0 / 2) • (1 : Matrix n n ℝ) +
        ∑ k ∈ Finset.Icc 1 K,
          chebyshevInvCoeff μ' ℓ' k •
            Polynomial.aeval (chebyshevAffineMat μ' ℓ' X) (Chebyshev.T ℝ k) := rfl

/-- Order-`0` matrix Chebyshev inverse approximant: $(c_0(\mu', \ell') / 2) I$. -/
@[simp, grind =]
theorem chebyshevInvApprox_zero (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevInvApprox 0 μ' ℓ' X = (chebyshevInvCoeff μ' ℓ' 0 / 2) • (1 : Matrix n n ℝ) := by
  simp [chebyshevInvApprox_def]

/-- Incremental step formula for `Matrix.chebyshevInvApprox`. -/
@[simp, grind =]
theorem chebyshevInvApprox_succ (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevInvApprox (K + 1) μ' ℓ' X =
      chebyshevInvApprox K μ' ℓ' X +
        chebyshevInvCoeff μ' ℓ' (K + 1) •
          Polynomial.aeval (chebyshevAffineMat μ' ℓ' X) (Chebyshev.T ℝ (K + 1)) := by
  rw [chebyshevInvApprox_def, chebyshevInvApprox_def, Finset.sum_Icc_succ_top (by omega),
    add_assoc, show ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 by omega]

/-- Exact degeneration of `Matrix.chebyshevInvApprox` at $\mu' = \ell' > 0$ to $(\mu')^{-1} I$. -/
@[simp, grind =]
theorem chebyshevInvApprox_self (K : ℕ) {μ' : ℝ} (hμ : 0 < μ') (X : Matrix n n ℝ) :
    chebyshevInvApprox K μ' μ' X = μ'⁻¹ • (1 : Matrix n n ℝ) := by
  rw [chebyshevInvApprox_def, chebyshevInvCoeff_self_zero hμ]
  have hsum0 : ∑ k ∈ Finset.Icc 1 K,
      chebyshevInvCoeff μ' μ' k •
        Polynomial.aeval (chebyshevAffineMat μ' μ' X) (Chebyshev.T ℝ k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [chebyshevInvCoeff_self hμ (Finset.mem_Icc.mp hk).1, zero_smul]
  rw [hsum0, add_zero, show 2 / μ' / 2 = μ'⁻¹ by ring]

/-- Identification of `Matrix.chebyshevInvApprox` as matrix polynomial evaluation of
`Matrix.chebyshevInvPoly`. -/
theorem chebyshevInvApprox_eq_aeval (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevInvApprox K μ' ℓ' X = Polynomial.aeval X (chebyshevInvPoly K μ' ℓ') := by
  rw [chebyshevInvApprox_def, chebyshevInvPoly_def, map_add, aeval_C,
    Algebra.algebraMap_eq_smul_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, aeval_comp,
    ← chebyshevAffineMat_eq_aeval]

private lemma aeval_transpose_eq {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℝ) (P : ℝ[X]) :
    (Polynomial.aeval X P)ᵀ = Polynomial.aeval Xᵀ P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, transpose_add, hp, hq]
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      transpose_smul, transpose_pow]

/-- Transposition commutes with `Matrix.chebyshevInvApprox`. -/
@[simp, grind =]
theorem chebyshevInvApprox_transpose (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    (chebyshevInvApprox K μ' ℓ' X)ᵀ = chebyshevInvApprox K μ' ℓ' Xᵀ := by
  rw [chebyshevInvApprox_eq_aeval, chebyshevInvApprox_eq_aeval, aeval_transpose_eq]

/-- Symmetry/Hermitian preservation for `Matrix.chebyshevInvApprox`. -/
theorem isHermitian_chebyshevInvApprox (K : ℕ) (μ' ℓ' : ℝ) {X : Matrix n n ℝ}
    (hX : X.IsHermitian) : (chebyshevInvApprox K μ' ℓ' X).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, chebyshevInvApprox_transpose, hX.isSymm.eq]

/-- Diagonal evaluation of `Matrix.chebyshevInvApprox`. -/
theorem chebyshevInvApprox_diagonal (K : ℕ) (μ' ℓ' : ℝ) (d : n → ℝ) :
    chebyshevInvApprox K μ' ℓ' (diagonal d) =
      diagonal (fun i ↦ (chebyshevInvPoly K μ' ℓ').eval (d i)) := by
  rw [chebyshevInvApprox_eq_aeval]
  simpa using aeval_conj_diagonal (I := n) (R := ℝ) (V := 1) isUnit_one d (by simp)
    (chebyshevInvPoly K μ' ℓ')

/-- Rescaled order-`K` Chebyshev matrix inverse approximant on $[\mu, \ell]$:
$$\widetilde{P}_K(\mu, \ell, X) = \frac{1}{2\ell} \,
  P_K\!\left(\frac{\mu}{2\ell}, \frac{1}{2}, \frac{1}{2\ell} X\right).$$ -/
noncomputable def chebyshevInvApproxScaled (K : ℕ) (μ ℓ : ℝ) (X : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (1 / (2 * ℓ)) • chebyshevInvApprox K (μ / (2 * ℓ)) (1 / 2) ((1 / (2 * ℓ)) • X)

/-- Definitional expansion of `Matrix.chebyshevInvApproxScaled`. -/
theorem chebyshevInvApproxScaled_def (K : ℕ) (μ ℓ : ℝ) (X : Matrix n n ℝ) :
    chebyshevInvApproxScaled K μ ℓ X =
      (1 / (2 * ℓ)) • chebyshevInvApprox K (μ / (2 * ℓ)) (1 / 2) ((1 / (2 * ℓ)) • X) := rfl

/-- Exact scaling invariance: for $\ell > 0$, `Matrix.chebyshevInvApproxScaled K μ ℓ X` equals
`Matrix.chebyshevInvApprox K μ ℓ X`. -/
theorem chebyshevInvApproxScaled_eq_chebyshevInvApprox (K : ℕ) (μ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (X : Matrix n n ℝ) :
    chebyshevInvApproxScaled K μ ℓ X = chebyshevInvApprox K μ ℓ X := by
  rw [chebyshevInvApproxScaled_def, chebyshevInvApprox_def, chebyshevInvApprox_def,
    smul_add, Finset.smul_sum, smul_smul, chebyshevAffineMat_scaled μ hℓ.ne' X]
  congr 1
  · rw [show (1 / (2 * ℓ)) * (chebyshevInvCoeff (μ / (2 * ℓ)) (1 / 2) 0 / 2) =
        ((1 / (2 * ℓ)) * chebyshevInvCoeff (μ / (2 * ℓ)) (1 / 2) 0) / 2 by ring,
      chebyshevInvCoeff_scaled μ hℓ 0]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, chebyshevInvCoeff_scaled μ hℓ k]

/-- Symmetry/Hermitian preservation for `Matrix.chebyshevInvApproxScaled`. -/
theorem isHermitian_chebyshevInvApproxScaled (K : ℕ) (μ ℓ : ℝ) {X : Matrix n n ℝ}
    (hX : X.IsHermitian) : (chebyshevInvApproxScaled K μ ℓ X).IsHermitian := by
  rw [chebyshevInvApproxScaled_def]
  have hX' : ((1 / (2 * ℓ)) • X).IsHermitian :=
    isHermitian_iff_isSymm.mpr (by simp [IsSymm, transpose_smul, hX.isSymm.eq])
  have hP := (isHermitian_chebyshevInvApprox K (μ / (2 * ℓ)) (1 / 2) hX').isSymm.eq
  rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, hP]

end MatrixApprox

/-! ### Matrix-Vector Product Evaluator via Three-Term Chebyshev Recurrence -/

section ChebyshevVecIter

variable {n R : Type*} [Fintype n]

/-- Vector sequence generated by the Chebyshev three-term recurrence applied to matrix `Z` and
vector `v`: $t_0 = v$, $t_1 = Z v$, $t_{k+2} = 2 (Z t_{k+1}) - t_k$. -/
def chebyshevVecIter [Ring R] (Z : Matrix n n R) (v : n → R) : ℕ → n → R
  | 0 => v
  | 1 => Z *ᵥ v
  | k + 2 => (2 : R) • (Z *ᵥ chebyshevVecIter Z v (k + 1)) - chebyshevVecIter Z v k

/-- Step `0` of `Matrix.chebyshevVecIter`. -/
@[simp, grind =]
theorem chebyshevVecIter_zero [Ring R] (Z : Matrix n n R) (v : n → R) :
    chebyshevVecIter Z v 0 = v := rfl

/-- Step `1` of `Matrix.chebyshevVecIter`. -/
@[simp, grind =]
theorem chebyshevVecIter_one [Ring R] (Z : Matrix n n R) (v : n → R) :
    chebyshevVecIter Z v 1 = Z *ᵥ v := rfl

/-- Recurrence step `k + 2` of `Matrix.chebyshevVecIter`. -/
@[simp, grind =]
theorem chebyshevVecIter_add_two [Ring R] (Z : Matrix n n R) (v : n → R) (k : ℕ) :
    chebyshevVecIter Z v (k + 2) =
      (2 : R) • (Z *ᵥ chebyshevVecIter Z v (k + 1)) - chebyshevVecIter Z v k := rfl

/-- Applying `Matrix.chebyshevVecIter` to the zero vector yields `0` at every step. -/
@[simp, grind =]
theorem chebyshevVecIter_zero_vec [Ring R] (Z : Matrix n n R) (k : ℕ) :
    chebyshevVecIter Z 0 k = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [ih0, ih1]

/-- Additivity of `Matrix.chebyshevVecIter` in the input vector. -/
theorem chebyshevVecIter_add [Ring R] (Z : Matrix n n R) (u v : n → R) (k : ℕ) :
    chebyshevVecIter Z (u + v) k = chebyshevVecIter Z u k + chebyshevVecIter Z v k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [mulVec_add]
  | more k ih0 ih1 =>
    simp only [chebyshevVecIter_add_two, ih0, ih1, mulVec_add, smul_add]
    abel

/-- Scalar homogeneity of `Matrix.chebyshevVecIter` over a commutative ring. -/
theorem chebyshevVecIter_smul [CommRing R] (Z : Matrix n n R) (c : R) (v : n → R) (k : ℕ) :
    chebyshevVecIter Z (c • v) k = c • chebyshevVecIter Z v k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [mulVec_smul]
  | more k ih0 ih1 =>
    simp only [chebyshevVecIter_add_two, ih0, ih1, mulVec_smul, smul_sub]
    rw [smul_comm (2 : R) c]

/-- Exact equivalence between the three-term vector recurrence `Matrix.chebyshevVecIter` and
evaluating $T_k(Z) v$. -/
theorem chebyshevVecIter_eq_aeval_mulVec [CommRing R] [DecidableEq n] (Z : Matrix n n R)
    (v : n → R) (k : ℕ) :
    chebyshevVecIter Z v k = Polynomial.aeval Z (Chebyshev.T R k) *ᵥ v := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hT := Chebyshev.T_add_two R (k : ℤ)
    have hcast2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [chebyshevVecIter_add_two, ih0, ih1, hcast2, hT, ← hcast1, map_sub, map_mul, map_mul,
      map_ofNat, aeval_X, sub_mulVec,
      show (2 : Matrix n n R) * Z = (2 : R) • Z by ext i j; simp [two_mul],
      ← smul_mulVec, mulVec_mulVec]

end ChebyshevVecIter

section MatVecEvaluator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix-vector product evaluator for `Matrix.chebyshevInvApprox` computed from the Chebyshev
three-term recurrence `Matrix.chebyshevVecIter` applied to $Z' = Z'(\mu', \ell', X)$. -/
noncomputable def chebyshevInvMulVec (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) (v : n → ℝ) :
    n → ℝ :=
  (chebyshevInvCoeff μ' ℓ' 0 / 2) • v +
    ∑ k ∈ Finset.Icc 1 K,
      chebyshevInvCoeff μ' ℓ' k • chebyshevVecIter (chebyshevAffineMat μ' ℓ' X) v k

/-- Definitional expansion of `Matrix.chebyshevInvMulVec`. -/
theorem chebyshevInvMulVec_def (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) (v : n → ℝ) :
    chebyshevInvMulVec K μ' ℓ' X v =
      (chebyshevInvCoeff μ' ℓ' 0 / 2) • v +
        ∑ k ∈ Finset.Icc 1 K,
          chebyshevInvCoeff μ' ℓ' k • chebyshevVecIter (chebyshevAffineMat μ' ℓ' X) v k := rfl

/-- Order-`0` evaluation of `Matrix.chebyshevInvMulVec`. -/
@[simp, grind =]
theorem chebyshevInvMulVec_zero (μ' ℓ' : ℝ) (X : Matrix n n ℝ) (v : n → ℝ) :
    chebyshevInvMulVec 0 μ' ℓ' X v = (chebyshevInvCoeff μ' ℓ' 0 / 2) • v := by
  simp [chebyshevInvMulVec_def]

/-- Incremental step formula for `Matrix.chebyshevInvMulVec`. -/
@[simp, grind =]
theorem chebyshevInvMulVec_succ (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) (v : n → ℝ) :
    chebyshevInvMulVec (K + 1) μ' ℓ' X v =
      chebyshevInvMulVec K μ' ℓ' X v +
        chebyshevInvCoeff μ' ℓ' (K + 1) •
          chebyshevVecIter (chebyshevAffineMat μ' ℓ' X) v (K + 1) := by
  rw [chebyshevInvMulVec_def, chebyshevInvMulVec_def, Finset.sum_Icc_succ_top (by omega),
    add_assoc]

/-- Action of `Matrix.chebyshevInvMulVec` on the zero vector. -/
@[simp, grind =]
theorem chebyshevInvMulVec_zero_vec (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) :
    chebyshevInvMulVec K μ' ℓ' X 0 = 0 := by
  simp [chebyshevInvMulVec_def]

/-- Exact equivalence between the three-term recurrence evaluator `Matrix.chebyshevInvMulVec`
and matrix-vector multiplication by `Matrix.chebyshevInvApprox`. -/
theorem chebyshevInvMulVec_eq_mulVec (K : ℕ) (μ' ℓ' : ℝ) (X : Matrix n n ℝ) (v : n → ℝ) :
    chebyshevInvMulVec K μ' ℓ' X v = chebyshevInvApprox K μ' ℓ' X *ᵥ v := by
  rw [chebyshevInvMulVec_def, chebyshevInvApprox_def, add_mulVec, smul_mulVec, one_mulVec,
    sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mulVec, chebyshevVecIter_eq_aeval_mulVec]

/-- Rescaled matrix-vector product evaluator for `Matrix.chebyshevInvApproxScaled`. -/
noncomputable def chebyshevInvMulVecScaled (K : ℕ) (μ ℓ : ℝ) (X : Matrix n n ℝ) (v : n → ℝ) :
    n → ℝ :=
  (1 / (2 * ℓ)) • chebyshevInvMulVec K (μ / (2 * ℓ)) (1 / 2) ((1 / (2 * ℓ)) • X) v

/-- Definitional expansion of `Matrix.chebyshevInvMulVecScaled`. -/
theorem chebyshevInvMulVecScaled_def (K : ℕ) (μ ℓ : ℝ) (X : Matrix n n ℝ) (v : n → ℝ) :
    chebyshevInvMulVecScaled K μ ℓ X v =
      (1 / (2 * ℓ)) • chebyshevInvMulVec K (μ / (2 * ℓ)) (1 / 2) ((1 / (2 * ℓ)) • X) v := rfl

/-- Scaling invariance of `Matrix.chebyshevInvMulVecScaled` for $\ell > 0$. -/
theorem chebyshevInvMulVecScaled_eq_chebyshevInvMulVec (K : ℕ) (μ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (X : Matrix n n ℝ) (v : n → ℝ) :
    chebyshevInvMulVecScaled K μ ℓ X v = chebyshevInvMulVec K μ ℓ X v := by
  rw [chebyshevInvMulVecScaled_def, chebyshevInvMulVec_eq_mulVec, chebyshevInvMulVec_eq_mulVec,
    ← smul_mulVec, ← chebyshevInvApproxScaled_def,
    chebyshevInvApproxScaled_eq_chebyshevInvApprox K μ hℓ X]

/-- Exact equivalence between `Matrix.chebyshevInvMulVecScaled` and matrix-vector multiplication
by `Matrix.chebyshevInvApproxScaled`. -/
theorem chebyshevInvMulVecScaled_eq_mulVec (K : ℕ) (μ ℓ : ℝ) (X : Matrix n n ℝ) (v : n → ℝ) :
    chebyshevInvMulVecScaled K μ ℓ X v = chebyshevInvApproxScaled K μ ℓ X *ᵥ v := by
  rw [chebyshevInvMulVecScaled_def, chebyshevInvMulVec_eq_mulVec, ← smul_mulVec,
    ← chebyshevInvApproxScaled_def]

end MatVecEvaluator

/-! ### Loewner-Order Spectral Bridges and Axelsson Matrix Spectral-Norm Bounds -/

section SpectralBounds

section LoewnerBridges

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Lower Loewner-order characterization for a real symmetric matrix:
$\mu' I \preceq X$ if and only if every eigenvalue satisfies $\mu' \le \lambda_i(X)$. -/
theorem IsHermitian.smul_one_le_iff_le_eigenvalues {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (μ' : ℝ) :
    μ' • (1 : Matrix n n ℝ) ≤ X ↔ ∀ i : n, μ' ≤ hX.eigenvalues i := by
  rw [← Algebra.algebraMap_eq_smul_one,
    algebraMap_le_iff_le_spectrum (R := ℝ) (ha := hX.isSelfAdjoint),
    hX.spectrum_real_eq_range_eigenvalues]
  exact ⟨fun h i ↦ h _ ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- Upper Loewner-order characterization for a real symmetric matrix:
$X \preceq \ell' I$ if and only if every eigenvalue satisfies $\lambda_i(X) \le \ell'$. -/
theorem IsHermitian.le_smul_one_iff_eigenvalues_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (ℓ' : ℝ) :
    X ≤ ℓ' • (1 : Matrix n n ℝ) ↔ ∀ i : n, hX.eigenvalues i ≤ ℓ' := by
  rw [← Algebra.algebraMap_eq_smul_one,
    le_algebraMap_iff_spectrum_le (R := ℝ) (ha := hX.isSelfAdjoint),
    hX.spectrum_real_eq_range_eigenvalues]
  exact ⟨fun h i ↦ h _ ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- Two-sided Loewner-order characterization $\mu' I \preceq X \preceq \ell' I$ in terms of
eigenvalue inclusion in $[\mu', \ell']$. -/
theorem IsHermitian.eigenvalues_mem_Icc_iff {X : Matrix n n ℝ} (hX : X.IsHermitian) (μ' ℓ' : ℝ) :
    (∀ i : n, hX.eigenvalues i ∈ Set.Icc μ' ℓ') ↔
      μ' • (1 : Matrix n n ℝ) ≤ X ∧ X ≤ ℓ' • (1 : Matrix n n ℝ) := by
  rw [hX.smul_one_le_iff_le_eigenvalues, hX.le_smul_one_iff_eigenvalues_le]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩

/-- Exact spectral-norm formula for the error between $X^{-1}$ and a real matrix polynomial $P(X)$
when $X$ is real symmetric and all eigenvalues of $X$ are nonzero. -/
theorem l2_opNorm_inv_sub_aeval_eq_norm_eigenvalues {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (hne : ∀ i : n, hX.eigenvalues i ≠ 0) (P : ℝ[X]) :
    ‖X⁻¹ - Polynomial.aeval X P‖ =
      ‖fun i : n ↦ (hX.eigenvalues i)⁻¹ - P.eval (hX.eigenvalues i)‖ := by
  let U := hX.eigenvectorUnitary
  have hU_inv : (U : Matrix n n ℝ)⁻¹ = ((star U : unitaryGroup n ℝ) : Matrix n n ℝ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have hU_star_mul : ((star U : unitaryGroup n ℝ) : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hspec : X = (U : Matrix n n ℝ) * diagonal hX.eigenvalues * (U : Matrix n n ℝ)⁻¹ := by
    rw [hU_inv]
    exact hX.spectral_theorem.trans rfl
  have hX_inv : X⁻¹ = (U : Matrix n n ℝ) * diagonal (fun i ↦ (hX.eigenvalues i)⁻¹) *
      (U : Matrix n n ℝ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    have hmul : X * ((U : Matrix n n ℝ) * diagonal (fun i ↦ (hX.eigenvalues i)⁻¹) *
        (U : Matrix n n ℝ)⁻¹) =
        (U : Matrix n n ℝ) * (diagonal hX.eigenvalues *
          ((U : Matrix n n ℝ)⁻¹ * (U : Matrix n n ℝ)) *
          diagonal (fun i ↦ (hX.eigenvalues i)⁻¹)) * (U : Matrix n n ℝ)⁻¹ := by
      conv_lhs => enter [1]; rw [hspec]
      simp only [Matrix.mul_assoc]
    have hdiag : diagonal hX.eigenvalues * diagonal (fun i ↦ (hX.eigenvalues i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      exact mul_inv_cancel₀ (hne i)
    rw [hmul, hU_inv, hU_star_mul, Matrix.mul_one, hdiag, Matrix.mul_one,
      Unitary.coe_mul_star_self U]
  have hP : Polynomial.aeval X P = (U : Matrix n n ℝ) *
      diagonal (fun i ↦ P.eval (hX.eigenvalues i)) * (U : Matrix n n ℝ)⁻¹ :=
    aeval_conj_diagonal Unitary.isUnit_coe hX.eigenvalues hspec P
  have hdiff : X⁻¹ - Polynomial.aeval X P =
      (U : Matrix n n ℝ) *
        diagonal (fun i ↦ (hX.eigenvalues i)⁻¹ - P.eval (hX.eigenvalues i)) *
        ((star U : unitaryGroup n ℝ) : Matrix n n ℝ) := by
    rw [hX_inv, hP, ← hU_inv]
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul, diagonal_sub]
  rw [hdiff, CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
    l2_opNorm_diagonal]

end LoewnerBridges

section NonemptyBridges

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Lower Loewner-order characterization in terms of `Matrix.IsHermitian.minEigenvalue`:
$\mu' I \preceq X \iff \mu' \le \lambda_{\min}(X)$. -/
theorem IsHermitian.smul_one_le_iff_le_minEigenvalue {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (μ' : ℝ) :
    μ' • (1 : Matrix n n ℝ) ≤ X ↔ μ' ≤ hX.minEigenvalue := by
  rw [hX.smul_one_le_iff_le_eigenvalues]
  refine ⟨fun h ↦ ?_, fun h i ↦ h.trans (hX.minEigenvalue_le_eigenvalues i)⟩
  obtain ⟨i, hi⟩ := hX.isLeast_range_eigenvalues_minEigenvalue.1
  exact hi ▸ h i

/-- Upper Loewner-order characterization in terms of `Matrix.IsHermitian.maxEigenvalue`:
$X \preceq \ell' I \iff \lambda_{\max}(X) \le \ell'$. -/
theorem IsHermitian.le_smul_one_iff_maxEigenvalue_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (ℓ' : ℝ) :
    X ≤ ℓ' • (1 : Matrix n n ℝ) ↔ hX.maxEigenvalue ≤ ℓ' := by
  rw [hX.le_smul_one_iff_eigenvalues_le]
  refine ⟨fun h ↦ ?_, fun h i ↦ (hX.eigenvalues_le_maxEigenvalue i).trans h⟩
  obtain ⟨i, hi⟩ := hX.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact hi ▸ h i

/-- Baseline inverse spectral-norm bound $\lVert X^{-1} \rVert \le \mu'^{-1}$ from
$\mu' I \preceq X$ ($\mu' > 0$) via `Matrix.PosDef.l2_opNorm_inv_eq_inv_minEigenvalue`. -/
theorem IsHermitian.l2_opNorm_inv_le_of_smul_one_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    {μ' : ℝ} (hμ : 0 < μ') (hlo : μ' • (1 : Matrix n n ℝ) ≤ X) :
    ‖X⁻¹‖ ≤ μ'⁻¹ := by
  have hmin : μ' ≤ hX.minEigenvalue := (hX.smul_one_le_iff_le_minEigenvalue μ').mp hlo
  have hpd : X.PosDef := hX.posDef_iff_minEigenvalue_pos.mpr (hμ.trans_le hmin)
  rw [hpd.l2_opNorm_inv_eq_inv_minEigenvalue]
  exact inv_anti₀ hμ hmin

end NonemptyBridges

section MatrixAxelsson

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma axelsson_rhs_nonneg {μ' ℓ' : ℝ} (hμ : 0 < μ') (hμℓ : μ' ≤ ℓ') (K : ℕ) :
    0 ≤ ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) *
      (1 - 2 / (Real.sqrt (ℓ' / μ') + 1)) ^ K := by
  have hℓ : 0 < ℓ' := hμ.trans_le hμℓ
  have h1 : 1 ≤ Real.sqrt (ℓ' / μ') := by
    rw [Real.le_sqrt (by norm_num) (div_pos hℓ hμ).le, one_pow, le_div_iff₀ hμ, one_mul]
    exact hμℓ
  rw [one_sub_two_div_sqrt_add_one hμ hμℓ]
  have hq : 0 ≤ (Real.sqrt (ℓ' / μ') - 1) / (Real.sqrt (ℓ' / μ') + 1) :=
    div_nonneg (sub_nonneg.mpr h1) (by positivity)
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr h1) (by positivity)) (pow_nonneg hq K)

/-- **Axelsson's matrix Chebyshev inverse error bound (eigenvalue form)**: if $X$ is real symmetric
with all eigenvalues in $[\mu', \ell']$ ($0 < \mu' \le \ell'$), then
$$\lVert X^{-1} - P_K(\mu', \ell', X) \rVert \le
  \frac{\sqrt{\ell'/\mu'} - 1}{\sqrt{\ell' \mu'}}
  \left(1 - \frac{2}{\sqrt{\ell'/\mu'} + 1}\right)^K.$$ -/
theorem l2_opNorm_inv_sub_chebyshevInvApprox_le_of_eigenvalues {X : Matrix n n ℝ}
    (hX : X.IsHermitian) {μ' ℓ' : ℝ} (hμ : 0 < μ') (hμℓ : μ' ≤ ℓ')
    (heig : ∀ i : n, hX.eigenvalues i ∈ Set.Icc μ' ℓ') (K : ℕ) :
    ‖X⁻¹ - chebyshevInvApprox K μ' ℓ' X‖ ≤
      ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) *
        (1 - 2 / (Real.sqrt (ℓ' / μ') + 1)) ^ K := by
  have hne : ∀ i : n, hX.eigenvalues i ≠ 0 := fun i ↦ (hμ.trans_le (heig i).1).ne'
  rw [chebyshevInvApprox_eq_aeval, l2_opNorm_inv_sub_aeval_eq_norm_eigenvalues hX hne]
  refine (pi_norm_le_iff_of_nonneg (axelsson_rhs_nonneg hμ hμℓ K)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_inv_sub_chebyshevInvPoly_eval_le hμ hμℓ (heig i) K

/-- **Axelsson's matrix Chebyshev inverse error bound (Loewner-order form)**: if $X$ is real
symmetric and $\mu' I \preceq X \preceq \ell' I$ ($0 < \mu' \le \ell'$), then
$$\lVert X^{-1} - P_K(\mu', \ell', X) \rVert \le
  \frac{\sqrt{\ell'/\mu'} - 1}{\sqrt{\ell' \mu'}}
  \left(1 - \frac{2}{\sqrt{\ell'/\mu'} + 1}\right)^K.$$ -/
theorem l2_opNorm_inv_sub_chebyshevInvApprox_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    {μ' ℓ' : ℝ} (hμ : 0 < μ') (hμℓ : μ' ≤ ℓ')
    (hlo : μ' • (1 : Matrix n n ℝ) ≤ X) (hhi : X ≤ ℓ' • (1 : Matrix n n ℝ)) (K : ℕ) :
    ‖X⁻¹ - chebyshevInvApprox K μ' ℓ' X‖ ≤
      ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) *
        (1 - 2 / (Real.sqrt (ℓ' / μ') + 1)) ^ K :=
  l2_opNorm_inv_sub_chebyshevInvApprox_le_of_eigenvalues hX hμ hμℓ
    ((hX.eigenvalues_mem_Icc_iff μ' ℓ').mpr ⟨hlo, hhi⟩) K

/-- **Axelsson's matrix Chebyshev inverse error bound (extreme-eigenvalue form)** on a nonempty
index type: if $\mu' \le \lambda_{\min}(X)$ and $\lambda_{\max}(X) \le \ell'$, then the same
geometric spectral-norm bound holds. -/
theorem l2_opNorm_inv_sub_chebyshevInvApprox_le_of_extremeEigenvalues [Nonempty n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) {μ' ℓ' : ℝ} (hμ : 0 < μ') (hμℓ : μ' ≤ ℓ')
    (hmin : μ' ≤ hX.minEigenvalue) (hmax : hX.maxEigenvalue ≤ ℓ') (K : ℕ) :
    ‖X⁻¹ - chebyshevInvApprox K μ' ℓ' X‖ ≤
      ((Real.sqrt (ℓ' / μ') - 1) / Real.sqrt (ℓ' * μ')) *
        (1 - 2 / (Real.sqrt (ℓ' / μ') + 1)) ^ K :=
  l2_opNorm_inv_sub_chebyshevInvApprox_le hX hμ hμℓ
    ((hX.smul_one_le_iff_le_minEigenvalue μ').mpr hmin)
    ((hX.le_smul_one_iff_maxEigenvalue_le ℓ').mpr hmax) K

/-- **Scaled Axelsson Chebyshev inverse error bound**: if $X$ is real symmetric and
$\mu I \preceq X \preceq \ell I$ ($0 < \mu \le \ell$) with $\kappa = \ell / \mu$, then
$$\lVert X^{-1} - \widetilde{P}_K(\mu, \ell, X) \rVert \le
  \frac{\sqrt{\kappa} - 1}{\sqrt{\ell \mu}}
  \left(1 - \frac{2}{\sqrt{\kappa} + 1}\right)^K.$$ -/
theorem l2_opNorm_inv_sub_chebyshevInvApproxScaled_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ ≤ ℓ)
    (hlo : μ • (1 : Matrix n n ℝ) ≤ X) (hhi : X ≤ ℓ • (1 : Matrix n n ℝ)) (K : ℕ) :
    ‖X⁻¹ - chebyshevInvApproxScaled K μ ℓ X‖ ≤
      ((Real.sqrt (ℓ / μ) - 1) / Real.sqrt (ℓ * μ)) *
        (1 - 2 / (Real.sqrt (ℓ / μ) + 1)) ^ K := by
  rw [chebyshevInvApproxScaled_eq_chebyshevInvApprox K μ (hμ.trans_le hμℓ) X]
  exact l2_opNorm_inv_sub_chebyshevInvApprox_le hX hμ hμℓ hlo hhi K

/-- Condition-number form of the scaled Axelsson Chebyshev inverse error bound
($\kappa = \ell / \mu$):
$$\lVert X^{-1} - \widetilde{P}_K(\mu, \ell, X) \rVert \le
  \frac{\kappa - \sqrt{\kappa}}{\ell}
  \left(1 - \frac{2}{\sqrt{\kappa} + 1}\right)^K.$$ -/
theorem l2_opNorm_inv_sub_chebyshevInvApproxScaled_le_div {X : Matrix n n ℝ} (hX : X.IsHermitian)
    {μ ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ ≤ ℓ)
    (hlo : μ • (1 : Matrix n n ℝ) ≤ X) (hhi : X ≤ ℓ • (1 : Matrix n n ℝ)) (K : ℕ) :
    ‖X⁻¹ - chebyshevInvApproxScaled K μ ℓ X‖ ≤
      ((ℓ / μ - Real.sqrt (ℓ / μ)) / ℓ) * (1 - 2 / (Real.sqrt (ℓ / μ) + 1)) ^ K := by
  have hℓ : 0 < ℓ := hμ.trans_le hμℓ
  have hprod_pos : 0 < Real.sqrt (ℓ * μ) := Real.sqrt_pos.mpr (mul_pos hℓ hμ)
  have hκ_pos : 0 < Real.sqrt (ℓ / μ) := Real.sqrt_pos.mpr (div_pos hℓ hμ)
  have hmul : Real.sqrt (ℓ * μ) * Real.sqrt (ℓ / μ) = ℓ := by
    rw [← Real.sqrt_mul (mul_pos hℓ hμ).le,
      show ℓ * μ * (ℓ / μ) = ℓ ^ 2 by field_simp [hμ.ne'], Real.sqrt_sq hℓ.le]
  have hsq : Real.sqrt (ℓ / μ) ^ 2 = ℓ / μ := Real.sq_sqrt (div_pos hℓ hμ).le
  have hcoef : (Real.sqrt (ℓ / μ) - 1) / Real.sqrt (ℓ * μ) =
      (ℓ / μ - Real.sqrt (ℓ / μ)) / ℓ := by
    calc (Real.sqrt (ℓ / μ) - 1) / Real.sqrt (ℓ * μ)
        = ((Real.sqrt (ℓ / μ) - 1) * Real.sqrt (ℓ / μ)) /
            (Real.sqrt (ℓ * μ) * Real.sqrt (ℓ / μ)) := by
          rw [mul_div_mul_right _ _ hκ_pos.ne']
      _ = (ℓ / μ - Real.sqrt (ℓ / μ)) / ℓ := by
          rw [hmul, sub_mul, one_mul, ← pow_two, hsq]
  rw [← hcoef]
  exact l2_opNorm_inv_sub_chebyshevInvApproxScaled_le hX hμ hμℓ hlo hhi K

end MatrixAxelsson

end SpectralBounds

/-! ### Non-Vacuity and Sharpness `2 × 2` Witnesses -/

section Witnesses

private lemma l2_opNorm_diagonal_fin_two (a b : ℝ) :
    ‖diagonal ![a, b]‖ = max |a| |b| := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ by
      fin_cases i <;> simp [Real.norm_eq_abs])
    (max_le
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a, b]) 0)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a, b]) 1))

private lemma diagonal_fin_two_inv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [ha, hb]

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_nine : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_quarter : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma chebyshevInvCoeff_one_four_vals :
    chebyshevInvCoeff 1 4 0 = 1 ∧
    chebyshevInvCoeff 1 4 1 = -1 / 3 ∧
    chebyshevInvCoeff 1 4 2 = 1 / 9 := by
  have hc0 : chebyshevInvCoeff 1 4 0 = 1 := by
    rw [chebyshevInvCoeff_zero, mul_one, sqrt_four]; norm_num
  have hc1 : chebyshevInvCoeff 1 4 1 = -1 / 3 := by
    rw [chebyshevInvCoeff_succ, hc0, one_div, ← one_div, sqrt_quarter]; norm_num
  have hc2 : chebyshevInvCoeff 1 4 2 = 1 / 9 := by
    rw [chebyshevInvCoeff_succ, hc1, one_div, ← one_div, sqrt_quarter]; norm_num
  exact ⟨hc0, hc1, hc2⟩

private lemma chebyshevInvApprox_diag_one_four_vals :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    chebyshevInvApprox 0 1 4 A = diagonal ![1 / 2, 1 / 2] ∧
    chebyshevInvApprox 1 1 4 A = diagonal ![5 / 6, 1 / 6] ∧
    chebyshevInvApprox 2 1 4 A = diagonal ![17 / 18, 5 / 18] := by
  dsimp only
  obtain ⟨hc0, hc1, hc2⟩ := chebyshevInvCoeff_one_four_vals
  have hZ : chebyshevAffineMat 1 4 (diagonal ![(1 : ℝ), 4]) = diagonal ![-1, 1] := by
    rw [chebyshevAffineMat_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num
  have hT1 : Polynomial.aeval (diagonal ![(-1 : ℝ), 1]) (Chebyshev.T ℝ 1) =
      diagonal ![-1, 1] := by simp
  have hT2 : Polynomial.aeval (diagonal ![(-1 : ℝ), 1]) (Chebyshev.T ℝ 2) =
      diagonal ![1, 1] := by
    have hZsq : (diagonal ![(-1 : ℝ), 1]) ^ 2 = 1 := by
      rw [diagonal_pow, ← diagonal_one]
      congr 1; ext i; fin_cases i <;> norm_num
    rw [Chebyshev.T_two, map_sub, map_mul, map_ofNat, map_one, map_pow, aeval_X, hZsq, mul_one,
      show (2 : Matrix (Fin 2) (Fin 2) ℝ) = 1 + 1 by norm_num, add_sub_cancel_right,
      ← diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  have h0 : chebyshevInvApprox 0 1 4 (diagonal ![(1 : ℝ), 4]) = diagonal ![1 / 2, 1 / 2] := by
    rw [chebyshevInvApprox_zero, hc0, ← diagonal_one, ← diagonal_smul]
    congr 1; ext i; fin_cases i <;> norm_num
  have h1 : chebyshevInvApprox 1 1 4 (diagonal ![(1 : ℝ), 4]) = diagonal ![5 / 6, 1 / 6] := by
    rw [chebyshevInvApprox_succ, h0, hZ, show ((0 : ℕ) : ℤ) + 1 = 1 by rfl, hT1, hc1,
      ← diagonal_smul, diagonal_add]
    congr 1; ext i; fin_cases i <;> norm_num
  have h2 : chebyshevInvApprox 2 1 4 (diagonal ![(1 : ℝ), 4]) = diagonal ![17 / 18, 5 / 18] := by
    rw [chebyshevInvApprox_succ, h1, hZ, show ((1 : ℕ) : ℤ) + 1 = 2 by rfl, hT2, hc2,
      ← diagonal_smul, diagonal_add]
    congr 1; ext i; fin_cases i <;> norm_num
  exact ⟨h0, h1, h2⟩

/-- **Equality-attaining `Fin 2` diagonal witness** on $X = \mathrm{diag}(1, 4)$ ($[\mu', \ell'] =
[1, 4]$, $\kappa = 4$): verifies $I \preceq X \preceq 4 I$, exact errors $1/2, 1/6, 1/18$ attaining
equality in Axelsson's bound at $K = 0, 1, 2$, equivalence of `chebyshevInvApproxScaled`, and the
three-term recurrence evaluator `chebyshevInvMulVec` on $(1, 1)^{\top}$. -/
theorem chebyshevInvApprox_fin_two_diag_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    A.IsHermitian ∧ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A ∧
      A ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ‖A⁻¹ - chebyshevInvApprox 0 1 4 A‖ = 1 / 2 ∧
      ‖A⁻¹ - chebyshevInvApprox 1 1 4 A‖ = 1 / 6 ∧
      ‖A⁻¹ - chebyshevInvApprox 2 1 4 A‖ = 1 / 18 ∧
      1 / 18 = ((Real.sqrt (4 / 1) - 1) / Real.sqrt (4 * 1)) *
        (1 - 2 / (Real.sqrt (4 / 1) + 1)) ^ 2 ∧
      chebyshevInvApproxScaled 2 1 4 A = chebyshevInvApprox 2 1 4 A ∧
      chebyshevInvMulVec 2 1 4 A ![1, 1] = ![17 / 18, 5 / 18] := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 4]
  have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr (diagonal_transpose _)
  have hlo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [A]
  have hhi : A ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [A]
  have hA_inv : A⁻¹ = diagonal ![1, 1 / 4] := by
    rw [show A = diagonal ![1, 4] from rfl,
      diagonal_fin_two_inv (1 : ℝ) 4 (by norm_num) (by norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  obtain ⟨h0, h1, h2⟩ := chebyshevInvApprox_diag_one_four_vals
  have he0 : ‖A⁻¹ - chebyshevInvApprox 0 1 4 A‖ = 1 / 2 := by
    rw [hA_inv, show chebyshevInvApprox 0 1 4 A = diagonal ![1 / 2, 1 / 2] from h0, diagonal_sub,
      show (fun i ↦ (![(1 : ℝ), 1 / 4] i - ![1 / 2, 1 / 2] i)) = ![1 / 2, -(1 / 4)] by
        ext i; fin_cases i <;> norm_num,
      l2_opNorm_diagonal_fin_two]
    norm_num
  have he1 : ‖A⁻¹ - chebyshevInvApprox 1 1 4 A‖ = 1 / 6 := by
    rw [hA_inv, show chebyshevInvApprox 1 1 4 A = diagonal ![5 / 6, 1 / 6] from h1, diagonal_sub,
      show (fun i ↦ (![(1 : ℝ), 1 / 4] i - ![5 / 6, 1 / 6] i)) = ![1 / 6, 1 / 12] by
        ext i; fin_cases i <;> norm_num,
      l2_opNorm_diagonal_fin_two]
    norm_num
  have he2 : ‖A⁻¹ - chebyshevInvApprox 2 1 4 A‖ = 1 / 18 := by
    rw [hA_inv, show chebyshevInvApprox 2 1 4 A = diagonal ![17 / 18, 5 / 18] from h2, diagonal_sub,
      show (fun i ↦ (![(1 : ℝ), 1 / 4] i - ![17 / 18, 5 / 18] i)) = ![1 / 18, -(1 / 36)] by
        ext i; fin_cases i <;> norm_num,
      l2_opNorm_diagonal_fin_two]
    norm_num
  have hbound2 : (1 / 18 : ℝ) = ((Real.sqrt (4 / 1) - 1) / Real.sqrt (4 * 1)) *
      (1 - 2 / (Real.sqrt (4 / 1) + 1)) ^ 2 := by
    rw [div_one, mul_one, sqrt_four]
    norm_num
  have hmv : chebyshevInvMulVec 2 1 4 A ![1, 1] = ![17 / 18, 5 / 18] := by
    rw [chebyshevInvMulVec_eq_mulVec,
      show chebyshevInvApprox 2 1 4 A = diagonal ![17 / 18, 5 / 18] from h2]
    ext i
    rw [mulVec_diagonal]
    fin_cases i <;> norm_num
  exact ⟨hA, hlo, hhi, he0, he1, he2, hbound2,
    chebyshevInvApproxScaled_eq_chebyshevInvApprox 2 1 (by norm_num) A, hmv⟩

/-- **Non-diagonal `Fin 2` symmetric witness** on
$X = \begin{pmatrix} 5/2 & 3/2 \\ 3/2 & 5/2 \end{pmatrix}$ with eigenvalues $\{1, 4\}$:
verifies $I \preceq X \preceq 4 I$, $\lVert X^{-1} \rVert = 1$, and
$\lVert X^{-1} - P_1(1, 4, X) \rVert = 1/6$ attaining Axelsson's bound. -/
theorem chebyshevInvApprox_fin_two_nondiag_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5 / 2, 3 / 2], ![3 / 2, 5 / 2]]
    ∃ hA : A.IsHermitian,
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A ∧
      A ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      hA.minEigenvalue = 1 ∧ hA.maxEigenvalue = 4 ∧ ‖A⁻¹‖ = 1 ∧
      ‖A⁻¹ - chebyshevInvApprox 1 1 4 A‖ = 1 / 6 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(5 / 2 : ℝ), 3 / 2], ![3 / 2, 5 / 2]]
  have hAsym : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hAsym
  have htr : A.trace = 5 := by
    simp only [A, trace_fin_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdet : A.det = 4 := by
    simp only [A, det_fin_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hmin : hA.minEigenvalue = 1 := by
    rw [minEigenvalue_fin_two_of_isSymm hAsym, htr, hdet,
      show (5 : ℝ) ^ 2 - 4 * 4 = 9 by norm_num, sqrt_nine]
    norm_num
  have hmax : hA.maxEigenvalue = 4 := by
    rw [maxEigenvalue_fin_two_of_isSymm hAsym, htr, hdet,
      show (5 : ℝ) ^ 2 - 4 * 4 = 9 by norm_num, sqrt_nine]
    norm_num
  have hlo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A :=
    (hA.smul_one_le_iff_le_minEigenvalue 1).mpr hmin.ge
  have hhi : A ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (hA.le_smul_one_iff_maxEigenvalue_le 4).mpr hmax.le
  have hpd : A.PosDef := hA.posDef_iff_minEigenvalue_pos.mpr (by linarith)
  have hnorm_inv : ‖A⁻¹‖ = 1 := by
    rw [hpd.l2_opNorm_inv_eq_inv_minEigenvalue, hmin, inv_one]
  have hA_inv : A⁻¹ = Matrix.of ![![5 / 8, -(3 / 8)], ![-(3 / 8), 5 / 8]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
  have hZ : chebyshevAffineMat 1 4 A = Matrix.of ![![0, 1], ![1, 0]] := by
    rw [chebyshevAffineMat_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  obtain ⟨hc0, hc1, _⟩ := chebyshevInvCoeff_one_four_vals
  have hP1 : chebyshevInvApprox 1 1 4 A =
      Matrix.of ![![1 / 2, -(1 / 3)], ![-(1 / 3), 1 / 2]] := by
    rw [chebyshevInvApprox_succ, chebyshevInvApprox_zero, hZ, hc0, hc1,
      show ((0 : ℕ) : ℤ) + 1 = 1 by rfl, Chebyshev.T_one, aeval_X]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let E : Matrix (Fin 2) (Fin 2) ℝ := A⁻¹ - chebyshevInvApprox 1 1 4 A
  have hE_mat : E = Matrix.of ![![1 / 8, -(1 / 24)], ![-(1 / 24), 1 / 8]] := by
    simp only [E, hA_inv, hP1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [of_apply] <;> norm_num
  have hEsym : E.IsSymm := by
    rw [hE_mat]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hE : E.IsHermitian := isHermitian_iff_isSymm.mpr hEsym
  have hEtr : E.trace = 1 / 4 := by
    simp only [hE_mat, trace_fin_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hEdet : E.det = 1 / 72 := by
    simp only [hE_mat, det_fin_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hEmin : hE.minEigenvalue = 1 / 12 := by
    rw [minEigenvalue_fin_two_of_isSymm hEsym, hEtr, hEdet,
      show (1 / 4 : ℝ) ^ 2 - 4 * (1 / 72) = (1 / 12) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hEmax : hE.maxEigenvalue = 1 / 6 := by
    rw [maxEigenvalue_fin_two_of_isSymm hEsym, hEtr, hEdet,
      show (1 / 4 : ℝ) ^ 2 - 4 * (1 / 72) = (1 / 12) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hEnorm : ‖E‖ = 1 / 6 := by
    rw [hE.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, hEmin, hEmax]
    norm_num
  exact ⟨hA, hlo, hhi, hmin, hmax, hnorm_inv, hEnorm⟩

/-- **Hypothesis-sharpness counterexamples** for `μ' • 1 ≤ X` and `X ≤ ℓ' • 1` at
`(K, μ', ℓ') = (1, 1, 4)` (Axelsson bound $1/6$):
1. `X₁ = diagonal ![1/2, 4]` satisfies `X₁.PosDef` and `X₁ ≤ 4 • 1`, violates `1 • 1 ≤ X₁`, and
   has `‖X₁⁻¹ - chebyshevInvApprox 1 1 4 X₁‖ = 19 / 18 > 1 / 6`.
2. `X₂ = diagonal ![1, 10]` satisfies `X₂.PosDef` and `1 • 1 ≤ X₂`, violates `X₂ ≤ 4 • 1`, and
   has `‖X₂⁻¹ - chebyshevInvApprox 1 1 4 X₂‖ = 19 / 15 > 1 / 6`. -/
theorem chebyshevInvApprox_fin_two_sharpness_witness :
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 4]
    let X₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 10]
    (X₁.PosDef ∧ X₁ ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ X₁ ∧
      ‖X₁⁻¹ - chebyshevInvApprox 1 1 4 X₁‖ = 19 / 18 ∧
      (1 / 6 : ℝ) < ‖X₁⁻¹ - chebyshevInvApprox 1 1 4 X₁‖) ∧
    (X₂.PosDef ∧ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ X₂ ∧
      ¬ X₂ ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ‖X₂⁻¹ - chebyshevInvApprox 1 1 4 X₂‖ = 19 / 15 ∧
      (1 / 6 : ℝ) < ‖X₂⁻¹ - chebyshevInvApprox 1 1 4 X₂‖) := by
  dsimp only
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 / 2 : ℝ), 4]
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 10]
  obtain ⟨hc0, hc1, _⟩ := chebyshevInvCoeff_one_four_vals
  have hP1 : ∀ a b : ℝ, chebyshevInvApprox 1 1 4 (diagonal ![a, b]) =
      diagonal ![1 / 2 - (1 / 3) * ((2 * a - 5) / 3), 1 / 2 - (1 / 3) * ((2 * b - 5) / 3)] := by
    intro a b
    rw [chebyshevInvApprox_succ, chebyshevInvApprox_zero, chebyshevAffineMat_diagonal,
      show ((0 : ℕ) : ℤ) + 1 = 1 by rfl, Chebyshev.T_one, aeval_X, hc0, hc1, ← diagonal_one,
      ← diagonal_smul, ← diagonal_smul, diagonal_add]
    congr 1; ext i; fin_cases i <;> simp <;> ring
  have hX1_pd : X₁.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [X₁]
  have hX1_hi : X₁ ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [X₁]
  have hX1_nlo : ¬ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ X₁ := by
    intro hle
    rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub,
      posSemidef_diagonal_iff] at hle
    have h0 := hle 0
    norm_num [X₁] at h0
  have hX1_err : ‖X₁⁻¹ - chebyshevInvApprox 1 1 4 X₁‖ = 19 / 18 := by
    rw [show X₁ = diagonal ![1 / 2, 4] from rfl,
      diagonal_fin_two_inv (1 / 2 : ℝ) 4 (by norm_num) (by norm_num), hP1, diagonal_sub,
      show (fun i ↦ (![(1 / 2 : ℝ)⁻¹, 4⁻¹] i -
        ![1 / 2 - 1 / 3 * ((2 * (1 / 2) - 5) / 3), 1 / 2 - 1 / 3 * ((2 * 4 - 5) / 3)] i)) =
        ![19 / 18, 1 / 12] by ext i; fin_cases i <;> norm_num,
      l2_opNorm_diagonal_fin_two]
    norm_num
  have hX2_pd : X₂.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [X₂]
  have hX2_lo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ X₂ := by
    rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [X₂]
  have hX2_nhi : ¬ X₂ ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro hle
    rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub,
      posSemidef_diagonal_iff] at hle
    have h1 := hle 1
    norm_num [X₂] at h1
  have hX2_err : ‖X₂⁻¹ - chebyshevInvApprox 1 1 4 X₂‖ = 19 / 15 := by
    rw [show X₂ = diagonal ![1, 10] from rfl,
      diagonal_fin_two_inv (1 : ℝ) 10 (by norm_num) (by norm_num), hP1, diagonal_sub,
      show (fun i ↦ (![(1 : ℝ)⁻¹, 10⁻¹] i -
        ![1 / 2 - 1 / 3 * ((2 * 1 - 5) / 3), 1 / 2 - 1 / 3 * ((2 * 10 - 5) / 3)] i)) =
        ![1 / 6, 19 / 15] by ext i; fin_cases i <;> norm_num,
      l2_opNorm_diagonal_fin_two]
    norm_num
  exact ⟨⟨hX1_pd, hX1_hi, hX1_nlo, hX1_err, by rw [hX1_err]; norm_num⟩,
    ⟨hX2_pd, hX2_lo, hX2_nhi, hX2_err, by rw [hX2_err]; norm_num⟩⟩

end Witnesses

end Matrix
