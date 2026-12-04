/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.MetricLanczos

/-!
# Metric Lanczos Krylov Exactness and Gauss--Lanczos Quadrature

Krylov polynomial exactness and Gauss--Lanczos quadrature identities for $K$-metric Lanczos
decompositions $A Q = Q T + f e_{m-1}^{\mathsf{T}}$ with $K$-self-adjoint $A$. All results are
proved unconditionally under standard Lean axioms:

1. **Krylov polynomial exactness**: for any polynomial $p \in \mathbb{R}[X]$ with $\deg(p) < m$
   ($m \ge 1$), $p(A) q_0 = Q (p(T) e_0)$ and
   $w^{\mathsf{T}} p(A) q_0 = (Q^{\mathsf{T}} w)^{\mathsf{T}} p(T) e_0$, where $q_0 = Q e_0$ is the
   initial $K$-normalized Lanczos vector.
2. **Gauss--Lanczos Quadrature Theorem**: when $K A = A^{\mathsf{T}} K$ and $m \ge 1$, the
   $m$-point metric Lanczos quadrature rule is exact for all polynomials $p \in \mathbb{R}[X]$ of
   degree at most $2m - 1$:
   \[
     \langle q_0, p(A) q_0 \rangle_K = e_0^{\mathsf{T}} p(T) e_0
     = \sum_{j=0}^{m-1} (e_0^{\mathsf{T}} y_j)^2\, p(\theta_j)
   \]
   for any orthonormal spectral factorization $T = Y \mathrm{diag}(\theta) Y^{\mathsf{T}}$, and in
   particular at the Ritz spectral decomposition of $T$.

## Main results

- `PaperLib.Matrix.isTridiagonal_pow_single_zero_eq_zero`,
  `PaperLib.Matrix.IsMetricLanczosDecomp.pow_mulVec_col_zero`,
  `PaperLib.Matrix.IsMetricLanczosDecomp.aeval_mulVec_col_zero`,
  `PaperLib.Matrix.IsMetricLanczosDecomp.dotProduct_aeval_mulVec`:
  tridiagonal lower-band sparsity and monomial, polynomial, and linear-functional Krylov exactness
  for $\deg(p) < m$.
- `PaperLib.Matrix.IsMetricLanczosDecomp.qInner_pow_eq_dotProduct`,
  `PaperLib.Matrix.IsMetricLanczosDecomp.qInner_aeval_eq_dotProduct`,
  `PaperLib.Matrix.IsMetricLanczosDecomp.qInner_aeval_eq_sum`,
  `PaperLib.Matrix.IsMetricLanczosDecomp.qInner_aeval_eq_quadrature`,
  `PaperLib.Matrix.IsMetricLanczosDecomp.qInner_aeval_eq_sum_ritzValues`:
  Gauss--Lanczos quadrature exactness for $\deg(p) \le 2m - 1$ in tridiagonal, general orthogonal
  spectral, and canonical Ritz spectral forms.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems* (2003), Society for Industrial and Applied
  Mathematics (SIAM), Philadelphia, PA, Chapter 6, §6.6, ISBN 978-0-89871-534-7.
* G. H. Golub and G. Meurant, *Matrices, Moments and Quadrature with Applications* (2010), Princeton
  University Press, Princeton, NJ, Chapters 4 and 6, §6.2, ISBN 978-0-691-14341-5.
* G. H. Golub and C. F. Van Loan, *Matrix Computations* (2013), Johns Hopkins University Press,
  Baltimore, MD, Chapter 10, §§10.1–10.2, ISBN 978-1-4214-0794-4.

## Tags

Krylov subspace, metric Lanczos, Gauss-Lanczos quadrature, Ritz values, tridiagonal matrix
-/

public section

open Matrix Polynomial
open scoped Matrix

namespace PaperLib.Matrix

/-! ### 1. Krylov Polynomial Exactness for Metric Lanczos Decompositions -/

section KrylovExactness

/-- **Lower-band sparsity of tridiagonal powers**: for any tridiagonal
`T : Matrix (Fin m) (Fin m) ℝ` with `0 < m`, the `r`-th entry of
`(T ^ j) *ᵥ Pi.single ⟨0, hm⟩ 1` vanishes whenever `j < r`. -/
theorem isTridiagonal_pow_single_zero_eq_zero {m : ℕ} (hm : 0 < m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsTridiagonal)
    (j : ℕ) (r : Fin m) (hr : j < (r : ℕ)) :
    ((T ^ j) *ᵥ Pi.single ⟨0, hm⟩ 1) r = 0 := by
  induction j generalizing r with
  | zero =>
    rw [pow_zero, one_mulVec, Pi.single_eq_of_ne (fun h ↦ by simp [h] at hr)]
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsr : (s : ℕ) + 1 < (r : ℕ)
    · rw [isTridiagonal_iff.mp hT r s (Or.inr hsr), zero_mul]
    · rw [ih s (by omega), mul_zero]

private lemma mulVec_single_zero_eq_col_zero {n : Type*} {m : ℕ}
    (Q : Matrix n (Fin m) ℝ) (hm : 0 < m) :
    Q *ᵥ Pi.single ⟨0, hm⟩ 1 = (fun i ↦ Q i ⟨0, hm⟩) := by
  ext i
  rw [mulVec_single_one, col_apply]

private lemma vecMulVec_single_one_mulVec {n ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : n → ℝ) (k : ι) (v : ι → ℝ) :
    Matrix.vecMulVec f (Pi.single k 1) *ᵥ v = (v k) • f := by
  rw [Matrix.vecMulVec_mulVec, single_dotProduct, one_mul, op_smul_eq_smul]

variable {n : Type*} [Fintype n] [DecidableEq n]
  {K A : Matrix n n ℝ} {m : ℕ} {Q : Matrix n (Fin m) ℝ}
  {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}

/-- **Monomial Krylov exactness**: in any `m`-step metric Lanczos decomposition with `0 < m`,
`(A ^ j) *ᵥ (fun i ↦ Q i ⟨0, hm⟩) = Q *ᵥ ((T ^ j) *ᵥ Pi.single ⟨0, hm⟩ 1)` for all `j < m`. -/
theorem IsMetricLanczosDecomp.pow_mulVec_col_zero
    (h : IsMetricLanczosDecomp K A Q T f) (hm : 0 < m) {j : ℕ} (hj : j < m) :
    (A ^ j) *ᵥ (fun i ↦ Q i ⟨0, hm⟩) = Q *ᵥ ((T ^ j) *ᵥ Pi.single ⟨0, hm⟩ 1) := by
  rw [← mulVec_single_zero_eq_col_zero Q hm]
  induction j with
  | zero => rw [pow_zero, pow_zero, one_mulVec, one_mulVec]
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (Nat.lt_of_succ_lt hj), mulVec_mulVec,
      h.mul_eq_of_pos hm, add_mulVec, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    have hv_last : ((T ^ j) *ᵥ Pi.single ⟨0, hm⟩ 1) ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = 0 :=
      isTridiagonal_pow_single_zero_eq_zero hm h.isTridiagonal j _ (by dsimp; omega)
    rw [vecMulVec_single_one_mulVec, hv_last, zero_smul, add_zero]

/-- **Polynomial Krylov exactness**: for `p : ℝ[X]` with `p.natDegree < m` (`0 < m`),
`Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩) =
  Q *ᵥ (Polynomial.aeval T p *ᵥ Pi.single ⟨0, hm⟩ 1)`. -/
theorem IsMetricLanczosDecomp.aeval_mulVec_col_zero
    (h : IsMetricLanczosDecomp K A Q T f) (hm : 0 < m)
    {p : ℝ[X]} (hp : p.natDegree < m) :
    Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩) =
      Q *ᵥ (Polynomial.aeval T p *ᵥ Pi.single ⟨0, hm⟩ 1) := by
  rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum, sum_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < m :=
    (Polynomial.le_natDegree_of_mem_supp j hj).trans_lt hp
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec, mulVec_smul,
    IsMetricLanczosDecomp.pow_mulVec_col_zero h hm hj_lt]

/-- **Projected linear-functional exactness**: for any `w : n → ℝ` and `p : ℝ[X]` with
`p.natDegree < m` (`0 < m`),
`w ⬝ᵥ (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
  (Qᵀ *ᵥ w) ⬝ᵥ (Polynomial.aeval T p *ᵥ Pi.single ⟨0, hm⟩ 1)`. -/
theorem IsMetricLanczosDecomp.dotProduct_aeval_mulVec
    (h : IsMetricLanczosDecomp K A Q T f) (hm : 0 < m) (w : n → ℝ)
    {p : ℝ[X]} (hp : p.natDegree < m) :
    w ⬝ᵥ (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
      (Qᵀ *ᵥ w) ⬝ᵥ (Polynomial.aeval T p *ᵥ Pi.single ⟨0, hm⟩ 1) := by
  rw [IsMetricLanczosDecomp.aeval_mulVec_col_zero h hm hp, dotProduct_mulVec, ← mulVec_transpose]

end KrylovExactness

/-! ### 2. Gauss--Lanczos Quadrature Theorem -/

section GaussLanczosQuadrature

private lemma qInner_sum_right {n ι : Type*} [Fintype n] (K : Matrix n n ℝ)
    (x : n → ℝ) (s : Finset ι) (g : ι → n → ℝ) :
    qInner K x (∑ k ∈ s, g k) = ∑ k ∈ s, qInner K x (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, qInner_zero_right]
  | insert a s ha ih => simp only [Finset.sum_insert ha, qInner_add_right, ih]

variable {n : Type*} [Fintype n] [DecidableEq n]
  {K A : Matrix n n ℝ} {m : ℕ} {Q : Matrix n (Fin m) ℝ}
  {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}

private lemma pow_step_mulVec_col_zero
    (h : IsMetricLanczosDecomp K A Q T f) (hm : 0 < m) :
    (A ^ m) *ᵥ (fun i ↦ Q i ⟨0, hm⟩) =
      Q *ᵥ ((T ^ m) *ᵥ Pi.single ⟨0, hm⟩ 1) +
        (((T ^ (m - 1)) *ᵥ Pi.single ⟨0, hm⟩ 1) ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) • f := by
  let q₀ : n → ℝ := fun i ↦ Q i ⟨0, hm⟩
  let e₀ : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
  have hm1_lt : m - 1 < m := Nat.sub_lt hm Nat.zero_lt_one
  have hm_succ : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  let u : Fin m → ℝ := (T ^ (m - 1)) *ᵥ e₀
  let last : Fin m := ⟨m - 1, hm1_lt⟩
  have hAm1 : (A ^ (m - 1)) *ᵥ q₀ = Q *ᵥ u :=
    IsMetricLanczosDecomp.pow_mulVec_col_zero h hm hm1_lt
  calc (A ^ m) *ᵥ q₀
      = (A ^ ((m - 1) + 1)) *ᵥ q₀ := by rw [hm_succ]
    _ = A *ᵥ ((A ^ (m - 1)) *ᵥ q₀) := by rw [pow_succ', ← mulVec_mulVec]
    _ = (A * Q) *ᵥ u := by rw [hAm1, mulVec_mulVec]
    _ = (Q * T + Matrix.vecMulVec f (Pi.single last 1)) *ᵥ u := by rw [h.mul_eq_of_pos hm]
    _ = Q *ᵥ (T *ᵥ u) + Matrix.vecMulVec f (Pi.single last 1) *ᵥ u := by
        rw [add_mulVec, ← mulVec_mulVec u Q T]
    _ = Q *ᵥ ((T ^ m) *ᵥ e₀) + (u last) • f := by
        rw [vecMulVec_single_one_mulVec]
        congr 1
        rw [show T *ᵥ u = (T ^ m) *ᵥ e₀ by rw [mulVec_mulVec, ← pow_succ', hm_succ]]

/-- **Monomial Gauss--Lanczos quadrature**: if `IsMetricSelfAdjoint K A`, `0 < m`, and
`k ≤ 2 * m - 1`, then
`qInner K (fun i ↦ Q i ⟨0, hm⟩) ((A ^ k) *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
  (Pi.single ⟨0, hm⟩ 1) ⬝ᵥ ((T ^ k) *ᵥ Pi.single ⟨0, hm⟩ 1)`. -/
theorem IsMetricLanczosDecomp.qInner_pow_eq_dotProduct
    (h : IsMetricLanczosDecomp K A Q T f) (hsa : IsMetricSelfAdjoint K A)
    (hm : 0 < m) {k : ℕ} (hk : k ≤ 2 * m - 1) :
    qInner K (fun i ↦ Q i ⟨0, hm⟩) ((A ^ k) *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
      (Pi.single ⟨0, hm⟩ 1) ⬝ᵥ ((T ^ k) *ᵥ Pi.single ⟨0, hm⟩ 1) := by
  let q₀ : n → ℝ := fun i ↦ Q i ⟨0, hm⟩
  let e₀ : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
  have hq₀ : q₀ = Q *ᵥ e₀ := (mulVec_single_zero_eq_col_zero Q hm).symm
  change qInner K q₀ ((A ^ k) *ᵥ q₀) = e₀ ⬝ᵥ ((T ^ k) *ᵥ e₀)
  -- Step 1: For `k < m`, direct Krylov exactness and `K`-orthonormality of `Q` suffice.
  by_cases hkm : k < m
  · rw [IsMetricLanczosDecomp.pow_mulVec_col_zero h hm hkm, hq₀]
    exact h.isQOrthonormal.qInner_mulVec e₀ ((T ^ k) *ᵥ e₀)
  -- Step 2: For `m ≤ k ≤ 2 * m - 1`, shift `a = k - m < m` powers across the `K`-inner product.
  · have hm_le : m ≤ k := Nat.le_of_not_lt hkm
    let a : ℕ := k - m
    have ha_lt : a < m := by omega
    have hak : a + m = k := Nat.sub_add_cancel hm_le
    have hpow_split : (A ^ k) *ᵥ q₀ = (A ^ a) *ᵥ ((A ^ m) *ᵥ q₀) := by
      rw [← hak, pow_add, mulVec_mulVec]
    rw [hpow_split, (hsa.pow a).qInner_mulVec_right q₀ ((A ^ m) *ᵥ q₀)]
    -- Step 3: Expand `A ^ m *ᵥ q₀` and cancel the `K`-orthogonal residual term `f`.
    have hAa : (A ^ a) *ᵥ q₀ = Q *ᵥ ((T ^ a) *ᵥ e₀) :=
      IsMetricLanczosDecomp.pow_mulVec_col_zero h hm ha_lt
    rw [hAa, pow_step_mulVec_col_zero h hm, qInner_add_right, qInner_smul_right,
      h.qInner_mulVec_residual, mul_zero, add_zero, h.isQOrthonormal.qInner_mulVec]
    have hTa_symm : (T ^ a).IsSymm := (h.isSymm_tridiag hsa).pow a
    rw [← hTa_symm.eq, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← pow_add, hak]

/-- **Polynomial Gauss--Lanczos quadrature (tridiagonal form)**: if `IsMetricSelfAdjoint K A`,
`0 < m`, and `p : ℝ[X]` has `p.natDegree ≤ 2 * m - 1`, then
`qInner K (fun i ↦ Q i ⟨0, hm⟩) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
  (Pi.single ⟨0, hm⟩ 1) ⬝ᵥ (Polynomial.aeval T p *ᵥ Pi.single ⟨0, hm⟩ 1)`. -/
theorem IsMetricLanczosDecomp.qInner_aeval_eq_dotProduct
    (h : IsMetricLanczosDecomp K A Q T f) (hsa : IsMetricSelfAdjoint K A)
    (hm : 0 < m) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * m - 1) :
    qInner K (fun i ↦ Q i ⟨0, hm⟩) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
      (Pi.single ⟨0, hm⟩ 1) ⬝ᵥ (Polynomial.aeval T p *ᵥ Pi.single ⟨0, hm⟩ 1) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum (Polynomial.aeval A), map_sum (Polynomial.aeval T), sum_mulVec, sum_mulVec,
    qInner_sum_right, dotProduct_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ 2 * m - 1 :=
    (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec, qInner_smul_right,
    dotProduct_smul, smul_eq_mul]
  rw [IsMetricLanczosDecomp.qInner_pow_eq_dotProduct h hsa hm hk_le]

/-- **Spectral Gauss--Lanczos quadrature (node-weight form)**: for any orthonormal spectral
factorization `T = Y * Matrix.diagonal θ * Yᵀ` with `Yᵀ * Y = 1`, if `IsMetricSelfAdjoint K A`,
`0 < m`, and `p.natDegree ≤ 2 * m - 1`, then
`qInner K (fun i ↦ Q i ⟨0, hm⟩) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
  ∑ j : Fin m, (Y ⟨0, hm⟩ j) ^ 2 * p.eval (θ j)`. -/
theorem IsMetricLanczosDecomp.qInner_aeval_eq_sum
    (h : IsMetricLanczosDecomp K A Q T f) (hsa : IsMetricSelfAdjoint K A)
    (hm : 0 < m) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * m - 1)
    {Y : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hY : Yᵀ * Y = 1) (hT : T = Y * Matrix.diagonal θ * Yᵀ) :
    qInner K (fun i ↦ Q i ⟨0, hm⟩) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
      ∑ j : Fin m, (Y ⟨0, hm⟩ j) ^ 2 * p.eval (θ j) := by
  rw [IsMetricLanczosDecomp.qInner_aeval_eq_dotProduct h hsa hm hp]
  have hYY : Y * Yᵀ = 1 := mul_eq_one_comm.mp hY
  have hY_unit : IsUnit Y := isUnit_iff_exists_inv.mpr ⟨Yᵀ, hYY⟩
  have hY_inv : Y⁻¹ = Yᵀ := Matrix.inv_eq_left_inv hY
  have haeval : Polynomial.aeval T p =
      Y * Matrix.diagonal (fun j ↦ p.eval (θ j)) * Yᵀ := by
    rw [← hY_inv]
    exact aeval_conj_diagonal hY_unit θ (by rw [hT, hY_inv]) p
  let e₀ : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
  rw [haeval, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hYe₀ : Yᵀ *ᵥ e₀ = fun j ↦ Y ⟨0, hm⟩ j := by
    ext j
    simp only [e₀, mulVec_single_one, col_apply, transpose_apply]
  rw [hYe₀]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Gauss--Lanczos Quadrature Theorem**: if `IsMetricSelfAdjoint K A`, `0 < m`, and `p : ℝ[X]`
satisfies `p.natDegree ≤ 2 * m - 1`, then
`qInner K (fun i ↦ Q i ⟨0, hm⟩) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
  (Pi.single ⟨0, hm⟩ 1) ⬝ᵥ (Polynomial.aeval T p *ᵥ Pi.single ⟨0, hm⟩ 1)`,
and for any orthonormal diagonalization `T = Y * Matrix.diagonal θ * Yᵀ` with `Yᵀ * Y = 1`, this
equals `∑ j : Fin m, (Y ⟨0, hm⟩ j) ^ 2 * p.eval (θ j)`. -/
theorem IsMetricLanczosDecomp.qInner_aeval_eq_quadrature
    (h : IsMetricLanczosDecomp K A Q T f) (hsa : IsMetricSelfAdjoint K A)
    (hm : 0 < m) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * m - 1) :
    qInner K (fun i ↦ Q i ⟨0, hm⟩) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
      (Pi.single ⟨0, hm⟩ 1) ⬝ᵥ (Polynomial.aeval T p *ᵥ Pi.single ⟨0, hm⟩ 1) ∧
    ∀ {Y : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ},
      Yᵀ * Y = 1 → T = Y * Matrix.diagonal θ * Yᵀ →
      qInner K (fun i ↦ Q i ⟨0, hm⟩) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
        ∑ j : Fin m, (Y ⟨0, hm⟩ j) ^ 2 * p.eval (θ j) :=
  ⟨IsMetricLanczosDecomp.qInner_aeval_eq_dotProduct h hsa hm hp,
   fun hY hT ↦ IsMetricLanczosDecomp.qInner_aeval_eq_sum h hsa hm hp hY hT⟩

/-- **Canonical Ritz spectral Gauss--Lanczos quadrature**: instantiation of
`PaperLib.Matrix.IsMetricLanczosDecomp.qInner_aeval_eq_quadrature` at the spectral decomposition
of `T`. -/
theorem IsMetricLanczosDecomp.qInner_aeval_eq_sum_ritzValues
    (h : IsMetricLanczosDecomp K A Q T f) (hsa : IsMetricSelfAdjoint K A)
    (hm : 0 < m) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * m - 1) :
    qInner K (fun i ↦ Q i ⟨0, hm⟩) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i ⟨0, hm⟩)) =
      ∑ j : Fin m,
        (((isHermitian_iff_isSymm.mpr (h.isSymm_tridiag hsa)).eigenvectorUnitary :
          Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ j) ^ 2 *
          p.eval ((isHermitian_iff_isSymm.mpr (h.isSymm_tridiag hsa)).eigenvalues j) := by
  have hT : T.IsHermitian := isHermitian_iff_isSymm.mpr (h.isSymm_tridiag hsa)
  let U : Matrix (Fin m) (Fin m) ℝ := (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hspec : T = U * Matrix.diagonal hT.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hT.spectral_theorem
  exact IsMetricLanczosDecomp.qInner_aeval_eq_sum h hsa hm hp hU hspec

end GaussLanczosQuadrature

/-! ### 3. Concrete `Fin 2` and `Fin 3` Non-Vacuity and Sharpness Examples -/

section Witnesses

-- Non-vacuity witness on `Fin 2`: non-commuting SPD `K, M` with non-symmetric `A = M * K`,
-- `IsMetricSelfAdjoint K A`, `IsMetricPosDef K A`, and exact `2`-step `IsMetricLanczosDecomp`.
example :
    ∃ (K M A Q T : Matrix (Fin 2) (Fin 2) ℝ),
      K.PosDef ∧ M.PosDef ∧ M * K ≠ K * M ∧ ¬ A.IsSymm ∧
      A = M * K ∧ IsMetricSelfAdjoint K A ∧ IsMetricPosDef K A ∧
      IsMetricLanczosDecomp K A Q T 0 ∧ T.PosDef := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := M * K
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hK_symm : K.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hK_pos : K.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hK_symm) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (K *ᵥ x) = (x 0 + x 1) ^ 2 + x 1 ^ 2 := by
      simp only [K, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        of_apply, cons_val_zero, cons_val_one]
      ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi
    · by_cases h1 : x 1 = 0
      · have h0sq : 0 < (x 0 + x 1) ^ 2 := by rw [h1, add_zero]; exact sq_pos_of_ne_zero hi
        linarith [sq_nonneg (x 1)]
      · linarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h1]
    · linarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero hi]
  have hM_pos : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM_symm) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (M *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [M, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        of_apply, cons_val_zero, cons_val_one]
      ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi
    · linarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero hi, sq_nonneg (x 1)]
    · linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_pos_of_ne_zero hi]
  have hnoncomm : M * K ≠ K * M := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [M, K, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one] at h01
    norm_num at h01
  have hnonsymm : ¬ A.IsSymm := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [A, M, K, transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      cons_val_zero, cons_val_one] at h01
    norm_num at h01
  have hsa : IsMetricSelfAdjoint K A := (isMetricSelfAdjoint_mul_of_isSymm hM_symm hK_symm).1
  have hpos : IsMetricPosDef K A := (isMetricPosDef_mul_of_posDef hM_pos hK_pos).1
  have hdecomp : IsMetricLanczosDecomp K A Q T 0 := by
    refine isMetricLanczosDecomp_iff.mpr ⟨?_, ?_, fun j ↦ by simp, ?_⟩
    · rw [isQOrthonormal_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Q, K, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [isTridiagonal_iff]
      intro i j hij
      rcases hij with hij | hij <;> omega
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, M, K, Q, T, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨K, M, A, Q, T, hK_pos, hM_pos, hnoncomm, hnonsymm, rfl, hsa, hpos, hdecomp,
    hdecomp.posDef_tridiag hpos hsa⟩

-- Sharpness witness on `Fin 3` (`m = 2`): rectangular-to-square bridge with nonzero residual `f`,
-- exact quadrature for `deg(p) ≤ 3`, and failure at degree `2 * 2 = 4` (`42 ≠ 41`).
example :
    ∃ (K M A : Matrix (Fin 3) (Fin 3) ℝ)
      (Q_rect : Matrix (Fin 3) (Fin 3) ℝ) (T_rect : Matrix (Fin 3) (Fin 2) ℝ)
      (Q : Matrix (Fin 3) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 3 → ℝ),
      K.PosDef ∧ M.PosDef ∧ M * K ≠ K * M ∧ A = M * K ∧
      IsMetricSelfAdjoint K A ∧ IsMetricPosDef K A ∧
      IsRectMetricLanczosDecomp K A Q_rect T_rect ∧
      IsMetricLanczosDecomp K A Q T f ∧ f ≠ 0 ∧ T.PosDef ∧
      (∀ p : ℝ[X], p.natDegree ≤ 3 →
        qInner K (fun i ↦ Q i 0) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i 0)) =
          (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ
            (Polynomial.aeval T p *ᵥ Pi.single (0 : Fin 2) (1 : ℝ)) ∧
        qInner K (fun i ↦ Q i 0) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i 0)) =
          (1 / 2 : ℝ) * p.eval 1 + (1 / 2 : ℝ) * p.eval 3) ∧
      qInner K (fun i ↦ Q i 0) (Polynomial.aeval A ((X : ℝ[X]) ^ 4) *ᵥ (fun i ↦ Q i 0)) ≠
        (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ
          (Polynomial.aeval T ((X : ℝ[X]) ^ 4) *ᵥ Pi.single (0 : Fin 2) (1 : ℝ)) := by
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 2, 0], ![0, 0, 1]]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, -1], ![-1, 2, 1], ![-1, 1, 2]]
  let A : Matrix (Fin 3) (Fin 3) ℝ := M * K
  let Q_rect : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![0, 1, 0], ![0, 0, 1]]
  let T_rect : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2], ![0, 1]]
  let Q : Matrix (Fin 3) (Fin 2) ℝ := Q_rect.firstCols
  let T : Matrix (Fin 2) (Fin 2) ℝ := T_rect.topSquare
  let f : Fin 3 → ℝ :=
    (if hm : 0 < 2 then T_rect (Fin.last 2) ⟨2 - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ else 0) •
      fun i ↦ Q_rect i (Fin.last 2)
  have hK_symm : K.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hK_pos : K.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hK_symm) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (K *ᵥ x) = (x 0 + x 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp only [K, dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
      ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi
    · by_cases h1 : x 1 = 0
      · have h0sq : 0 < (x 0 + x 1) ^ 2 := by rw [h1, add_zero]; exact sq_pos_of_ne_zero hi
        linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · linarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h1, sq_nonneg (x 2)]
    · linarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero hi, sq_nonneg (x 2)]
    · linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_pos_of_ne_zero hi]
  have hM_pos : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM_symm) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (M *ᵥ x) = (x 0 - x 1 - x 2) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp only [M, dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
      ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi
    · linarith [sq_nonneg (x 0 - x 1 - x 2), sq_pos_of_ne_zero hi, sq_nonneg (x 1),
        sq_nonneg (x 2)]
    · linarith [sq_nonneg (x 0 - x 1 - x 2), sq_nonneg (x 0), sq_pos_of_ne_zero hi,
        sq_nonneg (x 2)]
    · linarith [sq_nonneg (x 0 - x 1 - x 2), sq_nonneg (x 0), sq_nonneg (x 1),
        sq_pos_of_ne_zero hi]
  have hnoncomm : M * K ≠ K * M := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [M, K, Matrix.mul_apply, Fin.sum_univ_three, of_apply, cons_val_zero,
      cons_val_one, cons_val_two, head_cons, tail_cons] at h01
    norm_num at h01
  have hsa : IsMetricSelfAdjoint K A := (isMetricSelfAdjoint_mul_of_isSymm hM_symm hK_symm).1
  have hpos : IsMetricPosDef K A := (isMetricPosDef_mul_of_posDef hM_pos hK_pos).1
  have hrect : IsRectMetricLanczosDecomp K A Q_rect T_rect := by
    refine isRectMetricLanczosDecomp_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [isQOrthonormal_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Q_rect, K, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [isRectTridiagonal_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> rcases hij with hij | hij <;> simp at hij
      rfl
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, M, K, Q_rect, T_rect, Matrix.mul_apply, Fin.sum_univ_three]
  have hdecomp : IsMetricLanczosDecomp K A Q T f := hrect.isMetricLanczosDecomp
  have hf_ne : f ≠ 0 := by
    intro h0
    have h2 := congr_fun h0 2
    simp [f, Q_rect, T_rect] at h2
  have hT_pos : T.PosDef := hdecomp.posDef_tridiag hpos hsa
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [show s = (Real.sqrt 2)⁻¹ from rfl, inv_pow, hsq]
    norm_num
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![s, s], ![-s, s]]
  let θ : Fin 2 → ℝ := ![1, 3]
  have hY : Yᵀ * Y = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Y, Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_two,
          Fin.zero_eta, Fin.mk_one, of_apply, cons_val_zero, cons_val_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        nlinarith [hs2]
  have hTY : T = Y * Matrix.diagonal θ * Yᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [T, T_rect, Y, θ, topSquare_apply, Matrix.mul_apply, transpose_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero,
          Fin.castSucc_one, of_apply, cons_val_zero, cons_val_one, Fin.isValue, Fin.reduceEq,
          ↓reduceIte]
        nlinarith [hs2]
  have hquad_le : ∀ p : ℝ[X], p.natDegree ≤ 3 →
      qInner K (fun i ↦ Q i 0) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i 0)) =
        (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ
          (Polynomial.aeval T p *ᵥ Pi.single (0 : Fin 2) (1 : ℝ)) ∧
      qInner K (fun i ↦ Q i 0) (Polynomial.aeval A p *ᵥ (fun i ↦ Q i 0)) =
        (1 / 2 : ℝ) * p.eval 1 + (1 / 2 : ℝ) * p.eval 3 := by
    intro p hp
    have h0_eq : (⟨0, Nat.succ_pos 1⟩ : Fin 2) = 0 := rfl
    obtain ⟨h1, h2⟩ :=
      IsMetricLanczosDecomp.qInner_aeval_eq_quadrature hdecomp hsa (Nat.succ_pos 1) hp
    refine ⟨by simpa [h0_eq] using h1, ?_⟩
    have hsum := h2 hY hTY
    rw [Fin.sum_univ_two] at hsum
    simpa [h0_eq, Y, θ, hs2] using hsum
  have hdeg4 : qInner K (fun i ↦ Q i 0) (Polynomial.aeval A ((X : ℝ[X]) ^ 4) *ᵥ (fun i ↦ Q i 0)) ≠
      (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ
        (Polynomial.aeval T ((X : ℝ[X]) ^ 4) *ᵥ Pi.single (0 : Fin 2) (1 : ℝ)) := by
    have hA_eq : A = Matrix.of ![![1, 0, -1], ![1, 3, 1], ![0, 1, 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A, M, K, Matrix.mul_apply, Fin.sum_univ_three]
    have hT_eq : T = Matrix.of ![![2, 1], ![1, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T, T_rect]
    have hQ0 : (fun i ↦ Q i 0) = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [Q, Q_rect]
    have hlhs : qInner K (fun i ↦ Q i 0)
        (Polynomial.aeval A ((X : ℝ[X]) ^ 4) *ᵥ (fun i ↦ Q i 0)) = 42 := by
      rw [map_pow, Polynomial.aeval_X, hQ0, hA_eq, qInner_def]
      norm_num [K, pow_succ, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
    have hrhs : (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ
        (Polynomial.aeval T ((X : ℝ[X]) ^ 4) *ᵥ Pi.single (0 : Fin 2) (1 : ℝ)) = 41 := by
      rw [map_pow, Polynomial.aeval_X, hT_eq]
      norm_num [pow_succ, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hlhs, hrhs]
    norm_num
  exact ⟨K, M, A, Q_rect, T_rect, Q, T, f, hK_pos, hM_pos, hnoncomm, rfl, hsa, hpos, hrect,
    hdecomp, hf_ne, hT_pos, hquad_le, by simpa using hdeg4⟩

end Witnesses

end PaperLib.Matrix
