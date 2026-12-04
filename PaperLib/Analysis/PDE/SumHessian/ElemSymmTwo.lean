/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SumHessian.Basic

/-!
# Explicit $2$-Hessian Expansion and Entrywise First and Second Derivatives

Under standard Lean axioms, explicit entrywise formulas and exact chain-rule derivatives for the
second elementary symmetric matrix invariant $S_2(A) = \mathrm{elemSymmMatrix}\ 2\ A$ on
$N \times N$ real matrices:

* Entrywise expansion $S_2(A) = \frac{1}{2} \sum_{i,j} (A_{ii} A_{jj} - A_{ij} A_{ji})$ and its
  off-diagonal form (`PaperLib.Matrix.elemSymmTwo_eq_sum`,
  `PaperLib.Matrix.elemSymmTwo_eq_sum_offDiag`).
* Entrywise first partial derivative
  $S_2^{ij}(A) := \frac{\partial S_2(A)}{\partial A_{ij}} = S_1(A)\,\delta_{ij} - A_{ji}$
  (`PaperLib.Matrix.elemSymmTwoDeriv₁`, `PaperLib.Matrix.elemSymmTwoDeriv₁_def`), transpose
  symmetry (`PaperLib.Matrix.elemSymmTwoDeriv₁_symm_of_transpose_eq`), Euler identity
  $S_2(A) = \frac{1}{2} \sum_{i,j} S_2^{ij}(A) A_{ij}$
  (`PaperLib.Matrix.elemSymmTwo_eq_half_sum_deriv₁`), and exact entrywise chain rule
  (`PaperLib.Matrix.hasDerivAt_elemSymmTwo`).
* Constant fourth-order entrywise second derivative tensor
  $S_2^{ij,kl} := \frac{\partial^2 S_2}{\partial A_{ij} \partial A_{kl}} =
  \delta_{ij}\delta_{kl} - \delta_{il}\delta_{kj}$
  (`PaperLib.Matrix.elemSymmTwoDeriv₂`, `PaperLib.Matrix.elemSymmTwoDeriv₂_def`), diagonal and
  off-diagonal evaluations (`PaperLib.Matrix.elemSymmTwoDeriv₂_diag_diag`,
  `PaperLib.Matrix.elemSymmTwoDeriv₂_offDiag`), pair-exchange symmetry, first-third
  skew-symmetry, and Kulkarni–Nomizu cyclic identity
  (`PaperLib.Matrix.elemSymmTwoDeriv₂_symm_pair`,
  `PaperLib.Matrix.elemSymmTwoDeriv₂_skew_first_third`,
  `PaperLib.Matrix.elemSymmTwoDeriv₂_sub_swap_last`), bilinear contraction with $A$
  (`PaperLib.Matrix.elemSymmTwoDeriv₁_eq_sum_deriv₂`), and exact entrywise chain rule for
  $S_2^{ij}(f(t))$ (`PaperLib.Matrix.hasDerivAt_elemSymmTwoDeriv₁`).

## Main definitions

* `PaperLib.Matrix.elemSymmTwoDeriv₁`: entrywise first partial derivative matrix
  $S_2^{ij}(A) = S_1(A)\,\delta_{ij} - A_{ji}$.
* `PaperLib.Matrix.elemSymmTwoDeriv₂`: constant fourth-order entrywise second derivative tensor
  $S_2^{ij,kl} = \delta_{ij}\delta_{kl} - \delta_{il}\delta_{kj}$.

## Main results

* `PaperLib.Matrix.elemSymmTwo_eq_sum`, `PaperLib.Matrix.elemSymmTwo_eq_sum_offDiag`: explicit
  double-sum formulas for $S_2(A)$ on `Matrix (Fin N) (Fin N) ℝ`.
* `PaperLib.Matrix.elemSymmTwoDeriv₁_def`,
  `PaperLib.Matrix.elemSymmTwoDeriv₁_symm_of_transpose_eq`,
  `PaperLib.Matrix.elemSymmTwo_eq_half_sum_deriv₁`, `PaperLib.Matrix.hasDerivAt_elemSymmTwo`:
  unfolding, symmetry, Euler representation, and chain rule for `elemSymmTwoDeriv₁`.
* `PaperLib.Matrix.elemSymmTwoDeriv₂_def`, `PaperLib.Matrix.elemSymmTwoDeriv₂_diag_diag`,
  `PaperLib.Matrix.elemSymmTwoDeriv₂_offDiag`, `PaperLib.Matrix.elemSymmTwoDeriv₂_symm_pair`,
  `PaperLib.Matrix.elemSymmTwoDeriv₂_skew_first_third`,
  `PaperLib.Matrix.elemSymmTwoDeriv₂_sub_swap_last`,
  `PaperLib.Matrix.elemSymmTwoDeriv₁_eq_sum_deriv₂`,
  `PaperLib.Matrix.hasDerivAt_elemSymmTwoDeriv₁`: second entrywise partial derivative tensor of
  $S_2$, algebraic symmetries, contraction identity, and chain rule.

## References

* M. Marcus and R. Purves, *Linear Transformations on Algebras of Matrices: The Invariance of the
  Elementary Symmetric Functions*, Canad. J. Math. 11 (1959), 383–396,
  DOI: `10.4153/cjm-1959-039-4`.
* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. 155 (1985),
  261–301, DOI: `10.1007/bf02392544`.
* L. Gårding, *An inequality for hyperbolic polynomials*, Indiana Univ. Math. J. 8 (1959), no. 6,
  957–965, DOI: `10.1512/iumj.1959.8.58061`.
* D. S. Mitrinović, *Analytic Inequalities*, Springer, 1970,
  DOI: `10.1007/978-3-642-99970-3`, ISBN: `9783642999727`.
-/

public section

noncomputable section

open Finset
open scoped Matrix

namespace PaperLib.Matrix

open PaperLib.PDE TauCeti.PDE

/-! ### 1. Explicit Double-Sum Formulas for $S_2(A)$ -/

section DoubleSum

/-- Explicit entrywise double-sum formula for the second elementary symmetric matrix invariant:
$S_2(A) = \frac{1}{2} \sum_{i, j} (A_{ii} A_{jj} - A_{ij} A_{ji})$. -/
theorem elemSymmTwo_eq_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix 2 A =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (A i i * A j j - A i j * A j i) := by
  by_cases hN : 2 ≤ N
  · have htr := trace_newtonTensor_mul_self (k := 2) (by omega) hN A
    have hnt : newtonTensor 1 A * A = elemSymmMatrix 1 A • A - A * A := by
      simp [newtonTensor_succ, newtonTensor_zero, sub_mul]
    rw [hnt, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      elemSymmMatrix_one (by omega)] at htr
    have hsq : A.trace * A.trace - (A * A).trace =
        ∑ i : Fin N, ∑ j : Fin N, (A i i * A j j - A i j * A j i) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    norm_num at htr
    linarith
  · have hlt : N < 2 := Nat.lt_of_not_ge hN
    rw [elemSymmMatrix_of_gt hlt]
    interval_cases N <;> simp

/-- Off-diagonal entrywise double-sum formula for $S_2(A)$:
$S_2(A) = \frac{1}{2} \sum_{i} \sum_{j \ne i} (A_{ii} A_{jj} - A_{ij} A_{ji})$. -/
theorem elemSymmTwo_eq_sum_offDiag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix 2 A =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (A i i * A j j - A i j * A j i) := by
  rw [elemSymmTwo_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, zero_add]

end DoubleSum

/-! ### 2. Entrywise First Derivative $S_2^{ij}(A)$ and Chain Rule -/

section FirstDerivative

/-- Entrywise first partial derivative of $S_2$ with respect to the $(i, j)$ matrix entry:
$S_2^{ij}(A) := S_1(A)\,\delta_{ij} - A_{ji}$. -/
@[expose] def elemSymmTwoDeriv₁ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  elemSymmMatrix 1 A * (if i = j then 1 else 0) - A j i

/-- Definitional unfolding of `elemSymmTwoDeriv₁ A i j`. -/
theorem elemSymmTwoDeriv₁_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    elemSymmTwoDeriv₁ A i j = elemSymmMatrix 1 A * (if i = j then 1 else 0) - A j i := rfl

@[simp]
theorem elemSymmTwoDeriv₁_zero_matrix {N : ℕ} (i j : Fin N) :
    elemSymmTwoDeriv₁ (0 : Matrix (Fin N) (Fin N) ℝ) i j = 0 := by
  simp [elemSymmTwoDeriv₁]

@[simp]
theorem elemSymmTwoDeriv₁_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    elemSymmTwoDeriv₁ (A + B) i j = elemSymmTwoDeriv₁ A i j + elemSymmTwoDeriv₁ B i j := by
  have h1 : 1 ≤ N := Nat.succ_le_of_lt i.pos
  simp only [elemSymmTwoDeriv₁, elemSymmMatrix_one h1, Matrix.trace_add, Matrix.add_apply]
  ring

@[simp]
theorem elemSymmTwoDeriv₁_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    elemSymmTwoDeriv₁ (A - B) i j = elemSymmTwoDeriv₁ A i j - elemSymmTwoDeriv₁ B i j := by
  have h1 : 1 ≤ N := Nat.succ_le_of_lt i.pos
  simp only [elemSymmTwoDeriv₁, elemSymmMatrix_one h1, Matrix.trace_sub, Matrix.sub_apply]
  ring

@[simp]
theorem elemSymmTwoDeriv₁_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    elemSymmTwoDeriv₁ (c • A) i j = c * elemSymmTwoDeriv₁ A i j := by
  have h1 : 1 ≤ N := Nat.succ_le_of_lt i.pos
  simp only [elemSymmTwoDeriv₁, elemSymmMatrix_one h1, Matrix.trace_smul, smul_eq_mul,
    Matrix.smul_apply]
  ring

@[simp]
theorem elemSymmTwoDeriv₁_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    elemSymmTwoDeriv₁ Aᵀ i j = elemSymmTwoDeriv₁ A j i := by
  have h1 : 1 ≤ N := Nat.succ_le_of_lt i.pos
  have hij : (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := if_congr eq_comm rfl rfl
  simp only [elemSymmTwoDeriv₁, elemSymmMatrix_one h1, Matrix.trace_transpose,
    Matrix.transpose_apply, hij]

/-- Symmetry of `elemSymmTwoDeriv₁ A` when `A` is symmetric (`Aᵀ = A`). -/
theorem elemSymmTwoDeriv₁_symm_of_transpose_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : Aᵀ = A) (i j : Fin N) :
    elemSymmTwoDeriv₁ A j i = elemSymmTwoDeriv₁ A i j := by
  rw [← elemSymmTwoDeriv₁_transpose, hA]

/-- Euler homogeneity identity for $S_2$:
$S_2(A) = \frac{1}{2} \sum_{i, j} S_2^{ij}(A) A_{ij}$. -/
theorem elemSymmTwo_eq_half_sum_deriv₁ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix 2 A =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, elemSymmTwoDeriv₁ A i j * A i j := by
  rw [elemSymmTwo_eq_sum]
  congr 1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp only [elemSymmTwoDeriv₁, elemSymmMatrix_one hN, Matrix.trace, Matrix.diag,
      sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrhs : ∑ j : Fin N, ((∑ k : Fin N, A k k) * (if i = j then 1 else 0)) * A i j =
          (∑ k : Fin N, A k k) * A i i :=
        (Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp)
      rw [hrhs, mul_comm, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Exact entrywise chain rule for $t \mapsto S_2(f(t))$:
$\frac{d}{dt}\big|_{t = t_0} S_2(f(t)) = \sum_{i, j} S_2^{ij}(f(t_0))\,f'_{ij}$. -/
theorem hasDerivAt_elemSymmTwo {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {f' : Matrix (Fin N) (Fin N) ℝ} {t₀ : ℝ}
    (hf : ∀ i j : Fin N, HasDerivAt (fun t ↦ f t i j) (f' i j) t₀) :
    HasDerivAt (fun t ↦ elemSymmMatrix 2 (f t))
      (∑ i : Fin N, ∑ j : Fin N, elemSymmTwoDeriv₁ (f t₀) i j * f' i j) t₀ := by
  have hfun : (fun t ↦ elemSymmMatrix 2 (f t)) =
      fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (f t i i * f t j j - f t i j * f t j i) := by
    funext t
    exact elemSymmTwo_eq_sum (f t)
  rw [hfun]
  have hd : HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (f t i i * f t j j - f t i j * f t j i))
      ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        ((f' i i * f t₀ j j + f t₀ i i * f' j j) -
          (f' i j * f t₀ j i + f t₀ i j * f' j i))) t₀ := by
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (1 / 2 : ℝ)
    exact ((hf i i).mul (hf j j)).sub ((hf i j).mul (hf j i))
  refine hd.congr_deriv ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hswap1 : ∑ i : Fin N, ∑ j : Fin N, f t₀ i i * f' j j =
        ∑ i : Fin N, ∑ j : Fin N, f' i i * f t₀ j j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hswap2 : ∑ i : Fin N, ∑ j : Fin N, f t₀ i j * f' j i =
        ∑ i : Fin N, ∑ j : Fin N, f' i j * f t₀ j i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hcomb : ∑ i : Fin N, ∑ j : Fin N,
        ((f' i i * f t₀ j j + f t₀ i i * f' j j) -
          (f' i j * f t₀ j i + f t₀ i j * f' j i)) =
        2 * ∑ i : Fin N, ∑ j : Fin N, (f' i i * f t₀ j j - f' i j * f t₀ j i) := by
      simp only [sum_sub_distrib, sum_add_distrib]
      rw [hswap1, hswap2]
      ring
    rw [hcomb, ← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    simp only [elemSymmTwoDeriv₁, elemSymmMatrix_one hN, Matrix.trace, Matrix.diag,
      sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrhs : ∑ j : Fin N, ((∑ k : Fin N, f t₀ k k) * (if i = j then 1 else 0)) * f' i j =
          (∑ k : Fin N, f t₀ k k) * f' i i :=
        (Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp)
      rw [hrhs, mul_comm, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end FirstDerivative

/-! ### 3. Constant Entrywise Second Derivative Tensor $S_2^{ij,kl}$ and Chain Rule -/

section SecondDerivative

/-- Constant fourth-order entrywise second derivative tensor of $S_2$:
$S_2^{ij,kl} := \frac{\partial^2 S_2}{\partial A_{ij} \partial A_{kl}} =
\delta_{ij}\delta_{kl} - \delta_{il}\delta_{kj}$. -/
@[expose] def elemSymmTwoDeriv₂ (N : ℕ) (i j k l : Fin N) : ℝ :=
  (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) -
    (if i = l then 1 else 0) * (if k = j then 1 else 0)

/-- Definitional unfolding of `elemSymmTwoDeriv₂ N i j k l`. -/
theorem elemSymmTwoDeriv₂_def (N : ℕ) (i j k l : Fin N) :
    elemSymmTwoDeriv₂ N i j k l =
      (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) -
        (if i = l then 1 else 0) * (if k = j then 1 else 0) := rfl

/-- Evaluation of $S_2^{ij,kl}$ on distinct diagonal pairs $(i, i)$ and $(j, j)$ ($i \ne j$). -/
theorem elemSymmTwoDeriv₂_diag_diag {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    elemSymmTwoDeriv₂ N i i j j = 1 := by
  simp [elemSymmTwoDeriv₂, hij, hij.symm]

/-- Evaluation of $S_2^{ij,kl}$ on transpose off-diagonal pairs $(i, j)$ and $(j, i)$
($i \ne j$). -/
theorem elemSymmTwoDeriv₂_offDiag {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    elemSymmTwoDeriv₂ N i j j i = -1 := by
  simp [elemSymmTwoDeriv₂, hij, hij.symm]

/-- Vanishing of $S_2^{ij,kl}$ when all four indices coincide. -/
@[simp]
theorem elemSymmTwoDeriv₂_self_self {N : ℕ} (i : Fin N) :
    elemSymmTwoDeriv₂ N i i i i = 0 := by
  simp [elemSymmTwoDeriv₂]

/-- Pair-exchange symmetry $S_2^{kl,ij} = S_2^{ij,kl}$ (Clairaut symmetry of mixed partials). -/
theorem elemSymmTwoDeriv₂_symm_pair {N : ℕ} (i j k l : Fin N) :
    elemSymmTwoDeriv₂ N k l i j = elemSymmTwoDeriv₂ N i j k l := by
  simp only [elemSymmTwoDeriv₂]
  ring

/-- Skew-symmetry of $S_2^{ij,kl}$ under swapping the first and third indices:
$S_2^{ij,kl} = -S_2^{kj,il}$. -/
theorem elemSymmTwoDeriv₂_skew_first_third {N : ℕ} (i j k l : Fin N) :
    elemSymmTwoDeriv₂ N i j k l = -elemSymmTwoDeriv₂ N k j i l := by
  simp only [elemSymmTwoDeriv₂]
  ring

/-- Skew-symmetry of $S_2^{ij,kl}$ under swapping the second and fourth indices:
$S_2^{ij,kl} = -S_2^{il,kj}$. -/
theorem elemSymmTwoDeriv₂_skew_second_fourth {N : ℕ} (i j k l : Fin N) :
    elemSymmTwoDeriv₂ N i j k l = -elemSymmTwoDeriv₂ N i l k j := by
  simp only [elemSymmTwoDeriv₂]
  ring

/-- Kulkarni–Nomizu / first Bianchi identity for $S_2^{ij,kl}$:
$S_2^{ij,kl} - S_2^{ij,lk} = S_2^{ik,jl}$. -/
theorem elemSymmTwoDeriv₂_sub_swap_last {N : ℕ} (i j k l : Fin N) :
    elemSymmTwoDeriv₂ N i j k l - elemSymmTwoDeriv₂ N i j l k = elemSymmTwoDeriv₂ N i k j l := by
  have h1 : (if l = k then (1 : ℝ) else 0) = if k = l then 1 else 0 := if_congr eq_comm rfl rfl
  have h2 : (if l = j then (1 : ℝ) else 0) = if j = l then 1 else 0 := if_congr eq_comm rfl rfl
  have h3 : (if k = j then (1 : ℝ) else 0) = if j = k then 1 else 0 := if_congr eq_comm rfl rfl
  simp only [elemSymmTwoDeriv₂, h1, h2, h3]
  ring

/-- Representation of the first derivative $S_2^{ij}(A)$ as the double contraction
$\sum_{k, l} S_2^{ij,kl} A_{kl}$. -/
theorem elemSymmTwoDeriv₁_eq_sum_deriv₂ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    elemSymmTwoDeriv₁ A i j =
      ∑ k : Fin N, ∑ l : Fin N, elemSymmTwoDeriv₂ N i j k l * A k l := by
  have h1 : 1 ≤ N := Nat.succ_le_of_lt i.pos
  simp only [elemSymmTwoDeriv₁, elemSymmMatrix_one h1, Matrix.trace, Matrix.diag,
    elemSymmTwoDeriv₂, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  have h1sum : ∑ k : Fin N, ∑ l : Fin N, (if k = l then (1 : ℝ) else 0) * A k l =
      ∑ k : Fin N, A k k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h2sum : ∑ k : Fin N, ∑ l : Fin N,
      (if i = l then (1 : ℝ) else 0) * ((if k = j then 1 else 0) * A k l) = A j i := by
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin N,
        ∑ k : Fin N, (if i = l then (1 : ℝ) else 0) * ((if k = j then 1 else 0) * A k l) =
          (if i = l then (1 : ℝ) else 0) * A j l := by
      intro l
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [hli.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [← Finset.mul_sum]
  rw [h1sum, h2sum, mul_comm]

/-- Exact entrywise chain rule for $t \mapsto S_2^{ij}(f(t))$:
$\frac{d}{dt}\big|_{t = t_0} S_2^{ij}(f(t)) = \sum_{k, l} S_2^{ij,kl}\,f'_{kl}$. -/
theorem hasDerivAt_elemSymmTwoDeriv₁ {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {f' : Matrix (Fin N) (Fin N) ℝ} {t₀ : ℝ}
    (hf : ∀ i j : Fin N, HasDerivAt (fun t ↦ f t i j) (f' i j) t₀) (i j : Fin N) :
    HasDerivAt (fun t ↦ elemSymmTwoDeriv₁ (f t) i j)
      (∑ k : Fin N, ∑ l : Fin N, elemSymmTwoDeriv₂ N i j k l * f' k l) t₀ := by
  have h1 : 1 ≤ N := Nat.succ_le_of_lt i.pos
  have hfun : (fun t ↦ elemSymmTwoDeriv₁ (f t) i j) =
      fun t ↦ (∑ k : Fin N, f t k k) * (if i = j then 1 else 0) - f t j i := by
    funext t
    simp [elemSymmTwoDeriv₁, elemSymmMatrix_one h1, Matrix.trace, Matrix.diag]
  rw [hfun]
  have hd : HasDerivAt
      (fun t ↦ (∑ k : Fin N, f t k k) * (if i = j then 1 else 0) - f t j i)
      ((∑ k : Fin N, f' k k) * (if i = j then 1 else 0) - f' j i) t₀ :=
    ((HasDerivAt.fun_sum fun k _ ↦ hf k k).mul_const _).sub (hf j i)
  refine hd.congr_deriv ?_
  rw [← elemSymmTwoDeriv₁_eq_sum_deriv₂ f' i j]
  simp [elemSymmTwoDeriv₁, elemSymmMatrix_one h1, Matrix.trace, Matrix.diag]

end SecondDerivative

end PaperLib.Matrix
