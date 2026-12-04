module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear Tensor Rank, Row-Wise Kronecker Products, and Perturbed Identity Rank Bounds

This module develops three foundational algebraic and linear-algebraic tools for matrix
complexity and low-rank approximation:

1. **Bilinear complexity of matrix multiplication** [BCS97, Blä13]: we define the bilinear
   tensor rank `R(⟨n₁, n₂, n₃⟩)` of the `n₁ × n₂ × n₃` matrix multiplication tensor and prove
   its exact invariance under all six permutations in `S₃`, together with the naive upper bound
   `n₁ * n₂ * n₃` and monotonicity.
2. **Row-wise Kronecker (face-splitting) product**: we define `PaperLib.Matrix.rowKronecker`
   and prove the Hadamard-factorization identity
   `(U₁ * V₁ᵀ) ⊙ (U₂ * V₂ᵀ) = (rowKronecker U₁ U₂) * (rowKronecker V₁ V₂)ᵀ`.
3. **Trace–rank–Frobenius inequality and perturbed-identity rank lower bounds**: we prove
   `(A.trace) ^ 2 ≤ A.rank * ∑ i, ∑ j, A i j ^ 2` for every real square matrix `A`, and deduce
   that any `n × n` real matrix approximating the identity within `1 / (2 n)` in entrywise
   max-norm has rank at least `n / 2` for `n ≥ 4`.

## Main definitions

* `PaperLib.Matrix.IsMatrixMulDecomp`: a rank-`r` bilinear tensor decomposition of `⟨n₁, n₂, n₃⟩`.
* `PaperLib.Matrix.matrixMulRank`: the minimum bilinear tensor rank `R(⟨n₁, n₂, n₃⟩)`.
* `PaperLib.Matrix.matrixMulCost`: total bilinear + I/O matrix multiplication complexity
  `matrixMulRank R n₁ n₂ n₃ + n₁ * n₂ + n₂ * n₃ + n₁ * n₃`.
* `PaperLib.Matrix.rowKronecker`: the row-wise Kronecker product `A ⊘ B` of matrices sharing a
  row index set.

## Main results

* `PaperLib.Matrix.IsMatrixMulDecomp.mul_eq`: a bilinear decomposition computes matrix products.
* `PaperLib.Matrix.matrixMulRank_cyclic`, `PaperLib.Matrix.matrixMulRank_transpose`,
  `PaperLib.Matrix.matrixMulCost_perm`: exact `S₃` permutation invariance of `matrixMulRank`
  and `matrixMulCost`.
* `PaperLib.Matrix.rowKronecker_mul_transpose`: `(U₁ * V₁ᵀ) ⊙ (U₂ * V₂ᵀ) = (U₁ ⊘ U₂) * (V₁ ⊘ V₂)ᵀ`.
* `PaperLib.Matrix.trace_sq_le_rank_mul_frobenius_sq`: `(A.trace) ^ 2 ≤ A.rank * ‖A‖_F ^ 2`.
* `PaperLib.Matrix.rank_ge_half_of_sub_one_abs_le`: entrywise `1 / (2 n)`-approximations of `I_n`
  have rank at least `n / 2` for `n ≥ 4`.

## References

* P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*,
  Grundlehren der mathematischen Wissenschaften, Vol. 315, Springer, 1997.
* M. Bläser, *Fast Matrix Multiplication*, Theory of Computing Graduate Surveys 5, pp. 1–60,
  2013.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Finset

/-! ### 1. Bilinear tensor rank of matrix multiplication -/

section BilinearRank

/-- A rank-`r` bilinear tensor decomposition of the `n₁ × n₂ × n₃` matrix multiplication tensor
`⟨n₁, n₂, n₃⟩ = ∑_{i,j,k} e_{i,j} ⊗ e_{j,k} ⊗ e_{k,i}` over a semiring `R`. -/
def IsMatrixMulDecomp (R : Type*) [Semiring R] (n₁ n₂ n₃ r : ℕ)
    (u : Fin r → Matrix (Fin n₁) (Fin n₂) R)
    (v : Fin r → Matrix (Fin n₂) (Fin n₃) R)
    (w : Fin r → Matrix (Fin n₃) (Fin n₁) R) : Prop :=
  ∀ (i₁ i₁' : Fin n₁) (i₂ i₂' : Fin n₂) (i₃ i₃' : Fin n₃),
    ∑ t : Fin r, u t i₁ i₂ * v t i₂' i₃ * w t i₃' i₁' =
      (if i₂ = i₂' then (1 : R) else 0) * (if i₃ = i₃' then 1 else 0) *
        (if i₁ = i₁' then 1 else 0)

/-- The bilinear tensor rank `R(⟨n₁, n₂, n₃⟩)` of `n₁ × n₂` by `n₂ × n₃` matrix
multiplication over `R`. -/
noncomputable def matrixMulRank (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ u v w, IsMatrixMulDecomp R n₁ n₂ n₃ r u v w}

/-- Total bilinear complexity plus input/output matrix sizes:
`matrixMulRank R n₁ n₂ n₃ + n₁ * n₂ + n₂ * n₃ + n₁ * n₃`. -/
noncomputable def matrixMulCost (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) : ℕ :=
  matrixMulRank R n₁ n₂ n₃ + n₁ * n₂ + n₂ * n₃ + n₁ * n₃

/-- Every bilinear decomposition of `⟨n₁, n₂, n₃⟩` evaluates the matrix product `A * B`
via `r` scalar multiplications of linear forms. -/
theorem IsMatrixMulDecomp.mul_eq {R : Type*} [CommSemiring R] {n₁ n₂ n₃ r : ℕ}
    {u : Fin r → Matrix (Fin n₁) (Fin n₂) R}
    {v : Fin r → Matrix (Fin n₂) (Fin n₃) R}
    {w : Fin r → Matrix (Fin n₃) (Fin n₁) R}
    (h : IsMatrixMulDecomp R n₁ n₂ n₃ r u v w)
    (A : Matrix (Fin n₁) (Fin n₂) R) (B : Matrix (Fin n₂) (Fin n₃) R)
    (i₁ : Fin n₁) (i₃ : Fin n₃) :
    (A * B) i₁ i₃ =
      ∑ t : Fin r,
        (∑ i, ∑ j, u t i j * A i j) * (∑ j', ∑ k, v t j' k * B j' k) * w t i₃ i₁ := by
  have h1 :
      ∑ t : Fin r,
        (∑ i, ∑ j, u t i j * A i j) * (∑ j', ∑ k, v t j' k * B j' k) * w t i₃ i₁ =
      ∑ i, ∑ j, ∑ j', ∑ k,
        A i j * B j' k * (∑ t : Fin r, u t i j * v t j' k * w t i₃ i₁) := by
    have hstep : ∀ t : Fin r,
        (∑ i, ∑ j, u t i j * A i j) * (∑ j', ∑ k, v t j' k * B j' k) * w t i₃ i₁ =
        ∑ i, ∑ j, ∑ j', ∑ k, A i j * B j' k * (u t i j * v t j' k * w t i₃ i₁) := fun t => by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [h1, Matrix.mul_apply]
  have h' : ∀ (i₁ i₁' : Fin n₁) (i₂ i₂' : Fin n₂) (i₃ i₃' : Fin n₃),
      ∑ t : Fin r, u t i₁ i₂ * v t i₂' i₃ * w t i₃' i₁' =
        (if i₂ = i₂' then (1 : R) else 0) * (if i₃ = i₃' then 1 else 0) *
          (if i₁ = i₁' then 1 else 0) := h
  simp_rw [h']
  symm
  calc
    ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ j' : Fin n₂, ∑ k : Fin n₃,
        A i j * B j' k *
          ((if j = j' then (1 : R) else 0) * (if k = i₃ then 1 else 0) *
            (if i = i₁ then 1 else 0))
      = ∑ i : Fin n₁, if i = i₁ then
          ∑ j : Fin n₂, ∑ j' : Fin n₂, if j' = j then
            ∑ k : Fin n₃, if k = i₃ then A i j * B j' k else 0
          else 0
        else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i = i₁
          · subst hi
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
            by_cases hj : j' = j
            · subst hj
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp_all
            · simp [Ne.symm hj, hj]
          · simp [hi]
    _ = ∑ j : Fin n₂, A i₁ j * B j i₃ := by
          simp [Finset.sum_ite_eq']

/-- Cyclic permutation `(u, v, w) ↦ (v, w, u)` preserves bilinear decompositions. -/
theorem IsMatrixMulDecomp.cyclic {R : Type*} [CommSemiring R] {n₁ n₂ n₃ r : ℕ}
    {u : Fin r → Matrix (Fin n₁) (Fin n₂) R}
    {v : Fin r → Matrix (Fin n₂) (Fin n₃) R}
    {w : Fin r → Matrix (Fin n₃) (Fin n₁) R}
    (h : IsMatrixMulDecomp R n₁ n₂ n₃ r u v w) :
    IsMatrixMulDecomp R n₂ n₃ n₁ r v w u := by
  intro i₂ i₂' i₃ i₃' i₁ i₁'
  calc ∑ t : Fin r, v t i₂ i₃ * w t i₃' i₁ * u t i₁' i₂'
      = ∑ t : Fin r, u t i₁' i₂' * v t i₂ i₃ * w t i₃' i₁ :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = (if i₂' = i₂ then (1 : R) else 0) * (if i₃ = i₃' then 1 else 0) *
          (if i₁' = i₁ then 1 else 0) := h i₁' i₁ i₂' i₂ i₃ i₃'
    _ = (if i₃ = i₃' then (1 : R) else 0) * (if i₁ = i₁' then 1 else 0) *
          (if i₂ = i₂' then 1 else 0) := by
        split_ifs <;> simp_all

/-- Transposition `(u, v, w) ↦ (vᵀ, uᵀ, wᵀ)` preserves bilinear decompositions. -/
theorem IsMatrixMulDecomp.transpose {R : Type*} [CommSemiring R] {n₁ n₂ n₃ r : ℕ}
    {u : Fin r → Matrix (Fin n₁) (Fin n₂) R}
    {v : Fin r → Matrix (Fin n₂) (Fin n₃) R}
    {w : Fin r → Matrix (Fin n₃) (Fin n₁) R}
    (h : IsMatrixMulDecomp R n₁ n₂ n₃ r u v w) :
    IsMatrixMulDecomp R n₃ n₂ n₁ r
      (fun t => (v t)ᵀ) (fun t => (u t)ᵀ) (fun t => (w t)ᵀ) := by
  intro i₃ i₃' i₂ i₂' i₁ i₁'
  calc ∑ t : Fin r, (v t)ᵀ i₃ i₂ * (u t)ᵀ i₂' i₁ * (w t)ᵀ i₁' i₃'
      = ∑ t : Fin r, u t i₁ i₂' * v t i₂ i₃ * w t i₃' i₁' :=
        Finset.sum_congr rfl fun t _ => by simp [Matrix.transpose_apply]; ring
    _ = (if i₂' = i₂ then (1 : R) else 0) * (if i₃ = i₃' then 1 else 0) *
          (if i₁ = i₁' then 1 else 0) := h i₁ i₁' i₂' i₂ i₃ i₃'
    _ = (if i₂ = i₂' then (1 : R) else 0) * (if i₁ = i₁' then 1 else 0) *
          (if i₃ = i₃' then 1 else 0) := by
        split_ifs <;> simp_all

/-- The naive triple-loop matrix multiplication gives a decomposition of rank `n₁ * n₂ * n₃`. -/
theorem exists_isMatrixMulDecomp_naive (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) :
    ∃ u v w, IsMatrixMulDecomp R n₁ n₂ n₃ (n₁ * n₂ * n₃) u v w := by
  let e : Fin (n₁ * n₂ * n₃) ≃ Fin n₁ × Fin n₂ × Fin n₃ :=
    (finCongr (by simp [Fintype.card_prod, mul_assoc])).trans
      (Fintype.equivFin (Fin n₁ × Fin n₂ × Fin n₃)).symm
  let e' : Fin n₁ × Fin n₂ × Fin n₃ ≃ Fin (n₁ * n₂ * n₃) := e.symm
  refine ⟨fun t i j => if (e t).1 = i ∧ (e t).2.1 = j then 1 else 0,
    fun t j k => if (e t).2.1 = j ∧ (e t).2.2 = k then 1 else 0,
    fun t k i => if (e t).2.2 = k ∧ (e t).1 = i then 1 else 0, ?_⟩
  intro i₁ i₁' i₂ i₂' i₃ i₃'
  rw [← e'.sum_comp]
  simp only [e', Equiv.apply_symm_apply]
  have hterm : ∀ p : Fin n₁ × Fin n₂ × Fin n₃,
      (if p.1 = i₁ ∧ p.2.1 = i₂ then (1 : R) else 0) *
        (if p.2.1 = i₂' ∧ p.2.2 = i₃ then 1 else 0) *
        (if p.2.2 = i₃' ∧ p.1 = i₁' then 1 else 0) =
      if p = (i₁, i₂, i₃) then
        (if i₂ = i₂' then (1 : R) else 0) * (if i₃ = i₃' then 1 else 0) *
          (if i₁ = i₁' then 1 else 0)
      else 0 := by
    rintro ⟨a, b, c⟩
    by_cases h1 : a = i₁ <;> by_cases h2 : b = i₂ <;> by_cases h3 : c = i₃ <;>
      by_cases h1' : i₁ = i₁' <;> by_cases h2' : i₂ = i₂' <;> by_cases h3' : i₃ = i₃' <;>
      simp_all
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (i₁, i₂, i₃)]
  simp

/-- The bilinear tensor rank is bounded above by the naive rank `n₁ * n₂ * n₃`. -/
theorem matrixMulRank_le_mul (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) :
    matrixMulRank R n₁ n₂ n₃ ≤ n₁ * n₂ * n₃ :=
  Nat.sInf_le (exists_isMatrixMulDecomp_naive R n₁ n₂ n₃)

/-- `matrixMulRank R n₁ n₂ n₃` is invariant under cyclic permutation of dimensions. -/
theorem matrixMulRank_cyclic (R : Type*) [CommSemiring R] (n₁ n₂ n₃ : ℕ) :
    matrixMulRank R n₁ n₂ n₃ = matrixMulRank R n₂ n₃ n₁ := by
  have hle : ∀ a b c : ℕ, matrixMulRank R b c a ≤ matrixMulRank R a b c := fun a b c => by
    unfold matrixMulRank
    refine le_csInf (⟨_, exists_isMatrixMulDecomp_naive R a b c⟩) ?_
    rintro r ⟨u, v, w, h⟩
    exact Nat.sInf_le ⟨v, w, u, h.cyclic⟩
  exact le_antisymm ((hle n₃ n₁ n₂).trans (hle n₂ n₃ n₁)) (hle n₁ n₂ n₃)

/-- `matrixMulRank R n₁ n₂ n₃` is invariant under reversing the first and third dimensions. -/
theorem matrixMulRank_transpose (R : Type*) [CommSemiring R] (n₁ n₂ n₃ : ℕ) :
    matrixMulRank R n₁ n₂ n₃ = matrixMulRank R n₃ n₂ n₁ := by
  have hle : ∀ a b c : ℕ, matrixMulRank R c b a ≤ matrixMulRank R a b c := fun a b c => by
    unfold matrixMulRank
    refine le_csInf (⟨_, exists_isMatrixMulDecomp_naive R a b c⟩) ?_
    rintro r ⟨u, v, w, h⟩
    exact Nat.sInf_le ⟨_, _, _, h.transpose⟩
  exact le_antisymm (hle n₃ n₂ n₁) (hle n₁ n₂ n₃)

/-- Exact `S₃` permutation invariance of `matrixMulRank` [BCS97, Blä13]. -/
theorem matrixMulRank_perm (R : Type*) [CommSemiring R] (n₁ n₂ n₃ : ℕ) :
    matrixMulRank R n₁ n₂ n₃ = matrixMulRank R n₁ n₃ n₂ ∧
    matrixMulRank R n₁ n₂ n₃ = matrixMulRank R n₂ n₁ n₃ ∧
    matrixMulRank R n₁ n₂ n₃ = matrixMulRank R n₂ n₃ n₁ ∧
    matrixMulRank R n₁ n₂ n₃ = matrixMulRank R n₃ n₁ n₂ ∧
    matrixMulRank R n₁ n₂ n₃ = matrixMulRank R n₃ n₂ n₁ := by
  have hc1 := matrixMulRank_cyclic R n₁ n₂ n₃
  have hc2 := matrixMulRank_cyclic R n₂ n₃ n₁
  have ht1 := matrixMulRank_transpose R n₁ n₂ n₃
  have ht2 := matrixMulRank_transpose R n₂ n₃ n₁
  have ht3 := matrixMulRank_transpose R n₃ n₁ n₂
  exact ⟨by rw [hc1, ht2], by rw [hc1, hc2, ht3], hc1, by rw [hc1, hc2], ht1⟩

/-- Exact `S₃` permutation invariance of total matrix multiplication cost `matrixMulCost`
[BCS97, Blä13]. -/
theorem matrixMulCost_perm (R : Type*) [CommSemiring R] (n₁ n₂ n₃ : ℕ) :
    matrixMulCost R n₁ n₂ n₃ = matrixMulCost R n₁ n₃ n₂ ∧
    matrixMulCost R n₁ n₂ n₃ = matrixMulCost R n₂ n₁ n₃ ∧
    matrixMulCost R n₁ n₂ n₃ = matrixMulCost R n₂ n₃ n₁ ∧
    matrixMulCost R n₁ n₂ n₃ = matrixMulCost R n₃ n₁ n₂ ∧
    matrixMulCost R n₁ n₂ n₃ = matrixMulCost R n₃ n₂ n₁ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := matrixMulRank_perm R n₁ n₂ n₃
  simp only [matrixMulCost]
  refine ⟨by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring, by rw [h4]; ring,
    by rw [h5]; ring⟩

/-- Naive upper bound on total matrix multiplication cost. -/
theorem matrixMulCost_le (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) :
    matrixMulCost R n₁ n₂ n₃ ≤ n₁ * n₂ * n₃ + n₁ * n₂ + n₂ * n₃ + n₁ * n₃ := by
  unfold matrixMulCost
  have := matrixMulRank_le_mul R n₁ n₂ n₃
  omega

/-- Lower bounds on `matrixMulCost` by each input/output matrix size. -/
theorem mul_le_matrixMulCost (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) :
    n₁ * n₂ ≤ matrixMulCost R n₁ n₂ n₃ ∧
    n₂ * n₃ ≤ matrixMulCost R n₁ n₂ n₃ ∧
    n₁ * n₃ ≤ matrixMulCost R n₁ n₂ n₃ := by
  unfold matrixMulCost
  omega

end BilinearRank

/-! ### 2. Row-wise Kronecker (face-splitting) product -/

section RowKronecker

variable {m k₁ k₂ R : Type*}

/-- The row-wise Kronecker (face-splitting) product `A ⊘ B` of matrices `A : Matrix m k₁ R`
and `B : Matrix m k₂ R`: `(A ⊘ B) i (a, b) = A i a * B i b`. -/
def rowKronecker [Mul R] (A : Matrix m k₁ R) (B : Matrix m k₂ R) : Matrix m (k₁ × k₂) R :=
  Matrix.of fun i p => A i p.1 * B i p.2

/-- Entry formula for the row-wise Kronecker product. -/
@[simp] theorem rowKronecker_apply [Mul R] (A : Matrix m k₁ R) (B : Matrix m k₂ R)
    (i : m) (p : k₁ × k₂) : rowKronecker A B i p = A i p.1 * B i p.2 := by
  rfl

/-- **Hadamard–row-wise Kronecker factorization**:
`(U₁ * V₁ᵀ) ⊙ (U₂ * V₂ᵀ) = (rowKronecker U₁ U₂) * (rowKronecker V₁ V₂)ᵀ`. -/
theorem rowKronecker_mul_transpose [CommSemiring R] [Fintype k₁] [Fintype k₂] {n : Type*}
    (U₁ : Matrix m k₁ R) (V₁ : Matrix n k₁ R) (U₂ : Matrix m k₂ R) (V₂ : Matrix n k₂ R) :
    (U₁ * V₁ᵀ) ⊙ (U₂ * V₂ᵀ) = (rowKronecker U₁ U₂) * (rowKronecker V₁ V₂)ᵀ := by
  ext i j
  rw [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by
    simp only [Matrix.transpose_apply, rowKronecker_apply]; ring

end RowKronecker

/-! ### 3. Trace–rank–Frobenius inequality and perturbed-identity rank lower bound -/

section TraceRankFrobenius

/-- **Trace–rank–Frobenius inequality**: for every real `n × n` matrix `A`,
`(A.trace) ^ 2 ≤ A.rank * ∑ i, ∑ j, A i j ^ 2`. -/
theorem trace_sq_le_rank_mul_frobenius_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ^ 2 ≤ (A.rank : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (LinearMap.range A.mulVecLin).comap e.toLinearMap
  have hfin : Module.finrank ℝ S = A.rank := by
    rw [Matrix.rank, LinearEquiv.finrank_eq (e.submoduleMap S)]
    dsimp only [S]
    rw [Submodule.map_comap_eq_of_surjective e.surjective]
  let b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  let u : Fin (Module.finrank ℝ S) → EuclideanSpace ℝ (Fin n) := fun t => (b t : _)
  let col : Fin n → EuclideanSpace ℝ (Fin n) := fun j => e.symm (fun i => A i j)
  have hcol_mem : ∀ j : Fin n, col j ∈ S := by
    intro j
    change e (col j) ∈ LinearMap.range A.mulVecLin
    refine ⟨Pi.single j (1 : ℝ), ?_⟩
    ext i
    simp [col, e, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcol_repr : ∀ j : Fin n,
      (⟨col j, hcol_mem j⟩ : S) = ∑ t, inner ℝ (b t) ⟨col j, hcol_mem j⟩ • b t :=
    fun j => (b.sum_repr' ⟨col j, hcol_mem j⟩).symm
  have htrace : A.trace =
      ∑ t : Fin (Module.finrank ℝ S), ∑ j : Fin n,
        (u t).ofLp j * inner ℝ (u t) (col j) := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply]
    have hdiag : A j j = inner ℝ (EuclideanSpace.single j (1 : ℝ)) (col j) := by
      simp [col, e, EuclideanSpace.inner_single_left]
    rw [hdiag]
    have hsub : (col j) = ∑ t, inner ℝ (u t) (col j) • u t := by
      have := congrArg (Subtype.val : S → EuclideanSpace ℝ (Fin n)) (hcol_repr j)
      simpa [u, Submodule.coe_sum, Submodule.coe_smul] using this
    conv_lhs => rw [hsub]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [inner_smul_right, EuclideanSpace.inner_single_left, mul_comm]
  have hcs :
      (∑ p : Fin (Module.finrank ℝ S) × Fin n, (u p.1).ofLp p.2 * inner ℝ (u p.1) (col p.2)) ^ 2 ≤
      (∑ p : Fin (Module.finrank ℝ S) × Fin n, (u p.1).ofLp p.2 ^ 2) *
        (∑ p : Fin (Module.finrank ℝ S) × Fin n, inner ℝ (u p.1) (col p.2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hnorm_u : (∑ p : Fin (Module.finrank ℝ S) × Fin n, (u p.1).ofLp p.2 ^ 2) =
      (A.rank : ℝ) := by
    rw [Fintype.sum_prod_type, ← hfin]
    have h1 : ∀ t : Fin (Module.finrank ℝ S), ∑ j : Fin n, (u t).ofLp j ^ 2 = 1 := fun t => by
      have hn : ‖u t‖ = 1 := by
        change ‖(b t : S)‖ = 1
        exact b.orthonormal.1 t
      have hsq : ‖u t‖ ^ 2 = ∑ j : Fin n, (u t).ofLp j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hn, one_pow] at hsq
      exact hsq.symm
    simp [h1]
  have hnorm_v : (∑ p : Fin (Module.finrank ℝ S) × Fin n, inner ℝ (u p.1) (col p.2) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcol_sq : ∀ j : Fin n,
        ∑ t : Fin (Module.finrank ℝ S), inner ℝ (u t) (col j) ^ 2 =
          ∑ i : Fin n, A i j ^ 2 := fun j => by
      have hparseval : ∑ t : Fin (Module.finrank ℝ S), ‖inner ℝ (b t) ⟨col j, hcol_mem j⟩‖ ^ 2 =
          ‖(⟨col j, hcol_mem j⟩ : S)‖ ^ 2 := b.sum_sq_norm_inner_right ⟨col j, hcol_mem j⟩
      have hlhs : ∑ t : Fin (Module.finrank ℝ S), inner ℝ (u t) (col j) ^ 2 =
          ∑ t : Fin (Module.finrank ℝ S), ‖inner ℝ (b t) ⟨col j, hcol_mem j⟩‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      have hrhs : ‖(⟨col j, hcol_mem j⟩ : S)‖ ^ 2 = ∑ i : Fin n, A i j ^ 2 := by
        change ‖col j‖ ^ 2 = _
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      linarith
    simp_rw [hcol_sq]
    rw [Finset.sum_comm]
  rw [htrace]
  calc (∑ t : Fin (Module.finrank ℝ S), ∑ j : Fin n, (u t).ofLp j * inner ℝ (u t) (col j)) ^ 2
      = (∑ p : Fin (Module.finrank ℝ S) × Fin n,
          (u p.1).ofLp p.2 * inner ℝ (u p.1) (col p.2)) ^ 2 := by
        rw [Fintype.sum_prod_type]
    _ ≤ (∑ p : Fin (Module.finrank ℝ S) × Fin n, (u p.1).ofLp p.2 ^ 2) *
          (∑ p : Fin (Module.finrank ℝ S) × Fin n, inner ℝ (u p.1) (col p.2) ^ 2) := hcs
    _ = (A.rank : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by rw [hnorm_u, hnorm_v]

/-- **Perturbed-identity rank lower bound**: any real `n × n` matrix (`n ≥ 4`) whose entries
differ from the identity matrix `1` by at most `1 / (2 n)` has rank at least `n / 2`
(in fact `n < 2 * N.rank`). -/
theorem rank_ge_half_of_sub_one_abs_le {n : ℕ} (hn : 4 ≤ n) (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ i j : Fin n, |N i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 / (2 * (n : ℝ))) :
    n / 2 ≤ N.rank := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have htr : (n : ℝ) - 1 / 2 ≤ N.trace := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin n, 1 - 1 / (2 * (n : ℝ)) ≤ N i i := fun i => by
      have hi := hN i i
      simp only [Matrix.one_apply_eq] at hi
      linarith [(abs_le.mp hi).1]
    calc (n : ℝ) - 1 / 2 = ∑ _i : Fin n, (1 - 1 / (2 * (n : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ ∑ i : Fin n, N i i := Finset.sum_le_sum fun i _ => hdiag i
  have hfrob : ∑ i : Fin n, ∑ j : Fin n, N i j ^ 2 ≤ (n : ℝ) + 5 / 4 := by
    have hrow : ∀ i : Fin n,
        ∑ j : Fin n, N i j ^ 2 ≤
          (1 + 1 / (2 * (n : ℝ))) ^ 2 + (n - 1) * (1 / (2 * (n : ℝ))) ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : N i i ^ 2 ≤ (1 + 1 / (2 * (n : ℝ))) ^ 2 := by
        have hi := hN i i
        simp only [Matrix.one_apply_eq] at hi
        have habs := abs_le.mp hi
        nlinarith
      have hoff : ∑ j ∈ Finset.univ.erase i, N i j ^ 2 ≤
          ((n : ℝ) - 1) * (1 / (2 * (n : ℝ))) ^ 2 := by
        have hterm : ∀ j ∈ Finset.univ.erase i, N i j ^ 2 ≤ (1 / (2 * (n : ℝ))) ^ 2 := by
          intro j hj
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hij := hN i j
          simp only [Matrix.one_apply_ne hne, sub_zero] at hij
          have habs := abs_le.mp hij
          nlinarith
        calc ∑ j ∈ Finset.univ.erase i, N i j ^ 2
            ≤ ∑ _j ∈ Finset.univ.erase i, (1 / (2 * (n : ℝ))) ^ 2 :=
              Finset.sum_le_sum hterm
          _ = ((n : ℝ) - 1) * (1 / (2 * (n : ℝ))) ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega),
                Nat.cast_one]
      linarith
    calc ∑ i : Fin n, ∑ j : Fin n, N i j ^ 2
        ≤ ∑ _i : Fin n,
            ((1 + 1 / (2 * (n : ℝ))) ^ 2 + ((n : ℝ) - 1) * (1 / (2 * (n : ℝ))) ^ 2) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (n : ℝ) *
            ((1 + 1 / (2 * (n : ℝ))) ^ 2 + ((n : ℝ) - 1) * (1 / (2 * (n : ℝ))) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) + 1 + 1 / 4 := by field_simp; ring
      _ = (n : ℝ) + 5 / 4 := by ring
  have hcs := trace_sq_le_rank_mul_frobenius_sq N
  have hsq : ((n : ℝ) - 1 / 2) ^ 2 ≤ N.trace ^ 2 := by nlinarith
  have hrank_prod : ((n : ℝ) - 1 / 2) ^ 2 ≤ (N.rank : ℝ) * ((n : ℝ) + 5 / 4) :=
    hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hfrob (Nat.cast_nonneg _)))
  have hstrict : ((n : ℝ) / 2) * ((n : ℝ) + 5 / 4) < ((n : ℝ) - 1 / 2) ^ 2 := by nlinarith
  have hgt : (n : ℝ) / 2 < (N.rank : ℝ) := by nlinarith
  have h2 : (n : ℝ) < 2 * (N.rank : ℝ) := by linarith
  have hnat : n < 2 * N.rank := by exact_mod_cast h2
  omega

end TraceRankFrobenius

-- Private sanity witnesses (never exported publicly)
example : matrixMulRank ℝ 1 1 1 ≤ 1 := matrixMulRank_le_mul ℝ 1 1 1

example : 2 ≤ (1 : Matrix (Fin 4) (Fin 4) ℝ).rank :=
  rank_ge_half_of_sub_one_abs_le (n := 4) (by decide) 1 (fun i j => by simp)

end PaperLib.Matrix
