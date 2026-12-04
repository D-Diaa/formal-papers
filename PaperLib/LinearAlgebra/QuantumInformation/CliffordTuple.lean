/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Recursive Clifford Tuples and Positive-Semidefinite Matrix Embeddings

This module develops the recursive families of pairwise anticommuting Hermitian unitary matrices
(`QuantumInformation.cliffordTuple`), their top-left zero-padded block embeddings into arbitrary
larger matrix dimensions (`QuantumInformation.submatrixPad` and
`QuantumInformation.embeddedCliffordTuple`), and the associated Euclidean-norm
positive-semidefiniteness inequalities, all unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `QuantumInformation.cliffordTuple`: recursive $(2k + 1)$-tuple of $2^k \times 2^k$ complex
  Clifford matrices starting from $F_0^{(0)} = [1]$.
- `QuantumInformation.submatrixPad`: top-left $m \times m$ zero-padded block embedding into
  $d \times d$ matrices for $m \le d$.
- `QuantumInformation.embeddedCliffordTuple`: zero-padded embedding of $g$ Clifford generators
  into $d \times d$ matrices for $d \ge 2^{\lfloor g / 2 \rfloor}$.

## Main results

- `QuantumInformation.cliffordTuple_zero`, `QuantumInformation.isHermitian_cliffordTuple`,
  `QuantumInformation.cliffordTuple_mul_self`, `QuantumInformation.cliffordTuple_sq`,
  `QuantumInformation.cliffordTuple_mem_unitaryGroup`, `QuantumInformation.cliffordTuple_anticomm`,
  `QuantumInformation.trace_cliffordTuple_succ`, `QuantumInformation.sum_smul_cliffordTuple_sq`:
  base case, Hermiticity, involutive unitarity, pairwise anticommutation, tracelessness for
  $k \ge 1$, and Clifford sphere identity
  $\bigl(\sum_i c_i F_i^{(k)}\bigr)^2 = \bigl(\sum_i c_i^2\bigr) I_{2^k}$.
- `QuantumInformation.submatrixPad_def`, `QuantumInformation.submatrixPad_apply`,
  `QuantumInformation.submatrixPad_apply_castLE`, `QuantumInformation.submatrixPad_zero`,
  `QuantumInformation.submatrixPad_add`, `QuantumInformation.submatrixPad_sub`,
  `QuantumInformation.submatrixPad_neg`, `QuantumInformation.submatrixPad_smul`,
  `QuantumInformation.submatrixPad_sum`, `QuantumInformation.isHermitian_submatrixPad`,
  `QuantumInformation.submatrixPad_mul`, `QuantumInformation.trace_submatrixPad`: algebraic,
  Hermiticity, and trace preservation laws for top-left zero-padded block embeddings.
- `QuantumInformation.embeddedCliffordTuple_def`, `QuantumInformation.embeddedCliffordTuple_apply`,
  `QuantumInformation.isHermitian_embeddedCliffordTuple`,
  `QuantumInformation.embeddedCliffordTuple_mul_self`,
  `QuantumInformation.embeddedCliffordTuple_sq`,
  `QuantumInformation.embeddedCliffordTuple_anticomm`,
  `QuantumInformation.trace_embeddedCliffordTuple_mul_self`,
  `QuantumInformation.sum_smul_embeddedCliffordTuple_sq`: Hermiticity, projection-square,
  anticommutation, trace, and sphere identity for embedded Clifford generators.
- `QuantumInformation.posSemidef_sqrt_sum_sq_smul_one_sub_sum_embeddedCliffordTuple`,
  `QuantumInformation.posSemidef_sqrt_sum_sq_smul_one_add_sum_embeddedCliffordTuple`:
  positive semidefiniteness of $\|c\|_2 I_d \mp \sum_{i=0}^{g-1} c_i E_i$ for all
  $c \in \mathbb{R}^g$.

## References

- R. Brauer and H. Weyl, *Spinors in $n$ Dimensions*, Amer. J. Math. (1935),
  `doi:10.2307/2371218`.
- B. S. Tsirel'son, *Quantum analogues of the Bell inequalities. The case of two spatially
  separated domains*, J. Soviet Math. (1987), `doi:10.1007/bf01663472`.
-/

public section

open scoped ComplexOrder Kronecker Matrix

namespace QuantumInformation

section CliffordFamily

private def cliffordEquiv (k : ℕ) : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private def cliffordStep (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  (A ⊗ₖ B).reindex (cliffordEquiv k) (cliffordEquiv k)

private lemma cliffordStep_isHermitian {k : ℕ}
    {A : Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (cliffordStep k A B).IsHermitian := by
  refine Matrix.IsHermitian.reindex ?_ (cliffordEquiv k)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

private lemma cliffordStep_mul (k : ℕ)
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (B₁ B₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    cliffordStep k A₁ B₁ * cliffordStep k A₂ B₂ =
      cliffordStep k (A₁ * A₂) (B₁ * B₂) := by
  simp only [cliffordStep, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.mul_kronecker_mul]

private lemma cliffordStep_one_one (k : ℕ) :
    cliffordStep k (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) = 1 := by
  simp only [cliffordStep, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

private lemma cliffordStep_zero_left (k : ℕ) (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    cliffordStep k (0 : Matrix (Fin 2) (Fin 2) ℂ) B = 0 := by
  ext i j
  simp [cliffordStep]

private lemma cliffordStep_zero_right (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    cliffordStep k A (0 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) = 0 := by
  ext i j
  simp [cliffordStep]

private lemma cliffordStep_add_left (k : ℕ)
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    cliffordStep k (A₁ + A₂) B = cliffordStep k A₁ B + cliffordStep k A₂ B := by
  ext i j
  simp [cliffordStep, add_mul]

private lemma cliffordStep_add_right (k : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B₁ B₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    cliffordStep k A (B₁ + B₂) = cliffordStep k A B₁ + cliffordStep k A B₂ := by
  ext i j
  simp [cliffordStep, mul_add]

private lemma cliffordStep_trace (k : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (cliffordStep k A B).trace = A.trace * B.trace := by
  simp only [cliffordStep, Matrix.trace, Matrix.diag, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [Fintype.sum_equiv (cliffordEquiv k).symm
    (fun i ↦ (A ⊗ₖ B) ((cliffordEquiv k).symm i) ((cliffordEquiv k).symm i))
    (fun x ↦ (A ⊗ₖ B) x x) fun _ ↦ rfl]
  exact Matrix.trace_kronecker A B

private lemma cliffordStep_anticomm_left {k : ℕ}
    {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ}
    {B₁ B₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hA : A₁ * A₂ + A₂ * A₁ = 0) (hB : B₁ * B₂ = B₂ * B₁) :
    cliffordStep k A₁ B₁ * cliffordStep k A₂ B₂ +
      cliffordStep k A₂ B₂ * cliffordStep k A₁ B₁ = 0 := by
  rw [cliffordStep_mul, cliffordStep_mul, ← hB, ← cliffordStep_add_left, hA,
    cliffordStep_zero_left]

private lemma cliffordStep_anticomm_right {k : ℕ}
    {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ}
    {B₁ B₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hA : A₁ * A₂ = A₂ * A₁) (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    cliffordStep k A₁ B₁ * cliffordStep k A₂ B₂ +
      cliffordStep k A₂ B₂ * cliffordStep k A₁ B₁ = 0 := by
  rw [cliffordStep_mul, cliffordStep_mul, ← hA, ← cliffordStep_add_right, hB,
    cliffordStep_zero_right]

private lemma pauliXMat_complex_isHermitian :
    (pauliXMat.map Complex.ofReal).IsHermitian :=
  pauliXMat_isHermitian.map Complex.ofReal fun x ↦ by simp

private lemma pauliZMat_complex_isHermitian :
    (pauliZMat.map Complex.ofReal).IsHermitian :=
  pauliZMat_isHermitian.map Complex.ofReal fun x ↦ by simp

private lemma map_ofReal_mul (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma trace_map_ofReal (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X.map Complex.ofReal).trace = (X.trace : ℂ) := by
  simp [Matrix.trace]

private lemma pauliXMat_complex_mul_self :
    pauliXMat.map Complex.ofReal * pauliXMat.map Complex.ofReal = 1 := by
  rw [map_ofReal_mul, pauliXMat_mul_self]
  simp [Matrix.map_one]

private lemma pauliZMat_complex_mul_self :
    pauliZMat.map Complex.ofReal * pauliZMat.map Complex.ofReal = 1 := by
  rw [map_ofReal_mul, pauliZMat_mul_self]
  simp [Matrix.map_one]

private lemma pauliXMat_complex_anticomm_pauliZMat_complex :
    pauliXMat.map Complex.ofReal * pauliZMat.map Complex.ofReal +
      pauliZMat.map Complex.ofReal * pauliXMat.map Complex.ofReal = 0 := by
  rw [map_ofReal_mul, map_ofReal_mul]
  ext i j
  have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M i j : ℂ))
    pauliXMat_mul_pauliZMat_add_pauliZMat_mul_pauliXMat
  simpa using h

/-- The recursive family of $(2k + 1)$ complex $2^k \times 2^k$ Clifford matrices
$F_i^{(k)}$ ($0 \le i < 2k + 1$), defined by $F_0^{(0)} = [1]$,
$F_i^{(k+1)} = \sigma_X \otimes F_i^{(k)}$ for $0 \le i < 2k + 1$,
$F_{2k+1}^{(k+1)} = \sigma_Y \otimes I_{2^k}$, and
$F_{2k+2}^{(k+1)} = \sigma_Z \otimes I_{2^k}$. -/
@[expose]
noncomputable def cliffordTuple :
    (k : ℕ) → Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
  | 0, _ => 1
  | k + 1, i =>
    let e : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) := finProdFinEquiv.trans (finCongr (by ring))
    if hi : (i : ℕ) < 2 * k + 1 then
      (pauliXMat.map Complex.ofReal ⊗ₖ cliffordTuple k ⟨i, hi⟩).reindex e e
    else if (i : ℕ) = 2 * k + 1 then
      (pauliYMat ⊗ₖ (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)).reindex e e
    else
      (pauliZMat.map Complex.ofReal ⊗ₖ (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)).reindex e e

/-- At $k = 0$, the unique Clifford generator is the $1 \times 1$ identity matrix. -/
@[simp]
lemma cliffordTuple_zero (i : Fin 1) :
    cliffordTuple 0 i = (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  rfl

private lemma cliffordTuple_succ_castLE (k : ℕ) (i : Fin (2 * k + 1)) :
    cliffordTuple (k + 1) (Fin.castLE (by omega) i) =
      cliffordStep k (pauliXMat.map Complex.ofReal) (cliffordTuple k i) := by
  simp [cliffordTuple, cliffordStep, cliffordEquiv, i.isLt]

private lemma cliffordTuple_succ_penultimate (k : ℕ) :
    cliffordTuple (k + 1) ⟨2 * k + 1, by omega⟩ = cliffordStep k pauliYMat 1 := by
  simp [cliffordTuple, cliffordStep, cliffordEquiv]

private lemma cliffordTuple_succ_last (k : ℕ) :
    cliffordTuple (k + 1) ⟨2 * k + 2, by omega⟩ =
      cliffordStep k (pauliZMat.map Complex.ofReal) 1 := by
  simp [cliffordTuple, cliffordStep, cliffordEquiv]

private inductive CliffordIdx (k : ℕ) : Fin (2 * (k + 1) + 1) → Type
  | prev (i : Fin (2 * k + 1)) : CliffordIdx k (Fin.castLE (by omega) i)
  | penultimate : CliffordIdx k ⟨2 * k + 1, by omega⟩
  | last : CliffordIdx k ⟨2 * k + 2, by omega⟩

private def cliffordIdxCases {k : ℕ} (i : Fin (2 * (k + 1) + 1)) : CliffordIdx k i :=
  if hi : (i : ℕ) < 2 * k + 1 then
    have h : Fin.castLE (by omega) ⟨i, hi⟩ = i := Fin.ext rfl
    h ▸ CliffordIdx.prev ⟨i, hi⟩
  else if hi1 : (i : ℕ) = 2 * k + 1 then
    have h : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) = i := Fin.ext hi1.symm
    h ▸ CliffordIdx.penultimate
  else
    have hi2 : 2 * k + 2 = (i : ℕ) := by omega
    have h : (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) = i := Fin.ext hi2
    h ▸ CliffordIdx.last

/-- Every matrix in `cliffordTuple k` is Hermitian ($F_i^{(k)\dagger} = F_i^{(k)}$). -/
theorem isHermitian_cliffordTuple (k : ℕ) (i : Fin (2 * k + 1)) :
    (cliffordTuple k i).IsHermitian := by
  induction k with
  | zero =>
    rw [cliffordTuple_zero]
    exact Matrix.isHermitian_one
  | succ k ih =>
    cases cliffordIdxCases i with
    | prev i₀ =>
      rw [cliffordTuple_succ_castLE]
      exact cliffordStep_isHermitian pauliXMat_complex_isHermitian (ih i₀)
    | penultimate =>
      rw [cliffordTuple_succ_penultimate]
      exact cliffordStep_isHermitian pauliYMat_isHermitian Matrix.isHermitian_one
    | last =>
      rw [cliffordTuple_succ_last]
      exact cliffordStep_isHermitian pauliZMat_complex_isHermitian Matrix.isHermitian_one

/-- Every matrix in `cliffordTuple k` is an involution ($(F_i^{(k)})^2 = I_{2^k}$). -/
@[simp]
theorem cliffordTuple_mul_self (k : ℕ) (i : Fin (2 * k + 1)) :
    cliffordTuple k i * cliffordTuple k i = 1 := by
  induction k with
  | zero =>
    rw [cliffordTuple_zero, mul_one]
  | succ k ih =>
    cases cliffordIdxCases i with
    | prev i₀ =>
      rw [cliffordTuple_succ_castLE, cliffordStep_mul, pauliXMat_complex_mul_self,
        ih i₀, cliffordStep_one_one]
    | penultimate =>
      rw [cliffordTuple_succ_penultimate, cliffordStep_mul, pauliYMat_mul_self, mul_one,
        cliffordStep_one_one]
    | last =>
      rw [cliffordTuple_succ_last, cliffordStep_mul, pauliZMat_complex_mul_self, mul_one,
        cliffordStep_one_one]

/-- The square of every matrix in `cliffordTuple k` equals the identity matrix. -/
theorem cliffordTuple_sq (k : ℕ) (i : Fin (2 * k + 1)) :
    cliffordTuple k i ^ 2 = 1 := by
  rw [sq, cliffordTuple_mul_self]

/-- Every matrix in `cliffordTuple k` belongs to the unitary group $\mathrm{U}(2^k)$. -/
theorem cliffordTuple_mem_unitaryGroup (k : ℕ) (i : Fin (2 * k + 1)) :
    cliffordTuple k i ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (isHermitian_cliffordTuple k i).eq, cliffordTuple_mul_self]

/-- Distinct generators in `cliffordTuple k` anticommute:
$F_i^{(k)} F_j^{(k)} + F_j^{(k)} F_i^{(k)} = 0$ for $i \ne j$. -/
theorem cliffordTuple_anticomm (k : ℕ) {i j : Fin (2 * k + 1)} (hij : i ≠ j) :
    cliffordTuple k i * cliffordTuple k j + cliffordTuple k j * cliffordTuple k i = 0 := by
  induction k with
  | zero =>
    exact absurd (Fin.ext (by omega)) hij
  | succ k ih =>
    cases cliffordIdxCases i <;> cases cliffordIdxCases j
    · rename_i i₀ j₀
      have hij' : i₀ ≠ j₀ := fun h ↦ hij (congrArg (Fin.castLE _) h)
      rw [cliffordTuple_succ_castLE, cliffordTuple_succ_castLE]
      exact cliffordStep_anticomm_right rfl (ih hij')
    · rw [cliffordTuple_succ_castLE, cliffordTuple_succ_penultimate]
      exact cliffordStep_anticomm_left
        pauliXMat_map_mul_pauliYMat_add_pauliYMat_mul_pauliXMat_map (by simp)
    · rw [cliffordTuple_succ_castLE, cliffordTuple_succ_last]
      exact cliffordStep_anticomm_left pauliXMat_complex_anticomm_pauliZMat_complex (by simp)
    · rw [cliffordTuple_succ_penultimate, cliffordTuple_succ_castLE]
      exact cliffordStep_anticomm_left
        (by rw [add_comm]; exact pauliXMat_map_mul_pauliYMat_add_pauliYMat_mul_pauliXMat_map)
        (by simp)
    · exact absurd rfl hij
    · rw [cliffordTuple_succ_penultimate, cliffordTuple_succ_last]
      exact cliffordStep_anticomm_left
        pauliYMat_mul_pauliZMat_map_add_pauliZMat_map_mul_pauliYMat (by simp)
    · rw [cliffordTuple_succ_last, cliffordTuple_succ_castLE]
      exact cliffordStep_anticomm_left
        (by rw [add_comm]; exact pauliXMat_complex_anticomm_pauliZMat_complex) (by simp)
    · rw [cliffordTuple_succ_last, cliffordTuple_succ_penultimate]
      exact cliffordStep_anticomm_left
        (by rw [add_comm]; exact pauliYMat_mul_pauliZMat_map_add_pauliZMat_map_mul_pauliYMat)
        (by simp)
    · exact absurd rfl hij

/-- Every matrix in `cliffordTuple (k + 1)` has zero trace. -/
@[simp]
theorem trace_cliffordTuple_succ (k : ℕ) (i : Fin (2 * (k + 1) + 1)) :
    (cliffordTuple (k + 1) i).trace = 0 := by
  cases cliffordIdxCases i with
  | prev i₀ =>
    rw [cliffordTuple_succ_castLE, cliffordStep_trace, trace_map_ofReal, pauliXMat_trace,
      Complex.ofReal_zero, zero_mul]
  | penultimate =>
    rw [cliffordTuple_succ_penultimate, cliffordStep_trace, pauliYMat_trace, zero_mul]
  | last =>
    rw [cliffordTuple_succ_last, cliffordStep_trace, trace_map_ofReal, pauliZMat_trace,
      Complex.ofReal_zero, zero_mul]

/-- The Clifford sphere identity: for any $c : \mathrm{Fin}\,(2k + 1) \to \mathbb{R}$,
$\bigl(\sum_i c_i F_i^{(k)}\bigr)^2 = \bigl(\sum_i c_i^2\bigr) I_{2^k}$. -/
theorem sum_smul_cliffordTuple_sq (k : ℕ) (c : Fin (2 * k + 1) → ℝ) :
    (∑ i, (c i : ℂ) • cliffordTuple k i) ^ 2 =
      ((∑ i, c i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
  -- Step 1: Expand the square and split into diagonal and off-diagonal sums.
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hsplit : ∀ i j : Fin (2 * k + 1),
      ((c i : ℂ) * (c j : ℂ)) • (cliffordTuple k i * cliffordTuple k j) =
        (if i = j then ((c i : ℂ) * (c i : ℂ)) •
          (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0) +
        (if i = j then (0 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else
          ((c i : ℂ) * (c j : ℂ)) • (cliffordTuple k i * cliffordTuple k j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, cliffordTuple_mul_self, add_zero]
    · simp only [hij, ↓reduceIte, zero_add]
  have hsum_split : (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
      ((c i : ℂ) * (c j : ℂ)) • (cliffordTuple k i * cliffordTuple k j)) =
      (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        if i = j then ((c i : ℂ) * (c i : ℂ)) •
          (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0) +
      (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        if i = j then (0 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else
          ((c i : ℂ) * (c j : ℂ)) • (cliffordTuple k i * cliffordTuple k j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hsplit i j
  rw [hsum_split]
  -- Step 2: Evaluate the diagonal sum to (∑ i, c i ^ 2) • 1.
  have hdiag : (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
      if i = j then ((c i : ℂ) * (c i : ℂ)) •
        (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0) =
      ((∑ i, c i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
    have hinner : ∀ i : Fin (2 * k + 1),
        (∑ j : Fin (2 * k + 1),
          if i = j then ((c i : ℂ) * (c i : ℂ)) •
            (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0) =
          ((c i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
      intro i
      rw [Finset.sum_ite_eq]
      simp [sq]
    simp_rw [hinner, ← Finset.sum_smul, Complex.ofReal_sum]
  -- Step 3: Cancel off-diagonal terms by pairwise anticommutation.
  set offSum : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
    ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
      if i = j then 0 else ((c i : ℂ) * (c j : ℂ)) • (cliffordTuple k i * cliffordTuple k j)
  have hoff_double : offSum + offSum = 0 := by
    conv_lhs =>
      arg 2
      dsimp only [offSum]
      rw [Finset.sum_comm]
    dsimp only [offSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [mul_comm (c j : ℂ) (c i : ℂ), ← smul_add, cliffordTuple_anticomm k hij, smul_zero]
  rw [← two_smul ℂ offSum] at hoff_double
  have hoff : offSum = 0 := (smul_eq_zero.mp hoff_double).resolve_left two_ne_zero
  rw [hdiag, hoff, add_zero]

end CliffordFamily

section SubmatrixPadding

private lemma sum_dite_lt_eq {M : Type*} [AddCommMonoid M] {m d : ℕ} (hmd : m ≤ d)
    (f : Fin m → M) :
    (∑ k : Fin d, if hk : (k : ℕ) < m then f ⟨k, hk⟩ else 0) = ∑ k : Fin m, f k := by
  let s : Finset (Fin d) := Finset.univ.map ⟨Fin.castLE hmd, Fin.castLE_injective hmd⟩
  have hs : (∑ k : Fin d, if hk : (k : ℕ) < m then f ⟨k, hk⟩ else 0) =
      ∑ k ∈ s, if hk : (k : ℕ) < m then f ⟨k, hk⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ ?_
    have hnot : ¬ (k : ℕ) < m := fun hlt ↦
      hk (Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    exact dite_eq_right fun h ↦ absurd h hnot
  rw [hs, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact dite_eq_left k.isLt

/-- Top-left $m \times m$ zero-padded block embedding of a matrix
$A \in \mathrm{Mat}_{m \times m}(\mathbb{C})$ into $\mathrm{Mat}_{d \times d}(\mathbb{C})$
for $m \le d$. -/
@[expose]
def submatrixPad (m d : ℕ) (hmd : m ≤ d) (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  let _ := hmd
  Matrix.of fun i j : Fin d ↦
    if h : (i : ℕ) < m ∧ (j : ℕ) < m then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Definitional representation of `submatrixPad`. -/
lemma submatrixPad_def (m d : ℕ) (hmd : m ≤ d) (A : Matrix (Fin m) (Fin m) ℂ) :
    submatrixPad m d hmd A =
      Matrix.of fun i j : Fin d ↦
        if h : (i : ℕ) < m ∧ (j : ℕ) < m then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 :=
  rfl

/-- Entrywise evaluation of `submatrixPad`. -/
@[simp, grind =]
lemma submatrixPad_apply (m d : ℕ) (hmd : m ≤ d) (A : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) :
    submatrixPad m d hmd A i j =
      if h : (i : ℕ) < m ∧ (j : ℕ) < m then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 :=
  rfl

/-- Evaluating `submatrixPad` inside the top-left $m \times m$ block recovers the entries of $A$. -/
lemma submatrixPad_apply_castLE (m d : ℕ) (hmd : m ≤ d) (A : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) :
    submatrixPad m d hmd A (Fin.castLE hmd i) (Fin.castLE hmd j) = A i j := by
  simp [submatrixPad_apply]

/-- Zero-padding the zero matrix yields the zero matrix. -/
@[simp]
lemma submatrixPad_zero (m d : ℕ) (hmd : m ≤ d) :
    submatrixPad m d hmd 0 = 0 := by
  ext i j
  simp [submatrixPad_apply]

/-- Zero-padding respects matrix addition. -/
@[simp]
lemma submatrixPad_add (m d : ℕ) (hmd : m ≤ d) (A B : Matrix (Fin m) (Fin m) ℂ) :
    submatrixPad m d hmd (A + B) = submatrixPad m d hmd A + submatrixPad m d hmd B := by
  ext i j
  by_cases h : (i : ℕ) < m ∧ (j : ℕ) < m <;> simp [submatrixPad_apply, h]

/-- Zero-padding respects matrix subtraction. -/
@[simp]
lemma submatrixPad_sub (m d : ℕ) (hmd : m ≤ d) (A B : Matrix (Fin m) (Fin m) ℂ) :
    submatrixPad m d hmd (A - B) = submatrixPad m d hmd A - submatrixPad m d hmd B := by
  ext i j
  by_cases h : (i : ℕ) < m ∧ (j : ℕ) < m <;> simp [submatrixPad_apply, h]

/-- Zero-padding respects matrix negation. -/
@[simp]
lemma submatrixPad_neg (m d : ℕ) (hmd : m ≤ d) (A : Matrix (Fin m) (Fin m) ℂ) :
    submatrixPad m d hmd (-A) = -submatrixPad m d hmd A := by
  ext i j
  by_cases h : (i : ℕ) < m ∧ (j : ℕ) < m <;> simp [submatrixPad_apply, h]

/-- Zero-padding respects scalar multiplication. -/
@[simp]
lemma submatrixPad_smul (m d : ℕ) (hmd : m ≤ d) (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    submatrixPad m d hmd (c • A) = c • submatrixPad m d hmd A := by
  ext i j
  by_cases h : (i : ℕ) < m ∧ (j : ℕ) < m <;> simp [submatrixPad_apply, h]

/-- Zero-padding commutes with finite sums. -/
lemma submatrixPad_sum {ι : Type*} (s : Finset ι) (m d : ℕ) (hmd : m ≤ d)
    (f : ι → Matrix (Fin m) (Fin m) ℂ) :
    submatrixPad m d hmd (∑ i ∈ s, f i) = ∑ i ∈ s, submatrixPad m d hmd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Zero-padding preserves Hermiticity. -/
theorem isHermitian_submatrixPad (m d : ℕ) (hmd : m ≤ d) {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) : (submatrixPad m d hmd A).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, submatrixPad_apply, submatrixPad_apply]
  by_cases h1 : (j : ℕ) < m ∧ (i : ℕ) < m <;> by_cases h2 : (i : ℕ) < m ∧ (j : ℕ) < m
  · simp only [h1]
    exact hA.apply ⟨i, h1.2⟩ ⟨j, h1.1⟩
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp [h1, h2]

/-- Zero-padding is multiplicative: padding $A$ and $B$ and multiplying equals padding $A * B$. -/
@[simp]
theorem submatrixPad_mul (m d : ℕ) (hmd : m ≤ d) (A B : Matrix (Fin m) (Fin m) ℂ) :
    submatrixPad m d hmd A * submatrixPad m d hmd B = submatrixPad m d hmd (A * B) := by
  ext i j
  rw [Matrix.mul_apply, submatrixPad_apply]
  split_ifs with hij
  · rw [Matrix.mul_apply, ← sum_dite_lt_eq hmd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < m
    · simp [submatrixPad_apply, hij.1, hij.2, hk]
    · simp [submatrixPad_apply, hk]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < m
    · have hnot : ¬ (i : ℕ) < m ∨ ¬ (j : ℕ) < m := not_and_or.mp hij
      rcases hnot with hi | hj
      · simp [submatrixPad_apply, hi]
      · simp [submatrixPad_apply, hj]
    · simp [submatrixPad_apply, hk]

/-- Zero-padding preserves matrix trace. -/
@[simp]
theorem trace_submatrixPad (m d : ℕ) (hmd : m ≤ d) (A : Matrix (Fin m) (Fin m) ℂ) :
    (submatrixPad m d hmd A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, submatrixPad_apply, and_self]
  exact sum_dite_lt_eq hmd fun k ↦ A k k

end SubmatrixPadding

section EmbeddedClifford

/-- The zero-padded embedding of $g$ anticommuting Clifford generators into
$\mathrm{Mat}_{d \times d}(\mathbb{C})$ for any dimension $d \ge 2^{\lfloor g / 2 \rfloor}$
(note that for $g \ge 1$, $\lceil (g - 1) / 2 \rceil = \lfloor g / 2 \rfloor$ in $\mathbb{N}$). -/
@[expose]
noncomputable def embeddedCliffordTuple (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) :
    Fin g → Matrix (Fin d) (Fin d) ℂ :=
  fun i ↦ submatrixPad (2 ^ (g / 2)) d hd (cliffordTuple (g / 2) (Fin.castLE (by omega) i))

/-- Definitional expansion of `embeddedCliffordTuple`. -/
lemma embeddedCliffordTuple_def (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (i : Fin g) :
    embeddedCliffordTuple g d hd i =
      submatrixPad (2 ^ (g / 2)) d hd (cliffordTuple (g / 2) (Fin.castLE (by omega) i)) :=
  rfl

/-- Entrywise evaluation of `embeddedCliffordTuple`. -/
@[simp, grind =]
lemma embeddedCliffordTuple_apply (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (i : Fin g)
    (r s : Fin d) :
    embeddedCliffordTuple g d hd i r s =
      if h : (r : ℕ) < 2 ^ (g / 2) ∧ (s : ℕ) < 2 ^ (g / 2) then
        cliffordTuple (g / 2) (Fin.castLE (by omega) i) ⟨r, h.1⟩ ⟨s, h.2⟩
      else 0 :=
  rfl

/-- Every matrix in `embeddedCliffordTuple g d hd` is Hermitian. -/
theorem isHermitian_embeddedCliffordTuple (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (i : Fin g) :
    (embeddedCliffordTuple g d hd i).IsHermitian :=
  isHermitian_submatrixPad (2 ^ (g / 2)) d hd
    (isHermitian_cliffordTuple (g / 2) (Fin.castLE (by omega) i))

/-- Multiplying any generator in `embeddedCliffordTuple g d hd` by itself yields the top-left
$2^{\lfloor g / 2 \rfloor} \times 2^{\lfloor g / 2 \rfloor}$ identity block projection. -/
@[simp]
theorem embeddedCliffordTuple_mul_self (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (i : Fin g) :
    embeddedCliffordTuple g d hd i * embeddedCliffordTuple g d hd i =
      submatrixPad (2 ^ (g / 2)) d hd 1 := by
  rw [embeddedCliffordTuple_def, submatrixPad_mul, cliffordTuple_mul_self]

/-- The square of any generator in `embeddedCliffordTuple g d hd` equals the top-left
$2^{\lfloor g / 2 \rfloor} \times 2^{\lfloor g / 2 \rfloor}$ identity block projection. -/
theorem embeddedCliffordTuple_sq (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (i : Fin g) :
    embeddedCliffordTuple g d hd i ^ 2 = submatrixPad (2 ^ (g / 2)) d hd 1 := by
  rw [sq, embeddedCliffordTuple_mul_self]

/-- Distinct generators in `embeddedCliffordTuple g d hd` anticommute. -/
theorem embeddedCliffordTuple_anticomm (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) {i j : Fin g}
    (hij : i ≠ j) :
    embeddedCliffordTuple g d hd i * embeddedCliffordTuple g d hd j +
      embeddedCliffordTuple g d hd j * embeddedCliffordTuple g d hd i = 0 := by
  have hij' : (Fin.castLE (by omega) i : Fin (2 * (g / 2) + 1)) ≠ Fin.castLE (by omega) j :=
    fun h ↦ hij (Fin.castLE_injective _ h)
  rw [embeddedCliffordTuple_def, embeddedCliffordTuple_def, submatrixPad_mul, submatrixPad_mul,
    ← submatrixPad_add, cliffordTuple_anticomm (g / 2) hij', submatrixPad_zero]

/-- The trace of the square of each generator in `embeddedCliffordTuple g d hd` equals
$2^{\lfloor g / 2 \rfloor}$. -/
theorem trace_embeddedCliffordTuple_mul_self (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (i : Fin g) :
    (embeddedCliffordTuple g d hd i * embeddedCliffordTuple g d hd i).trace =
      (2 ^ (g / 2) : ℂ) := by
  rw [embeddedCliffordTuple_mul_self, trace_submatrixPad, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The embedded Clifford sphere identity: for any $c : \mathrm{Fin}\,g \to \mathbb{R}$,
$\bigl(\sum_i c_i E_i\bigr)^2 = \bigl(\sum_i c_i^2\bigr) P$, where $P$ is the top-left
$2^{\lfloor g / 2 \rfloor} \times 2^{\lfloor g / 2 \rfloor}$ identity block projection. -/
theorem sum_smul_embeddedCliffordTuple_sq (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (c : Fin g → ℝ) :
    (∑ i, (c i : ℂ) • embeddedCliffordTuple g d hd i) ^ 2 =
      ((∑ i, c i ^ 2 : ℝ) : ℂ) • submatrixPad (2 ^ (g / 2)) d hd 1 := by
  have hg : g ≤ 2 * (g / 2) + 1 := by omega
  have hsum : (∑ i : Fin g, (c i : ℂ) • embeddedCliffordTuple g d hd i) =
      submatrixPad (2 ^ (g / 2)) d hd
        (∑ i : Fin g, (c i : ℂ) • cliffordTuple (g / 2) (Fin.castLE hg i)) := by
    rw [submatrixPad_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [submatrixPad_smul, embeddedCliffordTuple_def]
  rw [hsum, sq, submatrixPad_mul, ← sq]
  let cExt : Fin (2 * (g / 2) + 1) → ℝ := fun j ↦ if hj : (j : ℕ) < g then c ⟨j, hj⟩ else 0
  have hExtSum : (∑ j : Fin (2 * (g / 2) + 1), (cExt j : ℂ) • cliffordTuple (g / 2) j) =
      ∑ i : Fin g, (c i : ℂ) • cliffordTuple (g / 2) (Fin.castLE hg i) := by
    have hterm : ∀ j : Fin (2 * (g / 2) + 1),
        (cExt j : ℂ) • cliffordTuple (g / 2) j =
          if hj : (j : ℕ) < g then
            (c ⟨j, hj⟩ : ℂ) • cliffordTuple (g / 2) (Fin.castLE hg ⟨j, hj⟩)
          else 0 := by
      intro j
      by_cases hj : (j : ℕ) < g
      · have hjeq : Fin.castLE hg ⟨j, hj⟩ = j := Fin.ext rfl
        simp [cExt, hj, hjeq]
      · simp [cExt, hj]
    simp_rw [hterm]
    exact sum_dite_lt_eq hg fun i ↦ (c i : ℂ) • cliffordTuple (g / 2) (Fin.castLE hg i)
  have hExtSq : (∑ j : Fin (2 * (g / 2) + 1), cExt j ^ 2) = ∑ i : Fin g, c i ^ 2 := by
    have hterm : ∀ j : Fin (2 * (g / 2) + 1),
        cExt j ^ 2 = if hj : (j : ℕ) < g then c ⟨j, hj⟩ ^ 2 else 0 := by
      intro j
      by_cases hj : (j : ℕ) < g <;> simp [cExt, hj]
    simp_rw [hterm]
    exact sum_dite_lt_eq hg fun i ↦ c i ^ 2
  rw [← hExtSum, sum_smul_cliffordTuple_sq, hExtSq, submatrixPad_smul]

/-- Positive semidefiniteness of $\|c\|_2 I_d - \sum_{i=0}^{g-1} c_i E_i$ for any real vector
$c : \mathrm{Fin}\,g \to \mathbb{R}$. -/
theorem posSemidef_sqrt_sum_sq_smul_one_sub_sum_embeddedCliffordTuple
    (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (c : Fin g → ℝ) :
    ((Real.sqrt (∑ i, c i ^ 2) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      ∑ i, (c i : ℂ) • embeddedCliffordTuple g d hd i).PosSemidef := by
  set r : ℝ := Real.sqrt (∑ i, c i ^ 2)
  set H : Matrix (Fin d) (Fin d) ℂ := ∑ i, (c i : ℂ) • embeddedCliffordTuple g d hd i
  set P : Matrix (Fin d) (Fin d) ℂ := submatrixPad (2 ^ (g / 2)) d hd 1
  set Q : Matrix (Fin d) (Fin d) ℂ := 1 - P
  set A : Matrix (Fin d) (Fin d) ℂ := (r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H
  have hsum_nonneg : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ∑ i, c i ^ 2 := Real.sq_sqrt hsum_nonneg
  by_cases hr0 : r = 0
  · -- Step 1: When r = 0, c vanishes identically and A = 0 ⪰ 0.
    have hsum0 : (∑ i, c i ^ 2) = 0 := by rw [← hr_sq, hr0, zero_pow two_ne_zero]
    have hc0 : ∀ i, c i = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (c j)).mp
        hsum0 i (Finset.mem_univ i))
    have hH0 : H = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hc0 i]
    have hA0 : A = 0 := by simp [A, hr0, hH0]
    rw [hA0]
    exact Matrix.PosSemidef.zero
  · -- Step 2: When r > 0, verify Hermiticity and idempotence of P, Q, and A.
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hH_herm : H.IsHermitian :=
      isSelfAdjoint_sum Finset.univ fun i _ ↦
        (isHermitian_embeddedCliffordTuple g d hd i).smul (by simp [isSelfAdjoint_iff])
    have hA_herm : A.IsHermitian :=
      (Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff])).sub hH_herm
    have hP_herm : P.IsHermitian :=
      isHermitian_submatrixPad (2 ^ (g / 2)) d hd Matrix.isHermitian_one
    have hQ_herm : Q.IsHermitian := Matrix.isHermitian_one.sub hP_herm
    have hP_sq : P * P = P := by
      simp only [P, submatrixPad_mul, mul_one]
    have hQ_sq : Q * Q = Q := by
      calc (1 - P) * (1 - P)
          = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hP_sq]; abel
    have hAA_psd : (A * A).PosSemidef := by
      have hAA : Aᴴ * A = A * A := by rw [hA_herm.eq]
      rw [← hAA]
      exact Matrix.posSemidef_conjTranspose_mul_self A
    have hQ_psd : Q.PosSemidef := by
      have hQQ : Qᴴ * Q = Q := by rw [hQ_herm.eq, hQ_sq]
      rw [← hQQ]
      exact Matrix.posSemidef_conjTranspose_mul_self Q
    -- Step 3: Express 2 * r • A as A * A + r ^ 2 • Q via the Clifford sphere identity.
    have hH_sq : H * H = ((r ^ 2 : ℝ) : ℂ) • P := by
      rw [← sq, sum_smul_embeddedCliffordTuple_sq, hr_sq]
    have hAA_eq : A * A = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ((2 * r : ℝ) : ℂ) • H + ((r ^ 2 : ℝ) : ℂ) • P := by
      have h1 : A * A = ((r : ℂ) * (r : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          (r : ℂ) • H - (r : ℂ) • H + H * H := by
        dsimp only [A]
        rw [sub_mul, mul_sub, mul_sub]
        simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
        abel
      rw [h1, ← Complex.ofReal_mul, ← sq, hH_sq]
      have h2 : ((2 * r : ℝ) : ℂ) • H = (r : ℂ) • H + (r : ℂ) • H := by
        rw [two_mul, Complex.ofReal_add, add_smul]
      rw [h2]
      abel
    have hcomb : A * A + ((r ^ 2 : ℝ) : ℂ) • Q = ((2 * r : ℝ) : ℂ) • A := by
      rw [hAA_eq]
      have hQ_smul : ((r ^ 2 : ℝ) : ℂ) • Q =
          ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ((r ^ 2 : ℝ) : ℂ) • P := by
        simp only [Q, smul_sub]
      have hA_smul : ((2 * r : ℝ) : ℂ) • A =
          ((2 * r : ℝ) : ℂ) • ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) -
            ((2 * r : ℝ) : ℂ) • H := by
        simp only [A, smul_sub]
      have hcoef : ((2 * r : ℝ) : ℂ) • ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
          ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
            ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [smul_smul, ← Complex.ofReal_mul, ← add_smul, ← Complex.ofReal_add]
        congr 2
        ring
      rw [hQ_smul, hA_smul, hcoef]
      abel
    -- Step 4: Scale by (2 * r)⁻¹ ≥ 0 to conclude A is positive semidefinite.
    have h2r_pos : 0 < 2 * r := mul_pos two_pos hr_pos
    have hinv_nonneg : (0 : ℂ) ≤ (((2 * r)⁻¹ : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (inv_nonneg.mpr h2r_pos.le)
    have hr2_nonneg : (0 : ℂ) ≤ ((r ^ 2 : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (sq_nonneg r)
    have hscaled := (hAA_psd.add (hQ_psd.smul hr2_nonneg)).smul hinv_nonneg
    rw [hcomb, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h2r_pos.ne',
      Complex.ofReal_one, one_smul] at hscaled
    exact hscaled

/-- Positive semidefiniteness of $\|c\|_2 I_d + \sum_{i=0}^{g-1} c_i E_i$ for any real vector
$c : \mathrm{Fin}\,g \to \mathbb{R}$. -/
theorem posSemidef_sqrt_sum_sq_smul_one_add_sum_embeddedCliffordTuple
    (g d : ℕ) (hd : 2 ^ (g / 2) ≤ d) (c : Fin g → ℝ) :
    ((Real.sqrt (∑ i, c i ^ 2) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      ∑ i, (c i : ℂ) • embeddedCliffordTuple g d hd i).PosSemidef := by
  have h := posSemidef_sqrt_sum_sq_smul_one_sub_sum_embeddedCliffordTuple g d hd (-c)
  simpa [sub_eq_add_neg, Finset.sum_neg_distrib] using h

end EmbeddedClifford

end QuantumInformation
