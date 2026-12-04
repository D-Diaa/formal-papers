module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.Pfaffian.KoszulSign
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley

import Mathlib.GroupTheory.Perm.Fin

/-!
# Matrix Pfaffians Over Arbitrary Commutative Rings

This module provides a unified, characteristic-free API for the Pfaffian
`LinearAlgebra.Pfaffian.pfaffianEven` of `2n × 2n` matrices over any commutative ring `R`,
bridging the exterior-power Pfaffian `Matrix.pfaffian` with:

* **Canonical exterior-algebra bivector characterization**: for the canonical bivector
  `ω = bivectorOfMatrix A = ∑_{i < j} A_{ij} e_i ∧ e_j` in `ExteriorAlgebra R (Fin (2 * n) → R)`,
  `ω ^ n = n! • pfaffianEven A • e_{Finset.univ}` over every commutative ring `R`.
* **Combinatorial perfect-matching formulas**: exact equality between `pfaffianEven A` and the
  signed sum over `canonicalMatchings n` (with no division by `2^n n!`), together with the
  full symmetric-group identity `(2^n n!) * pfaffianEven A = ∑ σ, sgn(σ) ∏_k A_{σ(2k), σ(2k+1)}`
  for alternating matrices.
* **Algebraic and block-matrix identities**: ring-homomorphism naturality, congruence covariance
  `pfaffianEven (Bᵀ * A * B) = B.det * pfaffianEven A`, Cayley's theorem
  `pfaffianEven A ^ 2 = A.det`, odd-order alternating determinant vanishing `A.det = 0`,
  transpose sign `(-1)^n`, block-diagonal multiplicativity, and the off-diagonal block formula
  `pfaffianEven [[0, M], [-Mᵀ, 0]] = (-1)^(n * (n - 1) / 2) * M.det`.
* **Laplace-type expansions**: arbitrary-row (`pfaffianEven_rowExpansion`) and arbitrary-column
  (`pfaffianEven_colExpansion`) recursive expansions for alternating matrices.

## Main declarations

* `LinearAlgebra.Pfaffian.pfaffianEven`, `LinearAlgebra.Pfaffian.pfaffianEven_def`: the Pfaffian
  of a `2n × 2n` matrix over any commutative ring `R`.
* `LinearAlgebra.Pfaffian.pfaffianEven_map`, `LinearAlgebra.Pfaffian.pfaffianEven_congruence`,
  `LinearAlgebra.Pfaffian.pfaffianEven_sq_eq_det`,
  `LinearAlgebra.Pfaffian.det_eq_zero_of_alternating_odd`,
  `LinearAlgebra.Pfaffian.pfaffianEven_transpose`,
  `LinearAlgebra.Pfaffian.pfaffianEven_blockDiag`: core algebraic, covariance, and Cayley laws.
* `LinearAlgebra.Pfaffian.offDiagAlternatingBlock`,
  `LinearAlgebra.Pfaffian.pfaffianEven_offDiagAlternatingBlock`: the `2n × 2n` off-diagonal
  alternating block `[[0, M], [-Mᵀ, 0]]` and its Pfaffian formula `(-1)^(n(n-1)/2) det M`.
* `LinearAlgebra.Pfaffian.pfaffianEven_rowExpansion`,
  `LinearAlgebra.Pfaffian.pfaffianEven_colExpansion`: arbitrary-row and arbitrary-column
  Laplace-type Pfaffian expansions.
* `LinearAlgebra.Pfaffian.canonicalMatchings`,
  `LinearAlgebra.Pfaffian.pfaffianEven_eq_sum_canonicalMatchings`,
  `LinearAlgebra.Pfaffian.two_pow_mul_factorial_mul_pfaffianEven_eq_sum_perm`: perfect-matching
  and symmetric-group sum formulas.
* `LinearAlgebra.Pfaffian.bivectorOfMatrix`,
  `LinearAlgebra.Pfaffian.bivectorOfMatrix_pow_eq_factorial_smul_pfaffianEven`: exterior-algebra
  bivector representation and top exterior power identity `ω^n = n! · Pf(A) · e_0 ∧ … ∧ e_{2n-1}`.
-/

open scoped Finset Matrix

public section

namespace LinearAlgebra.Pfaffian

/-! ### 1. Core Matrix Pfaffian API Over Arbitrary Commutative Rings -/

section CoreAPI

variable {R : Type*} [CommRing R]

/-- The Pfaffian of a `2n × 2n` matrix `A` over an arbitrary commutative ring `R`, defined via
the canonical exterior-power Pfaffian `Matrix.pfaffian` (which uses only the strict upper
triangle of `A` and coincides with the divided-power Pfaffian for alternating matrices in every
characteristic, including characteristic `2`). -/
noncomputable def pfaffianEven {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R :=
  A.pfaffian

/-- Definitional unfolding of `pfaffianEven` to `Matrix.pfaffian`. -/
theorem pfaffianEven_def {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    pfaffianEven A = A.pfaffian := by
  rfl

@[simp, grind =]
theorem pfaffianEven_zero (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) :
    pfaffianEven A = 1 :=
  Matrix.pfaffian_zero_dim A

@[simp, grind =]
theorem pfaffianEven_one (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) :
    pfaffianEven A = A 0 1 :=
  Matrix.pfaffian_fin_two A

theorem pfaffianEven_two (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R) :
    pfaffianEven A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 :=
  Matrix.pfaffian_fin_four A

@[simp, grind =]
theorem pfaffianEven_zero_matrix_succ (n : ℕ) :
    pfaffianEven (0 : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R) = 0 :=
  Matrix.pfaffian_zero_succ n

theorem pfaffianEven_smul {n : ℕ} (c : R) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    pfaffianEven (c • A) = c ^ n * pfaffianEven A :=
  Matrix.pfaffian_smul c A

theorem pfaffianEven_neg {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    pfaffianEven (-A) = (-1 : R) ^ n * pfaffianEven A := by
  rw [← neg_one_smul R A, pfaffianEven_smul]

/-- **Transpose sign of the Pfaffian**: for any skew-symmetric `2n × 2n` matrix (`Aᵀ = -A`),
`pfaffianEven Aᵀ = (-1 : R) ^ n * pfaffianEven A`. -/
theorem pfaffianEven_transpose {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hA : Aᵀ = -A) :
    pfaffianEven Aᵀ = (-1 : R) ^ n * pfaffianEven A := by
  rw [hA, pfaffianEven_neg]

/-- **Ring-homomorphism naturality of `pfaffianEven`**: for any ring homomorphism `φ : R →+* S`,
`φ (pfaffianEven A) = pfaffianEven (A.map φ)`. -/
theorem pfaffianEven_map {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    φ (pfaffianEven A) = pfaffianEven (A.map φ) :=
  RingHom.map_pfaffian φ A

/-- **Congruence covariance of `pfaffianEven`**: for every alternating `2n × 2n` matrix `A`
(`Aᵀ = -A` and `∀ i, A i i = 0`) and every `2n × 2n` matrix `B`,
`pfaffianEven (Bᵀ * A * B) = B.det * pfaffianEven A`. -/
theorem pfaffianEven_congruence {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) (B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    pfaffianEven (Bᵀ * A * B) = B.det * pfaffianEven A :=
  Matrix.pfaffian_transpose_mul_mul hA hd B

/-- Simultaneous row-and-column permutation of an alternating matrix multiplies its Pfaffian by
the permutation sign. -/
theorem pfaffianEven_submatrix_perm {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) (σ : Equiv.Perm (Fin (2 * n))) :
    pfaffianEven (A.submatrix σ σ) = (Equiv.Perm.sign σ : ℤ) * pfaffianEven A :=
  Matrix.pfaffian_submatrix_perm_of_isAlt hA hd σ

/-- **Cayley's determinant-square theorem**: over any commutative ring `R`, every alternating
`2n × 2n` matrix `A` (`Aᵀ = -A` and `∀ i, A i i = 0`) satisfies `pfaffianEven A ^ 2 = A.det`. -/
theorem pfaffianEven_sq_eq_det {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    pfaffianEven A ^ 2 = A.det :=
  Matrix.pfaffian_sq_eq_det hA hd

/-- **Odd-order alternating determinant vanishing**: over any commutative ring `R`, every
alternating `(2n + 1) × (2n + 1)` matrix (`Aᵀ = -A` and `∀ i, A i i = 0`) has determinant `0`. -/
theorem det_eq_zero_of_alternating_odd {n : ℕ}
    {A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    A.det = 0 :=
  Matrix.det_eq_zero_of_isAlt_odd hA hd

/-- **Block-diagonal multiplicativity of `pfaffianEven`**: the Pfaffian of the block-diagonal
concatenation of a `2p × 2p` matrix `A₁` and a `2q × 2q` matrix `A₂` equals
`pfaffianEven A₁ * pfaffianEven A₂`. -/
theorem pfaffianEven_blockDiag {p q : ℕ}
    (A₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R)
    (A₂ : Matrix (Fin (2 * q)) (Fin (2 * q)) R) :
    pfaffianEven
      ((Matrix.blockDiagFin A₁ A₂).submatrix
        (finCongr (Nat.mul_add 2 p q)) (finCongr (Nat.mul_add 2 p q))) =
      pfaffianEven A₁ * pfaffianEven A₂ :=
  Matrix.pfaffian_blockDiagFin A₁ A₂

end CoreAPI

/-! ### 2. Off-Diagonal Alternating Block Formula -/

section OffDiagBlock

variable {R : Type*} [CommRing R]

/-- The `2n × 2n` off-diagonal alternating block matrix `[[0, M], [-Mᵀ, 0]]` associated to any
`n × n` matrix `M`, indexed by `Fin (2 * n)` via
`finSumFinEquiv.trans (finCongr (two_mul n).symm)`. -/
def offDiagAlternatingBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) M (-Mᵀ) 0).submatrix
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm

/-- Definitional unfolding of `offDiagAlternatingBlock`. -/
theorem offDiagAlternatingBlock_def {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    offDiagAlternatingBlock M =
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) M (-Mᵀ) 0).submatrix
        (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm
        (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm := by
  rfl

/-- Evaluating `offDiagAlternatingBlock` on the identity matrix recovers
`Matrix.splitSymplectic R n`. -/
theorem offDiagAlternatingBlock_one (n : ℕ) :
    offDiagAlternatingBlock (1 : Matrix (Fin n) (Fin n) R) = Matrix.splitSymplectic R n := by
  rw [offDiagAlternatingBlock_def, Matrix.splitSymplectic_def]
  congr 1
  simp [Matrix.J, Matrix.fromBlocks_neg]

/-- `offDiagAlternatingBlock M` is skew-symmetric for every `n × n` matrix `M`. -/
@[simp]
theorem transpose_offDiagAlternatingBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (offDiagAlternatingBlock M)ᵀ = -offDiagAlternatingBlock M := by
  ext i j
  simp only [offDiagAlternatingBlock_def, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.submatrix_apply]
  rcases (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm i with a | a <;>
    rcases (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm j with b | b <;>
    simp

/-- Every diagonal entry of `offDiagAlternatingBlock M` vanishes in arbitrary characteristic. -/
@[simp]
theorem offDiagAlternatingBlock_apply_self {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i : Fin (2 * n)) :
    offDiagAlternatingBlock M i i = 0 := by
  let e := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  rw [offDiagAlternatingBlock_def, Matrix.submatrix_apply]
  rcases e.symm i with a | a <;> simp

/-- **Off-diagonal block Pfaffian formula**: for every commutative ring `R`, `n : ℕ`, and
`M : Matrix (Fin n) (Fin n) R`,
`pfaffianEven (offDiagAlternatingBlock M) = (-1 : R) ^ (n * (n - 1) / 2) * M.det`. -/
theorem pfaffianEven_offDiagAlternatingBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    pfaffianEven (offDiagAlternatingBlock M) = (-1 : R) ^ (n * (n - 1) / 2) * M.det := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  let B : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 M).submatrix e.symm e.symm
  have hcongr : Bᵀ * Matrix.splitSymplectic R n * B = offDiagAlternatingBlock M := by
    rw [← offDiagAlternatingBlock_one n, offDiagAlternatingBlock_def, offDiagAlternatingBlock_def]
    simp only [B, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, Matrix.submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    simp [Matrix.fromBlocks_multiply]
  have hdetB : B.det = M.det := by
    change ((Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 M).reindex e e).det = M.det
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  rw [← hcongr,
    pfaffianEven_congruence (Matrix.transpose_splitSymplectic R n)
      (Matrix.splitSymplectic_apply_self R n) B,
    hdetB, pfaffianEven_def, Matrix.pfaffian_splitSymplectic, Nat.choose_two_right, mul_comm]

end OffDiagBlock

/-! ### 3. Arbitrary-Row and Arbitrary-Column Laplace-Type Pfaffian Expansion -/

section LaplaceExpansion

variable {R : Type*} [CommRing R]

/-- First-row Laplace-type recurrence for `pfaffianEven`. -/
theorem pfaffianEven_succ (n : ℕ) (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R) :
    pfaffianEven A =
      ∑ j : Fin (2 * n + 1),
        (-1 : R) ^ (j : ℕ) * A 0 j.succ *
          pfaffianEven (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)) :=
  Matrix.pfaffian_succ n A

private theorem cycleRange_symm_zero {m : ℕ} (i : Fin (m + 1)) :
    i.cycleRange.symm 0 = i := by
  simp

private theorem cycleRange_symm_succ {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    i.cycleRange.symm k.succ = i.succAbove k := by
  simp

/-- **Arbitrary-row Laplace-type Pfaffian expansion**: for any alternating
`2(n + 1) × 2(n + 1)` matrix `A` (`Aᵀ = -A` and `∀ r, A r r = 0`) and any row index
`i : Fin (2 * (n + 1))`, expanding along row `i` yields
`pfaffianEven A = ∑ k, (-1)^(i + k) * A i (i.succAbove k) * pfaffianEven A_{i, i.succAbove k}`. -/
theorem pfaffianEven_rowExpansion {n : ℕ}
    {A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R}
    (hA : Aᵀ = -A) (hd : ∀ r, A r r = 0) (i : Fin (2 * (n + 1))) :
    pfaffianEven A =
      ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ ((i : ℕ) + (k : ℕ)) * A i (i.succAbove k) *
          pfaffianEven
            (A.submatrix (i.succAbove ∘ k.succAbove) (i.succAbove ∘ k.succAbove)) := by
  let σ : Equiv.Perm (Fin (2 * (n + 1))) := i.cycleRange.symm
  have hperm := pfaffianEven_submatrix_perm hA hd σ
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = (-1 : R) ^ (i : ℕ) := by
    have h1 : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (i : ℕ) := by
      rw [show σ = i.cycleRange.symm from rfl, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    rw [h1]
    simp
  have hpull : pfaffianEven A = (-1 : R) ^ (i : ℕ) * pfaffianEven (A.submatrix σ σ) := by
    rw [hperm, hsign, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpull, pfaffianEven_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : (A.submatrix σ σ) 0 k.succ = A i (i.succAbove k) := by
    rw [Matrix.submatrix_apply, cycleRange_symm_zero, cycleRange_symm_succ]
  have hsub :
      (A.submatrix σ σ).submatrix (Fin.succ ∘ k.succAbove) (Fin.succ ∘ k.succAbove) =
        A.submatrix (i.succAbove ∘ k.succAbove) (i.succAbove ∘ k.succAbove) := by
    ext r s
    simp only [Matrix.submatrix_apply, Function.comp_apply, σ, cycleRange_symm_succ]
  rw [h0, hsub, pow_add]
  ring

/-- **Arbitrary-column Laplace-type Pfaffian expansion**: for any alternating
`2(n + 1) × 2(n + 1)` matrix `A` (`Aᵀ = -A` and `∀ r, A r r = 0`) and any column index
`j : Fin (2 * (n + 1))`, expanding along column `j` reverses each entry sign relative to
row expansion. -/
theorem pfaffianEven_colExpansion {n : ℕ}
    {A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R}
    (hA : Aᵀ = -A) (hd : ∀ r, A r r = 0) (j : Fin (2 * (n + 1))) :
    pfaffianEven A =
      ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ ((j : ℕ) + (k : ℕ) + 1) * A (j.succAbove k) j *
          pfaffianEven
            (A.submatrix (j.succAbove ∘ k.succAbove) (j.succAbove ∘ k.succAbove)) := by
  rw [pfaffianEven_rowExpansion hA hd j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hskew : A (j.succAbove k) j = -A j (j.succAbove k) := by
    have h := congrFun (congrFun hA j) (j.succAbove k)
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  rw [hskew, pow_succ]
  ring

end LaplaceExpansion

/-! ### 4. Perfect-Matching Sum Formula and Symmetric-Group Formula -/

section PerfectMatchings

/-- The `Finset` of canonical perfect matchings on `Fin (2 * n)`, represented as permutations
`σ : Equiv.Perm (Fin (2 * n))` whose `n` ordered pairs `(σ(2k), σ(2k + 1))` satisfy
`σ(2k) < σ(2k + 1)` and `σ(0) < σ(2) < ⋯ < σ(2n - 2)`. -/
def canonicalMatchings (n : ℕ) : Finset (Equiv.Perm (Fin (2 * n))) :=
  Finset.univ.filter fun σ ↦
    (∀ k : Fin n, σ ⟨2 * k.1, by omega⟩ < σ ⟨2 * k.1 + 1, by omega⟩) ∧
    (∀ k₁ k₂ : Fin n, k₁ < k₂ → σ ⟨2 * k₁.1, by omega⟩ < σ ⟨2 * k₂.1, by omega⟩)

/-- Definitional unfolding of `canonicalMatchings`. -/
theorem canonicalMatchings_def (n : ℕ) :
    canonicalMatchings n =
      Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) ↦
        (∀ k : Fin n, σ ⟨2 * k.1, by omega⟩ < σ ⟨2 * k.1 + 1, by omega⟩) ∧
        (∀ k₁ k₂ : Fin n, k₁ < k₂ → σ ⟨2 * k₁.1, by omega⟩ < σ ⟨2 * k₂.1, by omega⟩) := by
  rfl

/-- Membership characterization for `canonicalMatchings n`. -/
theorem mem_canonicalMatchings {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))} :
    σ ∈ canonicalMatchings n ↔
      (∀ k : Fin n, σ ⟨2 * k.1, by omega⟩ < σ ⟨2 * k.1 + 1, by omega⟩) ∧
      (∀ k₁ k₂ : Fin n, k₁ < k₂ → σ ⟨2 * k₁.1, by omega⟩ < σ ⟨2 * k₂.1, by omega⟩) := by
  simp [canonicalMatchings_def]

@[simp, grind =]
theorem canonicalMatchings_zero :
    canonicalMatchings 0 = {1} := by
  ext σ
  simp only [mem_canonicalMatchings, Finset.mem_singleton]
  constructor
  · intro _
    ext x
    exact Fin.elim0 x
  · rintro rfl
    exact ⟨fun k ↦ Fin.elim0 k, fun k₁ ↦ Fin.elim0 k₁⟩

/-- Equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` mapping `(k, r) ↦ 2 * k + r`. -/
private def pairEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

private theorem pairEquiv_apply_zero {n : ℕ} (k : Fin n) :
    pairEquiv n (k, 0) = ⟨2 * k.1, by omega⟩ := by
  apply Fin.ext
  simp [pairEquiv, mul_comm]

private theorem pairEquiv_apply_one {n : ℕ} (k : Fin n) :
    pairEquiv n (k, 1) = ⟨2 * k.1 + 1, by omega⟩ := by
  apply Fin.ext
  simp [pairEquiv]
  omega

private def liftTailPerm {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * (n + 1))) :=
  Equiv.permCongr (finSumFinEquiv.trans (finCongr (show 2 + 2 * n = 2 * (n + 1) by omega)))
    (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 2)) τ)

private theorem liftTailPerm_sign {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign (liftTailPerm τ) = Equiv.Perm.sign τ := by
  simp [liftTailPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem liftTailPerm_zero {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) :
    liftTailPerm τ 0 = 0 := by
  let e := finSumFinEquiv.trans (finCongr (show 2 + 2 * n = 2 * (n + 1) by omega))
  have h0 : e (Sum.inl 0) = 0 := by apply Fin.ext; simp [e]
  rw [← h0]; change e ((Equiv.Perm.sumCongr 1 τ) (e.symm (e (Sum.inl 0)))) = e (Sum.inl 0)
  rw [Equiv.symm_apply_apply]; rfl

private theorem liftTailPerm_one {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) :
    liftTailPerm τ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
  let e := finSumFinEquiv.trans (finCongr (show 2 + 2 * n = 2 * (n + 1) by omega))
  have h1 : e (Sum.inl 1) = ⟨1, by omega⟩ := by apply Fin.ext; simp [e]
  rw [← h1]; change e ((Equiv.Perm.sumCongr 1 τ) (e.symm (e (Sum.inl 1)))) = e (Sum.inl 1)
  rw [Equiv.symm_apply_apply]; rfl

private theorem liftTailPerm_add_two {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) (r : Fin (2 * n)) :
    liftTailPerm τ ⟨r.1 + 2, by omega⟩ = ⟨(τ r).1 + 2, by omega⟩ := by
  let e := finSumFinEquiv.trans (finCongr (show 2 + 2 * n = 2 * (n + 1) by omega))
  have hr : e (Sum.inr r) = ⟨r.1 + 2, by omega⟩ := by apply Fin.ext; simp [e]
  have htr : e (Sum.inr (τ r)) = ⟨(τ r).1 + 2, by omega⟩ := by apply Fin.ext; simp [e]
  rw [← hr, ← htr]
  change e ((Equiv.Perm.sumCongr 1 τ) (e.symm (e (Sum.inr r)))) = e (Sum.inr (τ r))
  rw [Equiv.symm_apply_apply]; rfl

private def cycleAfterZero {n : ℕ} (j : Fin (2 * n + 1)) :
    Equiv.Perm (Fin (2 * (n + 1))) :=
  Equiv.permCongr (finSumFinEquiv.trans (finCongr (show 1 + (2 * n + 1) = 2 * (n + 1) by omega)))
    (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 1)) j.cycleRange.symm)

private theorem cycleAfterZero_sign {n : ℕ} (j : Fin (2 * n + 1)) :
    Equiv.Perm.sign (cycleAfterZero j) = (-1 : ℤˣ) ^ (j : ℕ) := by
  simp [cycleAfterZero, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Fin.sign_cycleRange]

private theorem cycleAfterZero_zero {n : ℕ} (j : Fin (2 * n + 1)) :
    cycleAfterZero j 0 = 0 := by
  let e := finSumFinEquiv.trans (finCongr (show 1 + (2 * n + 1) = 2 * (n + 1) by omega))
  have h0 : e (Sum.inl 0) = 0 := by apply Fin.ext; simp [e]
  rw [← h0]
  change e ((Equiv.Perm.sumCongr 1 j.cycleRange.symm) (e.symm (e (Sum.inl 0)))) = e (Sum.inl 0)
  rw [Equiv.symm_apply_apply]; rfl

private theorem cycleAfterZero_succ {n : ℕ} (j : Fin (2 * n + 1)) (r : Fin (2 * n + 1)) :
    cycleAfterZero j r.succ = (j.cycleRange.symm r).succ := by
  let e := finSumFinEquiv.trans (finCongr (show 1 + (2 * n + 1) = 2 * (n + 1) by omega))
  have hr : e (Sum.inr r) = r.succ := by apply Fin.ext; simp [e]
  have htr : e (Sum.inr (j.cycleRange.symm r)) = (j.cycleRange.symm r).succ := by
    apply Fin.ext; simp [e]
  rw [← hr, ← htr]
  change e ((Equiv.Perm.sumCongr 1 j.cycleRange.symm) (e.symm (e (Sum.inr r)))) =
    e (Sum.inr (j.cycleRange.symm r))
  rw [Equiv.symm_apply_apply]; rfl

private theorem cycleAfterZero_one {n : ℕ} (j : Fin (2 * n + 1)) :
    cycleAfterZero j ⟨1, by omega⟩ = j.succ := by
  have h1 : (⟨1, by omega⟩ : Fin (2 * (n + 1))) = (0 : Fin (2 * n + 1)).succ :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_zero, zero_add])
  rw [h1, cycleAfterZero_succ, cycleRange_symm_zero]

private theorem cycleAfterZero_add_two {n : ℕ} (j : Fin (2 * n + 1)) (r : Fin (2 * n)) :
    cycleAfterZero j ⟨r.1 + 2, by omega⟩ = (j.succAbove r).succ := by
  have h2 : (⟨r.1 + 2, by omega⟩ : Fin (2 * (n + 1))) = r.succ.succ := by apply Fin.ext; simp
  rw [h2, cycleAfterZero_succ, cycleRange_symm_succ]

private def extendMatching {n : ℕ} (j : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * (n + 1))) :=
  (liftTailPerm τ).trans (cycleAfterZero j)

private theorem extendMatching_zero {n : ℕ} (j : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n))) :
    extendMatching j τ 0 = 0 := by
  simp only [extendMatching, Equiv.trans_apply, liftTailPerm_zero, cycleAfterZero_zero]

private theorem extendMatching_one {n : ℕ} (j : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n))) :
    extendMatching j τ ⟨1, by omega⟩ = j.succ := by
  simp only [extendMatching, Equiv.trans_apply, liftTailPerm_one, cycleAfterZero_one]

private theorem extendMatching_add_two {n : ℕ} (j : Fin (2 * n + 1))
    (τ : Equiv.Perm (Fin (2 * n))) (r : Fin (2 * n)) :
    extendMatching j τ ⟨r.1 + 2, by omega⟩ = (j.succAbove (τ r)).succ := by
  simp only [extendMatching, Equiv.trans_apply, liftTailPerm_add_two, cycleAfterZero_add_two]

private theorem extendMatching_sign {n : ℕ} (j : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign (extendMatching j τ) = (-1 : ℤˣ) ^ (j : ℕ) * Equiv.Perm.sign τ := by
  rw [extendMatching, ← Equiv.Perm.mul_def, Equiv.Perm.sign_mul, cycleAfterZero_sign,
    liftTailPerm_sign]

private theorem extendMatching_mem_canonicalMatchings {n : ℕ} (j : Fin (2 * n + 1))
    {τ : Equiv.Perm (Fin (2 * n))} (hτ : τ ∈ canonicalMatchings n) :
    extendMatching j τ ∈ canonicalMatchings (n + 1) := by
  rw [mem_canonicalMatchings] at hτ ⊢
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
  · cases k using Fin.cases with
    | zero =>
      change extendMatching j τ 0 < extendMatching j τ ⟨1, by omega⟩
      rw [extendMatching_zero, extendMatching_one]; exact Fin.succ_pos j
    | succ r =>
      have h1 : (⟨2 * r.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨(⟨2 * r.1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by apply Fin.ext; simp; omega
      have h2 : (⟨2 * r.succ.1 + 1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨(⟨2 * r.1 + 1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by apply Fin.ext; simp; omega
      rw [h1, h2, extendMatching_add_two, extendMatching_add_two, Fin.succ_lt_succ_iff,
        Fin.succAbove_lt_succAbove_iff]
      exact hτ.1 r
  · cases k₁ using Fin.cases with
    | zero =>
      cases k₂ using Fin.cases with
      | zero => exact (lt_irrefl _ hk).elim
      | succ r₂ =>
        have h2 : (⟨2 * r₂.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
            ⟨(⟨2 * r₂.1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by
          apply Fin.ext; simp; omega
        change extendMatching j τ 0 < extendMatching j τ ⟨2 * r₂.succ.1, by omega⟩
        rw [extendMatching_zero, h2, extendMatching_add_two]; exact Fin.succ_pos _
    | succ r₁ =>
      cases k₂ using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hk).elim
      | succ r₂ =>
        have h1 : (⟨2 * r₁.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
            ⟨(⟨2 * r₁.1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by
          apply Fin.ext; simp; omega
        have h2 : (⟨2 * r₂.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
            ⟨(⟨2 * r₂.1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [h1, h2, extendMatching_add_two, extendMatching_add_two, Fin.succ_lt_succ_iff,
          Fin.succAbove_lt_succAbove_iff]
        exact hτ.2 r₁ r₂ (Fin.succ_lt_succ_iff.1 hk)

private theorem canonicalMatchings_apply_zero {n : ℕ} {σ : Equiv.Perm (Fin (2 * (n + 1)))}
    (hσ : σ ∈ canonicalMatchings (n + 1)) :
    σ 0 = 0 := by
  rw [mem_canonicalMatchings] at hσ
  have hle : ∀ x : Fin (2 * (n + 1)), σ 0 ≤ σ x := by
    intro x
    let k : Fin (n + 1) := ⟨x.1 / 2, by omega⟩
    have h0k : σ 0 ≤ σ ⟨2 * k.1, by omega⟩ := by
      by_cases hk : (k : ℕ) = 0
      · rw [show (⟨2 * k.1, by omega⟩ : Fin (2 * (n + 1))) = 0 from Fin.ext (by simp [hk])]
      · exact le_of_lt (hσ.2 0 k (Fin.pos_iff_ne_zero.2 fun h ↦ hk (by simp [h])))
    by_cases hpar : x.1 % 2 = 0
    · rw [show x = ⟨2 * k.1, by omega⟩ from Fin.ext (by dsimp [k]; omega)]; exact h0k
    · rw [show x = ⟨2 * k.1 + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega)]
      exact le_trans h0k (le_of_lt (hσ.1 k))
  have h0 := hle (σ.symm 0)
  rw [Equiv.apply_symm_apply] at h0
  exact Fin.le_zero_iff.1 h0

private theorem extendMatching_bijection {n : ℕ} :
    ∀ σ ∈ canonicalMatchings (n + 1),
      ∃! p : Fin (2 * n + 1) × Equiv.Perm (Fin (2 * n)),
        p.2 ∈ canonicalMatchings n ∧ extendMatching p.1 p.2 = σ := by
  intro σ hσ
  have hσ0 : σ 0 = 0 := canonicalMatchings_apply_zero hσ
  have hσ1_ne : σ ⟨1, by omega⟩ ≠ 0 := by
    intro h
    have h01 := congrArg Fin.val (σ.injective (h.trans hσ0.symm))
    simp only [Fin.val_zero] at h01; omega
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hσ1_ne
  let ρ : Equiv.Perm (Fin (2 * (n + 1))) := σ.trans (cycleAfterZero j).symm
  have hρ0 : ρ 0 = 0 := by
    change (cycleAfterZero j).symm (σ 0) = 0
    rw [hσ0, Equiv.symm_apply_eq, cycleAfterZero_zero]
  have hρ1 : ρ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    change (cycleAfterZero j).symm (σ ⟨1, by omega⟩) = ⟨1, by omega⟩
    rw [← hj, Equiv.symm_apply_eq, cycleAfterZero_one]
  have hρ_ge2 : ∀ r : Fin (2 * n), 2 ≤ (ρ ⟨r.1 + 2, by omega⟩ : ℕ) := by
    intro r; by_contra hlt; push Not at hlt
    have hval : (ρ ⟨r.1 + 2, by omega⟩ : ℕ) = 0 ∨ (ρ ⟨r.1 + 2, by omega⟩ : ℕ) = 1 := by omega
    rcases hval with h0 | h1
    · have h : r.1 + 2 = 0 := by
        simpa using congrArg Fin.val
          (ρ.injective (show ρ ⟨r.1 + 2, by omega⟩ = ρ 0 by rw [hρ0]; exact Fin.ext h0))
      omega
    · have h : r.1 + 2 = 1 := by
        simpa [Nat.mod_eq_of_lt (show 1 < 2 * (n + 1) by omega)] using congrArg Fin.val
          (ρ.injective (show ρ ⟨r.1 + 2, by omega⟩ = ρ ⟨1, by omega⟩ by rw [hρ1]; exact Fin.ext h1))
      omega
  have hρ_symm_ge2 : ∀ r : Fin (2 * n), 2 ≤ (ρ.symm ⟨r.1 + 2, by omega⟩ : ℕ) := by
    intro r; by_contra hlt; push Not at hlt
    have hval :
        (ρ.symm ⟨r.1 + 2, by omega⟩ : ℕ) = 0 ∨ (ρ.symm ⟨r.1 + 2, by omega⟩ : ℕ) = 1 := by omega
    rcases hval with h0 | h1
    · have h2 := congrArg ρ (show ρ.symm ⟨r.1 + 2, by omega⟩ = 0 from Fin.ext h0)
      rw [Equiv.apply_symm_apply, hρ0] at h2
      have h : r.1 + 2 = 0 := by simpa using congrArg Fin.val h2
      omega
    · have h2 := congrArg ρ (show ρ.symm ⟨r.1 + 2, by omega⟩ = ⟨1, by omega⟩ from Fin.ext h1)
      rw [Equiv.apply_symm_apply, hρ1] at h2
      have h : r.1 + 2 = 1 := by
        simpa [Nat.mod_eq_of_lt (show 1 < 2 * (n + 1) by omega)] using congrArg Fin.val h2
      omega
  let τ : Equiv.Perm (Fin (2 * n)) :=
    { toFun := fun r ↦ ⟨(ρ ⟨r.1 + 2, by omega⟩ : ℕ) - 2, by
        have := r.isLt; have := (ρ ⟨r.1 + 2, by omega⟩).isLt; omega⟩
      invFun := fun r ↦ ⟨(ρ.symm ⟨r.1 + 2, by omega⟩ : ℕ) - 2, by
        have := r.isLt; have := (ρ.symm ⟨r.1 + 2, by omega⟩).isLt; omega⟩
      left_inv := fun r ↦ by
        apply Fin.ext; have hge := hρ_ge2 r
        have hmk : (⟨(ρ ⟨r.1 + 2, by omega⟩ : ℕ) - 2 + 2, by omega⟩ : Fin (2 * (n + 1))) =
            ρ ⟨r.1 + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
        simp only [hmk, Equiv.symm_apply_apply]; omega
      right_inv := fun r ↦ by
        apply Fin.ext; have hge := hρ_symm_ge2 r
        have hmk : (⟨(ρ.symm ⟨r.1 + 2, by omega⟩ : ℕ) - 2 + 2, by omega⟩ : Fin (2 * (n + 1))) =
            ρ.symm ⟨r.1 + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
        simp only [hmk, Equiv.apply_symm_apply]; omega }
  have hlift : liftTailPerm τ = ρ := by
    ext x
    by_cases hx0 : x.1 = 0
    · rw [show x = 0 from Fin.ext hx0, liftTailPerm_zero, hρ0]
    · by_cases hx1 : x.1 = 1
      · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, liftTailPerm_one, hρ1]
      · let r : Fin (2 * n) := ⟨x.1 - 2, by omega⟩
        rw [show x = ⟨r.1 + 2, by omega⟩ from Fin.ext (by dsimp [r]; omega), liftTailPerm_add_two]
        have hge := hρ_ge2 r; dsimp [τ]; omega
  have hext : extendMatching j τ = σ := by
    rw [extendMatching, hlift]; ext x; simp [ρ]
  have hτ_mem : τ ∈ canonicalMatchings n := by
    rw [mem_canonicalMatchings] at hσ ⊢
    refine ⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
    · have h1 := hσ.1 k.succ; rw [← hext] at h1
      have ha : (⟨2 * k.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨(⟨2 * k.1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by apply Fin.ext; simp; omega
      have hb : (⟨2 * k.succ.1 + 1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨(⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by apply Fin.ext; simp; omega
      rw [ha, hb, extendMatching_add_two, extendMatching_add_two, Fin.succ_lt_succ_iff,
        Fin.succAbove_lt_succAbove_iff] at h1
      exact h1
    · have h2 := hσ.2 k₁.succ k₂.succ (Fin.succ_lt_succ_iff.2 hk); rw [← hext] at h2
      have ha : (⟨2 * k₁.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨(⟨2 * k₁.1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by apply Fin.ext; simp; omega
      have hb : (⟨2 * k₂.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨(⟨2 * k₂.1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by apply Fin.ext; simp; omega
      rw [ha, hb, extendMatching_add_two, extendMatching_add_two, Fin.succ_lt_succ_iff,
        Fin.succAbove_lt_succAbove_iff] at h2
      exact h2
  refine ⟨(j, τ), ⟨hτ_mem, hext⟩, ?_⟩
  rintro ⟨j', τ'⟩ ⟨_, heq⟩
  have hj' : j' = j := by
    have h1 := congrArg (fun π ↦ π ⟨1, by omega⟩) (heq.trans hext.symm)
    rw [extendMatching_one, extendMatching_one] at h1
    exact Fin.succ_injective _ h1
  subst hj'
  have hτ' : τ' = τ := by
    ext r
    have h2 := congrArg (fun π ↦ π ⟨r.1 + 2, by omega⟩) (heq.trans hext.symm)
    rw [extendMatching_add_two, extendMatching_add_two] at h2
    exact congrArg Fin.val (j'.succAbove_right_injective (Fin.succ_injective _ h2))
  subst hτ'; rfl

/-- Recurrence for the cardinality of `canonicalMatchings`:
`(canonicalMatchings (n + 1)).card = (2 * n + 1) * (canonicalMatchings n).card`. -/
theorem card_canonicalMatchings_succ (n : ℕ) :
    (canonicalMatchings (n + 1)).card = (2 * n + 1) * (canonicalMatchings n).card := by
  have hcard :
      (canonicalMatchings (n + 1)).card =
        ((Finset.univ : Finset (Fin (2 * n + 1))) ×ˢ canonicalMatchings n).card := by
    refine (Finset.card_bij (fun p _ ↦ extendMatching p.1 p.2) ?_ ?_ ?_).symm
    · intro p hp; exact extendMatching_mem_canonicalMatchings p.1 (Finset.mem_product.1 hp).2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product] at hp₁ hp₂
      exact (extendMatching_bijection (extendMatching p₁.1 p₁.2)
        (extendMatching_mem_canonicalMatchings p₁.1 hp₁.2)).unique ⟨hp₁.2, rfl⟩ ⟨hp₂.2, heq.symm⟩
    · intro σ hσ
      obtain ⟨p, ⟨hp_mem, hp_eq⟩, _⟩ := extendMatching_bijection σ hσ
      exact ⟨p, Finset.mem_product.2 ⟨Finset.mem_univ p.1, hp_mem⟩, hp_eq⟩
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- **Canonical perfect-matching sum formula for `pfaffianEven`**: over every commutative ring `R`
(with no division by `2` or `n!`), `pfaffianEven A` equals the signed sum over
`canonicalMatchings n` of `∏ k, A (σ (2k)) (σ (2k + 1))`. -/
theorem pfaffianEven_eq_sum_canonicalMatchings {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    pfaffianEven A =
      ∑ σ ∈ canonicalMatchings n,
        (Equiv.Perm.sign σ : ℤ) •
          ∏ k : Fin n, A (σ ⟨2 * k.1, by omega⟩) (σ ⟨2 * k.1 + 1, by omega⟩) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pfaffianEven_succ]
    have hsum :
        ∑ σ ∈ canonicalMatchings (n + 1),
            (Equiv.Perm.sign σ : ℤ) •
              ∏ k : Fin (n + 1), A (σ ⟨2 * k.1, by omega⟩) (σ ⟨2 * k.1 + 1, by omega⟩) =
          ∑ p ∈ (Finset.univ : Finset (Fin (2 * n + 1))) ×ˢ canonicalMatchings n,
            (Equiv.Perm.sign (extendMatching p.1 p.2) : ℤ) •
              ∏ k : Fin (n + 1),
                A (extendMatching p.1 p.2 ⟨2 * k.1, by omega⟩)
                  (extendMatching p.1 p.2 ⟨2 * k.1 + 1, by omega⟩) := by
      refine (Finset.sum_bij (fun p _ ↦ extendMatching p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro p hp; exact extendMatching_mem_canonicalMatchings p.1 (Finset.mem_product.1 hp).2
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_product] at hp₁ hp₂
        exact (extendMatching_bijection (extendMatching p₁.1 p₁.2)
          (extendMatching_mem_canonicalMatchings p₁.1 hp₁.2)).unique ⟨hp₁.2, rfl⟩ ⟨hp₂.2, heq.symm⟩
      · intro σ hσ
        obtain ⟨p, ⟨hp_mem, hp_eq⟩, _⟩ := extendMatching_bijection σ hσ
        exact ⟨p, Finset.mem_product.2 ⟨Finset.mem_univ p.1, hp_mem⟩, hp_eq⟩
    rw [hsum, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Fin.prod_univ_succ]
    have h0 : extendMatching j τ ⟨2 * (0 : Fin (n + 1)).1, by omega⟩ = 0 :=
      extendMatching_zero j τ
    have h1 : extendMatching j τ ⟨2 * (0 : Fin (n + 1)).1 + 1, by omega⟩ = j.succ :=
      extendMatching_one j τ
    have htail :
        (∏ r : Fin n,
          A (extendMatching j τ ⟨2 * r.succ.1, by omega⟩)
            (extendMatching j τ ⟨2 * r.succ.1 + 1, by omega⟩)) =
        ∏ r : Fin n,
          (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))
            (τ ⟨2 * r.1, by omega⟩) (τ ⟨2 * r.1 + 1, by omega⟩) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have ha : (⟨2 * r.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨(⟨2 * r.1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by apply Fin.ext; simp; omega
      have hb : (⟨2 * r.succ.1 + 1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨(⟨2 * r.1 + 1, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by apply Fin.ext; simp; omega
      rw [ha, hb, extendMatching_add_two, extendMatching_add_two]; rfl
    rw [h0, h1, htail, extendMatching_sign]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, zsmul_eq_mul,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring

/-- Permuting the `n` blocks of size `2` on `Fin (2 * n)` via `pairEquiv n`. -/
private def blockPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) :=
  Equiv.permCongr (pairEquiv n) (Equiv.prodCongr ρ (Equiv.refl (Fin 2)))

private theorem blockPerm_even {n : ℕ} (ρ : Equiv.Perm (Fin n)) (k : Fin n) :
    blockPerm ρ ⟨2 * k.1, by omega⟩ = ⟨2 * (ρ k).1, by omega⟩ := by
  rw [← pairEquiv_apply_zero k, ← pairEquiv_apply_zero (ρ k)]
  simp [blockPerm]

private theorem blockPerm_odd {n : ℕ} (ρ : Equiv.Perm (Fin n)) (k : Fin n) :
    blockPerm ρ ⟨2 * k.1 + 1, by omega⟩ = ⟨2 * (ρ k).1 + 1, by omega⟩ := by
  rw [← pairEquiv_apply_one k, ← pairEquiv_apply_one (ρ k)]
  simp [blockPerm]

private theorem blockPerm_one {n : ℕ} : blockPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨⟨k, r⟩, rfl⟩ := (pairEquiv n).surjective x
  simp [blockPerm]

private theorem blockPerm_mul {n : ℕ} (ρ₁ ρ₂ : Equiv.Perm (Fin n)) :
    blockPerm (ρ₁ * ρ₂) = blockPerm ρ₁ * blockPerm ρ₂ := by
  apply Equiv.ext; intro x
  obtain ⟨⟨k, r⟩, rfl⟩ := (pairEquiv n).surjective x
  simp [blockPerm, Equiv.Perm.mul_apply]

private theorem blockPerm_inv {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    (blockPerm ρ)⁻¹ = blockPerm ρ⁻¹ := by
  symm
  rw [eq_inv_iff_mul_eq_one, ← blockPerm_mul, inv_mul_cancel, blockPerm_one]

private theorem blockPerm_sign {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (blockPerm ρ) = 1 := by
  rw [blockPerm, Equiv.Perm.sign_permCongr]
  let φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n × Fin 2) :=
    { toFun := fun π ↦ Equiv.prodCongr π (Equiv.refl (Fin 2))
      map_one' := by ext ⟨k, r⟩ <;> rfl
      map_mul' := fun π₁ π₂ ↦ by ext ⟨k, r⟩ <;> rfl }
  change Equiv.Perm.sign (φ ρ) = 1
  induction ρ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f a b hab ih =>
    rw [map_mul, map_mul, ih, mul_one]
    have hswap :
        φ (Equiv.swap a b) =
          Equiv.swap (a, (0 : Fin 2)) (b, 0) * Equiv.swap (a, (1 : Fin 2)) (b, 1) := by
      apply Equiv.ext
      rintro ⟨k, r⟩
      change (Equiv.swap a b k, r) =
        Equiv.swap (a, (0 : Fin 2)) (b, 0) (Equiv.swap (a, (1 : Fin 2)) (b, 1) (k, r))
      fin_cases r <;>
        simp only [Equiv.swap_apply_def, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one,
          Fin.zero_ne_one, and_true, and_false, ↓reduceIte] <;>
        split_ifs <;> simp_all
    rw [hswap, map_mul, Equiv.Perm.sign_swap (by simp [hab]),
      Equiv.Perm.sign_swap (by simp [hab])]
    simp

/-- Within-pair flip permutation on `Fin n × Fin 2`. -/
private def pairFlipProd {n : ℕ} (b : Fin n → Bool) : Equiv.Perm (Fin n × Fin 2) :=
  { toFun := fun p ↦ (p.1, if b p.1 then Fin.rev p.2 else p.2)
    invFun := fun p ↦ (p.1, if b p.1 then Fin.rev p.2 else p.2)
    left_inv := fun ⟨k, r⟩ ↦ by by_cases hb : b k = true <;> simp [hb]
    right_inv := fun ⟨k, r⟩ ↦ by by_cases hb : b k = true <;> simp [hb] }

private def pairFlipPerm {n : ℕ} (b : Fin n → Bool) : Equiv.Perm (Fin (2 * n)) :=
  Equiv.permCongr (pairEquiv n) (pairFlipProd b)

private theorem pairFlipPerm_even {n : ℕ} (b : Fin n → Bool) (k : Fin n) :
    pairFlipPerm b ⟨2 * k.1, by omega⟩ =
      if b k then ⟨2 * k.1 + 1, by omega⟩ else ⟨2 * k.1, by omega⟩ := by
  rw [← pairEquiv_apply_zero k]
  simp only [pairFlipPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, pairFlipProd,
    Equiv.coe_fn_mk]
  by_cases hb : b k = true <;> simp [hb, pairEquiv_apply_one, pairEquiv_apply_zero]

private theorem pairFlipPerm_odd {n : ℕ} (b : Fin n → Bool) (k : Fin n) :
    pairFlipPerm b ⟨2 * k.1 + 1, by omega⟩ =
      if b k then ⟨2 * k.1, by omega⟩ else ⟨2 * k.1 + 1, by omega⟩ := by
  rw [← pairEquiv_apply_one k]
  simp only [pairFlipPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, pairFlipProd,
    Equiv.coe_fn_mk]
  by_cases hb : b k = true <;> simp [hb, pairEquiv_apply_zero, pairEquiv_apply_one]

private theorem pairFlipPerm_mul_self {n : ℕ} (b : Fin n → Bool) :
    pairFlipPerm b * pairFlipPerm b = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨⟨k, r⟩, rfl⟩ := (pairEquiv n).surjective x
  simp only [pairFlipPerm, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.one_apply]
  congr 1; exact (pairFlipProd b).left_inv (k, r)

private theorem pairFlipPerm_false {n : ℕ} :
    pairFlipPerm (fun _ : Fin n ↦ false) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨⟨k, r⟩, rfl⟩ := (pairEquiv n).surjective x
  simp [pairFlipPerm, pairFlipProd]

private theorem pairFlipPerm_sign {n : ℕ} (b : Fin n → Bool) :
    Equiv.Perm.sign (pairFlipPerm b) = ∏ k : Fin n, if b k then (-1 : ℤˣ) else 1 := by
  rw [pairFlipPerm, Equiv.Perm.sign_permCongr]
  have hgen :
      ∀ (s : Finset (Fin n)),
        Equiv.Perm.sign (pairFlipProd (fun k ↦ decide (k ∈ s))) =
          ∏ k : Fin n, if decide (k ∈ s) then (-1 : ℤˣ) else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : pairFlipProd (fun _ : Fin n ↦ false) = 1 := by
        apply Equiv.ext; rintro ⟨k, r⟩; simp [pairFlipProd]
      simpa using congrArg Equiv.Perm.sign h1
    | insert a s ha ih =>
      have hmul :
          pairFlipProd (fun k ↦ decide (k ∈ insert a s)) =
            Equiv.swap (a, (0 : Fin 2)) (a, 1) * pairFlipProd (fun k ↦ decide (k ∈ s)) := by
        apply Equiv.ext; rintro ⟨k, r⟩
        by_cases hka : k = a
        · subst hka; fin_cases r <;> simp [pairFlipProd, ha, Equiv.Perm.mul_apply]
        · simp only [pairFlipProd, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Finset.mem_insert,
            hka, false_or]
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [hka]) (by simp [hka])]
      rw [hmul, map_mul, Equiv.Perm.sign_swap (by simp), ih]
      have hprod :
          (∏ k : Fin n, if decide (k ∈ insert a s) = true then (-1 : ℤˣ) else 1) =
            (-1 : ℤˣ) * ∏ k : Fin n, if decide (k ∈ s) = true then (-1 : ℤˣ) else 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        simp only [Finset.mem_insert_self, decide_true, ↓reduceIte, ha, decide_false,
          Bool.false_eq_true, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp [Finset.mem_insert, Finset.ne_of_mem_erase hk]
      exact hprod.symm
  let s : Finset (Fin n) := Finset.univ.filter fun k ↦ b k = true
  have hb : b = fun k ↦ decide (k ∈ s) := by funext k; simp [s]
  rw [hb]; exact hgen s

/-- Canonical unique decomposition `σ = σ₀ * blockPerm ρ * pairFlipPerm b` with
`σ₀ ∈ canonicalMatchings n`. -/
private theorem perm_factor_canonicalMatchings {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    ∃! t : Equiv.Perm (Fin (2 * n)) × Equiv.Perm (Fin n) × (Fin n → Bool),
      t.1 ∈ canonicalMatchings n ∧
      t.1 * blockPerm t.2.1 * pairFlipPerm t.2.2 = σ := by
  let b : Fin n → Bool := fun k ↦ decide (σ ⟨2 * k.1 + 1, by omega⟩ < σ ⟨2 * k.1, by omega⟩)
  let σ₁ : Equiv.Perm (Fin (2 * n)) := σ * pairFlipPerm b
  have hσ₁_ord : ∀ k : Fin n, σ₁ ⟨2 * k.1, by omega⟩ < σ₁ ⟨2 * k.1 + 1, by omega⟩ := by
    intro k
    have hne : σ ⟨2 * k.1, by omega⟩ ≠ σ ⟨2 * k.1 + 1, by omega⟩ :=
      fun h ↦ by have := σ.injective h; simp [Fin.ext_iff] at this
    simp only [σ₁, Equiv.Perm.mul_apply, pairFlipPerm_even, pairFlipPerm_odd, b]
    by_cases hlt : σ ⟨2 * k.1 + 1, by omega⟩ < σ ⟨2 * k.1, by omega⟩
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (le_of_not_gt hlt) hne
  let mins : Fin n → Fin (2 * n) := fun k ↦ σ₁ ⟨2 * k.1, by omega⟩
  have hmins_inj : Function.Injective mins := by
    intro k₁ k₂ h
    have hval := congrArg Fin.val (σ₁.injective h); apply Fin.ext; dsimp at hval; omega
  let S : Finset (Fin (2 * n)) := Finset.univ.image mins
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hmins_inj, Finset.card_univ, Fintype.card_fin]
  let ord : Fin n ≃o S := S.orderIsoOfFin hScard
  let minsEquiv : Fin n ≃ S :=
    Equiv.ofBijective (fun k ↦ ⟨mins k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun _ _ h ↦ hmins_inj (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy; exact ⟨k, rfl⟩⟩
  let ρ : Equiv.Perm (Fin n) := minsEquiv.trans ord.symm.toEquiv
  let σ₀ : Equiv.Perm (Fin (2 * n)) := σ₁ * (blockPerm ρ)⁻¹
  have hσ₀_even (k : Fin n) : σ₀ ⟨2 * k.1, by omega⟩ = (ord k : Fin (2 * n)) := by
    change σ₁ ((blockPerm ρ)⁻¹ ⟨2 * k.1, by omega⟩) = _
    rw [blockPerm_inv, blockPerm_even]
    change mins (ρ.symm k) = (ord k : Fin (2 * n))
    exact congrArg Subtype.val (show minsEquiv (ρ.symm k) = ord k by simp [ρ])
  have hσ₀_mem : σ₀ ∈ canonicalMatchings n := by
    rw [mem_canonicalMatchings]
    refine ⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
    · change σ₁ ((blockPerm ρ)⁻¹ ⟨2 * k.1, by omega⟩) <
        σ₁ ((blockPerm ρ)⁻¹ ⟨2 * k.1 + 1, by omega⟩)
      rw [blockPerm_inv, blockPerm_even, blockPerm_odd]; exact hσ₁_ord (ρ⁻¹ k)
    · rw [hσ₀_even k₁, hσ₀_even k₂]; exact ord.strictMono hk
  have hprod : σ₀ * blockPerm ρ * pairFlipPerm b = σ := by
    calc
      σ₀ * blockPerm ρ * pairFlipPerm b
          = (σ₁ * (blockPerm ρ)⁻¹ * blockPerm ρ) * pairFlipPerm b := rfl
      _ = σ₁ * pairFlipPerm b := by rw [inv_mul_cancel_right]
      _ = σ * (pairFlipPerm b * pairFlipPerm b) := by rw [mul_assoc]
      _ = σ := by rw [pairFlipPerm_mul_self, mul_one]
  refine ⟨(σ₀, ρ, b), ⟨hσ₀_mem, hprod⟩, ?_⟩
  rintro ⟨σ₀', ρ', b'⟩ ⟨hσ₀'_mem, hprod'⟩
  have hb'_eq : b' = b := by
    funext k
    have he := congrArg (fun π ↦ π ⟨2 * k.1, by omega⟩) hprod'
    have ho := congrArg (fun π ↦ π ⟨2 * k.1 + 1, by omega⟩) hprod'
    simp only [Equiv.Perm.mul_apply, pairFlipPerm_even, pairFlipPerm_odd] at he ho
    have hord := (mem_canonicalMatchings.1 hσ₀'_mem).1 (ρ' k)
    by_cases hbk : b' k = true
    · simp only [hbk, ↓reduceIte, blockPerm_odd, blockPerm_even] at he ho
      have hlt : σ ⟨2 * k.1 + 1, by omega⟩ < σ ⟨2 * k.1, by omega⟩ := by
        rw [← he, ← ho]; exact hord
      simp [b, hlt, hbk]
    · have hbf : b' k = false := Bool.eq_false_iff.2 hbk
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, blockPerm_odd, blockPerm_even] at he ho
      have hlt : σ ⟨2 * k.1, by omega⟩ < σ ⟨2 * k.1 + 1, by omega⟩ := by
        rw [← he, ← ho]; exact hord
      simp [b, not_lt_of_gt hlt, hbf]
  subst hb'_eq
  have hσ₁' : σ₀' * blockPerm ρ' = σ₁ := by
    calc
      σ₀' * blockPerm ρ'
          = (σ₀' * blockPerm ρ' * pairFlipPerm b) * pairFlipPerm b := by
              rw [mul_assoc, pairFlipPerm_mul_self, mul_one]
      _ = σ * pairFlipPerm b := by rw [hprod']
  have hρ'_eq : ρ' = ρ := by
    have hS' : ∀ k : Fin n, σ₀' ⟨2 * k.1, by omega⟩ ∈ S := by
      intro k
      have hk := congrArg (fun π ↦ π ⟨2 * (ρ'.symm k).1, by omega⟩) hσ₁'
      simp only [Equiv.Perm.mul_apply, blockPerm_even, Equiv.apply_symm_apply] at hk
      rw [hk]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let emb : Fin n ↪o Fin (2 * n) :=
      OrderEmbedding.ofStrictMono (fun k ↦ σ₀' ⟨2 * k.1, by omega⟩)
        (fun k₁ k₂ hk ↦ (mem_canonicalMatchings.1 hσ₀'_mem).2 k₁ k₂ hk)
    have hemb_eq : ∀ k : Fin n, σ₀' ⟨2 * k.1, by omega⟩ = (ord k : Fin (2 * n)) := by
      have h1 : emb = S.orderEmbOfFin hScard :=
        Finset.orderEmbOfFin_unique' hScard (fun k ↦ hS' k)
      intro k; exact congrFun (congrArg DFunLike.coe h1) k
    ext k
    have h2 := congrArg (fun π ↦ π ⟨2 * k.1, by omega⟩) hσ₁'
    simp only [Equiv.Perm.mul_apply, blockPerm_even, hemb_eq] at h2
    have h3 : (ord (ρ' k) : Fin (2 * n)) = (ord (ρ k) : Fin (2 * n)) := by
      rw [h2, ← hσ₀_even (ρ k)]
      change σ₁ ⟨2 * k.1, by omega⟩ = (σ₁ * (blockPerm ρ)⁻¹) ⟨2 * (ρ k).1, by omega⟩
      simp [Equiv.Perm.mul_apply, blockPerm_inv, blockPerm_even]
    exact congrArg Fin.val (ord.injective (Subtype.ext h3))
  subst hρ'_eq
  have hσ₀'_eq : σ₀' = σ₀ := by
    calc
      σ₀' = (σ₀' * blockPerm ρ) * (blockPerm ρ)⁻¹ := by rw [mul_inv_cancel_right]
      _ = σ₁ * (blockPerm ρ)⁻¹ := by rw [hσ₁']
  subst hσ₀'_eq; rfl

/-- **Full symmetric-group Pfaffian formula**: for every skew-symmetric `2n × 2n` matrix `A`
(`Aᵀ = -A`) over a commutative ring `R`,
`((2 ^ n * n.factorial : ℕ) : R) * pfaffianEven A = ∑ σ, sgn(σ) • ∏ k, A (σ (2k)) (σ (2k + 1))`. -/
theorem two_pow_mul_factorial_mul_pfaffianEven_eq_sum_perm {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hA : Aᵀ = -A) :
    ((2 ^ n * n.factorial : ℕ) : R) * pfaffianEven A =
      ∑ σ : Equiv.Perm (Fin (2 * n)),
        (Equiv.Perm.sign σ : ℤ) •
          ∏ k : Fin n, A (σ ⟨2 * k.1, by omega⟩) (σ ⟨2 * k.1 + 1, by omega⟩) := by
  have hskew (x y : Fin (2 * n)) : A y x = -A x y := by
    have h := congrFun (congrFun hA x) y
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  let T :=
    (canonicalMatchings n) ×ˢ
      ((Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ (Finset.univ : Finset (Fin n → Bool)))
  have hbij :
      (∑ σ : Equiv.Perm (Fin (2 * n)),
          (Equiv.Perm.sign σ : ℤ) •
            ∏ k : Fin n, A (σ ⟨2 * k.1, by omega⟩) (σ ⟨2 * k.1 + 1, by omega⟩)) =
        ∑ t ∈ T,
          (Equiv.Perm.sign (t.1 * blockPerm t.2.1 * pairFlipPerm t.2.2) : ℤ) •
            ∏ k : Fin n,
              A ((t.1 * blockPerm t.2.1 * pairFlipPerm t.2.2) ⟨2 * k.1, by omega⟩)
                ((t.1 * blockPerm t.2.1 * pairFlipPerm t.2.2) ⟨2 * k.1 + 1, by omega⟩) := by
    refine (Finset.sum_bij (fun t _ ↦ t.1 * blockPerm t.2.1 * pairFlipPerm t.2.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁.1 ∈ canonicalMatchings n := (Finset.mem_product.1 ht₁).1
      have h2 : t₂.1 ∈ canonicalMatchings n := (Finset.mem_product.1 ht₂).1
      exact (perm_factor_canonicalMatchings
        (t₁.1 * blockPerm t₁.2.1 * pairFlipPerm t₁.2.2)).unique ⟨h1, rfl⟩ ⟨h2, heq.symm⟩
    · intro σ _
      obtain ⟨t, ⟨ht1, ht2⟩, _⟩ := perm_factor_canonicalMatchings σ
      exact ⟨t, Finset.mem_product.2 ⟨ht1, Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩⟩, ht2⟩
  rw [hbij]
  have hterm :
      ∀ t ∈ T,
        (Equiv.Perm.sign (t.1 * blockPerm t.2.1 * pairFlipPerm t.2.2) : ℤ) •
            ∏ k : Fin n,
              A ((t.1 * blockPerm t.2.1 * pairFlipPerm t.2.2) ⟨2 * k.1, by omega⟩)
                ((t.1 * blockPerm t.2.1 * pairFlipPerm t.2.2) ⟨2 * k.1 + 1, by omega⟩) =
          (Equiv.Perm.sign t.1 : ℤ) •
            ∏ k : Fin n, A (t.1 ⟨2 * k.1, by omega⟩) (t.1 ⟨2 * k.1 + 1, by omega⟩) := by
    intro ⟨σ₀, ρ, b⟩ _
    have hsign :
        ((Equiv.Perm.sign (σ₀ * blockPerm ρ * pairFlipPerm b) : ℤ) : R) =
          ((Equiv.Perm.sign σ₀ : ℤ) : R) *
            ∏ k : Fin n, (if b k then (-1 : R) else 1) := by
      rw [map_mul, map_mul, blockPerm_sign, mul_one, pairFlipPerm_sign,
        Units.val_mul, Units.coe_prod, Int.cast_mul, Int.cast_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    have hprod_eq :
        (∏ k : Fin n,
          A ((σ₀ * blockPerm ρ * pairFlipPerm b) ⟨2 * k.1, by omega⟩)
            ((σ₀ * blockPerm ρ * pairFlipPerm b) ⟨2 * k.1 + 1, by omega⟩)) =
        (∏ k : Fin n, (if b k then (-1 : R) else 1)) *
          ∏ k : Fin n, A (σ₀ ⟨2 * k.1, by omega⟩) (σ₀ ⟨2 * k.1 + 1, by omega⟩) := by
      rw [← Fintype.prod_equiv ρ
        (fun k ↦ A (σ₀ ⟨2 * (ρ k).1, by omega⟩) (σ₀ ⟨2 * (ρ k).1 + 1, by omega⟩))
        (fun k ↦ A (σ₀ ⟨2 * k.1, by omega⟩) (σ₀ ⟨2 * k.1 + 1, by omega⟩)) (fun _ ↦ rfl),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [Equiv.Perm.mul_apply, pairFlipPerm_even, pairFlipPerm_odd]
      by_cases hb : b k = true
      · simp only [hb, ↓reduceIte, blockPerm_odd, blockPerm_even]
        rw [hskew]; ring
      · have hbf : b k = false := Bool.eq_false_iff.2 hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, blockPerm_even, blockPerm_odd, one_mul]
    simp only [zsmul_eq_mul, hsign, hprod_eq]
    have hsq : (∏ k : Fin n, if b k then (-1 : R) else 1) *
        (∏ k : Fin n, if b k then (-1 : R) else 1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      split_ifs <;> simp
    calc
      ((Equiv.Perm.sign σ₀ : ℤ) : R) * (∏ k : Fin n, if b k then (-1 : R) else 1) *
          ((∏ k : Fin n, if b k then (-1 : R) else 1) *
            ∏ k : Fin n, A (σ₀ ⟨2 * k.1, by omega⟩) (σ₀ ⟨2 * k.1 + 1, by omega⟩))
          = ((Equiv.Perm.sign σ₀ : ℤ) : R) *
              ((∏ k : Fin n, if b k then (-1 : R) else 1) *
                (∏ k : Fin n, if b k then (-1 : R) else 1)) *
              ∏ k : Fin n, A (σ₀ ⟨2 * k.1, by omega⟩) (σ₀ ⟨2 * k.1 + 1, by omega⟩) := by ring
      _ = ((Equiv.Perm.sign σ₀ : ℤ) : R) *
            ∏ k : Fin n, A (σ₀ ⟨2 * k.1, by omega⟩) (σ₀ ⟨2 * k.1 + 1, by omega⟩) := by
          rw [hsq, mul_one]
  rw [Finset.sum_congr rfl hterm]
  simp only [T, Finset.sum_product, Finset.sum_const, Finset.card_product, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_perm, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← pfaffianEven_eq_sum_canonicalMatchings]
  push_cast
  ring

end PerfectMatchings

/-! ### 5. Exterior-Algebra Bivector and Top Exterior Power Characterization -/

section ExteriorAlgebraBivector

variable {R : Type*} [CommRing R]

/-- The canonical bivector `ω_A = ∑_{i < j} A_{ij} (e_i ∧ e_j)` in
`ExteriorAlgebra R (Fin m → R)` associated to an `m × m` matrix `A`. -/
noncomputable def bivectorOfMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    ExteriorAlgebra R (Fin m → R) :=
  ∑ i : Fin m, ∑ j : Fin m,
    if i < j then
      A i j • (ExteriorAlgebra.ι R (Pi.basisFun R (Fin m) i) *
        ExteriorAlgebra.ι R (Pi.basisFun R (Fin m) j))
    else 0

/-- Definitional unfolding of `bivectorOfMatrix`. -/
theorem bivectorOfMatrix_def {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    bivectorOfMatrix A =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then
          A i j • (ExteriorAlgebra.ι R (Pi.basisFun R (Fin m) i) *
            ExteriorAlgebra.ι R (Pi.basisFun R (Fin m) j))
        else 0 := by
  rfl

/-- Expression of `bivectorOfMatrix A` in terms of the canonical exterior basis
`b.ExteriorAlgebra {i, j}` using `exteriorWedge_finset_mul`. -/
theorem bivectorOfMatrix_eq_sum_basis {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    bivectorOfMatrix A =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then A i j • (Pi.basisFun R (Fin m)).ExteriorAlgebra {i, j} else 0 := by
  rw [bivectorOfMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · have hdisj : Disjoint ({i} : Finset (Fin m)) {j} :=
      Finset.disjoint_singleton.2 (ne_of_lt hij)
    have hsign : finsetKoszulSign ({i} : Finset (Fin m)) {j} = 1 := by
      rw [finsetKoszulSign_singleton_singleton]
      simp [not_lt_of_gt hij]
    rw [← exteriorWedge_finset_singleton, ← exteriorWedge_finset_singleton,
      exteriorWedge_finset_mul _ hdisj, hsign, one_zsmul, Finset.singleton_union]
  · rfl

@[simp, grind =]
theorem bivectorOfMatrix_zero (m : ℕ) :
    bivectorOfMatrix (0 : Matrix (Fin m) (Fin m) R) = 0 := by
  simp [bivectorOfMatrix_def]

theorem bivectorOfMatrix_smul {m : ℕ} (c : R) (A : Matrix (Fin m) (Fin m) R) :
    bivectorOfMatrix (c • A) = c • bivectorOfMatrix A := by
  simp only [bivectorOfMatrix_def, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [mul_smul]
  · simp

theorem bivectorOfMatrix_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    bivectorOfMatrix (A + B) = bivectorOfMatrix A + bivectorOfMatrix B := by
  simp only [bivectorOfMatrix_def, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [add_smul]
  · simp

private theorem bivectorOfMatrix_eq_sum_strictPairs {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    bivectorOfMatrix A =
      ∑ p : {p : Fin m × Fin m // p.1 < p.2},
        A p.1.1 p.1.2 •
          (ExteriorAlgebra.ι R (Pi.basisFun R (Fin m) p.1.1) *
            ExteriorAlgebra.ι R (Pi.basisFun R (Fin m) p.1.2)) := by
  rw [bivectorOfMatrix_def, ← Finset.sum_product', ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (p : {p : Fin m × Fin m // p.1 < p.2}) _ ↦ p.1)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro p _; exact Finset.mem_filter.2 ⟨Finset.mem_univ p.1, p.2⟩
  · intro p₁ _ p₂ _ h; exact Subtype.ext h
  · intro q hq; exact ⟨⟨q, (Finset.mem_filter.1 hq).2⟩, Finset.mem_univ _, rfl⟩

private theorem sum_pow_eq_sum_list_prod {S ι : Type*} [Semiring S] [Fintype ι]
    (f : ι → S) :
    ∀ k : ℕ, (∑ x : ι, f x) ^ k = ∑ g : Fin k → ι, (List.ofFn fun r : Fin k ↦ f (g r)).prod
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', sum_pow_eq_sum_list_prod f k, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ p₂ _ h
      ext
      · exact congrFun h 0
      · exact congrFun (congrArg Fin.tail h) _
    · intro g _; exact ⟨(g 0, Fin.tail g), Finset.mem_univ _, Fin.cons_self_tail g⟩
    · intro p _; simp [List.ofFn_succ]

private theorem list_prod_pairs_eq_ιMulti {M : Type*} [AddCommGroup M] [Module R M] :
    ∀ (n : ℕ) (v : Fin (2 * n) → M),
      (List.ofFn fun k : Fin n ↦
          ExteriorAlgebra.ι R (v ⟨2 * k.1, by omega⟩) *
            ExteriorAlgebra.ι R (v ⟨2 * k.1 + 1, by omega⟩)).prod =
        ExteriorAlgebra.ιMulti R (2 * n) v
  | 0, v => by simp [ExteriorAlgebra.ιMulti_apply]
  | n + 1, v => by
    rw [List.ofFn_succ, List.prod_cons]
    have htail :
        (List.ofFn fun k : Fin n ↦
            ExteriorAlgebra.ι R (v ⟨2 * k.succ.1, by omega⟩) *
              ExteriorAlgebra.ι R (v ⟨2 * k.succ.1 + 1, by omega⟩)).prod =
          ExteriorAlgebra.ιMulti R (2 * n) (fun r : Fin (2 * n) ↦ v ⟨r.1 + 2, by omega⟩) := by
      rw [← list_prod_pairs_eq_ιMulti n (fun r : Fin (2 * n) ↦ v ⟨r.1 + 2, by omega⟩)]
      congr 1
    rw [htail, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]
    have hlist :
        (List.ofFn fun i : Fin (2 * (n + 1)) ↦ ExteriorAlgebra.ι R (v i)) =
          ExteriorAlgebra.ι R (v ⟨0, by omega⟩) ::
            ExteriorAlgebra.ι R (v ⟨1, by omega⟩) ::
              (List.ofFn fun r : Fin (2 * n) ↦ ExteriorAlgebra.ι R (v ⟨r.1 + 2, by omega⟩)) := by
      apply List.ext_getElem (by simp)
      intro i hi₁ _
      match i with
      | 0 => simp
      | 1 => simp
      | i + 2 => simp [List.getElem_ofFn]
    rw [hlist, List.prod_cons, List.prod_cons, mul_assoc]
    rfl

private def flattenPairs {n : ℕ}
    (g : Fin n → {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2}) : Fin (2 * n) → Fin (2 * n) :=
  fun x ↦
    if x.1 % 2 = 0 then (g ⟨x.1 / 2, by omega⟩).1.1
    else (g ⟨x.1 / 2, by omega⟩).1.2

private theorem flattenPairs_even {n : ℕ}
    (g : Fin n → {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2}) (k : Fin n) :
    flattenPairs g ⟨2 * k.1, by omega⟩ = (g k).1.1 := by
  have hmod : (2 * k.1) % 2 = 0 := by omega
  have hdiv : (2 * k.1) / 2 = k.1 := by omega
  simp [flattenPairs, hmod, hdiv]

private theorem flattenPairs_odd {n : ℕ}
    (g : Fin n → {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2}) (k : Fin n) :
    flattenPairs g ⟨2 * k.1 + 1, by omega⟩ = (g k).1.2 := by
  have hmod : (2 * k.1 + 1) % 2 = 1 := by omega
  have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
  simp [flattenPairs, hmod, hdiv]

private theorem list_prod_smul {S M : Type*} [CommRing S] [Semiring M] [Algebra S M] :
    ∀ (k : ℕ) (c : Fin k → S) (v : Fin k → M),
      (List.ofFn fun r : Fin k ↦ c r • v r).prod =
        (∏ r : Fin k, c r) • (List.ofFn v).prod
  | 0, _, _ => by simp
  | k + 1, c, v => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_smul k (fun r ↦ c r.succ) (fun r ↦ v r.succ),
      Fin.prod_univ_succ, smul_mul_assoc, mul_smul_comm, smul_smul, List.ofFn_succ, List.prod_cons]

/-- The top basis multivector `(Pi.basisFun R (Fin m)).ExteriorAlgebra Finset.univ` equals
`ExteriorAlgebra.ιMulti R m (Pi.basisFun R (Fin m))`. -/
theorem exteriorBasis_univ_eq_ιMulti (m : ℕ) :
    (Pi.basisFun R (Fin m)).ExteriorAlgebra (Finset.univ : Finset (Fin m)) =
      ExteriorAlgebra.ιMulti R m (Pi.basisFun R (Fin m)) := by
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  rw [ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun R (Fin m)) hcard]
  simp only [ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  let idEmb : Fin m ↪o Fin m := OrderEmbedding.ofStrictMono id strictMono_id
  have hord : (Finset.univ : Finset (Fin m)).orderEmbOfFin hcard = idEmb :=
    (Finset.orderEmbOfFin_unique' (f := idEmb) hcard (fun _ ↦ Finset.mem_univ _)).symm
  congr 1
  funext i
  exact congrArg (Pi.basisFun R (Fin m)) (congrFun (congrArg DFunLike.coe hord) i)

/-- **Top exterior power characterization of the Pfaffian**: over every commutative ring `R`
(with no invertibility assumption on `n!`), the `n`-th exterior power of the canonical bivector
`bivectorOfMatrix A` satisfies
`bivectorOfMatrix A ^ n = (n.factorial : R) • pfaffianEven A • e_{Finset.univ}`
in `ExteriorAlgebra R (Fin (2 * n) → R)`. -/
theorem bivectorOfMatrix_pow_eq_factorial_smul_pfaffianEven {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    bivectorOfMatrix A ^ n =
      (n.factorial : R) • pfaffianEven A •
        (Pi.basisFun R (Fin (2 * n))).ExteriorAlgebra (Finset.univ : Finset (Fin (2 * n))) := by
  let b := Pi.basisFun R (Fin (2 * n))
  rw [bivectorOfMatrix_eq_sum_strictPairs, sum_pow_eq_sum_list_prod]
  have hterm :
      ∀ g : Fin n → {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2},
        (List.ofFn fun k : Fin n ↦
            A (g k).1.1 (g k).1.2 •
              (ExteriorAlgebra.ι R (b (g k).1.1) * ExteriorAlgebra.ι R (b (g k).1.2))).prod =
          (∏ k : Fin n, A (g k).1.1 (g k).1.2) •
            ExteriorAlgebra.ιMulti R (2 * n) (b ∘ flattenPairs g) := by
    intro g
    rw [list_prod_smul]
    congr 1
    rw [← list_prod_pairs_eq_ιMulti n (b ∘ flattenPairs g)]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi₁ _
    simp only [List.getElem_ofFn, Function.comp_apply]
    let k : Fin n := ⟨i, by simpa using hi₁⟩
    change ExteriorAlgebra.ι R (b (g k).1.1) * ExteriorAlgebra.ι R (b (g k).1.2) =
      ExteriorAlgebra.ι R (b (flattenPairs g ⟨2 * k.1, by omega⟩)) *
        ExteriorAlgebra.ι R (b (flattenPairs g ⟨2 * k.1 + 1, by omega⟩))
    rw [flattenPairs_even g k, flattenPairs_odd g k]
  rw [Finset.sum_congr rfl fun g _ ↦ hterm g]
  let good : Finset (Fin n → {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2}) :=
    Finset.univ.filter fun g ↦ Function.Injective (flattenPairs g)
  have hfilter :
      (∑ g : Fin n → {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2},
          (∏ k : Fin n, A (g k).1.1 (g k).1.2) •
            ExteriorAlgebra.ιMulti R (2 * n) (b ∘ flattenPairs g)) =
        ∑ g ∈ good,
          (∏ k : Fin n, A (g k).1.1 (g k).1.2) •
            ExteriorAlgebra.ιMulti R (2 * n) (b ∘ flattenPairs g) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g _ hnot
    have hnotinj : ¬ Function.Injective (flattenPairs g) := by simpa [good] using hnot
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    obtain ⟨x, y, hxy, hne⟩ := hnotinj
    rw [(ExteriorAlgebra.ιMulti R (2 * n)).map_eq_zero_of_eq (b ∘ flattenPairs g)
      (by simp [hxy]) hne, smul_zero]
  rw [hfilter]
  let pairToTuple :
      Equiv.Perm (Fin (2 * n)) × Equiv.Perm (Fin n) →
        Fin n → {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2} := fun p ↦
    if h : p.1 ∈ canonicalMatchings n then
      fun k ↦
        ⟨((p.1 * blockPerm p.2) ⟨2 * k.1, by omega⟩,
          (p.1 * blockPerm p.2) ⟨2 * k.1 + 1, by omega⟩), by
          simp only [Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd]
          exact (mem_canonicalMatchings.1 h).1 (p.2 k)⟩
    else
      fun k ↦ ⟨(⟨0, by have := k.isLt; omega⟩, ⟨1, by have := k.isLt; omega⟩), by simp⟩
  have hflat : ∀ p : Equiv.Perm (Fin (2 * n)) × Equiv.Perm (Fin n),
      p.1 ∈ canonicalMatchings n → flattenPairs (pairToTuple p) = ⇑(p.1 * blockPerm p.2) := by
    intro p hp1; funext x; simp only [flattenPairs, pairToTuple, hp1, ↓reduceDIte]
    by_cases hpar : x.1 % 2 = 0 <;>
      (simp only [hpar, ↓reduceIte]; apply congrArg (p.1 * blockPerm p.2)
       apply Fin.ext; dsimp; omega)
  have hbij :
      (∑ g ∈ good,
          (∏ k : Fin n, A (g k).1.1 (g k).1.2) •
            ExteriorAlgebra.ιMulti R (2 * n) (b ∘ flattenPairs g)) =
        ∑ p ∈ canonicalMatchings n ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (∏ k : Fin n, A ((p.1 * blockPerm p.2) ⟨2 * k.1, by omega⟩)
            ((p.1 * blockPerm p.2) ⟨2 * k.1 + 1, by omega⟩)) •
            ExteriorAlgebra.ιMulti R (2 * n) (b ∘ ⇑(p.1 * blockPerm p.2)) := by
    refine (Finset.sum_bij (fun p _ ↦ pairToTuple p) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflat p (Finset.mem_product.1 hp).1]
      exact (p.1 * blockPerm p.2).injective
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 ∈ canonicalMatchings n := (Finset.mem_product.1 hp₁).1
      have h2 : p₂.1 ∈ canonicalMatchings n := (Finset.mem_product.1 hp₂).1
      have hperm_eq : p₁.1 * blockPerm p₁.2 = p₂.1 * blockPerm p₂.2 := by
        apply Equiv.ext; intro x
        by_cases hpar : x.1 % 2 = 0
        · let k : Fin n := ⟨x.1 / 2, by omega⟩
          rw [show x = ⟨2 * k.1, by omega⟩ from Fin.ext (by dsimp [k]; omega)]
          have h := congrArg (fun f ↦ (f k).1.1) heq
          simp only [pairToTuple, h1, h2, ↓reduceDIte] at h; exact h
        · let k : Fin n := ⟨x.1 / 2, by omega⟩
          rw [show x = ⟨2 * k.1 + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega)]
          have h := congrArg (fun f ↦ (f k).1.2) heq
          simp only [pairToTuple, h1, h2, ↓reduceDIte] at h; exact h
      have ht := (perm_factor_canonicalMatchings (p₁.1 * blockPerm p₁.2)).unique
        (y₁ := (p₁.1, p₁.2, fun _ ↦ false)) (y₂ := (p₂.1, p₂.2, fun _ ↦ false))
        ⟨h1, by rw [pairFlipPerm_false, mul_one]⟩
        ⟨h2, by rw [pairFlipPerm_false, mul_one, hperm_eq]⟩
      exact Prod.ext (congrArg (fun q ↦ q.1) ht) (congrArg (fun q ↦ q.2.1) ht)
    · intro g hg
      have hinj : Function.Injective (flattenPairs g) := (Finset.mem_filter.1 hg).2
      let σ : Equiv.Perm (Fin (2 * n)) :=
        Equiv.ofBijective (flattenPairs g) ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
      obtain ⟨⟨σ₀, ρ, fl⟩, ⟨hσ₀, hfac⟩, _⟩ := perm_factor_canonicalMatchings σ
      have hfl : fl = fun _ ↦ false := by
        funext k; by_contra hne
        have htrue : fl k = true := Bool.eq_true_of_not_eq_false hne
        have h1 : (σ₀ * blockPerm ρ * pairFlipPerm fl) ⟨2 * k.1, by omega⟩ = (g k).1.1 :=
          (congrArg (fun π ↦ π ⟨2 * k.1, by omega⟩) hfac).trans (flattenPairs_even g k)
        have h2 : (σ₀ * blockPerm ρ * pairFlipPerm fl) ⟨2 * k.1 + 1, by omega⟩ = (g k).1.2 :=
          (congrArg (fun π ↦ π ⟨2 * k.1 + 1, by omega⟩) hfac).trans (flattenPairs_odd g k)
        simp only [Equiv.Perm.mul_apply, pairFlipPerm_even, pairFlipPerm_odd, htrue, ↓reduceIte,
          blockPerm_odd, blockPerm_even] at h1 h2
        have hord := (mem_canonicalMatchings.1 hσ₀).1 (ρ k)
        rw [h1, h2] at hord; exact lt_asymm (g k).2 hord
      subst hfl; rw [pairFlipPerm_false, mul_one] at hfac
      refine ⟨(σ₀, ρ), Finset.mem_product.2 ⟨hσ₀, Finset.mem_univ ρ⟩, ?_⟩
      funext k; apply Subtype.ext; apply Prod.ext
      · simp only [pairToTuple, hσ₀, ↓reduceDIte]
        exact (congrArg (fun π ↦ π ⟨2 * k.1, by omega⟩) hfac).trans (flattenPairs_even g k)
      · simp only [pairToTuple, hσ₀, ↓reduceDIte]
        exact (congrArg (fun π ↦ π ⟨2 * k.1 + 1, by omega⟩) hfac).trans (flattenPairs_odd g k)
    · intro p hp
      have hp1 : p.1 ∈ canonicalMatchings n := (Finset.mem_product.1 hp).1
      rw [hflat p hp1]; simp only [pairToTuple, hp1, ↓reduceDIte]
  rw [hbij, Finset.sum_product]
  have hinner :
      ∀ σ₀ ∈ canonicalMatchings n,
        (∑ ρ : Equiv.Perm (Fin n),
          (∏ k : Fin n, A ((σ₀ * blockPerm ρ) ⟨2 * k.1, by omega⟩)
            ((σ₀ * blockPerm ρ) ⟨2 * k.1 + 1, by omega⟩)) •
            ExteriorAlgebra.ιMulti R (2 * n) (b ∘ ⇑(σ₀ * blockPerm ρ))) =
        (n.factorial : R) •
          ((Equiv.Perm.sign σ₀ : ℤ) •
            ∏ k : Fin n, A (σ₀ ⟨2 * k.1, by omega⟩) (σ₀ ⟨2 * k.1 + 1, by omega⟩)) •
            ExteriorAlgebra.ιMulti R (2 * n) b := by
    intro σ₀ _
    have hconst :
        ∀ ρ : Equiv.Perm (Fin n),
          (∏ k : Fin n, A ((σ₀ * blockPerm ρ) ⟨2 * k.1, by omega⟩)
            ((σ₀ * blockPerm ρ) ⟨2 * k.1 + 1, by omega⟩)) •
            ExteriorAlgebra.ιMulti R (2 * n) (b ∘ ⇑(σ₀ * blockPerm ρ)) =
          ((Equiv.Perm.sign σ₀ : ℤ) •
            ∏ k : Fin n, A (σ₀ ⟨2 * k.1, by omega⟩) (σ₀ ⟨2 * k.1 + 1, by omega⟩)) •
            ExteriorAlgebra.ιMulti R (2 * n) b := by
      intro ρ
      have hprod :
          (∏ k : Fin n, A ((σ₀ * blockPerm ρ) ⟨2 * k.1, by omega⟩)
            ((σ₀ * blockPerm ρ) ⟨2 * k.1 + 1, by omega⟩)) =
          ∏ k : Fin n, A (σ₀ ⟨2 * k.1, by omega⟩) (σ₀ ⟨2 * k.1 + 1, by omega⟩) := by
        simp only [Equiv.Perm.mul_apply, blockPerm_even, blockPerm_odd]
        exact Fintype.prod_equiv ρ _ _ (fun _ ↦ rfl)
      have hι :
          ExteriorAlgebra.ιMulti R (2 * n) (b ∘ ⇑(σ₀ * blockPerm ρ)) =
            (Equiv.Perm.sign σ₀ : ℤ) • ExteriorAlgebra.ιMulti R (2 * n) b := by
        rw [AlternatingMap.map_perm, map_mul, blockPerm_sign, mul_one, Units.smul_def]
      rw [hprod, hι, smul_comm, smul_assoc]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul R]
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, ← Finset.sum_smul,
    ← pfaffianEven_eq_sum_canonicalMatchings, exteriorBasis_univ_eq_ιMulti]

end ExteriorAlgebraBivector

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `4 × 4` alternating integer matrix with `pfaffianEven A = 5` and `A.det = 25`,
witnessing non-degeneracy of `pfaffianEven` and Cayley's determinant-square identity. -/
theorem exists_alternating_int_pfaffianEven_eq_five :
    ∃ A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ,
      Aᵀ = -A ∧ (∀ i, A i i = 0) ∧ pfaffianEven A = 5 ∧ A.det = 25 := by
  let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
    Matrix.of ![![0, 1, 1, 2], ![-1, 0, 3, 1], ![-1, -3, 0, 0], ![-2, -1, 0, 0]]
  have hA : Aᵀ = -A := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hd : ∀ i, A i i = 0 := by
    intro i; fin_cases i <;> decide
  have hpf : pfaffianEven A = 5 := by
    rw [pfaffianEven_two]
    decide
  have hdet : A.det = 25 := by
    rw [← pfaffianEven_sq_eq_det hA hd, hpf]
    norm_num
  exact ⟨A, hA, hd, hpf, hdet⟩

/-- Characteristic-`2` witness: over `ZMod 2`, there exists a `4 × 4` alternating matrix with
`pfaffianEven A = 1` and `A.det = 1`, even though `2! = 0` in `ZMod 2`. -/
theorem exists_alternating_zmod_two_pfaffianEven_eq_one :
    ∃ A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2),
      Aᵀ = -A ∧ (∀ i, A i i = 0) ∧ pfaffianEven A = 1 ∧ A.det = 1 := by
  refine ⟨Matrix.splitSymplectic (ZMod 2) 2, Matrix.transpose_splitSymplectic (ZMod 2) 2,
    Matrix.splitSymplectic_apply_self (ZMod 2) 2, ?_, Matrix.det_splitSymplectic (ZMod 2) 2⟩
  rw [pfaffianEven_def, Matrix.pfaffian_splitSymplectic]
  decide

/-- Sharpness witness for the zero-diagonal hypothesis in `pfaffianEven_sq_eq_det`:
over `ZMod 2`, the `4 × 4` identity matrix satisfies `Iᵀ = -I` and `I.det = 1`, yet
`pfaffianEven I = 0`, so `pfaffianEven I ^ 2 ≠ I.det`. -/
theorem exists_zmod_two_skew_pfaffianEven_sq_ne_det :
    ∃ A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2),
      Aᵀ = -A ∧ A.det = 1 ∧ pfaffianEven A = 0 ∧ pfaffianEven A ^ 2 ≠ A.det :=
  Matrix.exists_zmod_two_transpose_eq_neg_pfaffian_sq_ne_det

end Witnesses

end LinearAlgebra.Pfaffian
