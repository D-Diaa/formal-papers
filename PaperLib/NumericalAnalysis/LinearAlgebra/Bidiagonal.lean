module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Bidiagonal Matrices, Golub–Kahan Tridiagonalization, and Relative Perturbation

Structural, spectral, and relative perturbation theory for bidiagonal matrices and their even and
odd Golub–Kahan tridiagonalizations: bidiagonal predicates/constructors, perfect-shuffle
Golub–Kahan matrices and sign involution, exact SVD spectral decompositions and coupled residual
identity over `ℝ`, bidiagonal Euclidean norm bound, and Demmel–Kahan relative perturbation bounds.

## Main declarations

* `Matrix.IsUpperBidiagonal`, `Matrix.IsLowerBidiagonal`, `Matrix.upperBidiag`,
  `Matrix.rectUpperBidiag`, `Matrix.det_upperBidiag`
* `Matrix.perfectShuffleEquiv`, `Matrix.perfectShuffleMatrix`, `Matrix.golubKahanMatrix`,
  `Matrix.oddPerfectShuffleEquiv`, `Matrix.oddPerfectShuffleMatrix`,
  `Matrix.oddGolubKahanMatrix`, `Matrix.det_oddGolubKahanMatrix_eq_zero`, `Matrix.gkSignMatrix`
* `Matrix.golubKahan_coupled_residual_sq`, `Matrix.golubKahan_svd_spectral`,
  `Matrix.oddGolubKahanBasis`, `Matrix.oddGolubKahan_svd_spectral`
* `Matrix.IsUpperBidiagonal.norm_toEuclideanLin_mul_le`,
  `Matrix.exists_diag_mul_upperBidiag_mul_diag`,
  `Matrix.exists_diag_mul_rectUpperBidiag_mul_diag`,
  `Matrix.demmelKahan_singularValues_bounds`, `Matrix.demmelKahan_rect_singularValues_bounds`
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Bidiagonal predicates and constructors -/

section BidiagonalZero

variable {R : Type*} [Zero R]

/-- A matrix `B : Matrix (Fin m) (Fin n) R` is *upper bidiagonal* if every entry outside the main
diagonal (`j = i`) and first superdiagonal (`j = i + 1`) vanishes. -/
def IsUpperBidiagonal {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (j : ℕ) ≠ (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1 → B i j = 0

/-- Definitional characterization of `Matrix.IsUpperBidiagonal`. -/
theorem isUpperBidiagonal_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) :
    B.IsUpperBidiagonal ↔
      ∀ (i : Fin m) (j : Fin n), (j : ℕ) ≠ (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1 → B i j = 0 := Iff.rfl

@[simp, grind =] theorem isUpperBidiagonal_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} :
    B.IsUpperBidiagonal ↔
      ∀ (i : Fin m) (j : Fin n), (j : ℕ) ≠ (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1 → B i j = 0 := Iff.rfl

/-- The zero matrix is upper bidiagonal. -/
theorem isUpperBidiagonal_zero {m n : ℕ} :
    (0 : Matrix (Fin m) (Fin n) R).IsUpperBidiagonal := fun _ _ _ ↦ rfl

/-- Every diagonal matrix is upper bidiagonal. -/
theorem isUpperBidiagonal_diagonal {n : ℕ} (d : Fin n → R) : (diagonal d).IsUpperBidiagonal :=
  fun _ _ hij ↦ diagonal_apply_ne d fun h ↦ hij.1 (congrArg Fin.val h.symm)

/-- Scalar multiplication preserves `Matrix.IsUpperBidiagonal`. -/
theorem IsUpperBidiagonal.smul {S : Type*} [SMulZeroClass S R] {m n : ℕ} (c : S)
    {B : Matrix (Fin m) (Fin n) R} (hB : B.IsUpperBidiagonal) : (c • B).IsUpperBidiagonal :=
  fun i j hij ↦ by rw [Matrix.smul_apply, hB i j hij, smul_zero]

/-- Every square upper bidiagonal matrix is tridiagonal. -/
theorem IsUpperBidiagonal.isTridiagonal {n : ℕ} {B : Matrix (Fin n) (Fin n) R}
    (hB : B.IsUpperBidiagonal) : B.IsTridiagonal :=
  isTridiagonal_iff.mpr fun i j hij ↦ hB i j ⟨by omega, by omega⟩

/-- A matrix `B : Matrix (Fin m) (Fin n) R` is *lower bidiagonal* if every entry outside the main
diagonal (`i = j`) and first subdiagonal (`i = j + 1`) vanishes. -/
def IsLowerBidiagonal {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1 → B i j = 0

/-- Definitional characterization of `Matrix.IsLowerBidiagonal`. -/
theorem isLowerBidiagonal_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) :
    B.IsLowerBidiagonal ↔
      ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1 → B i j = 0 := Iff.rfl

@[simp, grind =] theorem isLowerBidiagonal_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} :
    B.IsLowerBidiagonal ↔
      ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1 → B i j = 0 := Iff.rfl

/-- A matrix transpose `Bᵀ` is lower bidiagonal if and only if `B` is upper bidiagonal. -/
theorem isLowerBidiagonal_transpose_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} :
    Bᵀ.IsLowerBidiagonal ↔ B.IsUpperBidiagonal :=
  ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ h j i hij⟩

section UpperBidiag
variable {n : ℕ} (d : Fin n → R) (e : Fin (n - 1) → R)
/-- Explicit square `n × n` upper bidiagonal matrix with main diagonal `d` and superdiagonal `e`. -/
def upperBidiag : Matrix (Fin n) (Fin n) R :=
  of fun (i j : Fin n) ↦
    if (i : ℕ) = (j : ℕ) then d i
    else if h : (i : ℕ) + 1 = (j : ℕ) then e ⟨(i : ℕ), by omega⟩ else 0

/-- Definitional expansion of `Matrix.upperBidiag`. -/
theorem upperBidiag_def : upperBidiag d e = of fun (i j : Fin n) ↦
    if (i : ℕ) = (j : ℕ) then d i
    else if h : (i : ℕ) + 1 = (j : ℕ) then e ⟨(i : ℕ), by omega⟩ else 0 := rfl

@[simp, grind =] theorem upperBidiag_apply_self (i : Fin n) : upperBidiag d e i i = d i := by
  simp [upperBidiag]

@[simp, grind =] theorem upperBidiag_apply_superdiag (i : Fin (n - 1)) :
    upperBidiag d e ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ = e i := by simp [upperBidiag]

/-- Superdiagonal entry `(i, j)` of `Matrix.upperBidiag d e` when `j = i + 1`. -/
theorem upperBidiag_apply_of_eq_add_one {i j : Fin n} (hij : (j : ℕ) = (i : ℕ) + 1) :
    upperBidiag d e i j = e ⟨(i : ℕ), by omega⟩ := by
  simp [upperBidiag, show (i : ℕ) ≠ (j : ℕ) by omega, hij.symm]

/-- Off-band entries of `Matrix.upperBidiag d e` vanish. -/
theorem upperBidiag_apply_of_ne {i j : Fin n} (hij : (j : ℕ) ≠ i ∧ (j : ℕ) ≠ (i : ℕ) + 1) :
    upperBidiag d e i j = 0 := by
  simp [upperBidiag, show (i : ℕ) ≠ (j : ℕ) by omega, show (i : ℕ) + 1 ≠ (j : ℕ) by omega]

/-- `Matrix.upperBidiag d e` is upper bidiagonal. -/
theorem isUpperBidiagonal_upperBidiag : (upperBidiag d e).IsUpperBidiagonal :=
  fun _ _ hij ↦ upperBidiag_apply_of_ne d e hij
end UpperBidiag

section RectUpperBidiag
variable {k : ℕ} (d e : Fin k → R)
/-- Explicit rectangular `k × (k + 1)` upper bidiagonal matrix with diagonal `d` at `(i, i)` and
superdiagonal `e` at `(i, i + 1)`. -/
def rectUpperBidiag : Matrix (Fin k) (Fin (k + 1)) R :=
  of fun (i : Fin k) (j : Fin (k + 1)) ↦
    if (j : ℕ) = (i : ℕ) then d i else if (j : ℕ) = (i : ℕ) + 1 then e i else 0

/-- Definitional expansion of `Matrix.rectUpperBidiag`. -/
theorem rectUpperBidiag_def : rectUpperBidiag d e = of fun (i : Fin k) (j : Fin (k + 1)) ↦
    if (j : ℕ) = (i : ℕ) then d i else if (j : ℕ) = (i : ℕ) + 1 then e i else 0 := rfl

@[simp, grind =] theorem rectUpperBidiag_apply_castSucc (i : Fin k) :
    rectUpperBidiag d e i i.castSucc = d i := by simp [rectUpperBidiag]

@[simp, grind =] theorem rectUpperBidiag_apply_succ (i : Fin k) :
    rectUpperBidiag d e i i.succ = e i := by simp [rectUpperBidiag]

/-- Off-band entries of `Matrix.rectUpperBidiag d e` vanish. -/
theorem rectUpperBidiag_apply_of_ne {i : Fin k} {j : Fin (k + 1)}
    (hij : (j : ℕ) ≠ i ∧ (j : ℕ) ≠ (i : ℕ) + 1) : rectUpperBidiag d e i j = 0 := by
  simp [rectUpperBidiag, hij.1, hij.2]

/-- `Matrix.rectUpperBidiag d e` is upper bidiagonal. -/
theorem isUpperBidiagonal_rectUpperBidiag : (rectUpperBidiag d e).IsUpperBidiagonal :=
  fun _ _ hij ↦ rectUpperBidiag_apply_of_ne d e hij
end RectUpperBidiag

/-- Positive and negative witnesses for `Matrix.IsUpperBidiagonal` on `Fin 3 × Fin 3`. -/
theorem exists_isUpperBidiagonal_and_not_fin_three [Nontrivial R] :
    (∃ B : Matrix (Fin 3) (Fin 3) R, B.IsUpperBidiagonal ∧ B 0 1 ≠ 0) ∧
      ∃ B : Matrix (Fin 3) (Fin 3) R, ¬ B.IsUpperBidiagonal := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  exact ⟨⟨upperBidiag (fun _ ↦ 0) (fun _ ↦ r), isUpperBidiagonal_upperBidiag _ _,
      by simpa using (upperBidiag_apply_superdiag (n := 3) (fun _ ↦ (0 : R)) (fun _ ↦ r) 0).symm ▸
        hr⟩,
    ⟨of fun i j ↦ if i = 1 ∧ j = 0 then r else 0,
      fun h ↦ hr (by simpa using h 1 0 ⟨by decide, by decide⟩)⟩⟩

/-- Positive and negative witnesses for `Matrix.IsLowerBidiagonal` on `Fin 3 × Fin 3`. -/
theorem exists_isLowerBidiagonal_and_not_fin_three [Nontrivial R] :
    (∃ B : Matrix (Fin 3) (Fin 3) R, B.IsLowerBidiagonal ∧ B 1 0 ≠ 0) ∧
      ∃ B : Matrix (Fin 3) (Fin 3) R, ¬ B.IsLowerBidiagonal := by
  obtain ⟨⟨B, hB, h01⟩, ⟨C, hC⟩⟩ := exists_isUpperBidiagonal_and_not_fin_three (R := R)
  exact ⟨⟨Bᵀ, isLowerBidiagonal_transpose_iff.mpr hB, h01⟩,
    ⟨Cᵀ, fun h ↦ hC (isLowerBidiagonal_transpose_iff.mp h)⟩⟩

end BidiagonalZero

section BidiagonalAlg

variable {R : Type*}

/-- Addition preserves `Matrix.IsUpperBidiagonal`. -/
theorem IsUpperBidiagonal.add [AddZeroClass R] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R}
    (hA : A.IsUpperBidiagonal) (hB : B.IsUpperBidiagonal) : (A + B).IsUpperBidiagonal :=
  fun i j hij ↦ by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]

/-- For any upper bidiagonal matrix `B`, the right Gram matrix `Bᵀ * B` is tridiagonal. -/
theorem IsUpperBidiagonal.isTridiagonal_transpose_mul_self [NonUnitalNonAssocSemiring R] {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) R} (hB : B.IsUpperBidiagonal) : (Bᵀ * B).IsTridiagonal :=
  isTridiagonal_iff.mpr fun i j hij ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [transpose_apply]
    by_cases hki : (i : ℕ) = k ∨ (i : ℕ) = (k : ℕ) + 1
    · rw [hB k j ⟨by omega, by omega⟩, mul_zero]
    · rw [hB k i ⟨by omega, by omega⟩, zero_mul]

/-- For any upper bidiagonal matrix `B`, the left Gram matrix `B * Bᵀ` is tridiagonal. -/
theorem IsUpperBidiagonal.isTridiagonal_mul_transpose_self [NonUnitalNonAssocSemiring R] {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) R} (hB : B.IsUpperBidiagonal) : (B * Bᵀ).IsTridiagonal :=
  isTridiagonal_iff.mpr fun i j hij ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [transpose_apply]
    by_cases hik : (k : ℕ) = i ∨ (k : ℕ) = (i : ℕ) + 1
    · rw [hB j k ⟨by omega, by omega⟩, mul_zero]
    · rw [hB i k ⟨by omega, by omega⟩, zero_mul]

/-- The determinant of `Matrix.upperBidiag d e` over a commutative ring is `∏ i, d i`. -/
@[simp] theorem det_upperBidiag [CommRing R] {n : ℕ} (d : Fin n → R) (e : Fin (n - 1) → R) :
    (upperBidiag d e).det = ∏ i, d i := by
  have htri : (upperBidiag d e).IsUpperTriangular := fun i j hij ↦
    upperBidiag_apply_of_ne d e ⟨by have : (j : ℕ) < i := hij; omega,
      by have : (j : ℕ) < i := hij; omega⟩
  rw [det_of_isUpperTriangular htri]
  exact Finset.prod_congr rfl fun i _ ↦ upperBidiag_apply_self d e i

end BidiagonalAlg

/-! ### 2. Even and odd perfect-shuffle equivalences, Golub–Kahan matrices, and sign involution -/

section GolubKahan

private theorem equivPermMatrix_mul_transpose {α β R : Type*} [Fintype β] [DecidableEq α]
    [DecidableEq β] [Semiring R] (e : α ≃ β) :
    let P : Matrix α β R := of fun r c ↦ if e r = c then 1 else 0
    P * Pᵀ = 1 := by
  intro P; ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [P, transpose_apply, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ (e s)]; simp [e.injective.eq_iff]

private theorem transpose_mul_equivPermMatrix {α β R : Type*} [Fintype α] [DecidableEq β]
    [Semiring R] (e : α ≃ β) :
    let P : Matrix α β R := of fun r c ↦ if e r = c then 1 else 0
    Pᵀ * P = 1 := by
  intro P; ext c d; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [P, transpose_apply, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e.symm d) (fun r _ hr ↦ by
      simp [show e r ≠ d from fun h ↦ hr (e.eq_symm_apply.mpr h)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [eq_comm]

private theorem submatrix_equiv_eq_perm_conj {α β R : Type*} [Fintype β] [DecidableEq β]
    [Semiring R] (e : α ≃ β) (M : Matrix β β R) :
    let P : Matrix α β R := of fun r c ↦ if e r = c then 1 else 0
    (of fun r s ↦ M (e r) (e s)) = P * M * Pᵀ := by
  intro P; ext r s; rw [of_apply, Matrix.mul_apply]
  have h1 : ∀ c : β, (P * M) r c = M (e r) c := fun _ ↦ by rw [Matrix.mul_apply]; simp [P]
  simp [h1, P]

private theorem isSymm_shuffle_blocks {α β γ R : Type*} [Zero R] (e : α ≃ β ⊕ γ)
    (B : Matrix β γ R) : (of fun r s ↦ fromBlocks 0 B Bᵀ 0 (e r) (e s)).IsSymm := by
  ext r s; rw [transpose_apply, of_apply, of_apply]; cases e r <;> cases e s <;> rfl

private theorem shuffle_blocks_diag_zero {α β γ R : Type*} [Zero R] (e : α ≃ β ⊕ γ)
    (B : Matrix β γ R) (r : α) : fromBlocks 0 B Bᵀ 0 (e r) (e r) = 0 := by cases e r <;> rfl

/-- The even perfect-shuffle equivalence `Fin (2 * n) ≃ Fin n ⊕ Fin n`, mapping even indices
`2 * k` to `Sum.inr k` and odd indices `2 * k + 1` to `Sum.inl k`. -/
def perfectShuffleEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n where
  toFun r := if (r : ℕ) % 2 = 0 then Sum.inr ⟨(r : ℕ) / 2, by omega⟩
    else Sum.inl ⟨(r : ℕ) / 2, by omega⟩
  invFun c := match c with
    | Sum.inl k => ⟨2 * (k : ℕ) + 1, by omega⟩ | Sum.inr k => ⟨2 * (k : ℕ), by omega⟩
  left_inv r := by
    by_cases h : (r : ℕ) % 2 = 0 <;> simp only [h, ↓reduceIte] <;> exact Fin.ext (by dsimp; omega)
  right_inv c := by
    rcases c with k | k <;> [simp only [show (2 * (k : ℕ) + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      Sum.inl.injEq]; simp only [show (2 * (k : ℕ)) % 2 = 0 by omega, ↓reduceIte, Sum.inr.injEq]]
    all_goals exact Fin.ext (by dsimp; omega)

/-- Definitional formula for `Matrix.perfectShuffleEquiv`. -/
theorem perfectShuffleEquiv_def (n : ℕ) (r : Fin (2 * n)) :
    perfectShuffleEquiv n r = if (r : ℕ) % 2 = 0 then Sum.inr ⟨(r : ℕ) / 2, by omega⟩
      else Sum.inl ⟨(r : ℕ) / 2, by omega⟩ := rfl

@[simp] theorem perfectShuffleEquiv_symm_inl {n : ℕ} (k : Fin n) :
    (perfectShuffleEquiv n).symm (Sum.inl k) = ⟨2 * (k : ℕ) + 1, by omega⟩ := rfl

@[simp] theorem perfectShuffleEquiv_symm_inr {n : ℕ} (k : Fin n) :
    (perfectShuffleEquiv n).symm (Sum.inr k) = ⟨2 * (k : ℕ), by omega⟩ := rfl

@[simp] theorem perfectShuffleEquiv_even {n : ℕ} (k : Fin n) :
    perfectShuffleEquiv n ⟨2 * (k : ℕ), by omega⟩ = Sum.inr k :=
  (perfectShuffleEquiv n).apply_symm_apply (Sum.inr k)

@[simp] theorem perfectShuffleEquiv_odd {n : ℕ} (k : Fin n) :
    perfectShuffleEquiv n ⟨2 * (k : ℕ) + 1, by omega⟩ = Sum.inl k :=
  (perfectShuffleEquiv n).apply_symm_apply (Sum.inl k)

section PerfectShuffleMat
variable (n : ℕ) (R : Type*) [Semiring R]
/-- The `(2 * n) × (Fin n ⊕ Fin n)` permutation matrix for `Matrix.perfectShuffleEquiv`. -/
def perfectShuffleMatrix : Matrix (Fin (2 * n)) (Fin n ⊕ Fin n) R :=
  of fun r c ↦ if perfectShuffleEquiv n r = c then 1 else 0

/-- Definitional expansion of `Matrix.perfectShuffleMatrix`. -/
theorem perfectShuffleMatrix_def :
    perfectShuffleMatrix n R = of fun r c ↦ if perfectShuffleEquiv n r = c then 1 else 0 := rfl

@[simp, grind =] theorem perfectShuffleMatrix_apply (r : Fin (2 * n)) (c : Fin n ⊕ Fin n) :
    perfectShuffleMatrix n R r c = if perfectShuffleEquiv n r = c then 1 else 0 := rfl

@[simp] theorem perfectShuffleMatrix_mul_transpose :
    perfectShuffleMatrix n R * (perfectShuffleMatrix n R)ᵀ = 1 :=
  equivPermMatrix_mul_transpose (perfectShuffleEquiv n)

@[simp] theorem transpose_mul_perfectShuffleMatrix :
    (perfectShuffleMatrix n R)ᵀ * perfectShuffleMatrix n R = 1 :=
  transpose_mul_equivPermMatrix (perfectShuffleEquiv n)
end PerfectShuffleMat

section EvenGK
variable {R : Type*} [Zero R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
/-- The `(2 * n) × (2 * n)` symmetric Golub–Kahan matrix for `B : Matrix (Fin n) (Fin n) R`,
conjugating `fromBlocks 0 B Bᵀ 0` by `Matrix.perfectShuffleEquiv`. -/
def golubKahanMatrix : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  of fun r s ↦ fromBlocks 0 B Bᵀ 0 (perfectShuffleEquiv n r) (perfectShuffleEquiv n s)

/-- Definitional expansion of `Matrix.golubKahanMatrix`. -/
theorem golubKahanMatrix_def : golubKahanMatrix B =
    of fun r s ↦ fromBlocks 0 B Bᵀ 0 (perfectShuffleEquiv n r) (perfectShuffleEquiv n s) := rfl

@[simp, grind =] theorem golubKahanMatrix_apply (r s : Fin (2 * n)) : golubKahanMatrix B r s =
    fromBlocks 0 B Bᵀ 0 (perfectShuffleEquiv n r) (perfectShuffleEquiv n s) := rfl

/-- `Matrix.golubKahanMatrix B` is symmetric. -/
theorem isSymm_golubKahanMatrix : (golubKahanMatrix B).IsSymm :=
  isSymm_shuffle_blocks (perfectShuffleEquiv n) B

/-- The diagonal entries of `Matrix.golubKahanMatrix B` vanish. -/
theorem golubKahanMatrix_diag_zero (r : Fin (2 * n)) : golubKahanMatrix B r r = 0 :=
  shuffle_blocks_diag_zero (perfectShuffleEquiv n) B r

/-- Entry `(2 * k, 2 * k + 1)` of `Matrix.golubKahanMatrix B` equals `B k k`. -/
theorem golubKahanMatrix_even_odd (k : Fin n) :
    golubKahanMatrix B ⟨2 * (k : ℕ), by omega⟩ ⟨2 * (k : ℕ) + 1, by omega⟩ = B k k := by
  rw [golubKahanMatrix_apply, perfectShuffleEquiv_even, perfectShuffleEquiv_odd]; rfl

/-- Entry `(2 * k + 1, 2 * (k + 1))` of `Matrix.golubKahanMatrix B` equals `B k (k + 1)`. -/
theorem golubKahanMatrix_odd_even_succ (k : Fin (n - 1)) :
    golubKahanMatrix B ⟨2 * (k : ℕ) + 1, by omega⟩ ⟨2 * ((k : ℕ) + 1), by omega⟩ =
      B ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ) + 1, by omega⟩ := by
  rw [golubKahanMatrix_apply, perfectShuffleEquiv_odd (⟨(k : ℕ), by omega⟩ : Fin n),
    perfectShuffleEquiv_even (⟨(k : ℕ) + 1, by omega⟩ : Fin n)]; rfl
end EvenGK

/-- `golubKahanMatrix B` conjugates `fromBlocks 0 B Bᵀ 0` by `perfectShuffleMatrix`. -/
theorem golubKahanMatrix_eq_perm_conj {R : Type*} [Semiring R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : golubKahanMatrix B =
      perfectShuffleMatrix n R * fromBlocks 0 B Bᵀ 0 * (perfectShuffleMatrix n R)ᵀ :=
  submatrix_equiv_eq_perm_conj (perfectShuffleEquiv n) (fromBlocks 0 B Bᵀ 0)

/-- Over `ℝ`, `Matrix.golubKahanMatrix B` is Hermitian. -/
theorem isHermitian_golubKahanMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (golubKahanMatrix B).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact isSymm_golubKahanMatrix B

/-- If `B` is upper bidiagonal, then `golubKahanMatrix B` is tridiagonal. -/
theorem IsUpperBidiagonal.isTridiagonal_golubKahanMatrix {R : Type*} [Zero R] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) R} (hB : B.IsUpperBidiagonal) :
    (golubKahanMatrix B).IsTridiagonal := by
  refine isTridiagonal_iff.mpr fun r s hrs ↦ ?_
  rw [golubKahanMatrix_apply, perfectShuffleEquiv_def, perfectShuffleEquiv_def]
  split_ifs with hr hs hs
  · rfl
  · exact hB ⟨(s : ℕ) / 2, by omega⟩ ⟨(r : ℕ) / 2, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  · exact hB ⟨(r : ℕ) / 2, by omega⟩ ⟨(s : ℕ) / 2, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  · rfl

/-- `golubKahanMatrix` commutes with scalar multiplication. -/
theorem golubKahanMatrix_smul {S R : Type*} [Zero R] [SMulZeroClass S R] {n : ℕ} (c : S)
    (B : Matrix (Fin n) (Fin n) R) : golubKahanMatrix (c • B) = c • golubKahanMatrix B := by
  ext r s; rw [Matrix.smul_apply, golubKahanMatrix_apply, golubKahanMatrix_apply]
  cases perfectShuffleEquiv n r <;> cases perfectShuffleEquiv n s <;> simp

/-- The odd perfect-shuffle equivalence `Fin (2 * k + 1) ≃ Fin k ⊕ Fin (k + 1)`, mapping even
indices `2 * j` to `Sum.inr j` and odd indices `2 * j + 1` to `Sum.inl j`. -/
def oddPerfectShuffleEquiv (k : ℕ) : Fin (2 * k + 1) ≃ Fin k ⊕ Fin (k + 1) where
  toFun r := if h : (r : ℕ) % 2 = 0 then Sum.inr ⟨(r : ℕ) / 2, by omega⟩
    else Sum.inl ⟨(r : ℕ) / 2, by omega⟩
  invFun c := match c with
    | Sum.inl j => ⟨2 * (j : ℕ) + 1, by omega⟩ | Sum.inr j => ⟨2 * (j : ℕ), by omega⟩
  left_inv r := by
    by_cases h : (r : ℕ) % 2 = 0 <;> simp only [h, ↓reduceDIte] <;> exact Fin.ext (by dsimp; omega)
  right_inv c := by
    rcases c with j | j <;> [simp only [show (2 * (j : ℕ) + 1) % 2 ≠ 0 by omega, ↓reduceDIte,
      Sum.inl.injEq]; simp only [show (2 * (j : ℕ)) % 2 = 0 by omega, ↓reduceDIte, Sum.inr.injEq]]
    all_goals exact Fin.ext (by dsimp; omega)

/-- Definitional formula for `Matrix.oddPerfectShuffleEquiv`. -/
theorem oddPerfectShuffleEquiv_def (k : ℕ) (r : Fin (2 * k + 1)) :
    oddPerfectShuffleEquiv k r = if h : (r : ℕ) % 2 = 0 then Sum.inr ⟨(r : ℕ) / 2, by omega⟩
      else Sum.inl ⟨(r : ℕ) / 2, by omega⟩ := rfl

@[simp] theorem oddPerfectShuffleEquiv_symm_inl {k : ℕ} (j : Fin k) :
    (oddPerfectShuffleEquiv k).symm (Sum.inl j) = ⟨2 * (j : ℕ) + 1, by omega⟩ := rfl

@[simp] theorem oddPerfectShuffleEquiv_symm_inr {k : ℕ} (j : Fin (k + 1)) :
    (oddPerfectShuffleEquiv k).symm (Sum.inr j) = ⟨2 * (j : ℕ), by omega⟩ := rfl

@[simp] theorem oddPerfectShuffleEquiv_even {k : ℕ} (j : Fin (k + 1)) :
    oddPerfectShuffleEquiv k ⟨2 * (j : ℕ), by omega⟩ = Sum.inr j :=
  (oddPerfectShuffleEquiv k).apply_symm_apply (Sum.inr j)

@[simp] theorem oddPerfectShuffleEquiv_odd {k : ℕ} (j : Fin k) :
    oddPerfectShuffleEquiv k ⟨2 * (j : ℕ) + 1, by omega⟩ = Sum.inl j :=
  (oddPerfectShuffleEquiv k).apply_symm_apply (Sum.inl j)

section OddPerfectShuffleMat
variable (k : ℕ) (R : Type*) [Semiring R]
/-- The `(2 * k + 1) × (Fin k ⊕ Fin (k + 1))` permutation matrix for
`Matrix.oddPerfectShuffleEquiv`. -/
def oddPerfectShuffleMatrix : Matrix (Fin (2 * k + 1)) (Fin k ⊕ Fin (k + 1)) R :=
  of fun r c ↦ if oddPerfectShuffleEquiv k r = c then 1 else 0

/-- Definitional expansion of `Matrix.oddPerfectShuffleMatrix`. -/
theorem oddPerfectShuffleMatrix_def : oddPerfectShuffleMatrix k R =
    of fun r c ↦ if oddPerfectShuffleEquiv k r = c then 1 else 0 := rfl

@[simp, grind =] theorem oddPerfectShuffleMatrix_apply (r : Fin (2 * k + 1))
    (c : Fin k ⊕ Fin (k + 1)) :
    oddPerfectShuffleMatrix k R r c = if oddPerfectShuffleEquiv k r = c then 1 else 0 := rfl

@[simp] theorem oddPerfectShuffleMatrix_mul_transpose :
    oddPerfectShuffleMatrix k R * (oddPerfectShuffleMatrix k R)ᵀ = 1 :=
  equivPermMatrix_mul_transpose (oddPerfectShuffleEquiv k)

@[simp] theorem transpose_mul_oddPerfectShuffleMatrix :
    (oddPerfectShuffleMatrix k R)ᵀ * oddPerfectShuffleMatrix k R = 1 :=
  transpose_mul_equivPermMatrix (oddPerfectShuffleEquiv k)
end OddPerfectShuffleMat

section OddGK
variable {R : Type*} [Zero R] {k : ℕ} (B : Matrix (Fin k) (Fin (k + 1)) R)
/-- The `(2 * k + 1) × (2 * k + 1)` symmetric odd Golub–Kahan matrix for a `k × (k + 1)` matrix
`B`. -/
def oddGolubKahanMatrix : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R :=
  of fun r s ↦ fromBlocks 0 B Bᵀ 0 (oddPerfectShuffleEquiv k r) (oddPerfectShuffleEquiv k s)

/-- Definitional expansion of `Matrix.oddGolubKahanMatrix`. -/
theorem oddGolubKahanMatrix_def : oddGolubKahanMatrix B =
    of fun r s ↦ fromBlocks 0 B Bᵀ 0 (oddPerfectShuffleEquiv k r) (oddPerfectShuffleEquiv k s) :=
  rfl

@[simp, grind =] theorem oddGolubKahanMatrix_apply (r s : Fin (2 * k + 1)) :
    oddGolubKahanMatrix B r s =
      fromBlocks 0 B Bᵀ 0 (oddPerfectShuffleEquiv k r) (oddPerfectShuffleEquiv k s) := rfl

/-- `Matrix.oddGolubKahanMatrix B` is symmetric. -/
theorem isSymm_oddGolubKahanMatrix : (oddGolubKahanMatrix B).IsSymm :=
  isSymm_shuffle_blocks (oddPerfectShuffleEquiv k) B

/-- The diagonal entries of `Matrix.oddGolubKahanMatrix B` vanish. -/
theorem oddGolubKahanMatrix_diag_zero (r : Fin (2 * k + 1)) :
    oddGolubKahanMatrix B r r = 0 := shuffle_blocks_diag_zero (oddPerfectShuffleEquiv k) B r
end OddGK

/-- `oddGolubKahanMatrix B` conjugates `fromBlocks 0 B Bᵀ 0` by `oddPerfectShuffleMatrix`. -/
theorem oddGolubKahanMatrix_eq_perm_conj {R : Type*} [Semiring R] {k : ℕ}
    (B : Matrix (Fin k) (Fin (k + 1)) R) : oddGolubKahanMatrix B =
      oddPerfectShuffleMatrix k R * fromBlocks 0 B Bᵀ 0 * (oddPerfectShuffleMatrix k R)ᵀ :=
  submatrix_equiv_eq_perm_conj (oddPerfectShuffleEquiv k) (fromBlocks 0 B Bᵀ 0)

/-- Over `ℝ`, `Matrix.oddGolubKahanMatrix B` is Hermitian. -/
theorem isHermitian_oddGolubKahanMatrix {k : ℕ} (B : Matrix (Fin k) (Fin (k + 1)) ℝ) :
    (oddGolubKahanMatrix B).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact isSymm_oddGolubKahanMatrix B

/-- If `B : Matrix (Fin k) (Fin (k + 1)) R` is upper bidiagonal, then `oddGolubKahanMatrix B` is
tridiagonal. -/
theorem IsUpperBidiagonal.isTridiagonal_oddGolubKahanMatrix {R : Type*} [Zero R] {k : ℕ}
    {B : Matrix (Fin k) (Fin (k + 1)) R} (hB : B.IsUpperBidiagonal) :
    (oddGolubKahanMatrix B).IsTridiagonal := by
  refine isTridiagonal_iff.mpr fun r s hrs ↦ ?_
  rw [oddGolubKahanMatrix_apply, oddPerfectShuffleEquiv_def, oddPerfectShuffleEquiv_def]
  split_ifs with hr hs hs
  · rfl
  · exact hB ⟨(s : ℕ) / 2, by omega⟩ ⟨(r : ℕ) / 2, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  · exact hB ⟨(r : ℕ) / 2, by omega⟩ ⟨(s : ℕ) / 2, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  · rfl

/-- Every odd Golub–Kahan matrix over a commutative ring is singular:
`(oddGolubKahanMatrix B).det = 0`. -/
@[simp] theorem det_oddGolubKahanMatrix_eq_zero {R : Type*} [CommRing R] {k : ℕ}
    (B : Matrix (Fin k) (Fin (k + 1)) R) : (oddGolubKahanMatrix B).det = 0 := by
  change ((fromBlocks 0 B Bᵀ 0).submatrix (oddPerfectShuffleEquiv k) (oddPerfectShuffleEquiv k)).det
    = 0
  rw [det_submatrix_equiv_self, det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices h0 : ∏ x : Fin k ⊕ Fin (k + 1), fromBlocks 0 B Bᵀ 0 (σ x) x = 0 by rw [h0, smul_zero]
  by_contra hne
  have hleft : ∀ j : Fin (k + 1), ∃ i : Fin k, σ (Sum.inr j) = Sum.inl i := fun j ↦ by
    cases hσ : σ (Sum.inr j) with
    | inl i => exact ⟨i, rfl⟩
    | inr _ => exact absurd (Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) (by simp [hσ])) hne
  choose f hf using hleft
  have hcard := Fintype.card_le_of_injective f fun j₁ j₂ h ↦
    Sum.inr_injective (σ.injective (by rw [hf j₁, hf j₂, h]))
  simp only [Fintype.card_fin] at hcard; omega

section GKSign
variable (m : ℕ) (R : Type*) [Ring R]
/-- The alternating sign diagonal matrix `J_m = diag((-1)^0, (-1)^1, ..., (-1)^(m - 1))`. -/
def gkSignMatrix : Matrix (Fin m) (Fin m) R := diagonal fun i : Fin m ↦ (-1 : R) ^ (i : ℕ)

/-- Definitional expansion of `Matrix.gkSignMatrix`. -/
theorem gkSignMatrix_def :
    gkSignMatrix m R = diagonal fun i : Fin m ↦ (-1 : R) ^ (i : ℕ) := rfl

@[simp, grind =] theorem gkSignMatrix_apply_self (i : Fin m) :
    gkSignMatrix m R i i = (-1 : R) ^ (i : ℕ) := by simp [gkSignMatrix]

@[simp] theorem gkSignMatrix_transpose : (gkSignMatrix m R)ᵀ = gkSignMatrix m R :=
  diagonal_transpose _

@[simp] theorem gkSignMatrix_mul_self : gkSignMatrix m R * gkSignMatrix m R = 1 := by
  rw [gkSignMatrix_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin m) (α := R) with i
  rw [← pow_add, Even.neg_one_pow ⟨(i : ℕ), rfl⟩]
end GKSign

private theorem neg_one_pow_mul_mul_neg_one_pow {R : Type*} [Ring R] {a b : ℕ}
    (hab : a % 2 ≠ b % 2) (x : R) : (-1 : R) ^ a * x * (-1 : R) ^ b = -x := by
  rcases Nat.even_or_odd a with ha | ha
  · have := Nat.even_iff.mp ha
    rw [ha.neg_one_pow, one_mul, (Nat.odd_iff.mpr (by omega : b % 2 = 1)).neg_one_pow, mul_neg_one]
  · have := Nat.odd_iff.mp ha
    rw [ha.neg_one_pow, neg_one_mul, (Nat.even_iff.mpr (by omega : b % 2 = 0)).neg_one_pow, mul_one]

/-- Conjugating `golubKahanMatrix B` by `gkSignMatrix (2 * n) R` negates it. -/
theorem gkSignMatrix_mul_golubKahanMatrix_mul {R : Type*} [Ring R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) :
    gkSignMatrix (2 * n) R * golubKahanMatrix B * gkSignMatrix (2 * n) R = -golubKahanMatrix B := by
  ext r s; rw [gkSignMatrix_def, mul_diagonal, diagonal_mul, Matrix.neg_apply,
    golubKahanMatrix_apply, perfectShuffleEquiv_def, perfectShuffleEquiv_def]
  split_ifs <;> first | exact neg_one_pow_mul_mul_neg_one_pow (by omega) _ | simp

/-- Conjugating `oddGolubKahanMatrix B` by `gkSignMatrix (2 * k + 1) R` negates it. -/
theorem gkSignMatrix_mul_oddGolubKahanMatrix_mul {R : Type*} [Ring R] {k : ℕ}
    (B : Matrix (Fin k) (Fin (k + 1)) R) :
    gkSignMatrix (2 * k + 1) R * oddGolubKahanMatrix B * gkSignMatrix (2 * k + 1) R =
      -oddGolubKahanMatrix B := by
  ext r s; rw [gkSignMatrix_def, mul_diagonal, diagonal_mul, Matrix.neg_apply,
    oddGolubKahanMatrix_apply, oddPerfectShuffleEquiv_def, oddPerfectShuffleEquiv_def]
  split_ifs <;> first | exact neg_one_pow_mul_mul_neg_one_pow (by omega) _ | simp

/-- Conjugating any zero-diagonal tridiagonal matrix `T` by `gkSignMatrix m R` negates `T`. -/
theorem gkSignMatrix_mul_isTridiagonal_mul {R : Type*} [Ring R] {m : ℕ}
    {T : Matrix (Fin m) (Fin m) R} (hT : T.IsTridiagonal) (hdiag : ∀ i, T i i = 0) :
    gkSignMatrix m R * T * gkSignMatrix m R = -T := by
  ext r s; rw [gkSignMatrix_def, mul_diagonal, diagonal_mul, Matrix.neg_apply]
  by_cases hrs : (r : ℕ) = (s : ℕ)
  · rcases Fin.ext hrs with rfl; simp [hdiag r]
  · by_cases hadj : (r : ℕ) + 1 = (s : ℕ) ∨ (s : ℕ) + 1 = (r : ℕ)
    · exact neg_one_pow_mul_mul_neg_one_pow (by omega) _
    · rw [isTridiagonal_iff.mp hT r s (by omega)]; simp

end GolubKahan

/-! ### 3. Exact spectral decompositions and coupled residual identities over `ℝ` -/

section Spectral

private theorem inv_sqrt_two_mul_self : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- Coupled singular-triple residual identity: `(∑ i, (B v - σ u)_i^2) + (∑ i, (Bᵀ u - σ v)_i^2)`
equals twice the squared Golub–Kahan eigenpair residual at `q = (1 / √2) • (P *ᵥ Sum.elim u v)`. -/
theorem golubKahan_coupled_residual_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (σ : ℝ) :
    let q := (1 / Real.sqrt 2) • (perfectShuffleMatrix n ℝ *ᵥ Sum.elim u v)
    (∑ i, (B *ᵥ v - σ • u) i ^ 2) + (∑ i, (Bᵀ *ᵥ u - σ • v) i ^ 2) =
      2 * ∑ r, (golubKahanMatrix B *ᵥ q - σ • q) r ^ 2 := by
  intro q; set P := perfectShuffleMatrix n ℝ; set w := Sum.elim u v
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 0 B Bᵀ 0
  have hres : golubKahanMatrix B *ᵥ q - σ • q = (1 / Real.sqrt 2) • (P *ᵥ (M *ᵥ w - σ • w)) := by
    dsimp only [q]
    rw [golubKahanMatrix_eq_perm_conj, mulVec_smul, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec w Pᵀ P, transpose_mul_perfectShuffleMatrix, one_mulVec, smul_comm σ, ← smul_sub,
      ← mulVec_smul, ← mulVec_sub]
  have hPvec : ∀ (x : Fin n ⊕ Fin n → ℝ) (r : Fin (2 * n)),
      (P *ᵥ x) r = x (perfectShuffleEquiv n r) := fun _ _ ↦ by simp [P, mulVec, dotProduct]
  rw [hres]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hPvec,
    sq (1 / Real.sqrt 2), inv_sqrt_two_mul_self]
  rw [Equiv.sum_comp (perfectShuffleEquiv n) (fun c ↦ (M *ᵥ w - σ • w) c ^ 2), ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, Fintype.sum_sum_type]
  simp [M, w, fromBlocks_mulVec]

/-- Exact orthogonal spectral decomposition of `golubKahanMatrix B` induced by an SVD
`B = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1` and `Vᵀ * V = 1`. -/
theorem golubKahan_svd_spectral {n : ℕ} (B U V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hB : B = U * diagonal σ * Vᵀ) (hUtU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) :
    let Q := (1 / Real.sqrt 2) • fromBlocks U U (-V) V
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      Bᵀ * B = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ ∧
      B * Bᵀ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ ∧
      golubKahanMatrix B =
        (perfectShuffleMatrix n ℝ * Q) * diagonal (Sum.elim (fun i ↦ -σ i) σ) *
          (perfectShuffleMatrix n ℝ * Q)ᵀ := by
  intro Q
  have hQtQ : Qᵀ * Q = 1 := by
    dsimp only [Q]; rw [transpose_smul, fromBlocks_transpose, transpose_neg, smul_mul_smul_comm,
      inv_sqrt_two_mul_self, fromBlocks_multiply]
    simp only [neg_mul, mul_neg, neg_neg, hUtU, hVtV, add_neg_cancel]
    rw [fromBlocks_smul, smul_zero, ← fromBlocks_one]; congr 1 <;> module
  have hBt : Bᵀ = V * diagonal σ * Uᵀ := by
    rw [hB, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hBtB : Bᵀ * B = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
    rw [hBt, hB]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal σ),
      diagonal_mul_diagonal]; simp only [sq]
  have hBBt : B * Bᵀ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
    rw [hBt, hB]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc (diagonal σ),
      diagonal_mul_diagonal]; simp only [sq]
  have hQDQ : Q * diagonal (Sum.elim (fun i ↦ -σ i) σ) * Qᵀ = fromBlocks 0 B Bᵀ 0 := by
    have hD : diagonal (Sum.elim (fun i ↦ -σ i) σ) = fromBlocks (-diagonal σ) 0 0 (diagonal σ) := by
      ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [diagonal, h]
    dsimp only [Q]
    rw [hD, transpose_smul, fromBlocks_transpose, transpose_neg, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self, fromBlocks_multiply, fromBlocks_multiply]
    simp only [mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg, neg_add_cancel, ← hB, ← hBt]
    rw [fromBlocks_smul, smul_zero]; congr 1 <;> module
  refine ⟨hQtQ, mul_eq_one_comm.mp hQtQ, hBtB, hBBt, ?_⟩
  rw [golubKahanMatrix_eq_perm_conj, transpose_mul, ← hQDQ]; simp only [Matrix.mul_assoc]

section OddBasis
variable {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin (k + 1)) (Fin k) ℝ)
  (z : Fin (k + 1) → ℝ)
/-- Orthogonal eigenbasis matrix `(Fin k ⊕ Fin (k + 1)) × (Fin k ⊕ Unit ⊕ Fin k)` for the odd
Golub–Kahan block matrix, with column blocks `(1/√2)(U, -V)`, `(0, z)`, and `(1/√2)(U, V)`. -/
noncomputable def oddGolubKahanBasis : Matrix (Fin k ⊕ Fin (k + 1)) (Fin k ⊕ Unit ⊕ Fin k) ℝ :=
  of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => (1 / Real.sqrt 2) * U i j
    | Sum.inl _, Sum.inr (Sum.inl _) => 0
    | Sum.inl i, Sum.inr (Sum.inr j) => (1 / Real.sqrt 2) * U i j
    | Sum.inr i, Sum.inl j => -((1 / Real.sqrt 2) * V i j)
    | Sum.inr i, Sum.inr (Sum.inl _) => z i
    | Sum.inr i, Sum.inr (Sum.inr j) => (1 / Real.sqrt 2) * V i j

/-- Definitional expansion of `Matrix.oddGolubKahanBasis`. -/
theorem oddGolubKahanBasis_def : oddGolubKahanBasis U V z = of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => (1 / Real.sqrt 2) * U i j
    | Sum.inl _, Sum.inr (Sum.inl _) => 0
    | Sum.inl i, Sum.inr (Sum.inr j) => (1 / Real.sqrt 2) * U i j
    | Sum.inr i, Sum.inl j => -((1 / Real.sqrt 2) * V i j)
    | Sum.inr i, Sum.inr (Sum.inl _) => z i
    | Sum.inr i, Sum.inr (Sum.inr j) => (1 / Real.sqrt 2) * V i j := rfl

@[simp] theorem oddGolubKahanBasis_inl_inl (i j : Fin k) :
    oddGolubKahanBasis U V z (Sum.inl i) (Sum.inl j) = (1 / Real.sqrt 2) * U i j := rfl

@[simp] theorem oddGolubKahanBasis_inl_mid (i : Fin k) (u : Unit) :
    oddGolubKahanBasis U V z (Sum.inl i) (Sum.inr (Sum.inl u)) = 0 := rfl

@[simp] theorem oddGolubKahanBasis_inl_inr (i j : Fin k) :
    oddGolubKahanBasis U V z (Sum.inl i) (Sum.inr (Sum.inr j)) = (1 / Real.sqrt 2) * U i j := rfl

@[simp] theorem oddGolubKahanBasis_inr_inl (i : Fin (k + 1)) (j : Fin k) :
    oddGolubKahanBasis U V z (Sum.inr i) (Sum.inl j) = -((1 / Real.sqrt 2) * V i j) := rfl

@[simp] theorem oddGolubKahanBasis_inr_mid (i : Fin (k + 1)) (u : Unit) :
    oddGolubKahanBasis U V z (Sum.inr i) (Sum.inr (Sum.inl u)) = z i := rfl

@[simp] theorem oddGolubKahanBasis_inr_inr (i : Fin (k + 1)) (j : Fin k) :
    oddGolubKahanBasis U V z (Sum.inr i) (Sum.inr (Sum.inr j)) = (1 / Real.sqrt 2) * V i j := rfl
end OddBasis

private theorem sum_scaled_gram {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (hM : Mᵀ * M = 1)
    (c₁ c₂ : ℝ) (i j : Fin q) :
    ∑ r, (c₁ * M r i) * (c₂ * M r j) = c₁ * c₂ * (if i = j then 1 else 0) := by
  have h := Matrix.ext_iff.mpr hM i j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at h
  rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact orthogonal spectral decomposition of `oddGolubKahanMatrix B` for a rectangular
`k × (k + 1)` matrix `B = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, and a unit right
null vector `z` satisfying `Vᵀ *ᵥ z = 0` and `z ⬝ᵥ z = 1`. -/
theorem oddGolubKahan_svd_spectral {k : ℕ} (B : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (U : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin (k + 1)) (Fin k) ℝ) (σ : Fin k → ℝ)
    (z : Fin (k + 1) → ℝ) (hB : B = U * diagonal σ * Vᵀ) (hUtU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1)
    (hVtz : Vᵀ *ᵥ z = 0) (hz : dotProduct z z = 1) :
    let Q := oddGolubKahanBasis U V z
    B *ᵥ z = 0 ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      oddGolubKahanMatrix B =
        (oddPerfectShuffleMatrix k ℝ * Q) *
          diagonal (Sum.elim (fun i ↦ -σ i) (Sum.elim (fun _ ↦ 0) σ)) *
          (oddPerfectShuffleMatrix k ℝ * Q)ᵀ := by
  intro Q
  have hBz : B *ᵥ z = 0 := by
    rw [hB, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hVtz, mulVec_zero, mulVec_zero]
  have hVz : ∀ (c : ℝ) (i : Fin k), ∑ r : Fin (k + 1), c * V r i * z r = 0 := fun c i ↦ by
    have h : ∑ r, V r i * z r = 0 := by simpa [mulVec, dotProduct] using congrFun hVtz i
    rw [show (∑ r, c * V r i * z r) = c * ∑ r, V r i * z r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, h, mul_zero]
  have hzV : ∀ (c : ℝ) (i : Fin k), ∑ r : Fin (k + 1), z r * (c * V r i) = 0 := fun c i ↦ by
    rw [← hVz c i]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    simp only [transpose_apply]
    rcases a with i | u | i <;> rcases b with j | v | j <;>
      simp only [Q, oddGolubKahanBasis_inl_inl, oddGolubKahanBasis_inl_mid,
        oddGolubKahanBasis_inl_inr, oddGolubKahanBasis_inr_inl, oddGolubKahanBasis_inr_mid,
        oddGolubKahanBasis_inr_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    · simp only [neg_mul_neg]; rw [sum_scaled_gram U hUtU, sum_scaled_gram V hVtV,
        inv_sqrt_two_mul_self]; ring
    · simpa [neg_mul] using hVz (-(1 / Real.sqrt 2)) i
    · simp only [← neg_mul]; rw [sum_scaled_gram U hUtU, sum_scaled_gram V hVtV]; ring
    · simpa [neg_mul] using hzV (-(1 / Real.sqrt 2)) j
    · cases u; cases v; simpa [dotProduct] using hz
    · simpa using hzV (1 / Real.sqrt 2) j
    · simp only [← neg_mul]; rw [sum_scaled_gram U hUtU, sum_scaled_gram V hVtV]; ring
    · simp [hVz]
    · rw [sum_scaled_gram U hUtU, sum_scaled_gram V hVtV, inv_sqrt_two_mul_self]; ring
  have hQQt : Q * Qᵀ = 1 :=
    (mul_eq_one_comm_of_card_eq (Fin k ⊕ Fin (k + 1)) (Fin k ⊕ Unit ⊕ Fin k) ℝ
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega)).mpr hQtQ
  have hBentry : ∀ i j, B i j = ∑ r : Fin k, U i r * σ r * V j r := fun i j ↦ by
    rw [hB, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_diagonal, transpose_apply]
  have hQDQ : Q * diagonal (Sum.elim (fun i ↦ -σ i) (Sum.elim (fun _ ↦ 0) σ)) * Qᵀ =
      fromBlocks 0 B Bᵀ 0 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, mul_diagonal, transpose_apply, Sum.elim_inl, Sum.elim_inr,
      mul_zero, zero_mul, zero_add]
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [Q, oddGolubKahanBasis_inl_inl, oddGolubKahanBasis_inl_inr,
        oddGolubKahanBasis_inr_inl, oddGolubKahanBasis_inr_inr, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
        transpose_apply]
    · rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
    · rw [hBentry, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      linear_combination 2 * (U i r * σ r * V j r) * inv_sqrt_two_mul_self
    · rw [hBentry, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      linear_combination 2 * (U j r * σ r * V i r) * inv_sqrt_two_mul_self
    · rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
  refine ⟨hBz, hQtQ, hQQt, ?_⟩
  rw [oddGolubKahanMatrix_eq_perm_conj, transpose_mul, ← hQDQ]; simp only [Matrix.mul_assoc]

end Spectral

/-! ### 4. Bidiagonal norm bound and Demmel–Kahan relative perturbation theory -/

section DemmelKahan

private theorem norm_toEuclideanLin_shift_le {m n : ℕ} (k : ℕ) {C : Matrix (Fin m) (Fin n) ℝ}
    (hsupp : ∀ (i : Fin m) (j : Fin n), (j : ℕ) ≠ (i : ℕ) + k → C i j = 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i j, |C i j| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin C x‖ ≤ M * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have hrow : ∀ i : Fin m, ‖(toEuclideanLin C x) i‖ ^ 2 ≤
      M ^ 2 * ∑ j : Fin n, if (j : ℕ) = (i : ℕ) + k then ‖x j‖ ^ 2 else 0 := fun i ↦ by
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    by_cases hk : (i : ℕ) + k < n
    · let j₀ : Fin n := ⟨(i : ℕ) + k, hk⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [hsupp i j (fun h ↦ hj (Fin.ext h)),
          zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right fun h ↦ hj (Fin.ext h))
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [j₀, ↓reduceIte, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j₀) 2) (sq_nonneg _)
    · rw [Finset.sum_eq_zero fun j _ ↦ by rw [hsupp i j (by omega), zero_mul],
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)]; norm_num
  refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg M)
  by_cases h : k ≤ (j : ℕ) ∧ (j : ℕ) - k < m
  · let i₀ : Fin m := ⟨(j : ℕ) - k, h.2⟩
    rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ ite_eq_right fun e ↦ hi (Fin.ext (by dsimp [i₀]; omega)))
      (fun hc ↦ absurd (Finset.mem_univ _) hc)]
    simp only [show (j : ℕ) = (i₀ : ℕ) + k by dsimp [i₀]; omega, ↓reduceIte]; rfl
  · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)]; exact sq_nonneg _

/-- For any upper bidiagonal real matrix `B` with entrywise bound `|B i j| ≤ M` (`0 ≤ M`), the
induced Euclidean operator norm satisfies `‖toEuclideanLin B x‖ ≤ 2 * M * ‖x‖`. -/
theorem IsUpperBidiagonal.norm_toEuclideanLin_mul_le {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i j, |B i j| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) : ‖toEuclideanLin B x‖ ≤ 2 * M * ‖x‖ := by
  let B₀ : Matrix (Fin m) (Fin n) ℝ := of fun i j ↦ if (j : ℕ) = (i : ℕ) then B i j else 0
  let B₁ : Matrix (Fin m) (Fin n) ℝ := of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then B i j else 0
  have hsplit : B = B₀ + B₁ := by
    ext i j; simp only [Matrix.add_apply, B₀, B₁, of_apply]
    by_cases h1 : (j : ℕ) = (i : ℕ); · simp [h1]
    · by_cases h2 : (j : ℕ) = (i : ℕ) + 1; · simp [h2]
      · simp [h1, h2, hB i j ⟨h1, h2⟩]
  have h0 := norm_toEuclideanLin_shift_le 0 (C := B₀)
    (fun i j h ↦ by simp only [B₀, of_apply, show (j : ℕ) ≠ (i : ℕ) by omega, ↓reduceIte]) hM0
    (fun i j ↦ by by_cases h : (j : ℕ) = (i : ℕ) <;> simp [B₀, h, hM i j, hM0]) x
  have h1 := norm_toEuclideanLin_shift_le 1 (C := B₁) (fun _ _ h ↦ by simp [B₁, h]) hM0
    (fun i j ↦ by by_cases h : (j : ℕ) = (i : ℕ) + 1 <;> simp [B₁, h, hM i j, hM0]) x
  rw [hsplit, map_add, LinearMap.add_apply]
  linarith [norm_add_le (toEuclideanLin B₀ x) (toEuclideanLin B₁ x)]

private theorem one_le_max_abs_inv {x : ℝ} (hx : x ≠ 0) : 1 ≤ max |x| |x|⁻¹ :=
  (le_total 1 |x|).elim le_max_of_le_left
    fun h ↦ le_max_of_le_right ((one_le_inv₀ (abs_pos.mpr hx)).mpr h)

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ r ∈ s, 0 ≤ f r) (hfg : ∀ r ∈ s, f r ≤ g r) : ∏ r ∈ s, f r ≤ ∏ r ∈ s, g r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun r hr ↦ hf r (mem_insert_of_mem hr)) (fun r hr ↦ hfg r (mem_insert_of_mem hr)))
      (Finset.prod_nonneg fun r hr ↦ hf r (mem_insert_of_mem hr))
      (le_trans (hf a (mem_insert_self a s)) (hfg a (mem_insert_self a s)))

private theorem one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ r ∈ s, 1 ≤ f r) : 1 ≤ ∏ r ∈ s, f r := by
  simpa using prod_le_prod_real s (fun _ ↦ 1) f (fun _ _ ↦ zero_le_one) hf

private theorem abs_prod_le_prod_max_abs_inv {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ r, f r ≠ 0) (s : Finset ι) (invFlag : Bool) :
    |∏ r ∈ s, if invFlag then (f r)⁻¹ else f r| ≤ ∏ r, max |f r| |f r|⁻¹ := by
  classical
  rw [Finset.abs_prod]
  refine (prod_le_prod_real s _ (fun r ↦ max |f r| |f r|⁻¹) (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
    cases invFlag with | false => exact le_max_left _ _ | true => simp [abs_inv]).trans ?_
  rw [← Finset.prod_sdiff (Finset.subset_univ s)]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun r _ ↦ le_trans zero_le_one (one_le_max_abs_inv (hf r)))
    (one_le_prod_real _ _ fun r _ ↦ one_le_max_abs_inv (hf r))

/-- **Demmel–Kahan diagonal scaling factorization (square upper bidiagonal).** Any entrywise
nonzero multiplicative perturbation `(α, β)` of `upperBidiag d e` factors as
`diagonal δ₁ * upperBidiag d e * diagonal δ₂` with nonzero `δ₁, δ₂` whose pairwise products and
inverse products are bounded by `(∏ r, max |α r| |α r|⁻¹) * (∏ r, max |β r| |β r|⁻¹)`. -/
theorem exists_diag_mul_upperBidiag_mul_diag {n : ℕ} (d : Fin n → ℝ) (e : Fin (n - 1) → ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) :
    ∃ δ₁ δ₂ : Fin n → ℝ,
      (∀ i, δ₁ i ≠ 0) ∧ (∀ i, δ₂ i ≠ 0) ∧
      upperBidiag (fun i ↦ α i * d i) (fun i ↦ β i * e i) =
        diagonal δ₁ * upperBidiag d e * diagonal δ₂ ∧
      (∀ i j, |δ₁ i * δ₂ j| ≤ (∏ r, max |α r| |α r|⁻¹) * (∏ r, max |β r| |β r|⁻¹)) ∧
      (∀ i j, |(δ₁ i)⁻¹ * (δ₂ j)⁻¹| ≤ (∏ r, max |α r| |α r|⁻¹) * (∏ r, max |β r| |β r|⁻¹)) := by
  let A_le (k : ℕ) := Finset.univ.filter fun s : Fin n ↦ (s : ℕ) ≤ k
  let A_lt (k : ℕ) := Finset.univ.filter fun s : Fin n ↦ (s : ℕ) < k
  let B_lt (k : ℕ) := Finset.univ.filter fun r : Fin (n - 1) ↦ (r : ℕ) < k
  let δ₁ : Fin n → ℝ := fun i ↦ (∏ s ∈ A_le i, α s) / (∏ r ∈ B_lt i, β r)
  let δ₂ : Fin n → ℝ := fun j ↦ (∏ r ∈ B_lt j, β r) / (∏ s ∈ A_lt j, α s)
  have hPα : ∀ s : Finset (Fin n), ∏ r ∈ s, α r ≠ 0 :=
    fun _ ↦ Finset.prod_ne_zero_iff.mpr fun r _ ↦ hα r
  have hPβ : ∀ s : Finset (Fin (n - 1)), ∏ r ∈ s, β r ≠ 0 :=
    fun _ ↦ Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ r
  have hmat : upperBidiag (fun i ↦ α i * d i) (fun i ↦ β i * e i) =
      diagonal δ₁ * upperBidiag d e * diagonal δ₂ := by
    ext i j; rw [mul_diagonal, diagonal_mul]
    by_cases h1 : (j : ℕ) = (i : ℕ)
    · rcases Fin.ext h1 with rfl; simp only [upperBidiag_apply_self, δ₁, δ₂]
      rw [show A_le j = insert j (A_lt j) by ext s; simp only [A_le, A_lt, mem_filter, mem_univ,
          true_and, mem_insert, Fin.ext_iff]; omega,
        Finset.prod_insert (show j ∉ A_lt j from fun h ↦ Nat.lt_irrefl _ (mem_filter.mp h).2)]
      field_simp [hPα _, hPβ _]
    · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
      · let i' : Fin (n - 1) := ⟨(i : ℕ), by omega⟩
        rw [upperBidiag_apply_of_eq_add_one _ _ h2, upperBidiag_apply_of_eq_add_one _ _ h2]
        dsimp only [δ₁, δ₂]
        rw [show A_lt j = A_le i from Finset.filter_congr fun _ _ ↦ by omega,
          show B_lt j = insert i' (B_lt i) by ext r; simp only [B_lt, i', mem_filter, mem_univ,
            true_and, mem_insert, Fin.ext_iff]; omega,
          Finset.prod_insert (show i' ∉ B_lt i from fun h ↦ Nat.lt_irrefl _ (mem_filter.mp h).2)]
        field_simp [hPα _, hPβ _]; dsimp [i']; ring
      · rw [upperBidiag_apply_of_ne _ _ ⟨h1, h2⟩, upperBidiag_apply_of_ne _ _ ⟨h1, h2⟩]; simp
  have hfactor : ∀ i j : Fin n, ∃ (s₁ : Finset (Fin n)) (s₂ : Finset (Fin (n - 1))) (b₁ b₂ : Bool),
      δ₁ i * δ₂ j =
        (∏ r ∈ s₁, if b₁ then (α r)⁻¹ else α r) * (∏ r ∈ s₂, if b₂ then (β r)⁻¹ else β r) := by
    intro i j; rcases lt_or_ge (i : ℕ) (j : ℕ) with hij | hij
    · refine ⟨A_lt j \ A_le i, B_lt j \ B_lt i, true, false, ?_⟩
      have h1 := Finset.prod_sdiff (f := α) (s₁ := A_le i) (s₂ := A_lt j) fun _ hs ↦
        mem_filter.mpr ⟨mem_univ _, Nat.lt_of_le_of_lt (mem_filter.mp hs).2 hij⟩
      have h2 := Finset.prod_sdiff (f := β) (s₁ := B_lt i) (s₂ := B_lt j) fun _ hr ↦
        mem_filter.mpr ⟨mem_univ _, Nat.lt_trans (mem_filter.mp hr).2 hij⟩
      simp only [↓reduceIte, Bool.false_eq_true, Finset.prod_inv_distrib, δ₁, δ₂]
      field_simp [hPα _, hPβ _]; rw [← h1, ← h2]; ring
    · refine ⟨A_le i \ A_lt j, B_lt i \ B_lt j, false, true, ?_⟩
      have h1 := Finset.prod_sdiff (f := α) (s₁ := A_lt j) (s₂ := A_le i) fun _ hs ↦
        mem_filter.mpr ⟨mem_univ _, Nat.le_trans (Nat.le_of_lt (mem_filter.mp hs).2) hij⟩
      have h2 := Finset.prod_sdiff (f := β) (s₁ := B_lt j) (s₂ := B_lt i) fun _ hr ↦
        mem_filter.mpr ⟨mem_univ _, Nat.lt_of_lt_of_le (mem_filter.mp hr).2 hij⟩
      simp only [↓reduceIte, Bool.false_eq_true, Finset.prod_inv_distrib, δ₁, δ₂]
      field_simp [hPα _, hPβ _]; rw [← h1, ← h2]; ring
  have hbd : ∀ (s₁ : Finset (Fin n)) (s₂ : Finset (Fin (n - 1))) (b₁ b₂ : Bool),
      |(∏ r ∈ s₁, if b₁ then (α r)⁻¹ else α r) * (∏ r ∈ s₂, if b₂ then (β r)⁻¹ else β r)| ≤
        (∏ r, max |α r| |α r|⁻¹) * (∏ r, max |β r| |β r|⁻¹) := fun s₁ s₂ b₁ b₂ ↦ by
    rw [abs_mul]; exact mul_le_mul (abs_prod_le_prod_max_abs_inv α hα s₁ b₁)
      (abs_prod_le_prod_max_abs_inv β hβ s₂ b₂) (abs_nonneg _)
      (Finset.prod_nonneg fun r _ ↦ le_trans zero_le_one (one_le_max_abs_inv (hα r)))
  have hinv : ∀ {ι : Type} (f : ι → ℝ) (s : Finset ι) (b : Bool),
      (∏ r ∈ s, if b then (f r)⁻¹ else f r)⁻¹ = ∏ r ∈ s, if !b then (f r)⁻¹ else f r := by
    intro _ f s b; rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by cases b <;> simp
  refine ⟨δ₁, δ₂, fun _ ↦ div_ne_zero (hPα _) (hPβ _), fun _ ↦ div_ne_zero (hPβ _) (hPα _), hmat,
    fun i j ↦ by obtain ⟨s₁, s₂, b₁, b₂, hfac⟩ := hfactor i j; rw [hfac]; exact hbd s₁ s₂ b₁ b₂,
    fun i j ↦ by
      obtain ⟨s₁, s₂, b₁, b₂, hfac⟩ := hfactor i j
      rw [← mul_inv, hfac, mul_inv, hinv α s₁ b₁, hinv β s₂ b₂]; exact hbd s₁ s₂ (!b₁) (!b₂)⟩

/-- **Demmel–Kahan diagonal scaling factorization (rectangular `k × (k + 1)` upper bidiagonal).** -/
theorem exists_diag_mul_rectUpperBidiag_mul_diag {k : ℕ} (d e α β : Fin k → ℝ)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) :
    ∃ (δ₁ : Fin k → ℝ) (δ₂ : Fin (k + 1) → ℝ),
      (∀ i, δ₁ i ≠ 0) ∧ (∀ j, δ₂ j ≠ 0) ∧
      rectUpperBidiag (fun i ↦ α i * d i) (fun i ↦ β i * e i) =
        diagonal δ₁ * rectUpperBidiag d e * diagonal δ₂ ∧
      (∀ i j, |δ₁ i * δ₂ j| ≤ (∏ r, max |α r| |α r|⁻¹) * (∏ r, max |β r| |β r|⁻¹)) ∧
      (∀ i j, |(δ₁ i)⁻¹ * (δ₂ j)⁻¹| ≤ (∏ r, max |α r| |α r|⁻¹) * (∏ r, max |β r| |β r|⁻¹)) := by
  let d' : Fin (k + 1) → ℝ := Fin.snoc d 0; let α' : Fin (k + 1) → ℝ := Fin.snoc α 1
  have hα' : ∀ i : Fin (k + 1), α' i ≠ 0 :=
    Fin.lastCases (by simp [α']) (fun i ↦ by simpa [α'] using hα i)
  have hprodα : ∏ r : Fin (k + 1), max |α' r| |α' r|⁻¹ = ∏ r : Fin k, max |α r| |α r|⁻¹ := by
    rw [Fin.prod_univ_castSucc]; simp [α']
  obtain ⟨δ₁', δ₂', hδ₁', hδ₂', hmat', hb', hbi'⟩ :=
    exists_diag_mul_upperBidiag_mul_diag (n := k + 1) d' e α' β hα' hβ
  rw [hprodα] at hb' hbi'
  refine ⟨fun i ↦ δ₁' i.castSucc, δ₂', fun i ↦ hδ₁' i.castSucc, hδ₂', ?_,
    fun i j ↦ hb' i.castSucc j, fun i j ↦ hbi' i.castSucc j⟩
  ext i j; have hcomp := Matrix.ext_iff.mpr hmat' i.castSucc j
  rw [mul_diagonal, diagonal_mul] at hcomp ⊢
  by_cases h1 : (j : ℕ) = (i : ℕ)
  · have hj : j = i.castSucc := Fin.ext h1; subst hj; simpa [d', α'] using hcomp
  · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
    · have hj : j = i.succ := Fin.ext h2; subst hj
      rw [upperBidiag_apply_of_eq_add_one (n := k + 1) (fun r ↦ α' r * d' r) (fun r ↦ β r * e r)
          (i := i.castSucc) (j := i.succ) (by simp),
        upperBidiag_apply_of_eq_add_one (n := k + 1) d' e (i := i.castSucc) (j := i.succ)
          (by simp)] at hcomp
      simpa using hcomp
    · rw [rectUpperBidiag_apply_of_ne _ _ ⟨h1, h2⟩, rectUpperBidiag_apply_of_ne _ _ ⟨h1, h2⟩]; simp

/-- Two-sided diagonal singular-value domination: if `|δ₁ i * δ₂ j| ≤ Γ` for all `i, j` (`0 ≤ Γ`),
then every singular value of `diagonal δ₁ * B * diagonal δ₂` is at most `Γ` times the corresponding
singular value of `B`. -/
theorem singularValues_diagonal_mul_mul_diagonal_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (δ₁ : Fin m → ℝ) (δ₂ : Fin n → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hbound : ∀ i j, |δ₁ i * δ₂ j| ≤ Γ) (r : ℕ) :
    (toEuclideanLin (diagonal δ₁ * B * diagonal δ₂)).singularValues r ≤
      Γ * (toEuclideanLin B).singularValues r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [LinearMap.singularValues_of_finrank_le_right _ (by simp)]
    exact mul_nonneg hΓ (LinearMap.singularValues_nonneg _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [LinearMap.singularValues_of_finrank_le _ (by simp)]
    exact mul_nonneg hΓ (LinearMap.singularValues_nonneg _ _)
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' hm_ne (fun i : Fin m ↦ |δ₁ i|)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hn_ne (fun j : Fin n ↦ |δ₂ j|)
  set M₁ := Finset.univ.sup' hm_ne (fun i : Fin m ↦ |δ₁ i|)
  set M₂ := Finset.univ.sup' hn_ne (fun j : Fin n ↦ |δ₂ j|)
  have hM₁_eq : M₁ = |δ₁ i₀| := hi₀; have hM₂_eq : M₂ = |δ₂ j₀| := hj₀
  have hM₁0 : 0 ≤ M₁ := hM₁_eq ▸ abs_nonneg _
  have hM₁M₂ : M₁ * M₂ ≤ Γ := by rw [hM₁_eq, hM₂_eq, ← abs_mul]; exact hbound i₀ j₀
  have hdiag : ∀ {p : ℕ} (δ : Fin p → ℝ) (C : ℝ) (hC : 0 ≤ C) (hδ : ∀ i, |δ i| ≤ C)
      (x : EuclideanSpace ℝ (Fin p)), ‖toEuclideanLin (diagonal δ) x‖ ≤ C * ‖x‖ :=
    fun δ _ hC hδ x ↦ norm_toEuclideanLin_shift_le 0
      (fun _ _ h ↦ diagonal_apply_ne δ fun heq ↦ h (by subst heq; omega)) hC
      (fun i j ↦ (eq_or_ne i j).elim (fun h ↦ by subst h; simpa using hδ i)
        fun h ↦ by simp [diagonal_apply_ne δ h, hC]) x
  have h1 := hdiag δ₁ M₁ hM₁0 fun i ↦ Finset.le_sup' (fun i ↦ |δ₁ i|) (Finset.mem_univ i)
  have h2 := hdiag δ₂ M₂ (hM₂_eq ▸ abs_nonneg _)
    fun j ↦ Finset.le_sup' (fun j ↦ |δ₂ j|) (Finset.mem_univ j)
  rw [show toEuclideanLin (diagonal δ₁ * B * diagonal δ₂) =
    toEuclideanLin (diagonal δ₁) ∘ₗ (toEuclideanLin B ∘ₗ toEuclideanLin (diagonal δ₂)) by
    simp only [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]]
  have hstep2 : (toEuclideanLin B ∘ₗ toEuclideanLin (diagonal δ₂)).singularValues r ≤
      M₂ * (toEuclideanLin B).singularValues r := by
    rw [← LinearMap.singularValues_adjoint, LinearMap.adjoint_comp,
      show LinearMap.adjoint (toEuclideanLin (diagonal δ₂)) = toEuclideanLin (diagonal δ₂) by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint, diagonal_conjTranspose]; rfl]
    simpa [LinearMap.singularValues_adjoint] using LinearMap.singularValues_comp_le
      (toEuclideanLin (diagonal δ₂)) (LinearMap.adjoint (toEuclideanLin B)) h2 r
  refine (LinearMap.singularValues_comp_le _ _ h1 r).trans
    ((mul_le_mul_of_nonneg_left hstep2 hM₁0).trans ?_)
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM₁M₂ (LinearMap.singularValues_nonneg _ _)

private theorem demmelKahan_of_diag_scaling {m n p q : ℕ} (B B' : Matrix (Fin m) (Fin n) ℝ)
    (δ₁ : Fin m → ℝ) (δ₂ : Fin n → ℝ) (α : Fin p → ℝ) (β : Fin q → ℝ)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0) (hδ₁ : ∀ i, δ₁ i ≠ 0) (hδ₂ : ∀ j, δ₂ j ≠ 0)
    (hmat : B' = diagonal δ₁ * B * diagonal δ₂)
    (hb : ∀ i j, |δ₁ i * δ₂ j| ≤ (∏ r, max |α r| |α r|⁻¹) * (∏ r, max |β r| |β r|⁻¹))
    (hbi : ∀ i j, |(δ₁ i)⁻¹ * (δ₂ j)⁻¹| ≤ (∏ r, max |α r| |α r|⁻¹) * (∏ r, max |β r| |β r|⁻¹))
    (r : ℕ) :
    let Γ := (∏ j, max |α j| |α j|⁻¹) * (∏ j, max |β j| |β j|⁻¹)
    Γ⁻¹ * (toEuclideanLin B).singularValues r ≤ (toEuclideanLin B').singularValues r ∧
      (toEuclideanLin B').singularValues r ≤ Γ * (toEuclideanLin B).singularValues r := by
  intro Γ
  have hΓ : 0 < Γ := mul_pos (lt_of_lt_of_le zero_lt_one (one_le_prod_real _ _ fun j _ ↦
    one_le_max_abs_inv (hα j))) (lt_of_lt_of_le zero_lt_one (one_le_prod_real _ _ fun j _ ↦
    one_le_max_abs_inv (hβ j)))
  have hinv_mat : B = diagonal (fun i ↦ (δ₁ i)⁻¹) * B' * diagonal (fun j ↦ (δ₂ j)⁻¹) := by
    rw [hmat]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal (fun i ↦ (δ₁ i)⁻¹)), diagonal_mul_diagonal,
      diagonal_mul_diagonal,
      show diagonal (fun i ↦ (δ₁ i)⁻¹ * δ₁ i) = 1 by
        convert diagonal_one (n := Fin m) (α := ℝ) with i; exact inv_mul_cancel₀ (hδ₁ i),
      show diagonal (fun j ↦ δ₂ j * (δ₂ j)⁻¹) = 1 by
        convert diagonal_one (n := Fin n) (α := ℝ) with j; exact mul_inv_cancel₀ (hδ₂ j),
      Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, by rw [hmat]; exact singularValues_diagonal_mul_mul_diagonal_le B δ₁ δ₂ hΓ.le hb r⟩
  rw [inv_mul_le_iff₀ hΓ]; conv_lhs => rw [hinv_mat]
  exact singularValues_diagonal_mul_mul_diagonal_le B' _ _ hΓ.le hbi r

/-- **Demmel–Kahan relative singular-value perturbation theorem (square upper bidiagonal).**
Perturbing the diagonal `d` by nonzero factors `α` and superdiagonal `e` by nonzero factors `β`
changes every singular value `σ_r` by at most
`Γ = (∏ j, max |α j| |α j|⁻¹) * (∏ j, max |β j| |β j|⁻¹)`. -/
theorem demmelKahan_singularValues_bounds {n : ℕ} (d : Fin n → ℝ) (e : Fin (n - 1) → ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) (r : ℕ) :
    let B := upperBidiag d e
    let B' := upperBidiag (fun i ↦ α i * d i) (fun i ↦ β i * e i)
    let Γ := (∏ j, max |α j| |α j|⁻¹) * (∏ j, max |β j| |β j|⁻¹)
    Γ⁻¹ * (toEuclideanLin B).singularValues r ≤ (toEuclideanLin B').singularValues r ∧
      (toEuclideanLin B').singularValues r ≤ Γ * (toEuclideanLin B).singularValues r := by
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hmat, hb, hbi⟩ := exists_diag_mul_upperBidiag_mul_diag d e α β hα hβ
  exact demmelKahan_of_diag_scaling _ _ δ₁ δ₂ α β hα hβ hδ₁ hδ₂ hmat hb hbi r

/-- **Demmel–Kahan relative singular-value perturbation theorem (rectangular `k × (k + 1)` upper
bidiagonal).** -/
theorem demmelKahan_rect_singularValues_bounds {k : ℕ} (d e α β : Fin k → ℝ)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) (r : ℕ) :
    let B := rectUpperBidiag d e
    let B' := rectUpperBidiag (fun i ↦ α i * d i) (fun i ↦ β i * e i)
    let Γ := (∏ j, max |α j| |α j|⁻¹) * (∏ j, max |β j| |β j|⁻¹)
    Γ⁻¹ * (toEuclideanLin B).singularValues r ≤ (toEuclideanLin B').singularValues r ∧
      (toEuclideanLin B').singularValues r ≤ Γ * (toEuclideanLin B).singularValues r := by
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hmat, hb, hbi⟩ :=
    exists_diag_mul_rectUpperBidiag_mul_diag d e α β hα hβ
  exact demmelKahan_of_diag_scaling _ _ δ₁ δ₂ α β hα hβ hδ₁ hδ₂ hmat hb hbi r

end DemmelKahan

end Matrix
