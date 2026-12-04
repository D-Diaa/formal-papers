module

public import PaperLib.Algebra.Polynomial.CoeffwiseOrder
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.LinearAlgebra.Matrix.RowFinite

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Total Nonnegativity of Infinite Products, Bidiagonal, and Tridiagonal Matrices

This module develops infinite-matrix total nonnegativity over partially ordered commutative rings,
including Cauchy–Binet multiplicative closure for row-finite and column-finite `ℕ × ℕ` matrices,
diagonal scaling, bidiagonal and diagonally-indeterminate-scaled lower-triangular matrices, and
the minor factorization, contiguous principal minor criterion, and diagonal-perturbation comparison
theorem for infinite tridiagonal matrices.

## Main results

- `Matrix.det_submatrix_finMul_eq_sum_powersetCard_of_bound`,
  `Matrix.det_submatrix_finMul_eq_sum_powersetCard`: infinite Cauchy–Binet formula for the finite-
  support product `Matrix.finMul` when the left factor is row-finite or the right factor is
  column-finite.
- `Matrix.IsTotallyNonnegOfOrder.finMul`, `Matrix.IsTotallyNonneg.finMul`: multiplicative closure
  of order-`r` and full total nonnegativity under `Matrix.finMul`.
- `Matrix.det_submatrix_entrywise_diag_mul`, `Matrix.IsTotallyNonnegOfOrder.entrywise_diag_mul`,
  `Matrix.IsTotallyNonnegOfOrder.diagonal_finMul_finMul_diagonal`: determinant scaling and
  preservation of total nonnegativity under two-sided nonnegative diagonal multiplication.
- `Matrix.IsTwoConsecutiveDiags`, `Matrix.det_submatrix_twoConsecutiveDiags`,
  `Matrix.isTotallyNonneg_of_isTwoConsecutiveDiags_iff`: every strictly increasing minor of a
  matrix supported on two consecutive diagonals equals the product of its diagonal entries, so
  total nonnegativity is equivalent to entrywise nonnegativity.
- `Matrix.diagIndetScale`, `Matrix.IsTotallyNonnegOfOrder.diagIndetScale_mvPolynomial`,
  `Matrix.IsTotallyNonnegOfOrder.diagIndetScale`: introducing commuting indeterminates (or
  nonnegative scalars) along the subdiagonals of a lower-triangular totally nonnegative matrix
  preserves total nonnegativity via Laurent-polynomial diagonal conjugation.
- `Matrix.IsTridiagonalInf`, `Matrix.contiguousPrincipalSubmatrix`,
  `Matrix.det_submatrix_tridiagonal_factorization`: every minor of an infinite tridiagonal matrix
  either vanishes or factors as a product of off-diagonal entries and contiguous principal minors
  whose sizes sum to the order of the minor.
- `Matrix.isTotallyNonnegOfOrder_tridiagonal_iff`, `Matrix.isTotallyNonneg_tridiagonal_iff`:
  an infinite tridiagonal matrix is totally nonnegative (of order `r ≥ 1`) if and only if its
  first off-diagonal entries and all contiguous principal minors (of size `≤ r`) are nonnegative.
- `Matrix.det_add_diagonal_eq_sum_powerset`,
  `Matrix.IsTotallyNonnegOfOrder.add_diagonal_of_isTridiagonalInf`,
  `Matrix.IsTotallyNonneg.add_diagonal_of_isTridiagonalInf`: adding a nonnegative diagonal matrix
  to a totally nonnegative tridiagonal matrix preserves total nonnegativity.

## Foundations

All proofs in this module use only standard Lean axioms.
-/

public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Infinite Cauchy–Binet, multiplicative closure, and diagonal scaling -/

section CauchyBinet

/-- **Bounded infinite Cauchy–Binet formula**: if all entries of `A` on `rows` or all entries of
`B` on `cols` vanish beyond column/row index `N`, then the `k × k` minor of `A.finMul B` on
`rows` and `cols` expands as the Cauchy–Binet sum over `k`-element subsets of `Fin N`. -/
theorem det_submatrix_finMul_eq_sum_powersetCard_of_bound {R : Type*} [CommRing R]
    {k N : ℕ} (A B : Matrix ℕ ℕ R) (rows cols : Fin k → ℕ)
    (hN : (∀ i : Fin k, ∀ m ≥ N, A (rows i) m = 0) ∨
      (∀ j : Fin k, ∀ m ≥ N, B m (cols j) = 0)) :
    ((A.finMul B).submatrix rows cols).det =
      ∑ s : {s : Finset (Fin N) // s.card = k},
        (A.submatrix rows (fun a ↦ (s.1.orderEmbOfFin s.2 a).1)).det *
          (B.submatrix (fun a ↦ (s.1.orderEmbOfFin s.2 a).1) cols).det := by
  let A' : Matrix ℕ (Fin N) R := Matrix.of fun i m ↦ A i m.1
  let B' : Matrix (Fin N) ℕ R := Matrix.of fun m j ↦ B m.1 j
  have hsub : (A.finMul B).submatrix rows cols = (A' * B').submatrix rows cols := by
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, A', B', Matrix.of_apply]
    rcases hN with hA | hB
    · rw [finMul_eq_sum_range_of_rowFinite (hA i)]
      exact (Fin.sum_univ_eq_sum_range (fun m ↦ A (rows i) m * B m (cols j)) N).symm
    · rw [finMul_eq_sum_range_of_colFinite (hB j)]
      exact (Fin.sum_univ_eq_sum_range (fun m ↦ A (rows i) m * B m (cols j)) N).symm
  rw [hsub, det_submatrix_mul_eq_sum_powersetCard A' B' rows cols]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rfl

/-- **Infinite Cauchy–Binet formula**: for `ℕ × ℕ` matrices `A, B` over a commutative ring `R` with
`A` row-finite or `B` column-finite, every `k × k` minor of `A.finMul B` admits a finite cutoff
`N` at which the Cauchy–Binet expansion over `k`-element subsets of `Fin N` holds. -/
theorem det_submatrix_finMul_eq_sum_powersetCard {R : Type*} [CommRing R]
    {k : ℕ} {A B : Matrix ℕ ℕ R} (hfin : A.IsRowFinite ∨ B.IsColFinite)
    (rows cols : Fin k → ℕ) :
    ∃ N : ℕ, ((A.finMul B).submatrix rows cols).det =
      ∑ s : {s : Finset (Fin N) // s.card = k},
        (A.submatrix rows (fun a ↦ (s.1.orderEmbOfFin s.2 a).1)).det *
          (B.submatrix (fun a ↦ (s.1.orderEmbOfFin s.2 a).1) cols).det := by
  classical
  rcases hfin with hA | hB
  · choose bound hbound using fun i : Fin k ↦ hA.exists_bound (rows i)
    refine ⟨Finset.univ.sup bound, det_submatrix_finMul_eq_sum_powersetCard_of_bound A B rows cols
      (Or.inl fun i m hm ↦ hbound i m ?_)⟩
    exact le_trans (Finset.le_sup (f := bound) (Finset.mem_univ i)) hm
  · choose bound hbound using fun j : Fin k ↦ hB.exists_bound (cols j)
    refine ⟨Finset.univ.sup bound, det_submatrix_finMul_eq_sum_powersetCard_of_bound A B rows cols
      (Or.inr fun j m hm ↦ hbound j m ?_)⟩
    exact le_trans (Finset.le_sup (f := bound) (Finset.mem_univ j)) hm

/-- Multiplicative closure of order-`r` total nonnegativity under `Matrix.finMul` for `ℕ × ℕ`
matrices over a partially ordered commutative ring, provided the left factor is row-finite or the
right factor is column-finite. -/
theorem IsTotallyNonnegOfOrder.finMul {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {r : ℕ} {A B : Matrix ℕ ℕ R} (hfin : A.IsRowFinite ∨ B.IsColFinite)
    (hA : A.IsTotallyNonnegOfOrder r) (hB : B.IsTotallyNonnegOfOrder r) :
    (A.finMul B).IsTotallyNonnegOfOrder r := by
  intro k hk rows cols hrows hcols
  obtain ⟨N, hdet⟩ := det_submatrix_finMul_eq_sum_powersetCard hfin rows cols
  rw [hdet]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  have hs : StrictMono (fun a : Fin k ↦ (s.1.orderEmbOfFin s.2 a).1) :=
    Fin.val_strictMono.comp (s.1.orderEmbOfFin s.2).strictMono
  exact mul_nonneg (hA hk hrows hs) (hB hk hs hcols)

/-- Multiplicative closure of total nonnegativity under `Matrix.finMul` for `ℕ × ℕ` matrices over
a partially ordered commutative ring, provided the left factor is row-finite or the right factor
is column-finite. -/
theorem IsTotallyNonneg.finMul {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A B : Matrix ℕ ℕ R} (hfin : A.IsRowFinite ∨ B.IsColFinite)
    (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) :
    (A.finMul B).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hAk : A.IsTotallyNonnegOfOrder k := IsTotallyNonnegRect.ofOrder hA k
  have hBk : B.IsTotallyNonnegOfOrder k := IsTotallyNonnegRect.ofOrder hB k
  exact (IsTotallyNonnegOfOrder.finMul hfin hAk hBk) le_rfl hrows hcols

/-- Determinant of a minor of an entrywise two-sided diagonally scaled matrix `i, j ↦ d₁ i * A i j
* d₂ j` over an arbitrary commutative ring and arbitrary index types. -/
theorem det_submatrix_entrywise_diag_mul {ι κ R : Type*} [CommRing R]
    (A : Matrix ι κ R) (d₁ : ι → R) (d₂ : κ → R) {k : ℕ}
    (rows : Fin k → ι) (cols : Fin k → κ) :
    ((Matrix.of fun i j ↦ d₁ i * A i j * d₂ j).submatrix rows cols).det =
      (∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b) := by
  have hsub : (Matrix.of fun i j ↦ d₁ i * A i j * d₂ j).submatrix rows cols =
      diagonal (d₁ ∘ rows) * A.submatrix rows cols * diagonal (d₂ ∘ cols) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hsub, det_mul, det_mul, det_diagonal, det_diagonal]
  rfl

/-- Two-sided entrywise scaling by nonnegative functions preserves order-`r` total nonnegativity
over any partially ordered commutative ring. -/
theorem IsTotallyNonnegOfOrder.entrywise_diag_mul {ι κ R : Type*}
    [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {r : ℕ} {A : Matrix ι κ R} (hA : A.IsTotallyNonnegOfOrder r)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ j, 0 ≤ d₂ j) :
    (Matrix.of fun i j ↦ d₁ i * A i j * d₂ j).IsTotallyNonnegOfOrder r := by
  intro k hk rows cols hrows hcols
  rw [det_submatrix_entrywise_diag_mul]
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun a _ ↦ hd₁ (rows a)) (hA hk hrows hcols))
    (Finset.prod_nonneg fun b _ ↦ hd₂ (cols b))

/-- Two-sided entrywise scaling by nonnegative functions preserves rectangular total nonnegativity
over any partially ordered commutative ring. -/
theorem IsTotallyNonnegRect.entrywise_diag_mul {ι κ R : Type*}
    [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix ι κ R} (hA : A.IsTotallyNonnegRect)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ j, 0 ≤ d₂ j) :
    (Matrix.of fun i j ↦ d₁ i * A i j * d₂ j).IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  exact (hA.ofOrder k).entrywise_diag_mul hd₁ hd₂ le_rfl hrows hcols

/-- Two-sided entrywise scaling by nonnegative functions preserves total nonnegativity on square
matrices over any partially ordered commutative ring. -/
theorem IsTotallyNonneg.entrywise_diag_mul {ι R : Type*}
    [PartialOrder ι] [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix ι ι R} (hA : A.IsTotallyNonneg)
    {d₁ d₂ : ι → R} (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ j, 0 ≤ d₂ j) :
    (Matrix.of fun i j ↦ d₁ i * A i j * d₂ j).IsTotallyNonneg :=
  IsTotallyNonnegRect.entrywise_diag_mul hA hd₁ hd₂

private lemma diagonal_finMul_finMul_diagonal_eq {R : Type*} [CommRing R]
    (A : Matrix ℕ ℕ R) (d₁ d₂ : ℕ → R) :
    (diagonal d₁).finMul (A.finMul (diagonal d₂)) =
      Matrix.of fun i j ↦ d₁ i * A i j * d₂ j := by
  ext i j
  rw [finMul_eq_sum_range_of_rowFinite (N := i + 1) (by
    intro m hm
    exact diagonal_apply_ne d₁ (by omega))]
  rw [Finset.sum_eq_single i]
  · simp only [diagonal_apply_eq, Matrix.of_apply]
    rw [finMul_eq_sum_range_of_colFinite (N := j + 1) (by
      intro m hm
      exact diagonal_apply_ne d₂ (by omega))]
    rw [Finset.sum_eq_single j]
    · simp [mul_assoc]
    · intro b _ hb
      simp [diagonal_apply_ne d₂ hb]
    · intro hj
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj
  · intro b _ hb
    simp [diagonal_apply_ne d₁ hb.symm]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi

/-- Two-sided `finMul` scaling of an infinite `ℕ × ℕ` matrix by nonnegative diagonal matrices
preserves order-`r` total nonnegativity. -/
theorem IsTotallyNonnegOfOrder.diagonal_finMul_finMul_diagonal {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {A : Matrix ℕ ℕ R}
    (hA : A.IsTotallyNonnegOfOrder r) {d₁ d₂ : ℕ → R}
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ j, 0 ≤ d₂ j) :
    ((diagonal d₁).finMul (A.finMul (diagonal d₂))).IsTotallyNonnegOfOrder r := by
  rw [diagonal_finMul_finMul_diagonal_eq]
  exact hA.entrywise_diag_mul hd₁ hd₂

/-- Two-sided `finMul` scaling of an infinite `ℕ × ℕ` matrix by nonnegative diagonal matrices
preserves total nonnegativity. -/
theorem IsTotallyNonneg.diagonal_finMul_finMul_diagonal {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {A : Matrix ℕ ℕ R}
    (hA : A.IsTotallyNonneg) {d₁ d₂ : ℕ → R}
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ j, 0 ≤ d₂ j) :
    ((diagonal d₁).finMul (A.finMul (diagonal d₂))).IsTotallyNonneg := by
  rw [diagonal_finMul_finMul_diagonal_eq]
  exact hA.entrywise_diag_mul hd₁ hd₂

end CauchyBinet

/-! ### 2. Bidiagonal matrices (two consecutive diagonals) -/

section Bidiagonal

/-- An infinite `ℕ × ℕ` matrix `A` is supported on **two consecutive diagonals** with shift `d : ℤ`
if `A i j = 0` whenever `(j : ℤ) ≠ i + d` and `(j : ℤ) ≠ i + d + 1`. In particular, `d = -1`
corresponds to lower-bidiagonal matrices and `d = 0` to upper-bidiagonal matrices. -/
def IsTwoConsecutiveDiags {R : Type*} [Zero R] (d : ℤ) (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, (j : ℤ) ≠ (i : ℤ) + d → (j : ℤ) ≠ (i : ℤ) + d + 1 → A i j = 0

theorem isTwoConsecutiveDiags_def {R : Type*} [Zero R] (d : ℤ) (A : Matrix ℕ ℕ R) :
    A.IsTwoConsecutiveDiags d =
      ∀ i j : ℕ, (j : ℤ) ≠ (i : ℤ) + d → (j : ℤ) ≠ (i : ℤ) + d + 1 → A i j = 0 := by
  rfl

@[simp]
theorem isTwoConsecutiveDiags_iff {R : Type*} [Zero R] {d : ℤ} {A : Matrix ℕ ℕ R} :
    A.IsTwoConsecutiveDiags d ↔
      ∀ i j : ℕ, (j : ℤ) ≠ (i : ℤ) + d → (j : ℤ) ≠ (i : ℤ) + d + 1 → A i j = 0 :=
  Iff.rfl

/-- Every matrix supported on two consecutive diagonals is row-finite. -/
theorem IsTwoConsecutiveDiags.isRowFinite {R : Type*} [Zero R] {d : ℤ} {A : Matrix ℕ ℕ R}
    (hA : A.IsTwoConsecutiveDiags d) : A.IsRowFinite := by
  rw [isRowFinite_iff_exists_bound]
  intro i
  refine ⟨((i : ℤ) + d + 2).toNat, fun j hj ↦ hA i j ?_ ?_⟩ <;> omega

/-- Every matrix supported on two consecutive diagonals is column-finite. -/
theorem IsTwoConsecutiveDiags.isColFinite {R : Type*} [Zero R] {d : ℤ} {A : Matrix ℕ ℕ R}
    (hA : A.IsTwoConsecutiveDiags d) : A.IsColFinite := by
  rw [isColFinite_iff_exists_bound]
  intro j
  refine ⟨((j : ℤ) - d + 1).toNat, fun i hi ↦ hA i j ?_ ?_⟩ <;> omega

/-- **Bidiagonal minor theorem**: over any commutative ring `R`, if `A : Matrix ℕ ℕ R` is supported
on two consecutive diagonals and `rows, cols : Fin k → ℕ` are strictly increasing, then every
non-identity permutation in the Leibniz expansion of `(A.submatrix rows cols).det` has a zero
factor, so the minor equals the product of the diagonal entries `∏ a, A (rows a) (cols a)`. -/
theorem det_submatrix_twoConsecutiveDiags {R : Type*} [CommRing R] {d : ℤ}
    {A : Matrix ℕ ℕ R} (hA : A.IsTwoConsecutiveDiags d) {k : ℕ}
    {rows cols : Fin k → ℕ} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (A.submatrix rows cols).det = ∏ a : Fin k, A (rows a) (cols a) := by
  classical
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp
  · intro σ _ hσ
    have hne : ∃ a : Fin k, σ a ≠ a := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.Perm.ext hall)
    let S : Finset (Fin k) := Finset.univ.filter fun a ↦ σ a ≠ a
    have hS : S.Nonempty := by
      rcases hne with ⟨a, ha⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    let a₀ : Fin k := S.min' hS
    have ha₀_mem : a₀ ∈ S := Finset.min'_mem S hS
    have ha₀_ne : σ a₀ ≠ a₀ := (Finset.mem_filter.mp ha₀_mem).2
    have hmin : ∀ x : Fin k, x < a₀ → σ x = x := by
      intro x hx
      by_contra hxn
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxn⟩
      exact not_le.mpr hx (Finset.min'_le S x hxS)
    have ha₀_lt_sa₀ : a₀ < σ a₀ := by
      rcases lt_trichotomy (σ a₀) a₀ with hlt | heq | hgt
      · exfalso
        have hfix : σ (σ a₀) = σ a₀ := hmin (σ a₀) hlt
        exact ha₀_ne (σ.injective hfix)
      · exact absurd heq ha₀_ne
      · exact hgt
    let b₀ : Fin k := σ⁻¹ a₀
    have hsb₀ : σ b₀ = a₀ := σ.apply_symm_apply a₀
    have ha₀_lt_b₀ : a₀ < b₀ := by
      rcases lt_trichotomy b₀ a₀ with hlt | heq | hgt
      · exfalso
        have hfix : σ b₀ = b₀ := hmin b₀ hlt
        rw [hsb₀] at hfix
        exact (ne_of_lt hlt) hfix.symm
      · exfalso
        rw [heq] at hsb₀
        exact ha₀_ne hsb₀
      · exact hgt
    have hzero : A (rows (σ a₀)) (cols a₀) = 0 ∨ A (rows (σ b₀)) (cols b₀) = 0 := by
      by_cases h1 : (cols a₀ : ℤ) = (rows (σ a₀) : ℤ) + d ∨
          (cols a₀ : ℤ) = (rows (σ a₀) : ℤ) + d + 1
      · right
        rw [hsb₀]
        have hr : rows a₀ < rows (σ a₀) := hrows ha₀_lt_sa₀
        have hc : cols a₀ < cols b₀ := hcols ha₀_lt_b₀
        exact hA (rows a₀) (cols b₀) (by omega) (by omega)
      · left
        push Not at h1
        exact hA (rows (σ a₀)) (cols a₀) h1.1 h1.2
    have hprod : ∏ i : Fin k, (A.submatrix rows cols) (σ i) i = 0 := by
      rcases hzero with h0 | h0
      · exact Finset.prod_eq_zero (Finset.mem_univ a₀) h0
      · exact Finset.prod_eq_zero (Finset.mem_univ b₀) h0
    rw [hprod, smul_zero]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

/-- Every entrywise nonnegative matrix supported on two consecutive diagonals is totally
nonnegative of every order `r`. -/
theorem isTotallyNonnegOfOrder_of_isTwoConsecutiveDiags {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {d : ℤ} {A : Matrix ℕ ℕ R}
    (hA : A.IsTwoConsecutiveDiags d) (hnn : ∀ i j, 0 ≤ A i j) (r : ℕ) :
    A.IsTotallyNonnegOfOrder r := by
  intro k _ rows cols hrows hcols
  rw [det_submatrix_twoConsecutiveDiags hA hrows hcols]
  exact Finset.prod_nonneg fun a _ ↦ hnn (rows a) (cols a)

/-- For `r ≥ 1`, a matrix supported on two consecutive diagonals is totally nonnegative of order
`r` if and only if all of its entries are nonnegative. -/
theorem isTotallyNonnegOfOrder_of_isTwoConsecutiveDiags_iff {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {d : ℤ} {A : Matrix ℕ ℕ R}
    (hA : A.IsTwoConsecutiveDiags d) {r : ℕ} (hr : 1 ≤ r) :
    A.IsTotallyNonnegOfOrder r ↔ ∀ i j, 0 ≤ A i j :=
  ⟨fun h i j ↦ h.entry_nonneg hr i j, fun hnn ↦
    isTotallyNonnegOfOrder_of_isTwoConsecutiveDiags hA hnn r⟩

/-- A matrix supported on two consecutive diagonals is totally nonnegative if and only if all of
its entries are nonnegative. -/
theorem isTotallyNonneg_of_isTwoConsecutiveDiags_iff {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {d : ℤ} {A : Matrix ℕ ℕ R}
    (hA : A.IsTwoConsecutiveDiags d) :
    A.IsTotallyNonneg ↔ ∀ i j, 0 ≤ A i j := by
  constructor
  · intro h i j
    exact (((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr h).ofOrder 1).entry_nonneg le_rfl i j
  · intro hnn k rows cols hrows hcols
    exact isTotallyNonnegOfOrder_of_isTwoConsecutiveDiags hA hnn k le_rfl hrows hcols

end Bidiagonal

/-! ### 3. Introducing indeterminates into lower-triangular matrices -/

section DiagIndetScale

/-- Subdiagonal product scaling of an infinite `ℕ × ℕ` matrix `A` by a sequence `x : ℕ → R`:
for `j ≤ i`, entry `(i, j)` is multiplied by `∏_{m = j}^{i - 1} x_{m + 1} = x_{j + 1} ⋯ x_i`,
and entries above the main diagonal (`j > i`) are set to `0`. -/
def diagIndetScale {R : Type*} [CommRing R] (x : ℕ → R) (A : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ if j ≤ i then (∏ m ∈ Finset.Ico j i, x (m + 1)) * A i j else 0

theorem diagIndetScale_def {R : Type*} [CommRing R] (x : ℕ → R) (A : Matrix ℕ ℕ R) :
    diagIndetScale x A =
      Matrix.of fun i j ↦ if j ≤ i then (∏ m ∈ Finset.Ico j i, x (m + 1)) * A i j else 0 := by
  rfl

@[simp]
theorem diagIndetScale_apply {R : Type*} [CommRing R] (x : ℕ → R) (A : Matrix ℕ ℕ R) (i j : ℕ) :
    diagIndetScale x A i j = if j ≤ i then (∏ m ∈ Finset.Ico j i, x (m + 1)) * A i j else 0 := by
  rfl

/-- `diagIndetScale x A` is always lower-triangular. -/
theorem isLowerTriangular_diagIndetScale {R : Type*} [CommRing R] (x : ℕ → R) (A : Matrix ℕ ℕ R) :
    (diagIndetScale x A).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  simp [diagIndetScale_apply, not_le.mpr hij']

/-- Entrywise application of a ring homomorphism commutes with `diagIndetScale`. -/
theorem map_diagIndetScale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ℕ → R) (A : Matrix ℕ ℕ R) :
    (diagIndetScale x A).map f = diagIndetScale (f ∘ x) (A.map f) := by
  ext i j
  simp only [Matrix.map_apply, diagIndetScale_apply, Function.comp_apply]
  split_ifs
  · rw [map_mul, map_prod]
  · exact map_zero f

section Coeffwise

open scoped CoeffwiseOrder

/-- **Introducing indeterminates into lower-triangular matrices (order `r`)**: if `A` is a
lower-triangular `ℕ × ℕ` matrix that is totally nonnegative of order `r` over a partially ordered
commutative ring `R`, then scaling entry `(i, j)` (`j ≤ i`) by `∏_{m = j}^{i - 1} X_{m + 1}` in
`MvPolynomial ℕ R` yields a matrix totally nonnegative of order `r` under the coefficientwise
partial order. -/
theorem IsTotallyNonnegOfOrder.diagIndetScale_mvPolynomial {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {A : Matrix ℕ ℕ R}
    (hLT : A.IsLowerTriangular) (hA : A.IsTotallyNonnegOfOrder r) :
    (Matrix.diagIndetScale (fun m ↦ (MvPolynomial.X m : MvPolynomial ℕ R))
      (A.map MvPolynomial.C)).IsTotallyNonnegOfOrder r := by
  let f : MvPolynomial ℕ R →+* AddMonoidAlgebra R (ℕ →₀ ℤ) := MvPolynomial.toMvLaurent
  refine isTotallyNonnegOfOrder_of_map_ringHom (f := f)
    (fun p hp ↦ MvPolynomial.toMvLaurent_nonneg_iff.mp hp) ?_
  let d₁ : ℕ → AddMonoidAlgebra R (ℕ →₀ ℤ) :=
    fun i ↦ ∏ m ∈ Finset.range i, (MvPolynomial.X (m + 1) : MvPolynomial ℕ R).toMvLaurent
  let d₂ : ℕ → AddMonoidAlgebra R (ℕ →₀ ℤ) :=
    fun j ↦ ∏ m ∈ Finset.range j,
      AddMonoidAlgebra.single (Finsupp.single (m + 1) (-1 : ℤ)) (1 : R)
  have heq :
      (Matrix.diagIndetScale (fun m ↦ (MvPolynomial.X m : MvPolynomial ℕ R))
        (A.map MvPolynomial.C)).map f =
      Matrix.of fun i j ↦ d₁ i * (A.map (f.comp MvPolynomial.C)) i j * d₂ j := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, diagIndetScale_apply, Matrix.of_apply, RingHom.comp_apply]
    split_ifs with hji
    · rw [map_mul, map_prod]
      have hsplit : d₁ i =
          (∏ m ∈ Finset.range j, (MvPolynomial.X (m + 1) : MvPolynomial ℕ R).toMvLaurent) *
          ∏ m ∈ Finset.Ico j i, (MvPolynomial.X (m + 1) : MvPolynomial ℕ R).toMvLaurent :=
        (Finset.prod_range_mul_prod_Ico
          (fun m ↦ (MvPolynomial.X (m + 1) : MvPolynomial ℕ R).toMvLaurent) hji).symm
      have hcancel :
          (∏ m ∈ Finset.range j, (MvPolynomial.X (m + 1) : MvPolynomial ℕ R).toMvLaurent) *
          d₂ j = 1 := by
        dsimp only [d₂]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun m _ ↦ MvPolynomial.toMvLaurent_X_mul_inv (m + 1)
      calc
        (∏ x ∈ Finset.Ico j i, f (MvPolynomial.X (x + 1))) * f (MvPolynomial.C (A i j))
            = 1 * (∏ x ∈ Finset.Ico j i, f (MvPolynomial.X (x + 1))) *
                f (MvPolynomial.C (A i j)) := by rw [one_mul]
        _ = ((∏ m ∈ Finset.range j, f (MvPolynomial.X (m + 1))) * d₂ j) *
              (∏ x ∈ Finset.Ico j i, f (MvPolynomial.X (x + 1))) *
              f (MvPolynomial.C (A i j)) := by rw [← hcancel]
        _ = d₁ i * f (MvPolynomial.C (A i j)) * d₂ j := by
              rw [hsplit]
              ring
    · have hij : i < j := not_le.mp hji
      have hA0 : A i j = 0 := hLT hij
      simp [hA0]
  rw [heq]
  have hAmap : (A.map (f.comp MvPolynomial.C)).IsTotallyNonnegOfOrder r :=
    hA.map_ringHom fun c hc ↦
      MvPolynomial.toMvLaurent_nonneg (MvPolynomial.C_nonneg_iff.mpr hc)
  have hd₁ : ∀ i, 0 ≤ d₁ i := fun i ↦
    Finset.prod_nonneg fun m _ ↦ MvPolynomial.toMvLaurent_nonneg (MvPolynomial.X_nonneg (m + 1))
  have hd₂ : ∀ j, 0 ≤ d₂ j := fun j ↦
    Finset.prod_nonneg fun m _ ↦ MvPolynomial.single_neg_one_nonneg (m + 1)
  exact hAmap.entrywise_diag_mul hd₁ hd₂

/-- **Introducing indeterminates into lower-triangular matrices**: if `A` is a lower-triangular
totally nonnegative `ℕ × ℕ` matrix over a partially ordered commutative ring `R`, then
`diagIndetScale (fun m ↦ MvPolynomial.X m) (A.map MvPolynomial.C)` is totally nonnegative under
the coefficientwise partial order on `MvPolynomial ℕ R`. -/
theorem IsTotallyNonneg.diagIndetScale_mvPolynomial {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {A : Matrix ℕ ℕ R}
    (hLT : A.IsLowerTriangular) (hA : A.IsTotallyNonneg) :
    (Matrix.diagIndetScale (fun m ↦ (MvPolynomial.X m : MvPolynomial ℕ R))
      (A.map MvPolynomial.C)).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  exact (IsTotallyNonnegOfOrder.diagIndetScale_mvPolynomial hLT
    (((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA).ofOrder k)) le_rfl hrows hcols

/-- Specializing `IsTotallyNonnegOfOrder.diagIndetScale_mvPolynomial` at any nonnegative sequence
`x : ℕ → R` preserves order-`r` total nonnegativity of a lower-triangular matrix `A`. -/
theorem IsTotallyNonnegOfOrder.diagIndetScale {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {A : Matrix ℕ ℕ R}
    (hLT : A.IsLowerTriangular) (hA : A.IsTotallyNonnegOfOrder r)
    {x : ℕ → R} (hx : ∀ m, 0 ≤ x m) :
    (Matrix.diagIndetScale x A).IsTotallyNonnegOfOrder r := by
  have hmv := hA.diagIndetScale_mvPolynomial hLT
  have heval := hmv.map_ringHom (f := MvPolynomial.eval x)
    (fun p hp ↦ MvPolynomial.eval_nonneg_of_nonneg hx hp)
  have heq :
      (Matrix.diagIndetScale (fun m ↦ (MvPolynomial.X m : MvPolynomial ℕ R))
        (A.map MvPolynomial.C)).map (MvPolynomial.eval x) = Matrix.diagIndetScale x A := by
    rw [map_diagIndetScale]
    apply Matrix.ext
    intro i j
    simp [diagIndetScale_apply, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rwa [heq] at heval

/-- Specializing `IsTotallyNonneg.diagIndetScale_mvPolynomial` at any nonnegative sequence
`x : ℕ → R` preserves total nonnegativity of a lower-triangular matrix `A`. -/
theorem IsTotallyNonneg.diagIndetScale {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {A : Matrix ℕ ℕ R}
    (hLT : A.IsLowerTriangular) (hA : A.IsTotallyNonneg)
    {x : ℕ → R} (hx : ∀ m, 0 ≤ x m) :
    (Matrix.diagIndetScale x A).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  exact ((((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA).ofOrder k).diagIndetScale hLT hx)
    le_rfl hrows hcols

end Coeffwise

end DiagIndetScale

/-! ### 4. Tridiagonal matrices: minor factorization, criterion, and diagonal perturbations -/

section Tridiagonal

/-- An infinite `ℕ × ℕ` matrix `A` is **tridiagonal** if `A i j = 0` whenever `|i - j| > 1`, i.e.,
whenever `i + 1 < j` or `j + 1 < i`. -/
def IsTridiagonalInf {R : Type*} [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, i + 1 < j ∨ j + 1 < i → A i j = 0

theorem isTridiagonalInf_def {R : Type*} [Zero R] (A : Matrix ℕ ℕ R) :
    A.IsTridiagonalInf = ∀ i j : ℕ, i + 1 < j ∨ j + 1 < i → A i j = 0 := by
  rfl

@[simp]
theorem isTridiagonalInf_iff {R : Type*} [Zero R] {A : Matrix ℕ ℕ R} :
    A.IsTridiagonalInf ↔ ∀ i j : ℕ, i + 1 < j ∨ j + 1 < i → A i j = 0 :=
  Iff.rfl

/-- Every infinite tridiagonal matrix is row-finite. -/
theorem IsTridiagonalInf.isRowFinite {R : Type*} [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsTridiagonalInf) : A.IsRowFinite := by
  rw [isRowFinite_iff_exists_bound]
  intro i
  exact ⟨i + 2, fun j hj ↦ hA i j (Or.inl (by omega))⟩

/-- Every infinite tridiagonal matrix is column-finite. -/
theorem IsTridiagonalInf.isColFinite {R : Type*} [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsTridiagonalInf) : A.IsColFinite := by
  rw [isColFinite_iff_exists_bound]
  intro j
  exact ⟨j + 2, fun i hi ↦ hA i j (Or.inr (by omega))⟩

/-- The transpose of an infinite tridiagonal matrix is tridiagonal. -/
theorem IsTridiagonalInf.transpose {R : Type*} [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsTridiagonalInf) : Aᵀ.IsTridiagonalInf :=
  fun i j h ↦ hA j i h.symm

/-- Adding any diagonal matrix to an infinite tridiagonal matrix preserves tridiagonality. -/
theorem IsTridiagonalInf.add_diagonal {R : Type*} [AddZeroClass R] {A : Matrix ℕ ℕ R}
    (hA : A.IsTridiagonalInf) (d : ℕ → R) : (A + diagonal d).IsTridiagonalInf := by
  intro i j h
  simp only [Matrix.add_apply, hA i j h, zero_add]
  exact diagonal_apply_ne d (by omega)

/-- The `s × s` **contiguous principal submatrix** of `A : Matrix ℕ ℕ R` starting at index `i₀`,
with rows and columns `{i₀, i₀ + 1, ..., i₀ + s - 1}`. -/
def contiguousPrincipalSubmatrix {R : Type*} (A : Matrix ℕ ℕ R) (i₀ s : ℕ) :
    Matrix (Fin s) (Fin s) R :=
  A.submatrix (fun a ↦ i₀ + a.1) (fun b ↦ i₀ + b.1)

theorem contiguousPrincipalSubmatrix_def {R : Type*} (A : Matrix ℕ ℕ R) (i₀ s : ℕ) :
    A.contiguousPrincipalSubmatrix i₀ s = A.submatrix (fun a ↦ i₀ + a.1) (fun b ↦ i₀ + b.1) := by
  rfl

@[simp]
theorem contiguousPrincipalSubmatrix_apply {R : Type*} (A : Matrix ℕ ℕ R) (i₀ s : ℕ)
    (a b : Fin s) : A.contiguousPrincipalSubmatrix i₀ s a b = A (i₀ + a.1) (i₀ + b.1) := by
  rfl

/-- Contiguous principal submatrices commute with transposition. -/
theorem contiguousPrincipalSubmatrix_transpose {R : Type*} (A : Matrix ℕ ℕ R) (i₀ s : ℕ) :
    Aᵀ.contiguousPrincipalSubmatrix i₀ s = (A.contiguousPrincipalSubmatrix i₀ s)ᵀ := by
  rfl

private lemma det_submatrix_tridiagonal_lt_step {R : Type*} [CommRing R]
    {A : Matrix ℕ ℕ R} (hA : A.IsTridiagonalInf) {k' : ℕ}
    {rows cols : Fin (k' + 1) → ℕ} (hcols : StrictMono cols)
    (hlt : rows 0 < cols 0) :
    (A.submatrix rows cols).det = 0 ∨
      (cols 0 = rows 0 + 1 ∧
        (A.submatrix rows cols).det =
          A (rows 0) (rows 0 + 1) *
            (A.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ)).det) := by
  by_cases hgap : rows 0 + 1 < cols 0
  · left
    refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (k' + 1)) fun j ↦ ?_
    have hj : cols 0 ≤ cols j := hcols.monotone (Fin.zero_le j)
    exact hA (rows 0) (cols j) (Or.inl (by omega))
  · right
    have heq : cols 0 = rows 0 + 1 := by omega
    refine ⟨heq, ?_⟩
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have htail :
        ∑ j : Fin k', (-1 : R) ^ (j.succ : ℕ) *
          (A.submatrix rows cols) 0 j.succ *
          ((A.submatrix rows cols).submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : cols 0 < cols j.succ := hcols (Fin.succ_pos j)
      have h0 : A (rows 0) (cols j.succ) = 0 :=
        hA (rows 0) (cols j.succ) (Or.inl (by omega))
      simp [h0]
    rw [htail, add_zero]
    simp [heq]

/-- **Tridiagonal minor factorization**: over any commutative ring `R`, every strictly increasing
`k × k` minor of an infinite tridiagonal matrix `A` is either `0`, or equals a finite product of
off-diagonal entries `A i (i + 1)`, `A (i + 1) i` (each of size `1`) and contiguous principal
minors `(A.contiguousPrincipalSubmatrix i₀ s).det` (of size `s ≥ 1`), with the sizes summing to
`k`. -/
theorem det_submatrix_tridiagonal_factorization {R : Type*} [CommRing R]
    {A : Matrix ℕ ℕ R} (hA : A.IsTridiagonalInf) {k : ℕ}
    {rows cols : Fin k → ℕ} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (A.submatrix rows cols).det = 0 ∨
      ∃ L : List (ℕ × R),
        (L.map Prod.fst).sum = k ∧
        (∀ p ∈ L,
          (p.1 = 1 ∧ ∃ i : ℕ, p.2 = A i (i + 1) ∨ p.2 = A (i + 1) i) ∨
          (1 ≤ p.1 ∧ ∃ i₀ : ℕ, p.2 = (A.contiguousPrincipalSubmatrix i₀ p.1).det)) ∧
        (A.submatrix rows cols).det = (L.map Prod.snd).prod := by
  classical
  induction k using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    cases k with
    | zero =>
      right
      refine ⟨[], by simp, by simp, ?_⟩
      simp
    | succ k' =>
      rcases lt_trichotomy (rows 0) (cols 0) with hlt | heq | hgt
      · rcases det_submatrix_tridiagonal_lt_step hA hcols hlt with hzero | ⟨_, hdet⟩
        · exact Or.inl hzero
        · have hsub := ih k' (Nat.lt_succ_self k') hA
            (hrows.comp (Fin.strictMono_succ)) (hcols.comp (Fin.strictMono_succ))
          rcases hsub with hsub0 | ⟨L, hsum, hmem, hprod⟩
          · left
            rw [hdet, hsub0, mul_zero]
          · right
            refine ⟨(1, A (rows 0) (rows 0 + 1)) :: L, ?_, ?_, ?_⟩
            · simp [hsum, add_comm]
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hpL
              · exact Or.inl ⟨rfl, rows 0, Or.inl rfl⟩
              · exact hmem p hpL
            · simp [hdet, hprod]
      · let r₀ : ℕ := rows 0
        by_cases hall : ∀ a : Fin (k' + 1), rows a = r₀ + a.1 ∧ cols a = r₀ + a.1
        · right
          have hmat : A.submatrix rows cols = A.contiguousPrincipalSubmatrix r₀ (k' + 1) := by
            ext a b
            simp [contiguousPrincipalSubmatrix_apply, (hall a).1, (hall b).2]
          refine ⟨[(k' + 1, (A.contiguousPrincipalSubmatrix r₀ (k' + 1)).det)],
            by simp, ?_, by simp [hmat]⟩
          intro p hp
          rcases List.mem_singleton.mp hp with rfl
          exact Or.inr ⟨Nat.succ_pos k', r₀, rfl⟩
        · push Not at hall
          let S : Finset (Fin (k' + 1)) :=
            Finset.univ.filter fun a ↦ rows a ≠ r₀ + a.1 ∨ cols a ≠ r₀ + a.1
          have hS : S.Nonempty := by
            rcases hall with ⟨a, ha⟩
            refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
            by_cases h1 : rows a = r₀ + a.1
            · exact Or.inr (ha h1)
            · exact Or.inl h1
          let aₘ : Fin (k' + 1) := S.min' hS
          let m : ℕ := aₘ.1
          have haₘ_mem : aₘ ∈ S := Finset.min'_mem S hS
          have haₘ_ne : rows aₘ ≠ r₀ + m ∨ cols aₘ ≠ r₀ + m :=
            (Finset.mem_filter.mp haₘ_mem).2
          have hm_pos : 1 ≤ m := by
            by_contra hm0
            have hm0_val : aₘ.1 = 0 := by dsimp [m] at hm0; omega
            have hm0' : aₘ = 0 := Fin.ext hm0_val
            rw [hm0'] at haₘ_ne
            have h0r : rows 0 = r₀ + m := by dsimp [m]; omega
            have h0c : cols 0 = r₀ + m := by dsimp [m]; omega
            rcases haₘ_ne with h1 | h2
            · exact h1 h0r
            · exact h2 h0c
          have hm_lt : m < k' + 1 := aₘ.2
          have hpre : ∀ a : Fin (k' + 1), a.1 < m → rows a = r₀ + a.1 ∧ cols a = r₀ + a.1 := by
            intro a ha
            by_contra hbad
            have haS : a ∈ S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
              by_cases h1 : rows a = r₀ + a.1
              · exact Or.inr (fun h2 ↦ hbad ⟨h1, h2⟩)
              · exact Or.inl h1
            have hle : aₘ ≤ a := Finset.min'_le S a haS
            exact not_le.mpr ha hle
          have hprev_r : rows ⟨m - 1, by omega⟩ = r₀ + (m - 1) :=
            (hpre ⟨m - 1, by omega⟩ (show m - 1 < m by omega)).1
          have hprev_c : cols ⟨m - 1, by omega⟩ = r₀ + (m - 1) :=
            (hpre ⟨m - 1, by omega⟩ (show m - 1 < m by omega)).2
          have hm_ge_r : r₀ + m ≤ rows aₘ := by
            have hstep : rows ⟨m - 1, by omega⟩ < rows aₘ :=
              hrows (show (⟨m - 1, by omega⟩ : Fin (k' + 1)) < aₘ from by
                change m - 1 < m; omega)
            omega
          have hm_ge_c : r₀ + m ≤ cols aₘ := by
            have hstep : cols ⟨m - 1, by omega⟩ < cols aₘ :=
              hcols (show (⟨m - 1, by omega⟩ : Fin (k' + 1)) < aₘ from by
                change m - 1 < m; omega)
            omega
          let n : ℕ := k' + 1 - m
          have hmn : m + n = k' + 1 := by omega
          let e : Fin m ⊕ Fin n ≃ Fin (k' + 1) := finSumFinEquiv.trans (finCongr hmn)
          let rows₂ : Fin n → ℕ := fun b ↦ rows (e (Sum.inr b))
          let cols₂ : Fin n → ℕ := fun b ↦ cols (e (Sum.inr b))
          have hrows₂ : StrictMono rows₂ := by
            intro b₁ b₂ hb
            apply hrows
            change m + b₁.1 < m + b₂.1
            omega
          have hcols₂ : StrictMono cols₂ := by
            intro b₁ b₂ hb
            apply hcols
            change m + b₁.1 < m + b₂.1
            omega
          have hM₁₁ : ∀ a b : Fin m,
              ((A.submatrix rows cols).submatrix e e) (Sum.inl a) (Sum.inl b) =
                A.contiguousPrincipalSubmatrix r₀ m a b := by
            intro a b
            have ha := hpre (e (Sum.inl a)) (by
              change a.1 < m
              exact a.2)
            have hb := hpre (e (Sum.inl b)) (by
              change b.1 < m
              exact b.2)
            simp only [submatrix_apply, contiguousPrincipalSubmatrix_apply]
            rw [ha.1, hb.2]
            rfl
          have hM₂₂ : ∀ a b : Fin n,
              ((A.submatrix rows cols).submatrix e e) (Sum.inr a) (Sum.inr b) =
                (A.submatrix rows₂ cols₂) a b := fun _ _ ↦ rfl
          have hdet_split : (A.submatrix rows cols).det =
              (A.contiguousPrincipalSubmatrix r₀ m).det * (A.submatrix rows₂ cols₂).det := by
            rw [← Matrix.det_submatrix_equiv_self e (A.submatrix rows cols)]
            rcases haₘ_ne with hr_ne | hc_ne
            · have hr_gt : r₀ + m < rows aₘ := by omega
              have hblock : (A.submatrix rows cols).submatrix e e =
                  Matrix.fromBlocks (A.contiguousPrincipalSubmatrix r₀ m)
                    (Matrix.of fun a b ↦
                      ((A.submatrix rows cols).submatrix e e) (Sum.inl a) (Sum.inr b))
                    0 (A.submatrix rows₂ cols₂) := by
                ext x y
                cases x with
                | inl a =>
                  cases y with
                  | inl b => exact hM₁₁ a b
                  | inr b => rfl
                | inr a =>
                  cases y with
                  | inl b =>
                    simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, submatrix_apply]
                    have hb := hpre (e (Sum.inl b)) (by change b.1 < m; exact b.2)
                    have ha_ge : rows aₘ ≤ rows (e (Sum.inr a)) :=
                      hrows.monotone (show aₘ ≤ e (Sum.inr a) from by
                        change m ≤ m + a.1; omega)
                    have hb_eq : cols (e (Sum.inl b)) = r₀ + b.1 := hb.2
                    exact hA _ _ (Or.inr (by omega))
                  | inr b => exact hM₂₂ a b
              rw [hblock, Matrix.det_fromBlocks_zero₂₁]
            · have hc_gt : r₀ + m < cols aₘ := by omega
              have hblock : (A.submatrix rows cols).submatrix e e =
                  Matrix.fromBlocks (A.contiguousPrincipalSubmatrix r₀ m) 0
                    (Matrix.of fun a b ↦
                      ((A.submatrix rows cols).submatrix e e) (Sum.inr a) (Sum.inl b))
                    (A.submatrix rows₂ cols₂) := by
                ext x y
                cases x with
                | inl a =>
                  cases y with
                  | inl b => exact hM₁₁ a b
                  | inr b =>
                    simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply]
                    have ha := hpre (e (Sum.inl a)) (by change a.1 < m; exact a.2)
                    have hb_ge : cols aₘ ≤ cols (e (Sum.inr b)) :=
                      hcols.monotone (show aₘ ≤ e (Sum.inr b) from by
                        change m ≤ m + b.1; omega)
                    have ha_eq : rows (e (Sum.inl a)) = r₀ + a.1 := ha.1
                    exact hA _ _ (Or.inl (by omega))
                | inr a =>
                  cases y with
                  | inl b => rfl
                  | inr b => exact hM₂₂ a b
              rw [hblock, Matrix.det_fromBlocks_zero₁₂]
          have hsub := ih n (by omega) hA hrows₂ hcols₂
          rcases hsub with hsub0 | ⟨L, hsum, hmem, hprod⟩
          · left
            rw [hdet_split, hsub0, mul_zero]
          · right
            refine ⟨(m, (A.contiguousPrincipalSubmatrix r₀ m).det) :: L, ?_, ?_, ?_⟩
            · simp [hsum, hmn]
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hpL
              · exact Or.inr ⟨hm_pos, r₀, rfl⟩
              · exact hmem p hpL
            · simp [hdet_split, hprod]
      · have hdetT : (A.submatrix rows cols).det = (Aᵀ.submatrix cols rows).det := by
          rw [← Matrix.det_transpose]
          rfl
        rcases det_submatrix_tridiagonal_lt_step hA.transpose hrows hgt with hzero | ⟨_, hdet⟩
        · left
          rw [hdetT, hzero]
        · have hsub := ih k' (Nat.lt_succ_self k') hA
            (hrows.comp (Fin.strictMono_succ)) (hcols.comp (Fin.strictMono_succ))
          have hsubT :
              (Aᵀ.submatrix (cols ∘ Fin.succ) (rows ∘ Fin.succ)).det =
                (A.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ)).det := by
            rw [← Matrix.det_transpose]
            rfl
          rw [hdetT, hdet, hsubT]
          rcases hsub with hsub0 | ⟨L, hsum, hmem, hprod⟩
          · left
            rw [hsub0, mul_zero]
          · right
            refine ⟨(1, A (cols 0 + 1) (cols 0)) :: L, ?_, ?_, ?_⟩
            · simp [hsum, add_comm]
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hpL
              · exact Or.inl ⟨rfl, cols 0, Or.inr rfl⟩
              · exact hmem p hpL
            · simp [hprod, transpose_apply]

/-- **Contiguous principal minor criterion for tridiagonal matrices (order `r ≥ 1`)**: an infinite
tridiagonal matrix `A` over a partially ordered commutative ring is totally nonnegative of order
`r` if and only if all superdiagonal and subdiagonal entries `A i (i + 1)`, `A (i + 1) i` are
nonnegative and every contiguous principal minor of size `s ≤ r` is nonnegative. -/
theorem isTotallyNonnegOfOrder_tridiagonal_iff {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix ℕ ℕ R} (hA : A.IsTridiagonalInf) {r : ℕ} (hr : 1 ≤ r) :
    A.IsTotallyNonnegOfOrder r ↔
      (∀ i : ℕ, 0 ≤ A i (i + 1) ∧ 0 ≤ A (i + 1) i) ∧
      (∀ s : ℕ, s ≤ r → ∀ i₀ : ℕ, 0 ≤ (A.contiguousPrincipalSubmatrix i₀ s).det) := by
  constructor
  · intro hTN
    refine ⟨fun i ↦ ⟨hTN.entry_nonneg hr i (i + 1), hTN.entry_nonneg hr (i + 1) i⟩,
      fun s hs i₀ ↦ ?_⟩
    have hmono : StrictMono (fun a : Fin s ↦ i₀ + a.1) := fun a b hab ↦
      Nat.add_lt_add_left hab i₀
    exact hTN hs hmono hmono
  · rintro ⟨hoff, hprin⟩ k hk rows cols hrows hcols
    rcases det_submatrix_tridiagonal_factorization hA hrows hcols with
      hzero | ⟨L, hsum, hmem, hprod⟩
    · rw [hzero]
    · rw [hprod]
      refine List.prod_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hpL, rfl⟩
      rcases hmem p hpL with ⟨_, i, h1 | h2⟩ | ⟨_, i₀, hp2⟩
      · rw [h1]; exact (hoff i).1
      · rw [h2]; exact (hoff i).2
      · have hp1_le : p.1 ≤ r := by
          have hle_sum : p.1 ≤ (L.map Prod.fst).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hpL)
          omega
        rw [hp2]
        exact hprin p.1 hp1_le i₀

/-- **Contiguous principal minor criterion for tridiagonal matrices**: an infinite tridiagonal
matrix `A` over a partially ordered commutative ring is totally nonnegative if and only if all
superdiagonal and subdiagonal entries are nonnegative and every contiguous principal minor is
nonnegative. -/
theorem isTotallyNonneg_tridiagonal_iff {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix ℕ ℕ R} (hA : A.IsTridiagonalInf) :
    A.IsTotallyNonneg ↔
      (∀ i : ℕ, 0 ≤ A i (i + 1) ∧ 0 ≤ A (i + 1) i) ∧
      (∀ s i₀ : ℕ, 0 ≤ (A.contiguousPrincipalSubmatrix i₀ s).det) := by
  constructor
  · intro hTN
    have hTN' : A.IsTotallyNonnegRect := (isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hTN
    refine ⟨fun i ↦ ⟨(hTN'.ofOrder 1).entry_nonneg le_rfl i (i + 1),
        (hTN'.ofOrder 1).entry_nonneg le_rfl (i + 1) i⟩, fun s i₀ ↦ ?_⟩
    exact ((isTotallyNonnegOfOrder_tridiagonal_iff hA (r := max s 1) (le_max_right s 1)).mp
      (hTN'.ofOrder (max s 1))).2 s (le_max_left s 1) i₀
  · rintro ⟨hoff, hprin⟩ k rows cols hrows hcols
    have hTN : A.IsTotallyNonnegOfOrder (max k 1) :=
      (isTotallyNonnegOfOrder_tridiagonal_iff hA (le_max_right k 1)).mpr
        ⟨hoff, fun s _ i₀ ↦ hprin s i₀⟩
    exact hTN (le_max_left k 1) hrows hcols

/-- **Principal minor expansion of `A + diagonal d`**: for any finite square matrix `A` and
diagonal `d` over a commutative ring `R`, `(A + diagonal d).det` expands over subsets
`J : Finset (Fin n)` as the product of the ordered principal minor of `A` on `J` and the product
of `d i` over `i ∈ Finset.univ \ J`. -/
theorem det_add_diagonal_eq_sum_powerset {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (d : Fin n → R) :
    (A + diagonal d).det =
      ∑ J : Finset (Fin n),
        (A.submatrix (fun a : Fin J.card ↦ J.orderEmbOfFin rfl a)
          (fun a : Fin J.card ↦ J.orderEmbOfFin rfl a)).det *
          ∏ i ∈ Finset.univ \ J, d i := by
  rw [Matrix.det_add_diagonal_eq_sum_principalMinor]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [mul_comm, Matrix.principalMinor_def]
  have hcompl : Jᶜ = Finset.univ \ J := Finset.compl_eq_univ_sdiff J
  rw [hcompl]
  congr 1
  let e : Fin J.card ≃ {i : Fin n // i ∈ J} := (J.orderIsoOfFin rfl).toEquiv
  have hsub :
      A.submatrix (fun a : Fin J.card ↦ J.orderEmbOfFin rfl a)
        (fun a : Fin J.card ↦ J.orderEmbOfFin rfl a) =
      (A.submatrix (Subtype.val : {i : Fin n // i ∈ J} → Fin n) Subtype.val).submatrix e e := by
    ext a b
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- **Weak tridiagonal comparison theorem (order `r`)**: adding any nonnegative diagonal matrix
to an infinite tridiagonal matrix that is totally nonnegative of order `r` preserves order-`r`
total nonnegativity. -/
theorem IsTotallyNonnegOfOrder.add_diagonal_of_isTridiagonalInf {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {A : Matrix ℕ ℕ R}
    (hT : A.IsTridiagonalInf) (hA : A.IsTotallyNonnegOfOrder r)
    {d : ℕ → R} (hd : ∀ i, 0 ≤ d i) :
    (A + diagonal d).IsTotallyNonnegOfOrder r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro k hk rows cols _ _
    cases k with
    | zero => simp
    | succ k' => omega
  · rw [isTotallyNonnegOfOrder_tridiagonal_iff (hT.add_diagonal d) hr]
    constructor
    · intro i
      have h1 : (A + diagonal d) i (i + 1) = A i (i + 1) := by
        rw [Matrix.add_apply, diagonal_apply_ne d (Nat.ne_of_lt (Nat.lt_succ_self i)), add_zero]
      have h2 : (A + diagonal d) (i + 1) i = A (i + 1) i := by
        rw [Matrix.add_apply, diagonal_apply_ne d (Nat.ne_of_gt (Nat.lt_succ_self i)), add_zero]
      rw [h1, h2]
      exact ⟨hA.entry_nonneg hr i (i + 1), hA.entry_nonneg hr (i + 1) i⟩
    · intro s hs i₀
      have hsub : (A + diagonal d).contiguousPrincipalSubmatrix i₀ s =
          A.contiguousPrincipalSubmatrix i₀ s + diagonal (fun a : Fin s ↦ d (i₀ + a.1)) := by
        ext a b
        simp only [contiguousPrincipalSubmatrix_apply, Matrix.add_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : i₀ + a.1 ≠ i₀ + b.1 := fun h ↦ hab (Fin.ext (Nat.add_left_cancel h))
          rw [diagonal_apply_ne d hne, diagonal_apply_ne _ hab]
      rw [hsub, det_add_diagonal_eq_sum_powerset]
      refine Finset.sum_nonneg fun J _ ↦ mul_nonneg ?_ (Finset.prod_nonneg fun a _ ↦ hd _)
      have hminor :
          (A.contiguousPrincipalSubmatrix i₀ s).submatrix
              (fun a : Fin J.card ↦ J.orderEmbOfFin rfl a)
              (fun a : Fin J.card ↦ J.orderEmbOfFin rfl a) =
            A.submatrix (fun a : Fin J.card ↦ i₀ + (J.orderEmbOfFin rfl a).1)
              (fun a : Fin J.card ↦ i₀ + (J.orderEmbOfFin rfl a).1) := by
        ext a b
        rfl
      rw [hminor]
      have hcard : J.card ≤ r := le_trans (by simpa using Finset.card_le_univ J) hs
      have hmono : StrictMono (fun a : Fin J.card ↦ i₀ + (J.orderEmbOfFin rfl a).1) :=
        fun a b hab ↦ Nat.add_lt_add_left ((J.orderEmbOfFin rfl).strictMono hab) i₀
      exact hA hcard hmono hmono

/-- **Weak tridiagonal comparison theorem**: adding any nonnegative diagonal matrix to an infinite
totally nonnegative tridiagonal matrix preserves total nonnegativity. -/
theorem IsTotallyNonneg.add_diagonal_of_isTridiagonalInf {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {A : Matrix ℕ ℕ R}
    (hT : A.IsTridiagonalInf) (hA : A.IsTotallyNonneg)
    {d : ℕ → R} (hd : ∀ i, 0 ≤ d i) :
    (A + diagonal d).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hAk : A.IsTotallyNonnegOfOrder k :=
    ((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA).ofOrder k
  exact (hAk.add_diagonal_of_isTridiagonalInf hT hd) le_rfl hrows hcols

end Tridiagonal

/-! ### 5. Concrete witnesses -/

section Witnesses

private def tridiagWitnessMatrix : Matrix ℕ ℕ ℤ :=
  Matrix.of fun i j ↦
    if i < 3 ∧ j < 3 then
      if i = j then 2 else if i + 1 = j ∨ j + 1 = i then 1 else 0
    else 0

private lemma tridiagWitnessMatrix_isTridiagonalInf :
    tridiagWitnessMatrix.IsTridiagonalInf := by
  intro i j h
  simp only [tridiagWitnessMatrix, Matrix.of_apply]
  split_ifs <;> omega

private lemma tridiagWitnessMatrix_contiguousPrincipal_det_nonneg (s : ℕ) (hs : s ≤ 3) (i₀ : ℕ) :
    0 ≤ (tridiagWitnessMatrix.contiguousPrincipalSubmatrix i₀ s).det := by
  rcases le_or_gt 3 i₀ with hi | hi
  · cases s with
    | zero => simp
    | succ s' =>
      have h0 : (tridiagWitnessMatrix.contiguousPrincipalSubmatrix i₀ (s' + 1)).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (s' + 1)) fun j ↦ ?_
        simp only [contiguousPrincipalSubmatrix_apply, tridiagWitnessMatrix, Matrix.of_apply]
        have hnot : ¬ i₀ < 3 := by omega
        simp [hnot]
      rw [h0]
  · interval_cases s
    · simp
    · rw [Matrix.det_fin_one]
      interval_cases i₀ <;> decide
    · rw [Matrix.det_fin_two]
      interval_cases i₀ <;> decide
    · rw [Matrix.det_fin_three]
      interval_cases i₀ <;> decide

/-- Concrete witness of a nontrivial infinite bidiagonal matrix over `ℤ` that is supported on two
consecutive diagonals and totally nonnegative. -/
theorem exists_isTwoConsecutiveDiags_isTotallyNonneg :
    ∃ A : Matrix ℕ ℕ ℤ, A.IsTwoConsecutiveDiags 0 ∧ A.IsTotallyNonneg ∧
      A 0 0 = 2 ∧ A 0 1 = 3 := by
  let A : Matrix ℕ ℕ ℤ :=
    Matrix.of fun i j ↦ if j = i then 2 else if j = i + 1 then 3 else 0
  refine ⟨A, ?_, ?_, by simp [A], by simp [A]⟩
  · intro i j h1 h2
    simp only [A, Matrix.of_apply]
    split_ifs <;> omega
  · rw [isTotallyNonneg_of_isTwoConsecutiveDiags_iff (d := 0)]
    · intro i j
      simp only [A, Matrix.of_apply]
      split_ifs <;> decide
    · intro i j h1 h2
      simp only [A, Matrix.of_apply]
      split_ifs <;> omega

/-- Concrete witness of a nontrivial infinite tridiagonal matrix over `ℤ` verified via
`Matrix.isTotallyNonnegOfOrder_tridiagonal_iff` to be totally nonnegative of order `3` with a
strictly positive `3 × 3` leading contiguous principal minor. -/
theorem exists_isTridiagonalInf_isTotallyNonnegOfOrder_three :
    ∃ A : Matrix ℕ ℕ ℤ, A.IsTridiagonalInf ∧ A.IsTotallyNonnegOfOrder 3 ∧
      0 < (A.contiguousPrincipalSubmatrix 0 3).det := by
  refine ⟨tridiagWitnessMatrix, tridiagWitnessMatrix_isTridiagonalInf, ?_, ?_⟩
  · rw [isTotallyNonnegOfOrder_tridiagonal_iff tridiagWitnessMatrix_isTridiagonalInf (by decide)]
    refine ⟨fun i ↦ ?_, tridiagWitnessMatrix_contiguousPrincipal_det_nonneg⟩
    simp only [tridiagWitnessMatrix, Matrix.of_apply]
    constructor <;> split_ifs <;> decide
  · rw [Matrix.det_fin_three]
    decide

/-- Concrete witness of the weak tridiagonal comparison theorem
`Matrix.IsTotallyNonnegOfOrder.add_diagonal_of_isTridiagonalInf`: adding a strictly positive
diagonal perturbation to a totally nonnegative tridiagonal matrix preserves order-`3` total
nonnegativity and strictly increases the leading `3 × 3` principal minor. -/
theorem exists_isTridiagonalInf_add_diagonal_witness :
    ∃ (A : Matrix ℕ ℕ ℤ) (d : ℕ → ℤ),
      A.IsTridiagonalInf ∧ A.IsTotallyNonnegOfOrder 3 ∧ (∀ i, 0 ≤ d i) ∧
      (A + diagonal d).IsTotallyNonnegOfOrder 3 ∧
      (A.contiguousPrincipalSubmatrix 0 3).det <
        ((A + diagonal d).contiguousPrincipalSubmatrix 0 3).det := by
  let d : ℕ → ℤ := fun i ↦ if i < 3 then 1 else 0
  have hTN : tridiagWitnessMatrix.IsTotallyNonnegOfOrder 3 := by
    rw [isTotallyNonnegOfOrder_tridiagonal_iff tridiagWitnessMatrix_isTridiagonalInf (by decide)]
    refine ⟨fun i ↦ ?_, tridiagWitnessMatrix_contiguousPrincipal_det_nonneg⟩
    simp only [tridiagWitnessMatrix, Matrix.of_apply]
    constructor <;> split_ifs <;> decide
  have hd : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp only [d]
    split_ifs <;> decide
  refine ⟨tridiagWitnessMatrix, d, tridiagWitnessMatrix_isTridiagonalInf, hTN, hd,
    hTN.add_diagonal_of_isTridiagonalInf tridiagWitnessMatrix_isTridiagonalInf hd, ?_⟩
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  decide

end Witnesses

end Matrix
