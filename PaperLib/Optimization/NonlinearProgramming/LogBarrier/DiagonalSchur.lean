module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field

/-!
# Coordinate-Split Schur Complements and Dominant-Diagonal Row Attenuation

This module develops coordinate-split `1 + (n - 1)` block Schur-complement theory for square
matrices and applies it to dominant-diagonal barrier perturbations `H + diagonal d` where a single
diagonal entry `d j` diverges relative to bounded off-diagonal couplings and a uniformly
nonsingular complementary principal submatrix:

1. **Coordinate-split block decomposition**: `PaperLib.Matrix.coordSplitEquiv` splits `ι` around an
   index `j : ι` as `Unit ⊕ {i : ι // i ≠ j}`, giving `PaperLib.Matrix.submatrix_coordSplitEquiv`
   and `PaperLib.Matrix.sum_coordSplit` (valid even when `Fintype.card ι = 1`, where
   `{i // i ≠ j}` is empty).
2. **Exact Schur-complement inverse row formulas**: `PaperLib.Matrix.coordSchurScalar` defines the
   scalar Schur complement of the principal block away from `j`, yielding
   `PaperLib.Matrix.isUnit_iff_coordSchurScalar_ne_zero`,
   `PaperLib.Matrix.isUnit_of_coordSchurScalar_ne_zero`,
   `PaperLib.Matrix.inv_apply_self_of_coordSchurScalar_ne_zero`, and
   `PaperLib.Matrix.inv_apply_ne_of_coordSchurScalar_ne_zero`.
3. **Deterministic dominant-diagonal invertibility and row-norm bounds**: when `|H a b| ≤ B_H`,
   the complementary block `C` of `H + diagonal d` is invertible with `|C⁻¹ a b| ≤ B_C`, and
   `d j` dominates `2 * ((card {i // i ≠ j}) ^ 2 * B_H ^ 2 * B_C + B_H)`, we obtain
   `PaperLib.Matrix.half_le_coordSchurScalar_add_diagonal`,
   `PaperLib.Matrix.isUnit_add_diagonal_of_diag_large`,
   `PaperLib.Matrix.inv_add_diagonal_diag_abs_le`,
   `PaperLib.Matrix.inv_add_diagonal_offDiag_abs_le`, and
   `PaperLib.Matrix.inv_add_diagonal_mul_abs_le`.
4. **Filter / asymptotic feedback attenuation**: along any filter `F : Filter α`, uniform bounds on
   `H`, `Q`, and `C⁻¹` together with `Tendsto (fun t ↦ d t j) F atTop` imply
   `PaperLib.Matrix.eventually_isUnit_add_diagonal`,
   `PaperLib.Matrix.isBigO_row_inv_add_diagonal_mul`,
   `PaperLib.Matrix.tendsto_row_inv_add_diagonal_mul_zero`, and the vector form
   `PaperLib.Matrix.tendsto_row_inv_add_diagonal_mul_vec_zero`.
5. **Concrete witnesses and sharpness counterexamples**: private `Fin 1` and `Fin 2` attenuation
   witnesses together with public counterexamples demonstrating that dropping uniform
   nonsingularity of the complementary block `C` breaks eventual invertibility, convergence to `0`,
   and `O((d j)⁻¹)` attenuation.

## Main declarations

- `PaperLib.Matrix.coordSplitEquiv`, `PaperLib.Matrix.coordSplitEquiv_inl`,
  `PaperLib.Matrix.coordSplitEquiv_inr`, `PaperLib.Matrix.coordSplitEquiv_symm_self`,
  `PaperLib.Matrix.coordSplitEquiv_symm_ne`, `PaperLib.Matrix.submatrix_coordSplitEquiv`,
  `PaperLib.Matrix.sum_coordSplit`.
- `PaperLib.Matrix.coordSchurScalar`, `PaperLib.Matrix.coordSchurScalar_def`,
  `PaperLib.Matrix.coordSchurScalar_eq_sub_dotProduct`,
  `PaperLib.Matrix.coordSchurScalar_of_subsingleton`, `PaperLib.Matrix.coordSchurScalar_diagonal`,
  `PaperLib.Matrix.coordSchurScalar_add_diagonal`,
  `PaperLib.Matrix.isUnit_iff_coordSchurScalar_ne_zero`,
  `PaperLib.Matrix.isUnit_of_coordSchurScalar_ne_zero`,
  `PaperLib.Matrix.inv_apply_self_of_coordSchurScalar_ne_zero`,
  `PaperLib.Matrix.inv_apply_ne_of_coordSchurScalar_ne_zero`.
- `PaperLib.Matrix.half_le_coordSchurScalar_add_diagonal`,
  `PaperLib.Matrix.isUnit_add_diagonal_of_diag_large`,
  `PaperLib.Matrix.inv_add_diagonal_diag_abs_le`,
  `PaperLib.Matrix.inv_add_diagonal_offDiag_abs_le`,
  `PaperLib.Matrix.inv_add_diagonal_mul_abs_le`.
- `PaperLib.Matrix.eventually_isUnit_add_diagonal`,
  `PaperLib.Matrix.isBigO_row_inv_add_diagonal_mul`,
  `PaperLib.Matrix.tendsto_row_inv_add_diagonal_mul_zero`,
  `PaperLib.Matrix.tendsto_row_inv_add_diagonal_mul_vec_zero`.
- `PaperLib.Matrix.counterexample_singular_complement_not_tendsto`,
  `PaperLib.Matrix.counterexample_unbounded_inv_complement_singular`,
  `PaperLib.Matrix.counterexample_unbounded_inv_complement_not_tendsto`.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Coordinate-split block decomposition around a single index -/

section CoordSplit

variable {ι : Type*} [DecidableEq ι]

/-- Equivalence splitting an index type `ι` into the distinguished coordinate `j` (`Sum.inl ()`)
and its complement `{i : ι // i ≠ j}` (`Sum.inr ⟨i, hi⟩`). -/
@[expose]
def coordSplitEquiv (j : ι) : Unit ⊕ {i : ι // i ≠ j} ≃ ι where
  toFun := Sum.elim (fun _ ↦ j) Subtype.val
  invFun i := if h : i = j then Sum.inl () else Sum.inr ⟨i, h⟩
  left_inv := by rintro (⟨⟩ | ⟨i, hi⟩) <;> simp [*]
  right_inv i := by by_cases h : i = j <;> simp [h]

/-- Evaluation of `coordSplitEquiv j` on `Sum.inl u`. -/
@[simp, grind =]
theorem coordSplitEquiv_inl (j : ι) (u : Unit) : coordSplitEquiv j (Sum.inl u) = j := rfl

/-- Evaluation of `coordSplitEquiv j` on `Sum.inr i`. -/
@[simp, grind =]
theorem coordSplitEquiv_inr (j : ι) (i : {i : ι // i ≠ j}) :
    coordSplitEquiv j (Sum.inr i) = i.1 := rfl

/-- Evaluation of `(coordSplitEquiv j).symm` at the distinguished index `j`. -/
@[simp, grind =]
theorem coordSplitEquiv_symm_self (j : ι) : (coordSplitEquiv j).symm j = Sum.inl () := by
  simp [coordSplitEquiv]

/-- Evaluation of `(coordSplitEquiv j).symm` at an index `i ≠ j`. -/
@[simp]
theorem coordSplitEquiv_symm_ne {j i : ι} (hi : i ≠ j) :
    (coordSplitEquiv j).symm i = Sum.inr ⟨i, hi⟩ := by
  simp [coordSplitEquiv, hi]

/-- Reindexing a square matrix along `coordSplitEquiv j` yields a `1 + (n - 1)` `fromBlocks`
partition around coordinate `j`. -/
theorem submatrix_coordSplitEquiv {α : Type*} (M : Matrix ι ι α) (j : ι) :
    M.submatrix (coordSplitEquiv j) (coordSplitEquiv j) =
      fromBlocks (of fun _ _ ↦ M j j) (of fun _ b ↦ M j b.1)
        (of fun a _ ↦ M a.1 j) (M.submatrix Subtype.val Subtype.val) := by
  ext (u | a) (v | b) <;> simp

/-- Splitting a finite sum over `ι` into the `j`-th term and the sum over `{i // i ≠ j}`. -/
theorem sum_coordSplit [Fintype ι] {M : Type*} [AddCommMonoid M] (j : ι) (f : ι → M) :
    ∑ i : ι, f i = f j + ∑ i : {i : ι // i ≠ j}, f i.1 := by
  rw [← Fintype.sum_equiv (coordSplitEquiv j) (fun x ↦ f (coordSplitEquiv j x)) f fun _ ↦ rfl,
    Fintype.sum_sum_type, Finset.univ_unique]
  simp

end CoordSplit

/-! ### 2. Exact Schur-complement inverse row formula -/

section CoordSchur

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The scalar Schur complement of the principal block away from coordinate `j` in `M`:
`M j j - ∑ a, ∑ b, M j a.1 * ((M.submatrix Subtype.val Subtype.val)⁻¹ a b) * M b.1 j`. -/
@[expose]
noncomputable def coordSchurScalar (M : Matrix ι ι K) (j : ι) : K :=
  M j j - ∑ a : {i // i ≠ j}, ∑ b : {i // i ≠ j},
    M j a.1 *
      ((M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} K)⁻¹ a b) *
      M b.1 j

/-- Definitional equation for `PaperLib.Matrix.coordSchurScalar`. -/
theorem coordSchurScalar_def (M : Matrix ι ι K) (j : ι) :
    coordSchurScalar M j = M j j - ∑ a : {i // i ≠ j}, ∑ b : {i // i ≠ j},
      M j a.1 *
        ((M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
          Matrix {i // i ≠ j} {i // i ≠ j} K)⁻¹ a b) *
        M b.1 j :=
  rfl

/-- `PaperLib.Matrix.coordSchurScalar` written in `dotProduct` / `mulVec` form. -/
theorem coordSchurScalar_eq_sub_dotProduct (M : Matrix ι ι K) (j : ι) :
    coordSchurScalar M j =
      M j j - (fun a : {i // i ≠ j} ↦ M j a.1) ⬝ᵥ
        ((M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
          Matrix {i // i ≠ j} {i // i ≠ j} K)⁻¹ *ᵥ fun b ↦ M b.1 j) := by
  simp only [coordSchurScalar, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- On a subsingleton index type (in particular `Fin 1`), `coordSchurScalar M j = M j j`. -/
@[simp]
theorem coordSchurScalar_of_subsingleton [Subsingleton ι] (M : Matrix ι ι K) (j : ι) :
    coordSchurScalar M j = M j j := by
  have : IsEmpty {i : ι // i ≠ j} := ⟨fun x ↦ x.2 (Subsingleton.elim x.1 j)⟩
  simp [coordSchurScalar]

/-- For a diagonal matrix, `coordSchurScalar (diagonal v) j = v j`. -/
@[simp]
theorem coordSchurScalar_diagonal (v : ι → K) (j : ι) :
    coordSchurScalar (diagonal v) j = v j := by
  simp only [coordSchurScalar, diagonal_apply_eq]
  refine sub_eq_self.mpr (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_)
  rw [diagonal_apply_ne v a.2.symm, zero_mul, zero_mul]

/-- Off-diagonal invariance of `coordSchurScalar` under diagonal shifts `H + diagonal d`. -/
theorem coordSchurScalar_add_diagonal (H : Matrix ι ι K) (d : ι → K) (j : ι) :
    coordSchurScalar (H + diagonal d) j =
      H j j + d j - ∑ a : {i // i ≠ j}, ∑ b : {i // i ≠ j},
        H j a.1 *
          (((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
            Matrix {i // i ≠ j} {i // i ≠ j} K)⁻¹ a b) *
          H b.1 j := by
  simp only [coordSchurScalar, Matrix.add_apply, diagonal_apply_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [diagonal_apply_ne d a.2.symm, diagonal_apply_ne d b.2, add_zero, add_zero]

private lemma schurBlock_submatrix_coordSplit (M : Matrix ι ι K) (j : ι) :
    (of fun _ _ : Unit ↦ M j j) -
      (of fun (_ : Unit) (b : {i // i ≠ j}) ↦ M j b.1) *
        (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
          Matrix {i // i ≠ j} {i // i ≠ j} K)⁻¹ *
        (of fun (a : {i // i ≠ j}) (_ : Unit) ↦ M a.1 j) =
      diagonal fun _ : Unit ↦ coordSchurScalar M j := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.sub_apply, of_apply, Matrix.mul_apply, diagonal_apply_eq, coordSchurScalar]
  congr 1
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private lemma isUnit_diagUnit_of_ne_zero {x : K} (hx : x ≠ 0) :
    IsUnit (diagonal fun _ : Unit ↦ x) := by
  rw [isUnit_diagonal]
  exact ⟨⟨fun _ ↦ x, fun _ ↦ x⁻¹,
    funext fun _ ↦ mul_inv_cancel₀ hx, funext fun _ ↦ inv_mul_cancel₀ hx⟩, rfl⟩

private lemma inv_submatrix_coordSplitEquiv_eq {M : Matrix ι ι K} {j : ι}
    (hC : IsUnit (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} K))
    (hs : coordSchurScalar M j ≠ 0) :
    let B : Matrix Unit {i // i ≠ j} K := of fun _ b ↦ M j b.1
    let C_col : Matrix {i // i ≠ j} Unit K := of fun a _ ↦ M a.1 j
    let C : Matrix {i // i ≠ j} {i // i ≠ j} K :=
      M.submatrix Subtype.val Subtype.val
    let S_inv : Matrix Unit Unit K := diagonal fun _ ↦ (coordSchurScalar M j)⁻¹
    M⁻¹.submatrix (coordSplitEquiv j) (coordSplitEquiv j) =
      fromBlocks S_inv (-(S_inv * B * C⁻¹)) (-(C⁻¹ * C_col * S_inv))
        (C⁻¹ + C⁻¹ * C_col * S_inv * B * C⁻¹) := by
  let A : Matrix Unit Unit K := of fun _ _ ↦ M j j
  let B : Matrix Unit {i // i ≠ j} K := of fun _ b ↦ M j b.1
  let C_col : Matrix {i // i ≠ j} Unit K := of fun a _ ↦ M a.1 j
  let D : Matrix {i // i ≠ j} {i // i ≠ j} K :=
    M.submatrix Subtype.val Subtype.val
  cases hC.nonempty_invertible
  have hS_eq : A - B * ⅟D * C_col = diagonal fun _ : Unit ↦ coordSchurScalar M j := by
    rw [invOf_eq_nonsing_inv]
    exact schurBlock_submatrix_coordSplit M j
  have hS_unit : IsUnit (A - B * ⅟D * C_col) := hS_eq ▸ isUnit_diagUnit_of_ne_zero hs
  cases hS_unit.nonempty_invertible
  let _ := fromBlocks₂₂Invertible A B C_col D
  have hS_inv_eq : ⅟(A - B * ⅟D * C_col) = diagonal fun _ : Unit ↦ (coordSchurScalar M j)⁻¹ := by
    rw [invOf_eq_nonsing_inv, hS_eq, inv_subsingleton]
    ext ⟨⟩ ⟨⟩
    simp [Ring.inverse_eq_inv']
  rw [← inv_submatrix_equiv, submatrix_coordSplitEquiv, ← invOf_eq_nonsing_inv,
    invOf_fromBlocks₂₂_eq A B C_col D, hS_inv_eq, invOf_eq_nonsing_inv]

/-- When the principal block away from `j` is a unit, `M` is a unit if and only if
`coordSchurScalar M j ≠ 0`. -/
theorem isUnit_iff_coordSchurScalar_ne_zero {M : Matrix ι ι K} {j : ι}
    (hC : IsUnit (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} K)) :
    IsUnit M ↔ coordSchurScalar M j ≠ 0 := by
  let A : Matrix Unit Unit K := of fun _ _ ↦ M j j
  let B : Matrix Unit {i // i ≠ j} K := of fun _ b ↦ M j b.1
  let C_col : Matrix {i // i ≠ j} Unit K := of fun a _ ↦ M a.1 j
  let D : Matrix {i // i ≠ j} {i // i ≠ j} K := M.submatrix Subtype.val Subtype.val
  cases hC.nonempty_invertible
  rw [← isUnit_submatrix_equiv (coordSplitEquiv j) (coordSplitEquiv j),
    submatrix_coordSplitEquiv]
  change IsUnit (fromBlocks A B C_col D) ↔ _
  rw [isUnit_fromBlocks_iff_of_invertible₂₂, invOf_eq_nonsing_inv,
    schurBlock_submatrix_coordSplit, isUnit_diagonal]
  constructor
  · rintro ⟨u, hu⟩
    have hmul : (u : Unit → K) () * (u⁻¹ : Unit → K) () = 1 := by
      simpa using congr_fun u.mul_inv ()
    rw [hu] at hmul
    exact left_ne_zero_of_mul_eq_one hmul
  · intro hs
    exact ⟨⟨fun _ ↦ coordSchurScalar M j, fun _ ↦ (coordSchurScalar M j)⁻¹,
      funext fun _ ↦ mul_inv_cancel₀ hs, funext fun _ ↦ inv_mul_cancel₀ hs⟩, rfl⟩

/-- Invertibility of `M` from invertibility of the complementary principal submatrix and
nonvanishing of `coordSchurScalar M j`. -/
theorem isUnit_of_coordSchurScalar_ne_zero {M : Matrix ι ι K} {j : ι}
    (hC : IsUnit (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} K))
    (hs : coordSchurScalar M j ≠ 0) : IsUnit M :=
  (isUnit_iff_coordSchurScalar_ne_zero hC).mpr hs

/-- Exact diagonal entry formula `M⁻¹ j j = (coordSchurScalar M j)⁻¹`. -/
theorem inv_apply_self_of_coordSchurScalar_ne_zero {M : Matrix ι ι K} {j : ι}
    (hC : IsUnit (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} K))
    (hs : coordSchurScalar M j ≠ 0) :
    M⁻¹ j j = (coordSchurScalar M j)⁻¹ := by
  have h := congr_fun (congr_fun (inv_submatrix_coordSplitEquiv_eq hC hs) (Sum.inl ())) (Sum.inl ())
  simpa using h

/-- Exact off-diagonal row entry formula for `M⁻¹ j i` (`i ≠ j`) in terms of `coordSchurScalar` and
the inverse of the complementary principal block. -/
theorem inv_apply_ne_of_coordSchurScalar_ne_zero {M : Matrix ι ι K} {j : ι}
    (hC : IsUnit (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} K))
    (hs : coordSchurScalar M j ≠ 0) {i : ι} (hi : i ≠ j) :
    M⁻¹ j i = -(coordSchurScalar M j)⁻¹ * ∑ a : {k // k ≠ j}, M j a.1 *
      ((M.submatrix (Subtype.val : {k // k ≠ j} → ι) Subtype.val :
        Matrix {k // k ≠ j} {k // k ≠ j} K)⁻¹ a ⟨i, hi⟩) := by
  have h := congr_fun (congr_fun (inv_submatrix_coordSplitEquiv_eq hC hs) (Sum.inl ()))
    (Sum.inr ⟨i, hi⟩)
  simpa [Matrix.mul_apply, Finset.mul_sum, mul_assoc] using h

end CoordSchur

/-! ### 3. Deterministic dominant-diagonal invertibility and row-norm bounds -/

section DominantDiagonal

variable {ι n : Type*} [Fintype ι] [DecidableEq ι]

/-- Lower bound `d j / 2 ≤ coordSchurScalar (H + diagonal d) j` when `d j` dominates the bounded
off-diagonal coupling and complementary inverse norm. -/
theorem half_le_coordSchurScalar_add_diagonal {H : Matrix ι ι ℝ} {d : ι → ℝ} {j : ι}
    {B_H B_C : ℝ} (hH : ∀ a b, |H a b| ≤ B_H)
    (hC_bound : ∀ a b,
      |((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd_dom : 2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H) ≤ d j) :
    d j / 2 ≤ coordSchurScalar (H + diagonal d) j := by
  let C_inv := ((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
    Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹
  have hBH : 0 ≤ B_H := (abs_nonneg (H j j)).trans (hH j j)
  have hdiag : -B_H ≤ H j j := (abs_le.mp (hH j j)).1
  have hsum_le : ∑ a : {i // i ≠ j}, ∑ b : {i // i ≠ j}, H j a.1 * C_inv a b * H b.1 j ≤
      (Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C := by
    by_cases hne : Nonempty {i // i ≠ j}
    · obtain ⟨k₀⟩ := hne
      have hBC : 0 ≤ B_C := (abs_nonneg (C_inv k₀ k₀)).trans (hC_bound k₀ k₀)
      calc ∑ a : {i // i ≠ j}, ∑ b : {i // i ≠ j}, H j a.1 * C_inv a b * H b.1 j
          ≤ ∑ a : {i // i ≠ j}, ∑ b : {i // i ≠ j}, B_H ^ 2 * B_C := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            calc |H j a.1| * |C_inv a b| * |H b.1 j|
                ≤ B_H * B_C * B_H :=
                  mul_le_mul (mul_le_mul (hH j a.1) (hC_bound a b) (abs_nonneg _) hBH)
                    (hH b.1 j) (abs_nonneg _) (mul_nonneg hBH hBC)
              _ = B_H ^ 2 * B_C := by ring
        _ = (Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    · rw [not_nonempty_iff] at hne
      simp
  rw [coordSchurScalar_add_diagonal]
  linarith

/-- Invertibility of `H + diagonal d` when the `j`-th diagonal shift `d j` is strictly positive
and dominates the bounded off-diagonal coupling and complementary inverse norm. -/
theorem isUnit_add_diagonal_of_diag_large {H : Matrix ι ι ℝ} {d : ι → ℝ} {j : ι} {B_H B_C : ℝ}
    (hH : ∀ a b, |H a b| ≤ B_H)
    (hC_unit : IsUnit ((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} ℝ))
    (hC_bound : ∀ a b,
      |((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd_pos : 0 < d j)
    (hd_dom : 2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H) ≤ d j) :
    IsUnit (H + diagonal d) := by
  have hs_ge : d j / 2 ≤ coordSchurScalar (H + diagonal d) j :=
    half_le_coordSchurScalar_add_diagonal hH hC_bound hd_dom
  have hs_ne : coordSchurScalar (H + diagonal d) j ≠ 0 :=
    ((half_pos hd_pos).trans_le hs_ge).ne'
  exact isUnit_of_coordSchurScalar_ne_zero hC_unit hs_ne

/-- Diagonal inverse entry bound `|(H + diagonal d)⁻¹ j j| ≤ 2 / d j`. -/
theorem inv_add_diagonal_diag_abs_le {H : Matrix ι ι ℝ} {d : ι → ℝ} {j : ι} {B_H B_C : ℝ}
    (hH : ∀ a b, |H a b| ≤ B_H)
    (hC_unit : IsUnit ((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} ℝ))
    (hC_bound : ∀ a b,
      |((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd_pos : 0 < d j)
    (hd_dom : 2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H) ≤ d j) :
    |(H + diagonal d)⁻¹ j j| ≤ 2 / d j := by
  have hs_ge : d j / 2 ≤ coordSchurScalar (H + diagonal d) j :=
    half_le_coordSchurScalar_add_diagonal hH hC_bound hd_dom
  have hs_pos : 0 < coordSchurScalar (H + diagonal d) j := (half_pos hd_pos).trans_le hs_ge
  rw [inv_apply_self_of_coordSchurScalar_ne_zero hC_unit hs_pos.ne',
    abs_of_pos (inv_pos.mpr hs_pos)]
  calc (coordSchurScalar (H + diagonal d) j)⁻¹
      ≤ (d j / 2)⁻¹ := inv_anti₀ (half_pos hd_pos) hs_ge
    _ = 2 / d j := by rw [inv_div]

/-- Off-diagonal inverse row entry bound
`|(H + diagonal d)⁻¹ j i| ≤ (2 / d j) * (card {k // k ≠ j} * B_H * B_C)` for `i ≠ j`. -/
theorem inv_add_diagonal_offDiag_abs_le {H : Matrix ι ι ℝ} {d : ι → ℝ} {j : ι} {B_H B_C : ℝ}
    (hH : ∀ a b, |H a b| ≤ B_H)
    (hC_unit : IsUnit ((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} ℝ))
    (hC_bound : ∀ a b,
      |((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd_pos : 0 < d j)
    (hd_dom : 2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H) ≤ d j)
    {i : ι} (hi : i ≠ j) :
    |(H + diagonal d)⁻¹ j i| ≤ (2 / d j) * ((Fintype.card {k // k ≠ j} : ℝ) * B_H * B_C) := by
  let C_inv := ((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
    Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹
  have hBH : 0 ≤ B_H := (abs_nonneg (H j j)).trans (hH j j)
  have hBC : 0 ≤ B_C := (abs_nonneg (C_inv ⟨i, hi⟩ ⟨i, hi⟩)).trans (hC_bound ⟨i, hi⟩ ⟨i, hi⟩)
  have hs_ge : d j / 2 ≤ coordSchurScalar (H + diagonal d) j :=
    half_le_coordSchurScalar_add_diagonal hH hC_bound hd_dom
  have hs_pos : 0 < coordSchurScalar (H + diagonal d) j := (half_pos hd_pos).trans_le hs_ge
  rw [inv_apply_ne_of_coordSchurScalar_ne_zero hC_unit hs_pos.ne' hi, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr hs_pos)]
  have hinv_le : (coordSchurScalar (H + diagonal d) j)⁻¹ ≤ 2 / d j :=
    (inv_anti₀ (half_pos hd_pos) hs_ge).trans_eq (inv_div (d j) 2)
  have hsum_le : |∑ a : {k // k ≠ j}, (H + diagonal d) j a.1 * C_inv a ⟨i, hi⟩| ≤
      (Fintype.card {k // k ≠ j} : ℝ) * B_H * B_C := by
    calc |∑ a : {k // k ≠ j}, (H + diagonal d) j a.1 * C_inv a ⟨i, hi⟩|
        ≤ ∑ a : {k // k ≠ j}, |(H + diagonal d) j a.1 * C_inv a ⟨i, hi⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : {k // k ≠ j}, |H j a.1| * |C_inv a ⟨i, hi⟩| := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.add_apply, diagonal_apply_ne d a.2.symm, add_zero, abs_mul]
      _ ≤ ∑ _a : {k // k ≠ j}, B_H * B_C := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact mul_le_mul (hH j a.1) (hC_bound a ⟨i, hi⟩) (abs_nonneg _) hBH
      _ = (Fintype.card {k // k ≠ j} : ℝ) * B_H * B_C := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul hinv_le hsum_le (abs_nonneg _) (div_nonneg zero_le_two hd_pos.le)

/-- Dominant-diagonal inverse-product row entry bound:
`|((H + diagonal d)⁻¹ * Q) j r| ≤ (2 / d j) * (1 + (card {k // k ≠ j}) ^ 2 * B_H * B_C) * B_Q`.
-/
theorem inv_add_diagonal_mul_abs_le {H : Matrix ι ι ℝ} {d : ι → ℝ} {Q : Matrix ι n ℝ}
    {j : ι} {B_H B_C B_Q : ℝ}
    (hH : ∀ a b, |H a b| ≤ B_H)
    (hQ : ∀ i r, |Q i r| ≤ B_Q)
    (hC_unit : IsUnit ((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
      Matrix {i // i ≠ j} {i // i ≠ j} ℝ))
    (hC_bound : ∀ a b,
      |((H + diagonal d).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd_pos : 0 < d j)
    (hd_dom : 2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H) ≤ d j)
    (r : n) :
    |((H + diagonal d)⁻¹ * Q) j r| ≤
      (2 / d j) * (1 + (Fintype.card {k // k ≠ j} : ℝ) ^ 2 * B_H * B_C) * B_Q := by
  have hBQ : 0 ≤ B_Q := (abs_nonneg (Q j r)).trans (hQ j r)
  have hd2_nonneg : 0 ≤ 2 / d j := div_nonneg zero_le_two hd_pos.le
  rw [Matrix.mul_apply, sum_coordSplit j]
  have hdiag_term : |(H + diagonal d)⁻¹ j j * Q j r| ≤ (2 / d j) * B_Q := by
    rw [abs_mul]
    exact mul_le_mul (inv_add_diagonal_diag_abs_le hH hC_unit hC_bound hd_pos hd_dom)
      (hQ j r) (abs_nonneg _) hd2_nonneg
  have hoff_term : |∑ k : {i // i ≠ j}, (H + diagonal d)⁻¹ j k.1 * Q k.1 r| ≤
      (2 / d j) * ((Fintype.card {k // k ≠ j} : ℝ) ^ 2 * B_H * B_C) * B_Q := by
    by_cases hne : Nonempty {k // k ≠ j}
    · obtain ⟨k₀⟩ := hne
      have hBH : 0 ≤ B_H := (abs_nonneg (H j j)).trans (hH j j)
      have hBC : 0 ≤ B_C := (abs_nonneg _).trans (hC_bound k₀ k₀)
      calc |∑ k : {i // i ≠ j}, (H + diagonal d)⁻¹ j k.1 * Q k.1 r|
          ≤ ∑ k : {i // i ≠ j}, |(H + diagonal d)⁻¹ j k.1 * Q k.1 r| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : {i // i ≠ j},
              (2 / d j) * ((Fintype.card {k // k ≠ j} : ℝ) * B_H * B_C) * B_Q := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul
              (inv_add_diagonal_offDiag_abs_le hH hC_unit hC_bound hd_pos hd_dom k.2)
              (hQ k.1 r) (abs_nonneg _) ?_
            exact mul_nonneg hd2_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBH) hBC)
        _ = (2 / d j) * ((Fintype.card {k // k ≠ j} : ℝ) ^ 2 * B_H * B_C) * B_Q := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    · rw [not_nonempty_iff] at hne
      simp
  calc |(H + diagonal d)⁻¹ j j * Q j r +
        ∑ k : {i // i ≠ j}, (H + diagonal d)⁻¹ j k.1 * Q k.1 r|
      ≤ |(H + diagonal d)⁻¹ j j * Q j r| +
          |∑ k : {i // i ≠ j}, (H + diagonal d)⁻¹ j k.1 * Q k.1 r| := abs_add_le _ _
    _ ≤ (2 / d j) * B_Q + (2 / d j) * ((Fintype.card {k // k ≠ j} : ℝ) ^ 2 * B_H * B_C) * B_Q :=
        add_le_add hdiag_term hoff_term
    _ = (2 / d j) * (1 + (Fintype.card {k // k ≠ j} : ℝ) ^ 2 * B_H * B_C) * B_Q := by ring

end DominantDiagonal

/-! ### 4. Filter / asymptotic feedback attenuation theorems -/

section AsymptoticAttenuation

variable {α ι n : Type*} [Fintype ι] [DecidableEq ι]

/-- Eventual invertibility of `H t + diagonal (d t)` along any filter `F` on which `H` and the
inverse of the complementary principal block away from `j` remain uniformly bounded while
`d t j → +∞`. -/
theorem eventually_isUnit_add_diagonal (F : Filter α) (H : α → Matrix ι ι ℝ) (d : α → ι → ℝ)
    (j : ι)
    (hH : ∃ B_H, ∀ᶠ t in F, ∀ a b, |H t a b| ≤ B_H)
    (hC_unit : ∀ᶠ t in F,
      IsUnit ((H t + diagonal (d t)).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ))
    (hC_bound : ∃ B_C, ∀ᶠ t in F, ∀ a b,
      |((H t + diagonal (d t)).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd : Tendsto (fun t ↦ d t j) F atTop) :
    ∀ᶠ t in F, IsUnit (H t + diagonal (d t)) := by
  obtain ⟨B_H, hH_ev⟩ := hH
  obtain ⟨B_C, hC_ev⟩ := hC_bound
  let thresh := max 1 (2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H))
  filter_upwards [hH_ev, hC_unit, hC_ev, hd.eventually_ge_atTop thresh]
    with t htH htCu htCb htd
  have hd_pos : 0 < d t j := zero_lt_one.trans_le ((le_max_left _ _).trans htd)
  have hd_dom : 2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H) ≤ d t j :=
    (le_max_right _ _).trans htd
  exact isUnit_add_diagonal_of_diag_large htH htCu htCb hd_pos hd_dom

/-- Entrywise `O((d · j)⁻¹)` attenuation of row `j` of `-((H t + diagonal (d t))⁻¹ * Q t)` along
any filter `F` where `H`, `Q`, and the complementary block inverse are eventually uniformly bounded
and `d t j → +∞`. -/
theorem isBigO_row_inv_add_diagonal_mul (F : Filter α) (H : α → Matrix ι ι ℝ) (d : α → ι → ℝ)
    (Q : α → Matrix ι n ℝ) (j : ι)
    (hH : ∃ B_H, ∀ᶠ t in F, ∀ a b, |H t a b| ≤ B_H)
    (hQ : ∃ B_Q, ∀ᶠ t in F, ∀ a b, |Q t a b| ≤ B_Q)
    (hC_unit : ∀ᶠ t in F,
      IsUnit ((H t + diagonal (d t)).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ))
    (hC_bound : ∃ B_C, ∀ᶠ t in F, ∀ a b,
      |((H t + diagonal (d t)).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd : Tendsto (fun t ↦ d t j) F atTop) :
    ∀ r : n, (fun t ↦ -(((H t + diagonal (d t))⁻¹ * Q t) j r)) =O[F] (fun t ↦ (d t j)⁻¹) := by
  intro r
  obtain ⟨B_H, hH_ev⟩ := hH
  obtain ⟨B_Q, hQ_ev⟩ := hQ
  obtain ⟨B_C, hC_ev⟩ := hC_bound
  let thresh := max 1 (2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H))
  refine Asymptotics.IsBigO.of_bound
    (2 * (1 + (Fintype.card {k // k ≠ j} : ℝ) ^ 2 * B_H * B_C) * B_Q) ?_
  filter_upwards [hH_ev, hQ_ev, hC_unit, hC_ev, hd.eventually_ge_atTop thresh]
    with t htH htQ htCu htCb htd
  have hd_pos : 0 < d t j := zero_lt_one.trans_le ((le_max_left _ _).trans htd)
  have hd_dom : 2 * ((Fintype.card {i // i ≠ j} : ℝ) ^ 2 * B_H ^ 2 * B_C + B_H) ≤ d t j :=
    (le_max_right _ _).trans htd
  have hbound := inv_add_diagonal_mul_abs_le htH htQ htCu htCb hd_pos hd_dom r
  rw [Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
  calc |((H t + diagonal (d t))⁻¹ * Q t) j r|
      ≤ (2 / d t j) * (1 + (Fintype.card {k // k ≠ j} : ℝ) ^ 2 * B_H * B_C) * B_Q := hbound
    _ = 2 * (1 + (Fintype.card {k // k ≠ j} : ℝ) ^ 2 * B_H * B_C) * B_Q * (d t j)⁻¹ := by
        rw [div_eq_mul_inv]
        ring

/-- Entrywise convergence to `0` of row `j` of `-((H t + diagonal (d t))⁻¹ * Q t)` as
`d t j → +∞`. -/
theorem tendsto_row_inv_add_diagonal_mul_zero (F : Filter α) (H : α → Matrix ι ι ℝ)
    (d : α → ι → ℝ) (Q : α → Matrix ι n ℝ) (j : ι)
    (hH : ∃ B_H, ∀ᶠ t in F, ∀ a b, |H t a b| ≤ B_H)
    (hQ : ∃ B_Q, ∀ᶠ t in F, ∀ a b, |Q t a b| ≤ B_Q)
    (hC_unit : ∀ᶠ t in F,
      IsUnit ((H t + diagonal (d t)).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ))
    (hC_bound : ∃ B_C, ∀ᶠ t in F, ∀ a b,
      |((H t + diagonal (d t)).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd : Tendsto (fun t ↦ d t j) F atTop) :
    ∀ r : n, Tendsto (fun t ↦ -(((H t + diagonal (d t))⁻¹ * Q t) j r)) F (𝓝 0) :=
  fun r ↦ (isBigO_row_inv_add_diagonal_mul F H d Q j hH hQ hC_unit hC_bound hd r).trans_tendsto
    (tendsto_inv_atTop_zero.comp hd)

/-- Vector-valued convergence to `0` of row `j` of `-((H t + diagonal (d t))⁻¹ * Q t)` as
`d t j → +∞`. -/
theorem tendsto_row_inv_add_diagonal_mul_vec_zero (F : Filter α) (H : α → Matrix ι ι ℝ)
    (d : α → ι → ℝ) (Q : α → Matrix ι n ℝ) (j : ι)
    (hH : ∃ B_H, ∀ᶠ t in F, ∀ a b, |H t a b| ≤ B_H)
    (hQ : ∃ B_Q, ∀ᶠ t in F, ∀ a b, |Q t a b| ≤ B_Q)
    (hC_unit : ∀ᶠ t in F,
      IsUnit ((H t + diagonal (d t)).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ))
    (hC_bound : ∃ B_C, ∀ᶠ t in F, ∀ a b,
      |((H t + diagonal (d t)).submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val :
        Matrix {i // i ≠ j} {i // i ≠ j} ℝ)⁻¹ a b| ≤ B_C)
    (hd : Tendsto (fun t ↦ d t j) F atTop) :
    Tendsto (fun t ↦ -((H t + diagonal (d t))⁻¹ * Q t) j) F (𝓝 0) :=
  tendsto_pi_nhds.mpr
    (tendsto_row_inv_add_diagonal_mul_zero F H d Q j hH hQ hC_unit hC_bound hd)

end AsymptoticAttenuation

/-! ### 5. Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Concrete `Fin 1` explicit inverse and asymptotic attenuation witness (where the complementary
block `{i : Fin 1 // i ≠ 0}` is empty). -/
private theorem witness_fin_one_attenuation :
    let H : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ of fun _ _ ↦ 2
    let d : ℝ → Fin 1 → ℝ := fun t _ ↦ t
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    (∀ t : ℝ, t ≠ -2 →
      IsUnit (H t + diagonal (d t)) ∧ (H t + diagonal (d t))⁻¹ 0 0 = (2 + t)⁻¹) ∧
    (∀ᶠ t in atTop, IsUnit (H t + diagonal (d t))) ∧
    Tendsto (fun t ↦ -((H t + diagonal (d t))⁻¹ * Q t) 0) atTop (𝓝 0) ∧
    ((fun t ↦ -(((H t + diagonal (d t))⁻¹ * Q t) 0 0)) =O[atTop] (fun t ↦ (d t 0)⁻¹)) := by
  intro H d Q
  have hC_unit : ∀ t : ℝ,
      IsUnit ((H t + diagonal (d t)).submatrix (Subtype.val : {i : Fin 1 // i ≠ 0} → Fin 1)
        Subtype.val : Matrix {i : Fin 1 // i ≠ 0} {i : Fin 1 // i ≠ 0} ℝ) := by
    intro t
    have hEmpty : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun x ↦ x.2 (Subsingleton.elim x.1 0)⟩
    have h1 :
        ((H t + diagonal (d t)).submatrix (Subtype.val : {i : Fin 1 // i ≠ 0} → Fin 1)
          Subtype.val : Matrix {i : Fin 1 // i ≠ 0} {i : Fin 1 // i ≠ 0} ℝ) = 1 := by
      ext a
      exact False.elim (hEmpty.false a)
    rw [h1]
    exact isUnit_one
  have hH : ∃ B_H, ∀ᶠ t : ℝ in atTop, ∀ a b, |H t a b| ≤ B_H :=
    ⟨2, Eventually.of_forall fun _ _ _ ↦ by norm_num [H]⟩
  have hQ : ∃ B_Q, ∀ᶠ t : ℝ in atTop, ∀ a b, |Q t a b| ≤ B_Q :=
    ⟨1, Eventually.of_forall fun _ a b ↦ by
      fin_cases a; fin_cases b; simp [Q]⟩
  have hCb : ∃ B_C, ∀ᶠ t : ℝ in atTop, ∀ a b,
      |((H t + diagonal (d t)).submatrix (Subtype.val : {i : Fin 1 // i ≠ 0} → Fin 1)
        Subtype.val : Matrix {i : Fin 1 // i ≠ 0} {i : Fin 1 // i ≠ 0} ℝ)⁻¹ a b| ≤ B_C :=
    ⟨0, Eventually.of_forall fun _ a _ ↦ False.elim (a.2 (Subsingleton.elim a.1 0))⟩
  have hd : Tendsto (fun t ↦ d t 0) atTop atTop := tendsto_id
  refine ⟨fun t ht ↦ ?_, eventually_isUnit_add_diagonal atTop H d 0 hH
      (Eventually.of_forall hC_unit) hCb hd,
    tendsto_row_inv_add_diagonal_mul_vec_zero atTop H d Q 0 hH hQ
      (Eventually.of_forall hC_unit) hCb hd,
    isBigO_row_inv_add_diagonal_mul atTop H d Q 0 hH hQ
      (Eventually.of_forall hC_unit) hCb hd 0⟩
  have hs : coordSchurScalar (H t + diagonal (d t)) 0 ≠ 0 := by
    rw [coordSchurScalar_of_subsingleton]
    simp only [Matrix.add_apply, of_apply, diagonal_apply_eq, H, d]
    intro h
    apply ht
    linarith
  refine ⟨isUnit_of_coordSchurScalar_ne_zero (hC_unit t) hs, ?_⟩
  rw [inv_apply_self_of_coordSchurScalar_ne_zero (hC_unit t) hs,
    coordSchurScalar_of_subsingleton]
  simp [H, d]

/-- Concrete `Fin 2` witness with nontrivial off-diagonal coupling `H = [[1, 2], [2, 3]]` and
`d t = [t, 0]`, verifying both the exact Schur inverse row formulas and asymptotic attenuation. -/
private theorem witness_fin_two_explicit_and_attenuation :
    let H : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ (i : ℝ) + (j : ℝ) + 1
    let d : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else 0
    (∀ t : ℝ, t ≠ 1 / 3 →
      IsUnit (H + diagonal (d t)) ∧
      (H + diagonal (d t))⁻¹ 0 0 = (t - 1 / 3)⁻¹ ∧
      (H + diagonal (d t))⁻¹ 0 1 = -(t - 1 / 3)⁻¹ * (2 / 3)) ∧
    (∀ᶠ t in atTop, IsUnit (H + diagonal (d t))) ∧
    Tendsto (fun t ↦ -((H + diagonal (d t))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0)
      atTop (𝓝 0) ∧
    (∀ r : Fin 2,
      (fun t ↦ -(((H + diagonal (d t))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 r)) =O[atTop]
        (fun t ↦ (d t 0)⁻¹)) := by
  intro H d
  let j₁ : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
  have hsub : ∀ x : {i : Fin 2 // i ≠ 0}, x = j₁ := fun ⟨⟨k, hk⟩, hne⟩ ↦
    Subtype.ext (by
      match k with
      | 0 => exact absurd rfl hne
      | 1 => rfl)
  let _ : Unique {i : Fin 2 // i ≠ 0} := ⟨⟨j₁⟩, hsub⟩
  have hC_eq : ∀ t : ℝ,
      (H + diagonal (d t)).submatrix (Subtype.val : {i : Fin 2 // i ≠ 0} → Fin 2) Subtype.val =
        diagonal fun _ ↦ (3 : ℝ) := by
    intro t
    ext a b
    rw [hsub a, hsub b]
    simp [H, d, j₁]
    norm_num
  have hC_unit : ∀ t : ℝ,
      IsUnit ((H + diagonal (d t)).submatrix (Subtype.val : {i : Fin 2 // i ≠ 0} → Fin 2)
        Subtype.val : Matrix {i : Fin 2 // i ≠ 0} {i : Fin 2 // i ≠ 0} ℝ) := by
    intro t
    rw [hC_eq t, isUnit_diagonal]
    exact ⟨⟨fun _ ↦ (3 : ℝ), fun _ ↦ (1 / 3 : ℝ),
      funext fun _ ↦ by norm_num, funext fun _ ↦ by norm_num⟩, rfl⟩
  have hC_inv : ∀ t : ℝ,
      ((H + diagonal (d t)).submatrix (Subtype.val : {i : Fin 2 // i ≠ 0} → Fin 2)
        Subtype.val : Matrix {i : Fin 2 // i ≠ 0} {i : Fin 2 // i ≠ 0} ℝ)⁻¹ j₁ j₁ = 1 / 3 := by
    intro t
    rw [hC_eq t, inv_subsingleton]
    simp [Ring.inverse_eq_inv']
  have hschur : ∀ t : ℝ, coordSchurScalar (H + diagonal (d t)) 0 = t - 1 / 3 := by
    intro t
    rw [coordSchurScalar_add_diagonal]
    simp only [Fintype.sum_unique, show (default : {i : Fin 2 // i ≠ 0}) = j₁ from hsub default]
    change H 0 0 + d t 0 - H 0 j₁.1 * _ * H j₁.1 0 = t - 1 / 3
    rw [hC_inv t]
    simp [H, d, j₁]
    ring
  have hH : ∃ B_H, ∀ᶠ (_t : ℝ) in atTop, ∀ a b : Fin 2, |H a b| ≤ B_H :=
    ⟨3, Eventually.of_forall fun _ a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [H] <;> norm_num⟩
  have hQ : ∃ B_Q, ∀ᶠ (_t : ℝ) in atTop, ∀ a b : Fin 2,
      |(1 : Matrix (Fin 2) (Fin 2) ℝ) a b| ≤ B_Q :=
    ⟨1, Eventually.of_forall fun _ a b ↦ by
      fin_cases a <;> fin_cases b <;> simp⟩
  have hCb : ∃ B_C, ∀ᶠ t : ℝ in atTop, ∀ a b,
      |((H + diagonal (d t)).submatrix (Subtype.val : {i : Fin 2 // i ≠ 0} → Fin 2)
        Subtype.val : Matrix {i : Fin 2 // i ≠ 0} {i : Fin 2 // i ≠ 0} ℝ)⁻¹ a b| ≤ B_C := by
    refine ⟨1 / 3, Eventually.of_forall fun t a b ↦ ?_⟩
    rw [hsub a, hsub b, hC_inv t]
    norm_num
  have hd : Tendsto (fun t ↦ d t 0) atTop atTop := by
    simp only [d, ↓reduceIte]
    exact tendsto_id
  refine ⟨fun t ht ↦ ?_,
    eventually_isUnit_add_diagonal atTop (fun _ ↦ H) d 0 hH (Eventually.of_forall hC_unit) hCb hd,
    tendsto_row_inv_add_diagonal_mul_vec_zero atTop (fun _ ↦ H) d (fun _ ↦ 1) 0
      hH hQ (Eventually.of_forall hC_unit) hCb hd,
    isBigO_row_inv_add_diagonal_mul atTop (fun _ ↦ H) d (fun _ ↦ 1) 0
      hH hQ (Eventually.of_forall hC_unit) hCb hd⟩
  have hs : coordSchurScalar (H + diagonal (d t)) 0 ≠ 0 := by
    rw [hschur t]
    exact sub_ne_zero.mpr ht
  refine ⟨isUnit_of_coordSchurScalar_ne_zero (hC_unit t) hs, ?_, ?_⟩
  · rw [inv_apply_self_of_coordSchurScalar_ne_zero (hC_unit t) hs, hschur t]
  · rw [inv_apply_ne_of_coordSchurScalar_ne_zero (hC_unit t) hs (by decide : (1 : Fin 2) ≠ 0),
      hschur t]
    simp only [Fintype.sum_unique, show (default : {k : Fin 2 // k ≠ 0}) = j₁ from hsub default]
    change -(t - 1 / 3)⁻¹ * ((H + diagonal (d t)) 0 j₁.1 * _) = -(t - 1 / 3)⁻¹ * (2 / 3)
    have hinv_entry :
        ((H + diagonal (d t)).submatrix (Subtype.val : {k : Fin 2 // k ≠ 0} → Fin 2)
          Subtype.val : Matrix {k : Fin 2 // k ≠ 0} {k : Fin 2 // k ≠ 0} ℝ)⁻¹
          j₁ ⟨1, by decide⟩ = 1 / 3 := hC_inv t
    rw [hinv_entry]
    simp [H, d, j₁]
    norm_num

private lemma fin_two_inv_explicit (a b c e : ℝ) (hdet : a * e - b * c ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else e)
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      (a * e - b * c)⁻¹ •
        of fun i j ↦ if i = 0 then (if j = 0 then e else -b) else (if j = 0 then -c else a)
    M * N = 1 ∧ M⁻¹ = N := by
  intro M N
  have hmul : M * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        of_apply, Fin.isValue, Matrix.one_apply] <;>
      norm_num
    · calc a * ((a * e - b * c)⁻¹ * e) + -(b * ((a * e - b * c)⁻¹ * c))
          = (a * e - b * c) * (a * e - b * c)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hdet
    · ring
    · ring
    · calc -(c * ((a * e - b * c)⁻¹ * b)) + e * ((a * e - b * c)⁻¹ * a)
          = (a * e - b * c) * (a * e - b * c)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hdet
  exact ⟨hmul, inv_eq_right_inv hmul⟩

/-- Sharpness counterexample (singular complementary block): for `H = [[1, 1], [1, 0]]` and
`d t = [t, 0]`, `H + diagonal (d t)` is invertible for all `t`, yet `((H + diagonal (d t))⁻¹) 0 1`
remains identically `1`, so row `0` fails to converge to `0` and fails to be `O(t⁻¹)`. -/
theorem counterexample_singular_complement_not_tendsto :
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      of fun i j ↦ if i = 0 then 1 else (if j = 0 then 1 else 0)
    let d : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else 0
    (∀ t : ℝ, IsUnit (H + diagonal (d t)) ∧ (H + diagonal (d t))⁻¹ 0 1 = 1) ∧
    ¬ Tendsto (fun t ↦ -(((H + diagonal (d t))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1))
      atTop (𝓝 0) ∧
    ¬ ((fun t ↦ -(((H + diagonal (d t))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1)) =O[atTop]
        (fun t ↦ (d t 0)⁻¹)) := by
  intro H d
  have hinv : ∀ t : ℝ, IsUnit (H + diagonal (d t)) ∧ (H + diagonal (d t))⁻¹ 0 1 = 1 := by
    intro t
    have hM : H + diagonal (d t) =
        of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 1 + t else 1) else (if j = 0 then 1 else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, d]
    have hdet : (1 + t) * 0 - 1 * 1 ≠ 0 := by norm_num
    obtain ⟨hmul, heq⟩ := fin_two_inv_explicit (1 + t) 1 1 0 hdet
    rw [hM]
    refine ⟨isUnit_iff_exists_inv.mpr ⟨_, hmul⟩, ?_⟩
    rw [heq]
    simp
  have hconst : (fun t ↦ -(((H + diagonal (d t))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1)) =
      fun _ ↦ (-1 : ℝ) := by
    ext t
    simp [(hinv t).2]
  refine ⟨hinv, ?_, ?_⟩
  · rw [hconst]
    intro hlim
    have hne : (-1 : ℝ) ≠ 0 := by norm_num
    exact hne (tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : ℝ))) hlim)
  · rw [hconst]
    intro hO
    have ht : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) atTop (𝓝 0) :=
      hO.trans_tendsto (by simpa [d] using tendsto_inv_atTop_zero)
    have hne : (-1 : ℝ) ≠ 0 := by norm_num
    exact hne (tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : ℝ))) ht)

/-- Sharpness counterexample (non-uniformly nonsingular complement breaking invertibility):
for `H t = [[0, 1], [1, t⁻¹]]` and `d t = [t, 0]`, `H t` is uniformly bounded, the complementary
block `C t = [[t⁻¹]]` is invertible for all `t ≥ 1`, and `d t 0 → +∞`, yet `C(t)⁻¹ = [[t]]` is
unbounded and `H t + diagonal (d t)` is singular for every `t ≥ 1`. -/
theorem counterexample_unbounded_inv_complement_singular :
    let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else t⁻¹)
    let d : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else 0
    (∀ᶠ t in atTop, ∀ a b : Fin 2, |H t a b| ≤ 1) ∧
    (∀ᶠ t in atTop,
      IsUnit ((H t + diagonal (d t)).submatrix (Subtype.val : {i : Fin 2 // i ≠ 0} → Fin 2)
        Subtype.val : Matrix {i : Fin 2 // i ≠ 0} {i : Fin 2 // i ≠ 0} ℝ)) ∧
    Tendsto (fun t ↦ d t 0) atTop atTop ∧
    ¬ ∀ᶠ t in atTop, IsUnit (H t + diagonal (d t)) := by
  intro H d
  let j₁ : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
  have hsub : ∀ x : {i : Fin 2 // i ≠ 0}, x = j₁ := fun ⟨⟨k, hk⟩, hne⟩ ↦
    Subtype.ext (by
      match k with
      | 0 => exact absurd rfl hne
      | 1 => rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht a b
    fin_cases a <;> fin_cases b <;> dsimp [H] <;> norm_num
    rw [abs_of_nonneg (zero_le_one.trans ht)]
    exact inv_le_one_of_one_le₀ ht
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hC_eq :
        (H t + diagonal (d t)).submatrix (Subtype.val : {i : Fin 2 // i ≠ 0} → Fin 2)
          Subtype.val = diagonal fun _ ↦ t⁻¹ := by
      ext a b
      rw [hsub a, hsub b]
      simp [H, d, j₁]
    rw [hC_eq, isUnit_diagonal]
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
    exact ⟨⟨fun _ ↦ t⁻¹, fun _ ↦ t,
      funext fun _ ↦ inv_mul_cancel₀ ht0, funext fun _ ↦ mul_inv_cancel₀ ht0⟩, rfl⟩
  · simp only [d, ↓reduceIte]
    exact tendsto_id
  · intro h_ev
    obtain ⟨t, ht1, ht_unit⟩ := ((eventually_ge_atTop (1 : ℝ)).and h_ev).exists
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht1).ne'
    have hdet : (H t + diagonal (d t)).det = 0 := by
      rw [Matrix.det_fin_two]
      simp [H, d, mul_inv_cancel₀ ht0]
    exact (isUnit_iff_isUnit_det _).mp ht_unit |>.ne_zero hdet

/-- Sharpness counterexample (non-uniformly nonsingular complement breaking attenuation while
preserving invertibility): for `H t = [[0, 1], [1, 2 * t⁻¹]]` and `d t = [t, 0]`, `H t` is
uniformly bounded, `C t = [[2 * t⁻¹]]` and `H t + diagonal (d t)` are invertible for all `t ≥ 1`,
and `d t 0 → +∞`, yet `C(t)⁻¹ = [[t / 2]]` is unbounded and `((H t + diagonal (d t))⁻¹) 0 1 = -1`
for all `t ≥ 1`, failing both `Tendsto ... (𝓝 0)` and `=O[atTop] (d · 0)⁻¹`. -/
theorem counterexample_unbounded_inv_complement_not_tendsto :
    let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 2 * t⁻¹)
    let d : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else 0
    (∀ᶠ t in atTop, ∀ a b : Fin 2, |H t a b| ≤ 2) ∧
    (∀ᶠ t in atTop,
      IsUnit ((H t + diagonal (d t)).submatrix (Subtype.val : {i : Fin 2 // i ≠ 0} → Fin 2)
        Subtype.val : Matrix {i : Fin 2 // i ≠ 0} {i : Fin 2 // i ≠ 0} ℝ)) ∧
    Tendsto (fun t ↦ d t 0) atTop atTop ∧
    (∀ᶠ t in atTop,
      IsUnit (H t + diagonal (d t)) ∧ (H t + diagonal (d t))⁻¹ 0 1 = -1) ∧
    ¬ Tendsto (fun t ↦ -(((H t + diagonal (d t))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1))
      atTop (𝓝 0) ∧
    ¬ ((fun t ↦ -(((H t + diagonal (d t))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1)) =O[atTop]
        (fun t ↦ (d t 0)⁻¹)) := by
  intro H d
  let j₁ : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
  have hsub : ∀ x : {i : Fin 2 // i ≠ 0}, x = j₁ := fun ⟨⟨k, hk⟩, hne⟩ ↦
    Subtype.ext (by
      match k with
      | 0 => exact absurd rfl hne
      | 1 => rfl)
  have hinv_ev : ∀ᶠ t in atTop,
      IsUnit (H t + diagonal (d t)) ∧ (H t + diagonal (d t))⁻¹ 0 1 = -1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht1).ne'
    have hM : H t + diagonal (d t) =
        of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then t else 1) else (if j = 0 then 1 else 2 * t⁻¹) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, d]
    have hdet : t * (2 * t⁻¹) - 1 * 1 ≠ 0 := by
      rw [mul_left_comm, mul_inv_cancel₀ ht0]
      norm_num
    obtain ⟨hmul, heq⟩ := fin_two_inv_explicit t 1 1 (2 * t⁻¹) hdet
    rw [hM]
    refine ⟨isUnit_iff_exists_inv.mpr ⟨_, hmul⟩, ?_⟩
    rw [heq]
    simp only [Matrix.smul_apply, of_apply, smul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ ht0]
    norm_num
  have hev1 :
      (fun t ↦ -(((H t + diagonal (d t))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1)) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [hinv_ev] with t ht
    simp [ht.2]
  refine ⟨?_, ?_, ?_, hinv_ev, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht a b
    fin_cases a <;> fin_cases b <;> dsimp [H] <;> norm_num
    rw [abs_of_nonneg (zero_le_one.trans ht)]
    exact inv_le_one_of_one_le₀ ht
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hC_eq :
        (H t + diagonal (d t)).submatrix (Subtype.val : {i : Fin 2 // i ≠ 0} → Fin 2)
          Subtype.val = diagonal fun _ ↦ 2 * t⁻¹ := by
      ext a b
      rw [hsub a, hsub b]
      simp [H, d, j₁]
    rw [hC_eq, isUnit_diagonal]
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
    refine ⟨⟨fun _ ↦ 2 * t⁻¹, fun _ ↦ t / 2, funext fun _ ↦ ?_, funext fun _ ↦ ?_⟩, rfl⟩
    · calc (2 * t⁻¹) * (t / 2) = (t⁻¹ * t) * (2 / 2) := by ring
        _ = 1 := by simp [ht0]
    · calc (t / 2) * (2 * t⁻¹) = (t * t⁻¹) * (2 / 2) := by ring
        _ = 1 := by simp [ht0]
  · simp only [d, ↓reduceIte]
    exact tendsto_id
  · intro hlim
    have hlim' : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := hlim.congr' hev1
    have hne : (1 : ℝ) ≠ 0 := by norm_num
    exact hne (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim')
  · intro hO
    have ht : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      (hO.congr' hev1 EventuallyEq.rfl).trans_tendsto (by simpa [d] using tendsto_inv_atTop_zero)
    have hne : (1 : ℝ) ≠ 0 := by norm_num
    exact hne (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) ht)

end Witnesses

end PaperLib.Matrix
