/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Real.Sqrt

/-!
# Infinite-Matrix Weighted Schur Test on `ℓ²`

Given index types `ι` and `κ` in arbitrary universes and an `RCLike` scalar field `𝕜`, this module
develops the weighted Schur test (J. Schur, *J. Reine Angew. Math.* **140** (1911), 1–28) for
possibly infinite matrices `A : Matrix ι κ 𝕜` acting on `lp (fun _ : κ ↦ 𝕜) 2`. Whenever the entry
moduli `‖A i j‖` are dominated by a nonnegative kernel `B : Matrix ι κ ℝ` admitting strictly
positive weights `u : κ → ℝ` and `v : ι → ℝ` with row bounds `∑' j, B i j * u j ≤ C₁ * v i` and
column bounds `∑' i, B i j * v i ≤ C₂ * u j`, every row series `∑' j, A i j * x j` converges
absolutely, the resulting profile lies in `ℓ²(ι, 𝕜)`, and the induced continuous linear operator
`Matrix.schurL2Op` has operator norm at most `Real.sqrt (C₁ * C₂)` and is dominated in operator
norm by the nonnegative majorant operator `Matrix.schurL2OpNonneg`.

## Main declarations

- **Weighted Schur test predicate and closure properties**: `Matrix.IsSchurTestBound`,
  `Matrix.isSchurTestBound_def`, `Matrix.isSchurTestBound_iff`,
  `Matrix.IsSchurTestBound.transpose`, `Matrix.IsSchurTestBound.mono_constants`,
  `Matrix.IsSchurTestBound.smul_nonneg`, `Matrix.IsSchurTestBound.of_nonneg_le`.
- **Finite-subset Cauchy–Schwarz estimate, row summability, and `ℓ²` membership**:
  `Matrix.sum_sq_sum_norm_mul_le_of_isSchurTestBound`,
  `Matrix.sum_norm_mul_le_of_isSchurTestBound`,
  `Matrix.summable_norm_mul_of_isSchurTestBound`, `Matrix.summable_mul_of_isSchurTestBound`,
  `Matrix.tsum_norm_mul_le_of_isSchurTestBound`, `Matrix.memℓp_tsum_mul_of_isSchurTestBound`.
- **Bundled `ℓ²` operator, nonnegative majorant domination, and sign symmetry**:
  `Matrix.schurL2Op`, `Matrix.schurL2Op_def`, `Matrix.schurL2Op_apply`,
  `Matrix.norm_schurL2Op_apply_le`, `Matrix.norm_schurL2Op_le`, `Matrix.schurL2OpNonneg`,
  `Matrix.schurL2OpNonneg_apply`, `Matrix.norm_schurL2OpNonneg_le`,
  `Matrix.norm_schurL2Op_le_norm_schurL2OpNonneg`, `Matrix.norm_schurL2Op_le_norm_modulus`,
  `Matrix.norm_schurL2Op_neg_eq`, `Matrix.norm_schurL2Op_eq_norm_modulus_of_eq_neg`,
  `Matrix.norm_schurL2Op_ofReal_nonpos_eq_abs`, `Matrix.norm_schurL2Op_real_nonpos_eq_abs`.
- **Infinite-dimensional sharpness and non-existence witnesses on `ℕ`**:
  `Matrix.schurTestDiagonal`, `Matrix.isSchurTestBound_schurTestDiagonal`,
  `Matrix.schurTestDiagonal_norm_eq`, `Matrix.not_exists_schurTestBound_const_one`,
  `Matrix.exists_lp_two_not_memℓp_tsum_const_one`.
-/

public section

open Filter
open scoped ENNReal Matrix Topology

universe u v w

namespace Matrix

/-! ### 1. Weighted Schur test predicate and closure properties -/

section Predicate

variable {ι : Type u} {κ : Type v}

/-- Weighted Schur test hypothesis for a nonnegative real matrix `B : Matrix ι κ ℝ` with strictly
positive column and row weights `u : κ → ℝ` and `v : ι → ℝ` and nonnegative constants `C₁, C₂ : ℝ`
controlling the weighted row sums `∑' j, B i j * u j ≤ C₁ * v i` and column sums
`∑' i, B i j * v i ≤ C₂ * u j`. -/
def IsSchurTestBound (B : Matrix ι κ ℝ) (u : κ → ℝ) (v : ι → ℝ) (C₁ C₂ : ℝ) : Prop :=
  (∀ i j, 0 ≤ B i j) ∧ (∀ j, 0 < u j) ∧ (∀ i, 0 < v i) ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    (∀ i, Summable fun j ↦ B i j * u j) ∧ (∀ i, (∑' j, B i j * u j) ≤ C₁ * v i) ∧
    (∀ j, Summable fun i ↦ B i j * v i) ∧ (∀ j, (∑' i, B i j * v i) ≤ C₂ * u j)

/-- Definitional unfolding of `Matrix.IsSchurTestBound`. -/
theorem isSchurTestBound_def (B : Matrix ι κ ℝ) (u : κ → ℝ) (v : ι → ℝ) (C₁ C₂ : ℝ) :
    IsSchurTestBound B u v C₁ C₂ =
      ((∀ i j, 0 ≤ B i j) ∧ (∀ j, 0 < u j) ∧ (∀ i, 0 < v i) ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ i, Summable fun j ↦ B i j * u j) ∧ (∀ i, (∑' j, B i j * u j) ≤ C₁ * v i) ∧
        (∀ j, Summable fun i ↦ B i j * v i) ∧ (∀ j, (∑' i, B i j * v i) ≤ C₂ * u j)) := by
  rfl

/-- Characterization of `Matrix.IsSchurTestBound` as a conjunction of its entrywise, weight,
summability, and weighted row/column sum bounds. -/
theorem isSchurTestBound_iff {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ} :
    IsSchurTestBound B u v C₁ C₂ ↔
      (∀ i j, 0 ≤ B i j) ∧ (∀ j, 0 < u j) ∧ (∀ i, 0 < v i) ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ i, Summable fun j ↦ B i j * u j) ∧ (∀ i, (∑' j, B i j * u j) ≤ C₁ * v i) ∧
        (∀ j, Summable fun i ↦ B i j * v i) ∧ (∀ j, (∑' i, B i j * v i) ≤ C₂ * u j) := by
  rfl

/-- Every entry of a matrix satisfying `IsSchurTestBound` is nonnegative. -/
theorem IsSchurTestBound.entry_nonneg {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (i : ι) (j : κ) : 0 ≤ B i j :=
  hB.1 i j

/-- Every column weight `u j` in `IsSchurTestBound` is strictly positive. -/
theorem IsSchurTestBound.u_pos {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (j : κ) : 0 < u j :=
  hB.2.1 j

/-- Every row weight `v i` in `IsSchurTestBound` is strictly positive. -/
theorem IsSchurTestBound.v_pos {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (i : ι) : 0 < v i :=
  hB.2.2.1 i

/-- The row constant `C₁` in `IsSchurTestBound` is nonnegative. -/
theorem IsSchurTestBound.left_nonneg {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) : 0 ≤ C₁ :=
  hB.2.2.2.1

/-- The column constant `C₂` in `IsSchurTestBound` is nonnegative. -/
theorem IsSchurTestBound.right_nonneg {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) : 0 ≤ C₂ :=
  hB.2.2.2.2.1

/-- Weighted row summability `Summable (fun j ↦ B i j * u j)` under `IsSchurTestBound`. -/
theorem IsSchurTestBound.summable_row {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (i : ι) : Summable fun j ↦ B i j * u j :=
  hB.2.2.2.2.2.1 i

/-- Weighted row sum bound `(∑' j, B i j * u j) ≤ C₁ * v i` under `IsSchurTestBound`. -/
theorem IsSchurTestBound.tsum_row_le {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (i : ι) : (∑' j, B i j * u j) ≤ C₁ * v i :=
  hB.2.2.2.2.2.2.1 i

/-- Weighted column summability `Summable (fun i ↦ B i j * v i)` under `IsSchurTestBound`. -/
theorem IsSchurTestBound.summable_col {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (j : κ) : Summable fun i ↦ B i j * v i :=
  hB.2.2.2.2.2.2.2.1 j

/-- Weighted column sum bound `(∑' i, B i j * v i) ≤ C₂ * u j` under `IsSchurTestBound`. -/
theorem IsSchurTestBound.tsum_col_le {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (j : κ) : (∑' i, B i j * v i) ≤ C₂ * u j :=
  hB.2.2.2.2.2.2.2.2 j

/-- Transposing `B` swaps the weights `(u, v)` and the row/column constants `(C₁, C₂)` in
`IsSchurTestBound`. -/
theorem IsSchurTestBound.transpose {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) :
    IsSchurTestBound Bᵀ v u C₂ C₁ :=
  ⟨fun j i ↦ hB.entry_nonneg i j, hB.v_pos, hB.u_pos, hB.right_nonneg, hB.left_nonneg,
    hB.summable_col, hB.tsum_col_le, hB.summable_row, hB.tsum_row_le⟩

/-- Monotonicity of `IsSchurTestBound` in the upper-bound constants `C₁ ≤ C₁'` and `C₂ ≤ C₂'`. -/
theorem IsSchurTestBound.mono_constants {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ}
    {C₁ C₂ C₁' C₂' : ℝ} (hB : IsSchurTestBound B u v C₁ C₂) (hC₁ : C₁ ≤ C₁') (hC₂ : C₂ ≤ C₂') :
    IsSchurTestBound B u v C₁' C₂' :=
  ⟨hB.entry_nonneg, hB.u_pos, hB.v_pos, hB.left_nonneg.trans hC₁, hB.right_nonneg.trans hC₂,
    hB.summable_row,
    fun i ↦ (hB.tsum_row_le i).trans (mul_le_mul_of_nonneg_right hC₁ (hB.v_pos i).le),
    hB.summable_col,
    fun j ↦ (hB.tsum_col_le j).trans (mul_le_mul_of_nonneg_right hC₂ (hB.u_pos j).le)⟩

/-- Scaling a Schur-test matrix `B` by `0 ≤ c` scales both constants `(C₁, C₂)` by `c`. -/
theorem IsSchurTestBound.smul_nonneg {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ c : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hc : 0 ≤ c) :
    IsSchurTestBound (c • B) u v (c * C₁) (c * C₂) := by
  refine ⟨fun i j ↦ mul_nonneg hc (hB.entry_nonneg i j), hB.u_pos, hB.v_pos,
    mul_nonneg hc hB.left_nonneg, mul_nonneg hc hB.right_nonneg,
    fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa [mul_assoc] using (hB.summable_row i).mul_left c
  · calc
      (∑' j, (c • B) i j * u j) = ∑' j, c * (B i j * u j) := by simp [mul_assoc]
      _ = c * ∑' j, B i j * u j := tsum_mul_left
      _ ≤ c * (C₁ * v i) := mul_le_mul_of_nonneg_left (hB.tsum_row_le i) hc
      _ = c * C₁ * v i := (mul_assoc c C₁ (v i)).symm
  · simpa [mul_assoc] using (hB.summable_col j).mul_left c
  · calc
      (∑' i, (c • B) i j * v i) = ∑' i, c * (B i j * v i) := by simp [mul_assoc]
      _ = c * ∑' i, B i j * v i := tsum_mul_left
      _ ≤ c * (C₂ * u j) := mul_le_mul_of_nonneg_left (hB.tsum_col_le j) hc
      _ = c * C₂ * u j := (mul_assoc c C₂ (u j)).symm

/-- Entrywise domination `0 ≤ B' i j ≤ B i j` preserves `IsSchurTestBound` with the same weights
and constants. -/
theorem IsSchurTestBound.of_nonneg_le {B B' : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (h0 : ∀ i j, 0 ≤ B' i j) (hle : ∀ i j, B' i j ≤ B i j) :
    IsSchurTestBound B' u v C₁ C₂ := by
  have hrow_sum : ∀ i, Summable fun j ↦ B' i j * u j := fun i ↦
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (h0 i j) (hB.u_pos j).le)
      (fun j ↦ mul_le_mul_of_nonneg_right (hle i j) (hB.u_pos j).le) (hB.summable_row i)
  have hcol_sum : ∀ j, Summable fun i ↦ B' i j * v i := fun j ↦
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h0 i j) (hB.v_pos i).le)
      (fun i ↦ mul_le_mul_of_nonneg_right (hle i j) (hB.v_pos i).le) (hB.summable_col j)
  refine ⟨h0, hB.u_pos, hB.v_pos, hB.left_nonneg, hB.right_nonneg, hrow_sum, fun i ↦ ?_,
    hcol_sum, fun j ↦ ?_⟩
  · exact ((hrow_sum i).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_right (hle i j) (hB.u_pos j).le)
      (hB.summable_row i)).trans (hB.tsum_row_le i)
  · exact ((hcol_sum j).tsum_le_tsum
      (fun i ↦ mul_le_mul_of_nonneg_right (hle i j) (hB.v_pos i).le)
      (hB.summable_col j)).trans (hB.tsum_col_le j)

end Predicate

/-! ### 2. Finite-subset Cauchy–Schwarz estimate, row summability, and `ℓ²` membership -/

section Estimates

variable {ι : Type u} {κ : Type v} {𝕜 : Type w} [RCLike 𝕜]

/-- Finite-subset weighted Cauchy–Schwarz estimate for Schur's test: for any finite subsets
`t : Finset ι` and `s : Finset κ`,
`∑ i ∈ t, (∑ j ∈ s, ‖A i j * x j‖) ^ 2 ≤ C₁ * C₂ * ‖x‖ ^ 2`. -/
theorem sum_sq_sum_norm_mul_le_of_isSchurTestBound
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) (t : Finset ι) (s : Finset κ) :
    ∑ i ∈ t, (∑ j ∈ s, ‖A i j * x j‖) ^ 2 ≤ C₁ * C₂ * ‖x‖ ^ 2 := by
  have hrow_sq : ∀ i : ι, (∑ j ∈ s, ‖A i j * x j‖) ^ 2 ≤
      ∑ j ∈ s, C₁ * (B i j * v i) * (‖x j‖ ^ 2 / u j) := by
    intro i
    let f : κ → ℝ := fun j ↦ Real.sqrt (B i j * u j)
    let g : κ → ℝ := fun j ↦ Real.sqrt (B i j / u j) * ‖x j‖
    have hsplit : ∀ j : κ, B i j * ‖x j‖ = f j * g j := by
      intro j
      have hu0 : u j ≠ 0 := (hB.u_pos j).ne'
      have hprod : (B i j * u j) * (B i j / u j) = B i j ^ 2 := by
        field_simp [hu0]
      calc
        B i j * ‖x j‖ = Real.sqrt (B i j ^ 2) * ‖x j‖ := by
          rw [Real.sqrt_sq (hB.entry_nonneg i j)]
        _ = Real.sqrt ((B i j * u j) * (B i j / u j)) * ‖x j‖ := by rw [hprod]
        _ = (Real.sqrt (B i j * u j) * Real.sqrt (B i j / u j)) * ‖x j‖ := by
          rw [Real.sqrt_mul (mul_nonneg (hB.entry_nonneg i j) (hB.u_pos j).le)]
        _ = f j * g j := mul_assoc _ _ _
    have hcs : ∑ j ∈ s, ‖A i j * x j‖ ≤
        Real.sqrt (∑ j ∈ s, f j ^ 2) * Real.sqrt (∑ j ∈ s, g j ^ 2) := by
      calc
        ∑ j ∈ s, ‖A i j * x j‖ = ∑ j ∈ s, ‖A i j‖ * ‖x j‖ := by simp [norm_mul]
        _ ≤ ∑ j ∈ s, B i j * ‖x j‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (norm_nonneg _)
        _ = ∑ j ∈ s, f j * g j := Finset.sum_congr rfl fun j _ ↦ hsplit j
        _ ≤ Real.sqrt (∑ j ∈ s, f j ^ 2) * Real.sqrt (∑ j ∈ s, g j ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s f g
    have hf_sq : ∑ j ∈ s, f j ^ 2 = ∑ j ∈ s, B i j * u j :=
      Finset.sum_congr rfl fun j _ ↦
        Real.sq_sqrt (mul_nonneg (hB.entry_nonneg i j) (hB.u_pos j).le)
    have hg_sq : ∑ j ∈ s, g j ^ 2 = ∑ j ∈ s, (B i j / u j) * ‖x j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [g]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (hB.entry_nonneg i j) (hB.u_pos j).le)]
    have hsum_f_le : ∑ j ∈ s, B i j * u j ≤ C₁ * v i :=
      ((hB.summable_row i).sum_le_tsum s
        (fun j _ ↦ mul_nonneg (hB.entry_nonneg i j) (hB.u_pos j).le)).trans (hB.tsum_row_le i)
    calc
      (∑ j ∈ s, ‖A i j * x j‖) ^ 2
        ≤ (Real.sqrt (∑ j ∈ s, f j ^ 2) * Real.sqrt (∑ j ∈ s, g j ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hcs 2
      _ = (∑ j ∈ s, f j ^ 2) * (∑ j ∈ s, g j ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      _ = (∑ j ∈ s, B i j * u j) * (∑ j ∈ s, (B i j / u j) * ‖x j‖ ^ 2) := by
          rw [hf_sq, hg_sq]
      _ ≤ (C₁ * v i) * (∑ j ∈ s, (B i j / u j) * ‖x j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_f_le
            (Finset.sum_nonneg fun j _ ↦
              mul_nonneg (div_nonneg (hB.entry_nonneg i j) (hB.u_pos j).le) (sq_nonneg _))
      _ = ∑ j ∈ s, C₁ * (B i j * v i) * (‖x j‖ ^ 2 / u j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  calc
    ∑ i ∈ t, (∑ j ∈ s, ‖A i j * x j‖) ^ 2
      ≤ ∑ i ∈ t, ∑ j ∈ s, C₁ * (B i j * v i) * (‖x j‖ ^ 2 / u j) :=
        Finset.sum_le_sum fun i _ ↦ hrow_sq i
    _ = ∑ j ∈ s, C₁ * (∑ i ∈ t, B i j * v i) * (‖x j‖ ^ 2 / u j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ j ∈ s, C₁ * (C₂ * u j) * (‖x j‖ ^ 2 / u j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcol_le : ∑ i ∈ t, B i j * v i ≤ C₂ * u j :=
          ((hB.summable_col j).sum_le_tsum t
            (fun i _ ↦ mul_nonneg (hB.entry_nonneg i j) (hB.v_pos i).le)).trans
            (hB.tsum_col_le j)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcol_le hB.left_nonneg)
          (div_nonneg (sq_nonneg _) (hB.u_pos j).le)
    _ = C₁ * C₂ * ∑ j ∈ s, ‖x j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hu0 : u j ≠ 0 := (hB.u_pos j).ne'
        field_simp [hu0]
    _ ≤ C₁ * C₂ * ‖x‖ ^ 2 := by
        have hsum_x : ∑ j ∈ s, ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by simp) x s
        exact mul_le_mul_of_nonneg_left hsum_x (mul_nonneg hB.left_nonneg hB.right_nonneg)

/-- Uniform finite-subset `ℓ¹` bound on each row product `j ↦ ‖A i j * x j‖` under
`IsSchurTestBound`. -/
theorem sum_norm_mul_le_of_isSchurTestBound
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) (i : ι) (s : Finset κ) :
    ∑ j ∈ s, ‖A i j * x j‖ ≤ Real.sqrt (C₁ * C₂) * ‖x‖ := by
  have hsq : (∑ j ∈ s, ‖A i j * x j‖) ^ 2 ≤ (Real.sqrt (C₁ * C₂) * ‖x‖) ^ 2 := by
    calc
      (∑ j ∈ s, ‖A i j * x j‖) ^ 2
        = ∑ i' ∈ ({i} : Finset ι), (∑ j ∈ s, ‖A i' j * x j‖) ^ 2 := by simp
      _ ≤ C₁ * C₂ * ‖x‖ ^ 2 := sum_sq_sum_norm_mul_le_of_isSchurTestBound A hB hAB x {i} s
      _ = (Real.sqrt (C₁ * C₂) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hB.left_nonneg hB.right_nonneg)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))

/-- Absolute summability of every row series `fun j ↦ ‖A i j * x j‖` for `x ∈ ℓ²(κ, 𝕜)` under
`IsSchurTestBound`. -/
theorem summable_norm_mul_of_isSchurTestBound
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) (i : ι) :
    Summable fun j ↦ ‖A i j * x j‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_norm_mul_le_of_isSchurTestBound A hB hAB x i)

/-- Summability of every row series `fun j ↦ A i j * x j` for `x ∈ ℓ²(κ, 𝕜)` under
`IsSchurTestBound`. -/
theorem summable_mul_of_isSchurTestBound
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) (i : ι) :
    Summable fun j ↦ A i j * x j :=
  Summable.of_norm (summable_norm_mul_of_isSchurTestBound A hB hAB x i)

/-- Pointwise row `ℓ¹` bound `∑' j, ‖A i j * x j‖ ≤ Real.sqrt (C₁ * C₂) * ‖x‖` under
`IsSchurTestBound`. -/
theorem tsum_norm_mul_le_of_isSchurTestBound
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) (i : ι) :
    (∑' j, ‖A i j * x j‖) ≤ Real.sqrt (C₁ * C₂) * ‖x‖ :=
  (summable_norm_mul_of_isSchurTestBound A hB hAB x i).tsum_le_of_sum_le
    (sum_norm_mul_le_of_isSchurTestBound A hB hAB x i)

private theorem sum_sq_tsum_norm_mul_le_of_isSchurTestBound
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) (t : Finset ι) :
    ∑ i ∈ t, (∑' j, ‖A i j * x j‖) ^ 2 ≤ C₁ * C₂ * ‖x‖ ^ 2 := by
  have htend : Tendsto (fun s : Finset κ ↦ ∑ i ∈ t, (∑ j ∈ s, ‖A i j * x j‖) ^ 2) atTop
      (𝓝 (∑ i ∈ t, (∑' j, ‖A i j * x j‖) ^ 2)) :=
    tendsto_finsetSum t fun i _ ↦
      ((summable_norm_mul_of_isSchurTestBound A hB hAB x i).hasSum.pow 2)
  exact le_of_tendsto' htend (sum_sq_sum_norm_mul_le_of_isSchurTestBound A hB hAB x t)

private theorem sum_sq_norm_tsum_mul_le_of_isSchurTestBound
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) (t : Finset ι) :
    ∑ i ∈ t, ‖∑' j, A i j * x j‖ ^ 2 ≤ C₁ * C₂ * ‖x‖ ^ 2 := by
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (sum_sq_tsum_norm_mul_le_of_isSchurTestBound A hB hAB x t)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_tsum_le_tsum_norm (summable_norm_mul_of_isSchurTestBound A hB hAB x i)) 2

/-- For every `x ∈ ℓ²(κ, 𝕜)`, the matrix-vector product `i ↦ ∑' j, A i j * x j` belongs to
`ℓ²(ι, 𝕜)` (`Memℓp · 2`) under `IsSchurTestBound`. -/
theorem memℓp_tsum_mul_of_isSchurTestBound
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) :
    Memℓp (fun i ↦ ∑' j, A i j * x j) 2 := by
  refine memℓp_gen' (C := C₁ * C₂ * ‖x‖ ^ 2) fun t ↦ ?_
  simpa using sum_sq_norm_tsum_mul_le_of_isSchurTestBound A hB hAB x t

end Estimates

/-! ### 3. Bundled `ℓ²` operator, nonnegative majorant domination, and sign symmetry -/

section Operator

variable {ι : Type u} {κ : Type v} {𝕜 : Type w} [RCLike 𝕜]

/-- Continuous linear operator `ℓ²(κ, 𝕜) →L[𝕜] ℓ²(ι, 𝕜)` induced by an infinite matrix
`A : Matrix ι κ 𝕜` whose entry moduli are dominated by a weighted Schur-test kernel `B`. -/
noncomputable def schurL2Op
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j) :
    lp (fun _ : κ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ ∑' j, A i j * x j, memℓp_tsum_mul_of_isSchurTestBound A hB hAB x⟩
      map_add' := fun x y ↦ by
        ext i
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_mul_of_isSchurTestBound A hB hAB x i).tsum_add
          (summable_mul_of_isSchurTestBound A hB hAB y i)
      map_smul' := fun c x ↦ by
        ext i
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc
          (∑' j, A i j * (c * x j)) = ∑' j, c * (A i j * x j) := by
            congr 1 with j; ring
          _ = c * ∑' j, A i j * x j := tsum_mul_left }
    (Real.sqrt (C₁ * C₂))
    fun x ↦ by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by simp)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) fun t ↦ ?_
      have hsq : (Real.sqrt (C₁ * C₂) * ‖x‖) ^ (2 : ℝ≥0∞).toReal = C₁ * C₂ * ‖x‖ ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (mul_nonneg hB.left_nonneg hB.right_nonneg)]
      rw [hsq]
      simpa using sum_sq_norm_tsum_mul_le_of_isSchurTestBound A hB hAB x t

/-- Definitional formula for `Matrix.schurL2Op` applied to `x ∈ ℓ²(κ, 𝕜)`. -/
theorem schurL2Op_def
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) :
    schurL2Op A hB hAB x =
      ⟨fun i ↦ ∑' j, A i j * x j, memℓp_tsum_mul_of_isSchurTestBound A hB hAB x⟩ := by
  rfl

@[simp, grind =]
theorem schurL2Op_apply
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) (i : ι) :
    schurL2Op A hB hAB x i = ∑' j, A i j * x j := by
  rfl

/-- The bounded operator `schurL2Op` depends only on the entries of `A` and not on the choice of
dominating Schur-test witnesses. -/
theorem schurL2Op_congr
    {A₁ A₂ : Matrix ι κ 𝕜} {B₁ B₂ : Matrix ι κ ℝ} {u₁ u₂ : κ → ℝ} {v₁ v₂ : ι → ℝ}
    {C₁ C₂ C₁' C₂' : ℝ}
    (hB₁ : IsSchurTestBound B₁ u₁ v₁ C₁ C₂) (hAB₁ : ∀ i j, ‖A₁ i j‖ ≤ B₁ i j)
    (hB₂ : IsSchurTestBound B₂ u₂ v₂ C₁' C₂') (hAB₂ : ∀ i j, ‖A₂ i j‖ ≤ B₂ i j)
    (hA : ∀ i j, A₁ i j = A₂ i j) :
    schurL2Op A₁ hB₁ hAB₁ = schurL2Op A₂ hB₂ hAB₂ := by
  ext x i
  simp [hA]

/-- Weighted Schur test operator-norm bound `‖schurL2Op A hB hAB‖ ≤ Real.sqrt (C₁ * C₂)`. -/
theorem norm_schurL2Op_le
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j) :
    ‖schurL2Op A hB hAB‖ ≤ Real.sqrt (C₁ * C₂) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Vector norm estimate `‖schurL2Op A hB hAB x‖ ≤ Real.sqrt (C₁ * C₂) * ‖x‖` on `ℓ²`. -/
theorem norm_schurL2Op_apply_le
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (x : lp (fun _ : κ ↦ 𝕜) 2) :
    ‖schurL2Op A hB hAB x‖ ≤ Real.sqrt (C₁ * C₂) * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm (schurL2Op A hB hAB) x).trans
    (mul_le_mul_of_nonneg_right (norm_schurL2Op_le A hB hAB) (norm_nonneg x))

/-- Negating the matrix `A` negates the induced `ℓ²` operator `schurL2Op`. -/
theorem schurL2Op_neg
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (hnegAB : ∀ i j, ‖(-A) i j‖ ≤ B i j := fun i j ↦ by simpa using hAB i j) :
    schurL2Op (-A) hB hnegAB = -schurL2Op A hB hAB := by
  ext x i
  simp [neg_mul, tsum_neg]

/-- Negating the matrix `A` preserves the operator norm of `schurL2Op`. -/
theorem norm_schurL2Op_neg_eq
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j)
    (hnegAB : ∀ i j, ‖(-A) i j‖ ≤ B i j := fun i j ↦ by simpa using hAB i j) :
    ‖schurL2Op (-A) hB hnegAB‖ = ‖schurL2Op A hB hAB‖ := by
  rw [schurL2Op_neg A hB hAB hnegAB, norm_neg]

end Operator

section OperatorNonneg

variable {ι : Type u} {κ : Type v} (𝕜 : Type w) [RCLike 𝕜]

/-- Nonnegative specialization of `Matrix.schurL2Op` for a real kernel `B : Matrix ι κ ℝ`
satisfying `IsSchurTestBound B u v C₁ C₂`, acting on `ℓ²(κ, 𝕜) →L[𝕜] ℓ²(ι, 𝕜)` via
`x ↦ (fun i ↦ ∑' j, (B i j : 𝕜) * x j)`. -/
noncomputable def schurL2OpNonneg
    (B : Matrix ι κ ℝ) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) :
    lp (fun _ : κ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  schurL2Op (Matrix.of fun i j ↦ (B i j : 𝕜)) hB fun i j ↦ by
    simp [abs_of_nonneg (hB.entry_nonneg i j)]

/-- Definitional formula for `Matrix.schurL2OpNonneg` in terms of `Matrix.schurL2Op`. -/
theorem schurL2OpNonneg_def
    (B : Matrix ι κ ℝ) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) :
    schurL2OpNonneg 𝕜 B hB =
      schurL2Op (Matrix.of fun i j ↦ (B i j : 𝕜)) hB (fun i j ↦ by
        simp [abs_of_nonneg (hB.entry_nonneg i j)]) := by
  rfl

@[simp, grind =]
theorem schurL2OpNonneg_apply
    (B : Matrix ι κ ℝ) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (x : lp (fun _ : κ ↦ 𝕜) 2) (i : ι) :
    schurL2OpNonneg 𝕜 B hB x i = ∑' j, (B i j : 𝕜) * x j := by
  rfl

/-- Vector norm estimate `‖schurL2OpNonneg 𝕜 B hB x‖ ≤ Real.sqrt (C₁ * C₂) * ‖x‖` on `ℓ²`. -/
theorem norm_schurL2OpNonneg_apply_le
    (B : Matrix ι κ ℝ) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (x : lp (fun _ : κ ↦ 𝕜) 2) :
    ‖schurL2OpNonneg 𝕜 B hB x‖ ≤ Real.sqrt (C₁ * C₂) * ‖x‖ :=
  norm_schurL2Op_apply_le _ hB _ x

/-- Operator norm bound `‖schurL2OpNonneg 𝕜 B hB‖ ≤ Real.sqrt (C₁ * C₂)`. -/
theorem norm_schurL2OpNonneg_le
    (B : Matrix ι κ ℝ) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) :
    ‖schurL2OpNonneg 𝕜 B hB‖ ≤ Real.sqrt (C₁ * C₂) :=
  norm_schurL2Op_le _ hB _

end OperatorNonneg

section OperatorDomination

variable {ι : Type u} {κ : Type v} {𝕜 : Type w} [RCLike 𝕜]

/-- Operator-norm domination by the nonnegative majorant operator: whenever `‖A i j‖ ≤ B i j` and
`B` satisfies `IsSchurTestBound`, `‖schurL2Op A hB hAB‖ ≤ ‖schurL2OpNonneg 𝕜 B hB‖`. -/
theorem norm_schurL2Op_le_norm_schurL2OpNonneg
    (A : Matrix ι κ 𝕜) {B : Matrix ι κ ℝ} {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound B u v C₁ C₂) (hAB : ∀ i j, ‖A i j‖ ≤ B i j) :
    ‖schurL2Op A hB hAB‖ ≤ ‖schurL2OpNonneg 𝕜 B hB‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hy_mem : Memℓp (fun j : κ ↦ ((‖x j‖ : ℝ) : 𝕜)) 2 :=
    (lp.memℓp x).mono' fun j ↦ by simp
  let y : lp (fun _ : κ ↦ 𝕜) 2 := ⟨fun j ↦ ((‖x j‖ : ℝ) : 𝕜), hy_mem⟩
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine le_antisymm
      (lp.norm_mono two_ne_zero fun j ↦ by simp [y])
      (lp.norm_mono two_ne_zero fun j ↦ by simp [y])
  have hcoord : ∀ i : ι, ‖schurL2Op A hB hAB x i‖ ≤ ‖schurL2OpNonneg 𝕜 B hB y i‖ := by
    intro i
    have hBy_sum : Summable fun j : κ ↦ B i j * ‖x j‖ := by
      have h := summable_norm_mul_of_isSchurTestBound
        (Matrix.of fun i j ↦ (B i j : 𝕜)) hB
        (fun i' j' ↦ by simp [abs_of_nonneg (hB.entry_nonneg i' j')]) y i
      refine h.congr fun j ↦ ?_
      simp [y, abs_of_nonneg (hB.entry_nonneg i j)]
    have hBy_eq : schurL2OpNonneg 𝕜 B hB y i = ((∑' j, B i j * ‖x j‖ : ℝ) : 𝕜) := by
      rw [schurL2OpNonneg_apply]
      calc
        (∑' j, (B i j : 𝕜) * y j) = ∑' j, RCLike.ofRealCLM (K := 𝕜) (B i j * ‖x j‖) := by
          congr 1 with j
          simp [y]
        _ = RCLike.ofRealCLM (K := 𝕜) (∑' j, B i j * ‖x j‖) :=
          (RCLike.ofRealCLM (K := 𝕜).map_tsum hBy_sum).symm
        _ = ((∑' j, B i j * ‖x j‖ : ℝ) : 𝕜) := rfl
    have hBy_nonneg : 0 ≤ ∑' j, B i j * ‖x j‖ :=
      tsum_nonneg fun j ↦ mul_nonneg (hB.entry_nonneg i j) (norm_nonneg _)
    calc
      ‖schurL2Op A hB hAB x i‖ = ‖∑' j, A i j * x j‖ := rfl
      _ ≤ ∑' j, ‖A i j * x j‖ :=
        norm_tsum_le_tsum_norm (summable_norm_mul_of_isSchurTestBound A hB hAB x i)
      _ ≤ ∑' j, B i j * ‖x j‖ :=
        (summable_norm_mul_of_isSchurTestBound A hB hAB x i).tsum_le_tsum
          (fun j ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hAB i j) (norm_nonneg _))
          hBy_sum
      _ = ‖((∑' j, B i j * ‖x j‖ : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hBy_nonneg]
      _ = ‖schurL2OpNonneg 𝕜 B hB y i‖ := by rw [hBy_eq]
  calc
    ‖schurL2Op A hB hAB x‖ ≤ ‖schurL2OpNonneg 𝕜 B hB y‖ := lp.norm_mono two_ne_zero hcoord
    _ ≤ ‖schurL2OpNonneg 𝕜 B hB‖ * ‖y‖ :=
      ContinuousLinearMap.le_opNorm (schurL2OpNonneg 𝕜 B hB) y
    _ = ‖schurL2OpNonneg 𝕜 B hB‖ * ‖x‖ := by rw [hy_norm]

/-- Operator-norm domination by the entrywise modulus operator `(i, j) ↦ (‖A i j‖ : 𝕜)` when the
modulus matrix `B i j = ‖A i j‖` satisfies `IsSchurTestBound`. -/
theorem norm_schurL2Op_le_norm_modulus
    (A : Matrix ι κ 𝕜) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound (Matrix.of fun i j ↦ ‖A i j‖) u v C₁ C₂)
    (hAA : ∀ i j, ‖A i j‖ ≤ (Matrix.of fun i j ↦ ‖A i j‖) i j := fun _ _ ↦ le_rfl)
    (hmod : ∀ i j, ‖(Matrix.of fun i j ↦ (‖A i j‖ : 𝕜)) i j‖ ≤
      (Matrix.of fun i j ↦ ‖A i j‖) i j := fun _ _ ↦ by simp) :
    ‖schurL2Op A hB hAA‖ ≤ ‖schurL2Op (Matrix.of fun i j ↦ (‖A i j‖ : 𝕜)) hB hmod‖ := by
  have heq : schurL2Op (Matrix.of fun i j ↦ (‖A i j‖ : 𝕜)) hB hmod =
      schurL2OpNonneg 𝕜 (Matrix.of fun i j ↦ ‖A i j‖) hB :=
    schurL2Op_congr hB hmod hB _ fun _ _ ↦ rfl
  rw [heq]
  exact norm_schurL2Op_le_norm_schurL2OpNonneg A hB hAA

/-- When every entry satisfies `A i j = -(‖A i j‖ : 𝕜)`, `schurL2Op A` is the negation of the
modulus operator and therefore has the exact same `ℓ²` operator norm. -/
theorem norm_schurL2Op_eq_norm_modulus_of_eq_neg
    (A : Matrix ι κ 𝕜) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hB : IsSchurTestBound (Matrix.of fun i j ↦ ‖A i j‖) u v C₁ C₂)
    (hA : ∀ i j, A i j = -(‖A i j‖ : 𝕜))
    (hAA : ∀ i j, ‖A i j‖ ≤ (Matrix.of fun i j ↦ ‖A i j‖) i j := fun _ _ ↦ le_rfl)
    (hmod : ∀ i j, ‖(Matrix.of fun i j ↦ (‖A i j‖ : 𝕜)) i j‖ ≤
      (Matrix.of fun i j ↦ ‖A i j‖) i j := fun _ _ ↦ by simp) :
    ‖schurL2Op A hB hAA‖ = ‖schurL2Op (Matrix.of fun i j ↦ (‖A i j‖ : 𝕜)) hB hmod‖ := by
  have hneg : schurL2Op A hB hAA =
      schurL2Op (-(Matrix.of fun i j ↦ (‖A i j‖ : 𝕜))) hB
        (fun i j ↦ by simp [of_apply]) :=
    schurL2Op_congr hB hAA hB _ fun i j ↦ hA i j
  rw [hneg, norm_schurL2Op_neg_eq _ hB hmod]

/-- For a real matrix `A : Matrix ι κ ℝ` with nonpositive entries `A i j ≤ 0`, the scalar-extended
operator `(i, j) ↦ (A i j : 𝕜)` has the exact same `ℓ²(·, 𝕜)` operator norm as the nonnegative
absolute-value operator `(i, j) ↦ (|A i j| : 𝕜)`. -/
theorem norm_schurL2Op_ofReal_nonpos_eq_abs
    (A : Matrix ι κ ℝ) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hA : ∀ i j, A i j ≤ 0)
    (hB : IsSchurTestBound (Matrix.of fun i j ↦ |A i j|) u v C₁ C₂)
    (hAA : ∀ i j, ‖(Matrix.of fun i j ↦ (A i j : 𝕜)) i j‖ ≤
      (Matrix.of fun i j ↦ |A i j|) i j := fun _ _ ↦ by simp) :
    ‖schurL2Op (Matrix.of fun i j ↦ (A i j : 𝕜)) hB hAA‖ =
      ‖schurL2OpNonneg 𝕜 (Matrix.of fun i j ↦ |A i j|) hB‖ := by
  let M : Matrix ι κ 𝕜 := Matrix.of fun i j ↦ ((|A i j| : ℝ) : 𝕜)
  have hM : ∀ i j, ‖M i j‖ ≤ (Matrix.of fun i j ↦ |A i j|) i j := fun _ _ ↦ by simp [M]
  have hneg : schurL2Op (Matrix.of fun i j ↦ (A i j : 𝕜)) hB hAA =
      schurL2Op (-M) hB (fun i j ↦ by simpa using hM i j) := by
    refine schurL2Op_congr hB hAA hB _ fun i j ↦ ?_
    have habs : A i j = -|A i j| := by rw [abs_of_nonpos (hA i j), neg_neg]
    simp only [M, of_apply]
    conv_lhs => rw [habs]
    push_cast
    rfl
  rw [hneg, norm_schurL2Op_neg_eq M hB hM]
  exact congrArg norm (schurL2Op_congr hB hM hB _ fun _ _ ↦ rfl)

end OperatorDomination

section OperatorReal

variable {ι : Type u} {κ : Type v}

/-- Real specialization of `norm_schurL2Op_ofReal_nonpos_eq_abs`: a nonpositive real matrix
`A : Matrix ι κ ℝ` acting directly on `ℓ²(κ, ℝ) →L[ℝ] ℓ²(ι, ℝ)` has the exact same operator norm
as its entrywise absolute value `(i, j) ↦ |A i j|`. -/
theorem norm_schurL2Op_real_nonpos_eq_abs
    (A : Matrix ι κ ℝ) {u : κ → ℝ} {v : ι → ℝ} {C₁ C₂ : ℝ}
    (hA : ∀ i j, A i j ≤ 0)
    (hB : IsSchurTestBound (Matrix.of fun i j ↦ |A i j|) u v C₁ C₂)
    (hAA : ∀ i j, ‖A i j‖ ≤ (Matrix.of fun i j ↦ |A i j|) i j :=
      fun i j ↦ (Real.norm_eq_abs (A i j)).le) :
    ‖schurL2Op A hB hAA‖ = ‖schurL2OpNonneg ℝ (Matrix.of fun i j ↦ |A i j|) hB‖ := by
  have heq : schurL2Op A hB hAA =
      schurL2Op (Matrix.of fun i j ↦ (A i j : ℝ)) hB (fun _ _ ↦ by simp) :=
    schurL2Op_congr hB hAA hB _ fun _ _ ↦ rfl
  rw [heq]
  exact norm_schurL2Op_ofReal_nonpos_eq_abs A hA hB

end OperatorReal

/-! ### 4. Infinite-dimensional sharpness and non-existence witnesses on `ℕ` -/

section Witnesses

/-- Infinite geometric-decay diagonal matrix on `ℕ` with `(n, n)`-entry `c * 2⁻ⁿ`. -/
noncomputable def schurTestDiagonal (c : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.diagonal fun n : ℕ ↦ c * (2 : ℝ)⁻¹ ^ n

/-- Definitional formula for `Matrix.schurTestDiagonal`. -/
theorem schurTestDiagonal_def (c : ℝ) :
    schurTestDiagonal c = Matrix.diagonal fun n : ℕ ↦ c * (2 : ℝ)⁻¹ ^ n := by
  rfl

@[simp, grind =]
theorem schurTestDiagonal_apply_self (c : ℝ) (n : ℕ) :
    schurTestDiagonal c n n = c * (2 : ℝ)⁻¹ ^ n := by
  simp [schurTestDiagonal]

/-- Off-diagonal entries of `Matrix.schurTestDiagonal` vanish. -/
theorem schurTestDiagonal_apply_of_ne (c : ℝ) {i j : ℕ} (hij : i ≠ j) :
    schurTestDiagonal c i j = 0 := by
  simp [schurTestDiagonal, hij]

/-- For arbitrary positive constants `0 < C₁` and `0 < C₂`, `schurTestDiagonal (√(C₁ * C₂))`
satisfies `IsSchurTestBound` on `ℕ × ℕ` with positive constant weights `u = C₁` and
`v = √(C₁ * C₂)` and infinitely many strictly positive diagonal entries. -/
theorem isSchurTestBound_schurTestDiagonal {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    IsSchurTestBound (schurTestDiagonal (Real.sqrt (C₁ * C₂)))
      (fun _ : ℕ ↦ C₁) (fun _ : ℕ ↦ Real.sqrt (C₁ * C₂)) C₁ C₂ := by
  have hsqrt_pos : 0 < Real.sqrt (C₁ * C₂) := Real.sqrt_pos.mpr (mul_pos hC₁ hC₂)
  have hpow_le_one : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ n ≤ 1 := fun n ↦
    pow_le_one₀ (by positivity) (by norm_num)
  refine ⟨fun i j ↦ ?_, fun _ ↦ hC₁, fun _ ↦ hsqrt_pos, hC₁.le, hC₂.le,
    fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp [schurTestDiagonal]
    · simp [schurTestDiagonal, hij]
  · refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ hj (Finset.mem_singleton.mpr h.symm)
    simp [schurTestDiagonal_apply_of_ne _ hij]
  · rw [tsum_eq_single i]
    · rw [schurTestDiagonal_apply_self]
      calc
        Real.sqrt (C₁ * C₂) * (2 : ℝ)⁻¹ ^ i * C₁
          ≤ Real.sqrt (C₁ * C₂) * 1 * C₁ := by
            gcongr; exact hpow_le_one i
        _ = C₁ * Real.sqrt (C₁ * C₂) := by ring
    · intro j hj
      simp [schurTestDiagonal_apply_of_ne _ hj.symm]
  · refine summable_of_ne_finset_zero (s := {j}) fun i hi ↦ ?_
    have hij : i ≠ j := Finset.mem_singleton.not.mp hi
    simp [schurTestDiagonal_apply_of_ne _ hij]
  · rw [tsum_eq_single j]
    · rw [schurTestDiagonal_apply_self]
      calc
        Real.sqrt (C₁ * C₂) * (2 : ℝ)⁻¹ ^ j * Real.sqrt (C₁ * C₂)
          = Real.sqrt (C₁ * C₂) ^ 2 * (2 : ℝ)⁻¹ ^ j := by ring
        _ = C₁ * C₂ * (2 : ℝ)⁻¹ ^ j := by rw [Real.sq_sqrt (mul_pos hC₁ hC₂).le]
        _ ≤ C₁ * C₂ * 1 := by
            gcongr; exact hpow_le_one j
        _ = C₂ * C₁ := by ring
    · intro i hi
      simp [schurTestDiagonal_apply_of_ne _ hi]

/-- Sharpness of the weighted Schur test on `ℕ`: for every `RCLike` scalar field `𝕜` and all
`0 < C₁` and `0 < C₂`, `schurTestDiagonal (√(C₁ * C₂))` attains the upper bound
`‖schurL2OpNonneg 𝕜 ...‖ = Real.sqrt (C₁ * C₂)`. -/
theorem schurTestDiagonal_norm_eq (𝕜 : Type u) [RCLike 𝕜] {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ‖schurL2OpNonneg 𝕜 (schurTestDiagonal (Real.sqrt (C₁ * C₂)))
      (isSchurTestBound_schurTestDiagonal hC₁ hC₂)‖ = Real.sqrt (C₁ * C₂) := by
  let T := schurL2OpNonneg 𝕜 (schurTestDiagonal (Real.sqrt (C₁ * C₂)))
    (isSchurTestBound_schurTestDiagonal hC₁ hC₂)
  refine le_antisymm (norm_schurL2OpNonneg_le 𝕜 _ _) ?_
  let e₀ : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hTe₀_zero : (T e₀) 0 = (Real.sqrt (C₁ * C₂) : 𝕜) := by
    simp only [T, schurL2OpNonneg_apply, e₀]
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [schurTestDiagonal_apply_of_ne _ hj.symm]
  calc
    Real.sqrt (C₁ * C₂) = ‖(Real.sqrt (C₁ * C₂) : 𝕜)‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = ‖(T e₀) 0‖ := by rw [hTe₀_zero]
    _ ≤ ‖T e₀‖ := lp.norm_apply_le_norm two_ne_zero (T e₀) 0
    _ ≤ ‖T‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm T e₀
    _ = ‖T‖ := by rw [he₀_norm, mul_one]

/-- The infinite all-ones matrix `(i, j) ↦ 1` on `ℕ × ℕ` admits no weights `(u, v)` and constants
`(C₁, C₂)` satisfying `IsSchurTestBound`. -/
theorem not_exists_schurTestBound_const_one :
    ¬ ∃ (u v : ℕ → ℝ) (C₁ C₂ : ℝ),
        IsSchurTestBound (Matrix.of fun _ _ : ℕ ↦ (1 : ℝ)) u v C₁ C₂ := by
  rintro ⟨u, v, C₁, C₂, hB⟩
  have hu_sum : Summable u := by simpa using hB.summable_row 0
  have hv_sum : Summable v := by simpa using hB.summable_col 0
  have hv_pos : 0 < ∑' i : ℕ, v i :=
    (hB.v_pos 0).trans_le (hv_sum.le_tsum 0 fun i _ ↦ (hB.v_pos i).le)
  have hcol : ∀ j : ℕ, (∑' i : ℕ, v i) ≤ C₂ * u j := fun j ↦ by
    simpa using hB.tsum_col_le j
  have htend : Tendsto (fun j : ℕ ↦ C₂ * u j) atTop (𝓝 (C₂ * 0)) :=
    hu_sum.tendsto_atTop_zero.const_mul C₂
  have hle_zero : (∑' i : ℕ, v i) ≤ 0 := by
    simpa using ge_of_tendsto' htend hcol
  exact hv_pos.not_ge hle_zero

/-- The infinite all-ones matrix `(i, j) ↦ 1` on `ℕ × ℕ` does not map `ℓ²(ℕ, ℝ)` into itself:
for the basis vector `e₀ ∈ ℓ²(ℕ, ℝ)`, every row series converges to `1`, whose constant sequence
fails `Memℓp · 2`. -/
theorem exists_lp_two_not_memℓp_tsum_const_one :
    ∃ x : lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ i : ℕ, Summable fun j : ℕ ↦ (Matrix.of fun _ _ : ℕ ↦ (1 : ℝ)) i j * x j) ∧
        ¬ Memℓp (fun i : ℕ ↦ ∑' j : ℕ, (Matrix.of fun _ _ : ℕ ↦ (1 : ℝ)) i j * x j) 2 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  refine ⟨e₀, fun i ↦ ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    have hj0 : j ≠ 0 := Finset.mem_singleton.not.mp hj
    simp [e₀, Pi.single_eq_of_ne hj0]
  · intro hmem
    have hconst : (fun i : ℕ ↦ ∑' j : ℕ, (Matrix.of fun _ _ : ℕ ↦ (1 : ℝ)) i j * e₀ j) =
        fun _ ↦ (1 : ℝ) := by
      ext i
      rw [tsum_eq_single 0]
      · simp [e₀]
      · intro j hj
        simp [e₀, Pi.single_eq_of_ne hj]
    rw [hconst] at hmem
    have hsum : Summable fun _ : ℕ ↦ (1 : ℝ) := by
      simpa using hmem.summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

end Witnesses

end Matrix
