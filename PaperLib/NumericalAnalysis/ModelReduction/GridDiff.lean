module

public import PaperLib.NumericalAnalysis.ModelReduction.Pod

import Mathlib.Algebra.Order.Chebyshev

/-!
# Grid Difference Quotients and Pointwise POD Telescoping Bounds

Reusable numerical analysis infrastructure for discrete backward time and parameter difference
quotients over arbitrary real modules and normed spaces:

1. **Grid difference quotients**: `gridTimeDiff`, `gridTimeDiffLM`, `gridParamDiff`,
   `gridParamDiffLM`, `gridTimeDiff3`, and `gridTimeDiff3LM`, with algebraic API (`_def`,
   `@[simp, grind =] _apply`, `_zero*`, `_neg`, `_add`, `_sub`, `_smul`), linear-map commutation,
   POD-residual commutation, and exact telescoping sum identities without commutativity assumptions
   when time steps vary with parameters.
2. **Discrete Cauchy–Schwarz telescoping bounds**: `norm_sq_grid_le_double_diff` and
   `norm_sq_grid_le_triple_diff`.
3. **Pointwise grid POD projection bounds from correlation tails**:
   `norm_sq_sub_podProject_grid_le_two_param`, `norm_sq_map_sub_podProject_grid_le_two_param`,
   `norm_sq_sub_podProject_grid_le_three_param`, and
   `norm_sq_map_sub_podProject_grid_le_three_param`.

## Main declarations

- `PaperLib.ReducedOrder.gridTimeDiff`, `PaperLib.ReducedOrder.gridTimeDiffLM`,
  `PaperLib.ReducedOrder.gridParamDiff`, `PaperLib.ReducedOrder.gridParamDiffLM`,
  `PaperLib.ReducedOrder.gridTimeDiff3`, `PaperLib.ReducedOrder.gridTimeDiff3LM`.
- `PaperLib.ReducedOrder.eq_add_sum_gridParamDiff`,
  `PaperLib.ReducedOrder.eq_add_sum_gridTimeDiff`,
  `PaperLib.ReducedOrder.eq_add_sum_gridTimeDiff3`,
  `PaperLib.ReducedOrder.gridParamDiff_gridTimeDiff3_comm`.
- `PaperLib.ReducedOrder.grid_eq_add_sum_double_diff`,
  `PaperLib.ReducedOrder.norm_sq_grid_le_double_diff`,
  `PaperLib.ReducedOrder.grid_eq_add_sum_triple_diff`,
  `PaperLib.ReducedOrder.norm_sq_grid_le_triple_diff`.
- `PaperLib.ReducedOrder.norm_sq_sub_podProject_grid_le_two_param`,
  `PaperLib.ReducedOrder.norm_sq_map_sub_podProject_grid_le_two_param`,
  `PaperLib.ReducedOrder.norm_sq_sub_podProject_grid_le_three_param`,
  `PaperLib.ReducedOrder.norm_sq_map_sub_podProject_grid_le_three_param`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ReducedOrder

/-! ### 1. Grid difference quotients and algebraic API -/

section GridDiffAlgebra

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Backward finite-difference quotient in time for a two-index grid family `z s l`, using
parameter-dependent time step `Δt l`. At `s = 0` this vanishes since `0 - 1 = 0` in `ℕ`. -/
noncomputable def gridTimeDiff (Δt : ℕ → ℝ) (z : ℕ → ℕ → X) (s l : ℕ) : X :=
  (Δt l)⁻¹ • (z s l - z (s - 1) l)

theorem gridTimeDiff_def (Δt : ℕ → ℝ) (z : ℕ → ℕ → X) (s l : ℕ) :
    gridTimeDiff Δt z s l = (Δt l)⁻¹ • (z s l - z (s - 1) l) := by rfl

@[simp, grind =] theorem gridTimeDiff_zero_step (z : ℕ → ℕ → X) (s l : ℕ) :
    gridTimeDiff (0 : ℕ → ℝ) z s l = 0 := by simp [gridTimeDiff_def]

@[simp, grind =] theorem gridTimeDiff_zero (Δt : ℕ → ℝ) (s l : ℕ) :
    gridTimeDiff Δt (0 : ℕ → ℕ → X) s l = 0 := by simp [gridTimeDiff_def]

@[simp, grind =] theorem gridTimeDiff_zero_index (Δt : ℕ → ℝ) (z : ℕ → ℕ → X) (l : ℕ) :
    gridTimeDiff Δt z 0 l = 0 := by simp [gridTimeDiff_def]

@[simp, grind =] theorem gridTimeDiff_neg (Δt : ℕ → ℝ) (z : ℕ → ℕ → X) (s l : ℕ) :
    gridTimeDiff Δt (-z) s l = -gridTimeDiff Δt z s l := by
  simp only [gridTimeDiff_def, Pi.neg_apply, ← smul_neg]; congr 1; abel

@[simp, grind =] theorem gridTimeDiff_add (Δt : ℕ → ℝ) (z₁ z₂ : ℕ → ℕ → X) (s l : ℕ) :
    gridTimeDiff Δt (z₁ + z₂) s l = gridTimeDiff Δt z₁ s l + gridTimeDiff Δt z₂ s l := by
  simp only [gridTimeDiff_def, Pi.add_apply, ← smul_add]; congr 1; abel

@[simp, grind =] theorem gridTimeDiff_sub (Δt : ℕ → ℝ) (z₁ z₂ : ℕ → ℕ → X) (s l : ℕ) :
    gridTimeDiff Δt (z₁ - z₂) s l = gridTimeDiff Δt z₁ s l - gridTimeDiff Δt z₂ s l := by
  simp only [gridTimeDiff_def, Pi.sub_apply, ← smul_sub]; congr 1; abel

@[simp, grind =] theorem gridTimeDiff_smul (Δt : ℕ → ℝ) (c : ℝ) (z : ℕ → ℕ → X) (s l : ℕ) :
    gridTimeDiff Δt (c • z) s l = c • gridTimeDiff Δt z s l := by
  simp only [gridTimeDiff_def, Pi.smul_apply, ← smul_sub]
  rw [smul_comm]

theorem gridTimeDiff_succ (Δt : ℕ → ℝ) (z : ℕ → ℕ → X) (s l : ℕ) :
    gridTimeDiff Δt z (s + 1) l = (Δt l)⁻¹ • (z (s + 1) l - z s l) := by
  simp [gridTimeDiff_def]

theorem gridTimeDiff_congr {Δt : ℕ → ℝ} {z₁ z₂ : ℕ → ℕ → X} {s l : ℕ}
    (h : ∀ a ≤ s, z₁ a l = z₂ a l) : gridTimeDiff Δt z₁ s l = gridTimeDiff Δt z₂ s l := by
  simp only [gridTimeDiff_def, h s le_rfl, h (s - 1) (Nat.sub_le s 1)]

/-- `gridTimeDiff` bundled as an `ℝ`-linear endomorphism of `ℕ → ℕ → X`. -/
noncomputable def gridTimeDiffLM (Δt : ℕ → ℝ) : (ℕ → ℕ → X) →ₗ[ℝ] (ℕ → ℕ → X) where
  toFun := gridTimeDiff Δt
  map_add' z₁ z₂ := by ext s l; exact gridTimeDiff_add Δt z₁ z₂ s l
  map_smul' c z := by ext s l; exact gridTimeDiff_smul Δt c z s l

theorem gridTimeDiffLM_def (Δt : ℕ → ℝ) :
    (gridTimeDiffLM (X := X) Δt : (ℕ → ℕ → X) → (ℕ → ℕ → X)) = gridTimeDiff Δt := by rfl

@[simp, grind =] theorem gridTimeDiffLM_apply (Δt : ℕ → ℝ) (z : ℕ → ℕ → X) (s l : ℕ) :
    gridTimeDiffLM Δt z s l = gridTimeDiff Δt z s l := by rfl

/-- Linear maps commute with `gridTimeDiff`. -/
theorem map_gridTimeDiff (T : X →ₗ[ℝ] Y) (Δt : ℕ → ℝ) (z : ℕ → ℕ → X) (s l : ℕ) :
    T (gridTimeDiff Δt z s l) = gridTimeDiff Δt (fun a b ↦ T (z a b)) s l := by
  simp only [gridTimeDiff_def, map_smul, map_sub]

/-- Continuous linear maps commute with `gridTimeDiff`. -/
theorem clm_map_gridTimeDiff [TopologicalSpace X] [TopologicalSpace Y]
    (T : X →L[ℝ] Y) (Δt : ℕ → ℝ) (z : ℕ → ℕ → X) (s l : ℕ) :
    T (gridTimeDiff Δt z s l) = gridTimeDiff Δt (fun a b ↦ T (z a b)) s l := by
  exact map_gridTimeDiff T.toLinearMap Δt z s l

/-- Backward finite-difference quotient in a single discrete index `n` with uniform step `Δα`.
At `n = 0` this vanishes since `0 - 1 = 0` in `ℕ`. -/
noncomputable def gridParamDiff (Δα : ℝ) (w : ℕ → X) (n : ℕ) : X :=
  Δα⁻¹ • (w n - w (n - 1))

theorem gridParamDiff_def (Δα : ℝ) (w : ℕ → X) (n : ℕ) :
    gridParamDiff Δα w n = Δα⁻¹ • (w n - w (n - 1)) := by rfl

@[simp, grind =] theorem gridParamDiff_zero_step (w : ℕ → X) (n : ℕ) :
    gridParamDiff (0 : ℝ) w n = 0 := by simp [gridParamDiff_def]

@[simp, grind =] theorem gridParamDiff_zero (Δα : ℝ) (n : ℕ) :
    gridParamDiff Δα (0 : ℕ → X) n = 0 := by simp [gridParamDiff_def]

@[simp, grind =] theorem gridParamDiff_zero_index (Δα : ℝ) (w : ℕ → X) :
    gridParamDiff Δα w 0 = 0 := by simp [gridParamDiff_def]

@[simp, grind =] theorem gridParamDiff_neg (Δα : ℝ) (w : ℕ → X) (n : ℕ) :
    gridParamDiff Δα (-w) n = -gridParamDiff Δα w n := by
  simp only [gridParamDiff_def, Pi.neg_apply, ← smul_neg]; congr 1; abel

@[simp, grind =] theorem gridParamDiff_add (Δα : ℝ) (w₁ w₂ : ℕ → X) (n : ℕ) :
    gridParamDiff Δα (w₁ + w₂) n = gridParamDiff Δα w₁ n + gridParamDiff Δα w₂ n := by
  simp only [gridParamDiff_def, Pi.add_apply, ← smul_add]; congr 1; abel

@[simp, grind =] theorem gridParamDiff_sub (Δα : ℝ) (w₁ w₂ : ℕ → X) (n : ℕ) :
    gridParamDiff Δα (w₁ - w₂) n = gridParamDiff Δα w₁ n - gridParamDiff Δα w₂ n := by
  simp only [gridParamDiff_def, Pi.sub_apply, ← smul_sub]; congr 1; abel

@[simp, grind =] theorem gridParamDiff_smul (Δα : ℝ) (c : ℝ) (w : ℕ → X) (n : ℕ) :
    gridParamDiff Δα (c • w) n = c • gridParamDiff Δα w n := by
  simp only [gridParamDiff_def, Pi.smul_apply, ← smul_sub]
  rw [smul_comm]

theorem gridParamDiff_succ (Δα : ℝ) (w : ℕ → X) (n : ℕ) :
    gridParamDiff Δα w (n + 1) = Δα⁻¹ • (w (n + 1) - w n) := by
  simp [gridParamDiff_def]

theorem gridParamDiff_congr {Δα : ℝ} {w₁ w₂ : ℕ → X} {n : ℕ} (h : ∀ k ≤ n, w₁ k = w₂ k) :
    gridParamDiff Δα w₁ n = gridParamDiff Δα w₂ n := by
  simp only [gridParamDiff_def, h n le_rfl, h (n - 1) (Nat.sub_le n 1)]

/-- `gridParamDiff` bundled as an `ℝ`-linear endomorphism of `ℕ → X`. -/
noncomputable def gridParamDiffLM (Δα : ℝ) : (ℕ → X) →ₗ[ℝ] (ℕ → X) where
  toFun := gridParamDiff Δα
  map_add' w₁ w₂ := by ext n; exact gridParamDiff_add Δα w₁ w₂ n
  map_smul' c w := by ext n; exact gridParamDiff_smul Δα c w n

theorem gridParamDiffLM_def (Δα : ℝ) :
    (gridParamDiffLM (X := X) Δα : (ℕ → X) → (ℕ → X)) = gridParamDiff Δα := by rfl

@[simp, grind =] theorem gridParamDiffLM_apply (Δα : ℝ) (w : ℕ → X) (n : ℕ) :
    gridParamDiffLM Δα w n = gridParamDiff Δα w n := by rfl

/-- Linear maps commute with `gridParamDiff`. -/
theorem map_gridParamDiff (T : X →ₗ[ℝ] Y) (Δα : ℝ) (w : ℕ → X) (n : ℕ) :
    T (gridParamDiff Δα w n) = gridParamDiff Δα (fun k ↦ T (w k)) n := by
  simp only [gridParamDiff_def, map_smul, map_sub]

/-- Continuous linear maps commute with `gridParamDiff`. -/
theorem clm_map_gridParamDiff [TopologicalSpace X] [TopologicalSpace Y]
    (T : X →L[ℝ] Y) (Δα : ℝ) (w : ℕ → X) (n : ℕ) :
    T (gridParamDiff Δα w n) = gridParamDiff Δα (fun k ↦ T (w k)) n := by
  exact map_gridParamDiff T.toLinearMap Δα w n

/-- Exact telescoping sum identity for `gridParamDiff` when `Δα ≠ 0`. -/
theorem eq_add_sum_gridParamDiff {Δα : ℝ} (hΔα : Δα ≠ 0) (w : ℕ → X) (l : ℕ) :
    w l = w 0 + ∑ n ∈ Finset.Icc 1 l, Δα • gridParamDiff Δα w n := by
  have hterm : ∀ n ∈ Finset.Icc 1 l, Δα • gridParamDiff Δα w n = w n - w (n - 1) := fun n _ ↦ by
    rw [gridParamDiff_def, smul_smul, mul_inv_cancel₀ hΔα, one_smul]
  rw [Finset.sum_congr rfl hterm]
  clear hterm
  suffices hsum : ∑ n ∈ Finset.Icc 1 l, (w n - w (n - 1)) = w l - w 0 by
    rw [hsum, add_sub_cancel]
  induction l with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; abel

/-- Factored telescoping sum identity for `gridParamDiff` when `Δα ≠ 0`. -/
theorem eq_add_smul_sum_gridParamDiff {Δα : ℝ} (hΔα : Δα ≠ 0) (w : ℕ → X) (l : ℕ) :
    w l = w 0 + Δα • ∑ n ∈ Finset.Icc 1 l, gridParamDiff Δα w n := by
  rw [Finset.smul_sum]; exact eq_add_sum_gridParamDiff hΔα w l

/-- Exact telescoping sum identity for `gridTimeDiff` when `Δt l ≠ 0`. -/
theorem eq_add_sum_gridTimeDiff {Δt : ℕ → ℝ} {l : ℕ} (hΔt : Δt l ≠ 0) (z : ℕ → ℕ → X) (j : ℕ) :
    z j l = z 0 l + ∑ s ∈ Finset.Icc 1 j, Δt l • gridTimeDiff Δt z s l := by
  exact eq_add_sum_gridParamDiff hΔt (fun a ↦ z a l) j

/-- Factored telescoping sum identity for `gridTimeDiff` when `Δt l ≠ 0`. -/
theorem eq_add_smul_sum_gridTimeDiff {Δt : ℕ → ℝ} {l : ℕ} (hΔt : Δt l ≠ 0) (z : ℕ → ℕ → X)
    (j : ℕ) :
    z j l = z 0 l + Δt l • ∑ s ∈ Finset.Icc 1 j, gridTimeDiff Δt z s l := by
  rw [Finset.smul_sum]; exact eq_add_sum_gridTimeDiff hΔt z j

/-- Backward finite-difference quotient in time for a three-index grid family `z s n r` with
uniform time step `Δt`. -/
noncomputable def gridTimeDiff3 (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) : X :=
  Δt⁻¹ • (z s n r - z (s - 1) n r)

theorem gridTimeDiff3_def (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3 Δt z s n r = Δt⁻¹ • (z s n r - z (s - 1) n r) := by rfl

theorem gridTimeDiff3_eq_gridParamDiff (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3 Δt z s n r = gridParamDiff Δt (fun a ↦ z a n r) s := by rfl

@[simp, grind =] theorem gridTimeDiff3_zero_step (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3 (0 : ℝ) z s n r = 0 := by simp [gridTimeDiff3_def]

@[simp, grind =] theorem gridTimeDiff3_zero (Δt : ℝ) (s n r : ℕ) :
    gridTimeDiff3 Δt (0 : ℕ → ℕ → ℕ → X) s n r = 0 := by simp [gridTimeDiff3_def]

@[simp, grind =] theorem gridTimeDiff3_zero_index (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (n r : ℕ) :
    gridTimeDiff3 Δt z 0 n r = 0 := by simp [gridTimeDiff3_def]

@[simp, grind =] theorem gridTimeDiff3_neg (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3 Δt (-z) s n r = -gridTimeDiff3 Δt z s n r := by
  exact gridParamDiff_neg Δt (fun a ↦ z a n r) s

@[simp, grind =] theorem gridTimeDiff3_add (Δt : ℝ) (z₁ z₂ : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3 Δt (z₁ + z₂) s n r =
      gridTimeDiff3 Δt z₁ s n r + gridTimeDiff3 Δt z₂ s n r := by
  exact gridParamDiff_add Δt (fun a ↦ z₁ a n r) (fun a ↦ z₂ a n r) s

@[simp, grind =] theorem gridTimeDiff3_sub (Δt : ℝ) (z₁ z₂ : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3 Δt (z₁ - z₂) s n r =
      gridTimeDiff3 Δt z₁ s n r - gridTimeDiff3 Δt z₂ s n r := by
  exact gridParamDiff_sub Δt (fun a ↦ z₁ a n r) (fun a ↦ z₂ a n r) s

@[simp, grind =] theorem gridTimeDiff3_smul (Δt c : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3 Δt (c • z) s n r = c • gridTimeDiff3 Δt z s n r := by
  exact gridParamDiff_smul Δt c (fun a ↦ z a n r) s

theorem gridTimeDiff3_succ (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3 Δt z (s + 1) n r = Δt⁻¹ • (z (s + 1) n r - z s n r) := by
  simp [gridTimeDiff3_def]

theorem gridTimeDiff3_congr {Δt : ℝ} {z₁ z₂ : ℕ → ℕ → ℕ → X} {s n r : ℕ}
    (h : ∀ a ≤ s, z₁ a n r = z₂ a n r) :
    gridTimeDiff3 Δt z₁ s n r = gridTimeDiff3 Δt z₂ s n r := by
  exact gridParamDiff_congr h

/-- `gridTimeDiff3` bundled as an `ℝ`-linear endomorphism of `ℕ → ℕ → ℕ → X`. -/
noncomputable def gridTimeDiff3LM (Δt : ℝ) : (ℕ → ℕ → ℕ → X) →ₗ[ℝ] (ℕ → ℕ → ℕ → X) where
  toFun := gridTimeDiff3 Δt
  map_add' z₁ z₂ := by ext s n r; exact gridTimeDiff3_add Δt z₁ z₂ s n r
  map_smul' c z := by ext s n r; exact gridTimeDiff3_smul Δt c z s n r

theorem gridTimeDiff3LM_def (Δt : ℝ) :
    (gridTimeDiff3LM (X := X) Δt : (ℕ → ℕ → ℕ → X) → (ℕ → ℕ → ℕ → X)) = gridTimeDiff3 Δt := by rfl

@[simp, grind =] theorem gridTimeDiff3LM_apply (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    gridTimeDiff3LM Δt z s n r = gridTimeDiff3 Δt z s n r := by rfl

/-- Linear maps commute with `gridTimeDiff3`. -/
theorem map_gridTimeDiff3 (T : X →ₗ[ℝ] Y) (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    T (gridTimeDiff3 Δt z s n r) = gridTimeDiff3 Δt (fun a b c ↦ T (z a b c)) s n r := by
  exact map_gridParamDiff T Δt (fun a ↦ z a n r) s

/-- Continuous linear maps commute with `gridTimeDiff3`. -/
theorem clm_map_gridTimeDiff3 [TopologicalSpace X] [TopologicalSpace Y]
    (T : X →L[ℝ] Y) (Δt : ℝ) (z : ℕ → ℕ → ℕ → X) (s n r : ℕ) :
    T (gridTimeDiff3 Δt z s n r) = gridTimeDiff3 Δt (fun a b c ↦ T (z a b c)) s n r := by
  exact map_gridTimeDiff3 T.toLinearMap Δt z s n r

/-- Commutativity of `gridParamDiff` and uniform-step `gridTimeDiff3`. -/
theorem gridParamDiff_gridTimeDiff3_comm (Δt Δα : ℝ) (z : ℕ → ℕ → ℕ → X) (s n b : ℕ) :
    gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n =
      gridTimeDiff3 Δt (fun a₁ a₂ b₁ ↦ gridParamDiff Δα (fun a ↦ z a₁ a b₁) a₂) s n b := by
  simp only [gridParamDiff_def, gridTimeDiff3_def, ← smul_sub]
  rw [smul_comm Δα⁻¹ Δt⁻¹]
  congr 1; abel_nf

/-- Exact telescoping sum identity for `gridTimeDiff3` when `Δt ≠ 0`. -/
theorem eq_add_sum_gridTimeDiff3 {Δt : ℝ} (hΔt : Δt ≠ 0) (z : ℕ → ℕ → ℕ → X) (j l k : ℕ) :
    z j l k = z 0 l k + ∑ s ∈ Finset.Icc 1 j, Δt • gridTimeDiff3 Δt z s l k := by
  exact eq_add_sum_gridParamDiff hΔt (fun a ↦ z a l k) j

/-- Factored telescoping sum identity for `gridTimeDiff3` when `Δt ≠ 0`. -/
theorem eq_add_smul_sum_gridTimeDiff3 {Δt : ℝ} (hΔt : Δt ≠ 0) (z : ℕ → ℕ → ℕ → X) (j l k : ℕ) :
    z j l k = z 0 l k + Δt • ∑ s ∈ Finset.Icc 1 j, gridTimeDiff3 Δt z s l k := by
  exact eq_add_smul_sum_gridParamDiff hΔt (fun a ↦ z a l k) j

/-- Exact two-parameter algebraic telescoping identity without assuming `D^α D^t = D^t D^α`. -/
theorem grid_eq_add_sum_double_diff {Δt : ℕ → ℝ} {Δα : ℝ} {j l : ℕ}
    (hΔt : Δt l ≠ 0) (hΔα : Δα ≠ 0) (z : ℕ → ℕ → X) :
    z j l =
      z 0 l +
        ∑ s ∈ Finset.Icc 1 j, Δt l • gridTimeDiff Δt z s 0 +
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
          (Δt l * Δα) • gridParamDiff Δα (gridTimeDiff Δt z s) n := by
  rw [eq_add_sum_gridTimeDiff hΔt z j]
  have hinner : ∀ s ∈ Finset.Icc 1 j,
      Δt l • gridTimeDiff Δt z s l =
        Δt l • gridTimeDiff Δt z s 0 +
          ∑ n ∈ Finset.Icc 1 l, (Δt l * Δα) • gridParamDiff Δα (gridTimeDiff Δt z s) n := by
    intro s _
    conv_lhs => rw [eq_add_sum_gridParamDiff hΔα (gridTimeDiff Δt z s) l]
    rw [smul_add, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, add_assoc]

/-- Exact three-index algebraic telescoping identity for uniform steps `Δt`, `Δα`, `Δβ`. -/
theorem grid_eq_add_sum_triple_diff {Δt Δα Δβ : ℝ} {j l k : ℕ}
    (hΔt : Δt ≠ 0) (hΔα : Δα ≠ 0) (hΔβ : Δβ ≠ 0) (z : ℕ → ℕ → ℕ → X) :
    z j l k =
      z 0 l k +
        ∑ s ∈ Finset.Icc 1 j, Δt • gridTimeDiff3 Δt z s 0 k +
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
          (Δt * Δα) • gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n +
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
          (Δt * Δα * Δβ) •
            gridParamDiff Δβ
              (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r := by
  rw [eq_add_sum_gridTimeDiff3 hΔt z j l k]
  have h1 : ∀ s ∈ Finset.Icc 1 j,
      Δt • gridTimeDiff3 Δt z s l k =
        Δt • gridTimeDiff3 Δt z s 0 k +
          ∑ n ∈ Finset.Icc 1 l, (Δt * Δα) • gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n +
          ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
            (Δt * Δα * Δβ) •
              gridParamDiff Δβ
                (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r := by
    intro s _
    conv_lhs => rw [eq_add_sum_gridParamDiff hΔα (fun a ↦ gridTimeDiff3 Δt z s a k) l]
    rw [smul_add, Finset.smul_sum]
    have h2 : ∀ n ∈ Finset.Icc 1 l,
        Δt • (Δα • gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a k) n) =
          (Δt * Δα) • gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n +
            ∑ r ∈ Finset.Icc 1 k,
              (Δt * Δα * Δβ) •
                gridParamDiff Δβ
                  (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r := by
      intro n _
      conv_lhs =>
        rw [eq_add_sum_gridParamDiff hΔβ
          (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) k]
      rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, smul_smul]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul, smul_smul, mul_assoc]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, add_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

end GridDiffAlgebra

/-! ### 2. POD commutation and discrete Cauchy–Schwarz telescoping bounds -/

section GridPodCommutation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ}

theorem sub_podProject_gridTimeDiff (ϕ : Fin d → H) (Δt : ℕ → ℝ) (z : ℕ → ℕ → H) (s l : ℕ) :
    gridTimeDiff Δt z s l - podProject ϕ (gridTimeDiff Δt z s l) =
      gridTimeDiff Δt (fun a b ↦ z a b - podProject ϕ (z a b)) s l := by
  simp only [gridTimeDiff_def, podProject_smul, podProject_sub, ← smul_sub]
  congr 1; abel

theorem sub_podProject_gridParamDiff (ϕ : Fin d → H) (Δα : ℝ) (w : ℕ → H) (n : ℕ) :
    gridParamDiff Δα w n - podProject ϕ (gridParamDiff Δα w n) =
      gridParamDiff Δα (fun k ↦ w k - podProject ϕ (w k)) n := by
  simp only [gridParamDiff_def, podProject_smul, podProject_sub, ← smul_sub]
  congr 1; abel

theorem sub_podProject_gridTimeDiff3 (ϕ : Fin d → H) (Δt : ℝ) (z : ℕ → ℕ → ℕ → H)
    (s n r : ℕ) :
    gridTimeDiff3 Δt z s n r - podProject ϕ (gridTimeDiff3 Δt z s n r) =
      gridTimeDiff3 Δt (fun a b c ↦ z a b c - podProject ϕ (z a b c)) s n r := by
  simp only [gridTimeDiff3_def, podProject_smul, podProject_sub, ← smul_sub]
  congr 1; abel

end GridPodCommutation

section GridNormBounds

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma sum_Icc_mul_sq_le {j : ℕ} {δ : ℝ} (f : ℕ → ℝ) :
    (∑ s ∈ Finset.Icc 1 j, δ * f s) ^ 2 ≤
      ((j : ℝ) * δ) * ∑ s ∈ Finset.Icc 1 j, δ * f s ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 j) (f := f)
  have hcard : ((Finset.Icc 1 j).card : ℝ) = (j : ℝ) := by simp
  rw [← Finset.mul_sum, mul_pow, ← hcard]
  calc δ ^ 2 * (∑ s ∈ Finset.Icc 1 j, f s) ^ 2
      ≤ δ ^ 2 * ((Finset.Icc 1 j).card * ∑ s ∈ Finset.Icc 1 j, f s ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
    _ = ((Finset.Icc 1 j).card * δ) * ∑ s ∈ Finset.Icc 1 j, δ * f s ^ 2 := by
        rw [← mul_assoc, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma sum2_Icc_mul_sq_le {j l : ℕ} {δ₁ δ₂ : ℝ} (f : ℕ → ℕ → ℝ) :
    (∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, (δ₁ * δ₂) * f s n) ^ 2 ≤
      ((j : ℝ) * δ₁) * ((l : ℝ) * δ₂) *
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, δ₁ * δ₂ * f s n ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 j ×ˢ Finset.Icc 1 l)
    (f := fun p ↦ f p.1 p.2)
  have hcard : ((Finset.Icc 1 j ×ˢ Finset.Icc 1 l).card : ℝ) = (j : ℝ) * (l : ℝ) := by simp
  have heq : ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, (δ₁ * δ₂) * f s n =
      (δ₁ * δ₂) * ∑ p ∈ Finset.Icc 1 j ×ˢ Finset.Icc 1 l, f p.1 p.2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum]
  have hsub : ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, δ₁ * δ₂ * f s n ^ 2 =
      (δ₁ * δ₂) * ∑ p ∈ Finset.Icc 1 j ×ˢ Finset.Icc 1 l, f p.1 p.2 ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum]
  rw [heq, mul_pow, hsub]
  calc (δ₁ * δ₂) ^ 2 * (∑ p ∈ Finset.Icc 1 j ×ˢ Finset.Icc 1 l, f p.1 p.2) ^ 2
      ≤ (δ₁ * δ₂) ^ 2 * (((Finset.Icc 1 j ×ˢ Finset.Icc 1 l).card : ℝ) *
          ∑ p ∈ Finset.Icc 1 j ×ˢ Finset.Icc 1 l, f p.1 p.2 ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((j : ℝ) * δ₁) * ((l : ℝ) * δ₂) *
          ((δ₁ * δ₂) * ∑ p ∈ Finset.Icc 1 j ×ˢ Finset.Icc 1 l, f p.1 p.2 ^ 2) := by
        rw [hcard]; ring

private lemma sum3_Icc_mul_sq_le {j l k : ℕ} {δ₁ δ₂ δ₃ : ℝ} (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
        (δ₁ * δ₂ * δ₃) * f s n r) ^ 2 ≤
      ((j : ℝ) * δ₁) * ((l : ℝ) * δ₂) * ((k : ℝ) * δ₃) *
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
          δ₁ * δ₂ * δ₃ * f s n r ^ 2 := by
  let S3 := Finset.Icc 1 j ×ˢ (Finset.Icc 1 l ×ˢ Finset.Icc 1 k)
  have hcs := sq_sum_le_card_mul_sum_sq (s := S3) (f := fun q ↦ f q.1 q.2.1 q.2.2)
  have hcard : (S3.card : ℝ) = (j : ℝ) * ((l : ℝ) * (k : ℝ)) := by simp [S3]
  have heq : ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
        (δ₁ * δ₂ * δ₃) * f s n r =
      (δ₁ * δ₂ * δ₃) * ∑ q ∈ S3, f q.1 q.2.1 q.2.2 := by
    simp only [S3, Finset.sum_product, Finset.mul_sum]
  have hsub : ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
        δ₁ * δ₂ * δ₃ * f s n r ^ 2 =
      (δ₁ * δ₂ * δ₃) * ∑ q ∈ S3, f q.1 q.2.1 q.2.2 ^ 2 := by
    simp only [S3, Finset.sum_product, Finset.mul_sum]
  rw [heq, mul_pow, hsub]
  calc (δ₁ * δ₂ * δ₃) ^ 2 * (∑ q ∈ S3, f q.1 q.2.1 q.2.2) ^ 2
      ≤ (δ₁ * δ₂ * δ₃) ^ 2 * ((S3.card : ℝ) * ∑ q ∈ S3, f q.1 q.2.1 q.2.2 ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((j : ℝ) * δ₁) * ((l : ℝ) * δ₂) * ((k : ℝ) * δ₃) *
          ((δ₁ * δ₂ * δ₃) * ∑ q ∈ S3, f q.1 q.2.1 q.2.2 ^ 2) := by
        rw [hcard]; ring

/-- Two-parameter discrete Cauchy–Schwarz telescoping bound: bounds `‖z j l‖ ^ 2` by the initial
value `‖z 0 l‖ ^ 2`, the `l = 0` time-difference energy, and the mixed difference energy without
assuming `D^α D^t = D^t D^α`. -/
theorem norm_sq_grid_le_double_diff {Δt : ℕ → ℝ} {Δα : ℝ} {j l : ℕ}
    (hΔt : 0 < Δt l) (hΔα : 0 < Δα) (z : ℕ → ℕ → X) :
    ‖z j l‖ ^ 2 ≤
      3 * ‖z 0 l‖ ^ 2 +
        3 * ((j : ℝ) * Δt l) * ∑ s ∈ Finset.Icc 1 j, Δt l * ‖gridTimeDiff Δt z s 0‖ ^ 2 +
        3 * ((j : ℝ) * Δt l) * ((l : ℝ) * Δα) *
          ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
            Δt l * Δα * ‖gridParamDiff Δα (gridTimeDiff Δt z s) n‖ ^ 2 := by
  let A : ℝ := ‖z 0 l‖
  let B : ℝ := ∑ s ∈ Finset.Icc 1 j, Δt l * ‖gridTimeDiff Δt z s 0‖
  let C : ℝ := ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
    (Δt l * Δα) * ‖gridParamDiff Δα (gridTimeDiff Δt z s) n‖
  have htri : ‖z j l‖ ≤ A + B + C := by
    calc ‖z j l‖
        = ‖z 0 l + ∑ s ∈ Finset.Icc 1 j, Δt l • gridTimeDiff Δt z s 0 +
            ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
              (Δt l * Δα) • gridParamDiff Δα (gridTimeDiff Δt z s) n‖ := by
          rw [grid_eq_add_sum_double_diff hΔt.ne' hΔα.ne' z]
      _ ≤ ‖z 0 l + ∑ s ∈ Finset.Icc 1 j, Δt l • gridTimeDiff Δt z s 0‖ +
            ‖∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
              (Δt l * Δα) • gridParamDiff Δα (gridTimeDiff Δt z s) n‖ := norm_add_le _ _
      _ ≤ A + ‖∑ s ∈ Finset.Icc 1 j, Δt l • gridTimeDiff Δt z s 0‖ +
            ‖∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
              (Δt l * Δα) • gridParamDiff Δα (gridTimeDiff Δt z s) n‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ A + B + C := by
          refine add_le_add (add_le_add le_rfl ?_) ?_
          · refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg hΔt.le]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg (mul_pos hΔt hΔα).le]
  have h1 : ‖z j l‖ ^ 2 ≤ (A + B + C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq : ‖z j l‖ ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 + 3 * C ^ 2 := by
    nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
  have hB := sum_Icc_mul_sq_le (j := j) (δ := Δt l) (fun s ↦ ‖gridTimeDiff Δt z s 0‖)
  have hC := sum2_Icc_mul_sq_le (j := j) (l := l) (δ₁ := Δt l) (δ₂ := Δα)
    (fun s n ↦ ‖gridParamDiff Δα (gridTimeDiff Δt z s) n‖)
  nlinarith

/-- Three-index discrete Cauchy–Schwarz telescoping bound: bounds `‖z j l k‖ ^ 2` by the initial
value `‖z 0 l k‖ ^ 2` and the step-weighted first-, second-, and third-order difference energies
over `Finset.Icc 1 j`, `Finset.Icc 1 l`, and `Finset.Icc 1 k`. -/
theorem norm_sq_grid_le_triple_diff {Δt Δα Δβ : ℝ} {j l k : ℕ}
    (hΔt : 0 < Δt) (hΔα : 0 < Δα) (hΔβ : 0 < Δβ) (z : ℕ → ℕ → ℕ → X) :
    ‖z j l k‖ ^ 2 ≤
      4 * ‖z 0 l k‖ ^ 2 +
        4 * ((j : ℝ) * Δt) * ∑ s ∈ Finset.Icc 1 j, Δt * ‖gridTimeDiff3 Δt z s 0 k‖ ^ 2 +
        4 * ((j : ℝ) * Δt) * ((l : ℝ) * Δα) *
          ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
            Δt * Δα * ‖gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n‖ ^ 2 +
        4 * ((j : ℝ) * Δt) * ((l : ℝ) * Δα) * ((k : ℝ) * Δβ) *
          ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
            Δt * Δα * Δβ *
              ‖gridParamDiff Δβ
                (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r‖ ^ 2 := by
  let A : ℝ := ‖z 0 l k‖
  let B : ℝ := ∑ s ∈ Finset.Icc 1 j, Δt * ‖gridTimeDiff3 Δt z s 0 k‖
  let C : ℝ := ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
    (Δt * Δα) * ‖gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n‖
  let D : ℝ := ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
    (Δt * Δα * Δβ) *
      ‖gridParamDiff Δβ (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r‖
  have htri : ‖z j l k‖ ≤ A + B + C + D := by
    calc ‖z j l k‖
        = ‖z 0 l k + ∑ s ∈ Finset.Icc 1 j, Δt • gridTimeDiff3 Δt z s 0 k +
            ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
              (Δt * Δα) • gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n +
            ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
              (Δt * Δα * Δβ) •
                gridParamDiff Δβ
                  (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r‖ := by
          rw [grid_eq_add_sum_triple_diff hΔt.ne' hΔα.ne' hΔβ.ne' z]
      _ ≤ ‖z 0 l k + ∑ s ∈ Finset.Icc 1 j, Δt • gridTimeDiff3 Δt z s 0 k +
            ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
              (Δt * Δα) • gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n‖ +
            ‖∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
              (Δt * Δα * Δβ) •
                gridParamDiff Δβ
                  (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r‖ :=
          norm_add_le _ _
      _ ≤ A + ‖∑ s ∈ Finset.Icc 1 j, Δt • gridTimeDiff3 Δt z s 0 k‖ +
            ‖∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l,
              (Δt * Δα) • gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n‖ +
            ‖∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
              (Δt * Δα * Δβ) •
                gridParamDiff Δβ
                  (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r‖ :=
          add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl
      _ ≤ A + B + C + D := by
          refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
          · refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg hΔt.le]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg (mul_pos hΔt hΔα).le]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg (mul_pos (mul_pos hΔt hΔα) hΔβ).le]
  have h1 : ‖z j l k‖ ^ 2 ≤ (A + B + C + D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq : ‖z j l k‖ ^ 2 ≤ 4 * A ^ 2 + 4 * B ^ 2 + 4 * C ^ 2 + 4 * D ^ 2 := by
    nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (A - D),
      sq_nonneg (B - C), sq_nonneg (B - D), sq_nonneg (C - D)]
  have hB := sum_Icc_mul_sq_le (j := j) (δ := Δt) (fun s ↦ ‖gridTimeDiff3 Δt z s 0 k‖)
  have hC := sum2_Icc_mul_sq_le (j := j) (l := l) (δ₁ := Δt) (δ₂ := Δα)
    (fun s n ↦ ‖gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n‖)
  have hD := sum3_Icc_mul_sq_le (j := j) (l := l) (k := k) (δ₁ := Δt) (δ₂ := Δα) (δ₃ := Δβ)
    (fun s n r ↦ ‖gridParamDiff Δβ
      (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r‖)
  nlinarith

end GridNormBounds

/-! ### 3. Pointwise grid projection bounds from correlation tails -/

section GridPodBounds

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma step_le_two_mul_div_succ {M : ℕ} {Δ X : ℝ}
    (hM : 1 ≤ M) (hΔ : 0 ≤ Δ) (hbd : (M : ℝ) * Δ ≤ X) :
    Δ ≤ 2 * X / (M + 1 : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  have hMge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hinv : (M : ℝ)⁻¹ ≤ 2 / (M + 1 : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hMpos hM1pos]; linarith
  have hX : 0 ≤ X := le_trans (mul_nonneg hMpos.le hΔ) hbd
  have hΔle : Δ ≤ X / M := (le_div_iff₀' hMpos).mpr hbd
  calc Δ ≤ X * (M : ℝ)⁻¹ := by rwa [← div_eq_mul_inv]
    _ ≤ X * (2 / (M + 1 : ℝ)) := mul_le_mul_of_nonneg_left hinv hX
    _ = 2 * X / (M + 1 : ℝ) := by ring

private lemma step_sq_le_two_sq_div {M j : ℕ} {Δ X : ℝ}
    (hM : 1 ≤ M) (hj : j ≤ M) (hΔ : 0 ≤ Δ) (hbd : (M : ℝ) * Δ ≤ X) :
    ((j : ℝ) * Δ) * Δ ≤ 2 * X ^ 2 * (M + 1 : ℝ)⁻¹ := by
  have hX : 0 ≤ X := le_trans (mul_nonneg (Nat.cast_nonneg M) hΔ) hbd
  have hjX : (j : ℝ) * Δ ≤ X :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔ) hbd
  exact (mul_le_mul hjX (step_le_two_mul_div_succ hM hΔ hbd) hΔ hX).trans_eq (by ring)

private lemma term1_bound {c K : ℝ} {M j : ℕ} {Δ X : ℝ} {f g : ℕ → ℝ}
    (hc : 0 ≤ c) (hM : 1 ≤ M) (hj : j ≤ M) (hΔ : 0 ≤ Δ) (hbd : (M : ℝ) * Δ ≤ X)
    (hK : 2 * X ^ 2 ≤ K) (hf : ∀ s, 0 ≤ f s) (hfg : ∀ s, f s ≤ g s) :
    c * ((j : ℝ) * Δ) * ∑ s ∈ Finset.Icc 1 j, Δ * f s ≤
      c * K * ((M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M, g s) := by
  have hsum_le : ∑ s ∈ Finset.Icc 1 j, f s ≤ ∑ s ∈ Finset.Icc 1 M, g s :=
    (Finset.sum_le_sum fun s _ ↦ hfg s).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj)
        fun s _ _ ↦ (hf s).trans (hfg s))
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 j, f s := Finset.sum_nonneg fun s _ ↦ hf s
  have hstep := step_sq_le_two_sq_div hM hj hΔ hbd
  calc c * ((j : ℝ) * Δ) * ∑ s ∈ Finset.Icc 1 j, Δ * f s
      = c * (((j : ℝ) * Δ) * Δ) * ∑ s ∈ Finset.Icc 1 j, f s := by
        rw [← Finset.mul_sum]; ring
    _ ≤ c * (2 * X ^ 2 * (M + 1 : ℝ)⁻¹) * ∑ s ∈ Finset.Icc 1 j, f s := by gcongr
    _ ≤ c * (2 * X ^ 2 * (M + 1 : ℝ)⁻¹) * ∑ s ∈ Finset.Icc 1 M, g s := by gcongr
    _ = c * (2 * X ^ 2) * ((M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M, g s) := by ring
    _ ≤ c * K * ((M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M, g s) := by
        gcongr; exact mul_nonneg (inv_nonneg.mpr (by positivity)) (hsum_nn.trans hsum_le)

private lemma term2_bound {c K : ℝ} {M L j l : ℕ} {Δ₁ Δ₂ X : ℝ} {f g : ℕ → ℕ → ℝ}
    (hc : 0 ≤ c) (hM : 1 ≤ M) (hL : 1 ≤ L) (hj : j ≤ M) (hl : l ≤ L)
    (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) (hbd : (M : ℝ) * Δ₁ ≤ X)
    (hK : 4 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 ≤ K) (hf : ∀ s n, 0 ≤ f s n)
    (hfg : ∀ s n, f s n = g s n) :
    c * ((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) *
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, Δ₁ * Δ₂ * f s n ≤
      c * K * (((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ *
        ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, g s n) := by
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, f s n :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _
  have hsum_le : ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, f s n ≤
      ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, f s n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj)
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _).trans
      (Finset.sum_le_sum fun _ _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hl)
          fun _ _ _ ↦ hf _ _)
  have hsum_eq : ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, f s n =
      ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, g s n :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun n _ ↦ hfg s n
  have h1 := step_sq_le_two_sq_div hM hj hΔ₁ hbd
  have h2 := step_sq_le_two_sq_div (X := (L : ℝ) * Δ₂) hL hl hΔ₂ le_rfl
  have hcoeff : ((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) * (Δ₁ * Δ₂) ≤
      4 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ := by
    calc ((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) * (Δ₁ * Δ₂)
        = (((j : ℝ) * Δ₁) * Δ₁) * (((l : ℝ) * Δ₂) * Δ₂) := by ring
      _ ≤ (2 * X ^ 2 * (M + 1 : ℝ)⁻¹) * (2 * ((L : ℝ) * Δ₂) ^ 2 * (L + 1 : ℝ)⁻¹) :=
          mul_le_mul h1 h2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg l) hΔ₂) hΔ₂) (by positivity)
      _ = 4 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ := by
          rw [mul_inv]; ring
  have hfact : ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, Δ₁ * Δ₂ * f s n =
      (Δ₁ * Δ₂) * ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, f s n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum]
  calc c * ((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) *
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, Δ₁ * Δ₂ * f s n
      = c * (((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) * (Δ₁ * Δ₂)) *
          ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, f s n := by rw [hfact]; ring
    _ ≤ c * (4 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹) *
          ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, f s n := by gcongr
    _ ≤ c * (4 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹) *
          ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, g s n := by rw [← hsum_eq]; gcongr
    _ = c * (4 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2) * (((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ *
          ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, g s n) := by ring
    _ ≤ c * K * (((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ *
          ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, g s n) := by
        gcongr; exact mul_nonneg (inv_nonneg.mpr (by positivity)) (hsum_eq ▸ hsum_nn.trans hsum_le)

private lemma term3_bound {c K : ℝ} {M L S j l k : ℕ} {Δ₁ Δ₂ Δ₃ X : ℝ} {f g : ℕ → ℕ → ℕ → ℝ}
    (hc : 0 ≤ c) (hM : 1 ≤ M) (hL : 1 ≤ L) (hS : 1 ≤ S) (hj : j ≤ M) (hl : l ≤ L) (hk : k ≤ S)
    (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) (hΔ₃ : 0 ≤ Δ₃) (hbd : (M : ℝ) * Δ₁ ≤ X)
    (hK : 8 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((S : ℝ) * Δ₃) ^ 2 ≤ K)
    (hf : ∀ s n r, 0 ≤ f s n r) (hfg : ∀ s n r, f s n r = g s n r) :
    c * ((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) * ((k : ℝ) * Δ₃) *
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
          Δ₁ * Δ₂ * Δ₃ * f s n r ≤
      c * K * (((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹ *
        ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 S, g s n r) := by
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k, f s n r :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _ _
  have hsum_le :
      ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k, f s n r ≤
        ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 S, f s n r := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj)
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _ _).trans ?_
    refine Finset.sum_le_sum fun _ _ ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hl)
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _ _).trans ?_
    exact Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk) fun _ _ _ ↦ hf _ _ _
  have hsum_eq : ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 S, f s n r =
      ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 S, g s n r :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun r _ ↦ hfg s n r
  have h1 := step_sq_le_two_sq_div hM hj hΔ₁ hbd
  have h2 := step_sq_le_two_sq_div (X := (L : ℝ) * Δ₂) hL hl hΔ₂ le_rfl
  have h3 := step_sq_le_two_sq_div (X := (S : ℝ) * Δ₃) hS hk hΔ₃ le_rfl
  have h12 : (((j : ℝ) * Δ₁) * Δ₁) * (((l : ℝ) * Δ₂) * Δ₂) ≤
      (2 * X ^ 2 * (M + 1 : ℝ)⁻¹) * (2 * ((L : ℝ) * Δ₂) ^ 2 * (L + 1 : ℝ)⁻¹) :=
    mul_le_mul h1 h2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg l) hΔ₂) hΔ₂) (by positivity)
  have hcoeff : ((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) * ((k : ℝ) * Δ₃) * (Δ₁ * Δ₂ * Δ₃) ≤
      8 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((S : ℝ) * Δ₃) ^ 2 *
        ((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹ := by
    calc ((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) * ((k : ℝ) * Δ₃) * (Δ₁ * Δ₂ * Δ₃)
        = ((((j : ℝ) * Δ₁) * Δ₁) * (((l : ℝ) * Δ₂) * Δ₂)) * (((k : ℝ) * Δ₃) * Δ₃) := by ring
      _ ≤ ((2 * X ^ 2 * (M + 1 : ℝ)⁻¹) * (2 * ((L : ℝ) * Δ₂) ^ 2 * (L + 1 : ℝ)⁻¹)) *
            (2 * ((S : ℝ) * Δ₃) ^ 2 * (S + 1 : ℝ)⁻¹) :=
          mul_le_mul h12 h3 (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hΔ₃) hΔ₃) (by positivity)
      _ = 8 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((S : ℝ) * Δ₃) ^ 2 *
            ((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹ := by
          rw [mul_inv, mul_inv]; ring
  have hfact : ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
        Δ₁ * Δ₂ * Δ₃ * f s n r =
      (Δ₁ * Δ₂ * Δ₃) *
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k, f s n r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Finset.mul_sum]
  calc c * ((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) * ((k : ℝ) * Δ₃) *
        ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k,
          Δ₁ * Δ₂ * Δ₃ * f s n r
      = c * (((j : ℝ) * Δ₁) * ((l : ℝ) * Δ₂) * ((k : ℝ) * Δ₃) * (Δ₁ * Δ₂ * Δ₃)) *
          ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k, f s n r := by
        rw [hfact]; ring
    _ ≤ c * (8 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((S : ℝ) * Δ₃) ^ 2 *
            ((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹) *
          ∑ s ∈ Finset.Icc 1 j, ∑ n ∈ Finset.Icc 1 l, ∑ r ∈ Finset.Icc 1 k, f s n r := by gcongr
    _ ≤ c * (8 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((S : ℝ) * Δ₃) ^ 2 *
            ((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹) *
          ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 S, g s n r := by
        rw [← hsum_eq]; gcongr
    _ = c * (8 * X ^ 2 * ((L : ℝ) * Δ₂) ^ 2 * ((S : ℝ) * Δ₃) ^ 2) *
          (((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹ *
            ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 S, g s n r) := by ring
    _ ≤ c * K * (((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹ *
          ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 S, g s n r) := by
        gcongr; exact mul_nonneg (inv_nonneg.mpr (by positivity)) (hsum_eq ▸ hsum_nn.trans hsum_le)

/-- Pointwise grid POD projection bound in the one-parameter setting: controls
`‖z j l - podProject ϕ (z j l)‖ ^ 2` uniformly over `0 ≤ j ≤ M` and `0 ≤ l ≤ L` by
`3 * max 1 (max (2 * T_max ^ 2) (4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2)) * tail`, without assuming
commutativity of the time and parameter difference operators. -/
theorem norm_sq_sub_podProject_grid_le_two_param {r M L j l : ℕ} {T_max Δα tail : ℝ}
    {Δt : ℕ → ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) (hΔt_pos : 0 < Δt l)
    (hΔt_bd : (M : ℝ) * Δt l ≤ T_max) (hΔα : 0 < Δα) (hj : j ≤ M) (hl : l ≤ L)
    (ϕ : Fin r → V) (z : ℕ → ℕ → V)
    (h_tail :
      ∑ l' ∈ Finset.Icc 0 L, ‖z 0 l' - podProject ϕ (z 0 l')‖ ^ 2 +
        (M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M,
          ‖gridTimeDiff Δt z s 0 - podProject ϕ (gridTimeDiff Δt z s 0)‖ ^ 2 +
        ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L,
          ‖gridParamDiff Δα (gridTimeDiff Δt z s) n -
            podProject ϕ (gridParamDiff Δα (gridTimeDiff Δt z s) n)‖ ^ 2 ≤ tail) :
    ‖z j l - podProject ϕ (z j l)‖ ^ 2 ≤
      3 * max 1 (max (2 * T_max ^ 2) (4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2)) * tail := by
  let w : ℕ → ℕ → V := fun a b ↦ z a b - podProject ϕ (z a b)
  let K : ℝ := max 1 (max (2 * T_max ^ 2) (4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 2 * T_max ^ 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2 ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hKpos : 0 ≤ 3 * K := by linarith
  have hbase := norm_sq_grid_le_double_diff hΔt_pos hΔα w (j := j) (l := l)
  have hS0 : ‖w 0 l‖ ^ 2 ≤ ∑ l' ∈ Finset.Icc 0 L, ‖w 0 l'‖ ^ 2 :=
    Finset.single_le_sum (f := fun l' ↦ ‖w 0 l'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hl⟩)
  have hterm1 : 3 * ‖w 0 l‖ ^ 2 ≤ 3 * K * ∑ l' ∈ Finset.Icc 0 L, ‖w 0 l'‖ ^ 2 := by
    have hsum0 : 0 ≤ ∑ l' ∈ Finset.Icc 0 L, ‖w 0 l'‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hw1 : ∀ s, gridTimeDiff Δt w s 0 =
      gridTimeDiff Δt z s 0 - podProject ϕ (gridTimeDiff Δt z s 0) :=
    fun s ↦ (sub_podProject_gridTimeDiff ϕ Δt z s 0).symm
  have hterm2 := term1_bound (c := 3) (by norm_num) hM hj hΔt_pos.le hΔt_bd hK2
    (f := fun s ↦ ‖gridTimeDiff Δt w s 0‖ ^ 2)
    (g := fun s ↦ ‖gridTimeDiff Δt z s 0 - podProject ϕ (gridTimeDiff Δt z s 0)‖ ^ 2)
    (fun _ ↦ sq_nonneg _) (fun s ↦ by rw [hw1 s])
  have hw2 : ∀ s n, gridParamDiff Δα (gridTimeDiff Δt w s) n =
      gridParamDiff Δα (gridTimeDiff Δt z s) n -
        podProject ϕ (gridParamDiff Δα (gridTimeDiff Δt z s) n) := by
    intro s n
    have hfn : gridTimeDiff Δt w s =
        fun n' ↦ gridTimeDiff Δt z s n' - podProject ϕ (gridTimeDiff Δt z s n') := by
      ext n'; exact (sub_podProject_gridTimeDiff ϕ Δt z s n').symm
    rw [hfn, ← sub_podProject_gridParamDiff]
  have hterm3 := term2_bound (c := 3) (by norm_num) hM hL hj hl hΔt_pos.le hΔα.le hΔt_bd hK3
    (f := fun s n ↦ ‖gridParamDiff Δα (gridTimeDiff Δt w s) n‖ ^ 2)
    (g := fun s n ↦ ‖gridParamDiff Δα (gridTimeDiff Δt z s) n -
      podProject ϕ (gridParamDiff Δα (gridTimeDiff Δt z s) n)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun s n ↦ by rw [hw2 s n])
  change ‖w j l‖ ^ 2 ≤ 3 * K * tail
  calc ‖w j l‖ ^ 2
      ≤ 3 * K * (∑ l' ∈ Finset.Icc 0 L, ‖w 0 l'‖ ^ 2 +
          (M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M,
            ‖gridTimeDiff Δt z s 0 - podProject ϕ (gridTimeDiff Δt z s 0)‖ ^ 2 +
          ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L,
            ‖gridParamDiff Δα (gridTimeDiff Δt z s) n -
              podProject ϕ (gridParamDiff Δα (gridTimeDiff Δt z s) n)‖ ^ 2) := by
        linarith
    _ ≤ 3 * K * tail := mul_le_mul_of_nonneg_left h_tail hKpos

/-- Bounded-operator pushforward of `norm_sq_sub_podProject_grid_le_two_param` along
`ι : V →L[ℝ] H` with `∀ v, ‖ι v‖ ≤ C_p * ‖v‖`. -/
theorem norm_sq_map_sub_podProject_grid_le_two_param {r M L j l : ℕ} {T_max Δα C_p tail : ℝ}
    {Δt : ℕ → ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) (hΔt_pos : 0 < Δt l)
    (hΔt_bd : (M : ℝ) * Δt l ≤ T_max) (hΔα : 0 < Δα) (hj : j ≤ M) (hl : l ≤ L)
    (ι : V →L[ℝ] H) (hι : ∀ v : V, ‖ι v‖ ≤ C_p * ‖v‖) (ϕ : Fin r → V) (z : ℕ → ℕ → V)
    (h_tail :
      ∑ l' ∈ Finset.Icc 0 L, ‖z 0 l' - podProject ϕ (z 0 l')‖ ^ 2 +
        (M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M,
          ‖gridTimeDiff Δt z s 0 - podProject ϕ (gridTimeDiff Δt z s 0)‖ ^ 2 +
        ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L,
          ‖gridParamDiff Δα (gridTimeDiff Δt z s) n -
            podProject ϕ (gridParamDiff Δα (gridTimeDiff Δt z s) n)‖ ^ 2 ≤ tail) :
    ‖ι (z j l - podProject ϕ (z j l))‖ ^ 2 ≤
      C_p ^ 2 *
        (3 * max 1 (max (2 * T_max ^ 2) (4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2)) * tail) := by
  have h1 : ‖ι (z j l - podProject ϕ (z j l))‖ ^ 2 ≤
      C_p ^ 2 * ‖z j l - podProject ϕ (z j l)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hι _) 2).trans_eq (by ring)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (norm_sq_sub_podProject_grid_le_two_param hM hL hΔt_pos hΔt_bd hΔα hj hl ϕ z h_tail)
    (sq_nonneg C_p))

/-- Pointwise grid POD projection bound in the two-parameter setting: controls
`‖z j l k - podProject ϕ (z j l k)‖ ^ 2` uniformly over `0 ≤ j ≤ M`, `0 ≤ l ≤ L`, and
`0 ≤ k ≤ S` by the four-term correlation tail scaled by `4` and the maximum of `1`,
`2 * T_max ^ 2`, `4 * T_max ^ 2 * (L * Δα) ^ 2`, and
`8 * T_max ^ 2 * (L * Δα) ^ 2 * (S * Δβ) ^ 2`. -/
theorem norm_sq_sub_podProject_grid_le_three_param {r M L S j l k : ℕ}
    {T_max Δt Δα Δβ tail : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) (hS : 1 ≤ S)
    (hΔt_pos : 0 < Δt) (hΔt_bd : (M : ℝ) * Δt ≤ T_max) (hΔα : 0 < Δα) (hΔβ : 0 < Δβ)
    (hj : j ≤ M) (hl : l ≤ L) (hk : k ≤ S) (ϕ : Fin r → V) (z : ℕ → ℕ → ℕ → V)
    (h_tail :
      ∑ l' ∈ Finset.Icc 0 L, ∑ k' ∈ Finset.Icc 0 S,
        ‖z 0 l' k' - podProject ϕ (z 0 l' k')‖ ^ 2 +
      (M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ k' ∈ Finset.Icc 0 S,
        ‖gridTimeDiff3 Δt z s 0 k' - podProject ϕ (gridTimeDiff3 Δt z s 0 k')‖ ^ 2 +
      ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L,
        ‖gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n -
          podProject ϕ (gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n)‖ ^ 2 +
      ((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹ *
        ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r' ∈ Finset.Icc 1 S,
          ‖gridParamDiff Δβ (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r' -
            podProject ϕ
              (gridParamDiff Δβ
                (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r')‖ ^ 2 ≤
        tail) :
    ‖z j l k - podProject ϕ (z j l k)‖ ^ 2 ≤
      4 * max 1 (max (2 * T_max ^ 2) (max (4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2)
        (8 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2 * ((S : ℝ) * Δβ) ^ 2))) * tail := by
  let w : ℕ → ℕ → ℕ → V := fun a b c ↦ z a b c - podProject ϕ (z a b c)
  let K : ℝ := max 1 (max (2 * T_max ^ 2) (max (4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2)
    (8 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2 * ((S : ℝ) * Δβ) ^ 2)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 2 * T_max ^ 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2 ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK4 : 8 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2 * ((S : ℝ) * Δβ) ^ 2 ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKpos : 0 ≤ 4 * K := by linarith
  have hbase := norm_sq_grid_le_triple_diff hΔt_pos hΔα hΔβ w (j := j) (l := l) (k := k)
  have hS0 : ‖w 0 l k‖ ^ 2 ≤ ∑ l' ∈ Finset.Icc 0 L, ∑ k' ∈ Finset.Icc 0 S, ‖w 0 l' k'‖ ^ 2 :=
    (Finset.single_le_sum (f := fun k' ↦ ‖w 0 l k'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩)).trans
      (Finset.single_le_sum (f := fun l' ↦ ∑ k' ∈ Finset.Icc 0 S, ‖w 0 l' k'‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hl⟩))
  have hterm1 : 4 * ‖w 0 l k‖ ^ 2 ≤
      4 * K * ∑ l' ∈ Finset.Icc 0 L, ∑ k' ∈ Finset.Icc 0 S, ‖w 0 l' k'‖ ^ 2 := by
    have hsum0 : 0 ≤ ∑ l' ∈ Finset.Icc 0 L, ∑ k' ∈ Finset.Icc 0 S, ‖w 0 l' k'‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hw1 : ∀ s k', gridTimeDiff3 Δt w s 0 k' =
      gridTimeDiff3 Δt z s 0 k' - podProject ϕ (gridTimeDiff3 Δt z s 0 k') :=
    fun s k' ↦ (sub_podProject_gridTimeDiff3 ϕ Δt z s 0 k').symm
  have hterm2 := term1_bound (c := 4) (by norm_num) hM hj hΔt_pos.le hΔt_bd hK2
    (f := fun s ↦ ‖gridTimeDiff3 Δt w s 0 k‖ ^ 2)
    (g := fun s ↦ ∑ k' ∈ Finset.Icc 0 S,
      ‖gridTimeDiff3 Δt z s 0 k' - podProject ϕ (gridTimeDiff3 Δt z s 0 k')‖ ^ 2)
    (fun _ ↦ sq_nonneg _)
    (fun s ↦ by
      rw [hw1 s k]
      exact Finset.single_le_sum
        (f := fun k' ↦ ‖gridTimeDiff3 Δt z s 0 k' - podProject ϕ (gridTimeDiff3 Δt z s 0 k')‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩))
  have hw2 : ∀ s n, gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt w s a 0) n =
      gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n -
        podProject ϕ (gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n) := by
    intro s n
    have hfn : (fun a ↦ gridTimeDiff3 Δt w s a 0) =
        fun a ↦ gridTimeDiff3 Δt z s a 0 - podProject ϕ (gridTimeDiff3 Δt z s a 0) := by
      ext a; exact (sub_podProject_gridTimeDiff3 ϕ Δt z s a 0).symm
    rw [hfn, ← sub_podProject_gridParamDiff]
  have hterm3 := term2_bound (c := 4) (by norm_num) hM hL hj hl hΔt_pos.le hΔα.le hΔt_bd hK3
    (f := fun s n ↦ ‖gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt w s a 0) n‖ ^ 2)
    (g := fun s n ↦ ‖gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n -
      podProject ϕ (gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun s n ↦ by rw [hw2 s n])
  have hw3 : ∀ s n r',
      gridParamDiff Δβ (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt w s a b) n) r' =
        gridParamDiff Δβ (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r' -
          podProject ϕ
            (gridParamDiff Δβ
              (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r') := by
    intro s n r'
    have hfn1 : ∀ b, (fun a ↦ gridTimeDiff3 Δt w s a b) =
        fun a ↦ gridTimeDiff3 Δt z s a b - podProject ϕ (gridTimeDiff3 Δt z s a b) := fun b ↦ by
      ext a; exact (sub_podProject_gridTimeDiff3 ϕ Δt z s a b).symm
    have hfn2 : (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt w s a b) n) =
        fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n -
          podProject ϕ (gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) := by
      ext b; rw [hfn1 b, ← sub_podProject_gridParamDiff]
    rw [hfn2, ← sub_podProject_gridParamDiff]
  have hterm4 := term3_bound (c := 4) (by norm_num) hM hL hS hj hl hk hΔt_pos.le hΔα.le hΔβ.le
    hΔt_bd hK4
    (f := fun s n r' ↦ ‖gridParamDiff Δβ
      (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt w s a b) n) r'‖ ^ 2)
    (g := fun s n r' ↦ ‖gridParamDiff Δβ
        (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r' -
      podProject ϕ
        (gridParamDiff Δβ
          (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r')‖ ^ 2)
    (fun _ _ _ ↦ sq_nonneg _) (fun s n r' ↦ by rw [hw3 s n r'])
  change ‖w j l k‖ ^ 2 ≤ 4 * K * tail
  calc ‖w j l k‖ ^ 2
      ≤ 4 * K * (∑ l' ∈ Finset.Icc 0 L, ∑ k' ∈ Finset.Icc 0 S, ‖w 0 l' k'‖ ^ 2 +
          (M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ k' ∈ Finset.Icc 0 S,
            ‖gridTimeDiff3 Δt z s 0 k' - podProject ϕ (gridTimeDiff3 Δt z s 0 k')‖ ^ 2 +
          ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L,
            ‖gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n -
              podProject ϕ (gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n)‖ ^ 2 +
          ((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹ *
            ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r' ∈ Finset.Icc 1 S,
              ‖gridParamDiff Δβ
                  (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r' -
                podProject ϕ
                  (gridParamDiff Δβ
                    (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r')‖ ^ 2) := by
        linarith
    _ ≤ 4 * K * tail := mul_le_mul_of_nonneg_left h_tail hKpos

/-- Bounded-operator pushforward of `norm_sq_sub_podProject_grid_le_three_param` along
`ι : V →L[ℝ] H` with `∀ v, ‖ι v‖ ≤ C_p * ‖v‖`. -/
theorem norm_sq_map_sub_podProject_grid_le_three_param {r M L S j l k : ℕ}
    {T_max Δt Δα Δβ C_p tail : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) (hS : 1 ≤ S)
    (hΔt_pos : 0 < Δt) (hΔt_bd : (M : ℝ) * Δt ≤ T_max) (hΔα : 0 < Δα) (hΔβ : 0 < Δβ)
    (hj : j ≤ M) (hl : l ≤ L) (hk : k ≤ S) (ι : V →L[ℝ] H) (hι : ∀ v : V, ‖ι v‖ ≤ C_p * ‖v‖)
    (ϕ : Fin r → V) (z : ℕ → ℕ → ℕ → V)
    (h_tail :
      ∑ l' ∈ Finset.Icc 0 L, ∑ k' ∈ Finset.Icc 0 S,
        ‖z 0 l' k' - podProject ϕ (z 0 l' k')‖ ^ 2 +
      (M + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ k' ∈ Finset.Icc 0 S,
        ‖gridTimeDiff3 Δt z s 0 k' - podProject ϕ (gridTimeDiff3 Δt z s 0 k')‖ ^ 2 +
      ((M + 1 : ℝ) * (L + 1 : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L,
        ‖gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n -
          podProject ϕ (gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a 0) n)‖ ^ 2 +
      ((M + 1 : ℝ) * (L + 1 : ℝ) * (S + 1 : ℝ))⁻¹ *
        ∑ s ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 L, ∑ r' ∈ Finset.Icc 1 S,
          ‖gridParamDiff Δβ (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r' -
            podProject ϕ
              (gridParamDiff Δβ
                (fun b ↦ gridParamDiff Δα (fun a ↦ gridTimeDiff3 Δt z s a b) n) r')‖ ^ 2 ≤
        tail) :
    ‖ι (z j l k - podProject ϕ (z j l k))‖ ^ 2 ≤
      C_p ^ 2 * (4 * max 1 (max (2 * T_max ^ 2) (max (4 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2)
        (8 * T_max ^ 2 * ((L : ℝ) * Δα) ^ 2 * ((S : ℝ) * Δβ) ^ 2))) * tail) := by
  have h1 : ‖ι (z j l k - podProject ϕ (z j l k))‖ ^ 2 ≤
      C_p ^ 2 * ‖z j l k - podProject ϕ (z j l k)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hι _) 2).trans_eq (by ring)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (norm_sq_sub_podProject_grid_le_three_param hM hL hS hΔt_pos hΔt_bd hΔα hΔβ hj hl hk ϕ z h_tail)
    (sq_nonneg C_p))

end GridPodBounds

end PaperLib.ReducedOrder
