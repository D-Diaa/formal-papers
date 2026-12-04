/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierProfiles
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockDisintegration

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Far-Field Tricomi Profile `farG` / `farPhi`

Constructs the far-field Tricomi profile
`farG w_L w_R S_far y y' y_s t = (1 / N) * ∑ r ∈ S_far, (y' r - y r) * K_{w_L, w_R}(y_s r, t)`
and its density-normalized version `farPhi = farG / stdSemicircleDensity`. Proves:
- `C³` derivative chains `hasDerivAt_farG_chain` and `hasDerivAt_farPhi_chain` on `(w_L, w_R)`,
- Logarithmic derivative bounds `farG_deriv_le_farGAbs` via `tricomiKernel_log_ratio_bounds`,
- Exact `continuumOp` identity `continuumOp_farPhi_eq` with explicit window-shift tail integrals,
- Uniform `L^∞` bound `farGAbs_le` via the `arctan` integral lemma and `sum_rigidityTol_le`
  (deduplicating the right-bulk sum by reflection via `tricomi_bulk_left_sum_le`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 1. Definitions and `C³` derivative chains -/

/-- Unweighted far-field Tricomi profile
`(1 / N) * ∑ r ∈ S_far, (y' r - y r) * K_{w_L, w_R}(y_s r, t)`. -/
def farG {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ r ∈ S_far, (y' r - y r) * tricomiKernel w_L w_R (y_s r) t

/-- Definitional expansion of `ProbabilityTheory.farG`. -/
theorem farG_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farG w_L w_R S_far y y' y_s t =
      (1 / (N : ℝ)) * ∑ r ∈ S_far, (y' r - y r) * tricomiKernel w_L w_R (y_s r) t := (rfl)

/-- Unsigned upper envelope of `farG`:
`(1 / N) * ∑ r ∈ S_far, |y' r - y r| * K_{w_L, w_R}(y_s r, t)`. -/
def farGAbs {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ r ∈ S_far, |y' r - y r| * tricomiKernel w_L w_R (y_s r) t

/-- Definitional expansion of `ProbabilityTheory.farGAbs`. -/
theorem farGAbs_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farGAbs w_L w_R S_far y y' y_s t =
      (1 / (N : ℝ)) * ∑ r ∈ S_far, |y' r - y r| * tricomiKernel w_L w_R (y_s r) t := (rfl)

/-- First derivative of `farG` on `(w_L, w_R)`. -/
def farGDeriv {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv w_L w_R (y_s r) t

/-- Definitional expansion of `ProbabilityTheory.farGDeriv`. -/
theorem farGDeriv_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farGDeriv w_L w_R S_far y y' y_s t =
      (1 / (N : ℝ)) *
        ∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv w_L w_R (y_s r) t := (rfl)

/-- Second derivative of `farG` on `(w_L, w_R)`. -/
def farGDeriv2 {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv2 w_L w_R (y_s r) t

/-- Definitional expansion of `ProbabilityTheory.farGDeriv2`. -/
theorem farGDeriv2_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farGDeriv2 w_L w_R S_far y y' y_s t =
      (1 / (N : ℝ)) *
        ∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv2 w_L w_R (y_s r) t := (rfl)

/-- Third derivative of `farG` on `(w_L, w_R)`. -/
def farGDeriv3 {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv3 w_L w_R (y_s r) t

/-- Definitional expansion of `ProbabilityTheory.farGDeriv3`. -/
theorem farGDeriv3_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farGDeriv3 w_L w_R S_far y y' y_s t =
      (1 / (N : ℝ)) *
        ∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv3 w_L w_R (y_s r) t := (rfl)

/-- Density-normalized far-field Tricomi profile `farPhi = farG / stdSemicircleDensity`. -/
def farPhi {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  farG w_L w_R S_far y y' y_s t / stdSemicircleDensity t

/-- Definitional expansion of `ProbabilityTheory.farPhi`. -/
theorem farPhi_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farPhi w_L w_R S_far y y' y_s t =
      farG w_L w_R S_far y y' y_s t / stdSemicircleDensity t := (rfl)

/-- First derivative of `farPhi` on `(w_L, w_R)`. -/
def farPhiDeriv {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  divRhoDeriv (farG w_L w_R S_far y y' y_s) (farGDeriv w_L w_R S_far y y' y_s) t

/-- Definitional expansion of `ProbabilityTheory.farPhiDeriv`. -/
theorem farPhiDeriv_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farPhiDeriv w_L w_R S_far y y' y_s t =
      divRhoDeriv (farG w_L w_R S_far y y' y_s) (farGDeriv w_L w_R S_far y y' y_s) t := (rfl)

/-- Second derivative of `farPhi` on `(w_L, w_R)`. -/
def farPhiDeriv2 {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  divRhoDeriv2 (farG w_L w_R S_far y y' y_s) (farGDeriv w_L w_R S_far y y' y_s)
    (farGDeriv2 w_L w_R S_far y y' y_s) t

/-- Definitional expansion of `ProbabilityTheory.farPhiDeriv2`. -/
theorem farPhiDeriv2_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farPhiDeriv2 w_L w_R S_far y y' y_s t =
      divRhoDeriv2 (farG w_L w_R S_far y y' y_s) (farGDeriv w_L w_R S_far y y' y_s)
        (farGDeriv2 w_L w_R S_far y y' y_s) t := (rfl)

/-- Third derivative of `farPhi` on `(w_L, w_R)`. -/
def farPhiDeriv3 {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  divRhoDeriv3 (farG w_L w_R S_far y y' y_s) (farGDeriv w_L w_R S_far y y' y_s)
    (farGDeriv2 w_L w_R S_far y y' y_s) (farGDeriv3 w_L w_R S_far y y' y_s) t

/-- Definitional expansion of `ProbabilityTheory.farPhiDeriv3`. -/
theorem farPhiDeriv3_def {N a K : ℕ} (w_L w_R : ℝ) (S_far : Finset (BlockExt N a K))
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farPhiDeriv3 w_L w_R S_far y y' y_s t =
      divRhoDeriv3 (farG w_L w_R S_far y y' y_s) (farGDeriv w_L w_R S_far y y' y_s)
        (farGDeriv2 w_L w_R S_far y y' y_s) (farGDeriv3 w_L w_R S_far y y' y_s) t := (rfl)

/-- `C³` derivative chain for `farG` on `(w_L, w_R)` whenever every pole `r ∈ S_far` lies
strictly outside `[w_L, w_R]`. -/
theorem hasDerivAt_farG_chain {N a K : ℕ} {w_L w_R : ℝ} {S_far : Finset (BlockExt N a K)}
    {y y' y_s : BlockExt N a K → ℝ} {t : ℝ}
    (ht : t ∈ Ioo w_L w_R)
    (hfar : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r) :
    HasDerivAt (farG w_L w_R S_far y y' y_s) (farGDeriv w_L w_R S_far y y' y_s t) t ∧
    HasDerivAt (farGDeriv w_L w_R S_far y y' y_s) (farGDeriv2 w_L w_R S_far y y' y_s t) t ∧
    HasDerivAt (farGDeriv2 w_L w_R S_far y y' y_s) (farGDeriv3 w_L w_R S_far y y' y_s t) t := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : farG w_L w_R S_far y y' y_s = fun u ↦ (1 / (N : ℝ)) *
        ∑ r ∈ S_far, (y' r - y r) * tricomiKernel w_L w_R (y_s r) u :=
      funext (farG_def w_L w_R S_far y y' y_s)
    rw [heq, farGDeriv_def]
    exact (HasDerivAt.fun_sum fun r hr ↦
      (hasDerivAt_tricomiKernel (hfar r hr) ht).const_mul (y' r - y r)).const_mul _
  · have heq : farGDeriv w_L w_R S_far y y' y_s = fun u ↦ (1 / (N : ℝ)) *
        ∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv w_L w_R (y_s r) u :=
      funext (farGDeriv_def w_L w_R S_far y y' y_s)
    rw [heq, farGDeriv2_def]
    exact (HasDerivAt.fun_sum fun r hr ↦
      (hasDerivAt_tricomiKernelDeriv (hfar r hr) ht).const_mul (y' r - y r)).const_mul _
  · have heq : farGDeriv2 w_L w_R S_far y y' y_s = fun u ↦ (1 / (N : ℝ)) *
        ∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv2 w_L w_R (y_s r) u :=
      funext (farGDeriv2_def w_L w_R S_far y y' y_s)
    rw [heq, farGDeriv3_def]
    exact (HasDerivAt.fun_sum fun r hr ↦
      (hasDerivAt_tricomiKernelDeriv2 (hfar r hr) ht).const_mul (y' r - y r)).const_mul _

/-- `C³` derivative chain for `farPhi` on `(w_L, w_R) ⊆ (-2, 2)`. -/
theorem hasDerivAt_farPhi_chain {N a K : ℕ} {w_L w_R : ℝ} {S_far : Finset (BlockExt N a K)}
    {y y' y_s : BlockExt N a K → ℝ} {t : ℝ}
    (ht : t ∈ Ioo w_L w_R) (ht_sc : t ∈ Ioo (-2 : ℝ) 2)
    (hfar : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r) :
    HasDerivAt (farPhi w_L w_R S_far y y' y_s) (farPhiDeriv w_L w_R S_far y y' y_s t) t ∧
    HasDerivAt (farPhiDeriv w_L w_R S_far y y' y_s) (farPhiDeriv2 w_L w_R S_far y y' y_s t) t ∧
    HasDerivAt (farPhiDeriv2 w_L w_R S_far y y' y_s)
      (farPhiDeriv3 w_L w_R S_far y y' y_s t) t := by
  have ⟨hd0, hd1, hd2⟩ := hasDerivAt_farG_chain (y := y) (y' := y') ht hfar
  exact hasDerivAt_divRho_chain ht_sc hd0 hd1 hd2

@[simp] theorem farG_empty {N a K : ℕ} (w_L w_R : ℝ)
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farG w_L w_R ∅ y y' y_s t = 0 := by
  simp [farG_def]

@[simp] theorem farGAbs_empty {N a K : ℕ} (w_L w_R : ℝ)
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farGAbs w_L w_R ∅ y y' y_s t = 0 := by
  simp [farGAbs_def]

@[simp] theorem farPhi_empty {N a K : ℕ} (w_L w_R : ℝ)
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    farPhi w_L w_R ∅ y y' y_s t = 0 := by
  simp [farPhi_def]

/-- Pointwise derivative bounds for `farG` in terms of its unsigned envelope `farGAbs` and
distance `d = min (t - w_L) (w_R - t)` to the boundary `{w_L, w_R}`. -/
theorem farG_deriv_le_farGAbs {N a K : ℕ} {w_L w_R : ℝ} {S_far : Finset (BlockExt N a K)}
    {y y' y_s : BlockExt N a K → ℝ} {t : ℝ} (ht : t ∈ Ioo w_L w_R)
    (hfar : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r) :
    let d := min (t - w_L) (w_R - t)
    let M := farGAbs w_L w_R S_far y y' y_s t
    |farG w_L w_R S_far y y' y_s t| ≤ M ∧
    |farGDeriv w_L w_R S_far y y' y_s t| ≤ (2 / d) * M ∧
    |farGDeriv2 w_L w_R S_far y y' y_s t| ≤ (5 / d ^ 2) * M ∧
    |farGDeriv3 w_L w_R S_far y y' y_s t| ≤ (18 / d ^ 3) * M := by
  intro d M
  have hw : w_L < w_R := lt_trans ht.1 ht.2
  have hinv_nn : 0 ≤ (1 / (N : ℝ)) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [farG_def, abs_mul, abs_of_nonneg hinv_nn]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun r hr ↦ ?_)) hinv_nn
    rw [abs_mul, abs_of_nonneg (tricomiKernel_nonneg hw (hfar r hr) ⟨ht.1.le, ht.2.le⟩)]
  · rw [farGDeriv_def, abs_mul, abs_of_nonneg hinv_nn]
    calc (1 / (N : ℝ)) * |∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv w_L w_R (y_s r) t|
        ≤ (1 / (N : ℝ)) * ∑ r ∈ S_far,
            |(y' r - y r) * tricomiKernelDeriv w_L w_R (y_s r) t| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
      _ ≤ (1 / (N : ℝ)) * ∑ r ∈ S_far,
            (2 / d) * (|y' r - y r| * tricomiKernel w_L w_R (y_s r) t) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) hinv_nn
          rw [abs_mul]
          have hb := (tricomiKernel_log_ratio_bounds (hfar r hr) ht).1
          calc |y' r - y r| * |tricomiKernelDeriv w_L w_R (y_s r) t|
              ≤ |y' r - y r| * ((2 / d) * tricomiKernel w_L w_R (y_s r) t) :=
                mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = (2 / d) * (|y' r - y r| * tricomiKernel w_L w_R (y_s r) t) := by ring
      _ = (2 / d) * M := by dsimp only [M]; rw [← Finset.mul_sum, farGAbs_def]; ring
  · rw [farGDeriv2_def, abs_mul, abs_of_nonneg hinv_nn]
    calc (1 / (N : ℝ)) * |∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv2 w_L w_R (y_s r) t|
        ≤ (1 / (N : ℝ)) * ∑ r ∈ S_far,
            |(y' r - y r) * tricomiKernelDeriv2 w_L w_R (y_s r) t| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
      _ ≤ (1 / (N : ℝ)) * ∑ r ∈ S_far,
            (5 / d ^ 2) * (|y' r - y r| * tricomiKernel w_L w_R (y_s r) t) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) hinv_nn
          rw [abs_mul]
          have hb := (tricomiKernel_log_ratio_bounds (hfar r hr) ht).2.1
          calc |y' r - y r| * |tricomiKernelDeriv2 w_L w_R (y_s r) t|
              ≤ |y' r - y r| * ((5 / d ^ 2) * tricomiKernel w_L w_R (y_s r) t) :=
                mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = (5 / d ^ 2) * (|y' r - y r| * tricomiKernel w_L w_R (y_s r) t) := by ring
      _ = (5 / d ^ 2) * M := by dsimp only [M]; rw [← Finset.mul_sum, farGAbs_def]; ring
  · rw [farGDeriv3_def, abs_mul, abs_of_nonneg hinv_nn]
    calc (1 / (N : ℝ)) * |∑ r ∈ S_far, (y' r - y r) * tricomiKernelDeriv3 w_L w_R (y_s r) t|
        ≤ (1 / (N : ℝ)) * ∑ r ∈ S_far,
            |(y' r - y r) * tricomiKernelDeriv3 w_L w_R (y_s r) t| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
      _ ≤ (1 / (N : ℝ)) * ∑ r ∈ S_far,
            (18 / d ^ 3) * (|y' r - y r| * tricomiKernel w_L w_R (y_s r) t) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) hinv_nn
          rw [abs_mul]
          have hb := (tricomiKernel_log_ratio_bounds (hfar r hr) ht).2.2
          calc |y' r - y r| * |tricomiKernelDeriv3 w_L w_R (y_s r) t|
              ≤ |y' r - y r| * ((18 / d ^ 3) * tricomiKernel w_L w_R (y_s r) t) :=
                mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = (18 / d ^ 3) * (|y' r - y r| * tricomiKernel w_L w_R (y_s r) t) := by ring
      _ = (18 / d ^ 3) * M := by dsimp only [M]; rw [← Finset.mul_sum, farGAbs_def]; ring

/-- Continuity of `farG` on `[w_L, w_R]`. -/
theorem continuousOn_farG {N a K : ℕ} {w_L w_R : ℝ} {S_far : Finset (BlockExt N a K)}
    {y y' y_s : BlockExt N a K → ℝ}
    (hfar : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r) :
    ContinuousOn (farG w_L w_R S_far y y' y_s) (Icc w_L w_R) := by
  have heq : farG w_L w_R S_far y y' y_s = fun u ↦ (1 / (N : ℝ)) *
      ∑ r ∈ S_far, (y' r - y r) * tricomiKernel w_L w_R (y_s r) u :=
    funext (farG_def w_L w_R S_far y y' y_s)
  rw [heq]; clear heq
  refine continuousOn_const.mul ?_
  induction S_far using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | @cons r S hr ih =>
    have h1 : (fun u ↦ ∑ i ∈ Finset.cons r S hr,
        (y' i - y i) * tricomiKernel w_L w_R (y_s i) u) =
        fun u ↦ (y' r - y r) * tricomiKernel w_L w_R (y_s r) u +
          ∑ i ∈ S, (y' i - y i) * tricomiKernel w_L w_R (y_s i) u := by
      ext u; exact Finset.sum_cons hr
    rw [h1]
    exact (continuousOn_const.mul (continuousOn_tricomiKernel
      (hfar r (Finset.mem_cons_self r S)))).add
      (ih fun i hi ↦ hfar i (Finset.mem_cons_of_mem hi))

/-! ### 2. Exact `continuumOp` identity for `farPhi` -/

/-- Exact `continuumOp` identity for `farPhi` on `[s_L, s_R] ⊂ (w_L, w_R) ⊆ (-2, 2)`:
`N * continuumOp s_L s_R farPhi farPhi' x` equals `∑ r ∈ S_far, (y' r - y r) / (x - y_s r)²`
plus the two window-shift tail integrals `N * ∫_{w_L}^{s_L} farG / (x - t)²` and
`N * ∫_{s_R}^{w_R} farG / (x - t)²`. -/
theorem continuumOp_farPhi_eq {N a K : ℕ} (hN : 1 ≤ N) {w_L s_L x s_R w_R : ℝ}
    (hwL_sc : -2 < w_L) (hwL : w_L < s_L) (hxL : s_L < x) (hxR : x < s_R)
    (hwR : s_R < w_R) (hwR_sc : w_R < 2)
    {S_far : Finset (BlockExt N a K)} {y y' y_s : BlockExt N a K → ℝ}
    (hfar : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r) :
    (N : ℝ) * continuumOp s_L s_R (farPhi w_L w_R S_far y y' y_s)
      (farPhiDeriv w_L w_R S_far y y' y_s) x =
      (∑ r ∈ S_far, (y' r - y r) / (x - y_s r) ^ 2) +
        (N : ℝ) * (∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2) +
        (N : ℝ) * (∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set g := farG w_L w_R S_far y y' y_s
  set g' := farGDeriv w_L w_R S_far y y' y_s
  set φ := farPhi w_L w_R S_far y y' y_s
  set φ' := farPhiDeriv w_L w_R S_far y y' y_s
  set φ'' := farPhiDeriv2 w_L w_R S_far y y' y_s
  have hsub_w : Icc s_L s_R ⊆ Ioo w_L w_R := fun t ht ↦
    ⟨lt_of_lt_of_le hwL ht.1, lt_of_le_of_lt ht.2 hwR⟩
  have hsub_sc : Icc s_L s_R ⊆ Ioo (-2 : ℝ) 2 := fun t ht ↦
    ⟨lt_trans hwL_sc (hsub_w ht).1, lt_trans (hsub_w ht).2 hwR_sc⟩
  have hφ_c : ∀ t ∈ Icc s_L s_R, HasDerivAt φ (φ' t) t := fun t ht ↦
    (hasDerivAt_farPhi_chain (hsub_w ht) (hsub_sc ht) hfar).1
  have hφ'_c : ∀ t ∈ Icc s_L s_R, HasDerivAt φ' (φ'' t) t := fun t ht ↦
    (hasDerivAt_farPhi_chain (hsub_w ht) (hsub_sc ht) hfar).2.1
  have hφ''_cont : ContinuousOn φ'' (Icc s_L s_R) := fun t ht ↦
    (hasDerivAt_farPhi_chain (hsub_w ht) (hsub_sc ht) hfar).2.2.continuousAt.continuousWithinAt
  have hcont_eq := regHilbertDeriv_mul_stdSemicircleDensity
    (by linarith only [hwL_sc, hwL]) hxL hxR (by linarith only [hwR, hwR_sc])
    hφ_c hφ'_c hφ''_cont
  have hmul_eq : ∀ t ∈ Icc s_L s_R, φ t * stdSemicircleDensity t = g t := fun t ht ↦ by
    dsimp only [φ]; rw [farPhi_def]
    exact div_mul_cancel₀ _ (stdSemicircleDensity_pos_iff.mpr (hsub_sc ht)).ne'
  have hd_x : φ' x * stdSemicircleDensity x + φ x * stdSemicircleDensityDeriv x = g' x := by
    dsimp only [φ, φ', g']; rw [farPhi_def, farPhiDeriv_def]
    exact divRho_product_deriv (hsub_sc ⟨hxL.le, hxR.le⟩)
  have hreg_eq : regHilbertDeriv s_L s_R (fun t ↦ φ t * stdSemicircleDensity t)
      (fun t ↦ φ' t * stdSemicircleDensity t + φ t * stdSemicircleDensityDeriv t) x =
      regHilbertDeriv s_L s_R g g' x := by
    rw [regHilbertDeriv_def, regHilbertDeriv_def, quadDiffInt_def, quadDiffInt_def,
      hmul_eq x ⟨hxL.le, hxR.le⟩, hd_x]
    congr 1; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (le_trans hxL.le hxR.le)] at ht
    rw [hmul_eq t ht]
  have hcont_g : continuumOp s_L s_R φ φ' x = regHilbertDeriv s_L s_R g g' x := by
    rw [← hcont_eq, hreg_eq]
  have hg_cont : ContinuousOn g (Icc w_L w_R) := continuousOn_farG hfar
  have hgL : IntervalIntegrable g volume w_L s_L :=
    (hg_cont.mono (Icc_subset_Icc le_rfl (by linarith only [hxL, hxR, hwR])))
      |>.intervalIntegrable_of_Icc hwL.le
  have hgR : IntervalIntegrable g volume s_R w_R :=
    (hg_cont.mono (Icc_subset_Icc (by linarith only [hwL, hxL, hxR]) le_rfl))
      |>.intervalIntegrable_of_Icc hwR.le
  have hqM : IntervalIntegrable (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2)
      volume s_L s_R :=
    (hasDerivAt_integral_diff_quot_local hxL hxR
      (fun t ht ↦ (hasDerivAt_farG_chain (hsub_w ht) hfar).1)
      (fun t ht ↦ (hasDerivAt_farG_chain (hsub_w ht) hfar).2.1)
      (fun t ht ↦
        (hasDerivAt_farG_chain (hsub_w ht) hfar).2.2.continuousAt.continuousWithinAt)).2.1
  have hshift := regHilbertDeriv_window_shift hwL hxL hxR hwR hgL hgR hqM
  have htk_int : ∀ r ∈ S_far, IntervalIntegrable
      (fun t ↦ ((y' r - y r) * tricomiKernel w_L w_R (y_s r) x -
        (y' r - y r) * tricomiKernel w_L w_R (y_s r) t -
        ((y' r - y r) * tricomiKernelDeriv w_L w_R (y_s r) x) * (x - t)) / (x - t) ^ 2)
      volume w_L w_R := by
    intro r hr
    set k := tricomiKernel w_L w_R (y_s r)
    set k' := tricomiKernelDeriv w_L w_R (y_s r)
    have ha_int : IntervalIntegrable (fun t ↦ (k x - k t - k' x * (x - t)) / (x - t) ^ 2)
        volume w_L s_L := by
      have hc : ContinuousOn (fun t ↦ (k x - k t - k' x * (x - t)) / (x - t) ^ 2)
          (Icc w_L s_L) :=
        (((continuousOn_const.sub ((continuousOn_tricomiKernel (hfar r hr)).mono
            (Icc_subset_Icc le_rfl (by linarith only [hxL, hxR, hwR])))).sub
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).div
          ((continuousOn_const.sub continuousOn_id).pow 2)
          fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.2, hxL]))
      exact hc.intervalIntegrable_of_Icc hwL.le
    have hb_int : IntervalIntegrable (fun t ↦ (k x - k t - k' x * (x - t)) / (x - t) ^ 2)
        volume s_R w_R := by
      have hc : ContinuousOn (fun t ↦ (k x - k t - k' x * (x - t)) / (x - t) ^ 2)
          (Icc s_R w_R) :=
        (((continuousOn_const.sub ((continuousOn_tricomiKernel (hfar r hr)).mono
            (Icc_subset_Icc (by linarith only [hwL, hxL, hxR]) le_rfl))).sub
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).div
          ((continuousOn_const.sub continuousOn_id).pow 2)
          fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.1, hxR]))
      exact hc.intervalIntegrable_of_Icc hwR.le
    have hm_int : IntervalIntegrable (fun t ↦ (k x - k t - k' x * (x - t)) / (x - t) ^ 2)
        volume s_L s_R :=
      (hasDerivAt_integral_diff_quot_local hxL hxR
        (fun t ht ↦ hasDerivAt_tricomiKernel (hfar r hr) (hsub_w ht))
        (fun t ht ↦ hasDerivAt_tricomiKernelDeriv (hfar r hr) (hsub_w ht))
        ((continuousOn_tricomiKernelDeriv2 (hfar r hr)).mono hsub_w)).2.1
    have hfull := ((ha_int.trans hm_int).trans hb_int).const_mul (y' r - y r)
    rwa [show (fun t ↦ (y' r - y r) * ((k x - k t - k' x * (x - t)) / (x - t) ^ 2)) =
        (fun t ↦ ((y' r - y r) * k x - (y' r - y r) * k t -
          ((y' r - y r) * k' x) * (x - t)) / (x - t) ^ 2) from
      funext fun t ↦ by ring] at hfull
  have hreg_w : regHilbertDeriv w_L w_R g g' x =
      (1 / (N : ℝ)) * ∑ r ∈ S_far, (y' r - y r) / (x - y_s r) ^ 2 := by
    have heq_g : g = fun t ↦ (1 / (N : ℝ)) * ∑ r ∈ S_far,
        (y' r - y r) * tricomiKernel w_L w_R (y_s r) t := funext (farG_def w_L w_R S_far y y' y_s)
    have heq_g' : g' = fun t ↦ (1 / (N : ℝ)) * ∑ r ∈ S_far,
        (y' r - y r) * tricomiKernelDeriv w_L w_R (y_s r) t :=
      funext (farGDeriv_def w_L w_R S_far y y' y_s)
    rw [heq_g, heq_g', regHilbertDeriv_const_mul,
      regHilbertDeriv_finset_sum S_far _ _ htk_int]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [regHilbertDeriv_const_mul,
      regHilbertDeriv_tricomiKernel (hfar r hr) ⟨lt_trans hwL hxL, lt_trans hxR hwR⟩,
      show (y_s r - x) ^ 2 = (x - y_s r) ^ 2 by ring]
    ring
  rw [hcont_g]
  have hsr : regHilbertDeriv s_L s_R g g' x =
      regHilbertDeriv w_L w_R g g' x +
        (∫ t in w_L..s_L, g t / (x - t) ^ 2) +
        (∫ t in s_R..w_R, g t / (x - t) ^ 2) := by linarith only [hshift]
  rw [hsr, hreg_w, mul_add, mul_add, ← mul_assoc,
    show (N : ℝ) * (1 / (N : ℝ)) = 1 by field_simp [hN_pos.ne'], one_mul]

/-! ### 3. Uniform `L^∞` bound on `farGAbs` -/

/-- Helper bounding the left-side bulk sum of `tricomiKernel` by `3 / π` via the `arctan` integral
lemma. Reflected once in `farGAbs_le` to cover the right-side bulk sum without duplication. -/
private lemma tricomi_left_bulk_sum_le {N : ℕ} (hN : 1 ≤ N) {w_L w_R Δ_b w_cell L_sep t : ℝ}
    (hw : w_L < w_R) (ht : t ∈ Ioo w_L w_R) (hΔ : 0 < Δ_b) (hwc : 0 < w_cell)
    (hL_sep : 2 * (Δ_b + w_cell) ≤ L_sep)
    (S : Finset (Fin N)) (z : Fin N → ℝ)
    (hside : ∀ m ∈ S, z m ≤ w_L - L_sep)
    (hdisp : ∀ m ∈ S, |z m - classicalIncLoc N m| ≤ Δ_b)
    (hwid : ∀ m ∈ S, semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ w_cell) :
    (1 / (N : ℝ)) * ∑ m ∈ S, tricomiKernel w_L w_R (z m) t ≤ 3 / Real.pi := by
  have hL_pos : 0 < L_sep := by linarith only [hΔ, hwc, hL_sep]
  set a_L := t - w_L
  have haL : 0 < a_L := sub_pos.mpr ht.1
  set g_L : ℝ → ℝ := fun u ↦
    Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)) * stdSemicircleDensity u
  have hgL_cont : ContinuousOn g_L (Icc (-2 : ℝ) (w_L - L_sep / 2)) := by
    refine (continuousOn_const.div ?_ fun u hu ↦ ?_).mul
      continuous_stdSemicircleDensity.continuousOn
    · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.mul
        ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
    · have hpos : 0 < w_L - u := by linarith only [hu.2, hL_pos]
      have := Real.sqrt_pos.mpr hpos; positivity
  have hle_dom : ∀ m ∈ S, semicircleCell N (m.val + 1) ≤ w_L - L_sep / 2 := by
    intro m hm
    have hw_m := hwid m hm
    have hd_m := hdisp m hm
    have hγ := classicalIncLoc_mem_cell_Ioo m
    have := (abs_le.mp hd_m).1
    linarith only [hside m hm, this, hγ.1, hw_m, hL_sep]
  have hcell_le : ∀ m ∈ S,
      (1 / (N : ℝ)) * tricomiKernel w_L w_R (z m) t ≤
        (3 / Real.pi) *
          ∫ u in semicircleCell N m.val..semicircleCell N (m.val + 1), g_L u := by
    intro m hm
    have hw_m := hwid m hm
    have hd_m := hdisp m hm
    have hyL := hside m hm
    have hγ := classicalIncLoc_mem_cell_Ioo m
    have hsr : 0 < w_L - z m := by linarith only [hyL, hL_pos]
    have hk_le : tricomiKernel w_L w_R (z m) t ≤
        (1 / Real.pi) * (Real.sqrt a_L / (Real.sqrt (w_L - z m) * ((w_L - z m) + a_L))) := by
      have hy_lt : z m < w_L := by linarith only [hyL, hL_pos]
      rw [tricomiKernel_eq_abs hw (Or.inl hy_lt) ⟨ht.1.le, ht.2.le⟩]
      have h1 : Real.sqrt ((t - w_L) * (w_R - t)) =
          Real.sqrt (t - w_L) * Real.sqrt (w_R - t) := Real.sqrt_mul haL.le _
      have h2 : Real.sqrt ((z m - w_L) * (z m - w_R)) =
          Real.sqrt (w_L - z m) * Real.sqrt (w_R - z m) := by
        rw [show (z m - w_L) * (z m - w_R) = (w_L - z m) * (w_R - z m) by ring]
        exact Real.sqrt_mul hsr.le _
      have h3 : |z m - t| = (w_L - z m) + a_L := by
        rw [abs_of_neg (by linarith only [hy_lt, ht.1])]; dsimp only [a_L]; ring
      have h4 : Real.sqrt (w_R - t) ≤ Real.sqrt (w_R - z m) :=
        Real.sqrt_le_sqrt (by linarith only [hy_lt, ht.1])
      have h5 : 0 < Real.sqrt (w_R - z m) :=
        Real.sqrt_pos.mpr (by linarith only [hy_lt, hw])
      rw [h1, h2, h3]
      calc Real.sqrt a_L * Real.sqrt (w_R - t) /
            (Real.pi * (Real.sqrt (w_L - z m) * Real.sqrt (w_R - z m)) *
              ((w_L - z m) + a_L))
          = (Real.sqrt (w_R - t) / Real.sqrt (w_R - z m)) *
            (1 / Real.pi * (Real.sqrt a_L / (Real.sqrt (w_L - z m) *
              ((w_L - z m) + a_L)))) := by
            field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hsr).ne', h5.ne',
              (add_pos hsr haL).ne']
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right ((div_le_one h5).mpr h4) (by positivity)
        _ = _ := one_mul _
    have hcomp : ∀ u ∈ Icc (semicircleCell N m.val) (semicircleCell N (m.val + 1)),
        Real.sqrt a_L / (Real.sqrt (w_L - z m) * ((w_L - z m) + a_L)) ≤
          3 * (Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L))) := by
      intro u hu
      have hdist : |u - z m| ≤ Δ_b + w_cell := by
        have h1 : |u - classicalIncLoc N m| ≤ w_cell :=
          abs_le.mpr ⟨by linarith only [hu.1, hγ.2, hw_m],
            by linarith only [hu.2, hγ.1, hw_m]⟩
        calc |u - z m| = |(u - classicalIncLoc N m) - (z m - classicalIncLoc N m)| := by ring_nf
          _ ≤ |u - classicalIncLoc N m| + |z m - classicalIncLoc N m| := abs_sub _ _
          _ ≤ w_cell + Δ_b := add_le_add h1 hd_m
          _ = Δ_b + w_cell := add_comm _ _
      have hdist' : |u - z m| ≤ (w_L - z m) / 2 := by
        have : L_sep ≤ w_L - z m := by linarith only [hyL]
        linarith only [hdist, hL_sep, this]
      have hu_pos : 0 < w_L - u := by
        have := (abs_le.mp hdist').2; linarith only [this, hsr]
      have hu_le : w_L - u ≤ (3 / 2) * (w_L - z m) := by
        have := (abs_le.mp hdist').1; linarith only [this]
      have hsq_le : Real.sqrt (w_L - u) ≤ (3 / 2 : ℝ) * Real.sqrt (w_L - z m) := by
        calc Real.sqrt (w_L - u) ≤ Real.sqrt ((3 / 2 : ℝ) * (w_L - z m)) :=
              Real.sqrt_le_sqrt hu_le
          _ = Real.sqrt (3 / 2 : ℝ) * Real.sqrt (w_L - z m) := Real.sqrt_mul (by norm_num) _
          _ ≤ (3 / 2 : ℝ) * Real.sqrt (w_L - z m) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hadd_le : (w_L - u) + a_L ≤ (3 / 2 : ℝ) * ((w_L - z m) + a_L) := by
        linarith only [hu_le, haL]
      have hmul_le : Real.sqrt (w_L - u) * ((w_L - u) + a_L) ≤
          3 * (Real.sqrt (w_L - z m) * ((w_L - z m) + a_L)) := by
        calc Real.sqrt (w_L - u) * ((w_L - u) + a_L)
            ≤ ((3 / 2 : ℝ) * Real.sqrt (w_L - z m)) *
                ((3 / 2 : ℝ) * ((w_L - z m) + a_L)) :=
              mul_le_mul hsq_le hadd_le (by linarith only [hu_pos, haL]) (by positivity)
          _ = (9 / 4 : ℝ) * (Real.sqrt (w_L - z m) * ((w_L - z m) + a_L)) := by ring
          _ ≤ 3 * (Real.sqrt (w_L - z m) * ((w_L - z m) + a_L)) := by
              have hnn : 0 ≤ Real.sqrt (w_L - z m) * ((w_L - z m) + a_L) := by positivity
              linarith only [hnn]
      have h1 : 0 < Real.sqrt (w_L - u) * ((w_L - u) + a_L) :=
        mul_pos (Real.sqrt_pos.mpr hu_pos) (add_pos hu_pos haL)
      have h2 : 0 < Real.sqrt (w_L - z m) * ((w_L - z m) + a_L) :=
        mul_pos (Real.sqrt_pos.mpr hsr) (add_pos hsr haL)
      calc Real.sqrt a_L / (Real.sqrt (w_L - z m) * ((w_L - z m) + a_L))
          = 3 * Real.sqrt a_L / (3 * (Real.sqrt (w_L - z m) * ((w_L - z m) + a_L))) := by
            field_simp [h2.ne']
        _ ≤ 3 * Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)) :=
            div_le_div_of_nonneg_left (by positivity) h1 hmul_le
        _ = 3 * (Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L))) := by ring
    have hcell_sub : Icc (semicircleCell N m.val) (semicircleCell N (m.val + 1)) ⊆
        Icc (-2 : ℝ) (w_L - L_sep / 2) :=
      Icc_subset_Icc (semicircleCell_mem_Icc N m.val).1 (hle_dom m hm)
    have hcell_le' : semicircleCell N m.val ≤ semicircleCell N (m.val + 1) :=
      semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
    have hg_int_r : IntervalIntegrable g_L volume
        (semicircleCell N m.val) (semicircleCell N (m.val + 1)) :=
      (hgL_cont.mono hcell_sub).intervalIntegrable_of_Icc hcell_le'
    set c₀ := Real.sqrt a_L / (Real.sqrt (w_L - z m) * ((w_L - z m) + a_L))
    have hint_mono : c₀ * (1 / (N : ℝ)) ≤
        3 * ∫ u in semicircleCell N m.val..semicircleCell N (m.val + 1), g_L u := by
      rw [← integral_stdSemicircleDensity_cell m, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hcell_le'
        ((continuous_stdSemicircleDensity.intervalIntegrable (μ := volume) _ _).const_mul c₀)
        (hg_int_r.const_mul 3) fun u hu ↦ ?_
      dsimp only [g_L]
      calc c₀ * stdSemicircleDensity u
          ≤ (3 * (Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)))) *
              stdSemicircleDensity u :=
            mul_le_mul_of_nonneg_right (hcomp u hu) (stdSemicircleDensity_nonneg u)
        _ = 3 * (Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)) *
              stdSemicircleDensity u) := by ring
    calc (1 / (N : ℝ)) * tricomiKernel w_L w_R (z m) t
        ≤ (1 / (N : ℝ)) * ((1 / Real.pi) * c₀) :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = (1 / Real.pi) * (c₀ * (1 / (N : ℝ))) := by ring
      _ ≤ (1 / Real.pi) *
            (3 * ∫ u in semicircleCell N m.val..semicircleCell N (m.val + 1), g_L u) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = (3 / Real.pi) *
            ∫ u in semicircleCell N m.val..semicircleCell N (m.val + 1), g_L u := by ring
  rcases S.eq_empty_or_nonempty with hemp | ⟨m₀, hm₀⟩
  · rw [hemp, Finset.sum_empty, mul_zero]; positivity
  have hdom_le : (-2 : ℝ) ≤ w_L - L_sep / 2 :=
    (semicircleCell_mem_Icc N (m₀.val + 1)).1.trans (hle_dom m₀ hm₀)
  have hsum_cells : ∑ m ∈ S,
      ∫ u in semicircleCell N m.val..semicircleCell N (m.val + 1), g_L u ≤
      ∫ u in (-2 : ℝ)..(w_L - L_sep / 2), g_L u :=
    sum_integral_cell_le_integral hN S hdom_le (hgL_cont.intervalIntegrable_of_Icc hdom_le)
      (fun u hu ↦ mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hu.2, hL_pos, haL])))
        (stdSemicircleDensity_nonneg u))
      fun m hm ↦ ⟨(semicircleCell_mem_Icc N m.val).1, hle_dom m hm⟩
  have hint_arctan : ∫ u in (-2 : ℝ)..(w_L - L_sep / 2), g_L u ≤ 1 := by
    have hi1 : IntervalIntegrable (fun u : ℝ ↦
        Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)) * Real.pi⁻¹)
        volume (-2 : ℝ) (w_L - L_sep / 2) := by
      refine ((continuousOn_const.div ?_ fun u hu ↦ ?_).mul continuousOn_const)
          |>.intervalIntegrable_of_Icc hdom_le
      · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.mul
          ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
      · have hpos : 0 < w_L - u := by linarith only [hu.2, hL_pos]
        have := Real.sqrt_pos.mpr hpos; positivity
    have hrho_le : ∫ u in (-2 : ℝ)..(w_L - L_sep / 2), g_L u ≤
        Real.pi⁻¹ * ∫ u in (-2 : ℝ)..(w_L - L_sep / 2),
          Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)) := by
      calc ∫ u in (-2 : ℝ)..(w_L - L_sep / 2), g_L u
          ≤ ∫ u in (-2 : ℝ)..(w_L - L_sep / 2),
              Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)) * Real.pi⁻¹ :=
            intervalIntegral.integral_mono_on hdom_le (hgL_cont.intervalIntegrable_of_Icc hdom_le)
              hi1 fun u hu ↦ mul_le_mul_of_nonneg_left (stdSemicircleDensity_le_inv_pi u)
                (div_nonneg (Real.sqrt_nonneg _)
                  (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hu.2, hL_pos, haL])))
        _ = Real.pi⁻¹ * ∫ u in (-2 : ℝ)..(w_L - L_sep / 2),
              Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)) := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    have hsub_var : ∫ u in (-2 : ℝ)..(w_L - L_sep / 2),
          Real.sqrt a_L / (Real.sqrt (w_L - u) * ((w_L - u) + a_L)) =
        ∫ s in (L_sep / 2)..(w_L + 2), Real.sqrt a_L / (Real.sqrt s * (s + a_L)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ Real.sqrt a_L / (Real.sqrt s * (s + a_L))) w_L
        (a := (-2 : ℝ)) (b := w_L - L_sep / 2)
      have h2 : w_L - (w_L - L_sep / 2) = L_sep / 2 := by ring
      have h3 : w_L - (-2 : ℝ) = w_L + 2 := by ring
      rw [h2, h3] at h1; exact h1
    calc ∫ u in (-2 : ℝ)..(w_L - L_sep / 2), g_L u
        ≤ Real.pi⁻¹ * ∫ s in (L_sep / 2)..(w_L + 2),
            Real.sqrt a_L / (Real.sqrt s * (s + a_L)) := by rwa [hsub_var] at hrho_le
      _ ≤ Real.pi⁻¹ * Real.pi := mul_le_mul_of_nonneg_left
          (integral_sqrt_div_sqrt_mul_add_le (by positivity) (by linarith only [hdom_le]) haL)
          (by positivity)
      _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'
  calc (1 / (N : ℝ)) * ∑ m ∈ S, tricomiKernel w_L w_R (z m) t
      = ∑ m ∈ S, (1 / (N : ℝ)) * tricomiKernel w_L w_R (z m) t := Finset.mul_sum _ _ _
    _ ≤ ∑ m ∈ S, (3 / Real.pi) *
          ∫ u in semicircleCell N m.val..semicircleCell N (m.val + 1), g_L u :=
        Finset.sum_le_sum hcell_le
    _ = (3 / Real.pi) *
          ∑ m ∈ S, ∫ u in semicircleCell N m.val..semicircleCell N (m.val + 1), g_L u := by
        rw [Finset.mul_sum]
    _ ≤ (3 / Real.pi) * 1 := mul_le_mul_of_nonneg_left (hsum_cells.trans hint_arctan)
        (by positivity)
    _ = 3 / Real.pi := mul_one _

/-- Uniform bound on `farGAbs` over `t ∈ (w_L, w_R)` for any far exterior set `S_far`
separated from `[w_L, w_R]` by at least `L_sep ≥ 2 * (Δ_b + w)` where `y, y', y_s` satisfy
bulk rigidity `Δ_b` and global rigidity `rigidityTol N τ`. -/
theorem farGAbs_le {N a K : ℕ} (hN : 1 ≤ N) {κ' τ Δ_b w_L w_R L_sep : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hΔb : 0 < Δ_b) (hN_bulk : 16 ≤ κ' * (N : ℝ))
    (hw : w_L < w_R) (hwL_mem : w_L ∈ Ioo (-2 : ℝ) 2) (hwR_mem : w_R ∈ Ioo (-2 : ℝ) 2)
    (hwL_cdf : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) w_L)
    (hwR_cdf : cdf (semicircleReal 0 1) w_R ≤ 1 - 5 * κ' / 8)
    (hL_sep : 2 * (Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) ≤ L_sep)
    (hedge_sep : Δ_b + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ)
    (hfar : ∀ r ∈ S_far, y_s r ≤ w_L - L_sep ∨ w_R + L_sep ≤ y_s r)
    (hdiff_bulk : ∀ r ∈ S_far, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y' r - y r| ≤ 2 * Δ_b)
    (hdiff_all : ∀ r ∈ S_far, |y' r - y r| ≤ 2 * rigidityTol N τ r.1)
    (hys_bulk : ∀ r ∈ S_far, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y_s r - classicalIncLoc N r.1| ≤ Δ_b)
    (hys_all : ∀ r ∈ S_far, |y_s r - classicalIncLoc N r.1| ≤ Δ_b + rigidityTol N τ r.1)
    {t : ℝ} (ht : t ∈ Ioo w_L w_R) :
    farGAbs w_L w_R S_far y y' y_s t ≤
      (12 / Real.pi) * Δ_b +
        480 / (Real.pi * (κ' * Real.pi / 16) ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hκ'_pos : 0 < κ' := hκ'.1
  set w_cell := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
  have hw_cell_pos : 0 < w_cell := by dsimp only [w_cell]; positivity
  have hL_pos : 0 < L_sep := by linarith only [hΔb, hw_cell_pos, hL_sep]
  have hfar_strict : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r := fun r hr ↦ by
    rcases hfar r hr with hL | hR
    · exact Or.inl (by linarith only [hL, hL_pos])
    · exact Or.inr (by linarith only [hR, hL_pos])
  let isBulk : BlockExt N a K → Prop := fun r ↦
    (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧ (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)
  let B_L := S_far.filter fun r ↦ isBulk r ∧ y_s r ≤ w_L - L_sep
  let B_R := S_far.filter fun r ↦ isBulk r ∧ w_R + L_sep ≤ y_s r
  let E := S_far.filter fun r ↦ ¬isBulk r
  have hsplit_eq : S_far = (B_L ∪ B_R) ∪ E := by
    refine Finset.Subset.antisymm (fun r hr ↦ ?_) ?_
    · by_cases hb : isBulk r
      · rcases hfar r hr with hL | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hr, hb, hL⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hr, hb, hR⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hb⟩)
    · rw [Finset.union_subset_iff, Finset.union_subset_iff]
      exact ⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, Finset.filter_subset _ _⟩
  have hd1 : Disjoint B_L B_R := Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ by
    linarith only [h1.2, h2.2, hw, hL_pos]
  have hd2 : Disjoint (B_L ∪ B_R) E := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ h2 h1.1,
      Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ h2 h1.1⟩
  have hwidth : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) →
      semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ w_cell := by
    intro m hmL hmR
    have hm_lo : (κ' / 4) * (N : ℝ) ≤ (m.val : ℝ) := by linarith only [hmL, hN_bulk]
    have hm_hi : (m.val : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) := by
      nlinarith only [hmR, hκ'_pos, hN_pos]
    have hm1_lo : (κ' / 4) * (N : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; nlinarith only [hmL, hκ'_pos, hN_pos]
    have hm1_hi : ((m.val + 1 : ℕ) : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith only [hmR, hN_bulk]
    have hL := (semicircleCell_mem_Icc_of_bulk hN m.isLt.le hm_lo hm_hi).1
    have hR := (semicircleCell_mem_Icc_of_bulk hN m.isLt hm1_lo hm1_hi).2
    have hcm := semicircleCell_width_le_of_margin m (c := κ' / 4 * Real.pi) (by positivity) hL hR
    rwa [show 2 * (κ' / 4 * Real.pi) = κ' * Real.pi / 2 by ring] at hcm
  -- Left bulk via `tricomi_left_bulk_sum_le`.
  have hBL_bnd : (1 / (N : ℝ)) * ∑ r ∈ B_L, |y' r - y r| * tricomiKernel w_L w_R (y_s r) t ≤
      (6 / Real.pi) * Δ_b := by
    let z_L : Fin N → ℝ := fun m ↦
      if hm : m.val < a ∨ a + K ≤ m.val then y_s ⟨m, hm⟩ else 0
    have hval_eq : ∀ r ∈ B_L, z_L r.1 = y_s r := fun r _ ↦ by
      dsimp only [z_L]; split_ifs with h; · rfl
      · exact absurd r.2 h
    have hsum_img : ∑ r ∈ B_L, tricomiKernel w_L w_R (y_s r) t =
        ∑ m ∈ B_L.image Subtype.val, tricomiKernel w_L w_R (z_L m) t := by
      rw [Finset.sum_image (fun p _ q _ hpq ↦ Subtype.ext hpq)]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [hval_eq r hr]
    have hcore := tricomi_left_bulk_sum_le hN hw ht hΔb hw_cell_pos hL_sep
      (B_L.image Subtype.val) z_L
      (fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        rw [hval_eq r hr]; exact (Finset.mem_filter.mp hr).2.2)
      (fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        rw [hval_eq r hr]
        have ⟨hrS, hb, _⟩ := Finset.mem_filter.mp hr
        exact hys_bulk r hrS hb.1 hb.2)
      (fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        have ⟨_, hb, _⟩ := Finset.mem_filter.mp hr
        exact hwidth r.1 hb.1 hb.2)
    calc (1 / (N : ℝ)) * ∑ r ∈ B_L, |y' r - y r| * tricomiKernel w_L w_R (y_s r) t
        ≤ (1 / (N : ℝ)) * ∑ r ∈ B_L, (2 * Δ_b) * tricomiKernel w_L w_R (y_s r) t := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) (by positivity)
          have ⟨hrS, hb, _⟩ := Finset.mem_filter.mp hr
          exact mul_le_mul_of_nonneg_right (hdiff_bulk r hrS hb.1 hb.2)
            (tricomiKernel_nonneg hw (hfar_strict r hrS) ⟨ht.1.le, ht.2.le⟩)
      _ = (2 * Δ_b) * ((1 / (N : ℝ)) * ∑ r ∈ B_L, tricomiKernel w_L w_R (y_s r) t) := by
          rw [← Finset.mul_sum]; ring
      _ = (2 * Δ_b) * ((1 / (N : ℝ)) *
            ∑ m ∈ B_L.image Subtype.val, tricomiKernel w_L w_R (z_L m) t) := by rw [hsum_img]
      _ ≤ (2 * Δ_b) * (3 / Real.pi) := mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (6 / Real.pi) * Δ_b := by ring
  -- Right bulk by reflection `t ↦ -t` and `m ↦ m.rev` calling `tricomi_left_bulk_sum_le`!
  have hBR_bnd : (1 / (N : ℝ)) * ∑ r ∈ B_R, |y' r - y r| * tricomiKernel w_L w_R (y_s r) t ≤
      (6 / Real.pi) * Δ_b := by
    let z_R : Fin N → ℝ := fun m ↦
      if hm : m.rev.val < a ∨ a + K ≤ m.rev.val then -y_s ⟨m.rev, hm⟩ else 0
    have hrev_inj : Function.Injective (fun r : BlockExt N a K ↦ r.1.rev) := fun p q h ↦
      Subtype.ext (Fin.rev_injective h)
    have hval_eq : ∀ r ∈ B_R, z_R r.1.rev = -y_s r := fun r _ ↦ by
      dsimp only [z_R]
      have hrev : r.1.rev.rev = r.1 := Fin.rev_rev r.1
      split_ifs with h
      · congr 1; exact congrArg y_s (Subtype.ext hrev)
      · exact absurd (by simpa [hrev] using r.2) h
    have hker_sym : ∀ r ∈ B_R,
        tricomiKernel w_L w_R (y_s r) t = tricomiKernel (-w_R) (-w_L) (-y_s r) (-t) := by
      intro r hr
      have hy := (Finset.mem_filter.mp hr).2.2
      have hy_gt : w_R < y_s r := by linarith only [hy, hL_pos]
      rw [tricomiKernel_eq_abs hw (Or.inr hy_gt) ⟨ht.1.le, ht.2.le⟩,
        tricomiKernel_eq_abs (by linarith only [hw]) (Or.inl (by linarith only [hy_gt]))
          ⟨by linarith only [ht.2], by linarith only [ht.1]⟩]
      have h1 : (-t - -w_R) * (-w_L - -t) = (t - w_L) * (w_R - t) := by ring
      have h2 : (-y_s r - -w_R) * (-y_s r - -w_L) = (y_s r - w_L) * (y_s r - w_R) := by ring
      have h3 : |-y_s r - -t| = |y_s r - t| := by
        rw [show -y_s r - -t = -(y_s r - t) by ring, abs_neg]
      rw [h1, h2, h3]
    have hsum_img : ∑ r ∈ B_R, tricomiKernel w_L w_R (y_s r) t =
        ∑ m ∈ B_R.image (fun r : BlockExt N a K ↦ r.1.rev),
          tricomiKernel (-w_R) (-w_L) (z_R m) (-t) := by
      rw [Finset.sum_image (fun p _ q _ hpq ↦ hrev_inj hpq)]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [hval_eq r hr, hker_sym r hr]
    have hcore := tricomi_left_bulk_sum_le hN (w_L := -w_R) (w_R := -w_L) (t := -t)
      (by linarith only [hw]) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      hΔb hw_cell_pos hL_sep (B_R.image (fun r : BlockExt N a K ↦ r.1.rev)) z_R
      (fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        rw [hval_eq r hr]; have := (Finset.mem_filter.mp hr).2.2; linarith only [this])
      (fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        rw [hval_eq r hr, classicalIncLoc_rev_eq_neg]
        rw [show -y_s r - -classicalIncLoc N r.1 = -(y_s r - classicalIncLoc N r.1) by ring,
          abs_neg]
        have ⟨hrS, hb, _⟩ := Finset.mem_filter.mp hr
        exact hys_bulk r hrS hb.1 hb.2)
      (fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        have ⟨_, hb, _⟩ := Finset.mem_filter.mp hr
        have hrev_eq : (r.1.rev.val : ℝ) + 1 = (N : ℝ) - (r.1.val : ℝ) := by
          simp only [Fin.val_rev]
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
        exact hwidth r.1.rev (by linarith only [hrev_eq, hb.2])
          (by linarith only [hrev_eq, hb.1]))
    calc (1 / (N : ℝ)) * ∑ r ∈ B_R, |y' r - y r| * tricomiKernel w_L w_R (y_s r) t
        ≤ (1 / (N : ℝ)) * ∑ r ∈ B_R, (2 * Δ_b) * tricomiKernel w_L w_R (y_s r) t := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) (by positivity)
          have ⟨hrS, hb, _⟩ := Finset.mem_filter.mp hr
          exact mul_le_mul_of_nonneg_right (hdiff_bulk r hrS hb.1 hb.2)
            (tricomiKernel_nonneg hw (hfar_strict r hrS) ⟨ht.1.le, ht.2.le⟩)
      _ = (2 * Δ_b) * ((1 / (N : ℝ)) * ∑ r ∈ B_R, tricomiKernel w_L w_R (y_s r) t) := by
          rw [← Finset.mul_sum]; ring
      _ = (2 * Δ_b) * ((1 / (N : ℝ)) *
            ∑ m ∈ B_R.image (fun r : BlockExt N a K ↦ r.1.rev),
              tricomiKernel (-w_R) (-w_L) (z_R m) (-t)) := by rw [hsum_img]
      _ ≤ (2 * Δ_b) * (3 / Real.pi) := mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (6 / Real.pi) * Δ_b := by ring
  -- Edge indices bound via `sum_rigidityTol_le`.
  have hE_bnd : (1 / (N : ℝ)) * ∑ r ∈ E, |y' r - y r| * tricomiKernel w_L w_R (y_s r) t ≤
      480 / (Real.pi * (κ' * Real.pi / 16) ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    have hm_e : 0 < κ' * Real.pi / 16 := by positivity
    have hk_edge : ∀ r ∈ E,
        tricomiKernel w_L w_R (y_s r) t ≤ 2 / (Real.pi * (κ' * Real.pi / 16) ^ 2) := by
      intro r hr
      have ⟨hrS, hnot⟩ := Finset.mem_filter.mp hr
      have hsep : κ' * Real.pi / 16 ≤ min |y_s r - w_L| |y_s r - w_R| ∧
          κ' * Real.pi / 16 ≤ |y_s r - t| := by
        have hnot' : (r.1.val + 1 : ℝ) < (κ' / 2) * (N : ℝ) ∨
            (1 - κ' / 2) * (N : ℝ) < (r.1.val : ℝ) := by
          by_contra h; push Not at h; exact hnot h
        have hz_err : |y_s r - classicalIncLoc N r.1| ≤ κ' * Real.pi / 32 := by
          have h1 := hys_all r hrS
          have h2 := rigidityTol_le_global hN τ r.1
          linarith only [h1, h2, hedge_sep]
        rcases hnot' with hltL | hgtR
        · have hcdf_m : cdf (semicircleReal 0 1) (semicircleCell N (r.1.val + 1)) < κ' / 2 := by
            rw [cdf_semicircleCell hN r.1.isLt, Nat.cast_succ]
            exact (div_lt_iff₀ hN_pos).mpr hltL
          have hq_le : semicircleCell N (r.1.val + 1) ≤ w_L := by
            by_contra hgt; push Not at hgt
            have hc := strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
              ⟨hwL_mem.1.le, hwL_mem.2.le⟩ (semicircleCell_mem_Icc N (r.1.val + 1)) hgt.le
            linarith only [hc, hcdf_m, hwL_cdf, hκ'_pos]
          have hgap := cdf_semicircle_sub_le hq_le
          have h1 : κ' / 8 ≤ Real.pi⁻¹ * (w_L - semicircleCell N (r.1.val + 1)) := by
            linarith only [hgap, hcdf_m, hwL_cdf]
          have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at h2
          have hγ := (classicalIncLoc_mem_cell_Ioo r.1).2
          have hy_le : y_s r ≤ w_L - κ' * Real.pi / 16 := by
            linarith only [h2, hγ, (abs_le.mp hz_err).2, hm_e]
          refine ⟨le_min ?_ ?_, ?_⟩
          · rw [abs_of_neg (by linarith only [hy_le, hm_e])]; linarith only [hy_le]
          · rw [abs_of_neg (by linarith only [hy_le, hw, hm_e])]; linarith only [hy_le, hw]
          · rw [abs_of_neg (by linarith only [hy_le, ht.1, hm_e])]; linarith only [hy_le, ht.1]
        · have hcdf_m : 1 - κ' / 2 < cdf (semicircleReal 0 1) (semicircleCell N r.1.val) := by
            rw [cdf_semicircleCell hN r.1.isLt.le]
            exact (lt_div_iff₀ hN_pos).mpr hgtR
          have hq_ge : w_R ≤ semicircleCell N r.1.val := by
            by_contra hlt; push Not at hlt
            have hc := strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
              (semicircleCell_mem_Icc N r.1.val) ⟨hwR_mem.1.le, hwR_mem.2.le⟩ hlt.le
            linarith only [hc, hcdf_m, hwR_cdf, hκ'_pos]
          have hgap := cdf_semicircle_sub_le hq_ge
          have h1 : κ' / 8 ≤ Real.pi⁻¹ * (semicircleCell N r.1.val - w_R) := by
            linarith only [hgap, hcdf_m, hwR_cdf]
          have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at h2
          have hγ := (classicalIncLoc_mem_cell_Ioo r.1).1
          have hy_ge : w_R + κ' * Real.pi / 16 ≤ y_s r := by
            linarith only [h2, hγ, (abs_le.mp hz_err).1, hm_e]
          refine ⟨le_min ?_ ?_, ?_⟩
          · rw [abs_of_pos (by linarith only [hy_ge, hw, hm_e])]; linarith only [hy_ge, hw]
          · rw [abs_of_pos (by linarith only [hy_ge, hm_e])]; linarith only [hy_ge]
          · rw [abs_of_pos (by linarith only [hy_ge, ht.2, hm_e])]; linarith only [hy_ge, ht.2]
      have htk := tricomiKernel_le hw (hfar_strict r hrS) ⟨ht.1.le, ht.2.le⟩
      have hlen : w_R - w_L ≤ 4 := by linarith only [hwL_mem.1, hwR_mem.2]
      have hqy_ge : (κ' * Real.pi / 16) ^ 2 ≤ (y_s r - w_L) * (y_s r - w_R) := by
        have h1 : κ' * Real.pi / 16 ≤ |y_s r - w_L| := hsep.1.trans (min_le_left _ _)
        have h2 : κ' * Real.pi / 16 ≤ |y_s r - w_R| := hsep.1.trans (min_le_right _ _)
        have hmul : (y_s r - w_L) * (y_s r - w_R) = |y_s r - w_L| * |y_s r - w_R| := by
          rcases hfar_strict r hrS with h | h
          · rw [abs_of_neg (sub_neg.mpr h), abs_of_neg (by linarith only [h, hw])]; ring
          · rw [abs_of_pos (by linarith only [h, hw]), abs_of_pos (sub_pos.mpr h)]
        rw [hmul, sq]; exact mul_le_mul h1 h2 hm_e.le (abs_nonneg _)
      have hsq_ge : κ' * Real.pi / 16 ≤ Real.sqrt ((y_s r - w_L) * (y_s r - w_R)) := by
        calc κ' * Real.pi / 16 = Real.sqrt ((κ' * Real.pi / 16) ^ 2) :=
              (Real.sqrt_sq hm_e.le).symm
          _ ≤ Real.sqrt ((y_s r - w_L) * (y_s r - w_R)) := Real.sqrt_le_sqrt hqy_ge
      have hden_ge : 2 * Real.pi * (κ' * Real.pi / 16) ^ 2 ≤
          2 * Real.pi * Real.sqrt ((y_s r - w_L) * (y_s r - w_R)) * |y_s r - t| := by
        rw [sq, ← mul_assoc]
        refine mul_le_mul ?_ hsep.2 hm_e.le (by positivity)
        exact mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      calc tricomiKernel w_L w_R (y_s r) t
          ≤ (w_R - w_L) / (2 * Real.pi * Real.sqrt ((y_s r - w_L) * (y_s r - w_R)) *
              |y_s r - t|) := htk
        _ ≤ 4 / (2 * Real.pi * Real.sqrt ((y_s r - w_L) * (y_s r - w_R)) * |y_s r - t|) :=
            div_le_div_of_nonneg_right hlen (by positivity)
        _ ≤ 4 / (2 * Real.pi * (κ' * Real.pi / 16) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
        _ = 2 / (Real.pi * (κ' * Real.pi / 16) ^ 2) := by ring
    have hsum_rig : ∑ r ∈ E, |y' r - y r| ≤ 240 * (N : ℝ) ^ (4 * τ) := by
      have h1 : ∑ r ∈ E, |y' r - y r| ≤ ∑ r ∈ E, 2 * rigidityTol N τ r.1 :=
        Finset.sum_le_sum fun r hr ↦ hdiff_all r (Finset.mem_filter.mp hr).1
      have h2 : ∑ r ∈ E, rigidityTol N τ r.1 ≤ ∑ m : Fin N, rigidityTol N τ m := by
        have himg : ∑ r ∈ E, rigidityTol N τ r.1 =
            ∑ m ∈ E.image Subtype.val, rigidityTol N τ m := by
          rw [Finset.sum_image (fun p _ q _ hpq ↦ Subtype.ext hpq)]
        rw [himg]
        exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ rigidityTol_nonneg N τ m
      calc ∑ r ∈ E, |y' r - y r| ≤ 2 * ∑ r ∈ E, rigidityTol N τ r.1 := by
            rwa [← Finset.mul_sum] at h1
        _ ≤ 2 * ∑ m : Fin N, rigidityTol N τ m := mul_le_mul_of_nonneg_left h2 zero_le_two
        _ ≤ 2 * (120 * (N : ℝ) ^ (4 * τ)) := mul_le_mul_of_nonneg_left
            (sum_rigidityTol_le hN τ) zero_le_two
        _ = 240 * (N : ℝ) ^ (4 * τ) := by ring
    have hpow_eq : (1 / (N : ℝ)) * (N : ℝ) ^ (4 * τ) = (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      rw [one_div, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
    set C_e := 2 / (Real.pi * (κ' * Real.pi / 16) ^ 2)
    calc (1 / (N : ℝ)) * ∑ r ∈ E, |y' r - y r| * tricomiKernel w_L w_R (y_s r) t
        ≤ (1 / (N : ℝ)) * ∑ r ∈ E, |y' r - y r| * C_e :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦
            mul_le_mul_of_nonneg_left (hk_edge r hr) (abs_nonneg _)) (by positivity)
      _ = C_e * ((1 / (N : ℝ)) * ∑ r ∈ E, |y' r - y r|) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ C_e * ((1 / (N : ℝ)) * (240 * (N : ℝ) ^ (4 * τ))) := by gcongr
      _ = 480 / (Real.pi * (κ' * Real.pi / 16) ^ 2) *
            ((1 / (N : ℝ)) * (N : ℝ) ^ (4 * τ)) := by dsimp only [C_e]; ring
      _ = 480 / (Real.pi * (κ' * Real.pi / 16) ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          rw [hpow_eq]
  rw [farGAbs_def, hsplit_eq, Finset.sum_union hd2, Finset.sum_union hd1, mul_add, mul_add]
  linarith only [hBL_bnd, hBR_bnd, hE_bnd,
    show (6 / Real.pi) * Δ_b + (6 / Real.pi) * Δ_b = (12 / Real.pi) * Δ_b by ring]

end ProbabilityTheory
