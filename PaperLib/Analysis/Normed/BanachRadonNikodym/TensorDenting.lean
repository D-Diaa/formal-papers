/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BanachRadonNikodym.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.TensorProduct.Series

/-!
# Pure-Tensor Geometry, Ruess–Stegall Dentability, and Extreme Points in Projective Tensors

This module develops pure-tensor unit-ball geometry and denting/extreme-point theorems in the
completed projective tensor product `CompletedProjectiveTensor ℝ X Y = X ⊗̂π Y`, entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cross-norm and unit-ball pure-tensor approximation**:
   * `PaperLib.CompletedProjectiveTensor.norm_tmulL`: `‖tmulL x y‖ = ‖x‖ * ‖y‖` for real
     seminormed spaces `X, Y`.
   * `PaperLib.CompletedProjectiveTensor.closure_convexHull_pureTensor_closedBall_eq`: the closed
     unit ball of `X ⊗̂π Y` is the closed convex hull of `{tmulL x y | ‖x‖ ≤ 1, ‖y‖ ≤ 1}`.
   * `PaperLib.CompletedProjectiveTensor.isClosed_pureTensor_closedBall`: for real Banach spaces
     `X, Y`, the pure-contraction set `{tmulL x y | ‖x‖ ≤ 1, ‖y‖ ≤ 1}` is norm-closed.
2. **Ruess–Stegall denting pure-tensor theorem** (Ruess–Stegall 1982, Theorem 3.1; Ryan 2002,
   Proposition 2.9):
   * `PaperLib.CompletedProjectiveTensor.dentingPoints_closedBall_subset_pureTensor_closedBall`:
     every denting point of the closed unit ball of `X ⊗̂π Y` is a pure tensor `tmulL x y` with
     `‖x‖ ≤ 1` and `‖y‖ ≤ 1`.
   * `PaperLib.CompletedProjectiveTensor.dentingPoints_closedBall_subset_pureTensor` (and
     `mem_dentingPoints_of_tmulL_mem_dentingPoints`): for nontrivial Banach spaces `X, Y` (or
     whenever `u ≠ 0`), every denting point of `B_{X ⊗̂π Y}` is `tmulL x y` with `x` denting in
     `B_X` and `y` denting in `B_Y` (sharpness of nontriviality is witnessed by
     `{0} × C₀(ℕ, ℝ)`).
   * `PaperLib.CompletedProjectiveTensor.stronglyExposedPoints_closedBall_subset_pureTensor` and
     `stronglyExposedPoints_closedBall_subset_pureTensor_closedBall`:
     analogous pure-tensor decompositions for strongly exposed points.
3. **Open extreme-point pure-tensor problem and proved cases**:
   * `PaperLib.CompletedProjectiveTensor.ExtremePointsPureConjecture`: the canonical open problem
     (Ryan 2002, §2.4, p. 43) asking whether every extreme point of `B_{X ⊗̂π Y}` is a pure
     tensor `tmulL x y` with `x ∈ B_X` and `y ∈ B_Y`.
   * `PaperLib.CompletedProjectiveTensor.mem_extremePoints_of_tmulL_mem_extremePoints`: factor
     extreme-point upgrade whenever `tmulL x y ≠ 0`.
   * `PaperLib.CompletedProjectiveTensor.finiteDimensional` and
`PaperLib.CompletedProjectiveTensor.extremePoints_closedBall_subset_pureTensor_of_finiteDimensional`
     establish finite-dimensionality and an unconditional proof for finite-dimensional real normed
     spaces via Carathéodory compactness.
   * `PaperLib.CompletedProjectiveTensor.lpOneEquiv` and
     `PaperLib.CompletedProjectiveTensor.extremePoints_closedBall_lp_one_subset_pureTensor`: the
     linear isometric equivalence `ℓ¹(ι, ℝ) ⊗̂π ℓ¹(κ, ℝ) ≃ₗᵢ[ℝ] ℓ¹(ι × κ, ℝ)` and unconditional
     proof of the extreme-point pure-tensor property for all `ℓ¹(ι, ℝ) ⊗̂π ℓ¹(κ, ℝ)`.

## Main definitions

* `PaperLib.CompletedProjectiveTensor.ExtremePointsPureConjecture`
* `PaperLib.CompletedProjectiveTensor.finiteDimensional`
* `PaperLib.CompletedProjectiveTensor.lpOneEquiv`

## Main results

* `PaperLib.CompletedProjectiveTensor.norm_tmulL`
* `PaperLib.CompletedProjectiveTensor.closure_convexHull_pureTensor_closedBall_eq`
* `PaperLib.CompletedProjectiveTensor.isClosed_pureTensor_closedBall`
* `PaperLib.CompletedProjectiveTensor.dentingPoints_closedBall_subset_pureTensor_closedBall`,
  `PaperLib.CompletedProjectiveTensor.mem_dentingPoints_of_tmulL_mem_dentingPoints`,
  `PaperLib.CompletedProjectiveTensor.dentingPoints_closedBall_subset_pureTensor`
* `PaperLib.CompletedProjectiveTensor.stronglyExposedPoints_closedBall_subset_pureTensor`,
  `PaperLib.CompletedProjectiveTensor.mem_stronglyExposedPoints_of_tmulL_mem_stronglyExposedPoints`,
  `PaperLib.CompletedProjectiveTensor.stronglyExposedPoints_closedBall_subset_pureTensor_closedBall`
* `PaperLib.CompletedProjectiveTensor.extremePointsPureConjecture_def`,
  `PaperLib.CompletedProjectiveTensor.extremePointsPureConjecture_iff`,
  `PaperLib.CompletedProjectiveTensor.mem_extremePoints_of_tmulL_mem_extremePoints`
* `PaperLib.CompletedProjectiveTensor.lpOneEquiv_apply_tmul`,
  `PaperLib.CompletedProjectiveTensor.extremePoints_closedBall_lp_one_subset_pureTensor`,
`PaperLib.CompletedProjectiveTensor.extremePoints_closedBall_subset_pureTensor_of_finiteDimensional`

## References

* W. M. Ruess and C. P. Stegall, *Extreme points in duals of operator spaces*,
  Math. Ann. 261 (1982), no. 4, 535–546, `doi:10.1007/bf01457455`.
* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*,
  Springer Monographs in Mathematics, Springer, 2002, `doi:10.1007/978-1-4471-3903-4`.
* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*,
  Mem. Amer. Math. Soc. 16 (1955), `doi:10.1090/memo/0016`.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*,
  Math. Surveys Monogr. 15, AMS, 1977, `doi:10.1090/surv/015`.
* A. Defant and K. Floret, *Tensor Norms and Operator Ideals*,
  North-Holland, 1993, `doi:10.1016/s0304-0208(08)x7019-7`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal TensorProduct

namespace PaperLib.CompletedProjectiveTensor

open TauCeti (ProjectiveTensor CompletedProjectiveTensor)
open TauCeti.CompletedProjectiveTensor

/-! ### Section 1: Cross-Norm, Closed Convex Hull, and Closedness of Pure Contractions -/

private noncomputable def evalBilin {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : StrongDual ℝ X) (g : StrongDual ℝ Y) : X →L[ℝ] Y →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ f x * g y
          map_add' := fun y₁ y₂ ↦ by simp [map_add, mul_add]
          map_smul' := fun c y ↦ by simp [map_smul, smul_eq_mul, mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add, add_mul]
      map_smul' := fun c x ↦ by ext y; simp [map_smul, smul_eq_mul, mul_assoc] }
    (‖f‖ * ‖g‖) fun x y ↦ by
      change |f x * g y| ≤ ‖f‖ * ‖g‖ * ‖x‖ * ‖y‖
      rw [abs_mul]
      calc |f x| * |g y| ≤ (‖f‖ * ‖x‖) * (‖g‖ * ‖y‖) := by
            gcongr
            · exact f.le_opNorm x
            · exact g.le_opNorm y
        _ = ‖f‖ * ‖g‖ * ‖x‖ * ‖y‖ := by ring

private noncomputable def evalTensor {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : StrongDual ℝ X) (g : StrongDual ℝ Y) :
    StrongDual ℝ (CompletedProjectiveTensor ℝ X Y) :=
  liftIsometry ℝ X Y ℝ (evalBilin f g)

private theorem evalTensor_tmulL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : StrongDual ℝ X) (g : StrongDual ℝ Y) (x : X) (y : Y) :
    evalTensor f g (tmulL x y) = f x * g y := by
  rw [tmulL_apply]
  dsimp only [evalTensor]
  rw [liftIsometry_coe, ProjectiveTensor.liftIsometry_apply_tmul]
  rfl

private theorem norm_evalTensor_le {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : StrongDual ℝ X) (g : StrongDual ℝ Y) :
    ‖evalTensor f g‖ ≤ ‖f‖ * ‖g‖ := by
  dsimp only [evalTensor]
  rw [(liftIsometry ℝ X Y ℝ).norm_map]
  exact LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- The completed projective norm is a cross-norm: `‖tmulL x y‖ = ‖x‖ * ‖y‖`. -/
theorem norm_tmulL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (y : Y) :
    ‖(tmulL x y : CompletedProjectiveTensor ℝ X Y)‖ = ‖x‖ * ‖y‖ := by
  refine le_antisymm ?_ ?_
  · rw [tmulL_apply]
    exact norm_coe_tmul_le x y
  · obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector'' ℝ x
    obtain ⟨g, hg_norm, hgy⟩ := exists_dual_vector'' ℝ y
    let Φ := evalTensor f g
    have hΦ_norm : ‖Φ‖ ≤ 1 := by
      calc ‖Φ‖ ≤ ‖f‖ * ‖g‖ := norm_evalTensor_le f g
        _ ≤ 1 * 1 := mul_le_mul hf_norm hg_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖x‖ * ‖y‖ = |f x * g y| := by
          rw [hfx, hgy]
          simp
      _ = ‖Φ (tmulL x y)‖ := by rw [← Real.norm_eq_abs, evalTensor_tmulL]
      _ ≤ ‖Φ‖ * ‖(tmulL x y : CompletedProjectiveTensor ℝ X Y)‖ := Φ.le_opNorm _
      _ ≤ 1 * ‖(tmulL x y : CompletedProjectiveTensor ℝ X Y)‖ :=
          mul_le_mul_of_nonneg_right hΦ_norm (norm_nonneg _)
      _ = ‖(tmulL x y : CompletedProjectiveTensor ℝ X Y)‖ := one_mul _

/-- The closed unit ball of `CompletedProjectiveTensor ℝ X Y` equals the closed convex hull of
pure contractions `tmulL x y` with `x ∈ closedBall 0 1` and `y ∈ closedBall 0 1`. -/
theorem closure_convexHull_pureTensor_closedBall_eq (X Y : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    closure (convexHull ℝ {u : CompletedProjectiveTensor ℝ X Y |
      ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y}) =
      Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := by
  let P : Set (CompletedProjectiveTensor ℝ X Y) :=
    {u | ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y}
  refine subset_antisymm ?_ ?_
  · refine closure_minimal
      (convexHull_min ?_ (convex_closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1))
      isClosed_closedBall
    rintro u ⟨x, hx, y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL]
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ := 1 - min (1 / 2 : ℝ) (ε / 4)
    have hr_pos : 0 < r := by
      have : min (1 / 2 : ℝ) (ε / 4) ≤ 1 / 2 := min_le_left _ _
      linarith
    have hr_lt_one : r < 1 := by
      have : 0 < min (1 / 2 : ℝ) (ε / 4) := lt_min (by norm_num) (by positivity)
      linarith
    have h1r_lt : 1 - r < ε / 2 := by
      have : min (1 / 2 : ℝ) (ε / 4) ≤ ε / 4 := min_le_right _ _
      linarith
    have hru_lt : ‖r • u‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      calc r * ‖u‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hu hr_pos.le
        _ = r := mul_one r
        _ < 1 := hr_lt_one
    obtain ⟨x, y, hsum, hcost_sum, hcost_lt⟩ := exists_hasSum_tmul_of_norm_lt (r • u) hru_lt
    have h0_mem : (0 : CompletedProjectiveTensor ℝ X Y) ∈ P :=
      ⟨0, by simp, 0, by simp, by simp⟩
    let w : ℕ → ℝ := fun n ↦ ‖x n‖ * ‖y n‖
    let p : ℕ → CompletedProjectiveTensor ℝ X Y := fun n ↦
      if ‖x n‖ = 0 then 0
      else if ‖y n‖ = 0 then 0
      else tmulL ((‖x n‖)⁻¹ • x n) ((‖y n‖)⁻¹ • y n)
    have hp_mem : ∀ n, p n ∈ P := fun n ↦ by
      dsimp only [p]
      split_ifs with hx0 hy0
      · exact h0_mem
      · exact h0_mem
      · refine ⟨(‖x n‖)⁻¹ • x n, ?_, (‖y n‖)⁻¹ • y n, ?_, rfl⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx0]
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hy0]
    have hterm_eq : ∀ n, w n • p n =
        ((⟨x n ⊗ₜ y n⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y) := fun n ↦ by
      rw [← tmulL_apply]
      dsimp only [w, p]
      split_ifs with hx0 hy0
      · have h0 : (tmulL (x n) (y n) : CompletedProjectiveTensor ℝ X Y) = 0 :=
          norm_eq_zero.mp (by rw [norm_tmulL, hx0, zero_mul])
        rw [smul_zero, h0]
      · have h0 : (tmulL (x n) (y n) : CompletedProjectiveTensor ℝ X Y) = 0 :=
          norm_eq_zero.mp (by rw [norm_tmulL, hy0, mul_zero])
        rw [smul_zero, h0]
      · rw [map_smul, map_smul, smul_apply, smul_smul, smul_smul]
        have hinv : ‖x n‖ * ‖y n‖ * (‖y n‖)⁻¹ * (‖x n‖)⁻¹ = 1 := by field_simp
        rw [hinv, one_smul]
    have hpartial_mem : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ((⟨x n ⊗ₜ y n⟩ : ProjectiveTensor ℝ X Y) :
          CompletedProjectiveTensor ℝ X Y) ∈ convexHull ℝ P := fun N ↦ by
      let W : ℝ := ∑ n ∈ Finset.range N, w n
      have hW_le : W ≤ 1 := by
        have := hcost_sum.sum_le_tsum (Finset.range N) (fun n _ ↦ by positivity)
        exact this.trans hcost_lt.le
      have hW_nn : ∀ n ∈ Finset.range N, 0 ≤ w n := fun n _ ↦ by dsimp only [w]; positivity
      have hsum_eq : ∑ n ∈ Finset.range N, ((⟨x n ⊗ₜ y n⟩ : ProjectiveTensor ℝ X Y) :
          CompletedProjectiveTensor ℝ X Y) =
          (∑ n ∈ Finset.range N, w n • p n) + (1 - W) • (0 : CompletedProjectiveTensor ℝ X Y) := by
        simp_rw [hterm_eq, smul_zero, add_zero]
      rw [hsum_eq]
      let ι := Option (Fin N)
      let f_w : ι → ℝ := fun o ↦ match o with | none => 1 - W | some i => w i.1
      let f_p : ι → CompletedProjectiveTensor ℝ X Y :=
        fun o ↦ match o with | none => 0 | some i => p i.1
      have hmem_conv : ∑ o : ι, f_w o • f_p o ∈ convexHull ℝ P := by
        refine (convex_convexHull ℝ P).sum_mem (fun o _ ↦ ?_) ?_ ?_
        · cases o with
          | none => exact sub_nonneg.mpr hW_le
          | some i => exact hW_nn i.1 (Finset.mem_range.mpr i.2)
        · rw [Fintype.sum_option]
          dsimp only [f_w]
          rw [Fin.sum_univ_eq_sum_range]
          ring
        · intro o _
          cases o with
          | none => exact subset_convexHull ℝ P h0_mem
          | some i => exact subset_convexHull ℝ P (hp_mem i.1)
      have hsum_opt : ∑ o : ι, f_w o • f_p o =
          (∑ n ∈ Finset.range N, w n • p n) + (1 - W) • (0 : CompletedProjectiveTensor ℝ X Y) := by
        rw [Fintype.sum_option]
        dsimp only [f_w, f_p]
        rw [Fin.sum_univ_eq_sum_range (f := fun n ↦ w n • p n), add_comm]
      exact hsum_opt ▸ hmem_conv
    have htend := hsum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (ε / 2) (by positivity)
    refine ⟨∑ n ∈ Finset.range N, ((⟨x n ⊗ₜ y n⟩ : ProjectiveTensor ℝ X Y) :
      CompletedProjectiveTensor ℝ X Y), hpartial_mem N, ?_⟩
    have hdist_ru : dist (r • u) u ≤ (1 - r) * ‖u‖ := by
      rw [dist_eq_norm]
      have hsub : r • u - u = (r - 1) • u := by module
      rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hr_lt_one.le), neg_sub]
    have hdist_sN := hN N le_rfl
    calc dist u (∑ n ∈ Finset.range N, ((⟨x n ⊗ₜ y n⟩ : ProjectiveTensor ℝ X Y) :
          CompletedProjectiveTensor ℝ X Y))
        ≤ dist u (r • u) + dist (r • u) (∑ n ∈ Finset.range N,
          ((⟨x n ⊗ₜ y n⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y)) :=
          dist_triangle _ _ _
      _ = dist (r • u) u + dist (r • u) _ := by rw [dist_comm u (r • u)]
      _ < (1 - r) * ‖u‖ + ε / 2 := by
          rw [dist_comm] at hdist_sN
          exact add_lt_add_of_le_of_lt hdist_ru hdist_sN
      _ ≤ (1 - r) * 1 + ε / 2 := by gcongr
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε

private noncomputable def leftActionL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (f : StrongDual ℝ X) :
    CompletedProjectiveTensor ℝ X Y →L[ℝ] Y :=
  liftIsometry ℝ X Y Y (LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ f x • y
          map_add' := fun y₁ y₂ ↦ smul_add _ _ _
          map_smul' := fun c y ↦ by simp [smul_smul, mul_comm] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add, add_smul]
      map_smul' := fun c x ↦ by ext y; simp [map_smul, smul_smul] }
    ‖f‖ fun x y ↦ by
      change ‖f x • y‖ ≤ ‖f‖ * ‖x‖ * ‖y‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (f.le_opNorm x) (norm_nonneg y))

private theorem leftActionL_tmulL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : StrongDual ℝ X) (x : X) (y : Y) :
    leftActionL f (tmulL x y) = f x • y := by
  rw [tmulL_apply]
  dsimp only [leftActionL]
  rw [liftIsometry_coe, ProjectiveTensor.liftIsometry_apply_tmul]
  rfl

private noncomputable def rightActionL {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (g : StrongDual ℝ Y) :
    CompletedProjectiveTensor ℝ X Y →L[ℝ] X :=
  liftIsometry ℝ X Y X (LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ g y • x
          map_add' := fun y₁ y₂ ↦ by simp [map_add, add_smul]
          map_smul' := fun c y ↦ by simp [map_smul, smul_smul] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [smul_add]
      map_smul' := fun c x ↦ by ext y; simp [smul_smul, mul_comm] }
    ‖g‖ fun x y ↦ by
      change ‖g y • x‖ ≤ ‖g‖ * ‖x‖ * ‖y‖
      rw [norm_smul, Real.norm_eq_abs]
      calc |g y| * ‖x‖ ≤ (‖g‖ * ‖y‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (g.le_opNorm y) (norm_nonneg x)
        _ = ‖g‖ * ‖x‖ * ‖y‖ := by ring)

private theorem rightActionL_tmulL {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : StrongDual ℝ Y) (x : X) (y : Y) :
    rightActionL g (tmulL x y) = g y • x := by
  rw [tmulL_apply]
  dsimp only [rightActionL]
  rw [liftIsometry_coe, ProjectiveTensor.liftIsometry_apply_tmul]
  rfl

/-- For real Banach spaces `X` and `Y`, the set of pure contractions `tmulL x y`
(`x ∈ closedBall 0 1`, `y ∈ closedBall 0 1`) is norm-closed in `CompletedProjectiveTensor ℝ X Y`.
-/
theorem isClosed_pureTensor_closedBall (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    IsClosed {u : CompletedProjectiveTensor ℝ X Y |
      ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y} := by
  rw [← isSeqClosed_iff_isClosed]
  intro s u hs hlim
  choose x hx_ball y hy_ball hs_eq using hs
  have hsu : Tendsto (fun n ↦ (tmulL (x n) (y n) : CompletedProjectiveTensor ℝ X Y)) atTop (𝓝 u) :=
    hlim.congr fun n ↦ hs_eq n
  by_cases hu0 : u = 0
  · refine ⟨0, by simp, 0, by simp, ?_⟩
    subst hu0
    simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hmetric := Metric.tendsto_atTop.mp hsu (‖u‖ / 3) (by positivity)
  obtain ⟨N, hN⟩ := hmetric
  have hdistN : ‖(tmulL (x N) (y N) : CompletedProjectiveTensor ℝ X Y) - u‖ < ‖u‖ / 3 := by
    simpa [dist_eq_norm] using hN N le_rfl
  have hnormN_pos :
      (2 / 3 : ℝ) * ‖u‖ < ‖(tmulL (x N) (y N) : CompletedProjectiveTensor ℝ X Y)‖ := by
    have htr : ‖u‖ - ‖(tmulL (x N) (y N) : CompletedProjectiveTensor ℝ X Y)‖ ≤
        ‖(tmulL (x N) (y N) : CompletedProjectiveTensor ℝ X Y) - u‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    linarith
  rw [norm_tmulL] at hnormN_pos
  have hxN_ne : ‖x N‖ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hnormN_pos; linarith
  have hyN_ne : ‖y N‖ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hnormN_pos; linarith
  obtain ⟨f₀, hf₀_norm, hf₀_val⟩ := exists_dual_vector ℝ (x N) hxN_ne
  obtain ⟨g₀, hg₀_norm, hg₀_val⟩ := exists_dual_vector ℝ (y N) hyN_ne
  let Φ₀ := evalTensor f₀ g₀
  have hΦ₀_norm : ‖Φ₀‖ ≤ 1 := by
    calc ‖Φ₀‖ ≤ ‖f₀‖ * ‖g₀‖ := norm_evalTensor_le f₀ g₀
      _ = 1 * 1 := by rw [hf₀_norm, hg₀_norm]
      _ = 1 := one_mul 1
  have hΦ₀_u_pos : 0 < Φ₀ u := by
    have hdiff : |Φ₀ (tmulL (x N) (y N)) - Φ₀ u| < ‖u‖ / 3 := by
      rw [← map_sub, ← Real.norm_eq_abs]
      calc ‖Φ₀ (tmulL (x N) (y N) - u)‖ ≤ ‖Φ₀‖ * ‖tmulL (x N) (y N) - u‖ := Φ₀.le_opNorm _
        _ ≤ 1 * ‖tmulL (x N) (y N) - u‖ := mul_le_mul_of_nonneg_right hΦ₀_norm (norm_nonneg _)
        _ = ‖tmulL (x N) (y N) - u‖ := one_mul _
        _ < ‖u‖ / 3 := hdistN
    have hvalN : Φ₀ (tmulL (x N) (y N)) = ‖x N‖ * ‖y N‖ := by
      rw [evalTensor_tmulL, hf₀_val, hg₀_val]
      rfl
    rw [hvalN, abs_sub_lt_iff] at hdiff
    linarith
  have hΦ₀_lim : Tendsto (fun n ↦ f₀ (x n) * g₀ (y n)) atTop (𝓝 (Φ₀ u)) := by
    have h1 := (Φ₀.continuous.tendsto u).comp hsu
    refine h1.congr fun n ↦ ?_
    exact evalTensor_tmulL f₀ g₀ (x n) (y n)
  have hLY_lim : Tendsto (fun n ↦ f₀ (x n) • y n) atTop (𝓝 (leftActionL f₀ u)) := by
    have h1 := ((leftActionL f₀).continuous.tendsto u).comp hsu
    refine h1.congr fun n ↦ ?_
    exact leftActionL_tmulL f₀ (x n) (y n)
  have hf₀_mem : ∀ n, f₀ (x n) ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦ by
    have hle : |f₀ (x n)| ≤ 1 := by
      calc |f₀ (x n)| = ‖f₀ (x n)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f₀‖ * ‖x n‖ := f₀.le_opNorm (x n)
        _ ≤ 1 * 1 := by
            gcongr
            · exact hf₀_norm.le
            · simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball n
        _ = 1 := one_mul 1
    exact abs_le.mp hle
  obtain ⟨α, -, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hf₀_mem
  have hΦ₀_sub : Tendsto (fun k ↦ f₀ (x (φ k)) * g₀ (y (φ k))) atTop (𝓝 (Φ₀ u)) :=
    hΦ₀_lim.comp hφ_mono.tendsto_atTop
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hzero : Tendsto (fun k ↦ f₀ (x (φ k)) * g₀ (y (φ k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k ↦ |f₀ (x (φ k))|)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have hg_le : |g₀ (y (φ k))| ≤ 1 := by
          calc |g₀ (y (φ k))| = ‖g₀ (y (φ k))‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖g₀‖ * ‖y (φ k)‖ := g₀.le_opNorm _
            _ ≤ 1 * 1 := by
                gcongr
                · exact hg₀_norm.le
                · simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball (φ k)
            _ = 1 := one_mul 1
        exact mul_le_of_le_one_right (abs_nonneg _) hg_le
      · simpa [Function.comp_def] using
          (continuous_abs.tendsto (0 : ℝ)).comp (hα0 ▸ hφ_lim)
    have heq := tendsto_nhds_unique hΦ₀_sub hzero
    linarith
  let y_lim : Y := α⁻¹ • leftActionL f₀ u
  have hy_sub_lim : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 y_lim) := by
    have hinv : Tendsto (fun k ↦ (f₀ (x (φ k)))⁻¹) atTop (𝓝 α⁻¹) := hφ_lim.inv₀ hα_ne
    have hsmul := hinv.smul (hLY_lim.comp hφ_mono.tendsto_atTop)
    have hev : ∀ᶠ k in atTop, (f₀ (x (φ k)))⁻¹ • (f₀ (x (φ k)) • y (φ k)) = y (φ k) := by
      filter_upwards [(hφ_lim.eventually_ne hα_ne)] with k hk
      dsimp at hk
      rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
    exact hsmul.congr' hev
  have hy_lim_ball : y_lim ∈ Metric.closedBall (0 : Y) 1 :=
    isClosed_closedBall.mem_of_tendsto hy_sub_lim (Eventually.of_forall fun k ↦ hy_ball (φ k))
  have hy_lim_ne : y_lim ≠ 0 := by
    intro hy0
    have hg_sub := (g₀.continuous.tendsto y_lim).comp hy_sub_lim
    have hprod := hφ_lim.mul hg_sub
    rw [hy0, map_zero, mul_zero] at hprod
    have heq := tendsto_nhds_unique hΦ₀_sub hprod
    linarith
  obtain ⟨g₁, -, hg₁_val⟩ := exists_dual_vector ℝ y_lim (norm_ne_zero_iff.mpr hy_lim_ne)
  have hg₁_sub : Tendsto (fun k ↦ g₁ (y (φ k))) atTop (𝓝 ‖y_lim‖) := by
    have h := (g₁.continuous.tendsto y_lim).comp hy_sub_lim
    simpa [Function.comp_def, hg₁_val] using h
  have hLX_lim : Tendsto (fun n ↦ g₁ (y n) • x n) atTop (𝓝 (rightActionL g₁ u)) := by
    have h1 := ((rightActionL g₁).continuous.tendsto u).comp hsu
    refine h1.congr fun n ↦ ?_
    exact rightActionL_tmulL g₁ (x n) (y n)
  let x_lim : X := ‖y_lim‖⁻¹ • rightActionL g₁ u
  have hx_sub_lim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 x_lim) := by
    have hy_norm_ne : ‖y_lim‖ ≠ 0 := norm_ne_zero_iff.mpr hy_lim_ne
    have hinv : Tendsto (fun k ↦ (g₁ (y (φ k)))⁻¹) atTop (𝓝 ‖y_lim‖⁻¹) :=
      hg₁_sub.inv₀ hy_norm_ne
    have hsmul := hinv.smul (hLX_lim.comp hφ_mono.tendsto_atTop)
    have hev : ∀ᶠ k in atTop, (g₁ (y (φ k)))⁻¹ • (g₁ (y (φ k)) • x (φ k)) = x (φ k) := by
      filter_upwards [(hg₁_sub.eventually_ne hy_norm_ne)] with k hk
      dsimp at hk
      rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
    exact hsmul.congr' hev
  have hx_lim_ball : x_lim ∈ Metric.closedBall (0 : X) 1 :=
    isClosed_closedBall.mem_of_tendsto hx_sub_lim (Eventually.of_forall fun k ↦ hx_ball (φ k))
  have htmul_sub : Tendsto (fun k ↦ (tmulL (x (φ k)) (y (φ k)) : CompletedProjectiveTensor ℝ X Y))
      atTop (𝓝 (tmulL x_lim y_lim)) :=
    (tmulL (𝕜 := ℝ) (E := X) (F := Y)).continuous₂.tendsto (x_lim, y_lim) |>.comp
      (hx_sub_lim.prodMk_nhds hy_sub_lim)
  refine ⟨x_lim, hx_lim_ball, y_lim, hy_lim_ball, ?_⟩
  exact tendsto_nhds_unique (hsu.comp hφ_mono.tendsto_atTop) htmul_sub

/-! ### Section 2: Ruess–Stegall Denting and Strongly Exposed Pure-Tensor Theorems -/

/-- Every denting point of the closed unit ball of `CompletedProjectiveTensor ℝ X Y` (for real
Banach spaces `X, Y`) is a pure contraction `tmulL x y` with `x ∈ closedBall 0 1` and
`y ∈ closedBall 0 1`. -/
theorem dentingPoints_closedBall_subset_pureTensor_closedBall
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {u : CompletedProjectiveTensor ℝ X Y}
    (hu : u ∈ PaperLib.BanachRadonNikodym.dentingPoints
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1)) :
    ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y := by
  let P : Set (CompletedProjectiveTensor ℝ X Y) :=
    {v | ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, v = tmulL x y}
  by_contra hnot
  have hu_notP : u ∉ P := hnot
  have hP_closed : IsClosed P := isClosed_pureTensor_closedBall X Y
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hP_closed.isOpen_compl u hu_notP
  have hP_sub :
      P ⊆ Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 \ Metric.ball u ε := by
    intro v hv
    refine ⟨?_, fun hvb ↦ hball hvb hv⟩
    rcases hv with ⟨x, hx, y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL]
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hcl_eq : closure (convexHull ℝ P) =
      Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 :=
    closure_convexHull_pureTensor_closedBall_eq X Y
  have hmem : u ∈ closure (convexHull ℝ
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 \ Metric.ball u ε)) := by
    have h1 : u ∈ closure (convexHull ℝ P) := hcl_eq.symm ▸ hu.1
    exact closure_mono (convexHull_mono hP_sub) h1
  exact hu.2 ε hε hmem

private theorem norm_eq_one_of_mem_extremePoints_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E} (hu : u ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ)
    (hne : u ≠ 0) : ‖u‖ = 1 := by
  have hu_le : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
  by_contra hlt_ne
  have hlt : ‖u‖ < 1 := lt_of_le_of_ne hu_le hlt_ne
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
  let u₁ : E := (‖u‖⁻¹) • u
  let u₂ : E := 0
  have hu₁_mem : u₁ ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hu_pos.ne']
  have hu₂_mem : u₂ ∈ Metric.closedBall (0 : E) 1 := by simp [u₂]
  have hseg : u ∈ openSegment ℝ u₁ u₂ := by
    refine ⟨‖u‖, 1 - ‖u‖, hu_pos, sub_pos.mpr hlt, by ring, ?_⟩
    simp only [u₁, u₂, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  have heq := (mem_extremePoints_iff_left.mp hu).2 u₁ hu₁_mem u₂ hu₂_mem hseg
  rw [show u₁ = (‖u‖⁻¹) • u from rfl] at heq
  have hnorm := congrArg norm heq
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hu_pos.ne'] at hnorm
  exact hlt_ne hnorm.symm

private theorem dentingPoints_image_of_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →ₗᵢ[ℝ] F) {x : E} (hx_ball : x ∈ Metric.closedBall (0 : E) 1)
    (hTu : T x ∈ PaperLib.BanachRadonNikodym.dentingPoints (Metric.closedBall (0 : F) 1)) :
    x ∈ PaperLib.BanachRadonNikodym.dentingPoints (Metric.closedBall (0 : E) 1) := by
  refine ⟨hx_ball, fun ε hε hmem ↦ ?_⟩
  have hT_sub : T '' (Metric.closedBall (0 : E) 1 \ Metric.ball x ε) ⊆
      Metric.closedBall (0 : F) 1 \ Metric.ball (T x) ε := by
    rintro _ ⟨z, ⟨hz_ball, hz_not⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, T.norm_map]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
    · rw [Metric.mem_ball, T.dist_map]
      exact hz_not
  have hT_cl : T '' closure (convexHull ℝ (Metric.closedBall (0 : E) 1 \ Metric.ball x ε)) ⊆
      closure (convexHull ℝ (Metric.closedBall (0 : F) 1 \ Metric.ball (T x) ε)) := by
    rintro _ ⟨w, hw, rfl⟩
    have hw1 : T.toLinearMap w ∈ closure (T.toLinearMap '' convexHull ℝ
        (Metric.closedBall (0 : E) 1 \ Metric.ball x ε)) :=
      image_closure_subset_closure_image T.continuous ⟨w, hw, rfl⟩
    rw [LinearMap.image_convexHull T.toLinearMap] at hw1
    exact closure_mono (convexHull_mono hT_sub) hw1
  exact hTu.2 ε hε (hT_cl ⟨x, hmem, rfl⟩)

private theorem ne_zero_of_mem_extremePoints_closedBall_of_nontrivial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {u : E}
    (hu : u ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ) : u ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  let v : E := ‖a‖⁻¹ • a
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hv_mem : v ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hv_norm]
  have hnv_mem : -v ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hv_norm]
  have hseg : (0 : E) ∈ openSegment ℝ v (-v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  rw [h0] at hu
  have heq := (mem_extremePoints_iff_left.mp hu).2 v hv_mem (-v) hnv_mem hseg
  rw [heq, norm_zero] at hv_norm
  exact one_ne_zero hv_norm.symm

private theorem norm_eq_one_of_tmulL_mem_extremePoints {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {y : Y}
    (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : Y) 1)
    (hu : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ∈
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1).extremePoints ℝ)
    (hne : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ≠ 0) :
    ‖x‖ = 1 ∧ ‖y‖ = 1 := by
  have hu_norm : ‖(tmulL x y : CompletedProjectiveTensor ℝ X Y)‖ = 1 :=
    norm_eq_one_of_mem_extremePoints_closedBall hu hne
  rw [norm_tmulL] at hu_norm
  have hx_le : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_le : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  exact ⟨le_antisymm hx_le (by nlinarith [norm_nonneg x, norm_nonneg y]),
    le_antisymm hy_le (by nlinarith [norm_nonneg x, norm_nonneg y])⟩

private theorem nontrivial_completedProjectiveTensor {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] :
    Nontrivial (CompletedProjectiveTensor ℝ X Y) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  refine ⟨⟨tmulL x₀ y₀, 0, fun h0 ↦ ?_⟩⟩
  have hnorm := congrArg norm h0
  rw [norm_tmulL, norm_zero] at hnorm
  rcases mul_eq_zero.mp hnorm with hx | hy
  · exact hx₀ (norm_eq_zero.mp hx)
  · exact hy₀ (norm_eq_zero.mp hy)

/-- If a nonzero pure contraction `tmulL x y` is a denting point of the unit ball of
`CompletedProjectiveTensor ℝ X Y`, then `x` and `y` are denting points of the unit balls of `X`
and `Y` respectively. -/
theorem mem_dentingPoints_of_tmulL_mem_dentingPoints
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : X} {y : Y} (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : Y) 1)
    (hu : tmulL x y ∈ PaperLib.BanachRadonNikodym.dentingPoints
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1))
    (hne : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ≠ 0) :
    x ∈ PaperLib.BanachRadonNikodym.dentingPoints (Metric.closedBall (0 : X) 1) ∧
      y ∈ PaperLib.BanachRadonNikodym.dentingPoints (Metric.closedBall (0 : Y) 1) := by
  obtain ⟨hx_norm, hy_norm⟩ := norm_eq_one_of_tmulL_mem_extremePoints hx hy
    (PaperLib.BanachRadonNikodym.dentingPoints_subset_extremePoints hu) hne
  let T_left : X →ₗᵢ[ℝ] CompletedProjectiveTensor ℝ X Y :=
    { toLinearMap := ((tmulL (𝕜 := ℝ) (E := X) (F := Y)).flip y).toLinearMap
      norm_map' := fun z ↦ by
        change ‖(tmulL z y : CompletedProjectiveTensor ℝ X Y)‖ = ‖z‖
        rw [norm_tmulL, hy_norm, mul_one] }
  let T_right : Y →ₗᵢ[ℝ] CompletedProjectiveTensor ℝ X Y :=
    { toLinearMap := (tmulL (𝕜 := ℝ) (E := X) (F := Y) x).toLinearMap
      norm_map' := fun w ↦ by
        change ‖(tmulL x w : CompletedProjectiveTensor ℝ X Y)‖ = ‖w‖
        rw [norm_tmulL, hx_norm, one_mul] }
  have huL : T_left x ∈ PaperLib.BanachRadonNikodym.dentingPoints
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1) :=
    hu
  have huR : T_right y ∈ PaperLib.BanachRadonNikodym.dentingPoints
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1) :=
    hu
  exact ⟨dentingPoints_image_of_linearIsometry T_left hx huL,
    dentingPoints_image_of_linearIsometry T_right hy huR⟩

/-- **Ruess–Stegall denting pure-tensor theorem** (Ruess–Stegall 1982, Theorem 3.1; Ryan 2002,
Proposition 2.9): for nontrivial real Banach spaces `X, Y`, every denting point of the closed unit
ball of `CompletedProjectiveTensor ℝ X Y` has the form `tmulL x y` where `x` is a denting point of
`closedBall (0 : X) 1` and `y` is a denting point of `closedBall (0 : Y) 1`.

Nontriviality of both factors is sharp: if `X = {0}` and `Y = C₀(ℕ, ℝ)`, then `X ⊗̂π Y = {0}` has
denting point `0`, whereas `closedBall (0 : C₀(ℕ, ℝ)) 1` has no denting points. -/
theorem dentingPoints_closedBall_subset_pureTensor
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Nontrivial Y]
    {u : CompletedProjectiveTensor ℝ X Y}
    (hu : u ∈ PaperLib.BanachRadonNikodym.dentingPoints
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1)) :
    ∃ x ∈ PaperLib.BanachRadonNikodym.dentingPoints (Metric.closedBall (0 : X) 1),
      ∃ y ∈ PaperLib.BanachRadonNikodym.dentingPoints (Metric.closedBall (0 : Y) 1),
        u = tmulL x y := by
  have : Nontrivial (CompletedProjectiveTensor ℝ X Y) := nontrivial_completedProjectiveTensor
  obtain ⟨x, hx, y, hy, rfl⟩ := dentingPoints_closedBall_subset_pureTensor_closedBall hu
  have hne : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ≠ 0 :=
    ne_zero_of_mem_extremePoints_closedBall_of_nontrivial
      (PaperLib.BanachRadonNikodym.dentingPoints_subset_extremePoints hu)
  obtain ⟨hxd, hyd⟩ := mem_dentingPoints_of_tmulL_mem_dentingPoints hx hy hu hne
  exact ⟨x, hxd, y, hyd, rfl⟩

/-- Every strongly exposed point of the closed unit ball of `CompletedProjectiveTensor ℝ X Y` (for
real Banach spaces `X, Y`) is a pure contraction `tmulL x y` with `x ∈ closedBall 0 1` and
`y ∈ closedBall 0 1`. -/
theorem stronglyExposedPoints_closedBall_subset_pureTensor_closedBall
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {u : CompletedProjectiveTensor ℝ X Y}
    (hu : u ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1)) :
    ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y :=
  dentingPoints_closedBall_subset_pureTensor_closedBall
    (PaperLib.BanachRadonNikodym.stronglyExposedPoints_subset_dentingPoints hu)

/-- If a nonzero pure contraction `tmulL x y` is a strongly exposed point of the closed unit ball
of `CompletedProjectiveTensor ℝ X Y`, then `x` and `y` are strongly exposed points of the unit
balls of `X` and `Y`. -/
theorem mem_stronglyExposedPoints_of_tmulL_mem_stronglyExposedPoints
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : X} {y : Y} (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : Y) 1)
    (hu : tmulL x y ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1))
    (hne : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ≠ 0) :
    x ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ (Metric.closedBall (0 : X) 1) ∧
      y ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ (Metric.closedBall (0 : Y) 1) := by
  obtain ⟨hx_norm, hy_norm⟩ := norm_eq_one_of_tmulL_mem_extremePoints hx hy
    (PaperLib.BanachRadonNikodym.stronglyExposedPoints_subset_extremePoints ℝ hu) hne
  obtain ⟨-, l, hl_max, hl_seq⟩ := hu
  refine ⟨⟨hx, l.comp (tmulL.flip y), fun z hz ↦ ?_, fun z_seq hz_ball hz_lim ↦ ?_⟩,
    ⟨hy, l.comp (tmulL x), fun w hw ↦ ?_, fun w_seq hw_ball hw_lim ↦ ?_⟩⟩
  · have htz : tmulL z y ∈ Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL, hy_norm, mul_one]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact hl_max (tmulL z y) htz
  · have htz_ball : ∀ n, tmulL (z_seq n) y ∈
        Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL, hy_norm, mul_one]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball n
    have htz_lim := hl_seq (fun n ↦ tmulL (z_seq n) y) htz_ball hz_lim
    rw [Metric.tendsto_atTop] at htz_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htz_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    have hsub : (tmulL (z_seq n) y : CompletedProjectiveTensor ℝ X Y) - tmulL x y =
        tmulL (z_seq n - x) y := by
      rw [map_sub, sub_apply]
    rw [dist_eq_norm, hsub, norm_tmulL, hy_norm, mul_one, ← dist_eq_norm] at hd
    exact hd
  · have htw : tmulL x w ∈ Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL, hx_norm, one_mul]
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact hl_max (tmulL x w) htw
  · have htw_ball : ∀ n, tmulL x (w_seq n) ∈
        Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL, hx_norm, one_mul]
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball n
    have htw_lim := hl_seq (fun n ↦ tmulL x (w_seq n)) htw_ball hw_lim
    rw [Metric.tendsto_atTop] at htw_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htw_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [dist_eq_norm, ← (tmulL x).map_sub] at hd
    rwa [norm_tmulL, hx_norm, one_mul, ← dist_eq_norm] at hd

/-- For nontrivial real Banach spaces `X, Y`, every strongly exposed point of the closed unit ball
of `CompletedProjectiveTensor ℝ X Y` has the form `tmulL x y` where `x` and `y` are strongly
exposed points of `closedBall (0 : X) 1` and `closedBall (0 : Y) 1`. -/
theorem stronglyExposedPoints_closedBall_subset_pureTensor
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Nontrivial Y]
    {u : CompletedProjectiveTensor ℝ X Y}
    (hu : u ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1)) :
    ∃ x ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ (Metric.closedBall (0 : X) 1),
      ∃ y ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ (Metric.closedBall (0 : Y) 1),
        u = tmulL x y := by
  have : Nontrivial (CompletedProjectiveTensor ℝ X Y) := nontrivial_completedProjectiveTensor
  obtain ⟨x, hx, y, hy, rfl⟩ := stronglyExposedPoints_closedBall_subset_pureTensor_closedBall hu
  have hne : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ≠ 0 :=
    ne_zero_of_mem_extremePoints_closedBall_of_nontrivial
      (PaperLib.BanachRadonNikodym.stronglyExposedPoints_subset_extremePoints ℝ hu)
  obtain ⟨hxs, hys⟩ := mem_stronglyExposedPoints_of_tmulL_mem_stronglyExposedPoints hx hy hu hne
  exact ⟨x, hxs, y, hys, rfl⟩

/-! ### Section 3: Open Extreme-Point Pure-Tensor Conjecture and Proved Cases -/

/-- The **open extreme-point pure-tensor problem** for completed projective tensor products
(Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002, §2.4, p. 43;
D. Werner, 2002): every extreme point of the closed unit ball of `CompletedProjectiveTensor ℝ X Y`
is a pure contraction `tmulL x y` with `x ∈ closedBall (0 : X) 1` and `y ∈ closedBall (0 : Y) 1`.

Formulating the conclusion on `closedBall 0 1` matches Ryan (2002) and avoids degenerate collapse
when one factor is `{0}` and the other has an extreme-point-free unit ball such as `C₀(ℕ, ℝ)`;
whenever `tmulL x y ≠ 0`, `mem_extremePoints_of_tmulL_mem_extremePoints` upgrades `x` and `y` to
extreme points of `closedBall (0 : X) 1` and `closedBall (0 : Y) 1`. -/
@[expose] def ExtremePointsPureConjecture (X Y : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ u ∈ (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1).extremePoints ℝ,
    ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y

/-- Definitional unfolding of `ExtremePointsPureConjecture`. -/
theorem extremePointsPureConjecture_def (X Y : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ExtremePointsPureConjecture X Y =
      (∀ u ∈ (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1).extremePoints ℝ,
        ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y) :=
  rfl

/-- Characterization of `ExtremePointsPureConjecture`. -/
@[grind =]
theorem extremePointsPureConjecture_iff (X Y : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ExtremePointsPureConjecture X Y ↔
      (∀ u ∈ (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1).extremePoints ℝ,
        ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y) :=
  Iff.rfl

/-- Whenever a nonzero pure contraction `tmulL x y` is an extreme point of the closed unit ball of
`CompletedProjectiveTensor ℝ X Y`, both factors `x` and `y` are extreme points of their respective
closed unit balls. -/
theorem mem_extremePoints_of_tmulL_mem_extremePoints
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : X} {y : Y} (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : Y) 1)
    (hu : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ∈
      (Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1).extremePoints ℝ)
    (hne : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ≠ 0) :
    x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ ∧
      y ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ := by
  obtain ⟨hx_norm, hy_norm⟩ := norm_eq_one_of_tmulL_mem_extremePoints hx hy hu hne
  refine ⟨mem_extremePoints_iff_left.mpr ⟨hx, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩,
    mem_extremePoints_iff_left.mpr ⟨hy, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩⟩
  · have ht₁ : tmulL x₁ y ∈ Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL, hy_norm, mul_one]
      simpa [Metric.mem_closedBall, dist_zero_right] using hx₁
    have ht₂ : tmulL x₂ y ∈ Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL, hy_norm, mul_one]
      simpa [Metric.mem_closedBall, dist_zero_right] using hx₂
    have hseg : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ∈
        openSegment ℝ (tmulL x₁ y) (tmulL x₂ y) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      change a • tmulL x₁ y + b • tmulL x₂ y = tmulL x y
      rw [← smul_apply, ← map_smul, ← smul_apply, ← map_smul, ← add_apply, ← map_add, hcomb]
    have heq := (mem_extremePoints_iff_left.mp hu).2 _ ht₁ _ ht₂ hseg
    have hdiff : (tmulL (x₁ - x) y : CompletedProjectiveTensor ℝ X Y) = 0 := by
      rw [map_sub, sub_apply, heq, sub_self]
    have hnorm0 := congrArg norm hdiff
    rw [norm_tmulL, hy_norm, mul_one, norm_zero, norm_eq_zero, sub_eq_zero] at hnorm0
    exact hnorm0
  · have ht₁ : tmulL x y₁ ∈ Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL, hx_norm, one_mul]
      simpa [Metric.mem_closedBall, dist_zero_right] using hy₁
    have ht₂ : tmulL x y₂ ∈ Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_tmulL, hx_norm, one_mul]
      simpa [Metric.mem_closedBall, dist_zero_right] using hy₂
    have hseg : (tmulL x y : CompletedProjectiveTensor ℝ X Y) ∈
        openSegment ℝ (tmulL x y₁) (tmulL x y₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      change a • tmulL x y₁ + b • tmulL x y₂ = tmulL x y
      rw [← map_smul, ← map_smul, ← map_add, hcomb]
    have heq := (mem_extremePoints_iff_left.mp hu).2 _ ht₁ _ ht₂ hseg
    have hdiff : (tmulL x (y₁ - y) : CompletedProjectiveTensor ℝ X Y) = 0 := by
      rw [map_sub, heq, sub_self]
    have hnorm0 := congrArg norm hdiff
    rw [norm_tmulL, hx_norm, one_mul, norm_zero, norm_eq_zero, sub_eq_zero] at hnorm0
    exact hnorm0

/-- The completed projective tensor product of two finite-dimensional real normed spaces is
finite-dimensional. -/
scoped instance finiteDimensional (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (CompletedProjectiveTensor ℝ E F) := by
  have hfin_tp : FiniteDimensional ℝ (E ⊗[ℝ] F) :=
    Module.Finite.of_basis ((Module.finBasis ℝ E).tensorProduct (Module.finBasis ℝ F))
  have hfin_alg : FiniteDimensional ℝ (ProjectiveTensor ℝ E F) :=
    (ProjectiveTensor.linearEquiv ℝ E F).symm.finiteDimensional
  let R : Submodule ℝ (CompletedProjectiveTensor ℝ E F) :=
    LinearMap.range (UniformSpace.Completion.toComplL :
      ProjectiveTensor ℝ E F →L[ℝ] CompletedProjectiveTensor ℝ E F).toLinearMap
  have hR_fin : FiniteDimensional ℝ R := Module.Finite.range _
  have hR_closed : IsClosed (R : Set (CompletedProjectiveTensor ℝ E F)) :=
    Submodule.isClosed_of_finiteDimensional R
  have hR_dense : Dense (R : Set (CompletedProjectiveTensor ℝ E F)) :=
    fun y ↦ UniformSpace.Completion.denseRange_coe y
  have hR_univ : (R : Set (CompletedProjectiveTensor ℝ E F)) = Set.univ := by
    rw [← hR_closed.closure_eq, hR_dense.closure_eq]
  have hsurj : Function.Surjective (UniformSpace.Completion.toComplL :
      ProjectiveTensor ℝ E F →L[ℝ] CompletedProjectiveTensor ℝ E F).toLinearMap := fun y ↦ by
    have hy : y ∈ (R : Set (CompletedProjectiveTensor ℝ E F)) := hR_univ ▸ Set.mem_univ y
    exact hy
  exact Module.Finite.of_surjective _ hsurj

/-- Finite-dimensional real normed spaces satisfy `ExtremePointsPureConjecture` unconditionally (via
Carathéodory compactness of the convex hull of pure contractions). -/
theorem extremePoints_closedBall_subset_pureTensor_of_finiteDimensional
    (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] :
    ExtremePointsPureConjecture X Y := by
  let P : Set (CompletedProjectiveTensor ℝ X Y) :=
    {u | ∃ x ∈ Metric.closedBall (0 : X) 1, ∃ y ∈ Metric.closedBall (0 : Y) 1, u = tmulL x y}
  have hP_comp : IsCompact P := by
    have hprod : IsCompact (Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : Y) 1) :=
      (isCompact_closedBall (0 : X) 1).prod (isCompact_closedBall (0 : Y) 1)
    have himg : P = (fun p : X × Y ↦ (tmulL p.1 p.2 : CompletedProjectiveTensor ℝ X Y)) ''
        (Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : Y) 1) := by
      ext u
      simp only [P, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
    rw [himg]
    exact hprod.image (tmulL (𝕜 := ℝ) (E := X) (F := Y)).continuous₂
  have hconv_comp : IsCompact (convexHull ℝ P) := hP_comp.convexHull
  have hconv_eq : convexHull ℝ P = Metric.closedBall (0 : CompletedProjectiveTensor ℝ X Y) 1 := by
    rw [← hconv_comp.isClosed.closure_eq]
    exact closure_convexHull_pureTensor_closedBall_eq X Y
  intro u hu
  rw [← hconv_eq] at hu
  exact extremePoints_convexHull_subset hu

section LpOneProjectiveTensor

private theorem summable_norm_mul_lp_one {ι κ : Type*}
    (x : lp (fun _ : ι ↦ ℝ) 1) (y : lp (fun _ : κ ↦ ℝ) 1) :
    Summable (fun p : ι × κ ↦ ‖x p.1 * y p.2‖) := by
  refine summable_of_sum_le (c := ‖x‖ * ‖y‖) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  classical
  let s₁ := s.image Prod.fst
  let s₂ := s.image Prod.snd
  have hsub : s ⊆ s₁ ×ˢ s₂ := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ s, ‖x p.1 * y p.2‖
      ≤ ∑ p ∈ s₁ ×ˢ s₂, ‖x p.1‖ * ‖y p.2‖ := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [norm_mul]
    _ = (∑ i ∈ s₁, ‖x i‖) * (∑ j ∈ s₂, ‖y j‖) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ ‖x‖ * ‖y‖ := by
        refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
        · exact ((lp.hasSum_norm_one x).summable.sum_le_tsum s₁ fun _ _ ↦ norm_nonneg _).trans_eq
            (lp.hasSum_norm_one x).tsum_eq
        · exact ((lp.hasSum_norm_one y).summable.sum_le_tsum s₂ fun _ _ ↦ norm_nonneg _).trans_eq
            (lp.hasSum_norm_one y).tsum_eq

private noncomputable def lpOneProdBilin (ι κ : Type*) :
    lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : κ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι × κ ↦ ℝ) 1 :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨fun p ↦ x p.1 * y p.2,
            memℓp_gen (by simpa using summable_norm_mul_lp_one x y)⟩
          map_add' := fun y₁ y₂ ↦ by
            ext p
            change x p.1 * (y₁ p.2 + y₂ p.2) = x p.1 * y₁ p.2 + x p.1 * y₂ p.2
            ring
          map_smul' := fun c y ↦ by
            ext p
            change x p.1 * (c * y p.2) = c * (x p.1 * y p.2)
            ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y p
        change (x₁ p.1 + x₂ p.1) * y p.2 = x₁ p.1 * y p.2 + x₂ p.1 * y p.2
        ring
      map_smul' := fun c x ↦ by
        ext y p
        change (c * x p.1) * y p.2 = c * (x p.1 * y p.2)
        ring }
    1 fun x y ↦ by
      have hhas : HasSum (fun p : ι × κ ↦ ‖x p.1 * y p.2‖) (‖x‖ * ‖y‖) := by
        have hmul := (lp.hasSum_norm_one x).mul (lp.hasSum_norm_one y)
          (by simpa [norm_mul] using summable_norm_mul_lp_one x y)
        simpa [norm_mul] using hmul
      have hnorm : ‖(⟨fun p : ι × κ ↦ x p.1 * y p.2,
          memℓp_gen (by simpa using summable_norm_mul_lp_one x y)⟩ :
          lp (fun _ : ι × κ ↦ ℝ) 1)‖ = ‖x‖ * ‖y‖ := by
        have h1 := lp.hasSum_norm_one
          (⟨fun p : ι × κ ↦ x p.1 * y p.2,
            memℓp_gen (by simpa using summable_norm_mul_lp_one x y)⟩ :
            lp (fun _ : ι × κ ↦ ℝ) 1)
        exact h1.unique hhas
      change ‖(⟨fun p : ι × κ ↦ x p.1 * y p.2, _⟩ : lp (fun _ : ι × κ ↦ ℝ) 1)‖ ≤ 1 * ‖x‖ * ‖y‖
      rw [hnorm, one_mul]

private theorem lpOneProdBilin_apply {ι κ : Type*}
    (x : lp (fun _ : ι ↦ ℝ) 1) (y : lp (fun _ : κ ↦ ℝ) 1) (p : ι × κ) :
    lpOneProdBilin ι κ x y p = x p.1 * y p.2 := rfl

private noncomputable def lpOnePureTensor {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (p : ι × κ) :
    CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) :=
  (⟨lp.single 1 p.1 (1 : ℝ) ⊗ₜ lp.single 1 p.2 (1 : ℝ)⟩ :
    ProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1))

private theorem norm_lpOnePureTensor_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (p : ι × κ) : ‖lpOnePureTensor p‖ ≤ 1 := by
  calc ‖lpOnePureTensor p‖
      ≤ ‖lp.single (E := fun _ : ι ↦ ℝ) 1 p.1 (1 : ℝ)‖ *
          ‖lp.single (E := fun _ : κ ↦ ℝ) 1 p.2 (1 : ℝ)‖ := norm_coe_tmul_le _ _
    _ ≤ 1 * 1 := by simp [lp.norm_single]
    _ = 1 := one_mul 1

private theorem summable_lpOneInv_norm {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (a : lp (fun _ : ι × κ ↦ ℝ) 1) :
    Summable (fun p : ι × κ ↦ ‖a p • lpOnePureTensor p‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ (norm_smul (a p) (lpOnePureTensor p)).le.trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_lpOnePureTensor_le p)))
    (lp.hasSum_norm_one a).summable

private theorem summable_lpOneInv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (a : lp (fun _ : ι × κ ↦ ℝ) 1) :
    Summable (fun p : ι × κ ↦ a p • lpOnePureTensor p) :=
  (summable_lpOneInv_norm a).of_norm

private noncomputable def lpOneInvCLM {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    lp (fun _ : ι × κ ↦ ℝ) 1 →L[ℝ]
      CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' p : ι × κ, a p • lpOnePureTensor p
      map_add' := fun a b ↦ by
        have hadd : (fun p : ι × κ ↦ (a + b) p • lpOnePureTensor p) =
            fun p ↦ a p • lpOnePureTensor p + b p • lpOnePureTensor p :=
          funext fun p ↦ by
            change (a p + b p) • lpOnePureTensor p = _
            rw [add_smul]
        rw [hadd, (summable_lpOneInv a).tsum_add (summable_lpOneInv b)]
      map_smul' := fun c a ↦ by
        have hsmul : (fun p : ι × κ ↦ (c • a) p • lpOnePureTensor p) =
            fun p ↦ c • (a p • lpOnePureTensor p) :=
          funext fun p ↦ by
            change (c * a p) • lpOnePureTensor p = _
            rw [smul_smul]
        rw [hsmul, ((summable_lpOneInv a).hasSum.const_smul c).tsum_eq, RingHom.id_apply] }
    1 fun a ↦ by
      rw [one_mul]
      calc ‖∑' p : ι × κ, a p • lpOnePureTensor p‖
          ≤ ∑' p : ι × κ, ‖a p • lpOnePureTensor p‖ :=
            norm_tsum_le_tsum_norm (summable_lpOneInv_norm a)
        _ ≤ ∑' p : ι × κ, ‖a p‖ := by
            refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_lpOneInv_norm a)
              (lp.hasSum_norm_one a).summable
            rw [norm_smul]
            exact mul_le_of_le_one_right (norm_nonneg _) (norm_lpOnePureTensor_le p)
        _ = ‖a‖ := (lp.hasSum_norm_one a).tsum_eq

private theorem lpOneInvCLM_single {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (p : ι × κ) (c : ℝ) :
    lpOneInvCLM (lp.single 1 p c) = c • lpOnePureTensor p := by
  change ∑' q : ι × κ, (lp.single (E := fun _ : ι × κ ↦ ℝ) 1 p c q) •
    lpOnePureTensor q = c • lpOnePureTensor p
  have hsingle : (fun q : ι × κ ↦ (lp.single (E := fun _ : ι × κ ↦ ℝ) 1 p c q) •
      lpOnePureTensor q) = fun q ↦ if q = p then c • lpOnePureTensor p else 0 := by
    ext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [lp.single_apply, hq]
  rw [hsingle, tsum_ite_eq]

private theorem lpOneProdBilin_single {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (i : ι) (j : κ) :
    lpOneProdBilin ι κ (lp.single 1 i (1 : ℝ)) (lp.single 1 j (1 : ℝ)) =
      lp.single 1 (i, j) (1 : ℝ) := by
  ext q
  rw [lpOneProdBilin_apply]
  by_cases hq : q = (i, j)
  · subst hq; simp
  · have hne : q.1 ≠ i ∨ q.2 ≠ j := by
      by_contra h
      push Not at h
      exact hq (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · simp [lp.single_apply, h1, hq]
    · simp [lp.single_apply, h2, hq]

private theorem lpOneFwd_comp_inv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    (liftIsometry ℝ _ _ _ (lpOneProdBilin ι κ)).comp lpOneInvCLM =
      ContinuousLinearMap.id ℝ (lp (fun _ : ι × κ ↦ ℝ) 1) := by
  let Φ := liftIsometry ℝ _ _ _ (lpOneProdBilin ι κ)
  ext1 a
  have ha : HasSum (fun p : ι × κ ↦ lp.single 1 p (a p)) a := by
    simpa [lp.single] using lp.hasSum_single (p := 1) (by simp) a
  have h1 : HasSum (fun p : ι × κ ↦ (Φ.comp lpOneInvCLM) (lp.single 1 p (a p)))
      ((Φ.comp lpOneInvCLM) a) := ha.mapL (Φ.comp lpOneInvCLM)
  have h2 : HasSum (fun p : ι × κ ↦ (Φ.comp lpOneInvCLM) (lp.single 1 p (a p))) a := by
    refine ha.congr_fun fun p ↦ ?_
    change Φ (lpOneInvCLM (lp.single 1 p (a p))) = lp.single 1 p (a p)
    rw [lpOneInvCLM_single, map_smul]
    have hbasis : Φ (lpOnePureTensor p) = lp.single 1 p (1 : ℝ) := by
      let u : ProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) :=
        ⟨lp.single 1 p.1 (1 : ℝ) ⊗ₜ lp.single 1 p.2 (1 : ℝ)⟩
      change liftIsometry ℝ _ _ _ (lpOneProdBilin ι κ) u = _
      rw [liftIsometry_coe, ProjectiveTensor.liftIsometry_apply_tmul]
      exact lpOneProdBilin_single p.1 p.2
    rw [hbasis]
    ext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [lp.single_apply, hq]
  exact h1.unique h2

private theorem lpOneInv_comp_fwd {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    lpOneInvCLM.comp (liftIsometry ℝ _ _ _ (lpOneProdBilin ι κ)) =
      ContinuousLinearMap.id ℝ
        (CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1)) := by
  apply continuousLinearMap_ext
  intro x y
  let u : ProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) := ⟨x ⊗ₜ y⟩
  change lpOneInvCLM (liftIsometry ℝ _ _ _ (lpOneProdBilin ι κ) u) =
    (u : CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1))
  rw [liftIsometry_coe, ProjectiveTensor.liftIsometry_apply_tmul]
  dsimp only [u]
  rw [← tmulL_apply x y]
  have hx : HasSum (fun i : ι ↦ lp.single 1 i (x i)) x := by
    simpa [lp.single] using lp.hasSum_single (p := 1) (by simp) x
  have hy : HasSum (fun j : κ ↦ lp.single 1 j (y j)) y := by
    simpa [lp.single] using lp.hasSum_single (p := 1) (by simp) y
  have hsingle_row : ∀ i : ι,
      lpOneInvCLM (lpOneProdBilin ι κ (lp.single 1 i (1 : ℝ)) y) =
        tmulL (lp.single 1 i (1 : ℝ)) y := fun i ↦ by
    let tmulRow : lp (fun _ : κ ↦ ℝ) 1 →L[ℝ]
        CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) :=
      tmulL (lp.single 1 i (1 : ℝ))
    have h1 := hy.mapL (lpOneInvCLM.comp (lpOneProdBilin ι κ (lp.single 1 i (1 : ℝ))))
    have h2 := hy.mapL tmulRow
    refine h1.unique (h2.congr_fun fun j ↦ ?_)
    have hsmul : lp.single 1 j (y j) = y j • lp.single (E := fun _ : κ ↦ ℝ) 1 j (1 : ℝ) := by
      ext m
      by_cases hm : m = j
      · subst hm; simp
      · simp [lp.single_apply, hm]
    change lpOneInvCLM (lpOneProdBilin ι κ (lp.single 1 i (1 : ℝ)) (lp.single 1 j (y j))) =
      tmulL (lp.single 1 i (1 : ℝ)) (lp.single 1 j (y j))
    rw [hsmul, map_smul, map_smul, map_smul, lpOneProdBilin_single, lpOneInvCLM_single,
      tmulL_apply, lpOnePureTensor, one_smul]
  let tmulFlip : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ]
      CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) := tmulL.flip y
  have h1 := hx.mapL (lpOneInvCLM.comp ((lpOneProdBilin ι κ).flip y))
  have h2 := hx.mapL tmulFlip
  refine h1.unique (h2.congr_fun fun i ↦ ?_)
  have hsmul : lp.single 1 i (x i) = x i • lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) := by
    ext m
    by_cases hm : m = i
    · subst hm; simp
    · simp [lp.single_apply, hm]
  change lpOneInvCLM (lpOneProdBilin ι κ (lp.single 1 i (x i)) y) =
    tmulL (lp.single 1 i (x i)) y
  rw [hsmul, map_smul, smul_apply, map_smul, map_smul, smul_apply, hsingle_row]

private theorem norm_lpOneProdBilin_le (ι κ : Type*) : ‖lpOneProdBilin ι κ‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end LpOneProjectiveTensor

/-- Linear isometric isomorphism `ℓ¹(ι, ℝ) ⊗̂π ℓ¹(κ, ℝ) ≃ₗᵢ[ℝ] ℓ¹(ι × κ, ℝ)`, sending pure tensors
`x ⊗ₜ y` to the product family `(i, j) ↦ x i * y j`. -/
noncomputable def lpOneEquiv (ι κ : Type*) :
    CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) ≃ₗᵢ[ℝ]
      lp (fun _ : ι × κ ↦ ℝ) 1 := by
  classical
  let Φ := liftIsometry ℝ _ _ _ (lpOneProdBilin ι κ)
  let Ψ : lp (fun _ : ι × κ ↦ ℝ) 1 →L[ℝ]
      CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) :=
    lpOneInvCLM
  have hΦΨ : ∀ a, Φ (Ψ a) = a := fun a ↦ congrArg (fun f ↦ f a) lpOneFwd_comp_inv
  have hΨΦ : ∀ u, Ψ (Φ u) = u := fun u ↦ congrArg (fun f ↦ f u) lpOneInv_comp_fwd
  have hΦ_norm : ‖Φ‖ ≤ 1 := by
    rw [show Φ = liftIsometry ℝ _ _ _ (lpOneProdBilin ι κ) from rfl,
      (liftIsometry ℝ _ _ _).norm_map]
    exact norm_lpOneProdBilin_le ι κ
  have hΨ_norm : ‖Ψ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact
    { toFun := Φ
      invFun := Ψ
      left_inv := hΨΦ
      right_inv := hΦΨ
      map_add' := Φ.map_add
      map_smul' := Φ.map_smul
      norm_map' := fun u ↦ le_antisymm
        (calc ‖Φ u‖ ≤ ‖Φ‖ * ‖u‖ := Φ.le_opNorm u
          _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hΦ_norm (norm_nonneg _)
          _ = ‖u‖ := one_mul _)
        (calc ‖u‖ = ‖Ψ (Φ u)‖ := by rw [hΨΦ u]
          _ ≤ ‖Ψ‖ * ‖Φ u‖ := Ψ.le_opNorm _
          _ ≤ 1 * ‖Φ u‖ := mul_le_mul_of_nonneg_right hΨ_norm (norm_nonneg _)
          _ = ‖Φ u‖ := one_mul _) }

/-- On pure tensors, `lpOneEquiv` evaluates to the pointwise product family. -/
theorem lpOneEquiv_apply_tmul {ι κ : Type*} (x : lp (fun _ : ι ↦ ℝ) 1)
    (y : lp (fun _ : κ ↦ ℝ) 1) (p : ι × κ) :
    lpOneEquiv ι κ (tmulL x y) p = x p.1 * y p.2 := by
  let Φ : CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) →L[ℝ]
      lp (fun _ : ι × κ ↦ ℝ) 1 :=
    liftIsometry ℝ _ _ _ (lpOneProdBilin ι κ)
  change Φ (tmulL x y) p = x p.1 * y p.2
  dsimp only [Φ]
  rw [tmulL_apply, liftIsometry_coe, ProjectiveTensor.liftIsometry_apply_tmul]
  exact lpOneProdBilin_apply x y p

private theorem lpOne_eq_zero_or_single_of_mem_extremePoints {α : Type*}
    {a : lp (fun _ : α ↦ ℝ) 1}
    (ha : a ∈ (Metric.closedBall (0 : lp (fun _ : α ↦ ℝ) 1) 1).extremePoints ℝ) :
    a = 0 ∨ ∃ p : α, ‖a p‖ = 1 ∧ a = by
      classical exact lp.single (E := fun _ : α ↦ ℝ) 1 p (a p) := by
  classical
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  right
  have ha_norm : ‖a‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall ha ha0
  have hex : ∃ p : α, a p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha0 (by ext p; exact hall p)
  obtain ⟨p, hp⟩ := hex
  let s : lp (fun _ : α ↦ ℝ) 1 := lp.single (E := fun _ : α ↦ ℝ) 1 p (a p)
  let r : lp (fun _ : α ↦ ℝ) 1 := a - s
  have hnorm_split : ‖a‖ = ‖s‖ + ‖r‖ := by
    have hp_sum := (lp.hasSum_norm_one s).add (lp.hasSum_norm_one r)
    have hpt : (fun k : α ↦ ‖s k‖ + ‖r k‖) = fun k ↦ ‖a k‖ := by
      ext k
      by_cases hk : k = p
      · subst hk; simp [s, r]
      · simp [s, r, lp.single_apply, hk]
    rw [hpt] at hp_sum
    exact (lp.hasSum_norm_one a).unique hp_sum
  have hs_norm : ‖s‖ = ‖a p‖ := by simp [s, lp.norm_single]
  have hs_pos : 0 < ‖s‖ := by rw [hs_norm]; exact norm_pos_iff.mpr hp
  by_cases hr0 : r = 0
  · refine ⟨p, ?_, ?_⟩
    · rw [ha_norm, hr0, norm_zero, add_zero, hs_norm] at hnorm_split
      exact hnorm_split.symm
    · exact sub_eq_zero.mp hr0
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hsum1 : ‖s‖ + ‖r‖ = 1 := hnorm_split ▸ ha_norm
    let u₁ : lp (fun _ : α ↦ ℝ) 1 := ‖s‖⁻¹ • s
    let u₂ : lp (fun _ : α ↦ ℝ) 1 := ‖r‖⁻¹ • r
    have hu₁ : u₁ ∈ Metric.closedBall (0 : lp (fun _ : α ↦ ℝ) 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hs_pos.ne']
    have hu₂ : u₂ ∈ Metric.closedBall (0 : lp (fun _ : α ↦ ℝ) 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hr_pos.ne']
    have hseg : a ∈ openSegment ℝ u₁ u₂ := by
      refine ⟨‖s‖, ‖r‖, hs_pos, hr_pos, hsum1, ?_⟩
      simp only [u₁, u₂, smul_smul, mul_inv_cancel₀ hs_pos.ne', mul_inv_cancel₀ hr_pos.ne',
        one_smul, r, add_sub_cancel]
    have heq := (mem_extremePoints_iff_left.mp ha).2 u₁ hu₁ u₂ hu₂ hseg
    have hcoord := congrArg (fun z : lp (fun _ : α ↦ ℝ) 1 ↦ z p) heq
    have hu₁p : u₁ p = ‖s‖⁻¹ * a p := by simp [u₁, s]
    rw [hu₁p] at hcoord
    have hinv1 : ‖s‖⁻¹ = 1 := mul_right_cancel₀ hp (by simpa using hcoord)
    have hs1 : ‖s‖ = 1 := by
      have := congrArg Inv.inv hinv1
      simpa using this
    linarith

/-- Every `ℓ¹(ι, ℝ) ⊗̂π ℓ¹(κ, ℝ)` satisfies `ExtremePointsPureConjecture` unconditionally (for all
index types `ι` and `κ`). -/
theorem extremePoints_closedBall_lp_one_subset_pureTensor (ι κ : Type*) :
    ExtremePointsPureConjecture (lp (fun _ : ι ↦ ℝ) 1) (lp (fun _ : κ ↦ ℝ) 1) := by
  classical
  intro u hu
  let e := lpOneEquiv ι κ
  have heu : e u ∈ (Metric.closedBall (0 : lp (fun _ : ι × κ ↦ ℝ) 1) 1).extremePoints ℝ := by
    refine mem_extremePoints_iff_left.mpr ⟨?_, fun a₁ ha₁ a₂ ha₂ ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, e.norm_map]
      simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
    · have hu₁ : e.symm a₁ ∈
          Metric.closedBall (0 : CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1)
            (lp (fun _ : κ ↦ ℝ) 1)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map]
        simpa [Metric.mem_closedBall, dist_zero_right] using ha₁
      have hu₂ : e.symm a₂ ∈
          Metric.closedBall (0 : CompletedProjectiveTensor ℝ (lp (fun _ : ι ↦ ℝ) 1)
            (lp (fun _ : κ ↦ ℝ) 1)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map]
        simpa [Metric.mem_closedBall, dist_zero_right] using ha₂
      have hseg : u ∈ openSegment ℝ (e.symm a₁) (e.symm a₂) := by
        refine ⟨s, t, hs, ht, hst, ?_⟩
        apply e.injective
        rw [map_add, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply, hcomb]
      have heq := (mem_extremePoints_iff_left.mp hu).2 _ hu₁ _ hu₂ hseg
      have h := congrArg e heq
      simpa [e.apply_symm_apply] using h
  rcases lpOne_eq_zero_or_single_of_mem_extremePoints heu with h0 | ⟨p, hp_norm, hp_eq⟩
  · refine ⟨0, by simp, 0, by simp, ?_⟩
    have hu0 : u = 0 := e.injective (h0.trans (map_zero e).symm)
    simp [hu0]
  · refine ⟨lp.single 1 p.1 (e u p), ?_, lp.single 1 p.2 (1 : ℝ), ?_, ?_⟩
    · simp [Metric.mem_closedBall, dist_zero_right, lp.norm_single, hp_norm]
    · simp [Metric.mem_closedBall, dist_zero_right, lp.norm_single]
    · apply e.injective
      ext q
      rw [lpOneEquiv_apply_tmul]
      rw [hp_eq]
      by_cases hq : q = p
      · subst hq; simp
      · have hne : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
          by_contra h
          push Not at h
          exact hq (Prod.ext h.1 h.2)
        rcases hne with h1 | h2
        · simp [lp.single_apply, h1, hq]
        · simp [lp.single_apply, h2, hq]

end PaperLib.CompletedProjectiveTensor
