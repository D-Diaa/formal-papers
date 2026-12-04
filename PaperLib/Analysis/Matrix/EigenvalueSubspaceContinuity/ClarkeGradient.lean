/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.EigenvalueSubspaceContinuity.SymMatrix
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Clarke Generalized Gradient of Ascending Eigenvalues

Differentiability of `Matrix.eigValInc k` at simple eigenvalues
(`Matrix.hasGradientAt_eigValInc_of_simple`), non-differentiability whenever multiplicity is at
least `2` (`Matrix.not_differentiableAt_of_multiplicity_ge_two`), the exact Clarke generalized
gradient formula `Matrix.clarkeGradSubdiff_eigValInc_eq_convexHull`:
$$\partial_C \lambda_k(A) =
  \mathrm{conv}\bigl\{ v \otimes v \;\big|\; v \in E_k(A),\; \|v\|_2 = 1 \bigr\},$$
and concrete `Fin 2` and `Fin 3` non-differentiability and subdifferential exclusion witnesses.

## Main declarations

- `Matrix.hasGradientAt_eigValInc_of_simple`.
- `Matrix.not_differentiableAt_of_multiplicity_ge_two`.
- `Matrix.clarkeGradSubdiff_eigValInc_eq_convexHull`.
- `Matrix.exists_not_differentiableAt_and_clarkeGradSubdiff_fin_two`,
  `Matrix.rankOneSymMatrix_single_two_notMem_clarkeGradSubdiff_diag`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix Real

namespace Matrix

section SymmetricClarkeGradient

open scoped Matrix.Norms.L2Operator

private lemma quad_bound_of_simple {n : ℕ} (B H : SymMatrix (Fin n)) (k : Fin n)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Matrix.normEigenspaceInc (SymMatrix.isHermitian B)
      (k.cast (Fintype.card_fin n).symm))
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ p ∈ ({k.cast (Fintype.card_fin n).symm} : Set (Fin (Fintype.card (Fin n)))),
      ∀ q ∉ Matrix.spectralSaturation (SymMatrix.isHermitian B)
        {k.cast (Fintype.card_fin n).symm},
        δ ≤ |(SymMatrix.isHermitian B).eigenvaluesInc p -
          (SymMatrix.isHermitian B).eigenvaluesInc q|)
    (hsat : Matrix.spectralSaturation (SymMatrix.isHermitian B)
      {k.cast (Fintype.card_fin n).symm} = {k.cast (Fintype.card_fin n).symm})
    (hspan : Matrix.eigenspaceInc (SymMatrix.isHermitian B)
      (k.cast (Fintype.card_fin n).symm) = ℝ ∙ v)
    (hH_lt : ‖H‖ < δ / 2) :
    |eigValInc k (B + H) - eigValInc k B - ⟪rankOneSymMatrix v, H⟫_ℝ| ≤
      ((‖B‖ + |eigValInc k B| + 4) * (2 / δ) ^ 2 + 4 * (2 / δ)) * ‖H‖ ^ 2 := by
  let k' : Fin (Fintype.card (Fin n)) := k.cast (Fintype.card_fin n).symm
  let hB := SymMatrix.isHermitian B
  let μ : ℝ := eigValInc k B
  let M : SymMatrix (Fin n) := B + H
  let hM := SymMatrix.isHermitian M
  obtain ⟨w, hw⟩ := Matrix.nonempty_normEigenspaceInc hM k'
  have hTB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hTH := Matrix.isSymmetric_toEuclideanLin_iff.mpr (SymMatrix.isHermitian H)
  have hBv : B.val.toEuclideanLin v = μ • v := (Matrix.mem_eigenspaceInc_iff hB k').mp hv.1
  have hMw : M.val.toEuclideanLin w = eigValInc k M • w :=
    (Matrix.mem_eigenspaceInc_iff hM k').mp hw.1
  have hM_lin : M.val.toEuclideanLin = B.val.toEuclideanLin + H.val.toEuclideanLin := by
    ext x i
    change ∑ j, (B.val i j + H.val i j) * x.ofLp j =
      (∑ j, B.val i j * x.ofLp j) + (∑ j, H.val i j * x.ofLp j)
    simp [add_mul, Finset.sum_add_distrib]
  have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw.2, one_pow]
  have heigM_eq : eigValInc k M =
      ⟪w, B.val.toEuclideanLin w⟫_ℝ + ⟪w, H.val.toEuclideanLin w⟫_ℝ := by
    calc eigValInc k M = eigValInc k M * ⟪w, w⟫_ℝ := by rw [hww, mul_one]
      _ = ⟪w, eigValInc k M • w⟫_ℝ := by rw [inner_smul_right, mul_comm]
      _ = ⟪w, M.val.toEuclideanLin w⟫_ℝ := by rw [hMw]
      _ = ⟪w, B.val.toEuclideanLin w⟫_ℝ + ⟪w, H.val.toEuclideanLin w⟫_ℝ := by
          rw [hM_lin, LinearMap.add_apply, inner_add_right]
  let y : EuclideanSpace ℝ (Fin n) := (Matrix.mergedEigenspace hB {k'}).starProjection w
  let r : EuclideanSpace ℝ (Fin n) := w - y
  have hy_mem : y ∈ ℝ ∙ v := by
    rw [← hspan, ← Matrix.mergedEigenspace_singleton hB k']
    exact (Matrix.mergedEigenspace hB {k'}).starProjection_apply_mem w
  obtain ⟨α, hα_eq⟩ := Submodule.mem_span_singleton.mp hy_mem
  have hy_eq : y = α • v := hα_eq.symm
  have hw_eq : w = α • v + r := by rw [← hy_eq, add_sub_cancel]
  have hvr : ⟪v, r⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp
      ((Matrix.mergedEigenspace hB {k'}).sub_starProjection_mem_orthogonal w)
      v (by rw [Matrix.mergedEigenspace_singleton]; exact hv.1)
  have hrv : ⟪r, v⟫_ℝ = 0 := by rw [real_inner_comm, hvr]
  have hyr : ⟪y, r⟫_ℝ = 0 := by rw [hy_eq, inner_smul_left, conj_trivial, hvr, mul_zero]
  have hpyth : α ^ 2 + ‖r‖ ^ 2 = 1 := by
    have h1 : ‖y + r‖ ^ 2 = ‖y‖ ^ 2 + ‖r‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y r hyr
    rw [add_sub_cancel, hw.2, one_pow, hy_eq, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hv.2, one_pow, mul_one] at h1
    exact h1.symm
  have hα_sq : α ^ 2 - 1 = -‖r‖ ^ 2 := by linarith
  have hα_abs : |α| ≤ 1 :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖r‖]) zero_le_one)
  have hr_le_one : ‖r‖ ≤ 1 := le_of_sq_le_sq (by nlinarith [sq_nonneg α]) zero_le_one
  have hr_bound : ‖r‖ ≤ (2 / δ) * ‖H‖ := by
    have hBH_op : ‖B.val - M.val‖ ≤ ‖H‖ := by
      have hsub : B.val - M.val = -H.val := by ext i j; simp [M]
      rw [hsub, norm_neg]
      exact l2_opNorm_le_symMatrix_norm H
    have hpert_op : ‖B.val - M.val‖ < δ / 2 := hBH_op.trans_lt hH_lt
    have hdk := Matrix.norm_starProjection_mergedEigenspace_sub_le_of_orderConvex hB hM {k'}
      (fun p hp q hq s hps hsq ↦ by
        rw [Set.mem_singleton_iff.mp hp] at hps
        rw [Set.mem_singleton_iff.mp hq] at hsq
        exact Set.mem_singleton_iff.mpr (le_antisymm hsq hps))
      hgap hpert_op
    rw [hsat] at hdk
    have hr_proj : r =
        ((Matrix.mergedEigenspace hM {k'}).starProjection -
          (Matrix.mergedEigenspace hB {k'}).starProjection) w := by
      have hwM : w ∈ Matrix.mergedEigenspace hM {k'} := by
        rw [Matrix.mergedEigenspace_singleton]; exact hw.1
      rw [sub_apply, Submodule.starProjection_eq_self_iff.mpr hwM]
    have hpos_den : 0 < δ - ‖B.val - M.val‖ := by linarith [norm_nonneg (B.val - M.val)]
    calc ‖r‖
        = ‖((Matrix.mergedEigenspace hM {k'}).starProjection -
            (Matrix.mergedEigenspace hB {k'}).starProjection) w‖ := by rw [hr_proj]
      _ ≤ ‖(Matrix.mergedEigenspace hM {k'}).starProjection -
            (Matrix.mergedEigenspace hB {k'}).starProjection‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ w
      _ = ‖(Matrix.mergedEigenspace hB {k'}).starProjection -
            (Matrix.mergedEigenspace hM {k'}).starProjection‖ := by
          rw [hw.2, mul_one, norm_sub_rev]
      _ ≤ ‖B.val - M.val‖ / (δ - ‖B.val - M.val‖) := hdk
      _ ≤ ‖H‖ / (δ / 2) := by
          refine div_le_div₀ (norm_nonneg H) hBH_op (half_pos hδ) (by linarith)
      _ = (2 / δ) * ‖H‖ := by ring
  have hB_quad :
      ⟪w, B.val.toEuclideanLin w⟫_ℝ - μ = ⟪r, B.val.toEuclideanLin r⟫_ℝ - μ * ‖r‖ ^ 2 := by
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv.2, one_pow]
    have hvBr : ⟪v, B.val.toEuclideanLin r⟫_ℝ = 0 := by
      rw [← hTB v r, hBv, inner_smul_left, conj_trivial, hvr, mul_zero]
    have hrBv : ⟪r, B.val.toEuclideanLin v⟫_ℝ = 0 := by
      rw [hBv, inner_smul_right, hrv, mul_zero]
    have hvBv : ⟪v, B.val.toEuclideanLin v⟫_ℝ = μ := by
      rw [hBv, inner_smul_right, hvv, mul_one]
    calc ⟪w, B.val.toEuclideanLin w⟫_ℝ - μ
        = ⟪α • v + r, B.val.toEuclideanLin (α • v + r)⟫_ℝ - μ := by rw [hw_eq]
      _ = (α * α * ⟪v, B.val.toEuclideanLin v⟫_ℝ + α * ⟪v, B.val.toEuclideanLin r⟫_ℝ +
            α * ⟪r, B.val.toEuclideanLin v⟫_ℝ + ⟪r, B.val.toEuclideanLin r⟫_ℝ) - μ := by
          simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, conj_trivial]
          ring
      _ = (α ^ 2 - 1) * μ + ⟪r, B.val.toEuclideanLin r⟫_ℝ := by
          rw [hvBv, hvBr, hrBv]; ring
      _ = ⟪r, B.val.toEuclideanLin r⟫_ℝ - μ * ‖r‖ ^ 2 := by
          rw [hα_sq]; ring
  have hH_quad : ⟪w, H.val.toEuclideanLin w⟫_ℝ - ⟪rankOneSymMatrix v, H⟫_ℝ =
      -‖r‖ ^ 2 * ⟪v, H.val.toEuclideanLin v⟫_ℝ +
        2 * α * ⟪v, H.val.toEuclideanLin r⟫_ℝ + ⟪r, H.val.toEuclideanLin r⟫_ℝ := by
    have hrHv : ⟪r, H.val.toEuclideanLin v⟫_ℝ = ⟪v, H.val.toEuclideanLin r⟫_ℝ :=
      (hTH r v).symm.trans (real_inner_comm _ _)
    rw [inner_rankOneSymMatrix]
    calc ⟪w, H.val.toEuclideanLin w⟫_ℝ - ⟪v, H.val.toEuclideanLin v⟫_ℝ
        = ⟪α • v + r, H.val.toEuclideanLin (α • v + r)⟫_ℝ - ⟪v, H.val.toEuclideanLin v⟫_ℝ := by
            rw [hw_eq]
      _ = (α * α * ⟪v, H.val.toEuclideanLin v⟫_ℝ + α * ⟪v, H.val.toEuclideanLin r⟫_ℝ +
            α * ⟪r, H.val.toEuclideanLin v⟫_ℝ + ⟪r, H.val.toEuclideanLin r⟫_ℝ) -
            ⟪v, H.val.toEuclideanLin v⟫_ℝ := by
          simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, conj_trivial]
          ring
      _ = (α ^ 2 - 1) * ⟪v, H.val.toEuclideanLin v⟫_ℝ +
            2 * α * ⟪v, H.val.toEuclideanLin r⟫_ℝ + ⟪r, H.val.toEuclideanLin r⟫_ℝ := by
          rw [hrHv]; ring
      _ = -‖r‖ ^ 2 * ⟪v, H.val.toEuclideanLin v⟫_ℝ +
            2 * α * ⟪v, H.val.toEuclideanLin r⟫_ℝ + ⟪r, H.val.toEuclideanLin r⟫_ℝ := by
          rw [hα_sq]
  have h1 : |⟪r, B.val.toEuclideanLin r⟫_ℝ| ≤ ‖B‖ * ‖r‖ ^ 2 := by
    calc |⟪r, B.val.toEuclideanLin r⟫_ℝ|
        ≤ ‖r‖ * ‖B.val.toEuclideanLin r‖ := abs_real_inner_le_norm r _
      _ ≤ ‖r‖ * (‖B‖ * ‖r‖) := by gcongr; exact norm_toEuclideanLin_le_norm B r
      _ = ‖B‖ * ‖r‖ ^ 2 := by ring
  have h2 : |⟪v, H.val.toEuclideanLin v⟫_ℝ| ≤ ‖H‖ := by
    calc |⟪v, H.val.toEuclideanLin v⟫_ℝ|
        ≤ ‖v‖ * ‖H.val.toEuclideanLin v‖ := abs_real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖H‖ * ‖v‖) := by gcongr; exact norm_toEuclideanLin_le_norm H v
      _ = ‖H‖ := by rw [hv.2]; ring
  have h3 : |⟪v, H.val.toEuclideanLin r⟫_ℝ| ≤ ‖H‖ * ‖r‖ := by
    calc |⟪v, H.val.toEuclideanLin r⟫_ℝ|
        ≤ ‖v‖ * ‖H.val.toEuclideanLin r‖ := abs_real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖H‖ * ‖r‖) := by gcongr; exact norm_toEuclideanLin_le_norm H r
      _ = ‖H‖ * ‖r‖ := by rw [hv.2, one_mul]
  have h4 : |⟪r, H.val.toEuclideanLin r⟫_ℝ| ≤ ‖H‖ * ‖r‖ := by
    calc |⟪r, H.val.toEuclideanLin r⟫_ℝ|
        ≤ ‖r‖ * ‖H.val.toEuclideanLin r‖ := abs_real_inner_le_norm r _
      _ ≤ ‖r‖ * (‖H‖ * ‖r‖) := by gcongr; exact norm_toEuclideanLin_le_norm H r
      _ = ‖H‖ * (‖r‖ * ‖r‖) := by ring
      _ ≤ ‖H‖ * (1 * ‖r‖) := by gcongr
      _ = ‖H‖ * ‖r‖ := by ring
  have hr_sq_le : ‖r‖ ^ 2 ≤ ((2 / δ) * ‖H‖) ^ 2 := by
    nlinarith [norm_nonneg r, hr_bound]
  have hdiff_eq : eigValInc k M - eigValInc k B - ⟪rankOneSymMatrix v, H⟫_ℝ =
      ⟪r, B.val.toEuclideanLin r⟫_ℝ - μ * ‖r‖ ^ 2 +
        (-‖r‖ ^ 2 * ⟪v, H.val.toEuclideanLin v⟫_ℝ +
          2 * α * ⟪v, H.val.toEuclideanLin r⟫_ℝ + ⟪r, H.val.toEuclideanLin r⟫_ℝ) := by
    dsimp only [M, μ]
    rw [heigM_eq]
    linarith [hB_quad, hH_quad]
  have hr_sq_le_r : ‖r‖ ^ 2 ≤ ‖r‖ := by nlinarith [norm_nonneg r, hr_le_one]
  have hrH : ‖r‖ ^ 2 * ‖H‖ ≤ ‖H‖ * ‖r‖ := by
    calc ‖r‖ ^ 2 * ‖H‖ ≤ ‖r‖ * ‖H‖ := mul_le_mul_of_nonneg_right hr_sq_le_r (norm_nonneg H)
      _ = ‖H‖ * ‖r‖ := mul_comm _ _
  have habs0 : |eigValInc k M - eigValInc k B - ⟪rankOneSymMatrix v, H⟫_ℝ| ≤
      |⟪r, B.val.toEuclideanLin r⟫_ℝ| + |μ * ‖r‖ ^ 2| +
        (|-‖r‖ ^ 2 * ⟪v, H.val.toEuclideanLin v⟫_ℝ| +
          |2 * α * ⟪v, H.val.toEuclideanLin r⟫_ℝ| + |⟪r, H.val.toEuclideanLin r⟫_ℝ|) := by
    rw [hdiff_eq]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)))
  have habs1 : |-‖r‖ ^ 2 * ⟪v, H.val.toEuclideanLin v⟫_ℝ| =
      ‖r‖ ^ 2 * |⟪v, H.val.toEuclideanLin v⟫_ℝ| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖r‖)]
  have habs2 : |2 * α * ⟪v, H.val.toEuclideanLin r⟫_ℝ| =
      2 * |α| * |⟪v, H.val.toEuclideanLin r⟫_ℝ| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hterm_μ : |μ * ‖r‖ ^ 2| = |μ| * ‖r‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖r‖)]
  have hterm_a : ‖r‖ ^ 2 * |⟪v, H.val.toEuclideanLin v⟫_ℝ| ≤ ‖r‖ ^ 2 * ‖H‖ :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖r‖)
  have hterm_b : 2 * |α| * |⟪v, H.val.toEuclideanLin r⟫_ℝ| ≤ 2 * 1 * (‖H‖ * ‖r‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hα_abs (by norm_num)) h3
      (abs_nonneg _) (by norm_num)
  have hB_norm_nonneg : 0 ≤ ‖B‖ := norm_nonneg B
  have hH_norm_nonneg : 0 ≤ ‖H‖ := norm_nonneg H
  have h4H : (0 : ℝ) ≤ 4 * ‖H‖ := mul_nonneg (by norm_num) hH_norm_nonneg
  have hK_nonneg : 0 ≤ ‖B‖ + |μ| + 4 := by positivity
  have hstep1 : |eigValInc k M - eigValInc k B - ⟪rankOneSymMatrix v, H⟫_ℝ| ≤
      ‖B‖ * ‖r‖ ^ 2 + |μ| * ‖r‖ ^ 2 +
        (‖r‖ ^ 2 * ‖H‖ + 2 * 1 * (‖H‖ * ‖r‖) + ‖H‖ * ‖r‖) := by
    linarith [habs0, h1, h4, habs1, habs2, hterm_μ, hterm_a, hterm_b]
  have hstep2 : ‖B‖ * ‖r‖ ^ 2 + |μ| * ‖r‖ ^ 2 +
        (‖r‖ ^ 2 * ‖H‖ + 2 * 1 * (‖H‖ * ‖r‖) + ‖H‖ * ‖r‖) ≤
      (‖B‖ + |μ| + 4) * ‖r‖ ^ 2 + 4 * ‖H‖ * ‖r‖ := by
    have h12 : ‖B‖ * ‖r‖ ^ 2 + |μ| * ‖r‖ ^ 2 ≤ (‖B‖ + |μ| + 4) * ‖r‖ ^ 2 := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖r‖)
    have h345 : ‖r‖ ^ 2 * ‖H‖ + 2 * 1 * (‖H‖ * ‖r‖) + ‖H‖ * ‖r‖ ≤ 4 * ‖H‖ * ‖r‖ := by
      linarith [hrH]
    exact add_le_add h12 h345
  have hstep3 : (‖B‖ + |μ| + 4) * ‖r‖ ^ 2 + 4 * ‖H‖ * ‖r‖ ≤
      ((‖B‖ + |μ| + 4) * (2 / δ) ^ 2 + 4 * (2 / δ)) * ‖H‖ ^ 2 := by
    have hsub1 := add_le_add
      (mul_le_mul_of_nonneg_left hr_sq_le hK_nonneg)
      (mul_le_mul_of_nonneg_left hr_bound h4H)
    have hsub2 : (‖B‖ + |μ| + 4) * ((2 / δ) * ‖H‖) ^ 2 + 4 * ‖H‖ * ((2 / δ) * ‖H‖) =
        ((‖B‖ + |μ| + 4) * (2 / δ) ^ 2 + 4 * (2 / δ)) * ‖H‖ ^ 2 := by
      ring
    exact hsub1.trans_eq hsub2
  exact hstep1.trans (hstep2.trans hstep3)

/-- At any symmetric matrix `B` whose `k`-th eigenvalue is simple, `eigValInc k` is Fréchet
differentiable with gradient `rankOneSymMatrix v = v ⊗ v` for any unit `k`-eigenvector `v`. -/
theorem hasGradientAt_eigValInc_of_simple {n : ℕ} (B : SymMatrix (Fin n)) (k : Fin n)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Matrix.normEigenspaceInc (SymMatrix.isHermitian B)
      (k.cast (Fintype.card_fin n).symm))
    (hsimple : ∀ j : Fin n, j ≠ k →
      (SymMatrix.isHermitian B).eigenvaluesInc (j.cast (Fintype.card_fin n).symm) ≠
        (SymMatrix.isHermitian B).eigenvaluesInc (k.cast (Fintype.card_fin n).symm)) :
    HasGradientAt (eigValInc k) (rankOneSymMatrix v) B := by
  classical
  let k' : Fin (Fintype.card (Fin n)) := k.cast (Fintype.card_fin n).symm
  let hB := SymMatrix.isHermitian B
  let μ : ℝ := eigValInc k B
  let off : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.erase k'
  let δ : ℝ := if hoff : off.Nonempty then off.inf' hoff (fun j ↦ |μ - hB.eigenvaluesInc j|) else 1
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with hoff
    · refine (Finset.lt_inf'_iff hoff).mpr fun j hj ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
      have hjk : j.cast (Fintype.card_fin n) ≠ k := fun h ↦
        Finset.ne_of_mem_erase hj (by ext; simpa [k'] using congrArg Fin.val h)
      exact (hsimple (j.cast (Fintype.card_fin n)) hjk).symm
    · exact zero_lt_one
  have hgap : ∀ p ∈ ({k'} : Set (Fin (Fintype.card (Fin n)))),
      ∀ q ∉ Matrix.spectralSaturation hB {k'}, δ ≤ |hB.eigenvaluesInc p - hB.eigenvaluesInc q| := by
    intro p hp q hq
    rw [Set.mem_singleton_iff.mp hp]
    have hqk : q ≠ k' := fun h ↦ hq (Matrix.subset_spectralSaturation hB {k'} (h ▸ rfl))
    have hq_off : q ∈ off := Finset.mem_erase.mpr ⟨hqk, Finset.mem_univ q⟩
    dsimp only [δ]
    rw [dite_eq_left ⟨q, hq_off⟩]
    exact Finset.inf'_le (fun j ↦ |μ - hB.eigenvaluesInc j|) hq_off
  have hsat : Matrix.spectralSaturation hB {k'} = {k'} := by
    refine subset_antisymm ?_ (Matrix.subset_spectralSaturation hB {k'})
    intro q hq
    by_contra hqk
    have h1 := hgap k' rfl q (fun h ↦ hqk (by
      obtain ⟨p, hp, hqp⟩ := (Matrix.mem_spectralSaturation_iff hB {k'}).mp hq
      rw [Set.mem_singleton_iff.mp hp] at hqp
      have hq_off : q ∈ off := Finset.mem_erase.mpr ⟨hqk, Finset.mem_univ q⟩
      have hle : δ ≤ |μ - hB.eigenvaluesInc q| := by
        dsimp only [δ]; rw [dite_eq_left ⟨q, hq_off⟩]
        exact Finset.inf'_le (fun j ↦ |μ - hB.eigenvaluesInc j|) hq_off
      have hzero : |μ - hB.eigenvaluesInc q| = 0 := by
        change |hB.eigenvaluesInc k' - hB.eigenvaluesInc q| = 0
        rw [hqp, sub_self, abs_zero]
      linarith))
    obtain ⟨p, hp, hqp⟩ := (Matrix.mem_spectralSaturation_iff hB {k'}).mp hq
    rw [Set.mem_singleton_iff.mp hp] at hqp
    have hzero : |hB.eigenvaluesInc k' - hB.eigenvaluesInc q| = 0 := by rw [hqp, sub_self, abs_zero]
    linarith
  have hspan : Matrix.eigenspaceInc hB k' = ℝ ∙ v := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.1)) ?_).symm
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv.2]; exact one_ne_zero)
    rw [finrank_span_singleton hv_ne]
    have h1 : Module.finrank ℝ (Matrix.eigenspaceInc hB k') = 1 := by
      rw [← Matrix.mergedEigenspace_singleton, Matrix.finrank_mergedEigenspace, hsat,
        Set.ncard_singleton]
    exact h1.symm
  let C : ℝ := (‖B‖ + |μ| + 4) * (2 / δ) ^ 2 + 4 * (2 / δ)
  have hB_nn : 0 ≤ ‖B‖ := norm_nonneg B
  have hC_pos : 0 < C := by positivity
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (δ / 2) (c / C), lt_min (half_pos hδ) (div_pos hc hC_pos), fun {B'} hB' ↦ ?_⟩
  let H : SymMatrix (Fin n) := B' - B
  have hB'_eq : B + H = B' := add_sub_cancel B B'
  rw [dist_eq_norm] at hB'
  change ‖H‖ < min (δ / 2) (c / C) at hB'
  have hH1 : ‖H‖ < δ / 2 := hB'.trans_le (min_le_left _ _)
  have hH2 : ‖H‖ ≤ c / C := (hB'.trans_le (min_le_right _ _)).le
  have hq := quad_bound_of_simple B H k hv δ hδ hgap hsat hspan hH1
  rw [hB'_eq] at hq
  rw [Real.norm_eq_abs]
  calc |eigValInc k B' - eigValInc k B - ⟪rankOneSymMatrix v, B' - B⟫_ℝ|
      ≤ C * ‖H‖ ^ 2 := hq
    _ = (C * ‖H‖) * ‖H‖ := by ring
    _ ≤ (C * (c / C)) * ‖H‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH2 hC_pos.le) (norm_nonneg H)
    _ = c * ‖B' - B‖ := by rw [mul_div_cancel₀ c hC_pos.ne']

/-- Whenever `eigValInc k` is Fréchet differentiable at `B : SymMatrix (Fin n)`, the `k`-th
eigenvalue of `B` is simple. -/
theorem not_differentiableAt_of_multiplicity_ge_two {n : ℕ} (B : SymMatrix (Fin n)) (k : Fin n)
    (hdiff : DifferentiableAt ℝ (eigValInc k) B) :
    ∀ j : Fin n, j ≠ k →
      (SymMatrix.isHermitian B).eigenvaluesInc (j.cast (Fintype.card_fin n).symm) ≠
        (SymMatrix.isHermitian B).eigenvaluesInc (k.cast (Fintype.card_fin n).symm) := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀_ne, hj₀_eq⟩ := hnot
  set G : SymMatrix (Fin n) :=
    (InnerProductSpace.toDual ℝ (SymMatrix (Fin n))).symm (fderiv ℝ (eigValInc k) B)
  have hgrad : HasGradientAt (eigValInc k) G B := by
    rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
    exact hdiff.hasFDerivAt
  let castF : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  let hB := SymMatrix.isHermitian B
  let lam : Fin n → ℝ := fun i ↦ hB.eigenvaluesInc (castF i)
  let μ : ℝ := lam k
  have hlam_mono : Monotone lam := fun i₁ i₂ hi ↦
    hB.eigenvaluesInc_mono (Fin.le_def.mpr hi)
  obtain ⟨v, hv⟩ := Matrix.nonempty_normEigenspaceInc hB (castF k)
  obtain ⟨u, _, hu⟩ := exists_orthonormalBasis_eigenvaluesInc_eq hB k hv
  let I_μ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ lam i = μ
  have hk_mem : k ∈ I_μ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
  have hj₀_mem : j₀ ∈ I_μ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_eq⟩
  have hcard_ge_two : 2 ≤ I_μ.card := Finset.one_lt_card.mpr ⟨j₀, hj₀_mem, k, hk_mem, hj₀_ne⟩
  let a : Fin n := I_μ.min' ⟨k, hk_mem⟩
  let b : Fin n := I_μ.max' ⟨k, hk_mem⟩
  have ha_mem : a ∈ I_μ := Finset.min'_mem I_μ ⟨k, hk_mem⟩
  have hb_mem : b ∈ I_μ := Finset.max'_mem I_μ ⟨k, hk_mem⟩
  have ha_le_k : a ≤ k := Finset.min'_le I_μ k hk_mem
  have hk_le_b : k ≤ b := Finset.le_max' I_μ k hk_mem
  have hmem_Icc : ∀ i : Fin n, i ∈ I_μ ↔ a ≤ i ∧ i ≤ b := by
    intro i
    constructor
    · intro hi
      exact ⟨Finset.min'_le I_μ i hi, Finset.le_max' I_μ i hi⟩
    · rintro ⟨hai, hib⟩
      have h1 : μ ≤ lam i := (Finset.mem_filter.mp ha_mem).2 ▸ hlam_mono hai
      have h2 : lam i ≤ μ := (Finset.mem_filter.mp hb_mem).2 ▸ hlam_mono hib
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_antisymm h2 h1⟩
  have hI_eq_Icc : I_μ = Finset.Icc a b := by
    ext i
    rw [hmem_Icc, Finset.mem_Icc]
  have hcard_I : I_μ.card = b.1 + 1 - a.1 := by
    rw [hI_eq_Icc, Fin.card_Icc]
  let off : Finset (Fin n) := Finset.univ \ I_μ
  let δ_cl : ℝ := if hoff : off.Nonempty then off.inf' hoff (fun i ↦ |lam i - μ|) else 1
  have hδ_cl : 0 < δ_cl := by
    dsimp only [δ_cl]
    split_ifs with hoff
    · refine (Finset.lt_inf'_iff hoff).mpr fun i hi ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
      exact (Finset.mem_sdiff.mp hi).2 ∘ fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    · exact zero_lt_one
  have hlt_a_gap : ∀ i : Fin n, i < a → lam i ≤ μ - δ_cl := by
    intro i hia
    have hi_not : i ∉ I_μ := fun hi ↦ hia.not_ge ((hmem_Icc i).mp hi).1
    have hi_off : i ∈ off := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not⟩
    have hle_gap : δ_cl ≤ |lam i - μ| := by
      dsimp only [δ_cl]; rw [dite_eq_left ⟨i, hi_off⟩]
      exact Finset.inf'_le (fun r ↦ |lam r - μ|) hi_off
    have hle_μ : lam i ≤ μ := (Finset.mem_filter.mp ha_mem).2 ▸ hlam_mono hia.le
    rw [abs_of_nonpos (sub_nonpos.mpr hle_μ)] at hle_gap
    linarith
  have hgt_b_gap : ∀ i : Fin n, b < i → μ + δ_cl ≤ lam i := by
    intro i hbi
    have hi_not : i ∉ I_μ := fun hi ↦ hbi.not_ge ((hmem_Icc i).mp hi).2
    have hi_off : i ∈ off := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not⟩
    have hle_gap : δ_cl ≤ |lam i - μ| := by
      dsimp only [δ_cl]; rw [dite_eq_left ⟨i, hi_off⟩]
      exact Finset.inf'_le (fun r ↦ |lam r - μ|) hi_off
    have hμ_le : μ ≤ lam i := (Finset.mem_filter.mp hb_mem).2 ▸ hlam_mono hbi.le
    rw [abs_of_nonneg (sub_nonneg.mpr hμ_le)] at hle_gap
    linarith
  have horder_le : ∀ (g : Fin n → ℝ) (_hg : Monotone g) (θ : ℝ),
      k.1 + 1 ≤ (Finset.univ.filter fun m : Fin n ↦ g m ≤ θ).card → g k ≤ θ := by
    intro g hg θ hcard
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun m : Fin n ↦ g m ≤ θ) ⊆ Finset.Iio k := by
      intro m hm
      rw [Finset.mem_Iio]
      by_contra hkm
      push Not at hkm
      have hgm : g k ≤ g m := hg hkm
      linarith [(Finset.mem_filter.mp hm).2]
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio k)
    omega
  have horder_gt : ∀ (g : Fin n → ℝ) (_hg : Monotone g) (θ : ℝ),
      (Finset.univ.filter fun m : Fin n ↦ g m ≤ θ).card ≤ k.1 → θ < g k := by
    intro g hg θ hcard
    by_contra hle
    push Not at hle
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun m : Fin n ↦ g m ≤ θ := by
      intro m hm
      rw [Finset.mem_Iic] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, (hg hm).trans hle⟩
    have hge := (Fin.card_Iic k).symm.trans_le (Finset.card_le_card hsub)
    omega
  have hsum_J : ∀ (J : Finset (Fin n)), J ⊆ I_μ → ∀ s : ℝ, s = 1 ∨ s = -1 →
      (∑ i ∈ J, ⟪G, rankOneSymMatrix (u i)⟫_ℝ) =
        if s = 1 then (if b.1 - k.1 + 1 ≤ J.card then 1 else 0)
        else (if k.1 - a.1 + 1 ≤ J.card then 1 else 0) := by
    intro J hJ s hs
    let P_J : SymMatrix (Fin n) := ∑ i ∈ J, rankOneSymMatrix (u i)
    let α_J : ℝ :=
      if s = 1 then (if b.1 - k.1 + 1 ≤ J.card then 1 else 0)
      else -(if k.1 - a.1 + 1 ≤ J.card then 1 else 0)
    have hval_on : ∀ t ∈ Set.Ioo (0 : ℝ) (δ_cl / 2),
        eigValInc k (B + (t * s) • P_J) = μ + α_J * t := by
      rintro t ⟨ht0, ht_lt⟩
      let c : Fin n → ℝ := fun i ↦ if i ∈ J then t * s else 0
      have hPJ_eq : (t * s) • P_J = ∑ i : Fin n, c i • rankOneSymMatrix (u i) := by
        dsimp only [P_J, c]
        rw [Finset.smul_sum]
        simp_rw [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_univ_mem]
      let f : Fin n → ℝ := fun i ↦ lam i + c i
      let σ : Equiv.Perm (Fin n) := Tuple.sort f
      have heig_sort := eigenvaluesInc_add_sum_rankOneSymMatrix B u lam
        (fun i ↦ hu i) c σ (Tuple.monotone_sort f) k
      rw [hPJ_eq, heig_sort]
      let g : Fin n → ℝ := f ∘ σ
      have hg : Monotone g := Tuple.monotone_sort f
      have hcard_perm : ∀ θ : ℝ,
          (Finset.univ.filter fun m : Fin n ↦ g m ≤ θ).card =
            (Finset.univ.filter fun i : Fin n ↦ f i ≤ θ).card := fun θ ↦
        Finset.card_bij (fun m _ ↦ σ m)
          (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
          (fun m₁ _ m₂ _ h ↦ σ.injective h)
          (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [g, (Finset.mem_filter.mp hi).2]⟩, σ.apply_symm_apply i⟩)
      rcases hs with rfl | rfl
      · have hf_lt_a : ∀ i < a, f i ≤ μ - δ_cl := fun i hia ↦ by
          have hiJ : i ∉ J := fun hi ↦ hia.not_ge ((hmem_Icc i).mp (hJ hi)).1
          dsimp only [f, c]; rw [ite_eq_right hiJ, add_zero]; exact hlt_a_gap i hia
        have hf_I_notJ : ∀ i ∈ I_μ \ J, f i = μ := fun i hi ↦ by
          obtain ⟨hiI, hiJ⟩ := Finset.mem_sdiff.mp hi
          dsimp only [f, c]; rw [ite_eq_right hiJ, add_zero]; exact (Finset.mem_filter.mp hiI).2
        have hf_J : ∀ i ∈ J, f i = μ + t := fun i hiJ ↦ by
          dsimp only [f, c]; rw [ite_eq_left hiJ, mul_one, (Finset.mem_filter.mp (hJ hiJ)).2]
        have hf_gt_b : ∀ i, b < i → μ + δ_cl ≤ f i := fun i hbi ↦ by
          have hiJ : i ∉ J := fun hi ↦ hbi.not_ge ((hmem_Icc i).mp (hJ hi)).2
          dsimp only [f, c]; rw [ite_eq_right hiJ, add_zero]; exact hgt_b_gap i hbi
        have hfilt_μ : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ) =
            Finset.Iio a ∪ (I_μ \ J) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_Iio, Finset.mem_sdiff]
          rcases lt_trichotomy i a with hia | rfl | hai
          · exact ⟨fun _ ↦ .inl hia, fun _ ↦ (hf_lt_a i hia).trans (by linarith)⟩
          · by_cases haJ : a ∈ J
            · constructor
              · intro hle; linarith [hf_J a haJ]
              · rintro (h | ⟨_, h⟩)
                · exact absurd h (lt_irrefl a)
                · exact absurd haJ h
            · exact ⟨fun _ ↦ .inr ⟨ha_mem, haJ⟩,
                fun _ ↦ (hf_I_notJ a (Finset.mem_sdiff.mpr ⟨ha_mem, haJ⟩)).le⟩
          · rcases le_or_gt i b with hib | hbi
            · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai.le, hib⟩
              by_cases hiJ : i ∈ J
              · constructor
                · intro hle; linarith [hf_J i hiJ]
                · rintro (h | ⟨_, h⟩)
                  · exact absurd h hai.not_gt
                  · exact absurd hiJ h
              · exact ⟨fun _ ↦ .inr ⟨hiI, hiJ⟩,
                  fun _ ↦ (hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)).le⟩
            · constructor
              · intro hle; linarith [hf_gt_b i hbi]
              · rintro (h | ⟨h, _⟩)
                · exact absurd (hai.trans h) (lt_irrefl a)
                · exact absurd h (fun hiI ↦ hbi.not_ge ((hmem_Icc i).mp hiI).2)
        have hdisj : Disjoint (Finset.Iio a) (I_μ \ J) :=
          Finset.disjoint_left.mpr fun i h1 h2 ↦
            (Finset.mem_Iio.mp h1).not_ge ((hmem_Icc i).mp (Finset.mem_sdiff.mp h2).1).1
        have hcard_μ : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ).card = b.1 + 1 - J.card := by
          rw [hfilt_μ, Finset.card_union_of_disjoint hdisj, Fin.card_Iio,
            Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr hJ, hcard_I]
          have hJ_le : J.card ≤ b.1 + 1 - a.1 := hcard_I ▸ Finset.card_le_card hJ
          omega
        have hfilt_μt : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ + t) = Finset.Iic b := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          rcases le_or_gt i b with hib | hbi
          · refine ⟨fun _ ↦ hib, fun _ ↦ ?_⟩
            rcases lt_or_ge i a with hia | hai
            · exact (hf_lt_a i hia).trans (by linarith)
            · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
              by_cases hiJ : i ∈ J
              · rw [hf_J i hiJ]
              · rw [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)]; linarith
          · exact ⟨fun hle ↦ by linarith [hf_gt_b i hbi], fun hle ↦ absurd hle hbi.not_ge⟩
        have hcard_μt : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ + t).card = b.1 + 1 := by
          rw [hfilt_μt, Fin.card_Iic]
        by_cases hcond : b.1 - k.1 + 1 ≤ J.card
        · have hle_k : (Finset.univ.filter fun m : Fin n ↦ g m ≤ μ).card ≤ k.1 := by
            rw [hcard_perm, hcard_μ]
            have hk_le_b' : k.1 ≤ b.1 := hk_le_b
            omega
          have hgt_μ : μ < g k := horder_gt g hg μ hle_k
          have hge_μt : μ + t ≤ g k := by
            set i : Fin n := σ k
            change μ + t ≤ f i
            change μ < f i at hgt_μ
            rcases lt_or_ge i a with hia | hai
            · linarith [hf_lt_a i hia]
            · rcases le_or_gt i b with hib | hbi
              · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
                by_cases hiJ : i ∈ J
                · rw [hf_J i hiJ]
                · exfalso; linarith [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)]
              · linarith [hf_gt_b i hbi]
          have hle_μt : g k ≤ μ + t := horder_le g hg (μ + t) (by
            rw [hcard_perm, hcard_μt]
            have hk_le_b' : k.1 ≤ b.1 := hk_le_b
            omega)
          have hgk_eq : g k = μ + t := le_antisymm hle_μt hge_μt
          dsimp only [α_J]
          rw [ite_eq_left rfl, ite_eq_left hcond, one_mul]
          exact hgk_eq
        · have hk_le : k.1 + 1 ≤ (Finset.univ.filter fun m : Fin n ↦ g m ≤ μ).card := by
            rw [hcard_perm, hcard_μ]
            have hk_le_b' : k.1 ≤ b.1 := hk_le_b
            omega
          have hle_μ : g k ≤ μ := horder_le g hg μ hk_le
          have hfilt_lt_μ : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ - δ_cl) =
              Finset.Iio a := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
            rcases lt_or_ge i a with hia | hai
            · exact ⟨fun _ ↦ hia, fun _ ↦ hf_lt_a i hia⟩
            · rcases le_or_gt i b with hib | hbi
              · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
                by_cases hiJ : i ∈ J
                · exact ⟨fun hle ↦ by linarith [hf_J i hiJ], fun h ↦ absurd h hai.not_gt⟩
                · exact ⟨fun hle ↦ by
                    linarith [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)],
                    fun h ↦ absurd h hai.not_gt⟩
              · exact ⟨fun hle ↦ by linarith [hf_gt_b i hbi], fun h ↦ absurd h hai.not_gt⟩
          have hle_k_a : (Finset.univ.filter fun m : Fin n ↦ g m ≤ μ - δ_cl).card ≤ k.1 := by
            rw [hcard_perm, hfilt_lt_μ, Fin.card_Iio]
            exact ha_le_k
          have hgt_gap : μ - δ_cl < g k := horder_gt g hg (μ - δ_cl) hle_k_a
          have hge_μ : μ ≤ g k := by
            set i : Fin n := σ k
            change μ ≤ f i
            change μ - δ_cl < f i at hgt_gap
            rcases lt_or_ge i a with hia | hai
            · exfalso; linarith [hf_lt_a i hia]
            · rcases le_or_gt i b with hib | hbi
              · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
                by_cases hiJ : i ∈ J
                · rw [hf_J i hiJ]; linarith
                · rw [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)]
              · linarith [hf_gt_b i hbi]
          have hgk_eq : g k = μ := le_antisymm hle_μ hge_μ
          dsimp only [α_J]
          rw [ite_eq_left rfl, ite_eq_right hcond, zero_mul, add_zero]
          exact hgk_eq
      · have hs_ne : (-1 : ℝ) ≠ 1 := by norm_num
        have hf_lt_a : ∀ i < a, f i ≤ μ - δ_cl := fun i hia ↦ by
          have hiJ : i ∉ J := fun hi ↦ hia.not_ge ((hmem_Icc i).mp (hJ hi)).1
          dsimp only [f, c]; rw [ite_eq_right hiJ, add_zero]; exact hlt_a_gap i hia
        have hf_J : ∀ i ∈ J, f i = μ - t := fun i hiJ ↦ by
          dsimp only [f, c]
          rw [ite_eq_left hiJ, (Finset.mem_filter.mp (hJ hiJ)).2]
          ring
        have hf_I_notJ : ∀ i ∈ I_μ \ J, f i = μ := fun i hi ↦ by
          obtain ⟨hiI, hiJ⟩ := Finset.mem_sdiff.mp hi
          dsimp only [f, c]; rw [ite_eq_right hiJ, add_zero]; exact (Finset.mem_filter.mp hiI).2
        have hf_gt_b : ∀ i, b < i → μ + δ_cl ≤ f i := fun i hbi ↦ by
          have hiJ : i ∉ J := fun hi ↦ hbi.not_ge ((hmem_Icc i).mp (hJ hi)).2
          dsimp only [f, c]; rw [ite_eq_right hiJ, add_zero]; exact hgt_b_gap i hbi
        have hfilt_μmt : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ - t) =
            Finset.Iio a ∪ J := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_Iio]
          rcases lt_or_ge i a with hia | hai
          · exact ⟨fun _ ↦ .inl hia, fun _ ↦ (hf_lt_a i hia).trans (by linarith)⟩
          · rcases le_or_gt i b with hib | hbi
            · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
              by_cases hiJ : i ∈ J
              · exact ⟨fun _ ↦ .inr hiJ, fun _ ↦ (hf_J i hiJ).le⟩
              · constructor
                · intro hle; linarith [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)]
                · rintro (h | h)
                  · exact absurd h hai.not_gt
                  · exact absurd h hiJ
            · exact ⟨fun hle ↦ by linarith [hf_gt_b i hbi], fun h ↦ by
                rcases h with h | h
                · exact absurd h hai.not_gt
                · exact absurd hbi (not_lt.mpr ((hmem_Icc i).mp (hJ h)).2)⟩
        have hdisj : Disjoint (Finset.Iio a) J :=
          Finset.disjoint_left.mpr fun i h1 h2 ↦
            (Finset.mem_Iio.mp h1).not_ge ((hmem_Icc i).mp (hJ h2)).1
        have hcard_μmt : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ - t).card =
            a.1 + J.card := by
          rw [hfilt_μmt, Finset.card_union_of_disjoint hdisj, Fin.card_Iio]
        have hfilt_μ : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ) = Finset.Iic b := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          rcases le_or_gt i b with hib | hbi
          · refine ⟨fun _ ↦ hib, fun _ ↦ ?_⟩
            rcases lt_or_ge i a with hia | hai
            · exact (hf_lt_a i hia).trans (by linarith)
            · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
              by_cases hiJ : i ∈ J
              · rw [hf_J i hiJ]; linarith
              · rw [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)]
          · exact ⟨fun hle ↦ by linarith [hf_gt_b i hbi], fun hle ↦ absurd hle hbi.not_ge⟩
        have hcard_μ : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ).card = b.1 + 1 := by
          rw [hfilt_μ, Fin.card_Iic]
        have hfilt_gap : (Finset.univ.filter fun i : Fin n ↦ f i ≤ μ - δ_cl) = Finset.Iio a := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          rcases lt_or_ge i a with hia | hai
          · exact ⟨fun _ ↦ hia, fun _ ↦ hf_lt_a i hia⟩
          · rcases le_or_gt i b with hib | hbi
            · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
              by_cases hiJ : i ∈ J
              · exact ⟨fun hle ↦ by linarith [hf_J i hiJ], fun h ↦ absurd h hai.not_gt⟩
              · exact ⟨fun hle ↦ by
                  linarith [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)],
                  fun h ↦ absurd h hai.not_gt⟩
            · exact ⟨fun hle ↦ by linarith [hf_gt_b i hbi], fun h ↦ absurd h hai.not_gt⟩
        have hle_k_a : (Finset.univ.filter fun m : Fin n ↦ g m ≤ μ - δ_cl).card ≤ k.1 := by
          rw [hcard_perm, hfilt_gap, Fin.card_Iio]
          exact ha_le_k
        have hgt_gap : μ - δ_cl < g k := horder_gt g hg (μ - δ_cl) hle_k_a
        by_cases hcond : k.1 - a.1 + 1 ≤ J.card
        · have hk_le : k.1 + 1 ≤ (Finset.univ.filter fun m : Fin n ↦ g m ≤ μ - t).card := by
            rw [hcard_perm, hcard_μmt]
            have ha_le_k' : a.1 ≤ k.1 := ha_le_k
            omega
          have hle_μmt : g k ≤ μ - t := horder_le g hg (μ - t) hk_le
          have hge_μmt : μ - t ≤ g k := by
            set i : Fin n := σ k
            change μ - t ≤ f i
            change μ - δ_cl < f i at hgt_gap
            rcases lt_or_ge i a with hia | hai
            · exfalso; linarith [hf_lt_a i hia]
            · rcases le_or_gt i b with hib | hbi
              · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
                by_cases hiJ : i ∈ J
                · rw [hf_J i hiJ]
                · rw [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)]; linarith
              · linarith [hf_gt_b i hbi]
          have hgk_eq : g k = μ - t := le_antisymm hle_μmt hge_μmt
          dsimp only [α_J]
          rw [ite_eq_right hs_ne, ite_eq_left hcond]
          ring_nf
          exact hgk_eq
        · have hle_k : (Finset.univ.filter fun m : Fin n ↦ g m ≤ μ - t).card ≤ k.1 := by
            rw [hcard_perm, hcard_μmt]
            have ha_le_k' : a.1 ≤ k.1 := ha_le_k
            omega
          have hgt_μmt : μ - t < g k := horder_gt g hg (μ - t) hle_k
          have hge_μ : μ ≤ g k := by
            set i : Fin n := σ k
            change μ ≤ f i
            change μ - t < f i at hgt_μmt
            rcases lt_or_ge i a with hia | hai
            · linarith [hf_lt_a i hia]
            · rcases le_or_gt i b with hib | hbi
              · have hiI : i ∈ I_μ := (hmem_Icc i).mpr ⟨hai, hib⟩
                by_cases hiJ : i ∈ J
                · exfalso; linarith [hf_J i hiJ]
                · rw [hf_I_notJ i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)]
              · linarith [hf_gt_b i hbi]
          have hle_μ : g k ≤ μ := horder_le g hg μ (by
            rw [hcard_perm, hcard_μ]
            have hk_le_b' : k.1 ≤ b.1 := hk_le_b
            omega)
          have hgk_eq : g k = μ := le_antisymm hle_μ hge_μ
          dsimp only [α_J]
          rw [ite_eq_right hs_ne, ite_eq_right hcond, neg_zero, zero_mul, add_zero]
          exact hgk_eq
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ B + (t * s) • P_J) (s • P_J) 0 :=
      (hasDerivAt_const_add_iff B).mpr ((hasDerivAt_mul_const s).smul_const P_J)
    have hcomp_deriv : HasDerivWithinAt (fun t : ℝ ↦ eigValInc k (B + (t * s) • P_J))
        ⟪G, s • P_J⟫_ℝ (Set.Ioi 0) 0 := by
      have hgrad' : HasFDerivAt (eigValInc k) (InnerProductSpace.toDual ℝ (SymMatrix (Fin n)) G)
          (B + ((0 : ℝ) * s) • P_J) := by
        simpa [zero_mul, zero_smul, add_zero] using hgrad.hasFDerivAt
      exact (hgrad'.comp_hasDerivAt (0 : ℝ) hline_deriv).hasDerivWithinAt
    have haff_deriv : HasDerivWithinAt (fun t : ℝ ↦ μ + α_J * t) α_J (Set.Ioi 0) 0 :=
      ((hasDerivAt_const_add_iff μ).mpr (hasDerivAt_const_mul α_J)).hasDerivWithinAt
    have hev_eq : (fun t : ℝ ↦ eigValInc k (B + (t * s) • P_J)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ μ + α_J * t) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ_cl)] with t ht
      exact hval_on t ht
    have hμ_eq : eigValInc k B = μ := rfl
    have hderiv_eq : ⟪G, s • P_J⟫_ℝ = α_J :=
      (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _
        (hcomp_deriv.congr_of_eventuallyEq hev_eq.symm
          (by simpa [mul_zero, add_zero] using hμ_eq.symm))
        haff_deriv
    have hinner_eq : ⟪G, s • P_J⟫_ℝ = s * ∑ i ∈ J, ⟪G, rankOneSymMatrix (u i)⟫_ℝ := by
      dsimp only [P_J]
      rw [inner_smul_right, inner_sum]
    rw [hinner_eq] at hderiv_eq
    rcases hs with rfl | rfl
    · rw [one_mul] at hderiv_eq
      dsimp only [α_J] at hderiv_eq
      rw [ite_eq_left (rfl : (1 : ℝ) = 1)] at hderiv_eq ⊢
      exact hderiv_eq
    · have hs_ne : (-1 : ℝ) ≠ 1 := by norm_num
      dsimp only [α_J] at hderiv_eq
      rw [ite_eq_right hs_ne] at hderiv_eq
      rw [ite_eq_right hs_ne]
      linarith
  let p : ℕ := b.1 - k.1 + 1
  let q : ℕ := k.1 - a.1 + 1
  have ha_lt_b : a < b := by
    have ha_le_b : a ≤ b := ha_le_k.trans hk_le_b
    by_contra hab
    have heq : a = b := le_antisymm ha_le_b (not_lt.mp hab)
    rw [heq] at hcard_I
    omega
  have ha_ne_b : a ≠ b := ha_lt_b.ne
  have hp_pos : 1 ≤ p := by omega
  have hq_pos : 1 ≤ q := by omega
  have hpq_sum : p + q = I_μ.card + 1 := by
    have ha1 : a.1 ≤ k.1 := ha_le_k
    have hk1 : k.1 ≤ b.1 := hk_le_b
    rw [hcard_I]
    omega
  by_cases hp1 : p = 1
  · have ha_eq := hsum_J {a} (Finset.singleton_subset_iff.mpr ha_mem) 1 (.inl rfl)
    have hb_eq := hsum_J {b} (Finset.singleton_subset_iff.mpr hb_mem) 1 (.inl rfl)
    have hab_eq := hsum_J {a, b}
      (Finset.insert_subset ha_mem (Finset.singleton_subset_iff.mpr hb_mem)) 1 (.inl rfl)
    simp only [Finset.sum_singleton, Finset.card_singleton] at ha_eq hb_eq
    have hp_le1 : b.1 - k.1 + 1 ≤ 1 := by omega
    have hp_le2 : b.1 - k.1 + 1 ≤ ({a, b} : Finset (Fin n)).card := by
      rw [Finset.card_pair ha_ne_b]; omega
    rw [ite_true, ite_eq_left hp_le1] at ha_eq hb_eq
    rw [ite_eq_left (rfl : (1 : ℝ) = 1), ite_eq_left hp_le2, Finset.sum_pair ha_ne_b] at hab_eq
    linarith
  · by_cases hq1 : q = 1
    · have hs_ne : (-1 : ℝ) ≠ 1 := by norm_num
      have ha_eq := hsum_J {a} (Finset.singleton_subset_iff.mpr ha_mem) (-1) (.inr rfl)
      have hb_eq := hsum_J {b} (Finset.singleton_subset_iff.mpr hb_mem) (-1) (.inr rfl)
      have hab_eq := hsum_J {a, b}
        (Finset.insert_subset ha_mem (Finset.singleton_subset_iff.mpr hb_mem)) (-1) (.inr rfl)
      simp only [Finset.sum_singleton, Finset.card_singleton] at ha_eq hb_eq
      have hq_le1 : k.1 - a.1 + 1 ≤ 1 := by omega
      have hq_le2 : k.1 - a.1 + 1 ≤ ({a, b} : Finset (Fin n)).card := by
        rw [Finset.card_pair ha_ne_b]; omega
      rw [ite_eq_right hs_ne, ite_eq_left hq_le1] at ha_eq hb_eq
      rw [ite_eq_right hs_ne, ite_eq_left hq_le2, Finset.sum_pair ha_ne_b] at hab_eq
      linarith
    · have hp_ge2 : 2 ≤ p := by omega
      have hq_ge2 : 2 ≤ q := by omega
      have hp1_le : p - 1 ≤ I_μ.card := by omega
      obtain ⟨J₀, hJ₀_sub, hJ₀_card⟩ := Finset.exists_subset_card_eq hp1_le
      have hsdiff_card : 2 ≤ (I_μ \ J₀).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr hJ₀_sub]
        omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (I_μ \ J₀).card)
      obtain ⟨hi₁I, hi₁J⟩ := Finset.mem_sdiff.mp hi₁
      obtain ⟨hi₂I, hi₂J⟩ := Finset.mem_sdiff.mp hi₂
      have h0_eq := hsum_J J₀ hJ₀_sub 1 (.inl rfl)
      have h1_eq := hsum_J (insert i₁ J₀) (Finset.insert_subset hi₁I hJ₀_sub) 1 (.inl rfl)
      have h2_eq := hsum_J (insert i₂ J₀) (Finset.insert_subset hi₂I hJ₀_sub) 1 (.inl rfl)
      have h12_eq := hsum_J (insert i₁ (insert i₂ J₀))
        (Finset.insert_subset hi₁I (Finset.insert_subset hi₂I hJ₀_sub)) 1 (.inl rfl)
      have hnot0 : ¬ (b.1 - k.1 + 1 ≤ J₀.card) := by omega
      have hle1 : b.1 - k.1 + 1 ≤ (insert i₁ J₀).card := by
        rw [Finset.card_insert_of_notMem hi₁J]; omega
      have hle2 : b.1 - k.1 + 1 ≤ (insert i₂ J₀).card := by
        rw [Finset.card_insert_of_notMem hi₂J]; omega
      have hi₁_not2 : i₁ ∉ insert i₂ J₀ := by
        rw [Finset.mem_insert]
        exact not_or.mpr ⟨hi₁₂, hi₁J⟩
      have hle12 : b.1 - k.1 + 1 ≤ (insert i₁ (insert i₂ J₀)).card := by
        rw [Finset.card_insert_of_notMem hi₁_not2, Finset.card_insert_of_notMem hi₂J]; omega
      rw [ite_eq_left (rfl : (1 : ℝ) = 1), ite_eq_right hnot0] at h0_eq
      rw [ite_eq_left (rfl : (1 : ℝ) = 1), ite_eq_left hle1, Finset.sum_insert hi₁J, h0_eq,
        add_zero] at h1_eq
      rw [ite_eq_left (rfl : (1 : ℝ) = 1), ite_eq_left hle2, Finset.sum_insert hi₂J, h0_eq,
        add_zero] at h2_eq
      rw [ite_eq_left (rfl : (1 : ℝ) = 1), ite_eq_left hle12, Finset.sum_insert hi₁_not2,
        Finset.sum_insert hi₂J, h0_eq, h1_eq, h2_eq] at h12_eq
      norm_num at h12_eq

/-- **Exact Clarke generalized gradient of the `k`-th ascending eigenvalue** on `SymMatrix (Fin n)`:
$$\partial_C \lambda_k(A) =
  \mathrm{conv}\bigl\{ v \otimes v \;\big|\; v \in E_k(A),\; \|v\|_2 = 1 \bigr\}.$$ -/
theorem clarkeGradSubdiff_eigValInc_eq_convexHull {n : ℕ} (k : Fin n) (A : SymMatrix (Fin n)) :
    VariationalAnalysis.clarkeGradSubdiff (eigValInc k) A =
      convexHull ℝ
        {rankOneSymMatrix v |
          v ∈ Matrix.normEigenspaceInc (SymMatrix.isHermitian A)
            (k.cast (Fintype.card_fin n).symm)} := by
  classical
  let k' : Fin (Fintype.card (Fin n)) := k.cast (Fintype.card_fin n).symm
  let S_A : Set (SymMatrix (Fin n)) :=
    {rankOneSymMatrix v | v ∈ Matrix.normEigenspaceInc (SymMatrix.isHermitian A) k'}
  have hlocLip : ∀ X : SymMatrix (Fin n),
      VariationalAnalysis.IsLocallyLipschitzAt (eigValInc k) X :=
    fun X ↦ ⟨1, zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using (lipschitzWith_one_eigValInc k).dist_le_mul y z⟩
  refine subset_antisymm ?_ ?_
  · intro G hG
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
      ← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff (hlocLip A),
      VariationalAnalysis.clarkeJacobian_def] at hG
    let toDualL : SymMatrix (Fin n) →ₗ[ℝ] (SymMatrix (Fin n) →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ (SymMatrix (Fin n))).toLinearMap
    have hbou : VariationalAnalysis.bouligandJacobian (eigValInc k) A ⊆ toDualL '' S_A := by
      rintro M hM
      rw [VariationalAnalysis.mem_bouligandJacobian_iff] at hM
      obtain ⟨u, hu_lim, hu_diff, hu_fderiv⟩ := hM
      choose v hv using fun m : ℕ ↦
        Matrix.nonempty_normEigenspaceInc (SymMatrix.isHermitian (u m)) k'
      have hfderiv_eq : ∀ m : ℕ,
          fderiv ℝ (eigValInc k) (u m) = toDualL (rankOneSymMatrix (v m)) := by
        intro m
        have hsimple := not_differentiableAt_of_multiplicity_ge_two (u m) k (hu_diff m)
        exact (hasGradientAt_eigValInc_of_simple (u m) k (hv m) hsimple).hasFDerivAt.fderiv
      have hv_sphere : ∀ m : ℕ, v m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        fun m ↦ by simpa [Metric.mem_sphere, dist_zero_right] using (hv m).2
      obtain ⟨v₀, hv₀_sphere, φ, hφ, hv_lim⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hv_sphere
      have hv₀_norm : ‖v₀‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hv₀_sphere
      have hv₀_eig : v₀ ∈ Matrix.eigenspaceInc (SymMatrix.isHermitian A) k' := by
        rw [Matrix.mem_eigenspaceInc_iff]
        have heq_m : ∀ m : ℕ,
            (u (φ m)).val.toEuclideanLin (v (φ m)) = eigValInc k (u (φ m)) • v (φ m) :=
          fun m ↦ (Matrix.mem_eigenspaceInc_iff (SymMatrix.isHermitian (u (φ m))) k').mp
            (hv (φ m)).1
        have hlim_lhs : Tendsto (fun m : ℕ ↦ (u (φ m)).val.toEuclideanLin (v (φ m))) atTop
            (𝓝 (A.val.toEuclideanLin v₀)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have h1 : ∀ᶠ m in atTop, dist (u (φ m)) A < ε / 2 :=
            (Metric.tendsto_nhds.mp (hu_lim.comp hφ.tendsto_atTop)) (ε / 2) (half_pos hε)
          have h2 : ∀ᶠ m in atTop, dist (v (φ m)) v₀ < (ε / 2) / (‖A‖ + 1) :=
            (Metric.tendsto_nhds.mp hv_lim) ((ε / 2) / (‖A‖ + 1)) (by positivity)
          filter_upwards [h1, h2] with m hm1 hm2
          rw [dist_eq_norm] at hm1 hm2
          rw [dist_eq_norm]
          have hsub_lin : (u (φ m)).val.toEuclideanLin (v (φ m)) - A.val.toEuclideanLin v₀ =
              (u (φ m) - A).val.toEuclideanLin (v (φ m)) +
                A.val.toEuclideanLin (v (φ m) - v₀) := by
            refine PiLp.ext fun i ↦ ?_
            simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec,
              dotProduct, SymMatrix.val_sub, Matrix.sub_apply, sub_mul, mul_sub,
              Finset.sum_sub_distrib]
            ring
          calc ‖(u (φ m)).val.toEuclideanLin (v (φ m)) - A.val.toEuclideanLin v₀‖
              = ‖(u (φ m) - A).val.toEuclideanLin (v (φ m)) +
                  A.val.toEuclideanLin (v (φ m) - v₀)‖ := by rw [hsub_lin]
            _ ≤ ‖(u (φ m) - A).val.toEuclideanLin (v (φ m))‖ +
                  ‖A.val.toEuclideanLin (v (φ m) - v₀)‖ := norm_add_le _ _
            _ ≤ ‖u (φ m) - A‖ * ‖v (φ m)‖ + ‖A‖ * ‖v (φ m) - v₀‖ :=
                add_le_add (norm_toEuclideanLin_le_norm _ _) (norm_toEuclideanLin_le_norm _ _)
            _ = ‖u (φ m) - A‖ + ‖A‖ * ‖v (φ m) - v₀‖ := by rw [(hv (φ m)).2, mul_one]
            _ < ε / 2 + (‖A‖ + 1) * ((ε / 2) / (‖A‖ + 1)) := by
                have hA1 : ‖A‖ * ‖v (φ m) - v₀‖ ≤ (‖A‖ + 1) * ‖v (φ m) - v₀‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
                have hA2 : (‖A‖ + 1) * ‖v (φ m) - v₀‖ <
                    (‖A‖ + 1) * ((ε / 2) / (‖A‖ + 1)) :=
                  mul_lt_mul_of_pos_left hm2 (by positivity)
                linarith
            _ = ε := by rw [mul_div_cancel₀ (ε / 2) (by positivity), add_halves]
        have hlim_rhs : Tendsto (fun m : ℕ ↦ eigValInc k (u (φ m)) • v (φ m)) atTop
            (𝓝 (eigValInc k A • v₀)) :=
          ((continuous_eigValInc k).tendsto A |>.comp (hu_lim.comp hφ.tendsto_atTop)).smul hv_lim
        exact tendsto_nhds_unique (hlim_lhs.congr heq_m) hlim_rhs
      have hv₀_mem : v₀ ∈ Matrix.normEigenspaceInc (SymMatrix.isHermitian A) k' :=
        ⟨hv₀_eig, hv₀_norm⟩
      have hM_eq : M = toDualL (rankOneSymMatrix v₀) := by
        have hlim1 := hu_fderiv.comp hφ.tendsto_atTop
        have hlim2 :
            Tendsto (fun m : ℕ ↦ toDualL (rankOneSymMatrix (v (φ m))))
            atTop (𝓝 (toDualL (rankOneSymMatrix v₀))) :=
          (InnerProductSpace.toDual ℝ (SymMatrix (Fin n))).continuous.tendsto _ |>.comp
            (continuous_rankOneSymMatrix.tendsto v₀ |>.comp hv_lim)
        exact tendsto_nhds_unique hlim1 (hlim2.congr fun m ↦ (hfderiv_eq (φ m)).symm)
      exact ⟨rankOneSymMatrix v₀, ⟨v₀, hv₀_mem, rfl⟩, hM_eq.symm⟩
    have hconv_sub :
        convexHull ℝ (VariationalAnalysis.bouligandJacobian (eigValInc k) A) ⊆
          toDualL '' convexHull ℝ S_A :=
      convexHull_min
        (hbou.trans (Set.image_mono (subset_convexHull ℝ S_A)))
        ((convex_convexHull ℝ S_A).linear_image toDualL)
    obtain ⟨G', hG'_mem, hG'_eq⟩ := hconv_sub hG
    have hGG' : G = G' := (InnerProductSpace.toDual ℝ (SymMatrix (Fin n))).injective hG'_eq.symm
    exact hGG' ▸ hG'_mem
  · refine convexHull_min ?_ (VariationalAnalysis.convex_clarkeGradSubdiff (eigValInc k) A)
    rintro _ ⟨v, hv, rfl⟩
    let hA := SymMatrix.isHermitian A
    let lam : Fin n → ℝ := fun i ↦ hA.eigenvaluesInc (i.cast (Fintype.card_fin n).symm)
    have hlam_mono : Monotone lam := fun i₁ i₂ hi ↦
      hA.eigenvaluesInc_mono (Fin.le_def.mpr hi)
    obtain ⟨u, huk, hu⟩ := exists_orthonormalBasis_eigenvaluesInc_eq hA k hv
    let B_seq : ℕ → SymMatrix (Fin n) := fun m ↦
      A + ∑ i : Fin n, (((m : ℝ) + 1)⁻¹ / (n ^ 2 + 1) * (i.1 : ℝ)) • rankOneSymMatrix (u i)
    have hB_lim : Tendsto B_seq atTop (𝓝 A) := by
      have h0_gen : ∀ s : Finset (Fin n), Tendsto (fun m : ℕ ↦
          ∑ i ∈ s, (((m : ℝ) + 1)⁻¹ / (n ^ 2 + 1) * (i.1 : ℝ)) • rankOneSymMatrix (u i))
          atTop (𝓝 (0 : SymMatrix (Fin n))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hsc : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ / (n ^ 2 + 1) * (a.1 : ℝ))
                atTop (𝓝 (0 : ℝ)) := by
              have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
              simp_rw [one_div] at hinv
              have hmul := (hinv.div_const ((n : ℝ) ^ 2 + 1)).mul_const (a.1 : ℝ)
              rwa [zero_div, zero_mul] at hmul
            have hterm := hsc.smul (tendsto_const_nhds (x := rankOneSymMatrix (u a)))
            rw [zero_smul] at hterm
            have hadd := hterm.add ih
            rwa [add_zero] at hadd
      have hsum_add := tendsto_const_nhds (x := A) |>.add (h0_gen Finset.univ)
      rwa [add_zero] at hsum_add
    have hgrad_seq : ∀ m : ℕ,
        HasGradientAt (eigValInc k) (rankOneSymMatrix v) (B_seq m) := by
      intro m
      let c : Fin n → ℝ := fun i ↦ ((m : ℝ) + 1)⁻¹ / (n ^ 2 + 1) * (i.1 : ℝ)
      have hc_strict : StrictMono c := by
        intro i₁ i₂ hi
        have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ / (n ^ 2 + 1) := by positivity
        exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hi) hpos
      have hf_strict : StrictMono (fun i ↦ lam i + c i) := hlam_mono.add_strictMono hc_strict
      have heig_B : ∀ j : Fin n, eigValInc j (B_seq m) = lam j + c j := fun j ↦
        eigenvaluesInc_add_sum_rankOneSymMatrix A u lam hu c
          (Equiv.refl (Fin n)) hf_strict.monotone j
      have hv_eig_B :
          v ∈ Matrix.normEigenspaceInc (SymMatrix.isHermitian (B_seq m)) k' := by
        refine ⟨?_, hv.2⟩
        rw [Matrix.mem_eigenspaceInc_iff]
        have hB_eig_v : (B_seq m).val.toEuclideanLin v = (lam k + c k) • v := by
          have hcoe : (B_seq m).val = A.val + ∑ i : Fin n, c i • (rankOneSymMatrix (u i)).val := by
            dsimp only [B_seq, c]
            rw [SymMatrix.val_add, SymMatrix.val_sum]
            simp_rw [SymMatrix.val_smul]
          have hlin : (A.val + ∑ i : Fin n, c i • (rankOneSymMatrix (u i)).val).toEuclideanLin =
              A.val.toEuclideanLin +
                ∑ i : Fin n, c i • (rankOneSymMatrix (u i)).val.toEuclideanLin := by
            ext x i
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          rw [← huk, hcoe, hlin, LinearMap.add_apply, LinearMap.sum_apply]
          simp only [LinearMap.smul_apply, rankOneSymMatrix_toEuclideanLin_apply]
          have hsum : (∑ i : Fin n, c i • (⟪u i, u k⟫_ℝ • u i)) = c k • u k := by
            have hite : ∀ i : Fin n, c i • (⟪u i, u k⟫_ℝ • u i) =
                if i = k then c k • u k else 0 := fun i ↦ by
              rw [orthonormal_iff_ite.mp u.orthonormal i k]; split_ifs with hik <;> simp [hik]
            simp [hite]
          rw [hu k, hsum, ← add_smul]
        have hval_k : (SymMatrix.isHermitian (B_seq m)).eigenvaluesInc k' = lam k + c k :=
          heig_B k
        rw [hval_k]
        exact hB_eig_v
      have hsimple_B : ∀ j : Fin n, j ≠ k →
          (SymMatrix.isHermitian (B_seq m)).eigenvaluesInc (j.cast (Fintype.card_fin n).symm) ≠
            (SymMatrix.isHermitian (B_seq m)).eigenvaluesInc k' := by
        intro j hjk
        change eigValInc j (B_seq m) ≠ eigValInc k (B_seq m)
        rw [heig_B j, heig_B k]
        exact hf_strict.injective.ne hjk
      exact hasGradientAt_eigValInc_of_simple (B_seq m) k hv_eig_B hsimple_B
    have hbou_mem :
        InnerProductSpace.toDual ℝ (SymMatrix (Fin n)) (rankOneSymMatrix v) ∈
          VariationalAnalysis.bouligandJacobian (eigValInc k) A := by
      refine ⟨B_seq, hB_lim, fun m ↦ (hgrad_seq m).differentiableAt, ?_⟩
      have hfderiv_const :
          (fun m : ℕ ↦ fderiv ℝ (eigValInc k) (B_seq m)) =
            fun _ ↦ InnerProductSpace.toDual ℝ (SymMatrix (Fin n)) (rankOneSymMatrix v) :=
        funext fun m ↦ (hgrad_seq m).hasFDerivAt.fderiv
      rw [hfderiv_const]
      exact tendsto_const_nhds
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
      ← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff (hlocLip A)]
    exact VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _ hbou_mem

end SymmetricClarkeGradient

section Witnesses

/-- **Non-vacuity and non-differentiability witness on `SymMatrix (Fin 2)`**: at
`0 : SymMatrix (Fin 2)`, both eigenvalues merge at `0`, so `eigValInc k` is not differentiable at
`0` and its Clarke generalized gradient is the full convex hull of unit rank-one symmetric matrices
(containing the interior density matrix `(1 / 2) • (e₀ ⊗ e₀ + e₁ ⊗ e₁)`). -/
theorem exists_not_differentiableAt_and_clarkeGradSubdiff_fin_two (k : Fin 2) :
    ¬ DifferentiableAt ℝ (eigValInc k) 0 ∧
      VariationalAnalysis.clarkeGradSubdiff (eigValInc k) 0 =
        convexHull ℝ {rankOneSymMatrix v | (v : EuclideanSpace ℝ (Fin 2)) (_ : ‖v‖ = 1)} ∧
      ((1 / 2 : ℝ) • rankOneSymMatrix (EuclideanSpace.single 0 (1 : ℝ)) +
        (1 / 2 : ℝ) • rankOneSymMatrix (EuclideanSpace.single 1 (1 : ℝ))) ∈
        VariationalAnalysis.clarkeGradSubdiff (eigValInc k) 0 := by
  let k' : Fin (Fintype.card (Fin 2)) := k.cast (Fintype.card_fin 2).symm
  have hzero_eig : ∀ j : Fin 2,
      (SymMatrix.isHermitian (0 : SymMatrix (Fin 2))).eigenvaluesInc
        (j.cast (Fintype.card_fin 2).symm) = 0 := by
    intro j
    have h0 : (0 : SymMatrix (Fin 2)) = diagSymMatrix (fun _ : Fin 2 ↦ (0 : ℝ)) := by
      ext i j; simp
    change eigValInc j (0 : SymMatrix (Fin 2)) = 0
    rw [h0]
    exact eigValInc_diagSymMatrix monotone_const j
  have hndiff : ¬ DifferentiableAt ℝ (eigValInc k) 0 := by
    intro hdiff
    let j : Fin 2 := ⟨1 - k.1, by omega⟩
    have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
    exact not_differentiableAt_of_multiplicity_ge_two (0 : SymMatrix (Fin 2)) k hdiff j hjk
      (by rw [hzero_eig j, hzero_eig k])
  have hnorm_eq :
      {rankOneSymMatrix v |
          v ∈ Matrix.normEigenspaceInc (SymMatrix.isHermitian (0 : SymMatrix (Fin 2))) k'} =
        {rankOneSymMatrix v | (v : EuclideanSpace ℝ (Fin 2)) (_ : ‖v‖ = 1)} := by
    ext M
    simp only [Set.mem_ofPred_eq, Matrix.mem_normEigenspaceInc_iff,
      Matrix.mem_eigenspaceInc_iff]
    constructor
    · rintro ⟨v, ⟨_, hv1⟩, rfl⟩; exact ⟨v, hv1, rfl⟩
    · rintro ⟨v, hv1, rfl⟩
      refine ⟨v, ⟨?_, hv1⟩, rfl⟩
      have h0 : (SymMatrix.isHermitian (0 : SymMatrix (Fin 2))).eigenvaluesInc k' = 0 := hzero_eig k
      rw [h0, zero_smul]
      ext i
      simp
  have hcl : VariationalAnalysis.clarkeGradSubdiff (eigValInc k) 0 =
      convexHull ℝ {rankOneSymMatrix v | (v : EuclideanSpace ℝ (Fin 2)) (_ : ‖v‖ = 1)} := by
    rw [clarkeGradSubdiff_eigValInc_eq_convexHull k 0, hnorm_eq]
  refine ⟨hndiff, hcl, ?_⟩
  rw [hcl]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : rankOneSymMatrix e₀ ∈
      {rankOneSymMatrix v | (v : EuclideanSpace ℝ (Fin 2)) (_ : ‖v‖ = 1)} :=
    ⟨e₀, by simp [e₀], rfl⟩
  have he₁ : rankOneSymMatrix e₁ ∈
      {rankOneSymMatrix v | (v : EuclideanSpace ℝ (Fin 2)) (_ : ‖v‖ = 1)} :=
    ⟨e₁, by simp [e₁], rfl⟩
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ he₀) (subset_convexHull ℝ _ he₁)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Separated-cluster Clarke generalized gradient exclusion on `SymMatrix (Fin 3)`**: for
`A = diagSymMatrix ![0, 0, 3] : SymMatrix (Fin 3)`, the merged lowest eigenvalue `eigValInc 0 A = 0`
has multiplicity `2` on `span {e₀, e₁}`, and the complementary rank-one outer product
`rankOneSymMatrix (EuclideanSpace.single 2 1)` does not belong to
`clarkeGradSubdiff (eigValInc 0) A`. -/
theorem rankOneSymMatrix_single_two_notMem_clarkeGradSubdiff_diag :
    rankOneSymMatrix (EuclideanSpace.single 2 (1 : ℝ)) ∉
      VariationalAnalysis.clarkeGradSubdiff (eigValInc 0) (diagSymMatrix ![0, 0, 3]) := by
  let d : Fin 3 → ℝ := ![0, 0, 3]
  let A : SymMatrix (Fin 3) := diagSymMatrix d
  let hA : A.val.IsHermitian := SymMatrix.isHermitian A
  have hd_mono : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have heig0 : hA.eigenvaluesInc ⟨0, by simp⟩ = 0 := by
    change eigValInc 0 A = 0
    rw [eigValInc_diagSymMatrix hd_mono 0]
    rfl
  change rankOneSymMatrix (EuclideanSpace.single 2 (1 : ℝ)) ∉
    VariationalAnalysis.clarkeGradSubdiff (eigValInc 0) A
  rw [clarkeGradSubdiff_eigValInc_eq_convexHull 0 A]
  intro hmem
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  let L : SymMatrix (Fin 3) →ₗ[ℝ] ℝ := (innerSL ℝ (rankOneSymMatrix e₂)).toLinearMap
  have hsub : convexHull ℝ
      {rankOneSymMatrix v |
        v ∈ normEigenspaceInc hA ((0 : Fin 3).cast (Fintype.card_fin 3).symm)} ⊆
      {M : SymMatrix (Fin 3) | L M ≤ 0} := by
    refine convexHull_min ?_ ((convex_Iic (0 : ℝ)).linear_preimage L)
    rintro _ ⟨v, hv, rfl⟩
    have hv_eig : A.val.toEuclideanLin v = (0 : ℝ) • v := by
      have h0 := (mem_eigenspaceInc_iff hA ((0 : Fin 3).cast (Fintype.card_fin 3).symm)).mp hv.1
      rwa [show ((0 : Fin 3).cast (Fintype.card_fin 3).symm) = ⟨0, by simp⟩ from rfl,
        heig0] at h0
    have hv2 : v.ofLp 2 = 0 := by
      have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2) hv_eig
      rw [diagSymMatrix_toEuclideanLin_apply, PiLp.smul_apply, smul_eq_mul, zero_mul] at hcoord
      dsimp [d] at hcoord
      linarith
    change ⟪rankOneSymMatrix e₂, rankOneSymMatrix v⟫_ℝ ≤ 0
    rw [inner_rankOneSymMatrix, rankOneSymMatrix_toEuclideanLin_apply, inner_smul_right,
      real_inner_comm]
    have hev : ⟪e₂, v⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      simp [e₂, hv2]
    rw [hev, mul_zero]
  have hle0 : L (rankOneSymMatrix e₂) ≤ 0 := hsub hmem
  change ⟪rankOneSymMatrix e₂, rankOneSymMatrix e₂⟫_ℝ ≤ 0 at hle0
  rw [real_inner_self_eq_norm_sq, norm_rankOneSymMatrix_sq] at hle0
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  rw [he₂_norm, one_pow] at hle0
  linarith

end Witnesses

end Matrix
