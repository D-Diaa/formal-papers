/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneEquation.ErrorBound
public import PaperLib.Optimization.MonotoneOperator.Perturbation

import PaperLib.Analysis.FormalizedPaper.FejerMonotone

/-!
# Asymmetric Projection Methods for Variational Inequalities

Facchinei–Pang asymmetric projection operator and Zhu–Marcotte convergence theory for variational
inequalities `VI(K, T)` on real Hilbert spaces with an asymmetric bounded linear preconditioner
`D : H →L[ℝ] H` whose symmetric part `MonotoneEquation.symmPart D` is a metric operator:

1. **Symmetric / skew-symmetric bridge and strong monotonicity**: reuses `MonotoneEquation.symmPart`
   and `MonotoneEquation.skewPart` (`PaperLib.Optimization.MonotoneEquation.ErrorBound`,
   avoiding collision with `MonotoneOperator.symPart` in `LinearRelation`), proving symmetry of
   `symmPart D`, symmetric specialization, and `lMin`-strong monotonicity of `D`.
2. **Facchinei–Pang asymmetric projection operator and iteration** (Facchinei–Pang 2003,
   Sec. 12.5.1): defines `asymProjStep` as the unique solution of `VI(K, fun w ↦ T y + D (w - y))`,
   proving fixed-point equivalence with `VI(K, T)`, stability, Lipschitz/continuity inheritance,
   symmetric specialization to `metricProj`, and `asymProjIter`.
3. **Weighted cocoercivity and Zhu–Marcotte convergence** (Thm. 12.5.2): defines
   `IsMetricCocoerciveOn`, proves one-step Fejér descent in `metricNorm (symmPart D)` when
   `T - skewPart D` is `β`-cocoercive w.r.t. `(symmPart D)⁻¹` (`1 / 2 < β`), deduces antitonicity
   and increment summability/vanishing, and proves finite-dimensional convergence.
4. **Nontrivial 2D witnesses**: concrete `[[2, 0], [-1, 2]]` on `{x | 1 ≤ x 0}` with `T = id`,
   verifying `IsMetricOperator`, `IsMetricCocoerciveOn`, convergence `(1, (1 / 2) ^ k) → (1, 0)`,
   and failure of the naive quadratic `argmin` projection fixed point.

## Main declarations

- Bridge: `isSymmetric_symmPart`, `symmPart_eq_self_of_isSymmetric`,
  `skewPart_eq_zero_of_isSymmetric`, `isMetricOperator_symmPart_of_isMetricOperator`,
  `isMetricOperator_of_isMetricOperator_symmPart_of_isSymmetric`,
  `isStronglyMonotoneOperatorOn_of_isMetricOperator_symmPart`,
  `isStronglyMonotoneOperatorOn_univ_of_isMetricOperator_symmPart`.
- Asymmetric projection: `existsUnique_asymProjStep`, `asymProjStep`, `asymProjStep_def`,
  `asymProjStep_isVariationalInequalitySol`, `asymProjStep_mem`, `asymProjStep_inner_nonneg`,
  `eq_asymProjStep_iff`, `isFixedPt_asymProjStep_iff_isVariationalInequalitySol`,
  `mul_norm_asymProjStep_sub_le`, `norm_asymProjStep_sub_le`, `lipschitzOnWith_asymProjStep`,
  `continuousWithinAt_asymProjStep`, `continuousOn_asymProjStep`,
  `inner_sub_asymProjStep_nonneg_of_isSymmetric`, `asymProjStep_eq_metricProj_of_isSymmetric`,
  `metricNorm_sub_asymProjStep_eq_metricInfDist_of_isSymmetric`, `asymProjIter`, `asymProjIter_def`,
  `asymProjIter_zero`, `asymProjIter_succ`, `asymProjIter_succ_mem`, `asymProjIter_mem`,
  `asymProjIter_add_one_eq`.
- Convergence: `IsMetricCocoerciveOn`, `isMetricCocoerciveOn_def`, `isMetricCocoerciveOn_iff`,
  `IsMetricCocoerciveOn.mono`, `isMetricCocoerciveOn_id_univ_iff`,
  `inner_toContinuousLinearEquiv_symm_nonneg`, `inner_toContinuousLinearEquiv_symm_le`,
  `metricNorm_asymProjStep_sub_sq_le`, `antitone_metricNorm_asymProjIter_sub`,
  `summable_metricNorm_asymProjIter_succ_sub_sq`, `summable_norm_asymProjIter_succ_sub_sq`,
  `tendsto_norm_asymProjIter_succ_sub_zero`,
  `exists_isVariationalInequalitySol_tendsto_asymProjIter`,
  `exists_isVariationalInequalitySol_tendsto_asymProjIter_of_compact_convex`.
- Witnesses: `asymMat2CLM`, `asymMat2CLM_def`, `asymMat2CLM_apply`, `asymMat2InvCLM`,
  `asymMat2InvCLM_def`, `asymMat2InvCLM_apply`, `not_isSymmetric_asymMat2CLM`,
  `isMetricOperator_symmPart_asymMat2CLM`, `asymHalfspace2`, `asymHalfspace2_nonempty`,
  `asymHalfspace2_isComplete`, `asymHalfspace2_convex`,
  `isMetricCocoerciveOn_asymMat2CLM_id`, `isVariationalInequalitySol_asymHalfspace2_id_iff`,
  `asymProjIter_asymHalfspace2_id_eq`, `tendsto_asymProjIter_asymHalfspace2_id`,
  `not_isMinOn_asymQuadObj_viSol`, `isMinOn_asymQuadObj_naiveFixedPt_and_not_viSol`.
-/

public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.MonotoneOperator

/-! ### Symmetric / Skew-Symmetric Bridge and Strong Monotonicity -/

section SymmSkewBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The symmetric part `MonotoneEquation.symmPart D` of `D : H →L[ℝ] H` is symmetric. -/
theorem isSymmetric_symmPart (D : H →L[ℝ] H) :
    (MonotoneEquation.symmPart D).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪MonotoneEquation.symmPart D x, y⟫_ℝ = ⟪x, MonotoneEquation.symmPart D y⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_right, MonotoneEquation.adjoint_symmPart]

/-- When `D : H →L[ℝ] H` is symmetric, `MonotoneEquation.symmPart D = D`. -/
theorem symmPart_eq_self_of_isSymmetric {D : H →L[ℝ] H} (hD : D.toLinearMap.IsSymmetric) :
    MonotoneEquation.symmPart D = D := by
  rw [MonotoneEquation.symmPart_def, hD.clm_adjoint_eq, ← two_smul ℝ D, smul_smul]; norm_num

/-- When `D : H →L[ℝ] H` is symmetric, `MonotoneEquation.skewPart D = 0`. -/
theorem skewPart_eq_zero_of_isSymmetric {D : H →L[ℝ] H} (hD : D.toLinearMap.IsSymmetric) :
    MonotoneEquation.skewPart D = 0 := by
  rw [MonotoneEquation.skewPart_def, hD.clm_adjoint_eq, sub_self, smul_zero]

/-- If `D` is a metric operator with bounds `(lMin, lMax)`, so is `MonotoneEquation.symmPart D`. -/
theorem isMetricOperator_symmPart_of_isMetricOperator {D : H →L[ℝ] H} {lMin lMax : ℝ}
    (hD : IsMetricOperator D lMin lMax) :
    IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax := by
  rwa [symmPart_eq_self_of_isSymmetric hD.isSymmetric]

/-- If `D` is symmetric and `MonotoneEquation.symmPart D` is a metric operator with bounds
`(lMin, lMax)`, then `D` is a metric operator with bounds `(lMin, lMax)`. -/
theorem isMetricOperator_of_isMetricOperator_symmPart_of_isSymmetric {D : H →L[ℝ] H} {lMin lMax : ℝ}
    (hsymm : D.toLinearMap.IsSymmetric)
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) :
    IsMetricOperator D lMin lMax := by rwa [symmPart_eq_self_of_isSymmetric hsymm] at hD

/-- If `MonotoneEquation.symmPart D` is a metric operator with bounds `(lMin, lMax)`, then `D` is
`lMin`-strongly monotone on every subset `K : Set H`. -/
theorem isStronglyMonotoneOperatorOn_of_isMetricOperator_symmPart (K : Set H) {D : H →L[ℝ] H}
    {lMin lMax : ℝ} (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) :
    GameTheory.IsStronglyMonotoneOperatorOn K lMin D := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  rw [← map_sub, ← MonotoneEquation.inner_symmPart_self, real_inner_comm]
  exact hD.lower_le (x - y)

/-- If `MonotoneEquation.symmPart D` is a metric operator with bounds `(lMin, lMax)`, then `D` is
`lMin`-strongly monotone on `Set.univ`. -/
theorem isStronglyMonotoneOperatorOn_univ_of_isMetricOperator_symmPart {D : H →L[ℝ] H}
    {lMin lMax : ℝ} (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ lMin D :=
  isStronglyMonotoneOperatorOn_of_isMetricOperator_symmPart Set.univ hD

end SymmSkewBridge

/-! ### Facchinei–Pang Asymmetric Projection Operator and Iteration -/

section AsymProjStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unique solvability of `VI(K, fun w ↦ T y + D (w - y))` defining `asymProjStep`. -/
theorem existsUnique_asymProjStep (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H) :
    ∃! z : H, GameTheory.IsVariationalInequalitySol K (fun w ↦ T y + D (w - y)) z := by
  have hsub : ∀ w₁ w₂ : H, (T y + D (w₁ - y)) - (T y + D (w₂ - y)) = D (w₁ - w₂) := fun w₁ w₂ ↦ by
    rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K lMin (fun w ↦ T y + D (w - y)) := by
    rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
    intro w₁ hw₁ w₂ hw₂
    rw [hsub, map_sub]
    exact (GameTheory.isStronglyMonotoneOperatorOn_iff.mp
      (isStronglyMonotoneOperatorOn_of_isMetricOperator_symmPart K hD)) w₁ hw₁ w₂ hw₂
  have hlip : ∀ w₁ ∈ K, ∀ w₂ ∈ K,
      ‖(T y + D (w₁ - y)) - (T y + D (w₂ - y))‖ ≤ max lMin ‖D‖ * ‖w₁ - w₂‖ := fun w₁ _ w₂ _ ↦ by
    rw [hsub]
    exact (D.le_opNorm (w₁ - w₂)).trans
      (mul_le_mul_of_nonneg_right (le_max_right lMin ‖D‖) (norm_nonneg _))
  exact GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hcomp hconv
    hD.pos_lower (le_max_left lMin ‖D‖) hstrong hlip

/-- The Facchinei–Pang asymmetric projection step at `y : H`, returning the unique solution of
`VI(K, fun w ↦ T y + D (w - y))`. -/
noncomputable def asymProjStep (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H) : H :=
  (existsUnique_asymProjStep K hne hcomp hconv D hD T y).choose

/-- Definitional unfolding of `PaperLib.MonotoneOperator.asymProjStep`. -/
theorem asymProjStep_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H) :
    asymProjStep K hne hcomp hconv D hD T y =
      (existsUnique_asymProjStep K hne hcomp hconv D hD T y).choose := by rfl

/-- `asymProjStep K hne hcomp hconv D hD T y` solves `VI(K, fun w ↦ T y + D (w - y))`. -/
theorem asymProjStep_isVariationalInequalitySol (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H) :
    GameTheory.IsVariationalInequalitySol K (fun w ↦ T y + D (w - y))
      (asymProjStep K hne hcomp hconv D hD T y) :=
  (existsUnique_asymProjStep K hne hcomp hconv D hD T y).choose_spec.1

/-- `asymProjStep K hne hcomp hconv D hD T y` belongs to `K`. -/
theorem asymProjStep_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H) :
    asymProjStep K hne hcomp hconv D hD T y ∈ K :=
  (asymProjStep_isVariationalInequalitySol K hne hcomp hconv D hD T y).mem

/-- Variational inequality optimality condition satisfied by `asymProjStep`. -/
theorem asymProjStep_inner_nonneg {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H)
    {w : H} (hw : w ∈ K) :
    0 ≤ ⟪T y + D (asymProjStep K hne hcomp hconv D hD T y - y),
      w - asymProjStep K hne hcomp hconv D hD T y⟫_ℝ :=
  (asymProjStep_isVariationalInequalitySol K hne hcomp hconv D hD T y).inner_nonneg hw

/-- Unique variational inequality characterization of `PaperLib.MonotoneOperator.asymProjStep`. -/
theorem eq_asymProjStep_iff {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) {y z : H} :
    z = asymProjStep K hne hcomp hconv D hD T y ↔
      GameTheory.IsVariationalInequalitySol K (fun w ↦ T y + D (w - y)) z :=
  ⟨fun h ↦ h ▸ asymProjStep_isVariationalInequalitySol K hne hcomp hconv D hD T y,
    fun hz ↦ (existsUnique_asymProjStep K hne hcomp hconv D hD T y).choose_spec.2 z hz⟩

/-- Fixed points of `asymProjStep K hne hcomp hconv D hD T` coincide with solutions of `VI(K, T)`.
-/
theorem isFixedPt_asymProjStep_iff_isVariationalInequalitySol {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) {y : H} :
    Function.IsFixedPt (asymProjStep K hne hcomp hconv D hD T) y ↔
      GameTheory.IsVariationalInequalitySol K T y := by
  change asymProjStep K hne hcomp hconv D hD T y = y ↔ _
  rw [eq_comm, eq_asymProjStep_iff]
  simp only [GameTheory.isVariationalInequalitySol_iff, sub_self, map_zero, add_zero]

/-- Multiplicative perturbation stability:
`lMin * ‖z₁ - z₂‖ ≤ ‖(T y₁ - T y₂) - D (y₁ - y₂)‖`. -/
theorem mul_norm_asymProjStep_sub_le (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y₁ y₂ : H) :
    lMin * ‖asymProjStep K hne hcomp hconv D hD T y₁ - asymProjStep K hne hcomp hconv D hD T y₂‖ ≤
      ‖T y₁ - T y₂ - D (y₁ - y₂)‖ := by
  set z₁ := asymProjStep K hne hcomp hconv D hD T y₁
  set z₂ := asymProjStep K hne hcomp hconv D hD T y₂
  rcases eq_or_ne z₁ z₂ with hEq | hne_z
  · rw [hEq, sub_self, norm_zero, mul_zero]; exact norm_nonneg _
  · have h₁ := asymProjStep_inner_nonneg hne hcomp hconv D hD T y₁
      (asymProjStep_mem K hne hcomp hconv D hD T y₂)
    have h₂ := asymProjStep_inner_nonneg hne hcomp hconv D hD T y₂
      (asymProjStep_mem K hne hcomp hconv D hD T y₁)
    rw [show z₁ - z₂ = -(z₂ - z₁) by abel, inner_neg_right] at h₂
    have hsum : 0 ≤ ⟪T y₁ - T y₂ - D (y₁ - y₂) + D (z₁ - z₂), z₂ - z₁⟫_ℝ := by
      have hid : T y₁ + D (z₁ - y₁) - (T y₂ + D (z₂ - y₂)) =
          T y₁ - T y₂ - D (y₁ - y₂) + D (z₁ - z₂) := by simp only [map_sub]; abel
      rw [← hid, inner_sub_left]; linarith
    have hD_low : lMin * ‖z₁ - z₂‖ ^ 2 ≤ ⟪D (z₁ - z₂), z₁ - z₂⟫_ℝ := by
      have hstr := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp
        (isStronglyMonotoneOperatorOn_of_isMetricOperator_symmPart K hD))
        z₁ (asymProjStep_mem K hne hcomp hconv D hD T y₁)
        z₂ (asymProjStep_mem K hne hcomp hconv D hD T y₂)
      rwa [← map_sub] at hstr
    have hneg_in : ⟪D (z₁ - z₂), z₂ - z₁⟫_ℝ = -⟪D (z₁ - z₂), z₁ - z₂⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [inner_add_left, hneg_in] at hsum
    have hcs : ⟪T y₁ - T y₂ - D (y₁ - y₂), z₂ - z₁⟫_ℝ ≤
        ‖T y₁ - T y₂ - D (y₁ - y₂)‖ * ‖z₁ - z₂‖ := by
      rw [norm_sub_rev z₁ z₂]; exact real_inner_le_norm _ _
    rw [sq, ← mul_assoc] at hD_low
    exact le_of_mul_le_mul_right (by linarith) (norm_sub_pos_iff.mpr hne_z)

/-- Quantitative stability bound: `‖z₁ - z₂‖ ≤ (‖T y₁ - T y₂‖ + ‖D‖ * ‖y₁ - y₂‖) / lMin`. -/
theorem norm_asymProjStep_sub_le (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y₁ y₂ : H) :
    ‖asymProjStep K hne hcomp hconv D hD T y₁ - asymProjStep K hne hcomp hconv D hD T y₂‖ ≤
      (‖T y₁ - T y₂‖ + ‖D‖ * ‖y₁ - y₂‖) / lMin := by
  rw [le_div_iff₀ hD.pos_lower, mul_comm]
  calc lMin * ‖asymProjStep K hne hcomp hconv D hD T y₁ - asymProjStep K hne hcomp hconv D hD T y₂‖
      ≤ ‖T y₁ - T y₂ - D (y₁ - y₂)‖ := mul_norm_asymProjStep_sub_le K hne hcomp hconv D hD T y₁ y₂
    _ ≤ ‖T y₁ - T y₂‖ + ‖D (y₁ - y₂)‖ := norm_sub_le _ _
    _ ≤ ‖T y₁ - T y₂‖ + ‖D‖ * ‖y₁ - y₂‖ := by gcongr; exact D.le_opNorm _

/-- Lipschitz continuity of `asymProjStep` on `S` when `T` is `L`-Lipschitz on `S`. -/
theorem lipschitzOnWith_asymProjStep (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H} {S : Set H}
    {L : ℝ≥0} (hT : LipschitzOnWith L T S) :
    LipschitzOnWith (Real.toNNReal (((L : ℝ) + ‖D‖) / lMin))
      (asymProjStep K hne hcomp hconv D hD T) S := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y₁ hy₁ y₂ hy₂
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _
    (div_nonneg (add_nonneg L.coe_nonneg (norm_nonneg D)) hD.pos_lower.le)]
  have hT_le : ‖T y₁ - T y₂‖ ≤ (L : ℝ) * ‖y₁ - y₂‖ := by
    simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hT) y₁ hy₁ y₂ hy₂
  have hbound := norm_asymProjStep_sub_le K hne hcomp hconv D hD T y₁ y₂
  have hnum : (‖T y₁ - T y₂‖ + ‖D‖ * ‖y₁ - y₂‖) / lMin ≤
      ((L : ℝ) + ‖D‖) / lMin * ‖y₁ - y₂‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [hT_le]) hD.pos_lower.le
  exact hbound.trans hnum

/-- Continuity within `S` at `y₀` of `asymProjStep` whenever `T` is continuous within `S` at `y₀`.
-/
theorem continuousWithinAt_asymProjStep (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H} {S : Set H}
    {y₀ : H} (hT : ContinuousWithinAt T S y₀) :
    ContinuousWithinAt (asymProjStep K hne hcomp hconv D hD T) S y₀ := by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun y ↦ norm_asymProjStep_sub_le K hne hcomp hconv D hD T y y₀) ?_
  have hT_lim := tendsto_iff_norm_sub_tendsto_zero.mp hT.tendsto
  have hy_lim :=
    tendsto_iff_norm_sub_tendsto_zero.mp (continuousWithinAt_id (x := y₀) (s := S)).tendsto
  simpa using (hT_lim.add (hy_lim.const_mul ‖D‖)).div_const lMin

/-- Continuity on `S` (in particular `K`) of `asymProjStep` whenever `T` is continuous on `S`. -/
theorem continuousOn_asymProjStep (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H} {S : Set H}
    (hT : ContinuousOn T S) :
    ContinuousOn (asymProjStep K hne hcomp hconv D hD T) S := fun y₀ hy₀ ↦
  continuousWithinAt_asymProjStep K hne hcomp hconv D hD (hT y₀ hy₀)

/-- Symmetric specialization (variational inequality form): when `D` is symmetric,
`0 ≤ ⟪D (z - (y - symInv (T y))), w - z⟫_ℝ` for all `w ∈ K`. -/
theorem inner_sub_asymProjStep_nonneg_of_isSymmetric {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {D : H →L[ℝ] H}
    (hsymm : D.toLinearMap.IsSymmetric) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H)
    {w : H} (hw : w ∈ K) :
    0 ≤ ⟪D (asymProjStep K hne hcomp hconv D hD T y -
      (y - hD.toContinuousLinearEquiv.symm (T y))),
      w - asymProjStep K hne hcomp hconv D hD T y⟫_ℝ := by
  have heq_sym : MonotoneEquation.symmPart D (hD.toContinuousLinearEquiv.symm (T y)) =
      D (hD.toContinuousLinearEquiv.symm (T y)) :=
    congrArg (fun L : H →L[ℝ] H ↦ L _) (symmPart_eq_self_of_isSymmetric hsymm)
  have heq : D (hD.toContinuousLinearEquiv.symm (T y)) = T y := by
    calc D (hD.toContinuousLinearEquiv.symm (T y))
        = MonotoneEquation.symmPart D (hD.toContinuousLinearEquiv.symm (T y)) := heq_sym.symm
      _ = hD.toContinuousLinearEquiv (hD.toContinuousLinearEquiv.symm (T y)) :=
          (hD.toContinuousLinearEquiv_apply _).symm
      _ = T y := hD.toContinuousLinearEquiv.apply_symm_apply (T y)
  have hsub : asymProjStep K hne hcomp hconv D hD T y -
      (y - hD.toContinuousLinearEquiv.symm (T y)) =
      (asymProjStep K hne hcomp hconv D hD T y - y) +
        hD.toContinuousLinearEquiv.symm (T y) := by abel
  rw [hsub, map_add, heq, add_comm]
  exact asymProjStep_inner_nonneg hne hcomp hconv D hD T y hw

/-- Symmetric specialization (metric projection identity): when `D` is symmetric,
`asymProjStep` agrees with `metricProj D K (y - hD.toContinuousLinearEquiv.symm (T y))`. -/
theorem asymProjStep_eq_metricProj_of_isSymmetric {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {D : H →L[ℝ] H}
    (hsymm : D.toLinearMap.IsSymmetric) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H) :
    asymProjStep K hne hcomp hconv D hD T y =
      metricProj D K (y - hD.toContinuousLinearEquiv.symm (T y)) := by
  have hDm := isMetricOperator_of_isMetricOperator_symmPart_of_isSymmetric hsymm hD
  set u := y - hD.toContinuousLinearEquiv.symm (T y)
  set p := metricProj D K u
  have hp_spec := metricProj_spec hDm hne hcomp.isClosed hconv u
  set z := asymProjStep K hne hcomp hconv D hD T y
  have h₁ := inner_sub_asymProjStep_nonneg_of_isSymmetric hne hcomp hconv hsymm hD T y hp_spec.1
  have h₂ := hp_spec.2 z (asymProjStep_mem K hne hcomp hconv D hD T y)
  rw [show p - z = -(z - p) by abel, inner_neg_right] at h₁
  have hsub : D (z - u) + D (u - p) = D (z - p) := by rw [← map_add]; congr 1; abel
  have hle : ⟪D (z - p), z - p⟫_ℝ ≤ 0 := by rw [← hsub, inner_add_left]; linarith
  have hnorm : metricNorm D (z - p) = 0 := by
    rw [metricNorm_def, Real.sqrt_eq_zero (hDm.inner_nonneg _), real_inner_comm]
    exact le_antisymm hle (by rw [real_inner_comm]; exact hDm.inner_nonneg _)
  exact sub_eq_zero.mp ((metricNorm_eq_zero_iff hDm).mp hnorm)

/-- Symmetric specialization (`metricNorm` minimization): when `D` is symmetric,
`asymProjStep` attains `metricInfDist D (y - symInv (T y)) K`. -/
theorem metricNorm_sub_asymProjStep_eq_metricInfDist_of_isSymmetric {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {D : H →L[ℝ] H}
    (hsymm : D.toLinearMap.IsSymmetric) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y : H) :
    metricNorm D ((y - hD.toContinuousLinearEquiv.symm (T y)) -
        asymProjStep K hne hcomp hconv D hD T y) =
      metricInfDist D (y - hD.toContinuousLinearEquiv.symm (T y)) K := by
  rw [asymProjStep_eq_metricProj_of_isSymmetric hne hcomp hconv hsymm hD T y]
  exact metricNorm_sub_metricProj_eq_metricInfDist
    (isMetricOperator_of_isMetricOperator_symmPart_of_isSymmetric hsymm hD)
    hne hcomp.isClosed hconv _

/-- Recursive sequence `y_{k+1} = asymProjStep K hne hcomp hconv D hD T y_k`. -/
noncomputable def asymProjIter (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax)
    (T : H → H) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => asymProjStep K hne hcomp hconv D hD T (asymProjIter K hne hcomp hconv D hD T y₀ k)

/-- Stepwise definitional unfolding of `PaperLib.MonotoneOperator.asymProjIter`. -/
theorem asymProjIter_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y₀ : H) :
    ∀ k : ℕ, asymProjIter K hne hcomp hconv D hD T y₀ k = match k with
      | 0 => y₀
      | m + 1 => asymProjStep K hne hcomp hconv D hD T (asymProjIter K hne hcomp hconv D hD T y₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `PaperLib.MonotoneOperator.asymProjIter` at index `0`. -/
@[simp, grind =] theorem asymProjIter_zero (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y₀ : H) :
    asymProjIter K hne hcomp hconv D hD T y₀ 0 = y₀ := by rfl

/-- Recursive step of `PaperLib.MonotoneOperator.asymProjIter` at index `k + 1`. -/
@[simp, grind =] theorem asymProjIter_succ (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y₀ : H) (k : ℕ) :
    asymProjIter K hne hcomp hconv D hD T y₀ (k + 1) =
      asymProjStep K hne hcomp hconv D hD T (asymProjIter K hne hcomp hconv D hD T y₀ k) := by rfl

/-- Every positive-index iterate `asymProjIter ... y₀ (k + 1)` belongs to `K`. -/
theorem asymProjIter_succ_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y₀ : H) (k : ℕ) :
    asymProjIter K hne hcomp hconv D hD T y₀ (k + 1) ∈ K :=
  asymProjStep_mem K hne hcomp hconv D hD T _

/-- When `y₀ ∈ K`, every iterate `asymProjIter ... y₀ k` belongs to `K`. -/
theorem asymProjIter_mem {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) {y₀ : H}
    (hy₀ : y₀ ∈ K) : ∀ k : ℕ, asymProjIter K hne hcomp hconv D hD T y₀ k ∈ K
  | 0 => hy₀
  | k + 1 => asymProjIter_succ_mem K hne hcomp hconv D hD T y₀ k

/-- Index-shift identity for `PaperLib.MonotoneOperator.asymProjIter`. -/
theorem asymProjIter_add_one_eq (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) (T : H → H) (y₀ : H) :
    ∀ k : ℕ, asymProjIter K hne hcomp hconv D hD T y₀ (k + 1) =
      asymProjIter K hne hcomp hconv D hD T (asymProjStep K hne hcomp hconv D hD T y₀) k
  | 0 => rfl
  | k + 1 => by
    nth_rw 1 [asymProjIter_succ]
    rw [asymProjIter_add_one_eq K hne hcomp hconv D hD T y₀ k, asymProjIter_succ]

end AsymProjStep

/-! ### Weighted Cocoercivity and Zhu–Marcotte / Facchinei–Pang Convergence -/

section MetricCocoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `G : H → H` is `β`-cocoercive on `K` with respect to `M : H →L[ℝ] H` if
`β * ⟪G x - G y, M (G x - G y)⟫_ℝ ≤ ⟪G x - G y, x - y⟫_ℝ` for all `x, y ∈ K`. -/
def IsMetricCocoerciveOn (K : Set H) (M : H →L[ℝ] H) (β : ℝ) (G : H → H) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, β * ⟪G x - G y, M (G x - G y)⟫_ℝ ≤ ⟪G x - G y, x - y⟫_ℝ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsMetricCocoerciveOn`. -/
theorem isMetricCocoerciveOn_def (K : Set H) (M : H →L[ℝ] H) (β : ℝ) (G : H → H) :
    IsMetricCocoerciveOn K M β G =
      (∀ x ∈ K, ∀ y ∈ K, β * ⟪G x - G y, M (G x - G y)⟫_ℝ ≤ ⟪G x - G y, x - y⟫_ℝ) := by rfl

/-- Logical equivalence unfolding `PaperLib.MonotoneOperator.IsMetricCocoerciveOn`. -/
theorem isMetricCocoerciveOn_iff {K : Set H} {M : H →L[ℝ] H} {β : ℝ} {G : H → H} :
    IsMetricCocoerciveOn K M β G ↔
      ∀ x ∈ K, ∀ y ∈ K, β * ⟪G x - G y, M (G x - G y)⟫_ℝ ≤ ⟪G x - G y, x - y⟫_ℝ := Iff.rfl

/-- Subset restriction preserves `PaperLib.MonotoneOperator.IsMetricCocoerciveOn`. -/
theorem IsMetricCocoerciveOn.mono {K₁ K₂ : Set H} {M : H →L[ℝ] H} {β : ℝ} {G : H → H}
    (hsub : K₁ ⊆ K₂) (hG : IsMetricCocoerciveOn K₂ M β G) : IsMetricCocoerciveOn K₁ M β G :=
  fun x hx y hy ↦ hG x (hsub hx) y (hsub hy)

/-- With `M = ContinuousLinearMap.id ℝ H` on `Set.univ`, `IsMetricCocoerciveOn` equals
`IsCocoercive`. -/
theorem isMetricCocoerciveOn_id_univ_iff {β : ℝ} {G : H → H} :
    IsMetricCocoerciveOn Set.univ (ContinuousLinearMap.id ℝ H) β G ↔ IsCocoercive β G := by
  simp only [isMetricCocoerciveOn_iff, Set.mem_univ, forall_true_left,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, isCocoercive_iff]

end MetricCocoercive

section DescentAndSummability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Positive semidefiniteness of the inverse of a metric operator. -/
theorem inner_toContinuousLinearEquiv_symm_nonneg {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (w : H) :
    0 ≤ ⟪w, hM.toContinuousLinearEquiv.symm w⟫_ℝ := by
  set u := hM.toContinuousLinearEquiv.symm w
  have hMu : M u = w := by
    rw [← hM.toContinuousLinearEquiv_apply]; exact hM.toContinuousLinearEquiv.apply_symm_apply w
  rw [← hMu, real_inner_comm]; exact hM.inner_nonneg u

/-- Quadratic upper bound for the inverse of a metric operator:
`⟪w, hM.toContinuousLinearEquiv.symm w⟫_ℝ ≤ (1 / lMin) * ‖w‖ ^ 2`. -/
theorem inner_toContinuousLinearEquiv_symm_le {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (w : H) :
    ⟪w, hM.toContinuousLinearEquiv.symm w⟫_ℝ ≤ (1 / lMin) * ‖w‖ ^ 2 := by
  set u := hM.toContinuousLinearEquiv.symm w
  have hMu : M u = w := by
    rw [← hM.toContinuousLinearEquiv_apply]; exact hM.toContinuousLinearEquiv.apply_symm_apply w
  have hlow : lMin * ‖u‖ ^ 2 ≤ ⟪u, w⟫_ℝ := by rw [← hMu]; exact hM.lower_le u
  have hu_le : ‖u‖ ≤ ‖w‖ / lMin := by
    rcases eq_or_ne u 0 with h0 | hne
    · rw [h0, norm_zero]; exact div_nonneg (norm_nonneg w) hM.pos_lower.le
    · have hcs : lMin * ‖u‖ * ‖u‖ ≤ ‖w‖ * ‖u‖ := by
        calc lMin * ‖u‖ * ‖u‖ = lMin * ‖u‖ ^ 2 := by ring
          _ ≤ ⟪u, w⟫_ℝ := hlow
          _ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
          _ = ‖w‖ * ‖u‖ := mul_comm _ _
      rw [le_div_iff₀ hM.pos_lower, mul_comm]
      exact le_of_mul_le_mul_right hcs (norm_pos_iff.mpr hne)
  calc ⟪w, u⟫_ℝ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
    _ ≤ ‖w‖ * (‖w‖ / lMin) := mul_le_mul_of_nonneg_left hu_le (norm_nonneg w)
    _ = (1 / lMin) * ‖w‖ ^ 2 := by ring

/-- **One-step Fejér descent inequality** (Zhu–Marcotte / Facchinei–Pang Theorem 12.5.2). -/
theorem metricNorm_asymProjStep_sub_sq_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H} {β : ℝ}
    (hβ : 1 / 2 < β)
    (hG : IsMetricCocoerciveOn K hD.toContinuousLinearEquiv.symm.toContinuousLinearMap β
      (fun x ↦ T x - MonotoneEquation.skewPart D x))
    {z y : H} (hz : GameTheory.IsVariationalInequalitySol K T z) (hy : y ∈ K) :
    metricNorm (MonotoneEquation.symmPart D)
        (asymProjStep K hne hcomp hconv D hD T y - z) ^ 2 ≤
      metricNorm (MonotoneEquation.symmPart D) (y - z) ^ 2 -
        (1 - 1 / (2 * β)) *
          metricNorm (MonotoneEquation.symmPart D)
            (asymProjStep K hne hcomp hconv D hD T y - y) ^ 2 := by
  set Dsym := MonotoneEquation.symmPart D; set Dskew := MonotoneEquation.skewPart D
  set symInv : H →L[ℝ] H := hD.toContinuousLinearEquiv.symm.toContinuousLinearMap
  set yNext := asymProjStep K hne hcomp hconv D hD T y
  have h₁ := asymProjStep_inner_nonneg hne hcomp hconv D hD T y hz.mem
  have h₂ := hz.inner_nonneg (asymProjStep_mem K hne hcomp hconv D hD T y)
  rw [show yNext - z = -(z - yNext) by abel, inner_neg_right] at h₂
  have hadd : 0 ≤ ⟪T y - T z + D (yNext - y), z - yNext⟫_ℝ := by
    rw [show T y - T z + D (yNext - y) = (T y + D (yNext - y)) - T z by abel, inner_sub_left]
    linarith
  have hdecomp : T y - T z + D (yNext - y) =
      ((T y - Dskew y) - (T z - Dskew z)) + Dskew (yNext - z) + Dsym (yNext - y) := by
    have hD_eq : D (yNext - y) = Dsym (yNext - y) + Dskew (yNext - y) :=
      (congrArg (fun L : H →L[ℝ] H ↦ L (yNext - y))
        (MonotoneEquation.symmPart_add_skewPart D)).symm
    rw [hD_eq, map_sub Dskew yNext z, map_sub Dskew yNext y]; abel
  have hskew0 : ⟪Dskew (yNext - z), z - yNext⟫_ℝ = 0 := by
    rw [show Dskew (yNext - z) = -Dskew (z - yNext) by rw [← map_neg]; congr 1; abel,
      inner_neg_left, MonotoneEquation.inner_skewPart_self, neg_zero]
  rw [hdecomp, inner_add_left, inner_add_left, hskew0, add_zero] at hadd
  have hcross : ⟪Dsym (yNext - y), yNext - z⟫_ℝ ≤
      -⟪(T y - Dskew y) - (T z - Dskew z), y - z⟫_ℝ +
        ⟪(T y - Dskew y) - (T z - Dskew z), y - yNext⟫_ℝ := by
    have hrew1 : ⟪(T y - Dskew y) - (T z - Dskew z), z - yNext⟫_ℝ =
        -⟪(T y - Dskew y) - (T z - Dskew z), y - z⟫_ℝ +
          ⟪(T y - Dskew y) - (T z - Dskew z), y - yNext⟫_ℝ := by
      rw [show z - yNext = -(y - z) + (y - yNext) by abel, inner_add_right, inner_neg_right]
    have hrew2 : ⟪Dsym (yNext - y), z - yNext⟫_ℝ = -⟪Dsym (yNext - y), yNext - z⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  set w := (T y - Dskew y) - (T z - Dskew z); set u := symInv w
  have hDu : Dsym u = w := by
    change Dsym (hD.toContinuousLinearEquiv.symm w) = w
    rw [← hD.toContinuousLinearEquiv_apply]; exact hD.toContinuousLinearEquiv.apply_symm_apply w
  have hcoco : β * metricNorm Dsym u ^ 2 ≤ ⟪w, y - z⟫_ℝ := by
    have hc := (isMetricCocoerciveOn_iff.mp hG) y hy z hz.mem
    have hu_eq : ⟪w, symInv w⟫_ℝ = metricNorm Dsym u ^ 2 := by
      calc ⟪w, symInv w⟫_ℝ = ⟪Dsym u, u⟫_ℝ := by rw [hDu]
        _ = ⟪u, Dsym u⟫_ℝ := real_inner_comm _ _
        _ = metricNorm Dsym u ^ 2 := (metricNorm_sq hD u).symm
    change β * ⟪w, symInv w⟫_ℝ ≤ ⟪w, y - z⟫_ℝ at hc; rwa [hu_eq] at hc
  have hcs_w : ⟪w, y - yNext⟫_ℝ ≤ metricNorm Dsym u * metricNorm Dsym (y - yNext) := by
    rw [← hDu, hD.inner_symm u (y - yNext)]
    exact (le_abs_self _).trans (abs_inner_metric_le hD u (y - yNext))
  have hβ_pos : 0 < β := by linarith
  have hyoung : metricNorm Dsym u * metricNorm Dsym (y - yNext) - β * metricNorm Dsym u ^ 2 ≤
      metricNorm Dsym (y - yNext) ^ 2 / (4 * β) := by
    have hsq : 0 ≤ (2 * β * metricNorm Dsym u - metricNorm Dsym (y - yNext)) ^ 2 := sq_nonneg _
    rw [div_eq_mul_inv, ← mul_le_mul_iff_right₀ (by linarith : 0 < 4 * β)]
    have h4 : 4 * β * (metricNorm Dsym (y - yNext) ^ 2 * (4 * β)⁻¹) =
        metricNorm Dsym (y - yNext) ^ 2 := by field_simp [hβ_pos.ne']
    rw [h4]; nlinarith
  have hinner_le : ⟪Dsym (yNext - y), yNext - z⟫_ℝ ≤ metricNorm Dsym (yNext - y) ^ 2 / (4 * β) := by
    rw [show metricNorm Dsym (yNext - y) = metricNorm Dsym (y - yNext) by
      rw [← neg_sub y yNext, metricNorm_neg]]
    linarith
  have hpol : metricNorm Dsym (y - z) ^ 2 = metricNorm Dsym (yNext - y) ^ 2 -
      2 * ⟪Dsym (yNext - y), yNext - z⟫_ℝ + metricNorm Dsym (yNext - z) ^ 2 := by
    rw [show y - z = (y - yNext) + (yNext - z) by abel, metricNorm_add_sq hD,
      show y - yNext = -(yNext - y) by abel, metricNorm_neg, inner_neg_left, hD.inner_symm]; ring
  have htwo : 2 * (metricNorm Dsym (yNext - y) ^ 2 / (4 * β)) =
      (1 / (2 * β)) * metricNorm Dsym (yNext - y) ^ 2 := by field_simp [hβ_pos.ne']; ring
  linarith

/-- Antitonicity of `k ↦ metricNorm (MonotoneEquation.symmPart D) (asymProjIter ... y₀ k - z)`
for `y₀ ∈ K`. -/
theorem antitone_metricNorm_asymProjIter_sub {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H} {β : ℝ}
    (hβ : 1 / 2 < β)
    (hG : IsMetricCocoerciveOn K hD.toContinuousLinearEquiv.symm.toContinuousLinearMap β
      (fun x ↦ T x - MonotoneEquation.skewPart D x))
    {z y₀ : H} (hz : GameTheory.IsVariationalInequalitySol K T z) (hy₀ : y₀ ∈ K) :
    Antitone (fun k ↦ metricNorm (MonotoneEquation.symmPart D)
      (asymProjIter K hne hcomp hconv D hD T y₀ k - z)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hc_nn : 0 ≤ 1 - 1 / (2 * β) := by
    have hinv : 1 / (2 * β) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have hstep := metricNorm_asymProjStep_sub_sq_le hne hcomp hconv D hD hβ hG hz
    (asymProjIter_mem hne hcomp hconv D hD T hy₀ k)
  rw [asymProjIter_succ]
  nlinarith [sq_nonneg (metricNorm (MonotoneEquation.symmPart D)
    (asymProjStep K hne hcomp hconv D hD T (asymProjIter K hne hcomp hconv D hD T y₀ k) -
      asymProjIter K hne hcomp hconv D hD T y₀ k)),
    metricNorm_nonneg (MonotoneEquation.symmPart D)
      (asymProjStep K hne hcomp hconv D hD T (asymProjIter K hne hcomp hconv D hD T y₀ k) - z),
    metricNorm_nonneg (MonotoneEquation.symmPart D)
      (asymProjIter K hne hcomp hconv D hD T y₀ k - z)]

/-- Summability of squared `symmPart D`-norm step increments for `y₀ ∈ K`. -/
theorem summable_metricNorm_asymProjIter_succ_sub_sq {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H} {β : ℝ}
    (hβ : 1 / 2 < β)
    (hG : IsMetricCocoerciveOn K hD.toContinuousLinearEquiv.symm.toContinuousLinearMap β
      (fun x ↦ T x - MonotoneEquation.skewPart D x))
    {z y₀ : H} (hz : GameTheory.IsVariationalInequalitySol K T z) (hy₀ : y₀ ∈ K) :
    Summable (fun k ↦ metricNorm (MonotoneEquation.symmPart D)
      (asymProjIter K hne hcomp hconv D hD T y₀ (k + 1) -
        asymProjIter K hne hcomp hconv D hD T y₀ k) ^ 2) := by
  set c : ℝ := 1 - 1 / (2 * β)
  have hc_pos : 0 < c := by
    have hinv : 1 / (2 * β) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have hqf := quasi_fejer_additive
    (u := fun k ↦ metricNorm (MonotoneEquation.symmPart D)
      (asymProjIter K hne hcomp hconv D hD T y₀ k - z) ^ 2)
    (b := fun k ↦ c * metricNorm (MonotoneEquation.symmPart D)
      (asymProjIter K hne hcomp hconv D hD T y₀ (k + 1) -
        asymProjIter K hne hcomp hconv D hD T y₀ k) ^ 2)
    (ε := fun _ ↦ 0) (fun _ ↦ sq_nonneg _) (fun _ ↦ mul_nonneg hc_pos.le (sq_nonneg _))
    (fun _ ↦ le_rfl) (fun k ↦ by
      simpa [c, asymProjIter_succ, add_zero] using metricNorm_asymProjStep_sub_sq_le
        hne hcomp hconv D hD hβ hG hz (asymProjIter_mem hne hcomp hconv D hD T hy₀ k))
    summable_zero
  refine (hqf.1.mul_left c⁻¹).congr fun k ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]

/-- Summability of squared Euclidean step increments `‖y_{k+1} - y_k‖ ^ 2` for `y₀ ∈ K`. -/
theorem summable_norm_asymProjIter_succ_sub_sq {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H} {β : ℝ}
    (hβ : 1 / 2 < β)
    (hG : IsMetricCocoerciveOn K hD.toContinuousLinearEquiv.symm.toContinuousLinearMap β
      (fun x ↦ T x - MonotoneEquation.skewPart D x))
    {z y₀ : H} (hz : GameTheory.IsVariationalInequalitySol K T z) (hy₀ : y₀ ∈ K) :
    Summable (fun k ↦ ‖asymProjIter K hne hcomp hconv D hD T y₀ (k + 1) -
      asymProjIter K hne hcomp hconv D hD T y₀ k‖ ^ 2) := by
  have hsum := summable_metricNorm_asymProjIter_succ_sub_sq hne hcomp hconv D hD hβ hG hz hy₀
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum.mul_left lMin⁻¹)
  have hlow := hD.lower_le
    (asymProjIter K hne hcomp hconv D hD T y₀ (k + 1) - asymProjIter K hne hcomp hconv D hD T y₀ k)
  rw [← metricNorm_sq hD] at hlow
  have hmul := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hD.pos_lower.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hD.pos_lower.ne', one_mul] at hmul

/-- Asymptotic regularity: `‖y_{k+1} - y_k‖ → 0` for any initial point `y₀ ∈ K`. -/
theorem tendsto_norm_asymProjIter_succ_sub_zero {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H} {β : ℝ}
    (hβ : 1 / 2 < β)
    (hG : IsMetricCocoerciveOn K hD.toContinuousLinearEquiv.symm.toContinuousLinearMap β
      (fun x ↦ T x - MonotoneEquation.skewPart D x))
    {z y₀ : H} (hz : GameTheory.IsVariationalInequalitySol K T z) (hy₀ : y₀ ∈ K) :
    Tendsto (fun k ↦ ‖asymProjIter K hne hcomp hconv D hD T y₀ (k + 1) -
      asymProjIter K hne hcomp hconv D hD T y₀ k‖) atTop (𝓝 0) := by
  have hsq := (summable_norm_asymProjIter_succ_sub_sq hne hcomp hconv D hD hβ hG hz
    hy₀).tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end DescentAndSummability

section FiniteDimConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Zhu–Marcotte / Facchinei–Pang convergence theorem** (Theorem 12.5.2) on complete convex
sets in finite dimensions with nonempty `GameTheory.viSolSet K T`. -/
theorem exists_isVariationalInequalitySol_tendsto_asymProjIter {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (D : H →L[ℝ] H) {lMin lMax : ℝ}
    (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H}
    (hT : ContinuousOn T K) (hne_sol : (GameTheory.viSolSet K T).Nonempty) {β : ℝ}
    (hβ : 1 / 2 < β)
    (hG : IsMetricCocoerciveOn K hD.toContinuousLinearEquiv.symm.toContinuousLinearMap β
      (fun x ↦ T x - MonotoneEquation.skewPart D x))
    (y₀ : H) :
    ∃ xStar : H, GameTheory.IsVariationalInequalitySol K T xStar ∧
      Tendsto (asymProjIter K hne hcomp hconv D hD T y₀) atTop (𝓝 xStar) := by
  obtain ⟨z, hz_mem⟩ := hne_sol
  have hz : GameTheory.IsVariationalInequalitySol K T z := (GameTheory.mem_viSolSet_iff).mp hz_mem
  set y₁ := asymProjStep K hne hcomp hconv D hD T y₀
  have hy₁ : y₁ ∈ K := asymProjStep_mem K hne hcomp hconv D hD T y₀
  set y : ℕ → H := asymProjIter K hne hcomp hconv D hD T y₁
  have hy_mem : ∀ k, y k ∈ K := asymProjIter_mem hne hcomp hconv D hD T hy₁
  have hanti := antitone_metricNorm_asymProjIter_sub hne hcomp hconv D hD hβ hG hz hy₁
  have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hD.pos_lower
  set R : ℝ := metricNorm (MonotoneEquation.symmPart D) (y₁ - z) / Real.sqrt lMin + ‖z‖
  have hball : ∀ k, y k ∈ K ∩ Metric.closedBall (0 : H) R := fun k ↦ by
    refine ⟨hy_mem k, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sub : ‖y k - z‖ ≤
        metricNorm (MonotoneEquation.symmPart D) (y₁ - z) / Real.sqrt lMin := by
      rw [le_div_iff₀' hsp]
      calc Real.sqrt lMin * ‖y k - z‖
          ≤ metricNorm (MonotoneEquation.symmPart D) (y k - z) :=
            sqrt_lower_mul_norm_le_metricNorm hD (y k - z)
        _ ≤ metricNorm (MonotoneEquation.symmPart D) (y 0 - z) := hanti (Nat.zero_le k)
        _ = metricNorm (MonotoneEquation.symmPart D) (y₁ - z) := by
            dsimp only [y]; rw [asymProjIter_zero]
    calc ‖y k‖ = ‖(y k - z) + z‖ := by abel_nf
      _ ≤ ‖y k - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith
  obtain ⟨xStar, ⟨hxStar_mem, -⟩, φ, hφ_mono, hφ_lim⟩ :=
    ((isCompact_closedBall (0 : H) R).inter_left hcomp.isClosed).tendsto_subseq hball
  have hdiff_zero : Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_norm_asymProjIter_succ_sub_zero hne hcomp hconv D hD hβ hG hz hy₁)
  have hφ_succ_lim : Tendsto (fun k ↦ y (φ k + 1)) atTop (𝓝 xStar) := by
    have h := hφ_lim.add (hdiff_zero.comp hφ_mono.tendsto_atTop)
    rw [add_zero] at h
    exact h.congr fun k ↦ by change y (φ k) + (y (φ k + 1) - y (φ k)) = y (φ k + 1); abel
  have hφ_step_lim : Tendsto (fun k ↦ asymProjStep K hne hcomp hconv D hD T (y (φ k))) atTop
      (𝓝 (asymProjStep K hne hcomp hconv D hD T xStar)) :=
    (continuousOn_asymProjStep K hne hcomp hconv D hD hT xStar hxStar_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun k ↦ hy_mem (φ k)⟩)
  have hxStar_vi : GameTheory.IsVariationalInequalitySol K T xStar :=
    (isFixedPt_asymProjStep_iff_isVariationalInequalitySol hne hcomp hconv D hD T).mp
      (tendsto_nhds_unique hφ_step_lim hφ_succ_lim)
  have hm_lim := tendsto_atTop_ciInf
    (antitone_metricNorm_asymProjIter_sub hne hcomp hconv D hD hβ hG hxStar_vi hy₁)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact metricNorm_nonneg _ _⟩
  have hm_sub_zero : Tendsto (fun k ↦ metricNorm (MonotoneEquation.symmPart D)
      (y (φ k) - xStar)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_metricNorm (MonotoneEquation.symmPart D)).tendsto 0).comp
        (by simpa using hφ_lim.sub_const xStar)
  rw [tendsto_nhds_unique (hm_lim.comp hφ_mono.tendsto_atTop) hm_sub_zero] at hm_lim
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hm_lim.div_const (Real.sqrt lMin))
    exact (le_div_iff₀' hsp).mpr (sqrt_lower_mul_norm_le_metricNorm hD (y k - xStar))
  refine ⟨xStar, hxStar_vi, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hy_lim.congr fun k ↦ (asymProjIter_add_one_eq K hne hcomp hconv D hD T y₀ k).symm

/-- Compact-convex specialization of the Zhu–Marcotte / Facchinei–Pang convergence theorem via
`GameTheory.exists_isVariationalInequalitySol_of_compact_convex`. -/
theorem exists_isVariationalInequalitySol_tendsto_asymProjIter_of_compact_convex {K : Set H}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K) (D : H →L[ℝ] H)
    {lMin lMax : ℝ} (hD : IsMetricOperator (MonotoneEquation.symmPart D) lMin lMax) {T : H → H}
    (hT : ContinuousOn T K) {β : ℝ} (hβ : 1 / 2 < β)
    (hG : IsMetricCocoerciveOn K hD.toContinuousLinearEquiv.symm.toContinuousLinearMap β
      (fun x ↦ T x - MonotoneEquation.skewPart D x)) (y₀ : H) :
    ∃ xStar : H, GameTheory.IsVariationalInequalitySol K T xStar ∧
      Tendsto (asymProjIter K hne hcomp.isComplete hconv D hD T y₀) atTop (𝓝 xStar) := by
  obtain ⟨z, hz⟩ :=
    GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv hT
  exact exists_isVariationalInequalitySol_tendsto_asymProjIter hne hcomp.isComplete hconv D hD hT
    ⟨z, (GameTheory.mem_viSolSet_iff).mpr hz⟩ hβ hG y₀

end FiniteDimConvergence

/-! ### Nontrivial Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete asymmetric preconditioner `[[2, 0], [-1, 2]]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def asymMat2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0, -x 0 + 2 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional unfolding of `PaperLib.MonotoneOperator.asymMat2CLM`. -/
theorem asymMat2CLM_def :
    asymMat2CLM = LinearMap.toContinuousLinearMap
      { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * x 0, -x 0 + 2 * x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } := by rfl

/-- Pointwise evaluation formula for `PaperLib.MonotoneOperator.asymMat2CLM`. -/
@[simp, grind =] theorem asymMat2CLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    asymMat2CLM x = WithLp.toLp 2 ![2 * x 0, -x 0 + 2 * x 1] := by rfl

/-- Explicit continuous linear inverse `[[1 / 2, 0], [1 / 4, 1 / 2]]` of `asymMat2CLM`. -/
noncomputable def asymMat2InvCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0, (1 / 4 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional unfolding of `PaperLib.MonotoneOperator.asymMat2InvCLM`. -/
theorem asymMat2InvCLM_def :
    asymMat2InvCLM = LinearMap.toContinuousLinearMap
      { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0, (1 / 4 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } := by rfl

/-- Pointwise evaluation formula for `PaperLib.MonotoneOperator.asymMat2InvCLM`. -/
@[simp, grind =] theorem asymMat2InvCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    asymMat2InvCLM x =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0, (1 / 4 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1] := by rfl

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue]; ring

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma asymMat2CLM_adjoint_apply (x : EuclideanSpace ℝ (Fin 2)) :
    asymMat2CLM.adjoint x = WithLp.toLp 2 ![2 * x 0 - x 1, 2 * x 1] := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_fin2, inner_fin2]
  simp [asymMat2CLM_apply]; ring

/-- `PaperLib.MonotoneOperator.asymMat2CLM` is genuinely asymmetric. -/
theorem not_isSymmetric_asymMat2CLM : ¬ asymMat2CLM.toLinearMap.IsSymmetric := by
  intro h
  have heq := h (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  change ⟪asymMat2CLM (EuclideanSpace.single 0 1), EuclideanSpace.single 1 1⟫_ℝ =
    ⟪EuclideanSpace.single 0 1, asymMat2CLM (EuclideanSpace.single 1 1)⟫_ℝ at heq
  simp [inner_fin2, asymMat2CLM_apply] at heq

/-- The symmetric part of `PaperLib.MonotoneOperator.asymMat2CLM` is a metric operator with bounds
`(3 / 2, 5 / 2)`. -/
theorem isMetricOperator_symmPart_asymMat2CLM :
    IsMetricOperator (MonotoneEquation.symmPart asymMat2CLM) (3 / 2) (5 / 2) := by
  refine ⟨isSymmetric_symmPart asymMat2CLM, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    (rw [real_inner_comm, MonotoneEquation.inner_symmPart_self, real_inner_comm, inner_fin2,
      norm_sq_fin2]; simp [asymMat2CLM_apply])
  · nlinarith [sq_nonneg (x 0 - x 1)]
  · nlinarith [sq_nonneg (x 0 + x 1)]

/-- Nonempty closed convex half-plane `{x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0}`. -/
def asymHalfspace2 : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x 0}

/-- Nonemptiness of `PaperLib.MonotoneOperator.asymHalfspace2`. -/
theorem asymHalfspace2_nonempty : asymHalfspace2.Nonempty :=
  ⟨EuclideanSpace.single 0 1, by simp [asymHalfspace2]⟩

/-- Completeness of `PaperLib.MonotoneOperator.asymHalfspace2`. -/
theorem asymHalfspace2_isComplete : IsComplete asymHalfspace2 :=
  (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).isComplete

/-- Convexity of `PaperLib.MonotoneOperator.asymHalfspace2`. -/
theorem asymHalfspace2_convex : Convex ℝ asymHalfspace2 := by
  intro x hx y hy a b ha hb _
  change 1 ≤ (a • x + b • y) 0; change 1 ≤ x 0 at hx; change 1 ≤ y 0 at hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith

/-- Verification of `IsMetricCocoerciveOn` (with `β = 1 > 1 / 2`) for
`fun x ↦ id x - MonotoneEquation.skewPart asymMat2CLM x`. -/
theorem isMetricCocoerciveOn_asymMat2CLM_id :
    IsMetricCocoerciveOn asymHalfspace2
      isMetricOperator_symmPart_asymMat2CLM.toContinuousLinearEquiv.symm.toContinuousLinearMap 1
      (fun x ↦ id x - MonotoneEquation.skewPart asymMat2CLM x) := by
  rw [isMetricCocoerciveOn_iff]
  intro x _ y _
  set Dskew := MonotoneEquation.skewPart asymMat2CLM
  set w := (id x - Dskew x) - (id y - Dskew y)
  have hw_eq : w = (x - y) - Dskew (x - y) := by simp only [w, id_eq, map_sub]; abel
  have hskew_val : ∀ v : EuclideanSpace ℝ (Fin 2),
      Dskew v = WithLp.toLp 2 ![(1 / 2 : ℝ) * v 1, -(1 / 2 : ℝ) * v 0] := fun v ↦ by
    rw [MonotoneEquation.skewPart_apply, asymMat2CLM_adjoint_apply]
    ext i; fin_cases i <;> simp [asymMat2CLM_apply]
  have hw_norm : ‖w‖ ^ 2 = (5 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
    rw [hw_eq, norm_sq_fin2, norm_sq_fin2, hskew_val]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
  have hinv_le := inner_toContinuousLinearEquiv_symm_le isMetricOperator_symmPart_asymMat2CLM w
  have hrhs : ⟪w, x - y⟫_ℝ = ‖x - y‖ ^ 2 := by
    rw [hw_eq, inner_sub_left, MonotoneEquation.inner_skewPart_self, sub_zero,
      real_inner_self_eq_norm_sq]
  rw [one_mul, hrhs]
  change ⟪w, isMetricOperator_symmPart_asymMat2CLM.toContinuousLinearEquiv.symm w⟫_ℝ ≤ ‖x - y‖ ^ 2
  have hnum : (1 / (3 / 2 : ℝ)) * ‖w‖ ^ 2 = (5 / 6 : ℝ) * ‖x - y‖ ^ 2 := by rw [hw_norm]; ring
  linarith [sq_nonneg ‖x - y‖]

/-- Exact characterization of `VI(asymHalfspace2, id)`: `EuclideanSpace.single 0 1` is the
unique solution. -/
theorem isVariationalInequalitySol_asymHalfspace2_id_iff (x : EuclideanSpace ℝ (Fin 2)) :
    GameTheory.IsVariationalInequalitySol asymHalfspace2 id x ↔ x = EuclideanSpace.single 0 1 := by
  refine ⟨fun ⟨hx, hvi⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · change 1 ≤ x 0 at hx
    have htest := hvi (EuclideanSpace.single 0 1) (by simp [asymHalfspace2])
    simp [inner_fin2] at htest
    have hx0 : x 0 = 1 := by nlinarith [sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
    ext i; fin_cases i <;> simp [hx0, hx1]
  · subst hEq
    refine ⟨by simp [asymHalfspace2], fun w hw ↦ ?_⟩
    change 1 ≤ w 0 at hw; simp [inner_fin2, hw]

/-- Closed-form trajectory of `asymProjIter` for `asymMat2CLM` and `T = id` on `asymHalfspace2`
starting at `(1, 1)`: `y_k = (1, (1 / 2) ^ k)`. -/
theorem asymProjIter_asymHalfspace2_id_eq :
    ∀ k : ℕ, asymProjIter asymHalfspace2 asymHalfspace2_nonempty asymHalfspace2_isComplete
      asymHalfspace2_convex asymMat2CLM isMetricOperator_symmPart_asymMat2CLM id
      (WithLp.toLp 2 ![1, 1]) k = WithLp.toLp 2 ![1, (1 / 2 : ℝ) ^ k]
  | 0 => by ext i; fin_cases i <;> simp
  | k + 1 => by
    rw [asymProjIter_succ, asymProjIter_asymHalfspace2_id_eq k]; symm; rw [eq_asymProjStep_iff]
    refine ⟨by simp [asymHalfspace2], fun w hw ↦ ?_⟩
    change 1 ≤ w 0 at hw
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, inv_pow, id_eq, asymMat2CLM_apply,
      Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, sub_self, mul_zero, neg_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, inner_fin2, PiLp.add_apply]
    have hvan : ((2 : ℝ) ^ k)⁻¹ + 2 * (((2 : ℝ) ^ (k + 1))⁻¹ - ((2 : ℝ) ^ k)⁻¹) = 0 := by
      rw [pow_succ, mul_inv]; ring
    rw [hvan, zero_mul, add_zero]; linarith

/-- Positive convergence witness: `asymProjIter` for `asymMat2CLM` and `T = id` on `asymHalfspace2`
converges to `EuclideanSpace.single 0 1 ∈ VI(asymHalfspace2, id)`. -/
theorem tendsto_asymProjIter_asymHalfspace2_id :
    Tendsto (asymProjIter asymHalfspace2 asymHalfspace2_nonempty asymHalfspace2_isComplete
      asymHalfspace2_convex asymMat2CLM isMetricOperator_symmPart_asymMat2CLM id
      (WithLp.toLp 2 ![1, 1])) atTop (𝓝 (EuclideanSpace.single 0 1)) := by
  have heq : asymProjIter asymHalfspace2 asymHalfspace2_nonempty asymHalfspace2_isComplete
      asymHalfspace2_convex asymMat2CLM isMetricOperator_symmPart_asymMat2CLM id
      (WithLp.toLp 2 ![1, 1]) = fun k ↦ WithLp.toLp 2 ![1, (1 / 2 : ℝ) ^ k] :=
    funext asymProjIter_asymHalfspace2_id_eq
  rw [heq, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ k : ℕ, ‖WithLp.toLp 2 ![1, (1 / 2 : ℝ) ^ k] -
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hsq : ‖WithLp.toLp 2 ![1, (1 / 2 : ℝ) ^ k] -
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ((1 / 2 : ℝ) ^ k) ^ 2 := by rw [norm_sq_fin2]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  simp_rw [hnorm]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Negative witness (part 1): the unique solution `y_VI = (1, 0)` of `VI(asymHalfspace2, id)`
fails to minimize `z ↦ ⟪z - (y_VI - D⁻¹ T y_VI), D (z - (y_VI - D⁻¹ T y_VI))⟫_ℝ` on
`asymHalfspace2`, strictly beaten by `(1, -1 / 8)`. -/
theorem not_isMinOn_asymQuadObj_viSol :
    let yVI : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let zAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -(1 / 8 : ℝ)]
    (∀ x, asymMat2CLM (asymMat2InvCLM x) = x ∧ asymMat2InvCLM (asymMat2CLM x) = x) ∧
      GameTheory.IsVariationalInequalitySol asymHalfspace2 id yVI ∧ zAlt ∈ asymHalfspace2 ∧
      ⟪zAlt - (yVI - asymMat2InvCLM (id yVI)),
          asymMat2CLM (zAlt - (yVI - asymMat2InvCLM (id yVI)))⟫_ℝ <
        ⟪yVI - (yVI - asymMat2InvCLM (id yVI)),
          asymMat2CLM (yVI - (yVI - asymMat2InvCLM (id yVI)))⟫_ℝ := by
  intro yVI zAlt
  refine ⟨fun x ↦ ⟨?_, ?_⟩, (isVariationalInequalitySol_asymHalfspace2_id_iff yVI).mpr rfl,
    by simp [zAlt, asymHalfspace2], ?_⟩
  · ext i; fin_cases i <;> simp; ring
  · ext i; fin_cases i <;> simp; ring
  · simp [inner_fin2, asymMat2CLM_apply, asymMat2InvCLM_apply, yVI, zAlt]; norm_num

/-- Negative witness (part 2): `y_naive = (1, -1 / 4)` is the strict global minimizer of the
naive `D`-quadratic `argmin` projection on `asymHalfspace2`, yet fails to solve
`VI(asymHalfspace2, id)`. -/
theorem isMinOn_asymQuadObj_naiveFixedPt_and_not_viSol :
    let yNaive : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -(1 / 4 : ℝ)]
    yNaive ∈ asymHalfspace2 ∧
      IsMinOn (fun z ↦ ⟪z - (yNaive - asymMat2InvCLM (id yNaive)),
          asymMat2CLM (z - (yNaive - asymMat2InvCLM (id yNaive)))⟫_ℝ)
        asymHalfspace2 yNaive ∧
      (∀ z ∈ asymHalfspace2, z ≠ yNaive →
        ⟪yNaive - (yNaive - asymMat2InvCLM (id yNaive)),
            asymMat2CLM (yNaive - (yNaive - asymMat2InvCLM (id yNaive)))⟫_ℝ <
          ⟪z - (yNaive - asymMat2InvCLM (id yNaive)),
            asymMat2CLM (z - (yNaive - asymMat2InvCLM (id yNaive)))⟫_ℝ) ∧
      ¬ GameTheory.IsVariationalInequalitySol asymHalfspace2 id yNaive := by
  intro yNaive
  have hid : ∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪z - (yNaive - asymMat2InvCLM (id yNaive)),
          asymMat2CLM (z - (yNaive - asymMat2InvCLM (id yNaive)))⟫_ℝ -
        ⟪yNaive - (yNaive - asymMat2InvCLM (id yNaive)),
          asymMat2CLM (yNaive - (yNaive - asymMat2InvCLM (id yNaive)))⟫_ℝ =
      (15 / 8 : ℝ) * (z 0 - 1) +
        (2 * (z 0 - 1) ^ 2 - (z 0 - 1) * (z 1 + 1 / 4) + 2 * (z 1 + 1 / 4) ^ 2) := fun z ↦ by
    simp only [id_eq, inner_fin2, PiLp.sub_apply, asymMat2CLM_apply, asymMat2InvCLM_apply,
      yNaive, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
  refine ⟨by simp [yNaive, asymHalfspace2], fun z hz ↦ ?_, fun z hz hne ↦ ?_, fun hvi ↦ ?_⟩
  · change 1 ≤ z 0 at hz; have hdiff := hid z; change _ ≤ _
    nlinarith [sq_nonneg ((z 0 - 1) - (z 1 + 1 / 4)), sq_nonneg (z 0 - 1),
      sq_nonneg (z 1 + 1 / 4)]
  · change 1 ≤ z 0 at hz
    have hne_coord : z 0 - 1 ≠ 0 ∨ z 1 + 1 / 4 ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hne
      ext i; fin_cases i <;> (simp [yNaive]; linarith [hboth.1, hboth.2])
    have hpos : 0 < 2 * (z 0 - 1) ^ 2 - (z 0 - 1) * (z 1 + 1 / 4) + 2 * (z 1 + 1 / 4) ^ 2 := by
      have hbd : (3 / 2 : ℝ) * ((z 0 - 1) ^ 2 + (z 1 + 1 / 4) ^ 2) ≤
          2 * (z 0 - 1) ^ 2 - (z 0 - 1) * (z 1 + 1 / 4) + 2 * (z 1 + 1 / 4) ^ 2 := by
        nlinarith [sq_nonneg ((z 0 - 1) - (z 1 + 1 / 4))]
      rcases hne_coord with h0 | h1
      · have hsq := sq_pos_of_ne_zero h0; linarith [sq_nonneg (z 1 + 1 / 4)]
      · have hsq := sq_pos_of_ne_zero h1; linarith [sq_nonneg (z 0 - 1)]
    have hdiff := hid z; linarith
  · have hEq := (isVariationalInequalitySol_asymHalfspace2_id_iff yNaive).mp hvi
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq; simp [yNaive] at h1
end Witnesses

end PaperLib.MonotoneOperator

end
