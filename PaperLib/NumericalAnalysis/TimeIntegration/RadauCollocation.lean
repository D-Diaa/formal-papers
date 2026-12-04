module

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radau IIA Collocation Runge–Kutta Methods

Right-endpoint collocation nodes, stiff accuracy and last-stage readout collapse for autonomous and
non-autonomous Runge–Kutta schemes, and the canonical 1-, 2-, and 3-stage Radau IIA implicit
Runge–Kutta collocation Butcher tableaus (Hairer and Wanner, *Solving Ordinary Differential
Equations II: Stiff and Differential-Algebraic Problems*, 1991, §IV.5, Table 5.5), including
Butcher simplifying assumptions $C(s)$ and $B(2s - 1)$, classical order conditions up to order 3,
and single-step $O(h^4)$ superconvergence for the 2-stage Radau IIA scheme.

## Main declarations

* `ButcherTableau.HasRightEndpointNode`, `ButcherTableau.hasRightEndpointNode_def`,
  `ButcherTableau.hasRightEndpointNode_iff`, `ButcherTableau.collocation_hasRightEndpointNode`,
  `ButcherTableau.collocation_isStifflyAccurate`,
  `ButcherTableau.HasRightEndpointNode.isStifflyAccurate_collocation`,
  `ButcherTableau.IsStifflyAccurate.stageOut_eq_last_stage`,
  `ButcherTableau.IsStifflyAccurate.stageOutNonauto_eq_last_stage`: right-endpoint node predicate,
  stiff accuracy of collocation tableaus with right endpoint `1`, and last-stage readout collapse.
* `ButcherTableau.radauIIA1Nodes`, `ButcherTableau.radauIIA1`,
  `ButcherTableau.radauIIA1_eq_backwardEulerTableau`,
  `ButcherTableau.radauIIA1_hasRightEndpointNode`, `ButcherTableau.radauIIA1_isStifflyAccurate`,
  `ButcherTableau.radauIIA1_isOrderOne`, `ButcherTableau.not_radauIIA1_isOrderTwo`: 1-stage
  Radau IIA collocation method ($s = 1$, order 1).
* `ButcherTableau.radauIIA2Nodes`, `ButcherTableau.radauIIA2`,
  `ButcherTableau.radauIIA2_isExactOfDegree_two`, `ButcherTableau.radauIIA2_weights`,
  `ButcherTableau.radauIIA2_matrix`, `ButcherTableau.radauIIA2_hasRightEndpointNode`,
  `ButcherTableau.radauIIA2_isStifflyAccurate`, `ButcherTableau.radauIIA2_hasStageOrder`,
  `ButcherTableau.radauIIA2_hasQuadratureOrder`, `ButcherTableau.radauIIA2_isOrderOne`,
  `ButcherTableau.radauIIA2_isOrderTwo`, `ButcherTableau.radauIIA2_isOrderThree`,
  `ButcherTableau.norm_radauIIA2_stageOut_sub_exact_le`: 2-stage Radau IIA collocation method
  ($s = 2$, $C(2)$, $B(3)$, order 3, $O(h^4)$ single-step superconvergence).
* `ButcherTableau.radauIIA3Nodes`, `ButcherTableau.radauIIA3`,
  `ButcherTableau.strictMono_radauIIA3Nodes`, `ButcherTableau.injective_radauIIA3Nodes`,
  `ButcherTableau.radauIIA3Nodes_mem_Icc`, `ButcherTableau.radauIIA3_isExactOfDegree_four`,
  `ButcherTableau.radauIIA3_weights`, `ButcherTableau.radauIIA3_hasRightEndpointNode`,
  `ButcherTableau.radauIIA3_isStifflyAccurate`, `ButcherTableau.radauIIA3_hasStageOrder`,
  `ButcherTableau.radauIIA3_hasQuadratureOrder`, `ButcherTableau.radauIIA3_isOrderOne`,
  `ButcherTableau.radauIIA3_isOrderTwo`, `ButcherTableau.radauIIA3_isOrderThree`: 3-stage
  Radau IIA collocation method ($s = 3$, $C(3)$, $B(5)$, order 3).
-/

@[expose] public section

namespace ButcherTableau

/-! ### Right-Endpoint Collocation and Stiff Accuracy -/

section StiffAccuracy

/-- An `(M + 1)`-stage Butcher tableau `T` has a right-endpoint node if its final abscissa equals
`1`: `c_M = 1`. -/
def HasRightEndpointNode {M : ℕ} (T : ButcherTableau (M + 1)) : Prop :=
  T.nodes (Fin.last M) = 1

/-- Definitional unfolding of `HasRightEndpointNode`. -/
lemma hasRightEndpointNode_def {M : ℕ} (T : ButcherTableau (M + 1)) :
    T.HasRightEndpointNode = (T.nodes (Fin.last M) = 1) := rfl

/-- Characterization of `HasRightEndpointNode` as `T.nodes (Fin.last M) = 1`. -/
@[simp, grind =]
lemma hasRightEndpointNode_iff {M : ℕ} {T : ButcherTableau (M + 1)} :
    T.HasRightEndpointNode ↔ T.nodes (Fin.last M) = 1 := Iff.rfl

/-- Every `(M + 1)`-stage collocation tableau whose final abscissa satisfies `ξ (Fin.last M) = 1`
has a right-endpoint node. -/
theorem collocation_hasRightEndpointNode {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : ξ (Fin.last M) = 1) : (collocation ξ).HasRightEndpointNode := hξ

/-- Every `(M + 1)`-stage collocation tableau whose final abscissa satisfies `ξ (Fin.last M) = 1`
is stiffly accurate (`a_{M, j} = b_j` for all `j : Fin (M + 1)`). -/
theorem collocation_isStifflyAccurate {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : ξ (Fin.last M) = 1) : (collocation ξ).IsStifflyAccurate :=
  collocation_isStifflyAccurate_of_last_eq_one hξ

/-- Any `(M + 1)`-stage collocation tableau with a right-endpoint node is stiffly accurate. -/
theorem HasRightEndpointNode.isStifflyAccurate_collocation {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : (collocation ξ).HasRightEndpointNode) : (collocation ξ).IsStifflyAccurate :=
  collocation_isStifflyAccurate hξ

/-- For a stiffly accurate `(M + 1)`-stage Butcher tableau, the autonomous stage readout
`stageOut` at any stage solution `Y` coincides with the final internal stage `Y (Fin.last M)`. -/
theorem IsStifflyAccurate.stageOut_eq_last_stage {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate) {f : E → E} {h : ℝ} {y₀ : E}
    {Y : Fin (M + 1) → E} (hY : T.IsStageSolution f h y₀ Y) :
    T.stageOut f h y₀ Y = Y (Fin.last M) :=
  stageOut_eq_last_of_isStageSolution hSA hY

/-- For a stiffly accurate `(M + 1)`-stage Butcher tableau, the non-autonomous stage readout
`stageOutNonauto` at any non-autonomous stage solution `Y` coincides with the final internal stage
`Y (Fin.last M)`. -/
theorem IsStifflyAccurate.stageOutNonauto_eq_last_stage {M : ℕ} {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate)
    {f : ℝ → E → E} {t₀ h : ℝ} {y₀ : E} {Y : Fin (M + 1) → E}
    (hY : T.IsStageSolutionNonauto f t₀ h y₀ Y) :
    T.stageOutNonauto f t₀ h y₀ Y = Y (Fin.last M) := by
  have hlast := isStageSolutionNonauto_iff_forall.mp hY (Fin.last M)
  rw [stageOutNonauto_apply, ← hlast]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]

end StiffAccuracy

/-! ### 1-Stage Radau IIA Collocation Method -/

section RadauIIA1

/-- The 1-point Radau IIA collocation node vector `c = (1)` on `[0, 1]`. -/
def radauIIA1Nodes : Fin 1 → ℝ := ![1]

/-- Definitional unfolding of `radauIIA1Nodes`. -/
lemma radauIIA1Nodes_def : radauIIA1Nodes = ![1] := rfl

/-- Evaluation formula for `radauIIA1Nodes`. -/
@[simp, grind =]
lemma radauIIA1Nodes_apply (j : Fin 1) : radauIIA1Nodes j = 1 := by
  fin_cases j
  rfl

/-- The 1-stage Radau IIA collocation Runge–Kutta Butcher tableau (`s = 1`, order 1). -/
noncomputable def radauIIA1 : ButcherTableau 1 := collocation radauIIA1Nodes

/-- Definitional unfolding of `radauIIA1`. -/
lemma radauIIA1_def : radauIIA1 = collocation radauIIA1Nodes := rfl

/-- The 1-stage Radau IIA collocation tableau coincides identically with
`backwardEulerTableau`. -/
theorem radauIIA1_eq_backwardEulerTableau : radauIIA1 = backwardEulerTableau := by
  have hbasis : Lagrange.basis Finset.univ radauIIA1Nodes 0 = 1 := by
    rw [Lagrange.basis]
    simp
  ext m r
  · rw [Fin.eq_zero m, Fin.eq_zero r, radauIIA1_def, collocation_matrix_apply,
      backwardEulerTableau_matrix_apply, hbasis]
    simp [radauIIA1Nodes_apply]
  · rw [Fin.eq_zero m, radauIIA1_def, collocation_weights_apply,
      backwardEulerTableau_weights_apply, hbasis]
    simp
  · rw [Fin.eq_zero m, radauIIA1_def, collocation_nodes_apply, radauIIA1Nodes_apply,
      backwardEulerTableau_nodes_apply]

/-- `radauIIA1` has a right-endpoint node (`c_0 = 1`). -/
theorem radauIIA1_hasRightEndpointNode : radauIIA1.HasRightEndpointNode := rfl

/-- `radauIIA1` is stiffly accurate. -/
theorem radauIIA1_isStifflyAccurate : radauIIA1.IsStifflyAccurate :=
  collocation_isStifflyAccurate radauIIA1_hasRightEndpointNode

/-- `radauIIA1` satisfies the classical order-1 Butcher condition. -/
theorem radauIIA1_isOrderOne : radauIIA1.IsOrderOne := by
  rw [radauIIA1_eq_backwardEulerTableau]
  exact backwardEulerTableau_isOrderOne

/-- `radauIIA1` does not satisfy the classical order-2 Butcher conditions. -/
theorem not_radauIIA1_isOrderTwo : ¬ radauIIA1.IsOrderTwo := by
  rw [radauIIA1_eq_backwardEulerTableau]
  exact not_backwardEulerTableau_isOrderTwo

end RadauIIA1

/-! ### 2-Stage Radau IIA Collocation Method -/

section RadauIIA2

/-- The 2-point Radau IIA collocation node vector `c = (1/3, 1)` on `[0, 1]`. -/
noncomputable def radauIIA2Nodes : Fin 2 → ℝ := ![1 / 3, 1]

/-- Definitional unfolding of `radauIIA2Nodes`. -/
lemma radauIIA2Nodes_def : radauIIA2Nodes = ![1 / 3, 1] := rfl

/-- First node `c_0 = 1 / 3` of `radauIIA2Nodes`. -/
@[simp, grind =]
lemma radauIIA2Nodes_zero : radauIIA2Nodes 0 = 1 / 3 := rfl

/-- Second node `c_1 = 1` of `radauIIA2Nodes`. -/
@[simp, grind =]
lemma radauIIA2Nodes_one : radauIIA2Nodes 1 = 1 := rfl

/-- The 2-point Radau IIA nodes `(1/3, 1)` are pairwise distinct. -/
theorem injective_radauIIA2Nodes : Function.Injective radauIIA2Nodes := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · simp only [Fin.zero_eta, Fin.isValue, radauIIA2Nodes_zero, Fin.mk_one,
      radauIIA2Nodes_one] at hij
    norm_num at hij
  · simp only [Fin.mk_one, Fin.isValue, radauIIA2Nodes_one, Fin.zero_eta,
      radauIIA2Nodes_zero] at hij
    norm_num at hij
  · rfl

/-- Every 2-point Radau IIA node belongs to `[0, 1]`. -/
theorem radauIIA2Nodes_mem_Icc (j : Fin 2) : radauIIA2Nodes j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, radauIIA2Nodes_zero, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [Fin.mk_one, Fin.isValue, radauIIA2Nodes_one, Set.mem_Icc]
    constructor <;> norm_num

/-- The 2-stage Radau IIA collocation Runge–Kutta Butcher tableau (`s = 2`, $C(2)$, $B(3)$,
order 3). -/
noncomputable def radauIIA2 : ButcherTableau 2 := collocation radauIIA2Nodes

/-- Definitional unfolding of `radauIIA2`. -/
lemma radauIIA2_def : radauIIA2 = collocation radauIIA2Nodes := rfl

private noncomputable def radauIIA2UnitRule : Quadrature.UnitRule 2 where
  nodes := radauIIA2Nodes
  weights := ![3 / 4, 1 / 4]

private theorem radauIIA2UnitRule_isExactOfDegree_two :
    radauIIA2UnitRule.IsExactOfDegree 2 := by
  rw [Quadrature.UnitRule.isExactOfDegree_iff_pow]
  intro k hk
  rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_two]
  dsimp [radauIIA2UnitRule]
  interval_cases k <;> norm_num

private theorem radauIIA2UnitRule_eq_interpolatory :
    radauIIA2UnitRule = Quadrature.interpolatoryUnitRule radauIIA2Nodes :=
  Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree injective_radauIIA2Nodes
    (radauIIA2UnitRule_isExactOfDegree_two.mono (by omega))

/-- The interpolatory unit quadrature rule on `radauIIA2Nodes` is exact of degree `2` ($B(3)$). -/
theorem radauIIA2_isExactOfDegree_two :
    (Quadrature.interpolatoryUnitRule radauIIA2Nodes).IsExactOfDegree 2 := by
  rw [← radauIIA2UnitRule_eq_interpolatory]
  exact radauIIA2UnitRule_isExactOfDegree_two

/-- Exact quadrature weight vector `b = (3/4, 1/4)` of `radauIIA2`. -/
theorem radauIIA2_weights : radauIIA2.weights = ![3 / 4, 1 / 4] := by
  rw [radauIIA2_def, collocation_weights_eq_interpolatoryUnitRule,
    ← radauIIA2UnitRule_eq_interpolatory]
  rfl

/-- First quadrature weight `b_0 = 3 / 4` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_weights_zero : radauIIA2.weights 0 = 3 / 4 :=
  congrFun radauIIA2_weights 0

/-- Second quadrature weight `b_1 = 1 / 4` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_weights_one : radauIIA2.weights 1 = 1 / 4 :=
  congrFun radauIIA2_weights 1

/-- Exact Butcher coefficient matrix `A = [[5/12, -1/12], [3/4, 1/4]]` of `radauIIA2`. -/
theorem radauIIA2_matrix :
    radauIIA2.matrix = Matrix.of ![![5 / 12, -1 / 12], ![3 / 4, 1 / 4]] := by
  have hrow0_const := collocation_sum_matrix_mul_eval_poly injective_radauIIA2Nodes
    (p := 1) (by simp) 0
  have hrow0_lin := collocation_sum_matrix_mul_eval_poly injective_radauIIA2Nodes
    (p := Polynomial.X) (by simp) 0
  rw [Fin.sum_univ_two] at hrow0_const hrow0_lin
  simp only [Polynomial.eval_one, mul_one, Polynomial.eval_X, integral_one, integral_id,
    radauIIA2Nodes_zero, radauIIA2Nodes_one, sub_zero] at hrow0_const hrow0_lin
  change radauIIA2.matrix 0 0 + radauIIA2.matrix 0 1 = 1 / 3 at hrow0_const
  change radauIIA2.matrix 0 0 * (1 / 3) + radauIIA2.matrix 0 1 =
    ((1 / 3 : ℝ) ^ 2 - 0 ^ 2) / 2 at hrow0_lin
  have ha00 : radauIIA2.matrix 0 0 = 5 / 12 := by linarith
  have ha01 : radauIIA2.matrix 0 1 = -1 / 12 := by linarith
  ext m r
  fin_cases m <;> fin_cases r
  · simpa using ha00
  · simpa using ha01
  · change (collocation radauIIA2Nodes).matrix 1 0 = 3 / 4
    rw [collocation_matrix_eq_weights_of_node_one (r := 0) rfl]
    exact radauIIA2_weights_zero
  · change (collocation radauIIA2Nodes).matrix 1 1 = 1 / 4
    rw [collocation_matrix_eq_weights_of_node_one (r := 1) rfl]
    exact radauIIA2_weights_one

/-- Matrix entry `a_{0,0} = 5 / 12` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_matrix_zero_zero : radauIIA2.matrix 0 0 = 5 / 12 := by
  rw [radauIIA2_matrix]; rfl

/-- Matrix entry `a_{0,1} = -1 / 12` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_matrix_zero_one : radauIIA2.matrix 0 1 = -1 / 12 := by
  rw [radauIIA2_matrix]; rfl

/-- Matrix entry `a_{1,0} = 3 / 4` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_matrix_one_zero : radauIIA2.matrix 1 0 = 3 / 4 := by
  rw [radauIIA2_matrix]; rfl

/-- Matrix entry `a_{1,1} = 1 / 4` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_matrix_one_one : radauIIA2.matrix 1 1 = 1 / 4 := by
  rw [radauIIA2_matrix]; rfl

/-- The `ℓ¹` weight norm of `radauIIA2` equals `1`. -/
@[simp, grind =]
lemma radauIIA2_weightNorm : radauIIA2.weightNorm = 1 := by
  rw [weightNorm_def, Fin.sum_univ_two, radauIIA2_weights_zero, radauIIA2_weights_one]
  norm_num

/-- The `ℓ^∞` row-sum norm of `radauIIA2` equals `1`. -/
@[simp, grind =]
lemma radauIIA2_rowSumNorm : radauIIA2.rowSumNorm = 1 := by
  have hle : radauIIA2.rowSumNorm ≤ 1 := by
    rw [rowSumNorm_def, NNReal.coe_le_one]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
    simp only [coe_nnNorm, Real.norm_eq_abs, Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, radauIIA2_matrix_zero_zero, radauIIA2_matrix_zero_one]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, radauIIA2_matrix_one_zero, radauIIA2_matrix_one_one]
      norm_num
  have hge : 1 ≤ radauIIA2.rowSumNorm := by
    have h1 := radauIIA2.sum_abs_matrix_le_rowSumNorm 1
    simp only [Fin.sum_univ_two, Fin.isValue, radauIIA2_matrix_one_zero,
      radauIIA2_matrix_one_one] at h1
    linarith [show |(3 / 4 : ℝ)| + |(1 / 4 : ℝ)| = 1 by norm_num]
  exact le_antisymm hle hge

/-- `radauIIA2` has a right-endpoint node (`c_1 = 1`). -/
theorem radauIIA2_hasRightEndpointNode : radauIIA2.HasRightEndpointNode := rfl

/-- `radauIIA2` is stiffly accurate. -/
theorem radauIIA2_isStifflyAccurate : radauIIA2.IsStifflyAccurate :=
  collocation_isStifflyAccurate radauIIA2_hasRightEndpointNode

/-- `radauIIA2` satisfies the Butcher simplifying assumption $C(2)$ (`HasStageOrder 2`). -/
theorem radauIIA2_hasStageOrder : radauIIA2.HasStageOrder 2 :=
  collocation_hasStageOrder injective_radauIIA2Nodes

/-- `radauIIA2` satisfies the Butcher simplifying assumption $B(3)$ (`HasQuadratureOrder 3`). -/
theorem radauIIA2_hasQuadratureOrder : radauIIA2.HasQuadratureOrder 3 :=
  collocation_hasQuadratureOrder radauIIA2_isExactOfDegree_two

/-- `radauIIA2` satisfies the classical order-1 Butcher condition. -/
theorem radauIIA2_isOrderOne : radauIIA2.IsOrderOne :=
  collocation_isOrderOne injective_radauIIA2Nodes

/-- `radauIIA2` satisfies the classical order-2 Butcher conditions. -/
theorem radauIIA2_isOrderTwo : radauIIA2.IsOrderTwo :=
  collocation_isOrderTwo radauIIA2_isExactOfDegree_two (by omega)

/-- `radauIIA2` satisfies the classical order-3 Butcher conditions. -/
theorem radauIIA2_isOrderThree : radauIIA2.IsOrderThree :=
  collocation_isOrderThree injective_radauIIA2Nodes radauIIA2_isExactOfDegree_two le_rfl le_rfl

/-- **Single-step $O(h^4)$ superconvergence of 2-stage Radau IIA**: combining stage order $C(2)$
and quadrature order $B(3)$ yields local truncation error $O(h^4)$ on `0 < h ≤ 1`. -/
theorem norm_radauIIA2_stageOut_sub_exact_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {y : ℝ → E} {t₀ h B_stage B_quad L θ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1)
    (hy_stage : ContDiffOn ℝ 3 y (Set.Icc t₀ (t₀ + h)))
    (hy_quad : ContDiffOn ℝ 4 y (Set.Icc t₀ (t₀ + h)))
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt y (f t (y t)) t)
    (hB_stage : ∀ s ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 3 y (Set.Icc t₀ (t₀ + h)) s‖ ≤ B_stage)
    (hB_quad : ∀ s ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 4 y (Set.Icc t₀ (t₀ + h)) s‖ ≤ B_quad)
    (hf : ∀ j : Fin 2, ∀ u v : E,
      ‖f (t₀ + h * radauIIA2Nodes j) u - f (t₀ + h * radauIIA2Nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ < 1) (hstep : h * L ≤ θ)
    {Y : Fin 2 → E} (hY : radauIIA2.IsStageSolutionNonauto f t₀ h (y t₀) Y) :
    ‖radauIIA2.stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤
      (B_quad / 3 + L * (1 - θ)⁻¹ * (B_stage / 2)) * h ^ 4 := by
  have hstep' : h * (collocation radauIIA2Nodes).rowSumNorm * L ≤ θ := by
    rw [← radauIIA2_def, radauIIA2_rowSumNorm, mul_one]
    exact hstep
  have hsup := norm_collocation_superconvergence_le (M := 1) (d := 2)
    injective_radauIIA2Nodes radauIIA2Nodes_mem_Icc radauIIA2_isExactOfDegree_two
    hh hh1 hy_stage hy_quad hode hB_stage hB_quad hf hL hθ hstep' hY
  have hqw : (Quadrature.interpolatoryUnitRule radauIIA2Nodes).weightNorm = 1 := by
    rw [← collocation_weightNorm_eq_interpolatoryUnitRule, ← radauIIA2_def, radauIIA2_weightNorm]
  rw [← radauIIA2_def, radauIIA2_weightNorm, hqw] at hsup
  have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have hfact2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have hmin : min (1 + 2) (2 + 1) + 1 = 4 := rfl
  rw [hmin, hfact3, hfact2] at hsup
  convert hsup using 2
  ring

end RadauIIA2

/-! ### 3-Stage Radau IIA Collocation Method -/

section RadauIIA3

/-- The 3-point Radau IIA collocation node vector
`c = ((4 - √6) / 10, (4 + √6) / 10, 1)` on `[0, 1]`. -/
noncomputable def radauIIA3Nodes : Fin 3 → ℝ :=
  ![(4 - Real.sqrt 6) / 10, (4 + Real.sqrt 6) / 10, 1]

/-- Definitional unfolding of `radauIIA3Nodes`. -/
lemma radauIIA3Nodes_def :
    radauIIA3Nodes = ![(4 - Real.sqrt 6) / 10, (4 + Real.sqrt 6) / 10, 1] := rfl

/-- First node `c_0 = (4 - √6) / 10` of `radauIIA3Nodes`. -/
@[simp, grind =]
lemma radauIIA3Nodes_zero : radauIIA3Nodes 0 = (4 - Real.sqrt 6) / 10 := rfl

/-- Second node `c_1 = (4 + √6) / 10` of `radauIIA3Nodes`. -/
@[simp, grind =]
lemma radauIIA3Nodes_one : radauIIA3Nodes 1 = (4 + Real.sqrt 6) / 10 := rfl

/-- Third node `c_2 = 1` of `radauIIA3Nodes`. -/
@[simp, grind =]
lemma radauIIA3Nodes_two : radauIIA3Nodes 2 = 1 := rfl

private lemma sqrt_six_pos : 0 < Real.sqrt 6 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_six_lt_three : Real.sqrt 6 < 3 := by
  have hsq : Real.sqrt 6 ^ 2 < 3 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 6]

/-- The 3-point Radau IIA nodes are strictly increasing (`c_0 < c_1 < c_2`). -/
theorem strictMono_radauIIA3Nodes : StrictMono radauIIA3Nodes := by
  have hpos := sqrt_six_pos
  have hlt := sqrt_six_lt_three
  have h01 : radauIIA3Nodes 0 < radauIIA3Nodes 1 := by
    simp only [radauIIA3Nodes_zero, radauIIA3Nodes_one]
    linarith
  have h12 : radauIIA3Nodes 1 < radauIIA3Nodes 2 := by
    simp only [radauIIA3Nodes_one, radauIIA3Nodes_two]
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h01 | exact h12 |
    exact h01.trans h12

/-- The 3-point Radau IIA nodes are pairwise distinct. -/
theorem injective_radauIIA3Nodes : Function.Injective radauIIA3Nodes :=
  strictMono_radauIIA3Nodes.injective

/-- Every 3-point Radau IIA node belongs to `[0, 1]`. -/
theorem radauIIA3Nodes_mem_Icc (j : Fin 3) : radauIIA3Nodes j ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos := sqrt_six_pos
  have hlt := sqrt_six_lt_three
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, radauIIA3Nodes_zero, Set.mem_Icc]
    constructor <;> linarith
  · simp only [Fin.mk_one, Fin.isValue, radauIIA3Nodes_one, Set.mem_Icc]
    constructor <;> linarith
  · simp only [Fin.reduceFinMk, radauIIA3Nodes_two, Set.mem_Icc]
    constructor <;> norm_num

/-- The 3-stage Radau IIA collocation Runge–Kutta Butcher tableau (`s = 3`, $C(3)$, $B(5)$,
order 3). -/
noncomputable def radauIIA3 : ButcherTableau 3 := collocation radauIIA3Nodes

/-- Definitional unfolding of `radauIIA3`. -/
lemma radauIIA3_def : radauIIA3 = collocation radauIIA3Nodes := rfl

private noncomputable def radauIIA3UnitRule : Quadrature.UnitRule 3 where
  nodes := radauIIA3Nodes
  weights := ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9]

private theorem radauIIA3UnitRule_isExactOfDegree_four :
    radauIIA3UnitRule.IsExactOfDegree 4 := by
  rw [Quadrature.UnitRule.isExactOfDegree_iff_pow]
  intro k hk
  rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_three]
  dsimp [radauIIA3UnitRule]
  simp only [one_pow, mul_one]
  set r : ℝ := Real.sqrt 6
  have hsq : r ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  interval_cases k
  · norm_num
    ring
  · norm_num
    linear_combination (1 / 180 : ℝ) * hsq
  · norm_num
    linear_combination (1 / 75 : ℝ) * hsq
  · norm_num
    linear_combination ((r ^ 2 + 246) / 18000 : ℝ) * hsq
  · norm_num
    linear_combination ((40 * r ^ 2 + 2480) / 225000 : ℝ) * hsq

private theorem radauIIA3UnitRule_eq_interpolatory :
    radauIIA3UnitRule = Quadrature.interpolatoryUnitRule radauIIA3Nodes :=
  Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree injective_radauIIA3Nodes
    (radauIIA3UnitRule_isExactOfDegree_four.mono (by omega))

/-- The interpolatory unit quadrature rule on `radauIIA3Nodes` is exact of degree `4` ($B(5)$). -/
theorem radauIIA3_isExactOfDegree_four :
    (Quadrature.interpolatoryUnitRule radauIIA3Nodes).IsExactOfDegree 4 := by
  rw [← radauIIA3UnitRule_eq_interpolatory]
  exact radauIIA3UnitRule_isExactOfDegree_four

/-- Exact quadrature weight vector `b = ((16 - √6) / 36, (16 + √6) / 36, 1 / 9)` of `radauIIA3`. -/
theorem radauIIA3_weights :
    radauIIA3.weights = ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9] := by
  rw [radauIIA3_def, collocation_weights_eq_interpolatoryUnitRule,
    ← radauIIA3UnitRule_eq_interpolatory]
  rfl

/-- `radauIIA3` has a right-endpoint node (`c_2 = 1`). -/
theorem radauIIA3_hasRightEndpointNode : radauIIA3.HasRightEndpointNode := rfl

/-- `radauIIA3` is stiffly accurate. -/
theorem radauIIA3_isStifflyAccurate : radauIIA3.IsStifflyAccurate :=
  collocation_isStifflyAccurate radauIIA3_hasRightEndpointNode

/-- `radauIIA3` satisfies the Butcher simplifying assumption $C(3)$ (`HasStageOrder 3`). -/
theorem radauIIA3_hasStageOrder : radauIIA3.HasStageOrder 3 :=
  collocation_hasStageOrder injective_radauIIA3Nodes

/-- `radauIIA3` satisfies the Butcher simplifying assumption $B(5)$ (`HasQuadratureOrder 5`). -/
theorem radauIIA3_hasQuadratureOrder : radauIIA3.HasQuadratureOrder 5 :=
  collocation_hasQuadratureOrder radauIIA3_isExactOfDegree_four

/-- `radauIIA3` satisfies the classical order-1 Butcher condition. -/
theorem radauIIA3_isOrderOne : radauIIA3.IsOrderOne :=
  collocation_isOrderOne injective_radauIIA3Nodes

/-- `radauIIA3` satisfies the classical order-2 Butcher conditions. -/
theorem radauIIA3_isOrderTwo : radauIIA3.IsOrderTwo :=
  collocation_isOrderTwo radauIIA3_isExactOfDegree_four (by omega)

/-- `radauIIA3` satisfies the classical order-3 Butcher conditions. -/
theorem radauIIA3_isOrderThree : radauIIA3.IsOrderThree :=
  collocation_isOrderThree injective_radauIIA3Nodes radauIIA3_isExactOfDegree_four
    (by omega) (by omega)

end RadauIIA3

end ButcherTableau
