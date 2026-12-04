module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tikhonov Regularization, Morozov Discrepancy Principle, and Landweber Iteration

Spectral and variational regularization theory for bounded linear operators `T : H₁ →L[ℝ] H₂`
between real Hilbert spaces, proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Tikhonov regularization**: `normalOp`, `tikhonovResolvent`, `tikhonovOp`, `tikhonovSolution`,
   strict minimization of `tikhonovFunctional`, and noise stability
   `‖tikhonovOp T α‖ ≤ 1 / (2√α)`.
2. **Hölder rates**: `normalOpPow` and `tikhonov_sourceCondition_holderRate` for `0 < ν ≤ 1`.
3. **Saturation at `ν = 1`**: `tikhonov_saturation_twoThirds`, universal `Ω(α)` exact-data lower
   bound, and worst-case noisy `Ω(δ^(2/3))` lower bound.
4. **Morozov discrepancy principle**: parameter existence (`exists_morozov_param`), operator
   interpolation (`0 < ν ≤ 1/2`), parameter lower bound, and `morozovDiscrepancy_optimal_rate`.
5. **Landweber iteration**: spectral filter representation (`landweberIter_eq_cfc`), bias/noise
   bounds, and `landweber_iteration_sourceCondition_rate` for all `ν > 0` without saturation.
6. **Concrete witnesses**: 2D `EuclideanSpace ℝ (Fin 2)` witnesses with `diag(1, 1/2)`.
-/

universe u v

open Filter Topology
open scoped InnerProductSpace

namespace PaperLib.NumericalAnalysis.InverseRegularization

public section

/-! ### 1. Normal Operator, Resolvent, and Tikhonov Regularization -/

section Functional

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Quadratic Tikhonov functional `x ↦ ‖T x - y‖ ^ 2 + α * ‖x‖ ^ 2`. -/
def tikhonovFunctional (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) (x : H₁) : ℝ :=
  ‖T x - y‖ ^ 2 + α * ‖x‖ ^ 2

/-- Definitional equation for `tikhonovFunctional`. -/
theorem tikhonovFunctional_def (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) (x : H₁) :
    tikhonovFunctional T α y x = ‖T x - y‖ ^ 2 + α * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem tikhonovFunctional_apply (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) (x : H₁) :
    tikhonovFunctional T α y x = ‖T x - y‖ ^ 2 + α * ‖x‖ ^ 2 := by rfl

/-- Nonnegativity of `tikhonovFunctional T α y x` when `0 ≤ α`. -/
theorem tikhonovFunctional_nonneg (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 ≤ α) (y : H₂) (x : H₁) :
    0 ≤ tikhonovFunctional T α y x := by rw [tikhonovFunctional_apply]; positivity

end Functional

section Tikhonov

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Normal operator `T.adjoint ∘L T : H₁ →L[ℝ] H₁`. -/
noncomputable def normalOp (T : H₁ →L[ℝ] H₂) : H₁ →L[ℝ] H₁ := T.adjoint ∘L T

/-- Definitional equation for `normalOp`. -/
theorem normalOp_def (T : H₁ →L[ℝ] H₂) : normalOp T = T.adjoint ∘L T := by rfl

@[simp, grind =]
theorem normalOp_apply (T : H₁ →L[ℝ] H₂) (x : H₁) : normalOp T x = T.adjoint (T x) := by rfl

/-- Positivity of `normalOp T`. -/
theorem isPositive_normalOp (T : H₁ →L[ℝ] H₂) : (normalOp T).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self T

/-- Self-adjointness of `normalOp T`. -/
theorem isSelfAdjoint_normalOp (T : H₁ →L[ℝ] H₂) : IsSelfAdjoint (normalOp T) :=
  (isPositive_normalOp T).isSelfAdjoint

/-- Nonnegativity `0 ≤ normalOp T` in the operator order. -/
theorem nonneg_normalOp (T : H₁ →L[ℝ] H₂) : 0 ≤ normalOp T :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_normalOp T)

/-- Operator norm identity `‖normalOp T‖ = ‖T‖ ^ 2`. -/
theorem opNorm_normalOp (T : H₁ →L[ℝ] H₂) : ‖normalOp T‖ = ‖T‖ ^ 2 := by
  rw [normalOp_def, ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- Every spectral value of `normalOp T` is nonnegative. -/
theorem spectrum_normalOp_nonneg (T : H₁ →L[ℝ] H₂) {t : ℝ}
    (ht : t ∈ spectrum ℝ (normalOp T)) : 0 ≤ t :=
  spectrum_nonneg_of_nonneg (nonneg_normalOp T) ht

/-- Every spectral value of `normalOp T` is bounded above by `‖T‖ ^ 2`. -/
theorem spectrum_normalOp_le (T : H₁ →L[ℝ] H₂) {t : ℝ}
    (ht : t ∈ spectrum ℝ (normalOp T)) : t ≤ ‖T‖ ^ 2 := by
  by_cases hnt : Nontrivial H₁
  · obtain ⟨x, y, hxy⟩ := hnt
    have : Nontrivial (H₁ →L[ℝ] H₁) :=
      ⟨⟨1, 0, fun h ↦ by
        have hx := DFunLike.congr_fun h x
        have hy := DFunLike.congr_fun h y
        simp only [one_apply_eq_self, zero_apply] at hx hy
        exact hxy (hx.trans hy.symm)⟩⟩
    calc t ≤ |t| := le_abs_self t
      _ = ‖t‖ := (Real.norm_eq_abs t).symm
      _ ≤ ‖normalOp T‖ := spectrum.norm_le_norm_of_mem ht
      _ = ‖T‖ ^ 2 := opNorm_normalOp T
  · have : Subsingleton H₁ := not_nontrivial_iff_subsingleton.mp hnt
    exact False.elim (ht ⟨⟨_, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩)

private theorem normalOp_eq_cfc_id (T : H₁ →L[ℝ] H₂) :
    normalOp T = cfc (fun t : ℝ ↦ t) (normalOp T) :=
  (cfc_id' ℝ (normalOp T) (isSelfAdjoint_normalOp T)).symm

private theorem continuousOn_inv_add (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ (normalOp T)) :=
  ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by linarith [spectrum_normalOp_nonneg T ht]

/-- Tikhonov resolvent `(normalOp T + α • 1)⁻¹` defined via continuous functional calculus. -/
noncomputable def tikhonovResolvent (T : H₁ →L[ℝ] H₂) (α : ℝ) : H₁ →L[ℝ] H₁ :=
  cfc (fun t : ℝ ↦ (t + α)⁻¹) (normalOp T)

/-- Definitional equation for `tikhonovResolvent`. -/
theorem tikhonovResolvent_def (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    tikhonovResolvent T α = cfc (fun t : ℝ ↦ (t + α)⁻¹) (normalOp T) := by rfl

/-- Self-adjointness of `tikhonovResolvent T α`. -/
theorem isSelfAdjoint_tikhonovResolvent (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    IsSelfAdjoint (tikhonovResolvent T α) := cfc_predicate _ _

/-- Nonnegativity of `tikhonovResolvent T α` for `0 ≤ α`. -/
theorem nonneg_tikhonovResolvent (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ tikhonovResolvent T α :=
  cfc_nonneg fun _t ht ↦ inv_nonneg.mpr (add_nonneg (spectrum_normalOp_nonneg T ht) hα)

private theorem normalOp_add_smul_eq_cfc (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    normalOp T + α • (1 : H₁ →L[ℝ] H₁) = cfc (fun t : ℝ ↦ t + α) (normalOp T) := by
  have hsa := isSelfAdjoint_normalOp T
  rw [cfc_add (normalOp T) (fun t : ℝ ↦ t) (fun _ : ℝ ↦ α) continuousOn_id continuousOn_const,
    ← normalOp_eq_cfc_id T, cfc_const α (normalOp T) hsa, Algebra.algebraMap_eq_smul_one]

/-- Left inverse identity `tikhonovResolvent T α * (normalOp T + α • 1) = 1` for `α > 0`. -/
theorem tikhonovResolvent_mul_eq_one (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    tikhonovResolvent T α * (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) = 1 := by
  rw [tikhonovResolvent_def, normalOp_add_smul_eq_cfc,
    ← cfc_mul _ _ (normalOp T) (continuousOn_inv_add T hα) (by fun_prop)]
  exact (cfc_congr fun t ht ↦ inv_mul_cancel₀ (by linarith [spectrum_normalOp_nonneg T ht])).trans
    (cfc_const_one ℝ (normalOp T) (isSelfAdjoint_normalOp T))

/-- Right inverse identity `(normalOp T + α • 1) * tikhonovResolvent T α = 1` for `α > 0`. -/
theorem mul_tikhonovResolvent_eq_one (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) * tikhonovResolvent T α = 1 := by
  rw [tikhonovResolvent_def, normalOp_add_smul_eq_cfc,
    ← cfc_mul _ _ (normalOp T) (by fun_prop) (continuousOn_inv_add T hα)]
  exact (cfc_congr fun t ht ↦ mul_inv_cancel₀ (by linarith [spectrum_normalOp_nonneg T ht])).trans
    (cfc_const_one ℝ (normalOp T) (isSelfAdjoint_normalOp T))

/-- Ring-inverse characterization `tikhonovResolvent T α = Ring.inverse (normalOp T + α • 1)`
for `α > 0`. -/
theorem tikhonovResolvent_eq_ringInverse (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    tikhonovResolvent T α = Ring.inverse (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) :=
  (Ring.inverse_unit ⟨normalOp T + α • 1, tikhonovResolvent T α,
    mul_tikhonovResolvent_eq_one T hα, tikhonovResolvent_mul_eq_one T hα⟩).symm

/-- Operator norm bound `‖tikhonovResolvent T α‖ ≤ α⁻¹` for `α > 0`. -/
theorem opNorm_tikhonovResolvent_le (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    ‖tikhonovResolvent T α‖ ≤ α⁻¹ := by
  rw [tikhonovResolvent_def]
  refine norm_cfc_le (inv_nonneg.mpr hα.le) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_normalOp_nonneg T ht
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_anti₀ hα (by linarith)

/-- Resolvent identity `R_α - R_β = (β - α) • (R_α * R_β)` for `α, β > 0`. -/
theorem tikhonovResolvent_sub_tikhonovResolvent (T : H₁ →L[ℝ] H₂) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    tikhonovResolvent T α - tikhonovResolvent T β =
      (β - α) • (tikhonovResolvent T α * tikhonovResolvent T β) := by
  set Rα := tikhonovResolvent T α; set Rβ := tikhonovResolvent T β
  set Aα := normalOp T + α • (1 : H₁ →L[ℝ] H₁); set Aβ := normalOp T + β • (1 : H₁ →L[ℝ] H₁)
  calc Rα - Rβ = Rα * (Aβ * Rβ) - (Rα * Aα) * Rβ := by
        rw [mul_tikhonovResolvent_eq_one T hβ, tikhonovResolvent_mul_eq_one T hα, mul_one, one_mul]
    _ = Rα * (Aβ - Aα) * Rβ := by noncomm_ring
    _ = (β - α) • (Rα * Rβ) := by
        rw [show Aβ - Aα = (β - α) • (1 : H₁ →L[ℝ] H₁) by ext x; simp [Aα, Aβ, sub_smul]]; simp

/-- Bounded linear Tikhonov regularization operator `tikhonovResolvent T α ∘L T.adjoint`. -/
noncomputable def tikhonovOp (T : H₁ →L[ℝ] H₂) (α : ℝ) : H₂ →L[ℝ] H₁ :=
  tikhonovResolvent T α ∘L T.adjoint

/-- Definitional equation for `tikhonovOp`. -/
theorem tikhonovOp_def (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    tikhonovOp T α = tikhonovResolvent T α ∘L T.adjoint := by rfl

@[simp, grind =]
theorem tikhonovOp_apply (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) :
    tikhonovOp T α y = tikhonovResolvent T α (T.adjoint y) := by rfl

/-- Regularized Tikhonov solution `tikhonovOp T α y` for datum `y : H₂` and parameter `α : ℝ`. -/
noncomputable def tikhonovSolution (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) : H₁ :=
  tikhonovOp T α y

/-- Definitional equation for `tikhonovSolution`. -/
theorem tikhonovSolution_def (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) :
    tikhonovSolution T α y = tikhonovOp T α y := by rfl

@[simp, grind =]
theorem tikhonovSolution_eq (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) :
    tikhonovSolution T α y = tikhonovResolvent T α (T.adjoint y) := by rfl

/-- Normal equation `(normalOp T + α • 1) (tikhonovSolution T α y) = T.adjoint y` for `α > 0`. -/
theorem normalOp_add_smul_tikhonovSolution (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) :
    (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) (tikhonovSolution T α y) = T.adjoint y := by
  rw [tikhonovSolution_eq, ← mul_apply_eq_comp, mul_tikhonovResolvent_eq_one T hα,
    one_apply_eq_self]

/-- Normal-equation characterization
`x = tikhonovSolution T α y ↔ (normalOp T + α • 1) x = T.adjoint y` for `α > 0`. -/
theorem eq_tikhonovSolution_iff_normalEq (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (y : H₂) (x : H₁) :
    x = tikhonovSolution T α y ↔
      (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) x = T.adjoint y := by
  refine ⟨fun h ↦ h ▸ normalOp_add_smul_tikhonovSolution T hα y, fun h ↦ ?_⟩
  rw [tikhonovSolution_eq, ← h, ← mul_apply_eq_comp,
    tikhonovResolvent_mul_eq_one T hα, one_apply_eq_self]

private theorem inner_tikhonovSolution_orth (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (y : H₂) (d : H₁) :
    ⟪T (tikhonovSolution T α y) - y, T d⟫_ℝ + α * ⟪tikhonovSolution T α y, d⟫_ℝ = 0 := by
  set xα := tikhonovSolution T α y
  rw [show ⟪T xα - y, T d⟫_ℝ = ⟪T.adjoint (T xα) - T.adjoint y, d⟫_ℝ by
      rw [← map_sub, T.adjoint_inner_left], ← real_inner_smul_left, ← inner_add_left,
    show T.adjoint (T xα) - T.adjoint y + α • xα =
        (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) xα - T.adjoint y by simp; abel,
    sub_eq_zero.mpr (normalOp_add_smul_tikhonovSolution T hα y), inner_zero_left]

/-- Exact variational excess identity for `tikhonovFunctional` around `tikhonovSolution T α y`
when `α > 0`. -/
theorem tikhonovFunctional_eq_add (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) (x : H₁) :
    tikhonovFunctional T α y x =
      tikhonovFunctional T α y (tikhonovSolution T α y) +
        ‖T (x - tikhonovSolution T α y)‖ ^ 2 +
        α * ‖x - tikhonovSolution T α y‖ ^ 2 := by
  set xα := tikhonovSolution T α y; set d := x - xα
  have hx : x = xα + d := (add_sub_cancel xα x).symm
  have h1 := (show T x - y = (T xα - y) + T d by rw [hx, map_add]; abel) ▸
    norm_add_sq_real (T xα - y) (T d)
  have h2 : ‖x‖ ^ 2 = ‖xα‖ ^ 2 + 2 * ⟪xα, d⟫_ℝ + ‖d‖ ^ 2 := by
    nth_rw 1 [hx]; exact norm_add_sq_real xα d
  have horth := inner_tikhonovSolution_orth T hα y d
  rw [tikhonovFunctional_apply, tikhonovFunctional_apply, h1, h2]; linarith

/-- Global optimality inequality
`tikhonovFunctional T α y (tikhonovSolution T α y) ≤ tikhonovFunctional T α y x` for `α > 0`. -/
theorem tikhonovFunctional_tikhonovSolution_le (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (y : H₂) (x : H₁) :
    tikhonovFunctional T α y (tikhonovSolution T α y) ≤ tikhonovFunctional T α y x := by
  rw [tikhonovFunctional_eq_add T hα y x]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

/-- Strict global optimality inequality for `x ≠ tikhonovSolution T α y` when `α > 0`. -/
theorem tikhonovFunctional_tikhonovSolution_lt (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (y : H₂) {x : H₁} (hx : x ≠ tikhonovSolution T α y) :
    tikhonovFunctional T α y (tikhonovSolution T α y) < tikhonovFunctional T α y x := by
  rw [tikhonovFunctional_eq_add T hα y x]
  have hpos : 0 < α * ‖x - tikhonovSolution T α y‖ ^ 2 :=
    mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))
  linarith [sq_nonneg ‖T (x - tikhonovSolution T α y)‖]

/-- Global minimizer property
`IsMinOn (tikhonovFunctional T α y) Set.univ (tikhonovSolution T α y)` for `α > 0`. -/
theorem isMinOn_tikhonovFunctional (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) :
    IsMinOn (tikhonovFunctional T α y) Set.univ (tikhonovSolution T α y) :=
  fun x _ ↦ tikhonovFunctional_tikhonovSolution_le T hα y x

/-- Uniqueness of any global minimizer of `tikhonovFunctional T α y` for `α > 0`. -/
theorem eq_tikhonovSolution_of_isMinOn (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (y : H₂) {x : H₁} (hx : IsMinOn (tikhonovFunctional T α y) Set.univ x) :
    x = tikhonovSolution T α y := by
  by_contra hne
  exact absurd (hx (Set.mem_univ (tikhonovSolution T α y)))
    (not_le_of_gt (tikhonovFunctional_tikhonovSolution_lt T hα y hne))

/-- Existence and uniqueness of the global minimizer of `tikhonovFunctional T α y` for `α > 0`. -/
theorem existsUnique_isMinOn_tikhonovFunctional (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) :
    ∃! x : H₁, IsMinOn (tikhonovFunctional T α y) Set.univ x :=
  ⟨tikhonovSolution T α y, isMinOn_tikhonovFunctional T hα y,
    fun _ hx ↦ eq_tikhonovSolution_of_isMinOn T hα y hx⟩

/-- Spectral filter representation `tikhonovOp T α ∘L T = cfc (fun t ↦ t / (t + α)) (normalOp T)`
for `α > 0`. -/
theorem tikhonovOp_comp_self (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    tikhonovOp T α ∘L T = cfc (fun t : ℝ ↦ t / (t + α)) (normalOp T) := by
  have hcomp : tikhonovOp T α ∘L T = tikhonovResolvent T α * normalOp T := by
    ext x; simp [tikhonovOp_apply, normalOp_apply]
  rw [hcomp, tikhonovResolvent_def]; nth_rw 2 [normalOp_eq_cfc_id T]
  rw [← cfc_mul _ _ (normalOp T) (continuousOn_inv_add T hα) (by fun_prop)]
  exact cfc_congr fun t _ ↦ by ring

/-- Exact-data bias representation
`tikhonovSolution T α (T x†) - x† = - cfc (fun t ↦ α / (t + α)) (normalOp T) x†` for `α > 0`. -/
theorem tikhonovSolution_exact_sub (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (x_exact : H₁) :
    tikhonovSolution T α (T x_exact) - x_exact =
      - cfc (fun t : ℝ ↦ α / (t + α)) (normalOp T) x_exact := by
  have hfilter : (1 : H₁ →L[ℝ] H₁) - tikhonovOp T α ∘L T =
      cfc (fun t : ℝ ↦ α / (t + α)) (normalOp T) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t / (t + α)) (spectrum ℝ (normalOp T)) :=
      continuousOn_id.div₀ (by fun_prop) fun t ht ↦ by linarith [spectrum_normalOp_nonneg T ht]
    rw [tikhonovOp_comp_self T hα, ← cfc_const_one ℝ (normalOp T) (isSelfAdjoint_normalOp T),
      ← cfc_sub _ _ (normalOp T) continuousOn_const hcont]
    refine cfc_congr fun t ht ↦ ?_
    have hne : t + α ≠ 0 := by linarith [spectrum_normalOp_nonneg T ht]
    field_simp; ring
  rw [← hfilter, sub_apply, one_apply_eq_self, neg_sub]; rfl

/-- Spectral bias-plus-noise decomposition for `y = T x†` and noisy datum `yδ`:
`tikhonovSolution T α yδ - x†` splits into bias plus `tikhonovOp T α (yδ - y)`. -/
theorem tikhonovSolution_sub_eq (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    {y : H₂} {x_exact : H₁} (hy : y = T x_exact) (yδ : H₂) :
    tikhonovSolution T α yδ - x_exact =
      - cfc (fun t : ℝ ↦ α / (t + α)) (normalOp T) x_exact + tikhonovOp T α (yδ - y) := by
  subst hy
  rw [show tikhonovSolution T α yδ - x_exact =
      (tikhonovSolution T α (T x_exact) - x_exact) +
        (tikhonovSolution T α yδ - tikhonovSolution T α (T x_exact)) by abel,
    tikhonovSolution_exact_sub T hα x_exact, tikhonovSolution_def, tikhonovSolution_def,
    ← map_sub]

private theorem norm_comp_selfAdjoint_sq_le (T : H₁ →L[ℝ] H₂) {S : H₁ →L[ℝ] H₁}
    (hS : IsSelfAdjoint S) {c : ℝ} (hc : 0 ≤ c) (hbound : ‖S * normalOp T * S‖ ≤ c) :
    ‖T ∘L S‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖(T ∘L S) x‖ ^ 2 = ⟪T (S x), T (S x)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪S x, normalOp T (S x)⟫_ℝ := by
        rw [normalOp_apply, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪x, (S * normalOp T * S) x⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]; rfl
    _ ≤ ‖x‖ * ‖(S * normalOp T * S) x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (c * ‖x‖) := mul_le_mul_of_nonneg_left (((S * normalOp T * S).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hbound (norm_nonneg x))) (norm_nonneg x)
    _ = (Real.sqrt c * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]; ring

/-- Universal noise stability bound `‖tikhonovOp T α‖ ≤ 1 / (2 * Real.sqrt α)` for `α > 0`. -/
theorem opNorm_tikhonovOp_le (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) :
    ‖tikhonovOp T α‖ ≤ 1 / (2 * Real.sqrt α) := by
  set R := tikhonovResolvent T α
  have hadj : (T ∘L R).adjoint = tikhonovOp T α := by
    rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_tikhonovResolvent T α).adjoint_eq]; rfl
  have hS : R * normalOp T * R = cfc (fun t : ℝ ↦ t / (t + α) ^ 2) (normalOp T) := by
    simp only [R, tikhonovResolvent_def]; nth_rw 2 [normalOp_eq_cfc_id T]
    rw [← cfc_mul (fun t : ℝ ↦ (t + α)⁻¹) (fun t : ℝ ↦ t) (normalOp T)
        (continuousOn_inv_add T hα) continuousOn_id,
      ← cfc_mul (fun t : ℝ ↦ (t + α)⁻¹ * t) (fun t : ℝ ↦ (t + α)⁻¹) (normalOp T)
        ((continuousOn_inv_add T hα).mul continuousOn_id) (continuousOn_inv_add T hα)]
    exact cfc_congr fun t _ ↦ by rw [div_eq_mul_inv, sq, mul_inv]; ring
  have hcfc : ‖R * normalOp T * R‖ ≤ 1 / (4 * α) := by
    rw [hS]; refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_normalOp_nonneg T ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (t - α)]
  rw [← hadj, LinearIsometryEquiv.norm_map]
  refine (norm_comp_selfAdjoint_sq_le T (isSelfAdjoint_tikhonovResolvent T α)
    (by positivity) hcfc).trans_eq ?_
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self zero_le_two]

end Tikhonov

/-! ### 2. Source Conditions and Hölder Convergence Rates -/

section HolderRates

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Fractional power `(normalOp T) ^ ν` of the normal operator via continuous functional
calculus. -/
noncomputable def normalOpPow (T : H₁ →L[ℝ] H₂) (ν : ℝ) : H₁ →L[ℝ] H₁ := (normalOp T) ^ ν

/-- Definitional equation for `normalOpPow`. -/
theorem normalOpPow_def (T : H₁ →L[ℝ] H₂) (ν : ℝ) :
    normalOpPow T ν = (normalOp T) ^ ν := by rfl

@[simp, grind =]
theorem normalOpPow_apply (T : H₁ →L[ℝ] H₂) (ν : ℝ) (x : H₁) :
    normalOpPow T ν x = ((normalOp T) ^ ν) x := by rfl

/-- Continuous functional calculus representation of `normalOpPow T ν`. -/
theorem normalOpPow_eq_cfc (T : H₁ →L[ℝ] H₂) (ν : ℝ) :
    normalOpPow T ν = cfc (fun t : ℝ ↦ t ^ ν) (normalOp T) :=
  CFC.rpow_eq_cfc_real (nonneg_normalOp T)

/-- Self-adjointness of `normalOpPow T ν`. -/
theorem isSelfAdjoint_normalOpPow (T : H₁ →L[ℝ] H₂) (ν : ℝ) :
    IsSelfAdjoint (normalOpPow T ν) := by rw [normalOpPow_eq_cfc]; exact cfc_predicate _ _

/-- Nonnegativity of `normalOpPow T ν` in the operator order. -/
theorem nonneg_normalOpPow (T : H₁ →L[ℝ] H₂) (ν : ℝ) : 0 ≤ normalOpPow T ν := CFC.rpow_nonneg

/-- `normalOpPow T 1 = normalOp T`. -/
theorem normalOpPow_one (T : H₁ →L[ℝ] H₂) : normalOpPow T 1 = normalOp T :=
  CFC.rpow_one (normalOp T) (nonneg_normalOp T)

/-- Exponent addition law `normalOpPow T ν₁ * normalOpPow T ν₂ = normalOpPow T (ν₁ + ν₂)`
for `ν₁, ν₂ > 0`. -/
theorem normalOpPow_add (T : H₁ →L[ℝ] H₂) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    normalOpPow T ν₁ * normalOpPow T ν₂ = normalOpPow T (ν₁ + ν₂) := by
  have hc₁ : ContinuousOn (fun t : ℝ ↦ t ^ ν₁) (spectrum ℝ (normalOp T)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν₁.le
  have hc₂ : ContinuousOn (fun t : ℝ ↦ t ^ ν₂) (spectrum ℝ (normalOp T)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν₂.le
  rw [normalOpPow_eq_cfc, normalOpPow_eq_cfc, normalOpPow_eq_cfc,
    ← cfc_mul _ _ (normalOp T) hc₁ hc₂]
  exact cfc_congr fun t ht ↦
    (Real.rpow_add' (spectrum_normalOp_nonneg T ht) (by positivity)).symm

/-- Isometric identity `‖T x‖ = ‖normalOpPow T (1 / 2) x‖`. -/
theorem norm_apply_eq_norm_normalOpPow_half (T : H₁ →L[ℝ] H₂) (x : H₁) :
    ‖T x‖ = ‖normalOpPow T (1 / 2) x‖ := by
  have hmul : normalOpPow T (1 / 2) * normalOpPow T (1 / 2) = normalOp T := by
    rw [normalOpPow_add T (by norm_num) (by norm_num), add_halves, normalOpPow_one]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  calc ‖T x‖ ^ 2 = ⟪x, (normalOpPow T (1 / 2) * normalOpPow T (1 / 2)) x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, hmul, ← ContinuousLinearMap.adjoint_inner_right,
          normalOp_apply]
    _ = ‖normalOpPow T (1 / 2) x‖ ^ 2 := by
        change ⟪x, normalOpPow T (1 / 2) (normalOpPow T (1 / 2) x)⟫_ℝ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_normalOpPow T _).adjoint_eq,
          real_inner_self_eq_norm_sq]

private theorem div_add_mul_rpow_le {t α ν : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) : (α / (t + α)) * t ^ ν ≤ α ^ ν := by
  have hta : 0 < t + α := by linarith
  have hprod : t ^ ν * α ^ (1 - ν) ≤ t + α :=
    (mul_le_mul (Real.rpow_le_rpow ht (le_add_of_nonneg_right hα.le) hν₀.le)
      (Real.rpow_le_rpow hα.le (le_add_of_nonneg_left ht) (sub_nonneg.mpr hν₁))
      (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hta.le _)).trans_eq
      (by rw [← Real.rpow_add hta, add_sub_cancel, Real.rpow_one])
  have hmul := mul_le_mul_of_nonneg_left hprod (Real.rpow_pos_of_pos hα ν).le
  rw [show α ^ ν * (t ^ ν * α ^ (1 - ν)) = α * t ^ ν by
    rw [mul_left_comm, ← Real.rpow_add hα, add_sub_cancel, Real.rpow_one, mul_comm]] at hmul
  rwa [div_mul_eq_mul_div, div_le_iff₀ hta]

private theorem opNorm_cfc_div_add_mul_rpow_le (T : H₁ →L[ℝ] H₂) {α s : ℝ}
    (hα : 0 < α) (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    ‖cfc (fun t : ℝ ↦ (α / (t + α)) * t ^ s) (normalOp T)‖ ≤ α ^ s := by
  refine norm_cfc_le (Real.rpow_nonneg hα.le s) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_normalOp_nonneg T ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_add_mul_rpow_le ht0 hα hs₀ hs₁

/-- Exact-data Tikhonov bias bound `‖tikhonovSolution T α (T x†) - x†‖ ≤ α ^ ν * ρ` under the
source condition `x† = normalOpPow T ν w` with `‖w‖ ≤ ρ` and `0 < ν ≤ 1`. -/
theorem norm_tikhonovSolution_exact_sub_le (T : H₁ →L[ℝ] H₂) {α ν ρ : ℝ}
    (hα : 0 < α) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) {w x_exact : H₁}
    (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w) :
    ‖tikhonovSolution T α (T x_exact) - x_exact‖ ≤ α ^ ν * ρ := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ α / (t + α)) (spectrum ℝ (normalOp T)) :=
    continuousOn_const.div₀ (by fun_prop) fun t ht ↦ by linarith [spectrum_normalOp_nonneg T ht]
  rw [tikhonovSolution_exact_sub T hα x_exact, hsrc, normalOpPow_eq_cfc, ← mul_apply_eq_comp,
    ← cfc_mul (fun t : ℝ ↦ α / (t + α)) (fun t : ℝ ↦ t ^ ν) (normalOp T) hc1
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν₀.le), norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul (opNorm_cfc_div_add_mul_rpow_le T hα hν₀ hν₁) hw (norm_nonneg w)
      (Real.rpow_nonneg hα.le ν))

private theorem rpow_ratio_mul_eq {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ p * b = b ^ (1 - p) * a ^ p := by
  rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le, mul_assoc,
    show b ^ (-p) * b = b ^ (1 - p) by
      nth_rw 2 [← Real.rpow_one b]; rw [← Real.rpow_add hb, sub_eq_neg_add], mul_comm]

private theorem rpow_ratio_mul_rho {δ ρ p : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hp : 0 < p) :
    (δ / ρ) ^ (2 * p / (2 * p + 1)) * ρ =
      ρ ^ (1 / (2 * p + 1)) * δ ^ (2 * p / (2 * p + 1)) := by
  have hden : 2 * p + 1 ≠ 0 := by positivity
  rw [rpow_ratio_mul_eq hδ hρ]; congr 2; field_simp; ring

private theorem rpow_inv_ratio_mul_delta {ρ δ p : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hp : 0 < p) :
    (ρ / δ) ^ (1 / (2 * p + 1)) * δ =
      ρ ^ (1 / (2 * p + 1)) * δ ^ (2 * p / (2 * p + 1)) := by
  have hden : 2 * p + 1 ≠ 0 := by positivity
  rw [rpow_ratio_mul_eq hρ hδ, mul_comm]; congr 2; field_simp; ring

/-- General Hölder convergence rate for Tikhonov regularization when
`c₁ * (δ / ρ) ^ (2 / (2 * ν + 1)) ≤ α ≤ c₂ * (δ / ρ) ^ (2 / (2 * ν + 1))`. -/
theorem tikhonov_sourceCondition_holderRate_of_bounds (T : H₁ →L[ℝ] H₂)
    {ν ρ δ α c₁ c₂ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hc₁ : 0 < c₁)
    (hα_lo : c₁ * (δ / ρ) ^ (2 / (2 * ν + 1)) ≤ α)
    (hα_hi : α ≤ c₂ * (δ / ρ) ^ (2 / (2 * ν + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖tikhonovSolution T α yδ - x_exact‖ ≤
      (c₂ ^ ν + 1 / (2 * Real.sqrt c₁)) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  have hpow_pos : 0 < (δ / ρ) ^ (2 / (2 * ν + 1)) := Real.rpow_pos_of_pos (div_pos hδ hρ) _
  have hα_pos : 0 < α := lt_of_lt_of_le (mul_pos hc₁ hpow_pos) hα_lo
  have hc₂ : 0 < c₂ := by nlinarith
  have hdecomp : ‖tikhonovSolution T α yδ - x_exact‖ ≤
      ‖tikhonovSolution T α (T x_exact) - x_exact‖ + ‖tikhonovOp T α (yδ - T x_exact)‖ :=
    (congrArg norm (by simp only [tikhonovSolution_def, map_sub]; abel)).trans_le
      (norm_add_le _ _)
  have hbias_α : α ^ ν ≤ c₂ ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1)) :=
    (Real.rpow_le_rpow hα_pos.le hα_hi hν₀.le).trans_eq (by
      rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg (div_pos hδ hρ).le _),
        ← Real.rpow_mul (div_pos hδ hρ).le,
        show (2 / (2 * ν + 1)) * ν = 2 * ν / (2 * ν + 1) by ring])
  have hbias : ‖tikhonovSolution T α (T x_exact) - x_exact‖ ≤
      c₂ ^ ν * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) :=
    (norm_tikhonovSolution_exact_sub_le T hα_pos hν₀ hν₁ hw hsrc).trans
      ((mul_le_mul_of_nonneg_right hbias_α hρ.le).trans_eq
        (by rw [mul_assoc, rpow_ratio_mul_rho hδ hρ hν₀, mul_assoc]))
  have hsqrt_lo : Real.sqrt c₁ * (δ / ρ) ^ (1 / (2 * ν + 1)) ≤ Real.sqrt α :=
    (Real.sqrt_le_sqrt hα_lo).trans_eq' (by
      rw [Real.sqrt_mul hc₁.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (div_pos hδ hρ).le,
        show (2 / (2 * ν + 1)) * (1 / 2) = 1 / (2 * ν + 1) by ring])
  have hinv_le : 1 / (2 * Real.sqrt α) ≤
      (1 / (2 * Real.sqrt c₁)) * (ρ / δ) ^ (1 / (2 * ν + 1)) :=
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hsqrt_lo zero_le_two)).trans_eq (by
      rw [one_div, mul_inv, mul_inv, ← Real.inv_rpow (div_pos hδ hρ).le, inv_div]; ring)
  have hnoise : ‖tikhonovOp T α (yδ - T x_exact)‖ ≤
      (1 / (2 * Real.sqrt c₁)) * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (opNorm_tikhonovOp_le T hα_pos) hyδ (norm_nonneg _) (by positivity))).trans
      ((mul_le_mul_of_nonneg_right hinv_le hδ.le).trans_eq
        (by rw [mul_assoc, rpow_inv_ratio_mul_delta hρ hδ hν₀, mul_assoc]))
  linarith

/-- Optimal Hölder convergence rate `O(ρ^(1/(2ν+1)) δ^(2ν/(2ν+1)))` for Tikhonov regularization
under the source condition `x† = normalOpPow T ν w` (`0 < ν ≤ 1`) with
`α = (δ / ρ) ^ (2 / (2 * ν + 1))`. -/
theorem tikhonov_sourceCondition_holderRate (T : H₁ →L[ℝ] H₂)
    {ν ρ δ α : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hα : α = (δ / ρ) ^ (2 / (2 * ν + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖tikhonovSolution T α yδ - x_exact‖ ≤
      (3 / 2 : ℝ) * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  subst hα
  have hgen := tikhonov_sourceCondition_holderRate_of_bounds (T := T) (c₁ := 1) (c₂ := 1)
    hν₀ hν₁ hρ hδ zero_lt_one (by rw [one_mul]) (by rw [one_mul]) hw hsrc hyδ
  rwa [show (1 : ℝ) ^ ν + 1 / (2 * Real.sqrt 1) = 3 / 2 by norm_num] at hgen

end HolderRates

/-! ### 3. Saturation at `ν = 1` -/

section Saturation

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Tikhonov convergence rate `O(ρ^(1/3) δ^(2/3))` at the saturation exponent `ν = 1`. -/
theorem tikhonov_saturation_twoThirds (T : H₁ →L[ℝ] H₂)
    {ρ δ α : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hα : α = (δ / ρ) ^ (2 / 3 : ℝ))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T 1 w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖tikhonovSolution T α yδ - x_exact‖ ≤
      (3 / 2 : ℝ) * ρ ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
  have hα' : α = (δ / ρ) ^ (2 / (2 * (1 : ℝ) + 1)) := by norm_num [hα]
  have hgen := tikhonov_sourceCondition_holderRate T zero_lt_one le_rfl hρ hδ hα' hw hsrc hyδ
  rwa [show (1 : ℝ) / (2 * (1 : ℝ) + 1) = 1 / 3 by norm_num,
    show 2 * (1 : ℝ) / (2 * (1 : ℝ) + 1) = 2 / 3 by norm_num] at hgen

/-- Universal exact-data saturation lower bound:
`(‖x†‖ / (‖T‖ ^ 2 + α)) * α ≤ ‖tikhonovSolution T α (T x†) - x†‖` for any `x† : H₁` and `α > 0`.
-/
theorem tikhonov_exact_sub_norm_ge (T : H₁ →L[ℝ] H₂) (x_exact : H₁) {α : ℝ} (hα : 0 < α) :
    (‖x_exact‖ / (‖T‖ ^ 2 + α)) * α ≤ ‖tikhonovSolution T α (T x_exact) - x_exact‖ := by
  set xα := tikhonovSolution T α (T x_exact)
  have hnorm_eq : (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) (x_exact - xα) = α • x_exact := by
    rw [map_sub, normalOp_add_smul_tikhonovSolution T hα (T x_exact)]
    simp only [add_apply, normalOp_apply, smul_apply, one_apply_eq_self]; abel
  have hop_norm : ‖normalOp T + α • (1 : H₁ →L[ℝ] H₁)‖ ≤ ‖T‖ ^ 2 + α :=
    (norm_add_le _ _).trans (add_le_add (opNorm_normalOp T).le
      ((norm_smul α (1 : H₁ →L[ℝ] H₁)).trans_le (by
        rw [Real.norm_of_nonneg hα.le]
        exact mul_le_of_le_one_right hα.le ContinuousLinearMap.norm_id_le)))
  have hmul : α * ‖x_exact‖ ≤ (‖T‖ ^ 2 + α) * ‖xα - x_exact‖ := by
    calc α * ‖x_exact‖ = ‖(normalOp T + α • (1 : H₁ →L[ℝ] H₁)) (x_exact - xα)‖ := by
          rw [hnorm_eq, norm_smul, Real.norm_of_nonneg hα.le]
      _ ≤ (‖T‖ ^ 2 + α) * ‖xα - x_exact‖ := norm_sub_rev x_exact xα ▸
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hop_norm (norm_nonneg _))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

/-- Saturation corollary: if `‖tikhonovSolution T α (T x†) - x†‖ = o(α)` as `α → 0⁺`, then
necessarily `x† = 0`. -/
theorem eq_zero_of_tikhonov_exact_sub_littleO (T : H₁ →L[ℝ] H₂) (x_exact : H₁)
    (h : Tendsto (fun α : ℝ ↦ ‖tikhonovSolution T α (T x_exact) - x_exact‖ / α)
      (𝓝[>] 0) (𝓝 0)) :
    x_exact = 0 := by
  have hle : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ‖x_exact‖ ≤ (‖T‖ ^ 2 + α) * (‖tikhonovSolution T α (T x_exact) - x_exact‖ / α) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hge := tikhonov_exact_sub_norm_ge T x_exact hα
    have hden : 0 < ‖T‖ ^ 2 + α := by positivity
    calc ‖x_exact‖ = ((‖x_exact‖ / (‖T‖ ^ 2 + α)) * α) * ((‖T‖ ^ 2 + α) / α) := by
          field_simp [hden.ne', hα.ne']
      _ ≤ ‖tikhonovSolution T α (T x_exact) - x_exact‖ * ((‖T‖ ^ 2 + α) / α) := by gcongr
      _ = (‖T‖ ^ 2 + α) * (‖tikhonovSolution T α (T x_exact) - x_exact‖ / α) := by ring
  have hlim : Tendsto
      (fun α : ℝ ↦ (‖T‖ ^ 2 + α) * (‖tikhonovSolution T α (T x_exact) - x_exact‖ / α))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add tendsto_id)).mul h
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle)
    (norm_nonneg x_exact))

private theorem norm_le_max_add_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ z : E) : ‖e₀‖ ≤ max ‖e₀ + z‖ ‖e₀ - z‖ ∧ ‖z‖ ≤ max ‖e₀ + z‖ ‖e₀ - z‖ := by
  have h1 : ‖e₀ + z‖ + ‖e₀ - z‖ ≤ 2 * max ‖e₀ + z‖ ‖e₀ - z‖ := by
    linarith [le_max_left ‖e₀ + z‖ ‖e₀ - z‖, le_max_right ‖e₀ + z‖ ‖e₀ - z‖]
  have he₀ : 2 * ‖e₀‖ ≤ ‖e₀ + z‖ + ‖e₀ - z‖ := by
    have h := norm_add_le (e₀ + z) (e₀ - z)
    rwa [show (e₀ + z) + (e₀ - z) = (2 : ℝ) • e₀ by module,
      norm_smul, Real.norm_of_nonneg zero_le_two] at h
  have hz : 2 * ‖z‖ ≤ ‖e₀ + z‖ + ‖e₀ - z‖ := by
    have h := norm_sub_le (e₀ + z) (e₀ - z)
    rwa [show (e₀ + z) - (e₀ - z) = (2 : ℝ) • z by module,
      norm_smul, Real.norm_of_nonneg zero_le_two] at h
  exact ⟨by linarith, by linarith⟩

/-- Worst-case noisy lower bound demonstrating that `O(δ^(2/3))` cannot be beaten: if `α > 0`
admits a unit vector `v` with `normalOp T v = α • v`, then for every `x† : H₁` and `δ ≥ 0` there
exists `yδ` with `‖yδ - T x†‖ ≤ δ` and
`‖tikhonovSolution T α yδ - x†‖ ≥ (‖x†‖ / (4 * (‖T‖ ^ 2 + α))) ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ)`.
-/
theorem tikhonov_worstCase_noisy_lowerBound (T : H₁ →L[ℝ] H₂) (x_exact : H₁)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) {v : H₁}
    (hv_norm : ‖v‖ = 1) (hv_eig : normalOp T v = α • v) :
    ∃ yδ : H₂, ‖yδ - T x_exact‖ ≤ δ ∧
      (‖x_exact‖ / (4 * (‖T‖ ^ 2 + α))) ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) ≤
        ‖tikhonovSolution T α yδ - x_exact‖ := by
  have hTv_sq : ‖T v‖ ^ 2 = α := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      ← normalOp_apply, hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]; ring
  have hv_eq : (2 * α) • v = (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) v := by
    simp only [add_apply, hv_eig, smul_apply, one_apply_eq_self, two_mul, add_smul]
  have hR_v : tikhonovResolvent T α v = (2 * α)⁻¹ • v := by
    calc tikhonovResolvent T α v
        = tikhonovResolvent T α (((2 * α)⁻¹ * (2 * α)) • v) := by
          rw [inv_mul_cancel₀ (by positivity), one_smul]
      _ = (2 * α)⁻¹ • (tikhonovResolvent T α * (normalOp T + α • (1 : H₁ →L[ℝ] H₁))) v := by
          rw [← smul_smul, hv_eq, map_smul]; rfl
      _ = (2 * α)⁻¹ • v := by rw [tikhonovResolvent_mul_eq_one T hα, one_apply_eq_self]
  let u : H₂ := (δ / Real.sqrt α) • T v
  have hu_norm : ‖u‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_sq (norm_nonneg (T v)),
      hTv_sq, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hα).ne']
  have hTu : tikhonovOp T α u = (δ / (2 * Real.sqrt α)) • v := by
    simp only [u, tikhonovOp_apply, map_smul, ← normalOp_apply, hv_eig, hR_v, smul_smul]
    congr 1; field_simp
  set e₀ : H₁ := tikhonovSolution T α (T x_exact) - x_exact
  set z : H₁ := tikhonovOp T α u
  have hz_norm : ‖z‖ = δ / (2 * Real.sqrt α) := by
    rw [hTu, norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
  rcases norm_le_max_add_sub e₀ z with ⟨he₀_max, hz_max⟩
  obtain ⟨yδ, hyδ, hM_eq⟩ : ∃ yδ : H₂, ‖yδ - T x_exact‖ ≤ δ ∧
      ‖tikhonovSolution T α yδ - x_exact‖ = max ‖e₀ + z‖ ‖e₀ - z‖ := by
    rcases le_total ‖e₀ - z‖ ‖e₀ + z‖ with hle | hle
    · exact ⟨T x_exact + u, by simp [hu_norm], by
        rw [show tikhonovSolution T α (T x_exact + u) - x_exact = e₀ + z by
          simp only [tikhonovSolution_def, map_add, e₀, z]; abel, max_eq_left hle]⟩
    · exact ⟨T x_exact - u, by simp [norm_neg, hu_norm], by
        rw [show tikhonovSolution T α (T x_exact - u) - x_exact = e₀ - z by
          simp only [tikhonovSolution_def, map_sub, e₀, z]; abel, max_eq_right hle]⟩
  refine ⟨yδ, hyδ, ?_⟩
  set M := ‖tikhonovSolution T α yδ - x_exact‖
  set C := ‖x_exact‖ / (‖T‖ ^ 2 + α)
  have hM_rpow : M ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) = M := by
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num),
      show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  have hprod_le : (C * α) ^ (1 / 3 : ℝ) * (δ / (2 * Real.sqrt α)) ^ (2 / 3 : ℝ) ≤ M :=
    (mul_le_mul (Real.rpow_le_rpow (by positivity)
        ((tikhonov_exact_sub_norm_ge T x_exact hα).trans (hM_eq ▸ he₀_max)) (by norm_num))
      (Real.rpow_le_rpow (by positivity) (hz_norm ▸ (hM_eq ▸ hz_max)) (by norm_num))
      (by positivity) (by positivity)).trans_eq hM_rpow
  have hdz_sq : (δ / (2 * Real.sqrt α)) ^ (2 / 3 : ℝ) = (δ ^ 2 / (4 * α)) ^ (1 / 3 : ℝ) := by
    rw [show (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) by norm_num,
      Real.rpow_natCast_mul (by positivity), div_pow, mul_pow, Real.sq_sqrt hα.le]; norm_num
  have hinner : C * α * (δ ^ 2 / (4 * α)) = (‖x_exact‖ / (4 * (‖T‖ ^ 2 + α))) * δ ^ 2 := by
    simp only [C]; field_simp [hα.ne']
  rwa [hdz_sq, ← Real.mul_rpow (by positivity) (by positivity), hinner,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hδ,
    show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at hprod_le

end Saturation

/-! ### 4. Morozov Discrepancy Principle -/

section Morozov

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Existence of a Morozov discrepancy parameter `α > 0` solving
`‖T (tikhonovSolution T α yδ) - yδ‖ = τ * δ` whenever `τ > 1`, `δ > 0`, `‖yδ - T x†‖ ≤ δ`,
and `‖yδ‖ > τ * δ`. -/
theorem exists_morozov_param (T : H₁ →L[ℝ] H₂) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ)
    {x_exact : H₁} {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) (hnorm : τ * δ < ‖yδ‖) :
    ∃ α : ℝ, 0 < α ∧ ‖T (tikhonovSolution T α yδ) - yδ‖ = τ * δ := by
  let φ : ℝ → ℝ := fun α ↦ ‖T (tikhonovSolution T α yδ) - yδ‖
  have hden1_pos : 0 < ‖x_exact‖ ^ 2 + 1 := by positivity
  let α₁ : ℝ := ((τ ^ 2 - 1) * δ ^ 2) / (‖x_exact‖ ^ 2 + 1)
  have hα₁_pos : 0 < α₁ :=
    div_pos (mul_pos (by nlinarith : 0 < τ ^ 2 - 1) (sq_pos_of_pos hδ)) hden1_pos
  have hadj : ‖T.adjoint yδ‖ ≤ ‖T‖ * ‖yδ‖ := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T]
    exact T.adjoint.le_opNorm yδ
  have hφ₁ : φ α₁ ≤ τ * δ := by
    have hopt := tikhonovFunctional_tikhonovSolution_le T hα₁_pos yδ x_exact
    rw [tikhonovFunctional_apply, tikhonovFunctional_apply] at hopt
    have hres_sq : ‖T x_exact - yδ‖ ^ 2 ≤ δ ^ 2 :=
      norm_sub_rev (T x_exact) yδ ▸ pow_le_pow_left₀ (norm_nonneg _) hyδ 2
    have hpen : α₁ * ‖x_exact‖ ^ 2 ≤ (τ ^ 2 - 1) * δ ^ 2 := by
      have hnum : 0 ≤ (τ ^ 2 - 1) * δ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg δ)
      dsimp only [α₁]; rw [div_mul_eq_mul_div, div_le_iff₀ hden1_pos]
      exact mul_le_mul_of_nonneg_left (by linarith) hnum
    have hα_nn : 0 ≤ α₁ * ‖tikhonovSolution T α₁ yδ‖ ^ 2 := by positivity
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖T (tikhonovSolution T α₁ yδ) - yδ‖ ^ 2 ≤ (τ * δ) ^ 2
    linarith [show (τ * δ) ^ 2 = δ ^ 2 + (τ ^ 2 - 1) * δ ^ 2 by ring]
  let η : ℝ := ‖yδ‖ - τ * δ
  have hη_pos : 0 < η := sub_pos.mpr hnorm
  let α₂ : ℝ := max α₁ ((‖T‖ ^ 2 * ‖yδ‖) / η)
  have hα₁₂ : α₁ ≤ α₂ := le_max_left _ _
  have hα₂_pos : 0 < α₂ := lt_of_lt_of_le hα₁_pos hα₁₂
  have hφ₂ : τ * δ ≤ φ α₂ := by
    have hR : ‖tikhonovResolvent T α₂ (T.adjoint yδ)‖ ≤ α₂⁻¹ * (‖T‖ * ‖yδ‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (opNorm_tikhonovResolvent_le T hα₂_pos) hadj (norm_nonneg _) (by positivity))
    have hTx : ‖T (tikhonovSolution T α₂ yδ)‖ ≤ (‖T‖ ^ 2 * ‖yδ‖) / α₂ :=
      (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hR (norm_nonneg T)).trans_eq (by ring))
    have hdiv_le : (‖T‖ ^ 2 * ‖yδ‖) / α₂ ≤ η := (div_le_iff₀ hα₂_pos).mpr
      ((div_le_iff₀ hη_pos).mp (le_max_right α₁ ((‖T‖ ^ 2 * ‖yδ‖) / η)) |>.trans_eq
        (mul_comm _ _))
    linarith [show ‖yδ‖ - ‖T (tikhonovSolution T α₂ yδ)‖ ≤ φ α₂ by
      dsimp only [φ]; rw [norm_sub_rev _ yδ]; exact norm_sub_norm_le yδ _]
  have hcont : ContinuousOn φ (Set.Icc α₁ α₂) := by
    refine ((T.continuous.continuousOn.comp (Metric.continuousOn_iff.mpr fun α hα ε hε ↦ ?_)
      (Set.mapsTo_univ _ _)).sub continuousOn_const).norm
    have hα_pos : 0 < α := lt_of_lt_of_le hα₁_pos hα.1
    let L : ℝ := α₁⁻¹ * α₁⁻¹ * (‖T‖ * ‖yδ‖)
    refine ⟨ε / (L + 1), by positivity, fun β hβ hdist ↦ ?_⟩
    have hβ_pos : 0 < β := lt_of_lt_of_le hα₁_pos hβ.1
    have hop : ‖tikhonovResolvent T β * tikhonovResolvent T α‖ ≤ α₁⁻¹ * α₁⁻¹ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((opNorm_tikhonovResolvent_le T hβ_pos).trans (inv_anti₀ hα₁_pos hβ.1))
        ((opNorm_tikhonovResolvent_le T hα_pos).trans (inv_anti₀ hα₁_pos hα.1))
        (norm_nonneg _) (by positivity))
    have hdiff : ‖tikhonovSolution T β yδ - tikhonovSolution T α yδ‖ ≤ L * dist β α := by
      rw [tikhonovSolution_eq, tikhonovSolution_eq, ← sub_apply,
        tikhonovResolvent_sub_tikhonovResolvent T hβ_pos hα_pos]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hop (abs_nonneg _)) hadj
        (norm_nonneg _) (by positivity)).trans_eq (by rw [Real.dist_eq]; dsimp only [L]; ring)
    rw [dist_eq_norm]
    exact (hdiff.trans (mul_le_mul_of_nonneg_right (lt_add_one L).le dist_nonneg)).trans_lt
      ((mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity)))
  rcases intermediate_value_Icc hα₁₂ hcont ⟨hφ₁, hφ₂⟩ with ⟨α, hα_mem, hα_eq⟩
  exact ⟨α, lt_of_lt_of_le hα₁_pos hα_mem.1, hα_eq⟩

private theorem scalar_rpow_young_le (t s p : ℝ) (ht : 0 ≤ t) (hs : 0 < s)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    t ^ p ≤ p * s ^ (p - 1) * t + (1 - p) * s ^ p := by
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
  · simp
  have h1mp : 0 < 1 - p := sub_pos.mpr hp_lt
  have hgm := @Real.geom_mean_le_arith_mean2_weighted p (1 - p) (s ^ (p - 1) * t) (s ^ p)
    hp₀.le h1mp.le (mul_nonneg (Real.rpow_nonneg hs.le _) ht)
    (Real.rpow_nonneg hs.le p) (add_sub_cancel p 1)
  have hlhs : (s ^ (p - 1) * t) ^ p * (s ^ p) ^ (1 - p) = t ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) ht, ← Real.rpow_mul hs.le,
      ← Real.rpow_mul hs.le, mul_right_comm, ← Real.rpow_add hs,
      show (p - 1) * p + p * (1 - p) = 0 by ring, Real.rpow_zero, one_mul]
  linarith

/-- Operator interpolation inequality
`‖normalOpPow T ν e‖ ≤ ‖T e‖ ^ (2 * ν) * ‖e‖ ^ (1 - 2 * ν)` for `0 < ν ≤ 1 / 2`. -/
theorem norm_normalOpPow_le_interpolation (T : H₁ →L[ℝ] H₂) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (e : H₁) :
    ‖normalOpPow T ν e‖ ≤ ‖T e‖ ^ (2 * ν) * ‖e‖ ^ (1 - 2 * ν) := by
  have hsaA := isSelfAdjoint_normalOp T
  have he_sq : ‖normalOpPow T ν e‖ ^ 2 = ⟪normalOpPow T (2 * ν) e, e⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
      (isSelfAdjoint_normalOpPow T ν).adjoint_eq]
    change ⟪(normalOpPow T ν * normalOpPow T ν) e, e⟫_ℝ = _
    rw [normalOpPow_add T hν₀ hν₀, two_mul]
  have hTe_sq : ‖T e‖ ^ 2 = ⟪normalOp T e, e⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]; rfl
  have hyoung : ∀ s : ℝ, 0 < s → ‖normalOpPow T ν e‖ ^ 2 ≤
      (2 * ν) * s ^ (2 * ν - 1) * ‖T e‖ ^ 2 + (1 - 2 * ν) * s ^ (2 * ν) * ‖e‖ ^ 2 := by
    intro s hs
    have hop_cfc : normalOpPow T (2 * ν) ≤
        algebraMap ℝ (H₁ →L[ℝ] H₁) ((1 - 2 * ν) * s ^ (2 * ν)) +
          ((2 * ν) * s ^ (2 * ν - 1)) • normalOp T := by
      have hle := cfc_mono (f := fun t : ℝ ↦ t ^ (2 * ν))
        (g := fun t : ℝ ↦ (1 - 2 * ν) * s ^ (2 * ν) + ((2 * ν) * s ^ (2 * ν - 1)) * t)
        (fun t ht ↦ by
          linarith [scalar_rpow_young_le t s (2 * ν)
            (spectrum_normalOp_nonneg T ht) hs (by positivity) (by linarith)])
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)) (by fun_prop)
      rw [← normalOpPow_eq_cfc, cfc_const_add _ _ (normalOp T) (by fun_prop) hsaA,
        cfc_const_mul _ (fun t : ℝ ↦ t) (normalOp T) continuousOn_id,
        ← normalOp_eq_cfc_id T] at hle
      exact hle
    have hnn := (ContinuousLinearMap.le_def.mp hop_cfc).2 e
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply,
      add_apply, smul_apply, Algebra.algebraMap_eq_smul_one, one_apply_eq_self, inner_sub_left,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnn
    rw [← hTe_sq, ← he_sq] at hnn; linarith
  by_cases he : e = 0
  · subst he; rw [map_zero, norm_zero]; positivity
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  by_cases hTe : T e = 0
  · have hv0 : normalOpPow T ν e = 0 := by
      by_contra hne
      let s : ℝ := (‖normalOpPow T ν e‖ ^ 2 / (2 * ‖e‖ ^ 2)) ^ (1 / (2 * ν))
      have hy := hyoung s (Real.rpow_pos_of_pos (by positivity) _)
      have hs2ν : s ^ (2 * ν) = ‖normalOpPow T ν e‖ ^ 2 / (2 * ‖e‖ ^ 2) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
      rw [hTe, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, hs2ν] at hy
      have hhalf : (1 - 2 * ν) * (‖normalOpPow T ν e‖ ^ 2 / (2 * ‖e‖ ^ 2)) * ‖e‖ ^ 2 ≤
          ‖normalOpPow T ν e‖ ^ 2 / 2 := by
        rw [mul_assoc (1 - 2 * ν), show (‖normalOpPow T ν e‖ ^ 2 / (2 * ‖e‖ ^ 2)) * ‖e‖ ^ 2 =
          ‖normalOpPow T ν e‖ ^ 2 / 2 by field_simp [he_pos.ne']]
        exact mul_le_of_le_one_left (by positivity) (by linarith)
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]
    rw [hv0, norm_zero]; positivity
  have hTe_pos : 0 < ‖T e‖ := norm_pos_iff.mpr hTe
  let s : ℝ := ‖T e‖ ^ 2 / ‖e‖ ^ 2
  have hs_pos : 0 < s := div_pos (sq_pos_of_pos hTe_pos) (sq_pos_of_pos he_pos)
  have hy := hyoung s hs_pos
  have hsum : (2 * ν) * s ^ (2 * ν - 1) * ‖T e‖ ^ 2 + (1 - 2 * ν) * s ^ (2 * ν) * ‖e‖ ^ 2 =
      (‖T e‖ ^ (2 * ν) * ‖e‖ ^ (1 - 2 * ν)) ^ 2 := by
    have h1 : s ^ (2 * ν - 1) * ‖T e‖ ^ 2 = s ^ (2 * ν) * ‖e‖ ^ 2 := by
      rw [show 2 * ν - 1 = 2 * ν + (-1) by ring, Real.rpow_add hs_pos, Real.rpow_neg_one]
      simp only [s]; field_simp
    rw [mul_assoc (2 * ν), h1, show (2 * ν) * (s ^ (2 * ν) * ‖e‖ ^ 2) +
      (1 - 2 * ν) * s ^ (2 * ν) * ‖e‖ ^ 2 = s ^ (2 * ν) * ‖e‖ ^ 2 by ring,
      rpow_ratio_mul_eq (sq_pos_of_pos hTe_pos) (sq_pos_of_pos he_pos), mul_comm]
    simp only [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hTe_pos.le,
      ← Real.rpow_mul he_pos.le, Real.mul_rpow (Real.rpow_nonneg hTe_pos.le _)
        (Real.rpow_nonneg he_pos.le _)]
    congr 2 <;> ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hy.trans_eq hsum)

/-- Lower bound `((τ - 1) * δ / ρ) ^ (2 / (2 * ν + 1)) ≤ α` on the Morozov regularization
parameter for `0 < ν ≤ 1 / 2`. -/
theorem morozov_param_lower_bound (T : H₁ →L[ℝ] H₂) {ν τ ρ δ α : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hτ : 1 < τ) (hρ : 0 < ρ) (hδ : 0 < δ) (hα : 0 < α)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ)
    (hmor : ‖T (tikhonovSolution T α yδ) - yδ‖ = τ * δ) :
    ((τ - 1) * δ / ρ) ^ (2 / (2 * ν + 1)) ≤ α := by
  let u : H₂ := yδ - T x_exact
  have hsplit : T (tikhonovSolution T α yδ) - yδ =
      T (tikhonovSolution T α (T x_exact) - x_exact) + (T (tikhonovSolution T α u) - u) := by
    rw [show tikhonovSolution T α yδ =
        tikhonovSolution T α (T x_exact) + tikhonovSolution T α u by
      simp only [tikhonovSolution_def, u, ← map_add, add_sub_cancel], map_add, map_sub]
    simp only [u]; abel
  have hterm1 : ‖T (tikhonovSolution T α (T x_exact) - x_exact)‖ ≤ α ^ (ν + 1 / 2) * ρ := by
    rw [norm_apply_eq_norm_normalOpPow_half, tikhonovSolution_exact_sub T hα x_exact,
      map_neg, norm_neg, hsrc, normalOpPow_eq_cfc, normalOpPow_eq_cfc]
    have hc2 : ContinuousOn (fun t : ℝ ↦ α / (t + α)) (spectrum ℝ (normalOp T)) :=
      continuousOn_const.div₀ (by fun_prop) fun t ht ↦ by linarith [spectrum_normalOp_nonneg T ht]
    rw [show (cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (normalOp T))
        ((cfc (fun t : ℝ ↦ α / (t + α)) (normalOp T))
          ((cfc (fun t : ℝ ↦ t ^ ν) (normalOp T)) w)) =
        cfc (fun t : ℝ ↦ (α / (t + α)) * t ^ (ν + 1 / 2)) (normalOp T) w by
      change (cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (normalOp T) *
        (cfc (fun t : ℝ ↦ α / (t + α)) (normalOp T) *
          cfc (fun t : ℝ ↦ t ^ ν) (normalOp T))) w = _
      rw [← cfc_mul (fun t : ℝ ↦ α / (t + α)) (fun t : ℝ ↦ t ^ ν) (normalOp T) hc2
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν₀.le),
        ← cfc_mul (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (fun t : ℝ ↦ (α / (t + α)) * t ^ ν)
          (normalOp T) (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
          (hc2.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν₀.le))]
      congr 1; refine cfc_congr fun t ht ↦ ?_
      rw [Real.rpow_add' (spectrum_normalOp_nonneg T ht) (by positivity)]; ring]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul (opNorm_cfc_div_add_mul_rpow_le T hα (by positivity) (by linarith))
        hw (norm_nonneg w) (Real.rpow_nonneg hα.le _))
  have hterm2 : ‖T (tikhonovSolution T α u) - u‖ ≤ δ := by
    have hopt := tikhonovFunctional_tikhonovSolution_le T hα u 0
    rw [tikhonovFunctional_apply, tikhonovFunctional_apply, map_zero, zero_sub, norm_neg,
      norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hopt
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [mul_nonneg hα.le (sq_nonneg ‖tikhonovSolution T α u‖)])).trans hyδ
  have htri : τ * δ ≤ α ^ (ν + 1 / 2) * ρ + δ :=
    hmor.symm.trans_le ((hsplit ▸ norm_add_le _ _).trans (add_le_add hterm1 hterm2))
  have hdiv : (τ - 1) * δ / ρ ≤ α ^ ((2 * ν + 1) / 2) := by
    rw [show (2 * ν + 1) / 2 = ν + 1 / 2 by ring, div_le_iff₀ hρ]; linarith
  refine (Real.rpow_le_rpow (by positivity) hdiv (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul hα.le, show ((2 * ν + 1) / 2) * (2 / (2 * ν + 1)) = 1 by field_simp,
    Real.rpow_one]

/-- Optimal Hölder convergence rate for Tikhonov regularization with Morozov's discrepancy
parameter (`0 < ν ≤ 1 / 2`, `τ > 1`):
`‖tikhonovSolution T α yδ - x†‖ ≤ (2 * (τ + 1) ^ (2 * ν)) ^ (1 / (2 * ν + 1)) * ρ ^ ...`. -/
theorem morozovDiscrepancy_optimal_rate (T : H₁ →L[ℝ] H₂) {ν τ ρ δ α : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2) (hτ : 1 < τ) (hρ : 0 < ρ) (hδ : 0 < δ) (hα : 0 < α)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ)
    (hmor : ‖T (tikhonovSolution T α yδ) - yδ‖ = τ * δ) :
    ‖tikhonovSolution T α yδ - x_exact‖ ≤
      (2 * (τ + 1) ^ (2 * ν)) ^ (1 / (2 * ν + 1)) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  set xα := tikhonovSolution T α yδ
  have hnorm_le : ‖xα‖ ^ 2 ≤ ‖x_exact‖ ^ 2 := by
    have hopt := tikhonovFunctional_tikhonovSolution_le T hα yδ x_exact
    rw [tikhonovFunctional_apply, tikhonovFunctional_apply, hmor] at hopt
    have hres : ‖T x_exact - yδ‖ ^ 2 ≤ δ ^ 2 :=
      norm_sub_rev (T x_exact) yδ ▸ pow_le_pow_left₀ (norm_nonneg _) hyδ 2
    have hτ_sq : δ ^ 2 ≤ (τ * δ) ^ 2 := pow_le_pow_left₀ hδ.le (le_mul_of_one_le_left hδ.le hτ.le) 2
    exact le_of_mul_le_mul_left (by linarith) hα
  set e := x_exact - xα
  have he_sq : ‖e‖ ^ 2 ≤ 2 * ⟪e, x_exact⟫_ℝ := by
    have hsub := norm_sub_sq_real x_exact xα
    have hinner : ⟪e, x_exact⟫_ℝ = ‖x_exact‖ ^ 2 - ⟪x_exact, xα⟫_ℝ := by
      simp only [e, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm xα x_exact]
    linarith
  have hinner_bound : ⟪e, x_exact⟫_ℝ ≤ ρ * ‖normalOpPow T ν e‖ := by
    rw [hsrc, ← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_normalOpPow T ν).adjoint_eq]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hTe_bound : ‖T e‖ ≤ (τ + 1) * δ := by
    have hle := norm_add_le (T x_exact - yδ) (yδ - T xα)
    rw [show (T x_exact - yδ) + (yδ - T xα) = T e by simp only [e, map_sub]; abel,
      norm_sub_rev (T x_exact) yδ, norm_sub_rev yδ (T xα)] at hle; linarith
  have hinterp : ‖normalOpPow T ν e‖ ≤ (τ + 1) ^ (2 * ν) * δ ^ (2 * ν) * ‖e‖ ^ (1 - 2 * ν) := by
    rw [← Real.mul_rpow (by positivity) hδ.le]
    exact (norm_normalOpPow_le_interpolation T hν₀ hν₁ e).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hTe_bound (by positivity))
        (Real.rpow_nonneg (norm_nonneg _) _))
  have he_pow_le : ‖e‖ ^ 2 ≤ 2 * (τ + 1) ^ (2 * ν) * ρ * δ ^ (2 * ν) * ‖e‖ ^ (1 - 2 * ν) :=
    (he_sq.trans (mul_le_mul_of_nonneg_left hinner_bound zero_le_two)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinterp hρ.le)
        zero_le_two).trans_eq (by ring))
  rw [norm_sub_rev xα x_exact]
  by_cases he0 : ‖e‖ = 0
  · rw [he0]; positivity
  have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he0)
  have he_2ν1 : ‖e‖ ^ (2 * ν + 1) ≤ 2 * (τ + 1) ^ (2 * ν) * ρ * δ ^ (2 * ν) :=
    le_of_mul_le_mul_right ((show ‖e‖ ^ (2 * ν + 1) * ‖e‖ ^ (1 - 2 * ν) = ‖e‖ ^ 2 by
      rw [← Real.rpow_add he_pos, show 2 * ν + 1 + (1 - 2 * ν) = (2 : ℕ) by ring,
        Real.rpow_natCast]).symm ▸ he_pow_le) (Real.rpow_pos_of_pos he_pos _)
  refine (le_of_eq (by rw [← Real.rpow_mul he_pos.le,
    show (2 * ν + 1) * (1 / (2 * ν + 1)) = 1 by field_simp, Real.rpow_one])).trans
    ((Real.rpow_le_rpow (Real.rpow_nonneg he_pos.le _) he_2ν1 (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _),
    Real.mul_rpow (by positivity) hρ.le, ← Real.rpow_mul hδ.le,
    show (2 * ν) * (1 / (2 * ν + 1)) = 2 * ν / (2 * ν + 1) by ring]

end Morozov

/-! ### 5. Landweber Iteration and Non-Saturation -/

section Landweber

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Landweber iteration `x_{k+1} = x_k + ω T^*(y - T x_k)` initialized at `x_0 = 0`. -/
noncomputable def landweberIter (T : H₁ →L[ℝ] H₂) (ω : ℝ) (y : H₂) : ℕ → H₁
  | 0 => 0
  | k + 1 => landweberIter T ω y k + ω • T.adjoint (y - T (landweberIter T ω y k))

@[simp, grind =]
theorem landweberIter_zero (T : H₁ →L[ℝ] H₂) (ω : ℝ) (y : H₂) :
    landweberIter T ω y 0 = 0 := by rfl

@[simp, grind =]
theorem landweberIter_succ (T : H₁ →L[ℝ] H₂) (ω : ℝ) (y : H₂) (k : ℕ) :
    landweberIter T ω y (k + 1) =
      landweberIter T ω y k + ω • T.adjoint (y - T (landweberIter T ω y k)) := by rfl

/-- Linearity of `landweberIter T ω · k` with respect to differences in data. -/
theorem landweberIter_sub (T : H₁ →L[ℝ] H₂) (ω : ℝ) (y₁ y₂ : H₂) (k : ℕ) :
    landweberIter T ω y₁ k - landweberIter T ω y₂ k = landweberIter T ω (y₁ - y₂) k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [landweberIter_succ, ← ih, map_sub, smul_sub]; abel

private theorem one_sub_smul_normalOp_eq_cfc (T : H₁ →L[ℝ] H₂) (ω : ℝ) :
    (1 : H₁ →L[ℝ] H₁) - ω • normalOp T = cfc (fun t : ℝ ↦ 1 - ω * t) (normalOp T) := by
  rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ ω * t) (normalOp T)
      continuousOn_const (by fun_prop),
    cfc_const_one ℝ (normalOp T) (isSelfAdjoint_normalOp T),
    cfc_const_mul ω (fun t : ℝ ↦ t) (normalOp T) continuousOn_id, ← normalOp_eq_cfc_id T]

private theorem continuousOn_landweber_poly (ω : ℝ) (k : ℕ) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j) s := by
  induction k with
  | zero => simp [continuousOn_const]
  | succ k ih => simp only [Finset.sum_range_succ]; exact ih.add (by fun_prop)

/-- Spectral filter representation
`landweberIter T ω y k = cfc (fun t ↦ ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j) ...`. -/
theorem landweberIter_eq_cfc (T : H₁ →L[ℝ] H₂) (ω : ℝ) (y : H₂) (k : ℕ) :
    landweberIter T ω y k =
      cfc (fun t : ℝ ↦ ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j)
        (normalOp T) (T.adjoint y) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : landweberIter T ω y (k + 1) =
          ((1 : H₁ →L[ℝ] H₁) - ω • normalOp T) (landweberIter T ω y k) + ω • T.adjoint y := by
        simp only [landweberIter_succ, sub_apply, one_apply_eq_self, smul_apply, normalOp_apply,
          map_sub, smul_sub]; abel
      have hc1 : ContinuousOn (fun t : ℝ ↦ 1 - ω * t) (spectrum ℝ (normalOp T)) := by fun_prop
      have hcs := continuousOn_landweber_poly ω k (spectrum ℝ (normalOp T))
      have hωy : ω • T.adjoint y = cfc (fun _ : ℝ ↦ ω) (normalOp T) (T.adjoint y) := by
        rw [cfc_const ω (normalOp T) (isSelfAdjoint_normalOp T), Algebra.algebraMap_eq_smul_one,
          smul_apply, one_apply_eq_self]
      rw [hstep, ih, one_sub_smul_normalOp_eq_cfc, ← mul_apply_eq_comp,
        ← cfc_mul (fun t : ℝ ↦ 1 - ω * t)
          (fun t : ℝ ↦ ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j) (normalOp T) hc1 hcs,
        hωy, ← add_apply,
        ← cfc_add (normalOp T)
          (fun t : ℝ ↦ (1 - ω * t) * ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j)
          (fun _ : ℝ ↦ ω) (hc1.mul hcs) continuousOn_const]
      congr 1; refine cfc_congr fun t _ ↦ ?_
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      exact congrArg (· + ω) (Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring)

/-- Exact-data Landweber error formula
`landweberIter T ω (T x†) k - x† = - cfc (fun t ↦ (1 - ω * t) ^ k) (normalOp T) x†`. -/
theorem landweberIter_exact_sub (T : H₁ →L[ℝ] H₂) (ω : ℝ) (x_exact : H₁) (k : ℕ) :
    landweberIter T ω (T x_exact) k - x_exact =
      - cfc (fun t : ℝ ↦ (1 - ω * t) ^ k) (normalOp T) x_exact := by
  suffices h : ∀ m : ℕ, landweberIter T ω (T x_exact) m - x_exact =
      - (((1 : H₁ →L[ℝ] H₁) - ω • normalOp T) ^ m) x_exact by
    rw [h k, one_sub_smul_normalOp_eq_cfc, ← cfc_pow (fun t : ℝ ↦ 1 - ω * t) k (normalOp T)
      (by fun_prop) (isSelfAdjoint_normalOp T)]
  intro m; induction m with
  | zero => simp
  | succ m ih =>
      rw [show landweberIter T ω (T x_exact) (m + 1) - x_exact =
          ((1 : H₁ →L[ℝ] H₁) - ω • normalOp T) (landweberIter T ω (T x_exact) m - x_exact) by
        simp only [landweberIter_succ, sub_apply, one_apply_eq_self, smul_apply, normalOp_apply,
          map_sub, smul_sub]; abel, ih, map_neg, pow_succ']; rfl

private theorem one_sub_pow_mul_rpow_le_exact {s ν : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hν : 0 < ν) {k : ℕ} (hk : 1 ≤ k) :
    (1 - s) ^ k * s ^ ν ≤ (ν / Real.exp 1) ^ ν * (k : ℝ) ^ (-ν) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set u := (k : ℝ) * s
  have hu0 : 0 ≤ u := mul_nonneg hk_pos.le hs0
  have hexp_1ms : (1 - s) ^ k ≤ Real.exp (-u) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hs1)
      (show 1 - s ≤ Real.exp (-s) by linarith [Real.add_one_le_exp (-s)]) k).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; ring)
  have hrpow : (u / ν) ^ ν ≤ Real.exp (u - ν) :=
    (Real.rpow_le_rpow (div_nonneg hu0 hν.le)
      (show u / ν ≤ Real.exp (u / ν - 1) by linarith [Real.add_one_le_exp (u / ν - 1)])
      hν.le).trans_eq (by rw [← Real.exp_mul, show (u / ν - 1) * ν = u - ν by field_simp])
  rw [Real.div_rpow hu0 hν.le, Real.exp_sub,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hν ν) (Real.exp_pos ν)] at hrpow
  have hu : u ^ ν * Real.exp (-u) ≤ (ν / Real.exp 1) ^ ν := by
    rw [Real.exp_neg, Real.div_rpow hν.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (Real.exp_pos ν)]
    exact hrpow.trans_eq (mul_comm _ _)
  calc (1 - s) ^ k * s ^ ν ≤ Real.exp (-u) * s ^ ν :=
        mul_le_mul_of_nonneg_right hexp_1ms (Real.rpow_nonneg hs0 ν)
    _ = (u ^ ν * Real.exp (-u)) * (k : ℝ) ^ (-ν) := by
        rw [Real.mul_rpow hk_pos.le hs0, Real.rpow_neg hk_pos.le]
        field_simp [(Real.rpow_pos_of_pos hk_pos ν).ne']
    _ ≤ (ν / Real.exp 1) ^ ν * (k : ℝ) ^ (-ν) := by gcongr

/-- Exact-data Landweber bias bound
`‖landweberIter T ω (T x†) k - x†‖ ≤ (ν / (ω * Real.exp 1)) ^ ν * ρ * (k : ℝ) ^ (-ν)`
for any `ν > 0` and `k ≥ 1` (without saturation at `ν = 1`). -/
theorem norm_landweberIter_exact_sub_le (T : H₁ →L[ℝ] H₂) {ω ν ρ : ℝ}
    (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1) (hν : 0 < ν)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖landweberIter T ω (T x_exact) k - x_exact‖ ≤
      (ν / (ω * Real.exp 1)) ^ ν * ρ * (k : ℝ) ^ (-ν) := by
  have heq : landweberIter T ω (T x_exact) k - x_exact =
      - cfc (fun t : ℝ ↦ (1 - ω * t) ^ k * t ^ ν) (normalOp T) w := by
    rw [landweberIter_exact_sub T ω x_exact k, hsrc, normalOpPow_eq_cfc, ← mul_apply_eq_comp,
      ← cfc_mul (fun t : ℝ ↦ (1 - ω * t) ^ k) (fun t : ℝ ↦ t ^ ν) (normalOp T)
        (by fun_prop) (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le)]
  have hop : ‖cfc (fun t : ℝ ↦ (1 - ω * t) ^ k * t ^ ν) (normalOp T)‖ ≤
      (ν / (ω * Real.exp 1)) ^ ν * (k : ℝ) ^ (-ν) := by
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_normalOp_nonneg T ht
    have hωt1 : ω * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (spectrum_normalOp_le T ht) hω.le).trans hωT
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hωt1) k) (Real.rpow_nonneg ht0 ν))]
    have hstep := one_sub_pow_mul_rpow_le_exact (mul_nonneg hω.le ht0) hωt1 hν hk
    calc (1 - ω * t) ^ k * t ^ ν
        = (1 - ω * t) ^ k * (ω * t) ^ ν * ω ^ (-ν) := by
          rw [Real.mul_rpow hω.le ht0, Real.rpow_neg hω.le]
          field_simp [(Real.rpow_pos_of_pos hω ν).ne']
      _ ≤ (ν / Real.exp 1) ^ ν * (k : ℝ) ^ (-ν) * ω ^ (-ν) := by gcongr
      _ = (ν / (ω * Real.exp 1)) ^ ν * (k : ℝ) ^ (-ν) := by
          rw [Real.rpow_neg hω.le, ← Real.inv_rpow hω.le, mul_right_comm,
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 2; ring
  rw [heq, norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    ((mul_le_mul hop hw (norm_nonneg w) (by positivity)).trans_eq (by ring))

/-- Landweber noise stability bound
`‖landweberIter T ω yδ k - landweberIter T ω y k‖ ≤ Real.sqrt (ω * k) * δ` for `‖yδ - y‖ ≤ δ`. -/
theorem norm_landweberIter_noisy_sub_le (T : H₁ →L[ℝ] H₂) {ω δ : ℝ}
    (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1) {yδ y : H₂} (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ) :
    ‖landweberIter T ω yδ k - landweberIter T ω y k‖ ≤ Real.sqrt (ω * k) * δ := by
  rw [landweberIter_sub]
  set u := yδ - y
  let g : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j
  let S : H₁ →L[ℝ] H₁ := cfc g (normalOp T)
  have hsaS : IsSelfAdjoint S := cfc_predicate g (normalOp T)
  have hS_prod : S * normalOp T * S = cfc (fun t : ℝ ↦ t * (g t) ^ 2) (normalOp T) := by
    have hcont_g := continuousOn_landweber_poly ω k (spectrum ℝ (normalOp T))
    change cfc g (normalOp T) * normalOp T * cfc g (normalOp T) = _
    nth_rw 2 [normalOp_eq_cfc_id T]
    rw [← cfc_mul g (fun t : ℝ ↦ t) (normalOp T) hcont_g continuousOn_id,
      ← cfc_mul (fun t : ℝ ↦ g t * t) g (normalOp T) (hcont_g.mul continuousOn_id) hcont_g]
    exact cfc_congr fun t _ ↦ by ring
  have hcfc_bound : ‖S * normalOp T * S‖ ≤ ω * k := by
    rw [hS_prod]; refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_normalOp_nonneg T ht
    have hωt1 : ω * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (spectrum_normalOp_le T ht) hω.le).trans hωT
    have h1m0 : 0 ≤ 1 - ω * t := sub_nonneg.mpr hωt1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    let G : ℝ := ∑ j ∈ Finset.range k, (1 - ω * t) ^ j
    have hG_nonneg : 0 ≤ G := Finset.sum_nonneg fun j _ ↦ pow_nonneg h1m0 j
    have hG_le_k : G ≤ k :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ h1m0 (by linarith [mul_nonneg hω.le ht0])).trans_eq
        (by simp)
    have hωtG_le : (ω * t) * G ≤ 1 := by
      have hgeom := mul_geom_sum (1 - ω * t) k
      simp only [G]; linarith [pow_nonneg h1m0 k]
    rw [show g t = ω * G by simp only [g, G, Finset.mul_sum]]
    calc t * (ω * G) ^ 2 = ω * ((ω * t) * G) * G := by ring
      _ ≤ ω * 1 * k := by gcongr
      _ = ω * k := by ring
  calc ‖landweberIter T ω u k‖ = ‖(T ∘L S).adjoint u‖ := by
        rw [ContinuousLinearMap.adjoint_comp, hsaS.adjoint_eq, ContinuousLinearMap.comp_apply,
          landweberIter_eq_cfc]
    _ ≤ ‖T ∘L S‖ * ‖u‖ := by
        simpa only [LinearIsometryEquiv.norm_map] using (T ∘L S).adjoint.le_opNorm u
    _ ≤ Real.sqrt (ω * k) * δ := mul_le_mul
        (norm_comp_selfAdjoint_sq_le T hsaS (by positivity) hcfc_bound) hyδ (norm_nonneg u)
        (Real.sqrt_nonneg _)

/-- Optimal Hölder convergence rate for stopped Landweber iteration without saturation at `ν = 1`:
for any `ν > 0`, `0 < ω` with `ω * ‖T‖ ^ 2 ≤ 1`, and
`k = Nat.floor (ω⁻¹ * (ρ / δ) ^ (2 / (2 * ν + 1)))`,
`‖landweberIter T ω yδ k - x†‖ ≤ ((2 * ν / Real.exp 1) ^ ν + 1) * ρ ^ ... * δ ^ ...`. -/
theorem landweber_iteration_sourceCondition_rate (T : H₁ →L[ℝ] H₂)
    {ω ν ρ δ : ℝ} (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1)
    (hν : 0 < ν) (hρ : 0 < ρ) (hδ : 0 < δ)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ)
    {k : ℕ} (hk : k = Nat.floor (ω⁻¹ * (ρ / δ) ^ (2 / (2 * ν + 1)))) :
    ‖landweberIter T ω yδ k - x_exact‖ ≤
      ((2 * ν / Real.exp 1) ^ ν + 1) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  let X : ℝ := ω⁻¹ * (ρ / δ) ^ (2 / (2 * ν + 1))
  have hX_pos : 0 < X := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [landweberIter_zero, zero_sub, norm_neg, hsrc]
    have hop_pow : ‖normalOpPow T ν‖ ≤ (‖T‖ ^ 2) ^ ν := by
      rw [normalOpPow_eq_cfc]; refine norm_cfc_le (by positivity) fun t ht ↦ ?_
      have ht0 := spectrum_normalOp_nonneg T ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 ν)]
      exact Real.rpow_le_rpow ht0 (spectrum_normalOp_le T ht) hν.le
    have hT2_le : ‖T‖ ^ 2 ≤ ω⁻¹ := (le_div_iff₀ hω).mpr (by linarith) |>.trans_eq (one_div ω)
    have hinv_lt : ω⁻¹ < (δ / ρ) ^ (2 / (2 * ν + 1)) := by
      have hlt1 := (lt_div_iff₀ (Real.rpow_pos_of_pos (div_pos hρ hδ) _)).mpr
        (Nat.floor_eq_zero.mp hk.symm)
      rwa [one_div, ← Real.inv_rpow (div_pos hρ hδ).le, inv_div] at hlt1
    have hrpow_le : (‖T‖ ^ 2) ^ ν ≤ (δ / ρ) ^ (2 * ν / (2 * ν + 1)) :=
      (Real.rpow_le_rpow (sq_nonneg _) (lt_of_le_of_lt hT2_le hinv_lt).le hν.le).trans_eq (by
        rw [← Real.rpow_mul (div_pos hδ hρ).le,
          show (2 / (2 * ν + 1)) * ν = 2 * ν / (2 * ν + 1) by ring])
    have hbase : ‖normalOpPow T ν w‖ ≤ ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) :=
      (ContinuousLinearMap.le_opNorm _ w).trans ((mul_le_mul (hop_pow.trans hrpow_le) hw
        (norm_nonneg w) (by positivity)).trans_eq (rpow_ratio_mul_rho hδ hρ hν))
    exact hbase.trans ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (by positivity))).trans_eq (mul_assoc _ _ _).symm)
  have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_le_X : (k : ℝ) ≤ X := hk ▸ Nat.floor_le hX_pos.le
  have hX_le_two_k : X / 2 ≤ (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    linarith [show X < (k : ℝ) + 1 by simpa [hk] using Nat.lt_succ_floor X]
  have hdecomp : ‖landweberIter T ω yδ k - x_exact‖ ≤
      ‖landweberIter T ω (T x_exact) k - x_exact‖ +
        ‖landweberIter T ω yδ k - landweberIter T ω (T x_exact) k‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (landweberIter T ω yδ k - landweberIter T ω (T x_exact) k)
        (landweberIter T ω (T x_exact) k - x_exact) |>.trans_eq (add_comm _ _)
  have hbias_k : (k : ℝ) ^ (-ν) ≤ (2 * ω) ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1)) := by
    have hinv_le : (k : ℝ)⁻¹ ≤ 2 * ω * (δ / ρ) ^ (2 / (2 * ν + 1)) :=
      (inv_anti₀ (by positivity) hX_le_two_k).trans_eq (by
        dsimp only [X]; rw [inv_div, div_eq_mul_inv, mul_inv, inv_inv,
          ← Real.inv_rpow (div_pos hρ hδ).le, inv_div]; ring)
    rw [Real.rpow_neg hk_pos_real.le, ← Real.inv_rpow hk_pos_real.le]
    refine (Real.rpow_le_rpow (inv_nonneg.mpr hk_pos_real.le) hinv_le hν.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (div_pos hδ hρ).le _),
      ← Real.rpow_mul (div_pos hδ hρ).le,
      show (2 / (2 * ν + 1)) * ν = 2 * ν / (2 * ν + 1) by ring]
  have hbias_term : ‖landweberIter T ω (T x_exact) k - x_exact‖ ≤
      (2 * ν / Real.exp 1) ^ ν * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
    refine (norm_landweberIter_exact_sub_le T hω hωT hν hw hsrc hk_pos).trans ?_
    calc (ν / (ω * Real.exp 1)) ^ ν * ρ * (k : ℝ) ^ (-ν)
        ≤ (ν / (ω * Real.exp 1)) ^ ν * ρ *
            ((2 * ω) ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1))) := by gcongr
      _ = (2 * ν / Real.exp 1) ^ ν * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
          rw [show (ν / (ω * Real.exp 1)) ^ ν * ρ *
              ((2 * ω) ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1))) =
            ((ν / (ω * Real.exp 1)) ^ ν * (2 * ω) ^ ν) *
              ((δ / ρ) ^ (2 * ν / (2 * ν + 1)) * ρ) by ring,
            ← Real.mul_rpow (by positivity) (by positivity), rpow_ratio_mul_rho hδ hρ hν,
            show (ν / (ω * Real.exp 1)) * (2 * ω) = 2 * ν / Real.exp 1 by field_simp [hω.ne']]
          ring
  have hωk_le : ω * (k : ℝ) ≤ (ρ / δ) ^ (2 / (2 * ν + 1)) :=
    (mul_le_mul_of_nonneg_left hk_le_X hω.le).trans_eq
      (by dsimp only [X]; rw [← mul_assoc, mul_inv_cancel₀ hω.ne', one_mul])
  have hsqrt_le : Real.sqrt (ω * k) ≤ (ρ / δ) ^ (1 / (2 * ν + 1)) :=
    (Real.sqrt_le_sqrt hωk_le).trans_eq (by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hρ hδ).le,
        show (2 / (2 * ν + 1)) * (1 / 2) = 1 / (2 * ν + 1) by ring])
  have hnoise_term : ‖landweberIter T ω yδ k - landweberIter T ω (T x_exact) k‖ ≤
      1 * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) :=
    (norm_landweberIter_noisy_sub_le T hω hωT hyδ k).trans
      ((mul_le_mul_of_nonneg_right hsqrt_le hδ.le).trans_eq
        (by rw [rpow_inv_ratio_mul_delta hρ hδ hν, one_mul]))
  linarith

end Landweber

/-! ### 6. Concrete Non-Degenerate Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Diagonal bounded linear operator `(x₀, x₁) ↦ (a * x₀, b * x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diagTwo (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      (if i = 0 then a else b) • ContinuousLinearMap.proj (R := ℝ) i) ∘L
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

@[simp, grind =]
theorem diagTwo_apply_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (diagTwo a b x).ofLp 0 = a * x.ofLp 0 := by rfl

@[simp, grind =]
theorem diagTwo_apply_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (diagTwo a b x).ofLp 1 = b * x.ofLp 1 := by rfl

private theorem euclideanSpace_fin_two_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i; fin_cases i <;> assumption

private theorem diagTwo_one_one : diagTwo 1 1 = 1 := by ext x i; fin_cases i <;> simp

private theorem diagTwo_smul (c a b : ℝ) : c • diagTwo a b = diagTwo (c * a) (c * b) := by
  ext x i; fin_cases i <;> simp [mul_assoc]

private theorem diagTwo_mul (a₁ b₁ a₂ b₂ : ℝ) :
    diagTwo a₁ b₁ * diagTwo a₂ b₂ = diagTwo (a₁ * a₂) (b₁ * b₂) := by
  ext x i; fin_cases i <;> simp [mul_assoc]

private noncomputable abbrev basisZero2D : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

private theorem norm_basisZero2D : ‖basisZero2D‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _)]; simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Self-adjointness of `diagTwo a b`. -/
theorem adjoint_diagTwo (a b : ℝ) : (diagTwo a b).adjoint = diagTwo a b := by
  refine ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_)
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  change y.ofLp 0 * (diagTwo a b x).ofLp 0 + y.ofLp 1 * (diagTwo a b x).ofLp 1 =
    (diagTwo a b y).ofLp 0 * x.ofLp 0 + (diagTwo a b y).ofLp 1 * x.ofLp 1
  simp only [diagTwo_apply_zero, diagTwo_apply_one]; ring

/-- Normal operator identity `normalOp (diagTwo a b) = diagTwo (a ^ 2) (b ^ 2)`. -/
theorem normalOp_diagTwo (a b : ℝ) :
    normalOp (diagTwo a b) = diagTwo (a ^ 2) (b ^ 2) := by
  rw [normalOp_def, adjoint_diagTwo]; ext x i; fin_cases i <;> simp [sq, mul_assoc]

/-- Exact operator norm `‖diagTwo 1 (1 / 2)‖ = 1`. -/
theorem opNorm_diagTwo_one_half : ‖diagTwo 1 (1 / 2)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      diagTwo_apply_zero, diagTwo_apply_one, one_mul]
    nlinarith [sq_nonneg (x.ofLp 1)]
  · have hTe₀ : diagTwo 1 (1 / 2) basisZero2D = basisZero2D :=
      euclideanSpace_fin_two_ext (by simp) (by simp)
    have hle := (diagTwo 1 (1 / 2)).le_opNorm basisZero2D
    rwa [hTe₀, norm_basisZero2D, mul_one] at hle

/-- Closed-form continuous functional calculus evaluation
`cfc f (diagTwo c d) = diagTwo (f c) (f d)`. -/
theorem cfc_diagTwo (f : ℝ → ℝ) (c d : ℝ) :
    cfc f (diagTwo c d) = diagTwo (f c) (f d) := by
  have hsa : IsSelfAdjoint (diagTwo c d) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_diagTwo c d)
  have hspec : ∀ t ∈ spectrum ℝ (diagTwo c d), t = c ∨ t = d := by
    intro t ht; by_contra hne; push Not at hne
    have hsub : algebraMap ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) t -
        diagTwo c d = diagTwo (t - c) (t - d) := by
      rw [Algebra.algebraMap_eq_smul_one, ← diagTwo_one_one, diagTwo_smul, mul_one]
      ext x i; fin_cases i <;> simp [sub_mul]
    exact (spectrum.mem_iff.mp ht) ⟨⟨_, diagTwo (t - c)⁻¹ (t - d)⁻¹,
      by rw [hsub, diagTwo_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne.1),
        mul_inv_cancel₀ (sub_ne_zero.mpr hne.2), diagTwo_one_one],
      by rw [hsub, diagTwo_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne.1),
        inv_mul_cancel₀ (sub_ne_zero.mpr hne.2), diagTwo_one_one]⟩, rfl⟩
  let a₁ : ℝ := if c = d then 0 else (f c - f d) / (c - d)
  let a₀ : ℝ := f c - a₁ * c
  have hval : ∀ t, t = c ∨ t = d → a₀ + a₁ * t = f t := by
    intro t ht; rcases ht with htc | htd
    · rw [htc]; ring
    · rw [htd]; by_cases hcd : c = d
      · dsimp only [a₀, a₁]; rw [hcd]; simp
      · have hne : c - d ≠ 0 := sub_ne_zero.mpr hcd
        simp only [a₀, a₁, ite_eq_right_iff.mpr fun h ↦ absurd h hcd]; field_simp; ring
  have hadd : ∀ x₁ y₁ x₂ y₂ : ℝ,
      diagTwo x₁ y₁ + diagTwo x₂ y₂ = diagTwo (x₁ + x₂) (y₁ + y₂) :=
    fun x₁ y₁ x₂ y₂ ↦ by ext x i; fin_cases i <;> simp [add_mul]
  rw [cfc_congr (g := fun t : ℝ ↦ a₀ + a₁ * t) fun t ht ↦ (hval t (hspec t ht)).symm,
    cfc_add (diagTwo c d) _ _ continuousOn_const (by fun_prop), cfc_const a₀ (diagTwo c d) hsa,
    cfc_const_mul a₁ (fun t : ℝ ↦ t) (diagTwo c d) continuousOn_id,
    cfc_id' ℝ (diagTwo c d) hsa, Algebra.algebraMap_eq_smul_one, ← diagTwo_one_one, diagTwo_smul,
    diagTwo_smul, hadd, mul_one, hval c (Or.inl rfl), hval d (Or.inr rfl)]

/-- Closed-form fractional power
`normalOpPow (diagTwo a b) ν = diagTwo ((a ^ 2) ^ ν) ((b ^ 2) ^ ν)`. -/
theorem normalOpPow_diagTwo (a b ν : ℝ) :
    normalOpPow (diagTwo a b) ν = diagTwo ((a ^ 2) ^ ν) ((b ^ 2) ^ ν) := by
  rw [normalOpPow_eq_cfc, normalOp_diagTwo, cfc_diagTwo]

private theorem basisZero2D_src (ν : ℝ) :
    basisZero2D = normalOpPow (diagTwo 1 (1 / 2)) ν basisZero2D := by
  rw [normalOpPow_diagTwo]; apply euclideanSpace_fin_two_ext <;> simp

/-- Concrete non-degenerate Tikhonov regularization witness on `EuclideanSpace ℝ (Fin 2)` with
`T = diagTwo 1 (1 / 2)`, `α = 1`, and `y = (1, 0)`. -/
private theorem witness_tikhonov_2d :
    let T := diagTwo 1 (1 / 2)
    let y : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let x_sol : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • y
    tikhonovSolution T 1 y = x_sol ∧
      IsMinOn (tikhonovFunctional T 1 y) Set.univ x_sol ∧
      tikhonovFunctional T 1 y x_sol < tikhonovFunctional T 1 y 0 := by
  intro T y x_sol
  have hsol : tikhonovSolution T 1 y = x_sol := by
    rw [tikhonovSolution_eq, tikhonovResolvent_def, normalOp_diagTwo, cfc_diagTwo,
      adjoint_diagTwo]
    apply euclideanSpace_fin_two_ext <;> simp [y, x_sol]; norm_num
  refine ⟨hsol, hsol ▸ isMinOn_tikhonovFunctional T zero_lt_one y, ?_⟩
  rw [← hsol]
  refine tikhonovFunctional_tikhonovSolution_lt T zero_lt_one y fun h0 ↦ ?_
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (hsol ▸ h0)
  simp [x_sol, y] at hcoord

/-- Concrete non-degenerate `ν = 1` Tikhonov saturation witness on `EuclideanSpace ℝ (Fin 2)` with
`T = diagTwo 1 (1 / 2)` and `x† = (1, 0)`. -/
private theorem witness_tikhonov_saturation_2d :
    let T := diagTwo 1 (1 / 2)
    let x_exact : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    ‖x_exact‖ = 1 ∧
      x_exact = normalOpPow T 1 x_exact ∧
      (∀ α : ℝ, 0 < α → ‖tikhonovSolution T α (T x_exact) - x_exact‖ = α / (1 + α)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (∀ yδ : EuclideanSpace ℝ (Fin 2), ‖yδ - T x_exact‖ ≤ δ →
          ‖tikhonovSolution T (δ ^ (2 / 3 : ℝ)) yδ - x_exact‖ ≤
            (3 / 2 : ℝ) * δ ^ (2 / 3 : ℝ)) ∧
        (∃ yδ : EuclideanSpace ℝ (Fin 2), ‖yδ - T x_exact‖ ≤ δ ∧
          (1 / 8 : ℝ) ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) ≤
            ‖tikhonovSolution T 1 yδ - x_exact‖)) := by
  intro T x_exact
  have heig : normalOp T x_exact = (1 : ℝ) • x_exact := by
    rw [normalOp_diagTwo]; apply euclideanSpace_fin_two_ext <;> simp [x_exact]
  refine ⟨norm_basisZero2D, basisZero2D_src 1, fun α hα ↦ ?_,
    fun δ hδ _ ↦ ⟨fun yδ hyδ ↦ ?_, ?_⟩⟩
  · rw [show tikhonovSolution T α (T x_exact) - x_exact = (-(α / (1 + α))) • x_exact by
        rw [tikhonovSolution_exact_sub T hα x_exact, normalOp_diagTwo, cfc_diagTwo]
        apply euclideanSpace_fin_two_ext <;> simp [x_exact],
      norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hα.le (by linarith)), norm_basisZero2D, mul_one]
  · simpa [x_exact] using tikhonov_saturation_twoThirds T zero_lt_one hδ
      (by rw [div_one]) (by rw [norm_basisZero2D]) (basisZero2D_src 1) hyδ
  · have hlow := tikhonov_worstCase_noisy_lowerBound T x_exact zero_lt_one hδ.le
      norm_basisZero2D heig
    rwa [norm_basisZero2D, opNorm_diagTwo_one_half,
      show (1 : ℝ) / (4 * (1 ^ 2 + 1)) = 1 / 8 by norm_num] at hlow

/-- Concrete non-degenerate Morozov discrepancy witness on `EuclideanSpace ℝ (Fin 2)` with
`T = diagTwo 1 (1 / 2)`, `x† = (1, 0)`, `τ = 2`, `δ = 1 / 4`, and `yδ = (5 / 4, 0)`. -/
private theorem witness_morozov_2d :
    let T := diagTwo 1 (1 / 2)
    let x_exact : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let yδ : EuclideanSpace ℝ (Fin 2) := (5 / 4 : ℝ) • x_exact
    ∃ α : ℝ, 0 < α ∧
      ‖T (tikhonovSolution T α yδ) - yδ‖ = 2 * (1 / 4 : ℝ) ∧
      ((2 - 1) * (1 / 4 : ℝ) / 1) ^ (2 / (2 * (1 / 2 : ℝ) + 1)) ≤ α ∧
      ‖tikhonovSolution T α yδ - x_exact‖ ≤
        (2 * (2 + 1 : ℝ) ^ (2 * (1 / 2 : ℝ))) ^ (1 / (2 * (1 / 2 : ℝ) + 1)) *
          (1 : ℝ) ^ (1 / (2 * (1 / 2 : ℝ) + 1)) *
          (1 / 4 : ℝ) ^ (2 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1)) := by
  intro T x_exact yδ
  have hyδ : ‖yδ - T x_exact‖ ≤ (1 / 4 : ℝ) := by
    rw [show T x_exact = x_exact by
        dsimp only [T]; apply euclideanSpace_fin_two_ext <;> simp [x_exact],
      show yδ - x_exact = (1 / 4 : ℝ) • x_exact by simp only [yδ]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), norm_basisZero2D, mul_one]
  have hnorm : (2 : ℝ) * (1 / 4 : ℝ) < ‖yδ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_basisZero2D, mul_one]; norm_num
  rcases exists_morozov_param T (by norm_num) (by norm_num) hyδ hnorm with ⟨α, hα, hmor⟩
  exact ⟨α, hα, hmor,
    morozov_param_lower_bound T (by norm_num) le_rfl (by norm_num) zero_lt_one (by norm_num)
      hα (by rw [norm_basisZero2D]) (basisZero2D_src (1 / 2)) hyδ hmor,
    morozovDiscrepancy_optimal_rate T (by norm_num) le_rfl (by norm_num) zero_lt_one
      (by norm_num) hα (by rw [norm_basisZero2D]) (basisZero2D_src (1 / 2)) hyδ hmor⟩

/-- Concrete non-degenerate Landweber super-saturation witness on `EuclideanSpace ℝ (Fin 2)` with
`T = diagTwo 1 (1 / 2)`, `ω = 1 / 2`, and `ν = 2 > 1`, achieving `O(δ^(4/5))`. -/
private theorem witness_landweber_superSaturation_2d :
    let T := diagTwo 1 (1 / 2)
    let x_exact : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    ‖T‖ = 1 ∧
      x_exact = normalOpPow T 2 x_exact ∧
      ∀ (δ : ℝ) (yδ : EuclideanSpace ℝ (Fin 2)), 0 < δ → ‖yδ - T x_exact‖ ≤ δ →
        let k := Nat.floor ((1 / 2 : ℝ)⁻¹ * (1 / δ) ^ (2 / (2 * (2 : ℝ) + 1)))
        ‖landweberIter T (1 / 2) yδ k - x_exact‖ ≤
          ((2 * (2 : ℝ) / Real.exp 1) ^ (2 : ℝ) + 1) * δ ^ (4 / 5 : ℝ) := by
  intro T x_exact
  refine ⟨opNorm_diagTwo_one_half, basisZero2D_src 2, fun δ yδ hδ hyδ ↦ ?_⟩
  have hωT : (1 / 2 : ℝ) * ‖T‖ ^ 2 ≤ 1 := by rw [opNorm_diagTwo_one_half]; norm_num
  simpa [x_exact, show (1 : ℝ) / (2 * (2 : ℝ) + 1) = 1 / 5 by norm_num,
    show 2 * (2 : ℝ) / (2 * (2 : ℝ) + 1) = 4 / 5 by norm_num] using
    landweber_iteration_sourceCondition_rate T (by norm_num) hωT (by norm_num)
      zero_lt_one hδ (by rw [norm_basisZero2D]) (basisZero2D_src 2) hyδ rfl

end Witnesses

end

end PaperLib.NumericalAnalysis.InverseRegularization
