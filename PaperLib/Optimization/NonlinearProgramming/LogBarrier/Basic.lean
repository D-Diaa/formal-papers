module

public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Scalar and Box Logarithmic Barriers and Fiacco–McCormick Monotonicity

Foundational calculus, convexity, second-order matrix positivity, and central-path monotonicity
properties for two-sided logarithmic barrier functions:

1. **Scalar two-sided logarithmic barrier on `(l, u)`**:
   `PaperLib.Optimization.scalarBoxLogBarrier`, its first derivative
   `PaperLib.Optimization.scalarBoxLogBarrierDeriv`, and its second derivative
   `PaperLib.Optimization.scalarBoxLogBarrierSecondDeriv`, together with first- and second-order
   differentiability, $C^\infty$ / $C^\omega$ smoothness on `(l, u)`, curvature positivity and
   strict convexity (`PaperLib.Optimization.strictConvexOn_scalarBoxLogBarrier`,
   `PaperLib.Optimization.convexOn_scalarBoxLogBarrier`), midpoint stationarity and global
   minimization (`PaperLib.Optimization.scalarBoxLogBarrierDeriv_midpoint_eq_zero`,
   `PaperLib.Optimization.isMinOn_scalarBoxLogBarrier_midpoint`), interior repulsion signs for
   `-scalarBoxLogBarrierDeriv`, boundary blowup as `z → l⁺` and `z → u⁻`, and the
   slack-to-curvature lower bound `γ / min (z - l) (u - z) ^ 2 ≤ scalarBoxLogBarrierSecondDeriv`.
2. **Separable subset box logarithmic barrier**:
   `PaperLib.Optimization.boxLogBarrier`, `PaperLib.Optimization.boxLogBarrierGrad`, and
   `PaperLib.Optimization.boxLogBarrierDiagHessian` indexed by `I : Finset ι`, with exact Fréchet
   derivatives on `ι → ℝ` and `EuclideanSpace ℝ ι`, the Euclidean gradient identity
   `PaperLib.Optimization.gradient_boxLogBarrier`, the diagonal Hessian matrix identity
   `PaperLib.Optimization.hessianMat_boxLogBarrier`, matrix positive semidefiniteness and
   full-support positive definiteness
   (`PaperLib.Optimization.posSemidef_diagonal_boxLogBarrierDiagHessian`,
   `PaperLib.Optimization.posDef_diagonal_boxLogBarrierDiagHessian`), and convexity on the open box
   (`PaperLib.Optimization.convexOn_boxLogBarrier`).
3. **Fiacco–McCormick barrier-parameter monotonicity**:
   abstract monotonicity and quantitative sandwich inequalities for minimizers of `J + γ * B`
   on an arbitrary set `S : Set α` (`PaperLib.Optimization.barrier_le_of_isMinOn_add_smul`,
   `PaperLib.Optimization.objective_le_of_isMinOn_add_smul`,
   `PaperLib.Optimization.mul_sub_le_sub_of_isMinOn_add_smul`,
   `PaperLib.Optimization.sub_le_mul_sub_of_isMinOn_add_smul`, and strict counterparts).
4. **Non-vacuity and sharpness witnesses**:
   private `Fin 2` box-barrier positive-definiteness and 1D Fiacco–McCormick non-vacuity witnesses,
   together with public sharpness counterexamples when `I ≠ univ`, `μ i = 0`, or `γ₂ = γ₁`.

## Main declarations

* `PaperLib.Optimization.scalarBoxLogBarrier`, `PaperLib.Optimization.scalarBoxLogBarrierDeriv`,
  `PaperLib.Optimization.scalarBoxLogBarrierSecondDeriv`,
  `PaperLib.Optimization.hasDerivAt_scalarBoxLogBarrier`,
  `PaperLib.Optimization.hasDerivAt_scalarBoxLogBarrierDeriv`,
  `PaperLib.Optimization.contDiffAt_scalarBoxLogBarrier`,
  `PaperLib.Optimization.contDiffOn_scalarBoxLogBarrier`,
  `PaperLib.Optimization.scalarBoxLogBarrierSecondDeriv_pos`,
  `PaperLib.Optimization.scalarBoxLogBarrierSecondDeriv_nonneg`,
  `PaperLib.Optimization.strictConvexOn_scalarBoxLogBarrier`,
  `PaperLib.Optimization.convexOn_scalarBoxLogBarrier`,
  `PaperLib.Optimization.scalarBoxLogBarrierDeriv_midpoint_eq_zero`,
  `PaperLib.Optimization.isMinOn_scalarBoxLogBarrier_midpoint`,
  `PaperLib.Optimization.scalarBoxLogBarrier_midpoint_lt`,
  `PaperLib.Optimization.neg_scalarBoxLogBarrierDeriv_pos_of_mem_Ioo_left`,
  `PaperLib.Optimization.neg_scalarBoxLogBarrierDeriv_neg_of_mem_Ioo_right`,
  `PaperLib.Optimization.tendsto_scalarBoxLogBarrier_nhdsGT_left`,
  `PaperLib.Optimization.tendsto_scalarBoxLogBarrier_nhdsLT_right`,
  `PaperLib.Optimization.tendsto_scalarBoxLogBarrierSecondDeriv_nhdsGT_left`,
  `PaperLib.Optimization.tendsto_scalarBoxLogBarrierSecondDeriv_nhdsLT_right`,
  `PaperLib.Optimization.div_min_sub_sq_le_scalarBoxLogBarrierSecondDeriv`.
* `PaperLib.Optimization.boxLogBarrier`, `PaperLib.Optimization.boxLogBarrierGrad`,
  `PaperLib.Optimization.boxLogBarrierDiagHessian`,
  `PaperLib.Optimization.hasFDerivAt_boxLogBarrier`,
  `PaperLib.Optimization.hasFDerivAt_boxLogBarrier_ofLp`,
  `PaperLib.Optimization.gradient_boxLogBarrier`,
  `PaperLib.Optimization.hessianMat_boxLogBarrier`,
  `PaperLib.Optimization.posSemidef_diagonal_boxLogBarrierDiagHessian`,
  `PaperLib.Optimization.posDef_diagonal_boxLogBarrierDiagHessian`,
  `PaperLib.Optimization.posDef_hessianMat_boxLogBarrier`,
  `PaperLib.Optimization.convexOn_boxLogBarrier`.
* `PaperLib.Optimization.sub_le_mul_sub_of_isMinOn_add_smul`,
  `PaperLib.Optimization.mul_sub_le_sub_of_isMinOn_add_smul`,
  `PaperLib.Optimization.barrier_le_of_isMinOn_add_smul`,
  `PaperLib.Optimization.objective_le_of_isMinOn_add_smul`,
  `PaperLib.Optimization.barrier_lt_of_isMinOn_add_smul`,
  `PaperLib.Optimization.objective_lt_of_isMinOn_add_smul`.
* `PaperLib.Optimization.not_posDef_hessianMat_boxLogBarrier_of_ne_univ_fin2`,
  `PaperLib.Optimization.not_posDef_hessianMat_boxLogBarrier_of_weight_zero_fin2`,
  `PaperLib.Optimization.exists_not_barrier_le_of_eq_param`.
-/

public section

open Filter Optimization Set
open scoped ContDiff Matrix Topology

namespace PaperLib.Optimization

/-! ### 1. Scalar two-sided logarithmic barrier on `(l, u)` -/

section ScalarBoxLogBarrier

/-- Scalar two-sided logarithmic barrier `-γ * (log (z - l) + log (u - z))` on `(l, u)`. -/
@[expose]
noncomputable def scalarBoxLogBarrier (l u γ z : ℝ) : ℝ :=
  -γ * (Real.log (z - l) + Real.log (u - z))

/-- Definitional unfolding for `scalarBoxLogBarrier`. -/
theorem scalarBoxLogBarrier_def (l u γ z : ℝ) :
    scalarBoxLogBarrier l u γ z = -γ * (Real.log (z - l) + Real.log (u - z)) := rfl

@[grind =] theorem scalarBoxLogBarrier_apply (l u γ z : ℝ) :
    scalarBoxLogBarrier l u γ z = -γ * (Real.log (z - l) + Real.log (u - z)) := rfl

@[simp, grind =] theorem scalarBoxLogBarrier_zero (l u z : ℝ) :
    scalarBoxLogBarrier l u 0 z = 0 := by
  simp [scalarBoxLogBarrier_def]

/-- First derivative `-γ * ((z - l)⁻¹ - (u - z)⁻¹)` of `scalarBoxLogBarrier l u γ` on `(l, u)`. -/
@[expose]
noncomputable def scalarBoxLogBarrierDeriv (l u γ z : ℝ) : ℝ :=
  -γ * ((z - l)⁻¹ - (u - z)⁻¹)

/-- Definitional unfolding for `scalarBoxLogBarrierDeriv`. -/
theorem scalarBoxLogBarrierDeriv_def (l u γ z : ℝ) :
    scalarBoxLogBarrierDeriv l u γ z = -γ * ((z - l)⁻¹ - (u - z)⁻¹) := rfl

@[grind =] theorem scalarBoxLogBarrierDeriv_apply (l u γ z : ℝ) :
    scalarBoxLogBarrierDeriv l u γ z = -γ * ((z - l)⁻¹ - (u - z)⁻¹) := rfl

@[simp, grind =] theorem scalarBoxLogBarrierDeriv_zero (l u z : ℝ) :
    scalarBoxLogBarrierDeriv l u 0 z = 0 := by
  simp [scalarBoxLogBarrierDeriv_def]

/-- Second derivative `γ * ((z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2)` of `scalarBoxLogBarrier l u γ` on
`(l, u)`. -/
@[expose]
noncomputable def scalarBoxLogBarrierSecondDeriv (l u γ z : ℝ) : ℝ :=
  γ * ((z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2)

/-- Definitional unfolding for `scalarBoxLogBarrierSecondDeriv`. -/
theorem scalarBoxLogBarrierSecondDeriv_def (l u γ z : ℝ) :
    scalarBoxLogBarrierSecondDeriv l u γ z = γ * ((z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2) := rfl

@[grind =] theorem scalarBoxLogBarrierSecondDeriv_apply (l u γ z : ℝ) :
    scalarBoxLogBarrierSecondDeriv l u γ z = γ * ((z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2) := rfl

@[simp, grind =] theorem scalarBoxLogBarrierSecondDeriv_zero (l u z : ℝ) :
    scalarBoxLogBarrierSecondDeriv l u 0 z = 0 := by
  simp [scalarBoxLogBarrierSecondDeriv_def]

/-- Exact derivative of `scalarBoxLogBarrier l u γ` at any interior point `z ∈ Set.Ioo l u`. -/
theorem hasDerivAt_scalarBoxLogBarrier (l u γ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo l u) :
    HasDerivAt (scalarBoxLogBarrier l u γ) (scalarBoxLogBarrierDeriv l u γ z) z := by
  have hzl : z - l ≠ 0 := (sub_pos.mpr hz.1).ne'
  have huz : u - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (y - l)) (z - l)⁻¹ z := by
    simpa [one_div] using ((hasDerivAt_id z).sub_const l).log hzl
  have hsub : HasDerivAt (fun y : ℝ ↦ u - y) (-1) z := by
    simpa using (hasDerivAt_const z u).fun_sub (hasDerivAt_id z)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (u - y)) (-(u - z)⁻¹) z := by
    simpa [neg_div, one_div] using hsub.log huz
  have hadd : HasDerivAt (fun y : ℝ ↦ Real.log (y - l) + Real.log (u - y))
      ((z - l)⁻¹ - (u - z)⁻¹) z := by
    simpa [sub_eq_add_neg] using h1.fun_add h2
  rw [show scalarBoxLogBarrier l u γ = fun y ↦ -γ * (Real.log (y - l) + Real.log (u - y)) from
    funext (scalarBoxLogBarrier_def l u γ), scalarBoxLogBarrierDeriv_def]
  exact hadd.const_mul (-γ)

/-- `deriv` formula for `scalarBoxLogBarrier l u γ` at `z ∈ Set.Ioo l u`. -/
theorem deriv_scalarBoxLogBarrier (l u γ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo l u) :
    deriv (scalarBoxLogBarrier l u γ) z = scalarBoxLogBarrierDeriv l u γ z :=
  (hasDerivAt_scalarBoxLogBarrier l u γ hz).deriv

/-- Exact derivative of `scalarBoxLogBarrierDeriv l u γ` at any interior point
`z ∈ Set.Ioo l u`. -/
theorem hasDerivAt_scalarBoxLogBarrierDeriv (l u γ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo l u) :
    HasDerivAt (scalarBoxLogBarrierDeriv l u γ) (scalarBoxLogBarrierSecondDeriv l u γ z) z := by
  have hzl : z - l ≠ 0 := (sub_pos.mpr hz.1).ne'
  have huz : u - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - l)⁻¹) (-(z - l)⁻¹ ^ 2) z := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - l) 1 z := by
      simpa using (hasDerivAt_id z).sub_const l
    convert hsub.fun_inv hzl using 1
    field_simp [hzl]
  have hsub1 : HasDerivAt (fun y : ℝ ↦ u - y) (-1) z := by
    simpa using (hasDerivAt_const z u).fun_sub (hasDerivAt_id z)
  have h2 : HasDerivAt (fun y : ℝ ↦ (u - y)⁻¹) ((u - z)⁻¹ ^ 2) z := by
    convert hsub1.fun_inv huz using 1
    field_simp [huz]
  have hsub : HasDerivAt (fun y : ℝ ↦ (y - l)⁻¹ - (u - y)⁻¹)
      (-((z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2)) z := by
    convert h1.fun_sub h2 using 1
    ring
  rw [show scalarBoxLogBarrierDeriv l u γ = fun y ↦ -γ * ((y - l)⁻¹ - (u - y)⁻¹) from
    funext (scalarBoxLogBarrierDeriv_def l u γ), scalarBoxLogBarrierSecondDeriv_def]
  convert hsub.const_mul (-γ) using 1
  ring

/-- `deriv` formula for `scalarBoxLogBarrierDeriv l u γ` at `z ∈ Set.Ioo l u`. -/
theorem deriv_scalarBoxLogBarrierDeriv (l u γ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo l u) :
    deriv (scalarBoxLogBarrierDeriv l u γ) z = scalarBoxLogBarrierSecondDeriv l u γ z :=
  (hasDerivAt_scalarBoxLogBarrierDeriv l u γ hz).deriv

/-- Second iterated derivative of `scalarBoxLogBarrier l u γ` at `z ∈ Set.Ioo l u`. -/
theorem iteratedDeriv_two_scalarBoxLogBarrier (l u γ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo l u) :
    iteratedDeriv 2 (scalarBoxLogBarrier l u γ) z = scalarBoxLogBarrierSecondDeriv l u γ z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (scalarBoxLogBarrier l u γ) =ᶠ[𝓝 z] scalarBoxLogBarrierDeriv l u γ := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact deriv_scalarBoxLogBarrier l u γ hy
  rw [hev.deriv_eq]
  exact deriv_scalarBoxLogBarrierDeriv l u γ hz

/-- On `(l, u)`, `scalarBoxLogBarrier l u γ` is `C^n` for every smoothness order `n : ℕ∞ω`. -/
theorem contDiffAt_scalarBoxLogBarrier {n : ℕ∞ω} (l u γ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo l u) :
    ContDiffAt ℝ n (scalarBoxLogBarrier l u γ) z := by
  have h1 : ContDiffAt ℝ n (fun y : ℝ ↦ Real.log (y - l)) z :=
    (contDiffAt_id.sub contDiffAt_const).log (sub_pos.mpr hz.1).ne'
  have h2 : ContDiffAt ℝ n (fun y : ℝ ↦ Real.log (u - y)) z :=
    (contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr hz.2).ne'
  rw [show scalarBoxLogBarrier l u γ = fun y ↦ -γ * (Real.log (y - l) + Real.log (u - y)) from
    funext (scalarBoxLogBarrier_def l u γ)]
  exact contDiffAt_const.mul (h1.add h2)

/-- `scalarBoxLogBarrier l u γ` is `C^n` on `Set.Ioo l u` for every `n : ℕ∞ω`. -/
theorem contDiffOn_scalarBoxLogBarrier {n : ℕ∞ω} (l u γ : ℝ) :
    ContDiffOn ℝ n (scalarBoxLogBarrier l u γ) (Set.Ioo l u) := fun _ hz ↦
  (contDiffAt_scalarBoxLogBarrier l u γ hz).contDiffWithinAt

/-- Strict positivity of `scalarBoxLogBarrierSecondDeriv` on `(l, u)` when `0 < γ`. -/
theorem scalarBoxLogBarrierSecondDeriv_pos {l u γ z : ℝ} (hγ : 0 < γ) (hz : z ∈ Set.Ioo l u) :
    0 < scalarBoxLogBarrierSecondDeriv l u γ z := by
  have h1 : 0 < (z - l)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hz.1))
  have h2 : 0 < (u - z)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hz.2))
  rw [scalarBoxLogBarrierSecondDeriv_def]
  exact mul_pos hγ (add_pos h1 h2)

/-- Nonnegativity of `scalarBoxLogBarrierSecondDeriv` whenever `0 ≤ γ`. -/
theorem scalarBoxLogBarrierSecondDeriv_nonneg (l u : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    0 ≤ scalarBoxLogBarrierSecondDeriv l u γ z := by
  rw [scalarBoxLogBarrierSecondDeriv_def]
  positivity

/-- For `0 < γ`, `scalarBoxLogBarrierDeriv l u γ` is strictly increasing on `Set.Ioo l u`. -/
theorem strictMonoOn_scalarBoxLogBarrierDeriv (l u : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (scalarBoxLogBarrierDeriv l u γ) (Set.Ioo l u) := by
  intro a ha b hb hab
  have hal : 0 < a - l := sub_pos.mpr ha.1
  have hbu : 0 < u - b := sub_pos.mpr hb.2
  have h1 : (b - l)⁻¹ < (a - l)⁻¹ := inv_strictAnti₀ hal (sub_lt_sub_right hab l)
  have h2 : (u - a)⁻¹ < (u - b)⁻¹ := inv_strictAnti₀ hbu (sub_lt_sub_left hab u)
  rw [scalarBoxLogBarrierDeriv_def, scalarBoxLogBarrierDeriv_def]
  nlinarith

/-- For `0 ≤ γ`, `scalarBoxLogBarrierDeriv l u γ` is monotone on `Set.Ioo l u`. -/
theorem monotoneOn_scalarBoxLogBarrierDeriv (l u : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    MonotoneOn (scalarBoxLogBarrierDeriv l u γ) (Set.Ioo l u) := by
  rcases eq_or_lt_of_le hγ with rfl | hpos
  · intro a _ b _ _; simp
  · exact (strictMonoOn_scalarBoxLogBarrierDeriv l u hpos).monotoneOn

/-- For `0 < γ`, `scalarBoxLogBarrier l u γ` is strictly convex on `Set.Ioo l u`. -/
theorem strictConvexOn_scalarBoxLogBarrier (l u : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    StrictConvexOn ℝ (Set.Ioo l u) (scalarBoxLogBarrier l u γ) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo l u)
    (fun z hz ↦ (hasDerivAt_scalarBoxLogBarrier l u γ hz).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]
  intro a ha b hb hab
  rw [deriv_scalarBoxLogBarrier l u γ ha, deriv_scalarBoxLogBarrier l u γ hb]
  exact strictMonoOn_scalarBoxLogBarrierDeriv l u hγ ha hb hab

/-- For `0 ≤ γ`, `scalarBoxLogBarrier l u γ` is convex on `Set.Ioo l u`. -/
theorem convexOn_scalarBoxLogBarrier (l u : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ (Set.Ioo l u) (scalarBoxLogBarrier l u γ) := by
  rcases eq_or_lt_of_le hγ with rfl | hpos
  · simpa only [funext (scalarBoxLogBarrier_zero l u)] using
      convexOn_const (0 : ℝ) (convex_Ioo l u)
  · exact (strictConvexOn_scalarBoxLogBarrier l u hpos).convexOn

/-- Stationarity of `scalarBoxLogBarrier l u γ` at the interval midpoint `(l + u) / 2`. -/
theorem scalarBoxLogBarrierDeriv_midpoint_eq_zero (l u γ : ℝ) :
    scalarBoxLogBarrierDeriv l u γ ((l + u) / 2) = 0 := by
  rw [scalarBoxLogBarrierDeriv_def, show (l + u) / 2 - l = u - (l + u) / 2 by ring, sub_self,
    mul_zero]

/-- When `0 ≤ γ` and `l < u`, the midpoint `(l + u) / 2` minimizes `scalarBoxLogBarrier l u γ`
globally over `Set.Ioo l u`. -/
theorem isMinOn_scalarBoxLogBarrier_midpoint (l u : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hlu : l < u) :
    IsMinOn (scalarBoxLogBarrier l u γ) (Set.Ioo l u) ((l + u) / 2) := by
  have hm : (l + u) / 2 ∈ Set.Ioo l u := ⟨by linarith, by linarith⟩
  refine (convexOn_scalarBoxLogBarrier l u hγ).isMinOn_of_rightDeriv_eq_zero
    (by rwa [isOpen_Ioo.interior_eq]) ?_
  rw [(hasDerivAt_scalarBoxLogBarrier l u γ hm).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi _), scalarBoxLogBarrierDeriv_midpoint_eq_zero]

/-- When `0 < γ`, the midpoint `(l + u) / 2` is the strict global minimizer of
`scalarBoxLogBarrier l u γ` on `Set.Ioo l u`. -/
theorem scalarBoxLogBarrier_midpoint_lt {l u γ z : ℝ} (hγ : 0 < γ) (hz : z ∈ Set.Ioo l u)
    (hne : z ≠ (l + u) / 2) :
    scalarBoxLogBarrier l u γ ((l + u) / 2) < scalarBoxLogBarrier l u γ z := by
  have hlu : l < u := hz.1.trans hz.2
  have hm : (l + u) / 2 ∈ Set.Ioo l u := ⟨by linarith, by linarith⟩
  have hmin := isMinOn_scalarBoxLogBarrier_midpoint l u hγ.le hlu
  refine lt_of_le_of_ne (hmin hz) fun heq ↦ hne ?_
  have hzmin : IsMinOn (scalarBoxLogBarrier l u γ) (Set.Ioo l u) z := fun y hy ↦
    heq ▸ hmin hy
  exact (strictConvexOn_scalarBoxLogBarrier l u hγ).eq_of_isMinOn hzmin hmin hz hm

/-- Repulsion toward the interior on the left half `(l, (l + u) / 2)`: for `0 < γ`, the negative
gradient `-scalarBoxLogBarrierDeriv l u γ z` is strictly positive. -/
theorem neg_scalarBoxLogBarrierDeriv_pos_of_mem_Ioo_left {l u γ z : ℝ} (hγ : 0 < γ)
    (hz : z ∈ Set.Ioo l ((l + u) / 2)) :
    0 < -scalarBoxLogBarrierDeriv l u γ z := by
  have hzl : 0 < z - l := sub_pos.mpr hz.1
  have hlt : z - l < u - z := by linarith [hz.2]
  have hinv : (u - z)⁻¹ < (z - l)⁻¹ := inv_strictAnti₀ hzl hlt
  rw [scalarBoxLogBarrierDeriv_def, neg_mul, neg_neg]
  exact mul_pos hγ (sub_pos.mpr hinv)

/-- Repulsion toward the interior on the right half `((l + u) / 2, u)`: for `0 < γ`, the negative
gradient `-scalarBoxLogBarrierDeriv l u γ z` is strictly negative. -/
theorem neg_scalarBoxLogBarrierDeriv_neg_of_mem_Ioo_right {l u γ z : ℝ} (hγ : 0 < γ)
    (hz : z ∈ Set.Ioo ((l + u) / 2) u) :
    -scalarBoxLogBarrierDeriv l u γ z < 0 := by
  have huz : 0 < u - z := sub_pos.mpr hz.2
  have hlt : u - z < z - l := by linarith [hz.1]
  have hinv : (z - l)⁻¹ < (u - z)⁻¹ := inv_strictAnti₀ huz hlt
  rw [scalarBoxLogBarrierDeriv_def, neg_mul, neg_neg]
  exact mul_neg_of_pos_of_neg hγ (sub_neg.mpr hinv)

private lemma tendsto_sub_const_nhdsGT (l : ℝ) :
    Tendsto (fun z : ℝ ↦ z - l) (𝓝[>] l) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ hz ↦ sub_pos.mpr hz⟩
  have hc : ContinuousAt (fun z : ℝ ↦ z - l) l := continuousAt_id.sub continuousAt_const
  simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi l))

private lemma tendsto_const_sub_nhdsLT (u : ℝ) :
    Tendsto (fun z : ℝ ↦ u - z) (𝓝[<] u) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ hz ↦ sub_pos.mpr hz⟩
  have hc : ContinuousAt (fun z : ℝ ↦ u - z) u := continuousAt_const.sub continuousAt_id
  simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio u))

/-- Boundary blowup of `scalarBoxLogBarrier` at the left endpoint `l` (`z → l⁺`) when `l < u` and
`0 < γ`. -/
theorem tendsto_scalarBoxLogBarrier_nhdsGT_left {l u γ : ℝ} (hlu : l < u) (hγ : 0 < γ) :
    Tendsto (scalarBoxLogBarrier l u γ) (𝓝[>] l) atTop := by
  have h1 : Tendsto (fun z : ℝ ↦ Real.log (z - l)) (𝓝[>] l) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_sub_const_nhdsGT l)
  have h2 : Tendsto (fun z : ℝ ↦ Real.log (u - z)) (𝓝[>] l) (𝓝 (Real.log (u - l))) :=
    ((Real.continuousAt_log (sub_pos.mpr hlu).ne').tendsto.comp
      (continuousAt_const.sub (continuousAt_id (x := l))).tendsto).mono_left nhdsWithin_le_nhds
  rw [show scalarBoxLogBarrier l u γ = fun z ↦ -γ * (Real.log (z - l) + Real.log (u - z)) from
    funext (scalarBoxLogBarrier_def l u γ)]
  exact (h1.atBot_add h2).const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)

/-- Boundary blowup of `scalarBoxLogBarrier` at the right endpoint `u` (`z → u⁻`) when `l < u` and
`0 < γ`. -/
theorem tendsto_scalarBoxLogBarrier_nhdsLT_right {l u γ : ℝ} (hlu : l < u) (hγ : 0 < γ) :
    Tendsto (scalarBoxLogBarrier l u γ) (𝓝[<] u) atTop := by
  have h1 : Tendsto (fun z : ℝ ↦ Real.log (z - l)) (𝓝[<] u) (𝓝 (Real.log (u - l))) :=
    ((Real.continuousAt_log (sub_pos.mpr hlu).ne').tendsto.comp
      ((continuousAt_id (x := u)).sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ ↦ Real.log (u - z)) (𝓝[<] u) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_const_sub_nhdsLT u)
  rw [show scalarBoxLogBarrier l u γ = fun z ↦ -γ * (Real.log (z - l) + Real.log (u - z)) from
    funext (scalarBoxLogBarrier_def l u γ)]
  exact (h1.add_atBot h2).const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)

/-- Curvature blowup of `scalarBoxLogBarrierSecondDeriv` as `z → l⁺` when `0 < γ`. -/
theorem tendsto_scalarBoxLogBarrierSecondDeriv_nhdsGT_left (l u : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (scalarBoxLogBarrierSecondDeriv l u γ) (𝓝[>] l) atTop := by
  have hinv : Tendsto (fun z : ℝ ↦ (z - l)⁻¹) (𝓝[>] l) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_sub_const_nhdsGT l)
  have hsq : Tendsto (fun z : ℝ ↦ (z - l)⁻¹ ^ 2) (𝓝[>] l) atTop := by
    simpa only [sq] using hinv.atTop_mul_atTop₀ hinv
  have hle : Tendsto (fun z : ℝ ↦ (z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2) (𝓝[>] l) atTop :=
    tendsto_atTop_mono (fun z ↦ le_add_of_nonneg_right (sq_nonneg _)) hsq
  rw [show scalarBoxLogBarrierSecondDeriv l u γ =
      fun z ↦ γ * ((z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2) from
    funext (scalarBoxLogBarrierSecondDeriv_def l u γ)]
  exact hle.const_mul_atTop hγ

/-- Curvature blowup of `scalarBoxLogBarrierSecondDeriv` as `z → u⁻` when `0 < γ`. -/
theorem tendsto_scalarBoxLogBarrierSecondDeriv_nhdsLT_right (l u : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (scalarBoxLogBarrierSecondDeriv l u γ) (𝓝[<] u) atTop := by
  have hinv : Tendsto (fun z : ℝ ↦ (u - z)⁻¹) (𝓝[<] u) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_const_sub_nhdsLT u)
  have hsq : Tendsto (fun z : ℝ ↦ (u - z)⁻¹ ^ 2) (𝓝[<] u) atTop := by
    simpa only [sq] using hinv.atTop_mul_atTop₀ hinv
  have hle : Tendsto (fun z : ℝ ↦ (z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2) (𝓝[<] u) atTop :=
    tendsto_atTop_mono (fun z ↦ le_add_of_nonneg_left (sq_nonneg _)) hsq
  rw [show scalarBoxLogBarrierSecondDeriv l u γ =
      fun z ↦ γ * ((z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2) from
    funext (scalarBoxLogBarrierSecondDeriv_def l u γ)]
  exact hle.const_mul_atTop hγ

/-- Positivity of the two-sided slack `min (z - l) (u - z)` for `z ∈ Set.Ioo l u`. -/
theorem min_sub_pos_of_mem_Ioo {l u z : ℝ} (hz : z ∈ Set.Ioo l u) :
    0 < min (z - l) (u - z) :=
  lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)

/-- Slack-to-curvature lower bound on `(l, u)`: for `0 ≤ γ` and `s = min (z - l) (u - z)`,
`γ / s ^ 2 ≤ scalarBoxLogBarrierSecondDeriv l u γ z`. -/
theorem div_min_sub_sq_le_scalarBoxLogBarrierSecondDeriv {l u γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : z ∈ Set.Ioo l u) :
    γ / min (z - l) (u - z) ^ 2 ≤ scalarBoxLogBarrierSecondDeriv l u γ z := by
  set s : ℝ := min (z - l) (u - z)
  have hs : 0 < s := min_sub_pos_of_mem_Ioo hz
  have hinv_le : s⁻¹ ^ 2 ≤ (z - l)⁻¹ ^ 2 + (u - z)⁻¹ ^ 2 := by
    rcases min_cases (z - l) (u - z) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [← hmin]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [← hmin]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [scalarBoxLogBarrierSecondDeriv_def, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left hinv_le hγ

end ScalarBoxLogBarrier

/-! ### 2. Separable subset box logarithmic barrier -/

section BoxLogBarrierBasic

variable {ι : Type*}

/-- Separable two-sided logarithmic barrier over a subset `I : Finset ι`:
`boxLogBarrier I l u μ x = -∑ i ∈ I, μ i * (log (x i - l i) + log (u i - x i))`. -/
@[expose]
noncomputable def boxLogBarrier (I : Finset ι) (l u μ x : ι → ℝ) : ℝ :=
  -∑ i ∈ I, μ i * (Real.log (x i - l i) + Real.log (u i - x i))

/-- Definitional unfolding for `boxLogBarrier`. -/
theorem boxLogBarrier_def (I : Finset ι) (l u μ x : ι → ℝ) :
    boxLogBarrier I l u μ x =
      -∑ i ∈ I, μ i * (Real.log (x i - l i) + Real.log (u i - x i)) := rfl

@[grind =] theorem boxLogBarrier_apply (I : Finset ι) (l u μ x : ι → ℝ) :
    boxLogBarrier I l u μ x =
      -∑ i ∈ I, μ i * (Real.log (x i - l i) + Real.log (u i - x i)) := rfl

@[simp, grind =] theorem boxLogBarrier_empty (l u μ x : ι → ℝ) :
    boxLogBarrier ∅ l u μ x = 0 := by
  simp [boxLogBarrier_def]

@[simp, grind =] theorem boxLogBarrier_zero (I : Finset ι) (l u x : ι → ℝ) :
    boxLogBarrier I l u 0 x = 0 := by
  simp [boxLogBarrier_def]

/-- Expression of `boxLogBarrier` as a sum of scalar two-sided barriers over `I`. -/
theorem boxLogBarrier_eq_sum (I : Finset ι) (l u μ x : ι → ℝ) :
    boxLogBarrier I l u μ x = ∑ i ∈ I, scalarBoxLogBarrier (l i) (u i) (μ i) (x i) := by
  rw [boxLogBarrier_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarBoxLogBarrier_def]; ring

section Decidable

variable [DecidableEq ι]

/-- Coordinatewise gradient vector of `boxLogBarrier I l u μ` at `x`. -/
@[expose]
noncomputable def boxLogBarrierGrad (I : Finset ι) (l u μ x : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ I then scalarBoxLogBarrierDeriv (l i) (u i) (μ i) (x i) else 0

/-- Definitional unfolding for `boxLogBarrierGrad`. -/
theorem boxLogBarrierGrad_def (I : Finset ι) (l u μ x : ι → ℝ) :
    boxLogBarrierGrad I l u μ x =
      fun i ↦ if i ∈ I then scalarBoxLogBarrierDeriv (l i) (u i) (μ i) (x i) else 0 := rfl

@[simp, grind =] theorem boxLogBarrierGrad_apply (I : Finset ι) (l u μ x : ι → ℝ) (i : ι) :
    boxLogBarrierGrad I l u μ x i =
      if i ∈ I then scalarBoxLogBarrierDeriv (l i) (u i) (μ i) (x i) else 0 := rfl

@[simp, grind =] theorem boxLogBarrierGrad_empty (l u μ x : ι → ℝ) :
    boxLogBarrierGrad ∅ l u μ x = 0 := by
  ext i; simp

@[simp, grind =] theorem boxLogBarrierGrad_zero (I : Finset ι) (l u x : ι → ℝ) :
    boxLogBarrierGrad I l u 0 x = 0 := by
  ext i; simp

/-- Coordinatewise diagonal Hessian entries of `boxLogBarrier I l u μ` at `x`. -/
@[expose]
noncomputable def boxLogBarrierDiagHessian (I : Finset ι) (l u μ x : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ I then scalarBoxLogBarrierSecondDeriv (l i) (u i) (μ i) (x i) else 0

/-- Definitional unfolding for `boxLogBarrierDiagHessian`. -/
theorem boxLogBarrierDiagHessian_def (I : Finset ι) (l u μ x : ι → ℝ) :
    boxLogBarrierDiagHessian I l u μ x =
      fun i ↦ if i ∈ I then scalarBoxLogBarrierSecondDeriv (l i) (u i) (μ i) (x i) else 0 :=
  rfl

@[simp, grind =] theorem boxLogBarrierDiagHessian_apply (I : Finset ι) (l u μ x : ι → ℝ)
    (i : ι) : boxLogBarrierDiagHessian I l u μ x i =
      if i ∈ I then scalarBoxLogBarrierSecondDeriv (l i) (u i) (μ i) (x i) else 0 := rfl

@[simp, grind =] theorem boxLogBarrierDiagHessian_empty (l u μ x : ι → ℝ) :
    boxLogBarrierDiagHessian ∅ l u μ x = 0 := by
  ext i; simp

@[simp, grind =] theorem boxLogBarrierDiagHessian_zero (I : Finset ι) (l u x : ι → ℝ) :
    boxLogBarrierDiagHessian I l u 0 x = 0 := by
  ext i; simp

/-- Positive semidefiniteness of `Matrix.diagonal (boxLogBarrierDiagHessian I l u μ x)` when
`∀ i ∈ I, 0 ≤ μ i`. -/
theorem posSemidef_diagonal_boxLogBarrierDiagHessian {I : Finset ι} {l u μ x : ι → ℝ}
    (hμ : ∀ i ∈ I, 0 ≤ μ i) :
    (Matrix.diagonal (boxLogBarrierDiagHessian I l u μ x)).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  by_cases hi : i ∈ I
  · simp only [boxLogBarrierDiagHessian_apply, hi, ↓reduceIte]
    exact scalarBoxLogBarrierSecondDeriv_nonneg (l i) (u i) (hμ i hi) (x i)
  · simp [boxLogBarrierDiagHessian_apply, hi]

/-- Equivalent entrywise positivity criterion for `PosDef` of the diagonal Hessian. -/
theorem posDef_diagonal_boxLogBarrierDiagHessian_iff (I : Finset ι) (l u μ x : ι → ℝ) :
    (Matrix.diagonal (boxLogBarrierDiagHessian I l u μ x)).PosDef ↔
      ∀ i : ι, 0 < boxLogBarrierDiagHessian I l u μ x i :=
  Matrix.posDef_diagonal_iff

end Decidable

/-- Convexity of `boxLogBarrier I l u μ` on the open box
`{x : ι → ℝ | ∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)}` when `∀ i ∈ I, 0 ≤ μ i`. -/
theorem convexOn_boxLogBarrier (I : Finset ι) (l u : ι → ℝ) {μ : ι → ℝ}
    (hμ : ∀ i ∈ I, 0 ≤ μ i) :
    ConvexOn ℝ {x : ι → ℝ | ∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)} (boxLogBarrier I l u μ) := by
  refine ⟨fun x hx y hy a b ha hb hab i hi ↦
    convex_Ioo (l i) (u i) (hx i hi) (hy i hi) ha hb hab, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [boxLogBarrier_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact (convexOn_scalarBoxLogBarrier (l i) (u i) (hμ i hi)).2 (hx i hi) (hy i hi) ha hb hab

/-- Convexity of `x ↦ boxLogBarrier I l u μ x.ofLp` on the open box in `EuclideanSpace ℝ ι`
when `∀ i ∈ I, 0 ≤ μ i`. -/
theorem convexOn_boxLogBarrier_ofLp (I : Finset ι) (l u : ι → ℝ) {μ : ι → ℝ}
    (hμ : ∀ i ∈ I, 0 ≤ μ i) :
    ConvexOn ℝ {x : EuclideanSpace ℝ ι | ∀ i ∈ I, x.ofLp i ∈ Set.Ioo (l i) (u i)}
      (fun x : EuclideanSpace ℝ ι ↦ boxLogBarrier I l u μ x.ofLp) := by
  refine ⟨fun x hx y hy a b ha hb hab i hi ↦
    convex_Ioo (l i) (u i) (hx i hi) (hy i hi) ha hb hab, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (convexOn_boxLogBarrier I l u hμ).2 hx hy ha hb hab

end BoxLogBarrierBasic

section BoxLogBarrierCalculus

private noncomputable def boxLogBarrierTerm {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (l u μ : ι → ℝ) (i : ι) : ℝ → ℝ :=
  fun t ↦ if i ∈ I then scalarBoxLogBarrier (l i) (u i) (μ i) t else 0

private lemma contDiffAt_boxLogBarrierTerm {ι : Type*} [DecidableEq ι] {n : ℕ∞ω}
    (I : Finset ι) (l u μ x : ι → ℝ) (hx : ∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)) (i : ι) :
    ContDiffAt ℝ n (boxLogBarrierTerm I l u μ i) (x i) := by
  by_cases hi : i ∈ I
  · have hterm : boxLogBarrierTerm I l u μ i = scalarBoxLogBarrier (l i) (u i) (μ i) := by
      ext t; simp [boxLogBarrierTerm, hi]
    rw [hterm]
    exact contDiffAt_scalarBoxLogBarrier (l i) (u i) (μ i) (hx i hi)
  · have hterm : boxLogBarrierTerm I l u μ i = fun _ ↦ 0 := by
      ext t; simp [boxLogBarrierTerm, hi]
    rw [hterm]
    exact contDiffAt_const

private lemma deriv_deriv_boxLogBarrierTerm {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (l u μ x : ι → ℝ) (hx : ∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)) (i : ι) :
    deriv (deriv (boxLogBarrierTerm I l u μ i)) (x i) =
      boxLogBarrierDiagHessian I l u μ x i := by
  by_cases hi : i ∈ I
  · have hterm : boxLogBarrierTerm I l u μ i = scalarBoxLogBarrier (l i) (u i) (μ i) := by
      ext t; simp [boxLogBarrierTerm, hi]
    rw [hterm]
    have hev : deriv (scalarBoxLogBarrier (l i) (u i) (μ i)) =ᶠ[𝓝 (x i)]
        scalarBoxLogBarrierDeriv (l i) (u i) (μ i) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hx i hi)] with t ht
      exact deriv_scalarBoxLogBarrier (l i) (u i) (μ i) ht
    rw [hev.deriv_eq, deriv_scalarBoxLogBarrierDeriv (l i) (u i) (μ i) (hx i hi)]
    simp [hi]
  · have hterm : boxLogBarrierTerm I l u μ i = fun _ ↦ 0 := by
      ext t; simp [boxLogBarrierTerm, hi]
    simp [hterm, hi]

private lemma boxLogBarrier_eq_sum_term {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (l u μ x : ι → ℝ) :
    boxLogBarrier I l u μ x = ∑ i : ι, boxLogBarrierTerm I l u μ i (x i) := by
  rw [boxLogBarrier_eq_sum]
  simp only [boxLogBarrierTerm, Finset.sum_ite_mem, Finset.univ_inter]

/-- On the open box `{x | ∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)}`, `boxLogBarrier I l u μ` is `C^n`
for every `n : ℕ∞ω`. -/
theorem contDiffAt_boxLogBarrier {ι : Type*} [Fintype ι] {n : ℕ∞ω} {I : Finset ι}
    {l u μ x : ι → ℝ} (hx : ∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)) :
    ContDiffAt ℝ n (boxLogBarrier I l u μ) x := by
  classical
  rw [show boxLogBarrier I l u μ = fun z : ι → ℝ ↦ ∑ i : ι, boxLogBarrierTerm I l u μ i (z i) from
    funext (boxLogBarrier_eq_sum_term I l u μ)]
  exact ContDiffAt.sum fun i _ ↦
    (contDiffAt_boxLogBarrierTerm I l u μ x hx i).comp x (contDiffAt_apply ℝ (fun _ : ι ↦ ℝ) i x)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact Fréchet derivative of `boxLogBarrier I l u μ` on `ι → ℝ` at any interior point
`∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)`. -/
theorem hasFDerivAt_boxLogBarrier {I : Finset ι} {l u μ x : ι → ℝ}
    (hx : ∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)) :
    HasFDerivAt (boxLogBarrier I l u μ)
      (∑ i : ι, boxLogBarrierGrad I l u μ x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  rw [show boxLogBarrier I l u μ = fun z : ι → ℝ ↦ ∑ i : ι, boxLogBarrierTerm I l u μ i (z i) from
    funext (boxLogBarrier_eq_sum_term I l u μ)]
  refine TauCeti.hasFDerivAt_sum_comp_eval fun i ↦ ?_
  by_cases hi : i ∈ I
  · have hterm : boxLogBarrierTerm I l u μ i = scalarBoxLogBarrier (l i) (u i) (μ i) := by
      ext t; simp [boxLogBarrierTerm, hi]
    simp only [hterm, boxLogBarrierGrad_apply, hi, ↓reduceIte]
    exact hasDerivAt_scalarBoxLogBarrier (l i) (u i) (μ i) (hx i hi)
  · have hterm : boxLogBarrierTerm I l u μ i = fun _ ↦ 0 := by
      ext t; simp [boxLogBarrierTerm, hi]
    simp only [hterm, boxLogBarrierGrad_apply, hi, ↓reduceIte]
    exact hasDerivAt_const (x i) (0 : ℝ)

/-- Directional evaluation of `fderiv ℝ (boxLogBarrier I l u μ) x` as a dot product with
`boxLogBarrierGrad`. -/
theorem fderiv_boxLogBarrier_apply {I : Finset ι} {l u μ x : ι → ℝ}
    (hx : ∀ i ∈ I, x i ∈ Set.Ioo (l i) (u i)) (v : ι → ℝ) :
    fderiv ℝ (boxLogBarrier I l u μ) x v = boxLogBarrierGrad I l u μ x ⬝ᵥ v := by
  rw [(hasFDerivAt_boxLogBarrier hx).fderiv]
  simp [dotProduct]

/-- Exact Fréchet derivative of `x ↦ boxLogBarrier I l u μ x.ofLp` on `EuclideanSpace ℝ ι` at
any interior point `∀ i ∈ I, x.ofLp i ∈ Set.Ioo (l i) (u i)`. -/
theorem hasFDerivAt_boxLogBarrier_ofLp {I : Finset ι} {l u μ : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hx : ∀ i ∈ I, x.ofLp i ∈ Set.Ioo (l i) (u i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ boxLogBarrier I l u μ y.ofLp)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (boxLogBarrierGrad I l u μ x.ofLp))) x := by
  have hpi := (hasFDerivAt_boxLogBarrier (I := I) (l := l) (u := u) (μ := μ) hx).comp x
    (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) (E := fun _ : ι ↦ ℝ) 2 x)
  refine hpi.congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Exact Euclidean gradient relation `HasGradientAt` for `x ↦ boxLogBarrier I l u μ x.ofLp`. -/
theorem hasGradientAt_boxLogBarrier {I : Finset ι} {l u μ : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hx : ∀ i ∈ I, x.ofLp i ∈ Set.Ioo (l i) (u i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ boxLogBarrier I l u μ y.ofLp)
      (WithLp.toLp 2 (boxLogBarrierGrad I l u μ x.ofLp)) x := by
  simpa using (hasFDerivAt_boxLogBarrier_ofLp (I := I) (l := l) (u := u) (μ := μ) hx).hasGradientAt

/-- Coordinate formula for the Euclidean gradient of `boxLogBarrier` on `EuclideanSpace ℝ ι`. -/
theorem gradient_boxLogBarrier {I : Finset ι} {l u μ : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hx : ∀ i ∈ I, x.ofLp i ∈ Set.Ioo (l i) (u i)) :
    (gradient (fun y : EuclideanSpace ℝ ι ↦ boxLogBarrier I l u μ y.ofLp) x).ofLp =
      boxLogBarrierGrad I l u μ x.ofLp := by
  rw [(hasGradientAt_boxLogBarrier hx).gradient, WithLp.ofLp_toLp]

/-- Exact diagonal Hessian matrix identity for `boxLogBarrier` on `EuclideanSpace ℝ ι`. -/
theorem hessianMat_boxLogBarrier {I : Finset ι} {l u μ : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hx : ∀ i ∈ I, x.ofLp i ∈ Set.Ioo (l i) (u i)) :
    hessianMat (fun y : EuclideanSpace ℝ ι ↦ boxLogBarrier I l u μ y.ofLp) x =
      Matrix.diagonal (boxLogBarrierDiagHessian I l u μ x.ofLp) := by
  ext i j
  rw [hessianMat_apply, Matrix.diagonal_apply]
  have hofLp : ContDiffAt ℝ 2 (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap.contDiff.contDiffAt
  have hcomp : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ boxLogBarrier I l u μ y.ofLp)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ (boxLogBarrier I l u μ)) x.ofLp (Pi.single j 1) (Pi.single i 1) := by
    have hD1 : fderiv ℝ (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) x =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap :=
      (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) (E := fun _ : ι ↦ ℝ) 2 x).fderiv
    have hD2 : fderiv ℝ (fderiv ℝ (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ))) x = 0 := by
      rw [show fderiv ℝ (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) =
          fun _ ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap from
        funext fun y ↦ (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) (E := fun _ : ι ↦ ℝ) 2 y).fderiv]
      exact fderiv_const_apply _
    have hcomp_eq := TauCeti.fderiv_fderiv_comp_apply (f := boxLogBarrier I l u μ)
      (φ := (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)))
      (contDiffAt_boxLogBarrier (I := I) (l := l) (u := u) (μ := μ) (n := 2) hx)
      hofLp (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    have hsingle : ∀ k : ι,
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap
          (EuclideanSpace.single k (1 : ℝ)) = Pi.single k 1 := fun k ↦ by
      ext r; simp [Pi.single_apply]
    simpa only [Function.comp_def, hD1, hD2, zero_apply, map_zero, add_zero, hsingle] using
      hcomp_eq
  rw [hcomp]
  rw [show boxLogBarrier I l u μ = fun z : ι → ℝ ↦ ∑ k : ι, boxLogBarrierTerm I l u μ k (z k) from
    funext (boxLogBarrier_eq_sum_term I l u μ)]
  rw [TauCeti.fderiv_fderiv_sum_comp_eval_apply
    (fun k ↦ contDiffAt_boxLogBarrierTerm I l u μ x.ofLp hx k)]
  simp only [deriv_deriv_boxLogBarrierTerm I l u μ x.ofLp hx, Pi.single_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hkj]

/-- Positive definiteness of `Matrix.diagonal (boxLogBarrierDiagHessian I l u μ x)` when
`I = Finset.univ`, `∀ i, 0 < μ i`, and `∀ i, x i ∈ Set.Ioo (l i) (u i)`. -/
theorem posDef_diagonal_boxLogBarrierDiagHessian {I : Finset ι} {l u μ x : ι → ℝ}
    (hI : I = Finset.univ) (hμ : ∀ i, 0 < μ i) (hx : ∀ i, x i ∈ Set.Ioo (l i) (u i)) :
    (Matrix.diagonal (boxLogBarrierDiagHessian I l u μ x)).PosDef := by
  subst hI
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  simpa only [boxLogBarrierDiagHessian_apply, Finset.mem_univ, ↓reduceIte] using
    scalarBoxLogBarrierSecondDeriv_pos (hμ i) (hx i)

/-- Positive definiteness of `hessianMat` of `boxLogBarrier` on `EuclideanSpace ℝ ι` under full
index support `I = Finset.univ`, strictly positive weights, and interior coordinates. -/
theorem posDef_hessianMat_boxLogBarrier {I : Finset ι} {l u μ : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hI : I = Finset.univ) (hμ : ∀ i, 0 < μ i) (hx : ∀ i, x.ofLp i ∈ Set.Ioo (l i) (u i)) :
    (hessianMat (fun y : EuclideanSpace ℝ ι ↦ boxLogBarrier I l u μ y.ofLp) x).PosDef := by
  rw [hessianMat_boxLogBarrier fun i _ ↦ hx i]
  exact posDef_diagonal_boxLogBarrierDiagHessian hI hμ hx

end BoxLogBarrierCalculus

/-! ### 3. Fiacco–McCormick barrier-parameter monotonicity -/

section FiaccoMcCormick

variable {α : Type*}

/-- Upper half of the Fiacco–McCormick quantitative sandwich: optimality of `x₁` at parameter `γ₁`
implies `J x₁ - J x₂ ≤ γ₁ * (B x₂ - B x₁)`. -/
theorem sub_le_mul_sub_of_isMinOn_add_smul {J B : α → ℝ} {S : Set α} {γ₁ : ℝ} {x₁ x₂ : α}
    (hx₂ : x₂ ∈ S) (hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁) :
    J x₁ - J x₂ ≤ γ₁ * (B x₂ - B x₁) := by
  have h : J x₁ + γ₁ * B x₁ ≤ J x₂ + γ₁ * B x₂ := hmin₁ hx₂
  linarith

/-- Lower half of the Fiacco–McCormick quantitative sandwich: optimality of `x₂` at parameter `γ₂`
implies `γ₂ * (B x₂ - B x₁) ≤ J x₁ - J x₂`. -/
theorem mul_sub_le_sub_of_isMinOn_add_smul {J B : α → ℝ} {S : Set α} {γ₂ : ℝ} {x₁ x₂ : α}
    (hx₁ : x₁ ∈ S) (hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂) :
    γ₂ * (B x₂ - B x₁) ≤ J x₁ - J x₂ := by
  have h : J x₂ + γ₂ * B x₂ ≤ J x₁ + γ₂ * B x₁ := hmin₂ hx₁
  linarith

/-- Combined Fiacco–McCormick quantitative sandwich:
`γ₂ * (B x₂ - B x₁) ≤ J x₁ - J x₂` and `J x₁ - J x₂ ≤ γ₁ * (B x₂ - B x₁)`. -/
theorem fiaccoMcCormick_sandwich {J B : α → ℝ} {S : Set α} {γ₁ γ₂ : ℝ} {x₁ x₂ : α}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁)
    (hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂) :
    γ₂ * (B x₂ - B x₁) ≤ J x₁ - J x₂ ∧ J x₁ - J x₂ ≤ γ₁ * (B x₂ - B x₁) :=
  ⟨mul_sub_le_sub_of_isMinOn_add_smul hx₁ hmin₂,
   sub_le_mul_sub_of_isMinOn_add_smul hx₂ hmin₁⟩

/-- Nonnegativity of `(γ₁ - γ₂) * (B x₂ - B x₁)` for barrier minimizers at `γ₁` and `γ₂`. -/
theorem mul_sub_nonneg_of_isMinOn_add_smul {J B : α → ℝ} {S : Set α} {γ₁ γ₂ : ℝ} {x₁ x₂ : α}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁)
    (hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂) :
    0 ≤ (γ₁ - γ₂) * (B x₂ - B x₁) := by
  have h1 := sub_le_mul_sub_of_isMinOn_add_smul hx₂ hmin₁
  have h2 := mul_sub_le_sub_of_isMinOn_add_smul hx₁ hmin₂
  nlinarith

/-- Fiacco–McCormick barrier monotonicity: for strictly decreasing barrier parameters `γ₂ < γ₁`,
the barrier value is nondecreasing (`B x₁ ≤ B x₂`). -/
theorem barrier_le_of_isMinOn_add_smul {J B : α → ℝ} {S : Set α} {γ₁ γ₂ : ℝ} {x₁ x₂ : α}
    (hγ : γ₂ < γ₁) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁)
    (hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂) :
    B x₁ ≤ B x₂ := by
  have hprod := mul_sub_nonneg_of_isMinOn_add_smul hx₁ hx₂ hmin₁ hmin₂
  have hdiff : 0 ≤ B x₂ - B x₁ := nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hγ)
  linarith

/-- Fiacco–McCormick objective monotonicity: for `0 ≤ γ₂` and `γ₂ < γ₁`, the objective value is
nonincreasing (`J x₂ ≤ J x₁`). -/
theorem objective_le_of_isMinOn_add_smul {J B : α → ℝ} {S : Set α} {γ₁ γ₂ : ℝ} {x₁ x₂ : α}
    (hγ₂ : 0 ≤ γ₂) (hγ : γ₂ < γ₁) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁)
    (hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂) :
    J x₂ ≤ J x₁ := by
  have hB := barrier_le_of_isMinOn_add_smul hγ hx₁ hx₂ hmin₁ hmin₂
  have h2 := mul_sub_le_sub_of_isMinOn_add_smul hx₁ hmin₂
  have hnonneg : 0 ≤ γ₂ * (B x₂ - B x₁) := mul_nonneg hγ₂ (sub_nonneg.mpr hB)
  linarith

/-- Strict barrier monotonicity when `γ₂ < γ₁` and `B x₁ ≠ B x₂`. -/
theorem barrier_lt_of_isMinOn_add_smul {J B : α → ℝ} {S : Set α} {γ₁ γ₂ : ℝ} {x₁ x₂ : α}
    (hγ : γ₂ < γ₁) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁)
    (hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂)
    (hB : B x₁ ≠ B x₂) :
    B x₁ < B x₂ :=
  lt_of_le_of_ne (barrier_le_of_isMinOn_add_smul hγ hx₁ hx₂ hmin₁ hmin₂) hB

/-- Strict objective monotonicity when `0 < γ₂`, `γ₂ < γ₁`, and `B x₁ ≠ B x₂`. -/
theorem objective_lt_of_isMinOn_add_smul {J B : α → ℝ} {S : Set α} {γ₁ γ₂ : ℝ} {x₁ x₂ : α}
    (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁)
    (hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂)
    (hB : B x₁ ≠ B x₂) :
    J x₂ < J x₁ := by
  have hBlt := barrier_lt_of_isMinOn_add_smul hγ hx₁ hx₂ hmin₁ hmin₂ hB
  have h2 := mul_sub_le_sub_of_isMinOn_add_smul hx₁ hmin₂
  have hpos : 0 < γ₂ * (B x₂ - B x₁) := mul_pos hγ₂ (sub_pos.mpr hBlt)
  linarith

/-- If `0 < γ₂ < γ₁` and `J x₁ ≠ J x₂`, then both `B x₁ < B x₂` and `J x₂ < J x₁` hold
strictly. -/
theorem barrier_lt_and_objective_lt_of_isMinOn_add_smul_of_ne {J B : α → ℝ} {S : Set α}
    {γ₁ γ₂ : ℝ} {x₁ x₂ : α} (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁)
    (hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂)
    (hJ : J x₁ ≠ J x₂) :
    B x₁ < B x₂ ∧ J x₂ < J x₁ := by
  have hB : B x₁ ≠ B x₂ := by
    intro heq
    have hs := fiaccoMcCormick_sandwich hx₁ hx₂ hmin₁ hmin₂
    rw [heq, sub_self, mul_zero, mul_zero] at hs
    exact hJ (sub_eq_zero.mp (le_antisymm hs.2 hs.1))
  exact ⟨barrier_lt_of_isMinOn_add_smul hγ hx₁ hx₂ hmin₁ hmin₂ hB,
    objective_lt_of_isMinOn_add_smul hγ₂ hγ hx₁ hx₂ hmin₁ hmin₂ hB⟩

end FiaccoMcCormick

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness with asymmetric bounds `(0, 2) × (0, 4)` and weights
`(1, 2)` at `x = (1, 1)`: computes the exact non-zero gradient and diagonal positive-definite
Hessian matrix `diag(2, 20 / 9)`. -/
private theorem fin2_boxLogBarrier_witness :
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![2, 4]
    let μ : Fin 2 → ℝ := ![1, 2]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ boxLogBarrier Finset.univ l u μ y.ofLp
    (gradient f x).ofLp = ![0, -4 / 3] ∧
      hessianMat f x = Matrix.diagonal ![2, 20 / 9] ∧
      (hessianMat f x).PosDef := by
  intro l u μ x f
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), x.ofLp i ∈ Set.Ioo (l i) (u i) := by
    intro i _
    fin_cases i <;> simp [x, l, u]
  have hgrad : (gradient f x).ofLp = ![0, -4 / 3] := by
    rw [gradient_boxLogBarrier hx]
    ext i
    fin_cases i <;> simp [boxLogBarrierGrad_apply, scalarBoxLogBarrierDeriv_def, x, l, u, μ] <;>
      norm_num
  have hhess : hessianMat f x = Matrix.diagonal ![2, 20 / 9] := by
    rw [hessianMat_boxLogBarrier hx]
    congr 1
    ext i
    fin_cases i <;>
      simp [boxLogBarrierDiagHessian_apply, scalarBoxLogBarrierSecondDeriv_def, x, l, u, μ] <;>
      norm_num
  have hpd : (hessianMat f x).PosDef :=
    posDef_hessianMat_boxLogBarrier rfl (fun i ↦ by fin_cases i <;> simp [μ])
      (fun i ↦ hx i (Finset.mem_univ i))
  exact ⟨hgrad, hhess, hpd⟩

/-- Sharpness witness for `I = Finset.univ` in `posDef_hessianMat_boxLogBarrier`: restricting to
`I = {0} ⊆ Fin 2` with strictly positive weights everywhere produces a singular (non-`PosDef`)
Hessian at any interior point. -/
theorem not_posDef_hessianMat_boxLogBarrier_of_ne_univ_fin2 :
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![2, 4]
    let μ : Fin 2 → ℝ := ![1, 2]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ¬ (hessianMat (fun y : EuclideanSpace ℝ (Fin 2) ↦ boxLogBarrier ({0} : Finset (Fin 2)) l u μ
      y.ofLp) x).PosDef := by
  intro l u μ x hpd
  have hx : ∀ i ∈ ({0} : Finset (Fin 2)), x.ofLp i ∈ Set.Ioo (l i) (u i) := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp [x, l, u]
  rw [hessianMat_boxLogBarrier hx, posDef_diagonal_boxLogBarrierDiagHessian_iff] at hpd
  have h1 := hpd 1
  simp [boxLogBarrierDiagHessian_apply] at h1

/-- Sharpness witness for `∀ i, 0 < μ i` in `posDef_hessianMat_boxLogBarrier`: setting `μ 1 = 0`
yields a singular (non-`PosDef`) Hessian even when `I = Finset.univ` and `x` is strictly
interior. -/
theorem not_posDef_hessianMat_boxLogBarrier_of_weight_zero_fin2 :
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![2, 4]
    let μ : Fin 2 → ℝ := ![1, 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ¬ (hessianMat (fun y : EuclideanSpace ℝ (Fin 2) ↦ boxLogBarrier Finset.univ l u μ
      y.ofLp) x).PosDef := by
  intro l u μ x hpd
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), x.ofLp i ∈ Set.Ioo (l i) (u i) := by
    intro i _
    fin_cases i <;> simp [x, l, u]
  rw [hessianMat_boxLogBarrier hx, posDef_diagonal_boxLogBarrierDiagHessian_iff] at hpd
  have h1 := hpd 1
  simp [boxLogBarrierDiagHessian_apply, μ] at h1

private lemma isMinOn_negLog_witness {γ : ℝ} (hγ : 0 < γ) :
    IsMinOn (fun x : ℝ ↦ x + γ * (-Real.log x)) (Set.Ioi 0) γ := by
  intro x hx
  change γ + γ * -Real.log γ ≤ x + γ * -Real.log x
  have hpos : 0 < x / γ := div_pos hx hγ
  have hlog : Real.log (x / γ) ≤ x / γ - 1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div hx.ne' hγ.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hγ.le
  have h1 : γ * (x / γ - 1) = x - γ := by field_simp [hγ.ne']
  have h2 : γ * (Real.log x - Real.log γ) = γ * Real.log x - γ * Real.log γ := by ring
  linarith

/-- Concrete 1D logarithmic-barrier witness for Fiacco–McCormick monotonicity and quantitative
sandwich bounds: on `(0, ∞)` with `J x = x`, `B x = -log x`, `γ₁ = 1 / 2`, `γ₂ = 1 / 4`, the
exact central-path minimizers `x₁ = 1 / 2` and `x₂ = 1 / 4` satisfy strict barrier growth,
strict objective decrease, and the quantitative sandwich. -/
private theorem fiaccoMcCormick_negLog_witness :
    let J : ℝ → ℝ := fun x ↦ x
    let B : ℝ → ℝ := fun x ↦ -Real.log x
    let γ₁ : ℝ := 1 / 2
    let γ₂ : ℝ := 1 / 4
    let x₁ : ℝ := 1 / 2
    let x₂ : ℝ := 1 / 4
    IsMinOn (fun x ↦ J x + γ₁ * B x) (Set.Ioi 0) x₁ ∧
      IsMinOn (fun x ↦ J x + γ₂ * B x) (Set.Ioi 0) x₂ ∧
      B x₁ < B x₂ ∧ J x₂ < J x₁ ∧
      γ₂ * (B x₂ - B x₁) ≤ J x₁ - J x₂ ∧
      J x₁ - J x₂ ≤ γ₁ * (B x₂ - B x₁) := by
  intro J B γ₁ γ₂ x₁ x₂
  have hx₁ : x₁ ∈ Set.Ioi (0 : ℝ) := by norm_num [x₁]
  have hx₂ : x₂ ∈ Set.Ioi (0 : ℝ) := by norm_num [x₂]
  have hmin₁ : IsMinOn (fun x ↦ J x + γ₁ * B x) (Set.Ioi 0) x₁ :=
    isMinOn_negLog_witness (by norm_num [γ₁])
  have hmin₂ : IsMinOn (fun x ↦ J x + γ₂ * B x) (Set.Ioi 0) x₂ :=
    isMinOn_negLog_witness (by norm_num [γ₂])
  have hJ : J x₁ ≠ J x₂ := by norm_num [J, x₁, x₂]
  have hstrict := barrier_lt_and_objective_lt_of_isMinOn_add_smul_of_ne
    (by norm_num [γ₂]) (by norm_num [γ₁, γ₂]) hx₁ hx₂ hmin₁ hmin₂ hJ
  have hsand := fiaccoMcCormick_sandwich hx₁ hx₂ hmin₁ hmin₂
  exact ⟨hmin₁, hmin₂, hstrict.1, hstrict.2, hsand.1, hsand.2⟩

/-- Sharpness witness for `γ₂ < γ₁` in `barrier_le_of_isMinOn_add_smul` and
`objective_le_of_isMinOn_add_smul`: when `γ₁ = γ₂ = 1`, non-unique minimizers on `[0, 1]` can
violate both `B x₁ ≤ B x₂` and `J x₂ ≤ J x₁`. -/
theorem exists_not_barrier_le_of_eq_param :
    ∃ (J B : ℝ → ℝ) (S : Set ℝ) (γ₁ γ₂ x₁ x₂ : ℝ),
      0 < γ₂ ∧ γ₂ ≤ γ₁ ∧ x₁ ∈ S ∧ x₂ ∈ S ∧
      IsMinOn (fun x ↦ J x + γ₁ * B x) S x₁ ∧
      IsMinOn (fun x ↦ J x + γ₂ * B x) S x₂ ∧
      ¬ B x₁ ≤ B x₂ ∧ ¬ J x₂ ≤ J x₁ := by
  refine ⟨fun x ↦ x, fun x ↦ 1 - x, Set.Icc 0 1, 1, 1, 0, 1,
    zero_lt_one, le_rfl, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x _; norm_num
  · intro x _; norm_num
  · norm_num
  · norm_num

end Witnesses

end PaperLib.Optimization
