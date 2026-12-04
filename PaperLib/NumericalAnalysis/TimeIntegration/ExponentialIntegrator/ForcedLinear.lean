module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Substepping
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Variable-Step $\varphi_1$ Exponential Integrators for Forced Linear Systems

Banach-space and norm-instance-free matrix theory for forced linear evolution equations
$z'(t) = A z(t) + b(t)$ integrated by variable-step left-endpoint and midpoint $\varphi_1$
exponential integrators built on `NumericalAnalysis.phiSeries`.

## Main declarations

- `NumericalAnalysis.forcedLinearDuhamel` (with `_def`, `_zero`, `_zero_forcing`, `_add`, `_smul`,
  `forcedLinearDuhamel_step_eq`, `hasDerivAt_forcedLinearDuhamel`): Banach-space Duhamel flow.
- `NumericalAnalysis.phi1LeftStep`, `NumericalAnalysis.phi1MidpointStep`,
  `NumericalAnalysis.phi1LeftTrajectory`, `NumericalAnalysis.phi1MidpointTrajectory` (with `_def`,
  `_zero`, `_succ`, `_zero_step`, and `_zero_forcing` for steps and trajectories): variable-step
  left-endpoint and midpoint $\varphi_1$ integrators on real Banach spaces.
- `NumericalAnalysis.duhamelMonomialIntegral_clm_eq`,
  `NumericalAnalysis.phi1LeftStep_eq_exact_of_constOn_Ico`,
  `NumericalAnalysis.phi1MidpointStep_eq_exact_of_constOn_Ioo`,
  `NumericalAnalysis.phi1LeftTrajectory_eq_forcedLinearDuhamel_of_piecewiseConst`,
  `NumericalAnalysis.phi1MidpointTrajectory_eq_forcedLinearDuhamel_of_piecewiseConst`: monomial
  Duhamel response and homogeneous, constant-forcing, and piecewise-constant exactness.
- `NumericalAnalysis.phi1MidpointStep_affine_forcing_sub_exact`,
  `NumericalAnalysis.norm_phi1LeftStep_sub_exact_le`,
  `NumericalAnalysis.norm_phi1MidpointStep_sub_exact_le`,
  `NumericalAnalysis.norm_sub_firstOrderTaylor_le_of_contDiffOn`: exact affine midpoint defect,
  $O(h^2)$ / sharp $O(h^3)$ local truncation bounds, and symmetric $C^2$ Banach Taylor bound.
- `NumericalAnalysis.norm_phi1LeftTrajectory_sub_forcedLinearDuhamel_le`,
  `NumericalAnalysis.norm_phi1MidpointTrajectory_sub_forcedLinearDuhamel_le`,
  `NumericalAnalysis.norm_phi1MidpointTrajectory_sub_forcedLinearDuhamel_le_of_contDiffOn`,
  `NumericalAnalysis.norm_phi1LeftTrajectory_uniform_sub_forcedLinearDuhamel_le`,
  `NumericalAnalysis.norm_phi1MidpointTrajectory_uniform_sub_forcedLinearDuhamel_le`: global
  order-1 and order-2 convergence bounds on arbitrary non-uniform and uniform meshes.
- `NumericalAnalysis.matrixForcedLinearDuhamel`, `NumericalAnalysis.matrixPhi1LeftStep`,
  `NumericalAnalysis.matrixPhi1MidpointStep`, `NumericalAnalysis.matrixPhi1LeftTrajectory`,
  `NumericalAnalysis.matrixPhi1MidpointTrajectory`, `NumericalAnalysis.toLp_matrix*`,
  `NumericalAnalysis.matrixForcedLinearDuhamel_step_eq`,
  `NumericalAnalysis.matrixPhi1LeftTrajectory_zero_forcing`,
  `NumericalAnalysis.matrixPhi1MidpointTrajectory_zero_forcing`,
  `NumericalAnalysis.matrixPhi1LeftTrajectory_eq_duhamel_of_piecewiseConst`,
  `NumericalAnalysis.matrixPhi1MidpointTrajectory_eq_duhamel_of_piecewiseConst`,
  `NumericalAnalysis.norm_toLp_matrixPhi1LeftTrajectory_sub_le`,
  `NumericalAnalysis.norm_toLp_matrixPhi1MidpointTrajectory_sub_le`,
  `NumericalAnalysis.norm_toLp_matrixPhi1MidpointTrajectory_sub_le_of_contDiffOn`,
  `NumericalAnalysis.isSemilinearMatrixODESolution_matrixForcedLinearDuhamel`: matrix
  specializations, Euclidean bridges, global convergence, and classical ODE bridge.
- `NumericalAnalysis.phi1LeftStep_linear_forcing_zero_op_defect`,
  `NumericalAnalysis.phi1MidpointStep_linear_forcing_zero_op_exact`,
  `NumericalAnalysis.phi1MidpointStep_linear_forcing_id_op_defect_ge`,
  `NumericalAnalysis.exists_matrixPhi1_midpoint_vs_left_separation`: sharpness and separation
  witnesses on $\mathbb{R}$ and $\mathbb{R}^2$.
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped Matrix Topology

namespace NumericalAnalysis

/-! ### Banach-Space Forced Linear Duhamel Flow and $\varphi_1$ Integrators -/

section BanachDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact Duhamel variation-of-constants flow for $z'(t) = A z(t) + b(t)$ with $z(0) = z_0$. -/
noncomputable def forcedLinearDuhamel (A : X →L[ℝ] X) (b : ℝ → X) (z₀ : X) (t : ℝ) : X :=
  NormedSpace.exp (t • A) z₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (b s)

/-- Definitional formula for `forcedLinearDuhamel`. -/
theorem forcedLinearDuhamel_def (A : X →L[ℝ] X) (b : ℝ → X) (z₀ : X) (t : ℝ) :
    forcedLinearDuhamel A b z₀ t =
      NormedSpace.exp (t • A) z₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (b s) := rfl

@[simp, grind =]
theorem forcedLinearDuhamel_zero (A : X →L[ℝ] X) (b : ℝ → X) (z₀ : X) :
    forcedLinearDuhamel A b z₀ 0 = z₀ := by simp [forcedLinearDuhamel]

@[simp, grind =]
theorem forcedLinearDuhamel_zero_forcing (A : X →L[ℝ] X) (z₀ : X) (t : ℝ) :
    forcedLinearDuhamel A 0 z₀ t = NormedSpace.exp (t • A) z₀ := by simp [forcedLinearDuhamel]

/-- Homogeneity (scalar multiplication in initial data and forcing) for `forcedLinearDuhamel`. -/
theorem forcedLinearDuhamel_smul (A : X →L[ℝ] X) (c : ℝ) (b : ℝ → X) (z₀ : X) (t : ℝ) :
    forcedLinearDuhamel A (c • b) (c • z₀) t = c • forcedLinearDuhamel A b z₀ t := by
  simp only [forcedLinearDuhamel, map_smul, Pi.smul_apply, intervalIntegral.integral_smul, smul_add]

/-- One step of the left-endpoint $\varphi_1$ integrator over $[t_0, t_0 + h]$. -/
noncomputable def phi1LeftStep (A : X →L[ℝ] X) (b : ℝ → X) (t₀ h : ℝ) (z : X) : X :=
  NormedSpace.exp (h • A) z + h • phiSeries 1 (h • A) (b t₀)

/-- One step of the midpoint $\varphi_1$ integrator over $[t_0, t_0 + h]$. -/
noncomputable def phi1MidpointStep (A : X →L[ℝ] X) (b : ℝ → X) (t₀ h : ℝ) (z : X) : X :=
  NormedSpace.exp (h • A) z + h • phiSeries 1 (h • A) (b (t₀ + h / 2))

/-- Variable-step trajectory of `phi1LeftStep` on a mesh `grid : ℕ → ℝ`. -/
noncomputable def phi1LeftTrajectory (A : X →L[ℝ] X) (b : ℝ → X) (grid : ℕ → ℝ) (z₀ : X) :
    ℕ → X
  | 0 => z₀
  | n + 1 => phi1LeftStep A b (grid n) (grid (n + 1) - grid n) (phi1LeftTrajectory A b grid z₀ n)

/-- Variable-step trajectory of `phi1MidpointStep` on a mesh `grid : ℕ → ℝ`. -/
noncomputable def phi1MidpointTrajectory (A : X →L[ℝ] X) (b : ℝ → X) (grid : ℕ → ℝ) (z₀ : X) :
    ℕ → X
  | 0 => z₀
  | n + 1 =>
      phi1MidpointStep A b (grid n) (grid (n + 1) - grid n) (phi1MidpointTrajectory A b grid z₀ n)

/-- Definitional formula for `phi1LeftStep`. -/
theorem phi1LeftStep_def (A : X →L[ℝ] X) (b : ℝ → X) (t₀ h : ℝ) (z : X) :
    phi1LeftStep A b t₀ h z = NormedSpace.exp (h • A) z + h • phiSeries 1 (h • A) (b t₀) := rfl

/-- Definitional formula for `phi1MidpointStep`. -/
theorem phi1MidpointStep_def (A : X →L[ℝ] X) (b : ℝ → X) (t₀ h : ℝ) (z : X) :
    phi1MidpointStep A b t₀ h z =
      NormedSpace.exp (h • A) z + h • phiSeries 1 (h • A) (b (t₀ + h / 2)) := rfl

@[simp, grind =]
theorem phi1LeftStep_zero_step (A : X →L[ℝ] X) (b : ℝ → X) (t₀ : ℝ) (z : X) :
    phi1LeftStep A b t₀ 0 z = z := by simp [phi1LeftStep]

@[simp, grind =]
theorem phi1MidpointStep_zero_step (A : X →L[ℝ] X) (b : ℝ → X) (t₀ : ℝ) (z : X) :
    phi1MidpointStep A b t₀ 0 z = z := by simp [phi1MidpointStep]

@[simp, grind =]
theorem phi1LeftStep_zero_forcing (A : X →L[ℝ] X) (t₀ h : ℝ) (z : X) :
    phi1LeftStep A 0 t₀ h z = NormedSpace.exp (h • A) z := by simp [phi1LeftStep]

@[simp, grind =]
theorem phi1MidpointStep_zero_forcing (A : X →L[ℝ] X) (t₀ h : ℝ) (z : X) :
    phi1MidpointStep A 0 t₀ h z = NormedSpace.exp (h • A) z := by simp [phi1MidpointStep]

@[simp, grind =]
theorem phi1LeftTrajectory_zero (A : X →L[ℝ] X) (b : ℝ → X) (grid : ℕ → ℝ) (z₀ : X) :
    phi1LeftTrajectory A b grid z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem phi1LeftTrajectory_succ (A : X →L[ℝ] X) (b : ℝ → X) (grid : ℕ → ℝ) (z₀ : X) (n : ℕ) :
    phi1LeftTrajectory A b grid z₀ (n + 1) =
      phi1LeftStep A b (grid n) (grid (n + 1) - grid n) (phi1LeftTrajectory A b grid z₀ n) := rfl

@[simp, grind =]
theorem phi1MidpointTrajectory_zero (A : X →L[ℝ] X) (b : ℝ → X) (grid : ℕ → ℝ) (z₀ : X) :
    phi1MidpointTrajectory A b grid z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem phi1MidpointTrajectory_succ (A : X →L[ℝ] X) (b : ℝ → X) (grid : ℕ → ℝ) (z₀ : X) (n : ℕ) :
    phi1MidpointTrajectory A b grid z₀ (n + 1) =
      phi1MidpointStep A b (grid n) (grid (n + 1) - grid n)
        (phi1MidpointTrajectory A b grid z₀ n) := rfl

private theorem norm_exp_smul_clm_le (A : X →L[ℝ] X) (s : ℝ) :
    ‖NormedSpace.exp (s • A)‖ ≤ Real.exp (‖A‖ * |s|) := by
  simpa only [Real.norm_eq_abs] using
    TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le A s

private theorem norm_linear_error_recursion_le (A : X →L[ℝ] X) {grid : ℕ → ℝ} {e : ℕ → X}
    {C : ℝ} {n : ℕ} (h0 : grid 0 = 0) (he0 : e 0 = 0) (hC : 0 ≤ C)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hstep : ∀ j < n,
      ‖e (j + 1) - NormedSpace.exp ((grid (j + 1) - grid j) • A) (e j)‖ ≤
        Real.exp ((grid (j + 1) - grid j) * ‖A‖) * C * (grid (j + 1) - grid j)) :
    ‖e n‖ ≤ grid n * Real.exp (grid n * ‖A‖) * C := by
  suffices h : ‖e n‖ ≤ grid n * Real.exp (grid n * ‖A‖) * C ∧ 0 ≤ grid n from h.1
  induction n with
  | zero => simp [h0, he0]
  | succ k ih =>
    obtain ⟨ih_err, hgk_nn⟩ := ih (fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    have hle := hmono k (Nat.lt_succ_self k)
    have hhk : 0 ≤ grid (k + 1) - grid k := sub_nonneg.mpr hle
    refine ⟨?_, hgk_nn.trans hle⟩
    set hk := grid (k + 1) - grid k
    have hexp_op : ‖NormedSpace.exp (hk • A)‖ ≤ Real.exp (hk * ‖A‖) := by
      simpa only [abs_of_nonneg hhk, mul_comm ‖A‖ hk] using norm_exp_smul_clm_le A hk
    have h1 : ‖NormedSpace.exp (hk • A) (e k)‖ ≤ grid k * Real.exp (grid (k + 1) * ‖A‖) * C := by
      calc ‖NormedSpace.exp (hk • A) (e k)‖
          ≤ ‖NormedSpace.exp (hk • A)‖ * ‖e k‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.exp (hk * ‖A‖) * (grid k * Real.exp (grid k * ‖A‖) * C) :=
            mul_le_mul hexp_op ih_err (norm_nonneg _) (Real.exp_nonneg _)
        _ = grid k * (Real.exp (hk * ‖A‖) * Real.exp (grid k * ‖A‖)) * C := by ring
        _ = grid k * Real.exp (grid (k + 1) * ‖A‖) * C := by
            rw [← Real.exp_add, show hk * ‖A‖ + grid k * ‖A‖ = grid (k + 1) * ‖A‖ by
              dsimp [hk]; ring]
    have h2 : ‖e (k + 1) - NormedSpace.exp (hk • A) (e k)‖ ≤
        hk * Real.exp (grid (k + 1) * ‖A‖) * C := by
      refine (hstep k (Nat.lt_succ_self k)).trans ?_
      have hexp_mono : Real.exp (hk * ‖A‖) ≤ Real.exp (grid (k + 1) * ‖A‖) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by dsimp [hk]; linarith) (norm_nonneg A))
      calc Real.exp (hk * ‖A‖) * C * hk
          ≤ Real.exp (grid (k + 1) * ‖A‖) * C * hk :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_mono hC) hhk
        _ = hk * Real.exp (grid (k + 1) * ‖A‖) * C := by ring
    calc ‖e (k + 1)‖
        = ‖NormedSpace.exp (hk • A) (e k) + (e (k + 1) - NormedSpace.exp (hk • A) (e k))‖ := by
          congr 1; abel
      _ ≤ ‖NormedSpace.exp (hk • A) (e k)‖ + ‖e (k + 1) - NormedSpace.exp (hk • A) (e k)‖ :=
          norm_add_le _ _
      _ ≤ grid k * Real.exp (grid (k + 1) * ‖A‖) * C + hk * Real.exp (grid (k + 1) * ‖A‖) * C :=
          add_le_add h1 h2
      _ = grid (k + 1) * Real.exp (grid (k + 1) * ‖A‖) * C := by dsimp [hk]; ring

end BanachDefs

/-! ### Cocycle Identity, Differentiation, Exactness, and Convergence on Banach Spaces -/

section BanachTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem intervalIntegrable_exp_sub_smul_apply (A : X →L[ℝ] X) (r a c : ℝ) {b : ℝ → X}
    (hb : IntervalIntegrable b volume a c) :
    IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp ((r - s) • A) (b s)) volume a c := by
  have hcont : Continuous fun s : ℝ ↦ NormedSpace.exp ((r - s) • A) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
  have hIO : ∀ u v : ℝ, IntegrableOn b (Set.Ioc u v) volume →
      IntegrableOn (fun s : ℝ ↦ NormedSpace.exp ((r - s) • A) (b s)) (Set.Ioc u v) volume := by
    intro u v hbuv
    let M : ℝ := Real.exp (‖A‖ * (|r| + max |u| |v|))
    refine (hbuv.norm.const_mul M).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hcont.aestronglyMeasurable.prodMk hbuv.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have habs : |s| ≤ max |u| |v| := abs_le.mpr
      ⟨by linarith [hs.1, neg_abs_le u, le_max_left |u| |v|],
       by linarith [hs.2, le_abs_self v, le_max_right |u| |v|]⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
      ((norm_exp_smul_clm_le A (r - s)).trans <| Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left ((abs_sub r s).trans (by linarith)) (norm_nonneg A))
      (norm_nonneg _)
  exact ⟨hIO a c hb.1, hIO c a hb.2⟩

/-- Superposition principle (additivity in initial data and forcing) for `forcedLinearDuhamel`. -/
theorem forcedLinearDuhamel_add (A : X →L[ℝ] X) {b₁ b₂ : ℝ → X} (z₁ z₂ : X) (t : ℝ)
    (hb₁ : IntervalIntegrable b₁ volume 0 t) (hb₂ : IntervalIntegrable b₂ volume 0 t) :
    forcedLinearDuhamel A (b₁ + b₂) (z₁ + z₂) t =
      forcedLinearDuhamel A b₁ z₁ t + forcedLinearDuhamel A b₂ z₂ t := by
  simp only [forcedLinearDuhamel, map_add, Pi.add_apply]
  rw [intervalIntegral.integral_add (intervalIntegrable_exp_sub_smul_apply A t 0 t hb₁)
    (intervalIntegrable_exp_sub_smul_apply A t 0 t hb₂)]
  abel

/-- Exact one-step variation-of-constants cocycle identity for `forcedLinearDuhamel`. -/
theorem forcedLinearDuhamel_step_eq (A : X →L[ℝ] X) {b : ℝ → X} (z₀ : X) (t₀ t₁ : ℝ)
    (hb₀ : IntervalIntegrable b volume 0 t₀) (hb₁ : IntervalIntegrable b volume t₀ t₁) :
    forcedLinearDuhamel A b z₀ t₁ =
      NormedSpace.exp ((t₁ - t₀) • A) (forcedLinearDuhamel A b z₀ t₀) +
        ∫ τ in (0 : ℝ)..(t₁ - t₀), NormedSpace.exp (((t₁ - t₀) - τ) • A) (b (t₀ + τ)) := by
  simp only [forcedLinearDuhamel, map_add]
  have h1 : NormedSpace.exp ((t₁ - t₀) • A) (NormedSpace.exp (t₀ • A) z₀) =
      NormedSpace.exp (t₁ • A) z₀ := by
    rw [← ContinuousLinearMap.exp_add_smul_apply, sub_add_cancel]
  have h2 : NormedSpace.exp ((t₁ - t₀) • A)
        (∫ s in (0 : ℝ)..t₀, NormedSpace.exp ((t₀ - s) • A) (b s)) =
      ∫ s in (0 : ℝ)..t₀, NormedSpace.exp ((t₁ - s) • A) (b s) := by
    rw [← (NormedSpace.exp ((t₁ - t₀) • A)).intervalIntegral_comp_comm
      (intervalIntegrable_exp_sub_smul_apply A t₀ 0 t₀ hb₀)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← ContinuousLinearMap.exp_add_smul_apply, show (t₁ - t₀) + (t₀ - s) = t₁ - s by ring]
  have h3 : ∫ τ in (0 : ℝ)..(t₁ - t₀), NormedSpace.exp (((t₁ - t₀) - τ) • A) (b (t₀ + τ)) =
      ∫ s in t₀..t₁, NormedSpace.exp ((t₁ - s) • A) (b s) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun s : ℝ ↦ NormedSpace.exp ((t₁ - s) • A) (b s)) t₀ (a := (0 : ℝ)) (b := t₁ - t₀)
    rw [add_zero, add_sub_cancel] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [show (t₁ - t₀) - τ = t₁ - (t₀ + τ) by ring]
  rw [h1, h2, h3, add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_sub_smul_apply A t₁ 0 t₀ hb₀)
    (intervalIntegrable_exp_sub_smul_apply A t₁ t₀ t₁ hb₁)]

/-- Differential characterization of `forcedLinearDuhamel`: for continuous $b$,
$z'(t) = A z(t) + b(t)$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_forcedLinearDuhamel (A : X →L[ℝ] X) {b : ℝ → X} (hb : Continuous b)
    (z₀ : X) (t : ℝ) :
    HasDerivAt (forcedLinearDuhamel A b z₀) (A (forcedLinearDuhamel A b z₀ t) + b t) t := by
  let f : ℝ → X := fun s ↦ NormedSpace.exp ((-s) • A) (b s)
  have hf_cont : Continuous f :=
    ((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).clm_apply hb
  let G : ℝ → X := fun r ↦ z₀ + ∫ s in (0 : ℝ)..r, f s
  have hG_deriv : HasDerivAt G (f t) t := by
    simpa only [G] using (intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_add z₀
  have heq : forcedLinearDuhamel A b z₀ = fun r ↦ NormedSpace.exp (r • A) (G r) := by
    ext r; simp only [forcedLinearDuhamel, G, map_add]; congr 1
    rw [← (NormedSpace.exp (r • A)).intervalIntegral_comp_comm (hf_cont.intervalIntegrable 0 r)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simp only [f, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  rw [heq]
  refine ((hasDerivAt_exp_smul_const' A t).clm_apply hG_deriv).congr_deriv ?_
  change A (NormedSpace.exp (t • A) (G t)) + NormedSpace.exp (t • A) (f t) = _
  congr 1
  simp only [f, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- Exact Duhamel response of $A \in \mathcal{L}(X)$ to monomial forcing
$\tau \mapsto \frac{\tau^j}{j!} v$ over $[0, h]$. -/
theorem duhamelMonomialIntegral_clm_eq (A : X →L[ℝ] X) (j : ℕ) (h : ℝ) (v : X) :
    ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) ((τ ^ j / (j.factorial : ℝ)) • v) =
      (h ^ (j + 1)) • phiSeries (j + 1) (h • A) v := by
  by_cases hh : h = 0
  · subst hh; simp [zero_pow (Nat.succ_ne_zero j)]
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun τ : ℝ ↦ NormedSpace.exp ((h - τ) • A) ((τ ^ j / (j.factorial : ℝ)) • v))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := h) hh
    simp only [mul_zero, mul_one] at hcomp
    rw [show ∫ τ in (0 : ℝ)..h,
          NormedSpace.exp ((h - τ) • A) ((τ ^ j / (j.factorial : ℝ)) • v) =
        h • ∫ θ in (0 : ℝ)..1,
          NormedSpace.exp ((h - h * θ) • A) (((h * θ) ^ j / (j.factorial : ℝ)) • v) by
        rw [hcomp, smul_inv_smul₀ hh],
      phiSeries_succ_apply_eq_integral, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    · rw [mul_pow, pow_succ']; ring
    · rw [show h - h * θ = (1 - θ) * h by ring, mul_smul]

private theorem smul_phiSeries_one_apply_eq_integral (A : X →L[ℝ] X) (h : ℝ) (v : X) :
    h • phiSeries 1 (h • A) v = ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) v := by
  simpa using (duhamelMonomialIntegral_clm_eq A 0 h v).symm

/-- Homogeneous exactness of `phi1LeftTrajectory` on any mesh `grid`. -/
theorem phi1LeftTrajectory_zero_forcing (A : X →L[ℝ] X) (grid : ℕ → ℝ) (z₀ : X) (n : ℕ) :
    phi1LeftTrajectory A 0 grid z₀ n = NormedSpace.exp ((grid n - grid 0) • A) z₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [phi1LeftTrajectory_succ, phi1LeftStep_zero_forcing, ih,
      ← ContinuousLinearMap.exp_add_smul_apply,
      show (grid (n + 1) - grid n) + (grid n - grid 0) = grid (n + 1) - grid 0 by ring]

/-- Homogeneous exactness of `phi1MidpointTrajectory` on any mesh `grid`. -/
theorem phi1MidpointTrajectory_zero_forcing (A : X →L[ℝ] X) (grid : ℕ → ℝ) (z₀ : X) (n : ℕ) :
    phi1MidpointTrajectory A 0 grid z₀ n = NormedSpace.exp ((grid n - grid 0) • A) z₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [phi1MidpointTrajectory_succ, phi1MidpointStep_zero_forcing, ih,
      ← ContinuousLinearMap.exp_add_smul_apply,
      show (grid (n + 1) - grid n) + (grid n - grid 0) = grid (n + 1) - grid 0 by ring]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem intervalIntegrable_of_constOn_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → X} {c : X}
    (hf : ∀ t ∈ Set.Ioo a b, f t = c) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := c)).congr_ae ?_
  rw [Set.uIoc_of_le hab, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [show ∀ᵐ t ∂volume, t ≠ b by simp [ae_iff]] with t htb hmem
  exact (hf t ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩).symm

/-- Constant-forcing one-step exactness for `phi1LeftStep` on $[t_0, t_0 + h)$ ($h \ge 0$). -/
theorem phi1LeftStep_eq_exact_of_constOn_Ico (A : X →L[ℝ] X) {b : ℝ → X} {c : X}
    (t₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) (hb : ∀ t ∈ Set.Ico t₀ (t₀ + h), b t = c) (z : X) :
    phi1LeftStep A b t₀ h z =
      NormedSpace.exp (h • A) z +
        ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b (t₀ + τ)) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp
  · rw [phi1LeftStep, hb t₀ ⟨le_rfl, by linarith⟩, smul_phiSeries_one_apply_eq_integral]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ τ ∂volume, τ ≠ h by simp [ae_iff]] with τ hτ hmem
    rw [Set.uIoc_of_le hh] at hmem
    rw [hb (t₀ + τ) ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne hmem.2 hτ]⟩]

/-- Constant-forcing one-step exactness for `phi1MidpointStep` on $(t_0, t_0 + h)$ ($h \ge 0$). -/
theorem phi1MidpointStep_eq_exact_of_constOn_Ioo (A : X →L[ℝ] X) {b : ℝ → X} {c : X}
    (t₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) (hb : ∀ t ∈ Set.Ioo t₀ (t₀ + h), b t = c) (z : X) :
    phi1MidpointStep A b t₀ h z =
      NormedSpace.exp (h • A) z +
        ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b (t₀ + τ)) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp
  · rw [phi1MidpointStep, hb (t₀ + h / 2) ⟨by linarith, by linarith⟩,
      smul_phiSeries_one_apply_eq_integral]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ τ ∂volume, τ ≠ h by simp [ae_iff]] with τ hτ hmem
    rw [Set.uIoc_of_le hh] at hmem
    rw [hb (t₀ + τ) ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne hmem.2 hτ]⟩]

/-- Piecewise-constant multi-step exactness for `phi1LeftTrajectory` on monotone meshes. -/
theorem phi1LeftTrajectory_eq_forcedLinearDuhamel_of_piecewiseConst (A : X →L[ℝ] X) {b : ℝ → X}
    {grid : ℕ → ℝ} (z₀ : X) {n : ℕ} (h0 : grid 0 = 0)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hconst : ∀ j < n, ∃ c : X, ∀ t ∈ Set.Ico (grid j) (grid (j + 1)), b t = c) :
    phi1LeftTrajectory A b grid z₀ n = forcedLinearDuhamel A b z₀ (grid n) := by
  suffices h : phi1LeftTrajectory A b grid z₀ n = forcedLinearDuhamel A b z₀ (grid n) ∧
      IntervalIntegrable b volume 0 (grid n) from h.1
  induction n with
  | zero => exact ⟨by simp [h0], by simp [h0]⟩
  | succ n ih =>
    obtain ⟨heq, hint⟩ := ih (fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hconst j (Nat.lt_succ_of_lt hj))
    obtain ⟨c, hc⟩ := hconst n (Nat.lt_succ_self n)
    have hle := hmono n (Nat.lt_succ_self n)
    have hint_step := intervalIntegrable_of_constOn_Ioo hle fun t ht ↦ hc t ⟨ht.1.le, ht.2⟩
    refine ⟨?_, hint.trans hint_step⟩
    rw [phi1LeftTrajectory_succ, heq,
      phi1LeftStep_eq_exact_of_constOn_Ico A (grid n) (sub_nonneg.mpr hle)
        (by simpa [add_sub_cancel] using hc),
      ← forcedLinearDuhamel_step_eq A z₀ (grid n) (grid (n + 1)) hint hint_step]

/-- Piecewise-constant multi-step exactness for `phi1MidpointTrajectory` on monotone meshes. -/
theorem phi1MidpointTrajectory_eq_forcedLinearDuhamel_of_piecewiseConst (A : X →L[ℝ] X)
    {b : ℝ → X} {grid : ℕ → ℝ} (z₀ : X) {n : ℕ} (h0 : grid 0 = 0)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hconst : ∀ j < n, ∃ c : X, ∀ t ∈ Set.Ioo (grid j) (grid (j + 1)), b t = c) :
    phi1MidpointTrajectory A b grid z₀ n = forcedLinearDuhamel A b z₀ (grid n) := by
  suffices h : phi1MidpointTrajectory A b grid z₀ n = forcedLinearDuhamel A b z₀ (grid n) ∧
      IntervalIntegrable b volume 0 (grid n) from h.1
  induction n with
  | zero => exact ⟨by simp [h0], by simp [h0]⟩
  | succ n ih =>
    obtain ⟨heq, hint⟩ := ih (fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hconst j (Nat.lt_succ_of_lt hj))
    obtain ⟨c, hc⟩ := hconst n (Nat.lt_succ_self n)
    have hle := hmono n (Nat.lt_succ_self n)
    have hint_step := intervalIntegrable_of_constOn_Ioo hle hc
    refine ⟨?_, hint.trans hint_step⟩
    rw [phi1MidpointTrajectory_succ, heq,
      phi1MidpointStep_eq_exact_of_constOn_Ioo A (grid n) (sub_nonneg.mpr hle)
        (by simpa [add_sub_cancel] using hc),
      ← forcedLinearDuhamel_step_eq A z₀ (grid n) (grid (n + 1)) hint hint_step]

/-! ### Exact Affine Defect, Local Truncation Errors, and $C^2$ Midpoint Taylor Bound -/

/-- Exact one-step defect of `phi1MidpointStep` on affine forcing
$b(t_0 + \tau) = c_0 + \tau c_1$. -/
theorem phi1MidpointStep_affine_forcing_sub_exact (A : X →L[ℝ] X) {b : ℝ → X} (c₀ c₁ : X)
    (t₀ h : ℝ) (hb : ∀ τ ∈ Set.uIcc (0 : ℝ) h, b (t₀ + τ) = c₀ + τ • c₁) (z : X) :
    phi1MidpointStep A b t₀ h z -
        (NormedSpace.exp (h • A) z +
          ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b (t₀ + τ))) =
      (h ^ 2) • ((1 / 2 : ℝ) • phiSeries 1 (h • A) c₁ - phiSeries 2 (h • A) c₁) := by
  have hmid_mem : h / 2 ∈ Set.uIcc (0 : ℝ) h := by
    rw [Set.mem_uIcc]; rcases le_total 0 h with hh | hh
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hcongr : ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b (t₀ + τ)) =
      ∫ τ in (0 : ℝ)..h, (NormedSpace.exp ((h - τ) • A) c₀ +
        NormedSpace.exp ((h - τ) • A) (τ • c₁)) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by rw [hb τ hτ, map_add]
  have hint0 : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp ((h - τ) • A) c₀) volume 0 h :=
    (((differentiable_exp_smul_const ℝ A).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const).intervalIntegrable 0 h
  have hint1 : IntervalIntegrable
      (fun τ : ℝ ↦ NormedSpace.exp ((h - τ) • A) (τ • c₁)) volume 0 h :=
    (((differentiable_exp_smul_const ℝ A).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply
      (continuous_id.smul continuous_const)).intervalIntegrable 0 h
  have h0_eq : ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) c₀ =
      h • phiSeries 1 (h • A) c₀ := by simpa using duhamelMonomialIntegral_clm_eq A 0 h c₀
  have h1_eq : ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (τ • c₁) =
      (h ^ 2) • phiSeries 2 (h • A) c₁ := by simpa using duhamelMonomialIntegral_clm_eq A 1 h c₁
  rw [phi1MidpointStep, hb (h / 2) hmid_mem, hcongr, intervalIntegral.integral_add hint0 hint1,
    h0_eq, h1_eq, map_add, map_smul, smul_add, smul_smul, smul_sub, smul_smul,
    show h * (h / 2) = h ^ 2 * (1 / 2 : ℝ) by ring]
  abel

private theorem norm_exp_sub_exp_le (A : X →L[ℝ] X) {h u v : ℝ}
    (hu0 : 0 ≤ u) (huh : u ≤ h) (hv0 : 0 ≤ v) (hvh : v ≤ h) :
    ‖NormedSpace.exp (u • A) - NormedSpace.exp (v • A)‖ ≤
      |u - v| * ‖A‖ * Real.exp (h * ‖A‖) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • A) * A) volume v u :=
    ((differentiable_exp_smul_const ℝ A).continuous.mul continuous_const).intervalIntegrable v u
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_smul_const A s) hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := u)
    (C := Real.exp (h * ‖A‖) * ‖A‖) fun s hs ↦ ?_).trans_eq (by ring)
  have hs_mem : s ∈ Set.Icc (min v u) (max v u) :=
    Set.Ioc_subset_Icc_self (by simpa [Set.uIoc] using hs)
  have hs0 : 0 ≤ s := (le_min hv0 hu0).trans hs_mem.1
  have hsh : s ≤ h := hs_mem.2.trans (max_le hvh huh)
  calc ‖NormedSpace.exp (s • A) * A‖ ≤ ‖NormedSpace.exp (s • A)‖ * ‖A‖ := norm_mul_le _ _
    _ ≤ Real.exp (‖A‖ * |s|) * ‖A‖ :=
        mul_le_mul_of_nonneg_right (norm_exp_smul_clm_le A s) (norm_nonneg A)
    _ ≤ Real.exp (h * ‖A‖) * ‖A‖ := by
        rw [abs_of_nonneg hs0, mul_comm ‖A‖ s]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsh (norm_nonneg A))) (norm_nonneg A)

/-- Local truncation error of `phi1LeftStep` ($O(h^2)$) under local Lipschitz forcing. -/
theorem norm_phi1LeftStep_sub_exact_le (A : X →L[ℝ] X) {b : ℝ → X} (t₀ : ℝ) {h L₁ : ℝ}
    (hh : 0 ≤ h) (hb_int : IntervalIntegrable (fun τ : ℝ ↦ b (t₀ + τ)) volume 0 h)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) h, ‖b (t₀ + τ) - b t₀‖ ≤ L₁ * τ) (z : X) :
    ‖phi1LeftStep A b t₀ h z -
        (NormedSpace.exp (h • A) z +
          ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b (t₀ + τ)))‖ ≤
      (1 / 2 : ℝ) * Real.exp (h * ‖A‖) * L₁ * h ^ 2 := by
  have hint_c : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp ((h - τ) • A) (b t₀))
      volume 0 h :=
    (((differentiable_exp_smul_const ℝ A).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const).intervalIntegrable 0 h
  have hdiff : phi1LeftStep A b t₀ h z -
        (NormedSpace.exp (h • A) z +
          ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b (t₀ + τ))) =
      ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b t₀ - b (t₀ + τ)) := by
    rw [phi1LeftStep, smul_phiSeries_one_apply_eq_integral, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hint_c (intervalIntegrable_exp_sub_smul_apply A h 0 h hb_int)]
    exact intervalIntegral.integral_congr fun τ _ ↦ (map_sub _ _ _).symm
  rw [hdiff]
  have hle : ‖∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b t₀ - b (t₀ + τ))‖ ≤
      ∫ τ in (0 : ℝ)..h, Real.exp (h * ‖A‖) * (L₁ * τ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hh
      (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) 0 h)
    have hLτ : ‖b t₀ - b (t₀ + τ)‖ ≤ L₁ * τ := by rw [norm_sub_rev]; exact hL τ ⟨hτ.1.le, hτ.2⟩
    have hexp_le : ‖NormedSpace.exp ((h - τ) • A)‖ ≤ Real.exp (h * ‖A‖) := by
      refine (norm_exp_smul_clm_le A (h - τ)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hτ.2), mul_comm ‖A‖]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (norm_nonneg A))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hexp_le hLτ (norm_nonneg _) (Real.exp_nonneg _))
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]; ring

private theorem integral_sub_midpoint_sq (h : ℝ) :
    ∫ τ in (0 : ℝ)..h, (τ - h / 2) ^ 2 = h ^ 3 / 12 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ by simpa using (((hasDerivAt_id τ).sub_const (h / 2)).pow 3).div_const 3)
    (Continuous.intervalIntegrable (by fun_prop) 0 h)]
  ring

/-- Sharp local truncation error of `phi1MidpointStep` ($O(h^3)$) under a quadratic midpoint Taylor
expansion around $t_0 + h / 2$. -/
theorem norm_phi1MidpointStep_sub_exact_le (A : X →L[ℝ] X) {b : ℝ → X} (t₀ : ℝ) {h M₁ M₂ : ℝ}
    (hh : 0 ≤ h) (hb_int : IntervalIntegrable (fun τ : ℝ ↦ b (t₀ + τ)) volume 0 h)
    {v₁ : X} (hv₁ : ‖v₁‖ ≤ M₁)
    (hM₂ : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      ‖b (t₀ + τ) - (b (t₀ + h / 2) + (τ - h / 2) • v₁)‖ ≤ (1 / 2 : ℝ) * M₂ * (τ - h / 2) ^ 2)
    (z : X) :
    ‖phi1MidpointStep A b t₀ h z -
        (NormedSpace.exp (h • A) z +
          ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b (t₀ + τ)))‖ ≤
      Real.exp (h * ‖A‖) * (‖A‖ * M₁ / 12 + M₂ / 24) * h ^ 3 := by
  let r : ℝ → X := fun τ ↦ b (t₀ + τ) - (b (t₀ + h / 2) + (τ - h / 2) • v₁)
  have hr_int : IntervalIntegrable r volume 0 h :=
    hb_int.sub (intervalIntegrable_const.add (Continuous.intervalIntegrable (by fun_prop) 0 h))
  have hexp_cont : Continuous fun τ : ℝ ↦ NormedSpace.exp ((h - τ) • A) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
  have hint_mid : IntervalIntegrable
      (fun τ : ℝ ↦ NormedSpace.exp ((h - τ) • A) (b (t₀ + h / 2))) volume 0 h :=
    (hexp_cont.clm_apply continuous_const).intervalIntegrable 0 h
  have hint_lin : IntervalIntegrable
      (fun τ : ℝ ↦ (τ - h / 2) • NormedSpace.exp ((h - τ) • A) v₁) volume 0 h :=
    ((continuous_id.sub continuous_const).smul
      (hexp_cont.clm_apply continuous_const)).intervalIntegrable 0 h
  have hint_lin_c : IntervalIntegrable
      (fun τ : ℝ ↦ (τ - h / 2) • NormedSpace.exp ((h / 2) • A) v₁) volume 0 h :=
    ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable 0 h
  have hint_r := intervalIntegrable_exp_sub_smul_apply A h 0 h hr_int
  have hzero_lin : ∫ τ in (0 : ℝ)..h, (τ - h / 2) • NormedSpace.exp ((h / 2) • A) v₁ = 0 := by
    rw [intervalIntegral.integral_smul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ by simpa using (((hasDerivAt_id τ).sub_const (h / 2)).pow 2).div_const 2)
        (Continuous.intervalIntegrable (by fun_prop) 0 h)]
    have h0 : (h - h / 2) ^ 2 / 2 - (0 - h / 2) ^ 2 / 2 = 0 := by ring
    rw [h0, zero_smul]
  have hdecomp : phi1MidpointStep A b t₀ h z -
        (NormedSpace.exp (h • A) z +
          ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (b (t₀ + τ))) =
      -(∫ τ in (0 : ℝ)..h,
          (τ - h / 2) • (NormedSpace.exp ((h - τ) • A) - NormedSpace.exp ((h / 2) • A)) v₁) -
        ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (r τ) := by
    rw [phi1MidpointStep, smul_phiSeries_one_apply_eq_integral, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hint_mid
        (intervalIntegrable_exp_sub_smul_apply A h 0 h hb_int)]
    have hint_neg : IntervalIntegrable
        (fun τ : ℝ ↦ -((τ - h / 2) • NormedSpace.exp ((h - τ) • A) v₁)) volume 0 h := hint_lin.neg
    have hrew : ∫ τ in (0 : ℝ)..h,
          (NormedSpace.exp ((h - τ) • A) (b (t₀ + h / 2)) -
            NormedSpace.exp ((h - τ) • A) (b (t₀ + τ))) =
        -(∫ τ in (0 : ℝ)..h, (τ - h / 2) • NormedSpace.exp ((h - τ) • A) v₁) -
          ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (r τ) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub hint_neg hint_r]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        simp only [r, map_sub, map_add, map_smul]; abel
    rw [hrew, ← sub_zero (∫ τ in (0 : ℝ)..h, (τ - h / 2) • NormedSpace.exp ((h - τ) • A) v₁),
      ← hzero_lin, ← intervalIntegral.integral_sub hint_lin hint_lin_c]
    congr 2; exact intervalIntegral.integral_congr fun τ _ ↦ by simp [smul_sub]
  rw [hdecomp]
  have h1 : ‖∫ τ in (0 : ℝ)..h,
        (τ - h / 2) • (NormedSpace.exp ((h - τ) • A) - NormedSpace.exp ((h / 2) • A)) v₁‖ ≤
      Real.exp (h * ‖A‖) * (‖A‖ * M₁ / 12) * h ^ 3 := by
    have hle : ‖∫ τ in (0 : ℝ)..h,
          (τ - h / 2) • (NormedSpace.exp ((h - τ) • A) - NormedSpace.exp ((h / 2) • A)) v₁‖ ≤
        ∫ τ in (0 : ℝ)..h, (Real.exp (h * ‖A‖) * ‖A‖ * M₁) * (τ - h / 2) ^ 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le hh
        (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) 0 h)
      have hexp := norm_exp_sub_exp_le A (h := h) (u := h - τ) (v := h / 2)
        (by linarith [hτ.2]) (by linarith [hτ.1]) (by linarith) (by linarith)
      rw [show (h - τ) - h / 2 = -(τ - h / 2) by ring, abs_neg] at hexp
      have hsq : |τ - h / 2| * |τ - h / 2| = (τ - h / 2) ^ 2 := by rw [← sq, sq_abs]
      calc ‖(τ - h / 2) • (NormedSpace.exp ((h - τ) • A) - NormedSpace.exp ((h / 2) • A)) v₁‖
          = |τ - h / 2| * ‖(NormedSpace.exp ((h - τ) • A) - NormedSpace.exp ((h / 2) • A)) v₁‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |τ - h / 2| * (‖NormedSpace.exp ((h - τ) • A) - NormedSpace.exp ((h / 2) • A)‖ *
              ‖v₁‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
        _ ≤ |τ - h / 2| * ((|τ - h / 2| * ‖A‖ * Real.exp (h * ‖A‖)) * M₁) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hexp hv₁ (norm_nonneg _) (by positivity)) (abs_nonneg _)
        _ = (Real.exp (h * ‖A‖) * ‖A‖ * M₁) * (|τ - h / 2| * |τ - h / 2|) := by ring
        _ = (Real.exp (h * ‖A‖) * ‖A‖ * M₁) * (τ - h / 2) ^ 2 := by rw [hsq]
    refine hle.trans_eq ?_; rw [intervalIntegral.integral_const_mul, integral_sub_midpoint_sq]; ring
  have h2 : ‖∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (r τ)‖ ≤
      Real.exp (h * ‖A‖) * (M₂ / 24) * h ^ 3 := by
    have hle : ‖∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (r τ)‖ ≤
        ∫ τ in (0 : ℝ)..h, (Real.exp (h * ‖A‖) * ((1 / 2 : ℝ) * M₂)) * (τ - h / 2) ^ 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le hh
        (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) 0 h)
      have hexp_le : ‖NormedSpace.exp ((h - τ) • A)‖ ≤ Real.exp (h * ‖A‖) := by
        refine (norm_exp_smul_clm_le A (h - τ)).trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hτ.2), mul_comm ‖A‖]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (norm_nonneg A))
      calc ‖NormedSpace.exp ((h - τ) • A) (r τ)‖
          ≤ ‖NormedSpace.exp ((h - τ) • A)‖ * ‖r τ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.exp (h * ‖A‖) * ((1 / 2 : ℝ) * M₂ * (τ - h / 2) ^ 2) :=
            mul_le_mul hexp_le (hM₂ τ ⟨hτ.1.le, hτ.2⟩) (norm_nonneg _) (Real.exp_nonneg _)
        _ = (Real.exp (h * ‖A‖) * ((1 / 2 : ℝ) * M₂)) * (τ - h / 2) ^ 2 := by ring
    refine hle.trans_eq ?_; rw [intervalIntegral.integral_const_mul, integral_sub_midpoint_sq]; ring
  calc ‖-(∫ τ in (0 : ℝ)..h,
            (τ - h / 2) • (NormedSpace.exp ((h - τ) • A) - NormedSpace.exp ((h / 2) • A)) v₁) -
          ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (r τ)‖
      ≤ ‖-(∫ τ in (0 : ℝ)..h,
            (τ - h / 2) • (NormedSpace.exp ((h - τ) • A) - NormedSpace.exp ((h / 2) • A)) v₁)‖ +
          ‖∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (r τ)‖ := norm_sub_le _ _
    _ ≤ Real.exp (h * ‖A‖) * (‖A‖ * M₁ / 12) * h ^ 3 +
          Real.exp (h * ‖A‖) * (M₂ / 24) * h ^ 3 := by rw [norm_neg]; exact add_le_add h1 h2
    _ = Real.exp (h * ‖A‖) * (‖A‖ * M₁ / 12 + M₂ / 24) * h ^ 3 := by ring

/-- Symmetric sharp $C^2$ first-order Taylor remainder estimate on $[a, c]$ ($a < c$) in any
real Banach space $X$: $\|b(x) - (b(m) + (x - m) b'(m))\| \le \frac{1}{2} M_2 (x - m)^2$. -/
theorem norm_sub_firstOrderTaylor_le_of_contDiffOn {b : ℝ → X} {a c M₂ : ℝ} (hac : a < c)
    (hb : ContDiffOn ℝ 2 b (Set.Icc a c))
    (hM₂ : ∀ t ∈ Set.Icc a c, ‖iteratedDerivWithin 2 b (Set.Icc a c) t‖ ≤ M₂)
    {m x : ℝ} (hm : m ∈ Set.Icc a c) (hx : x ∈ Set.Icc a c) :
    ‖b x - (b m + (x - m) • derivWithin b (Set.Icc a c) m)‖ ≤ (1 / 2 : ℝ) * M₂ * (x - m) ^ 2 := by
  have hud := uniqueDiffOn_Icc hac
  have hb_diff := hb.differentiableOn (by decide)
  have hb'_cd : ContDiffOn ℝ 1 (derivWithin b (Set.Icc a c)) (Set.Icc a c) :=
    hb.derivWithin hud (m := 1) (by decide)
  have hb'_diff := hb'_cd.differentiableOn one_ne_zero
  have hb''_cont := hb.continuousOn_iteratedDerivWithin le_rfl hud
  have hb''_eq : derivWithin (derivWithin b (Set.Icc a c)) (Set.Icc a c) =
      iteratedDerivWithin 2 b (Set.Icc a c) := by
    ext t; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hslope_bound : ∀ t ∈ Set.Icc a c,
      ‖derivWithin b (Set.Icc a c) t - derivWithin b (Set.Icc a c) m‖ ≤ M₂ * |t - m| := by
    have hftc_le : ∀ u v : ℝ, u ∈ Set.Icc a c → v ∈ Set.Icc a c → u ≤ v →
        ‖derivWithin b (Set.Icc a c) v - derivWithin b (Set.Icc a c) u‖ ≤ M₂ * (v - u) := by
      intro u v hu hv huv
      have hsub := Set.Icc_subset_Icc hu.1 hv.2
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hb'_cd.continuousOn.mono hsub)
        (fun s hs ↦ by
          have hs_ioo : s ∈ Set.Ioo a c := ⟨hu.1.trans_lt hs.1, hs.2.trans_le hv.2⟩
          have hdw := (hb'_diff s (Set.Ioo_subset_Icc_self hs_ioo)).hasDerivWithinAt
          rw [hb''_eq] at hdw; exact hdw.hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2))
        ((hb''_cont.mono hsub).intervalIntegrable_of_Icc huv)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := M₂)
        fun s hs ↦ hM₂ s (hsub (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le huv] using hs)))
      rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hle
    intro t ht; rcases le_total m t with hmt | htm
    · rw [abs_of_nonneg (sub_nonneg.mpr hmt)]; exact hftc_le m t hm ht hmt
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr htm), neg_sub]; exact hftc_le t m ht hm htm
  let F : ℝ → X := fun s ↦ b s - (b m + (s - m) • derivWithin b (Set.Icc a c) m)
  let g : ℝ → X := fun s ↦ derivWithin b (Set.Icc a c) s - derivWithin b (Set.Icc a c) m
  have hF_cont : ContinuousOn F (Set.Icc a c) :=
    hb.continuousOn.sub (continuousOn_const.add
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const))
  have hg_cont : ContinuousOn g (Set.Icc a c) := hb'_cd.continuousOn.sub continuousOn_const
  have hF_deriv : ∀ s ∈ Set.Ioo a c, HasDerivAt F (g s) s := fun s hs ↦
    ((hb_diff s (Set.Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      ).sub (by simpa using (((hasDerivAt_id s).sub_const m).smul_const
        (derivWithin b (Set.Icc a c) m)).const_add (b m))
  have hFm : F m = 0 := by simp [F]
  rcases le_total m x with hmx | hxm
  · have hsub := Set.Icc_subset_Icc hm.1 hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmx (hF_cont.mono hsub)
      (fun s hs ↦ hF_deriv s ⟨hm.1.trans_lt hs.1, hs.2.trans_le hx.2⟩)
      ((hg_cont.mono hsub).intervalIntegrable_of_Icc hmx)
    rw [hFm, sub_zero] at hftc; change ‖F x‖ ≤ _; rw [← hftc]
    have hle : ‖∫ s in m..x, g s‖ ≤ ∫ s in m..x, M₂ * (s - m) :=
      intervalIntegral.norm_integral_le_of_norm_le hmx
        (Filter.Eventually.of_forall fun s hs ↦ by
          have hsb := hslope_bound s (hsub ⟨hs.1.le, hs.2⟩)
          rwa [abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hsb)
        (Continuous.intervalIntegrable (by fun_prop) m x)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun s : ℝ ↦ s) (continuous_id.intervalIntegrable m x)
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hsub := Set.Icc_subset_Icc hx.1 hm.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxm (hF_cont.mono hsub)
      (fun s hs ↦ hF_deriv s ⟨hx.1.trans_lt hs.1, hs.2.trans_le hm.2⟩)
      ((hg_cont.mono hsub).intervalIntegrable_of_Icc hxm)
    rw [hFm, zero_sub] at hftc; change ‖F x‖ ≤ _; rw [← norm_neg, ← hftc]
    have hle : ‖∫ s in x..m, g s‖ ≤ ∫ s in x..m, M₂ * (m - s) :=
      intervalIntegral.norm_integral_le_of_norm_le hxm
        (Filter.Eventually.of_forall fun s hs ↦ by
          have hsb := hslope_bound s (hsub ⟨hs.1.le, hs.2⟩)
          rwa [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at hsb)
        (Continuous.intervalIntegrable (by fun_prop) x m)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (g := fun s : ℝ ↦ s) intervalIntegrable_const
        (continuous_id.intervalIntegrable x m),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-! ### Global Convergence on Arbitrary Non-Uniform Meshes -/

private theorem grid_eq_zero_of_flat {grid : ℕ → ℝ} {n : ℕ} (h0 : grid 0 = 0)
    (hflat : ∀ j < n, grid (j + 1) = grid j) : grid n = 0 := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    rw [hflat k (Nat.lt_succ_self k)]
    exact ih fun j hj ↦ hflat j (Nat.lt_succ_of_lt hj)

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem intervalIntegrable_prefix_of_steps {b : ℝ → X} {grid : ℕ → ℝ} {n : ℕ}
    (h0 : grid 0 = 0) (hstep : ∀ j < n, IntervalIntegrable b volume (grid j) (grid (j + 1))) :
    ∀ k ≤ n, IntervalIntegrable b volume 0 (grid k) := by
  intro k hk
  induction k with
  | zero => simp [h0]
  | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)

/-- Global order-1 convergence of `phi1LeftTrajectory` on arbitrary non-uniform monotone meshes. -/
theorem norm_phi1LeftTrajectory_sub_forcedLinearDuhamel_le (A : X →L[ℝ] X) {b : ℝ → X}
    {grid : ℕ → ℝ} (z₀ : X) {n : ℕ} {L₁ hmax : ℝ} (h0 : grid 0 = 0)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hmax_bound : ∀ j < n, grid (j + 1) - grid j ≤ hmax)
    (hb_int : ∀ j < n, IntervalIntegrable b volume (grid j) (grid (j + 1)))
    (hL : ∀ j < n, ∀ τ ∈ Set.Icc (0 : ℝ) (grid (j + 1) - grid j),
      ‖b (grid j + τ) - b (grid j)‖ ≤ L₁ * τ) :
    ‖phi1LeftTrajectory A b grid z₀ n - forcedLinearDuhamel A b z₀ (grid n)‖ ≤
      (1 / 2 : ℝ) * grid n * Real.exp (grid n * ‖A‖) * L₁ * hmax := by
  by_cases hflat : ∀ j < n, grid (j + 1) = grid j
  · have htraj : ∀ k ≤ n, phi1LeftTrajectory A b grid z₀ k = z₀ := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [phi1LeftTrajectory_succ, hflat m hk, sub_self, phi1LeftStep_zero_step,
          ih (Nat.le_of_succ_le hk)]
    rw [htraj n le_rfl, grid_eq_zero_of_flat h0 hflat]; simp
  · push Not at hflat; obtain ⟨j₀, hj₀, hne⟩ := hflat
    have hpos : 0 < grid (j₀ + 1) - grid j₀ :=
      sub_pos.mpr (lt_of_le_of_ne (hmono j₀ hj₀) hne.symm)
    have hL₁_nn : 0 ≤ L₁ := by
      have h := hL j₀ hj₀ (grid (j₀ + 1) - grid j₀) ⟨hpos.le, le_rfl⟩
      nlinarith [norm_nonneg (b (grid j₀ + (grid (j₀ + 1) - grid j₀)) - b (grid j₀))]
    have hhmax_nn : 0 ≤ hmax := hpos.le.trans (hmax_bound j₀ hj₀)
    have hpref := intervalIntegrable_prefix_of_steps h0 hb_int
    refine (norm_linear_error_recursion_le A
      (e := fun k ↦ phi1LeftTrajectory A b grid z₀ k - forcedLinearDuhamel A b z₀ (grid k))
      (C := (1 / 2 : ℝ) * L₁ * hmax) h0 (by simp [h0]) (by positivity) hmono fun j hj ↦ ?_).trans_eq
      (by ring)
    set hj_step := grid (j + 1) - grid j
    have hstep_eq := forcedLinearDuhamel_step_eq A z₀ (grid j) (grid (j + 1))
      (hpref j (Nat.le_of_lt hj)) (hb_int j hj)
    have hsub_id : (phi1LeftTrajectory A b grid z₀ (j + 1) -
          forcedLinearDuhamel A b z₀ (grid (j + 1))) -
        NormedSpace.exp (hj_step • A)
          (phi1LeftTrajectory A b grid z₀ j - forcedLinearDuhamel A b z₀ (grid j)) =
        phi1LeftStep A b (grid j) hj_step (forcedLinearDuhamel A b z₀ (grid j)) -
          (NormedSpace.exp (hj_step • A) (forcedLinearDuhamel A b z₀ (grid j)) +
            ∫ τ in (0 : ℝ)..hj_step, NormedSpace.exp ((hj_step - τ) • A) (b (grid j + τ))) := by
      rw [phi1LeftTrajectory_succ, hstep_eq, phi1LeftStep, phi1LeftStep, map_sub]; abel
    rw [hsub_id]
    have hb_shift : IntervalIntegrable (fun τ : ℝ ↦ b (grid j + τ)) volume 0 hj_step := by
      simpa [hj_step, add_sub_cancel] using (hb_int j hj).comp_add_left (grid j)
    refine (norm_phi1LeftStep_sub_exact_le A (grid j) (sub_nonneg.mpr (hmono j hj)) hb_shift
      (hL j hj) (forcedLinearDuhamel A b z₀ (grid j))).trans ?_
    have hhj_nn : 0 ≤ hj_step := sub_nonneg.mpr (hmono j hj)
    calc (1 / 2 : ℝ) * Real.exp (hj_step * ‖A‖) * L₁ * hj_step ^ 2
        = Real.exp (hj_step * ‖A‖) * ((1 / 2 : ℝ) * L₁ * hj_step) * hj_step := by ring
      _ ≤ Real.exp (hj_step * ‖A‖) * ((1 / 2 : ℝ) * L₁ * hmax) * hj_step := by
          gcongr; exact hmax_bound j hj

/-- Global order-2 convergence of `phi1MidpointTrajectory` on arbitrary non-uniform monotone meshes
under local quadratic midpoint Taylor bounds. -/
theorem norm_phi1MidpointTrajectory_sub_forcedLinearDuhamel_le (A : X →L[ℝ] X) {b : ℝ → X}
    {grid : ℕ → ℝ} (z₀ : X) {n : ℕ} {M₁ M₂ hmax : ℝ} (h0 : grid 0 = 0)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hmax_bound : ∀ j < n, grid (j + 1) - grid j ≤ hmax)
    (hb_int : ∀ j < n, IntervalIntegrable b volume (grid j) (grid (j + 1)))
    (hTaylor : ∀ j < n, ∃ v₁ : X, ‖v₁‖ ≤ M₁ ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) (grid (j + 1) - grid j),
        ‖b (grid j + τ) -
          (b (grid j + (grid (j + 1) - grid j) / 2) +
            (τ - (grid (j + 1) - grid j) / 2) • v₁)‖ ≤
        (1 / 2 : ℝ) * M₂ * (τ - (grid (j + 1) - grid j) / 2) ^ 2) :
    ‖phi1MidpointTrajectory A b grid z₀ n - forcedLinearDuhamel A b z₀ (grid n)‖ ≤
      grid n * Real.exp (grid n * ‖A‖) * (‖A‖ * M₁ / 12 + M₂ / 24) * hmax ^ 2 := by
  by_cases hflat : ∀ j < n, grid (j + 1) = grid j
  · have htraj : ∀ k ≤ n, phi1MidpointTrajectory A b grid z₀ k = z₀ := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [phi1MidpointTrajectory_succ, hflat m hk, sub_self, phi1MidpointStep_zero_step,
          ih (Nat.le_of_succ_le hk)]
    rw [htraj n le_rfl, grid_eq_zero_of_flat h0 hflat]; simp
  · push Not at hflat; obtain ⟨j₀, hj₀, hne⟩ := hflat
    have hpos : 0 < grid (j₀ + 1) - grid j₀ :=
      sub_pos.mpr (lt_of_le_of_ne (hmono j₀ hj₀) hne.symm)
    obtain ⟨v₀, hv₀, hM₂_j₀⟩ := hTaylor j₀ hj₀
    have hM₁_nn : 0 ≤ M₁ := (norm_nonneg v₀).trans hv₀
    have hM₂_nn : 0 ≤ M₂ := by
      have h := hM₂_j₀ 0 ⟨le_rfl, hpos.le⟩
      have hsq : 0 < (0 - (grid (j₀ + 1) - grid j₀) / 2) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (b (grid j₀ + 0) -
        (b (grid j₀ + (grid (j₀ + 1) - grid j₀) / 2) +
          (0 - (grid (j₀ + 1) - grid j₀) / 2) • v₀))]
    have hhmax_nn : 0 ≤ hmax := hpos.le.trans (hmax_bound j₀ hj₀)
    have hpref := intervalIntegrable_prefix_of_steps h0 hb_int
    refine (norm_linear_error_recursion_le A
      (e := fun k ↦ phi1MidpointTrajectory A b grid z₀ k - forcedLinearDuhamel A b z₀ (grid k))
      (C := (‖A‖ * M₁ / 12 + M₂ / 24) * hmax ^ 2) h0 (by simp [h0]) (by positivity) hmono
      fun j hj ↦ ?_).trans_eq (by ring)
    set hj_step := grid (j + 1) - grid j
    have hhj_nn : 0 ≤ hj_step := sub_nonneg.mpr (hmono j hj)
    have hstep_eq := forcedLinearDuhamel_step_eq A z₀ (grid j) (grid (j + 1))
      (hpref j (Nat.le_of_lt hj)) (hb_int j hj)
    have hsub_id : (phi1MidpointTrajectory A b grid z₀ (j + 1) -
          forcedLinearDuhamel A b z₀ (grid (j + 1))) -
        NormedSpace.exp (hj_step • A)
          (phi1MidpointTrajectory A b grid z₀ j - forcedLinearDuhamel A b z₀ (grid j)) =
        phi1MidpointStep A b (grid j) hj_step (forcedLinearDuhamel A b z₀ (grid j)) -
          (NormedSpace.exp (hj_step • A) (forcedLinearDuhamel A b z₀ (grid j)) +
            ∫ τ in (0 : ℝ)..hj_step, NormedSpace.exp ((hj_step - τ) • A) (b (grid j + τ))) := by
      rw [phi1MidpointTrajectory_succ, hstep_eq, phi1MidpointStep, phi1MidpointStep, map_sub]; abel
    rw [hsub_id]
    have hb_shift : IntervalIntegrable (fun τ : ℝ ↦ b (grid j + τ)) volume 0 hj_step := by
      simpa [hj_step, add_sub_cancel] using (hb_int j hj).comp_add_left (grid j)
    obtain ⟨v₁, hv₁, hM₂_j⟩ := hTaylor j hj
    refine (norm_phi1MidpointStep_sub_exact_le A (grid j) hhj_nn hb_shift hv₁ hM₂_j
      (forcedLinearDuhamel A b z₀ (grid j))).trans ?_
    have hsq_le : hj_step ^ 2 ≤ hmax ^ 2 := sq_le_sq' (by linarith) (hmax_bound j hj)
    calc Real.exp (hj_step * ‖A‖) * (‖A‖ * M₁ / 12 + M₂ / 24) * hj_step ^ 3
        = Real.exp (hj_step * ‖A‖) * ((‖A‖ * M₁ / 12 + M₂ / 24) * hj_step ^ 2) * hj_step := by ring
      _ ≤ Real.exp (hj_step * ‖A‖) * ((‖A‖ * M₁ / 12 + M₂ / 24) * hmax ^ 2) * hj_step := by gcongr

/-- Global order-2 convergence of `phi1MidpointTrajectory` on arbitrary non-uniform monotone meshes
under $C^2$ regularity `ContDiffOn ℝ 2 b (Set.Icc 0 T)` ($T > 0$). -/
theorem norm_phi1MidpointTrajectory_sub_forcedLinearDuhamel_le_of_contDiffOn (A : X →L[ℝ] X)
    {b : ℝ → X} {grid : ℕ → ℝ} (z₀ : X) {n : ℕ} {T M₁ M₂ hmax : ℝ} (hT : 0 < T)
    (h0 : grid 0 = 0) (hgn : grid n ≤ T)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hmax_bound : ∀ j < n, grid (j + 1) - grid j ≤ hmax)
    (hb : ContDiffOn ℝ 2 b (Set.Icc 0 T))
    (hM₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖derivWithin b (Set.Icc 0 T) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖iteratedDerivWithin 2 b (Set.Icc 0 T) t‖ ≤ M₂) :
    ‖phi1MidpointTrajectory A b grid z₀ n - forcedLinearDuhamel A b z₀ (grid n)‖ ≤
      grid n * Real.exp (grid n * ‖A‖) * (‖A‖ * M₁ / 12 + M₂ / 24) * hmax ^ 2 := by
  have hgrid_mem : ∀ k ≤ n, grid k ∈ Set.Icc (0 : ℝ) T := by
    have hle : ∀ i j, i ≤ j → j ≤ n → grid i ≤ grid j := fun i j hij hjn ↦ by
      induction hij with
      | refl => exact le_rfl
      | @step m _ ih => exact (ih (Nat.le_of_succ_le hjn)).trans (hmono m hjn)
    intro k hk
    exact ⟨by rw [← h0]; exact hle 0 k (Nat.zero_le k) hk, (hle k n hk le_rfl).trans hgn⟩
  refine norm_phi1MidpointTrajectory_sub_forcedLinearDuhamel_le A z₀ h0 hmono hmax_bound
    (fun j hj ↦ (hb.continuousOn.mono
      (Set.Icc_subset_Icc (hgrid_mem j (Nat.le_of_lt hj)).1 (hgrid_mem (j + 1) hj).2)
      ).intervalIntegrable_of_Icc (hmono j hj)) fun j hj ↦ ?_
  have hj_mem := hgrid_mem j (Nat.le_of_lt hj)
  have hj1_mem := hgrid_mem (j + 1) hj
  have hmid_mem : grid j + (grid (j + 1) - grid j) / 2 ∈ Set.Icc (0 : ℝ) T :=
    ⟨by linarith [hj_mem.1, hmono j hj], by linarith [hj1_mem.2, hmono j hj]⟩
  refine ⟨derivWithin b (Set.Icc 0 T) (grid j + (grid (j + 1) - grid j) / 2),
    hM₁ _ hmid_mem, fun τ hτ ↦ ?_⟩
  have hx_mem : grid j + τ ∈ Set.Icc (0 : ℝ) T :=
    ⟨by linarith [hj_mem.1, hτ.1], by linarith [hj1_mem.2, hτ.2]⟩
  have h := norm_sub_firstOrderTaylor_le_of_contDiffOn hT hb hM₂ hmid_mem hx_mem
  rwa [show (grid j + τ) - (grid j + (grid (j + 1) - grid j) / 2) =
    τ - (grid (j + 1) - grid j) / 2 by ring] at h

/-- Uniform-grid global order-1 convergence corollary for `phi1LeftTrajectory`. -/
theorem norm_phi1LeftTrajectory_uniform_sub_forcedLinearDuhamel_le (A : X →L[ℝ] X) {b : ℝ → X}
    (z₀ : X) (n : ℕ) {h L₁ : ℝ} (hh : 0 ≤ h)
    (hb_int : ∀ j < n, IntervalIntegrable b volume ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))
    (hL : ∀ j < n, ∀ τ ∈ Set.Icc (0 : ℝ) h,
      ‖b ((j : ℝ) * h + τ) - b ((j : ℝ) * h)‖ ≤ L₁ * τ) :
    ‖phi1LeftTrajectory A b (fun k ↦ (k : ℝ) * h) z₀ n -
        forcedLinearDuhamel A b z₀ ((n : ℝ) * h)‖ ≤
      (1 / 2 : ℝ) * ((n : ℝ) * h) * Real.exp (((n : ℝ) * h) * ‖A‖) * L₁ * h := by
  have hstep (j : ℕ) : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
  exact norm_phi1LeftTrajectory_sub_forcedLinearDuhamel_le A z₀ (grid := fun k ↦ (k : ℝ) * h)
    (hmax := h) (by simp) (fun j _ ↦ by rw [← sub_nonneg, hstep j]; exact hh)
    (fun j _ ↦ by rw [hstep j]) hb_int (fun j hj τ hτ ↦ hL j hj τ (by rwa [hstep j] at hτ))

/-- Uniform-grid global order-2 convergence corollary for `phi1MidpointTrajectory` ($T > 0$). -/
theorem norm_phi1MidpointTrajectory_uniform_sub_forcedLinearDuhamel_le (A : X →L[ℝ] X) {b : ℝ → X}
    (z₀ : X) (n : ℕ) {h T M₁ M₂ : ℝ} (hh : 0 ≤ h) (hT : 0 < T) (hnh : (n : ℝ) * h ≤ T)
    (hb : ContDiffOn ℝ 2 b (Set.Icc 0 T))
    (hM₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖derivWithin b (Set.Icc 0 T) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖iteratedDerivWithin 2 b (Set.Icc 0 T) t‖ ≤ M₂) :
    ‖phi1MidpointTrajectory A b (fun k ↦ (k : ℝ) * h) z₀ n -
        forcedLinearDuhamel A b z₀ ((n : ℝ) * h)‖ ≤
      ((n : ℝ) * h) * Real.exp (((n : ℝ) * h) * ‖A‖) * (‖A‖ * M₁ / 12 + M₂ / 24) * h ^ 2 := by
  have hstep (j : ℕ) : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
  exact norm_phi1MidpointTrajectory_sub_forcedLinearDuhamel_le_of_contDiffOn A z₀
    (grid := fun k ↦ (k : ℝ) * h) (hmax := h) hT (by simp) hnh
    (fun j _ ↦ by rw [← sub_nonneg, hstep j]; exact hh) (fun j _ ↦ by rw [hstep j]) hb hM₁ hM₂

end BanachTheory

/-! ### Norm-Instance-Free Matrix Specializations and Euclidean Bridges -/

section MatrixToLp

variable {ι : Type*} [Fintype ι]

private theorem intervalIntegrable_toLp_iff {b : ℝ → ι → ℝ} {a c : ℝ} :
    IntervalIntegrable (fun s ↦ WithLp.toLp 2 (b s)) volume a c ↔
      IntervalIntegrable b volume a c := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  exact ⟨fun h ↦ ⟨e.symm.toContinuousLinearMap.integrable_comp h.1,
      e.symm.toContinuousLinearMap.integrable_comp h.2⟩,
    fun h ↦ ⟨e.toContinuousLinearMap.integrable_comp h.1,
      e.toContinuousLinearMap.integrable_comp h.2⟩⟩

private theorem toLp_intervalIntegral (f : ℝ → ι → ℝ) (a b : ℝ) :
    WithLp.toLp 2 (∫ s in a..b, f s) = ∫ s in a..b, WithLp.toLp 2 (f s) := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  change e (∫ s in a..b, f s) = ∫ s in a..b, e (f s)
  by_cases hf : IntervalIntegrable f volume a b
  · exact (e.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm
  · have hfe : ¬ IntervalIntegrable (fun s ↦ e (f s)) volume a b :=
      fun h ↦ hf (intervalIntegrable_toLp_iff.mp h)
    rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef hfe, map_zero]

end MatrixToLp

section MatrixForcedLinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact Duhamel variation-of-constants flow for $z'(t) = A z(t) + b(t)$ on $\mathbb{R}^\iota$. -/
noncomputable def matrixForcedLinearDuhamel (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (z₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp (t • A) *ᵥ z₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ b s

/-- One step of the matrix left-endpoint $\varphi_1$ integrator on $\mathbb{R}^\iota$. -/
noncomputable def matrixPhi1LeftStep (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (t₀ h : ℝ) (z : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (h • A) *ᵥ z + h • (phiSeries 1 (h • A) *ᵥ b t₀)

/-- One step of the matrix midpoint $\varphi_1$ integrator on $\mathbb{R}^\iota$. -/
noncomputable def matrixPhi1MidpointStep (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (t₀ h : ℝ) (z : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (h • A) *ᵥ z + h • (phiSeries 1 (h • A) *ᵥ b (t₀ + h / 2))

/-- Variable-step trajectory of `matrixPhi1LeftStep` on a mesh `grid : ℕ → ℝ`. -/
noncomputable def matrixPhi1LeftTrajectory (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (grid : ℕ → ℝ) (z₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => z₀
  | n + 1 =>
      matrixPhi1LeftStep A b (grid n) (grid (n + 1) - grid n)
        (matrixPhi1LeftTrajectory A b grid z₀ n)

/-- Variable-step trajectory of `matrixPhi1MidpointStep` on a mesh `grid : ℕ → ℝ`. -/
noncomputable def matrixPhi1MidpointTrajectory (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (grid : ℕ → ℝ) (z₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => z₀
  | n + 1 =>
      matrixPhi1MidpointStep A b (grid n) (grid (n + 1) - grid n)
        (matrixPhi1MidpointTrajectory A b grid z₀ n)

/-- Definitional formula for `matrixForcedLinearDuhamel`. -/
theorem matrixForcedLinearDuhamel_def (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (z₀ : ι → ℝ) (t : ℝ) :
    matrixForcedLinearDuhamel A b z₀ t =
      NormedSpace.exp (t • A) *ᵥ z₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ b s :=
  rfl

@[simp, grind =]
theorem matrixForcedLinearDuhamel_zero (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (z₀ : ι → ℝ) :
    matrixForcedLinearDuhamel A b z₀ 0 = z₀ := by simp [matrixForcedLinearDuhamel]

@[simp, grind =]
theorem matrixForcedLinearDuhamel_zero_forcing (A : Matrix ι ι ℝ) (z₀ : ι → ℝ) (t : ℝ) :
    matrixForcedLinearDuhamel A 0 z₀ t = NormedSpace.exp (t • A) *ᵥ z₀ := by
  simp [matrixForcedLinearDuhamel]

/-- Definitional formula for `matrixPhi1LeftStep`. -/
theorem matrixPhi1LeftStep_def (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (t₀ h : ℝ) (z : ι → ℝ) :
    matrixPhi1LeftStep A b t₀ h z =
      NormedSpace.exp (h • A) *ᵥ z + h • (phiSeries 1 (h • A) *ᵥ b t₀) := rfl

/-- Definitional formula for `matrixPhi1MidpointStep`. -/
theorem matrixPhi1MidpointStep_def (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (t₀ h : ℝ) (z : ι → ℝ) :
    matrixPhi1MidpointStep A b t₀ h z =
      NormedSpace.exp (h • A) *ᵥ z + h • (phiSeries 1 (h • A) *ᵥ b (t₀ + h / 2)) := rfl

@[simp, grind =]
theorem matrixPhi1LeftStep_zero_step (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (t₀ : ℝ) (z : ι → ℝ) :
    matrixPhi1LeftStep A b t₀ 0 z = z := by simp [matrixPhi1LeftStep]

@[simp, grind =]
theorem matrixPhi1MidpointStep_zero_step (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (t₀ : ℝ) (z : ι → ℝ) :
    matrixPhi1MidpointStep A b t₀ 0 z = z := by simp [matrixPhi1MidpointStep]

@[simp, grind =]
theorem matrixPhi1LeftStep_zero_forcing (A : Matrix ι ι ℝ) (t₀ h : ℝ) (z : ι → ℝ) :
    matrixPhi1LeftStep A 0 t₀ h z = NormedSpace.exp (h • A) *ᵥ z := by simp [matrixPhi1LeftStep]

@[simp, grind =]
theorem matrixPhi1MidpointStep_zero_forcing (A : Matrix ι ι ℝ) (t₀ h : ℝ) (z : ι → ℝ) :
    matrixPhi1MidpointStep A 0 t₀ h z = NormedSpace.exp (h • A) *ᵥ z := by
  simp [matrixPhi1MidpointStep]

@[simp, grind =]
theorem matrixPhi1LeftTrajectory_zero (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (grid : ℕ → ℝ) (z₀ : ι → ℝ) : matrixPhi1LeftTrajectory A b grid z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem matrixPhi1LeftTrajectory_succ (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (grid : ℕ → ℝ) (z₀ : ι → ℝ) (n : ℕ) :
    matrixPhi1LeftTrajectory A b grid z₀ (n + 1) =
      matrixPhi1LeftStep A b (grid n) (grid (n + 1) - grid n)
        (matrixPhi1LeftTrajectory A b grid z₀ n) := rfl

@[simp, grind =]
theorem matrixPhi1MidpointTrajectory_zero (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (grid : ℕ → ℝ) (z₀ : ι → ℝ) : matrixPhi1MidpointTrajectory A b grid z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem matrixPhi1MidpointTrajectory_succ (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (grid : ℕ → ℝ) (z₀ : ι → ℝ) (n : ℕ) :
    matrixPhi1MidpointTrajectory A b grid z₀ (n + 1) =
      matrixPhi1MidpointStep A b (grid n) (grid (n + 1) - grid n)
        (matrixPhi1MidpointTrajectory A b grid z₀ n) := rfl

private theorem hasSum_phiSeries_real {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (j : ℕ) (a : 𝔸) :
    HasSum (fun k : ℕ ↦ (((k + j).factorial : ℝ)⁻¹) • a ^ k) (phiSeries j a) := by
  rw [phiSeries_eq_tsum ℝ]
  refine Summable.hasSum (Summable.of_norm ?_)
  refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) a).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_inv, norm_inv, Real.norm_natCast, Real.norm_natCast]
  exact inv_anti₀ (Nat.cast_pos.mpr k.factorial_pos)
    (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k j))

private theorem toEuclideanCLM_phiSeries (j : ℕ) (M : Matrix ι ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (phiSeries j M) =
      phiSeries j (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  have hcont : Continuous (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) := by
    open scoped Matrix.Norms.Operator in
    exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      ).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hsum_R : HasSum (fun k : ℕ ↦ (((k + j).factorial : ℝ)⁻¹) • M ^ k) (phiSeries j M) :=
    (hasSum_matrix_phiSeries j M).congr_fun fun k ↦
      inv_natCast_smul_eq ℝ ℚ ((k + j).factorial) (M ^ k)
  have hsum_map := hsum_R.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).toAddMonoidHom hcont
  refine (hsum_map.congr_fun fun k ↦ ?_).unique
    (hasSum_phiSeries_real j (Matrix.toEuclideanCLM (𝕜 := ℝ) M))
  change _ = Matrix.toEuclideanCLM (𝕜 := ℝ) ((((k + j).factorial : ℝ)⁻¹) • M ^ k)
  rw [map_smul, map_pow]

private theorem toEuclideanCLM_exp (M : Matrix ι ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  simpa only [phiSeries_zero] using toEuclideanCLM_phiSeries 0 M

/-- Euclidean bridge for `matrixForcedLinearDuhamel`. -/
theorem toLp_matrixForcedLinearDuhamel (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (z₀ : ι → ℝ) (t : ℝ) :
    WithLp.toLp 2 (matrixForcedLinearDuhamel A b z₀ t) =
      forcedLinearDuhamel (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (fun s ↦ WithLp.toLp 2 (b s)) (WithLp.toLp 2 z₀) t := by
  simp only [matrixForcedLinearDuhamel, forcedLinearDuhamel, WithLp.toLp_add]
  rw [← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp, map_smul, toLp_intervalIntegral]
  congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp, map_smul]

/-- Euclidean bridge for `matrixPhi1LeftStep`. -/
theorem toLp_matrixPhi1LeftStep (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (t₀ h : ℝ) (z : ι → ℝ) :
    WithLp.toLp 2 (matrixPhi1LeftStep A b t₀ h z) =
      phi1LeftStep (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (fun s ↦ WithLp.toLp 2 (b s)) t₀ h (WithLp.toLp 2 z) := by
  simp only [matrixPhi1LeftStep, phi1LeftStep, WithLp.toLp_add, WithLp.toLp_smul]
  rw [← Matrix.toEuclideanCLM_toLp, ← Matrix.toEuclideanCLM_toLp,
    toEuclideanCLM_exp, toEuclideanCLM_phiSeries, map_smul]

/-- Euclidean bridge for `matrixPhi1MidpointStep`. -/
theorem toLp_matrixPhi1MidpointStep (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ) (t₀ h : ℝ) (z : ι → ℝ) :
    WithLp.toLp 2 (matrixPhi1MidpointStep A b t₀ h z) =
      phi1MidpointStep (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (fun s ↦ WithLp.toLp 2 (b s)) t₀ h (WithLp.toLp 2 z) := by
  simp only [matrixPhi1MidpointStep, phi1MidpointStep, WithLp.toLp_add, WithLp.toLp_smul]
  rw [← Matrix.toEuclideanCLM_toLp, ← Matrix.toEuclideanCLM_toLp,
    toEuclideanCLM_exp, toEuclideanCLM_phiSeries, map_smul]

/-- Euclidean bridge for `matrixPhi1LeftTrajectory`. -/
theorem toLp_matrixPhi1LeftTrajectory (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (grid : ℕ → ℝ) (z₀ : ι → ℝ) (n : ℕ) :
    WithLp.toLp 2 (matrixPhi1LeftTrajectory A b grid z₀ n) =
      phi1LeftTrajectory (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (fun s ↦ WithLp.toLp 2 (b s)) grid (WithLp.toLp 2 z₀) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matrixPhi1LeftTrajectory_succ, phi1LeftTrajectory_succ, toLp_matrixPhi1LeftStep, ih]

/-- Euclidean bridge for `matrixPhi1MidpointTrajectory`. -/
theorem toLp_matrixPhi1MidpointTrajectory (A : Matrix ι ι ℝ) (b : ℝ → ι → ℝ)
    (grid : ℕ → ℝ) (z₀ : ι → ℝ) (n : ℕ) :
    WithLp.toLp 2 (matrixPhi1MidpointTrajectory A b grid z₀ n) =
      phi1MidpointTrajectory (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (fun s ↦ WithLp.toLp 2 (b s)) grid (WithLp.toLp 2 z₀) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matrixPhi1MidpointTrajectory_succ, phi1MidpointTrajectory_succ,
      toLp_matrixPhi1MidpointStep, ih]

/-- Exact one-step cocycle identity for `matrixForcedLinearDuhamel`. -/
theorem matrixForcedLinearDuhamel_step_eq (A : Matrix ι ι ℝ) {b : ℝ → ι → ℝ}
    (z₀ : ι → ℝ) (t₀ t₁ : ℝ)
    (hb₀ : IntervalIntegrable b volume 0 t₀) (hb₁ : IntervalIntegrable b volume t₀ t₁) :
    matrixForcedLinearDuhamel A b z₀ t₁ =
      NormedSpace.exp ((t₁ - t₀) • A) *ᵥ matrixForcedLinearDuhamel A b z₀ t₀ +
        ∫ τ in (0 : ℝ)..(t₁ - t₀), NormedSpace.exp (((t₁ - t₀) - τ) • A) *ᵥ b (t₀ + τ) := by
  apply (WithLp.equiv 2 (ι → ℝ)).symm.injective; change WithLp.toLp 2 _ = WithLp.toLp 2 _
  rw [toLp_matrixForcedLinearDuhamel,
    forcedLinearDuhamel_step_eq (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 z₀) t₀ t₁
      (intervalIntegrable_toLp_iff.mpr hb₀) (intervalIntegrable_toLp_iff.mpr hb₁),
    WithLp.toLp_add, ← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp, map_smul,
    toLp_matrixForcedLinearDuhamel, toLp_intervalIntegral]
  congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by
    rw [← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp, map_smul]

/-- Homogeneous exactness of `matrixPhi1LeftTrajectory` on arbitrary meshes. -/
theorem matrixPhi1LeftTrajectory_zero_forcing (A : Matrix ι ι ℝ) (grid : ℕ → ℝ)
    (z₀ : ι → ℝ) (n : ℕ) :
    matrixPhi1LeftTrajectory A 0 grid z₀ n = NormedSpace.exp ((grid n - grid 0) • A) *ᵥ z₀ := by
  apply (WithLp.equiv 2 (ι → ℝ)).symm.injective; change WithLp.toLp 2 _ = WithLp.toLp 2 _
  rw [toLp_matrixPhi1LeftTrajectory,
    show (fun s : ℝ ↦ WithLp.toLp 2 ((0 : ℝ → ι → ℝ) s)) = 0 from rfl,
    phi1LeftTrajectory_zero_forcing, ← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp, map_smul]

/-- Homogeneous exactness of `matrixPhi1MidpointTrajectory` on arbitrary meshes. -/
theorem matrixPhi1MidpointTrajectory_zero_forcing (A : Matrix ι ι ℝ) (grid : ℕ → ℝ)
    (z₀ : ι → ℝ) (n : ℕ) :
    matrixPhi1MidpointTrajectory A 0 grid z₀ n =
      NormedSpace.exp ((grid n - grid 0) • A) *ᵥ z₀ := by
  apply (WithLp.equiv 2 (ι → ℝ)).symm.injective; change WithLp.toLp 2 _ = WithLp.toLp 2 _
  rw [toLp_matrixPhi1MidpointTrajectory,
    show (fun s : ℝ ↦ WithLp.toLp 2 ((0 : ℝ → ι → ℝ) s)) = 0 from rfl,
    phi1MidpointTrajectory_zero_forcing, ← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp, map_smul]

/-- Piecewise-constant multi-step exactness for `matrixPhi1LeftTrajectory`. -/
theorem matrixPhi1LeftTrajectory_eq_duhamel_of_piecewiseConst (A : Matrix ι ι ℝ) {b : ℝ → ι → ℝ}
    {grid : ℕ → ℝ} (z₀ : ι → ℝ) {n : ℕ} (h0 : grid 0 = 0)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hconst : ∀ j < n, ∃ c : ι → ℝ, ∀ t ∈ Set.Ico (grid j) (grid (j + 1)), b t = c) :
    matrixPhi1LeftTrajectory A b grid z₀ n = matrixForcedLinearDuhamel A b z₀ (grid n) := by
  apply (WithLp.equiv 2 (ι → ℝ)).symm.injective; change WithLp.toLp 2 _ = WithLp.toLp 2 _
  rw [toLp_matrixPhi1LeftTrajectory, toLp_matrixForcedLinearDuhamel]
  refine phi1LeftTrajectory_eq_forcedLinearDuhamel_of_piecewiseConst _ _ h0 hmono fun j hj ↦ ?_
  obtain ⟨c, hc⟩ := hconst j hj; exact ⟨WithLp.toLp 2 c, fun t ht ↦ congrArg _ (hc t ht)⟩

/-- Piecewise-constant multi-step exactness for `matrixPhi1MidpointTrajectory`. -/
theorem matrixPhi1MidpointTrajectory_eq_duhamel_of_piecewiseConst (A : Matrix ι ι ℝ)
    {b : ℝ → ι → ℝ} {grid : ℕ → ℝ} (z₀ : ι → ℝ) {n : ℕ} (h0 : grid 0 = 0)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hconst : ∀ j < n, ∃ c : ι → ℝ, ∀ t ∈ Set.Ioo (grid j) (grid (j + 1)), b t = c) :
    matrixPhi1MidpointTrajectory A b grid z₀ n = matrixForcedLinearDuhamel A b z₀ (grid n) := by
  apply (WithLp.equiv 2 (ι → ℝ)).symm.injective; change WithLp.toLp 2 _ = WithLp.toLp 2 _
  rw [toLp_matrixPhi1MidpointTrajectory, toLp_matrixForcedLinearDuhamel]
  refine phi1MidpointTrajectory_eq_forcedLinearDuhamel_of_piecewiseConst _ _ h0 hmono fun j hj ↦ ?_
  obtain ⟨c, hc⟩ := hconst j hj; exact ⟨WithLp.toLp 2 c, fun t ht ↦ congrArg _ (hc t ht)⟩

/-- Euclidean-norm global order-1 convergence for `matrixPhi1LeftTrajectory`. -/
theorem norm_toLp_matrixPhi1LeftTrajectory_sub_le (A : Matrix ι ι ℝ) {b : ℝ → ι → ℝ}
    {grid : ℕ → ℝ} (z₀ : ι → ℝ) {n : ℕ} {L₁ hmax : ℝ} (h0 : grid 0 = 0)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hmax_bound : ∀ j < n, grid (j + 1) - grid j ≤ hmax)
    (hb_int : ∀ j < n, IntervalIntegrable b volume (grid j) (grid (j + 1)))
    (hL : ∀ j < n, ∀ τ ∈ Set.Icc (0 : ℝ) (grid (j + 1) - grid j),
      ‖WithLp.toLp 2 (b (grid j + τ) - b (grid j))‖ ≤ L₁ * τ) :
    ‖WithLp.toLp 2
        (matrixPhi1LeftTrajectory A b grid z₀ n - matrixForcedLinearDuhamel A b z₀ (grid n))‖ ≤
      (1 / 2 : ℝ) * grid n *
        Real.exp (grid n * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖) * L₁ * hmax := by
  rw [WithLp.toLp_sub, toLp_matrixPhi1LeftTrajectory, toLp_matrixForcedLinearDuhamel]
  exact norm_phi1LeftTrajectory_sub_forcedLinearDuhamel_le
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 z₀) h0 hmono hmax_bound
    (fun j hj ↦ intervalIntegrable_toLp_iff.mpr (hb_int j hj))
    (fun j hj τ hτ ↦ by simpa only [← WithLp.toLp_sub] using hL j hj τ hτ)

/-- Euclidean-norm global order-2 convergence for `matrixPhi1MidpointTrajectory` under midpoint
Taylor bounds. -/
theorem norm_toLp_matrixPhi1MidpointTrajectory_sub_le (A : Matrix ι ι ℝ) {b : ℝ → ι → ℝ}
    {grid : ℕ → ℝ} (z₀ : ι → ℝ) {n : ℕ} {M₁ M₂ hmax : ℝ} (h0 : grid 0 = 0)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hmax_bound : ∀ j < n, grid (j + 1) - grid j ≤ hmax)
    (hb_int : ∀ j < n, IntervalIntegrable b volume (grid j) (grid (j + 1)))
    (hTaylor : ∀ j < n, ∃ v₁ : ι → ℝ, ‖WithLp.toLp 2 v₁‖ ≤ M₁ ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) (grid (j + 1) - grid j),
        ‖WithLp.toLp 2 (b (grid j + τ) -
          (b (grid j + (grid (j + 1) - grid j) / 2) +
            (τ - (grid (j + 1) - grid j) / 2) • v₁))‖ ≤
        (1 / 2 : ℝ) * M₂ * (τ - (grid (j + 1) - grid j) / 2) ^ 2) :
    ‖WithLp.toLp 2
        (matrixPhi1MidpointTrajectory A b grid z₀ n -
          matrixForcedLinearDuhamel A b z₀ (grid n))‖ ≤
      grid n * Real.exp (grid n * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖) *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * M₁ / 12 + M₂ / 24) * hmax ^ 2 := by
  rw [WithLp.toLp_sub, toLp_matrixPhi1MidpointTrajectory, toLp_matrixForcedLinearDuhamel]
  refine norm_phi1MidpointTrajectory_sub_forcedLinearDuhamel_le
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 z₀) h0 hmono hmax_bound
    (fun j hj ↦ intervalIntegrable_toLp_iff.mpr (hb_int j hj)) fun j hj ↦ ?_
  obtain ⟨v₁, hv₁, hM₂_j⟩ := hTaylor j hj
  exact ⟨WithLp.toLp 2 v₁, hv₁, fun τ hτ ↦ by
    simpa only [← WithLp.toLp_smul, ← WithLp.toLp_add, ← WithLp.toLp_sub] using hM₂_j τ hτ⟩

/-- Euclidean-norm global order-2 convergence for `matrixPhi1MidpointTrajectory` under $C^2$
regularity on $[0, T]$ ($T > 0$). -/
theorem norm_toLp_matrixPhi1MidpointTrajectory_sub_le_of_contDiffOn (A : Matrix ι ι ℝ)
    {b : ℝ → ι → ℝ} {grid : ℕ → ℝ} (z₀ : ι → ℝ) {n : ℕ} {T M₁ M₂ hmax : ℝ} (hT : 0 < T)
    (h0 : grid 0 = 0) (hgn : grid n ≤ T)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hmax_bound : ∀ j < n, grid (j + 1) - grid j ≤ hmax)
    (hb : ContDiffOn ℝ 2 (fun t ↦ WithLp.toLp 2 (b t)) (Set.Icc 0 T))
    (hM₁ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖derivWithin (fun s ↦ WithLp.toLp 2 (b s)) (Set.Icc 0 T) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖iteratedDerivWithin 2 (fun s ↦ WithLp.toLp 2 (b s)) (Set.Icc 0 T) t‖ ≤ M₂) :
    ‖WithLp.toLp 2
        (matrixPhi1MidpointTrajectory A b grid z₀ n -
          matrixForcedLinearDuhamel A b z₀ (grid n))‖ ≤
      grid n * Real.exp (grid n * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖) *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * M₁ / 12 + M₂ / 24) * hmax ^ 2 := by
  rw [WithLp.toLp_sub, toLp_matrixPhi1MidpointTrajectory, toLp_matrixForcedLinearDuhamel]
  exact norm_phi1MidpointTrajectory_sub_forcedLinearDuhamel_le_of_contDiffOn
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (WithLp.toLp 2 z₀) hT h0 hgn hmono hmax_bound hb hM₁ hM₂

/-- Bridge to `IsSemilinearMatrixODESolution`: when $b$ is continuous, `matrixForcedLinearDuhamel`
is a classical solution of $z'(t) = A z(t) + b(t)$. -/
theorem isSemilinearMatrixODESolution_matrixForcedLinearDuhamel (A : Matrix ι ι ℝ)
    {b : ℝ → ι → ℝ} (hb : Continuous b) (z₀ : ι → ℝ) :
    IsSemilinearMatrixODESolution A (fun t _ ↦ b t) (matrixForcedLinearDuhamel A b z₀) := by
  intro t
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  have hb_lp : Continuous fun s : ℝ ↦ WithLp.toLp 2 (b s) := e.symm.continuous.comp hb
  have hcomp := e.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_forcedLinearDuhamel (Matrix.toEuclideanCLM (𝕜 := ℝ) A) hb_lp (WithLp.toLp 2 z₀) t)
  have hfun : (⇑e ∘ forcedLinearDuhamel (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (fun r ↦ WithLp.toLp 2 (b r)) (WithLp.toLp 2 z₀)) = matrixForcedLinearDuhamel A b z₀ := by
    ext s i; simp only [Function.comp_apply, ← toLp_matrixForcedLinearDuhamel]; rfl
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  rw [← toLp_matrixForcedLinearDuhamel, Matrix.toEuclideanCLM_toLp]; rfl

end MatrixForcedLinear

/-! ### Sharpness and Separation Witnesses -/

section SharpnessWitnesses

/-- Sharpness witness for `phi1LeftStep`: on $\mathbb{R}$ with $A = 0$ and $b(t) = t$, the
one-step defect is identically $-h^2 / 2$. -/
theorem phi1LeftStep_linear_forcing_zero_op_defect (h : ℝ) :
    phi1LeftStep (0 : ℝ →L[ℝ] ℝ) id 0 h 0 - forcedLinearDuhamel (0 : ℝ →L[ℝ] ℝ) id 0 h =
      -(h ^ 2 / 2) := by
  have hL : phi1LeftStep (0 : ℝ →L[ℝ] ℝ) id 0 h 0 = 0 := by simp [phi1LeftStep]
  have hR : forcedLinearDuhamel (0 : ℝ →L[ℝ] ℝ) id 0 h = h ^ 2 / 2 := by
    simp [forcedLinearDuhamel, integral_id]
  rw [hL, hR, zero_sub]

/-- Exactness witness for `phi1MidpointStep`: on $\mathbb{R}$ with $A = 0$ and $b(t) = t$,
`phi1MidpointStep` is exact for every $h \in \mathbb{R}$. -/
theorem phi1MidpointStep_linear_forcing_zero_op_exact (h : ℝ) :
    phi1MidpointStep (0 : ℝ →L[ℝ] ℝ) id 0 h 0 = forcedLinearDuhamel (0 : ℝ →L[ℝ] ℝ) id 0 h := by
  have hdef := phi1MidpointStep_affine_forcing_sub_exact (0 : ℝ →L[ℝ] ℝ) (b := id) 0 1 0 h
    (fun τ _ ↦ by simp) 0
  have hzero : ((1 / 2 : ℝ) • phiSeries 1 (h • (0 : ℝ →L[ℝ] ℝ)) 1 -
      phiSeries 2 (h • (0 : ℝ →L[ℝ] ℝ)) 1) = 0 := by
    simp only [smul_zero, phiSeries_apply_zero, Nat.factorial]; norm_num
  have hduh : forcedLinearDuhamel (0 : ℝ →L[ℝ] ℝ) id 0 h =
      NormedSpace.exp (h • (0 : ℝ →L[ℝ] ℝ)) 0 +
        ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • (0 : ℝ →L[ℝ] ℝ)) (id (0 + τ)) := by
    simp [forcedLinearDuhamel]
  rw [hduh]; exact sub_eq_zero.mp (by rw [hdef, hzero, smul_zero])

/-- Sharpness witness for `phi1MidpointStep` at nonzero generator $A = \mathrm{id}_{\mathbb{R}}$:
for $b(t) = t$ and $h > 0$, the one-step defect is at least $h^3 / 12 > 0$. -/
theorem phi1MidpointStep_linear_forcing_id_op_defect_ge {h : ℝ} (hh : 0 < h) :
    h ^ 3 / 12 ≤
      phi1MidpointStep (ContinuousLinearMap.id ℝ ℝ) id 0 h 0 -
        forcedLinearDuhamel (ContinuousLinearMap.id ℝ ℝ) id 0 h := by
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hduh : forcedLinearDuhamel A id 0 h =
      NormedSpace.exp (h • A) 0 +
        ∫ τ in (0 : ℝ)..h, NormedSpace.exp ((h - τ) • A) (id (0 + τ)) := by
    simp [forcedLinearDuhamel]
  rw [hduh, phi1MidpointStep_affine_forcing_sub_exact A (b := id) 0 1 0 h (fun τ _ ↦ by simp) 0]
  have hpow (k : ℕ) : ((h • A) ^ k) (1 : ℝ) = h ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change (h • A) (((h • A) ^ k) 1) = _
      rw [ih, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, pow_succ']
  have hsum (j : ℕ) :
      HasSum (fun k : ℕ ↦ (((k + j).factorial : ℝ)⁻¹) * h ^ k) (phiSeries j (h • A) 1) :=
    ((hasSum_phiSeries_real j (h • A)).mapL
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).congr_fun fun k ↦ by
      rw [ContinuousLinearMap.apply_apply, smul_apply, hpow, smul_eq_mul]
  have hsum_diff : HasSum
      (fun k : ℕ ↦
        ((1 / 2 : ℝ) * (((k + 1).factorial : ℝ)⁻¹) - (((k + 2).factorial : ℝ)⁻¹)) * h ^ k)
      ((1 / 2 : ℝ) • phiSeries 1 (h • A) 1 - phiSeries 2 (h • A) 1) :=
    (((hsum 1).mul_left (1 / 2 : ℝ)).sub (hsum 2)).congr_fun fun k ↦ by ring
  have hnonneg (k : ℕ) :
      0 ≤ ((1 / 2 : ℝ) * (((k + 1).factorial : ℝ)⁻¹) - (((k + 2).factorial : ℝ)⁻¹)) * h ^ k := by
    refine mul_nonneg ?_ (pow_nonneg hh.le k)
    have hpos1 : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hinv : (((k + 2 : ℕ) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.le_add_left 2 k)
    rw [hfac, mul_inv]; nlinarith [inv_pos.mpr hpos1]
  have hge_term1 : h / 12 ≤ (1 / 2 : ℝ) • phiSeries 1 (h • A) 1 - phiSeries 2 (h • A) 1 := by
    have hle := hsum_diff.summable.le_tsum 1 (fun k _ ↦ hnonneg k)
    rw [hsum_diff.tsum_eq] at hle
    refine le_trans ?_ hle; simp only [Nat.factorial, pow_one]; norm_num; linarith
  calc h ^ 3 / 12 = h ^ 2 * (h / 12) := by ring
    _ ≤ h ^ 2 * ((1 / 2 : ℝ) • phiSeries 1 (h • A) 1 - phiSeries 2 (h • A) 1) :=
        mul_le_mul_of_nonneg_left hge_term1 (sq_nonneg h)
    _ = (h ^ 2) • ((1 / 2 : ℝ) • phiSeries 1 (h • A) 1 - phiSeries 2 (h • A) 1) := rfl

/-- Two-dimensional matrix separation witness on $\mathbb{R}^{\mathrm{Fin}\,2}$: at $h = 1$,
linear forcing separates `matrixPhi1LeftStep` from `matrixPhi1MidpointStep` at $A = 0$, while
`matrixPhi1MidpointStep` has nonzero defect at $A = I$. -/
theorem exists_matrixPhi1_midpoint_vs_left_separation :
    ∃ (b : ℝ → Fin 2 → ℝ),
      matrixPhi1LeftStep (0 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 0 ≠
        matrixForcedLinearDuhamel (0 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 ∧
      matrixPhi1MidpointStep (0 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 0 =
        matrixForcedLinearDuhamel (0 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 ∧
      matrixPhi1MidpointStep (1 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 0 ≠
        matrixForcedLinearDuhamel (1 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 := by
  let b : ℝ → Fin 2 → ℝ := fun t _ ↦ t
  have hcoord0 (i : Fin 2) :
      matrixForcedLinearDuhamel (0 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 i = 1 / 2 := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
      ).intervalIntegral_comp_comm
      ((continuous_pi fun _ ↦ continuous_id).intervalIntegrable (μ := volume) 0 1)
    simpa [matrixForcedLinearDuhamel, b, integral_id] using h.symm
  refine ⟨b, fun heq ↦ ?_, funext fun i ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congr_fun heq 0
    have hL : matrixPhi1LeftStep (0 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 0 0 = 0 := by
      simp [matrixPhi1LeftStep, b]
    rw [hL, hcoord0 0] at h0; norm_num at h0
  · rw [hcoord0 i]; simp [matrixPhi1MidpointStep, b]
  · have h0 := congr_fun heq 0
    have h1 : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := one_smul _ _
    have hduhamel : matrixForcedLinearDuhamel (1 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 =
        phiSeries 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ ↦ 1) := by
      have h := duhamelMonomialIntegral_eq (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (fun _ ↦ 1)
      simpa [matrixForcedLinearDuhamel, b, h1, Pi.smul_def] using h
    have hmid : matrixPhi1MidpointStep (1 : Matrix (Fin 2) (Fin 2) ℝ) b 0 1 0 =
        (1 / 2 : ℝ) • (phiSeries 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ ↦ 1)) := by
      have hb_half : b (0 + 1 / 2) = (1 / 2 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext i; simp [b]
      rw [matrixPhi1MidpointStep, h1, hb_half, Matrix.mulVec_smul]
      simp
    rw [hmid, hduhamel] at h0
    have hentry (j : ℕ) : (phiSeries j (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ ↦ (1 : ℝ))) 0 =
        phiSeries j (ContinuousLinearMap.id ℝ ℝ) 1 := by
      have hA : HasSum (fun k : ℕ ↦ (((k + j).factorial : ℝ)⁻¹))
          ((phiSeries j (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ ↦ (1 : ℝ))) 0) :=
        ((matrix_phiSeries_mulVec_hasSum j (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ (1 : ℝ))).map
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).toAddMonoidHom
          (continuous_apply 0)).congr_fun fun k ↦ by
            simp [Rat.smul_def]
      have hB : HasSum (fun k : ℕ ↦ (((k + j).factorial : ℝ)⁻¹))
          (phiSeries j (ContinuousLinearMap.id ℝ ℝ) 1) :=
        ((hasSum_phiSeries_real j (ContinuousLinearMap.id ℝ ℝ)).mapL
          (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).congr_fun fun k ↦ by
          have hid : ContinuousLinearMap.id ℝ ℝ = (1 : ℝ →L[ℝ] ℝ) := rfl
          rw [ContinuousLinearMap.apply_apply, hid, one_pow, smul_apply,
            ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      exact hA.unique hB
    have hge := phi1MidpointStep_linear_forcing_id_op_defect_ge (h := 1) zero_lt_one
    have hdef1 := phi1MidpointStep_affine_forcing_sub_exact (ContinuousLinearMap.id ℝ ℝ)
      (b := id) 0 1 0 1 (fun τ _ ↦ by simp) 0
    have hduh1 : forcedLinearDuhamel (ContinuousLinearMap.id ℝ ℝ) id 0 1 =
        NormedSpace.exp ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 +
          ∫ τ in (0 : ℝ)..1,
            NormedSpace.exp ((1 - τ) • ContinuousLinearMap.id ℝ ℝ) (id (0 + τ)) := by
      simp [forcedLinearDuhamel]
    rw [hduh1, hdef1] at hge
    simp only [one_pow, one_smul, smul_eq_mul] at hge
    simp only [Pi.smul_apply, smul_eq_mul, hentry 1, hentry 2] at h0
    linarith

end SharpnessWitnesses

end NumericalAnalysis
