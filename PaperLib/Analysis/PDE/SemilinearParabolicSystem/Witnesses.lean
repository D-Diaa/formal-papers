/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SemilinearParabolicSystem.Defs

import PaperLib.Analysis.PDE.SemilinearParabolicSystem.Comparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Classical Solution Witnesses and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)

Verification (under standard Lean axioms) module (`0` `PaperLib.Meta` imports and `0`
`megatheorem` axioms) providing
non-degenerate classical Dirichlet and Neumann system witnesses together with hypothesis-sharpness
counterexamples for the local existence pillars, uniqueness, quasi-positivity invariance, and the
strong parabolic minimum principle:

1. **Coupled 1D Dirichlet eigenmode witness (`isClassicalDirichletSystemSolutionOn_coupled_sin`)**:
   explicit time-dependent strictly positive solution
   `u(t, x) = ![e^t sin(x₀), e^t sin(x₀)]` of the weakly coupled 2-component Dirichlet system with
   `d = ![1, 1]` and `F(z) = ![2 z₁, 2 z₀]` on `(0, π) ⊆ ℝ¹`.
2. **Coupled `n`-dimensional Neumann finite-time blow-up witness
   (`isClassicalNeumannSystemSolutionOn_quadratic_blowUp_ball`,
   `tendsto_lpNorm_top_quadratic_blowUp_ball`,
   `not_exists_classical_neumann_quadratic_beyond_one`)**: explicit coupled nonlinear reaction
   `F(z) = ![z₀ z₁, z₀ z₁]` on `ball c R ⊆ ℝⁿ` (`n ≥ 1`, `R > 0`) whose classical Neumann solution
   `u(t, x) = ![(1 - t)⁻¹, (1 - t)⁻¹]` blows up in `L^∞(ball c R)` as `t → 1⁻` and admits no
   classical continuation past `T = 1`.
3. **Hypothesis-sharpness counterexamples**:
   * `not_exists_dirichlet_solution_of_nonzero_boundary_datum`: dropping `u₀|_{∂Ω} = 0` destroys
     short-time classical Dirichlet solvability.
   * `not_exists_uniform_neumann_lifespan_without_radius_bound`: dropping the uniform initial-data
     bound `|u₀ x i| ≤ R` destroys the uniform lifespan `δ > 0` in short-time Neumann existence.
   * `nonunique_neumann_solutions_of_nonlipschitz_reaction`: dropping local Lipschitz continuity of
     `F` in `z` (`F(z) = ![2 √|z₀|]`) produces distinct classical Neumann solutions `0` and `t²`
     from `u₀ = 0`.
   * `negativity_of_non_quasiPositive_reaction`: dropping `IsQuasiPositiveReactionOn` allows a
     classical Neumann solution from `u₀ = 0 ≥ 0` to become strictly negative for all `t > 0`.
   * `not_pos_everywhere_of_disconnected_open_set`: dropping `IsConnected U` in
     `pos_on_of_parabolic_subsolution_connected` allows a nonnegative caloric solution strictly
     positive on one component of `U` to vanish identically on another component.

## Main declarations

* `PaperLib.PDE.intervalZeroPi`, `PaperLib.PDE.coupledLinearReaction`,
  `PaperLib.PDE.coupledSinDatum`, `PaperLib.PDE.coupledSinSolution`,
  `PaperLib.PDE.isClassicalDirichletSystemSolutionOn_coupled_sin`.
* `PaperLib.PDE.quadraticCoupledReaction`, `PaperLib.PDE.quadraticBlowUpSolution`,
  `PaperLib.PDE.isAdmissibleParabolicReactionOn_quadraticCoupledReaction`,
  `PaperLib.PDE.isQuasiPositiveReactionOn_quadraticCoupledReaction`,
  `PaperLib.PDE.isClassicalNeumannSystemSolutionOn_quadratic_blowUp_ball`,
  `PaperLib.PDE.tendsto_lpNorm_top_quadratic_blowUp_ball`,
  `PaperLib.PDE.not_exists_classical_neumann_quadratic_beyond_one`.
* `PaperLib.PDE.not_exists_dirichlet_solution_of_nonzero_boundary_datum`,
  `PaperLib.PDE.not_exists_uniform_neumann_lifespan_without_radius_bound`,
  `PaperLib.PDE.nonunique_neumann_solutions_of_nonlipschitz_reaction`,
  `PaperLib.PDE.negativity_of_non_quasiPositive_reaction`,
  `PaperLib.PDE.not_pos_everywhere_of_disconnected_open_set`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Coupled 1D Dirichlet eigenmode classical witness on `(0, π)` -/

section CoupledDirichletWitness

/-- The bounded `C²` interval domain `(0, π) ⊆ EuclideanSpace ℝ (Fin 1)`. -/
def intervalZeroPi : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < Real.pi}

/-- Definitional unfolding of `PaperLib.PDE.intervalZeroPi`. -/
theorem intervalZeroPi_def :
    intervalZeroPi = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < Real.pi} := by
  rw [intervalZeroPi]

/-- Membership characterization for `PaperLib.PDE.intervalZeroPi`. -/
@[simp, grind =]
theorem mem_intervalZeroPi (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ intervalZeroPi ↔ 0 < x 0 ∧ x 0 < Real.pi := by
  rw [intervalZeroPi_def]; rfl

/-- `intervalZeroPi` is a bounded `C²` domain in `ℝ¹`. -/
theorem isC2BoundedDomain_intervalZeroPi : IsC2BoundedDomain zero_lt_one intervalZeroPi :=
  isC2BoundedDomain_Ioo_oneDim Real.pi_pos

/-- Weakly coupled 2-component linear reaction `F(x, z) = ![2 * z 1, 2 * z 0]`. -/
def coupledLinearReaction (_ : EuclideanSpace ℝ (Fin 1)) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * z 1, 2 * z 0]

/-- Definitional unfolding of `PaperLib.PDE.coupledLinearReaction`. -/
theorem coupledLinearReaction_def (x : EuclideanSpace ℝ (Fin 1)) (z : Fin 2 → ℝ) :
    coupledLinearReaction x z = ![2 * z 1, 2 * z 0] := by
  rw [coupledLinearReaction]

/-- First component evaluation of `PaperLib.PDE.coupledLinearReaction`. -/
@[simp, grind =]
theorem coupledLinearReaction_zero (x : EuclideanSpace ℝ (Fin 1)) (z : Fin 2 → ℝ) :
    coupledLinearReaction x z 0 = 2 * z 1 := by
  simp [coupledLinearReaction]

/-- Second component evaluation of `PaperLib.PDE.coupledLinearReaction`. -/
@[simp, grind =]
theorem coupledLinearReaction_one (x : EuclideanSpace ℝ (Fin 1)) (z : Fin 2 → ℝ) :
    coupledLinearReaction x z 1 = 2 * z 0 := by
  simp [coupledLinearReaction]

/-- Initial datum `u₀(x) = ![sin(x₀), sin(x₀)]` on `ℝ¹`. -/
def coupledSinDatum (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![Real.sin (x 0), Real.sin (x 0)]

/-- Definitional unfolding of `PaperLib.PDE.coupledSinDatum`. -/
theorem coupledSinDatum_def (x : EuclideanSpace ℝ (Fin 1)) :
    coupledSinDatum x = ![Real.sin (x 0), Real.sin (x 0)] := by
  rw [coupledSinDatum]

/-- Component evaluation of `PaperLib.PDE.coupledSinDatum`. -/
@[simp, grind =]
theorem coupledSinDatum_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    coupledSinDatum x i = Real.sin (x 0) := by
  fin_cases i <;> rfl

/-- Explicit coupled classical trajectory `u(t, x) = ![e^t sin(x₀), e^t sin(x₀)]`. -/
def coupledSinSolution (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![Real.exp t * Real.sin (x 0), Real.exp t * Real.sin (x 0)]

/-- Definitional unfolding of `PaperLib.PDE.coupledSinSolution`. -/
theorem coupledSinSolution_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    coupledSinSolution t x = ![Real.exp t * Real.sin (x 0), Real.exp t * Real.sin (x 0)] := by
  rw [coupledSinSolution]

/-- Component evaluation of `PaperLib.PDE.coupledSinSolution`. -/
@[simp, grind =]
theorem coupledSinSolution_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    coupledSinSolution t x i = Real.exp t * Real.sin (x 0) := by
  fin_cases i <;> rfl

/-- `coupledLinearReaction` is an admissible parabolic reaction on `intervalZeroPi`. -/
theorem isAdmissibleParabolicReactionOn_coupledLinearReaction :
    IsAdmissibleParabolicReactionOn intervalZeroPi coupledLinearReaction := by
  rw [isAdmissibleParabolicReactionOn_iff]
  refine ⟨1, one_pos, fun R _ ↦ ⟨0, 2, fun z _ ↦ ?_, fun _ _ ↦ ?_⟩⟩
  · intro x _ y _
    simp [coupledLinearReaction]
  · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_)
    rw [NNReal.coe_ofNat, dist_pi_le_iff (mul_nonneg zero_le_two dist_nonneg)]
    intro i
    fin_cases i
    · change |2 * z₁ 1 - 2 * z₂ 1| ≤ 2 * dist z₁ z₂
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left
        (Real.dist_eq _ _ ▸ dist_le_pi_dist z₁ z₂ 1) (by norm_num)
    · change |2 * z₁ 0 - 2 * z₂ 0| ≤ 2 * dist z₁ z₂
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left
        (Real.dist_eq _ _ ▸ dist_le_pi_dist z₁ z₂ 0) (by norm_num)

/-- `coupledLinearReaction` is quasi-positive on `intervalZeroPi`. -/
theorem isQuasiPositiveReactionOn_coupledLinearReaction :
    IsQuasiPositiveReactionOn intervalZeroPi coupledLinearReaction := by
  rw [isQuasiPositiveReactionOn_iff]
  intro _ _ z hz i _
  fin_cases i
  · change 0 ≤ 2 * z 1; linarith [hz 1]
  · change 0 ≤ 2 * z 0; linarith [hz 0]

private def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

private lemma coord0CLM_apply (x : EuclideanSpace ℝ (Fin 1)) : coord0CLM x = x 0 := rfl

private lemma frontier_intervalZeroPi_subset :
    frontier intervalZeroPi ⊆ {y : EuclideanSpace ℝ (Fin 1) | y 0 = 0 ∨ y 0 = Real.pi} := by
  intro y hy
  have hcl : 0 ≤ y 0 ∧ y 0 ≤ Real.pi := by
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 1) | 0 ≤ z 0 ∧ z 0 ≤ Real.pi} :=
      (isClosed_le continuous_const coord0CLM.continuous).inter
        (isClosed_le coord0CLM.continuous continuous_const)
    have hsub_cl : intervalZeroPi ⊆
        {z : EuclideanSpace ℝ (Fin 1) | 0 ≤ z 0 ∧ z 0 ≤ Real.pi} :=
      fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩
    exact closure_minimal hsub_cl hclosed hy.1
  have hnot_open : ¬ (0 < y 0 ∧ y 0 < Real.pi) := by
    have hopen : IsOpen intervalZeroPi := isC2BoundedDomain_intervalZeroPi.isOpen
    rw [frontier, hopen.interior_eq] at hy
    exact hy.2
  rcases eq_or_lt_of_le hcl.1 with h0 | hpos
  · exact Or.inl h0.symm
  · rcases eq_or_lt_of_le hcl.2 with hpi | hlt
    · exact Or.inr hpi
    · exact absurd ⟨hpos, hlt⟩ hnot_open

private lemma laplacian_sin_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0)) x =
      -Real.sin (x 0) := by
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (coord0CLM y)) =
      fun y ↦ Real.cos (coord0CLM y) • coord0CLM := by
    ext y v
    have hd : fderiv ℝ (fun z ↦ Real.sin (coord0CLM z)) y = _ :=
      ((Real.hasDerivAt_sin (coord0CLM y)).comp_hasFDerivAt y coord0CLM.hasFDerivAt).fderiv
    rw [hd]
  have h2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (coord0CLM y))) x =
      (-Real.sin (coord0CLM x) • coord0CLM).smulRight coord0CLM := by
    rw [h1]
    have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (coord0CLM y))
        (-Real.sin (coord0CLM x) • coord0CLM) x :=
      (Real.hasDerivAt_cos (coord0CLM x)).comp_hasFDerivAt x coord0CLM.hasFDerivAt
    exact (hc.smul_const coord0CLM).fderiv
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hb0 : (b 0) 0 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f := fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (coord0CLM y)) b) x
  simp only [coord0CLM_apply] at hlap h2
  rw [hlap, Fin.sum_univ_one, iteratedFDeriv_two_apply, h2]
  simp [coord0CLM_apply, hb0]

/-- **Base-case Dirichlet witness**: for every `T > 0`, `coupledSinSolution` is a strictly positive
classical solution of the coupled 2-component Dirichlet system on `intervalZeroPi` with
`d = ![1, 1]` and `coupledLinearReaction`. -/
theorem isClassicalDirichletSystemSolutionOn_coupled_sin {T : ℝ} (hT : 0 < T) :
    IsClassicalDirichletSystemSolutionOn intervalZeroPi (![1, 1]) coupledLinearReaction
      coupledSinDatum T coupledSinSolution ∧
    (∀ t ∈ Ico 0 T, ∀ x ∈ intervalZeroPi, ∀ i, 0 < coupledSinSolution t x i) := by
  have hsin_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0)) :=
    Real.contDiff_sin.comp coord0CLM.contDiff
  have hsin_cd2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0)) :=
    hsin_cd.of_le (by norm_num)
  have hcomp_eq : ∀ t x (i : Fin 2), coupledSinSolution t x i = Real.exp t * Real.sin (x 0) := by
    intro t x i; fin_cases i <;> rfl
  refine ⟨(isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mpr
    ⟨hT, fun i ↦ ?_, fun x _ i ↦ ?_, fun t _ y hy i ↦ ?_, fun t _ i ↦ ?_, fun t _ i ↦ ?_,
      fun t _ x _ i ↦ ?_, fun t ht ↦ ?_⟩, fun t _ x hx i ↦ ?_⟩
  · have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        Real.exp p.1 * Real.sin (p.2 0)) :=
      (Real.continuous_exp.comp continuous_fst).mul (hsin_cd.continuous.comp continuous_snd)
    exact (hc.congr fun p ↦ (hcomp_eq p.1 p.2 i).symm).continuousOn
  · fin_cases i <;> simp [coupledSinSolution, coupledSinDatum]
  · rcases frontier_intervalZeroPi_subset hy with hy0 | hypi
    · rw [hcomp_eq, hy0, Real.sin_zero, mul_zero]
    · rw [hcomp_eq, hypi, Real.sin_pi, mul_zero]
  · refine ⟨gradient (fun y ↦ Real.exp t * Real.sin (y 0)), ?_, fun x _ ↦ ?_⟩
    · exact (((contDiff_const.mul hsin_cd2).of_le one_le_two).continuous_gradient
        (by norm_num)).continuousOn
    · simp only [funext fun y ↦ hcomp_eq t y i]
  · simp only [funext fun x ↦ hcomp_eq t x i]
    exact (contDiff_const.mul hsin_cd2).contDiffOn
  · have hfn_y : (fun y ↦ coupledSinSolution t y i) =
        (Real.exp t) • fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0) :=
      funext fun y ↦ by simp [smul_eq_mul]
    have hfn_s : (fun s ↦ coupledSinSolution s x i) = fun s ↦ Real.exp s * Real.sin (x 0) :=
      funext fun s ↦ hcomp_eq s x i
    rw [hfn_y, hfn_s, InnerProductSpace.laplacian_smul (Real.exp t) hsin_cd2.contDiffAt,
      laplacian_sin_coord0 x]
    have hdi : (![(1 : ℝ), 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
    have hFi : coupledLinearReaction x (coupledSinSolution t x) i =
        2 * (Real.exp t * Real.sin (x 0)) := by
      fin_cases i <;> simp [coupledLinearReaction, coupledSinSolution]
    rw [hdi, hFi]
    simp only [smul_eq_mul]
    exact ((Real.hasDerivAt_exp t).mul_const (Real.sin (x 0))).congr_deriv (by ring)
  · let ε : ℝ := min t (T - t) / 2
    have hε : 0 < ε := half_pos (lt_min ht.1 (sub_pos.mpr ht.2))
    have hsub : Icc (t - ε) (t + ε) ⊆ Ioo 0 T := fun s hs ↦
      ⟨by dsimp only [ε] at hs; linarith [hs.1, min_le_left t (T - t), ht.1],
       by dsimp only [ε] at hs; linarith [hs.2, min_le_right t (T - t), ht.2]⟩
    refine ⟨ε, hε, hsub, Real.exp T, fun s hs x _ i ↦ ?_⟩
    have hs_lt_T : s < T := (hsub hs).2
    have hfn_s : (fun τ ↦ coupledSinSolution τ x i) = fun τ ↦ Real.exp τ * Real.sin (x 0) :=
      funext fun τ ↦ hcomp_eq τ x i
    have hfn_y : (fun y ↦ coupledSinSolution s y i) =
        (Real.exp s) • fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0) :=
      funext fun y ↦ by simp [smul_eq_mul]
    have hd_s : deriv (fun τ ↦ Real.exp τ * Real.sin (x 0)) s = Real.exp s * Real.sin (x 0) :=
      ((Real.hasDerivAt_exp s).mul_const (Real.sin (x 0))).deriv
    rw [hfn_s, hd_s, hfn_y, InnerProductSpace.laplacian_smul (Real.exp s) hsin_cd2.contDiffAt,
      laplacian_sin_coord0 x]
    simp only [smul_eq_mul, mul_neg, abs_neg, abs_mul, abs_of_pos (Real.exp_pos s)]
    have hle : Real.exp s * |Real.sin (x 0)| ≤ Real.exp T :=
      (mul_le_of_le_one_right (Real.exp_pos s).le (Real.abs_sin_le_one _)).trans
        (Real.exp_le_exp.mpr hs_lt_T.le)
    exact ⟨hle, hle⟩
  · rw [hcomp_eq]
    exact mul_pos (Real.exp_pos t) (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)

end CoupledDirichletWitness

/-! ### 2. Coupled `n`-dimensional Neumann finite-time blow-up witness on `ball c R` -/

section CoupledNeumannBlowUpWitness

variable {n : ℕ}

/-- Coupled nonlinear quadratic reaction `F(x, z) = ![z 0 * z 1, z 0 * z 1]`. -/
def quadraticCoupledReaction (_ : EuclideanSpace ℝ (Fin n)) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 0 * z 1, z 0 * z 1]

/-- Definitional unfolding of `PaperLib.PDE.quadraticCoupledReaction`. -/
theorem quadraticCoupledReaction_def (x : EuclideanSpace ℝ (Fin n)) (z : Fin 2 → ℝ) :
    quadraticCoupledReaction x z = ![z 0 * z 1, z 0 * z 1] := by
  rw [quadraticCoupledReaction]

/-- Component evaluation of `PaperLib.PDE.quadraticCoupledReaction`. -/
@[simp, grind =]
theorem quadraticCoupledReaction_apply (x : EuclideanSpace ℝ (Fin n)) (z : Fin 2 → ℝ) (i : Fin 2) :
    quadraticCoupledReaction x z i = z 0 * z 1 := by
  fin_cases i <;> rfl

/-- Explicit ODE-mode blow-up trajectory `u(t, x) = ![(1 - t)⁻¹, (1 - t)⁻¹]`. -/
def quadraticBlowUpSolution (t : ℝ) (_ : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  ![(1 - t)⁻¹, (1 - t)⁻¹]

/-- Definitional unfolding of `PaperLib.PDE.quadraticBlowUpSolution`. -/
theorem quadraticBlowUpSolution_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticBlowUpSolution t x = ![(1 - t)⁻¹, (1 - t)⁻¹] := by
  rw [quadraticBlowUpSolution]

/-- Component evaluation of `PaperLib.PDE.quadraticBlowUpSolution`. -/
@[simp, grind =]
theorem quadraticBlowUpSolution_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin 2) :
    quadraticBlowUpSolution t x i = (1 - t)⁻¹ := by
  fin_cases i <;> rfl

/-- `quadraticCoupledReaction` is admissible on every set `Ω ⊆ ℝⁿ`. -/
theorem isAdmissibleParabolicReactionOn_quadraticCoupledReaction
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsAdmissibleParabolicReactionOn Ω quadraticCoupledReaction := by
  rw [isAdmissibleParabolicReactionOn_iff]
  refine ⟨1, one_pos, fun R hR ↦ ⟨0, (2 * R).toNNReal, fun z _ ↦ ?_, fun _ _ ↦ ?_⟩⟩
  · intro x _ y _; simp [quadraticCoupledReaction]
  · refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Real.coe_toNNReal (2 * R) (by positivity),
      dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
    intro i
    have hid : z₁ 0 * z₁ 1 - z₂ 0 * z₂ 1 =
        (z₁ 0 - z₂ 0) * z₁ 1 + z₂ 0 * (z₁ 1 - z₂ 1) := by ring
    have hd0 : |z₁ 0 - z₂ 0| ≤ dist z₁ z₂ := Real.dist_eq _ _ ▸ dist_le_pi_dist z₁ z₂ 0
    have hd1 : |z₁ 1 - z₂ 1| ≤ dist z₁ z₂ := Real.dist_eq _ _ ▸ dist_le_pi_dist z₁ z₂ 1
    have hbound : |z₁ 0 * z₁ 1 - z₂ 0 * z₂ 1| ≤ 2 * R * dist z₁ z₂ := by
      calc |z₁ 0 * z₁ 1 - z₂ 0 * z₂ 1|
          = |(z₁ 0 - z₂ 0) * z₁ 1 + z₂ 0 * (z₁ 1 - z₂ 1)| := by rw [hid]
        _ ≤ |(z₁ 0 - z₂ 0) * z₁ 1| + |z₂ 0 * (z₁ 1 - z₂ 1)| := abs_add_le _ _
        _ = |z₁ 0 - z₂ 0| * |z₁ 1| + |z₂ 0| * |z₁ 1 - z₂ 1| := by rw [abs_mul, abs_mul]
        _ ≤ dist z₁ z₂ * R + R * dist z₁ z₂ :=
            add_le_add (mul_le_mul hd0 (hz₁ 1) (abs_nonneg _) dist_nonneg)
              (mul_le_mul (hz₂ 0) hd1 (abs_nonneg _) hR)
        _ = 2 * R * dist z₁ z₂ := by ring
    fin_cases i <;> simpa [quadraticCoupledReaction, Real.dist_eq] using hbound

/-- `quadraticCoupledReaction` is quasi-positive on every set `Ω ⊆ ℝⁿ`. -/
theorem isQuasiPositiveReactionOn_quadraticCoupledReaction
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsQuasiPositiveReactionOn Ω quadraticCoupledReaction := by
  rw [isQuasiPositiveReactionOn_iff]
  intro _ _ z hz i _
  fin_cases i <;> simp [quadraticCoupledReaction, mul_nonneg (hz 0) (hz 1)]

/-- **Base-case Neumann blow-up witness**: on any `ball c R ⊆ ℝⁿ` (`n ≥ 1`, `R > 0`),
`quadraticBlowUpSolution` is a classical Neumann system solution on `[0, 1)` starting from
`fun _ ↦ ![1, 1]`. -/
theorem isClassicalNeumannSystemSolutionOn_quadratic_blowUp_ball
    (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) (d : Fin 2 → ℝ) :
    IsClassicalNeumannSystemSolutionOn (ball c R) d quadraticCoupledReaction
      (fun _ ↦ ![1, 1]) 1 quadraticBlowUpSolution := by
  have hcomp : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin 2),
      quadraticBlowUpSolution t x i = (1 - t)⁻¹ := by
    intro t x i; fin_cases i <;> rfl
  rw [isClassicalNeumannSystemSolutionOn_iff]
  refine ⟨one_pos, fun i ↦ ?_, fun _ _ i ↦ ?_, fun t _ i ↦ ?_, fun t _ i ↦ ?_,
    fun t ht x _ i ↦ ?_, fun t ht ↦ ?_⟩
  · refine (ContinuousOn.inv₀ (continuousOn_const.sub continuous_fst.continuousOn) ?_).congr
      fun p _ ↦ hcomp p.1 p.2 i
    intro p hp; dsimp only [Pi.sub_apply]; linarith [hp.1.2]
  · fin_cases i <;> simp [quadraticBlowUpSolution]
  · refine ⟨0, continuousOn_const, fun x _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩
    simp [gradient]
  · simp only [funext fun x ↦ hcomp t x i]
    exact contDiffOn_const
  · have hfn_y : (fun y ↦ quadraticBlowUpSolution t y i) = fun _ ↦ (1 - t)⁻¹ :=
      funext fun y ↦ hcomp t y i
    have hfn_s : (fun s ↦ quadraticBlowUpSolution s x i) = fun s ↦ (1 - s)⁻¹ :=
      funext fun s ↦ hcomp s x i
    have hFi : quadraticCoupledReaction x (quadraticBlowUpSolution t x) i =
        (1 - t)⁻¹ * (1 - t)⁻¹ := by fin_cases i <;> rfl
    rw [hfn_y, hfn_s, hFi, InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, zero_add]
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    exact (((hasDerivAt_id t).const_sub (1 : ℝ)).inv hne).congr_deriv (by field_simp [hne]; rfl)
  · let ε : ℝ := min t (1 - t) / 2
    have hε : 0 < ε := half_pos (lt_min ht.1 (sub_pos.mpr ht.2))
    have hsub : Icc (t - ε) (t + ε) ⊆ Ioo 0 1 := fun s hs ↦
      ⟨by dsimp only [ε] at hs; linarith [hs.1, min_le_left t (1 - t), ht.1],
       by dsimp only [ε] at hs; linarith [hs.2, min_le_right t (1 - t), ht.2]⟩
    let δ₀ : ℝ := (1 - t) / 2
    have hδ₀_pos : 0 < δ₀ := half_pos (sub_pos.mpr ht.2)
    refine ⟨ε, hε, hsub, δ₀⁻¹ ^ 2, fun s hs x _ i ↦ ?_⟩
    have hs_hi : δ₀ ≤ 1 - s := by
      dsimp only [δ₀, ε] at hs ⊢
      linarith [hs.2, min_le_right t (1 - t)]
    have hs_pos : 0 < 1 - s := hδ₀_pos.trans_le hs_hi
    have hfn_s : (fun τ ↦ quadraticBlowUpSolution τ x i) = fun τ ↦ (1 - τ)⁻¹ :=
      funext fun τ ↦ hcomp τ x i
    have hfn_y : (fun y ↦ quadraticBlowUpSolution s y i) = fun _ ↦ (1 - s)⁻¹ :=
      funext fun y ↦ hcomp s y i
    have hder : deriv (fun τ : ℝ ↦ (1 - τ)⁻¹) s = (1 - s)⁻¹ ^ 2 :=
      ((((hasDerivAt_id s).const_sub (1 : ℝ)).inv hs_pos.ne').congr_deriv
        (by field_simp [hs_pos.ne']; rfl)).deriv
    rw [hfn_s, hder, hfn_y, InnerProductSpace.laplacian_const, Pi.zero_apply, abs_zero]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact ⟨pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) (inv_anti₀ hδ₀_pos hs_hi) 2,
      sq_nonneg _⟩

/-- The `L^∞(ball c R)` norm sum of `quadraticBlowUpSolution` tends to `+∞` as `t → 1⁻`. -/
theorem tendsto_lpNorm_top_quadratic_blowUp_ball {hn : 0 < n}
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun t ↦
        lpNorm (fun x ↦ quadraticBlowUpSolution t x 0) ⊤ (volume.restrict (ball c R)) +
        lpNorm (fun x ↦ quadraticBlowUpSolution t x 1) ⊤ (volume.restrict (ball c R)))
      (𝓝[<] 1) atTop := by
  have hΩ := isC2BoundedDomain_ball hn c hR
  have hc_cl : c ∈ closure (ball c R) := subset_closure (mem_ball_self hR)
  rw [Filter.tendsto_atTop]
  intro b
  let δ : ℝ := min (1 / 2) ((max b 0 + 1)⁻¹)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (1 : ℝ) hδ)] with t ht
  have ht_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have h1 : (1 - t)⁻¹ ≤ lpNorm (fun x ↦ quadraticBlowUpSolution t x 0) ⊤
      (volume.restrict (ball c R)) := by
    have hle := abs_le_lpNorm_top_of_continuousOn_closure hΩ (f := fun _ ↦ (1 - t)⁻¹)
      continuousOn_const hc_cl
    simpa [quadraticBlowUpSolution, abs_of_pos (inv_pos.mpr ht_pos)] using hle
  have h2 : 0 ≤ lpNorm (fun x ↦ quadraticBlowUpSolution t x 1) ⊤ (volume.restrict (ball c R)) :=
    lpNorm_nonneg
  have hlt_δ : 1 - t < (max b 0 + 1)⁻¹ :=
    (sub_lt_comm.mp ht.1).trans_le (min_le_right _ _)
  have hinv_gt : max b 0 + 1 < (1 - t)⁻¹ :=
    (lt_inv_comm₀ ht_pos (by positivity)).mp hlt_δ
  linarith [le_max_left b 0]

/-- Proof (under standard Lean axioms) that `quadraticCoupledReaction` admits NO classical Neumann
  continuation past
`T = 1` from `u₀ = ![1, 1]` on `ball c R` (`n ≥ 1`, `R > 0`, `dᵢ > 0`). -/
theorem not_exists_classical_neumann_quadratic_beyond_one {hn : 0 < n}
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) {T : ℝ} (hT : 1 < T) :
    ¬ ∃ u, IsClassicalNeumannSystemSolutionOn (ball c R) d quadraticCoupledReaction
      (fun _ ↦ ![1, 1]) T u := by
  rintro ⟨u, hu⟩
  have hΩ := isC2BoundedDomain_ball hn c hR
  have hu_one := hu.mono one_pos hT.le
  have hblow := isClassicalNeumannSystemSolutionOn_quadratic_blowUp_ball c R d
  have heq := classical_neumann_system_solution_unique hΩ hd
    (isAdmissibleParabolicReactionOn_quadraticCoupledReaction (ball c R)) hu_one hblow
  have hcont := ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hu).2.1 0
  have hc_cl : c ∈ closure (ball c R) := subset_closure (mem_ball_self hR)
  have hslice_c : ContinuousWithinAt (fun t ↦ u t c 0) (Ico 0 T) 1 :=
    (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht ↦ ⟨ht, hc_cl⟩)) 1 ⟨zero_le_one, hT⟩
  rw [Metric.continuousWithinAt_iff] at hslice_c
  obtain ⟨δ, hδ, hclose⟩ := hslice_c 1 one_pos
  let t_a : ℝ := 1 - δ / 2
  let t_b : ℝ := 1 - (|u 1 c 0| + 2)⁻¹
  let t₀ : ℝ := max (1 / 2 : ℝ) (max t_a t_b)
  have ht₀_lt : t₀ < 1 :=
    max_lt (by norm_num) (max_lt (by dsimp only [t_a]; linarith)
      (by dsimp only [t_b]; exact sub_lt_self 1 (by positivity)))
  have ht₀_Ico : t₀ ∈ Ico 0 1 := ⟨le_trans (by norm_num) (le_max_left _ _), ht₀_lt⟩
  have hdist : dist t₀ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt)]
    have hge_a : t_a ≤ t₀ := (le_max_left t_a t_b).trans (le_max_right (1 / 2 : ℝ) (max t_a t_b))
    dsimp only [t_a] at hge_a
    linarith
  have hcl := hclose ⟨ht₀_Ico.1, ht₀_lt.trans hT⟩ hdist
  rw [Real.dist_eq, congrFun (heq t₀ ht₀_Ico c hc_cl) 0] at hcl
  simp only [quadraticBlowUpSolution, Matrix.cons_val_zero] at hcl
  have h1 : 1 - t₀ ≤ (|u 1 c 0| + 2)⁻¹ := by
    have hge_b : t_b ≤ t₀ := (le_max_right t_a t_b).trans (le_max_right (1 / 2 : ℝ) (max t_a t_b))
    dsimp only [t_b] at hge_b
    linarith
  have h2 : |u 1 c 0| + 2 ≤ (1 - t₀)⁻¹ :=
    (le_inv_comm₀ (a := 1 - t₀) (b := |u 1 c 0| + 2)
      (sub_pos.mpr ht₀_lt) (by positivity)).mp h1
  linarith [(abs_lt.mp hcl).2, le_abs_self (u 1 c 0)]

end CoupledNeumannBlowUpWitness

/-! ### 3. Hypothesis-sharpness counterexamples (standard Lean axioms only) -/

section SharpnessCounterexamples

variable {n m : ℕ}

/-- **Sharpness of boundary compatibility `u₀|_{∂Ω} = 0`** in
`exists_local_classical_dirichlet_system_solution`: any initial datum nonzero at a boundary point
`y₀ ∈ frontier Ω` admits no classical Dirichlet solution on any `[0, δ)` (`δ > 0`). -/
theorem not_exists_dirichlet_solution_of_nonzero_boundary_datum
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    {y₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin m}
    (hy₀ : y₀ ∈ frontier Ω) (hne : u₀ y₀ i₀ ≠ 0) :
    ¬ ∃ δ > 0, ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ δ u := by
  rintro ⟨δ, _, u, hu⟩
  obtain ⟨hδ, _, hu0, hbc, _, _, _, _⟩ :=
    (isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hu
  have h1 : u 0 y₀ i₀ = u₀ y₀ i₀ := hu0 y₀ (frontier_subset_closure hy₀) i₀
  have h2 : u 0 y₀ i₀ = 0 := hbc 0 ⟨le_rfl, hδ⟩ y₀ hy₀ i₀
  exact hne (h1.symm.trans h2)

/-- **Sharpness of the uniform `L^∞` ball bound `|u₀ x i| ≤ R`** in
`exists_local_classical_neumann_system_solution`: for `quadraticCoupledReaction` on `ball c R`
(`n ≥ 1`, `R > 0`, `dᵢ > 0`), there is NO uniform positive lifespan `δ > 0` working across all
continuous initial data `u₀ ∈ C(closure (ball c R); ℝ²)`. -/
theorem not_exists_uniform_neumann_lifespan_without_radius_bound {hn : 0 < n}
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) :
    ¬ ∃ δ > 0, ∀ u₀ : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ),
      (∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure (ball c R))) →
      ∃ u, IsClassicalNeumannSystemSolutionOn (ball c R) d quadraticCoupledReaction u₀ δ u := by
  rintro ⟨δ, hδ, hex⟩
  let a : ℝ := δ / 2
  have ha : 0 < a := half_pos hδ
  obtain ⟨u, hu⟩ := hex (fun _ ↦ ![a⁻¹, a⁻¹]) (fun _ ↦ continuousOn_const)
  -- Rescale `v(s, x) := a • u (a * s) x` on `[0, δ / a) = [0, 2)`:
  let v : ℝ → EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ) := fun s x i ↦ a * u (a * s) x i
  obtain ⟨_, hu_c, hu_0, hu_neu, hu_cd, hu_pde, hu_loc⟩ :=
    (isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hu
  have hv_sol : IsClassicalNeumannSystemSolutionOn (ball c R) (fun i ↦ a * d i)
      quadraticCoupledReaction (fun _ ↦ ![1, 1]) 2 v := by
    rw [isClassicalNeumannSystemSolutionOn_iff]
    refine ⟨two_pos, fun i ↦ ?_, fun x hx i ↦ ?_, fun s hs i ↦ ?_, fun s hs i ↦ ?_,
      fun s hs x hx i ↦ ?_, fun s hs ↦ ?_⟩
    · have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (a * p.1, p.2))
          (Ico 0 2 ×ˢ closure (ball c R)) (Ico 0 δ ×ˢ closure (ball c R)) :=
        fun p hp ↦ ⟨⟨mul_nonneg ha.le hp.1.1, by dsimp only [a]; nlinarith [hp.1.2]⟩, hp.2⟩
      exact continuousOn_const.mul
        ((hu_c i).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
          hmaps)
    · dsimp only [v]
      rw [mul_zero, hu_0 x hx i]
      fin_cases i
      · exact mul_inv_cancel₀ ha.ne'
      · exact mul_inv_cancel₀ ha.ne'
    · have hs_δ : a * s ∈ Ioo 0 δ := ⟨mul_pos ha hs.1, by dsimp only [a]; nlinarith [hs.2]⟩
      obtain ⟨g, hg_c, hg_e, hg_n⟩ := hu_neu (a * s) hs_δ i
      refine ⟨a • g, continuousOn_const.smul hg_c, fun x hx ↦ ?_, fun y hy ν hν ↦ ?_⟩
      · have hd_at : DifferentiableAt ℝ (fun y ↦ u (a * s) y i) x :=
          ((hu_cd (a * s) hs_δ i).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt two_ne_zero
        have hfd : fderiv ℝ (fun y ↦ a * u (a * s) y i) x =
            a • fderiv ℝ (fun y ↦ u (a * s) y i) x :=
          (hd_at.hasFDerivAt.const_mul a).fderiv
        dsimp only [v]
        rw [Pi.smul_apply, ← hg_e x hx]
        simp only [gradient, hfd, map_smul]
      · simp only [Pi.smul_apply]
        rw [real_inner_smul_left, hg_n y hy ν hν, mul_zero]
    · exact contDiffOn_const.mul
        (hu_cd (a * s) ⟨mul_pos ha hs.1, by dsimp only [a]; nlinarith [hs.2]⟩ i)
    · have hs_δ : a * s ∈ Ioo 0 δ := ⟨mul_pos ha hs.1, by dsimp only [a]; nlinarith [hs.2]⟩
      have h1 := ((hu_pde (a * s) hs_δ x hx i).comp s
        ((hasDerivAt_id s).const_mul a)).const_mul a
      have hlap := InnerProductSpace.laplacian_smul a (f := fun y ↦ u (a * s) y i)
        ((hu_cd (a * s) hs_δ i).contDiffAt (isOpen_ball.mem_nhds hx))
      have hFi : quadraticCoupledReaction x (v s x) i =
          a ^ 2 * quadraticCoupledReaction x (u (a * s) x) i := by
        fin_cases i
        · change (a * u (a * s) x 0) * (a * u (a * s) x 1) =
            a ^ 2 * (u (a * s) x 0 * u (a * s) x 1); ring
        · change (a * u (a * s) x 0) * (a * u (a * s) x 1) =
            a ^ 2 * (u (a * s) x 0 * u (a * s) x 1); ring
      refine h1.congr_deriv ?_
      rw [show (fun y ↦ a * u (a * s) y i) = a • (fun y ↦ u (a * s) y i) from rfl, hlap, hFi]
      simp only [smul_eq_mul, mul_one]
      ring
    · have hs_δ : a * s ∈ Ioo 0 δ := ⟨mul_pos ha hs.1, by dsimp only [a]; nlinarith [hs.2]⟩
      obtain ⟨ε₀, hε₀, _, B, hB⟩ := hu_loc (a * s) hs_δ
      let ε : ℝ := min (ε₀ / a) (min s (2 - s) / 2)
      have hε : 0 < ε := lt_min (div_pos hε₀ ha) (half_pos (lt_min hs.1 (by linarith [hs.2])))
      have hsub : Icc (s - ε) (s + ε) ⊆ Ioo 0 2 := fun τ hτ ↦
        ⟨by linarith [hτ.1, min_le_right (ε₀ / a) (min s (2 - s) / 2), min_le_left s (2 - s),
            hs.1],
         by linarith [hτ.2, min_le_right (ε₀ / a) (min s (2 - s) / 2), min_le_right s (2 - s),
            hs.2]⟩
      refine ⟨ε, hε, hsub, (a ^ 2 + a) * max B 0, fun τ hτ x hx i ↦ ?_⟩
      have hτ_Ioo : τ ∈ Ioo 0 2 := hsub hτ
      have haτ_δ : a * τ ∈ Ioo 0 δ :=
        ⟨mul_pos ha hτ_Ioo.1, by dsimp only [a]; nlinarith [hτ_Ioo.2]⟩
      have ha_eps : a * ε ≤ ε₀ := (le_div_iff₀' ha).mp (min_le_left _ _)
      have haτ_mem : a * τ ∈ Icc (a * s - ε₀) (a * s + ε₀) :=
        ⟨by nlinarith [hτ.1, ha, ha_eps], by nlinarith [hτ.2, ha, ha_eps]⟩
      obtain ⟨hb1, hb2⟩ := hB (a * τ) haτ_mem x hx i
      have hd_u := hu_pde (a * τ) haτ_δ x hx i
      have hder_v : deriv (fun r ↦ v r x i) τ = a ^ 2 * deriv (fun r ↦ u r x i) (a * τ) := by
        have hv_d := ((hd_u.comp τ ((hasDerivAt_id τ).const_mul a)).const_mul a)
        have hv_eq : deriv (fun r ↦ v r x i) τ = _ := hv_d.deriv
        rw [hv_eq, hd_u.deriv]
        simp only [mul_one]
        ring
      have hlap_v : Laplacian.laplacian (fun y ↦ v τ y i) x =
          a * Laplacian.laplacian (fun y ↦ u (a * τ) y i) x := by
        have hsm := InnerProductSpace.laplacian_smul a (f := fun y ↦ u (a * τ) y i)
          ((hu_cd (a * τ) haτ_δ i).contDiffAt (isOpen_ball.mem_nhds hx))
        rw [show (fun y ↦ v τ y i) = a • (fun y ↦ u (a * τ) y i) from rfl, hsm, smul_eq_mul]
      rw [hder_v, hlap_v, abs_mul, abs_of_pos (sq_pos_of_pos ha), abs_mul, abs_of_pos ha]
      have hB_nn : 0 ≤ max B 0 := le_max_right B 0
      exact ⟨by nlinarith [hb1.trans (le_max_left B 0), ha],
        by nlinarith [hb2.trans (le_max_left B 0), ha]⟩
  exact @not_exists_classical_neumann_quadratic_beyond_one n hn c R hR
    (fun i ↦ a * d i) (fun i ↦ mul_pos ha (hd i)) 2 one_lt_two ⟨v, hv_sol⟩

/-- **Sharpness of local Lipschitz regularity in `z` (Peano / Fujita–Watanabe non-uniqueness)**:
for the continuous `1/2`-Hölder non-Lipschitz reaction `F(x, z) = ![2 √|z 0|]` (`m = 1`), both
`u₁(t, x) = ![0]` and `u₂(t, x) = ![t²]` are classical Neumann system solutions on `[0, T)`
(`T > 0`) starting from `u₀ = 0`, yet `u₁ (T / 2) c 0 ≠ u₂ (T / 2) c 0`. -/
theorem nonunique_neumann_solutions_of_nonlipschitz_reaction
    (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) {T : ℝ} (hT : 0 < T) :
    let F : EuclideanSpace ℝ (Fin n) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun _ z ↦ ![2 * Real.sqrt |z 0|]
    let u₁ : ℝ → EuclideanSpace ℝ (Fin n) → (Fin 1 → ℝ) := fun _ _ ↦ ![0]
    let u₂ : ℝ → EuclideanSpace ℝ (Fin n) → (Fin 1 → ℝ) := fun t _ ↦ ![t ^ 2]
    IsClassicalNeumannSystemSolutionOn (ball c R) (![1]) F (fun _ ↦ ![0]) T u₁ ∧
    IsClassicalNeumannSystemSolutionOn (ball c R) (![1]) F (fun _ ↦ ![0]) T u₂ ∧
    u₁ (T / 2) c 0 ≠ u₂ (T / 2) c 0 := by
  intro F u₁ u₂
  have h1 : IsClassicalNeumannSystemSolutionOn (ball c R) (![1]) F (fun _ ↦ ![0]) T u₁ := by
    rw [isClassicalNeumannSystemSolutionOn_iff]
    refine ⟨hT, fun i ↦ ?_, fun _ _ i ↦ by fin_cases i; rfl,
      fun _ _ i ↦ ⟨0, continuousOn_const, fun _ _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩,
      fun _ _ i ↦ ?_, fun t _ x _ i ↦ ?_, fun t ht ↦ ?_⟩
    · fin_cases i; exact continuousOn_const
    · fin_cases i; simp [u₁, gradient]
    · fin_cases i; exact contDiffOn_const
    · fin_cases i
      change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
        (![1] 0 * Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x +
          F x (![0]) 0) t
      simp only [F, Matrix.cons_val_zero, InnerProductSpace.laplacian_const, Pi.zero_apply,
        abs_zero, Real.sqrt_zero, mul_zero, add_zero]
      exact hasDerivAt_const t 0
    · let ε : ℝ := min t (T - t) / 2
      refine ⟨ε, half_pos (lt_min ht.1 (sub_pos.mpr ht.2)),
        fun s hs ↦ ⟨by dsimp only [ε] at hs; linarith [hs.1, min_le_left t (T - t), ht.1],
          by dsimp only [ε] at hs; linarith [hs.2, min_le_right t (T - t), ht.2]⟩,
        0, fun s _ _ _ i ↦ ?_⟩
      fin_cases i
      simp [u₁, InnerProductSpace.laplacian_const]
  have h2 : IsClassicalNeumannSystemSolutionOn (ball c R) (![1]) F (fun _ ↦ ![0]) T u₂ := by
    rw [isClassicalNeumannSystemSolutionOn_iff]
    refine ⟨hT, fun i ↦ ?_, fun _ _ i ↦ ?_,
      fun _ _ i ↦ ⟨0, continuousOn_const, fun _ _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩,
      fun _ _ i ↦ ?_, fun t ht x _ i ↦ ?_, fun t ht ↦ ?_⟩
    · fin_cases i; exact (continuous_fst.pow 2).continuousOn
    · fin_cases i; simp [u₂]
    · fin_cases i; simp [u₂, gradient]
    · fin_cases i; exact contDiffOn_const
    · fin_cases i
      change HasDerivAt (fun s : ℝ ↦ s ^ 2)
        (![1] 0 * Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ t ^ 2) x +
          ![2 * Real.sqrt |t ^ 2|] 0) t
      rw [Matrix.cons_val_zero, Matrix.cons_val_zero, InnerProductSpace.laplacian_const,
        Pi.zero_apply, mul_zero, zero_add, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1.le]
      exact ((hasDerivAt_id t).pow 2).congr_deriv
        (by simp only [Nat.add_one_sub_one, pow_one, mul_one, id_eq]; ring)
    · let ε : ℝ := min t (T - t) / 2
      have hsub : Icc (t - ε) (t + ε) ⊆ Ioo 0 T := fun s hs ↦
        ⟨by dsimp only [ε] at hs; linarith [hs.1, min_le_left t (T - t), ht.1],
         by dsimp only [ε] at hs; linarith [hs.2, min_le_right t (T - t), ht.2]⟩
      refine ⟨ε, half_pos (lt_min ht.1 (sub_pos.mpr ht.2)), hsub, 2 * T, fun s hs x _ i ↦ ?_⟩
      fin_cases i
      have hs_Ioo := hsub hs
      have hd_s : deriv (fun τ : ℝ ↦ τ ^ 2) s = 2 * s :=
        (((hasDerivAt_id s).pow 2).congr_deriv
          (by simp only [Nat.add_one_sub_one, pow_one, mul_one, id_eq]; ring)).deriv
      change |deriv (fun τ : ℝ ↦ τ ^ 2) s| ≤ 2 * T ∧
        |Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ s ^ 2) x| ≤ 2 * T
      rw [hd_s, InnerProductSpace.laplacian_const, Pi.zero_apply, abs_zero,
        abs_of_pos (mul_pos two_pos hs_Ioo.1)]
      exact ⟨by linarith [hs_Ioo.2], by linarith [hT]⟩
  refine ⟨h1, h2, ?_⟩
  simp only [u₁, u₂, Matrix.cons_val_zero]
  exact (sq_pos_of_pos (half_pos hT)).ne

/-- **Sharpness of `IsQuasiPositiveReactionOn`** in `classical_neumann_system_solution_nonneg`:
for the admissible non-quasi-positive reaction `F(x, z) = ![-1]`, the unique classical Neumann
solution from `u₀ = 0 ≥ 0` on `ball c R` satisfies `u(t, x) = ![-t] < 0` for all `t ∈ (0, T)`. -/
theorem negativity_of_non_quasiPositive_reaction
    (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) {T : ℝ} (hT : 0 < T) :
    let F : EuclideanSpace ℝ (Fin n) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ ![-1]
    let u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin 1 → ℝ) := fun t _ ↦ ![-t]
    IsAdmissibleParabolicReactionOn (ball c R) F ∧
    IsClassicalNeumannSystemSolutionOn (ball c R) (![1]) F (fun _ ↦ ![0]) T u ∧
    u (T / 2) c 0 < 0 := by
  intro F u
  refine ⟨(isAdmissibleParabolicReactionOn_iff _ _).mpr
    ⟨1, one_pos, fun _ _ ↦ ⟨0, 0, fun _ _ _ _ _ _ ↦ by simp [F],
      fun _ _ _ _ _ _ ↦ by simp [F]⟩⟩, ?_, by simp [u, half_pos hT]⟩
  rw [isClassicalNeumannSystemSolutionOn_iff]
  refine ⟨hT, fun i ↦ ?_, fun _ _ i ↦ ?_,
    fun _ _ i ↦ ⟨0, continuousOn_const, fun _ _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩,
    fun _ _ i ↦ ?_, fun t _ x _ i ↦ ?_, fun t ht ↦ ?_⟩
  · fin_cases i; exact continuous_fst.neg.continuousOn
  · fin_cases i; simp [u]
  · fin_cases i; simp [u, gradient]
  · fin_cases i; exact contDiffOn_const
  · fin_cases i
    change HasDerivAt (fun s : ℝ ↦ -s)
      (![1] 0 * Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ -t) x + ![-1] 0) t
    rw [Matrix.cons_val_zero, Matrix.cons_val_zero, InnerProductSpace.laplacian_const,
      Pi.zero_apply, mul_zero, zero_add]
    exact (hasDerivAt_id t).neg
  · let ε : ℝ := min t (T - t) / 2
    refine ⟨ε, half_pos (lt_min ht.1 (sub_pos.mpr ht.2)),
      fun s hs ↦ ⟨by dsimp only [ε] at hs; linarith [hs.1, min_le_left t (T - t), ht.1],
        by dsimp only [ε] at hs; linarith [hs.2, min_le_right t (T - t), ht.2]⟩,
      1, fun s _ _ _ i ↦ ?_⟩
    fin_cases i
    have hd_s : deriv (fun τ : ℝ ↦ -τ) s = -1 := (hasDerivAt_id s).neg.deriv
    simp [u, hd_s, InnerProductSpace.laplacian_const]

/-- **Sharpness of `IsConnected U`** in `pos_on_of_parabolic_subsolution_connected`: on the
disconnected open set `U = ball (-2 • e₀) 1 ∪ ball (2 • e₀) 1 ⊆ ℝ¹`, the locally constant caloric
function `w(t, x) = 1` on `ball (-2 • e₀) 1` and `0` elsewhere satisfies all hypotheses of
`pos_on_of_parabolic_subsolution_connected` except connectedness of `U`, has `w(0, -2 • e₀) = 1`,
yet vanishes at `2 • e₀ ∈ U` for all `t > 0`. -/
theorem not_pos_everywhere_of_disconnected_open_set {T : ℝ} (hT : 0 < T) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let B₁ : Set (EuclideanSpace ℝ (Fin 1)) := ball ((-2 : ℝ) • e₀) 1
    let B₂ : Set (EuclideanSpace ℝ (Fin 1)) := ball ((2 : ℝ) • e₀) 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := B₁ ∪ B₂
    let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ B₁.indicator (fun _ ↦ (1 : ℝ)) x
    IsOpen U ∧ ¬ IsConnected U ∧
    ContinuousOn (Function.uncurry w) (Ico 0 T ×ˢ U) ∧
    (∀ t ∈ Ico 0 T, ∀ x ∈ U, 0 ≤ w t x) ∧
    (∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (w t) U) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ U,
      DifferentiableAt ℝ (fun s ↦ w s x) t ∧
      1 * Laplacian.laplacian (w t) x - 0 * w t x ≤ deriv (fun s ↦ w s x) t) ∧
    ((-2 : ℝ) • e₀ ∈ U ∧ 0 < w 0 ((-2 : ℝ) • e₀)) ∧
    (T / 2 ∈ Ioo 0 T ∧ (2 : ℝ) • e₀ ∈ U ∧ w (T / 2) ((2 : ℝ) • e₀) = 0) := by
  intro e₀ B₁ B₂ U w
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_ball] at hx₁ hx₂
    have h4 : dist ((-2 : ℝ) • e₀) ((2 : ℝ) • e₀) = 4 := by
      rw [dist_eq_norm, show (-2 : ℝ) • e₀ - (2 : ℝ) • e₀ = (-4 : ℝ) • e₀ by module,
        norm_smul, he₀_norm]
      norm_num
    linarith [dist_triangle ((-2 : ℝ) • e₀) x ((2 : ℝ) • e₀), dist_comm ((-2 : ℝ) • e₀) x]
  have hw_B₁ : ∀ x ∈ B₁, w 0 x = 1 := fun x hx ↦ Set.indicator_of_mem hx _
  have hw_B₂ : ∀ x ∈ B₂, w 0 x = 0 := fun x hx ↦
    Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hx) _
  have hloc_const : ∀ x ∈ U, ∃ c_val : ℝ,
      (w 0) =ᶠ[𝓝 x] fun _ : EuclideanSpace ℝ (Fin 1) ↦ c_val := fun x hx ↦ by
    rcases hx with hx₁ | hx₂
    · exact ⟨1, Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₁) fun y hy ↦ hw_B₁ y hy⟩
    · exact ⟨0, Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₂) fun y hy ↦ hw_B₂ y hy⟩
  refine ⟨isOpen_ball.union isOpen_ball, fun hconn ↦ ?_, ?_, fun _ _ x _ ↦ ?_,
    fun _ _ x hx ↦ ?_, fun t _ x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨z, _, hz₁, hz₂⟩ := hconn.isPreconnected B₁ B₂ isOpen_ball isOpen_ball le_rfl
      ⟨(-2 : ℝ) • e₀, Or.inl (mem_ball_self one_pos), mem_ball_self one_pos⟩
      ⟨(2 : ℝ) • e₀, Or.inr (mem_ball_self one_pos), mem_ball_self one_pos⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂
  · intro ⟨t, x⟩ ⟨_, hxU⟩
    obtain ⟨c_val, hev⟩ := hloc_const x hxU
    have hev_prod : Function.uncurry w =ᶠ[𝓝 (t, x)]
        fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ c_val :=
      (continuous_snd.tendsto (t, x)).eventually hev
    exact ((continuousAt_const (y := c_val)).congr hev_prod.symm).continuousWithinAt
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · obtain ⟨c_val, hev⟩ := hloc_const x hx
    exact ((contDiffAt_const (c := c_val)).congr_of_eventuallyEq hev).contDiffWithinAt
  · obtain ⟨c_val, hev⟩ := hloc_const x hx
    have hlap : Laplacian.laplacian (w t) x = 0 := by
      have h1 : Laplacian.laplacian (w 0) x =
          Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c_val) x :=
        (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds
      simpa [w, InnerProductSpace.laplacian_const] using h1
    refine ⟨differentiableAt_const (w 0 x), ?_⟩
    rw [hlap, show (fun s : ℝ ↦ w s x) = fun _ : ℝ ↦ w 0 x from rfl, deriv_const t (w 0 x)]
    linarith
  · exact ⟨Or.inl (mem_ball_self one_pos), by rw [hw_B₁ _ (mem_ball_self one_pos)]; exact one_pos⟩
  · exact ⟨⟨half_pos hT, half_lt_self hT⟩, Or.inr (mem_ball_self one_pos),
      hw_B₂ _ (mem_ball_self one_pos)⟩

end SharpnessCounterexamples

end PaperLib.PDE

end
