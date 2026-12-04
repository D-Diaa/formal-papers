module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.DiscreteMaximumPrinciple
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Optimization.Control.Riccati.ContinuousSolution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Continuous-Time CARE LQR Optimality, Hamiltonian Spectrum, and Discrete Pontryagin Equations

This module develops three interconnected pillars of linear-quadratic and Pontryagin optimal
control under standard Lean axioms:

1. **Continuous-time infinite-horizon LQR optimality and Hurwitz stabilization**:
   - Optimal closed-loop state trajectory `careOptimalTrajectory` and feedback control
     `careOptimalControl`, with exponential decay, asymptotic stabilization to `0`, and exact
     finite-horizon completion of squares `care_completionOfSquares_finiteHorizon`.
   - Infinite-horizon LQR global optimality and uniqueness of optimal feedback
     `care_completionOfSquares_optimality`: for any stabilizing CARE solution `P` with `R.PosDef`,
     the infinite-horizon quadratic cost of `(x*, u*)` is integrable on `[0, ∞)` and equals
     `x₀ ⬝ᵥ (P *ᵥ x₀)`, which is a global lower bound over all stabilizing admissible pairs
     `(x, u)` with equality iff `u t = -(Matrix.careGain B R P *ᵥ x t)` for all `t ≥ 0`.
2. **Symplectic Hamiltonian matrix `H` and spectrum symmetry**:
   - The `2n × 2n` LQR Hamiltonian matrix `careHamiltonianMatrix A B R Q` with symplectic
     symmetry `(Matrix.J n ℝ * H).IsSymm`, `Hᵀ * J + J * H = 0`, `J⁻¹ * H * J = -Hᵀ`, invariant
     Lagrangian graph of any CARE solution `P`, and block-triangular characteristic polynomial
     factorization `careHamiltonianMatrix_charpoly_eq_mul`.
   - Characteristic polynomial evenness `careHamiltonianMatrix_charpoly_eval_neg` and full
     symplectic spectrum symmetry `λ ∈ σ(H) ↔ -λ ∈ σ(H) ↔ star λ ∈ σ(H) ↔ -star λ ∈ σ(H)`.
   - Absence of purely imaginary eigenvalues `careHamiltonianMatrix_no_imag_spectrum` under
     stabilizability and detectability (both for `Q = Cᵀ * C` and for general `Q.PosSemidef`
     with `Matrix.IsContinuousDetectable A (CFC.sqrt Q)`).
3. **Discrete-time Pontryagin costate optimality equations**:
   - Necessary conditions `discretePontryagin_costate_necessary` (unconstrained) and
     `discretePontryagin_costate_necessary_constrained` (convex control constraints).
   - Global sufficiency `discretePontryagin_costate_sufficient_linear_convex` and exact
     necessary-and-sufficient characterizations `discretePontryagin_costate_necessary_sufficient`
     and `discretePontryagin_costate_necessary_sufficient_unconstrained` for affine dynamics with
     differentiable jointly convex stage costs and convex terminal cost.
4. **Non-degenerate positive and negative witnesses**:
   - Concrete `2 × 2` continuous CARE optimal LQR and Hamiltonian spectrum witness (`P = (1+√2) I₂`,
     Hamiltonian spectrum `{±√2}`).
   - Concrete `2 × 2` harmonic-oscillator negative witness with purely imaginary Hamiltonian
     eigenvalue `i` when stabilizability and detectability fail.
   - Concrete `2`-step linear-quadratic discrete Pontryagin witness and `1`-step non-convex
     stationary non-minimizer witness.
-/

namespace Optimization.OptimalControl.LQR

open Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.L2Operator MatrixOrder

public section

/-! ### 1. Continuous-Time Infinite-Horizon LQR Optimality & Hurwitz Stabilization -/

section ContinuousLQR

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The optimal closed-loop state trajectory `t ↦ exp(t • (A - B R⁻¹ Bᵀ P)) *ᵥ x₀` associated
with a CARE solution `P` and initial state `x₀`. -/
noncomputable def careOptimalTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) : n → ℝ :=
  NormedSpace.exp (t • Matrix.careClosedLoop A B R P) *ᵥ x₀

/-- Definitional expansion of `careOptimalTrajectory`. -/
theorem careOptimalTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) :
    careOptimalTrajectory A B R P x₀ =
      fun t ↦ NormedSpace.exp (t • Matrix.careClosedLoop A B R P) *ᵥ x₀ := by rfl

/-- Pointwise evaluation of `careOptimalTrajectory`. -/
@[simp]
theorem careOptimalTrajectory_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    careOptimalTrajectory A B R P x₀ t =
      NormedSpace.exp (t • Matrix.careClosedLoop A B R P) *ᵥ x₀ := by rfl

/-- At `t = 0`, `careOptimalTrajectory` starts at the initial state `x₀`. -/
@[grind =]
theorem careOptimalTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) :
    careOptimalTrajectory A B R P x₀ 0 = x₀ := by
  simp [careOptimalTrajectory_apply]

/-- The optimal LQR state-feedback control `t ↦ -(careGain B R P *ᵥ x*(t))`. -/
noncomputable def careOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) : m → ℝ :=
  -(Matrix.careGain B R P *ᵥ careOptimalTrajectory A B R P x₀ t)

/-- Definitional expansion of `careOptimalControl`. -/
theorem careOptimalControl_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) :
    careOptimalControl A B R P x₀ =
      fun t ↦ -(Matrix.careGain B R P *ᵥ careOptimalTrajectory A B R P x₀ t) := by rfl

/-- Pointwise evaluation of `careOptimalControl`. -/
@[simp]
theorem careOptimalControl_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    careOptimalControl A B R P x₀ t =
      -(Matrix.careGain B R P *ᵥ careOptimalTrajectory A B R P x₀ t) := by rfl

/-- At `t = 0`, `careOptimalControl` equals `-(careGain B R P *ᵥ x₀)`. -/
@[grind =]
theorem careOptimalControl_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) :
    careOptimalControl A B R P x₀ 0 = -(Matrix.careGain B R P *ᵥ x₀) := by
  simp [careOptimalControl_apply]

private theorem hasDerivAt_exp_smul_mulVec (M : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ x₀)
      (M *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) t := by
  have hd_mat : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
      (M * NormedSpace.exp (t • M)) t := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact hasDerivAt_exp_smul_const' M t
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X *ᵥ x₀
        map_add' := fun X Y ↦ add_mulVec X Y x₀
        map_smul' := fun c X ↦ smul_mulVec c X x₀ }
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t hd_mat
  simpa [L, Function.comp_def, Matrix.mulVec_mulVec] using hcomp

/-- The optimal closed-loop trajectory satisfies the linear state ODE
`x*'(t) = A x*(t) + B u*(t)` for every `t : ℝ`. -/
theorem hasDerivAt_careOptimalTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (careOptimalTrajectory A B R P x₀)
      (A *ᵥ careOptimalTrajectory A B R P x₀ t + B *ᵥ careOptimalControl A B R P x₀ t) t := by
  have h := hasDerivAt_exp_smul_mulVec (Matrix.careClosedLoop A B R P) x₀ t
  refine h.congr_deriv ?_
  rw [careOptimalTrajectory_apply, careOptimalControl_apply, careOptimalTrajectory_apply,
    Matrix.careClosedLoop_def, Matrix.sub_mulVec, Matrix.mulVec_neg, sub_eq_add_neg,
    ← Matrix.mulVec_mulVec]

/-- The optimal closed-loop trajectory is continuous on `ℝ`. -/
theorem continuous_careOptimalTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) :
    Continuous (careOptimalTrajectory A B R P x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_careOptimalTrajectory A B R P x₀ t).continuousAt

/-- The optimal LQR feedback control is continuous on `ℝ`. -/
theorem continuous_careOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x₀ : n → ℝ) :
    Continuous (careOptimalControl A B R P x₀) := by
  let L : (n → ℝ) →L[ℝ] (m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ -(Matrix.careGain B R P *ᵥ v)
        map_add' := fun v w ↦ by rw [Matrix.mulVec_add, neg_add_rev, add_comm]
        map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul] }
  exact L.continuous.comp (continuous_careOptimalTrajectory A B R P x₀)

/-- Exponential Hurwitz decay bound for `careOptimalTrajectory`. -/
theorem exists_exp_decay_careOptimalTrajectory {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hstab : (Matrix.careClosedLoop A B R P).IsHurwitzStable) (x₀ : n → ℝ) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ‖careOptimalTrajectory A B R P x₀ t‖ ≤ K * Real.exp (-α * t) * ‖x₀‖ := by
  obtain ⟨K, α, hK, hα, hbound⟩ := hstab.exists_exp_decay
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  have h := hbound t ht (careOptimalTrajectory A B R P x₀)
    (fun s ↦ hasDerivAt_exp_smul_mulVec (Matrix.careClosedLoop A B R P) x₀ s)
  simpa only [careOptimalTrajectory_zero] using h

/-- Hurwitz asymptotic stabilization: `careOptimalTrajectory A B R P x₀ t → 0` as `t → ∞`. -/
theorem tendsto_careOptimalTrajectory_atTop_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hstab : (Matrix.careClosedLoop A B R P).IsHurwitzStable) (x₀ : n → ℝ) :
    Tendsto (careOptimalTrajectory A B R P x₀) atTop (𝓝 0) :=
  hstab.tendsto_atTop_zero fun s ↦ hasDerivAt_exp_smul_mulVec (Matrix.careClosedLoop A B R P) x₀ s

private theorem continuous_quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ (M *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

private theorem tendsto_quadForm_atTop_zero {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {x : ℝ → ι → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun t ↦ x t ⬝ᵥ (M *ᵥ x t)) atTop (𝓝 0) := by
  have h0 : (0 : ι → ℝ) ⬝ᵥ (M *ᵥ (0 : ι → ℝ)) = 0 := by simp
  have h := ((continuous_quadForm M).tendsto 0).comp hx
  simpa only [Function.comp_def, h0] using h

omit [DecidableEq n] in
/-- **Finite-horizon `[0, T]` LQR completion-of-squares identity** along any CARE solution `P`
and any trajectory `(x, u)` with continuous control `u`. -/
theorem care_completionOfSquares_finiteHorizon {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P : Matrix n n ℝ}
    (hcare : Matrix.IsContinuousARE A B R Q P) (hR : R.PosDef)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hu : Continuous u) :
    (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T) +
        ∫ t in (0 : ℝ)..T,
          (u t + Matrix.careGain B R P *ᵥ x t) ⬝ᵥ
            (R *ᵥ (u t + Matrix.careGain B R P *ᵥ x t)) := by
  have hx_cont : ContinuousOn x (Set.uIcc (0 : ℝ) T) :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hstage_cont : ContinuousOn (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))
      (Set.uIcc (0 : ℝ) T) :=
    ((continuous_quadForm Q).comp_continuousOn hx_cont).add
      ((continuous_quadForm R).comp_continuousOn hu.continuousOn)
  let Kmap : (n → ℝ) →L[ℝ] (m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ Matrix.careGain B R P *ᵥ v
        map_add' := fun v w ↦ Matrix.mulVec_add _ v w
        map_smul' := fun c v ↦ Matrix.mulVec_smul _ c v }
  have hres_cont : ContinuousOn
      (fun t ↦ (u t + Matrix.careGain B R P *ᵥ x t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.careGain B R P *ᵥ x t))) (Set.uIcc (0 : ℝ) T) :=
    (continuous_quadForm R).comp_continuousOn
      (hu.continuousOn.add (Kmap.continuous.comp_continuousOn hx_cont))
  exact Matrix.integral_stageCost_eq_of_isContinuousARE hcare hR hx
    hstage_cont.intervalIntegrable hres_cont.intervalIntegrable

private theorem norm_dotProduct_mulVec_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ι → ℝ, ‖v ⬝ᵥ (M *ᵥ v)‖ ≤ C * ‖v‖ ^ 2 := by
  refine ⟨∑ i : ι, ∑ j : ι, |M i j|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun v ↦ ?_⟩
  rw [Real.norm_eq_abs]
  have h1 : v ⬝ᵥ (M *ᵥ v) = ∑ i : ι, ∑ j : ι, M i j * (v i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  calc |∑ i : ι, ∑ j : ι, M i j * (v i * v j)|
      ≤ ∑ i : ι, ∑ j : ι, |M i j * (v i * v j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : ι, ∑ j : ι, |M i j| * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, sq]
        have hi : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
        have hj : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = (∑ i : ι, ∑ j : ι, |M i j|) * ‖v‖ ^ 2 := by simp only [← Finset.sum_mul]

/-- The optimal closed-loop quadratic stage cost is integrable on `[0, ∞)` whenever the
closed-loop matrix is Hurwitz stable. -/
theorem integrableOn_stageCost_careOptimal {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P : Matrix n n ℝ}
    (hstab : (Matrix.careClosedLoop A B R P).IsHurwitzStable) (x₀ : n → ℝ) :
    IntegrableOn
      (fun t ↦ careOptimalTrajectory A B R P x₀ t ⬝ᵥ (Q *ᵥ careOptimalTrajectory A B R P x₀ t) +
        careOptimalControl A B R P x₀ t ⬝ᵥ (R *ᵥ careOptimalControl A B R P x₀ t))
      (Set.Ici (0 : ℝ)) := by
  let xStar := careOptimalTrajectory A B R P x₀
  let K := Matrix.careGain B R P
  let M : Matrix n n ℝ := Q + Kᵀ * R * K
  have hrew : ∀ t : ℝ, xStar t ⬝ᵥ (Q *ᵥ xStar t) +
      careOptimalControl A B R P x₀ t ⬝ᵥ (R *ᵥ careOptimalControl A B R P x₀ t) =
      xStar t ⬝ᵥ (M *ᵥ xStar t) := fun t ↦ by
    simp only [M, careOptimalControl_apply, Matrix.mulVec_neg, neg_dotProduct,
      dotProduct_neg, neg_neg, Matrix.add_mulVec, dotProduct_add]
    congr 1
    calc (K *ᵥ xStar t) ⬝ᵥ (R *ᵥ (K *ᵥ xStar t))
        = (xStar t ᵥ* Kᵀ) ⬝ᵥ ((R * K) *ᵥ xStar t) := by
            rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = xStar t ⬝ᵥ (Kᵀ *ᵥ ((R * K) *ᵥ xStar t)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = xStar t ⬝ᵥ ((Kᵀ * R * K) *ᵥ xStar t) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  change IntegrableOn (fun t ↦ xStar t ⬝ᵥ (Q *ᵥ xStar t) +
    careOptimalControl A B R P x₀ t ⬝ᵥ (R *ᵥ careOptimalControl A B R P x₀ t)) (Set.Ici (0 : ℝ))
  simp_rw [hrew]
  obtain ⟨C₁, α, _, hα, hdecay⟩ := exists_exp_decay_careOptimalTrajectory hstab x₀
  obtain ⟨C₂, _, hquad⟩ := norm_dotProduct_mulVec_le M
  have hint_exp : IntegrableOn (fun t : ℝ ↦ (C₂ * (C₁ * ‖x₀‖) ^ 2) * Real.exp (-(2 * α) * t))
      (Set.Ici (0 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by linarith : -(2 * α) < 0) 0).const_mul _
  have hcont : Continuous (fun t ↦ xStar t ⬝ᵥ (M *ᵥ xStar t)) :=
    (continuous_quadForm M).comp (continuous_careOptimalTrajectory A B R P x₀)
  refine hint_exp.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hx := hdecay t ht
  calc ‖xStar t ⬝ᵥ (M *ᵥ xStar t)‖
      ≤ C₂ * ‖xStar t‖ ^ 2 := hquad (xStar t)
    _ ≤ C₂ * (C₁ * Real.exp (-α * t) * ‖x₀‖) ^ 2 := by gcongr
    _ = (C₂ * (C₁ * ‖x₀‖) ^ 2) * Real.exp (-(2 * α) * t) := by
        have hexp : Real.exp (-α * t) ^ 2 = Real.exp (-(2 * α) * t) := by
          rw [sq, ← Real.exp_add]; ring_nf
        calc C₂ * (C₁ * Real.exp (-α * t) * ‖x₀‖) ^ 2
            = C₂ * (C₁ * ‖x₀‖) ^ 2 * Real.exp (-α * t) ^ 2 := by ring
          _ = (C₂ * (C₁ * ‖x₀‖) ^ 2) * Real.exp (-(2 * α) * t) := by rw [hexp]

/-- **Exact infinite-horizon cost of the CARE optimal trajectory**:
`∫_{t ≥ 0} (x*(t)ᵀ Q x*(t) + u*(t)ᵀ R u*(t)) dt = x₀ᵀ P x₀`. -/
theorem integral_stageCost_careOptimal {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P : Matrix n n ℝ}
    (hstab : Matrix.IsStabilizingCARE A B R Q P) (hR : R.PosDef) (x₀ : n → ℝ) :
    (∫ t in Set.Ici (0 : ℝ),
        (careOptimalTrajectory A B R P x₀ t ⬝ᵥ (Q *ᵥ careOptimalTrajectory A B R P x₀ t) +
          careOptimalControl A B R P x₀ t ⬝ᵥ (R *ᵥ careOptimalControl A B R P x₀ t))) =
      x₀ ⬝ᵥ (P *ᵥ x₀) := by
  let xStar := careOptimalTrajectory A B R P x₀
  let f : ℝ → ℝ := fun t ↦ xStar t ⬝ᵥ (Q *ᵥ xStar t) +
    careOptimalControl A B R P x₀ t ⬝ᵥ (R *ᵥ careOptimalControl A B R P x₀ t)
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp (integrableOn_stageCost_careOptimal hstab.2 x₀)
  have htend_int : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have heq_T : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, f t = x₀ ⬝ᵥ (P *ᵥ x₀) - xStar T ⬝ᵥ (P *ᵥ xStar T) := by
    intro T
    have hfin := care_completionOfSquares_finiteHorizon hstab.1 hR (T := T)
      (fun t _ ↦ hasDerivAt_careOptimalTrajectory A B R P x₀ t)
      (continuous_careOptimalControl A B R P x₀)
    have hres0 : (∫ t in (0 : ℝ)..T,
        (careOptimalControl A B R P x₀ t + Matrix.careGain B R P *ᵥ xStar t) ⬝ᵥ
          (R *ᵥ (careOptimalControl A B R P x₀ t + Matrix.careGain B R P *ᵥ xStar t))) = 0 := by
      simp [careOptimalControl_apply, xStar]
    rw [show (∫ t in (0 : ℝ)..T, f t) = _ from hfin, careOptimalTrajectory_zero, hres0, add_zero]
  have htend_rhs : Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - xStar T ⬝ᵥ (P *ᵥ xStar T)) atTop
      (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_quadForm_atTop_zero P (tendsto_careOptimalTrajectory_atTop_zero hstab.2 x₀))
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact tendsto_nhds_unique htend_int (by simpa only [heq_T] using htend_rhs)

private theorem eq_zero_of_continuousOn_nonneg_integral_zero {r : ℝ → ℝ} {t T₀ : ℝ}
    (ht : 0 ≤ t) (htT : t < T₀) (hr_cont : ContinuousOn r (Set.Icc 0 T₀))
    (hr_nonneg : ∀ s ∈ Set.Icc 0 T₀, 0 ≤ r s) (hint : ∫ s in (0 : ℝ)..T₀, r s = 0) :
    r t = 0 := by
  by_contra hne
  have hpos : 0 < r t := lt_of_le_of_ne (hr_nonneg t ⟨ht, htT.le⟩) (Ne.symm hne)
  have hmem : {s | 0 < r s} ∈ 𝓝[Set.Icc 0 T₀] t :=
    (hr_cont t ⟨ht, htT.le⟩).preimage_mem_nhdsWithin (Ioi_mem_nhds hpos)
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨δ, hδ, hδ_sub⟩ := hmem
  let b := min T₀ (t + δ / 2)
  have htb : t < b := lt_min htT (by linarith)
  have hIoc_sub : Set.Ioc t b ⊆ Set.Ioc 0 T₀ := fun s hs ↦
    ⟨lt_of_le_of_lt ht hs.1, hs.2.trans (min_le_left _ _)⟩
  have hpos_on : ∀ s ∈ Set.Ioc t b, 0 < r s := fun s hs ↦ by
    have hball : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      have : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
      linarith
    exact hδ_sub ⟨hball, (hIoc_sub hs).1.le, (hIoc_sub hs).2⟩
  have hint_Ioc : IntegrableOn r (Set.Ioc 0 T₀) :=
    (hr_cont.mono (by rw [Set.uIcc_of_le (ht.trans htT.le)])).intervalIntegrable.1
  rw [intervalIntegral.integral_of_le (ht.trans htT.le)] at hint
  have hae : r =ᵐ[volume.restrict (Set.Ioc 0 T₀)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hr_nonneg s ⟨hs.1.le, hs.2⟩)
      hint_Ioc).mp hint
  have hae_sub : ∀ᵐ s ∂(volume.restrict (Set.Ioc t b)), r s = 0 :=
    ae_restrict_of_ae_restrict_of_subset hIoc_sub hae
  have hne_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc t b)), r s ≠ 0 :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ (hpos_on s hs).ne'
  have hzero_vol : volume (Set.Ioc t b) = 0 := by
    have hfalse : ∀ᵐ s ∂(volume.restrict (Set.Ioc t b)), False := by
      filter_upwards [hae_sub, hne_ae] with s h1 h2; exact h2 h1
    rw [MeasureTheory.ae_iff] at hfalse
    simpa [Measure.restrict_apply_univ] using hfalse
  rw [Real.volume_Ioc] at hzero_vol
  exact absurd (ENNReal.ofReal_eq_zero.mp hzero_vol) (not_le.mpr (sub_pos.mpr htb))

/-- **Continuous-time infinite-horizon LQR completion-of-squares optimality and uniqueness**:
for any stabilizing CARE solution `P` with `R.PosDef` and initial state `x₀`:
1. The optimal trajectory `(x*, u*)` satisfies `x*'(t) = A x*(t) + B u*(t)`, `x*(0) = x₀`,
   `u*(t) = -(careGain B R P *ᵥ x*(t))`, exponential decay, and `x*(t) → 0`;
2. Its stage cost is integrable on `[0, ∞)` with exact integral `x₀ ⬝ᵥ (P *ᵥ x₀)`;
3. Every admissible stabilizing pair `(x, u)` with `x 0 = x₀`, continuous `u`, `x(t) → 0`, and
   integrable stage cost on `[0, ∞)` satisfies `x₀ ⬝ᵥ (P *ᵥ x₀) ≤ ∫_{t ≥ 0} (xᵀ Q x + uᵀ R u)`,
   with equality iff `∀ t ≥ 0, u t = -(careGain B R P *ᵥ x t)`. -/
theorem care_completionOfSquares_optimality {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P : Matrix n n ℝ}
    (hstab : Matrix.IsStabilizingCARE A B R Q P) (hR : R.PosDef) (x₀ : n → ℝ) :
    let xStar := careOptimalTrajectory A B R P x₀
    let uStar := careOptimalControl A B R P x₀
    (xStar 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt xStar (A *ᵥ xStar t + B *ᵥ uStar t) t) ∧
      (∀ t : ℝ, uStar t = -(Matrix.careGain B R P *ᵥ xStar t)) ∧
      (∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖xStar t‖ ≤ K * Real.exp (-α * t) * ‖x₀‖) ∧
      Tendsto xStar atTop (𝓝 0)) ∧
    (IntegrableOn (fun t ↦ xStar t ⬝ᵥ (Q *ᵥ xStar t) + uStar t ⬝ᵥ (R *ᵥ uStar t))
        (Set.Ici (0 : ℝ)) ∧
      (∫ t in Set.Ici (0 : ℝ), (xStar t ⬝ᵥ (Q *ᵥ xStar t) + uStar t ⬝ᵥ (R *ᵥ uStar t))) =
        x₀ ⬝ᵥ (P *ᵥ x₀)) ∧
    (∀ (x : ℝ → n → ℝ) (u : ℝ → m → ℝ),
      x 0 = x₀ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) →
      Continuous u →
      Tendsto x atTop (𝓝 0) →
      IntegrableOn (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici (0 : ℝ)) →
      x₀ ⬝ᵥ (P *ᵥ x₀) ≤
        (∫ t in Set.Ici (0 : ℝ), (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) ∧
      ((∫ t in Set.Ici (0 : ℝ), (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
          x₀ ⬝ᵥ (P *ᵥ x₀) ↔
        ∀ t : ℝ, 0 ≤ t → u t = -(Matrix.careGain B R P *ᵥ x t))) := by
  refine ⟨⟨careOptimalTrajectory_zero A B R P x₀,
    hasDerivAt_careOptimalTrajectory A B R P x₀,
    fun t ↦ rfl,
    exists_exp_decay_careOptimalTrajectory hstab.2 x₀,
    tendsto_careOptimalTrajectory_atTop_zero hstab.2 x₀⟩,
    ⟨integrableOn_stageCost_careOptimal hstab.2 x₀,
      integral_stageCost_careOptimal hstab hR x₀⟩, ?_⟩
  intro x u hx0 hderiv hu hlim hint_Ici
  let f : ℝ → ℝ := fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)
  let r : ℝ → ℝ := fun t ↦
    (u t + Matrix.careGain B R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + Matrix.careGain B R P *ᵥ x t))
  have hr_nonneg : ∀ t : ℝ, 0 ≤ r t := fun t ↦ hR.posSemidef.dotProduct_mulVec_nonneg _
  have hr_cont : ContinuousOn r (Set.Ici (0 : ℝ)) := by
    have hx_cont : ContinuousOn x (Set.Ici (0 : ℝ)) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    let Kmap : (n → ℝ) →L[ℝ] (m → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ Matrix.careGain B R P *ᵥ v
          map_add' := fun v w ↦ Matrix.mulVec_add _ v w
          map_smul' := fun c v ↦ Matrix.mulVec_smul _ c v }
    exact (continuous_quadForm R).comp_continuousOn
      (hu.continuousOn.add (Kmap.continuous.comp_continuousOn hx_cont))
  have hfin : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, f t) =
        x₀ ⬝ᵥ (P *ᵥ x₀) - x T ⬝ᵥ (P *ᵥ x T) + ∫ t in (0 : ℝ)..T, r t := fun T hT ↦ by
    have hx_uIcc : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t := by
      intro t ht; rw [Set.uIcc_of_le hT] at ht; exact hderiv t ht.1
    simpa only [f, r, hx0] using care_completionOfSquares_finiteHorizon hstab.1 hR hx_uIcc hu
  have htend_f : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop
      (𝓝 (∫ t in Set.Ici (0 : ℝ), f t)) := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hint_Ici) tendsto_id
  have htend_val : Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - x T ⬝ᵥ (P *ᵥ x T)) atTop
      (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_quadForm_atTop_zero P hlim)
  have hle : x₀ ⬝ᵥ (P *ᵥ x₀) ≤ ∫ t in Set.Ici (0 : ℝ), f t := by
    refine le_of_tendsto_of_tendsto htend_val htend_f ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have : 0 ≤ ∫ t in (0 : ℝ)..T, r t := intervalIntegral.integral_nonneg hT fun t _ ↦ hr_nonneg t
    linarith [hfin T hT]
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq t ht
    have htend_r : Tendsto (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T, r s) atTop (𝓝 0) := by
      have hsub := htend_f.sub htend_val
      rw [heq, sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; linarith [hfin T hT]
    let T₀ : ℝ := t + 1
    have hT₀_nonneg : 0 ≤ T₀ := by positivity
    have hr_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable r volume a b := fun a b ha hab ↦
      (hr_cont.mono (by rw [Set.uIcc_of_le hab]; exact fun s hs ↦ ha.trans hs.1)).intervalIntegrable
    have hzero_int : ∫ s in (0 : ℝ)..T₀, r s = 0 := by
      refine le_antisymm ?_ (intervalIntegral.integral_nonneg hT₀_nonneg fun s _ ↦ hr_nonneg s)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_r ?_
      filter_upwards [eventually_ge_atTop T₀] with T hT
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hr_int 0 T₀ le_rfl hT₀_nonneg) (hr_int T₀ T hT₀_nonneg hT)
      have htail : 0 ≤ ∫ s in T₀..T, r s :=
        intervalIntegral.integral_nonneg hT fun s _ ↦ hr_nonneg s
      linarith
    have hr_eq : r t = 0 := eq_zero_of_continuousOn_nonneg_integral_zero ht (by linarith)
      (hr_cont.mono fun s hs ↦ hs.1) (fun s _ ↦ hr_nonneg s) hzero_int
    have hvec0 : u t + Matrix.careGain B R P *ᵥ x t = 0 := by
      by_contra hv; exact (hR.dotProduct_mulVec_pos hv).ne' hr_eq
    exact eq_neg_of_add_eq_zero_left hvec0
  · intro hu_opt
    have htend_eq : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
      refine htend_val.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hr0 : ∫ t in (0 : ℝ)..T, r t = 0 := by
        rw [intervalIntegral.integral_of_le hT]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        simp [r, hu_opt t ht.1.le]
      linarith [hfin T hT]
    exact tendsto_nhds_unique htend_f htend_eq

end ContinuousLQR

/-! ### 2. `2n × 2n` LQR Hamiltonian Matrix `H` & Symplectic Spectrum Symmetry -/

section HamiltonianMatrixDef

variable {n m : Type*} [Fintype m] [DecidableEq m]

/-- The `2n × 2n` continuous-time LQR Hamiltonian matrix
`H = [[A, -B R⁻¹ Bᵀ], [-Q, -Aᵀ]]` on `n ⊕ n`. -/
noncomputable def careHamiltonianMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)

/-- Definitional expansion of `careHamiltonianMatrix`. -/
theorem careHamiltonianMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q : Matrix n n ℝ) :
    careHamiltonianMatrix A B R Q = Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ) := by rfl

/-- Top-left block of `careHamiltonianMatrix`. -/
@[simp]
theorem careHamiltonianMatrix_toBlocks₁₁ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q : Matrix n n ℝ) :
    (careHamiltonianMatrix A B R Q).toBlocks₁₁ = A := by
  simp [careHamiltonianMatrix_def]

/-- Top-right block of `careHamiltonianMatrix`. -/
@[simp]
theorem careHamiltonianMatrix_toBlocks₁₂ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q : Matrix n n ℝ) :
    (careHamiltonianMatrix A B R Q).toBlocks₁₂ = -(B * R⁻¹ * Bᵀ) := by
  simp [careHamiltonianMatrix_def]

/-- Bottom-left block of `careHamiltonianMatrix`. -/
@[simp]
theorem careHamiltonianMatrix_toBlocks₂₁ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q : Matrix n n ℝ) :
    (careHamiltonianMatrix A B R Q).toBlocks₂₁ = -Q := by
  simp [careHamiltonianMatrix_def]

/-- Bottom-right block of `careHamiltonianMatrix`. -/
@[simp]
theorem careHamiltonianMatrix_toBlocks₂₂ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q : Matrix n n ℝ) :
    (careHamiltonianMatrix A B R Q).toBlocks₂₂ = -Aᵀ := by
  simp [careHamiltonianMatrix_def]

/-- Entrywise evaluation of `careHamiltonianMatrix`. -/
@[simp]
theorem careHamiltonianMatrix_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q : Matrix n n ℝ) (i j : n ⊕ n) :
    careHamiltonianMatrix A B R Q i j =
      Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ) i j := by rfl

end HamiltonianMatrixDef

section HamiltonianMatrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Symplectic symmetry of `careHamiltonianMatrix`**: when `R` and `Q` are symmetric,
`J * H` is symmetric. -/
theorem isSymm_J_mul_careHamiltonianMatrix {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hQ : Q.IsSymm) :
    (Matrix.J n ℝ * careHamiltonianMatrix A B R Q).IsSymm := by
  rw [Matrix.IsSymm, careHamiltonianMatrix_def, Matrix.J,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]
  have hW : (B * R⁻¹ * Bᵀ)ᵀ = B * R⁻¹ * Bᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hR.inv.eq, Matrix.mul_assoc]
  simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_zero,
    zero_add, add_zero, neg_neg, Matrix.transpose_neg, Matrix.transpose_transpose, hQ.eq, hW]

/-- **Infinitesimal symplectic (Hamiltonian Lie algebra) identity**: `Hᵀ * J + J * H = 0`. -/
theorem transpose_careHamiltonianMatrix_mul_J_add {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hQ : Q.IsSymm) :
    (careHamiltonianMatrix A B R Q)ᵀ * Matrix.J n ℝ +
      Matrix.J n ℝ * careHamiltonianMatrix A B R Q = 0 := by
  have hsymm := (isSymm_J_mul_careHamiltonianMatrix (A := A) (B := B) hR hQ).eq
  rw [Matrix.transpose_mul, Matrix.J_transpose, Matrix.mul_neg] at hsymm
  rw [← hsymm, add_neg_cancel]

/-- **Symplectic similarity identity**: `J⁻¹ * H * J = -Hᵀ`. -/
theorem inv_J_mul_careHamiltonianMatrix_mul_J {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hQ : Q.IsSymm) :
    (Matrix.J n ℝ)⁻¹ * careHamiltonianMatrix A B R Q * Matrix.J n ℝ =
      -(careHamiltonianMatrix A B R Q)ᵀ := by
  have hsymm := (isSymm_J_mul_careHamiltonianMatrix (A := A) (B := B) hR hQ).eq
  rw [Matrix.transpose_mul, Matrix.J_transpose, Matrix.mul_neg] at hsymm
  calc (Matrix.J n ℝ)⁻¹ * careHamiltonianMatrix A B R Q * Matrix.J n ℝ
      = -(Matrix.J n ℝ * careHamiltonianMatrix A B R Q) * Matrix.J n ℝ := by
          rw [Matrix.J_inv, Matrix.neg_mul]
    _ = (careHamiltonianMatrix A B R Q)ᵀ * (Matrix.J n ℝ * Matrix.J n ℝ) := by
          rw [← hsymm, neg_neg, Matrix.mul_assoc]
    _ = -(careHamiltonianMatrix A B R Q)ᵀ := by
          rw [Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one]

omit [DecidableEq n] in
/-- **Graph invariance of a CARE solution**: the graph `{(v, P v)}` of any CARE solution `P`
is `H`-invariant, with restriction given by the closed-loop matrix `A_cl = A - B R⁻¹ Bᵀ P`. -/
theorem careHamiltonianMatrix_invariantGraph {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hcare : Matrix.IsContinuousARE A B R Q P) (v : n → ℝ) :
    careHamiltonianMatrix A B R Q *ᵥ Sum.elim v (P *ᵥ v) =
      Sum.elim (Matrix.careClosedLoop A B R P *ᵥ v)
        (P *ᵥ (Matrix.careClosedLoop A B R P *ᵥ v)) := by
  rw [careHamiltonianMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.careClosedLoop_def, Matrix.careGain_def, Matrix.sub_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec, sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  · have hres : Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0 := by
      simpa only [Matrix.careResidual_def] using hcare.2
    have hmat : -Q + (-Aᵀ) * P = P * Matrix.careClosedLoop A B R P := by
      rw [Matrix.careClosedLoop_def, Matrix.careGain_def, Matrix.mul_sub, Matrix.neg_mul]
      have h2 : P * (B * (R⁻¹ * Bᵀ * P)) = P * B * R⁻¹ * Bᵀ * P := by simp only [Matrix.mul_assoc]
      rw [h2]
      calc -Q + -(Aᵀ * P)
          = (P * A - P * B * R⁻¹ * Bᵀ * P) - (Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q) := by
              abel
        _ = P * A - P * B * R⁻¹ * Bᵀ * P := by rw [hres, sub_zero]
    calc (-Q) *ᵥ v + (-Aᵀ) *ᵥ (P *ᵥ v)
        = (-Q + (-Aᵀ) * P) *ᵥ v := by rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      _ = (P * Matrix.careClosedLoop A B R P) *ᵥ v := by rw [hmat]
      _ = P *ᵥ (Matrix.careClosedLoop A B R P *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm

/-- **Lagrangian graph property**: for any symmetric matrix `P`, its graph `{(v, P v)}` is
isotropic for the standard symplectic form `J`. -/
theorem careHamiltonianMatrix_lagrangianGraph {P : Matrix n n ℝ} (hP : P.IsSymm)
    (v w : n → ℝ) :
    Sum.elim v (P *ᵥ v) ⬝ᵥ (Matrix.J n ℝ *ᵥ Sum.elim w (P *ᵥ w)) = 0 := by
  rw [Matrix.J, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add,
    Matrix.neg_mulVec, Matrix.one_mulVec, add_zero]
  have hsum : ∀ a b c d : n → ℝ, Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := fun _ _ _ _ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hsum, dotProduct_neg]
  have hsym : (P *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (P *ᵥ w) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq,
      dotProduct_comm]
  linarith

/-- **Hamiltonian block-triangularization and characteristic polynomial factorization**:
for any CARE solution `P` (with `R.IsSymm`), `H` is similar to
`[[A_cl, -B R⁻¹ Bᵀ], [0, -A_clᵀ]]` and its characteristic polynomial factors as
`charpoly H = charpoly A_cl * charpoly (-A_clᵀ)`. -/
theorem careHamiltonianMatrix_charpoly_eq_mul {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hcare : Matrix.IsContinuousARE A B R Q P) :
    (careHamiltonianMatrix A B R Q).charpoly =
      (Matrix.careClosedLoop A B R P).charpoly *
        (-(Matrix.careClosedLoop A B R P)ᵀ).charpoly := by
  let T : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 0 P 1
  let Tinv : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 0 (-P) 1
  have hTT' : T * Tinv = 1 := by
    simp [T, Tinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hconj : Tinv * careHamiltonianMatrix A B R Q * T =
      Matrix.fromBlocks (Matrix.careClosedLoop A B R P) (-(B * R⁻¹ * Bᵀ))
        0 (-(Matrix.careClosedLoop A B R P)ᵀ) := by
    simp only [T, Tinv, careHamiltonianMatrix_def, Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.neg_mul,
        Matrix.careClosedLoop_def, Matrix.careGain_def, Matrix.mul_assoc, sub_eq_add_neg]
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
        add_zero]
    · have hres : Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0 := by
        simpa only [Matrix.careResidual_def] using hcare.2
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.add_mul, Matrix.mul_assoc]
      calc -(P * A) + -Q + (P * (B * (R⁻¹ * (Bᵀ * P))) + -(Aᵀ * P))
          = -(Aᵀ * P + P * A - P * (B * (R⁻¹ * (Bᵀ * P))) + Q) := by abel
        _ = 0 := by
            have hres' : Aᵀ * P + P * A - P * (B * (R⁻¹ * (Bᵀ * P))) + Q = 0 := by
              simpa only [Matrix.mul_assoc] using hres
            rw [hres', neg_zero]
    · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg]
      rw [Matrix.careClosedLoop_def, Matrix.careGain_def, Matrix.transpose_sub,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hcare.1.eq, hR.inv.eq]
      simp only [Matrix.mul_assoc, sub_eq_add_neg]
      abel
  have hchar_sim : (careHamiltonianMatrix A B R Q).charpoly =
      (Tinv * careHamiltonianMatrix A B R Q * T).charpoly := by
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hTT', Matrix.mul_one]
  rw [hchar_sim, hconj]
  have hcm : Matrix.charmatrix
      (Matrix.fromBlocks (Matrix.careClosedLoop A B R P) (-(B * R⁻¹ * Bᵀ))
        0 (-(Matrix.careClosedLoop A B R P)ᵀ)) =
      Matrix.fromBlocks
        (Matrix.charmatrix (Matrix.careClosedLoop A B R P))
        (-((-(B * R⁻¹ * Bᵀ)).map Polynomial.C))
        0
        (Matrix.charmatrix (-(Matrix.careClosedLoop A B R P)ᵀ)) := by
    ext (i | i) (j | j) <;> simp [Matrix.charmatrix, Matrix.diagonal]
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_zero₂₁]
  rfl

private theorem eval_charpoly_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (z : ℂ) :
    M.charpoly.eval z = (Matrix.scalar ι z - M).det := by
  change (Polynomial.evalRingHom z) M.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]

/-- **Evenness of the Hamiltonian characteristic polynomial**:
`charpoly(H_ℂ)(-λ) = charpoly(H_ℂ)(λ)` whenever `R` and `Q` are symmetric. -/
theorem careHamiltonianMatrix_charpoly_eval_neg {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hQ : Q.IsSymm) (lam : ℂ) :
    ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)).charpoly.eval (-lam) =
      ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)).charpoly.eval lam := by
  let H := careHamiltonianMatrix A B R Q
  let Hc : Matrix (n ⊕ n) (n ⊕ n) ℂ := H.map (algebraMap ℝ ℂ)
  have hsim_real : (-Hᵀ).charpoly = H.charpoly := by
    rw [← inv_J_mul_careHamiltonianMatrix_mul_J (A := A) (B := B) hR hQ]
    have hJJ : Matrix.J n ℝ * (Matrix.J n ℝ)⁻¹ = 1 := by
      rw [Matrix.J_inv, Matrix.mul_neg, Matrix.J_squared, neg_neg]
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hneg_char : (-Hc).charpoly = Hc.charpoly := by
    have h1 : (-H).charpoly = H.charpoly := by
      rw [← Matrix.charpoly_transpose (-H), Matrix.transpose_neg, hsim_real]
    have h2 : (-Hc) = (-H).map (algebraMap ℝ ℂ) := by ext i j; simp [Hc]
    rw [h2, Matrix.charpoly_map, h1, ← Matrix.charpoly_map]
  rw [eval_charpoly_eq_det Hc (-lam), ← hneg_char, eval_charpoly_eq_det (-Hc) lam]
  have hmat : Matrix.scalar (n ⊕ n) (-lam) - Hc = -(Matrix.scalar (n ⊕ n) lam - (-Hc)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  rw [hmat, Matrix.det_neg, Fintype.card_sum, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem mem_spectrum_iff_charpoly_eval_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ M ↔ M.charpoly.eval lam = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    eval_charpoly_eq_det]
  rfl

/-- **Negation symmetry of the Hamiltonian spectrum**: `λ ∈ σ(H_ℂ) ↔ -λ ∈ σ(H_ℂ)`. -/
theorem careHamiltonianMatrix_spectrum_neg {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hQ : Q.IsSymm) (lam : ℂ) :
    lam ∈ spectrum ℂ ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)) ↔
      -lam ∈ spectrum ℂ ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_charpoly_eval_eq_zero, mem_spectrum_iff_charpoly_eval_eq_zero,
    careHamiltonianMatrix_charpoly_eval_neg hR hQ]

/-- **Complex-conjugation symmetry of the Hamiltonian spectrum**:
`λ ∈ σ(H_ℂ) ↔ star λ ∈ σ(H_ℂ)`. -/
theorem careHamiltonianMatrix_spectrum_star (A Q : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (lam : ℂ) :
    lam ∈ spectrum ℂ ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)) ↔
      star lam ∈ spectrum ℂ ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_charpoly_eval_eq_zero, mem_spectrum_iff_charpoly_eval_eq_zero,
    Matrix.charpoly_map]
  have hconj :
      (Polynomial.map (algebraMap ℝ ℂ) (careHamiltonianMatrix A B R Q).charpoly).eval (star lam) =
        star ((Polynomial.map (algebraMap ℝ ℂ)
          (careHamiltonianMatrix A B R Q).charpoly).eval lam) := by
    simp only [Polynomial.eval_map]
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_def]
    exact Polynomial.aeval_conj (careHamiltonianMatrix A B R Q).charpoly lam
  rw [hconj, star_eq_zero]

/-- **Full symplectic spectrum symmetry**: `λ ∈ σ(H_ℂ) ↔ -star λ ∈ σ(H_ℂ)`. -/
theorem careHamiltonianMatrix_spectrum_neg_star {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hQ : Q.IsSymm) (lam : ℂ) :
    lam ∈ spectrum ℂ ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)) ↔
      -star lam ∈ spectrum ℂ ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)) :=
  (careHamiltonianMatrix_spectrum_star A Q B R lam).trans
    (careHamiltonianMatrix_spectrum_neg hR hQ (star lam))

/-- **No purely imaginary Hamiltonian eigenvalues** under stabilizability and detectability
(`Q = Cᵀ * C`): every `λ ∈ σ(H_ℂ)` satisfies `λ.re ≠ 0`. -/
theorem careHamiltonianMatrix_no_imag_spectrum {p : Type*} [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : Matrix.IsContinuousStabilizable A B)
    (hdet : Matrix.IsContinuousDetectable A C)
    {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((careHamiltonianMatrix A B R (Cᵀ * C)).map (algebraMap ℝ ℂ))) :
    lam.re ≠ 0 := by
  obtain ⟨P, ⟨_, hP_stab⟩, _⟩ :=
    Matrix.existsUnique_isStabilizingCARE_of_isContinuousStabilizable hR hstab hdet
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  rw [mem_spectrum_iff_charpoly_eval_eq_zero, Matrix.charpoly_map,
    careHamiltonianMatrix_charpoly_eq_mul hR_symm hP_stab.1,
    Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hlam
  set Acl := Matrix.careClosedLoop A B R P
  have hHurw : Acl.IsHurwitzStable := hP_stab.2
  rcases hlam with h1 | h2
  · rw [Matrix.isHurwitzStable_iff] at hHurw
    exact ne_of_lt (hHurw lam (by simpa only [Polynomial.aeval_def, Polynomial.eval_map] using h1))
  · have hHurwT : Aclᵀ.IsHurwitzStable := hHurw.transpose
    have hneg_root : Polynomial.aeval (-lam) Aclᵀ.charpoly = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, eval_charpoly_eq_det]
      have h2' : ((-Aclᵀ).map (algebraMap ℝ ℂ)).charpoly.eval lam = 0 := by
        simpa only [Matrix.charpoly_map] using h2
      rw [eval_charpoly_eq_det] at h2'
      have hmat : Matrix.scalar n (-lam) - Aclᵀ.map (algebraMap ℝ ℂ) =
          -(Matrix.scalar n lam - (-Aclᵀ).map (algebraMap ℝ ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
      rw [hmat, Matrix.det_neg, h2', mul_zero]
    rw [Matrix.isHurwitzStable_iff] at hHurwT
    have hre := hHurwT (-lam) hneg_root
    simp only [Complex.neg_re] at hre
    linarith

/-- Corollary of `careHamiltonianMatrix_no_imag_spectrum`: no `i * ω` (`ω : ℝ`) lies in the
Hamiltonian spectrum. -/
theorem careHamiltonianMatrix_not_mem_imag_spectrum {p : Type*} [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : Matrix.IsContinuousStabilizable A B)
    (hdet : Matrix.IsContinuousDetectable A C) (ω : ℝ) :
    Complex.I * (ω : ℂ) ∉
      spectrum ℂ ((careHamiltonianMatrix A B R (Cᵀ * C)).map (algebraMap ℝ ℂ)) := by
  intro hmem
  have hne := careHamiltonianMatrix_no_imag_spectrum hR hstab hdet hmem
  simp at hne

/-- **General PSD state-cost corollary**: for any `Q.PosSemidef`, if `(A, B)` is stabilizable
and `(A, CFC.sqrt Q)` is detectable, then `careHamiltonianMatrix A B R Q` has no purely
imaginary eigenvalues. -/
theorem careHamiltonianMatrix_no_imag_spectrum_of_posSemidef
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hQ : Q.PosSemidef)
    (hstab : Matrix.IsContinuousStabilizable A B)
    (hdet : Matrix.IsContinuousDetectable A (CFC.sqrt Q))
    {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ))) :
    lam.re ≠ 0 := by
  have hQ_eq : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have hmul := hQ.sqrt_mul_transpose_sqrt
    have hself : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      have hsa : IsSelfAdjoint (CFC.sqrt Q) := (CFC.sqrt_nonneg (a := Q)).isSelfAdjoint
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hsa.star_eq
    simpa only [hself] using hmul
  rw [← hQ_eq] at hlam
  exact careHamiltonianMatrix_no_imag_spectrum hR hstab hdet hlam

end HamiltonianMatrix

/-! ### 3. Discrete-Time Pontryagin Costate Optimality Equations -/

section DiscretePontryagin

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

private theorem nonneg_of_hasFDerivAt_of_isLocalMinOn_convex
    {g : U → ℝ} {S : Set U} {u₀ v : U} {D : StrongDual ℝ U}
    (hconv : Convex ℝ S) (hu₀ : u₀ ∈ S) (hv : v ∈ S)
    (hmin : IsLocalMinOn g S u₀) (hD : HasFDerivAt g D u₀) :
    0 ≤ D (v - u₀) := by
  let γ : ℝ → U := fun s ↦ u₀ + s • (v - u₀)
  have hγ_deriv : HasDerivAt γ (v - u₀) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v - u₀)).const_add u₀
  have hcomp : HasDerivAt (g ∘ γ) (D (v - u₀)) 0 := by
    have h0 : γ 0 = u₀ := by simp [γ]
    rw [← h0] at hD
    exact hD.comp_hasDerivAt 0 hγ_deriv
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ S := fun s hs ↦ by
    have hrew : γ s = (1 - s) • u₀ + s • v := by simp only [γ, smul_sub, sub_smul, one_smul]; abel
    rw [hrew]; exact hconv hu₀ hv (by linarith [hs.2]) hs.1 (by ring)
  have hloc : ∀ᶠ s in 𝓝[>] (0 : ℝ), g u₀ ≤ g (γ s) := by
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin
    obtain ⟨W, hW, hWle⟩ := hmin
    rw [mem_nhdsWithin] at hW
    obtain ⟨O, hO_open, hu₀O, hOsub⟩ := hW
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hpre : γ ⁻¹' O ∈ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_le_nhds (hO_open.preimage hγ_cont |>.mem_nhds (by simpa [γ] using hu₀O))
    filter_upwards [Filter.inter_mem hpre (Ioo_mem_nhdsGT zero_lt_one)] with s hs
    exact hWle (γ s) (hOsub ⟨hs.1, hmem s ⟨hs.2.1.le, hs.2.2.le⟩⟩)
  have hnonneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ s⁻¹ * (g (γ s) - g u₀) := by
    filter_upwards [hloc, self_mem_nhdsWithin] with s hs hpos
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (sub_nonneg.mpr hs)
  have hslope' : Tendsto (fun s : ℝ ↦ s⁻¹ * (g (γ s) - g u₀)) (𝓝[>] (0 : ℝ)) (𝓝 (D (v - u₀))) := by
    have hγ0 : γ 0 = u₀ := by simp [γ]
    simpa only [Function.comp_apply, zero_add, hγ0, smul_eq_mul] using
      hcomp.tendsto_slope_zero_right
  exact ge_of_tendsto hslope' hnonneg

private theorem firstOrder_convex_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h : X → ℝ} {D : StrongDual ℝ X} {x₀ x : X}
    (hconv : ConvexOn ℝ Set.univ h) (hD : HasFDerivAt h D x₀) :
    h x₀ + D (x - x₀) ≤ h x := by
  let γ : ℝ → X := fun s ↦ x₀ + s • (x - x₀)
  have hγ_deriv : HasDerivAt γ (x - x₀) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - x₀)).const_add x₀
  have hcomp : HasDerivAt (h ∘ γ) (D (x - x₀)) 0 := by
    have h0 : γ 0 = x₀ := by simp [γ]
    rw [← h0] at hD
    exact hD.comp_hasDerivAt 0 hγ_deriv
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ * (h (γ s) - h x₀)) (𝓝[>] (0 : ℝ)) (𝓝 (D (x - x₀))) := by
    have hγ0 : γ 0 = x₀ := by simp [γ]
    simpa only [Function.comp_apply, zero_add, hγ0, smul_eq_mul] using
      hcomp.tendsto_slope_zero_right
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * (h (γ s) - h x₀) ≤ h x - h x₀ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
    have hrew : γ s = (1 - s) • x₀ + s • x := by simp only [γ, smul_sub, sub_smul, one_smul]; abel
    have hc := hconv.2 (Set.mem_univ x₀) (Set.mem_univ x)
      (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) hs.1.le (by ring)
    rw [← hrew, smul_eq_mul, smul_eq_mul] at hc
    have hdiff : h (γ s) - h x₀ ≤ s * (h x - h x₀) := by linarith
    have hs_pos : 0 < s := hs.1
    calc s⁻¹ * (h (γ s) - h x₀)
        ≤ s⁻¹ * (s * (h x - h x₀)) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs_pos.le)
      _ = h x - h x₀ := by field_simp
  linarith [le_of_tendsto hslope hle]

/-- **Unconstrained discrete-time Pontryagin costate necessary conditions**:
if `uStar` is a coordinatewise local minimizer of `Dynamics.discreteBolzaCost`, then the
backward costate `p = Dynamics.discreteAdjoint Lx fx pT T` satisfies the terminal condition,
backward recursion, and vanishing Hamiltonian control derivative at every step `t < T`. -/
theorem discretePontryagin_costate_necessary
    {L : ℕ → E → U → ℝ} {φ : E → ℝ} {f : ℕ → E → U → E} {x₀ : E} {uStar : ℕ → U}
    {Lx : ℕ → StrongDual ℝ E} {Lu : ℕ → StrongDual ℝ U}
    {fx : ℕ → E →L[ℝ] E} {fu : ℕ → U →L[ℝ] E} {pT : StrongDual ℝ E} {T : ℕ}
    (hmin : ∀ k < T,
      IsLocalMin (fun v ↦ Dynamics.discreteBolzaCost L φ f x₀ (Function.update uStar k v) T)
        (uStar k))
    (hLx : ∀ t < T, HasFDerivAt (fun y ↦ L t y (uStar t)) (Lx t)
      (PaperLib.Dynamics.stateRollout f x₀ uStar t))
    (hfx : ∀ t < T, HasFDerivAt (fun y ↦ f t y (uStar t)) (fx t)
      (PaperLib.Dynamics.stateRollout f x₀ uStar t))
    (hLu : ∀ t < T, HasFDerivAt (fun v ↦ L t (PaperLib.Dynamics.stateRollout f x₀ uStar t) v) (Lu t)
      (uStar t))
    (hfu : ∀ t < T, HasFDerivAt (fun v ↦ f t (PaperLib.Dynamics.stateRollout f x₀ uStar t) v) (fu t)
      (uStar t))
    (hφ : HasFDerivAt φ pT (PaperLib.Dynamics.stateRollout f x₀ uStar T)) :
    let p := Dynamics.discreteAdjoint Lx fx pT T
    p T = pT ∧
    (∀ t < T, p t = Lx t + (p (t + 1)).comp (fx t)) ∧
    (∀ t < T, Lu t + (p (t + 1)).comp (fu t) = 0) := by
  refine ⟨Dynamics.discreteAdjoint_self Lx fx pT T,
    fun t ht ↦ Dynamics.discreteAdjoint_lt Lx fx pT ht, fun t ht ↦ ?_⟩
  have hfd := Dynamics.hasFDerivAt_discreteBolzaCost_update ht
    (fun s _ hs ↦ hLx s hs) (fun s _ hs ↦ hfx s hs) (hLu t ht) (hfu t ht) hφ
  rw [← hfd.fderiv]
  exact (hmin t ht).fderiv_eq_zero

/-- **Constrained discrete-time Pontryagin costate necessary conditions (variational inequality)**:
for convex admissible control sets `U_ad t`, if `uStar` is a feasible coordinatewise local
minimizer on `U_ad`, then the backward costate `p` satisfies the Hamiltonian first-order
variational inequality `0 ≤ (Lu t + (p (t + 1)).comp (fu t)) (v - uStar t)` for all `t < T`
and `v ∈ U_ad t`. -/
theorem discretePontryagin_costate_necessary_constrained
    {L : ℕ → E → U → ℝ} {φ : E → ℝ} {f : ℕ → E → U → E} {x₀ : E} {uStar : ℕ → U}
    {U_ad : ℕ → Set U}
    {Lx : ℕ → StrongDual ℝ E} {Lu : ℕ → StrongDual ℝ U}
    {fx : ℕ → E →L[ℝ] E} {fu : ℕ → U →L[ℝ] E} {pT : StrongDual ℝ E} {T : ℕ}
    (hconv : ∀ t < T, Convex ℝ (U_ad t))
    (hfeas : ∀ t < T, uStar t ∈ U_ad t)
    (hmin : ∀ k < T,
      IsLocalMinOn (fun v ↦ Dynamics.discreteBolzaCost L φ f x₀ (Function.update uStar k v) T)
        (U_ad k) (uStar k))
    (hLx : ∀ t < T, HasFDerivAt (fun y ↦ L t y (uStar t)) (Lx t)
      (PaperLib.Dynamics.stateRollout f x₀ uStar t))
    (hfx : ∀ t < T, HasFDerivAt (fun y ↦ f t y (uStar t)) (fx t)
      (PaperLib.Dynamics.stateRollout f x₀ uStar t))
    (hLu : ∀ t < T, HasFDerivAt (fun v ↦ L t (PaperLib.Dynamics.stateRollout f x₀ uStar t) v) (Lu t)
      (uStar t))
    (hfu : ∀ t < T, HasFDerivAt (fun v ↦ f t (PaperLib.Dynamics.stateRollout f x₀ uStar t) v) (fu t)
      (uStar t))
    (hφ : HasFDerivAt φ pT (PaperLib.Dynamics.stateRollout f x₀ uStar T)) :
    let p := Dynamics.discreteAdjoint Lx fx pT T
    p T = pT ∧
    (∀ t < T, p t = Lx t + (p (t + 1)).comp (fx t)) ∧
    (∀ t < T, ∀ v ∈ U_ad t, 0 ≤ (Lu t + (p (t + 1)).comp (fu t)) (v - uStar t)) := by
  refine ⟨Dynamics.discreteAdjoint_self Lx fx pT T,
    fun t ht ↦ Dynamics.discreteAdjoint_lt Lx fx pT ht, fun t ht v hv ↦ ?_⟩
  have hfd := Dynamics.hasFDerivAt_discreteBolzaCost_update ht
    (fun s _ hs ↦ hLx s hs) (fun s _ hs ↦ hfx s hs) (hLu t ht) (hfu t ht) hφ
  exact nonneg_of_hasFDerivAt_of_isLocalMinOn_convex (hconv t ht) (hfeas t ht) hv (hmin t ht) hfd

/-- **Global sufficiency of the discrete Pontryagin costate equations for affine-convex control**:
for affine dynamics `f t x u = A t x + B t u + d t`, differentiable jointly convex stage costs
`L t`, and differentiable convex terminal cost `φ`, any control `uStar` satisfying the Pontryagin
variational inequality along the backward costate `p` is a global minimizer over all feasible
controls `u` (`∀ t < T, u t ∈ U_ad t`). -/
theorem discretePontryagin_costate_sufficient_linear_convex
    {L : ℕ → E → U → ℝ} {φ : E → ℝ}
    (A : ℕ → E →L[ℝ] E) (B : ℕ → U →L[ℝ] E) (d : ℕ → E)
    {x₀ : E} {uStar : ℕ → U} {U_ad : ℕ → Set U}
    {Lx : ℕ → StrongDual ℝ E} {Lu : ℕ → StrongDual ℝ U} {pT : StrongDual ℝ E} {T : ℕ}
    (hL_conv : ∀ t < T, ConvexOn ℝ Set.univ (fun z : E × U ↦ L t z.1 z.2))
    (hL_deriv : ∀ t < T,
      HasFDerivAt (fun z : E × U ↦ L t z.1 z.2) ((Lx t).coprod (Lu t))
        (PaperLib.Dynamics.stateRollout (fun t x u ↦ A t x + B t u + d t) x₀ uStar t, uStar t))
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_deriv : HasFDerivAt φ pT
      (PaperLib.Dynamics.stateRollout (fun t x u ↦ A t x + B t u + d t) x₀ uStar T))
    (hvi : ∀ t < T, ∀ v ∈ U_ad t,
      0 ≤ (Lu t + (Dynamics.discreteAdjoint Lx A pT T (t + 1)).comp (B t)) (v - uStar t)) :
    ∀ u : ℕ → U, (∀ t < T, u t ∈ U_ad t) →
      Dynamics.discreteBolzaCost L φ (fun t x u ↦ A t x + B t u + d t) x₀ uStar T ≤
        Dynamics.discreteBolzaCost L φ (fun t x u ↦ A t x + B t u + d t) x₀ u T := by
  intro u hu
  let f : ℕ → E → U → E := fun t x u ↦ A t x + B t u + d t
  let xStar := PaperLib.Dynamics.stateRollout f x₀ uStar
  let x := PaperLib.Dynamics.stateRollout f x₀ u
  let δx : ℕ → E := fun t ↦ x t - xStar t
  let δu : ℕ → U := fun t ↦ u t - uStar t
  have hδx0 : δx 0 = 0 := by simp [δx, x, xStar]
  have hδx_step : ∀ t : ℕ, δx (t + 1) - A t (δx t) = B t (δu t) := fun t ↦ by
    simp only [δx, δu, x, xStar, PaperLib.Dynamics.stateRollout_succ, f, map_sub]; abel
  have hL_le : ∀ t ∈ Finset.range T,
      L t (xStar t) (uStar t) + Lx t (δx t) + Lu t (δu t) ≤ L t (x t) (u t) := by
    intro t ht
    have h1 := firstOrder_convex_le (hL_conv t (Finset.mem_range.mp ht))
      (hL_deriv t (Finset.mem_range.mp ht)) (x := (x t, u t))
    rw [Prod.mk_sub_mk, ContinuousLinearMap.coprod_apply] at h1
    change L t (xStar t) (uStar t) + (Lx t (δx t) + Lu t (δu t)) ≤ L t (x t) (u t) at h1
    linarith
  have hφ_le : φ (xStar T) + pT (δx T) ≤ φ (x T) :=
    firstOrder_convex_le hφ_conv hφ_deriv (x := x T)
  have hsum_le :
      (∑ t ∈ Finset.range T, L t (xStar t) (uStar t)) +
        (∑ t ∈ Finset.range T, Lx t (δx t)) +
        (∑ t ∈ Finset.range T, Lu t (δu t)) ≤
      ∑ t ∈ Finset.range T, L t (x t) (u t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hL_le
  have htele := Dynamics.discreteAdjoint_telescoping Lx A pT T δx
  rw [hδx0, map_zero, zero_add] at htele
  have hvi_sum : 0 ≤ ∑ t ∈ Finset.range T,
      (Lu t + (Dynamics.discreteAdjoint Lx A pT T (t + 1)).comp (B t)) (δu t) :=
    Finset.sum_nonneg fun t ht ↦
      hvi t (Finset.mem_range.mp ht) (u t) (hu t (Finset.mem_range.mp ht))
  have hsum_eq :
      (∑ t ∈ Finset.range T, Lx t (δx t)) + pT (δx T) + ∑ t ∈ Finset.range T, Lu t (δu t) =
      ∑ t ∈ Finset.range T,
        (Lu t + (Dynamics.discreteAdjoint Lx A pT T (t + 1)).comp (B t)) (δu t) := by
    rw [htele, add_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply, hδx_step]
  simp only [Dynamics.discreteBolzaCost_apply]
  linarith

/-- **Necessary and sufficient discrete Pontryagin optimality (constrained affine-convex case)**:
for affine dynamics `f t x u = A t x + B t u + d t`, differentiable jointly convex stage costs
`L t`, differentiable convex terminal cost `φ`, convex admissible control sets `U_ad t`, and
feasible `uStar`, global optimality, coordinatewise local optimality, and the backward Pontryagin
costate variational inequality are equivalent. -/
theorem discretePontryagin_costate_necessary_sufficient
    {L : ℕ → E → U → ℝ} {φ : E → ℝ}
    (A : ℕ → E →L[ℝ] E) (B : ℕ → U →L[ℝ] E) (d : ℕ → E)
    {x₀ : E} {uStar : ℕ → U} {U_ad : ℕ → Set U}
    {Lx : ℕ → StrongDual ℝ E} {Lu : ℕ → StrongDual ℝ U} {pT : StrongDual ℝ E} {T : ℕ}
    (hconv : ∀ t < T, Convex ℝ (U_ad t))
    (hfeas : ∀ t < T, uStar t ∈ U_ad t)
    (hL_conv : ∀ t < T, ConvexOn ℝ Set.univ (fun z : E × U ↦ L t z.1 z.2))
    (hL_deriv : ∀ t < T,
      HasFDerivAt (fun z : E × U ↦ L t z.1 z.2) ((Lx t).coprod (Lu t))
        (PaperLib.Dynamics.stateRollout (fun t x u ↦ A t x + B t u + d t) x₀ uStar t, uStar t))
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_deriv : HasFDerivAt φ pT
      (PaperLib.Dynamics.stateRollout (fun t x u ↦ A t x + B t u + d t) x₀ uStar T)) :
    let f : ℕ → E → U → E := fun t x u ↦ A t x + B t u + d t
    let p := Dynamics.discreteAdjoint Lx A pT T
    ((∀ u : ℕ → U, (∀ t < T, u t ∈ U_ad t) →
        Dynamics.discreteBolzaCost L φ f x₀ uStar T ≤
          Dynamics.discreteBolzaCost L φ f x₀ u T) ↔
      (∀ t < T, ∀ v ∈ U_ad t, 0 ≤ (Lu t + (p (t + 1)).comp (B t)) (v - uStar t))) ∧
    ((∀ k < T,
        IsLocalMinOn (fun v ↦ Dynamics.discreteBolzaCost L φ f x₀ (Function.update uStar k v) T)
          (U_ad k) (uStar k)) ↔
      (∀ t < T, ∀ v ∈ U_ad t, 0 ≤ (Lu t + (p (t + 1)).comp (B t)) (v - uStar t))) := by
  let f : ℕ → E → U → E := fun t x u ↦ A t x + B t u + d t
  have hLx : ∀ t < T, HasFDerivAt (fun y ↦ L t y (uStar t)) (Lx t)
      (PaperLib.Dynamics.stateRollout f x₀ uStar t) := fun t ht ↦ by
    have hg : HasFDerivAt (fun y : E ↦ (y, uStar t)) ((ContinuousLinearMap.id ℝ E).prod 0)
        (PaperLib.Dynamics.stateRollout f x₀ uStar t) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const (uStar t) _)
    have hcomp := (hL_deriv t ht).comp (PaperLib.Dynamics.stateRollout f x₀ uStar t) hg
    exact hcomp.congr_fderiv (by ext y; simp)
  have hLu : ∀ t < T,
      HasFDerivAt (fun v ↦ L t (PaperLib.Dynamics.stateRollout f x₀ uStar t) v) (Lu t)
      (uStar t) := fun t ht ↦ by
    have hg : HasFDerivAt (fun v : U ↦ (PaperLib.Dynamics.stateRollout f x₀ uStar t, v))
        ((0 : U →L[ℝ] E).prod (ContinuousLinearMap.id ℝ U)) (uStar t) :=
      (hasFDerivAt_const (PaperLib.Dynamics.stateRollout f x₀ uStar t) _).prodMk (hasFDerivAt_id _)
    have hcomp := (hL_deriv t ht).comp (uStar t) hg
    exact hcomp.congr_fderiv (by ext v; simp)
  have hfx : ∀ t < T, HasFDerivAt (fun y ↦ f t y (uStar t)) (A t)
      (PaperLib.Dynamics.stateRollout f x₀ uStar t) := fun t _ ↦
    ((A t).hasFDerivAt.add_const (B t (uStar t))).add_const (d t)
  have hfu : ∀ t < T,
      HasFDerivAt (fun v ↦ f t (PaperLib.Dynamics.stateRollout f x₀ uStar t) v) (B t)
      (uStar t) := fun t _ ↦
    ((B t).hasFDerivAt.const_add (A t (PaperLib.Dynamics.stateRollout f x₀ uStar t))).add_const
      (d t)
  have hglob_to_loc :
      (∀ u : ℕ → U, (∀ t < T, u t ∈ U_ad t) →
        Dynamics.discreteBolzaCost L φ f x₀ uStar T ≤
          Dynamics.discreteBolzaCost L φ f x₀ u T) →
      ∀ k < T,
        IsLocalMinOn (fun v ↦ Dynamics.discreteBolzaCost L φ f x₀ (Function.update uStar k v) T)
          (U_ad k) (uStar k) := by
    intro hglob k hk
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hfeas' : ∀ t < T, Function.update uStar k v t ∈ U_ad t := by
      intro t ht
      by_cases htk : t = k
      · subst htk; simpa using hv
      · simp [Function.update_of_ne htk, hfeas t ht]
    simpa only [Function.update_eq_self] using hglob (Function.update uStar k v) hfeas'
  have hloc_to_vi :
      (∀ k < T,
        IsLocalMinOn (fun v ↦ Dynamics.discreteBolzaCost L φ f x₀ (Function.update uStar k v) T)
          (U_ad k) (uStar k)) →
      ∀ t < T, ∀ v ∈ U_ad t,
        0 ≤ (Lu t + (Dynamics.discreteAdjoint Lx A pT T (t + 1)).comp (B t)) (v - uStar t) :=
    fun hloc ↦
      (discretePontryagin_costate_necessary_constrained
        hconv hfeas hloc hLx hfx hLu hfu hφ_deriv).2.2
  have hvi_to_glob :=
    discretePontryagin_costate_sufficient_linear_convex (U_ad := U_ad)
      A B d hL_conv hL_deriv hφ_conv hφ_deriv
  exact ⟨⟨fun h ↦ hloc_to_vi (hglob_to_loc h), hvi_to_glob⟩,
    ⟨hloc_to_vi, fun h ↦ hglob_to_loc (hvi_to_glob h)⟩⟩

/-- **Unconstrained necessary and sufficient discrete Pontryagin optimality**:
for affine dynamics with differentiable jointly convex stage costs and convex terminal cost,
`uStar` is a global minimizer iff `Lu t + (p (t + 1)).comp (B t) = 0` for all `t < T`. -/
theorem discretePontryagin_costate_necessary_sufficient_unconstrained
    {L : ℕ → E → U → ℝ} {φ : E → ℝ}
    (A : ℕ → E →L[ℝ] E) (B : ℕ → U →L[ℝ] E) (d : ℕ → E)
    {x₀ : E} {uStar : ℕ → U}
    {Lx : ℕ → StrongDual ℝ E} {Lu : ℕ → StrongDual ℝ U} {pT : StrongDual ℝ E} {T : ℕ}
    (hL_conv : ∀ t < T, ConvexOn ℝ Set.univ (fun z : E × U ↦ L t z.1 z.2))
    (hL_deriv : ∀ t < T,
      HasFDerivAt (fun z : E × U ↦ L t z.1 z.2) ((Lx t).coprod (Lu t))
        (PaperLib.Dynamics.stateRollout (fun t x u ↦ A t x + B t u + d t) x₀ uStar t, uStar t))
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_deriv : HasFDerivAt φ pT
      (PaperLib.Dynamics.stateRollout (fun t x u ↦ A t x + B t u + d t) x₀ uStar T)) :
    let f : ℕ → E → U → E := fun t x u ↦ A t x + B t u + d t
    let p := Dynamics.discreteAdjoint Lx A pT T
    (∀ u : ℕ → U,
      Dynamics.discreteBolzaCost L φ f x₀ uStar T ≤
        Dynamics.discreteBolzaCost L φ f x₀ u T) ↔
      (∀ t < T, Lu t + (p (t + 1)).comp (B t) = 0) := by
  have hmain := (discretePontryagin_costate_necessary_sufficient (U_ad := fun _ ↦ Set.univ)
    A B d (fun _ _ ↦ convex_univ) (fun _ _ ↦ Set.mem_univ _) hL_conv hL_deriv hφ_conv hφ_deriv).1
  constructor
  · intro hglob t ht
    have hvi := hmain.mp (fun u _ ↦ hglob u) t ht
    ext w
    have h1 := hvi (uStar t + w) (Set.mem_univ _)
    have h2 := hvi (uStar t - w) (Set.mem_univ _)
    simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, zero_apply] at h1 h2 ⊢
    linarith
  · intro hstat u
    refine hmain.mpr (fun t ht v _ ↦ ?_) u (fun _ _ ↦ Set.mem_univ _)
    rw [hstat t ht]; simp

end DiscretePontryagin

/-! ### 4. Non-Degenerate Witnesses -/

section Witnesses

/-- **Positive `2 × 2` continuous CARE LQR and Hamiltonian spectrum witness**:
for `A = B = R = Q = I₂` and `P = (1 + √2) I₂`, the infinite-horizon optimal LQR cost is
`(1 + √2) (x₀ ⬝ᵥ x₀)`, the closed-loop trajectory converges exponentially to `0`, and the
`4 × 4` Hamiltonian matrix has exact spectrum `{√2, -√2}` with no purely imaginary eigenvalues. -/
theorem careLQR_fin_two_witness (x₀ : Fin 2 → ℝ) :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 + Real.sqrt 2 : ℝ) • I2
    Matrix.IsStabilizingCARE I2 I2 I2 I2 P ∧
    P.PosSemidef ∧
    I2.PosSemidef ∧
    I2.PosDef ∧
    Tendsto (careOptimalTrajectory I2 I2 I2 P x₀) atTop (𝓝 0) ∧
    (∫ t in Set.Ici (0 : ℝ),
        (careOptimalTrajectory I2 I2 I2 P x₀ t ⬝ᵥ (I2 *ᵥ careOptimalTrajectory I2 I2 I2 P x₀ t) +
          careOptimalControl I2 I2 I2 P x₀ t ⬝ᵥ (I2 *ᵥ careOptimalControl I2 I2 I2 P x₀ t))) =
      (1 + Real.sqrt 2) * (x₀ ⬝ᵥ x₀) ∧
    (∀ lam : ℂ, lam ∈ spectrum ℂ ((careHamiltonianMatrix I2 I2 I2 I2).map (algebraMap ℝ ℂ)) ↔
      lam = (Real.sqrt 2 : ℂ) ∨ lam = -(Real.sqrt 2 : ℂ)) ∧
    (∀ ω : ℝ, Complex.I * (ω : ℂ) ∉
      spectrum ℂ ((careHamiltonianMatrix I2 I2 I2 I2).map (algebraMap ℝ ℂ))) := by
  intro I2 P
  have hstab : Matrix.IsStabilizingCARE I2 I2 I2 I2 P :=
    Matrix.isStabilizingCARE_sqrtTwo_smul_one_fin_two
  have hI2_pd : I2.PosDef := Matrix.PosDef.one
  have hI2_psd : I2.PosSemidef := hI2_pd.posSemidef
  have hI2_symm : I2.IsSymm := Matrix.isHermitian_iff_isSymm.mp hI2_pd.isHermitian
  have hP_psd : P.PosSemidef := hI2_psd.smul (by positivity)
  have hPquad : x₀ ⬝ᵥ (P *ᵥ x₀) = (1 + Real.sqrt 2) * (x₀ ⬝ᵥ x₀) := by
    simp [P, I2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hcl : Matrix.careClosedLoop I2 I2 I2 P = (-(Real.sqrt 2) : ℝ) • I2 := by
    simp only [Matrix.careClosedLoop_def, Matrix.careGain_def, P, I2, inv_one,
      Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hspec : ∀ lam : ℂ,
      lam ∈ spectrum ℂ ((careHamiltonianMatrix I2 I2 I2 I2).map (algebraMap ℝ ℂ)) ↔
        lam = (Real.sqrt 2 : ℂ) ∨ lam = -(Real.sqrt 2 : ℂ) := by
    intro lam
    rw [mem_spectrum_iff_charpoly_eval_eq_zero, Matrix.charpoly_map,
      careHamiltonianMatrix_charpoly_eq_mul hI2_symm hstab.1,
      hcl, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero]
    have hchar_smul : ∀ c : ℝ,
        ((c • I2).charpoly.map (algebraMap ℝ ℂ)).eval lam = (lam - (c : ℂ)) ^ 2 := fun c ↦ by
      rw [← Matrix.charpoly_map, eval_charpoly_eq_det, Matrix.det_fin_two]
      simp [I2, sq]
    have hT : (-((-(Real.sqrt 2) : ℝ) • I2)ᵀ) = (Real.sqrt 2 : ℝ) • I2 := by
      ext i j; by_cases hij : i = j <;> simp [I2, hij]
    rw [hT, hchar_smul (-(Real.sqrt 2)), hchar_smul (Real.sqrt 2)]
    simp only [sq_eq_zero_iff, Complex.ofReal_neg, sub_neg_eq_add, sub_eq_zero]
    constructor
    · rintro (h | h)
      · right; exact eq_neg_of_add_eq_zero_left h
      · left; exact h
    · rintro (rfl | rfl)
      · right; rfl
      · left; ring
  refine ⟨hstab, hP_psd, hI2_psd, hI2_pd,
    tendsto_careOptimalTrajectory_atTop_zero hstab.2 x₀,
    (integral_stageCost_careOptimal hstab hI2_pd x₀).trans hPquad, hspec, fun ω hmem ↦ ?_⟩
  rcases (hspec _).mp hmem with h | h
  · have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self] at hre
    exact (Real.sqrt_pos.mpr zero_lt_two).ne hre
  · have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, Complex.neg_re] at hre
    linarith [Real.sqrt_pos.mpr zero_lt_two]

/-- **Negative Hamiltonian witness (harmonic oscillator)**: when `A = [[0, 1], [-1, 0]]`,
`B = 0`, `Q = 0`, `R = I₁`, both stabilizability and detectability fail, and `Complex.I`
is a purely imaginary eigenvalue of `careHamiltonianMatrix A B R Q`. -/
theorem careHamiltonianMatrix_harmonicOscillator_imag_spectrum_witness :
    let A := Matrix.harmonicOscillatorMatrix
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    ¬ Matrix.IsContinuousStabilizable A B ∧
    ¬ Matrix.IsContinuousDetectable A (0 : Matrix (Fin 1) (Fin 2) ℝ) ∧
    Complex.I ∈ spectrum ℂ ((careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ)) := by
  intro A B Q R
  have hnot_stab : ¬ Matrix.IsContinuousStabilizable A B := by
    rw [Matrix.isContinuousStabilizable_iff]; rintro ⟨K, hK⟩
    simp only [B, Matrix.zero_mul, add_zero] at hK
    exact Matrix.not_isHurwitzStable_harmonicOscillator hK
  have hnot_det : ¬ Matrix.IsContinuousDetectable A (0 : Matrix (Fin 1) (Fin 2) ℝ) := by
    rw [Matrix.isContinuousDetectable_iff]; rintro ⟨L, hL⟩
    simp only [Matrix.mul_zero, add_zero] at hL
    exact Matrix.not_isHurwitzStable_harmonicOscillator hL
  refine ⟨hnot_stab, hnot_det, ?_⟩
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hH : (careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks (A.map (algebraMap ℝ ℂ)) 0 0 (-(Aᵀ.map (algebraMap ℝ ℂ))) := by
    ext (i | i) (j | j) <;> simp [careHamiltonianMatrix_def, B, Q]
  have hM : algebraMap ℂ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) Complex.I -
      (careHamiltonianMatrix A B R Q).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks
        (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) Complex.I - A.map (algebraMap ℝ ℂ))
        0 0
        (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) Complex.I + Aᵀ.map (algebraMap ℝ ℂ)) := by
    rw [hH]
    ext (i | i) (j | j) <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal]
  rw [hM, Matrix.det_fromBlocks_zero₂₁]
  have hdetA : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) Complex.I -
      A.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [A, Matrix.harmonicOscillatorMatrix_apply, Matrix.algebraMap_eq_diagonal]
  rw [hdetA, zero_mul]

/-- **Positive `2`-step linear-quadratic discrete Pontryagin witness**:
for `x_{t+1} = x_t + u_t`, `L(x, u) = x² + u²`, `φ(x) = x²`, `x₀ = 5`, `T = 2`, the control
`(u₀*, u₁*) = (-3, -1)` satisfies the exact backward costate equations `(p₀, p₁, p₂) = (16, 6, 2)`,
is globally optimal over all `u : ℕ → ℝ`, and achieves exact minimum cost `40`. -/
theorem discretePontryagin_twoStepLQ_witness :
    let A : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let d : ℕ → ℝ := fun _ ↦ 0
    let f : ℕ → ℝ → ℝ → ℝ := fun t x u ↦ A t x + B t u + d t
    let L : ℕ → ℝ → ℝ → ℝ := fun _ x u ↦ x ^ 2 + u ^ 2
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let uStar : ℕ → ℝ := fun t ↦ if t = 0 then -3 else if t = 1 then -1 else 0
    let Lx : ℕ → StrongDual ℝ ℝ := fun t ↦
      (2 * PaperLib.Dynamics.stateRollout f 5 uStar t) • ContinuousLinearMap.id ℝ ℝ
    let Lu : ℕ → StrongDual ℝ ℝ := fun t ↦ (2 * uStar t) • ContinuousLinearMap.id ℝ ℝ
    let pT : StrongDual ℝ ℝ :=
      (2 * PaperLib.Dynamics.stateRollout f 5 uStar 2) • ContinuousLinearMap.id ℝ ℝ
    let p := Dynamics.discreteAdjoint Lx A pT 2
    p 2 1 = 2 ∧ p 1 1 = 6 ∧ p 0 1 = 16 ∧
    (∀ t < 2, Lu t + (p (t + 1)).comp (B t) = 0) ∧
    Dynamics.discreteBolzaCost L φ f 5 uStar 2 = 40 ∧
    (∀ u : ℕ → ℝ,
      Dynamics.discreteBolzaCost L φ f 5 uStar 2 ≤
        Dynamics.discreteBolzaCost L φ f 5 u 2) := by
  intro A B d f L φ uStar Lx Lu pT p
  have hx0 : PaperLib.Dynamics.stateRollout f 5 uStar 0 = 5 := rfl
  have hx1 : PaperLib.Dynamics.stateRollout f 5 uStar 1 = 2 := by
    simp [PaperLib.Dynamics.stateRollout_succ, f, A, B, d, uStar]; norm_num
  have hx2 : PaperLib.Dynamics.stateRollout f 5 uStar 2 = 1 := by
    rw [PaperLib.Dynamics.stateRollout_succ, hx1]
    simp [f, A, B, d, uStar]; norm_num
  have hp2 : p 2 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    change Dynamics.discreteAdjoint Lx A pT 2 2 = _
    rw [Dynamics.discreteAdjoint_self]
    simp only [pT, hx2, mul_one]
  have hp1 : p 1 = (6 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    change Dynamics.discreteAdjoint Lx A pT 2 1 = _
    rw [Dynamics.discreteAdjoint_lt Lx A pT (by omega : 1 < 2)]
    change Lx 1 + (p 2).comp (A 1) = _
    rw [hp2]; ext
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, Lx, A, hx1, smul_eq_mul]
    norm_num
  have hp0 : p 0 = (16 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    change Dynamics.discreteAdjoint Lx A pT 2 0 = _
    rw [Dynamics.discreteAdjoint_lt Lx A pT (by omega : 0 < 2)]
    change Lx 0 + (p 1).comp (A 0) = _
    rw [hp1]; ext
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, Lx, A, hx0, smul_eq_mul]
    norm_num
  have hstat : ∀ t < 2, Lu t + (p (t + 1)).comp (B t) = 0 := by
    intro t ht
    interval_cases t
    · rw [hp1]; ext; simp [Lu, B, uStar]; norm_num
    · rw [hp2]; ext; simp [Lu, B, uStar]
  have hcost : Dynamics.discreteBolzaCost L φ f 5 uStar 2 = 40 := by
    simp only [Dynamics.discreteBolzaCost_apply, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, hx0, hx1, hx2, L, φ, uStar]
    norm_num
  have hsq_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := Even.convexOn_pow (by decide : Even 2)
  have hL_conv : ∀ t < 2, ConvexOn ℝ Set.univ (fun z : ℝ × ℝ ↦ L t z.1 z.2) := fun _ _ ↦
    (hsq_conv.comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).add
      (hsq_conv.comp_linearMap (LinearMap.snd ℝ ℝ ℝ))
  have hL_deriv : ∀ t < 2,
      HasFDerivAt (fun z : ℝ × ℝ ↦ L t z.1 z.2) ((Lx t).coprod (Lu t))
        (PaperLib.Dynamics.stateRollout f 5 uStar t, uStar t) := fun t _ ↦ by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2)
        ((Lx t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (PaperLib.Dynamics.stateRollout f 5 uStar t, uStar t) := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * PaperLib.Dynamics.stateRollout f 5 uStar t)
          (PaperLib.Dynamics.stateRollout f 5 uStar t) := by
        simpa using hasDerivAt_pow 2 (PaperLib.Dynamics.stateRollout f 5 uStar t)
      have hcomp := hsq.hasFDerivAt.comp (PaperLib.Dynamics.stateRollout f 5 uStar t, uStar t)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      exact hcomp.congr_fderiv (by ext <;> simp [Lx])
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2)
        ((Lu t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (PaperLib.Dynamics.stateRollout f 5 uStar t, uStar t) := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * uStar t) (uStar t) := by
        simpa using hasDerivAt_pow 2 (uStar t)
      have hcomp := hsq.hasFDerivAt.comp (PaperLib.Dynamics.stateRollout f 5 uStar t, uStar t)
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      exact hcomp.congr_fderiv (by ext <;> simp [Lu])
    exact (h1.add h2).congr_fderiv (by ext <;> simp)
  have hφ_deriv : HasFDerivAt φ pT (PaperLib.Dynamics.stateRollout f 5 uStar 2) := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * PaperLib.Dynamics.stateRollout f 5 uStar 2)
        (PaperLib.Dynamics.stateRollout f 5 uStar 2) := by
      simpa using hasDerivAt_pow 2 (PaperLib.Dynamics.stateRollout f 5 uStar 2)
    exact hsq.hasFDerivAt.congr_fderiv (by ext; simp [pT])
  have hglob := (discretePontryagin_costate_necessary_sufficient_unconstrained
    A B d hL_conv hL_deriv hsq_conv hφ_deriv).mpr hstat
  refine ⟨by simp [hp2], by simp [hp1], by simp [hp0], hstat, hcost, hglob⟩

/-- **Negative non-convex witness**: without convexity of the stage cost, Pontryagin costate
stationarity does not imply local or global optimality (`L(x, u) = -u²`, `φ = 0`, `u* = 0`). -/
theorem discretePontryagin_nonconvex_stationary_not_min_witness :
    let A : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let d : ℕ → ℝ := fun _ ↦ 0
    let f : ℕ → ℝ → ℝ → ℝ := fun t x u ↦ A t x + B t u + d t
    let L : ℕ → ℝ → ℝ → ℝ := fun _ _ u ↦ -(u ^ 2)
    let φ : ℝ → ℝ := fun _ ↦ 0
    let uStar : ℕ → ℝ := fun _ ↦ 0
    let Lx : ℕ → StrongDual ℝ ℝ := fun _ ↦ 0
    let Lu : ℕ → StrongDual ℝ ℝ := fun _ ↦ 0
    let pT : StrongDual ℝ ℝ := 0
    let p := Dynamics.discreteAdjoint Lx A pT 1
    (∀ t < 1, Lu t + (p (t + 1)).comp (B t) = 0) ∧
    (∀ ε : ℝ, ε ≠ 0 →
      Dynamics.discreteBolzaCost L φ f 0 (fun _ ↦ ε) 1 <
        Dynamics.discreteBolzaCost L φ f 0 uStar 1) ∧
    ¬ IsLocalMin (fun v ↦ Dynamics.discreteBolzaCost L φ f 0 (Function.update uStar 0 v) 1) 0 := by
  intro A B d f L φ uStar Lx Lu pT p
  have hstat : ∀ t < 1, Lu t + (p (t + 1)).comp (B t) = 0 := by
    intro t ht; interval_cases t; simp [p, Dynamics.discreteAdjoint_self, Lu, pT]
  have hstrict : ∀ ε : ℝ, ε ≠ 0 →
      Dynamics.discreteBolzaCost L φ f 0 (fun _ ↦ ε) 1 <
        Dynamics.discreteBolzaCost L φ f 0 uStar 1 := fun ε hε ↦ by
    simp only [Dynamics.discreteBolzaCost_apply, Finset.range_one, Finset.sum_singleton,
      L, φ, uStar, add_zero]
    nlinarith [sq_pos_of_ne_zero hε]
  refine ⟨hstat, hstrict, ?_⟩
  intro hloc
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hloc
  obtain ⟨δ, hδ, hle⟩ := hloc
  have hge := hle (show dist (δ / 2) (0 : ℝ) < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  simp only [Dynamics.discreteBolzaCost_apply, Finset.range_one, Finset.sum_singleton,
    Function.update_self, L, φ, uStar, add_zero] at hge
  nlinarith [sq_pos_of_pos (half_pos hδ)]

end Witnesses

end

end Optimization.OptimalControl.LQR
