module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Balanced Truncation $L^2$ Output Error Bound for Continuous-Time LTI Systems

Continuous-time linear time-invariant (LTI) state-space trajectories, balanced realizations,
and Glover--Enns--Antoulas $L^2(0, T)$ output error bounds under balanced truncation:

1. **Continuous-time LTI trajectories**: variation-of-constants state trajectories
   $y(t) = e^{t A} \int_0^t e^{-s A} B u(s)\,ds$, unique ODE characterization
   $y'(t) = A y(t) + B u(t)$, $y(0) = 0$ for continuous inputs, output trajectories
   $y_{\mathrm{out}}(t) = C y(t)$, and unconditional state-space intertwining and similarity
   invariance.
2. **Balanced LTI systems & one-step truncation energy identity**: dual continuous-time
   Lyapunov equations $A \Sigma + \Sigma A^{\mathsf{T}} + B B^{\mathsf{T}} = 0$ and
   $A^{\mathsf{T}} \Sigma + \Sigma A + C^{\mathsf{T}} C = 0$ for $\Sigma = \mathrm{diag}(\sigma)$
   with $\sigma \ge 0$, subsystem preservation under truncation, vanishing of
   zero-Hankel-singular-value state coordinates, differential energy dissipation identity, and the
   one-step $L^2(0, T)$ error bound
   $\|y_{\mathrm{out}} - y_{1,\mathrm{out}}\|_{L^2(0,T)}^2 \le 4 \sigma_m^2 \|u\|_{L^2(0,T)}^2$.
3. **Multi-step balanced truncation $L^2(0, T)$ error bound**: $L^2(0, T)$ norm triangle inequality
   and induction over truncated states yielding
   $\|y_{\mathrm{out}} - y_{r,\mathrm{out}}\|_{L^2(0,T)} \le
   2 \left(\sum_{j=r}^{n-1} \sigma_j\right) \|u\|_{L^2(0,T)}$ for continuous inputs
   (see `PaperLib.NumericalAnalysis.ModelReduction.BalancedTruncation.ControlOperator` for
   the extension to $L^2((0, T); \mathbb{R}^l)$ and bounded linear control-to-output operators).
4. **Concrete 2-state balanced example**: coupled non-symmetric 2-state realization verifying the
   balanced Lyapunov equations, differential energy identity, and one-step $L^2(0, T)$ error bound.

## Main declarations

- **LTI trajectories**: `NumericalAnalysis.ltiState`, `NumericalAnalysis.ltiOutput`,
  `NumericalAnalysis.ltiState_zero`, `NumericalAnalysis.hasDerivAt_ltiState`,
  `NumericalAnalysis.continuous_ltiState`, `NumericalAnalysis.eq_ltiState_of_hasDerivAt`,
  `NumericalAnalysis.ltiOutput_zero`, `NumericalAnalysis.continuous_ltiOutput`,
  `NumericalAnalysis.ltiState_conj`, `NumericalAnalysis.ltiState_conj_equiv`,
  `NumericalAnalysis.ltiOutput_conj`, `NumericalAnalysis.ltiOutput_conj_equiv`,
  `NumericalAnalysis.ltiOutput_similarity`.
- **Balanced LTI systems & one-step bound**: `NumericalAnalysis.IsBalancedLTI`,
  `NumericalAnalysis.truncTopLeft`, `NumericalAnalysis.truncTopInput`,
  `NumericalAnalysis.truncLeftOutput`, `NumericalAnalysis.isBalancedLTI_trunc`,
  `NumericalAnalysis.ltiState_eq_zero_of_sigma_eq_zero`,
  `NumericalAnalysis.balancedTruncEnergy`,
  `NumericalAnalysis.hasDerivAt_balancedTruncEnergy`,
  `NumericalAnalysis.l2Sq_ltiOutput_sub_trunc_le`.
- **Multi-step error bound**: `NumericalAnalysis.ltiL2Norm`,
  `NumericalAnalysis.ltiL2Norm_nonneg`, `NumericalAnalysis.ltiL2Norm_add_le`,
  `NumericalAnalysis.truncLeadingA`, `NumericalAnalysis.truncLeadingB`,
  `NumericalAnalysis.truncLeadingC`, `NumericalAnalysis.l2Norm_ltiOutput_sub_trunc_le`.
- **Concrete 2-state example**: `NumericalAnalysis.balancedWitnessA`,
  `NumericalAnalysis.balancedWitnessB`, `NumericalAnalysis.balancedWitnessC`,
  `NumericalAnalysis.balancedWitnessSigma`, `NumericalAnalysis.isBalancedLTI_witness_fin_two`,
  `NumericalAnalysis.energyIdentity_witness_fin_two`,
  `NumericalAnalysis.l2Norm_ltiOutput_sub_trunc_witness_fin_two`.
-/

@[expose] public section

open Matrix MeasureTheory intervalIntegral NormedSpace
open scoped Matrix InnerProductSpace

namespace NumericalAnalysis

/-! ### 1. Continuous-time LTI state and output trajectories -/

section LTITrajectories

private noncomputable abbrev ltiMatrixCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

/-- Variation-of-constants continuous-time LTI state trajectory
`y(t) = exp (t • A) (∫ s in 0..t, exp (-s • A) (B *ᵥ u s))`, solving `y' = A *ᵥ y + B *ᵥ u`
with `y(0) = 0` for continuous inputs and remaining well-defined for all locally integrable /
$L^2(0, T)$ controls `u : ℝ → Fin l → ℝ`. -/
noncomputable def ltiState {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (u : ℝ → Fin l → ℝ) (t : ℝ) : Fin n → ℝ :=
  exp (t • LinearMap.toContinuousLinearMap A.mulVecLin)
    (∫ s in (0 : ℝ)..t, exp ((-s) • LinearMap.toContinuousLinearMap A.mulVecLin) (B *ᵥ u s))

/-- Definitional expansion of `NumericalAnalysis.ltiState`. -/
theorem ltiState_def {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (u : ℝ → Fin l → ℝ) (t : ℝ) :
    ltiState A B u t =
      exp (t • LinearMap.toContinuousLinearMap A.mulVecLin)
        (∫ s in (0 : ℝ)..t,
          exp ((-s) • LinearMap.toContinuousLinearMap A.mulVecLin) (B *ᵥ u s)) := rfl

/-- Initial state `ltiState A B u 0 = 0`. -/
@[simp, grind =] theorem ltiState_zero {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (u : ℝ → Fin l → ℝ) :
    ltiState A B u 0 = 0 := by
  simp [ltiState]

/-- Differentiability and state equation `HasDerivAt (ltiState A B u) (A *ᵥ y t + B *ᵥ u t) t`
for a continuous input `u`. -/
theorem hasDerivAt_ltiState {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (ltiState A B u) (A *ᵥ ltiState A B u t + B *ᵥ u t) t := by
  let A_clm := ltiMatrixCLM A
  let f : ℝ → Fin n → ℝ := fun s ↦ B *ᵥ u s
  have hf : Continuous f := (ltiMatrixCLM B).continuous.comp hu
  let g : ℝ → Fin n → ℝ := fun s ↦ exp ((-s) • A_clm) (f s)
  have hg : Continuous g :=
    ((differentiable_exp_smul_const ℝ A_clm).continuous.comp continuous_neg).clm_apply hf
  have hinv (z : Fin n → ℝ) : exp (t • A_clm) (exp ((-t) • A_clm) z) = z := by
    rw [← ContinuousLinearMap.exp_add_smul_apply]
    simp
  have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h := (hasDerivAt_exp_smul_const' A_clm t).clm_apply hi
  have hAclm (z : Fin n → ℝ) : A_clm z = A *ᵥ z := rfl
  refine h.congr_deriv ?_
  simp only [ltiState, A_clm, f, g, mul_apply_eq_comp, hinv, hAclm]

/-- Continuity of the LTI state trajectory for a continuous input `u`. -/
theorem continuous_ltiState {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) {u : ℝ → Fin l → ℝ} (hu : Continuous u) :
    Continuous (ltiState A B u) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ltiState A B hu t).continuousAt

/-- Uniqueness of continuous-time LTI state trajectories solving `y' = A *ᵥ y + B *ᵥ u`
with `y 0 = 0`. -/
theorem eq_ltiState_of_hasDerivAt {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) {u : ℝ → Fin l → ℝ} (hu : Continuous u)
    {y : ℝ → Fin n → ℝ} (hy0 : y 0 = 0)
    (hy : ∀ t, HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t) (t : ℝ) :
    y t = ltiState A B u t := by
  let A_clm := ltiMatrixCLM A
  have heq : y = ltiState A B u :=
    ODE_solution_unique_univ (v := fun s z ↦ A_clm z + B *ᵥ u s) (s := fun _ ↦ Set.univ)
      (fun s ↦ lipschitzOnWith_iff_dist_le_mul.2 fun z _ w _ ↦ by
        simpa only [dist_add_right] using A_clm.lipschitzWith.dist_le_mul z w)
      (fun s ↦ ⟨hy s, Set.mem_univ _⟩)
      (fun s ↦ ⟨hasDerivAt_ltiState A B hu s, Set.mem_univ _⟩)
      (hy0.trans (ltiState_zero A B u).symm)
  exact congrFun heq t

/-- Output trajectory `y_out t = C *ᵥ ltiState A B u t` of a continuous-time LTI system. -/
noncomputable def ltiOutput {n l p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (u : ℝ → Fin l → ℝ) (t : ℝ) : Fin p → ℝ :=
  C *ᵥ ltiState A B u t

/-- Definitional expansion of `NumericalAnalysis.ltiOutput`. -/
theorem ltiOutput_def {n l p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (u : ℝ → Fin l → ℝ) (t : ℝ) :
    ltiOutput A B C u t = C *ᵥ ltiState A B u t := rfl

/-- Initial output `ltiOutput A B C u 0 = 0`. -/
@[simp, grind =] theorem ltiOutput_zero {n l p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (u : ℝ → Fin l → ℝ) :
    ltiOutput A B C u 0 = 0 := by
  simp [ltiOutput]

/-- Continuity of the LTI output trajectory for a continuous input `u`. -/
theorem continuous_ltiOutput {n l p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) :
    Continuous (ltiOutput A B C u) :=
  (ltiMatrixCLM C).continuous.comp (continuous_ltiState A B hu)

/-- State intertwining under linear state map `T₁` satisfying `T₁ * A = A_hat * T₁` and
`T₁ * B = B_hat`. -/
theorem ltiState_conj {m n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin l) ℝ} {A_hat : Matrix (Fin m) (Fin m) ℝ}
    {B_hat : Matrix (Fin m) (Fin l) ℝ} (T₁ : Matrix (Fin m) (Fin n) ℝ)
    (hA : T₁ * A = A_hat * T₁) (hB : T₁ * B = B_hat)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ) :
    ltiState A_hat B_hat u t = T₁ *ᵥ ltiState A B u t := by
  symm
  refine eq_ltiState_of_hasDerivAt A_hat B_hat hu
    (y := fun s ↦ T₁ *ᵥ ltiState A B u s) ?_ ?_ t
  · simp
  · intro s
    have hs := (LinearMap.toContinuousLinearMap T₁.mulVecLin).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_ltiState A B hu s)
    change HasDerivAt (fun τ ↦ T₁ *ᵥ ltiState A B u τ)
      (T₁ *ᵥ (A *ᵥ ltiState A B u s + B *ᵥ u s)) s at hs
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hA, hB, ← mulVec_mulVec] at hs
    exact hs

/-- Output invariance under linear state intertwining `T₁ * A = A_hat * T₁`, `T₁ * B = B_hat`,
and `C = C_hat * T₁`. -/
theorem ltiOutput_conj {m n l p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin l) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {A_hat : Matrix (Fin m) (Fin m) ℝ} {B_hat : Matrix (Fin m) (Fin l) ℝ}
    {C_hat : Matrix (Fin p) (Fin m) ℝ} (T₁ : Matrix (Fin m) (Fin n) ℝ)
    (hA : T₁ * A = A_hat * T₁) (hB : T₁ * B = B_hat) (hC : C = C_hat * T₁)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ) :
    ltiOutput A_hat B_hat C_hat u t = ltiOutput A B C u t := by
  rw [ltiOutput_def, ltiOutput_def, ltiState_conj T₁ hA hB hu t, mulVec_mulVec, ← hC]

/-- Output invariance under state-space similarity transformation `(T₁, T₂)` with
`T₂ * T₁ = 1`. -/
theorem ltiOutput_similarity {n l p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin l) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ) (hT : T₂ * T₁ = 1)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ) :
    ltiOutput (T₁ * A * T₂) (T₁ * B) (C * T₂) u t = ltiOutput A B C u t := by
  refine ltiOutput_conj T₁ ?_ rfl ?_ hu t
  · calc
      T₁ * A = T₁ * A * (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [Matrix.mul_one]
      _ = T₁ * A * (T₂ * T₁) := by rw [hT]
      _ = T₁ * A * T₂ * T₁ := by simp only [Matrix.mul_assoc]
  · calc
      C = C * (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [Matrix.mul_one]
      _ = C * (T₂ * T₁) := by rw [hT]
      _ = C * T₂ * T₁ := by rw [Matrix.mul_assoc]

private lemma clm_exp_intertwine {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {A_hat : Matrix (Fin m) (Fin m) ℝ} (T₁ : Matrix (Fin m) (Fin n) ℝ)
    (hA : T₁ * A = A_hat * T₁) (c : ℝ) (z : Fin n → ℝ) :
    T₁ *ᵥ exp (c • ltiMatrixCLM A) z = exp (c • ltiMatrixCLM A_hat) (T₁ *ᵥ z) := by
  let A_clm := ltiMatrixCLM A
  let A_hat_clm := ltiMatrixCLM A_hat
  let T_clm := ltiMatrixCLM T₁
  let y₁ : ℝ → Fin m → ℝ := fun t ↦ T_clm (exp (t • A_clm) z)
  let y₂ : ℝ → Fin m → ℝ := fun t ↦ exp (t • A_hat_clm) (T_clm z)
  have heq : y₁ = y₂ :=
    ODE_solution_unique_univ (v := fun _ w ↦ A_hat_clm w) (s := fun _ ↦ Set.univ)
      (fun _ ↦ lipschitzOnWith_iff_dist_le_mul.2 fun w₁ _ w₂ _ ↦
        A_hat_clm.lipschitzWith.dist_le_mul w₁ w₂)
      (fun t ↦ ⟨by
        have h := T_clm.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_exp_smul_const' A_clm t).clm_apply (hasDerivAt_const t z))
        refine h.congr_deriv ?_
        simp only [mul_apply_eq_comp, map_zero, add_zero, y₁]
        change T₁ *ᵥ (A *ᵥ exp (t • A_clm) z) = A_hat *ᵥ (T₁ *ᵥ exp (t • A_clm) z)
        rw [mulVec_mulVec, hA, ← mulVec_mulVec], Set.mem_univ _⟩)
      (fun t ↦ ⟨by
        have h := (hasDerivAt_exp_smul_const' A_hat_clm t).clm_apply (hasDerivAt_const t (T_clm z))
        refine h.congr_deriv ?_
        simp [y₂], Set.mem_univ _⟩)
      (by change T_clm (exp ((0 : ℝ) • A_clm) z) = exp ((0 : ℝ) • A_hat_clm) (T_clm z); simp)
  exact congrFun heq c

private lemma intervalIntegral_equiv_comm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (f : ℝ → E) (a b : ℝ) :
    (∫ s in a..b, e (f s)) = e (∫ s in a..b, f s) := by
  rw [intervalIntegral, intervalIntegral, map_sub, e.integral_comp_comm, e.integral_comp_comm]

/-- Unconditional state intertwining under invertible linear map `T₁` (`T₁ * T₂ = 1`,
`T₂ * T₁ = 1`, `T₁ * A = A_hat * T₁`, `T₁ * B = B_hat`) for arbitrary inputs `u` and times `t`. -/
theorem ltiState_conj_equiv {n l : ℕ} {A A_hat : Matrix (Fin n) (Fin n) ℝ}
    {B B_hat : Matrix (Fin n) (Fin l) ℝ} (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ)
    (hT₁₂ : T₁ * T₂ = 1) (hT₂₁ : T₂ * T₁ = 1)
    (hA : T₁ * A = A_hat * T₁) (hB : T₁ * B = B_hat)
    (u : ℝ → Fin l → ℝ) (t : ℝ) :
    ltiState A_hat B_hat u t = T₁ *ᵥ ltiState A B u t := by
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toLinearMap := T₁.mulVecLin
        invFun := T₂.mulVecLin
        left_inv := fun v ↦ by simp [mulVec_mulVec, hT₂₁]
        right_inv := fun v ↦ by simp [mulVec_mulVec, hT₁₂] }
  have he (v : Fin n → ℝ) : e v = T₁ *ᵥ v := rfl
  rw [ltiState, ltiState, clm_exp_intertwine T₁ hA t]
  congr 1
  rw [← he, ← intervalIntegral_equiv_comm e]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [he, clm_exp_intertwine T₁ hA (-s), mulVec_mulVec, hB]

/-- Unconditional output invariance under invertible state intertwining (`T₁ * T₂ = 1`,
`T₂ * T₁ = 1`, `T₁ * A = A_hat * T₁`, `T₁ * B = B_hat`, `C = C_hat * T₁`) for arbitrary inputs `u`
and times `t`. -/
theorem ltiOutput_conj_equiv {n l p : ℕ} {A A_hat : Matrix (Fin n) (Fin n) ℝ}
    {B B_hat : Matrix (Fin n) (Fin l) ℝ} {C C_hat : Matrix (Fin p) (Fin n) ℝ}
    (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ) (hT₁₂ : T₁ * T₂ = 1) (hT₂₁ : T₂ * T₁ = 1)
    (hA : T₁ * A = A_hat * T₁) (hB : T₁ * B = B_hat) (hC : C = C_hat * T₁)
    (u : ℝ → Fin l → ℝ) (t : ℝ) :
    ltiOutput A_hat B_hat C_hat u t = ltiOutput A B C u t := by
  rw [ltiOutput, ltiOutput, ltiState_conj_equiv T₁ T₂ hT₁₂ hT₂₁ hA hB u t, mulVec_mulVec, ← hC]

end LTITrajectories

/-! ### 2. Balanced LTI systems & one-step truncation energy identity -/

section BalancedTruncationOneStep

/-- Balanced continuous-time LTI realization: nonnegative Hankel singular values `σ ≥ 0`
and simultaneous controllability and observability Lyapunov equations
`A * diagonal σ + diagonal σ * Aᵀ + B * Bᵀ = 0` and
`Aᵀ * diagonal σ + diagonal σ * A + Cᵀ * C = 0`. -/
def IsBalancedLTI {n l p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (σ : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ σ i) ∧
    (A * diagonal σ + diagonal σ * Aᵀ + B * Bᵀ = 0) ∧
    (Aᵀ * diagonal σ + diagonal σ * A + Cᵀ * C = 0)

@[simp, grind =] theorem isBalancedLTI_iff {n l p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (σ : Fin n → ℝ) :
    IsBalancedLTI A B C σ ↔
      (∀ i, 0 ≤ σ i) ∧
        (A * diagonal σ + diagonal σ * Aᵀ + B * Bᵀ = 0) ∧
        (Aᵀ * diagonal σ + diagonal σ * A + Cᵀ * C = 0) :=
  Iff.rfl

/-- Leading `m × m` principal submatrix of `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`
obtained by truncating the last state coordinate. -/
def truncTopLeft {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A.submatrix Fin.castSucc Fin.castSucc

/-- Definitional expansion of `NumericalAnalysis.truncTopLeft`. -/
theorem truncTopLeft_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    truncTopLeft A = A.submatrix Fin.castSucc Fin.castSucc := rfl

@[simp, grind =] theorem truncTopLeft_apply {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin m) :
    truncTopLeft A i j = A i.castSucc j.castSucc := rfl

/-- Leading `m × l` input submatrix of `B : Matrix (Fin (m + 1)) (Fin l) ℝ`
obtained by truncating the last state coordinate. -/
def truncTopInput {m l : ℕ} (B : Matrix (Fin (m + 1)) (Fin l) ℝ) :
    Matrix (Fin m) (Fin l) ℝ :=
  B.submatrix Fin.castSucc id

/-- Definitional expansion of `NumericalAnalysis.truncTopInput`. -/
theorem truncTopInput_def {m l : ℕ} (B : Matrix (Fin (m + 1)) (Fin l) ℝ) :
    truncTopInput B = B.submatrix Fin.castSucc id := rfl

@[simp, grind =] theorem truncTopInput_apply {m l : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin l) ℝ) (i : Fin m) (j : Fin l) :
    truncTopInput B i j = B i.castSucc j := rfl

/-- Leading `p × m` output submatrix of `C : Matrix (Fin p) (Fin (m + 1)) ℝ`
obtained by truncating the last state coordinate. -/
def truncLeftOutput {m p : ℕ} (C : Matrix (Fin p) (Fin (m + 1)) ℝ) :
    Matrix (Fin p) (Fin m) ℝ :=
  C.submatrix id Fin.castSucc

/-- Definitional expansion of `NumericalAnalysis.truncLeftOutput`. -/
theorem truncLeftOutput_def {m p : ℕ} (C : Matrix (Fin p) (Fin (m + 1)) ℝ) :
    truncLeftOutput C = C.submatrix id Fin.castSucc := rfl

@[simp, grind =] theorem truncLeftOutput_apply {m p : ℕ}
    (C : Matrix (Fin p) (Fin (m + 1)) ℝ) (i : Fin p) (j : Fin m) :
    truncLeftOutput C i j = C i j.castSucc := rfl

private lemma mul_diagonal_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (d : n → ℝ) (i : m) (j : n) :
    (A * diagonal d) i j = A i j * d j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma diagonal_mul_apply {m n : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    (diagonal d * A) i j = d i * A i j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- One-step truncation preserves the balanced LTI Lyapunov equations on `Fin m`. -/
theorem isBalancedLTI_trunc {m l p : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : Matrix (Fin (m + 1)) (Fin l) ℝ} {C : Matrix (Fin p) (Fin (m + 1)) ℝ}
    {σ : Fin (m + 1) → ℝ} (hbal : IsBalancedLTI A B C σ) :
    IsBalancedLTI (truncTopLeft A) (truncTopInput B) (truncLeftOutput C)
      (σ ∘ Fin.castSucc) := by
  rcases hbal with ⟨hσ, hc, ho⟩
  refine ⟨fun i ↦ hσ i.castSucc, ?_, ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun hc i.castSucc) j.castSucc
    simp only [Matrix.add_apply] at hij ⊢
    rw [mul_diagonal_apply, diagonal_mul_apply] at hij ⊢
    simpa [Matrix.mul_apply] using hij
  · ext i j
    have hij := congr_fun (congr_fun ho i.castSucc) j.castSucc
    simp only [Matrix.add_apply] at hij ⊢
    rw [mul_diagonal_apply, diagonal_mul_apply] at hij ⊢
    simpa [Matrix.mul_apply] using hij

private lemma hasDerivAt_coord {n : ℕ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x v t) (i : Fin n) :
    HasDerivAt (fun s ↦ x s i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hx

private lemma hasDerivAt_vec {n : ℕ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (v i) t) :
    HasDerivAt x v t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, x s i • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ))
      (∑ i : Fin n, v i • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hx i).smul_const (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ))
  convert hsum using 1 <;> · ext; simp [Pi.single_apply]

private lemma lyap_diag_zero_entry {n q : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin q) ℝ} {σ : Fin n → ℝ}
    (hlyap : M * diagonal σ + diagonal σ * Mᵀ + N * Nᵀ = 0)
    {i : Fin n} (hσ : σ i = 0) (k : Fin q) :
    N i k = 0 := by
  have hii := congr_fun (congr_fun hlyap i) i
  rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply] at hii
  simp only [Matrix.transpose_apply, Matrix.zero_apply, hσ, mul_zero, zero_mul, add_zero,
    zero_add, Matrix.mul_apply] at hii
  have hsq : N i k * N i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (N i x)).mp hii
      k (Finset.mem_univ k)
  exact mul_self_eq_zero.mp hsq

private lemma lyap_offdiag_zero_entry {n q : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin q) ℝ} {σ : Fin n → ℝ}
    (hlyap : M * diagonal σ + diagonal σ * Mᵀ + N * Nᵀ = 0)
    {i j : Fin n} (hσi : σ i = 0) (hσj : σ j ≠ 0) :
    M i j = 0 := by
  have hij := congr_fun (congr_fun hlyap i) j
  rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply] at hij
  simp only [Matrix.transpose_apply, Matrix.zero_apply, hσi, zero_mul, add_zero,
    Matrix.mul_apply] at hij
  have hN : ∑ x : Fin q, N i x * N j x = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [lyap_diag_zero_entry hlyap hσi x, zero_mul]
  rw [hN, add_zero] at hij
  exact (mul_eq_zero.mp hij).resolve_right hσj

/-- State coordinates with zero Hankel singular value vanish identically along LTI trajectories
starting from `0`. -/
theorem ltiState_eq_zero_of_sigma_eq_zero {n l p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin l) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hbal : IsBalancedLTI A B C σ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ)
    {i : Fin n} (hσ : σ i = 0) :
    ltiState A B u t i = 0 := by
  let y_tilde : ℝ → Fin n → ℝ := fun s q ↦ if σ q = 0 then 0 else ltiState A B u s q
  have hy0 : y_tilde 0 = 0 := by
    ext q
    dsimp only [y_tilde]
    split_ifs <;> simp
  have hy : ∀ s, HasDerivAt y_tilde (A *ᵥ y_tilde s + B *ᵥ u s) s := by
    intro s
    refine hasDerivAt_vec fun q ↦ ?_
    by_cases hq : σ q = 0
    · have hfun : (fun τ ↦ y_tilde τ q) = fun _ ↦ (0 : ℝ) := by
        ext τ; exact ite_eq_left hq
      rw [hfun]
      have hrhs : (A *ᵥ y_tilde s + B *ᵥ u s) q = 0 := by
        simp only [Pi.add_apply, mulVec, dotProduct]
        have h1 : ∑ j : Fin n, A q j * y_tilde s j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            by_cases hj : σ j = 0
            · simp [y_tilde, hj]
            · rw [lyap_offdiag_zero_entry hbal.2.1 hq hj, zero_mul]
        have h2 : ∑ k : Fin l, B q k * u s k = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [lyap_diag_zero_entry hbal.2.1 hq k, zero_mul]
        rw [h1, h2, add_zero]
      rw [hrhs]
      exact hasDerivAt_const s 0
    · have hfun : (fun τ ↦ y_tilde τ q) = fun τ ↦ ltiState A B u τ q := by
        ext τ; exact ite_eq_right hq
      rw [hfun]
      have hrhs : (A *ᵥ y_tilde s + B *ᵥ u s) q = (A *ᵥ ltiState A B u s + B *ᵥ u s) q := by
        simp only [Pi.add_apply, mulVec, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : σ j = 0
        · have hAqj : A q j = 0 := by
            have hT := lyap_offdiag_zero_entry hbal.2.2 hj hq
            simpa using hT
          dsimp only [y_tilde]
          rw [ite_eq_left hj, hAqj, zero_mul, zero_mul]
        · simp [y_tilde, hj]
      rw [hrhs]
      exact hasDerivAt_coord (hasDerivAt_ltiState A B hu s) q
  have heq := congr_fun (eq_ltiState_of_hasDerivAt A B hu hy0 hy t) i
  dsimp only [y_tilde] at heq
  rw [ite_eq_left hσ] at heq
  exact heq.symm

private noncomputable def invDiag {n : ℕ} (σ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if σ i = 0 then 0 else (σ i)⁻¹

private lemma invDiag_nonneg {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (i : Fin n) :
    0 ≤ invDiag σ i := by
  by_cases hi : σ i = 0
  · simp [invDiag, hi]
  · simp [invDiag, hi, inv_nonneg.mpr (hσ i)]

private lemma sigma_mul_invDiag_self {n : ℕ} (σ : Fin n → ℝ) (i : Fin n) :
    (σ i) ^ 2 * invDiag σ i = σ i := by
  by_cases hi : σ i = 0
  · simp [invDiag, hi]
  · simp [invDiag, hi, sq]

private def diagQuad {n : ℕ} (d x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, d i * (x i) ^ 2

private lemma hasDerivAt_diagQuad {n : ℕ} (d : Fin n → ℝ)
    {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ diagQuad d (x s))
      (2 * ∑ i : Fin n, d i * x t i * v i) t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s ↦ d i * (x s i) ^ 2) (2 * (d i * x t i * v i)) t := by
    intro i _
    have hxi : HasDerivAt (fun s ↦ x s i) (v i) t := hasDerivAt_coord hx i
    have hsq : HasDerivAt (fun s ↦ (x s i) ^ 2) (v i * x t i + x t i * v i) t := by
      have hfn : (fun s ↦ (x s i) ^ 2) = (fun s ↦ x s i) * (fun s ↦ x s i) := by
        ext s; exact sq (x s i)
      rw [hfn]
      exact hxi.mul hxi
    convert hsq.const_mul (d i) using 1
    ring
  have hsum := HasDerivAt.fun_sum hterm
  change HasDerivAt (fun s ↦ diagQuad d (x s)) (∑ i : Fin n, 2 * (d i * x t i * v i)) t at hsum
  rw [← Finset.mul_sum] at hsum
  exact hsum

private lemma symm_bilinear_sum {n : ℕ} (K : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    2 * ∑ i : Fin n, ∑ j : Fin n, K i j * x i * x j =
      ∑ i : Fin n, ∑ j : Fin n, (K i j + K j i) * (x i * x j) := by
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, (K i j + K j i) * (x i * x j) =
      (∑ i : Fin n, ∑ j : Fin n, K i j * x i * x j) +
        (∑ i : Fin n, ∑ j : Fin n, K j i * x i * x j) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib]
  rw [hsplit]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, K j i * x i * x j) =
      ∑ i : Fin n, ∑ j : Fin n, K i j * x i * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hswap, two_mul]

private lemma sum_sum_sum_neg_mul_eq_neg_sum_sq {n p : ℕ}
    (M : Fin p → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin p, - (M k i * x i * (M k j * x j))) =
      - ∑ k : Fin p, (∑ i : Fin n, M k i * x i) ^ 2 := by
  have hswap1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin p, - (M k i * x i * (M k j * x j))) =
      ∑ i : Fin n, ∑ k : Fin p, ∑ j : Fin n, - (M k i * x i * (M k j * x j)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hk : ∀ k : Fin p,
      (∑ i : Fin n, ∑ j : Fin n, - (M k i * x i * (M k j * x j))) =
        - (∑ i : Fin n, M k i * x i) ^ 2 := by
    intro k
    have h1 : (∑ i : Fin n, ∑ j : Fin n, - (M k i * x i * (M k j * x j))) =
        ∑ i : Fin n, - ∑ j : Fin n, M k i * x i * (M k j * x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
    rw [h1, Finset.sum_neg_distrib]
    congr 1
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  simp_rw [hk, Finset.sum_neg_distrib]

private lemma balanced_obs_quad_identity {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} {σ : Fin n → ℝ}
    (ho : Aᵀ * diagonal σ + diagonal σ * A + Cᵀ * C = 0) (e : Fin n → ℝ) :
    2 * ∑ i : Fin n, σ i * e i * (A *ᵥ e) i = - ∑ k : Fin p, (C *ᵥ e) k ^ 2 := by
  have h1 : 2 * ∑ i : Fin n, σ i * e i * (A *ᵥ e) i =
      ∑ i : Fin n, ∑ j : Fin n, (σ i * A i j + σ j * A j i) * (e i * e j) := by
    rw [← symm_bilinear_sum (fun i j ↦ σ i * A i j) e]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  have hlyap : ∀ i j : Fin n, σ i * A i j + σ j * A j i = - ∑ k : Fin p, C k i * C k j := by
    intro i j
    have hij := congr_fun (congr_fun ho i) j
    rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply] at hij
    simp only [Matrix.transpose_apply, Matrix.zero_apply, Matrix.mul_apply] at hij
    linarith
  calc
    (∑ i : Fin n, ∑ j : Fin n, (σ i * A i j + σ j * A j i) * (e i * e j))
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin p, - (C k i * e i * (C k j * e j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hlyap i j, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = - ∑ k : Fin p, (C *ᵥ e) k ^ 2 := by
        convert sum_sum_sum_neg_mul_eq_neg_sum_sq C e using 2
        rfl

private lemma balanced_ctrl_quad_identity {n l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin l) ℝ} {σ : Fin n → ℝ}
    (hc : A * diagonal σ + diagonal σ * Aᵀ + B * Bᵀ = 0)
    (s : Fin n → ℝ) (hs0 : ∀ i, σ i = 0 → s i = 0) (u : Fin l → ℝ) :
    2 * ∑ i : Fin n, invDiag σ i * s i * (A *ᵥ s + 2 • (B *ᵥ u)) i =
      - (∑ j : Fin l, (Bᵀ *ᵥ (fun i ↦ invDiag σ i * s i)) j ^ 2) +
        4 * ∑ j : Fin l, (Bᵀ *ᵥ (fun i ↦ invDiag σ i * s i)) j * u j := by
  let w : Fin n → ℝ := fun i ↦ invDiag σ i * s i
  have hsw : ∀ j : Fin n, s j = σ j * w j := by
    intro j
    by_cases hj : σ j = 0
    · simp [w, hj, hs0 j hj]
    · dsimp only [w, invDiag]
      rw [ite_eq_right hj]
      field_simp [hj]
  have hA : 2 * ∑ i : Fin n, w i * (A *ᵥ s) i =
      - ∑ j : Fin l, (Bᵀ *ᵥ w) j ^ 2 := by
    have h1 : 2 * ∑ i : Fin n, w i * (A *ᵥ s) i =
        ∑ i : Fin n, ∑ j : Fin n, (σ j * A i j + σ i * A j i) * (w i * w j) := by
      rw [← symm_bilinear_sum (fun i j ↦ σ j * A i j) w]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsw j]
      ring
    rw [h1]
    have hlyap : ∀ i j : Fin n, σ j * A i j + σ i * A j i = - ∑ k : Fin l, B i k * B j k := by
      intro i j
      have hij := congr_fun (congr_fun hc i) j
      rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply] at hij
      simp only [Matrix.transpose_apply, Matrix.zero_apply, Matrix.mul_apply] at hij
      linarith
    calc
      (∑ i : Fin n, ∑ j : Fin n, (σ j * A i j + σ i * A j i) * (w i * w j))
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin l, - (B i k * w i * (B j k * w j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hlyap i j, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = - ∑ j : Fin l, (Bᵀ *ᵥ w) j ^ 2 := by
          convert sum_sum_sum_neg_mul_eq_neg_sum_sq (fun k i ↦ B i k) w using 2
          rfl
  have hB : 2 * ∑ i : Fin n, w i * (2 • (B *ᵥ u)) i =
      4 * ∑ j : Fin l, (Bᵀ *ᵥ w) j * u j := by
    calc
      2 * ∑ i : Fin n, w i * (2 • (B *ᵥ u)) i
        = ∑ i : Fin n, ∑ j : Fin l, 4 * (B i j * w i * u j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.smul_apply, two_smul, ← two_mul]
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 4 * ∑ j : Fin l, (Bᵀ *ᵥ w) j * u j := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  have hsum : 2 * ∑ i : Fin n, w i * (A *ᵥ s + 2 • (B *ᵥ u)) i =
      (2 * ∑ i : Fin n, w i * (A *ᵥ s) i) + (2 * ∑ i : Fin n, w i * (2 • (B *ᵥ u)) i) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  change 2 * ∑ i : Fin n, w i * (A *ᵥ s + 2 • (B *ᵥ u)) i = _
  rw [hsum, hA, hB]

private lemma hasDerivAt_snoc_ltiState {m l : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (B : Matrix (Fin (m + 1)) (Fin l) ℝ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ) :
    let yhat_ext : ℝ → Fin (m + 1) → ℝ :=
      fun s ↦ Fin.snoc (ltiState (truncTopLeft A) (truncTopInput B) u s) 0
    HasDerivAt yhat_ext
      (A *ᵥ yhat_ext t + B *ᵥ u t -
        Pi.single (Fin.last m) ((A *ᵥ yhat_ext t + B *ᵥ u t) (Fin.last m))) t := by
  intro yhat_ext
  refine hasDerivAt_vec fun q ↦ ?_
  induction q using Fin.lastCases with
  | last =>
    have hfun : (fun s ↦ yhat_ext s (Fin.last m)) = fun _ ↦ (0 : ℝ) := by
      ext s; exact Fin.snoc_last _ _
    rw [hfun]
    simp only [Pi.sub_apply, Pi.single_eq_same, sub_self]
    exact hasDerivAt_const t 0
  | cast i =>
    have hfun : (fun s ↦ yhat_ext s i.castSucc) =
        fun s ↦ ltiState (truncTopLeft A) (truncTopInput B) u s i := by
      ext s; exact Fin.snoc_castSucc _ _ i
    rw [hfun]
    have hi := hasDerivAt_coord
      (hasDerivAt_ltiState (truncTopLeft A) (truncTopInput B) hu t) i
    convert hi using 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
      sub_zero, mulVec, dotProduct, truncTopLeft_apply, truncTopInput_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [yhat_ext, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]

private lemma mulVec_snoc_eq_truncOutput {m p : ℕ}
    (C : Matrix (Fin p) (Fin (m + 1)) ℝ) (z : Fin m → ℝ) :
    C *ᵥ Fin.snoc z (0 : ℝ) = (truncLeftOutput C) *ᵥ z := by
  ext k
  simp only [mulVec, dotProduct, truncLeftOutput_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]

private lemma sum_mul_single_last {m : ℕ} (f : Fin (m + 1) → ℝ) (α : ℝ) :
    (∑ i : Fin (m + 1), f i * (Pi.single (Fin.last m) α : Fin (m + 1) → ℝ) i) =
      f (Fin.last m) * α := by
  have hsingle : ∀ i : Fin (m + 1),
      f i * (Pi.single (Fin.last m) α : Fin (m + 1) → ℝ) i =
        if i = Fin.last m then f (Fin.last m) * α else 0 := by
    intro i
    by_cases hi : i = Fin.last m
    · subst hi; simp
    · simp [hi]
  simp_rw [hsingle, Finset.sum_ite_eq' Finset.univ (Fin.last m),
    ite_eq_left (Finset.mem_univ (Fin.last m))]

/-- Quadratic Lyapunov energy functional `eᵀ Σ e + σ_m² sᵀ Σ⁺ s` for one-step balanced
truncation on `Fin (m + 1)`. -/
noncomputable def balancedTruncEnergy {m : ℕ} (σ : Fin (m + 1) → ℝ)
    (e s : Fin (m + 1) → ℝ) : ℝ :=
  (∑ i : Fin (m + 1), σ i * (e i) ^ 2) +
    (σ (Fin.last m)) ^ 2 *
      (∑ i : Fin (m + 1), (if σ i = 0 then 0 else (σ i)⁻¹) * (s i) ^ 2)

/-- Definitional expansion of `NumericalAnalysis.balancedTruncEnergy`. -/
theorem balancedTruncEnergy_def {m : ℕ} (σ : Fin (m + 1) → ℝ)
    (e s : Fin (m + 1) → ℝ) :
    balancedTruncEnergy σ e s =
      (∑ i : Fin (m + 1), σ i * (e i) ^ 2) +
        (σ (Fin.last m)) ^ 2 *
          (∑ i : Fin (m + 1), (if σ i = 0 then 0 else (σ i)⁻¹) * (s i) ^ 2) := rfl

@[simp, grind =] theorem balancedTruncEnergy_zero {m : ℕ} (σ : Fin (m + 1) → ℝ) :
    balancedTruncEnergy σ 0 0 = 0 := by
  simp [balancedTruncEnergy]

/-- Nonnegativity of `balancedTruncEnergy` when `σ ≥ 0`. -/
theorem balancedTruncEnergy_nonneg {m : ℕ} {σ : Fin (m + 1) → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (e s : Fin (m + 1) → ℝ) :
    0 ≤ balancedTruncEnergy σ e s := by
  refine add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ i) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (invDiag_nonneg hσ i) (sq_nonneg _)))

/-- Exact differential energy dissipation identity for one-step balanced truncation. -/
theorem hasDerivAt_balancedTruncEnergy {m l p : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : Matrix (Fin (m + 1)) (Fin l) ℝ} {C : Matrix (Fin p) (Fin (m + 1)) ℝ}
    {σ : Fin (m + 1) → ℝ} (hbal : IsBalancedLTI A B C σ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ) :
    let y := ltiState A B u
    let yhat_ext : ℝ → Fin (m + 1) → ℝ :=
      fun τ ↦ Fin.snoc (ltiState (truncTopLeft A) (truncTopInput B) u τ) 0
    let e : ℝ → Fin (m + 1) → ℝ := fun τ ↦ y τ - yhat_ext τ
    let s : ℝ → Fin (m + 1) → ℝ := fun τ ↦ y τ + yhat_ext τ
    let w : Fin (m + 1) → ℝ :=
      fun i ↦ (if σ i = 0 then 0 else (σ i)⁻¹) * s t i
    HasDerivAt (fun τ ↦ balancedTruncEnergy σ (e τ) (s τ))
      (- (∑ k : Fin p, (ltiOutput A B C u t k -
           ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) u t k) ^ 2) +
        4 * (σ (Fin.last m)) ^ 2 * (∑ j : Fin l, (u t j) ^ 2) -
        (σ (Fin.last m)) ^ 2 * (∑ j : Fin l, (2 * u t j - (Bᵀ *ᵥ w) j) ^ 2)) t := by
  intro y yhat_ext e s w
  let α : ℝ := (A *ᵥ yhat_ext t + B *ᵥ u t) (Fin.last m)
  have hy := hasDerivAt_ltiState A B hu t
  have hyhat := hasDerivAt_snoc_ltiState A B hu t
  have he : HasDerivAt e (A *ᵥ e t + Pi.single (Fin.last m) α) t := by
    convert hy.sub hyhat using 1
    simp only [e, mulVec_sub]
    abel
  have hs : HasDerivAt s (A *ᵥ s t + 2 • (B *ᵥ u t) - Pi.single (Fin.last m) α) t := by
    convert hy.add hyhat using 1
    simp only [s, mulVec_add, two_smul]
    abel
  have hs0 : ∀ i : Fin (m + 1), σ i = 0 → s t i = 0 := by
    intro i hi
    have hyi : y t i = 0 := ltiState_eq_zero_of_sigma_eq_zero hbal hu t hi
    have hyhati : yhat_ext t i = 0 := by
      induction i using Fin.lastCases with
      | last => exact Fin.snoc_last _ _
      | cast j =>
        dsimp only [yhat_ext]
        rw [Fin.snoc_castSucc]
        exact ltiState_eq_zero_of_sigma_eq_zero (isBalancedLTI_trunc hbal) hu t hi
    simp [s, hyi, hyhati]
  have hd_e : HasDerivAt (fun τ ↦ diagQuad σ (e τ))
      (- (∑ k : Fin p, (C *ᵥ e t) k ^ 2) +
        2 * σ (Fin.last m) * y t (Fin.last m) * α) t := by
    convert hasDerivAt_diagQuad σ he using 1
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_add]
    rw [balanced_obs_quad_identity hbal.2.2 (e t),
      sum_mul_single_last (fun i ↦ σ i * e t i) α]
    have helast : e t (Fin.last m) = y t (Fin.last m) := by
      simp [e, yhat_ext, Fin.snoc_last]
    rw [helast]
    ring
  have hd_s : HasDerivAt (fun τ ↦ (σ (Fin.last m)) ^ 2 * diagQuad (invDiag σ) (s τ))
      ((σ (Fin.last m)) ^ 2 *
          (- (∑ j : Fin l, (Bᵀ *ᵥ w) j ^ 2) + 4 * ∑ j : Fin l, (Bᵀ *ᵥ w) j * u t j) -
        2 * σ (Fin.last m) * y t (Fin.last m) * α) t := by
    convert (hasDerivAt_diagQuad (invDiag σ) hs).const_mul ((σ (Fin.last m)) ^ 2) using 1
    simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_sub]
    rw [balanced_ctrl_quad_identity hbal.2.1 (s t) hs0 (u t),
      sum_mul_single_last (fun i ↦ invDiag σ i * s t i) α]
    have hslast : s t (Fin.last m) = y t (Fin.last m) := by
      simp [s, yhat_ext, Fin.snoc_last]
    rw [hslast]
    have hinv_cancel : (σ (Fin.last m)) ^ 2 * invDiag σ (Fin.last m) = σ (Fin.last m) :=
      sigma_mul_invDiag_self σ (Fin.last m)
    have hterm : (σ (Fin.last m)) ^ 2 * (2 * (invDiag σ (Fin.last m) * y t (Fin.last m) * α)) =
        2 * σ (Fin.last m) * y t (Fin.last m) * α := by
      calc
        (σ (Fin.last m)) ^ 2 * (2 * (invDiag σ (Fin.last m) * y t (Fin.last m) * α))
          = 2 * ((σ (Fin.last m)) ^ 2 * invDiag σ (Fin.last m)) * y t (Fin.last m) * α := by ring
        _ = 2 * σ (Fin.last m) * y t (Fin.last m) * α := by rw [hinv_cancel]
    have hw_eq : w = fun i ↦ invDiag σ i * s t i := rfl
    rw [hterm, hw_eq]
  have hadd : HasDerivAt (fun τ ↦ balancedTruncEnergy σ (e τ) (s τ)) _ t :=
    hd_e.add hd_s
  have hout : C *ᵥ e t =
      ltiOutput A B C u t -
        ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) u t := by
    rw [mulVec_sub]
    congr 1
    rw [mulVec_snoc_eq_truncOutput C]
    rfl
  have hsq : - (∑ j : Fin l, (Bᵀ *ᵥ w) j ^ 2) + 4 * ∑ j : Fin l, (Bᵀ *ᵥ w) j * u t j =
      4 * ∑ j : Fin l, (u t j) ^ 2 - ∑ j : Fin l, (2 * u t j - (Bᵀ *ᵥ w) j) ^ 2 := by
    have hpt : ∀ j : Fin l, - ((Bᵀ *ᵥ w) j ^ 2) + 4 * ((Bᵀ *ᵥ w) j * u t j) =
        4 * (u t j) ^ 2 - (2 * u t j - (Bᵀ *ᵥ w) j) ^ 2 := fun j ↦ by ring
    simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hpt j
  convert hadd using 1
  simp_rw [hout, Pi.sub_apply]
  rw [hsq]
  ring

/-- One-step balanced truncation $L^2(0, T)$ squared output error bound:
`∫ t in 0..T, ‖y_out t - y_trunc_out t‖₂² ≤ 4 * σ (Fin.last m) ^ 2 * ∫ t in 0..T, ‖u t‖₂²`. -/
theorem l2Sq_ltiOutput_sub_trunc_le {m l p : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : Matrix (Fin (m + 1)) (Fin l) ℝ} {C : Matrix (Fin p) (Fin (m + 1)) ℝ}
    {σ : Fin (m + 1) → ℝ} (hbal : IsBalancedLTI A B C σ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, ∑ k : Fin p,
      (ltiOutput A B C u t k -
        ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) u t k) ^ 2) ≤
      4 * (σ (Fin.last m)) ^ 2 * ∫ t in (0 : ℝ)..T, ∑ j : Fin l, (u t j) ^ 2 := by
  let y := ltiState A B u
  let yhat_ext : ℝ → Fin (m + 1) → ℝ :=
    fun τ ↦ Fin.snoc (ltiState (truncTopLeft A) (truncTopInput B) u τ) 0
  let e : ℝ → Fin (m + 1) → ℝ := fun τ ↦ y τ - yhat_ext τ
  let s : ℝ → Fin (m + 1) → ℝ := fun τ ↦ y τ + yhat_ext τ
  let w : ℝ → Fin (m + 1) → ℝ :=
    fun τ i ↦ (if σ i = 0 then 0 else (σ i)⁻¹) * s τ i
  let f_err : ℝ → ℝ := fun t ↦ ∑ k : Fin p, (ltiOutput A B C u t k -
    ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) u t k) ^ 2
  let f_u : ℝ → ℝ := fun t ↦ ∑ j : Fin l, (u t j) ^ 2
  let f_rem : ℝ → ℝ := fun t ↦ ∑ j : Fin l, (2 * u t j - (Bᵀ *ᵥ w t) j) ^ 2
  have hy_cont : Continuous y := continuous_ltiState A B hu
  have hyhat_cont : Continuous yhat_ext := by
    refine continuous_pi fun q ↦ ?_
    induction q using Fin.lastCases with
    | last =>
      have hconst : (fun τ ↦ yhat_ext τ (Fin.last m)) = fun _ ↦ (0 : ℝ) := by
        ext τ; exact Fin.snoc_last _ _
      rw [hconst]
      exact continuous_const
    | cast i =>
      have hcast : (fun τ ↦ yhat_ext τ i.castSucc) =
          fun τ ↦ ltiState (truncTopLeft A) (truncTopInput B) u τ i := by
        ext τ; exact Fin.snoc_castSucc _ _ i
      rw [hcast]
      exact (continuous_apply i).comp (continuous_ltiState (truncTopLeft A) (truncTopInput B) hu)
  have hs_cont : Continuous s := hy_cont.add hyhat_cont
  have hw_cont : Continuous w :=
    continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp hs_cont)
  have herr_cont : Continuous f_err := by
    have hy1 := continuous_ltiOutput A B C hu
    have hy2 := continuous_ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) hu
    fun_prop
  have hu_cont : Continuous f_u := by fun_prop
  have hrem_cont : Continuous f_rem := by
    have hBw : Continuous (fun t ↦ Bᵀ *ᵥ w t) :=
      (LinearMap.toContinuousLinearMap Bᵀ.mulVecLin).continuous.comp hw_cont
    fun_prop
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun τ ↦ balancedTruncEnergy σ (e τ) (s τ))
        (- f_err t + 4 * (σ (Fin.last m)) ^ 2 * f_u t -
          (σ (Fin.last m)) ^ 2 * f_rem t) t :=
    fun t _ ↦ hasDerivAt_balancedTruncEnergy hbal hu t
  have hint : IntervalIntegrable
      (fun t ↦ - f_err t + 4 * (σ (Fin.last m)) ^ 2 * f_u t -
        (σ (Fin.last m)) ^ 2 * f_rem t) volume 0 T :=
    ((herr_cont.neg.add (continuous_const.mul hu_cont)).sub
      (continuous_const.mul hrem_cont)).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint1 : IntervalIntegrable
      (fun t ↦ - f_err t + 4 * (σ (Fin.last m)) ^ 2 * f_u t) volume 0 T :=
    (herr_cont.neg.add (continuous_const.mul hu_cont)).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable
      (fun t ↦ (σ (Fin.last m)) ^ 2 * f_rem t) volume 0 T :=
    (continuous_const.mul hrem_cont).intervalIntegrable 0 T
  have hint3 : IntervalIntegrable (fun t ↦ - f_err t) volume 0 T :=
    herr_cont.neg.intervalIntegrable 0 T
  have hint4 : IntervalIntegrable
      (fun t ↦ 4 * (σ (Fin.last m)) ^ 2 * f_u t) volume 0 T :=
    (continuous_const.mul hu_cont).intervalIntegrable 0 T
  have hsub := intervalIntegral.integral_sub hint1 hint2
  have hadd := intervalIntegral.integral_add hint3 hint4
  have hneg := intervalIntegral.integral_neg (μ := volume) (f := f_err) (a := (0 : ℝ)) (b := T)
  have hmul1 : (∫ t in (0 : ℝ)..T, 4 * (σ (Fin.last m)) ^ 2 * f_u t) =
      4 * (σ (Fin.last m)) ^ 2 * ∫ t in (0 : ℝ)..T, f_u t := by
    rw [intervalIntegral.integral_const_mul]
  have hmul2 : (∫ t in (0 : ℝ)..T, (σ (Fin.last m)) ^ 2 * f_rem t) =
      (σ (Fin.last m)) ^ 2 * ∫ t in (0 : ℝ)..T, f_rem t := by
    rw [intervalIntegral.integral_const_mul]
  change (∫ t in (0 : ℝ)..T, (- f_err t + 4 * (σ (Fin.last m)) ^ 2 * f_u t) -
      (σ (Fin.last m)) ^ 2 * f_rem t) = _ at hftc
  rw [hsub, hadd, hneg, hmul1, hmul2] at hftc
  have hV0 : balancedTruncEnergy σ (e 0) (s 0) = 0 := by
    have he0 : e 0 = 0 := by
      ext q
      induction q using Fin.lastCases <;> simp [e, y, yhat_ext]
    have hs0 : s 0 = 0 := by
      ext q
      induction q using Fin.lastCases <;> simp [s, y, yhat_ext]
    rw [he0, hs0, balancedTruncEnergy_zero]
  have hVT : 0 ≤ balancedTruncEnergy σ (e T) (s T) :=
    balancedTruncEnergy_nonneg hbal.1 (e T) (s T)
  have hIrem : 0 ≤ ∫ t in (0 : ℝ)..T, f_rem t :=
    intervalIntegral.integral_nonneg hT fun t _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hrem_nonneg : 0 ≤ (σ (Fin.last m)) ^ 2 * ∫ t in (0 : ℝ)..T, f_rem t :=
    mul_nonneg (sq_nonneg _) hIrem
  change (∫ t in (0 : ℝ)..T, f_err t) ≤
    4 * (σ (Fin.last m)) ^ 2 * ∫ t in (0 : ℝ)..T, f_u t
  linarith

end BalancedTruncationOneStep

/-! ### 3. Multi-step Glover--Enns--Antoulas $L^2(0, T)$ error bound -/

section MultiStepErrorBound

/-- Finite-horizon `L²(0, T)` Euclidean norm of a vector-valued signal `f : ℝ → Fin q → ℝ`. -/
noncomputable def ltiL2Norm {q : ℕ} (T : ℝ) (f : ℝ → Fin q → ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, ∑ k : Fin q, (f t k) ^ 2)

/-- Definitional expansion of `NumericalAnalysis.ltiL2Norm`. -/
theorem ltiL2Norm_def {q : ℕ} (T : ℝ) (f : ℝ → Fin q → ℝ) :
    ltiL2Norm T f = Real.sqrt (∫ t in (0 : ℝ)..T, ∑ k : Fin q, (f t k) ^ 2) := rfl

/-- Nonnegativity of `ltiL2Norm`. -/
theorem ltiL2Norm_nonneg {q : ℕ} (T : ℝ) (f : ℝ → Fin q → ℝ) :
    0 ≤ ltiL2Norm T f :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem ltiL2Norm_zero {q : ℕ} (T : ℝ) :
    ltiL2Norm T (0 : ℝ → Fin q → ℝ) = 0 := by
  simp [ltiL2Norm]

private lemma continuous_sum_sq {q : ℕ} {f : ℝ → Fin q → ℝ} (hf : Continuous f) :
    Continuous (fun t ↦ ∑ k : Fin q, (f t k) ^ 2) := by
  fun_prop

private lemma continuous_sum_mul {q : ℕ} {f g : ℝ → Fin q → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ ∑ k : Fin q, f t k * g t k) := by
  fun_prop

private lemma integral_quad_expand {q : ℕ} {T : ℝ}
    {f g : ℝ → Fin q → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    (∫ t in (0 : ℝ)..T, ∑ k : Fin q, (c * f t k + g t k) ^ 2) =
      c ^ 2 * (∫ t in (0 : ℝ)..T, ∑ k : Fin q, (f t k) ^ 2) +
        2 * c * (∫ t in (0 : ℝ)..T, ∑ k : Fin q, f t k * g t k) +
        (∫ t in (0 : ℝ)..T, ∑ k : Fin q, (g t k) ^ 2) := by
  have hexp : (fun t ↦ ∑ k : Fin q, (c * f t k + g t k) ^ 2) =
      fun t ↦ (c ^ 2 * (∑ k : Fin q, (f t k) ^ 2) +
        2 * c * (∑ k : Fin q, f t k * g t k)) + (∑ k : Fin q, (g t k) ^ 2) := by
    ext t
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]
  have hint1 : IntervalIntegrable
      (fun t ↦ c ^ 2 * (∑ k : Fin q, (f t k) ^ 2) + 2 * c * (∑ k : Fin q, f t k * g t k))
      volume 0 T :=
    ((continuous_const.mul (continuous_sum_sq hf)).add
      (continuous_const.mul (continuous_sum_mul hf hg))).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t ↦ ∑ k : Fin q, (g t k) ^ 2) volume 0 T :=
    (continuous_sum_sq hg).intervalIntegrable 0 T
  have hint3 : IntervalIntegrable (fun t ↦ c ^ 2 * (∑ k : Fin q, (f t k) ^ 2)) volume 0 T :=
    (continuous_const.mul (continuous_sum_sq hf)).intervalIntegrable 0 T
  have hint4 : IntervalIntegrable (fun t ↦ 2 * c * (∑ k : Fin q, f t k * g t k)) volume 0 T :=
    (continuous_const.mul (continuous_sum_mul hf hg)).intervalIntegrable 0 T
  have h1 := intervalIntegral.integral_add hint1 hint2
  have h2 := intervalIntegral.integral_add hint3 hint4
  have hm1 : (∫ t in (0 : ℝ)..T, c ^ 2 * ∑ k : Fin q, (f t k) ^ 2) =
      c ^ 2 * ∫ t in (0 : ℝ)..T, ∑ k : Fin q, (f t k) ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
  have hm2 : (∫ t in (0 : ℝ)..T, 2 * c * ∑ k : Fin q, f t k * g t k) =
      2 * c * ∫ t in (0 : ℝ)..T, ∑ k : Fin q, f t k * g t k := by
    rw [intervalIntegral.integral_const_mul]
  change (∫ t in (0 : ℝ)..T,
      (c ^ 2 * (∑ k : Fin q, (f t k) ^ 2) + 2 * c * (∑ k : Fin q, f t k * g t k)) +
        (∑ k : Fin q, (g t k) ^ 2)) = _
  rw [h1, h2, hm1, hm2]

private lemma integral_cauchy_schwarz {q : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → Fin q → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..T, ∑ k : Fin q, f t k * g t k) ^ 2 ≤
      (∫ t in (0 : ℝ)..T, ∑ k : Fin q, (f t k) ^ 2) *
        (∫ t in (0 : ℝ)..T, ∑ k : Fin q, (g t k) ^ 2) := by
  let A₀ : ℝ := ∫ t in (0 : ℝ)..T, ∑ k : Fin q, (f t k) ^ 2
  let B₀ : ℝ := ∫ t in (0 : ℝ)..T, ∑ k : Fin q, f t k * g t k
  let C₀ : ℝ := ∫ t in (0 : ℝ)..T, ∑ k : Fin q, (g t k) ^ 2
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A₀ + 2 * c * B₀ + C₀ := by
    intro c
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ∑ k : Fin q, (c * f t k + g t k) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    rw [integral_quad_expand hf hg c] at hnonneg
    exact hnonneg
  change B₀ ^ 2 ≤ A₀ * C₀
  by_cases hA : A₀ = 0
  · by_cases hB : B₀ = 0
    · rw [hA, hB]
      norm_num
    · have hneg := hquad (-(C₀ + 1) / (2 * B₀))
      rw [hA, mul_zero, zero_add] at hneg
      have hcalc : 2 * (-(C₀ + 1) / (2 * B₀)) * B₀ + C₀ = -1 := by
        field_simp [hB]
        ring
      linarith
  · have hA_pos : 0 < A₀ :=
      lt_of_le_of_ne (intervalIntegral.integral_nonneg hT fun t _ ↦
        Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Ne.symm hA)
    have hmin := hquad (-B₀ / A₀)
    have hcalc : (-B₀ / A₀) ^ 2 * A₀ + 2 * (-B₀ / A₀) * B₀ + C₀ = C₀ - B₀ ^ 2 / A₀ := by
      field_simp [hA]
      ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hA_pos] at hmin
    linarith

/-- Triangle inequality for `ltiL2Norm` on `[0, T]` (`0 ≤ T`). -/
theorem ltiL2Norm_add_le {q : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → Fin q → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ltiL2Norm T (fun t ↦ f t + g t) ≤ ltiL2Norm T f + ltiL2Norm T g := by
  let A₀ : ℝ := ∫ t in (0 : ℝ)..T, ∑ k : Fin q, (f t k) ^ 2
  let B₀ : ℝ := ∫ t in (0 : ℝ)..T, ∑ k : Fin q, f t k * g t k
  let C₀ : ℝ := ∫ t in (0 : ℝ)..T, ∑ k : Fin q, (g t k) ^ 2
  have hA_nonneg : 0 ≤ A₀ :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hC_nonneg : 0 ≤ C₀ :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hcs : B₀ ^ 2 ≤ A₀ * C₀ := integral_cauchy_schwarz hT hf hg
  have hB_le : B₀ ≤ Real.sqrt A₀ * Real.sqrt C₀ := by
    have hsq_le : B₀ ^ 2 ≤ (Real.sqrt A₀ * Real.sqrt C₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_nonneg, Real.sq_sqrt hC_nonneg]
      exact hcs
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : (∫ t in (0 : ℝ)..T, ∑ k : Fin q, ((f t + g t) k) ^ 2) = A₀ + 2 * B₀ + C₀ := by
    simpa [one_mul, one_pow] using integral_quad_expand hf hg 1
  rw [ltiL2Norm_def, ltiL2Norm_def, ltiL2Norm_def, hexp]
  have hbound : A₀ + 2 * B₀ + C₀ ≤ (Real.sqrt A₀ + Real.sqrt C₀) ^ 2 := by
    have hsq_id : (Real.sqrt A₀ + Real.sqrt C₀) ^ 2 =
        A₀ + 2 * (Real.sqrt A₀ * Real.sqrt C₀) + C₀ := by
      rw [add_sq, Real.sq_sqrt hA_nonneg, Real.sq_sqrt hC_nonneg]
      ring
    linarith
  calc
    Real.sqrt (A₀ + 2 * B₀ + C₀)
      ≤ Real.sqrt ((Real.sqrt A₀ + Real.sqrt C₀) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = Real.sqrt A₀ + Real.sqrt C₀ :=
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Leading `r × r` state matrix of a reduced-order truncation (`r ≤ n`). -/
def truncLeadingA {n : ℕ} (r : ℕ) (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  A.submatrix (Fin.castLE hr) (Fin.castLE hr)

/-- Definitional expansion of `NumericalAnalysis.truncLeadingA`. -/
theorem truncLeadingA_def {n : ℕ} (r : ℕ) (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    truncLeadingA r hr A = A.submatrix (Fin.castLE hr) (Fin.castLE hr) := rfl

@[simp, grind =] theorem truncLeadingA_apply {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin r) :
    truncLeadingA r hr A i j = A (Fin.castLE hr i) (Fin.castLE hr j) := rfl

/-- Leading `r × l` input matrix of a reduced-order truncation (`r ≤ n`). -/
def truncLeadingB {n l : ℕ} (r : ℕ) (hr : r ≤ n) (B : Matrix (Fin n) (Fin l) ℝ) :
    Matrix (Fin r) (Fin l) ℝ :=
  B.submatrix (Fin.castLE hr) id

/-- Definitional expansion of `NumericalAnalysis.truncLeadingB`. -/
theorem truncLeadingB_def {n l : ℕ} (r : ℕ) (hr : r ≤ n) (B : Matrix (Fin n) (Fin l) ℝ) :
    truncLeadingB r hr B = B.submatrix (Fin.castLE hr) id := rfl

@[simp, grind =] theorem truncLeadingB_apply {n l : ℕ} (r : ℕ) (hr : r ≤ n)
    (B : Matrix (Fin n) (Fin l) ℝ) (i : Fin r) (j : Fin l) :
    truncLeadingB r hr B i j = B (Fin.castLE hr i) j := rfl

/-- Leading `p × r` output matrix of a reduced-order truncation (`r ≤ n`). -/
def truncLeadingC {n p : ℕ} (r : ℕ) (hr : r ≤ n) (C : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin r) ℝ :=
  C.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `NumericalAnalysis.truncLeadingC`. -/
theorem truncLeadingC_def {n p : ℕ} (r : ℕ) (hr : r ≤ n) (C : Matrix (Fin p) (Fin n) ℝ) :
    truncLeadingC r hr C = C.submatrix id (Fin.castLE hr) := rfl

@[simp, grind =] theorem truncLeadingC_apply {n p : ℕ} (r : ℕ) (hr : r ≤ n)
    (C : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin r) :
    truncLeadingC r hr C i j = C i (Fin.castLE hr j) := rfl

private lemma l2Norm_ltiOutput_sub_oneStep_le {m l p : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {B : Matrix (Fin (m + 1)) (Fin l) ℝ} {C : Matrix (Fin p) (Fin (m + 1)) ℝ}
    {σ : Fin (m + 1) → ℝ} (hbal : IsBalancedLTI A B C σ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) {T : ℝ} (hT : 0 ≤ T) :
    ltiL2Norm T (fun t ↦ ltiOutput A B C u t -
      ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) u t) ≤
      2 * σ (Fin.last m) * ltiL2Norm T u := by
  have hsq := l2Sq_ltiOutput_sub_trunc_le hbal hu hT
  have hsq' : (∫ t in (0 : ℝ)..T, ∑ k : Fin p,
      (ltiOutput A B C u t k -
        ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) u t k) ^ 2) ≤
      (2 * σ (Fin.last m)) ^ 2 * ∫ t in (0 : ℝ)..T, ∑ j : Fin l, (u t j) ^ 2 := by
    convert hsq using 2
    ring
  rw [ltiL2Norm_def, ltiL2Norm_def]
  have h2σ : 0 ≤ 2 * σ (Fin.last m) := mul_nonneg (by norm_num) (hbal.1 (Fin.last m))
  calc
    Real.sqrt (∫ t in (0 : ℝ)..T, ∑ k : Fin p,
        (ltiOutput A B C u t k -
          ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) u t k) ^ 2)
      ≤ Real.sqrt ((2 * σ (Fin.last m)) ^ 2 *
          ∫ t in (0 : ℝ)..T, ∑ j : Fin l, (u t j) ^ 2) := Real.sqrt_le_sqrt hsq'
    _ = Real.sqrt ((2 * σ (Fin.last m)) ^ 2) *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ j : Fin l, (u t j) ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = 2 * σ (Fin.last m) *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ j : Fin l, (u t j) ^ 2) := by
        rw [Real.sqrt_sq h2σ]

private lemma l2Norm_ltiOutput_sub_truncLeading_aux :
    ∀ (d : ℕ) {n l p r : ℕ} (hr : r ≤ n) (_hd : n - r = d)
      (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ)
      (_hbal : IsBalancedLTI A B C σ) {u : ℝ → Fin l → ℝ} (_hu : Continuous u)
      {T : ℝ} (_hT : 0 ≤ T),
      ltiL2Norm T (fun t ↦ ltiOutput A B C u t -
        ltiOutput (truncLeadingA r hr A) (truncLeadingB r hr B)
          (truncLeadingC r hr C) u t) ≤
        2 * (∑ j : Fin (n - r), σ ⟨r + j.1, by omega⟩) * ltiL2Norm T u
  | 0, n, l, p, r, hr, hd, A, B, C, σ, hbal, u, hu, T, hT => by
    obtain rfl : r = n := by omega
    have hA : truncLeadingA r hr A = A := rfl
    have hB : truncLeadingB r hr B = B := rfl
    have hC : truncLeadingC r hr C = C := rfl
    rw [hA, hB, hC]
    simp only [sub_self]
    change ltiL2Norm T (0 : ℝ → Fin p → ℝ) ≤ _
    rw [ltiL2Norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ ↦ hbal.1 _)) (ltiL2Norm_nonneg T u)
  | d + 1, n, l, p, r, hr, hd, A, B, C, σ, hbal, u, hu, T, hT => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hrm : r ≤ m := by omega
    have hdm : m - r = d := by omega
    have hA_eq : truncLeadingA r hr A = truncLeadingA r hrm (truncTopLeft A) := rfl
    have hB_eq : truncLeadingB r hr B = truncLeadingB r hrm (truncTopInput B) := rfl
    have hC_eq : truncLeadingC r hr C = truncLeadingC r hrm (truncLeftOutput C) := rfl
    rw [hA_eq, hB_eq, hC_eq]
    let y_full := ltiOutput A B C u
    let y_one := ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) u
    let y_red := ltiOutput (truncLeadingA r hrm (truncTopLeft A))
      (truncLeadingB r hrm (truncTopInput B)) (truncLeadingC r hrm (truncLeftOutput C)) u
    have htri : ltiL2Norm T (fun t ↦ y_full t - y_red t) ≤
        ltiL2Norm T (fun t ↦ y_full t - y_one t) +
          ltiL2Norm T (fun t ↦ y_one t - y_red t) := by
      have hsplit : (fun t ↦ y_full t - y_red t) =
          fun t ↦ (y_full t - y_one t) + (y_one t - y_red t) := by
        ext t k
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      rw [hsplit]
      exact ltiL2Norm_add_le hT
        ((continuous_ltiOutput A B C hu).sub
          (continuous_ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) hu))
        ((continuous_ltiOutput (truncTopLeft A) (truncTopInput B) (truncLeftOutput C) hu).sub
          (continuous_ltiOutput (truncLeadingA r hrm (truncTopLeft A))
            (truncLeadingB r hrm (truncTopInput B))
            (truncLeadingC r hrm (truncLeftOutput C)) hu))
    have hstep : ltiL2Norm T (fun t ↦ y_full t - y_one t) ≤
        2 * σ (Fin.last m) * ltiL2Norm T u :=
      l2Norm_ltiOutput_sub_oneStep_le hbal hu hT
    have hih : ltiL2Norm T (fun t ↦ y_one t - y_red t) ≤
        2 * (∑ j : Fin (m - r), (σ ∘ Fin.castSucc) ⟨r + j.1, by omega⟩) * ltiL2Norm T u :=
      l2Norm_ltiOutput_sub_truncLeading_aux d hrm hdm
        (truncTopLeft A) (truncTopInput B) (truncLeftOutput C)
        (σ ∘ Fin.castSucc) (isBalancedLTI_trunc hbal) hu hT
    have hsum_eq : (∑ j : Fin (m + 1 - r), σ ⟨r + j.1, by omega⟩) =
        σ (Fin.last m) + ∑ j : Fin (m - r), (σ ∘ Fin.castSucc) ⟨r + j.1, by omega⟩ := by
      let σ_nat : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then σ ⟨k, hk⟩ else 0
      have hlhs : (∑ j : Fin (m + 1 - r), σ ⟨r + j.1, by omega⟩) =
          ∑ j ∈ Finset.range (m + 1 - r), σ_nat (r + j) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ σ_nat (r + j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [σ_nat]
        rw [dite_eq_left (by omega : r + j.1 < m + 1)]
      have hrhs : (∑ j : Fin (m - r), (σ ∘ Fin.castSucc) ⟨r + j.1, by omega⟩) =
          ∑ j ∈ Finset.range (m - r), σ_nat (r + j) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ σ_nat (r + j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt : r + j.1 < m + 1 := by omega
        change σ ⟨r + j.1, hlt⟩ = σ_nat (r + j.1)
        dsimp only [σ_nat]
        rw [dite_eq_left hlt]
      have hlast : σ (Fin.last m) = σ_nat (r + (m - r)) := by
        have hlt : r + (m - r) < m + 1 := by omega
        have heq : Fin.last m = ⟨r + (m - r), hlt⟩ := by
          ext; simp only [Fin.val_last]; omega
        rw [heq]
        dsimp only [σ_nat]
        rw [dite_eq_left hlt]
      rw [hlhs, hrhs, hlast, show m + 1 - r = (m - r) + 1 from by omega,
        Finset.sum_range_succ, add_comm]
    calc
      ltiL2Norm T (fun t ↦ y_full t - y_red t)
        ≤ ltiL2Norm T (fun t ↦ y_full t - y_one t) +
            ltiL2Norm T (fun t ↦ y_one t - y_red t) := htri
      _ ≤ 2 * σ (Fin.last m) * ltiL2Norm T u +
            2 * (∑ j : Fin (m - r), (σ ∘ Fin.castSucc) ⟨r + j.1, by omega⟩) *
              ltiL2Norm T u := add_le_add hstep hih
      _ = 2 * (σ (Fin.last m) +
            ∑ j : Fin (m - r), (σ ∘ Fin.castSucc) ⟨r + j.1, by omega⟩) *
            ltiL2Norm T u := by ring
      _ = 2 * (∑ j : Fin (m + 1 - r), σ ⟨r + j.1, by omega⟩) * ltiL2Norm T u := by
          rw [← hsum_eq]

/-- Glover--Enns--Antoulas balanced truncation $L^2(0, T)$ output error bound:
for any balanced LTI realization `(A, B, C, σ)` of order `n` and any truncation order `r ≤ n`,
`ltiL2Norm T (y_out - y_trunc_out) ≤ 2 * (∑ j : Fin (n - r), σ ⟨r + j.1, _⟩) * ltiL2Norm T u`. -/
theorem l2Norm_ltiOutput_sub_trunc_le {n l p : ℕ} (r : ℕ) (hr : r ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin l) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {σ : Fin n → ℝ} (hbal : IsBalancedLTI A B C σ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) {T : ℝ} (hT : 0 ≤ T) :
    ltiL2Norm T (fun t ↦ ltiOutput A B C u t -
      ltiOutput (truncLeadingA r hr A) (truncLeadingB r hr B)
        (truncLeadingC r hr C) u t) ≤
      2 * (∑ j : Fin (n - r), σ ⟨r + j.1, by omega⟩) * ltiL2Norm T u :=
  l2Norm_ltiOutput_sub_truncLeading_aux (n - r) hr rfl A B C σ hbal hu hT

end MultiStepErrorBound

/-! ### 4. Concrete `Fin 2` witness -/

section ConcreteWitness

/-- Coupled 2-state matrix `A` for a concrete balanced realization. -/
noncomputable def balancedWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 2
    | 1, 0 => -2
    | _, _ => -(1 / 2 : ℝ)

/-- Input matrix `B` for the concrete 2-state balanced realization. -/
def balancedWitnessB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 0 then 2 else 1

/-- Output matrix `C` for the concrete 2-state balanced realization. -/
def balancedWitnessC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 2 else -1

/-- Hankel singular values `σ = ![2, 1]` for the concrete 2-state balanced realization. -/
def balancedWitnessSigma : Fin 2 → ℝ :=
  fun i ↦ if i.1 = 0 then 2 else 1

/-- Verification that `(balancedWitnessA, balancedWitnessB, balancedWitnessC,
balancedWitnessSigma)` satisfies `IsBalancedLTI`. -/
theorem isBalancedLTI_witness_fin_two :
    IsBalancedLTI balancedWitnessA balancedWitnessB balancedWitnessC balancedWitnessSigma := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [balancedWitnessSigma]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [balancedWitnessA, balancedWitnessB, balancedWitnessSigma, Function.swap,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [balancedWitnessA, balancedWitnessC, balancedWitnessSigma, Function.swap,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

/-- Differential energy dissipation identity on the 2-state balanced witness truncated to
1 state. -/
theorem energyIdentity_witness_fin_two {u : ℝ → Fin 1 → ℝ} (hu : Continuous u) (t : ℝ) :
    let y := ltiState balancedWitnessA balancedWitnessB u
    let yhat_ext : ℝ → Fin 2 → ℝ :=
      fun τ ↦ Fin.snoc (ltiState (truncTopLeft balancedWitnessA)
        (truncTopInput balancedWitnessB) u τ) 0
    let e : ℝ → Fin 2 → ℝ := fun τ ↦ y τ - yhat_ext τ
    let s : ℝ → Fin 2 → ℝ := fun τ ↦ y τ + yhat_ext τ
    let w : Fin 2 → ℝ :=
      fun i ↦ (if balancedWitnessSigma i = 0 then 0
        else (balancedWitnessSigma i)⁻¹) * s t i
    HasDerivAt (fun τ ↦ balancedTruncEnergy balancedWitnessSigma (e τ) (s τ))
      (- (∑ k : Fin 1,
          (ltiOutput balancedWitnessA balancedWitnessB balancedWitnessC u t k -
            ltiOutput (truncTopLeft balancedWitnessA) (truncTopInput balancedWitnessB)
              (truncLeftOutput balancedWitnessC) u t k) ^ 2) +
        4 * (∑ j : Fin 1, (u t j) ^ 2) -
        (∑ j : Fin 1, (2 * u t j - (balancedWitnessBᵀ *ᵥ w) j) ^ 2)) t := by
  have h := hasDerivAt_balancedTruncEnergy isBalancedLTI_witness_fin_two hu t
  have hsig : balancedWitnessSigma (Fin.last 1) = 1 := rfl
  simpa only [hsig, one_pow, mul_one, one_mul] using h

/-- Concrete $L^2(0, T)$ error bound on the 2-state balanced witness truncated to 1 state:
`ltiL2Norm T (y_out - y_trunc_out) ≤ 2 * ltiL2Norm T u`. -/
theorem l2Norm_ltiOutput_sub_trunc_witness_fin_two {u : ℝ → Fin 1 → ℝ}
    (hu : Continuous u) {T : ℝ} (hT : 0 ≤ T) :
    ltiL2Norm T (fun t ↦ ltiOutput balancedWitnessA balancedWitnessB balancedWitnessC u t -
      ltiOutput (truncTopLeft balancedWitnessA) (truncTopInput balancedWitnessB)
        (truncLeftOutput balancedWitnessC) u t) ≤
      2 * ltiL2Norm T u := by
  have h := l2Norm_ltiOutput_sub_trunc_le 1 (by decide : 1 ≤ 2)
    isBalancedLTI_witness_fin_two hu hT
  have htruncA : truncLeadingA 1 (by decide : 1 ≤ 2) balancedWitnessA =
      truncTopLeft balancedWitnessA := rfl
  have htruncB : truncLeadingB 1 (by decide : 1 ≤ 2) balancedWitnessB =
      truncTopInput balancedWitnessB := rfl
  have htruncC : truncLeadingC 1 (by decide : 1 ≤ 2) balancedWitnessC =
      truncLeftOutput balancedWitnessC := rfl
  have hsum : (∑ j : Fin (2 - 1), balancedWitnessSigma ⟨1 + j.1, by omega⟩) = 1 := by
    simp [balancedWitnessSigma]
  rw [htruncA, htruncB, htruncC, hsum, mul_one] at h
  exact h

end ConcreteWitness

end NumericalAnalysis
