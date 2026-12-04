module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Two-Step Picard Characteristic Footpoints for Multidimensional Nonlinear Advection

Semi-Lagrangian characteristic footpoint iteration and third-order local temporal accuracy for the
multidimensional nonlinear advection equation
$\partial_t W(t, x) + (u(W(t, x)) \cdot \nabla_x) W(t, x) = 0$ on $\mathbb{R}^d$ (`Fin d → ℝ`)
with values in an arbitrary real normed vector space `E` (cf. Staniforth and Côté, *Mon. Weather
Rev.* 119 (1991), 2206–2223; Falcone and Ferretti, *Semi-Lagrangian Approximation Schemes for
Linear and Hamilton–Jacobi Equations*, SIAM, 2013):

1. **Backward Euler and two-step Picard characteristic footpoints and updates**:
   `eulerFootpoint`, `picardFootpoint`, `eulerAdvectionUpdate`, and `picardAdvectionUpdate`, with
   zero-step and constant-velocity / constant-state reductions and the composition identity
   `picardFootpoint_eq_sub_eulerFootpoint`.
2. **Second-order jet matching and third-order local temporal accuracy**:
   exact first and second time derivatives at $\tau = 0$ (`hasDerivAt_picardFootpoint_zero`,
   `iteratedDeriv_two_picardFootpoint_zero`, `deriv_picardAdvectionUpdate_eq_deriv_zero`,
   `iteratedDeriv_two_picardAdvectionUpdate_eq_zero`), third-order local error
   $W(\tau, P) - S_{\mathrm{adv}}(\tau) W_0(P) = O(\tau^3)$ as $\tau \to 0$
   (`picardAdvectionUpdate_sub_isBigO`) requiring only $C^3$ regularity of $W$ and $C^2$
   regularity of $u$ via a $C^\infty$ quadratic characteristic surrogate, and the exact
   multidimensional second-derivative defect of single-step backward Euler tracing
   (`iteratedDeriv_two_sub_eulerAdvectionUpdate_zero`).
3. **Inviscid Burgers rarefaction witness and single-step Euler order-2 barrier**:
   `burgersRarefaction`, `contDiffAt_burgersRarefaction`, `burgersRarefaction_pde_eventually`, and
   `eulerAdvectionUpdate_not_third_order` proving that on 1D Burgers rarefaction single-step Euler
   incurs nonzero $\tau^2$ error whenever $P_0 \ne 0$ while two-step Picard achieves $O(\tau^3)$.

## Main declarations

- **Characteristic footpoints & updates**: `NumericalAnalysis.eulerFootpoint`,
  `NumericalAnalysis.picardFootpoint`, `NumericalAnalysis.picardFootpoint_eq_sub_eulerFootpoint`,
  `NumericalAnalysis.eulerAdvectionUpdate`, `NumericalAnalysis.picardAdvectionUpdate`.
- **Jet matching & third-order accuracy**: `NumericalAnalysis.hasDerivAt_picardFootpoint_zero`,
  `NumericalAnalysis.iteratedDeriv_two_picardFootpoint_zero`,
  `NumericalAnalysis.deriv_advectionSolution_zero`,
  `NumericalAnalysis.deriv_picardAdvectionUpdate_zero`,
  `NumericalAnalysis.deriv_picardAdvectionUpdate_eq_deriv_zero`,
  `NumericalAnalysis.iteratedDeriv_two_advectionSolution_zero`,
  `NumericalAnalysis.iteratedDeriv_two_advectionSolution_zero'`,
  `NumericalAnalysis.iteratedDeriv_two_picardAdvectionUpdate_zero`,
  `NumericalAnalysis.iteratedDeriv_two_picardAdvectionUpdate_zero'`,
  `NumericalAnalysis.iteratedDeriv_two_picardAdvectionUpdate_eq_zero`,
  `NumericalAnalysis.iteratedDeriv_two_eulerAdvectionUpdate_zero`,
  `NumericalAnalysis.iteratedDeriv_two_sub_eulerAdvectionUpdate_zero`,
  `NumericalAnalysis.picardAdvectionUpdate_sub_isBigO`.
- **Burgers rarefaction & Euler order-2 barrier**: `NumericalAnalysis.burgersRarefaction`,
  `NumericalAnalysis.contDiffAt_burgersRarefaction`,
  `NumericalAnalysis.burgersRarefaction_pde_eventually`,
  `NumericalAnalysis.eulerAdvectionUpdate_not_third_order`.
-/

public section
noncomputable section

namespace NumericalAnalysis

open Set Filter Asymptotics
open scoped Topology ContDiff

/-! ### 1. Multidimensional Characteristic Footpoints and Nonlinear Advection Updates -/

section FootpointDefs

variable {d : ℕ} {E : Type*}

/-- Single-step backward Euler characteristic footpoint $P - \tau\, u(P)$ on $\mathbb{R}^d$. -/
def eulerFootpoint (uField : (Fin d → ℝ) → (Fin d → ℝ)) (τ : ℝ) (P : Fin d → ℝ) : Fin d → ℝ :=
  P - τ • uField P

/-- Definitional equation for `eulerFootpoint`. -/
theorem eulerFootpoint_def (uField : (Fin d → ℝ) → (Fin d → ℝ)) (τ : ℝ) (P : Fin d → ℝ) :
    eulerFootpoint uField τ P = P - τ • uField P := by rfl

@[simp, grind =]
theorem eulerFootpoint_zero (uField : (Fin d → ℝ) → (Fin d → ℝ)) (P : Fin d → ℝ) :
    eulerFootpoint uField 0 P = P := by
  rw [eulerFootpoint_def, zero_smul, sub_zero]

@[simp]
theorem eulerFootpoint_const (u₀ : Fin d → ℝ) (τ : ℝ) (P : Fin d → ℝ) :
    eulerFootpoint (fun _ ↦ u₀) τ P = P - τ • u₀ := by rfl

/-- Two-step Picard characteristic footpoint $P - \tau\, u(P - \tau\, u(P))$ on $\mathbb{R}^d$. -/
def picardFootpoint (uField : (Fin d → ℝ) → (Fin d → ℝ)) (τ : ℝ) (P : Fin d → ℝ) : Fin d → ℝ :=
  P - τ • uField (P - τ • uField P)

/-- Definitional equation for `picardFootpoint`. -/
theorem picardFootpoint_def (uField : (Fin d → ℝ) → (Fin d → ℝ)) (τ : ℝ) (P : Fin d → ℝ) :
    picardFootpoint uField τ P = P - τ • uField (P - τ • uField P) := by rfl

/-- `picardFootpoint` evaluates the velocity field at `eulerFootpoint`. -/
theorem picardFootpoint_eq_sub_eulerFootpoint (uField : (Fin d → ℝ) → (Fin d → ℝ))
    (τ : ℝ) (P : Fin d → ℝ) :
    picardFootpoint uField τ P = P - τ • uField (eulerFootpoint uField τ P) := by rfl

@[simp, grind =]
theorem picardFootpoint_zero (uField : (Fin d → ℝ) → (Fin d → ℝ)) (P : Fin d → ℝ) :
    picardFootpoint uField 0 P = P := by
  rw [picardFootpoint_def, zero_smul, sub_zero]

@[simp]
theorem picardFootpoint_const (u₀ : Fin d → ℝ) (τ : ℝ) (P : Fin d → ℝ) :
    picardFootpoint (fun _ ↦ u₀) τ P = P - τ • u₀ := by rfl

/-- Single-step Euler nonlinear advection point update $W_0(P - \tau\, u(W_0(P)))$. -/
def eulerAdvectionUpdate (u : E → (Fin d → ℝ)) (W₀ : (Fin d → ℝ) → E)
    (τ : ℝ) (P : Fin d → ℝ) : E :=
  W₀ (eulerFootpoint (fun x ↦ u (W₀ x)) τ P)

/-- Definitional equation for `eulerAdvectionUpdate`. -/
theorem eulerAdvectionUpdate_def (u : E → (Fin d → ℝ)) (W₀ : (Fin d → ℝ) → E)
    (τ : ℝ) (P : Fin d → ℝ) :
    eulerAdvectionUpdate u W₀ τ P = W₀ (P - τ • u (W₀ P)) := by rfl

@[simp, grind =]
theorem eulerAdvectionUpdate_zero (u : E → (Fin d → ℝ)) (W₀ : (Fin d → ℝ) → E)
    (P : Fin d → ℝ) :
    eulerAdvectionUpdate u W₀ 0 P = W₀ P := by
  rw [eulerAdvectionUpdate_def, zero_smul, sub_zero]

@[simp]
theorem eulerAdvectionUpdate_const_vel (u₀ : Fin d → ℝ) (W₀ : (Fin d → ℝ) → E)
    (τ : ℝ) (P : Fin d → ℝ) :
    eulerAdvectionUpdate (fun _ ↦ u₀) W₀ τ P = W₀ (P - τ • u₀) := by rfl

@[simp]
theorem eulerAdvectionUpdate_const_state (u : E → (Fin d → ℝ)) (w₀ : E)
    (τ : ℝ) (P : Fin d → ℝ) :
    eulerAdvectionUpdate u (fun _ ↦ w₀) τ P = w₀ := by rfl

/-- Two-step Picard nonlinear advection operator
$S_{\mathrm{adv}}(\tau) W_0(P) = W_0(P - \tau\, u(W_0(P - \tau\, u(W_0(P)))))$. -/
def picardAdvectionUpdate (u : E → (Fin d → ℝ)) (W₀ : (Fin d → ℝ) → E)
    (τ : ℝ) (P : Fin d → ℝ) : E :=
  W₀ (picardFootpoint (fun x ↦ u (W₀ x)) τ P)

/-- Definitional equation for `picardAdvectionUpdate`. -/
theorem picardAdvectionUpdate_def (u : E → (Fin d → ℝ)) (W₀ : (Fin d → ℝ) → E)
    (τ : ℝ) (P : Fin d → ℝ) :
    picardAdvectionUpdate u W₀ τ P = W₀ (picardFootpoint (fun x ↦ u (W₀ x)) τ P) := by rfl

@[simp, grind =]
theorem picardAdvectionUpdate_zero (u : E → (Fin d → ℝ)) (W₀ : (Fin d → ℝ) → E)
    (P : Fin d → ℝ) :
    picardAdvectionUpdate u W₀ 0 P = W₀ P := by
  rw [picardAdvectionUpdate_def, picardFootpoint_zero]

@[simp]
theorem picardAdvectionUpdate_const_vel (u₀ : Fin d → ℝ) (W₀ : (Fin d → ℝ) → E)
    (τ : ℝ) (P : Fin d → ℝ) :
    picardAdvectionUpdate (fun _ ↦ u₀) W₀ τ P = W₀ (P - τ • u₀) := by rfl

@[simp]
theorem picardAdvectionUpdate_const_state (u : E → (Fin d → ℝ)) (w₀ : E)
    (τ : ℝ) (P : Fin d → ℝ) :
    picardAdvectionUpdate u (fun _ ↦ w₀) τ P = w₀ := by rfl

end FootpointDefs

/-! ### 2. Taylor Derivatives and Third-Order Accuracy of Picard Advection -/

section PicardAccuracy

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffAt_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} {n : ℕ∞ω} {m : ℕ} {x : ℝ} (hg : ContDiffAt ℝ n g x)
    (hmn : (m + 1 : ℕ∞ω) ≤ n) :
    ContDiffAt ℝ m (deriv g) x := by
  have h1 : ContDiffAt ℝ m (fun y ↦ fderiv ℝ g y 1) x :=
    (hg.fderiv_right hmn).clm_apply contDiffAt_const
  simpa only [fderiv_apply_one_eq_deriv] using h1

private lemma contDiffAt_comp_of_eq {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Y → Z} {f : X → Y} {x : X} {y : Y} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g y) (hf : ContDiffAt ℝ n f x) (hy : f x = y) :
    ContDiffAt ℝ n (fun z ↦ g (f z)) x := by
  rw [← hy] at hg
  exact hg.comp x hf

private lemma hasDerivAt_const_sub_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P v : X) (τ : ℝ) : HasDerivAt (fun s : ℝ ↦ P - s • v) (-v) τ := by
  convert (hasDerivAt_const τ P).fun_sub ((hasDerivAt_id τ).smul_const v) using 1
  · rfl
  · rw [zero_sub, one_smul]

private lemma isBigO_one_of_continuousAt {X : Type*} [NormedAddCommGroup X]
    {f : ℝ → X} (hf : ContinuousAt f 0) : f =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hf 1 zero_lt_one
  refine IsBigO.of_bound (‖f 0‖ + 1) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with τ hτ
  have hlt := hr hτ
  rw [dist_eq_norm] at hlt
  calc
    ‖f τ‖ = ‖(f τ - f 0) + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f τ - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ (‖f 0‖ + 1) * ‖(1 : ℝ)‖ := by rw [norm_one, mul_one]; linarith

private lemma isBigO_pow_succ_of_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → X} (k : ℕ) (hg0 : g 0 = 0) (hg_diff : ∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℝ g τ)
    (hd : deriv g =O[𝓝 0] fun τ ↦ τ ^ k) : g =O[𝓝 0] fun τ : ℝ ↦ τ ^ (k + 1) := by
  obtain ⟨C, hC⟩ := hd.bound
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hg_diff.and hC)
  refine IsBigO.of_bound (max C 0) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with τ hτ
  have hmem : ∀ s ∈ uIcc (0 : ℝ) τ, s ∈ Metric.ball (0 : ℝ) r := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ ⊢
    rcases le_total 0 τ with h0 | h0
    · rw [uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1]
      exact hs.2.trans_lt (abs_of_nonneg h0 ▸ hτ)
    · rw [uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2]
      linarith [hs.1, abs_of_nonpos h0 ▸ hτ]
  have hseg := (convex_uIcc 0 τ).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hr (hmem s hs)).1)
    (fun s hs ↦ by
      have hs_b := (hr (hmem s hs)).2
      rw [norm_pow, Real.norm_eq_abs] at hs_b
      have hs_abs : |s| ≤ |τ| := by
        rcases le_total 0 τ with h0 | h0
        · rw [uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
        · rw [uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
      exact hs_b.trans (mul_le_mul (le_max_left C 0)
        (pow_le_pow_left₀ (abs_nonneg s) hs_abs k) (by positivity) (le_max_right C 0)))
    left_mem_uIcc right_mem_uIcc
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hseg
  refine hseg.trans_eq ?_
  rw [norm_pow, Real.norm_eq_abs, pow_succ]; ring

private lemma isBigO_pow_three_of_vanishing_jet {g : ℝ → E} (hg : ContDiffAt ℝ 3 g 0)
    (hg0 : g 0 = 0) (hg1 : deriv g 0 = 0) (hg2 : deriv (deriv g) 0 = 0) :
    g =O[𝓝 0] fun τ : ℝ ↦ τ ^ 3 := by
  have h2 : ContDiffAt ℝ 2 (deriv g) 0 := contDiffAt_deriv hg (by norm_num)
  have h1 : ContDiffAt ℝ 1 (deriv (deriv g)) 0 := contDiffAt_deriv h2 (by norm_num)
  have h0 : ContDiffAt ℝ 0 (deriv (deriv (deriv g))) 0 := contDiffAt_deriv h1 (by norm_num)
  have hd3 : deriv (deriv (deriv g)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    isBigO_one_of_continuousAt h0.continuousAt
  have hd2 : deriv (deriv g) =O[𝓝 0] fun τ : ℝ ↦ τ ^ 1 :=
    isBigO_pow_succ_of_deriv 0 hg2
      ((h1.eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
      (by simpa only [pow_zero] using hd3)
  have hd1 : deriv g =O[𝓝 0] fun τ : ℝ ↦ τ ^ 2 :=
    isBigO_pow_succ_of_deriv 1 hg1
      ((h2.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero) hd2
  exact isBigO_pow_succ_of_deriv 2 hg0
    ((hg.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num)) hd1

private lemma isBigO_sq_sub_first_order {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h : ℝ → X} (hh : ContDiffAt ℝ 2 h 0) :
    (fun τ : ℝ ↦ h τ - (h 0 + τ • deriv h 0)) =O[𝓝 0] fun τ ↦ τ ^ 2 := by
  let g : ℝ → X := fun τ ↦ h τ - (h 0 + τ • deriv h 0)
  have hg : ContDiffAt ℝ 2 g 0 :=
    hh.sub (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hg1_c1 : ContDiffAt ℝ 1 (deriv g) 0 := contDiffAt_deriv hg (by norm_num)
  have hg2_c0 : ContDiffAt ℝ 0 (deriv (deriv g)) 0 := contDiffAt_deriv hg1_c1 (by norm_num)
  have hg1_0 : deriv g 0 = 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ h 0 + s • deriv h 0) (deriv h 0) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (h 0)).fun_add
        ((hasDerivAt_id 0).smul_const (deriv h 0)) using 1
      · rfl
      · rw [zero_add, one_smul]
    exact (((hh.differentiableAt two_ne_zero).hasDerivAt).fun_sub hlin).deriv.trans (sub_self _)
  have hd2 : deriv (deriv g) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    isBigO_one_of_continuousAt hg2_c0.continuousAt
  have hd1 : deriv g =O[𝓝 0] fun τ : ℝ ↦ τ ^ 1 :=
    isBigO_pow_succ_of_deriv 0 hg1_0
      ((hg1_c1.eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
      (by simpa only [pow_zero] using hd2)
  exact isBigO_pow_succ_of_deriv 1 (show g 0 = 0 by simp [g])
    ((hg.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero) hd1

/-- First time derivative of `picardFootpoint` at $\tau = 0$ equals $-u(P)$ for any vector field
differentiable at $P$. -/
theorem hasDerivAt_picardFootpoint_zero {uField : (Fin d → ℝ) → (Fin d → ℝ)} {P : Fin d → ℝ}
    (hu : DifferentiableAt ℝ uField P) :
    HasDerivAt (fun τ ↦ picardFootpoint uField τ P) (-uField P) 0 := by
  have hη : HasDerivAt (fun τ : ℝ ↦ P - τ • uField P) (-uField P) 0 :=
    hasDerivAt_const_sub_smul P (uField P) 0
  have hv : HasDerivAt (fun τ : ℝ ↦ uField (P - τ • uField P))
      (fderiv ℝ uField P (-uField P)) 0 :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hη (by simp)
  have hmul : HasDerivAt (fun τ : ℝ ↦ τ • uField (P - τ • uField P)) (uField P) 0 := by
    simpa only [id_eq, one_smul, zero_smul, zero_add, sub_zero] using
      (hasDerivAt_id (0 : ℝ)).fun_smul hv
  simpa only [picardFootpoint_def, zero_sub] using (hasDerivAt_const (0 : ℝ) P).fun_sub hmul

/-- Second time derivative of `picardFootpoint` at $\tau = 0$ equals $2\, D u(P)(u(P))$. -/
theorem iteratedDeriv_two_picardFootpoint_zero {uField : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Fin d → ℝ} (hu : ContDiffAt ℝ 2 uField P) :
    iteratedDeriv 2 (fun τ ↦ picardFootpoint uField τ P) 0 =
      (2 : ℝ) • fderiv ℝ uField P (uField P) := by
  let η : ℝ → (Fin d → ℝ) := fun τ ↦ P - τ • uField P
  have hη0_eq : η 0 = P := by simp [η]
  have hu_ev : ∀ᶠ x in 𝓝 P, ContDiffAt ℝ 2 uField x := hu.eventually (by simp)
  have hη_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 uField (η τ) :=
    (by fun_prop : Continuous η).continuousAt.eventually (hη0_eq.symm ▸ hu_ev)
  have hd_eq : deriv (fun τ ↦ picardFootpoint uField τ P) =ᶠ[𝓝 0]
      fun τ ↦ -uField (η τ) + τ • fderiv ℝ uField (η τ) (uField P) := by
    filter_upwards [hη_ev] with τ hτ
    have hv_d : HasDerivAt (fun s ↦ uField (η s)) (fderiv ℝ uField (η τ) (-uField P)) τ :=
      (hτ.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_const_sub_smul P (uField P) τ)
    have hmul_d : HasDerivAt (fun s : ℝ ↦ s • uField (η s))
        (uField (η τ) - τ • fderiv ℝ uField (η τ) (uField P)) τ := by
      convert (hasDerivAt_id τ).fun_smul hv_d using 1
      · rfl
      · ext i; simp only [id_eq, one_smul, map_neg, smul_neg, Pi.add_apply, Pi.sub_apply,
          Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hpic_d : HasDerivAt (fun s ↦ picardFootpoint uField s P)
        (-uField (η τ) + τ • fderiv ℝ uField (η τ) (uField P)) τ := by
      convert (hasDerivAt_const τ P).fun_sub hmul_d using 1
      · ext s i; rfl
      · ext i; simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]; ring
    exact hpic_d.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq.deriv_eq]
  have hη0 : HasDerivAt η (-uField P) 0 := hasDerivAt_const_sub_smul P (uField P) 0
  have ht1 : HasDerivAt (fun τ ↦ -uField (η τ)) (fderiv ℝ uField P (uField P)) 0 := by
    have hv0 : HasDerivAt (fun τ ↦ uField (η τ)) (fderiv ℝ uField P (-uField P)) 0 :=
      (hu.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hη0 hη0_eq.symm
    simpa only [map_neg, neg_neg] using hv0.fun_neg
  have ht2 : HasDerivAt (fun τ ↦ τ • fderiv ℝ uField (η τ) (uField P))
      (fderiv ℝ uField P (uField P)) 0 := by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ uField) P :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc : HasDerivAt (fun τ ↦ fderiv ℝ uField (η τ))
        (fderiv ℝ (fderiv ℝ uField) P (-uField P)) 0 :=
      hfd_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hη0 hη0_eq.symm
    simpa only [id_eq, hη0_eq, one_smul, zero_smul, zero_add] using
      (hasDerivAt_id (0 : ℝ)).fun_smul (hc.clm_apply (hasDerivAt_const 0 (uField P)))
  rw [(ht1.fun_add ht2).deriv, two_smul]

private lemma iteratedDeriv_two_comp_curve_zero {W₀ : (Fin d → ℝ) → E} {α : ℝ → (Fin d → ℝ)}
    {P : Fin d → ℝ} (hW₀ : ContDiffAt ℝ 2 W₀ P) (hα : ContDiffAt ℝ 2 α 0) (hα0 : α 0 = P) :
    iteratedDeriv 2 (fun τ ↦ W₀ (α τ)) 0 =
      fderiv ℝ (fun x ↦ fderiv ℝ W₀ x (deriv α 0)) P (deriv α 0) +
        fderiv ℝ W₀ P (iteratedDeriv 2 α 0) := by
  have hα_W_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 W₀ (α τ) :=
    hα.continuousAt.eventually (hα0.symm ▸ hW₀.eventually (by simp))
  have hd_eq : deriv (fun τ ↦ W₀ (α τ)) =ᶠ[𝓝 0] fun τ ↦ fderiv ℝ W₀ (α τ) (deriv α τ) := by
    filter_upwards [hα.eventually (by simp), hα_W_ev] with τ hτ hWτ
    exact ((hWτ.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt τ
      (hτ.differentiableAt two_ne_zero).hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq.deriv_eq]
  have hW'_diff : DifferentiableAt ℝ (fderiv ℝ W₀) P :=
    (hW₀.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasDerivAt (fun τ ↦ fderiv ℝ W₀ (α τ))
      (fderiv ℝ (fderiv ℝ W₀) P (deriv α 0)) 0 :=
    hW'_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hα.differentiableAt two_ne_zero).hasDerivAt hα0.symm
  have hdα : HasDerivAt (deriv α) (iteratedDeriv 2 α 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiffAt_deriv hα (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hprod := hc.clm_apply hdα
  rw [hα0] at hprod
  rw [hprod.deriv, (hW'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (deriv α 0) P)).fderiv]
  simp

private lemma fderiv_fderiv_eval_comp {W₀ : (Fin d → ℝ) → E} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Fin d → ℝ} (hW₀ : ContDiffAt ℝ 2 W₀ P) (hv : DifferentiableAt ℝ v P) :
    fderiv ℝ (fun x ↦ fderiv ℝ W₀ x (v x)) P (v P) =
      fderiv ℝ (fun x ↦ fderiv ℝ W₀ x (v P)) P (v P) +
        fderiv ℝ W₀ P (fderiv ℝ v P (v P)) := by
  have hW'_diff : DifferentiableAt ℝ (fderiv ℝ W₀) P :=
    (hW₀.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [(hW'_diff.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv,
    (hW'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (v P) P)).fderiv]
  simp [add_comm]

/-- Exact first time derivative of a nonlinear advection solution $W(t, x)$ at $(0, P)$. -/
theorem deriv_advectionSolution_zero {u : E → (Fin d → ℝ)} {W : ℝ → (Fin d → ℝ) → E}
    {P : Fin d → ℝ}
    (hpde : ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0) :
    deriv (fun τ ↦ W τ P) 0 = -fderiv ℝ (W 0) P (u (W 0 P)) :=
  eq_neg_of_add_eq_zero_left hpde.self_of_nhds

/-- Exact first time derivative of `picardAdvectionUpdate` at $\tau = 0$. -/
theorem deriv_picardAdvectionUpdate_zero {u : E → (Fin d → ℝ)} {W₀ : (Fin d → ℝ) → E}
    {P : Fin d → ℝ} (hW₀ : DifferentiableAt ℝ W₀ P) (hu : DifferentiableAt ℝ u (W₀ P)) :
    deriv (fun τ ↦ picardAdvectionUpdate u W₀ τ P) 0 = -fderiv ℝ W₀ P (u (W₀ P)) := by
  have hpic := hasDerivAt_picardFootpoint_zero (hu.comp P hW₀)
  have hcomp : HasDerivAt (fun τ ↦ picardAdvectionUpdate u W₀ τ P)
      (fderiv ℝ W₀ P (-u (W₀ P))) 0 :=
    hW₀.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpic (picardFootpoint_zero _ P).symm
  simpa only [map_neg] using hcomp.deriv

/-- Exact match of first time derivatives at $\tau = 0$ between the PDE solution and
`picardAdvectionUpdate`. -/
theorem deriv_picardAdvectionUpdate_eq_deriv_zero {u : E → (Fin d → ℝ)}
    {W : ℝ → (Fin d → ℝ) → E} {P : Fin d → ℝ}
    (hW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P)) (hu : ContDiffAt ℝ 2 u (W 0 P))
    (hpde : ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0) :
    deriv (fun τ ↦ picardAdvectionUpdate u (W 0) τ P) 0 = deriv (fun τ ↦ W τ P) 0 := by
  have hW₀ : ContDiffAt ℝ 3 (W 0) P := hW.comp P (contDiffAt_const.prodMk contDiffAt_id)
  rw [deriv_picardAdvectionUpdate_zero (hW₀.differentiableAt (by norm_num))
    (hu.differentiableAt two_ne_zero), deriv_advectionSolution_zero hpde]

private lemma deriv_fderiv_spatial_eq {u : E → (Fin d → ℝ)} {W : ℝ → (Fin d → ℝ) → E}
    {P : Fin d → ℝ} (hW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P))
    (hpde : ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0)
    (w : Fin d → ℝ) :
    deriv (fun t ↦ fderiv ℝ (W t) P w) 0 =
      -fderiv ℝ (fun x ↦ fderiv ℝ (W 0) x (u (W 0 x))) P w := by
  let F : ℝ × (Fin d → ℝ) → E := Function.uncurry W
  have hF_diff_ev : ∀ᶠ q in 𝓝 (0, P), DifferentiableAt ℝ F q :=
    (hW.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have ht_eq : (fun t ↦ fderiv ℝ (W t) P w) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ F (t, P) (0, w) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun t : ℝ ↦ (t, P)) 0).eventually hF_diff_ev]
      with t ht
    have hcomp : HasFDerivAt (W t)
        ((fderiv ℝ F (t, P)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) P :=
      ht.hasFDerivAt.comp P ((hasFDerivAt_const t P).prodMk (hasFDerivAt_id P))
    simp [hcomp.fderiv]
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) (0, P) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_deriv : HasDerivAt (fun t ↦ fderiv ℝ F (t, P) (0, w))
      (fderiv ℝ (fderiv ℝ F) (0, P) (1, 0) (0, w)) 0 := by
    have hc : HasDerivAt (fun t ↦ fderiv ℝ F (t, P))
        (fderiv ℝ (fderiv ℝ F) (0, P) (1, 0)) 0 :=
      hF'_diff.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 P))
    simpa using hc.clm_apply (hasDerivAt_const 0 (0, w))
  have hsymm : fderiv ℝ (fderiv ℝ F) (0, P) (1, 0) (0, w) =
      fderiv ℝ (fderiv ℝ F) (0, P) (0, w) (1, 0) :=
    hW.isSymmSndFDerivAt (by norm_num) (1, 0) (0, w)
  have hinr0 : HasFDerivAt (fun x : Fin d → ℝ ↦ ((0 : ℝ), x))
      (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) P :=
    (hasFDerivAt_const (0 : ℝ) P).prodMk (hasFDerivAt_id P)
  have hx_fderiv := ((hF'_diff.hasFDerivAt.comp P hinr0).clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : Fin d → ℝ)) P)).fderiv
  have hval : fderiv ℝ (fun x ↦ fderiv ℝ F (0, x) (1, 0)) P w =
      fderiv ℝ (fderiv ℝ F) (0, P) (0, w) (1, 0) := by
    change fderiv ℝ (fun x ↦ ((fderiv ℝ F ∘ fun y ↦ ((0 : ℝ), y)) x) (1, 0)) P w = _
    rw [hx_fderiv]; simp
  have hx_eq : (fun x ↦ fderiv ℝ F (0, x) (1, 0)) =ᶠ[𝓝 P]
      fun x ↦ -fderiv ℝ (W 0) x (u (W 0 x)) := by
    have hcont : ContinuousAt (fun x : Fin d → ℝ ↦ ((0 : ℝ), x)) P := by fun_prop
    filter_upwards [hcont.eventually hF_diff_ev, hcont.eventually hpde] with x hx hpde_x
    have hdt : HasDerivAt (fun t ↦ W t x) (fderiv ℝ F (0, x) (1, 0)) 0 := by
      have h1 : HasDerivAt (F ∘ fun t : ℝ ↦ (t, x)) (fderiv ℝ F (0, x) (1, 0)) 0 :=
        hx.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x))
      exact h1
    rw [← hdt.deriv]
    exact eq_neg_of_add_eq_zero_left hpde_x
  rw [ht_eq.deriv_eq, ht_deriv.deriv, hsymm, ← hval, hx_eq.fderiv_eq, fderiv_fun_neg, neg_apply]

/-- Exact second time derivative of a $C^3$ nonlinear advection solution at $(0, P)$:
$\partial_t^2 W(0, P) = D_x(x \mapsto D_x W_0(x)(u(W_0(x))))(P)(v_0)
+ D_x W_0(P)(D_x(u \circ W_0)(P)(v_0))$. -/
theorem iteratedDeriv_two_advectionSolution_zero {u : E → (Fin d → ℝ)}
    {W : ℝ → (Fin d → ℝ) → E} {P : Fin d → ℝ}
    (hW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P)) (hu : ContDiffAt ℝ 2 u (W 0 P))
    (hpde : ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0) :
    iteratedDeriv 2 (fun τ ↦ W τ P) 0 =
      fderiv ℝ (fun x ↦ fderiv ℝ (W 0) x (u (W 0 x))) P (u (W 0 P)) +
        fderiv ℝ (W 0) P (fderiv ℝ (fun x ↦ u (W 0 x)) P (u (W 0 P))) := by
  have hd_eq : deriv (fun τ ↦ W τ P) =ᶠ[𝓝 0] fun t ↦ -fderiv ℝ (W t) P (u (W t P)) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun t : ℝ ↦ (t, P)) 0).eventually hpde]
      with t ht
    exact eq_neg_of_add_eq_zero_left ht
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq.deriv_eq]
  have hc_diff : DifferentiableAt ℝ (fun t ↦ fderiv ℝ (W t) P) 0 :=
    (hW.fderiv (g := fun _ : ℝ ↦ P) contDiffAt_const (by norm_num)).differentiableAt two_ne_zero
  have hW_t_diff : DifferentiableAt ℝ (fun t ↦ W t P) 0 :=
    (hW.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hu_t_deriv : HasDerivAt (fun t ↦ u (W t P))
      (-fderiv ℝ (fun x ↦ u (W 0 x)) P (u (W 0 P))) 0 := by
    have h1 :=
      (hu.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hW_t_diff.hasDerivAt
    have hW₀_diff : DifferentiableAt ℝ (W 0) P :=
      (hW.comp P (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    rw [deriv_advectionSolution_zero hpde, map_neg, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp P (hu.differentiableAt two_ne_zero) hW₀_diff] at h1
    exact h1
  have hprod := hc_diff.hasDerivAt.clm_apply hu_t_deriv
  have heval_c : deriv (fun t ↦ fderiv ℝ (W t) P) 0 (u (W 0 P)) =
      deriv (fun t ↦ fderiv ℝ (W t) P (u (W 0 P))) 0 := by
    simpa using (hc_diff.hasDerivAt.clm_apply (hasDerivAt_const 0 (u (W 0 P)))).deriv.symm
  rw [hprod.fun_neg.deriv, heval_c, deriv_fderiv_spatial_eq hW hpde (u (W 0 P)), map_neg,
    neg_add_rev, neg_neg, neg_neg, add_comm]

/-- Expanded form of `iteratedDeriv_two_advectionSolution_zero`:
$\partial_t^2 W(0, P) = D_x^2 W_0(P)(v_0, v_0) + 2\, D_x W_0(P)(D_x(u \circ W_0)(P)(v_0))$. -/
theorem iteratedDeriv_two_advectionSolution_zero' {u : E → (Fin d → ℝ)}
    {W : ℝ → (Fin d → ℝ) → E} {P : Fin d → ℝ}
    (hW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P)) (hu : ContDiffAt ℝ 2 u (W 0 P))
    (hpde : ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0) :
    iteratedDeriv 2 (fun τ ↦ W τ P) 0 =
      fderiv ℝ (fun x ↦ fderiv ℝ (W 0) x (u (W 0 P))) P (u (W 0 P)) +
        (2 : ℝ) • fderiv ℝ (W 0) P (fderiv ℝ (fun x ↦ u (W 0 x)) P (u (W 0 P))) := by
  have hW₀ : ContDiffAt ℝ 3 (W 0) P := hW.comp P (contDiffAt_const.prodMk contDiffAt_id)
  have hv_diff : DifferentiableAt ℝ (fun x ↦ u (W 0 x)) P :=
    (hu.differentiableAt two_ne_zero).comp P (hW₀.differentiableAt (by norm_num))
  rw [iteratedDeriv_two_advectionSolution_zero hW hu hpde,
    fderiv_fderiv_eval_comp (hW₀.of_le (by norm_num)) hv_diff, add_assoc, ← two_smul ℝ]

/-- Exact second time derivative of `picardAdvectionUpdate` at $\tau = 0$ in expanded form:
$D_x^2 W_0(P)(v_0, v_0) + 2\, D_x W_0(P)(D_x(u \circ W_0)(P)(v_0))$. -/
theorem iteratedDeriv_two_picardAdvectionUpdate_zero {u : E → (Fin d → ℝ)}
    {W₀ : (Fin d → ℝ) → E} {P : Fin d → ℝ}
    (hW₀ : ContDiffAt ℝ 2 W₀ P) (hu : ContDiffAt ℝ 2 u (W₀ P)) :
    iteratedDeriv 2 (fun τ ↦ picardAdvectionUpdate u W₀ τ P) 0 =
      fderiv ℝ (fun x ↦ fderiv ℝ W₀ x (u (W₀ P))) P (u (W₀ P)) +
        (2 : ℝ) • fderiv ℝ W₀ P (fderiv ℝ (fun x ↦ u (W₀ x)) P (u (W₀ P))) := by
  let v : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ u (W₀ x)
  have hv_c2 : ContDiffAt ℝ 2 v P := hu.comp P hW₀
  let α : ℝ → (Fin d → ℝ) := fun τ ↦ picardFootpoint v τ P
  have hα_c2 : ContDiffAt ℝ 2 α 0 := by
    have hη : ContDiffAt ℝ 2 (fun τ : ℝ ↦ P - τ • v P) 0 :=
      contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)
    exact contDiffAt_const.sub (contDiffAt_id.smul (contDiffAt_comp_of_eq hv_c2 hη (by simp)))
  have hα1 : deriv α 0 = -v P :=
    (hasDerivAt_picardFootpoint_zero (hv_c2.differentiableAt two_ne_zero)).deriv
  rw [show (fun τ ↦ picardAdvectionUpdate u W₀ τ P) = fun τ ↦ W₀ (α τ) from rfl,
    iteratedDeriv_two_comp_curve_zero hW₀ hα_c2 (picardFootpoint_zero v P), hα1,
    iteratedDeriv_two_picardFootpoint_zero hv_c2, map_smul]
  have hfun : (fun x ↦ fderiv ℝ W₀ x (-v P)) = fun x ↦ -fderiv ℝ W₀ x (v P) := by ext x; simp
  rw [hfun, fderiv_fun_neg, neg_apply, map_neg, neg_neg]

/-- Product-form second time derivative of `picardAdvectionUpdate` at $\tau = 0$. -/
theorem iteratedDeriv_two_picardAdvectionUpdate_zero' {u : E → (Fin d → ℝ)}
    {W₀ : (Fin d → ℝ) → E} {P : Fin d → ℝ}
    (hW₀ : ContDiffAt ℝ 2 W₀ P) (hu : ContDiffAt ℝ 2 u (W₀ P)) :
    iteratedDeriv 2 (fun τ ↦ picardAdvectionUpdate u W₀ τ P) 0 =
      fderiv ℝ (fun x ↦ fderiv ℝ W₀ x (u (W₀ x))) P (u (W₀ P)) +
        fderiv ℝ W₀ P (fderiv ℝ (fun x ↦ u (W₀ x)) P (u (W₀ P))) := by
  have hv_diff : DifferentiableAt ℝ (fun x ↦ u (W₀ x)) P :=
    (hu.differentiableAt two_ne_zero).comp P (hW₀.differentiableAt two_ne_zero)
  rw [iteratedDeriv_two_picardAdvectionUpdate_zero hW₀ hu,
    fderiv_fderiv_eval_comp hW₀ hv_diff, add_assoc, ← two_smul ℝ]

/-- Exact match of second time derivatives at $\tau = 0$ between the PDE solution and
`picardAdvectionUpdate`. -/
theorem iteratedDeriv_two_picardAdvectionUpdate_eq_zero {u : E → (Fin d → ℝ)}
    {W : ℝ → (Fin d → ℝ) → E} {P : Fin d → ℝ}
    (hW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P)) (hu : ContDiffAt ℝ 2 u (W 0 P))
    (hpde : ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0) :
    iteratedDeriv 2 (fun τ ↦ picardAdvectionUpdate u (W 0) τ P) 0 =
      iteratedDeriv 2 (fun τ ↦ W τ P) 0 := by
  have hW₀ : ContDiffAt ℝ 2 (W 0) P :=
    (hW.comp P (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  rw [iteratedDeriv_two_picardAdvectionUpdate_zero hW₀ hu,
    iteratedDeriv_two_advectionSolution_zero' hW hu hpde]

/-- Second time derivative of single-step `eulerAdvectionUpdate` at $\tau = 0$: captures only
$D_x^2 W_0(P)(v_0, v_0)$ and misses the nonlinear velocity-gradient acceleration term. -/
theorem iteratedDeriv_two_eulerAdvectionUpdate_zero {u : E → (Fin d → ℝ)}
    {W₀ : (Fin d → ℝ) → E} {P : Fin d → ℝ} (hW₀ : ContDiffAt ℝ 2 W₀ P) :
    iteratedDeriv 2 (fun τ ↦ eulerAdvectionUpdate u W₀ τ P) 0 =
      fderiv ℝ (fun x ↦ fderiv ℝ W₀ x (u (W₀ P))) P (u (W₀ P)) := by
  let α : ℝ → (Fin d → ℝ) := fun τ ↦ P - τ • u (W₀ P)
  have hα_c2 : ContDiffAt ℝ 2 α 0 :=
    contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)
  have hα_d : ∀ τ, HasDerivAt α (-u (W₀ P)) τ :=
    fun τ ↦ hasDerivAt_const_sub_smul P (u (W₀ P)) τ
  have hα2 : iteratedDeriv 2 α 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv α = fun _ ↦ -u (W₀ P) from funext fun τ ↦ (hα_d τ).deriv, deriv_const]
  rw [show (fun τ ↦ eulerAdvectionUpdate u W₀ τ P) = fun τ ↦ W₀ (α τ) from rfl,
    iteratedDeriv_two_comp_curve_zero hW₀ hα_c2 (by simp [α]), (hα_d 0).deriv, hα2, map_zero,
    add_zero]
  have hfun : (fun x ↦ fderiv ℝ W₀ x (-u (W₀ P))) = fun x ↦ -fderiv ℝ W₀ x (u (W₀ P)) := by
    ext x; simp
  rw [hfun, fderiv_fun_neg, neg_apply, map_neg, neg_neg]

/-- Exact second-derivative defect of single-step `eulerAdvectionUpdate` at $\tau = 0$:
$\partial_\tau^2|_{\tau=0}(W(\tau, P) - W_0(P - \tau u(W_0(P))))
= 2\, D_x W_0(P)(D_x(u \circ W_0)(P)(u(W_0(P))))$. -/
theorem iteratedDeriv_two_sub_eulerAdvectionUpdate_zero {u : E → (Fin d → ℝ)}
    {W : ℝ → (Fin d → ℝ) → E} {P : Fin d → ℝ}
    (hW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P)) (hu : ContDiffAt ℝ 2 u (W 0 P))
    (hpde : ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0) :
    iteratedDeriv 2 (fun τ ↦ W τ P - eulerAdvectionUpdate u (W 0) τ P) 0 =
      (2 : ℝ) • fderiv ℝ (W 0) P (fderiv ℝ (fun x ↦ u (W 0 x)) P (u (W 0 P))) := by
  have hW_c2 : ContDiffAt ℝ 2 (fun τ ↦ W τ P) 0 :=
    (hW.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  have hW₀_c2 : ContDiffAt ℝ 2 (W 0) P :=
    (hW.comp P (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have heul_c2 : ContDiffAt ℝ 2 (fun τ ↦ eulerAdvectionUpdate u (W 0) τ P) 0 :=
    contDiffAt_comp_of_eq hW₀_c2 (contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const))
      (by simp)
  have hd_sub : deriv (fun τ ↦ W τ P - eulerAdvectionUpdate u (W 0) τ P) =ᶠ[𝓝 0]
      fun τ ↦ deriv (fun s ↦ W s P) τ -
        deriv (fun s ↦ eulerAdvectionUpdate u (W 0) s P) τ := by
    filter_upwards [hW_c2.eventually (by simp), heul_c2.eventually (by simp)] with τ h1 h2
    exact deriv_fun_sub (h1.differentiableAt two_ne_zero) (h2.differentiableAt two_ne_zero)
  have hsub2 : iteratedDeriv 2 (fun τ ↦ W τ P - eulerAdvectionUpdate u (W 0) τ P) 0 =
      iteratedDeriv 2 (fun τ ↦ W τ P) 0 -
        iteratedDeriv 2 (fun τ ↦ eulerAdvectionUpdate u (W 0) τ P) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, hd_sub.deriv_eq,
      deriv_fun_sub ((contDiffAt_deriv hW_c2 (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_deriv heul_c2 (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rw [hsub2, iteratedDeriv_two_advectionSolution_zero' hW hu hpde,
    iteratedDeriv_two_eulerAdvectionUpdate_zero hW₀_c2, add_sub_cancel_left]

/-- **Third-order local temporal accuracy of 2-step Picard characteristic advection**:
for any $C^3$ solution $W : \mathbb{R} \to (\mathrm{Fin}\, d \to \mathbb{R}) \to E$ of the
multidimensional nonlinear advection equation $\partial_t W + (u(W) \cdot \nabla_x) W = 0$ near
$(0, P)$ with $u$ of class $C^2$ at $W(0, P)$,
$W(\tau, P) - S_{\mathrm{adv}}(\tau) W_0(P) = O(\tau^3)$ as $\tau \to 0$. -/
theorem picardAdvectionUpdate_sub_isBigO {u : E → (Fin d → ℝ)}
    {W : ℝ → (Fin d → ℝ) → E} {P : Fin d → ℝ}
    (hW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P)) (hu : ContDiffAt ℝ 2 u (W 0 P))
    (hpde : ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0) :
    (fun τ : ℝ ↦ W τ P - picardAdvectionUpdate u (W 0) τ P) =O[𝓝 0] fun τ ↦ τ ^ 3 := by
  let W₀ : (Fin d → ℝ) → E := W 0
  let v : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ u (W₀ x)
  let v₀ : Fin d → ℝ := v P
  let w₁ : Fin d → ℝ := fderiv ℝ v P v₀
  let γ_quad : ℝ → (Fin d → ℝ) := fun τ ↦ P - τ • v₀ + (τ ^ 2) • w₁
  have hW₀_c3 : ContDiffAt ℝ 3 W₀ P := hW.comp P (contDiffAt_const.prodMk contDiffAt_id)
  have hv_c2 : ContDiffAt ℝ 2 v P := hu.comp P (hW₀_c3.of_le (by norm_num))
  have hγq_c3 : ContDiff ℝ 3 γ_quad := by fun_prop
  have hγq_0 : γ_quad 0 = P := by simp [γ_quad]
  have hsurr_c3 : ContDiffAt ℝ 3 (fun τ ↦ W₀ (γ_quad τ)) 0 :=
    contDiffAt_comp_of_eq hW₀_c3 hγq_c3.contDiffAt hγq_0
  have hWt_c3 : ContDiffAt ℝ 3 (fun τ ↦ W τ P) 0 :=
    hW.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hγq_d : ∀ τ, HasDerivAt γ_quad (-v₀ + (2 * τ) • w₁) τ := fun τ ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2) • w₁) ((2 * τ) • w₁) τ := by
      convert (hasDerivAt_pow 2 τ).smul_const w₁ using 1; simp
    exact (hasDerivAt_const_sub_smul P v₀ τ).fun_add h2
  have hγq_d2 : iteratedDeriv 2 γ_quad 0 = (2 : ℝ) • w₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv γ_quad = fun τ ↦ -v₀ + (2 * τ) • w₁ from funext fun τ ↦ (hγq_d τ).deriv]
    have hd : HasDerivAt (fun τ : ℝ ↦ -v₀ + (2 * τ) • w₁) ((2 : ℝ) • w₁) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (-v₀)).fun_add
        (((hasDerivAt_id 0).const_mul 2).smul_const w₁) using 1
      · rfl
      · rw [zero_add, mul_one]
    exact hd.deriv
  have hsurr_d1 : deriv (fun τ ↦ W₀ (γ_quad τ)) 0 = -fderiv ℝ W₀ P v₀ := by
    have hc : HasDerivAt (fun τ ↦ W₀ (γ_quad τ))
        (fderiv ℝ W₀ P (-v₀ + (2 * (0 : ℝ)) • w₁)) 0 :=
      (hW₀_c3.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (hγq_d 0) hγq_0.symm
    simpa only [mul_zero, zero_smul, add_zero, map_neg] using hc.deriv
  have hsurr_d2 :
      iteratedDeriv 2 (fun τ ↦ W₀ (γ_quad τ)) 0 = iteratedDeriv 2 (fun τ ↦ W τ P) 0 := by
    have hd0 : deriv γ_quad 0 = -v₀ := by simpa using (hγq_d 0).deriv
    rw [iteratedDeriv_two_comp_curve_zero (hW₀_c3.of_le (by norm_num))
      (hγq_c3.contDiffAt.of_le (by norm_num)) hγq_0, hd0, hγq_d2,
      map_smul, iteratedDeriv_two_advectionSolution_zero' hW hu hpde]
    have hfun : (fun x ↦ fderiv ℝ W₀ x (-v₀)) = fun x ↦ -fderiv ℝ W₀ x v₀ := by ext x; simp
    rw [hfun, fderiv_fun_neg, neg_apply, map_neg, neg_neg]
  have hdiff1_bigO : (fun τ : ℝ ↦ W τ P - W₀ (γ_quad τ)) =O[𝓝 0] fun τ ↦ τ ^ 3 := by
    refine isBigO_pow_three_of_vanishing_jet (hWt_c3.sub hsurr_c3) (by simp [hγq_0, W₀]) ?_ ?_
    · rw [deriv_fun_sub (hWt_c3.differentiableAt (by norm_num))
        (hsurr_c3.differentiableAt (by norm_num)),
        deriv_advectionSolution_zero hpde, hsurr_d1, sub_self]
    · have hd_ev : deriv (fun τ ↦ W τ P - W₀ (γ_quad τ)) =ᶠ[𝓝 0]
          fun τ ↦ deriv (fun s ↦ W s P) τ - deriv (fun s ↦ W₀ (γ_quad s)) τ := by
        filter_upwards [hWt_c3.eventually (by simp), hsurr_c3.eventually (by simp)] with τ h1 h2
        exact deriv_fun_sub (h1.differentiableAt (by norm_num))
          (h2.differentiableAt (by norm_num))
      rw [hd_ev.deriv_eq, deriv_fun_sub
        ((contDiffAt_deriv hWt_c3 (m := 2) (by norm_num)).differentiableAt two_ne_zero)
        ((contDiffAt_deriv hsurr_c3 (m := 2) (by norm_num)).differentiableAt two_ne_zero),
        show deriv (deriv fun τ ↦ W τ P) 0 = iteratedDeriv 2 (fun τ ↦ W τ P) 0 by
          rw [iteratedDeriv_succ, iteratedDeriv_one],
        show deriv (deriv fun τ ↦ W₀ (γ_quad τ)) 0 =
          iteratedDeriv 2 (fun τ ↦ W₀ (γ_quad τ)) 0 by rw [iteratedDeriv_succ, iteratedDeriv_one],
        hsurr_d2, sub_self]
  let h : ℝ → (Fin d → ℝ) := fun τ ↦ v (P - τ • v₀)
  have hh_c2 : ContDiffAt ℝ 2 h 0 :=
    contDiffAt_comp_of_eq hv_c2 (contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const))
      (by simp)
  have hh_d0 : deriv h 0 = -w₁ := by
    have hv_d : HasDerivAt h (fderiv ℝ v P (-v₀)) 0 :=
      (hv_c2.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (hasDerivAt_const_sub_smul P v₀ 0) (by simp)
    simpa only [w₁, map_neg] using hv_d.deriv
  have hh_quad : (fun τ : ℝ ↦ h τ - (v₀ - τ • w₁)) =O[𝓝 0] fun τ ↦ τ ^ 2 := by
    have h0 : h 0 = v₀ := by simp [h, v₀]
    simpa [h0, hh_d0, sub_eq_add_neg] using isBigO_sq_sub_first_order hh_c2
  have hfoot_bigO :
      (fun τ : ℝ ↦ γ_quad τ - picardFootpoint v τ P) =O[𝓝 0] fun τ ↦ τ ^ 3 := by
    obtain ⟨C, hC⟩ := hh_quad.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with τ hτ
    have hid : γ_quad τ - picardFootpoint v τ P = τ • (h τ - (v₀ - τ • w₁)) := by
      simp only [γ_quad, picardFootpoint_def, h, v₀]; ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hid, norm_smul, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
    calc
      |τ| * ‖h τ - (v₀ - τ • w₁)‖ ≤ |τ| * (C * ‖τ ^ 2‖) :=
        mul_le_mul_of_nonneg_left hτ (abs_nonneg τ)
      _ = C * |τ| ^ 3 := by rw [norm_pow, Real.norm_eq_abs]; ring
  obtain ⟨K, s, hs_nhds, hlip⟩ := (hW₀_c3.of_le (by norm_num)).exists_lipschitzOnWith
  have hs_γ0 : s ∈ 𝓝 (γ_quad 0) := by rwa [hγq_0]
  have hs_pic0 : s ∈ 𝓝 (picardFootpoint v 0 P) := by rwa [picardFootpoint_zero]
  have hpic_cont : ContinuousAt (fun τ ↦ picardFootpoint v τ P) 0 :=
    continuousAt_const.sub (continuousAt_id.smul hh_c2.continuousAt)
  have hdiff2_bigO :
      (fun τ : ℝ ↦ W₀ (γ_quad τ) - picardAdvectionUpdate u W₀ τ P) =O[𝓝 0] fun τ ↦ τ ^ 3 := by
    obtain ⟨C, hC⟩ := hfoot_bigO.bound
    refine IsBigO.of_bound ((K : ℝ) * C) ?_
    filter_upwards [hγq_c3.continuous.continuousAt.eventually hs_γ0,
      hpic_cont.eventually hs_pic0, hC] with τ h1 h2 h3
    have hdist := hlip.dist_le_mul (γ_quad τ) h1 (picardFootpoint v τ P) h2
    rw [dist_eq_norm, dist_eq_norm] at hdist
    calc
      ‖W₀ (γ_quad τ) - picardAdvectionUpdate u W₀ τ P‖
          ≤ (K : ℝ) * ‖γ_quad τ - picardFootpoint v τ P‖ := hdist
      _ ≤ (K : ℝ) * (C * ‖τ ^ 3‖) := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
      _ = ((K : ℝ) * C) * ‖τ ^ 3‖ := by ring
  simpa only [sub_add_sub_cancel] using hdiff1_bigO.add hdiff2_bigO

end PicardAccuracy

/-! ### 3. Burgers Rarefaction Witness and Single-Step Euler Order-2 Barrier -/

section BurgersCounterexample

/-- Exact rarefaction wave $W(t, x) = (1 + t)^{-1} x$ solving multidimensional inviscid Burgers
advection $\partial_t W + (W \cdot \nabla_x) W = 0$ for $1 + t \ne 0$. -/
def burgersRarefaction {d : ℕ} (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (1 + t)⁻¹ • x

/-- Definitional equation for `burgersRarefaction`. -/
theorem burgersRarefaction_def {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    burgersRarefaction t x = (1 + t)⁻¹ • x := by rfl

@[simp, grind =]
theorem burgersRarefaction_zero {d : ℕ} (x : Fin d → ℝ) :
    burgersRarefaction 0 x = x := by
  rw [burgersRarefaction_def, add_zero, inv_one, one_smul]

/-- `burgersRarefaction` is $C^3$ near $(0, P)$ for every $P \in \mathbb{R}^d$. -/
theorem contDiffAt_burgersRarefaction {d : ℕ} (P : Fin d → ℝ) :
    ContDiffAt ℝ 3 (Function.uncurry (burgersRarefaction (d := d))) (0, P) :=
  ((contDiffAt_const.add contDiffAt_fst).inv (by norm_num)).smul contDiffAt_snd

/-- `burgersRarefaction` satisfies the nonlinear Burgers advection PDE
$\partial_t W + (W \cdot \nabla_x) W = 0$ in a neighborhood of $(0, P)$. -/
theorem burgersRarefaction_pde_eventually {d : ℕ} (P : Fin d → ℝ) :
    ∀ᶠ q : ℝ × (Fin d → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ burgersRarefaction t q.2) q.1 +
        fderiv ℝ (burgersRarefaction q.1) q.2 (burgersRarefaction q.1 q.2) = 0 := by
  have hopen : IsOpen {q : ℝ × (Fin d → ℝ) | 1 + q.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add continuous_fst)
  filter_upwards [hopen.mem_nhds (by simp : 1 + (0 : ℝ) ≠ 0)] with q hq
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 q.1 := by
    simpa using (hasDerivAt_id q.1).const_add 1
  have hdt : deriv (fun t ↦ burgersRarefaction t q.2) q.1 = (-1 / (1 + q.1) ^ 2) • q.2 :=
    ((hlin.fun_inv hq).smul_const q.2).deriv
  have hdx : fderiv ℝ (burgersRarefaction q.1) q.2 =
      (1 + q.1)⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
    ((hasFDerivAt_id q.2).const_smul (1 + q.1)⁻¹).fderiv
  rw [hdt, hdx]
  ext i
  simp only [smul_apply, ContinuousLinearMap.id_apply, burgersRarefaction_def,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  field_simp [hq]; ring

/-- **Sharpness counterexample (`eulerAdvectionUpdate_not_third_order`)**:
on $d = 1$ Burgers advection $u(w) = w_0 \cdot e_1$ with exact solution
$W(t, x) = (x_0 / (1 + t)) \cdot e_1$ near $t = 0$:
1. $W$ and $u$ satisfy all $C^3$ / $C^2$ / PDE hypotheses at $(0, P)$;
2. 2-step `picardAdvectionUpdate` achieves third-order accuracy $O(\tau^3)$;
3. single-step `eulerAdvectionUpdate` has second time derivative $2 P_0$ in the $0$-th coordinate
   (exact error $P_0 \tau^2 / (1 + \tau)$), and therefore is **not** $O(\tau^3)$ whenever
   $P_0 \ne 0$. -/
theorem eulerAdvectionUpdate_not_third_order (P : Fin 1 → ℝ) :
    let u : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w ↦ (w 0) • ![1]
    let W : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun t x ↦ ![x 0 / (1 + t)]
    ContDiffAt ℝ 3 (Function.uncurry W) (0, P) ∧
      ContDiffAt ℝ 2 u (W 0 P) ∧
      (∀ᶠ q : ℝ × (Fin 1 → ℝ) in 𝓝 (0, P),
        deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0) ∧
      ((fun τ : ℝ ↦ W τ P - picardAdvectionUpdate u (W 0) τ P) =O[𝓝 0] fun τ ↦ τ ^ 3) ∧
      iteratedDeriv 2 (fun τ ↦ (W τ P - eulerAdvectionUpdate u (W 0) τ P) 0) 0 = 2 * P 0 ∧
      (P 0 ≠ 0 →
        ¬ ((fun τ : ℝ ↦ W τ P - eulerAdvectionUpdate u (W 0) τ P) =O[𝓝 0] fun τ ↦ τ ^ 3)) := by
  intro u W
  have hu_eq : u = id := by ext w i; fin_cases i; simp [u]
  have hW_eq : W = burgersRarefaction (d := 1) := by
    ext t x i; fin_cases i; simp [W, burgersRarefaction_def, div_eq_inv_mul]
  have hcW : ContDiffAt ℝ 3 (Function.uncurry W) (0, P) :=
    hW_eq ▸ contDiffAt_burgersRarefaction P
  have hcu : ContDiffAt ℝ 2 u (W 0 P) := hu_eq ▸ contDiffAt_id
  have hpde : ∀ᶠ q : ℝ × (Fin 1 → ℝ) in 𝓝 (0, P),
      deriv (fun t ↦ W t q.2) q.1 + fderiv ℝ (W q.1) q.2 (u (W q.1 q.2)) = 0 := by
    simpa only [hW_eq, hu_eq, id_eq] using burgersRarefaction_pde_eventually P
  refine ⟨hcW, hcu, hpde, picardAdvectionUpdate_sub_isBigO hcW hcu hpde, ?_, ?_⟩
  · have herr : (fun τ : ℝ ↦ (W τ P - eulerAdvectionUpdate u (W 0) τ P) 0) =ᶠ[𝓝 0]
        fun τ ↦ P 0 * (1 + τ)⁻¹ - P 0 * (1 - τ) := by
      filter_upwards with τ
      simp only [Pi.sub_apply, hW_eq, hu_eq, burgersRarefaction_def, eulerAdvectionUpdate_def,
        id_eq, Pi.smul_apply, smul_eq_mul]; ring
    have hd1 : (deriv fun s : ℝ ↦ P 0 * (1 + s)⁻¹ - P 0 * (1 - s)) =ᶠ[𝓝 0]
        fun τ ↦ -P 0 * (1 + τ)⁻¹ ^ 2 + P 0 := by
      have hopen : IsOpen {τ : ℝ | 1 + τ ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add continuous_id)
      filter_upwards [hopen.mem_nhds (by norm_num : 1 + (0 : ℝ) ≠ 0)] with τ hτ
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 τ := by
        simpa using (hasDerivAt_id τ).const_add 1
      have h1 : HasDerivAt (fun s : ℝ ↦ P 0 * (1 + s)⁻¹) (P 0 * (-1 / (1 + τ) ^ 2)) τ :=
        (hlin.fun_inv hτ).const_mul (P 0)
      have h2 : HasDerivAt (fun s : ℝ ↦ P 0 * (1 - s)) (P 0 * (-1)) τ :=
        ((hasDerivAt_id τ).const_sub 1).const_mul (P 0)
      rw [(h1.fun_sub h2).deriv]; field_simp [hτ]; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, (herr.deriv.trans hd1).deriv_eq]
    have hlin0 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hinv0 : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1) 0 := by
      convert hlin0.fun_inv (by norm_num) using 1; norm_num
    have hsq0 : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹ ^ 2) (-2) 0 := by
      convert hinv0.pow 2 using 1; norm_num
    have htot : HasDerivAt (fun s : ℝ ↦ -P 0 * (1 + s)⁻¹ ^ 2 + P 0) (2 * P 0) 0 := by
      convert (hsq0.const_mul (-P 0)).fun_add (hasDerivAt_const (0 : ℝ) (P 0)) using 1; ring
    exact htot.deriv
  · intro hP0 hbigO
    obtain ⟨C, hC⟩ := hbigO.bound
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hC
    let τ : ℝ := min (r / 2) (min (1 / 2) (|P 0| / (4 * (|C| + 1))))
    have hτ_pos : 0 < τ :=
      lt_min (half_pos hr_pos) (lt_min (by norm_num) (div_pos (abs_pos.mpr hP0) (by positivity)))
    have hτ_half : τ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hτ_C : τ ≤ |P 0| / (4 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hbound : ‖W τ P - eulerAdvectionUpdate u (W 0) τ P‖ ≤ C * ‖τ ^ 3‖ := hr <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hval : (W τ P - eulerAdvectionUpdate u (W 0) τ P) 0 = P 0 * τ ^ 2 / (1 + τ) := by
      simp only [Pi.sub_apply, hW_eq, hu_eq, burgersRarefaction_def, eulerAdvectionUpdate_def,
        id_eq, Pi.smul_apply, smul_eq_mul]
      have h1 : 1 + τ ≠ 0 := by linarith
      field_simp [h1]; ring
    have hnorm_ge : |P 0| * τ ^ 2 / (1 + τ) ≤ ‖W τ P - eulerAdvectionUpdate u (W 0) τ P‖ := by
      have hcoord := norm_le_pi_norm (W τ P - eulerAdvectionUpdate u (W 0) τ P) 0
      rw [hval, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, sq_abs,
        abs_of_pos (by linarith : 0 < 1 + τ)] at hcoord
      exact hcoord
    have hlo : |P 0| * τ ^ 2 / 2 ≤ |P 0| * τ ^ 2 / (1 + τ) := by gcongr; linarith
    have hhi : C * ‖τ ^ 3‖ ≤ (|C| + 1) * τ ^ 3 := by
      rw [norm_pow, Real.norm_eq_abs, abs_of_pos hτ_pos]
      exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
    have hcancel : |P 0| / 2 ≤ (|C| + 1) * τ := by
      have hineq := (hlo.trans hnorm_ge).trans (hbound.trans hhi)
      have hpos2 : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
      nlinarith
    have hC1_ne : |C| + 1 ≠ 0 := by positivity
    have hstrict : (|C| + 1) * τ ≤ |P 0| / 4 :=
      (mul_le_mul_of_nonneg_left hτ_C (by positivity)).trans_eq (by field_simp [hC1_ne])
    linarith [abs_pos.mpr hP0]

end BurgersCounterexample

end NumericalAnalysis
