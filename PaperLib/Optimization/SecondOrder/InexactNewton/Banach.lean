/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Banach-Space Inexact Newton Methods: Local Convergence, Forcing Terms, and Hermite Backtracking

Banach- and Hilbert-space theory for inexact Newton methods $F'(x_j) s_j = -F(x_j) + r_j$ with
$\|r_j\| \le \eta_j \|F(x_j)\|$, covering Dembo--Eisenstat--Steihaug local linear, superlinear,
and quadratic convergence in the affine-invariant $L_\star$-norm, Kantorovich exact-Newton
specialization, Eisenstat--Walker Choice 1 and Choice 2 forcing rules with safeguards and Fibonacci
$R$-superlinear order, Hermite quadratic backtracking, and Armijo step existence.

## Main definitions

* `PaperLib.Optimization.InexactNewton.inexactResidual`,
  `PaperLib.Optimization.InexactNewton.IsInexactStep`,
  `PaperLib.Optimization.InexactNewton.IsInexactNewtonSeq`,
  `PaperLib.Optimization.InexactNewton.IsDampedInexactNewtonSeq`.
* `PaperLib.Optimization.InexactNewton.hermiteQuadInterp`,
  `PaperLib.Optimization.InexactNewton.hermiteQuadMinStep`.
* `PaperLib.Optimization.InexactNewton.ewForcingChoice1`,
  `PaperLib.Optimization.InexactNewton.ewForcingChoice1Safeguard`,
  `PaperLib.Optimization.InexactNewton.ewForcingChoice2`,
  `PaperLib.Optimization.InexactNewton.ewForcingChoice2Safeguard`,
  `PaperLib.Optimization.InexactNewton.clampForcing`.

## Main results

* `PaperLib.Optimization.InexactNewton.IsInexactStep.smul`,
  `PaperLib.Optimization.InexactNewton.HasKantorovichConditionOn.isInexactNewtonSeq`,
  `PaperLib.Optimization.InexactNewton.IsDampedInexactNewtonSeq.to_unit_step`,
  `PaperLib.Optimization.InexactNewton.IsDampedInexactNewtonSeq.tendsto_apply_zero`.
* `PaperLib.Optimization.InexactNewton.norm_sub_sub_fderiv_le_of_lip`,
  `PaperLib.Optimization.InexactNewton.norm_apply_sub_equiv_le_of_closedBall`,
  `PaperLib.Optimization.InexactNewton.norm_apply_sub_fderiv_le_of_closedBall`,
  `PaperLib.Optimization.InexactNewton.isInvertible_fderiv_of_mem_closedBall`,
  `PaperLib.Optimization.InexactNewton.norm_add_step_sub_le_of_isInexactStep`,
  `PaperLib.Optimization.InexactNewton.norm_equiv_add_step_sub_le_of_isInexactStep`,
  `PaperLib.Optimization.InexactNewton.tendsto_isInexactNewtonSeq_linear`,
  `PaperLib.Optimization.InexactNewton.tendsto_isInexactNewtonSeq_superlinear`,
  `PaperLib.Optimization.InexactNewton.exists_delta_tendsto_isInexactNewtonSeq_superlinear`,
  `PaperLib.Optimization.InexactNewton.isInexactNewtonSeq_quadratic_of_mem_closedBall`,
  `PaperLib.Optimization.InexactNewton.tendsto_isInexactNewtonSeq_quadratic`.
* `PaperLib.Optimization.InexactNewton.hermiteQuadMinStep_mem_Ioc`,
  `PaperLib.Optimization.InexactNewton.hermiteQuadMinStep_mem_Ioc_of_inexact_armijo`,
  `PaperLib.Optimization.InexactNewton.hasDerivAt_norm_sq_add_smul`,
  `PaperLib.Optimization.InexactNewton.inner_le_neg_one_sub_mul_norm_sq_of_isInexactStep`,
  `PaperLib.Optimization.InexactNewton.exists_armijo_damping_step`,
  `PaperLib.Optimization.InexactNewton.exists_armijo_scaled_inexact_step`.
* `PaperLib.Optimization.InexactNewton.ewForcingChoice1_le_of_isInexactStep`,
  `PaperLib.Optimization.InexactNewton.ewForcingChoice1_le_mul_norm_sub`,
  `PaperLib.Optimization.InexactNewton.ewForcingChoice2_le_of_mem_closedBall`,
  `PaperLib.Optimization.InexactNewton.tendsto_safeguarded_choice1_forcing_zero`,
  `PaperLib.Optimization.InexactNewton.tendsto_safeguarded_choice2_forcing_zero`,
  `PaperLib.Optimization.InexactNewton.ewForcingChoice1_two_step_fib`.

## References

* R. S. Dembo, S. C. Eisenstat, and T. Steihaug, *Inexact Newton Methods*,
  SIAM J. Numer. Anal. 19 (1982), no. 2, 400–408, `doi:10.1137/0719025`.
* S. C. Eisenstat and H. F. Walker, *Globally Convergent Inexact Newton Methods*,
  SIAM J. Optim. 4 (1994), no. 2, 393–422, `doi:10.1137/0804022`.
* S. C. Eisenstat and H. F. Walker, *Choosing the Forcing Terms in an Inexact Newton Method*,
  SIAM J. Sci. Comput. 17 (1996), no. 1, 16–32, `doi:10.1137/0917003`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Optimization.InexactNewton

/-! ### 1. Banach-space inexact Newton steps, residuals, and sequences -/

section InexactStepsAndSequences

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Inexact Newton linear-model residual $L s + F(x)$. -/
def inexactResidual (L : E →L[ℝ] F') (F : E → F') (x s : E) : F' := L s + F x

theorem inexactResidual_def (L : E →L[ℝ] F') (F : E → F') (x s : E) :
    inexactResidual L F x s = L s + F x := by rfl

@[simp, grind =] theorem inexactResidual_zero_right (L : E →L[ℝ] F') (F : E → F') (x : E) :
    inexactResidual L F x 0 = F x := by simp [inexactResidual_def]

@[simp, grind =] theorem inexactResidual_neg_inverse {L : E →L[ℝ] F'} (hL : L.IsInvertible)
    (F : E → F') (x : E) : inexactResidual L F x (-L.inverse (F x)) = 0 := by
  rw [inexactResidual_def, map_neg, hL.self_apply_inverse, neg_add_cancel]

/-- Norm of `inexactResidual` vanishes on an exact Newton step $-L^{-1} F(x)$. -/
theorem norm_inexactResidual_exact {L : E →L[ℝ] F'} (hL : L.IsInvertible) (F : E → F') (x : E) :
    ‖inexactResidual L F x (-L.inverse (F x))‖ = 0 := by simp [hL]

/-- Dembo--Eisenstat--Steihaug inexact Newton condition $\|L s + F(x)\| \le \eta \|F(x)\|$. -/
def IsInexactStep (L : E →L[ℝ] F') (F : E → F') (x s : E) (η : ℝ) : Prop :=
  ‖L s + F x‖ ≤ η * ‖F x‖

theorem isInexactStep_def (L : E →L[ℝ] F') (F : E → F') (x s : E) (η : ℝ) :
    IsInexactStep L F x s η = (‖L s + F x‖ ≤ η * ‖F x‖) := by rfl

@[grind =] theorem isInexactStep_iff (L : E →L[ℝ] F') (F : E → F') (x s : E) (η : ℝ) :
    IsInexactStep L F x s η ↔ ‖L s + F x‖ ≤ η * ‖F x‖ := Iff.rfl

theorem IsInexactStep.mono {L : E →L[ℝ] F'} {F : E → F'} {x s : E} {η η' : ℝ}
    (h : IsInexactStep L F x s η) (hη : η ≤ η') : IsInexactStep L F x s η' :=
  ((isInexactStep_iff _ _ _ _ _).mp h).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))

/-- Damping $s \mapsto \theta s$ ($\theta \in [0, 1]$) preserves `IsInexactStep` with updated
forcing term $1 - \theta (1 - \eta)$. -/
theorem IsInexactStep.smul {L : E →L[ℝ] F'} {F : E → F'} {x s : E} {η θ : ℝ}
    (h : IsInexactStep L F x s η) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsInexactStep L F x (θ • s) (1 - θ * (1 - η)) := by
  rw [isInexactStep_iff] at h ⊢
  rw [show L (θ • s) + F x = θ • (L s + F x) + (1 - θ) • F x by
    rw [map_smul, smul_add, sub_smul, one_smul]; abel]
  calc ‖θ • (L s + F x) + (1 - θ) • F x‖
      ≤ ‖θ • (L s + F x)‖ + ‖(1 - θ) • F x‖ := norm_add_le _ _
    _ = θ * ‖L s + F x‖ + (1 - θ) * ‖F x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg (sub_nonneg.mpr hθ1)]
    _ ≤ θ * (η * ‖F x‖) + (1 - θ) * ‖F x‖ := add_le_add (mul_le_mul_of_nonneg_left h hθ0) le_rfl
    _ = (1 - θ * (1 - η)) * ‖F x‖ := by ring

theorem isInexactStep_exact {L : E →L[ℝ] F'} (hL : L.IsInvertible) (F : E → F') (x : E) {η : ℝ}
    (hη : 0 ≤ η) : IsInexactStep L F x (-L.inverse (F x)) η := by
  rw [isInexactStep_iff, ← inexactResidual_def, inexactResidual_neg_inverse hL, norm_zero]
  exact mul_nonneg hη (norm_nonneg _)

theorem isInexactStep_newtonStep {F : E → F'} {x : E} (hL : (fderiv ℝ F x).IsInvertible) :
    IsInexactStep (fderiv ℝ F x) F x (PaperLib.Optimization.newtonStep F x - x) 0 := by
  rw [PaperLib.Optimization.newtonStep_def, sub_sub_cancel_left]
  exact isInexactStep_exact hL F x le_rfl

/-- Undamped inexact Newton sequence $(x_j, s_j, \eta_j)_{j \in \mathbb{N}}$ with $x_{j+1} =
x_j + s_j$, $\eta_j \in [0, 1)$, and $\|DF(x_j) s_j + F(x_j)\| \le \eta_j \|F(x_j)\|$. -/
def IsInexactNewtonSeq (F : E → F') (x s : ℕ → E) (η : ℕ → ℝ) : Prop :=
  ∀ j, x (j + 1) = x j + s j ∧ 0 ≤ η j ∧ η j < 1 ∧
    IsInexactStep (fderiv ℝ F (x j)) F (x j) (s j) (η j)

theorem isInexactNewtonSeq_def (F : E → F') (x s : ℕ → E) (η : ℕ → ℝ) :
    IsInexactNewtonSeq F x s η = ∀ j, x (j + 1) = x j + s j ∧ 0 ≤ η j ∧ η j < 1 ∧
      IsInexactStep (fderiv ℝ F (x j)) F (x j) (s j) (η j) := by rfl

theorem isInexactNewtonSeq_iff (F : E → F') (x s : ℕ → E) (η : ℕ → ℝ) :
    IsInexactNewtonSeq F x s η ↔ ∀ j, x (j + 1) = x j + s j ∧ 0 ≤ η j ∧ η j < 1 ∧
      IsInexactStep (fderiv ℝ F (x j)) F (x j) (s j) (η j) := Iff.rfl

theorem IsInexactNewtonSeq.succ_eq {F : E → F'} {x s : ℕ → E} {η : ℕ → ℝ}
    (h : IsInexactNewtonSeq F x s η) (j : ℕ) : x (j + 1) = x j + s j := (h j).1

theorem IsInexactNewtonSeq.eta_nonneg {F : E → F'} {x s : ℕ → E} {η : ℕ → ℝ}
    (h : IsInexactNewtonSeq F x s η) (j : ℕ) : 0 ≤ η j := (h j).2.1

theorem IsInexactNewtonSeq.eta_lt_one {F : E → F'} {x s : ℕ → E} {η : ℕ → ℝ}
    (h : IsInexactNewtonSeq F x s η) (j : ℕ) : η j < 1 := (h j).2.2.1

theorem IsInexactNewtonSeq.step {F : E → F'} {x s : ℕ → E} {η : ℕ → ℝ}
    (h : IsInexactNewtonSeq F x s η) (j : ℕ) :
    IsInexactStep (fderiv ℝ F (x j)) F (x j) (s j) (η j) := (h j).2.2.2

/-- Every exact Kantorovich sequence `PaperLib.Optimization.newtonIter F x₀` is an
`IsInexactNewtonSeq` with $\eta_j \equiv 0$. -/
theorem HasKantorovichConditionOn.isInexactNewtonSeq [CompleteSpace E] {D : Set E} {x₀ : E}
    {L₀ : E ≃L[ℝ] F'} {η₀ K : ℝ} {F : E → F'}
    (hf : PaperLib.Optimization.HasKantorovichConditionOn D x₀ L₀ η₀ K F) :
    IsInexactNewtonSeq F (PaperLib.Optimization.newtonIter F x₀)
      (fun j ↦ PaperLib.Optimization.newtonIter F x₀ (j + 1) -
        PaperLib.Optimization.newtonIter F x₀ j) (fun _ ↦ 0) := by
  intro j; refine ⟨(add_sub_cancel _ _).symm, le_rfl, zero_lt_one, ?_⟩
  dsimp only; rw [PaperLib.Optimization.newtonIter_succ]
  exact isInexactStep_newtonStep (hf.isInvertible_fderiv_newtonIter j)

/-- Armijo-damped inexact Newton sequence with $\theta_j \in (0, 1]$, $\eta_j \in [0, 1)$,
$x_{j+1} = x_j + \theta_j s_j$, and $\|F(x_{j+1})\| \le (1 - t \theta_j (1 - \eta_j)) \|F(x_j)\|$.
-/
def IsDampedInexactNewtonSeq (F : E → F') (x s : ℕ → E) (θ η : ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ j, θ j ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ η j ∧ η j < 1 ∧
    IsInexactStep (fderiv ℝ F (x j)) F (x j) (s j) (η j) ∧ x (j + 1) = x j + θ j • s j ∧
    ‖F (x (j + 1))‖ ≤ (1 - t * θ j * (1 - η j)) * ‖F (x j)‖

theorem isDampedInexactNewtonSeq_def (F : E → F') (x s : ℕ → E) (θ η : ℕ → ℝ) (t : ℝ) :
    IsDampedInexactNewtonSeq F x s θ η t =
      ∀ j, θ j ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ η j ∧ η j < 1 ∧
        IsInexactStep (fderiv ℝ F (x j)) F (x j) (s j) (η j) ∧
        x (j + 1) = x j + θ j • s j ∧
        ‖F (x (j + 1))‖ ≤ (1 - t * θ j * (1 - η j)) * ‖F (x j)‖ := by rfl

theorem isDampedInexactNewtonSeq_iff (F : E → F') (x s : ℕ → E)
    (θ η : ℕ → ℝ) (t : ℝ) :
    IsDampedInexactNewtonSeq F x s θ η t ↔
      ∀ j, θ j ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ η j ∧ η j < 1 ∧
        IsInexactStep (fderiv ℝ F (x j)) F (x j) (s j) (η j) ∧
        x (j + 1) = x j + θ j • s j ∧
        ‖F (x (j + 1))‖ ≤ (1 - t * θ j * (1 - η j)) * ‖F (x j)‖ := Iff.rfl

/-- Absorbing $\theta_j$ into $s'_j = \theta_j s_j$ and $\eta'_j = 1 - \theta_j (1 - \eta_j)$ yields
a unit-step `IsDampedInexactNewtonSeq`. -/
theorem IsDampedInexactNewtonSeq.to_unit_step {F : E → F'} {x s : ℕ → E} {θ η : ℕ → ℝ} {t : ℝ}
    (h : IsDampedInexactNewtonSeq F x s θ η t) :
    IsDampedInexactNewtonSeq F x (fun j ↦ θ j • s j) (fun _ ↦ 1)
      (fun j ↦ 1 - θ j * (1 - η j)) t := by
  intro j; obtain ⟨⟨hθ0, hθ1⟩, hη0, hη1, hstep, hx, hdec⟩ := h j
  refine ⟨⟨zero_lt_one, le_rfl⟩, by nlinarith, by linarith [mul_pos hθ0 (sub_pos.mpr hη1)],
    hstep.smul hθ0.le hθ1, by simpa using hx, ?_⟩
  rw [show 1 - t * 1 * (1 - (1 - θ j * (1 - η j))) = 1 - t * θ j * (1 - η j) by ring]; exact hdec

/-- Geometric residual convergence $\|F(x_j)\| \le q^j \|F(x_0)\| \to 0$ under uniform bounds
$\theta_j \ge \theta_{\min} > 0$ and $\eta_j \le \bar\eta < 1$. -/
theorem IsDampedInexactNewtonSeq.tendsto_apply_zero {F : E → F'} {x s : ℕ → E}
    {θ η : ℕ → ℝ} {t θ_min η_bar : ℝ} (h : IsDampedInexactNewtonSeq F x s θ η t)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hθ_min : 0 < θ_min) (hθ : ∀ j, θ_min ≤ θ j)
    (hη1 : η_bar < 1) (hη : ∀ j, η j ≤ η_bar) :
    let q := 1 - t * θ_min * (1 - η_bar)
    0 ≤ q ∧ q < 1 ∧ (∀ j, ‖F (x j)‖ ≤ q ^ j * ‖F (x 0)‖) ∧
      Tendsto (fun j ↦ F (x j)) atTop (𝓝 0) := by
  intro q
  have hη_ge0 : 0 ≤ η_bar := (h 0).2.1.trans (hη 0)
  have hq0 : 0 ≤ q := by
    have h1 : t * θ_min ≤ 1 :=
      (mul_le_mul ht1 ((hθ 0).trans (h 0).1.2) hθ_min.le zero_le_one).trans_eq (one_mul _)
    have h2 : t * θ_min * (1 - η_bar) ≤ 1 :=
      (mul_le_mul h1 (by linarith : 1 - η_bar ≤ 1) (sub_nonneg.mpr hη1.le)
        zero_le_one).trans_eq (one_mul _)
    dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith [mul_pos (mul_pos ht0 hθ_min) (sub_pos.mpr hη1)]
  have hind : ∀ j, ‖F (x j)‖ ≤ q ^ j * ‖F (x 0)‖ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨⟨hθ0, _⟩, _, _, _, _, hdec⟩ := h j
      have hfac : 1 - t * θ j * (1 - η j) ≤ q := by
        have := mul_le_mul (hθ j) (sub_le_sub_left (hη j) 1) (sub_nonneg.mpr hη1.le) hθ0.le
        dsimp [q]; nlinarith
      calc ‖F (x (j + 1))‖ ≤ (1 - t * θ j * (1 - η j)) * ‖F (x j)‖ := hdec
        _ ≤ q * (q ^ j * ‖F (x 0)‖) := (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left ih hq0)
        _ = q ^ (j + 1) * ‖F (x 0)‖ := by rw [pow_succ']; ring
  refine ⟨hq0, hq1, hind, tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hind ?_)⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖F (x 0)‖

end InexactStepsAndSequences

/-! ### 2. Dembo--Eisenstat--Steihaug local convergence on Banach spaces -/

section BanachLocalConvergence

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Quadratic Taylor remainder bound $\|F(y) - F(x) - DF(x)(y - x)\| \le \frac{K}{2} \|y - x\|^2$
on any convex set where $DF$ is $K$-Lipschitz. -/
theorem norm_sub_sub_fderiv_le_of_lip {F : E → F'} {D : Set E} {K : ℝ} (hD : Convex ℝ D)
    (hDiff : ∀ z ∈ D, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ D, ∀ v ∈ D, ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ K / 2 * ‖y - x‖ ^ 2 := by
  let v := y - x; let γ : ℝ → E := fun t ↦ x + t • v
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦ by
    rw [show γ t = (1 - t) • x + t • y by simp only [γ, v, smul_sub, sub_smul, one_smul]; abel]
    exact hD hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  let φ : ℝ → F' := fun t ↦ F (γ t) - F x - t • fderiv ℝ F x v
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ((fderiv ℝ F (γ t) - fderiv ℝ F x) v) t :=
    fun t ht ↦ (((hDiff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t)).sub_const (F x)).sub (by simpa using (hasDerivAt_id t).smul_const _)
  have hBnd : ∀ t : ℝ, HasDerivAt (fun s ↦ K / 2 * ‖v‖ ^ 2 * s ^ 2) (K * ‖v‖ ^ 2 * t) t :=
    fun t ↦ by convert (hasDerivAt_pow 2 t).const_mul (K / 2 * ‖v‖ ^ 2) using 1; simp; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖(fderiv ℝ F (γ t) - fderiv ℝ F x) v‖ ≤ K * ‖v‖ ^ 2 * t :=
    fun t ht ↦ (((fderiv ℝ F (γ t) - fderiv ℝ F x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hLip x hx (γ t) (hγ_mem t (Ico_subset_Icc_self ht)))
        (norm_nonneg v))).trans_eq (by
          rw [show ‖γ t - x‖ = t * ‖v‖ by simp [γ, norm_smul, abs_of_nonneg ht.1]]; ring)
  simpa [φ, γ, v] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, γ]) hBnd hbound (right_mem_Icc.mpr zero_le_one)

/-- Quadratic linearization error $\|F(x) - L_\star(x - x_\star)\| \le \frac{K}{2}
\|x - x_\star\|^2$ on $\overline{B}(x_\star, r)$. -/
theorem norm_apply_sub_equiv_le_of_closedBall {F : E → F'} {x_star : E} {L_star : E ≃L[ℝ] F'}
    {r K : ℝ} (hr : 0 < r) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    {x : E} (hx : x ∈ Metric.closedBall x_star r) :
    ‖F x - L_star (x - x_star)‖ ≤ K / 2 * ‖x - x_star‖ ^ 2 := by
  have h := norm_sub_sub_fderiv_le_of_lip (convex_closedBall x_star r) hDiff hLip
    (Metric.mem_closedBall_self hr.le) hx
  rwa [hroot, sub_zero, hderiv.fderiv] at h

/-- Reverse Taylor bound $\|F(x) - DF(x)(x - x_\star)\| \le \frac{K}{2} \|x - x_\star\|^2$ on
$\overline{B}(x_\star, r)$. -/
theorem norm_apply_sub_fderiv_le_of_closedBall {F : E → F'} {x_star : E} {r K : ℝ}
    (hr : 0 < r) (hroot : F x_star = 0)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    {x : E} (hx : x ∈ Metric.closedBall x_star r) :
    ‖F x - fderiv ℝ F x (x - x_star)‖ ≤ K / 2 * ‖x - x_star‖ ^ 2 := by
  have h := norm_sub_sub_fderiv_le_of_lip (convex_closedBall x_star r) hDiff hLip hx
    (Metric.mem_closedBall_self hr.le)
  rwa [hroot, zero_sub, show x_star - x = -(x - x_star) by abel, map_neg, sub_neg_eq_add,
    show -F x + fderiv ℝ F x (x - x_star) = -(F x - fderiv ℝ F x (x - x_star)) by abel,
    norm_neg, norm_neg] at h

private lemma norm_sub_le_symm_norm_equiv (L_star : E ≃L[ℝ] F') (v : E) :
    ‖v‖ ≤ ‖(L_star.symm : F' →L[ℝ] E)‖ * ‖L_star v‖ := by
  conv_lhs => rw [← L_star.symm_apply_apply v]
  exact (L_star.symm : F' →L[ℝ] E).le_opNorm _

private lemma norm_apply_le_of_closedBall {F : E → F'} {x_star : E} {L_star : E ≃L[ℝ] F'}
    {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    {x : E} (hx : x ∈ Metric.closedBall x_star r) :
    ‖F x‖ ≤ (‖(L_star : E →L[ℝ] F')‖ + K / 2 * r) * ‖x - x_star‖ := by
  have hdist : ‖x - x_star‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hquad := norm_apply_sub_equiv_le_of_closedBall hr hroot hderiv hDiff hLip hx
  calc ‖F x‖ = ‖L_star (x - x_star) + (F x - L_star (x - x_star))‖ := by congr 1; abel
    _ ≤ ‖(L_star : E →L[ℝ] F')‖ * ‖x - x_star‖ + K / 2 * (r * ‖x - x_star‖) :=
        (norm_add_le _ _).trans (add_le_add ((L_star : E →L[ℝ] F').le_opNorm _)
          (hquad.trans (by rw [sq]; gcongr)))
    _ = (‖(L_star : E →L[ℝ] F')‖ + K / 2 * r) * ‖x - x_star‖ := by ring

private lemma norm_apply_equiv_bounds {F : E → F'} {x_star : E} {L_star : E ≃L[ℝ] F'}
    {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    {x : E} (hx : x ∈ Metric.closedBall x_star r) :
    (1 - K / 2 * ‖(L_star.symm : F' →L[ℝ] E)‖ * r) * ‖L_star (x - x_star)‖ ≤ ‖F x‖ ∧
      ‖F x‖ ≤ (1 + K / 2 * ‖(L_star.symm : F' →L[ℝ] E)‖ * r) * ‖L_star (x - x_star)‖ := by
  have hdist : ‖x - x_star‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hquad : ‖F x - L_star (x - x_star)‖ ≤
      (K / 2 * ‖(L_star.symm : F' →L[ℝ] E)‖ * r) * ‖L_star (x - x_star)‖ :=
    (norm_apply_sub_equiv_le_of_closedBall hr hroot hderiv hDiff hLip hx).trans <| by
      calc K / 2 * ‖x - x_star‖ ^ 2 = K / 2 * ‖x - x_star‖ * ‖x - x_star‖ := by ring
        _ ≤ K / 2 * r * (‖(L_star.symm : F' →L[ℝ] E)‖ * ‖L_star (x - x_star)‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdist (by positivity))
              (norm_sub_le_symm_norm_equiv L_star _) (norm_nonneg _) (by positivity)
        _ = (K / 2 * ‖(L_star.symm : F' →L[ℝ] E)‖ * r) * ‖L_star (x - x_star)‖ := by ring
  have hlo : ‖L_star (x - x_star)‖ ≤ ‖F x‖ + ‖F x - L_star (x - x_star)‖ := by
    calc ‖L_star (x - x_star)‖ = ‖F x + (L_star (x - x_star) - F x)‖ := by congr 1; abel
      _ ≤ ‖F x‖ + ‖F x - L_star (x - x_star)‖ := by rw [norm_sub_rev]; exact norm_add_le _ _
  have hhi : ‖F x‖ ≤ ‖L_star (x - x_star)‖ + ‖F x - L_star (x - x_star)‖ := by
    calc ‖F x‖ = ‖L_star (x - x_star) + (F x - L_star (x - x_star))‖ := by congr 1; abel
      _ ≤ ‖L_star (x - x_star)‖ + ‖F x - L_star (x - x_star)‖ := norm_add_le _ _
  exact ⟨by linarith, by linarith⟩

/-- Perturbation invertibility and Neumann norm bound for $DF(x)$ on $\overline{B}(x_\star, r)$
whenever $\|L_\star^{-1}\| K r < 1$. -/
theorem isInvertible_fderiv_of_mem_closedBall [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hrK : ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r) < 1)
    {x : E} (hx : x ∈ Metric.closedBall x_star r) :
    (fderiv ℝ F x).IsInvertible ∧ ‖(fderiv ℝ F x).inverse‖ ≤
      ‖(L_star.symm : F' →L[ℝ] E)‖ / (1 - ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r)) := by
  have hL_inv : (L_star : E →L[ℝ] F').IsInvertible := ContinuousLinearMap.isInvertible_equiv
  have hL_norm : ‖(L_star : E →L[ℝ] F').inverse‖ ≤ ‖(L_star.symm : F' →L[ℝ] E)‖ := by
    rw [ContinuousLinearMap.inverse_equiv]
  have hdiff_le : ‖fderiv ℝ F x - (L_star : E →L[ℝ] F')‖ ≤ K * r := by
    rw [← hderiv.fderiv]
    have hdist : ‖x - x_star‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
    exact (hLip x_star (Metric.mem_closedBall_self hr.le) x hx).trans
      (mul_le_mul_of_nonneg_left hdist hK)
  have hlt : ‖(L_star.symm : F' →L[ℝ] E)‖ * ‖fderiv ℝ F x - (L_star : E →L[ℝ] F')‖ < 1 :=
    (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)).trans_lt hrK
  refine ⟨hL_inv.of_mul_norm_sub_lt hL_norm hlt,
    (hL_inv.norm_inverse_le_of_mul_norm_sub_lt hL_norm hlt).trans ?_⟩
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hrK)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)) 1)

private lemma norm_step_le_of_isInexactStep {L : E →L[ℝ] F'} {F : E → F'} {x s : E} {η M : ℝ}
    (hM : 0 ≤ M) (hinv : L.IsInvertible) (hinv_le : ‖L.inverse‖ ≤ M)
    (hstep : IsInexactStep L F x s η) : ‖s‖ ≤ M * (1 + η) * ‖F x‖ := by
  rw [show s = L.inverse ((L s + F x) - F x) by rw [add_sub_cancel_right, hinv.inverse_apply_self]]
  exact (L.inverse.le_opNorm _).trans ((mul_le_mul hinv_le ((norm_sub_le _ _).trans
    (add_le_add ((isInexactStep_iff _ _ _ _ _).mp hstep) le_rfl)) (norm_nonneg _) hM).trans_eq
    (by ring))

/-- Single-step raw-norm contraction bound for an inexact Newton step on $\overline{B}(x_\star, r)$.
-/
theorem norm_add_step_sub_le_of_isInexactStep [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K η : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hrK : ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r) < 1)
    {x s : E} (hx : x ∈ Metric.closedBall x_star r) (hη : 0 ≤ η)
    (hstep : IsInexactStep (fderiv ℝ F x) F x s η) :
    let M := ‖(L_star.symm : F' →L[ℝ] E)‖ / (1 - ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r))
    ‖x + s - x_star‖ ≤ M * (η * ‖F x‖ + K / 2 * ‖x - x_star‖ ^ 2) ∧
      ‖x + s - x_star‖ ≤ M * (η * (‖(L_star : E →L[ℝ] F')‖ + K / 2 * r) +
        K / 2 * ‖x - x_star‖) * ‖x - x_star‖ := by
  intro M
  obtain ⟨hinv, hinv_le⟩ := isInvertible_fderiv_of_mem_closedBall hr hK hderiv hLip hrK hx
  have h1 : ‖x + s - x_star‖ ≤ M * (η * ‖F x‖ + K / 2 * ‖x - x_star‖ ^ 2) := by
    rw [show x + s - x_star = (fderiv ℝ F x).inverse
        ((fderiv ℝ F x s + F x) - (F x - fderiv ℝ F x (x - x_star))) by
      rw [show (fderiv ℝ F x s + F x) - (F x - fderiv ℝ F x (x - x_star)) =
          fderiv ℝ F x (x + s - x_star) by
        rw [show x + s - x_star = (x - x_star) + s by abel, map_add]; abel,
        hinv.inverse_apply_self]]
    exact ((fderiv ℝ F x).inverse.le_opNorm _).trans (mul_le_mul hinv_le ((norm_sub_le _ _).trans
      (add_le_add ((isInexactStep_iff _ _ _ _ _).mp hstep)
        (norm_apply_sub_fderiv_le_of_closedBall hr hroot hDiff hLip hx)))
      (norm_nonneg _) (by positivity))
  refine ⟨h1, h1.trans ?_⟩
  have hFx := norm_apply_le_of_closedBall hr hK hroot hderiv hDiff hLip hx
  calc M * (η * ‖F x‖ + K / 2 * ‖x - x_star‖ ^ 2)
      ≤ M * (η * ((‖(L_star : E →L[ℝ] F')‖ + K / 2 * r) * ‖x - x_star‖) +
          K / 2 * ‖x - x_star‖ * ‖x - x_star‖) := by
        rw [show K / 2 * ‖x - x_star‖ ^ 2 = K / 2 * ‖x - x_star‖ * ‖x - x_star‖ by ring]; gcongr
    _ = M * (η * (‖(L_star : E →L[ℝ] F')‖ + K / 2 * r) + K / 2 * ‖x - x_star‖) * ‖x - x_star‖ := by
        ring

/-- Single-step contraction estimate in the affine-invariant $L_\star$-norm
$\|L_\star(x + s - x_\star)\| \le (\eta + C_\star \|x - x_\star\|) \|L_\star(x - x_\star)\|$. -/
theorem norm_equiv_add_step_sub_le_of_isInexactStep [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K η : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hrK : ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r) < 1)
    {x s : E} (hx : x ∈ Metric.closedBall x_star r) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hstep : IsInexactStep (fderiv ℝ F x) F x s η) :
    let m_star := ‖(L_star.symm : F' →L[ℝ] E)‖
    let M := m_star / (1 - m_star * (K * r))
    let C_star := K * m_star + 2 * K * M * (1 + K / 2 * m_star * r)
    ‖L_star (x + s - x_star)‖ ≤ (η + C_star * ‖x - x_star‖) * ‖L_star (x - x_star)‖ := by
  intro m_star M C_star
  obtain ⟨hinv, hinv_le⟩ := isInvertible_fderiv_of_mem_closedBall hr hK hderiv hLip hrK hx
  have hM0 : 0 ≤ M := div_nonneg (norm_nonneg _) (sub_pos.mpr hrK).le
  have hs_le : ‖s‖ ≤ M * 2 * (1 + K / 2 * m_star * r) * ‖L_star (x - x_star)‖ := by
    have hns := norm_step_le_of_isInexactStep hM0 hinv hinv_le hstep
    have h2 : (1 + η) * ‖F x‖ ≤ 2 * (1 + K / 2 * m_star * r) * ‖L_star (x - x_star)‖ :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (norm_apply_equiv_bounds hr hK hroot hderiv hDiff hLip hx).2
          zero_le_two).trans_eq (by ring))
    exact (hns.trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h2 hM0).trans_eq (by ring))
  have h2 : ‖F x - L_star (x - x_star)‖ ≤ K / 2 * m_star * ‖x - x_star‖ * ‖L_star (x - x_star)‖ :=
    (norm_apply_sub_equiv_le_of_closedBall hr hroot hderiv hDiff hLip hx).trans <| by
      calc K / 2 * ‖x - x_star‖ ^ 2 = K / 2 * ‖x - x_star‖ * ‖x - x_star‖ := by ring
        _ ≤ K / 2 * ‖x - x_star‖ * (m_star * ‖L_star (x - x_star)‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le_symm_norm_equiv L_star _) (by positivity)
        _ = K / 2 * m_star * ‖x - x_star‖ * ‖L_star (x - x_star)‖ := by ring
  have h1 : ‖fderiv ℝ F x s + F x‖ ≤
      η * ‖L_star (x - x_star)‖ + K / 2 * m_star * ‖x - x_star‖ * ‖L_star (x - x_star)‖ := by
    have hFx_est : ‖F x‖ ≤ ‖L_star (x - x_star)‖ + ‖F x - L_star (x - x_star)‖ := by
      have := norm_add_le (L_star (x - x_star)) (F x - L_star (x - x_star))
      rwa [add_sub_cancel] at this
    have hstep' := ((isInexactStep_iff _ _ _ _ _).mp hstep).trans
      (mul_le_mul_of_nonneg_left (hFx_est.trans (add_le_add le_rfl h2)) hη0)
    nlinarith [show 0 ≤ K / 2 * m_star * ‖x - x_star‖ * ‖L_star (x - x_star)‖ by positivity]
  have h3 : ‖((L_star : E →L[ℝ] F') - fderiv ℝ F x) s‖ ≤
      2 * K * M * (1 + K / 2 * m_star * r) * ‖x - x_star‖ * ‖L_star (x - x_star)‖ := by
    have hop : ‖(L_star : E →L[ℝ] F') - fderiv ℝ F x‖ ≤ K * ‖x - x_star‖ := by
      rw [norm_sub_rev, ← hderiv.fderiv]; exact hLip x_star (Metric.mem_closedBall_self hr.le) x hx
    exact (((L_star : E →L[ℝ] F') - fderiv ℝ F x).le_opNorm s).trans
      ((mul_le_mul hop hs_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [show L_star (x + s - x_star) = (fderiv ℝ F x s + F x) - (F x - L_star (x - x_star)) +
      ((L_star : E →L[ℝ] F') - fderiv ℝ F x) s by
    rw [show x + s - x_star = (x - x_star) + s by abel, map_add]; simp; abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [C_star]; ring))

private lemma half_sub_inv_lip_lt_one (m_star K r : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hm : 0 ≤ m_star) :
    let r₁ := min r (2 * (m_star * K + 1))⁻¹
    0 < r₁ ∧ r₁ ≤ r ∧ m_star * (K * r₁) < 1 := by
  intro r₁; refine ⟨lt_min hr (inv_pos.mpr (by positivity)), min_le_left _ _, ?_⟩
  have hinv : r₁ ≤ (2 * (m_star * K + 1))⁻¹ := min_le_right _ _
  calc m_star * (K * r₁) = (m_star * K) * r₁ := by ring
    _ ≤ (m_star * K) * (2 * (m_star * K + 1))⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; nlinarith [mul_nonneg hm hK]

private lemma mul_div_add_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (b / (a + 1)) ≤ b := by
  have hle : a / (a + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc a * (b / (a + 1)) = (a / (a + 1)) * b := by field_simp [(by positivity : a + 1 ≠ 0)]
    _ ≤ 1 * b := mul_le_mul_of_nonneg_right hle hb
    _ = b := one_mul _

private lemma isInexactNewtonSeq_ball_ind [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K η_bar c : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hroot : F x_star = 0) (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hη0 : 0 ≤ η_bar) (hη1 : η_bar < 1) :
    let r₁ := min r (2 * (‖(L_star.symm : F' →L[ℝ] E)‖ * K + 1))⁻¹
    let M_F := ‖(L_star : E →L[ℝ] F')‖ + K / 2 * r₁
    let scale := max 1 (‖(L_star.symm : F' →L[ℝ] E)‖ * ‖(L_star : E →L[ℝ] F')‖)
    ∃ δ₀ > 0, δ₀ ≤ r₁ ∧ 0 < r₁ ∧ r₁ ≤ r ∧ ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r₁) < 1 ∧
      c * M_F * δ₀ ≤ 1 / 2 ∧
      ∀ {x s : ℕ → E} {η : ℕ → ℝ}, ‖x 0 - x_star‖ ≤ δ₀ / scale →
        IsInexactNewtonSeq F x s η → (∀ j, ‖x j - x_star‖ ≤ δ₀ → η j ≤ η_bar) →
        (∀ j, x j ∈ Metric.closedBall x_star r₁) ∧
        (∀ j, ‖L_star (x (j + 1) - x_star)‖ ≤ ((1 + η_bar) / 2) * ‖L_star (x j - x_star)‖) ∧
        (∀ j, ‖x j - x_star‖ ≤
          ‖(L_star.symm : F' →L[ℝ] E)‖ * ((1 + η_bar) / 2) ^ j * ‖L_star (x 0 - x_star)‖) ∧
        Tendsto x atTop (𝓝 x_star) := by
  intro r₁ M_F scale
  set m_star := ‖(L_star.symm : F' →L[ℝ] E)‖
  obtain ⟨hr₁_pos, hr₁_le, hr₁K⟩ := half_sub_inv_lip_lt_one m_star K r hr hK (norm_nonneg _)
  set C_star := K * m_star + 2 * K * (m_star / (1 - m_star * (K * r₁))) *
    (1 + K / 2 * m_star * r₁)
  have hC_star : 0 ≤ C_star := by positivity
  have hMF0 : 0 ≤ M_F := by positivity
  set δ₀ := min r₁ (min (((1 - η_bar) / 2) / (C_star + 1)) ((1 / 2 : ℝ) / (c * M_F + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min hr₁_pos (lt_min (div_pos (by linarith) (by positivity))
    (div_pos (by norm_num) (by positivity)))
  have hδ₀_r₁ : δ₀ ≤ r₁ := min_le_left _ _
  have hCδ₀ : C_star * δ₀ ≤ (1 - η_bar) / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hC_star).trans
      (mul_div_add_one_le hC_star (by linarith))
  have hcδ₀ : c * M_F * δ₀ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (mul_nonneg hc hMF0)).trans (mul_div_add_one_le (mul_nonneg hc hMF0) (by norm_num))
  refine ⟨δ₀, hδ₀_pos, hδ₀_r₁, hr₁_pos, hr₁_le, hr₁K, hcδ₀, fun {x s η} hx₀ hseq hη_loc ↦ ?_⟩
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set q := (1 + η_bar) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hinit_δ₀ : ‖x 0 - x_star‖ ≤ δ₀ := hx₀.trans (div_le_self hδ₀_pos.le (le_max_left _ _))
  have hL₀_le : m_star * ‖L_star (x 0 - x_star)‖ ≤ δ₀ := by
    calc m_star * ‖L_star (x 0 - x_star)‖
        ≤ m_star * (‖(L_star : E →L[ℝ] F')‖ * ‖x 0 - x_star‖) :=
          mul_le_mul_of_nonneg_left ((L_star : E →L[ℝ] F').le_opNorm _) (norm_nonneg _)
      _ ≤ scale * ‖x 0 - x_star‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ scale * (δ₀ / scale) := mul_le_mul_of_nonneg_left hx₀ hscale_pos.le
      _ = δ₀ := mul_div_cancel₀ _ hscale_pos.ne'
  have hstep_of : ∀ k, ‖x k - x_star‖ ≤ δ₀ →
      ‖L_star (x (k + 1) - x_star)‖ ≤ q * ‖L_star (x k - x_star)‖ := fun k hxk ↦ by
    have hmem : x k ∈ Metric.closedBall x_star r₁ :=
      Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (hxk.trans hδ₀_r₁))
    have hstep := norm_equiv_add_step_sub_le_of_isInexactStep hr₁_pos hK hroot hderiv
      (fun z hz ↦ hDiff z (Metric.closedBall_subset_closedBall hr₁_le hz))
      (fun u hu v hv ↦ hLip u (Metric.closedBall_subset_closedBall hr₁_le hu)
        v (Metric.closedBall_subset_closedBall hr₁_le hv))
      hr₁K hmem (hseq.eta_nonneg k) (hseq.eta_lt_one k).le (hseq.step k)
    rw [← hseq.succ_eq k] at hstep
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := add_le_add (hη_loc k hxk) (mul_le_mul_of_nonneg_left hxk hC_star)
    exact this.trans (by dsimp [q]; linarith)
  have hinv_seq : ∀ j, ‖x j - x_star‖ ≤ δ₀ ∧
      ‖L_star (x j - x_star)‖ ≤ q ^ j * ‖L_star (x 0 - x_star)‖ ∧
      ‖L_star (x (j + 1) - x_star)‖ ≤ q * ‖L_star (x j - x_star)‖ := fun j ↦ by
    induction j with
    | zero => exact ⟨hinit_δ₀, by simp, hstep_of 0 hinit_δ₀⟩
    | succ j ih =>
      have hpow : ‖L_star (x (j + 1) - x_star)‖ ≤ q ^ (j + 1) * ‖L_star (x 0 - x_star)‖ :=
        ih.2.2.trans ((mul_le_mul_of_nonneg_left ih.2.1 hq0).trans_eq (by rw [pow_succ']; ring))
      have hnorm : ‖x (j + 1) - x_star‖ ≤ δ₀ := ((norm_sub_le_symm_norm_equiv L_star _).trans
        (mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_right
          (pow_le_one₀ hq0 hq1.le) (norm_nonneg _))) (norm_nonneg _))).trans
            (by rwa [one_mul])
      exact ⟨hnorm, hpow, hstep_of (j + 1) hnorm⟩
  have hraw : ∀ j, ‖x j - x_star‖ ≤ m_star * q ^ j * ‖L_star (x 0 - x_star)‖ := fun j ↦
    ((norm_sub_le_symm_norm_equiv L_star _).trans
      (mul_le_mul_of_nonneg_left (hinv_seq j).2.1 (norm_nonneg _))).trans_eq (by ring)
  exact ⟨fun j ↦ Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le ((hinv_seq j).1.trans
    hδ₀_r₁)), fun j ↦ (hinv_seq j).2.2, hraw, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) hraw (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0
        hq1).const_mul m_star).mul_const ‖L_star (x 0 - x_star)‖))⟩

/-- **Dembo--Eisenstat--Steihaug Local Linear Convergence**: for any $\bar\eta \in [0, 1)$,
sufficiently close initial iterates converge linearly in the $L_\star$-norm with factor
$(1 + \bar\eta)/2 < 1$. -/
theorem tendsto_isInexactNewtonSeq_linear [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K η_bar : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hη0 : 0 ≤ η_bar) (hη1 : η_bar < 1) :
    ∃ δ > 0, δ ≤ r ∧ ∀ {x s : ℕ → E} {η : ℕ → ℝ},
      ‖x 0 - x_star‖ ≤ δ → IsInexactNewtonSeq F x s η → (∀ j, η j ≤ η_bar) →
        (∀ j, x j ∈ Metric.closedBall x_star r) ∧
        (∀ j, ‖L_star (x (j + 1) - x_star)‖ ≤ ((1 + η_bar) / 2) * ‖L_star (x j - x_star)‖) ∧
        (∀ j, ‖x j - x_star‖ ≤
          ‖(L_star.symm : F' →L[ℝ] E)‖ * ((1 + η_bar) / 2) ^ j * ‖L_star (x 0 - x_star)‖) ∧
        Tendsto x atTop (𝓝 x_star) := by
  obtain ⟨δ₀, hδ₀, hδr₁, _, hr₁_le, _, _, hind⟩ :=
    isInexactNewtonSeq_ball_ind (c := 0) hr hK le_rfl hroot hderiv hDiff hLip hη0 hη1
  set scale := max 1 (‖(L_star.symm : F' →L[ℝ] E)‖ * ‖(L_star : E →L[ℝ] F')‖)
  refine ⟨δ₀ / scale, div_pos hδ₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    ((div_le_self hδ₀.le (le_max_left _ _)).trans hδr₁).trans hr₁_le, fun hx₀ hseq hη_le ↦ ?_⟩
  obtain ⟨hmem₁, hlin, hraw, htend⟩ := hind hx₀ hseq (fun j _ ↦ hη_le j)
  exact ⟨fun j ↦ Metric.closedBall_subset_closedBall hr₁_le (hmem₁ j), hlin, hraw, htend⟩

/-- **Dembo--Eisenstat--Steihaug Superlinear Convergence**: if a convergent sequence remains in
$\overline{B}(x_\star, r)$ with $\|L_\star^{-1}\| K r < 1$ and $\eta_j \to 0$, then
$\|x_{j+1} - x_\star\| / \|x_j - x_\star\| \to 0$. -/
theorem tendsto_isInexactNewtonSeq_superlinear [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hrK : ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r) < 1)
    {x s : ℕ → E} {η : ℕ → ℝ} (hseq : IsInexactNewtonSeq F x s η)
    (hmem : ∀ j, x j ∈ Metric.closedBall x_star r) (hx_tend : Tendsto x atTop (𝓝 x_star))
    (hη_tend : Tendsto η atTop (𝓝 0)) :
    (∀ ε > 0, ∀ᶠ j in atTop, ‖x (j + 1) - x_star‖ ≤ ε * ‖x j - x_star‖) ∧
      Tendsto (fun j ↦ ‖x (j + 1) - x_star‖ / ‖x j - x_star‖) atTop (𝓝 0) := by
  set M := ‖(L_star.symm : F' →L[ℝ] E)‖ / (1 - ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r))
  set M_F := ‖(L_star : E →L[ℝ] F')‖ + K / 2 * r
  have ha_tend : Tendsto (fun j ↦ M * (η j * M_F + K / 2 * ‖x j - x_star‖)) atTop (𝓝 0) := by
    simpa using ((hη_tend.mul_const M_F).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hx_tend).const_mul (K / 2))).const_mul M
  have heps : ∀ ε > 0, ∀ᶠ j in atTop, ‖x (j + 1) - x_star‖ ≤ ε * ‖x j - x_star‖ := fun ε hε ↦ by
    filter_upwards [ha_tend.eventually (Iic_mem_nhds hε)] with j hj
    have h := (norm_add_step_sub_le_of_isInexactStep hr hK hroot hderiv hDiff hLip hrK
      (hmem j) (hseq.eta_nonneg j) (hseq.step j)).2
    rw [← hseq.succ_eq j] at h
    exact h.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  refine ⟨heps, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (heps (ε / 2) (half_pos hε))
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  rcases eq_or_lt_of_le (norm_nonneg (x j - x_star)) with hzero | hpos
  · simp [← hzero, hε]
  · exact ((div_le_iff₀ hpos).mpr (hN j hj)).trans_lt (half_lt_self hε)

/-- Local superlinear convergence from initialization when $\eta_j \le \bar\eta < 1$ and
$\eta_j \to 0$. -/
theorem exists_delta_tendsto_isInexactNewtonSeq_superlinear [CompleteSpace E] {F : E → F'}
    {x_star : E} {L_star : E ≃L[ℝ] F'} {r K η_bar : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hroot : F x_star = 0) (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hη0 : 0 ≤ η_bar) (hη1 : η_bar < 1) :
    ∃ δ > 0, δ ≤ r ∧ ∀ {x s : ℕ → E} {η : ℕ → ℝ},
      ‖x 0 - x_star‖ ≤ δ → IsInexactNewtonSeq F x s η → (∀ j, η j ≤ η_bar) →
        Tendsto η atTop (𝓝 0) →
        Tendsto x atTop (𝓝 x_star) ∧
          (∀ ε > 0, ∀ᶠ j in atTop, ‖x (j + 1) - x_star‖ ≤ ε * ‖x j - x_star‖) := by
  obtain ⟨δ₀, hδ₀, hδr₁, hr₁_pos, hr₁_le, hr₁K, _, hind⟩ :=
    isInexactNewtonSeq_ball_ind (c := 0) hr hK le_rfl hroot hderiv hDiff hLip hη0 hη1
  set scale := max 1 (‖(L_star.symm : F' →L[ℝ] E)‖ * ‖(L_star : E →L[ℝ] F')‖)
  refine ⟨δ₀ / scale, div_pos hδ₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    ((div_le_self hδ₀.le (le_max_left _ _)).trans hδr₁).trans hr₁_le,
    fun hx₀ hseq hη_le hη_tend ↦ ?_⟩
  obtain ⟨hmem₁, _, _, hxtend⟩ := hind hx₀ hseq (fun j _ ↦ hη_le j)
  exact ⟨hxtend, (tendsto_isInexactNewtonSeq_superlinear hr₁_pos hK hroot hderiv
    (fun z hz ↦ hDiff z (Metric.closedBall_subset_closedBall hr₁_le hz))
    (fun u hu v hv ↦ hLip u (Metric.closedBall_subset_closedBall hr₁_le hu)
      v (Metric.closedBall_subset_closedBall hr₁_le hv))
    hr₁K hseq hmem₁ hxtend hη_tend).1⟩

/-- Quadratic step bound along an inexact Newton sequence in $\overline{B}(x_\star, r)$ when
$\eta_j \le c \|F(x_j)\|$. -/
theorem isInexactNewtonSeq_quadratic_of_mem_closedBall [CompleteSpace E] {F : E → F'}
    {x_star : E} {L_star : E ≃L[ℝ] F'} {r K c : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hroot : F x_star = 0) (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hrK : ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r) < 1)
    {x s : ℕ → E} {η : ℕ → ℝ} (hseq : IsInexactNewtonSeq F x s η)
    (hmem : ∀ j, x j ∈ Metric.closedBall x_star r)
    (hη_quad : ∀ j, η j ≤ c * ‖F (x j)‖) :
    ∃ C > 0, ∀ j, ‖x (j + 1) - x_star‖ ≤ C * ‖x j - x_star‖ ^ 2 := by
  set M := ‖(L_star.symm : F' →L[ℝ] E)‖ / (1 - ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r))
  set M_F := ‖(L_star : E →L[ℝ] F')‖ + K / 2 * r
  refine ⟨max 1 (M * (c * M_F ^ 2 + K / 2)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j ↦ ?_⟩
  have h1 := (norm_add_step_sub_le_of_isInexactStep hr hK hroot hderiv hDiff hLip hrK
    (hmem j) (hseq.eta_nonneg j) (hseq.step j)).1
  rw [← hseq.succ_eq j] at h1
  have hFx := norm_apply_le_of_closedBall hr hK hroot hderiv hDiff hLip (hmem j)
  have hM0 : 0 ≤ M := div_nonneg (norm_nonneg _) (sub_pos.mpr hrK).le
  have hηFx : η j * ‖F (x j)‖ ≤ c * M_F ^ 2 * ‖x j - x_star‖ ^ 2 :=
    ((mul_le_mul_of_nonneg_right (hη_quad j) (norm_nonneg _)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hFx 2) hc).trans_eq (by ring))
  exact h1.trans (((mul_le_mul_of_nonneg_left (add_le_add hηFx le_rfl) hM0).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- **Dembo--Eisenstat--Steihaug Local Quadratic Convergence**: if $\eta_j \le c \|F(x_j)\|$, then
sufficiently close initial iterates converge quadratically to $x_\star$. -/
theorem tendsto_isInexactNewtonSeq_quadratic [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K c : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hroot : F x_star = 0) (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖) :
    ∃ δ > 0, δ ≤ r ∧ ∀ {x s : ℕ → E} {η : ℕ → ℝ},
      ‖x 0 - x_star‖ ≤ δ → IsInexactNewtonSeq F x s η → (∀ j, η j ≤ c * ‖F (x j)‖) →
        Tendsto x atTop (𝓝 x_star) ∧
          ∃ C > 0, ∀ j, ‖x (j + 1) - x_star‖ ≤ C * ‖x j - x_star‖ ^ 2 := by
  obtain ⟨δ₀, hδ₀, hδr₁, hr₁_pos, hr₁_le, hr₁K, hcδ₀, hind⟩ :=
    isInexactNewtonSeq_ball_ind (η_bar := 1 / 2) hr hK hc hroot hderiv hDiff hLip
      (by norm_num) (by norm_num)
  set r₁ := min r (2 * (‖(L_star.symm : F' →L[ℝ] E)‖ * K + 1))⁻¹
  set M_F := ‖(L_star : E →L[ℝ] F')‖ + K / 2 * r₁
  set scale := max 1 (‖(L_star.symm : F' →L[ℝ] E)‖ * ‖(L_star : E →L[ℝ] F')‖)
  have hDiff₁ : ∀ z ∈ Metric.closedBall x_star r₁, DifferentiableAt ℝ F z := fun z hz ↦
    hDiff z (Metric.closedBall_subset_closedBall hr₁_le hz)
  have hLip₁ : ∀ u ∈ Metric.closedBall x_star r₁, ∀ v ∈ Metric.closedBall x_star r₁,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖ := fun u hu v hv ↦
    hLip u (Metric.closedBall_subset_closedBall hr₁_le hu)
      v (Metric.closedBall_subset_closedBall hr₁_le hv)
  refine ⟨δ₀ / scale, div_pos hδ₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    ((div_le_self hδ₀.le (le_max_left _ _)).trans hδr₁).trans hr₁_le,
    fun {x s η} hx₀ hseq hη_quad ↦ ?_⟩
  have hη_loc : ∀ j, ‖x j - x_star‖ ≤ δ₀ → η j ≤ 1 / 2 := fun j hxj ↦ by
    have hFx := norm_apply_le_of_closedBall hr₁_pos hK hroot hderiv hDiff₁ hLip₁
      (Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (hxj.trans hδr₁)))
    calc η j ≤ c * ‖F (x j)‖ := hη_quad j
      _ ≤ c * (M_F * ‖x j - x_star‖) := mul_le_mul_of_nonneg_left hFx hc
      _ = c * M_F * ‖x j - x_star‖ := by ring
      _ ≤ c * M_F * δ₀ := mul_le_mul_of_nonneg_left hxj (mul_nonneg hc (by positivity))
      _ ≤ 1 / 2 := hcδ₀
  obtain ⟨hmem₁, _, _, htend⟩ := hind hx₀ hseq hη_loc
  exact ⟨htend, isInexactNewtonSeq_quadratic_of_mem_closedBall hr₁_pos hK hc hroot hderiv
    hDiff₁ hLip₁ hr₁K hseq hmem₁ hη_quad⟩

end BanachLocalConvergence

/-! ### 3. Hermite quadratic backtracking and Armijo step existence -/

section HermiteScalar

/-- Quadratic Hermite interpolant $p(\theta) = g_0 + g'_0 \theta + (g_1 - g_0 - g'_0) \theta^2$. -/
def hermiteQuadInterp (g₀ g'₀ g₁ θ : ℝ) : ℝ := g₀ + g'₀ * θ + (g₁ - g₀ - g'₀) * θ ^ 2

theorem hermiteQuadInterp_def (g₀ g'₀ g₁ θ : ℝ) :
    hermiteQuadInterp g₀ g'₀ g₁ θ = g₀ + g'₀ * θ + (g₁ - g₀ - g'₀) * θ ^ 2 := by rfl

@[simp, grind =] theorem hermiteQuadInterp_zero (g₀ g'₀ g₁ : ℝ) :
    hermiteQuadInterp g₀ g'₀ g₁ 0 = g₀ := by simp [hermiteQuadInterp_def]

@[simp, grind =] theorem hermiteQuadInterp_one (g₀ g'₀ g₁ : ℝ) :
    hermiteQuadInterp g₀ g'₀ g₁ 1 = g₁ := by simp [hermiteQuadInterp_def]

theorem hasDerivAt_hermiteQuadInterp (g₀ g'₀ g₁ θ : ℝ) :
    HasDerivAt (hermiteQuadInterp g₀ g'₀ g₁) (g'₀ + 2 * (g₁ - g₀ - g'₀) * θ) θ := by
  change HasDerivAt (fun t ↦ g₀ + g'₀ * t + (g₁ - g₀ - g'₀) * t ^ 2) _ θ
  have h1 : HasDerivAt (fun t : ℝ ↦ g₀ + g'₀ * t) g'₀ θ := by
    simpa using ((hasDerivAt_id θ).const_mul g'₀).const_add g₀
  have h2 : HasDerivAt (fun t : ℝ ↦ (g₁ - g₀ - g'₀) * t ^ 2) (2 * (g₁ - g₀ - g'₀) * θ) θ := by
    convert (hasDerivAt_pow 2 θ).const_mul (g₁ - g₀ - g'₀) using 1; ring
  exact h1.add h2

theorem hasDerivAt_hermiteQuadInterp_zero (g₀ g'₀ g₁ : ℝ) :
    HasDerivAt (hermiteQuadInterp g₀ g'₀ g₁) g'₀ 0 := by
  simpa using hasDerivAt_hermiteQuadInterp g₀ g'₀ g₁ 0

/-- Stationary minimizer $\theta_\star = -\frac{g'_0}{2 (g_1 - g_0 - g'_0)}$ of `hermiteQuadInterp`.
-/
def hermiteQuadMinStep (g₀ g'₀ g₁ : ℝ) : ℝ := -g'₀ / (2 * (g₁ - g₀ - g'₀))

theorem hermiteQuadMinStep_def (g₀ g'₀ g₁ : ℝ) :
    hermiteQuadMinStep g₀ g'₀ g₁ = -g'₀ / (2 * (g₁ - g₀ - g'₀)) := by rfl

theorem deriv_hermiteQuadInterp_minStep_eq_zero {g₀ g'₀ g₁ : ℝ} (h : g₁ - g₀ - g'₀ ≠ 0) :
    deriv (hermiteQuadInterp g₀ g'₀ g₁) (hermiteQuadMinStep g₀ g'₀ g₁) = 0 := by
  rw [(hasDerivAt_hermiteQuadInterp g₀ g'₀ g₁ _).deriv, hermiteQuadMinStep_def]
  field_simp [h]; ring

theorem hermiteQuadInterp_minStep_le {g₀ g'₀ g₁ : ℝ} (h : 0 < g₁ - g₀ - g'₀) (θ : ℝ) :
    hermiteQuadInterp g₀ g'₀ g₁ (hermiteQuadMinStep g₀ g'₀ g₁) ≤
      hermiteQuadInterp g₀ g'₀ g₁ θ := by
  have hdiff : hermiteQuadInterp g₀ g'₀ g₁ θ -
      hermiteQuadInterp g₀ g'₀ g₁ (hermiteQuadMinStep g₀ g'₀ g₁) =
      (g₁ - g₀ - g'₀) * (θ - hermiteQuadMinStep g₀ g'₀ g₁) ^ 2 := by
    rw [hermiteQuadInterp_def, hermiteQuadInterp_def, hermiteQuadMinStep_def]
    field_simp [h.ne']; ring
  linarith [mul_nonneg h.le (sq_nonneg (θ - hermiteQuadMinStep g₀ g'₀ g₁))]

theorem hermiteQuadMinStep_mem_Ioc {g₀ g'₀ g₁ : ℝ} (hg' : g'₀ < 0)
    (hcurv : 0 < g₁ - g₀ - g'₀) (hbnd : -g'₀ ≤ 2 * (g₁ - g₀ - g'₀)) :
    hermiteQuadMinStep g₀ g'₀ g₁ ∈ Set.Ioc 0 1 := by
  rw [mem_Ioc, hermiteQuadMinStep_def]
  exact ⟨div_pos (neg_pos.mpr hg') (by linarith), (div_le_one (by linarith)).mpr hbnd⟩

/-- Under failed Armijo decrease at $\theta = 1$ with $0 < t \le 1/2$, $\eta < 1$, $g_0 > 0$,
$g'_0 \le -2 (1 - \eta) g_0$, and $g_1 > (1 - t (1 - \eta))^2 g_0$, `hermiteQuadInterp` is strictly
convex and its minimizer lies in $(0, 1]$. -/
theorem hermiteQuadMinStep_mem_Ioc_of_inexact_armijo {g₀ g'₀ g₁ t η : ℝ}
    (hg₀ : 0 < g₀) (hη1 : η < 1) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hslope : g'₀ ≤ -2 * (1 - η) * g₀) (hfail : (1 - t * (1 - η)) ^ 2 * g₀ < g₁) :
    0 < g₁ - g₀ - g'₀ ∧ hermiteQuadMinStep g₀ g'₀ g₁ ∈ Set.Ioc 0 1 := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hcurv : 0 < g₁ - g₀ - g'₀ := by
    have hpos : 0 < (1 - η) * g₀ * (2 * (1 - t) + t ^ 2 * (1 - η)) :=
      mul_pos (mul_pos h1η hg₀) (by nlinarith)
    linarith
  have hg' : g'₀ < 0 := lt_of_le_of_lt hslope (by nlinarith)
  have hbnd : -g'₀ ≤ 2 * (g₁ - g₀ - g'₀) := by
    have hpos : 0 ≤ 2 * (1 - η) * g₀ * (1 - 2 * t + t ^ 2 * (1 - η)) := by
      have h12t : 0 ≤ 1 - 2 * t + t ^ 2 * (1 - η) := by nlinarith [mul_pos (sq_pos_of_pos ht0) h1η]
      positivity
    linarith
  exact ⟨hcurv, hermiteQuadMinStep_mem_Ioc hg' hcurv hbnd⟩

end HermiteScalar

section ArmijoBacktracking

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Directional derivative of $\theta \mapsto \|F(x + \theta s)\|^2$ at $\theta = 0$. -/
theorem hasDerivAt_norm_sq_add_smul {F : E → H} {L_F : E →L[ℝ] H} {x s : E}
    (hF : HasFDerivAt F L_F x) :
    HasDerivAt (fun θ : ℝ ↦ ‖F (x + θ • s)‖ ^ 2) (2 * ⟪L_F s, F x⟫) 0 := by
  have hline : HasDerivAt (fun θ : ℝ ↦ x + θ • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add x
  have hF0 : HasFDerivAt F L_F (x + (0 : ℝ) • s) := by simpa using hF
  simpa [real_inner_comm] using (hF0.comp_hasDerivAt 0 hline).norm_sq

/-- Inner-product descent $\langle L_F s, F(x) \rangle \le -(1 - \eta) \|F(x)\|^2$ for any
inexact Newton step. -/
theorem inner_le_neg_one_sub_mul_norm_sq_of_isInexactStep {F : E → H} {L_F : E →L[ℝ] H}
    {x s : E} {η : ℝ} (hstep : IsInexactStep L_F F x s η) :
    ⟪L_F s, F x⟫ ≤ -(1 - η) * ‖F x‖ ^ 2 := by
  have hid : ⟪L_F s, F x⟫ = ⟪L_F s + F x, F x⟫ - ‖F x‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]; ring
  have hcs := real_inner_le_norm (L_F s + F x) (F x)
  have hmul : ‖L_F s + F x‖ * ‖F x‖ ≤ η * ‖F x‖ ^ 2 :=
    ((mul_le_mul_of_nonneg_right ((isInexactStep_iff _ _ _ _ _).mp hstep)
      (norm_nonneg _))).trans_eq (by ring)
  linarith

/-- Existence of an Armijo factor $\theta \in (0, 1]$ with
$\|F(x + \theta s)\| \le (1 - t \theta (1 - \eta)) \|F(x)\|$ at any non-root $F(x) \ne 0$. -/
theorem exists_armijo_damping_step {F : E → H} {L_F : E →L[ℝ] H} {x s : E} {η t : ℝ}
    (hF : HasFDerivAt F L_F x) (hFx : F x ≠ 0) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hstep : IsInexactStep L_F F x s η) :
    ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ‖F (x + θ • s)‖ ≤ (1 - t * θ * (1 - η)) * ‖F x‖ := by
  let g : ℝ → ℝ := fun θ ↦ ‖F (x + θ • s)‖ ^ 2
  have hg : HasDerivAt g (2 * ⟪L_F s, F x⟫) 0 := hasDerivAt_norm_sq_add_smul hF
  have hFx_pos : 0 < ‖F x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hFx)
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hder_lt : 2 * ⟪L_F s, F x⟫ < -2 * t * (1 - η) * ‖F x‖ ^ 2 := by
    have hdesc := inner_le_neg_one_sub_mul_norm_sq_of_isInexactStep hstep
    have hgap : 0 < (1 - t) * (1 - η) * ‖F x‖ ^ 2 :=
      mul_pos (mul_pos (sub_pos.mpr ht1) h1η) hFx_pos
    linarith
  have hev1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ⁻¹ * (g θ - g 0) < -2 * t * (1 - η) * ‖F x‖ ^ 2 := by
    simpa [g, smul_eq_mul, zero_add] using hg.tendsto_slope_zero_right.eventually
      (Iio_mem_nhds hder_lt)
  obtain ⟨θ, hθ_slope, hθ0, hθ1⟩ := (hev1.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
  have hg_lt : g θ < g 0 - 2 * t * θ * (1 - η) * ‖F x‖ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hθ_slope hθ0
    rw [← mul_assoc, mul_inv_cancel₀ hθ0.ne', one_mul] at hmul; linarith
  have hg_sq : ‖F (x + θ • s)‖ ^ 2 ≤ ((1 - t * θ * (1 - η)) * ‖F x‖) ^ 2 := by
    have hrhs : ((1 - t * θ * (1 - η)) * ‖F x‖) ^ 2 =
        g 0 - 2 * t * θ * (1 - η) * ‖F x‖ ^ 2 + t ^ 2 * θ ^ 2 * (1 - η) ^ 2 * ‖F x‖ ^ 2 := by
      dsimp [g]; simp only [zero_smul, add_zero]; ring
    linarith [show 0 ≤ t ^ 2 * θ ^ 2 * (1 - η) ^ 2 * ‖F x‖ ^ 2 by positivity]
  have hfac : 0 ≤ 1 - t * θ * (1 - η) := by
    have h1 : t * θ ≤ 1 := (mul_le_mul ht1.le hθ1 hθ0.le zero_le_one).trans_eq (one_mul _)
    have h2 : t * θ * (1 - η) ≤ 1 :=
      (mul_le_mul h1 (by linarith) h1η.le zero_le_one).trans_eq (one_mul _)
    linarith
  exact le_of_sq_le_sq hg_sq (mul_nonneg hfac (norm_nonneg _))

/-- Scaled Algorithm INB corollary of `exists_armijo_damping_step`: $s' = \theta s$,
$\eta' = 1 - \theta (1 - \eta) \in [0, 1)$. -/
theorem exists_armijo_scaled_inexact_step {F : E → H} {L_F : E →L[ℝ] H} {x s : E} {η t : ℝ}
    (hF : HasFDerivAt F L_F x) (hFx : F x ≠ 0) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hstep : IsInexactStep L_F F x s η) :
    ∃ s' : E, ∃ η' ∈ Set.Ico (0 : ℝ) 1,
      IsInexactStep L_F F x s' η' ∧ ‖F (x + s')‖ ≤ (1 - t * (1 - η')) * ‖F x‖ := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hdec⟩ := exists_armijo_damping_step hF hFx hη0 hη1 ht0 ht1 hstep
  refine ⟨θ • s, 1 - θ * (1 - η), ⟨by nlinarith, by linarith [mul_pos hθ0 (sub_pos.mpr hη1)]⟩,
    hstep.smul hθ0.le hθ1, ?_⟩
  rw [show 1 - t * (1 - (1 - θ * (1 - η))) = 1 - t * θ * (1 - η) by ring]; exact hdec

end ArmijoBacktracking

/-! ### 4. Eisenstat--Walker forcing terms and safeguards -/

section EisenstatWalkerScalar

/-- Eisenstat--Walker safeguarded Choice 1 forcing term. -/
def ewForcingChoice1Safeguard (η_prev η_raw : ℝ) : ℝ :=
  let s := η_prev ^ ((1 + Real.sqrt 5) / 2)
  if s > 0.1 then max η_raw s else η_raw

theorem ewForcingChoice1Safeguard_def (η_prev η_raw : ℝ) :
    ewForcingChoice1Safeguard η_prev η_raw =
      if η_prev ^ ((1 + Real.sqrt 5) / 2) > 0.1 then
        max η_raw (η_prev ^ ((1 + Real.sqrt 5) / 2))
      else η_raw := by rfl

theorem le_ewForcingChoice1Safeguard (η_prev η_raw : ℝ) :
    η_raw ≤ ewForcingChoice1Safeguard η_prev η_raw := by
  rw [ewForcingChoice1Safeguard_def]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]

theorem ewForcingChoice1Safeguard_nonneg (η_prev : ℝ) {η_raw : ℝ} (hraw : 0 ≤ η_raw) :
    0 ≤ ewForcingChoice1Safeguard η_prev η_raw :=
  hraw.trans (le_ewForcingChoice1Safeguard η_prev η_raw)

theorem ewForcingChoice1Safeguard_lt_one {η_prev η_raw : ℝ} (hprev0 : 0 ≤ η_prev)
    (hprev1 : η_prev < 1) (hraw : η_raw < 1) :
    ewForcingChoice1Safeguard η_prev η_raw < 1 := by
  rw [ewForcingChoice1Safeguard_def]
  have hs := Real.rpow_lt_one hprev0 hprev1 (by positivity : 0 < (1 + Real.sqrt 5) / 2)
  split_ifs <;> [exact max_lt hraw hs; exact hraw]

/-- Eisenstat--Walker safeguarded Choice 2 forcing term. -/
def ewForcingChoice2Safeguard (γ α η_prev η_raw : ℝ) : ℝ :=
  let s := γ * η_prev ^ α
  if s > 0.1 then max η_raw s else η_raw

theorem ewForcingChoice2Safeguard_def (γ α η_prev η_raw : ℝ) :
    ewForcingChoice2Safeguard γ α η_prev η_raw =
      if γ * η_prev ^ α > 0.1 then max η_raw (γ * η_prev ^ α) else η_raw := by rfl

theorem le_ewForcingChoice2Safeguard (γ α η_prev η_raw : ℝ) :
    η_raw ≤ ewForcingChoice2Safeguard γ α η_prev η_raw := by
  rw [ewForcingChoice2Safeguard_def]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]

theorem ewForcingChoice2Safeguard_nonneg (γ α η_prev : ℝ) {η_raw : ℝ} (hraw : 0 ≤ η_raw) :
    0 ≤ ewForcingChoice2Safeguard γ α η_prev η_raw :=
  hraw.trans (le_ewForcingChoice2Safeguard γ α η_prev η_raw)

theorem ewForcingChoice2Safeguard_lt_one {γ α η_prev η_raw : ℝ} (hγ1 : γ ≤ 1)
    (hα : 0 < α) (hprev0 : 0 ≤ η_prev) (hprev1 : η_prev < 1) (hraw : η_raw < 1) :
    ewForcingChoice2Safeguard γ α η_prev η_raw < 1 := by
  rw [ewForcingChoice2Safeguard_def]
  have hs : γ * η_prev ^ α < 1 :=
    (mul_le_mul_of_nonneg_right hγ1 (Real.rpow_nonneg hprev0 _)).trans_lt
      (by rw [one_mul]; exact Real.rpow_lt_one hprev0 hprev1 hα)
  split_ifs <;> [exact max_lt hraw hs; exact hraw]

/-- Upper clamp $\min(0.9, \eta)$ keeping forcing terms uniformly bounded below $1$. -/
def clampForcing (η : ℝ) : ℝ := min 0.9 η

theorem clampForcing_def (η : ℝ) : clampForcing η = min 0.9 η := by rfl

@[simp] theorem clampForcing_le (η : ℝ) : clampForcing η ≤ 0.9 := min_le_left _ _

theorem clampForcing_lt_one (η : ℝ) : clampForcing η < 1 :=
  (clampForcing_le η).trans_lt (by norm_num)

theorem clampForcing_mem_Ico {η : ℝ} (hη : 0 ≤ η) : clampForcing η ∈ Set.Ico 0 1 :=
  ⟨le_min (by norm_num) hη, clampForcing_lt_one η⟩

theorem clampForcing_mem_Ioc {η : ℝ} (hη : 0 < η) : clampForcing η ∈ Set.Ioc 0 0.9 :=
  ⟨lt_min (by norm_num) hη, clampForcing_le η⟩

private lemma tendsto_zero_of_le_mul_add {x b : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx0 : ∀ j, 0 ≤ x j) (hb_tend : Tendsto b atTop (𝓝 0))
    (hrec : ∀ j, x (j + 1) ≤ q * x j + b j) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb_tend (ε * (1 - q) / 2) (by positivity)
  have hbound : ∀ k, x (N + k) ≤ q ^ k * x N + ε / 2 := fun k ↦ by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hbk : b (N + k) ≤ ε * (1 - q) / 2 := by
        have h := hN (N + k) (Nat.le_add_right N k); rw [Real.dist_eq, sub_zero] at h
        exact (le_abs_self _).trans h.le
      calc x (N + (k + 1)) = x (N + k + 1) := by ring_nf
        _ ≤ q * x (N + k) + b (N + k) := hrec (N + k)
        _ ≤ q * (q ^ k * x N + ε / 2) + ε * (1 - q) / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih hq0) hbk
        _ = q ^ (k + 1) * x N + ε / 2 := by rw [pow_succ']; ring
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (x N))
    (ε / 2) (half_pos hε)
  refine ⟨N + K, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hqk : q ^ (K + k) * x N < ε / 2 := by
    have h := hK (K + k) (Nat.le_add_right K k); rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx0 _)]
  have hxk := hbound (K + k); rw [show N + (K + k) = N + K + k by omega] at hxk; linarith

private lemma tendsto_clamped_safeguard_zero {s : ℝ → ℝ} {q : ℝ} {η raw : ℕ → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hs_le : ∀ y ∈ Set.Icc 0 (0.9 : ℝ), s y ≤ q * y)
    (hη0 : 0 ≤ η 0) (hη9 : η 0 ≤ 0.9) (hraw0 : ∀ j, 0 ≤ raw j)
    (hrec : ∀ j, η (j + 1) = clampForcing (if s (η j) > 0.1 then max (raw (j + 1)) (s (η j))
      else raw (j + 1)))
    (hraw_tend : Tendsto raw atTop (𝓝 0)) :
    (∀ j, η j ∈ Set.Icc 0 0.9) ∧ Tendsto η atTop (𝓝 0) := by
  have hmem : ∀ j, η j ∈ Set.Icc 0 0.9 := fun j ↦ by
    induction j with
    | zero => exact ⟨hη0, hη9⟩
    | succ j _ =>
      rw [hrec j, clampForcing_def]; refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
      split_ifs <;> [exact le_max_of_le_left (hraw0 _); exact hraw0 _]
  refine ⟨hmem, tendsto_zero_of_le_mul_add hq0 hq1 (fun j ↦ (hmem j).1)
    ((tendsto_add_atTop_iff_nat 1).mpr hraw_tend) fun j ↦ ?_⟩
  have hsy := hs_le (η j) (hmem j)
  rw [hrec j, clampForcing_def]; refine (min_le_right _ _).trans ?_
  split_ifs
  · exact max_le (by linarith [mul_nonneg hq0 (hmem j).1]) (by linarith [hraw0 (j + 1)])
  · linarith [mul_nonneg hq0 (hmem j).1]

/-- Clamped safeguarded Choice 1 forcing terms stay in $[0, 0.9]$ and vanish when `raw → 0`. -/
theorem tendsto_safeguarded_choice1_forcing_zero {η raw : ℕ → ℝ}
    (hη0 : 0 ≤ η 0) (hη9 : η 0 ≤ 0.9) (hraw0 : ∀ j, 0 ≤ raw j)
    (hrec : ∀ j, η (j + 1) = clampForcing (ewForcingChoice1Safeguard (η j) (raw (j + 1))))
    (hraw_tend : Tendsto raw atTop (𝓝 0)) :
    (∀ j, η j ∈ Set.Icc 0 0.9) ∧ Tendsto η atTop (𝓝 0) := by
  set φ := (1 + Real.sqrt 5) / 2
  have hφ1 : 1 < φ := by
    have hsqrt : (1 : ℝ) < Real.sqrt 5 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 5)
    dsimp [φ]; linarith
  refine tendsto_clamped_safeguard_zero (s := fun y ↦ y ^ φ) (q := (0.9 : ℝ) ^ (φ - 1))
    (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hφ1))
    (fun y hy ↦ ?_) hη0 hη9 hraw0
    (fun j ↦ by simpa [ewForcingChoice1Safeguard_def] using hrec j) hraw_tend
  rcases eq_or_lt_of_le hy.1 with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
  · have hsplit : y ^ φ = y ^ (φ - 1) * y := by
      conv_lhs => rw [show φ = (φ - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy.1 hy.2 (sub_pos.mpr hφ1).le) hpos.le

/-- Clamped safeguarded Choice 2 forcing terms (with $\gamma \le 1$, $\alpha > 1$) stay in
$[0, 0.9]$ and vanish when `raw → 0`. -/
theorem tendsto_safeguarded_choice2_forcing_zero {γ α : ℝ} {η raw : ℕ → ℝ}
    (hγ1 : γ ≤ 1) (hα : 1 < α) (hη0 : 0 ≤ η 0) (hη9 : η 0 ≤ 0.9) (hraw0 : ∀ j, 0 ≤ raw j)
    (hrec : ∀ j, η (j + 1) = clampForcing (ewForcingChoice2Safeguard γ α (η j) (raw (j + 1))))
    (hraw_tend : Tendsto raw atTop (𝓝 0)) :
    (∀ j, η j ∈ Set.Icc 0 0.9) ∧ Tendsto η atTop (𝓝 0) := by
  refine tendsto_clamped_safeguard_zero (s := fun y ↦ γ * y ^ α) (q := (0.9 : ℝ) ^ (α - 1))
    (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hα))
    (fun y hy ↦ ?_) hη0 hη9 hraw0
    (fun j ↦ by simpa [ewForcingChoice2Safeguard_def] using hrec j) hraw_tend
  rcases eq_or_lt_of_le hy.1 with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), mul_zero, mul_zero]
  · have hsplit : y ^ α = y ^ (α - 1) * y := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    calc γ * y ^ α ≤ 1 * y ^ α := mul_le_mul_of_nonneg_right hγ1 (Real.rpow_nonneg hpos.le _)
      _ = y ^ (α - 1) * y := by rw [one_mul, hsplit]
      _ ≤ (0.9 : ℝ) ^ (α - 1) * y :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hy.2 (sub_pos.mpr hα).le) hpos.le

end EisenstatWalkerScalar

section EisenstatWalkerDefs

variable {F' : Type*} [NormedAddCommGroup F']

/-- Eisenstat--Walker Choice 1 forcing term $\bigl|\|F(x_j)\| - \|r_{j-1}\|\bigr| /
\|F(x_{j-1})\|$. -/
def ewForcingChoice1 (fx fx_prev r_prev : F') : ℝ := |‖fx‖ - ‖r_prev‖| / ‖fx_prev‖

theorem ewForcingChoice1_def (fx fx_prev r_prev : F') :
    ewForcingChoice1 fx fx_prev r_prev = |‖fx‖ - ‖r_prev‖| / ‖fx_prev‖ := by rfl

theorem ewForcingChoice1_nonneg (fx fx_prev r_prev : F') :
    0 ≤ ewForcingChoice1 fx fx_prev r_prev := div_nonneg (abs_nonneg _) (norm_nonneg _)

@[simp, grind =] theorem ewForcingChoice1_zero_mid (fx r_prev : F') :
    ewForcingChoice1 fx (0 : F') r_prev = 0 := by simp [ewForcingChoice1_def]

/-- Eisenstat--Walker Choice 2 forcing term $\gamma (\|F(x_j)\| / \|F(x_{j-1})\|)^\alpha$. -/
def ewForcingChoice2 (γ α : ℝ) (fx fx_prev : F') : ℝ := γ * (‖fx‖ / ‖fx_prev‖) ^ α

theorem ewForcingChoice2_def (γ α : ℝ) (fx fx_prev : F') :
    ewForcingChoice2 γ α fx fx_prev = γ * (‖fx‖ / ‖fx_prev‖) ^ α := by rfl

theorem ewForcingChoice2_nonneg {γ α : ℝ} (hγ : 0 ≤ γ) (fx fx_prev : F') :
    0 ≤ ewForcingChoice2 γ α fx fx_prev :=
  mul_nonneg hγ (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)

@[simp, grind =] theorem ewForcingChoice2_zero_left {γ α : ℝ} (hα : 0 < α) (fx_prev : F') :
    ewForcingChoice2 γ α (0 : F') fx_prev = 0 := by
  simp [ewForcingChoice2_def, Real.zero_rpow hα.ne']

end EisenstatWalkerDefs

section EisenstatWalkerBanach

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Residual bound on Eisenstat--Walker Choice 1: $O(\|F(x_{\mathrm{prev}})\|)$. -/
theorem ewForcingChoice1_le_of_isInexactStep {F : E → F'} {x_star : E} {r K M η_prev : ℝ}
    (hK : 0 ≤ K)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    {x_prev s_prev : E} (hx : x_prev ∈ Metric.closedBall x_star r)
    (hx_next : x_prev + s_prev ∈ Metric.closedBall x_star r)
    (hinv : (fderiv ℝ F x_prev).IsInvertible)
    (hinv_le : ‖(fderiv ℝ F x_prev).inverse‖ ≤ M)
    (hstep : IsInexactStep (fderiv ℝ F x_prev) F x_prev s_prev η_prev) :
    ewForcingChoice1 (F (x_prev + s_prev)) (F x_prev)
      (inexactResidual (fderiv ℝ F x_prev) F x_prev s_prev) ≤
      K / 2 * M ^ 2 * (1 + η_prev) ^ 2 * ‖F x_prev‖ := by
  rw [ewForcingChoice1_def, inexactResidual_def]
  rcases eq_or_lt_of_le (norm_nonneg (F x_prev)) with h0 | hpos
  · rw [← h0, div_zero, mul_zero]
  · have hrem : ‖F (x_prev + s_prev) - (fderiv ℝ F x_prev s_prev + F x_prev)‖ ≤
        K / 2 * ‖s_prev‖ ^ 2 := by
      have h := norm_sub_sub_fderiv_le_of_lip (convex_closedBall x_star r) hDiff hLip hx hx_next
      rwa [show x_prev + s_prev - x_prev = s_prev by abel,
        show F (x_prev + s_prev) - F x_prev - fderiv ℝ F x_prev s_prev =
          F (x_prev + s_prev) - (fderiv ℝ F x_prev s_prev + F x_prev) by abel] at h
    have hs_le := norm_step_le_of_isInexactStep ((norm_nonneg _).trans hinv_le) hinv hinv_le hstep
    refine (div_le_iff₀ hpos).mpr (((abs_norm_sub_norm_le _ _).trans hrem).trans ?_)
    calc K / 2 * ‖s_prev‖ ^ 2 ≤ K / 2 * (M * (1 + η_prev) * ‖F x_prev‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs_le 2) (by positivity)
      _ = K / 2 * M ^ 2 * (1 + η_prev) ^ 2 * ‖F x_prev‖ * ‖F x_prev‖ := by ring

/-- Error bound on Eisenstat--Walker Choice 1 in terms of $\|x_{\mathrm{prev}} - x_\star\|$. -/
theorem ewForcingChoice1_le_mul_norm_sub [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K η_prev : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hroot : F x_star = 0) (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hrK : ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r) < 1)
    {x_prev s_prev : E} (hx : x_prev ∈ Metric.closedBall x_star r)
    (hx_next : x_prev + s_prev ∈ Metric.closedBall x_star r)
    (hstep : IsInexactStep (fderiv ℝ F x_prev) F x_prev s_prev η_prev) :
    let M := ‖(L_star.symm : F' →L[ℝ] E)‖ / (1 - ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r))
    ewForcingChoice1 (F (x_prev + s_prev)) (F x_prev)
      (inexactResidual (fderiv ℝ F x_prev) F x_prev s_prev) ≤
      K / 2 * M ^ 2 * (1 + η_prev) ^ 2 * (‖(L_star : E →L[ℝ] F')‖ + K / 2 * r) *
        ‖x_prev - x_star‖ := by
  intro M
  obtain ⟨hinv, hinv_le⟩ := isInvertible_fderiv_of_mem_closedBall hr hK hderiv hLip hrK hx
  have h1 := ewForcingChoice1_le_of_isInexactStep hK hDiff hLip hx hx_next hinv hinv_le hstep
  have hFx := norm_apply_le_of_closedBall hr hK hroot hderiv hDiff hLip hx
  exact (h1.trans (mul_le_mul_of_nonneg_left hFx (by positivity))).trans_eq (by ring)

/-- Upper bound on Eisenstat--Walker Choice 2 from contraction in the $L_\star$-norm. -/
theorem ewForcingChoice2_le_of_mem_closedBall {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K γ α ρ : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hγ : 0 ≤ γ) (hα : 0 < α) (hρ : 0 ≤ ρ) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hrK : K / 2 * ‖(L_star.symm : F' →L[ℝ] E)‖ * r ≤ 1 / 2)
    {x_prev x_curr : E} (hx_prev : x_prev ∈ Metric.closedBall x_star r)
    (hx_curr : x_curr ∈ Metric.closedBall x_star r)
    (hdec : ‖L_star (x_curr - x_star)‖ ≤ ρ * ‖L_star (x_prev - x_star)‖) :
    ewForcingChoice2 γ α (F x_curr) (F x_prev) ≤ γ * (3 * ρ) ^ α := by
  rw [ewForcingChoice2_def]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (norm_nonneg _))
    ?_ hα.le) hγ
  rcases eq_or_lt_of_le (norm_nonneg (F x_prev)) with h0 | hFx_pos
  · rw [← h0, div_zero]; positivity
  · have hcurr' : ‖F x_curr‖ ≤ (3 / 2 : ℝ) * ‖L_star (x_curr - x_star)‖ :=
      (norm_apply_equiv_bounds hr hK hroot hderiv hDiff hLip hx_curr).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hprev' : (1 / 2 : ℝ) * ‖L_star (x_prev - x_star)‖ ≤ ‖F x_prev‖ :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        (norm_apply_equiv_bounds hr hK hroot hderiv hDiff hLip hx_prev).1
    rw [div_le_iff₀ hFx_pos]
    calc ‖F x_curr‖ ≤ (3 / 2 : ℝ) * (ρ * ‖L_star (x_prev - x_star)‖) :=
          hcurr'.trans (mul_le_mul_of_nonneg_left hdec (by norm_num))
      _ = (3 * ρ) * ((1 / 2 : ℝ) * ‖L_star (x_prev - x_star)‖) := by ring
      _ ≤ (3 * ρ) * ‖F x_prev‖ := mul_le_mul_of_nonneg_left hprev' (by positivity)

/-- Two-step Fibonacci / golden-ratio R-superlinear convergence bound under Choice 1 forcing
terms. -/
theorem ewForcingChoice1_two_step_fib [CompleteSpace E] {F : E → F'} {x_star : E}
    {L_star : E ≃L[ℝ] F'} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hroot : F x_star = 0)
    (hderiv : HasFDerivAt F (L_star : E →L[ℝ] F') x_star)
    (hDiff : ∀ z ∈ Metric.closedBall x_star r, DifferentiableAt ℝ F z)
    (hLip : ∀ u ∈ Metric.closedBall x_star r, ∀ v ∈ Metric.closedBall x_star r,
      ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ K * ‖v - u‖)
    (hrK : ‖(L_star.symm : F' →L[ℝ] E)‖ * (K * r) < 1)
    {x s : ℕ → E} {η : ℕ → ℝ} (hseq : IsInexactNewtonSeq F x s η)
    (hmem : ∀ j, x j ∈ Metric.closedBall x_star r)
    (hη_ch1 : ∀ j, η (j + 1) ≤ ewForcingChoice1 (F (x (j + 1))) (F (x j))
      (inexactResidual (fderiv ℝ F (x j)) F (x j) (s j))) :
    ∃ C > 0, (∀ j, ‖L_star (x (j + 2) - x_star)‖ ≤
        C * ‖L_star (x j - x_star)‖ * ‖L_star (x (j + 1) - x_star)‖) ∧
      ∀ {ρ : ℝ}, 0 ≤ ρ → C * ‖L_star (x 0 - x_star)‖ ≤ ρ →
        C * ‖L_star (x 1 - x_star)‖ ≤ ρ →
        ∀ j, C * ‖L_star (x j - x_star)‖ ≤ ρ ^ Nat.fib (j + 1) := by
  set m_star := ‖(L_star.symm : F' →L[ℝ] E)‖
  set M := m_star / (1 - m_star * (K * r))
  set M_F := ‖(L_star : E →L[ℝ] F')‖ + K / 2 * r
  set C_star := K * m_star + 2 * K * M * (1 + K / 2 * m_star * r)
  set C_ew := (K / 2 * M ^ 2 * 4 * M_F) * m_star
  set C := max 1 (C_ew + C_star * m_star * (1 + C_star * r))
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_star0 : 0 ≤ C_star := by positivity
  have hfib_step : ∀ j, ‖L_star (x (j + 2) - x_star)‖ ≤
      C * ‖L_star (x j - x_star)‖ * ‖L_star (x (j + 1) - x_star)‖ := fun j ↦ by
    have hch1 := ewForcingChoice1_le_mul_norm_sub hr hK hroot hderiv hDiff hLip
      hrK (hmem j) (by rw [← hseq.succ_eq j]; exact hmem (j + 1)) (hseq.step j)
    rw [← hseq.succ_eq j] at hch1
    have h1pη : (1 + η j) ^ 2 ≤ 4 := by
      have h0 := hseq.eta_nonneg j; have h1 := hseq.eta_lt_one j; nlinarith
    have hη_bound : η (j + 1) ≤ C_ew * ‖L_star (x j - x_star)‖ := by
      calc η (j + 1) ≤ K / 2 * M ^ 2 * 4 * M_F * ‖x j - x_star‖ :=
            ((hη_ch1 j).trans hch1).trans (by gcongr)
        _ ≤ C_ew * ‖L_star (x j - x_star)‖ := (mul_le_mul_of_nonneg_left
            (norm_sub_le_symm_norm_equiv L_star _) (by positivity)).trans_eq (by dsimp [C_ew]; ring)
    have hstep_j := norm_equiv_add_step_sub_le_of_isInexactStep hr hK hroot hderiv hDiff hLip hrK
      (hmem j) (hseq.eta_nonneg j) (hseq.eta_lt_one j).le (hseq.step j)
    rw [← hseq.succ_eq j] at hstep_j
    have hdist_j : ‖x j - x_star‖ ≤ r := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hmem j)
    have hxj1_bound : ‖x (j + 1) - x_star‖ ≤ m_star * (1 + C_star * r) *
        ‖L_star (x j - x_star)‖ := by
      have hfac := add_le_add (hseq.eta_lt_one j).le (mul_le_mul_of_nonneg_left hdist_j hC_star0)
      calc ‖x (j + 1) - x_star‖ ≤ m_star * ‖L_star (x (j + 1) - x_star)‖ :=
            norm_sub_le_symm_norm_equiv L_star _
        _ ≤ m_star * ((1 + C_star * r) * ‖L_star (x j - x_star)‖) := mul_le_mul_of_nonneg_left
            (hstep_j.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))) (norm_nonneg _)
        _ = m_star * (1 + C_star * r) * ‖L_star (x j - x_star)‖ := by ring
    have hstep_j1 := norm_equiv_add_step_sub_le_of_isInexactStep hr hK hroot hderiv hDiff hLip hrK
      (hmem (j + 1)) (hseq.eta_nonneg (j + 1)) (hseq.eta_lt_one (j + 1)).le
      (hseq.step (j + 1))
    rw [← hseq.succ_eq (j + 1)] at hstep_j1
    have hsum : η (j + 1) + C_star * ‖x (j + 1) - x_star‖ ≤ C * ‖L_star (x j - x_star)‖ :=
      (add_le_add hη_bound (mul_le_mul_of_nonneg_left hxj1_bound hC_star0)).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans_eq' (by ring))
    exact hstep_j1.trans ((mul_le_mul_of_nonneg_right hsum (norm_nonneg _)).trans_eq (by ring))
  refine ⟨C, hC0, hfib_step, fun {ρ} hρ h0 h1 j ↦ ?_⟩
  induction j using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simpa [Nat.fib_one] using h0
    | 1 => simpa [Nat.fib_two] using h1
    | k + 2 =>
      have hmul : C * ‖L_star (x (k + 2) - x_star)‖ ≤
          (C * ‖L_star (x k - x_star)‖) * (C * ‖L_star (x (k + 1) - x_star)‖) :=
        (mul_le_mul_of_nonneg_left (hfib_step k) hC0.le).trans_eq (by ring)
      have hle := mul_le_mul (ih k (by omega)) (ih (k + 1) (by omega)) (by positivity)
        (pow_nonneg hρ _)
      have hfib : Nat.fib (k + 1) + Nat.fib (k + 2) = Nat.fib (k + 3) :=
        (Nat.fib_add_two (n := k + 1)).symm
      rw [← pow_add, hfib] at hle
      exact hmul.trans hle

end EisenstatWalkerBanach

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityAndSharpnessWitnesses

private def quadMapFin2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + (x 1) ^ 2, x 1 + (x 0) ^ 2]

private def quadMapDerivFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun v ↦ WithLp.toLp 2 ![v 0 + 2 * x 1 * v 1, v 1 + 2 * x 0 * v 0]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
    cont := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;> exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) _).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) _)) }

private lemma quadMapFin2_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadMapFin2 (quadMapDerivFin2 x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
  have hh_lt : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hrem_sq : ‖quadMapFin2 (x + h) - quadMapFin2 x - quadMapDerivFin2 x h‖ ^ 2 ≤
      (‖h‖ ^ 2) ^ 2 := by
    have h0 : (quadMapFin2 (x + h) - quadMapFin2 x - quadMapDerivFin2 x h) 0 = (h 1) ^ 2 := by
      simp [quadMapFin2, quadMapDerivFin2]; ring
    have h1 : (quadMapFin2 (x + h) - quadMapFin2 x - quadMapDerivFin2 x h) 1 = (h 0) ^ 2 := by
      simp [quadMapFin2, quadMapDerivFin2]; ring
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, h0, h1]
    nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
  exact (le_of_sq_le_sq hrem_sq (sq_nonneg _)).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg _))

private lemma quadMapFin2_deriv_zero :
    quadMapDerivFin2 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp [quadMapDerivFin2]

private lemma quadMapFin2_lip (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ quadMapFin2 v - fderiv ℝ quadMapFin2 u‖ ≤ 2 * ‖v - u‖ := by
  rw [(quadMapFin2_hasFDerivAt v).fderiv, (quadMapFin2_hasFDerivAt u).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h0 : ((quadMapDerivFin2 v - quadMapDerivFin2 u) w) 0 = 2 * (v 1 - u 1) * w 1 := by
    simp [quadMapDerivFin2]; ring
  have h1 : ((quadMapDerivFin2 v - quadMapDerivFin2 u) w) 1 = 2 * (v 0 - u 0) * w 0 := by
    simp [quadMapDerivFin2]; ring
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  simp only [PiLp.sub_apply]
  nlinarith [sq_nonneg ((v 0 - u 0) * w 1), sq_nonneg ((v 1 - u 1) * w 0)]

/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: $F(x_0, x_1) = (x_0 + x_1^2,
x_1 + x_0^2)$ satisfies all local convergence hypotheses around $0$ ($DF(0) = \mathrm{id}$,
$K = 2$), admits a convergent sequence from $x_0 \ne 0$, and admits Armijo damping at
$F(x_0) \ne 0$. -/
private theorem exists_banachInexactNewton_witness_fin2 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (η : ℕ → ℝ),
      F 0 = 0 ∧
      HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 ∧
      (∀ z, DifferentiableAt ℝ F z) ∧
      (∀ u v, ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ 2 * ‖v - u‖) ∧
      x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧
      IsInexactNewtonSeq F x s η ∧ Tendsto x atTop (𝓝 0) ∧
      (∃ θ ∈ Set.Ioc (0 : ℝ) 1,
        ‖F (x 0 + θ • s 0)‖ ≤ (1 - (1 / 2 : ℝ) * θ * (1 - η 0)) * ‖F (x 0)‖) := by
  have hF0 : quadMapFin2 0 = 0 := by ext i; fin_cases i <;> simp [quadMapFin2]
  have hderiv0 : HasFDerivAt quadMapFin2
      ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 := by
    convert quadMapFin2_hasFDerivAt 0 using 1; exact quadMapFin2_deriv_zero.symm
  have hdiff : ∀ z, DifferentiableAt ℝ quadMapFin2 z := fun z ↦
    (quadMapFin2_hasFDerivAt z).differentiableAt
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 16, 0]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x₀] at h0
  have hx₀_norm : ‖x₀‖ = 1 / 16 := by
    have hsq : ‖x₀‖ ^ 2 = (1 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    exact le_antisymm (le_of_sq_le_sq hsq.le (by norm_num))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hFx₀_ne : quadMapFin2 x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [quadMapFin2, x₀] at h0
  let x := PaperLib.Optimization.newtonIter quadMapFin2 x₀
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ x (j + 1) - x j
  have hm_id : ‖((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hrK : ‖((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * ((2 : ℝ) * (1 / 4)) < 1 := by
    nlinarith [norm_nonneg ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))]
  have hM_le : ‖((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ /
      (1 - ‖((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * ((2 : ℝ) * (1 / 4))) ≤ 2 := by
    rw [div_le_iff₀ (sub_pos.mpr hrK)]; nlinarith
  have hstep_contr : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 / 16 →
      (fderiv ℝ quadMapFin2 y).IsInvertible ∧
      ‖PaperLib.Optimization.newtonStep quadMapFin2 y‖ ≤ (1 / 8 : ℝ) * ‖y‖ := fun y hy ↦ by
    have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    obtain ⟨hinv, _⟩ := isInvertible_fderiv_of_mem_closedBall (r := 1 / 4) (K := 2)
      (by norm_num) (by norm_num) hderiv0 (fun u _ v _ ↦ quadMapFin2_lip u v) hrK hmem
    have hbound := (norm_add_step_sub_le_of_isInexactStep (r := 1 / 4) (K := 2) (η := 0)
      (by norm_num) (by norm_num) hF0 hderiv0 (fun z _ ↦ hdiff z)
      (fun u _ v _ ↦ quadMapFin2_lip u v) hrK hmem le_rfl (isInexactStep_newtonStep hinv)).1
    simp only [add_sub_cancel, sub_zero, zero_mul, zero_add] at hbound
    refine ⟨hinv, hbound.trans ?_⟩
    calc _ * (2 / 2 * ‖y‖ ^ 2) ≤ 2 * (1 * ‖y‖ ^ 2) :=
          mul_le_mul hM_le (by norm_num) (by positivity) (by norm_num)
      _ = 2 * ‖y‖ * ‖y‖ := by ring
      _ ≤ 2 * (1 / 16) * ‖y‖ := by gcongr
      _ = (1 / 8 : ℝ) * ‖y‖ := by ring
  have hind : ∀ j, ‖x j‖ ≤ 1 / 16 ∧ (fderiv ℝ quadMapFin2 (x j)).IsInvertible ∧
      ‖x (j + 1)‖ ≤ (1 / 8 : ℝ) * ‖x j‖ := fun j ↦ by
    induction j with
    | zero =>
      have h0 : ‖x 0‖ ≤ 1 / 16 := by
        dsimp only [x]; rw [PaperLib.Optimization.newtonIter_zero, hx₀_norm]
      obtain ⟨hinv0, hnext0⟩ := hstep_contr (x 0) h0
      exact ⟨h0, hinv0, by
        dsimp only [x]; rw [PaperLib.Optimization.newtonIter_succ]; exact hnext0⟩
    | succ j ih =>
      have hnj1 : ‖x (j + 1)‖ ≤ 1 / 16 := ih.2.2.trans (by linarith [ih.1])
      obtain ⟨hinv1, hnext1⟩ := hstep_contr (x (j + 1)) hnj1
      exact ⟨hnj1, hinv1, by
        dsimp only [x]; rw [PaperLib.Optimization.newtonIter_succ]; exact hnext1⟩
  have hseq : IsInexactNewtonSeq quadMapFin2 x s (fun _ ↦ 0) := fun j ↦ by
    refine ⟨by dsimp [s]; abel, le_rfl, zero_lt_one, ?_⟩
    dsimp only [s, x]; rw [PaperLib.Optimization.newtonIter_succ]
    exact isInexactStep_newtonStep (hind j).2.1
  have hpow : ∀ j, ‖x j‖ ≤ (1 / 8 : ℝ) ^ j * ‖x 0‖ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc ‖x (j + 1)‖ ≤ (1 / 8 : ℝ) * ‖x j‖ := (hind j).2.2
        _ ≤ (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ j * ‖x 0‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 8 : ℝ) ^ (j + 1) * ‖x 0‖ := by rw [pow_succ']; ring
  have htend : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)).mul_const ‖x 0‖)
  exact ⟨quadMapFin2, x, s, fun _ ↦ 0, hF0, hderiv0, hdiff, quadMapFin2_lip,
    by simpa [x] using hx₀_ne, by simpa [x] using hFx₀_ne, hseq, htend,
    exists_armijo_damping_step (hdiff (x 0)).hasFDerivAt (by simpa [x] using hFx₀_ne)
      le_rfl zero_lt_one (by norm_num) (by norm_num) (hseq.step 0)⟩

/-- **Sharpness witness at $\eta = 1$ on `EuclideanSpace ℝ (Fin 2)`**: at $x_0 = (1/4, 0) \ne 0$,
$s_j \equiv 0$ satisfies `IsInexactStep` with $\eta = 1$, yet $x_j \not\to 0$ and
$F(x_j) \not\to 0$. -/
private theorem exists_inexactStep_nonconvergent_at_one_fin2 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x s : ℕ → EuclideanSpace ℝ (Fin 2)),
      F 0 = 0 ∧
      HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 ∧
      (∀ z, DifferentiableAt ℝ F z) ∧
      (∀ u v, ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ 2 * ‖v - u‖) ∧
      x 0 ≠ 0 ∧ (∀ j, x (j + 1) = x j + s j) ∧
      (∀ j, IsInexactStep (fderiv ℝ F (x j)) F (x j) (s j) 1) ∧
      ¬ Tendsto x atTop (𝓝 0) ∧ ¬ Tendsto (fun j ↦ F (x j)) atTop (𝓝 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x₀] at h0
  have hFx₀_ne : quadMapFin2 x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [quadMapFin2, x₀] at h0
  refine ⟨quadMapFin2, fun _ ↦ x₀, fun _ ↦ 0,
    by ext i; fin_cases i <;> simp [quadMapFin2],
    by convert quadMapFin2_hasFDerivAt 0 using 1; exact quadMapFin2_deriv_zero.symm,
    fun z ↦ (quadMapFin2_hasFDerivAt z).differentiableAt, quadMapFin2_lip, hx₀_ne,
    fun _ ↦ by simp, fun _ ↦ by simp [isInexactStep_iff],
    fun htend ↦ hx₀_ne (tendsto_nhds_unique tendsto_const_nhds htend),
    fun htend ↦ hFx₀_ne (tendsto_nhds_unique tendsto_const_nhds htend)⟩

end NonVacuityAndSharpnessWitnesses

end PaperLib.Optimization.InexactNewton
