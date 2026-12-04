module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.ForcedLinear
public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Arbitrary-Stage Collocation Linear Exponential Runge–Kutta Integrators

Banach-space theory of arbitrary-stage collocation linear exponential Runge–Kutta integrators for
forced linear evolution equations $u'(t) = A u(t) + g(t)$ on $[t_0, t_0 + T]$, combining shifted
Duhamel flows, exponential Lagrange operator weights, stiff $\varphi$-series order conditions,
Cauchy–Rolle interpolation remainders, and affine Parareal defect cancellation.

## Main declarations

- `NumericalAnalysis.forcedLinearFlow` (with `_def`, `forcedLinearFlow_eq_exp_add_integral`,
  `forcedLinearFlow_self`, `forcedLinearFlow_step_eq`, `hasDerivAt_forcedLinearFlow`,
  `hasDerivWithinAt_forcedLinearFlow_Icc`, `hasDerivAt_forcedLinearFlow_of_mem_Ioo`): shifted
  Banach-space Duhamel variation-of-constants flow at $(t_0, z_0)$.
- `NumericalAnalysis.expLagrangeWeight`, `NumericalAnalysis.expLagrangeDefect` (with `_def`,
  `expLagrangeWeight_apply`, `expLagrangeWeight_zero_step`, `norm_expLagrangeWeight_le`,
  `sum_norm_expLagrangeWeight_le`, `sum_expLagrangeWeight_eq_phiSeries`,
  `expLagrangeDefect_eq_zero`): operator weights and stiff order conditions ($1 \le j \le s$).
- `NumericalAnalysis.expLagrangeStep`, `NumericalAnalysis.expLagrangeTrajectory` (with `_def`,
  `expLagrangeStep_zero_step`, `expLagrangeTrajectory_zero`, `expLagrangeTrajectory_succ`,
  `expLagrangeTrajectory_uniform_eq_fineIterate`, `expLagrangeStep_poly_forcing_eq_exact`):
  $s$-stage collocation step, variable-step rollout, and polynomial-forcing exactness.
- `NumericalAnalysis.norm_expLagrangeStep_sub_exact_le_integral`,
  `NumericalAnalysis.norm_expLagrangeStep_sub_exact_le`,
  `NumericalAnalysis.norm_fineIterate_expLagrangeStep_sub_exact_le`,
  `NumericalAnalysis.norm_substepPropagator_expLagrangeStep_sub_exact_le`,
  `NumericalAnalysis.norm_forcedLinearFlow_sub_expLagrangeTrajectory_le`: $O(\Delta\tau^{s+1})$
  local defect, $O(\Delta T \Delta t^s)$ substep error, and $O(\Delta\tau^s)$ global convergence.
- `NumericalAnalysis.expLagrangeStep_sub_expLagrangeStep`,
  `NumericalAnalysis.norm_expLagrangeStep_sub_sub_norm_le_zero`,
  `NumericalAnalysis.expLagrangeStep_sub_add_exact_sub_eq`,
  `NumericalAnalysis.norm_expLagrangeStep_sub_add_exact_sub_le_zero`,
  `NumericalAnalysis.norm_pararealIterate_expLagrangeStep_sub_forcedLinearFlow_le`: affine state
  homogeneity, coarse Lipschitz bounds, three-point defect cancellation, and Parareal convergence.
- `NumericalAnalysis.norm_exp_neg_smul_id_le_one`,
  `NumericalAnalysis.expLagrangeStep_twoStage_affine_real_eq_exact`,
  `NumericalAnalysis.expLagrangeStep_twoStage_sq_zero_op_error`,
  `NumericalAnalysis.expLagrangeStep_twoStage_sq_zero_op_error_pos`: dissipative contraction and
  concrete scalar witnesses on $\mathbb{R}$ for affine exactness and sharp quadratic defect.
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped Polynomial Topology

namespace NumericalAnalysis

private theorem continuous_eval_poly (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    (p.contDiff_aeval (𝕜 := ℝ) 0).continuous

private theorem basis_comp_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (c : β → ℝ) (i : α) :
    Lagrange.basis Finset.univ (c ∘ e) i = Lagrange.basis Finset.univ c (e i) := by
  simp only [Lagrange.basis]
  refine Finset.prod_bij (fun j _ ↦ e j)
    (fun j hj ↦ Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ e.injective h) (fun b hb ↦ ⟨e.symm b, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (by simp [← h]), Finset.mem_univ _⟩,
      e.apply_symm_apply b⟩) (fun _ _ ↦ rfl)

/-! ### 1. Shifted Duhamel Flow and Collocation Exponential Integrator Definitions -/

section NormedDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Shifted Duhamel variation-of-constants flow for $u'(t) = A u(t) + g(t)$ with initial condition
$u(t_0) = z_0$, defined via `forcedLinearDuhamel` by translating time around $t_0$. -/
noncomputable def forcedLinearFlow (A : X →L[ℝ] X) (g : ℝ → X) (t₀ : ℝ) (z₀ : X) (t : ℝ) : X :=
  forcedLinearDuhamel A (fun τ ↦ g (t₀ + τ)) z₀ (t - t₀)

/-- Definitional unfolding of `forcedLinearFlow`. -/
theorem forcedLinearFlow_def (A : X →L[ℝ] X) (g : ℝ → X) (t₀ : ℝ) (z₀ : X) (t : ℝ) :
    forcedLinearFlow A g t₀ z₀ t = forcedLinearDuhamel A (fun τ ↦ g (t₀ + τ)) z₀ (t - t₀) := rfl

/-- Explicit operator-exponential plus Bochner-integral formula for `forcedLinearFlow`. -/
theorem forcedLinearFlow_eq_exp_add_integral (A : X →L[ℝ] X) (g : ℝ → X) (t₀ : ℝ) (z₀ : X)
    (t : ℝ) : forcedLinearFlow A g t₀ z₀ t = NormedSpace.exp ((t - t₀) • A) z₀ +
      ∫ τ in (0 : ℝ)..(t - t₀), NormedSpace.exp (((t - t₀) - τ) • A) (g (t₀ + τ)) :=
  forcedLinearDuhamel_def A (fun τ ↦ g (t₀ + τ)) z₀ (t - t₀)

@[simp, grind =]
theorem forcedLinearFlow_self (A : X →L[ℝ] X) (g : ℝ → X) (t₀ : ℝ) (z₀ : X) :
    forcedLinearFlow A g t₀ z₀ t₀ = z₀ := by simp [forcedLinearFlow]

@[simp, grind =]
theorem forcedLinearFlow_zero_forcing (A : X →L[ℝ] X) (t₀ : ℝ) (z₀ : X) (t : ℝ) :
    forcedLinearFlow A 0 t₀ z₀ t = NormedSpace.exp ((t - t₀) • A) z₀ :=
  forcedLinearDuhamel_zero_forcing A z₀ (t - t₀)

@[simp, grind =]
theorem forcedLinearFlow_zero_shift (A : X →L[ℝ] X) (g : ℝ → X) (z₀ : X) (t : ℝ) :
    forcedLinearFlow A g 0 z₀ t = forcedLinearDuhamel A g z₀ t := by simp [forcedLinearFlow]

/-- Scalar homogeneity of `forcedLinearFlow` in forcing and initial value. -/
theorem forcedLinearFlow_smul (A : X →L[ℝ] X) (r : ℝ) (g : ℝ → X) (t₀ : ℝ) (z₀ : X) (t : ℝ) :
    forcedLinearFlow A (r • g) t₀ (r • z₀) t = r • forcedLinearFlow A g t₀ z₀ t :=
  forcedLinearDuhamel_smul A r (fun τ ↦ g (t₀ + τ)) z₀ (t - t₀)

/-- Bochner exponential Lagrange operator weight
$b_i(\Delta\tau A) = \int_0^1 \ell_i(\theta) \exp((1 - \theta) \Delta\tau A)\,d\theta \in
\mathcal{L}(X)$ associated with collocation nodes $c \colon \mathrm{Fin}\,s \to \mathbb{R}$. -/
noncomputable def expLagrangeWeight (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (Δτ : ℝ)
    (i : Fin s) : X →L[ℝ] X :=
  ∫ θ in (0 : ℝ)..1,
    (Lagrange.basis Finset.univ c i).eval θ • NormedSpace.exp (((1 - θ) * Δτ) • A)

/-- Definitional formula for `expLagrangeWeight`. -/
theorem expLagrangeWeight_def (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (Δτ : ℝ) (i : Fin s) :
    expLagrangeWeight A c Δτ i = ∫ θ in (0 : ℝ)..1,
      (Lagrange.basis Finset.univ c i).eval θ • NormedSpace.exp (((1 - θ) * Δτ) • A) := rfl

/-- Stiff polynomial order-condition defect operator
$\psi_j(\Delta\tau A) = \varphi_j(\Delta\tau A) - \sum_{i=1}^s \frac{c_i^{j-1}}{(j-1)!}
b_i(\Delta\tau A)$ in $\mathcal{L}(X)$. -/
noncomputable def expLagrangeDefect (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (Δτ : ℝ)
    (j : ℕ) : X →L[ℝ] X :=
  phiSeries j (Δτ • A) -
    ∑ i : Fin s, ((c i) ^ (j - 1) / ((j - 1).factorial : ℝ)) • expLagrangeWeight A c Δτ i

/-- Definitional formula for `expLagrangeDefect`. -/
theorem expLagrangeDefect_def (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (Δτ : ℝ) (j : ℕ) :
    expLagrangeDefect A c Δτ j = phiSeries j (Δτ • A) -
      ∑ i : Fin s, ((c i) ^ (j - 1) / ((j - 1).factorial : ℝ)) • expLagrangeWeight A c Δτ i := rfl

/-- One step of the $s$-stage collocation linear exponential Runge–Kutta method advancing $u \in X$
from $\tau$ by $\Delta\tau$:
$\exp(\Delta\tau A) u + \Delta\tau \sum_{i=1}^s b_i(\Delta\tau A) g(\tau + c_i \Delta\tau)$. -/
noncomputable def expLagrangeStep (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (g : ℝ → X)
    (τ Δτ : ℝ) (u : X) : X :=
  NormedSpace.exp (Δτ • A) u + Δτ • ∑ i : Fin s, expLagrangeWeight A c Δτ i (g (τ + c i * Δτ))

/-- Definitional formula for `expLagrangeStep`. -/
theorem expLagrangeStep_def (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (g : ℝ → X)
    (τ Δτ : ℝ) (u : X) : expLagrangeStep A c g τ Δτ u = NormedSpace.exp (Δτ • A) u +
      Δτ • ∑ i : Fin s, expLagrangeWeight A c Δτ i (g (τ + c i * Δτ)) := rfl

@[simp, grind =]
theorem expLagrangeStep_zero_step (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (g : ℝ → X)
    (τ : ℝ) (u : X) : expLagrangeStep A c g τ 0 u = u := by simp [expLagrangeStep]

@[simp, grind =]
theorem expLagrangeStep_zero_forcing (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (τ Δτ : ℝ)
    (u : X) : expLagrangeStep A c 0 τ Δτ u = NormedSpace.exp (Δτ • A) u := by simp [expLagrangeStep]

private theorem expLagrangeWeight_comp_equiv (A : X →L[ℝ] X) {m s : ℕ} (e : Fin (m + 1) ≃ Fin s)
    (c : Fin s → ℝ) (Δτ : ℝ) (i : Fin (m + 1)) :
    expLagrangeWeight A (c ∘ e) Δτ i = expLagrangeWeight A c Δτ (e i) := by
  simp only [expLagrangeWeight_def, basis_comp_equiv e c i]

private theorem expLagrangeStep_comp_equiv (A : X →L[ℝ] X) {m s : ℕ} (e : Fin (m + 1) ≃ Fin s)
    (c : Fin s → ℝ) (g : ℝ → X) (τ Δτ : ℝ) (z : X) :
    expLagrangeStep A (c ∘ e) g τ Δτ z = expLagrangeStep A c g τ Δτ z := by
  simp only [expLagrangeStep_def]; congr 2; rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [expLagrangeWeight_comp_equiv A e c Δτ i]

/-- Variable-step trajectory of `expLagrangeStep` on a mesh `grid : ℕ → ℝ` starting at $u_0$. -/
noncomputable def expLagrangeTrajectory (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (g : ℝ → X)
    (grid : ℕ → ℝ) (u₀ : X) : ℕ → X
  | 0 => u₀
  | n + 1 => expLagrangeStep A c g (grid n) (grid (n + 1) - grid n)
      (expLagrangeTrajectory A c g grid u₀ n)

/-- Definitional recursion characterization of `expLagrangeTrajectory`. -/
theorem expLagrangeTrajectory_def (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (g : ℝ → X)
    (grid : ℕ → ℝ) (u₀ : X) (n : ℕ) : expLagrangeTrajectory A c g grid u₀ n =
      Nat.rec u₀ (fun m acc ↦ expLagrangeStep A c g (grid m) (grid (m + 1) - grid m) acc) n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [expLagrangeTrajectory, ih]

@[simp, grind =]
theorem expLagrangeTrajectory_zero (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (g : ℝ → X)
    (grid : ℕ → ℝ) (u₀ : X) : expLagrangeTrajectory A c g grid u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem expLagrangeTrajectory_succ (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (g : ℝ → X)
    (grid : ℕ → ℝ) (u₀ : X) (n : ℕ) : expLagrangeTrajectory A c g grid u₀ (n + 1) =
      expLagrangeStep A c g (grid n) (grid (n + 1) - grid n)
        (expLagrangeTrajectory A c g grid u₀ n) := rfl

/-- On a uniform grid `j ↦ T_n + j * Δt`, `expLagrangeTrajectory` coincides with `fineIterate`. -/
theorem expLagrangeTrajectory_uniform_eq_fineIterate (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (g : ℝ → X) (T_n Δt : ℝ) (v : X) (m : ℕ) :
    expLagrangeTrajectory A c g (fun j : ℕ ↦ T_n + (j : ℝ) * Δt) v m =
      fineIterate (fun j : ℕ ↦ expLagrangeStep A c g (T_n + (j : ℝ) * Δt) Δt) v m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [expLagrangeTrajectory_succ, fineIterate_succ, ih]; congr 1; push_cast; ring

/-- Uniform operator-norm bound for `expLagrangeWeight`: if $\|\exp(t A)\| \le M_A$ for all
$t \ge 0$ and $\Delta\tau \ge 0$, then
$\|b_i(\Delta\tau A)\| \le M_A \int_0^1 |\ell_i(\theta)|\,d\theta$. -/
theorem norm_expLagrangeWeight_le (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) {Δτ M_A : ℝ}
    (hΔτ : 0 ≤ Δτ) (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ M_A) (i : Fin s) :
    ‖expLagrangeWeight A c Δτ i‖ ≤
      M_A * ∫ θ in (0 : ℝ)..1, |(Lagrange.basis Finset.univ c i).eval θ| := by
  rw [expLagrangeWeight_def]
  have hcont : Continuous fun θ : ℝ ↦ M_A * |(Lagrange.basis Finset.univ c i).eval θ| :=
    continuous_const.mul (continuous_eval_poly _).abs
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun θ hθ ↦ ?_) (hcont.intervalIntegrable 0 1)).trans_eq
      (intervalIntegral.integral_const_mul _ _)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hA ((1 - θ) * Δτ) (mul_nonneg (sub_nonneg.mpr hθ.2) hΔτ)) (abs_nonneg _)

/-- Total operator-norm sum bound for `expLagrangeWeight` in terms of `Lagrange.lebesgueSum`. -/
theorem sum_norm_expLagrangeWeight_le (A : X →L[ℝ] X) {m : ℕ} (c : Fin (m + 1) → ℝ) {Δτ M_A : ℝ}
    (hΔτ : 0 ≤ Δτ) (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ M_A) :
    ∑ i : Fin (m + 1), ‖expLagrangeWeight A c Δτ i‖ ≤
      M_A * ∫ θ in (0 : ℝ)..1, Lagrange.lebesgueSum c θ := by
  calc ∑ i : Fin (m + 1), ‖expLagrangeWeight A c Δτ i‖
      ≤ ∑ i : Fin (m + 1),
          M_A * ∫ θ in (0 : ℝ)..1, |(Lagrange.basis Finset.univ c i).eval θ| :=
        Finset.sum_le_sum fun i _ ↦ norm_expLagrangeWeight_le A c hΔτ hA i
    _ = M_A * ∫ θ in (0 : ℝ)..1, Lagrange.lebesgueSum c θ := by
        rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun i _ ↦
          (continuous_eval_poly _).abs.intervalIntegrable 0 1]; rfl

/-! ### 2. Affine State Homogeneity, Coarse Stability, and Three-Point Defect Cancellation -/

/-- Exact state-difference identity for `expLagrangeStep`: the affine forcing sum cancels
identically, leaving $\exp(\Delta T \cdot A)(v - w)$. -/
theorem expLagrangeStep_sub_expLagrangeStep (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (g : ℝ → X) (τ ΔT : ℝ) (v w : X) :
    expLagrangeStep A c g τ ΔT v - expLagrangeStep A c g τ ΔT w =
      NormedSpace.exp (ΔT • A) (v - w) := by
  simp only [expLagrangeStep, add_sub_add_right_eq_sub, ← map_sub]

/-- Non-expansiveness of `expLagrangeStep` under dissipative contraction
$\|\exp(t A)\| \le 1$ ($t \ge 0$) for $\Delta T \ge 0$. -/
theorem norm_expLagrangeStep_sub_le (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (g : ℝ → X) (τ : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (v w : X) :
    ‖expLagrangeStep A c g τ ΔT v - expLagrangeStep A c g τ ΔT w‖ ≤ ‖v - w‖ := by
  rw [expLagrangeStep_sub_expLagrangeStep]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (hA ΔT hΔT) (norm_nonneg _)).trans_eq (one_mul _))

/-- Zero-excess coarse contraction inequality
$\|\mathcal{G}(v) - \mathcal{G}(w)\| - \|v - w\| \le 0$ under $\|\exp(t A)\| \le 1$. -/
theorem norm_expLagrangeStep_sub_sub_norm_le_zero (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (g : ℝ → X) (τ : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (v w : X) :
    ‖expLagrangeStep A c g τ ΔT v - expLagrangeStep A c g τ ΔT w‖ - ‖v - w‖ ≤ 0 :=
  sub_nonpos.mpr (norm_expLagrangeStep_sub_le A c g τ hΔT hA v w)

/-- Coarse Parareal Lipschitz stability inequality
$\|\mathcal{G}(v) - \mathcal{G}(w)\| - \|v - w\| \le C \Delta T \|v - w\|$ for any $C \ge 0$. -/
theorem norm_expLagrangeStep_sub_sub_norm_le (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (g : ℝ → X) (τ : ℝ) {ΔT C : ℝ} (hΔT : 0 ≤ ΔT) (hC : 0 ≤ C)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (v w : X) :
    ‖expLagrangeStep A c g τ ΔT v - expLagrangeStep A c g τ ΔT w‖ - ‖v - w‖ ≤
      C * ΔT * ‖v - w‖ :=
  (norm_expLagrangeStep_sub_sub_norm_le_zero A c g τ hΔT hA v w).trans (by positivity)

/-- Exact three-point coarse-exact defect identity for forced linear evolution: both the numerical
and exact affine forcing terms cancel, leaving $\exp(\Delta T \cdot A)(v - \xi)$. -/
theorem expLagrangeStep_sub_add_exact_sub_eq (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (g : ℝ → X) (τ ΔT : ℝ) (v w ξ : X) :
    expLagrangeStep A c g τ ΔT v - expLagrangeStep A c g τ ΔT w +
        (NormedSpace.exp (ΔT • A) w +
          ∫ σ in (0 : ℝ)..ΔT, NormedSpace.exp ((ΔT - σ) • A) (g (τ + σ))) -
        (NormedSpace.exp (ΔT • A) ξ +
          ∫ σ in (0 : ℝ)..ΔT, NormedSpace.exp ((ΔT - σ) • A) (g (τ + σ))) =
      NormedSpace.exp (ΔT • A) (v - ξ) := by
  rw [expLagrangeStep_sub_expLagrangeStep, map_sub, map_sub]; abel

/-- Zero-excess three-point coarse-exact defect inequality
$\|\mathcal{G}(v) - \mathcal{G}(w) + \mathcal{H}(w) - \mathcal{H}(\xi)\| - \|v - \xi\| \le 0$
under dissipative contraction $\|\exp(t A)\| \le 1$. -/
theorem norm_expLagrangeStep_sub_add_exact_sub_le_zero (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (g : ℝ → X) (τ : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (v w ξ : X) :
    ‖expLagrangeStep A c g τ ΔT v - expLagrangeStep A c g τ ΔT w +
        (NormedSpace.exp (ΔT • A) w +
          ∫ σ in (0 : ℝ)..ΔT, NormedSpace.exp ((ΔT - σ) • A) (g (τ + σ))) -
        (NormedSpace.exp (ΔT • A) ξ +
          ∫ σ in (0 : ℝ)..ΔT, NormedSpace.exp ((ΔT - σ) • A) (g (τ + σ)))‖ -
      ‖v - ξ‖ ≤ 0 := by
  rw [expLagrangeStep_sub_add_exact_sub_eq]
  exact sub_nonpos.mpr ((ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (hA ΔT hΔT) (norm_nonneg _)).trans_eq (one_mul _)))

/-- Three-point Parareal defect Lipschitz stability inequality for any $C_L, C_M \ge 0$ and
$p \in \mathbb{N}$ under dissipative contraction $\|\exp(t A)\| \le 1$. -/
theorem norm_expLagrangeStep_sub_add_exact_sub_le (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (g : ℝ → X) (τ : ℝ) {ΔT C_L C_M : ℝ} (p : ℕ) (hΔT : 0 ≤ ΔT) (hCL : 0 ≤ C_L) (hCM : 0 ≤ C_M)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (v w ξ : X) :
    ‖expLagrangeStep A c g τ ΔT v - expLagrangeStep A c g τ ΔT w +
        (NormedSpace.exp (ΔT • A) w +
          ∫ σ in (0 : ℝ)..ΔT, NormedSpace.exp ((ΔT - σ) • A) (g (τ + σ))) -
        (NormedSpace.exp (ΔT • A) ξ +
          ∫ σ in (0 : ℝ)..ΔT, NormedSpace.exp ((ΔT - σ) • A) (g (τ + σ)))‖ -
      ‖v - ξ‖ ≤ C_L * ΔT * ‖v - ξ‖ + C_M * ΔT ^ (p + 1) * ‖w - ξ‖ :=
  (norm_expLagrangeStep_sub_add_exact_sub_le_zero A c g τ hΔT hA v w ξ).trans (by positivity)

/-- Dissipative contraction on any real normed space: for $\alpha \ge 0$, the negative scalar
multiple $-\alpha \cdot \mathrm{id}_X$ satisfies $\|\exp(t A)\| \le 1$ for all $t \ge 0$. -/
theorem norm_exp_neg_smul_id_le_one {α : ℝ} (hα : 0 ≤ α) :
    ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • ((-α) • ContinuousLinearMap.id ℝ X))‖ ≤ 1 := by
  intro t ht
  have heq : t • ((-α) • ContinuousLinearMap.id ℝ X) = (-(t * α)) • (1 : X →L[ℝ] X) := by
    rw [smul_smul, mul_neg]; rfl
  rw [heq]
  exact (TauCeti.norm_exp_smul_one_le ContinuousLinearMap.norm_id_le _).trans
    (Real.exp_le_one_iff.mpr (by nlinarith))

end NormedDefs

/-! ### 3. Banach-Space Cocycle, Differentiation, Order Conditions, and Convergence -/

section BanachTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Superposition principle (additivity in initial data and forcing) for `forcedLinearFlow`. -/
theorem forcedLinearFlow_add (A : X →L[ℝ] X) {g₁ g₂ : ℝ → X} (t₀ : ℝ) (z₁ z₂ : X) (t : ℝ)
    (hg₁ : IntervalIntegrable g₁ volume t₀ t) (hg₂ : IntervalIntegrable g₂ volume t₀ t) :
    forcedLinearFlow A (g₁ + g₂) t₀ (z₁ + z₂) t =
      forcedLinearFlow A g₁ t₀ z₁ t + forcedLinearFlow A g₂ t₀ z₂ t :=
  forcedLinearDuhamel_add A z₁ z₂ (t - t₀)
    (by simpa using hg₁.comp_add_left t₀) (by simpa using hg₂.comp_add_left t₀)

/-- Exact variation-of-constants cocycle identity for `forcedLinearFlow` from $t_1$ to $t_2$. -/
theorem forcedLinearFlow_step_eq (A : X →L[ℝ] X) {g : ℝ → X} (t₀ : ℝ) (z₀ : X) (t₁ t₂ : ℝ)
    (hg₁ : IntervalIntegrable g volume t₀ t₁) (hg₂ : IntervalIntegrable g volume t₁ t₂) :
    forcedLinearFlow A g t₀ z₀ t₂ =
      NormedSpace.exp ((t₂ - t₁) • A) (forcedLinearFlow A g t₀ z₀ t₁) +
        ∫ σ in (0 : ℝ)..(t₂ - t₁), NormedSpace.exp (((t₂ - t₁) - σ) • A) (g (t₁ + σ)) := by
  have hstep := forcedLinearDuhamel_step_eq A (b := fun τ ↦ g (t₀ + τ)) z₀ (t₁ - t₀) (t₂ - t₀)
    (by simpa using hg₁.comp_add_left t₀) (hg₂.comp_add_left t₀)
  rw [forcedLinearFlow_def, forcedLinearFlow_def, hstep,
    show (t₂ - t₀) - (t₁ - t₀) = t₂ - t₁ by ring]
  congr 1
  exact intervalIntegral.integral_congr fun σ _ ↦ by
    rw [show t₀ + (t₁ - t₀ + σ) = t₁ + σ by ring]

/-- Global differential characterization of `forcedLinearFlow`: for continuous $g$,
$\frac{d}{dt} u(t) = A u(t) + g(t)$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_forcedLinearFlow (A : X →L[ℝ] X) {g : ℝ → X} (hg : Continuous g)
    (t₀ : ℝ) (z₀ : X) (t : ℝ) :
    HasDerivAt (forcedLinearFlow A g t₀ z₀) (A (forcedLinearFlow A g t₀ z₀ t) + g t) t := by
  have hb : Continuous fun τ : ℝ ↦ g (t₀ + τ) := hg.comp (continuous_const.add continuous_id)
  have hd := (hasDerivAt_forcedLinearDuhamel A hb z₀ (t - t₀)).scomp t
    ((hasDerivAt_id t).sub_const t₀)
  simpa only [Function.comp_def, id_eq, ← forcedLinearFlow_def, add_sub_cancel, one_smul] using hd

/-- Within-interval differential characterization of `forcedLinearFlow`: if $g$ is continuous on
$[a, b]$ and $t_0 \in [a, b]$, then `forcedLinearFlow A g t₀ z₀` has derivative within $[a, b]$
equal to $A u(t) + g(t)$ at every $t \in [a, b]$. -/
theorem hasDerivWithinAt_forcedLinearFlow_Icc (A : X →L[ℝ] X) {g : ℝ → X} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hg : ContinuousOn g (Set.Icc a b)) (z₀ : X)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (forcedLinearFlow A g t₀ z₀)
      (A (forcedLinearFlow A g t₀ z₀ t) + g t) (Set.Icc a b) t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc a b := fun s ↦
    ⟨le_max_left a _, max_le hab (min_le_left b s)⟩
  have hclamp_eq : ∀ {s : ℝ}, s ∈ Set.Icc a b → clamp s = s := fun hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let g_ext : ℝ → X := fun s ↦ g (clamp s)
  have hg_ext_cont : Continuous g_ext :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hflow_eq : Set.EqOn (forcedLinearFlow A g t₀ z₀) (forcedLinearFlow A g_ext t₀ z₀)
      (Set.Icc a b) := fun s hs ↦ by
    simp only [forcedLinearFlow_eq_exp_add_integral]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hmem : t₀ + τ ∈ Set.Icc a b := by
      rcases Set.mem_uIcc.mp hτ with ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨by linarith [ht₀.1], by linarith [hs.2]⟩
      · exact ⟨by linarith [hs.1], by linarith [ht₀.2]⟩
    simp only [g_ext, hclamp_eq hmem]
  have hd := (hasDerivAt_forcedLinearFlow A hg_ext_cont t₀ z₀ t).hasDerivWithinAt
    (s := Set.Icc a b)
  rw [← hflow_eq ht, show g_ext t = g t from congrArg g (hclamp_eq ht)] at hd
  exact hd.congr hflow_eq (hflow_eq ht)

/-- Interior differential characterization of `forcedLinearFlow`: if $g$ is continuous on $[a, b]$,
$t_0 \in [a, b]$, and $t \in (a, b)$, then `forcedLinearFlow A g t₀ z₀` is differentiable at $t$
with derivative $A u(t) + g(t)$. -/
theorem hasDerivAt_forcedLinearFlow_of_mem_Ioo (A : X →L[ℝ] X) {g : ℝ → X} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hg : ContinuousOn g (Set.Icc a b)) (z₀ : X)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (forcedLinearFlow A g t₀ z₀) (A (forcedLinearFlow A g t₀ z₀ t) + g t) t :=
  (hasDerivWithinAt_forcedLinearFlow_Icc A ht₀ hg z₀ (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Homogeneous exactness of `expLagrangeTrajectory` on any time mesh `grid`. -/
theorem expLagrangeTrajectory_zero_forcing (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (grid : ℕ → ℝ) (u₀ : X) (n : ℕ) :
    expLagrangeTrajectory A c 0 grid u₀ n = NormedSpace.exp ((grid n - grid 0) • A) u₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expLagrangeTrajectory_succ, expLagrangeStep_zero_forcing, ih,
      ← ContinuousLinearMap.exp_add_smul_apply,
      show (grid (n + 1) - grid n) + (grid n - grid 0) = grid (n + 1) - grid 0 by ring]

private theorem intervalIntegrable_expLagrangeIntegrand (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ)
    (Δτ : ℝ) (i : Fin s) : IntervalIntegrable
      (fun θ : ℝ ↦ (Lagrange.basis Finset.univ c i).eval θ • NormedSpace.exp (((1 - θ) * Δτ) • A))
      volume 0 1 :=
  ((continuous_eval_poly _).smul
    ((differentiable_exp_smul_const ℝ A).continuous.comp
      ((continuous_const.sub continuous_id).mul continuous_const))).intervalIntegrable 0 1

/-- Vector evaluation of `expLagrangeWeight` via Bochner integration in $X$. -/
theorem expLagrangeWeight_apply (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (Δτ : ℝ)
    (i : Fin s) (v : X) : expLagrangeWeight A c Δτ i v =
      ∫ θ in (0 : ℝ)..1,
        (Lagrange.basis Finset.univ c i).eval θ • NormedSpace.exp (((1 - θ) * Δτ) • A) v := by
  simpa only [expLagrangeWeight_def, ContinuousLinearMap.apply_apply, smul_apply] using
    ((ContinuousLinearMap.apply ℝ X v).intervalIntegral_comp_comm
      (intervalIntegrable_expLagrangeIntegrand A c Δτ i)).symm

@[simp, grind =]
theorem expLagrangeWeight_zero_step (A : X →L[ℝ] X) {s : ℕ} (c : Fin s → ℝ) (i : Fin s) :
    expLagrangeWeight A c 0 i =
      (∫ θ in (0 : ℝ)..1, (Lagrange.basis Finset.univ c i).eval θ) • (1 : X →L[ℝ] X) := by
  simp [expLagrangeWeight_def, intervalIntegral.integral_smul_const]

@[simp, grind =]
theorem expLagrangeWeight_zero_op {s : ℕ} (c : Fin s → ℝ) (Δτ : ℝ) (i : Fin s) :
    expLagrangeWeight (0 : X →L[ℝ] X) c Δτ i =
      (∫ θ in (0 : ℝ)..1, (Lagrange.basis Finset.univ c i).eval θ) • (1 : X →L[ℝ] X) := by
  simp [expLagrangeWeight_def, intervalIntegral.integral_smul_const]

private theorem sum_expLagrangeWeight_eq_phiSeries_of_le (A : X →L[ℝ] X) {m : ℕ}
    {c : Fin (m + 1) → ℝ} (hc : Function.Injective c) (Δτ : ℝ) {k : ℕ} (hk : k ≤ m) :
    ∑ i : Fin (m + 1), ((c i) ^ k / (k.factorial : ℝ)) • expLagrangeWeight A c Δτ i =
      phiSeries (k + 1) (Δτ • A) := by
  let p : ℝ[X] := Polynomial.C ((k.factorial : ℝ)⁻¹) * Polynomial.X ^ k
  have hp_deg : p.natDegree ≤ m :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le k).trans hk)
  have hrecon : ∀ θ : ℝ,
      ∑ i : Fin (m + 1),
        (Lagrange.basis Finset.univ c i).eval θ * ((c i) ^ k / (k.factorial : ℝ)) =
      θ ^ k / (k.factorial : ℝ) := fun θ ↦ by
    simpa only [Lagrange.nodalReconstruct_apply, smul_eq_mul, p, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_eq_inv_mul] using
      Lagrange.nodalReconstruct_eval_poly hc hp_deg θ
  calc ∑ i : Fin (m + 1), ((c i) ^ k / (k.factorial : ℝ)) • expLagrangeWeight A c Δτ i
      = ∑ i : Fin (m + 1), ∫ θ in (0 : ℝ)..1,
          (((Lagrange.basis Finset.univ c i).eval θ * ((c i) ^ k / (k.factorial : ℝ))) •
            NormedSpace.exp (((1 - θ) * Δτ) • A)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [expLagrangeWeight_def, ← intervalIntegral.integral_smul]
          exact intervalIntegral.integral_congr fun θ _ ↦ by rw [smul_smul, mul_comm]
    _ = ∫ θ in (0 : ℝ)..1, ∑ i : Fin (m + 1),
          ((Lagrange.basis Finset.univ c i).eval θ * ((c i) ^ k / (k.factorial : ℝ))) •
            NormedSpace.exp (((1 - θ) * Δτ) • A) := by
        rw [intervalIntegral.integral_finsetSum]; intro i _
        exact (((continuous_eval_poly _).mul continuous_const).smul
          ((differentiable_exp_smul_const ℝ A).continuous.comp
            ((continuous_const.sub continuous_id).mul continuous_const))).intervalIntegrable 0 1
    _ = ∫ θ in (0 : ℝ)..1, (θ ^ k / (k.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • (Δτ • A)) :=
        intervalIntegral.integral_congr fun θ _ ↦ by rw [← Finset.sum_smul, hrecon θ, mul_smul]
    _ = phiSeries (k + 1) (Δτ • A) := (phiSeries_succ_eq_integral k (Δτ • A)).symm

/-- **Exact Stiff Polynomial Order Condition**: for $m + 1$ pairwise distinct nodes $c_i$ and every
$k \in \mathrm{Fin}(m + 1)$,
$\sum_{i=0}^m \frac{c_i^k}{k!} b_i(\Delta\tau A) = \varphi_{k+1}(\Delta\tau A)$. -/
theorem sum_expLagrangeWeight_eq_phiSeries (A : X →L[ℝ] X) {m : ℕ} {c : Fin (m + 1) → ℝ}
    (hc : Function.Injective c) (Δτ : ℝ) (k : Fin (m + 1)) :
    ∑ i : Fin (m + 1), ((c i) ^ k.1 / (k.1.factorial : ℝ)) • expLagrangeWeight A c Δτ i =
      phiSeries (k.1 + 1) (Δτ • A) :=
  sum_expLagrangeWeight_eq_phiSeries_of_le A hc Δτ (Nat.le_of_lt_succ k.isLt)

/-- **Vanishing of Stiff Order Defects ($\psi_j(\Delta\tau A) = 0$ for $1 \le j \le s$)**: for any
stage count $s \ge 1$, pairwise distinct nodes $c \colon \mathrm{Fin}\,s \to \mathbb{R}$, and index
$1 \le j \le s$, `expLagrangeDefect A c Δτ j = 0`. -/
theorem expLagrangeDefect_eq_zero (A : X →L[ℝ] X) {s : ℕ} {c : Fin s → ℝ}
    (hc : Function.Injective c) (Δτ : ℝ) {j : ℕ} (hj₁ : 1 ≤ j) (hjs : j ≤ s) :
    expLagrangeDefect A c Δτ j = 0 := by
  have hs : 1 ≤ s := hj₁.trans hjs
  set m := s - 1
  have hm : m + 1 = s := Nat.sub_add_cancel hs
  let e : Fin (m + 1) ≃ Fin s := finCongr hm
  have hsum : ∑ i : Fin s,
        ((c i) ^ (j - 1) / ((j - 1).factorial : ℝ)) • expLagrangeWeight A c Δτ i =
      ∑ i : Fin (m + 1),
        (((c ∘ e) i) ^ (j - 1) / ((j - 1).factorial : ℝ)) • expLagrangeWeight A (c ∘ e) Δτ i := by
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [expLagrangeWeight_comp_equiv A e c Δτ i]
  rw [expLagrangeDefect_def, hsum, sum_expLagrangeWeight_eq_phiSeries_of_le A
    (hc.comp e.injective) Δτ (by omega), Nat.sub_add_cancel hj₁, sub_self]

/-- **Polynomial-Forcing One-Step Exactness**: for $s \ge 1$ pairwise distinct nodes $c_i$,
`expLagrangeStep` integrates every polynomial-in-time forcing
$g(\tau + \sigma) = \sum_{k=0}^{s-1} \frac{\sigma^k}{k!} v_k$ over $[\tau, \tau + \Delta\tau]$
($\Delta\tau \in \mathbb{R}$) without truncation error for every bounded operator $A$. -/
theorem expLagrangeStep_poly_forcing_eq_exact (A : X →L[ℝ] X) {m : ℕ} {c : Fin (m + 1) → ℝ}
    (hc : Function.Injective c) {g : ℝ → X} (v : Fin (m + 1) → X) (τ Δτ : ℝ)
    (hg : ∀ σ : ℝ, g (τ + σ) = ∑ k : Fin (m + 1), (σ ^ k.1 / (k.1.factorial : ℝ)) • v k)
    (z : X) : expLagrangeStep A c g τ Δτ z = NormedSpace.exp (Δτ • A) z +
        ∫ σ in (0 : ℝ)..Δτ, NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ)) := by
  have hnum : Δτ • ∑ i : Fin (m + 1), expLagrangeWeight A c Δτ i (g (τ + c i * Δτ)) =
      ∑ k : Fin (m + 1), (Δτ ^ (k.1 + 1)) • phiSeries (k.1 + 1) (Δτ • A) (v k) := by
    simp_rw [hg, map_sum, map_smul, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : ∀ i : Fin (m + 1),
        Δτ • (((c i * Δτ) ^ k.1 / (k.1.factorial : ℝ)) • expLagrangeWeight A c Δτ i (v k)) =
          (Δτ ^ (k.1 + 1)) •
            (((c i) ^ k.1 / (k.1.factorial : ℝ)) • expLagrangeWeight A c Δτ i) (v k) := fun i ↦ by
      rw [smul_apply, smul_smul, smul_smul]; congr 1; rw [mul_pow, pow_succ']; ring
    simp_rw [hterm, ← Finset.smul_sum, ← sum_apply, sum_expLagrangeWeight_eq_phiSeries A hc Δτ k]
  have hexact : ∫ σ in (0 : ℝ)..Δτ, NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ)) =
      ∑ k : Fin (m + 1), (Δτ ^ (k.1 + 1)) • phiSeries (k.1 + 1) (Δτ • A) (v k) := by
    have hcongr : (fun σ : ℝ ↦ NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ))) = fun σ : ℝ ↦
        ∑ k : Fin (m + 1), NormedSpace.exp ((Δτ - σ) • A) ((σ ^ k.1 / (k.1.factorial : ℝ)) • v k) :=
      funext fun σ ↦ by rw [hg σ, map_sum]
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ ↦ duhamelMonomialIntegral_clm_eq A k.1 Δτ (v k)
    · intro k _
      exact (((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply
        (((continuous_pow k.1).div_const _).smul continuous_const)).intervalIntegrable 0 Δτ
  rw [expLagrangeStep_def, hnum, hexact]

/-! ### 4. Local Truncation Error via Cauchy–Rolle Lagrange Interpolation -/

private theorem norm_expLagrangeStep_sub_exact_le_integral_succ (A : X →L[ℝ] X) {m : ℕ}
    {c : Fin (m + 1) → ℝ} (hc : Function.Injective c) (hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → X} {t₀ T τ Δτ B_s M_A : ℝ} (hΔτ : 0 ≤ Δτ)
    (hτ : τ ∈ Set.Icc t₀ (t₀ + T)) (hτ_end : τ + Δτ ≤ t₀ + T)
    (hg : ContDiffOn ℝ (m + 1) g (Set.Icc t₀ (t₀ + T)))
    (hBs : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      ‖iteratedDerivWithin (m + 1) g (Set.Icc t₀ (t₀ + T)) t‖ ≤ B_s)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ M_A) (z : X) :
    ‖expLagrangeStep A c g τ Δτ z -
        (NormedSpace.exp (Δτ • A) z +
          ∫ σ in (0 : ℝ)..Δτ, NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ)))‖ ≤
      M_A * (B_s / ((m + 1).factorial : ℝ)) *
        (∫ θ in (0 : ℝ)..1, ∏ i : Fin (m + 1), |θ - c i|) * Δτ ^ (m + 2) := by
  rcases eq_or_lt_of_le hΔτ with rfl | hΔτ_pos
  · simp
  · have hab : t₀ < t₀ + T := lt_of_lt_of_le (by linarith [hτ.1]) hτ_end
    have hMA : 0 ≤ M_A := (norm_nonneg _).trans (hA 0 le_rfl)
    let ξ : Fin (m + 1) → ℝ := fun i ↦ τ + Δτ * c i
    have hξ_inj : Function.Injective ξ := fun i j hij ↦
      hc (mul_left_cancel₀ hΔτ_pos.ne' (add_left_cancel hij))
    have hξ_mem : ∀ i, ξ i ∈ Set.Icc t₀ (t₀ + T) := fun i ↦
      ⟨by nlinarith [hτ.1, (hc_mem i).1], by nlinarith [hτ_end, (hc_mem i).2]⟩
    have hnum_int : ∑ i : Fin (m + 1), expLagrangeWeight A c Δτ i (g (τ + c i * Δτ)) =
        ∫ θ in (0 : ℝ)..1, NormedSpace.exp (((1 - θ) * Δτ) • A)
          (Lagrange.nodalReconstruct c (fun i ↦ g (τ + Δτ * c i)) θ) := by
      simp_rw [expLagrangeWeight_apply, show ∀ i, c i * Δτ = Δτ * c i from fun i ↦ mul_comm _ _]
      rw [← intervalIntegral.integral_finsetSum]
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [Lagrange.nodalReconstruct_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
      · intro i _
        exact ((continuous_eval_poly _).smul
          (((differentiable_exp_smul_const ℝ A).continuous.comp
            ((continuous_const.sub continuous_id).mul continuous_const)).clm_apply
            continuous_const)).intervalIntegrable 0 1
    have hexact_int : ∫ σ in (0 : ℝ)..Δτ, NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ)) =
        Δτ • ∫ θ in (0 : ℝ)..1, NormedSpace.exp (((1 - θ) * Δτ) • A) (g (τ + Δτ * θ)) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun σ : ℝ ↦ NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ)))
        (a := (0 : ℝ)) (b := (1 : ℝ)) (c := Δτ) hΔτ_pos.ne'
      simp only [mul_zero, mul_one] at hcomp
      rw [← smul_inv_smul₀ hΔτ_pos.ne' (∫ σ in (0 : ℝ)..Δτ, _), ← hcomp]; congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [show Δτ - Δτ * θ = (1 - θ) * Δτ by ring]
    have hg_unit_cont : ContinuousOn (fun θ : ℝ ↦ g (τ + Δτ * θ)) (Set.Icc 0 1) :=
      hg.continuousOn.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun θ hθ ↦ ⟨by nlinarith [hτ.1, hθ.1], by nlinarith [hτ_end, hθ.2]⟩
    have hexp_cont : Continuous fun θ : ℝ ↦ NormedSpace.exp (((1 - θ) * Δτ) • A) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp
        ((continuous_const.sub continuous_id).mul continuous_const)
    have hdiff : expLagrangeStep A c g τ Δτ z - (NormedSpace.exp (Δτ • A) z +
          ∫ σ in (0 : ℝ)..Δτ, NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ))) =
        Δτ • ∫ θ in (0 : ℝ)..1, NormedSpace.exp (((1 - θ) * Δτ) • A)
          (Lagrange.nodalReconstruct c (fun i ↦ g (τ + Δτ * c i)) θ - g (τ + Δτ * θ)) := by
      rw [expLagrangeStep_def, add_sub_add_left_eq_sub, hnum_int, hexact_int, ← smul_sub,
        ← intervalIntegral.integral_sub
          ((hexp_cont.clm_apply (Lagrange.contDiff_nodalReconstruct c _ 0).continuous
            ).intervalIntegrable 0 1)
          ((hexp_cont.continuousOn.clm_apply hg_unit_cont).intervalIntegrable_of_Icc zero_le_one)]
      congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ (map_sub _ _ _).symm
    rw [hdiff, norm_smul, Real.norm_of_nonneg hΔτ_pos.le]
    have hmaj_cont : Continuous fun θ : ℝ ↦
        (M_A * (B_s / ((m + 1).factorial : ℝ)) * Δτ ^ (m + 1)) *
          ∏ i : Fin (m + 1), |θ - c i| := by fun_prop
    have hint_bound : ‖∫ θ in (0 : ℝ)..1, NormedSpace.exp (((1 - θ) * Δτ) • A)
          (Lagrange.nodalReconstruct c (fun i ↦ g (τ + Δτ * c i)) θ - g (τ + Δτ * θ))‖ ≤
        (M_A * (B_s / ((m + 1).factorial : ℝ)) * Δτ ^ (m + 1)) *
          ∫ θ in (0 : ℝ)..1, ∏ i : Fin (m + 1), |θ - c i| := by
      refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
        (hmaj_cont.intervalIntegrable 0 1)).trans_eq (intervalIntegral.integral_const_mul _ _)
      have hθ_mem : τ + Δτ * θ ∈ Set.Icc t₀ (t₀ + T) :=
        ⟨by nlinarith [hτ.1, hθ.1.le], by nlinarith [hτ_end, hθ.2]⟩
      have hexp_le := hA ((1 - θ) * Δτ) (mul_nonneg (sub_nonneg.mpr hθ.2) hΔτ_pos.le)
      have hrem := Lagrange.norm_sub_nodalReconstruct_le hab hξ_inj hξ_mem hg hBs hθ_mem
      rw [Lagrange.nodalReconstruct_affine hΔτ_pos.ne' (fun i ↦ g (τ + Δτ * c i)) θ] at hrem
      have hprod : ∏ i : Fin (m + 1), |(τ + Δτ * θ) - ξ i| =
          Δτ ^ (m + 1) * ∏ i : Fin (m + 1), |θ - c i| := by
        have hfac : ∀ i : Fin (m + 1), |(τ + Δτ * θ) - ξ i| = Δτ * |θ - c i| := fun i ↦ by
          dsimp [ξ]; rw [show (τ + Δτ * θ) - (τ + Δτ * c i) = Δτ * (θ - c i) by ring,
            abs_mul, abs_of_pos hΔτ_pos]
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [hprod] at hrem
      calc ‖NormedSpace.exp (((1 - θ) * Δτ) • A)
              (Lagrange.nodalReconstruct c (fun i ↦ g (τ + Δτ * c i)) θ - g (τ + Δτ * θ))‖
          ≤ ‖NormedSpace.exp (((1 - θ) * Δτ) • A)‖ *
              ‖g (τ + Δτ * θ) - Lagrange.nodalReconstruct c (fun i ↦ g (τ + Δτ * c i)) θ‖ := by
            rw [norm_sub_rev]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_A * (B_s / ((m + 1).factorial : ℝ) *
              (Δτ ^ (m + 1) * ∏ i : Fin (m + 1), |θ - c i|)) :=
            mul_le_mul hexp_le hrem (norm_nonneg _) hMA
        _ = (M_A * (B_s / ((m + 1).factorial : ℝ)) * Δτ ^ (m + 1)) *
              ∏ i : Fin (m + 1), |θ - c i| := by ring
    calc Δτ * ‖∫ θ in (0 : ℝ)..1, NormedSpace.exp (((1 - θ) * Δτ) • A)
            (Lagrange.nodalReconstruct c (fun i ↦ g (τ + Δτ * c i)) θ - g (τ + Δτ * θ))‖
        ≤ Δτ * ((M_A * (B_s / ((m + 1).factorial : ℝ)) * Δτ ^ (m + 1)) *
            ∫ θ in (0 : ℝ)..1, ∏ i : Fin (m + 1), |θ - c i|) :=
          mul_le_mul_of_nonneg_left hint_bound hΔτ_pos.le
      _ = M_A * (B_s / ((m + 1).factorial : ℝ)) *
            (∫ θ in (0 : ℝ)..1, ∏ i : Fin (m + 1), |θ - c i|) * Δτ ^ (m + 2) := by
          rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring

/-- **Sharp One-Step Local Truncation Error Bound**: for $s \ge 1$ pairwise distinct collocation
nodes $c_i \in [0, 1]$, step size $\Delta\tau \ge 0$ with $[\tau, \tau + \Delta\tau] \subseteq
[t_0, t_0 + T]$, forcing $g \in C^s([t_0, t_0 + T]; X)$ satisfying $\|g^{(s)}\| \le B_s$, and
semigroup bound $\|\exp(t A)\| \le M_A$ ($t \ge 0$), the one-step defect is bounded by
$M_A \frac{B_s}{s!} \left(\int_0^1 \prod_{i=1}^s |\theta - c_i|\,d\theta\right)
\Delta\tau^{s+1}$. -/
theorem norm_expLagrangeStep_sub_exact_le_integral (A : X →L[ℝ] X) {s : ℕ} (hs : 1 ≤ s)
    {c : Fin s → ℝ} (hc : Function.Injective c) (hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → X} {t₀ T τ Δτ B_s M_A : ℝ} (hΔτ : 0 ≤ Δτ)
    (hτ : τ ∈ Set.Icc t₀ (t₀ + T)) (hτ_end : τ + Δτ ≤ t₀ + T)
    (hg : ContDiffOn ℝ s g (Set.Icc t₀ (t₀ + T)))
    (hBs : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖iteratedDerivWithin s g (Set.Icc t₀ (t₀ + T)) t‖ ≤ B_s)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ M_A) (z : X) :
    ‖expLagrangeStep A c g τ Δτ z -
        (NormedSpace.exp (Δτ • A) z +
          ∫ σ in (0 : ℝ)..Δτ, NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ)))‖ ≤
      M_A * (B_s / (s.factorial : ℝ)) *
        (∫ θ in (0 : ℝ)..1, ∏ i : Fin s, |θ - c i|) * Δτ ^ (s + 1) := by
  set m := s - 1
  have hm : m + 1 = s := Nat.sub_add_cancel hs
  have hm2 : m + 2 = s + 1 := by omega
  let e : Fin (m + 1) ≃ Fin s := finCongr hm
  have hmain := norm_expLagrangeStep_sub_exact_le_integral_succ A (hc.comp e.injective)
    (fun i ↦ hc_mem (e i)) hΔτ hτ hτ_end (hm.symm ▸ hg) (hm.symm ▸ hBs) hA z
  rw [expLagrangeStep_comp_equiv A e c g τ Δτ z] at hmain
  have hprod : ∀ θ : ℝ, ∏ i : Fin (m + 1), |θ - (c ∘ e) i| = ∏ i : Fin s, |θ - c i| :=
    fun θ ↦ e.prod_comp fun i ↦ |θ - c i|
  simpa only [hprod, hm, hm2] using hmain

/-- **Uniform One-Step Local Truncation Error Bound**: since $|\theta - c_i| \le 1$ on $[0, 1]$,
the one-step defect of `expLagrangeStep` is bounded uniformly across all node sets in $[0, 1]$ by
$M_A \frac{B_s}{s!} \Delta\tau^{s+1}$. -/
theorem norm_expLagrangeStep_sub_exact_le (A : X →L[ℝ] X) {s : ℕ} (hs : 1 ≤ s)
    {c : Fin s → ℝ} (hc : Function.Injective c) (hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → X} {t₀ T τ Δτ B_s M_A : ℝ} (hΔτ : 0 ≤ Δτ)
    (hτ : τ ∈ Set.Icc t₀ (t₀ + T)) (hτ_end : τ + Δτ ≤ t₀ + T)
    (hg : ContDiffOn ℝ s g (Set.Icc t₀ (t₀ + T)))
    (hBs : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖iteratedDerivWithin s g (Set.Icc t₀ (t₀ + T)) t‖ ≤ B_s)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ M_A) (z : X) :
    ‖expLagrangeStep A c g τ Δτ z -
        (NormedSpace.exp (Δτ • A) z +
          ∫ σ in (0 : ℝ)..Δτ, NormedSpace.exp ((Δτ - σ) • A) (g (τ + σ)))‖ ≤
      M_A * (B_s / (s.factorial : ℝ)) * Δτ ^ (s + 1) := by
  have hMA : 0 ≤ M_A := (norm_nonneg _).trans (hA 0 le_rfl)
  have hBs0 : 0 ≤ B_s := (norm_nonneg _).trans (hBs τ hτ)
  have hint_le : ∫ θ in (0 : ℝ)..1, ∏ i : Fin s, |θ - c i| ≤ 1 := by
    have hcont : Continuous fun θ : ℝ ↦ ∏ i : Fin s, |θ - c i| := by fun_prop
    calc ∫ θ in (0 : ℝ)..1, ∏ i : Fin s, |θ - c i|
        ≤ ∫ _θ in (0 : ℝ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont.intervalIntegrable 0 1) intervalIntegrable_const fun θ hθ ↦ ?_
          calc ∏ i : Fin s, |θ - c i|
              ≤ ∏ _i : Fin s, (1 : ℝ) := by
                gcongr with i
                exact abs_sub_le_iff.mpr
                  ⟨by linarith [hθ.2, (hc_mem i).1], by linarith [hθ.1, (hc_mem i).2]⟩
            _ = 1 := Finset.prod_const_one
      _ = 1 := by simp
  refine (norm_expLagrangeStep_sub_exact_le_integral A hs hc hc_mem hΔτ hτ hτ_end hg hBs hA z).trans
    ?_
  calc M_A * (B_s / (s.factorial : ℝ)) *
          (∫ θ in (0 : ℝ)..1, ∏ i : Fin s, |θ - c i|) * Δτ ^ (s + 1)
      ≤ M_A * (B_s / (s.factorial : ℝ)) * 1 * Δτ ^ (s + 1) := by gcongr
    _ = M_A * (B_s / (s.factorial : ℝ)) * Δτ ^ (s + 1) := by ring

/-! ### 5. Variable-Step Global Error, $M$-Substep Fine Error, and Parareal Convergence -/

private theorem grid_mono_le {grid : ℕ → ℝ} {N : ℕ}
    (hmono : ∀ j < N, grid j ≤ grid (j + 1)) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ N → grid a ≤ grid b := by
  intro a b hab hbN
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ b ih =>
    rcases Nat.of_le_succ hab with hab' | rfl
    · exact (ih hab' (Nat.le_of_succ_le hbN)).trans (hmono b (Nat.lt_of_succ_le hbN))
    · exact le_rfl

/-- **Subinterval Variable-Step Error Bound**: on any monotone mesh `grid` inside $[t_0, t_0 + T]$
with step sizes $\le \Delta\tau$, dissipative contraction $\|\exp(t A)\| \le 1$ ($t \ge 0$) yields
the global error bound $(\mathrm{grid}\,n - \mathrm{grid}\,0) \frac{B_s}{s!} \Delta\tau^s$ at step
$n$. -/
theorem norm_forcedLinearFlow_sub_expLagrangeTrajectory_le_sub (A : X →L[ℝ] X) {s : ℕ}
    (hs : 1 ≤ s) {c : Fin s → ℝ} (hc : Function.Injective c)
    (hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → X} {grid : ℕ → ℝ}
    {t₀ T Δτ B_s : ℝ} {n : ℕ}
    (h0_ge : t₀ ≤ grid 0) (hn_le : grid n ≤ t₀ + T)
    (hmono : ∀ j < n, grid j ≤ grid (j + 1))
    (hstep : ∀ j < n, grid (j + 1) - grid j ≤ Δτ)
    (hg : ContDiffOn ℝ s g (Set.Icc t₀ (t₀ + T)))
    (hBs : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖iteratedDerivWithin s g (Set.Icc t₀ (t₀ + T)) t‖ ≤ B_s)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (u₀ : X) :
    ‖forcedLinearFlow A g (grid 0) u₀ (grid n) - expLagrangeTrajectory A c g grid u₀ n‖ ≤
      (grid n - grid 0) * (B_s / (s.factorial : ℝ)) * Δτ ^ s := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hgk_le : grid k ≤ grid (k + 1) := hmono k (Nat.lt_succ_self k)
    have hg0_le_k : grid 0 ≤ grid k := grid_mono_le hmono (Nat.zero_le k) (Nat.le_succ k)
    have hk_T : grid k ≤ t₀ + T := hgk_le.trans hn_le
    have ih_k := ih hk_T (fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    set hk := grid (k + 1) - grid k
    have hhk_nn : 0 ≤ hk := sub_nonneg.mpr hgk_le
    have hhk_le : hk ≤ Δτ := hstep k (Nat.lt_succ_self k)
    have hBs0 : 0 ≤ B_s := (norm_nonneg _).trans (hBs (grid 0) ⟨h0_ge, hg0_le_k.trans hk_T⟩)
    set uk := expLagrangeTrajectory A c g grid u₀ k
    set fk := forcedLinearFlow A g (grid 0) u₀ (grid k)
    have hdecomp : forcedLinearFlow A g (grid 0) u₀ (grid (k + 1)) -
          expLagrangeTrajectory A c g grid u₀ (k + 1) =
        NormedSpace.exp (hk • A) (fk - uk) -
          (expLagrangeStep A c g (grid k) hk uk - (NormedSpace.exp (hk • A) uk +
              ∫ σ in (0 : ℝ)..hk, NormedSpace.exp ((hk - σ) • A) (g (grid k + σ)))) := by
      rw [forcedLinearFlow_step_eq A (grid 0) u₀ (grid k) (grid (k + 1))
          ((hg.continuousOn.mono (Set.Icc_subset_Icc h0_ge hk_T)).intervalIntegrable_of_Icc
            hg0_le_k)
          ((hg.continuousOn.mono (Set.Icc_subset_Icc (h0_ge.trans hg0_le_k) hn_le)
            ).intervalIntegrable_of_Icc hgk_le),
        expLagrangeTrajectory_succ, map_sub]; abel
    have hprop : ‖NormedSpace.exp (hk • A) (fk - uk)‖ ≤ ‖fk - uk‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (hA hk hhk_nn) (norm_nonneg _)).trans_eq (one_mul _))
    have hlte : ‖expLagrangeStep A c g (grid k) hk uk - (NormedSpace.exp (hk • A) uk +
            ∫ σ in (0 : ℝ)..hk, NormedSpace.exp ((hk - σ) • A) (g (grid k + σ)))‖ ≤
        hk * (B_s / (s.factorial : ℝ)) * Δτ ^ s := by
      calc ‖expLagrangeStep A c g (grid k) hk uk - (NormedSpace.exp (hk • A) uk +
              ∫ σ in (0 : ℝ)..hk, NormedSpace.exp ((hk - σ) • A) (g (grid k + σ)))‖
          ≤ 1 * (B_s / (s.factorial : ℝ)) * hk ^ (s + 1) :=
            norm_expLagrangeStep_sub_exact_le A hs hc hc_mem hhk_nn
              ⟨h0_ge.trans hg0_le_k, hk_T⟩ (by dsimp [hk]; linarith) hg hBs hA uk
        _ = hk * (B_s / (s.factorial : ℝ)) * hk ^ s := by rw [pow_succ]; ring
        _ ≤ hk * (B_s / (s.factorial : ℝ)) * Δτ ^ s := by gcongr
    rw [hdecomp]
    exact (norm_sub_le _ _).trans ((add_le_add (hprop.trans ih_k) hlte).trans_eq
      (by dsimp [hk]; ring))

/-- **Global Variable-Step Convergence Bound**: for $s \ge 1$ pairwise distinct nodes
$c_i \in [0, 1]$, dissipative contraction $\|\exp(t A)\| \le 1$ ($t \ge 0$), forcing
$g \in C^s([t_0, t_0 + T]; X)$ with $\|g^{(s)}\| \le B_s$, and any monotone mesh `grid` from $t_0$
to $t_0 + T$ with step sizes $\le \Delta\tau$, every step $n \le N_T$ satisfies
$\|u(\mathrm{grid}\,n) - u_n\| \le T \frac{B_s}{s!} \Delta\tau^s$. -/
theorem norm_forcedLinearFlow_sub_expLagrangeTrajectory_le (A : X →L[ℝ] X) {s : ℕ}
    (hs : 1 ≤ s) {c : Fin s → ℝ} (hc : Function.Injective c)
    (hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → X} {grid : ℕ → ℝ}
    {t₀ T Δτ B_s : ℝ} {N_T n : ℕ}
    (h0 : grid 0 = t₀) (hNT : grid N_T = t₀ + T)
    (hmono : ∀ j < N_T, grid j ≤ grid (j + 1))
    (hstep : ∀ j < N_T, grid (j + 1) - grid j ≤ Δτ)
    (hg : ContDiffOn ℝ s g (Set.Icc t₀ (t₀ + T)))
    (hBs : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖iteratedDerivWithin s g (Set.Icc t₀ (t₀ + T)) t‖ ≤ B_s)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (u₀ : X) (hn : n ≤ N_T) :
    ‖forcedLinearFlow A g t₀ u₀ (grid n) - expLagrangeTrajectory A c g grid u₀ n‖ ≤
      T * (B_s / (s.factorial : ℝ)) * Δτ ^ s := by
  rcases eq_zero_or_pos N_T with rfl | hNT_pos
  · obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    have hT0 : T = 0 := by linarith
    simp [h0, hT0]
  · have hΔτ : 0 ≤ Δτ := (sub_nonneg.mpr (hmono 0 hNT_pos)).trans (hstep 0 hNT_pos)
    have hn_le_NT : grid n ≤ t₀ + T := by have := grid_mono_le hmono hn le_rfl; linarith
    have ht₀_le : t₀ ≤ t₀ + T := by have := grid_mono_le hmono (Nat.zero_le N_T) le_rfl; linarith
    have hBs0 : 0 ≤ B_s := (norm_nonneg _).trans (hBs t₀ ⟨le_rfl, ht₀_le⟩)
    have hsub := norm_forcedLinearFlow_sub_expLagrangeTrajectory_le_sub A hs hc hc_mem (Δτ := Δτ)
      h0.symm.le hn_le_NT (fun j hj ↦ hmono j (lt_of_lt_of_le hj hn))
      (fun j hj ↦ hstep j (lt_of_lt_of_le hj hn)) hg hBs hA u₀
    rw [h0] at hsub
    have hgn : grid n - t₀ ≤ T := by linarith
    exact hsub.trans (by gcongr)

/-- **$M$-Substep Fine Propagator Error Bound**: applying $M$ uniform substeps of `expLagrangeStep`
of size $\Delta t \ge 0$ ($M \Delta t = \Delta T$) across $[T_n, T_n + \Delta T] \subseteq
[t_0, t_0 + T]$ under dissipative contraction $\|\exp(t A)\| \le 1$ ($t \ge 0$) approximates the
exact coarse Duhamel update within $\frac{B_s}{s!} \Delta T \Delta t^s$. -/
theorem norm_fineIterate_expLagrangeStep_sub_exact_le (A : X →L[ℝ] X) {s M : ℕ}
    (hs : 1 ≤ s) {c : Fin s → ℝ} (hc : Function.Injective c)
    (hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → X}
    {t₀ T T_n Δt ΔT B_s : ℝ} (hΔt : 0 ≤ Δt) (hMΔt : (M : ℝ) * Δt = ΔT)
    (hTn : T_n ∈ Set.Icc t₀ (t₀ + T)) (hTn_end : T_n + ΔT ≤ t₀ + T)
    (hg : ContDiffOn ℝ s g (Set.Icc t₀ (t₀ + T)))
    (hBs : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖iteratedDerivWithin s g (Set.Icc t₀ (t₀ + T)) t‖ ≤ B_s)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (v : X) :
    ‖fineIterate (fun j : ℕ ↦ expLagrangeStep A c g (T_n + (j : ℝ) * Δt) Δt) v M -
        (NormedSpace.exp (ΔT • A) v +
          ∫ σ in (0 : ℝ)..ΔT, NormedSpace.exp ((ΔT - σ) • A) (g (T_n + σ)))‖ ≤
      (B_s / (s.factorial : ℝ)) * ΔT * Δt ^ s := by
  let subgrid : ℕ → ℝ := fun j ↦ T_n + (j : ℝ) * Δt
  have hsub0 : subgrid 0 = T_n := by simp [subgrid]
  have hsubM : subgrid M = T_n + ΔT := by simp [subgrid, hMΔt]
  have hdiff_step : ∀ j : ℕ, subgrid (j + 1) - subgrid j = Δt := fun j ↦ by
    dsimp [subgrid]; push_cast; ring
  have hflow_eq : forcedLinearFlow A g T_n v (T_n + ΔT) = NormedSpace.exp (ΔT • A) v +
      ∫ σ in (0 : ℝ)..ΔT, NormedSpace.exp ((ΔT - σ) • A) (g (T_n + σ)) := by
    rw [forcedLinearFlow_eq_exp_add_integral, add_sub_cancel_left]
  have hmain := norm_forcedLinearFlow_sub_expLagrangeTrajectory_le_sub A hs hc hc_mem
    (grid := subgrid) (Δτ := Δt) (n := M) (hsub0 ▸ hTn.1) (hsubM ▸ hTn_end)
    (fun j _ ↦ by linarith [hdiff_step j]) (fun j _ ↦ (hdiff_step j).le) hg hBs hA v
  rw [hsub0, hsubM, hflow_eq, expLagrangeTrajectory_uniform_eq_fineIterate, norm_sub_rev,
    add_sub_cancel_left] at hmain
  exact hmain.trans_eq (by ring)

/-- **`substepPropagator` Fine Error Bound**: specialization of
`norm_fineIterate_expLagrangeStep_sub_exact_le` to `substepPropagator` on a uniform two-level grid
with $(M : \mathbb{R}) \Delta t = \Delta T$ and $(N : \mathbb{R}) \Delta T = T$. -/
theorem norm_substepPropagator_expLagrangeStep_sub_exact_le (A : X →L[ℝ] X) {s M N n : ℕ}
    (hs : 1 ≤ s) {c : Fin s → ℝ} (hc : Function.Injective c)
    (hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → X}
    {t₀ T Δt ΔT B_s : ℝ} (hΔt : 0 ≤ Δt) (hMΔt : (M : ℝ) * Δt = ΔT)
    (hNT : (N : ℝ) * ΔT = T) (hn : n < N)
    (hg : ContDiffOn ℝ s g (Set.Icc t₀ (t₀ + T)))
    (hBs : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖iteratedDerivWithin s g (Set.Icc t₀ (t₀ + T)) t‖ ≤ B_s)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1) (v : X) :
    ‖substepPropagator (fun l : ℕ ↦ expLagrangeStep A c g (t₀ + (l : ℝ) * Δt) Δt) M n v -
        (NormedSpace.exp (ΔT • A) v +
          ∫ σ in (0 : ℝ)..ΔT,
            NormedSpace.exp ((ΔT - σ) • A) (g ((t₀ + (n : ℝ) * ΔT) + σ)))‖ ≤
      (B_s / (s.factorial : ℝ)) * ΔT * Δt ^ s := by
  have hΔT : 0 ≤ ΔT := hMΔt ▸ mul_nonneg (Nat.cast_nonneg M) hΔt
  have hn1 : ((n + 1 : ℕ) : ℝ) * ΔT ≤ T :=
    hNT ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hn)) hΔT
  have hTn_mem : t₀ + (n : ℝ) * ΔT ∈ Set.Icc t₀ (t₀ + T) :=
    ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hΔT), by push_cast at hn1; linarith⟩
  have heq : substepPropagator (fun l : ℕ ↦ expLagrangeStep A c g (t₀ + (l : ℝ) * Δt) Δt) M n v =
      fineIterate
        (fun j : ℕ ↦ expLagrangeStep A c g ((t₀ + (n : ℝ) * ΔT) + (j : ℝ) * Δt) Δt) v M := by
    rw [substepPropagator_def]
    refine fineIterate_congr v fun j _ _ ↦ ?_
    congr 1; push_cast; rw [← hMΔt]; ring
  rw [heq]
  exact norm_fineIterate_expLagrangeStep_sub_exact_le A hs hc hc_mem hΔt hMΔt hTn_mem
    (by push_cast at hn1; linarith) hg hBs hA v

/-- **Banach-Space Parareal Linear Exponential Runge–Kutta Convergence Bound**: combining any
coarse propagator `G` with an $M$-substepped $q$-stage `expLagrangeStep` fine propagator on a
two-level uniform grid ($M \Delta t = \Delta T$, $N \Delta T = T$) under dissipative contraction
$\|\exp(t A)\| \le 1$ yields $\|U_n^{(k)} - u(t_0 + n \Delta T)\| \le T \frac{B_q}{q!} \Delta t^q$
for every $n \le N$ with $n \le k$. -/
theorem norm_pararealIterate_expLagrangeStep_sub_forcedLinearFlow_le (A : X →L[ℝ] X)
    (G : ℕ → X → X) {q M N k n : ℕ} (hq : 1 ≤ q) {c_F : Fin q → ℝ}
    (hcF : Function.Injective c_F) (hcF_mem : ∀ i, c_F i ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → X} {t₀ T Δt ΔT B_q : ℝ} (z₀ : X)
    (hΔt : 0 ≤ Δt) (hMΔt : (M : ℝ) * Δt = ΔT) (hNT : (N : ℝ) * ΔT = T)
    (hg : ContDiffOn ℝ q g (Set.Icc t₀ (t₀ + T)))
    (hBq : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖iteratedDerivWithin q g (Set.Icc t₀ (t₀ + T)) t‖ ≤ B_q)
    (hA : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ 1)
    (hnN : n ≤ N) (hnk : n ≤ k) :
    ‖pararealIterate G
          (substepPropagator
            (fun l : ℕ ↦ expLagrangeStep A c_F g (t₀ + (l : ℝ) * Δt) Δt) M) z₀ k n -
        forcedLinearFlow A g t₀ z₀ (t₀ + (n : ℝ) * ΔT)‖ ≤
      T * (B_q / (q.factorial : ℝ)) * Δt ^ q := by
  rw [pararealIterate_eq_fineIterate_of_le _ _ z₀ hnk, fineIterate_substepPropagator,
    ← expLagrangeTrajectory_uniform_eq_fineIterate, norm_sub_rev,
    show t₀ + (n : ℝ) * ΔT = t₀ + ((n * M : ℕ) : ℝ) * Δt by push_cast; rw [mul_assoc, hMΔt]]
  exact norm_forcedLinearFlow_sub_expLagrangeTrajectory_le A hq hcF hcF_mem
    (grid := fun l : ℕ ↦ t₀ + (l : ℝ) * Δt) (N_T := N * M) (n := n * M)
    (by simp) (by simp [mul_assoc, hMΔt, hNT]) (fun l _ ↦ by push_cast; linarith)
    (fun l _ ↦ by push_cast; linarith) hg hBq hA z₀ (Nat.mul_le_mul_right M hnN)

end BanachTheory

/-! ### 6. Concrete Scalar Witnesses on $\mathbb{R}$ -/

section RealWitnesses

private theorem injective_twoStageNodes : Function.Injective (![0, 1] : Fin 2 → ℝ) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- **Positive Exactness Witness ($s = 2$, Affine Forcing)**: on $X = \mathbb{R}$ with Lobatto
collocation nodes $c = (0, 1)$ and any stiff scalar operator $a \cdot \mathrm{id}_{\mathbb{R}}$,
the two-stage `expLagrangeStep` is exact on affine forcing $g(t) = 1 + t$ for all $\tau, \Delta\tau,
z \in \mathbb{R}$. -/
theorem expLagrangeStep_twoStage_affine_real_eq_exact (a τ Δτ z : ℝ) :
    expLagrangeStep (a • ContinuousLinearMap.id ℝ ℝ) ![0, 1] (fun t : ℝ ↦ 1 + t) τ Δτ z =
      forcedLinearFlow (a • ContinuousLinearMap.id ℝ ℝ) (fun t : ℝ ↦ 1 + t) τ z (τ + Δτ) := by
  rw [forcedLinearFlow_eq_exp_add_integral, add_sub_cancel_left]
  refine expLagrangeStep_poly_forcing_eq_exact (a • ContinuousLinearMap.id ℝ ℝ)
    injective_twoStageNodes ![1 + τ, 1] τ Δτ (fun σ ↦ ?_) z
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, smul_eq_mul]
  ring

/-- **Sharp Quadratic Defect Witness ($s = 2$, Quadratic Forcing)**: on $X = \mathbb{R}$ with
Lobatto nodes $c = (0, 1)$, $A = 0$, and quadratic forcing $g(t) = t^2$, the one-step local
truncation error at $\tau = 0, z = 0$ equals $\Delta\tau^3 / 6$ identically—attaining equality in
`norm_expLagrangeStep_sub_exact_le_integral`. -/
theorem expLagrangeStep_twoStage_sq_zero_op_error (Δτ : ℝ) :
    expLagrangeStep (0 : ℝ →L[ℝ] ℝ) ![0, 1] (fun t : ℝ ↦ t ^ 2) 0 Δτ 0 -
        forcedLinearFlow (0 : ℝ →L[ℝ] ℝ) (fun t : ℝ ↦ t ^ 2) 0 0 Δτ =
      Δτ ^ 3 / 6 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hb0 : ∀ θ : ℝ, (Lagrange.basis Finset.univ (![0, 1] : Fin 2 → ℝ) 0).eval θ = 1 - θ := by
    intro θ; have hd : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
    simp only [Lagrange.basis, Lagrange.basisDivisor, huniv, hd, Finset.prod_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]; ring
  have hb1 : ∀ θ : ℝ, (Lagrange.basis Finset.univ (![0, 1] : Fin 2 → ℝ) 1).eval θ = θ := by
    intro θ; have hd : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
    simp only [Lagrange.basis, Lagrange.basisDivisor, huniv, hd, Finset.prod_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]; ring
  have hw0 : ∫ θ in (0 : ℝ)..1, (Lagrange.basis Finset.univ (![0, 1] : Fin 2 → ℝ) 0).eval θ =
      1 / 2 := by
    simp_rw [hb0]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_id]
    norm_num
  have hw1 : ∫ θ in (0 : ℝ)..1, (Lagrange.basis Finset.univ (![0, 1] : Fin 2 → ℝ) 1).eval θ =
      1 / 2 := by simp_rw [hb1]; rw [integral_id]; norm_num
  rw [expLagrangeStep_def, Fin.sum_univ_two, expLagrangeWeight_zero_op, expLagrangeWeight_zero_op,
    hw0, hw1, forcedLinearFlow_eq_exp_add_integral]
  simp only [smul_zero, NormedSpace.exp_zero, one_apply_eq_self, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, add_zero, one_mul, sub_zero, zero_add,
    smul_apply, smul_eq_mul, integral_pow]; ring

/-- Strict positivity of the two-stage local truncation error on quadratic forcing $g(t) = t^2$
for every positive step size $\Delta\tau > 0$. -/
theorem expLagrangeStep_twoStage_sq_zero_op_error_pos {Δτ : ℝ} (hΔτ : 0 < Δτ) :
    0 < expLagrangeStep (0 : ℝ →L[ℝ] ℝ) ![0, 1] (fun t : ℝ ↦ t ^ 2) 0 Δτ 0 -
        forcedLinearFlow (0 : ℝ →L[ℝ] ℝ) (fun t : ℝ ↦ t ^ 2) 0 0 Δτ := by
  rw [expLagrangeStep_twoStage_sq_zero_op_error]; positivity

end RealWitnesses

end NumericalAnalysis
