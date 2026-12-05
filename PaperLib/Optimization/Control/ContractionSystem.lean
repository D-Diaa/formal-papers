module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Discrete-Time Nonlinear State-Space Contraction, Incremental Gain, and Interconnections

This module formalizes discrete-time nonlinear state-space contraction theory, incremental $\ell^2$
gain dissipation, fading-memory window approximation, Schur-stable linear time-invariant (LTI)
realization certificates, and series/parallel interconnections on `EuclideanSpace ℝ (Fin d)`:

1. **Nonlinear state-space models and rollouts (`Dynamics.NonlinearStateSpace`)**:
   `step`, `readout`, `stateSeq`, `outputSeq`, causality (`stateSeq_congr`, `outputSeq_congr`),
   and Markov time-shift (`stateSeq_add`, `outputSeq_add`).
2. **Incremental Lyapunov contraction and unique zero-input equilibria**: `IsContracting`,
   `IsExpContracting`, converse equivalence `isContracting_iff_isExpContracting`, and unique
   zero-input fixed point `IsContracting.existsUnique_zeroInput_fixedPt`.
3. **Incremental $\ell^2$ gain and fading-memory window approximation**: `HasIncrementalL2Gain`,
   finite/infinite-horizon output bounds (`sum_output_sq_le_add`, `sum_output_sq_le`,
   `tsum_output_sq_le`), state sensitivity (`norm_stateSeq_sub_le`), bounded-input state tube
   (`norm_stateSeq_sub_fixedPt_le`), prefix shift (`outputSeq_fixedPt_eq_shift`), and window
   approximation (`fadingMemory_state_window_approx`, `fadingMemory_window_approx`).
4. **Schur-stable LTI realizations (`Dynamics.ltiStateSpace`)**: `ltiStateSpace A B C D`,
   contraction and $\ell^2$ gain via Stein's equation (`isContracting_of_isSchurStable`,
   `hasIncrementalL2Gain_of_isSchurStable`), and $\ell^\infty$ gain
   (`linfty_gain_of_isSchurStable`).
5. **Series and parallel interconnections and scalar witnesses**: `series`, `addReadout`,
   preservation of contraction and incremental $\ell^2$ gain, `scalarContractiveLTI`, and
   `scalarIntegratorLTI`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix NNReal InnerProductSpace

namespace Dynamics

/-! ### 1. Nonlinear discrete-time state-space systems and rollouts -/

section StateSpaceModel

/-- Time-invariant discrete-time nonlinear state-space model with state dimension `n_x`, input
dimension `n_u`, and output dimension `n_y` on canonical `EuclideanSpace ℝ (Fin d)` carriers. -/
@[ext] structure NonlinearStateSpace (n_x n_u n_y : ℕ) where
  /-- One-step state transition map $x_{t+1} = f(x_t, u_t)$. -/
  step : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)
  /-- Instantaneous output readout map $y_t = h(x_t, u_t)$. -/
  readout : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y)

namespace NonlinearStateSpace

variable {n_x n_u n_y : ℕ}

/-- State trajectory `t ↦ sys.stateSeq x₀ u t` generated from initial state `x₀` and input
sequence `u` by `x_{t+1} = sys.step x_t (u t)`. -/
def stateSeq (sys : NonlinearStateSpace n_x n_u n_y) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : ℕ → EuclideanSpace ℝ (Fin n_x) :=
  PaperLib.Dynamics.stateRollout (fun _ ↦ sys.step) x₀ u

/-- Definitional unfolding of `NonlinearStateSpace.stateSeq`. -/
theorem stateSeq_def (sys : NonlinearStateSpace n_x n_u n_y) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    sys.stateSeq x₀ u = PaperLib.Dynamics.stateRollout (fun _ ↦ sys.step) x₀ u := rfl

/-- At time `0`, `sys.stateSeq x₀ u 0` equals the initial state `x₀`. -/
@[simp, grind =] lemma stateSeq_zero (sys : NonlinearStateSpace n_x n_u n_y)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    sys.stateSeq x₀ u 0 = x₀ := rfl

/-- One-step recurrence `sys.stateSeq x₀ u (t + 1) = sys.step (sys.stateSeq x₀ u t) (u t)`. -/
@[simp, grind =] lemma stateSeq_succ (sys : NonlinearStateSpace n_x n_u n_y)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    sys.stateSeq x₀ u (t + 1) = sys.step (sys.stateSeq x₀ u t) (u t) := rfl

/-- Output trajectory `t ↦ sys.outputSeq x₀ u t` obtained by evaluating `sys.readout` along
`sys.stateSeq x₀ u`. -/
def outputSeq (sys : NonlinearStateSpace n_x n_u n_y) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : ℕ → EuclideanSpace ℝ (Fin n_y) :=
  PaperLib.Dynamics.rolledOutOutput (fun _ ↦ sys.readout) (fun _ ↦ sys.step) x₀ u

/-- Definitional unfolding of `NonlinearStateSpace.outputSeq`. -/
theorem outputSeq_def (sys : NonlinearStateSpace n_x n_u n_y) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : sys.outputSeq x₀ u =
      PaperLib.Dynamics.rolledOutOutput (fun _ ↦ sys.readout) (fun _ ↦ sys.step) x₀ u := rfl

/-- Pointwise evaluation `sys.outputSeq x₀ u t = sys.readout (sys.stateSeq x₀ u t) (u t)`. -/
@[simp, grind =] lemma outputSeq_apply (sys : NonlinearStateSpace n_x n_u n_y)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    sys.outputSeq x₀ u t = sys.readout (sys.stateSeq x₀ u t) (u t) := rfl

/-- **Strict causality** of `stateSeq`: `sys.stateSeq x₀ u k` depends only on `u t` for `t < k`. -/
theorem stateSeq_congr (sys : NonlinearStateSpace n_x n_u n_y)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) : sys.stateSeq x₀ u₁ k = sys.stateSeq x₀ u₂ k :=
  PaperLib.Dynamics.stateRollout_congr_control hu

/-- **Causal congruence** of `outputSeq`: `sys.outputSeq x₀ u k` depends only on `u t` for
`t ≤ k`. -/
theorem outputSeq_congr (sys : NonlinearStateSpace n_x n_u n_y)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)} {k : ℕ}
    (hu : ∀ t ≤ k, u₁ t = u₂ t) : sys.outputSeq x₀ u₁ k = sys.outputSeq x₀ u₂ k :=
  PaperLib.Dynamics.rolledOutOutput_congr_control hu

/-- **Time-shift semigroup property** for `stateSeq`. -/
theorem stateSeq_add (sys : NonlinearStateSpace n_x n_u n_y) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (m n : ℕ) :
    sys.stateSeq x₀ u (m + n) = sys.stateSeq (sys.stateSeq x₀ u m) (fun k ↦ u (m + k)) n :=
  PaperLib.Dynamics.stateRollout_add (fun _ ↦ sys.step) x₀ u m n

/-- **Time-shift property** for `outputSeq` along `m + n`. -/
theorem outputSeq_add (sys : NonlinearStateSpace n_x n_u n_y) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (m n : ℕ) :
    sys.outputSeq x₀ u (m + n) = sys.outputSeq (sys.stateSeq x₀ u m) (fun k ↦ u (m + k)) n :=
  PaperLib.Dynamics.rolledOutOutput_add (fun _ ↦ sys.readout) (fun _ ↦ sys.step) x₀ u m n

/-- Constant input at an equilibrium `sys.step x₀ u₀ = x₀` keeps the state trajectory constant. -/
theorem stateSeq_eq_self_of_step_eq (sys : NonlinearStateSpace n_x n_u n_y)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {u₀ : EuclideanSpace ℝ (Fin n_u)}
    (hx : sys.step x₀ u₀ = x₀) (t : ℕ) : sys.stateSeq x₀ (fun _ ↦ u₀) t = x₀ := by
  induction t with | zero => rfl | succ t ih => rw [stateSeq_succ, ih, hx]

/-- Constant input at an equilibrium `sys.step x₀ u₀ = x₀` yields constant output. -/
theorem outputSeq_eq_self_of_step_eq (sys : NonlinearStateSpace n_x n_u n_y)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {u₀ : EuclideanSpace ℝ (Fin n_u)}
    (hx : sys.step x₀ u₀ = x₀) (t : ℕ) :
    sys.outputSeq x₀ (fun _ ↦ u₀) t = sys.readout x₀ u₀ := by
  rw [outputSeq_apply, sys.stateSeq_eq_self_of_step_eq hx t]

end NonlinearStateSpace

end StateSpaceModel

/-! ### 2. Incremental Lyapunov contraction and unique zero-input equilibrium -/

section IncrementalContraction

namespace NonlinearStateSpace

variable {n_x n_u n_y : ℕ}

/-- Incremental quadratic Lyapunov contraction of `sys`: there exist quadratically bounded
storage `V` (`c₁ ‖x₁ - x₂‖^2 ≤ V x₁ x₂ ≤ c₂ ‖x₁ - x₂‖^2` with `0 < c₁ ≤ c₂`) and rate
`α ∈ [0, 1)` such that `V (sys.step x₁ u) (sys.step x₂ u) ≤ α * V x₁ x₂` for all `x₁, x₂, u`. -/
def IsContracting (sys : NonlinearStateSpace n_x n_u n_y) : Prop :=
  ∃ (c₁ c₂ α : ℝ) (V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ),
    0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ α ∧ α < 1 ∧
    (∀ x₁ x₂, c₁ * ‖x₁ - x₂‖ ^ 2 ≤ V x₁ x₂ ∧ V x₁ x₂ ≤ c₂ * ‖x₁ - x₂‖ ^ 2) ∧
    (∀ x₁ x₂ u, V (sys.step x₁ u) (sys.step x₂ u) ≤ α * V x₁ x₂)

/-- Definitional unfolding of `NonlinearStateSpace.IsContracting`. -/
theorem isContracting_def (sys : NonlinearStateSpace n_x n_u n_y) : sys.IsContracting =
    (∃ (c₁ c₂ α : ℝ) (V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ), 0 < c₁ ∧
      c₁ ≤ c₂ ∧ 0 ≤ α ∧ α < 1 ∧ (∀ x₁ x₂, c₁ * ‖x₁ - x₂‖ ^ 2 ≤ V x₁ x₂ ∧
        V x₁ x₂ ≤ c₂ * ‖x₁ - x₂‖ ^ 2) ∧
      (∀ x₁ x₂ u, V (sys.step x₁ u) (sys.step x₂ u) ≤ α * V x₁ x₂)) := rfl

/-- Characterization of `NonlinearStateSpace.IsContracting`. -/
@[simp, grind =] theorem isContracting_iff (sys : NonlinearStateSpace n_x n_u n_y) :
    sys.IsContracting ↔ ∃ (c₁ c₂ α : ℝ)
      (V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      0 ≤ α ∧ α < 1 ∧ (∀ x₁ x₂, c₁ * ‖x₁ - x₂‖ ^ 2 ≤ V x₁ x₂ ∧ V x₁ x₂ ≤ c₂ * ‖x₁ - x₂‖ ^ 2) ∧
      (∀ x₁ x₂ u, V (sys.step x₁ u) (sys.step x₂ u) ≤ α * V x₁ x₂) := Iff.rfl

/-- Uniform exponential incremental state contraction of `sys`: there exist `C > 0` and
`ρ ∈ (0, 1)` such that `‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ≤ C * ρ ^ t * ‖x₁ - x₂‖`
for all `x₁, x₂, u, t`. -/
def IsExpContracting (sys : NonlinearStateSpace n_x n_u n_y) : Prop :=
  ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ),
      ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ≤ C * ρ ^ t * ‖x₁ - x₂‖

/-- Definitional unfolding of `NonlinearStateSpace.IsExpContracting`. -/
theorem isExpContracting_def (sys : NonlinearStateSpace n_x n_u n_y) : sys.IsExpContracting =
    (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin n_x))
      (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ),
      ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ≤ C * ρ ^ t * ‖x₁ - x₂‖) := rfl

/-- Characterization of `NonlinearStateSpace.IsExpContracting`. -/
@[simp, grind =] theorem isExpContracting_iff (sys : NonlinearStateSpace n_x n_u n_y) :
    sys.IsExpContracting ↔ ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin n_x))
      (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ),
      ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ≤ C * ρ ^ t * ‖x₁ - x₂‖ := Iff.rfl

/-- Every incrementally Lyapunov contracting system (`IsContracting`) is uniformly exponentially
contracting (`IsExpContracting`) with overshoot `√(c₂ / c₁)` and rate `max (√α) (1 / 2)`. -/
theorem IsContracting.isExpContracting {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) : sys.IsExpContracting := by
  obtain ⟨c₁, c₂, α, V, hc₁, hc₁₂, hα0, hα1, hquad, hstep⟩ := h
  let C : ℝ := √(c₂ / c₁); let ρ : ℝ := max (√α) (1 / 2)
  have hsqrt_lt : √α < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hα0 hα1
  refine ⟨C, Real.sqrt_pos.mpr (div_pos (hc₁.trans_le hc₁₂) hc₁), ρ,
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hsqrt_lt (by norm_num)⟩,
    fun x₁ x₂ u t ↦ ?_⟩
  have hV_pow : ∀ k : ℕ, V (sys.stateSeq x₁ u k) (sys.stateSeq x₂ u k) ≤ α ^ k * V x₁ x₂ :=
    fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [stateSeq_succ, stateSeq_succ, pow_succ']
        exact (hstep _ _ _).trans
          ((mul_le_mul_of_nonneg_left ih hα0).trans_eq (mul_assoc _ _ _).symm)
  have hcomb : c₁ * ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ^ 2 ≤
      α ^ t * (c₂ * ‖x₁ - x₂‖ ^ 2) := (hquad _ _).1.trans
    ((hV_pow t).trans (mul_le_mul_of_nonneg_left (hquad _ _).2 (pow_nonneg hα0 t)))
  have hdiv : ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ^ 2 ≤ (c₂ / c₁) * α ^ t * ‖x₁ - x₂‖ ^ 2 :=
    by
      have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hc₁.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at hmul; exact hmul.trans_eq (by ring)
  have hα_pow : α ^ t ≤ (ρ ^ t) ^ 2 := by
    have hsq : α ≤ ρ ^ 2 := by
      simpa [Real.sq_sqrt hα0] using pow_le_pow_left₀ (Real.sqrt_nonneg α) (le_max_left _ _) 2
    exact (pow_le_pow_left₀ hα0 hsq t).trans_eq (by rw [← pow_mul, ← pow_mul, mul_comm])
  have hnorm_sq : ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ^ 2 ≤ (C * ρ ^ t * ‖x₁ - x₂‖) ^ 2 :=
    by
      have hc21 : 0 ≤ c₂ / c₁ := div_nonneg (hc₁.trans_le hc₁₂).le hc₁.le
      have hC2 : C ^ 2 = c₂ / c₁ := Real.sq_sqrt hc21
      calc ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ^ 2 ≤
            ((c₂ / c₁) * ‖x₁ - x₂‖ ^ 2) * α ^ t := by linarith
        _ ≤ ((c₂ / c₁) * ‖x₁ - x₂‖ ^ 2) * (ρ ^ t) ^ 2 :=
            mul_le_mul_of_nonneg_left hα_pow (mul_nonneg hc21 (sq_nonneg _))
        _ = (C * ρ ^ t * ‖x₁ - x₂‖) ^ 2 := by rw [← hC2]; ring
  exact le_of_sq_le_sq hnorm_sq (by positivity)

/-- **Converse incremental Lyapunov theorem**: every uniformly exponentially contracting system
(`IsExpContracting`) admits a quadratically bounded incremental Lyapunov function (`IsContracting`)
constructed via $\sum_{t=0}^\infty \sup_u \|x_1(t) - x_2(t)\|^2$. -/
theorem IsExpContracting.isContracting {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsExpContracting) : sys.IsContracting := by
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := h
  let f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℕ → ℝ :=
    fun x₁ x₂ t ↦ ⨆ u : ℕ → EuclideanSpace ℝ (Fin n_u),
      ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ^ 2
  have hf_bdd : ∀ x₁ x₂ t, BddAbove (Set.range fun u : ℕ → EuclideanSpace ℝ (Fin n_u) ↦
      ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ^ 2) := fun x₁ x₂ t ↦
    ⟨(C * ρ ^ t * ‖x₁ - x₂‖) ^ 2,
      by rintro _ ⟨u, rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (hbound x₁ x₂ u t) 2⟩
  have hf_nonneg : ∀ x₁ x₂ t, 0 ≤ f x₁ x₂ t := fun x₁ x₂ t ↦
    le_ciSup_of_le (hf_bdd x₁ x₂ t) 0 (sq_nonneg _)
  have hf_le : ∀ x₁ x₂ t, f x₁ x₂ t ≤ (C ^ 2 * ‖x₁ - x₂‖ ^ 2) * (ρ ^ 2) ^ t := fun x₁ x₂ t ↦
    ciSup_le fun u ↦ (pow_le_pow_left₀ (norm_nonneg _) (hbound x₁ x₂ u t) 2).trans_eq
      (by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm t 2]; ring)
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  have hf_sum : ∀ x₁ x₂, Summable (f x₁ x₂) := fun x₁ x₂ ↦ Summable.of_nonneg_of_le
    (hf_nonneg x₁ x₂) (hf_le x₁ x₂) ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_left _)
  have hf_zero : ∀ x₁ x₂, f x₁ x₂ 0 = ‖x₁ - x₂‖ ^ 2 := fun x₁ x₂ ↦ by
    simp only [f, stateSeq_zero]; exact ciSup_const
  let V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ :=
    fun x₁ x₂ ↦ ∑' t : ℕ, f x₁ x₂ t
  let c₂ : ℝ := max 1 (C ^ 2 / (1 - ρ ^ 2)); have hc₂_ge : 1 ≤ c₂ := le_max_left _ _
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans_le hc₂_ge
  let α : ℝ := 1 - 1 / c₂
  have hV_upper : ∀ x₁ x₂, V x₁ x₂ ≤ c₂ * ‖x₁ - x₂‖ ^ 2 := fun x₁ x₂ ↦ ((hf_sum x₁ x₂).tsum_le_tsum
    (hf_le x₁ x₂) ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_left _)).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt]; ring) |>.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine ⟨1, c₂, α, V, zero_lt_one, hc₂_ge,
    by dsimp [α]; linarith [div_le_one_of_le₀ hc₂_ge hc₂_pos.le],
    by dsimp [α]; linarith [div_pos zero_lt_one hc₂_pos], fun x₁ x₂ ↦ ⟨((one_mul _).trans
      (hf_zero x₁ x₂).symm).trans_le ((hf_sum x₁ x₂).le_tsum 0 fun t _ ↦ hf_nonneg x₁ x₂ t),
      hV_upper x₁ x₂⟩, fun x₁ x₂ v ↦ ?_⟩
  have hf_shift : ∀ t : ℕ, f (sys.step x₁ v) (sys.step x₂ v) t ≤ f x₁ x₂ (t + 1) := fun t ↦
    ciSup_le fun u ↦ by
      let u' : ℕ → EuclideanSpace ℝ (Fin n_u)
        | 0 => v
        | k + 1 => u k
      have hseq : ∀ (z : EuclideanSpace ℝ (Fin n_x)) (k : ℕ),
          sys.stateSeq (sys.step z v) u k = sys.stateSeq z u' (k + 1) := fun z k ↦ by
        induction k with | zero => rfl | succ k ih => rw [stateSeq_succ, stateSeq_succ, ih]
      rw [hseq x₁ t, hseq x₂ t]; exact le_ciSup (hf_bdd x₁ x₂ (t + 1)) u'
  have hV_shift := (hf_sum (sys.step x₁ v) (sys.step x₂ v)).tsum_le_tsum hf_shift
    ((summable_nat_add_iff 1).mpr (hf_sum x₁ x₂))
  have hsplit : V x₁ x₂ = ‖x₁ - x₂‖ ^ 2 + ∑' t : ℕ, f x₁ x₂ (t + 1) := by
    rw [← hf_zero x₁ x₂]; exact (hf_sum x₁ x₂).tsum_eq_zero_add
  have hinv : (1 / c₂) * V x₁ x₂ ≤ ‖x₁ - x₂‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hV_upper x₁ x₂) (inv_nonneg.mpr hc₂_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc₂_pos.ne', one_mul, ← one_div] at hmul; exact hmul
  dsimp [α]; linarith

/-- Equivalence between incremental Lyapunov contraction (`IsContracting`) and uniform
exponential incremental contraction (`IsExpContracting`). -/
theorem isContracting_iff_isExpContracting (sys : NonlinearStateSpace n_x n_u n_y) :
    sys.IsContracting ↔ sys.IsExpContracting :=
  ⟨IsContracting.isExpContracting, IsExpContracting.isContracting⟩

/-- **Unique zero-input equilibrium via $N$-step Banach contraction**: for any incrementally
contracting system `sys`, choosing $N \ge 1$ with $C \rho^N < 1$ makes the $N$-step zero-input
transition map $x \mapsto \mathrm{stateSeq}(x, 0, N)$ a strict contraction on
`EuclideanSpace ℝ (Fin n_x)`, yielding a unique equilibrium `xStar` with
`sys.step xStar 0 = xStar`. -/
theorem IsContracting.existsUnique_zeroInput_fixedPt {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) :
    ∃! xStar : EuclideanSpace ℝ (Fin n_x), sys.step xStar 0 = xStar := by
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := h.isExpContracting
  have htend : Tendsto (fun N : ℕ ↦ C * ρ ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (eventually_lt_nhds zero_lt_one))
  let N : ℕ := max N₀ 1
  have hCN : C * ρ ^ N < 1 := hN₀ N (le_max_left _ _)
  let f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) := fun x ↦ sys.stateSeq x 0 N
  let K : ℝ≥0 := ⟨C * ρ ^ N, mul_nonneg hC.le (pow_nonneg hρ.1.le N)⟩
  have hcw : ContractingWith K f := ⟨by exact_mod_cast hCN, lipschitzWith_iff_dist_le_mul.mpr
    fun x₁ x₂ ↦ (hbound x₁ x₂ 0 N).trans_eq (by rw [dist_eq_norm]; rfl)⟩
  let xStar : EuclideanSpace ℝ (Fin n_x) := hcw.fixedPoint f
  have hf_comm : ∀ x : EuclideanSpace ℝ (Fin n_x), f (sys.step x 0) = sys.step (f x) 0 := fun x ↦
    calc f (sys.step x 0) =
          sys.stateSeq (sys.stateSeq x 0 1) (fun k : ℕ ↦ (0 : ℕ → _) (1 + k)) N := rfl
      _ = sys.stateSeq x 0 (1 + N) := (sys.stateSeq_add x 0 1 N).symm
      _ = sys.stateSeq x 0 (N + 1) := by rw [Nat.add_comm]
      _ = sys.step (f x) 0 := rfl
  have hstep_fixed : Function.IsFixedPt f (sys.step xStar 0) := by
    change f (sys.step xStar 0) = sys.step xStar 0
    rw [hf_comm xStar, hcw.fixedPoint_isFixedPt]
  exact ⟨xStar, hcw.fixedPoint_unique hstep_fixed,
    fun y hy ↦ hcw.fixedPoint_unique (sys.stateSeq_eq_self_of_step_eq hy N)⟩

/-- Canonical zero-input equilibrium of an incrementally contracting system `sys`. -/
noncomputable def IsContracting.zeroInputFixedPt {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) : EuclideanSpace ℝ (Fin n_x) :=
  Classical.choose h.existsUnique_zeroInput_fixedPt.exists

/-- The canonical zero-input equilibrium `h.zeroInputFixedPt` satisfies
`sys.step xStar 0 = xStar`. -/
@[simp]
theorem IsContracting.step_zeroInputFixedPt {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) : sys.step h.zeroInputFixedPt 0 = h.zeroInputFixedPt :=
  Classical.choose_spec h.existsUnique_zeroInput_fixedPt.exists

/-- Uniqueness of the zero-input equilibrium: any `x` with `sys.step x 0 = x` equals
`h.zeroInputFixedPt`. -/
theorem IsContracting.eq_zeroInputFixedPt_of_step_zero {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) {x : EuclideanSpace ℝ (Fin n_x)} (hx : sys.step x 0 = x) :
    x = h.zeroInputFixedPt :=
  h.existsUnique_zeroInput_fixedPt.unique hx h.step_zeroInputFixedPt

end NonlinearStateSpace

end IncrementalContraction

/-! ### 3. Incremental L2 gain and fading-memory window approximation -/

section IncrementalL2Gain

namespace NonlinearStateSpace

variable {n_x n_u n_y : ℕ}

/-- Incremental $\ell^2$ gain dissipation inequality for `sys`: there exist quadratically bounded
storage `V` (`c₃ ‖x₁ - x₂‖^2 ≤ V x₁ x₂ ≤ c₄ ‖x₁ - x₂‖^2` with `0 < c₃ ≤ c₄`) and gain `γ > 0`
such that `V (sys.step x₁ u₁) (sys.step x₂ u₂) - V x₁ x₂ ≤
γ^2 ‖u₁ - u₂‖^2 - ‖sys.readout x₁ u₁ - sys.readout x₂ u₂‖^2` for all `x₁, x₂, u₁, u₂`. -/
def HasIncrementalL2Gain (sys : NonlinearStateSpace n_x n_u n_y) : Prop :=
  ∃ (c₃ c₄ γ : ℝ) (V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ),
    0 < c₃ ∧ c₃ ≤ c₄ ∧ 0 < γ ∧
    (∀ x₁ x₂, c₃ * ‖x₁ - x₂‖ ^ 2 ≤ V x₁ x₂ ∧ V x₁ x₂ ≤ c₄ * ‖x₁ - x₂‖ ^ 2) ∧
    (∀ x₁ x₂ u₁ u₂, V (sys.step x₁ u₁) (sys.step x₂ u₂) - V x₁ x₂ ≤
      γ ^ 2 * ‖u₁ - u₂‖ ^ 2 - ‖sys.readout x₁ u₁ - sys.readout x₂ u₂‖ ^ 2)

/-- Definitional unfolding of `NonlinearStateSpace.HasIncrementalL2Gain`. -/
theorem hasIncrementalL2Gain_def (sys : NonlinearStateSpace n_x n_u n_y) :
    sys.HasIncrementalL2Gain = (∃ (c₃ c₄ γ : ℝ)
      (V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ), 0 < c₃ ∧ c₃ ≤ c₄ ∧
      0 < γ ∧ (∀ x₁ x₂, c₃ * ‖x₁ - x₂‖ ^ 2 ≤ V x₁ x₂ ∧ V x₁ x₂ ≤ c₄ * ‖x₁ - x₂‖ ^ 2) ∧
      (∀ x₁ x₂ u₁ u₂, V (sys.step x₁ u₁) (sys.step x₂ u₂) - V x₁ x₂ ≤
        γ ^ 2 * ‖u₁ - u₂‖ ^ 2 - ‖sys.readout x₁ u₁ - sys.readout x₂ u₂‖ ^ 2)) := rfl

/-- Characterization of `NonlinearStateSpace.HasIncrementalL2Gain`. -/
@[simp, grind =] theorem hasIncrementalL2Gain_iff (sys : NonlinearStateSpace n_x n_u n_y) :
    sys.HasIncrementalL2Gain ↔ ∃ (c₃ c₄ γ : ℝ)
      (V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ), 0 < c₃ ∧ c₃ ≤ c₄ ∧
      0 < γ ∧ (∀ x₁ x₂, c₃ * ‖x₁ - x₂‖ ^ 2 ≤ V x₁ x₂ ∧ V x₁ x₂ ≤ c₄ * ‖x₁ - x₂‖ ^ 2) ∧
      (∀ x₁ x₂ u₁ u₂, V (sys.step x₁ u₁) (sys.step x₂ u₂) - V x₁ x₂ ≤
        γ ^ 2 * ‖u₁ - u₂‖ ^ 2 - ‖sys.readout x₁ u₁ - sys.readout x₂ u₂‖ ^ 2) := Iff.rfl

private lemma sum_output_sq_le_add_of_dissipation {sys : NonlinearStateSpace n_x n_u n_y}
    {c₃ c₄ γ : ℝ} {V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ}
    (hquad : ∀ x₁ x₂, c₃ * ‖x₁ - x₂‖ ^ 2 ≤ V x₁ x₂ ∧ V x₁ x₂ ≤ c₄ * ‖x₁ - x₂‖ ^ 2)
    (hdiss : ∀ x₁ x₂ u₁ u₂, V (sys.step x₁ u₁) (sys.step x₂ u₂) - V x₁ x₂ ≤
      γ ^ 2 * ‖u₁ - u₂‖ ^ 2 - ‖sys.readout x₁ u₁ - sys.readout x₂ u₂‖ ^ 2)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n_x)) (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)) (T : ℕ) :
    c₃ * ‖sys.stateSeq x₁ u₁ T - sys.stateSeq x₂ u₂ T‖ ^ 2 +
        ∑ t ∈ Finset.range T, ‖sys.outputSeq x₁ u₁ t - sys.outputSeq x₂ u₂ t‖ ^ 2 ≤
      c₄ * ‖x₁ - x₂‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖u₁ t - u₂ t‖ ^ 2 := by
  have hV : V (sys.stateSeq x₁ u₁ T) (sys.stateSeq x₂ u₂ T) +
      ∑ t ∈ Finset.range T, ‖sys.outputSeq x₁ u₁ t - sys.outputSeq x₂ u₂ t‖ ^ 2 ≤
      V x₁ x₂ + γ ^ 2 * ∑ t ∈ Finset.range T, ‖u₁ t - u₂ t‖ ^ 2 := by
    induction T with | zero => simp | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      have hstep := hdiss (sys.stateSeq x₁ u₁ T) (sys.stateSeq x₂ u₂ T) (u₁ T) (u₂ T)
      have h_eq₁ : sys.outputSeq x₁ u₁ T = sys.readout (sys.stateSeq x₁ u₁ T) (u₁ T) := rfl
      have h_eq₂ : sys.outputSeq x₂ u₂ T = sys.readout (sys.stateSeq x₂ u₂ T) (u₂ T) := rfl
      rw [stateSeq_succ, stateSeq_succ, h_eq₁, h_eq₂]; linarith
  linarith [(hquad (sys.stateSeq x₁ u₁ T) (sys.stateSeq x₂ u₂ T)).1, (hquad x₁ x₂).2]

/-- **Finite-horizon incremental dissipation inequality**: terminal state norm squared plus
cumulative output difference energy is bounded by initial state norm squared plus `γ^2` times
cumulative input difference energy. -/
theorem HasIncrementalL2Gain.sum_output_sq_le_add {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.HasIncrementalL2Gain) : ∃ c₃ > 0, ∃ c₄ ≥ c₃, ∃ γ > 0,
      ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin n_x)) (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)) (T : ℕ),
        c₃ * ‖sys.stateSeq x₁ u₁ T - sys.stateSeq x₂ u₂ T‖ ^ 2 +
            ∑ t ∈ Finset.range T, ‖sys.outputSeq x₁ u₁ t - sys.outputSeq x₂ u₂ t‖ ^ 2 ≤
          c₄ * ‖x₁ - x₂‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.range T, ‖u₁ t - u₂ t‖ ^ 2 := by
  obtain ⟨c₃, c₄, γ, V, hc₃, hc₃₄, hγ, hquad, hdiss⟩ := h
  exact ⟨c₃, hc₃, c₄, hc₃₄, γ, hγ, sum_output_sq_le_add_of_dissipation hquad hdiss⟩

/-- **Finite-horizon incremental $\ell^2$ output gain bound** from a common initial state `x₀`. -/
theorem HasIncrementalL2Gain.sum_output_sq_le {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.HasIncrementalL2Gain) : ∃ γ > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n_x))
      (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)) (T : ℕ),
      ∑ t ∈ Finset.range T, ‖sys.outputSeq x₀ u₁ t - sys.outputSeq x₀ u₂ t‖ ^ 2 ≤
        γ ^ 2 * ∑ t ∈ Finset.range T, ‖u₁ t - u₂ t‖ ^ 2 := by
  obtain ⟨c₃, hc₃, c₄, _, γ, hγ, hbound⟩ := h.sum_output_sq_le_add
  refine ⟨γ, hγ, fun x₀ u₁ u₂ T ↦ ?_⟩
  have hT := hbound x₀ x₀ u₁ u₂ T; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add] at hT
  linarith [show 0 ≤ c₃ * ‖sys.stateSeq x₀ u₁ T - sys.stateSeq x₀ u₂ T‖ ^ 2 by positivity]

/-- **Infinite-horizon (`tsum`) incremental $\ell^2$ output gain bound**: if `u₁ - u₂` is
square-summable, then `sys.outputSeq x₀ u₁ - sys.outputSeq x₀ u₂` is square-summable with
`∑' t, ‖y₁ t - y₂ t‖^2 ≤ γ^2 * ∑' t, ‖u₁ t - u₂ t‖^2`. -/
theorem HasIncrementalL2Gain.tsum_output_sq_le {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.HasIncrementalL2Gain) : ∃ γ > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n_x))
      (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)), Summable (fun t ↦ ‖u₁ t - u₂ t‖ ^ 2) →
      Summable (fun t ↦ ‖sys.outputSeq x₀ u₁ t - sys.outputSeq x₀ u₂ t‖ ^ 2) ∧
        ∑' t, ‖sys.outputSeq x₀ u₁ t - sys.outputSeq x₀ u₂ t‖ ^ 2 ≤
          γ ^ 2 * ∑' t, ‖u₁ t - u₂ t‖ ^ 2 := by
  obtain ⟨γ, hγ, hfin⟩ := h.sum_output_sq_le
  refine ⟨γ, hγ, fun x₀ u₁ u₂ hsum ↦ ?_⟩
  have hpartial : ∀ T : ℕ,
      ∑ t ∈ Finset.range T, ‖sys.outputSeq x₀ u₁ t - sys.outputSeq x₀ u₂ t‖ ^ 2 ≤
        γ ^ 2 * ∑' t, ‖u₁ t - u₂ t‖ ^ 2 := fun T ↦
    (hfin x₀ u₁ u₂ T).trans (mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum (Finset.range T) fun _ _ ↦ sq_nonneg _) (sq_nonneg γ))
  have hout_sum : Summable (fun t ↦ ‖sys.outputSeq x₀ u₁ t - sys.outputSeq x₀ u₂ t‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpartial
  exact ⟨hout_sum, hout_sum.tsum_le_of_sum_range_le hpartial⟩

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with | empty => simp | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Incremental input-to-state sensitivity**: from a common initial state `x₀`, the state
deviation at horizon `N` is bounded by `(γ / √c₃) * √(∑_{t < N} ‖u₁ t - u₂ t‖^2)` and hence by
`(γ / √c₃) * ∑_{t < N} ‖u₁ t - u₂ t‖`. -/
theorem HasIncrementalL2Gain.norm_stateSeq_sub_le {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.HasIncrementalL2Gain) :
    ∃ L > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n_x))
      (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n_u)) (N : ℕ),
      ‖sys.stateSeq x₀ u₁ N - sys.stateSeq x₀ u₂ N‖ ≤
          L * √(∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ ^ 2) ∧
        ‖sys.stateSeq x₀ u₁ N - sys.stateSeq x₀ u₂ N‖ ≤
          L * ∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ := by
  obtain ⟨c₃, hc₃, c₄, _, γ, hγ, hbound⟩ := h.sum_output_sq_le_add
  let L : ℝ := γ / √c₃; have hL : 0 < L := div_pos hγ (Real.sqrt_pos.mpr hc₃)
  refine ⟨L, hL, fun x₀ u₁ u₂ N ↦ ?_⟩
  have hN := hbound x₀ x₀ u₁ u₂ N
  have hsum_out : 0 ≤ ∑ t ∈ Finset.range N, ‖sys.outputSeq x₀ u₁ t - sys.outputSeq x₀ u₂ t‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add] at hN
  have hc₃_le : c₃ * ‖sys.stateSeq x₀ u₁ N - sys.stateSeq x₀ u₂ N‖ ^ 2 ≤
      γ ^ 2 * ∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ ^ 2 := by linarith
  have hsum_in : 0 ≤ ∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq1 : ‖sys.stateSeq x₀ u₁ N - sys.stateSeq x₀ u₂ N‖ ^ 2 ≤
      (L * √(∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ ^ 2)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hc₃_le (inv_nonneg.mpr hc₃.le)
    have hl : c₃⁻¹ * (c₃ * ‖sys.stateSeq x₀ u₁ N - sys.stateSeq x₀ u₂ N‖ ^ 2) =
        ‖sys.stateSeq x₀ u₁ N - sys.stateSeq x₀ u₂ N‖ ^ 2 := by field_simp [hc₃.ne']
    have hr : c₃⁻¹ * (γ ^ 2 * ∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ ^ 2) =
        (L * √(∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ ^ 2)) ^ 2 := by
      dsimp [L]; rw [mul_pow, div_pow, Real.sq_sqrt hc₃.le, Real.sq_sqrt hsum_in]
      field_simp [hc₃.ne']
    rwa [hl, hr] at hmul
  have hle1 := le_of_sq_le_sq hsq1 (by positivity)
  have hsqrt_le : √(∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ ^ 2) ≤
      ∑ t ∈ Finset.range N, ‖u₁ t - u₂ t‖ :=
    (Real.sqrt_le_sqrt (sum_sq_le_sq_sum (Finset.range N) fun _ _ ↦ norm_nonneg _)).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  exact ⟨hle1, hle1.trans (mul_le_mul_of_nonneg_left hsqrt_le hL.le)⟩

private lemma sum_range_sub_eq {E : Type*} [AddCommGroup E] (g : ℕ → E) (T : ℕ) :
    (∑ m ∈ Finset.range T, (g m - g (m + 1))) = g 0 - g T := by
  induction T with | zero => simp | succ T ih => rw [Finset.sum_range_succ, ih]; abel

private lemma stateSeq_sub_le_of_expContracting {sys : NonlinearStateSpace n_x n_u n_y}
    {C ρ : ℝ} (hexp : ∀ x₁ x₂ u t, ‖sys.stateSeq x₁ u t - sys.stateSeq x₂ u t‖ ≤
      C * ρ ^ t * ‖x₁ - x₂‖) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u u' : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    ‖sys.stateSeq x₀ u t - sys.stateSeq x₀ u' t‖ ≤
      C * ∑ m ∈ Finset.range t, ρ ^ (t - 1 - m) *
        ‖sys.step (sys.stateSeq x₀ u' m) (u m) - sys.step (sys.stateSeq x₀ u' m) (u' m)‖ := by
  let w : ℕ → ℕ → EuclideanSpace ℝ (Fin n_u) := fun m s ↦ if s < m then u' s else u s
  have hw0 : sys.stateSeq x₀ (w 0) t = sys.stateSeq x₀ u t :=
    sys.stateSeq_congr fun s _ ↦ ite_eq_right (Nat.not_lt_zero s)
  have hwt : sys.stateSeq x₀ (w t) t = sys.stateSeq x₀ u' t :=
    sys.stateSeq_congr fun s hs ↦ ite_eq_left hs
  rw [← hw0, ← hwt, ← sum_range_sub_eq (fun m ↦ sys.stateSeq x₀ (w m) t) t, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hm_lt : m < t := Finset.mem_range.mp hm
  have hm_eq : sys.stateSeq x₀ (w m) m = sys.stateSeq x₀ u' m :=
    sys.stateSeq_congr fun s hs ↦ ite_eq_left hs
  have hm1_eq : sys.stateSeq x₀ (w (m + 1)) m = sys.stateSeq x₀ u' m :=
    sys.stateSeq_congr fun s hs ↦ ite_eq_left (Nat.lt_succ_of_lt hs)
  have htail : (fun k ↦ w m (m + 1 + k)) = (fun k ↦ w (m + 1) (m + 1 + k)) := funext fun k ↦ by
    simp [w, show ¬ (m + 1 + k < m) by omega, show ¬ (m + 1 + k < m + 1) by omega]
  conv_lhs =>
    rw [show t = (m + 1) + (t - 1 - m) by omega, sys.stateSeq_add x₀ (w m) (m + 1) (t - 1 - m),
      sys.stateSeq_add x₀ (w (m + 1)) (m + 1) (t - 1 - m), stateSeq_succ, stateSeq_succ,
      hm_eq, hm1_eq, ← htail]
  simp only [w, lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
  exact (hexp (sys.step (sys.stateSeq x₀ u' m) (u m)) (sys.step (sys.stateSeq x₀ u' m) (u' m))
    (fun k ↦ w m (m + 1 + k)) (t - 1 - m)).trans_eq (by ring)

/-- **Uniform bounded-input state tube around the zero-input fixed point**: when `sys` is both
`IsContracting` and `HasIncrementalL2Gain` with zero-input equilibrium `xStar`, any input bounded
by `‖u t‖ ≤ M` keeps `‖sys.stateSeq x₀ u t - xStar‖` uniformly bounded for all `t : ℕ`. -/
theorem IsContracting.norm_stateSeq_sub_fixedPt_le {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) (hg : sys.HasIncrementalL2Gain)
    {xStar : EuclideanSpace ℝ (Fin n_x)} (hxStar : sys.step xStar 0 = xStar)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R ≥ 0, ∀ (u : ℕ → EuclideanSpace ℝ (Fin n_u)),
      (∀ t, ‖u t‖ ≤ M) → ∀ t, ‖sys.stateSeq x₀ u t - xStar‖ ≤ R := by
  obtain ⟨C, hC, ρ, hρ, hexp⟩ := h.isExpContracting
  obtain ⟨L, hL, hsens⟩ := hg.norm_stateSeq_sub_le
  have h1step : ∀ v : EuclideanSpace ℝ (Fin n_u), ‖sys.step xStar v - xStar‖ ≤ L * ‖v‖ :=
    fun v ↦ by simpa [hxStar] using (hsens xStar (fun _ ↦ v) 0 1).2
  let R : ℝ := C * ‖x₀ - xStar‖ + C * L * M / (1 - ρ)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; refine ⟨R, by positivity, fun u hu t ↦ ?_⟩
  have hx0_part : ‖sys.stateSeq x₀ u t - sys.stateSeq xStar u t‖ ≤ C * ‖x₀ - xStar‖ :=
    (hexp x₀ xStar u t).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC.le (pow_le_one₀ hρ.1.le hρ.2.le)) (norm_nonneg _))
  have hxStar_part : ‖sys.stateSeq xStar u t - xStar‖ ≤ C * L * M / (1 - ρ) := by
    have htele := stateSeq_sub_le_of_expContracting hexp xStar u 0 t
    rw [show sys.stateSeq xStar 0 t = xStar from sys.stateSeq_eq_self_of_step_eq hxStar t] at htele
    have hsum_le : (∑ m ∈ Finset.range t, ρ ^ (t - 1 - m) * ‖sys.step (sys.stateSeq xStar 0 m)
        (u m) - sys.step (sys.stateSeq xStar 0 m) ((0 : ℕ → _) m)‖) ≤
        (L * M) * ∑ k ∈ Finset.range t, ρ ^ k := by
      rw [← Finset.sum_range_reflect (fun k ↦ ρ ^ k) t, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [show sys.stateSeq xStar 0 m = xStar from sys.stateSeq_eq_self_of_step_eq hxStar m]
      simp only [Pi.zero_apply, hxStar]
      exact (mul_le_mul_of_nonneg_left ((h1step (u m)).trans
        (mul_le_mul_of_nonneg_left (hu m) hL.le)) (pow_nonneg hρ.1.le _)).trans_eq (by ring)
    have hgeom : (∑ k ∈ Finset.range t, ρ ^ k) ≤ 1 / (1 - ρ) :=
      ((summable_geometric_of_lt_one hρ.1.le hρ.2).sum_le_tsum (Finset.range t) fun _ _ ↦
        pow_nonneg hρ.1.le _).trans_eq (by rw [tsum_geometric_of_lt_one hρ.1.le hρ.2, one_div])
    calc ‖sys.stateSeq xStar u t - xStar‖ ≤ C * ((L * M) * ∑ k ∈ Finset.range t, ρ ^ k) :=
          htele.trans (mul_le_mul_of_nonneg_left hsum_le hC.le)
      _ ≤ C * ((L * M) * (1 / (1 - ρ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by positivity)) hC.le
      _ = C * L * M / (1 - ρ) := by ring
  linarith [norm_sub_le_norm_sub_add_norm_sub (sys.stateSeq x₀ u t) (sys.stateSeq xStar u t) xStar]

/-- **Exact finite-prefix window shift identity** from the zero-input fixed point `xStar`:
for any `t ≤ K`, `sys.outputSeq xStar u t` equals the `K`-step output of the zero-padded shifted
input `fun s ↦ if s < K - t then 0 else u (s - (K - t))`. -/
theorem IsContracting.outputSeq_fixedPt_eq_shift {sys : NonlinearStateSpace n_x n_u n_y}
    {xStar : EuclideanSpace ℝ (Fin n_x)} (hxStar : sys.step xStar 0 = xStar)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) {t K : ℕ} (htK : t ≤ K) :
    sys.outputSeq xStar u t =
      sys.outputSeq xStar (fun s ↦ if s < K - t then 0 else u (s - (K - t))) K := by
  let v : ℕ → EuclideanSpace ℝ (Fin n_u) := fun s ↦ if s < K - t then 0 else u (s - (K - t))
  have hpref : sys.stateSeq xStar v (K - t) = xStar := (sys.stateSeq_congr fun s hs ↦
    ite_eq_left hs).trans (sys.stateSeq_eq_self_of_step_eq hxStar (K - t))
  have htail : (fun j : ℕ ↦ v ((K - t) + j)) = u :=
    funext fun j ↦ by simp [v, show ¬ ((K - t) + j < K - t) by omega]
  have hstate : sys.stateSeq xStar v K = sys.stateSeq xStar u t := by
    conv_lhs => rw [(Nat.sub_add_cancel htK).symm]
    rw [sys.stateSeq_add xStar v (K - t) t, hpref, htail]
  rw [outputSeq_apply, outputSeq_apply, hstate]
  simp [show ¬ (K < K - t) by omega, Nat.sub_sub_self htK]

/-- **Uniform fading-memory state window approximation**: for any `x₀`, bound `M ≥ 0`, and
tolerance `ε > 0`, there exists a finite window length `K : ℕ` such that for all `t ≥ K` and all
inputs `u` bounded by `M`, `sys.stateSeq x₀ u t` is within `ε` of the `K`-step state generated from
`xStar` by `fun s ↦ if s < K then u (t - K + s) else 0`. -/
theorem IsContracting.fadingMemory_state_window_approx {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) (hg : sys.HasIncrementalL2Gain)
    {xStar : EuclideanSpace ℝ (Fin n_x)} (hxStar : sys.step xStar 0 = xStar)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ t ≥ K, ∀ u : ℕ → EuclideanSpace ℝ (Fin n_u), (∀ s, ‖u s‖ ≤ M) →
      ‖sys.stateSeq x₀ u t -
        sys.stateSeq xStar (fun s ↦ if s < K then u (t - K + s) else 0) K‖ < ε := by
  obtain ⟨C, hC, ρ, hρ, hexp⟩ := h.isExpContracting
  obtain ⟨R, _, htube⟩ := h.norm_stateSeq_sub_fixedPt_le hg hxStar x₀ hM
  have htend : Tendsto (fun K : ℕ ↦ (C * (R + 1)) * ρ ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul (C * (R + 1))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (eventually_lt_nhds hε))
  refine ⟨K, fun t ht u hu ↦ ?_⟩
  let u_win : ℕ → EuclideanSpace ℝ (Fin n_u) := fun s ↦ if s < K then u (t - K + s) else 0
  have hwin_eq : sys.stateSeq xStar u_win K = sys.stateSeq xStar (fun s ↦ u ((t - K) + s)) K :=
    sys.stateSeq_congr fun s hs ↦ by simp [u_win, hs]
  have hdiff : ‖sys.stateSeq x₀ u t - sys.stateSeq xStar u_win K‖ ≤
      C * ρ ^ K * ‖sys.stateSeq x₀ u (t - K) - xStar‖ := by
    conv_lhs => rw [(Nat.sub_add_cancel ht).symm, sys.stateSeq_add x₀ u (t - K) K, hwin_eq]
    exact hexp (sys.stateSeq x₀ u (t - K)) xStar (fun s ↦ u ((t - K) + s)) K
  calc ‖sys.stateSeq x₀ u t - sys.stateSeq xStar u_win K‖ ≤
        C * ρ ^ K * ‖sys.stateSeq x₀ u (t - K) - xStar‖ := hdiff
    _ ≤ C * ρ ^ K * (R + 1) := mul_le_mul_of_nonneg_left (by linarith [htube u hu (t - K)])
        (mul_nonneg hC.le (pow_nonneg hρ.1.le K))
    _ < ε := (hK K le_rfl).trans_eq' (by ring)

/-- **Uniform fading-memory output window approximation**: when `sys` is `IsContracting`,
`HasIncrementalL2Gain`, and `Function.uncurry sys.readout` is continuous, for any `x₀`, `M ≥ 0`, and
`ε > 0`, there exists a window length `K : ℕ` such that for all `t ≥ K` and all inputs `u` bounded
by `M`, `sys.outputSeq x₀ u t` is within `ε` of the `K`-step output from `xStar` driven by the
`K + 1`-sample window `fun s ↦ if s ≤ K then u (t - K + s) else 0`. -/
theorem IsContracting.fadingMemory_window_approx {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) (hg : sys.HasIncrementalL2Gain)
    (hcont : Continuous (Function.uncurry sys.readout))
    {xStar : EuclideanSpace ℝ (Fin n_x)} (hxStar : sys.step xStar 0 = xStar)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ t ≥ K, ∀ u : ℕ → EuclideanSpace ℝ (Fin n_u), (∀ s, ‖u s‖ ≤ M) →
      ‖sys.outputSeq x₀ u t -
        sys.outputSeq xStar (fun s ↦ if s ≤ K then u (t - K + s) else 0) K‖ < ε := by
  obtain ⟨R₁, _, htube₁⟩ := h.norm_stateSeq_sub_fixedPt_le hg hxStar x₀ hM
  obtain ⟨R₂, _, htube₂⟩ := h.norm_stateSeq_sub_fixedPt_le hg hxStar xStar hM
  let R : ℝ := max R₁ R₂; let S : Set (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u)) :=
    Metric.closedBall xStar R ×ˢ Metric.closedBall 0 M
  have hunif : UniformContinuousOn (Function.uncurry sys.readout) S := ((isCompact_closedBall xStar
    R).prod (isCompact_closedBall 0 M)).uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  obtain ⟨K, hK⟩ := h.fadingMemory_state_window_approx hg hxStar x₀ hM hδ
  refine ⟨K, fun t ht u hu ↦ ?_⟩
  let u_win : ℕ → EuclideanSpace ℝ (Fin n_u) := fun s ↦ if s ≤ K then u (t - K + s) else 0
  have hu_win_bd : ∀ s, ‖u_win s‖ ≤ M := fun s ↦ by
    dsimp [u_win]; split_ifs; exacts [hu _, by simpa using hM]
  have hstate_win_eq : sys.stateSeq xStar u_win K =
      sys.stateSeq xStar (fun s ↦ if s < K then u (t - K + s) else 0) K :=
    sys.stateSeq_congr fun s hs ↦ by dsimp [u_win]; rw [ite_eq_left hs.le, ite_eq_left hs]
  have hp₁ : (sys.stateSeq x₀ u t, u t) ∈ S := ⟨Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (htube₁ u hu t).trans (le_max_left _ _)),
    Metric.mem_closedBall.mpr (by simpa using hu t)⟩
  have hp₂ : (sys.stateSeq xStar u_win K, u t) ∈ S := ⟨Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (htube₂ u_win hu_win_bd K).trans (le_max_right _ _)),
    Metric.mem_closedBall.mpr (by simpa using hu t)⟩
  have hdist_lt : dist (sys.stateSeq x₀ u t, u t) (sys.stateSeq xStar u_win K, u t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, hstate_win_eq]
    exact hK t ht u hu
  have huK' : (if K ≤ K then u (t - K + K) else 0) = u t := by simp [Nat.sub_add_cancel ht]
  have hres := hδ_unif _ hp₁ _ hp₂ hdist_lt; rw [dist_eq_norm] at hres
  change ‖sys.readout (sys.stateSeq x₀ u t) (u t) -
    sys.readout (sys.stateSeq xStar u_win K) (u t)‖ < ε at hres
  rw [outputSeq_apply, outputSeq_apply, huK']; exact hres

/-- **Strict `< K` window fading-memory variant** when `sys.readout` is independent of the
instantaneous input `u`. -/
theorem IsContracting.fadingMemory_window_approx_of_readout_indep
    {sys : NonlinearStateSpace n_x n_u n_y}
    (h : sys.IsContracting) (hg : sys.HasIncrementalL2Gain)
    (hcont : Continuous (Function.uncurry sys.readout))
    (hindep : ∀ x u₁ u₂, sys.readout x u₁ = sys.readout x u₂)
    {xStar : EuclideanSpace ℝ (Fin n_x)} (hxStar : sys.step xStar 0 = xStar)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ t ≥ K, ∀ u : ℕ → EuclideanSpace ℝ (Fin n_u), (∀ s, ‖u s‖ ≤ M) →
      ‖sys.outputSeq x₀ u t -
        sys.outputSeq xStar (fun s ↦ if s < K then u (t - K + s) else 0) K‖ < ε := by
  obtain ⟨K, hK⟩ := h.fadingMemory_window_approx hg hcont hxStar x₀ hM hε
  refine ⟨K, fun t ht u hu ↦ ?_⟩
  have hseq_eq := sys.stateSeq_congr (x₀ := xStar) (k := K)
    (u₁ := fun s ↦ if s < K then u (t - K + s) else 0)
    (u₂ := fun s ↦ if s ≤ K then u (t - K + s) else 0) fun s hs ↦ by simp [hs, hs.le]
  have hout_eq : sys.outputSeq xStar (fun s ↦ if s < K then u (t - K + s) else 0) K =
      sys.outputSeq xStar (fun s ↦ if s ≤ K then u (t - K + s) else 0) K := by
    rw [outputSeq_apply, outputSeq_apply, hseq_eq]; exact hindep _ _ _
  rw [hout_eq]; exact hK t ht u hu

end NonlinearStateSpace

end IncrementalL2Gain

/-! ### 4. Schur-stable LTI realizations and gain certificates -/

section LTIRealization

/-- Realize a discrete-time LTI system $(A, B, C, D)$ as a `NonlinearStateSpace` on
`EuclideanSpace ℝ (Fin n_x)`, `EuclideanSpace ℝ (Fin n_u)`, `EuclideanSpace ℝ (Fin n_y)` via
$x_{t+1} = A x_t + B u_t$ and $y_t = C x_t + D u_t$. -/
def ltiStateSpace {n_x n_u n_y : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) : NonlinearStateSpace n_x n_u n_y where
  step x u := WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp)
  readout x u := WithLp.toLp 2 (C *ᵥ x.ofLp + D *ᵥ u.ofLp)

/-- One-step transition formula for `ltiStateSpace`. -/
@[simp, grind =] lemma ltiStateSpace_step {n_x n_u n_y : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) :
    (ltiStateSpace A B C D).step x u = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) := rfl

/-- Instantaneous readout formula for `ltiStateSpace`. -/
@[simp, grind =] lemma ltiStateSpace_readout {n_x n_u n_y : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) :
    (ltiStateSpace A B C D).readout x u = WithLp.toLp 2 (C *ᵥ x.ofLp + D *ᵥ u.ofLp) := rfl

namespace ltiStateSpace

private noncomputable def frobBound {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  √(∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2)

private lemma frobBound_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ frobBound M := Real.sqrt_nonneg _

private lemma norm_toLp_mulVec_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ frobBound M * ‖WithLp.toLp 2 v‖ := by
  have hrow : ∀ i : Fin p,
      ((M *ᵥ v) i) ^ 2 ≤ (∑ j : Fin q, (M i j) ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := fun i ↦ by
    let row : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (M i)
    let vec : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 v
    have hinner : (M *ᵥ v) i = ⟪vec, row⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [row, vec, Matrix.mulVec, dotProduct]
    have hcs : |(M *ᵥ v) i| ≤ ‖row‖ * ‖vec‖ :=
      hinner ▸ (mul_comm ‖row‖ ‖vec‖ ▸ abs_real_inner_le_norm vec row)
    have hrow_sq : ‖row‖ ^ 2 = ∑ j : Fin q, (M i j) ^ 2 := by
      simpa [row, sq] using EuclideanSpace.real_norm_sq_eq row
    calc ((M *ᵥ v) i) ^ 2 = |(M *ᵥ v) i| ^ 2 := (sq_abs _).symm
      _ ≤ (‖row‖ * ‖vec‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = (∑ j : Fin q, (M i j) ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by rw [← hrow_sq]; ring
  have hnorm_lhs : ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = ∑ i : Fin p, ((M *ᵥ v) i) ^ 2 := by
    simpa [sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (M *ᵥ v))
  have hfb_sq : frobBound M ^ 2 = ∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_sq : ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 ≤ (frobBound M * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [hnorm_lhs]; exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
      (by rw [← Finset.sum_mul, ← hfb_sq]; ring)
  exact le_of_sq_le_sq hsum_sq (mul_nonneg (frobBound_nonneg M) (norm_nonneg _))

/-- **Duhamel convolution formula** for the zero-initial-state trajectory of `ltiStateSpace`:
`((ltiStateSpace A B C D).stateSeq 0 u t).ofLp =
∑ k ∈ Finset.range t, (A ^ (t - 1 - k)) *ᵥ (B *ᵥ (u k).ofLp)`. -/
theorem stateSeq_zero_init {n_x n_u n_y : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    ((ltiStateSpace A B C D).stateSeq 0 u t).ofLp =
      ∑ k ∈ Finset.range t, (A ^ (t - 1 - k)) *ᵥ (B *ᵥ (u k).ofLp) := by
  induction t with | zero => simp | succ t ih =>
    rw [NonlinearStateSpace.stateSeq_succ, ltiStateSpace_step, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    rw [Matrix.mulVec_sum]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [Matrix.mulVec_mulVec, ← pow_succ', ← show t - k = (t - 1 - k) + 1 by omega]

/-- **Schur stability implies incremental Lyapunov contraction** for `ltiStateSpace A B C D`,
constructed directly from a positive-definite Stein pair `P - Aᵀ * P * A = Q`. -/
theorem isContracting_of_isSchurStable {n_x n_u n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) : (ltiStateSpace A B C D).IsContracting := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hA
  obtain ⟨c₁, c₂_raw, hc₁, _, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  obtain ⟨μ, _, hμ, _, hQ_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  let c₂ : ℝ := max c₁ c₂_raw; have hc₁₂ : c₁ ≤ c₂ := le_max_left _ _
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let α : ℝ := max (1 - μ / c₂) 0; let V : EuclideanSpace ℝ (Fin n_x) →
      EuclideanSpace ℝ (Fin n_x) → ℝ := fun x₁ x₂ ↦ P.toQuadraticForm' (x₁ - x₂).ofLp
  refine ⟨c₁, c₂, α, V, hc₁, hc₁₂, le_max_right _ _,
    max_lt (by linarith [div_pos hμ hc₂]) zero_lt_one, fun x₁ x₂ ↦ ?_, fun x₁ x₂ u ↦ ?_⟩
  · obtain ⟨hl, hr⟩ := hP_bds () (x₁ - x₂)
    exact ⟨hl, hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  · have hstep_sub : (ltiStateSpace A B C D).step x₁ u - (ltiStateSpace A B C D).step x₂ u =
        WithLp.toLp 2 (A *ᵥ (x₁ - x₂).ofLp) := by ext i; simp [Matrix.mulVec_sub]
    have hdiff := Matrix.dotProduct_steinLinearMap_mulVec A P (x₁ - x₂).ofLp; rw [hPQ] at hdiff
    have hV_step : V ((ltiStateSpace A B C D).step x₁ u) ((ltiStateSpace A B C D).step x₂ u) =
        V x₁ x₂ - Q.toQuadraticForm' (x₁ - x₂).ofLp := by
      change P.toQuadraticForm' ((ltiStateSpace A B C D).step x₁ u -
        (ltiStateSpace A B C D).step x₂ u).ofLp =
        P.toQuadraticForm' (x₁ - x₂).ofLp - Q.toQuadraticForm' (x₁ - x₂).ofLp
      rw [hstep_sub, WithLp.ofLp_toLp, Matrix.toQuadraticForm'_apply,
        Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]; linarith
    have hQ_low := (hQ_bds () (x₁ - x₂)).1
    have hP_low : 0 ≤ V x₁ x₂ := (mul_nonneg hc₁.le (sq_nonneg _)).trans (hP_bds () (x₁ - x₂)).1
    have hP_high : V x₁ x₂ ≤ c₂ * ‖x₁ - x₂‖ ^ 2 :=
      (hP_bds () (x₁ - x₂)).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hdiv_le : (μ / c₂) * V x₁ x₂ ≤ μ * ‖x₁ - x₂‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hP_high (div_nonneg hμ.le hc₂.le)
      rw [← mul_assoc, div_mul_cancel₀ _ hc₂.ne'] at hmul; exact hmul
    have h1m : (1 - μ / c₂) * V x₁ x₂ ≤ α * V x₁ x₂ :=
      mul_le_mul_of_nonneg_right (le_max_left (1 - μ / c₂) 0) hP_low
    linarith

/-- **Schur stability implies incremental $\ell^2$ gain** for `ltiStateSpace A B C D`, obtained by
rescaling a Stein Lyapunov matrix `P` (`P - Aᵀ * P * A = Q`) and absorbing the input cross-terms
via Cauchy–Schwarz and Young's inequality. -/
theorem hasIncrementalL2Gain_of_isSchurStable {n_x n_u n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) : (ltiStateSpace A B C D).HasIncrementalL2Gain := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hA
  obtain ⟨c₁, c₂_raw, hc₁, _, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  obtain ⟨μ, _, hμ, _, hQ_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  let c₂ : ℝ := max c₁ c₂_raw; have hc₁₂ : c₁ ≤ c₂ := le_max_left _ _
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let kAB : ℝ := frobBound A * frobBound P * frobBound B
  have hkAB : 0 ≤ kAB :=
    mul_nonneg (mul_nonneg (frobBound_nonneg A) (frobBound_nonneg P)) (frobBound_nonneg B)
  let cU : ℝ := 2 * kAB ^ 2 / μ + c₂ * frobBound B ^ 2; have hcU : 0 ≤ cU := by positivity
  let lam : ℝ := (4 * frobBound C ^ 2 + 2) / μ; have hlam : 0 < lam := by positivity
  let γ : ℝ := √(lam * cU + 2 * frobBound D ^ 2 + 1)
  let V : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ :=
    fun x₁ x₂ ↦ lam * P.toQuadraticForm' (x₁ - x₂).ofLp
  refine ⟨lam * c₁, lam * c₂, γ, V, mul_pos hlam hc₁,
    mul_le_mul_of_nonneg_left hc₁₂ hlam.le, Real.sqrt_pos.mpr (by positivity),
    fun x₁ x₂ ↦ ?_, fun x₁ x₂ u₁ u₂ ↦ ?_⟩
  · obtain ⟨hl, hr⟩ := hP_bds () (x₁ - x₂)
    have hr' : P.toQuadraticForm' (x₁ - x₂).ofLp ≤ c₂ * ‖x₁ - x₂‖ ^ 2 :=
      hr.trans (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂_raw) (sq_nonneg _))
    change lam * c₁ * ‖x₁ - x₂‖ ^ 2 ≤ lam * P.toQuadraticForm' (x₁ - x₂).ofLp ∧
      lam * P.toQuadraticForm' (x₁ - x₂).ofLp ≤ lam * c₂ * ‖x₁ - x₂‖ ^ 2
    exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hlam.le,
      by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr' hlam.le⟩
  · let dx : EuclideanSpace ℝ (Fin n_x) := x₁ - x₂; let du : EuclideanSpace ℝ (Fin n_u) := u₁ - u₂
    have hstep_dx : (ltiStateSpace A B C D).step x₁ u₁ - (ltiStateSpace A B C D).step x₂ u₂ =
        WithLp.toLp 2 (A *ᵥ dx.ofLp + B *ᵥ du.ofLp) := by
      ext i; simp [dx, du, Matrix.mulVec_sub]; ring
    have hread_dy : (ltiStateSpace A B C D).readout x₁ u₁ -
        (ltiStateSpace A B C D).readout x₂ u₂ = WithLp.toLp 2 (C *ᵥ dx.ofLp + D *ᵥ du.ofLp) := by
      ext i; simp [dx, du, Matrix.mulVec_sub]; ring
    have hcross_bound : ∀ v w : Fin n_x → ℝ,
        v ⬝ᵥ (P *ᵥ w) ≤ frobBound P * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖ := fun v w ↦ by
      have hinner : v ⬝ᵥ (P *ᵥ w) = ⟪WithLp.toLp 2 (P *ᵥ w), WithLp.toLp 2 v⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
      calc v ⬝ᵥ (P *ᵥ w) ≤ |v ⬝ᵥ (P *ᵥ w)| := le_abs_self _
        _ ≤ ‖WithLp.toLp 2 (P *ᵥ w)‖ * ‖WithLp.toLp 2 v‖ := hinner ▸ abs_real_inner_le_norm _ _
        _ ≤ frobBound P * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖ := by
            nlinarith [norm_toLp_mulVec_le P w, norm_nonneg (WithLp.toLp 2 v)]
    have hA_le := norm_toLp_mulVec_le A dx.ofLp; have hB_le := norm_toLp_mulVec_le B du.ofLp
    have hP0 : 0 ≤ frobBound P := frobBound_nonneg P
    have hcross1 : (A *ᵥ dx.ofLp) ⬝ᵥ (P *ᵥ (B *ᵥ du.ofLp)) ≤ kAB * ‖dx‖ * ‖du‖ := by
      have h1 : frobBound P * ‖WithLp.toLp 2 (A *ᵥ dx.ofLp)‖ * ‖WithLp.toLp 2 (B *ᵥ du.ofLp)‖ ≤
          frobBound P * (frobBound A * ‖dx‖) * (frobBound B * ‖du‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA_le hP0) hB_le (norm_nonneg _)
          (mul_nonneg hP0 (mul_nonneg (frobBound_nonneg A) (norm_nonneg _)))
      exact (hcross_bound _ _).trans (h1.trans_eq (by dsimp [kAB]; ring))
    have hcross2 : (B *ᵥ du.ofLp) ⬝ᵥ (P *ᵥ (A *ᵥ dx.ofLp)) ≤ kAB * ‖dx‖ * ‖du‖ := by
      have h1 : frobBound P * ‖WithLp.toLp 2 (B *ᵥ du.ofLp)‖ * ‖WithLp.toLp 2 (A *ᵥ dx.ofLp)‖ ≤
          frobBound P * (frobBound B * ‖du‖) * (frobBound A * ‖dx‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB_le hP0) hA_le (norm_nonneg _)
          (mul_nonneg hP0 (mul_nonneg (frobBound_nonneg B) (norm_nonneg _)))
      exact (hcross_bound _ _).trans (h1.trans_eq (by dsimp [kAB]; ring))
    have hyoung : 2 * kAB * ‖dx‖ * ‖du‖ ≤ (μ / 2) * ‖dx‖ ^ 2 + (2 * kAB ^ 2 / μ) * ‖du‖ ^ 2 := by
      have hsq : 0 ≤ (√(μ / 2) * ‖dx‖ - (√2 * kAB / √μ) * ‖du‖) ^ 2 := sq_nonneg _
      have h1 : (√(μ / 2) * ‖dx‖) ^ 2 = (μ / 2) * ‖dx‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h2 : ((√2 * kAB / √μ) * ‖du‖) ^ 2 = (2 * kAB ^ 2 / μ) * ‖du‖ ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hμ.le]
      have h3 : 2 * (√(μ / 2) * ‖dx‖) * ((√2 * kAB / √μ) * ‖du‖) = 2 * kAB * ‖dx‖ * ‖du‖ := by
        rw [Real.sqrt_div hμ.le 2]
        field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, Real.sqrt_ne_zero'.mpr hμ]
      nlinarith
    have hBu_quad :
        (B *ᵥ du.ofLp) ⬝ᵥ (P *ᵥ (B *ᵥ du.ofLp)) ≤ (c₂ * frobBound B ^ 2) * ‖du‖ ^ 2 := by
      let Bu : EuclideanSpace ℝ (Fin n_x) := WithLp.toLp 2 (B *ᵥ du.ofLp)
      have h1 : P.toQuadraticForm' Bu.ofLp ≤ c₂ * ‖Bu‖ ^ 2 :=
        (hP_bds () Bu).2.trans (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂_raw) (sq_nonneg _))
      have h2 : ‖Bu‖ ^ 2 ≤ (frobBound B * ‖du‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [Bu] using hB_le) 2
      rw [Matrix.toQuadraticForm'_apply P Bu.ofLp] at h1; nlinarith [hc₂.le]
    have hstein := Matrix.dotProduct_steinLinearMap_mulVec A P dx.ofLp; rw [hPQ] at hstein
    have hQ_low : μ * ‖dx‖ ^ 2 ≤ dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) := by
      simpa [Matrix.toQuadraticForm'_apply] using (hQ_bds () dx).1
    have hexp_P : P.toQuadraticForm' ((ltiStateSpace A B C D).step x₁ u₁ -
          (ltiStateSpace A B C D).step x₂ u₂).ofLp = (A *ᵥ dx.ofLp) ⬝ᵥ (P *ᵥ (A *ᵥ dx.ofLp)) +
          (A *ᵥ dx.ofLp) ⬝ᵥ (P *ᵥ (B *ᵥ du.ofLp)) + (B *ᵥ du.ofLp) ⬝ᵥ (P *ᵥ (A *ᵥ dx.ofLp)) +
          (B *ᵥ du.ofLp) ⬝ᵥ (P *ᵥ (B *ᵥ du.ofLp)) := by
      rw [hstep_dx, WithLp.ofLp_toLp, Matrix.toQuadraticForm'_apply, Matrix.mulVec_add,
        add_dotProduct, dotProduct_add, dotProduct_add]; ring
    have hP_diff : P.toQuadraticForm' ((ltiStateSpace A B C D).step x₁ u₁ -
          (ltiStateSpace A B C D).step x₂ u₂).ofLp - P.toQuadraticForm' dx.ofLp ≤
        -(μ / 2) * ‖dx‖ ^ 2 + cU * ‖du‖ ^ 2 := by
      rw [hexp_P, Matrix.toQuadraticForm'_apply P dx.ofLp]; dsimp [cU]; linarith
    have hV_diff : V ((ltiStateSpace A B C D).step x₁ u₁) ((ltiStateSpace A B C D).step x₂ u₂) -
        V x₁ x₂ ≤ -(2 * frobBound C ^ 2 + 1) * ‖dx‖ ^ 2 + (lam * cU) * ‖du‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hP_diff hlam.le
      have hlam_mu : lam * (-(μ / 2)) = -(2 * frobBound C ^ 2 + 1) := by
        dsimp [lam]; field_simp [hμ.ne']; ring
      have hid : lam * (-(μ / 2) * ‖dx‖ ^ 2 + cU * ‖du‖ ^ 2) =
          -(2 * frobBound C ^ 2 + 1) * ‖dx‖ ^ 2 + (lam * cU) * ‖du‖ ^ 2 := by
        rw [mul_add, ← mul_assoc, hlam_mu]; ring
      change lam * P.toQuadraticForm' ((ltiStateSpace A B C D).step x₁ u₁ -
        (ltiStateSpace A B C D).step x₂ u₂).ofLp - lam * P.toQuadraticForm' dx.ofLp ≤ _; linarith
    have hdy_sq : ‖(ltiStateSpace A B C D).readout x₁ u₁ -
        (ltiStateSpace A B C D).readout x₂ u₂‖ ^ 2 ≤
        2 * frobBound C ^ 2 * ‖dx‖ ^ 2 + 2 * frobBound D ^ 2 * ‖du‖ ^ 2 := by
      let y₁ : EuclideanSpace ℝ (Fin n_y) := WithLp.toLp 2 (C *ᵥ dx.ofLp)
      let y₂ : EuclideanSpace ℝ (Fin n_y) := WithLp.toLp 2 (D *ᵥ du.ofLp)
      have hdy_eq : (ltiStateSpace A B C D).readout x₁ u₁ - (ltiStateSpace A B C D).readout x₂ u₂ =
          y₁ + y₂ := by rw [hread_dy]; ext i; simp [y₁, y₂]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y₁ y₂) 2
      have hy₁ : ‖y₁‖ ^ 2 ≤ (frobBound C * ‖dx‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [y₁] using norm_toLp_mulVec_le C dx.ofLp) 2
      have hy₂ : ‖y₂‖ ^ 2 ≤ (frobBound D * ‖du‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [y₂] using norm_toLp_mulVec_le D du.ofLp) 2
      rw [hdy_eq]; nlinarith [sq_nonneg (‖y₁‖ - ‖y₂‖)]
    have hγ_sq : γ ^ 2 = lam * cU + 2 * frobBound D ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hdx0 : 0 ≤ ‖dx‖ ^ 2 := sq_nonneg _; have hdu0 : 0 ≤ ‖du‖ ^ 2 := sq_nonneg _
    have hγ_eq : γ ^ 2 * ‖du‖ ^ 2 = (lam * cU) * ‖du‖ ^ 2 +
        2 * frobBound D ^ 2 * ‖du‖ ^ 2 + ‖du‖ ^ 2 := by rw [hγ_sq]; ring
    linarith

/-- **Uniform $\ell^\infty$ input-to-output gain** for a Schur-stable LTI realization
`ltiStateSpace A B C D`: there exists `G > 0` such that whenever `∀ t, ‖u t‖ ≤ M`, the zero-state
output satisfies `‖(ltiStateSpace A B C D).outputSeq 0 u t‖ ≤ G * M` for all `t : ℕ`. -/
theorem linfty_gain_of_isSchurStable {n_x n_u n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) :
    ∃ G > 0, ∀ (M : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin n_u)),
      (∀ t, ‖u t‖ ≤ M) → ∀ t, ‖(ltiStateSpace A B C D).outputSeq 0 u t‖ ≤ G * M := by
  obtain ⟨K, hK, ρ, hρ, hpow⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  let G : ℝ := frobBound C * K * frobBound B / (1 - ρ) + frobBound D + 1
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have hfB := frobBound_nonneg B
  have hfC := frobBound_nonneg C; have hfD := frobBound_nonneg D
  refine ⟨G, by positivity, fun M u hu t ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (hu 0)
  have hx_bound : ‖(ltiStateSpace A B C D).stateSeq 0 u t‖ ≤ (K * frobBound B / (1 - ρ)) * M := by
    have htoLp : (ltiStateSpace A B C D).stateSeq 0 u t = ∑ k ∈ Finset.range t,
        (WithLp.toLp 2 ((A ^ (t - 1 - k)) *ᵥ (B *ᵥ (u k).ofLp)) : EuclideanSpace ℝ (Fin n_x)) := by
      ext i; simp [congr_fun (stateSeq_zero_init A B C D u t) i]
    have hsum_le :
        (∑ k ∈ Finset.range t, ‖WithLp.toLp 2 ((A ^ (t - 1 - k)) *ᵥ (B *ᵥ (u k).ofLp))‖) ≤
        (K * frobBound B * M) * ∑ j ∈ Finset.range t, ρ ^ j := by
      rw [← Finset.sum_range_reflect (fun j ↦ ρ ^ j) t, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hKρ : 0 ≤ K * ρ ^ (t - 1 - k) := mul_nonneg hK.le (pow_nonneg hρ.1.le _)
      calc ‖WithLp.toLp 2 ((A ^ (t - 1 - k)) *ᵥ (B *ᵥ (u k).ofLp))‖
          ≤ K * ρ ^ (t - 1 - k) * ‖WithLp.toLp 2 (B *ᵥ (u k).ofLp)‖ := hpow _ _
        _ ≤ K * ρ ^ (t - 1 - k) * (frobBound B * ‖u k‖) :=
            mul_le_mul_of_nonneg_left (by simpa using norm_toLp_mulVec_le B (u k).ofLp) hKρ
        _ ≤ K * ρ ^ (t - 1 - k) * (frobBound B * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu k) hfB) hKρ
        _ = (K * frobBound B * M) * ρ ^ (t - 1 - k) := by ring
    have hgeom : (∑ j ∈ Finset.range t, ρ ^ j) ≤ 1 / (1 - ρ) :=
      ((summable_geometric_of_lt_one hρ.1.le hρ.2).sum_le_tsum (Finset.range t) fun _ _ ↦
        pow_nonneg hρ.1.le _).trans_eq (by rw [tsum_geometric_of_lt_one hρ.1.le hρ.2, one_div])
    rw [htoLp]; exact (norm_sum_le _ _).trans (hsum_le.trans
      ((mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg hK.le hfB) hM)).trans_eq (by ring)))
  let yC : EuclideanSpace ℝ (Fin n_y) :=
    WithLp.toLp 2 (C *ᵥ ((ltiStateSpace A B C D).stateSeq 0 u t).ofLp)
  let yD : EuclideanSpace ℝ (Fin n_y) := WithLp.toLp 2 (D *ᵥ (u t).ofLp)
  have hout_eq : (ltiStateSpace A B C D).outputSeq 0 u t = yC + yD := by ext i; simp [yC, yD]
  rw [hout_eq]
  have hyC : ‖yC‖ ≤ frobBound C * ((K * frobBound B / (1 - ρ)) * M) :=
    (by simpa [yC] using norm_toLp_mulVec_le C ((ltiStateSpace A B C D).stateSeq 0 u t).ofLp :
      ‖yC‖ ≤ _).trans (mul_le_mul_of_nonneg_left hx_bound hfC)
  have hyD : ‖yD‖ ≤ frobBound D * M :=
    (by simpa [yD] using norm_toLp_mulVec_le D (u t).ofLp : ‖yD‖ ≤ _).trans
      (mul_le_mul_of_nonneg_left (hu t) hfD)
  have hG_eq : G * M = frobBound C * ((K * frobBound B / (1 - ρ)) * M) + frobBound D * M + M := by
    dsimp [G]; ring
  calc ‖yC + yD‖ ≤ ‖yC‖ + ‖yD‖ := norm_add_le yC yD
    _ ≤ frobBound C * ((K * frobBound B / (1 - ρ)) * M) + frobBound D * M := add_le_add hyC hyD
    _ ≤ G * M := by linarith

end ltiStateSpace

end LTIRealization

/-! ### 5. Series and parallel-additive interconnections and scalar witnesses -/

section Interconnections

namespace NonlinearStateSpace

section ProductStateHelpers
/-- First block projection from `EuclideanSpace ℝ (Fin (n₁ + n₂))` to
`EuclideanSpace ℝ (Fin n₁)`. -/
def fstState {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 (fun i ↦ x (Fin.castAdd n₂ i))

/-- Second block projection from `EuclideanSpace ℝ (Fin (n₁ + n₂))` to
`EuclideanSpace ℝ (Fin n₂)`. -/
def sndState {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : EuclideanSpace ℝ (Fin n₂) :=
  WithLp.toLp 2 (fun j ↦ x (Fin.natAdd n₁ j))

/-- Block concatenation from `EuclideanSpace ℝ (Fin n₁)` and `EuclideanSpace ℝ (Fin n₂)` to
`EuclideanSpace ℝ (Fin (n₁ + n₂))`. -/
def joinState {n₁ n₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) := WithLp.toLp 2 (Fin.append x₁.ofLp x₂.ofLp)

@[simp] private lemma fstState_joinState {n₁ n₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin n₁))
    (x₂ : EuclideanSpace ℝ (Fin n₂)) : fstState (joinState x₁ x₂) = x₁ := by
  ext i; simp [fstState, joinState, Fin.append_left]

@[simp] private lemma sndState_joinState {n₁ n₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin n₁))
    (x₂ : EuclideanSpace ℝ (Fin n₂)) : sndState (joinState x₁ x₂) = x₂ := by
  ext j; simp [sndState, joinState, Fin.append_right]

@[simp] private lemma joinState_fstState_sndState {n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : joinState (fstState x) (sndState x) = x := by
  ext k; cases k using Fin.addCases with
  | left i => simp [fstState, joinState, Fin.append_left]
  | right j => simp [sndState, joinState, Fin.append_right]

private lemma fstState_sub {n₁ n₂ : ℕ} (x y : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    fstState (x - y) = fstState x - fstState y := by ext i; rfl

private lemma sndState_sub {n₁ n₂ : ℕ} (x y : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    sndState (x - y) = sndState x - sndState y := by ext j; rfl

private lemma norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq {n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : ‖x‖ ^ 2 = ‖fstState x‖ ^ 2 + ‖sndState x‖ ^ 2 := by
  have hx : ‖x‖ ^ 2 = ∑ k : Fin (n₁ + n₂), (x k) ^ 2 := by
    simpa [sq] using EuclideanSpace.real_norm_sq_eq x
  have h1 : ‖fstState x‖ ^ 2 = ∑ i : Fin n₁, (x (Fin.castAdd n₂ i)) ^ 2 := by
    simpa [fstState, sq] using EuclideanSpace.real_norm_sq_eq (fstState x)
  have h2 : ‖sndState x‖ ^ 2 = ∑ j : Fin n₂, (x (Fin.natAdd n₁ j)) ^ 2 := by
    simpa [sndState, sq] using EuclideanSpace.real_norm_sq_eq (sndState x)
  rw [hx, h1, h2, Fin.sum_univ_add]

private lemma norm_fstState_le {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    ‖fstState x‖ ≤ ‖x‖ := le_of_sq_le_sq (by
  rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq]; linarith [sq_nonneg ‖sndState x‖])
  (norm_nonneg x)

private lemma norm_sndState_le {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    ‖sndState x‖ ≤ ‖x‖ := le_of_sq_le_sq (by
  rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq]; linarith [sq_nonneg ‖fstState x‖])
  (norm_nonneg x)
end ProductStateHelpers

/-- **Series (cascade) interconnection** `sys₂.series sys₁` feeding the output
`y₁ = sys₁.readout x₁ u` of `sys₁` directly into the input of `sys₂` on product state space
`EuclideanSpace ℝ (Fin (n_x1 + n_x2))`. -/
def series {n_x1 n_x2 n_u n_y1 n_y2 : ℕ} (sys₂ : NonlinearStateSpace n_x2 n_y1 n_y2)
    (sys₁ : NonlinearStateSpace n_x1 n_u n_y1) : NonlinearStateSpace (n_x1 + n_x2) n_u n_y2 where
  step x u :=
    joinState (sys₁.step (fstState x) u) (sys₂.step (sndState x) (sys₁.readout (fstState x) u))
  readout x u := sys₂.readout (sndState x) (sys₁.readout (fstState x) u)

/-- State trajectory decomposition of `sys₂.series sys₁`: the first block tracks `sys₁.stateSeq`
and the second block tracks `sys₂.stateSeq` driven by `sys₁.outputSeq`. -/
theorem series_stateSeq {n_x1 n_x2 n_u n_y1 n_y2 : ℕ}
    (sys₂ : NonlinearStateSpace n_x2 n_y1 n_y2) (sys₁ : NonlinearStateSpace n_x1 n_u n_y1)
    (x₁₀ : EuclideanSpace ℝ (Fin n_x1)) (x₂₀ : EuclideanSpace ℝ (Fin n_x2))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    (sys₂.series sys₁).stateSeq (joinState x₁₀ x₂₀) u t =
      joinState (sys₁.stateSeq x₁₀ u t) (sys₂.stateSeq x₂₀ (sys₁.outputSeq x₁₀ u) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stateSeq_succ, ih]; dsimp [series]; rw [fstState_joinState, sndState_joinState]

/-- **Output composition identity** for series interconnection:
`(sys₂.series sys₁).outputSeq (joinState x₁₀ x₂₀) u t =
sys₂.outputSeq x₂₀ (sys₁.outputSeq x₁₀ u) t`. -/
theorem series_outputSeq {n_x1 n_x2 n_u n_y1 n_y2 : ℕ}
    (sys₂ : NonlinearStateSpace n_x2 n_y1 n_y2) (sys₁ : NonlinearStateSpace n_x1 n_u n_y1)
    (x₁₀ : EuclideanSpace ℝ (Fin n_x1)) (x₂₀ : EuclideanSpace ℝ (Fin n_x2))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    (sys₂.series sys₁).outputSeq (joinState x₁₀ x₂₀) u t =
      sys₂.outputSeq x₂₀ (sys₁.outputSeq x₁₀ u) t := by
  rw [outputSeq_apply, series_stateSeq]; dsimp [series]; rw [fstState_joinState, sndState_joinState]

/-- **Preservation of incremental $\ell^2$ gain under series interconnection**: if `sys₁` has
incremental $\ell^2$ gain `γ₁` and `sys₂` has incremental $\ell^2$ gain `γ₂`, then
`sys₂.series sys₁` has incremental $\ell^2$ gain `γ₂ * γ₁` via storage `γ₂^2 * V₁ + V₂`. -/
theorem HasIncrementalL2Gain.series {n_x1 n_x2 n_u n_y1 n_y2 : ℕ}
    {sys₂ : NonlinearStateSpace n_x2 n_y1 n_y2} {sys₁ : NonlinearStateSpace n_x1 n_u n_y1}
    (h₂ : sys₂.HasIncrementalL2Gain) (h₁ : sys₁.HasIncrementalL2Gain) :
    (sys₂.series sys₁).HasIncrementalL2Gain := by
  obtain ⟨c₃₁, c₄₁, γ₁, V₁, hc₃₁, hc₁₂₁, hγ₁, hquad₁, hdiss₁⟩ := h₁
  obtain ⟨c₃₂, c₄₂, γ₂, V₂, hc₃₂, hc₁₂₂, hγ₂, hquad₂, hdiss₂⟩ := h₂
  let c₃ : ℝ := min (γ₂ ^ 2 * c₃₁) c₃₂; let c₄ : ℝ := max (γ₂ ^ 2 * c₄₁) c₄₂
  let V : EuclideanSpace ℝ (Fin (n_x1 + n_x2)) → EuclideanSpace ℝ (Fin (n_x1 + n_x2)) → ℝ :=
    fun x x' ↦ γ₂ ^ 2 * V₁ (fstState x) (fstState x') + V₂ (sndState x) (sndState x')
  refine ⟨c₃, c₄, γ₂ * γ₁, V, lt_min (mul_pos (sq_pos_of_pos hγ₂) hc₃₁) hc₃₂,
    (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left hc₁₂₁ (sq_nonneg γ₂)).trans (le_max_left _ _)),
    mul_pos hγ₂ hγ₁, fun x x' ↦ ⟨?_, ?_⟩, fun x x' u u' ↦ ?_⟩
  · rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq (x - x'), fstState_sub, sndState_sub]
    dsimp [V, c₃]; nlinarith [min_le_left (γ₂ ^ 2 * c₃₁) c₃₂, min_le_right (γ₂ ^ 2 * c₃₁) c₃₂,
      (hquad₁ (fstState x) (fstState x')).1, (hquad₂ (sndState x) (sndState x')).1,
      sq_nonneg ‖fstState x - fstState x'‖, sq_nonneg ‖sndState x - sndState x'‖]
  · rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq (x - x'), fstState_sub, sndState_sub]
    dsimp [V, c₄]; nlinarith [le_max_left (γ₂ ^ 2 * c₄₁) c₄₂, le_max_right (γ₂ ^ 2 * c₄₁) c₄₂,
      (hquad₁ (fstState x) (fstState x')).2, (hquad₂ (sndState x) (sndState x')).2,
      sq_nonneg ‖fstState x - fstState x'‖, sq_nonneg ‖sndState x - sndState x'‖]
  · have hmul1 := mul_le_mul_of_nonneg_left (hdiss₁ (fstState x) (fstState x') u u') (sq_nonneg γ₂)
    have hd2 := hdiss₂ (sndState x) (sndState x')
      (sys₁.readout (fstState x) u) (sys₁.readout (fstState x') u')
    dsimp [V, NonlinearStateSpace.series]
    rw [fstState_joinState, fstState_joinState, sndState_joinState, sndState_joinState]; nlinarith

/-- **Preservation of contraction under series interconnection with Lipschitz coupling**: if `sys₁`
and `sys₂` are incrementally contracting, `sys₁.readout · u` is Lipschitz in state, and
`sys₂.step x₂ ·` is Lipschitz in input, then `sys₂.series sys₁` is incrementally contracting. -/
theorem IsContracting.series_of_lipschitz {n_x1 n_x2 n_u n_y1 n_y2 : ℕ}
    {sys₂ : NonlinearStateSpace n_x2 n_y1 n_y2} {sys₁ : NonlinearStateSpace n_x1 n_u n_y1}
    (h₂ : sys₂.IsContracting) (h₁ : sys₁.IsContracting)
    {L_y L_u : ℝ} (hLy : 0 ≤ L_y) (hLu : 0 ≤ L_u)
    (hread₁ : ∀ x₁ x₁' u, ‖sys₁.readout x₁ u - sys₁.readout x₁' u‖ ≤ L_y * ‖x₁ - x₁'‖)
    (hstep₂ : ∀ x₂ y y', ‖sys₂.step x₂ y - sys₂.step x₂ y'‖ ≤ L_u * ‖y - y'‖) :
    (sys₂.series sys₁).IsContracting := by
  rw [isContracting_iff_isExpContracting]
  obtain ⟨C₁, hC₁, ρ₁, hρ₁, hexp₁⟩ := h₁.isExpContracting
  obtain ⟨C₂, hC₂, ρ₂, hρ₂, hexp₂⟩ := h₂.isExpContracting
  let ρ₀ : ℝ := max (max ρ₁ ρ₂) (1 / 2)
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ₀_lt : ρ₀ < 1 := max_lt (max_lt hρ₁.2 hρ₂.2) (by norm_num)
  let ρ : ℝ := (ρ₀ + 1) / 2; have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hρ₀_lt_ρ : ρ₀ < ρ := by dsimp [ρ]; linarith
  have htend_nat : Tendsto (fun t : ℕ ↦ (t : ℝ) * (ρ₀ / ρ) ^ t) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (div_nonneg hρ₀_pos.le hρ_pos.le)
      ((div_lt_one hρ_pos).mpr hρ₀_lt_ρ)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend_nat.eventually (eventually_lt_nhds zero_lt_one))
  let B_t : ℝ := (Finset.range (T₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T₀)⟩
    (fun t : ℕ ↦ (t : ℝ) * (ρ₀ / ρ) ^ t) + 1
  have h1_le_B : 1 ≤ B_t := by
    have h0_val := Finset.le_sup' (fun k : ℕ ↦ (k : ℝ) * (ρ₀ / ρ) ^ k)
      (Finset.mem_range.mpr (Nat.zero_lt_succ T₀))
    simp only [CharP.cast_eq_zero, zero_mul] at h0_val; dsimp [B_t]; linarith
  have hB_t_pos : 0 < B_t := zero_lt_one.trans_le h1_le_B
  have ht_bound : ∀ t : ℕ, (t : ℝ) * ρ₀ ^ t ≤ B_t * ρ ^ t := fun t ↦ by
    have hsub : (t : ℝ) * (ρ₀ / ρ) ^ t ≤ B_t := by
      by_cases ht : t < T₀ + 1
      · linarith [Finset.le_sup' (fun k : ℕ ↦ (k : ℝ) * (ρ₀ / ρ) ^ k) (Finset.mem_range.mpr ht)]
      · exact (hT₀ t (by omega)).le.trans h1_le_B
    have hcancel : ((t : ℝ) * (ρ₀ / ρ) ^ t) * ρ ^ t = (t : ℝ) * ρ₀ ^ t := by
      rw [div_pow]; field_simp [hρ_pos.ne']
    rw [← hcancel]; exact mul_le_mul_of_nonneg_right hsub (pow_nonneg hρ_pos.le t)
  let C : ℝ := C₁ + C₂ + C₂ * L_u * L_y * C₁ * B_t / ρ₀
  refine ⟨C, by positivity, ρ, ⟨hρ_pos, hρ_lt⟩, fun x x' u t ↦ ?_⟩
  let x₁ := fstState x; let x₂ := sndState x; let x₁' := fstState x'; let x₂' := sndState x'
  let y₁ := sys₁.outputSeq x₁ u; let y₁' := sys₁.outputSeq x₁' u
  have hx1_le : ‖x₁ - x₁'‖ ≤ ‖x - x'‖ := (fstState_sub x x') ▸ norm_fstState_le (x - x')
  have hx2_le : ‖x₂ - x₂'‖ ≤ ‖x - x'‖ := (sndState_sub x x') ▸ norm_sndState_le (x - x')
  have hρ1_le : ρ₁ ≤ ρ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hρ2_le : ρ₂ ≤ ρ₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hfst_diff : ‖sys₁.stateSeq x₁ u t - sys₁.stateSeq x₁' u t‖ ≤ C₁ * ρ ^ t * ‖x - x'‖ :=
    (hexp₁ x₁ x₁' u t).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁.1.le (hρ1_le.trans hρ₀_lt_ρ.le) t) hC₁.le)
      hx1_le (norm_nonneg _) (mul_nonneg hC₁.le (pow_nonneg hρ_pos.le t)))
  have hsnd_input : ‖sys₂.stateSeq x₂' y₁ t - sys₂.stateSeq x₂' y₁' t‖ ≤
      (C₂ * L_u * L_y * C₁ * B_t / ρ₀) * ρ ^ t * ‖x - x'‖ := by
    cases t with
    | zero => simp only [stateSeq_zero, sub_self, norm_zero]; positivity
    | succ t' =>
      have htele := stateSeq_sub_le_of_expContracting hexp₂ x₂' y₁ y₁' (t' + 1)
      have hsum_c : (∑ _m ∈ Finset.range (t' + 1), (L_u * L_y * C₁ * ρ₀ ^ t' * ‖x - x'‖)) =
          ((t' + 1 : ℕ) : ℝ) * (L_u * L_y * C₁ * ρ₀ ^ t' * ‖x - x'‖) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_le : (∑ m ∈ Finset.range (t' + 1), ρ₂ ^ (t' + 1 - 1 - m) *
          ‖sys₂.step (sys₂.stateSeq x₂' y₁' m) (y₁ m) -
            sys₂.step (sys₂.stateSeq x₂' y₁' m) (y₁' m)‖) ≤
          ((t' + 1 : ℕ) : ℝ) * (L_u * L_y * C₁ * ρ₀ ^ t' * ‖x - x'‖) := by
        refine (Finset.sum_le_sum fun m hm ↦ ?_).trans_eq hsum_c
        have hm_lt : m < t' + 1 := Finset.mem_range.mp hm
        have hstep_m := hstep₂ (sys₂.stateSeq x₂' y₁' m) (y₁ m) (y₁' m)
        have hy_m : ‖y₁ m - y₁' m‖ ≤ L_y * (C₁ * ρ₁ ^ m * ‖x₁ - x₁'‖) := by
          change ‖sys₁.outputSeq x₁ u m - sys₁.outputSeq x₁' u m‖ ≤ _
          rw [outputSeq_apply, outputSeq_apply]
          exact (hread₁ _ _ (u m)).trans (mul_le_mul_of_nonneg_left (hexp₁ x₁ x₁' u m) hLy)
        have hpow_comb : ρ₀ ^ (t' + 1 - 1 - m) * ρ₀ ^ m = ρ₀ ^ t' := by
          rw [← pow_add, show t' + 1 - 1 - m + m = t' by omega]
        calc ρ₂ ^ (t' + 1 - 1 - m) * ‖sys₂.step (sys₂.stateSeq x₂' y₁' m) (y₁ m) -
              sys₂.step (sys₂.stateSeq x₂' y₁' m) (y₁' m)‖ ≤
              ρ₂ ^ (t' + 1 - 1 - m) * (L_u * (L_y * (C₁ * ρ₁ ^ m * ‖x₁ - x₁'‖))) :=
              mul_le_mul_of_nonneg_left (hstep_m.trans (mul_le_mul_of_nonneg_left hy_m hLu))
                (pow_nonneg hρ₂.1.le _)
          _ ≤ ρ₀ ^ (t' + 1 - 1 - m) * (L_u * (L_y * (C₁ * ρ₀ ^ m * ‖x - x'‖))) := by
              have hinner : L_u * (L_y * (C₁ * ρ₁ ^ m * ‖x₁ - x₁'‖)) ≤
                  L_u * (L_y * (C₁ * ρ₀ ^ m * ‖x - x'‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁.1.le hρ1_le m) hC₁.le)
                  hx1_le (norm_nonneg _) (mul_nonneg hC₁.le (pow_nonneg hρ₀_pos.le m))) hLy) hLu
              exact mul_le_mul (pow_le_pow_left₀ hρ₂.1.le hρ2_le _) hinner (mul_nonneg hLu
                (mul_nonneg hLy (mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hρ₁.1.le m))
                  (norm_nonneg _)))) (pow_nonneg hρ₀_pos.le _)
          _ = L_u * L_y * C₁ * ρ₀ ^ t' * ‖x - x'‖ := by rw [← hpow_comb]; ring
      have hρ₀_pow : ((t' + 1 : ℕ) : ℝ) * ρ₀ ^ t' ≤ (B_t / ρ₀) * ρ ^ (t' + 1) := by
        have hmul := mul_le_mul_of_nonneg_right (ht_bound (t' + 1)) (inv_nonneg.mpr hρ₀_pos.le)
        rw [pow_succ ρ₀ t', ← mul_assoc, mul_assoc (((t' + 1 : ℕ) : ℝ) * ρ₀ ^ t') ρ₀ ρ₀⁻¹,
          mul_inv_cancel₀ hρ₀_pos.ne', mul_one] at hmul; exact hmul.trans_eq (by ring)
      calc ‖sys₂.stateSeq x₂' y₁ (t' + 1) - sys₂.stateSeq x₂' y₁' (t' + 1)‖
          ≤ C₂ * (((t' + 1 : ℕ) : ℝ) * (L_u * L_y * C₁ * ρ₀ ^ t' * ‖x - x'‖)) :=
            htele.trans (mul_le_mul_of_nonneg_left hsum_le hC₂.le)
        _ ≤ (C₂ * L_u * L_y * C₁ * ‖x - x'‖) * ((B_t / ρ₀) * ρ ^ (t' + 1)) := by
            nlinarith [show 0 ≤ C₂ * L_u * L_y * C₁ * ‖x - x'‖ by positivity]
        _ = (C₂ * L_u * L_y * C₁ * B_t / ρ₀) * ρ ^ (t' + 1) * ‖x - x'‖ := by ring
  have hsnd_init : ‖sys₂.stateSeq x₂ y₁ t - sys₂.stateSeq x₂' y₁ t‖ ≤ C₂ * ρ ^ t * ‖x - x'‖ :=
    (hexp₂ x₂ x₂' y₁ t).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₂.1.le (hρ2_le.trans hρ₀_lt_ρ.le) t) hC₂.le)
      hx2_le (norm_nonneg _) (mul_nonneg hC₂.le (pow_nonneg hρ_pos.le t)))
  have hsnd_diff : ‖sys₂.stateSeq x₂ y₁ t - sys₂.stateSeq x₂' y₁' t‖ ≤
      (C₂ + C₂ * L_u * L_y * C₁ * B_t / ρ₀) * ρ ^ t * ‖x - x'‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (sys₂.stateSeq x₂' y₁ t) _).trans (by linarith)
  have hjoin_norm : ∀ a : EuclideanSpace ℝ (Fin n_x1), ∀ b : EuclideanSpace ℝ (Fin n_x2),
      ‖joinState a b‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ le_of_sq_le_sq (by
    rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq, fstState_joinState, sndState_joinState]
    nlinarith [norm_nonneg a, norm_nonneg b]) (by positivity)
  have hseq_sub : (sys₂.series sys₁).stateSeq x u t - (sys₂.series sys₁).stateSeq x' u t =
      joinState (sys₁.stateSeq x₁ u t - sys₁.stateSeq x₁' u t)
        (sys₂.stateSeq x₂ y₁ t - sys₂.stateSeq x₂' y₁' t) := by
    conv_lhs => rw [← joinState_fstState_sndState x, ← joinState_fstState_sndState x',
      series_stateSeq, series_stateSeq]
    dsimp [x₁, x₁', x₂, x₂', y₁, y₁']; ext k; cases k using Fin.addCases <;>
      simp [joinState, Fin.append_left, Fin.append_right]
  rw [hseq_sub]
  exact (hjoin_norm _ _).trans ((add_le_add hfst_diff hsnd_diff).trans_eq (by dsimp [C]; ring))

/-- **Preservation of contraction under series interconnection**: if `sys₁` and `sys₂` are both
incrementally contracting and have incremental $\ell^2$ gain, then `sys₂.series sys₁` is
incrementally contracting. -/
theorem IsContracting.series {n_x1 n_x2 n_u n_y1 n_y2 : ℕ}
    {sys₂ : NonlinearStateSpace n_x2 n_y1 n_y2} {sys₁ : NonlinearStateSpace n_x1 n_u n_y1}
    (h₂ : sys₂.IsContracting) (hg₂ : sys₂.HasIncrementalL2Gain)
    (h₁ : sys₁.IsContracting) (hg₁ : sys₁.HasIncrementalL2Gain) :
    (sys₂.series sys₁).IsContracting := by
  obtain ⟨c₃₁, c₄₁, γ₁, V₁, hc₃₁, hc₁₂₁, hγ₁, hquad₁, hdiss₁⟩ := hg₁
  obtain ⟨c₃₂, c₄₂, γ₂, V₂, hc₃₂, hc₁₂₂, hγ₂, hquad₂, hdiss₂⟩ := hg₂
  have hread₁ : ∀ x₁ x₁' u, ‖sys₁.readout x₁ u - sys₁.readout x₁' u‖ ≤ √c₄₁ * ‖x₁ - x₁'‖ :=
    fun x₁ x₁' u ↦ by
      have hd : V₁ (sys₁.step x₁ u) (sys₁.step x₁' u) - V₁ x₁ x₁' ≤
          -‖sys₁.readout x₁ u - sys₁.readout x₁' u‖ ^ 2 := by simpa using hdiss₁ x₁ x₁' u u
      have hV_nonneg : 0 ≤ V₁ (sys₁.step x₁ u) (sys₁.step x₁' u) :=
        (mul_nonneg hc₃₁.le (sq_nonneg _)).trans (hquad₁ _ _).1
      have hsq : ‖sys₁.readout x₁ u - sys₁.readout x₁' u‖ ^ 2 ≤ (√c₄₁ * ‖x₁ - x₁'‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hc₃₁.trans_le hc₁₂₁).le]; linarith [(hquad₁ x₁ x₁').2]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hstep₂ : ∀ x₂ y y', ‖sys₂.step x₂ y - sys₂.step x₂ y'‖ ≤ (γ₂ / √c₃₂) * ‖y - y'‖ :=
    fun x₂ y y' ↦ by
      have hd := hdiss₂ x₂ x₂ y y'
      have h2 : V₂ x₂ x₂ ≤ 0 := by simpa using (hquad₂ x₂ x₂).2
      have hc₃_le : c₃₂ * ‖sys₂.step x₂ y - sys₂.step x₂ y'‖ ^ 2 ≤ γ₂ ^ 2 * ‖y - y'‖ ^ 2 := by
        linarith [(hquad₂ (sys₂.step x₂ y) (sys₂.step x₂ y')).1,
          sq_nonneg ‖sys₂.readout x₂ y - sys₂.readout x₂ y'‖]
      have hsq : ‖sys₂.step x₂ y - sys₂.step x₂ y'‖ ^ 2 ≤ ((γ₂ / √c₃₂) * ‖y - y'‖) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hc₃_le (inv_nonneg.mpr hc₃₂.le)
        rw [← mul_assoc, inv_mul_cancel₀ hc₃₂.ne', one_mul] at hmul
        exact hmul.trans_eq (by rw [mul_pow, div_pow, Real.sq_sqrt hc₃₂.le]; field_simp [hc₃₂.ne'])
      exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg hγ₂.le (Real.sqrt_nonneg _)) (norm_nonneg _))
  exact h₂.series_of_lipschitz h₁ (Real.sqrt_nonneg _) (div_nonneg hγ₂.le (Real.sqrt_nonneg _))
    hread₁ hstep₂

/-- **Parallel output-additive interconnection** `sys₁.addReadout sys₂` driving two systems with a
common input `u` and summing their outputs $z_t = y_{1,t} + y_{2,t}$. -/
def addReadout {n_x1 n_x2 n_u n_y : ℕ} (sys₁ : NonlinearStateSpace n_x1 n_u n_y)
    (sys₂ : NonlinearStateSpace n_x2 n_u n_y) : NonlinearStateSpace (n_x1 + n_x2) n_u n_y where
  step x u := joinState (sys₁.step (fstState x) u) (sys₂.step (sndState x) u)
  readout x u := sys₁.readout (fstState x) u + sys₂.readout (sndState x) u

/-- State trajectory decomposition of `sys₁.addReadout sys₂`. -/
theorem addReadout_stateSeq {n_x1 n_x2 n_u n_y : ℕ}
    (sys₁ : NonlinearStateSpace n_x1 n_u n_y) (sys₂ : NonlinearStateSpace n_x2 n_u n_y)
    (x₁₀ : EuclideanSpace ℝ (Fin n_x1)) (x₂₀ : EuclideanSpace ℝ (Fin n_x2))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    (sys₁.addReadout sys₂).stateSeq (joinState x₁₀ x₂₀) u t =
      joinState (sys₁.stateSeq x₁₀ u t) (sys₂.stateSeq x₂₀ u t) := by
  induction t with | zero => rfl | succ t ih =>
    rw [stateSeq_succ, ih]; dsimp [addReadout]; rw [fstState_joinState, sndState_joinState]

/-- Output sum identity for `sys₁.addReadout sys₂`:
`(sys₁.addReadout sys₂).outputSeq (joinState x₁₀ x₂₀) u t =
sys₁.outputSeq x₁₀ u t + sys₂.outputSeq x₂₀ u t`. -/
theorem addReadout_outputSeq {n_x1 n_x2 n_u n_y : ℕ}
    (sys₁ : NonlinearStateSpace n_x1 n_u n_y) (sys₂ : NonlinearStateSpace n_x2 n_u n_y)
    (x₁₀ : EuclideanSpace ℝ (Fin n_x1)) (x₂₀ : EuclideanSpace ℝ (Fin n_x2))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    (sys₁.addReadout sys₂).outputSeq (joinState x₁₀ x₂₀) u t =
      sys₁.outputSeq x₁₀ u t + sys₂.outputSeq x₂₀ u t := by
  rw [outputSeq_apply, addReadout_stateSeq]; dsimp [addReadout]; simp

/-- **Preservation of incremental Lyapunov contraction under parallel output addition**. -/
theorem IsContracting.addReadout {n_x1 n_x2 n_u n_y : ℕ}
    {sys₁ : NonlinearStateSpace n_x1 n_u n_y} {sys₂ : NonlinearStateSpace n_x2 n_u n_y}
    (h₁ : sys₁.IsContracting) (h₂ : sys₂.IsContracting) :
    (sys₁.addReadout sys₂).IsContracting := by
  obtain ⟨c₁₁, c₂₁, α₁, V₁, hc₁₁, hc₁₂₁, hα₁0, hα₁1, hquad₁, hstep₁⟩ := h₁
  obtain ⟨c₁₂, c₂₂, α₂, V₂, hc₁₂, hc₁₂₂, hα₂0, hα₂1, hquad₂, hstep₂⟩ := h₂
  let α : ℝ := max α₁ α₂; let V : EuclideanSpace ℝ (Fin (n_x1 + n_x2)) →
      EuclideanSpace ℝ (Fin (n_x1 + n_x2)) → ℝ :=
    fun x x' ↦ V₁ (fstState x) (fstState x') + V₂ (sndState x) (sndState x')
  refine ⟨min c₁₁ c₁₂, max c₂₁ c₂₂, α, V, lt_min hc₁₁ hc₁₂,
    (min_le_left _ _).trans (hc₁₂₁.trans (le_max_left _ _)),
    hα₁0.trans (le_max_left _ _), max_lt hα₁1 hα₂1, fun x x' ↦ ⟨?_, ?_⟩, fun x x' u ↦ ?_⟩
  · rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq (x - x'), fstState_sub, sndState_sub]
    dsimp [V]; nlinarith [min_le_left c₁₁ c₁₂, min_le_right c₁₁ c₁₂,
      (hquad₁ (fstState x) (fstState x')).1, (hquad₂ (sndState x) (sndState x')).1,
      sq_nonneg ‖fstState x - fstState x'‖, sq_nonneg ‖sndState x - sndState x'‖]
  · rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq (x - x'), fstState_sub, sndState_sub]
    dsimp [V]; nlinarith [le_max_left c₂₁ c₂₂, le_max_right c₂₁ c₂₂,
      (hquad₁ (fstState x) (fstState x')).2, (hquad₂ (sndState x) (sndState x')).2,
      sq_nonneg ‖fstState x - fstState x'‖, sq_nonneg ‖sndState x - sndState x'‖]
  · have hV₁ : 0 ≤ V₁ (fstState x) (fstState x') :=
      (mul_nonneg hc₁₁.le (sq_nonneg _)).trans (hquad₁ _ _).1
    have hV₂ : 0 ≤ V₂ (sndState x) (sndState x') :=
      (mul_nonneg hc₁₂.le (sq_nonneg _)).trans (hquad₂ _ _).1
    have hs1 := hstep₁ (fstState x) (fstState x') u; have hs2 := hstep₂ (sndState x) (sndState x') u
    have ha1 := le_max_left α₁ α₂; have ha2 := le_max_right α₁ α₂
    dsimp [V, NonlinearStateSpace.addReadout]; simp only [fstState_joinState, sndState_joinState]
    nlinarith

/-- **Preservation of incremental $\ell^2$ gain under parallel output addition**: if `sys₁` and
`sys₂` have incremental $\ell^2$ gains `γ₁` and `γ₂`, then `sys₁.addReadout sys₂` has incremental
$\ell^2$ gain `√(2 * (γ₁^2 + γ₂^2))`. -/
theorem HasIncrementalL2Gain.addReadout {n_x1 n_x2 n_u n_y : ℕ}
    {sys₁ : NonlinearStateSpace n_x1 n_u n_y} {sys₂ : NonlinearStateSpace n_x2 n_u n_y}
    (h₁ : sys₁.HasIncrementalL2Gain) (h₂ : sys₂.HasIncrementalL2Gain) :
    (sys₁.addReadout sys₂).HasIncrementalL2Gain := by
  obtain ⟨c₃₁, c₄₁, γ₁, V₁, hc₃₁, hc₁₂₁, hγ₁, hquad₁, hdiss₁⟩ := h₁
  obtain ⟨c₃₂, c₄₂, γ₂, V₂, hc₃₂, hc₁₂₂, hγ₂, hquad₂, hdiss₂⟩ := h₂
  let γ : ℝ := √(2 * (γ₁ ^ 2 + γ₂ ^ 2)); let V : EuclideanSpace ℝ (Fin (n_x1 + n_x2)) →
      EuclideanSpace ℝ (Fin (n_x1 + n_x2)) → ℝ :=
    fun x x' ↦ 2 * V₁ (fstState x) (fstState x') + 2 * V₂ (sndState x) (sndState x')
  refine ⟨2 * min c₃₁ c₃₂, 2 * max c₄₁ c₄₂, γ, V, mul_pos zero_lt_two (lt_min hc₃₁ hc₃₂),
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hc₁₂₁.trans (le_max_left _ _)))
      zero_le_two, Real.sqrt_pos.mpr (by positivity), fun x x' ↦ ⟨?_, ?_⟩, fun x x' u u' ↦ ?_⟩
  · rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq (x - x'), fstState_sub, sndState_sub]
    dsimp [V]; nlinarith [min_le_left c₃₁ c₃₂, min_le_right c₃₁ c₃₂,
      (hquad₁ (fstState x) (fstState x')).1, (hquad₂ (sndState x) (sndState x')).1,
      sq_nonneg ‖fstState x - fstState x'‖, sq_nonneg ‖sndState x - sndState x'‖]
  · rw [norm_sq_eq_norm_fstState_sq_add_norm_sndState_sq (x - x'), fstState_sub, sndState_sub]
    dsimp [V]; nlinarith [le_max_left c₄₁ c₄₂, le_max_right c₄₁ c₄₂,
      (hquad₁ (fstState x) (fstState x')).2, (hquad₂ (sndState x) (sndState x')).2,
      sq_nonneg ‖fstState x - fstState x'‖, sq_nonneg ‖sndState x - sndState x'‖]
  · have hd1 := hdiss₁ (fstState x) (fstState x') u u'
    have hd2 := hdiss₂ (sndState x) (sndState x') u u'
    let dy₁ := sys₁.readout (fstState x) u - sys₁.readout (fstState x') u'
    let dy₂ := sys₂.readout (sndState x) u - sys₂.readout (sndState x') u'
    have hadd_sq : ‖dy₁ + dy₂‖ ^ 2 ≤ 2 * ‖dy₁‖ ^ 2 + 2 * ‖dy₂‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le dy₁ dy₂) 2
      nlinarith [sq_nonneg (‖dy₁‖ - ‖dy₂‖)]
    have hγ_sq : γ ^ 2 = 2 * (γ₁ ^ 2 + γ₂ ^ 2) := Real.sq_sqrt (by positivity)
    have hread_eq : (sys₁.addReadout sys₂).readout x u - (sys₁.addReadout sys₂).readout x' u' =
        dy₁ + dy₂ := by dsimp [NonlinearStateSpace.addReadout, dy₁, dy₂]; abel
    rw [hread_eq, hγ_sq]; dsimp [V, NonlinearStateSpace.addReadout]
    simp only [fstState_joinState, sndState_joinState]; linarith

end NonlinearStateSpace

/-! #### Positive and sharpness witnesses -/

/-- Canonical 1D contractive LTI system $x_{t+1} = \frac{1}{2} x_t + u_t$, $y_t = x_t$. -/
noncomputable def scalarContractiveLTI : NonlinearStateSpace 1 1 1 :=
  ltiStateSpace ((1 / 2 : ℝ) • 1) 1 1 0

/-- `scalarContractiveLTI` is incrementally contracting. -/
theorem scalarContractiveLTI_isContracting : scalarContractiveLTI.IsContracting :=
  ltiStateSpace.isContracting_of_isSchurStable (Matrix.isSchurStable_smul_one (by norm_num)) 1 1 0

/-- `scalarContractiveLTI` has incremental $\ell^2$ gain. -/
theorem scalarContractiveLTI_hasIncrementalL2Gain : scalarContractiveLTI.HasIncrementalL2Gain :=
  ltiStateSpace.hasIncrementalL2Gain_of_isSchurStable
    (Matrix.isSchurStable_smul_one (by norm_num)) 1 1 0

/-- The unique zero-input equilibrium of `scalarContractiveLTI` is `0`. -/
theorem scalarContractiveLTI_zeroInput_fixedPt :
    scalarContractiveLTI_isContracting.zeroInputFixedPt = 0 :=
  (scalarContractiveLTI_isContracting.eq_zeroInputFixedPt_of_step_zero
    (by ext i; simp [scalarContractiveLTI])).symm

/-- Marginally stable 1D discrete-time integrator $x_{t+1} = x_t + u_t$, $y_t = x_t$ ($a = 1$). -/
def scalarIntegratorLTI : NonlinearStateSpace 1 1 1 := ltiStateSpace 1 1 1 0

/-- **Sharpness witness 1**: the marginally stable discrete integrator `scalarIntegratorLTI`
($a = 1$) is **not** incrementally contracting (`¬ scalarIntegratorLTI.IsContracting`). -/
theorem scalarIntegratorLTI_not_isContracting : ¬ scalarIntegratorLTI.IsContracting := by
  intro h; obtain ⟨C, _, ρ, hρ, hexp⟩ := h.isExpContracting
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hx₁_norm : ‖x₁‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [x₁]
  have hx₁_step : scalarIntegratorLTI.step x₁ 0 = x₁ := by ext i; simp [scalarIntegratorLTI, x₁]
  have htend : Tendsto (fun t : ℕ ↦ C * ρ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually (eventually_lt_nhds zero_lt_one))
  have hle := hexp x₁ 0 0 T
  have h1 : scalarIntegratorLTI.stateSeq x₁ 0 T = x₁ :=
    scalarIntegratorLTI.stateSeq_eq_self_of_step_eq hx₁_step T
  have h0 : scalarIntegratorLTI.stateSeq 0 0 T = 0 :=
    scalarIntegratorLTI.stateSeq_eq_self_of_step_eq (by ext i; simp [scalarIntegratorLTI]) T
  rw [h1, h0, sub_zero, hx₁_norm, mul_one] at hle; linarith [hT T le_rfl]

/-- **Sharpness witness 2**: the marginally stable discrete integrator `scalarIntegratorLTI`
($a = 1$) does **not** have finite incremental $\ell^2$ gain
(`¬ scalarIntegratorLTI.HasIncrementalL2Gain`), as witnessed by a unit impulse input. -/
theorem scalarIntegratorLTI_not_hasIncrementalL2Gain :
    ¬ scalarIntegratorLTI.HasIncrementalL2Gain := by
  intro h; obtain ⟨γ, _, hbound⟩ := h.sum_output_sq_le
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  let u₁ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then e₀ else 0
  have hu₁_state : ∀ t : ℕ, scalarIntegratorLTI.stateSeq 0 u₁ (t + 1) = e₀ := fun t ↦ by
    induction t with | zero => ext i; simp [scalarIntegratorLTI, u₁, e₀] | succ t ih =>
      rw [NonlinearStateSpace.stateSeq_succ, ih]; ext i; simp [scalarIntegratorLTI, u₁, e₀]
  have hu₁_out : ∀ t : ℕ, scalarIntegratorLTI.outputSeq 0 u₁ (t + 1) = e₀ := fun t ↦ by
    rw [NonlinearStateSpace.outputSeq_apply, hu₁_state t]; ext i; simp [scalarIntegratorLTI, u₁, e₀]
  have hout₀ : ∀ t : ℕ, scalarIntegratorLTI.outputSeq 0 0 t = 0 := fun t ↦ by
    have h0 : scalarIntegratorLTI.outputSeq 0 0 t = scalarIntegratorLTI.readout 0 0 :=
      scalarIntegratorLTI.outputSeq_eq_self_of_step_eq (by ext i; simp [scalarIntegratorLTI]) t
    rw [h0]; ext i; simp [scalarIntegratorLTI]
  obtain ⟨N, hN⟩ := exists_nat_gt (γ ^ 2); have hfin := hbound 0 u₁ 0 (N + 1)
  simp_rw [hout₀, sub_zero] at hfin
  have hin_sum : (∑ t ∈ Finset.range (N + 1), ‖u₁ t - (0 : ℕ → _) t‖ ^ 2) = 1 := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by simp [u₁]), zero_add]
    simp [u₁, he₀_norm]
  have htail : (∑ k ∈ Finset.range N, ‖scalarIntegratorLTI.outputSeq 0 u₁ (k + 1)‖ ^ 2) = (N : ℝ) :=
    (Finset.sum_congr rfl fun k _ ↦ by rw [hu₁_out k, he₀_norm, one_pow]).trans (by simp)
  have hout_sum : (N : ℝ) ≤ ∑ t ∈ Finset.range (N + 1),
      ‖scalarIntegratorLTI.outputSeq 0 u₁ t‖ ^ 2 := by
    rw [Finset.sum_range_succ']; linarith [sq_nonneg ‖scalarIntegratorLTI.outputSeq 0 u₁ 0‖]
  rw [hin_sum, mul_one] at hfin; linarith

end Interconnections

end Dynamics
