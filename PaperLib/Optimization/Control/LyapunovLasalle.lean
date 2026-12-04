module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.IssLyapunov
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Dynamics.DiscreteStability.InputStateStability
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Converse Lyapunov Theorems, LaSalle--Barbalat Bridges, and Integral ISS

Reusable control-theoretic stability machinery over real normed spaces, Banach spaces, and
finite-dimensional Euclidean spaces under standard Lean axioms:

1. **Continuous and discrete converse Lyapunov theorems** (Kurzweil--Massera / Khalil / Stein):
   finite-horizon flow Lyapunov functional `Optimization.flowLyapunov`, quadratic norm sandwich,
   local Lipschitz continuity on closed balls, time-shift differentiation along the Lipschitz flow,
   continuous converse Lyapunov construction `Optimization.exists_converse_lyapunov_of_expStable`,
   finite-horizon discrete sum Lyapunov `Optimization.discreteSumLyapunov`, discrete nonlinear
   converse Lyapunov `Optimization.exists_discrete_converse_lyapunov_of_expStable`, and
   Schur-stable Stein quadratic realization
   `Optimization.exists_discrete_converse_lyapunov_of_isSchurStable`.
2. **LaSalle invariance and Barbalat Lyapunov dissipation bridges**:
   forward-ODE LaSalle convergence `Optimization.tendsto_lasalle_of_lyapunov_dissipation`,
   LaSalle asymptotic stability `Optimization.isAsympStableOn_of_lasalle`, and non-autonomous
   Barbalat dissipation `Optimization.tendsto_barbalat_lyapunov_dissipation`.
3. **Integral input-to-state stability (iISS)**:
   controlled ODE solutions `Optimization.IsControlledODESol` (with API lemmas `apply_zero`,
   `hasDerivWithinAt`, `continuousOn`, `hasDerivAt`), integral ISS `Optimization.IsIntegralISS`,
   iISS-Lyapunov and ISS-Lyapunov predicates `Optimization.IsIntegralISSLyapunov` and
   `Optimization.IsISSLyapunovSystem`, the Lyapunov-to-iISS comparison theorem
   `Optimization.isIntegralISS_of_isIntegralISSLyapunov`, and Hurwitz / ISS bridges
   `Optimization.isIntegralISS_linear_of_isHurwitzStable` and
   `Optimization.isIntegralISS_of_isInputToStateStable`.

## Main declarations

- `Optimization.flowLyapunov`, `Optimization.exists_converse_lyapunov_of_expStable`,
  `Optimization.discreteSumLyapunov`,
  `Optimization.exists_discrete_converse_lyapunov_of_expStable`,
  `Optimization.exists_discrete_converse_lyapunov_of_isSchurStable`.
- `Optimization.tendsto_lasalle_of_lyapunov_dissipation`,
  `Optimization.isAsympStableOn_of_lasalle`,
  `Optimization.tendsto_barbalat_lyapunov_dissipation`.
- `Optimization.IsControlledODESol`, `Optimization.IsIntegralISS`,
  `Optimization.IsIntegralISSLyapunov`, `Optimization.IsISSLyapunovSystem`,
  `Optimization.isIntegralISS_of_isIntegralISSLyapunov`,
  `Optimization.isIntegralISS_linear_of_isHurwitzStable`,
  `Optimization.isIntegralISS_of_isInputToStateStable`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal Pointwise

namespace Optimization

/-! ## 1. Continuous and Discrete Converse Lyapunov Theorems -/

section ConverseLyapunov

section ContinuousFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Finite-horizon flow Lyapunov functional**:
$V_T(x) := \int_0^T \|\phi_t(x)\|^2 \, dt$ along the flow of a globally Lipschitz vector field
`v : E → E`. -/
noncomputable def flowLyapunov (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (T : ℝ)
    (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2

/-- Definitional equality for `Optimization.flowLyapunov`. -/
theorem flowLyapunov_def (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (T : ℝ) :
    flowLyapunov v hv T = fun x ↦ ∫ t in (0 : ℝ)..T, ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2 := by
  rfl

/-- At horizon `T = 0`, `Optimization.flowLyapunov` vanishes everywhere. -/
@[simp, grind =]
theorem flowLyapunov_zero (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    flowLyapunov v hv 0 x = 0 := by
  simp [flowLyapunov]

/-- For every nonnegative horizon `0 ≤ T`, `Optimization.flowLyapunov` is nonnegative. -/
theorem flowLyapunov_nonneg (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) {T : ℝ}
    (hT : 0 ≤ T) (x : E) : 0 ≤ flowLyapunov v hv T x := by
  rw [flowLyapunov]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- If `v 0 = 0`, then `Optimization.flowLyapunov` vanishes at the origin. -/
@[simp]
theorem flowLyapunov_eq_zero_of_eq_zero {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hv0 : v 0 = 0) (T : ℝ) : flowLyapunov v hv T 0 = 0 := by
  have hfix : ∀ t : ℝ, TauCeti.flowOfLipschitz v hv t 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hv 0).mpr hv0
  rw [flowLyapunov]
  simp_rw [hfix]
  simp

private lemma norm_flowOfLipschitz_le {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hv0 : v 0 = 0) {t : ℝ} (x : E) :
    ‖TauCeti.flowOfLipschitz v hv t x‖ ≤ Real.exp ((K : ℝ) * |t|) * ‖x‖ := by
  have hfix : ∀ s : ℝ, TauCeti.flowOfLipschitz v hv s 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hv 0).mpr hv0
  have hdist := (TauCeti.lipschitzWith_flowOfLipschitz hv t).dist_le_mul x 0
  rw [hfix t, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ (Real.exp_pos _).le] at hdist
  exact hdist

private lemma mul_norm_le_flowOfLipschitz {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hv0 : v 0 = 0) {t : ℝ} (x : E) :
    Real.exp (-(K : ℝ) * |t|) * ‖x‖ ≤ ‖TauCeti.flowOfLipschitz v hv t x‖ := by
  have hback : TauCeti.flowOfLipschitz v hv (-t) (TauCeti.flowOfLipschitz v hv t x) = x := by
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hle := norm_flowOfLipschitz_le hv hv0 (t := -t) (TauCeti.flowOfLipschitz v hv t x)
  rw [hback, abs_neg] at hle
  have hpos : 0 < Real.exp ((K : ℝ) * |t|) := Real.exp_pos _
  calc
    Real.exp (-(K : ℝ) * |t|) * ‖x‖
      = (Real.exp ((K : ℝ) * |t|))⁻¹ * ‖x‖ := by
        rw [← Real.exp_neg]; ring_nf
    _ ≤ (Real.exp ((K : ℝ) * |t|))⁻¹ *
          (Real.exp ((K : ℝ) * |t|) * ‖TauCeti.flowOfLipschitz v hv t x‖) :=
        mul_le_mul_of_nonneg_left hle (inv_pos.mpr hpos).le
    _ = ‖TauCeti.flowOfLipschitz v hv t x‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma continuous_flowOfLipschitz_time {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) : Continuous (fun t : ℝ ↦ TauCeti.flowOfLipschitz v hv t x) :=
  continuous_iff_continuousAt.mpr fun t ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv x t).continuousAt

private lemma continuous_norm_sq_flowOfLipschitz {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) : Continuous (fun t : ℝ ↦ ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2) :=
  (continuous_flowOfLipschitz_time hv x).norm.pow 2

/-- **Quadratic lower bound for `Optimization.flowLyapunov`**: when `v 0 = 0` and `0 ≤ T`,
`(T * exp (-2 * K * T)) * ‖x‖ ^ 2 ≤ flowLyapunov v hv T x`. -/
theorem mul_sq_le_flowLyapunov {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hv0 : v 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) (x : E) :
    (T * Real.exp (-2 * (K : ℝ) * T)) * ‖x‖ ^ 2 ≤ flowLyapunov v hv T x := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      Real.exp (-2 * (K : ℝ) * T) * ‖x‖ ^ 2 ≤ ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2 := by
    intro t ht
    have hlow := mul_norm_le_flowOfLipschitz hv hv0 (t := t) x
    rw [abs_of_nonneg ht.1] at hlow
    have hexp : Real.exp (-(K : ℝ) * T) ≤ Real.exp (-(K : ℝ) * t) := by
      apply Real.exp_le_exp.mpr
      have hK : (0 : ℝ) ≤ K := K.coe_nonneg
      nlinarith [ht.2]
    have hmul : Real.exp (-(K : ℝ) * T) * ‖x‖ ≤ ‖TauCeti.flowOfLipschitz v hv t x‖ :=
      (mul_le_mul_of_nonneg_right hexp (norm_nonneg x)).trans hlow
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    calc
      Real.exp (-2 * (K : ℝ) * T) * ‖x‖ ^ 2
        = (Real.exp (-(K : ℝ) * T) * ‖x‖) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2 := hsq
  have hint := intervalIntegral.integral_mono_on hT (intervalIntegrable_const (μ := volume))
    ((continuous_norm_sq_flowOfLipschitz hv x).intervalIntegrable 0 T) hpt
  rw [flowLyapunov]
  calc
    (T * Real.exp (-2 * (K : ℝ) * T)) * ‖x‖ ^ 2
      = ∫ _t in (0 : ℝ)..T, Real.exp (-2 * (K : ℝ) * T) * ‖x‖ ^ 2 := by
        simp [mul_assoc, mul_left_comm]
    _ ≤ ∫ t in (0 : ℝ)..T, ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2 := hint

/-- **Quadratic upper bound for `Optimization.flowLyapunov`**: when `v 0 = 0` and `0 ≤ T`,
`flowLyapunov v hv T x ≤ (T * exp (2 * K * T)) * ‖x‖ ^ 2`. -/
theorem flowLyapunov_le_mul_sq {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hv0 : v 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) (x : E) :
    flowLyapunov v hv T x ≤ (T * Real.exp (2 * (K : ℝ) * T)) * ‖x‖ ^ 2 := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2 ≤ Real.exp (2 * (K : ℝ) * T) * ‖x‖ ^ 2 := by
    intro t ht
    have hup := norm_flowOfLipschitz_le hv hv0 (t := t) x
    rw [abs_of_nonneg ht.1] at hup
    have hexp : Real.exp ((K : ℝ) * t) ≤ Real.exp ((K : ℝ) * T) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg
    have hmul : ‖TauCeti.flowOfLipschitz v hv t x‖ ≤ Real.exp ((K : ℝ) * T) * ‖x‖ :=
      hup.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg x))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    calc
      ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2
        ≤ (Real.exp ((K : ℝ) * T) * ‖x‖) ^ 2 := hsq
      _ = Real.exp (2 * (K : ℝ) * T) * ‖x‖ ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hint := intervalIntegral.integral_mono_on hT
    ((continuous_norm_sq_flowOfLipschitz hv x).intervalIntegrable 0 T)
    (intervalIntegrable_const (μ := volume)) hpt
  rw [flowLyapunov]
  calc
    ∫ t in (0 : ℝ)..T, ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2
      ≤ ∫ _t in (0 : ℝ)..T, Real.exp (2 * (K : ℝ) * T) * ‖x‖ ^ 2 := hint
    _ = (T * Real.exp (2 * (K : ℝ) * T)) * ‖x‖ ^ 2 := by
        simp [mul_assoc, mul_left_comm]

/-- **Local Lipschitz continuity of `Optimization.flowLyapunov` on closed balls**: without assuming
`v 0 = 0`, `flowLyapunov v hv T` is Lipschitz on every `Metric.closedBall (0 : E) R` (`0 ≤ R`,
`0 ≤ T`). -/
theorem lipschitzOn_flowLyapunov (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzOnWith L (flowLyapunov v hv T) (Metric.closedBall 0 R) := by
  have h0_cont : Continuous (fun t : ℝ ↦ ‖TauCeti.flowOfLipschitz v hv t 0‖) :=
    (continuous_flowOfLipschitz_time hv 0).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image h0_cont.continuousOn
  let M : ℝ := Real.exp ((K : ℝ) * T) * R + max M₀ 0
  have hM_nn : 0 ≤ M := by positivity
  have hbd : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ t ∈ Icc (0 : ℝ) T,
      ‖TauCeti.flowOfLipschitz v hv t x‖ ≤ M := by
    intro x hx t ht
    have hx_norm : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
    have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hv t).dist_le_mul x 0
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, dist_zero_right, abs_of_nonneg ht.1] at hlip
    have hexp : Real.exp ((K : ℝ) * t) ≤ Real.exp ((K : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
    have h0 : ‖TauCeti.flowOfLipschitz v hv t 0‖ ≤ M₀ := hM₀ ⟨t, ht, rfl⟩
    calc
      ‖TauCeti.flowOfLipschitz v hv t x‖
        ≤ dist (TauCeti.flowOfLipschitz v hv t x) (TauCeti.flowOfLipschitz v hv t 0) +
            ‖TauCeti.flowOfLipschitz v hv t 0‖ := by
          rw [dist_eq_norm]; exact norm_le_norm_sub_add _ _
      _ ≤ M := by
          have h1 : dist (TauCeti.flowOfLipschitz v hv t x) (TauCeti.flowOfLipschitz v hv t 0) ≤
              Real.exp ((K : ℝ) * T) * R :=
            hlip.trans (mul_le_mul hexp hx_norm (norm_nonneg x) (Real.exp_pos _).le)
          linarith [le_max_left M₀ 0]
  let C : ℝ := T * (2 * M * Real.exp ((K : ℝ) * T))
  have hC_nn : 0 ≤ C := by positivity
  let L : ℝ≥0 := ⟨C, hC_nn⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [flowLyapunov, flowLyapunov, Real.dist_eq, ← intervalIntegral.integral_sub
    ((continuous_norm_sq_flowOfLipschitz hv x).intervalIntegrable 0 T)
    ((continuous_norm_sq_flowOfLipschitz hv y).intervalIntegrable 0 T)]
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      ‖‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2 - ‖TauCeti.flowOfLipschitz v hv t y‖ ^ 2‖ ≤
        (2 * M * Real.exp ((K : ℝ) * T)) * dist x y := by
    intro t ht
    have hxM := hbd x hx t ht
    have hyM := hbd y hy t ht
    have hdiff : |‖TauCeti.flowOfLipschitz v hv t x‖ - ‖TauCeti.flowOfLipschitz v hv t y‖| ≤
        Real.exp ((K : ℝ) * T) * dist x y := by
      have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hv t).dist_le_mul x y
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, abs_of_nonneg ht.1] at hlip
      have hexp : Real.exp ((K : ℝ) * t) ≤ Real.exp ((K : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
      calc
        |‖TauCeti.flowOfLipschitz v hv t x‖ - ‖TauCeti.flowOfLipschitz v hv t y‖|
          ≤ ‖TauCeti.flowOfLipschitz v hv t x - TauCeti.flowOfLipschitz v hv t y‖ :=
            abs_norm_sub_norm_le _ _
        _ ≤ Real.exp ((K : ℝ) * T) * dist x y := by
            rw [← dist_eq_norm]
            exact hlip.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      (‖TauCeti.flowOfLipschitz v hv t x‖ + ‖TauCeti.flowOfLipschitz v hv t y‖) *
          |‖TauCeti.flowOfLipschitz v hv t x‖ - ‖TauCeti.flowOfLipschitz v hv t y‖|
        ≤ (2 * M) * (Real.exp ((K : ℝ) * T) * dist x y) :=
          mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
      _ = (2 * M * Real.exp ((K : ℝ) * T)) * dist x y := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := T) (C := (2 * M * Real.exp ((K : ℝ) * T)) * dist x y)
    (fun t ht ↦ by
      rw [uIoc_of_le hT] at ht
      exact hpt t ⟨ht.1.le, ht.2⟩)
  change |(∫ t in (0 : ℝ)..T,
      ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2 - ‖TauCeti.flowOfLipschitz v hv t y‖ ^ 2)| ≤
    C * dist x y
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at hint
  calc
    |(∫ t in (0 : ℝ)..T,
        ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2 - ‖TauCeti.flowOfLipschitz v hv t y‖ ^ 2)|
      ≤ 2 * M * Real.exp ((K : ℝ) * T) * dist x y * T := hint
    _ = C * dist x y := by simp only [C]; ring

/-- `Optimization.flowLyapunov` is globally continuous on `E` for every `0 ≤ T`. -/
theorem continuous_flowLyapunov (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) {T : ℝ}
    (hT : 0 ≤ T) : Continuous (flowLyapunov v hv T) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨L, hL⟩ := lipschitzOn_flowLyapunov v hv hT (R := ‖x‖ + 1) (by positivity)
  refine hL.continuousOn.continuousAt ?_
  exact Metric.closedBall_mem_nhds_of_mem (by simp [dist_zero_right, lt_add_one ‖x‖])

/-- **Flow-shift representation of `Optimization.flowLyapunov`**:
`flowLyapunov v hv T (flowOfLipschitz v hv s x)` equals
`∫ u in s..(s + T), ‖flowOfLipschitz v hv u x‖ ^ 2`. -/
theorem flowLyapunov_flow (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (T s : ℝ) (x : E) :
    flowLyapunov v hv T (TauCeti.flowOfLipschitz v hv s x) =
      ∫ u in s..(s + T), ‖TauCeti.flowOfLipschitz v hv u x‖ ^ 2 := by
  rw [flowLyapunov]
  have hcongr : ∀ t : ℝ,
      ‖TauCeti.flowOfLipschitz v hv t (TauCeti.flowOfLipschitz v hv s x)‖ ^ 2 =
        ‖TauCeti.flowOfLipschitz v hv (t + s) x‖ ^ 2 := fun t ↦ by
    rw [← Flow.map_add]
  simp_rw [hcongr]
  simpa only [zero_add, add_comm T s] using
    intervalIntegral.integral_comp_add_right
      (fun u ↦ ‖TauCeti.flowOfLipschitz v hv u x‖ ^ 2) s (a := 0) (b := T)

/-- **Time derivative of `Optimization.flowLyapunov` along the flow**:
for all `T, s : ℝ` and `x : E`, `t ↦ flowLyapunov v hv T (flowOfLipschitz v hv t x)` has
derivative `‖flowOfLipschitz v hv (s + T) x‖ ^ 2 - ‖flowOfLipschitz v hv s x‖ ^ 2` at `s`. -/
theorem hasDerivAt_flowLyapunov (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (T s : ℝ)
    (x : E) :
    HasDerivAt (fun t ↦ flowLyapunov v hv T (TauCeti.flowOfLipschitz v hv t x))
      (‖TauCeti.flowOfLipschitz v hv (s + T) x‖ ^ 2 -
        ‖TauCeti.flowOfLipschitz v hv s x‖ ^ 2) s := by
  let g : ℝ → ℝ := fun u ↦ ‖TauCeti.flowOfLipschitz v hv u x‖ ^ 2
  have hg_cont : Continuous g := continuous_norm_sq_flowOfLipschitz hv x
  have hF : ∀ t : ℝ,
      flowLyapunov v hv T (TauCeti.flowOfLipschitz v hv t x) =
        (∫ u in (0 : ℝ)..(t + T), g u) - ∫ u in (0 : ℝ)..t, g u := fun t ↦ by
    rw [flowLyapunov_flow, intervalIntegral.integral_interval_sub_left
      (hg_cont.intervalIntegrable 0 (t + T)) (hg_cont.intervalIntegrable 0 t)]
  have h1 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..(t + T), g u) (g (s + T)) s := by
    have hbase : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, g u) (g (s + T)) (s + T) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (s + T))
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    simpa only [Function.comp_def, mul_one] using
      hbase.comp s ((hasDerivAt_id' s).add_const T)
  have h2 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall hF)

/-- **Continuous Kurzweil–Massera / Khalil converse Lyapunov theorem**:
if `v` is globally `K`-Lipschitz with `v 0 = 0` and the origin is exponentially stable on
`Set.univ`, there exist `δ₁ > 0`, a continuous locally Lipschitz function `V : E → ℝ`, and
constants `c₁, c₂, c₃ > 0` satisfying global quadratic bounds `c₁ * ‖x‖ ^ 2 ≤ V x ≤ c₂ * ‖x‖ ^ 2`
and uniform exponential dissipation `d ≤ -c₃ * ‖φ_s x‖ ^ 2` along trajectories starting in
`‖x‖ < δ₁`. -/
theorem exists_converse_lyapunov_of_expStable {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hv0 : v 0 = 0) (hstab : ODE.IsExpStableOn v Set.univ 0) :
    ∃ (δ₁ : ℝ) (V : E → ℝ) (c₁ c₂ c₃ : ℝ),
      0 < δ₁ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      Continuous V ∧
      (∀ R ≥ (0 : ℝ), ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.closedBall 0 R)) ∧
      (∀ x : E, c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2) ∧
      (∀ x : E, ‖x‖ < δ₁ → ∀ s ≥ (0 : ℝ), ∃ d : ℝ,
        HasDerivAt (fun t ↦ V (TauCeti.flowOfLipschitz v hv t x)) d s ∧
        d ≤ -c₃ * ‖TauCeti.flowOfLipschitz v hv s x‖ ^ 2) := by
  obtain ⟨δ₀, hδ₀, C, hC, c, hc, hbound⟩ := ODE.isExpStableOn_iff.mp hstab
  let T : ℝ := max 1 (Real.log (2 * C) / c)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ₁ : ℝ := δ₀ / max 1 C
  have hmax_pos : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ₁_pos : 0 < δ₁ := div_pos hδ₀ hmax_pos
  have hsol : ∀ y : E, ODE.IsGlobalForwardODESol v Set.univ y
      (fun t ↦ TauCeti.flowOfLipschitz v hv t y) := fun y ↦
    ⟨Flow.map_zero_apply _ _, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv y t).hasDerivWithinAt⟩
  have hdecayT : ∀ y : E, dist y 0 < δ₀ →
      ‖TauCeti.flowOfLipschitz v hv T y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
    intro y hy
    have hbd := hbound y (mem_univ y) hy (fun t ↦ TauCeti.flowOfLipschitz v hv t y) (hsol y) T
      hT_pos.le
    rw [dist_zero_right, dist_zero_right] at hbd
    have hlog : Real.log (2 * C) ≤ c * T := by
      have hle : Real.log (2 * C) / c ≤ T := le_max_right _ _
      exact (div_le_iff₀' hc).mp hle
    have hexp : Real.exp (-c * T) ≤ (2 * C)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 2 * C), ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      linarith
    calc
      ‖TauCeti.flowOfLipschitz v hv T y‖
        ≤ C * ‖y‖ * Real.exp (-c * T) := hbd
      _ ≤ C * ‖y‖ * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (1 / 2 : ℝ) * ‖y‖ := by field_simp [hC.ne']
  refine ⟨δ₁, flowLyapunov v hv T, T * Real.exp (-2 * (K : ℝ) * T),
    T * Real.exp (2 * (K : ℝ) * T), 3 / 4, hδ₁_pos, by positivity, by positivity, by norm_num,
    continuous_flowLyapunov v hv hT_pos.le,
    fun R hR ↦ lipschitzOn_flowLyapunov v hv hT_pos.le hR,
    fun x ↦ ⟨mul_sq_le_flowLyapunov hv hv0 hT_pos.le x,
      flowLyapunov_le_mul_sq hv hv0 hT_pos.le x⟩,
    fun x hx s hs ↦ ?_⟩
  refine ⟨‖TauCeti.flowOfLipschitz v hv (s + T) x‖ ^ 2 -
      ‖TauCeti.flowOfLipschitz v hv s x‖ ^ 2,
    hasDerivAt_flowLyapunov v hv T s x, ?_⟩
  have hx_lt : dist x 0 < δ₀ := by
    rw [dist_zero_right]
    have h1 : δ₁ ≤ δ₀ := div_le_self hδ₀.le (le_max_left 1 C)
    exact hx.trans_le h1
  have hs_lt : dist (TauCeti.flowOfLipschitz v hv s x) 0 < δ₀ := by
    have hbd := hbound x (mem_univ x) hx_lt (fun t ↦ TauCeti.flowOfLipschitz v hv t x)
      (hsol x) s hs
    rw [dist_zero_right, dist_zero_right] at hbd
    rw [dist_zero_right]
    have hexp : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hc, hs])
    have hCx : C * ‖x‖ < δ₀ := by
      have hCmax : C ≤ max 1 C := le_max_right 1 C
      calc
        C * ‖x‖ < C * δ₁ := mul_lt_mul_of_pos_left hx hC
        _ ≤ max 1 C * (δ₀ / max 1 C) := mul_le_mul_of_nonneg_right hCmax hδ₁_pos.le
        _ = δ₀ := mul_div_cancel₀ _ hmax_pos.ne'
    calc
      ‖TauCeti.flowOfLipschitz v hv s x‖
        ≤ C * ‖x‖ * Real.exp (-c * s) := hbd
      _ ≤ C * ‖x‖ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ < δ₀ := by simpa using hCx
  have hstep : ‖TauCeti.flowOfLipschitz v hv (s + T) x‖ ≤
      (1 / 2 : ℝ) * ‖TauCeti.flowOfLipschitz v hv s x‖ := by
    rw [add_comm, Flow.map_add]
    exact hdecayT _ hs_lt
  have hsq : ‖TauCeti.flowOfLipschitz v hv (s + T) x‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖TauCeti.flowOfLipschitz v hv s x‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hstep 2
    linarith [show ((1 / 2 : ℝ) * ‖TauCeti.flowOfLipschitz v hv s x‖) ^ 2 =
      (1 / 4 : ℝ) * ‖TauCeti.flowOfLipschitz v hv s x‖ ^ 2 by ring]
  linarith

end ContinuousFlow

section DiscreteConverse

/-- **Finite-horizon discrete sum Lyapunov functional**:
$V_N(x) := \sum_{k=0}^{N-1} \|F^k(x)\|^2$. -/
def discreteSumLyapunov {E : Type*} [SeminormedAddCommGroup E] (F : E → E) (N : ℕ)
    (x : E) : ℝ :=
  ∑ k ∈ Finset.range N, ‖F^[k] x‖ ^ 2

/-- Definitional equality for `Optimization.discreteSumLyapunov`. -/
theorem discreteSumLyapunov_def {E : Type*} [SeminormedAddCommGroup E] (F : E → E) (N : ℕ) :
    discreteSumLyapunov F N = fun x ↦ ∑ k ∈ Finset.range N, ‖F^[k] x‖ ^ 2 := by
  rfl

/-- At horizon `N = 0`, `Optimization.discreteSumLyapunov` vanishes everywhere. -/
@[simp, grind =]
theorem discreteSumLyapunov_zero {E : Type*} [SeminormedAddCommGroup E] (F : E → E) (x : E) :
    discreteSumLyapunov F 0 x = 0 := by
  simp [discreteSumLyapunov]

/-- `Optimization.discreteSumLyapunov` is nonnegative everywhere. -/
theorem discreteSumLyapunov_nonneg {E : Type*} [SeminormedAddCommGroup E] (F : E → E)
    (N : ℕ) (x : E) : 0 ≤ discreteSumLyapunov F N x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Telescoping one-step difference identity** for `Optimization.discreteSumLyapunov`:
`V_N (F x) - V_N x = ‖F^[N] x‖ ^ 2 - ‖x‖ ^ 2`. -/
theorem discreteSumLyapunov_succ_diff {E : Type*} [SeminormedAddCommGroup E] (F : E → E)
    (N : ℕ) (x : E) :
    discreteSumLyapunov F N (F x) - discreteSumLyapunov F N x = ‖F^[N] x‖ ^ 2 - ‖x‖ ^ 2 := by
  have hshift : ∑ k ∈ Finset.range N, ‖F^[k] (F x)‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖F^[k + 1] x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Function.iterate_succ_apply]
  have hadd : (∑ k ∈ Finset.range N, ‖F^[k + 1] x‖ ^ 2) + ‖x‖ ^ 2 =
      (∑ k ∈ Finset.range N, ‖F^[k] x‖ ^ 2) + ‖F^[N] x‖ ^ 2 := by
    have hsplit : ∑ k ∈ Finset.range (N + 1), ‖F^[k] x‖ ^ 2 =
        (∑ k ∈ Finset.range N, ‖F^[k + 1] x‖ ^ 2) + ‖F^[0] x‖ ^ 2 :=
      Finset.sum_range_succ' (fun k ↦ ‖F^[k] x‖ ^ 2) N
    rw [Finset.sum_range_succ] at hsplit
    simp only [Function.iterate_zero, id_eq] at hsplit
    linarith
  rw [discreteSumLyapunov, discreteSumLyapunov, hshift]
  linarith

/-- **Nonlinear discrete-time converse Lyapunov theorem**: if `F` decays exponentially in norm on
`‖x‖ < δ₀`, then `discreteSumLyapunov F N` (for sufficiently large `N ≥ 1`) satisfies local
quadratic sandwich and strict quadratic one-step decrease on `‖x‖ < δ₁`. -/
theorem exists_discrete_converse_lyapunov_of_expStable {E : Type*} [SeminormedAddCommGroup E]
    {F : E → E}
    (hexp : ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x : E, ‖x‖ < δ₀ → ∀ k : ℕ, ‖F^[k] x‖ ≤ C * γ ^ k * ‖x‖) :
    ∃ (V : E → ℝ) (δ₁ c₁ c₂ c₃ : ℝ),
      0 < δ₁ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ x : E, ‖x‖ < δ₁ →
        c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2 ∧ V (F x) - V x ≤ -c₃ * ‖x‖ ^ 2 := by
  obtain ⟨δ₀, hδ₀, C, hC, γ, hγ, hbound⟩ := hexp
  have hlim : Tendsto (fun k : ℕ ↦ C * γ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 2 : ℝ) (by norm_num)
  let N : ℕ := max 1 N₀
  have hN_pos : 1 ≤ N := le_max_left 1 N₀
  have hN_le : C * γ ^ N ≤ 1 / 2 := by
    have hdist := hN₀ N (le_max_right 1 N₀)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC.le (pow_nonneg hγ.1.le N))] at hdist
    exact hdist.le
  refine ⟨discreteSumLyapunov F N, δ₀, 1, (N : ℝ) * C ^ 2, 3 / 4,
    hδ₀, zero_lt_one, by positivity, by norm_num, fun x hx ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN_pos
    have h0 := Finset.single_le_sum (f := fun k ↦ ‖F^[k] x‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) hmem
    simpa [discreteSumLyapunov] using h0
  · have hterm : ∀ k ∈ Finset.range N, ‖F^[k] x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := fun k _ ↦ by
      have hk := hbound x hx k
      have hγ_le : γ ^ k ≤ 1 := pow_le_one₀ hγ.1.le hγ.2.le
      have h1 : ‖F^[k] x‖ ≤ C * ‖x‖ := by
        calc
          ‖F^[k] x‖ ≤ C * γ ^ k * ‖x‖ := hk
          _ ≤ C * 1 * ‖x‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hγ_le hC.le) (norm_nonneg x)
          _ = C * ‖x‖ := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using hsq
    calc
      discreteSumLyapunov F N x
        ≤ ∑ _k ∈ Finset.range N, C ^ 2 * ‖x‖ ^ 2 := Finset.sum_le_sum hterm
      _ = ((N : ℝ) * C ^ 2) * ‖x‖ ^ 2 := by simp [Finset.sum_const, mul_assoc]
  · rw [discreteSumLyapunov_succ_diff]
    have hN := hbound x hx N
    have hstep : ‖F^[N] x‖ ≤ (1 / 2 : ℝ) * ‖x‖ :=
      hN.trans (mul_le_mul_of_nonneg_right hN_le (norm_nonneg x))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hstep 2
    linarith [show ((1 / 2 : ℝ) * ‖x‖) ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 by ring]

/-- **Schur-stable matrix Stein converse Lyapunov realization**: if `A : Matrix n n ℝ` is Schur
stable, then `P := Matrix.steinSeries A 1` is symmetric positive definite, uniformly equivalent to
the Euclidean dot product, and satisfies `(A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ x) = -(x ⬝ᵥ x)`
with exponential contraction ratio `1 - c₃`. -/
theorem exists_discrete_converse_lyapunov_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    ∃ (P : Matrix n n ℝ) (c₁ c₂ c₃ : ℝ),
      P.PosDef ∧ P.IsSymm ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ x : n → ℝ,
        c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧
        x ⬝ᵥ (P *ᵥ x) ≤ c₂ * (x ⬝ᵥ x) ∧
        (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ x) = -(x ⬝ᵥ x) ∧
        (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ x) ≤ -c₃ * (x ⬝ᵥ (P *ᵥ x)) := by
  let P : Matrix n n ℝ := Matrix.steinSeries A 1
  have hP_pos : P.PosDef := hA.posDef_steinSeries Matrix.PosDef.one
  have hP_symm : P.IsSymm := hA.isSymm_steinSeries Matrix.isSymm_one
  have hnorm_sq : ∀ x : n → ℝ,
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := fun x ↦ by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  obtain ⟨c₁, c₂, hc₁, hc₂, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP_pos
  refine ⟨P, c₁, c₂, 1 / c₂, hP_pos, hP_symm, hc₁, hc₂, div_pos zero_lt_one hc₂, fun x ↦ ?_⟩
  have hlo : c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).1
  have hhi : x ⬝ᵥ (P *ᵥ x) ≤ c₂ * (x ⬝ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).2
  have hdiff : (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ x) = -(x ⬝ᵥ x) := by
    have hstein := Matrix.dotProduct_steinLinearMap_mulVec A P x
    rw [hA.steinLinearMap_steinSeries 1, Matrix.one_mulVec] at hstein
    linarith
  have hratio : -(x ⬝ᵥ x) ≤ -(1 / c₂) * (x ⬝ᵥ (P *ᵥ x)) := by
    have hdiv : (1 / c₂) * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ x := by
      have hmul := mul_le_mul_of_nonneg_left hhi (div_nonneg zero_le_one hc₂.le)
      have hcancel : (1 / c₂) * (c₂ * (x ⬝ᵥ x)) = x ⬝ᵥ x := by field_simp [hc₂.ne']
      linarith
    linarith
  exact ⟨hlo, hhi, hdiff, hdiff ▸ hratio⟩

end DiscreteConverse

end ConverseLyapunov

/-! ## 2. LaSalle Invariance and Barbalat Lyapunov Dissipation Bridges -/

section LasalleAndBarbalat

/-- **LaSalle invariance principle for global forward ODE solutions**: bridges
`ODE.IsGlobalForwardODESol v Set.univ x₀ x` (with one-sided derivative at `0`) to
`ODE.tendsto_of_lasalle` by shifting `t ↦ x (t + 1)` and restricting the compact sublevel. -/
theorem tendsto_lasalle_of_lyapunov_dissipation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {x : ℝ → E} {V W : E → ℝ} {vd : ℝ → ℝ} {x₀ eqPt : E}
    (hv : Continuous v) (hx : ODE.IsGlobalForwardODESol v Set.univ x₀ x)
    (hV : Continuous V) (hK : IsCompact {y : E | V y ≤ V x₀})
    (hW : Continuous W) (hW_nn : ∀ y : E, 0 ≤ W y)
    (hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (V ∘ x) (vd t) (Set.Ici t) t)
    (hVd_le : ∀ t ≥ (0 : ℝ), vd t ≤ -W (x t))
    (hinv : ∀ z : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ (z 0) z →
      (∀ t ≥ (0 : ℝ), z t ∈ {y : E | V y ≤ V x₀ ∧ W y = 0}) → ∀ t ≥ (0 : ℝ), z t = eqPt) :
    Tendsto x atTop (𝓝 eqPt) := by
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    hV.continuousOn.comp hx.continuousOn (mapsTo_univ _ _)
  have hanti : AntitoneOn (V ∘ x) (Ici 0) := fun s hs t _ hst ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hVx_cont.mono fun _ hr ↦ hs.trans hr) (fun r hr ↦ hVd r (hs.trans hr))
      (fun r hr ↦ by simpa using (hVd_le r (hs.trans hr)).trans (neg_nonpos.mpr (hW_nn _)))
      hst
  let y : ℝ → E := fun t ↦ x (t + 1)
  have hy_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt y (v (y t)) t := fun t ht ↦ by
    have ht1 : 0 < t + 1 := by linarith
    have hbase := hx.hasDerivAt ht1
    simpa only [y, Function.comp_def, one_smul] using
      hbase.scomp t ((hasDerivAt_id' t).add_const 1)
  have hy0_le : V (y 0) ≤ V x₀ := by
    have h1 := hanti le_rfl (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one
    simpa [y, hx.apply_zero] using h1
  have hKy : IsCompact {z : E | V z ≤ V (y 0)} :=
    hK.of_isClosed_subset (isClosed_le hV continuous_const) fun z hz ↦ le_trans hz hy0_le
  have hy_Vd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (V ∘ y) (vd (t + 1)) (Ici t) t := fun t ht ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ u + 1) (Ici t) (Ici (t + 1)) :=
      fun _ hu ↦ by simpa using add_le_add_right (mem_Ici.mp hu) 1
    have hbase := hVd (t + 1) (by linarith)
    simpa only [Function.comp_def, y, one_smul] using
      hbase.scomp t ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt hmaps
  have hy_lim : Tendsto y atTop (𝓝 eqPt) :=
    ODE.tendsto_of_lasalle hv hy_deriv hV hKy hW hW_nn hy_Vd
      (fun t ht ↦ hVd_le (t + 1) (by linarith)) fun z hz_deriv hz_in t ht ↦ by
        have hz_sol : ODE.IsGlobalForwardODESol v Set.univ (z 0) z :=
          ⟨rfl, fun _ _ ↦ mem_univ _,
            fun s hs ↦ (hz_deriv s hs).hasDerivWithinAt⟩
        exact hinv z hz_sol (fun s hs ↦ ⟨(hz_in s hs).1.trans hy0_le, (hz_in s hs).2⟩) t ht
  exact (hy_lim.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).congr fun t ↦ by
    simp [y]

/-- **LaSalle asymptotic stability theorem**: if `V` is continuous and positive definite at `eqPt`
with compact sublevel `{y | V y ≤ r₀}` (`0 < r₀`), decreases with dissipation `vd t ≤ -W (x t) ≤ 0`
along global forward solutions, and no global forward solution other than the constant equilibrium
remains inside `{y | V y ≤ r₀ ∧ W y = 0}`, then `eqPt` is asymptotically stable on `Set.univ`. -/
theorem isAsympStableOn_of_lasalle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {V W : E → ℝ} {eqPt : E} {r₀ : ℝ} (hr₀ : 0 < r₀) (hv : Continuous v)
    (hV_cont : Continuous V) (hV_eq : V eqPt = 0) (hV_pos : ∀ y : E, y ≠ eqPt → 0 < V y)
    (hK : IsCompact {y : E | V y ≤ r₀}) (hW_cont : Continuous W) (hW_nn : ∀ y : E, 0 ≤ W y)
    (hVd : ∀ x₀ : E, ∀ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x →
      ∃ vd : ℝ → ℝ, ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt (V ∘ x) (vd t) (Set.Ici t) t ∧ vd t ≤ -W (x t))
    (hinv : ∀ z : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ (z 0) z →
      (∀ t ≥ (0 : ℝ), z t ∈ {y : E | V y ≤ r₀ ∧ W y = 0}) → ∀ t ≥ (0 : ℝ), z t = eqPt) :
    ODE.IsAsympStableOn v Set.univ eqPt := by
  refine ODE.isAsympStableOn_iff.mpr ⟨ODE.isLyapunovStableOn_iff.mpr fun ε hε ↦ ?_, ?_⟩
  · let S : Set E := {y : E | V y ≤ r₀ ∧ ε ≤ dist y eqPt}
    have hS_compact : IsCompact S :=
      hK.inter_right (isClosed_le continuous_const (continuous_dist.comp (continuous_id.prodMk
        continuous_const)))
    by_cases hSne : S.Nonempty
    · obtain ⟨y_min, hy_min, hmin⟩ := hS_compact.exists_isMinOn hSne hV_cont.continuousOn
      have hy_ne : y_min ≠ eqPt := fun h ↦ by
        have := hy_min.2
        rw [h, dist_self] at this
        linarith
      let r₁ : ℝ := min r₀ (V y_min)
      have hr₁_pos : 0 < r₁ := lt_min hr₀ (hV_pos y_min hy_ne)
      have hopen : IsOpen {y : E | V y < r₁} := isOpen_lt hV_cont continuous_const
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen eqPt (by simp [hV_eq, hr₁_pos])
      refine ⟨δ, hδ, fun x₀ _ hx₀ x hx t ht ↦ ?_⟩
      obtain ⟨vd, hvd⟩ := hVd x₀ x hx
      have hVx₀ : V (x 0) < r₁ := by rw [hx.apply_zero]; exact hball hx₀
      have hsub := ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
        (V := V ∘ x) (V' := vd) (a := 0) (B := r₁)
        (hV_cont.continuousOn.comp hx.continuousOn (mapsTo_univ _ _))
        (fun s hs ↦ (hvd s hs).1) hVx₀
        (fun s hs _ ↦ (hvd s hs).2.trans (neg_nonpos.mpr (hW_nn _)))
      have hVt : V (x t) < r₁ := hsub.1 t ht
      by_contra! hnot
      have hxt_S : x t ∈ S := ⟨hVt.le.trans (min_le_left _ _), hnot⟩
      exact not_lt_of_ge (hmin hxt_S) (hVt.trans_le (min_le_right _ _))
    · have hopen : IsOpen {y : E | V y < r₀} := isOpen_lt hV_cont continuous_const
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen eqPt (by simp [hV_eq, hr₀])
      refine ⟨δ, hδ, fun x₀ _ hx₀ x hx t ht ↦ ?_⟩
      obtain ⟨vd, hvd⟩ := hVd x₀ x hx
      have hVx₀ : V (x 0) < r₀ := by rw [hx.apply_zero]; exact hball hx₀
      have hsub := ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
        (V := V ∘ x) (V' := vd) (a := 0) (B := r₀)
        (hV_cont.continuousOn.comp hx.continuousOn (mapsTo_univ _ _))
        (fun s hs ↦ (hvd s hs).1) hVx₀
        (fun s hs _ ↦ (hvd s hs).2.trans (neg_nonpos.mpr (hW_nn _)))
      have hVt : V (x t) < r₀ := hsub.1 t ht
      by_contra! hnot
      exact hSne ⟨x t, ⟨hVt.le, hnot⟩⟩
  · have hopen : IsOpen {y : E | V y < r₀} := isOpen_lt hV_cont continuous_const
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hopen eqPt (by simp [hV_eq, hr₀])
    refine ⟨δ₀, hδ₀, fun x₀ _ hx₀ x hx ↦ ?_⟩
    obtain ⟨vd, hvd⟩ := hVd x₀ x hx
    have hVx₀ : V x₀ < r₀ := hball hx₀
    have hK₀ : IsCompact {y : E | V y ≤ V x₀} :=
      hK.of_isClosed_subset (isClosed_le hV_cont continuous_const) fun y hy ↦ hy.trans hVx₀.le
    exact tendsto_lasalle_of_lyapunov_dissipation hv hx hV_cont hK₀ hW_cont hW_nn
      (fun t ht ↦ (hvd t ht).1) (fun t ht ↦ (hvd t ht).2)
      fun z hz_sol hz_in t ht ↦ hinv z hz_sol (fun s hs ↦
        ⟨(hz_in s hs).1.trans hVx₀.le, (hz_in s hs).2⟩) t ht

/-- **Non-autonomous Barbalat Lyapunov dissipation bridge**: if `V ≥ 0` is continuous on `[0, ∞)`
with `HasDerivWithinAt V (V' t) (Ici t) t` and `V' t ≤ -W t ≤ 0`, where `W` is uniformly
continuous on `[0, ∞)`, then `W` is integrable on `[0, ∞)` and `W t → 0` as `t → +∞`. -/
theorem tendsto_barbalat_lyapunov_dissipation {V V' W : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ici 0)) (hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt V (V' t) (Set.Ici t) t)
    (hW_uc : UniformContinuousOn W (Set.Ici 0)) (hW_nn : ∀ t ≥ (0 : ℝ), 0 ≤ W t)
    (hVd_le : ∀ t ≥ (0 : ℝ), V' t ≤ -W t) :
    IntegrableOn W (Set.Ici 0) volume ∧ Tendsto W atTop (𝓝 0) := by
  have hW_cont : ContinuousOn W (Ici 0) := hW_uc.continuousOn
  let Wt : ℝ → ℝ := fun t ↦ W (max 0 t)
  have hWt_cont : Continuous Wt :=
    hW_cont.comp_continuous (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t
  have hWt_eq : ∀ t ≥ (0 : ℝ), Wt t = W t := fun t ht ↦ by simp [Wt, max_eq_right ht]
  let F : ℝ → ℝ := fun t ↦ V t + ∫ s in (0 : ℝ)..t, Wt s
  have hprim_cont : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Wt s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hWt_cont.intervalIntegrable a b) 0
  have hF_cont : ContinuousOn F (Ici 0) := hV_cont.add hprim_cont.continuousOn
  have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt F (V' t + W t) (Ici t) t := by
    intro t ht
    have hprim_d : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Wt s) (Wt t) t :=
      intervalIntegral.integral_hasDerivAt_right (hWt_cont.intervalIntegrable 0 t)
        (hWt_cont.stronglyMeasurableAtFilter _ _) hWt_cont.continuousAt
    rw [hWt_eq t ht] at hprim_d
    exact (hVd t ht).add hprim_d.hasDerivWithinAt
  have hF_le : ∀ T ≥ (0 : ℝ), F T ≤ F 0 := fun T hT ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hF_cont hF_deriv
      (fun t ht ↦ by have := hVd_le t ht; linarith) hT
  have hInt_bd : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, W s ≤ V 0 := fun T hT ↦ by
    have hcongr : ∫ s in (0 : ℝ)..T, W s = ∫ s in (0 : ℝ)..T, Wt s := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hT] at hs
      exact (hWt_eq s hs.1.le).symm
    have hFT := hF_le T hT
    simp only [F, intervalIntegral.integral_same, add_zero] at hFT
    have hVT := hV_nn T hT
    linarith [hcongr]
  have hW_int_Ioi : IntegrableOn W (Ioi (0 : ℝ)) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V 0) 0 (fun n : ℕ ↦ ?_)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n : ℕ ↦ ?_)
    · exact ((hW_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have hcongr : ∫ s in (0 : ℝ)..(n : ℝ), ‖W s‖ = ∫ s in (0 : ℝ)..(n : ℝ), W s := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le (Nat.cast_nonneg n)] at hs
        rw [Real.norm_of_nonneg (hW_nn s hs.1.le)]
      rw [hcongr]
      exact hInt_bd (n : ℝ) (Nat.cast_nonneg n)
  have hW_int : IntegrableOn W (Ici (0 : ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hW_int_Ioi
  exact ⟨hW_int, ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hW_int hW_uc⟩

end LasalleAndBarbalat

/-! ## 3. Integral Input-to-State Stability (iISS) -/

section IntegralISS

section Definitions

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **forward controlled ODE solution** of
$\dot{x}(t) = f(x(t), u(t))$ on `[0, ∞)` starting at `x₀` if `x 0 = x₀` and
`HasDerivWithinAt x (f (x t) (u t)) (Set.Ici 0) t` for every `t ≥ 0`. -/
def IsControlledODESol (f : E → U → E) (x₀ : E) (u : ℝ → U) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t) (u t)) (Set.Ici 0) t

/-- Definitional equality for `Optimization.IsControlledODESol`. -/
theorem isControlledODESol_def (f : E → U → E) (x₀ : E) (u : ℝ → U) (x : ℝ → E) :
    IsControlledODESol f x₀ u x =
      (x 0 = x₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t) (u t)) (Set.Ici 0) t) := by
  rfl

/-- Equivalence characterization of `Optimization.IsControlledODESol`. -/
@[simp, grind =]
theorem isControlledODESol_iff {f : E → U → E} {x₀ : E} {u : ℝ → U} {x : ℝ → E} :
    IsControlledODESol f x₀ u x ↔
      x 0 = x₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t) (u t)) (Set.Ici 0) t := by
  rfl

namespace IsControlledODESol

variable {f : E → U → E} {x₀ : E} {u : ℝ → U} {x : ℝ → E}

/-- Initial condition satisfied by a controlled ODE solution at `t = 0`. -/
theorem apply_zero (hx : IsControlledODESol f x₀ u x) : x 0 = x₀ := hx.1

/-- Forward within-derivative of a controlled ODE solution on `[0, ∞)` at any `t ≥ 0`. -/
theorem hasDerivWithinAt (hx : IsControlledODESol f x₀ u x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (f (x t) (u t)) (Set.Ici 0) t := hx.2 t ht

/-- Continuity of a controlled ODE solution on `[0, ∞)`. -/
theorem continuousOn (hx : IsControlledODESol f x₀ u x) : ContinuousOn x (Set.Ici 0) :=
  fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

/-- Classical two-sided derivative of a controlled ODE solution at any `t > 0`. -/
theorem hasDerivAt (hx : IsControlledODESol f x₀ u x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (f (x t) (u t)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

end IsControlledODESol

variable [SeminormedAddCommGroup U]

/-- **Integral input-to-state stability (iISS)** for $\dot{x} = f(x, u)$:
there exist $\alpha \in \mathcal{K}_\infty$, $\beta \in \mathcal{KL}$, and $\gamma \in \mathcal{K}$
such that every controlled solution with $\gamma(\|u\|) \in L^1([0, t])$ satisfies
$\alpha(\|x(t)\|) \le \beta(\|x_0\|, t) + \int_0^t \gamma(\|u(s)\|)\,ds$. -/
def IsIntegralISS (f : E → U → E) : Prop :=
  ∃ (α : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
    ODE.IsClassKInf α ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : E) (u : ℝ → U) (x : ℝ → E), IsControlledODESol f x₀ u x →
        ∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ γ ‖u s‖) volume 0 t →
          α ‖x t‖ ≤ β ‖x₀‖ t + ∫ s in (0 : ℝ)..t, γ ‖u s‖

/-- Definitional equality for `Optimization.IsIntegralISS`. -/
theorem isIntegralISS_def (f : E → U → E) :
    IsIntegralISS f =
      (∃ (α : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        ODE.IsClassKInf α ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ (x₀ : E) (u : ℝ → U) (x : ℝ → E), IsControlledODESol f x₀ u x →
            ∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ γ ‖u s‖) volume 0 t →
              α ‖x t‖ ≤ β ‖x₀‖ t + ∫ s in (0 : ℝ)..t, γ ‖u s‖) := by
  rfl

/-- Equivalence characterization of `Optimization.IsIntegralISS`. -/
@[simp, grind =]
theorem isIntegralISS_iff {f : E → U → E} :
    IsIntegralISS f ↔
      ∃ (α : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        ODE.IsClassKInf α ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ (x₀ : E) (u : ℝ → U) (x : ℝ → E), IsControlledODESol f x₀ u x →
            ∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ γ ‖u s‖) volume 0 t →
              α ‖x t‖ ≤ β ‖x₀‖ t + ∫ s in (0 : ℝ)..t, γ ‖u s‖ := by
  rfl

/-- **Integral ISS-Lyapunov function**: $V$ is Fréchet differentiable with derivative `dV`,
sandwiched between $\mathcal{K}_\infty$ bounds $\alpha_1(\|x\|) \le V(x) \le \alpha_2(\|x\|)$, and
satisfies $dV_x(f(x, u)) \le -\alpha_3(\|x\|) + \sigma(\|u\|)$ with
$\alpha_3, \sigma \in \mathcal{K}$. -/
def IsIntegralISSLyapunov (f : E → U → E) (V : E → ℝ) (dV : E → E →L[ℝ] ℝ) : Prop :=
  (∀ x : E, HasFDerivAt V (dV x) x) ∧
    ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK α₃ ∧ ODE.IsClassK σ ∧
        (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
        ∀ (x : E) (u : U), dV x (f x u) ≤ -α₃ ‖x‖ + σ ‖u‖

/-- Definitional equality for `Optimization.IsIntegralISSLyapunov`. -/
theorem isIntegralISSLyapunov_def (f : E → U → E) (V : E → ℝ) (dV : E → E →L[ℝ] ℝ) :
    IsIntegralISSLyapunov f V dV =
      ((∀ x : E, HasFDerivAt V (dV x) x) ∧
        ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK α₃ ∧ ODE.IsClassK σ ∧
            (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
            ∀ (x : E) (u : U), dV x (f x u) ≤ -α₃ ‖x‖ + σ ‖u‖) := by
  rfl

/-- Equivalence characterization of `Optimization.IsIntegralISSLyapunov`. -/
@[simp, grind =]
theorem isIntegralISSLyapunov_iff {f : E → U → E} {V : E → ℝ} {dV : E → E →L[ℝ] ℝ} :
    IsIntegralISSLyapunov f V dV ↔
      (∀ x : E, HasFDerivAt V (dV x) x) ∧
        ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK α₃ ∧ ODE.IsClassK σ ∧
            (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
            ∀ (x : E) (u : U), dV x (f x u) ≤ -α₃ ‖x‖ + σ ‖u‖ := by
  rfl

/-- **ISS-Lyapunov function** in dissipation form: same as
`Optimization.IsIntegralISSLyapunov` except $\alpha_3 \in \mathcal{K}_\infty$. -/
def IsISSLyapunovSystem (f : E → U → E) (V : E → ℝ) (dV : E → E →L[ℝ] ℝ) : Prop :=
  (∀ x : E, HasFDerivAt V (dV x) x) ∧
    ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
        (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
        ∀ (x : E) (u : U), dV x (f x u) ≤ -α₃ ‖x‖ + σ ‖u‖

/-- Definitional equality for `Optimization.IsISSLyapunovSystem`. -/
theorem isISSLyapunovSystem_def (f : E → U → E) (V : E → ℝ) (dV : E → E →L[ℝ] ℝ) :
    IsISSLyapunovSystem f V dV =
      ((∀ x : E, HasFDerivAt V (dV x) x) ∧
        ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
            (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
            ∀ (x : E) (u : U), dV x (f x u) ≤ -α₃ ‖x‖ + σ ‖u‖) := by
  rfl

/-- Equivalence characterization of `Optimization.IsISSLyapunovSystem`. -/
@[simp, grind =]
theorem isISSLyapunovSystem_iff {f : E → U → E} {V : E → ℝ} {dV : E → E →L[ℝ] ℝ} :
    IsISSLyapunovSystem f V dV ↔
      (∀ x : E, HasFDerivAt V (dV x) x) ∧
        ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
            (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
            ∀ (x : E) (u : U), dV x (f x u) ≤ -α₃ ‖x‖ + σ ‖u‖ := by
  rfl

/-- Every ISS-Lyapunov system is an integral ISS-Lyapunov system. -/
theorem IsISSLyapunovSystem.to_isIntegralISSLyapunov {f : E → U → E} {V : E → ℝ}
    {dV : E → E →L[ℝ] ℝ} (h : IsISSLyapunovSystem f V dV) :
    IsIntegralISSLyapunov f V dV := by
  obtain ⟨hdV, α₁, α₂, α₃, σ, hα₁, hα₂, hα₃, hσ, hbd, hdiss⟩ :=
    isISSLyapunovSystem_iff.mp h
  exact isIntegralISSLyapunov_iff.mpr ⟨hdV, α₁, α₂, α₃, σ, hα₁, hα₂, hα₃.isClassK, hσ, hbd, hdiss⟩

end Definitions

section LyapunovToIISS

private lemma isClassKInf_add_max_mul {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) (t : ℝ) :
    ODE.IsClassKInf (fun r : ℝ ↦ r + max t 0 * ρ (r / 2)) := by
  have hhalf : ContinuousOn (fun r : ℝ ↦ r / 2) (Ici 0) := continuousOn_id.div_const 2
  have hcomp : ContinuousOn (fun r : ℝ ↦ ρ (r / 2)) (Ici 0) :=
    hρ.continuousOn.comp hhalf fun _ hr ↦ div_nonneg hr (by norm_num)
  refine ⟨⟨continuousOn_id.add (continuousOn_const.mul hcomp), ?_, ?_⟩, ?_⟩
  · simp [hρ.map_zero]
  · intro a ha b hb hab
    have hle : ρ (a / 2) ≤ ρ (b / 2) :=
      hρ.monotoneOn (div_nonneg ha (by norm_num)) (div_nonneg hb (by norm_num))
        (div_le_div_of_nonneg_right hab.le (by norm_num))
    have hmul : max t 0 * ρ (a / 2) ≤ max t 0 * ρ (b / 2) :=
      mul_le_mul_of_nonneg_left hle (le_max_right t 0)
    linarith
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hnn : 0 ≤ max t 0 * ρ (r / 2) :=
      mul_nonneg (le_max_right t 0) (hρ.nonneg (div_nonneg hr (by norm_num)))
    dsimp only [id_eq]
    linarith

/-- **Angeli–Sontag–Wang Lyapunov characterization of iISS**: every system admitting an integral
ISS-Lyapunov function satisfies `Optimization.IsIntegralISS`, even when `α₃ ∈ IsClassK` is bounded
and without requiring boundedness or continuity of the control `u`. -/
theorem isIntegralISS_of_isIntegralISSLyapunov {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup U] {f : E → U → E} {V : E → ℝ}
    {dV : E → E →L[ℝ] ℝ} (hV : IsIntegralISSLyapunov f V dV) :
    IsIntegralISS f := by
  obtain ⟨hdV, α₁, α₂, α₃, σ, hα₁, hα₂, hα₃, hσ, hbd, hdiss⟩ :=
    isIntegralISSLyapunov_iff.mp hV
  have hV_cont : Continuous V :=
    continuous_iff_continuousAt.mpr fun x ↦ (hdV x).continuousAt
  let ρ : ℝ → ℝ := fun r ↦ min (α₃ (ODE.classKInfInv α₂ r)) r
  have hρ : ODE.IsClassK ρ :=
    (hα₃.comp (ODE.isClassKInf_classKInfInv hα₂).isClassK).min ODE.isClassK_id
  let Φ : ℝ → ℝ → ℝ := fun t r ↦ r + max t 0 * ρ (r / 2)
  have hΦ : ∀ t : ℝ, ODE.IsClassKInf (Φ t) := fun t ↦ isClassKInf_add_max_mul hρ t
  let β : ℝ → ℝ → ℝ := fun r t ↦ ODE.classKInfInv (Φ t) (2 * α₂ r)
  let γ : ℝ → ℝ := fun r ↦ 2 * σ r
  have hβ : ODE.IsClassKL β := by
    refine ⟨fun t _ ↦ (ODE.isClassKInf_classKInfInv (hΦ t)).isClassK.comp
      (hα₂.isClassK.const_mul two_pos), fun r hr ↦ ⟨?_, ?_⟩⟩
    · intro t₁ ht₁ t₂ ht₂ hle
      have h2r : 0 ≤ 2 * α₂ r := mul_nonneg two_pos.le (hα₂.isClassK.nonneg hr)
      have hy₂_nn : 0 ≤ β r t₂ := ODE.classKInfInv_nonneg (hΦ t₂) (2 * α₂ r)
      have hy₁_nn : 0 ≤ β r t₁ := ODE.classKInfInv_nonneg (hΦ t₁) (2 * α₂ r)
      have heq : Φ t₁ (β r t₁) = Φ t₂ (β r t₂) := by
        rw [ODE.apply_classKInfInv (hΦ t₁) h2r, ODE.apply_classKInfInv (hΦ t₂) h2r]
      have hΦ_le : Φ t₁ (β r t₂) ≤ Φ t₂ (β r t₂) := by
        dsimp only [Φ]
        have hmax : max t₁ 0 ≤ max t₂ 0 := max_le_max hle le_rfl
        have hρ_nn : 0 ≤ ρ (β r t₂ / 2) := hρ.nonneg (div_nonneg hy₂_nn (by norm_num))
        nlinarith
      exact (hΦ t₁).isClassK.le_of_apply_le hy₂_nn hy₁_nn (hΦ_le.trans_eq heq.symm)
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have hρε : 0 < ρ (ε / 2) := hρ.pos (half_pos hε)
      refine ⟨max 1 (2 * α₂ r / ρ (ε / 2) + 1), fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
      have ht_big : 2 * α₂ r / ρ (ε / 2) < t :=
        lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans ht)
      have hmul_big : 2 * α₂ r < t * ρ (ε / 2) := (div_lt_iff₀ hρε).mp ht_big
      have h2r : 0 ≤ 2 * α₂ r := mul_nonneg two_pos.le (hα₂.isClassK.nonneg hr)
      have hnn : 0 ≤ β r t := ODE.classKInfInv_nonneg (hΦ t) (2 * α₂ r)
      have hlt : β r t < ε := by
        by_contra! hge
        have hρ_ge : ρ (ε / 2) ≤ ρ (β r t / 2) :=
          hρ.monotoneOn (half_pos hε).le (div_nonneg hnn (by norm_num)) (by linarith)
        have heq : Φ t (β r t) = 2 * α₂ r := ODE.apply_classKInfInv (hΦ t) h2r
        have hbig : 2 * α₂ r < Φ t (β r t) := by
          dsimp only [Φ]
          rw [max_eq_left ht_pos.le]
          nlinarith
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      exact hlt
  refine isIntegralISS_iff.mpr ⟨α₁, β, γ, hα₁, hβ, hσ.const_mul two_pos,
    fun x₀ u x hx t ht hu_int ↦ ?_⟩
  have hσ_int : IntervalIntegrable (fun s ↦ σ ‖u s‖) volume 0 t := by
    have hhalf : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * γ ‖u s‖) volume 0 t :=
      IntervalIntegrable.const_mul hu_int (1 / 2 : ℝ)
    exact IntervalIntegrable.congr (fun s _ ↦ by simp only [γ]; ring) hhalf
  have hσ_int_Icc : IntegrableOn (fun s ↦ σ ‖u s‖) (Icc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht (f := fun s ↦ σ ‖u s‖)
      eNorm_ne_top).mp hσ_int
  let E_int : ℝ := ∫ s in (0 : ℝ)..t, σ ‖u s‖
  have hE_nn : 0 ≤ E_int :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ hσ.nonneg (norm_nonneg (u s))
  have hγ_eq : ∫ s in (0 : ℝ)..t, γ ‖u s‖ = 2 * E_int := by
    simp only [γ, E_int, intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun s ↦ V (x s)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hV_cont.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
  have hg_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt g (dV (x s) (f (x s) (u s))) (Ioi s) s := fun s hs ↦
    ((hdV (x s)).comp_hasDerivAt s (hx.hasDerivAt hs.1)).hasDerivWithinAt
  have hne : (Icc (0 : ℝ) t).Nonempty := ⟨0, le_rfl, ht⟩
  obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  let m : ℝ := g s₀
  have hm_le : ∀ s ∈ Icc (0 : ℝ) t, m ≤ g s := fun s hs ↦ hs₀_min hs
  have hm_nn : 0 ≤ m := (hα₁.isClassK.nonneg (norm_nonneg (x s₀))).trans (hbd (x s₀)).1
  have hbd₁ : g t - m ≤ E_int := by
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := g)
      (g' := fun s ↦ dV (x s) (f (x s) (u s))) (φ := fun s ↦ σ ‖u s‖) hs₀.2
      (hg_cont.mono (Icc_subset_Icc_left hs₀.1))
      (fun s hs ↦ hg_deriv s ⟨hs₀.1.trans_lt hs.1, hs.2⟩)
      (hσ_int_Icc.mono_set (Icc_subset_Icc_left hs₀.1))
      (fun s _ ↦ by
        have h1 := hdiss (x s) (u s)
        have h2 : 0 ≤ α₃ ‖x s‖ := hα₃.nonneg (norm_nonneg (x s))
        linarith)
    have hint_le : ∫ s in s₀..t, σ ‖u s‖ ≤ E_int := by
      have h0s : IntervalIntegrable (fun s ↦ σ ‖u s‖) volume 0 s₀ :=
        hσ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht]))
      have hst : IntervalIntegrable (fun s ↦ σ ‖u s‖) volume s₀ t :=
        hσ_int.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le ht]) right_mem_uIcc)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0s hst
      have h0s_nn : 0 ≤ ∫ s in (0 : ℝ)..s₀, σ ‖u s‖ :=
        intervalIntegral.integral_nonneg hs₀.1 fun s _ ↦ hσ.nonneg (norm_nonneg (u s))
      linarith [hadd]
    exact hsub.trans hint_le
  let φ : ℝ → ℝ := fun s ↦ -ρ (g s) + σ ‖u s‖
  have hρg_cont : ContinuousOn (fun s ↦ -ρ (g s)) (Icc 0 t) :=
    (hρ.continuousOn.comp hg_cont fun s hs ↦
      (hα₁.isClassK.nonneg (norm_nonneg (x s))).trans (hbd (x s)).1).neg
  have hφ_int : IntegrableOn φ (Icc 0 t) volume := hρg_cont.integrableOn_Icc.add hσ_int_Icc
  have hbd₂ : g t + t * ρ m ≤ g 0 + E_int := by
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := g)
      (g' := fun s ↦ dV (x s) (f (x s) (u s))) (φ := φ) ht hg_cont hg_deriv hφ_int
      (fun s hs ↦ by
        have hgs_nn : 0 ≤ g s := (hα₁.isClassK.nonneg (norm_nonneg (x s))).trans (hbd (x s)).1
        have hinv_le : ODE.classKInfInv α₂ (g s) ≤ ‖x s‖ :=
          (ODE.classKInfInv_le_iff hα₂ hgs_nn (norm_nonneg (x s))).mpr (hbd (x s)).2
        have hρ_le : ρ (g s) ≤ α₃ ‖x s‖ :=
          (min_le_left _ _).trans (hα₃.monotoneOn
            (ODE.classKInfInv_nonneg hα₂ (g s)) (norm_nonneg (x s)) hinv_le)
        have h1 := hdiss (x s) (u s)
        dsimp only [φ]
        linarith)
    have hρg_int : IntervalIntegrable (fun s ↦ -ρ (g s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht (f := fun s ↦ -ρ (g s))
        eNorm_ne_top).mpr hρg_cont.integrableOn_Icc
    have hρ_pos_int : IntervalIntegrable (fun s ↦ ρ (g s)) volume 0 t :=
      IntervalIntegrable.congr (fun s _ ↦ neg_neg _) (IntervalIntegrable.neg hρg_int)
    rw [intervalIntegral.integral_add hρg_int hσ_int, intervalIntegral.integral_neg] at hsub
    have hmono : t * ρ m ≤ ∫ s in (0 : ℝ)..t, ρ (g s) := by
      have hint := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (μ := volume))
        hρ_pos_int fun s hs ↦ hρ.monotoneOn hm_nn
          ((hα₁.isClassK.nonneg (norm_nonneg (x s))).trans (hbd (x s)).1) (hm_le s hs)
      simpa using hint
    linarith
  have hgt_nn : 0 ≤ g t := (hα₁.isClassK.nonneg (norm_nonneg (x t))).trans (hbd (x t)).1
  have hgt_le : g t ≤ β ‖x₀‖ t + 2 * E_int := by
    by_cases hle : g t ≤ 2 * E_int
    · exact hle.trans (le_add_of_nonneg_left (ODE.classKInfInv_nonneg (hΦ t) _))
    · push Not at hle
      have hgt2 : g t / 2 ≤ m := by linarith
      have hρ_le : ρ (g t / 2) ≤ ρ m :=
        hρ.monotoneOn (div_nonneg hgt_nn (by norm_num)) hm_nn hgt2
      have hΦ_le : Φ t (g t) ≤ g 0 + E_int := by
        dsimp only [Φ]
        rw [max_eq_left ht]
        nlinarith [mul_le_mul_of_nonneg_left hρ_le ht]
      have hg0_le : g 0 ≤ α₂ ‖x₀‖ := by simpa [g, hx.apply_zero] using (hbd (x 0)).2
      have hE_lt : E_int < α₂ ‖x₀‖ := by
        have h1 : g t ≤ Φ t (g t) := by
          dsimp only [Φ]
          have hnn : 0 ≤ max t 0 * ρ (g t / 2) :=
            mul_nonneg (le_max_right t 0) (hρ.nonneg (div_nonneg hgt_nn (by norm_num)))
          linarith
        linarith
      have hΦ_le2 : Φ t (g t) ≤ 2 * α₂ ‖x₀‖ := by linarith
      have h2r : 0 ≤ 2 * α₂ ‖x₀‖ := mul_nonneg two_pos.le (hα₂.isClassK.nonneg (norm_nonneg x₀))
      have hgt_inv : g t ≤ β ‖x₀‖ t :=
        (ODE.le_classKInfInv_iff (hΦ t) hgt_nn h2r).mpr hΦ_le2
      linarith
  calc
    α₁ ‖x t‖ ≤ g t := (hbd (x t)).1
    _ ≤ β ‖x₀‖ t + 2 * E_int := hgt_le
    _ = β ‖x₀‖ t + ∫ s in (0 : ℝ)..t, γ ‖u s‖ := by rw [hγ_eq]

/-- Every ISS-Lyapunov system satisfies `Optimization.IsIntegralISS`. -/
theorem isIntegralISS_of_issLyapunov {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup U] {f : E → U → E} {V : E → ℝ} {dV : E → E →L[ℝ] ℝ}
    (hV : IsISSLyapunovSystem f V dV) : IsIntegralISS f :=
  isIntegralISS_of_isIntegralISSLyapunov hV.to_isIntegralISSLyapunov

end LyapunovToIISS

section LinearAndISSBridge

private lemma isIntegralISS_linear_of_exp_decay {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {A : E →L[ℝ] E} {B : U →L[ℝ] E} {K α₀ : ℝ} (hK : 0 < K) (hα₀ : 0 < α₀)
    (hdecay : ∀ r : ℝ, 0 ≤ r → ‖NormedSpace.exp (r • A)‖ ≤ K * Real.exp (-α₀ * r)) :
    IsIntegralISS (fun x u ↦ A x + B u) := by
  let β : ℝ → ℝ → ℝ := fun r t ↦ K * r * Real.exp (-α₀ * t)
  let γ : ℝ → ℝ := fun r ↦ (K * ‖B‖ + 1) * r
  refine isIntegralISS_iff.mpr ⟨id, β, γ, ODE.isClassKInf_id,
    ODE.isClassKL_mul_exp hK hα₀, ODE.isClassK_mul_left (by positivity),
    fun x₀ u x hx t ht hu_int ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [id_eq, hx.apply_zero, β, mul_zero, Real.exp_zero, mul_one,
      intervalIntegral.integral_same, add_zero]
    rcases subsingleton_or_nontrivial E with _ | _
    · rw [Subsingleton.elim x₀ 0, norm_zero]
      simp [mul_zero]
    · have h0 := hdecay 0 le_rfl
      simp only [zero_smul, NormedSpace.exp_zero, norm_one, mul_zero, Real.exp_zero,
        mul_one] at h0
      exact le_mul_of_one_le_left (norm_nonneg _) h0
  let φ : ℝ → E := fun s ↦ NormedSpace.exp ((t - s) • A) (x s)
  have hφ_cont : ContinuousOn φ (Icc 0 t) := by
    have hexp_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
    exact hexp_cont.continuousOn.clm_apply (hx.continuousOn.mono Icc_subset_Ici_self)
  have hφ_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt φ (NormedSpace.exp ((t - s) • A) (B (u s))) s := by
    intro s hs
    have hq : HasDerivAt (fun r : ℝ ↦ t - r) (-1 : ℝ) s := (hasDerivAt_id' s).const_sub t
    have hexp_d : HasDerivAt (fun r ↦ NormedSpace.exp ((t - r) • A))
        ((-1 : ℝ) • (NormedSpace.exp ((t - s) • A) * A)) s :=
      (hasDerivAt_exp_smul_const A (t - s)).scomp s hq
    have hx_d := hx.hasDerivAt hs.1
    refine (hexp_d.clm_apply hx_d).congr_deriv ?_
    simp only [neg_smul, one_smul, neg_apply, mul_apply_eq_comp, map_add,
      neg_add_cancel_left]
  have hdiff_bd : ‖φ t - φ 0‖ ≤ ∫ s in (0 : ℝ)..t, γ ‖u s‖ := by
    by_cases h0 : φ t - φ 0 = 0
    · rw [h0, norm_zero]
      exact intervalIntegral.integral_nonneg ht fun s _ ↦
        mul_nonneg (by positivity) (norm_nonneg (u s))
    · obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector ℝ (φ t - φ 0) (norm_ne_zero_iff.mpr h0)
      have hψ_cont : ContinuousOn (fun s ↦ g (φ s)) (Icc 0 t) :=
        g.continuous.comp_continuousOn hφ_cont
      have hψ_deriv : ∀ s ∈ Ioo 0 t,
          HasDerivWithinAt (fun s ↦ g (φ s))
            (g (NormedSpace.exp ((t - s) • A) (B (u s)))) (Ioi s) s := fun s hs ↦
        (g.hasFDerivAt.comp_hasDerivAt s (hφ_deriv s hs)).hasDerivWithinAt
      have hγ_Icc : IntegrableOn (fun s ↦ γ ‖u s‖) (Icc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht (f := fun s ↦ γ ‖u s‖)
          eNorm_ne_top).mp hu_int
      have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hψ_cont
        hψ_deriv hγ_Icc fun s hs ↦ by
        have hexp_bd : ‖NormedSpace.exp ((t - s) • A)‖ ≤ K := by
          have h1 := hdecay (t - s) (sub_nonneg.mpr hs.2.le)
          have hexp1 : Real.exp (-α₀ * (t - s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hα₀, hs.2])
          exact h1.trans (mul_le_of_le_one_right hK.le hexp1)
        calc
          g (NormedSpace.exp ((t - s) • A) (B (u s)))
            ≤ ‖g‖ * ‖NormedSpace.exp ((t - s) • A) (B (u s))‖ :=
              (le_abs_self _).trans (g.le_opNorm _)
          _ ≤ 1 * (K * (‖B‖ * ‖u s‖)) := by
              rw [hg_norm]
              refine mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul hexp_bd (B.le_opNorm (u s)) (norm_nonneg _) hK.le)) zero_le_one
          _ ≤ γ ‖u s‖ := by
              dsimp only [γ]
              nlinarith [norm_nonneg (u s)]
      rw [← g.map_sub, hg_eq] at hsub
      simpa using hsub
  have hφ0_bd : ‖φ 0‖ ≤ β ‖x₀‖ t := by
    have hx0 : φ 0 = NormedSpace.exp (t • A) x₀ := by simp [φ, hx.apply_zero]
    rw [hx0]
    calc
      ‖NormedSpace.exp (t • A) x₀‖
        ≤ ‖NormedSpace.exp (t • A)‖ * ‖x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α₀ * t)) * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _)
      _ = β ‖x₀‖ t := by dsimp only [β]; ring
  have hφt : φ t = x t := by simp [φ]
  calc
    id ‖x t‖ = ‖φ 0 + (φ t - φ 0)‖ := by rw [hφt, id_eq, add_sub_cancel]
    _ ≤ ‖φ 0‖ + ‖φ t - φ 0‖ := norm_add_le _ _
    _ ≤ β ‖x₀‖ t + ∫ s in (0 : ℝ)..t, γ ‖u s‖ := add_le_add hφ0_bd hdiff_bd

/-- **Hurwitz linear systems are iISS**: for any Hurwitz-stable operator `A : E →L[ℝ] E` on a
finite-dimensional real normed space and any `B : U →L[ℝ] E`, the linear control system
$\dot{x} = A x + B u$ satisfies `Optimization.IsIntegralISS`. -/
theorem isIntegralISS_linear_of_isHurwitzStable {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (A : E →L[ℝ] E) (hA : A.IsHurwitzStable) (B : U →L[ℝ] E) :
    IsIntegralISS (fun x u ↦ A x + B u) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, α₀, hK, hα₀, hdecay⟩ := hA.exists_exp_decay
  exact isIntegralISS_linear_of_exp_decay hK hα₀ hdecay

private lemma norm_exp_nat_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (T : ℝ) (n : ℕ) :
    ‖NormedSpace.exp (((n : ℝ) * T) • A)‖ ≤ ‖NormedSpace.exp (T • A)‖ ^ n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_smul, NormedSpace.exp_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ n ih =>
    have hadd : ((n + 1 : ℕ) : ℝ) * T = (n : ℝ) * T + T := by push_cast; ring
    rw [hadd, ContinuousLinearMap.exp_add_smul, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- **ISS-to-iISS bridge for linear operators**: if the autonomous linear differential inclusion
`H x = {A x}` satisfies `ODE.IsInputToStateStable H` on a Banach space `E`, then for every
bounded linear input operator `B : U →L[ℝ] E`, the affine control system $\dot{x} = A x + B u$
satisfies `Optimization.IsIntegralISS`. -/
theorem isIntegralISS_of_isInputToStateStable {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (A : E →L[ℝ] E) (hISS : ODE.IsInputToStateStable (fun x : E ↦ {A x})) (B : U →L[ℝ] E) :
    IsIntegralISS (fun x u ↦ A x + B u) := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := ODE.isInputToStateStable_iff.mp hISS
  have hsol_exp : ∀ (w : E) (t : ℝ), 0 ≤ t →
      ODE.IsDiffInclusionSolOn (fun z : E ↦ -(({A z} : Set E) + Metric.closedBall 0 0)) t
        (fun s ↦ NormedSpace.exp (s • A) w) := by
    intro w t _
    refine ODE.isDiffInclusionSolOn_iff.mpr
      ⟨fun s ↦ A (NormedSpace.exp (s • A) w), ?_, fun s _ ↦ ?_,
        Eventually.of_forall fun s ↦ ?_⟩
    · exact (A.continuous.comp ((differentiable_exp_smul_const ℝ A).continuous.clm_apply
        continuous_const)).intervalIntegrable 0 t
    · have hderiv : ∀ u : ℝ,
          HasDerivAt (fun r ↦ NormedSpace.exp (r • A) w)
            (A (NormedSpace.exp (u • A) w)) u := fun u ↦ by
        simpa [mul_apply_eq_comp] using
          (hasDerivAt_exp_smul_const' A u).clm_apply (hasDerivAt_const u w)
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        ((A.continuous.comp ((differentiable_exp_smul_const ℝ A).continuous.clm_apply
          continuous_const)).intervalIntegrable 0 s)
      rw [hint]
      abel
    · rw [Set.mem_neg, neg_neg]
      exact ⟨_, Set.mem_singleton _, 0, mem_closedBall_self le_rfl, add_zero _⟩
  have hop_bd : ∀ t ≥ (0 : ℝ), ‖NormedSpace.exp (t • A)‖ ≤ β 1 t := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (hβ.nonneg zero_le_one ht) fun v ↦ ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : E := ‖v‖⁻¹ • v
      have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, hv_pos.ne']
      have hw_bd := hbound 0 le_rfl t ht (fun s ↦ NormedSpace.exp (s • A) w)
        (hsol_exp w t ht) t ⟨ht, le_rfl⟩
      simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
        hw_norm, hγ.isClassK.map_zero, add_zero] at hw_bd
      have hlin : NormedSpace.exp (t • A) v = ‖v‖ • NormedSpace.exp (t • A) w := by
        simp [w, map_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      rw [hlin, norm_smul, Real.norm_of_nonneg (norm_nonneg v), mul_comm]
      exact mul_le_mul_of_nonneg_right hw_bd (norm_nonneg v)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_right zero_le_one) (1 / 2 : ℝ)
    (by norm_num)
  let T : ℝ := max 1 T₀
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_bd : ‖NormedSpace.exp (T • A)‖ ≤ 1 / 2 := by
    have hdist := hT₀ T (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg zero_le_one hT_pos.le)] at hdist
    exact (hop_bd T hT_pos.le).trans hdist.le
  let K : ℝ := 2 * max 1 (β 1 0)
  let α₀ : ℝ := Real.log 2 / T
  have hK_pos : 0 < K := by positivity
  have hα₀_pos : 0 < α₀ := div_pos (Real.log_pos (by norm_num)) hT_pos
  refine isIntegralISS_linear_of_exp_decay hK_pos hα₀_pos fun t ht ↦ ?_
  let n : ℕ := Nat.floor (t / T)
  let r : ℝ := t - (n : ℝ) * T
  have hr_nn : 0 ≤ r := sub_nonneg.mpr
    ((le_div_iff₀ hT_pos).mp (Nat.floor_le (div_nonneg ht hT_pos.le)))
  have ht_eq : t = r + (n : ℝ) * T := by dsimp only [r]; ring
  have hpow : ‖NormedSpace.exp (t • A)‖ ≤
      ‖NormedSpace.exp (r • A)‖ * ‖NormedSpace.exp (T • A)‖ ^ n := by
    rw [ht_eq, ContinuousLinearMap.exp_add_smul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_exp_nat_mul_le A T n) (norm_nonneg _))
  have hr_bd : ‖NormedSpace.exp (r • A)‖ ≤ max 1 (β 1 0) :=
    (hop_bd r hr_nn).trans
      ((hβ.antitoneOn_right zero_le_one le_rfl hr_nn hr_nn).trans (le_max_right _ _))
  have hhalf_pow : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-α₀ * t) := by
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    rw [one_div, inv_pow]
    conv_lhs => rw [h2, ← Real.exp_nat_mul, ← Real.exp_neg]
    conv_rhs => rw [h2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfloor : t / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
    have h1 : Real.log 2 * (t / T) < Real.log 2 * ((n : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hfloor hlog_pos
    have hαt : -α₀ * t = -(Real.log 2 * (t / T)) := by dsimp only [α₀]; ring
    linarith
  calc
    ‖NormedSpace.exp (t • A)‖
      ≤ max 1 (β 1 0) * (1 / 2 : ℝ) ^ n :=
        hpow.trans (mul_le_mul hr_bd (pow_le_pow_left₀ (norm_nonneg _) hT_bd n)
          (pow_nonneg (norm_nonneg _) n) (by positivity))
    _ ≤ max 1 (β 1 0) * (2 * Real.exp (-α₀ * t)) :=
        mul_le_mul_of_nonneg_left hhalf_pow (by positivity)
    _ = K * Real.exp (-α₀ * t) := by dsimp only [K]; ring

end LinearAndISSBridge

end IntegralISS

end Optimization
