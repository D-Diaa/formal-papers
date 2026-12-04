module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.Flow.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

/-!
# The Flowbox Push Perturbation Lemma

Constructs compactly supported $C^1$-small flowbox push perturbations realizing a compactly
supported $C^1$-small diffeomorphism $h : E \to E$ on a transverse section as the time-$\tau$
transition map of a perturbed vector field on $\mathbb{R} \times E$, and lifts them via $C^2$
straightening charts to Banach spaces and smooth manifolds, including disjoint finite composition.

## Main declarations

* `Dynamics.transitionBump`, `Dynamics.transitionBumpDerivBound`,
  `Dynamics.transitionBumpSecondDerivBound`, `Dynamics.rescaledTransitionBump`.
* `Dynamics.flowboxHomotopy`, `Dynamics.flowboxHomotopyInv`, `Dynamics.flowboxVectorField`,
  `Dynamics.flowboxHomotopy_bijective`, `Dynamics.contDiff_flowboxVectorField`,
  `Dynamics.isMIntegralCurve_flowboxHomotopy`, `Dynamics.flowOf_flowboxVectorField`,
  `Dynamics.flowboxVectorField_C1_bound`, `Dynamics.flowboxVectorField_C1_bound_closedBall`.
* `Dynamics.transferFlowboxPerturbation`, `Dynamics.contMDiff_transferFlowboxPerturbation`,
  `Dynamics.isMIntegralCurveOn_transferFlowboxPerturbation`,
  `Dynamics.exists_eta_transferFlowboxPerturbation_chart_C1_lt`,
  `Dynamics.exists_eta_transferFlowboxPerturbation_normedSpace_C1_lt`,
  `Dynamics.multiTransferFlowboxPerturbation`,
  `Dynamics.contMDiff_multiTransferFlowboxPerturbation`,
  `Dynamics.isMIntegralCurveOn_multiTransferFlowboxPerturbation`,
  `Dynamics.exists_eta_multiTransferFlowboxPerturbation_chart_C1_lt`,
  `Dynamics.exists_eta_multiTransferFlowboxPerturbation_normedSpace_C1_lt`.
* `Dynamics.witnessBumpShift`, `Dynamics.exists_nontrivial_flowboxVectorField_witness`.

## Source correspondence

* Reusable closing-lemma flowbox perturbation infrastructure (`Dynamics.Flow`).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold NNReal

namespace Dynamics

/-! ### 1. Smooth transition bump and rescaling -/

section TransitionBump

/-- Smooth nondecreasing $\chi : \mathbb{R} \to [0, 1]$: $0$ on $(-\infty, 1/4]$,
$1$ on $[3/4, \infty)$. -/
def transitionBump (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

/-- Definitional equality for `Dynamics.transitionBump`. -/
lemma transitionBump_def (t : ℝ) : transitionBump t = Real.smoothTransition (2 * t - 1 / 2) := rfl

/-- `Dynamics.transitionBump` is $C^n$ smooth for every order $n \le \infty$. -/
theorem contDiff_transitionBump {n : ℕ∞} : ContDiff ℝ n transitionBump :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).of_le (mod_cast le_top)

/-- `Dynamics.transitionBump` is everywhere nonnegative. -/
theorem transitionBump_nonneg (t : ℝ) : 0 ≤ transitionBump t := Real.smoothTransition.nonneg _

/-- `Dynamics.transitionBump` is everywhere at most `1`. -/
theorem transitionBump_le_one (t : ℝ) : transitionBump t ≤ 1 := Real.smoothTransition.le_one _

/-- `Dynamics.transitionBump` is monotone nondecreasing on `ℝ`. -/
theorem monotone_transitionBump : Monotone transitionBump :=
  fun _ _ _ ↦ Real.smoothTransition.monotone (by linarith)

/-- `Dynamics.transitionBump` vanishes for `t ≤ 1 / 4`. -/
theorem transitionBump_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : transitionBump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `Dynamics.transitionBump` equals `1` for `3 / 4 ≤ t`. -/
theorem transitionBump_eq_one_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : transitionBump t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Explicit derivative of `Dynamics.transitionBump` at `t`. -/
theorem hasDerivAt_transitionBump (t : ℝ) :
    HasDerivAt transitionBump (2 * deriv Real.smoothTransition (2 * t - 1 / 2)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).sub_const (1 / 2 : ℝ)
  rw [mul_comm]; exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 * t - 1 / 2)).hasDerivAt.comp t hlin

/-- Formula for `deriv transitionBump t`. -/
theorem deriv_transitionBump (t : ℝ) :
    deriv transitionBump t = 2 * deriv Real.smoothTransition (2 * t - 1 / 2) :=
  (hasDerivAt_transitionBump t).deriv

/-- The derivative of `Dynamics.transitionBump` is everywhere nonnegative. -/
theorem deriv_transitionBump_nonneg (t : ℝ) : 0 ≤ deriv transitionBump t :=
  monotone_transitionBump.deriv_nonneg

/-- The derivative of `Dynamics.transitionBump` vanishes for `t ≤ 1 / 4`. -/
theorem deriv_transitionBump_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) :
    deriv transitionBump t = 0 := IsLocalMin.deriv_eq_zero <| Eventually.of_forall fun s ↦ by
  rw [transitionBump_eq_zero_of_le ht]; exact transitionBump_nonneg s

/-- The derivative of `Dynamics.transitionBump` vanishes for `3 / 4 ≤ t`. -/
theorem deriv_transitionBump_eq_zero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) :
    deriv transitionBump t = 0 := IsLocalMax.deriv_eq_zero <| Eventually.of_forall fun s ↦ by
  rw [transitionBump_eq_one_of_ge ht]; exact transitionBump_le_one s

/-- Explicit formula for the second derivative of `Dynamics.transitionBump`. -/
theorem deriv_deriv_transitionBump (t : ℝ) :
    deriv (deriv transitionBump) t = 4 * deriv (deriv Real.smoothTransition) (2 * t - 1 / 2) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).sub_const (1 / 2 : ℝ)
  have hsd : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) (2 * t - 1 / 2)) (2 * t - 1 / 2) :=
    (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).iterate_deriv 1).differentiable
      (by simp) (2 * t - 1 / 2)).hasDerivAt
  have hd : HasDerivAt (fun s ↦ 2 * deriv Real.smoothTransition (2 * s - 1 / 2))
      (2 * (deriv (deriv Real.smoothTransition) (2 * t - 1 / 2) * 2)) t := by
    simpa only [Function.comp_def] using (hsd.comp t hlin).const_mul 2
  rw [funext deriv_transitionBump, hd.deriv]; ring

/-- Uniform upper bound $C_1$ on $|\chi'(t)|$ for `Dynamics.transitionBump`. -/
def transitionBumpDerivBound : ℝ :=
  2 * Classical.choose Real.smoothTransition.exists_forall_norm_deriv_le

/-- `Dynamics.transitionBumpDerivBound` is nonnegative. -/
theorem transitionBumpDerivBound_nonneg : 0 ≤ transitionBumpDerivBound :=
  mul_nonneg zero_le_two <| (norm_nonneg _).trans
    (Classical.choose_spec Real.smoothTransition.exists_forall_norm_deriv_le 0)

/-- Uniform bound $|\chi'(t)| \le C_1$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_transitionBump_le (t : ℝ) :
    |deriv transitionBump t| ≤ transitionBumpDerivBound := by
  have h := Classical.choose_spec Real.smoothTransition.exists_forall_norm_deriv_le (2 * t - 1 / 2)
  rw [Real.norm_eq_abs] at h
  rw [deriv_transitionBump, abs_mul, abs_of_nonneg (by positivity), transitionBumpDerivBound]
  linarith

/-- Uniform upper bound $C_2$ on $|\chi''(t)|$ for `Dynamics.transitionBump`. -/
def transitionBumpSecondDerivBound : ℝ :=
  4 * Classical.choose Real.smoothTransition.exists_forall_norm_deriv_deriv_le

/-- `Dynamics.transitionBumpSecondDerivBound` is nonnegative. -/
theorem transitionBumpSecondDerivBound_nonneg : 0 ≤ transitionBumpSecondDerivBound :=
  mul_nonneg (by norm_num) <| (norm_nonneg _).trans
    (Classical.choose_spec Real.smoothTransition.exists_forall_norm_deriv_deriv_le 0)

/-- Uniform bound $|\chi''(t)| \le C_2$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_deriv_transitionBump_le (t : ℝ) :
    |deriv (deriv transitionBump) t| ≤ transitionBumpSecondDerivBound := by
  have h := Classical.choose_spec
    Real.smoothTransition.exists_forall_norm_deriv_deriv_le (2 * t - 1 / 2)
  rw [Real.norm_eq_abs] at h
  rw [deriv_deriv_transitionBump, abs_mul, abs_of_nonneg (by positivity),
    transitionBumpSecondDerivBound]; linarith

/-- Rescaled smooth transition $\chi_\tau(t) := \chi(t / \tau)$ for $\tau > 0$. -/
def rescaledTransitionBump (τ t : ℝ) : ℝ := transitionBump (t / τ)

/-- Definitional equality for `Dynamics.rescaledTransitionBump`. -/
lemma rescaledTransitionBump_def (τ t : ℝ) :
    rescaledTransitionBump τ t = transitionBump (t / τ) := rfl

/-- `Dynamics.rescaledTransitionBump τ` is $C^n$ smooth for every order $n \le \infty$. -/
theorem contDiff_rescaledTransitionBump {n : ℕ∞} (τ : ℝ) :
    ContDiff ℝ n (rescaledTransitionBump τ) :=
  contDiff_transitionBump.comp (contDiff_id.div_const τ)

/-- `Dynamics.rescaledTransitionBump` is everywhere nonnegative. -/
theorem rescaledTransitionBump_nonneg (τ t : ℝ) : 0 ≤ rescaledTransitionBump τ t :=
  transitionBump_nonneg _

/-- `Dynamics.rescaledTransitionBump` is everywhere at most `1`. -/
theorem rescaledTransitionBump_le_one (τ t : ℝ) : rescaledTransitionBump τ t ≤ 1 :=
  transitionBump_le_one _

/-- For `τ > 0` and `t ≤ τ / 4`, `rescaledTransitionBump τ t = 0`. -/
theorem rescaledTransitionBump_eq_zero_of_le {τ t : ℝ} (hτ : 0 < τ) (ht : t ≤ τ / 4) :
    rescaledTransitionBump τ t = 0 :=
  transitionBump_eq_zero_of_le ((div_le_iff₀ hτ).2 (by linarith))

/-- For `τ > 0` and `3 * τ / 4 ≤ t`, `rescaledTransitionBump τ t = 1`. -/
theorem rescaledTransitionBump_eq_one_of_ge {τ t : ℝ} (hτ : 0 < τ) (ht : 3 * τ / 4 ≤ t) :
    rescaledTransitionBump τ t = 1 := transitionBump_eq_one_of_ge ((le_div_iff₀ hτ).2 (by linarith))

/-- Derivative of `Dynamics.rescaledTransitionBump τ` at `t`. -/
theorem hasDerivAt_rescaledTransitionBump (τ t : ℝ) :
    HasDerivAt (rescaledTransitionBump τ) (τ⁻¹ * deriv transitionBump (t / τ)) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / τ) τ⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id' t).div_const τ
  rw [mul_comm]
  exact (((contDiff_transitionBump (n := 1)).differentiable (by simp) (t / τ)).hasDerivAt).comp t
    hdiv

/-- Formula for `deriv (rescaledTransitionBump τ) t`. -/
theorem deriv_rescaledTransitionBump (τ t : ℝ) :
    deriv (rescaledTransitionBump τ) t = τ⁻¹ * deriv transitionBump (t / τ) :=
  (hasDerivAt_rescaledTransitionBump τ t).deriv

/-- For `τ > 0` and `t ≤ τ / 4`, `deriv (rescaledTransitionBump τ) t = 0`. -/
theorem deriv_rescaledTransitionBump_eq_zero_of_le {τ t : ℝ} (hτ : 0 < τ) (ht : t ≤ τ / 4) :
    deriv (rescaledTransitionBump τ) t = 0 := by
  rw [deriv_rescaledTransitionBump,
    deriv_transitionBump_eq_zero_of_le ((div_le_iff₀ hτ).2 (by linarith)), mul_zero]

/-- For `τ > 0` and `3 * τ / 4 ≤ t`, `deriv (rescaledTransitionBump τ) t = 0`. -/
theorem deriv_rescaledTransitionBump_eq_zero_of_ge {τ t : ℝ} (hτ : 0 < τ) (ht : 3 * τ / 4 ≤ t) :
    deriv (rescaledTransitionBump τ) t = 0 := by
  rw [deriv_rescaledTransitionBump,
    deriv_transitionBump_eq_zero_of_ge ((le_div_iff₀ hτ).2 (by linarith)), mul_zero]

/-- Uniform first-derivative bound $|\chi_\tau'(t)| \le C_1 / \tau$ for $\tau > 0$. -/
theorem abs_deriv_rescaledTransitionBump_le {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    |deriv (rescaledTransitionBump τ) t| ≤ transitionBumpDerivBound / τ := by
  rw [deriv_rescaledTransitionBump, abs_mul, abs_of_pos (inv_pos.2 hτ),
    div_eq_inv_mul transitionBumpDerivBound]
  exact mul_le_mul_of_nonneg_left (abs_deriv_transitionBump_le (t / τ)) (inv_pos.2 hτ).le

/-- Uniform second-derivative bound $|\chi_\tau''(t)| \le C_2 / \tau^2$ for $\tau > 0$. -/
theorem abs_deriv_deriv_rescaledTransitionBump_le {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    |deriv (deriv (rescaledTransitionBump τ)) t| ≤ transitionBumpSecondDerivBound / τ ^ 2 := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / τ) τ⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id' t).div_const τ
  have hsd : HasDerivAt (deriv transitionBump) (deriv (deriv transitionBump) (t / τ)) (t / τ) :=
    (((contDiff_transitionBump (n := (⊤ : ℕ∞))).iterate_deriv 1).differentiable
      (by simp) (t / τ)).hasDerivAt
  have hd : HasDerivAt (fun s ↦ τ⁻¹ * deriv transitionBump (s / τ))
      (τ⁻¹ * (deriv (deriv transitionBump) (t / τ) * τ⁻¹)) t := by
    simpa only [Function.comp_def] using (hsd.comp t hdiv).const_mul τ⁻¹
  rw [funext (deriv_rescaledTransitionBump τ), hd.deriv, abs_mul, abs_mul,
    abs_of_pos (inv_pos.2 hτ)]
  have hle := abs_deriv_deriv_transitionBump_le (t / τ); have hinv : 0 ≤ τ⁻¹ := (inv_pos.2 hτ).le
  exact (by gcongr : τ⁻¹ * (|deriv (deriv transitionBump) (t / τ)| * τ⁻¹) ≤
    τ⁻¹ * (transitionBumpSecondDerivBound * τ⁻¹)).trans_eq (by ring)

end TransitionBump

/-! ### 2. Homotopy diffeomorphism and flowbox vector field -/

section FlowboxVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homotopy $H(t, y) := (1 - \chi_\tau(t)) y + \chi_\tau(t) h(y)$ from $\mathrm{id}$ to $h$. -/
def flowboxHomotopy (τ : ℝ) (h : E → E) (t : ℝ) (y : E) : E :=
  (1 - rescaledTransitionBump τ t) • y + rescaledTransitionBump τ t • h y

/-- Definitional equality for `Dynamics.flowboxHomotopy`. -/
lemma flowboxHomotopy_def (τ : ℝ) (h : E → E) (t : ℝ) (y : E) : flowboxHomotopy τ h t y =
    (1 - rescaledTransitionBump τ t) • y + rescaledTransitionBump τ t • h y := rfl

/-- Additive displacement form $H(t, y) = y + \chi_\tau(t) (h(y) - y)$. -/
theorem flowboxHomotopy_eq_add (τ : ℝ) (h : E → E) (t : ℝ) (y : E) :
    flowboxHomotopy τ h t y = y + rescaledTransitionBump τ t • (h y - y) := by
  rw [flowboxHomotopy_def]; module

/-- At $t \le \tau/4$ (with $\tau > 0$), `flowboxHomotopy` equals the identity. -/
theorem flowboxHomotopy_eq_self_of_le {τ : ℝ} (hτ : 0 < τ) (h : E → E) {t : ℝ}
    (ht : t ≤ τ / 4) (y : E) : flowboxHomotopy τ h t y = y := by
  rw [flowboxHomotopy_eq_add, rescaledTransitionBump_eq_zero_of_le hτ ht, zero_smul, add_zero]

/-- At $t = 0$ (with $\tau > 0$), `flowboxHomotopy` equals the identity. -/
theorem flowboxHomotopy_zero {τ : ℝ} (hτ : 0 < τ) (h : E → E) (y : E) :
    flowboxHomotopy τ h 0 y = y := flowboxHomotopy_eq_self_of_le hτ h (by positivity) y

/-- At $t \ge 3\tau/4$ (with $\tau > 0$), `flowboxHomotopy` equals $h$. -/
theorem flowboxHomotopy_eq_apply_of_ge {τ : ℝ} (hτ : 0 < τ) (h : E → E) {t : ℝ}
    (ht : 3 * τ / 4 ≤ t) (y : E) : flowboxHomotopy τ h t y = h y := by
  rw [flowboxHomotopy_eq_add, rescaledTransitionBump_eq_one_of_ge hτ ht, one_smul, add_sub_cancel]

/-- At $t = \tau$ (with $\tau > 0$), `flowboxHomotopy` equals $h$. -/
theorem flowboxHomotopy_self {τ : ℝ} (hτ : 0 < τ) (h : E → E) (y : E) :
    flowboxHomotopy τ h τ y = h y := flowboxHomotopy_eq_apply_of_ge hτ h (by linarith) y

/-- If $h$ fixes $y$, then `flowboxHomotopy` fixes $y$ for all times. -/
theorem flowboxHomotopy_eq_self_of_eq (τ : ℝ) {h : E → E} {y : E} (hy : h y = y) (t : ℝ) :
    flowboxHomotopy τ h t y = y := by
  rw [flowboxHomotopy_eq_add, hy, sub_self, smul_zero, add_zero]

/-- Joint $C^n$ regularity of `(t, y) ↦ flowboxHomotopy τ h t y`. -/
theorem contDiff_flowboxHomotopy {n : ℕ∞} (τ : ℝ) {h : E → E} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p : ℝ × E ↦ flowboxHomotopy τ h p.1 p.2) := by
  rw [funext fun p : ℝ × E ↦ flowboxHomotopy_eq_add τ h p.1 p.2]
  exact contDiff_snd.add (((contDiff_rescaledTransitionBump (n := n) τ).comp
    (contDiff_fst (E := ℝ) (F := E))).smul ((hh.comp contDiff_snd).sub contDiff_snd))

/-- Pointwise inverse of `flowboxHomotopy τ h t`. -/
def flowboxHomotopyInv (τ : ℝ) (h : E → E) (t : ℝ) (z : E) : E :=
  Function.invFun (flowboxHomotopy τ h t) z

/-- Definitional equality for `Dynamics.flowboxHomotopyInv`. -/
lemma flowboxHomotopyInv_def (τ : ℝ) (h : E → E) (t : ℝ) :
    flowboxHomotopyInv τ h t = Function.invFun (flowboxHomotopy τ h t) := rfl

/-- Perturbed vector field $W(t, z) = (1, \chi_\tau'(t) (h(H_t^{-1}(z)) - H_t^{-1}(z)))$. -/
def flowboxVectorField (τ : ℝ) (h : E → E) (p : ℝ × E) : ℝ × E :=
  (1, deriv (rescaledTransitionBump τ) p.1 •
    (h (flowboxHomotopyInv τ h p.1 p.2) - flowboxHomotopyInv τ h p.1 p.2))

/-- Definitional equality for `Dynamics.flowboxVectorField`. -/
lemma flowboxVectorField_def (τ : ℝ) (h : E → E) (p : ℝ × E) :
    flowboxVectorField τ h p = (1, deriv (rescaledTransitionBump τ) p.1 •
      (h (flowboxHomotopyInv τ h p.1 p.2) - flowboxHomotopyInv τ h p.1 p.2)) := rfl

/-- First component of `Dynamics.flowboxVectorField`. -/
@[simp, grind =]
theorem flowboxVectorField_fst (τ : ℝ) (h : E → E) (p : ℝ × E) :
    (flowboxVectorField τ h p).1 = 1 := rfl

/-- Second component of `Dynamics.flowboxVectorField`. -/
@[simp, grind =]
theorem flowboxVectorField_snd (τ : ℝ) (h : E → E) (p : ℝ × E) :
    (flowboxVectorField τ h p).2 = deriv (rescaledTransitionBump τ) p.1 •
      (h (flowboxHomotopyInv τ h p.1 p.2) - flowboxHomotopyInv τ h p.1 p.2) := rfl

/-- For $\tau > 0$ and $t \le \tau/4$, `flowboxVectorField` equals $(1, 0)$. -/
theorem flowboxVectorField_eq_of_le {τ : ℝ} (hτ : 0 < τ) (h : E → E) {t : ℝ}
    (ht : t ≤ τ / 4) (z : E) : flowboxVectorField τ h (t, z) = (1, 0) := by
  simp [flowboxVectorField_def, deriv_rescaledTransitionBump_eq_zero_of_le hτ ht]

/-- For $\tau > 0$ and $t \ge 3\tau/4$, `flowboxVectorField` equals $(1, 0)$. -/
theorem flowboxVectorField_eq_of_ge {τ : ℝ} (hτ : 0 < τ) (h : E → E) {t : ℝ}
    (ht : 3 * τ / 4 ≤ t) (z : E) : flowboxVectorField τ h (t, z) = (1, 0) := by
  simp [flowboxVectorField_def, deriv_rescaledTransitionBump_eq_zero_of_ge hτ ht]

private theorem lipschitzWith_sub_id {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) :
    LipschitzWith ⟨η, (norm_nonneg _).trans (hη 0)⟩ (fun y ↦ h y - y) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (hd.sub differentiable_id) fun y ↦ ?_
  have hfd : fderiv ℝ (fun x ↦ h x - x) y = fderiv ℝ h y - ContinuousLinearMap.id ℝ E :=
    ((hd y).hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
  change ‖fderiv ℝ (fun x ↦ h x - x) y‖ ≤ η; rw [hfd]; exact hη y

private def homotopySpaceDeriv (τ : ℝ) (h : E → E) (t : ℝ) (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E +
    rescaledTransitionBump τ t • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E)

private theorem hasFDerivAt_flowboxHomotopy (τ : ℝ) {h : E → E} (hh : Differentiable ℝ h)
    (t : ℝ) (y : E) :
    HasFDerivAt (fun p : ℝ × E ↦ flowboxHomotopy τ h p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (deriv (rescaledTransitionBump τ) t • (h y - y)) +
        (homotopySpaceDeriv τ h t y).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, y) := by
  have hchi : HasFDerivAt (fun p : ℝ × E ↦ rescaledTransitionBump τ p.1)
      (deriv (rescaledTransitionBump τ) t • ContinuousLinearMap.fst ℝ ℝ E) (t, y) :=
    (((contDiff_rescaledTransitionBump (n := 1) τ).differentiable (by simp) t).hasDerivAt
      |>.comp_hasFDerivAt (t, y) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [mul_comm])
  have hdiff : HasFDerivAt (fun p : ℝ × E ↦ h p.2 - p.2)
      ((fderiv ℝ h y - ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, y) :=
    (((hh y).hasFDerivAt.comp (t, y) (hasFDerivAt_snd (p := (t, y)))).sub
      hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
  rw [funext fun p : ℝ × E ↦ flowboxHomotopy_eq_add τ h p.1 p.2]
  exact (hasFDerivAt_snd.add (hchi.smul hdiff)).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦
    by simp [homotopySpaceDeriv, smul_smul, mul_comm, add_comm, add_left_comm])

section Contraction

variable [CompleteSpace E]

/-- When `‖fderiv ℝ h y - id‖ ≤ η < 1`, `flowboxHomotopy τ h t` is a bijection on `E`. -/
theorem flowboxHomotopy_bijective (τ : ℝ) {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) (t : ℝ) :
    Function.Bijective (flowboxHomotopy τ h t) := by
  let K : ℝ≥0 := ⟨η, (norm_nonneg _).trans (hη 0)⟩
  have hT (z : E) : ContractingWith K (fun y ↦ z - rescaledTransitionBump τ t • (h y - y)) := by
    refine ⟨hη1, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg
      (rescaledTransitionBump_nonneg τ t)]
    have hdm := (lipschitzWith_sub_id hd hη).dist_le_mul y₁ y₂; simp only [dist_eq_norm] at hdm
    exact (mul_le_mul (rescaledTransitionBump_le_one τ t) hdm (norm_nonneg _) zero_le_one
      ).trans_eq (one_mul _)
  refine ⟨fun y₁ y₂ heq ↦ (hT (flowboxHomotopy τ h t y₁)).fixedPoint_unique'
    (by simp [IsFixedPt, flowboxHomotopy_eq_add])
    (by simp [IsFixedPt, heq, flowboxHomotopy_eq_add]), fun z ↦ ⟨(hT z).fixedPoint _, ?_⟩⟩
  exact (flowboxHomotopy_eq_add τ h t _).trans
    ((congrArg (· + _) (hT z).fixedPoint_isFixedPt.symm).trans (sub_add_cancel z _))

/-- Right-inverse property `flowboxHomotopy τ h t (flowboxHomotopyInv τ h t z) = z`. -/
theorem flowboxHomotopy_flowboxHomotopyInv (τ : ℝ) {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) (t : ℝ) (z : E) :
    flowboxHomotopy τ h t (flowboxHomotopyInv τ h t z) = z :=
  Function.rightInverse_invFun (flowboxHomotopy_bijective τ hd hη hη1 t).surjective z

/-- Left-inverse property `flowboxHomotopyInv τ h t (flowboxHomotopy τ h t y) = y`. -/
theorem flowboxHomotopyInv_flowboxHomotopy (τ : ℝ) {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) (t : ℝ) (y : E) :
    flowboxHomotopyInv τ h t (flowboxHomotopy τ h t y) = y :=
  Function.leftInverse_invFun (flowboxHomotopy_bijective τ hd hη hη1 t).injective y

/-- Equivalence `flowboxHomotopyInv τ h t z = y ↔ flowboxHomotopy τ h t y = z`. -/
theorem flowboxHomotopyInv_eq_iff (τ : ℝ) {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) (t : ℝ)
    (y z : E) : flowboxHomotopyInv τ h t z = y ↔ flowboxHomotopy τ h t y = z :=
  ⟨fun H ↦ H ▸ flowboxHomotopy_flowboxHomotopyInv τ hd hη hη1 t z,
   fun H ↦ H ▸ flowboxHomotopyInv_flowboxHomotopy τ hd hη hη1 t y⟩

/-- Lipschitz bound `‖H_t⁻¹ z₁ - H_t⁻¹ z₂‖ ≤ (1 - η)⁻¹ * ‖z₁ - z₂‖`. -/
theorem norm_flowboxHomotopyInv_sub_le (τ : ℝ) {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) (t : ℝ) (z₁ z₂ : E) :
    ‖flowboxHomotopyInv τ h t z₁ - flowboxHomotopyInv τ h t z₂‖ ≤ (1 - η)⁻¹ * ‖z₁ - z₂‖ := by
  set y₁ := flowboxHomotopyInv τ h t z₁; set y₂ := flowboxHomotopyInv τ h t z₂
  have hsub : z₁ - z₂ = (y₁ - y₂) + rescaledTransitionBump τ t • ((h y₁ - y₁) - (h y₂ - y₂)) := by
    rw [← flowboxHomotopy_flowboxHomotopyInv τ hd hη hη1 t z₁,
      ← flowboxHomotopy_flowboxHomotopyInv τ hd hη hη1 t z₂,
      flowboxHomotopy_eq_add, flowboxHomotopy_eq_add]; module
  have hrest : ‖rescaledTransitionBump τ t • ((h y₁ - y₁) - (h y₂ - y₂))‖ ≤ η * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (rescaledTransitionBump_nonneg τ t)]
    have hdm := (lipschitzWith_sub_id hd hη).dist_le_mul y₁ y₂; simp only [dist_eq_norm] at hdm
    exact (mul_le_mul (rescaledTransitionBump_le_one τ t) hdm (norm_nonneg _) zero_le_one
      ).trans_eq (one_mul _)
  have htri : ‖y₁ - y₂‖ - ‖rescaledTransitionBump τ t • ((h y₁ - y₁) - (h y₂ - y₂))‖ ≤
      ‖z₁ - z₂‖ := by
    simpa [← hsub] using norm_sub_norm_le (y₁ - y₂)
      (-(rescaledTransitionBump τ t • ((h y₁ - y₁) - (h y₂ - y₂))))
  have h1η : 0 < 1 - η := sub_pos.2 hη1; rw [← mul_le_mul_iff_right₀ h1η, ← mul_assoc,
    mul_inv_cancel₀ h1η.ne', one_mul]; nlinarith

/-- If `h` fixes `z`, then `flowboxHomotopyInv` fixes `z` for all times. -/
theorem flowboxHomotopyInv_eq_self_of_eq (τ : ℝ) {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) {z : E}
    (hz : h z = z) (t : ℝ) : flowboxHomotopyInv τ h t z = z :=
  (flowboxHomotopyInv_eq_iff τ hd hη hη1 t z z).2 (flowboxHomotopy_eq_self_of_eq τ hz t)

/-- Support containment in space: if `h` fixes `Kᶜ` and `z ∉ K`, then `W(t, z) = (1, 0)`. -/
theorem flowboxVectorField_eq_of_notMem (τ : ℝ) {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) {K : Set E}
    (hK : ∀ y ∉ K, h y = y) (t : ℝ) {z : E} (hz : z ∉ K) :
    flowboxVectorField τ h (t, z) = (1, 0) := by
  have hzz : h z = z := hK z hz
  simp [flowboxVectorField_def, flowboxHomotopyInv_eq_self_of_eq τ hd hη hη1 hzz t, hzz]

private theorem exists_equiv_homotopySpaceDeriv (τ : ℝ) {h : E → E} {η : ℝ}
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) (t : ℝ) (y : E) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = homotopySpaceDeriv τ h t y ∧
      ‖(e.symm : E →L[ℝ] E)‖ ≤ (1 - η)⁻¹ := by
  have hsub : ‖homotopySpaceDeriv τ h t y - ContinuousLinearMap.id ℝ E‖ ≤ η := by
    rw [show homotopySpaceDeriv τ h t y - ContinuousLinearMap.id ℝ E =
        rescaledTransitionBump τ t • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) by
        simp [homotopySpaceDeriv], norm_smul,
      Real.norm_of_nonneg (rescaledTransitionBump_nonneg τ t)]
    exact (mul_le_mul (rescaledTransitionBump_le_one τ t) (hη y) (norm_nonneg _) zero_le_one
      ).trans_eq (one_mul _)
  have hIdInv := ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  have hIdNorm : ‖(ContinuousLinearMap.id ℝ E).inverse‖ ≤ 1 := by
    simpa [ContinuousLinearMap.inverse_equiv] using ContinuousLinearMap.norm_id_le
  have hlt : 1 * ‖homotopySpaceDeriv τ h t y - ContinuousLinearMap.id ℝ E‖ < 1 := by
    rw [one_mul]; exact hsub.trans_lt hη1
  obtain ⟨e, he⟩ := ContinuousLinearMap.IsInvertible.of_mul_norm_sub_lt hIdInv hIdNorm hlt
  have hnorm :=
    ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt hIdInv hIdNorm hlt
  rw [← he, ContinuousLinearMap.inverse_equiv, one_mul, one_div] at hnorm
  exact ⟨e, he, hnorm.trans (inv_anti₀ (sub_pos.2 hη1) (sub_le_sub_left (he.symm ▸ hsub) 1))⟩

private def homotopyBlockEquiv (u : E) (e : E ≃L[ℝ] E) : (ℝ × E) ≃L[ℝ] (ℝ × E) where
  toFun p := (p.1, p.1 • u + e p.2)
  invFun q := (q.1, e.symm (q.2 - q.1 • u))
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' p₁ p₂ := by ext <;> simp [add_smul]; abel
  map_smul' c p := by ext <;> simp [smul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Joint $C^n$ regularity and Fréchet derivative of `(t, z) ↦ flowboxHomotopyInv τ h t z`. -/
theorem contDiffAt_and_hasFDerivAt_flowboxHomotopyInv {n : ℕ∞} (hn : 1 ≤ n) (τ : ℝ)
    {h : E → E} {η : ℝ} (hh : ContDiff ℝ n h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1) (t : ℝ) (z : E) :
    ContDiffAt ℝ n (fun p : ℝ × E ↦ flowboxHomotopyInv τ h p.1 p.2) (t, z) ∧
      ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) =
          ContinuousLinearMap.id ℝ E + rescaledTransitionBump τ t •
            (fderiv ℝ h (flowboxHomotopyInv τ h t z) - ContinuousLinearMap.id ℝ E) ∧
        HasFDerivAt (fun p : ℝ × E ↦ flowboxHomotopyInv τ h p.1 p.2)
          ((e.symm : E →L[ℝ] E).comp ((ContinuousLinearMap.snd ℝ ℝ E) -
            (ContinuousLinearMap.fst ℝ ℝ E).smulRight (deriv (rescaledTransitionBump τ) t •
              (h (flowboxHomotopyInv τ h t z) - flowboxHomotopyInv τ h t z)))) (t, z) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hn : (1 : WithTop ℕ∞) ≤ n)).ne'
  have hd := hh.differentiable hn0
  set y := flowboxHomotopyInv τ h t z; set u := deriv (rescaledTransitionBump τ) t • (h y - y)
  obtain ⟨e, he, _⟩ := exists_equiv_homotopySpaceDeriv τ hη hη1 t y
  let Ψ : ℝ × E → ℝ × E := fun p ↦ (p.1, flowboxHomotopy τ h p.1 p.2)
  let Ψinv : ℝ × E → ℝ × E := fun q ↦ (q.1, flowboxHomotopyInv τ h q.1 q.2)
  have hΨ_at : ContDiffAt ℝ n Ψ (t, y) :=
    (contDiff_fst.prodMk (contDiff_flowboxHomotopy τ hh)).contDiffAt
  have hD : HasFDerivAt Ψ (homotopyBlockEquiv u e : ℝ × E →L[ℝ] ℝ × E) (t, y) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := (t, y))).prodMk
      (hasFDerivAt_flowboxHomotopy τ hd t y)).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
        ext <;> simp [homotopyBlockEquiv, u, ← he])
  have hΨ_val : Ψ (t, y) = (t, z) :=
    Prod.ext rfl (flowboxHomotopy_flowboxHomotopyInv τ hd hη hη1 t z)
  have hleft : ∀ p, Ψinv (Ψ p) = p := fun p ↦
    Prod.ext rfl (flowboxHomotopyInv_flowboxHomotopy τ hd hη hη1 p.1 p.2)
  have hstrict := hΨ_at.hasStrictFDerivAt hD hn0
  have hinv_cd := (hΨ_val ▸ hΨ_at.to_localInverse hD hn0).congr_of_eventuallyEq
    (hΨ_val ▸ hstrict.localInverse_unique (Eventually.of_forall hleft))
  have hinv_fd : HasFDerivAt Ψinv ((homotopyBlockEquiv u e).symm : ℝ × E →L[ℝ] ℝ × E) (t, z) := by
    simpa [hΨ_val] using (hstrict.to_local_left_inverse (Eventually.of_forall hleft)).hasFDerivAt
  exact ⟨contDiffAt_snd.comp (t, z) hinv_cd, e, he,
    (hasFDerivAt_snd.comp (t, z) hinv_fd).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl)⟩

/-- Joint $C^n$ regularity of `(t, z) ↦ flowboxHomotopyInv τ h t z` for `1 ≤ n`. -/
theorem contDiff_flowboxHomotopyInv {n : ℕ∞} (hn : 1 ≤ n) (τ : ℝ) {h : E → E} {η : ℝ}
    (hh : ContDiff ℝ n h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη1 : η < 1) : ContDiff ℝ n (fun p : ℝ × E ↦ flowboxHomotopyInv τ h p.1 p.2) :=
  contDiff_iff_contDiffAt.2 fun p ↦
    (contDiffAt_and_hasFDerivAt_flowboxHomotopyInv hn τ hh hη hη1 p.1 p.2).1

/-- Joint $C^n$ regularity of `flowboxVectorField τ h` for `1 ≤ n`. -/
theorem contDiff_flowboxVectorField {n : ℕ∞} (hn : 1 ≤ n) (τ : ℝ) {h : E → E} {η : ℝ}
    (hh : ContDiff ℝ n h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη1 : η < 1) : ContDiff ℝ n (flowboxVectorField τ h) := by
  have hchi' : ContDiff ℝ n (fun p : ℝ × E ↦ deriv (rescaledTransitionBump τ) p.1) :=
    (((contDiff_rescaledTransitionBump (n := (⊤ : ℕ∞)) τ).iterate_deriv 1).of_le
      (mod_cast le_top)).comp (contDiff_fst (E := ℝ) (F := E))
  have hinv := contDiff_flowboxHomotopyInv hn τ hh hη hη1
  exact (contDiff_const (c := (1 : ℝ))).prodMk (hchi'.smul ((hh.comp hinv).sub hinv))

/-- Every curve `t ↦ (t, flowboxHomotopy τ h t y)` solves `γ' = flowboxVectorField τ h ∘ γ`. -/
theorem hasDerivAt_prod_flowboxHomotopy (τ : ℝ) {h : E → E} {η : ℝ}
    (hd : Differentiable ℝ h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη1 : η < 1) (y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, flowboxHomotopy τ h s y))
      (flowboxVectorField τ h (t, flowboxHomotopy τ h t y)) t := by
  have hchi := ((contDiff_rescaledTransitionBump (n := 1) τ).differentiable (by simp) t).hasDerivAt
  have hH : HasDerivAt (fun s : ℝ ↦ flowboxHomotopy τ h s y)
      (deriv (rescaledTransitionBump τ) t • (h y - y)) t := by
    rw [funext fun s ↦ flowboxHomotopy_eq_add τ h s y]
    exact (hchi.smul_const (h y - y)).const_add y
  have hinv := flowboxHomotopyInv_flowboxHomotopy τ hd hη hη1 t y
  exact (HasDerivAt.prodMk (hasDerivAt_id t) hH).congr_deriv (by
    ext <;> simp [flowboxVectorField_def, hinv])

/-- Every `t ↦ (t, flowboxHomotopy τ h t y)` is a global integral curve of `flowboxVectorField`. -/
theorem isMIntegralCurve_flowboxHomotopy (τ : ℝ) {h : E → E} {η : ℝ}
    (hd : Differentiable ℝ h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη1 : η < 1) (y : E) :
    IsMIntegralCurve (I := 𝓘(ℝ, ℝ × E)) (fun t : ℝ ↦ (t, flowboxHomotopy τ h t y))
      (flowboxVectorField τ h) :=
  fun t ↦ (hasDerivAt_prod_flowboxHomotopy τ hd hη hη1 y t).hasFDerivAt.hasMFDerivAt

/-- Maximal flow of `flowboxVectorField τ h` from `(0, y)` is `(t, flowboxHomotopy τ h t y)`. -/
theorem flowOf_flowboxVectorField {τ : ℝ} (hτ : 0 < τ) {h : E → E} {η : ℝ}
    (hh : ContDiff ℝ 1 h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη1 : η < 1) (t : ℝ) (y : E) :
    TauCeti.flowOf (I := 𝓘(ℝ, ℝ × E)) (flowboxVectorField τ h) t (0, y) =
      (t, flowboxHomotopy τ h t y) := by
  have hv : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent 1 (fun p : ℝ × E ↦
      (⟨p, flowboxVectorField τ h p⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_flowboxVectorField le_rfl τ hh hη hη1)
  simpa only [flowboxHomotopy_zero hτ] using
    TauCeti.flowOf_eq_of_isMIntegralCurve (I := 𝓘(ℝ, ℝ × E)) hv
      (isMIntegralCurve_flowboxHomotopy τ (hh.differentiable one_ne_zero) hη hη1 y) t

/-- At time `τ > 0`, the maximal flow of `flowboxVectorField τ h` carries `(0, y)` to `(τ, h y)`. -/
theorem flowOf_flowboxVectorField_self {τ : ℝ} (hτ : 0 < τ) {h : E → E} {η : ℝ}
    (hh : ContDiff ℝ 1 h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη1 : η < 1) (y : E) :
    TauCeti.flowOf (I := 𝓘(ℝ, ℝ × E)) (flowboxVectorField τ h) τ (0, y) = (τ, h y) := by
  rw [flowOf_flowboxVectorField hτ hh hη hη1 τ y, flowboxHomotopy_self hτ]

omit [CompleteSpace E] in
/-- Global $C^0$ bound: `‖W(t, z) - (1, 0)‖ ≤ (C₁ / τ) * M₀` when `‖h y - y‖ ≤ M₀`. -/
theorem norm_flowboxVectorField_sub_le {τ : ℝ} (hτ : 0 < τ) {h : E → E} {M₀ : ℝ}
    (hM₀ : ∀ y, ‖h y - y‖ ≤ M₀) (t : ℝ) (z : E) :
    ‖flowboxVectorField τ h (t, z) - ((1 : ℝ), (0 : E))‖ ≤ (transitionBumpDerivBound / τ) * M₀ := by
  have heq : flowboxVectorField τ h (t, z) - ((1 : ℝ), (0 : E)) =
      (0, deriv (rescaledTransitionBump τ) t •
        (h (flowboxHomotopyInv τ h t z) - flowboxHomotopyInv τ h t z)) := by
    ext <;> simp [flowboxVectorField_def]
  rw [heq, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_deriv_rescaledTransitionBump_le hτ t) (hM₀ _)
    (norm_nonneg _) (div_nonneg transitionBumpDerivBound_nonneg hτ.le)

private theorem norm_fderiv_flowboxVectorField_sub_le_of_lt_one {τ : ℝ} (hτ : 0 < τ) {h : E → E}
    {η M₀ : ℝ} (hh : ContDiff ℝ 1 h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1)
    (hM₀ : ∀ y, ‖h y - y‖ ≤ M₀) (t : ℝ) (z : E) :
    ‖fderiv ℝ (fun p : ℝ × E ↦ flowboxVectorField τ h p - ((1 : ℝ), (0 : E))) (t, z)‖ ≤
      (transitionBumpSecondDerivBound / τ ^ 2 +
        (transitionBumpDerivBound / τ) ^ 2 * (η * (1 - η)⁻¹)) * M₀ +
        (transitionBumpDerivBound / τ) * (η * (1 - η)⁻¹) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have h1η : 0 < 1 - η := sub_pos.2 hη1
  have hC1 := transitionBumpDerivBound_nonneg; have hC2 := transitionBumpSecondDerivBound_nonneg
  set y := flowboxHomotopyInv τ h t z; set g : E → E := fun w ↦ h w - w
  set χ' := deriv (rescaledTransitionBump τ) t
  set χ'' := deriv (deriv (rescaledTransitionBump τ)) t; set u := χ' • g y
  obtain ⟨_, e, he, hinv_fd⟩ :=
    contDiffAt_and_hasFDerivAt_flowboxHomotopyInv le_rfl τ hh hη hη1 t z
  have hinv_norm : ‖(e.symm : E →L[ℝ] E)‖ ≤ (1 - η)⁻¹ := by
    obtain ⟨e', he', hnorm'⟩ := exists_equiv_homotopySpaceDeriv τ hη hη1 t y
    simpa only [ContinuousLinearEquiv.coe_injective (he.trans he'.symm)] using hnorm'
  have hg_comp_fd :=
    ((hh.differentiable one_ne_zero y).hasFDerivAt.sub (hasFDerivAt_id y)).comp (t, z) hinv_fd
  have hchi'_fd : HasFDerivAt (fun p : ℝ × E ↦ deriv (rescaledTransitionBump τ) p.1)
      (χ'' • ContinuousLinearMap.fst ℝ ℝ E) (t, z) :=
    ((((contDiff_rescaledTransitionBump (n := (⊤ : ℕ∞)) τ).iterate_deriv 1).differentiable
      (by simp) t).hasDerivAt.comp_hasFDerivAt (t, z)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := (t, z)))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [χ'', mul_comm])
  have hsub_eq : (fun p : ℝ × E ↦ flowboxVectorField τ h p - ((1 : ℝ), (0 : E))) =
      fun p : ℝ × E ↦ ((0 : ℝ), deriv (rescaledTransitionBump τ) p.1 •
        g (flowboxHomotopyInv τ h p.1 p.2)) := by ext p <;> simp [flowboxVectorField_def, g]
  let L : (ℝ × E) →L[ℝ] (ℝ × E) := (ContinuousLinearMap.inr ℝ ℝ E).comp
    ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (χ'' • g y) +
      χ' • ((fderiv ℝ h y - ContinuousLinearMap.id ℝ E).comp
        ((e.symm : E →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ ℝ E -
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight u))))
  have hfull_fd : HasFDerivAt (fun p : ℝ × E ↦ ((0 : ℝ), deriv (rescaledTransitionBump τ) p.1 •
      g (flowboxHomotopyInv τ h p.1 p.2))) L (t, z) :=
    ((hasFDerivAt_const (0 : ℝ) (t, z)).prodMk (hchi'_fd.smul hg_comp_fd)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
        ext <;> simp [L, y, g, χ', u, smul_smul, mul_comm, add_comm])
  rw [hsub_eq, hfull_fd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨dt, dz⟩ ↦ ?_
  have hdt : |dt| ≤ ‖(dt, dz)‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (dt, dz)
  have hdz : ‖dz‖ ≤ ‖(dt, dz)‖ := norm_snd_le (dt, dz)
  have hχ' := abs_deriv_rescaledTransitionBump_le hτ t
  have hχ'' := abs_deriv_deriv_rescaledTransitionBump_le hτ t; have hgy := hM₀ y
  have hu : ‖u‖ ≤ (transitionBumpDerivBound / τ) * M₀ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
  have harg : ‖dz - dt • u‖ ≤ ‖dz‖ + |dt| * ((transitionBumpDerivBound / τ) * M₀) := by
    calc ‖dz - dt • u‖ ≤ ‖dz‖ + |dt| * ‖u‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le dz (dt • u)
      _ ≤ _ := by gcongr
  have hterm1 :
      ‖(dt * χ'') • g y‖ ≤ (transitionBumpSecondDerivBound / τ ^ 2) * M₀ * ‖(dt, dz)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact (by gcongr : |dt| * |χ''| * ‖g y‖ ≤
      ‖(dt, dz)‖ * (transitionBumpSecondDerivBound / τ ^ 2) * M₀).trans_eq (by ring)
  have hterm2 : ‖χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e.symm (dz - dt • u))‖ ≤
      ((transitionBumpDerivBound / τ) * (η * (1 - η)⁻¹)) * ‖dz‖ +
        ((transitionBumpDerivBound / τ) ^ 2 * (η * (1 - η)⁻¹)) * M₀ * |dt| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |χ'| * ‖(fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e.symm (dz - dt • u))‖
        ≤ |χ'| * (η * ((1 - η)⁻¹ * ‖dz - dt • u‖)) := mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul (hη y)
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg _))) (norm_nonneg _) hη0)
          (abs_nonneg _)
      _ ≤ (transitionBumpDerivBound / τ) *
            (η * ((1 - η)⁻¹ * (‖dz‖ + |dt| * ((transitionBumpDerivBound / τ) * M₀)))) := by
          gcongr
      _ = _ := by ring
  have hval : L (dt, dz) = ((0 : ℝ), (dt * χ'') • g y +
      χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e.symm (dz - dt • u))) := by
    ext <;> simp [L, smul_smul]; module
  rw [hval, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have hlin1 := mul_le_mul_of_nonneg_left hdz (by positivity :
    0 ≤ (transitionBumpDerivBound / τ) * (η * (1 - η)⁻¹))
  have hlin2 := mul_le_mul_of_nonneg_left hdt (by positivity :
    0 ≤ (transitionBumpDerivBound / τ) ^ 2 * (η * (1 - η)⁻¹) * M₀)
  linarith [norm_add_le ((dt * χ'') • g y)
    (χ' • (fderiv ℝ h y - ContinuousLinearMap.id ℝ E) (e.symm (dz - dt • u)))]

/-- $C^1$ derivative bound for `flowboxVectorField τ h - (1, 0)` when `η ≤ 1 / 2`. -/
theorem norm_fderiv_flowboxVectorField_sub_le {τ : ℝ} (hτ : 0 < τ) {h : E → E} {η M₀ : ℝ}
    (hh : ContDiff ℝ 1 h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη_half : η ≤ 1 / 2) (hM₀ : ∀ y, ‖h y - y‖ ≤ M₀) (t : ℝ) (z : E) :
    ‖fderiv ℝ (fun p : ℝ × E ↦ flowboxVectorField τ h p - ((1 : ℝ), (0 : E))) (t, z)‖ ≤
      ((transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / τ ^ 2 +
        2 * transitionBumpDerivBound / τ) * (M₀ + η) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have h1η : 0 < 1 - η := by linarith
  have hinv_le : (1 - η)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h1η]; linarith
  have hprod_le : η * (1 - η)⁻¹ ≤ 1 :=
    (mul_le_mul hη_half hinv_le (inv_nonneg.2 h1η.le) (by norm_num)).trans (by norm_num)
  have h2η : η * (1 - η)⁻¹ ≤ 2 * η := by linarith [mul_le_mul_of_nonneg_left hinv_le hη0]
  have hbase := norm_fderiv_flowboxVectorField_sub_le_of_lt_one hτ hh hη (by linarith) hM₀ t z
  have hC1 := transitionBumpDerivBound_nonneg; have hC2 := transitionBumpSecondDerivBound_nonneg
  have hstep : (transitionBumpSecondDerivBound / τ ^ 2 +
      (transitionBumpDerivBound / τ) ^ 2 * (η * (1 - η)⁻¹)) * M₀ +
      (transitionBumpDerivBound / τ) * (η * (1 - η)⁻¹) ≤
      ((transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / τ ^ 2) * M₀ +
      (2 * transitionBumpDerivBound / τ) * η :=
    (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hprod_le (by positivity)) _) hM₀_nn)
      (mul_le_mul_of_nonneg_left h2η (by positivity))).trans_eq (by ring)
  nlinarith [hbase.trans hstep,
    mul_nonneg (by positivity : 0 ≤ 2 * transitionBumpDerivBound / τ) hM₀_nn,
    mul_nonneg (by positivity :
      0 ≤ (transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / τ ^ 2) hη0]

/-- Global Lipschitz bound for `flowboxVectorField τ h` when `‖h - id‖ ≤ M₀` and `η ≤ 1 / 2`. -/
theorem lipschitzWith_flowboxVectorField {τ : ℝ} (hτ : 0 < τ) {h : E → E} {η M₀ : ℝ}
    (hh : ContDiff ℝ 1 h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη_half : η ≤ 1 / 2) (hM₀ : ∀ y, ‖h y - y‖ ≤ M₀) :
    LipschitzWith (Real.toNNReal (((transitionBumpSecondDerivBound +
      transitionBumpDerivBound ^ 2) / τ ^ 2 + 2 * transitionBumpDerivBound / τ) * (M₀ + η)))
      (flowboxVectorField τ h) := by
  have hdiff : Differentiable ℝ (fun p : ℝ × E ↦ flowboxVectorField τ h p - ((1 : ℝ), (0 : E))) :=
    ((contDiff_flowboxVectorField le_rfl τ hh hη (by linarith)).sub
      (contDiff_const (c := ((1 : ℝ), (0 : E))))).differentiable one_ne_zero
  have hlip := lipschitzWith_of_nnNorm_fderiv_le (C := Real.toNNReal _) hdiff fun p ↦ by
    have hfd := norm_fderiv_flowboxVectorField_sub_le hτ hh hη hη_half hM₀ p.1 p.2
    rw [Prod.mk.eta] at hfd; exact (Real.le_toNNReal_iff_coe_le ((norm_nonneg _).trans hfd)).2 hfd
  exact LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by
    simpa [dist_eq_norm] using hlip.dist_le_mul p₁ p₂

/-- Uniqueness of integral curves of `flowboxVectorField τ h` on `[0, τ]`. -/
theorem eqOn_flowboxHomotopy_of_hasDerivWithinAt {τ : ℝ} (hτ : 0 < τ) {h : E → E} {η M₀ : ℝ}
    (hh : ContDiff ℝ 1 h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη_half : η ≤ 1 / 2) (hM₀ : ∀ y, ‖h y - y‖ ≤ M₀) {γ : ℝ → ℝ × E} {y : E}
    (hγc : ContinuousOn γ (Icc 0 τ))
    (hγd : ∀ t ∈ Ico 0 τ, HasDerivWithinAt γ (flowboxVectorField τ h (γ t)) (Ici t) t)
    (hγ0 : γ 0 = (0, y)) :
    EqOn γ (fun t ↦ (t, flowboxHomotopy τ h t y)) (Icc 0 τ) ∧ γ τ = (τ, h y) := by
  have heq : EqOn γ (fun t ↦ (t, flowboxHomotopy τ h t y)) (Icc 0 τ) :=
    ODE_solution_unique (v := fun _ p ↦ flowboxVectorField τ h p)
      (fun _ ↦ lipschitzWith_flowboxVectorField hτ hh hη hη_half hM₀) hγc hγd
      (continuous_id.prodMk ((contDiff_flowboxHomotopy τ hh).continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn
      (fun t _ ↦ (hasDerivAt_prod_flowboxHomotopy τ (hh.differentiable one_ne_zero) hη
        (by linarith) y t).hasDerivWithinAt) (by simp [hγ0, flowboxHomotopy_zero hτ])
  exact ⟨heq, by rw [heq (right_mem_Icc.2 hτ.le)]; dsimp only; rw [flowboxHomotopy_self hτ]⟩

omit [CompleteSpace E] in
/-- If `h` fixes `(closedBall c r)ᶜ` (`r ≥ 0`) and `‖Dh - id‖ ≤ η`, then `‖h y - y‖ ≤ η * r`. -/
theorem norm_sub_self_le_of_support_subset_closedBall {h : E → E} {η : ℝ}
    (hd : Differentiable ℝ h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ y ∉ Metric.closedBall c r, h y = y) (y : E) :
    ‖h y - y‖ ≤ η * r := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  by_cases hy : y ∈ Metric.closedBall c r
  · rcases subsingleton_or_nontrivial E with hE | hE
    · rw [Subsingleton.elim (h y - y) 0, norm_zero]; exact mul_nonneg hη0 hr
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ : ℝ := ε / (η + 1); have hδ : 0 < δ := div_pos hε (by linarith); set d := ‖y - c‖
      obtain ⟨u, hu1, hyu⟩ : ∃ u : E, ‖u‖ = 1 ∧ y - c = d • u := by
        by_cases hyc : y = c
        · obtain ⟨v, hv⟩ := exists_ne (0 : E)
          exact ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)], by simp [d, hyc]⟩
        · have hd_ne : d ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hyc)
          exact ⟨d⁻¹ • (y - c), by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ hd_ne], by rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]⟩
      set z := c + (r + δ) • u
      have hz_out : z ∉ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith), hu1, mul_one]; linarith
      have hd_le : d ≤ r := by simpa [d, dist_eq_norm] using hy
      have hdist : ‖y - z‖ ≤ r + δ := by
        have hzy : z - y = (r + δ - d) • u := by
          rw [show c + (r + δ) • u - y = (r + δ) • u - (y - c) by abel, hyu, ← sub_smul]
        rw [norm_sub_rev, hzy, norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
        linarith [norm_nonneg (y - c)]
      have hdm : ‖h y - y‖ ≤ η * ‖y - z‖ := by
        have h := (lipschitzWith_sub_id hd hη).dist_le_mul y z
        simp only [dist_eq_norm, sub_eq_zero.2 (hsupp z hz_out), sub_zero] at h
        exact h
      have hηδ : η * δ ≤ ε := by
        rw [show η * δ = (η / (η + 1)) * ε from by simp only [δ]; ring]
        exact mul_le_of_le_one_left hε.le ((div_le_one (by linarith)).2 (by linarith))
      linarith [hdm.trans (mul_le_mul_of_nonneg_left hdist hη0)]
  · rw [sub_eq_zero.2 (hsupp y hy), norm_zero]; exact mul_nonneg hη0 hr

omit [CompleteSpace E] in
/-- Bounded support `K` yields `R ≥ 0` (independent of `h`) with `‖h y - y‖ ≤ η * R`. -/
theorem exists_radius_norm_sub_self_le_of_isBounded {K : Set E} (hK : Bornology.IsBounded K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {h : E → E} {η : ℝ}, Differentiable ℝ h →
      (∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) →
      (∀ y ∉ K, h y = y) → ∀ y, ‖h y - y‖ ≤ η * R := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : E)
  exact ⟨max R 0, le_max_right _ _, fun hd hη hsupp y ↦
    norm_sub_self_le_of_support_subset_closedBall hd hη (le_max_right _ _)
      (fun z hz ↦ hsupp z fun hzK ↦
        hz (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hzK))) y⟩

/-- Supremum-form $C^1$-smallness bound for `flowboxVectorField τ h - (1, 0)`. -/
theorem flowboxVectorField_C1_bound {τ : ℝ} (hτ : 0 < τ) {h : E → E} {η : ℝ}
    (hh : ContDiff ℝ 1 h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη_half : η ≤ 1 / 2) (hbdd : BddAbove (Set.range fun y ↦ ‖h y - y‖)) (t : ℝ) (z : E) :
    ‖flowboxVectorField τ h (t, z) - ((1 : ℝ), (0 : E))‖ ≤
        (transitionBumpDerivBound / τ) * sSup (Set.range fun y ↦ ‖h y - y‖) ∧
      ‖fderiv ℝ (fun p : ℝ × E ↦ flowboxVectorField τ h p - ((1 : ℝ), (0 : E))) (t, z)‖ ≤
        ((transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / τ ^ 2 +
          2 * transitionBumpDerivBound / τ) * (sSup (Set.range fun y ↦ ‖h y - y‖) + η) :=
  ⟨norm_flowboxVectorField_sub_le hτ (fun y ↦ le_csSup hbdd (mem_range_self y)) t z,
    norm_fderiv_flowboxVectorField_sub_le hτ hh hη hη_half
      (fun y ↦ le_csSup hbdd (mem_range_self y)) t z⟩

/-- Closed-ball $C^1$-smallness bound (`r ≤ 1`, `η ≤ 1 / 2`): $C^0$ and $C^1$ norms `≤ C(τ) * η`. -/
theorem flowboxVectorField_C1_bound_closedBall {τ : ℝ} (hτ : 0 < τ) {h : E → E} {η : ℝ}
    (hh : ContDiff ℝ 1 h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη_half : η ≤ 1 / 2) {c : E} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hsupp : ∀ y ∉ Metric.closedBall c r, h y = y) (t : ℝ) (z : E) :
    ‖flowboxVectorField τ h (t, z) - ((1 : ℝ), (0 : E))‖ ≤ ((transitionBumpDerivBound / τ) +
        2 * ((transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / τ ^ 2 +
          2 * transitionBumpDerivBound / τ)) * η ∧
      ‖fderiv ℝ (fun p : ℝ × E ↦ flowboxVectorField τ h p - ((1 : ℝ), (0 : E))) (t, z)‖ ≤
        ((transitionBumpDerivBound / τ) + 2 * ((transitionBumpSecondDerivBound +
          transitionBumpDerivBound ^ 2) / τ ^ 2 + 2 * transitionBumpDerivBound / τ)) * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  have hM₀ : ∀ y, ‖h y - y‖ ≤ η := fun y ↦
    (norm_sub_self_le_of_support_subset_closedBall (hh.differentiable one_ne_zero) hη hr0 hsupp y
      ).trans (mul_le_of_le_one_right hη0 hr1)
  have hC1 := transitionBumpDerivBound_nonneg; have hC2 := transitionBumpSecondDerivBound_nonneg
  have hA : 0 ≤ transitionBumpDerivBound / τ := by positivity
  have hB : 0 ≤ (transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / τ ^ 2 +
      2 * transitionBumpDerivBound / τ := by positivity
  exact ⟨(norm_flowboxVectorField_sub_le hτ hM₀ t z).trans (by nlinarith),
    (norm_fderiv_flowboxVectorField_sub_le hτ hh hη hη_half hM₀ t z).trans (by nlinarith)⟩

end Contraction
end FlowboxVectorField

/-! ### 3. Chart transfer and disjoint multi-box composition -/

section Transfer

variable {E : Type*} [NormedAddCommGroup E]
  {H : Type*} [TopologicalSpace H] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {I : ModelWithCorners ℝ E' H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pushforward perturbation of `X` on `M` across `Φ`, agreeing with `X` off `Φ.target`. -/
def transferFlowboxPerturbation [NormedSpace ℝ E] (τ : ℝ)
    (Φ : OpenPartialHomeomorph (ℝ × E) M) (h : E → E)
    (X : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x := by
  classical
  exact if x ∈ Φ.target then
    VectorField.mpullbackWithin I 𝓘(ℝ, ℝ × E) Φ.symm (flowboxVectorField τ h) Φ.target x
  else X x

/-- Definitional equality for `Dynamics.transferFlowboxPerturbation`. -/
lemma transferFlowboxPerturbation_def [NormedSpace ℝ E] (τ : ℝ)
    (Φ : OpenPartialHomeomorph (ℝ × E) M) (h : E → E) (X : (x : M) → TangentSpace I x) (x : M) :
    transferFlowboxPerturbation τ Φ h X x = (by
      classical
      exact if x ∈ Φ.target then
        VectorField.mpullbackWithin I 𝓘(ℝ, ℝ × E) Φ.symm (flowboxVectorField τ h) Φ.target x
      else X x) := rfl

/-- Outside `Φ.target`, `transferFlowboxPerturbation` agrees with `X`. -/
theorem transferFlowboxPerturbation_of_notMem_target [NormedSpace ℝ E] (τ : ℝ)
    (Φ : OpenPartialHomeomorph (ℝ × E) M) (h : E → E) (X : (x : M) → TangentSpace I x)
    {x : M} (hx : x ∉ Φ.target) : transferFlowboxPerturbation τ Φ h X x = X x := by
  classical
  simp [transferFlowboxPerturbation_def, hx]

section ChartAux
variable {H₁ : Type*} [TopologicalSpace H₁] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {H₂ : Type*} [TopologicalSpace H₂] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

private lemma mpullbackWithin_symm_apply_eq_mfderiv {Φ : OpenPartialHomeomorph M₁ M₂}
    (hΦ : Φ.MDifferentiable I₁ I₂) (V : (x : M₁) → TangentSpace I₁ x) {p : M₁} (hp : p ∈ Φ.source) :
    VectorField.mpullbackWithin I₂ I₁ Φ.symm V Φ.target (Φ p) = mfderiv I₁ I₂ Φ p (V p) := by
  have hx : Φ p ∈ Φ.target := Φ.map_source hp
  have hmfd : mfderivWithin I₂ I₁ Φ.symm Φ.target (Φ p) = mfderiv I₂ I₁ Φ.symm (Φ p) :=
    mfderivWithin_eq_mfderiv (Φ.open_target.uniqueMDiffWithinAt hx) (hΦ.symm.mdifferentiableAt hx)
  have hinv : (mfderiv I₂ I₁ Φ.symm (Φ p)).inverse = ((hΦ.symm.mfderiv hx).symm : _ →L[ℝ] _) :=
    ContinuousLinearMap.inverse_equiv (hΦ.symm.mfderiv hx)
  rw [VectorField.mpullbackWithin_apply, hmfd, hinv]
  change mfderiv I₁ I₂ Φ (Φ.symm (Φ p)) (V (Φ.symm (Φ p))) = mfderiv I₁ I₂ Φ p (V p)
  rw [Φ.left_inv hp]

private lemma mdifferentiable_of_contMDiffOn_two {Φ : OpenPartialHomeomorph M₁ M₂}
    (hΦ : ContMDiffOn I₁ I₂ 2 Φ Φ.source) (hΦ_inv : ContMDiffOn I₂ I₁ 2 Φ.symm Φ.target) :
    Φ.MDifferentiable I₁ I₂ :=
  ⟨fun p hp ↦ (hΦ p hp).mdifferentiableWithinAt (by positivity),
   fun w hw ↦ (hΦ_inv w hw).mdifferentiableWithinAt (by positivity)⟩
end ChartAux

/-- Evaluation of `transferFlowboxPerturbation` at `Φ p` for `p ∈ Φ.source`. -/
theorem transferFlowboxPerturbation_apply_chart [NormedSpace ℝ E] (τ : ℝ)
    {Φ : OpenPartialHomeomorph (ℝ × E) M} (hΦ : Φ.MDifferentiable 𝓘(ℝ, ℝ × E) I)
    (h : E → E) (X : (x : M) → TangentSpace I x) {p : ℝ × E} (hp : p ∈ Φ.source) :
    transferFlowboxPerturbation τ Φ h X (Φ p) =
      mfderiv 𝓘(ℝ, ℝ × E) I Φ p (flowboxVectorField τ h p) := by
  classical
  simp only [transferFlowboxPerturbation_def, Φ.map_source hp, ↓reduceIte]
  exact mpullbackWithin_symm_apply_eq_mfderiv hΦ (flowboxVectorField τ h) hp

/-- Compactness of the perturbed support `Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K)`. -/
theorem isCompact_transferFlowboxSupport (τ : ℝ) {Φ : OpenPartialHomeomorph (ℝ × E) M}
    {K : Set E} (hK : IsCompact K) (hsub : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Φ.source) :
    IsCompact (Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K)) :=
  (isCompact_Icc.prod hK).image_of_continuousOn (Φ.continuousOn.mono hsub)

section TransferComplete

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Support containment: `transferFlowboxPerturbation` equals `X` off `Φ '' ([τ/4, 3τ/4] × K)`. -/
theorem transferFlowboxPerturbation_eq_of_notMem_support {τ : ℝ} (hτ : 0 < τ)
    {Φ : OpenPartialHomeomorph (ℝ × E) M} (hΦ : Φ.MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1)
    {K : Set E} (hK : ∀ y ∉ K, h y = y) {X : (x : M) → TangentSpace I x}
    (hX : ∀ p ∈ Φ.source, mfderiv 𝓘(ℝ, ℝ × E) I Φ p ((1 : ℝ), (0 : E)) = X (Φ p))
    {x : M} (hx : x ∉ Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K)) :
    transferFlowboxPerturbation τ Φ h X x = X x := by
  by_cases hxt : x ∈ Φ.target
  · set p := Φ.symm x; have hp : p ∈ Φ.source := Φ.map_target hxt
    have hΦp : Φ p = x := Φ.right_inv hxt
    have hW : flowboxVectorField τ h p = ((1 : ℝ), (0 : E)) := by
      by_cases hpK : p.2 ∈ K
      · rcases not_and_or.1 (fun hI ↦ hx ⟨p, ⟨hI, hpK⟩, hΦp⟩) with hlt | hlt
        · exact flowboxVectorField_eq_of_le hτ h (le_of_not_ge hlt) p.2
        · exact flowboxVectorField_eq_of_ge hτ h (le_of_not_ge hlt) p.2
      · exact flowboxVectorField_eq_of_notMem τ hd hη hη1 hK p.1 hpK
    rw [← hΦp, transferFlowboxPerturbation_apply_chart τ hΦ h X hp, hW, hX p hp]
  · exact transferFlowboxPerturbation_of_notMem_target τ Φ h X hxt

/-- Regularity: `transferFlowboxPerturbation τ Φ h X` is $C^1$ on `M`. -/
theorem contMDiff_transferFlowboxPerturbation [T2Space M] [IsManifold I 1 M] [CompleteSpace E']
    {τ : ℝ} (hτ : 0 < τ) {Φ : OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × E) I 2 Φ Φ.source)
    (hΦ_inv : ContMDiffOn I 𝓘(ℝ, ℝ × E) 2 Φ.symm Φ.target)
    {h : E → E} {η : ℝ} (hh : ContDiff ℝ 1 h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1)
    {K : Set E} (hK_comp : IsCompact K) (hK_supp : ∀ y ∉ K, h y = y)
    (hsub : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Φ.source) {X : (x : M) → TangentSpace I x}
    (hX_cd : ContMDiff I I.tangent 1 (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hX : ∀ p ∈ Φ.source, mfderiv 𝓘(ℝ, ℝ × E) I Φ p ((1 : ℝ), (0 : E)) = X (Φ p)) :
    ContMDiff I I.tangent 1
      (fun x : M ↦ (⟨x, transferFlowboxPerturbation τ Φ h X x⟩ : TangentBundle I M)) := by
  classical
  have hd := hh.differentiable one_ne_zero; have hΦd := mdifferentiable_of_contMDiffOn_two hΦ hΦ_inv
  have hS_closed : IsClosed (Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K)) :=
    (isCompact_transferFlowboxSupport τ hK_comp hsub).isClosed
  have hW_cd : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent 1
      (fun p : ℝ × E ↦ (⟨p, flowboxVectorField τ h p⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_flowboxVectorField le_rfl τ hh hη hη1)
  intro x₀
  by_cases hx₀ : x₀ ∈ Φ.target
  · have hinv_mfd : (mfderivWithin I 𝓘(ℝ, ℝ × E) Φ.symm Φ.target x₀).IsInvertible := by
      rw [mfderivWithin_eq_mfderiv (Φ.open_target.uniqueMDiffWithinAt hx₀)
        (hΦd.symm.mdifferentiableAt hx₀)]
      exact ContinuousLinearMap.isInvertible_equiv (f := hΦd.symm.mfderiv hx₀)
    have hpb := (ContMDiffWithinAt.mpullbackWithin_vectorField (m := 1) (n := 2) (t := Φ.source)
      (s := Φ.target) (V := flowboxVectorField τ h) (f := Φ.symm)
      (hW_cd (Φ.symm x₀)).contMDiffWithinAt (hΦ_inv x₀ hx₀) hinv_mfd hx₀
      Φ.open_target.uniqueMDiffOn le_rfl (fun _ hy ↦ Φ.map_target hy)).contMDiffAt
      (Φ.open_target.mem_nhds hx₀)
    exact hpb.congr_of_eventuallyEq <| Filter.eventually_of_mem (Φ.open_target.mem_nhds hx₀)
      fun x hx ↦ by simp [transferFlowboxPerturbation_def, hx]
  · exact (hX_cd x₀).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (hS_closed.isOpen_compl.mem_nhds fun ⟨p, hpS, hpe⟩ ↦
        hx₀ (hpe ▸ Φ.map_source (hsub hpS))) fun x hx ↦ by
        simp only [transferFlowboxPerturbation_eq_of_notMem_support hτ hΦd hd hη hη1 hK_supp hX hx]

/-- Integral curves of `transferFlowboxPerturbation` along `t ↦ Φ (t, flowboxHomotopy τ h t y)`. -/
theorem isMIntegralCurveOn_transferFlowboxPerturbation (τ : ℝ)
    {Φ : OpenPartialHomeomorph (ℝ × E) M} (hΦ : Φ.MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1)
    (X : (x : M) → TangentSpace I x) {y : E} {s : Set ℝ}
    (hs : ∀ t ∈ s, (t, flowboxHomotopy τ h t y) ∈ Φ.source) :
    IsMIntegralCurveOn (fun t : ℝ ↦ Φ (t, flowboxHomotopy τ h t y))
      (transferFlowboxPerturbation τ Φ h X) s :=
  ((isMIntegralCurve_flowboxHomotopy τ hd hη hη1 y).isMIntegralCurveOn s).map_of_mfderiv_eq
    (fun t ht ↦ hΦ.mdifferentiableAt (hs t ht))
    (fun t ht ↦ (transferFlowboxPerturbation_apply_chart τ hΦ h X (hs t ht)).symm)

private lemma flowboxHomotopy_mem_of_convex {τ : ℝ} (hτ : 0 < τ) {h : E → E} {η : ℝ}
    (hd : Differentiable ℝ h) (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hη1 : η < 1) {K : Set E} (hK_conv : Convex ℝ K) (hK_supp : ∀ y ∉ K, h y = y)
    {y : E} (hy : y ∈ K) (t : ℝ) : flowboxHomotopy τ h t y ∈ K := by
  have hh_inj : Function.Injective h := by
    simpa only [show flowboxHomotopy τ h τ = h from funext (flowboxHomotopy_self hτ h)] using
      (flowboxHomotopy_bijective τ hd hη hη1 τ).injective
  have hhy : h y ∈ K := by
    by_contra hnot; have heq := hh_inj (hK_supp (h y) hnot); rw [heq] at hnot; exact hnot hy
  rw [flowboxHomotopy_def]
  exact hK_conv hy hhy (sub_nonneg.2 (rescaledTransitionBump_le_one τ t))
    (rescaledTransitionBump_nonneg τ t) (sub_add_cancel _ _)

/-- Convex-support integral curves of `transferFlowboxPerturbation` on `[0, τ]`. -/
theorem isMIntegralCurveOn_transferFlowboxPerturbation_of_convex {τ : ℝ} (hτ : 0 < τ)
    {Φ : OpenPartialHomeomorph (ℝ × E) M} (hΦ : Φ.MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : E → E} {η : ℝ} (hd : Differentiable ℝ h)
    (hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) (hη1 : η < 1)
    {K : Set E} (hK_conv : Convex ℝ K) (hK_supp : ∀ y ∉ K, h y = y)
    (hsub : Icc 0 τ ×ˢ K ⊆ Φ.source) (X : (x : M) → TangentSpace I x) {y : E} (hy : y ∈ K) :
    IsMIntegralCurveOn (fun t : ℝ ↦ Φ (t, flowboxHomotopy τ h t y))
      (transferFlowboxPerturbation τ Φ h X) (Icc 0 τ) ∧
      Φ (0, flowboxHomotopy τ h 0 y) = Φ (0, y) ∧ Φ (τ, flowboxHomotopy τ h τ y) = Φ (τ, h y) :=
  ⟨isMIntegralCurveOn_transferFlowboxPerturbation τ hΦ hd hη hη1 X fun t ht ↦
      hsub ⟨ht, flowboxHomotopy_mem_of_convex hτ hd hη hη1 hK_conv hK_supp hy t⟩,
    by rw [flowboxHomotopy_zero hτ], by rw [flowboxHomotopy_self hτ]⟩

private theorem exists_eta_normedSpace_C1_lt_aux
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : ℝ} (hτ : 0 < τ)
    {K : Set E} (hK : IsCompact K) {Θ : OpenPartialHomeomorph (ℝ × E) F}
    (hsub : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Θ.source) (hΘ : ContDiffOn ℝ 2 Θ Θ.source)
    (hΘ_inv : ContDiffOn ℝ 2 Θ.symm Θ.target) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ (h : E → E), ContDiff ℝ 1 h →
      (∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) → (∀ y ∉ K, h y = y) →
      ∀ z ∈ Θ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K),
        ‖fderiv ℝ Θ (Θ.symm z) (flowboxVectorField τ h (Θ.symm z) - ((1 : ℝ), (0 : E)))‖ < ε ∧
        ‖fderiv ℝ (fun w : F ↦ fderiv ℝ Θ (Θ.symm w)
          (flowboxVectorField τ h (Θ.symm w) - ((1 : ℝ), (0 : E)))) z‖ < ε := by
  set S : Set F := Θ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K)
  have hS_comp : IsCompact S := isCompact_transferFlowboxSupport τ hK hsub
  have hS_tgt : S ⊆ Θ.target := fun z ⟨p, hp, hpe⟩ ↦ hpe ▸ Θ.map_source (hsub hp)
  obtain ⟨R, hR0, hR⟩ := exists_radius_norm_sub_self_le_of_isBounded hK.isBounded
  have hDF_cont : ContinuousOn (fun z : F ↦ fderiv ℝ Θ (Θ.symm z)) S :=
    (hΘ.continuousOn_fderiv_of_isOpen Θ.open_source (by simp)).comp
      (Θ.symm.continuousOn.mono hS_tgt) fun _ ⟨p, hp, hpe⟩ ↦ by
        rw [← hpe, Θ.left_inv (hsub hp)]; exact hsub hp
  have hcomp_cd : ContDiffOn ℝ 1 (fun w : F ↦ fderiv ℝ Θ (Θ.symm w)) Θ.target :=
    (hΘ.fderiv_of_isOpen Θ.open_source le_rfl).comp (hΘ_inv.of_le (by norm_cast))
      (fun _ hz ↦ Θ.map_target hz)
  have hB1 := hS_comp.bddAbove_image hDF_cont.norm
  have hB2 := hS_comp.bddAbove_image
    ((hcomp_cd.continuousOn_fderiv_of_isOpen Θ.open_target le_rfl).mono hS_tgt).norm
  have hB3 := hS_comp.bddAbove_image
    ((hΘ_inv.continuousOn_fderiv_of_isOpen Θ.open_target (by simp)).mono hS_tgt).norm
  set B1 := max 0 (sSup ((fun z : F ↦ ‖fderiv ℝ Θ (Θ.symm z)‖) '' S))
  set B2 := max 0 (sSup ((fun z : F ↦ ‖fderiv ℝ (fun w : F ↦ fderiv ℝ Θ (Θ.symm w)) z‖) '' S))
  set B3 := max 0 (sSup ((fun z : F ↦ ‖fderiv ℝ Θ.symm z‖) '' S))
  set C0 := transitionBumpDerivBound / τ * R
  set C1 := ((transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / τ ^ 2 +
    2 * transitionBumpDerivBound / τ) * (R + 1)
  set Ktot := B1 * C0 + B2 * C0 + B1 * B3 * C1 + 1
  have hB1_nn : 0 ≤ B1 := le_max_left _ _; have hB2_nn : 0 ≤ B2 := le_max_left _ _
  have hB3_nn : 0 ≤ B3 := le_max_left _ _; have hC1_nn := transitionBumpDerivBound_nonneg
  have hC2_nn := transitionBumpSecondDerivBound_nonneg
  have ⟨hC0_nn, hC1'_nn, hKtot⟩ : 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 < Ktot :=
    ⟨by positivity, by positivity, by positivity⟩
  refine ⟨min (1 / 2) (ε / (2 * Ktot)), lt_min (by norm_num) (div_pos hε (by positivity)),
    min_le_left _ _, fun h hh hη hsupp x hx ↦ ?_⟩
  set η := min (1 / 2) (ε / (2 * Ktot)); have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hM₀ : ∀ y, ‖h y - y‖ ≤ η * R := fun y ↦ hR (hh.differentiable one_ne_zero) hη hsupp y
  have hx_tgt : x ∈ Θ.target := hS_tgt hx
  have hW0 : ‖flowboxVectorField τ h (Θ.symm x) - ((1 : ℝ), (0 : E))‖ ≤ C0 * η :=
    (norm_flowboxVectorField_sub_le hτ hM₀ (Θ.symm x).1 (Θ.symm x).2).trans_eq
      (by simp only [C0]; ring)
  have hW1 : ‖fderiv ℝ (fun q : ℝ × E ↦ flowboxVectorField τ h q - ((1 : ℝ), (0 : E)))
      (Θ.symm x)‖ ≤ C1 * η :=
    (norm_fderiv_flowboxVectorField_sub_le hτ hh hη hη_half hM₀ (Θ.symm x).1
      (Θ.symm x).2).trans_eq (by simp only [C1]; ring)
  have hb1 : ‖fderiv ℝ Θ (Θ.symm x)‖ ≤ B1 :=
    (le_csSup hB1 (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hb2 : ‖fderiv ℝ (fun w : F ↦ fderiv ℝ Θ (Θ.symm w)) x‖ ≤ B2 :=
    (le_csSup hB2 (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hb3 : ‖fderiv ℝ Θ.symm x‖ ≤ B3 :=
    (le_csSup hB3 (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hbound0 : ‖fderiv ℝ Θ (Θ.symm x) (flowboxVectorField τ h (Θ.symm x) - ((1 : ℝ), (0 : E)))‖ ≤
      Ktot * η := by
    have hle : ‖fderiv ℝ Θ (Θ.symm x) (flowboxVectorField τ h (Θ.symm x) - ((1 : ℝ), (0 : E)))‖ ≤
        B1 * (C0 * η) := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    nlinarith [mul_nonneg hB2_nn hC0_nn, mul_nonneg (mul_nonneg hB1_nn hB3_nn) hC1'_nn]
  have hfd_eq : fderiv ℝ (fun z : F ↦
      fderiv ℝ Θ (Θ.symm z) (flowboxVectorField τ h (Θ.symm z) - ((1 : ℝ), (0 : E)))) x =
      (fderiv ℝ Θ (Θ.symm x)).comp ((fderiv ℝ (fun q : ℝ × E ↦ flowboxVectorField τ h q -
          ((1 : ℝ), (0 : E))) (Θ.symm x)).comp (fderiv ℝ Θ.symm x)) +
      (fderiv ℝ (fun w : F ↦ fderiv ℝ Θ (Θ.symm w)) x).flip
        (flowboxVectorField τ h (Θ.symm x) - ((1 : ℝ), (0 : E))) :=
    (((hcomp_cd.differentiableOn one_ne_zero x hx_tgt).differentiableAt
      (Θ.open_target.mem_nhds hx_tgt)).hasFDerivAt.clm_apply
      ((((contDiff_flowboxVectorField le_rfl τ hh hη (by linarith)).sub
        (contDiff_const (c := ((1 : ℝ), (0 : E))))).differentiable one_ne_zero
          (Θ.symm x)).hasFDerivAt.comp x ((hΘ_inv.differentiableOn (by positivity) x
            hx_tgt).differentiableAt (Θ.open_target.mem_nhds hx_tgt)).hasFDerivAt)).fderiv
  have hbound1 : ‖fderiv ℝ (fun z : F ↦
      fderiv ℝ Θ (Θ.symm z) (flowboxVectorField τ h (Θ.symm z) - ((1 : ℝ), (0 : E)))) x‖ ≤
      Ktot * η := by
    rw [hfd_eq]
    have h1 : ‖(fderiv ℝ Θ (Θ.symm x)).comp ((fderiv ℝ (fun q : ℝ × E ↦ flowboxVectorField τ h q -
        ((1 : ℝ), (0 : E))) (Θ.symm x)).comp (fderiv ℝ Θ.symm x))‖ ≤ B1 * (C1 * η * B3) :=
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans (by gcongr)
    have h2 : ‖(fderiv ℝ (fun w : F ↦ fderiv ℝ Θ (Θ.symm w)) x).flip
        (flowboxVectorField τ h (Θ.symm x) - ((1 : ℝ), (0 : E)))‖ ≤ B2 * (C0 * η) :=
      ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])).trans
        (by gcongr)
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    nlinarith [mul_nonneg hB1_nn hC0_nn]
  have hKη : Ktot * η < ε :=
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) hKtot.le).trans_eq (by field_simp)).trans_lt
      (half_lt_self hε)
  exact ⟨hbound0.trans_lt hKη, hbound1.trans_lt hKη⟩

/-- Uniform chart-$C^1$ smallness on `M`: there exists `η > 0` (independent of `h`) controlling
both the $C^0$ and $C^1$ norms of `X̃ - X` in a covering $C^2$ chart `ψ`. -/
theorem exists_eta_transferFlowboxPerturbation_chart_C1_lt
    {τ : ℝ} (hτ : 0 < τ) {K : Set E} (hK : IsCompact K)
    {Φ : OpenPartialHomeomorph (ℝ × E) M} (hsub : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Φ.source)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × E) I 2 Φ Φ.source)
    (hΦ_inv : ContMDiffOn I 𝓘(ℝ, ℝ × E) 2 Φ.symm Φ.target)
    {ψ : OpenPartialHomeomorph M E'} (hψ_src : Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K) ⊆ ψ.source)
    (hψ : ContMDiffOn I 𝓘(ℝ, E') 2 ψ ψ.source) (hψ_inv : ContMDiffOn 𝓘(ℝ, E') I 2 ψ.symm ψ.target)
    {X : (x : M) → TangentSpace I x}
    (hX : ∀ p ∈ Φ.source, mfderiv 𝓘(ℝ, ℝ × E) I Φ p ((1 : ℝ), (0 : E)) = X (Φ p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ (h : E → E), ContDiff ℝ 1 h →
      (∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) → (∀ y ∉ K, h y = y) →
      ∀ z ∈ ψ.target,
        let Δ : E' → E' := fun w ↦ NormedSpace.fromTangentSpace w
          (VectorField.mpullbackWithin 𝓘(ℝ, E') I ψ.symm
            (fun u ↦ transferFlowboxPerturbation τ Φ h X u - X u) ψ.target w)
        ‖Δ z‖ < ε ∧ ‖fderiv ℝ Δ z‖ < ε := by
  let Θ : OpenPartialHomeomorph (ℝ × E) E' := Φ.trans ψ
  have hsubΘ : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Θ.source :=
    fun p hp ↦ ⟨hsub hp, hψ_src ⟨p, hp, rfl⟩⟩
  have hΘ : ContDiffOn ℝ 2 Θ Θ.source :=
    (contMDiffOn_iff_contDiffOn.1 (hψ.comp (hΦ.mono inter_subset_left) fun _ hp ↦ hp.2)).congr
      fun _ _ ↦ rfl
  have hΘ_inv : ContDiffOn ℝ 2 Θ.symm Θ.target :=
    (contMDiffOn_iff_contDiffOn.1 (hΦ_inv.comp (hψ_inv.mono inter_subset_left)
      fun _ hz ↦ hz.2)).congr fun _ _ ↦ rfl
  obtain ⟨η, hη_pos, hη_half, haux⟩ := exists_eta_normedSpace_C1_lt_aux hτ hK hsubΘ hΘ hΘ_inv hε
  refine ⟨η, hη_pos, hη_half, fun h hh hη hsupp z hz ↦ ?_⟩
  have hΦd := mdifferentiable_of_contMDiffOn_two hΦ hΦ_inv
  have hψd := mdifferentiable_of_contMDiffOn_two hψ hψ_inv
  set Δ : E' → E' := fun w ↦ NormedSpace.fromTangentSpace w
    (VectorField.mpullbackWithin 𝓘(ℝ, E') I ψ.symm
      (fun u ↦ transferFlowboxPerturbation τ Φ h X u - X u) ψ.target w)
  change ‖Δ z‖ < ε ∧ ‖fderiv ℝ Δ z‖ < ε
  set SΘ : Set E' := Θ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K)
  have hSΘ_closed : IsClosed SΘ := (isCompact_transferFlowboxSupport τ hK hsubΘ).isClosed
  by_cases hzS : z ∈ SΘ
  · have hzΘ : z ∈ Θ.target := by rcases hzS with ⟨p, hp, rfl⟩; exact Θ.map_source (hsubΘ hp)
    have hev : Δ =ᶠ[𝓝 z] fun w : E' ↦
        fderiv ℝ Θ (Θ.symm w) (flowboxVectorField τ h (Θ.symm w) - ((1 : ℝ), (0 : E))) := by
      filter_upwards [Θ.open_target.mem_nhds hzΘ] with w hw
      set p := Θ.symm w; have hpΘ : p ∈ Θ.source := Θ.map_target hw
      have hΦp_src : Φ p ∈ ψ.source := by simpa [Θ] using hpΘ.2
      have hw_eq : ψ (Φ p) = w := by
        change ψ (Φ (Φ.symm (ψ.symm w))) = w; rw [Φ.right_inv hw.2, ψ.right_inv hw.1]
      have hdiff_Φ : transferFlowboxPerturbation τ Φ h X (Φ p) - X (Φ p) =
          mfderiv 𝓘(ℝ, ℝ × E) I Φ p (flowboxVectorField τ h p - ((1 : ℝ), (0 : E))) := by
        rw [transferFlowboxPerturbation_apply_chart τ hΦd h X hpΘ.1, ← hX p hpΘ.1]
        exact ((mfderiv 𝓘(ℝ, ℝ × E) I Φ p).map_sub (flowboxVectorField τ h p)
          ((1 : ℝ), (0 : E))).symm
      have hm := mpullbackWithin_symm_apply_eq_mfderiv hψd
        (fun u ↦ transferFlowboxPerturbation τ Φ h X u - X u) hΦp_src
      have hcomp := DFunLike.congr_fun (mfderiv_comp p (hψd.mdifferentiableAt hΦp_src)
        (hΦd.mdifferentiableAt hpΘ.1)) (flowboxVectorField τ h p - ((1 : ℝ), (0 : E)))
      change mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E') (ψ ∘ Φ) p _ =
        mfderiv I 𝓘(ℝ, E') ψ (Φ p) (mfderiv 𝓘(ℝ, ℝ × E) I Φ p _) at hcomp
      have hΘ_eq : mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E') (ψ ∘ Φ) p = mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E') Θ p :=
        Filter.EventuallyEq.mfderiv_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
      dsimp only [Δ]; rw [← hw_eq, hm, hdiff_Φ, ← hcomp, hΘ_eq, mfderiv_eq_fderiv]; rfl
    rw [hev.eq_of_nhds, hev.fderiv_eq]; exact haux h hh hη hsupp z hzS
  · have hev : Δ =ᶠ[𝓝 z] fun _ : E' ↦ (0 : E') := by
      filter_upwards [(ψ.open_target.sdiff hSΘ_closed).mem_nhds ⟨hz, hzS⟩] with w hw
      have hw_not : ψ.symm w ∉ Φ '' (Icc (τ / 4) (3 * τ / 4) ×ˢ K) := fun ⟨p, hp, hpe⟩ ↦
        hw.2 ⟨p, hp, show ψ (Φ p) = w by rw [hpe, ψ.right_inv hw.1]⟩
      have hzero := transferFlowboxPerturbation_eq_of_notMem_support hτ hΦd
        (hh.differentiable one_ne_zero) hη (by linarith) hsupp hX hw_not
      simp [Δ, VectorField.mpullbackWithin_apply, hzero]
    rw [hev.eq_of_nhds, hev.fderiv_eq]; simp [hε]

private lemma mpullbackWithin_refl_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : (w : F) → TangentSpace 𝓘(ℝ, F) w) (X : F → F) (w : F) :
    NormedSpace.fromTangentSpace w (VectorField.mpullbackWithin 𝓘(ℝ, F) 𝓘(ℝ, F)
      (OpenPartialHomeomorph.refl F).symm
      (fun u ↦ V u - (NormedSpace.fromTangentSpace u).symm (X u))
      (OpenPartialHomeomorph.refl F).target w) = NormedSpace.fromTangentSpace w (V w) - X w := by
  simp [VectorField.mpullbackWithin_apply, map_sub]

/-- Uniform $C^1$-smallness in a normed space `F`: `∃ η > 0` (independent of `h`) giving
`‖X̃ x - X x‖ < ε` and `‖D(X̃ - X) x‖ < ε` for all `x ∈ F`. -/
theorem exists_eta_transferFlowboxPerturbation_normedSpace_C1_lt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : ℝ} (hτ : 0 < τ) {K : Set E} (hK : IsCompact K)
    {Φ : OpenPartialHomeomorph (ℝ × E) F} (hsub : Icc (τ / 4) (3 * τ / 4) ×ˢ K ⊆ Φ.source)
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hΦ_inv : ContDiffOn ℝ 2 Φ.symm Φ.target)
    {X : F → F} (hX : ∀ p ∈ Φ.source, fderiv ℝ Φ p ((1 : ℝ), (0 : E)) = X (Φ p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ (h : E → E), ContDiff ℝ 1 h →
      (∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ E‖ ≤ η) → (∀ y ∉ K, h y = y) → ∀ x : F,
        let Δ : F → F := fun z ↦ NormedSpace.fromTangentSpace z
          (transferFlowboxPerturbation τ Φ h
            (fun w ↦ (NormedSpace.fromTangentSpace w).symm (X w)) z) - X z
        ‖Δ x‖ < ε ∧ ‖fderiv ℝ Δ x‖ < ε := by
  set X' : (w : F) → TangentSpace 𝓘(ℝ, F) w := fun w ↦ (NormedSpace.fromTangentSpace w).symm (X w)
  have hX' : ∀ p ∈ Φ.source, mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) Φ p ((1 : ℝ), (0 : E)) = X' (Φ p) :=
    fun p hp ↦ by
      rw [mfderiv_eq_fderiv]; exact congrArg (NormedSpace.fromTangentSpace (Φ p)).symm (hX p hp)
  obtain ⟨η, hη_pos, hη_half, hchart⟩ := exists_eta_transferFlowboxPerturbation_chart_C1_lt
    (I := 𝓘(ℝ, F)) hτ hK hsub hΦ.contMDiffOn hΦ_inv.contMDiffOn
    (ψ := OpenPartialHomeomorph.refl F) (subset_univ _) contMDiffOn_id contMDiffOn_id hX' hε
  refine ⟨η, hη_pos, hη_half, fun h hh hη hsupp x ↦ ?_⟩
  have hbd := hchart h hh hη hsupp x (mem_univ x); dsimp only at hbd ⊢
  rwa [mpullbackWithin_refl_eq_sub _ X x, funext (mpullbackWithin_refl_eq_sub _ X)] at hbd

/-- Multi-box disjoint perturbation `X(x) + ∑ k, (X̃_k(x) - X(x))` across finite flowboxes. -/
def multiTransferFlowboxPerturbation {ι : Type*} [Fintype ι] (τ : ι → ℝ)
    (Φ : ι → OpenPartialHomeomorph (ℝ × E) M) (h : ι → (E → E))
    (X : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  X x + ∑ k : ι, (transferFlowboxPerturbation (τ k) (Φ k) (h k) X x - X x)

omit [CompleteSpace E] in
/-- Definitional equality for `Dynamics.multiTransferFlowboxPerturbation`. -/
lemma multiTransferFlowboxPerturbation_def {ι : Type*} [Fintype ι] (τ : ι → ℝ)
    (Φ : ι → OpenPartialHomeomorph (ℝ × E) M) (h : ι → (E → E))
    (X : (x : M) → TangentSpace I x) (x : M) : multiTransferFlowboxPerturbation τ Φ h X x =
      X x + ∑ k : ι, (transferFlowboxPerturbation (τ k) (Φ k) (h k) X x - X x) := rfl

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma pairwise_disjoint_quarter_of_Icc {ι : Type*} {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M} {K : ι → Set E}
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc 0 (τ i) ×ˢ K i))
      (Φ j '' (Icc 0 (τ j) ×ˢ K j))) :
    Pairwise fun i j ↦ Disjoint (Φ i '' (Icc (τ i / 4) (3 * τ i / 4) ×ˢ K i))
      (Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j)) := fun i j hij ↦ (hdisj hij).mono
  (image_mono (Set.prod_mono (Icc_subset_Icc (by linarith [hτ i]) (by linarith [hτ i])) Subset.rfl))
  (image_mono (Set.prod_mono (Icc_subset_Icc (by linarith [hτ j]) (by linarith [hτ j])) Subset.rfl))

private theorem eventuallyEq_multiTransferFlowboxPerturbation [T2Space M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M} (hΦ : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : ι → (E → E)} {η : ι → ℝ} (hd : ∀ k, Differentiable ℝ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k) (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_comp : ∀ k, IsCompact (K k)) (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc (τ i / 4) (3 * τ i / 4) ×ˢ K i))
      (Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j)))
    {X : (x : M) → TangentSpace I x}
    (hX : ∀ k, ∀ p ∈ (Φ k).source, mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    (x : M) :
    (∀ k, x ∉ Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k)) ∧
        multiTransferFlowboxPerturbation τ Φ h X =ᶠ[𝓝 x] X ∨
      ∃ k₀ : ι, x ∈ Φ k₀ '' (Icc (τ k₀ / 4) (3 * τ k₀ / 4) ×ˢ K k₀) ∧
        multiTransferFlowboxPerturbation τ Φ h X =ᶠ[𝓝 x]
          transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X := by
  let S : ι → Set M := fun k ↦ Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k)
  have hS_closed : ∀ k, IsClosed (S k) := fun k ↦
    (isCompact_transferFlowboxSupport (τ k) (hK_comp k) (hsub k)).isClosed
  by_cases hx : ∃ k₀, x ∈ S k₀
  · obtain ⟨k₀, hk₀⟩ := hx; refine Or.inr ⟨k₀, hk₀, ?_⟩
    filter_upwards [(isOpen_iInter_of_finite fun k : {k : ι // k ≠ k₀} ↦
      (hS_closed k.1).isOpen_compl).mem_nhds (by simpa only [mem_iInter, mem_compl_iff] using
        fun ⟨k, hne⟩ hxk ↦ (hdisj hne.symm).notMem_of_mem_left hk₀ hxk)] with z hz
    simp only [mem_iInter, mem_compl_iff, Subtype.forall] at hz
    rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_single k₀ (fun k _ hne ↦ by
      rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ k) (hΦ k) (hd k) (hη k) (hη1 k)
        (hK_supp k) (hX k) (hz k hne), sub_self]) (fun hk0 ↦ absurd (Finset.mem_univ k₀) hk0)]; abel
  · push Not at hx; refine Or.inl ⟨hx, ?_⟩
    filter_upwards [(isOpen_iInter_of_finite fun k ↦ (hS_closed k).isOpen_compl).mem_nhds
      (by simpa only [mem_iInter, mem_compl_iff] using hx)] with z hz
    simp only [mem_iInter, mem_compl_iff] at hz
    rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_zero fun k _ ↦ by
      rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ k) (hΦ k) (hd k) (hη k) (hη1 k)
        (hK_supp k) (hX k) (hz k), sub_self], add_zero]

/-- Regularity: `multiTransferFlowboxPerturbation τ Φ h X` is $C^1$ on `M`. -/
theorem contMDiff_multiTransferFlowboxPerturbation [T2Space M] [IsManifold I 1 M]
    [CompleteSpace E'] {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × E) I 2 (Φ k) (Φ k).source)
    (hΦ_inv : ∀ k, ContMDiffOn I 𝓘(ℝ, ℝ × E) 2 (Φ k).symm (Φ k).target)
    {h : ι → (E → E)} {η : ι → ℝ} (hh : ∀ k, ContDiff ℝ 1 (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k) (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_comp : ∀ k, IsCompact (K k)) (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc 0 (τ i) ×ˢ K i))
      (Φ j '' (Icc 0 (τ j) ×ˢ K j)))
    {X : (x : M) → TangentSpace I x}
    (hX_cd : ContMDiff I I.tangent 1 (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hX : ∀ k, ∀ p ∈ (Φ k).source, mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p)) :
    ContMDiff I I.tangent 1
      (fun x : M ↦ (⟨x, multiTransferFlowboxPerturbation τ Φ h X x⟩ : TangentBundle I M)) := by
  intro x
  rcases eventuallyEq_multiTransferFlowboxPerturbation hτ
      (fun k ↦ mdifferentiable_of_contMDiffOn_two (hΦ k) (hΦ_inv k))
      (fun k ↦ (hh k).differentiable one_ne_zero) hη hη1 hK_comp hK_supp hsub
      (pairwise_disjoint_quarter_of_Icc hτ hdisj) hX x with ⟨_, hev⟩ | ⟨k₀, _, hev⟩
  · exact (hX_cd x).congr_of_eventuallyEq (hev.mono fun z hz ↦ by simp [hz])
  · exact (contMDiff_transferFlowboxPerturbation (hτ k₀) (hΦ k₀) (hΦ_inv k₀) (hh k₀) (hη k₀)
      (hη1 k₀) (hK_comp k₀) (hK_supp k₀) (hsub k₀) hX_cd (hX k₀) x).congr_of_eventuallyEq
      (hev.mono fun z hz ↦ by simp [hz])

/-- Integral curves of `multiTransferFlowboxPerturbation` across each box `k₀`. -/
theorem isMIntegralCurveOn_multiTransferFlowboxPerturbation
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M} (hΦ : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : ι → (E → E)} {η : ι → ℝ} (hd : ∀ k, Differentiable ℝ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k) (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc 0 (τ i) ×ˢ K i))
      (Φ j '' (Icc 0 (τ j) ×ˢ K j)))
    {X : (x : M) → TangentSpace I x}
    (hX : ∀ k, ∀ p ∈ (Φ k).source, mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    (k₀ : ι) {y : E} (hy : y ∈ K k₀) (hK₀_conv : Convex ℝ (K k₀))
    (hsub₀ : Icc 0 (τ k₀) ×ˢ K k₀ ⊆ (Φ k₀).source) :
    IsMIntegralCurveOn (fun t : ℝ ↦ Φ k₀ (t, flowboxHomotopy (τ k₀) (h k₀) t y))
      (multiTransferFlowboxPerturbation τ Φ h X) (Icc 0 (τ k₀)) := by
  have hsingle := (isMIntegralCurveOn_transferFlowboxPerturbation_of_convex (hτ k₀) (hΦ k₀) (hd k₀)
    (hη k₀) (hη1 k₀) hK₀_conv (hK_supp k₀) hsub₀ X hy).1
  intro t ht
  have htK : (t, flowboxHomotopy (τ k₀) (h k₀) t y) ∈ Icc 0 (τ k₀) ×ˢ K k₀ :=
    ⟨ht, flowboxHomotopy_mem_of_convex (hτ k₀) (hd k₀) (hη k₀) (hη1 k₀) hK₀_conv (hK_supp k₀) hy t⟩
  have heq : multiTransferFlowboxPerturbation τ Φ h X
      (Φ k₀ (t, flowboxHomotopy (τ k₀) (h k₀) t y)) =
      transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X
        (Φ k₀ (t, flowboxHomotopy (τ k₀) (h k₀) t y)) := by
    rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_single k₀ (fun k _ hne ↦ by
      have hnot : Φ k₀ (t, flowboxHomotopy (τ k₀) (h k₀) t y) ∉
          Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k) := fun hmem ↦
        (hdisj hne.symm).notMem_of_mem_left ⟨_, htK, rfl⟩ (image_mono (Set.prod_mono
          (Icc_subset_Icc (by linarith [hτ k]) (by linarith [hτ k])) Subset.rfl) hmem)
      rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ k) (hΦ k) (hd k) (hη k) (hη1 k)
        (hK_supp k) (hX k) hnot, sub_self]) (fun hk0 ↦ absurd (Finset.mem_univ k₀) hk0)]; abel
  have hd_t := hsingle t ht; rwa [← heq] at hd_t

/-- Multi-box uniform chart-$C^1$ smallness on `M` for finitely many disjoint flowboxes. -/
theorem exists_eta_multiTransferFlowboxPerturbation_chart_C1_lt [T2Space M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {K : ι → Set E} (hK : ∀ k, IsCompact (K k)) {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    (hΦ : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × E) I 2 (Φ k) (Φ k).source)
    (hΦ_inv : ∀ k, ContMDiffOn I 𝓘(ℝ, ℝ × E) 2 (Φ k).symm (Φ k).target)
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc 0 (τ i) ×ˢ K i))
      (Φ j '' (Icc 0 (τ j) ×ˢ K j)))
    {ψ : OpenPartialHomeomorph M E'}
    (hψ_src : ∀ k, Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k) ⊆ ψ.source)
    (hψ : ContMDiffOn I 𝓘(ℝ, E') 2 ψ ψ.source) (hψ_inv : ContMDiffOn 𝓘(ℝ, E') I 2 ψ.symm ψ.target)
    {X : (x : M) → TangentSpace I x}
    (hX : ∀ k, ∀ p ∈ (Φ k).source, mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ (h : ι → E → E), (∀ k, ContDiff ℝ 1 (h k)) →
        (∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η) →
        (∀ k, ∀ y ∉ K k, h k y = y) → ∀ z ∈ ψ.target,
          let Δ : E' → E' := fun w ↦ NormedSpace.fromTangentSpace w
            (VectorField.mpullbackWithin 𝓘(ℝ, E') I ψ.symm
              (fun u ↦ multiTransferFlowboxPerturbation τ Φ h X u - X u) ψ.target w)
          ‖Δ z‖ < ε ∧ ‖fderiv ℝ Δ z‖ < ε := by
  choose ηf hη_pos hη_half hη_bound using fun k ↦
    exists_eta_transferFlowboxPerturbation_chart_C1_lt (hτ k) (hK k) (hsub k)
      (hΦ k) (hΦ_inv k) (hψ_src k) hψ hψ_inv (hX k) hε
  let η : ℝ := if hne : (Finset.univ : Finset ι).Nonempty then Finset.univ.inf' hne ηf else 1 / 2
  have hη_pos' : 0 < η := by
    dsimp only [η]; split_ifs with hne
    exacts [(Finset.lt_inf'_iff hne).2 fun k _ ↦ hη_pos k, by norm_num]
  have hη_half' : η ≤ 1 / 2 := by
    dsimp only [η]; split_ifs with hne
    exacts [(Finset.inf'_le ηf hne.choose_spec).trans (hη_half hne.choose), le_rfl]
  have hη_le : ∀ k, η ≤ ηf k := fun k ↦ by
    dsimp only [η]; split_ifs with hne
    exacts [Finset.inf'_le ηf (Finset.mem_univ k), absurd ⟨k, Finset.mem_univ k⟩ hne]
  refine ⟨η, hη_pos', hη_half', fun h hh hη hsupp z hz ↦ ?_⟩
  set Δ : E' → E' := fun w ↦ NormedSpace.fromTangentSpace w
    (VectorField.mpullbackWithin 𝓘(ℝ, E') I ψ.symm
      (fun u ↦ multiTransferFlowboxPerturbation τ Φ h X u - X u) ψ.target w)
  change ‖Δ z‖ < ε ∧ ‖fderiv ℝ Δ z‖ < ε
  rcases eventuallyEq_multiTransferFlowboxPerturbation hτ
      (fun k ↦ mdifferentiable_of_contMDiffOn_two (hΦ k) (hΦ_inv k))
      (fun k ↦ (hh k).differentiable one_ne_zero) hη (fun _ ↦ by linarith) hK hsupp hsub
      (pairwise_disjoint_quarter_of_Icc hτ hdisj) hX (ψ.symm z) with ⟨_, hev⟩ | ⟨k₀, _, hev⟩
  · have hev0 : Δ =ᶠ[𝓝 z] fun _ : E' ↦ (0 : E') :=
      ((ψ.symm.continuousAt (ψ.symm_source ▸ hz)).eventually hev).mono fun w hwu ↦ by
        simp [Δ, VectorField.mpullbackWithin_apply, hwu]
    rw [hev0.eq_of_nhds, hev0.fderiv_eq]; simp [hε]
  · have hevk : Δ =ᶠ[𝓝 z] fun w : E' ↦ NormedSpace.fromTangentSpace w
        (VectorField.mpullbackWithin 𝓘(ℝ, E') I ψ.symm
          (fun u ↦ transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X u - X u) ψ.target w) :=
      ((ψ.symm.continuousAt (ψ.symm_source ▸ hz)).eventually hev).mono fun w hw ↦ by
        simp [Δ, VectorField.mpullbackWithin_apply, hw]
    rw [hevk.eq_of_nhds, hevk.fderiv_eq]
    exact hη_bound k₀ (h k₀) (hh k₀) (fun y ↦ (hη k₀ y).trans (hη_le k₀)) (hsupp k₀) z hz

/-- Multi-box uniform $C^1$-smallness in a normed space `F` for finitely many disjoint flowboxes. -/
theorem exists_eta_multiTransferFlowboxPerturbation_normedSpace_C1_lt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {K : ι → Set E} (hK : ∀ k, IsCompact (K k)) {Φ : ι → OpenPartialHomeomorph (ℝ × E) F}
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    (hΦ : ∀ k, ContDiffOn ℝ 2 (Φ k) (Φ k).source)
    (hΦ_inv : ∀ k, ContDiffOn ℝ 2 (Φ k).symm (Φ k).target)
    (hdisj : Pairwise fun i j ↦ Disjoint (Φ i '' (Icc 0 (τ i) ×ˢ K i))
      (Φ j '' (Icc 0 (τ j) ×ˢ K j)))
    {X : F → F} (hX : ∀ k, ∀ p ∈ (Φ k).source, fderiv ℝ (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ (h : ι → E → E), (∀ k, ContDiff ℝ 1 (h k)) →
        (∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η) →
        (∀ k, ∀ y ∉ K k, h k y = y) → ∀ x : F,
          let Δ : F → F := fun z ↦ NormedSpace.fromTangentSpace z
            (multiTransferFlowboxPerturbation τ Φ h
              (fun w ↦ (NormedSpace.fromTangentSpace w).symm (X w)) z) - X z
          ‖Δ x‖ < ε ∧ ‖fderiv ℝ Δ x‖ < ε := by
  set X' : (w : F) → TangentSpace 𝓘(ℝ, F) w := fun w ↦ (NormedSpace.fromTangentSpace w).symm (X w)
  have hX' : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) (Φ k) p ((1 : ℝ), (0 : E)) = X' (Φ k p) := fun k p hp ↦ by
    rw [mfderiv_eq_fderiv]; exact congrArg (NormedSpace.fromTangentSpace (Φ k p)).symm (hX k p hp)
  obtain ⟨η, hη_pos, hη_half, hchart⟩ := exists_eta_multiTransferFlowboxPerturbation_chart_C1_lt
    (I := 𝓘(ℝ, F)) hτ hK hsub (fun k ↦ (hΦ k).contMDiffOn) (fun k ↦ (hΦ_inv k).contMDiffOn)
    hdisj (ψ := OpenPartialHomeomorph.refl F) (fun _ ↦ subset_univ _)
    contMDiffOn_id contMDiffOn_id hX' hε
  refine ⟨η, hη_pos, hη_half, fun h hh hη hsupp x ↦ ?_⟩
  have hbd := hchart h hh hη hsupp x (mem_univ x); dsimp only at hbd ⊢
  rwa [mpullbackWithin_refl_eq_sub _ X x, funext (mpullbackWithin_refl_eq_sub _ X)] at hbd

end TransferComplete
end Transfer

/-! ### 4. Concrete one-dimensional witness -/

section Witness

/-- Concrete smooth bump-shift diffeomorphism on `ℝ`, supported in `[-1, 1]`, shifting `0 ↦ c`. -/
def witnessBumpShift (c y : ℝ) : ℝ := y + c * transitionBump (1 - 3 * y ^ 2 / 4)

/-- Definitional equality for `Dynamics.witnessBumpShift`. -/
lemma witnessBumpShift_def (c y : ℝ) :
    witnessBumpShift c y = y + c * transitionBump (1 - 3 * y ^ 2 / 4) := rfl

/-- Concrete nontrivial witness of `Dynamics.flowboxVectorField` on `ℝ × ℝ`. -/
theorem exists_nontrivial_flowboxVectorField_witness :
    ∃ (h : ℝ → ℝ) (c : ℝ), c ≠ 0 ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 / 2) ∧
      (∀ y ∉ Metric.closedBall (0 : ℝ) 1, h y = y) ∧
      TauCeti.flowOf (I := 𝓘(ℝ, ℝ × ℝ)) (flowboxVectorField 1 h) 1 (0, 0) = (1, c) ∧
      (∀ p : ℝ × ℝ, p ∉ Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Metric.closedBall (0 : ℝ) 1 →
        flowboxVectorField 1 h p = (1, 0)) ∧
      (∀ t z : ℝ,
        ‖flowboxVectorField 1 h (t, z) - ((1 : ℝ), (0 : ℝ))‖ ≤ ((transitionBumpDerivBound / 1) +
          2 * ((transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / 1 ^ 2 +
            2 * transitionBumpDerivBound / 1)) * (1 / 2) ∧
        ‖fderiv ℝ (fun p : ℝ × ℝ ↦ flowboxVectorField 1 h p - ((1 : ℝ), (0 : ℝ))) (t, z)‖ ≤
          ((transitionBumpDerivBound / 1) +
            2 * ((transitionBumpSecondDerivBound + transitionBumpDerivBound ^ 2) / 1 ^ 2 +
              2 * transitionBumpDerivBound / 1)) * (1 / 2)) := by
  set c : ℝ := 1 / (3 * (transitionBumpDerivBound + 1))
  have hc_pos : 0 < c := by positivity [transitionBumpDerivBound_nonneg]
  set h : ℝ → ℝ := witnessBumpShift c
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h :=
    contDiff_id.add (contDiff_const.mul ((contDiff_transitionBump (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const 4))))
  have hsupp : ∀ y ∉ Metric.closedBall (0 : ℝ) 1, h y = y := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hy
    simp [h, witnessBumpShift_def, transitionBump_eq_zero_of_le
      (by nlinarith [abs_nonneg y, sq_abs y] : 1 - 3 * y ^ 2 / 4 ≤ 1 / 4)]
  have hη : ∀ y, ‖fderiv ℝ h y - ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 / 2 := fun y ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 3 * s ^ 2 / 4) (-(3 / 2) * y) y :=
      ((((by simpa using hasDerivAt_pow 2 y : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * y) y).const_mul
        (3 : ℝ)).div_const 4).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hder : HasDerivAt h
        (1 + c * (deriv transitionBump (1 - 3 * y ^ 2 / 4) * (-(3 / 2) * y))) y :=
      (hasDerivAt_id' y).add (by
        simpa only [Function.comp_def] using
          ((((contDiff_transitionBump (n := 1)).differentiable (by simp)
            (1 - 3 * y ^ 2 / 4)).hasDerivAt.comp y hlin).const_mul c))
    have hfd : fderiv ℝ h y - ContinuousLinearMap.id ℝ ℝ =
        (c * (deriv transitionBump (1 - 3 * y ^ 2 / 4) * (-(3 / 2) * y))) •
          ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun v ↦ by
      have hv : fderiv ℝ h y v =
          v * (1 + c * (deriv transitionBump (1 - 3 * y ^ 2 / 4) * (-(3 / 2) * y))) := by
        simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) hder.hasFDerivAt.fderiv
      simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, smul_eq_mul, hv]; ring
    rw [hfd, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one, abs_mul, abs_mul,
      abs_of_pos hc_pos, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2)]
    by_cases hy1 : |y| ≤ 1
    · have hb1 := abs_deriv_transitionBump_le (1 - 3 * y ^ 2 / 4)
      have hC := transitionBumpDerivBound_nonneg
      calc c * (|deriv transitionBump (1 - 3 * y ^ 2 / 4)| * (3 / 2 * |y|))
          ≤ transitionBumpDerivBound / (2 * (transitionBumpDerivBound + 1)) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul hb1 (mul_le_mul_of_nonneg_left hy1
              (by positivity)) (by positivity) hC) hc_pos.le).trans_eq
              (by simp only [c]; field_simp)
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · simp [deriv_transitionBump_eq_zero_of_le (by nlinarith [abs_nonneg y, sq_abs y] :
        1 - 3 * y ^ 2 / 4 ≤ 1 / 4)]
  have hflow : TauCeti.flowOf (I := 𝓘(ℝ, ℝ × ℝ)) (flowboxVectorField 1 h) 1 (0, 0) = (1, c) := by
    rw [flowOf_flowboxVectorField_self zero_lt_one (hh_cd.of_le (mod_cast le_top)) hη
      (by norm_num) 0]
    simp [h, witnessBumpShift_def, transitionBump_eq_one_of_ge (by norm_num : (3 / 4 : ℝ) ≤ 1)]
  refine ⟨h, c, hc_pos.ne', hh_cd, hη, hsupp, hflow, fun ⟨t, z⟩ hp ↦ ?_, fun t z ↦
    flowboxVectorField_C1_bound_closedBall zero_lt_one (hh_cd.of_le (mod_cast le_top))
      hη le_rfl zero_le_one le_rfl hsupp t z⟩
  by_cases hz : z ∈ Metric.closedBall (0 : ℝ) 1
  · rcases not_and_or.1 (fun hI ↦ hp ⟨hI, hz⟩) with hlt | hlt
    exacts [flowboxVectorField_eq_of_le zero_lt_one h (by linarith) z,
      flowboxVectorField_eq_of_ge zero_lt_one h (by linarith) z]
  · exact flowboxVectorField_eq_of_notMem 1 (hh_cd.differentiable (by simp)) hη (by norm_num)
      hsupp t hz

end Witness
end Dynamics
