module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.ODE.LyapunovComparison
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Unified Asymmetric Barrier Transformations and Fixed-Time Dynamic Surface Control

This module develops the analytical foundation for fixed-time safe tracking control under
asymmetric time-varying state constraints $-h_1(t) < x(t) < h_2(t)$ as well as unconstrained
regimes ($h_1 = h_2 \to +\infty$) in a single unified coordinate transformation, together with
fixed-time dynamic surface control (FDSC) filter dissipation and adaptive gain nonnegativity.

## Main definitions

* `PaperLib.Optimization.unifiedNTF`, `PaperLib.Optimization.unifiedNTFInv`,
  `PaperLib.Optimization.unifiedNTFEquiv`: unified asymmetric nonlinear transformation function
  $\xi = \frac{h_1 + h_2}{4} \ln \frac{h_1 + x}{h_2 - x}$, its hyperbolic-tangent inverse
  $x = \frac{h_2 - h_1}{2} + \frac{h_1 + h_2}{2} \tanh \frac{2\xi}{h_1 + h_2}$, and bundled
  equivalence `Set.Ioo (-h₁) h₂ ≃ ℝ`.
* `PaperLib.Optimization.unifiedNTFSensitivity`, `PaperLib.Optimization.unifiedNTFDrift`:
  non-autonomous ODE state sensitivity $\varphi = \frac{\partial \xi}{\partial x}$ and
  time-varying barrier drift $\psi$.
* `PaperLib.Optimization.fdscFilterRHS`: right-hand side of the fixed-time dynamic surface
  control (FDSC) filter with odd-symmetric real powers.

## Main results

* `PaperLib.Optimization.unifiedNTF_strictMonoOn`, `PaperLib.Optimization.unifiedNTFInv_strictMono`,
  `PaperLib.Optimization.unifiedNTFInv_unifiedNTF`,
  `PaperLib.Optimization.unifiedNTF_unifiedNTFInv`: strict monotonicity, midpoint evaluation, and
  left/right inverse identities.
* `PaperLib.Optimization.tendsto_unifiedNTF_left`, `PaperLib.Optimization.tendsto_unifiedNTF_right`,
  `PaperLib.Optimization.tendsto_unifiedNTF_symmetric_atTop`: boundary blow-up limits as
  $x \to (-h_1)^+$ and $x \to h_2^-$ and unconstrained convergence $\xi \to x$ as
  $h_1 = h_2 = H \to +\infty$.
* `PaperLib.Optimization.unifiedNTFInv_mem_Ioo`,
  `PaperLib.Optimization.unifiedNTFInv_mem_Icc_margin`,
  `PaperLib.Optimization.mem_Icc_margin_of_abs_unifiedNTF_le`,
  `PaperLib.Optimization.mem_Icc_margin_of_mem_Ioo_of_abs_unifiedNTF_le`,
  `PaperLib.Optimization.mem_Ioo_of_abs_unifiedNTF_le`: safe-set containment $-h_1 < x < h_2$
  with explicit exponential boundary margins from bounded transformed coordinates.
* `PaperLib.Optimization.unifiedNTFSensitivity_eq_cosh_sq`,
  `PaperLib.Optimization.one_le_unifiedNTFSensitivity`,
  `PaperLib.Optimization.unifiedNTFSensitivity_le_cosh_sq`,
  `PaperLib.Optimization.hasDerivWithinAt_unifiedNTF`,
  `PaperLib.Optimization.hasDerivAt_unifiedNTF`, `PaperLib.Optimization.hasDerivAt_unifiedNTFInv`,
  `PaperLib.Optimization.abs_unifiedNTFInv_sub_le`: sensitivity lower bound $\varphi \ge 1$, upper
  $\cosh^2$ bound, exact time-varying chain rule, and Mean-Value-Theorem tracking contraction.
* `PaperLib.Optimization.fdsc_lyapunov_deriv_le`,
  `PaperLib.Optimization.fdsc_lyapunov_deriv_le_of_eq`,
  `PaperLib.Optimization.nonneg_of_rightDeriv_nonneg_on_neg_Ico`,
  `PaperLib.Optimization.nonneg_of_rightDeriv_nonneg_on_neg`,
  `PaperLib.Optimization.exists_neg_of_neg_initial_rightDeriv_nonneg`: FDSC quadratic-plus-filter
  Lyapunov dissipation inequality, barrier-zero nonnegativity for right-differentiable adaptive
  parameter estimates, and initial-value sharpness.

## References

* S. Sastry, *Nonlinear Systems*, Springer, New York, 1999,
  DOI: 10.1007/978-1-4757-3108-8.
* F. H. Clarke, Yu. S. Ledyaev, R. J. Stern, and P. R. Wolenski,
  *Nonsmooth Analysis and Control Theory*, Springer, New York, 1998,
  DOI: 10.1007/b97650.
* A. C. J. Luo, *Discontinuous Dynamical Systems*, Springer-Verlag, Berlin, 2012,
  DOI: 10.1007/978-3-642-22461-4.
* S. P. Bhat and D. S. Bernstein, *Finite-Time Stability of Continuous Autonomous Systems*,
  SIAM J. Control Optim. 38 (2000), 751–766, DOI: 10.1137/s0363012997321358.
* S. E. Parsegov, A. E. Polyakov, and P. S. Shcherbakov, *Nonlinear fixed-time control protocol
  for uniform allocation of agents on a segment*, Doklady Mathematics 87 (2013), 133–136,
  DOI: 10.1134/s106456241301033x.
* B. Xu, Y. Liang, Y.-X. Li, and Z. Hou, *Adaptive command filtered fixed-time control of
  nonlinear systems with input quantization*, Applied Mathematics and Computation 427 (2022),
  127186, DOI: 10.1016/j.amc.2022.127186.

## Tags

barrier transformation, asymmetric state constraints, fixed-time control, dynamic surface control,
Lyapunov dissipation
-/

public section

open Filter Set Topology

namespace PaperLib.Optimization

/-! ### 1. Unified Asymmetric Nonlinear Transformation Function -/

section UnifiedNTF

/-- Unified asymmetric nonlinear transformation function (NTF) mapping `Set.Ioo (-h₁) h₂` onto
`ℝ`: `((h₁ + h₂) / 4) * Real.log ((h₁ + x) / (h₂ - x))`. -/
noncomputable def unifiedNTF (h₁ h₂ x : ℝ) : ℝ :=
  ((h₁ + h₂) / 4) * Real.log ((h₁ + x) / (h₂ - x))

/-- Inverse of `PaperLib.Optimization.unifiedNTF` mapping `ℝ` onto `Set.Ioo (-h₁) h₂`:
`(h₂ - h₁) / 2 + ((h₁ + h₂) / 2) * Real.tanh (2 * ξ / (h₁ + h₂))`. -/
noncomputable def unifiedNTFInv (h₁ h₂ ξ : ℝ) : ℝ :=
  (h₂ - h₁) / 2 + ((h₁ + h₂) / 2) * Real.tanh (2 * ξ / (h₁ + h₂))

/-- Definitional equation for `PaperLib.Optimization.unifiedNTF`. -/
lemma unifiedNTF_def (h₁ h₂ x : ℝ) :
    unifiedNTF h₁ h₂ x = ((h₁ + h₂) / 4) * Real.log ((h₁ + x) / (h₂ - x)) := by rfl

/-- Definitional equation for `PaperLib.Optimization.unifiedNTFInv`. -/
lemma unifiedNTFInv_def (h₁ h₂ ξ : ℝ) :
    unifiedNTFInv h₁ h₂ ξ =
      (h₂ - h₁) / 2 + ((h₁ + h₂) / 2) * Real.tanh (2 * ξ / (h₁ + h₂)) := by rfl

/-- `PaperLib.Optimization.unifiedNTF` vanishes at the symmetric midpoint `(h₂ - h₁) / 2`. -/
@[simp, grind =]
theorem unifiedNTF_midpoint (h₁ h₂ : ℝ) :
    unifiedNTF h₁ h₂ ((h₂ - h₁) / 2) = 0 := by
  rw [unifiedNTF_def]
  rcases eq_or_ne (h₁ + h₂) 0 with hh | hh
  · simp [hh]
  · have hnum : h₁ + (h₂ - h₁) / 2 = (h₁ + h₂) / 2 := by ring
    have hden : h₂ - (h₂ - h₁) / 2 = (h₁ + h₂) / 2 := by ring
    have hhalf : (h₁ + h₂) / 2 ≠ 0 := div_ne_zero hh two_ne_zero
    rw [hnum, hden, div_self hhalf, Real.log_one, mul_zero]

/-- In the symmetric case `h₁ = h₂ = H`, `PaperLib.Optimization.unifiedNTF` vanishes at `0`. -/
@[simp, grind =]
theorem unifiedNTF_self_zero (H : ℝ) :
    unifiedNTF H H 0 = 0 := by
  simpa using unifiedNTF_midpoint H H

/-- `PaperLib.Optimization.unifiedNTFInv` evaluates to the symmetric midpoint `(h₂ - h₁) / 2`
at `0`. -/
@[simp, grind =]
theorem unifiedNTFInv_zero (h₁ h₂ : ℝ) :
    unifiedNTFInv h₁ h₂ 0 = (h₂ - h₁) / 2 := by
  simp [unifiedNTFInv_def]

/-- `PaperLib.Optimization.unifiedNTF` is strictly increasing on `Set.Ioo (-h₁) h₂`. -/
theorem unifiedNTF_strictMonoOn (h₁ h₂ : ℝ) :
    StrictMonoOn (unifiedNTF h₁ h₂) (Set.Ioo (-h₁) h₂) := by
  intro x hx y hy hxy
  have hx1 : 0 < h₁ + x := by linarith [hx.1]
  have hx2 : 0 < h₂ - x := by linarith [hx.2]
  have hy2 : 0 < h₂ - y := by linarith [hy.2]
  have hh : 0 < h₁ + h₂ := by linarith [hx.1, hy.2]
  have hratio_pos : 0 < (h₁ + x) / (h₂ - x) := div_pos hx1 hx2
  have hratio_lt : (h₁ + x) / (h₂ - x) < (h₁ + y) / (h₂ - y) := by
    rw [div_lt_div_iff₀ hx2 hy2]
    nlinarith
  rw [unifiedNTF_def, unifiedNTF_def]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hratio_pos hratio_lt) (by positivity)

/-- `PaperLib.Optimization.unifiedNTFInv` is strictly increasing on `ℝ` whenever
`0 < h₁ + h₂`. -/
theorem unifiedNTFInv_strictMono {h₁ h₂ : ℝ} (hh : 0 < h₁ + h₂) :
    StrictMono (unifiedNTFInv h₁ h₂) := by
  intro ξ₁ ξ₂ hξ
  rw [unifiedNTFInv_def, unifiedNTFInv_def]
  have hdiv : 2 * ξ₁ / (h₁ + h₂) < 2 * ξ₂ / (h₁ + h₂) :=
    div_lt_div_of_pos_right (by linarith) hh
  linarith [mul_lt_mul_of_pos_left (Real.tanh_strictMono hdiv) (half_pos hh)]

/-- Left inverse identity: `unifiedNTFInv h₁ h₂ (unifiedNTF h₁ h₂ x) = x` for `x ∈ Ioo (-h₁) h₂`.
-/
@[simp, grind =]
theorem unifiedNTFInv_unifiedNTF {h₁ h₂ x : ℝ} (hx : x ∈ Set.Ioo (-h₁) h₂) :
    unifiedNTFInv h₁ h₂ (unifiedNTF h₁ h₂ x) = x := by
  have hx1 : 0 < h₁ + x := by linarith [hx.1]
  have hx2 : 0 < h₂ - x := by linarith [hx.2]
  have hh : 0 < h₁ + h₂ := by linarith [hx.1, hx.2]
  set r : ℝ := (h₁ + x) / (h₂ - x)
  have hr_pos : 0 < r := div_pos hx1 hx2
  have harg : 2 * unifiedNTF h₁ h₂ x / (h₁ + h₂) = Real.log r / 2 := by
    rw [unifiedNTF_def]
    field_simp [hh.ne']
    ring
  have hexp_pos : 0 < Real.exp (Real.log r / 2) := Real.exp_pos _
  have hexp_sq : Real.exp (Real.log r / 2) * Real.exp (Real.log r / 2) = r := by
    rw [← Real.exp_add, add_halves, Real.exp_log hr_pos]
  have htanh : Real.tanh (Real.log r / 2) = (r - 1) / (r + 1) := by
    rw [Real.tanh_eq, Real.exp_neg]
    have h1 : Real.exp (Real.log r / 2) - (Real.exp (Real.log r / 2))⁻¹ =
        (r - 1) / Real.exp (Real.log r / 2) := by
      field_simp [hexp_pos.ne']
      linarith [hexp_sq]
    have h2 : Real.exp (Real.log r / 2) + (Real.exp (Real.log r / 2))⁻¹ =
        (r + 1) / Real.exp (Real.log r / 2) := by
      field_simp [hexp_pos.ne']
      linarith [hexp_sq]
    rw [h1, h2, div_div_div_cancel_right₀ hexp_pos.ne']
  have hr_sub : (r - 1) / (r + 1) = (2 * x - (h₂ - h₁)) / (h₁ + h₂) := by
    dsimp [r]
    field_simp [hx2.ne', hh.ne']
    ring
  rw [unifiedNTFInv_def, harg, htanh, hr_sub]
  field_simp [hh.ne']
  ring

/-- Right inverse identity: `unifiedNTF h₁ h₂ (unifiedNTFInv h₁ h₂ ξ) = ξ` whenever
`h₁ + h₂ ≠ 0`. -/
@[simp, grind =]
theorem unifiedNTF_unifiedNTFInv {h₁ h₂ : ℝ} (hh : h₁ + h₂ ≠ 0) (ξ : ℝ) :
    unifiedNTF h₁ h₂ (unifiedNTFInv h₁ h₂ ξ) = ξ := by
  set θ : ℝ := 2 * ξ / (h₁ + h₂)
  have h1 : h₁ + unifiedNTFInv h₁ h₂ ξ = ((h₁ + h₂) / 2) * (1 + Real.tanh θ) := by
    rw [unifiedNTFInv_def]; ring
  have h2 : h₂ - unifiedNTFInv h₁ h₂ ξ = ((h₁ + h₂) / 2) * (1 - Real.tanh θ) := by
    rw [unifiedNTFInv_def]; ring
  have hhalf : (h₁ + h₂) / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hratio : (h₁ + unifiedNTFInv h₁ h₂ ξ) / (h₂ - unifiedNTFInv h₁ h₂ ξ) =
      Real.exp (2 * θ) := by
    rw [h1, h2, mul_div_mul_left _ _ hhalf, Real.one_add_tanh, Real.one_sub_tanh,
      div_div_div_cancel_right₀ hcosh, Real.exp_neg, div_inv_eq_mul, ← Real.exp_add, two_mul]
  rw [unifiedNTF_def, hratio, Real.log_exp]
  dsimp [θ]
  field_simp [hh]
  ring

/-- Bundled equivalence `Set.Ioo (-h₁) h₂ ≃ ℝ` induced by `PaperLib.Optimization.unifiedNTF`
and `PaperLib.Optimization.unifiedNTFInv` for positive barrier widths `0 < h₁` and `0 < h₂`. -/
noncomputable def unifiedNTFEquiv (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    Set.Ioo (-h₁) h₂ ≃ ℝ where
  toFun x := unifiedNTF h₁ h₂ x
  invFun ξ := ⟨unifiedNTFInv h₁ h₂ ξ, by
    have hlt1 := Real.neg_one_lt_tanh (2 * ξ / (h₁ + h₂))
    have hlt2 := Real.tanh_lt_one (2 * ξ / (h₁ + h₂))
    rw [Set.mem_Ioo, unifiedNTFInv_def]
    constructor <;> nlinarith [add_pos hh₁ hh₂]⟩
  left_inv x := Subtype.ext (unifiedNTFInv_unifiedNTF x.2)
  right_inv ξ := unifiedNTF_unifiedNTFInv (add_pos hh₁ hh₂).ne' ξ

/-- Forward application of `PaperLib.Optimization.unifiedNTFEquiv` is
`PaperLib.Optimization.unifiedNTF`. -/
@[simp, grind =]
theorem unifiedNTFEquiv_apply (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (x : Set.Ioo (-h₁) h₂) :
    unifiedNTFEquiv h₁ h₂ hh₁ hh₂ x = unifiedNTF h₁ h₂ x := by rfl

/-- Inverse application of `PaperLib.Optimization.unifiedNTFEquiv` is
`PaperLib.Optimization.unifiedNTFInv`. -/
@[simp, grind =]
theorem unifiedNTFEquiv_symm_apply (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (ξ : ℝ) :
    ((unifiedNTFEquiv h₁ h₂ hh₁ hh₂).symm ξ : ℝ) = unifiedNTFInv h₁ h₂ ξ := by rfl

/-- Order equivalence for `PaperLib.Optimization.unifiedNTFInv` when `0 < h₁ + h₂`. -/
theorem unifiedNTFInv_lt_iff {h₁ h₂ : ℝ} (hh : 0 < h₁ + h₂) {ξ₁ ξ₂ : ℝ} :
    unifiedNTFInv h₁ h₂ ξ₁ < unifiedNTFInv h₁ h₂ ξ₂ ↔ ξ₁ < ξ₂ :=
  (unifiedNTFInv_strictMono hh).lt_iff_lt

/-- Weak order equivalence for `PaperLib.Optimization.unifiedNTFInv` when `0 < h₁ + h₂`. -/
theorem unifiedNTFInv_le_iff {h₁ h₂ : ℝ} (hh : 0 < h₁ + h₂) {ξ₁ ξ₂ : ℝ} :
    unifiedNTFInv h₁ h₂ ξ₁ ≤ unifiedNTFInv h₁ h₂ ξ₂ ↔ ξ₁ ≤ ξ₂ :=
  (unifiedNTFInv_strictMono hh).le_iff_le

/-- Order equivalence for `PaperLib.Optimization.unifiedNTF` on `Set.Ioo (-h₁) h₂`. -/
theorem unifiedNTF_lt_iff {h₁ h₂ x y : ℝ}
    (hx : x ∈ Set.Ioo (-h₁) h₂) (hy : y ∈ Set.Ioo (-h₁) h₂) :
    unifiedNTF h₁ h₂ x < unifiedNTF h₁ h₂ y ↔ x < y :=
  (unifiedNTF_strictMonoOn h₁ h₂).lt_iff_lt hx hy

/-- Weak order equivalence for `PaperLib.Optimization.unifiedNTF` on `Set.Ioo (-h₁) h₂`. -/
theorem unifiedNTF_le_iff {h₁ h₂ x y : ℝ}
    (hx : x ∈ Set.Ioo (-h₁) h₂) (hy : y ∈ Set.Ioo (-h₁) h₂) :
    unifiedNTF h₁ h₂ x ≤ unifiedNTF h₁ h₂ y ↔ x ≤ y :=
  (unifiedNTF_strictMonoOn h₁ h₂).le_iff_le hx hy

/-- Swapping asymmetric bounds and negating the state negates
`PaperLib.Optimization.unifiedNTF`. -/
theorem unifiedNTF_swap_neg (h₁ h₂ x : ℝ) :
    unifiedNTF h₂ h₁ (-x) = -unifiedNTF h₁ h₂ x := by
  rw [unifiedNTF_def, unifiedNTF_def]
  have h1 : h₂ + -x = h₂ - x := sub_eq_add_neg h₂ x
  have h2 : h₁ - -x = h₁ + x := sub_neg_eq_add h₁ x
  rw [h1, h2, ← inv_div (h₁ + x) (h₂ - x), Real.log_inv, add_comm h₂ h₁]
  ring

/-- Swapping asymmetric bounds and negating the transformed coordinate negates
`PaperLib.Optimization.unifiedNTFInv`. -/
theorem unifiedNTFInv_swap_neg (h₁ h₂ ξ : ℝ) :
    unifiedNTFInv h₂ h₁ (-ξ) = -unifiedNTFInv h₁ h₂ ξ := by
  rw [unifiedNTFInv_def, unifiedNTFInv_def]
  have harg : 2 * -ξ / (h₂ + h₁) = -(2 * ξ / (h₁ + h₂)) := by rw [add_comm h₂ h₁]; ring
  rw [harg, Real.tanh_neg, add_comm h₂ h₁]
  ring

end UnifiedNTF

/-! ### 2. Boundary Limits, Unconstrained Limit, and Safe-Set Containment -/

section LimitsAndContainment

/-- As `x → (-h₁)⁺`, `PaperLib.Optimization.unifiedNTF h₁ h₂ x → -∞` whenever `0 < h₁ + h₂`. -/
theorem tendsto_unifiedNTF_left {h₁ h₂ : ℝ} (hh : 0 < h₁ + h₂) :
    Tendsto (unifiedNTF h₁ h₂) (𝓝[>] (-h₁)) atBot := by
  have hnum : Tendsto (fun x : ℝ ↦ h₁ + x) (𝓝[>] (-h₁)) (𝓝 0) := by
    have h0 : ContinuousAt (fun x : ℝ ↦ h₁ + x) (-h₁) := by fun_prop
    simpa using h0.continuousWithinAt.tendsto
  have hden : Tendsto (fun x : ℝ ↦ h₂ - x) (𝓝[>] (-h₁)) (𝓝 (h₁ + h₂)) := by
    have h0 : ContinuousAt (fun x : ℝ ↦ h₂ - x) (-h₁) := by fun_prop
    simpa [sub_neg_eq_add, add_comm] using h0.continuousWithinAt.tendsto
  have hdiv0 : Tendsto (fun x : ℝ ↦ (h₁ + x) / (h₂ - x)) (𝓝[>] (-h₁)) (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using hnum.div hden hh.ne'
  have hIoo : Set.Ioo (-h₁) h₂ ∈ 𝓝[>] (-h₁) :=
    Ioo_mem_nhdsGT (neg_lt_iff_pos_add'.mpr hh)
  have hpos : ∀ᶠ x in 𝓝[>] (-h₁), (h₁ + x) / (h₂ - x) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hIoo] with x hx
    exact div_pos (by linarith [hx.1]) (by linarith [hx.2])
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((h₁ + x) / (h₂ - x))) (𝓝[>] (-h₁)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hdiv0 hpos)
  rw [show unifiedNTF h₁ h₂ = fun x ↦ ((h₁ + h₂) / 4) * Real.log ((h₁ + x) / (h₂ - x)) from rfl]
  exact hlog.const_mul_atBot (by positivity : 0 < (h₁ + h₂) / 4)

/-- As `x → h₂⁻`, `PaperLib.Optimization.unifiedNTF h₁ h₂ x → +∞` whenever `0 < h₁ + h₂`. -/
theorem tendsto_unifiedNTF_right {h₁ h₂ : ℝ} (hh : 0 < h₁ + h₂) :
    Tendsto (unifiedNTF h₁ h₂) (𝓝[<] h₂) atTop := by
  have hnum : Tendsto (fun x : ℝ ↦ h₂ - x) (𝓝[<] h₂) (𝓝 0) := by
    have h0 : ContinuousAt (fun x : ℝ ↦ h₂ - x) h₂ := by fun_prop
    simpa using h0.continuousWithinAt.tendsto
  have hden : Tendsto (fun x : ℝ ↦ h₁ + x) (𝓝[<] h₂) (𝓝 (h₁ + h₂)) := by
    have h0 : ContinuousAt (fun x : ℝ ↦ h₁ + x) h₂ := by fun_prop
    exact h0.continuousWithinAt.tendsto
  have hdiv0 : Tendsto (fun x : ℝ ↦ (h₂ - x) / (h₁ + x)) (𝓝[<] h₂) (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using hnum.div hden hh.ne'
  have hIoo : Set.Ioo (-h₁) h₂ ∈ 𝓝[<] h₂ :=
    Ioo_mem_nhdsLT (neg_lt_iff_pos_add'.mpr hh)
  have hpos : ∀ᶠ x in 𝓝[<] h₂, (h₂ - x) / (h₁ + x) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hIoo] with x hx
    exact div_pos (by linarith [hx.2]) (by linarith [hx.1])
  have hlog_neg : Tendsto (fun x : ℝ ↦ Real.log ((h₂ - x) / (h₁ + x))) (𝓝[<] h₂) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hdiv0 hpos)
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((h₁ + x) / (h₂ - x))) (𝓝[<] h₂) atTop := by
    have hneg : Tendsto (fun x : ℝ ↦ -Real.log ((h₂ - x) / (h₁ + x))) (𝓝[<] h₂) atTop :=
      tendsto_neg_atBot_atTop.comp hlog_neg
    refine hneg.congr (fun x ↦ ?_)
    rw [← Real.log_inv, inv_div]
  rw [show unifiedNTF h₁ h₂ = fun x ↦ ((h₁ + h₂) / 4) * Real.log ((h₁ + x) / (h₂ - x)) from rfl]
  exact hlog.const_mul_atTop (by positivity : 0 < (h₁ + h₂) / 4)

/-- Unconstrained limit: for any `x : ℝ`, as symmetric bounds `H → +∞`,
`PaperLib.Optimization.unifiedNTF H H x → x`. -/
theorem tendsto_unifiedNTF_symmetric_atTop (x : ℝ) :
    Tendsto (fun H : ℝ ↦ unifiedNTF H H x) atTop (𝓝 x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hdiv0 : Tendsto (fun H : ℝ ↦ x / H) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hne0 : ∀ᶠ H : ℝ in atTop, x / H ∈ ({0} : Set ℝ)ᶜ := by
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with H hH
      exact div_ne_zero hx hH
    have hartanh : Tendsto (fun H : ℝ ↦ Real.artanh (x / H) / (x / H)) atTop (𝓝 1) :=
      Real.tendsto_artanh_div_nhdsNE_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv0 hne0)
    have hprod : Tendsto (fun H : ℝ ↦ x * (Real.artanh (x / H) / (x / H))) atTop (𝓝 x) := by
      simpa using hartanh.const_mul x
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop |x|] with H hH
    have hH_pos : 0 < H := (abs_nonneg x).trans_lt hH
    have habs_lt : |x / H| < 1 := by
      rw [abs_div, abs_of_pos hH_pos, div_lt_one hH_pos]
      exact hH
    have hmem : x / H ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self (abs_lt.mp habs_lt)
    have hratio : (H + x) / (H - x) = (1 + x / H) / (1 - x / H) := by
      field_simp [hH_pos.ne']
    rw [unifiedNTF_def, hratio, Real.artanh_eq_half_log hmem]
    have hdiv_ne : x / H ≠ 0 := div_ne_zero hx hH_pos.ne'
    field_simp [hH_pos.ne', hdiv_ne]
    ring

/-- Every image point `PaperLib.Optimization.unifiedNTFInv h₁ h₂ ξ` lies strictly inside
`Set.Ioo (-h₁) h₂` whenever `0 < h₁ + h₂`. -/
theorem unifiedNTFInv_mem_Ioo {h₁ h₂ : ℝ} (hh : 0 < h₁ + h₂) (ξ : ℝ) :
    unifiedNTFInv h₁ h₂ ξ ∈ Set.Ioo (-h₁) h₂ := by
  have hlt1 := Real.neg_one_lt_tanh (2 * ξ / (h₁ + h₂))
  have hlt2 := Real.tanh_lt_one (2 * ξ / (h₁ + h₂))
  rw [Set.mem_Ioo, unifiedNTFInv_def]
  constructor <;> nlinarith

/-- Explicit exponential boundary margin for `PaperLib.Optimization.unifiedNTFInv h₁ h₂ ξ`
when `|ξ| ≤ M`. -/
theorem unifiedNTFInv_mem_Icc_margin {h₁ h₂ M : ℝ} (hh : 0 < h₁ + h₂) {ξ : ℝ} (hξ : |ξ| ≤ M) :
    -h₁ + (h₁ + h₂) / (1 + Real.exp (4 * M / (h₁ + h₂))) ≤ unifiedNTFInv h₁ h₂ ξ ∧
      unifiedNTFInv h₁ h₂ ξ ≤ h₂ - (h₁ + h₂) / (1 + Real.exp (4 * M / (h₁ + h₂))) := by
  have hx := unifiedNTFInv_mem_Ioo hh ξ
  have h1 : 0 < h₁ + unifiedNTFInv h₁ h₂ ξ := by linarith [hx.1]
  have h2 : 0 < h₂ - unifiedNTFInv h₁ h₂ ξ := by linarith [hx.2]
  have hlog : Real.log ((h₁ + unifiedNTFInv h₁ h₂ ξ) / (h₂ - unifiedNTFInv h₁ h₂ ξ)) =
      4 * ξ / (h₁ + h₂) := by
    have hntf := unifiedNTF_unifiedNTFInv hh.ne' ξ
    rw [unifiedNTF_def] at hntf
    field_simp [hh.ne'] at hntf ⊢
    linarith
  have hratio : (h₁ + unifiedNTFInv h₁ h₂ ξ) / (h₂ - unifiedNTFInv h₁ h₂ ξ) =
      Real.exp (4 * ξ / (h₁ + h₂)) := by
    rw [← hlog, Real.exp_log (div_pos h1 h2)]
  obtain ⟨hξ1, hξ2⟩ := abs_le.mp hξ
  set E : ℝ := Real.exp (4 * M / (h₁ + h₂))
  have hE_pos : 0 < E := Real.exp_pos _
  have hup : (h₁ + unifiedNTFInv h₁ h₂ ξ) / (h₂ - unifiedNTFInv h₁ h₂ ξ) ≤ E := by
    rw [hratio]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hh.le)
  have hlow : E⁻¹ ≤ (h₁ + unifiedNTFInv h₁ h₂ ξ) / (h₂ - unifiedNTFInv h₁ h₂ ξ) := by
    rw [hratio, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hh.le)
  have hup' : h₁ + unifiedNTFInv h₁ h₂ ξ ≤ E * (h₂ - unifiedNTFInv h₁ h₂ ξ) :=
    (div_le_iff₀ h2).mp hup
  have hlow' : h₂ - unifiedNTFInv h₁ h₂ ξ ≤ E * (h₁ + unifiedNTFInv h₁ h₂ ξ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hE_pos h2] at hlow
    linarith
  have hden : 0 < 1 + E := by positivity
  constructor
  · rw [neg_add_eq_sub, sub_le_iff_le_add, div_le_iff₀ hden]
    nlinarith
  · rw [le_sub_comm, div_le_iff₀ hden]
    nlinarith

/-- Explicit safe-set margin from boundedness of `PaperLib.Optimization.unifiedNTF h₁ h₂ x`,
guarded by positivity `0 < (h₁ + x) / (h₂ - x)` of the logarithm argument. -/
theorem mem_Icc_margin_of_abs_unifiedNTF_le {h₁ h₂ x M : ℝ} (hh : 0 < h₁ + h₂)
    (hpos : 0 < (h₁ + x) / (h₂ - x)) (hle : |unifiedNTF h₁ h₂ x| ≤ M) :
    -h₁ + (h₁ + h₂) / (1 + Real.exp (4 * M / (h₁ + h₂))) ≤ x ∧
      x ≤ h₂ - (h₁ + h₂) / (1 + Real.exp (4 * M / (h₁ + h₂))) := by
  have hx : x ∈ Set.Ioo (-h₁) h₂ := by
    rcases div_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  simpa only [unifiedNTFInv_unifiedNTF hx] using unifiedNTFInv_mem_Icc_margin hh hle

/-- Safe-set containment `x ∈ Set.Ioo (-h₁) h₂` from boundedness of
`PaperLib.Optimization.unifiedNTF h₁ h₂ x`, guarded by `0 < (h₁ + x) / (h₂ - x)`. -/
theorem mem_Ioo_of_abs_unifiedNTF_le {h₁ h₂ x M : ℝ} (hh : 0 < h₁ + h₂)
    (hpos : 0 < (h₁ + x) / (h₂ - x)) (hle : |unifiedNTF h₁ h₂ x| ≤ M) :
    x ∈ Set.Ioo (-h₁) h₂ := by
  have hmargin := mem_Icc_margin_of_abs_unifiedNTF_le hh hpos hle
  have hδ : 0 < (h₁ + h₂) / (1 + Real.exp (4 * M / (h₁ + h₂))) := by positivity
  exact ⟨by linarith [hmargin.1], by linarith [hmargin.2]⟩

/-- Explicit safe-set margin on `Set.Ioo (-h₁) h₂` from `|unifiedNTF h₁ h₂ x| ≤ M`. -/
theorem mem_Icc_margin_of_mem_Ioo_of_abs_unifiedNTF_le {h₁ h₂ x M : ℝ}
    (hx : x ∈ Set.Ioo (-h₁) h₂) (hle : |unifiedNTF h₁ h₂ x| ≤ M) :
    -h₁ + (h₁ + h₂) / (1 + Real.exp (4 * M / (h₁ + h₂))) ≤ x ∧
      x ≤ h₂ - (h₁ + h₂) / (1 + Real.exp (4 * M / (h₁ + h₂))) := by
  have hh : 0 < h₁ + h₂ := by linarith [hx.1, hx.2]
  have hpos : 0 < (h₁ + x) / (h₂ - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
  exact mem_Icc_margin_of_abs_unifiedNTF_le hh hpos hle

end LimitsAndContainment

/-! ### 3. Non-Autonomous ODE Sensitivity and Drift Calculus -/

section SensitivityAndDrift

/-- State sensitivity coefficient $\varphi = \frac{\partial \xi}{\partial x} =
\frac{(h_1 + h_2)^2}{4(h_1 + x)(h_2 - x)}$ of `PaperLib.Optimization.unifiedNTF`. -/
noncomputable def unifiedNTFSensitivity (h₁ h₂ x : ℝ) : ℝ :=
  (h₁ + h₂) ^ 2 / (4 * (h₁ + x) * (h₂ - x))

/-- Time-varying barrier drift term
$\psi = \frac{h_1 + h_2}{4}\left(\frac{\dot{h}_1}{h_1 + x} - \frac{\dot{h}_2}{h_2 - x}\right)
+ \frac{\dot{h}_1 + \dot{h}_2}{4} \ln \frac{h_1 + x}{h_2 - x}$ of
`PaperLib.Optimization.unifiedNTF`. -/
noncomputable def unifiedNTFDrift (h₁ h₂ dh₁ dh₂ x : ℝ) : ℝ :=
  ((h₁ + h₂) / 4) * (dh₁ / (h₁ + x) - dh₂ / (h₂ - x)) +
    ((dh₁ + dh₂) / 4) * Real.log ((h₁ + x) / (h₂ - x))

/-- Definitional equation for `PaperLib.Optimization.unifiedNTFSensitivity`. -/
lemma unifiedNTFSensitivity_def (h₁ h₂ x : ℝ) :
    unifiedNTFSensitivity h₁ h₂ x = (h₁ + h₂) ^ 2 / (4 * (h₁ + x) * (h₂ - x)) := by rfl

/-- Definitional equation for `PaperLib.Optimization.unifiedNTFDrift`. -/
lemma unifiedNTFDrift_def (h₁ h₂ dh₁ dh₂ x : ℝ) :
    unifiedNTFDrift h₁ h₂ dh₁ dh₂ x =
      ((h₁ + h₂) / 4) * (dh₁ / (h₁ + x) - dh₂ / (h₂ - x)) +
        ((dh₁ + dh₂) / 4) * Real.log ((h₁ + x) / (h₂ - x)) := by rfl

/-- Hyperbolic cosine formula `unifiedNTFSensitivity h₁ h₂ (unifiedNTFInv h₁ h₂ ξ) =
Real.cosh (2 * ξ / (h₁ + h₂)) ^ 2` whenever `h₁ + h₂ ≠ 0`. -/
@[simp, grind =]
theorem unifiedNTFSensitivity_eq_cosh_sq {h₁ h₂ : ℝ} (hh : h₁ + h₂ ≠ 0) (ξ : ℝ) :
    unifiedNTFSensitivity h₁ h₂ (unifiedNTFInv h₁ h₂ ξ) =
      Real.cosh (2 * ξ / (h₁ + h₂)) ^ 2 := by
  set θ : ℝ := 2 * ξ / (h₁ + h₂)
  have h1 : h₁ + unifiedNTFInv h₁ h₂ ξ = ((h₁ + h₂) / 2) * (1 + Real.tanh θ) := by
    rw [unifiedNTFInv_def]; ring
  have h2 : h₂ - unifiedNTFInv h₁ h₂ ξ = ((h₁ + h₂) / 2) * (1 - Real.tanh θ) := by
    rw [unifiedNTFInv_def]; ring
  have hprod : 4 * (h₁ + unifiedNTFInv h₁ h₂ ξ) * (h₂ - unifiedNTFInv h₁ h₂ ξ) =
      (h₁ + h₂) ^ 2 * (1 - Real.tanh θ ^ 2) := by
    rw [h1, h2]; ring
  rw [unifiedNTFSensitivity_def, hprod, Real.one_sub_tanh_sq]
  have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  field_simp [hh, hcosh]

/-- Lower bound `1 ≤ unifiedNTFSensitivity h₁ h₂ x` on `Set.Ioo (-h₁) h₂` (by AM-GM). -/
theorem one_le_unifiedNTFSensitivity {h₁ h₂ x : ℝ} (hx : x ∈ Set.Ioo (-h₁) h₂) :
    1 ≤ unifiedNTFSensitivity h₁ h₂ x := by
  have h1 : 0 < h₁ + x := by linarith [hx.1]
  have h2 : 0 < h₂ - x := by linarith [hx.2]
  have hden : 0 < 4 * (h₁ + x) * (h₂ - x) := by positivity
  rw [unifiedNTFSensitivity_def, one_le_div hden]
  nlinarith [sq_nonneg ((h₁ + x) - (h₂ - x))]

/-- Strict positivity of `PaperLib.Optimization.unifiedNTFSensitivity` on `Set.Ioo (-h₁) h₂`. -/
theorem unifiedNTFSensitivity_pos {h₁ h₂ x : ℝ} (hx : x ∈ Set.Ioo (-h₁) h₂) :
    0 < unifiedNTFSensitivity h₁ h₂ x :=
  zero_lt_one.trans_le (one_le_unifiedNTFSensitivity hx)

/-- Upper bound `unifiedNTFSensitivity h₁ h₂ x ≤ Real.cosh (2 * M / (h₁ + h₂)) ^ 2` whenever
`x ∈ Set.Ioo (-h₁) h₂` and `|unifiedNTF h₁ h₂ x| ≤ M`. -/
theorem unifiedNTFSensitivity_le_cosh_sq {h₁ h₂ x M : ℝ}
    (hx : x ∈ Set.Ioo (-h₁) h₂) (hle : |unifiedNTF h₁ h₂ x| ≤ M) :
    unifiedNTFSensitivity h₁ h₂ x ≤ Real.cosh (2 * M / (h₁ + h₂)) ^ 2 := by
  have hh : 0 < h₁ + h₂ := by linarith [hx.1, hx.2]
  rw [← unifiedNTFInv_unifiedNTF hx, unifiedNTFSensitivity_eq_cosh_sq hh.ne']
  have habs : |2 * unifiedNTF h₁ h₂ x / (h₁ + h₂)| ≤ 2 * M / (h₁ + h₂) := by
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  have hM : 0 ≤ M := (abs_nonneg _).trans hle
  have hcosh_le : Real.cosh (2 * unifiedNTF h₁ h₂ x / (h₁ + h₂)) ≤
      Real.cosh (2 * M / (h₁ + h₂)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (div_nonneg (mul_nonneg two_pos.le hM) hh.le)]
    exact habs
  have hc1 := Real.cosh_pos (2 * unifiedNTF h₁ h₂ x / (h₁ + h₂))
  exact sq_le_sq' (by linarith) hcosh_le

/-- Within-set chain rule for time-varying `PaperLib.Optimization.unifiedNTF`:
`(unifiedNTF (h₁ u) (h₂ u) (x u))' = φ * x' + ψ`. -/
theorem hasDerivWithinAt_unifiedNTF {h₁ h₂ x : ℝ → ℝ} {dh₁ dh₂ x' t : ℝ} {s : Set ℝ}
    (hh₁ : HasDerivWithinAt h₁ dh₁ s t) (hh₂ : HasDerivWithinAt h₂ dh₂ s t)
    (hx : HasDerivWithinAt x x' s t) (hx_mem : x t ∈ Set.Ioo (-h₁ t) (h₂ t)) :
    HasDerivWithinAt (fun u ↦ unifiedNTF (h₁ u) (h₂ u) (x u))
      (unifiedNTFSensitivity (h₁ t) (h₂ t) (x t) * x' +
        unifiedNTFDrift (h₁ t) (h₂ t) dh₁ dh₂ (x t)) s t := by
  have h1_pos : 0 < h₁ t + x t := by linarith [hx_mem.1]
  have h2_pos : 0 < h₂ t - x t := by linarith [hx_mem.2]
  have hquot_pos : 0 < (h₁ t + x t) / (h₂ t - x t) := div_pos h1_pos h2_pos
  have hu : HasDerivWithinAt (fun u ↦ h₁ u + x u) (dh₁ + x') s t := hh₁.add hx
  have hv : HasDerivWithinAt (fun u ↦ h₂ u - x u) (dh₂ - x') s t := hh₂.sub hx
  have hquot : HasDerivWithinAt (fun u ↦ (h₁ u + x u) / (h₂ u - x u))
      (((dh₁ + x') * (h₂ t - x t) - (h₁ t + x t) * (dh₂ - x')) / (h₂ t - x t) ^ 2) s t :=
    hu.div hv h2_pos.ne'
  have hlog : HasDerivWithinAt (fun u ↦ Real.log ((h₁ u + x u) / (h₂ u - x u)))
      ((((dh₁ + x') * (h₂ t - x t) - (h₁ t + x t) * (dh₂ - x')) / (h₂ t - x t) ^ 2) /
        ((h₁ t + x t) / (h₂ t - x t))) s t :=
    hquot.log hquot_pos.ne'
  have hw : HasDerivWithinAt (fun u ↦ (h₁ u + h₂ u) / 4) ((dh₁ + dh₂) / 4) s t :=
    (hh₁.add hh₂).div_const 4
  have hprod : HasDerivWithinAt
      (fun u ↦ ((h₁ u + h₂ u) / 4) * Real.log ((h₁ u + x u) / (h₂ u - x u)))
      (((dh₁ + dh₂) / 4) * Real.log ((h₁ t + x t) / (h₂ t - x t)) +
        ((h₁ t + h₂ t) / 4) *
          ((((dh₁ + x') * (h₂ t - x t) - (h₁ t + x t) * (dh₂ - x')) / (h₂ t - x t) ^ 2) /
            ((h₁ t + x t) / (h₂ t - x t)))) s t :=
    hw.mul hlog
  refine hprod.congr_deriv ?_
  rw [unifiedNTFSensitivity_def, unifiedNTFDrift_def]
  field_simp [h1_pos.ne', h2_pos.ne']
  ring

/-- Chain rule for time-varying `PaperLib.Optimization.unifiedNTF`:
`HasDerivAt (fun u ↦ unifiedNTF (h₁ u) (h₂ u) (x u)) (φ * x' + ψ) t`. -/
theorem hasDerivAt_unifiedNTF {h₁ h₂ x : ℝ → ℝ} {dh₁ dh₂ x' t : ℝ}
    (hh₁ : HasDerivAt h₁ dh₁ t) (hh₂ : HasDerivAt h₂ dh₂ t)
    (hx : HasDerivAt x x' t) (hx_mem : x t ∈ Set.Ioo (-h₁ t) (h₂ t)) :
    HasDerivAt (fun u ↦ unifiedNTF (h₁ u) (h₂ u) (x u))
      (unifiedNTFSensitivity (h₁ t) (h₂ t) (x t) * x' +
        unifiedNTFDrift (h₁ t) (h₂ t) dh₁ dh₂ (x t)) t := by
  simpa only [← hasDerivWithinAt_univ] using
    hasDerivWithinAt_unifiedNTF hh₁.hasDerivWithinAt hh₂.hasDerivWithinAt
      hx.hasDerivWithinAt hx_mem

/-- Derivative of `PaperLib.Optimization.unifiedNTFInv h₁ h₂`:
`1 / Real.cosh (2 * ξ / (h₁ + h₂)) ^ 2` whenever `h₁ + h₂ ≠ 0`. -/
theorem hasDerivAt_unifiedNTFInv {h₁ h₂ : ℝ} (hh : h₁ + h₂ ≠ 0) (ξ : ℝ) :
    HasDerivAt (unifiedNTFInv h₁ h₂) (1 / Real.cosh (2 * ξ / (h₁ + h₂)) ^ 2) ξ := by
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * z / (h₁ + h₂)) (2 / (h₁ + h₂)) ξ :=
    (((hasDerivAt_id' ξ).const_mul 2).div_const (h₁ + h₂)).congr_deriv (by ring)
  have htanh := (Real.hasDerivAt_tanh (2 * ξ / (h₁ + h₂))).comp ξ hlin
  have hfull := (htanh.const_mul ((h₁ + h₂) / 2)).const_add ((h₂ - h₁) / 2)
  refine hfull.congr_deriv ?_
  field_simp [hh]

/-- Mean-Value-Theorem tracking contraction: `PaperLib.Optimization.unifiedNTFInv h₁ h₂` is
`1`-Lipschitz on `ℝ`, so `|unifiedNTFInv h₁ h₂ ξ₁ - unifiedNTFInv h₁ h₂ ξ₂| ≤ |ξ₁ - ξ₂|`. -/
theorem abs_unifiedNTFInv_sub_le (h₁ h₂ ξ₁ ξ₂ : ℝ) :
    |unifiedNTFInv h₁ h₂ ξ₁ - unifiedNTFInv h₁ h₂ ξ₂| ≤ |ξ₁ - ξ₂| := by
  rcases eq_or_ne (h₁ + h₂) 0 with hh | hh
  · simp [unifiedNTFInv_def, hh]
  · have hbound : ∀ z ∈ Set.univ, ‖(1 : ℝ) / Real.cosh (2 * z / (h₁ + h₂)) ^ 2‖ ≤ 1 := by
      intro z _
      have hcosh : 1 ≤ Real.cosh (2 * z / (h₁ + h₂)) := Real.one_le_cosh _
      have hsq : 1 ≤ Real.cosh (2 * z / (h₁ + h₂)) ^ 2 := by nlinarith
      rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      exact hsq
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hasDerivAt_unifiedNTFInv hh z).hasDerivWithinAt) hbound
      (Set.mem_univ ξ₂) (Set.mem_univ ξ₁)
    simpa only [Real.norm_eq_abs, one_mul] using hmvt

end SensitivityAndDrift

/-! ### 4. FDSC Dissipation and Adaptive Gain Nonnegativity -/

section FDSCAndAdaptiveGain

/-- Right-hand side of the Fixed-Time Dynamic Surface Control (FDSC) filter
`λ αf' = (α - αf)^[r₁] + (α - αf)^[r₂] + (α - αf)` divided by `λ`, using odd-symmetric real
powers `if 0 ≤ u then u ^ r else -((-u) ^ r)`. -/
noncomputable def fdscFilterRHS (lam r₁ r₂ α αf : ℝ) : ℝ :=
  let u := α - αf
  let p₁ := if 0 ≤ u then u ^ r₁ else -((-u) ^ r₁)
  let p₂ := if 0 ≤ u then u ^ r₂ else -((-u) ^ r₂)
  (p₁ + p₂ + u) / lam

/-- Definitional equation for `PaperLib.Optimization.fdscFilterRHS`. -/
lemma fdscFilterRHS_def (lam r₁ r₂ α αf : ℝ) :
    fdscFilterRHS lam r₁ r₂ α αf =
      ((if 0 ≤ α - αf then (α - αf) ^ r₁ else -((-(α - αf)) ^ r₁)) +
        (if 0 ≤ α - αf then (α - αf) ^ r₂ else -((-(α - αf)) ^ r₂)) + (α - αf)) / lam := by rfl

private lemma mul_neg_oddPow_eq {y r : ℝ} (hr : r ≠ -1) :
    y * (if 0 ≤ -y then (-y) ^ r else -((-(-y)) ^ r)) = -((y ^ 2) ^ ((1 + r) / 2)) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hny : 0 < -y := neg_pos.mpr hy
    split_ifs with h
    · have h1 : y * (-y) ^ r = -((-y) ^ (1 + r)) := by
        rw [Real.rpow_add hny 1 r, Real.rpow_one]
        ring
      have h2 : (y ^ 2) ^ ((1 + r) / 2) = (-y) ^ (1 + r) := by
        have hsq : y ^ 2 = (-y) ^ (2 : ℝ) := by norm_num
        rw [hsq, ← Real.rpow_mul hny.le]
        congr 1
        ring
      rw [h1, h2]
    · exact absurd hny.le h
  · have hexp : (1 + r) / 2 ≠ 0 := by
      intro h
      apply hr
      linarith
    simp [Real.zero_rpow hexp]
  · have hny : ¬ (0 ≤ -y) := not_le.mpr (neg_neg_of_pos hy)
    split_ifs
    rw [neg_neg]
    have h1 : y * -(y ^ r) = -(y ^ (1 + r)) := by
      rw [Real.rpow_add hy 1 r, Real.rpow_one]
      ring
    have h2 : (y ^ 2) ^ ((1 + r) / 2) = y ^ (1 + r) := by
      have hsq : y ^ 2 = y ^ (2 : ℝ) := by norm_num
      rw [hsq, ← Real.rpow_mul hy.le]
      congr 1
      ring
    rw [h1, h2]

/-- **FDSC Lyapunov dissipation inequality**: for filter error `y = αf - α` satisfying
`lam * αf' = fdscFilterRHS 1 r₁ r₂ α αf` with `0 < lam ≤ 2`, `r₁, r₂ ≠ -1`, and `|α'| ≤ ν`,
`(1 / 4) * y ^ 2 + y * (αf' - α') ≤`
`-(1 / lam) * (y ^ 2) ^ ((1 + r₁) / 2) - (1 / lam) * (y ^ 2) ^ ((1 + r₂) / 2) + ν ^ 2`. -/
theorem fdsc_lyapunov_deriv_le {lam r₁ r₂ α αf α' αf' ν y : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 2) (hr₁ : r₁ ≠ -1) (hr₂ : r₂ ≠ -1)
    (hα' : |α'| ≤ ν) (hy : y = αf - α)
    (hfilter : lam * αf' = fdscFilterRHS 1 r₁ r₂ α αf) :
    (1 / 4) * y ^ 2 + y * (αf' - α') ≤
      -(1 / lam) * (y ^ 2) ^ ((1 + r₁) / 2) -
        (1 / lam) * (y ^ 2) ^ ((1 + r₂) / 2) + ν ^ 2 := by
  have hu : α - αf = -y := by linarith
  rw [fdscFilterRHS_def, div_one, hu] at hfilter
  have hαf' : αf' =
      ((if 0 ≤ -y then (-y) ^ r₁ else -((-(-y)) ^ r₁)) +
        (if 0 ≤ -y then (-y) ^ r₂ else -((-(-y)) ^ r₂)) - y) / lam := by
    rw [eq_div_iff hlam_pos.ne', mul_comm, hfilter, sub_eq_add_neg]
  have hyαf' : y * αf' =
      -(1 / lam) * (y ^ 2) ^ ((1 + r₁) / 2) -
        (1 / lam) * (y ^ 2) ^ ((1 + r₂) / 2) - (1 / lam) * y ^ 2 := by
    rw [hαf']
    have hp₁ := mul_neg_oddPow_eq hr₁ (y := y)
    have hp₂ := mul_neg_oddPow_eq hr₂ (y := y)
    calc y * (((if 0 ≤ -y then (-y) ^ r₁ else -((-(-y)) ^ r₁)) +
          (if 0 ≤ -y then (-y) ^ r₂ else -((-(-y)) ^ r₂)) - y) / lam)
        = (1 / lam) * (y * (if 0 ≤ -y then (-y) ^ r₁ else -((-(-y)) ^ r₁)) +
            y * (if 0 ≤ -y then (-y) ^ r₂ else -((-(-y)) ^ r₂)) - y ^ 2) := by ring
      _ = (1 / lam) * (-(y ^ 2) ^ ((1 + r₁) / 2) + -(y ^ 2) ^ ((1 + r₂) / 2) - y ^ 2) := by
          rw [hp₁, hp₂]
      _ = -(1 / lam) * (y ^ 2) ^ ((1 + r₁) / 2) -
            (1 / lam) * (y ^ 2) ^ ((1 + r₂) / 2) - (1 / lam) * y ^ 2 := by ring
  have hyα' : -(y * α') ≤ (1 / 4) * y ^ 2 + ν ^ 2 := by
    have habs : -(y * α') ≤ |y| * ν := by
      calc -(y * α') ≤ |y * α'| := neg_le_abs _
        _ = |y| * |α'| := abs_mul y α'
        _ ≤ |y| * ν := mul_le_mul_of_nonneg_left hα' (abs_nonneg y)
    nlinarith [sq_nonneg (|y| / 2 - ν), sq_abs y]
  have hlam_inv : 1 / 2 ≤ 1 / lam := by
    rw [div_le_div_iff₀ two_pos hlam_pos]
    linarith
  have hquad : (1 / 2 - 1 / lam) * y ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg y)
  have hsplit : (1 / 4) * y ^ 2 + y * (αf' - α') =
      y * αf' + ((1 / 4) * y ^ 2 + -(y * α')) := by ring
  rw [hsplit, hyαf']
  linarith

/-- Corollary of `PaperLib.Optimization.fdsc_lyapunov_deriv_le` phrased directly in terms of
`αf' = fdscFilterRHS lam r₁ r₂ α αf`. -/
theorem fdsc_lyapunov_deriv_le_of_eq {lam r₁ r₂ α αf α' αf' ν y : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 2) (hr₁ : r₁ ≠ -1) (hr₂ : r₂ ≠ -1)
    (hα' : |α'| ≤ ν) (hy : y = αf - α)
    (hfilter : αf' = fdscFilterRHS lam r₁ r₂ α αf) :
    (1 / 4) * y ^ 2 + y * (αf' - α') ≤
      -(1 / lam) * (y ^ 2) ^ ((1 + r₁) / 2) -
        (1 / lam) * (y ^ 2) ^ ((1 + r₂) / 2) + ν ^ 2 := by
  refine fdsc_lyapunov_deriv_le hlam_pos hlam_le hr₁ hr₂ hα' hy ?_
  rw [hfilter, fdscFilterRHS_def, fdscFilterRHS_def, div_one,
    mul_div_cancel₀ _ hlam_pos.ne']

/-- Finite-horizon `[0, T)` barrier-zero nonnegativity: if `aHat` is continuous on `[0, T)`,
`0 ≤ aHat 0`, and whenever `t ∈ [0, T)` and `aHat t < 0` there exists `d ≥ 0` with
`HasDerivWithinAt aHat d (Ici t) t`, then `0 ≤ aHat t` for all `t ∈ [0, T)`. -/
theorem nonneg_of_rightDeriv_nonneg_on_neg_Ico {aHat : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn aHat (Set.Ico 0 T)) (h0 : 0 ≤ aHat 0)
    (hderiv : ∀ t ∈ Set.Ico 0 T, aHat t < 0 → ∃ d, HasDerivWithinAt aHat d (Set.Ici t) t ∧ 0 ≤ d)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    0 ≤ aHat t := by
  classical
  by_contra hnot
  have hneg_t : aHat t < 0 := not_le.mp hnot
  have hsub_Icc : Set.Icc 0 t ⊆ Set.Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont_Icc : ContinuousOn aHat (Set.Icc 0 t) := hcont.mono hsub_Icc
  let S : Set ℝ := {s ∈ Set.Icc 0 t | 0 ≤ aHat s}
  have hS_closed : IsClosed S :=
    hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sSup S
  have hmem : tstar ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, h0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have htstar_lt : tstar < t :=
    lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2, hneg_t])
  have hneg_Ioc : ∀ s ∈ Set.Ioc tstar t, aHat s < 0 := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩)
  have htstar_le : aHat tstar ≤ 0 := by
    have hcont_at : ContinuousWithinAt aHat (Set.Ioc tstar t) tstar :=
      (hcont_Icc tstar hmem.1).mono (fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Set.Ioc tstar t] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]
      infer_instance
    exact le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_Ioc s hs).le)
  have htstar_eq : aHat tstar = 0 := le_antisymm htstar_le hmem.2
  have hle_on_Ioo : ∀ c ∈ Set.Ioo tstar t, aHat c ≤ aHat t := fun c hc ↦ by
    have hsub_c : Set.Icc c t ⊆ Set.Icc 0 t :=
      Set.Icc_subset_Icc_left (hmem.1.1.trans hc.1.le)
    have hneg_mem : ∀ s ∈ Set.Ico c t, s ∈ Set.Ico 0 T ∧ aHat s < 0 := fun s hs ↦
      ⟨hsub_Icc (hsub_c (Set.Ico_subset_Icc_self hs)),
        hneg_Ioc s ⟨hc.1.trans_le hs.1, hs.2.le⟩⟩
    let d : ℝ → ℝ := fun s ↦
      if hs : s ∈ Set.Ico c t then (hderiv s (hneg_mem s hs).1 (hneg_mem s hs).2).choose else 0
    have hVd : ∀ s ∈ Set.Ico c t, HasDerivWithinAt (fun r ↦ -aHat r) (-d s) (Set.Ici s) s :=
      fun s hs ↦ by
        dsimp only [d]
        split_ifs
        exact (hderiv s (hneg_mem s hs).1 (hneg_mem s hs).2).choose_spec.1.neg
    have hVle : ∀ s ∈ Set.Ico c t, -d s ≤ -(0 : ℝ) * (-aHat s) := fun s hs ↦ by
      dsimp only [d]
      split_ifs
      simp only [zero_mul, neg_zero, neg_nonpos]
      exact (hderiv s (hneg_mem s hs).1 (hneg_mem s hs).2).choose_spec.2
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun r ↦ -aHat r)
      (V' := fun s ↦ -d s) (a := c) (b := t) (lam := 0)
      (hcont_Icc.mono hsub_c).neg hVd hVle ⟨hc.2.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, neg_le_neg_iff] at hgron
    exact hgron
  have hcont_Ioo : ContinuousWithinAt aHat (Set.Ioo tstar t) tstar :=
    (hcont_Icc tstar hmem.1).mono (fun _ hc ↦ ⟨hmem.1.1.trans hc.1.le, hc.2.le⟩)
  have hne_Ioo : (𝓝[Set.Ioo tstar t] tstar).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT htstar_lt]
    infer_instance
  have htstar_le_t : aHat tstar ≤ aHat t :=
    le_of_tendsto hcont_Ioo (eventually_nhdsWithin_of_forall hle_on_Ioo)
  linarith [htstar_eq, htstar_le_t, hneg_t]

/-- Global `[0, ∞)` barrier-zero nonnegativity: if `aHat` is continuous on `[0, ∞)`, `0 ≤ aHat 0`,
and whenever `t ≥ 0` and `aHat t < 0` there exists `d ≥ 0` with
`HasDerivWithinAt aHat d (Ici t) t`, then `0 ≤ aHat t` for all `t ≥ 0`. -/
theorem nonneg_of_rightDeriv_nonneg_on_neg {aHat : ℝ → ℝ}
    (hcont : ContinuousOn aHat (Set.Ici 0)) (h0 : 0 ≤ aHat 0)
    (hderiv : ∀ t ∈ Set.Ici 0, aHat t < 0 → ∃ d, HasDerivWithinAt aHat d (Set.Ici t) t ∧ 0 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ aHat t :=
  nonneg_of_rightDeriv_nonneg_on_neg_Ico (hcont.mono Set.Ico_subset_Ici_self) h0
    (fun s hs ↦ hderiv s hs.1) ⟨ht, lt_add_one t⟩

end FDSCAndAdaptiveGain

/-! ### 5. Concrete Benchmarks and Sharpness Witnesses -/

section Witnesses

/-- Active midpoint benchmark on `Set.Ioo (-1) 2`: midpoint `1 / 2`, unit sensitivity
`unifiedNTFSensitivity 1 2 (1 / 2) = 1` (sharpness of
`PaperLib.Optimization.one_le_unifiedNTFSensitivity`), and zero drift under constant barriers. -/
private theorem unifiedNTF_asymmetric_midpoint_witness :
    unifiedNTF 1 2 (1 / 2) = 0 ∧
      unifiedNTFInv 1 2 0 = 1 / 2 ∧
      unifiedNTFSensitivity 1 2 (1 / 2) = 1 ∧
      unifiedNTFDrift 1 2 0 0 (1 / 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := unifiedNTF_midpoint (1 : ℝ) 2
    norm_num at h
    exact h
  · rw [unifiedNTFInv_zero]
    norm_num
  · rw [unifiedNTFSensitivity_def]
    norm_num
  · rw [unifiedNTFDrift_def]
    norm_num

/-- Sharpness witness for `PaperLib.Optimization.nonneg_of_rightDeriv_nonneg_on_neg`: if the
initial condition `0 ≤ aHat 0` is violated (`aHat 0 = -1 < 0`), a constant trajectory
`aHat t = -1` satisfies continuity and `HasDerivWithinAt aHat 0 (Ici t) t` with `0 ≤ 0`
everywhere while failing `0 ≤ aHat t`. -/
theorem exists_neg_of_neg_initial_rightDeriv_nonneg :
    ∃ aHat : ℝ → ℝ, ContinuousOn aHat (Set.Ici 0) ∧ aHat 0 < 0 ∧
      (∀ t ∈ Set.Ici 0, aHat t < 0 → ∃ d, HasDerivWithinAt aHat d (Set.Ici t) t ∧ 0 ≤ d) ∧
      ∃ t ≥ (0 : ℝ), aHat t < 0 := by
  refine ⟨fun _ ↦ -1, continuousOn_const, by norm_num, fun t _ _ ↦
    ⟨0, hasDerivWithinAt_const t (Set.Ici t) (-1 : ℝ), le_rfl⟩, 0, le_rfl, by norm_num⟩

end Witnesses

end PaperLib.Optimization
