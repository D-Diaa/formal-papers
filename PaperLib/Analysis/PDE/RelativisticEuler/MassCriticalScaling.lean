module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass-Critical Expansion Scaling and Radial Lagrangian Jacobian

This module formalizes the mass-critical expansion scale ODE
$\ddot{\lambda} = \delta \lambda^{-3\kappa - 1}$ arising in $3+1$-dimensional relativistic
Euler flows with polytropic exponent $\kappa > 0$, together with its conserved energy,
two-sided linear growth bounds, rescaled and conformal time variables, and the $3$-dimensional
radial Lagrangian Jacobian.

## Main Definitions and Results

* **Mass-Critical Expansion ODE**: `IsMassCriticalScale`, `massCriticalEnergy`, conservation
  (`hasDerivAt_massCriticalEnergy`, `massCriticalEnergy_eq_initial`), monotonicity and linear
  growth bounds (`massCriticalScale_deriv_nondecreasing`, `massCriticalScale_le_deriv`,
  `massCriticalScale_linear_lower_bound`, `massCriticalScale_deriv_le`,
  `massCriticalScale_linear_upper_bound`), and the free linear scale non-vacuity witness
  `isMassCriticalScale_linear_zero`.
* **Rescaled and Conformal Time Variables**: `IsRescaledTime`, `IsConformalTime`,
  `conformalExpansionRate`, `conformalExpansionRate_eq_deriv_t`,
  `differentiableAt_conformalExpansionRate`, `hasDerivAt_conformalExpansionRate`, and
  `s_ode_identity`.
* **Radial Lagrangian Jacobian**: `radialJacobian`, `radialJacobian_id`,
  `radialJacobian_perturbation`, and `hasDerivAt_radialJacobian_time`.
-/

public section

namespace RelativisticEuler

/-! ### Mass-Critical Expansion ODE -/

/-- A function `lam : ℝ → ℝ` satisfies the mass-critical expansion ODE
$\ddot{\lambda} = \delta \lambda^{-3\kappa - 1}$ on $[0, \infty)$ with initial data
`lam 0 = lam₀` and `deriv lam 0 = lam₁` if `lam t > 0` and both first and second derivatives
satisfy the ODE for all `t ≥ 0`. -/
def IsMassCriticalScale (κ δ lam₀ lam₁ : ℝ) (lam : ℝ → ℝ) : Prop :=
  lam 0 = lam₀ ∧ deriv lam 0 = lam₁ ∧ (∀ t ≥ 0, 0 < lam t) ∧
    ∀ t ≥ 0, HasDerivAt lam (deriv lam t) t ∧
      HasDerivAt (deriv lam) (δ * (lam t) ^ (-3 * κ - 1)) t

/-- Characterization of `IsMassCriticalScale`. -/
theorem isMassCriticalScale_iff (κ δ lam₀ lam₁ : ℝ) (lam : ℝ → ℝ) :
    IsMassCriticalScale κ δ lam₀ lam₁ lam ↔
      lam 0 = lam₀ ∧ deriv lam 0 = lam₁ ∧ (∀ t ≥ 0, 0 < lam t) ∧
        ∀ t ≥ 0, HasDerivAt lam (deriv lam t) t ∧
          HasDerivAt (deriv lam) (δ * (lam t) ^ (-3 * κ - 1)) t :=
  Iff.rfl

/-- The first-integral energy $\frac{1}{2} \dot{\lambda}^2 + \frac{\delta}{3\kappa}
\lambda^{-3\kappa}$ associated with the mass-critical expansion ODE. -/
noncomputable def massCriticalEnergy (κ δ : ℝ) (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv lam t) ^ 2 / 2 + (δ / (3 * κ)) * (lam t) ^ (-3 * κ)

/-- Unfolding formula for `massCriticalEnergy`. -/
theorem massCriticalEnergy_def (κ δ : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    massCriticalEnergy κ δ lam t =
      (deriv lam t) ^ 2 / 2 + (δ / (3 * κ)) * (lam t) ^ (-3 * κ) := by
  rfl

/-- At `δ = 0`, the mass-critical energy reduces to the kinetic term `(deriv lam t) ^ 2 / 2`. -/
@[simp]
theorem massCriticalEnergy_zero_delta (κ : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    massCriticalEnergy κ 0 lam t = (deriv lam t) ^ 2 / 2 := by
  rw [massCriticalEnergy_def]
  simp

/-- The mass-critical expansion energy has zero time derivative for all `t ≥ 0` when `κ > 0`. -/
theorem hasDerivAt_massCriticalEnergy {κ δ lam₀ lam₁ : ℝ} {lam : ℝ → ℝ}
    (hκ : 0 < κ) (hlam : IsMassCriticalScale κ δ lam₀ lam₁ lam) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (massCriticalEnergy κ δ lam) 0 t := by
  rw [isMassCriticalScale_iff] at hlam
  rcases hlam with ⟨_, _, hpos, hderiv⟩
  rcases hderiv t ht with ⟨h1, h2⟩
  have hkin :
      HasDerivAt (fun s ↦ (deriv lam s) ^ 2 / 2)
        (deriv lam t * (δ * (lam t) ^ (-3 * κ - 1))) t := by
    have hsq := (h2.pow 2).div_const 2
    convert hsq using 1
    ring
  have hpot_base :
      HasDerivAt (fun s ↦ (lam s) ^ (-3 * κ))
        ((-3 * κ) * (lam t) ^ (-3 * κ - 1) * deriv lam t) t := by
    have hrpow := Real.hasDerivAt_rpow_const (p := -3 * κ) (Or.inl (hpos t ht).ne')
    exact hrpow.comp t h1
  have hpot := hpot_base.const_mul (δ / (3 * κ))
  have hsum := hkin.add hpot
  have hfn :
      massCriticalEnergy κ δ lam =
        fun s ↦ (deriv lam s) ^ 2 / 2 + (δ / (3 * κ)) * (lam s) ^ (-3 * κ) := by
    funext s
    exact massCriticalEnergy_def κ δ lam s
  rw [hfn]
  convert hsum using 1
  have hκ0 : κ ≠ 0 := hκ.ne'
  field_simp [hκ0]
  ring

/-- Conservation of the mass-critical expansion energy along `[0, ∞)` for `κ > 0`. -/
theorem massCriticalEnergy_eq_initial {κ δ lam₀ lam₁ : ℝ} {lam : ℝ → ℝ}
    (hκ : 0 < κ) (hlam : IsMassCriticalScale κ δ lam₀ lam₁ lam) {t : ℝ} (ht : 0 ≤ t) :
    massCriticalEnergy κ δ lam t = lam₁ ^ 2 / 2 + (δ / (3 * κ)) * lam₀ ^ (-3 * κ) := by
  have h0 : massCriticalEnergy κ δ lam 0 = lam₁ ^ 2 / 2 + (δ / (3 * κ)) * lam₀ ^ (-3 * κ) := by
    rw [isMassCriticalScale_iff] at hlam
    rcases hlam with ⟨hlam0, hderiv0, _, _⟩
    rw [massCriticalEnergy_def, hlam0, hderiv0]
  rw [← h0]
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rfl
  · have hcont : ContinuousOn (massCriticalEnergy κ δ lam) (Set.Icc 0 t) :=
      fun s hs ↦ (hasDerivAt_massCriticalEnergy hκ hlam hs.1).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (massCriticalEnergy κ δ lam) 0 s :=
      fun s hs ↦ hasDerivAt_massCriticalEnergy hκ hlam hs.1.le
    rcases exists_hasDerivAt_eq_slope (massCriticalEnergy κ δ lam) (fun _ ↦ 0) htpos hcont hdiff
      with ⟨c, _, hc⟩
    have hsub : massCriticalEnergy κ δ lam t - massCriticalEnergy κ δ lam 0 = 0 := by
      have hne : t - 0 ≠ 0 := by linarith
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

/-- For `0 ≤ δ`, the expansion rate `deriv lam` is nondecreasing on `[0, ∞)`. -/
theorem massCriticalScale_deriv_nondecreasing {κ δ lam₀ lam₁ : ℝ} {lam : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hlam : IsMassCriticalScale κ δ lam₀ lam₁ lam) :
    MonotoneOn (deriv lam) (Set.Ici 0) := by
  rw [isMassCriticalScale_iff] at hlam
  rcases hlam with ⟨_, _, hpos, hderiv⟩
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact fun s hs ↦ (hderiv s hs).2.continuousAt.continuousWithinAt
  · exact fun s hs ↦ (hderiv s (interior_subset hs)).2.differentiableAt.differentiableWithinAt
  · intro s hs
    have hs0 : 0 ≤ s := interior_subset hs
    rw [(hderiv s hs0).2.deriv]
    exact mul_nonneg hδ (Real.rpow_nonneg (hpos s hs0).le _)

/-- For `0 ≤ δ`, the expansion rate stays above its initial value `lam₁` for all `t ≥ 0`. -/
theorem massCriticalScale_le_deriv {κ δ lam₀ lam₁ : ℝ} {lam : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hlam : IsMassCriticalScale κ δ lam₀ lam₁ lam) {t : ℝ} (ht : 0 ≤ t) :
    lam₁ ≤ deriv lam t := by
  have hmono := massCriticalScale_deriv_nondecreasing hδ hlam
  rw [isMassCriticalScale_iff] at hlam
  rw [← hlam.2.1]
  exact hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht

/-- For `0 ≤ δ`, the scale factor admits the linear lower bound `lam₀ + lam₁ * t ≤ lam t` on
`[0, ∞)`. -/
theorem massCriticalScale_linear_lower_bound {κ δ lam₀ lam₁ : ℝ} {lam : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hlam : IsMassCriticalScale κ δ lam₀ lam₁ lam) {t : ℝ} (ht : 0 ≤ t) :
    lam₀ + lam₁ * t ≤ lam t := by
  have hle : ∀ s ≥ 0, lam₁ ≤ deriv lam s :=
    fun s hs ↦ massCriticalScale_le_deriv hδ hlam hs
  rw [isMassCriticalScale_iff] at hlam
  rcases hlam with ⟨hlam0, _, _, hderiv⟩
  let g : ℝ → ℝ := fun s ↦ lam s - (lam₀ + lam₁ * s)
  have hg : ∀ s ≥ 0, HasDerivAt g (deriv lam s - lam₁) s := by
    intro s hs
    have hlin : HasDerivAt (fun r ↦ lam₀ + lam₁ * r) lam₁ s := by
      have hmul : HasDerivAt (fun r ↦ lam₁ * r) (lam₁ * 1) s :=
        (hasDerivAt_id s).const_mul lam₁
      simpa only [mul_one] using hmul.const_add lam₀
    exact (hderiv s hs).1.sub hlin
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      rw [(hg s hs0).deriv]
      linarith [hle s hs0]
  have h0 : g 0 ≤ g t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [g, hlam0, mul_zero, add_zero, sub_self] at h0
  linarith

/-- For `0 < κ` and `0 ≤ δ`, energy conservation yields a uniform upper bound on `deriv lam t`
for all `t ≥ 0`. -/
theorem massCriticalScale_deriv_le {κ δ lam₀ lam₁ : ℝ} {lam : ℝ → ℝ}
    (hκ : 0 < κ) (hδ : 0 ≤ δ) (hlam : IsMassCriticalScale κ δ lam₀ lam₁ lam)
    {t : ℝ} (ht : 0 ≤ t) :
    deriv lam t ≤ Real.sqrt (lam₁ ^ 2 + (2 * δ / (3 * κ)) * lam₀ ^ (-3 * κ)) := by
  have henergy := massCriticalEnergy_eq_initial hκ hlam ht
  rw [massCriticalEnergy_def] at henergy
  rw [isMassCriticalScale_iff] at hlam
  have hpot_nonneg : 0 ≤ (δ / (3 * κ)) * (lam t) ^ (-3 * κ) :=
    mul_nonneg (div_nonneg hδ (by linarith)) (Real.rpow_nonneg (hlam.2.2.1 t ht).le _)
  have hsq : (deriv lam t) ^ 2 ≤ lam₁ ^ 2 + (2 * δ / (3 * κ)) * lam₀ ^ (-3 * κ) := by
    have hhalf : (deriv lam t) ^ 2 / 2 ≤ lam₁ ^ 2 / 2 + (δ / (3 * κ)) * lam₀ ^ (-3 * κ) := by
      linarith
    have hmul : (deriv lam t) ^ 2 ≤ lam₁ ^ 2 + 2 * ((δ / (3 * κ)) * lam₀ ^ (-3 * κ)) := by
      linarith
    have hrew : 2 * ((δ / (3 * κ)) * lam₀ ^ (-3 * κ)) = (2 * δ / (3 * κ)) * lam₀ ^ (-3 * κ) := by
      ring
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- For `0 < κ` and `0 ≤ δ`, the scale factor admits a global linear upper bound on `[0, ∞)`. -/
theorem massCriticalScale_linear_upper_bound {κ δ lam₀ lam₁ : ℝ} {lam : ℝ → ℝ}
    (hκ : 0 < κ) (hδ : 0 ≤ δ) (hlam : IsMassCriticalScale κ δ lam₀ lam₁ lam)
    {t : ℝ} (ht : 0 ≤ t) :
    lam t ≤ lam₀ + Real.sqrt (lam₁ ^ 2 + (2 * δ / (3 * κ)) * lam₀ ^ (-3 * κ)) * t := by
  let M : ℝ := Real.sqrt (lam₁ ^ 2 + (2 * δ / (3 * κ)) * lam₀ ^ (-3 * κ))
  have hle : ∀ s ≥ 0, deriv lam s ≤ M := fun s hs ↦ massCriticalScale_deriv_le hκ hδ hlam hs
  rw [isMassCriticalScale_iff] at hlam
  rcases hlam with ⟨hlam0, _, _, hderiv⟩
  let g : ℝ → ℝ := fun s ↦ lam₀ + M * s - lam s
  have hg : ∀ s ≥ 0, HasDerivAt g (M - deriv lam s) s := by
    intro s hs
    have hlin : HasDerivAt (fun r ↦ lam₀ + M * r) M s := by
      have hmul : HasDerivAt (fun r ↦ M * r) (M * 1) s := (hasDerivAt_id s).const_mul M
      simpa only [mul_one] using hmul.const_add lam₀
    exact hlin.sub (hderiv s hs).1
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      rw [(hg s hs0).deriv]
      linarith [hle s hs0]
  have h0 : g 0 ≤ g t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [g, hlam0, mul_zero, add_zero, sub_self] at h0
  linarith

/-- Non-vacuity witness: when `δ = 0`, the affine expansion `t ↦ lam₀ + lam₁ * t` solves the
mass-critical expansion ODE for any `0 < lam₀` and `0 ≤ lam₁`. -/
theorem isMassCriticalScale_linear_zero {κ lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) :
    IsMassCriticalScale κ 0 lam₀ lam₁ (fun t ↦ lam₀ + lam₁ * t) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun r ↦ lam₀ + lam₁ * r) lam₁ t := fun t ↦ by
    have hmul : HasDerivAt (fun r ↦ lam₁ * r) (lam₁ * 1) t := (hasDerivAt_id t).const_mul lam₁
    simpa only [mul_one] using hmul.const_add lam₀
  have hderiv_eq : deriv (fun r ↦ lam₀ + lam₁ * r) = fun _ ↦ lam₁ := by
    funext t
    exact (h1 t).deriv
  rw [isMassCriticalScale_iff]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · rw [hderiv_eq]
  · intro t ht
    nlinarith
  · intro t _
    rw [hderiv_eq, zero_mul]
    exact ⟨h1 t, hasDerivAt_const t lam₁⟩

/-! ### Rescaled Time and Conformal Time Variables -/

/-- A rescaled time coordinate $s(t)$ satisfying $s(0) = 0$ and
$\dot{s}(t) = \lambda(t)^{-\frac{3}{2}\kappa - 1}$ for all $t \ge 0$. -/
def IsRescaledTime (κ : ℝ) (lam s : ℝ → ℝ) : Prop :=
  s 0 = 0 ∧ ∀ t ≥ 0, HasDerivAt s ((lam t) ^ (-(3 / 2 : ℝ) * κ - 1)) t

/-- Characterization of `IsRescaledTime`. -/
theorem isRescaledTime_iff (κ : ℝ) (lam s : ℝ → ℝ) :
    IsRescaledTime κ lam s ↔
      s 0 = 0 ∧ ∀ t ≥ 0, HasDerivAt s ((lam t) ^ (-(3 / 2 : ℝ) * κ - 1)) t :=
  Iff.rfl

/-- A conformal time coordinate $\tau(t)$ satisfying $\tau(0) = 0$ and
$\dot{\tau}(t) = \lambda(t)^{-1}$ for all $t \ge 0$. -/
def IsConformalTime (lam τ : ℝ → ℝ) : Prop :=
  τ 0 = 0 ∧ ∀ t ≥ 0, HasDerivAt τ ((lam t)⁻¹) t

/-- Characterization of `IsConformalTime`. -/
theorem isConformalTime_iff (lam τ : ℝ → ℝ) :
    IsConformalTime lam τ ↔ τ 0 = 0 ∧ ∀ t ≥ 0, HasDerivAt τ ((lam t)⁻¹) t :=
  Iff.rfl

/-- The logarithmic conformal expansion rate $\bar{\lambda}_\tau(\tau) =
\frac{\lambda_\tau'(\tau)}{\lambda_\tau(\tau)}$. -/
noncomputable def conformalExpansionRate (lamTau : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv lamTau τ / lamTau τ

/-- Unfolding formula for `conformalExpansionRate`. -/
theorem conformalExpansionRate_def (lamTau : ℝ → ℝ) (τ : ℝ) :
    conformalExpansionRate lamTau τ = deriv lamTau τ / lamTau τ := by
  rfl

/-- The conformal expansion rate of a constant scale factor vanishes. -/
@[simp]
theorem conformalExpansionRate_const (c τ : ℝ) :
    conformalExpansionRate (fun _ ↦ c) τ = 0 := by
  rw [conformalExpansionRate_def]
  simp [deriv_const]

/-- Under conformal time $\dot{\tau} = \lambda^{-1}$, the physical time derivative $\dot{\lambda}$
equals the conformal logarithmic expansion rate $\bar{\lambda}_\tau(\tau(t))$. -/
theorem conformalExpansionRate_eq_deriv_t {lam lamTau τ : ℝ → ℝ} {t d : ℝ}
    (hcomp : (fun r ↦ lamTau (τ r)) =ᶠ[nhds t] lam)
    (hτ : HasDerivAt τ (lam t)⁻¹ t)
    (hlamTau : HasDerivAt lamTau d (τ t)) :
    deriv lam t = conformalExpansionRate lamTau (τ t) := by
  have hcomp_deriv : HasDerivAt (fun r ↦ lamTau (τ r)) (d * (lam t)⁻¹) t :=
    hlamTau.comp t hτ
  have hlam_deriv : HasDerivAt lam (d * (lam t)⁻¹) t :=
    hcomp_deriv.congr_of_eventuallyEq hcomp.symm
  rw [hlam_deriv.deriv, conformalExpansionRate_def, hlamTau.deriv, hcomp.eq_of_nhds,
    div_eq_mul_inv]

/-- Differentiability of `conformalExpansionRate lamTau` at `τ₀` from twice differentiability and
nonvanishing of `lamTau`. -/
theorem differentiableAt_conformalExpansionRate {lamTau : ℝ → ℝ} {τ₀ : ℝ}
    (h1 : DifferentiableAt ℝ lamTau τ₀) (h2 : DifferentiableAt ℝ (deriv lamTau) τ₀)
    (hne : lamTau τ₀ ≠ 0) :
    DifferentiableAt ℝ (conformalExpansionRate lamTau) τ₀ := by
  have hfn : conformalExpansionRate lamTau = fun σ ↦ deriv lamTau σ / lamTau σ := by
    funext σ
    exact conformalExpansionRate_def lamTau σ
  rw [hfn]
  exact h2.div h1 hne

/-- In conformal time $\dot{\tau} = \lambda^{-1}$, the mass-critical ODE
$\ddot{\lambda} = \delta \lambda^{-3\kappa - 1}$ transforms into
$\frac{d}{d\tau} \bar{\lambda}_\tau = \delta \lambda_\tau^{-3\kappa}$. -/
theorem hasDerivAt_conformalExpansionRate {κ δ t : ℝ} {lam lamTau τ : ℝ → ℝ}
    (hlam_pos : 0 < lam t)
    (hcomp : (fun r ↦ lamTau (τ r)) =ᶠ[nhds t] lam)
    (hτ : ∀ᶠ r in nhds t, HasDerivAt τ (lam r)⁻¹ r)
    (hlamTau : ∀ᶠ r in nhds t, DifferentiableAt ℝ lamTau (τ r))
    (hdiff : DifferentiableAt ℝ (conformalExpansionRate lamTau) (τ t))
    (hlam2 : HasDerivAt (deriv lam) (δ * (lam t) ^ (-3 * κ - 1)) t) :
    HasDerivAt (conformalExpansionRate lamTau) (δ * (lamTau (τ t)) ^ (-3 * κ)) (τ t) := by
  have hderiv_eq : deriv lam =ᶠ[nhds t] fun r ↦ conformalExpansionRate lamTau (τ r) := by
    filter_upwards [hcomp.eventuallyEq_nhds, hτ, hlamTau] with r hcr hτr hlr
    exact conformalExpansionRate_eq_deriv_t hcr hτr hlr.hasDerivAt
  have hcomp_rate :
      HasDerivAt (fun r ↦ conformalExpansionRate lamTau (τ r))
        (deriv (conformalExpansionRate lamTau) (τ t) * (lam t)⁻¹) t :=
    hdiff.hasDerivAt.comp t hτ.self_of_nhds
  have hlam2' :
      HasDerivAt (deriv lam)
        (deriv (conformalExpansionRate lamTau) (τ t) * (lam t)⁻¹) t :=
    hcomp_rate.congr_of_eventuallyEq hderiv_eq
  have hval :
      deriv (conformalExpansionRate lamTau) (τ t) * (lam t)⁻¹ =
        δ * (lam t) ^ (-3 * κ - 1) :=
    hlam2'.unique hlam2
  have hrate :
      deriv (conformalExpansionRate lamTau) (τ t) = δ * (lamTau (τ t)) ^ (-3 * κ) := by
    rw [hcomp.eq_of_nhds]
    have hmul :
        deriv (conformalExpansionRate lamTau) (τ t) =
          δ * (lam t) ^ (-3 * κ - 1) * lam t := by
      calc
        deriv (conformalExpansionRate lamTau) (τ t)
          = (deriv (conformalExpansionRate lamTau) (τ t) * (lam t)⁻¹) * lam t := by
            rw [mul_assoc, inv_mul_cancel₀ hlam_pos.ne', mul_one]
        _ = δ * (lam t) ^ (-3 * κ - 1) * lam t := by rw [hval]
    rw [hmul, mul_assoc]
    congr 1
    calc
      (lam t) ^ (-3 * κ - 1) * lam t = (lam t) ^ (-3 * κ - 1) * (lam t) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (lam t) ^ (-3 * κ - 1 + 1) := (Real.rpow_add hlam_pos _ _).symm
      _ = (lam t) ^ (-3 * κ) := by ring_nf
  rw [← hrate]
  exact hdiff.hasDerivAt

/-- In the rescaled time variable $\dot{s} = \lambda^{-\frac{3}{2}\kappa - 1}$, the
mass-critical ODE $\ddot{\lambda} = \delta \lambda^{-3\kappa - 1}$ is equivalent to the Riccati
identity $q'(s) - \frac{3}{2}\kappa q(s)^2 = \delta$ for $q = \lambda_s' / \lambda_s$. -/
theorem s_ode_identity {κ δ t : ℝ} {lam lamS s : ℝ → ℝ}
    (hlam_pos : 0 < lam t)
    (hcomp : (fun r ↦ lamS (s r)) =ᶠ[nhds t] lam)
    (hs : ∀ᶠ r in nhds t, HasDerivAt s ((lam r) ^ (-(3 / 2 : ℝ) * κ - 1)) r)
    (hlamS : ∀ᶠ r in nhds t, DifferentiableAt ℝ lamS (s r))
    (hdiff : DifferentiableAt ℝ (fun σ ↦ deriv lamS σ / lamS σ) (s t))
    (hlam2 : HasDerivAt (deriv lam) (δ * (lam t) ^ (-3 * κ - 1)) t) :
    deriv (fun σ ↦ deriv lamS σ / lamS σ) (s t) -
        (3 / 2 : ℝ) * κ * (deriv lamS (s t) / lamS (s t)) ^ 2 = δ := by
  let q : ℝ → ℝ := fun σ ↦ deriv lamS σ / lamS σ
  have hlam1_at :
      ∀ᶠ r in nhds t,
        HasDerivAt lam (deriv lamS (s r) * (lam r) ^ (-(3 / 2 : ℝ) * κ - 1)) r := by
    filter_upwards [hcomp.eventuallyEq_nhds, hs, hlamS] with r hcr hsr hlr
    exact (hlr.hasDerivAt.comp r hsr).congr_of_eventuallyEq hcr.symm
  have hlam_cont : ContinuousAt lam t := hlam1_at.self_of_nhds.continuousAt
  have hpos_nhds : ∀ᶠ r in nhds t, 0 < lam r :=
    hlam_cont.eventually (Ioi_mem_nhds hlam_pos)
  have hderiv_eq :
      deriv lam =ᶠ[nhds t] fun r ↦ q (s r) * (lam r) ^ (-(3 / 2 : ℝ) * κ) := by
    filter_upwards [hcomp, hlam1_at, hpos_nhds] with r hcr h1r hpr
    rw [h1r.deriv]
    simp only [q, hcr]
    have hpow : lam r * (lam r) ^ (-(3 / 2 : ℝ) * κ - 1) = (lam r) ^ (-(3 / 2 : ℝ) * κ) := by
      calc
        lam r * (lam r) ^ (-(3 / 2 : ℝ) * κ - 1)
          = (lam r) ^ (1 : ℝ) * (lam r) ^ (-(3 / 2 : ℝ) * κ - 1) := by rw [Real.rpow_one]
        _ = (lam r) ^ (1 + (-(3 / 2 : ℝ) * κ - 1)) := (Real.rpow_add hpr _ _).symm
        _ = (lam r) ^ (-(3 / 2 : ℝ) * κ) := by ring_nf
    calc
      deriv lamS (s r) * (lam r) ^ (-(3 / 2 : ℝ) * κ - 1)
        = (deriv lamS (s r) / lam r) * (lam r * (lam r) ^ (-(3 / 2 : ℝ) * κ - 1)) := by
          field_simp [hpr.ne']
      _ = (deriv lamS (s r) / lam r) * (lam r) ^ (-(3 / 2 : ℝ) * κ) := by rw [hpow]
  have hlam1_t : HasDerivAt lam (q (s t) * (lam t) ^ (-(3 / 2 : ℝ) * κ)) t := by
    have h1t := hlam1_at.self_of_nhds
    rwa [← h1t.deriv, hderiv_eq.eq_of_nhds] at h1t
  have hq_comp :
      HasDerivAt (fun r ↦ q (s r))
        (deriv q (s t) * (lam t) ^ (-(3 / 2 : ℝ) * κ - 1)) t :=
    hdiff.hasDerivAt.comp t hs.self_of_nhds
  have hpow_comp :
      HasDerivAt (fun r ↦ (lam r) ^ (-(3 / 2 : ℝ) * κ))
        ((-(3 / 2 : ℝ) * κ) * (lam t) ^ (-(3 / 2 : ℝ) * κ - 1) *
          (q (s t) * (lam t) ^ (-(3 / 2 : ℝ) * κ))) t :=
    (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ) * κ) (Or.inl hlam_pos.ne')).comp t hlam1_t
  have hprod :
      HasDerivAt (fun r ↦ q (s r) * (lam r) ^ (-(3 / 2 : ℝ) * κ))
        (deriv q (s t) * (lam t) ^ (-(3 / 2 : ℝ) * κ - 1) * (lam t) ^ (-(3 / 2 : ℝ) * κ) +
          q (s t) *
            ((-(3 / 2 : ℝ) * κ) * (lam t) ^ (-(3 / 2 : ℝ) * κ - 1) *
              (q (s t) * (lam t) ^ (-(3 / 2 : ℝ) * κ)))) t :=
    hq_comp.mul hpow_comp
  have hlam2' := hprod.congr_of_eventuallyEq hderiv_eq
  have heq := hlam2'.unique hlam2
  have hpow_mul :
      (lam t) ^ (-(3 / 2 : ℝ) * κ - 1) * (lam t) ^ (-(3 / 2 : ℝ) * κ) =
        (lam t) ^ (-3 * κ - 1) := by
    rw [← Real.rpow_add hlam_pos]
    congr 1
    ring
  have hfact :
      (deriv q (s t) - (3 / 2 : ℝ) * κ * (q (s t)) ^ 2) * (lam t) ^ (-3 * κ - 1) =
        δ * (lam t) ^ (-3 * κ - 1) := by
    calc
      (deriv q (s t) - (3 / 2 : ℝ) * κ * (q (s t)) ^ 2) * (lam t) ^ (-3 * κ - 1)
        = (deriv q (s t) - (3 / 2 : ℝ) * κ * (q (s t)) ^ 2) *
            ((lam t) ^ (-(3 / 2 : ℝ) * κ - 1) * (lam t) ^ (-(3 / 2 : ℝ) * κ)) := by
          rw [hpow_mul]
      _ = deriv q (s t) * (lam t) ^ (-(3 / 2 : ℝ) * κ - 1) * (lam t) ^ (-(3 / 2 : ℝ) * κ) +
            q (s t) *
              ((-(3 / 2 : ℝ) * κ) * (lam t) ^ (-(3 / 2 : ℝ) * κ - 1) *
                (q (s t) * (lam t) ^ (-(3 / 2 : ℝ) * κ))) := by ring
      _ = δ * (lam t) ^ (-3 * κ - 1) := heq
  exact mul_right_cancel₀ (Real.rpow_pos_of_pos hlam_pos _).ne' hfact

/-! ### Radial Lagrangian Jacobian -/

/-- The $3$-dimensional spherically symmetric Lagrangian Jacobian
$\mathcal{J}(\eta)(\zeta) = (\eta(\zeta) / \zeta)^2 \eta'(\zeta)$. -/
noncomputable def radialJacobian (η : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  (η ζ / ζ) ^ 2 * deriv η ζ

/-- Unfolding formula for `radialJacobian`. -/
theorem radialJacobian_def (η : ℝ → ℝ) (ζ : ℝ) :
    radialJacobian η ζ = (η ζ / ζ) ^ 2 * deriv η ζ := by
  rfl

/-- The radial Lagrangian Jacobian of a constant map vanishes. -/
@[simp]
theorem radialJacobian_const (c ζ : ℝ) :
    radialJacobian (fun _ ↦ c) ζ = 0 := by
  rw [radialJacobian_def]
  simp [deriv_const]

/-- The radial Lagrangian Jacobian of the identity map equals `1` away from the origin. -/
@[simp]
theorem radialJacobian_id {ζ : ℝ} (hζ : ζ ≠ 0) :
    radialJacobian id ζ = 1 := by
  rw [radialJacobian_def, id_eq, div_self hζ, deriv_id]
  ring

/-- Expansion of the radial Lagrangian Jacobian for a perturbation $\eta(r) = r + \Theta(r)$. -/
theorem radialJacobian_perturbation {Θ : ℝ → ℝ} {ζ : ℝ}
    (hζ : ζ ≠ 0) (hΘ : DifferentiableAt ℝ Θ ζ) :
    radialJacobian (fun r ↦ r + Θ r) ζ = (1 + Θ ζ / ζ) ^ 2 * (1 + deriv Θ ζ) := by
  rw [radialJacobian_def]
  have hd : HasDerivAt (fun r ↦ r + Θ r) (1 + deriv Θ ζ) ζ :=
    (hasDerivAt_id ζ).add hΘ.hasDerivAt
  rw [hd.deriv]
  have hdiv : (ζ + Θ ζ) / ζ = 1 + Θ ζ / ζ := by
    field_simp [hζ]
  rw [hdiv]

/-- Logarithmic time-differentiation identity for the radial Lagrangian Jacobian
$\partial_s \mathcal{J} = \mathcal{J} (\frac{\eta_{s\zeta}}{\eta_\zeta} +
2 \frac{\eta_s}{\eta})$. -/
theorem hasDerivAt_radialJacobian_time {η : ℝ → ℝ → ℝ} {ζ s₀ ηs ηsζ : ℝ}
    (hη : HasDerivAt (fun s ↦ η s ζ) ηs s₀)
    (hηζ : HasDerivAt (fun s ↦ deriv (η s) ζ) ηsζ s₀)
    (hη0 : η s₀ ζ ≠ 0) (hηζ0 : deriv (η s₀) ζ ≠ 0) (hζ : ζ ≠ 0) :
    HasDerivAt (fun s ↦ radialJacobian (η s) ζ)
      (radialJacobian (η s₀) ζ * (ηsζ / deriv (η s₀) ζ + 2 * ηs / η s₀ ζ)) s₀ := by
  have hfn : (fun s ↦ radialJacobian (η s) ζ) =
      fun s ↦ (η s ζ / ζ) ^ 2 * deriv (η s) ζ := by
    funext s
    exact radialJacobian_def (η s) ζ
  rw [hfn, radialJacobian_def]
  have hsq :
      HasDerivAt (fun s ↦ (η s ζ / ζ) ^ 2) (2 * (η s₀ ζ / ζ) ^ (2 - 1) * (ηs / ζ)) s₀ :=
    (hη.div_const ζ).pow 2
  have hprod := hsq.mul hηζ
  convert hprod using 1
  simp only [Nat.reduceSub, pow_one]
  field_simp [hη0, hηζ0, hζ]
  ring

end RelativisticEuler
