module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Eulerian Barotropic Relative Potential and $L^2$ Pressure-Deviation Equivalences

Vacuum-inclusive Eulerian polytropic pressure $P(\rho) = a\rho^\gamma$ ($a > 0$, $\gamma > 1$,
$\rho \ge 0$), relative potential $G(\rho)$ anchored at $\bar{\rho} > 0$, continuous positive
quotient extensions $H(\rho)$ and $K(\rho)$ on $[0, M]$, and uniform finite-measure $L^2$
equivalences under conserved mean density $\bar{\rho} = \mu(\Omega)^{-1}\int_\Omega \rho\,d\mu$.

## Main declarations

- Definitions & `@[simp, grind =]` API: `eulerianPressure`, `eulerianPotential`,
  `eulerianPotentialQuotH`, `eulerianPotentialQuotK` (in `CompressibleNavierStokes`)
- Pointwise calculus & vacuum bounds: `eulerianPressure_zero`, `eulerianPressure_nonneg`,
  `hasDerivAt_eulerianPressure`, `continuous_eulerianPressure`, `eulerianPotential_self`,
  `eulerianPotential_zero`, `eulerianPotential_eq_integral`, `hasDerivAt_eulerianPotential`,
  `mul_deriv_eulerianPotential_eq`, `eulerianPressure_sub_linear_eq`,
  `strictConvexOn_eulerianPressure`, `eulerianPotential_pos_of_ne`, `eulerianPotential_nonneg`,
  `eulerianPotential_eq_zero_iff`, `abs_eulerianPressure_sub_le_of_mem_Icc`,
  `continuous_eulerianPotential`, `continuousOn_eulerianPotential`
- Quotients & $L^2$/$L^r$ bounds: `eulerianPotentialQuotH_pos`,
  `continuous_eulerianPotentialQuotH`, `continuousOn_eulerianPotentialQuotH`,
  `exists_eulerianPotential_sq_bounds`, `eulerianPotentialQuotK_pos`,
  `continuousOn_eulerianPotentialQuotK`, `exists_eulerianPressure_mul_sub_bounds`,
  `integral_sub_const_sq_eq_add_mean`, `integral_sub_mean_sq_le_sub_const_sq`,
  `exists_eulerianPotential_l2_equivalences`, `mean_eulerianPressure_sub_eq`,
  `abs_mean_eulerianPressure_sub_le`, `integral_abs_sub_rpow_le_sq`,
  `integral_abs_eulerianPressure_sub_mean_rpow_le_sq`
- Witnesses: `eulerianPotential_quadratic`, `eulerianPotential_vacuum_witness`,
  `not_eulerianPotential_l2_lower_bound_without_mean`
-/

@[expose] public section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory

section DefinitionsAndPointwiseCalculus

/-- Eulerian barotropic polytropic pressure $P(\rho) = a \rho^\gamma$. -/
noncomputable def eulerianPressure (a γ ρ : ℝ) : ℝ := a * ρ ^ γ

theorem eulerianPressure_def (a γ : ℝ) : eulerianPressure a γ = fun ρ ↦ a * ρ ^ γ := rfl

@[simp, grind =]
theorem eulerianPressure_apply (a γ ρ : ℝ) : eulerianPressure a γ ρ = a * ρ ^ γ := rfl

/-- Eulerian relative potential energy
$G(\rho) = \frac{a}{\gamma - 1}(\rho^\gamma - \bar{\rho}^\gamma
- \gamma \bar{\rho}^{\gamma - 1}(\rho - \bar{\rho}))$. -/
noncomputable def eulerianPotential (a γ ρBar ρ : ℝ) : ℝ :=
  a * (ρ ^ γ - ρBar ^ γ - γ * ρBar ^ (γ - 1) * (ρ - ρBar)) / (γ - 1)

theorem eulerianPotential_def (a γ ρBar : ℝ) : eulerianPotential a γ ρBar =
    fun ρ ↦ a * (ρ ^ γ - ρBar ^ γ - γ * ρBar ^ (γ - 1) * (ρ - ρBar)) / (γ - 1) := rfl

@[simp, grind =]
theorem eulerianPotential_apply (a γ ρBar ρ : ℝ) : eulerianPotential a γ ρBar ρ =
    a * (ρ ^ γ - ρBar ^ γ - γ * ρBar ^ (γ - 1) * (ρ - ρBar)) / (γ - 1) := rfl

/-- Continuous extension $H(\rho) = G(\rho) / (\rho - \bar{\rho})^2$ ($\rho \ne \bar{\rho}$)
with $H(\bar{\rho}) = \frac{a \gamma}{2} \bar{\rho}^{\gamma - 2}$. -/
noncomputable def eulerianPotentialQuotH (a γ ρBar ρ : ℝ) : ℝ :=
  if ρ = ρBar then a * (γ / 2) * ρBar ^ (γ - 2)
  else eulerianPotential a γ ρBar ρ / (ρ - ρBar) ^ 2

theorem eulerianPotentialQuotH_def (a γ ρBar : ℝ) :
    eulerianPotentialQuotH a γ ρBar = fun ρ ↦
      if ρ = ρBar then a * (γ / 2) * ρBar ^ (γ - 2)
      else eulerianPotential a γ ρBar ρ / (ρ - ρBar) ^ 2 := rfl

@[simp, grind =]
theorem eulerianPotentialQuotH_apply (a γ ρBar ρ : ℝ) : eulerianPotentialQuotH a γ ρBar ρ =
    if ρ = ρBar then a * (γ / 2) * ρBar ^ (γ - 2)
    else eulerianPotential a γ ρBar ρ / (ρ - ρBar) ^ 2 := rfl

/-- Continuous extension $K(\rho) = (P(\rho) - P(\bar{\rho}))(\rho - \bar{\rho}) / G(\rho)$
($\rho \ne \bar{\rho}$) with $K(\bar{\rho}) = 2 \bar{\rho}$. -/
noncomputable def eulerianPotentialQuotK (a γ ρBar ρ : ℝ) : ℝ :=
  if ρ = ρBar then 2 * ρBar
  else (eulerianPressure a γ ρ - eulerianPressure a γ ρBar) * (ρ - ρBar) /
    eulerianPotential a γ ρBar ρ

theorem eulerianPotentialQuotK_def (a γ ρBar : ℝ) :
    eulerianPotentialQuotK a γ ρBar = fun ρ ↦
      if ρ = ρBar then 2 * ρBar
      else (eulerianPressure a γ ρ - eulerianPressure a γ ρBar) * (ρ - ρBar) /
        eulerianPotential a γ ρBar ρ := rfl

@[simp, grind =]
theorem eulerianPotentialQuotK_apply (a γ ρBar ρ : ℝ) : eulerianPotentialQuotK a γ ρBar ρ =
    if ρ = ρBar then 2 * ρBar
    else (eulerianPressure a γ ρ - eulerianPressure a γ ρBar) * (ρ - ρBar) /
      eulerianPotential a γ ρBar ρ := rfl

private lemma mul_rpow_sub_one_of_nonneg {γ x : ℝ} (hγ : γ ≠ 0) (hx : 0 ≤ x) :
    x * x ^ (γ - 1) = x ^ γ := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_mul, Real.zero_rpow hγ]
  · rw [mul_comm, ← Real.rpow_add_one hx_pos.ne', sub_add_cancel]

/-- Vanishing of Eulerian polytropic pressure at vacuum $\rho = 0$ for $\gamma \ne 0$. -/
theorem eulerianPressure_zero (a : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    eulerianPressure a γ 0 = 0 := by
  rw [eulerianPressure_apply, Real.zero_rpow hγ, mul_zero]

/-- Nonnegativity $P(\rho) \ge 0$ of Eulerian polytropic pressure for $a \ge 0$ and $\rho \ge 0$. -/
theorem eulerianPressure_nonneg {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ eulerianPressure a γ ρ := mul_nonneg ha (Real.rpow_nonneg hρ γ)

/-- Global derivative $P'(\rho) = a \gamma \rho^{\gamma - 1}$ for $\gamma \ge 1$, valid at
vacuum $\rho = 0$ as well as $\rho > 0$. -/
theorem hasDerivAt_eulerianPressure (a : ℝ) {γ : ℝ} (hγ : 1 ≤ γ) (ρ : ℝ) :
    HasDerivAt (eulerianPressure a γ) (a * γ * ρ ^ (γ - 1)) ρ := by
  simpa only [eulerianPressure_def, mul_assoc] using
    (Real.hasDerivAt_rpow_const (Or.inr hγ)).const_mul a

/-- Global continuity of Eulerian polytropic pressure $\rho \mapsto a \rho^\gamma$ for
$\gamma \ge 0$. -/
theorem continuous_eulerianPressure (a : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (eulerianPressure a γ) := continuous_const.mul (Real.continuous_rpow_const hγ)

/-- Diagonal vanishing $G(\bar{\rho}) = 0$ of the Eulerian relative potential. -/
@[grind =]
theorem eulerianPotential_self (a γ ρBar : ℝ) : eulerianPotential a γ ρBar ρBar = 0 := by
  simp [eulerianPotential_apply]

/-- Vacuum evaluation $G(0) = a \bar{\rho}^\gamma$ for $\gamma > 1$ and $\bar{\rho} \ge 0$. -/
theorem eulerianPotential_zero (a : ℝ) {γ ρBar : ℝ} (hγ : 1 < γ) (hρBar : 0 ≤ ρBar) :
    eulerianPotential a γ ρBar 0 = a * ρBar ^ γ := by
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  rw [eulerianPotential_apply, Real.zero_rpow hγ0]
  field_simp [(sub_pos.mpr hγ).ne']
  linear_combination a * γ * mul_rpow_sub_one_of_nonneg hγ0 hρBar

/-- Integral representation
$G(\rho) = \rho \int_{\bar{\rho}}^{\rho} \frac{P(s) - P(\bar{\rho})}{s^2}\,ds$
for $\gamma \ne 1$ and $\bar{\rho}, \rho > 0$. -/
theorem eulerianPotential_eq_integral (a : ℝ) {γ : ℝ} (hγ : γ ≠ 1) {ρBar ρ : ℝ}
    (hρBar : 0 < ρBar) (hρ : 0 < ρ) :
    eulerianPotential a γ ρBar ρ =
      ρ * ∫ s in ρBar..ρ, (eulerianPressure a γ s - eulerianPressure a γ ρBar) / s ^ 2 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hs_pos : ∀ s ∈ uIcc ρBar ρ, 0 < s := fun _ hs ↦ (lt_min hρBar hρ).trans_le hs.1
  have hderiv : ∀ s ∈ uIcc ρBar ρ,
      HasDerivAt (fun s ↦ a * (s ^ (γ - 1) / (γ - 1) + ρBar ^ γ / s))
        ((eulerianPressure a γ s - eulerianPressure a γ ρBar) / s ^ 2) s := by
    intro s hs; have hs0 := hs_pos s hs
    have hd2 : HasDerivAt (fun x ↦ ρBar ^ γ / x) (-(ρBar ^ γ / s ^ 2)) s := by
      simpa only [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hs0.ne').const_mul (ρBar ^ γ)
    refine ((((Real.hasDerivAt_rpow_const (Or.inl hs0.ne')).div_const (γ - 1)).add
      hd2).const_mul a).congr_deriv ?_
    rw [show γ - 1 - 1 = γ - 2 by ring, eulerianPressure_apply, eulerianPressure_apply,
      show s ^ γ = s ^ (γ - 2) * s ^ (2 : ℝ) by rw [← Real.rpow_add hs0, sub_add_cancel],
      Real.rpow_two]
    field_simp [hγ1, hs0.ne']; ring
  have hg_cont : ContinuousOn
      (fun s ↦ (eulerianPressure a γ s - eulerianPressure a γ ρBar) / s ^ 2) (uIcc ρBar ρ) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦ Or.inl
      (hs_pos s hs).ne')).sub continuousOn_const).div (continuous_pow 2).continuousOn
      fun s hs ↦ pow_ne_zero 2 (hs_pos s hs).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable,
    eulerianPotential_apply, Real.rpow_sub_one hρ.ne', Real.rpow_sub_one hρBar.ne']
  field_simp [hγ1, hρ.ne', hρBar.ne']; ring

/-- Global derivative
$G'(\rho) = \frac{a \gamma}{\gamma - 1}(\rho^{\gamma - 1} - \bar{\rho}^{\gamma - 1})$
for $\gamma > 1$, valid at vacuum $\rho = 0$ as well as $\rho > 0$. -/
theorem hasDerivAt_eulerianPotential (a : ℝ) {γ : ℝ} (hγ : 1 < γ) (ρBar ρ : ℝ) :
    HasDerivAt (eulerianPotential a γ ρBar)
      (a * γ * (ρ ^ (γ - 1) - ρBar ^ (γ - 1)) / (γ - 1)) ρ := by
  simpa only [eulerianPotential_def, Pi.sub_apply] using
    ((((((Real.hasDerivAt_rpow_const (Or.inr hγ.le) (x := ρ)).sub_const (ρBar ^ γ)).sub
      (((hasDerivAt_id' ρ).sub_const ρBar).const_mul (γ * ρBar ^ (γ - 1)))).const_mul
      a).div_const (γ - 1)).congr_deriv (by ring))

/-- Vacuum-inclusive relation $\rho G'(\rho) = G(\rho) + P(\rho) - P(\bar{\rho})$
for $\gamma > 1$ and $\bar{\rho}, \rho \ge 0$. -/
theorem mul_deriv_eulerianPotential_eq (a : ℝ) {γ ρBar ρ : ℝ} (hγ : 1 < γ)
    (hρBar : 0 ≤ ρBar) (hρ : 0 ≤ ρ) :
    ρ * deriv (eulerianPotential a γ ρBar) ρ =
      eulerianPotential a γ ρBar ρ + eulerianPressure a γ ρ - eulerianPressure a γ ρBar := by
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  rw [(hasDerivAt_eulerianPotential a hγ ρBar ρ).deriv, eulerianPotential_apply,
    eulerianPressure_apply, eulerianPressure_apply]
  field_simp [(sub_pos.mpr hγ).ne']
  linear_combination a * γ * mul_rpow_sub_one_of_nonneg hγ0 hρ -
    a * γ * mul_rpow_sub_one_of_nonneg hγ0 hρBar

/-- Taylor remainder identity
$P(\rho) - P(\bar{\rho}) - a\gamma\bar{\rho}^{\gamma - 1}(\rho - \bar{\rho})
= (\gamma - 1) G(\rho)$ for $\gamma \ne 1$. -/
theorem eulerianPressure_sub_linear_eq (a : ℝ) {γ : ℝ} (hγ : γ ≠ 1) (ρBar ρ : ℝ) :
    eulerianPressure a γ ρ - eulerianPressure a γ ρBar -
        a * γ * ρBar ^ (γ - 1) * (ρ - ρBar) =
      (γ - 1) * eulerianPotential a γ ρBar ρ := by
  rw [eulerianPressure_apply, eulerianPressure_apply, eulerianPotential_apply]
  field_simp [sub_ne_zero.mpr hγ]

/-- Strict convexity of Eulerian polytropic pressure $P(\rho) = a \rho^\gamma$ on $[0, \infty)$
for $a > 0$ and $\gamma > 1$. -/
theorem strictConvexOn_eulerianPressure {a γ : ℝ} (ha : 0 < a) (hγ : 1 < γ) :
    StrictConvexOn ℝ (Ici 0) (eulerianPressure a γ) := by
  have hsc := strictConvexOn_rpow hγ
  refine ⟨hsc.1, fun _ hx _ hy hxy _ _ hc hd hcd ↦ ?_⟩
  simpa only [eulerianPressure_apply, smul_eq_mul, mul_add, mul_assoc, mul_left_comm] using
    mul_lt_mul_of_pos_left (hsc.2 hx hy hxy hc hd hcd) ha

/-- Strict positivity $G(\rho) > 0$ for $a > 0$, $\gamma > 1$, $\bar{\rho}, \rho \ge 0$, and
$\rho \ne \bar{\rho}$ (including $\rho = 0$). -/
theorem eulerianPotential_pos_of_ne {a γ : ℝ} (ha : 0 < a) (hγ : 1 < γ) {ρBar ρ : ℝ}
    (hρBar : 0 ≤ ρBar) (hρ : 0 ≤ ρ) (hne : ρ ≠ ρBar) :
    0 < eulerianPotential a γ ρBar ρ := by
  have hsc := strictConvexOn_eulerianPressure ha hγ
  have hd := hasDerivAt_eulerianPressure a hγ.le ρBar
  refine pos_of_mul_pos_right (by
    rw [← eulerianPressure_sub_linear_eq a hγ.ne' ρBar ρ]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := hsc.slope_lt_of_hasDerivAt hρ hρBar hlt hd
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hs; linarith
    · have hs := hsc.lt_slope_of_hasDerivAt hρBar hρ hgt hd
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hs; linarith) (sub_pos.mpr hγ).le

/-- Nonnegativity $G(\rho) \ge 0$ for $a \ge 0$, $\gamma > 1$, and $\bar{\rho}, \rho \ge 0$. -/
theorem eulerianPotential_nonneg {a γ : ℝ} (ha : 0 ≤ a) (hγ : 1 < γ) {ρBar ρ : ℝ}
    (hρBar : 0 ≤ ρBar) (hρ : 0 ≤ ρ) : 0 ≤ eulerianPotential a γ ρBar ρ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [eulerianPotential_apply]
  · exact (eq_or_ne ρ ρBar).elim (fun h ↦ h ▸ by simp)
      fun h ↦ (eulerianPotential_pos_of_ne ha_pos hγ hρBar hρ h).le

/-- Definite vanishing characterization $G(\rho) = 0 \iff \rho = \bar{\rho}$ for $a > 0$,
$\gamma > 1$, and $\bar{\rho}, \rho \ge 0$. -/
theorem eulerianPotential_eq_zero_iff {a γ : ℝ} (ha : 0 < a) (hγ : 1 < γ) {ρBar ρ : ℝ}
    (hρBar : 0 ≤ ρBar) (hρ : 0 ≤ ρ) :
    eulerianPotential a γ ρBar ρ = 0 ↔ ρ = ρBar :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (eulerianPotential_pos_of_ne ha hγ hρBar hρ hne).ne' h0,
    fun h ↦ h ▸ eulerianPotential_self a γ ρBar⟩

/-- Vacuum-inclusive Lipschitz bound on $[0, M]$ for $a \ge 0$, $\gamma > 1$, and
$\rho_1, \rho_2 \in [0, M]$:
$|P(\rho_1) - P(\rho_2)| \le a \gamma M^{\gamma - 1} |\rho_1 - \rho_2|$. -/
theorem abs_eulerianPressure_sub_le_of_mem_Icc {a γ M ρ₁ ρ₂ : ℝ} (ha : 0 ≤ a)
    (hγ : 1 < γ) (h₁ : ρ₁ ∈ Icc 0 M) (h₂ : ρ₂ ∈ Icc 0 M) :
    |eulerianPressure a γ ρ₁ - eulerianPressure a γ ρ₂| ≤
      a * γ * M ^ (γ - 1) * |ρ₁ - ρ₂| := by
  wlog hle : ρ₁ ≤ ρ₂ generalizing ρ₁ ρ₂
  · rw [abs_sub_comm, abs_sub_comm ρ₁ ρ₂]; exact this h₂ h₁ (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl | hxy
  · simp
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (eulerianPressure a γ)
    (fun z ↦ a * γ * z ^ (γ - 1)) hxy (continuous_eulerianPressure a hγ_pos.le).continuousOn
    fun z _ ↦ hasDerivAt_eulerianPressure a hγ.le z
  have hsub : 0 < ρ₂ - ρ₁ := sub_pos.mpr hxy
  have hc_nn : 0 ≤ c := h₁.1.trans hc.1.le
  rw [show eulerianPressure a γ ρ₁ - eulerianPressure a γ ρ₂ =
        -(a * γ * c ^ (γ - 1) * (ρ₂ - ρ₁))
      by rw [eq_div_iff hsub.ne'] at hslope; linarith,
    abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg ha hγ_pos.le)
      (Real.rpow_nonneg hc_nn _)), abs_sub_comm ρ₁ ρ₂, abs_of_pos hsub]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hc_nn (hc.2.le.trans h₂.2) (sub_nonneg.mpr hγ.le))
    (mul_nonneg ha hγ_pos.le)) hsub.le

/-- Global continuity of the Eulerian relative potential $\rho \mapsto G(\rho)$ on $\mathbb{R}$
for $\gamma \ge 0$. -/
theorem continuous_eulerianPotential (a : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ρBar : ℝ) :
    Continuous (eulerianPotential a γ ρBar) := by
  rw [eulerianPotential_def]
  exact ((continuous_const.mul (((Real.continuous_rpow_const hγ).sub continuous_const).sub
    (continuous_const.mul (continuous_id.sub continuous_const)))).div_const (γ - 1))

/-- Continuity of the Eulerian relative potential $\rho \mapsto G(\rho)$ on $[0, \infty)$ for
$\gamma \ge 0$. -/
theorem continuousOn_eulerianPotential (a : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ρBar : ℝ) :
    ContinuousOn (eulerianPotential a γ ρBar) (Ici 0) :=
  (continuous_eulerianPotential a hγ ρBar).continuousOn

end DefinitionsAndPointwiseCalculus

section ContinuousQuotientsAndCoercivity

private lemma continuous_ite_eq {f : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hf_ne : ∀ x ≠ x₀, ContinuousAt f x) (hf_lim : Tendsto f (𝓝[≠] x₀) (𝓝 y₀)) :
    Continuous (fun x ↦ if x = x₀ then y₀ else f x) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases eq_or_ne x x₀ with rfl | hne
  · rw [continuousAt_iff_punctured_nhds, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact hf_lim.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦
      (ite_eq_right_iff.mpr fun h ↦ (hy h).elim).symm)
  · exact (hf_ne x hne).congr_of_eventuallyEq (eventually_of_mem (isOpen_ne.mem_nhds hne)
      fun _ hy ↦ ite_eq_right_iff.mpr fun h ↦ (hy h).elim)

private lemma exists_eulerianPotential_eq_quadratic (a : ℝ) {γ ρBar ρ : ℝ}
    (hγ : 1 < γ) (hρBar : 0 < ρBar) (hρ : 0 ≤ ρ) (hne : ρ ≠ ρBar) :
    ∃ c ∈ Ioo (min ρ ρBar) (max ρ ρBar),
      eulerianPotential a γ ρBar ρ = a * (γ / 2) * c ^ (γ - 2) * (ρ - ρBar) ^ 2 := by
  have hgd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - ρBar) ^ 2) (2 * (x - ρBar)) x := fun x ↦
    ((((hasDerivAt_id' x).sub_const ρBar).mul ((hasDerivAt_id' x).sub_const ρBar)).congr_deriv
      (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, sq])
  obtain ⟨c₁, hc₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (eulerianPotential a γ ρBar) (fun x ↦ a * γ * (x ^ (γ - 1) - ρBar ^ (γ - 1)) / (γ - 1))
    (min_lt_max.mpr hne)
    (continuous_eulerianPotential a (zero_le_one.trans hγ.le) ρBar).continuousOn
    (fun x _ ↦ hasDerivAt_eulerianPotential a hγ ρBar x) (fun t ↦ (t - ρBar) ^ 2)
    (fun x ↦ 2 * (x - ρBar)) (by fun_prop) (fun x _ ↦ hgd x)
  have ⟨hcross, hc₁_ne⟩ :
      (ρ - ρBar) ^ 2 * (a * γ * (c₁ ^ (γ - 1) - ρBar ^ (γ - 1)) / (γ - 1)) =
        eulerianPotential a γ ρBar ρ * (2 * (c₁ - ρBar)) ∧ c₁ ≠ ρBar := by
    have hfb := eulerianPotential_self a γ ρBar
    have hgb : (ρBar - ρBar) ^ 2 = 0 := by simp
    rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      [rw [min_eq_left hlt.le, max_eq_right hlt.le, hfb, hgb] at hratio;
       rw [min_eq_right hgt.le, max_eq_left hgt.le, hfb, hgb] at hratio]
    · exact ⟨by linarith, (hc₁.2.trans_eq (max_eq_right hlt.le)).ne⟩
    · exact ⟨by linarith, ((min_eq_right hgt.le).symm.trans_lt hc₁.1).ne'⟩
  have hu₁_pos : 0 < min c₁ ρBar := lt_min ((le_min hρ hρBar.le).trans_lt hc₁.1) hρBar
  obtain ⟨c₂, hc₂, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (γ - 1))
    (fun x ↦ (γ - 1) * x ^ (γ - 2)) (min_lt_max.mpr hc₁_ne)
    (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (hu₁_pos.trans_le hx.1).ne')
    (fun _ hx ↦ by simpa only [show γ - 1 - 1 = γ - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl (hu₁_pos.trans hx.1).ne'))
  have hdiff :
      c₁ ^ (γ - 1) - ρBar ^ (γ - 1) = (γ - 1) * c₂ ^ (γ - 2) * (c₁ - ρBar) := by
    rcases lt_or_gt_of_ne hc₁_ne with h | h <;>
      [rw [min_eq_left h.le, max_eq_right h.le, eq_div_iff (sub_pos.mpr h).ne'] at hslope;
       rw [min_eq_right h.le, max_eq_left h.le, eq_div_iff (sub_pos.mpr h).ne'] at hslope] <;>
      linarith
  refine ⟨c₂, ⟨(le_min hc₁.1.le (min_le_right ρ ρBar)).trans_lt hc₂.1,
    hc₂.2.trans_le (max_le hc₁.2.le (le_max_right ρ ρBar))⟩, ?_⟩
  rw [hdiff] at hcross
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hc₁_ne))
  have h1 : 2 * (c₁ - ρBar) * eulerianPotential a γ ρBar ρ = (ρ - ρBar) ^ 2 *
      (a * γ * ((γ - 1) * c₂ ^ (γ - 2) * (c₁ - ρBar)) / (γ - 1)) := by linarith
  rw [h1]; field_simp [(sub_pos.mpr hγ).ne']

private lemma exists_bounds_of_quot_pos {M ρBar : ℝ} (hρBar : 0 ≤ ρBar) (hM : ρBar ≤ M)
    {A B Q : ℝ → ℝ} (hcont : ContinuousOn Q (Icc 0 M))
    (hpos : ∀ ρ ∈ Icc 0 M, 0 < Q ρ) (hB : ∀ ρ ∈ Icc 0 M, 0 ≤ B ρ)
    (hdiag : A ρBar = 0 ∧ B ρBar = 0)
    (heq : ∀ ρ ∈ Icc 0 M, ρ ≠ ρBar → A ρ = Q ρ * B ρ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ ρ ∈ Icc 0 M, c * B ρ ≤ A ρ ∧ A ρ ≤ C * B ρ := by
  have hne : (Icc 0 M).Nonempty := ⟨0, left_mem_Icc.mpr (hρBar.trans hM)⟩
  obtain ⟨ρ_min, hmin_mem, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨ρ_max, hmax_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨Q ρ_min, Q ρ_max, hpos ρ_min hmin_mem, hpos ρ_max hmax_mem, fun ρ hρ ↦ ?_⟩
  rcases eq_or_ne ρ ρBar with rfl | hne_ρ
  · simp [hdiag.1, hdiag.2]
  · rw [heq ρ hρ hne_ρ]
    exact ⟨mul_le_mul_of_nonneg_right (hmin hρ) (hB ρ hρ),
      mul_le_mul_of_nonneg_right (hmax hρ) (hB ρ hρ)⟩

/-- Strict positivity $H(\rho) > 0$ of the continuous quotient extension for $a > 0$,
$\gamma > 1$, $\bar{\rho} > 0$, and $\rho \ge 0$ (including vacuum $\rho = 0$). -/
theorem eulerianPotentialQuotH_pos {a γ ρBar ρ : ℝ} (ha : 0 < a) (hγ : 1 < γ)
    (hρBar : 0 < ρBar) (hρ : 0 ≤ ρ) : 0 < eulerianPotentialQuotH a γ ρBar ρ := by
  rw [eulerianPotentialQuotH_apply]; split_ifs with h
  · exact mul_pos (mul_pos ha (half_pos (zero_lt_one.trans hγ))) (Real.rpow_pos_of_pos hρBar _)
  · exact div_pos (eulerianPotential_pos_of_ne ha hγ hρBar.le hρ h)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

/-- Global continuity of the desingularized quotient $H(\rho)$ on $\mathbb{R}$ for $\gamma > 1$
and $\bar{\rho} > 0$. -/
theorem continuous_eulerianPotentialQuotH (a : ℝ) {γ ρBar : ℝ} (hγ : 1 < γ)
    (hρBar : 0 < ρBar) : Continuous (eulerianPotentialQuotH a γ ρBar) := by
  rw [eulerianPotentialQuotH_def]
  refine continuous_ite_eq (fun ρ hne ↦ ((continuous_eulerianPotential a
    (zero_le_one.trans hγ.le) ρBar).continuousAt).div
    ((continuousAt_id.sub continuousAt_const).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hne))) ?_
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hρBar.ne')) :
      ContinuousAt (fun s : ℝ ↦ a * (γ / 2) * s ^ (γ - 2)) ρBar) ε hε
  refine ⟨min δ (ρBar / 2), lt_min hδ_pos (half_pos hρBar), fun ρ hne hdist ↦ ?_⟩
  have hρ_pos : 0 < ρ := by
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_lt_iff.mp (lt_of_lt_of_le hdist (min_le_right _ _))]
  obtain ⟨c, hc, heq⟩ := exists_eulerianPotential_eq_quadratic a hγ hρBar hρ_pos.le hne
  rw [heq, mul_div_cancel_right₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
  refine hδ ((?_ : dist c ρBar < dist ρ ρBar).trans (lt_of_lt_of_le hdist (min_le_left _ _)))
  rw [Real.dist_eq, Real.dist_eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    [rw [min_eq_left hlt.le, max_eq_right hlt.le] at hc;
     rw [min_eq_right hgt.le, max_eq_left hgt.le] at hc]
  · rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hc.1]
  · rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hc.2]

/-- Continuity of the desingularized quotient $H(\rho)$ on $[0, M]$ for $\gamma > 1$ and
$\bar{\rho} > 0$. -/
theorem continuousOn_eulerianPotentialQuotH (a : ℝ) {γ ρBar : ℝ} (hγ : 1 < γ)
    (hρBar : 0 < ρBar) (M : ℝ) :
    ContinuousOn (eulerianPotentialQuotH a γ ρBar) (Icc 0 M) :=
  (continuous_eulerianPotentialQuotH a hγ hρBar).continuousOn

/-- Two-sided pointwise quadratic coercivity of the Eulerian potential on $[0, M]$: for $a > 0$,
$\gamma > 1$, $0 < \bar{\rho} \le M$, there exist $0 < c, C$ such that
$c(\rho - \bar{\rho})^2 \le G(\rho) \le C(\rho - \bar{\rho})^2$ for all $\rho \in [0, M]$. -/
theorem exists_eulerianPotential_sq_bounds {a γ ρBar M : ℝ} (ha : 0 < a) (hγ : 1 < γ)
    (hρBar : 0 < ρBar) (hM : ρBar ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 M,
      c * (ρ - ρBar) ^ 2 ≤ eulerianPotential a γ ρBar ρ ∧
        eulerianPotential a γ ρBar ρ ≤ C * (ρ - ρBar) ^ 2 :=
  exists_bounds_of_quot_pos hρBar.le hM (continuousOn_eulerianPotentialQuotH a hγ hρBar M)
    (fun _ hρ ↦ eulerianPotentialQuotH_pos ha hγ hρBar hρ.1) (fun _ _ ↦ sq_nonneg _)
    ⟨eulerianPotential_self a γ ρBar, by simp⟩ fun ρ _ hne ↦ by
      rw [eulerianPotentialQuotH_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hne))]

/-- Strict positivity $K(\rho) > 0$ of the pressure-product quotient for $a > 0$, $\gamma > 1$,
$\bar{\rho} > 0$, and $\rho \ge 0$ (including vacuum $\rho = 0$). -/
theorem eulerianPotentialQuotK_pos {a γ ρBar ρ : ℝ} (ha : 0 < a) (hγ : 1 < γ)
    (hρBar : 0 < ρBar) (hρ : 0 ≤ ρ) : 0 < eulerianPotentialQuotK a γ ρBar ρ := by
  rw [eulerianPotentialQuotK_apply]; split_ifs with h
  · positivity
  · have hmono : StrictMonoOn (eulerianPressure a γ) (Ici 0) := fun _ hx _ hy hxy ↦
      mul_lt_mul_of_pos_left
        (Real.strictMonoOn_rpow_Ici_of_exponent_pos (zero_lt_one.trans hγ) hx hy hxy) ha
    refine div_pos ?_ (eulerianPotential_pos_of_ne ha hγ hρBar.le hρ h)
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hmono hρ hρBar.le hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (hmono hρBar.le hρ hgt)) (sub_pos.mpr hgt)

/-- Continuity of the pressure-product quotient $K(\rho)$ on $[0, M]$ for $a > 0$, $\gamma > 1$,
and $\bar{\rho} > 0$. -/
theorem continuousOn_eulerianPotentialQuotK {a γ ρBar : ℝ} (ha : 0 < a) (hγ : 1 < γ)
    (hρBar : 0 < ρBar) (M : ℝ) :
    ContinuousOn (eulerianPotentialQuotK a γ ρBar) (Icc 0 M) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hQ_cont : Continuous (fun ρ ↦ if ρ = ρBar then a * γ * ρBar ^ (γ - 1)
      else (eulerianPressure a γ ρ - eulerianPressure a γ ρBar) / (ρ - ρBar)) :=
    continuous_ite_eq (fun ρ hne ↦ ((continuous_eulerianPressure a
      hγ_pos.le).continuousAt.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hne)) ((hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_eulerianPressure a hγ.le ρBar)).congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ slope_def_field _ _ _))
  refine ContinuousOn.congr (ContinuousOn.div hQ_cont.continuousOn
    (continuousOn_eulerianPotentialQuotH a hγ hρBar M) fun _ hρ ↦
      (eulerianPotentialQuotH_pos ha hγ hρBar hρ.1).ne') fun ρ hρ ↦ ?_
  simp only [Pi.div_apply]; rw [eulerianPotentialQuotK_apply, eulerianPotentialQuotH_apply]
  rcases eq_or_ne ρ ρBar with rfl | hne
  · simp only [↓reduceIte]
    rw [show ρ ^ (γ - 1) = ρ ^ (γ - 2) * ρ by rw [← Real.rpow_add_one hρBar.ne']; ring_nf]
    field_simp [ha.ne', hγ_pos.ne', (Real.rpow_pos_of_pos hρBar (γ - 2)).ne']
  · simp only [hne, ↓reduceIte]
    field_simp [sub_ne_zero.mpr hne, (eulerianPotential_pos_of_ne ha hγ hρBar.le hρ.1 hne).ne']

/-- Two-sided pointwise equivalence between $(P(\rho) - P(\bar{\rho}))(\rho - \bar{\rho})$ and
$G(\rho)$ on $[0, M]$ for $a > 0$, $\gamma > 1$, and $0 < \bar{\rho} \le M$. -/
theorem exists_eulerianPressure_mul_sub_bounds {a γ ρBar M : ℝ} (ha : 0 < a) (hγ : 1 < γ)
    (hρBar : 0 < ρBar) (hM : ρBar ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 M,
      c * eulerianPotential a γ ρBar ρ ≤
          (eulerianPressure a γ ρ - eulerianPressure a γ ρBar) * (ρ - ρBar) ∧
        (eulerianPressure a γ ρ - eulerianPressure a γ ρBar) * (ρ - ρBar) ≤
          C * eulerianPotential a γ ρBar ρ :=
  exists_bounds_of_quot_pos hρBar.le hM (continuousOn_eulerianPotentialQuotK ha hγ hρBar M)
    (fun _ hρ ↦ eulerianPotentialQuotK_pos ha hγ hρBar hρ.1)
    (fun _ hρ ↦ eulerianPotential_nonneg ha.le hγ hρBar.le hρ.1)
    ⟨by simp, eulerianPotential_self a γ ρBar⟩ fun ρ hρ hne ↦ by
      rw [eulerianPotentialQuotK_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        div_mul_cancel₀ _ (eulerianPotential_pos_of_ne ha hγ hρBar.le hρ.1 hne).ne']

end ContinuousQuotientsAndCoercivity

section L2EquivalencesAndInterpolation

private lemma integrable_sub_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    Integrable (fun x ↦ (f x - c) ^ 2) μ := by
  simpa only [Pi.sub_apply] using (hf.sub (memLp_const c)).integrable_sq

private lemma integrable_sub_mul_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (c₁ c₂ : ℝ) : Integrable (fun x ↦ (f x - c₁) * (g x - c₂)) μ :=
  ((hf.sub (memLp_const c₁)).integrable_mul (hg.sub (memLp_const c₂))).congr
    (ae_of_all μ fun _ ↦ by simp only [Pi.mul_apply, Pi.sub_apply])

/-- Orthogonal mean-variance decomposition in $L^2(\mu)$ on a finite-measure space with
$\mu(\Omega) > 0$: setting $\bar{f} := \mu(\Omega)^{-1} \int_\Omega f\,d\mu$,
$\int (f - c)^2\,d\mu = \int (f - \bar{f})^2\,d\mu + \mu(\Omega)(\bar{f} - c)^2$. -/
theorem integral_sub_const_sq_eq_add_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ) {f : X → ℝ} (hf : MemLp f 2 μ)
    (c : ℝ) :
    let fBar := (∫ x, f x ∂μ) / μ.real Set.univ
    ∫ x, (f x - c) ^ 2 ∂μ =
      (∫ x, (f x - fBar) ^ 2 ∂μ) + μ.real Set.univ * (fBar - c) ^ 2 := by
  intro fBar
  have hint_f := hf.integrable one_le_two
  have hint_sq := integrable_sub_sq hf fBar
  have hint_cross : Integrable (fun x ↦ 2 * (fBar - c) * (f x - fBar)) μ := by
    simpa only [Pi.sub_apply] using (hint_f.sub (integrable_const fBar)).const_mul _
  have hzero : ∫ x, 2 * (fBar - c) * (f x - fBar) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hint_f (integrable_const fBar), integral_const,
      smul_eq_mul, mul_div_cancel₀ _ hμ.ne', sub_self, mul_zero]
  simp_rw [show ∀ x, (f x - c) ^ 2 =
    (f x - fBar) ^ 2 + 2 * (fBar - c) * (f x - fBar) + (fBar - c) ^ 2 from fun _ ↦ by ring]
  rw [integral_add (f := fun x ↦ (f x - fBar) ^ 2 + 2 * (fBar - c) * (f x - fBar))
    (hint_sq.add hint_cross) (integrable_const _),
    integral_add (f := fun x ↦ (f x - fBar) ^ 2) hint_sq hint_cross, hzero, add_zero,
    integral_const, smul_eq_mul]

/-- Optimality of the mean in $L^2(\mu)$:
$\int (f - \bar{f})^2\,d\mu \le \int (f - c)^2\,d\mu$ for every constant $c \in \mathbb{R}$. -/
theorem integral_sub_mean_sq_le_sub_const_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ) {f : X → ℝ} (hf : MemLp f 2 μ)
    (c : ℝ) :
    let fBar := (∫ x, f x ∂μ) / μ.real Set.univ
    ∫ x, (f x - fBar) ^ 2 ∂μ ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  intro fBar; rw [integral_sub_const_sq_eq_add_mean hμ hf c]
  linarith [mul_nonneg hμ.le (sq_nonneg (fBar - c))]

private lemma memLp_eulerianPressure_of_mem_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (a : ℝ) {γ M : ℝ} (hγ : 0 ≤ γ) {ρ : X → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μ) (hρ_mem : ∀ᵐ x ∂μ, ρ x ∈ Icc 0 M) :
    MemLp (fun x ↦ eulerianPressure a γ (ρ x)) 2 μ := by
  refine MemLp.of_bound ((continuous_eulerianPressure a hγ).comp_aestronglyMeasurable hρ_meas)
    (|a| * M ^ γ) (hρ_mem.mono fun x hx ↦ ?_)
  rw [eulerianPressure_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1 γ)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 hγ) (abs_nonneg a)

private lemma integrable_eulerianPotential_of_mem_Icc {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {a γ ρBar M : ℝ} (hγ : 0 ≤ γ) {ρ : X → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μ) (hρ_mem : ∀ᵐ x ∂μ, ρ x ∈ Icc 0 M) :
    Integrable (fun x ↦ eulerianPotential a γ ρBar (ρ x)) μ := by
  have hG_cont := continuous_eulerianPotential a hγ ρBar
  by_cases hM : 0 ≤ M
  · obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hG_cont.norm.continuousOn
    exact (MemLp.of_bound (hG_cont.comp_aestronglyMeasurable hρ_meas) B
      (hρ_mem.mono fun _ hx ↦ hB ⟨_, hx, rfl⟩)).integrable one_le_two
  · have h_empty : μ = 0 := Measure.measure_univ_eq_zero.mp <| by
      rw [← measure_mono_null (fun x _ ↦ show ¬ (ρ x ∈ Icc 0 M) from
        fun hx ↦ hM (hx.1.trans hx.2)) hρ_mem]
    subst h_empty; exact integrable_zero_measure

private lemma memLp_rho_of_mem_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {M : ℝ} {ρ : X → ℝ} (hρ_meas : AEStronglyMeasurable ρ μ)
    (hρ_mem : ∀ᵐ x ∂μ, ρ x ∈ Icc 0 M) : MemLp ρ 2 μ :=
  MemLp.of_bound hρ_meas M (hρ_mem.mono fun _ hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2)

private lemma mul_integral_le_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (c : ℝ)
    (h : ∀ᵐ x ∂μ, c * f x ≤ g x) : c * ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  rw [← integral_const_mul]; exact integral_mono_ae (hf.const_mul c) hg h

private lemma integral_le_mul_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (C : ℝ)
    (h : ∀ᵐ x ∂μ, f x ≤ C * g x) : ∫ x, f x ∂μ ≤ C * ∫ x, g x ∂μ := by
  rw [← integral_const_mul]; exact integral_mono_ae hf (hg.const_mul C) h

private lemma mul_le_of_le_mul {c K A B : ℝ} (hK : 0 < K) (hc : c ≤ 1 / K) (hA : 0 ≤ A)
    (h : A ≤ K * B) : c * A ≤ B :=
  (mul_le_mul_of_nonneg_right hc hA).trans <| by
    simpa [← mul_assoc, hK.ne'] using mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hK.le)

private lemma le_mul_of_mul_le {k C A B : ℝ} (hk : 0 < k) (hC : 1 / k ≤ C) (hA : 0 ≤ A)
    (h : k * B ≤ A) : B ≤ C * A :=
  (by simpa [← mul_assoc, hk.ne'] using
      mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hk.le) : B ≤ (1 / k) * A).trans
    (mul_le_mul_of_nonneg_right hC hA)

/-- Uniform finite-measure $L^2$ equivalences for the Eulerian barotropic relative potential
energy $G(\rho)$: for $a > 0$, $\gamma > 1$, and $0 < \bar{\rho} \le M$, there exist uniform
positive constants $c, C > 0$ depending only on $(a, \gamma, \bar{\rho}, M)$ such that for every
finite-measure space $(X, \mu)$ with $\mu(X) > 0$ and every measurable density
$\rho : X \to [0, M]$ satisfying $\mu(X)^{-1} \int_X \rho\,d\mu = \bar{\rho}$, the quantities
$\int_X G(\rho)\,d\mu$, $\|\rho - \bar{\rho}\|_{L^2(\mu)}^2$, $\|P(\rho) - \bar{P}\|_{L^2(\mu)}^2$,
and $\int_X (P(\rho) - P(\bar{\rho}))(\rho - \bar{\rho})\,d\mu$ are mutually equivalent. -/
theorem exists_eulerianPotential_l2_equivalences {a γ ρBar M : ℝ} (ha : 0 < a) (hγ : 1 < γ)
    (hρBar : 0 < ρBar) (hM : ρBar ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ],
        0 < μ.real Set.univ →
        ∀ {ρ : X → ℝ}, AEStronglyMeasurable ρ μ → (∀ᵐ x ∂μ, ρ x ∈ Icc 0 M) →
          (∫ x, ρ x ∂μ) / μ.real Set.univ = ρBar →
          let P : X → ℝ := fun x ↦ eulerianPressure a γ (ρ x)
          let PBar : ℝ := (∫ x, P x ∂μ) / μ.real Set.univ
          ∫ x, (P x - PBar) ^ 2 ∂μ ≤ ∫ x, (P x - eulerianPressure a γ ρBar) ^ 2 ∂μ ∧
          ∫ x, (P x - eulerianPressure a γ ρBar) ^ 2 ∂μ ≤
            C * ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ ∧
          (c * ∫ x, (ρ x - ρBar) ^ 2 ∂μ ≤
              ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ ∧
            ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ ≤
              C * ∫ x, (ρ x - ρBar) ^ 2 ∂μ) ∧
          (c * ∫ x, (P x - PBar) ^ 2 ∂μ ≤
              ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ ∧
            ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ ≤
              C * ∫ x, (P x - PBar) ^ 2 ∂μ) ∧
          (c * ∫ x, (P x - eulerianPressure a γ ρBar) * (ρ x - ρBar) ∂μ ≤
              ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ ∧
            ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ ≤
              C * ∫ x, (P x - eulerianPressure a γ ρBar) * (ρ x - ρBar) ∂μ) ∧
          (c * ∫ x, (ρ x - ρBar) ^ 2 ∂μ ≤ ∫ x, (P x - PBar) ^ 2 ∂μ ∧
            ∫ x, (P x - PBar) ^ 2 ∂μ ≤ C * ∫ x, (ρ x - ρBar) ^ 2 ∂μ) := by
  obtain ⟨cH, CH, hcH, hCH, hsq_bd⟩ := exists_eulerianPotential_sq_bounds ha hγ hρBar hM
  obtain ⟨cK, CK, hcK, hCK, hmul_bd⟩ := exists_eulerianPressure_mul_sub_bounds ha hγ hρBar hM
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  let L : ℝ := a * γ * M ^ (γ - 1)
  let C₂ : ℝ := L ^ 2 / cH
  let α : ℝ := cK * cH
  have hL_pos : 0 < L := mul_pos (mul_pos ha hγ_pos) (Real.rpow_pos_of_pos (hρBar.trans_le hM) _)
  have hC₂_pos : 0 < C₂ := div_pos (sq_pos_of_pos hL_pos) hcH
  have hα_pos : 0 < α := mul_pos hcK hcH
  refine ⟨min cH (min (1 / C₂) (min (1 / CK) (α ^ 2))),
    max C₂ (max CH (max (CH / α ^ 2) (max (1 / cK) (L ^ 2)))),
    lt_min hcH (lt_min (one_div_pos.mpr hC₂_pos) (lt_min (one_div_pos.mpr hCK)
      (sq_pos_of_pos hα_pos))),
    lt_of_lt_of_le hC₂_pos (le_max_left _ _), ?_⟩
  intro X _ μ _ hμ ρ hρ_meas hρ_mem hmean P PBar
  have hρ_mlp := memLp_rho_of_mem_Icc hρ_meas hρ_mem
  have hP_mlp := memLp_eulerianPressure_of_mem_Icc a hγ_pos.le hρ_meas hρ_mem
  have hint_G := integrable_eulerianPotential_of_mem_Icc (a := a) (ρBar := ρBar) hγ_pos.le
    hρ_meas hρ_mem
  have hint_ρ2 := integrable_sub_sq hρ_mlp ρBar
  have hint_P2 := integrable_sub_sq hP_mlp PBar
  have hint_cross := integrable_sub_mul_sub hP_mlp hρ_mlp (eulerianPressure a γ ρBar) ρBar
  have hint_cross' := integrable_sub_mul_sub hP_mlp hρ_mlp PBar ρBar
  have hI1 := integral_sub_mean_sq_le_sub_const_sq hμ hP_mlp (eulerianPressure a γ ρBar)
  have hI_ρ_nn : 0 ≤ ∫ x, (ρ x - ρBar) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_P_nn : 0 ≤ ∫ x, (P x - PBar) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_G_nn : 0 ≤ ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ := integral_nonneg_of_ae
    (hρ_mem.mono fun _ hx ↦ eulerianPotential_nonneg ha.le hγ hρBar.le hx.1)
  have hI_cross_nn : 0 ≤ ∫ x, (P x - eulerianPressure a γ ρBar) * (ρ x - ρBar) ∂μ :=
    integral_nonneg_of_ae (hρ_mem.mono fun x hx ↦ (mul_nonneg hcK.le
      (eulerianPotential_nonneg ha.le hγ hρBar.le hx.1)).trans (hmul_bd (ρ x) hx).1)
  have hG_low := mul_integral_le_integral hint_ρ2 hint_G cH (hρ_mem.mono fun _ hx ↦ (hsq_bd _ hx).1)
  have hG_upp := integral_le_mul_integral hint_G hint_ρ2 CH (hρ_mem.mono fun _ hx ↦ (hsq_bd _ hx).2)
  have hP0_upp := integral_le_mul_integral (integrable_sub_sq hP_mlp (eulerianPressure a γ ρBar))
    hint_ρ2 (L ^ 2) (hρ_mem.mono fun _ hx ↦ by
      simpa only [sq_abs, mul_pow, L] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_eulerianPressure_sub_le_of_mem_Icc ha.le hγ hx ⟨hρBar.le, hM⟩) 2)
  have hP0_G : ∫ x, (P x - eulerianPressure a γ ρBar) ^ 2 ∂μ ≤
      C₂ * ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ := hP0_upp.trans <| by
    simpa [C₂, ← mul_assoc, hcH.ne'] using
      mul_le_mul_of_nonneg_left hG_low (div_nonneg (sq_nonneg L) hcH.le)
  have hK_low := mul_integral_le_integral hint_G hint_cross cK
    (hρ_mem.mono fun _ hx ↦ (hmul_bd _ hx).1)
  have hK_upp := integral_le_mul_integral hint_cross hint_G CK
    (hρ_mem.mono fun _ hx ↦ (hmul_bd _ hx).2)
  have hcross_eq : ∫ x, (P x - eulerianPressure a γ ρBar) * (ρ x - ρBar) ∂μ =
      ∫ x, (P x - PBar) * (ρ x - ρBar) ∂μ := by
    have hmean0 : ∫ x, (ρ x - ρBar) ∂μ = 0 := by
      rw [integral_sub (hρ_mlp.integrable one_le_two) (integrable_const ρBar), integral_const,
        smul_eq_mul, ← hmean, mul_div_cancel₀ _ hμ.ne', sub_self]
    simp_rw [show ∀ x, (P x - eulerianPressure a γ ρBar) * (ρ x - ρBar) = (P x - PBar) *
      (ρ x - ρBar) + (PBar - eulerianPressure a γ ρBar) * (ρ x - ρBar) from fun _ ↦ by ring]
    rw [integral_add hint_cross' (by simpa only [Pi.sub_apply] using
        ((hρ_mlp.integrable one_le_two).sub (integrable_const ρBar)).const_mul _),
      integral_const_mul, hmean0, mul_zero, add_zero]
  have hα2_ρ_P : α ^ 2 * ∫ x, (ρ x - ρBar) ^ 2 ∂μ ≤ ∫ x, (P x - PBar) ^ 2 ∂μ := by
    have h1 : α * ∫ x, (ρ x - ρBar) ^ 2 ∂μ ≤ ∫ x, (P x - PBar) * (ρ x - ρBar) ∂μ := by
      rw [← hcross_eq]
      have h1a : α * ∫ x, (ρ x - ρBar) ^ 2 ∂μ ≤
          cK * ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ := by
        simpa [α, mul_assoc] using mul_le_mul_of_nonneg_left hG_low hcK.le
      exact h1a.trans hK_low
    have h2 := integral_mono (hint_cross'.const_mul (2 * α)) (((hint_ρ2.const_mul (α ^ 2)).add
      hint_P2).congr (ae_of_all μ fun _ ↦ by simp only [Pi.add_apply]; rfl)) fun x ↦
      show 2 * α * ((P x - PBar) * (ρ x - ρBar)) ≤ α ^ 2 * (ρ x - ρBar) ^ 2 + (P x - PBar) ^ 2
        by nlinarith [sq_nonneg (α * (ρ x - ρBar) - (P x - PBar))]
    rw [integral_const_mul, integral_add (f := fun x ↦ α ^ 2 * (ρ x - ρBar) ^ 2)
      (hint_ρ2.const_mul _) hint_P2, integral_const_mul] at h2
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * α by positivity)]
  refine ⟨hI1, hP0_G.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI_G_nn),
    ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hI_ρ_nn).trans hG_low,
      hG_upp.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hI_ρ_nn)⟩,
    ⟨mul_le_of_le_mul hC₂_pos (min_le_of_right_le (min_le_left _ _)) hI_P_nn (hI1.trans hP0_G),
      (hG_upp.trans <| by simpa [← mul_assoc, (sq_pos_of_pos hα_pos).ne'] using
          mul_le_mul_of_nonneg_left hα2_ρ_P (div_nonneg hCH.le (sq_nonneg α))).trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          hI_P_nn)⟩,
    ⟨mul_le_of_le_mul hCK (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
        hI_cross_nn hK_upp,
      le_mul_of_mul_le hcK (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _)))) hI_cross_nn hK_low⟩,
    ⟨(mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
        hI_ρ_nn).trans hα2_ρ_P,
      (hI1.trans hP0_upp).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) hI_ρ_nn)⟩⟩

/-- Exact identity for the mean-pressure shift under conserved mean density
$\bar{\rho} = \mu(\Omega)^{-1} \int_\Omega \rho\,d\mu$:
$\bar{P} - P(\bar{\rho}) = \frac{\gamma - 1}{\mu(\Omega)} \int_\Omega G(\rho)\,d\mu$. -/
theorem mean_eulerianPressure_sub_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ) (a : ℝ) {γ ρBar M : ℝ} (hγ : 1 < γ)
    {ρ : X → ℝ} (hρ_meas : AEStronglyMeasurable ρ μ)
    (hρ_mem : ∀ᵐ x ∂μ, ρ x ∈ Icc 0 M)
    (hmean : (∫ x, ρ x ∂μ) / μ.real Set.univ = ρBar) :
    ((∫ x, eulerianPressure a γ (ρ x) ∂μ) / μ.real Set.univ) - eulerianPressure a γ ρBar =
      ((γ - 1) / μ.real Set.univ) * ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ := by
  have hint_ρ := (memLp_rho_of_mem_Icc hρ_meas hρ_mem).integrable one_le_two
  have hint_P := (memLp_eulerianPressure_of_mem_Icc a (zero_lt_one.trans hγ).le hρ_meas
    hρ_mem).integrable one_le_two
  have hmean_lin : ∫ x, a * γ * ρBar ^ (γ - 1) * (ρ x - ρBar) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hint_ρ (integrable_const ρBar), integral_const,
      smul_eq_mul, ← hmean, mul_div_cancel₀ _ hμ.ne', sub_self, mul_zero]
  have hint_Psub : Integrable (fun x ↦ eulerianPressure a γ (ρ x) - eulerianPressure a γ ρBar) μ :=
    hint_P.sub (integrable_const (eulerianPressure a γ ρBar))
  have hint_lin : Integrable (fun x ↦ a * γ * ρBar ^ (γ - 1) * (ρ x - ρBar)) μ :=
    (hint_ρ.sub (integrable_const ρBar)).const_mul _
  have hint_eq := integral_congr_ae (ae_of_all μ fun x ↦
    eulerianPressure_sub_linear_eq a hγ.ne' ρBar (ρ x))
  rw [integral_sub hint_Psub hint_lin, integral_sub hint_P (integrable_const _),
    integral_const, smul_eq_mul, hmean_lin, sub_zero, integral_const_mul] at hint_eq
  field_simp [hμ.ne']; linarith [hint_eq]

/-- Control of the mean-pressure shift $|\bar{P} - P(\bar{\rho})|$ by the integrated relative
potential energy:
$|\bar{P} - P(\bar{\rho})| \le \frac{\gamma - 1}{\mu(\Omega)} \int_\Omega G(\rho)\,d\mu$. -/
theorem abs_mean_eulerianPressure_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ) {a γ ρBar M : ℝ} (ha : 0 ≤ a)
    (hγ : 1 < γ) (hρBar : 0 ≤ ρBar) {ρ : X → ℝ} (hρ_meas : AEStronglyMeasurable ρ μ)
    (hρ_mem : ∀ᵐ x ∂μ, ρ x ∈ Icc 0 M)
    (hmean : (∫ x, ρ x ∂μ) / μ.real Set.univ = ρBar) :
    |((∫ x, eulerianPressure a γ (ρ x) ∂μ) / μ.real Set.univ) -
        eulerianPressure a γ ρBar| ≤
      ((γ - 1) / μ.real Set.univ) * ∫ x, eulerianPotential a γ ρBar (ρ x) ∂μ := by
  rw [mean_eulerianPressure_sub_eq hμ a hγ hρ_meas hρ_mem hmean,
    abs_of_nonneg (mul_nonneg (div_nonneg (sub_pos.mpr hγ).le hμ.le) (integral_nonneg_of_ae
      (hρ_mem.mono fun _ hx ↦ eulerianPotential_nonneg ha hγ hρBar hx.1)))]

/-- Bounded-amplitude $L^r$ interpolation by $L^2$: if $f(x) \in [0, M]$ $\mu$-a.e.,
$c \in [0, M]$, and $r \ge 2$, then
$\int |f - c|^r\,d\mu \le M^{r - 2} \int (f - c)^2\,d\mu$. -/
theorem integral_abs_sub_rpow_le_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {M r c : ℝ} (hc : c ∈ Icc 0 M) (hr : 2 ≤ r) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hbound : ∀ᵐ x ∂μ, f x ∈ Icc 0 M) :
    ∫ x, |f x - c| ^ r ∂μ ≤ M ^ (r - 2) * ∫ x, (f x - c) ^ 2 ∂μ := by
  have hr_pos : 0 < r := by linarith
  have hf_sub := hf.fun_sub (aestronglyMeasurable_const (b := c))
  have habs_ae : ∀ᵐ x ∂μ, |f x - c| ≤ M := hbound.mono fun _ hx ↦
    abs_sub_le_iff.mpr ⟨by linarith [hx.2, hc.1], by linarith [hx.1, hc.2]⟩
  have hint_r : Integrable (fun x ↦ |f x - c| ^ r) μ := (MemLp.of_bound
    (((Real.continuous_rpow_const hr_pos.le).comp continuous_abs).comp_aestronglyMeasurable hf_sub)
    (M ^ r) (habs_ae.mono fun _ h ↦ by
      dsimp only [Function.comp_def]; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact Real.rpow_le_rpow (abs_nonneg _) h hr_pos.le)).integrable one_le_two
  refine integral_le_mul_integral hint_r ((MemLp.of_bound hf_sub M (habs_ae.mono fun _ h ↦ by
    rwa [Real.norm_eq_abs])).integrable_sq) (M ^ (r - 2)) (habs_ae.mono fun x habs ↦ ?_)
  by_cases h0 : |f x - c| = 0
  · rw [h0, Real.zero_rpow hr_pos.ne']
    exact mul_nonneg (Real.rpow_nonneg (hc.1.trans hc.2) _) (sq_nonneg _)
  · rw [show |f x - c| ^ r = |f x - c| ^ (r - 2) * (f x - c) ^ 2 by
      rw [← sq_abs (f x - c), ← Real.rpow_two,
        ← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)), sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) habs (sub_nonneg.mpr hr))
      (sq_nonneg _)

/-- Bounded-density $L^r$ interpolation for the Eulerian pressure deviation: if
$\rho(x) \in [0, M]$ $\mu$-a.e., $a \ge 0$, $\gamma \ge 0$, and $r \ge 2$, then
$\int |P(\rho) - \bar{P}|^r\,d\mu \le (a M^\gamma)^{r - 2} \int (P(\rho) - \bar{P})^2\,d\mu$. -/
theorem integral_abs_eulerianPressure_sub_mean_rpow_le_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ) {a γ M r : ℝ}
    (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hr : 2 ≤ r) {ρ : X → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μ) (hρ_mem : ∀ᵐ x ∂μ, ρ x ∈ Icc 0 M) :
    let P : X → ℝ := fun x ↦ eulerianPressure a γ (ρ x)
    let PBar : ℝ := (∫ x, P x ∂μ) / μ.real Set.univ
    ∫ x, |P x - PBar| ^ r ∂μ ≤ (a * M ^ γ) ^ (r - 2) * ∫ x, (P x - PBar) ^ 2 ∂μ := by
  intro P PBar
  have hP_mlp := memLp_eulerianPressure_of_mem_Icc a hγ hρ_meas hρ_mem
  have hP_mem : ∀ᵐ x ∂μ, P x ∈ Icc 0 (a * M ^ γ) := hρ_mem.mono fun _ hx ↦
    ⟨eulerianPressure_nonneg ha γ hx.1,
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 hγ) ha⟩
  have hPBar_mem : PBar ∈ Icc 0 (a * M ^ γ) :=
    ⟨div_nonneg (integral_nonneg_of_ae (hP_mem.mono fun _ hx ↦ hx.1)) hμ.le, (div_le_iff₀ hμ).mpr <|
      by have hle := integral_mono_ae (hP_mlp.integrable one_le_two) (integrable_const (a * M ^ γ))
           (hP_mem.mono fun _ hx ↦ hx.2)
         rwa [integral_const, smul_eq_mul, mul_comm] at hle⟩
  exact integral_abs_sub_rpow_le_sq hPBar_mem hr hP_mlp.aestronglyMeasurable hP_mem

end L2EquivalencesAndInterpolation

section WitnessesAndSharpness

/-- Exact quadratic identity $G(\rho) = a(\rho - \bar{\rho})^2$ at $\gamma = 2$. -/
theorem eulerianPotential_quadratic (a ρBar ρ : ℝ) :
    eulerianPotential a 2 ρBar ρ = a * (ρ - ρBar) ^ 2 := by
  rw [eulerianPotential_apply, Real.rpow_two, Real.rpow_two,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring

/-- Vacuum-containing non-vacuity witness on `(Fin 2, Measure.count)`: $\rho = ![0, 2]$ attains
vacuum at $0$, has mean $\bar{\rho} = 1$, values in $[0, 2]$, and yields strictly positive
potential ($2$), variance ($2$), and pressure deviation ($8$) at $a = 1, \gamma = 2$. -/
theorem eulerianPotential_vacuum_witness :
    let ρ : Fin 2 → ℝ := ![0, 2]
    let μ : Measure (Fin 2) := Measure.count
    let P : Fin 2 → ℝ := fun i ↦ eulerianPressure 1 2 (ρ i)
    let PBar : ℝ := (∫ i, P i ∂μ) / μ.real Set.univ
    ρ 0 = 0 ∧ (∫ i, ρ i ∂μ) / μ.real Set.univ = 1 ∧
      (∀ i, ρ i ∈ Icc (0 : ℝ) 2) ∧ ∫ i, eulerianPotential 1 2 1 (ρ i) ∂μ = 2 ∧
      ∫ i, (ρ i - 1) ^ 2 ∂μ = 2 ∧ ∫ i, (P i - PBar) ^ 2 ∂μ = 8 := by
  intro ρ μ P PBar
  have hμ : μ.real Set.univ = 2 := by simp [μ, Measure.real, Measure.count_apply]
  have hPBar : PBar = 2 := by
    rw [show PBar = (∫ i, P i ∂μ) / μ.real Set.univ from rfl, hμ]
    simp [μ, P, ρ, integral_count, Fin.sum_univ_two]; norm_num
  refine ⟨rfl, ?_, fun i ↦ by fin_cases i <;> norm_num [ρ], ?_, ?_, ?_⟩
  · rw [hμ]; simp [μ, ρ, integral_count, Fin.sum_univ_two]
  · simp [μ, ρ, integral_count, Fin.sum_univ_two]; norm_num
  · simp [μ, ρ, integral_count, Fin.sum_univ_two]; norm_num
  · simp [μ, hPBar, P, ρ, integral_count, Fin.sum_univ_two]; norm_num

/-- Sharpness witness for mass conservation: without $\mu(\Omega)^{-1}\int \rho = \bar{\rho}$,
for $a > 0$, $\gamma > 1$, $\bar{\rho} > 0$, constant $\rho \equiv 2\bar{\rho}$ on
`(Fin 2, Measure.count)` lies in $[0, 2\bar{\rho}]$ with $\int G(\rho) > 0$ and
$\int (\rho - \bar{\rho})^2 > 0$, yet $\int (P - \bar{P})^2 = 0$, refuting every
$\int G(\rho) \le C \int (P - \bar{P})^2$. -/
theorem not_eulerianPotential_l2_lower_bound_without_mean {a γ ρBar : ℝ} (ha : 0 < a)
    (hγ : 1 < γ) (hρBar : 0 < ρBar) :
    let μ : Measure (Fin 2) := Measure.count
    let ρ : Fin 2 → ℝ := fun _ ↦ 2 * ρBar
    let P : Fin 2 → ℝ := fun i ↦ eulerianPressure a γ (ρ i)
    let PBar : ℝ := (∫ i, P i ∂μ) / μ.real Set.univ
    (∀ i, ρ i ∈ Icc 0 (2 * ρBar)) ∧ 0 < ∫ i, eulerianPotential a γ ρBar (ρ i) ∂μ ∧
      0 < ∫ i, (ρ i - ρBar) ^ 2 ∂μ ∧ ∫ i, (P i - PBar) ^ 2 ∂μ = 0 ∧
      ∀ C : ℝ, ¬ (∫ i, eulerianPotential a γ ρBar (ρ i) ∂μ ≤
        C * ∫ i, (P i - PBar) ^ 2 ∂μ) := by
  intro μ ρ P PBar
  have hG_int : 0 < ∫ i, eulerianPotential a γ ρBar (ρ i) ∂μ := by
    simp only [μ, ρ, integral_count, Fin.sum_univ_two]
    linarith [eulerianPotential_pos_of_ne ha hγ hρBar.le (show 0 ≤ 2 * ρBar by linarith)
      (by linarith)]
  have hP_int : ∫ i, (P i - PBar) ^ 2 ∂μ = 0 := by
    have hPBar : PBar = eulerianPressure a γ (2 * ρBar) := by
      rw [show PBar = (∫ i, P i ∂μ) / μ.real Set.univ from rfl,
        show μ.real Set.univ = 2 by simp [μ, Measure.real, Measure.count_apply]]
      simp only [μ, P, ρ, integral_count, Fin.sum_univ_two]; ring
    simp [μ, hPBar, P, ρ]
  refine ⟨fun _ ↦ ⟨by linarith, le_rfl⟩, hG_int, ?_, hP_int, fun C hle ↦ ?_⟩
  · simp only [μ, ρ, integral_count, Fin.sum_univ_two]
    linarith [sq_pos_of_pos (show 0 < 2 * ρBar - ρBar by linarith)]
  · rw [hP_int, mul_zero] at hle; exact (hG_int.trans_le hle).false

end WitnessesAndSharpness

end CompressibleNavierStokes
