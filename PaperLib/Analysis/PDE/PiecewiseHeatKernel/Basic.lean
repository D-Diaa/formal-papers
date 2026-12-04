module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fundamental Solution of the One-Dimensional Piecewise-Constant Heat Equation

This module defines the Chen–Zili fundamental solution $G(t, x, y)$ of the one-dimensional
divergence-form parabolic equation
$$\partial_t u = \frac{1}{2\rho(x)} \partial_x\bigl(\rho(x) A(x) \partial_x u\bigr),$$
where the diffusivity $A(x) = a_1 \mathbf{1}_{\{x \le 0\}} + a_2 \mathbf{1}_{\{x > 0\}}$ and
density $\rho(x) = \rho_1 \mathbf{1}_{\{x \le 0\}} + \rho_2 \mathbf{1}_{\{x > 0\}}$ are piecewise
constant with a single interface at the origin, and establishes its basic pointwise, integrability,
Gaussian upper, $L^1$, $L^2$, and spatially weighted $L^2$ estimates.

## Main declarations

* `TauCeti.PDE.piecewiseCoeff`: piecewise-constant two-phase coefficient
  $c_1 \mathbf{1}_{\{x \le 0\}} + c_2 \mathbf{1}_{\{x > 0\}}$.
* `TauCeti.PDE.piecewiseCoord`: travel-time coordinate
  $f(x) = (x / \sqrt{a_1}) \mathbf{1}_{\{x \le 0\}} + (x / \sqrt{a_2}) \mathbf{1}_{\{x > 0\}}$,
  together with bi-Lipschitz estimates and half-line change-of-variables identities
  `TauCeti.PDE.integral_comp_piecewiseCoord` and `TauCeti.PDE.integral_comp_abs_piecewiseCoord`.
* `TauCeti.PDE.piecewiseSkewAlpha`, `TauCeti.PDE.piecewiseSkewBeta`: transmission and skew
  parameters $\alpha$ and $\beta$, with `TauCeti.PDE.abs_piecewiseSkewBeta_lt_one` and
  `TauCeti.PDE.piecewiseSkewBeta_eq_of_alpha`.
* `TauCeti.PDE.piecewiseInterfaceEta`, `TauCeti.PDE.piecewiseInterfaceTau`: interface reflection
  constants $\eta$ and $\tau(x) = \eta^2 \mathbf{1}_{\{x = 0\}} + \mathbf{1}_{\{x \ne 0\}}$.
* `TauCeti.PDE.piecewiseHeatKernel`: the Chen–Zili fundamental solution $G(t, x, y)$, vanishing
  for $t \le 0$, with strict positivity `TauCeti.PDE.piecewiseHeatKernel_pos`, exact bridge
  theorems `TauCeti.PDE.piecewiseHeatKernel_self_eq_lineHeatKernel` and
  `TauCeti.PDE.piecewiseHeatKernel_self_eq_tauCeti_heatKernel` to the homogeneous heat kernel,
  and measurability.
* `TauCeti.PDE.piecewiseHeatKernel_le_exp_piecewiseCoord` and
  `TauCeti.PDE.piecewiseHeatKernel_le_gaussian`: pointwise Gaussian upper bounds in travel-time
  and Euclidean coordinates.
* `TauCeti.PDE.integrable_piecewiseHeatKernel`, `TauCeti.PDE.integral_piecewiseHeatKernel`, and
  `TauCeti.PDE.integral_abs_piecewiseHeatKernel_le`: exact unit total spatial mass
  $\int_{\mathbb{R}} G(t, x, y)\,\mathrm{d}y = 1$ and the uniform $L^1$ bound.
* `TauCeti.PDE.integrable_piecewiseHeatKernel_sq`,
  `TauCeti.PDE.integral_piecewiseHeatKernel_sq_le`, and
  `TauCeti.PDE.integral_piecewiseHeatKernel_sq_le_rpow`: uniform $L^2$ decay bound
  $\int_{\mathbb{R}} G(t, x, y)^2\,\mathrm{d}y \le C (2\sqrt{\pi})^{-1} t^{-1/2}$.
* `TauCeti.PDE.integral_exp_neg_piecewiseCoord_sq_le` and
  `TauCeti.PDE.integral_abs_sub_mul_piecewiseHeatKernel_sq_le`: uniform spatially weighted $L^2$
  kernel integral bound $\int_{\mathbb{R}} |x - z| G(u, x, z)^2\,\mathrm{d}z \le C$.
-/

@[expose] public section

namespace TauCeti.PDE

open MeasureTheory Real Set

/-! ### Piecewise-Constant Coefficients and Travel-Time Coordinate -/

/-- Piecewise-constant two-phase coefficient
$c_1 \mathbf{1}_{\{x \le 0\}} + c_2 \mathbf{1}_{\{x > 0\}}$ on $\mathbb{R}$ with interface at the
origin. -/
noncomputable def piecewiseCoeff (c₁ c₂ x : ℝ) : ℝ :=
  if x ≤ 0 then c₁ else c₂

lemma piecewiseCoeff_def (c₁ c₂ x : ℝ) :
    piecewiseCoeff c₁ c₂ x = if x ≤ 0 then c₁ else c₂ := rfl

@[simp, grind =]
lemma piecewiseCoeff_of_nonpos {c₁ c₂ x : ℝ} (hx : x ≤ 0) :
    piecewiseCoeff c₁ c₂ x = c₁ := ite_eq_left hx

@[simp, grind =]
lemma piecewiseCoeff_of_pos {c₁ c₂ x : ℝ} (hx : 0 < x) :
    piecewiseCoeff c₁ c₂ x = c₂ := ite_eq_right (not_le.mpr hx)

@[simp, grind =]
lemma piecewiseCoeff_self (c x : ℝ) : piecewiseCoeff c c x = c := by
  simp [piecewiseCoeff_def]

lemma piecewiseCoeff_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (x : ℝ) :
    0 < piecewiseCoeff c₁ c₂ x := by
  by_cases hx : x ≤ 0 <;> simp [piecewiseCoeff_def, hx, hc₁, hc₂]

lemma piecewiseCoeff_nonneg {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (x : ℝ) :
    0 ≤ piecewiseCoeff c₁ c₂ x := by
  by_cases hx : x ≤ 0 <;> simp [piecewiseCoeff_def, hx, hc₁, hc₂]

lemma measurable_piecewiseCoeff (c₁ c₂ : ℝ) : Measurable (piecewiseCoeff c₁ c₂) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Travel-time coordinate
$f(x) = (x / \sqrt{a_1})\mathbf{1}_{\{x \le 0\}} + (x / \sqrt{a_2})\mathbf{1}_{\{x > 0\}}$
associated to the piecewise-constant diffusivity $a_1 \mathbf{1}_{\{x \le 0\}} +
a_2 \mathbf{1}_{\{x > 0\}}$. -/
noncomputable def piecewiseCoord (a₁ a₂ x : ℝ) : ℝ :=
  if x ≤ 0 then x / Real.sqrt a₁ else x / Real.sqrt a₂

lemma piecewiseCoord_def (a₁ a₂ x : ℝ) :
    piecewiseCoord a₁ a₂ x = if x ≤ 0 then x / Real.sqrt a₁ else x / Real.sqrt a₂ := rfl

@[simp, grind =]
lemma piecewiseCoord_of_nonpos {a₁ a₂ x : ℝ} (hx : x ≤ 0) :
    piecewiseCoord a₁ a₂ x = x / Real.sqrt a₁ := ite_eq_left hx

@[simp, grind =]
lemma piecewiseCoord_of_pos {a₁ a₂ x : ℝ} (hx : 0 < x) :
    piecewiseCoord a₁ a₂ x = x / Real.sqrt a₂ := ite_eq_right (not_le.mpr hx)

@[grind =]
lemma piecewiseCoord_zero (a₁ a₂ : ℝ) : piecewiseCoord a₁ a₂ 0 = 0 := by
  rw [piecewiseCoord_of_nonpos le_rfl, zero_div]

@[simp, grind =]
lemma piecewiseCoord_self (a x : ℝ) : piecewiseCoord a a x = x / Real.sqrt a := by
  simp [piecewiseCoord_def]

lemma piecewiseCoord_eq_div_sqrt (a₁ a₂ x : ℝ) :
    piecewiseCoord a₁ a₂ x = x / Real.sqrt (piecewiseCoeff a₁ a₂ x) := by
  by_cases hx : x ≤ 0 <;> simp [piecewiseCoord_def, piecewiseCoeff_def, hx]

lemma abs_piecewiseCoord (a₁ a₂ x : ℝ) :
    |piecewiseCoord a₁ a₂ x| = |x| / Real.sqrt (piecewiseCoeff a₁ a₂ x) := by
  rw [piecewiseCoord_eq_div_sqrt, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma measurable_piecewiseCoord (a₁ a₂ : ℝ) : Measurable (piecewiseCoord a₁ a₂) :=
  Measurable.ite measurableSet_Iic (measurable_id.div_const _) (measurable_id.div_const _)

/-- Upper Lipschitz bound for the travel-time coordinate `piecewiseCoord`. -/
theorem abs_piecewiseCoord_sub_le {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x y : ℝ) :
    |piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y| ≤
      max (Real.sqrt a₁)⁻¹ (Real.sqrt a₂)⁻¹ * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa [abs_sub_comm] using this y x (le_of_not_ge hxy)
  have hs₁ : 0 < Real.sqrt a₁ := Real.sqrt_pos.mpr ha₁
  have hs₂ : 0 < Real.sqrt a₂ := Real.sqrt_pos.mpr ha₂
  set M := max (Real.sqrt a₁)⁻¹ (Real.sqrt a₂)⁻¹
  rw [abs_sub_comm x y, abs_sub_comm (piecewiseCoord a₁ a₂ x), abs_of_nonneg (sub_nonneg.mpr hxy)]
  by_cases hy : y ≤ 0
  · rw [piecewiseCoord_of_nonpos hy, piecewiseCoord_of_nonpos (hxy.trans hy), ← sub_div,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hs₁.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hxy)
  · have hy' : 0 < y := not_le.mp hy
    by_cases hx : x ≤ 0
    · rw [piecewiseCoord_of_pos hy', piecewiseCoord_of_nonpos hx]
      have hpos : 0 ≤ y / Real.sqrt a₂ - x / Real.sqrt a₁ :=
        sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg hx hs₁.le).trans (div_pos hy' hs₂).le)
      rw [abs_of_nonneg hpos]
      have h1 : (Real.sqrt a₂)⁻¹ * y ≤ M * y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hy'.le
      have h2 : (Real.sqrt a₁)⁻¹ * (-x) ≤ M * (-x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      linarith [show y / Real.sqrt a₂ - x / Real.sqrt a₁ =
        (Real.sqrt a₂)⁻¹ * y + (Real.sqrt a₁)⁻¹ * (-x) by ring]
    · rw [piecewiseCoord_of_pos hy', piecewiseCoord_of_pos (not_le.mp hx), ← sub_div,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hs₂.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hxy)

/-- Lower Lipschitz (coercivity) bound for the travel-time coordinate `piecewiseCoord`. -/
theorem abs_sub_le_max_sqrt_mul_abs_piecewiseCoord_sub {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x y : ℝ) :
    |x - y| ≤ max (Real.sqrt a₁) (Real.sqrt a₂) *
      |piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa [abs_sub_comm] using this y x (le_of_not_ge hxy)
  have hs₁ : 0 < Real.sqrt a₁ := Real.sqrt_pos.mpr ha₁
  have hs₂ : 0 < Real.sqrt a₂ := Real.sqrt_pos.mpr ha₂
  set S := max (Real.sqrt a₁) (Real.sqrt a₂)
  rw [abs_sub_comm x y, abs_sub_comm (piecewiseCoord a₁ a₂ x), abs_of_nonneg (sub_nonneg.mpr hxy)]
  by_cases hy : y ≤ 0
  · rw [piecewiseCoord_of_nonpos hy, piecewiseCoord_of_nonpos (hxy.trans hy), ← sub_div,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hs₁.le)]
    calc y - x = Real.sqrt a₁ * ((y - x) / Real.sqrt a₁) := by field_simp
      _ ≤ S * ((y - x) / Real.sqrt a₁) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (sub_nonneg.mpr hxy) hs₁.le)
  · have hy' : 0 < y := not_le.mp hy
    by_cases hx : x ≤ 0
    · rw [piecewiseCoord_of_pos hy', piecewiseCoord_of_nonpos hx]
      have hpos : 0 ≤ y / Real.sqrt a₂ - x / Real.sqrt a₁ :=
        sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg hx hs₁.le).trans (div_pos hy' hs₂).le)
      rw [abs_of_nonneg hpos]
      have h1 : Real.sqrt a₂ * (y / Real.sqrt a₂) ≤ S * (y / Real.sqrt a₂) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hy'.le hs₂.le)
      have h2 : Real.sqrt a₁ * (-x / Real.sqrt a₁) ≤ S * (-x / Real.sqrt a₁) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (by linarith) hs₁.le)
      have heq : y - x =
          Real.sqrt a₂ * (y / Real.sqrt a₂) + Real.sqrt a₁ * (-x / Real.sqrt a₁) := by
        field_simp; ring
      linarith [show S * (y / Real.sqrt a₂) + S * (-x / Real.sqrt a₁) =
        S * (y / Real.sqrt a₂ - x / Real.sqrt a₁) by ring]
    · rw [piecewiseCoord_of_pos hy', piecewiseCoord_of_pos (not_le.mp hx), ← sub_div,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hs₂.le)]
      calc y - x = Real.sqrt a₂ * ((y - x) / Real.sqrt a₂) := by field_simp
        _ ≤ S * ((y - x) / Real.sqrt a₂) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (sub_nonneg.mpr hxy) hs₂.le)

/-! ### Skew and Interface Parameters -/

/-- Transmission parameter $\alpha = 1 - \frac{\rho_1 a_1}{\rho_2 a_2}$ at the interface. -/
noncomputable def piecewiseSkewAlpha (a₁ a₂ ρ₁ ρ₂ : ℝ) : ℝ :=
  1 - (ρ₁ * a₁) / (ρ₂ * a₂)

lemma piecewiseSkewAlpha_def (a₁ a₂ ρ₁ ρ₂ : ℝ) :
    piecewiseSkewAlpha a₁ a₂ ρ₁ ρ₂ = 1 - (ρ₁ * a₁) / (ρ₂ * a₂) := rfl

@[simp, grind =]
lemma piecewiseSkewAlpha_self {a ρ : ℝ} (ha : a ≠ 0) (hρ : ρ ≠ 0) :
    piecewiseSkewAlpha a a ρ ρ = 0 := by
  simp [piecewiseSkewAlpha_def, div_self (mul_ne_zero hρ ha)]

/-- Skew reflection parameter
$\beta = \frac{\rho_2 \sqrt{a_2} - \rho_1 \sqrt{a_1}}{\rho_2 \sqrt{a_2} + \rho_1 \sqrt{a_1}}$
associated to the piecewise-constant operator. -/
noncomputable def piecewiseSkewBeta (a₁ a₂ ρ₁ ρ₂ : ℝ) : ℝ :=
  (ρ₂ * Real.sqrt a₂ - ρ₁ * Real.sqrt a₁) / (ρ₂ * Real.sqrt a₂ + ρ₁ * Real.sqrt a₁)

lemma piecewiseSkewBeta_def (a₁ a₂ ρ₁ ρ₂ : ℝ) :
    piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ =
      (ρ₂ * Real.sqrt a₂ - ρ₁ * Real.sqrt a₁) / (ρ₂ * Real.sqrt a₂ + ρ₁ * Real.sqrt a₁) := rfl

@[simp, grind =]
lemma piecewiseSkewBeta_self (a ρ : ℝ) : piecewiseSkewBeta a a ρ ρ = 0 := by
  simp [piecewiseSkewBeta_def]

/-- Equivalence between `piecewiseSkewBeta` and the Chen–Zili formula in terms of
`piecewiseSkewAlpha`. -/
theorem piecewiseSkewBeta_eq_of_alpha {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ =
      (Real.sqrt a₁ + Real.sqrt a₂ * (piecewiseSkewAlpha a₁ a₂ ρ₁ ρ₂ - 1)) /
      (Real.sqrt a₁ - Real.sqrt a₂ * (piecewiseSkewAlpha a₁ a₂ ρ₁ ρ₂ - 1)) := by
  have hd₁ : ρ₂ * Real.sqrt a₂ + ρ₁ * Real.sqrt a₁ ≠ 0 := by positivity
  have hd₂ : Real.sqrt a₁ + Real.sqrt a₂ * (ρ₁ * a₁ / (ρ₂ * a₂)) ≠ 0 := by positivity
  have hmul : ρ₂ * a₂ ≠ 0 := by positivity
  rw [piecewiseSkewBeta_def, piecewiseSkewAlpha_def,
    show 1 - ρ₁ * a₁ / (ρ₂ * a₂) - 1 = -(ρ₁ * a₁ / (ρ₂ * a₂)) by ring,
    mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, div_eq_div_iff hd₁ hd₂]
  field_simp [hmul]
  set s₁ := Real.sqrt a₁
  set s₂ := Real.sqrt a₂
  have h1 : a₁ = s₁ ^ 2 := (Real.sq_sqrt ha₁.le).symm
  have h2 : a₂ = s₂ ^ 2 := (Real.sq_sqrt ha₂.le).symm
  rw [h1, h2]
  ring

/-- Strict contractivity $|\beta| < 1$ of the skew parameter for positive model parameters. -/
theorem abs_piecewiseSkewBeta_lt_one {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂| < 1 := by
  rw [piecewiseSkewBeta_def, abs_div]
  have h₁ : 0 < ρ₁ * Real.sqrt a₁ := by positivity
  have h₂ : 0 < ρ₂ * Real.sqrt a₂ := by positivity
  rw [abs_of_pos (add_pos h₂ h₁), div_lt_one (add_pos h₂ h₁), abs_lt]
  constructor <;> linarith

/-- Interface reflection factor
$\eta = \frac{1}{2}\bigl((1 - \beta)^2 + \sqrt{a_1 / a_2}(1 + \beta)^2\bigr)$. -/
noncomputable def piecewiseInterfaceEta (a₁ a₂ ρ₁ ρ₂ : ℝ) : ℝ :=
  ((1 - piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 +
    Real.sqrt (a₁ / a₂) * (1 + piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2) / 2

lemma piecewiseInterfaceEta_def (a₁ a₂ ρ₁ ρ₂ : ℝ) :
    piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂ =
      ((1 - piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 +
        Real.sqrt (a₁ / a₂) * (1 + piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2) / 2 := rfl

@[simp, grind =]
lemma piecewiseInterfaceEta_self {a : ℝ} (ha : 0 < a) (ρ : ℝ) :
    piecewiseInterfaceEta a a ρ ρ = 1 := by
  simp [piecewiseInterfaceEta_def, div_self ha.ne']

/-- Positivity of the interface reflection factor `piecewiseInterfaceEta`. -/
theorem piecewiseInterfaceEta_pos {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    0 < piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂ := by
  rw [piecewiseInterfaceEta_def]
  have ⟨hgt, hlt⟩ := abs_lt.mp (abs_piecewiseSkewBeta_lt_one ha₁ ha₂ hρ₁ hρ₂)
  have h1 : 0 < (1 - piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 := by nlinarith
  have h2 : 0 < Real.sqrt (a₁ / a₂) * (1 + piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 := by
    have : 0 < (1 + piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 := by nlinarith
    positivity
  linarith

/-- Interface variance multiplier
$\tau(x) = \eta^2 \mathbf{1}_{\{x = 0\}} + \mathbf{1}_{\{x \ne 0\}}$ appearing in the temporal
increment asymptotics at and away from the interface. -/
noncomputable def piecewiseInterfaceTau (a₁ a₂ ρ₁ ρ₂ x : ℝ) : ℝ :=
  if x = 0 then (piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂) ^ 2 else 1

lemma piecewiseInterfaceTau_def (a₁ a₂ ρ₁ ρ₂ x : ℝ) :
    piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x =
      if x = 0 then (piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂) ^ 2 else 1 := rfl

@[simp, grind =]
lemma piecewiseInterfaceTau_zero (a₁ a₂ ρ₁ ρ₂ : ℝ) :
    piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ 0 = (piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂) ^ 2 :=
  ite_eq_left rfl

@[simp, grind =]
lemma piecewiseInterfaceTau_of_ne_zero {a₁ a₂ ρ₁ ρ₂ x : ℝ} (hx : x ≠ 0) :
    piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x = 1 := ite_eq_right hx

@[simp, grind =]
lemma piecewiseInterfaceTau_self {a : ℝ} (ha : 0 < a) (ρ x : ℝ) :
    piecewiseInterfaceTau a a ρ ρ x = 1 := by
  by_cases hx : x = 0 <;> simp [piecewiseInterfaceTau_def, hx, piecewiseInterfaceEta_self ha]

/-- Positivity of `piecewiseInterfaceTau` at every spatial point. -/
theorem piecewiseInterfaceTau_pos {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (x : ℝ) :
    0 < piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x := by
  by_cases hx : x = 0
  · subst hx
    rw [piecewiseInterfaceTau_zero]
    exact sq_pos_of_pos (piecewiseInterfaceEta_pos ha₁ ha₂ hρ₁ hρ₂)
  · rw [piecewiseInterfaceTau_of_ne_zero hx]
    exact zero_lt_one

/-- Nontriviality witness: distinct positive diffusivities produce a non-zero skew parameter. -/
theorem piecewiseSkewBeta_one_four_one_one :
    piecewiseSkewBeta 1 4 1 1 = 1 / 3 := by
  rw [piecewiseSkewBeta_def, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ### The Chen–Zili Piecewise-Constant Heat Kernel -/

/-- The Chen–Zili fundamental solution $G(t, x, y)$ of the one-dimensional divergence-form heat
equation with piecewise-constant diffusivity $a_1 \mathbf{1}_{\{\cdot \le 0\}} +
a_2 \mathbf{1}_{\{\cdot > 0\}}$ and density $\rho_1 \mathbf{1}_{\{\cdot \le 0\}} +
\rho_2 \mathbf{1}_{\{\cdot > 0\}}$, extended by $0$ for $t \le 0$. -/
noncomputable def piecewiseHeatKernel (a₁ a₂ ρ₁ ρ₂ t x y : ℝ) : ℝ :=
  if 0 < t then
    (Real.sqrt (2 * Real.pi * t))⁻¹ *
      (Real.sqrt (piecewiseCoeff a₁ a₂ y))⁻¹ *
      (Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * t)) +
        piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y *
          Real.exp (-((|piecewiseCoord a₁ a₂ x| + |piecewiseCoord a₁ a₂ y|) ^ 2) / (2 * t)))
  else 0

lemma piecewiseHeatKernel_def (a₁ a₂ ρ₁ ρ₂ t x y : ℝ) :
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y =
      if 0 < t then
        (Real.sqrt (2 * Real.pi * t))⁻¹ *
          (Real.sqrt (piecewiseCoeff a₁ a₂ y))⁻¹ *
          (Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * t)) +
            piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y *
              Real.exp (-((|piecewiseCoord a₁ a₂ x| + |piecewiseCoord a₁ a₂ y|) ^ 2) / (2 * t)))
      else 0 := rfl

@[simp, grind =]
lemma piecewiseHeatKernel_of_nonpos {a₁ a₂ ρ₁ ρ₂ t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y = 0 := ite_eq_right (not_lt.mpr ht)

lemma piecewiseHeatKernel_of_pos {a₁ a₂ ρ₁ ρ₂ t : ℝ} (ht : 0 < t) (x y : ℝ) :
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y =
      (Real.sqrt (2 * Real.pi * t))⁻¹ *
        (Real.sqrt (piecewiseCoeff a₁ a₂ y))⁻¹ *
        (Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * t)) +
          piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y *
            Real.exp (-((|piecewiseCoord a₁ a₂ x| + |piecewiseCoord a₁ a₂ y|) ^ 2) / (2 * t))) :=
  ite_eq_left ht

lemma piecewiseHeatKernel_of_pos_of_neg {a₁ a₂ ρ₁ ρ₂ t x y : ℝ} (ht : 0 < t) (hy : y < 0) :
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt a₁)⁻¹ *
        (Real.exp (-((piecewiseCoord a₁ a₂ x - y / Real.sqrt a₁) ^ 2) / (2 * t)) -
          piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ *
            Real.exp (-((|piecewiseCoord a₁ a₂ x| + |y / Real.sqrt a₁|) ^ 2) / (2 * t))) := by
  rw [piecewiseHeatKernel_of_pos ht, piecewiseCoeff_of_nonpos hy.le,
    piecewiseCoord_of_nonpos hy.le, Real.sign_of_neg hy]
  ring

lemma piecewiseHeatKernel_of_pos_of_pos {a₁ a₂ ρ₁ ρ₂ t x y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt a₂)⁻¹ *
        (Real.exp (-((piecewiseCoord a₁ a₂ x - y / Real.sqrt a₂) ^ 2) / (2 * t)) +
          piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ *
            Real.exp (-((|piecewiseCoord a₁ a₂ x| + |y / Real.sqrt a₂|) ^ 2) / (2 * t))) := by
  rw [piecewiseHeatKernel_of_pos ht, piecewiseCoeff_of_pos hy,
    piecewiseCoord_of_pos hy, Real.sign_of_pos hy]
  ring

/-- Bridge to `ProbabilityTheory.lineHeatKernel` in the homogeneous case $a_1 = a_2 = a$,
$\rho_1 = \rho_2 = \rho$. -/
theorem piecewiseHeatKernel_self_eq_lineHeatKernel {a ρ t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x y : ℝ) :
    piecewiseHeatKernel a a ρ ρ t x y = ProbabilityTheory.lineHeatKernel a t (x - y) := by
  rw [piecewiseHeatKernel_of_pos ht, piecewiseCoeff_self, piecewiseCoord_self,
    piecewiseCoord_self, piecewiseSkewBeta_self, zero_mul, zero_mul, add_zero,
    ProbabilityTheory.lineHeatKernel_of_pos ha ht]
  have h1 : (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt a)⁻¹ =
      (2 * Real.pi * a * t) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← mul_inv,
      ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  have h2 : -((x / Real.sqrt a - y / Real.sqrt a) ^ 2) / (2 * t) =
      -((x - y) ^ 2) / (2 * a * t) := by
    rw [← sub_div, div_pow, Real.sq_sqrt ha.le]; field_simp
  rw [h1, h2]

/-- Bridge to `TauCeti.heatKernel` in the homogeneous case $a_1 = a_2 = a$,
$\rho_1 = \rho_2 = \rho$: $G(t, x, y) = K_{a t / 2}(x - y)$. -/
theorem piecewiseHeatKernel_self_eq_tauCeti_heatKernel {a ρ t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x y : ℝ) :
    piecewiseHeatKernel a a ρ ρ t x y = TauCeti.heatKernel (a * t / 2) (x - y) := by
  rw [piecewiseHeatKernel_self_eq_lineHeatKernel ha ht,
    ProbabilityTheory.lineHeatKernel_eq_tauCeti_heatKernel ha ht]

private lemma sq_sub_le_sq_abs_add_abs (u v : ℝ) : (u - v) ^ 2 ≤ (|u| + |v|) ^ 2 := by
  have h : |u - v| ≤ |u| + |v| := abs_sub u v
  nlinarith [sq_abs (u - v), abs_nonneg (u - v), abs_nonneg u, abs_nonneg v]

private lemma abs_sign_le_one (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases Real.sign_apply_eq y with h | h | h <;> simp [h]

/-- Strict positivity $G(t, x, y) > 0$ for all positive parameters and all $t > 0$,
$x, y \in \mathbb{R}$. -/
theorem piecewiseHeatKernel_pos {a₁ a₂ ρ₁ ρ₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ht : 0 < t) (x y : ℝ) :
    0 < piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y := by
  rw [piecewiseHeatKernel_of_pos ht]
  set E₁ := Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * t))
  set E₂ := Real.exp (-((|piecewiseCoord a₁ a₂ x| + |piecewiseCoord a₁ a₂ y|) ^ 2) / (2 * t))
  have hE₁ : 0 < E₁ := Real.exp_pos _
  have hEle : E₂ ≤ E₁ := Real.exp_le_exp.mpr <|
    div_le_div_of_nonneg_right (neg_le_neg (sq_sub_le_sq_abs_add_abs _ _)) (by positivity)
  have hβ : |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂| < 1 := abs_piecewiseSkewBeta_lt_one ha₁ ha₂ hρ₁ hρ₂
  have habs : |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y * E₂| < E₁ := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂| * |Real.sign y| * E₂
        ≤ |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂| * 1 * E₁ := by gcongr; exact abs_sign_le_one y
      _ < 1 * E₁ := by rw [mul_one]; exact mul_lt_mul_of_pos_right hβ hE₁
      _ = E₁ := one_mul _
  have hsum : 0 < E₁ + piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y * E₂ := by
    linarith [(abs_lt.mp habs).1]
  have hcoeff : 0 < piecewiseCoeff a₁ a₂ y := piecewiseCoeff_pos ha₁ ha₂ y
  positivity

/-- Nonnegativity $G(t, x, y) \ge 0$ for all positive parameters and all
$t, x, y \in \mathbb{R}$. -/
theorem piecewiseHeatKernel_nonneg {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (t x y : ℝ) :
    0 ≤ piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y := by
  by_cases ht : 0 < t
  · exact (piecewiseHeatKernel_pos ha₁ ha₂ hρ₁ hρ₂ ht x y).le
  · rw [piecewiseHeatKernel_of_nonpos (not_lt.mp ht)]

private lemma measurable_real_sign : Measurable Real.sign := by
  change Measurable fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- Joint measurability of $(t, y) \mapsto G(t, x, y)$ for fixed $x \in \mathbb{R}$. -/
theorem measurable_piecewiseHeatKernel_prod (a₁ a₂ ρ₁ ρ₂ x : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ p.1 x p.2 := by
  simp_rw [piecewiseHeatKernel_def]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  have h1 : Measurable fun p : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi * p.1))⁻¹ :=
    ((measurable_const.mul measurable_fst).sqrt).inv
  have h2 : Measurable fun p : ℝ × ℝ ↦ (Real.sqrt (piecewiseCoeff a₁ a₂ p.2))⁻¹ :=
    (((measurable_piecewiseCoeff a₁ a₂).comp measurable_snd).sqrt).inv
  have hf : Measurable fun p : ℝ × ℝ ↦ piecewiseCoord a₁ a₂ p.2 :=
    (measurable_piecewiseCoord a₁ a₂).comp measurable_snd
  have h3 : Measurable fun p : ℝ × ℝ ↦
      Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ p.2) ^ 2) / (2 * p.1)) :=
    ((((measurable_const.sub hf).pow_const 2).neg).div (measurable_const.mul measurable_fst)).exp
  have h4 : Measurable fun p : ℝ × ℝ ↦
      piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign p.2 *
        Real.exp (-((|piecewiseCoord a₁ a₂ x| + |piecewiseCoord a₁ a₂ p.2|) ^ 2) / (2 * p.1)) :=
    (measurable_const.mul (measurable_real_sign.comp measurable_snd)).mul
      ((((measurable_const.add (continuous_abs.measurable.comp hf)).pow_const 2).neg).div
        (measurable_const.mul measurable_fst)).exp
  exact (h1.mul h2).mul (h3.add h4)

/-- Measurability of $y \mapsto G(t, x, y)$ for fixed $t, x \in \mathbb{R}$. -/
theorem measurable_piecewiseHeatKernel_right (a₁ a₂ ρ₁ ρ₂ t x : ℝ) :
    Measurable fun y : ℝ ↦ piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y :=
  (measurable_piecewiseHeatKernel_prod a₁ a₂ ρ₁ ρ₂ x).comp (measurable_const.prodMk measurable_id)

/-! ### Change-of-Variables Identities for `piecewiseCoord` -/

private lemma integral_Ioi_comp_div_pos (h : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), h (y / c)) = c * ∫ u in Ioi (0 : ℝ), h u := by
  have hsub := integral_comp_mul_left_Ioi h (0 : ℝ) (inv_pos.mpr hc)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
  have heq : (fun y : ℝ ↦ h (y / c)) = fun y ↦ h (c⁻¹ * y) :=
    funext fun y ↦ by rw [div_eq_inv_mul]
  rw [heq, hsub]

private lemma integral_Iic_comp_div_pos (h : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ y in Iic (0 : ℝ), h (y / c)) = c * ∫ u in Iic (0 : ℝ), h u := by
  have h1 : (∫ y in Iic (0 : ℝ), h (y / c)) = ∫ y in Ioi (0 : ℝ), h (-y / c) := by
    simpa [neg_div] using (integral_comp_neg_Ioi (0 : ℝ) (fun y ↦ h (y / c))).symm
  have h2 : (∫ u in Iic (0 : ℝ), h u) = ∫ u in Ioi (0 : ℝ), h (-u) := by
    have hneg := (integral_comp_neg_Ioi (0 : ℝ) h).symm
    rwa [neg_zero] at hneg
  rw [h1, h2]
  simpa [neg_div] using integral_Ioi_comp_div_pos (fun u ↦ h (-u)) hc

private lemma integral_eq_Iic_add_Ioi {f : ℝ → ℝ}
    (h1 : IntegrableOn f (Iic 0)) (h2 : IntegrableOn f (Ioi 0)) :
    (∫ y : ℝ, f y) = (∫ y in Iic (0 : ℝ), f y) + ∫ y in Ioi (0 : ℝ), f y := by
  rw [← setIntegral_univ, ← Iic_union_Ioi,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]

/-- Integrability of `h ∘ piecewiseCoord a₁ a₂` whenever `h` is integrable on `ℝ`. -/
theorem integrable_comp_piecewiseCoord {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h : ℝ → ℝ} (hh : Integrable h) :
    Integrable fun y : ℝ ↦ h (piecewiseCoord a₁ a₂ y) := by
  have hdiv : ∀ {c : ℝ}, 0 < c → Integrable fun y : ℝ ↦ h (y / c) := fun hc ↦
    (hh.comp_mul_left' (inv_ne_zero hc.ne')).congr
      (.of_forall fun y ↦ by dsimp only; rw [div_eq_inv_mul])
  have h1 : IntegrableOn (fun y ↦ h (piecewiseCoord a₁ a₂ y)) (Iic 0) :=
    (hdiv (Real.sqrt_pos.mpr ha₁)).integrableOn.congr_fun
      (fun y hy ↦ by rw [piecewiseCoord_of_nonpos hy]) measurableSet_Iic
  have h2 : IntegrableOn (fun y ↦ h (piecewiseCoord a₁ a₂ y)) (Ioi 0) :=
    (hdiv (Real.sqrt_pos.mpr ha₂)).integrableOn.congr_fun
      (fun y hy ↦ by rw [piecewiseCoord_of_pos hy]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact h1.union h2

/-- Half-line change of variables for `piecewiseCoord`:
$\int_{\mathbb{R}} h(f(y))\,\mathrm{d}y =
\sqrt{a_1}\int_{-\infty}^0 h + \sqrt{a_2}\int_0^\infty h$. -/
theorem integral_comp_piecewiseCoord {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h : ℝ → ℝ} (hh : Integrable h) :
    (∫ y : ℝ, h (piecewiseCoord a₁ a₂ y)) =
      Real.sqrt a₁ * (∫ u in Iic (0 : ℝ), h u) + Real.sqrt a₂ * ∫ u in Ioi (0 : ℝ), h u := by
  have hint := integrable_comp_piecewiseCoord ha₁ ha₂ hh
  rw [integral_eq_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    setIntegral_congr_fun measurableSet_Iic (fun y hy ↦ by rw [piecewiseCoord_of_nonpos hy]),
    setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ by rw [piecewiseCoord_of_pos hy]),
    integral_Iic_comp_div_pos h (Real.sqrt_pos.mpr ha₁),
    integral_Ioi_comp_div_pos h (Real.sqrt_pos.mpr ha₂)]

/-- Upper bound for the integral of a nonnegative function composed with `piecewiseCoord`. -/
theorem integral_comp_piecewiseCoord_le {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h : ℝ → ℝ} (hh : Integrable h) (hnonneg : ∀ u, 0 ≤ h u) :
    (∫ y : ℝ, h (piecewiseCoord a₁ a₂ y)) ≤
      max (Real.sqrt a₁) (Real.sqrt a₂) * ∫ u : ℝ, h u := by
  rw [integral_comp_piecewiseCoord ha₁ ha₂ hh,
    integral_eq_Iic_add_Ioi hh.integrableOn hh.integrableOn, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (setIntegral_nonneg measurableSet_Iic fun u _ ↦ hnonneg u))
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ hnonneg u))

/-- Integrability of `fun y ↦ h |piecewiseCoord a₁ a₂ y|` whenever `h` is integrable on `ℝ`. -/
theorem integrable_comp_abs_piecewiseCoord {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h : ℝ → ℝ} (hh : Integrable h) :
    Integrable fun y : ℝ ↦ h |piecewiseCoord a₁ a₂ y| := by
  have habs : Integrable fun u : ℝ ↦ h |u| := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact (hh.comp_neg.integrableOn.congr_fun
        (fun u hu ↦ by rw [abs_of_nonpos hu]) measurableSet_Iic).union
      (hh.integrableOn.congr_fun (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi)
  exact integrable_comp_piecewiseCoord ha₁ ha₂ habs

/-- Half-line change of variables for `|piecewiseCoord|`:
$\int_{\mathbb{R}} h(|f(y)|)\,\mathrm{d}y = (\sqrt{a_1} + \sqrt{a_2}) \int_0^\infty h$. -/
theorem integral_comp_abs_piecewiseCoord {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h : ℝ → ℝ} (hh : Integrable h) :
    (∫ y : ℝ, h |piecewiseCoord a₁ a₂ y|) =
      (Real.sqrt a₁ + Real.sqrt a₂) * ∫ u in Ioi (0 : ℝ), h u := by
  have habs : Integrable fun u : ℝ ↦ h |u| := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact (hh.comp_neg.integrableOn.congr_fun
        (fun u hu ↦ by rw [abs_of_nonpos hu]) measurableSet_Iic).union
      (hh.integrableOn.congr_fun (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi)
  rw [integral_comp_piecewiseCoord ha₁ ha₂ habs]
  have hL : (∫ u in Iic (0 : ℝ), h |u|) = ∫ u in Ioi (0 : ℝ), h u := by
    rw [setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by rw [abs_of_nonpos hu]]
    have hneg := (integral_comp_neg_Ioi (0 : ℝ) (fun u ↦ h (-u))).symm
    simp only [neg_zero, neg_neg] at hneg
    exact hneg
  have hR : (∫ u in Ioi (0 : ℝ), h |u|) = ∫ u in Ioi (0 : ℝ), h u :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos hu]
  rw [hL, hR, add_mul]

/-- Exact integral of an even integrable function composed with `|piecewiseCoord|`. -/
theorem integral_comp_abs_piecewiseCoord_of_even {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h : ℝ → ℝ} (hh : Integrable h) (heven : ∀ u, h (-u) = h u) :
    (∫ y : ℝ, h |piecewiseCoord a₁ a₂ y|) =
      ((Real.sqrt a₁ + Real.sqrt a₂) / 2) * ∫ u : ℝ, h u := by
  rw [integral_comp_abs_piecewiseCoord ha₁ ha₂ hh]
  have hsym : (∫ u in Iic (0 : ℝ), h u) = ∫ u in Ioi (0 : ℝ), h u := by
    simpa [heven] using (integral_comp_neg_Ioi (0 : ℝ) h).symm
  have htot : (∫ u : ℝ, h u) = 2 * ∫ u in Ioi (0 : ℝ), h u := by
    rw [integral_eq_Iic_add_Ioi hh.integrableOn hh.integrableOn, hsym, two_mul]
  rw [htot]; ring

/-! ### Pointwise Gaussian, $L^1$, $L^2$, and Weighted $L^2$ Kernel Estimates -/

/-- Pointwise Gaussian upper bound for `piecewiseHeatKernel` in travel-time coordinates. -/
theorem piecewiseHeatKernel_le_exp_piecewiseCoord {a₁ a₂ ρ₁ ρ₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ht : 0 < t) (x y : ℝ) :
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y ≤
      ((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) * (Real.sqrt t)⁻¹ *
        Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * t)) := by
  rw [piecewiseHeatKernel_of_pos ht]
  set E₁ := Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * t))
  set E₂ := Real.exp (-((|piecewiseCoord a₁ a₂ x| + |piecewiseCoord a₁ a₂ y|) ^ 2) / (2 * t))
  have hEle : E₂ ≤ E₁ := Real.exp_le_exp.mpr <|
    div_le_div_of_nonneg_right (neg_le_neg (sq_sub_le_sq_abs_add_abs _ _)) (by positivity)
  have hsum : E₁ + piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y * E₂ ≤
      (1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) * E₁ := by
    have h1 : piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y * E₂ ≤
        |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂| * E₁ := by
      calc _ ≤ |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y * E₂| := le_abs_self _
        _ = |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂| * |Real.sign y| * E₂ := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂| * 1 * E₁ := by gcongr; exact abs_sign_le_one y
        _ = |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂| * E₁ := by ring
    linarith
  have hinv : (Real.sqrt (piecewiseCoeff a₁ a₂ y))⁻¹ ≤ (Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹ := by
    by_cases hy : y ≤ 0
    · rw [piecewiseCoeff_of_nonpos hy]; linarith [inv_nonneg.mpr (Real.sqrt_nonneg a₂)]
    · rw [piecewiseCoeff_of_pos (not_le.mp hy)]; linarith [inv_nonneg.mpr (Real.sqrt_nonneg a₁)]
  have hbr_nn : 0 ≤ E₁ + piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ * Real.sign y * E₂ := by
    have hpos := piecewiseHeatKernel_pos ha₁ ha₂ hρ₁ hρ₂ ht x y
    rw [piecewiseHeatKernel_of_pos ht] at hpos
    have hcoeff : 0 < piecewiseCoeff a₁ a₂ y := piecewiseCoeff_pos ha₁ ha₂ y
    exact ((mul_pos_iff_of_pos_left (by positivity)).mp hpos).le
  have hcoeff_nn : 0 ≤ (Real.sqrt (piecewiseCoeff a₁ a₂ y))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc _ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) *
        ((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) * E₁) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (by positivity), mul_inv]; ring

/-- Uniform Gaussian upper bound for `piecewiseHeatKernel` in Euclidean coordinates $(t, x, y)$. -/
theorem piecewiseHeatKernel_le_gaussian {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t > 0, ∀ x y : ℝ,
      0 ≤ piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y ∧
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y ≤
          C₁ * t ^ (-(1 / 2 : ℝ)) * Real.exp (-C₂ * (x - y) ^ 2 / t) := by
  refine ⟨((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
      ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹), by positivity,
    (2 * max a₁ a₂)⁻¹, by positivity, fun t ht x y ↦
      ⟨piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ t x y, ?_⟩⟩
  have h1 := piecewiseHeatKernel_le_exp_piecewiseCoord ha₁ ha₂ hρ₁ hρ₂ ht x y
  have hpow : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  have hmax : (max (Real.sqrt a₁) (Real.sqrt a₂)) ^ 2 = max a₁ a₂ := by
    rcases le_total a₁ a₂ with h | h
    · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt h), Real.sq_sqrt ha₂.le]
    · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt h), Real.sq_sqrt ha₁.le]
  have hsq : (x - y) ^ 2 / max a₁ a₂ ≤ (piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2 := by
    refine (div_le_iff₀ (by positivity : 0 < max a₁ a₂)).mpr ?_
    calc (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
      _ ≤ (max (Real.sqrt a₁) (Real.sqrt a₂) *
            |piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y|) ^ 2 := by
          gcongr; exact abs_sub_le_max_sqrt_mul_abs_piecewiseCoord_sub ha₁ ha₂ x y
      _ = (piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2 * max a₁ a₂ := by
          rw [mul_pow, hmax, sq_abs]; ring
  have hexp : Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * t)) ≤
      Real.exp (-((2 * max a₁ a₂)⁻¹) * (x - y) ^ 2 / t) := by
    apply Real.exp_le_exp.mpr
    rw [show -((2 * max a₁ a₂)⁻¹) * (x - y) ^ 2 / t =
      -((x - y) ^ 2 / max a₁ a₂) / (2 * t) by field_simp]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  rw [hpow] at h1
  exact h1.trans (by gcongr)

private lemma integrable_exp_neg_sub_sq_div {t : ℝ} (ht : 0 < t) (c : ℝ) :
    Integrable fun u : ℝ ↦ Real.exp (-((c - u) ^ 2) / (2 * t)) :=
  ((integrable_exp_neg_mul_sq (b := (2 * t)⁻¹) (by positivity)).comp_sub_right c).congr
    (.of_forall fun u ↦ by dsimp only; congr 1; ring)

private lemma integral_exp_neg_sub_sq_div {t : ℝ} (ht : 0 < t) (c : ℝ) :
    (∫ u : ℝ, Real.exp (-((c - u) ^ 2) / (2 * t))) = Real.sqrt (2 * Real.pi * t) := by
  rw [show (fun u : ℝ ↦ Real.exp (-((c - u) ^ 2) / (2 * t))) =
      fun u ↦ Real.exp (-(2 * t)⁻¹ * (u - c) ^ 2) from funext fun u ↦ by congr 1; ring,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(2 * t)⁻¹ * u ^ 2)) c, integral_gaussian]
  congr 1; field_simp

/-- Spatial integrability of `piecewiseHeatKernel` at every positive time. -/
theorem integrable_piecewiseHeatKernel {a₁ a₂ ρ₁ ρ₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ht : 0 < t) (x : ℝ) :
    Integrable fun y : ℝ ↦ piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y := by
  have hdom := (integrable_comp_piecewiseCoord ha₁ ha₂
    (integrable_exp_neg_sub_sq_div ht (piecewiseCoord a₁ a₂ x))).const_mul
      (((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) * (Real.sqrt t)⁻¹)
  refine hdom.mono' (measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ t x).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ t x y)]
  exact piecewiseHeatKernel_le_exp_piecewiseCoord ha₁ ha₂ hρ₁ hρ₂ ht x y

/-- Exact unit total spatial mass: $\int_{\mathbb{R}} G(t, x, y)\,\mathrm{d}y = 1$ for all
$t > 0$ and $x \in \mathbb{R}$. -/
theorem integral_piecewiseHeatKernel {a₁ a₂ ρ₁ ρ₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) = 1 := by
  set c := piecewiseCoord a₁ a₂ x
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂
  set N := (Real.sqrt (2 * Real.pi * t))⁻¹
  set φ₁ : ℝ → ℝ := fun u ↦ Real.exp (-((c - u) ^ 2) / (2 * t))
  set φ₂ : ℝ → ℝ := fun u ↦ Real.exp (-((|c| + |u|) ^ 2) / (2 * t))
  have hφ₁ : Integrable φ₁ := integrable_exp_neg_sub_sq_div ht c
  have hφ₂ : Integrable φ₂ := hφ₁.mono' (by fun_prop) (.of_forall fun u ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr <|
      div_le_div_of_nonneg_right (neg_le_neg (sq_sub_le_sq_abs_add_abs c u)) (by positivity))
  have hint := integrable_piecewiseHeatKernel ha₁ ha₂ hρ₁ hρ₂ ht x
  rw [integral_eq_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have hL : (∫ y in Iic (0 : ℝ), piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) =
      N * ((∫ u in Iic (0 : ℝ), φ₁ u) - β * ∫ u in Iic (0 : ℝ), φ₂ u) := by
    rw [integral_Iic_eq_integral_Iio,
      setIntegral_congr_fun measurableSet_Iio fun y hy ↦ piecewiseHeatKernel_of_pos_of_neg ht hy,
      ← integral_Iic_eq_integral_Iio,
      integral_const_mul (N * (Real.sqrt a₁)⁻¹)
        (fun y ↦ φ₁ (y / Real.sqrt a₁) - β * φ₂ (y / Real.sqrt a₁)),
      integral_Iic_comp_div_pos (fun u ↦ φ₁ u - β * φ₂ u) (Real.sqrt_pos.mpr ha₁),
      integral_sub hφ₁.integrableOn (hφ₂.const_mul β).integrableOn, integral_const_mul]
    have hs₁ : Real.sqrt a₁ ≠ 0 := (Real.sqrt_pos.mpr ha₁).ne'
    field_simp [hs₁]
  have hR : (∫ y in Ioi (0 : ℝ), piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) =
      N * ((∫ u in Ioi (0 : ℝ), φ₁ u) + β * ∫ u in Ioi (0 : ℝ), φ₂ u) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ piecewiseHeatKernel_of_pos_of_pos ht hy,
      integral_const_mul (N * (Real.sqrt a₂)⁻¹)
        (fun y ↦ φ₁ (y / Real.sqrt a₂) + β * φ₂ (y / Real.sqrt a₂)),
      integral_Ioi_comp_div_pos (fun u ↦ φ₁ u + β * φ₂ u) (Real.sqrt_pos.mpr ha₂),
      integral_add hφ₁.integrableOn (hφ₂.const_mul β).integrableOn, integral_const_mul]
    have hs₂ : Real.sqrt a₂ ≠ 0 := (Real.sqrt_pos.mpr ha₂).ne'
    field_simp [hs₂]
  have heven : (∫ u in Iic (0 : ℝ), φ₂ u) = ∫ u in Ioi (0 : ℝ), φ₂ u := by
    have hφ₂_neg : ∀ u, φ₂ (-u) = φ₂ u := fun u ↦ by simp [φ₂]
    simpa [hφ₂_neg] using (integral_comp_neg_Ioi (0 : ℝ) φ₂).symm
  rw [hL, hR, heven,
    show N * ((∫ u in Iic (0 : ℝ), φ₁ u) - β * ∫ u in Ioi (0 : ℝ), φ₂ u) +
      N * ((∫ u in Ioi (0 : ℝ), φ₁ u) + β * ∫ u in Ioi (0 : ℝ), φ₂ u) =
      N * ((∫ u in Iic (0 : ℝ), φ₁ u) + ∫ u in Ioi (0 : ℝ), φ₁ u) by ring,
    ← integral_eq_Iic_add_Ioi hφ₁.integrableOn hφ₁.integrableOn,
    integral_exp_neg_sub_sq_div ht c]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Uniform $L^1$ bound for `piecewiseHeatKernel` with the explicit Chen–Zili–Mishura constant. -/
theorem integral_abs_piecewiseHeatKernel_le {a₁ a₂ ρ₁ ρ₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ht : 0 < t) (x : ℝ) :
    (∫ z : ℝ, |piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x z|) ≤
      ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) * (1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) *
        max (Real.sqrt a₁) (Real.sqrt a₂) := by
  simp_rw [abs_of_nonneg (piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ t x _)]
  rw [integral_piecewiseHeatKernel ha₁ ha₂ hρ₁ hρ₂ ht x]
  have hs₁ : 0 < Real.sqrt a₁ := Real.sqrt_pos.mpr ha₁
  have h2 : 1 ≤ ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) * max (Real.sqrt a₁) (Real.sqrt a₂) := by
    calc (1 : ℝ) = (Real.sqrt a₁)⁻¹ * Real.sqrt a₁ := (inv_mul_cancel₀ hs₁.ne').symm
      _ ≤ _ := by
        gcongr
        · linarith [inv_pos.mpr (Real.sqrt_pos.mpr ha₂)]
        · exact le_max_left _ _
  nlinarith [abs_nonneg (piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂)]

private lemma piecewiseHeatKernel_sq_le_dom {a₁ a₂ ρ₁ ρ₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ht : 0 < t) (x y : ℝ) :
    (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) ^ 2 ≤
      (((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) * (Real.sqrt t)⁻¹) ^ 2 *
        Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * (t / 2))) := by
  have hle := piecewiseHeatKernel_le_exp_piecewiseCoord ha₁ ha₂ hρ₁ hρ₂ ht x y
  have hnn := piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ t x y
  calc (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) ^ 2
      ≤ ((((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
          ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) * (Real.sqrt t)⁻¹) *
          Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * t))) ^ 2 := by
        gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Square-integrability of $y \mapsto G(t, x, y)^2$ for every $t > 0$ and $x \in \mathbb{R}$. -/
theorem integrable_piecewiseHeatKernel_sq {a₁ a₂ ρ₁ ρ₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ht : 0 < t) (x : ℝ) :
    Integrable fun y : ℝ ↦ (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) ^ 2 := by
  have hdom := (integrable_comp_piecewiseCoord ha₁ ha₂
    (integrable_exp_neg_sub_sq_div (half_pos ht) (piecewiseCoord a₁ a₂ x))).const_mul
      ((((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) * (Real.sqrt t)⁻¹) ^ 2)
  refine hdom.mono'
    ((measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ t x).pow_const 2).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact piecewiseHeatKernel_sq_le_dom ha₁ ha₂ hρ₁ hρ₂ ht x y

/-- Uniform $L^2$ decay bound:
$\int_{\mathbb{R}} G(t, x, y)^2\,\mathrm{d}y \le C (2\sqrt{\pi})^{-1} t^{-1/2}$. -/
theorem integral_piecewiseHeatKernel_sq_le {a₁ a₂ ρ₁ ρ₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) ^ 2) ≤
      max (Real.sqrt a₁) (Real.sqrt a₂) *
        ((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) * ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹)) ^ 2 *
        (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt t)⁻¹ := by
  set M := (1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) * ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹)
  set K := ((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
    ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹) * (Real.sqrt t)⁻¹
  have hφ := integrable_exp_neg_sub_sq_div (half_pos ht) (piecewiseCoord a₁ a₂ x)
  have hdom := (integrable_comp_piecewiseCoord ha₁ ha₂ hφ).const_mul (K ^ 2)
  calc (∫ y : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) ^ 2)
      ≤ K ^ 2 * ∫ y : ℝ,
          Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * (t / 2))) := by
        rw [← integral_const_mul]
        exact integral_mono (integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ ht x) hdom
          (piecewiseHeatKernel_sq_le_dom ha₁ ha₂ hρ₁ hρ₂ ht x)
    _ ≤ K ^ 2 * (max (Real.sqrt a₁) (Real.sqrt a₂) * Real.sqrt (2 * Real.pi * (t / 2))) := by
        gcongr
        rw [← integral_exp_neg_sub_sq_div (half_pos ht) (piecewiseCoord a₁ a₂ x)]
        exact integral_comp_piecewiseCoord_le ha₁ ha₂ hφ fun _ ↦ (Real.exp_pos _).le
    _ = _ := by
        have hsqrt1 : Real.sqrt (2 * Real.pi * (t / 2)) = Real.sqrt Real.pi * Real.sqrt t := by
          rw [show 2 * Real.pi * (t / 2) = Real.pi * t by ring, Real.sqrt_mul Real.pi_pos.le]
        have hsq1 : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
        have hsq2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        rw [show K = M / Real.sqrt (2 * Real.pi) * (Real.sqrt t)⁻¹ by simp only [K, M]; ring,
          hsqrt1, mul_pow, div_pow, inv_pow, hsq1, hsq2]
        field_simp [hpi, ht']
        rw [hsq2, Real.sq_sqrt Real.pi_pos.le]

/-- Uniform $L^2$ decay bound written with the real power $t^{-1/2}$. -/
theorem integral_piecewiseHeatKernel_sq_le_rpow {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ C > 0, ∀ t > 0, ∀ x : ℝ,
      (∫ y : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y) ^ 2) ≤
        C * (2 * Real.sqrt Real.pi)⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
  refine ⟨max (Real.sqrt a₁) (Real.sqrt a₂) *
      ((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) * ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹)) ^ 2,
    by positivity, fun t ht x ↦ ?_⟩
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  exact integral_piecewiseHeatKernel_sq_le ha₁ ha₂ hρ₁ hρ₂ ht x

/-- Upper bound for the travel-time Gaussian integral
$\int_{\mathbb{R}} \exp(-(f(x) - f(z))^2 / (2 u))\,\mathrm{d}z \le
\max(\sqrt{a_1}, \sqrt{a_2}) \sqrt{2\pi u}$. -/
theorem integral_exp_neg_piecewiseCoord_sq_le {a₁ a₂ u : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hu : 0 < u) (x : ℝ) :
    (∫ z : ℝ, Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z) ^ 2) / (2 * u))) ≤
      max (Real.sqrt a₁) (Real.sqrt a₂) * Real.sqrt (2 * Real.pi * u) := by
  rw [← integral_exp_neg_sub_sq_div hu (piecewiseCoord a₁ a₂ x)]
  exact integral_comp_piecewiseCoord_le ha₁ ha₂
    (integrable_exp_neg_sub_sq_div hu (piecewiseCoord a₁ a₂ x)) fun _ ↦ (Real.exp_pos _).le

private lemma mul_exp_neg_half_sq_le_one {w : ℝ} : w * Real.exp (-(w ^ 2) / 2) ≤ 1 := by
  have h1 : w ≤ Real.exp (w ^ 2 / 2) := by
    have := Real.add_one_le_exp (w ^ 2 / 2); nlinarith [sq_nonneg (w - 1)]
  rw [show Real.exp (-(w ^ 2) / 2) = (Real.exp (w ^ 2 / 2))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr h1

private lemma abs_sub_mul_piecewiseHeatKernel_sq_le {a₁ a₂ ρ₁ ρ₂ u : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hu : 0 < u) (x z : ℝ) :
    |x - z| * (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2 ≤
      (((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹)) ^ 2 *
        max (Real.sqrt a₁) (Real.sqrt a₂) * (Real.sqrt u)⁻¹ *
        Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z) ^ 2) / (2 * u)) := by
  set C₀ := ((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
    ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹)
  set S := max (Real.sqrt a₁) (Real.sqrt a₂)
  set E := Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z) ^ 2) / (2 * u))
  have hG := piecewiseHeatKernel_le_exp_piecewiseCoord ha₁ ha₂ hρ₁ hρ₂ hu x z
  have hnn := piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ u x z
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hsq : (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2 ≤
      C₀ ^ 2 * ((Real.sqrt u)⁻¹ * E) * ((Real.sqrt u)⁻¹ * E) := by
    have h1 : (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2 ≤ (C₀ * (Real.sqrt u)⁻¹ * E) ^ 2 := by
      gcongr
    linarith [show (C₀ * (Real.sqrt u)⁻¹ * E) ^ 2 =
      C₀ ^ 2 * ((Real.sqrt u)⁻¹ * E) * ((Real.sqrt u)⁻¹ * E) by ring]
  have hw : |piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z| / Real.sqrt u * E ≤ 1 := by
    have hrew : -((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z) ^ 2) / (2 * u) =
        -((|piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z| / Real.sqrt u) ^ 2) / 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt hu.le]; ring
    simpa [E, hrew] using mul_exp_neg_half_sq_le_one
      (w := |piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z| / Real.sqrt u)
  have hxz : |x - z| * ((Real.sqrt u)⁻¹ * E) ≤ S := by
    calc _ ≤ (S * |piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z|) * ((Real.sqrt u)⁻¹ * E) := by
          gcongr; exact abs_sub_le_max_sqrt_mul_abs_piecewiseCoord_sub ha₁ ha₂ x z
      _ = S * (|piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z| / Real.sqrt u * E) := by ring
      _ ≤ S * 1 := by gcongr
      _ = S := mul_one _
  calc _ ≤ |x - z| * (C₀ ^ 2 * ((Real.sqrt u)⁻¹ * E) * ((Real.sqrt u)⁻¹ * E)) := by gcongr
    _ = C₀ ^ 2 * (|x - z| * ((Real.sqrt u)⁻¹ * E)) * ((Real.sqrt u)⁻¹ * E) := by ring
    _ ≤ C₀ ^ 2 * S * ((Real.sqrt u)⁻¹ * E) := by gcongr
    _ = C₀ ^ 2 * S * (Real.sqrt u)⁻¹ * E := by ring

/-- Integrability of the spatially weighted squared kernel $z \mapsto |x - z| G(u, x, z)^2$. -/
theorem integrable_abs_sub_mul_piecewiseHeatKernel_sq {a₁ a₂ ρ₁ ρ₂ u : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hu : 0 < u) (x : ℝ) :
    Integrable fun z : ℝ ↦ |x - z| * (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2 := by
  have hdom := (integrable_comp_piecewiseCoord ha₁ ha₂
    (integrable_exp_neg_sub_sq_div hu (piecewiseCoord a₁ a₂ x))).const_mul
      ((((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹)) ^ 2 *
        max (Real.sqrt a₁) (Real.sqrt a₂) * (Real.sqrt u)⁻¹)
  refine hdom.mono'
    ((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).mul
      ((measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ u x).pow_const 2)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  exact abs_sub_mul_piecewiseHeatKernel_sq_le ha₁ ha₂ hρ₁ hρ₂ hu x z

/-- Uniform spatially weighted $L^2$ bound: there exists $C > 0$, independent of $u > 0$ and
$x \in \mathbb{R}$, such that $\int_{\mathbb{R}} |x - z| G(u, x, z)^2\,\mathrm{d}z \le C$. -/
theorem integral_abs_sub_mul_piecewiseHeatKernel_sq_le {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ C > 0, ∀ u > 0, ∀ x : ℝ,
      (∫ z : ℝ, |x - z| * (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2) ≤ C := by
  set C₀ := ((1 + |piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂|) / Real.sqrt (2 * Real.pi)) *
    ((Real.sqrt a₁)⁻¹ + (Real.sqrt a₂)⁻¹)
  set S := max (Real.sqrt a₁) (Real.sqrt a₂)
  refine ⟨C₀ ^ 2 * S ^ 2 * Real.sqrt (2 * Real.pi), by positivity, fun u hu x ↦ ?_⟩
  have hdom := (integrable_comp_piecewiseCoord ha₁ ha₂
    (integrable_exp_neg_sub_sq_div hu (piecewiseCoord a₁ a₂ x))).const_mul
      (C₀ ^ 2 * S * (Real.sqrt u)⁻¹)
  calc (∫ z : ℝ, |x - z| * (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2)
      ≤ C₀ ^ 2 * S * (Real.sqrt u)⁻¹ *
          ∫ z : ℝ,
            Real.exp (-((piecewiseCoord a₁ a₂ x - piecewiseCoord a₁ a₂ z) ^ 2) / (2 * u)) := by
        rw [← integral_const_mul]
        exact integral_mono (integrable_abs_sub_mul_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hu x)
          hdom (abs_sub_mul_piecewiseHeatKernel_sq_le ha₁ ha₂ hρ₁ hρ₂ hu x)
    _ ≤ C₀ ^ 2 * S * (Real.sqrt u)⁻¹ * (S * Real.sqrt (2 * Real.pi * u)) := by
        gcongr; exact integral_exp_neg_piecewiseCoord_sq_le ha₁ ha₂ hu x
    _ = C₀ ^ 2 * S ^ 2 * Real.sqrt (2 * Real.pi) := by
        rw [Real.sqrt_mul (by positivity)]
        have hu' : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
        field_simp [hu']

end TauCeti.PDE
