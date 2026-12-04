/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements

/-!
# Deterministic Barrier Geometry, Spatial Mollifier, and Rescaled Narrow-Wedge Energy

Deterministic analytic infrastructure supporting Mueller's strict positivity proof for the 1D
whole-line multiplicative stochastic heat equation in `ProbabilityTheory.SheCore`:

1. **Continuous trapezoid bump `trapezoidBump`**: piecewise-linear continuous cutoff equal to $1$
   on $[x_0 - (a - \eta), x_0 + (a - \eta)]$ and $0$ outside $(x_0 - a, x_0 + a)$.
2. **Mueller deterministic caloric lower bounds**: spreading and persistence lower bounds for
   `lineHeatPropagator` and `caloricFlow` applied to `trapezoidBump`, together with the small-time
   narrow-wedge Gaussian lower bound on $[-\sqrt{\alpha t_1}, \sqrt{\alpha t_1}]$.
3. **Spatial Gaussian mollifier `mollifierKernel`**: unit-diffusivity heat kernel at variance
   $\varepsilon^2$, with exact $L^2$ inner products, squared-difference identity, second moment,
   and first absolute moment bound.
4. **Smooth bounded Lipschitz approximation**: approximation of any nonnegative continuous
   sub-exponential initial datum $z_0 \in C(\mathbb{R})$ in exponentially weighted uniform norm by
   nonnegative bounded globally Lipschitz continuous functions.
5. **Parabolic-rescaled narrow-wedge spatial increment energy**: scale-invariant bound on
   $\int_0^{t_1}\int_{\mathbb{R}} (G_\alpha(t_1 - s, x - y) - G_\alpha(t_1 - s, x' - y))^2
   G_\alpha(s, y)^2\,\mathrm{d}y\,\mathrm{d}s$ for $|x|, |x'| \le \sqrt{\alpha t_1}$.

## Main declarations

* Trapezoid bump: `trapezoidBump`, `trapezoidBump_def`, `trapezoidBump_apply`,
  `trapezoidBump_nonneg`, `trapezoidBump_le_one`, `abs_trapezoidBump_le_one`,
  `trapezoidBump_eq_one_of_abs_le`, `trapezoidBump_eq_zero_of_abs_ge`,
  `hasSubexpGrowth_trapezoidBump`.
* Caloric lower bounds: `muellerSpreadConst`, `muellerSpreadConst_def`, `muellerSpreadConst_pos`,
  `muellerSpreadConst_le_lineHeatPropagator_trapezoidBump`,
  `muellerSpreadConst_le_caloricFlow_trapezoidBump`, `narrowWedge_lower_bound`.
* Spatial mollifier: `mollifierKernel`, `mollifierKernel_def`, `mollifierKernel_pos`,
  `mollifierKernel_nonneg`, `mollifierKernel_symm`, `integrable_mollifierKernel`,
  `integral_mollifierKernel`, `integral_mollifierKernel_sq`,
  `integral_mollifierKernel_mul_mollifierKernel`, `integral_mollifierKernel_sub_sq_eq`,
  `integral_mollifierKernel_sq_moment`, `integral_mollifierKernel_abs_le`.
* Bounded Lipschitz approximation & rescaled narrow-wedge energy:
  `exists_bounded_lipschitz_approx_of_hasSubexpGrowth`,
  `exists_narrowWedge_spatial_increment_energy_bound`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory.SheCore

/-! ### Continuous Trapezoid Bump -/

section TrapezoidBump

/-- Continuous piecewise-linear trapezoid bump centered at $x_0$ with outer half-width $a$ and
ramp width $\eta > 0$, vanishing identically when $\eta \le 0$. -/
noncomputable def trapezoidBump (x₀ a η : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x ↦ if 0 < η then max 0 (min 1 ((a - |x - x₀|) / η)) else 0, by
    split_ifs <;> fun_prop⟩

/-- Definitional formula for `trapezoidBump`. -/
lemma trapezoidBump_def (x₀ a η : ℝ) :
    trapezoidBump x₀ a η =
      ⟨fun x ↦ if 0 < η then max 0 (min 1 ((a - |x - x₀|) / η)) else 0, by
        split_ifs <;> fun_prop⟩ := rfl

/-- Pointwise evaluation of `trapezoidBump`. -/
@[simp, grind =] lemma trapezoidBump_apply (x₀ a η x : ℝ) :
    trapezoidBump x₀ a η x = if 0 < η then max 0 (min 1 ((a - |x - x₀|) / η)) else 0 := rfl

/-- Nonnegativity $0 \le \mathrm{trapezoidBump}(x_0, a, \eta)(x)$. -/
theorem trapezoidBump_nonneg (x₀ a η x : ℝ) : 0 ≤ trapezoidBump x₀ a η x := by
  rw [trapezoidBump_apply]; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Upper bound $\mathrm{trapezoidBump}(x_0, a, \eta)(x) \le 1$. -/
theorem trapezoidBump_le_one (x₀ a η x : ℝ) : trapezoidBump x₀ a η x ≤ 1 := by
  rw [trapezoidBump_apply]; split_ifs
  · exact max_le zero_le_one (min_le_left _ _)
  · exact zero_le_one

/-- Absolute-value bound $|\mathrm{trapezoidBump}(x_0, a, \eta)(x)| \le 1$. -/
theorem abs_trapezoidBump_le_one (x₀ a η x : ℝ) : |trapezoidBump x₀ a η x| ≤ 1 := by
  rw [abs_of_nonneg (trapezoidBump_nonneg x₀ a η x)]
  exact trapezoidBump_le_one x₀ a η x

/-- Plateau value $\mathrm{trapezoidBump}(x_0, a, \eta)(x) = 1$ for $\eta > 0$ and
$|x - x_0| \le a - \eta$. -/
theorem trapezoidBump_eq_one_of_abs_le {x₀ a η x : ℝ} (hη : 0 < η) (hx : |x - x₀| ≤ a - η) :
    trapezoidBump x₀ a η x = 1 := by
  rw [trapezoidBump_apply, ite_eq_left hη]
  have h1 : 1 ≤ (a - |x - x₀|) / η := (one_le_div hη).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-- Exterior vanishing $\mathrm{trapezoidBump}(x_0, a, \eta)(x) = 0$ for $a \le |x - x_0|$. -/
theorem trapezoidBump_eq_zero_of_abs_ge {x₀ a η x : ℝ} (hx : a ≤ |x - x₀|) :
    trapezoidBump x₀ a η x = 0 := by
  rw [trapezoidBump_apply]; split_ifs with hη
  · have h0 : (a - |x - x₀|) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    exact max_eq_left ((min_le_right _ _).trans h0)
  · rfl

/-- Every `trapezoidBump` has sub-exponential growth. -/
theorem hasSubexpGrowth_trapezoidBump (x₀ a η : ℝ) :
    HasSubexpGrowth (trapezoidBump x₀ a η) :=
  ⟨1, zero_le_one, 0, le_rfl, fun x ↦ by simpa using abs_trapezoidBump_le_one x₀ a η x⟩

end TrapezoidBump

/-! ### Mueller Deterministic Caloric Lower Bounds -/

section CaloricLowerBounds

/-- Deterministic Gaussian spreading constant $e^{-9/2} / \sqrt{2\pi}$ used in Mueller's
caloric spreading and persistence barriers. -/
noncomputable def muellerSpreadConst : ℝ :=
  Real.exp (-(9 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)

/-- Definitional formula for `muellerSpreadConst`. -/
lemma muellerSpreadConst_def :
    muellerSpreadConst = Real.exp (-(9 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) := rfl

/-- Strict positivity of `muellerSpreadConst`. -/
theorem muellerSpreadConst_pos : 0 < muellerSpreadConst := by
  rw [muellerSpreadConst_def]; positivity

private lemma muellerSpreadConst_le_one : muellerSpreadConst ≤ 1 := by
  rw [muellerSpreadConst_def]
  have hexp : Real.exp (-(9 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  exact (div_le_one (by positivity)).mpr (hexp.trans hsqrt)

private lemma exists_plateau_subinterval {x₀ a σ x : ℝ} (hσ : 0 < σ) (ha : 2 * σ ≤ a)
    (hx : x ∈ Icc (x₀ - (a + σ)) (x₀ + (a + σ))) :
    ∃ yL yR : ℝ, yR - yL = σ ∧ ∀ y ∈ Icc yL yR, |y - x₀| ≤ a - σ ∧ |x - y| ≤ 3 * σ := by
  by_cases hxx₀ : x₀ ≤ x
  · refine ⟨min x (x₀ + (a - σ)) - σ, min x (x₀ + (a - σ)), by ring, fun y hy ↦ ?_⟩
    have hyR_le_x : min x (x₀ + (a - σ)) ≤ x := min_le_left _ _
    have hyR_le_hi : min x (x₀ + (a - σ)) ≤ x₀ + (a - σ) := min_le_right _ _
    have hlo_le_yL : x₀ - (a - σ) ≤ min x (x₀ + (a - σ)) - σ := by
      have hmin : x₀ - a + 2 * σ ≤ min x (x₀ + (a - σ)) :=
        le_min (by linarith) (by linarith)
      linarith
    have hx_sub_yR : x - min x (x₀ + (a - σ)) ≤ 2 * σ := by
      rcases le_total x (x₀ + (a - σ)) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [hx.2]
    refine ⟨abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
  · refine ⟨max x (x₀ - (a - σ)), max x (x₀ - (a - σ)) + σ, by ring, fun y hy ↦ ?_⟩
    have hx_le_yL : x ≤ max x (x₀ - (a - σ)) := le_max_left _ _
    have hlo_le_yL : x₀ - (a - σ) ≤ max x (x₀ - (a - σ)) := le_max_right _ _
    have hyR_le_hi : max x (x₀ - (a - σ)) + σ ≤ x₀ + (a - σ) := by
      have hmax : max x (x₀ - (a - σ)) ≤ x₀ + a - 2 * σ :=
        max_le (by linarith) (by linarith)
      linarith
    have hyL_sub_x : max x (x₀ - (a - σ)) - x ≤ 2 * σ := by
      rcases le_total x (x₀ - (a - σ)) with h | h
      · rw [max_eq_right h]; linarith [hx.1]
      · rw [max_eq_left h]; linarith
    refine ⟨abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩

private lemma integrable_lineHeatKernel_mul_trapezoidBump {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (x₀ a η x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α τ (x - y) * trapezoidBump x₀ a η y) := by
  have hint_k : Integrable (fun y : ℝ ↦ lineHeatKernel α τ (x - y)) :=
    (integrable_lineHeatKernel hα hτ).comp_sub_left x
  refine hint_k.mono' (hint_k.aestronglyMeasurable.mul
    (trapezoidBump x₀ a η).continuous.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _) (trapezoidBump_nonneg _ _ _ _))]
  exact mul_le_of_le_one_right (lineHeatKernel_nonneg _ _ _) (trapezoidBump_le_one _ _ _ _)

/-- Mueller deterministic caloric spreading bound: if $\alpha > 0$, $\tau > 0$,
$\sigma = \sqrt{\alpha\tau}$, and $2\sigma \le a$, then $(P_\tau^\alpha \psi_{x_0, a, \sigma})(x)
\ge c_{\mathrm{spread}}$ for every $x \in [x_0 - (a + \sigma), x_0 + (a + \sigma)]$. -/
theorem muellerSpreadConst_le_lineHeatPropagator_trapezoidBump {α τ a : ℝ}
    (hα : 0 < α) (hτ : 0 < τ) (ha : 2 * Real.sqrt (α * τ) ≤ a) (x₀ : ℝ)
    {x : ℝ} (hx : x ∈ Icc (x₀ - (a + Real.sqrt (α * τ))) (x₀ + (a + Real.sqrt (α * τ)))) :
    muellerSpreadConst ≤ lineHeatPropagator α τ (trapezoidBump x₀ a (Real.sqrt (α * τ))) x := by
  set σ : ℝ := Real.sqrt (α * τ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα hτ)
  have hσ_sq : σ ^ 2 = α * τ := Real.sq_sqrt (mul_pos hα hτ).le
  obtain ⟨yL, yR, hlen, hsub⟩ := exists_plateau_subinterval hσ ha hx
  have hkernel_lb : ∀ y ∈ Icc yL yR, muellerSpreadConst / σ ≤ lineHeatKernel α τ (x - y) := by
    intro y hy
    have hdist : |x - y| ≤ 3 * σ := (hsub y hy).2
    have hsq : (x - y) ^ 2 ≤ 9 * (α * τ) := by
      rw [← sq_abs (x - y)]
      calc |x - y| ^ 2 ≤ (3 * σ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist 2
        _ = 9 * σ ^ 2 := by ring
        _ = 9 * (α * τ) := by rw [hσ_sq]
    have hexp_arg : -(9 / 2 : ℝ) ≤ -((x - y) ^ 2) / (2 * α * τ) := by
      have hpos : 0 < 2 * α * τ := by positivity
      rw [le_div_iff₀ hpos]; linarith
    have hpre : (2 * Real.pi * α * τ) ^ (-(1 / 2 : ℝ)) = 1 / (Real.sqrt (2 * Real.pi) * σ) := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div,
        show 2 * Real.pi * α * τ = (2 * Real.pi) * (α * τ) by ring,
        Real.sqrt_mul (by positivity)]
    rw [lineHeatKernel_of_pos hα hτ, hpre, muellerSpreadConst_def, div_div]
    calc Real.exp (-(9 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * σ)
        = (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(9 / 2 : ℝ)) := by ring
      _ ≤ (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((x - y) ^ 2) / (2 * α * τ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
  have hint := integrable_lineHeatKernel_mul_trapezoidBump hα hτ x₀ a σ x
  have hconst : ∫ _ in Icc yL yR, muellerSpreadConst / σ = muellerSpreadConst := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, hlen,
      ENNReal.toReal_ofReal hσ.le, smul_eq_mul, mul_div_cancel₀ _ hσ.ne']
  rw [lineHeatPropagator_def, ← hconst]
  refine (setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
    fun y hy ↦ ?_).trans (setIntegral_le_integral hint (.of_forall fun y ↦
      mul_nonneg (lineHeatKernel_nonneg _ _ _) (trapezoidBump_nonneg _ _ _ _)))
  rw [trapezoidBump_eq_one_of_abs_le hσ (hsub y hy).1, mul_one]
  exact hkernel_lb y hy

/-- Mueller deterministic caloric persistence bound: for $\alpha > 0$, $B > 0$,
$0 \le s \le \tau'$ with $\sqrt{\alpha\tau'} \le B / 2$, and $x \in [-B, B]$, the caloric flow of
`trapezoidBump 0 (2 * B) (B / 2)` stays bounded below by `muellerSpreadConst`. -/
theorem muellerSpreadConst_le_caloricFlow_trapezoidBump {α B s τ' : ℝ}
    (hα : 0 < α) (hB : 0 < B) (hs0 : 0 ≤ s) (hsτ : s ≤ τ')
    (hτ' : Real.sqrt (α * τ') ≤ B / 2) {x : ℝ} (hx : x ∈ Icc (-B) B) :
    muellerSpreadConst ≤ caloricFlow α (trapezoidBump 0 (2 * B) (B / 2)) s x := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [caloricFlow_zero, trapezoidBump_eq_one_of_abs_le (half_pos hB)]
    · exact muellerSpreadConst_le_one
    · rw [sub_zero]; exact (abs_le.mpr hx).trans (by linarith)
  · rw [caloricFlow_of_pos hs_pos]
    set σ : ℝ := Real.sqrt (α * s)
    have hσ_le : σ ≤ B / 2 :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsτ hα.le)).trans hτ'
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα hs_pos)
    have hspread := muellerSpreadConst_le_lineHeatPropagator_trapezoidBump hα hs_pos
      (a := 3 * B / 2) (by linarith) 0 (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine hspread.trans ?_
    rw [lineHeatPropagator_def, lineHeatPropagator_def]
    refine integral_mono (integrable_lineHeatKernel_mul_trapezoidBump hα hs_pos 0 (3 * B / 2) σ x)
      (integrable_lineHeatKernel_mul_trapezoidBump hα hs_pos 0 (2 * B) (B / 2) x) fun y ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (lineHeatKernel_nonneg _ _ _)
    by_cases hy : |y| ≤ 3 * B / 2
    · rw [trapezoidBump_eq_one_of_abs_le (half_pos hB) (by rw [sub_zero]; linarith)]
      exact trapezoidBump_le_one _ _ _ _
    · rw [trapezoidBump_eq_zero_of_abs_ge (by rw [sub_zero]; linarith)]
      exact trapezoidBump_nonneg _ _ _ _

/-- Small-time narrow-wedge Gaussian lower bound: for $\alpha > 0$, $t_1 > 0$, and
$|x| \le \sqrt{\alpha t_1}$,
$e^{-1/2} (2\pi\alpha)^{-1/2} t_1^{-1/2} \le G_\alpha(t_1, x)$. -/
theorem narrowWedge_lower_bound {α t₁ x : ℝ} (hα : 0 < α) (ht₁ : 0 < t₁)
    (hx : |x| ≤ Real.sqrt (α * t₁)) :
    Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi * α) * t₁ ^ (-(1 / 2 : ℝ)) ≤
      lineHeatKernel α t₁ x := by
  have hsq : x ^ 2 ≤ α * t₁ := by
    rw [← sq_abs x]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans_eq (Real.sq_sqrt (mul_pos hα ht₁).le)
  have hexp : -(1 / 2 : ℝ) ≤ -(x ^ 2) / (2 * α * t₁) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * α * t₁)]; linarith
  have hpre : (2 * Real.pi * α * t₁) ^ (-(1 / 2 : ℝ)) =
      (1 / Real.sqrt (2 * Real.pi * α)) * t₁ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) ht₁.le, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← one_div]
  rw [lineHeatKernel_of_pos hα ht₁, hpre]
  calc Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi * α) * t₁ ^ (-(1 / 2 : ℝ))
      = (1 / Real.sqrt (2 * Real.pi * α)) * t₁ ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
          ring
    _ ≤ (1 / Real.sqrt (2 * Real.pi * α)) * t₁ ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x ^ 2) / (2 * α * t₁)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

end CaloricLowerBounds

/-! ### Spatial Gaussian Mollifier Kernel -/

section SpatialMollifier

/-- Spatial Gaussian mollifier kernel $\rho_\varepsilon(x) = G_1(\varepsilon^2, x)$ of scale
$\varepsilon > 0$. -/
noncomputable def mollifierKernel (ε x : ℝ) : ℝ :=
  lineHeatKernel 1 (ε ^ 2) x

/-- Definitional formula for `mollifierKernel`. -/
lemma mollifierKernel_def (ε x : ℝ) :
    mollifierKernel ε x = lineHeatKernel 1 (ε ^ 2) x := rfl

/-- Strict positivity of `mollifierKernel ε x` for $\varepsilon > 0$. -/
theorem mollifierKernel_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < mollifierKernel ε x :=
  lineHeatKernel_pos zero_lt_one (sq_pos_of_pos hε) x

/-- Nonnegativity of `mollifierKernel ε x`. -/
theorem mollifierKernel_nonneg (ε x : ℝ) : 0 ≤ mollifierKernel ε x :=
  lineHeatKernel_nonneg 1 (ε ^ 2) x

/-- Spatial symmetry $\rho_\varepsilon(-x) = \rho_\varepsilon(x)$. -/
@[simp, grind =] lemma mollifierKernel_symm (ε x : ℝ) :
    mollifierKernel ε (-x) = mollifierKernel ε x :=
  lineHeatKernel_neg 1 (ε ^ 2) x

/-- Spatial integrability of `mollifierKernel ε` for $\varepsilon > 0$. -/
theorem integrable_mollifierKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (mollifierKernel ε) :=
  integrable_lineHeatKernel zero_lt_one (sq_pos_of_pos hε)

/-- Unit mass $\int_{\mathbb{R}} \rho_\varepsilon(x)\,\mathrm{d}x = 1$ for $\varepsilon > 0$. -/
theorem integral_mollifierKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, mollifierKernel ε x = 1 :=
  integral_lineHeatKernel zero_lt_one (sq_pos_of_pos hε)

/-- $L^2(\mathbb{R})$ inner product of shifted mollifier kernels:
$\int_{\mathbb{R}} \rho_\varepsilon(a - z)\rho_\varepsilon(b - z)\,\mathrm{d}z =
G_1(2\varepsilon^2, a - b)$ for $\varepsilon > 0$. -/
theorem integral_mollifierKernel_mul_mollifierKernel {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    ∫ z : ℝ, mollifierKernel ε (a - z) * mollifierKernel ε (b - z) =
      lineHeatKernel 1 (2 * ε ^ 2) (a - b) := by
  have hshift :
      ∫ z : ℝ, mollifierKernel ε (a - z) * mollifierKernel ε (b - z) =
        ∫ z : ℝ, lineHeatKernel 1 (ε ^ 2) ((a - b) - z) * lineHeatKernel 1 (ε ^ 2) z := by
    rw [← integral_add_right_eq_self
      (fun z : ℝ ↦ mollifierKernel ε (a - z) * mollifierKernel ε (b - z)) b]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [mollifierKernel_def, mollifierKernel_def,
      show a - (z + b) = (a - b) - z by ring,
      show b - (z + b) = -z by ring, lineHeatKernel_neg]
  rw [hshift, lineHeatKernel_convolution zero_lt_one (sq_pos_of_pos hε) (sq_pos_of_pos hε) (a - b),
    two_mul]

/-- Squared $L^2(\mathbb{R})$ norm of a shifted mollifier kernel:
$\int_{\mathbb{R}} \rho_\varepsilon(a - z)^2\,\mathrm{d}z = G_1(2\varepsilon^2, 0)$ for
$\varepsilon > 0$. -/
theorem integral_mollifierKernel_sq {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∫ z : ℝ, mollifierKernel ε (a - z) ^ 2 = lineHeatKernel 1 (2 * ε ^ 2) 0 := by
  simpa [sq, sub_self] using integral_mollifierKernel_mul_mollifierKernel hε a a

private lemma integrable_mollifierKernel_sq_shift {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Integrable (fun z : ℝ ↦ mollifierKernel ε (a - z) ^ 2) := by
  have hcongr : (fun z : ℝ ↦ mollifierKernel ε (a - z) ^ 2) =
      fun z ↦ (4 * Real.pi * 1 * ε ^ 2) ^ (-(1 / 2 : ℝ)) *
        lineHeatKernel 1 (ε ^ 2 / 2) (a - z) := by
    ext z; rw [mollifierKernel_def, lineHeatKernel_sq_eq zero_lt_one (sq_pos_of_pos hε)]
  rw [hcongr]
  exact ((integrable_lineHeatKernel zero_lt_one (half_pos (sq_pos_of_pos hε))).comp_sub_left a
    ).const_mul _

private lemma integrable_mollifierKernel_mul_shift {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    Integrable (fun z : ℝ ↦ mollifierKernel ε (a - z) * mollifierKernel ε (b - z)) := by
  have hdom : Integrable (fun z : ℝ ↦
      mollifierKernel ε (a - z) ^ 2 + mollifierKernel ε (b - z) ^ 2) :=
    (integrable_mollifierKernel_sq_shift hε a).add (integrable_mollifierKernel_sq_shift hε b)
  refine hdom.mono'
    (((integrable_mollifierKernel hε).comp_sub_left a).aestronglyMeasurable.mul
      ((integrable_mollifierKernel hε).comp_sub_left b).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mollifierKernel_nonneg _ _) (mollifierKernel_nonneg _ _))]
  nlinarith [sq_nonneg (mollifierKernel ε (a - z) - mollifierKernel ε (b - z))]

/-- Squared $L^2(\mathbb{R})$ difference identity for shifted mollifier kernels:
$\int_{\mathbb{R}} (\rho_\varepsilon(a - z) - \rho_\varepsilon(b - z))^2\,\mathrm{d}z =
2 (G_1(2\varepsilon^2, 0) - G_1(2\varepsilon^2, a - b))$ for $\varepsilon > 0$. -/
theorem integral_mollifierKernel_sub_sq_eq {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    ∫ z : ℝ, (mollifierKernel ε (a - z) - mollifierKernel ε (b - z)) ^ 2 =
      2 * (lineHeatKernel 1 (2 * ε ^ 2) 0 - lineHeatKernel 1 (2 * ε ^ 2) (a - b)) := by
  have hexp : (fun z : ℝ ↦ (mollifierKernel ε (a - z) - mollifierKernel ε (b - z)) ^ 2) =
      fun z ↦ (mollifierKernel ε (a - z) ^ 2 + mollifierKernel ε (b - z) ^ 2) -
        2 * (mollifierKernel ε (a - z) * mollifierKernel ε (b - z)) := by
    ext z; ring
  have ha := integrable_mollifierKernel_sq_shift hε a
  have hb := integrable_mollifierKernel_sq_shift hε b
  have hadd : Integrable (fun z : ℝ ↦
      mollifierKernel ε (a - z) ^ 2 + mollifierKernel ε (b - z) ^ 2) := ha.add hb
  have hab := integrable_mollifierKernel_mul_shift hε a b
  rw [hexp, integral_sub hadd (hab.const_mul 2), integral_add ha hb,
    MeasureTheory.integral_const_mul, integral_mollifierKernel_sq hε a,
    integral_mollifierKernel_sq hε b, integral_mollifierKernel_mul_mollifierKernel hε a b]
  ring

private lemma mollifierKernel_eq_gaussianPDFReal {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    mollifierKernel ε u =
      ProbabilityTheory.gaussianPDFReal 0 (⟨ε ^ 2, sq_nonneg ε⟩ : NNReal) u := by
  let v : NNReal := ⟨ε ^ 2, sq_nonneg ε⟩
  have hv_coe : (v : ℝ) = ε ^ 2 := rfl
  change mollifierKernel ε u = ProbabilityTheory.gaussianPDFReal 0 v u
  rw [mollifierKernel_def, lineHeatKernel_of_pos zero_lt_one (sq_pos_of_pos hε),
    ProbabilityTheory.gaussianPDFReal_def, hv_coe]
  simp only [mul_one, sub_zero, Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi * ε ^ 2),
    ← Real.sqrt_eq_rpow]

/-- Exact second moment $\int_{\mathbb{R}} u^2 \rho_\varepsilon(u)\,\mathrm{d}u = \varepsilon^2$
for $\varepsilon > 0$. -/
theorem integral_mollifierKernel_sq_moment {ε : ℝ} (hε : 0 < ε) :
    ∫ u : ℝ, u ^ 2 * mollifierKernel ε u = ε ^ 2 := by
  let v : NNReal := ⟨ε ^ 2, sq_nonneg ε⟩
  have hv_coe : (v : ℝ) = ε ^ 2 := rfl
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hε).ne' this
  have hvar : ProbabilityTheory.variance (fun x : ℝ ↦ x) (ProbabilityTheory.gaussianReal 0 v) =
      (v : ℝ) := ProbabilityTheory.variance_fun_id_gaussianReal
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal, hv_coe] at hvar
  have hint : ∫ u : ℝ, u ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = ε ^ 2 := by
    simpa only [sub_zero] using hvar
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at hint
  rw [← hint]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [mollifierKernel_eq_gaussianPDFReal hε u, smul_eq_mul, mul_comm]

private lemma integrable_sq_mul_mollifierKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : ℝ ↦ u ^ 2 * mollifierKernel ε u) := by
  let v : NNReal := ⟨ε ^ 2, sq_nonneg ε⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hε).ne' this
  have hsq : Integrable (fun u : ℝ ↦ u ^ 2) (ProbabilityTheory.gaussianReal 0 v) :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv,
    integrable_withDensity_iff_integrable_smul₀'
      (ProbabilityTheory.measurable_gaussianPDF 0 v).aemeasurable
      (.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hsq
  refine hsq.congr (.of_forall fun u ↦ ?_)
  dsimp only
  rw [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul, mul_comm,
    mollifierKernel_eq_gaussianPDFReal hε u]

private lemma abs_mul_mollifierKernel_le {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |u| * mollifierKernel ε u ≤
      (1 / (2 * ε)) * (u ^ 2 * mollifierKernel ε u) + (ε / 2) * mollifierKernel ε u := by
  have h2 : 2 * ε * |u| ≤ u ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (|u| - ε), sq_abs u]
  have ham : |u| ≤ (1 / (2 * ε)) * u ^ 2 + ε / 2 := by
    calc |u| = (2 * ε * |u|) / (2 * ε) := by field_simp
      _ ≤ (u ^ 2 + ε ^ 2) / (2 * ε) := div_le_div_of_nonneg_right h2 (by positivity)
      _ = (1 / (2 * ε)) * u ^ 2 + ε / 2 := by field_simp
  calc |u| * mollifierKernel ε u
      ≤ ((1 / (2 * ε)) * u ^ 2 + ε / 2) * mollifierKernel ε u :=
          mul_le_mul_of_nonneg_right ham (mollifierKernel_nonneg _ _)
    _ = (1 / (2 * ε)) * (u ^ 2 * mollifierKernel ε u) + (ε / 2) * mollifierKernel ε u := by ring

private lemma integrable_abs_mul_mollifierKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : ℝ ↦ |u| * mollifierKernel ε u) := by
  have hdom : Integrable (fun u : ℝ ↦
      (1 / (2 * ε)) * (u ^ 2 * mollifierKernel ε u) + (ε / 2) * mollifierKernel ε u) :=
    ((integrable_sq_mul_mollifierKernel hε).const_mul (1 / (2 * ε))).add
      ((integrable_mollifierKernel hε).const_mul (ε / 2))
  refine hdom.mono' (continuous_abs.aestronglyMeasurable.mul
    (integrable_mollifierKernel hε).aestronglyMeasurable) (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg u) (mollifierKernel_nonneg _ _))]
  exact abs_mul_mollifierKernel_le hε u

/-- First absolute moment bound $\int_{\mathbb{R}} |u| \rho_\varepsilon(u)\,\mathrm{d}u \le
\varepsilon$ for $\varepsilon > 0$. -/
theorem integral_mollifierKernel_abs_le {ε : ℝ} (hε : 0 < ε) :
    ∫ u : ℝ, |u| * mollifierKernel ε u ≤ ε := by
  have hdom : Integrable (fun u : ℝ ↦
      (1 / (2 * ε)) * (u ^ 2 * mollifierKernel ε u) + (ε / 2) * mollifierKernel ε u) :=
    ((integrable_sq_mul_mollifierKernel hε).const_mul (1 / (2 * ε))).add
      ((integrable_mollifierKernel hε).const_mul (ε / 2))
  calc ∫ u : ℝ, |u| * mollifierKernel ε u
      ≤ ∫ u : ℝ, ((1 / (2 * ε)) * (u ^ 2 * mollifierKernel ε u) +
          (ε / 2) * mollifierKernel ε u) :=
        integral_mono (integrable_abs_mul_mollifierKernel hε) hdom (abs_mul_mollifierKernel_le hε)
    _ = (1 / (2 * ε)) * (∫ u : ℝ, u ^ 2 * mollifierKernel ε u) +
          (ε / 2) * (∫ u : ℝ, mollifierKernel ε u) := by
        rw [integral_add ((integrable_sq_mul_mollifierKernel hε).const_mul _)
            ((integrable_mollifierKernel hε).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = (1 / (2 * ε)) * ε ^ 2 + (ε / 2) * 1 := by
        rw [integral_mollifierKernel_sq_moment hε, integral_mollifierKernel hε]
    _ = ε := by field_simp; ring

end SpatialMollifier

/-! ### Bounded Lipschitz Nonnegative Approximation of Sub-Exponential Data -/

section BoundedLipschitzApprox

private lemma mollify_integrable {ε M : ℝ} (hε : 0 < ε) {v : C(ℝ, ℝ)}
    (hv_nn : ∀ y : ℝ, 0 ≤ v y) (hv_le : ∀ y : ℝ, v y ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ mollifierKernel ε (x - y) * v y) := by
  have hk := (integrable_mollifierKernel hε).comp_sub_left x
  refine (hk.const_mul M).mono' (hk.aestronglyMeasurable.mul v.continuous.aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mollifierKernel_nonneg _ _) (hv_nn y)), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hv_le y) (mollifierKernel_nonneg _ _)

private lemma mollify_lipschitz {ε R M : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (hM : 0 ≤ M)
    {v : C(ℝ, ℝ)} (hv_nn : ∀ y : ℝ, 0 ≤ v y) (hv_le : ∀ y : ℝ, v y ≤ M)
    (hv_zero : ∀ y : ℝ, R ≤ |y| → v y = 0) :
    ∃ L ≥ (0 : ℝ), ∀ x x' : ℝ,
      |(∫ y : ℝ, mollifierKernel ε (x - y) * v y) -
        (∫ y : ℝ, mollifierKernel ε (x' - y) * v y)| ≤ L * |x - x'| := by
  obtain ⟨L_k, hL_k_pos, hL_k⟩ := exists_lineHeatKernel_space_lip zero_lt_one (sq_pos_of_pos hε)
  refine ⟨2 * R * (L_k * M), by positivity, fun x x' ↦ ?_⟩
  have hdiff : (∫ y : ℝ, mollifierKernel ε (x - y) * v y) -
        (∫ y : ℝ, mollifierKernel ε (x' - y) * v y) =
      ∫ y : ℝ, (mollifierKernel ε (x - y) - mollifierKernel ε (x' - y)) * v y := by
    rw [← integral_sub (mollify_integrable hε hv_nn hv_le x)
      (mollify_integrable hε hv_nn hv_le x')]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  let g : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ L_k * M * |x - x'|
  have hg_int : Integrable g :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hpt : ∀ y : ℝ, |(mollifierKernel ε (x - y) - mollifierKernel ε (x' - y)) * v y| ≤ g y := by
    intro y
    dsimp only [g]
    by_cases hy : y ∈ Icc (-R) R
    · rw [indicator_of_mem hy, abs_mul, abs_of_nonneg (hv_nn y)]
      have hkl := hL_k (ε ^ 2) le_rfl (x - y) (x' - y)
      rw [show (x - y) - (x' - y) = x - x' by ring] at hkl
      calc |mollifierKernel ε (x - y) - mollifierKernel ε (x' - y)| * v y
          ≤ (L_k * |x - x'|) * M := mul_le_mul hkl (hv_le y) (hv_nn y) (by positivity)
        _ = L_k * M * |x - x'| := by ring
    · have habs : R ≤ |y| := (not_le.mp (by rwa [mem_Icc, ← abs_le] at hy)).le
      rw [indicator_of_notMem hy, hv_zero y habs, mul_zero, abs_zero]
  have hg_eval : ∫ y : ℝ, g y = 2 * R * (L_k * M) * |x - x'| := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, show R - -R = 2 * R by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  rw [hdiff, ← hg_eval]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hg_int (.of_forall hpt))

private lemma mollify_error_le {ε M η r : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hη : 0 < η) (hr : 0 < r)
    {v : C(ℝ, ℝ)} (hv_nn : ∀ y : ℝ, 0 ≤ v y) (hv_le : ∀ y : ℝ, v y ≤ M)
    (hv_uc : ∀ ⦃a b : ℝ⦄, dist a b < r → dist (v a) (v b) < η) (x : ℝ) :
    |(∫ y : ℝ, mollifierKernel ε (x - y) * v y) - v x| ≤ η + (2 * M / r) * ε := by
  have h1 : (∫ y : ℝ, mollifierKernel ε (x - y) * v y) =
      ∫ w : ℝ, mollifierKernel ε w * v (x - w) := by
    rw [← integral_sub_left_eq_self (fun w ↦ mollifierKernel ε w * v (x - w)) volume x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [sub_sub_cancel]
  have h2 : v x = ∫ w : ℝ, mollifierKernel ε w * v x := by
    rw [MeasureTheory.integral_mul_const, integral_mollifierKernel hε, one_mul]
  have hint1 : Integrable (fun w : ℝ ↦ mollifierKernel ε w * v (x - w)) := by
    simpa only [sub_sub_cancel] using (mollify_integrable hε hv_nn hv_le x).comp_sub_left x
  have hint2 : Integrable (fun w : ℝ ↦ mollifierKernel ε w * v x) :=
    (integrable_mollifierKernel hε).mul_const (v x)
  have hconv : (∫ y : ℝ, mollifierKernel ε (x - y) * v y) - v x =
      ∫ w : ℝ, mollifierKernel ε w * (v (x - w) - v x) := by
    rw [h1]
    nth_rw 1 [h2]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (.of_forall fun w ↦ by ring)
  have hdom : Integrable (fun w : ℝ ↦
      η * mollifierKernel ε w + (2 * M / r) * (|w| * mollifierKernel ε w)) :=
    ((integrable_mollifierKernel hε).const_mul η).add
      ((integrable_abs_mul_mollifierKernel hε).const_mul (2 * M / r))
  have hpt : ∀ w : ℝ, |mollifierKernel ε w * (v (x - w) - v x)| ≤
      η * mollifierKernel ε w + (2 * M / r) * (|w| * mollifierKernel ε w) := fun w ↦ by
    rw [abs_mul, abs_of_nonneg (mollifierKernel_nonneg _ _)]
    have hvdiff : |v (x - w) - v x| ≤ η + (2 * M / r) * |w| := by
      by_cases hw : |w| < r
      · have hdist : dist (x - w) x < r := by
          simpa only [Real.dist_eq, sub_sub_cancel_left, abs_neg] using hw
        have hlt : |v (x - w) - v x| < η := by simpa only [Real.dist_eq] using hv_uc hdist
        linarith [show (0 : ℝ) ≤ (2 * M / r) * |w| by positivity]
      · have hge : r ≤ |w| := le_of_not_gt hw
        have h2M : |v (x - w) - v x| ≤ 2 * M :=
          abs_le.mpr ⟨by linarith [hv_nn (x - w), hv_le x], by linarith [hv_le (x - w), hv_nn x]⟩
        have h1le : 1 ≤ |w| / r := (one_le_div hr).mpr hge
        calc |v (x - w) - v x| ≤ 2 * M := h2M
          _ = 2 * M * 1 := (mul_one _).symm
          _ ≤ 2 * M * (|w| / r) := mul_le_mul_of_nonneg_left h1le (by positivity)
          _ = (2 * M / r) * |w| := by ring
          _ ≤ η + (2 * M / r) * |w| := by linarith
    calc mollifierKernel ε w * |v (x - w) - v x|
        ≤ mollifierKernel ε w * (η + (2 * M / r) * |w|) :=
            mul_le_mul_of_nonneg_left hvdiff (mollifierKernel_nonneg _ _)
      _ = η * mollifierKernel ε w + (2 * M / r) * (|w| * mollifierKernel ε w) := by ring
  rw [hconv]
  calc |∫ w : ℝ, mollifierKernel ε w * (v (x - w) - v x)|
      ≤ ∫ w : ℝ, |mollifierKernel ε w * (v (x - w) - v x)| := abs_integral_le_integral_abs
    _ ≤ ∫ w : ℝ, (η * mollifierKernel ε w + (2 * M / r) * (|w| * mollifierKernel ε w)) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hdom (.of_forall hpt)
    _ = η * (∫ w : ℝ, mollifierKernel ε w) +
          (2 * M / r) * (∫ w : ℝ, |w| * mollifierKernel ε w) := by
          rw [integral_add ((integrable_mollifierKernel hε).const_mul η)
              ((integrable_abs_mul_mollifierKernel hε).const_mul (2 * M / r)),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ η * 1 + (2 * M / r) * ε := by
          rw [integral_mollifierKernel hε]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (integral_mollifierKernel_abs_le hε) (by positivity))
    _ = η + (2 * M / r) * ε := by ring

private lemma exists_single_bounded_lipschitz_approx {z₀ : C(ℝ, ℝ)} {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hz₀ : ∀ x : ℝ, |z₀ x| ≤ C * Real.exp (κ * |x|))
    (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x) (n : ℕ) :
    ∃ u : C(ℝ, ℝ),
      (∀ x : ℝ, 0 ≤ u x) ∧
      (∃ M ≥ (0 : ℝ), ∀ x : ℝ, u x ≤ M) ∧
      (∃ L ≥ (0 : ℝ), ∀ x y : ℝ, |u x - u y| ≤ L * |x - y|) ∧
      (∀ x : ℝ, |u x - z₀ x| ≤
        (1 / ((n : ℝ) + 1) + C * Real.exp (-((n : ℝ) + 1))) * Real.exp ((κ + 1) * |x|)) := by
  let R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let v : C(ℝ, ℝ) := ⟨fun x ↦ z₀ x * trapezoidBump 0 (R + 1) 1 x,
    z₀.continuous.mul (trapezoidBump 0 (R + 1) 1).continuous⟩
  have hv_nn : ∀ x : ℝ, 0 ≤ v x := fun x ↦
    mul_nonneg (hz₀_nn x) (trapezoidBump_nonneg 0 (R + 1) 1 x)
  have hv_le_z₀ : ∀ x : ℝ, v x ≤ z₀ x := fun x ↦
    mul_le_of_le_one_right (hz₀_nn x) (trapezoidBump_le_one 0 (R + 1) 1 x)
  have hv_zero_out : ∀ x : ℝ, R + 1 ≤ |x| → v x = 0 := fun x hx ↦ by
    change z₀ x * trapezoidBump 0 (R + 1) 1 x = 0
    rw [trapezoidBump_eq_zero_of_abs_ge (by simpa using hx), mul_zero]
  have hv_eq_in : ∀ x : ℝ, |x| ≤ R → v x = z₀ x := fun x hx ↦ by
    change z₀ x * trapezoidBump 0 (R + 1) 1 x = z₀ x
    rw [trapezoidBump_eq_one_of_abs_le zero_lt_one (by simpa using hx), mul_one]
  let M : ℝ := C * Real.exp (κ * (R + 1))
  have hM_nn : 0 ≤ M := by positivity
  have hv_le_M : ∀ x : ℝ, v x ≤ M := fun x ↦ by
    by_cases hx : |x| ≤ R + 1
    · exact (hv_le_z₀ x).trans ((le_abs_self _).trans ((hz₀ x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hκ)) hC)))
    · rw [hv_zero_out x (le_of_not_ge hx)]; exact hM_nn
  have hv_supp : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun x hx ↦ ?_
    by_contra hnot
    exact hx (hv_zero_out x (not_le.mp (by rwa [mem_Icc, ← abs_le] at hnot)).le)
  let η : ℝ := 1 / (2 * R)
  have hη : 0 < η := by positivity
  obtain ⟨r, hr_pos, hr_uc⟩ :=
    Metric.uniformContinuous_iff.mp (hv_supp.uniformContinuous_of_continuous v.continuous) η hη
  let ε : ℝ := η * r / (2 * M + 1)
  have hε : 0 < ε := by positivity
  let f : ℝ → ℝ := fun x ↦ ∫ y : ℝ, mollifierKernel ε (x - y) * v y
  obtain ⟨L, hL_nn, hf_lip⟩ :=
    mollify_lipschitz hε (by positivity : 0 ≤ R + 1) hM_nn hv_nn hv_le_M hv_zero_out
  have hf_cont : Continuous f := by
    refine Metric.continuous_iff.mpr fun x δ hδ ↦ ⟨δ / (L + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |f y - f x| ≤ L * |y - x| := hf_lip y x
      _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  refine ⟨⟨f, hf_cont⟩, ?_, ⟨M, hM_nn, ?_⟩, ⟨L, hL_nn, hf_lip⟩, ?_⟩
  · intro x
    exact integral_nonneg fun y ↦ mul_nonneg (mollifierKernel_nonneg _ _) (hv_nn y)
  · intro x
    have hk := (integrable_mollifierKernel hε).comp_sub_left x
    calc f x ≤ ∫ y : ℝ, mollifierKernel ε (x - y) * M :=
          integral_mono (mollify_integrable hε hv_nn hv_le_M x) (hk.mul_const M) fun y ↦
            mul_le_mul_of_nonneg_left (hv_le_M y) (mollifierKernel_nonneg _ _)
      _ = (∫ y : ℝ, mollifierKernel ε (x - y)) * M := MeasureTheory.integral_mul_const M _
      _ = M := by
          rw [integral_sub_left_eq_self (mollifierKernel ε) volume x,
            integral_mollifierKernel hε, one_mul]
  · intro x
    have h2M_eps : (2 * M / r) * ε ≤ η := by
      dsimp only [ε]
      have heq : (2 * M / r) * (η * r / (2 * M + 1)) = (2 * M / (2 * M + 1)) * η := by
        field_simp [hr_pos.ne']
      rw [heq]
      exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).mpr (by linarith))
    have hfv_err : |f x - v x| ≤ 1 / R := by
      have herr := mollify_error_le hε hM_nn hη hr_pos hv_nn hv_le_M hr_uc x
      have h2η : η + η = 1 / R := by dsimp only [η]; field_simp; ring
      linarith
    have hvz_err : |v x - z₀ x| ≤ C * Real.exp (-R) * Real.exp ((κ + 1) * |x|) := by
      by_cases hx : |x| ≤ R
      · rw [hv_eq_in x hx, sub_self, abs_zero]; positivity
      · have hgt : R ≤ |x| := le_of_not_ge hx
        have hsub : |v x - z₀ x| ≤ z₀ x :=
          abs_le.mpr ⟨by linarith [hv_nn x], by linarith [hv_le_z₀ x, hz₀_nn x]⟩
        calc |v x - z₀ x| ≤ z₀ x := hsub
          _ ≤ |z₀ x| := le_abs_self _
          _ ≤ C * Real.exp (κ * |x|) := hz₀ x
          _ = C * Real.exp (-|x|) * Real.exp ((κ + 1) * |x|) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C * Real.exp (-R) * Real.exp ((κ + 1) * |x|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC)
                (Real.exp_pos _).le
    have hexp_ge_one : (1 : ℝ) ≤ Real.exp ((κ + 1) * |x|) := Real.one_le_exp (by positivity)
    calc |f x - z₀ x| ≤ |f x - v x| + |v x - z₀ x| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (f x - v x) (v x - z₀ x)
      _ ≤ (1 / R) * Real.exp ((κ + 1) * |x|) + C * Real.exp (-R) * Real.exp ((κ + 1) * |x|) :=
          add_le_add (hfv_err.trans (le_mul_of_one_le_right (by positivity) hexp_ge_one)) hvz_err
      _ = (1 / ((n : ℝ) + 1) + C * Real.exp (-((n : ℝ) + 1))) * Real.exp ((κ + 1) * |x|) := by
          dsimp only [R]; ring

/-- Any nonnegative continuous initial datum $z_0 \in C(\mathbb{R})$ with sub-exponential growth
can be approximated in exponentially weighted uniform norm by a sequence of nonnegative, bounded,
globally Lipschitz continuous functions $u_n \in C(\mathbb{R})$. -/
theorem exists_bounded_lipschitz_approx_of_hasSubexpGrowth
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x) :
    ∃ κ ≥ (0 : ℝ), ∃ u : ℕ → C(ℝ, ℝ), ∃ δ : ℕ → ℝ,
      Tendsto δ atTop (𝓝 0) ∧
      ∀ n : ℕ,
        (∀ x : ℝ, 0 ≤ u n x) ∧
        (∃ M ≥ (0 : ℝ), ∀ x : ℝ, u n x ≤ M) ∧
        (∃ L ≥ (0 : ℝ), ∀ x y : ℝ, |u n x - u n y| ≤ L * |x - y|) ∧
        (∀ x : ℝ, |u n x - z₀ x| ≤ δ n * Real.exp ((κ + 1) * |x|)) := by
  obtain ⟨C, hC, κ, hκ, hbound⟩ := (hasSubexpGrowth_iff z₀).mp hz₀
  have hsingle := fun n : ℕ ↦
    exists_single_bounded_lipschitz_approx hC hκ hbound hz₀_nn n
  choose u hu_nn hu_bdd hu_lip hu_err using hsingle
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) + C * Real.exp (-((n : ℝ) + 1))
  refine ⟨κ, hκ, u, δ, ?_, fun n ↦ ⟨hu_nn n, hu_bdd n, hu_lip n, hu_err n⟩⟩
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ C * Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa only [mul_zero] using hexp.const_mul C
  simpa only [δ, add_zero] using h1.add h2

end BoundedLipschitzApprox

/-! ### Parabolic-Rescaled Narrow-Wedge Spatial Increment Energy -/

section NarrowWedgeRescaledEnergy

private lemma lineHeatKernel_parabolic_rescale {α t₁ u : ℝ} (hα : 0 < α) (ht₁ : 0 < t₁)
    (hu : 0 < u) (w : ℝ) :
    lineHeatKernel α (t₁ * u) (Real.sqrt (α * t₁) * w) =
      (Real.sqrt (α * t₁))⁻¹ * lineHeatKernel 1 u w := by
  set σ : ℝ := Real.sqrt (α * t₁)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα ht₁)
  have hσ_sq : σ ^ 2 = α * t₁ := Real.sq_sqrt (mul_pos hα ht₁).le
  rw [lineHeatKernel_of_pos hα (mul_pos ht₁ hu), lineHeatKernel_of_pos zero_lt_one hu]
  have hpre : (2 * Real.pi * α * (t₁ * u)) ^ (-(1 / 2 : ℝ)) =
      σ⁻¹ * (2 * Real.pi * 1 * u) ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 * Real.pi * α * (t₁ * u) = (α * t₁) * (2 * Real.pi * 1 * u) by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
  have hexp : -((σ * w) ^ 2) / (2 * α * (t₁ * u)) = -(w ^ 2) / (2 * 1 * u) := by
    rw [mul_pow, hσ_sq]
    have hne : α * t₁ ≠ 0 := by positivity
    field_simp
  rw [hpre, hexp, mul_assoc]

/-- Parabolic-rescaled narrow-wedge spatial increment energy bound: there exists a universal
constant $C_0 > 0$ such that for all $\alpha > 0$, $t_1 > 0$, and
$|x|, |x'| \le \sqrt{\alpha t_1}$,
$\int_{(0, t_1]} \int_{\mathbb{R}} (G_\alpha(t_1 - s, x - y) - G_\alpha(t_1 - s, x' - y))^2
G_\alpha(s, y)^2\,\mathrm{d}y\,\mathrm{d}s \le
C_0 \alpha^{-3/2} t_1^{-1/2} (|x - x'| / \sqrt{\alpha t_1})$. -/
theorem exists_narrowWedge_spatial_increment_energy_bound :
    ∃ C₀ > (0 : ℝ), ∀ {α t₁ : ℝ}, 0 < α → 0 < t₁ → ∀ {x x' : ℝ},
      |x| ≤ Real.sqrt (α * t₁) → |x'| ≤ Real.sqrt (α * t₁) →
      ∫ s in Ioc (0 : ℝ) t₁, ∫ y : ℝ,
        (lineHeatKernel α (t₁ - s) (x - y) - lineHeatKernel α (t₁ - s) (x' - y)) ^ 2 *
          lineHeatKernel α s y ^ 2 ≤
        C₀ * α ^ (-(3 / 2 : ℝ)) * t₁ ^ (-(1 / 2 : ℝ)) * (|x - x'| / Real.sqrt (α * t₁)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_narrowWedge_green_space_increment_bound (α := 1) (ε := 1) (T := 1) (R := 1)
      zero_lt_one zero_lt_one zero_le_one
  refine ⟨C₀, hC₀_pos, fun {α t₁} hα ht₁ {x x'} hx hx' ↦ ?_⟩
  set σ : ℝ := Real.sqrt (α * t₁)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα ht₁)
  let ξ : ℝ := x / σ
  let ξ' : ℝ := x' / σ
  have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le]; dsimp only [ξ]
    rw [abs_div, abs_of_pos hσ_pos]; exact (div_le_one hσ_pos).mpr hx
  have hξ'_mem : ξ' ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le]; dsimp only [ξ']
    rw [abs_div, abs_of_pos hσ_pos]; exact (div_le_one hσ_pos).mpr hx'
  have hinner : ∀ u ∈ Ioo (0 : ℝ) 1,
      (∫ y : ℝ,
        (lineHeatKernel α (t₁ - t₁ * u) (x - y) - lineHeatKernel α (t₁ - t₁ * u) (x' - y)) ^ 2 *
          lineHeatKernel α (t₁ * u) y ^ 2) =
      σ⁻¹ ^ 3 * ∫ z : ℝ,
        (lineHeatKernel 1 (1 - u) (ξ - z) - lineHeatKernel 1 (1 - u) (ξ' - z)) ^ 2 *
          lineHeatKernel 1 u z ^ 2 := by
    intro u hu
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    let g : ℝ → ℝ := fun y ↦
      (lineHeatKernel α (t₁ - t₁ * u) (x - y) - lineHeatKernel α (t₁ - t₁ * u) (x' - y)) ^ 2 *
        lineHeatKernel α (t₁ * u) y ^ 2
    have hcov := Measure.integral_comp_mul_left g σ
    rw [abs_inv, abs_of_pos hσ_pos, smul_eq_mul] at hcov
    have hmul : ∫ y : ℝ, g y = σ * ∫ z : ℝ, g (σ * z) := by
      rw [hcov, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
    have hpt : ∀ z : ℝ, g (σ * z) = σ⁻¹ ^ 4 *
        ((lineHeatKernel 1 (1 - u) (ξ - z) - lineHeatKernel 1 (1 - u) (ξ' - z)) ^ 2 *
          lineHeatKernel 1 u z ^ 2) := fun z ↦ by
      dsimp only [g]
      have hx_eq : x - σ * z = σ * (ξ - z) := by dsimp only [ξ]; field_simp [hσ_pos.ne']
      have hx'_eq : x' - σ * z = σ * (ξ' - z) := by dsimp only [ξ']; field_simp [hσ_pos.ne']
      rw [show t₁ - t₁ * u = t₁ * (1 - u) by ring, hx_eq, hx'_eq,
        lineHeatKernel_parabolic_rescale hα ht₁ hu1 (ξ - z),
        lineHeatKernel_parabolic_rescale hα ht₁ hu1 (ξ' - z),
        lineHeatKernel_parabolic_rescale hα ht₁ hu.1 z]
      ring
    rw [show (∫ y : ℝ, (lineHeatKernel α (t₁ - t₁ * u) (x - y) -
        lineHeatKernel α (t₁ - t₁ * u) (x' - y)) ^ 2 * lineHeatKernel α (t₁ * u) y ^ 2) =
      ∫ y : ℝ, g y from rfl, hmul,
      integral_congr_ae (.of_forall hpt), MeasureTheory.integral_const_mul, ← mul_assoc]
    congr 1
    field_simp [hσ_pos.ne']
  let F : ℝ → ℝ := fun s ↦ ∫ y : ℝ,
    (lineHeatKernel α (t₁ - s) (x - y) - lineHeatKernel α (t₁ - s) (x' - y)) ^ 2 *
      lineHeatKernel α s y ^ 2
  have houter : ∫ s in Ioc (0 : ℝ) t₁, F s =
      (t₁ * σ⁻¹ ^ 3) * ∫ u in Ioc (0 : ℝ) 1, ∫ z : ℝ,
        (lineHeatKernel 1 (1 - u) (ξ - z) - lineHeatKernel 1 (1 - u) (ξ' - z)) ^ 2 *
          lineHeatKernel 1 u z ^ 2 := by
    have hcov := intervalIntegral.integral_comp_mul_left F (a := 0) (b := 1) (c := t₁) ht₁.ne'
    rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le ht₁.le] at hcov
    have hmul : ∫ s in Ioc (0 : ℝ) t₁, F s = t₁ * ∫ u in Ioc (0 : ℝ) 1, F (t₁ * u) := by
      rw [hcov, ← mul_assoc, mul_inv_cancel₀ ht₁.ne', one_mul]
    rw [hmul, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hinner,
      MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← mul_assoc]
  have hscale : t₁ * σ⁻¹ ^ 3 = α ^ (-(3 / 2 : ℝ)) * t₁ ^ (-(1 / 2 : ℝ)) := by
    have hσ3 : σ⁻¹ ^ 3 = (α * t₁) ^ (-(3 / 2 : ℝ)) := by
      rw [show σ = (α * t₁) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (α * t₁),
        ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    rw [hσ3, Real.mul_rpow hα.le ht₁.le]
    have ht : t₁ * t₁ ^ (-(3 / 2 : ℝ)) = t₁ ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one t₁]
      rw [← Real.rpow_add ht₁]
      congr 1; norm_num
    calc t₁ * (α ^ (-(3 / 2 : ℝ)) * t₁ ^ (-(3 / 2 : ℝ)))
        = α ^ (-(3 / 2 : ℝ)) * (t₁ * t₁ ^ (-(3 / 2 : ℝ))) := by ring
      _ = α ^ (-(3 / 2 : ℝ)) * t₁ ^ (-(1 / 2 : ℝ)) := by rw [ht]
  have hunit := (hC₀ 1 ⟨le_rfl, le_rfl⟩ ξ hξ_mem ξ' hξ'_mem).2
  have hξ_diff : |ξ - ξ'| = |x - x'| / σ := by
    dsimp only [ξ, ξ']
    rw [← sub_div, abs_div, abs_of_pos hσ_pos]
  rw [hξ_diff] at hunit
  change ∫ s in Ioc (0 : ℝ) t₁, F s ≤ _
  rw [houter, hscale]
  calc α ^ (-(3 / 2 : ℝ)) * t₁ ^ (-(1 / 2 : ℝ)) *
        ∫ u in Ioc (0 : ℝ) 1, ∫ z : ℝ,
          (lineHeatKernel 1 (1 - u) (ξ - z) - lineHeatKernel 1 (1 - u) (ξ' - z)) ^ 2 *
            lineHeatKernel 1 u z ^ 2
      ≤ α ^ (-(3 / 2 : ℝ)) * t₁ ^ (-(1 / 2 : ℝ)) * (C₀ * (|x - x'| / σ)) :=
        mul_le_mul_of_nonneg_left hunit (by positivity)
    _ = C₀ * α ^ (-(3 / 2 : ℝ)) * t₁ ^ (-(1 / 2 : ℝ)) * (|x - x'| / Real.sqrt (α * t₁)) := by
        ring

end NarrowWedgeRescaledEnergy

end ProbabilityTheory.SheCore
