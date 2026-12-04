module

public import PaperLib.Analysis.DelayDifferential.FractionalVariationConstants
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Two-Delay Fractional Quasipolynomials and Diagonal-Dominance Lyapunov Stability

Develops the two-delay spectral quasipolynomial, perturbed two-delay vector fields, uniform
higher-order causal smallness, equilibrium Lyapunov and asymptotic stability predicates, and
global linear / local nonlinear diagonal-dominance asymptotic stability for scalar two-delay Caputo
fractional differential equations of order $\alpha \in (0, 1]$.

## Main declarations

* `FractionalDelayDifferential.twoDelayCharPoly`,
  `FractionalDelayDifferential.twoDelayCharPoly_ne_zero_of_diagDom`: two-delay characteristic
  quasipolynomial and diagonal-dominance root exclusion.
* `FractionalDelayDifferential.twoDelayPerturbedField`,
  `FractionalDelayDifferential.IsHigherOrderCausalSmall`: perturbed two-delay vector fields and
  uniform higher-order smallness.
* `FractionalDelayDifferential.IsFracEquilibriumLyapunovStable`,
  `FractionalDelayDifferential.IsFracEquilibriumAsympStable`,
  `FractionalDelayDifferential.IsFracEquilibriumGloballyAsympStable`: equilibrium stability.
* `FractionalDelayDifferential.exists_isGlobalFracDelaySol_bound_and_tendsto_of_diagDom`,
  `FractionalDelayDifferential.isGloballyAsympStable_of_diagDom`,
  `FractionalDelayDifferential.isFracEquilibriumAsympStable_of_diagDom`: diagonal-dominance
  asymptotic stability.
-/

public section

namespace FractionalDelayDifferential

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### 1. Two-Delay Characteristic Quasipolynomial -/

section TwoDelayCharPoly

/-- Characteristic quasipolynomial $\Delta(z) = z^\alpha - c_0 - c_1 \mathrm{e}^{-z\tau_1} -
c_2 \mathrm{e}^{-z\tau_2}$. -/
noncomputable def twoDelayCharPoly (α c₀ c₁ c₂ τ₁ τ₂ : ℝ) (z : ℂ) : ℂ :=
  z ^ (α : ℂ) - (c₀ : ℂ) - (c₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) -
    (c₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ))

/-- Definitional unfolding of `twoDelayCharPoly`. -/
theorem twoDelayCharPoly_def (α c₀ c₁ c₂ τ₁ τ₂ : ℝ) :
    twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ = fun z : ℂ ↦ z ^ (α : ℂ) - (c₀ : ℂ) -
      (c₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) - (c₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ)) := by rfl

/-- Pointwise evaluation of `twoDelayCharPoly`. -/
@[simp, grind =]
theorem twoDelayCharPoly_apply (α c₀ c₁ c₂ τ₁ τ₂ : ℝ) (z : ℂ) :
    twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ z = z ^ (α : ℂ) - (c₀ : ℂ) -
      (c₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) - (c₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ)) := by rfl

/-- Evaluation of `twoDelayCharPoly` at $z = 0$ for $\alpha > 0$. -/
theorem twoDelayCharPoly_zero {α c₀ c₁ c₂ τ₁ τ₂ : ℝ} (hα : 0 < α) :
    twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ 0 = -((c₀ + c₁ + c₂ : ℝ) : ℂ) := by
  simp [twoDelayCharPoly_apply, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα.ne')]; ring

/-- Conjugate symmetry $\Delta(\bar{z}) = \overline{\Delta(z)}$ on $\mathrm{Re}(z) \ge 0$. -/
theorem twoDelayCharPoly_conj {α c₀ c₁ c₂ τ₁ τ₂ : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 ≤ z.re) :
    twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ (star z) = star (twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ z) := by
  rcases eq_or_ne z 0 with rfl | _
  · rw [star_zero, twoDelayCharPoly_zero hα, Complex.star_def, map_neg, Complex.conj_ofReal]
  · rw [twoDelayCharPoly_apply, twoDelayCharPoly_apply]
    have hpow : (star z) ^ (α : ℂ) = star (z ^ (α : ℂ)) := by
      simpa using Complex.conj_cpow z (α : ℂ) (Complex.arg_lt_pi_iff.mpr (Or.inl hz)).ne
    rw [Complex.star_def, map_sub, map_sub, map_sub, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj, map_mul,
      map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def, hpow]

/-- `twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂` is holomorphic on $\{\mathrm{Re}(z) > 0\}$. -/
theorem analyticOnNhd_twoDelayCharPoly (α c₀ c₁ c₂ τ₁ τ₂ : ℝ) :
    AnalyticOnNhd ℂ (twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂) {z : ℂ | 0 < z.re} := fun _ hz ↦
  (((analyticAt_id.cpow analyticAt_const (Or.inl hz)).sub analyticAt_const).sub
    (analyticAt_const.mul (analyticAt_id.neg.mul analyticAt_const).cexp)).sub
    (analyticAt_const.mul (analyticAt_id.neg.mul analyticAt_const).cexp)

/-- `twoDelayCharPoly` is continuous on $\{\mathrm{Re}(z) \ge 0\}$ for $\alpha > 0$. -/
theorem continuousOn_twoDelayCharPoly {α c₀ c₁ c₂ τ₁ τ₂ : ℝ} (hα : 0 < α) :
    ContinuousOn (twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂) {z : ℂ | 0 ≤ z.re} := fun z hz ↦
  ((((Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz) (by simpa using hα)).sub
    continuousAt_const).sub (by fun_prop : ContinuousAt (fun w : ℂ ↦
      (c₁ : ℂ) * Complex.exp (-w * (τ₁ : ℂ))) z)).sub
    (by fun_prop : ContinuousAt (fun w : ℂ ↦
      (c₂ : ℂ) * Complex.exp (-w * (τ₂ : ℂ))) z)).continuousWithinAt

/-- Complex derivative of `twoDelayCharPoly` on the slit plane. -/
theorem hasDerivAt_twoDelayCharPoly_of_slitPlane {α c₀ c₁ c₂ τ₁ τ₂ : ℝ} {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂)
      ((α : ℂ) * z ^ ((α - 1 : ℝ) : ℂ) + (c₁ * τ₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) +
        (c₂ * τ₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ))) z := by
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (α : ℂ)) ((α : ℂ) * z ^ ((α - 1 : ℝ) : ℂ)) z := by
    simpa [Complex.ofReal_sub] using
      (Complex.hasStrictDerivAt_cpow_const (c := (α : ℂ)) hz).hasDerivAt
  have hexp : ∀ c τ : ℝ, HasDerivAt (fun w : ℂ ↦ (c : ℂ) * Complex.exp (-w * (τ : ℂ)))
      (-(c * τ : ℂ) * Complex.exp (-z * (τ : ℂ))) z := fun c τ ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (τ : ℂ)
    convert (h1.cexp).const_mul (c : ℂ) using 1; ring
  convert ((hpow.sub (hasDerivAt_const z (c₀ : ℂ))).sub (hexp c₁ τ₁)).sub (hexp c₂ τ₂) using 1
  · ext w; simp [twoDelayCharPoly_apply, neg_mul]
  · ring

/-- Complex derivative of `twoDelayCharPoly` on $\{\mathrm{Re}(z) > 0\}$. -/
theorem hasDerivAt_twoDelayCharPoly {α c₀ c₁ c₂ τ₁ τ₂ : ℝ} {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂)
      ((α : ℂ) * z ^ ((α - 1 : ℝ) : ℂ) + (c₁ * τ₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) +
        (c₂ * τ₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ))) z :=
  hasDerivAt_twoDelayCharPoly_of_slitPlane (Or.inl hz)

private lemma re_cpow_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (z ^ (α : ℂ)).re := by
  rw [Complex.cpow_ofReal_re]
  refine mul_nonneg (Real.rpow_nonneg (norm_nonneg z) α)
    (Real.cos_nonneg_of_mem_Icc <| abs_le.mp ?_)
  rw [abs_mul, abs_of_pos hα0]
  exact (mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi_div_two_iff.mpr hz) hα0.le).trans
    (by nlinarith [Real.pi_pos])

private lemma norm_exp_neg_mul_ofReal_le_one {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]; nlinarith

/-- Under diagonal dominance $|c_1| + |c_2| < -c_0$, `twoDelayCharPoly` has no roots in
$\mathrm{Re}(z) \ge 0$. -/
theorem twoDelayCharPoly_ne_zero_of_diagDom {α c₀ c₁ c₂ τ₁ τ₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hdom : |c₁| + |c₂| < -c₀) {z : ℂ} (hz : 0 ≤ z.re) :
    twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ z ≠ 0 := by
  intro hzero
  have heq : z ^ (α : ℂ) - (c₀ : ℂ) =
      (c₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) + (c₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ)) := by
    rw [twoDelayCharPoly_apply] at hzero; linear_combination hzero
  have hlow : -c₀ ≤ ‖z ^ (α : ℂ) - (c₀ : ℂ)‖ :=
    (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [re_cpow_nonneg hα0 hα1 hz] :
      -c₀ ≤ (z ^ (α : ℂ) - (c₀ : ℂ)).re).trans (Complex.re_le_norm _)
  have h1 := norm_exp_neg_mul_ofReal_le_one hτ₁ hz
  have h2 := norm_exp_neg_mul_ofReal_le_one hτ₂ hz
  have hupp : ‖(c₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) +
      (c₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ))‖ ≤ |c₁| + |c₂| :=
    (norm_add_le _ _).trans <| by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]; nlinarith [abs_nonneg c₁, abs_nonneg c₂]
  rw [heq] at hlow; linarith

end TwoDelayCharPoly

/-! ### 2. Perturbed Two-Delay Field and Higher-Order Causal Smallness -/

section PerturbedField

private lemma continuousOn_delay_comp {τ r T : ℝ} {x : ℝ → ℝ}
    (hτ₀ : 0 ≤ τ) (hτr : τ ≤ r) (hx : ContinuousOn x (Icc (-r) T)) :
    ContinuousOn (fun t : ℝ ↦ x (t - τ)) (Icc 0 T) :=
  hx.comp (continuousOn_id.sub continuousOn_const) fun _ ht ↦
    ⟨by change -r ≤ _ - τ; linarith [ht.1], by change _ - τ ≤ T; linarith [ht.2]⟩

private lemma isLocallyLipschitzCausalField_zero (r : ℝ) :
    IsLocallyLipschitzCausalField r (fun (_ : ℝ) (_ : ℝ → ℝ) ↦ (0 : ℝ)) :=
  (isLocallyLipschitzCausalField_iff _ _).mpr ⟨(isContinuousCausalField_iff _ _).mpr
    ⟨(isCausalField_iff _ _).mpr fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ continuousOn_const⟩,
    fun _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩⟩

private lemma isLocallyLipschitzCausalField_const_mul {r : ℝ} (c : ℝ)
    {g : ℝ → (ℝ → ℝ) → ℝ} (hg : IsLocallyLipschitzCausalField r g) :
    IsLocallyLipschitzCausalField r (fun t x ↦ c * g t x) := by
  refine (isLocallyLipschitzCausalField_iff _ _).mpr ⟨(isContinuousCausalField_iff _ _).mpr
    ⟨(isCausalField_iff _ _).mpr fun t ht x y hxy ↦
        congrArg (c * ·) (hg.isContinuousCausalField.isCausalField.congr ht hxy),
      fun T x hT hx ↦ continuousOn_const.mul (hg.isContinuousCausalField.continuousOn hT hx)⟩,
    fun T hT R hR ↦ ?_⟩
  obtain ⟨L, hL, hlip⟩ := hg.lipschitzOn hT hR
  refine ⟨|c| * L, mul_nonneg (abs_nonneg c) hL, fun t ht x y hx hy hxR hyR d hd hxy ↦ ?_⟩
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using hlip t ht x y hx hy hxR hyR d hd hxy) (abs_nonneg c)

private lemma isLocallyLipschitzCausalField_add {r : ℝ} {g₁ g₂ : ℝ → (ℝ → ℝ) → ℝ}
    (hg₁ : IsLocallyLipschitzCausalField r g₁) (hg₂ : IsLocallyLipschitzCausalField r g₂) :
    IsLocallyLipschitzCausalField r (fun t x ↦ g₁ t x + g₂ t x) := by
  refine (isLocallyLipschitzCausalField_iff _ _).mpr ⟨(isContinuousCausalField_iff _ _).mpr
    ⟨(isCausalField_iff _ _).mpr fun t ht x y hxy ↦ by
        rw [hg₁.isContinuousCausalField.isCausalField.congr ht hxy,
          hg₂.isContinuousCausalField.isCausalField.congr ht hxy],
      fun T x hT hx ↦ (hg₁.isContinuousCausalField.continuousOn hT hx).add
        (hg₂.isContinuousCausalField.continuousOn hT hx)⟩,
    fun T hT R hR ↦ ?_⟩
  obtain ⟨L₁, hL₁, hlip₁⟩ := hg₁.lipschitzOn hT hR
  obtain ⟨L₂, hL₂, hlip₂⟩ := hg₂.lipschitzOn hT hR
  refine ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun t ht x y hx hy hxR hyR d hd hxy ↦ ?_⟩
  calc ‖(g₁ t x + g₂ t x) - (g₁ t y + g₂ t y)‖
      = ‖(g₁ t x - g₁ t y) + (g₂ t x - g₂ t y)‖ := by congr 1; ring
    _ ≤ ‖g₁ t x - g₁ t y‖ + ‖g₂ t x - g₂ t y‖ := norm_add_le _ _
    _ ≤ (L₁ + L₂) * d := by
        linarith [hlip₁ t ht x y hx hy hxR hyR d hd hxy, hlip₂ t ht x y hx hy hxR hyR d hd hxy]

/-- Scalar two-delay linear vector field perturbed by a causal functional $g$. -/
def twoDelayPerturbedField (c₀ c₁ c₂ τ₁ τ₂ : ℝ) (g : ℝ → (ℝ → ℝ) → ℝ)
    (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  c₀ * x t + c₁ * x (t - τ₁) + c₂ * x (t - τ₂) + g t x

/-- Definitional unfolding of `twoDelayPerturbedField`. -/
lemma twoDelayPerturbedField_def (c₀ c₁ c₂ τ₁ τ₂ : ℝ) (g : ℝ → (ℝ → ℝ) → ℝ) :
    twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g =
      fun t x ↦ c₀ * x t + c₁ * x (t - τ₁) + c₂ * x (t - τ₂) + g t x := by rfl

/-- Pointwise evaluation of `twoDelayPerturbedField`. -/
@[simp, grind =]
theorem twoDelayPerturbedField_apply (c₀ c₁ c₂ τ₁ τ₂ : ℝ) (g : ℝ → (ℝ → ℝ) → ℝ)
    (t : ℝ) (x : ℝ → ℝ) :
    twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g t x =
      c₀ * x t + c₁ * x (t - τ₁) + c₂ * x (t - τ₂) + g t x := by rfl

/-- When $0 \le \tau_1, \tau_2 \le r$, the linear two-delay field is globally Lipschitz causal. -/
theorem isGloballyLipschitzCausalField_twoDelayLinear {c₀ c₁ c₂ τ₁ τ₂ r : ℝ}
    (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r) :
    IsGloballyLipschitzCausalField r (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ (fun _ _ ↦ 0)) := by
  have hr : 0 ≤ r := hτ₁₀.trans hτ₁r
  refine (isGloballyLipschitzCausalField_iff _ _).mpr ⟨(isContinuousCausalField_iff _ _).mpr
    ⟨(isCausalField_iff _ _).mpr fun t ht x y hxy ↦ ?_, fun T x _ hx ↦ ?_⟩,
    |c₀| + |c₁| + |c₂|, by positivity, fun t ht x y d _ hxy ↦ ?_⟩
  · simp only [twoDelayPerturbedField_apply, add_zero]
    rw [hxy ⟨by linarith, le_rfl⟩, hxy ⟨by linarith, by linarith⟩, hxy ⟨by linarith, by linarith⟩]
  · exact ((((continuousOn_const (c := c₀)).mul
      (hx.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr)))).add
      ((continuousOn_const (c := c₁)).mul (continuousOn_delay_comp hτ₁₀ hτ₁r hx))).add
      ((continuousOn_const (c := c₂)).mul (continuousOn_delay_comp hτ₂₀ hτ₂r hx))).congr
      fun _ _ ↦ by simp [twoDelayPerturbedField_apply, sub_eq_neg_add]
  · simp only [twoDelayPerturbedField_apply, add_zero, Real.norm_eq_abs]
    have h0 : |x t - y t| ≤ d := by simpa using hxy t ⟨by linarith, le_rfl⟩
    have h1 : |x (t - τ₁) - y (t - τ₁)| ≤ d := by
      simpa using hxy (t - τ₁) ⟨by linarith, by linarith⟩
    have h2 : |x (t - τ₂) - y (t - τ₂)| ≤ d := by
      simpa using hxy (t - τ₂) ⟨by linarith, by linarith⟩
    have ha := abs_add_le (c₀ * (x t - y t) + c₁ * (x (t - τ₁) - y (t - τ₁)))
      (c₂ * (x (t - τ₂) - y (t - τ₂)))
    have hb := abs_add_le (c₀ * (x t - y t)) (c₁ * (x (t - τ₁) - y (t - τ₁)))
    simp only [abs_mul] at ha hb
    rw [show (c₀ * x t + c₁ * x (t - τ₁) + c₂ * x (t - τ₂)) -
      (c₀ * y t + c₁ * y (t - τ₁) + c₂ * y (t - τ₂)) =
      c₀ * (x t - y t) + c₁ * (x (t - τ₁) - y (t - τ₁)) + c₂ * (x (t - τ₂) - y (t - τ₂)) by ring]
    nlinarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂]

/-- Adding a locally Lipschitz causal perturbation to the linear two-delay field stays locally
Lipschitz causal. -/
theorem isLocallyLipschitzCausalField_twoDelayPerturbedField
    {c₀ c₁ c₂ τ₁ τ₂ r : ℝ} {g : ℝ → (ℝ → ℝ) → ℝ}
    (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r)
    (hg : IsLocallyLipschitzCausalField r g) :
    IsLocallyLipschitzCausalField r (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g) := by
  have hsum := isLocallyLipschitzCausalField_add
    (isGloballyLipschitzCausalField_twoDelayLinear (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
      hτ₁₀ hτ₁r hτ₂₀ hτ₂r).isLocallyLipschitzCausalField hg
  have heq : (fun t x ↦ twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ (fun _ _ ↦ 0) t x + g t x) =
      twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g := by ext t x; simp [twoDelayPerturbedField_apply]
  rwa [heq] at hsum

/-- Uniform higher-order smallness of a causal perturbation $g$ on $[t - r, t]$. -/
def IsHigherOrderCausalSmall (r : ℝ) (g : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsLocallyLipschitzCausalField r g ∧
    ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ) (x : ℝ → ℝ) (R : ℝ),
      0 ≤ t → 0 ≤ R → R ≤ δ → (∀ s ∈ Icc (t - r) t, |x s| ≤ R) → |g t x| ≤ ε * R

/-- Definitional unfolding of `IsHigherOrderCausalSmall`. -/
lemma isHigherOrderCausalSmall_def (r : ℝ) (g : ℝ → (ℝ → ℝ) → ℝ) :
    IsHigherOrderCausalSmall r g = (IsLocallyLipschitzCausalField r g ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ) (x : ℝ → ℝ) (R : ℝ),
        0 ≤ t → 0 ≤ R → R ≤ δ → (∀ s ∈ Icc (t - r) t, |x s| ≤ R) → |g t x| ≤ ε * R) := by rfl

/-- Logical equivalence for `IsHigherOrderCausalSmall`. -/
@[simp, grind =]
theorem isHigherOrderCausalSmall_iff (r : ℝ) (g : ℝ → (ℝ → ℝ) → ℝ) :
    IsHigherOrderCausalSmall r g ↔ IsLocallyLipschitzCausalField r g ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ) (x : ℝ → ℝ) (R : ℝ),
        0 ≤ t → 0 ≤ R → R ≤ δ → (∀ s ∈ Icc (t - r) t, |x s| ≤ R) → |g t x| ≤ ε * R := Iff.rfl

/-- Every `IsHigherOrderCausalSmall` field is locally Lipschitz causal. -/
lemma IsHigherOrderCausalSmall.isLocallyLipschitz {r : ℝ} {g : ℝ → (ℝ → ℝ) → ℝ}
    (hg : IsHigherOrderCausalSmall r g) : IsLocallyLipschitzCausalField r g := hg.1

/-- Every `IsHigherOrderCausalSmall` field vanishes at the zero trajectory for $t \ge 0$. -/
theorem IsHigherOrderCausalSmall.apply_zero {r : ℝ} {g : ℝ → (ℝ → ℝ) → ℝ}
    (hg : IsHigherOrderCausalSmall r g) {t : ℝ} (ht : 0 ≤ t) : g t 0 = 0 := by
  obtain ⟨δ, hδ, hsm⟩ := hg.2 1 zero_lt_one
  exact abs_nonpos_iff.mp (by simpa using hsm t 0 0 ht le_rfl hδ.le fun _ _ ↦ by simp)

/-- The identically zero perturbation satisfies `IsHigherOrderCausalSmall r`. -/
theorem isHigherOrderCausalSmall_zero (r : ℝ) : IsHigherOrderCausalSmall r (fun _ _ ↦ 0) :=
  ⟨isLocallyLipschitzCausalField_zero r,
    fun _ hε ↦ ⟨1, zero_lt_one, fun _ _ R _ hR _ _ ↦ by simp only [abs_zero]; positivity⟩⟩

/-- Closure of `IsHigherOrderCausalSmall` under real scalar multiplication. -/
theorem IsHigherOrderCausalSmall.const_mul {r : ℝ} (c : ℝ) {g : ℝ → (ℝ → ℝ) → ℝ}
    (hg : IsHigherOrderCausalSmall r g) : IsHigherOrderCausalSmall r (fun t x ↦ c * g t x) := by
  refine ⟨isLocallyLipschitzCausalField_const_mul c hg.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsm⟩ := hg.2 (ε / (|c| + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun t x R ht hR0 hRδ hbd ↦ ?_⟩
  have hc_pos : 0 < |c| + 1 := by positivity
  calc |c * g t x| = |c| * |g t x| := abs_mul c _
    _ ≤ (|c| + 1) * ((ε / (|c| + 1)) * R) :=
        mul_le_mul (by linarith) (hsm t x R ht hR0 hRδ hbd) (abs_nonneg _) hc_pos.le
    _ = ε * R := by field_simp [hc_pos.ne']

/-- Closure of `IsHigherOrderCausalSmall` under addition. -/
theorem IsHigherOrderCausalSmall.add {r : ℝ} {g₁ g₂ : ℝ → (ℝ → ℝ) → ℝ}
    (hg₁ : IsHigherOrderCausalSmall r g₁) (hg₂ : IsHigherOrderCausalSmall r g₂) :
    IsHigherOrderCausalSmall r (fun t x ↦ g₁ t x + g₂ t x) := by
  refine ⟨isLocallyLipschitzCausalField_add hg₁.1 hg₂.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsm₁⟩ := hg₁.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hsm₂⟩ := hg₂.2 (ε / 2) (half_pos hε)
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t x R ht hR0 hRδ hbd ↦
    (abs_add_le _ _).trans <| by
      linarith [hsm₁ t x R ht hR0 (hRδ.trans (min_le_left _ _)) hbd,
        hsm₂ t x R ht hR0 (hRδ.trans (min_le_right _ _)) hbd]⟩

/-- Closure of `IsHigherOrderCausalSmall` under subtraction. -/
theorem IsHigherOrderCausalSmall.sub {r : ℝ} {g₁ g₂ : ℝ → (ℝ → ℝ) → ℝ}
    (hg₁ : IsHigherOrderCausalSmall r g₁) (hg₂ : IsHigherOrderCausalSmall r g₂) :
    IsHigherOrderCausalSmall r (fun t x ↦ g₁ t x - g₂ t x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hg₁.add (hg₂.const_mul (-1))

/-- First-order Taylor remainder of a locally Lipschitz scalar map $g_0$ with $g_0(0) = 0$ and
$g_0'(0) = k$ at delay $0 \le \tau \le r$ satisfies `IsHigherOrderCausalSmall r`. -/
theorem isHigherOrderCausalSmall_delayRemainder {τ r k : ℝ} {g₀ : ℝ → ℝ}
    (hτ₀ : 0 ≤ τ) (hτr : τ ≤ r) (hg₀_zero : g₀ 0 = 0)
    (hg₀_deriv : HasDerivAt g₀ k 0) (hg₀_lip : LocallyLipschitz g₀) :
    IsHigherOrderCausalSmall r (fun t x ↦ g₀ (x (t - τ)) - k * x (t - τ)) := by
  let r₀ : ℝ → ℝ := fun u ↦ g₀ u - k * u
  have hll : IsLocallyLipschitzCausalField r (fun t x ↦ r₀ (x (t - τ))) := by
    refine (isLocallyLipschitzCausalField_iff _ _).mpr ⟨(isContinuousCausalField_iff _ _).mpr
      ⟨(isCausalField_iff _ _).mpr fun t ht x y hxy ↦ congrArg r₀ (hxy ⟨by linarith, by linarith⟩),
        fun T x _ hx ↦ (hg₀_lip.continuous.sub
          (continuous_const.mul continuous_id)).comp_continuousOn
            (continuousOn_delay_comp hτ₀ hτr hx)⟩, fun T _ R _ ↦ ?_⟩
    obtain ⟨K, hK⟩ := hg₀_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc (a := -R) (b := R))
    refine ⟨(K : ℝ) + |k|, by positivity, fun t ht x y _ _ hxR hyR d _ hxy ↦ ?_⟩
    have hmem : t - τ ∈ Icc (-r) t := ⟨by linarith [ht.1], by linarith⟩
    have hmemT : t - τ ∈ Icc (-r) T := ⟨hmem.1, hmem.2.trans ht.2⟩
    have hg_le : |g₀ (x (t - τ)) - g₀ (y (t - τ))| ≤ (K : ℝ) * |x (t - τ) - y (t - τ)| := by
      simpa [Real.dist_eq] using hK.dist_le_mul (x (t - τ))
        (abs_le.mp (by simpa using hxR _ hmemT)) (y (t - τ))
        (abs_le.mp (by simpa using hyR _ hmemT))
    have hd_le : |x (t - τ) - y (t - τ)| ≤ d := by simpa using hxy (t - τ) hmem
    have htri := abs_sub (g₀ (x (t - τ)) - g₀ (y (t - τ))) (k * (x (t - τ) - y (t - τ)))
    rw [abs_mul] at htri
    rw [Real.norm_eq_abs, show r₀ (x (t - τ)) - r₀ (y (t - τ)) =
      (g₀ (x (t - τ)) - g₀ (y (t - τ))) - k * (x (t - τ) - y (t - τ)) by dsimp only [r₀]; ring]
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) from K.2, abs_nonneg k]
  refine ⟨hll, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hg₀_deriv).bound hε)
  refine ⟨δ₁ / 2, half_pos hδ₁, fun t x R _ _ hRδ hbd ↦ ?_⟩
  have hx_le : |x (t - τ)| ≤ R := hbd (t - τ) ⟨by linarith, by linarith⟩
  have hpt := hball (by rw [Real.dist_eq, sub_zero]; linarith : dist (x (t - τ)) 0 < δ₁)
  simp only [hg₀_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hpt
  dsimp only; rw [mul_comm k]; exact hpt.trans (mul_le_mul_of_nonneg_left hx_le hε.le)

/-- Linear combinations of two delayed Taylor remainders satisfy `IsHigherOrderCausalSmall r`. -/
theorem isHigherOrderCausalSmall_twoDelayNonlinear {w₁ w₂ τ₁ τ₂ r k : ℝ} {g₀ : ℝ → ℝ}
    (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r)
    (hg₀_zero : g₀ 0 = 0) (hg₀_deriv : HasDerivAt g₀ k 0) (hg₀_lip : LocallyLipschitz g₀) :
    IsHigherOrderCausalSmall r (fun t x ↦
      w₁ * (g₀ (x (t - τ₁)) - k * x (t - τ₁)) +
        w₂ * (g₀ (x (t - τ₂)) - k * x (t - τ₂))) :=
  ((isHigherOrderCausalSmall_delayRemainder hτ₁₀ hτ₁r hg₀_zero hg₀_deriv hg₀_lip).const_mul w₁).add
    ((isHigherOrderCausalSmall_delayRemainder hτ₂₀ hτ₂r hg₀_zero hg₀_deriv hg₀_lip).const_mul w₂)

end PerturbedField

/-! ### 3. Equilibrium Stability Predicates -/

section StabilityPredicates

/-- Lyapunov stability of the zero equilibrium for a scalar Caputo fractional delay equation. -/
def IsFracEquilibriumLyapunovStable (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
    (∀ s ∈ Icc (-r) 0, |φ s| ≤ δ) →
    ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ ∀ t ≥ -r, |x t| ≤ ε

/-- Definitional unfolding of `IsFracEquilibriumLyapunovStable`. -/
lemma isFracEquilibriumLyapunovStable_def (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) :
    IsFracEquilibriumLyapunovStable α r F =
      (∀ ε > 0, ∃ δ > 0, ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
        (∀ s ∈ Icc (-r) 0, |φ s| ≤ δ) →
        ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ ∀ t ≥ -r, |x t| ≤ ε) := by rfl

/-- Logical equivalence for `IsFracEquilibriumLyapunovStable`. -/
@[simp, grind =]
theorem isFracEquilibriumLyapunovStable_iff (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) :
    IsFracEquilibriumLyapunovStable α r F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
        (∀ s ∈ Icc (-r) 0, |φ s| ≤ δ) →
        ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ ∀ t ≥ -r, |x t| ≤ ε := Iff.rfl

/-- Local asymptotic stability of the zero equilibrium. -/
def IsFracEquilibriumAsympStable (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsFracEquilibriumLyapunovStable α r F ∧
    ∃ δ₀ > 0, ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
      (∀ s ∈ Icc (-r) 0, |φ s| ≤ δ₀) →
      ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ Tendsto x atTop (𝓝 0)

/-- Definitional unfolding of `IsFracEquilibriumAsympStable`. -/
lemma isFracEquilibriumAsympStable_def (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) :
    IsFracEquilibriumAsympStable α r F = (IsFracEquilibriumLyapunovStable α r F ∧
      ∃ δ₀ > 0, ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
        (∀ s ∈ Icc (-r) 0, |φ s| ≤ δ₀) →
        ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ Tendsto x atTop (𝓝 0)) := by rfl

/-- Logical equivalence for `IsFracEquilibriumAsympStable`. -/
@[simp, grind =]
theorem isFracEquilibriumAsympStable_iff (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) :
    IsFracEquilibriumAsympStable α r F ↔ IsFracEquilibriumLyapunovStable α r F ∧
      ∃ δ₀ > 0, ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
        (∀ s ∈ Icc (-r) 0, |φ s| ≤ δ₀) →
        ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ Tendsto x atTop (𝓝 0) := Iff.rfl

/-- Local asymptotic stability implies Lyapunov stability. -/
lemma IsFracEquilibriumAsympStable.isFracEquilibriumLyapunovStable
    {α r : ℝ} {F : ℝ → (ℝ → ℝ) → ℝ} (h : IsFracEquilibriumAsympStable α r F) :
    IsFracEquilibriumLyapunovStable α r F := h.1

/-- Global asymptotic stability of the zero equilibrium. -/
def IsFracEquilibriumGloballyAsympStable (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsFracEquilibriumLyapunovStable α r F ∧
    ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
      ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ Tendsto x atTop (𝓝 0)

/-- Definitional unfolding of `IsFracEquilibriumGloballyAsympStable`. -/
lemma isFracEquilibriumGloballyAsympStable_def (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) :
    IsFracEquilibriumGloballyAsympStable α r F = (IsFracEquilibriumLyapunovStable α r F ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
        ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ Tendsto x atTop (𝓝 0)) := by rfl

/-- Logical equivalence for `IsFracEquilibriumGloballyAsympStable`. -/
@[simp, grind =]
theorem isFracEquilibriumGloballyAsympStable_iff (α r : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ) :
    IsFracEquilibriumGloballyAsympStable α r F ↔ IsFracEquilibriumLyapunovStable α r F ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) →
        ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r F φ x ∧ Tendsto x atTop (𝓝 0) := Iff.rfl

/-- Global asymptotic stability implies local asymptotic stability. -/
theorem IsFracEquilibriumGloballyAsympStable.isFracEquilibriumAsympStable
    {α r : ℝ} {F : ℝ → (ℝ → ℝ) → ℝ} (h : IsFracEquilibriumGloballyAsympStable α r F) :
    IsFracEquilibriumAsympStable α r F := ⟨h.1, 1, zero_lt_one, fun φ hφ _ ↦ h.2 φ hφ⟩

/-- Under local Lipschitz uniqueness, Lyapunov stability bounds every global solution. -/
theorem IsFracEquilibriumLyapunovStable.bound_of_isGlobalFracDelaySol
    {α r : ℝ} {F : ℝ → (ℝ → ℝ) → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r)
    (hF : IsLocallyLipschitzCausalField r F)
    (hstab : IsFracEquilibriumLyapunovStable α r F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (φ y : ℝ → ℝ), ContinuousOn φ (Icc (-r) 0) →
      (∀ s ∈ Icc (-r) 0, |φ s| ≤ δ) → IsGlobalFracDelaySol α r F φ y →
      ∀ t ≥ -r, |y t| ≤ ε := by
  obtain ⟨δ, hδ, hδ_sol⟩ := hstab ε hε
  refine ⟨δ, hδ, fun φ y hφ hφ_bd hy t ht ↦ ?_⟩
  obtain ⟨x, hx, hx_bd⟩ := hδ_sol φ hφ hφ_bd
  rw [eqOn_of_isGlobalFracDelaySol hα0 hα1 hr hF hy hx ht]; exact hx_bd t ht

/-- Under local Lipschitz uniqueness, local asymptotic stability forces decay of every global
solution with small initial history. -/
theorem IsFracEquilibriumAsympStable.tendsto_of_isGlobalFracDelaySol
    {α r : ℝ} {F : ℝ → (ℝ → ℝ) → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r)
    (hF : IsLocallyLipschitzCausalField r F) (hstab : IsFracEquilibriumAsympStable α r F) :
    ∃ δ₀ > 0, ∀ (φ y : ℝ → ℝ), ContinuousOn φ (Icc (-r) 0) →
      (∀ s ∈ Icc (-r) 0, |φ s| ≤ δ₀) → IsGlobalFracDelaySol α r F φ y →
      Tendsto y atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, hδ_sol⟩ := hstab.2
  refine ⟨δ₀, hδ₀, fun φ y hφ hφ_bd hy ↦ ?_⟩
  obtain ⟨x, hx, hx_lim⟩ := hδ_sol φ hφ hφ_bd
  have heq := eqOn_of_isGlobalFracDelaySol hα0 hα1 hr hF hy hx
  exact hx_lim.congr' (eventually_ge_atTop (-r) |>.mono fun t ht ↦ (heq ht).symm)

/-- Under local Lipschitz uniqueness, global asymptotic stability forces decay of every global
solution. -/
theorem IsFracEquilibriumGloballyAsympStable.tendsto_of_isGlobalFracDelaySol
    {α r : ℝ} {F : ℝ → (ℝ → ℝ) → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r)
    (hF : IsLocallyLipschitzCausalField r F)
    (hstab : IsFracEquilibriumGloballyAsympStable α r F)
    {φ y : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-r) 0)) (hy : IsGlobalFracDelaySol α r F φ y) :
    Tendsto y atTop (𝓝 0) := by
  obtain ⟨x, hx, hx_lim⟩ := hstab.2 φ hφ
  have heq := eqOn_of_isGlobalFracDelaySol hα0 hα1 hr hF hy hx
  exact hx_lim.congr' (eventually_ge_atTop (-r) |>.mono fun t ht ↦ (heq ht).symm)

private lemma isGlobalFracDelaySol_congr_field {α r : ℝ} {F₁ F₂ : ℝ → (ℝ → ℝ) → ℝ}
    (hF : ∀ t > 0, ∀ x : ℝ → ℝ, F₁ t x = F₂ t x) {φ x : ℝ → ℝ} :
    IsGlobalFracDelaySol α r F₁ φ x ↔ IsGlobalFracDelaySol α r F₂ φ x := by
  simp only [isGlobalFracDelaySol_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ imp_congr_right fun ht ↦ by rw [hF t ht x]

/-- Congruence of `IsFracEquilibriumLyapunovStable` under pointwise agreement on $t > 0$. -/
theorem IsFracEquilibriumLyapunovStable.congr {α r : ℝ} {F₁ F₂ : ℝ → (ℝ → ℝ) → ℝ}
    (h : IsFracEquilibriumLyapunovStable α r F₁)
    (hF : ∀ t > 0, ∀ x : ℝ → ℝ, F₁ t x = F₂ t x) :
    IsFracEquilibriumLyapunovStable α r F₂ := fun ε hε ↦ by
  obtain ⟨δ, hδ, hsol⟩ := h ε hε
  exact ⟨δ, hδ, fun φ hφ hbd ↦ let ⟨x, hx, hx_bd⟩ := hsol φ hφ hbd
    ⟨x, (isGlobalFracDelaySol_congr_field hF).mp hx, hx_bd⟩⟩

/-- Congruence of `IsFracEquilibriumAsympStable` under pointwise agreement on $t > 0$. -/
theorem IsFracEquilibriumAsympStable.congr {α r : ℝ} {F₁ F₂ : ℝ → (ℝ → ℝ) → ℝ}
    (h : IsFracEquilibriumAsympStable α r F₁)
    (hF : ∀ t > 0, ∀ x : ℝ → ℝ, F₁ t x = F₂ t x) :
    IsFracEquilibriumAsympStable α r F₂ := by
  obtain ⟨δ₀, hδ₀, hsol⟩ := h.2
  exact ⟨h.1.congr hF, δ₀, hδ₀, fun φ hφ hbd ↦ let ⟨x, hx, hx_lim⟩ := hsol φ hφ hbd
    ⟨x, (isGlobalFracDelaySol_congr_field hF).mp hx, hx_lim⟩⟩

/-- Congruence of `IsFracEquilibriumGloballyAsympStable` under pointwise agreement on $t > 0$. -/
theorem IsFracEquilibriumGloballyAsympStable.congr {α r : ℝ} {F₁ F₂ : ℝ → (ℝ → ℝ) → ℝ}
    (h : IsFracEquilibriumGloballyAsympStable α r F₁)
    (hF : ∀ t > 0, ∀ x : ℝ → ℝ, F₁ t x = F₂ t x) :
    IsFracEquilibriumGloballyAsympStable α r F₂ :=
  ⟨h.1.congr hF, fun φ hφ ↦ let ⟨x, hx, hx_lim⟩ := h.2 φ hφ
    ⟨x, (isGlobalFracDelaySol_congr_field hF).mp hx, hx_lim⟩⟩

end StabilityPredicates

/-! ### 4. Diagonal-Dominance Asymptotic Stability -/

section DiagonalDominanceStability

private lemma voc_split_bound_of_hasCaputoDerivAt {α κ T₀ t : ℝ} {x h : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (hT₀ : 0 ≤ T₀) (hT₀t : T₀ ≤ t)
    (hx : ContinuousOn x (Icc 0 t)) (hh : ContinuousOn h (Icc 0 t))
    (hcap : ∀ s ∈ Ioo 0 t, HasCaputoDerivAt α 0 x ((-κ) * x s + h s) s)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hh₁ : ∀ s ∈ Icc 0 T₀, |h s| ≤ M₁) (hh₂ : ∀ s ∈ Icc T₀ t, |h s| ≤ M₂) :
    |x t| ≤ Real.mittagLefflerOne α (-κ * t ^ α) * |x 0| +
      M₁ * ((Real.mittagLefflerOne α (-κ * (t - T₀) ^ α) -
        Real.mittagLefflerOne α (-κ * t ^ α)) / κ) +
      M₂ * ((1 - Real.mittagLefflerOne α (-κ * (t - T₀) ^ α)) / κ) := by
  have ht0 : 0 ≤ t := hT₀.trans hT₀t
  have hvoc := eq_add_integral_mittagLeffler_of_hasCaputoDerivAt hα0 hα1 ht0 hx hh hcap t
    ⟨ht0, le_rfl⟩
  let K : ℝ → ℝ := fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-κ * u ^ α)
  have hK_int : IntegrableOn (fun s : ℝ ↦ K (t - s)) (Ioc 0 t) := by
    have h1 := (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
      ((integrableOn_rpow_mul_mittagLeffler_self_neg_Ioi hα0 hα1 hκ).mono_set
        Ioc_subset_Ioi_self)).comp_sub_left t).symm
    rw [sub_self, sub_zero] at h1; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp h1
  let B : ℝ → ℝ := fun s ↦ if s ≤ T₀ then M₁ else M₂
  have hB_int : IntegrableOn (fun s : ℝ ↦ B s * K (t - s)) (Ioc 0 t) :=
    (hK_int.const_mul (max M₁ M₂)).mono'
      (((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable).mul
        hK_int.1) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hKnn : 0 ≤ K (t - s) := by
        rcases hs.2.eq_or_lt with rfl | hlt
        · dsimp only [K]; rw [sub_self, Real.zero_rpow hα0.ne', mul_zero, Real.mittagLeffler_zero]
          exact mul_nonneg (Real.rpow_nonneg le_rfl _)
            (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα0).le)
        · exact (rpow_mul_mittagLeffler_self_neg_pos hα0 hα1 hκ (sub_pos.mpr hlt)).le
      have hBnn : 0 ≤ B s := by dsimp only [B]; split_ifs <;> assumption
      have hBle : B s ≤ max M₁ M₂ := by
        dsimp only [B]; split_ifs; exacts [le_max_left _ _, le_max_right _ _]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hBnn, abs_of_nonneg hKnn]
      exact mul_le_mul_of_nonneg_right hBle hKnn
  have hint_le : |∫ s in Ioo 0 t, K (t - s) * h s| ≤ ∫ s in Ioc 0 t, B s * K (t - s) := by
    rw [← Real.norm_eq_abs, integral_Ioc_eq_integral_Ioo]
    refine norm_integral_le_of_norm_le (hB_int.mono_set Ioo_subset_Ioc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hKp := rpow_mul_mittagLeffler_self_neg_pos hα0 hα1 hκ (sub_pos.mpr hs.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hKp, mul_comm (B s)]
    refine mul_le_mul_of_nonneg_left ?_ hKp.le
    dsimp only [B]; split_ifs with hle
    · exact hh₁ s ⟨hs.1.le, hle⟩
    · exact hh₂ s ⟨(not_le.mp hle).le, hs.2.le⟩
  have hsplit : (∫ s in Ioc 0 t, B s * K (t - s)) =
      M₁ * (∫ s in Ioc 0 T₀, K (t - s)) + M₂ * (∫ s in Ioc T₀ t, K (t - s)) := by
    rw [← Ioc_union_Ioc_eq_Ioc hT₀ hT₀t,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hB_int.mono_set (Ioc_subset_Ioc_right hT₀t)) (hB_int.mono_set (Ioc_subset_Ioc_left hT₀))]
    congr 1
    · rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ by simp [B, hs.2]
    · rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ by simp [B, not_le.mpr hs.1]
  have hI₂ : (∫ s in Ioc T₀ t, K (t - s)) =
      (1 - Real.mittagLefflerOne α (-κ * (t - T₀) ^ α)) / κ := by
    rw [← intervalIntegral.integral_of_le hT₀t, intervalIntegral.integral_comp_sub_left K t,
      sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hT₀t),
      ← integral_Icc_eq_integral_Ioc,
      integral_Icc_rpow_mul_mittagLeffler_self_neg hα0 hα1 hκ (sub_nonneg.mpr hT₀t)]
  have hI₁ : (∫ s in Ioc 0 T₀, K (t - s)) =
      (Real.mittagLefflerOne α (-κ * (t - T₀) ^ α) -
        Real.mittagLefflerOne α (-κ * t ^ α)) / κ := by
    have htot : (∫ s in Ioc 0 T₀, K (t - s)) + (∫ s in Ioc T₀ t, K (t - s)) =
        (1 - Real.mittagLefflerOne α (-κ * t ^ α)) / κ := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hK_int.mono_set (Ioc_subset_Ioc_right hT₀t)) (hK_int.mono_set (Ioc_subset_Ioc_left hT₀)),
        Ioc_union_Ioc_eq_Ioc hT₀ hT₀t, ← intervalIntegral.integral_of_le ht0,
        intervalIntegral.integral_comp_sub_left K t, sub_self, sub_zero,
        intervalIntegral.integral_of_le ht0, ← integral_Icc_eq_integral_Ioc,
        integral_Icc_rpow_mul_mittagLeffler_self_neg hα0 hα1 hκ ht0]
    rw [hI₂] at htot
    have : (1 - Real.mittagLefflerOne α (-κ * t ^ α)) / κ -
        (1 - Real.mittagLefflerOne α (-κ * (t - T₀) ^ α)) / κ =
        (Real.mittagLefflerOne α (-κ * (t - T₀) ^ α) -
          Real.mittagLefflerOne α (-κ * t ^ α)) / κ := by field_simp [hκ.ne']; ring
    linarith
  rw [hvoc]
  have habs := abs_add_le (Real.mittagLefflerOne α (-κ * t ^ α) * x 0)
    (∫ s in Ioo 0 t, K (t - s) * h s)
  rw [abs_mul, abs_of_pos (mittagLefflerOne_neg_rpow_pos hα0 hα1 hκ ht0)] at habs
  rw [hsplit, hI₁, hI₂] at hint_le; linarith

private lemma diagDom_global_bound_and_tendsto {α c₀ c₁ c₂ τ₁ τ₂ r : ℝ} {g : ℝ → (ℝ → ℝ) → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r)
    (hdom : |c₁| + |c₂| < -c₀) (hg : IsLocallyLipschitzCausalField r g)
    {R₀ θ : ℝ} (hR₀ : 0 < R₀) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hg_sm : ∀ (t : ℝ) (x : ℝ → ℝ) (R : ℝ), 0 ≤ t → 0 ≤ R → R ≤ 2 * R₀ →
      (∀ s ∈ Icc (t - r) t, |x s| ≤ R) →
      |c₁ * x (t - τ₁) + c₂ * x (t - τ₂) + g t x| ≤ (-c₀) * θ * R)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-r) 0)) (hφ_bd : ∀ s ∈ Icc (-r) 0, |φ s| ≤ R₀) :
    ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g) φ x ∧
      (∀ t ≥ -r, |x t| ≤ R₀) ∧ Tendsto x atTop (𝓝 0) := by
  classical
  have hr : 0 ≤ r := hτ₁₀.trans hτ₁r
  let κ : ℝ := -c₀
  have hκ : 0 < κ := lt_of_le_of_lt (by positivity) hdom
  obtain ⟨Tmax, x, _, hx_init, hx_sol, _, hx_blowup⟩ := exists_maximal_isFracDelaySol hα0 hα1 hr
    (isLocallyLipschitzCausalField_twoDelayPerturbedField (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
      hτ₁₀ hτ₁r hτ₂₀ hτ₂r hg) hφ
  let h : ℝ → ℝ := fun s ↦ c₁ * x (s - τ₁) + c₂ * x (s - τ₂) + g s x
  have h_cont : ∀ T : ℝ, 0 ≤ T → (T : WithTop ℝ) < Tmax → ContinuousOn h (Icc 0 T) :=
    fun T hT hTm ↦ have hx_c := (hx_sol T hT hTm).continuousOn
      ((continuousOn_const.mul (continuousOn_delay_comp hτ₁₀ hτ₁r hx_c)).add
        (continuousOn_const.mul (continuousOn_delay_comp hτ₂₀ hτ₂r hx_c))).add
        (hg.isContinuousCausalField.continuousOn hT hx_c)
  have hx_cap : ∀ T : ℝ, 0 ≤ T → (T : WithTop ℝ) < Tmax →
      ∀ s ∈ Ioo 0 T, HasCaputoDerivAt α 0 x ((-κ) * x s + h s) s := fun T hT hTm s hs ↦ by
    simpa only [twoDelayPerturbedField_apply, κ, h, neg_neg, add_assoc] using
      (hx_sol T hT hTm).hasCaputoDerivAt hs
  have hx_bdd : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax → |x t| ≤ R₀ := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tmax ∧ R₀ < |x t|}
    have hS_ne : S.Nonempty := hnot
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    let T₁ : ℝ := sInf S
    have hT₁_nn : 0 ≤ T₁ := le_csInf hS_ne fun _ ht ↦ ht.1
    rcases hS_ne with ⟨t₀, ht₀⟩
    have hT₁_lt : (T₁ : WithTop ℝ) < Tmax :=
      (WithTop.coe_le_coe.mpr (csInf_le hS_bdd ht₀)).trans_lt ht₀.2.1
    have hx_le_T₁ : ∀ s ∈ Icc (-r) T₁, |x s| ≤ R₀ := fun s hs ↦ by
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [hx_init s ⟨hs.1, hs0⟩]; exact hφ_bd s ⟨hs.1, hs0⟩
      · rcases hs.2.eq_or_lt with rfl | hs_lt
        · have _ : (𝓝[Ioo 0 T₁] T₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo hs0.ne]; exact right_mem_Icc.mpr hs0.le)
          refine le_of_tendsto (((hx_sol T₁ hT₁_nn hT₁_lt).continuousOn.abs T₁
            ⟨by linarith, le_rfl⟩).mono fun (u : ℝ) (hu : u ∈ Ioo 0 T₁) ↦
              ⟨by linarith [hu.1], hu.2.le⟩) ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          by_contra hgt; push Not at hgt
          exact not_lt.mpr (csInf_le hS_bdd ⟨hu.1.le, (WithTop.coe_lt_coe.mpr hu.2).trans hT₁_lt,
            hgt⟩) hu.2
        · by_contra hgt; push Not at hgt
          exact not_lt.mpr (csInf_le hS_bdd ⟨hs0.le, (WithTop.coe_lt_coe.mpr hs_lt).trans hT₁_lt,
            hgt⟩) hs_lt
    have hT₁_val : |x T₁| ≤ R₀ := hx_le_T₁ T₁ ⟨by linarith, le_rfl⟩
    obtain ⟨T₂, hT₁T₂, hT₂_max⟩ : ∃ T₂ : ℝ, T₁ < T₂ ∧ (T₂ : WithTop ℝ) < Tmax := by
      cases hTm : Tmax with
      | top => exact ⟨T₁ + 1, lt_add_one T₁, WithTop.coe_lt_top _⟩
      | coe b =>
        rw [hTm, WithTop.coe_lt_coe] at hT₁_lt
        exact ⟨(T₁ + b) / 2, by linarith, by rw [WithTop.coe_lt_coe]; linarith⟩
    have hx_c₂ := (hx_sol T₂ (hT₁_nn.trans hT₁T₂.le) hT₂_max).continuousOn
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp ((hx_c₂.abs T₁
      ⟨by linarith, hT₁T₂.le⟩).eventually (gt_mem_nhds (by linarith : |x T₁| < 2 * R₀)))
    obtain ⟨t₁, ht₁S, ht₁_lt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀⟩
      (lt_min hT₁T₂ (lt_add_of_pos_right T₁ hη))
    have ht₁_le_T₂ : t₁ ≤ T₂ := (ht₁_lt.trans_le (min_le_left _ _)).le
    have hx_le_2R₀ : ∀ s ∈ Icc (-r) t₁, |x s| ≤ 2 * R₀ := fun s hs ↦ by
      rcases le_or_gt s T₁ with hs1 | hs1
      · exact (hx_le_T₁ s ⟨hs.1, hs1⟩).trans (by linarith)
      · exact (hη_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
          linarith [ht₁_lt.trans_le (min_le_right _ _), hs.2], ⟨hs.1, hs.2.trans ht₁_le_T₂⟩⟩).le
    obtain ⟨t_star, ht_star_mem, ht_star_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith [ht₁S.1] : -r ≤ t₁))
      ((hx_c₂.mono (Icc_subset_Icc_right ht₁_le_T₂)).abs)
    let M₁ : ℝ := |x t_star|
    have hM₁_gt : R₀ < M₁ := ht₁S.2.2.trans_le (ht_star_max ⟨by linarith [ht₁S.1], le_rfl⟩)
    have hM₁_le : M₁ ≤ 2 * R₀ := hx_le_2R₀ t_star ht_star_mem
    have ht_star_pos : 0 < t_star := by
      by_contra hle; push Not at hle
      have : |x t_star| ≤ R₀ := by
        rw [hx_init t_star ⟨ht_star_mem.1, hle⟩]; exact hφ_bd t_star ⟨ht_star_mem.1, hle⟩
      linarith
    have hvoc_bd := voc_split_bound_of_hasCaputoDerivAt hα0 hα1 hκ le_rfl ht_star_pos.le
      (hx_c₂.mono (Icc_subset_Icc (neg_nonpos.mpr hr) (ht_star_mem.2.trans ht₁_le_T₂)))
      ((h_cont T₂ (hT₁_nn.trans hT₁T₂.le) hT₂_max).mono
        (Icc_subset_Icc_right (ht_star_mem.2.trans ht₁_le_T₂)))
      (fun s hs ↦ hx_cap T₂ (hT₁_nn.trans hT₁T₂.le) hT₂_max s
        ⟨hs.1, hs.2.trans_le (ht_star_mem.2.trans ht₁_le_T₂)⟩)
      (by positivity : 0 ≤ κ * θ * M₁) (by positivity : 0 ≤ κ * θ * M₁)
      (fun s hs ↦ hg_sm s x M₁ hs.1 (by linarith) hM₁_le fun u hu ↦
        ht_star_max ⟨by linarith [hs.1, hu.1], (hu.2.trans hs.2).trans ht₁S.1⟩)
      (fun s hs ↦ hg_sm s x M₁ hs.1 (by linarith) hM₁_le fun u hu ↦
        ht_star_max ⟨by linarith [hs.1, hu.1], (hu.2.trans hs.2).trans ht_star_mem.2⟩)
    simp only [sub_zero, sub_self, zero_div, mul_zero, add_zero] at hvoc_bd
    have hx0_le : |x 0| ≤ R₀ := by
      rw [hx_init 0 ⟨neg_nonpos.mpr hr, le_rfl⟩]; exact hφ_bd 0 ⟨neg_nonpos.mpr hr, le_rfl⟩
    have hE_pos := mittagLefflerOne_neg_rpow_pos hα0 hα1 hκ ht_star_pos.le
    have hE_lt := mittagLefflerOne_neg_rpow_lt_one hα0 hα1 hκ ht_star_pos
    rw [show κ * θ * M₁ * ((1 - Real.mittagLefflerOne α (-κ * t_star ^ α)) / κ) =
      θ * (1 - Real.mittagLefflerOne α (-κ * t_star ^ α)) * M₁ by field_simp [hκ.ne']] at hvoc_bd
    have hstrict₁ := mul_lt_mul_of_pos_left (hx0_le.trans_lt hM₁_gt) hE_pos
    have : 0 < (1 - Real.mittagLefflerOne α (-κ * t_star ^ α)) * M₁ :=
      mul_pos (sub_pos.mpr hE_lt) (hR₀.trans hM₁_gt)
    exact lt_irrefl M₁ (by nlinarith)
  have hTmax_top : Tmax = ⊤ := by
    by_contra hne; obtain ⟨t, ht0, ht_max, ht_gt⟩ := hx_blowup hne R₀
    exact not_lt.mpr (hx_bdd t ht0 ht_max) (by simpa [Real.norm_eq_abs] using ht_gt)
  have hx_all_bd : ∀ t ≥ -r, |x t| ≤ R₀ := fun t ht ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hx_init t ⟨ht, ht0⟩]; exact hφ_bd t ⟨ht, ht0⟩
    · exact hx_bdd t ht0.le (hTmax_top ▸ WithTop.coe_lt_top t)
  have hx_glob : IsGlobalFracDelaySol α r (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g) φ x :=
    (isGlobalFracDelaySol_iff _ _ _ _ _).mpr ⟨fun t ht ↦ by
      let T : ℝ := max t 0 + 1; have ht_lt : t < T := by linarith [le_max_left t 0]
      exact ((hx_sol T (by positivity) (hTmax_top ▸ WithTop.coe_lt_top T)).continuousOn t
        ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Iio T, isOpen_Iio, mem_Iio.mpr ht_lt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩),
      hx_init, fun t ht ↦ (hx_sol (t + 1) (by linarith)
        (hTmax_top ▸ WithTop.coe_lt_top (t + 1))).hasCaputoDerivAt ⟨ht, by linarith⟩⟩
  have hlim_step : ∀ (B : ℝ), 0 ≤ B → B ≤ R₀ → (∃ T₀ ≥ 0, ∀ t ≥ T₀, |x t| ≤ B) →
      ∀ η > 0, ∃ T₁ ≥ 0, ∀ t ≥ T₁, |x t| ≤ θ * B + η := by
    intro B hB0 hBR ⟨T₀, hT₀, hB_ev⟩ η hη
    let T_cut : ℝ := T₀ + r; have hT_cut : 0 ≤ T_cut := by dsimp only [T_cut]; linarith
    have htendE := tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1 hκ
    have hδ_pos : 0 < η / (2 * R₀ + 1) := div_pos hη (by positivity)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htendE (η / (2 * R₀ + 1)) hδ_pos
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp
      (htendE.comp (tendsto_id.atTop_add tendsto_const_nhds) :
        Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α)) atTop (𝓝 0))
      (η / (2 * R₀ + 1)) hδ_pos
    refine ⟨max (max M₁ M₂) T_cut, le_trans hT_cut (le_max_right _ _), fun t ht ↦ ?_⟩
    have ht_cut : T_cut ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 ≤ t := hT_cut.trans ht_cut
    have hE1_pos := mittagLefflerOne_neg_rpow_pos hα0 hα1 hκ ht0
    have hE2_pos := mittagLefflerOne_neg_rpow_pos hα0 hα1 hκ (sub_nonneg.mpr ht_cut)
    have hE1_lt : Real.mittagLefflerOne α (-κ * t ^ α) < η / (2 * R₀ + 1) := by
      have h1 := hM₁ t (((le_max_left M₁ M₂).trans (le_max_left _ _)).trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_pos hE1_pos] at h1
    have hE2_lt : Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α) < η / (2 * R₀ + 1) := by
      have h2 := hM₂ t (((le_max_right M₁ M₂).trans (le_max_left _ _)).trans ht)
      dsimp only [Function.comp_apply] at h2
      rwa [Real.dist_eq, sub_zero, abs_of_pos hE2_pos] at h2
    have hsplit_bd := voc_split_bound_of_hasCaputoDerivAt hα0 hα1 hκ hT_cut ht_cut
      (hx_glob.continuousOn.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hr))))
      (h_cont t ht0 (hTmax_top ▸ WithTop.coe_lt_top t))
      (fun s hs ↦ hx_cap t ht0 (hTmax_top ▸ WithTop.coe_lt_top t) s hs)
      (by positivity : 0 ≤ κ * θ * R₀) (by positivity : 0 ≤ κ * θ * B)
      (fun s hs ↦ hg_sm s x R₀ hs.1 hR₀.le (by linarith) fun u hu ↦
        hx_all_bd u (by linarith [hs.1, hu.1]))
      (fun s hs ↦ hg_sm s x B (hT_cut.trans hs.1) hB0 (by linarith) fun u hu ↦
        hB_ev u (by dsimp only [T_cut] at hs; linarith [hs.1, hu.1]))
    have hterm1 : Real.mittagLefflerOne α (-κ * t ^ α) * |x 0| ≤ R₀ * (η / (2 * R₀ + 1)) :=
      (mul_le_mul_of_nonneg_left (hx_all_bd 0 (neg_nonpos.mpr hr)) hE1_pos.le).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hE1_lt.le hR₀.le)
    have hterm2 : κ * θ * R₀ * ((Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α) -
        Real.mittagLefflerOne α (-κ * t ^ α)) / κ) ≤ R₀ * (η / (2 * R₀ + 1)) := by
      rw [show κ * θ * R₀ * ((Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α) -
        Real.mittagLefflerOne α (-κ * t ^ α)) / κ) =
        θ * R₀ * (Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α) -
          Real.mittagLefflerOne α (-κ * t ^ α)) by field_simp [hκ.ne']]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ hE1_pos.le) (by positivity)).trans
        (calc θ * R₀ * Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α)
            ≤ 1 * R₀ * (η / (2 * R₀ + 1)) := by gcongr
          _ = R₀ * (η / (2 * R₀ + 1)) := by ring)
    have hterm3 : κ * θ * B * ((1 - Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α)) / κ) ≤
        θ * B := by
      rw [show κ * θ * B * ((1 - Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α)) / κ) =
        θ * B * (1 - Real.mittagLefflerOne α (-κ * (t - T_cut) ^ α)) by field_simp [hκ.ne']]
      nlinarith [mul_nonneg hθ₀ hB0]
    have hsum_η : R₀ * (η / (2 * R₀ + 1)) + R₀ * (η / (2 * R₀ + 1)) ≤ η := by
      rw [← two_mul, show 2 * (R₀ * (η / (2 * R₀ + 1))) = (2 * R₀) / (2 * R₀ + 1) * η by ring]
      exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).mpr (by linarith))
    linarith
  let θ' : ℝ := (θ + 1) / 2
  have hθ'_pos : 0 < θ' := by dsimp only [θ']; linarith
  have hθ'_lt : θ' < 1 := by dsimp only [θ']; linarith
  have hiter : ∀ n : ℕ, ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, |x t| ≤ R₀ * θ' ^ n := fun n ↦ by
    induction n with
    | zero => exact ⟨0, le_rfl, fun t ht ↦ by simpa using hx_all_bd t (by linarith)⟩
    | succ n ih =>
      have hB_pos : 0 < R₀ * θ' ^ n := mul_pos hR₀ (pow_pos hθ'_pos n)
      obtain ⟨T₁, hT₁, hbd₁⟩ := hlim_step (R₀ * θ' ^ n) hB_pos.le
        (mul_le_of_le_one_right hR₀.le (pow_le_one₀ hθ'_pos.le hθ'_lt.le)) ih
        ((θ' - θ) * (R₀ * θ' ^ n)) (mul_pos (by dsimp only [θ']; linarith) hB_pos)
      exact ⟨T₁, hT₁, fun t ht ↦ (hbd₁ t ht).trans_eq (by rw [pow_succ]; ring)⟩
  refine ⟨x, hx_glob, hx_all_bd, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hpow_lim : Tendsto (fun n : ℕ ↦ R₀ * θ' ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ'_pos.le hθ'_lt).const_mul R₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds hε))
  obtain ⟨T, _, hbdT⟩ := hiter N
  exact ⟨T, fun t ht ↦ by rw [Real.dist_eq, sub_zero]; exact (hbdT t ht).trans_lt (hN N le_rfl)⟩

/-- **Global linear diagonal-dominance asymptotic stability with uniform contractivity bound**. -/
theorem exists_isGlobalFracDelaySol_bound_and_tendsto_of_diagDom {α c₀ c₁ c₂ τ₁ τ₂ r M : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r)
    (hdom : |c₁| + |c₂| < -c₀) (hM : 0 ≤ M) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-r) 0))
    (hφ_bd : ∀ s ∈ Icc (-r) 0, |φ s| ≤ M) :
    ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r
        (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ (fun _ _ ↦ 0)) φ x ∧
      (∀ t ≥ -r, |x t| ≤ M) ∧ Tendsto x atTop (𝓝 0) := by
  have hκ : 0 < -c₀ := lt_of_le_of_lt (by positivity) hdom
  rcases hM.eq_or_lt with rfl | hM_pos
  · refine ⟨0, (isGlobalFracDelaySol_iff _ _ _ _ _).mpr ⟨continuousOn_const, fun t ht ↦
        (abs_nonpos_iff.mp (hφ_bd t ht)).symm, fun t _ ↦ ?_⟩, fun _ _ ↦ by simp, tendsto_const_nhds⟩
    simp only [twoDelayPerturbedField_apply, Pi.zero_apply, mul_zero, add_zero]
    by_cases hα : α = 1
    · subst hα; rw [hasCaputoDerivAt_one_iff]; exact hasDerivAt_const t (0 : ℝ)
    · rw [hasCaputoDerivAt_of_ne_one_iff hα, show MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s : ℝ ↦ (0 : ℝ → ℝ) s - (0 : ℝ → ℝ) 0) = fun _ ↦ (0 : ℝ) by
        ext s; simp only [Pi.zero_apply, sub_self, MeasureTheory.riemannLiouvilleIntegral_def,
          smul_zero, integral_zero]]
      exact hasDerivAt_const t (0 : ℝ)
  · let θ : ℝ := (|c₁| + |c₂|) / (-c₀)
    refine diagDom_global_bound_and_tendsto hα0 hα1 hτ₁₀ hτ₁r hτ₂₀ hτ₂r hdom
      (isLocallyLipschitzCausalField_zero r) hM_pos (by positivity) ((div_lt_one hκ).mpr hdom)
      (fun t x R _ _ _ hbd ↦ ?_) hφ hφ_bd
    have h1 : |x (t - τ₁)| ≤ R := hbd (t - τ₁) ⟨by linarith, by linarith⟩
    have h2 : |x (t - τ₂)| ≤ R := hbd (t - τ₂) ⟨by linarith, by linarith⟩
    have htri := abs_add_le (c₁ * x (t - τ₁)) (c₂ * x (t - τ₂))
    simp only [abs_mul] at htri
    rw [add_zero, mul_div_cancel₀ _ hκ.ne']; nlinarith [abs_nonneg c₁, abs_nonneg c₂]

/-- **Global linear diagonal-dominance asymptotic stability**: under $0 < \alpha \le 1$,
$0 \le \tau_1, \tau_2 \le r$, and $|c_1| + |c_2| < -c_0$, the linear zero equilibrium is globally
asymptotically stable. -/
theorem isGloballyAsympStable_of_diagDom {α c₀ c₁ c₂ τ₁ τ₂ r : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r)
    (hdom : |c₁| + |c₂| < -c₀) :
    IsFracEquilibriumGloballyAsympStable α r
      (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ (fun _ _ ↦ 0)) := by
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun φ hφ hbd ↦ ?_⟩, fun φ hφ ↦ ?_⟩
  · obtain ⟨x, hx, hx_bd, _⟩ := exists_isGlobalFracDelaySol_bound_and_tendsto_of_diagDom
      hα0 hα1 hτ₁₀ hτ₁r hτ₂₀ hτ₂r hdom hε.le hφ hbd
    exact ⟨x, hx, hx_bd⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
    obtain ⟨x, hx, _, hx_lim⟩ := exists_isGlobalFracDelaySol_bound_and_tendsto_of_diagDom
      hα0 hα1 hτ₁₀ hτ₁r hτ₂₀ hτ₂r hdom (le_max_right M 0) hφ fun s hs ↦
        (by simpa [Real.norm_eq_abs] using hM s hs : |φ s| ≤ M).trans (le_max_left M 0)
    exact ⟨x, hx, hx_lim⟩

/-- **Local nonlinear diagonal-dominance asymptotic stability**: under $0 < \alpha \le 1$,
$0 \le \tau_1, \tau_2 \le r$, $|c_1| + |c_2| < -c_0$, and `IsHigherOrderCausalSmall r g`, the zero
equilibrium of `twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g` is locally asymptotically stable. -/
theorem isFracEquilibriumAsympStable_of_diagDom {α c₀ c₁ c₂ τ₁ τ₂ r : ℝ} {g : ℝ → (ℝ → ℝ) → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r)
    (hdom : |c₁| + |c₂| < -c₀) (hg : IsHigherOrderCausalSmall r g) :
    IsFracEquilibriumAsympStable α r (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g) := by
  have hκ : 0 < -c₀ := lt_of_le_of_lt (by positivity) hdom
  let η₀ : ℝ := (-c₀ - (|c₁| + |c₂|)) / 2
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; linarith
  obtain ⟨δ_sm, hδ_sm, hsm⟩ := hg.2 η₀ hη₀
  let θ : ℝ := (|c₁| + |c₂| + η₀) / (-c₀)
  have hstep : ∀ {R₀ : ℝ}, 0 < R₀ → R₀ ≤ δ_sm / 2 →
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-r) 0) → (∀ s ∈ Icc (-r) 0, |φ s| ≤ R₀) →
      ∃ x : ℝ → ℝ, IsGlobalFracDelaySol α r (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ g) φ x ∧
        (∀ t ≥ -r, |x t| ≤ R₀) ∧ Tendsto x atTop (𝓝 0) := fun {R₀} hR₀ hR₀_le φ hφ hφ_bd ↦ by
    refine diagDom_global_bound_and_tendsto hα0 hα1 hτ₁₀ hτ₁r hτ₂₀ hτ₂r hdom hg.1 hR₀ (θ := θ)
      (by positivity)
      ((div_lt_one hκ).mpr (by dsimp only [η₀]; linarith))
      (fun t x R ht hR0 hR2 hbd ↦ ?_) hφ hφ_bd
    have h1 : |x (t - τ₁)| ≤ R := hbd (t - τ₁) ⟨by linarith, by linarith⟩
    have h2 : |x (t - τ₂)| ≤ R := hbd (t - τ₂) ⟨by linarith, by linarith⟩
    have h3 : |g t x| ≤ η₀ * R := hsm t x R ht hR0 (by linarith) hbd
    have htri := abs_add_le (c₁ * x (t - τ₁) + c₂ * x (t - τ₂)) (g t x)
    have htri2 := abs_add_le (c₁ * x (t - τ₁)) (c₂ * x (t - τ₂))
    simp only [abs_mul] at htri2
    rw [mul_div_cancel₀ _ hκ.ne']; nlinarith [abs_nonneg c₁, abs_nonneg c₂]
  refine ⟨fun ε hε ↦ ⟨min ε (δ_sm / 2), lt_min hε (half_pos hδ_sm), fun φ hφ hbd ↦ ?_⟩,
    δ_sm / 2, half_pos hδ_sm, fun φ hφ hbd ↦ ?_⟩
  · obtain ⟨x, hx, hx_bd, _⟩ := hstep (lt_min hε (half_pos hδ_sm)) (min_le_right _ _) φ hφ hbd
    exact ⟨x, hx, fun t ht ↦ (hx_bd t ht).trans (min_le_left _ _)⟩
  · obtain ⟨x, hx, _, hx_lim⟩ := hstep (half_pos hδ_sm) le_rfl φ hφ hbd
    exact ⟨x, hx, hx_lim⟩

end DiagonalDominanceStability

end FractionalDelayDifferential
