module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.IntegerCompl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Thermal Occupation Distributions and Bosonic Matsubara Frequency Summation

This module develops the real and complex Bose–Einstein and Fermi–Dirac thermal occupation
distributions, bosonic Matsubara frequencies $\mathrm{i}\omega_n = 2\pi\mathrm{i} n / \beta$,
exact meromorphic Matsubara summation formulas over $\mathbb{Z}$, two-propagator bosonic
Matsubara convolutions, and upper-half-plane analytic continuation uniqueness for two-pole
retarded kernels. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Literature references

* G. D. Mahan, *Many-Particle Physics*, 3rd ed., Kluwer Academic / Plenum Publishers, 2000, §3.5.
* H. Bruus and K. Flensberg, *Many-Body Quantum Theory in Condensed Matter Physics*, Oxford
  University Press, 2004, §11.2.

## Main declarations

* `Real.boseDistribution`, `Real.boseDistribution_def`, `Real.boseDistribution_apply`,
  `Real.boseDistribution_pos`, `Real.boseDistribution_neg_of_neg`, `Real.boseDistribution_neg`,
  `Real.strictAntiOn_boseDistribution`, `Real.boseDistribution_sub_neg_of_lt`,
  `Real.boseDistribution_le_inv_mul`, `Real.tendsto_boseDistribution_atTop`: real Bose–Einstein
  distribution $n_{\mathrm{B}}(\beta, \omega) = (\mathrm{e}^{\beta\omega} - 1)^{-1}$, sign,
  reflection, strict antitonicity on $(0, \infty)$, Rayleigh–Jeans bound $(\beta\omega)^{-1}$, and
  zero-temperature limit as $\beta \to +\infty$.
* `Real.fermiDistribution`, `Real.fermiDistribution_def`, `Real.fermiDistribution_apply`,
  `Real.fermiDistribution_pos`, `Real.fermiDistribution_lt_one`, `Real.fermiDistribution_zero`,
  `Real.fermiDistribution_neg`, `Real.abs_fermiDistribution_sub_half_div_abs_le`,
  `Real.symHeaviside`, `Real.symHeaviside_def`, `Real.symHeaviside_of_pos`,
  `Real.symHeaviside_zero`, `Real.symHeaviside_of_neg`, `Real.symHeaviside_neg`,
  `Real.integral_exp_symHeaviside_eq_fermiDistribution_sub_half_div_abs`: real Fermi–Dirac
  distribution $n_{\mathrm{F}}(\beta, \omega) = (\mathrm{e}^{\beta\omega} + 1)^{-1}$, global slope
  bound $|(n_{\mathrm{F}}(\beta, \xi) - 1/2) / |\xi|| \le \beta / 4$, symmetric Heaviside step
  function, and imaginary-time Laplace integral representation.
* `Complex.boseDistribution`, `Complex.boseDistribution_def`, `Complex.boseDistribution_apply`,
  `Complex.ofReal_boseDistribution`, `Complex.boseDistribution_neg`, `Complex.matsubaraBosonFreq`,
  `Complex.matsubaraBosonFreq_def`, `Complex.matsubaraBosonFreq_zero`,
  `Complex.matsubaraBosonFreq_neg`, `Complex.matsubaraBosonFreq_add`,
  `Complex.matsubaraBosonFreq_sub`, `Complex.matsubaraBosonFreq_re`,
  `Complex.matsubaraBosonFreq_im`, `Complex.matsubaraBosonFreq_im_pos`,
  `Complex.exp_mul_matsubaraBosonFreq`, `Complex.boseDistribution_add_matsubaraBosonFreq`,
  `Complex.boseDistribution_matsubaraBosonFreq_sub_ofReal`: complex Bose–Einstein distribution,
  bosonic Matsubara frequencies $2\pi\mathrm{i} n / \beta$, and thermal periodicity.
* `Complex.div_matsubaraUnit_mem_integerComplement_iff`,
  `Complex.hasSum_matsubaraBoson_sub_of_mem_integerComplement`,
  `Complex.hasSum_matsubaraBoson_sub`, `Complex.summable_matsubaraBoson_sub`,
  `Complex.tsum_matsubaraBoson_sub`, `Complex.hasSum_matsubaraBoson_even_pole`,
  `Complex.summable_matsubaraBoson_even_pole`, `Complex.tsum_matsubaraBoson_even_pole`: exact
  bosonic Matsubara difference summation and even-pole summation over $\mathbb{Z}$.
* `Complex.matsubaraBosonFreq_ne_ofReal`, `Complex.matsubaraBosonFreq_add_sub_ne_zero_of_ne_zero`,
  `Complex.matsubaraBosonFreq_sub_sub_ne_zero_of_ne_zero`,
  `Complex.matsubaraBosonFreq_add_sub_ne_zero_of_ne`,
  `Complex.matsubaraBosonFreq_sub_sub_ne_zero`,
  `Complex.hasSum_matsubaraBoson_convolution`, `Complex.summable_matsubaraBoson_convolution`,
  `Complex.tsum_matsubaraBoson_convolution`: exact two-propagator bosonic Matsubara convolution.
* `Complex.twoPoleKernel`, `Complex.twoPoleKernel_def`, `Complex.twoPoleKernel_apply`,
  `Complex.differentiableAt_twoPoleKernel`, `Complex.differentiableOn_twoPoleKernel`,
  `Complex.twoPoleKernel_residues_eq_of_eq_at_two_pts`,
  `Complex.twoPoleKernel_eq_of_eq_at_two_pts`,
  `Complex.twoPoleKernel_residues_eq_of_eq_on_matsubaraBosonFreq`,
  `Complex.twoPoleKernel_eqOn_upperHalfPlane_of_eq_on_matsubaraBosonFreq`,
  `Complex.twoPoleKernel_retarded_eq_of_eq_on_matsubaraBosonFreq`: holomorphicity on the upper
  half plane and unique Baym–Mermin continuation of two-pole retarded kernels from positive
  bosonic Matsubara frequencies.
-/

public section

open Filter Set
open scoped Topology

/-! ### Real Bose–Einstein and Fermi–Dirac occupation distributions -/

namespace Real

/-- The real Bose–Einstein thermal occupation distribution
$n_{\mathrm{B}}(\beta, \omega) = (\mathrm{e}^{\beta\omega} - 1)^{-1}$. -/
noncomputable def boseDistribution (β ω : ℝ) : ℝ :=
  (Real.exp (β * ω) - 1)⁻¹

/-- Definitional unfolding of `Real.boseDistribution`. -/
theorem boseDistribution_def (β ω : ℝ) :
    boseDistribution β ω = (Real.exp (β * ω) - 1)⁻¹ := by
  rfl

@[simp]
theorem boseDistribution_apply (β ω : ℝ) :
    boseDistribution β ω = (Real.exp (β * ω) - 1)⁻¹ := by
  rfl

/-- For $\beta > 0$ and $\omega > 0$, the Bose–Einstein occupation number is strictly positive. -/
theorem boseDistribution_pos {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    0 < boseDistribution β ω := by
  rw [boseDistribution_def, inv_pos, sub_pos, Real.one_lt_exp_iff]
  exact mul_pos hβ hω

/-- For $\beta > 0$ and $\omega < 0$, `Real.boseDistribution β ω < 0`. -/
theorem boseDistribution_neg_of_neg {β ω : ℝ} (hβ : 0 < β) (hω : ω < 0) :
    boseDistribution β ω < 0 := by
  rw [boseDistribution_def, inv_lt_zero, sub_neg, Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg hβ hω

/-- Reflection identity $n_{\mathrm{B}}(\beta, -\omega) = -1 - n_{\mathrm{B}}(\beta, \omega)$ for
$\beta \omega \neq 0$. -/
theorem boseDistribution_neg {β ω : ℝ} (h : β * ω ≠ 0) :
    boseDistribution β (-ω) = -1 - boseDistribution β ω := by
  rw [boseDistribution_def, boseDistribution_def, mul_neg, Real.exp_neg]
  have hexp0 : Real.exp (β * ω) ≠ 0 := Real.exp_ne_zero (β * ω)
  have hne1 : Real.exp (β * ω) ≠ 1 := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact (Real.exp_lt_one_iff.mpr hlt).ne
    · exact (Real.one_lt_exp_iff.mpr hgt).ne'
  have hexp1 : Real.exp (β * ω) - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hexp1' : 1 - Real.exp (β * ω) ≠ 0 := sub_ne_zero.mpr hne1.symm
  field_simp [hexp0, hexp1, hexp1']
  ring

/-- For $\beta > 0$, `Real.boseDistribution β` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_boseDistribution {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (boseDistribution β) (Set.Ioi 0) := by
  intro ω₁ hω₁ ω₂ _ hlt
  rw [boseDistribution_def, boseDistribution_def]
  have h1 : 0 < Real.exp (β * ω₁) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hω₁))
  have h2 : Real.exp (β * ω₁) - 1 < Real.exp (β * ω₂) - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hβ)) 1
  exact inv_strictAnti₀ h1 h2

/-- For $\beta > 0$ and $0 < \omega_1 < \omega_2$, the difference
$n_{\mathrm{B}}(\beta, \omega_2) - n_{\mathrm{B}}(\beta, \omega_1)$ is strictly negative. -/
theorem boseDistribution_sub_neg_of_lt {β ω₁ ω₂ : ℝ} (hβ : 0 < β) (hω₁ : 0 < ω₁)
    (hω : ω₁ < ω₂) : boseDistribution β ω₂ - boseDistribution β ω₁ < 0 :=
  sub_neg.mpr (strictAntiOn_boseDistribution hβ hω₁ (hω₁.trans hω) hω)

/-- Classical Rayleigh–Jeans upper bound $n_{\mathrm{B}}(\beta, \omega) \le (\beta\omega)^{-1}$
for $\beta > 0$ and $\omega > 0$. -/
theorem boseDistribution_le_inv_mul {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    boseDistribution β ω ≤ (β * ω)⁻¹ := by
  rw [boseDistribution_def]
  exact inv_anti₀ (mul_pos hβ hω) (by linarith [Real.add_one_le_exp (β * ω)])

/-- Zero-temperature limit $\lim_{\beta \to +\infty} n_{\mathrm{B}}(\beta, \omega) = 0$ for fixed
$\omega > 0$. -/
theorem tendsto_boseDistribution_atTop {ω : ℝ} (hω : 0 < ω) :
    Filter.Tendsto (fun β ↦ boseDistribution β ω) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun β : ℝ ↦ β * ω) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hω Filter.tendsto_id
  have hexp : Filter.Tendsto (fun β : ℝ ↦ Real.exp (β * ω) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1) (Real.tendsto_exp_atTop.comp hmul)
  exact tendsto_inv_atTop_zero.comp hexp

/-- The real Fermi–Dirac thermal occupation distribution
$n_{\mathrm{F}}(\beta, \omega) = (\mathrm{e}^{\beta\omega} + 1)^{-1}$. -/
noncomputable def fermiDistribution (β ω : ℝ) : ℝ :=
  (Real.exp (β * ω) + 1)⁻¹

/-- Definitional unfolding of `Real.fermiDistribution`. -/
theorem fermiDistribution_def (β ω : ℝ) :
    fermiDistribution β ω = (Real.exp (β * ω) + 1)⁻¹ := by
  rfl

@[simp]
theorem fermiDistribution_apply (β ω : ℝ) :
    fermiDistribution β ω = (Real.exp (β * ω) + 1)⁻¹ := by
  rfl

/-- Strict positivity $0 < n_{\mathrm{F}}(\beta, \omega)$ for all
$\beta, \omega \in \mathbb{R}$. -/
theorem fermiDistribution_pos (β ω : ℝ) : 0 < fermiDistribution β ω := by
  rw [fermiDistribution_def, inv_pos]
  linarith [Real.exp_pos (β * ω)]

/-- Strict upper bound $n_{\mathrm{F}}(\beta, \omega) < 1$ for all $\beta, \omega \in \mathbb{R}$.
-/
theorem fermiDistribution_lt_one (β ω : ℝ) : fermiDistribution β ω < 1 := by
  rw [fermiDistribution_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (β * ω)])

/-- Half-filling value $n_{\mathrm{F}}(\beta, 0) = 1 / 2$ at zero energy. -/
theorem fermiDistribution_zero (β : ℝ) : fermiDistribution β 0 = 1 / 2 := by
  rw [fermiDistribution_def, mul_zero, Real.exp_zero]
  norm_num

/-- Particle–hole reflection identity $n_{\mathrm{F}}(\beta, -\omega) = 1 - n_{\mathrm{F}}(\beta,
\omega)$ for all $\beta, \omega \in \mathbb{R}$. -/
theorem fermiDistribution_neg (β ω : ℝ) :
    fermiDistribution β (-ω) = 1 - fermiDistribution β ω := by
  rw [fermiDistribution_def, fermiDistribution_def, mul_neg, Real.exp_neg]
  have hexp0 : Real.exp (β * ω) ≠ 0 := Real.exp_ne_zero (β * ω)
  have hexp1 : Real.exp (β * ω) + 1 ≠ 0 := by linarith [Real.exp_pos (β * ω)]
  have hexp1' : 1 + Real.exp (β * ω) ≠ 0 := by linarith [Real.exp_pos (β * ω)]
  field_simp [hexp0, hexp1, hexp1']
  ring

private lemma two_mul_exp_sub_one_le_mul_exp_add_one {u : ℝ} (hu : 0 ≤ u) :
    2 * (Real.exp u - 1) ≤ u * (Real.exp u + 1) := by
  let g : ℝ → ℝ := fun t ↦ t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 + (t - 1) * Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (Real.exp s + 1))
        (1 * (Real.exp t + 1) + t * (Real.exp t + 0)) t :=
      (hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add (hasDerivAt_const t 1))
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (Real.exp s - 1)) (2 * (Real.exp t - 0)) t :=
      ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).const_mul 2
    convert h1.sub h2 using 1
    ring
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hg_deriv t).deriv]
    have hprod : 0 ≤ Real.exp t * (Real.exp (-t) + t - 1) :=
      mul_nonneg (Real.exp_pos t).le (by linarith [Real.add_one_le_exp (-t)])
    have hid : Real.exp t * (Real.exp (-t) + t - 1) = 1 + (t - 1) * Real.exp t := by
      calc
        Real.exp t * (Real.exp (-t) + t - 1)
          = Real.exp t * Real.exp (-t) + (t - 1) * Real.exp t := by ring
        _ = 1 + (t - 1) * Real.exp t := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have h0 : g 0 ≤ g u := hg_mono hu
  simp only [g, zero_mul, Real.exp_zero, sub_self, mul_zero] at h0
  linarith

private lemma abs_fermiDistribution_sub_half_div_le_of_pos {β ξ : ℝ} (hβ : 0 ≤ β) (hξ : 0 < ξ) :
    |(fermiDistribution β ξ - 1 / 2) / ξ| ≤ β / 4 := by
  rw [fermiDistribution_def]
  have hden : 0 < Real.exp (β * ξ) + 1 := by linarith [Real.exp_pos (β * ξ)]
  have hexp_ge : 1 ≤ Real.exp (β * ξ) := Real.one_le_exp (mul_nonneg hβ hξ.le)
  have hrew : ((Real.exp (β * ξ) + 1)⁻¹ - 1 / 2) / ξ =
      -(Real.exp (β * ξ) - 1) / (2 * (Real.exp (β * ξ) + 1) * ξ) := by
    field_simp [hden.ne', hξ.ne']
    ring
  rw [hrew, neg_div, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  have hmain := two_mul_exp_sub_one_le_mul_exp_add_one (mul_nonneg hβ hξ.le)
  nlinarith

/-- Global slope bound $|(n_{\mathrm{F}}(\beta, \xi) - 1/2) / |\xi|| \le \beta / 4$ for
$\beta \ge 0$ and all $\xi \in \mathbb{R}$ (including $\xi = 0$, where the quotient vanishes). -/
theorem abs_fermiDistribution_sub_half_div_abs_le {β : ℝ} (hβ : 0 ≤ β) (ξ : ℝ) :
    |(fermiDistribution β ξ - 1 / 2) / (|ξ|)| ≤ β / 4 := by
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · have hneg : fermiDistribution β ξ - 1 / 2 = -(fermiDistribution β (-ξ) - 1 / 2) := by
      have hsym := fermiDistribution_neg β (-ξ)
      rw [neg_neg] at hsym
      linarith
    rw [hneg, neg_div, abs_neg, abs_of_neg hξ]
    exact abs_fermiDistribution_sub_half_div_le_of_pos hβ (neg_pos.mpr hξ)
  · rw [abs_zero, div_zero, abs_zero]
    linarith
  · rw [abs_of_pos hξ]
    exact abs_fermiDistribution_sub_half_div_le_of_pos hβ hξ

/-- The symmetric Heaviside step function $\Theta(x)$, taking the value $1$ for $x > 0$,
$1 / 2$ at $x = 0$, and $0$ for $x < 0$. -/
noncomputable def symHeaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then 1 / 2 else 0

/-- Definitional unfolding of `Real.symHeaviside`. -/
theorem symHeaviside_def (x : ℝ) :
    symHeaviside x = if 0 < x then 1 else if x = 0 then 1 / 2 else 0 := by
  rfl

/-- Evaluation of `Real.symHeaviside` on $(0, \infty)$. -/
theorem symHeaviside_of_pos {x : ℝ} (hx : 0 < x) : symHeaviside x = 1 := by
  simp [symHeaviside_def, hx]

@[simp]
theorem symHeaviside_zero : symHeaviside 0 = 1 / 2 := by
  simp [symHeaviside_def]

/-- Evaluation of `Real.symHeaviside` on $(-\infty, 0)$. -/
theorem symHeaviside_of_neg {x : ℝ} (hx : x < 0) : symHeaviside x = 0 := by
  simp [symHeaviside_def, not_lt.mpr hx.le, hx.ne]

/-- Reflection identity $\Theta(-x) = 1 - \Theta(x)$ for all $x \in \mathbb{R}$. -/
theorem symHeaviside_neg (x : ℝ) : symHeaviside (-x) = 1 - symHeaviside x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [symHeaviside_of_pos (neg_pos.mpr hx), symHeaviside_of_neg hx, sub_zero]
  · rw [neg_zero, symHeaviside_zero]
    norm_num
  · rw [symHeaviside_of_neg (neg_lt_zero.mpr hx), symHeaviside_of_pos hx, sub_self]

private lemma integral_exp_neg_mul (ξ a b : ℝ) (hξ : ξ ≠ 0) :
    ∫ τ in a..b, Real.exp (-ξ * τ) = (Real.exp (-ξ * a) - Real.exp (-ξ * b)) / ξ := by
  have hderiv : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-ξ * t) / ξ) (Real.exp (-ξ * τ)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun t : ℝ ↦ -ξ * t) (-ξ * 1) τ := (hasDerivAt_id τ).const_mul (-ξ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-ξ * t)) (Real.exp (-ξ * τ) * (-ξ * 1)) τ :=
      (Real.hasDerivAt_exp (-ξ * τ)).comp τ h1
    convert h2.neg.div_const ξ using 1
    field_simp [hξ]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-ξ * τ)) MeasureTheory.volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exact imaginary-time Laplace integral representation of $(n_{\mathrm{F}}(\beta, \xi) - 1/2) /
|\xi|$ for all $\beta, \xi \in \mathbb{R}$ (including $\xi = 0$). -/
theorem integral_exp_symHeaviside_eq_fermiDistribution_sub_half_div_abs (β ξ : ℝ) :
    (1 / 2) * (symHeaviside (-ξ) / (Real.exp (ξ * β) + 1)) * (∫ τ in (-β)..0, Real.exp (-ξ * τ)) -
      (1 / 2) * (Real.exp (ξ * β) * symHeaviside ξ / (Real.exp (ξ * β) + 1)) *
        (∫ τ in (0 : ℝ)..β, Real.exp (-ξ * τ)) =
      (fermiDistribution β ξ - 1 / 2) / |ξ| := by
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · rw [symHeaviside_of_pos (neg_pos.mpr hξ), symHeaviside_of_neg hξ, mul_zero, zero_div,
      mul_zero, zero_mul, sub_zero, integral_exp_neg_mul ξ (-β) 0 hξ.ne, mul_neg, neg_mul,
      neg_neg, mul_zero, Real.exp_zero, abs_of_neg hξ, fermiDistribution_def, mul_comm β ξ]
    have hden : Real.exp (ξ * β) + 1 ≠ 0 := by linarith [Real.exp_pos (ξ * β)]
    field_simp [hden, hξ.ne]
    ring
  · simp
  · rw [symHeaviside_of_neg (neg_lt_zero.mpr hξ), symHeaviside_of_pos hξ, zero_div, mul_zero,
      zero_mul, zero_sub, mul_one, integral_exp_neg_mul ξ 0 β hξ.ne', mul_zero, Real.exp_zero,
      neg_mul, abs_of_pos hξ, fermiDistribution_def, mul_comm β ξ]
    have hden : Real.exp (ξ * β) + 1 ≠ 0 := by linarith [Real.exp_pos (ξ * β)]
    have hexp : Real.exp (ξ * β) * Real.exp (-(ξ * β)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hden, hξ.ne']
    linear_combination hexp

end Real

/-! ### Complex Bose–Einstein distribution and bosonic Matsubara frequencies -/

namespace Complex

/-- The complex meromorphic Bose–Einstein occupation distribution
$n_{\mathrm{B}}(\beta, z) = (\mathrm{e}^{\beta z} - 1)^{-1}$. -/
noncomputable def boseDistribution (β : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp (β * z) - 1)⁻¹

/-- Definitional unfolding of `Complex.boseDistribution`. -/
theorem boseDistribution_def (β : ℝ) (z : ℂ) :
    boseDistribution β z = (Complex.exp (β * z) - 1)⁻¹ := by
  rfl

@[simp]
theorem boseDistribution_apply (β : ℝ) (z : ℂ) :
    boseDistribution β z = (Complex.exp (β * z) - 1)⁻¹ := by
  rfl

/-- Compatibility of `Real.boseDistribution` and `Complex.boseDistribution` along $\mathbb{R}
\hookrightarrow \mathbb{C}$. -/
theorem ofReal_boseDistribution (β ω : ℝ) :
    ((Real.boseDistribution β ω : ℝ) : ℂ) = Complex.boseDistribution β ω := by
  simp [Complex.ofReal_exp]

/-- Complex reflection identity $n_{\mathrm{B}}(\beta, -z) = -1 - n_{\mathrm{B}}(\beta, z)$ away
from the poles $\mathrm{e}^{\beta z} = 1$. -/
theorem boseDistribution_neg {β : ℝ} {z : ℂ} (hz : Complex.exp (β * z) ≠ 1) :
    boseDistribution β (-z) = -1 - boseDistribution β z := by
  rw [boseDistribution_def, boseDistribution_def, mul_neg, Complex.exp_neg]
  have hexp0 : Complex.exp (β * z) ≠ 0 := Complex.exp_ne_zero (β * z)
  have hexp1 : Complex.exp (β * z) - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hexp1' : 1 - Complex.exp (β * z) ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp [hexp0, hexp1, hexp1']
  ring

/-- The $n$-th bosonic Matsubara frequency $\mathrm{i}\omega_n = 2\pi\mathrm{i} n / \beta \in
\mathrm{i}\mathbb{R}$. -/
noncomputable def matsubaraBosonFreq (β : ℝ) (n : ℤ) : ℂ :=
  2 * Real.pi * Complex.I * (n : ℂ) / (β : ℂ)

/-- Definitional unfolding of `Complex.matsubaraBosonFreq`. -/
theorem matsubaraBosonFreq_def (β : ℝ) (n : ℤ) :
    matsubaraBosonFreq β n = 2 * Real.pi * Complex.I * (n : ℂ) / (β : ℂ) := by
  rfl

@[simp]
theorem matsubaraBosonFreq_zero (β : ℝ) : matsubaraBosonFreq β 0 = 0 := by
  simp [matsubaraBosonFreq_def]

@[simp]
theorem matsubaraBosonFreq_neg (β : ℝ) (n : ℤ) :
    matsubaraBosonFreq β (-n) = -matsubaraBosonFreq β n := by
  rw [matsubaraBosonFreq_def, matsubaraBosonFreq_def, Int.cast_neg]
  ring

@[simp]
theorem matsubaraBosonFreq_add (β : ℝ) (m n : ℤ) :
    matsubaraBosonFreq β (m + n) = matsubaraBosonFreq β m + matsubaraBosonFreq β n := by
  rw [matsubaraBosonFreq_def, matsubaraBosonFreq_def, matsubaraBosonFreq_def, Int.cast_add]
  ring

@[simp]
theorem matsubaraBosonFreq_sub (β : ℝ) (m n : ℤ) :
    matsubaraBosonFreq β (m - n) = matsubaraBosonFreq β m - matsubaraBosonFreq β n := by
  rw [matsubaraBosonFreq_def, matsubaraBosonFreq_def, matsubaraBosonFreq_def, Int.cast_sub]
  ring

private lemma matsubaraBosonFreq_eq_ofReal_mul_I (β : ℝ) (n : ℤ) :
    matsubaraBosonFreq β n = ((2 * Real.pi * (n : ℝ) / β : ℝ) : ℂ) * Complex.I := by
  rw [matsubaraBosonFreq_def]
  push_cast
  ring

@[simp]
theorem matsubaraBosonFreq_re (β : ℝ) (n : ℤ) :
    (matsubaraBosonFreq β n).re = 0 := by
  rw [matsubaraBosonFreq_eq_ofReal_mul_I]
  simp

@[simp]
theorem matsubaraBosonFreq_im (β : ℝ) (n : ℤ) :
    (matsubaraBosonFreq β n).im = 2 * Real.pi * (n : ℝ) / β := by
  rw [matsubaraBosonFreq_eq_ofReal_mul_I]
  simp

/-- Positive bosonic Matsubara frequencies ($m \ge 1$, $\beta > 0$) lie strictly in the upper half
plane. -/
theorem matsubaraBosonFreq_im_pos {β : ℝ} (hβ : 0 < β) {m : ℤ} (hm : 1 ≤ m) :
    0 < (matsubaraBosonFreq β m).im := by
  rw [matsubaraBosonFreq_im]
  exact div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Int.cast_pos.mpr (by omega))) hβ

/-- For any nonzero real energy $\Omega \neq 0$, no bosonic Matsubara frequency coincides with
$\Omega$. -/
theorem matsubaraBosonFreq_ne_ofReal (β : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) (n : ℤ) :
    matsubaraBosonFreq β n ≠ (Ω : ℂ) := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [matsubaraBosonFreq_re, Complex.ofReal_re] at hre
  exact hΩ hre.symm

/-- For $\beta \neq 0$ and $m \neq 0$, $\mathrm{i}\omega_m + x - y \neq 0$ for all real $x, y$. -/
theorem matsubaraBosonFreq_add_sub_ne_zero_of_ne_zero {β : ℝ} (hβ : β ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (x y : ℝ) : matsubaraBosonFreq β m + (x : ℂ) - (y : ℂ) ≠ 0 := by
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.sub_im, Complex.add_im, matsubaraBosonFreq_im, Complex.ofReal_im, add_zero,
    sub_zero, Complex.zero_im] at him
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)) hβ him

/-- For $\beta \neq 0$ and $m \neq 0$, $\mathrm{i}\omega_m - x - y \neq 0$ for all real $x, y$. -/
theorem matsubaraBosonFreq_sub_sub_ne_zero_of_ne_zero {β : ℝ} (hβ : β ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (x y : ℝ) : matsubaraBosonFreq β m - (x : ℂ) - (y : ℂ) ≠ 0 := by
  simpa [sub_eq_add_neg] using matsubaraBosonFreq_add_sub_ne_zero_of_ne_zero hβ hm (-x) y

/-- For $\beta \neq 0$ and $\Omega_P \neq \Omega_M$,
$\mathrm{i}\omega_m + \Omega_P - \Omega_M \neq 0$ holds for every $m \in \mathbb{Z}$ (including
$m = 0$). -/
theorem matsubaraBosonFreq_add_sub_ne_zero_of_ne {β Ω_P Ω_M : ℝ} (hβ : β ≠ 0)
    (hΩ : Ω_P ≠ Ω_M) (m : ℤ) :
    matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ) ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [matsubaraBosonFreq_zero, zero_add, sub_ne_zero]
    exact mt Complex.ofReal_inj.mp hΩ
  · exact matsubaraBosonFreq_add_sub_ne_zero_of_ne_zero hβ hm Ω_P Ω_M

/-- For $\beta \neq 0$, $\Omega_P > 0$, and $\Omega_M > 0$, $\mathrm{i}\omega_m - \Omega_P -
\Omega_M \neq 0$ holds unconditionally for all $m \in \mathbb{Z}$. -/
theorem matsubaraBosonFreq_sub_sub_ne_zero {β Ω_P Ω_M : ℝ} (hβ : β ≠ 0) (hP : 0 < Ω_P)
    (hM : 0 < Ω_M) (m : ℤ) :
    matsubaraBosonFreq β m - (Ω_P : ℂ) - (Ω_M : ℂ) ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [matsubaraBosonFreq_zero, zero_sub, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  · exact matsubaraBosonFreq_sub_sub_ne_zero_of_ne_zero hβ hm Ω_P Ω_M

/-- Thermal periodicity $\mathrm{e}^{\beta\,\mathrm{i}\omega_m} = 1$ for $\beta \neq 0$ and all
$m \in \mathbb{Z}$. -/
theorem exp_mul_matsubaraBosonFreq {β : ℝ} (hβ : β ≠ 0) (m : ℤ) :
    Complex.exp ((β : ℂ) * matsubaraBosonFreq β m) = 1 := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hmul : (β : ℂ) * matsubaraBosonFreq β m = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [matsubaraBosonFreq_def]
    field_simp [hβc]
  rw [hmul]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- Kubo–Martin–Schwinger periodicity $n_{\mathrm{B}}(\beta, z + \mathrm{i}\omega_m) =
n_{\mathrm{B}}(\beta, z)$ for $\beta \neq 0$. -/
theorem boseDistribution_add_matsubaraBosonFreq {β : ℝ} (hβ : β ≠ 0) (z : ℂ) (m : ℤ) :
    boseDistribution β (z + matsubaraBosonFreq β m) = boseDistribution β z := by
  rw [boseDistribution_def, boseDistribution_def, mul_add, Complex.exp_add,
    exp_mul_matsubaraBosonFreq hβ m, mul_one]

/-- Evaluation $n_{\mathrm{B}}(\beta, \mathrm{i}\omega_m - \Omega) = -1 - n_{\mathrm{B}}(\beta,
\Omega)$ for $\beta > 0$ and $\Omega \neq 0$. -/
theorem boseDistribution_matsubaraBosonFreq_sub_ofReal {β Ω : ℝ} (hβ : 0 < β) (hΩ : Ω ≠ 0)
    (m : ℤ) :
    boseDistribution β (matsubaraBosonFreq β m - (Ω : ℂ)) =
      -1 - (Real.boseDistribution β Ω : ℂ) := by
  have hrew : matsubaraBosonFreq β m - (Ω : ℂ) = -(Ω : ℂ) + matsubaraBosonFreq β m := by ring
  rw [hrew, boseDistribution_add_matsubaraBosonFreq hβ.ne' (-(Ω : ℂ)) m, ← Complex.ofReal_neg,
    ← ofReal_boseDistribution, Real.boseDistribution_neg (mul_ne_zero hβ.ne' hΩ)]
  push_cast
  ring

/-! ### Exact bosonic Matsubara difference and even-pole summation -/

private lemma two_pi_I_div_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I / (β : ℂ)) ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hβ)

/-- Equivalence between $a / (2\pi\mathrm{i} / \beta) \in \mathbb{C} \setminus \mathbb{Z}$ and
avoidance of all bosonic Matsubara poles $\mathrm{i}\omega_n \neq a$ when $\beta \neq 0$. -/
theorem div_matsubaraUnit_mem_integerComplement_iff {β : ℝ} (hβ : β ≠ 0) (a : ℂ) :
    a / (2 * Real.pi * Complex.I / (β : ℂ)) ∈ integerComplement ↔
      ∀ n : ℤ, matsubaraBosonFreq β n ≠ a := by
  set c : ℂ := 2 * Real.pi * Complex.I / (β : ℂ)
  have hc : c ≠ 0 := two_pi_I_div_ne_zero hβ
  have hfreq : ∀ n : ℤ, matsubaraBosonFreq β n = c * (n : ℂ) := fun n ↦ by
    rw [matsubaraBosonFreq_def]; simp only [c]; ring
  rw [mem_integerComplement_iff, not_exists]
  refine forall_congr' fun n ↦ ?_
  rw [hfreq n]
  exact ⟨fun hne heq ↦ hne (by rw [← heq, mul_div_cancel_left₀ (n : ℂ) hc]),
    fun hne heq ↦ hne (by rw [heq, mul_div_cancel₀ a hc])⟩

private lemma exp_mul_ne_one_of_div_mem_integerComplement {β : ℝ} (hβ : β ≠ 0) {a : ℂ}
    (ha : a / (2 * Real.pi * Complex.I / (β : ℂ)) ∈ integerComplement) :
    Complex.exp ((β : ℂ) * a) ≠ 1 := by
  intro hexp
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨n, hn⟩
  have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  refine ha ⟨n, ?_⟩
  have hrew : a / (2 * Real.pi * Complex.I / (β : ℂ)) =
      ((β : ℂ) * a) / (2 * Real.pi * Complex.I) := by field_simp [h2pi, hβc]
  rw [hrew, hn, mul_div_cancel_right₀ (n : ℂ) h2pi]

private lemma neg_inv_unit_mul_pi_cot_eq {β : ℝ} (hβ : β ≠ 0) {a : ℂ}
    (ha : a / (2 * Real.pi * Complex.I / (β : ℂ)) ∈ integerComplement) :
    -(2 * (Real.pi : ℂ) * Complex.I / (β : ℂ))⁻¹ *
        ((Real.pi : ℂ) *
          Complex.cot ((Real.pi : ℂ) * (a / (2 * Real.pi * Complex.I / (β : ℂ))))) =
      -(β : ℂ) / 2 - (β : ℂ) * boseDistribution β a := by
  set w : ℂ := a / (2 * Real.pi * Complex.I / (β : ℂ))
  have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * w = (β : ℂ) * a := by
    simp only [w]; field_simp [h2pi, hβc]
  have hexp1 : Complex.exp ((β : ℂ) * a) ≠ 1 :=
    exp_mul_ne_one_of_div_mem_integerComplement hβ ha
  have h1sub : 1 - Complex.exp ((β : ℂ) * a) ≠ 0 := sub_ne_zero.mpr hexp1.symm
  have hexpsub : Complex.exp ((β : ℂ) * a) - 1 ≠ 0 := sub_ne_zero.mpr hexp1
  rw [Complex.cot_pi_eq_exp_ratio w, hexp_arg, boseDistribution_def]
  field_simp [hpi, hβc, Complex.I_ne_zero, h1sub, hexpsub]
  rw [Complex.I_sq]
  ring

/-- Exact bosonic Matsubara difference summation over $\mathbb{Z}$ under `integerComplement`
hypotheses: $\sum_{n \in \mathbb{Z}} ((\mathrm{i}\omega_n - a)^{-1} - (\mathrm{i}\omega_n -
b)^{-1}) = \beta (n_{\mathrm{B}}(\beta, b) - n_{\mathrm{B}}(\beta, a))$. -/
theorem hasSum_matsubaraBoson_sub_of_mem_integerComplement {β : ℝ} {a b : ℂ} (hβ : β ≠ 0)
    (ha : a / (2 * Real.pi * Complex.I / (β : ℂ)) ∈ integerComplement)
    (hb : b / (2 * Real.pi * Complex.I / (β : ℂ)) ∈ integerComplement) :
    HasSum (fun n : ℤ ↦ (matsubaraBosonFreq β n - a)⁻¹ - (matsubaraBosonFreq β n - b)⁻¹)
      ((β : ℂ) * (boseDistribution β b - boseDistribution β a)) := by
  set c : ℂ := 2 * Real.pi * Complex.I / (β : ℂ)
  set wa : ℂ := a / c
  set wb : ℂ := b / c
  have hc : c ≠ 0 := two_pi_I_div_ne_zero hβ
  have hcomb := ((TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast ha).sub
    (TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast hb)).mul_left (-c⁻¹)
  have hval : -c⁻¹ * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * wa) -
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * wb)) =
      (β : ℂ) * (boseDistribution β b - boseDistribution β a) := by
    rw [mul_sub, neg_inv_unit_mul_pi_cot_eq hβ ha, neg_inv_unit_mul_pi_cot_eq hβ hb]
    ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  have hwa_n : wa - (n : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using integerComplement_add_ne_zero ha (-n)
  have hwb_n : wb - (n : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using integerComplement_add_ne_zero hb (-n)
  have hfreq : matsubaraBosonFreq β n = c * (n : ℂ) := by
    rw [matsubaraBosonFreq_def]; simp only [c]; ring
  have hfa : matsubaraBosonFreq β n - a = -c * (wa - (n : ℂ)) := by
    rw [hfreq, ← mul_div_cancel₀ a hc]; simp only [wa]; ring
  have hfb : matsubaraBosonFreq β n - b = -c * (wb - (n : ℂ)) := by
    rw [hfreq, ← mul_div_cancel₀ b hc]; simp only [wb]; ring
  rw [hfa, hfb, show (1 / (wa - (n : ℂ)) + 1 / (n : ℂ)) - (1 / (wb - (n : ℂ)) + 1 / (n : ℂ)) =
      1 / (wa - (n : ℂ)) - 1 / (wb - (n : ℂ)) by ring]
  field_simp [hc, hwa_n, hwb_n]
  ring

/-- Exact bosonic Matsubara difference summation over $\mathbb{Z}$ for $\beta \neq 0$ and poles
$a, b \in \mathbb{C}$ avoiding the Matsubara lattice. -/
theorem hasSum_matsubaraBoson_sub {β : ℝ} {a b : ℂ} (hβ : β ≠ 0)
    (ha : ∀ n : ℤ, matsubaraBosonFreq β n ≠ a) (hb : ∀ n : ℤ, matsubaraBosonFreq β n ≠ b) :
    HasSum (fun n : ℤ ↦ (matsubaraBosonFreq β n - a)⁻¹ - (matsubaraBosonFreq β n - b)⁻¹)
      ((β : ℂ) * (boseDistribution β b - boseDistribution β a)) :=
  hasSum_matsubaraBoson_sub_of_mem_integerComplement hβ
    ((div_matsubaraUnit_mem_integerComplement_iff hβ a).mpr ha)
    ((div_matsubaraUnit_mem_integerComplement_iff hβ b).mpr hb)

/-- Summability of the bosonic Matsubara difference series over $\mathbb{Z}$. -/
theorem summable_matsubaraBoson_sub {β : ℝ} {a b : ℂ} (hβ : β ≠ 0)
    (ha : ∀ n : ℤ, matsubaraBosonFreq β n ≠ a) (hb : ∀ n : ℤ, matsubaraBosonFreq β n ≠ b) :
    Summable (fun n : ℤ ↦ (matsubaraBosonFreq β n - a)⁻¹ - (matsubaraBosonFreq β n - b)⁻¹) :=
  (hasSum_matsubaraBoson_sub hβ ha hb).summable

/-- Normalized bosonic Matsubara difference `tsum` identity
$\beta^{-1} \sum_{n \in \mathbb{Z}} ((\mathrm{i}\omega_n - a)^{-1} - (\mathrm{i}\omega_n -
b)^{-1}) = n_{\mathrm{B}}(\beta, b) - n_{\mathrm{B}}(\beta, a)$. -/
theorem tsum_matsubaraBoson_sub {β : ℝ} {a b : ℂ} (hβ : β ≠ 0)
    (ha : ∀ n : ℤ, matsubaraBosonFreq β n ≠ a) (hb : ∀ n : ℤ, matsubaraBosonFreq β n ≠ b) :
    (β : ℂ)⁻¹ * ∑' n : ℤ, ((matsubaraBosonFreq β n - a)⁻¹ - (matsubaraBosonFreq β n - b)⁻¹) =
      boseDistribution β b - boseDistribution β a := by
  rw [(hasSum_matsubaraBoson_sub hβ ha hb).tsum_eq,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hβ)]

/-- Exact `HasSum` formula for the even-pole bosonic Matsubara propagator sum
$\sum_{n \in \mathbb{Z}} 2\Omega / ((\mathrm{i}\omega_n)^2 - \Omega^2) = -\beta(1 + 2
n_{\mathrm{B}}(\beta, \Omega))$ for $\beta > 0$ and $\Omega > 0$. -/
theorem hasSum_matsubaraBoson_even_pole {β Ω : ℝ} (hβ : 0 < β) (hΩ : 0 < Ω) :
    HasSum (fun n : ℤ ↦ (2 * (Ω : ℂ)) / (matsubaraBosonFreq β n ^ 2 - (Ω : ℂ) ^ 2))
      (-(β : ℂ) * (1 + 2 * (Real.boseDistribution β Ω : ℂ))) := by
  have ha : ∀ n : ℤ, matsubaraBosonFreq β n ≠ (Ω : ℂ) := matsubaraBosonFreq_ne_ofReal β hΩ.ne'
  have hb : ∀ n : ℤ, matsubaraBosonFreq β n ≠ -(Ω : ℂ) := fun n ↦ by
    rw [← Complex.ofReal_neg]
    exact matsubaraBosonFreq_ne_ofReal β (neg_ne_zero.mpr hΩ.ne') n
  have hbase := hasSum_matsubaraBoson_sub hβ.ne' ha hb
  have hval : (β : ℂ) * (boseDistribution β (-(Ω : ℂ)) - boseDistribution β (Ω : ℂ)) =
      -(β : ℂ) * (1 + 2 * (Real.boseDistribution β Ω : ℂ)) := by
    rw [← Complex.ofReal_neg, ← ofReal_boseDistribution, ← ofReal_boseDistribution,
      Real.boseDistribution_neg (mul_ne_zero hβ.ne' hΩ.ne')]
    push_cast; ring
  rw [hval] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hsub : matsubaraBosonFreq β n - (Ω : ℂ) ≠ 0 := sub_ne_zero.mpr (ha n)
  have hadd : matsubaraBosonFreq β n + (Ω : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr (hb n)
  rw [sub_neg_eq_add, show matsubaraBosonFreq β n ^ 2 - (Ω : ℂ) ^ 2 =
      (matsubaraBosonFreq β n - (Ω : ℂ)) * (matsubaraBosonFreq β n + (Ω : ℂ)) by ring]
  field_simp [hsub, hadd]
  ring

/-- Summability of the even-pole bosonic Matsubara propagator series over $\mathbb{Z}$. -/
theorem summable_matsubaraBoson_even_pole {β Ω : ℝ} (hβ : 0 < β) (hΩ : 0 < Ω) :
    Summable (fun n : ℤ ↦ (2 * (Ω : ℂ)) / (matsubaraBosonFreq β n ^ 2 - (Ω : ℂ) ^ 2)) :=
  (hasSum_matsubaraBoson_even_pole hβ hΩ).summable

/-- Normalized `tsum` evaluation of the even-pole bosonic Matsubara propagator sum:
$\beta^{-1} \sum_{n \in \mathbb{Z}} 2\Omega / ((\mathrm{i}\omega_n)^2 - \Omega^2) = -(1 + 2
n_{\mathrm{B}}(\beta, \Omega))$. -/
theorem tsum_matsubaraBoson_even_pole {β Ω : ℝ} (hβ : 0 < β) (hΩ : 0 < Ω) :
    (β : ℂ)⁻¹ * ∑' n : ℤ, (2 * (Ω : ℂ)) / (matsubaraBosonFreq β n ^ 2 - (Ω : ℂ) ^ 2) =
      -(1 + 2 * (Real.boseDistribution β Ω : ℂ)) := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [(hasSum_matsubaraBoson_even_pole hβ hΩ).tsum_eq]
  field_simp [hβc]

/-! ### Exact bosonic Matsubara two-propagator convolution -/

/-- Exact `HasSum` evaluation of the two-propagator bosonic Matsubara convolution over
$\mathbb{Z}$ for $\beta > 0$, $\Omega_M > 0$, $\Omega_P > 0$, and external bosonic index $m$
satisfying $\mathrm{i}\omega_m + \Omega_P - \Omega_M \neq 0$ (while $\mathrm{i}\omega_m -
\Omega_P - \Omega_M \neq 0$ holds automatically by `matsubaraBosonFreq_sub_sub_ne_zero`). -/
theorem hasSum_matsubaraBoson_convolution {β Ω_M Ω_P : ℝ} (hβ : 0 < β) (hM : 0 < Ω_M)
    (hP : 0 < Ω_P) {m : ℤ} (hm : matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ) ≠ 0) :
    HasSum (fun n : ℤ ↦ (matsubaraBosonFreq β m - matsubaraBosonFreq β n - (Ω_M : ℂ))⁻¹ *
        ((2 * (Ω_P : ℂ)) / (matsubaraBosonFreq β n ^ 2 - (Ω_P : ℂ) ^ 2)))
      (-(β : ℂ) * (((Real.boseDistribution β Ω_P - Real.boseDistribution β Ω_M : ℝ) : ℂ) /
          (matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ)) +
        ((1 + Real.boseDistribution β Ω_P + Real.boseDistribution β Ω_M : ℝ) : ℂ) /
          (matsubaraBosonFreq β m - (Ω_P : ℂ) - (Ω_M : ℂ)))) := by
  have hm_sub : matsubaraBosonFreq β m - (Ω_P : ℂ) - (Ω_M : ℂ) ≠ 0 :=
    matsubaraBosonFreq_sub_sub_ne_zero hβ.ne' hP hM m
  have haP : ∀ n : ℤ, matsubaraBosonFreq β n ≠ (Ω_P : ℂ) := matsubaraBosonFreq_ne_ofReal β hP.ne'
  have hbP : ∀ n : ℤ, matsubaraBosonFreq β n ≠ -(Ω_P : ℂ) := fun n ↦ by
    rw [← Complex.ofReal_neg]
    exact matsubaraBosonFreq_ne_ofReal β (neg_ne_zero.mpr hP.ne') n
  have haM : ∀ n : ℤ, matsubaraBosonFreq β n ≠ matsubaraBosonFreq β m - (Ω_M : ℂ) := by
    intro n heq
    have hdiff : matsubaraBosonFreq β (n - m) = -(Ω_M : ℂ) := by
      rw [matsubaraBosonFreq_sub, heq]; ring
    rw [← Complex.ofReal_neg] at hdiff
    exact matsubaraBosonFreq_ne_ofReal β (neg_ne_zero.mpr hM.ne') (n - m) hdiff
  have hcomb := ((hasSum_matsubaraBoson_sub hβ.ne' haP haM).mul_left
      (matsubaraBosonFreq β m - (Ω_P : ℂ) - (Ω_M : ℂ))⁻¹).add
    ((hasSum_matsubaraBoson_sub hβ.ne' haM hbP).mul_left
      (matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ))⁻¹)
  have hval :
      (matsubaraBosonFreq β m - (Ω_P : ℂ) - (Ω_M : ℂ))⁻¹ *
          ((β : ℂ) * (boseDistribution β (matsubaraBosonFreq β m - (Ω_M : ℂ)) -
            boseDistribution β (Ω_P : ℂ))) +
        (matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ))⁻¹ *
          ((β : ℂ) * (boseDistribution β (-(Ω_P : ℂ)) -
            boseDistribution β (matsubaraBosonFreq β m - (Ω_M : ℂ)))) =
      -(β : ℂ) * (((Real.boseDistribution β Ω_P - Real.boseDistribution β Ω_M : ℝ) : ℂ) /
          (matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ)) +
        ((1 + Real.boseDistribution β Ω_P + Real.boseDistribution β Ω_M : ℝ) : ℂ) /
          (matsubaraBosonFreq β m - (Ω_P : ℂ) - (Ω_M : ℂ))) := by
    rw [boseDistribution_matsubaraBosonFreq_sub_ofReal hβ hM.ne' m, ← ofReal_boseDistribution,
      ← Complex.ofReal_neg, ← ofReal_boseDistribution,
      Real.boseDistribution_neg (mul_ne_zero hβ.ne' hP.ne')]
    push_cast
    field_simp [hm, hm_sub]
    ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  have hnP_sub : matsubaraBosonFreq β n - (Ω_P : ℂ) ≠ 0 := sub_ne_zero.mpr (haP n)
  have hnP_add : matsubaraBosonFreq β n + (Ω_P : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr (hbP n)
  have hnM : matsubaraBosonFreq β n - (matsubaraBosonFreq β m - (Ω_M : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (haM n)
  have hnM' : matsubaraBosonFreq β m - matsubaraBosonFreq β n - (Ω_M : ℂ) ≠ 0 :=
    fun h0 ↦ hnM (by linear_combination -h0)
  rw [sub_neg_eq_add, show matsubaraBosonFreq β n ^ 2 - (Ω_P : ℂ) ^ 2 =
      (matsubaraBosonFreq β n - (Ω_P : ℂ)) * (matsubaraBosonFreq β n + (Ω_P : ℂ)) by ring]
  field_simp [hm, hm_sub, hnP_sub, hnP_add, hnM, hnM']
  ring

/-- Summability of the two-propagator bosonic Matsubara convolution series over $\mathbb{Z}$. -/
theorem summable_matsubaraBoson_convolution {β Ω_M Ω_P : ℝ} (hβ : 0 < β) (hM : 0 < Ω_M)
    (hP : 0 < Ω_P) {m : ℤ} (hm : matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ) ≠ 0) :
    Summable (fun n : ℤ ↦ (matsubaraBosonFreq β m - matsubaraBosonFreq β n - (Ω_M : ℂ))⁻¹ *
      ((2 * (Ω_P : ℂ)) / (matsubaraBosonFreq β n ^ 2 - (Ω_P : ℂ) ^ 2))) :=
  (hasSum_matsubaraBoson_convolution hβ hM hP hm).summable

/-- Exact normalized `tsum` evaluation of the two-propagator bosonic Matsubara convolution:
$-\beta^{-1} \sum_{n \in \mathbb{Z}} (\mathrm{i}\omega_m - \mathrm{i}\omega_n - \Omega_M)^{-1}
\cdot 2\Omega_P / ((\mathrm{i}\omega_n)^2 - \Omega_P^2) = (n_{\mathrm{B}}(\beta, \Omega_P) -
n_{\mathrm{B}}(\beta, \Omega_M)) / (\mathrm{i}\omega_m + \Omega_P - \Omega_M) + (1 +
n_{\mathrm{B}}(\beta, \Omega_P) + n_{\mathrm{B}}(\beta, \Omega_M)) / (\mathrm{i}\omega_m -
\Omega_P - \Omega_M)$. -/
theorem tsum_matsubaraBoson_convolution {β Ω_M Ω_P : ℝ} (hβ : 0 < β) (hM : 0 < Ω_M)
    (hP : 0 < Ω_P) {m : ℤ} (hm : matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ) ≠ 0) :
    -(β : ℂ)⁻¹ * ∑' n : ℤ, (matsubaraBosonFreq β m - matsubaraBosonFreq β n - (Ω_M : ℂ))⁻¹ *
        ((2 * (Ω_P : ℂ)) / (matsubaraBosonFreq β n ^ 2 - (Ω_P : ℂ) ^ 2)) =
      ((Real.boseDistribution β Ω_P - Real.boseDistribution β Ω_M : ℝ) : ℂ) /
          (matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ)) +
        ((1 + Real.boseDistribution β Ω_P + Real.boseDistribution β Ω_M : ℝ) : ℂ) /
          (matsubaraBosonFreq β m - (Ω_P : ℂ) - (Ω_M : ℂ)) := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [(hasSum_matsubaraBoson_convolution hβ hM hP hm).tsum_eq]
  linear_combination ((((Real.boseDistribution β Ω_P - Real.boseDistribution β Ω_M : ℝ) : ℂ) /
        (matsubaraBosonFreq β m + (Ω_P : ℂ) - (Ω_M : ℂ)) +
      ((1 + Real.boseDistribution β Ω_P + Real.boseDistribution β Ω_M : ℝ) : ℂ) /
        (matsubaraBosonFreq β m - (Ω_P : ℂ) - (Ω_M : ℂ)))) *
    inv_mul_cancel₀ hβc

/-! ### Two-pole retarded kernels and upper-half-plane continuation uniqueness -/

/-- The two-pole meromorphic Green's kernel $K(z) = A_1 / (z - E_1) + A_2 / (z - E_2)$ with real
poles $E_1, E_2$ and real spectral weights $A_1, A_2$. -/
noncomputable def twoPoleKernel (A₁ A₂ E₁ E₂ : ℝ) (z : ℂ) : ℂ :=
  (A₁ : ℂ) / (z - E₁) + (A₂ : ℂ) / (z - E₂)

/-- Definitional unfolding of `Complex.twoPoleKernel`. -/
theorem twoPoleKernel_def (A₁ A₂ E₁ E₂ : ℝ) (z : ℂ) :
    twoPoleKernel A₁ A₂ E₁ E₂ z = (A₁ : ℂ) / (z - E₁) + (A₂ : ℂ) / (z - E₂) := by
  rfl

@[simp]
theorem twoPoleKernel_apply (A₁ A₂ E₁ E₂ : ℝ) (z : ℂ) :
    twoPoleKernel A₁ A₂ E₁ E₂ z = (A₁ : ℂ) / (z - E₁) + (A₂ : ℂ) / (z - E₂) := by
  rfl

private lemma sub_ofReal_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) (E : ℝ) :
    z - (E : ℂ) ≠ 0 := by
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
  linarith

/-- Every `Complex.twoPoleKernel` with real poles is complex-differentiable at each point of the
open upper half plane $\{z \in \mathbb{C} \mid \mathrm{Im}\, z > 0\}$. -/
theorem differentiableAt_twoPoleKernel (A₁ A₂ E₁ E₂ : ℝ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (twoPoleKernel A₁ A₂ E₁ E₂) z := by
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (A₁ : ℂ) / (w - E₁)) z :=
    (differentiableAt_const (A₁ : ℂ)).div
      (differentiableAt_id.sub (differentiableAt_const (E₁ : ℂ)))
      (sub_ofReal_ne_zero_of_im_pos hz E₁)
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ (A₂ : ℂ) / (w - E₂)) z :=
    (differentiableAt_const (A₂ : ℂ)).div
      (differentiableAt_id.sub (differentiableAt_const (E₂ : ℂ)))
      (sub_ofReal_ne_zero_of_im_pos hz E₂)
  exact hd1.add hd2

/-- Every `Complex.twoPoleKernel` with real poles is holomorphic on the open upper half plane
$\{z \in \mathbb{C} \mid \mathrm{Im}\, z > 0\}$. -/
theorem differentiableOn_twoPoleKernel (A₁ A₂ E₁ E₂ : ℝ) :
    DifferentiableOn ℂ (twoPoleKernel A₁ A₂ E₁ E₂) {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (differentiableAt_twoPoleKernel A₁ A₂ E₁ E₂ hz).differentiableWithinAt

private lemma twoPoleKernel_linear_eq_zero {A₁ A₂ A₁' A₂' E₁ E₂ : ℝ} {z : ℂ} (hz : 0 < z.im)
    (h : twoPoleKernel A₁ A₂ E₁ E₂ z = twoPoleKernel A₁' A₂' E₁ E₂ z) :
    (((A₁ : ℂ) - (A₁' : ℂ)) + ((A₂ : ℂ) - (A₂' : ℂ))) * z -
      (((A₁ : ℂ) - (A₁' : ℂ)) * E₂ + ((A₂ : ℂ) - (A₂' : ℂ)) * E₁) = 0 := by
  have hzE₁ := sub_ofReal_ne_zero_of_im_pos hz E₁
  have hzE₂ := sub_ofReal_ne_zero_of_im_pos hz E₂
  have hsub : ((A₁ : ℂ) - (A₁' : ℂ)) / (z - E₁) + ((A₂ : ℂ) - (A₂' : ℂ)) / (z - E₂) = 0 := by
    simp only [twoPoleKernel_def] at h
    linear_combination h
  have hmul := congrArg (fun w : ℂ ↦ w * ((z - E₁) * (z - E₂))) hsub
  simp only [zero_mul] at hmul
  rwa [show (((A₁ : ℂ) - (A₁' : ℂ)) / (z - E₁) + ((A₂ : ℂ) - (A₂' : ℂ)) / (z - E₂)) *
        ((z - E₁) * (z - E₂)) =
      (((A₁ : ℂ) - (A₁' : ℂ)) + ((A₂ : ℂ) - (A₂' : ℂ))) * z -
        (((A₁ : ℂ) - (A₁' : ℂ)) * E₂ + ((A₂ : ℂ) - (A₂' : ℂ)) * E₁) by
    field_simp [hzE₁, hzE₂]; ring] at hmul

/-- Two `Complex.twoPoleKernel`s with fixed distinct real poles $E_1 \neq E_2$ that agree at two
distinct points $z_1 \neq z_2$ in the open upper half plane have identical spectral weights
$A_1 = A_1'$ and $A_2 = A_2'$. -/
theorem twoPoleKernel_residues_eq_of_eq_at_two_pts {A₁ A₂ A₁' A₂' E₁ E₂ : ℝ} (hE : E₁ ≠ E₂)
    {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (hz : z₁ ≠ z₂)
    (h₁ : twoPoleKernel A₁ A₂ E₁ E₂ z₁ = twoPoleKernel A₁' A₂' E₁ E₂ z₁)
    (h₂ : twoPoleKernel A₁ A₂ E₁ E₂ z₂ = twoPoleKernel A₁' A₂' E₁ E₂ z₂) :
    A₁ = A₁' ∧ A₂ = A₂' := by
  have heq1 := twoPoleKernel_linear_eq_zero hz₁ h₁
  have heq2 := twoPoleKernel_linear_eq_zero hz₂ h₂
  set d₁ : ℂ := (A₁ : ℂ) - (A₁' : ℂ)
  set d₂ : ℂ := (A₂ : ℂ) - (A₂' : ℂ)
  have hsum_mul : (d₁ + d₂) * (z₁ - z₂) = 0 := by linear_combination heq1 - heq2
  have hsum : d₁ + d₂ = 0 := (mul_eq_zero.mp hsum_mul).resolve_right (sub_ne_zero.mpr hz)
  have hd₁_mul : d₁ * ((E₁ : ℂ) - (E₂ : ℂ)) = 0 := by
    linear_combination heq1 - z₁ * hsum + (E₁ : ℂ) * hsum
  have hd₁ : d₁ = 0 :=
    (mul_eq_zero.mp hd₁_mul).resolve_right (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hE))
  have hd₂ : d₂ = 0 := by linear_combination hsum - hd₁
  exact ⟨Complex.ofReal_inj.mp (sub_eq_zero.mp hd₁), Complex.ofReal_inj.mp (sub_eq_zero.mp hd₂)⟩

/-- Two `Complex.twoPoleKernel`s with fixed distinct real poles $E_1 \neq E_2$ that agree at two
distinct upper-half-plane points coincide everywhere on $\mathbb{C}$. -/
theorem twoPoleKernel_eq_of_eq_at_two_pts {A₁ A₂ A₁' A₂' E₁ E₂ : ℝ} (hE : E₁ ≠ E₂)
    {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (hz : z₁ ≠ z₂)
    (h₁ : twoPoleKernel A₁ A₂ E₁ E₂ z₁ = twoPoleKernel A₁' A₂' E₁ E₂ z₁)
    (h₂ : twoPoleKernel A₁ A₂ E₁ E₂ z₂ = twoPoleKernel A₁' A₂' E₁ E₂ z₂) (z : ℂ) :
    twoPoleKernel A₁ A₂ E₁ E₂ z = twoPoleKernel A₁' A₂' E₁ E₂ z := by
  obtain ⟨rfl, rfl⟩ := twoPoleKernel_residues_eq_of_eq_at_two_pts hE hz₁ hz₂ hz h₁ h₂
  rfl

/-- If two `Complex.twoPoleKernel`s with fixed distinct real poles $E_1 \neq E_2$ agree at all
positive bosonic Matsubara frequencies $\mathrm{i}\omega_m$ ($m \ge 1$, $\beta > 0$), then their
spectral weights coincide: $A_1 = A_1'$ and $A_2 = A_2'$. -/
theorem twoPoleKernel_residues_eq_of_eq_on_matsubaraBosonFreq {A₁ A₂ A₁' A₂' E₁ E₂ β : ℝ}
    (hβ : 0 < β) (hE : E₁ ≠ E₂)
    (hm : ∀ m : ℤ, 1 ≤ m →
      twoPoleKernel A₁ A₂ E₁ E₂ (matsubaraBosonFreq β m) =
        twoPoleKernel A₁' A₂' E₁ E₂ (matsubaraBosonFreq β m)) :
    A₁ = A₁' ∧ A₂ = A₂' := by
  have hz₁ : 0 < (matsubaraBosonFreq β 1).im := matsubaraBosonFreq_im_pos hβ le_rfl
  have hz₂ : 0 < (matsubaraBosonFreq β 2).im := matsubaraBosonFreq_im_pos hβ (by omega)
  have hne : matsubaraBosonFreq β 1 ≠ matsubaraBosonFreq β 2 := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [matsubaraBosonFreq_im, Int.cast_one, Int.cast_ofNat] at him
    have hpos : 0 < 2 * Real.pi / β := div_pos (mul_pos two_pos Real.pi_pos) hβ
    have hsub : 2 * Real.pi * 2 / β - 2 * Real.pi * 1 / β = 2 * Real.pi / β := by ring
    linarith
  exact twoPoleKernel_residues_eq_of_eq_at_two_pts hE hz₁ hz₂ hne
    (hm 1 le_rfl) (hm 2 (by omega))

/-- Baym–Mermin continuation uniqueness on the upper half plane: two `Complex.twoPoleKernel`s with
distinct real poles $E_1 \neq E_2$ agreeing at all positive bosonic Matsubara frequencies
$\mathrm{i}\omega_m$ ($m \ge 1$, $\beta > 0$) agree identically on $\{z \in \mathbb{C} \mid
\mathrm{Im}\, z > 0\}$. -/
theorem twoPoleKernel_eqOn_upperHalfPlane_of_eq_on_matsubaraBosonFreq {A₁ A₂ A₁' A₂' E₁ E₂ β : ℝ}
    (hβ : 0 < β) (hE : E₁ ≠ E₂)
    (hm : ∀ m : ℤ, 1 ≤ m →
      twoPoleKernel A₁ A₂ E₁ E₂ (matsubaraBosonFreq β m) =
        twoPoleKernel A₁' A₂' E₁ E₂ (matsubaraBosonFreq β m)) :
    Set.EqOn (twoPoleKernel A₁ A₂ E₁ E₂) (twoPoleKernel A₁' A₂' E₁ E₂) {z : ℂ | 0 < z.im} := by
  obtain ⟨rfl, rfl⟩ := twoPoleKernel_residues_eq_of_eq_on_matsubaraBosonFreq hβ hE hm
  exact Set.eqOn_refl _ _

/-- Retarded real-frequency continuation uniqueness: two `Complex.twoPoleKernel`s with distinct
real poles $E_1 \neq E_2$ agreeing at all positive bosonic Matsubara frequencies
$\mathrm{i}\omega_m$ ($m \ge 1$, $\beta > 0$) agree at all retarded points
$\omega + \mathrm{i}\eta$ ($\omega \in \mathbb{R}$, $\eta > 0$). -/
theorem twoPoleKernel_retarded_eq_of_eq_on_matsubaraBosonFreq {A₁ A₂ A₁' A₂' E₁ E₂ β : ℝ}
    (hβ : 0 < β) (hE : E₁ ≠ E₂)
    (hm : ∀ m : ℤ, 1 ≤ m →
      twoPoleKernel A₁ A₂ E₁ E₂ (matsubaraBosonFreq β m) =
        twoPoleKernel A₁' A₂' E₁ E₂ (matsubaraBosonFreq β m))
    (ω : ℝ) {η : ℝ} (hη : 0 < η) :
    twoPoleKernel A₁ A₂ E₁ E₂ ((ω : ℂ) + Complex.I * (η : ℂ)) =
      twoPoleKernel A₁' A₂' E₁ E₂ ((ω : ℂ) + Complex.I * (η : ℂ)) := by
  refine twoPoleKernel_eqOn_upperHalfPlane_of_eq_on_matsubaraBosonFreq hβ hE hm ?_
  simp [hη]

end Complex
