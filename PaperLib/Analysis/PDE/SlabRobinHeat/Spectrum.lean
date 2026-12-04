module

public import PaperLib.Analysis.PDE.SlabRobinHeat.GreenFunction
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Theory of the 1D Robin Sturm--Liouville Problem on a Finite Slab

Develops the complete spectral theory of the one-dimensional Robin Sturm--Liouville problem on
$[0, w]$ with positive boundary transfer coefficients $H_1, H_2 > 0$: imaginary-axis confinement
of all complex zeros of the characteristic denominator, equivalence with the real secular equation
and monotonic phase angle $\theta(\lambda)$, existence, uniqueness, strict ordering, and
$(n\pi/w, (n+1)\pi/w)$ containment of the eigenvalue sequence $(\lambda_n)_{n \in \mathbb{N}}$, the
thin-slab limit $\lim_{w \to 0^+} w \lambda_0(w)^2 = H_1 + H_2$, $L^2(0, w)$ orthogonality and
exact closed-form $L^2$ norm of the Robin eigenfunctions, and the complex derivative of the
characteristic denominator.

## Main declarations

* `PDE.robinCharDenom`, `PDE.robinSecular`, `PDE.robinCharDenom_I_mul`,
  `PDE.re_eq_zero_of_robinCharDenom_eq_zero`, `PDE.robinCharDenom_ofReal_ne_zero`,
  `PDE.robinCharDenom_eq_zero_iff_exists_robinSecular_eq_zero`,
  `PDE.tan_mul_eq_of_robinSecular_eq_zero`: characteristic denominator, real secular equation,
  imaginary-axis confinement of complex roots, and tangent characterization.
* `PDE.robinPhase`, `PDE.robinEigenval`, `PDE.robinEigenval_pos`,
  `PDE.robinSecular_robinEigenval`, `PDE.robinEigenval_mem_Ioo`,
  `PDE.strictMono_robinEigenval`, `PDE.existsUnique_robinEigenval`,
  `PDE.tendsto_mul_robinEigenval_zero_sq`: strictly monotone phase angle, unique eigenvalue
  sequence $\lambda_n \in (n\pi/w, (n+1)\pi/w)$, completeness of positive roots, and thin-slab
  fundamental mode asymptotics.
* `PDE.robinEigenfunLeft`, `PDE.robinEigenfunRight`,
  `PDE.deriv_deriv_robinEigenfunLeft_add`, `PDE.deriv_robinEigenfunLeft_zero`,
  `PDE.deriv_robinEigenfunLeft_right`, `PDE.robinEigenfunRight_eq_mul_robinEigenfunLeft`,
  `PDE.integral_robinEigenfunLeft_mul_eq_zero`, `PDE.integral_robinEigenfunLeft_sq_eq`,
  `PDE.integral_robinEigenfunLeft_sq_pos`, `PDE.hasDerivAt_robinCharDenom`: left and right Robin
  eigenfunctions, Sturm--Liouville ODE and Robin boundary conditions, $L^2(0, w)$ orthogonality,
  exact $L^2$-norm antiderivative and positivity, and complex derivative of `PDE.robinCharDenom`.
-/

public section

noncomputable section

namespace PDE

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### 1. Characteristic & Secular Functions and Complete Root Classification -/

section RootClassification

/-- Characteristic exponential denominator
$(\beta + H_1)(\beta + H_2) e^{\beta w} - (\beta - H_1)(\beta - H_2) e^{-\beta w}$
for the 1D Robin Sturm--Liouville problem on $[0, w]$. -/
@[expose]
def robinCharDenom (w H₁ H₂ : ℝ) (β : ℂ) : ℂ :=
  (β + H₁) * (β + H₂) * Complex.exp (β * w) -
    (β - H₁) * (β - H₂) * Complex.exp (-β * w)

/-- Definitional equation for `PDE.robinCharDenom`. -/
theorem robinCharDenom_def (w H₁ H₂ : ℝ) (β : ℂ) :
    robinCharDenom w H₁ H₂ β =
      (β + H₁) * (β + H₂) * Complex.exp (β * w) -
        (β - H₁) * (β - H₂) * Complex.exp (-β * w) := rfl

@[simp, grind =]
theorem robinCharDenom_zero (w H₁ H₂ : ℝ) : robinCharDenom w H₁ H₂ 0 = 0 := by
  simp [robinCharDenom]

@[simp, grind =]
theorem robinCharDenom_neg (w H₁ H₂ : ℝ) (β : ℂ) :
    robinCharDenom w H₁ H₂ (-β) = -robinCharDenom w H₁ H₂ β := by
  simp only [robinCharDenom]
  ring_nf

/-- Real secular function
$(\lambda^2 - H_1 H_2)\sin(\lambda w) - (H_1 + H_2)\lambda \cos(\lambda w)$
governing the Robin eigenvalues $\lambda$ on $[0, w]$. -/
@[expose]
def robinSecular (w H₁ H₂ lam : ℝ) : ℝ :=
  (lam ^ 2 - H₁ * H₂) * Real.sin (lam * w) - (H₁ + H₂) * lam * Real.cos (lam * w)

/-- Definitional equation for `PDE.robinSecular`. -/
theorem robinSecular_def (w H₁ H₂ lam : ℝ) :
    robinSecular w H₁ H₂ lam =
      (lam ^ 2 - H₁ * H₂) * Real.sin (lam * w) -
        (H₁ + H₂) * lam * Real.cos (lam * w) := rfl

@[simp, grind =]
theorem robinSecular_zero (w H₁ H₂ : ℝ) : robinSecular w H₁ H₂ 0 = 0 := by
  simp [robinSecular]

@[simp, grind =]
theorem robinSecular_neg (w H₁ H₂ lam : ℝ) :
    robinSecular w H₁ H₂ (-lam) = -robinSecular w H₁ H₂ lam := by
  simp only [robinSecular, neg_mul, Real.sin_neg, Real.cos_neg]
  ring

/-- Along the imaginary axis $\beta = i\lambda$, the characteristic denominator reduces to
$-2i$ times the real secular function. -/
theorem robinCharDenom_I_mul (w H₁ H₂ lam : ℝ) :
    robinCharDenom w H₁ H₂ (Complex.I * lam) = -2 * Complex.I * robinSecular w H₁ H₂ lam := by
  simp only [robinCharDenom, robinSecular]
  have h1 : Complex.I * (lam : ℂ) * (w : ℂ) = ((lam * w : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : -(Complex.I * (lam : ℂ)) * (w : ℂ) = ((-(lam * w) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  rw [hI3]
  ring

private lemma re_eq_zero_of_robinCharDenom_eq_zero_pos {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) {β : ℂ}
    (hβ : robinCharDenom w H₁ H₂ β = 0) (hx : 0 < β.re) : False := by
  have heq : (β + H₁) * (β + H₂) * Complex.exp (β * w) =
      (β - H₁) * (β - H₂) * Complex.exp (-β * w) := sub_eq_zero.mp hβ
  have hnorm : ‖(β + H₁) * (β + H₂) * Complex.exp (β * w)‖ ^ 2 =
      ‖(β - H₁) * (β - H₂) * Complex.exp (-β * w)‖ ^ 2 := by rw [heq]
  simp only [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul] at hnorm
  push_cast at hnorm
  have hre1 : (β * (w : ℂ)).re = β.re * w := by simp
  have hre2 : (-β * (w : ℂ)).re = -(β.re * w) := by simp
  rw [hre1, hre2] at hnorm
  have hn1 : ‖β + (H₁ : ℂ)‖ ^ 2 = (β.re + H₁) ^ 2 + β.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hn2 : ‖β + (H₂ : ℂ)‖ ^ 2 = (β.re + H₂) ^ 2 + β.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hm1 : ‖β - (H₁ : ℂ)‖ ^ 2 = (β.re - H₁) ^ 2 + β.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hm2 : ‖β - (H₂ : ℂ)‖ ^ 2 = (β.re - H₂) ^ 2 + β.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [hn1, hn2, hm1, hm2] at hnorm
  have ha1 : (β.re - H₁) ^ 2 + β.im ^ 2 < (β.re + H₁) ^ 2 + β.im ^ 2 := by nlinarith
  have ha2 : (β.re - H₂) ^ 2 + β.im ^ 2 < (β.re + H₂) ^ 2 + β.im ^ 2 := by nlinarith
  have hexp : Real.exp (2 * -(β.re * w)) < Real.exp (2 * (β.re * w)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hprod1 : ((β.re - H₁) ^ 2 + β.im ^ 2) * ((β.re - H₂) ^ 2 + β.im ^ 2) <
      ((β.re + H₁) ^ 2 + β.im ^ 2) * ((β.re + H₂) ^ 2 + β.im ^ 2) :=
    mul_lt_mul' ha1.le ha2 (by positivity) (by positivity)
  have hprod2 : ((β.re - H₁) ^ 2 + β.im ^ 2) * ((β.re - H₂) ^ 2 + β.im ^ 2) *
      Real.exp (2 * -(β.re * w)) <
      ((β.re + H₁) ^ 2 + β.im ^ 2) * ((β.re + H₂) ^ 2 + β.im ^ 2) *
      Real.exp (2 * (β.re * w)) :=
    mul_lt_mul' hprod1.le hexp (by positivity) (by positivity)
  linarith

/-- **Imaginary-axis confinement**: for $w > 0$ and $H_1, H_2 > 0$, every complex zero $\beta$
of `PDE.robinCharDenom` has $\mathrm{Re}(\beta) = 0$. -/
theorem re_eq_zero_of_robinCharDenom_eq_zero {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) {β : ℂ}
    (hβ : robinCharDenom w H₁ H₂ β = 0) : β.re = 0 := by
  rcases lt_trichotomy β.re 0 with hx | hx | hx
  · exfalso
    have hneg : robinCharDenom w H₁ H₂ (-β) = 0 := by rw [robinCharDenom_neg, hβ, neg_zero]
    exact re_eq_zero_of_robinCharDenom_eq_zero_pos hw hH₁ hH₂ hneg (neg_pos.mpr hx)
  · exact hx
  · exfalso
    exact re_eq_zero_of_robinCharDenom_eq_zero_pos hw hH₁ hH₂ hβ hx

/-- For $w > 0$ and $H_1, H_2 > 0$, `PDE.robinCharDenom` has no nonzero real zeros. -/
theorem robinCharDenom_ofReal_ne_zero {w H₁ H₂ x : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hx : x ≠ 0) :
    robinCharDenom w H₁ H₂ (x : ℂ) ≠ 0 := by
  intro h
  have hre := re_eq_zero_of_robinCharDenom_eq_zero hw hH₁ hH₂ h
  simp only [Complex.ofReal_re] at hre
  exact hx hre

/-- Complete complex root classification: for $w > 0$ and $H_1, H_2 > 0$, $\beta \in \mathbb{C}$
satisfies `robinCharDenom w H₁ H₂ β = 0` if and only if $\beta = i\lambda$ for some real zero
$\lambda$ of `PDE.robinSecular`. -/
theorem robinCharDenom_eq_zero_iff_exists_robinSecular_eq_zero {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (β : ℂ) :
    robinCharDenom w H₁ H₂ β = 0 ↔
      ∃ lam : ℝ, β = Complex.I * lam ∧ robinSecular w H₁ H₂ lam = 0 := by
  constructor
  · intro hβ
    have hre := re_eq_zero_of_robinCharDenom_eq_zero hw hH₁ hH₂ hβ
    refine ⟨β.im, ?_, ?_⟩
    · apply Complex.ext <;> simp [hre]
    · have h1 : β = Complex.I * β.im := by apply Complex.ext <;> simp [hre]
      rw [h1, robinCharDenom_I_mul] at hβ
      have hmul : -(2 : ℂ) * Complex.I ≠ 0 := by simp
      have hcast : ((robinSecular w H₁ H₂ β.im : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hβ).resolve_left hmul
      exact Complex.ofReal_eq_zero.mp hcast
  · rintro ⟨lam, rfl, hsec⟩
    rw [robinCharDenom_I_mul, hsec, Complex.ofReal_zero, mul_zero]

/-- Whenever $\lambda$ solves `robinSecular w H₁ H₂ lam = 0` and $\lambda^2 \neq H_1 H_2$, one has
$\cos(\lambda w) \neq 0$ and $\tan(\lambda w) = \frac{(H_1 + H_2)\lambda}{\lambda^2 - H_1 H_2}$. -/
theorem tan_mul_eq_of_robinSecular_eq_zero {w H₁ H₂ lam : ℝ}
    (hsec : robinSecular w H₁ H₂ lam = 0) (hne : lam ^ 2 ≠ H₁ * H₂) :
    Real.cos (lam * w) ≠ 0 ∧
      Real.tan (lam * w) = (H₁ + H₂) * lam / (lam ^ 2 - H₁ * H₂) := by
  have heq : (lam ^ 2 - H₁ * H₂) * Real.sin (lam * w) =
      (H₁ + H₂) * lam * Real.cos (lam * w) := sub_eq_zero.mp hsec
  have hsub : lam ^ 2 - H₁ * H₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcos : Real.cos (lam * w) ≠ 0 := by
    intro hc
    rw [hc, mul_zero] at heq
    have hs : Real.sin (lam * w) = 0 := (mul_eq_zero.mp heq).resolve_left hsub
    have hpyth := Real.sin_sq_add_cos_sq (lam * w)
    rw [hs, hc] at hpyth
    norm_num at hpyth
  refine ⟨hcos, ?_⟩
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hsub]
  linarith

/-- Converse tangent characterization: if
$\tan(\lambda w) = \frac{(H_1 + H_2)\lambda}{\lambda^2 - H_1 H_2}$ with $\cos(\lambda w) \neq 0$
and $\lambda^2 \neq H_1 H_2$, then `robinSecular w H₁ H₂ lam = 0`. -/
theorem robinSecular_eq_zero_of_tan_mul_eq {w H₁ H₂ lam : ℝ}
    (hcos : Real.cos (lam * w) ≠ 0) (hne : lam ^ 2 ≠ H₁ * H₂)
    (htan : Real.tan (lam * w) = (H₁ + H₂) * lam / (lam ^ 2 - H₁ * H₂)) :
    robinSecular w H₁ H₂ lam = 0 := by
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos (sub_ne_zero.mpr hne)] at htan
  rw [robinSecular]
  linarith

end RootClassification

/-! ### 2. Phase Function, Eigenvalue Sequence, Strict Ordering & Thin-Slab Limit -/

section Eigenvalues

/-- Strictly increasing spectral phase function
$\theta_{w, H_1, H_2}(\lambda) = \lambda w - \arctan(H_1 / \lambda) - \arctan(H_2 / \lambda)$
on $(0, \infty)$. -/
@[expose]
def robinPhase (w H₁ H₂ lam : ℝ) : ℝ :=
  lam * w - Real.arctan (H₁ / lam) - Real.arctan (H₂ / lam)

/-- Definitional equation for `PDE.robinPhase`. -/
theorem robinPhase_def (w H₁ H₂ lam : ℝ) :
    robinPhase w H₁ H₂ lam =
      lam * w - Real.arctan (H₁ / lam) - Real.arctan (H₂ / lam) := rfl

private lemma hasDerivAt_arctan_const_div {H lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan (H / t)) (-H / (lam ^ 2 + H ^ 2)) lam := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ H / t) (-H / lam ^ 2) lam := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' lam).inv hlam).const_mul H
  have harc := hdiv.arctan
  refine harc.congr_deriv ?_
  field_simp

/-- Derivative of `PDE.robinPhase` at any $\lambda \neq 0$:
$\theta'(\lambda) = w + \frac{H_1}{\lambda^2 + H_1^2} + \frac{H_2}{\lambda^2 + H_2^2}$. -/
theorem hasDerivAt_robinPhase (w H₁ H₂ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (robinPhase w H₁ H₂)
      (w + H₁ / (lam ^ 2 + H₁ ^ 2) + H₂ / (lam ^ 2 + H₂ ^ 2)) lam := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * w) w lam := by
    simpa using (hasDerivAt_id' lam).mul_const w
  have h2 := hasDerivAt_arctan_const_div (H := H₁) hlam
  have h3 := hasDerivAt_arctan_const_div (H := H₂) hlam
  exact ((h1.sub h2).sub h3).congr_deriv (by ring)

/-- For $w > 0$ and $H_1, H_2 > 0$, `PDE.robinPhase` is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_robinPhase {w H₁ H₂ : ℝ} (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) :
    StrictMonoOn (robinPhase w H₁ H₂) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx
  have hxw : x * w < y * w := mul_lt_mul_of_pos_right hxy hw
  have ha1 : Real.arctan (H₁ / y) < Real.arctan (H₁ / x) :=
    Real.arctan_strictMono (div_lt_div_of_pos_left hH₁ hx_pos hxy)
  have ha2 : Real.arctan (H₂ / y) < Real.arctan (H₂ / x) :=
    Real.arctan_strictMono (div_lt_div_of_pos_left hH₂ hx_pos hxy)
  rw [robinPhase, robinPhase]
  linarith

/-- For any $w, H_1, H_2 \in \mathbb{R}$, `PDE.robinPhase` is continuous on $(0, \infty)$. -/
theorem continuousOn_robinPhase (w H₁ H₂ : ℝ) :
    ContinuousOn (robinPhase w H₁ H₂) (Set.Ioi 0) := by
  intro lam hlam
  exact (hasDerivAt_robinPhase w H₁ H₂ (ne_of_gt hlam)).continuousAt.continuousWithinAt

private lemma sin_arctan_const_div {H lam : ℝ} (hlam : 0 < lam) :
    Real.sin (Real.arctan (H / lam)) = H / Real.sqrt (lam ^ 2 + H ^ 2) := by
  rw [Real.sin_arctan]
  have hsq : Real.sqrt (1 + (H / lam) ^ 2) = Real.sqrt (lam ^ 2 + H ^ 2) / lam := by
    rw [show 1 + (H / lam) ^ 2 = (lam ^ 2 + H ^ 2) / lam ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hlam.le]
  rw [hsq]
  field_simp

private lemma cos_arctan_const_div {H lam : ℝ} (hlam : 0 < lam) :
    Real.cos (Real.arctan (H / lam)) = lam / Real.sqrt (lam ^ 2 + H ^ 2) := by
  rw [Real.cos_arctan]
  have hsq : Real.sqrt (1 + (H / lam) ^ 2) = Real.sqrt (lam ^ 2 + H ^ 2) / lam := by
    rw [show 1 + (H / lam) ^ 2 = (lam ^ 2 + H ^ 2) / lam ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hlam.le]
  rw [hsq]
  field_simp

/-- Exact trigonometric factorization of the secular function for $\lambda > 0$:
$S_{w, H_1, H_2}(\lambda) = \sqrt{(\lambda^2 + H_1^2)(\lambda^2 + H_2^2)}
\sin(\theta_{w, H_1, H_2}(\lambda))$. -/
theorem robinSecular_eq_sqrt_mul_sin_robinPhase (w H₁ H₂ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    robinSecular w H₁ H₂ lam =
      Real.sqrt ((lam ^ 2 + H₁ ^ 2) * (lam ^ 2 + H₂ ^ 2)) *
        Real.sin (robinPhase w H₁ H₂ lam) := by
  rw [robinPhase, sub_sub, Real.sin_sub, Real.sin_add, Real.cos_add]
  rw [sin_arctan_const_div hlam, cos_arctan_const_div hlam,
    sin_arctan_const_div hlam, cos_arctan_const_div hlam]
  have hsqrt : Real.sqrt (lam ^ 2 + H₁ ^ 2) * Real.sqrt (lam ^ 2 + H₂ ^ 2) =
      Real.sqrt ((lam ^ 2 + H₁ ^ 2) * (lam ^ 2 + H₂ ^ 2)) :=
    (Real.sqrt_mul (by positivity) (lam ^ 2 + H₂ ^ 2)).symm
  have hpos1 : 0 < Real.sqrt (lam ^ 2 + H₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : 0 < Real.sqrt (lam ^ 2 + H₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [robinSecular, ← hsqrt]
  field_simp

/-- For $\lambda > 0$, `robinSecular w H₁ H₂ lam = 0` if and only if
$\sin(\theta_{w, H_1, H_2}(\lambda)) = 0$. -/
theorem robinSecular_eq_zero_iff_sin_robinPhase_eq_zero (w H₁ H₂ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    robinSecular w H₁ H₂ lam = 0 ↔ Real.sin (robinPhase w H₁ H₂ lam) = 0 := by
  rw [robinSecular_eq_sqrt_mul_sin_robinPhase w H₁ H₂ hlam]
  have hpos : 0 < Real.sqrt ((lam ^ 2 + H₁ ^ 2) * (lam ^ 2 + H₂ ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  simp [hpos.ne']

/-- Phase-angle enclosure: for $H_1, H_2 > 0$ and $\lambda > 0$,
$\theta_{w, H_1, H_2}(\lambda) \in (\lambda w - \pi, \lambda w)$. -/
theorem robinPhase_mem_Ioo {w H₁ H₂ lam : ℝ}
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hlam : 0 < lam) :
    robinPhase w H₁ H₂ lam ∈ Set.Ioo (lam * w - Real.pi) (lam * w) := by
  have ha1 : 0 < Real.arctan (H₁ / lam) := Real.arctan_pos.mpr (div_pos hH₁ hlam)
  have ha2 : 0 < Real.arctan (H₂ / lam) := Real.arctan_pos.mpr (div_pos hH₂ hlam)
  have hb1 : Real.arctan (H₁ / lam) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hb2 : Real.arctan (H₂ / lam) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  rw [robinPhase, Set.mem_Ioo]
  constructor <;> linarith

/-- For $w > 0$, $H_1, H_2 > 0$, and $\lambda > 0$, `robinSecular w H₁ H₂ lam = 0` if and only if
$\theta_{w, H_1, H_2}(\lambda) = n\pi$ for some $n \in \mathbb{N}$. -/
theorem robinSecular_eq_zero_iff_exists_robinPhase_eq {w H₁ H₂ lam : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hlam : 0 < lam) :
    robinSecular w H₁ H₂ lam = 0 ↔ ∃ n : ℕ, robinPhase w H₁ H₂ lam = (n : ℝ) * Real.pi := by
  rw [robinSecular_eq_zero_iff_sin_robinPhase_eq_zero w H₁ H₂ hlam, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hmem := robinPhase_mem_Ioo (w := w) hH₁ hH₂ hlam
    have hlw : 0 < lam * w := mul_pos hlam hw
    have hk_gt : (-1 : ℝ) * Real.pi < (k : ℝ) * Real.pi := by linarith [hmem.1]
    have hk_lt : (-1 : ℝ) < (k : ℝ) := (mul_lt_mul_iff_left₀ Real.pi_pos).mp hk_gt
    have hk_nonneg : (0 : ℤ) ≤ k := by
      have : (-1 : ℤ) < k := by exact_mod_cast hk_lt
      omega
    lift k to ℕ using hk_nonneg
    exact ⟨k, hk.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℤ), hn.symm⟩

private lemma existsUnique_pos_robinPhase_eq {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (n : ℕ) :
    ∃! lam : ℝ, 0 < lam ∧ robinPhase w H₁ H₂ lam = (n : ℝ) * Real.pi := by
  set b : ℝ := ((n : ℝ) + 1) * Real.pi / w
  have hb_pos : 0 < b := by positivity
  have hb_gt : (n : ℝ) * Real.pi < robinPhase w H₁ H₂ b := by
    have hmem := robinPhase_mem_Ioo (w := w) hH₁ hH₂ hb_pos
    have hbw : b * w = ((n : ℝ) + 1) * Real.pi := by
      dsimp [b]; field_simp
    linarith [hmem.1]
  set a : ℝ := if n = 0 then min (Real.pi / (4 * w)) (min H₁ H₂) else (n : ℝ) * Real.pi / w
  have ha_pos : 0 < a := by
    by_cases hn : n = 0
    · simp only [a, hn, ↓reduceIte]
      exact lt_min (by positivity) (lt_min hH₁ hH₂)
    · simp only [a, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      positivity
  have ha_lt : robinPhase w H₁ H₂ a < (n : ℝ) * Real.pi := by
    by_cases hn : n = 0
    · simp only [a, hn, ↓reduceIte, Nat.cast_zero, zero_mul]
      set c := min (Real.pi / (4 * w)) (min H₁ H₂)
      have hc_pos : 0 < c := lt_min (by positivity) (lt_min hH₁ hH₂)
      have hc_w : c * w ≤ Real.pi / 4 := by
        have h1 : c ≤ Real.pi / (4 * w) := min_le_left _ _
        calc
          c * w ≤ (Real.pi / (4 * w)) * w := mul_le_mul_of_nonneg_right h1 hw.le
          _ = Real.pi / 4 := by field_simp
      have hc_H₁ : 1 ≤ H₁ / c := by
        have h1 : c ≤ H₁ := le_trans (min_le_right _ _) (min_le_left _ _)
        exact (one_le_div hc_pos).mpr h1
      have hc_H₂ : 1 ≤ H₂ / c := by
        have h2 : c ≤ H₂ := le_trans (min_le_right _ _) (min_le_right _ _)
        exact (one_le_div hc_pos).mpr h2
      have harc1 : Real.pi / 4 ≤ Real.arctan (H₁ / c) := by
        simpa using Real.arctan_mono hc_H₁
      have harc2 : Real.pi / 4 ≤ Real.arctan (H₂ / c) := by
        simpa using Real.arctan_mono hc_H₂
      rw [robinPhase]
      linarith [Real.pi_pos]
    · have ha_eq : a = (n : ℝ) * Real.pi / w := by simp [a, hn]
      have ha_pos' : 0 < (n : ℝ) * Real.pi / w := ha_eq ▸ ha_pos
      have hmem := robinPhase_mem_Ioo (w := w) hH₁ hH₂ ha_pos'
      have haw : ((n : ℝ) * Real.pi / w) * w = (n : ℝ) * Real.pi := by field_simp
      rw [ha_eq]
      linarith [hmem.2]
  have hab : a < b := by
    by_contra! hba
    have hmono := (strictMonoOn_robinPhase hw hH₁ hH₂).monotoneOn hb_pos ha_pos hba
    linarith
  have hcont : ContinuousOn (robinPhase w H₁ H₂) (Set.Icc a b) :=
    (continuousOn_robinPhase w H₁ H₂).mono fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Ioo hab.le hcont ⟨ha_lt, hb_gt⟩
  refine ⟨lam, ⟨lt_trans ha_pos hlam_mem.1, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hlam'_eq⟩
  exact (strictMonoOn_robinPhase hw hH₁ hH₂).injOn hlam'_pos (lt_trans ha_pos hlam_mem.1)
    (hlam'_eq.trans hlam_eq.symm)

/-- The $n$-th positive Robin eigenvalue $\lambda_n(w, H_1, H_2)$ ($n \in \mathbb{N}$), defined as
the unique $\lambda > 0$ satisfying $\theta_{w, H_1, H_2}(\lambda) = n\pi$. -/
def robinEigenval (w H₁ H₂ : ℝ) (n : ℕ) : ℝ :=
  Classical.epsilon fun lam : ℝ ↦ 0 < lam ∧ robinPhase w H₁ H₂ lam = (n : ℝ) * Real.pi

/-- Positivity of `PDE.robinEigenval`. -/
theorem robinEigenval_pos {w H₁ H₂ : ℝ} (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (n : ℕ) :
    0 < robinEigenval w H₁ H₂ n := by
  obtain ⟨lam, hlam, _⟩ := existsUnique_pos_robinPhase_eq hw hH₁ hH₂ n
  exact (Classical.epsilon_spec
    (p := fun lam : ℝ ↦ 0 < lam ∧ robinPhase w H₁ H₂ lam = (n : ℝ) * Real.pi) ⟨lam, hlam⟩).1

/-- Phase quantization $\theta_{w, H_1, H_2}(\lambda_n) = n\pi$ for `PDE.robinEigenval`. -/
@[simp, grind =]
theorem robinPhase_robinEigenval {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (n : ℕ) :
    robinPhase w H₁ H₂ (robinEigenval w H₁ H₂ n) = (n : ℝ) * Real.pi := by
  obtain ⟨lam, hlam, _⟩ := existsUnique_pos_robinPhase_eq hw hH₁ hH₂ n
  exact (Classical.epsilon_spec
    (p := fun lam : ℝ ↦ 0 < lam ∧ robinPhase w H₁ H₂ lam = (n : ℝ) * Real.pi) ⟨lam, hlam⟩).2

/-- Every `PDE.robinEigenval` is a zero of `PDE.robinSecular`. -/
@[simp, grind =]
theorem robinSecular_robinEigenval {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (n : ℕ) :
    robinSecular w H₁ H₂ (robinEigenval w H₁ H₂ n) = 0 :=
  (robinSecular_eq_zero_iff_exists_robinPhase_eq hw hH₁ hH₂
    (robinEigenval_pos hw hH₁ hH₂ n)).mpr ⟨n, robinPhase_robinEigenval hw hH₁ hH₂ n⟩

/-- Interval containment $\lambda_n(w, H_1, H_2) \in \bigl(\frac{n\pi}{w}, \frac{(n+1)\pi}{w}\bigr)$
for every $n \in \mathbb{N}$. -/
theorem robinEigenval_mem_Ioo {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (n : ℕ) :
    robinEigenval w H₁ H₂ n ∈
      Set.Ioo ((n : ℝ) * Real.pi / w) (((n : ℝ) + 1) * Real.pi / w) := by
  have hpos := robinEigenval_pos hw hH₁ hH₂ n
  have hmem := robinPhase_mem_Ioo (w := w) hH₁ hH₂ hpos
  rw [robinPhase_robinEigenval hw hH₁ hH₂ n, Set.mem_Ioo] at hmem
  rw [Set.mem_Ioo, div_lt_iff₀ hw, lt_div_iff₀ hw]
  constructor <;> linarith

/-- Strict monotonicity $m < n \implies \lambda_m(w, H_1, H_2) < \lambda_n(w, H_1, H_2)$. -/
theorem strictMono_robinEigenval {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) :
    StrictMono (robinEigenval w H₁ H₂) := by
  intro m n hmn
  by_contra! hle
  have hmono := (strictMonoOn_robinPhase hw hH₁ hH₂).monotoneOn
    (robinEigenval_pos hw hH₁ hH₂ n) (robinEigenval_pos hw hH₁ hH₂ m) hle
  rw [robinPhase_robinEigenval hw hH₁ hH₂ n, robinPhase_robinEigenval hw hH₁ hH₂ m] at hmono
  have hlt : (m : ℝ) * Real.pi < (n : ℝ) * Real.pi :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) Real.pi_pos
  linarith

/-- **Exhaustiveness and uniqueness of positive Robin eigenvalues**: for $w > 0$ and
$H_1, H_2 > 0$, every positive root $\lambda > 0$ of `robinSecular w H₁ H₂ lam = 0` equals
`robinEigenval w H₁ H₂ n` for a unique $n \in \mathbb{N}$. -/
theorem existsUnique_robinEigenval {w H₁ H₂ lam : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hlam : 0 < lam) (hsec : robinSecular w H₁ H₂ lam = 0) :
    ∃! n : ℕ, lam = robinEigenval w H₁ H₂ n := by
  obtain ⟨n, hn⟩ := (robinSecular_eq_zero_iff_exists_robinPhase_eq hw hH₁ hH₂ hlam).mp hsec
  have hlam_eq : lam = robinEigenval w H₁ H₂ n :=
    (strictMonoOn_robinPhase hw hH₁ hH₂).injOn hlam (robinEigenval_pos hw hH₁ hH₂ n)
      (hn.trans (robinPhase_robinEigenval hw hH₁ hH₂ n).symm)
  refine ⟨n, hlam_eq, ?_⟩
  rintro m hm
  exact (strictMono_robinEigenval hw hH₁ hH₂).injective (hm.symm.trans hlam_eq)

/-- Unique root of `PDE.robinSecular` in each spectral band
$\bigl(\frac{n\pi}{w}, \frac{(n+1)\pi}{w}\bigr)$. -/
theorem existsUnique_robinEigenval_mem_Ioo {w H₁ H₂ : ℝ}
    (hw : 0 < w) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (n : ℕ) :
    ∃! lam : ℝ, robinSecular w H₁ H₂ lam = 0 ∧
      lam ∈ Set.Ioo ((n : ℝ) * Real.pi / w) (((n : ℝ) + 1) * Real.pi / w) := by
  refine ⟨robinEigenval w H₁ H₂ n,
    ⟨robinSecular_robinEigenval hw hH₁ hH₂ n, robinEigenval_mem_Ioo hw hH₁ hH₂ n⟩, ?_⟩
  rintro lam ⟨hsec, hmem⟩
  have hn_nonneg : 0 ≤ (n : ℝ) * Real.pi / w := by positivity
  have hlam_pos : 0 < lam := lt_of_le_of_lt hn_nonneg hmem.1
  obtain ⟨m, rfl⟩ := (existsUnique_robinEigenval hw hH₁ hH₂ hlam_pos hsec).exists
  have hm_mem := robinEigenval_mem_Ioo hw hH₁ hH₂ m
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · have hle : ((m : ℝ) + 1) * Real.pi / w ≤ (n : ℝ) * Real.pi / w := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hmn
    linarith [hm_mem.2, hmem.1]
  · rfl
  · have hle : ((n : ℝ) + 1) * Real.pi / w ≤ (m : ℝ) * Real.pi / w := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hnm
    linarith [hmem.2, hm_mem.1]

/-- Divergence $\lambda_0(w, H_1, H_2) \to +\infty$ of the fundamental Robin eigenvalue in the
thin-slab limit $w \to 0^+$. -/
theorem tendsto_robinEigenval_zero_nhdsGT_zero {H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) :
    Tendsto (fun w : ℝ ↦ robinEigenval w H₁ H₂ 0) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set c := Real.arctan (H₁ / M') + Real.arctan (H₂ / M')
  have hc_pos : 0 < c := add_pos (Real.arctan_pos.mpr (div_pos hH₁ hM'_pos))
    (Real.arctan_pos.mpr (div_pos hH₂ hM'_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨c / M', by positivity, fun w hw_ball hw_pos ↦ ?_⟩
  have hw_lt : w < c / M' := by
    have habs : |w| < c / M' := by simpa [Real.dist_eq] using hw_ball
    exact lt_of_le_of_lt (le_abs_self w) habs
  set lam := robinEigenval w H₁ H₂ 0
  have hlam_pos : 0 < lam := robinEigenval_pos hw_pos hH₁ hH₂ 0
  have hphase := robinPhase_robinEigenval hw_pos hH₁ hH₂ 0
  simp only [robinPhase, Nat.cast_zero, zero_mul] at hphase
  have hmul_eq : lam * w = Real.arctan (H₁ / lam) + Real.arctan (H₂ / lam) := by linarith
  by_contra! hlt_M
  have hle_M' : lam ≤ M' := le_trans hlt_M.le (le_max_left M 1)
  have harc1 : Real.arctan (H₁ / M') ≤ Real.arctan (H₁ / lam) :=
    Real.arctan_mono (div_le_div_of_nonneg_left hH₁.le hlam_pos hle_M')
  have harc2 : Real.arctan (H₂ / M') ≤ Real.arctan (H₂ / lam) :=
    Real.arctan_mono (div_le_div_of_nonneg_left hH₂.le hlam_pos hle_M')
  have h1 : c ≤ lam * w := by linarith
  have h2 : lam * w ≤ M' * w := mul_le_mul_of_nonneg_right hle_M' (le_of_lt hw_pos)
  have h3 : M' * w < c := (lt_div_iff₀' hM'_pos).mp hw_lt
  linarith

private lemma tendsto_mul_arctan_div_atTop (H : ℝ) :
    Tendsto (fun x : ℝ ↦ x * Real.arctan (H / x)) atTop (𝓝 H) := by
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.arctan (H * u)) H 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).const_mul H
    simpa using h.arctan
  have hslope : Tendsto (fun u : ℝ ↦ Real.arctan (H * u) / u) (𝓝[≠] 0) (𝓝 H) := by
    have h0 : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.arctan (H * u)) (𝓝[≠] 0) (𝓝 H) := by
      simpa [slope_def_field] using hderiv.tendsto_slope_zero
    exact h0.congr fun u ↦ by ring
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ inv_ne_zero (ne_of_gt hx))
  refine (hslope.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  simp [div_eq_mul_inv, mul_comm]

/-- **Thin-slab fundamental mode asymptotics**: for fixed $H_1, H_2 > 0$,
$\lim_{w \to 0^+} w \lambda_0(w, H_1, H_2)^2 = H_1 + H_2$. -/
theorem tendsto_mul_robinEigenval_zero_sq {H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) :
    Tendsto (fun w : ℝ ↦ w * robinEigenval w H₁ H₂ 0 ^ 2) (𝓝[>] 0) (𝓝 (H₁ + H₂)) := by
  have htop := tendsto_robinEigenval_zero_nhdsGT_zero hH₁ hH₂
  have ht1 := (tendsto_mul_arctan_div_atTop H₁).comp htop
  have ht2 := (tendsto_mul_arctan_div_atTop H₂).comp htop
  refine (ht1.add ht2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw_pos : 0 < w := hw
  have hphase := robinPhase_robinEigenval hw_pos hH₁ hH₂ 0
  simp only [robinPhase, Nat.cast_zero, zero_mul] at hphase
  set lam := robinEigenval w H₁ H₂ 0
  have hmul : lam * w = Real.arctan (H₁ / lam) + Real.arctan (H₂ / lam) := by linarith
  calc
    lam * Real.arctan (H₁ / lam) + lam * Real.arctan (H₂ / lam)
      = lam * (Real.arctan (H₁ / lam) + Real.arctan (H₂ / lam)) := by ring
    _ = lam * (lam * w) := by rw [hmul]
    _ = w * lam ^ 2 := by ring

end Eigenvalues

/-! ### 3. Robin Eigenfunctions, $L^2$-Orthogonality & Normalization -/

section Eigenfunctions

/-- Left-normalized Robin eigenfunction
$\phi_\lambda(z) = H_1 \sin(\lambda z) + \lambda \cos(\lambda z)$. -/
@[expose]
def robinEigenfunLeft (H₁ lam z : ℝ) : ℝ :=
  H₁ * Real.sin (lam * z) + lam * Real.cos (lam * z)

/-- Definitional equation for `PDE.robinEigenfunLeft`. -/
theorem robinEigenfunLeft_def (H₁ lam z : ℝ) :
    robinEigenfunLeft H₁ lam z = H₁ * Real.sin (lam * z) + lam * Real.cos (lam * z) := rfl

@[simp, grind =]
theorem robinEigenfunLeft_zero (H₁ lam : ℝ) : robinEigenfunLeft H₁ lam 0 = lam := by
  simp [robinEigenfunLeft]

/-- Right-normalized Robin eigenfunction
$\psi_\lambda(z) = H_2 \sin(\lambda(w - z)) + \lambda \cos(\lambda(w - z))$. -/
@[expose]
def robinEigenfunRight (w H₂ lam z : ℝ) : ℝ :=
  H₂ * Real.sin (lam * (w - z)) + lam * Real.cos (lam * (w - z))

/-- Definitional equation for `PDE.robinEigenfunRight`. -/
theorem robinEigenfunRight_def (w H₂ lam z : ℝ) :
    robinEigenfunRight w H₂ lam z =
      H₂ * Real.sin (lam * (w - z)) + lam * Real.cos (lam * (w - z)) := rfl

@[simp, grind =]
theorem robinEigenfunRight_self (w H₂ lam : ℝ) : robinEigenfunRight w H₂ lam w = lam := by
  simp [robinEigenfunRight]

/-- Smoothness of `PDE.robinEigenfunLeft`. -/
theorem contDiff_robinEigenfunLeft (H₁ lam : ℝ) :
    ContDiff ℝ ⊤ (robinEigenfunLeft H₁ lam) := by
  unfold robinEigenfunLeft
  fun_prop

/-- Smoothness of `PDE.robinEigenfunRight`. -/
theorem contDiff_robinEigenfunRight (w H₂ lam : ℝ) :
    ContDiff ℝ ⊤ (robinEigenfunRight w H₂ lam) := by
  unfold robinEigenfunRight
  fun_prop

/-- Continuity of `PDE.robinEigenfunLeft`. -/
@[continuity, fun_prop]
theorem continuous_robinEigenfunLeft (H₁ lam : ℝ) :
    Continuous (robinEigenfunLeft H₁ lam) :=
  (contDiff_robinEigenfunLeft H₁ lam).continuous

/-- Continuity of `PDE.robinEigenfunRight`. -/
@[continuity, fun_prop]
theorem continuous_robinEigenfunRight (w H₂ lam : ℝ) :
    Continuous (robinEigenfunRight w H₂ lam) :=
  (contDiff_robinEigenfunRight w H₂ lam).continuous

/-- First derivative of `PDE.robinEigenfunLeft`. -/
theorem hasDerivAt_robinEigenfunLeft (H₁ lam z : ℝ) :
    HasDerivAt (robinEigenfunLeft H₁ lam)
      (lam * (H₁ * Real.cos (lam * z) - lam * Real.sin (lam * z))) z := by
  have h1 := ((hasDerivAt_id' z).const_mul lam).sin.const_mul H₁
  have h2 := ((hasDerivAt_id' z).const_mul lam).cos.const_mul lam
  exact (h1.add h2).congr_deriv (by ring)

/-- Pointwise derivative formula for `PDE.robinEigenfunLeft`. -/
theorem deriv_robinEigenfunLeft (H₁ lam z : ℝ) :
    deriv (robinEigenfunLeft H₁ lam) z =
      lam * (H₁ * Real.cos (lam * z) - lam * Real.sin (lam * z)) :=
  (hasDerivAt_robinEigenfunLeft H₁ lam z).deriv

/-- Second derivative of `PDE.robinEigenfunLeft`. -/
theorem hasDerivAt_deriv_robinEigenfunLeft (H₁ lam z : ℝ) :
    HasDerivAt (deriv (robinEigenfunLeft H₁ lam))
      (-lam ^ 2 * robinEigenfunLeft H₁ lam z) z := by
  have hfun : deriv (robinEigenfunLeft H₁ lam) =
      fun t : ℝ ↦ lam * (H₁ * Real.cos (lam * t) - lam * Real.sin (lam * t)) :=
    funext (deriv_robinEigenfunLeft H₁ lam)
  rw [hfun]
  have h1 := ((hasDerivAt_id' z).const_mul lam).cos.const_mul H₁
  have h2 := ((hasDerivAt_id' z).const_mul lam).sin.const_mul lam
  refine ((h1.sub h2).const_mul lam).congr_deriv ?_
  rw [robinEigenfunLeft]
  ring

/-- Second-order Sturm--Liouville ODE $\phi_\lambda''(z) + \lambda^2 \phi_\lambda(z) = 0$. -/
theorem deriv_deriv_robinEigenfunLeft_add (H₁ lam z : ℝ) :
    deriv (deriv (robinEigenfunLeft H₁ lam)) z + lam ^ 2 * robinEigenfunLeft H₁ lam z = 0 := by
  rw [(hasDerivAt_deriv_robinEigenfunLeft H₁ lam z).deriv]
  ring

/-- Left Robin boundary condition $\phi_\lambda'(0) = H_1 \phi_\lambda(0)$. -/
theorem deriv_robinEigenfunLeft_zero (H₁ lam : ℝ) :
    deriv (robinEigenfunLeft H₁ lam) 0 = H₁ * robinEigenfunLeft H₁ lam 0 := by
  rw [deriv_robinEigenfunLeft, robinEigenfunLeft_zero]
  simp [mul_comm]

/-- Right Robin boundary condition $\phi_\lambda'(w) = -H_2 \phi_\lambda(w)$ at any root of
`PDE.robinSecular`. -/
theorem deriv_robinEigenfunLeft_right {w H₁ H₂ lam : ℝ}
    (hsec : robinSecular w H₁ H₂ lam = 0) :
    deriv (robinEigenfunLeft H₁ lam) w = -H₂ * robinEigenfunLeft H₁ lam w := by
  rw [deriv_robinEigenfunLeft, robinEigenfunLeft]
  rw [robinSecular] at hsec
  linarith

/-- Proportionality between `PDE.robinEigenfunRight` and `PDE.robinEigenfunLeft`
at any nonzero root of `PDE.robinSecular`. -/
theorem robinEigenfunRight_eq_mul_robinEigenfunLeft {w H₁ H₂ lam : ℝ}
    (hlam : lam ≠ 0) (hsec : robinSecular w H₁ H₂ lam = 0) (z : ℝ) :
    robinEigenfunRight w H₂ lam z =
      ((H₂ * Real.sin (lam * w) + lam * Real.cos (lam * w)) / lam) *
        robinEigenfunLeft H₁ lam z := by
  rw [robinEigenfunRight, robinEigenfunLeft, mul_sub, Real.sin_sub, Real.cos_sub,
    div_mul_eq_mul_div, eq_div_iff hlam]
  rw [robinSecular] at hsec
  linear_combination Real.sin (lam * z) * hsec

/-- **$L^2(0, w)$ orthogonality**: distinct positive roots $\lambda_1 \neq \lambda_2$ of
`PDE.robinSecular` satisfy $\int_0^w \phi_{\lambda_1}(z)\phi_{\lambda_2}(z)\,dz = 0$. -/
theorem integral_robinEigenfunLeft_mul_eq_zero {w H₁ H₂ lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hne : lam₁ ≠ lam₂)
    (hsec₁ : robinSecular w H₁ H₂ lam₁ = 0) (hsec₂ : robinSecular w H₁ H₂ lam₂ = 0) :
    ∫ z in (0 : ℝ)..w, robinEigenfunLeft H₁ lam₁ z * robinEigenfunLeft H₁ lam₂ z = 0 := by
  set W : ℝ → ℝ := fun z ↦
    deriv (robinEigenfunLeft H₁ lam₁) z * robinEigenfunLeft H₁ lam₂ z -
      robinEigenfunLeft H₁ lam₁ z * deriv (robinEigenfunLeft H₁ lam₂) z
  have hW : ∀ z : ℝ, HasDerivAt W
      ((lam₂ ^ 2 - lam₁ ^ 2) * (robinEigenfunLeft H₁ lam₁ z * robinEigenfunLeft H₁ lam₂ z)) z := by
    intro z
    have d1 := (hasDerivAt_deriv_robinEigenfunLeft H₁ lam₁ z).mul
      (hasDerivAt_robinEigenfunLeft H₁ lam₂ z)
    have d2 := (hasDerivAt_robinEigenfunLeft H₁ lam₁ z).mul
      (hasDerivAt_deriv_robinEigenfunLeft H₁ lam₂ z)
    refine (d1.sub d2).congr_deriv ?_
    rw [← deriv_robinEigenfunLeft H₁ lam₁ z, ← deriv_robinEigenfunLeft H₁ lam₂ z]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hW z)
    ((by fun_prop : Continuous fun z : ℝ ↦
      (lam₂ ^ 2 - lam₁ ^ 2) * (robinEigenfunLeft H₁ lam₁ z * robinEigenfunLeft H₁ lam₂ z)
    ).intervalIntegrable 0 w)
  rw [intervalIntegral.integral_const_mul] at hint
  have hW0 : W 0 = 0 := by
    dsimp [W]
    rw [deriv_robinEigenfunLeft_zero, deriv_robinEigenfunLeft_zero]
    ring
  have hWw : W w = 0 := by
    dsimp [W]
    rw [deriv_robinEigenfunLeft_right hsec₁, deriv_robinEigenfunLeft_right hsec₂]
    ring
  rw [hWw, hW0, sub_zero] at hint
  have hdiff : lam₂ ^ 2 - lam₁ ^ 2 ≠ 0 := by
    have h1 : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have h2 : lam₂ + lam₁ ≠ 0 := by linarith
    rw [show lam₂ ^ 2 - lam₁ ^ 2 = (lam₂ - lam₁) * (lam₂ + lam₁) by ring]
    exact mul_ne_zero h1 h2
  exact (mul_eq_zero.mp hint).resolve_left hdiff

/-- Exact antiderivative evaluation of $\int_0^w \phi_\lambda(u)^2\,du$ for $\lambda \neq 0$. -/
theorem integral_robinEigenfunLeft_sq_eq (w H₁ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ∫ u in (0 : ℝ)..w, (robinEigenfunLeft H₁ lam u) ^ 2 =
      ((H₁ ^ 2 + lam ^ 2) / 2) * w +
        ((lam ^ 2 - H₁ ^ 2) / (4 * lam)) * Real.sin (2 * lam * w) +
        (H₁ / 2) * (1 - Real.cos (2 * lam * w)) := by
  set F : ℝ → ℝ := fun u ↦
    ((H₁ ^ 2 + lam ^ 2) / 2) * u +
      ((lam ^ 2 - H₁ ^ 2) / (4 * lam)) * Real.sin (2 * lam * u) -
      (H₁ / 2) * Real.cos (2 * lam * u)
  have hF : ∀ u : ℝ, HasDerivAt F ((robinEigenfunLeft H₁ lam u) ^ 2) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ ((H₁ ^ 2 + lam ^ 2) / 2) * t)
        ((H₁ ^ 2 + lam ^ 2) / 2) u := by
      simpa using (hasDerivAt_id' u).const_mul ((H₁ ^ 2 + lam ^ 2) / 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ ((lam ^ 2 - H₁ ^ 2) / (4 * lam)) * Real.sin (2 * lam * t))
        (((lam ^ 2 - H₁ ^ 2) / (4 * lam)) * (Real.cos (2 * lam * u) * (2 * lam))) u := by
      simpa using (((hasDerivAt_id' u).const_mul (2 * lam)).sin).const_mul
        ((lam ^ 2 - H₁ ^ 2) / (4 * lam))
    have h3 : HasDerivAt (fun t : ℝ ↦ (H₁ / 2) * Real.cos (2 * lam * t))
        ((H₁ / 2) * (-Real.sin (2 * lam * u) * (2 * lam))) u := by
      simpa using (((hasDerivAt_id' u).const_mul (2 * lam)).cos).const_mul (H₁ / 2)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    have hcos2 : Real.cos (2 * lam * u) = Real.cos (lam * u) ^ 2 - Real.sin (lam * u) ^ 2 := by
      rw [mul_assoc, Real.cos_two_mul]
      linear_combination Real.sin_sq_add_cos_sq (lam * u)
    have hsin2 : Real.sin (2 * lam * u) = 2 * Real.sin (lam * u) * Real.cos (lam * u) := by
      rw [mul_assoc, Real.sin_two_mul]
    have hpyth : Real.sin (lam * u) ^ 2 + Real.cos (lam * u) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (lam * u)
    rw [hcos2, hsin2, robinEigenfunLeft]
    field_simp
    linear_combination -4 * (H₁ ^ 2 + lam ^ 2) * hpyth
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u)
    ((by fun_prop : Continuous fun u : ℝ ↦ (robinEigenfunLeft H₁ lam u) ^ 2).intervalIntegrable
      0 w)
  rw [hint]
  dsimp [F]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero]
  ring

/-- Positivity $\int_0^w \phi_\lambda(u)^2\,du > 0$ for $w > 0$ and $\lambda > 0$. -/
theorem integral_robinEigenfunLeft_sq_pos {w H₁ lam : ℝ} (hw : 0 < w) (hlam : 0 < lam) :
    0 < ∫ u in (0 : ℝ)..w, (robinEigenfunLeft H₁ lam u) ^ 2 := by
  set f : ℝ → ℝ := fun u ↦ (robinEigenfunLeft H₁ lam u) ^ 2
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 = lam ^ 2 := by simp [f]
  have hlt_half : lam ^ 2 / 2 < lam ^ 2 := half_lt_self (sq_pos_of_pos hlam)
  have hball : ∀ᶠ u in 𝓝 (0 : ℝ), lam ^ 2 / 2 < f u :=
    hf_cont.continuousAt.eventually (by rw [hf0]; exact lt_mem_nhds hlt_half)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hball
  set ε := min w (δ / 2)
  have hε_pos : 0 < ε := lt_min hw (by positivity)
  have hε_le_w : ε ≤ w := min_le_left _ _
  have hsplit : (∫ u in (0 : ℝ)..w, f u) =
      (∫ u in (0 : ℝ)..ε, f u) + (∫ u in ε..w, f u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 ε) (hf_cont.intervalIntegrable ε w)).symm
  have hleft : ε * (lam ^ 2 / 2) ≤ ∫ u in (0 : ℝ)..ε, f u := by
    have hconst : (∫ _ in (0 : ℝ)..ε, lam ^ 2 / 2) = ε * (lam ^ 2 / 2) := by
      simp
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hε_pos.le
      intervalIntegrable_const (hf_cont.intervalIntegrable 0 ε) fun u hu ↦ ?_
    have hu_ball : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    exact (hδ hu_ball).le
  have hright : 0 ≤ ∫ u in ε..w, f u :=
    intervalIntegral.integral_nonneg hε_le_w fun u _ ↦ sq_nonneg _
  have hpos1 : 0 < ε * (lam ^ 2 / 2) := by positivity
  linarith

/-- Complex derivative of `PDE.robinCharDenom` at any $\beta \in \mathbb{C}$. -/
theorem hasDerivAt_robinCharDenom (w H₁ H₂ : ℝ) (β : ℂ) :
    HasDerivAt (robinCharDenom w H₁ H₂)
      (((2 * β + H₁ + H₂) + w * (β + H₁) * (β + H₂)) * Complex.exp (β * w) -
        ((2 * β - H₁ - H₂) - w * (β - H₁) * (β - H₂)) * Complex.exp (-β * w)) β := by
  have hp1 : HasDerivAt (fun t : ℂ ↦ (t + H₁) * (t + H₂)) (2 * β + H₁ + H₂) β := by
    have ha := (hasDerivAt_id' β).add_const (H₁ : ℂ)
    have hb := (hasDerivAt_id' β).add_const (H₂ : ℂ)
    exact (ha.mul hb).congr_deriv (by ring)
  have he1 : HasDerivAt (fun t : ℂ ↦ Complex.exp (t * w))
      (Complex.exp (β * w) * w) β := by
    simpa using ((hasDerivAt_id' β).mul_const (w : ℂ)).cexp
  have hp2 : HasDerivAt (fun t : ℂ ↦ (t - H₁) * (t - H₂)) (2 * β - H₁ - H₂) β := by
    have ha := (hasDerivAt_id' β).sub_const (H₁ : ℂ)
    have hb := (hasDerivAt_id' β).sub_const (H₂ : ℂ)
    exact (ha.mul hb).congr_deriv (by ring)
  have he2 : HasDerivAt (fun t : ℂ ↦ Complex.exp (-t * w))
      (Complex.exp (-β * w) * (-w)) β := by
    simpa using (((hasDerivAt_id' β).neg).mul_const (w : ℂ)).cexp
  exact ((hp1.mul he1).sub (hp2.mul he2)).congr_deriv (by ring)

end Eigenfunctions

end PDE

end
