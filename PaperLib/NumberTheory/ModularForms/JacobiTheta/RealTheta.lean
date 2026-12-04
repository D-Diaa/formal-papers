module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Real Jacobi Theta Function $\vartheta_3(x)$ and Riemann's $\psi(x)$

This module develops the real-variable theory of Jacobi's theta function
$\vartheta_3(x) = \sum_{n \in \mathbb{Z}} e^{-\pi n^2 x}$ and Riemann's theta tail
$\psi(x) = \sum_{n = 1}^{\infty} e^{-\pi n^2 x}$ on $(0, \infty)$, bridging Mathlib's complex
`jacobiTheta` and `completedRiemannZeta` / `completedRiemannZeta₀` with `TauCeti`'s imaginary-axis
modular transformation.

## Main declarations

- `Real.jacobiTheta₃`, `Real.riemannPsi`: the real Jacobi theta function $\vartheta_3(x)$ and
  Riemann's $\psi(x)$, with definitional equations `Real.jacobiTheta₃_def`, `Real.riemannPsi_def`.
- `Real.summable_exp_neg_pi_mul_sq_int`, `Real.summable_pow_mul_exp_neg_pi_mul_sq_nat`,
  `Real.summable_exp_neg_pi_mul_sq_nat`, `Real.hasSum_jacobiTheta₃`, `Real.hasSum_riemannPsi`:
  summability and `HasSum` witnesses for $x > 0$.
- `Real.ofReal_jacobiTheta₃`, `Real.jacobiTheta₃_eq_re_jacobiTheta`,
  `Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi`,
  `Real.riemannPsi_eq_jacobiTheta₃_sub_one_div_two`, `Real.riemannPsi_pos`,
  `Real.one_lt_jacobiTheta₃`: bridges to Mathlib's `jacobiTheta` and positivity on $(0, \infty)$.
- `Real.jacobiTheta₃_inv`, `Real.riemannPsi_inv`, `Real.riemannPsi_inv_eq`: modular transformation
  laws under $x \mapsto 1 / x$.
- `Real.contDiffOn_jacobiTheta₃`, `Real.contDiffOn_riemannPsi`, `Real.hasDerivAt_riemannPsi`,
  `Real.deriv_riemannPsi_eq_tsum`, `Real.deriv_riemannPsi_neg`,
  `Real.hasDerivAt_deriv_riemannPsi`, `Real.deriv_deriv_riemannPsi_eq_tsum`,
  `Real.deriv_deriv_riemannPsi_pos`: smoothness, termwise first and second derivatives, and signs.
- `Real.deriv_riemannPsi_inv`, `Real.deriv_deriv_riemannPsi_inv`,
  `Real.four_sq_deriv_deriv_add_six_mul_deriv_riemannPsi_inv`: differentiated modular transformation
  identities and weight-$1/2$ transformation of the Riemann kernel $4 x^2 \psi''(x) + 6 x \psi'(x)$.
- `Real.exists_riemannPsi_le_mul_exp`, `Real.exists_abs_deriv_riemannPsi_le_mul_exp`,
  `Real.exists_abs_deriv_deriv_riemannPsi_le_mul_exp`, `Real.exists_riemannPsi_sub_le_mul_exp_inv`,
  `Real.exists_abs_riemannPsi_kernel_le_mul_exp_inv`: exponential decay at $+\infty$ and $0^+$.
- `Real.integrableOn_cpow_mul_riemannPsi_Ioi`,
  `Real.integral_Ioi_cpow_mul_riemannPsi_eq_completedRiemannZeta`,
  `Real.integrableOn_cpow_mul_riemannPsi_Ioi_one`,
  `Real.integrableOn_add_cpow_mul_riemannPsi_Ioi_one`,
  `Real.completedRiemannZeta₀_eq_integral_Ioi_one`: Mellin transform bridges to
  `completedRiemannZeta` and `completedRiemannZeta₀`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Real

/-! ### Definitions, Summability, Positivity, and Bridges to `jacobiTheta` -/

/-- The real Jacobi theta function $\vartheta_3(x) = \sum_{n \in \mathbb{Z}} e^{-\pi n^2 x}$. -/
def jacobiTheta₃ (x : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)

/-- Definitional unfolding of `Real.jacobiTheta₃`. -/
lemma jacobiTheta₃_def (x : ℝ) :
    jacobiTheta₃ x = ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := rfl

/-- Riemann's theta tail $\psi(x) = \sum_{n = 0}^{\infty} e^{-\pi (n + 1)^2 x}$. -/
def riemannPsi (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x)

/-- Definitional unfolding of `Real.riemannPsi`. -/
lemma riemannPsi_def (x : ℝ) :
    riemannPsi x = ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := rfl

/-- For every $x > 0$, the Gaussian lattice series $\sum_{n \in \mathbb{Z}} e^{-\pi n^2 x}$ is
summable. -/
theorem summable_exp_neg_pi_mul_sq_int {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := by
  refine (HurwitzKernelBounds.summable_f_int 0 0 hx).congr fun n ↦ ?_
  simp only [HurwitzKernelBounds.f_int, add_zero, pow_zero, one_mul]

/-- For every $k \in \mathbb{N}$ and $x > 0$, the weighted series
$\sum_{n = 0}^{\infty} (n + 1)^k e^{-\pi (n + 1)^2 x}$ is summable. -/
theorem summable_pow_mul_exp_neg_pi_mul_sq_nat (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := by
  refine (HurwitzKernelBounds.summable_f_nat k 1 hx).congr fun n ↦ ?_
  simp only [HurwitzKernelBounds.f_nat, Nat.cast_add, Nat.cast_one]

/-- For every $x > 0$, the series $\sum_{n = 0}^{\infty} e^{-\pi (n + 1)^2 x}$ defining
`Real.riemannPsi` is summable. -/
theorem summable_exp_neg_pi_mul_sq_nat {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦ Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := by
  simpa only [pow_zero, one_mul] using summable_pow_mul_exp_neg_pi_mul_sq_nat 0 hx

/-- `HasSum` witness for `Real.jacobiTheta₃` at $x > 0$. -/
theorem hasSum_jacobiTheta₃ {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)) (jacobiTheta₃ x) :=
  (summable_exp_neg_pi_mul_sq_int hx).hasSum

/-- `HasSum` witness for `Real.riemannPsi` at $x > 0$. -/
theorem hasSum_riemannPsi {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x)) (riemannPsi x) :=
  (summable_exp_neg_pi_mul_sq_nat hx).hasSum

private lemma jacobiTheta₃_eq_evenKernel {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x = HurwitzZeta.evenKernel 0 x := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 hx
  simp only [add_zero, QuotientAddGroup.mk_zero] at h
  exact (hasSum_jacobiTheta₃ hx).unique h

/-- Bridge from `Real.jacobiTheta₃` to Mathlib's `jacobiTheta` on the positive imaginary axis:
$(\vartheta_3(x) : \mathbb{C}) = \theta(i x)$ for $x > 0$. -/
theorem ofReal_jacobiTheta₃ {x : ℝ} (hx : 0 < x) :
    (jacobiTheta₃ x : ℂ) = jacobiTheta (Complex.I * (x : ℂ)) := by
  rw [jacobiTheta₃_eq_evenKernel hx, ← QuotientAddGroup.mk_zero, HurwitzZeta.evenKernel_def,
    jacobiTheta_eq_jacobiTheta₂]
  simp

/-- Real-part representation $\vartheta_3(x) = \mathrm{Re}\,\theta(i x)$ for $x > 0$. -/
theorem jacobiTheta₃_eq_re_jacobiTheta {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x = (jacobiTheta (Complex.I * (x : ℂ))).re := by
  rw [← ofReal_jacobiTheta₃ hx, Complex.ofReal_re]

/-- For $x > 0$, $\vartheta_3(x) = 1 + 2\psi(x)$. -/
theorem jacobiTheta₃_eq_one_add_two_mul_riemannPsi {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x = 1 + 2 * riemannPsi x := by
  apply Complex.ofReal_injective
  rw [ofReal_jacobiTheta₃ hx, jacobiTheta_eq_tsum_nat (by simpa : 0 < (Complex.I * (x : ℂ)).im)]
  push_cast [riemannPsi_def]
  congr 2
  refine tsum_congr fun n ↦ ?_
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For $x > 0$, $\psi(x) = (\vartheta_3(x) - 1) / 2$. -/
theorem riemannPsi_eq_jacobiTheta₃_sub_one_div_two {x : ℝ} (hx : 0 < x) :
    riemannPsi x = (jacobiTheta₃ x - 1) / 2 := by
  linarith [jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx]

/-- Nonnegativity of `Real.riemannPsi` for all real arguments. -/
theorem riemannPsi_nonneg (x : ℝ) : 0 ≤ riemannPsi x :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Nonnegativity of `Real.jacobiTheta₃` for all real arguments. -/
theorem jacobiTheta₃_nonneg (x : ℝ) : 0 ≤ jacobiTheta₃ x :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Strict positivity $\psi(x) > 0$ for every $x > 0$. -/
theorem riemannPsi_pos {x : ℝ} (hx : 0 < x) : 0 < riemannPsi x := by
  rw [riemannPsi_def]
  exact (summable_exp_neg_pi_mul_sq_nat hx).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0
    (Real.exp_pos _)

/-- Strict lower bound $1 < \vartheta_3(x)$ for every $x > 0$. -/
theorem one_lt_jacobiTheta₃ {x : ℝ} (hx : 0 < x) : 1 < jacobiTheta₃ x := by
  linarith [jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx, riemannPsi_pos hx]

/-- Strict positivity $\vartheta_3(x) > 0$ for every $x > 0$. -/
theorem jacobiTheta₃_pos {x : ℝ} (hx : 0 < x) : 0 < jacobiTheta₃ x :=
  zero_lt_one.trans (one_lt_jacobiTheta₃ hx)

/-! ### Modular Transformation Laws -/

/-- Jacobi's modular transformation on the positive real axis:
$\vartheta_3(1 / x) = \sqrt{x}\,\vartheta_3(x)$ for $x > 0$. -/
theorem jacobiTheta₃_inv {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ (1 / x) = Real.sqrt x * jacobiTheta₃ x := by
  apply Complex.ofReal_injective
  have hsqrt : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hx)
  have hdiv : Complex.I * ((1 / x : ℝ) : ℂ) = Complex.I / (x : ℂ) := by
    push_cast
    ring
  rw [Complex.ofReal_mul, ofReal_jacobiTheta₃ (one_div_pos.mpr hx), ofReal_jacobiTheta₃ hx,
    hdiv, TauCeti.jacobiTheta_I_mul, mul_div_cancel₀ _ hsqrt]

/-- Modular transformation for Riemann's $\psi$ in symmetric form:
$2\psi(1 / x) + 1 = \sqrt{x}\,(2\psi(x) + 1)$ for $x > 0$. -/
theorem riemannPsi_inv {x : ℝ} (hx : 0 < x) :
    2 * riemannPsi (1 / x) + 1 = Real.sqrt x * (2 * riemannPsi x + 1) := by
  have h := jacobiTheta₃_inv hx
  rw [jacobiTheta₃_eq_one_add_two_mul_riemannPsi (one_div_pos.mpr hx),
    jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx] at h
  linarith

/-- Explicit modular transformation for Riemann's $\psi$:
$\psi(1 / x) = \sqrt{x}\,\psi(x) + (\sqrt{x} - 1) / 2$ for $x > 0$. -/
theorem riemannPsi_inv_eq {x : ℝ} (hx : 0 < x) :
    riemannPsi (1 / x) = Real.sqrt x * riemannPsi x + (Real.sqrt x - 1) / 2 := by
  linarith [riemannPsi_inv hx]

/-! ### Smoothness and Termwise Derivatives -/

/-- `Real.jacobiTheta₃` is real-analytic (and hence smooth) on $(0, \infty)$. -/
theorem contDiffOn_jacobiTheta₃ : ContDiffOn ℝ ⊤ jacobiTheta₃ (Ioi 0) := by
  have hopen : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ jacobiTheta {τ : ℂ | 0 < τ.im} :=
    fun τ hτ ↦ (differentiableAt_jacobiTheta hτ).differentiableWithinAt
  have hsmooth : ContDiffOn ℝ ⊤ jacobiTheta {τ : ℂ | 0 < τ.im} :=
    (hdiff.contDiffOn hopen).restrict_scalars ℝ
  have hline : ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.I * (x : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hmaps : MapsTo (fun x : ℝ ↦ Complex.I * (x : ℂ)) (Ioi 0) {τ : ℂ | 0 < τ.im} := by
    intro x hx
    simpa using hx
  refine (Complex.reCLM.contDiff.comp_contDiffOn
    (hsmooth.comp hline.contDiffOn hmaps)).congr fun x hx ↦ ?_
  exact jacobiTheta₃_eq_re_jacobiTheta hx

/-- `Real.riemannPsi` is real-analytic (and hence smooth) on $(0, \infty)$. -/
theorem contDiffOn_riemannPsi : ContDiffOn ℝ ⊤ riemannPsi (Ioi 0) := by
  refine ((contDiffOn_jacobiTheta₃.sub (contDiffOn_const (c := (1 : ℝ)))).div_const 2).congr
    fun x hx ↦ ?_
  exact riemannPsi_eq_jacobiTheta₃_sub_one_div_two hx

private lemma hasDerivAt_tsum_pow_mul_exp_neg_pi_mul_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y))
      (-Real.pi *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x))
      x := by
  let g : ℕ → ℝ → ℝ := fun n y ↦
    ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y)
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    -Real.pi * (((n + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y))
  let u : ℕ → ℝ := fun n ↦
    Real.pi * (((n + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (x / 2)))
  have hu : Summable u :=
    (summable_pow_mul_exp_neg_pi_mul_sq_nat (k + 2) (half_pos hx)).mul_left Real.pi
  have hg : ∀ n y, y ∈ Ioi (x / 2) → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have h1 : HasDerivAt (fun z : ℝ ↦ -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * z)
        (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) y := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id y).const_mul (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)
    convert (h1.exp.const_mul (((n + 1 : ℕ) : ℝ) ^ k)) using 1
    simp only [g', pow_add]
    ring
  have hg' : ∀ n y, y ∈ Ioi (x / 2) → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hpow : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 2) := by positivity
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos Real.pi_pos, abs_of_nonneg hpow, abs_of_pos (Real.exp_pos _)]
    have hy' : x / 2 ≤ y := le_of_lt hy
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hpow) Real.pi_pos.le
    rw [Real.exp_le_exp]
    have hcoeff : 0 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  have hxmem : x ∈ Ioi (x / 2) := by
    simp only [mem_Ioi]
    linarith
  have hsum : HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, g n y) (∑' n : ℕ, g' n x) x :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' hxmem
      (summable_pow_mul_exp_neg_pi_mul_sq_nat k hx) hxmem
  simpa only [g, g', tsum_mul_left] using hsum

/-- Termwise first derivative of `Real.riemannPsi` for $x > 0$:
$\psi'(x) = -\pi \sum_{n = 0}^{\infty} (n + 1)^2 e^{-\pi (n + 1)^2 x}$. -/
theorem hasDerivAt_riemannPsi {x : ℝ} (hx : 0 < x) :
    HasDerivAt riemannPsi
      (-Real.pi *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x))
      x := by
  have h := hasDerivAt_tsum_pow_mul_exp_neg_pi_mul_sq 0 hx
  simp only [pow_zero, one_mul, zero_add] at h
  exact h

/-- Explicit series formula for `deriv Real.riemannPsi` at $x > 0$. -/
theorem deriv_riemannPsi_eq_tsum {x : ℝ} (hx : 0 < x) :
    deriv riemannPsi x =
      -Real.pi *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) :=
  (hasDerivAt_riemannPsi hx).deriv

/-- Strict negativity $\psi'(x) < 0$ for every $x > 0$. -/
theorem deriv_riemannPsi_neg {x : ℝ} (hx : 0 < x) : deriv riemannPsi x < 0 := by
  rw [deriv_riemannPsi_eq_tsum hx]
  have hpos :
      0 < ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) :=
    (summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hx).tsum_pos
      (fun _ ↦ by positivity) 0 (by positivity)
  nlinarith [Real.pi_pos]

/-- Termwise second derivative of `Real.riemannPsi` for $x > 0$:
$\psi''(x) = \pi^2 \sum_{n = 0}^{\infty} (n + 1)^4 e^{-\pi (n + 1)^2 x}$. -/
theorem hasDerivAt_deriv_riemannPsi {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv riemannPsi)
      (Real.pi ^ 2 *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x))
      x := by
  have hbase := (hasDerivAt_tsum_pow_mul_exp_neg_pi_mul_sq 2 hx).const_mul (-Real.pi)
  have heq :
      deriv riemannPsi =ᶠ[𝓝 x] fun y : ℝ ↦
        -Real.pi *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_riemannPsi_eq_tsum hy
  refine (hbase.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- Explicit series formula for `deriv (deriv Real.riemannPsi)` at $x > 0$. -/
theorem deriv_deriv_riemannPsi_eq_tsum {x : ℝ} (hx : 0 < x) :
    deriv (deriv riemannPsi) x =
      Real.pi ^ 2 *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) :=
  (hasDerivAt_deriv_riemannPsi hx).deriv

/-- Strict positivity $\psi''(x) > 0$ for every $x > 0$. -/
theorem deriv_deriv_riemannPsi_pos {x : ℝ} (hx : 0 < x) :
    0 < deriv (deriv riemannPsi) x := by
  rw [deriv_deriv_riemannPsi_eq_tsum hx]
  have hpos :
      0 < ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) :=
    (summable_pow_mul_exp_neg_pi_mul_sq_nat 4 hx).tsum_pos
      (fun _ ↦ by positivity) 0 (by positivity)
  positivity

/-! ### Differentiated Modular Transformation Identities -/

/-- Differentiated modular transformation for $\psi'(1 / x)$ ($x > 0$). -/
theorem deriv_riemannPsi_inv {x : ℝ} (hx : 0 < x) :
    deriv riemannPsi (1 / x) =
      -x ^ 2 * Real.sqrt x * deriv riemannPsi x -
        x * Real.sqrt x * riemannPsi x / 2 - x * Real.sqrt x / 4 := by
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx.ne'
  have hlhs :
      HasDerivAt (fun y : ℝ ↦ riemannPsi (1 / y))
        (deriv riemannPsi (1 / x) * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_riemannPsi (one_div_pos.mpr hx)).differentiableAt.hasDerivAt.comp x hinv
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
  have hpsi : HasDerivAt riemannPsi (deriv riemannPsi x) x :=
    (hasDerivAt_riemannPsi hx).differentiableAt.hasDerivAt
  have hrhs :
      HasDerivAt (fun y : ℝ ↦ Real.sqrt y * riemannPsi y + (Real.sqrt y - 1) / 2)
        (1 / (2 * Real.sqrt x) * riemannPsi x + Real.sqrt x * deriv riemannPsi x +
          1 / (2 * Real.sqrt x) / 2) x :=
    (hsqrt.mul hpsi).add ((hsqrt.sub_const 1).div_const 2)
  have heq :
      (fun y : ℝ ↦ riemannPsi (1 / y)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ Real.sqrt y * riemannPsi y + (Real.sqrt y - 1) / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact riemannPsi_inv_eq hy
  have huniq := (hrhs.congr_of_eventuallyEq heq).unique hlhs
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hsqrt_ne : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp at huniq
  rw [hsq] at huniq
  refine mul_left_cancel₀ hsqrt_ne ?_
  linear_combination -(1 / 4 : ℝ) * huniq.symm +
    (x ^ 2 * deriv riemannPsi x + x * riemannPsi x / 2 + x / 4) * hsq

/-- Twice-differentiated modular transformation for $\psi''(1 / x)$ ($x > 0$). -/
theorem deriv_deriv_riemannPsi_inv {x : ℝ} (hx : 0 < x) :
    deriv (deriv riemannPsi) (1 / x) =
      x ^ 4 * Real.sqrt x * deriv (deriv riemannPsi) x +
        3 * x ^ 3 * Real.sqrt x * deriv riemannPsi x +
        3 * x ^ 2 * Real.sqrt x * riemannPsi x / 4 +
        3 * x ^ 2 * Real.sqrt x / 8 := by
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx.ne'
  have hlhs :
      HasDerivAt (fun y : ℝ ↦ deriv riemannPsi (1 / y))
        (deriv (deriv riemannPsi) (1 / x) * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_deriv_riemannPsi (one_div_pos.mpr hx)).differentiableAt.hasDerivAt.comp x hinv
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
  have hpsi : HasDerivAt riemannPsi (deriv riemannPsi x) x :=
    (hasDerivAt_riemannPsi hx).differentiableAt.hasDerivAt
  have hdpsi : HasDerivAt (deriv riemannPsi) (deriv (deriv riemannPsi) x) x :=
    (hasDerivAt_deriv_riemannPsi hx).differentiableAt.hasDerivAt
  have hx1 : HasDerivAt (fun y : ℝ ↦ y * Real.sqrt y)
      (1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))) x :=
    (hasDerivAt_id x).mul hsqrt
  have hx2 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 * Real.sqrt y)
      (-(2 * x ^ 1) * Real.sqrt x + (-x ^ 2) * (1 / (2 * Real.sqrt x))) x :=
    ((hasDerivAt_pow 2 x).neg).mul hsqrt
  have hrhs :
      HasDerivAt
        (fun y : ℝ ↦
          -y ^ 2 * Real.sqrt y * deriv riemannPsi y -
            y * Real.sqrt y * riemannPsi y / 2 - y * Real.sqrt y / 4)
        (((-(2 * x ^ 1) * Real.sqrt x + (-x ^ 2) * (1 / (2 * Real.sqrt x))) * deriv riemannPsi x +
          (-x ^ 2 * Real.sqrt x) * deriv (deriv riemannPsi) x) -
          ((1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))) * riemannPsi x +
            x * Real.sqrt x * deriv riemannPsi x) / 2 -
          (1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))) / 4) x :=
    ((hx2.mul hdpsi).sub ((hx1.mul hpsi).div_const 2)).sub (hx1.div_const 4)
  have heq :
      (fun y : ℝ ↦ deriv riemannPsi (1 / y)) =ᶠ[𝓝 x]
        fun y : ℝ ↦
          -y ^ 2 * Real.sqrt y * deriv riemannPsi y -
            y * Real.sqrt y * riemannPsi y / 2 - y * Real.sqrt y / 4 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_riemannPsi_inv hy
  have huniq := (hrhs.congr_of_eventuallyEq heq).unique hlhs
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hsqrt_ne : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp at huniq
  rw [hsq] at huniq
  refine mul_left_cancel₀ hsqrt_ne ?_
  linear_combination -(1 / 16 : ℝ) * huniq.symm -
    (x ^ 4 * deriv (deriv riemannPsi) x + 3 * x ^ 3 * deriv riemannPsi x +
      3 * x ^ 2 * riemannPsi x / 4 + 3 * x ^ 2 / 8) * hsq

/-- Weight-$1/2$ modular transformation of Riemann's differential theta kernel
$G(x) = 4 x^2 \psi''(x) + 6 x \psi'(x)$ for $x > 0$:
$4(1/x)^2 \psi''(1/x) + 6(1/x)\psi'(1/x) = \sqrt{x}\,(4 x^2 \psi''(x) + 6 x \psi'(x))$. -/
theorem four_sq_deriv_deriv_add_six_mul_deriv_riemannPsi_inv {x : ℝ} (hx : 0 < x) :
    4 * (1 / x) ^ 2 * deriv (deriv riemannPsi) (1 / x) +
        6 * (1 / x) * deriv riemannPsi (1 / x) =
      Real.sqrt x * (4 * x ^ 2 * deriv (deriv riemannPsi) x + 6 * x * deriv riemannPsi x) := by
  rw [deriv_deriv_riemannPsi_inv hx, deriv_riemannPsi_inv hx]
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp
  ring

/-! ### Exponential Decay at $+\infty$ and $0^+$ -/

private lemma exists_tsum_pow_mul_exp_neg_pi_mul_sq_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c,
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) ≤
        C * Real.exp (-Real.pi * x) := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * c)
  have ha : Summable a := summable_pow_mul_exp_neg_pi_mul_sq_nat k hc
  have ha_pos : 0 < ∑' n : ℕ, a n := ha.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  refine ⟨Real.exp (Real.pi * c) * ∑' n : ℕ, a n, by positivity, fun x hx ↦ ?_⟩
  have hxc : 0 < x := hc.trans_le hx
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine (summable_pow_mul_exp_neg_pi_mul_sq_nat k hxc).tsum_le_tsum (fun n ↦ ?_)
    ((ha.mul_left _).mul_right _)
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hmul :
      Real.exp (Real.pi * c) * a n * Real.exp (-Real.pi * x) =
        ((n + 1 : ℕ) : ℝ) ^ k *
          Real.exp (Real.pi * c + -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * c + -Real.pi * x) := by
    simp only [a]
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [hmul]
  gcongr
  have hprod : 0 ≤ Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) * (x - c) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)
  linarith

/-- Uniform exponential decay of `Real.riemannPsi` on $[c, \infty)$ for any $c > 0$. -/
theorem exists_riemannPsi_le_mul_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c, riemannPsi x ≤ C * Real.exp (-Real.pi * x) := by
  simpa only [riemannPsi_def, pow_zero, one_mul] using
    exists_tsum_pow_mul_exp_neg_pi_mul_sq_le 0 hc

/-- Uniform exponential decay of $|\psi'(x)|$ on $[c, \infty)$ for any $c > 0$. -/
theorem exists_abs_deriv_riemannPsi_le_mul_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c, |deriv riemannPsi x| ≤ C * Real.exp (-Real.pi * x) := by
  obtain ⟨C, hC, hbound⟩ := exists_tsum_pow_mul_exp_neg_pi_mul_sq_le 2 hc
  refine ⟨Real.pi * C, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hc.trans_le hx
  rw [abs_of_neg (deriv_riemannPsi_neg hx0), deriv_riemannPsi_eq_tsum hx0, neg_mul, neg_neg,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound x hx) Real.pi_pos.le

/-- Uniform exponential decay of $|\psi''(x)|$ on $[c, \infty)$ for any $c > 0$. -/
theorem exists_abs_deriv_deriv_riemannPsi_le_mul_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c, |deriv (deriv riemannPsi) x| ≤ C * Real.exp (-Real.pi * x) := by
  obtain ⟨C, hC, hbound⟩ := exists_tsum_pow_mul_exp_neg_pi_mul_sq_le 4 hc
  refine ⟨Real.pi ^ 2 * C, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hc.trans_le hx
  rw [abs_of_pos (deriv_deriv_riemannPsi_pos hx0), deriv_deriv_riemannPsi_eq_tsum hx0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound x hx) (sq_nonneg Real.pi)

/-- Uniform exponential decay of the subtracted theta tail
$\psi(x) - (\frac{1}{2\sqrt{x}} - \frac{1}{2})$ as $x \to 0^+$ on $(0, c]$ ($c > 0$). -/
theorem exists_riemannPsi_sub_le_mul_exp_inv {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ∈ Ioc 0 c,
      |riemannPsi x - (1 / (2 * Real.sqrt x) - 1 / 2)| ≤
        C / Real.sqrt x * Real.exp (-Real.pi / x) := by
  obtain ⟨C, hC, hbound⟩ := exists_riemannPsi_le_mul_exp (one_div_pos.mpr hc)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hident :
      riemannPsi x - (1 / (2 * Real.sqrt x) - 1 / 2) = riemannPsi (1 / x) / Real.sqrt x := by
    have hinv := riemannPsi_inv_eq hx.1
    field_simp [hsqrt_pos.ne'] at hinv ⊢
    linarith
  have hge : 1 / c ≤ 1 / x := one_div_le_one_div_of_le hx.1 hx.2
  rw [hident, abs_of_pos (div_pos (riemannPsi_pos (one_div_pos.mpr hx.1)) hsqrt_pos)]
  calc
    riemannPsi (1 / x) / Real.sqrt x
      ≤ (C * Real.exp (-Real.pi * (1 / x))) / Real.sqrt x :=
        div_le_div_of_nonneg_right (hbound (1 / x) hge) hsqrt_pos.le
    _ = C / Real.sqrt x * Real.exp (-Real.pi / x) := by
        rw [mul_one_div, mul_div_right_comm]

/-- Uniform exponential decay of Riemann's differential theta kernel
$4 x^2 \psi''(x) + 6 x \psi'(x)$ as $x \to 0^+$ on $(0, c]$ ($c > 0$). -/
theorem exists_abs_riemannPsi_kernel_le_mul_exp_inv {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ∈ Ioc 0 c,
      |4 * x ^ 2 * deriv (deriv riemannPsi) x + 6 * x * deriv riemannPsi x| ≤
        C / (x ^ 2 * Real.sqrt x) * Real.exp (-Real.pi / x) := by
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_abs_deriv_riemannPsi_le_mul_exp (one_div_pos.mpr hc)
  obtain ⟨C₂, hC₂, hbound₂⟩ := exists_abs_deriv_deriv_riemannPsi_le_mul_exp (one_div_pos.mpr hc)
  refine ⟨4 * C₂ + 6 * c * C₁, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hge : 1 / c ≤ 1 / x := one_div_le_one_div_of_le hx0 hx.2
  have hinv := four_sq_deriv_deriv_add_six_mul_deriv_riemannPsi_inv hx0
  have hG :
      4 * x ^ 2 * deriv (deriv riemannPsi) x + 6 * x * deriv riemannPsi x =
        (4 * (1 / x) ^ 2 * deriv (deriv riemannPsi) (1 / x) +
          6 * (1 / x) * deriv riemannPsi (1 / x)) / Real.sqrt x := by
    rw [hinv, mul_div_cancel_left₀ _ hsqrt_pos.ne']
  rw [hG, abs_div, abs_of_pos hsqrt_pos]
  have hnum :
      |4 * (1 / x) ^ 2 * deriv (deriv riemannPsi) (1 / x) +
          6 * (1 / x) * deriv riemannPsi (1 / x)| ≤
        (4 * C₂ + 6 * c * C₁) * (1 / x) ^ 2 * Real.exp (-Real.pi / x) := by
    have h1 : |deriv riemannPsi (1 / x)| ≤ C₁ * Real.exp (-Real.pi / x) := by
      simpa only [mul_one_div] using hbound₁ (1 / x) hge
    have h2 : |deriv (deriv riemannPsi) (1 / x)| ≤ C₂ * Real.exp (-Real.pi / x) := by
      simpa only [mul_one_div] using hbound₂ (1 / x) hge
    have hx_le : 1 / x ≤ c * (1 / x) ^ 2 := by
      have hpos : 0 < (1 / x) ^ 2 := by positivity
      have h1x : 1 / x = x * (1 / x) ^ 2 := by field_simp [hx0.ne']
      conv_lhs => rw [h1x]
      exact mul_le_mul_of_nonneg_right hx.2 hpos.le
    calc
      |4 * (1 / x) ^ 2 * deriv (deriv riemannPsi) (1 / x) +
          6 * (1 / x) * deriv riemannPsi (1 / x)|
        ≤ |4 * (1 / x) ^ 2 * deriv (deriv riemannPsi) (1 / x)| +
            |6 * (1 / x) * deriv riemannPsi (1 / x)| := abs_add_le _ _
      _ = 4 * (1 / x) ^ 2 * |deriv (deriv riemannPsi) (1 / x)| +
            6 * (1 / x) * |deriv riemannPsi (1 / x)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (1 / x) ^ 2),
            abs_mul, abs_of_pos (by positivity : 0 < 6 * (1 / x))]
      _ ≤ 4 * (1 / x) ^ 2 * (C₂ * Real.exp (-Real.pi / x)) +
            6 * (1 / x) * (C₁ * Real.exp (-Real.pi / x)) := by gcongr
      _ ≤ 4 * (1 / x) ^ 2 * (C₂ * Real.exp (-Real.pi / x)) +
            6 * (c * (1 / x) ^ 2) * (C₁ * Real.exp (-Real.pi / x)) := by gcongr
      _ = (4 * C₂ + 6 * c * C₁) * (1 / x) ^ 2 * Real.exp (-Real.pi / x) := by ring
  calc
    |4 * (1 / x) ^ 2 * deriv (deriv riemannPsi) (1 / x) +
        6 * (1 / x) * deriv riemannPsi (1 / x)| / Real.sqrt x
      ≤ ((4 * C₂ + 6 * c * C₁) * (1 / x) ^ 2 * Real.exp (-Real.pi / x)) / Real.sqrt x :=
        div_le_div_of_nonneg_right hnum hsqrt_pos.le
    _ = (4 * C₂ + 6 * c * C₁) / (x ^ 2 * Real.sqrt x) * Real.exp (-Real.pi / x) := by
        field_simp [hx0.ne', hsqrt_pos.ne']

/-! ### Mellin Transform Bridge to `completedRiemannZeta` and `completedRiemannZeta₀` -/

private lemma evenKernel_sub_one_div_two_eq_riemannPsi {x : ℝ} (hx : 0 < x) :
    (((HurwitzZeta.evenKernel 0 x : ℂ) - 1) / 2) = (riemannPsi x : ℂ) := by
  rw [← jacobiTheta₃_eq_evenKernel hx, jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx]
  push_cast
  ring

/-- Integrability of $x \mapsto x^{s/2 - 1} \psi(x)$ on $(0, \infty)$ for $\mathrm{Re}(s) > 1$. -/
theorem integrableOn_cpow_mul_riemannPsi_Ioi {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) * (riemannPsi x : ℂ)) (Ioi 0) := by
  have hk : (HurwitzZeta.hurwitzEvenFEPair 0).k < (s / 2).re := by
    change (1 / 2 : ℝ) < (s / 2).re
    rw [Complex.div_ofNat_re]
    linarith
  have hm := ((HurwitzZeta.hurwitzEvenFEPair 0).hasMellin hk).1
  have hdiv :
      IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) * (((HurwitzZeta.evenKernel 0 x : ℂ) - 1) / 2))
        (Ioi 0) := by
    simpa only [MellinConvergent, HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply,
      ite_true, smul_eq_mul, mul_div_assoc] using hm.div_const (2 : ℂ)
  refine hdiv.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [evenKernel_sub_one_div_two_eq_riemannPsi hx]

/-- Mellin transform identity for $\mathrm{Re}(s) > 1$:
$\int_0^\infty x^{s/2 - 1} \psi(x)\,dx = \Lambda(s) = \pi^{-s/2}\Gamma(s/2)\zeta(s)$. -/
theorem integral_Ioi_cpow_mul_riemannPsi_eq_completedRiemannZeta {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s / 2 - 1) * (riemannPsi x : ℂ) = completedRiemannZeta s := by
  have hk : (HurwitzZeta.hurwitzEvenFEPair 0).k < (s / 2).re := by
    change (1 / 2 : ℝ) < (s / 2).re
    rw [Complex.div_ofNat_re]
    linarith
  have hm := ((HurwitzZeta.hurwitzEvenFEPair 0).hasMellin hk).2
  rw [← HurwitzZeta.completedHurwitzZetaEven_zero, HurwitzZeta.completedHurwitzZetaEven, ← hm,
    mellin, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, ite_true, smul_eq_mul,
    mul_div_assoc]
  rw [evenKernel_sub_one_div_two_eq_riemannPsi hx]

/-- Integrability of $x \mapsto x^{z - 1} \psi(x)$ on $(1, \infty)$ for every $z \in \mathbb{C}$. -/
theorem integrableOn_cpow_mul_riemannPsi_Ioi_one (z : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (riemannPsi x : ℂ)) (Ioi 1) := by
  have hm :
      IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x)
        (Ioi 0) := by
    have hconv := (HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin z
    simpa only [MellinConvergent, WeakFEPair.toStrongFEPair, smul_eq_mul] using hconv.1
  have h1 :
      IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x / 2)
        (Ioi 1) :=
    (hm.mono_set (Ioi_subset_Ioi zero_le_one)).div_const (2 : ℂ)
  refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := zero_lt_one.trans hx
  simp only [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
    Function.comp_apply, ite_true, indicator_of_mem hx,
    indicator_of_notMem (notMem_Ioo_of_ge (le_of_lt hx)), add_zero, mul_div_assoc]
  rw [evenKernel_sub_one_div_two_eq_riemannPsi hx0]

/-- Integrability of Riemann's folded Mellin integrand
$x \mapsto (x^{s/2 - 1} + x^{(1 - s)/2 - 1}) \psi(x)$ on $(1, \infty)$ for every $s \in \mathbb{C}$.
-/
theorem integrableOn_add_cpow_mul_riemannPsi_Ioi_one (s : ℂ) :
    IntegrableOn
      (fun x : ℝ ↦ ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) * (riemannPsi x : ℂ))
      (Ioi 1) := by
  have h := (integrableOn_cpow_mul_riemannPsi_Ioi_one (s / 2)).add
    (integrableOn_cpow_mul_riemannPsi_Ioi_one ((1 - s) / 2))
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  ring

/-- Riemann's entire folded integral representation for all $s \in \mathbb{C}$:
$\Lambda_0(s) = \int_1^\infty (x^{s/2 - 1} + x^{(1 - s)/2 - 1}) \psi(x)\,dx$. -/
theorem completedRiemannZeta₀_eq_integral_Ioi_one (s : ℂ) :
    completedRiemannZeta₀ s =
      ∫ x in Ioi (1 : ℝ),
        ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) * (riemannPsi x : ℂ) := by
  let h : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t : ℝ ↦ (riemannPsi t : ℂ)
  have hconv_modif :
      MellinConvergent (fun x : ℝ ↦ (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x / 2) (s / 2) := by
    have hconv := (HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)
    have h0 :
        IntegrableOn
          (fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x)
          (Ioi 0) := by
      simpa only [MellinConvergent, WeakFEPair.toStrongFEPair, smul_eq_mul] using hconv.1
    have hdiv :
        IntegrableOn
          (fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x / 2)
          (Ioi 0) :=
      h0.div_const (2 : ℂ)
    simpa only [MellinConvergent, smul_eq_mul, mul_div_assoc] using hdiv
  have hconv₁ : MellinConvergent h (s / 2) := by
    have hi : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) * (riemannPsi x : ℂ)) (Ioi 1) :=
      integrableOn_cpow_mul_riemannPsi_Ioi_one (s / 2)
    have hind : IntegrableOn ((Ioi (1 : ℝ)).indicator
        fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) * (riemannPsi x : ℂ)) (Ioi 0) :=
      (integrableOn_indicator_iff (measurableSet_Ioi (a := (1 : ℝ))).nullMeasurableSet).mpr
        (hi.mono_set inter_subset_left)
    refine hind.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [h, smul_eq_mul, indicator_mul_right]
  have hmodif :
      ∀ᵐ x : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
        (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x / 2 =
          h x + (x : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / x) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [compl_mem_ae_iff.mpr
        (Subsingleton.measure_zero (s := {(1 : ℝ)}) subsingleton_singleton volume)]
      with x hx1 hx0
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx1) with hlt | hgt
    · have hinv_gt : 1 < 1 / x := (one_lt_div hx0).mpr hlt
      simp only [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
        Function.comp_apply, ite_true, h, indicator_of_notMem (notMem_Ioi.mpr hlt.le),
        indicator_of_mem (mem_Ioo.mpr ⟨hx0, hlt⟩), indicator_of_mem (mem_Ioi.mpr hinv_gt),
        zero_add, one_mul, smul_eq_mul]
      rw [← jacobiTheta₃_eq_evenKernel hx0, jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx0,
        riemannPsi_inv_eq hx0]
      have hpow : ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (x : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.ofReal_cpow hx0.le]
        push_cast
        rfl
      have hsqrt_pow : (Real.sqrt x : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx0.le, ← Complex.cpow_add _ _
          (Complex.ofReal_ne_zero.mpr hx0.ne')]
        push_cast
        simp
      have hmul : (Real.sqrt x : ℂ) * ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
        rwa [hpow]
      rw [← hpow]
      push_cast
      linear_combination -(riemannPsi x : ℂ) * hmul - (1 / 2 : ℂ) * hmul
    · have hinv_lt : 1 / x < 1 := (div_lt_one hx0).mpr hgt
      simp only [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
        Function.comp_apply, ite_true, h, indicator_of_mem (mem_Ioi.mpr hgt),
        indicator_of_notMem (notMem_Ioo_of_ge hgt.le),
        indicator_of_notMem (notMem_Ioi.mpr hinv_lt.le), add_zero, mul_zero]
      exact evenKernel_sub_one_div_two_eq_riemannPsi hx0
  have hconv₂ :
      MellinConvergent (fun t : ℝ ↦ (t : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / t)) (s / 2) := by
    have hsub := (hasMellin_sub hconv_modif hconv₁).1
    refine hsub.congr ?_
    filter_upwards [hmodif] with x hx
    simp only [smul_eq_mul, hx, add_sub_cancel_left]
  have hmellin_inv :
      mellin (fun t : ℝ ↦ (t : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / t)) (s / 2) =
        mellin h ((1 - s) / 2) := by
    have hstep1 : mellin (fun t : ℝ ↦ h (1 / t)) (-((1 - s) / 2)) = mellin h ((1 - s) / 2) := by
      simpa only [one_div, neg_neg] using mellin_comp_inv h (-((1 - s) / 2))
    have hstep2 := mellin_cpow_smul (fun t : ℝ ↦ h (1 / t)) (s / 2) (-(1 / 2 : ℂ))
    have hexp : s / 2 + (-(1 / 2 : ℂ)) = -((1 - s) / 2) := by ring
    rw [hexp, hstep1] at hstep2
    simpa only [smul_eq_mul] using hstep2
  have hmellin_h : ∀ z : ℂ,
      mellin h z = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (z - 1) * (riemannPsi x : ℂ) := by
    intro z
    rw [mellin]
    have heq : (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • h x) =
        (Ioi 1).indicator (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (riemannPsi x : ℂ)) := by
      ext x
      simp only [h, smul_eq_mul, indicator_mul_right]
    rw [heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  calc
    completedRiemannZeta₀ s
      = mellin (fun x : ℝ ↦ (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x / 2) (s / 2) := by
        rw [← HurwitzZeta.completedHurwitzZetaEven₀_zero, HurwitzZeta.completedHurwitzZetaEven₀,
          WeakFEPair.Λ₀, mellin_div_const]
    _ = mellin (fun x : ℝ ↦ h x + (x : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / x)) (s / 2) := by
        refine integral_congr_ae ?_
        filter_upwards [hmodif] with x hx
        rw [hx]
    _ = mellin h (s / 2) + mellin (fun x : ℝ ↦ (x : ℂ) ^ (-(1 / 2 : ℂ)) * h (1 / x)) (s / 2) :=
        (hasMellin_add hconv₁ hconv₂).2
    _ = mellin h (s / 2) + mellin h ((1 - s) / 2) := by rw [hmellin_inv]
    _ = (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) * (riemannPsi x : ℂ)) +
          ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ ((1 - s) / 2 - 1) * (riemannPsi x : ℂ) := by
        rw [hmellin_h (s / 2), hmellin_h ((1 - s) / 2)]
    _ = ∫ x in Ioi (1 : ℝ),
          ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) * (riemannPsi x : ℂ) := by
        rw [← integral_add (integrableOn_cpow_mul_riemannPsi_Ioi_one (s / 2))
          (integrableOn_cpow_mul_riemannPsi_Ioi_one ((1 - s) / 2))]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        ring

end Real

end
