module

public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Degree-Two Rational Coverings, Bergman Kernels, and Cauchy–Bergman Residues

Complex-analytic foundations for Möbius involutions on the Riemann sphere, the fundamental
bidifferential (Bergman kernel) `B(z₁, z₂) = (z₁ - z₂)⁻²`, the universal degree-two
Bergman-involution identity, and the Cauchy–Bergman kernel `ηᶜ(z) = (z - c)⁻¹ - (z - σ(c))⁻¹`
together with its residue extraction calculus against `TauCeti.Contour.residue`.

## Main definitions

- `PaperLib.Complex.SpectralCurve.mobiusInvolution`: Möbius involution
  `σ(z) = (p * z + q) / (r * z - p)`.
- `PaperLib.Complex.SpectralCurve.bergmanKernel`: fundamental bidifferential (Bergman kernel)
  `B(z₁, z₂) = (z₁ - z₂)⁻²`.
- `PaperLib.Complex.SpectralCurve.etaKernel`,
  `PaperLib.Complex.SpectralCurve.etaKernelInfty`: Cauchy–Bergman kernel and its infinite-partner
  variant.

## Main results

- `PaperLib.Complex.SpectralCurve.mobiusInvolution_involutive`,
  `PaperLib.Complex.SpectralCurve.mobiusInvolution_eq_self_iff`,
  `PaperLib.Complex.SpectralCurve.hasDerivAt_mobiusInvolution`,
  `PaperLib.Complex.SpectralCurve.deriv_mobiusInvolution`: involutivity, fixed points,
  derivative, and special cases of Möbius involutions.
- `PaperLib.Complex.SpectralCurve.bergmanKernel_comm`,
  `PaperLib.Complex.SpectralCurve.bergmanKernel_comp_mobiusInvolution`,
  `PaperLib.Complex.SpectralCurve.degreeTwo_rational_comp_mobiusInvolution`,
  `PaperLib.Complex.SpectralCurve.bergmanKernel_add_mobiusInvolution`,
  `PaperLib.Complex.SpectralCurve.bergmanKernel_add_mobiusInvolution_left`: Bergman kernel API and
  the universal degree-two covering identity
  `B(z₁, z₂) + σ'(z₂) B(z₁, σ(z₂)) = x'(z₁) x'(z₂) / (x(z₁) - x(z₂))²`.
- `PaperLib.Complex.SpectralCurve.etaKernel_comp_mobiusInvolution`,
  `PaperLib.Complex.SpectralCurve.etaKernelInfty_comp_mobiusInvolution`,
  `PaperLib.Complex.SpectralCurve.hasDerivAt_etaKernel_antideriv`,
  `PaperLib.Complex.SpectralCurve.residue_etaKernel_left`,
  `PaperLib.Complex.SpectralCurve.residue_etaKernel_right`,
  `PaperLib.Complex.SpectralCurve.residue_etaKernelInfty`,
  `PaperLib.Complex.SpectralCurve.residue_etaKernel_mul_analyticAt`,
  `PaperLib.Complex.SpectralCurve.residue_etaKernelInfty_mul_analyticAt`,
  `PaperLib.Complex.SpectralCurve.residue_div_sub_sq_mul_deriv`: Cauchy–Bergman kernel
  anti-invariance and residue extraction theorems.
- `PaperLib.Complex.SpectralCurve.joukowsky_bergmanKernel_add_inv`: concrete Joukowsky Bergman
  identity for $x(z) = (z^2 + 1)/z$.

## References

- Otto Forster, *Lectures on Riemann Surfaces*, Springer, 1981,
  DOI `10.1007/978-1-4612-5961-9`.
- Rick Miranda, *Algebraic Curves and Riemann Surfaces*, American Mathematical Society, 1995,
  DOI `10.1090/gsm/005`.
- Bertrand Eynard and Nicolas Orantin, "Invariants of algebraic curves and topological expansion",
  *Communications in Number Theory and Physics*, 2007, DOI `10.4310/cntp.2007.v1.n2.a4`.
-/

public section

noncomputable section

open Filter Topology

namespace PaperLib.Complex.SpectralCurve

/-! ### 1. Möbius Involutions -/

section MobiusInvolution

/-- The **Möbius involution** on `ℂ` with trace-zero matrix `[[p, q], [r, -p]]`:
`mobiusInvolution p q r z = (p * z + q) / (r * z - p)`. When `p ^ 2 + q * r ≠ 0`, this defines
an involutive automorphism of the Riemann sphere fixing the roots of `r * z ^ 2 - 2 * p * z - q`.
At the pole `r * z - p = 0`, division returns the Mathlib totalized value `0`. -/
def mobiusInvolution (p q r z : ℂ) : ℂ := (p * z + q) / (r * z - p)

/-- Definitional formula for `mobiusInvolution`. -/
@[grind =]
theorem mobiusInvolution_def (p q r z : ℂ) :
    mobiusInvolution p q r z = (p * z + q) / (r * z - p) := by rfl

@[simp, grind =]
theorem mobiusInvolution_zero_left (q r z : ℂ) : mobiusInvolution 0 q r z = q / (r * z) := by
  simp [mobiusInvolution]

@[simp, grind =]
theorem mobiusInvolution_zero_third {p q z : ℂ} (hp : p ≠ 0) :
    mobiusInvolution p q 0 z = -z - q / p := by
  rw [mobiusInvolution_def, zero_mul, zero_sub, div_neg, add_div, mul_div_cancel_left₀ z hp]
  ring

/-- Projective scaling invariance of `mobiusInvolution` by a nonzero complex scalar `c`. -/
theorem mobiusInvolution_smul {c : ℂ} (hc : c ≠ 0) (p q r z : ℂ) :
    mobiusInvolution (c * p) (c * q) (c * r) z = mobiusInvolution p q r z := by
  rw [mobiusInvolution_def, mobiusInvolution_def, show c * p * z + c * q = c * (p * z + q) by ring,
    show c * r * z - c * p = c * (r * z - p) by ring, mul_div_mul_left _ _ hc]

/-- Denominator transformation under a Möbius involution:
`r * σ(z) - p = (p ^ 2 + q * r) / (r * z - p)` whenever `r * z - p ≠ 0`. -/
theorem mul_mobiusInvolution_sub {p q r z : ℂ} (hz : r * z - p ≠ 0) :
    r * mobiusInvolution p q r z - p = (p ^ 2 + q * r) / (r * z - p) := by
  rw [mobiusInvolution_def, mul_div_assoc', div_sub' hz]; congr 1; ring

/-- Non-vanishing of the transformed denominator `r * σ(z) - p` when `p ^ 2 + q * r ≠ 0` and
`r * z - p ≠ 0`. -/
theorem mul_mobiusInvolution_sub_ne_zero {p q r z : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hz : r * z - p ≠ 0) :
    r * mobiusInvolution p q r z - p ≠ 0 := by
  rw [mul_mobiusInvolution_sub hz]; exact div_ne_zero hdet hz

/-- **Involutivity of `mobiusInvolution`**: `σ(σ(z)) = z` whenever `p ^ 2 + q * r ≠ 0` and
`r * z - p ≠ 0`. -/
theorem mobiusInvolution_involutive {p q r z : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hz : r * z - p ≠ 0) :
    mobiusInvolution p q r (mobiusInvolution p q r z) = z := by
  rw [mobiusInvolution_def, mul_mobiusInvolution_sub hz, mobiusInvolution_def,
    div_eq_iff (div_ne_zero hdet hz)]
  apply mul_left_cancel₀ hz
  calc
    (r * z - p) * (p * ((p * z + q) / (r * z - p)) + q)
      = p * ((r * z - p) * ((p * z + q) / (r * z - p))) + q * (r * z - p) := by ring
    _ = p * (p * z + q) + q * (r * z - p) := by rw [mul_div_cancel₀ _ hz]
    _ = z * (p ^ 2 + q * r) := by ring
    _ = z * ((r * z - p) * ((p ^ 2 + q * r) / (r * z - p))) := by rw [mul_div_cancel₀ _ hz]
    _ = (r * z - p) * (z * ((p ^ 2 + q * r) / (r * z - p))) := by ring

/-- Symmetry of the equation `σ(z) = w` away from the poles of `σ`. -/
theorem mobiusInvolution_eq_iff {p q r z w : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hz : r * z - p ≠ 0) (hw : r * w - p ≠ 0) :
    mobiusInvolution p q r z = w ↔ z = mobiusInvolution p q r w :=
  ⟨fun h ↦ by rw [← h, mobiusInvolution_involutive hdet hz],
    fun h ↦ by rw [h, mobiusInvolution_involutive hdet hw]⟩

/-- Difference of two values of a Möbius involution:
`σ(z₁) - σ(z₂) = -(p ^ 2 + q * r) * (z₁ - z₂) / ((r * z₁ - p) * (r * z₂ - p))`. -/
theorem mobiusInvolution_sub_mobiusInvolution {p q r z₁ z₂ : ℂ}
    (hz₁ : r * z₁ - p ≠ 0) (hz₂ : r * z₂ - p ≠ 0) :
    mobiusInvolution p q r z₁ - mobiusInvolution p q r z₂ =
      -(p ^ 2 + q * r) * (z₁ - z₂) / ((r * z₁ - p) * (r * z₂ - p)) := by
  rw [mobiusInvolution_def, mobiusInvolution_def, div_sub_div _ _ hz₁ hz₂]; congr 1; ring

/-- **Fixed-point characterization** of a Möbius involution away from its pole `r * z - p = 0`:
`σ(z) = z` if and only if `r * z ^ 2 - 2 * p * z - q = 0`. -/
theorem mobiusInvolution_eq_self_iff {p q r z : ℂ} (hz : r * z - p ≠ 0) :
    mobiusInvolution p q r z = z ↔ r * z ^ 2 - 2 * p * z - q = 0 := by
  rw [mobiusInvolution_def, div_eq_iff hz]
  constructor <;> intro h <;> linear_combination -h

/-- Analyticity of `mobiusInvolution p q r` away from `r * z - p = 0`. -/
theorem analyticAt_mobiusInvolution {p q r z : ℂ} (hz : r * z - p ≠ 0) :
    AnalyticAt ℂ (mobiusInvolution p q r) z := by
  rw [funext (mobiusInvolution_def p q r)]
  exact ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const) hz

/-- Complex differentiability of `mobiusInvolution p q r` away from `r * z - p = 0`. -/
theorem differentiableAt_mobiusInvolution {p q r z : ℂ} (hz : r * z - p ≠ 0) :
    DifferentiableAt ℂ (mobiusInvolution p q r) z :=
  (analyticAt_mobiusInvolution hz).differentiableAt

/-- **Derivative of a Möbius involution**:
`mobiusInvolution p q r` has derivative `-(p ^ 2 + q * r) / (r * z - p) ^ 2` at `z` whenever
`r * z - p ≠ 0`. -/
theorem hasDerivAt_mobiusInvolution {p q r z : ℂ} (hz : r * z - p ≠ 0) :
    HasDerivAt (mobiusInvolution p q r) (-(p ^ 2 + q * r) / (r * z - p) ^ 2) z := by
  rw [funext (mobiusInvolution_def p q r)]
  have hnum : HasDerivAt (fun w : ℂ ↦ p * w + q) p z := by
    simpa using (hasDerivAt_id z |>.const_mul p).add_const q
  have hden : HasDerivAt (fun w : ℂ ↦ r * w - p) r z := by
    simpa using (hasDerivAt_id z |>.const_mul r).sub_const p
  exact (hnum.div hden hz).congr_deriv (by congr 1; ring)

/-- `deriv` form of the derivative of `mobiusInvolution p q r` when `r * z - p ≠ 0`. -/
@[simp, grind =]
theorem deriv_mobiusInvolution {p q r z : ℂ} (hz : r * z - p ≠ 0) :
    deriv (mobiusInvolution p q r) z = -(p ^ 2 + q * r) / (r * z - p) ^ 2 :=
  (hasDerivAt_mobiusInvolution hz).deriv

end MobiusInvolution

/-! ### 2. Fundamental Bidifferential (Bergman Kernel) and Universal Degree-Two Identity -/

section BergmanKernel

/-- The **fundamental bidifferential (Bergman kernel)** on the Riemann sphere in a global
coordinate: `bergmanKernel z₁ z₂ = 1 / (z₁ - z₂) ^ 2` (taking `0` on `z₁ = z₂`). -/
def bergmanKernel (z₁ z₂ : ℂ) : ℂ := 1 / (z₁ - z₂) ^ 2

/-- Definitional formula for `bergmanKernel`. -/
@[grind =]
theorem bergmanKernel_def (z₁ z₂ : ℂ) : bergmanKernel z₁ z₂ = 1 / (z₁ - z₂) ^ 2 := by rfl

/-- Symmetry of the Bergman kernel: `bergmanKernel z₁ z₂ = bergmanKernel z₂ z₁`. -/
theorem bergmanKernel_comm (z₁ z₂ : ℂ) : bergmanKernel z₁ z₂ = bergmanKernel z₂ z₁ := by
  rw [bergmanKernel_def, bergmanKernel_def, sub_sq_comm]

@[simp, grind =]
theorem bergmanKernel_self (z : ℂ) : bergmanKernel z z = 0 := by simp [bergmanKernel]

@[simp, grind =]
theorem bergmanKernel_add_const (z₁ z₂ c : ℂ) :
    bergmanKernel (z₁ + c) (z₂ + c) = bergmanKernel z₁ z₂ := by simp [bergmanKernel]

@[simp, grind =]
theorem bergmanKernel_sub_const (z₁ z₂ c : ℂ) :
    bergmanKernel (z₁ - c) (z₂ - c) = bergmanKernel z₁ z₂ := by simp [bergmanKernel]

@[simp, grind =]
theorem bergmanKernel_neg (z₁ z₂ : ℂ) : bergmanKernel (-z₁) (-z₂) = bergmanKernel z₁ z₂ := by
  rw [bergmanKernel_def, bergmanKernel_def]; congr 1; ring

/-- Analyticity of `z ↦ bergmanKernel z z₂` away from `z = z₂`. -/
theorem analyticAt_bergmanKernel_left {z₁ z₂ : ℂ} (h : z₁ ≠ z₂) :
    AnalyticAt ℂ (fun z ↦ bergmanKernel z z₂) z₁ := by
  rw [funext fun z ↦ bergmanKernel_def z z₂]
  exact analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
    (pow_ne_zero 2 (sub_ne_zero.mpr h))

/-- Analyticity of `z ↦ bergmanKernel z₁ z` away from `z = z₁`. -/
theorem analyticAt_bergmanKernel_right {z₁ z₂ : ℂ} (h : z₁ ≠ z₂) :
    AnalyticAt ℂ (bergmanKernel z₁) z₂ := by
  rw [funext fun z ↦ bergmanKernel_comm z₁ z]; exact analyticAt_bergmanKernel_left h.symm

/-- Meromorphicity of `z ↦ bergmanKernel z z₂` everywhere on `ℂ`. -/
theorem meromorphicAt_bergmanKernel_left (z₁ z₂ : ℂ) :
    MeromorphicAt (fun z ↦ bergmanKernel z z₂) z₁ := by
  rw [funext fun z ↦ bergmanKernel_def z z₂]; fun_prop

/-- Meromorphicity of `z ↦ bergmanKernel z₁ z` everywhere on `ℂ`. -/
theorem meromorphicAt_bergmanKernel_right (z₁ z₂ : ℂ) :
    MeromorphicAt (bergmanKernel z₁) z₂ := by
  rw [funext fun z ↦ bergmanKernel_comm z₁ z]; exact meromorphicAt_bergmanKernel_left z₂ z₁

/-- **Conformal invariance of the Bergman bidifferential under a Möbius involution**:
`σ'(z₁) * σ'(z₂) * B(σ(z₁), σ(z₂)) = B(z₁, z₂)` whenever `p ^ 2 + q * r ≠ 0` and
neither `z₁` nor `z₂` is a pole of `σ`. -/
theorem bergmanKernel_comp_mobiusInvolution {p q r z₁ z₂ : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hz₁ : r * z₁ - p ≠ 0) (hz₂ : r * z₂ - p ≠ 0) :
    deriv (mobiusInvolution p q r) z₁ * deriv (mobiusInvolution p q r) z₂ *
        bergmanKernel (mobiusInvolution p q r z₁) (mobiusInvolution p q r z₂) =
      bergmanKernel z₁ z₂ := by
  by_cases h12 : z₁ = z₂
  · subst h12; simp
  · rw [deriv_mobiusInvolution hz₁, deriv_mobiusInvolution hz₂, bergmanKernel_def,
      bergmanKernel_def, mobiusInvolution_sub_mobiusInvolution hz₁ hz₂]
    have hsub : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
    field_simp

private lemma quad_comp_mobiusInvolution {a₂ a₁ a₀ p q r z : ℂ}
    (hN : a₁ * p + a₀ * r = a₂ * q) (hz : r * z - p ≠ 0) :
    a₂ * ((p * z + q) / (r * z - p)) ^ 2 + a₁ * ((p * z + q) / (r * z - p)) + a₀ =
      ((p ^ 2 + q * r) / (r * z - p) ^ 2) * (a₂ * z ^ 2 + a₁ * z + a₀) := by
  have hden2 : (r * z - p) ^ 2 ≠ 0 := pow_ne_zero 2 hz
  apply mul_left_cancel₀ hden2
  calc
    (r * z - p) ^ 2 *
        (a₂ * ((p * z + q) / (r * z - p)) ^ 2 + a₁ * ((p * z + q) / (r * z - p)) + a₀)
      = a₂ * (((r * z - p) * ((p * z + q) / (r * z - p))) ^ 2) +
          a₁ * (r * z - p) * ((r * z - p) * ((p * z + q) / (r * z - p))) +
          a₀ * (r * z - p) ^ 2 := by ring
    _ = a₂ * (p * z + q) ^ 2 + a₁ * (r * z - p) * (p * z + q) + a₀ * (r * z - p) ^ 2 := by
      rw [mul_div_cancel₀ _ hz]
    _ = (p ^ 2 + q * r) * (a₂ * z ^ 2 + a₁ * z + a₀) := by
      linear_combination (r * z ^ 2 - 2 * p * z - q) * hN
    _ = (r * z - p) ^ 2 *
        (((p ^ 2 + q * r) / (r * z - p) ^ 2) * (a₂ * z ^ 2 + a₁ * z + a₀)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hden2]

/-- **Universal invariance criterion for degree-two rational functions**:
a quadratic rational function `x(z) = (a₂ z² + a₁ z + a₀) / (b₂ z² + b₁ z + b₀)` is
invariant under `σ(z) = (p z + q) / (r z - p)` whenever `a₁ * p + a₀ * r = a₂ * q` and
`b₁ * p + b₀ * r = b₂ * q` (with `p ^ 2 + q * r ≠ 0` and `r * z - p ≠ 0`). -/
theorem degreeTwo_rational_comp_mobiusInvolution
    {a₂ a₁ a₀ b₂ b₁ b₀ p q r z : ℂ}
    (hN : a₁ * p + a₀ * r = a₂ * q) (hD : b₁ * p + b₀ * r = b₂ * q)
    (hdet : p ^ 2 + q * r ≠ 0) (hz : r * z - p ≠ 0) :
    (a₂ * mobiusInvolution p q r z ^ 2 + a₁ * mobiusInvolution p q r z + a₀) /
        (b₂ * mobiusInvolution p q r z ^ 2 + b₁ * mobiusInvolution p q r z + b₀) =
      (a₂ * z ^ 2 + a₁ * z + a₀) / (b₂ * z ^ 2 + b₁ * z + b₀) := by
  rw [mobiusInvolution_def, quad_comp_mobiusInvolution hN hz, quad_comp_mobiusInvolution hD hz]
  exact mul_div_mul_left _ _ (div_ne_zero hdet (pow_ne_zero 2 hz))

private lemma hasDerivAt_quad (a₂ a₁ a₀ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ a₂ * w ^ 2 + a₁ * w + a₀) (2 * a₂ * z + a₁) z := by
  have h12 := HasDerivAt.add (f := fun w : ℂ ↦ a₂ * w ^ 2) (g := fun w : ℂ ↦ a₁ * w)
    ((hasDerivAt_pow 2 z).const_mul a₂) ((hasDerivAt_id z).const_mul a₁)
  exact (h12.add_const a₀).congr_deriv (by ring)

private lemma deriv_degreeTwo_rational {x : ℂ → ℂ} {a₂ a₁ a₀ b₂ b₁ b₀ z : ℂ}
    (hx_eq : ∀ w, x w = (a₂ * w ^ 2 + a₁ * w + a₀) / (b₂ * w ^ 2 + b₁ * w + b₀))
    (hD : b₂ * z ^ 2 + b₁ * z + b₀ ≠ 0) :
    deriv x z =
      ((a₂ * b₁ - a₁ * b₂) * z ^ 2 +
          2 * (a₂ * b₀ - a₀ * b₂) * z + (a₁ * b₀ - a₀ * b₁)) /
        (b₂ * z ^ 2 + b₁ * z + b₀) ^ 2 := by
  rw [funext hx_eq]
  have hq := (hasDerivAt_quad a₂ a₁ a₀ z).div (hasDerivAt_quad b₂ b₁ b₀ z) hD
  exact (hq.congr_deriv (by congr 1; ring)).deriv

private lemma bergmanKernel_add_mobiusInvolution_pure {p q r z₁ z₂ : ℂ}
    (hz₁₂ : z₁ ≠ z₂) (hrz₂ : r * z₂ - p ≠ 0)
    (hanti : r * z₁ * z₂ - p * (z₁ + z₂) - q ≠ 0) :
    bergmanKernel z₁ z₂ +
        deriv (mobiusInvolution p q r) z₂ * bergmanKernel z₁ (mobiusInvolution p q r z₂) =
      (r * z₁ ^ 2 - 2 * p * z₁ - q) * (r * z₂ ^ 2 - 2 * p * z₂ - q) /
        ((z₁ - z₂) ^ 2 * (r * z₁ * z₂ - p * (z₁ + z₂) - q) ^ 2) := by
  have hz₁σ_eq : z₁ - mobiusInvolution p q r z₂ =
      (r * z₁ * z₂ - p * (z₁ + z₂) - q) / (r * z₂ - p) := by
    rw [mobiusInvolution_def, sub_div' hrz₂]; congr 1; ring
  have hterm2 : deriv (mobiusInvolution p q r) z₂ *
        bergmanKernel z₁ (mobiusInvolution p q r z₂) =
      -(p ^ 2 + q * r) / (r * z₁ * z₂ - p * (z₁ + z₂) - q) ^ 2 := by
    rw [deriv_mobiusInvolution hrz₂, bergmanKernel_def, hz₁σ_eq]; field_simp
  rw [hterm2, bergmanKernel_def,
    div_add_div _ _ (pow_ne_zero 2 (sub_ne_zero.mpr hz₁₂)) (pow_ne_zero 2 hanti)]
  congr 1; ring

private lemma degreeTwo_invariant_cross_relations {a₂ a₁ a₀ b₂ b₁ b₀ p q r : ℂ}
    (hN : a₁ * p + a₀ * r = a₂ * q) (hD : b₁ * p + b₀ * r = b₂ * q) :
    (r * (a₂ * b₀ - a₀ * b₂) = -p * (a₂ * b₁ - a₁ * b₂) ∧
      r * (a₁ * b₀ - a₀ * b₁) = -q * (a₂ * b₁ - a₁ * b₂)) ∧
    (p * (a₂ * b₁ - a₁ * b₂) = -r * (a₂ * b₀ - a₀ * b₂) ∧
      p * (a₁ * b₀ - a₀ * b₁) = q * (a₂ * b₀ - a₀ * b₂)) :=
  ⟨⟨by linear_combination -b₂ * hN + a₂ * hD, by linear_combination -b₁ * hN + a₁ * hD⟩,
    ⟨by linear_combination -b₂ * hN + a₂ * hD, by linear_combination b₀ * hN - a₀ * hD⟩⟩

/-- **Universal Bergman–involution identity** (`\label{thm:sc-bergman-involution}`): for any
degree-two rational function `x(z) = (a₂ z² + a₁ z + a₀) / (b₂ z² + b₁ z + b₀)` invariant under
`σ = mobiusInvolution p q r` (`a₁ p + a₀ r = a₂ q` and `b₁ p + b₀ r = b₂ q`), away from
poles and points where `x z₁ = x z₂`,
`bergmanKernel z₁ z₂ + deriv σ z₂ * bergmanKernel z₁ (σ z₂) =
deriv x z₁ * deriv x z₂ / (x z₁ - x z₂) ^ 2`. -/
theorem bergmanKernel_add_mobiusInvolution
    {x : ℂ → ℂ} {a₂ a₁ a₀ b₂ b₁ b₀ p q r z₁ z₂ : ℂ}
    (hx_eq : ∀ w, x w = (a₂ * w ^ 2 + a₁ * w + a₀) / (b₂ * w ^ 2 + b₁ * w + b₀))
    (hN : a₁ * p + a₀ * r = a₂ * q) (hD : b₁ * p + b₀ * r = b₂ * q)
    (hD₁ : b₂ * z₁ ^ 2 + b₁ * z₁ + b₀ ≠ 0) (hD₂ : b₂ * z₂ ^ 2 + b₁ * z₂ + b₀ ≠ 0)
    (hrz₂ : r * z₂ - p ≠ 0) (hx : x z₁ ≠ x z₂) :
    bergmanKernel z₁ z₂ +
        deriv (mobiusInvolution p q r) z₂ * bergmanKernel z₁ (mobiusInvolution p q r z₂) =
      deriv x z₁ * deriv x z₂ / (x z₁ - x z₂) ^ 2 := by
  have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hx (by rw [h])
  have hsub12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz₁₂
  set Δ₂₁ := a₂ * b₁ - a₁ * b₂; set Δ₂₀ := a₂ * b₀ - a₀ * b₂; set Δ₁₀ := a₁ * b₀ - a₀ * b₁
  set Q := Δ₂₁ * z₁ * z₂ + Δ₂₀ * (z₁ + z₂) + Δ₁₀
  set W₁ := Δ₂₁ * z₁ ^ 2 + 2 * Δ₂₀ * z₁ + Δ₁₀; set W₂ := Δ₂₁ * z₂ ^ 2 + 2 * Δ₂₀ * z₂ + Δ₁₀
  set D₁ := b₂ * z₁ ^ 2 + b₁ * z₁ + b₀; set D₂ := b₂ * z₂ ^ 2 + b₁ * z₂ + b₀
  have hx_diff : x z₁ - x z₂ = (z₁ - z₂) * Q / (D₁ * D₂) := by
    rw [hx_eq z₁, hx_eq z₂, div_sub_div _ _ hD₁ hD₂]
    congr 1; simp only [Q, Δ₂₁, Δ₂₀, Δ₁₀, D₁, D₂]; ring
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hx (sub_eq_zero.mp (by rw [hx_diff, hQ0, mul_zero, zero_div]))
  rw [deriv_degreeTwo_rational hx_eq hD₁, deriv_degreeTwo_rational hx_eq hD₂, hx_diff]
  have hrel := degreeTwo_invariant_cross_relations hN hD
  have hrQ : r * Q = Δ₂₁ * (r * z₁ * z₂ - p * (z₁ + z₂) - q) := by
    simp only [Q]; linear_combination (z₁ + z₂) * hrel.1.1 + hrel.1.2
  have hpQ : p * Q = -Δ₂₀ * (r * z₁ * z₂ - p * (z₁ + z₂) - q) := by
    simp only [Q]; linear_combination z₁ * z₂ * hrel.2.1 + hrel.2.2
  have hanti : r * z₁ * z₂ - p * (z₁ + z₂) - q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hrQ hpQ
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · exact hQ_ne ((mul_eq_zero.mp hpQ).resolve_left (by simpa [hr0] using hrz₂))
    · exact hQ_ne ((mul_eq_zero.mp hrQ).resolve_left hr_ne)
  rw [bergmanKernel_add_mobiusInvolution_pure hz₁₂ hrz₂ hanti]
  have hrW₁ : r * W₁ = Δ₂₁ * (r * z₁ ^ 2 - 2 * p * z₁ - q) := by
    simp only [W₁]; linear_combination 2 * z₁ * hrel.1.1 + hrel.1.2
  have hrW₂ : r * W₂ = Δ₂₁ * (r * z₂ ^ 2 - 2 * p * z₂ - q) := by
    simp only [W₂]; linear_combination 2 * z₂ * hrel.1.1 + hrel.1.2
  have hpW₁ : p * W₁ = -Δ₂₀ * (r * z₁ ^ 2 - 2 * p * z₁ - q) := by
    simp only [W₁]; linear_combination z₁ ^ 2 * hrel.2.1 + hrel.2.2
  have hpW₂ : p * W₂ = -Δ₂₀ * (r * z₂ ^ 2 - 2 * p * z₂ - q) := by
    simp only [W₂]; linear_combination z₂ ^ 2 * hrel.2.1 + hrel.2.2
  have hscale : W₁ * W₂ / Q ^ 2 =
      (r * z₁ ^ 2 - 2 * p * z₁ - q) * (r * z₂ ^ 2 - 2 * p * z₂ - q) /
        (r * z₁ * z₂ - p * (z₁ + z₂) - q) ^ 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hQ_ne) (pow_ne_zero 2 hanti)]
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · have hp_ne : p ≠ 0 := by simpa [hr0] using hrz₂
      have hmul : (p * W₁) * (p * W₂) * (r * z₁ * z₂ - p * (z₁ + z₂) - q) ^ 2 =
          (p * Q) ^ 2 * (r * z₁ ^ 2 - 2 * p * z₁ - q) * (r * z₂ ^ 2 - 2 * p * z₂ - q) := by
        rw [hpW₁, hpW₂, hpQ]; ring
      apply mul_left_cancel₀ (pow_ne_zero 2 hp_ne); linear_combination hmul
    · have hmul : (r * W₁) * (r * W₂) * (r * z₁ * z₂ - p * (z₁ + z₂) - q) ^ 2 =
          (r * Q) ^ 2 * (r * z₁ ^ 2 - 2 * p * z₁ - q) * (r * z₂ ^ 2 - 2 * p * z₂ - q) := by
        rw [hrW₁, hrW₂, hrQ]; ring
      apply mul_left_cancel₀ (pow_ne_zero 2 hr_ne); linear_combination hmul
  change _ = (W₁ / D₁ ^ 2) * (W₂ / D₂ ^ 2) / ((z₁ - z₂) * Q / (D₁ * D₂)) ^ 2
  have hdiv : (W₁ / D₁ ^ 2) * (W₂ / D₂ ^ 2) / ((z₁ - z₂) * Q / (D₁ * D₂)) ^ 2 =
      (W₁ * W₂ / Q ^ 2) / (z₁ - z₂) ^ 2 := by field_simp
  rw [hdiv, hscale, div_div,
    mul_comm ((r * z₁ * z₂ - p * (z₁ + z₂) - q) ^ 2) ((z₁ - z₂) ^ 2)]

/-- **Symmetric Bergman–involution identity** in the first argument:
`bergmanKernel z₁ z₂ + deriv σ z₁ * bergmanKernel (σ z₁) z₂ =
deriv x z₁ * deriv x z₂ / (x z₁ - x z₂) ^ 2`. -/
theorem bergmanKernel_add_mobiusInvolution_left
    {x : ℂ → ℂ} {a₂ a₁ a₀ b₂ b₁ b₀ p q r z₁ z₂ : ℂ}
    (hx_eq : ∀ w, x w = (a₂ * w ^ 2 + a₁ * w + a₀) / (b₂ * w ^ 2 + b₁ * w + b₀))
    (hN : a₁ * p + a₀ * r = a₂ * q) (hD : b₁ * p + b₀ * r = b₂ * q)
    (hD₁ : b₂ * z₁ ^ 2 + b₁ * z₁ + b₀ ≠ 0) (hD₂ : b₂ * z₂ ^ 2 + b₁ * z₂ + b₀ ≠ 0)
    (hrz₁ : r * z₁ - p ≠ 0) (hx : x z₁ ≠ x z₂) :
    bergmanKernel z₁ z₂ +
        deriv (mobiusInvolution p q r) z₁ * bergmanKernel (mobiusInvolution p q r z₁) z₂ =
      deriv x z₁ * deriv x z₂ / (x z₁ - x z₂) ^ 2 := by
  have hsymm := bergmanKernel_add_mobiusInvolution hx_eq hN hD hD₂ hD₁ hrz₁ hx.symm
  rw [bergmanKernel_comm z₂ z₁, bergmanKernel_comm z₂ (mobiusInvolution p q r z₁)] at hsymm
  rw [hsymm, mul_comm (deriv x z₁) (deriv x z₂), sub_sq_comm]

end BergmanKernel

/-! ### 3. Cauchy–Bergman Kernel `ηᶜ(z)` and Residue Extraction -/

section EtaKernel

/-- The **Cauchy–Bergman kernel** `ηᶜ(z) = 1 / (z - c) - 1 / (z - σc)` on `ℂ`, representing
the integral of the Bergman bidifferential `B(z, ·)` from `σc` to `c`. -/
def etaKernel (c σc z : ℂ) : ℂ := 1 / (z - c) - 1 / (z - σc)

/-- The **infinite-partner Cauchy–Bergman kernel** `ηᶜ(z) = 1 / (z - c)`, arising when the
involution sends `c` to `∞` (so the second pole lies at `∞`). -/
def etaKernelInfty (c z : ℂ) : ℂ := 1 / (z - c)

/-- Definitional formula for `etaKernel`. -/
@[grind =]
theorem etaKernel_def (c σc z : ℂ) : etaKernel c σc z = 1 / (z - c) - 1 / (z - σc) := by rfl

/-- Definitional formula for `etaKernelInfty`. -/
@[grind =]
theorem etaKernelInfty_def (c z : ℂ) : etaKernelInfty c z = 1 / (z - c) := by rfl

/-- Swapping `c` and `σc` negates `etaKernel`. -/
theorem etaKernel_swap (c σc z : ℂ) : etaKernel σc c z = -etaKernel c σc z := by
  rw [etaKernel_def, etaKernel_def]; ring

@[simp, grind =]
theorem etaKernel_self (c z : ℂ) : etaKernel c c z = 0 := by simp [etaKernel]

@[simp, grind =]
theorem etaKernel_add_const (c σc z a : ℂ) :
    etaKernel (c + a) (σc + a) (z + a) = etaKernel c σc z := by simp [etaKernel]

@[simp, grind =]
theorem etaKernel_sub_const (c σc z a : ℂ) :
    etaKernel (c - a) (σc - a) (z - a) = etaKernel c σc z := by simp [etaKernel]

@[simp, grind =]
theorem etaKernel_neg (c σc z : ℂ) : etaKernel (-c) (-σc) (-z) = -etaKernel c σc z := by
  rw [etaKernel_def, etaKernel_def, show -z - -c = -(z - c) by ring,
    show -z - -σc = -(z - σc) by ring, div_neg, div_neg]
  ring

@[simp, grind =]
theorem etaKernelInfty_add_const (c z a : ℂ) :
    etaKernelInfty (c + a) (z + a) = etaKernelInfty c z := by simp [etaKernelInfty]

@[simp, grind =]
theorem etaKernelInfty_sub_const (c z a : ℂ) :
    etaKernelInfty (c - a) (z - a) = etaKernelInfty c z := by simp [etaKernelInfty]

@[simp, grind =]
theorem etaKernelInfty_neg (c z : ℂ) : etaKernelInfty (-c) (-z) = -etaKernelInfty c z := by
  rw [etaKernelInfty_def, etaKernelInfty_def, show -z - -c = -(z - c) by ring, div_neg]

/-- Combined fraction form of `etaKernel` away from its poles `z = c` and `z = σc`. -/
theorem etaKernel_eq_div {c σc z : ℂ} (hc : z ≠ c) (hσc : z ≠ σc) :
    etaKernel c σc z = (c - σc) / ((z - c) * (z - σc)) := by
  rw [etaKernel_def, div_sub_div _ _ (sub_ne_zero.mpr hc) (sub_ne_zero.mpr hσc)]; congr 1; ring

/-- Antiderivative relation for the Cauchy–Bergman kernel: `w ↦ 1 / (z - w)` has complex
derivative `bergmanKernel z w` whenever `z ≠ w`. -/
theorem hasDerivAt_etaKernel_antideriv {z w : ℂ} (h : z ≠ w) :
    HasDerivAt (fun u ↦ 1 / (z - u)) (bergmanKernel z w) w := by
  have hsub : HasDerivAt (fun u : ℂ ↦ z - u) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub z
  exact ((hasDerivAt_const w (1 : ℂ)).div hsub (sub_ne_zero.mpr h)).congr_deriv
    (by rw [bergmanKernel_def]; ring)

/-- Derivative of `etaKernel c σc z` with respect to the upper endpoint `c`. -/
theorem hasDerivAt_etaKernel_left {c σc z : ℂ} (hc : z ≠ c) :
    HasDerivAt (fun u ↦ etaKernel u σc z) (bergmanKernel z c) c := by
  rw [funext fun u ↦ etaKernel_def u σc z]
  simpa using (hasDerivAt_etaKernel_antideriv hc).sub_const (1 / (z - σc))

/-- Derivative of `etaKernel c σc z` with respect to the lower endpoint `σc`. -/
theorem hasDerivAt_etaKernel_right {c σc z : ℂ} (hσc : z ≠ σc) :
    HasDerivAt (fun u ↦ etaKernel c u z) (-bergmanKernel z σc) σc := by
  rw [funext fun u ↦ etaKernel_def c u z]
  have hd := HasDerivAt.sub (f := fun _ : ℂ ↦ 1 / (z - c)) (g := fun u : ℂ ↦ 1 / (z - u))
    (hasDerivAt_const σc (1 / (z - c))) (hasDerivAt_etaKernel_antideriv hσc)
  exact hd.congr_deriv (by ring)

/-- **Anti-invariance of `etaKernel` under a Möbius involution**:
`σ'(z) * ηᶜ(σ(z)) = -ηᶜ(z)` away from `z = c`, `z = σ(c)`, and the poles of `σ`. -/
theorem etaKernel_comp_mobiusInvolution {p q r c z : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hc : r * c - p ≠ 0) (hz : r * z - p ≠ 0)
    (hzc : z ≠ c) (hzσc : z ≠ mobiusInvolution p q r c) :
    deriv (mobiusInvolution p q r) z *
        etaKernel c (mobiusInvolution p q r c) (mobiusInvolution p q r z) =
      -etaKernel c (mobiusInvolution p q r c) z := by
  by_cases hcσc : c = mobiusInvolution p q r c
  · simp [← hcσc]
  · have hσc : r * mobiusInvolution p q r c - p ≠ 0 := mul_mobiusInvolution_sub_ne_zero hdet hc
    have hσz_c : mobiusInvolution p q r z ≠ c := fun h ↦
      hzσc ((mobiusInvolution_eq_iff hdet hz hc).mp h)
    have hσz_σc : mobiusInvolution p q r z ≠ mobiusInvolution p q r c := by
      intro h
      have h' := mobiusInvolution_sub_mobiusInvolution (q := q) hz hc
      rw [h, sub_self] at h'
      have hmul : -(p ^ 2 + q * r) * (z - c) = 0 :=
        (div_eq_zero_iff.mp h'.symm).resolve_right (mul_ne_zero hz hc)
      exact hzc (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hdet)))
    rw [deriv_mobiusInvolution hz, etaKernel_eq_div hσz_c hσz_σc, etaKernel_eq_div hzc hzσc,
      show mobiusInvolution p q r z - c =
          mobiusInvolution p q r z - mobiusInvolution p q r (mobiusInvolution p q r c) by
        rw [mobiusInvolution_involutive hdet hc],
      mobiusInvolution_sub_mobiusInvolution hz hσc, mobiusInvolution_sub_mobiusInvolution hz hc,
      mul_mobiusInvolution_sub hc]
    have hzc_ne : z - c ≠ 0 := sub_ne_zero.mpr hzc
    have hzσc_ne : z - mobiusInvolution p q r c ≠ 0 := sub_ne_zero.mpr hzσc
    field_simp

/-- **Anti-invariance of `etaKernelInfty` under a Möbius involution** whose pole is at `c`
(`r * c - p = 0`, so `σ(c) = ∞`): `σ'(z) * ηᶜ_∞(σ(z)) = -ηᶜ_∞(z)` whenever
`p ^ 2 + q * r ≠ 0` and `r * z - p ≠ 0`. -/
theorem etaKernelInfty_comp_mobiusInvolution {p q r c z : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hc : r * c - p = 0) (hz : r * z - p ≠ 0) :
    deriv (mobiusInvolution p q r) z * etaKernelInfty c (mobiusInvolution p q r z) =
      -etaKernelInfty c z := by
  have hr : r ≠ 0 := fun hr0 ↦ hdet (by simp [hr0, show p = 0 by simpa [hr0] using hc])
  have hp_eq : p = r * c := (sub_eq_zero.mp hc).symm
  have hzc : z - c ≠ 0 := fun h0 ↦ hz (by rw [sub_eq_zero.mp h0, hc])
  have hσz_c : mobiusInvolution p q r z - c = (p ^ 2 + q * r) / (r * (r * z - p)) := by
    rw [mobiusInvolution_def, div_sub' hz, div_eq_div_iff hz (mul_ne_zero hr hz), hp_eq]; ring
  rw [deriv_mobiusInvolution hz, etaKernelInfty_def, etaKernelInfty_def, hσz_c,
    show r * z - p = r * (z - c) by rw [hp_eq]; ring]
  field_simp

/-- Residue of `z ↦ etaKernel c σc z` at the first pole `c` is `1` when `c ≠ σc`. -/
@[simp]
theorem residue_etaKernel_left {c σc : ℂ} (h : c ≠ σc) :
    TauCeti.Contour.residue (fun z ↦ etaKernel c σc z) c = 1 := by
  have heq : (fun z ↦ etaKernel c σc z) = (fun z ↦ (z - c)⁻¹) - (fun z ↦ (z - σc)⁻¹) := by
    ext z; simp [etaKernel_def, one_div]
  have hm1 : MeromorphicAt (fun z ↦ (z - c)⁻¹) c := TauCeti.Contour.meromorphicAt_sub_inv c
  have ha2 : AnalyticAt ℂ (fun z ↦ (z - σc)⁻¹) c :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)
  rw [heq, TauCeti.Contour.residue_sub hm1 ha2.meromorphicAt,
    TauCeti.Contour.residue_sub_inv, TauCeti.Contour.residue_eq_zero_of_analyticAt ha2, sub_zero]

/-- Residue of `z ↦ etaKernel c σc z` at the second pole `σc` is `-1` when `c ≠ σc`. -/
@[simp]
theorem residue_etaKernel_right {c σc : ℂ} (h : c ≠ σc) :
    TauCeti.Contour.residue (fun z ↦ etaKernel c σc z) σc = -1 := by
  have hswap : (fun z ↦ etaKernel c σc z) = (-1 : ℂ) • fun z ↦ etaKernel σc c z := by
    ext z; rw [Pi.smul_apply, smul_eq_mul, etaKernel_swap c σc z]; ring
  rw [hswap, TauCeti.Contour.residue_const_smul, residue_etaKernel_left h.symm]; simp

/-- Residue of `z ↦ etaKernelInfty c z` at `c` is `1`. -/
@[simp]
theorem residue_etaKernelInfty (c : ℂ) :
    TauCeti.Contour.residue (fun z ↦ etaKernelInfty c z) c = 1 := by
  simp [etaKernelInfty_def, one_div]

/-- **Cauchy–Bergman residue extraction**: for `f` and `σ` analytic at `z₀` with `σ z₀ ≠ z₀`,
`TauCeti.Contour.residue (fun z ↦ etaKernel z (σ z) z₀ * f z) z₀ = -f z₀`. -/
theorem residue_etaKernel_mul_analyticAt {f σ : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hσ : AnalyticAt ℂ σ z₀) (hσ_ne : σ z₀ ≠ z₀) :
    TauCeti.Contour.residue (fun z ↦ etaKernel z (σ z) z₀ * f z) z₀ = -f z₀ := by
  have heq : (fun z ↦ etaKernel z (σ z) z₀ * f z) =
      (fun z ↦ (-f) z / (z - z₀) ^ (0 + 1)) - (fun z ↦ (z₀ - σ z)⁻¹ * f z) := by
    ext z; simp only [Pi.sub_apply, Pi.neg_apply, etaKernel_def, zero_add, pow_one, one_div]
    rw [show (z₀ - z)⁻¹ = -(z - z₀)⁻¹ by rw [← inv_neg, neg_sub]]; ring
  have hm1 : MeromorphicAt (fun z ↦ (-f) z / (z - z₀) ^ (0 + 1)) z₀ :=
    hf.neg.meromorphicAt.fun_div ((analyticAt_id.sub analyticAt_const).pow 1).meromorphicAt
  have ha2 : AnalyticAt ℂ (fun z ↦ (z₀ - σ z)⁻¹ * f z) z₀ :=
    ((analyticAt_const.sub hσ).inv (sub_ne_zero.mpr hσ_ne.symm)).mul hf
  rw [heq, TauCeti.Contour.residue_sub hm1 ha2.meromorphicAt,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hf.neg 0,
    TauCeti.Contour.residue_eq_zero_of_analyticAt ha2]
  simp

/-- **Infinite-partner Cauchy–Bergman residue extraction**: for `f` analytic at `z₀`,
`TauCeti.Contour.residue (fun z ↦ etaKernelInfty z z₀ * f z) z₀ = -f z₀`. -/
theorem residue_etaKernelInfty_mul_analyticAt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) :
    TauCeti.Contour.residue (fun z ↦ etaKernelInfty z z₀ * f z) z₀ = -f z₀ := by
  have heq : (fun z ↦ etaKernelInfty z z₀ * f z) = fun z ↦ (-f) z / (z - z₀) ^ (0 + 1) := by
    ext z; simp only [Pi.neg_apply, etaKernelInfty_def, zero_add, pow_one, one_div]
    rw [show (z₀ - z)⁻¹ = -(z - z₀)⁻¹ by rw [← inv_neg, neg_sub]]; ring
  rw [heq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hf.neg 0]; simp

private lemma hasDerivAt_deriv_eq_iteratedDeriv_two {x : ℂ → ℂ} {z : ℂ} (hx : AnalyticAt ℂ x z) :
    HasDerivAt (deriv x) (iteratedDeriv 2 x z) z := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact hx.deriv.differentiableAt.hasDerivAt

private lemma sq_sub_const_jets {x : ℂ → ℂ} {zᵢ : ℂ} (hx : AnalyticAt ℂ x zᵢ) :
    deriv (fun z ↦ (x z - x zᵢ) ^ 2) zᵢ = 0 ∧
      iteratedDeriv 2 (fun z ↦ (x z - x zᵢ) ^ 2) zᵢ = 2 * deriv x zᵢ ^ 2 ∧
      iteratedDeriv 3 (fun z ↦ (x z - x zᵢ) ^ 2) zᵢ =
        6 * deriv x zᵢ * iteratedDeriv 2 x zᵢ := by
  set h : ℂ → ℂ := fun z ↦ (x z - x zᵢ) ^ 2
  have hh_near : ∀ᶠ z in 𝓝 zᵢ, AnalyticAt ℂ x z := hx.eventually_analyticAt
  have hd1_eq : deriv h =ᶠ[𝓝 zᵢ] fun z ↦ 2 * (x z - x zᵢ) * deriv x z := by
    filter_upwards [hh_near] with z hxz
    exact (((hxz.differentiableAt.hasDerivAt.sub_const (x zᵢ)).pow 2).congr_deriv (by ring)).deriv
  have hd2_eq : iteratedDeriv 2 h =ᶠ[𝓝 zᵢ]
      fun z ↦ 2 * deriv x z ^ 2 + 2 * (x z - x zᵢ) * iteratedDeriv 2 x z := by
    filter_upwards [hh_near, hd1_eq.deriv] with z hxz hdeq
    have h1 : HasDerivAt (fun w ↦ 2 * (x w - x zᵢ)) (2 * deriv x z) z := by
      simpa using (hxz.differentiableAt.hasDerivAt.sub_const (x zᵢ)).const_mul 2
    have hmul : HasDerivAt (fun w ↦ 2 * (x w - x zᵢ) * deriv x w)
        (2 * deriv x z ^ 2 + 2 * (x z - x zᵢ) * iteratedDeriv 2 x z) z :=
      (HasDerivAt.mul (c := fun w ↦ 2 * (x w - x zᵢ)) (d := deriv x)
        h1 (hasDerivAt_deriv_eq_iteratedDeriv_two hxz)).congr_deriv (by ring)
    rw [show iteratedDeriv 2 h z = deriv (deriv h) z by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one], hdeq, hmul.deriv]
  refine ⟨by rw [hd1_eq.eq_of_nhds]; simp, by rw [hd2_eq.eq_of_nhds]; simp, ?_⟩
  have hterm1 : HasDerivAt (fun z ↦ 2 * deriv x z ^ 2)
      (4 * deriv x zᵢ * iteratedDeriv 2 x zᵢ) zᵢ :=
    (((hasDerivAt_deriv_eq_iteratedDeriv_two hx).pow 2).const_mul 2).congr_deriv (by ring)
  have h1 : HasDerivAt (fun w ↦ 2 * (x w - x zᵢ)) (2 * deriv x zᵢ) zᵢ := by
    simpa using (hx.differentiableAt.hasDerivAt.sub_const (x zᵢ)).const_mul 2
  have h2_an : AnalyticAt ℂ (iteratedDeriv 2 x) zᵢ :=
    (hx.iterated_deriv 2).congr
      (Eventually.of_forall fun z ↦ (congrFun (iteratedDeriv_eq_iterate (n := 2)) z).symm)
  have hterm2 : HasDerivAt (fun z ↦ 2 * (x z - x zᵢ) * iteratedDeriv 2 x z)
      (2 * deriv x zᵢ * iteratedDeriv 2 x zᵢ) zᵢ :=
    (HasDerivAt.mul (c := fun w ↦ 2 * (x w - x zᵢ)) (d := iteratedDeriv 2 x)
      h1 h2_an.differentiableAt.hasDerivAt).congr_deriv (by simp)
  have hsum : HasDerivAt
      (fun z ↦ 2 * deriv x z ^ 2 + 2 * (x z - x zᵢ) * iteratedDeriv 2 x z)
      (6 * deriv x zᵢ * iteratedDeriv 2 x zᵢ) zᵢ :=
    (HasDerivAt.add (f := fun z ↦ 2 * deriv x z ^ 2)
      (g := fun z ↦ 2 * (x z - x zᵢ) * iteratedDeriv 2 x z) hterm1 hterm2).congr_deriv (by ring)
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2_eq.deriv_eq, hsum.deriv]

/-- **Double-pole Bergman pull-back residue extraction**: for `f` and `x` analytic at `zᵢ` with
`deriv x zᵢ ≠ 0`,
`TauCeti.Contour.residue (fun z ↦ f z * deriv x z * deriv x zᵢ / (x z - x zᵢ) ^ 2) zᵢ =
deriv f zᵢ`. -/
theorem residue_div_sub_sq_mul_deriv {f x : ℂ → ℂ} {zᵢ : ℂ}
    (hf : AnalyticAt ℂ f zᵢ) (hx : AnalyticAt ℂ x zᵢ) (hx' : deriv x zᵢ ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ f z * deriv x z * deriv x zᵢ / (x z - x zᵢ) ^ 2) zᵢ =
      deriv f zᵢ := by
  set g : ℂ → ℂ := fun z ↦ f z * deriv x z * deriv x zᵢ
  set h : ℂ → ℂ := fun z ↦ (x z - x zᵢ) ^ 2
  have hg : AnalyticAt ℂ g zᵢ := (hf.mul hx.deriv).mul analyticAt_const
  have hh : AnalyticAt ℂ h zᵢ := (hx.sub analyticAt_const).pow 2
  obtain ⟨hh1, hh2_val, hh3_val⟩ := sq_sub_const_jets hx
  have hh2_ne : iteratedDeriv 2 h zᵢ ≠ 0 := by
    rw [hh2_val]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hx')
  have hg1_val : deriv g zᵢ =
      (deriv f zᵢ * deriv x zᵢ + f zᵢ * iteratedDeriv 2 x zᵢ) * deriv x zᵢ := by
    have h1 := HasDerivAt.mul (c := f) (d := deriv x)
      hf.differentiableAt.hasDerivAt (hasDerivAt_deriv_eq_iteratedDeriv_two hx)
    exact (h1.mul_const (deriv x zᵢ)).deriv
  change TauCeti.Contour.residue (fun z ↦ g z / h z) zᵢ = deriv f zᵢ
  rw [TauCeti.Contour.residue_div_of_double_zero hg hh (by simp [h]) hh1 hh2_ne,
    hh2_val, hh3_val, hg1_val]
  simp only [g]; field_simp; ring

end EtaKernel

/-! ### 4. Nontrivial Witnesses: Joukowsky Covering and Affine Reflection -/

section Witnesses

/-- **Joukowsky covering Bergman–involution witness**: for `x(z) = (z ^ 2 + 1) / z` and its
involution `σ(z) = mobiusInvolution 0 1 1 z = 1 / z`, the universal Bergman–involution identity
holds whenever `z₁ ≠ 0`, `z₂ ≠ 0`, and `x(z₁) ≠ x(z₂)`. -/
theorem joukowsky_bergmanKernel_add_inv {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hx : (z₁ ^ 2 + 1) / z₁ ≠ (z₂ ^ 2 + 1) / z₂) :
    bergmanKernel z₁ z₂ +
        deriv (mobiusInvolution 0 1 1) z₂ * bergmanKernel z₁ (mobiusInvolution 0 1 1 z₂) =
      deriv (fun w : ℂ ↦ (w ^ 2 + 1) / w) z₁ * deriv (fun w : ℂ ↦ (w ^ 2 + 1) / w) z₂ /
        ((z₁ ^ 2 + 1) / z₁ - (z₂ ^ 2 + 1) / z₂) ^ 2 :=
  bergmanKernel_add_mobiusInvolution
    (a₂ := 1) (a₁ := 0) (a₀ := 1) (b₂ := 0) (b₁ := 1) (b₀ := 0) (p := 0) (q := 1) (r := 1)
    (fun w ↦ by ring) (by ring) (by ring) (by simpa using hz₁) (by simpa using hz₂)
    (by simpa using hz₂) hx

/-- Concrete numerical verification of the Joukowsky Bergman–involution identity at `z₁ = 2`,
`z₂ = 3`, where both sides equal `24 / 25`. -/
private theorem joukowsky_bergmanKernel_at_two_three :
    deriv (fun w : ℂ ↦ (w ^ 2 + 1) / w) 2 * deriv (fun w : ℂ ↦ (w ^ 2 + 1) / w) 3 /
        (((2 : ℂ) ^ 2 + 1) / 2 - ((3 : ℂ) ^ 2 + 1) / 3) ^ 2 = 24 / 25 := by
  have h := joukowsky_bergmanKernel_add_inv (z₁ := 2) (z₂ := 3) (by norm_num) (by norm_num)
    (by norm_num)
  rw [← h, deriv_mobiusInvolution (by norm_num), bergmanKernel_def, bergmanKernel_def,
    mobiusInvolution_zero_left]
  norm_num

/-- Concrete Joukowsky Cauchy–Bergman residue at `c = 2` (with `σ(2) = 1 / 2 ≠ 2`). -/
private theorem joukowsky_residue_etaKernel_at_two :
    TauCeti.Contour.residue (fun z ↦ etaKernel (2 : ℂ) (mobiusInvolution 0 1 1 2) z) 2 = 1 :=
  residue_etaKernel_left (by simp; norm_num)

/-- Concrete Cauchy–Bergman residue extraction on `f(z) = z ^ 2` at `z₀ = 2` for
`σ(z) = 1 / z`. -/
private theorem joukowsky_residue_etaKernel_mul_sq_at_two :
    TauCeti.Contour.residue
        (fun z ↦ etaKernel z (mobiusInvolution 0 1 1 z) (2 : ℂ) * z ^ 2) 2 = -4 := by
  have hσ : AnalyticAt ℂ (mobiusInvolution 0 1 1) (2 : ℂ) :=
    analyticAt_mobiusInvolution (by norm_num)
  have hσ_ne : mobiusInvolution 0 1 1 (2 : ℂ) ≠ 2 := by simp; norm_num
  rw [residue_etaKernel_mul_analyticAt (f := fun z : ℂ ↦ z ^ 2) (analyticAt_id.pow 2) hσ hσ_ne]
  norm_num

/-- Concrete double-pole Bergman residue extraction for the Joukowsky covering at `zᵢ = 2` with
`f(z) = z ^ 3`, yielding `deriv (fun z ↦ z ^ 3) 2 = 12`. -/
private theorem joukowsky_residue_div_sub_sq_at_two :
    TauCeti.Contour.residue
        (fun z ↦ z ^ 3 * deriv (fun w : ℂ ↦ (w ^ 2 + 1) / w) z *
            deriv (fun w : ℂ ↦ (w ^ 2 + 1) / w) 2 /
          ((z ^ 2 + 1) / z - ((2 : ℂ) ^ 2 + 1) / 2) ^ 2) 2 = 12 := by
  set x : ℂ → ℂ := fun w ↦ (w ^ 2 + 1) / w
  have hx : AnalyticAt ℂ x 2 :=
    ((analyticAt_id.pow 2).add analyticAt_const).div analyticAt_id two_ne_zero
  have hx' : deriv x 2 ≠ 0 := by
    rw [deriv_degreeTwo_rational (x := x) (a₂ := 1) (a₁ := 0) (a₀ := 1)
      (b₂ := 0) (b₁ := 1) (b₀ := 0) (z := 2) (fun w ↦ by simp only [x]; ring) (by norm_num)]
    norm_num
  have hres := residue_div_sub_sq_mul_deriv
    (f := fun z : ℂ ↦ z ^ 3) (analyticAt_id.pow 3) hx hx'
  have hf_deriv : deriv (fun z : ℂ ↦ z ^ 3) 2 = 12 := by
    rw [(hasDerivAt_pow 3 (2 : ℂ)).deriv]; norm_num
  simpa [x, hf_deriv] using hres

/-- Affine reflection witness (`r = 0`, `p = 1`, `q = 2`, so `σ(z) = -z - 2`):
involutivity and `etaKernel` anti-invariance at `c = 1`, `z = 0`. -/
private theorem affineReflection_etaKernel_involutive :
    mobiusInvolution 1 2 0 (mobiusInvolution 1 2 0 3) = 3 ∧
      deriv (mobiusInvolution 1 2 0) 0 *
          etaKernel 1 (mobiusInvolution 1 2 0 1) (mobiusInvolution 1 2 0 0) =
        -etaKernel 1 (mobiusInvolution 1 2 0 1) 0 :=
  ⟨mobiusInvolution_involutive (by norm_num) (by norm_num),
    etaKernel_comp_mobiusInvolution (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simp; norm_num)⟩

end Witnesses

end PaperLib.Complex.SpectralCurve

end
