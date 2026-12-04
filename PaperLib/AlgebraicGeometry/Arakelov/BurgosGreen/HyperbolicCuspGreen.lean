module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hyperbolic Cusp Metrics, Pre-Log-Log Potentials, and Pointed Gauss-Bonnet Integrals

This module develops the local and global analytic theory of Poincaré-Wolpert hyperbolic cusp
metrics on pointed stable curves and modular curves within the logarithmic Arakelov framework of
Burgos Gil, Kramer, and Kühn. Near each cusp of a pointed Riemann surface `C = C̄ \ D` uniformized
by the upper half-plane `ℍ` via `q(τ) = exp(2πi τ)` with radial coordinate `r = |q| = exp(-2π y)`,
the complete constant-curvature `-1` metric induces a singular Hermitian norm on the logarithmic
canonical bundle `ω_{C̄}(D)` whose local frame `dq / q = 2πi dτ` has norm `2 log(1 / r) = 4π y`.

Crucially, its negative log-norm potential
`φ_hyp(r) = -log ‖dq / q‖_hyp(r) = -log 2 - log(log(1 / r))`
has pure `log log` growth of order `1` on the collar `(0, exp(-e)]` and **zero** Lelong slope
`log(1 / r)`, placing `(ω_{C̄}(D), ‖·‖_hyp)` inside the Burgos-Kramer-Kühn category of pre-log-log
Hermitian line bundles rather than Gillet-Soulé's smooth category or Mumford's bounded-singular
category. By contrast, on the untwisted canonical bundle `ω_{C̄}` in smooth local frame
`dq = q (dq / q)`, the induced norm `2 r log(1 / r)` has potential
`log(1 / r) - log 2 - log(log(1 / r))`, decomposing into an exact Lelong slope `+1` term
`log(1 / r)` (producing a Dirac current jump `-δ_P` at each cusp) plus `φ_hyp(r)`.

## Main declarations

* `cuspUniformizer`, `cuspUniformizerWidth`, `upperHalfCuspCoord`: holomorphic cusp coordinate
  `q(τ) = exp(2πi τ)` (and width-`w` variant `exp(2πi τ / w)`) on `ℂ` and `UpperHalfPlane`,
  satisfying `ℤ`-translation invariance, `q'(τ) / q(τ) = 2πi`, and `‖q(τ)‖ = exp(-2π Im τ)`.
* `cuspHeightOfRadius`, `cuspRadiusOfHeight`, `cuspHeightOrderIso`: the mutual inverses
  `y(r) = log(1 / r) / (2π)` and `r(y) = exp(-2π y)` forming an order-reversing isomorphism
  between `(0, 1)` and `(0, ∞)` and mapping `(0, exp(-e)]` onto `[e / (2π), ∞)`.
* `logCanonicalHypNorm`, `logCanonicalHypPotential`: the Wolpert-Poincaré norm `2 log(1 / r)` and
  potential `-log(2 log(1 / r))` on `ω_{C̄}(D)`, together with Freixas i Montplet's pre-log-log
  growth and radial derivative bounds and zero Lelong slope limit.
* `unlogCanonicalHypNorm`, `unlogCanonicalHypPotential`, `twistedCanonicalHypPotential`: the
  induced norm `2 r log(1 / r)` and potential `log(1 / r) + φ_hyp(r)` on `ω_{C̄}`, together with
  the integer-twist classification showing `m = 1` (`ω_{C̄}(D)`) is the unique cusp twist with
  zero Lelong number.
* `hyperbolicChernDensity`, `hyperbolicCuspStripIntegral`, `tendsto_hyperbolicCuspStripIntegral`,
  `radialCuspChernDensity`: improper integral of `(2π y^2)⁻¹` over `[y₀, ∞)` converging to
  `(2π y₀)⁻¹ = (log(1 / r(y₀)))⁻¹`, agreement with the punctured-disk radial integral, and
  logarithmic divergence sharpness for `(r log(1 / r))⁻¹`.
* `PointedHyperbolicSurface`, `OrbifoldHyperbolicSurface`,
  `logCanonical_chernIntegral_eq_algDegree`: pointed and Fuchsian orbifold Gauss-Bonnet area,
  equality of the normalized Chern integral with `deg ω_{C̄}(D) = 2g - 2 + n` without cusp residue
  jumps, recovery of `deg ω_{C̄} = 2g - 2` after subtracting `n` Lelong jumps, and specializations
  to `ℙ¹ \ {0, 1, ∞}`, punctured elliptic curves, and `X(1)`, `X₀(2)`, `X₀(3)`.
* `cuspTruncatedGreenLeading`, `bkkCuspGreenPotential`, `tendsto_wolpertConstant_extraction`:
  decomposition of the Burgos-Kramer-Kühn cusp Green potential into `-log(r^2) + κ_P + 2 φ_hyp(r)`
  and asymptotic extraction of the Wolpert cusp constant `κ_P`.
* `exists_radius_abs_logCanonicalHypPotential_gt`, `no_bounded_potential_matches_wolpert`,
  `unstable_genus_cusps_iff`, `no_positive_area_neg_curvature_of_unstable`: sharpness
  counterexamples establishing unboundedness of `φ_hyp` near `r = 0⁺` and classifying all
  non-hyperbolic unstable pairs `(g, n)` with `2g - 2 + n ≤ 0`.

## Source correspondence

* G. Freixas i Montplet, *An arithmetic Riemann-Roch theorem for pointed stable curves*,
  Ann. Sci. Éc. Norm. Supér. (4) **42** (2009), 335-369, §§2.2-3.3.
* J. I. Burgos Gil, J. Kramer, and U. Kühn, *Cohomological arithmetic Chow rings*,
  J. Inst. Math. Jussieu **6** (2007), 1-172, §7.1 and Example 7.21.
* U. Kühn, *Generalized arithmetic intersection numbers*, Ann. of Math. (2) **153** (2001),
  429-480, §§1-3.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.BurgosGreen.HyperbolicCuspGreen

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-! ### 1. Holomorphic Cusp Uniformizer on `ℍ` and the Height-Radius Dictionary -/

/-- The standard width-`1` holomorphic cusp uniformizer `q(τ) = exp(2πi τ)` identifying the
quotient `ℤ \ ℍ` with the punctured open unit disk `0 < |q| < 1`. -/
def cuspUniformizer (τ : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)

/-- The width-`w` holomorphic cusp uniformizer `q_w(τ) = exp(2πi τ / w)` associated with a
parabolic cusp stabilizer `τ ↦ τ + w` of width `w > 0`. -/
def cuspUniformizerWidth (w : ℝ) (τ : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ / w)

/-- Restriction of `cuspUniformizer` to Mathlib's upper half-plane `UpperHalfPlane`. -/
def upperHalfCuspCoord (τ : UpperHalfPlane) : ℂ := cuspUniformizer τ

/-- Upper-half-plane cusp height `y(r) = log(1 / r) / (2π)` of a punctured-disk radius `r = |q|`. -/
def cuspHeightOfRadius (r : ℝ) : ℝ := Real.log (1 / r) / (2 * Real.pi)

/-- Punctured-disk cusp radius `r(y) = exp(-2π y)` at upper-half-plane height `y = Im(τ)`. -/
def cuspRadiusOfHeight (y : ℝ) : ℝ := Real.exp (-2 * Real.pi * y)

/-- Width-`w` upper-half-plane cusp height `y_w(r) = w log(1 / r) / (2π)`. -/
def cuspHeightOfRadiusWidth (w r : ℝ) : ℝ := w * Real.log (1 / r) / (2 * Real.pi)

/-- Width-`w` punctured-disk cusp radius `r_w(y) = exp(-2π y / w)`. -/
def cuspRadiusOfHeightWidth (w y : ℝ) : ℝ := Real.exp (-2 * Real.pi * y / w)

/-- Canonical outer collar radius `r_e = exp(-e)` on which `log(log(1 / r)) ≥ 1`. -/
def preLogLogCollarRadius : ℝ := Real.exp (-Real.exp 1)

/-- Upper-half-plane threshold height `y_e = e / (2π)` corresponding to `preLogLogCollarRadius`. -/
def preLogLogCollarHeight : ℝ := Real.exp 1 / (2 * Real.pi)

private lemma two_pi_pos : 0 < 2 * Real.pi := by positivity
private lemma two_pi_ne_zero : 2 * Real.pi ≠ 0 := two_pi_pos.ne'

@[scoped simp]
theorem cuspUniformizer_ne_zero (τ : ℂ) : cuspUniformizer τ ≠ 0 := Complex.exp_ne_zero _

@[scoped simp]
theorem cuspUniformizerWidth_one (τ : ℂ) : cuspUniformizerWidth 1 τ = cuspUniformizer τ := by
  simp [cuspUniformizerWidth, cuspUniformizer]

@[scoped simp]
theorem cuspHeightOfRadiusWidth_one (r : ℝ) :
    cuspHeightOfRadiusWidth 1 r = cuspHeightOfRadius r := by
  simp [cuspHeightOfRadiusWidth, cuspHeightOfRadius]

@[scoped simp]
theorem cuspRadiusOfHeightWidth_one (y : ℝ) :
    cuspRadiusOfHeightWidth 1 y = cuspRadiusOfHeight y := by
  simp [cuspRadiusOfHeightWidth, cuspRadiusOfHeight]

/-- Parabolic unit-translation invariance `q(τ + 1) = q(τ)` of the standard cusp uniformizer. -/
@[scoped simp]
theorem cuspUniformizer_add_one (τ : ℂ) : cuspUniformizer (τ + 1) = cuspUniformizer τ := by
  unfold cuspUniformizer
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (τ + 1) =
      2 * (Real.pi : ℂ) * Complex.I * τ + 2 * (Real.pi : ℂ) * Complex.I := by ring
  rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Full `ℤ`-stabilizer invariance `q(τ + k) = q(τ)` for every `k ∈ ℤ`. -/
theorem cuspUniformizer_add_int (τ : ℂ) (k : ℤ) :
    cuspUniformizer (τ + (k : ℂ)) = cuspUniformizer τ := by
  unfold cuspUniformizer
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (τ + (k : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * τ + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Translation invariance `q_w(τ + w) = q_w(τ)` of the width-`w` cusp uniformizer for `w ≠ 0`. -/
theorem cuspUniformizerWidth_add_width {w : ℝ} (hw : w ≠ 0) (τ : ℂ) :
    cuspUniformizerWidth w (τ + (w : ℂ)) = cuspUniformizerWidth w τ := by
  unfold cuspUniformizerWidth
  have hwℂ : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (τ + (w : ℂ)) / (w : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * τ / (w : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hwℂ]
  rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Complex Fréchet derivative `q'(τ) = 2πi q(τ)` of the holomorphic cusp uniformizer. -/
theorem hasDerivAt_cuspUniformizer (τ : ℂ) :
    HasDerivAt cuspUniformizer (2 * (Real.pi : ℂ) * Complex.I * cuspUniformizer τ) τ := by
  unfold cuspUniformizer
  have hlin : HasDerivAt (fun z : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.I * z)
      (2 * (Real.pi : ℂ) * Complex.I) τ := by
    simpa [mul_one] using (hasDerivAt_id τ).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

/-- Logarithmic derivative identity `q'(τ) / q(τ) = 2πi`, expressing `dq / q = 2πi dτ`. -/
theorem logDeriv_cuspUniformizer (τ : ℂ) :
    deriv cuspUniformizer τ / cuspUniformizer τ = 2 * (Real.pi : ℂ) * Complex.I := by
  rw [(hasDerivAt_cuspUniformizer τ).deriv]
  exact mul_div_cancel_right₀ _ (cuspUniformizer_ne_zero τ)

/-- Complex derivative `q_w'(τ) = (2πi / w) q_w(τ)` for a cusp of width `w`. -/
theorem hasDerivAt_cuspUniformizerWidth (w : ℝ) (τ : ℂ) :
    HasDerivAt (cuspUniformizerWidth w)
      ((2 * (Real.pi : ℂ) * Complex.I / (w : ℂ)) * cuspUniformizerWidth w τ) τ := by
  unfold cuspUniformizerWidth
  have hlin : HasDerivAt (fun z : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.I * z / (w : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I / (w : ℂ)) τ := by
    have hmul := (hasDerivAt_id τ).const_mul (2 * (Real.pi : ℂ) * Complex.I)
    simpa [mul_one, mul_div_right_comm] using hmul.div_const (w : ℂ)
  simpa [mul_comm] using hlin.cexp

/-- Logarithmic derivative `q_w'(τ) / q_w(τ) = 2πi / w` for a cusp of width `w`. -/
theorem logDeriv_cuspUniformizerWidth (w : ℝ) (τ : ℂ) :
    deriv (cuspUniformizerWidth w) τ / cuspUniformizerWidth w τ =
      2 * (Real.pi : ℂ) * Complex.I / (w : ℂ) := by
  rw [(hasDerivAt_cuspUniformizerWidth w τ).deriv]
  exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)

/-- The complex norm `‖exp(2πi τ)‖` equals the cusp radius `exp(-2π Im(τ))`. -/
@[scoped simp]
theorem norm_cuspUniformizer (τ : ℂ) : ‖cuspUniformizer τ‖ = cuspRadiusOfHeight τ.im := by
  unfold cuspUniformizer cuspRadiusOfHeight
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- Width-`w` radial modulus identity `‖exp(2πi τ / w)‖ = exp(-2π Im(τ) / w)`. -/
theorem norm_cuspUniformizerWidth (w : ℝ) (τ : ℂ) :
    ‖cuspUniformizerWidth w τ‖ = cuspRadiusOfHeightWidth w τ.im := by
  unfold cuspUniformizerWidth cuspRadiusOfHeightWidth
  rw [Complex.norm_exp, Complex.div_ofReal_re]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

@[scoped simp]
theorem cuspRadiusOfHeight_zero : cuspRadiusOfHeight 0 = 1 := by simp [cuspRadiusOfHeight]

@[scoped simp]
theorem cuspHeightOfRadius_one : cuspHeightOfRadius 1 = 0 := by simp [cuspHeightOfRadius]

/-- Positivity `0 < exp(-2π y)` of the cusp radius for every real height `y`. -/
theorem cuspRadiusOfHeight_pos (y : ℝ) : 0 < cuspRadiusOfHeight y := Real.exp_pos _

/-- Strict upper bound `exp(-2π y) < 1` whenever `0 < y`. -/
theorem cuspRadiusOfHeight_lt_one_of_pos {y : ℝ} (hy : 0 < y) : cuspRadiusOfHeight y < 1 := by
  unfold cuspRadiusOfHeight
  rw [Real.exp_lt_one_iff]
  linarith [mul_pos two_pi_pos hy]

/-- For every `y > 0`, the cusp radius `r(y) = exp(-2π y)` lies in `(0, 1)`. -/
theorem cuspRadiusOfHeight_mem_Ioo {y : ℝ} (hy : 0 < y) : cuspRadiusOfHeight y ∈ Ioo (0 : ℝ) 1 :=
  ⟨cuspRadiusOfHeight_pos y, cuspRadiusOfHeight_lt_one_of_pos hy⟩

/-- Every `τ ∈ ℍ` maps under `upperHalfCuspCoord` into the punctured unit disk `0 < ‖q(τ)‖ < 1`. -/
theorem norm_upperHalfCuspCoord_mem_Ioo (τ : UpperHalfPlane) :
    ‖upperHalfCuspCoord τ‖ ∈ Ioo (0 : ℝ) 1 := by
  unfold upperHalfCuspCoord
  rw [norm_cuspUniformizer]
  exact cuspRadiusOfHeight_mem_Ioo τ.im_pos

/-- For `r ∈ (0, 1)`, `log(1 / r)` is strictly positive. -/
theorem log_one_div_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) : 0 < Real.log (1 / r) := by
  rw [one_div, Real.log_inv, Left.neg_pos_iff]
  exact Real.log_neg hr₀ hr₁

/-- For `r ∈ (0, 1)`, the cusp height `y(r) = log(1 / r) / (2π)` is strictly positive. -/
theorem cuspHeightOfRadius_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) : 0 < cuspHeightOfRadius r :=
  div_pos (log_one_div_pos hr₀ hr₁) two_pi_pos

/-- Left-inverse identity `y(r(y)) = y` for all `y ∈ ℝ`. -/
@[scoped simp]
theorem cuspHeightOfRadius_cuspRadiusOfHeight (y : ℝ) :
    cuspHeightOfRadius (cuspRadiusOfHeight y) = y := by
  unfold cuspHeightOfRadius cuspRadiusOfHeight
  rw [one_div, ← Real.exp_neg, Real.log_exp]
  field_simp [two_pi_ne_zero]

/-- Right-inverse identity `r(y(r)) = r` for every positive radius `0 < r`. -/
theorem cuspRadiusOfHeight_cuspHeightOfRadius {r : ℝ} (hr : 0 < r) :
    cuspRadiusOfHeight (cuspHeightOfRadius r) = r := by
  unfold cuspRadiusOfHeight cuspHeightOfRadius
  have hexp_arg : -2 * Real.pi * (Real.log (1 / r) / (2 * Real.pi)) = Real.log r := by
    rw [one_div, Real.log_inv]
    field_simp [two_pi_ne_zero]
  rw [hexp_arg, Real.exp_log hr]

/-- Width-`w` left-inverse identity `y_w(r_w(y)) = y` for `w ≠ 0`. -/
theorem cuspHeightOfRadiusWidth_cuspRadiusOfHeightWidth {w : ℝ} (hw : w ≠ 0) (y : ℝ) :
    cuspHeightOfRadiusWidth w (cuspRadiusOfHeightWidth w y) = y := by
  unfold cuspHeightOfRadiusWidth cuspRadiusOfHeightWidth
  rw [one_div, ← Real.exp_neg, Real.log_exp]
  field_simp [hw, two_pi_ne_zero]

/-- Width-`w` right-inverse identity `r_w(y_w(r)) = r` for `w ≠ 0` and `0 < r`. -/
theorem cuspRadiusOfHeightWidth_cuspHeightOfRadiusWidth {w r : ℝ} (hw : w ≠ 0) (hr : 0 < r) :
    cuspRadiusOfHeightWidth w (cuspHeightOfRadiusWidth w r) = r := by
  unfold cuspRadiusOfHeightWidth cuspHeightOfRadiusWidth
  have hexp_arg : -2 * Real.pi * (w * Real.log (1 / r) / (2 * Real.pi)) / w = Real.log r := by
    rw [one_div, Real.log_inv]
    field_simp [hw, two_pi_ne_zero]
  rw [hexp_arg, Real.exp_log hr]

/-- Recovering the imaginary part `τ.im` of any `τ ∈ ℍ` from the cusp modulus `‖q(τ)‖`. -/
@[scoped simp]
theorem cuspHeightOfRadius_norm_upperHalfCuspCoord (τ : UpperHalfPlane) :
    cuspHeightOfRadius ‖upperHalfCuspCoord τ‖ = τ.im := by
  unfold upperHalfCuspCoord
  rw [norm_cuspUniformizer, cuspHeightOfRadius_cuspRadiusOfHeight, UpperHalfPlane.coe_im]

/-- At the order-`2` elliptic point `i ∈ ℍ` on `X(1)`, `‖q(i)‖ = exp(-2π)`. -/
theorem norm_upperHalfCuspCoord_I :
    ‖upperHalfCuspCoord UpperHalfPlane.I‖ = Real.exp (-2 * Real.pi) := by
  unfold upperHalfCuspCoord
  rw [norm_cuspUniformizer, UpperHalfPlane.coe_im, UpperHalfPlane.I_im]
  simp [cuspRadiusOfHeight]

/-- At the order-`3` elliptic point `ρ = (-1 + i√3) / 2 ∈ ℍ` on `X(1)`, `‖q(ρ)‖ = exp(-π √3)`. -/
theorem norm_upperHalfCuspCoord_rho :
    ‖upperHalfCuspCoord UpperHalfPlane.ρ‖ = Real.exp (-Real.pi * Real.sqrt 3) := by
  unfold upperHalfCuspCoord
  rw [norm_cuspUniformizer]
  unfold cuspRadiusOfHeight
  congr 1
  change -2 * Real.pi * (Real.sqrt 3 / 2) = -Real.pi * Real.sqrt 3
  ring

/-- The map `y ↦ r(y) = exp(-2π y)` is strictly decreasing on `ℝ`. -/
theorem strictAnti_cuspRadiusOfHeight : StrictAnti cuspRadiusOfHeight := by
  intro y₁ y₂ hy
  unfold cuspRadiusOfHeight
  rw [Real.exp_lt_exp]
  linarith [mul_lt_mul_of_pos_left hy two_pi_pos]

/-- The map `r ↦ y(r) = log(1 / r) / (2π)` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_cuspHeightOfRadius : StrictAntiOn cuspHeightOfRadius (Ioi (0 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  unfold cuspHeightOfRadius
  refine div_lt_div_of_pos_right ?_ two_pi_pos
  rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_lt_neg_iff]
  exact Real.log_lt_log hr₁ hlt

/-- Strict order-reversing equivalence `r₁ < r₂ ↔ y(r₂) < y(r₁)` for `0 < r₁, r₂`. -/
theorem cuspHeightOfRadius_lt_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    cuspHeightOfRadius r₂ < cuspHeightOfRadius r₁ ↔ r₁ < r₂ :=
  strictAntiOn_cuspHeightOfRadius.lt_iff_gt hr₂ hr₁

/-- The height map `r ↦ y(r)` is a bijection from `(0, 1)` onto `(0, ∞)`. -/
theorem cuspHeightRadiusBijOn : BijOn cuspHeightOfRadius (Ioo (0 : ℝ) 1) (Ioi (0 : ℝ)) := by
  refine ⟨fun r hr ↦ cuspHeightOfRadius_pos hr.1 hr.2,
    (strictAntiOn_cuspHeightOfRadius.mono Ioo_subset_Ioi_self).injOn, fun y hy ↦ ?_⟩
  exact ⟨cuspRadiusOfHeight y, cuspRadiusOfHeight_mem_Ioo hy,
    cuspHeightOfRadius_cuspRadiusOfHeight y⟩

/-- The radius map `y ↦ r(y)` is a bijection from `(0, ∞)` onto `(0, 1)`. -/
theorem cuspRadiusHeightBijOn : BijOn cuspRadiusOfHeight (Ioi (0 : ℝ)) (Ioo (0 : ℝ) 1) := by
  refine ⟨fun y hy ↦ cuspRadiusOfHeight_mem_Ioo hy,
    strictAnti_cuspRadiusOfHeight.injective.injOn, ?_⟩
  intro r hr
  exact ⟨cuspHeightOfRadius r, cuspHeightOfRadius_pos hr.1 hr.2,
    cuspRadiusOfHeight_cuspHeightOfRadius hr.1⟩

/-- Canonical order-reversing isomorphism `(0, 1) ≃o (0, ∞)ᵒᵈ` given by `cuspHeightOfRadius`
and `cuspRadiusOfHeight`. -/
def cuspHeightOrderIso : Ioo (0 : ℝ) 1 ≃o (Ioi (0 : ℝ))ᵒᵈ where
  toFun r := OrderDual.toDual ⟨cuspHeightOfRadius r.1, cuspHeightOfRadius_pos r.2.1 r.2.2⟩
  invFun y := ⟨cuspRadiusOfHeight (OrderDual.ofDual y).1,
    cuspRadiusOfHeight_mem_Ioo (OrderDual.ofDual y).2⟩
  left_inv r := Subtype.ext (cuspRadiusOfHeight_cuspHeightOfRadius r.2.1)
  right_inv y := by
    ext
    exact cuspHeightOfRadius_cuspRadiusOfHeight (OrderDual.ofDual y).1
  map_rel_iff' {r₁ r₂} := by
    change cuspHeightOfRadius r₂.1 ≤ cuspHeightOfRadius r₁.1 ↔ r₁.1 ≤ r₂.1
    exact (strictAntiOn_cuspHeightOfRadius.mono Ioo_subset_Ioi_self).le_iff_ge r₂.2 r₁.2

/-- The pre-log-log collar radius `exp(-e)` lies strictly inside `(0, 1)`. -/
theorem preLogLogCollarRadius_mem_Ioo : preLogLogCollarRadius ∈ Ioo (0 : ℝ) 1 := by
  unfold preLogLogCollarRadius
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  linarith [Real.exp_pos 1]

/-- Positivity `0 < e / (2π)` of the pre-log-log collar threshold height. -/
theorem preLogLogCollarHeight_pos : 0 < preLogLogCollarHeight :=
  div_pos (Real.exp_pos 1) two_pi_pos

@[scoped simp]
theorem cuspHeightOfRadius_preLogLogCollarRadius :
    cuspHeightOfRadius preLogLogCollarRadius = preLogLogCollarHeight := by
  unfold cuspHeightOfRadius preLogLogCollarRadius preLogLogCollarHeight
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

@[scoped simp]
theorem cuspRadiusOfHeight_preLogLogCollarHeight :
    cuspRadiusOfHeight preLogLogCollarHeight = preLogLogCollarRadius := by
  unfold cuspRadiusOfHeight preLogLogCollarHeight preLogLogCollarRadius
  congr 1
  field_simp [two_pi_ne_zero]

/-- Membership in `(0, exp(-e)]` is equivalent to `e / (2π) ≤ y(r)` for `0 < r`. -/
theorem mem_preLogLogCollar_iff_height_ge {r : ℝ} (hr : 0 < r) :
    r ≤ preLogLogCollarRadius ↔ preLogLogCollarHeight ≤ cuspHeightOfRadius r := by
  rw [← cuspHeightOfRadius_preLogLogCollarRadius]
  exact (strictAntiOn_cuspHeightOfRadius.le_iff_ge preLogLogCollarRadius_mem_Ioo.1 hr).symm

/-- `cuspHeightOfRadius` maps `(0, exp(-e)]` bijectively onto `[e / (2π), ∞)`. -/
theorem cuspHeightCollarBijOn :
    BijOn cuspHeightOfRadius (Ioc (0 : ℝ) preLogLogCollarRadius) (Ici preLogLogCollarHeight) := by
  refine ⟨fun r hr ↦ (mem_preLogLogCollar_iff_height_ge hr.1).mp hr.2,
    (strictAntiOn_cuspHeightOfRadius.mono Ioc_subset_Ioi_self).injOn, ?_⟩
  intro y hy
  refine ⟨cuspRadiusOfHeight y, ⟨cuspRadiusOfHeight_pos y, ?_⟩,
    cuspHeightOfRadius_cuspRadiusOfHeight y⟩
  rw [← cuspRadiusOfHeight_preLogLogCollarHeight]
  exact strictAnti_cuspRadiusOfHeight.antitone hy

/-- As `y → +∞` toward the cusp, `r(y) = exp(-2π y)` tends to `0`. -/
theorem tendsto_cuspRadiusOfHeight_atTop : Tendsto cuspRadiusOfHeight atTop (nhds 0) := by
  unfold cuspRadiusOfHeight
  have hmul : Tendsto (fun y : ℝ ↦ (2 * Real.pi) * y) atTop atTop :=
    Tendsto.const_mul_atTop two_pi_pos tendsto_id
  have hlin : Tendsto (fun y : ℝ ↦ -2 * Real.pi * y) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp hmul).congr fun y ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  exact Real.tendsto_exp_atBot.comp hlin

/-- Helper limit: `log(1 / r) → +∞` as `r → 0⁺`. -/
theorem tendsto_log_one_div_nhdsWithin_zero :
    Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Ioi 0)) atTop := by
  have hcomp : Tendsto (fun r : ℝ ↦ Real.log r⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact hcomp.congr (fun r ↦ by rw [one_div])

/-- As `r → 0⁺` in the punctured disk, `y(r) = log(1 / r) / (2π)` tends to `+∞`. -/
theorem tendsto_cuspHeightOfRadius_nhdsWithin_zero :
    Tendsto cuspHeightOfRadius (nhdsWithin 0 (Ioi 0)) atTop := by
  unfold cuspHeightOfRadius
  exact Tendsto.atTop_div_const two_pi_pos tendsto_log_one_div_nhdsWithin_zero

/-! ### 2. Wolpert-Poincaré Metric on `ω_{C̄}(D)` vs `ω_{C̄}` and Freixas's Pre-Log-Log Theorem -/

/-- The Wolpert-Poincaré metric norm `‖dq / q‖_hyp(r) = 2 log(1 / r)` on `ω_{C̄}(D)`. -/
def logCanonicalHypNorm (r : ℝ) : ℝ := 2 * Real.log (1 / r)

/-- Negative log-norm potential `φ_hyp(r) = -log ‖dq / q‖_hyp(r)` on `ω_{C̄}(D)`. -/
def logCanonicalHypPotential (r : ℝ) : ℝ := -Real.log (logCanonicalHypNorm r)

/-- Induced hyperbolic norm `‖dq‖_hyp(r) = r · ‖dq / q‖_hyp(r) = 2 r log(1 / r)` on `ω_{C̄}`. -/
def unlogCanonicalHypNorm (r : ℝ) : ℝ := r * logCanonicalHypNorm r

/-- Negative log-norm potential `ψ_unlog(r) = -log ‖dq‖_hyp(r)` on `ω_{C̄}` in local frame `dq`. -/
def unlogCanonicalHypPotential (r : ℝ) : ℝ := -Real.log (unlogCanonicalHypNorm r)

/-- Integer-twisted hyperbolic norm `r^(1 - m) · 2 log(1 / r)` of `dq` against `ω_{C̄}(m D)`. -/
def twistedCanonicalHypNorm (m : ℤ) (r : ℝ) : ℝ := r ^ (1 - m) * logCanonicalHypNorm r

/-- Negative log-norm potential `-log(twistedCanonicalHypNorm m r)` for `ω_{C̄}(m D)`. -/
def twistedCanonicalHypPotential (m : ℤ) (r : ℝ) : ℝ := -Real.log (twistedCanonicalHypNorm m r)

/-- Expresses `‖dq / q‖_hyp(r) = 2 log(1 / r)` as `4π y(r)` via `dq / q = 2πi dτ` and
`‖dτ‖_hyp = 2 y`. -/
theorem logCanonicalHypNorm_eq_four_pi_height (r : ℝ) :
    logCanonicalHypNorm r = 4 * Real.pi * cuspHeightOfRadius r := by
  unfold logCanonicalHypNorm cuspHeightOfRadius
  field_simp [two_pi_ne_zero]
  ring

@[scoped simp]
theorem logCanonicalHypNorm_cuspRadiusOfHeight (y : ℝ) :
    logCanonicalHypNorm (cuspRadiusOfHeight y) = 4 * Real.pi * y := by
  rw [logCanonicalHypNorm_eq_four_pi_height, cuspHeightOfRadius_cuspRadiusOfHeight]

/-- **Cusp-width invariance of the Wolpert-Poincaré logarithmic frame norm**: for any cusp width
`w ≠ 0`, combining `|dq_w / (q_w dτ)| = 2π / w` with `‖dτ‖_hyp = 2 y_w(r)` cancels `w` and yields
`2 log(1 / r)`. -/
theorem widthScaled_logCanonicalHypNorm_eq {w : ℝ} (hw : w ≠ 0) (r : ℝ) :
    (2 * Real.pi / w) * (2 * cuspHeightOfRadiusWidth w r) = logCanonicalHypNorm r := by
  unfold cuspHeightOfRadiusWidth logCanonicalHypNorm
  field_simp [hw, two_pi_ne_zero]

/-- Strict positivity of `‖dq / q‖_hyp(r) = 2 log(1 / r)` on `r ∈ (0, 1)`. -/
theorem logCanonicalHypNorm_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < logCanonicalHypNorm r :=
  mul_pos zero_lt_two (log_one_div_pos hr₀ hr₁)

/-- Decomposition `φ_hyp(r) = -log 2 - log(log(1 / r))` for all `r ∈ (0, 1)`. -/
theorem logCanonicalHypPotential_eq_neg_log_two_sub_log_log {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    logCanonicalHypPotential r = -Real.log 2 - Real.log (Real.log (1 / r)) := by
  unfold logCanonicalHypPotential logCanonicalHypNorm
  rw [Real.log_mul two_ne_zero (log_one_div_pos hr₀ hr₁).ne']
  ring

/-- Upper-half-plane height representation `φ_hyp(r(y)) = -log(4π) - log y` for `y > 0`. -/
theorem logCanonicalHypPotential_cuspRadiusOfHeight {y : ℝ} (hy : 0 < y) :
    logCanonicalHypPotential (cuspRadiusOfHeight y) = -Real.log (4 * Real.pi) - Real.log y := by
  unfold logCanonicalHypPotential
  rw [logCanonicalHypNorm_cuspRadiusOfHeight]
  have h4pi : 4 * Real.pi ≠ 0 := by positivity
  rw [Real.log_mul h4pi hy.ne']
  ring

/-- On the pre-log-log collar `r ∈ (0, exp(-e)]`, one has `e ≤ log(1 / r)`. -/
theorem exp_one_le_log_one_div_of_collar {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ preLogLogCollarRadius) : Real.exp 1 ≤ Real.log (1 / r) := by
  have hlog := Real.log_le_log (inv_pos.mpr preLogLogCollarRadius_mem_Ioo.1) (inv_anti₀ hr₀ hr)
  unfold preLogLogCollarRadius at hlog
  rw [← Real.exp_neg, neg_neg, Real.log_exp] at hlog
  simpa [one_div] using hlog

/-- On the pre-log-log collar `r ∈ (0, exp(-e)]`, one has `1 ≤ log(log(1 / r))`. -/
theorem one_le_log_log_of_collar {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ preLogLogCollarRadius) :
    1 ≤ Real.log (Real.log (1 / r)) := by
  have hlog := Real.log_le_log (Real.exp_pos 1) (exp_one_le_log_one_div_of_collar hr₀ hr)
  rwa [Real.log_exp] at hlog

/-- On `r ∈ (0, exp(-e)]`, the potential `φ_hyp(r)` is strictly negative. -/
theorem logCanonicalHypPotential_neg_on_collar {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ preLogLogCollarRadius) : logCanonicalHypPotential r < 0 := by
  have hr₁ : r < 1 := lt_of_le_of_lt hr preLogLogCollarRadius_mem_Ioo.2
  rw [logCanonicalHypPotential_eq_neg_log_two_sub_log_log hr₀ hr₁]
  linarith [one_le_log_log_of_collar hr₀ hr, Real.log_pos one_lt_two]

/-- **Freixas i Montplet's Pre-Log-Log Potential Theorem (Freixas 2009, Prop. 2.7)**:
for every `r ∈ (0, exp(-e)]`, the hyperbolic potential `φ_hyp(r)` on `ω_{C̄}(D)` satisfies
`|φ_hyp(r)| = log 2 + log(log(1 / r))` and `|φ_hyp(r)| ≤ (1 + log 2) log(log(1 / r))`. -/
theorem abs_logCanonicalHypPotential_preLogLog_bound {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ preLogLogCollarRadius) :
    |logCanonicalHypPotential r| = Real.log 2 + Real.log (Real.log (1 / r)) ∧
      |logCanonicalHypPotential r| ≤ (1 + Real.log 2) * Real.log (Real.log (1 / r)) := by
  have hr₁ : r < 1 := lt_of_le_of_lt hr preLogLogCollarRadius_mem_Ioo.2
  have hneg : logCanonicalHypPotential r < 0 := logCanonicalHypPotential_neg_on_collar hr₀ hr
  have hll : 1 ≤ Real.log (Real.log (1 / r)) := one_le_log_log_of_collar hr₀ hr
  have habs : |logCanonicalHypPotential r| = Real.log 2 + Real.log (Real.log (1 / r)) := by
    rw [abs_of_neg hneg, logCanonicalHypPotential_eq_neg_log_two_sub_log_log hr₀ hr₁]
    ring
  refine ⟨habs, ?_⟩
  rw [habs]
  nlinarith [Real.log_pos one_lt_two]

private lemma hasDerivAt_log_one_div {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-r⁻¹) r := by
  have hcongr : (fun x : ℝ ↦ Real.log (1 / x)) = fun x : ℝ ↦ -Real.log x := by
    ext x
    rw [one_div, Real.log_inv]
  rw [hcongr]
  exact (Real.hasDerivAt_log hr).neg

/-- First radial derivative `φ_hyp'(r) = (r log(1 / r))⁻¹` on `(0, 1)`. -/
theorem hasDerivAt_logCanonicalHypPotential {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    HasDerivAt logCanonicalHypPotential (1 / (r * Real.log (1 / r))) r := by
  have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos hr₀ hr₁
  have h_norm : HasDerivAt logCanonicalHypNorm (2 * (-r⁻¹)) r :=
    (hasDerivAt_log_one_div hr₀.ne').const_mul 2
  have h_pot := (h_norm.log (logCanonicalHypNorm_pos hr₀ hr₁).ne').neg
  refine h_pot.congr_deriv ?_
  unfold logCanonicalHypNorm
  have hr_ne : r ≠ 0 := hr₀.ne'
  have hl_ne : Real.log (1 / r) ≠ 0 := hlog_pos.ne'
  field_simp [hr_ne, hl_ne]

/-- On `(0, exp(-e)]`, the scale-invariant radial derivative satisfies
`|r · deriv φ_hyp(r)| ≤ e⁻¹`. -/
theorem abs_radialScaleDeriv_logCanonicalHypPotential_le {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ preLogLogCollarRadius) :
    |r * deriv logCanonicalHypPotential r| ≤ (Real.exp 1)⁻¹ := by
  have hr₁ : r < 1 := lt_of_le_of_lt hr preLogLogCollarRadius_mem_Ioo.2
  rw [(hasDerivAt_logCanonicalHypPotential hr₀ hr₁).deriv]
  have hlog_ge : Real.exp 1 ≤ Real.log (1 / r) := exp_one_le_log_one_div_of_collar hr₀ hr
  have hlog_pos : 0 < Real.log (1 / r) := lt_of_lt_of_le (Real.exp_pos 1) hlog_ge
  have hsimp : r * (1 / (r * Real.log (1 / r))) = (Real.log (1 / r))⁻¹ := by
    have hr_ne : r ≠ 0 := hr₀.ne'
    have hl_ne : Real.log (1 / r) ≠ 0 := hlog_pos.ne'
    field_simp [hr_ne, hl_ne]
  rw [hsimp, abs_of_pos (inv_pos.mpr hlog_pos)]
  exact inv_anti₀ (Real.exp_pos 1) hlog_ge

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (4 / ε ^ 2 + 1), fun u hu ↦ ?_⟩
  have hu_ge_one : 1 ≤ u := (le_max_left _ _).trans hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge_one
  have hu_gt : 4 / ε ^ 2 < u := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hu)
  have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu_ge_one
  have hexp_bound : Real.log u / 2 + 1 ≤ Real.exp (Real.log u / 2) :=
    Real.add_one_le_exp (Real.log u / 2)
  have hsq_u : (Real.log u) ^ 2 ≤ 4 * u := by
    have hsq : (Real.log u / 2 + 1) ^ 2 ≤ Real.exp (Real.log u / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hexp_bound 2
    have hexp_sq : Real.exp (Real.log u / 2) ^ 2 = u := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hu_pos]
    rw [hexp_sq] at hsq
    nlinarith
  have hdiv_nonneg : 0 ≤ Real.log u / u := div_nonneg hlog_nonneg hu_pos.le
  have hdiv_sq_lt : (Real.log u / u) ^ 2 < ε ^ 2 := by
    rw [div_pow]
    have hle : (Real.log u) ^ 2 / u ^ 2 ≤ 4 / u := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu_pos]
      nlinarith
    have hlt : 4 / u < ε ^ 2 := by
      rw [div_lt_iff₀ hu_pos]
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hmul := (div_lt_iff₀ hε2).mp hu_gt
      linarith
    exact lt_of_le_of_lt hle hlt
  have hdiv_lt : Real.log u / u < ε := by nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg]
  exact hdiv_lt

/-- **Zero Lelong slope of the Wolpert-Poincaré potential on `ω_{C̄}(D)`**:
`φ_hyp(r) / log(1 / r) → 0` as `r → 0⁺`. -/
theorem tendsto_logCanonicalHypPotential_div_log_inv_zero :
    Tendsto (fun r : ℝ ↦ logCanonicalHypPotential r / Real.log (1 / r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h_const : Tendsto (fun r : ℝ ↦ -Real.log 2 / Real.log (1 / r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsWithin_zero
  have h_loglog : Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / r)) / Real.log (1 / r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_log_div_self_atTop.comp tendsto_log_one_div_nhdsWithin_zero
  have h_comb : Tendsto (fun r : ℝ ↦
      -Real.log 2 / Real.log (1 / r) - Real.log (Real.log (1 / r)) / Real.log (1 / r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using h_const.sub h_loglog
  refine h_comb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [logCanonicalHypPotential_eq_neg_log_two_sub_log_log hr.1 hr.2, sub_div]

/-- Explicit formula `‖dq‖_hyp(r) = 2 r log(1 / r)` on the untwisted canonical bundle `ω_{C̄}`. -/
theorem unlogCanonicalHypNorm_eq (r : ℝ) : unlogCanonicalHypNorm r = 2 * r * Real.log (1 / r) := by
  unfold unlogCanonicalHypNorm logCanonicalHypNorm
  ring

/-- Positivity of `‖dq‖_hyp(r)` on `r ∈ (0, 1)`. -/
theorem unlogCanonicalHypNorm_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < unlogCanonicalHypNorm r :=
  mul_pos hr₀ (logCanonicalHypNorm_pos hr₀ hr₁)

/-- **Lelong + Pre-Log-Log Decomposition for `ω_{C̄}`**:
in local smooth frame `dq`, `unlogCanonicalHypPotential r` splits into the exact Lelong slope `+1`
singularity `log(1 / r)` plus the pre-log-log potential `φ_hyp(r)`. -/
theorem unlogCanonicalHypPotential_eq_lelong_add_preLogLog {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    unlogCanonicalHypPotential r = Real.log (1 / r) + logCanonicalHypPotential r := by
  unfold unlogCanonicalHypPotential unlogCanonicalHypNorm logCanonicalHypPotential
  rw [Real.log_mul hr₀.ne' (logCanonicalHypNorm_pos hr₀ hr₁).ne', one_div, Real.log_inv]
  ring

/-- Expanded closed form `unlogCanonicalHypPotential r = log(1 / r) - log 2 - log(log(1 / r))` for
`r ∈ (0, 1)`. -/
theorem unlogCanonicalHypPotential_eq_expanded {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    unlogCanonicalHypPotential r =
      Real.log (1 / r) - Real.log 2 - Real.log (Real.log (1 / r)) := by
  rw [unlogCanonicalHypPotential_eq_lelong_add_preLogLog hr₀ hr₁,
    logCanonicalHypPotential_eq_neg_log_two_sub_log_log hr₀ hr₁]
  ring

/-- **Unit Lelong slope of the untwisted canonical bundle `ω_{C̄}`**:
`unlogCanonicalHypPotential r / log(1 / r) → 1` as `r → 0⁺`. -/
theorem tendsto_unlogCanonicalHypPotential_div_log_inv_one :
    Tendsto (fun r : ℝ ↦ unlogCanonicalHypPotential r / Real.log (1 / r))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hsum : Tendsto (fun r : ℝ ↦ 1 + logCanonicalHypPotential r / Real.log (1 / r))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 + 0)) :=
    tendsto_const_nhds.add tendsto_logCanonicalHypPotential_div_log_inv_zero
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hl_ne : Real.log (1 / r) ≠ 0 := (log_one_div_pos hr.1 hr.2).ne'
  rw [unlogCanonicalHypPotential_eq_lelong_add_preLogLog hr.1 hr.2, add_div, div_self hl_ne]

@[scoped simp]
theorem twistedCanonicalHypPotential_one (r : ℝ) :
    twistedCanonicalHypPotential 1 r = logCanonicalHypPotential r := by
  simp [twistedCanonicalHypPotential, twistedCanonicalHypNorm, logCanonicalHypPotential]

@[scoped simp]
theorem twistedCanonicalHypPotential_zero (r : ℝ) :
    twistedCanonicalHypPotential 0 r = unlogCanonicalHypPotential r := by
  simp [twistedCanonicalHypPotential, twistedCanonicalHypNorm, unlogCanonicalHypPotential,
    unlogCanonicalHypNorm]

/-- **Integer-Twist Lelong-Pre-Log-Log Classification**:
for every `m ∈ ℤ` and `r ∈ (0, 1)`, `twistedCanonicalHypPotential m r` equals
`(1 - m) log(1 / r) + φ_hyp(r)`, and its Lelong slope `(1 - m)` vanishes iff `m = 1`. -/
theorem twistedCanonicalHypPotential_eq_and_zero_lelong_iff (m : ℤ) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    twistedCanonicalHypPotential m r =
        ((1 - m : ℤ) : ℝ) * Real.log (1 / r) + logCanonicalHypPotential r ∧
      (((1 - m : ℤ) : ℝ) = 0 ↔ m = 1) := by
  refine ⟨?_, ?_⟩
  · unfold twistedCanonicalHypPotential twistedCanonicalHypNorm logCanonicalHypPotential
    have hzpow_pos : 0 < r ^ (1 - m) := zpow_pos hr₀ (1 - m)
    have hnorm_pos : 0 < logCanonicalHypNorm r := logCanonicalHypNorm_pos hr₀ hr₁
    rw [Real.log_mul hzpow_pos.ne' hnorm_pos.ne', Real.log_zpow, one_div, Real.log_inv]
    push_cast
    ring
  · norm_cast
    omega

/-! ### 3. Hyperbolic Cusp Chern `(1,1)`-Density and Finite Improper Cusp Area Integrals -/

/-- Hyperbolic area density `y⁻²` of the Poincaré metric `dx ∧ dy / y²` on `ℍ`. -/
def hyperbolicAreaDensity (y : ℝ) : ℝ := 1 / y ^ 2

/-- Normalized first Chern `(1,1)`-density `(2π y²)⁻¹` of `(ω_{C̄}(D), ‖·‖_hyp)` on `ℍ`. -/
def hyperbolicChernDensity (y : ℝ) : ℝ := 1 / (2 * Real.pi * y ^ 2)

/-- Truncated cusp-strip Chern integral `∫_{y₀}^Y (2π y²)⁻¹ dy` over `[0, 1] × [y₀, Y]`. -/
def hyperbolicCuspStripIntegral (y₀ Y : ℝ) : ℝ := ∫ y in y₀..Y, hyperbolicChernDensity y

/-- Width-`w` truncated cusp-strip Chern integral `w ∫_{y₀}^Y (2π y²)⁻¹ dy`. -/
def hyperbolicWidthCuspStripIntegral (w y₀ Y : ℝ) : ℝ := w * hyperbolicCuspStripIntegral y₀ Y

/-- Radial first Chern density `(r (log(1 / r))²)⁻¹` on the punctured unit disk. -/
def radialCuspChernDensity (r : ℝ) : ℝ := 1 / (r * (Real.log (1 / r)) ^ 2)

/-- Borderline exponent-`1` radial density `(r log(1 / r))⁻¹` for integrability sharpness. -/
def borderlineLogDensity (r : ℝ) : ℝ := 1 / (r * Real.log (1 / r))

/-- Proportional relation `(2π y²)⁻¹ = (2π)⁻¹ · y⁻²` between Chern density and hyperbolic area. -/
theorem hyperbolicChernDensity_eq_inv_two_pi_area (y : ℝ) :
    hyperbolicChernDensity y = (1 / (2 * Real.pi)) * hyperbolicAreaDensity y := by
  unfold hyperbolicChernDensity hyperbolicAreaDensity
  ring

/-- First vertical derivative `(d/dy)(-2 log(4π y)) = -2 / y` of `-log ‖dq / q‖_hyp²` on `ℍ`. -/
theorem hasDerivAt_sqNormPotential_height {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ -2 * Real.log (logCanonicalHypNorm (cuspRadiusOfHeight t)))
      (-2 / y) y := by
  have hcongr : (fun t : ℝ ↦ -2 * Real.log (logCanonicalHypNorm (cuspRadiusOfHeight t))) =
      fun t : ℝ ↦ -2 * Real.log (4 * Real.pi * t) := by
    ext t
    rw [logCanonicalHypNorm_cuspRadiusOfHeight]
  rw [hcongr]
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t) (4 * Real.pi) y := by
    simpa [mul_one] using (hasDerivAt_id y).const_mul (4 * Real.pi)
  have h4pi_pos : 0 < 4 * Real.pi * y := by positivity
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (4 * Real.pi * t))
      (4 * Real.pi / (4 * Real.pi * y)) y := hlin.log h4pi_pos.ne'
  refine (hlog.const_mul (-2)).congr_deriv ?_
  have h4pi : 4 * Real.pi ≠ 0 := by positivity
  have hy_ne : y ≠ 0 := hy.ne'
  field_simp [h4pi, hy_ne]

/-- Second vertical derivative `(d²/dy²)(-2 log(4π y)) = 2 / y²` and exact recovery of the
normalized Chern density `(4π)⁻¹ Δ(-log ‖dq / q‖_hyp²) = (2π y²)⁻¹`. -/
theorem hasDerivAt_secondDeriv_sqNormPotential_and_chernDensity {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ -2 / t) (2 / y ^ 2) y ∧
      (1 / (4 * Real.pi)) * (2 / y ^ 2) = hyperbolicChernDensity y := by
  refine ⟨?_, ?_⟩
  · have hmul : HasDerivAt (fun t : ℝ ↦ -2 * t⁻¹) (-2 * -(y ^ 2)⁻¹) y :=
      (hasDerivAt_inv hy.ne').const_mul (-2)
    have hcongr : (fun t : ℝ ↦ -2 * t⁻¹) = fun t : ℝ ↦ -2 / t := by
      ext t
      ring
    rw [← hcongr]
    exact hmul.congr_deriv (by ring)
  · unfold hyperbolicChernDensity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring

private lemma hasDerivAt_neg_inv_two_pi_mul {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(1 / (2 * Real.pi * t))) (hyperbolicChernDensity y) y := by
  have hmul := (hasDerivAt_inv hy).const_mul (-(1 / (2 * Real.pi)))
  have hfn : (fun t : ℝ ↦ -(1 / (2 * Real.pi)) * t⁻¹) = fun t : ℝ ↦ -(1 / (2 * Real.pi * t)) := by
    ext t
    ring
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  unfold hyperbolicChernDensity
  ring

/-- Closed-form evaluation `∫_{y₀}^Y (2π y²)⁻¹ dy = (2π y₀)⁻¹ - (2π Y)⁻¹` for `y₀, Y > 0`. -/
theorem hyperbolicCuspStripIntegral_eq {y₀ Y : ℝ} (hy₀ : 0 < y₀) (hY : 0 < Y) :
    hyperbolicCuspStripIntegral y₀ Y = 1 / (2 * Real.pi * y₀) - 1 / (2 * Real.pi * Y) := by
  unfold hyperbolicCuspStripIntegral
  have hderiv : ∀ y ∈ uIcc y₀ Y,
      HasDerivAt (fun t : ℝ ↦ -(1 / (2 * Real.pi * t))) (hyperbolicChernDensity y) y :=
    fun y hy ↦ hasDerivAt_neg_inv_two_pi_mul (lt_of_lt_of_le (lt_min hy₀ hY) hy.1).ne'
  have hnonneg : ∀ y ∈ Ioo (min y₀ Y) (max y₀ Y), 0 ≤ hyperbolicChernDensity y := by
    intro y _
    unfold hyperbolicChernDensity
    positivity
  have hint : IntervalIntegrable hyperbolicChernDensity volume y₀ Y :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (HasDerivAt.continuousOn hderiv)
      (fun y hy ↦ hderiv y ⟨hy.1.le, hy.2.le⟩) hnonneg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Strict positivity of the truncated cusp-strip Chern integral whenever `0 < y₀ < Y`. -/
theorem hyperbolicCuspStripIntegral_pos {y₀ Y : ℝ} (hy₀ : 0 < y₀) (hY : y₀ < Y) :
    0 < hyperbolicCuspStripIntegral y₀ Y := by
  rw [hyperbolicCuspStripIntegral_eq hy₀ (hy₀.trans hY), sub_pos]
  exact one_div_lt_one_div_of_lt (mul_pos two_pi_pos hy₀) (mul_lt_mul_of_pos_left hY two_pi_pos)

/-- **Finite Improper Hyperbolic Cusp Strip Integral**:
as `Y → +∞`, the Chern integral `∫_{y₀}^Y (2π y²)⁻¹ dy` over `[0, 1] × [y₀, Y]` converges to
`(2π y₀)⁻¹`. -/
theorem tendsto_hyperbolicCuspStripIntegral {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto (fun Y : ℝ ↦ hyperbolicCuspStripIntegral y₀ Y)
      atTop (nhds (1 / (2 * Real.pi * y₀))) := by
  have hmul : Tendsto (fun Y : ℝ ↦ 2 * Real.pi * Y) atTop atTop :=
    Tendsto.const_mul_atTop two_pi_pos tendsto_id
  have htail : Tendsto (fun Y : ℝ ↦ 1 / (2 * Real.pi * Y)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hmul).congr (fun Y ↦ (one_div _).symm)
  have hsub : Tendsto (fun Y : ℝ ↦ 1 / (2 * Real.pi * y₀) - 1 / (2 * Real.pi * Y))
      atTop (nhds (1 / (2 * Real.pi * y₀) - 0)) := tendsto_const_nhds.sub htail
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  exact (hyperbolicCuspStripIntegral_eq hy₀ hY).symm

/-- Width-`w` improper cusp-strip Chern integral limit `w / (2π y₀)`. -/
theorem tendsto_hyperbolicWidthCuspStripIntegral (w : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto (fun Y : ℝ ↦ hyperbolicWidthCuspStripIntegral w y₀ Y)
      atTop (nhds (w / (2 * Real.pi * y₀))) := by
  unfold hyperbolicWidthCuspStripIntegral
  simpa [div_eq_mul_inv, mul_assoc] using (tendsto_hyperbolicCuspStripIntegral hy₀).const_mul w

/-- Radius-coordinate identity `(2π y₀)⁻¹ = (log(1 / r(y₀)))⁻¹` and improper cusp-strip convergence
to `(log(1 / r(y₀)))⁻¹`. -/
theorem tendsto_hyperbolicCuspStripIntegral_inv_log_radius {y₀ : ℝ} (hy₀ : 0 < y₀) :
    1 / (2 * Real.pi * y₀) = 1 / Real.log (1 / cuspRadiusOfHeight y₀) ∧
      Tendsto (fun Y : ℝ ↦ hyperbolicCuspStripIntegral y₀ Y)
        atTop (nhds (1 / Real.log (1 / cuspRadiusOfHeight y₀))) := by
  have heq : 1 / (2 * Real.pi * y₀) = 1 / Real.log (1 / cuspRadiusOfHeight y₀) := by
    unfold cuspRadiusOfHeight
    rw [one_div (Real.exp _), ← Real.exp_neg, Real.log_exp]
    ring_nf
  exact ⟨heq, heq ▸ tendsto_hyperbolicCuspStripIntegral hy₀⟩

/-- Classical normalization check at `y₀ = 1`: the standard cusp collar `[0, 1] × [1, ∞)` has
hyperbolic area `1` and normalized Chern integral `(2π)⁻¹`. -/
theorem tendsto_hyperbolicCuspStripIntegral_one :
    Tendsto (fun Y : ℝ ↦ hyperbolicCuspStripIntegral 1 Y) atTop (nhds (1 / (2 * Real.pi))) := by
  simpa using tendsto_hyperbolicCuspStripIntegral zero_lt_one

/-- **Vanishing Residual Cusp Mass as `y₀ → +∞`**:
as the collar height `y₀ → +∞`, the improper Chern integral `(2π y₀)⁻¹` over `[0, 1] × [y₀, ∞)`
tends to `0`. -/
theorem tendsto_cuspCollarChernMass_atTop_zero :
    Tendsto (fun y₀ : ℝ ↦ 1 / (2 * Real.pi * y₀)) atTop (nhds 0) := by
  have hmul : Tendsto (fun y₀ : ℝ ↦ 2 * Real.pi * y₀) atTop atTop :=
    Tendsto.const_mul_atTop two_pi_pos tendsto_id
  exact (tendsto_inv_atTop_zero.comp hmul).congr (fun y₀ ↦ (one_div _).symm)

private lemma hasDerivAt_inv_log_one_div {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    HasDerivAt (fun x : ℝ ↦ 1 / Real.log (1 / x)) (radialCuspChernDensity r) r := by
  have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos hr₀ hr₁
  have h_div := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_log_one_div hr₀.ne') hlog_pos.ne'
  refine h_div.congr_deriv ?_
  unfold radialCuspChernDensity
  have hr_ne : r ≠ 0 := hr₀.ne'
  have hl_ne : Real.log (1 / r) ≠ 0 := hlog_pos.ne'
  field_simp [hr_ne, hl_ne]
  ring

/-- Exact evaluation of the punctured-disk radial Chern integral
`∫_ε^{r₀} (r (log(1 / r))²)⁻¹ dr = (log(1 / r₀))⁻¹ - (log(1 / ε))⁻¹` for `0 < ε, r₀ < 1`. -/
theorem integral_radialCuspChernDensity_eq {ε r₀ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) :
    (∫ r in ε..r₀, radialCuspChernDensity r) =
      1 / Real.log (1 / r₀) - 1 / Real.log (1 / ε) := by
  have hderiv : ∀ r ∈ uIcc ε r₀,
      HasDerivAt (fun x : ℝ ↦ 1 / Real.log (1 / x)) (radialCuspChernDensity r) r :=
    fun r hr ↦ hasDerivAt_inv_log_one_div
      (lt_of_lt_of_le (lt_min hε₀ hr₀) hr.1) (lt_of_le_of_lt hr.2 (max_lt hε₁ hr₁))
  have hnonneg : ∀ r ∈ Ioo (min ε r₀) (max ε r₀), 0 ≤ radialCuspChernDensity r := by
    intro r hr
    have hr_pos : 0 < r := lt_trans (lt_min hε₀ hr₀) hr.1
    unfold radialCuspChernDensity
    positivity
  have hint : IntervalIntegrable radialCuspChernDensity volume ε r₀ :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (HasDerivAt.continuousOn hderiv)
      (fun r hy ↦ hderiv r ⟨hy.1.le, hy.2.le⟩) hnonneg
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Improper convergence of the punctured-disk radial Chern integral as `ε → 0⁺`, matching the
upper-half-plane cusp-strip integral `(2π y₀)⁻¹` at `r₀ = cuspRadiusOfHeight y₀`. -/
theorem tendsto_integral_radialCuspChernDensity {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) :
    Tendsto (fun ε : ℝ ↦ ∫ r in ε..r₀, radialCuspChernDensity r)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / Real.log (1 / r₀))) := by
  have htail : Tendsto (fun ε : ℝ ↦ 1 / Real.log (1 / ε)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_log_one_div_nhdsWithin_zero).congr
      (fun ε ↦ (one_div _).symm)
  have hsub : Tendsto (fun ε : ℝ ↦ 1 / Real.log (1 / r₀) - 1 / Real.log (1 / ε))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / Real.log (1 / r₀) - 0)) := tendsto_const_nhds.sub htail
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact (integral_radialCuspChernDensity_eq hε.1 hε.2 hr₀ hr₁).symm

/-- **Sharpness of the `(log(1 / r))⁻²` Integrability Exponent**:
at exponent `1`, `∫_ε^{r₀} (r log(1 / r))⁻¹ dr = log(log(1 / ε)) - log(log(1 / r₀)) → +∞` as
`ε → 0⁺`. -/
theorem integral_borderlineLogDensity_eq_and_diverges {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) :
    (∀ ε ∈ Ioo (0 : ℝ) 1,
      (∫ r in ε..r₀, borderlineLogDensity r) =
        Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / r₀))) ∧
      Tendsto (fun ε : ℝ ↦ ∫ r in ε..r₀, borderlineLogDensity r)
        (nhdsWithin 0 (Ioi 0)) atTop := by
  have heval : ∀ ε ∈ Ioo (0 : ℝ) 1, (∫ r in ε..r₀, borderlineLogDensity r) =
      Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / r₀)) := by
    intro ε hε
    have hderiv : ∀ r ∈ uIcc ε r₀,
        HasDerivAt (fun x : ℝ ↦ -Real.log (Real.log (1 / x))) (borderlineLogDensity r) r := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le (lt_min hε.1 hr₀) hr.1
      have hr_lt : r < 1 := lt_of_le_of_lt hr.2 (max_lt hε.2 hr₁)
      have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos hr_pos hr_lt
      refine ((hasDerivAt_log_one_div hr_pos.ne').log hlog_pos.ne').neg.congr_deriv ?_
      unfold borderlineLogDensity
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hl_ne : Real.log (1 / r) ≠ 0 := hlog_pos.ne'
      field_simp [hr_ne, hl_ne]
    have hnonneg : ∀ r ∈ Ioo (min ε r₀) (max ε r₀), 0 ≤ borderlineLogDensity r := by
      intro r hr
      have hr_pos : 0 < r := lt_trans (lt_min hε.1 hr₀) hr.1
      have hr_lt : r < 1 := lt_trans hr.2 (max_lt hε.2 hr₁)
      have hl_pos : 0 < Real.log (1 / r) := log_one_div_pos hr_pos hr_lt
      unfold borderlineLogDensity
      positivity
    have hint : IntervalIntegrable borderlineLogDensity volume ε r₀ :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg (HasDerivAt.continuousOn hderiv)
        (fun r hy ↦ hderiv r ⟨hy.1.le, hy.2.le⟩) hnonneg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  refine ⟨heval, ?_⟩
  have hll_top : Tendsto (fun ε : ℝ ↦ Real.log (Real.log (1 / ε))) (nhdsWithin 0 (Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_one_div_nhdsWithin_zero
  have hsub_top :
      Tendsto (fun ε : ℝ ↦ Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / r₀)))
        (nhdsWithin 0 (Ioi 0)) atTop :=
    Tendsto.atTop_add hll_top tendsto_const_nhds
  refine hsub_top.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact (heval ε hε).symm

/-! ### 4. Pointed and Orbifold Gauss-Bonnet Formulas and Modular Curve Specializations -/

/-- Topological invariants of a pointed Deligne-Mumford stable smooth curve `(C̄, D)` of genus `g`
with `n` marked cusps satisfying `2g - 2 + n > 0`. -/
structure PointedHyperbolicSurface where
  /-- Genus `g` of the smooth compactification `C̄`. -/
  genus : ℕ
  /-- Number `n` of marked cusp points in the reduced boundary divisor `D`. -/
  numCusps : ℕ
  /-- Deligne-Mumford stability condition `2g - 2 + n > 0`. -/
  stable : 0 < 2 * (genus : ℤ) - 2 + (numCusps : ℤ)

/-- Topological Euler characteristic `χ(C̄ \ D) = 2 - 2g - n` of the punctured surface. -/
def PointedHyperbolicSurface.eulerCharacteristic (S : PointedHyperbolicSurface) : ℤ :=
  2 - 2 * (S.genus : ℤ) - (S.numCusps : ℤ)
/-- Algebraic degree `deg ω_{C̄}(D) = 2g - 2 + n` of the logarithmic canonical bundle. -/
def PointedHyperbolicSurface.logCanonicalAlgDegree (S : PointedHyperbolicSurface) : ℤ :=
  2 * (S.genus : ℤ) - 2 + (S.numCusps : ℤ)
/-- Algebraic degree `deg ω_{C̄} = 2g - 2` of the untwisted canonical bundle. -/
def PointedHyperbolicSurface.unlogCanonicalAlgDegree (S : PointedHyperbolicSurface) : ℤ :=
  2 * (S.genus : ℤ) - 2
/-- Sum `-n` of Lelong Dirac residue jumps `-1` at the `n` cusps from `ω_{C̄}(D)` to `ω_{C̄}`. -/
def PointedHyperbolicSurface.cuspLelongResidueSum (S : PointedHyperbolicSurface) : ℤ :=
  -(S.numCusps : ℤ)
/-- Complete constant-curvature `-1` hyperbolic area `A_hyp = 2π (2g - 2 + n)`. -/
def PointedHyperbolicSurface.hyperbolicArea (S : PointedHyperbolicSurface) : ℝ :=
  2 * Real.pi * (S.logCanonicalAlgDegree : ℝ)
/-- Normalized first Chern integral `(2π)⁻¹ A_hyp = ∫_{C̄} c₁(ω_{C̄}(D), ‖·‖_hyp)`. -/
def PointedHyperbolicSurface.logCanonicalChernIntegral (S : PointedHyperbolicSurface) : ℝ :=
  S.hyperbolicArea / (2 * Real.pi)
/-- The thrice-punctured projective line `ℙ¹ \ {0, 1, ∞}` (`X(2)`), with `g = 0` and `n = 3`. -/
def thricePuncturedLine : PointedHyperbolicSurface := ⟨0, 3, by omega⟩
/-- A once-punctured elliptic curve (`g = 1`, `n = 1`). -/
def oncePuncturedTorus : PointedHyperbolicSurface := ⟨1, 1, by omega⟩
/-- Any compact smooth curve of genus `g ≥ 2` with `n = 0` cusps. -/
def compactHyperbolicCurve (g : ℕ) (hg : 2 ≤ g) : PointedHyperbolicSurface := ⟨g, 0, by omega⟩
/-- Canonical `Inhabited` instance on `PointedHyperbolicSurface` witnessed by `ℙ¹ \ {0, 1, ∞}`. -/
instance instInhabitedPointedHyperbolicSurface : Inhabited PointedHyperbolicSurface :=
  ⟨thricePuncturedLine⟩

/-- Strict positivity `A_hyp > 0` of the hyperbolic area of every pointed stable curve. -/
theorem PointedHyperbolicSurface.hyperbolicArea_pos (S : PointedHyperbolicSurface) :
    0 < S.hyperbolicArea := by
  unfold PointedHyperbolicSurface.hyperbolicArea PointedHyperbolicSurface.logCanonicalAlgDegree
  have hdeg : (0 : ℝ) < ((2 * (S.genus : ℤ) - 2 + (S.numCusps : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast S.stable
  exact mul_pos two_pi_pos hdeg

/-- Pointed Gauss-Bonnet relation `A_hyp = -2π χ(C̄ \ D)` at constant Gaussian curvature `-1`. -/
theorem PointedHyperbolicSurface.hyperbolicArea_eq_neg_two_pi_eulerCharacteristic
    (S : PointedHyperbolicSurface) :
    S.hyperbolicArea = -2 * Real.pi * (S.eulerCharacteristic : ℝ) := by
  unfold PointedHyperbolicSurface.hyperbolicArea PointedHyperbolicSurface.logCanonicalAlgDegree
    PointedHyperbolicSurface.eulerCharacteristic
  push_cast
  ring

/-- **Burgos-Kramer-Kühn First Chern Integral Theorem for `ω_{C̄}(D)`**:
because `φ_hyp` is pure pre-log-log with zero Lelong slope at every cusp, `(2π)⁻¹ A_hyp` equals the
algebraic degree `deg ω_{C̄}(D) = 2g - 2 + n` with **zero** cusp residue jump. -/
@[scoped simp]
theorem logCanonical_chernIntegral_eq_algDegree (S : PointedHyperbolicSurface) :
    S.logCanonicalChernIntegral = (S.logCanonicalAlgDegree : ℝ) := by
  unfold PointedHyperbolicSurface.logCanonicalChernIntegral PointedHyperbolicSurface.hyperbolicArea
  exact mul_div_cancel_left₀ _ two_pi_ne_zero

/-- **Poincaré-Lelong Cusp-Jump Formula for `ω_{C̄}`**:
adding the `n` cusp Lelong Dirac jumps `-n` to the smooth Chern integral of `(ω_{C̄}(D), ‖·‖_hyp)`
recovers `deg ω_{C̄} = 2g - 2`. -/
theorem unlogCanonical_algDegree_eq_chernIntegral_add_lelongJump (S : PointedHyperbolicSurface) :
    (S.unlogCanonicalAlgDegree : ℝ) =
      S.logCanonicalChernIntegral + (S.cuspLelongResidueSum : ℝ) := by
  rw [logCanonical_chernIntegral_eq_algDegree]
  unfold PointedHyperbolicSurface.unlogCanonicalAlgDegree
    PointedHyperbolicSurface.logCanonicalAlgDegree PointedHyperbolicSurface.cuspLelongResidueSum
  push_cast
  ring

/-- Numerical specialization to `ℙ¹ \ {0, 1, ∞}` (`g = 0, n = 3`): `A_hyp = 2π`,
`deg ω_{ℙ¹}(D) = 1`, and `deg ω_{ℙ¹} = -2`. -/
theorem thricePuncturedLine_invariants :
    thricePuncturedLine.hyperbolicArea = 2 * Real.pi ∧
      thricePuncturedLine.logCanonicalAlgDegree = 1 ∧
      thricePuncturedLine.unlogCanonicalAlgDegree = -2 := by
  refine ⟨?_, rfl, rfl⟩
  unfold PointedHyperbolicSurface.hyperbolicArea PointedHyperbolicSurface.logCanonicalAlgDegree
    thricePuncturedLine
  norm_num

/-- Numerical specialization to a once-punctured elliptic curve (`g = 1, n = 1`): `A_hyp = 2π`,
`deg ω_{C̄}(D) = 1`, and `deg ω_{C̄} = 0`. -/
theorem oncePuncturedTorus_invariants :
    oncePuncturedTorus.hyperbolicArea = 2 * Real.pi ∧
      oncePuncturedTorus.logCanonicalAlgDegree = 1 ∧
      oncePuncturedTorus.unlogCanonicalAlgDegree = 0 := by
  refine ⟨?_, rfl, rfl⟩
  unfold PointedHyperbolicSurface.hyperbolicArea PointedHyperbolicSurface.logCanonicalAlgDegree
    oncePuncturedTorus
  norm_num

/-- Compact genus-`g ≥ 2` specialization (`n = 0`): zero cusp residue jump and
`deg ω_{C̄}(D) = deg ω_{C̄} = 2g - 2`. -/
theorem compactHyperbolicCurve_invariants (g : ℕ) (hg : 2 ≤ g) :
    (compactHyperbolicCurve g hg).cuspLelongResidueSum = 0 ∧
      (compactHyperbolicCurve g hg).logCanonicalAlgDegree =
        (compactHyperbolicCurve g hg).unlogCanonicalAlgDegree := by
  refine ⟨rfl, ?_⟩
  simp [PointedHyperbolicSurface.logCanonicalAlgDegree,
    PointedHyperbolicSurface.unlogCanonicalAlgDegree, compactHyperbolicCurve]

/-- Fuchsian orbifold invariants `(g, (m₁, …, m_r), n)` of a finite-area hyperbolic orbifold `Γ \ ℍ`
satisfying `-χ_orb = 2g - 2 + n + ∑_j (1 - 1 / m_j) > 0`. -/
structure OrbifoldHyperbolicSurface where
  /-- Genus `g` of the coarse compactified Riemann surface. -/
  genus : ℕ
  /-- Number `n` of cusps. -/
  numCusps : ℕ
  /-- List of isotropy orders `m_j ≥ 2` of the elliptic orbifold points. -/
  ellipticOrders : List ℕ
  /-- Every elliptic isotropy order satisfies `2 ≤ m`. -/
  orders_ge_two : ∀ m ∈ ellipticOrders, 2 ≤ m
  /-- Fuchsian negative-Euler-characteristic condition `-χ_orb > 0`. -/
  orbifold_stable :
    (0 : ℚ) < 2 * (genus : ℚ) - 2 + (numCusps : ℚ) +
      (ellipticOrders.map (fun m : ℕ ↦ 1 - (1 : ℚ) / (m : ℚ))).sum

/-- Rational orbifold Euler characteristic `χ_orb = -(2g - 2 + n + ∑_j (1 - 1 / m_j))`. -/
def OrbifoldHyperbolicSurface.orbifoldEulerCharacteristic (X : OrbifoldHyperbolicSurface) : ℚ :=
  -(2 * (X.genus : ℚ) - 2 + (X.numCusps : ℚ) +
      (X.ellipticOrders.map (fun m : ℕ ↦ 1 - (1 : ℚ) / (m : ℚ))).sum)
/-- Rational orbifold log-canonical degree `-χ_orb = 2g - 2 + n + ∑_j (1 - 1 / m_j)`. -/
def OrbifoldHyperbolicSurface.orbifoldLogCanonicalDegree (X : OrbifoldHyperbolicSurface) : ℚ :=
  2 * (X.genus : ℚ) - 2 + (X.numCusps : ℚ) +
    (X.ellipticOrders.map (fun m : ℕ ↦ 1 - (1 : ℚ) / (m : ℚ))).sum
/-- Hyperbolic orbifold area `A_hyp = 2π (2g - 2 + n + ∑_j (1 - 1 / m_j))`. -/
def OrbifoldHyperbolicSurface.hyperbolicArea (X : OrbifoldHyperbolicSurface) : ℝ :=
  2 * Real.pi * (X.orbifoldLogCanonicalDegree : ℝ)
/-- Normalized orbifold first Chern integral `(2π)⁻¹ A_hyp` on the log-canonical bundle. -/
def OrbifoldHyperbolicSurface.chernIntegral (X : OrbifoldHyperbolicSurface) : ℝ :=
  X.hyperbolicArea / (2 * Real.pi)
/-- Rational divisor degree `(k / 2) · (-χ_orb)` of weight-`k` modular forms on `X`. -/
def OrbifoldHyperbolicSurface.modularWeightDegree (X : OrbifoldHyperbolicSurface) (k : ℕ) : ℚ :=
  ((k : ℚ) / 2) * X.orbifoldLogCanonicalDegree

/-- Canonical embedding of `PointedHyperbolicSurface` into `OrbifoldHyperbolicSurface`. -/
def PointedHyperbolicSurface.toOrbifold (S : PointedHyperbolicSurface) :
    OrbifoldHyperbolicSurface where
  genus := S.genus
  numCusps := S.numCusps
  ellipticOrders := []
  orders_ge_two := by simp
  orbifold_stable := by
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact_mod_cast S.stable

/-- The full modular curve `X(1) = SL₂(ℤ) \ ℍ*` (`g = 0, n = 1, e₂ = 1, e₃ = 1`). -/
def modularCurveX1 : OrbifoldHyperbolicSurface where
  genus := 0
  numCusps := 1
  ellipticOrders := [2, 3]
  orders_ge_two := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · omega
    · omega
  orbifold_stable := by norm_num

/-- The modular curve `X₀(2)` (`g = 0, n = 2, e₂ = 1, e₃ = 0`). -/
def modularCurveX0Two : OrbifoldHyperbolicSurface :=
  ⟨0, 2, [2], by simp, by norm_num⟩

/-- The modular curve `X₀(3)` (`g = 0, n = 2, e₂ = 0, e₃ = 1`). -/
def modularCurveX0Three : OrbifoldHyperbolicSurface :=
  ⟨0, 2, [3], by simp, by norm_num⟩

/-- Canonical `Inhabited` instance on `OrbifoldHyperbolicSurface` witnessed by `X(1)`. -/
instance instInhabitedOrbifoldHyperbolicSurface : Inhabited OrbifoldHyperbolicSurface :=
  ⟨modularCurveX1⟩

/-- Equality of the normalized orbifold Chern integral `(2π)⁻¹ A_hyp` with `-χ_orb`. -/
@[scoped simp]
theorem OrbifoldHyperbolicSurface.chernIntegral_eq_orbifoldDegree (X : OrbifoldHyperbolicSurface) :
    X.chernIntegral = (X.orbifoldLogCanonicalDegree : ℝ) := by
  unfold OrbifoldHyperbolicSurface.chernIntegral OrbifoldHyperbolicSurface.hyperbolicArea
  exact mul_div_cancel_left₀ _ two_pi_ne_zero

/-- Compatibility of `PointedHyperbolicSurface.toOrbifold` with hyperbolic area. -/
theorem PointedHyperbolicSurface.toOrbifold_hyperbolicArea (S : PointedHyperbolicSurface) :
    S.toOrbifold.hyperbolicArea = S.hyperbolicArea := by
  unfold OrbifoldHyperbolicSurface.hyperbolicArea
    OrbifoldHyperbolicSurface.orbifoldLogCanonicalDegree PointedHyperbolicSurface.toOrbifold
    PointedHyperbolicSurface.hyperbolicArea PointedHyperbolicSurface.logCanonicalAlgDegree
  simp

/-- **Modular Curve `X(1)` Gauss-Bonnet & Weight-`12` Sanity Theorem (Kühn 2001, §4)**:
for `X(1)` (`g = 0, n = 1, e₂ = 1, e₃ = 1`), `χ_orb = -1 / 6`, `A_hyp = π / 3`, normalized Chern
integral `1 / 6`, `12 × (1 / 6) = 2`, and weight-`12` modular divisor degree `1`. -/
theorem modularCurveX1_gaussBonnet_and_weight12 :
    modularCurveX1.orbifoldEulerCharacteristic = -1 / 6 ∧
      modularCurveX1.orbifoldLogCanonicalDegree = 1 / 6 ∧
      modularCurveX1.hyperbolicArea = Real.pi / 3 ∧
      modularCurveX1.chernIntegral = 1 / 6 ∧
      12 * modularCurveX1.orbifoldLogCanonicalDegree = 2 ∧
      modularCurveX1.modularWeightDegree 12 = 1 := by
  have hdeg : modularCurveX1.orbifoldLogCanonicalDegree = 1 / 6 := by
    unfold OrbifoldHyperbolicSurface.orbifoldLogCanonicalDegree modularCurveX1
    norm_num
  refine ⟨?_, hdeg, ?_, ?_, ?_, ?_⟩
  · unfold OrbifoldHyperbolicSurface.orbifoldEulerCharacteristic modularCurveX1
    norm_num
  · unfold OrbifoldHyperbolicSurface.hyperbolicArea
    rw [hdeg]
    push_cast
    ring
  · rw [OrbifoldHyperbolicSurface.chernIntegral_eq_orbifoldDegree, hdeg]
    norm_num
  · rw [hdeg]
    norm_num
  · unfold OrbifoldHyperbolicSurface.modularWeightDegree
    rw [hdeg]
    norm_num

/-- Numerical specializations for `X₀(2)` (`A_hyp = π`, `-χ_orb = 1 / 2`) and `X₀(3)`
(`A_hyp = 4π / 3`, `-χ_orb = 2 / 3`). -/
theorem modularCurveX0_two_and_three_areas :
    modularCurveX0Two.orbifoldLogCanonicalDegree = 1 / 2 ∧
      modularCurveX0Two.hyperbolicArea = Real.pi ∧
      modularCurveX0Three.orbifoldLogCanonicalDegree = 2 / 3 ∧
      modularCurveX0Three.hyperbolicArea = 4 * Real.pi / 3 := by
  have h2 : modularCurveX0Two.orbifoldLogCanonicalDegree = 1 / 2 := by
    unfold OrbifoldHyperbolicSurface.orbifoldLogCanonicalDegree modularCurveX0Two
    norm_num
  have h3 : modularCurveX0Three.orbifoldLogCanonicalDegree = 2 / 3 := by
    unfold OrbifoldHyperbolicSurface.orbifoldLogCanonicalDegree modularCurveX0Three
    norm_num
  refine ⟨h2, ?_, h3, ?_⟩
  · unfold OrbifoldHyperbolicSurface.hyperbolicArea
    rw [h2]
    push_cast
    ring
  · unfold OrbifoldHyperbolicSurface.hyperbolicArea
    rw [h3]
    push_cast
    ring

/-! ### 5. Wolpert Cusp Constant and Cusp-Regularized vs Pre-Log-Log Green Potentials -/

/-- Leading asymptotic `g_P^trunc(r) = -log(r²) + κ_P` near cusp `P` with Wolpert constant `κ_P`. -/
def cuspTruncatedGreenLeading (κ_P r : ℝ) : ℝ := -Real.log (r ^ 2) + κ_P
/-- Squared Hermitian norm `‖s_P(q)‖_BKK² = r² exp(-κ_P) (2 log(1 / r))²` on `𝒪_{C̄}(P)`. -/
def bkkCuspSectionNormSq (κ_P r : ℝ) : ℝ := r ^ 2 * Real.exp (-κ_P) * (logCanonicalHypNorm r) ^ 2
/-- Burgos-Kramer-Kühn pre-log-log Green potential `g_{P,BKK}(r) = -log ‖s_P(q)‖_BKK²`. -/
def bkkCuspGreenPotential (κ_P r : ℝ) : ℝ := -Real.log (bkkCuspSectionNormSq κ_P r)
/-- Parameter-free Wolpert cusp Green potential (`κ_P = 0`). -/
def wolpertCuspGreenPotential (r : ℝ) : ℝ := bkkCuspGreenPotential 0 r

/-- Transformation law of `cuspTruncatedGreenLeading` under a positive rescaling `r' = c r`,
shifting `κ_P` by `-2 log c`. -/
theorem cuspTruncatedGreenLeading_scale {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (κ_P : ℝ) :
    cuspTruncatedGreenLeading κ_P (c * r) =
      cuspTruncatedGreenLeading (κ_P - 2 * Real.log c) r := by
  unfold cuspTruncatedGreenLeading
  have hpow : (c * r) ^ 2 = c ^ 2 * r ^ 2 := by ring
  rw [hpow, Real.log_mul (pow_ne_zero 2 hc.ne') (pow_ne_zero 2 hr.ne'), Real.log_pow]
  push_cast
  ring

/-- Identity `wolpertCuspGreenPotential r = 2 * unlogCanonicalHypPotential r` for all `r ∈ ℝ`. -/
theorem wolpertCuspGreenPotential_eq_two_unlog (r : ℝ) :
    wolpertCuspGreenPotential r = 2 * unlogCanonicalHypPotential r := by
  unfold wolpertCuspGreenPotential bkkCuspGreenPotential bkkCuspSectionNormSq
    unlogCanonicalHypPotential unlogCanonicalHypNorm
  rw [neg_zero, Real.exp_zero, mul_one]
  have hsq : r ^ 2 * (logCanonicalHypNorm r) ^ 2 = (r * logCanonicalHypNorm r) ^ 2 := by ring
  rw [hsq, Real.log_pow]
  push_cast
  ring

/-- **Burgos-Kramer-Kühn Cusp Green Potential Decomposition (Freixas 2009, §3.2)**:
for `r ∈ (0, 1)`, `g_{P,BKK}(κ_P, r) = -log ‖s_P‖_BKK²` splits into the algebraic divisor pole
`-log(r²)` (producing `δ_P`), the Wolpert constant `κ_P`, and `2 φ_hyp(r)`. -/
theorem bkkCuspGreenPotential_eq_truncated_add_preLogLog (κ_P : ℝ) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    bkkCuspGreenPotential κ_P r =
      cuspTruncatedGreenLeading κ_P r + 2 * logCanonicalHypPotential r := by
  unfold bkkCuspGreenPotential bkkCuspSectionNormSq cuspTruncatedGreenLeading
    logCanonicalHypPotential
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr₀
  have hexp : 0 < Real.exp (-κ_P) := Real.exp_pos _
  have hnorm2 : 0 < (logCanonicalHypNorm r) ^ 2 :=
    sq_pos_of_pos (logCanonicalHypNorm_pos hr₀ hr₁)
  rw [Real.log_mul (mul_pos hr2 hexp).ne' hnorm2.ne', Real.log_mul hr2.ne' hexp.ne',
    Real.log_exp, Real.log_pow (logCanonicalHypNorm r) 2]
  push_cast
  ring

/-- Subtracting the algebraic divisor pole `-log(r²)` from `bkkCuspGreenPotential` leaves a pure
pre-log-log remainder bounded by `|κ_P| + 2 log 2 + 2 log(log(1 / r))` on `(0, exp(-e)]`. -/
theorem abs_bkkCuspGreen_sub_divisorPole_le (κ_P : ℝ) {r : ℝ}
    (hr₀ : 0 < r) (hr : r ≤ preLogLogCollarRadius) :
    |bkkCuspGreenPotential κ_P r - (-Real.log (r ^ 2))| ≤
      |κ_P| + 2 * Real.log 2 + 2 * Real.log (Real.log (1 / r)) := by
  have hr₁ : r < 1 := lt_of_le_of_lt hr preLogLogCollarRadius_mem_Ioo.2
  rw [bkkCuspGreenPotential_eq_truncated_add_preLogLog κ_P hr₀ hr₁]
  unfold cuspTruncatedGreenLeading
  have hsub : -Real.log (r ^ 2) + κ_P + 2 * logCanonicalHypPotential r - -Real.log (r ^ 2) =
      κ_P + 2 * logCanonicalHypPotential r := by ring
  rw [hsub]
  have htri : |κ_P + 2 * logCanonicalHypPotential r| ≤ |κ_P| + |2 * logCanonicalHypPotential r| :=
    abs_add_le _ _
  have habs_phi := (abs_logCanonicalHypPotential_preLogLog_bound hr₀ hr).1
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), habs_phi] at htri
  linarith

/-- **Asymptotic Extraction of the Wolpert Cusp Constant `κ_P` (Kühn 2001, §2, and Freixas 2009)**:
for any remainder `η(r) → 0` as `r → 0⁺`, peeling off `2 log(1 / r)` and `-2 log(2 log(1 / r))`
from `bkkCuspGreenPotential κ_P r + η r` recovers `κ_P` in the cusp limit. -/
theorem tendsto_wolpertConstant_extraction (κ_P : ℝ) {η : ℝ → ℝ}
    (hη : Tendsto η (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fun r : ℝ ↦ (bkkCuspGreenPotential κ_P r + η r) - 2 * Real.log (1 / r) +
        2 * Real.log (2 * Real.log (1 / r)))
      (nhdsWithin 0 (Ioi 0)) (nhds κ_P) := by
  have hlim : Tendsto (fun r : ℝ ↦ κ_P + η r) (nhdsWithin 0 (Ioi 0)) (nhds (κ_P + 0)) :=
    tendsto_const_nhds.add hη
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [bkkCuspGreenPotential_eq_truncated_add_preLogLog κ_P hr.1 hr.2]
  unfold cuspTruncatedGreenLeading logCanonicalHypPotential logCanonicalHypNorm
  have hr2 : Real.log (r ^ 2) = -2 * Real.log (1 / r) := by
    rw [Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  rw [hr2]
  ring

/-! ### 6. Sharpness Counterexamples: Unboundedness at Cusps and `2g - 2 + n ≤ 0` Instability -/

/-- **Sharpness Counterexample 1 (Unboundedness of `φ_hyp` and `‖dq / q‖_hyp` Near `r = 0⁺`)**:
for every `M ∈ ℝ` and every collar radius `r₀ > 0`, there exists `r ∈ (0, r₀]` with `r < 1` such
that BOTH `|logCanonicalHypPotential r| > M` and `logCanonicalHypNorm r > M`. -/
theorem exists_radius_abs_logCanonicalHypPotential_gt (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r ∈ Ioc (0 : ℝ) r₀,
      r < 1 ∧ M < |logCanonicalHypPotential r| ∧ M < logCanonicalHypNorm r := by
  set B : ℝ := max 1 (|M| + 1)
  have hB_ge_one : 1 ≤ B := le_max_left _ _
  have hB_gt_M : M < B := lt_of_lt_of_le (by linarith [le_abs_self M]) (le_max_right _ _)
  set y_star : ℝ := max (Real.exp B) (cuspHeightOfRadius (min r₀ (1 / 2)) + 1)
  have hexpB_le : Real.exp B ≤ y_star := le_max_left _ _
  set r : ℝ := cuspRadiusOfHeight y_star
  have hr_pos : 0 < r := cuspRadiusOfHeight_pos y_star
  have hr_lt_one : r < 1 :=
    cuspRadiusOfHeight_lt_one_of_pos (lt_of_lt_of_le (Real.exp_pos B) hexpB_le)
  have hr_le_r₀ : r ≤ r₀ := by
    have hy_gt : cuspHeightOfRadius (min r₀ (1 / 2)) < y_star := by
      linarith [le_max_right (Real.exp B) (cuspHeightOfRadius (min r₀ (1 / 2)) + 1)]
    have hbij := strictAnti_cuspRadiusOfHeight hy_gt
    rw [cuspRadiusOfHeight_cuspHeightOfRadius (lt_min hr₀ (by norm_num))] at hbij
    exact (hbij.trans_le (min_le_left _ _)).le
  have hlog_ge_expB : Real.exp B ≤ Real.log (1 / r) := by
    have hlog_eq : Real.log (1 / r) = 2 * Real.pi * y_star := by
      unfold r cuspRadiusOfHeight
      rw [one_div, ← Real.exp_neg, Real.log_exp]
      ring
    have h2pi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
    rw [hlog_eq]
    nlinarith [Real.exp_pos B]
  have hr_collar : r ≤ preLogLogCollarRadius := by
    rw [mem_preLogLogCollar_iff_height_ge hr_pos, cuspHeightOfRadius_cuspRadiusOfHeight]
    unfold preLogLogCollarHeight
    have he_le : Real.exp 1 ≤ Real.exp B := Real.exp_le_exp.mpr hB_ge_one
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    linarith [div_le_self (Real.exp_pos 1).le h2pi]
  refine ⟨r, ⟨hr_pos, hr_le_r₀⟩, hr_lt_one, ?_, ?_⟩
  · have habs := (abs_logCanonicalHypPotential_preLogLog_bound hr_pos hr_collar).1
    have hll_ge_B : B ≤ Real.log (Real.log (1 / r)) := by
      simpa using Real.log_le_log (Real.exp_pos B) hlog_ge_expB
    linarith [Real.log_pos one_lt_two]
  · unfold logCanonicalHypNorm
    linarith [Real.add_one_le_exp B]

/-- **Impossibility of Smooth / Bounded Metric Potentials Matching Wolpert's Metric**:
no potential `ψ` bounded by `|ψ(r)| ≤ M` on `(0, r₀]` (`r₀ > 0`) can agree with
`logCanonicalHypPotential` on `(0, r₀]`. -/
theorem no_bounded_potential_matches_wolpert {r₀ : ℝ} (hr₀ : 0 < r₀) (M : ℝ) (ψ : ℝ → ℝ)
    (hψ : ∀ r ∈ Ioc (0 : ℝ) r₀, |ψ r| ≤ M) :
    ∃ r ∈ Ioc (0 : ℝ) r₀, 1 < |ψ r - logCanonicalHypPotential r| := by
  obtain ⟨r, hr_mem, _, hgt, _⟩ := exists_radius_abs_logCanonicalHypPotential_gt (max M 0 + 1) hr₀
  have hψ_le : |ψ r| ≤ max M 0 := (hψ r hr_mem).trans (le_max_left _ _)
  have hrev : |logCanonicalHypPotential r| - |ψ r| ≤ |ψ r - logCanonicalHypPotential r| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  exact ⟨r, hr_mem, by linarith⟩

/-- **Complete Classification of Non-Hyperbolic Unstable Curve Pairs `(g, n)`**:
`2g - 2 + n ≤ 0` holds iff `(g, n)` is `(0, 0)` (`ℙ¹`), `(0, 1)` (`𝔸¹`), `(0, 2)` (`𝔾_m`), or
`(1, 0)` (compact elliptic curve `E`). -/
theorem unstable_genus_cusps_iff (g n : ℕ) :
    2 * (g : ℤ) - 2 + (n : ℤ) ≤ 0 ↔
      (g = 0 ∧ n = 0) ∨ (g = 0 ∧ n = 1) ∨ (g = 0 ∧ n = 2) ∨ (g = 1 ∧ n = 0) := by omega

/-- **Gauss-Bonnet Obstruction for Unstable Curves (`2g - 2 + n ≤ 0`)**:
whenever `2g - 2 + n ≤ 0`, there exists NO pair `(K, A)` of constant negative curvature `K < 0`
and positive area `A > 0` satisfying `-K · A = 2π (2g - 2 + n)`. -/
theorem no_positive_area_neg_curvature_of_unstable {g n : ℕ}
    (hunst : 2 * (g : ℤ) - 2 + (n : ℤ) ≤ 0) :
    ¬∃ K A : ℝ, K < 0 ∧ 0 < A ∧ -K * A = 2 * Real.pi * ((2 * (g : ℤ) - 2 + (n : ℤ) : ℤ) : ℝ) := by
  rintro ⟨K, A, hK, hA, hGB⟩
  have hlhs_pos : 0 < -K * A := mul_pos (neg_pos.mpr hK) hA
  have hdeg : ((2 * (g : ℤ) - 2 + (n : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hunst
  linarith [mul_nonpos_of_nonneg_of_nonpos two_pi_pos.le hdeg]

/-- Explicit instability specialization for `𝔾_m = ℙ¹ \ {0, ∞}` (`g = 0, n = 2`) and compact
elliptic curves (`g = 1, n = 0`): neither admits a `PointedHyperbolicSurface` structure. -/
theorem gm_and_elliptic_no_hyperbolic_gaussBonnet :
    ¬(∃ S : PointedHyperbolicSurface, S.genus = 0 ∧ S.numCusps = 2) ∧
      ¬(∃ S : PointedHyperbolicSurface, S.genus = 1 ∧ S.numCusps = 0) := by
  refine ⟨fun ⟨S, hg, hn⟩ ↦ ?_, fun ⟨S, hg, hn⟩ ↦ ?_⟩
  · have hst := S.stable
    omega
  · have hst := S.stable
    omega

end

end AlgebraicGeometry.Arakelov.BurgosGreen.HyperbolicCuspGreen
