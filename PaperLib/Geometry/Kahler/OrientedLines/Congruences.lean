module

public import PaperLib.Geometry.Kahler.OrientedLines.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphical Line Congruences in Neutral Kähler Space

Differential-geometric theory of graphical line congruences $\eta = F(\xi, \bar{\xi})$ in the
stereographic chart $\mathbb{L}_+ \cong \mathbb{C} \times \mathbb{C}$ of the space
$\mathbb{L} \cong TS^2$ of oriented affine lines in $\mathbb{R}^3$ equipped with the
Guilfoyle–Klingenberg neutral Kähler structure $(\mathbb{G}, \mathbb{J}, \omega)$.

In stereographic coordinates $(\xi, \eta)$, a smooth section $\xi \mapsto (\xi, F(\xi))$ has
extrinsic geometry governed by its complex slope $\rho = \varepsilon + i\lambda$ (encoding
divergence $\varepsilon$ and twist $\lambda$) and complex shear $\sigma = -\partial\bar{F}$.
These invariants determine the pullback metric $g = \iota_F^* \mathbb{G}$, its causal signature,
and the mean curvature component $H^\xi$. Under rotational symmetry, purely twisting congruences
reduce the minimal-surface and holomorphicity equations to explicit ODEs in colatitude $\theta$.

## Main definitions

* `PaperLib.Geometry.OrientedLines.wirtingerDeriv`,
  `PaperLib.Geometry.OrientedLines.wirtingerConjDeriv`: Wirtinger derivatives $\partial F$ and
  $\bar{\partial} F$.
* `PaperLib.Geometry.OrientedLines.lineCongruenceShear`,
  `PaperLib.Geometry.OrientedLines.lineCongruenceRho`,
  `PaperLib.Geometry.OrientedLines.lineCongruenceDivergence`,
  `PaperLib.Geometry.OrientedLines.lineCongruenceTwist`,
  `PaperLib.Geometry.OrientedLines.IsLagrangianLineCongruenceAt`,
  `PaperLib.Geometry.OrientedLines.IsHolomorphicLineCongruenceAt`,
  `PaperLib.Geometry.OrientedLines.IsDefiniteLineCongruenceAt`: complex shear $\sigma$, complex
  slope $\rho = \varepsilon + i\lambda$, and pointwise causal/holomorphic conditions.
* `PaperLib.Geometry.OrientedLines.lineCongruenceTangent`,
  `PaperLib.Geometry.OrientedLines.lineCongruenceInducedMetric`,
  `PaperLib.Geometry.OrientedLines.conformalFactorU`,
  `PaperLib.Geometry.OrientedLines.lineCongruenceMeanCurvXi`: induced metric
  $g = \iota_F^* \mathbb{G}$, conformal factor $u(\xi)$, and normal mean curvature component
  $H^\xi$.
* `PaperLib.Geometry.OrientedLines.rotSymmLineCongruence`,
  `PaperLib.Geometry.OrientedLines.purelyTwistingProfile`,
  `PaperLib.Geometry.OrientedLines.purelyTwistingLineCongruence`,
  `PaperLib.Geometry.OrientedLines.purelyTwistingTwist`,
  `PaperLib.Geometry.OrientedLines.purelyTwistingShear`,
  `PaperLib.Geometry.OrientedLines.rotSymmGraphFn`: rotationally symmetric and purely twisting
  graphical congruences.

## Main results

* `PaperLib.Geometry.OrientedLines.lineCongruenceInducedMetric_eq`,
  `PaperLib.Geometry.OrientedLines.lineCongruenceMeanCurvXi_eq_zero_of_eventually_holomorphic`:
  coordinate formula and causal signature of $g = \iota_F^* \mathbb{G}$, and maximality
  ($H^\xi = 0$) of non-degenerate holomorphic congruences.
* `PaperLib.Geometry.OrientedLines.maximal_purelyTwisting_iff`,
  `PaperLib.Geometry.OrientedLines.holomorphic_purelyTwisting_iff`: classification of stationary
  maximal and holomorphic purely twisting graphical line congruences on open colatitude intervals.

## References

* B. Guilfoyle and W. Klingenberg, *An indefinite Kähler metric on the space of oriented lines*,
  J. London Math. Soc. **72** (2005), 497–509, DOI `10.1112/S0024610705006605`.
* B. Guilfoyle and W. Klingenberg, *Generalised surfaces in $\mathbb{R}^3$*,
  Math. Proc. R. Ir. Acad. **104A** (2004), 199–209, DOI `10.3318/PRIA.2004.104.2.199`.
* B. Guilfoyle and W. Klingenberg, *A neutral Kähler surface with applications in geometric
  optics*, Beitr. Algebra Geom. **49** (2008), 481–490.
-/

public section

noncomputable section

namespace PaperLib.Geometry.OrientedLines

/-! ### Wirtinger Derivatives and Real Differential Decomposition -/

/-- Holomorphic Wirtinger derivative $\partial F(\xi) = \frac{1}{2}(dF_\xi(1) - i\,dF_\xi(i))$
of a map $F \colon \mathbb{C} \to \mathbb{C}$ with respect to its real Fréchet derivative. -/
def wirtingerDeriv (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ F ξ 1 - Complex.I * fderiv ℝ F ξ Complex.I)

/-- Anti-holomorphic Wirtinger derivative
$\bar{\partial} F(\xi) = \frac{1}{2}(dF_\xi(1) + i\,dF_\xi(i))$ of a map
$F \colon \mathbb{C} \to \mathbb{C}$ with respect to its real Fréchet derivative. -/
def wirtingerConjDeriv (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ F ξ 1 + Complex.I * fderiv ℝ F ξ Complex.I)

theorem wirtingerDeriv_def (F : ℂ → ℂ) (ξ : ℂ) :
    wirtingerDeriv F ξ = (1 / 2 : ℂ) * (fderiv ℝ F ξ 1 - Complex.I * fderiv ℝ F ξ Complex.I) := by
  rw [wirtingerDeriv]

theorem wirtingerConjDeriv_def (F : ℂ → ℂ) (ξ : ℂ) :
    wirtingerConjDeriv F ξ =
      (1 / 2 : ℂ) * (fderiv ℝ F ξ 1 + Complex.I * fderiv ℝ F ξ Complex.I) := by
  rw [wirtingerConjDeriv]

@[simp]
theorem wirtingerDeriv_const (c ξ : ℂ) : wirtingerDeriv (fun _ ↦ c) ξ = 0 := by
  simp [wirtingerDeriv]

@[simp]
theorem wirtingerConjDeriv_const (c ξ : ℂ) : wirtingerConjDeriv (fun _ ↦ c) ξ = 0 := by
  simp [wirtingerConjDeriv]

@[simp]
theorem wirtingerDeriv_id (ξ : ℂ) : wirtingerDeriv (fun z ↦ z) ξ = 1 := by
  simp only [wirtingerDeriv, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
  linear_combination -(1 / 2 : ℂ) * Complex.I_sq

@[simp]
theorem wirtingerConjDeriv_id (ξ : ℂ) : wirtingerConjDeriv (fun z ↦ z) ξ = 0 := by
  simp only [wirtingerConjDeriv, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

private lemma fderiv_conj_apply (ξ w : ℂ) :
    fderiv ℝ (fun z : ℂ ↦ star z) ξ w = star w := by
  have h : (fun z : ℂ ↦ star z) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := rfl
  rw [h, ContinuousLinearMap.fderiv]
  rfl

theorem wirtingerDeriv_star (ξ : ℂ) : wirtingerDeriv (fun z ↦ star z) ξ = 0 := by
  rw [wirtingerDeriv, fderiv_conj_apply ξ 1, fderiv_conj_apply ξ Complex.I]
  simp only [star_one, Complex.star_def, Complex.conj_I]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

theorem wirtingerConjDeriv_star (ξ : ℂ) : wirtingerConjDeriv (fun z ↦ star z) ξ = 1 := by
  rw [wirtingerConjDeriv, fderiv_conj_apply ξ 1, fderiv_conj_apply ξ Complex.I]
  simp only [star_one, Complex.star_def, Complex.conj_I]
  linear_combination -(1 / 2 : ℂ) * Complex.I_sq

@[simp]
theorem wirtingerDeriv_add {F G : ℂ → ℂ} {ξ : ℂ}
    (hF : DifferentiableAt ℝ F ξ) (hG : DifferentiableAt ℝ G ξ) :
    wirtingerDeriv (fun z ↦ F z + G z) ξ = wirtingerDeriv F ξ + wirtingerDeriv G ξ := by
  simp only [wirtingerDeriv, fderiv_fun_add hF hG, add_apply]
  ring

@[simp]
theorem wirtingerConjDeriv_add {F G : ℂ → ℂ} {ξ : ℂ}
    (hF : DifferentiableAt ℝ F ξ) (hG : DifferentiableAt ℝ G ξ) :
    wirtingerConjDeriv (fun z ↦ F z + G z) ξ =
      wirtingerConjDeriv F ξ + wirtingerConjDeriv G ξ := by
  simp only [wirtingerConjDeriv, fderiv_fun_add hF hG, add_apply]
  ring

@[simp]
theorem wirtingerDeriv_sub {F G : ℂ → ℂ} {ξ : ℂ}
    (hF : DifferentiableAt ℝ F ξ) (hG : DifferentiableAt ℝ G ξ) :
    wirtingerDeriv (fun z ↦ F z - G z) ξ = wirtingerDeriv F ξ - wirtingerDeriv G ξ := by
  simp only [wirtingerDeriv, fderiv_fun_sub hF hG, sub_apply]
  ring

@[simp]
theorem wirtingerConjDeriv_sub {F G : ℂ → ℂ} {ξ : ℂ}
    (hF : DifferentiableAt ℝ F ξ) (hG : DifferentiableAt ℝ G ξ) :
    wirtingerConjDeriv (fun z ↦ F z - G z) ξ =
      wirtingerConjDeriv F ξ - wirtingerConjDeriv G ξ := by
  simp only [wirtingerConjDeriv, fderiv_fun_sub hF hG, sub_apply]
  ring

@[simp]
theorem wirtingerDeriv_neg (F : ℂ → ℂ) (ξ : ℂ) :
    wirtingerDeriv (fun z ↦ -F z) ξ = -wirtingerDeriv F ξ := by
  simp only [wirtingerDeriv, fderiv_fun_neg, neg_apply]
  ring

@[simp]
theorem wirtingerConjDeriv_neg (F : ℂ → ℂ) (ξ : ℂ) :
    wirtingerConjDeriv (fun z ↦ -F z) ξ = -wirtingerConjDeriv F ξ := by
  simp only [wirtingerConjDeriv, fderiv_fun_neg, neg_apply]
  ring

@[simp]
theorem wirtingerDeriv_const_mul (c : ℂ) {F : ℂ → ℂ} {ξ : ℂ} (hF : DifferentiableAt ℝ F ξ) :
    wirtingerDeriv (fun z ↦ c * F z) ξ = c * wirtingerDeriv F ξ := by
  have hdf : fderiv ℝ (fun z ↦ c * F z) ξ = c • fderiv ℝ F ξ :=
    (hF.hasFDerivAt.const_mul c).fderiv
  rw [wirtingerDeriv, hdf, wirtingerDeriv]
  simp only [smul_apply, smul_eq_mul]
  ring

@[simp]
theorem wirtingerConjDeriv_const_mul (c : ℂ) {F : ℂ → ℂ} {ξ : ℂ} (hF : DifferentiableAt ℝ F ξ) :
    wirtingerConjDeriv (fun z ↦ c * F z) ξ = c * wirtingerConjDeriv F ξ := by
  have hdf : fderiv ℝ (fun z ↦ c * F z) ξ = c • fderiv ℝ F ξ :=
    (hF.hasFDerivAt.const_mul c).fderiv
  rw [wirtingerConjDeriv, hdf, wirtingerConjDeriv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem wirtingerDeriv_smul (r : ℝ) {F : ℂ → ℂ} {ξ : ℂ} (hF : DifferentiableAt ℝ F ξ) :
    wirtingerDeriv (fun z ↦ r • F z) ξ = r • wirtingerDeriv F ξ := by
  have hdf : fderiv ℝ (fun z ↦ r • F z) ξ = r • fderiv ℝ F ξ :=
    (hF.hasFDerivAt.const_smul r).fderiv
  rw [wirtingerDeriv, hdf, wirtingerDeriv]
  simp only [smul_apply, Complex.real_smul]
  ring

theorem wirtingerConjDeriv_smul (r : ℝ) {F : ℂ → ℂ} {ξ : ℂ} (hF : DifferentiableAt ℝ F ξ) :
    wirtingerConjDeriv (fun z ↦ r • F z) ξ = r • wirtingerConjDeriv F ξ := by
  have hdf : fderiv ℝ (fun z ↦ r • F z) ξ = r • fderiv ℝ F ξ :=
    (hF.hasFDerivAt.const_smul r).fderiv
  rw [wirtingerConjDeriv, hdf, wirtingerConjDeriv]
  simp only [smul_apply, Complex.real_smul]
  ring

private lemma fderiv_star_apply (F : ℂ → ℂ) (ξ w : ℂ) :
    fderiv ℝ (fun z ↦ star (F z)) ξ w = star (fderiv ℝ F ξ w) := by
  by_cases hF : DifferentiableAt ℝ F ξ
  · have hcomp :
        fderiv ℝ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ F) ξ =
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F ξ) :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp ξ hF.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hcomp w
  · have hn : ¬DifferentiableAt ℝ (fun z ↦ star (F z)) ξ := by
      intro hs
      have hback : DifferentiableAt ℝ (fun z ↦ star (star (F z))) ξ :=
        Complex.conjCLE.differentiableAt.comp ξ hs
      exact hF (by simpa using hback)
    rw [fderiv_zero_of_not_differentiableAt hF, fderiv_zero_of_not_differentiableAt hn]
    simp

/-- Conjugation identity $\partial \bar{F}(\xi) = \overline{\bar{\partial} F(\xi)}$. -/
theorem wirtingerDeriv_star_comp (F : ℂ → ℂ) (ξ : ℂ) :
    wirtingerDeriv (fun z ↦ star (F z)) ξ = star (wirtingerConjDeriv F ξ) := by
  rw [wirtingerDeriv, wirtingerConjDeriv, fderiv_star_apply F ξ 1, fderiv_star_apply F ξ Complex.I]
  simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.star_def, Complex.conj_I]
  ring

/-- Cauchy–Riemann vanishing: $\bar{\partial} F(\xi) = 0$ for complex-differentiable $F$. -/
theorem wirtingerConjDeriv_eq_zero_of_differentiableAt {F : ℂ → ℂ} {ξ : ℂ}
    (hF : DifferentiableAt ℂ F ξ) : wirtingerConjDeriv F ξ = 0 := by
  have hf : fderiv ℝ F ξ = deriv F ξ • (1 : ℂ →L[ℝ] ℂ) :=
    hF.hasDerivAt.complexToReal_fderiv.fderiv
  simp only [wirtingerConjDeriv, hf, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  linear_combination ((1 / 2 : ℂ) * deriv F ξ) * Complex.I_sq

/-- For complex-differentiable $F$, the Wirtinger derivative $\partial F(\xi)$ agrees with the
complex derivative `deriv F ξ`. -/
theorem wirtingerDeriv_eq_deriv_of_differentiableAt {F : ℂ → ℂ} {ξ : ℂ}
    (hF : DifferentiableAt ℂ F ξ) : wirtingerDeriv F ξ = deriv F ξ := by
  have hf : fderiv ℝ F ξ = deriv F ξ • (1 : ℂ →L[ℝ] ℂ) :=
    hF.hasDerivAt.complexToReal_fderiv.fderiv
  simp only [wirtingerDeriv, hf, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  linear_combination -((1 / 2 : ℂ) * deriv F ξ) * Complex.I_sq

/-- Real differential decomposition
$dF_\xi(w) = \partial F(\xi)\, w + \bar{\partial} F(\xi)\, \bar{w}$. -/
theorem fderiv_eq_wirtingerDeriv_mul_add (F : ℂ → ℂ) (ξ w : ℂ) :
    fderiv ℝ F ξ w = wirtingerDeriv F ξ * w + wirtingerConjDeriv F ξ * star w := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  have hlin : fderiv ℝ F ξ w = w.re • fderiv ℝ F ξ 1 + w.im • fderiv ℝ F ξ Complex.I := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  rw [hlin, wirtingerDeriv, wirtingerConjDeriv]
  simp only [Complex.real_smul, Complex.star_def]
  apply Complex.ext <;> simp <;> ring

private lemma wirtingerDeriv_congr {F G : ℂ → ℂ} {ξ : ℂ} (h : F =ᶠ[nhds ξ] G) :
    wirtingerDeriv F ξ = wirtingerDeriv G ξ := by
  simp only [wirtingerDeriv, h.fderiv_eq]

private lemma wirtingerConjDeriv_congr {F G : ℂ → ℂ} {ξ : ℂ} (h : F =ᶠ[nhds ξ] G) :
    wirtingerConjDeriv F ξ = wirtingerConjDeriv G ξ := by
  simp only [wirtingerConjDeriv, h.fderiv_eq]

/-! ### Graphical Line Congruences: Shear, Slope, Divergence, and Twist -/

/-- Complex shear $\sigma(\xi) = -\partial \bar{F}(\xi)$ of a graphical line congruence
$\eta = F(\xi)$. -/
def lineCongruenceShear (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  -wirtingerDeriv (fun z ↦ star (F z)) ξ

theorem lineCongruenceShear_def (F : ℂ → ℂ) (ξ : ℂ) :
    lineCongruenceShear F ξ = -wirtingerDeriv (fun z ↦ star (F z)) ξ := by rfl

/-- Identity $\sigma(\xi) = -\overline{\bar{\partial} F(\xi)}$. -/
theorem lineCongruenceShear_eq_neg_star_wirtingerConjDeriv (F : ℂ → ℂ) (ξ : ℂ) :
    lineCongruenceShear F ξ = -star (wirtingerConjDeriv F ξ) := by
  rw [lineCongruenceShear, wirtingerDeriv_star_comp]

/-- Complex slope $\rho(\xi) = \partial F(\xi) - \frac{2\bar{\xi} F(\xi)}{1 + |\xi|^2}$ of a
graphical line congruence $\eta = F(\xi)$. -/
def lineCongruenceRho (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  wirtingerDeriv F ξ - 2 * star ξ * F ξ / (1 + Complex.normSq ξ)

theorem lineCongruenceRho_def (F : ℂ → ℂ) (ξ : ℂ) :
    lineCongruenceRho F ξ = wirtingerDeriv F ξ - 2 * star ξ * F ξ / (1 + Complex.normSq ξ) := by rfl

/-- Divergence (expansion) $\varepsilon(\xi) = \mathrm{Re}(\rho(\xi))$ of a graphical line
congruence. -/
def lineCongruenceDivergence (F : ℂ → ℂ) (ξ : ℂ) : ℝ :=
  (lineCongruenceRho F ξ).re

theorem lineCongruenceDivergence_def (F : ℂ → ℂ) (ξ : ℂ) :
    lineCongruenceDivergence F ξ = (lineCongruenceRho F ξ).re := by rfl

/-- Twist $\lambda(\xi) = \mathrm{Im}(\rho(\xi))$ of a graphical line congruence. -/
def lineCongruenceTwist (F : ℂ → ℂ) (ξ : ℂ) : ℝ :=
  (lineCongruenceRho F ξ).im

theorem lineCongruenceTwist_def (F : ℂ → ℂ) (ξ : ℂ) :
    lineCongruenceTwist F ξ = (lineCongruenceRho F ξ).im := by rfl

/-- Pointwise Lagrangian condition $\lambda(\xi) = 0$ for a graphical line congruence. -/
def IsLagrangianLineCongruenceAt (F : ℂ → ℂ) (ξ : ℂ) : Prop :=
  lineCongruenceTwist F ξ = 0

theorem isLagrangianLineCongruenceAt_iff (F : ℂ → ℂ) (ξ : ℂ) :
    IsLagrangianLineCongruenceAt F ξ ↔ lineCongruenceTwist F ξ = 0 := Iff.rfl

/-- Pointwise holomorphicity condition $\sigma(\xi) = 0$ for a graphical line congruence. -/
def IsHolomorphicLineCongruenceAt (F : ℂ → ℂ) (ξ : ℂ) : Prop :=
  lineCongruenceShear F ξ = 0

theorem isHolomorphicLineCongruenceAt_iff (F : ℂ → ℂ) (ξ : ℂ) :
    IsHolomorphicLineCongruenceAt F ξ ↔ lineCongruenceShear F ξ = 0 := Iff.rfl

/-- Pointwise definiteness condition $\lambda(\xi)^2 - |\sigma(\xi)|^2 > 0$ for the induced
metric of a graphical line congruence. -/
def IsDefiniteLineCongruenceAt (F : ℂ → ℂ) (ξ : ℂ) : Prop :=
  lineCongruenceTwist F ξ ^ 2 - Complex.normSq (lineCongruenceShear F ξ) > 0

theorem isDefiniteLineCongruenceAt_iff (F : ℂ → ℂ) (ξ : ℂ) :
    IsDefiniteLineCongruenceAt F ξ ↔
      lineCongruenceTwist F ξ ^ 2 - Complex.normSq (lineCongruenceShear F ξ) > 0 := Iff.rfl

/-! ### Induced Metric $g = \iota_F^* \mathbb{G}$ and Causal Signature -/

/-- Tangent pushforward
$d\iota_F(\xi)(w) = (w, dF_\xi(w)) \in T_{(\xi, F(\xi))}(\mathbb{C} \times \mathbb{C})$
along the graphical congruence $\eta = F(\xi)$. -/
def lineCongruenceTangent (F : ℂ → ℂ) (ξ w : ℂ) : ℂ × ℂ :=
  (w, fderiv ℝ F ξ w)

theorem lineCongruenceTangent_def (F : ℂ → ℂ) (ξ w : ℂ) :
    lineCongruenceTangent F ξ w = (w, fderiv ℝ F ξ w) := by rfl

/-- Induced pseudo-Riemannian metric
$g_\xi(w_1, w_2) = \mathbb{G}_{(\xi, F(\xi))}(d\iota_F(w_1), d\iota_F(w_2))$
on a graphical line congruence. -/
def lineCongruenceInducedMetric (F : ℂ → ℂ) (ξ : ℂ) (w₁ w₂ : ℂ) : ℝ :=
  OrientedLine3.neutralMetric ξ (F ξ) (lineCongruenceTangent F ξ w₁) (lineCongruenceTangent F ξ w₂)

theorem lineCongruenceInducedMetric_def (F : ℂ → ℂ) (ξ w₁ w₂ : ℂ) :
    lineCongruenceInducedMetric F ξ w₁ w₂ =
      OrientedLine3.neutralMetric ξ (F ξ)
        (lineCongruenceTangent F ξ w₁) (lineCongruenceTangent F ξ w₂) := by rfl

/-- Coordinate formula for the induced metric $g_\xi(w_1, w_2)$ in terms of the twist $\lambda$
and complex shear $\sigma$:
$$g_\xi(w_1, w_2) = \frac{4}{(1 + |\xi|^2)^2}\bigl(-\lambda\,\mathrm{Re}(w_1\bar{w}_2) -
  \mathrm{Im}(\sigma w_1 w_2)\bigr).$$ -/
theorem lineCongruenceInducedMetric_eq (F : ℂ → ℂ) (ξ w₁ w₂ : ℂ) :
    lineCongruenceInducedMetric F ξ w₁ w₂ =
      4 / (1 + Complex.normSq ξ) ^ 2 *
        (-lineCongruenceTwist F ξ * (w₁ * star w₂).re -
          (lineCongruenceShear F ξ * w₁ * w₂).im) := by
  have hd : (1 + (Complex.normSq ξ : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Complex.normSq_nonneg ξ]
  have hpart :
      wirtingerDeriv F ξ =
        lineCongruenceRho F ξ + 2 * star ξ * F ξ / (1 + Complex.normSq ξ) := by
    simp [lineCongruenceRho]
  have hconjPart : wirtingerConjDeriv F ξ = -star (lineCongruenceShear F ξ) := by
    simp [lineCongruenceShear_eq_neg_star_wirtingerConjDeriv]
  have hf1 :
      fderiv ℝ F ξ w₁ =
        (lineCongruenceRho F ξ + 2 * star ξ * F ξ / (1 + Complex.normSq ξ)) * w₁ -
          star (lineCongruenceShear F ξ) * star w₁ := by
    rw [fderiv_eq_wirtingerDeriv_mul_add, hpart, hconjPart]
    ring
  have hf2 :
      fderiv ℝ F ξ w₂ =
        (lineCongruenceRho F ξ + 2 * star ξ * F ξ / (1 + Complex.normSq ξ)) * w₂ -
          star (lineCongruenceShear F ξ) * star w₂ := by
    rw [fderiv_eq_wirtingerDeriv_mul_add, hpart, hconjPart]
    ring
  simp only [lineCongruenceInducedMetric, OrientedLine3.neutralMetric_def, lineCongruenceTangent,
    lineCongruenceTwist, hf1, hf2]
  congr 1
  simp only [map_sub, map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
    starRingEnd_self_apply, Complex.star_def]
  have halg :
      (1 / 2 : ℂ) *
          (((starRingEnd ℂ (lineCongruenceRho F ξ) +
              2 * ξ * starRingEnd ℂ (F ξ) / (1 + (Complex.normSq ξ : ℂ))) * starRingEnd ℂ w₁ -
            lineCongruenceShear F ξ * w₁) * w₂ +
          ((starRingEnd ℂ (lineCongruenceRho F ξ) +
              2 * ξ * starRingEnd ℂ (F ξ) / (1 + (Complex.normSq ξ : ℂ))) * starRingEnd ℂ w₂ -
            lineCongruenceShear F ξ * w₂) * w₁) +
        starRingEnd ℂ ξ * F ξ / (1 + (Complex.normSq ξ : ℂ)) *
          (w₁ * starRingEnd ℂ w₂ + w₂ * starRingEnd ℂ w₁) =
      starRingEnd ℂ (lineCongruenceRho F ξ) *
          ((1 / 2 : ℂ) * (w₁ * starRingEnd ℂ w₂ + starRingEnd ℂ (w₁ * starRingEnd ℂ w₂))) -
        lineCongruenceShear F ξ * w₁ * w₂ +
        2 * (starRingEnd ℂ ξ * F ξ + starRingEnd ℂ (starRingEnd ℂ ξ * F ξ)) *
          ((1 / 2 : ℂ) * (w₁ * starRingEnd ℂ w₂ + starRingEnd ℂ (w₁ * starRingEnd ℂ w₂))) /
          (1 + (Complex.normSq ξ : ℂ)) := by
    simp only [map_mul, starRingEnd_self_apply]
    field_simp [hd]
    ring
  rw [halg]
  have hre1 :
      (1 / 2 : ℂ) * (w₁ * starRingEnd ℂ w₂ + starRingEnd ℂ (w₁ * starRingEnd ℂ w₂)) =
        ((w₁ * starRingEnd ℂ w₂).re : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have hre2 :
      starRingEnd ℂ ξ * F ξ + starRingEnd ℂ (starRingEnd ℂ ξ * F ξ) =
        ((2 * (starRingEnd ℂ ξ * F ξ).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have hre3 :
      2 * (starRingEnd ℂ ξ * F ξ + starRingEnd ℂ (starRingEnd ℂ ξ * F ξ)) *
          ((1 / 2 : ℂ) * (w₁ * starRingEnd ℂ w₂ + starRingEnd ℂ (w₁ * starRingEnd ℂ w₂))) /
          (1 + (Complex.normSq ξ : ℂ)) =
        ((4 * (starRingEnd ℂ ξ * F ξ).re * (w₁ * starRingEnd ℂ w₂).re /
          (1 + Complex.normSq ξ) : ℝ) : ℂ) := by
    rw [hre1, hre2]
    have h1c : 1 + (Complex.normSq ξ : ℂ) = ((1 + Complex.normSq ξ : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1c]; push_cast; ring
  rw [hre3, hre1]
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Quadratic form formula for the induced metric along a single tangent direction
$w \in \mathbb{C}$. -/
theorem lineCongruenceInducedMetric_diag (F : ℂ → ℂ) (ξ w : ℂ) :
    lineCongruenceInducedMetric F ξ w w =
      4 / (1 + Complex.normSq ξ) ^ 2 *
        (-lineCongruenceTwist F ξ * Complex.normSq w -
          (lineCongruenceShear F ξ * w ^ 2).im) := by
  have hw_re : (w * star w).re = Complex.normSq w := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [lineCongruenceInducedMetric_eq, hw_re, mul_assoc, ← sq]

private lemma im_sq_le_normSq (z : ℂ) : z.im ^ 2 ≤ Complex.normSq z := by
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg z.re]

/-- When $\lambda^2 - |\sigma|^2 > 0$ and $\lambda > 0$, the induced metric $g_\xi$ is negative
definite. -/
theorem lineCongruenceInducedMetric_neg_definite {F : ℂ → ℂ} {ξ : ℂ}
    (hdef : IsDefiniteLineCongruenceAt F ξ) (hlam : 0 < lineCongruenceTwist F ξ)
    {w : ℂ} (hw : w ≠ 0) :
    lineCongruenceInducedMetric F ξ w w < 0 := by
  rw [lineCongruenceInducedMetric_diag]
  have hpos_pref : 0 < 4 / (1 + Complex.normSq ξ) ^ 2 := by
    positivity [Complex.normSq_nonneg ξ]
  have hw_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hbound :
      (lineCongruenceShear F ξ * w ^ 2).im ^ 2 <
        (lineCongruenceTwist F ξ * Complex.normSq w) ^ 2 := by
    calc
      (lineCongruenceShear F ξ * w ^ 2).im ^ 2
          ≤ Complex.normSq (lineCongruenceShear F ξ * w ^ 2) := im_sq_le_normSq _
      _ = Complex.normSq (lineCongruenceShear F ξ) * Complex.normSq w ^ 2 := by
            simp [map_mul, map_pow]
      _ < lineCongruenceTwist F ξ ^ 2 * Complex.normSq w ^ 2 := by
            have hlt : Complex.normSq (lineCongruenceShear F ξ) < lineCongruenceTwist F ξ ^ 2 := by
              linarith [show lineCongruenceTwist F ξ ^ 2 -
                Complex.normSq (lineCongruenceShear F ξ) > 0 from hdef]
            exact mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hw_pos)
      _ = (lineCongruenceTwist F ξ * Complex.normSq w) ^ 2 := by ring
  have hneg_inner :
      -lineCongruenceTwist F ξ * Complex.normSq w - (lineCongruenceShear F ξ * w ^ 2).im < 0 := by
    nlinarith [mul_pos hlam hw_pos]
  exact mul_neg_of_pos_of_neg hpos_pref hneg_inner

/-- When $\lambda^2 - |\sigma|^2 > 0$ and $\lambda < 0$, the induced metric $g_\xi$ is positive
definite. -/
theorem lineCongruenceInducedMetric_pos_definite {F : ℂ → ℂ} {ξ : ℂ}
    (hdef : IsDefiniteLineCongruenceAt F ξ) (hlam : lineCongruenceTwist F ξ < 0)
    {w : ℂ} (hw : w ≠ 0) :
    0 < lineCongruenceInducedMetric F ξ w w := by
  rw [lineCongruenceInducedMetric_diag]
  have hpos_pref : 0 < 4 / (1 + Complex.normSq ξ) ^ 2 := by
    positivity [Complex.normSq_nonneg ξ]
  have hw_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hbound :
      (lineCongruenceShear F ξ * w ^ 2).im ^ 2 <
        (-lineCongruenceTwist F ξ * Complex.normSq w) ^ 2 := by
    calc
      (lineCongruenceShear F ξ * w ^ 2).im ^ 2
          ≤ Complex.normSq (lineCongruenceShear F ξ * w ^ 2) := im_sq_le_normSq _
      _ = Complex.normSq (lineCongruenceShear F ξ) * Complex.normSq w ^ 2 := by
            simp [map_mul, map_pow]
      _ < lineCongruenceTwist F ξ ^ 2 * Complex.normSq w ^ 2 := by
            have hlt : Complex.normSq (lineCongruenceShear F ξ) < lineCongruenceTwist F ξ ^ 2 := by
              linarith [show lineCongruenceTwist F ξ ^ 2 -
                Complex.normSq (lineCongruenceShear F ξ) > 0 from hdef]
            exact mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hw_pos)
      _ = (-lineCongruenceTwist F ξ * Complex.normSq w) ^ 2 := by ring
  have hpos_inner :
      0 < -lineCongruenceTwist F ξ * Complex.normSq w - (lineCongruenceShear F ξ * w ^ 2).im := by
    nlinarith [mul_pos (neg_pos.mpr hlam) hw_pos]
  exact mul_pos hpos_pref hpos_inner

/-- A Lagrangian graphical line congruence ($\lambda = 0$) with non-vanishing shear ($\sigma \ne 0$)
has Lorentzian induced metric taking both strictly positive and strictly negative values. -/
theorem lineCongruenceInducedMetric_lagrangian_indefinite {F : ℂ → ℂ} {ξ : ℂ}
    (hlag : IsLagrangianLineCongruenceAt F ξ) (hshear : lineCongruenceShear F ξ ≠ 0) :
    (∃ w₁ : ℂ, 0 < lineCongruenceInducedMetric F ξ w₁ w₁) ∧
      (∃ w₂ : ℂ, lineCongruenceInducedMetric F ξ w₂ w₂ < 0) := by
  have hpos_pref : 0 < 4 / (1 + Complex.normSq ξ) ^ 2 := by
    positivity [Complex.normSq_nonneg ξ]
  have hdiag (w : ℂ) :
      lineCongruenceInducedMetric F ξ w w =
        4 / (1 + Complex.normSq ξ) ^ 2 * (-(lineCongruenceShear F ξ * w ^ 2).im) := by
    rw [lineCongruenceInducedMetric_diag, hlag]
    ring
  set σ := lineCongruenceShear F ξ
  have hv1 : (σ * (1 : ℂ) ^ 2).im = σ.im := by simp
  have hv2 : (σ * (1 + Complex.I) ^ 2).im = 2 * σ.re := by
    simp [sq]; ring
  have hv3 : (σ * (1 - Complex.I) ^ 2).im = -2 * σ.re := by
    simp [sq]; ring
  have hv4 : (σ * (1 + 2 * Complex.I) ^ 2).im = -3 * σ.im + 4 * σ.re := by
    simp [sq]; ring
  constructor
  · by_contra hno
    push Not at hno
    have h1 := nonpos_of_mul_nonpos_right (hdiag 1 ▸ hno 1) hpos_pref
    have h2 := nonpos_of_mul_nonpos_right (hdiag (1 + Complex.I) ▸ hno (1 + Complex.I)) hpos_pref
    have h3 := nonpos_of_mul_nonpos_right (hdiag (1 - Complex.I) ▸ hno (1 - Complex.I)) hpos_pref
    have h4 :=
      nonpos_of_mul_nonpos_right (hdiag (1 + 2 * Complex.I) ▸ hno (1 + 2 * Complex.I)) hpos_pref
    rw [hv1] at h1
    rw [hv2] at h2
    rw [hv3] at h3
    rw [hv4] at h4
    apply hshear
    apply Complex.ext <;> simp <;> linarith
  · by_contra hno
    push Not at hno
    have h1 := nonneg_of_mul_nonneg_right (hdiag 1 ▸ hno 1) hpos_pref
    have h2 := nonneg_of_mul_nonneg_right (hdiag (1 + Complex.I) ▸ hno (1 + Complex.I)) hpos_pref
    have h3 := nonneg_of_mul_nonneg_right (hdiag (1 - Complex.I) ▸ hno (1 - Complex.I)) hpos_pref
    have h4 :=
      nonneg_of_mul_nonneg_right (hdiag (1 + 2 * Complex.I) ▸ hno (1 + 2 * Complex.I)) hpos_pref
    rw [hv1] at h1
    rw [hv2] at h2
    rw [hv3] at h3
    rw [hv4] at h4
    apply hshear
    apply Complex.ext <;> simp <;> linarith

/-- A Lagrangian graphical line congruence with vanishing shear ($\lambda = 0, \sigma = 0$) has
identically zero induced metric. -/
theorem lineCongruenceInducedMetric_lagrangian_null {F : ℂ → ℂ} {ξ : ℂ}
    (hlag : IsLagrangianLineCongruenceAt F ξ) (hshear : lineCongruenceShear F ξ = 0)
    (w₁ w₂ : ℂ) :
    lineCongruenceInducedMetric F ξ w₁ w₂ = 0 := by
  rw [lineCongruenceInducedMetric_eq, hlag, hshear]
  simp

/-- A holomorphic graphical line congruence ($\sigma = 0$) with non-vanishing twist
($\lambda \ne 0$) has definite induced metric. -/
theorem lineCongruenceInducedMetric_holomorphic_definite {F : ℂ → ℂ} {ξ : ℂ}
    (hhol : IsHolomorphicLineCongruenceAt F ξ) (hlam : lineCongruenceTwist F ξ ≠ 0) :
    IsDefiniteLineCongruenceAt F ξ := by
  rw [IsDefiniteLineCongruenceAt, hhol]
  simp [sq_pos_iff.mpr hlam]

/-- A holomorphic graphical line congruence with vanishing twist ($\sigma = 0, \lambda = 0$) has
identically zero induced metric. -/
theorem lineCongruenceInducedMetric_holomorphic_null {F : ℂ → ℂ} {ξ : ℂ}
    (hhol : IsHolomorphicLineCongruenceAt F ξ) (hlam : lineCongruenceTwist F ξ = 0)
    (w₁ w₂ : ℂ) :
    lineCongruenceInducedMetric F ξ w₁ w₂ = 0 :=
  lineCongruenceInducedMetric_lagrangian_null hlam hhol w₁ w₂

/-! ### Mean Curvature Component $H^\xi$ and Maximality of Holomorphic Graphs -/

/-- Conformal factor $u(\xi) = \log\bigl(2 / (1 + |\xi|^2)\bigr)$ of the round $2$-sphere metric in
stereographic coordinates. -/
def conformalFactorU (ξ : ℂ) : ℝ :=
  Real.log (2 / (1 + Complex.normSq ξ))

theorem conformalFactorU_def (ξ : ℂ) :
    conformalFactorU ξ = Real.log (2 / (1 + Complex.normSq ξ)) := by rfl

/-- Identity $e^{2 u(\xi)} = 4 / (1 + |\xi|^2)^2$. -/
theorem exp_two_mul_conformalFactorU (ξ : ℂ) :
    Real.exp (2 * conformalFactorU ξ) = 4 / (1 + Complex.normSq ξ) ^ 2 := by
  have hpos : 0 < 2 / (1 + Complex.normSq ξ) := by positivity [Complex.normSq_nonneg ξ]
  have hne : 1 + Complex.normSq ξ ≠ 0 := by positivity [Complex.normSq_nonneg ξ]
  rw [conformalFactorU, two_mul, Real.exp_add, Real.exp_log hpos]
  field_simp [hne]; ring

/-- The $\xi$-component $H^\xi$ of the normal mean curvature vector of a graphical line congruence
$\eta = F(\xi)$ in $(\mathbb{L}, \mathbb{G})$:
$$H^\xi = \frac{2 e^{-2u}}{\sqrt{|\lambda^2 - |\sigma|^2|}}\left(
i e^{-2u}\partial\left(\frac{\bar{\sigma} e^{2u}}{\sqrt{|\lambda^2 - |\sigma|^2|}}\right) -
\bar{\partial}\left(\frac{\lambda}{\sqrt{|\lambda^2 - |\sigma|^2|}}\right)\right).$$ -/
def lineCongruenceMeanCurvXi (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  let denom : ℂ → ℝ := fun z ↦
    Real.sqrt |lineCongruenceTwist F z ^ 2 - Complex.normSq (lineCongruenceShear F z)|
  let e2u : ℂ → ℝ := fun z ↦ Real.exp (2 * conformalFactorU z)
  let eNeg2u : ℝ := Real.exp (-2 * conformalFactorU ξ)
  ((2 * eNeg2u / denom ξ : ℝ) : ℂ) *
    (Complex.I * (eNeg2u : ℂ) *
        wirtingerDeriv
          (fun z ↦ star (lineCongruenceShear F z) * (e2u z : ℂ) / (denom z : ℂ)) ξ -
      wirtingerConjDeriv (fun z ↦ (lineCongruenceTwist F z : ℂ) / (denom z : ℂ)) ξ)

theorem lineCongruenceMeanCurvXi_def (F : ℂ → ℂ) (ξ : ℂ) :
    lineCongruenceMeanCurvXi F ξ =
      let denom : ℂ → ℝ := fun z ↦
        Real.sqrt |lineCongruenceTwist F z ^ 2 - Complex.normSq (lineCongruenceShear F z)|
      let e2u : ℂ → ℝ := fun z ↦ Real.exp (2 * conformalFactorU z)
      let eNeg2u : ℝ := Real.exp (-2 * conformalFactorU ξ)
      ((2 * eNeg2u / denom ξ : ℝ) : ℂ) *
        (Complex.I * (eNeg2u : ℂ) *
            wirtingerDeriv
              (fun z ↦ star (lineCongruenceShear F z) * (e2u z : ℂ) / (denom z : ℂ)) ξ -
          wirtingerConjDeriv (fun z ↦ (lineCongruenceTwist F z : ℂ) / (denom z : ℂ)) ξ) := by rfl

/-- Every non-degenerate holomorphic graphical line congruence ($\sigma = 0$ on a neighborhood of
$\xi$ and $\lambda(\xi) \ne 0$) has vanishing normal mean curvature $H^\xi = 0$. -/
theorem lineCongruenceMeanCurvXi_eq_zero_of_eventually_holomorphic {F : ℂ → ℂ} {ξ : ℂ}
    (hshear : lineCongruenceShear F =ᶠ[nhds ξ] 0)
    (htwist : lineCongruenceTwist F ξ ≠ 0)
    (hcont : ContinuousAt (lineCongruenceTwist F) ξ) :
    lineCongruenceMeanCurvXi F ξ = 0 := by
  dsimp only [lineCongruenceMeanCurvXi]
  have hterm1 :
      (fun z ↦
          star (lineCongruenceShear F z) * (Real.exp (2 * conformalFactorU z) : ℂ) /
            (Real.sqrt
              |lineCongruenceTwist F z ^ 2 -
                Complex.normSq (lineCongruenceShear F z)| : ℂ)) =ᶠ[nhds ξ]
        fun _ ↦ (0 : ℂ) := by
    filter_upwards [hshear] with z hz
    simp [hz]
  have hd1 :
      wirtingerDeriv
        (fun z ↦
          star (lineCongruenceShear F z) * (Real.exp (2 * conformalFactorU z) : ℂ) /
            (Real.sqrt
              |lineCongruenceTwist F z ^ 2 -
                Complex.normSq (lineCongruenceShear F z)| : ℂ)) ξ = 0 := by
    rw [wirtingerDeriv_congr hterm1, wirtingerDeriv_const]
  have hd2 :
      wirtingerConjDeriv
        (fun z ↦
          (lineCongruenceTwist F z : ℂ) /
            (Real.sqrt
              |lineCongruenceTwist F z ^ 2 - Complex.normSq (lineCongruenceShear F z)| : ℂ)) ξ =
        0 := by
    rcases lt_or_gt_of_ne htwist with hneg | hpos
    · have hev :
          (fun z ↦
              (lineCongruenceTwist F z : ℂ) /
                (Real.sqrt
                  |lineCongruenceTwist F z ^ 2 -
                    Complex.normSq (lineCongruenceShear F z)| : ℂ)) =ᶠ[nhds ξ]
            fun _ ↦ (-1 : ℂ) := by
        filter_upwards [hshear, hcont.eventually (gt_mem_nhds hneg)] with z hsz hlz
        have habs : |lineCongruenceTwist F z ^ 2 - Complex.normSq (lineCongruenceShear F z)| =
            (-lineCongruenceTwist F z) ^ 2 := by
          rw [hsz, Pi.zero_apply, map_zero, sub_zero, abs_of_nonneg (sq_nonneg _)]
          ring
        have hsqrt :
            Real.sqrt |lineCongruenceTwist F z ^ 2 - Complex.normSq (lineCongruenceShear F z)| =
              -lineCongruenceTwist F z := by
          rw [habs, Real.sqrt_sq (by linarith)]
        rw [hsqrt]
        have hlz_ne : (lineCongruenceTwist F z : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_lt hlz)
        push_cast
        field_simp [hlz_ne]
      rw [wirtingerConjDeriv_congr hev, wirtingerConjDeriv_const]
    · have hev :
          (fun z ↦
              (lineCongruenceTwist F z : ℂ) /
                (Real.sqrt
                  |lineCongruenceTwist F z ^ 2 -
                    Complex.normSq (lineCongruenceShear F z)| : ℂ)) =ᶠ[nhds ξ]
            fun _ ↦ (1 : ℂ) := by
        filter_upwards [hshear, hcont.eventually (lt_mem_nhds hpos)] with z hsz hlz
        have habs : |lineCongruenceTwist F z ^ 2 - Complex.normSq (lineCongruenceShear F z)| =
            lineCongruenceTwist F z ^ 2 := by
          rw [hsz, Pi.zero_apply, map_zero, sub_zero, abs_of_nonneg (sq_nonneg _)]
        have hsqrt :
            Real.sqrt |lineCongruenceTwist F z ^ 2 - Complex.normSq (lineCongruenceShear F z)| =
              lineCongruenceTwist F z := by
          rw [habs, Real.sqrt_sq hlz.le]
        rw [hsqrt]
        have hlz_ne : (lineCongruenceTwist F z : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt hlz)
        field_simp [hlz_ne]
      rw [wirtingerConjDeriv_congr hev, wirtingerConjDeriv_const]
  rw [hd1, hd2]
  ring

/-! ### Rotationally Symmetric and Purely Twisting Line Congruences -/

/-- Rotationally symmetric line congruence parametrized in colatitude–azimuthal coordinates
$(\theta, \phi)$ by $(\theta, \phi) \mapsto (\tan(\theta/2) e^{i\phi}, G(\theta) e^{i\phi})$. -/
def rotSymmLineCongruence (G : ℝ → ℂ) (θ φ : ℝ) : OrientedLine3 :=
  OrientedLine3.ofHolomorphicCoords
    (Real.tan (θ / 2) * Complex.exp (φ * Complex.I))
    (G θ * Complex.exp (φ * Complex.I))

/-- Profile function $G(\theta) = \frac{i\sqrt{\psi(\theta)}}{\cos^2(\theta/2)}$ of a purely
twisting rotationally symmetric line congruence. -/
def purelyTwistingProfile (ψ : ℝ → ℝ) (θ : ℝ) : ℂ :=
  Complex.I * Real.sqrt (ψ θ) / (Real.cos (θ / 2)) ^ 2

theorem purelyTwistingProfile_def (ψ : ℝ → ℝ) (θ : ℝ) :
    purelyTwistingProfile ψ θ = Complex.I * Real.sqrt (ψ θ) / (Real.cos (θ / 2)) ^ 2 := by rfl

/-- Purely twisting rotationally symmetric line congruence determined by the real profile
function $\psi(\theta)$. -/
def purelyTwistingLineCongruence (ψ : ℝ → ℝ) (θ φ : ℝ) : OrientedLine3 :=
  rotSymmLineCongruence (purelyTwistingProfile ψ) θ φ

private lemma normSq_exp_ofReal_mul_I (φ : ℝ) :
    Complex.normSq (Complex.exp (φ * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Perpendicular distance-squared identity $\|p(\theta, \phi)\|^2 = 4\psi(\theta)$ for a purely
twisting line congruence. -/
theorem norm_sq_basePoint_purelyTwistingLineCongruence {ψ : ℝ → ℝ} {θ φ : ℝ}
    (hθ : Real.cos (θ / 2) ≠ 0) (hψ : 0 ≤ ψ θ) :
    ‖(purelyTwistingLineCongruence ψ θ φ).basePoint‖ ^ 2 = 4 * ψ θ := by
  rw [purelyTwistingLineCongruence, rotSymmLineCongruence,
    OrientedLine3.norm_sq_basePoint_ofHolomorphicCoords]
  simp only [map_mul, normSq_exp_ofReal_mul_I, mul_one, Complex.normSq_ofReal, ← sq]
  have hsec : 1 + Real.tan (θ / 2) ^ 2 = 1 / Real.cos (θ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    field_simp [hθ]
    linarith
  have hprof :
      Complex.normSq (purelyTwistingProfile ψ θ) = ψ θ / Real.cos (θ / 2) ^ 4 := by
    simp only [purelyTwistingProfile, map_div₀, map_mul, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal, ← sq, map_pow, Real.sq_sqrt hψ]
    ring
  rw [hsec, hprof]
  field_simp [hθ]

/-- Polar formula for the twist
$\lambda(\theta) = \frac{\psi'(\theta) + 2\cot\theta\,\psi(\theta)}{2\sqrt{\psi(\theta)}}$
of a purely twisting line congruence. -/
def purelyTwistingTwist (ψ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (deriv ψ θ + 2 * (Real.cos θ / Real.sin θ) * ψ θ) / (2 * Real.sqrt (ψ θ))

theorem purelyTwistingTwist_def (ψ : ℝ → ℝ) (θ : ℝ) :
    purelyTwistingTwist ψ θ =
      (deriv ψ θ + 2 * (Real.cos θ / Real.sin θ) * ψ θ) / (2 * Real.sqrt (ψ θ)) := by rfl

/-- Polar formula for the complex shear
$\sigma(\theta, \phi) = i\frac{\psi'(\theta) - 2\cot\theta\,\psi(\theta)}{2\sqrt{\psi(\theta)}}
e^{-2i\phi}$ of a purely twisting line congruence. -/
def purelyTwistingShear (ψ : ℝ → ℝ) (θ φ : ℝ) : ℂ :=
  Complex.I * ((deriv ψ θ - 2 * (Real.cos θ / Real.sin θ) * ψ θ) / (2 * Real.sqrt (ψ θ))) *
    Complex.exp (-2 * φ * Complex.I)

theorem purelyTwistingShear_def (ψ : ℝ → ℝ) (θ φ : ℝ) :
    purelyTwistingShear ψ θ φ =
      Complex.I * ((deriv ψ θ - 2 * (Real.cos θ / Real.sin θ) * ψ θ) / (2 * Real.sqrt (ψ θ))) *
        Complex.exp (-2 * φ * Complex.I) := by rfl

/-- Determinant identity $\lambda^2 - |\sigma|^2 = 2\cot\theta\,\psi'(\theta)$ for a purely
twisting congruence with $\psi(\theta) > 0$. -/
theorem purelyTwistingTwist_sq_sub_normSq_shear {ψ : ℝ → ℝ} {θ φ : ℝ} (hψ : 0 < ψ θ) :
    purelyTwistingTwist ψ θ ^ 2 - Complex.normSq (purelyTwistingShear ψ θ φ) =
      2 * (Real.cos θ / Real.sin θ) * deriv ψ θ := by
  have hexp_eq : (-2 * φ : ℂ) * Complex.I = ((-2 * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hshear_norm :
      Complex.normSq (purelyTwistingShear ψ θ φ) =
        ((deriv ψ θ - 2 * (Real.cos θ / Real.sin θ) * ψ θ) / (2 * Real.sqrt (ψ θ))) ^ 2 := by
    rw [purelyTwistingShear, hexp_eq]
    simp only [map_mul, Complex.normSq_I, one_mul, normSq_exp_ofReal_mul_I, mul_one]
    norm_cast; rw [Complex.normSq_ofReal, sq]
  rw [hshear_norm, purelyTwistingTwist]
  have hsq : Real.sqrt (ψ θ) ^ 2 = ψ θ := Real.sq_sqrt hψ.le
  have hrt_ne : Real.sqrt (ψ θ) ≠ 0 := (Real.sqrt_pos.mpr hψ).ne'
  field_simp [hrt_ne]; rw [hsq]; ring

/-- Cartesian stereographic graph function $F(\xi) = G(2\arctan\|\xi\|)\,\frac{\xi}{\|\xi\|}$
associated to a rotationally symmetric profile $G \colon (0, \pi) \to \mathbb{C}$. -/
def rotSymmGraphFn (G : ℝ → ℂ) (ξ : ℂ) : ℂ :=
  G (2 * Real.arctan ‖ξ‖) * (ξ / (‖ξ‖ : ℂ))

theorem rotSymmGraphFn_def (G : ℝ → ℂ) (ξ : ℂ) :
    rotSymmGraphFn G ξ = G (2 * Real.arctan ‖ξ‖) * (ξ / (‖ξ‖ : ℂ)) := by rfl

private lemma norm_tan_half_mul_exp {θ φ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ‖Real.tan (θ / 2) * Complex.exp (φ * Complex.I)‖ = Real.tan (θ / 2) := by
  have htan_pos : 0 < Real.tan (θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htan_pos.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma two_mul_arctan_norm_tan_half {θ φ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    2 * Real.arctan ‖Real.tan (θ / 2) * Complex.exp (φ * Complex.I)‖ = θ := by
  have hpi := Real.pi_pos
  rw [norm_tan_half_mul_exp hθ,
    Real.arctan_tan (by linarith [hθ.1, hpi]) (by linarith [hθ.2, hpi])]
  ring

private lemma hasDerivAt_real_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have heq : (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) = Real.sqrt := by
    ext t
    exact (Real.sqrt_eq_rpow t).symm
  rw [heq] at h1
  convert h1 using 1
  rw [Real.sqrt_eq_rpow]
  have hpow : x ^ ((1 : ℝ) / 2) * x ^ ((1 / 2 : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add hx]
    norm_num
  have hx_ne : x ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp [hx_ne]
  linarith

private lemma hasFDerivAt_norm_complex {ξ : ℂ} (hξ : ξ ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ ‖z‖)
      ((ξ.re / ‖ξ‖) • Complex.reCLM + (ξ.im / ‖ξ‖) • Complex.imCLM) ξ := by
  have hnorm_eq : (fun z : ℂ ↦ ‖z‖) = fun z : ℂ ↦ Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    ext z
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  rw [hnorm_eq]
  have hsq :
      HasFDerivAt (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2)
        ((2 * ξ.re) • Complex.reCLM + (2 * ξ.im) • Complex.imCLM) ξ := by
    have h1 : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2) ((2 * ξ.re) • Complex.reCLM) ξ := by
      have hc := HasDerivAt.comp_hasFDerivAt ξ (hasDerivAt_pow 2 ξ.re) Complex.reCLM.hasFDerivAt
      have heq1 : ((2 : ℝ) * ξ.re ^ (2 - 1)) • Complex.reCLM = (2 * ξ.re) • Complex.reCLM := by
        ext w
        simp
      exact heq1 ▸ hc
    have h2 : HasFDerivAt (fun z : ℂ ↦ z.im ^ 2) ((2 * ξ.im) • Complex.imCLM) ξ := by
      have hc := HasDerivAt.comp_hasFDerivAt ξ (hasDerivAt_pow 2 ξ.im) Complex.imCLM.hasFDerivAt
      have heq2 : ((2 : ℝ) * ξ.im ^ (2 - 1)) • Complex.imCLM = (2 * ξ.im) • Complex.imCLM := by
        ext w
        simp
      exact heq2 ▸ hc
    exact h1.add h2
  have hpos : 0 < ξ.re ^ 2 + ξ.im ^ 2 := by
    by_contra hle
    push Not at hle
    apply hξ
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg ξ.re, sq_nonneg ξ.im]
  have hsqrt :
      HasFDerivAt (fun z : ℂ ↦ Real.sqrt (z.re ^ 2 + z.im ^ 2))
        ((1 / (2 * Real.sqrt (ξ.re ^ 2 + ξ.im ^ 2))) •
          ((2 * ξ.re) • Complex.reCLM + (2 * ξ.im) • Complex.imCLM)) ξ :=
    (hasDerivAt_real_sqrt hpos).comp_hasFDerivAt ξ hsq
  have hrt : Real.sqrt (ξ.re ^ 2 + ξ.im ^ 2) = ‖ξ‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  rw [hrt] at hsqrt
  convert hsqrt using 1
  ext w
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  have hn_ne : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  field_simp [hn_ne]

private lemma wirtinger_rotSymmGraphFn {G : ℝ → ℂ} {θ : ℝ} (φ : ℝ)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hG : DifferentiableAt ℝ G θ) :
    wirtingerDeriv (rotSymmGraphFn G) (Real.tan (θ / 2) * Complex.exp (φ * Complex.I)) =
      (Real.cos (θ / 2) ^ 2 : ℂ) * deriv G θ + G θ / (2 * (Real.tan (θ / 2) : ℂ)) ∧
    wirtingerConjDeriv (rotSymmGraphFn G) (Real.tan (θ / 2) * Complex.exp (φ * Complex.I)) =
      ((Real.cos (θ / 2) ^ 2 : ℂ) * deriv G θ - G θ / (2 * (Real.tan (θ / 2) : ℂ))) *
        Complex.exp (2 * φ * Complex.I) := by
  set ξ : ℂ := Real.tan (θ / 2) * Complex.exp (φ * Complex.I)
  have hpi := Real.pi_pos
  have htan_pos : 0 < Real.tan (θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])
  have hcos_ne : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hpi], by linarith [hθ.2, hpi]⟩).ne'
  have hnorm_ξ : ‖ξ‖ = Real.tan (θ / 2) := norm_tan_half_mul_exp hθ
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_ξ
    linarith
  have hΘ_eq : 2 * Real.arctan ‖ξ‖ = θ := two_mul_arctan_norm_tan_half hθ
  have hexp_eq : ξ / (‖ξ‖ : ℂ) = Complex.exp (φ * Complex.I) := by
    rw [hnorm_ξ]
    have htan_c : (Real.tan (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htan_pos.ne'
    dsimp only [ξ]
    field_simp [htan_c]
  set Lnorm : ℂ →L[ℝ] ℝ := (ξ.re / ‖ξ‖) • Complex.reCLM + (ξ.im / ‖ξ‖) • Complex.imCLM
  have hfnorm : HasFDerivAt (fun z : ℂ ↦ ‖z‖) Lnorm ξ := hasFDerivAt_norm_complex hξ_ne
  have harctan : HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan t) (2 * (1 / (1 + ‖ξ‖ ^ 2))) ‖ξ‖ :=
    (Real.hasDerivAt_arctan ‖ξ‖).const_mul 2
  have hfΘ : HasFDerivAt (fun z : ℂ ↦ 2 * Real.arctan ‖z‖)
      ((2 * (1 / (1 + ‖ξ‖ ^ 2))) • Lnorm) ξ :=
    harctan.comp_hasFDerivAt ξ hfnorm
  have hfA : HasFDerivAt (fun z : ℂ ↦ G (2 * Real.arctan ‖z‖))
      (((2 * (1 / (1 + ‖ξ‖ ^ 2))) • Lnorm).smulRight (deriv G θ)) ξ := by
    have hG' : HasDerivAt G (deriv G θ) (2 * Real.arctan ‖ξ‖) := by
      rw [hΘ_eq]
      exact hG.hasDerivAt
    have hcomp := hG'.hasFDerivAt.comp ξ hfΘ
    have heq_d :
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv G θ)).comp
            ((2 * (1 / (1 + ‖ξ‖ ^ 2))) • Lnorm) =
          (((2 * (1 / (1 + ‖ξ‖ ^ 2))) • Lnorm).smulRight (deriv G θ)) := by
      ext w; simp; ring
    exact heq_d ▸ hcomp
  have hfnormC : HasFDerivAt (fun z : ℂ ↦ (‖z‖ : ℂ))
      (Complex.ofRealCLM.comp Lnorm) ξ :=
    Complex.ofRealCLM.hasFDerivAt.comp ξ hfnorm
  have hfB : HasFDerivAt (fun z : ℂ ↦ z / (‖z‖ : ℂ))
      (((‖ξ‖ : ℂ) ^ 2)⁻¹ •
        (((‖ξ‖ : ℂ) • ContinuousLinearMap.id ℝ ℂ) -
          (ξ • (Complex.ofRealCLM.comp Lnorm)))) ξ := by
    have hn_c : (‖ξ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by rw [hnorm_ξ]; exact htan_pos.ne')
    have hid : HasFDerivAt (fun z : ℂ ↦ z) (ContinuousLinearMap.id ℝ ℂ) ξ :=
      (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    have hinv : HasFDerivAt (fun z : ℂ ↦ ((‖z‖ : ℂ))⁻¹)
        ((-((‖ξ‖ : ℂ) ^ 2)⁻¹) • (Complex.ofRealCLM.comp Lnorm)) ξ := by
      change HasFDerivAt ((fun w : ℂ ↦ w⁻¹) ∘ fun z : ℂ ↦ (‖z‖ : ℂ))
        ((-((‖ξ‖ : ℂ) ^ 2)⁻¹) • (Complex.ofRealCLM.comp Lnorm)) ξ
      exact (hasDerivAt_inv hn_c).comp_hasFDerivAt ξ hfnormC
    have hmul := hid.mul hinv
    have heq_f : (fun z : ℂ ↦ z) * (fun z : ℂ ↦ ((‖z‖ : ℂ))⁻¹) = fun z : ℂ ↦ z / (‖z‖ : ℂ) := by
      ext z; simp [div_eq_mul_inv]
    have heq_d :
        ξ • (-((‖ξ‖ : ℂ) ^ 2)⁻¹) • (Complex.ofRealCLM.comp Lnorm) +
            ((‖ξ‖ : ℂ))⁻¹ • ContinuousLinearMap.id ℝ ℂ =
          ((‖ξ‖ : ℂ) ^ 2)⁻¹ •
            (((‖ξ‖ : ℂ) • ContinuousLinearMap.id ℝ ℂ) -
              (ξ • (Complex.ofRealCLM.comp Lnorm))) := by
      ext w
      simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      field_simp [hn_c]
      ring
    rwa [heq_f, heq_d] at hmul
  have hfProd : HasFDerivAt (rotSymmGraphFn G)
      (G (2 * Real.arctan ‖ξ‖) •
          (((‖ξ‖ : ℂ) ^ 2)⁻¹ •
            (((‖ξ‖ : ℂ) • ContinuousLinearMap.id ℝ ℂ) -
              (ξ • (Complex.ofRealCLM.comp Lnorm)))) +
        (ξ / (‖ξ‖ : ℂ)) • (((2 * (1 / (1 + ‖ξ‖ ^ 2))) • Lnorm).smulRight (deriv G θ))) ξ :=
    hfA.mul hfB
  have hL1 : Lnorm 1 = Real.cos φ := by
    have hexp_c :
        Complex.exp (φ * Complex.I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hre : ξ.re = Real.tan (θ / 2) * Real.cos φ := by
      dsimp only [ξ]
      rw [hexp_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simp only [Lnorm, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.one_re, Complex.one_im, smul_eq_mul, mul_one, mul_zero, add_zero, hnorm_ξ, hre]
    field_simp [htan_pos.ne']
  have hLI : Lnorm Complex.I = Real.sin φ := by
    have hexp_c :
        Complex.exp (φ * Complex.I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have him : ξ.im = Real.tan (θ / 2) * Real.sin φ := by
      dsimp only [ξ]
      rw [hexp_c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simp only [Lnorm, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, mul_one, zero_add, hnorm_ξ, him]
    field_simp [htan_pos.ne']
  have hsec2 : 2 * (1 / (1 + ‖ξ‖ ^ 2)) = 2 * Real.cos (θ / 2) ^ 2 := by
    rw [hnorm_ξ, Real.tan_eq_sin_div_cos]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    have hdenom_ne : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 ≠ 0 := by linarith
    field_simp [hcos_ne, hdenom_ne]
    linarith
  have hexp_euler_pos : (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I =
      Complex.exp (φ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_euler_neg : (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I =
      Complex.exp (-φ * Complex.I) := by
    have h1 : Complex.exp ((-φ : ℝ) * Complex.I) =
        (Real.cos (-φ) : ℂ) + (Real.sin (-φ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_neg] at h1
    linear_combination -h1
  have hexp_mul_neg : Complex.exp (φ * Complex.I) * Complex.exp (-φ * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hexp_sq : Complex.exp (φ * Complex.I) * Complex.exp (φ * Complex.I) =
      Complex.exp (2 * φ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have htan_c : (Real.tan (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htan_pos.ne'
  have hderiv1 :
      fderiv ℝ (rotSymmGraphFn G) ξ 1 =
        G θ * (((Real.tan (θ / 2) : ℂ) - ξ * (Real.cos φ : ℂ)) / (Real.tan (θ / 2) : ℂ) ^ 2) +
          Complex.exp (φ * Complex.I) *
            (((2 * Real.cos (θ / 2) ^ 2 * Real.cos φ : ℝ) : ℂ) * deriv G θ) := by
    rw [hfProd.fderiv, hΘ_eq, hexp_eq, hsec2, hnorm_ξ]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, hL1, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow, div_eq_inv_mul]
    ring
  have hderivI :
      fderiv ℝ (rotSymmGraphFn G) ξ Complex.I =
        G θ *
            (((Real.tan (θ / 2) : ℂ) * Complex.I - ξ * (Real.sin φ : ℂ)) /
              (Real.tan (θ / 2) : ℂ) ^ 2) +
          Complex.exp (φ * Complex.I) *
            (((2 * Real.cos (θ / 2) ^ 2 * Real.sin φ : ℝ) : ℂ) * deriv G θ) := by
    rw [hfProd.fderiv, hΘ_eq, hexp_eq, hsec2, hnorm_ξ]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, hLI, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow, div_eq_inv_mul]
  constructor
  · rw [wirtingerDeriv, hderiv1, hderivI]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (1 / 2 : ℂ) *
          (G θ * (((Real.tan (θ / 2) : ℂ) - ξ * (Real.cos φ : ℂ)) / (Real.tan (θ / 2) : ℂ) ^ 2) +
            Complex.exp (φ * Complex.I) *
              (((2 * Real.cos (θ / 2) ^ 2 * Real.cos φ : ℝ) : ℂ) * deriv G θ) -
          Complex.I *
            (G θ *
                (((Real.tan (θ / 2) : ℂ) * Complex.I - ξ * (Real.sin φ : ℂ)) /
                  (Real.tan (θ / 2) : ℂ) ^ 2) +
              Complex.exp (φ * Complex.I) *
                (((2 * Real.cos (θ / 2) ^ 2 * Real.sin φ : ℝ) : ℂ) * deriv G θ)))
        = G θ *
              ((1 - Complex.I ^ 2) * (Real.tan (θ / 2) : ℂ) -
                ξ * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I)) /
              (2 * (Real.tan (θ / 2) : ℂ) ^ 2) +
            (Real.cos (θ / 2) ^ 2 : ℂ) * deriv G θ *
              (Complex.exp (φ * Complex.I) *
                ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I)) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
            field_simp [htan_c]
            ring
      _ = (Real.cos (θ / 2) ^ 2 : ℂ) * deriv G θ + G θ / (2 * (Real.tan (θ / 2) : ℂ)) := by
            rw [hI2, hexp_euler_neg]
            dsimp only [ξ]
            rw [mul_assoc (Real.tan (θ / 2) : ℂ), hexp_mul_neg]
            field_simp [htan_c]
            ring
  · rw [wirtingerConjDeriv, hderiv1, hderivI]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (1 / 2 : ℂ) *
          (G θ * (((Real.tan (θ / 2) : ℂ) - ξ * (Real.cos φ : ℂ)) / (Real.tan (θ / 2) : ℂ) ^ 2) +
            Complex.exp (φ * Complex.I) *
              (((2 * Real.cos (θ / 2) ^ 2 * Real.cos φ : ℝ) : ℂ) * deriv G θ) +
          Complex.I *
            (G θ *
                (((Real.tan (θ / 2) : ℂ) * Complex.I - ξ * (Real.sin φ : ℂ)) /
                  (Real.tan (θ / 2) : ℂ) ^ 2) +
              Complex.exp (φ * Complex.I) *
                (((2 * Real.cos (θ / 2) ^ 2 * Real.sin φ : ℝ) : ℂ) * deriv G θ)))
        = G θ *
              ((1 + Complex.I ^ 2) * (Real.tan (θ / 2) : ℂ) -
                ξ * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I)) /
              (2 * (Real.tan (θ / 2) : ℂ) ^ 2) +
            (Real.cos (θ / 2) ^ 2 : ℂ) * deriv G θ *
              (Complex.exp (φ * Complex.I) *
                ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I)) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
            field_simp [htan_c]
            ring
      _ = ((Real.cos (θ / 2) ^ 2 : ℂ) * deriv G θ - G θ / (2 * (Real.tan (θ / 2) : ℂ))) *
            Complex.exp (2 * φ * Complex.I) := by
            rw [hI2, hexp_euler_pos]
            dsimp only [ξ]
            rw [mul_assoc (Real.tan (θ / 2) : ℂ), hexp_sq]
            field_simp [htan_c]
            ring

private lemma hasDerivAt_purelyTwistingProfile {ψ : ℝ → ℝ} {θ : ℝ}
    (hθ : Real.cos (θ / 2) ≠ 0) (hψ_pos : 0 < ψ θ) (hψ_diff : DifferentiableAt ℝ ψ θ) :
    HasDerivAt (purelyTwistingProfile ψ)
      (Complex.I *
          ((deriv ψ θ / (2 * Real.sqrt (ψ θ)) * Real.cos (θ / 2) ^ 2 +
            Real.sqrt (ψ θ) * Real.sin (θ / 2) * Real.cos (θ / 2)) /
            Real.cos (θ / 2) ^ 4)) θ := by
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (ψ t)) (deriv ψ θ / (2 * Real.sqrt (ψ θ))) θ := by
    change HasDerivAt (Real.sqrt ∘ ψ) (deriv ψ θ / (2 * Real.sqrt (ψ θ))) θ
    have heq_d : deriv ψ θ / (2 * Real.sqrt (ψ θ)) = (1 / (2 * Real.sqrt (ψ θ))) * deriv ψ θ := by
      ring
    rw [heq_d]
    exact (hasDerivAt_real_sqrt hψ_pos).comp θ hψ_diff.hasDerivAt
  have hnum :
      HasDerivAt (fun t : ℝ ↦ Complex.I * (Real.sqrt (ψ t) : ℂ))
        (Complex.I * ((deriv ψ θ / (2 * Real.sqrt (ψ θ)) : ℝ) : ℂ)) θ :=
    hsqrt.ofReal_comp.const_mul Complex.I
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ := by
    change HasDerivAt (Real.cos ∘ fun t : ℝ ↦ t / 2) (-Real.sin (θ / 2) * (1 / 2)) θ
    exact (Real.hasDerivAt_cos (θ / 2)).comp θ hhalf
  have hden :
      HasDerivAt (fun t : ℝ ↦ ((Real.cos (t / 2) : ℂ) ^ 2))
        (2 * (Real.cos (θ / 2) : ℂ) * ((-Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ)) θ := by
    have hpow :
        HasDerivAt ((fun z : ℂ ↦ z ^ 2) ∘ fun t : ℝ ↦ (Real.cos (t / 2) : ℂ))
          ((2 : ℂ) * (Real.cos (θ / 2) : ℂ) ^ (2 - 1) *
            ((-Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ)) θ :=
      (hasDerivAt_pow 2 (Real.cos (θ / 2) : ℂ)).comp θ hcos.ofReal_comp
    have heq_den :
        ((2 : ℂ) * (Real.cos (θ / 2) : ℂ) ^ (2 - 1) *
          ((-Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ)) =
        (2 * (Real.cos (θ / 2) : ℂ) * ((-Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ)) := by
      norm_num
    exact heq_den ▸ hpow
  have hden_ne : (Real.cos (θ / 2) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hθ)
  have hdiv :
      HasDerivAt (purelyTwistingProfile ψ)
        ((Complex.I * ((deriv ψ θ / (2 * Real.sqrt (ψ θ)) : ℝ) : ℂ) *
            (Real.cos (θ / 2) : ℂ) ^ 2 -
          Complex.I * (Real.sqrt (ψ θ) : ℂ) *
            (2 * (Real.cos (θ / 2) : ℂ) * ((-Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ))) /
          ((Real.cos (θ / 2) : ℂ) ^ 2) ^ 2) θ :=
    hnum.fun_div hden hden_ne
  convert hdiv using 1
  simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_neg]
  field_simp [Complex.ofReal_ne_zero.mpr hθ]
  ring

/-- Polar-to-Cartesian bridge for the twist of a purely twisting graphical line congruence. -/
theorem lineCongruenceTwist_rotSymmGraphFn_purelyTwisting {ψ : ℝ → ℝ} {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hψ_pos : 0 < ψ θ) (hψ_diff : DifferentiableAt ℝ ψ θ) :
    lineCongruenceTwist (rotSymmGraphFn (purelyTwistingProfile ψ))
        (Real.tan (θ / 2) * Complex.exp (φ * Complex.I)) =
      purelyTwistingTwist ψ θ := by
  set ξ : ℂ := Real.tan (θ / 2) * Complex.exp (φ * Complex.I)
  have hpi := Real.pi_pos
  have hcos_ne : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hpi], by linarith [hθ.2, hpi]⟩).ne'
  have hsin_half_ne : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1, hpi], by linarith [hθ.2, hpi]⟩).ne'
  have hG_deriv := hasDerivAt_purelyTwistingProfile hcos_ne hψ_pos hψ_diff
  have hw := (wirtinger_rotSymmGraphFn φ hθ hG_deriv.differentiableAt).1
  have hF_val :
      rotSymmGraphFn (purelyTwistingProfile ψ) ξ =
        purelyTwistingProfile ψ θ * Complex.exp (φ * Complex.I) := by
    have htan_pos : 0 < Real.tan (θ / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [rotSymmGraphFn, two_mul_arctan_norm_tan_half hθ, norm_tan_half_mul_exp hθ]
    have htan_c : (Real.tan (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htan_pos.ne'
    dsimp only [ξ]; field_simp [htan_c]
  have hnormSq_ξ : Complex.normSq ξ = Real.tan (θ / 2) ^ 2 := by
    simp only [ξ, map_mul, normSq_exp_ofReal_mul_I, mul_one, Complex.normSq_ofReal, ← sq]
  have hstar_mul :
      2 * star ξ * rotSymmGraphFn (purelyTwistingProfile ψ) ξ =
        2 * (Real.tan (θ / 2) : ℂ) * purelyTwistingProfile ψ θ := by
    rw [hF_val]
    have hcu : starRingEnd ℂ (Complex.exp (φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
      rw [mul_comm, Complex.mul_conj, normSq_exp_ofReal_mul_I, Complex.ofReal_one]
    simp only [ξ, map_mul, Complex.star_def, Complex.conj_ofReal]
    calc
      2 * ((Real.tan (θ / 2) : ℂ) * starRingEnd ℂ (Complex.exp (φ * Complex.I))) *
          (purelyTwistingProfile ψ θ * Complex.exp (φ * Complex.I))
        = 2 * (Real.tan (θ / 2) : ℂ) * purelyTwistingProfile ψ θ *
            (starRingEnd ℂ (Complex.exp (φ * Complex.I)) * Complex.exp (φ * Complex.I)) := by ring
      _ = 2 * (Real.tan (θ / 2) : ℂ) * purelyTwistingProfile ψ θ := by rw [hcu, mul_one]
  have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hcos_double : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (θ / 2)
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsc_half : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hrho :
      lineCongruenceRho (rotSymmGraphFn (purelyTwistingProfile ψ)) ξ =
        Complex.I * (purelyTwistingTwist ψ θ : ℂ) := by
    rw [lineCongruenceRho, hw, hG_deriv.deriv, hstar_mul, hnormSq_ξ]
    simp only [purelyTwistingProfile, purelyTwistingTwist, Real.tan_eq_sin_div_cos,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, Complex.ofReal_sub, hsin_double, hcos_double]
    have hcos_c : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
    have hsin_c : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_half_ne
    have hrt_c : (Real.sqrt (ψ θ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hψ_pos).ne'
    have hsc_c : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast hsc_half
    have hsq_c : (Real.sqrt (ψ θ) : ℂ) ^ 2 = (ψ θ : ℂ) := by exact_mod_cast Real.sq_sqrt hψ_pos.le
    field_simp [hcos_c, hsin_c, hrt_c]; rw [hsq_c]
    linear_combination
      (3 * (Real.sin (θ / 2) : ℂ) ^ 2 - (Real.cos (θ / 2) : ℂ) ^ 2) * (ψ θ : ℂ) * hsc_c
  rw [lineCongruenceTwist, hrho]; simp

/-- Polar-to-Cartesian bridge for the complex shear of a purely twisting graphical line
congruence. -/
theorem lineCongruenceShear_rotSymmGraphFn_purelyTwisting {ψ : ℝ → ℝ} {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hψ_pos : 0 < ψ θ) (hψ_diff : DifferentiableAt ℝ ψ θ) :
    lineCongruenceShear (rotSymmGraphFn (purelyTwistingProfile ψ))
        (Real.tan (θ / 2) * Complex.exp (φ * Complex.I)) =
      purelyTwistingShear ψ θ φ := by
  have hpi := Real.pi_pos
  have hcos_ne : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hpi], by linarith [hθ.2, hpi]⟩).ne'
  have hsin_half_ne : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1, hpi], by linarith [hθ.2, hpi]⟩).ne'
  have hG_deriv := hasDerivAt_purelyTwistingProfile hcos_ne hψ_pos hψ_diff
  have hw := (wirtinger_rotSymmGraphFn φ hθ hG_deriv.differentiableAt).2
  have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hcos_double : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (θ / 2)
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsc_half : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [lineCongruenceShear_eq_neg_star_wirtingerConjDeriv, hw, hG_deriv.deriv]
  have hconj_exp :
      starRingEnd ℂ (Complex.exp (2 * φ * Complex.I)) = Complex.exp (-2 * φ * Complex.I) := by
    have h1 : Complex.exp (2 * φ * Complex.I) * Complex.exp (-2 * φ * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have h0 : (2 * (φ : ℂ) * Complex.I) + (-2 * (φ : ℂ) * Complex.I) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have h2 :
        Complex.exp (2 * φ * Complex.I) * starRingEnd ℂ (Complex.exp (2 * φ * Complex.I)) = 1 := by
      have hexp2 : (2 * φ : ℂ) * Complex.I = ((2 * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [Complex.mul_conj, hexp2, normSq_exp_ofReal_mul_I, Complex.ofReal_one]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h2.trans h1.symm)
  simp only [map_mul, map_add, map_sub, map_div₀, map_pow, map_ofNat, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, hconj_exp, purelyTwistingProfile,
    purelyTwistingShear, Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, hsin_double, hcos_double]
  have hcos_c : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
  have hsin_c : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_half_ne
  have hrt_c : (Real.sqrt (ψ θ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hψ_pos).ne'
  have hsc_c : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hsc_half
  have hsq_c : (Real.sqrt (ψ θ) : ℂ) ^ 2 = (ψ θ : ℂ) := by exact_mod_cast Real.sq_sqrt hψ_pos.le
  field_simp [hcos_c, hsin_c, hrt_c]; rw [hsq_c]
  linear_combination (ψ θ : ℂ) * hsc_c

/-! ### Classification of Maximal and Holomorphic Purely Twisting Graphs -/

private lemma exists_const_of_deriv_eq_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hf_diff : DifferentiableOn ℝ f I) (hf_zero : ∀ θ ∈ I, deriv f θ = 0) :
    ∃ c : ℝ, ∀ θ ∈ I, f θ = c := by
  refine hI_open.exists_is_const_of_fderiv_eq_zero hI_conn hf_diff fun θ hθ ↦ ?_
  ext
  exact hf_zero θ hθ

private lemma hasDerivAt_two_mul (θ : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
  simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)

/-- Classification of stationary maximal/minimal purely twisting graphical line congruences:
on an open interval $I \subseteq (0, \pi / 2)$, a $C^2$ profile $\psi$ satisfies the minimal-surface
Euler–Lagrange equation $\psi''(\theta) - 2\cot(2\theta)\,\psi'(\theta) = 0$ if and only if
$\psi(\theta) = a + b\cos(2\theta)$ for constants $a, b \in \mathbb{R}$. -/
theorem maximal_purelyTwisting_iff {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_sub : I ⊆ Set.Ioo 0 (Real.pi / 2))
    (hψ : ContDiffOn ℝ 2 ψ I) :
    (∀ θ ∈ I, deriv (deriv ψ) θ - 2 * (Real.cos (2 * θ) / Real.sin (2 * θ)) * deriv ψ θ = 0) ↔
      ∃ a b : ℝ, ∀ θ ∈ I, ψ θ = a + b * Real.cos (2 * θ) := by
  have hsin2_ne : ∀ θ ∈ I, Real.sin (2 * θ) ≠ 0 := by
    intro θ hθ
    have hθ' := hI_sub hθ
    exact (Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩).ne'
  constructor
  · intro hode
    have hdψ_c1 : ContDiffOn ℝ 1 (deriv ψ) I :=
      hψ.deriv_of_isOpen hI_open le_rfl
    have hdψ_diff : DifferentiableOn ℝ (deriv ψ) I :=
      hdψ_c1.differentiableOn one_ne_zero
    have hψ_diff : DifferentiableOn ℝ ψ I :=
      hψ.differentiableOn (by decide)
    have hq_diff : DifferentiableOn ℝ (fun θ ↦ deriv ψ θ / Real.sin (2 * θ)) I := by
      refine hdψ_diff.div ?_ hsin2_ne
      exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn.differentiableOn
        one_ne_zero
    have hq_zero : ∀ θ ∈ I, deriv (fun t ↦ deriv ψ t / Real.sin (2 * t)) θ = 0 := by
      intro θ hθ
      have h1 : HasDerivAt (deriv ψ) (deriv (deriv ψ) θ) θ :=
        (hdψ_diff.differentiableAt (hI_open.mem_nhds hθ)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ := by
        change HasDerivAt (Real.sin ∘ fun t : ℝ ↦ 2 * t) (Real.cos (2 * θ) * 2) θ
        exact (Real.hasDerivAt_sin (2 * θ)).comp θ (hasDerivAt_two_mul θ)
      have hq := (h1.fun_div h2 (hsin2_ne θ hθ)).deriv
      rw [hq]
      have hs := hsin2_ne θ hθ
      have hode_θ := hode θ hθ
      field_simp [hs]
      field_simp [hs] at hode_θ
      linarith
    obtain ⟨c, hc⟩ := exists_const_of_deriv_eq_zero hI_open hI_conn hq_diff hq_zero
    set b : ℝ := -c / 2
    have hd_eq : ∀ θ ∈ I, deriv ψ θ = -2 * b * Real.sin (2 * θ) := by
      intro θ hθ
      have hcθ := hc θ hθ
      have hs := hsin2_ne θ hθ
      field_simp [hs] at hcθ
      dsimp only [b]
      linarith
    have hh_diff : DifferentiableOn ℝ (fun θ ↦ ψ θ - b * Real.cos (2 * θ)) I := by
      refine hψ_diff.sub ?_
      exact (contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffOn.differentiableOn
        one_ne_zero
    have hh_zero : ∀ θ ∈ I, deriv (fun t ↦ ψ t - b * Real.cos (2 * t)) θ = 0 := by
      intro θ hθ
      have h1 : HasDerivAt ψ (deriv ψ θ) θ :=
        (hψ_diff.differentiableAt (hI_open.mem_nhds hθ)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ b * Real.cos (2 * t)) (b * (-Real.sin (2 * θ) * 2)) θ := by
        have hcomp : HasDerivAt (Real.cos ∘ fun t : ℝ ↦ 2 * t) (-Real.sin (2 * θ) * 2) θ :=
          (Real.hasDerivAt_cos (2 * θ)).comp θ (hasDerivAt_two_mul θ)
        exact hcomp.const_mul b
      rw [(h1.fun_sub h2).deriv, hd_eq θ hθ]
      ring
    obtain ⟨a, ha⟩ := exists_const_of_deriv_eq_zero hI_open hI_conn hh_diff hh_zero
    refine ⟨a, b, fun θ hθ ↦ ?_⟩
    linarith [ha θ hθ]
  · rintro ⟨a, b, hab⟩ θ hθ
    have hd_all : ∀ t ∈ I, deriv ψ t = -2 * b * Real.sin (2 * t) := by
      intro t ht
      have hev_t : ψ =ᶠ[nhds t] fun s ↦ a + b * Real.cos (2 * s) :=
        Filter.eventuallyEq_of_mem (hI_open.mem_nhds ht) hab
      rw [hev_t.deriv_eq]
      have hcomp : HasDerivAt (Real.cos ∘ fun s : ℝ ↦ 2 * s) (-Real.sin (2 * t) * 2) t :=
        (Real.hasDerivAt_cos (2 * t)).comp t (hasDerivAt_two_mul t)
      have hderiv_t :
          HasDerivAt (fun s : ℝ ↦ a + b * Real.cos (2 * s))
            (0 + b * (-Real.sin (2 * t) * 2)) t :=
        (hasDerivAt_const t a).fun_add (hcomp.const_mul b)
      rw [hderiv_t.deriv]
      ring
    have hev_d : deriv ψ =ᶠ[nhds θ] fun t ↦ -2 * b * Real.sin (2 * t) :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hθ) hd_all
    have hdd : deriv (deriv ψ) θ = -4 * b * Real.cos (2 * θ) := by
      rw [hev_d.deriv_eq]
      have hcomp : HasDerivAt (Real.sin ∘ fun t : ℝ ↦ 2 * t) (Real.cos (2 * θ) * 2) θ :=
        (Real.hasDerivAt_sin (2 * θ)).comp θ (hasDerivAt_two_mul θ)
      have hderiv_dd :
          HasDerivAt (fun t : ℝ ↦ -2 * b * Real.sin (2 * t))
            (-2 * b * (Real.cos (2 * θ) * 2)) θ :=
        hcomp.const_mul (-2 * b)
      rw [hderiv_dd.deriv]
      ring
    rw [hdd, hd_all θ hθ]
    have hs := hsin2_ne θ hθ
    field_simp [hs]
    ring

/-- Classification of holomorphic purely twisting graphical line congruences: on an open interval
$I \subseteq (0, \pi / 2)$ with $\psi > 0$, the shear vanishes identically on $I$ if and only if
$\psi(\theta) = a(1 - \cos(2\theta)) = 2a\sin^2\theta$ for a constant $a \in \mathbb{R}$. -/
theorem holomorphic_purelyTwisting_iff {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_sub : I ⊆ Set.Ioo 0 (Real.pi / 2))
    (hψ_pos : ∀ θ ∈ I, 0 < ψ θ) (hψ_diff : DifferentiableOn ℝ ψ I) (φ : ℝ) :
    (∀ θ ∈ I, purelyTwistingShear ψ θ φ = 0) ↔
      ∃ a : ℝ, ∀ θ ∈ I, ψ θ = a * (1 - Real.cos (2 * θ)) := by
  have hpi := Real.pi_pos
  have hsin_ne : ∀ θ ∈ I, Real.sin θ ≠ 0 := by
    intro θ hθ
    have hθ' := hI_sub hθ
    exact (Real.sin_pos_of_mem_Ioo ⟨hθ'.1, by linarith [hθ'.2, hpi]⟩).ne'
  constructor
  · intro hshear
    have hode : ∀ θ ∈ I, deriv ψ θ - 2 * (Real.cos θ / Real.sin θ) * ψ θ = 0 := by
      intro θ hθ
      have hs0 := hshear θ hθ
      have hdiv0 :
          ((deriv ψ θ - 2 * (Real.cos θ / Real.sin θ) * ψ θ : ℝ) : ℂ) /
            ((2 * Real.sqrt (ψ θ) : ℝ) : ℂ) = 0 := by
        simpa [purelyTwistingShear, Complex.I_ne_zero, Complex.exp_ne_zero] using hs0
      have hden_ne : ((2 * Real.sqrt (ψ θ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hψ_pos θ hθ)).ne')
      exact Complex.ofReal_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hden_ne)
    have hq_diff : DifferentiableOn ℝ (fun θ ↦ ψ θ / Real.sin θ ^ 2) I := by
      refine hψ_diff.div ?_ (fun θ hθ ↦ pow_ne_zero 2 (hsin_ne θ hθ))
      exact (Real.contDiff_sin.pow 2).contDiffOn.differentiableOn one_ne_zero
    have hq_zero : ∀ θ ∈ I, deriv (fun t ↦ ψ t / Real.sin t ^ 2) θ = 0 := by
      intro θ hθ
      have h1 : HasDerivAt ψ (deriv ψ θ) θ :=
        (hψ_diff.differentiableAt (hI_open.mem_nhds hθ)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        have hpow : HasDerivAt ((fun x : ℝ ↦ x ^ 2) ∘ Real.sin)
            ((2 : ℝ) * Real.sin θ ^ (2 - 1) * Real.cos θ) θ :=
          (hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
        have heq_sin :
            ((2 : ℝ) * Real.sin θ ^ (2 - 1) * Real.cos θ) = 2 * Real.sin θ * Real.cos θ := by
          norm_num
        exact heq_sin ▸ hpow
      rw [(h1.fun_div h2 (pow_ne_zero 2 (hsin_ne θ hθ))).deriv]
      have hs := hsin_ne θ hθ
      have hode_θ := hode θ hθ
      field_simp [hs]
      field_simp [hs] at hode_θ
      linear_combination hode_θ
    obtain ⟨c, hc⟩ := exists_const_of_deriv_eq_zero hI_open hI_conn hq_diff hq_zero
    refine ⟨c / 2, fun θ hθ ↦ ?_⟩
    have hcθ := hc θ hθ
    have hs := hsin_ne θ hθ
    field_simp [hs] at hcθ
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
    rw [hcos2, hcθ]; ring
  · rintro ⟨a, ha⟩ θ hθ
    have hev : ψ =ᶠ[nhds θ] fun t ↦ a * (1 - Real.cos (2 * t)) :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hθ) ha
    have hd : deriv ψ θ = 2 * a * Real.sin (2 * θ) := by
      rw [hev.deriv_eq]
      have hcomp : HasDerivAt (Real.cos ∘ fun t : ℝ ↦ 2 * t) (-Real.sin (2 * θ) * 2) θ :=
        (Real.hasDerivAt_cos (2 * θ)).comp θ (hasDerivAt_two_mul θ)
      have hderiv :
          HasDerivAt (fun t : ℝ ↦ a * (1 - Real.cos (2 * t)))
            (a * (0 - (-Real.sin (2 * θ) * 2))) θ :=
        ((hasDerivAt_const θ 1).fun_sub hcomp).const_mul a
      rw [hderiv.deriv]; ring
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
    have hnum : deriv ψ θ - 2 * (Real.cos θ / Real.sin θ) * ψ θ = 0 := by
      rw [hd, ha θ hθ, hsin2, hcos2]
      have hs := hsin_ne θ hθ
      field_simp [hs]; ring
    have hnum_c :
        ((deriv ψ θ : ℝ) : ℂ) - 2 * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * (ψ θ : ℂ) = 0 := by
      exact_mod_cast hnum
    dsimp only [purelyTwistingShear]; rw [hnum_c]; simp

end PaperLib.Geometry.OrientedLines
