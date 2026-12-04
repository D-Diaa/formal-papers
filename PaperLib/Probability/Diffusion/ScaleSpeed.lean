module

public import PaperLib.Probability.Diffusion.MartingaleProblem

/-!
# Feller's Scale Function, Speed Measure, Boundary Exit Potentials, and Green Kernels

This module develops Feller's one-dimensional scale and speed calculus, harmonic classification,
divergence-form integration by parts, and symmetric Wronskian Green potentials on top of
`ProbabilityTheory.diffusionGenerator`:

1. **Scale derivative, scale function, speed measure, and harmonic exit probability**
   (`scaleDeriv`, `scaleFunction`, `speedDensity`, `speedMeasure`, `harmonicExitProb`): anchored
   at a basepoint $x_0 \in \mathbb{R}$, together with basepoint shift transformations and basepoint
   invariance of `harmonicExitProb`.
2. **Scale harmonicity, natural-scale drift elimination, harmonic uniqueness, and Feller divergence
   form**: strict positivity of $s'$ and $m$, $C^2$ smoothness and strict monotonicity of $S$,
   $\mathcal{L}_{b,a} S = 0$, drift elimination $\mathcal{L}_{b,a}(g \circ S)(x) =
   \frac{1}{2} a(x) s'(x)^2 g''(S(x))$, global $C^2$ harmonic classification on $[l, r]$, the
   pointwise Feller divergence identity $(\mathcal{L}_{b,a} f)(x) =
   \frac{1}{m(x)} (f' / s')'(x)$, Dirichlet integration by parts, and the scale martingale.
3. **Symmetric Wronskian Green kernel, Poisson inversion, and mean-exit-time potentials**
   (`greenKernel`, `diffusionGreenPotential`, `meanExitPotential`): symmetry, interior strict
   positivity, Dirichlet boundary vanishing, the two-integral Wronskian decomposition on $[l, r]$,
   interior twice-differentiability and Poisson inversion $-(\mathcal{L}_{b,a} u)(x) = \psi(x)$ on
   $(l, r)$,
   and closed-form Brownian mean-exit and constant-drift exit-probability formulas.

## Main declarations

* `ProbabilityTheory.scaleDeriv`, `ProbabilityTheory.scaleFunction`: scale derivative
  $s'(x) = \exp(-\int_{x_0}^x \frac{2 b(u)}{a(u)}\,\mathrm{d}u)$ and scale function
  $S(x) = \int_{x_0}^x s'(y)\,\mathrm{d}y$.
* `ProbabilityTheory.speedDensity`, `ProbabilityTheory.speedMeasure`: speed density
  $m(x) = \frac{2}{a(x) s'(x)}$ and speed measure $M(\mathrm{d}x) = m(x)\,\mathrm{d}x$.
* `ProbabilityTheory.harmonicExitProb`, `ProbabilityTheory.harmonic_eq_affine_harmonicExitProb`:
  two-point harmonic exit function $u_{l,r}(x) = \frac{S(x) - S(l)}{S(r) - S(l)}$ and global $C^2$
  harmonic uniqueness.
* `ProbabilityTheory.diffusionGenerator_comp_scaleFunction`,
  `ProbabilityTheory.diffusionGenerator_eq_divergence_form`,
  `ProbabilityTheory.integral_speedDensity_diffusionGenerator_eq`,
  `ProbabilityTheory.IsMartingaleProblemSolution.martingale_scaleFunction_comp`: natural-scale
  drift elimination, Feller divergence form, Dirichlet integration by parts, and scale martingale.
* `ProbabilityTheory.greenKernel`, `ProbabilityTheory.diffusionGreenPotential`,
  `ProbabilityTheory.meanExitPotential`, `ProbabilityTheory.neg_diffusionGenerator_greenPotential`:
  symmetric Dirichlet Green kernel, Green potential operator, mean-exit-time potential, and
  interior Dirichlet Poisson inversion.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal

namespace ProbabilityTheory

section ScaleAndSpeedDefinitions

/-- Feller scale derivative $s'(x) = \exp\bigl(-\int_{x_0}^x \frac{2 b(u)}{a(u)}\,\mathrm{d}u\bigr)$
anchored at basepoint $x_0 \in \mathbb{R}$. -/
noncomputable def scaleDeriv (b a : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (-∫ u in x₀..x, 2 * b u / a u)

/-- Definitional function equality for `ProbabilityTheory.scaleDeriv`. -/
lemma scaleDeriv_def (b a : ℝ → ℝ) (x₀ : ℝ) :
    scaleDeriv b a x₀ = fun x ↦ Real.exp (-∫ u in x₀..x, 2 * b u / a u) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.scaleDeriv`. -/
@[grind =] lemma scaleDeriv_apply (b a : ℝ → ℝ) (x₀ x : ℝ) :
    scaleDeriv b a x₀ x = Real.exp (-∫ u in x₀..x, 2 * b u / a u) := rfl

/-- At the anchor point $x_0$, the scale derivative equals $1$. -/
@[simp] theorem scaleDeriv_self (b a : ℝ → ℝ) (x₀ : ℝ) : scaleDeriv b a x₀ x₀ = 1 := by
  simp [scaleDeriv_apply]

/-- Feller scale derivative is unconditionally strictly positive for all coefficient functions. -/
theorem scaleDeriv_pos (b a : ℝ → ℝ) (x₀ x : ℝ) : 0 < scaleDeriv b a x₀ x := Real.exp_pos _

/-- Nonvanishing of `ProbabilityTheory.scaleDeriv` for all coefficient functions and points. -/
theorem scaleDeriv_ne_zero (b a : ℝ → ℝ) (x₀ x : ℝ) : scaleDeriv b a x₀ x ≠ 0 :=
  (scaleDeriv_pos b a x₀ x).ne'

/-- Under zero drift $b = 0$, the Feller scale derivative is identically $1$. -/
@[simp] lemma scaleDeriv_zero_drift (a : ℝ → ℝ) (x₀ x : ℝ) : scaleDeriv 0 a x₀ x = 1 := by
  simp [scaleDeriv_apply]

/-- Feller scale function $S(x) = \int_{x_0}^x s'(y)\,\mathrm{d}y$ anchored at $x_0$. -/
noncomputable def scaleFunction (b a : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ y in x₀..x, scaleDeriv b a x₀ y

/-- Definitional function equality for `ProbabilityTheory.scaleFunction`. -/
lemma scaleFunction_def (b a : ℝ → ℝ) (x₀ : ℝ) :
    scaleFunction b a x₀ = fun x ↦ ∫ y in x₀..x, scaleDeriv b a x₀ y := rfl

/-- Pointwise evaluation of `ProbabilityTheory.scaleFunction`. -/
@[grind =] lemma scaleFunction_apply (b a : ℝ → ℝ) (x₀ x : ℝ) :
    scaleFunction b a x₀ x = ∫ y in x₀..x, scaleDeriv b a x₀ y := rfl

/-- At the anchor point $x_0$, the scale function vanishes. -/
@[simp] theorem scaleFunction_self (b a : ℝ → ℝ) (x₀ : ℝ) : scaleFunction b a x₀ x₀ = 0 := by
  simp [scaleFunction_apply]

/-- Under zero drift $b = 0$, the Feller scale function reduces to the natural scale $x - x_0$. -/
@[simp] lemma scaleFunction_zero_drift (a : ℝ → ℝ) (x₀ x : ℝ) :
    scaleFunction 0 a x₀ x = x - x₀ := by simp [scaleFunction_apply]

/-- Feller speed density $m(x) = \frac{2}{a(x)\,s'(x)}$ anchored at $x_0 \in \mathbb{R}$. -/
noncomputable def speedDensity (b a : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  2 / (a x * scaleDeriv b a x₀ x)

/-- Definitional function equality for `ProbabilityTheory.speedDensity`. -/
lemma speedDensity_def (b a : ℝ → ℝ) (x₀ : ℝ) :
    speedDensity b a x₀ = fun x ↦ 2 / (a x * scaleDeriv b a x₀ x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.speedDensity`. -/
@[grind =] lemma speedDensity_apply (b a : ℝ → ℝ) (x₀ x : ℝ) :
    speedDensity b a x₀ x = 2 / (a x * scaleDeriv b a x₀ x) := rfl

/-- At the anchor point $x_0$, the speed density simplifies to $2 / a(x_0)$. -/
@[simp] lemma speedDensity_self (b a : ℝ → ℝ) (x₀ : ℝ) : speedDensity b a x₀ x₀ = 2 / a x₀ := by
  simp [speedDensity_apply]

/-- Feller speed measure $M(\mathrm{d}x) = m(x)\,\mathrm{d}x$ on $\mathbb{R}$ anchored at $x_0$. -/
noncomputable def speedMeasure (b a : ℝ → ℝ) (x₀ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (speedDensity b a x₀ x))

/-- Definitional measure equality for `ProbabilityTheory.speedMeasure`. -/
lemma speedMeasure_def (b a : ℝ → ℝ) (x₀ : ℝ) :
    speedMeasure b a x₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (speedDensity b a x₀ x)) := rfl

/-- Evaluation of `ProbabilityTheory.speedMeasure` on a measurable set $s \subseteq \mathbb{R}$ as
the Lebesgue integral of the nonnegative speed density. -/
@[simp, grind =] lemma speedMeasure_apply (b a : ℝ → ℝ) (x₀ : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    speedMeasure b a x₀ s = ∫⁻ x in s, ENNReal.ofReal (speedDensity b a x₀ x) :=
  withDensity_apply _ hs

/-- Two-point harmonic exit function $u_{l,r}(x) = \frac{S(x) - S(l)}{S(r) - S(l)}$ associated with
`ProbabilityTheory.scaleFunction` on an interval $[l, r]$. -/
noncomputable def harmonicExitProb (b a : ℝ → ℝ) (x₀ l r x : ℝ) : ℝ :=
  (scaleFunction b a x₀ x - scaleFunction b a x₀ l) /
    (scaleFunction b a x₀ r - scaleFunction b a x₀ l)

/-- Definitional function equality for `ProbabilityTheory.harmonicExitProb`. -/
lemma harmonicExitProb_def (b a : ℝ → ℝ) (x₀ l r : ℝ) :
    harmonicExitProb b a x₀ l r = fun x ↦
      (scaleFunction b a x₀ x - scaleFunction b a x₀ l) /
        (scaleFunction b a x₀ r - scaleFunction b a x₀ l) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.harmonicExitProb`. -/
@[grind =] lemma harmonicExitProb_apply (b a : ℝ → ℝ) (x₀ l r x : ℝ) :
    harmonicExitProb b a x₀ l r x =
      (scaleFunction b a x₀ x - scaleFunction b a x₀ l) /
        (scaleFunction b a x₀ r - scaleFunction b a x₀ l) := rfl

/-- At the left endpoint $l$, `ProbabilityTheory.harmonicExitProb` vanishes unconditionally. -/
@[simp] theorem harmonicExitProb_left (b a : ℝ → ℝ) (x₀ l r : ℝ) :
    harmonicExitProb b a x₀ l r l = 0 := by simp [harmonicExitProb_apply]

end ScaleAndSpeedDefinitions

section ScaleHarmonicityAndDivergenceForm

private lemma hasDerivAt_integral_of_continuous {q : ℝ → ℝ} (hq : Continuous q) (x₀ x : ℝ) :
    HasDerivAt (fun z ↦ ∫ u in x₀..z, q u) (q x) x :=
  (hq.integral_hasStrictDerivAt x₀ x).hasDerivAt

private lemma contDiff_one_integral_of_continuous {q : ℝ → ℝ} (hq : Continuous q) (x₀ : ℝ) :
    ContDiff ℝ 1 (fun x ↦ ∫ u in x₀..x, q u) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_integral_of_continuous hq x₀ x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun z ↦ ∫ u in x₀..z, q u) = q from
    funext fun x ↦ (hasDerivAt_integral_of_continuous hq x₀ x).deriv]
  exact contDiff_zero.mpr hq

/-- Strict positivity $m(x) > 0$ of `ProbabilityTheory.speedDensity` whenever $a(x) > 0$. -/
theorem speedDensity_pos (b : ℝ → ℝ) {a : ℝ → ℝ} (x₀ : ℝ) {x : ℝ} (ha : 0 < a x) :
    0 < speedDensity b a x₀ x :=
  div_pos zero_lt_two (mul_pos ha (scaleDeriv_pos b a x₀ x))

/-- Nonvanishing of `ProbabilityTheory.speedDensity` whenever the diffusion variance $a(x)$ is
strictly positive. -/
theorem speedDensity_ne_zero (b : ℝ → ℝ) {a : ℝ → ℝ} (x₀ : ℝ) {x : ℝ} (ha : 0 < a x) :
    speedDensity b a x₀ x ≠ 0 := (speedDensity_pos b x₀ ha).ne'

private lemma continuous_two_mul_div {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) : Continuous (fun u ↦ 2 * b u / a u) :=
  (continuous_const.mul hb).div ha fun x ↦ (ha_pos x).ne'

/-- Under continuous coefficients $b, a$ with $a > 0$, `ProbabilityTheory.scaleDeriv` is $C^1$. -/
theorem contDiff_scaleDeriv {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) : ContDiff ℝ 1 (scaleDeriv b a x₀) := by
  have hQ := contDiff_one_integral_of_continuous (continuous_two_mul_div hb ha ha_pos) x₀
  exact Real.contDiff_exp.comp hQ.neg

/-- Continuity of `ProbabilityTheory.scaleDeriv` under continuous coefficients with $a > 0$. -/
theorem continuous_scaleDeriv {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) : Continuous (scaleDeriv b a x₀) :=
  (contDiff_scaleDeriv hb ha ha_pos x₀).continuous

/-- Continuity of `ProbabilityTheory.speedDensity` under continuous coefficients with $a > 0$. -/
theorem continuous_speedDensity {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) : Continuous (speedDensity b a x₀) :=
  continuous_const.div (ha.mul (continuous_scaleDeriv hb ha ha_pos x₀)) fun x ↦
    mul_ne_zero (ha_pos x).ne' (scaleDeriv_ne_zero b a x₀ x)

/-- Bochner integration against `ProbabilityTheory.speedMeasure` reduces to Lebesgue integration
against `ProbabilityTheory.speedDensity` when $a > 0$. -/
theorem integral_speedMeasure_eq {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(speedMeasure b a x₀) = ∫ x, g x * speedDensity b a x₀ x := by
  have hm_meas : Measurable (fun x ↦ ENNReal.ofReal (speedDensity b a x₀ x)) :=
    ENNReal.measurable_ofReal.comp (continuous_speedDensity hb ha ha_pos x₀).measurable
  rw [speedMeasure_def, integral_withDensity_eq_integral_toReal_smul hm_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (speedDensity_pos b x₀ (ha_pos x)).le, smul_eq_mul, mul_comm]

/-- Pointwise derivative $(s')'(x) = -(2 b(x) / a(x))\,s'(x)$ of `ProbabilityTheory.scaleDeriv`. -/
theorem hasDerivAt_scaleDeriv {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x : ℝ) :
    HasDerivAt (scaleDeriv b a x₀) (-(2 * b x / a x) * scaleDeriv b a x₀ x) x := by
  have hQ := hasDerivAt_integral_of_continuous (continuous_two_mul_div hb ha ha_pos) x₀ x
  have hexp := hQ.neg.exp
  change HasDerivAt (scaleDeriv b a x₀) _ x at hexp
  exact hexp.congr_deriv (by rw [Pi.neg_apply, scaleDeriv_apply]; ring)

/-- Derivative formula $(s')'(x) = -(2 b(x) / a(x))\,s'(x)$ for `ProbabilityTheory.scaleDeriv`. -/
theorem deriv_scaleDeriv {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x : ℝ) :
    deriv (scaleDeriv b a x₀) x = -(2 * b x / a x) * scaleDeriv b a x₀ x :=
  (hasDerivAt_scaleDeriv hb ha ha_pos x₀ x).deriv

/-- Pointwise derivative $S'(x) = s'(x)$ of `ProbabilityTheory.scaleFunction`. -/
theorem hasDerivAt_scaleFunction {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x : ℝ) :
    HasDerivAt (scaleFunction b a x₀) (scaleDeriv b a x₀ x) x :=
  hasDerivAt_integral_of_continuous (continuous_scaleDeriv hb ha ha_pos x₀) x₀ x

/-- First derivative $S'(x) = s'(x)$ of `ProbabilityTheory.scaleFunction`. -/
theorem deriv_scaleFunction {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x : ℝ) :
    deriv (scaleFunction b a x₀) x = scaleDeriv b a x₀ x :=
  (hasDerivAt_scaleFunction hb ha ha_pos x₀ x).deriv

/-- Second derivative $S''(x) = -(2 b(x) / a(x))\,s'(x)$ of `ProbabilityTheory.scaleFunction`. -/
theorem deriv_deriv_scaleFunction {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x : ℝ) :
    deriv (deriv (scaleFunction b a x₀)) x = -(2 * b x / a x) * scaleDeriv b a x₀ x := by
  rw [show deriv (scaleFunction b a x₀) = scaleDeriv b a x₀ from
    funext (deriv_scaleFunction hb ha ha_pos x₀)]
  exact deriv_scaleDeriv hb ha ha_pos x₀ x

/-- Under continuous coefficients $b, a$ with $a > 0$, `ProbabilityTheory.scaleFunction` belongs to
$C^2(\mathbb{R})$. -/
theorem contDiff_scaleFunction {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) : ContDiff ℝ 2 (scaleFunction b a x₀) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_scaleFunction hb ha ha_pos x₀ x).differentiableAt, by simp, ?_⟩
  rw [show deriv (scaleFunction b a x₀) = scaleDeriv b a x₀ from
    funext (deriv_scaleFunction hb ha ha_pos x₀)]
  exact contDiff_scaleDeriv hb ha ha_pos x₀

/-- Strict monotonicity of `ProbabilityTheory.scaleFunction` on $\mathbb{R}$. -/
theorem strictMono_scaleFunction {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) : StrictMono (scaleFunction b a x₀) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [deriv_scaleFunction hb ha ha_pos x₀ x]; exact scaleDeriv_pos b a x₀ x

/-- Exact $\mathcal{L}_{b,a}$-harmonicity $(\mathcal{L}_{b,a} S)(x) = 0$ of
`ProbabilityTheory.scaleFunction`. -/
theorem diffusionGenerator_scaleFunction {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x : ℝ) :
    diffusionGenerator b a (scaleFunction b a x₀) x = 0 := by
  have hax : a x ≠ 0 := (ha_pos x).ne'
  rw [diffusionGenerator_apply, deriv_scaleFunction hb ha ha_pos x₀ x,
    deriv_deriv_scaleFunction hb ha ha_pos x₀ x]
  field_simp [hax]; ring

/-- Basepoint shift law for `ProbabilityTheory.scaleDeriv`: shifting the anchor from $x_0$ to $x_1$
multiplies $s'$ by $\exp\bigl(\int_{x_0}^{x_1} \frac{2 b(u)}{a(u)}\,\mathrm{d}u\bigr) =
(s'_{x_0}(x_1))^{-1}$. -/
theorem scaleDeriv_basepoint_shift {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x₁ x : ℝ) :
    scaleDeriv b a x₁ x =
      Real.exp (∫ u in x₀..x₁, 2 * b u / a u) * scaleDeriv b a x₀ x := by
  have hq := continuous_two_mul_div hb ha ha_pos
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable (μ := volume) x₀ x₁) (hq.intervalIntegrable (μ := volume) x₁ x)
  rw [scaleDeriv_apply, scaleDeriv_apply, ← Real.exp_add]
  congr 1; linarith

/-- Basepoint shift law for `ProbabilityTheory.scaleFunction`: shifting the anchor from $x_0$ to
$x_1$ sends $S_{x_0}(x)$ to $\exp\bigl(\int_{x_0}^{x_1} \frac{2b(u)}{a(u)}\,\mathrm{d}u\bigr)
(S_{x_0}(x) - S_{x_0}(x_1))$. -/
theorem scaleFunction_basepoint_shift {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x₁ x : ℝ) :
    scaleFunction b a x₁ x =
      Real.exp (∫ u in x₀..x₁, 2 * b u / a u) *
        (scaleFunction b a x₀ x - scaleFunction b a x₀ x₁) := by
  have hs := continuous_scaleDeriv hb ha ha_pos x₀
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hs.intervalIntegrable (μ := volume) x₀ x₁) (hs.intervalIntegrable (μ := volume) x₁ x)
  rw [scaleFunction_apply, scaleFunction_apply, scaleFunction_apply]
  have hcongr : (∫ y in x₁..x, scaleDeriv b a x₁ y) =
      Real.exp (∫ u in x₀..x₁, 2 * b u / a u) * ∫ y in x₁..x, scaleDeriv b a x₀ y := by
    simp_rw [scaleDeriv_basepoint_shift hb ha ha_pos x₀ x₁]
    exact intervalIntegral.integral_const_mul _ _
  rw [hcongr]
  have hsub : (∫ y in x₁..x, scaleDeriv b a x₀ y) =
      (∫ y in x₀..x, scaleDeriv b a x₀ y) - ∫ y in x₀..x₁, scaleDeriv b a x₀ y := by linarith
  rw [hsub]

/-- Basepoint shift law for `ProbabilityTheory.speedDensity`: shifting the anchor from $x_0$ to
$x_1$ divides $m$ by $\exp\bigl(\int_{x_0}^{x_1} \frac{2b(u)}{a(u)}\,\mathrm{d}u\bigr)$. -/
theorem speedDensity_basepoint_shift {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x₁ x : ℝ) :
    speedDensity b a x₁ x =
      speedDensity b a x₀ x / Real.exp (∫ u in x₀..x₁, 2 * b u / a u) := by
  rw [speedDensity_apply, speedDensity_apply, scaleDeriv_basepoint_shift hb ha ha_pos x₀ x₁ x]
  ring

/-- Basepoint invariance of `ProbabilityTheory.harmonicExitProb`: the two-point harmonic exit
function $u_{l,r}$ is completely independent of the anchor point $x_0$. -/
theorem harmonicExitProb_basepoint_invariant {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ x₁ l r x : ℝ) :
    harmonicExitProb b a x₁ l r x = harmonicExitProb b a x₀ l r x := by
  set c := Real.exp (∫ u in x₀..x₁, 2 * b u / a u)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  rw [harmonicExitProb_apply, harmonicExitProb_apply,
    scaleFunction_basepoint_shift hb ha ha_pos x₀ x₁ x,
    scaleFunction_basepoint_shift hb ha ha_pos x₀ x₁ l,
    scaleFunction_basepoint_shift hb ha ha_pos x₀ x₁ r]
  have hnum : c * (scaleFunction b a x₀ x - scaleFunction b a x₀ x₁) -
      c * (scaleFunction b a x₀ l - scaleFunction b a x₀ x₁) =
      c * (scaleFunction b a x₀ x - scaleFunction b a x₀ l) := by ring
  have hden : c * (scaleFunction b a x₀ r - scaleFunction b a x₀ x₁) -
      c * (scaleFunction b a x₀ l - scaleFunction b a x₀ x₁) =
      c * (scaleFunction b a x₀ r - scaleFunction b a x₀ l) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- Natural-scale drift elimination: composing any $g \in C^2(\mathbb{R})$ with
`ProbabilityTheory.scaleFunction` eliminates the first-order drift term in
`ProbabilityTheory.diffusionGenerator`:
$(\mathcal{L}_{b,a}(g \circ S))(x) = \frac{1}{2} a(x) s'(x)^2 g''(S(x))$. -/
theorem diffusionGenerator_comp_scaleFunction {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x : ℝ) :
    diffusionGenerator b a (g ∘ scaleFunction b a x₀) x =
      (1 / 2 : ℝ) * a x * scaleDeriv b a x₀ x ^ 2 *
        deriv (deriv g) (scaleFunction b a x₀ x) := by
  have hS : ContDiff ℝ 2 (scaleFunction b a x₀) := contDiff_scaleFunction hb ha ha_pos x₀
  rw [isDiffusionOperatorOn_diffusionGenerator b a hS hg x,
    diffusionGenerator_scaleFunction hb ha ha_pos x₀ x,
    bilinearCarreDuChamp_diffusionGenerator_self b a hS x,
    deriv_scaleFunction hb ha ha_pos x₀ x]
  ring

/-- Right-endpoint boundary value $u_{l,r}(r) = 1$ of `ProbabilityTheory.harmonicExitProb` when
$l < r$. -/
theorem harmonicExitProb_right {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) {l r : ℝ} (hlr : l < r) :
    harmonicExitProb b a x₀ l r r = 1 :=
  div_self (sub_ne_zero.mpr (strictMono_scaleFunction hb ha ha_pos x₀ hlr).ne')

/-- Unit-interval range $u_{l,r}(x) \in [0, 1]$ of `ProbabilityTheory.harmonicExitProb` for
$x \in [l, r]$ with $l < r$. -/
theorem harmonicExitProb_mem_Icc {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) {l r x : ℝ} (hlr : l < r) (hx : x ∈ Icc l r) :
    harmonicExitProb b a x₀ l r x ∈ Icc 0 1 := by
  have hmono := (strictMono_scaleFunction hb ha ha_pos x₀).monotone
  have hden : 0 < scaleFunction b a x₀ r - scaleFunction b a x₀ l :=
    sub_pos.mpr (strictMono_scaleFunction hb ha ha_pos x₀ hlr)
  refine ⟨div_nonneg (sub_nonneg.mpr (hmono hx.1)) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right (hmono hx.2) _)⟩

/-- Smoothness $u_{l,r} \in C^2(\mathbb{R})$ of `ProbabilityTheory.harmonicExitProb`. -/
theorem contDiff_harmonicExitProb {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ l r : ℝ) : ContDiff ℝ 2 (harmonicExitProb b a x₀ l r) := by
  have heq : harmonicExitProb b a x₀ l r = fun x ↦
      (scaleFunction b a x₀ r - scaleFunction b a x₀ l)⁻¹ *
        (scaleFunction b a x₀ x - scaleFunction b a x₀ l) := by
    ext x; rw [harmonicExitProb_apply, div_eq_inv_mul]
  rw [heq]
  exact contDiff_const.mul ((contDiff_scaleFunction hb ha ha_pos x₀).sub contDiff_const)

/-- Exact $\mathcal{L}_{b,a}$-harmonicity $(\mathcal{L}_{b,a} u_{l,r})(x) = 0$ of
`ProbabilityTheory.harmonicExitProb`. -/
theorem diffusionGenerator_harmonicExitProb {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ l r x : ℝ) :
    diffusionGenerator b a (harmonicExitProb b a x₀ l r) x = 0 := by
  have hS := contDiff_scaleFunction hb ha ha_pos x₀
  let diffS : ℝ → ℝ := scaleFunction b a x₀ - fun _ ↦ scaleFunction b a x₀ l
  have h1 : harmonicExitProb b a x₀ l r =
      fun y ↦ (scaleFunction b a x₀ r - scaleFunction b a x₀ l)⁻¹ * diffS y := by
    ext y; rw [harmonicExitProb_apply, div_eq_inv_mul]; rfl
  rw [h1, diffusionGenerator_const_mul, diffusionGenerator_sub b a hS contDiff_const x,
    diffusionGenerator_scaleFunction hb ha ha_pos x₀ x, diffusionGenerator_const, Pi.zero_apply,
    sub_zero, mul_zero]

private lemma hasDerivAt_div_scaleDeriv_of_diff {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf₂ : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (fun y ↦ deriv f y / scaleDeriv b a x₀ y)
      (speedDensity b a x₀ x * diffusionGenerator b a f x) x := by
  have hs := hasDerivAt_scaleDeriv hb ha ha_pos x₀ x
  have hs_ne : scaleDeriv b a x₀ x ≠ 0 := scaleDeriv_ne_zero b a x₀ x
  have hax : a x ≠ 0 := (ha_pos x).ne'
  have hq := hf₂.hasDerivAt.div hs hs_ne
  refine hq.congr_deriv ?_
  rw [speedDensity_apply, diffusionGenerator_apply]
  field_simp [hs_ne, hax]; ring

/-- Feller divergence-form identity under pointwise second-order differentiability:
$(\mathcal{L}_{b,a} f)(x) = \frac{1}{m(x)} \frac{\mathrm{d}}{\mathrm{d}x}
\bigl(\frac{f'(x)}{s'(x)}\bigr)$. -/
theorem diffusionGenerator_eq_divergence_form_of_differentiableAt {b a : ℝ → ℝ}
    (hb : Continuous b) (ha : Continuous a) (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf₂ : DifferentiableAt ℝ (deriv f) x) :
    diffusionGenerator b a f x =
      (1 / speedDensity b a x₀ x) * deriv (fun y ↦ deriv f y / scaleDeriv b a x₀ y) x := by
  have hm_ne : speedDensity b a x₀ x ≠ 0 := speedDensity_ne_zero b x₀ (ha_pos x)
  rw [(hasDerivAt_div_scaleDeriv_of_diff hb ha ha_pos x₀ hf₂).deriv]
  field_simp [hm_ne]

/-- Feller divergence-form identity on $C^2(\mathbb{R})$ observables:
$(\mathcal{L}_{b,a} f)(x) = \frac{1}{m(x)} \frac{\mathrm{d}}{\mathrm{d}x}
\bigl(\frac{f'(x)}{s'(x)}\bigr)$. -/
theorem diffusionGenerator_eq_divergence_form {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : ℝ) :
    diffusionGenerator b a f x =
      (1 / speedDensity b a x₀ x) * deriv (fun y ↦ deriv f y / scaleDeriv b a x₀ y) x :=
  diffusionGenerator_eq_divergence_form_of_differentiableAt hb ha ha_pos x₀
    (hf.differentiable_deriv_two x)

/-- Global $C^2$ harmonic classification and two-point Dirichlet uniqueness: if
$h \in C^2(\mathbb{R})$ satisfies $(\mathcal{L}_{b,a} h)(x) = 0$ for all $x \in \mathbb{R}$, then
for any $l < r$, $h(x) = h(l) + (h(r) - h(l))\,u_{l,r}(x)$ for all $x \in \mathbb{R}$. -/
theorem harmonic_eq_affine_harmonicExitProb {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) {l r : ℝ} (hlr : l < r) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hharm : ∀ x, diffusionGenerator b a h x = 0) (x : ℝ) :
    h x = h l + (h r - h l) * harmonicExitProb b a x₀ l r x := by
  let q : ℝ → ℝ := fun y ↦ deriv h y / scaleDeriv b a x₀ y
  have hqd : ∀ y, HasDerivAt q 0 y := fun y ↦
    (hasDerivAt_div_scaleDeriv_of_diff hb ha ha_pos x₀
      (hh.differentiable_deriv_two y)).congr_deriv (by rw [hharm y, mul_zero])
  have hq_const : ∀ y, q y = q l := fun y ↦
    is_const_of_deriv_eq_zero (fun z ↦ (hqd z).differentiableAt) (fun z ↦ (hqd z).deriv) y l
  let α : ℝ := q l
  have hdh : ∀ y, deriv h y = α * scaleDeriv b a x₀ y := fun y ↦
    (div_eq_iff (scaleDeriv_ne_zero b a x₀ y)).mp (hq_const y)
  let φ : ℝ → ℝ := fun y ↦ h y - α * scaleFunction b a x₀ y
  have hφd : ∀ y, HasDerivAt φ 0 y := fun y ↦ by
    have hd1 : HasDerivAt h (deriv h y) y := (hh.differentiable two_ne_zero y).hasDerivAt
    have hd2 := (hasDerivAt_scaleFunction hb ha ha_pos x₀ y).const_mul α
    have hsub := hd1.sub hd2
    change HasDerivAt φ _ y at hsub
    exact hsub.congr_deriv (by rw [hdh y, sub_self])
  have hφ_eq : ∀ y, h y - h l = α * (scaleFunction b a x₀ y - scaleFunction b a x₀ l) := fun y ↦ by
    have hc := is_const_of_deriv_eq_zero (fun z ↦ (hφd z).differentiableAt)
      (fun z ↦ (hφd z).deriv) y l
    dsimp only [φ] at hc; linarith
  have hden_ne : scaleFunction b a x₀ r - scaleFunction b a x₀ l ≠ 0 :=
    sub_ne_zero.mpr (strictMono_scaleFunction hb ha ha_pos x₀ hlr).ne'
  have hα : α = (h r - h l) / (scaleFunction b a x₀ r - scaleFunction b a x₀ l) :=
    (eq_div_iff hden_ne).mpr (hφ_eq r).symm
  have hx := hφ_eq x
  rw [hα, div_mul_eq_mul_div, mul_div_assoc] at hx
  rw [harmonicExitProb_apply]; linarith

/-- Feller Dirichlet integration-by-parts identity against `ProbabilityTheory.speedDensity`: for
$f, g \in C^2(\mathbb{R})$ and $l, r \in \mathbb{R}$,
$\int_l^r g(x) (\mathcal{L}_{b,a} f)(x) m(x)\,\mathrm{d}x =
\bigl[\frac{g(x) f'(x)}{s'(x)}\bigr]_l^r - \int_l^r \frac{g'(x) f'(x)}{s'(x)}\,\mathrm{d}x$. -/
theorem integral_speedDensity_diffusionGenerator_eq {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (l r : ℝ) :
    (∫ x in l..r, g x * diffusionGenerator b a f x * speedDensity b a x₀ x) =
      (g r * deriv f r / scaleDeriv b a x₀ r - g l * deriv f l / scaleDeriv b a x₀ l) -
        ∫ x in l..r, deriv g x * deriv f x / scaleDeriv b a x₀ x := by
  let F : ℝ → ℝ := fun x ↦ g x * (deriv f x / scaleDeriv b a x₀ x)
  let F' : ℝ → ℝ := fun x ↦
    deriv g x * (deriv f x / scaleDeriv b a x₀ x) +
      g x * (speedDensity b a x₀ x * diffusionGenerator b a f x)
  have hF_deriv : ∀ x, HasDerivAt F (F' x) x := fun x ↦ by
    have hgd : HasDerivAt g (deriv g x) x := (hg.differentiable two_ne_zero x).hasDerivAt
    have hqd := hasDerivAt_div_scaleDeriv_of_diff hb ha ha_pos x₀ (hf.differentiable_deriv_two x)
    exact hgd.mul hqd
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv one_le_two
  have hcont_d2f : Continuous (deriv (deriv f)) := by
    have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := hf
    exact (contDiff_succ_iff_deriv.mp hf').2.2.continuous_deriv le_rfl
  have hcont_dg : Continuous (deriv g) := hg.continuous_deriv one_le_two
  have hcont_s : Continuous (scaleDeriv b a x₀) := continuous_scaleDeriv hb ha ha_pos x₀
  have hcont_m : Continuous (speedDensity b a x₀) := continuous_speedDensity hb ha ha_pos x₀
  have hcont_Lf : Continuous (diffusionGenerator b a f) := by
    rw [funext (diffusionGenerator_apply b a f)]; fun_prop
  have hcont1 : Continuous (fun x ↦ deriv g x * deriv f x / scaleDeriv b a x₀ x) :=
    (hcont_dg.mul hcont_df).div hcont_s (scaleDeriv_ne_zero b a x₀)
  have hcont2 : Continuous (fun x ↦ g x * diffusionGenerator b a f x * speedDensity b a x₀ x) :=
    (hg.continuous.mul hcont_Lf).mul hcont_m
  have hF'_eq : F' = fun x ↦
      deriv g x * deriv f x / scaleDeriv b a x₀ x +
        g x * diffusionGenerator b a f x * speedDensity b a x₀ x := by ext x; dsimp [F']; ring
  have hcont_F' : Continuous F' := hF'_eq ▸ (hcont1.add hcont2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
    (hcont_F'.intervalIntegrable (μ := volume) l r)
  rw [hF'_eq, intervalIntegral.integral_add (hcont1.intervalIntegrable (μ := volume) l r)
    (hcont2.intervalIntegrable (μ := volume) l r)] at hftc
  have hFr : F r = g r * deriv f r / scaleDeriv b a x₀ r := by dsimp [F]; ring
  have hFl : F l = g l * deriv f l / scaleDeriv b a x₀ l := by dsimp [F]; ring
  linarith

/-- Scale martingale property: if a process $X$ on a filtered finite measure space solves the
martingale problem for $(\mathcal{L}_{b,a}, C^2(\mathbb{R}))$ with $S \circ X$ strongly
$\mathcal{F}$-adapted and $S(X_0)$ $P$-integrable, then $S \circ X$ is an $\mathcal{F}$-martingale
under $P$. -/
theorem IsMartingaleProblemSolution.martingale_scaleFunction_comp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x₀ : ℝ)
    (hX : IsMartingaleProblemSolution (diffusionGenerator b a) {f | ContDiff ℝ 2 f} ℱ X P)
    (hadp : StronglyAdapted ℱ (fun t ω₀ ↦ scaleFunction b a x₀ (X t ω₀)))
    (hS0 : Integrable (fun ω₀ ↦ scaleFunction b a x₀ (X 0 ω₀)) P) :
    Martingale (fun t ω₀ ↦ scaleFunction b a x₀ (X t ω₀)) ℱ P :=
  hX.martingale_comp_of_eq_zero (contDiff_scaleFunction hb ha ha_pos x₀) hadp hS0
    (funext (diffusionGenerator_scaleFunction hb ha ha_pos x₀))

end ScaleHarmonicityAndDivergenceForm

section GreenKernelAndExitPotentials

/-- Feller's symmetric Dirichlet Green kernel on $[l, r]$:
$G_{l,r}(x, y) = \frac{(S(\min(x, y)) - S(l))\,(S(r) - S(\max(x, y)))}{S(r) - S(l)}$. -/
noncomputable def greenKernel (b a : ℝ → ℝ) (x₀ l r x y : ℝ) : ℝ :=
  ((scaleFunction b a x₀ (min x y) - scaleFunction b a x₀ l) *
    (scaleFunction b a x₀ r - scaleFunction b a x₀ (max x y))) /
    (scaleFunction b a x₀ r - scaleFunction b a x₀ l)

/-- Definitional function equality for `ProbabilityTheory.greenKernel`. -/
lemma greenKernel_def (b a : ℝ → ℝ) (x₀ l r : ℝ) :
    greenKernel b a x₀ l r = fun x y ↦
      ((scaleFunction b a x₀ (min x y) - scaleFunction b a x₀ l) *
        (scaleFunction b a x₀ r - scaleFunction b a x₀ (max x y))) /
        (scaleFunction b a x₀ r - scaleFunction b a x₀ l) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.greenKernel`. -/
@[grind =] lemma greenKernel_apply (b a : ℝ → ℝ) (x₀ l r x y : ℝ) :
    greenKernel b a x₀ l r x y =
      ((scaleFunction b a x₀ (min x y) - scaleFunction b a x₀ l) *
        (scaleFunction b a x₀ r - scaleFunction b a x₀ (max x y))) /
        (scaleFunction b a x₀ r - scaleFunction b a x₀ l) := rfl

/-- Dirichlet Green potential operator $(R_{l,r} \psi)(x) = \int_l^r G_{l,r}(x, y) \psi(y) m(y)\,
\mathrm{d}y$ on $[l, r]$. -/
noncomputable def diffusionGreenPotential (b a : ℝ → ℝ) (x₀ l r : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in l..r, greenKernel b a x₀ l r x y * ψ y * speedDensity b a x₀ y

/-- Definitional function equality for `ProbabilityTheory.diffusionGreenPotential`. -/
lemma diffusionGreenPotential_def (b a : ℝ → ℝ) (x₀ l r : ℝ) (ψ : ℝ → ℝ) :
    diffusionGreenPotential b a x₀ l r ψ =
      fun x ↦ ∫ y in l..r, greenKernel b a x₀ l r x y * ψ y * speedDensity b a x₀ y := rfl

/-- Pointwise evaluation of `ProbabilityTheory.diffusionGreenPotential`. -/
@[grind =] lemma greenPotential_apply (b a : ℝ → ℝ) (x₀ l r : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    diffusionGreenPotential b a x₀ l r ψ x =
      ∫ y in l..r, greenKernel b a x₀ l r x y * ψ y * speedDensity b a x₀ y := rfl

/-- The Dirichlet Green potential operator maps the zero source function to zero. -/
@[simp] lemma greenPotential_zero (b a : ℝ → ℝ) (x₀ l r : ℝ) :
    diffusionGreenPotential b a x₀ l r 0 = 0 := by ext x; simp [greenPotential_apply]

/-- Mean-exit-time potential $v_{l,r}(x) = (R_{l,r} 1)(x) = \int_l^r G_{l,r}(x, y) m(y)\,
\mathrm{d}y$ on $[l, r]$. -/
noncomputable def meanExitPotential (b a : ℝ → ℝ) (x₀ l r x : ℝ) : ℝ :=
  diffusionGreenPotential b a x₀ l r (fun _ ↦ 1) x

/-- Definitional function equality for `ProbabilityTheory.meanExitPotential`. -/
lemma meanExitPotential_def (b a : ℝ → ℝ) (x₀ l r : ℝ) :
    meanExitPotential b a x₀ l r = diffusionGreenPotential b a x₀ l r (fun _ ↦ 1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.meanExitPotential` as an interval integral against
`ProbabilityTheory.speedDensity`. -/
@[grind =] lemma meanExitPotential_apply (b a : ℝ → ℝ) (x₀ l r x : ℝ) :
    meanExitPotential b a x₀ l r x =
      ∫ y in l..r, greenKernel b a x₀ l r x y * speedDensity b a x₀ y := by
  simp [meanExitPotential, greenPotential_apply]

/-- Symmetry $G_{l,r}(x, y) = G_{l,r}(y, x)$ of `ProbabilityTheory.greenKernel`. -/
theorem greenKernel_symm (b a : ℝ → ℝ) (x₀ l r x y : ℝ) :
    greenKernel b a x₀ l r x y = greenKernel b a x₀ l r y x := by
  rw [greenKernel_apply, greenKernel_apply, min_comm, max_comm]

/-- Left-boundary vanishing $G_{l,r}(l, y) = 0$ for $y \ge l$. -/
theorem greenKernel_left_of_le (b a : ℝ → ℝ) (x₀ : ℝ) {l r y : ℝ} (hly : l ≤ y) :
    greenKernel b a x₀ l r l y = 0 := by
  rw [greenKernel_apply, min_eq_left hly, sub_self, zero_mul, zero_div]

/-- Right-boundary vanishing $G_{l,r}(r, y) = 0$ for $y \le r$. -/
theorem greenKernel_right_of_le (b a : ℝ → ℝ) (x₀ : ℝ) {l r y : ℝ} (hyr : y ≤ r) :
    greenKernel b a x₀ l r r y = 0 := by
  rw [greenKernel_apply, max_eq_left hyr, sub_self, mul_zero, zero_div]

/-- Left-boundary vanishing $G_{l,r}(l, y) = 0$ for $y \in [l, r]$. -/
theorem greenKernel_left (b a : ℝ → ℝ) (x₀ : ℝ) {l r y : ℝ} (hy : y ∈ Icc l r) :
    greenKernel b a x₀ l r l y = 0 := greenKernel_left_of_le b a x₀ hy.1

/-- Right-boundary vanishing $G_{l,r}(r, y) = 0$ for $y \in [l, r]$. -/
theorem greenKernel_right (b a : ℝ → ℝ) (x₀ : ℝ) {l r y : ℝ} (hy : y ∈ Icc l r) :
    greenKernel b a x₀ l r r y = 0 := greenKernel_right_of_le b a x₀ hy.2

/-- Nonnegativity $G_{l,r}(x, y) \ge 0$ of `ProbabilityTheory.greenKernel` on $[l, r]^2$ when
$l < r$. -/
theorem greenKernel_nonneg {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r x y : ℝ} (hlr : l < r) (hx : x ∈ Icc l r)
    (hy : y ∈ Icc l r) : 0 ≤ greenKernel b a x₀ l r x y := by
  have hs := strictMono_scaleFunction hb ha ha_pos x₀
  have hden : 0 < scaleFunction b a x₀ r - scaleFunction b a x₀ l := sub_pos.mpr (hs hlr)
  have h1 : 0 ≤ scaleFunction b a x₀ (min x y) - scaleFunction b a x₀ l :=
    sub_nonneg.mpr (hs.monotone (le_min hx.1 hy.1))
  have h2 : 0 ≤ scaleFunction b a x₀ r - scaleFunction b a x₀ (max x y) :=
    sub_nonneg.mpr (hs.monotone (max_le hx.2 hy.2))
  rw [greenKernel_apply]
  exact div_nonneg (mul_nonneg h1 h2) hden.le

/-- Strict positivity $G_{l,r}(x, y) > 0$ of `ProbabilityTheory.greenKernel` on the open square
$(l, r)^2$. -/
theorem greenKernel_pos {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    0 < greenKernel b a x₀ l r x y := by
  have hs := strictMono_scaleFunction hb ha ha_pos x₀
  have hlr : l < r := hx.1.trans hx.2
  have hden : 0 < scaleFunction b a x₀ r - scaleFunction b a x₀ l := sub_pos.mpr (hs hlr)
  have h1 : 0 < scaleFunction b a x₀ (min x y) - scaleFunction b a x₀ l :=
    sub_pos.mpr (hs (lt_min hx.1 hy.1))
  have h2 : 0 < scaleFunction b a x₀ r - scaleFunction b a x₀ (max x y) :=
    sub_pos.mpr (hs (max_lt hx.2 hy.2))
  rw [greenKernel_apply]
  exact div_pos (mul_pos h1 h2) hden

/-- Left Dirichlet boundary condition $(R_{l,r}\psi)(l) = 0$ for
`ProbabilityTheory.diffusionGreenPotential` when $l \le r$. -/
theorem greenPotential_left (b a : ℝ → ℝ) (x₀ : ℝ) {l r : ℝ} (hlr : l ≤ r) (ψ : ℝ → ℝ) :
    diffusionGreenPotential b a x₀ l r ψ l = 0 := by
  rw [greenPotential_apply]
  have hcongr : EqOn (fun y ↦ greenKernel b a x₀ l r l y * ψ y * speedDensity b a x₀ y)
      (fun _ ↦ 0) (uIcc l r) := fun y hy ↦ by
    rw [uIcc_of_le hlr] at hy; dsimp only
    rw [greenKernel_left b a x₀ hy, zero_mul, zero_mul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Right Dirichlet boundary condition $(R_{l,r}\psi)(r) = 0$ for
`ProbabilityTheory.diffusionGreenPotential` when $l \le r$. -/
theorem greenPotential_right (b a : ℝ → ℝ) (x₀ : ℝ) {l r : ℝ} (hlr : l ≤ r) (ψ : ℝ → ℝ) :
    diffusionGreenPotential b a x₀ l r ψ r = 0 := by
  rw [greenPotential_apply]
  have hcongr : EqOn (fun y ↦ greenKernel b a x₀ l r r y * ψ y * speedDensity b a x₀ y)
      (fun _ ↦ 0) (uIcc l r) := fun y hy ↦ by
    rw [uIcc_of_le hlr] at hy; dsimp only
    rw [greenKernel_right b a x₀ hy, zero_mul, zero_mul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private noncomputable def wronskianSplit (b a : ℝ → ℝ) (x₀ l r : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((scaleFunction b a x₀ r - scaleFunction b a x₀ x) /
      (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
      (∫ y in l..x, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
        ψ y * speedDensity b a x₀ y) +
    ((scaleFunction b a x₀ x - scaleFunction b a x₀ l) /
      (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
      (∫ y in x..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
        ψ y * speedDensity b a x₀ y)

/-- Two-integral Wronskian decomposition of `ProbabilityTheory.diffusionGreenPotential` for
$x \in [l, r]$: splits $\int_l^r G_{l,r}(x, y) \psi(y) m(y)\,\mathrm{d}y$ at $y = x$ into smooth
lower and upper integrals without $\min$/$\max$. -/
theorem greenPotential_eq_wronskian_split {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ l r : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x : ℝ}
    (hx : x ∈ Icc l r) :
    diffusionGreenPotential b a x₀ l r ψ x =
      ((scaleFunction b a x₀ r - scaleFunction b a x₀ x) /
          (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
          (∫ y in l..x, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
            ψ y * speedDensity b a x₀ y) +
        ((scaleFunction b a x₀ x - scaleFunction b a x₀ l) /
          (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
          (∫ y in x..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
            ψ y * speedDensity b a x₀ y) := by
  have hS_cont : Continuous (scaleFunction b a x₀) :=
    (contDiff_scaleFunction hb ha ha_pos x₀).continuous
  have hm_cont : Continuous (speedDensity b a x₀) := continuous_speedDensity hb ha ha_pos x₀
  have hG_cont : Continuous (fun y ↦ greenKernel b a x₀ l r x y * ψ y * speedDensity b a x₀ y) := by
    simp only [greenKernel_apply]; fun_prop
  rw [greenPotential_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hG_cont.intervalIntegrable (μ := volume) l x) (hG_cont.intervalIntegrable (μ := volume) x r)]
  have hleft : (∫ y in l..x, greenKernel b a x₀ l r x y * ψ y * speedDensity b a x₀ y) =
      ((scaleFunction b a x₀ r - scaleFunction b a x₀ x) /
        (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
        ∫ y in l..x, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
          ψ y * speedDensity b a x₀ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    rw [greenKernel_apply, min_eq_right hy.2, max_eq_left hy.2]; ring
  have hright : (∫ y in x..r, greenKernel b a x₀ l r x y * ψ y * speedDensity b a x₀ y) =
      ((scaleFunction b a x₀ x - scaleFunction b a x₀ l) /
        (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
        ∫ y in x..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
          ψ y * speedDensity b a x₀ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2] at hy
    rw [greenKernel_apply, min_eq_left hy.1, max_eq_right hy.1]; ring
  rw [hleft, hright]

private lemma eventuallyEq_wronskianSplit {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x : ℝ}
    (hx : x ∈ Ioo l r) :
    diffusionGreenPotential b a x₀ l r ψ =ᶠ[𝓝 x] wronskianSplit b a x₀ l r ψ := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact greenPotential_eq_wronskian_split hb ha ha_pos x₀ l r hψ ⟨hz.1.le, hz.2.le⟩

private lemma hasDerivAt_wronskianSplit {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ l r : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (z : ℝ) :
    HasDerivAt (wronskianSplit b a x₀ l r ψ)
      ((scaleDeriv b a x₀ z / (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
        ((∫ y in z..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
            ψ y * speedDensity b a x₀ y) -
          ∫ y in l..z, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
            ψ y * speedDensity b a x₀ y)) z := by
  let S := scaleFunction b a x₀
  let s' := scaleDeriv b a x₀
  let m := speedDensity b a x₀
  let Δ : ℝ := S r - S l
  have hS_cont : Continuous S := (contDiff_scaleFunction hb ha ha_pos x₀).continuous
  have hm_cont : Continuous m := continuous_speedDensity hb ha ha_pos x₀
  let g₁ : ℝ → ℝ := fun y ↦ (S y - S l) * ψ y * m y
  let g₂ : ℝ → ℝ := fun y ↦ (S r - S y) * ψ y * m y
  have hg₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
  have hI₁ : HasDerivAt (fun w ↦ ∫ y in l..w, g₁ y) (g₁ z) z :=
    hasDerivAt_integral_of_continuous hg₁ l z
  have hI₂_pre : HasDerivAt (fun w ↦ ∫ y in r..w, g₂ y) (g₂ z) z :=
    hasDerivAt_integral_of_continuous hg₂ r z
  have hI₂ : HasDerivAt (fun w ↦ ∫ y in w..r, g₂ y) (-g₂ z) z := by
    have hsym : (fun w ↦ ∫ y in w..r, g₂ y) = fun w ↦ -∫ y in r..w, g₂ y :=
      funext fun w ↦ intervalIntegral.integral_symm r w
    rw [hsym]; exact hI₂_pre.neg
  have hSd : HasDerivAt S (s' z) z := hasDerivAt_scaleFunction hb ha ha_pos x₀ z
  have hc₁ : HasDerivAt (fun w ↦ (S r - S w) / Δ) (-s' z / Δ) z := by
    simpa [zero_sub] using ((hasDerivAt_const z (S r)).sub hSd).div_const Δ
  have hc₂ : HasDerivAt (fun w ↦ (S w - S l) / Δ) (s' z / Δ) z := by
    simpa using (hSd.sub_const (S l)).div_const Δ
  have htot : HasDerivAt (wronskianSplit b a x₀ l r ψ)
      ((-s' z / Δ) * (∫ y in l..z, g₁ y) + ((S r - S z) / Δ) * g₁ z +
        ((s' z / Δ) * (∫ y in z..r, g₂ y) + ((S z - S l) / Δ) * (-g₂ z))) z :=
    (hc₁.mul hI₁).add (hc₂.mul hI₂)
  refine htot.congr_deriv ?_
  dsimp only [g₁, g₂, S, s', m, Δ]; ring

/-- First-order interior differentiability of `ProbabilityTheory.diffusionGreenPotential` on
$(l, r)$ for any continuous source $\psi$. -/
theorem differentiableAt_greenPotential {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x : ℝ}
    (hx : x ∈ Ioo l r) : DifferentiableAt ℝ (diffusionGreenPotential b a x₀ l r ψ) x :=
  (eventuallyEq_wronskianSplit hb ha ha_pos x₀ hψ hx).differentiableAt_iff.mpr
    (hasDerivAt_wronskianSplit hb ha ha_pos x₀ l r hψ x).differentiableAt

private lemma eventuallyEq_deriv_greenPotential {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {x : ℝ} (hx : x ∈ Ioo l r) :
    deriv (diffusionGreenPotential b a x₀ l r ψ) =ᶠ[𝓝 x] fun z ↦
      (scaleDeriv b a x₀ z / (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
        ((∫ y in z..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
            ψ y * speedDensity b a x₀ y) -
          ∫ y in l..z, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
            ψ y * speedDensity b a x₀ y) := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  rw [(eventuallyEq_wronskianSplit hb ha ha_pos x₀ hψ hz).deriv_eq]
  exact (hasDerivAt_wronskianSplit hb ha ha_pos x₀ l r hψ z).deriv

private lemma hasDerivAt_diff_wronskian_integrals {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} (hlr : l < r) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (x : ℝ) :
    HasDerivAt (fun z ↦
      (1 / (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
        ((∫ y in z..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
            ψ y * speedDensity b a x₀ y) -
          ∫ y in l..z, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
            ψ y * speedDensity b a x₀ y))
      (-ψ x * speedDensity b a x₀ x) x := by
  let S := scaleFunction b a x₀
  let m := speedDensity b a x₀
  let Δ : ℝ := S r - S l
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr (strictMono_scaleFunction hb ha ha_pos x₀ hlr).ne'
  have hS_cont : Continuous S := (contDiff_scaleFunction hb ha ha_pos x₀).continuous
  have hm_cont : Continuous m := continuous_speedDensity hb ha ha_pos x₀
  let g₁ : ℝ → ℝ := fun y ↦ (S y - S l) * ψ y * m y
  let g₂ : ℝ → ℝ := fun y ↦ (S r - S y) * ψ y * m y
  have hg₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
  have hI₁ : HasDerivAt (fun z ↦ ∫ y in l..z, g₁ y) (g₁ x) x :=
    hasDerivAt_integral_of_continuous hg₁ l x
  have hI₂ : HasDerivAt (fun z ↦ ∫ y in z..r, g₂ y) (-g₂ x) x := by
    have hsym : (fun z ↦ ∫ y in z..r, g₂ y) = fun z ↦ -∫ y in r..z, g₂ y :=
      funext fun z ↦ intervalIntegral.integral_symm r z
    rw [hsym]; exact (hasDerivAt_integral_of_continuous hg₂ r x).neg
  have hcomb := (hI₂.sub hI₁).const_mul (1 / Δ)
  change HasDerivAt (fun z ↦ (1 / Δ) * ((∫ y in z..r, g₂ y) - ∫ y in l..z, g₁ y)) _ x at hcomb
  refine hcomb.congr_deriv ?_
  have hsum : -g₂ x - g₁ x = -Δ * (ψ x * m x) := by dsimp only [g₁, g₂, Δ]; ring
  rw [hsum]; field_simp [hΔ]; ring

/-- Second-order interior differentiability of `ProbabilityTheory.diffusionGreenPotential` on
$(l, r)$ for any continuous source $\psi$. -/
theorem differentiableAt_deriv_greenPotential {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x : ℝ}
    (hx : x ∈ Ioo l r) : DifferentiableAt ℝ (deriv (diffusionGreenPotential b a x₀ l r ψ)) x := by
  have hlr : l < r := hx.1.trans hx.2
  have hev := eventuallyEq_deriv_greenPotential hb ha ha_pos x₀ hψ hx
  rw [hev.differentiableAt_iff]
  have hs := (hasDerivAt_scaleDeriv hb ha ha_pos x₀ x).differentiableAt
  have hq := (hasDerivAt_diff_wronskian_integrals hb ha ha_pos x₀ hlr hψ x).differentiableAt
  have heq_fn : (fun z ↦
      (scaleDeriv b a x₀ z / (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
        ((∫ y in z..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
            ψ y * speedDensity b a x₀ y) -
          ∫ y in l..z, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
            ψ y * speedDensity b a x₀ y)) =
      fun z ↦ scaleDeriv b a x₀ z * ((1 / (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
        ((∫ y in z..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
            ψ y * speedDensity b a x₀ y) -
          ∫ y in l..z, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
            ψ y * speedDensity b a x₀ y)) := by ext z; ring
  rw [heq_fn]
  exact hs.mul hq

/-- Dirichlet Poisson inversion on $(l, r)$: for continuous coefficients $b, a$ with $a > 0$ and any
continuous source $\psi$, $u = R_{l,r}\psi$ satisfies $-(\mathcal{L}_{b,a} u)(x) = \psi(x)$ at every
interior point $x \in (l, r)$. -/
theorem neg_diffusionGenerator_greenPotential {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x : ℝ}
    (hx : x ∈ Ioo l r) :
    -diffusionGenerator b a (diffusionGreenPotential b a x₀ l r ψ) x = ψ x := by
  have hlr : l < r := hx.1.trans hx.2
  let u := diffusionGreenPotential b a x₀ l r ψ
  have hu₂ : DifferentiableAt ℝ (deriv u) x :=
    differentiableAt_deriv_greenPotential hb ha ha_pos x₀ hψ hx
  rw [diffusionGenerator_eq_divergence_form_of_differentiableAt hb ha ha_pos x₀ hu₂]
  have hev_q : (fun z ↦ deriv u z / scaleDeriv b a x₀ z) =ᶠ[𝓝 x] fun z ↦
      (1 / (scaleFunction b a x₀ r - scaleFunction b a x₀ l)) *
        ((∫ y in z..r, (scaleFunction b a x₀ r - scaleFunction b a x₀ y) *
            ψ y * speedDensity b a x₀ y) -
          ∫ y in l..z, (scaleFunction b a x₀ y - scaleFunction b a x₀ l) *
            ψ y * speedDensity b a x₀ y) := by
    filter_upwards [eventuallyEq_deriv_greenPotential hb ha ha_pos x₀ hψ hx] with z hz
    have hs_ne : scaleDeriv b a x₀ z ≠ 0 := scaleDeriv_ne_zero b a x₀ z
    dsimp only [u]; rw [hz]; field_simp [hs_ne]
  rw [hev_q.deriv_eq, (hasDerivAt_diff_wronskian_integrals hb ha ha_pos x₀ hlr hψ x).deriv]
  have hm_ne : speedDensity b a x₀ x ≠ 0 := speedDensity_ne_zero b x₀ (ha_pos x)
  field_simp [hm_ne]

/-- Left boundary condition $v_{l,r}(l) = 0$ for `ProbabilityTheory.meanExitPotential`. -/
theorem meanExitPotential_left (b a : ℝ → ℝ) (x₀ : ℝ) {l r : ℝ} (hlr : l ≤ r) :
    meanExitPotential b a x₀ l r l = 0 := greenPotential_left b a x₀ hlr (fun _ ↦ 1)

/-- Right boundary condition $v_{l,r}(r) = 0$ for `ProbabilityTheory.meanExitPotential`. -/
theorem meanExitPotential_right (b a : ℝ → ℝ) (x₀ : ℝ) {l r : ℝ} (hlr : l ≤ r) :
    meanExitPotential b a x₀ l r r = 0 := greenPotential_right b a x₀ hlr (fun _ ↦ 1)

/-- Strict interior positivity $v_{l,r}(x) > 0$ of `ProbabilityTheory.meanExitPotential` on
$(l, r)$. -/
theorem meanExitPotential_pos {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r x : ℝ} (hx : x ∈ Ioo l r) :
    0 < meanExitPotential b a x₀ l r x := by
  have hlr : l < r := hx.1.trans hx.2
  have hS_cont : Continuous (scaleFunction b a x₀) :=
    (contDiff_scaleFunction hb ha ha_pos x₀).continuous
  have hm_cont : Continuous (speedDensity b a x₀) := continuous_speedDensity hb ha ha_pos x₀
  have hcont : Continuous (fun y ↦ greenKernel b a x₀ l r x y * speedDensity b a x₀ y) := by
    simp only [greenKernel_apply]; fun_prop
  rw [meanExitPotential_apply]
  refine intervalIntegral.integral_pos hlr hcont.continuousOn (fun y hy ↦ ?_)
    ⟨x, ⟨hx.1.le, hx.2.le⟩, mul_pos (greenKernel_pos hb ha ha_pos x₀ hx hx)
      (speedDensity_pos b x₀ (ha_pos x))⟩
  exact mul_nonneg (greenKernel_nonneg hb ha ha_pos x₀ hlr ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2⟩)
    (speedDensity_pos b x₀ (ha_pos y)).le

/-- Interior Poisson equation $(\mathcal{L}_{b,a} v_{l,r})(x) = -1$ for
`ProbabilityTheory.meanExitPotential` on $(l, r)$. -/
theorem diffusionGenerator_meanExitPotential {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ z, 0 < a z) (x₀ : ℝ) {l r x : ℝ} (hx : x ∈ Ioo l r) :
    diffusionGenerator b a (meanExitPotential b a x₀ l r) x = -1 := by
  have h := neg_diffusionGenerator_greenPotential hb ha ha_pos x₀
    (ψ := fun _ ↦ 1) continuous_const hx
  rw [meanExitPotential_def]; linarith

/-- Closed-form standard Brownian mean-exit-time potential ($b \equiv 0$, $a \equiv 1$): for
$l < r$ and $x \in [l, r]$, $v_{l,r}(x) = (x - l)(r - x)$. -/
theorem meanExitPotential_zero_drift_unit_var (x₀ : ℝ) {l r x : ℝ} (hlr : l < r)
    (hx : x ∈ Icc l r) : meanExitPotential 0 (fun _ ↦ 1) x₀ l r x = (x - l) * (r - x) := by
  have h0_eq : (0 : ℝ → ℝ) = fun _ ↦ 0 := rfl
  rw [meanExitPotential_def, h0_eq, greenPotential_eq_wronskian_split continuous_const
    continuous_const (fun _ ↦ zero_lt_one) x₀ l r continuous_const hx, ← h0_eq]
  have hm : ∀ y, speedDensity 0 (fun _ ↦ 1) x₀ y = 2 := fun y ↦ by simp [speedDensity_apply]
  simp only [scaleFunction_zero_drift, hm, mul_one]
  have hi1 : (∫ y in l..x, ((y - x₀) - (l - x₀)) * 2) = (x - l) ^ 2 := by
    have hd : ∀ y ∈ uIcc l x, HasDerivAt (fun y ↦ (y - l) ^ 2) (((y - x₀) - (l - x₀)) * 2) y :=
      fun y _ ↦ (HasDerivAt.pow ((hasDerivAt_id y).sub_const l) 2).congr_deriv (by dsimp; ring)
    have hc : Continuous (fun y ↦ ((y - x₀) - (l - x₀)) * 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable (μ := volume) l x)]; ring
  have hi2 : (∫ y in x..r, ((r - x₀) - (y - x₀)) * 2) = (r - x) ^ 2 := by
    have hd : ∀ y ∈ uIcc x r, HasDerivAt (fun y ↦ -(r - y) ^ 2) (((r - x₀) - (y - x₀)) * 2) y :=
      fun y _ ↦ ((HasDerivAt.pow ((hasDerivAt_const y r).sub (hasDerivAt_id y)) 2).neg).congr_deriv
        (by dsimp; ring)
    have hc : Continuous (fun y ↦ ((r - x₀) - (y - x₀)) * 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable (μ := volume) x r)]; ring
  rw [hi1, hi2]
  have hrl : (r - x₀) - (l - x₀) ≠ 0 := by linarith
  field_simp [hrl]; ring

/-- Closed-form two-point exit probability for Brownian motion with nonzero constant drift
$b_0 \ne 0$ and nonzero constant volatility $\sigma_0 \ne 0$:
$u_{l,r}(x) = \frac{1 - \exp(-2 b_0 (x - l) / \sigma_0^2)}{1 - \exp(-2 b_0 (r - l) / \sigma_0^2)}$.
-/
theorem harmonicExitProb_const_drift_const_vol {b₀ σ₀ : ℝ} (hb₀ : b₀ ≠ 0) (hσ₀ : σ₀ ≠ 0)
    (x₀ l r x : ℝ) :
    harmonicExitProb (fun _ ↦ b₀) (fun _ ↦ σ₀ ^ 2) x₀ l r x =
      (1 - Real.exp (-2 * b₀ * (x - l) / σ₀ ^ 2)) /
        (1 - Real.exp (-2 * b₀ * (r - l) / σ₀ ^ 2)) := by
  have hσ_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
  rw [harmonicExitProb_basepoint_invariant continuous_const continuous_const
    (fun _ ↦ hσ_pos) l x₀ l r x, harmonicExitProb_apply, scaleFunction_self, sub_zero, sub_zero]
  let κ : ℝ := -2 * b₀ / σ₀ ^ 2
  have hκ : κ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hb₀) hσ_pos.ne'
  have hs' : ∀ y, scaleDeriv (fun _ ↦ b₀) (fun _ ↦ σ₀ ^ 2) l y = Real.exp (κ * (y - l)) :=
    fun y ↦ by
      rw [scaleDeriv_apply, intervalIntegral.integral_const, smul_eq_mul]
      congr 1; dsimp [κ]; ring
  have hS : ∀ z, scaleFunction (fun _ ↦ b₀) (fun _ ↦ σ₀ ^ 2) l z =
      (1 - Real.exp (κ * (z - l))) / (-κ) := fun z ↦ by
    rw [scaleFunction_apply]
    simp_rw [hs']
    let F : ℝ → ℝ := fun y ↦ Real.exp (κ * (y - l)) / κ
    have hd : ∀ y ∈ uIcc l z, HasDerivAt F (Real.exp (κ * (y - l))) y := fun y _ ↦ by
      have hlin : HasDerivAt (fun y ↦ κ * (y - l)) κ y := by
        simpa using ((hasDerivAt_id y).sub_const l).const_mul κ
      have hexp := ((Real.hasDerivAt_exp (κ * (y - l))).comp y hlin).div_const κ
      exact hexp.congr_deriv (by field_simp [hκ])
    have hc : Continuous (fun y ↦ Real.exp (κ * (y - l))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (μ := volume) l z)]
    dsimp [F]
    have hl0 : κ * (l - l) = 0 := by ring
    rw [hl0, Real.exp_zero]; field_simp [hκ]; ring
  rw [hS x, hS r]
  have hnk : -κ ≠ 0 := neg_ne_zero.mpr hκ
  have hdiv : (1 - Real.exp (κ * (x - l))) / (-κ) / ((1 - Real.exp (κ * (r - l))) / (-κ)) =
      (1 - Real.exp (κ * (x - l))) / (1 - Real.exp (κ * (r - l))) :=
    div_div_div_cancel_right₀ hnk _ _
  rw [hdiv]
  have hx_eq : κ * (x - l) = -2 * b₀ * (x - l) / σ₀ ^ 2 := by dsimp [κ]; ring
  have hr_eq : κ * (r - l) = -2 * b₀ * (r - l) / σ₀ ^ 2 := by dsimp [κ]; ring
  rw [hx_eq, hr_eq]

end GreenKernelAndExitPotentials

end ProbabilityTheory
