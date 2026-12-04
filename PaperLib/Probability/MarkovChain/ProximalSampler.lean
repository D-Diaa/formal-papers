/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.Renyi.DataProcessing
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# The Proximal Sampler Markov Kernel on Euclidean Spaces

This module formalizes the proximal sampler (alternating Gibbs sampler on the Gaussian-augmented
target distribution) on a finite-dimensional real inner product space `E`.

Given a target density `p : E → ℝ≥0∞` with `∫⁻ x, p x = 1` and a step size `h > 0`, we augment
`π = volume.withDensity p` with `Y | X = x ~ N(x, h I_E)`, whose transition density is
`g_h(x, y) = (2πh)^(-d/2) exp(-‖y - x‖² / (2h)) = K_{h/2}(y - x)`. One step alternates:
1. the forward Gaussian kernel `isotropicGaussianKernel h hh` sending `x ↦ N(x, h I_E)`;
2. the backward restricted Gaussian oracle (RGO) kernel `proximalBackwardKernel p hp h hh`,
   the regular conditional law of `X` given `Y = y` with density proportional to
   `x ↦ p(x) g_h(x, y)`.

Since `0 < g_h(x, y) ≤ (2πh)^(-d/2)` everywhere, the marginal `Y`-density
`proximalYDensity p h y = ∫⁻ x, p(x) g_h(x, y) dx` satisfies `0 < proximalYDensity p h y < ⊤`
for every `y ∈ E` whenever `∫⁻ x, p x = 1` and `h > 0`.

## Main declarations

* `ProbabilityTheory.isotropicGaussianDensity`, `ProbabilityTheory.isotropicGaussianMeasure`,
  `ProbabilityTheory.isotropicGaussianKernel`: Gaussian transition density, measure, and kernel.
* `ProbabilityTheory.proximalJointDensity`, `ProbabilityTheory.proximalJointMeasure`,
  `ProbabilityTheory.proximalYDensity`: augmented joint law and `Y`-marginal density.
* `ProbabilityTheory.proximalBackwardKernel`, `ProbabilityTheory.proximalSamplerKernel`:
  backward RGO kernel and composed one-step proximal sampler kernel.
* `ProbabilityTheory.proximalSamplerKernel_comp_target`,
  `ProbabilityTheory.proximalSamplerKernel_reversible`,
  `ProbabilityTheory.map_swap_compProd_proximalSamplerKernel`: stationarity and reversibility.
* `ProbabilityTheory.renyiDiv_proximalSamplerKernel_le_forward`,
  `ProbabilityTheory.renyiDiv_proximalSamplerKernel_le`,
  `ProbabilityTheory.fDiv_proximalSamplerKernel_le_forward`,
  `ProbabilityTheory.fDiv_proximalSamplerKernel_le`: data-processing monotonicity in Rényi and
  convex `f`-divergences.
* `ProbabilityTheory.exists_real_gaussian_proximalSampler_witness`: non-vacuity witness on `ℝ`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal NNReal ProbabilityTheory ContDiff

namespace ProbabilityTheory

/-! ### Section 1: Isotropic Gaussian density, measure, and forward Markov kernel -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The isotropic Gaussian transition density of `N(x, h I_E)` evaluated at `y`, defined via the
Euclidean heat kernel at time `h / 2`. It is meaningful for `h > 0`. -/
def isotropicGaussianDensity (h : ℝ) (x y : E) : ℝ :=
  TauCeti.heatKernel (h / 2) (y - x)

/-- Definitional unfolding of `isotropicGaussianDensity`. -/
theorem isotropicGaussianDensity_def (h : ℝ) (x y : E) :
    isotropicGaussianDensity h x y = TauCeti.heatKernel (h / 2) (y - x) := by rfl

/-- Explicit Gaussian formula for `isotropicGaussianDensity`. -/
theorem isotropicGaussianDensity_apply (h : ℝ) (x y : E) :
    isotropicGaussianDensity h x y =
      (2 * Real.pi * h) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / (2 * h)) := by
  rw [isotropicGaussianDensity_def, TauCeti.heatKernel_apply]
  have h1 : 4 * Real.pi * (h / 2) = 2 * Real.pi * h := by ring
  have h2 : 4 * (h / 2) = 2 * h := by ring
  rw [h1, h2]

/-- The isotropic Gaussian transition density is strictly positive for `h > 0`. -/
theorem isotropicGaussianDensity_pos {h : ℝ} (hh : 0 < h) (x y : E) :
    0 < isotropicGaussianDensity h x y := by
  rw [isotropicGaussianDensity_def]
  exact TauCeti.heatKernel_pos (half_pos hh) (y - x)

/-- Pointwise upper bound on the isotropic Gaussian transition density. -/
theorem isotropicGaussianDensity_le {h : ℝ} (hh : 0 < h) (x y : E) :
    isotropicGaussianDensity h x y ≤ (2 * Real.pi * h) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [isotropicGaussianDensity_def]
  have hle := TauCeti.heatKernel_le (half_pos hh) (y - x)
  have h1 : 4 * Real.pi * (h / 2) = 2 * Real.pi * h := by ring
  simpa [h1] using hle

/-- The isotropic Gaussian transition density is symmetric in its two arguments. -/
theorem isotropicGaussianDensity_symm (h : ℝ) (x y : E) :
    isotropicGaussianDensity h x y = isotropicGaussianDensity h y x := by
  rw [isotropicGaussianDensity_def, isotropicGaussianDensity_def, ← neg_sub x y,
    TauCeti.heatKernel_neg]

/-- Joint continuity of the isotropic Gaussian transition density on `E × E`. -/
theorem continuous_isotropicGaussianDensity (h : ℝ) :
    Continuous (fun z : E × E ↦ isotropicGaussianDensity h z.1 z.2) :=
  (TauCeti.contDiff_heatKernel (k := (⊤ : WithTop ℕ∞)) (h / 2)).continuous.comp
    (continuous_snd.sub continuous_fst)

/-- Joint density of the Gaussian-augmented target `(X, Y)` with `X ~ p` and
`Y | X = x ~ N(x, h I_E)`. -/
def proximalJointDensity (p : E → ℝ≥0∞) (h : ℝ) (z : E × E) : ℝ≥0∞ :=
  p z.1 * ENNReal.ofReal (isotropicGaussianDensity h z.1 z.2)

/-- Definitional unfolding of `proximalJointDensity`. -/
theorem proximalJointDensity_def (p : E → ℝ≥0∞) (h : ℝ) (z : E × E) :
    proximalJointDensity p h z =
      p z.1 * ENNReal.ofReal (isotropicGaussianDensity h z.1 z.2) := by rfl

end Density

section GaussianKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Joint measurability of the isotropic Gaussian transition density on `E × E`. -/
theorem measurable_isotropicGaussianDensity (h : ℝ) :
    Measurable (fun z : E × E ↦ isotropicGaussianDensity h z.1 z.2) :=
  (continuous_isotropicGaussianDensity h).measurable

private lemma measurable_ofReal_gaussian_right (h : ℝ) (x : E) :
    Measurable (fun y : E ↦ ENNReal.ofReal (isotropicGaussianDensity h x y)) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_isotropicGaussianDensity h).comp (measurable_const.prodMk measurable_id))

private lemma measurable_ofReal_gaussian_left (h : ℝ) (y : E) :
    Measurable (fun x : E ↦ ENNReal.ofReal (isotropicGaussianDensity h x y)) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_isotropicGaussianDensity h).comp (measurable_id.prodMk measurable_const))

/-- Integrability of `y ↦ isotropicGaussianDensity h x y` for `h > 0`. -/
theorem integrable_isotropicGaussianDensity {h : ℝ} (hh : 0 < h) (x : E) :
    Integrable (fun y : E ↦ isotropicGaussianDensity h x y) := by
  simpa [isotropicGaussianDensity_def] using
    (TauCeti.integrable_heatKernel (half_pos hh)).comp_sub_right x

/-- Total Bochner integral of `y ↦ isotropicGaussianDensity h x y` equals `1`. -/
theorem integral_isotropicGaussianDensity {h : ℝ} (hh : 0 < h) (x : E) :
    ∫ y : E, isotropicGaussianDensity h x y = 1 := by
  simp_rw [isotropicGaussianDensity_def]
  rw [integral_sub_right_eq_self (TauCeti.heatKernel (h / 2)) x]
  exact TauCeti.integral_heatKernel (half_pos hh)

/-- Total Lebesgue integral of `y ↦ ENNReal.ofReal (isotropicGaussianDensity h x y)` equals `1`. -/
theorem lintegral_isotropicGaussianDensity {h : ℝ} (hh : 0 < h) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (isotropicGaussianDensity h x y) = 1 := by
  have hnn : 0 ≤ᵐ[volume] (fun y : E ↦ isotropicGaussianDensity h x y) :=
    Filter.Eventually.of_forall fun y ↦ (isotropicGaussianDensity_pos hh x y).le
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_isotropicGaussianDensity hh x) hnn,
    integral_isotropicGaussianDensity hh x, ENNReal.ofReal_one]

/-- The isotropic Gaussian probability measure `N(x, h I_E)` with density
`y ↦ ENNReal.ofReal (isotropicGaussianDensity h x y)` relative to Lebesgue measure. -/
def isotropicGaussianMeasure (h : ℝ) (x : E) : Measure E :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (isotropicGaussianDensity h x y))

/-- Definitional unfolding of `isotropicGaussianMeasure`. -/
theorem isotropicGaussianMeasure_def (h : ℝ) (x : E) :
    isotropicGaussianMeasure h x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (isotropicGaussianDensity h x y)) := by rfl

/-- Evaluation of `isotropicGaussianMeasure` on a measurable set. -/
theorem isotropicGaussianMeasure_apply (h : ℝ) (x : E) {s : Set E} (hs : MeasurableSet s) :
    isotropicGaussianMeasure h x s =
      ∫⁻ y in s, ENNReal.ofReal (isotropicGaussianDensity h x y) := by
  rw [isotropicGaussianMeasure_def, withDensity_apply _ hs]

/-- For `h > 0`, `isotropicGaussianMeasure h x` is a probability measure. -/
theorem isProbabilityMeasure_isotropicGaussianMeasure {h : ℝ} (hh : 0 < h) (x : E) :
    IsProbabilityMeasure (isotropicGaussianMeasure h x) := by
  refine ⟨?_⟩
  rw [isotropicGaussianMeasure_apply h x .univ, Measure.restrict_univ]
  exact lintegral_isotropicGaussianDensity hh x

/-- The forward isotropic Gaussian Markov kernel `x ↦ N(x, h I_E)` for step size `h > 0`. -/
def isotropicGaussianKernel (h : ℝ) (_hh : 0 < h) : Kernel E E :=
  Kernel.withDensity (Kernel.const E volume)
    (fun x y ↦ ENNReal.ofReal (isotropicGaussianDensity h x y))

/-- Definitional unfolding of `isotropicGaussianKernel`. -/
theorem isotropicGaussianKernel_def (h : ℝ) (hh : 0 < h) :
    isotropicGaussianKernel (E := E) h hh =
      Kernel.withDensity (Kernel.const E volume)
        (fun x y ↦ ENNReal.ofReal (isotropicGaussianDensity h x y)) := by rfl

/-- Pointwise evaluation of `isotropicGaussianKernel`. -/
@[simp]
theorem isotropicGaussianKernel_apply (h : ℝ) (hh : 0 < h) (x : E) :
    isotropicGaussianKernel h hh x = isotropicGaussianMeasure h x := by
  rw [isotropicGaussianKernel_def, Kernel.withDensity_apply]
  · rfl
  · exact ENNReal.measurable_ofReal.comp (measurable_isotropicGaussianDensity h)

/-- The forward isotropic Gaussian kernel is a Markov kernel. -/
instance isMarkovKernel_isotropicGaussianKernel (h : ℝ) (hh : 0 < h) :
    IsMarkovKernel (isotropicGaussianKernel (E := E) h hh) := by
  refine ⟨fun x ↦ ?_⟩
  rw [isotropicGaussianKernel_apply]
  exact isProbabilityMeasure_isotropicGaussianMeasure hh x

end GaussianKernel

/-! ### Section 2: Proximal joint measure, marginal `Y`-density, and backward RGO kernel -/

section ProximalKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Measurability of `proximalJointDensity` when the target density `p` is measurable. -/
theorem measurable_proximalJointDensity {p : E → ℝ≥0∞} (hp : Measurable p) (h : ℝ) :
    Measurable (proximalJointDensity p h) :=
  (hp.comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp (measurable_isotropicGaussianDensity h))

/-- Joint distribution of `(X, Y)` on `E × E` for target density `p` and step size `h`. -/
def proximalJointMeasure (p : E → ℝ≥0∞) (h : ℝ) : Measure (E × E) :=
  (volume.prod volume).withDensity (proximalJointDensity p h)

/-- Definitional unfolding of `proximalJointMeasure`. -/
theorem proximalJointMeasure_def (p : E → ℝ≥0∞) (h : ℝ) :
    proximalJointMeasure p h = (volume.prod volume).withDensity (proximalJointDensity p h) := by rfl

/-- Evaluation of `proximalJointMeasure` on a measurable subset of `E × E`. -/
theorem proximalJointMeasure_apply (p : E → ℝ≥0∞) (h : ℝ) {s : Set (E × E)}
    (hs : MeasurableSet s) :
    proximalJointMeasure p h s = ∫⁻ z in s, proximalJointDensity p h z ∂(volume.prod volume) := by
  rw [proximalJointMeasure_def, withDensity_apply _ hs]

/-- Marginal Lebesgue density of the auxiliary variable `Y = X + √h Z`,
`p_Y(y) = ∫⁻ x, p(x) g_h(x, y) dx`. -/
def proximalYDensity (p : E → ℝ≥0∞) (h : ℝ) (y : E) : ℝ≥0∞ :=
  ∫⁻ x, p x * ENNReal.ofReal (isotropicGaussianDensity h x y)

/-- Definitional unfolding of `proximalYDensity`. -/
theorem proximalYDensity_def (p : E → ℝ≥0∞) (h : ℝ) (y : E) :
    proximalYDensity p h y = ∫⁻ x, p x * ENNReal.ofReal (isotropicGaussianDensity h x y) := by rfl

/-- Measurability of the marginal density `proximalYDensity`. -/
theorem measurable_proximalYDensity {p : E → ℝ≥0∞} (hp : Measurable p) (h : ℝ) :
    Measurable (proximalYDensity p h) := by
  change Measurable (fun y : E ↦ ∫⁻ x : E, proximalJointDensity p h (x, y))
  exact Measurable.lintegral_prod_left (f := fun x y ↦ proximalJointDensity p h (x, y))
    (measurable_proximalJointDensity hp h)

/-- The first marginal of `proximalJointMeasure p h` is `volume.withDensity p`. -/
@[simp]
theorem fst_proximalJointMeasure {p : E → ℝ≥0∞} (hp : Measurable p) {h : ℝ} (hh : 0 < h) :
    (proximalJointMeasure p h).fst = volume.withDensity p := by
  ext A hA
  rw [Measure.fst_apply hA, proximalJointMeasure_apply p h (measurable_fst hA),
    withDensity_apply _ hA]
  have hpre : (Prod.fst ⁻¹' A : Set (E × E)) = A ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (measurable_proximalJointDensity hp h).aemeasurable]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  simp_rw [proximalJointDensity_def]
  rw [lintegral_const_mul _ (measurable_ofReal_gaussian_right h x),
    lintegral_isotropicGaussianDensity hh x, mul_one]

/-- The second marginal of `proximalJointMeasure p h` has density `proximalYDensity p h`. -/
@[simp]
theorem snd_proximalJointMeasure {p : E → ℝ≥0∞} (hp : Measurable p) (h : ℝ) :
    (proximalJointMeasure p h).snd = volume.withDensity (proximalYDensity p h) := by
  ext B hB
  rw [Measure.snd_apply hB, proximalJointMeasure_apply p h (measurable_snd hB),
    withDensity_apply _ hB]
  have hpre : (Prod.snd ⁻¹' B : Set (E × E)) = Set.univ ×ˢ B := by ext ⟨x, y⟩; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm _ (measurable_proximalJointDensity hp h).aemeasurable]
  rfl

/-- Pushing `volume.withDensity p` forward along `isotropicGaussianKernel h hh` yields
`volume.withDensity (proximalYDensity p h)`. -/
theorem isotropicGaussianKernel_comp_withDensity {p : E → ℝ≥0∞} (hp : Measurable p)
    {h : ℝ} (hh : 0 < h) :
    isotropicGaussianKernel h hh ∘ₘ volume.withDensity p =
      volume.withDensity (proximalYDensity p h) := by
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), withDensity_apply _ hB,
    lintegral_withDensity_eq_lintegral_mul _ hp (Kernel.measurable_coe _ hB)]
  have hker : ∀ x : E,
      p x * isotropicGaussianKernel h hh x B =
        ∫⁻ y in B, p x * ENNReal.ofReal (isotropicGaussianDensity h x y) := fun x ↦ by
    rw [isotropicGaussianKernel_apply, isotropicGaussianMeasure_apply h x hB,
      ← lintegral_const_mul (p x) (measurable_ofReal_gaussian_right h x)]
  simp_rw [Pi.mul_apply, hker]
  have hmeas : AEMeasurable
      (Function.uncurry fun x y : E ↦
        p x * ENNReal.ofReal (isotropicGaussianDensity h x y))
      (volume.prod (volume.restrict B)) :=
    (measurable_proximalJointDensity hp h).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  rfl

/-- The second marginal of `proximalJointMeasure p h` coincides with the push-forward of the
target measure along `isotropicGaussianKernel h hh`. -/
theorem snd_proximalJointMeasure_eq_comp {p : E → ℝ≥0∞} (hp : Measurable p)
    {h : ℝ} (hh : 0 < h) :
    (proximalJointMeasure p h).snd = isotropicGaussianKernel h hh ∘ₘ volume.withDensity p := by
  rw [snd_proximalJointMeasure hp h, isotropicGaussianKernel_comp_withDensity hp hh]

/-- Total mass conservation for the marginal density `proximalYDensity`. -/
theorem lintegral_proximalYDensity {p : E → ℝ≥0∞} (hp : Measurable p) {h : ℝ} (hh : 0 < h) :
    ∫⁻ y, proximalYDensity p h y = ∫⁻ x, p x := by
  have h1 : (proximalJointMeasure p h).snd Set.univ = (proximalJointMeasure p h).fst Set.univ := by
    rw [Measure.snd_apply .univ, Measure.fst_apply .univ]; rfl
  rw [snd_proximalJointMeasure hp h, fst_proximalJointMeasure hp hh,
    withDensity_apply _ .univ, withDensity_apply _ .univ, Measure.restrict_univ] at h1
  exact h1

/-- If `∫⁻ x, p x = 1` and `h > 0`, the marginal density `proximalYDensity p h y` is strictly
positive at every `y ∈ E`. -/
theorem proximalYDensity_pos {p : E → ℝ≥0∞} (hp : Measurable p) (hp1 : ∫⁻ x, p x = 1)
    {h : ℝ} (hh : 0 < h) (y : E) :
    0 < proximalYDensity p h y := by
  rw [pos_iff_ne_zero]
  intro hzero
  rw [proximalYDensity_def] at hzero
  have hae : (fun x : E ↦ p x * ENNReal.ofReal (isotropicGaussianDensity h x y)) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff (hp.mul (measurable_ofReal_gaussian_left h y))).mp hzero
  have hp0 : p =ᵐ[volume] 0 := by
    filter_upwards [hae] with x hx
    exact (mul_eq_zero.mp hx).resolve_right
      (ENNReal.ofReal_pos.mpr (isotropicGaussianDensity_pos hh x y)).ne'
  have hint0 : ∫⁻ x, p x = 0 := by rw [lintegral_congr_ae hp0]; simp
  exact one_ne_zero (hp1.symm.trans hint0)

/-- If `∫⁻ x, p x = 1` and `h > 0`, the marginal density `proximalYDensity p h y` is uniformly
bounded above and hence finite at every `y ∈ E`. -/
theorem proximalYDensity_lt_top {p : E → ℝ≥0∞} (hp1 : ∫⁻ x, p x = 1)
    {h : ℝ} (hh : 0 < h) (y : E) :
    proximalYDensity p h y < ⊤ := by
  let c : ℝ := (2 * Real.pi * h) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hle : proximalYDensity p h y ≤ ENNReal.ofReal c := by
    rw [proximalYDensity_def]
    calc
      ∫⁻ x, p x * ENNReal.ofReal (isotropicGaussianDensity h x y)
          ≤ ∫⁻ x, p x * ENNReal.ofReal c := by
            refine lintegral_mono fun x ↦ ?_
            gcongr
            exact isotropicGaussianDensity_le hh x y
      _ = (∫⁻ x, p x) * ENNReal.ofReal c := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal c := by rw [hp1, one_mul]
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma measurable_target_mul_gaussian {p : E → ℝ≥0∞} (hp : Measurable p) (h : ℝ) (y : E) :
    Measurable (fun x : E ↦ p x * ENNReal.ofReal (isotropicGaussianDensity h x y)) :=
  hp.mul (measurable_ofReal_gaussian_left h y)

private lemma measurable_proximalBackwardDensity {p : E → ℝ≥0∞} (hp : Measurable p) (h : ℝ) :
    Measurable (Function.uncurry fun y x : E ↦
      (proximalYDensity p h y)⁻¹ *
        (p x * ENNReal.ofReal (isotropicGaussianDensity h x y))) :=
  ((measurable_proximalYDensity hp h).comp measurable_fst).inv.mul
    ((hp.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp
        ((measurable_isotropicGaussianDensity h).comp measurable_swap)))

/-- The backward restricted Gaussian oracle (RGO) Markov kernel associated with target density `p`
and step size `h > 0`. On `{y | 0 < p_Y(y) < ⊤}` it has density `x ↦ p_Y(y)⁻¹ * p(x) * g_h(x, y)`
relative to Lebesgue measure, falling back to `isotropicGaussianKernel h hh` outside that set so
that it is unconditionally a Markov kernel. -/
def proximalBackwardKernel (p : E → ℝ≥0∞) (hp : Measurable p) (h : ℝ) (hh : 0 < h) :
    Kernel E E :=
  let : DecidablePred (· ∈ {a : E | (0 : ℝ≥0∞) < proximalYDensity p h a} ∩
      {a : E | proximalYDensity p h a < (⊤ : ℝ≥0∞)}) := Classical.decPred _
  Kernel.piecewise
    (s := {a : E | (0 : ℝ≥0∞) < proximalYDensity p h a} ∩
      {a : E | proximalYDensity p h a < (⊤ : ℝ≥0∞)})
    (hs := (measurableSet_lt measurable_const (measurable_proximalYDensity hp h)).inter
      (measurableSet_lt (measurable_proximalYDensity hp h) measurable_const))
    (Kernel.withDensity (Kernel.const E volume)
      (fun y x ↦ (proximalYDensity p h y)⁻¹ *
        (p x * ENNReal.ofReal (isotropicGaussianDensity h x y))))
    (isotropicGaussianKernel h hh)

/-- Definitional unfolding of `proximalBackwardKernel`. -/
theorem proximalBackwardKernel_def (p : E → ℝ≥0∞) (hp : Measurable p) (h : ℝ) (hh : 0 < h) :
    let : DecidablePred (· ∈ {a : E | (0 : ℝ≥0∞) < proximalYDensity p h a} ∩
        {a : E | proximalYDensity p h a < (⊤ : ℝ≥0∞)}) := Classical.decPred _
    proximalBackwardKernel p hp h hh =
      Kernel.piecewise
        (s := {a : E | (0 : ℝ≥0∞) < proximalYDensity p h a} ∩
          {a : E | proximalYDensity p h a < (⊤ : ℝ≥0∞)})
        (hs := (measurableSet_lt measurable_const (measurable_proximalYDensity hp h)).inter
          (measurableSet_lt (measurable_proximalYDensity hp h) measurable_const))
        (Kernel.withDensity (Kernel.const E volume)
          (fun y x ↦ (proximalYDensity p h y)⁻¹ *
            (p x * ENNReal.ofReal (isotropicGaussianDensity h x y))))
        (isotropicGaussianKernel h hh) := by rfl

/-- The backward RGO kernel is unconditionally a Markov kernel. -/
instance isMarkovKernel_proximalBackwardKernel (p : E → ℝ≥0∞) (hp : Measurable p)
    (h : ℝ) (hh : 0 < h) :
    IsMarkovKernel (proximalBackwardKernel p hp h hh) := by
  let : DecidablePred (· ∈ {a : E | (0 : ℝ≥0∞) < proximalYDensity p h a} ∩
      {a : E | proximalYDensity p h a < (⊤ : ℝ≥0∞)}) := Classical.decPred _
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [proximalBackwardKernel_def, Kernel.piecewise_apply]
  split_ifs with hy
  · rw [Kernel.withDensity_apply _ (measurable_proximalBackwardDensity hp h),
      Kernel.const_apply, withDensity_apply _ .univ, Measure.restrict_univ,
      lintegral_const_mul _ (measurable_target_mul_gaussian hp h y),
      ← proximalYDensity_def]
    exact ENNReal.inv_mul_cancel hy.1.ne' hy.2.ne
  · exact measure_univ

/-- Exact Bayes density formula for `proximalBackwardKernel` at every `y ∈ E` when
`∫⁻ x, p x = 1` and `h > 0`. -/
theorem proximalBackwardKernel_apply {p : E → ℝ≥0∞} (hp : Measurable p) (hp1 : ∫⁻ x, p x = 1)
    {h : ℝ} (hh : 0 < h) (y : E) :
    proximalBackwardKernel p hp h hh y =
      volume.withDensity (fun x ↦
        (proximalYDensity p h y)⁻¹ *
          (p x * ENNReal.ofReal (isotropicGaussianDensity h x y))) := by
  let : DecidablePred (· ∈ {a : E | (0 : ℝ≥0∞) < proximalYDensity p h a} ∩
      {a : E | proximalYDensity p h a < (⊤ : ℝ≥0∞)}) := Classical.decPred _
  have hy : y ∈ {a : E | (0 : ℝ≥0∞) < proximalYDensity p h a} ∩
      {a : E | proximalYDensity p h a < (⊤ : ℝ≥0∞)} :=
    ⟨proximalYDensity_pos hp hp1 hh y, proximalYDensity_lt_top hp1 hh y⟩
  rw [proximalBackwardKernel_def, Kernel.piecewise_apply,
    ite_eq_left_iff.mpr (fun h' ↦ absurd hy h'),
    Kernel.withDensity_apply _ (measurable_proximalBackwardDensity hp h), Kernel.const_apply]

private lemma isProbabilityMeasure_withDensity_of_lintegral_eq_one {p : E → ℝ≥0∞}
    (hp1 : ∫⁻ x, p x = 1) :
    IsProbabilityMeasure (volume.withDensity p) :=
  ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, hp1]⟩

private lemma isProbabilityMeasure_yDensity {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (volume.withDensity (proximalYDensity p h)) :=
  isProbabilityMeasure_withDensity_of_lintegral_eq_one
    (by rw [lintegral_proximalYDensity hp hh, hp1])

/-- Bayes disintegration identity: composing the marginal `Y`-law with the backward RGO kernel
recovers the swapped joint measure `(Y, X)`. -/
theorem compProd_proximalBackwardKernel {p : E → ℝ≥0∞} (hp : Measurable p) (hp1 : ∫⁻ x, p x = 1)
    {h : ℝ} (hh : 0 < h) :
    volume.withDensity (proximalYDensity p h) ⊗ₘ proximalBackwardKernel p hp h hh =
      (proximalJointMeasure p h).map Prod.swap := by
  have : IsProbabilityMeasure (volume.withDensity (proximalYDensity p h)) :=
    isProbabilityMeasure_yDensity hp hp1 hh
  have : IsProbabilityMeasure (proximalJointMeasure p h) := by
    have : IsProbabilityMeasure (volume.withDensity p) :=
      isProbabilityMeasure_withDensity_of_lintegral_eq_one hp1
    refine ⟨?_⟩
    have h1 : (proximalJointMeasure p h).fst Set.univ = 1 := by
      rw [fst_proximalJointMeasure hp hh]; exact measure_univ
    simpa [Measure.fst_apply .univ] using h1
  refine Measure.ext_prod fun {B A} hB hA ↦ ?_
  rw [Measure.compProd_apply_prod hB hA, Measure.map_apply measurable_swap (hB.prod hA)]
  have hpre : Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by ext ⟨x, y⟩; simp
  rw [hpre, proximalJointMeasure_apply p h (hA.prod hB), ← Measure.prod_restrict,
    lintegral_prod_symm _ (measurable_proximalJointDensity hp h).aemeasurable,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_proximalYDensity hp h)
      (Kernel.measurable_coe _ hA) hB]
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [proximalBackwardKernel_apply hp hp1 hh y, withDensity_apply _ hA,
    lintegral_const_mul _ (measurable_target_mul_gaussian hp h y), ← mul_assoc,
    ENNReal.mul_inv_cancel (proximalYDensity_pos hp hp1 hh y).ne'
      (proximalYDensity_lt_top hp1 hh y).ne, one_mul]
  rfl

/-- Applying the backward RGO kernel to the `Y`-marginal measure recovers the target measure
`volume.withDensity p`. -/
theorem proximalBackwardKernel_comp_yDensity {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) :
    proximalBackwardKernel p hp h hh ∘ₘ volume.withDensity (proximalYDensity p h) =
      volume.withDensity p := by
  have : IsProbabilityMeasure (volume.withDensity (proximalYDensity p h)) :=
    isProbabilityMeasure_yDensity hp hp1 hh
  calc
    proximalBackwardKernel p hp h hh ∘ₘ volume.withDensity (proximalYDensity p h)
        = (volume.withDensity (proximalYDensity p h) ⊗ₘ proximalBackwardKernel p hp h hh).snd := by
          rw [Measure.snd_compProd]
    _ = ((proximalJointMeasure p h).map Prod.swap).snd := by
          rw [compProd_proximalBackwardKernel hp hp1 hh]
    _ = (proximalJointMeasure p h).fst := Measure.snd_map_swap
    _ = volume.withDensity p := fst_proximalJointMeasure hp hh

/-- One-step proximal sampler Markov kernel: forward Gaussian diffusion `N(x, h I_E)` followed
by the backward RGO kernel. -/
def proximalSamplerKernel (p : E → ℝ≥0∞) (hp : Measurable p) (h : ℝ) (hh : 0 < h) :
    Kernel E E :=
  proximalBackwardKernel p hp h hh ∘ₖ isotropicGaussianKernel h hh

/-- Definitional unfolding of `proximalSamplerKernel`. -/
theorem proximalSamplerKernel_def (p : E → ℝ≥0∞) (hp : Measurable p) (h : ℝ) (hh : 0 < h) :
    proximalSamplerKernel p hp h hh =
      proximalBackwardKernel p hp h hh ∘ₖ isotropicGaussianKernel h hh := by rfl

/-- The one-step proximal sampler kernel is a Markov kernel. -/
instance isMarkovKernel_proximalSamplerKernel (p : E → ℝ≥0∞) (hp : Measurable p)
    (h : ℝ) (hh : 0 < h) :
    IsMarkovKernel (proximalSamplerKernel p hp h hh) := by
  rw [proximalSamplerKernel_def]
  infer_instance

end ProximalKernels

/-! ### Section 3: Stationarity, reversibility, and divergence data-processing inequalities -/

section StructuralProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Stationarity: the target measure `volume.withDensity p` is preserved by one step of the
proximal sampler. -/
theorem proximalSamplerKernel_comp_target {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) :
    proximalSamplerKernel p hp h hh ∘ₘ volume.withDensity p = volume.withDensity p := by
  rw [proximalSamplerKernel_def, ← Measure.comp_assoc,
    isotropicGaussianKernel_comp_withDensity hp hh,
    proximalBackwardKernel_comp_yDensity hp hp1 hh]

/-- Explicit symmetric bilinear expression for the mass flowing from `A` to `B` under one step
of the proximal sampler starting at the target measure. -/
private lemma setLIntegral_proximalSamplerKernel_eq {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, proximalSamplerKernel p hp h hh x B ∂volume.withDensity p =
      ∫⁻ y, (proximalYDensity p h y)⁻¹ *
        ((∫⁻ x in A, p x * ENNReal.ofReal (isotropicGaussianDensity h x y)) *
          (∫⁻ x' in B, p x' * ENNReal.ofReal (isotropicGaussianDensity h x' y))) := by
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hp (Kernel.measurable_coe _ hB) hA]
  have hstep : ∀ x : E,
      p x * proximalSamplerKernel p hp h hh x B =
        ∫⁻ y, (p x * ENNReal.ofReal (isotropicGaussianDensity h x y)) *
          ((proximalYDensity p h y)⁻¹ *
            ∫⁻ x' in B, p x' * ENNReal.ofReal (isotropicGaussianDensity h x' y)) := fun x ↦ by
    rw [proximalSamplerKernel_def, Kernel.comp_apply' _ _ _ hB, isotropicGaussianKernel_apply,
      isotropicGaussianMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_gaussian_right h x)
        (Kernel.measurable_coe _ hB),
      ← lintegral_const_mul _
        ((measurable_ofReal_gaussian_right h x).mul (Kernel.measurable_coe _ hB))]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [proximalBackwardKernel_apply hp hp1 hh y, withDensity_apply _ hB,
      lintegral_const_mul _ (measurable_target_mul_gaussian hp h y), mul_assoc]
  have hmeas_inner : Measurable (fun y : E ↦
      (proximalYDensity p h y)⁻¹ *
        ∫⁻ x' in B, p x' * ENNReal.ofReal (isotropicGaussianDensity h x' y)) :=
    (measurable_proximalYDensity hp h).inv.mul
      (Measurable.lintegral_prod_left (f := fun x' y ↦ proximalJointDensity p h (x', y))
        (measurable_proximalJointDensity hp h))
  have hmeas_prod : Measurable (fun z : E × E ↦
      (p z.1 * ENNReal.ofReal (isotropicGaussianDensity h z.1 z.2)) *
        ((proximalYDensity p h z.2)⁻¹ *
          ∫⁻ x' in B, p x' * ENNReal.ofReal (isotropicGaussianDensity h x' z.2))) :=
    (measurable_proximalJointDensity hp h).mul (hmeas_inner.comp measurable_snd)
  calc
    ∫⁻ x in A, p x * proximalSamplerKernel p hp h hh x B
        = ∫⁻ x in A, ∫⁻ y, (p x * ENNReal.ofReal (isotropicGaussianDensity h x y)) *
            ((proximalYDensity p h y)⁻¹ *
              ∫⁻ x' in B, p x' * ENNReal.ofReal (isotropicGaussianDensity h x' y)) :=
          setLIntegral_congr_fun hA fun x _ ↦ hstep x
    _ = ∫⁻ y, ∫⁻ x in A, (p x * ENNReal.ofReal (isotropicGaussianDensity h x y)) *
            ((proximalYDensity p h y)⁻¹ *
              ∫⁻ x' in B, p x' * ENNReal.ofReal (isotropicGaussianDensity h x' y)) :=
          lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = ∫⁻ y, (proximalYDensity p h y)⁻¹ *
            ((∫⁻ x in A, p x * ENNReal.ofReal (isotropicGaussianDensity h x y)) *
              (∫⁻ x' in B, p x' * ENNReal.ofReal (isotropicGaussianDensity h x' y))) := by
          refine lintegral_congr fun y ↦ ?_
          rw [lintegral_mul_const _ (measurable_target_mul_gaussian hp h y)]
          ring

/-- Reversibility (detailed balance): the proximal sampler kernel is reversible with respect to
the target measure `volume.withDensity p`. -/
theorem proximalSamplerKernel_reversible {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) :
    (proximalSamplerKernel p hp h hh).IsReversible (volume.withDensity p) := by
  intro A B hA hB
  rw [setLIntegral_proximalSamplerKernel_eq hp hp1 hh hA hB,
    setLIntegral_proximalSamplerKernel_eq hp hp1 hh hB hA]
  refine lintegral_congr fun y ↦ ?_
  rw [mul_comm (∫⁻ x in A, p x * ENNReal.ofReal (isotropicGaussianDensity h x y))]

/-- Measure-swap form of detailed balance for the proximal sampler kernel. -/
theorem map_swap_compProd_proximalSamplerKernel {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) :
    (volume.withDensity p ⊗ₘ proximalSamplerKernel p hp h hh).map Prod.swap =
      volume.withDensity p ⊗ₘ proximalSamplerKernel p hp h hh := by
  have : IsProbabilityMeasure (volume.withDensity p) :=
    isProbabilityMeasure_withDensity_of_lintegral_eq_one hp1
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply measurable_swap (hA.prod hB)]
  have hpre : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext ⟨x, y⟩; simp
  rw [hpre, Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB]
  exact proximalSamplerKernel_reversible hp hp1 hh hB hA

/-- Data-processing inequality for the backward half-step of the proximal sampler in Rényi
divergence of any order `α ∈ [0, ∞]`. -/
theorem renyiDiv_proximalSamplerKernel_le_forward {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) (μ : Measure E) [IsProbabilityMeasure μ]
    (α : ℝ≥0∞) :
    InformationTheory.renyiDiv α (proximalSamplerKernel p hp h hh ∘ₘ μ) (volume.withDensity p) ≤
      InformationTheory.renyiDiv α
        (isotropicGaussianKernel h hh ∘ₘ μ)
        (isotropicGaussianKernel h hh ∘ₘ volume.withDensity p) := by
  have : IsProbabilityMeasure (volume.withDensity p) :=
    isProbabilityMeasure_withDensity_of_lintegral_eq_one hp1
  have hstat : proximalBackwardKernel p hp h hh ∘ₘ
      (isotropicGaussianKernel h hh ∘ₘ volume.withDensity p) = volume.withDensity p := by
    rw [Measure.comp_assoc]
    exact proximalSamplerKernel_comp_target hp hp1 hh
  conv_lhs => rw [proximalSamplerKernel_def, ← Measure.comp_assoc, ← hstat]
  exact InformationTheory.renyiDiv_comp_right_le α (proximalBackwardKernel p hp h hh)

/-- One-step monotonicity of the proximal sampler in Rényi divergence of any order `α ∈ [0, ∞]`. -/
theorem renyiDiv_proximalSamplerKernel_le {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) (μ : Measure E) [IsProbabilityMeasure μ]
    (α : ℝ≥0∞) :
    InformationTheory.renyiDiv α (proximalSamplerKernel p hp h hh ∘ₘ μ) (volume.withDensity p) ≤
      InformationTheory.renyiDiv α μ (volume.withDensity p) := by
  have : IsProbabilityMeasure (volume.withDensity p) :=
    isProbabilityMeasure_withDensity_of_lintegral_eq_one hp1
  exact (renyiDiv_proximalSamplerKernel_le_forward hp hp1 hh μ α).trans
    (InformationTheory.renyiDiv_comp_right_le α (isotropicGaussianKernel h hh))

/-- Data-processing inequality for the backward half-step of the proximal sampler in any convex
`f`-divergence with `f(1) = 0`. -/
theorem fDiv_proximalSamplerKernel_le_forward {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    InformationTheory.fDiv f (proximalSamplerKernel p hp h hh ∘ₘ μ) (volume.withDensity p) ≤
      InformationTheory.fDiv f
        (isotropicGaussianKernel h hh ∘ₘ μ)
        (isotropicGaussianKernel h hh ∘ₘ volume.withDensity p) := by
  have : IsProbabilityMeasure (volume.withDensity p) :=
    isProbabilityMeasure_withDensity_of_lintegral_eq_one hp1
  have hstat : proximalBackwardKernel p hp h hh ∘ₘ
      (isotropicGaussianKernel h hh ∘ₘ volume.withDensity p) = volume.withDensity p := by
    rw [Measure.comp_assoc]
    exact proximalSamplerKernel_comp_target hp hp1 hh
  conv_lhs => rw [proximalSamplerKernel_def, ← Measure.comp_assoc, ← hstat]
  exact InformationTheory.fDiv_comp_right_le hf hf1
    (isotropicGaussianKernel h hh ∘ₘ μ)
    (isotropicGaussianKernel h hh ∘ₘ volume.withDensity p)
    (proximalBackwardKernel p hp h hh)

/-- One-step monotonicity of the proximal sampler in any convex `f`-divergence with `f(1) = 0`. -/
theorem fDiv_proximalSamplerKernel_le {p : E → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    InformationTheory.fDiv f (proximalSamplerKernel p hp h hh ∘ₘ μ) (volume.withDensity p) ≤
      InformationTheory.fDiv f μ (volume.withDensity p) := by
  have : IsProbabilityMeasure (volume.withDensity p) :=
    isProbabilityMeasure_withDensity_of_lintegral_eq_one hp1
  exact (fDiv_proximalSamplerKernel_le_forward hp hp1 hh hf hf1 μ).trans
    (InformationTheory.fDiv_comp_right_le hf hf1 μ (volume.withDensity p)
      (isotropicGaussianKernel h hh))

end StructuralProperties

/-! ### Section 4: Concrete non-vacuity witness on `ℝ` -/

section ConcreteWitness

/-- Non-vacuity witness on `ℝ`: for the standard Gaussian target density
`p(x) = ENNReal.ofReal (isotropicGaussianDensity 1 0 x)` and step size `h = 1`, the target law
is `isotropicGaussianMeasure 1 0`, the marginal `Y`-density at `0` lies strictly in `(0, ∞)`,
and the proximal sampler kernel preserves and is reversible with respect to
`isotropicGaussianMeasure 1 0`. -/
theorem exists_real_gaussian_proximalSampler_witness :
    let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (isotropicGaussianDensity 1 0 x)
    ∃ (hp : Measurable p),
      (∫⁻ x : ℝ, p x = 1) ∧
      volume.withDensity p = isotropicGaussianMeasure 1 0 ∧
      0 < proximalYDensity p 1 0 ∧
      proximalYDensity p 1 0 < ⊤ ∧
      proximalSamplerKernel p hp 1 one_pos ∘ₘ isotropicGaussianMeasure 1 0 =
        isotropicGaussianMeasure 1 0 ∧
      (proximalSamplerKernel p hp 1 one_pos).IsReversible (isotropicGaussianMeasure 1 0) := by
  intro p
  have hp : Measurable p := measurable_ofReal_gaussian_right (E := ℝ) 1 0
  have hp1 : ∫⁻ x : ℝ, p x = 1 :=
    lintegral_isotropicGaussianDensity (E := ℝ) one_pos 0
  have hpi : volume.withDensity p = isotropicGaussianMeasure 1 0 := rfl
  refine ⟨hp, hp1, hpi,
    proximalYDensity_pos hp hp1 one_pos 0,
    proximalYDensity_lt_top hp1 one_pos 0, ?_, ?_⟩
  · simpa [hpi] using proximalSamplerKernel_comp_target hp hp1 one_pos
  · simpa [hpi] using proximalSamplerKernel_reversible hp hp1 one_pos

end ConcreteWitness

end ProbabilityTheory

end
