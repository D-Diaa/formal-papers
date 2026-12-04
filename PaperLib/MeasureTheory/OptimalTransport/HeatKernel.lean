/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Convolution
public import PaperLib.MeasureTheory.OptimalTransport.MetricMeasure.Isomorphism
public import PaperLib.MeasureTheory.OptimalTransport.MetricMeasure.WeightedLine
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution

/-!
# Symmetric Markov Kernels, Dirac Initial Data, and Wasserstein Contraction

Develops abstract symmetric Markov transition density semigroups on complete separable Borel
metric-measure spaces `(X, d, m)` (`TauCeti.MetricMeasureSpace`), their regularity properties,
`ℓ²`-tensor products, `p`-Wasserstein contraction, and the 1D Euclidean Gaussian heat kernel
witness. All definitions and theorems are proved unconditionally under standard Lean axioms.

`SymmetricMarkovKernel` models an abstract symmetric Markov transition density semigroup
`p_t(x, y)` on `(X, d, m)` with `p_t(x, y) = 0` for `t ≤ 0` and the `ℝ≥0∞`-valued
Chapman–Kolmogorov identity (`chapmanKolmogorov_lintegral`), yielding everywhere integrability
(`integrable_mul_density`) and the Bochner identity (`chapmanKolmogorov`). By itself,
`SymmetricMarkovKernel` carries no `t → 0+` Dirac initial condition or metric/Cheeger link;
`HasDiracInitial` isolates the Dirac initial condition and is proved independent via a strictly
positive, uniformly bounded constant kernel on `(ℝ, |·|, (1 / 2) (δ₀ + δ₁))`.

## Main definitions

- `PaperLib.MeasureTheory.OptimalTransport.SymmetricMarkovKernel`,
  `SymmetricMarkovKernel.kernelMeasure`, `SymmetricMarkovKernel.heatFlow`,
  `SymmetricMarkovKernel.heatFlowMeasure`, `SymmetricMarkovKernel.prod`.
- `SymmetricMarkovKernel.IsStrictlyPositive`, `SymmetricMarkovKernel.IsUltracontractive`,
  `SymmetricMarkovKernel.HasBoundedDensity`, `SymmetricMarkovKernel.HasDiracInitial`.
- `SymmetricMarkovKernel.HasWassersteinContraction`,
  `SymmetricMarkovKernel.HasDualWassersteinContraction`,
  `SymmetricMarkovKernel.HasSharpWassersteinContraction`.
- `PaperLib.MeasureTheory.OptimalTransport.gaussianHeatDensity`,
  `PaperLib.MeasureTheory.OptimalTransport.gaussianHeatKernelReal`.

## Main results

- `SymmetricMarkovKernel.integrable_mul_density`, `SymmetricMarkovKernel.chapmanKolmogorov`,
  `SymmetricMarkovKernel.heatFlow_semigroup`, `SymmetricMarkovKernel.heatFlowMeasure_add`.
- `SymmetricMarkovKernel.isUltracontractive_iff_hasBoundedDensity`.
- `SymmetricMarkovKernel.HasDiracInitial.tendsto_heatFlow_of_continuous_bounded`,
  `SymmetricMarkovKernel.HasDiracInitial.prod`,
  `PaperLib.MeasureTheory.OptimalTransport.exists_symmetricMarkovKernel_not_hasDiracInitial`.
- `SymmetricMarkovKernel.sharpWassersteinContraction_along_geodesic`.
- `PaperLib.MeasureTheory.OptimalTransport.gaussianHeatKernelReal_hasDiracInitial`,
  `gaussianHeatKernelReal_hasSharpWassersteinContraction_iff`.

## References

* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2013,
  doi:10.1007/978-3-319-00227-9.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows: In Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Lectures in Mathematics ETH Zürich, Birkhäuser, Basel, 2008,
  doi:10.1007/978-3-7643-8722-8.
* L. Ambrosio, N. Gigli, and G. Savaré, *Metric measure spaces with Riemannian Ricci curvature
  bounded from below*, Duke Math. J. **163** (2014), 1405–1490, doi:10.1215/00127094-2681605.
* M. Erbar, K. Kuwada, and K.-T. Sturm, *On the equivalence of the entropic curvature-dimension
  condition and Bochner's inequality on metric measure spaces*, Invent. Math. **201** (2015),
  993–1071, doi:10.1007/s00222-014-0563-7.
* K.-T. Sturm, *On the geometry of metric measure spaces*, Acta Math. **196** (2006), 65–131,
  doi:10.1007/s11511-006-0002-8.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin–Heidelberg, 2009, doi:10.1007/978-3-540-71050-9.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace PaperLib.MeasureTheory.OptimalTransport

universe u v

/-! ### Abstract symmetric Markov kernels and flows -/

section SymmetricMarkovKernel

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- A **symmetric Markov kernel** on `M`: an abstract symmetric Markov transition density
semigroup `p_t(x, y)` on `(X, d, m)` vanishing for `t ≤ 0`, integrating to `1` against
`M.reference`, and satisfying the `ℝ≥0∞`-valued Chapman–Kolmogorov semigroup identity. By itself
this structure carries no `t → 0+` Dirac initial condition or metric/Cheeger link; see
`HasDiracInitial`. -/
structure SymmetricMarkovKernel (M : TauCeti.MetricMeasureSpace X) where
  /-- The transition density `p_t(x, y)`. -/
  density : ℝ → X → X → ℝ
  /-- Nonnegativity for positive times. -/
  density_nonneg : ∀ t > 0, ∀ x y, 0 ≤ density t x y
  /-- Vanishing for nonpositive times. -/
  density_nonpos : ∀ t ≤ 0, ∀ x y, density t x y = 0
  /-- Spatial symmetry for positive times. -/
  density_symm : ∀ t > 0, ∀ x y, density t x y = density t y x
  /-- Joint measurability on `X × X` for positive times. -/
  measurable_density : ∀ t > 0, Measurable (fun p : X × X ↦ density t p.fst p.snd)
  /-- Unit mass (Markov property) for positive times. -/
  lintegral_density_eq_one : ∀ t > 0, ∀ x,
    ∫⁻ y, ENNReal.ofReal (density t x y) ∂M.reference = 1
  /-- The `ℝ≥0∞`-valued Chapman–Kolmogorov semigroup identity. -/
  chapmanKolmogorov_lintegral : ∀ s > 0, ∀ t > 0, ∀ x y,
    ∫⁻ z, ENNReal.ofReal (density s x z) * ENNReal.ofReal (density t z y) ∂M.reference =
      ENNReal.ofReal (density (s + t) x y)

namespace SymmetricMarkovKernel

variable {M : TauCeti.MetricMeasureSpace X}

/-- Positive-time extensionality for symmetric Markov kernels. -/
@[ext]
theorem ext {P Q : SymmetricMarkovKernel M}
    (h : ∀ t > 0, ∀ x y, P.density t x y = Q.density t x y) : P = Q := by
  cases P with
  | mk dP nnP npP sP mP lP ckP =>
    cases Q with
    | mk dQ nnQ npQ sQ mQ lQ ckQ =>
      congr 1
      ext t x y
      by_cases ht : 0 < t
      · exact h t ht x y
      · exact (npP t (le_of_not_gt ht) x y).trans (npQ t (le_of_not_gt ht) x y).symm

/-- For `t > 0` and `x`, `y ↦ P.density t x y` is Borel measurable. -/
theorem measurable_density_right (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) (x : X) :
    Measurable (fun y ↦ P.density t x y) :=
  (P.measurable_density t ht).comp (measurable_const.prodMk measurable_id)

/-- For `t > 0` and `y`, `x ↦ P.density t x y` is Borel measurable. -/
theorem measurable_density_left (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) (y : X) :
    Measurable (fun x ↦ P.density t x y) :=
  (P.measurable_density t ht).comp (measurable_id.prodMk measurable_const)

/-- For `t > 0` and `x`, `y ↦ P.density t x y` is integrable against `M.reference`. -/
theorem integrable_density (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun y ↦ P.density t x y) M.reference := by
  refine ⟨(P.measurable_density_right ht x).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun y ↦ ‖P.density t x y‖ₑ) =
      fun y ↦ ENNReal.ofReal (P.density t x y) from
      funext fun y ↦ Real.eNorm_of_nonneg (P.density_nonneg t ht x y),
    P.lintegral_density_eq_one t ht x]
  exact ENNReal.one_lt_top

/-- Left marginal unit-mass normalization `∫⁻ x, (P.density t x y)⁺ dm(x) = 1`. -/
theorem lintegral_density_left_eq_one (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t)
    (y : X) : ∫⁻ x, ENNReal.ofReal (P.density t x y) ∂M.reference = 1 := by
  simpa only [P.density_symm t ht] using P.lintegral_density_eq_one t ht y

/-- The Bochner integral of `y ↦ P.density t x y` against `M.reference` equals `1`. -/
theorem integral_density_eq_one (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) (x : X) :
    ∫ y, P.density t x y ∂M.reference = 1 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (P.integrable_density ht x)
    (Eventually.of_forall fun y ↦ P.density_nonneg t ht x y)
  rw [P.lintegral_density_eq_one t ht x] at h1
  exact ENNReal.ofReal_eq_one.1 h1

/-- For all `s, t > 0` and all `x, y : X`, `z ↦ P.density s x z * P.density t z y` is integrable
against `M.reference`. -/
theorem integrable_mul_density (P : SymmetricMarkovKernel M) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : X) : Integrable (fun z ↦ P.density s x z * P.density t z y) M.reference := by
  refine ⟨((P.measurable_density_right hs x).mul
    (P.measurable_density_left ht y)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun z ↦ ‖P.density s x z * P.density t z y‖ₑ) =
      fun z ↦ ENNReal.ofReal (P.density s x z) * ENNReal.ofReal (P.density t z y) from
      funext fun z ↦ by
        rw [Real.eNorm_of_nonneg (mul_nonneg (P.density_nonneg s hs x z)
          (P.density_nonneg t ht z y)), ENNReal.ofReal_mul (P.density_nonneg s hs x z)],
    P.chapmanKolmogorov_lintegral s hs t ht x y]
  exact ENNReal.ofReal_lt_top

/-- Everywhere Bochner **Chapman–Kolmogorov identity** derived from
`chapmanKolmogorov_lintegral`. -/
theorem chapmanKolmogorov (P : SymmetricMarkovKernel M) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : X) : ∫ z, P.density s x z * P.density t z y ∂M.reference = P.density (s + t) x y := by
  have hnn : ∀ z, 0 ≤ P.density s x z * P.density t z y := fun z ↦
    mul_nonneg (P.density_nonneg s hs x z) (P.density_nonneg t ht z y)
  have h1 := ofReal_integral_eq_lintegral_ofReal (P.integrable_mul_density hs ht x y)
    (Eventually.of_forall hnn)
  rw [show (fun z ↦ ENNReal.ofReal (P.density s x z * P.density t z y)) =
      fun z ↦ ENNReal.ofReal (P.density s x z) * ENNReal.ofReal (P.density t z y) from
      funext fun z ↦ ENNReal.ofReal_mul (P.density_nonneg s hs x z),
    P.chapmanKolmogorov_lintegral s hs t ht x y] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (P.density_nonneg (s + t) (add_pos hs ht) x y)).1 h1

/-- The **kernel measure** `p_t(x, ·) dm`. -/
def kernelMeasure (P : SymmetricMarkovKernel M) (t : ℝ) (x : X) : Measure X :=
  M.reference.withDensity (fun y ↦ ENNReal.ofReal (P.density t x y))

/-- Definitional formula for `P.kernelMeasure`. -/
theorem kernelMeasure_def (P : SymmetricMarkovKernel M) (t : ℝ) (x : X) :
    P.kernelMeasure t x = M.reference.withDensity (fun y ↦ ENNReal.ofReal (P.density t x y)) := by
  rfl

/-- For `t > 0`, `P.kernelMeasure t x` is a probability measure. -/
theorem isProbabilityMeasure_kernelMeasure (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t)
    (x : X) : IsProbabilityMeasure (P.kernelMeasure t x) :=
  ⟨by rw [kernelMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        P.lintegral_density_eq_one t ht x]⟩

/-- The **pointwise heat flow** `P_t f(x) = ∫ f(y) p_t(x, y) dm(y)`. -/
def heatFlow (P : SymmetricMarkovKernel M) (t : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, f y * P.density t x y ∂M.reference

/-- Definitional formula for `P.heatFlow`. -/
theorem heatFlow_def (P : SymmetricMarkovKernel M) (t : ℝ) (f : X → ℝ) (x : X) :
    P.heatFlow t f x = ∫ y, f y * P.density t x y ∂M.reference := by rfl

/-- The heat flow `P_t f(x)` equals the integral of `f` against `P.kernelMeasure t x`. -/
theorem heatFlow_eq_integral_kernelMeasure (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t)
    (f : X → ℝ) (x : X) : P.heatFlow t f x = ∫ y, f y ∂(P.kernelMeasure t x) := by
  rw [heatFlow_def, kernelMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (P.measurable_density_right ht x).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (P.density_nonneg t ht x y), smul_eq_mul, mul_comm]

/-- The heat flow vanishes on the zero function. -/
@[simp]
theorem heatFlow_zero (P : SymmetricMarkovKernel M) (t : ℝ) (x : X) :
    P.heatFlow t (0 : X → ℝ) x = 0 := by simp [heatFlow_def]

/-- The heat flow preserves constants for positive times. -/
@[simp]
theorem heatFlow_const (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) (c : ℝ) (x : X) :
    P.heatFlow t (fun _ ↦ c) x = c := by
  rw [heatFlow_def, integral_const_mul, P.integral_density_eq_one ht x, mul_one]

/-- Additivity of the heat flow. -/
theorem heatFlow_add (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) {f g : X → ℝ} {x : X}
    (hf : Integrable f (P.kernelMeasure t x)) (hg : Integrable g (P.kernelMeasure t x)) :
    P.heatFlow t (fun y ↦ f y + g y) x = P.heatFlow t f x + P.heatFlow t g x := by
  simp_rw [heatFlow_eq_integral_kernelMeasure P ht]
  exact integral_add hf hg

/-- Subtractivity of the heat flow. -/
theorem heatFlow_sub (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) {f g : X → ℝ} {x : X}
    (hf : Integrable f (P.kernelMeasure t x)) (hg : Integrable g (P.kernelMeasure t x)) :
    P.heatFlow t (fun y ↦ f y - g y) x = P.heatFlow t f x - P.heatFlow t g x := by
  simp_rw [heatFlow_eq_integral_kernelMeasure P ht]
  exact integral_sub hf hg

/-- Scalar homogeneity of the heat flow. -/
theorem heatFlow_smul (P : SymmetricMarkovKernel M) (t : ℝ) (c : ℝ) (f : X → ℝ) (x : X) :
    P.heatFlow t (fun y ↦ c * f y) x = c * P.heatFlow t f x := by
  simp_rw [heatFlow_def, mul_assoc]
  exact integral_const_mul c _

/-- Nonnegativity preservation of the heat flow. -/
theorem heatFlow_nonneg (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) {f : X → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : X) : 0 ≤ P.heatFlow t f x :=
  integral_nonneg fun y ↦ mul_nonneg (hf y) (P.density_nonneg t ht x y)

/-- Monotonicity of the heat flow. -/
theorem heatFlow_mono (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) {f g : X → ℝ} {x : X}
    (hf : Integrable f (P.kernelMeasure t x)) (hg : Integrable g (P.kernelMeasure t x))
    (hfg : ∀ y, f y ≤ g y) : P.heatFlow t f x ≤ P.heatFlow t g x := by
  simp_rw [heatFlow_eq_integral_kernelMeasure P ht]
  exact integral_mono hf hg hfg

/-- The **semigroup property** `P_s (P_t f) x = P_{s + t} f x` for measurable `f` integrable
against `P.kernelMeasure (s + t) x`. -/
theorem heatFlow_semigroup (P : SymmetricMarkovKernel M) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : X → ℝ} {x : X} (hfm : Measurable f)
    (hf : Integrable f (P.kernelMeasure (s + t) x)) :
    P.heatFlow s (P.heatFlow t f) x = P.heatFlow (s + t) f x := by
  have hprod_m : Measurable (fun q : X × X ↦
      f q.snd * (P.density s x q.fst * P.density t q.fst q.snd)) :=
    (hfm.comp measurable_snd).mul
      (((P.measurable_density_right hs x).comp measurable_fst).mul (P.measurable_density t ht))
  have hint_prod :
      Integrable (fun q : X × X ↦ f q.snd * (P.density s x q.fst * P.density t q.fst q.snd))
        (M.reference.prod M.reference) := by
    refine ⟨hprod_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hprod_m.eNorm.aemeasurable]
    have hswap :
        ∫⁻ y, ∫⁻ z, ‖f y * (P.density s x z * P.density t z y)‖ₑ ∂M.reference ∂M.reference =
          ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (P.density (s + t) x y) ∂M.reference := by
      refine lintegral_congr fun y ↦ ?_
      simp_rw [eNorm_mul, Real.eNorm_of_nonneg (P.density_nonneg s hs x _),
        Real.eNorm_of_nonneg (P.density_nonneg t ht _ y)]
      rw [lintegral_const_mul' _ _ eNorm_ne_top, P.chapmanKolmogorov_lintegral s hs t ht x y]
    rw [hswap]
    have hlt := hf.2
    rw [HasFiniteIntegral, kernelMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      (P.measurable_density_right (add_pos hs ht) x).ennreal_ofReal hfm.eNorm] at hlt
    exact (lintegral_congr fun _ ↦ mul_comm _ _) ▸ hlt
  calc P.heatFlow s (P.heatFlow t f) x
      = ∫ z, (∫ y, f y * (P.density s x z * P.density t z y) ∂M.reference) ∂M.reference :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only; rw [heatFlow_def, ← integral_mul_const]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring))
    _ = ∫ y, (∫ z, f y * (P.density s x z * P.density t z y) ∂M.reference) ∂M.reference := by
        rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
    _ = P.heatFlow (s + t) f x := by
        simp_rw [integral_const_mul, P.chapmanKolmogorov hs ht x, heatFlow_def]

/-- The **dual heat flow on measures**: `H_t μ = (y ↦ ∫⁻ x, p_t(x, y)⁺ dμ(x)) dm`. -/
def heatFlowMeasure (P : SymmetricMarkovKernel M) (t : ℝ) (μ : Measure X) : Measure X :=
  M.reference.withDensity (fun y ↦ ∫⁻ x, ENNReal.ofReal (P.density t x y) ∂μ)

/-- Definitional formula for `P.heatFlowMeasure`. -/
theorem heatFlowMeasure_def (P : SymmetricMarkovKernel M) (t : ℝ) (μ : Measure X) :
    P.heatFlowMeasure t μ =
      M.reference.withDensity (fun y ↦ ∫⁻ x, ENNReal.ofReal (P.density t x y) ∂μ) := by rfl

/-- The dual heat flow preserves probability measures. -/
theorem isProbabilityMeasure_heatFlowMeasure (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t)
    (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (P.heatFlowMeasure t μ) := by
  refine ⟨?_⟩
  rw [heatFlowMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_lintegral_swap (((P.measurable_density t ht).comp
      measurable_swap).ennreal_ofReal.aemeasurable)]
  simp_rw [P.lintegral_density_eq_one t ht]
  simp

/-- The dual heat flow starting from `δ_x` is the kernel measure `P.kernelMeasure t x`. -/
@[simp]
theorem heatFlowMeasure_dirac (P : SymmetricMarkovKernel M) {t : ℝ} (ht : 0 < t) (x : X) :
    P.heatFlowMeasure t (Measure.dirac x) = P.kernelMeasure t x := by
  rw [heatFlowMeasure_def, kernelMeasure_def]
  congr 1
  ext y
  exact lintegral_dirac' x (P.measurable_density_left ht y).ennreal_ofReal

/-- The **semigroup law** for the dual heat flow on `SFinite` measures:
`H_t (H_s μ) = H_{s + t} μ`. -/
theorem heatFlowMeasure_add (P : SymmetricMarkovKernel M) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (μ : Measure X) [SFinite μ] :
    P.heatFlowMeasure t (P.heatFlowMeasure s μ) = P.heatFlowMeasure (s + t) μ := by
  ext A hA
  change (M.reference.withDensity (fun y ↦ ∫⁻ z, ENNReal.ofReal (P.density t z y)
      ∂(P.heatFlowMeasure s μ))) A =
    (M.reference.withDensity (fun y ↦ ∫⁻ x, ENNReal.ofReal (P.density (s + t) x y) ∂μ)) A
  rw [withDensity_apply _ hA, withDensity_apply _ hA]
  have hms : Measurable (fun y : X ↦ ∫⁻ x, ENNReal.ofReal (P.density s x y) ∂μ) :=
    (P.measurable_density s hs).ennreal_ofReal.lintegral_prod_left'
  have hstep (y : X) : ∫⁻ z, ENNReal.ofReal (P.density t z y) ∂(P.heatFlowMeasure s μ) =
      ∫⁻ x, (∫⁻ z, ENNReal.ofReal (P.density s x z) * ENNReal.ofReal (P.density t z y)
        ∂M.reference) ∂μ := by
    rw [heatFlowMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hms (P.measurable_density_left ht y).ennreal_ofReal]
    simp only [Pi.mul_apply]
    rw [lintegral_congr fun z ↦
        (lintegral_mul_const _ (P.measurable_density_left hs z).ennreal_ofReal).symm]
    exact lintegral_lintegral_swap ((((P.measurable_density s hs).comp
      measurable_swap).ennreal_ofReal).mul
      ((P.measurable_density_left ht y).comp measurable_fst).ennreal_ofReal).aemeasurable
  simp_rw [hstep]
  have hm3 : Measurable (Function.uncurry fun y x : X ↦
      ∫⁻ z, ENNReal.ofReal (P.density s x z) *
        ENNReal.ofReal (P.density t z y) ∂M.reference) :=
    (((P.measurable_density s hs).comp ((measurable_snd.comp measurable_snd).prodMk
      measurable_fst)).ennreal_ofReal.mul
      ((P.measurable_density t ht).comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd))).ennreal_ofReal).lintegral_prod_left'
  rw [lintegral_lintegral_swap (μ := M.reference.restrict A) (ν := μ) hm3.aemeasurable]
  simp_rw [fun x y ↦ P.chapmanKolmogorov_lintegral s hs t ht x y]
  exact lintegral_lintegral_swap (μ := μ) (ν := M.reference.restrict A)
    (P.measurable_density (s + t) (add_pos hs ht)).ennreal_ofReal.aemeasurable

/-- Applying `heatFlowMeasure t` to `kernelMeasure s x` yields `kernelMeasure (s + t) x`. -/
theorem heatFlowMeasure_kernelMeasure (P : SymmetricMarkovKernel M) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x : X) :
    P.heatFlowMeasure t (P.kernelMeasure s x) = P.kernelMeasure (s + t) x := by
  rw [← P.heatFlowMeasure_dirac hs x, P.heatFlowMeasure_add hs ht (Measure.dirac x),
    P.heatFlowMeasure_dirac (add_pos hs ht) x]

/-! ### Regularity predicates and Dirac initial condition -/

/-- A symmetric Markov kernel is **strictly positive** if `0 < P.density t x y` for
`m`-almost every `y`. -/
def IsStrictlyPositive (P : SymmetricMarkovKernel M) : Prop :=
  ∀ t > 0, ∀ x, ∀ᵐ y ∂M.reference, 0 < P.density t x y

/-- Definitional characterization of `IsStrictlyPositive`. -/
theorem isStrictlyPositive_def (P : SymmetricMarkovKernel M) :
    P.IsStrictlyPositive ↔
      ∀ t > 0, ∀ x, ∀ᵐ y ∂M.reference, 0 < P.density t x y := Iff.rfl

/-- A symmetric Markov kernel is **ultracontractive** (`L¹ → L²`) if for every `t > 0` there is
`C > 0` such that `‖P_t f‖_{L²} ≤ C ‖f‖_{L¹}` for all integrable `f`. -/
def IsUltracontractive (P : SymmetricMarkovKernel M) : Prop :=
  ∀ t > 0, ∃ C > 0, ∀ f : X → ℝ, Integrable f M.reference →
    eLpNorm (P.heatFlow t f) 2 M.reference ≤ ENNReal.ofReal C * eLpNorm f 1 M.reference

/-- Definitional characterization of `IsUltracontractive`. -/
theorem isUltracontractive_def (P : SymmetricMarkovKernel M) :
    P.IsUltracontractive ↔ ∀ t > 0, ∃ C > 0, ∀ f : X → ℝ, Integrable f M.reference →
      eLpNorm (P.heatFlow t f) 2 M.reference ≤ ENNReal.ofReal C * eLpNorm f 1 M.reference :=
  Iff.rfl

/-- A symmetric Markov kernel has **bounded density** if `p_t(x, y)` is uniformly bounded at each
`t > 0`. -/
def HasBoundedDensity (P : SymmetricMarkovKernel M) : Prop :=
  ∀ t > 0, ∃ C > 0, ∀ x y, P.density t x y ≤ C

/-- Definitional characterization of `HasBoundedDensity`. -/
theorem hasBoundedDensity_def (P : SymmetricMarkovKernel M) :
    P.HasBoundedDensity ↔ ∀ t > 0, ∃ C > 0, ∀ x y, P.density t x y ≤ C := Iff.rfl

/-- A symmetric Markov kernel with uniformly bounded density at every positive time is
ultracontractive (with `L¹ → L²` constant `√C` for an `L^∞` density bound `C`). -/
theorem HasBoundedDensity.isUltracontractive {P : SymmetricMarkovKernel M}
    (h : P.HasBoundedDensity) : P.IsUltracontractive := by
  intro t ht
  obtain ⟨C, hCpos, hC⟩ := h t ht
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hCpos, fun f hf ↦ ?_⟩
  have h1 := eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable
  have hflow_meas : AEStronglyMeasurable (P.heatFlow t f) M.reference :=
    ((hf.aestronglyMeasurable.comp_snd (μ := M.reference)).mul
      (P.measurable_density t ht).aestronglyMeasurable).integral_prod_right'
  have hpt (x : X) : ‖P.heatFlow t f x‖ₑ ≤
      ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (P.density t x y) ∂M.reference :=
    (eNorm_integral_le_lintegral_eNorm _).trans_eq <| lintegral_congr fun y ↦ by
      rw [eNorm_mul, Real.eNorm_of_nonneg (P.density_nonneg t ht x y)]
  have hsup (x : X) : ‖P.heatFlow t f x‖ₑ ≤ ENNReal.ofReal C * eLpNorm f 1 M.reference := by
    rw [h1]
    calc ‖P.heatFlow t f x‖ₑ
        ≤ ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (P.density t x y) ∂M.reference := hpt x
      _ ≤ ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal C ∂M.reference :=
          lintegral_mono fun y ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal (hC x y)) _
      _ = ENNReal.ofReal C * ∫⁻ y, ‖f y‖ₑ ∂M.reference := by
          simp_rw [mul_comm _ (ENNReal.ofReal C)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hton :
      ∫⁻ x, (∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (P.density t x y) ∂M.reference)
        ∂M.reference = eLpNorm f 1 M.reference := by
    rw [lintegral_lintegral_swap (hf.aestronglyMeasurable.eNorm.comp_snd.mul
      (P.measurable_density t ht).ennreal_ofReal.aemeasurable), h1]
    refine lintegral_congr fun y ↦ ?_
    rw [lintegral_const_mul _ (P.measurable_density_left ht y).ennreal_ofReal,
      P.lintegral_density_left_eq_one ht y, mul_one]
  have hsq : ∫⁻ x, ‖P.heatFlow t f x‖ₑ ^ (2 : ℝ) ∂M.reference ≤
      ENNReal.ofReal C * (eLpNorm f 1 M.reference) ^ (2 : ℝ) := by
    calc ∫⁻ x, ‖P.heatFlow t f x‖ₑ ^ (2 : ℝ) ∂M.reference
        = ∫⁻ x, ‖P.heatFlow t f x‖ₑ * ‖P.heatFlow t f x‖ₑ ∂M.reference := by
          simp_rw [ENNReal.rpow_two, sq]
      _ ≤ ∫⁻ x, (ENNReal.ofReal C * eLpNorm f 1 M.reference) *
            (∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (P.density t x y) ∂M.reference) ∂M.reference :=
          lintegral_mono fun x ↦ mul_le_mul' (hsup x) (hpt x)
      _ = ENNReal.ofReal C * (eLpNorm f 1 M.reference) ^ (2 : ℝ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h1 ▸ hf.2.ne)),
            hton, mul_assoc, ENNReal.rpow_two, sq]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hflow_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  calc (∫⁻ x, ‖P.heatFlow t f x‖ₑ ^ (2 : ℝ) ∂M.reference) ^ (2⁻¹ : ℝ)
      ≤ (ENNReal.ofReal C) ^ (2⁻¹ : ℝ) *
          ((eLpNorm f 1 M.reference) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) :=
        (ENNReal.rpow_le_rpow hsq (by positivity)).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))
    _ = ENNReal.ofReal (Real.sqrt C) * eLpNorm f 1 M.reference := by
        rw [Real.sqrt_eq_rpow, one_div,
          ENNReal.ofReal_rpow_of_nonneg hCpos.le (by positivity : (0 : ℝ) ≤ 2⁻¹),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

/-- Conversely, every ultracontractive (`L¹ → L²`) symmetric Markov kernel has uniformly bounded
density at every positive time. -/
theorem IsUltracontractive.hasBoundedDensity {P : SymmetricMarkovKernel M}
    (h : P.IsUltracontractive) : P.HasBoundedDensity := by
  intro t ht
  have hs : 0 < t / 4 := by positivity
  have hs2 : 0 < t / 2 := by positivity
  obtain ⟨C, hCpos, hC⟩ := h (t / 4) hs
  refine ⟨C ^ 2, sq_pos_of_pos hCpos, fun x y ↦ ?_⟩
  have hl2 (z : X) :
      eLpNorm (fun w ↦ P.density (t / 2) z w) 2 M.reference ≤ ENNReal.ofReal C := by
    have hf_int := P.integrable_density hs z
    have hf_l1 : eLpNorm (fun w ↦ P.density (t / 4) z w) 1 M.reference = 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable]
      simpa only [Real.eNorm_of_nonneg (P.density_nonneg (t / 4) hs z _)] using
        P.lintegral_density_eq_one (t / 4) hs z
    have hflow_eq : P.heatFlow (t / 4) (fun w ↦ P.density (t / 4) z w) =
        fun w ↦ P.density (t / 2) z w := funext fun w ↦ by
      rw [heatFlow_def]
      have harg : (fun u ↦ P.density (t / 4) z u * P.density (t / 4) w u) =
          fun u ↦ P.density (t / 4) z u * P.density (t / 4) u w :=
        funext fun u ↦ by rw [P.density_symm (t / 4) hs w u]
      rw [harg, P.chapmanKolmogorov hs hs z w, show t / 4 + t / 4 = t / 2 by ring]
    simpa only [hflow_eq, hf_l1, mul_one] using hC (fun w ↦ P.density (t / 4) z w) hf_int
  have hck : P.density t x y =
      ∫ z, P.density (t / 2) x z * P.density (t / 2) y z ∂M.reference := by
    have h1 := P.chapmanKolmogorov hs2 hs2 x y
    rw [show t / 2 + t / 2 = t by ring] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [P.density_symm (t / 2) hs2 z y])
  have hof : ENNReal.ofReal (P.density t x y) ≤ ENNReal.ofReal (C ^ 2) := by
    have hlint : ENNReal.ofReal (P.density t x y) ≤
        ∫⁻ z, ENNReal.ofReal (P.density (t / 2) x z) *
          ENNReal.ofReal (P.density (t / 2) y z) ∂M.reference := by
      rw [hck, ← Real.eNorm_of_nonneg (integral_nonneg fun z ↦
        mul_nonneg (P.density_nonneg (t / 2) hs2 x z) (P.density_nonneg (t / 2) hs2 y z))]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq <| lintegral_congr fun z ↦ by
        rw [eNorm_mul, Real.eNorm_of_nonneg (P.density_nonneg (t / 2) hs2 x z),
          Real.eNorm_of_nonneg (P.density_nonneg (t / 2) hs2 y z)]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq M.reference Real.HolderConjugate.two_two
      (P.measurable_density_right hs2 x).ennreal_ofReal.aemeasurable
      (P.measurable_density_right hs2 y).ennreal_ofReal.aemeasurable
    have hnorm (z : X) :
        (∫⁻ w, ENNReal.ofReal (P.density (t / 2) z w) ^ (2 : ℝ) ∂M.reference) ^ (1 / (2 : ℝ)) ≤
          ENNReal.ofReal C := by
      have hlp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (μ := M.reference)
        (f := fun w ↦ P.density (t / 2) z w) (by norm_num) (by norm_num)
        (P.measurable_density_right hs2 z).aestronglyMeasurable
      simp only [ENNReal.toReal_ofNat] at hlp
      simpa only [hlp, Real.eNorm_of_nonneg (P.density_nonneg (t / 2) hs2 z _)] using hl2 z
    calc ENNReal.ofReal (P.density t x y)
        ≤ ∫⁻ z, ENNReal.ofReal (P.density (t / 2) x z) *
            ENNReal.ofReal (P.density (t / 2) y z) ∂M.reference := hlint
      _ ≤ (∫⁻ z, ENNReal.ofReal (P.density (t / 2) x z) ^ (2 : ℝ) ∂M.reference) ^ (1 / (2 : ℝ)) *
          (∫⁻ z, ENNReal.ofReal (P.density (t / 2) y z) ^ (2 : ℝ) ∂M.reference) ^ (1 / (2 : ℝ)) :=
          hcs
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal C := mul_le_mul' (hnorm x) (hnorm y)
      _ = ENNReal.ofReal (C ^ 2) := by rw [← ENNReal.ofReal_mul hCpos.le, sq]
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).1 hof

/-- Ultracontractivity (`L¹ → L²`) of a symmetric Markov kernel is equivalent to uniform
boundedness of its density at every positive time. -/
theorem isUltracontractive_iff_hasBoundedDensity (P : SymmetricMarkovKernel M) :
    P.IsUltracontractive ↔ P.HasBoundedDensity :=
  ⟨IsUltracontractive.hasBoundedDensity, HasBoundedDensity.isUltracontractive⟩

/-- The **Dirac initial condition** for a symmetric Markov kernel `P`: as `t → 0+`, the kernel
measure `P.kernelMeasure t x` puts vanishing mass outside every metric ball `Metric.ball x r`. -/
def HasDiracInitial (P : SymmetricMarkovKernel M) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r →
    Tendsto (fun t ↦ P.kernelMeasure t x (Metric.ball x r)ᶜ) (𝓝[>] 0) (𝓝 0)

/-- Definitional characterization of `HasDiracInitial`. -/
theorem hasDiracInitial_def (P : SymmetricMarkovKernel M) :
    P.HasDiracInitial ↔
      ∀ x : X, ∀ r : ℝ, 0 < r →
        Tendsto (fun t ↦ P.kernelMeasure t x (Metric.ball x r)ᶜ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Under `HasDiracInitial`, the pointwise heat flow `P.heatFlow t f x` converges to `f x` as
`t → 0+` for every bounded continuous function `f : X → ℝ`. -/
theorem HasDiracInitial.tendsto_heatFlow_of_continuous_bounded {P : SymmetricMarkovKernel M}
    (hP : P.HasDiracInitial) {f : X → ℝ} (hf : Continuous f) (hbdd : ∃ C : ℝ, ∀ y, |f y| ≤ C)
    (x : X) : Tendsto (fun t ↦ P.heatFlow t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨C, hC⟩ := hbdd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hrpos, hr⟩ := Metric.continuousAt_iff.1 hf.continuousAt (ε / 2) (half_pos hε)
  have ht_tail : Tendsto (fun t ↦ (P.kernelMeasure t x).real (Metric.ball x r)ᶜ)
      (𝓝[>] 0) (𝓝 0) := by
    have ht0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hP x r hrpos)
    simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real_def] using ht0
  have hbound_tendsto :
      Tendsto (fun t ↦ ε / 2 + (2 * C) * (P.kernelMeasure t x).real (Metric.ball x r)ᶜ)
        (𝓝[>] 0) (𝓝 (ε / 2)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul ht_tail)
  have hev_lt : ∀ᶠ t in 𝓝[>] 0,
      ε / 2 + (2 * C) * (P.kernelMeasure t x).real (Metric.ball x r)ᶜ < ε :=
    hbound_tendsto.eventually (Iio_mem_nhds (half_lt_self hε))
  filter_upwards [self_mem_nhdsWithin, hev_lt] with t ht_mem hlt
  have ht : 0 < t := mem_Ioi.1 ht_mem
  have hprob := P.isProbabilityMeasure_kernelMeasure ht x
  have hf_int : Integrable f (P.kernelMeasure t x) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have hconst_int : Integrable (fun _ : X ↦ f x) (P.kernelMeasure t x) := integrable_const (f x)
  have hdiff_eq : P.heatFlow t f x - f x = ∫ y, (f y - f x) ∂(P.kernelMeasure t x) := by
    rw [P.heatFlow_eq_integral_kernelMeasure ht, integral_sub hf_int hconst_int, integral_const,
      probReal_univ, one_smul]
  have hball_meas : MeasurableSet (Metric.ball x r)ᶜ :=
    Metric.isOpen_ball.isClosed_compl.measurableSet
  have hind_int : Integrable (fun y : X ↦ (2 * C) * (Metric.ball x r)ᶜ.indicator (fun _ ↦ 1) y)
      (P.kernelMeasure t x) :=
    ((integrable_const (1 : ℝ)).indicator hball_meas).const_mul (2 * C)
  have hpt_le (y : X) :
      |f y - f x| ≤ ε / 2 + (2 * C) * (Metric.ball x r)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y := by
    by_cases hy : y ∈ Metric.ball x r
    · have hlt' : |f y - f x| < ε / 2 := by
        simpa only [Real.dist_eq] using hr (Metric.mem_ball.1 hy)
      simp only [Set.mem_compl_iff, hy, not_true_eq_false, not_false_eq_true,
        Set.indicator_of_notMem, mul_zero, add_zero]
      exact hlt'.le
    · have h2C : |f y - f x| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hC y, hC x])
      simp only [Set.mem_compl_iff, hy, not_false_eq_true, Set.indicator_of_mem, mul_one]
      linarith [half_pos hε]
  calc dist (P.heatFlow t f x) (f x)
      = ‖∫ y, (f y - f x) ∂(P.kernelMeasure t x)‖ := by
        rw [Real.dist_eq, hdiff_eq, Real.norm_eq_abs]
    _ ≤ ∫ y, |f y - f x| ∂(P.kernelMeasure t x) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y ↦ f y - f x)
    _ ≤ ∫ y, (ε / 2 + (2 * C) * (Metric.ball x r)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y)
          ∂(P.kernelMeasure t x) :=
        integral_mono (hf_int.sub hconst_int).norm ((integrable_const (ε / 2)).add hind_int) hpt_le
    _ = ε / 2 + (2 * C) * (P.kernelMeasure t x).real (Metric.ball x r)ᶜ := by
        rw [integral_add (integrable_const _) hind_int, integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_indicator hball_meas, setIntegral_const, smul_eq_mul,
          mul_one]
    _ < ε := hlt

/-! ### Tensor products -/

section Prod

variable {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] {N : TauCeti.MetricMeasureSpace Y}

/-- The **tensor product** of two symmetric Markov kernels on `prodMetricMeasure M N`. -/
def prod (P₁ : SymmetricMarkovKernel M) (P₂ : SymmetricMarkovKernel N) :
    SymmetricMarkovKernel (prodMetricMeasure M N) where
  density t x y := P₁.density t x.fst y.fst * P₂.density t x.snd y.snd
  density_nonneg t ht _ _ :=
    mul_nonneg (P₁.density_nonneg t ht _ _) (P₂.density_nonneg t ht _ _)
  density_nonpos t ht x y := by rw [P₁.density_nonpos t ht x.fst y.fst, zero_mul]
  density_symm t ht _ _ := by rw [P₁.density_symm t ht, P₂.density_symm t ht]
  measurable_density t ht := by
    have hof := WithLp.measurable_ofLp 2 (X × Y)
    exact ((P₁.measurable_density t ht).comp ((measurable_fst.comp (hof.comp
      measurable_fst)).prodMk (measurable_fst.comp (hof.comp measurable_snd)))).mul
      ((P₂.measurable_density t ht).comp ((measurable_snd.comp (hof.comp
        measurable_fst)).prodMk (measurable_snd.comp (hof.comp measurable_snd))))
  lintegral_density_eq_one t ht x := by
    have hof := WithLp.measurable_ofLp 2 (X × Y)
    have hm_to : Measurable (fun z : WithLp 2 (X × Y) ↦ ENNReal.ofReal
        (P₁.density t x.fst z.fst * P₂.density t x.snd z.snd)) :=
      (((P₁.measurable_density_right ht _).comp (measurable_fst.comp hof)).mul
        ((P₂.measurable_density_right ht _).comp (measurable_snd.comp hof))).ennreal_ofReal
    have hm_prod : Measurable (fun z : X × Y ↦
        ENNReal.ofReal (P₁.density t x.fst z.fst) *
          ENNReal.ofReal (P₂.density t x.snd z.snd)) :=
      ((P₁.measurable_density_right ht _).comp measurable_fst).ennreal_ofReal.mul
        ((P₂.measurable_density_right ht _).comp measurable_snd).ennreal_ofReal
    rw [prodMetricMeasure_reference, lintegral_map hm_to (WithLp.measurable_toLp 2 (X × Y)),
      show (fun z : X × Y ↦ ENNReal.ofReal (P₁.density t x.fst (WithLp.toLp 2 z).fst *
            P₂.density t x.snd (WithLp.toLp 2 z).snd)) =
        fun z ↦ ENNReal.ofReal (P₁.density t x.fst z.fst) *
          ENNReal.ofReal (P₂.density t x.snd z.snd) from
        funext fun _ ↦ ENNReal.ofReal_mul (P₁.density_nonneg t ht _ _),
      lintegral_prod _ hm_prod.aemeasurable]
    simp_rw [fun z₁ ↦ (by
      rw [lintegral_const_mul _ (P₂.measurable_density_right ht _).ennreal_ofReal,
        P₂.lintegral_density_eq_one t ht _, mul_one] :
        ∫⁻ z₂, ENNReal.ofReal (P₁.density t x.fst z₁) *
          ENNReal.ofReal (P₂.density t x.snd z₂) ∂N.reference =
          ENNReal.ofReal (P₁.density t x.fst z₁))]
    exact P₁.lintegral_density_eq_one t ht _
  chapmanKolmogorov_lintegral s hs t ht x y := by
    have hof := WithLp.measurable_ofLp 2 (X × Y)
    have hm_to : Measurable (fun z : WithLp 2 (X × Y) ↦
        ENNReal.ofReal (P₁.density s x.fst z.fst * P₂.density s x.snd z.snd) *
          ENNReal.ofReal (P₁.density t z.fst y.fst * P₂.density t z.snd y.snd)) :=
      (((P₁.measurable_density_right hs _).comp (measurable_fst.comp hof)).mul
        ((P₂.measurable_density_right hs _).comp (measurable_snd.comp hof))).ennreal_ofReal.mul
        (((P₁.measurable_density_left ht _).comp (measurable_fst.comp hof)).mul
          ((P₂.measurable_density_left ht _).comp
            (measurable_snd.comp hof))).ennreal_ofReal
    have hm1 : Measurable (fun z₁ : X ↦
        ENNReal.ofReal (P₁.density s x.fst z₁) * ENNReal.ofReal (P₁.density t z₁ y.fst)) :=
      (P₁.measurable_density_right hs _).ennreal_ofReal.mul
        (P₁.measurable_density_left ht _).ennreal_ofReal
    have hm2 : Measurable (fun z₂ : Y ↦
        ENNReal.ofReal (P₂.density s x.snd z₂) * ENNReal.ofReal (P₂.density t z₂ y.snd)) :=
      (P₂.measurable_density_right hs _).ennreal_ofReal.mul
        (P₂.measurable_density_left ht _).ennreal_ofReal
    have hm_prod : Measurable (fun z : X × Y ↦
        (ENNReal.ofReal (P₁.density s x.fst z.fst) * ENNReal.ofReal (P₁.density t z.fst y.fst)) *
          (ENNReal.ofReal (P₂.density s x.snd z.snd) *
            ENNReal.ofReal (P₂.density t z.snd y.snd))) :=
      (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
    rw [prodMetricMeasure_reference, lintegral_map hm_to (WithLp.measurable_toLp 2 (X × Y)),
      show (fun z : X × Y ↦
          ENNReal.ofReal (P₁.density s x.fst (WithLp.toLp 2 z).fst *
            P₂.density s x.snd (WithLp.toLp 2 z).snd) *
          ENNReal.ofReal (P₁.density t (WithLp.toLp 2 z).fst y.fst *
            P₂.density t (WithLp.toLp 2 z).snd y.snd)) =
        fun z : X × Y ↦
          (ENNReal.ofReal (P₁.density s x.fst z.fst) * ENNReal.ofReal (P₁.density t z.fst y.fst)) *
            (ENNReal.ofReal (P₂.density s x.snd z.snd) *
              ENNReal.ofReal (P₂.density t z.snd y.snd)) from
        funext fun z ↦ by
          simp only [WithLp.toLp_fst, WithLp.toLp_snd]
          rw [ENNReal.ofReal_mul (P₁.density_nonneg s hs _ _),
            ENNReal.ofReal_mul (P₁.density_nonneg t ht _ _)]
          ring,
      lintegral_prod _ hm_prod.aemeasurable]
    simp_rw [fun z₁ ↦ (by
      rw [lintegral_const_mul _ hm2, P₂.chapmanKolmogorov_lintegral s hs t ht x.snd y.snd] :
        ∫⁻ z₂, (ENNReal.ofReal (P₁.density s x.fst z₁) * ENNReal.ofReal (P₁.density t z₁ y.fst)) *
          (ENNReal.ofReal (P₂.density s x.snd z₂) * ENNReal.ofReal (P₂.density t z₂ y.snd))
          ∂N.reference =
          (ENNReal.ofReal (P₁.density s x.fst z₁) * ENNReal.ofReal (P₁.density t z₁ y.fst)) *
            ENNReal.ofReal (P₂.density (s + t) x.snd y.snd))]
    rw [lintegral_mul_const _ hm1, P₁.chapmanKolmogorov_lintegral s hs t ht x.fst y.fst,
      ← ENNReal.ofReal_mul (P₁.density_nonneg (s + t) (add_pos hs ht) _ _)]

/-- Pointwise evaluation formula for `(P₁.prod P₂).density`. -/
@[simp]
theorem prod_density (P₁ : SymmetricMarkovKernel M) (P₂ : SymmetricMarkovKernel N) (t : ℝ)
    (x y : WithLp 2 (X × Y)) :
    (P₁.prod P₂).density t x y = P₁.density t x.fst y.fst * P₂.density t x.snd y.snd := by rfl

/-- Factorization of the kernel measure of `P₁.prod P₂` at positive times as the pushforward of
the product of marginal kernel measures along `WithLp.toLp 2`. -/
theorem prod_kernelMeasure (P₁ : SymmetricMarkovKernel M) (P₂ : SymmetricMarkovKernel N) {t : ℝ}
    (ht : 0 < t) (z : WithLp 2 (X × Y)) :
    (P₁.prod P₂).kernelMeasure t z =
      ((P₁.kernelMeasure t z.fst).prod (P₂.kernelMeasure t z.snd)).map (WithLp.toLp 2) := by
  have hp1 := P₁.isProbabilityMeasure_kernelMeasure ht z.fst
  have hp2 := P₂.isProbabilityMeasure_kernelMeasure ht z.snd
  have hm_prod : Measurable (fun u : X × Y ↦
      ENNReal.ofReal (P₁.density t z.fst u.fst) * ENNReal.ofReal (P₂.density t z.snd u.snd)) :=
    ((P₁.measurable_density_right ht z.fst).comp measurable_fst).ennreal_ofReal.mul
      ((P₂.measurable_density_right ht z.snd).comp measurable_snd).ennreal_ofReal
  ext A hA
  have hm_to : Measurable (A.indicator fun w : WithLp 2 (X × Y) ↦
      ENNReal.ofReal ((P₁.prod P₂).density t z w)) :=
    ((P₁.prod P₂).measurable_density_right ht z).ennreal_ofReal.indicator hA
  have hA' : MeasurableSet (WithLp.toLp 2 ⁻¹' A) := (WithLp.measurable_toLp 2 (X × Y)) hA
  have hcongr :
      (fun u : X × Y ↦ A.indicator (fun w ↦ ENNReal.ofReal ((P₁.prod P₂).density t z w))
        (WithLp.toLp 2 u)) =
      (WithLp.toLp 2 ⁻¹' A).indicator (fun u : X × Y ↦
        ENNReal.ofReal (P₁.density t z.fst u.fst) * ENNReal.ofReal (P₂.density t z.snd u.snd)) := by
    ext u
    by_cases hu : WithLp.toLp 2 u ∈ A
    · simp only [Set.indicator_of_mem hu,
        Set.indicator_of_mem (show u ∈ WithLp.toLp 2 ⁻¹' A from hu),
        prod_density, WithLp.toLp_fst, WithLp.toLp_snd]
      exact ENNReal.ofReal_mul (P₁.density_nonneg t ht _ _)
    · simp only [Set.indicator_of_notMem hu,
        Set.indicator_of_notMem (show u ∉ WithLp.toLp 2 ⁻¹' A from hu)]
  have hsec (u₁ : X) : (P₂.kernelMeasure t z.snd) (Prod.mk u₁ ⁻¹' (WithLp.toLp 2 ⁻¹' A)) =
      ∫⁻ u₂, (WithLp.toLp 2 ⁻¹' A).indicator
        (fun u : X × Y ↦ ENNReal.ofReal (P₂.density t z.snd u.snd)) (u₁, u₂) ∂N.reference := by
    rw [kernelMeasure_def, withDensity_apply _ (measurable_prodMk_left hA'),
      ← lintegral_indicator (measurable_prodMk_left hA')]
    refine lintegral_congr fun u₂ ↦ ?_
    by_cases hu : (u₁, u₂) ∈ WithLp.toLp 2 ⁻¹' A
    · simp [Set.indicator_of_mem hu, show u₂ ∈ Prod.mk u₁ ⁻¹' (WithLp.toLp 2 ⁻¹' A) from hu]
    · simp [Set.indicator_of_notMem hu, show u₂ ∉ Prod.mk u₁ ⁻¹' (WithLp.toLp 2 ⁻¹' A) from hu]
  have hmeas_sec :
      Measurable (fun u₁ ↦ (P₂.kernelMeasure t z.snd) (Prod.mk u₁ ⁻¹' (WithLp.toLp 2 ⁻¹' A))) := by
    simp_rw [hsec]
    exact (((P₂.measurable_density_right ht z.snd).comp measurable_snd).ennreal_ofReal.indicator
      hA').lintegral_prod_right'
  rw [kernelMeasure_def, prodMetricMeasure_reference, withDensity_apply _ hA,
    ← lintegral_indicator hA, lintegral_map hm_to (WithLp.measurable_toLp 2 (X × Y)), hcongr,
    lintegral_prod _ (hm_prod.indicator hA').aemeasurable,
    Measure.map_apply (WithLp.measurable_toLp 2 (X × Y)) hA, Measure.prod_apply hA',
    kernelMeasure_def (P := P₁),
    lintegral_withDensity_eq_lintegral_mul _ (P₁.measurable_density_right ht z.fst).ennreal_ofReal
      hmeas_sec]
  refine lintegral_congr fun u₁ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [hsec u₁]
  have hind (u₂ : Y) : (WithLp.toLp 2 ⁻¹' A).indicator (fun u : X × Y ↦
        ENNReal.ofReal (P₁.density t z.fst u.fst) * ENNReal.ofReal (P₂.density t z.snd u.snd))
        (u₁, u₂) =
      ENNReal.ofReal (P₁.density t z.fst u₁) * (WithLp.toLp 2 ⁻¹' A).indicator
        (fun u : X × Y ↦ ENNReal.ofReal (P₂.density t z.snd u.snd)) (u₁, u₂) := by
    by_cases hu : (u₁, u₂) ∈ WithLp.toLp 2 ⁻¹' A <;> simp [Set.indicator, hu]
  have hm2 : Measurable (fun u₂ : Y ↦ (WithLp.toLp 2 ⁻¹' A).indicator
      (fun u : X × Y ↦ ENNReal.ofReal (P₂.density t z.snd u.snd)) (u₁, u₂)) :=
    (((P₂.measurable_density_right ht z.snd).comp measurable_snd).ennreal_ofReal.indicator
      hA').comp (measurable_const.prodMk measurable_id)
  rw [lintegral_congr hind, lintegral_const_mul _ hm2]

/-- Bounded density is preserved under tensor product of symmetric Markov kernels. -/
theorem HasBoundedDensity.prod {P₁ : SymmetricMarkovKernel M} {P₂ : SymmetricMarkovKernel N}
    (h₁ : P₁.HasBoundedDensity) (h₂ : P₂.HasBoundedDensity) :
    (P₁.prod P₂).HasBoundedDensity := by
  intro t ht
  obtain ⟨C₁, hC₁pos, hC₁⟩ := h₁ t ht
  obtain ⟨C₂, hC₂pos, hC₂⟩ := h₂ t ht
  exact ⟨C₁ * C₂, mul_pos hC₁pos hC₂pos, fun _ _ ↦
    mul_le_mul (hC₁ _ _) (hC₂ _ _) (P₂.density_nonneg t ht _ _) hC₁pos.le⟩

/-- The Dirac initial condition is preserved under `ℓ²`-tensor products. -/
theorem HasDiracInitial.prod {P₁ : SymmetricMarkovKernel M} {P₂ : SymmetricMarkovKernel N}
    (h₁ : P₁.HasDiracInitial) (h₂ : P₂.HasDiracInitial) :
    (P₁.prod P₂).HasDiracInitial := by
  intro z r hr
  let r' : ℝ := r / Real.sqrt 2
  have hr' : 0 < r' := div_pos hr (Real.sqrt_pos.2 two_pos)
  have hsub : WithLp.toLp 2 ⁻¹' (Metric.ball z r)ᶜ ⊆
      ((Metric.ball z.fst r')ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.ball z.snd r')ᶜ) := by
    intro u hu
    rw [Set.mem_preimage, Set.mem_compl_iff] at hu
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : dist u.fst z.fst < r' := by
      by_contra h1'; exact hnot.1 ⟨h1', Set.mem_univ _⟩
    have h2 : dist u.snd z.snd < r' := by
      by_contra h2'; exact hnot.2 ⟨Set.mem_univ _, h2'⟩
    have hr2 : r' ^ (2 : ℝ) + r' ^ (2 : ℝ) = r ^ (2 : ℝ) := by
      dsimp only [r']; norm_cast; rw [div_pow, Real.sq_sqrt two_pos.le]; ring
    have hsum : dist u.fst z.fst ^ (2 : ℝ) + dist u.snd z.snd ^ (2 : ℝ) < r ^ (2 : ℝ) := by
      linarith [Real.rpow_lt_rpow dist_nonneg h1 two_pos,
        Real.rpow_lt_rpow dist_nonneg h2 two_pos, hr2]
    have hdist : dist (WithLp.toLp 2 u) z < r := by
      rw [WithLp.prod_dist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, WithLp.toLp_fst, WithLp.toLp_snd, one_div]
      calc (dist u.fst z.fst ^ (2 : ℝ) + dist u.snd z.snd ^ (2 : ℝ)) ^ (2⁻¹ : ℝ)
          < (r ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) := Real.rpow_lt_rpow
            (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))
            hsum (by positivity)
        _ = r := by rw [← Real.rpow_mul hr.le]; norm_num
    exact hu (Metric.mem_ball.2 hdist)
  have hle : ∀ᶠ t in 𝓝[>] 0,
      (P₁.prod P₂).kernelMeasure t z (Metric.ball z r)ᶜ ≤
        P₁.kernelMeasure t z.fst (Metric.ball z.fst r')ᶜ +
          P₂.kernelMeasure t z.snd (Metric.ball z.snd r')ᶜ := by
    filter_upwards [self_mem_nhdsWithin] with t ht_mem
    have ht : 0 < t := mem_Ioi.1 ht_mem
    have hp1 := P₁.isProbabilityMeasure_kernelMeasure ht z.fst
    have hp2 := P₂.isProbabilityMeasure_kernelMeasure ht z.snd
    rw [prod_kernelMeasure P₁ P₂ ht z,
      Measure.map_apply (WithLp.measurable_toLp 2 (X × Y))
        Metric.isOpen_ball.isClosed_compl.measurableSet]
    calc ((P₁.kernelMeasure t z.fst).prod (P₂.kernelMeasure t z.snd))
          (WithLp.toLp 2 ⁻¹' (Metric.ball z r)ᶜ)
        ≤ ((P₁.kernelMeasure t z.fst).prod (P₂.kernelMeasure t z.snd))
            (((Metric.ball z.fst r')ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.ball z.snd r')ᶜ)) :=
          measure_mono hsub
      _ ≤ ((P₁.kernelMeasure t z.fst).prod (P₂.kernelMeasure t z.snd))
            ((Metric.ball z.fst r')ᶜ ×ˢ Set.univ) +
          ((P₁.kernelMeasure t z.fst).prod (P₂.kernelMeasure t z.snd))
            (Set.univ ×ˢ (Metric.ball z.snd r')ᶜ) :=
          measure_union_le _ _
      _ = P₁.kernelMeasure t z.fst (Metric.ball z.fst r')ᶜ +
            P₂.kernelMeasure t z.snd (Metric.ball z.snd r')ᶜ := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, measure_univ, one_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (h₁ z.fst r' hr').add (h₂ z.snd r' hr'))
    (Eventually.of_forall fun _ ↦ bot_le) hle

end Prod

/-! ### Wasserstein contraction and sharpness -/

/-- A symmetric Markov kernel satisfies **`p`-Wasserstein contraction** at curvature `K`. -/
def HasWassersteinContraction (P : SymmetricMarkovKernel M) (K : ℝ) (p : ℝ≥0∞) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ x y : X,
    TauCeti.wassersteinEDist p (P.kernelMeasure t x) (P.kernelMeasure t y) ≤
      ENNReal.ofReal (Real.exp (-K * t)) * edist x y

/-- Definitional characterization of `HasWassersteinContraction`. -/
theorem hasWassersteinContraction_def (P : SymmetricMarkovKernel M) (K : ℝ) (p : ℝ≥0∞) :
    P.HasWassersteinContraction K p ↔
      ∀ ⦃t : ℝ⦄, 0 < t → ∀ x y : X,
        TauCeti.wassersteinEDist p (P.kernelMeasure t x) (P.kernelMeasure t y) ≤
          ENNReal.ofReal (Real.exp (-K * t)) * edist x y := Iff.rfl

/-- Curvature monotonicity for pointwise Wasserstein contraction. -/
theorem HasWassersteinContraction.mono_curvature {P : SymmetricMarkovKernel M} {K K' : ℝ}
    {p : ℝ≥0∞} (h : P.HasWassersteinContraction K p) (hK : K' ≤ K) :
    P.HasWassersteinContraction K' p :=
  fun _ ht x y ↦ (h ht x y).trans (by gcongr)

/-- Exponent monotonicity: `q`-contraction implies `p`-contraction for `p ≤ q`. -/
theorem HasWassersteinContraction.mono_exponent {P : SymmetricMarkovKernel M} {K : ℝ}
    {p q : ℝ≥0∞} (h : P.HasWassersteinContraction K q) (hpq : p ≤ q) :
    P.HasWassersteinContraction K p := by
  intro t ht x y
  have := P.isProbabilityMeasure_kernelMeasure ht x
  exact (TauCeti.wassersteinEDist_mono_exponent hpq _ _).trans (h ht x y)

/-- A symmetric Markov kernel satisfies **dual `p`-Wasserstein contraction** at curvature `K`. -/
def HasDualWassersteinContraction (P : SymmetricMarkovKernel M) (K : ℝ) (p : ℝ≥0∞) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ (μ ν : Measure X),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    TauCeti.wassersteinEDist p (P.heatFlowMeasure t μ) (P.heatFlowMeasure t ν) ≤
      ENNReal.ofReal (Real.exp (-K * t)) * TauCeti.wassersteinEDist p μ ν

/-- Definitional characterization of `HasDualWassersteinContraction`. -/
theorem hasDualWassersteinContraction_def (P : SymmetricMarkovKernel M) (K : ℝ) (p : ℝ≥0∞) :
    P.HasDualWassersteinContraction K p ↔
      ∀ ⦃t : ℝ⦄, 0 < t → ∀ (μ ν : Measure X),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        TauCeti.wassersteinEDist p (P.heatFlowMeasure t μ) (P.heatFlowMeasure t ν) ≤
          ENNReal.ofReal (Real.exp (-K * t)) * TauCeti.wassersteinEDist p μ ν := Iff.rfl

/-- Curvature monotonicity for dual Wasserstein contraction. -/
theorem HasDualWassersteinContraction.mono_curvature {P : SymmetricMarkovKernel M} {K K' : ℝ}
    {p : ℝ≥0∞} (h : P.HasDualWassersteinContraction K p) (hK : K' ≤ K) :
    P.HasDualWassersteinContraction K' p :=
  fun _ ht μ ν hμ hν ↦ (h ht μ ν hμ hν).trans (by gcongr)

/-- For `p ≠ 0`, dual `p`-Wasserstein contraction implies pointwise `p`-Wasserstein contraction.
-/
theorem HasDualWassersteinContraction.hasWassersteinContraction {P : SymmetricMarkovKernel M}
    {K : ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (h : P.HasDualWassersteinContraction K p) :
    P.HasWassersteinContraction K p := fun _ ht x y ↦ by
  simpa only [P.heatFlowMeasure_dirac ht, TauCeti.wassersteinEDist_dirac_dirac hp] using
    h ht (Measure.dirac x) (Measure.dirac y) inferInstance inferInstance

/-- A symmetric Markov kernel attains **sharp `p`-Wasserstein contraction** `(SC^K_p)` if there
exist distinct `x ≠ y` and `t > 0` attaining
`W_p(p_t(x, ·) dm, p_t(y, ·) dm) = exp (-K t) edist x y`. -/
def HasSharpWassersteinContraction (P : SymmetricMarkovKernel M) (K : ℝ) (p : ℝ≥0∞) : Prop :=
  ∃ (x y : X) (t : ℝ), x ≠ y ∧ 0 < t ∧
    TauCeti.wassersteinEDist p (P.kernelMeasure t x) (P.kernelMeasure t y) =
      ENNReal.ofReal (Real.exp (-K * t)) * edist x y

/-- Definitional characterization of `HasSharpWassersteinContraction`. -/
theorem hasSharpWassersteinContraction_def (P : SymmetricMarkovKernel M) (K : ℝ) (p : ℝ≥0∞) :
    P.HasSharpWassersteinContraction K p ↔
      ∃ (x y : X) (t : ℝ), x ≠ y ∧ 0 < t ∧
        TauCeti.wassersteinEDist p (P.kernelMeasure t x) (P.kernelMeasure t y) =
          ENNReal.ofReal (Real.exp (-K * t)) * edist x y := Iff.rfl

/-- **Exponent monotonicity of sharp Wasserstein contraction.** If `p ≤ q` and `P` satisfies
`q`-Wasserstein contraction at curvature `K`, then `(SC^K_p)` implies `(SC^K_q)`. -/
theorem hasSharpWassersteinContraction_mono {P : SymmetricMarkovKernel M} {K : ℝ} {p q : ℝ≥0∞}
    (hpq : p ≤ q) (hcontr : P.HasWassersteinContraction K q)
    (hsharp : P.HasSharpWassersteinContraction K p) : P.HasSharpWassersteinContraction K q := by
  obtain ⟨x, y, t, hne, ht, heq⟩ := hsharp
  have := P.isProbabilityMeasure_kernelMeasure ht x
  exact ⟨x, y, t, hne, ht, le_antisymm (hcontr ht x y)
    (heq ▸ TauCeti.wassersteinEDist_mono_exponent hpq _ _)⟩

/-- Under `∞`-Wasserstein contraction, `(SC^K_1)` implies `(SC^K_p)` for all `1 ≤ p`. -/
theorem hasSharpWassersteinContraction_of_one {P : SymmetricMarkovKernel M} {K : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hcontr : P.HasWassersteinContraction K ∞)
    (hsharp : P.HasSharpWassersteinContraction K 1) : P.HasSharpWassersteinContraction K p :=
  hasSharpWassersteinContraction_mono hp (hcontr.mono_exponent le_top) hsharp

/-- Under `∞`-Wasserstein contraction, `(SC^K_p)` implies `(SC^K_∞)` for every `p`. -/
theorem hasSharpWassersteinContraction_top {P : SymmetricMarkovKernel M} {K : ℝ} {p : ℝ≥0∞}
    (hcontr : P.HasWassersteinContraction K ∞)
    (hsharp : P.HasSharpWassersteinContraction K p) : P.HasSharpWassersteinContraction K ∞ :=
  hasSharpWassersteinContraction_mono le_top hcontr hsharp

private theorem eq_of_le_of_add_add_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ≥0∞}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (hb₁ : b₁ ≠ ∞) (hb₃ : b₃ ≠ ∞)
    (hsum : b₁ + b₂ + b₃ ≤ a₁ + a₂ + a₃) : a₂ = b₂ := by
  refine le_antisymm h₂ (le_of_not_gt fun hlt ↦ ?_)
  exact (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hb₃ h₃)
    (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hb₁ h₁) h₁ hlt) h₃).not_ge hsum

/-- **Propagation of sharp Wasserstein contraction along geodesics and intermediate times.**
For any `p ∈ [1, ∞]`, if `P` satisfies dual `p`-Wasserstein contraction at curvature `K` and
attains equality between `x` and `y` at time `t > 0`, then along any constant-speed geodesic
`γ : [0, 1] → X` joining `x` to `y`, equality holds between `γ a` and `γ b` at every
intermediate time `s ∈ (0, t]` and for all `a ≤ b` in `[0, 1]`. -/
theorem sharpWassersteinContraction_along_geodesic {P : SymmetricMarkovKernel M} {K : ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hdual : P.HasDualWassersteinContraction K p) {x y : X} {t : ℝ}
    (ht : 0 < t)
    (hsharp : TauCeti.wassersteinEDist p (P.kernelMeasure t x) (P.kernelMeasure t y) =
      ENNReal.ofReal (Real.exp (-K * t)) * edist x y)
    {γ : Set.Icc (0 : ℝ) 1 → X}
    (hγ0 : γ ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ = x)
    (hγ1 : γ ⟨1, Set.right_mem_Icc.2 zero_le_one⟩ = y)
    (hγ : ∀ a b : Set.Icc (0 : ℝ) 1, dist (γ a) (γ b) = |(b : ℝ) - (a : ℝ)| * dist x y)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 t) {a b : Set.Icc (0 : ℝ) 1} (hab : a ≤ b) :
    TauCeti.wassersteinEDist p (P.kernelMeasure s (γ a)) (P.kernelMeasure s (γ b)) =
      ENNReal.ofReal (Real.exp (-K * s) * dist (γ a) (γ b)) := by
  have hcontr := hdual.hasWassersteinContraction (zero_lt_one.trans_le hp).ne'
  have htri (u v w : X) :
      TauCeti.wassersteinEDist p (P.kernelMeasure t u) (P.kernelMeasure t w) ≤
        TauCeti.wassersteinEDist p (P.kernelMeasure t u) (P.kernelMeasure t v) +
          TauCeti.wassersteinEDist p (P.kernelMeasure t v) (P.kernelMeasure t w) := by
    have := P.isProbabilityMeasure_kernelMeasure ht v
    exact TauCeti.wassersteinEDist_triangle measurable_edist hp _ _ _
  let i0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  let i1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  have hdist_sum : dist (γ i0) (γ a) + dist (γ a) (γ b) + dist (γ b) (γ i1) = dist x y := by
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    rw [hγ i0 a, hγ a b, hγ b i1]
    simp only [i0, i1, sub_zero, abs_of_nonneg a.2.1, abs_of_nonneg (sub_nonneg.2 hab'),
      abs_of_nonneg (sub_nonneg.2 b.2.2)]
    ring
  have hed_sum : ENNReal.ofReal (Real.exp (-K * t)) * edist (γ i0) (γ a) +
      ENNReal.ofReal (Real.exp (-K * t)) * edist (γ a) (γ b) +
      ENNReal.ofReal (Real.exp (-K * t)) * edist (γ b) (γ i1) =
      ENNReal.ofReal (Real.exp (-K * t)) * edist x y := by
    rw [← mul_add, ← mul_add, edist_dist, edist_dist, edist_dist, edist_dist,
      ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg, hdist_sum]
  have hle_sum : ENNReal.ofReal (Real.exp (-K * t)) * edist x y ≤
      TauCeti.wassersteinEDist p (P.kernelMeasure t (γ i0)) (P.kernelMeasure t (γ a)) +
        TauCeti.wassersteinEDist p (P.kernelMeasure t (γ a)) (P.kernelMeasure t (γ b)) +
        TauCeti.wassersteinEDist p (P.kernelMeasure t (γ b)) (P.kernelMeasure t (γ i1)) :=
    (by rw [hγ0, hγ1, hsharp] : _ = TauCeti.wassersteinEDist p (P.kernelMeasure t (γ i0))
        (P.kernelMeasure t (γ i1))).trans_le <| (htri (γ i0) (γ b) (γ i1)).trans
      (by gcongr; exact htri (γ i0) (γ a) (γ b))
  have heq_t :
      TauCeti.wassersteinEDist p (P.kernelMeasure t (γ a)) (P.kernelMeasure t (γ b)) =
        ENNReal.ofReal (Real.exp (-K * t)) * edist (γ a) (γ b) :=
    eq_of_le_of_add_add_le (hcontr ht (γ i0) (γ a)) (hcontr ht (γ a) (γ b))
      (hcontr ht (γ b) (γ i1)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) (hed_sum.trans_le hle_sum)
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · rw [heq_t, edist_dist, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · have hts : 0 < t - s := sub_pos.2 hst
    have hdual_ab :
        TauCeti.wassersteinEDist p (P.kernelMeasure t (γ a)) (P.kernelMeasure t (γ b)) ≤
          ENNReal.ofReal (Real.exp (-K * (t - s))) *
            TauCeti.wassersteinEDist p (P.kernelMeasure s (γ a)) (P.kernelMeasure s (γ b)) := by
      simpa only [P.heatFlowMeasure_kernelMeasure hs.1 hts, add_sub_cancel] using
        hdual hts (P.kernelMeasure s (γ a)) (P.kernelMeasure s (γ b))
          (P.isProbabilityMeasure_kernelMeasure hs.1 (γ a))
          (P.isProbabilityMeasure_kernelMeasure hs.1 (γ b))
    have hfac : ENNReal.ofReal (Real.exp (-K * t)) =
        ENNReal.ofReal (Real.exp (-K * (t - s))) * ENNReal.ofReal (Real.exp (-K * s)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
    have hlower : ENNReal.ofReal (Real.exp (-K * s)) * edist (γ a) (γ b) ≤
        TauCeti.wassersteinEDist p (P.kernelMeasure s (γ a)) (P.kernelMeasure s (γ b)) :=
      (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top).1 <| by rw [← mul_assoc, ← hfac, ← heq_t]; exact hdual_ab
    rw [le_antisymm (hcontr hs.1 (γ a) (γ b)) hlower, edist_dist,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

end SymmetricMarkovKernel

end SymmetricMarkovKernel

/-! ### Separation of `SymmetricMarkovKernel` from `HasDiracInitial` -/

section Separation

/-- There exist a complete separable Borel probability metric-measure space `M` on `ℝ` and a
strictly positive, uniformly bounded `SymmetricMarkovKernel` on `M` that does not satisfy
`HasDiracInitial`, realized by the constant density `fun t _ _ ↦ if 0 < t then 1 else 0` on
`(ℝ, |·|, (1 / 2) • (δ₀ + δ₁))`. -/
theorem exists_symmetricMarkovKernel_not_hasDiracInitial :
    ∃ (M : TauCeti.MetricMeasureSpace ℝ) (P : SymmetricMarkovKernel M),
      IsProbabilityMeasure M.reference ∧
        P.IsStrictlyPositive ∧ P.HasBoundedDensity ∧ ¬ P.HasDiracInitial := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, smul_apply, FunLike.coe_add, Pi.add_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, one_div]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let M : TauCeti.MetricMeasureSpace ℝ := TauCeti.MetricMeasureSpace.ofFinite μ
  have hMref : M.reference = μ := TauCeti.MetricMeasureSpace.reference_ofFinite μ
  have hM_univ : M.reference Set.univ = 1 := hMref ▸ hμ_univ
  let P : SymmetricMarkovKernel M :=
    { density := fun t _ _ ↦ if 0 < t then 1 else 0
      density_nonneg := fun t ht _ _ ↦ by simp [ht]
      density_nonpos := fun t ht _ _ ↦ by simp [ht.not_gt]
      density_symm := fun _ _ _ _ ↦ rfl
      measurable_density := fun _ _ ↦ measurable_const
      lintegral_density_eq_one := fun t ht _ ↦ by simp [ht, hM_univ]
      chapmanKolmogorov_lintegral := fun s hs t ht _ _ ↦ by
        simp [hs, ht, add_pos hs ht, hM_univ] }
  refine ⟨M, P, hMref ▸ hprob, fun t ht x ↦ ?_, fun t ht ↦ ?_, fun hdir ↦ ?_⟩
  · exact Eventually.of_forall fun _ ↦ by simp [P, ht]
  · exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [P, ht]⟩
  · have htend := hdir 0 (1 / 2) (by norm_num)
    have h0 : (0 : ℝ) ∉ (Metric.ball (0 : ℝ) (1 / 2))ᶜ :=
      Set.notMem_compl_iff.2 (Metric.mem_ball_self (by norm_num))
    have h1 : (1 : ℝ) ∈ (Metric.ball (0 : ℝ) (1 / 2))ᶜ := by
      simp [Metric.mem_ball]; norm_num
    have hconst : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        P.kernelMeasure t 0 (Metric.ball (0 : ℝ) (1 / 2))ᶜ = (1 / 2 : ℝ≥0∞) := by
      filter_upwards [self_mem_nhdsWithin] with t ht_mem
      have ht : 0 < t := mem_Ioi.1 ht_mem
      rw [SymmetricMarkovKernel.kernelMeasure_def, hMref,
        withDensity_apply _ Metric.isOpen_ball.isClosed_compl.measurableSet,
        setLIntegral_congr_fun Metric.isOpen_ball.isClosed_compl.measurableSet
          (fun y _ ↦ show ENNReal.ofReal (P.density t 0 y) = 1 by simp [P, ht]),
        setLIntegral_one]
      simp only [μ, smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul]
      rw [Measure.dirac_apply_of_mem h1,
        Measure.dirac_apply' _ Metric.isOpen_ball.isClosed_compl.measurableSet,
        Set.indicator_of_notMem h0]
      simp
    have hhalf_eq : (1 / 2 : ℝ≥0∞) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hconst)) htend
    norm_num at hhalf_eq

end Separation

/-! ### Concrete `[Nontrivial]` Gaussian witness -/

section GaussianWitness

/-- The standard 1D Euclidean Gaussian heat kernel density
`(4 π t)^(-1/2) * exp (-(x - y)² / (4 t))` for `t > 0`, and `0` for `t ≤ 0`. -/
def gaussianHeatDensity (t x y : ℝ) : ℝ :=
  if 0 < t then (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t)) else 0

/-- Definitional unfolding of `gaussianHeatDensity`. -/
theorem gaussianHeatDensity_def (t x y : ℝ) :
    gaussianHeatDensity t x y =
      if 0 < t then (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t))
      else 0 := by rfl

/-- Evaluation of `gaussianHeatDensity` for positive times `t > 0`. -/
theorem gaussianHeatDensity_of_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    gaussianHeatDensity t x y =
      (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t)) := by
  simp [gaussianHeatDensity, ht]

/-- Vanishing of `gaussianHeatDensity` for nonpositive times `t ≤ 0`. -/
theorem gaussianHeatDensity_of_nonpos {t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    gaussianHeatDensity t x y = 0 := by
  simp [gaussianHeatDensity, ht.not_gt]

private theorem gaussianHeatDensity_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 < gaussianHeatDensity t x y := by
  rw [gaussianHeatDensity_of_pos ht]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

private theorem rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]

private theorem integral_gaussian_quad {a : ℝ} (c : ℝ) :
    ∫ z : ℝ, Real.exp (-a * (z - c) ^ 2) ∂volume = Real.sqrt (Real.pi / a) := by
  rw [MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun z : ℝ ↦ Real.exp (-a * z ^ 2)) c]
  exact integral_gaussian a

/-- The standard **1D Gaussian heat kernel** on `weightedLineMetricMeasure 0 0`
(`(ℝ, |·|, ℒ¹)`). -/
def gaussianHeatKernelReal : SymmetricMarkovKernel (weightedLineMetricMeasure 0 0) where
  density := gaussianHeatDensity
  density_nonneg _ ht x y := (gaussianHeatDensity_pos ht x y).le
  density_nonpos _ ht x y := gaussianHeatDensity_of_nonpos ht x y
  density_symm t ht x y := by simp only [gaussianHeatDensity_of_pos ht]; congr 2; ring
  measurable_density t ht :=
    (by simp_rw [gaussianHeatDensity_of_pos ht]; fun_prop :
      Continuous (fun p : ℝ × ℝ ↦ gaussianHeatDensity t p.fst p.snd)).measurable
  lintegral_density_eq_one t ht x := by
    rw [weightedLineMetricMeasure_zero_zero_reference]
    have hcoeff : 0 < 4 * Real.pi * t := by positivity
    have hfun : (fun y : ℝ ↦ gaussianHeatDensity t x y) = fun y ↦
        (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (4 * t)) * (y - x) ^ 2) := by
      ext y; rw [gaussianHeatDensity_of_pos ht]; congr 2; field_simp; ring
    have hint : Integrable (fun y : ℝ ↦ gaussianHeatDensity t x y) volume := hfun ▸
      ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * t))).comp_sub_right
        x).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y ↦ (gaussianHeatDensity_pos ht x y).le),
      hfun, integral_const_mul, integral_gaussian_quad x, rpow_neg_half_eq_inv_sqrt hcoeff,
      show Real.pi / (1 / (4 * t)) = 4 * Real.pi * t by field_simp,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 hcoeff), ENNReal.ofReal_one]
  chapmanKolmogorov_lintegral s hs t ht x y := by
    rw [weightedLineMetricMeasure_zero_zero_reference]
    have hst : 0 < s + t := add_pos hs ht
    let a : ℝ := (s + t) / (4 * s * t); let c : ℝ := (t * x + s * y) / (s + t)
    have ha : 0 < a := by positivity
    have hsq (z : ℝ) : -(x - z) ^ 2 / (4 * s) + -(z - y) ^ 2 / (4 * t) =
        -a * (z - c) ^ 2 + -(x - y) ^ 2 / (4 * (s + t)) := by
      dsimp only [a, c]; field_simp [hs.ne', ht.ne', hst.ne']; ring
    have hrew (z : ℝ) : gaussianHeatDensity s x z * gaussianHeatDensity t z y =
        ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x - y) ^ 2 / (4 * (s + t)))) * Real.exp (-a * (z - c) ^ 2) := by
      rw [gaussianHeatDensity_of_pos hs, gaussianHeatDensity_of_pos ht,
        show (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - z) ^ 2 / (4 * s)) *
            ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z - y) ^ 2 / (4 * t))) =
            ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) *
            (Real.exp (-(x - z) ^ 2 / (4 * s)) * Real.exp (-(z - y) ^ 2 / (4 * t))) by ring,
        ← Real.exp_add, hsq z, Real.exp_add]; ring
    have hint : Integrable (fun z ↦ gaussianHeatDensity s x z * gaussianHeatDensity t z y)
        volume := by
      simp_rw [hrew]; exact ((integrable_exp_neg_mul_sq ha).comp_sub_right c).const_mul _
    rw [show (fun z ↦ ENNReal.ofReal (gaussianHeatDensity s x z) *
          ENNReal.ofReal (gaussianHeatDensity t z y)) =
        fun z ↦ ENNReal.ofReal (gaussianHeatDensity s x z * gaussianHeatDensity t z y) from
        funext fun z ↦ (ENNReal.ofReal_mul (gaussianHeatDensity_pos hs x z).le).symm,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z ↦
        mul_nonneg (gaussianHeatDensity_pos hs x z).le (gaussianHeatDensity_pos ht z y).le)]
    congr 1
    simp_rw [hrew]
    rw [integral_const_mul, integral_gaussian_quad c, gaussianHeatDensity_of_pos hst,
      rpow_neg_half_eq_inv_sqrt (by positivity : 0 < 4 * Real.pi * s),
      rpow_neg_half_eq_inv_sqrt (by positivity : 0 < 4 * Real.pi * t),
      rpow_neg_half_eq_inv_sqrt (by positivity : 0 < 4 * Real.pi * (s + t))]
    have hsqmul : Real.sqrt (Real.pi / a) = Real.sqrt (4 * Real.pi * s) *
        Real.sqrt (4 * Real.pi * t) / Real.sqrt (4 * Real.pi * (s + t)) := by
      rw [show Real.pi / a = (4 * Real.pi * s) * (4 * Real.pi * t) / (4 * Real.pi * (s + t)) by
        dsimp only [a]; field_simp [hs.ne', ht.ne', hst.ne', Real.pi_ne_zero],
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have h1 : Real.sqrt (4 * Real.pi * s) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    have h2 : Real.sqrt (4 * Real.pi * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    rw [hsqmul, show (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-(x - y) ^ 2 / (4 * (s + t))) * (Real.sqrt (4 * Real.pi * s) *
        Real.sqrt (4 * Real.pi * t) / Real.sqrt (4 * Real.pi * (s + t))) =
        ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.sqrt (4 * Real.pi * s)) *
        ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.sqrt (4 * Real.pi * t)) *
        ((Real.sqrt (4 * Real.pi * (s + t)))⁻¹ *
          Real.exp (-(x - y) ^ 2 / (4 * (s + t)))) by ring,
      inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_mul, one_mul]

/-- The density of `gaussianHeatKernelReal` equals `gaussianHeatDensity`. -/
@[simp]
theorem gaussianHeatKernelReal_density (t x y : ℝ) :
    gaussianHeatKernelReal.density t x y = gaussianHeatDensity t x y := by rfl

/-- Evaluation of `gaussianHeatKernelReal.density` for positive times `t > 0`. -/
theorem gaussianHeatKernelReal_density_of_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    gaussianHeatKernelReal.density t x y =
      (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t)) :=
  gaussianHeatDensity_of_pos ht x y

/-- `gaussianHeatKernelReal` is strictly positive everywhere. -/
theorem gaussianHeatKernelReal_isStrictlyPositive : gaussianHeatKernelReal.IsStrictlyPositive :=
  fun _ ht x ↦ Eventually.of_forall fun y ↦ gaussianHeatDensity_pos ht x y

/-- `gaussianHeatKernelReal` has uniformly bounded density `(4 π t)^(-1/2)`. -/
theorem gaussianHeatKernelReal_hasBoundedDensity : gaussianHeatKernelReal.HasBoundedDensity := by
  intro t ht
  refine ⟨(4 * Real.pi * t) ^ (-(1 / 2 : ℝ)), Real.rpow_pos_of_pos (by positivity) _,
    fun x y ↦ ?_⟩
  rw [gaussianHeatKernelReal_density_of_pos ht]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
      (by positivity)))

/-- `gaussianHeatKernelReal` is ultracontractive. -/
theorem gaussianHeatKernelReal_isUltracontractive : gaussianHeatKernelReal.IsUltracontractive :=
  gaussianHeatKernelReal_hasBoundedDensity.isUltracontractive

/-- Translation equivariance: `kernelMeasure t x` is the pushforward of `kernelMeasure t 0` by
`(· + x)`. -/
theorem gaussianHeatKernelReal_kernelMeasure_eq_map_add (t x : ℝ) :
    gaussianHeatKernelReal.kernelMeasure t x =
      (gaussianHeatKernelReal.kernelMeasure t 0).map (· + x) := by
  ext A hA
  rw [Measure.map_apply (measurable_add_const x) hA, SymmetricMarkovKernel.kernelMeasure_def,
    SymmetricMarkovKernel.kernelMeasure_def, weightedLineMetricMeasure_zero_zero_reference,
    withDensity_apply _ hA, withDensity_apply _ ((measurable_add_const x) hA),
    ← lintegral_indicator hA, ← lintegral_indicator ((measurable_add_const x) hA),
    ← MeasureTheory.lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y ↦ A.indicator (fun z ↦ ENNReal.ofReal (gaussianHeatKernelReal.density t x z)) y) x]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u + x ∈ A
  · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (show u ∈ (· + x) ⁻¹' A from hu),
      gaussianHeatKernelReal_density]
    by_cases ht : 0 < t
    · simp only [gaussianHeatDensity_of_pos ht]; congr 3; ring
    · simp [gaussianHeatDensity_of_nonpos (le_of_not_gt ht)]
  · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show u ∉ (· + x) ⁻¹' A from hu)]

private theorem volume_map_mul_left {a : ℝ} (ha : a ≠ 0) :
    (volume : Measure ℝ).map (a * ·) = ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul a) hs, Real.volume_preimage_mul_left ha s,
    smul_apply, smul_eq_mul]

private theorem gaussianHeatKernelReal_kernelMeasure_zero_eq_map_mul {t : ℝ} (ht : 0 < t) :
    gaussianHeatKernelReal.kernelMeasure t 0 =
      (gaussianHeatKernelReal.kernelMeasure 1 0).map (Real.sqrt t * ·) := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hinv_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt t)⁻¹ :=
    ENNReal.ofReal_pos.2 (inv_pos.2 hsqrt_pos)
  have hscale (u : ℝ) : gaussianHeatKernelReal.density t 0 (Real.sqrt t * u) =
      (Real.sqrt t)⁻¹ * gaussianHeatKernelReal.density 1 0 u := by
    rw [gaussianHeatKernelReal_density_of_pos ht, gaussianHeatKernelReal_density_of_pos one_pos,
      rpow_neg_half_eq_inv_sqrt (by positivity : 0 < 4 * Real.pi * t),
      rpow_neg_half_eq_inv_sqrt (by positivity : 0 < 4 * Real.pi * 1),
      show 4 * Real.pi * t = (4 * Real.pi * 1) * t by ring,
      Real.sqrt_mul (by positivity), mul_inv,
      show -(0 - Real.sqrt t * u) ^ 2 / (4 * t) = -(0 - u) ^ 2 / (4 * 1) by
        rw [show (0 - Real.sqrt t * u) ^ 2 = Real.sqrt t ^ 2 * (0 - u) ^ 2 by ring,
          Real.sq_sqrt ht.le]; field_simp [ht.ne']]
    ring
  ext A hA
  refine (ENNReal.mul_right_inj hinv_pos.ne' ENNReal.ofReal_ne_top).1 ?_
  have hL : ENNReal.ofReal (Real.sqrt t)⁻¹ * gaussianHeatKernelReal.kernelMeasure t 0 A =
      ∫⁻ u, A.indicator (fun z ↦ ENNReal.ofReal (gaussianHeatKernelReal.density t 0 z))
        (Real.sqrt t * u) ∂volume := by
    rw [SymmetricMarkovKernel.kernelMeasure_def, weightedLineMetricMeasure_zero_zero_reference,
      withDensity_apply _ hA, ← lintegral_indicator hA]
    have hmap := lintegral_map
      ((gaussianHeatKernelReal.measurable_density_right ht 0).ennreal_ofReal.indicator hA)
      (measurable_const_mul (Real.sqrt t)) (μ := (volume : Measure ℝ))
    rw [volume_map_mul_left hsqrt_pos.ne', abs_of_pos (inv_pos.2 hsqrt_pos),
      lintegral_smul_measure, smul_eq_mul] at hmap
    exact hmap
  have hA' : MeasurableSet ((Real.sqrt t * ·) ⁻¹' A) := (measurable_const_mul (Real.sqrt t)) hA
  have hR : ENNReal.ofReal (Real.sqrt t)⁻¹ *
      ((gaussianHeatKernelReal.kernelMeasure 1 0).map (Real.sqrt t * ·)) A =
      ∫⁻ u, A.indicator (fun z ↦ ENNReal.ofReal (gaussianHeatKernelReal.density t 0 z))
        (Real.sqrt t * u) ∂volume := by
    rw [Measure.map_apply (measurable_const_mul (Real.sqrt t)) hA,
      SymmetricMarkovKernel.kernelMeasure_def, weightedLineMetricMeasure_zero_zero_reference,
      withDensity_apply _ hA', ← lintegral_indicator hA', ← lintegral_const_mul _
        ((gaussianHeatKernelReal.measurable_density_right one_pos 0).ennreal_ofReal.indicator hA')]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : Real.sqrt t * u ∈ A
    · simp only [Set.indicator_of_mem hu,
        Set.indicator_of_mem (show u ∈ (Real.sqrt t * ·) ⁻¹' A from hu),
        hscale u, ENNReal.ofReal_mul (inv_nonneg.2 hsqrt_pos.le)]
    · simp [Set.indicator_of_notMem hu,
        Set.indicator_of_notMem (show u ∉ (Real.sqrt t * ·) ⁻¹' A from hu)]
  exact hL.trans hR.symm

/-- `gaussianHeatKernelReal` satisfies the Dirac initial condition `HasDiracInitial`. -/
theorem gaussianHeatKernelReal_hasDiracInitial : gaussianHeatKernelReal.HasDiracInitial := by
  intro x r hr
  let μ₁ : Measure ℝ := gaussianHeatKernelReal.kernelMeasure 1 0
  have hprob := gaussianHeatKernelReal.isProbabilityMeasure_kernelMeasure one_pos 0
  let E : ℕ → Set ℝ := fun n ↦ (Metric.ball (0 : ℝ) (n : ℝ))ᶜ
  have hE_inter : (⋂ n : ℕ, E n) = ∅ := by
    ext u
    simp only [Set.mem_iInter, E, Set.mem_compl_iff, Metric.mem_ball, Real.dist_eq, sub_zero,
      Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact exists_nat_gt |u|
  have hE_tendsto : Tendsto (fun n : ℕ ↦ μ₁ (E n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (s := E)
      (fun _ ↦ Metric.isOpen_ball.isClosed_compl.measurableSet.nullMeasurableSet)
      (fun _ _ hmn ↦ Set.compl_subset_compl.2 (Metric.ball_subset_ball (Nat.cast_le.2 hmn)))
      ⟨0, measure_ne_top μ₁ (E 0)⟩
    simpa only [Function.comp_def, hE_inter, measure_empty] using h
  have hball_tendsto : Tendsto (fun R : ℝ ↦ μ₁ (Metric.ball (0 : ℝ) R)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hE_tendsto.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact measure_mono (Set.compl_subset_compl.2 (Metric.ball_subset_ball (Nat.floor_le hR)))
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)))
  have hsqrt_tendsto : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt hsqrt0
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact Real.sqrt_pos.2 (mem_Ioi.1 ht))
  have hrad_tendsto : Tendsto (fun t : ℝ ↦ r / Real.sqrt t) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      Tendsto.const_mul_atTop hr (tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto)
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      gaussianHeatKernelReal.kernelMeasure t x (Metric.ball x r)ᶜ =
        μ₁ (Metric.ball (0 : ℝ) (r / Real.sqrt t))ᶜ := by
    filter_upwards [self_mem_nhdsWithin] with t ht_mem
    have ht : 0 < t := mem_Ioi.1 ht_mem
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hball_add : (· + x) ⁻¹' (Metric.ball x r)ᶜ = (Metric.ball (0 : ℝ) r)ᶜ := by
      ext u; simp [Metric.mem_ball]
    have hball_mul : (Real.sqrt t * ·) ⁻¹' (Metric.ball (0 : ℝ) r)ᶜ =
        (Metric.ball (0 : ℝ) (r / Real.sqrt t))ᶜ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_mul, abs_of_pos hsqrt_pos]
      rw [mul_comm, lt_div_iff₀ hsqrt_pos]
    rw [gaussianHeatKernelReal_kernelMeasure_eq_map_add t x,
      Measure.map_apply (measurable_add_const x) Metric.isOpen_ball.isClosed_compl.measurableSet,
      hball_add, gaussianHeatKernelReal_kernelMeasure_zero_eq_map_mul ht,
      Measure.map_apply (measurable_const_mul (Real.sqrt t))
        Metric.isOpen_ball.isClosed_compl.measurableSet,
      hball_mul]
  exact (hball_tendsto.comp hrad_tendsto).congr' (EventuallyEq.symm heq)

/-- The dual heat flow of `gaussianHeatKernelReal` equals convolution with `kernelMeasure t 0`. -/
theorem gaussianHeatKernelReal_heatFlowMeasure_eq_conv {t : ℝ} (ht : 0 < t)
    (μ : Measure ℝ) [SFinite μ] :
    gaussianHeatKernelReal.heatFlowMeasure t μ =
      μ ∗ gaussianHeatKernelReal.kernelMeasure t 0 := by
  have := gaussianHeatKernelReal.isProbabilityMeasure_kernelMeasure ht 0
  ext A hA
  rw [Measure.conv, Measure.map_apply measurable_add hA, Measure.prod_apply (measurable_add hA),
    SymmetricMarkovKernel.heatFlowMeasure_def, weightedLineMetricMeasure_zero_zero_reference,
    withDensity_apply _ hA]
  have hinner (x : ℝ) : gaussianHeatKernelReal.kernelMeasure t 0
      (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.fst + p.snd) ⁻¹' A)) =
      ∫⁻ y in A, ENNReal.ofReal (gaussianHeatKernelReal.density t x y) := by
    rw [show Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.fst + p.snd) ⁻¹' A) = (· + x) ⁻¹' A by
      ext u; simp [add_comm], ← Measure.map_apply (measurable_add_const x) hA,
      ← gaussianHeatKernelReal_kernelMeasure_eq_map_add t x,
      SymmetricMarkovKernel.kernelMeasure_def,
      weightedLineMetricMeasure_zero_zero_reference, withDensity_apply _ hA]
  simp_rw [hinner]
  exact lintegral_lintegral_swap (μ := (volume : Measure ℝ).restrict A) (ν := μ)
    ((gaussianHeatKernelReal.measurable_density t ht).comp
      measurable_swap).ennreal_ofReal.aemeasurable

/-- Exact `p`-Wasserstein distance between 1D Gaussian heat kernels: for every `1 ≤ p` and
`t > 0`, `W_p(p_t(x, ·), p_t(y, ·)) = edist x y`. -/
theorem gaussianHeatKernelReal_wassersteinEDist {p : ℝ≥0∞} (hp : 1 ≤ p) {t : ℝ}
    (ht : 0 < t) (x y : ℝ) :
    TauCeti.wassersteinEDist p (gaussianHeatKernelReal.kernelMeasure t x)
      (gaussianHeatKernelReal.kernelMeasure t y) = edist x y := by
  have := gaussianHeatKernelReal.isProbabilityMeasure_kernelMeasure ht x
  have hshift : gaussianHeatKernelReal.kernelMeasure t y =
      (gaussianHeatKernelReal.kernelMeasure t x).map (· + (y - x)) := by
    rw [gaussianHeatKernelReal_kernelMeasure_eq_map_add t x,
      gaussianHeatKernelReal_kernelMeasure_eq_map_add t y,
      Measure.map_map (measurable_add_const _) (measurable_add_const _)]
    congr 1; ext u; dsimp; ring
  rw [hshift, TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist hp _ (y - x),
    edist_comm, eDist_eq_eNorm_sub]

/-- `gaussianHeatKernelReal` satisfies dual `p`-Wasserstein contraction at `K = 0` for every
`p : ℝ≥0∞`. -/
theorem gaussianHeatKernelReal_hasDualWassersteinContraction_zero (p : ℝ≥0∞) :
    gaussianHeatKernelReal.HasDualWassersteinContraction 0 p := by
  intro t ht μ ν hμ hν
  have := gaussianHeatKernelReal.isProbabilityMeasure_kernelMeasure ht 0
  rw [gaussianHeatKernelReal_heatFlowMeasure_eq_conv ht μ,
    gaussianHeatKernelReal_heatFlowMeasure_eq_conv ht ν]
  simpa using TauCeti.wassersteinEDist_conv_right_le measurable_edist μ ν
    (gaussianHeatKernelReal.kernelMeasure t 0)

/-- For `1 ≤ p`, `gaussianHeatKernelReal` satisfies pointwise `p`-Wasserstein contraction at `K`
iff `K ≤ 0`. -/
theorem gaussianHeatKernelReal_hasWassersteinContraction_iff {p : ℝ≥0∞} (hp : 1 ≤ p)
    (K : ℝ) : gaussianHeatKernelReal.HasWassersteinContraction K p ↔ K ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun hK ↦ ((gaussianHeatKernelReal_hasDualWassersteinContraction_zero
      p).mono_curvature hK).hasWassersteinContraction (zero_lt_one.trans_le hp).ne'⟩
  have hpt := h one_pos (0 : ℝ) 1
  rw [gaussianHeatKernelReal_wassersteinEDist hp one_pos 0 1,
    show edist (0 : ℝ) 1 = 1 by simp [edist_dist], mul_one, mul_one, ENNReal.one_le_ofReal] at hpt
  linarith [(Real.one_le_exp_iff).1 hpt]

/-- For `1 ≤ p`, `gaussianHeatKernelReal` satisfies dual `p`-Wasserstein contraction at `K` iff
`K ≤ 0`. -/
theorem gaussianHeatKernelReal_hasDualWassersteinContraction_iff {p : ℝ≥0∞} (hp : 1 ≤ p)
    (K : ℝ) : gaussianHeatKernelReal.HasDualWassersteinContraction K p ↔ K ≤ 0 :=
  ⟨fun h ↦ (gaussianHeatKernelReal_hasWassersteinContraction_iff hp K).1
      (h.hasWassersteinContraction (zero_lt_one.trans_le hp).ne'),
    fun hK ↦ (gaussianHeatKernelReal_hasDualWassersteinContraction_zero p).mono_curvature hK⟩

/-- For `1 ≤ p`, `gaussianHeatKernelReal` attains sharp `p`-Wasserstein contraction `(SC^K_p)` iff
`K = 0`. -/
theorem gaussianHeatKernelReal_hasSharpWassersteinContraction_iff {p : ℝ≥0∞} (hp : 1 ≤ p)
    (K : ℝ) : gaussianHeatKernelReal.HasSharpWassersteinContraction K p ↔ K = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, t, hne, ht, heq⟩
    rw [gaussianHeatKernelReal_wassersteinEDist hp ht x y] at heq
    have hpos : edist x y ≠ 0 := by simpa [edist_eq_zero] using hne
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-K * t)) := by
      simpa [mul_assoc, ENNReal.mul_inv_cancel hpos (edist_ne_top x y)] using
        congrArg (· * (edist x y)⁻¹) heq
    rcases mul_eq_zero.1 ((Real.exp_eq_one_iff (-K * t)).1 (ENNReal.ofReal_eq_one.1 h1.symm))
      with hK0 | ht0
    · linarith
    · exact absurd ht0 ht.ne'
  · rintro rfl
    exact ⟨0, 1, 1, zero_ne_one, one_pos, by
      rw [gaussianHeatKernelReal_wassersteinEDist hp one_pos 0 1]; simp⟩

/-- `gaussianHeatKernelReal` attains sharp `p`-Wasserstein contraction at `K = 0` for all
`1 ≤ p`. -/
theorem gaussianHeatKernelReal_hasSharpWassersteinContraction_zero {p : ℝ≥0∞} (hp : 1 ≤ p) :
    gaussianHeatKernelReal.HasSharpWassersteinContraction 0 p :=
  (gaussianHeatKernelReal_hasSharpWassersteinContraction_iff hp 0).2 rfl

end GaussianWitness

/-! ### Non-vacuity and product checks -/

section Witnesses

-- Non-vacuity witness: `gaussianHeatKernelReal` satisfies strict positivity, ultracontractivity,
-- `HasDiracInitial`, sharp `2`-Wasserstein contraction at `K = 0`, and pointwise heat-flow
-- convergence `P_t cos(0) → 1`; its tensor product on `(ℝ × ℝ)_2` preserves bounded density and
-- `HasDiracInitial`, while `exists_symmetricMarkovKernel_not_hasDiracInitial` shows
-- `HasDiracInitial` is independent of the `SymmetricMarkovKernel` axioms.
example :
    gaussianHeatKernelReal.IsStrictlyPositive ∧
      gaussianHeatKernelReal.HasBoundedDensity ∧
      gaussianHeatKernelReal.IsUltracontractive ∧
      gaussianHeatKernelReal.HasDiracInitial ∧
      gaussianHeatKernelReal.HasSharpWassersteinContraction 0 2 ∧
      (gaussianHeatKernelReal.prod gaussianHeatKernelReal).HasBoundedDensity ∧
      (gaussianHeatKernelReal.prod gaussianHeatKernelReal).HasDiracInitial ∧
      Tendsto (fun t ↦ gaussianHeatKernelReal.heatFlow t Real.cos 0) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨gaussianHeatKernelReal_isStrictlyPositive, gaussianHeatKernelReal_hasBoundedDensity,
    gaussianHeatKernelReal_isUltracontractive, gaussianHeatKernelReal_hasDiracInitial,
    gaussianHeatKernelReal_hasSharpWassersteinContraction_zero (by norm_num),
    gaussianHeatKernelReal_hasBoundedDensity.prod gaussianHeatKernelReal_hasBoundedDensity,
    gaussianHeatKernelReal_hasDiracInitial.prod gaussianHeatKernelReal_hasDiracInitial, ?_⟩
  simpa only [Real.cos_zero] using
    gaussianHeatKernelReal_hasDiracInitial.tendsto_heatFlow_of_continuous_bounded
      Real.continuous_cos ⟨1, fun y ↦ Real.abs_cos_le_one y⟩ 0

end Witnesses

end PaperLib.MeasureTheory.OptimalTransport
