module

public import PaperLib.Statistics.Nonparametric.DirectionalKDE.SphericalSlice
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Directional Kernel Density Estimators, Differential Calculus, and Bandwidth Scaling

This module develops directional kernel density estimators on unit spheres `Metric.sphere (0 : E) 1`
in real inner product spaces `E`, their ambient gradient and Hessian calculus, tangential
stationarity and local modes, and small-bandwidth scaling:

1. **Normalizing constant and directional KDE
   (`PaperLib.ProbabilityTheory.directionalKDENormInv`,
   `PaperLib.ProbabilityTheory.directionalKDENorm`,
   `PaperLib.ProbabilityTheory.directionalKDE`)**: rotational invariance of the spherical
   normalizing integral over `(volume : Measure E).toSphere`, spherical slice reduction, chordal
   distance representation on `Metric.sphere (0 : E) 1`, and exact identification of the von
   Mises kernel `L(r) = Real.exp (-r)` with mixtures of von Mises–Fisher densities
   `PaperLib.ProbabilityTheory.vmfDensity`.
2. **Ambient gradient, Hessian, and sphere critical points
   (`PaperLib.ProbabilityTheory.directionalKDEGrad`,
   `PaperLib.ProbabilityTheory.directionalKDEHessian`,
   `PaperLib.ProbabilityTheory.sphereTanProj`,
   `PaperLib.ProbabilityTheory.IsSphereStationaryPoint`,
   `PaperLib.ProbabilityTheory.IsSphereLocalMode`,
   `PaperLib.ProbabilityTheory.IsStrictSphereLocalMode`)**: explicit ambient gradient and
   Hessian operator formulas (`TauCeti.hessianOperator`), orthogonal projection onto the tangent
   hyperplane `(ℝ x)ᗮ`, closedness of the stationary set for `C¹` functions, and Fermat's
   necessary condition for differentiable sphere local modes.
3. **Small-bandwidth scaling and gradient divergence
   (`PaperLib.ProbabilityTheory.directionalKDENormInv_pos`,
   `PaperLib.ProbabilityTheory.directionalKDENormInv_bounds`,
   `PaperLib.ProbabilityTheory.directionalKDENormInv_isBigO`,
   `PaperLib.ProbabilityTheory.norm_gradient_directionalKDE_exp_tendsto_atTop`)**: sharp `Θ(h^q)`
   bounds on the inverse normalizing constant as `h → 0⁺` for nonincreasing integrable kernels,
   and blow-up of the ambient gradient norm at sample directions under the von Mises kernel.

## Main declarations

- `PaperLib.ProbabilityTheory.directionalKDENormInv`,
  `PaperLib.ProbabilityTheory.directionalKDENormInv_def`,
  `PaperLib.ProbabilityTheory.directionalKDENormInv_apply`,
  `PaperLib.ProbabilityTheory.directionalKDENormInv_eq_of_unit`,
  `PaperLib.ProbabilityTheory.directionalKDENormInv_eq_slice`
- `PaperLib.ProbabilityTheory.directionalKDENorm`,
  `PaperLib.ProbabilityTheory.directionalKDENorm_def`,
  `PaperLib.ProbabilityTheory.directionalKDENorm_apply`,
  `PaperLib.ProbabilityTheory.directionalKDENorm_eq_of_unit`
- `PaperLib.ProbabilityTheory.directionalKDE`, `PaperLib.ProbabilityTheory.directionalKDE_def`,
  `PaperLib.ProbabilityTheory.directionalKDE_apply`,
  `PaperLib.ProbabilityTheory.directionalKDE_eq_chord`
- `PaperLib.ProbabilityTheory.directionalKDENorm_exp_eq_vmfNormalizer`,
  `PaperLib.ProbabilityTheory.directionalKDE_exp_eq_vmf_avg`
- `PaperLib.ProbabilityTheory.directionalKDEGrad`,
  `PaperLib.ProbabilityTheory.directionalKDEGrad_def`,
  `PaperLib.ProbabilityTheory.directionalKDEGrad_apply`,
  `PaperLib.ProbabilityTheory.hasGradientAt_directionalKDE`,
  `PaperLib.ProbabilityTheory.gradient_directionalKDE`
- `PaperLib.ProbabilityTheory.directionalKDEHessian`,
  `PaperLib.ProbabilityTheory.directionalKDEHessian_def`,
  `PaperLib.ProbabilityTheory.directionalKDEHessian_apply`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_directionalKDEGrad`,
  `PaperLib.ProbabilityTheory.hessianOperator_directionalKDE`
- `PaperLib.ProbabilityTheory.sphereTanProj`, `PaperLib.ProbabilityTheory.sphereTanProj_def`,
  `PaperLib.ProbabilityTheory.sphereTanProj_apply`,
  `PaperLib.ProbabilityTheory.inner_sphereTanProj_self`,
  `PaperLib.ProbabilityTheory.inner_self_sphereTanProj`,
  `PaperLib.ProbabilityTheory.inner_sphereTanProj_comm`
- `PaperLib.ProbabilityTheory.IsSphereStationaryPoint`,
  `PaperLib.ProbabilityTheory.isSphereStationaryPoint_def`,
  `PaperLib.ProbabilityTheory.isSphereStationaryPoint_iff_gradient_eq_smul`,
  `PaperLib.ProbabilityTheory.isClosed_setOf_isSphereStationaryPoint`
- `PaperLib.ProbabilityTheory.IsSphereLocalMode`,
  `PaperLib.ProbabilityTheory.isSphereLocalMode_def`,
  `PaperLib.ProbabilityTheory.IsStrictSphereLocalMode`,
  `PaperLib.ProbabilityTheory.isStrictSphereLocalMode_def`,
  `PaperLib.ProbabilityTheory.IsStrictSphereLocalMode.isSphereLocalMode`,
  `PaperLib.ProbabilityTheory.IsSphereLocalMode.isSphereStationaryPoint`
- `PaperLib.ProbabilityTheory.directionalKDENormInv_pos`,
  `PaperLib.ProbabilityTheory.directionalKDENormInv_bounds`,
  `PaperLib.ProbabilityTheory.directionalKDENormInv_isBigO`,
  `PaperLib.ProbabilityTheory.norm_gradient_directionalKDE_exp_tendsto_atTop`

## References

- Kanti V. Mardia and Peter E. Jupp, *Directional Statistics*, Wiley, 1999,
  DOI `10.1002/9780470316979`.
- Peter Hall, G. S. Watson, and Javier Cabrera, *Kernel Density Estimation with Spherical Data*,
  Biometrika, 1987, DOI `10.1093/biomet/74.4.751`.
- Yikun Zhang and Yen-Chi Chen, *Kernel Smoothing, Mean Shift, and Their Learning Theory with
  Directional Data*, 2020, DOI `10.48550/arxiv.2010.13523`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Normalizing constant, directional KDE, and von Mises specialization -/

/-- Reciprocal normalizing constant `I_{h,q,L}` of a directional kernel density estimator with
kernel `L` and bandwidth `h`, given by integrating `y ↦ L ((1 - ⟪x, y⟫) / h ^ 2)` over
`(volume : Measure E).toSphere`. -/
@[expose]
def directionalKDENormInv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ → ℝ) (h : ℝ) (x : Metric.sphere (0 : E) 1) : ℝ :=
  ∫ y : Metric.sphere (0 : E) 1, L ((1 - ⟪(x : E), (y : E)⟫) / h ^ 2)
    ∂(volume : Measure E).toSphere

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.directionalKDENormInv`. -/
theorem directionalKDENormInv_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ → ℝ) (h : ℝ) (x : Metric.sphere (0 : E) 1) :
    directionalKDENormInv E L h x =
      ∫ y : Metric.sphere (0 : E) 1, L ((1 - ⟪(x : E), (y : E)⟫) / h ^ 2)
        ∂(volume : Measure E).toSphere :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.directionalKDENormInv`. -/
@[grind =]
theorem directionalKDENormInv_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ → ℝ) (h : ℝ) (x : Metric.sphere (0 : E) 1) :
    directionalKDENormInv E L h x =
      ∫ y : Metric.sphere (0 : E) 1, L ((1 - ⟪(x : E), (y : E)⟫) / h ^ 2)
        ∂(volume : Measure E).toSphere :=
  rfl

/-- Rotational invariance of `PaperLib.ProbabilityTheory.directionalKDENormInv`: the spherical
integral is independent of the center `x ∈ Metric.sphere (0 : E) 1`. -/
theorem directionalKDENormInv_eq_of_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : ℝ → ℝ) (h : ℝ) (x₁ x₂ : Metric.sphere (0 : E) 1) :
    directionalKDENormInv E L h x₁ = directionalKDENormInv E L h x₂ := by
  simp only [directionalKDENormInv_apply]
  exact integral_comp_inner_toSphere_volume_eq_of_unit x₁ x₂
    (fun t : ℝ ↦ L ((1 - t) / h ^ 2))

/-- Spherical slice representation of `PaperLib.ProbabilityTheory.directionalKDENormInv` in
dimension `q + 1` (`1 ≤ q`) for nonzero bandwidth `h`. -/
theorem directionalKDENormInv_eq_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    {L : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (hL : ContinuousOn L (Set.Icc 0 (2 / h ^ 2)))
    (x : Metric.sphere (0 : E) 1) :
    directionalKDENormInv E L h x =
      TauCeti.roundSphereVolume (q - 1) *
        ∫ t in (-1 : ℝ)..1, L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) := by
  rw [directionalKDENormInv_apply]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hg : ContinuousOn (fun t : ℝ ↦ L ((1 - t) / h ^ 2)) (Set.Icc (-1) 1) := by
    refine hL.comp (by fun_prop) fun t ht ↦ ⟨?_, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr ht.2) hh2.le
    · exact div_le_div_of_nonneg_right (by linarith [ht.1]) hh2.le
  exact integral_comp_inner_toSphere_volume_of_dim hq hdim x hg

/-- Normalizing constant `c_{h,q,L} = I_{h,q,L}⁻¹` of a directional kernel density estimator. -/
@[expose]
def directionalKDENorm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ → ℝ) (h : ℝ) (x : Metric.sphere (0 : E) 1) : ℝ :=
  (directionalKDENormInv E L h x)⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.directionalKDENorm`. -/
theorem directionalKDENorm_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ → ℝ) (h : ℝ) (x : Metric.sphere (0 : E) 1) :
    directionalKDENorm E L h x = (directionalKDENormInv E L h x)⁻¹ :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.directionalKDENorm`. -/
@[grind =]
theorem directionalKDENorm_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ → ℝ) (h : ℝ) (x : Metric.sphere (0 : E) 1) :
    directionalKDENorm E L h x = (directionalKDENormInv E L h x)⁻¹ :=
  rfl

/-- Rotational invariance of `PaperLib.ProbabilityTheory.directionalKDENorm` on
`Metric.sphere (0 : E) 1`. -/
theorem directionalKDENorm_eq_of_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : ℝ → ℝ) (h : ℝ) (x₁ x₂ : Metric.sphere (0 : E) 1) :
    directionalKDENorm E L h x₁ = directionalKDENorm E L h x₂ := by
  simp only [directionalKDENorm_apply, directionalKDENormInv_eq_of_unit L h x₁ x₂]

/-- Directional kernel density estimator `(c / n) * ∑ i, L ((1 - ⟪x, X i⟫) / h ^ 2)` on `E`
built from unit sample directions `X : Fin n → Metric.sphere (0 : E) 1`, kernel `L`, bandwidth
`h`, and normalizing factor `c`. -/
@[expose]
def directionalKDE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) : ℝ :=
  (c / n) * ∑ i : Fin n, L ((1 - ⟪x, (X i : E)⟫) / h ^ 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.directionalKDE`. -/
theorem directionalKDE_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) :
    directionalKDE L h X c x = (c / n) * ∑ i : Fin n, L ((1 - ⟪x, (X i : E)⟫) / h ^ 2) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.directionalKDE`. -/
@[grind =]
theorem directionalKDE_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) :
    directionalKDE L h X c x = (c / n) * ∑ i : Fin n, L ((1 - ⟪x, (X i : E)⟫) / h ^ 2) :=
  rfl

/-- Chordal distance identity on `Metric.sphere (0 : E) 1`: for unit `x` and `X i` and nonzero
bandwidth `h`, `(1 - ⟪x, X i⟫) / h ^ 2 = ‖x - X i‖ ^ 2 / (2 * h ^ 2)`. -/
theorem directionalKDE_eq_chord
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) (X : Fin n → Metric.sphere (0 : E) 1)
    (c : ℝ) (x : Metric.sphere (0 : E) 1) :
    directionalKDE L h X c (x : E) =
      (c / n) * ∑ i : Fin n, L (‖(x : E) - (X i : E)‖ ^ 2 / (2 * h ^ 2)) := by
  simp only [directionalKDE_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hchord : ‖(x : E) - (X i : E)‖ ^ 2 = 2 * (1 - ⟪(x : E), (X i : E)⟫) := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (X i)]
    ring
  rw [hchord]
  congr 1
  field_simp [hh]

/-- Exact normalizing constant for the von Mises kernel `L(r) = Real.exp (-r)` in dimension
`q + 1` (`1 ≤ q`): `directionalKDENorm E (fun r ↦ Real.exp (-r)) h x` equals
`Real.exp (1 / h ^ 2) * vmfNormalizer q (1 / h ^ 2)`. -/
theorem directionalKDENorm_exp_eq_vmfNormalizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    {h : ℝ} (hh : h ≠ 0) (x : Metric.sphere (0 : E) 1) :
    directionalKDENorm E (fun r ↦ Real.exp (-r)) h x =
      Real.exp (1 / h ^ 2) * vmfNormalizer q (1 / h ^ 2) := by
  have hκ : 0 < 1 / h ^ 2 := by positivity
  have hint :
      directionalKDENormInv E (fun r ↦ Real.exp (-r)) h x =
        Real.exp (-(1 / h ^ 2)) * (vmfNormalizer q (1 / h ^ 2))⁻¹ := by
    rw [directionalKDENormInv_apply,
      ← integral_exp_inner_toSphere_volume_eq_inv_vmfNormalizer hq hdim x hκ,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [directionalKDENorm_apply, hint, mul_inv, inv_inv, ← Real.exp_neg, neg_neg]

/-- Equivalence between the normalized directional KDE with von Mises kernel `L(r) = Real.exp (-r)`
and the empirical average of von Mises–Fisher densities `vmfDensity E (X i) x (1 / h ^ 2)` on
`Metric.sphere (0 : E) 1`. -/
theorem directionalKDE_exp_eq_vmf_avg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    {n : ℕ} (X : Fin n → Metric.sphere (0 : E) 1)
    {h : ℝ} (hh : h ≠ 0) (x₀ x : Metric.sphere (0 : E) 1) :
    directionalKDE (fun r ↦ Real.exp (-r)) h X
        (directionalKDENorm E (fun r ↦ Real.exp (-r)) h x₀) (x : E) =
      (1 / (n : ℝ)) * ∑ i : Fin n, vmfDensity E (X i) x (1 / h ^ 2) := by
  have hsub : Module.finrank ℝ E - 1 = q := by omega
  rw [directionalKDE_apply, directionalKDENorm_exp_eq_vmfNormalizer hq hdim hh x₀, Finset.mul_sum]
  simp_rw [vmfDensity_apply, hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp :
      Real.exp (1 / h ^ 2) * Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) =
        Real.exp ((1 / h ^ 2) * ⟪(X i : E), (x : E)⟫) := by
    rw [← Real.exp_add, real_inner_comm (x : E) (X i : E)]
    congr 1
    ring
  calc
    Real.exp (1 / h ^ 2) * vmfNormalizer q (1 / h ^ 2) / (n : ℝ) *
        Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2))
      = (1 / (n : ℝ)) * (vmfNormalizer q (1 / h ^ 2) *
          (Real.exp (1 / h ^ 2) * Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)))) := by ring
    _ = (1 / (n : ℝ)) *
          (vmfNormalizer q (1 / h ^ 2) * Real.exp ((1 / h ^ 2) * ⟪(X i : E), (x : E)⟫)) := by
        rw [hexp]

/-! ### Section 2: Ambient gradient, Hessian, tangential projection, and sphere extrema -/

/-- Ambient gradient field candidate of `directionalKDE L h X c` at `x : E`, given by
`-(c / (n * h ^ 2)) • ∑ i, L' ((1 - ⟪x, X i⟫) / h ^ 2) • X i`. -/
@[expose]
def directionalKDEGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) : E :=
  (-(c / (n * h ^ 2))) • ∑ i : Fin n, L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) • (X i : E)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.directionalKDEGrad`. -/
theorem directionalKDEGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) :
    directionalKDEGrad L' h X c x =
      (-(c / (n * h ^ 2))) • ∑ i : Fin n, L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) • (X i : E) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.directionalKDEGrad`. -/
@[grind =]
theorem directionalKDEGrad_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) :
    directionalKDEGrad L' h X c x =
      (-(c / (n * h ^ 2))) • ∑ i : Fin n, L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) • (X i : E) :=
  rfl

/-- Fréchet derivative of the normalized inner-product argument `y ↦ (1 - ⟪y, u⟫) / h ^ 2`. -/
private lemma hasFDerivAt_one_sub_inner_div_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u x : E) (h : ℝ) :
    HasFDerivAt (fun y : E ↦ (1 - ⟪y, u⟫) / h ^ 2)
      ((-(h ^ 2)⁻¹) • innerSL ℝ u) x := by
  have hinner : HasFDerivAt (fun y : E ↦ ⟪y, u⟫) (innerSL ℝ u) x := by
    convert (innerSL ℝ u).hasFDerivAt using 1
    ext y
    exact real_inner_comm u y
  refine (((hasFDerivAt_const 1 x).sub hinner).mul_const (h ^ 2)⁻¹).congr_fderiv ?_
  ext v
  simp

/-- Ambient gradient relation `HasGradientAt` for `PaperLib.ProbabilityTheory.directionalKDE` at
`x : E` when `h ≠ 0` and `L` has derivative `L'` at each evaluation point
`(1 - ⟪x, X i⟫) / h ^ 2`. -/
theorem hasGradientAt_directionalKDE
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {L L' : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (X : Fin n → Metric.sphere (0 : E) 1)
    (c : ℝ) {x : E}
    (hL : ∀ i : Fin n,
      HasDerivAt L (L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) :
    HasGradientAt (directionalKDE L h X c) (directionalKDEGrad L' h X c x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y : E ↦ L ((1 - ⟪y, (X i : E)⟫) / h ^ 2))
        (L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) •
          ((-(h ^ 2)⁻¹) • innerSL ℝ (X i : E))) x :=
    fun i ↦ (hL i).comp_hasFDerivAt x (hasFDerivAt_one_sub_inner_div_sq (X i : E) x h)
  have hsum :
      HasFDerivAt (fun y : E ↦ ∑ i : Fin n, L ((1 - ⟪y, (X i : E)⟫) / h ^ 2))
        (∑ i : Fin n, L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) •
          ((-(h ^ 2)⁻¹) • innerSL ℝ (X i : E))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  refine (hsum.const_mul (c / n)).congr_fderiv ?_
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, coe_innerSL_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, directionalKDEGrad_apply, inner_smul_left, sum_inner,
    RCLike.conj_to_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hh]

/-- Exact formula for `gradient (directionalKDE L h X c) x` when `h ≠ 0` and `L` has derivative
`L'` at each kernel evaluation point `(1 - ⟪x, X i⟫) / h ^ 2`. -/
theorem gradient_directionalKDE
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {L L' : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (X : Fin n → Metric.sphere (0 : E) 1)
    (c : ℝ) {x : E}
    (hL : ∀ i : Fin n,
      HasDerivAt L (L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) :
    gradient (directionalKDE L h X c) x = directionalKDEGrad L' h X c x :=
  (hasGradientAt_directionalKDE hh X c hL).gradient

/-- Ambient Hessian continuous linear operator of `directionalKDE L h X c` at `x : E`, sending `v`
to `(c / (n * h ^ 4)) • ∑ i, (L'' ((1 - ⟪x, X i⟫) / h ^ 2) * ⟪X i, v⟫) • X i`. -/
@[expose]
def directionalKDEHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L'' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) : E →L[ℝ] E :=
  (c / (n * h ^ 4)) • ∑ i : Fin n,
    L'' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) • ((innerSL ℝ (X i : E)).smulRight (X i : E))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.directionalKDEHessian`. -/
theorem directionalKDEHessian_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (L'' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) :
    directionalKDEHessian L'' h X c x =
      (c / (n * h ^ 4)) • ∑ i : Fin n,
        L'' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) • ((innerSL ℝ (X i : E)).smulRight (X i : E)) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.directionalKDEHessian` on a tangent vector `v : E`. -/
@[simp, grind =]
theorem directionalKDEHessian_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (L'' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x v : E) :
    directionalKDEHessian L'' h X c x v =
      (c / (n * h ^ 4)) • ∑ i : Fin n,
        (L'' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) * ⟪(X i : E), v⟫) • (X i : E) := by
  simp [directionalKDEHessian, smul_smul]

/-- Fréchet derivative of `PaperLib.ProbabilityTheory.directionalKDEGrad` at `x : E` when `h ≠ 0`
and `L'` has derivative `L''` at each kernel evaluation point `(1 - ⟪x, X i⟫) / h ^ 2`. -/
theorem hasFDerivAt_directionalKDEGrad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L' L'' : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (X : Fin n → Metric.sphere (0 : E) 1)
    (c : ℝ) {x : E}
    (hL'' : ∀ i : Fin n,
      HasDerivAt L' (L'' ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) :
    HasFDerivAt (directionalKDEGrad L' h X c) (directionalKDEHessian L'' h X c x) x := by
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y : E ↦ L' ((1 - ⟪y, (X i : E)⟫) / h ^ 2) • (X i : E))
        ((L'' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) •
          ((-(h ^ 2)⁻¹) • innerSL ℝ (X i : E))).smulRight (X i : E)) x :=
    fun i ↦ ((hL'' i).comp_hasFDerivAt x
      (hasFDerivAt_one_sub_inner_div_sq (X i : E) x h)).smul_const (X i : E)
  have hsum :
      HasFDerivAt (fun y : E ↦ ∑ i : Fin n, L' ((1 - ⟪y, (X i : E)⟫) / h ^ 2) • (X i : E))
        (∑ i : Fin n, (L'' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) •
          ((-(h ^ 2)⁻¹) • innerSL ℝ (X i : E))).smulRight (X i : E)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  refine (hsum.const_smul (-(c / (n * h ^ 2)))).congr_fderiv ?_
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul,
    directionalKDEHessian_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  field_simp [hh]

/-- Exact formula for `TauCeti.hessianOperator (directionalKDE L h X c) x` when `h ≠ 0`, `L` has
derivative `L'` everywhere on `ℝ`, and `L'` has derivative `L''` at each evaluation point. -/
theorem hessianOperator_directionalKDE
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {L L' L'' : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (X : Fin n → Metric.sphere (0 : E) 1)
    (c : ℝ) {x : E}
    (hL' : ∀ r : ℝ, HasDerivAt L (L' r) r)
    (hL'' : ∀ i : Fin n,
      HasDerivAt L' (L'' ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) :
    TauCeti.hessianOperator (directionalKDE L h X c) x = directionalKDEHessian L'' h X c x := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad : gradient (directionalKDE L h X c) = directionalKDEGrad L' h X c := by
    ext y
    exact gradient_directionalKDE hh X c fun i ↦ hL' _
  rw [hgrad]
  exact (hasFDerivAt_directionalKDEGrad hh X c hL'').fderiv

/-- Orthogonal projection `v - ⟪v, x⟫ • x` onto the tangent hyperplane orthogonal to a unit
vector `x`. -/
@[expose]
def sphereTanProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x v : E) : E :=
  v - ⟪v, x⟫ • x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereTanProj`. -/
theorem sphereTanProj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x v : E) :
    sphereTanProj x v = v - ⟪v, x⟫ • x :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.sphereTanProj`. -/
@[grind =]
theorem sphereTanProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x v : E) :
    sphereTanProj x v = v - ⟪v, x⟫ • x :=
  rfl

/-- For a unit vector `x ∈ Metric.sphere (0 : E) 1`, `sphereTanProj x v` is orthogonal to `x` on
the right. -/
theorem inner_sphereTanProj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Metric.sphere (0 : E) 1) (v : E) :
    ⟪sphereTanProj (x : E) v, (x : E)⟫ = 0 := by
  simp [sphereTanProj_apply, inner_sub_left, inner_smul_left, norm_eq_of_mem_sphere x]

/-- For a unit vector `x ∈ Metric.sphere (0 : E) 1`, `sphereTanProj x v` is orthogonal to `x` on
the left. -/
theorem inner_self_sphereTanProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Metric.sphere (0 : E) 1) (v : E) :
    ⟪(x : E), sphereTanProj (x : E) v⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_sphereTanProj_self x v

/-- Symmetry of the tangential projection operator `sphereTanProj x` with respect to the inner
product. -/
theorem inner_sphereTanProj_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u v : E) :
    ⟪sphereTanProj x u, v⟫ = ⟪u, sphereTanProj x v⟫ := by
  simp only [sphereTanProj_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, real_inner_comm, starRingEnd_apply, star_trivial]
  ring

/-- A point `x ∈ Metric.sphere (0 : E) 1` is a sphere stationary point of `f : E → ℝ` if `f` is
differentiable at `x` and the tangential projection of `gradient f x` vanishes. -/
@[expose]
def IsSphereStationaryPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : Metric.sphere (0 : E) 1) : Prop :=
  DifferentiableAt ℝ f (x : E) ∧ sphereTanProj (x : E) (gradient f (x : E)) = 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsSphereStationaryPoint`. -/
theorem isSphereStationaryPoint_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : Metric.sphere (0 : E) 1) :
    IsSphereStationaryPoint f x ↔
      DifferentiableAt ℝ f (x : E) ∧ sphereTanProj (x : E) (gradient f (x : E)) = 0 :=
  Iff.rfl

/-- Characterization of sphere stationarity by collinearity of the ambient gradient with `x`. -/
theorem isSphereStationaryPoint_iff_gradient_eq_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : Metric.sphere (0 : E) 1) :
    IsSphereStationaryPoint f x ↔
      DifferentiableAt ℝ f (x : E) ∧ ∃ c : ℝ, gradient f (x : E) = c • (x : E) := by
  rw [isSphereStationaryPoint_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    refine ⟨⟪gradient f (x : E), (x : E)⟫, ?_⟩
    rw [sphereTanProj_apply, sub_eq_zero] at h
    exact h
  · rintro ⟨c, hc⟩
    rw [sphereTanProj_apply, hc, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x, one_pow, mul_one, sub_self]

/-- For a `C¹` function `f : E → ℝ`, the set of sphere stationary points on
`Metric.sphere (0 : E) 1` is closed. -/
theorem isClosed_setOf_isSphereStationaryPoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    IsClosed {x : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint f x} := by
  have hdiff : ∀ x : Metric.sphere (0 : E) 1, DifferentiableAt ℝ f (x : E) :=
    fun x ↦ hf.differentiable (by simp) (x : E)
  have hset :
      {x : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint f x} =
        {x : Metric.sphere (0 : E) 1 | sphereTanProj (x : E) (gradient f (x : E)) = 0} := by
    ext x
    simp [isSphereStationaryPoint_def, hdiff x]
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have hproj_cont :
      Continuous fun x : Metric.sphere (0 : E) 1 ↦ sphereTanProj (x : E) (gradient f (x : E)) := by
    simp only [sphereTanProj_apply]
    exact (hgrad_cont.comp continuous_subtype_val).sub
      (((hgrad_cont.comp continuous_subtype_val).inner continuous_subtype_val).smul
        continuous_subtype_val)
  rw [hset]
  exact isClosed_singleton.preimage hproj_cont

/-- A point `x ∈ Metric.sphere (0 : E) 1` is a sphere local mode of `f : E → ℝ` if `f (y : E) ≤ f x`
on a neighborhood of `x` in `Metric.sphere (0 : E) 1`. -/
@[expose]
def IsSphereLocalMode {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (x : Metric.sphere (0 : E) 1) : Prop :=
  ∃ U ∈ nhds x, ∀ y ∈ U, f (y : E) ≤ f (x : E)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsSphereLocalMode`. -/
theorem isSphereLocalMode_def {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (x : Metric.sphere (0 : E) 1) :
    IsSphereLocalMode f x ↔ ∃ U ∈ nhds x, ∀ y ∈ U, f (y : E) ≤ f (x : E) :=
  Iff.rfl

/-- A point `x ∈ Metric.sphere (0 : E) 1` is a strict sphere local mode of `f : E → ℝ` if
`f (y : E) < f x` for all `y ≠ x` in a neighborhood of `x` in `Metric.sphere (0 : E) 1`. -/
@[expose]
def IsStrictSphereLocalMode {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (x : Metric.sphere (0 : E) 1) : Prop :=
  ∃ U ∈ nhds x, ∀ y ∈ U, y ≠ x → f (y : E) < f (x : E)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsStrictSphereLocalMode`. -/
theorem isStrictSphereLocalMode_def {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (x : Metric.sphere (0 : E) 1) :
    IsStrictSphereLocalMode f x ↔ ∃ U ∈ nhds x, ∀ y ∈ U, y ≠ x → f (y : E) < f (x : E) :=
  Iff.rfl

/-- Every strict sphere local mode is a sphere local mode. -/
theorem IsStrictSphereLocalMode.isSphereLocalMode
    {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {x : Metric.sphere (0 : E) 1}
    (h : IsStrictSphereLocalMode f x) :
    IsSphereLocalMode f x := by
  obtain ⟨U, hU, hlt⟩ := h
  refine ⟨U, hU, fun y hy ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · exact le_rfl
  · exact (hlt y hy hyx).le

/-- First-order necessary condition on spheres: every sphere local mode at which `f` is
differentiable is a sphere stationary point. -/
theorem IsSphereLocalMode.isSphereStationaryPoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : Metric.sphere (0 : E) 1}
    (hm : IsSphereLocalMode f x) (hf : DifferentiableAt ℝ f (x : E)) :
    IsSphereStationaryPoint f x := by
  refine ⟨hf, ?_⟩
  set v : E := sphereTanProj (x : E) (gradient f (x : E))
  by_contra hv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hxu : ⟪(x : E), u⟫ = 0 := by
    rw [real_inner_smul_right, inner_self_sphereTanProj, mul_zero]
  let γ : ℝ → Metric.sphere (0 : E) 1 := fun t ↦
    ⟨Real.cos t • (x : E) + Real.sin t • u, by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real,
        norm_smul, norm_smul, norm_eq_of_mem_sphere x, hu_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hxu]
      simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero, one_pow]
      exact Real.cos_sq_add_sin_sq t⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk
      ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const))
      _
  have hγ0 : γ 0 = x := by
    ext
    simp [γ]
  obtain ⟨U, hU, hmax⟩ := hm
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U := by
    rw [← hγ0] at hU
    exact hγ_cont.continuousAt.tendsto hU
  have hlocal : IsLocalMax (fun t : ℝ ↦ f (γ t : E)) 0 :=
    hmem.mono fun t ht ↦ by simpa only [hγ0] using hmax (γ t) ht
  have hγ_deriv : HasDerivAt (fun t : ℝ ↦ (γ t : E)) u 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t • (x : E)) ((-Real.sin 0) • (x : E)) 0 :=
      (Real.hasDerivAt_cos 0).smul_const (x : E)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t • u) (Real.cos 0 • u) 0 :=
      (Real.hasDerivAt_sin 0).smul_const u
    simpa [γ] using h1.fun_add h2
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ f (γ t : E))
      (InnerProductSpace.toDual ℝ E (gradient f (x : E)) u) 0 :=
    hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp [γ])
  have hinner_grad_u : ⟪gradient f (x : E), u⟫ = 0 := by
    simpa only [InnerProductSpace.toDual_apply_apply] using hlocal.hasDerivAt_eq_zero hf_deriv
  have hinner_grad_v : ⟪gradient f (x : E), v⟫ = ‖v‖ ^ 2 := by
    have hdecomp : gradient f (x : E) = v + ⟪gradient f (x : E), (x : E)⟫ • (x : E) :=
      (sub_add_cancel (gradient f (x : E)) (⟪gradient f (x : E), (x : E)⟫ • (x : E))).symm
    rw [hdecomp, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      inner_self_sphereTanProj, mul_zero, add_zero]
  have hnorm_zero : ‖v‖ = 0 := by
    have h1 : ⟪gradient f (x : E), u⟫ = ‖v‖⁻¹ * ⟪gradient f (x : E), v⟫ :=
      real_inner_smul_right _ _ _
    rw [hinner_grad_u, hinner_grad_v, sq, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul] at h1
    exact h1.symm
  exact hv_pos.ne' hnorm_zero

/-! ### Section 3: Small-bandwidth normalizer scaling and gradient divergence -/

/-- Positivity of `PaperLib.ProbabilityTheory.directionalKDENormInv` in dimension `q + 1`
(`1 ≤ q`) for positive bandwidth `h` and nonnegative kernel `L` continuous on `[0, 2 / h ^ 2]`
with `0 < L 0`. -/
theorem directionalKDENormInv_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    {L : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hL_cont : ContinuousOn L (Set.Icc 0 (2 / h ^ 2)))
    (hL_nonneg : ∀ r ≥ 0, 0 ≤ L r) (hL0 : 0 < L 0)
    (x : Metric.sphere (0 : E) 1) :
    0 < directionalKDENormInv E L h x := by
  rw [directionalKDENormInv_apply]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ L ((1 - ⟪(x : E), (y : E)⟫) / h ^ 2)
  have hmem : ∀ y : Metric.sphere (0 : E) 1,
      (1 - ⟪(x : E), (y : E)⟫) / h ^ 2 ∈ Set.Icc 0 (2 / h ^ 2) := fun y ↦ by
    have h1 : ⟪(x : E), (y : E)⟫ ≤ 1 :=
      real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)
    have h2 : -1 ≤ ⟪(x : E), (y : E)⟫ :=
      neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)
    exact ⟨div_nonneg (sub_nonneg.mpr h1) hh2.le,
      div_le_div_of_nonneg_right (by linarith) hh2.le⟩
  have hφ_cont : Continuous φ :=
    hL_cont.comp_continuous (by fun_prop) hmem
  have hφ_int : Integrable φ (volume : Measure E).toSphere :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ_nonneg : 0 ≤ φ := fun y ↦ hL_nonneg _ (hmem y).1
  have hφ_x : φ x ≠ 0 := by
    dsimp [φ]
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, sub_self, zero_div]
    exact hL0.ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hφ_cont hφ_int hφ_nonneg hφ_x

/-- Interval integrability of the spherical slice weight `(1 - t ^ 2) ^ (q / 2 - 1)` on `[-1, 1]`
for `1 ≤ q`. -/
private lemma rpow_half_sub_one_intervalIntegrable {q : ℕ} (hq : 1 ≤ q) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)) volume (-1) 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
    (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hq_pos)

/-- Pointwise tail estimate `L r * K_q * r ^ (q / 2) ≤ ∫ s in Ioi 0, L s * s ^ (q / 2 - 1)` for
`r > 0` when `L` is nonnegative and antitone on `[0, ∞)`. -/
private lemma antitoneOn_mul_rpow_le_integral
    {L : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q) (hL_anti : AntitoneOn L (Set.Ici 0))
    (hL_nonneg : ∀ r ≥ 0, 0 ≤ L r)
    (hL_int : IntegrableOn (fun r : ℝ ↦ L r * r ^ ((q : ℝ) / 2 - 1)) (Set.Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    L r * ((2 / (q : ℝ)) * (1 - (2 : ℝ) ^ (-((q : ℝ) / 2))) * r ^ ((q : ℝ) / 2)) ≤
      ∫ s in Set.Ioi (0 : ℝ), L s * s ^ ((q : ℝ) / 2 - 1) := by
  have hr2 : r / 2 ≤ r := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  have hexp_gt : (-1 : ℝ) < (q : ℝ) / 2 - 1 := by linarith
  have hint_pow :
      (∫ s in (r / 2)..r, s ^ ((q : ℝ) / 2 - 1)) =
        (2 / (q : ℝ)) * (1 - (2 : ℝ) ^ (-((q : ℝ) / 2))) * r ^ ((q : ℝ) / 2) := by
    rw [integral_rpow (Or.inl hexp_gt), sub_add_cancel]
    have hdiv : (r / 2) ^ ((q : ℝ) / 2) = r ^ ((q : ℝ) / 2) * (2 : ℝ) ^ (-((q : ℝ) / 2)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), Real.inv_rpow two_pos.le,
        ← Real.rpow_neg two_pos.le]
    rw [hdiv]
    ring
  have hmono :
      (∫ s in (r / 2)..r, L r * s ^ ((q : ℝ) / 2 - 1)) ≤
        ∫ s in (r / 2)..r, L s * s ^ ((q : ℝ) / 2 - 1) := by
    refine intervalIntegral.integral_mono_on hr2
      ((intervalIntegral.intervalIntegrable_rpow' hexp_gt).const_mul (L r))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr2).2
        (hL_int.mono_set fun s hs ↦ lt_trans (by positivity) hs.1))
      fun s hs ↦ ?_
    have hs0 : (0 : ℝ) ≤ s := by linarith [hs.1]
    exact mul_le_mul_of_nonneg_right (hL_anti hs0 hr.le hs.2) (Real.rpow_nonneg hs0 _)
  have hset :
      (∫ s in (r / 2)..r, L s * s ^ ((q : ℝ) / 2 - 1)) ≤
        ∫ s in Set.Ioi (0 : ℝ), L s * s ^ ((q : ℝ) / 2 - 1) := by
    rw [intervalIntegral.integral_of_le hr2]
    refine setIntegral_mono_set hL_int ?_
      (Filter.Eventually.of_forall fun s hs ↦ lt_trans (by positivity) hs.1)
    exact ae_restrict_of_forall_mem measurableSet_Ioi
      fun s hs ↦ mul_nonneg (hL_nonneg s hs.le) (Real.rpow_nonneg hs.le _)
  calc
    L r * ((2 / (q : ℝ)) * (1 - (2 : ℝ) ^ (-((q : ℝ) / 2))) * r ^ ((q : ℝ) / 2))
      = L r * ∫ s in (r / 2)..r, s ^ ((q : ℝ) / 2 - 1) := by rw [hint_pow]
    _ = ∫ s in (r / 2)..r, L r * s ^ ((q : ℝ) / 2 - 1) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ s in (r / 2)..r, L s * s ^ ((q : ℝ) / 2 - 1) := hmono
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), L s * s ^ ((q : ℝ) / 2 - 1) := hset

/-- Upper bound for `(1 + t) ^ (q / 2 - 1)` on `[0, 1]`, valid for both `q = 1` (negative
exponent `-1 / 2`) and `q ≥ 2` (nonnegative exponent). -/
private lemma one_add_rpow_le (q : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ ((q : ℝ) / 2 - 1) ≤ max 1 ((2 : ℝ) ^ ((q : ℝ) / 2 - 1)) := by
  rcases le_or_gt ((q : ℝ) / 2 - 1) 0 with hle | hlt
  · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) hle).trans (by simp)
  · exact (Real.rpow_le_rpow (by linarith) (by linarith) hlt.le).trans (le_max_right _ _)

/-- Lower bound for `(1 + t) ^ (q / 2 - 1)` on `[0, 1]`, valid for both `q = 1` and `q ≥ 2`. -/
private lemma min_le_one_add_rpow (q : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min 1 ((2 : ℝ) ^ ((q : ℝ) / 2 - 1)) ≤ (1 + t) ^ ((q : ℝ) / 2 - 1) := by
  rcases le_or_gt ((q : ℝ) / 2 - 1) 0 with hle | hlt
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hle)
  · exact (min_le_left _ _).trans
      (by simpa using Real.rpow_le_rpow zero_le_one (by linarith) hlt.le)

/-- Substitution identity on `[0, 1]` relating
`∫ t in 0..1, L ((1 - t) / h ^ 2) * (1 - t) ^ (q / 2 - 1)`
to `h ^ q * ∫ r in 0..(h ^ 2)⁻¹, L r * r ^ (q / 2 - 1)`. -/
private lemma integral_zero_one_kernel_mul_one_sub_rpow
    (L : ℝ → ℝ) (q : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ t in (0 : ℝ)..1, L ((1 - t) / h ^ 2) * (1 - t) ^ ((q : ℝ) / 2 - 1)) =
      h ^ q * ∫ r in (0 : ℝ)..(h ^ 2)⁻¹, L r * r ^ ((q : ℝ) / 2 - 1) := by
  let φ : ℝ → ℝ := fun r ↦ L r * r ^ ((q : ℝ) / 2 - 1)
  have hsub :
      (∫ t in (0 : ℝ)..1, φ (-(h ^ 2)⁻¹ * t + (h ^ 2)⁻¹)) =
        h ^ 2 * ∫ r in (0 : ℝ)..(h ^ 2)⁻¹, φ r := by
    have hc : -(h ^ 2)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (sq_pos_of_pos hh).ne')
    rw [intervalIntegral.integral_comp_mul_add φ hc (h ^ 2)⁻¹]
    simp only [mul_zero, zero_add, mul_one, neg_add_cancel, smul_eq_mul, inv_neg, inv_inv]
    rw [intervalIntegral.integral_symm (h ^ 2)⁻¹ 0]
    ring
  have hpow : (h ^ 2) ^ ((q : ℝ) / 2 - 1) * h ^ 2 = h ^ q := by
    calc
      (h ^ 2) ^ ((q : ℝ) / 2 - 1) * h ^ 2
        = (h ^ 2) ^ ((q : ℝ) / 2 - 1) * (h ^ 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (h ^ 2) ^ (((q : ℝ) / 2 - 1) + 1) := (Real.rpow_add (sq_pos_of_pos hh) _ _).symm
      _ = (h ^ (2 : ℝ)) ^ ((q : ℝ) / 2) := by
          rw [sub_add_cancel, Real.rpow_two]
      _ = h ^ ((2 : ℝ) * ((q : ℝ) / 2)) := (Real.rpow_mul hh.le _ _).symm
      _ = h ^ q := by
          rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  calc
    (∫ t in (0 : ℝ)..1, L ((1 - t) / h ^ 2) * (1 - t) ^ ((q : ℝ) / 2 - 1))
      = ∫ t in (0 : ℝ)..1,
          ((h ^ 2) ^ ((q : ℝ) / 2 - 1)) * φ (-(h ^ 2)⁻¹ * t + (h ^ 2)⁻¹) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        have h1t : (1 : ℝ) - t = h ^ 2 * ((1 - t) / h ^ 2) :=
          (mul_div_cancel₀ _ (sq_pos_of_pos hh).ne').symm
        have hr_eq : -(h ^ 2)⁻¹ * t + (h ^ 2)⁻¹ = (1 - t) / h ^ 2 := by ring
        dsimp [φ]
        rw [hr_eq]
        conv_lhs => arg 2; rw [h1t]
        rw [Real.mul_rpow (sq_nonneg h) (div_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg h))]
        ring
    _ = ((h ^ 2) ^ ((q : ℝ) / 2 - 1)) * ∫ t in (0 : ℝ)..1, φ (-(h ^ 2)⁻¹ * t + (h ^ 2)⁻¹) :=
        intervalIntegral.integral_const_mul _ _
    _ = h ^ q * ∫ r in (0 : ℝ)..(h ^ 2)⁻¹, φ r := by
        rw [hsub, ← mul_assoc, hpow]

/-- Lower bound on the spherical slice integral
`∫ t in (-1)..1, L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ (q / 2 - 1)` for `0 < h ≤ 1` when
`L ≥ c₀` on `[0, δ₀]`. -/
private lemma slice_integral_lower_bound
    {L : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q) {δ₀ c₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1)
    (hL_nonneg : ∀ r ≥ 0, 0 ≤ L r) (hL_near : ∀ r ∈ Set.Icc 0 δ₀, c₀ ≤ L r)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hF_int : IntervalIntegrable
      (fun t : ℝ ↦ L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)) volume (-1) 1) :
    (c₀ * min 1 ((2 : ℝ) ^ ((q : ℝ) / 2 - 1))) * (2 * δ₀ ^ ((q : ℝ) / 2) / q) * h ^ q ≤
      ∫ t in (-1 : ℝ)..1, L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) := by
  let F : ℝ → ℝ := fun t ↦ L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)
  let Bq : ℝ := min 1 ((2 : ℝ) ^ ((q : ℝ) / 2 - 1))
  have hBq_pos : 0 < Bq := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  have hq_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  have hexp_gt : (-1 : ℝ) < (q : ℝ) / 2 - 1 := by linarith
  let a : ℝ := 1 - δ₀ * h ^ 2
  have hδh : δ₀ * h ^ 2 ≤ 1 := by
    have hh2 : h ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [mul_pos hδ₀_pos (sq_pos_of_pos hh)]
  have hma : (-1 : ℝ) ≤ a := by linarith
  have hF_int1 : IntervalIntegrable F volume (-1) a :=
    hF_int.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le hma]
      exact Set.Icc_subset_Icc le_rfl ha1)
  have hF_int2 : IntervalIntegrable F volume a 1 :=
    hF_int.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le ha1]
      exact Set.Icc_subset_Icc hma le_rfl)
  have hleft_nonneg : 0 ≤ ∫ t in (-1 : ℝ)..a, F t := by
    refine intervalIntegral.integral_nonneg hma fun t ht ↦ ?_
    exact mul_nonneg (hL_nonneg _ (div_nonneg (by linarith [ht.2]) (sq_nonneg h)))
      (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
  have hsub_int : (∫ t in a..1, F t) ≤ ∫ t in (-1 : ℝ)..1, F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hF_int1 hF_int2]
    linarith
  have ha_sub : 1 - (δ₀ * h ^ 2) = a := rfl
  have hpow_int :
      IntervalIntegrable (fun t : ℝ ↦ (c₀ * Bq) * (1 - t) ^ ((q : ℝ) / 2 - 1)) volume a 1 := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := δ₀ * h ^ 2) hexp_gt).comp_sub_left 1
    rw [sub_zero, ha_sub] at h0
    exact h0.symm.const_mul (c₀ * Bq)
  have hlow_mono :
      (c₀ * Bq) * (∫ t in a..1, (1 - t) ^ ((q : ℝ) / 2 - 1)) ≤ ∫ t in a..1, F t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo ha1 hpow_int hF_int2 fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ha0.trans ht.1.le
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1pt_pos : 0 < 1 + t := by linarith
    have hr_mem : (1 - t) / h ^ 2 ∈ Set.Icc 0 δ₀ := by
      refine ⟨div_nonneg h1t_pos.le (sq_nonneg h), ?_⟩
      rw [div_le_iff₀ (sq_pos_of_pos hh)]
      dsimp [a] at ht
      linarith [ht.1]
    have hsplit : (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) =
        (1 - t) ^ ((q : ℝ) / 2 - 1) * (1 + t) ^ ((q : ℝ) / 2 - 1) := by
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1t_pos.le h1pt_pos.le]
    dsimp [F]
    rw [hsplit]
    have hprod : c₀ * Bq ≤ L ((1 - t) / h ^ 2) * (1 + t) ^ ((q : ℝ) / 2 - 1) :=
      mul_le_mul (hL_near _ hr_mem) (min_le_one_add_rpow q ht0 ht.2.le) hBq_pos.le
        (hL_nonneg _ hr_mem.1)
    calc
      (c₀ * Bq) * (1 - t) ^ ((q : ℝ) / 2 - 1)
        ≤ (L ((1 - t) / h ^ 2) * (1 + t) ^ ((q : ℝ) / 2 - 1)) * (1 - t) ^ ((q : ℝ) / 2 - 1) :=
          mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg h1t_pos.le _)
      _ = L ((1 - t) / h ^ 2) * ((1 - t) ^ ((q : ℝ) / 2 - 1) * (1 + t) ^ ((q : ℝ) / 2 - 1)) := by
          ring
  have hlow_val :
      (∫ t in a..1, (1 - t) ^ ((q : ℝ) / 2 - 1)) = (2 * δ₀ ^ ((q : ℝ) / 2) / q) * h ^ q := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ ((q : ℝ) / 2 - 1)) 1,
      sub_self, show 1 - a = δ₀ * h ^ 2 by dsimp [a]; ring,
      integral_rpow (Or.inl hexp_gt), sub_add_cancel, Real.zero_rpow hq_pos.ne', sub_zero,
      Real.mul_rpow hδ₀_pos.le (sq_nonneg h), ← Real.rpow_two h,
      ← Real.rpow_mul hh.le, show (2 : ℝ) * ((q : ℝ) / 2) = q by ring, Real.rpow_natCast]
    ring
  calc
    (c₀ * Bq) * (2 * δ₀ ^ ((q : ℝ) / 2) / q) * h ^ q
      = (c₀ * Bq) * ((2 * δ₀ ^ ((q : ℝ) / 2) / q) * h ^ q) := by ring
    _ = (c₀ * Bq) * ∫ t in a..1, (1 - t) ^ ((q : ℝ) / 2 - 1) := by rw [hlow_val]
    _ ≤ ∫ t in a..1, F t := hlow_mono
    _ ≤ ∫ t in (-1 : ℝ)..1, F t := hsub_int

/-- Upper bound on the spherical slice integral
`∫ t in (-1)..1, L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ (q / 2 - 1)` for `0 < h` when `L` is
antitone, nonnegative, and integrable against `r ^ (q / 2 - 1)`. -/
private lemma slice_integral_upper_bound
    {L : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q) (hL_cont : ContinuousOn L (Set.Ici 0))
    (hL_anti : AntitoneOn L (Set.Ici 0)) (hL_nonneg : ∀ r ≥ 0, 0 ≤ L r)
    (hL_int : IntegrableOn (fun r : ℝ ↦ L r * r ^ ((q : ℝ) / 2 - 1)) (Set.Ioi 0))
    {h : ℝ} (hh : 0 < h)
    (hF_int : IntervalIntegrable
      (fun t : ℝ ↦ L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)) volume (-1) 1) :
    (∫ t in (-1 : ℝ)..1, L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)) ≤
      ((∫ r in Set.Ioi (0 : ℝ), L r * r ^ ((q : ℝ) / 2 - 1)) /
          ((2 / (q : ℝ)) * (1 - (2 : ℝ) ^ (-((q : ℝ) / 2)))) *
          _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) +
        max 1 ((2 : ℝ) ^ ((q : ℝ) / 2 - 1)) *
          ∫ r in Set.Ioi (0 : ℝ), L r * r ^ ((q : ℝ) / 2 - 1)) * h ^ q := by
  let F : ℝ → ℝ := fun t ↦ L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)
  let Aq : ℝ := max 1 ((2 : ℝ) ^ ((q : ℝ) / 2 - 1))
  let Kq : ℝ := (2 / (q : ℝ)) * (1 - (2 : ℝ) ^ (-((q : ℝ) / 2)))
  let M : ℝ := ∫ r in Set.Ioi (0 : ℝ), L r * r ^ ((q : ℝ) / 2 - 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  have hexp_gt : (-1 : ℝ) < (q : ℝ) / 2 - 1 := by linarith
  have hAq_pos : 0 < Aq := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKq_pos : 0 < Kq := by
    have h2 : (2 : ℝ) ^ (-((q : ℝ) / 2)) < 1 := by
      rw [Real.rpow_neg two_pos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hq_pos)
    exact mul_pos (by positivity) (sub_pos.mpr h2)
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi
    fun r hr ↦ mul_nonneg (hL_nonneg r hr.le) (Real.rpow_nonneg hr.le _)
  have hF_int_neg : IntervalIntegrable F volume (-1) 0 :=
    hF_int.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact Set.Icc_subset_Icc le_rfl zero_le_one)
  have hF_int_pos : IntervalIntegrable F volume 0 1 :=
    hF_int.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hinv_h2 : 0 < (h ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hh)
  have hL_inv_h2 : L (h ^ 2)⁻¹ ≤ (M / Kq) * h ^ q := by
    have htail := antitoneOn_mul_rpow_le_integral hq hL_anti hL_nonneg hL_int hinv_h2
    have hr_pow : ((h ^ 2)⁻¹) ^ ((q : ℝ) / 2) = (h ^ q)⁻¹ := by
      rw [Real.inv_rpow (sq_nonneg h), ← Real.rpow_two h, ← Real.rpow_mul hh.le,
        show (2 : ℝ) * ((q : ℝ) / 2) = q by ring, Real.rpow_natCast]
    change L (h ^ 2)⁻¹ * (Kq * ((h ^ 2)⁻¹) ^ ((q : ℝ) / 2)) ≤ M at htail
    rw [hr_pow] at htail
    have hden : 0 < Kq * (h ^ q)⁻¹ := mul_pos hKq_pos (inv_pos.mpr (pow_pos hh q))
    rw [← le_div_iff₀ hden] at htail
    convert htail using 1
    field_simp [hKq_pos.ne', (pow_pos hh q).ne']
  have hneg_bound :
      (∫ t in (-1 : ℝ)..0, F t) ≤
        (M / Kq) * _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) * h ^ q := by
    have hI0 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)) volume (-1) 0 :=
      (rpow_half_sub_one_intervalIntegrable hq).mono_set (by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
        exact Set.Icc_subset_Icc le_rfl zero_le_one)
    have hmono :
        (∫ t in (-1 : ℝ)..0, F t) ≤
          ∫ t in (-1 : ℝ)..0, ((M / Kq) * h ^ q) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hF_int_neg
        (hI0.const_mul ((M / Kq) * h ^ q)) fun t ht ↦ ?_
      have hr_ge : (h ^ 2)⁻¹ ≤ (1 - t) / h ^ 2 := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [ht.2]) (sq_nonneg h)
      have hLt : L ((1 - t) / h ^ 2) ≤ (M / Kq) * h ^ q :=
        (hL_anti hinv_h2.le (le_trans hinv_h2.le hr_ge) hr_ge).trans hL_inv_h2
      exact mul_le_mul_of_nonneg_right hLt (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    have hslice_le :
        (∫ t in (-1 : ℝ)..0, (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)) ≤
          _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) := by
      rw [← TauCeti.integral_Ioo_one_sub_sq_rpow hq_pos, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hI1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)) volume 0 1 :=
        (rpow_half_sub_one_intervalIntegrable hq).mono_set (by
          rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
          exact Set.Icc_subset_Icc (by norm_num) le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals hI0 hI1]
      have h01_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) :=
        intervalIntegral.integral_nonneg zero_le_one
          fun t ht ↦ Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    have hpref_nn : 0 ≤ (M / Kq) * h ^ q :=
      mul_nonneg (div_nonneg hM_nonneg hKq_pos.le) (pow_nonneg hh.le q)
    calc
      (∫ t in (-1 : ℝ)..0, F t)
        ≤ ((M / Kq) * h ^ q) * ∫ t in (-1 : ℝ)..0, (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) := hmono
      _ ≤ ((M / Kq) * h ^ q) * _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hslice_le hpref_nn
      _ = (M / Kq) * _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) * h ^ q := by ring
  have hpos_bound : (∫ t in (0 : ℝ)..1, F t) ≤ Aq * M * h ^ q := by
    have hL01_cont : ContinuousOn (fun t : ℝ ↦ L ((1 - t) / h ^ 2)) (Set.uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hL_cont.comp (by fun_prop) fun t ht ↦ div_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg h)
    have h1t_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ ((q : ℝ) / 2 - 1)) volume 0 1 := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 1) hexp_gt).comp_sub_left 1
      rw [sub_zero, sub_self] at h0
      exact h0.symm
    have hrhs_int :
        IntervalIntegrable (fun t : ℝ ↦ Aq * (L ((1 - t) / h ^ 2) * (1 - t) ^ ((q : ℝ) / 2 - 1)))
          volume 0 1 :=
      (h1t_int.continuousOn_mul hL01_cont).const_mul Aq
    have hmono :
        (∫ t in (0 : ℝ)..1, F t) ≤
          ∫ t in (0 : ℝ)..1, Aq * (L ((1 - t) / h ^ 2) * (1 - t) ^ ((q : ℝ) / 2 - 1)) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hF_int_pos hrhs_int
        fun t ht ↦ ?_
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
      have h1pt_pos : 0 < 1 + t := by linarith [ht.1]
      have hsplit : (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) =
          (1 - t) ^ ((q : ℝ) / 2 - 1) * (1 + t) ^ ((q : ℝ) / 2 - 1) := by
        rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1t_pos.le h1pt_pos.le]
      dsimp [F]
      rw [hsplit]
      have hA : (1 + t) ^ ((q : ℝ) / 2 - 1) ≤ Aq := one_add_rpow_le q ht.1.le ht.2.le
      have hL_nn : 0 ≤ L ((1 - t) / h ^ 2) :=
        hL_nonneg _ (div_nonneg h1t_pos.le (sq_nonneg h))
      calc
        L ((1 - t) / h ^ 2) * ((1 - t) ^ ((q : ℝ) / 2 - 1) * (1 + t) ^ ((q : ℝ) / 2 - 1))
          = (L ((1 - t) / h ^ 2) * (1 + t) ^ ((q : ℝ) / 2 - 1)) * (1 - t) ^ ((q : ℝ) / 2 - 1) := by
              ring
        _ ≤ (L ((1 - t) / h ^ 2) * Aq) * (1 - t) ^ ((q : ℝ) / 2 - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hL_nn)
              (Real.rpow_nonneg h1t_pos.le _)
        _ = Aq * (L ((1 - t) / h ^ 2) * (1 - t) ^ ((q : ℝ) / 2 - 1)) := by ring
    have hint_le_M : (∫ r in (0 : ℝ)..(h ^ 2)⁻¹, L r * r ^ ((q : ℝ) / 2 - 1)) ≤ M := by
      rw [intervalIntegral.integral_of_le hinv_h2.le]
      refine setIntegral_mono_set hL_int ?_
        (Filter.Eventually.of_forall fun r hr ↦ hr.1)
      exact ae_restrict_of_forall_mem measurableSet_Ioi
        fun r hr ↦ mul_nonneg (hL_nonneg r hr.le) (Real.rpow_nonneg hr.le _)
    rw [intervalIntegral.integral_const_mul,
      integral_zero_one_kernel_mul_one_sub_rpow L q hh] at hmono
    calc
      (∫ t in (0 : ℝ)..1, F t)
        ≤ Aq * (h ^ q * ∫ r in (0 : ℝ)..(h ^ 2)⁻¹, L r * r ^ ((q : ℝ) / 2 - 1)) := hmono
      _ ≤ Aq * (h ^ q * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le_M (pow_nonneg hh.le q))
            hAq_pos.le
      _ = Aq * M * h ^ q := by ring
  calc
    (∫ t in (-1 : ℝ)..1, F t)
      = (∫ t in (-1 : ℝ)..0, F t) + ∫ t in (0 : ℝ)..1, F t :=
        (intervalIntegral.integral_add_adjacent_intervals hF_int_neg hF_int_pos).symm
    _ ≤ (M / Kq) * _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) * h ^ q +
          Aq * M * h ^ q :=
        add_le_add hneg_bound hpos_bound
    _ = (M / Kq * _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) + Aq * M) * h ^ q := by
        ring

/-- Small-bandwidth `Θ(h ^ q)` bounds on `PaperLib.ProbabilityTheory.directionalKDENormInv`: in
dimension `q + 1` (`1 ≤ q`), for any kernel `L` continuous, antitone, and nonnegative on `[0, ∞)`
with `0 < L 0` and `∫ r in Ioi 0, L r * r ^ (q / 2 - 1) < ∞`, there exist constants
`0 < cmin ≤ cmax` such that `cmin * h ^ q ≤ directionalKDENormInv E L h x ≤ cmax * h ^ q` for
all `h ∈ (0, 1]` and `x ∈ Metric.sphere (0 : E) 1`. -/
theorem directionalKDENormInv_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    {L : ℝ → ℝ} (hL_cont : ContinuousOn L (Set.Ici 0))
    (hL_anti : AntitoneOn L (Set.Ici 0)) (hL_nonneg : ∀ r ≥ 0, 0 ≤ L r) (hL0 : 0 < L 0)
    (hL_int : IntegrableOn (fun r : ℝ ↦ L r * r ^ ((q : ℝ) / 2 - 1)) (Set.Ioi 0)) :
    ∃ cmin cmax : ℝ, 0 < cmin ∧ cmin ≤ cmax ∧
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ x : Metric.sphere (0 : E) 1,
        cmin * h ^ q ≤ directionalKDENormInv E L h x ∧
          directionalKDENormInv E L h x ≤ cmax * h ^ q := by
  obtain ⟨δ, hδ_pos, hδ_spec⟩ :=
    Metric.continuousWithinAt_iff.mp (hL_cont 0 le_rfl) (L 0 / 2) (half_pos hL0)
  let δ₀ : ℝ := min (δ / 2) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) zero_lt_one
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_right _ _
  have hL_near : ∀ r ∈ Set.Icc 0 δ₀, L 0 / 2 ≤ L r := fun r hr ↦ by
    have hr_dist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact lt_of_le_of_lt (hr.2.trans (min_le_left _ _)) (half_lt_self hδ_pos)
    have hdist := hδ_spec hr.1 hr_dist
    rw [Real.dist_eq] at hdist
    linarith [(abs_sub_lt_iff.mp hdist).2]
  let Bq : ℝ := min 1 ((2 : ℝ) ^ ((q : ℝ) / 2 - 1))
  let Aq : ℝ := max 1 ((2 : ℝ) ^ ((q : ℝ) / 2 - 1))
  let Kq : ℝ := (2 / (q : ℝ)) * (1 - (2 : ℝ) ^ (-((q : ℝ) / 2)))
  let M : ℝ := ∫ r in Set.Ioi (0 : ℝ), L r * r ^ ((q : ℝ) / 2 - 1)
  let Svol : ℝ := TauCeti.roundSphereVolume (q - 1)
  have hSvol_pos : 0 < Svol := TauCeti.roundSphereVolume_pos (q - 1)
  let cmin : ℝ := Svol * ((L 0 / 2 * Bq) * (2 * δ₀ ^ ((q : ℝ) / 2) / q))
  have hcmin_pos : 0 < cmin := by positivity
  let Cupper : ℝ :=
    Svol * (M / Kq * _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) + Aq * M)
  refine ⟨cmin, max cmin Cupper, hcmin_pos, le_max_left _ _, fun {h} hh hh1 x ↦ ?_⟩
  have hL_Icc : ContinuousOn L (Set.Icc 0 (2 / h ^ 2)) := hL_cont.mono fun r hr ↦ hr.1
  rw [directionalKDENormInv_eq_slice hq hdim hh.ne' hL_Icc x]
  have hF_cont_L : ContinuousOn (fun t : ℝ ↦ L ((1 - t) / h ^ 2)) (Set.uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hL_cont.comp (by fun_prop) fun t ht ↦ div_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg h)
  have hF_int : IntervalIntegrable
      (fun t : ℝ ↦ L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)) volume (-1) 1 :=
    (rpow_half_sub_one_intervalIntegrable hq).continuousOn_mul hF_cont_L
  constructor
  · have hlow := slice_integral_lower_bound hq hδ₀_pos hδ₀_le_one hL_nonneg hL_near hh hh1 hF_int
    calc
      cmin * h ^ q
        = Svol * ((L 0 / 2 * Bq) * (2 * δ₀ ^ ((q : ℝ) / 2) / q) * h ^ q) := by
          dsimp [cmin, Bq]; ring
      _ ≤ Svol * ∫ t in (-1 : ℝ)..1, L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) :=
          mul_le_mul_of_nonneg_left hlow hSvol_pos.le
  · have hup := slice_integral_upper_bound hq hL_cont hL_anti hL_nonneg hL_int hh hF_int
    calc
      Svol * ∫ t in (-1 : ℝ)..1, L ((1 - t) / h ^ 2) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1)
        ≤ Svol *
            ((M / Kq * _root_.ProbabilityTheory.beta (1 / 2) ((q : ℝ) / 2) + Aq * M) * h ^ q) :=
          mul_le_mul_of_nonneg_left hup hSvol_pos.le
      _ = Cupper * h ^ q := by dsimp [Cupper, M, Kq, Aq]; ring
      _ ≤ max cmin Cupper * h ^ q :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.le q)

/-- Asymptotic big-O rate `directionalKDENormInv E L · x =O[nhdsWithin 0 (Set.Ioi 0)] (· ^ q)`
for the inverse normalizing constant as the bandwidth `h → 0⁺`. -/
theorem directionalKDENormInv_isBigO
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    {L : ℝ → ℝ} (hL_cont : ContinuousOn L (Set.Ici 0))
    (hL_anti : AntitoneOn L (Set.Ici 0)) (hL_nonneg : ∀ r ≥ 0, 0 ≤ L r) (hL0 : 0 < L 0)
    (hL_int : IntegrableOn (fun r : ℝ ↦ L r * r ^ ((q : ℝ) / 2 - 1)) (Set.Ioi 0))
    (x : Metric.sphere (0 : E) 1) :
    (fun h ↦ directionalKDENormInv E L h x) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ q) := by
  obtain ⟨cmin, cmax, hcmin_pos, _, hbounds⟩ :=
    directionalKDENormInv_bounds hq hdim hL_cont hL_anti hL_nonneg hL0 hL_int
  refine Asymptotics.IsBigO.of_bound cmax ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  obtain ⟨hlow, hhigh⟩ := hbounds hh.1 hh.2.le x
  have hnorm_inv : ‖directionalKDENormInv E L h x‖ = directionalKDENormInv E L h x :=
    Real.norm_of_nonneg ((mul_pos hcmin_pos (pow_pos hh.1 q)).le.trans hlow)
  have hnorm_pow : ‖h ^ q‖ = h ^ q := Real.norm_of_nonneg (pow_nonneg hh.1.le q)
  rw [hnorm_inv, hnorm_pow]
  exact hhigh

/-- Helper limit: for any nonzero `k : ℕ`, `h ^ k → 0` inside `(0, ∞)` as `h → 0⁺`. -/
private lemma tendsto_pow_nhdsGT_zero {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto (fun h : ℝ ↦ h ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hcont : Filter.Tendsto (fun h : ℝ ↦ h ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 : ℝ)) := by
    simpa [zero_pow hk] using
      ((continuous_pow k).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
    (eventually_nhdsWithin_of_forall fun h hh ↦ pow_pos hh k)

/-- Divergence of the ambient gradient norm at any sample direction `x` as `h → 0⁺` for the von
Mises kernel `L(r) = Real.exp (-r)` in dimension `q + 1` (`1 ≤ q`). -/
theorem norm_gradient_directionalKDE_exp_tendsto_atTop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    {n : ℕ} (hn : 0 < n) (X : Fin n → Metric.sphere (0 : E) 1)
    (x : Metric.sphere (0 : E) 1) (hx : ∃ i₀ : Fin n, X i₀ = x) :
    Filter.Tendsto
      (fun h : ℝ ↦
        ‖gradient
          (directionalKDE (fun r ↦ Real.exp (-r)) h X
            (directionalKDENorm E (fun r ↦ Real.exp (-r)) h x))
          (x : E)‖)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  let L : ℝ → ℝ := fun r ↦ Real.exp (-r)
  let L' : ℝ → ℝ := fun r ↦ -Real.exp (-r)
  have hL_deriv : ∀ r : ℝ, HasDerivAt L (L' r) r := fun r ↦ by
    simpa [L, L', mul_comm] using (hasDerivAt_neg r).exp
  have hL_int : IntegrableOn (fun r : ℝ ↦ L r * r ^ ((q : ℝ) / 2 - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (q : ℝ) / 2)
  obtain ⟨cmin, cmax, hcmin_pos, hcmin_le, hbounds⟩ :=
    directionalKDENormInv_bounds hq hdim
      (Real.continuous_exp.comp continuous_neg).continuousOn
      (fun r₁ _ r₂ _ h12 ↦ Real.exp_le_exp.mpr (neg_le_neg h12))
      (fun r _ ↦ (Real.exp_pos (-r)).le) (by simp) hL_int
  have hcmax_pos : 0 < cmax := lt_of_lt_of_le hcmin_pos hcmin_le
  obtain ⟨i₀, hi₀⟩ := hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm_ev : ∀ i : Fin n, ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
      -(1 / (2 * (n : ℝ))) ≤
        Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) * ⟪(X i : E), (x : E)⟫ := by
    intro i
    by_cases hix : X i = x
    · refine Filter.Eventually.of_forall fun h ↦ ?_
      rw [hix, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, sub_self, zero_div,
        neg_zero, Real.exp_zero, mul_one]
      have : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
      linarith
    · have hne : (X i : E) ≠ (x : E) := Subtype.coe_injective.ne hix
      have hδ_pos : 0 < 1 - ⟪(x : E), (X i : E)⟫ := by
        have hsq : 0 < ‖(x : E) - (X i : E)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (X i)] at hsq
        linarith
      have hexp_tend :
          Filter.Tendsto (fun h : ℝ ↦ Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)))
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have harg :
            Filter.Tendsto (fun h : ℝ ↦ -((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2))
              (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
          simp_rw [div_eq_mul_inv, ← neg_mul]
          exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos)
            (tendsto_inv_nhdsGT_zero.comp (tendsto_pow_nhdsGT_zero two_ne_zero))
        exact Real.tendsto_exp_atBot.comp harg
      filter_upwards [hexp_tend (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ))))]
        with h hh
      change Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) < 1 / (2 * (n : ℝ)) at hh
      have hinner_ge : -1 ≤ ⟪(X i : E), (x : E)⟫ :=
        neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (X i)) (norm_eq_of_mem_sphere x)
      have hexp_pos : 0 < Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) := Real.exp_pos _
      calc
        -(1 / (2 * (n : ℝ)))
          ≤ -Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) := by linarith
        _ = Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) * (-1) := by ring
        _ ≤ Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) * ⟪(X i : E), (x : E)⟫ :=
            mul_le_mul_of_nonneg_left hinner_ge hexp_pos.le
  have hsum_ev : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 2 : ℝ) ≤
        ∑ i : Fin n, Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) * ⟪(X i : E), (x : E)⟫ := by
    filter_upwards [Filter.eventually_all.mpr hterm_ev] with h hh
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀_term :
        Real.exp (-((1 - ⟪(x : E), (X i₀ : E)⟫) / h ^ 2)) * ⟪(X i₀ : E), (x : E)⟫ = 1 := by
      rw [hi₀, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, sub_self, zero_div,
        neg_zero, Real.exp_zero, mul_one]
    have herase :
        -(1 / 2 : ℝ) ≤ ∑ i ∈ Finset.univ.erase i₀,
          Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) * ⟪(X i : E), (x : E)⟫ := by
      have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i₀)).trans_eq (Finset.card_fin n)
      calc
        -(1 / 2 : ℝ)
          = -((n : ℝ) * (1 / (2 * (n : ℝ)))) := by field_simp [hn_pos.ne']
        _ ≤ -(((Finset.univ.erase i₀).card : ℝ) * (1 / (2 * (n : ℝ)))) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hcard (by positivity))
        _ = ∑ _i ∈ Finset.univ.erase i₀, -(1 / (2 * (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_neg]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀,
              Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) * ⟪(X i : E), (x : E)⟫ :=
            Finset.sum_le_sum fun i _ ↦ hh i
    linarith
  have hlow_tend :
      Filter.Tendsto (fun h : ℝ ↦ (1 / (2 * (n : ℝ) * cmax)) * (h ^ (q + 2))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      (tendsto_inv_nhdsGT_zero.comp (tendsto_pow_nhdsGT_zero (Nat.succ_ne_zero (q + 1))))
  refine tendsto_atTop_mono' _ ?_ hlow_tend
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hsum_ev] with h hh hsum
  obtain ⟨hlow, hhigh⟩ := hbounds hh.1 hh.2.le x
  have hinv_pos : 0 < directionalKDENormInv E L h x :=
    lt_of_lt_of_le (mul_pos hcmin_pos (pow_pos hh.1 q)) hlow
  have hnorm_ge : 1 / (cmax * h ^ q) ≤ directionalKDENorm E L h x := by
    rw [directionalKDENorm_apply, one_div]
    exact (inv_le_inv₀ (mul_pos hcmax_pos (pow_pos hh.1 q)) hinv_pos).mpr hhigh
  have hgrad_eq :
      gradient (directionalKDE L h X (directionalKDENorm E L h x)) (x : E) =
        (directionalKDENorm E L h x / ((n : ℝ) * h ^ 2)) •
          ∑ i : Fin n, Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) • (X i : E) := by
    rw [gradient_directionalKDE hh.1.ne' X _ fun i ↦ hL_deriv _]
    simp only [directionalKDEGrad_apply, L', neg_smul, Finset.sum_neg_distrib, smul_neg, neg_neg]
  have hinner_le :
      ⟪gradient (directionalKDE L h X (directionalKDENorm E L h x)) (x : E), (x : E)⟫ ≤
        ‖gradient (directionalKDE L h X (directionalKDENorm E L h x)) (x : E)‖ := by
    simpa only [norm_eq_of_mem_sphere x, mul_one] using
      real_inner_le_norm (gradient (directionalKDE L h X (directionalKDENorm E L h x)) (x : E))
        (x : E)
  have hinner_eq :
      ⟪gradient (directionalKDE L h X (directionalKDENorm E L h x)) (x : E), (x : E)⟫ =
        (directionalKDENorm E L h x / ((n : ℝ) * h ^ 2)) *
          ∑ i : Fin n,
            Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) * ⟪(X i : E), (x : E)⟫ := by
    rw [hgrad_eq, inner_smul_left, RCLike.conj_to_real]
    simp_rw [sum_inner, inner_smul_left, RCLike.conj_to_real]
  have hcoef_ge : 1 / (cmax * (n : ℝ) * h ^ (q + 2)) ≤
      directionalKDENorm E L h x / ((n : ℝ) * h ^ 2) := by
    have hdiv : 1 / (cmax * h ^ q) / ((n : ℝ) * h ^ 2) ≤
        directionalKDENorm E L h x / ((n : ℝ) * h ^ 2) :=
      div_le_div_of_nonneg_right hnorm_ge (by positivity)
    refine le_trans ?_ hdiv
    have hpow_eq : h ^ (q + 2) = h ^ q * h ^ 2 := pow_add h q 2
    rw [hpow_eq]
    field_simp [hcmax_pos.ne', hn_pos.ne', hh.1.ne']
    exact le_rfl
  have hcoef_nn : 0 ≤ 1 / (cmax * (n : ℝ) * h ^ (q + 2)) :=
    div_nonneg zero_le_one (mul_nonneg (mul_nonneg hcmax_pos.le hn_pos.le) (pow_nonneg hh.1.le _))
  calc
    (1 / (2 * (n : ℝ) * cmax)) * (h ^ (q + 2))⁻¹
      = (1 / (cmax * (n : ℝ) * h ^ (q + 2))) * (1 / 2) := by ring
    _ ≤ (directionalKDENorm E L h x / ((n : ℝ) * h ^ 2)) *
          ∑ i : Fin n,
            Real.exp (-((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) * ⟪(X i : E), (x : E)⟫ :=
        mul_le_mul hcoef_ge hsum (by norm_num) (hcoef_nn.trans hcoef_ge)
    _ = ⟪gradient (directionalKDE L h X (directionalKDENorm E L h x)) (x : E), (x : E)⟫ :=
        hinner_eq.symm
    _ ≤ ‖gradient (directionalKDE L h X (directionalKDENorm E L h x)) (x : E)‖ :=
        hinner_le

end PaperLib.ProbabilityTheory
