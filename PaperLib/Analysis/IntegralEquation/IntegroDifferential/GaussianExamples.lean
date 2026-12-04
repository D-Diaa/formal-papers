module

public import PaperLib.Analysis.IntegralEquation.IntegroDifferential.Operator
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# One-Dimensional Gaussian Integro-Differential Spectral Benchmarks

This module instantiates the whole-space linearized integro-differential operator
`PaperLib.MeasureTheory.integroDiffPMap` on `EuclideanSpace ℝ (Fin 1)` with the normalized
one-dimensional Gaussian kernel `φ₀(x) = π^{-1/2} exp(-‖x‖²)`. Identifying `φ₀` with the
one-dimensional heat kernel at time `t = 1 / 4` yields explicit integrability, symmetry,
nonnegativity, unit mass, closed-form dispersion symbol
`Φ(p) = d ‖p‖² + β + γ exp(-‖p‖² / 4)`, and sharp right-half-plane spectral stability and
instability benchmarks under standard Lean axioms.

## Main declarations (in `namespace PaperLib.MeasureTheory`)

* `gaussianKernel1D`, `gaussianKernel1D_apply`: normalized one-dimensional Gaussian kernel
  `x ↦ π^{-1/2} exp(-‖x‖²)` on `EuclideanSpace ℝ (Fin 1)` and its pointwise evaluation formula.
* `integrable_gaussianKernel1D`, `gaussianKernel1D_even`, `gaussianKernel1D_nonneg`,
  `integral_gaussianKernel1D`: integrability, evenness, nonnegativity, and unit-mass normalization
  of `gaussianKernel1D`.
* `dispersionSymbol_gaussianKernel1D`: closed-form dispersion symbol
  `d * ‖p‖ ^ 2 + β + γ * Real.exp (-‖p‖ ^ 2 / 4)`.
* `isRightHalfPlaneSpectrallyStable_integroDiffPMap_gaussianKernel1D_pos`: right-half-plane
  spectral stability for `d > 0`, `β ≥ 0`, `γ ≥ 0`.
* `isRightHalfPlaneSpectrallyStable_integroDiffPMap_gaussianKernel1D_iff_of_nonpos`: exact
  criterion `0 ≤ β + γ` for right-half-plane spectral stability when `d > 0` and `γ ≤ 0`.
* `isRightHalfPlaneSpectrallyStable_integroDiffPMap_gaussianKernel1D_example`,
  `isRightHalfPlaneSpectrallyUnstable_integroDiffPMap_gaussianKernel1D_example`: concrete
  right-half-plane spectral stability `(1, 1, 2)` and instability `(1, 0, -2)` benchmarks.

## References

* J. Prüss, *Evolutionary Integral Equations and Applications*, Birkhäuser, 1993.
* G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press, 1990.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003.
* R. C. Grimmer and F. Kappel, *Series expansions for resolvents of Volterra integrodifferential
  equations in Banach space*, SIAM J. Math. Anal. 15 (1984), no. 3, 595–604.
* P. Cannarsa and D. Sforza, *Integro-differential equations of hyperbolic type with positive
  definite kernels*, J. Differential Equations 250 (2011), no. 12, 4289–4335.
-/

public section
noncomputable section

open MeasureTheory

namespace PaperLib.MeasureTheory

open PaperLib.LinearPMap

/-- Normalized one-dimensional Gaussian kernel `x ↦ π^{-1/2} exp(-‖x‖²)` on
`EuclideanSpace ℝ (Fin 1)`, coinciding with the heat kernel at time `t = 1 / 4`. -/
def gaussianKernel1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2)

/-- Pointwise evaluation formula for `gaussianKernel1D`. -/
@[simp, grind =]
theorem gaussianKernel1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianKernel1D x = Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2) := by
  rfl

/-- Identification of `gaussianKernel1D` with the one-dimensional heat kernel at `t = 1 / 4`. -/
private theorem gaussianKernel1D_eq_heatKernel :
    gaussianKernel1D = TauCeti.heatKernel (1 / 4 : ℝ) := by
  ext x
  simp only [gaussianKernel1D_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    Nat.cast_one]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- The normalized one-dimensional Gaussian kernel `gaussianKernel1D` is integrable with respect to
Lebesgue measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem integrable_gaussianKernel1D : Integrable gaussianKernel1D volume := by
  rw [gaussianKernel1D_eq_heatKernel]
  exact TauCeti.integrable_heatKernel (by norm_num)

/-- The normalized one-dimensional Gaussian kernel `gaussianKernel1D` is even. -/
theorem gaussianKernel1D_even (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianKernel1D (-x) = gaussianKernel1D x := by
  simp only [gaussianKernel1D_apply, norm_neg]

/-- The normalized one-dimensional Gaussian kernel `gaussianKernel1D` is pointwise nonnegative. -/
theorem gaussianKernel1D_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ gaussianKernel1D x := by
  rw [gaussianKernel1D_eq_heatKernel]
  exact (TauCeti.heatKernel_pos (by norm_num) x).le

/-- The normalized one-dimensional Gaussian kernel `gaussianKernel1D` has unit Lebesgue integral. -/
theorem integral_gaussianKernel1D :
    ∫ x : EuclideanSpace ℝ (Fin 1), gaussianKernel1D x = 1 := by
  rw [gaussianKernel1D_eq_heatKernel]
  exact TauCeti.integral_heatKernel (by norm_num)

/-- Closed-form dispersion symbol of the whole-space linearized integro-differential operator with
kernel `gaussianKernel1D`: `Φ(p) = d ‖p‖² + β + γ exp(-‖p‖² / 4)`. -/
theorem dispersionSymbol_gaussianKernel1D (d β γ : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    dispersionSymbol (EuclideanSpace ℝ (Fin 1)) d β γ gaussianKernel1D p =
      d * ‖p‖ ^ 2 + β + γ * Real.exp (-‖p‖ ^ 2 / 4) := by
  rw [dispersionSymbol_apply, bochnerFourier_eq_smul_fourier]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (gaussianKernel1D x : ℂ)) =
      fun x ↦ (TauCeti.heatKernel (1 / 4 : ℝ) x : ℂ) := by
    ext x
    rw [gaussianKernel1D_eq_heatKernel]
  rw [hfun, TauCeti.fourier_heatKernel (by norm_num)]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hre :
      (((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) : ℝ) •
          ((Real.exp (-(4 * Real.pi ^ 2 * (1 / 4 : ℝ) *
            ‖(2 * Real.pi)⁻¹ • p‖ ^ 2)) : ℝ) : ℂ)).re =
        (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
          Real.exp (-(4 * Real.pi ^ 2 * (1 / 4 : ℝ) * ‖(2 * Real.pi)⁻¹ • p‖ ^ 2)) := by
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  have hcancel :
      (2 * Real.pi) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add h2pi_pos]
    norm_num
  have hexp :
      -(4 * Real.pi ^ 2 * (1 / 4 : ℝ) * ‖(2 * Real.pi)⁻¹ • p‖ ^ 2) = -‖p‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  calc
    d * ‖p‖ ^ 2 + β +
        γ * (2 * Real.pi) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
            Real.exp (-(4 * Real.pi ^ 2 * (1 / 4 : ℝ) * ‖(2 * Real.pi)⁻¹ • p‖ ^ 2)))
      = d * ‖p‖ ^ 2 + β +
          γ * ((2 * Real.pi) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2)) *
            Real.exp (-(4 * Real.pi ^ 2 * (1 / 4 : ℝ) * ‖(2 * Real.pi)⁻¹ • p‖ ^ 2)) := by
        ring
    _ = d * ‖p‖ ^ 2 + β + γ * Real.exp (-‖p‖ ^ 2 / 4) := by
        rw [hcancel, mul_one, hexp]

/-- For `d > 0`, `β ≥ 0`, and `γ ≥ 0`, the linearized integro-differential operator with the
normalized one-dimensional Gaussian kernel `gaussianKernel1D` is right-half-plane spectrally
stable. -/
theorem isRightHalfPlaneSpectrallyStable_integroDiffPMap_gaussianKernel1D_pos
    {d β γ : ℝ} (hd : 0 < d) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    IsRightHalfPlaneSpectrallyStable
      (integroDiffPMap (EuclideanSpace ℝ (Fin 1)) d β γ gaussianKernel1D
        integrable_gaussianKernel1D) := by
  refine isRightHalfPlaneSpectrallyStable_integroDiffPMap_of_forall_nonneg hd
    integrable_gaussianKernel1D gaussianKernel1D_even fun p ↦ ?_
  rw [dispersionSymbol_gaussianKernel1D]
  positivity

/-- For `d > 0` and nonpositive nonlocal coupling `γ ≤ 0`, the linearized integro-differential
operator with kernel `gaussianKernel1D` is right-half-plane spectrally stable if and only if
`0 ≤ β + γ`. -/
theorem isRightHalfPlaneSpectrallyStable_integroDiffPMap_gaussianKernel1D_iff_of_nonpos
    {d β γ : ℝ} (hd : 0 < d) (hγ : γ ≤ 0) :
    IsRightHalfPlaneSpectrallyStable
        (integroDiffPMap (EuclideanSpace ℝ (Fin 1)) d β γ gaussianKernel1D
          integrable_gaussianKernel1D) ↔
      0 ≤ β + γ := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [isRightHalfPlaneSpectrallyStable_integroDiffPMap_iff_of_nonneg_kernel hdim hd hγ
    integrable_gaussianKernel1D gaussianKernel1D_even gaussianKernel1D_nonneg,
    integral_gaussianKernel1D, mul_one]

/-- Concrete right-half-plane spectral stability benchmark: `(d, β, γ) = (1, 1, 2)` with the
normalized one-dimensional Gaussian kernel `gaussianKernel1D`. -/
theorem isRightHalfPlaneSpectrallyStable_integroDiffPMap_gaussianKernel1D_example :
    IsRightHalfPlaneSpectrallyStable
      (integroDiffPMap (EuclideanSpace ℝ (Fin 1)) 1 1 2 gaussianKernel1D
        integrable_gaussianKernel1D) :=
  isRightHalfPlaneSpectrallyStable_integroDiffPMap_gaussianKernel1D_pos
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete right-half-plane spectral instability benchmark: `(d, β, γ) = (1, 0, -2)` with the
normalized one-dimensional Gaussian kernel `gaussianKernel1D`. -/
theorem isRightHalfPlaneSpectrallyUnstable_integroDiffPMap_gaussianKernel1D_example :
    IsRightHalfPlaneSpectrallyUnstable
      (integroDiffPMap (EuclideanSpace ℝ (Fin 1)) 1 0 (-2) gaussianKernel1D
        integrable_gaussianKernel1D) := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  refine isRightHalfPlaneSpectrallyUnstable_integroDiffPMap_of_exists_neg hdim (by norm_num)
    integrable_gaussianKernel1D gaussianKernel1D_even ⟨0, ?_⟩
  rw [dispersionSymbol_gaussianKernel1D]
  norm_num

end PaperLib.MeasureTheory
