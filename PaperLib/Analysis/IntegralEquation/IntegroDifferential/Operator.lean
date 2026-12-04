module

public import PaperLib.Analysis.IntegralEquation.IntegroDifferential.Convolution
public import PaperLib.Analysis.Sobolev.WholeSpaceH2
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralStability

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Unbounded Whole-Space Integro-Differential Operators and Spectral Stability

On a finite-dimensional real inner product space $E$ of dimension $n = \dim_{\mathbb{R}} E$, this
module formalizes the complex angular-Fourier multiplier symbol
$\Phi^{\mathbb{C}}_{d,\beta,\gamma,\phi}(p) = d \|p\|^2 + \beta +
\gamma (2\pi)^{n/2} \widehat{\phi}(p)$,
the real dispersion symbol
$\Phi_{d,\beta,\gamma,\phi}(p) = d \|p\|^2 + \beta +
\gamma (2\pi)^{n/2} \mathrm{Re}\,\widehat{\phi}(p)$,
and the unbounded linearized integro-differential operator
$\mathcal{L}_{d,\beta,\gamma,\phi} = -d \Delta + \beta I + \gamma K_{\phi,\mathbb{R}}$ on the
whole-space Sobolev domain $H^2(E; \mathbb{C}) \subseteq L^2(E; \mathbb{C})$.

For an arbitrary integrable real kernel $\phi \in L^1(E; \mathbb{R})$, the unitary angular
Bochner–Plancherel equivalence `Lp.bochnerPlancherelEquiv E ℂ` conjugates
$\mathcal{L}_{d,\beta,\gamma,\phi}$ to pointwise multiplication by
`complexDispersionSymbol E d β γ φ`. When $\phi$ is even ($\forall x,\, \phi(-x) = \phi(x)$),
$\widehat{\phi}$ is real-valued so `complexDispersionSymbol` coincides with the real embedding of
`dispersionSymbol`, and $\mathcal{L}_{d,\beta,\gamma,\phi}$ is unitarily conjugate to the maximal
real multiplication operator `MeasureTheory.mulRealLp volume (dispersionSymbol E d β γ φ)`. This
yields self-adjointness, the Plancherel quadratic form identity, the exact spectral formula
$\sigma(\mathcal{L}_{d,\beta,\gamma,\phi}) = \{(r : \mathbb{C}) : r \in \Phi(E)\}$ when
$\dim_{\mathbb{R}} E \ge 1$, sharp right-half-plane spectral stability and instability criteria
(`PaperLib.LinearPMap.IsRightHalfPlaneSpectrallyStable` and
`PaperLib.LinearPMap.IsRightHalfPlaneSpectrallyUnstable`), and Schwartz trial-function negativity,
all proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.complexDispersionSymbol`: complex-valued angular-Fourier multiplier
  symbol of `integroDiffPMap` for an arbitrary integrable real kernel.
* `PaperLib.MeasureTheory.dispersionSymbol`: real-valued dispersion symbol taking the real part of
  the kernel Fourier transform (matching `complexDispersionSymbol` when `bochnerFourier φ` is
  real-valued, in particular when `φ` is even).
* `PaperLib.MeasureTheory.integroDiffPMap`: linearized integro-differential partial linear operator
  `-d Δ + β I + γ K_φ` on `sobolevH2 E ⊆ L²(E; ℂ)`.

## Main results

* `PaperLib.MeasureTheory.re_complexDispersionSymbol`,
  `PaperLib.MeasureTheory.complexDispersionSymbol_eq_ofReal_dispersionSymbol_of_even`,
  `PaperLib.MeasureTheory.continuous_complexDispersionSymbol`,
  `PaperLib.MeasureTheory.continuous_dispersionSymbol`,
  `PaperLib.MeasureTheory.dispersionSymbol_neg`: continuity, evenness, and real-part relationship
  between the complex and real dispersion symbols.
* `PaperLib.MeasureTheory.bochnerPlancherel_integroDiffPMap`: general angular Bochner–Plancherel
  multiplier formula for arbitrary integrable real kernels.
* `PaperLib.MeasureTheory.bochnerPlancherel_mem_mulRealLpDomain_dispersionSymbol_iff`,
  `PaperLib.MeasureTheory.unitaryConj_bochnerPlancherel_integroDiffPMap`,
  `PaperLib.MeasureTheory.isSelfAdjoint_integroDiffPMap`,
  `PaperLib.MeasureTheory.inner_integroDiffPMap_eq_integral`,
  `PaperLib.MeasureTheory.re_inner_integroDiffPMap_eq_integral`,
  `PaperLib.MeasureTheory.spectrum_integroDiffPMap_eq_ofReal_closure_range`,
  `PaperLib.MeasureTheory.exists_isMinOn_dispersionSymbol`,
  `PaperLib.MeasureTheory.range_dispersionSymbol_eq_Ici`,
  `PaperLib.MeasureTheory.spectrum_integroDiffPMap_eq_ofReal_range`: multiplication-domain
  equivalence, unitary diagonalization, self-adjointness, Plancherel quadratic form, and exact
  spectrum.
* `PaperLib.MeasureTheory.isRightHalfPlaneSpectrallyStable_integroDiffPMap_of_forall_nonneg`,
  `isRightHalfPlaneSpectrallyStable_integroDiffPMap_of_ae_re_bochnerFourier_nonneg`,
  `PaperLib.MeasureTheory.exists_schwartz_re_inner_neg_of_neg_on_open`,
  `PaperLib.MeasureTheory.isRightHalfPlaneSpectrallyUnstable_integroDiffPMap_of_exists_neg`,
  `PaperLib.MeasureTheory.isRightHalfPlaneSpectrallyStable_integroDiffPMap_iff`,
  `PaperLib.MeasureTheory.isRightHalfPlaneSpectrallyUnstable_integroDiffPMap_iff`,
  `PaperLib.MeasureTheory.isRightHalfPlaneSpectrallyStable_integroDiffPMap_iff_of_nonneg_kernel`:
  sharp right-half-plane spectral stability/instability criteria and Schwartz trial-function
  negativity.

## References

* J. Prüss, *Evolutionary Integral Equations and Applications*, Birkhäuser, 1993,
  DOI `10.1007/978-3-0348-8570-6`.
* G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press, 1990, DOI `10.1017/cbo9780511662805`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  DOI `10.1007/978-3-642-61497-2`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace LinearPMap SchwartzMap Topology

/-! ### Whole-Space Integro-Differential Symbol and Linearized Operator -/

namespace PaperLib.MeasureTheory

open PaperLib.LinearPMap

section Definitions

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Complex-valued dispersion symbol
`Φ_ℂ(p) = d ‖p‖² + β + γ (2π)^{n/2} bochnerFourier φ p`.
This is the exact angular-Fourier multiplier of `integroDiffPMap E d β γ φ hφ` for an arbitrary
integrable kernel `φ : E → ℝ` (without requiring evenness). -/
def complexDispersionSymbol (d β γ : ℝ) (φ : E → ℝ) (p : E) : ℂ :=
  (d * ‖p‖ ^ 2 + β : ℂ) +
    (γ : ℂ) * (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      bochnerFourier (fun x ↦ (φ x : ℂ)) p

/-- Pointwise evaluation formula for `complexDispersionSymbol`. -/
@[simp, grind =]
theorem complexDispersionSymbol_apply (d β γ : ℝ) (φ : E → ℝ) (p : E) :
    complexDispersionSymbol E d β γ φ p =
      (d * ‖p‖ ^ 2 + β : ℂ) +
        (γ : ℂ) * (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          bochnerFourier (fun x ↦ (φ x : ℂ)) p := by rfl

/-- Real-valued dispersion symbol
`Φ(p) = d ‖p‖² + β + γ (2π)^{n/2} Re(bochnerFourier φ p)` of the linearized operator
`-d Δ + β I + γ K_φ`. Taking `.re` equals `(complexDispersionSymbol E d β γ φ p).re`, and matches
the actual angular-Fourier multiplier of `integroDiffPMap` specifically when
`bochnerFourier (fun x ↦ (φ x : ℂ))` is real-valued—in particular, when the real kernel `φ` is
even (`∀ x, φ (-x) = φ x`). -/
def dispersionSymbol (d β γ : ℝ) (φ : E → ℝ) (p : E) : ℝ :=
  d * ‖p‖ ^ 2 + β +
    γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re

/-- Pointwise evaluation formula for `dispersionSymbol`. -/
@[simp, grind =]
theorem dispersionSymbol_apply (d β γ : ℝ) (φ : E → ℝ) (p : E) :
    dispersionSymbol E d β γ φ p =
      d * ‖p‖ ^ 2 + β +
        γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re := by rfl

/-- Whole-space linearized integro-differential operator
`L_{d,β,γ,φ} ψ = -d Δ ψ + β ψ + γ K_φ ψ` on domain `sobolevH2 E ⊆ L²(E; ℂ)`. -/
@[expose]
def integroDiffPMap (d β γ : ℝ) (φ : E → ℝ) (hφ : Integrable φ volume) :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) where
  domain := sobolevH2 E
  toFun :=
    (-d : ℂ) • weakLaplacian E +
      (β : ℂ) • (sobolevH2 E).subtype +
      (γ : ℂ) • ((realConvolutionCLM φ hφ).toLinearMap.comp (sobolevH2 E).subtype)

/-- Domain of `integroDiffPMap E d β γ φ hφ` is `sobolevH2 E`. -/
theorem integroDiffPMap_domain_eq (d β γ : ℝ) (φ : E → ℝ) (hφ : Integrable φ volume) :
    (integroDiffPMap E d β γ φ hφ).domain = sobolevH2 E := rfl

/-- Action of `integroDiffPMap E d β γ φ hφ` on `ψ : sobolevH2 E`. -/
theorem integroDiffPMap_apply (d β γ : ℝ) (φ : E → ℝ) (hφ : Integrable φ volume)
    (ψ : sobolevH2 E) :
    integroDiffPMap E d β γ φ hφ ψ =
      (-d : ℂ) • weakLaplacian E ψ +
        (β : ℂ) • (ψ : Lp ℂ 2 volume) +
        (γ : ℂ) • realConvolutionCLM φ hφ (ψ : Lp ℂ 2 volume) := by rfl

end Definitions

section SymbolLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The real part of `complexDispersionSymbol E d β γ φ p` equals `dispersionSymbol E d β γ φ p`. -/
theorem re_complexDispersionSymbol (d β γ : ℝ) (φ : E → ℝ) (p : E) :
    (complexDispersionSymbol E d β γ φ p).re = dispersionSymbol E d β γ φ p := by
  rw [complexDispersionSymbol_apply, dispersionSymbol_apply]
  have hre : ((d * ‖p‖ ^ 2 + β : ℂ)).re = d * ‖p‖ ^ 2 + β := by
    rw [show (d * ‖p‖ ^ 2 + β : ℂ) = ((d * ‖p‖ ^ 2 + β : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [Complex.add_re, hre, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_assoc]

/-- When `φ : E → ℝ` is even, `complexDispersionSymbol E d β γ φ p` equals the real embedding of
`dispersionSymbol E d β γ φ p`. -/
theorem complexDispersionSymbol_eq_ofReal_dispersionSymbol_of_even {d β γ : ℝ} {φ : E → ℝ}
    (h_even : ∀ x, φ (-x) = φ x) (p : E) :
    complexDispersionSymbol E d β γ φ p = (dispersionSymbol E d β γ φ p : ℂ) := by
  rw [complexDispersionSymbol_apply, dispersionSymbol_apply,
    bochnerFourier_ofReal_eq_re_of_even h_even p]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_re]

/-- For an integrable kernel `φ : E → ℝ`, `complexDispersionSymbol E d β γ φ` is everywhere
continuous. -/
theorem continuous_complexDispersionSymbol {d β γ : ℝ} {φ : E → ℝ} (hφ : Integrable φ volume) :
    Continuous (complexDispersionSymbol E d β γ φ) := by
  have hbf : Continuous fun p : E ↦ bochnerFourier (fun x ↦ (φ x : ℂ)) p :=
    Integrable.continuous_bochnerFourier hφ.ofReal
  have heq : complexDispersionSymbol E d β γ φ = fun p : E ↦
      (d * ‖p‖ ^ 2 + β : ℂ) +
        (γ : ℂ) * (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          bochnerFourier (fun x ↦ (φ x : ℂ)) p := by
    ext p; exact complexDispersionSymbol_apply E d β γ φ p
  rw [heq]
  fun_prop

/-- For an integrable kernel `φ : E → ℝ`, `dispersionSymbol E d β γ φ` is everywhere continuous. -/
theorem continuous_dispersionSymbol {d β γ : ℝ} {φ : E → ℝ} (hφ : Integrable φ volume) :
    Continuous (dispersionSymbol E d β γ φ) := by
  have heq : dispersionSymbol E d β γ φ =
      fun p : E ↦ (complexDispersionSymbol E d β γ φ p).re := by
    ext p; exact (re_complexDispersionSymbol d β γ φ p).symm
  rw [heq]
  exact Complex.continuous_re.comp (continuous_complexDispersionSymbol hφ)

/-- If `φ : E → ℝ` is even, then `dispersionSymbol E d β γ φ` is even. -/
theorem dispersionSymbol_neg {d β γ : ℝ} {φ : E → ℝ} (h_even : ∀ x, φ (-x) = φ x) (p : E) :
    dispersionSymbol E d β γ φ (-p) = dispersionSymbol E d β γ φ p := by
  have hbf : bochnerFourier (fun x ↦ (φ x : ℂ)) (-p) = bochnerFourier (fun x ↦ (φ x : ℂ)) p := by
    rw [bochnerFourier_def, bochnerFourier_def]
    congr 1
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [h_even x, inner_neg_left, inner_neg_right]
  rw [dispersionSymbol_apply, dispersionSymbol_apply, norm_neg, hbf]

end SymbolLemmas

/-! ### Fourier Multiplier Action and Multiplication Domain -/

section DomainCompatibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **General Angular Bochner–Plancherel Multiplier Formula**: for any integrable kernel
`φ : E → ℝ` (without assuming evenness) and `ψ ∈ sobolevH2 E`, `Lp.bochnerPlancherelEquiv E ℂ`
transforms `integroDiffPMap E d β γ φ hφ ψ` almost everywhere into pointwise multiplication by
`complexDispersionSymbol E d β γ φ`. -/
theorem bochnerPlancherel_integroDiffPMap {d β γ : ℝ} {φ : E → ℝ} (hφ : Integrable φ volume)
    (ψ : sobolevH2 E) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ (integroDiffPMap E d β γ φ hφ ψ)) : E → ℂ) =ᵐ[volume]
      fun p : E ↦
        complexDispersionSymbol E d β γ φ p *
          (Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p := by
  let U := Lp.bochnerPlancherelEquiv E ℂ
  filter_upwards [Lp.coeFn_add
      ((-d : ℂ) • U (weakLaplacian E ψ) + (β : ℂ) • U (ψ : Lp ℂ 2 volume))
      ((γ : ℂ) • U (realConvolutionCLM φ hφ (ψ : Lp ℂ 2 volume))),
    Lp.coeFn_add ((-d : ℂ) • U (weakLaplacian E ψ)) ((β : ℂ) • U (ψ : Lp ℂ 2 volume)),
    Lp.coeFn_smul (-d : ℂ) (U (weakLaplacian E ψ)),
    Lp.coeFn_smul (β : ℂ) (U (ψ : Lp ℂ 2 volume)),
    Lp.coeFn_smul (γ : ℂ) (U (realConvolutionCLM φ hφ (ψ : Lp ℂ 2 volume))),
    bochnerPlancherel_weakLaplacian ψ,
    bochnerPlancherel_realConvolutionCLM φ hφ (ψ : Lp ℂ 2 volume)]
    with p hadd1 hadd2 hsm1 hsm2 hsm3 hlap hconv
  rw [integroDiffPMap_apply, map_add, map_add, map_smul, map_smul, map_smul,
    hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsm1, hsm2, hsm3, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hlap, hconv,
    complexDispersionSymbol_apply]
  ring

/-- For `d > 0` and an integrable kernel `φ : E → ℝ`, `ψ ∈ sobolevH2 E` holds if and only if
`Lp.bochnerPlancherelEquiv E ℂ ψ` belongs to the maximal multiplication domain of
`dispersionSymbol E d β γ φ`. -/
theorem bochnerPlancherel_mem_mulRealLpDomain_dispersionSymbol_iff {d β γ : ℝ} (hd : 0 < d)
    {φ : E → ℝ} (hφ : Integrable φ volume) (ψ : Lp ℂ 2 (volume : Measure E)) :
    Lp.bochnerPlancherelEquiv E ℂ ψ ∈
        mulRealLpDomain (volume : Measure E) (dispersionSymbol E d β γ φ) ↔
      ψ ∈ sobolevH2 E := by
  let g : Lp ℂ 2 (volume : Measure E) := Lp.bochnerPlancherelEquiv E ℂ ψ
  let b : E → ℝ := fun p ↦
    β + γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re
  have hb_bound : ∀ p : E, ‖(b p : ℂ)‖ ≤ |β| + |γ| * ∫ x, ‖φ x‖ := fun p ↦ by
    have hbf_le : ‖bochnerFourier (fun x ↦ (φ x : ℂ)) p‖ ≤
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x, ‖φ x‖ := by
      rw [bochnerFourier_def, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
      dsimp only
      rw [smul_eq_mul, norm_mul, show -(⟪x, p⟫_ℝ : ℂ) * Complex.I =
        ((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hre_le : |(bochnerFourier (fun x ↦ (φ x : ℂ)) p).re| ≤
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x, ‖φ x‖ :=
      (Complex.abs_re_le_norm _).trans hbf_le
    have hpow_pos : 0 < (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by positivity
    have hpow_mul : (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x, ‖φ x‖) = ∫ x, ‖φ x‖ := by
      rw [← mul_assoc, ← Real.rpow_add (by positivity),
        show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [b]
    calc |β + γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re|
        ≤ |β| + |γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re| := abs_add_le _ _
      _ = |β| + |γ| * ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            |(bochnerFourier (fun x ↦ (φ x : ℂ)) p).re|) := by
          rw [abs_mul, abs_mul, abs_of_pos hpow_pos, mul_assoc]
      _ ≤ |β| + |γ| * ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x, ‖φ x‖)) := by gcongr
      _ = |β| + |γ| * ∫ x, ‖φ x‖ := by rw [hpow_mul]
  have hb_cont : Continuous b := by
    dsimp only [b]
    have hre : Continuous fun p : E ↦ (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re :=
      Complex.continuous_re.comp (Integrable.continuous_bochnerFourier hφ.ofReal)
    fun_prop
  have hb_meas : AEStronglyMeasurable (fun p : E ↦ (b p : ℂ) * g p) volume :=
    (Complex.continuous_ofReal.comp hb_cont).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)
  have hbg : MemLp (fun p : E ↦ (b p : ℂ) * g p) 2 volume :=
    ((Lp.memLp g).norm.const_mul (|β| + |γ| * ∫ x, ‖φ x‖)).mono' hb_meas (.of_forall fun p ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb_bound p) (norm_nonneg _))
  rw [mem_mulRealLpDomain_iff, mem_sobolevH2_iff]
  change MemLp (fun p : E ↦ (dispersionSymbol E d β γ φ p : ℂ) * g p) 2 volume ↔
    MemLp (fun p : E ↦ (‖p‖ ^ 2 : ℂ) * g p) 2 volume
  have hsplit : (fun p : E ↦ (dispersionSymbol E d β γ φ p : ℂ) * g p) =
      fun p : E ↦ (d : ℂ) * ((‖p‖ ^ 2 : ℂ) * g p) + (b p : ℂ) * g p := by
    ext p; dsimp only [dispersionSymbol, b]; push_cast; ring
  rw [hsplit]
  refine ⟨fun htot ↦ ?_, fun hn ↦ (hn.const_smul (d : ℂ)).add hbg⟩
  have hdn : MemLp (fun p : E ↦ (d : ℂ) * ((‖p‖ ^ 2 : ℂ) * g p)) 2 volume :=
    (htot.sub hbg).ae_eq (.of_forall fun p ↦ by dsimp only [Pi.sub_apply]; ring)
  exact (hdn.const_smul ((d : ℂ)⁻¹)).ae_eq (.of_forall fun p ↦ by
    have hdℂ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    dsimp only [Pi.smul_apply]
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hdℂ, one_mul])

end DomainCompatibility

/-! ### Unitary Diagonalization, Self-Adjointness, Quadratic Form, and Spectrum -/

section SpectralTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unitary Fourier Diagonalization**: for `d > 0` and an even integrable kernel `φ : E → ℝ`,
conjugating `integroDiffPMap E d β γ φ hφ` by `Lp.bochnerPlancherelEquiv E ℂ` yields the maximal
real multiplication operator `mulRealLp volume (dispersionSymbol E d β γ φ)`. -/
theorem unitaryConj_bochnerPlancherel_integroDiffPMap {d β γ : ℝ} (hd : 0 < d) {φ : E → ℝ}
    (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x) :
    LinearPMap.unitaryConj (Lp.bochnerPlancherelEquiv E ℂ) (integroDiffPMap E d β γ φ hφ) =
      mulRealLp (volume : Measure E) (dispersionSymbol E d β γ φ) := by
  let U := Lp.bochnerPlancherelEquiv E ℂ
  apply LinearPMap.ext
  · ext g
    rw [LinearPMap.mem_unitaryConj_domain_iff, integroDiffPMap_domain_eq,
      ← bochnerPlancherel_mem_mulRealLpDomain_dispersionSymbol_iff hd hφ,
      LinearIsometryEquiv.apply_symm_apply, mulRealLp_domain_eq]
  · intro g hg₁ hg₂
    let ψ : sobolevH2 E := ⟨U.symm g, LinearPMap.mem_unitaryConj_domain_iff.mp hg₁⟩
    have hψ_eq : U (ψ : Lp ℂ 2 volume) = g := U.apply_symm_apply g
    rw [LinearPMap.unitaryConj_apply]
    apply Lp.ext
    filter_upwards [bochnerPlancherel_integroDiffPMap hφ ψ,
      coeFn_mulRealLp_apply volume (dispersionSymbol E d β γ φ) ⟨g, hg₂⟩] with p hp hmul
    change (U (integroDiffPMap E d β γ φ hφ ψ)) p =
      (mulRealLp volume (dispersionSymbol E d β γ φ) ⟨g, hg₂⟩) p
    rw [hp, hmul, hψ_eq, complexDispersionSymbol_eq_ofReal_dispersionSymbol_of_even h_even p]

/-- **Self-Adjointness**: for `d > 0` and an even integrable kernel `φ : E → ℝ`,
`integroDiffPMap E d β γ φ hφ` is self-adjoint on `L²(E; ℂ)`. -/
theorem isSelfAdjoint_integroDiffPMap {d β γ : ℝ} (hd : 0 < d) {φ : E → ℝ}
    (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x) :
    IsSelfAdjoint (integroDiffPMap E d β γ φ hφ) := by
  let U := Lp.bochnerPlancherelEquiv E ℂ
  have hconj := unitaryConj_bochnerPlancherel_integroDiffPMap (β := β) (γ := γ) hd hφ h_even
  have hmul_sa : IsSelfAdjoint (mulRealLp (volume : Measure E) (dispersionSymbol E d β γ φ)) :=
    isSelfAdjoint_mulRealLp volume _ (continuous_dispersionSymbol hφ).aemeasurable
  rw [← hconj] at hmul_sa
  have hsymm := LinearPMap.isSelfAdjoint_unitaryConj (U := U.symm) hmul_sa
  rwa [LinearPMap.unitaryConj_symm_unitaryConj] at hsymm

/-- **Plancherel Quadratic Form Identity**: for `d > 0`, an even integrable kernel `φ : E → ℝ`,
and `ψ ∈ sobolevH2 E`, `⟪integroDiffPMap E d β γ φ hφ ψ, ψ⟫_ℂ` equals
`∫ p, (dispersionSymbol E d β γ φ p : ℂ) * ‖(Lp.bochnerPlancherelEquiv E ℂ ψ) p‖ ^ 2`. -/
theorem inner_integroDiffPMap_eq_integral {d β γ : ℝ} (hd : 0 < d) {φ : E → ℝ}
    (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x) (ψ : sobolevH2 E) :
    ⟪integroDiffPMap E d β γ φ hφ ψ, (ψ : Lp ℂ 2 volume)⟫_ℂ =
      ∫ p : E, (dispersionSymbol E d β γ φ p : ℂ) *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p‖ ^ 2 := by
  let U := Lp.bochnerPlancherelEquiv E ℂ
  have hg_mem : U (ψ : Lp ℂ 2 volume) ∈
      (mulRealLp (volume : Measure E) (dispersionSymbol E d β γ φ)).domain := by
    rw [mulRealLp_domain_eq, bochnerPlancherel_mem_mulRealLpDomain_dispersionSymbol_iff hd hφ]
    exact ψ.2
  have hconj := unitaryConj_bochnerPlancherel_integroDiffPMap (β := β) (γ := γ) hd hφ h_even
  have happ : U (integroDiffPMap E d β γ φ hφ ψ) =
      mulRealLp volume (dispersionSymbol E d β γ φ) ⟨U (ψ : Lp ℂ 2 volume), hg_mem⟩ := by
    have h1 := LinearPMap.unitaryConj_apply_map U (integroDiffPMap E d β γ φ hφ) ψ
    have h2 := (LinearPMap.ext_iff.mp hconj).2
    exact h1.symm.trans (@h2 (U (ψ : Lp ℂ 2 volume))
      (LinearPMap.map_mem_unitaryConj_domain U (integroDiffPMap E d β γ φ hφ) ψ) hg_mem)
  calc ⟪integroDiffPMap E d β γ φ hφ ψ, (ψ : Lp ℂ 2 volume)⟫_ℂ
      = ⟪U (integroDiffPMap E d β γ φ hφ ψ), U (ψ : Lp ℂ 2 volume)⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪mulRealLp volume (dispersionSymbol E d β γ φ) ⟨U (ψ : Lp ℂ 2 volume), hg_mem⟩,
          U (ψ : Lp ℂ 2 volume)⟫_ℂ := by rw [happ]
    _ = ∫ p : E, (dispersionSymbol E d β γ φ p : ℂ) * ‖(U (ψ : Lp ℂ 2 volume)) p‖ ^ 2 := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_mulRealLp_apply volume (dispersionSymbol E d β γ φ)
          ⟨U (ψ : Lp ℂ 2 volume), hg_mem⟩] with p hp
        rw [hp, RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_left_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real part of the Plancherel quadratic form for `integroDiffPMap E d β γ φ hφ`. -/
theorem re_inner_integroDiffPMap_eq_integral {d β γ : ℝ} (hd : 0 < d) {φ : E → ℝ}
    (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x) (ψ : sobolevH2 E) :
    (⟪integroDiffPMap E d β γ φ hφ ψ, (ψ : Lp ℂ 2 volume)⟫_ℂ).re =
      ∫ p : E, dispersionSymbol E d β γ φ p *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p‖ ^ 2 := by
  have heq : (fun p : E ↦ (dispersionSymbol E d β γ φ p : ℂ) *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p‖ ^ 2) =
      fun p : E ↦ ((dispersionSymbol E d β γ φ p *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p‖ ^ 2 : ℝ) : ℂ) := by
    ext p; push_cast; ring
  rw [inner_integroDiffPMap_eq_integral hd hφ h_even ψ, heq, integral_complex_ofReal,
    Complex.ofReal_re]

/-- Closure-of-range spectrum formula valid for all finite dimensions `dim E ≥ 0`:
`(integroDiffPMap E d β γ φ hφ).spectrum =
Complex.ofReal '' closure (Set.range (dispersionSymbol E d β γ φ))`. -/
theorem spectrum_integroDiffPMap_eq_ofReal_closure_range {d β γ : ℝ} (hd : 0 < d) {φ : E → ℝ}
    (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x) :
    (integroDiffPMap E d β γ φ hφ).spectrum =
      Complex.ofReal '' closure (Set.range (dispersionSymbol E d β γ φ)) := by
  have hconj := unitaryConj_bochnerPlancherel_integroDiffPMap (β := β) (γ := γ) hd hφ h_even
  have hspec := congrArg LinearPMap.spectrum hconj
  rw [LinearPMap.spectrum_unitaryConj,
    spectrum_mulRealLp_eq_ofReal_essentialRange volume _
      (continuous_dispersionSymbol hφ).aemeasurable,
    essentialRange_eq_closure_image_of_continuousOn volume isOpen_univ (by simp)
      (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne')
      (continuous_dispersionSymbol hφ).continuousOn,
    Set.image_univ] at hspec
  exact hspec

private lemma dispersionSymbol_lower_bound {d β γ : ℝ} {φ : E → ℝ}
    (_hφ : Integrable φ volume) (p : E) :
    d * ‖p‖ ^ 2 - (|β| + |γ| * ∫ x, ‖φ x‖) ≤ dispersionSymbol E d β γ φ p := by
  have hbf_le : |(bochnerFourier (fun x ↦ (φ x : ℂ)) p).re| ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x, ‖φ x‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [bochnerFourier_def, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only
    rw [smul_eq_mul, norm_mul, show -(⟪x, p⟫_ℝ : ℂ) * Complex.I =
      ((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hpow_pos : 0 < (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by positivity
  have hpow_mul : (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x, ‖φ x‖) = ∫ x, ‖φ x‖ := by
    rw [← mul_assoc, ← Real.rpow_add (by positivity),
      show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  have hterm : |γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re| ≤ |γ| * ∫ x, ‖φ x‖ := by
    calc |γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re|
        = |γ| * ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            |(bochnerFourier (fun x ↦ (φ x : ℂ)) p).re|) := by
          rw [abs_mul, abs_mul, abs_of_pos hpow_pos, mul_assoc]
      _ ≤ |γ| * ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x, ‖φ x‖)) := by gcongr
      _ = |γ| * ∫ x, ‖φ x‖ := by rw [hpow_mul]
  dsimp only [dispersionSymbol]
  linarith [neg_abs_le β, neg_abs_le (γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re)]

/-- For `d > 0` and an integrable kernel `φ : E → ℝ`, the continuous coercive dispersion symbol
attains its global minimum on `E`. -/
theorem exists_isMinOn_dispersionSymbol {d β γ : ℝ} (hd : 0 < d) {φ : E → ℝ}
    (hφ : Integrable φ volume) :
    ∃ p₀ : E, IsMinOn (dispersionSymbol E d β γ φ) Set.univ p₀ := by
  let M : ℝ := |β| + |γ| * ∫ x, ‖φ x‖
  let R : ℝ := Real.sqrt ((|dispersionSymbol E d β γ φ 0| + M + 1) / d)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (|dispersionSymbol E d β γ φ 0| + M + 1) / d :=
    Real.sq_sqrt (by positivity)
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨p₀, _, hp₀_min⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn hne
    (continuous_dispersionSymbol hφ).continuousOn
  refine ⟨p₀, fun p _ ↦ ?_⟩
  by_cases hp : p ∈ Metric.closedBall (0 : E) R
  · exact hp₀_min hp
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hp
    have h0_le : dispersionSymbol E d β γ φ p₀ ≤ dispersionSymbol E d β γ φ 0 :=
      hp₀_min (Metric.mem_closedBall_self hR_nonneg)
    have hlow : d * ‖p‖ ^ 2 - M ≤ dispersionSymbol E d β γ φ p :=
      dispersionSymbol_lower_bound (d := d) (β := β) (γ := γ) hφ p
    have hp_sq : R ^ 2 < ‖p‖ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hR_nonneg, abs_norm])
    have hd_mul : |dispersionSymbol E d β γ φ 0| + M + 1 < d * ‖p‖ ^ 2 := by
      have hm := mul_lt_mul_of_pos_left hp_sq hd
      have hd_ne : d ≠ 0 := hd.ne'
      rwa [hR_sq, mul_div_cancel₀ _ hd_ne] at hm
    calc dispersionSymbol E d β γ φ p₀
        ≤ dispersionSymbol E d β γ φ 0 := h0_le
      _ ≤ |dispersionSymbol E d β γ φ 0| := le_abs_self _
      _ ≤ d * ‖p‖ ^ 2 - M := by linarith
      _ ≤ dispersionSymbol E d β γ φ p := hlow

/-- When `1 ≤ Module.finrank ℝ E` and `d > 0`, the range of `dispersionSymbol E d β γ φ` is the
closed half-line `Set.Ici (dispersionSymbol E d β γ φ p₀)` at any global minimizer `p₀`. -/
theorem range_dispersionSymbol_eq_Ici {d β γ : ℝ} (hdim : 0 < Module.finrank ℝ E) (hd : 0 < d)
    {φ : E → ℝ} (hφ : Integrable φ volume) {p₀ : E}
    (hp₀ : IsMinOn (dispersionSymbol E d β γ φ) Set.univ p₀) :
    Set.range (dispersionSymbol E d β γ φ) = Set.Ici (dispersionSymbol E d β γ φ p₀) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact hp₀ (Set.mem_univ p)
  · intro y hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact ⟨p₀, rfl⟩
    · obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
      let e : E := ‖v‖⁻¹ • v
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      let M : ℝ := |β| + |γ| * ∫ x, ‖φ x‖
      let T : ℝ := ‖p₀‖ + Real.sqrt ((|y| + M + 1) / d) + 1
      have hT_pos : 0 < T := by positivity
      have hnorm_ge : Real.sqrt ((|y| + M + 1) / d) ≤ ‖p₀ + T • e‖ := by
        have htri : T - ‖p₀‖ ≤ ‖p₀ + T • e‖ := by
          have h1 := norm_sub_norm_le (T • e) (-p₀)
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_of_nonneg hT_pos.le,
            he_norm, mul_one] at h1
          exact h1
        dsimp only [T] at htri
        linarith
      have hT_val : y ≤ dispersionSymbol E d β γ φ (p₀ + T • e) := by
        have hsq : (|y| + M + 1) / d ≤ ‖p₀ + T • e‖ ^ 2 := by
          nlinarith [Real.sqrt_nonneg ((|y| + M + 1) / d),
            Real.sq_sqrt (by positivity : 0 ≤ (|y| + M + 1) / d)]
        have hd_mul : |y| + M + 1 ≤ d * ‖p₀ + T • e‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hsq hd.le
          have hd_ne : d ≠ 0 := hd.ne'
          rwa [mul_div_cancel₀ _ hd_ne] at hm
        have hlow : d * ‖p₀ + T • e‖ ^ 2 - M ≤ dispersionSymbol E d β γ φ (p₀ + T • e) :=
          dispersionSymbol_lower_bound (d := d) (β := β) (γ := γ) hφ (p₀ + T • e)
        linarith [le_abs_self y]
      have hcont : ContinuousOn (fun t : ℝ ↦ dispersionSymbol E d β γ φ (p₀ + t • e))
          (Set.Icc 0 T) :=
        ((continuous_dispersionSymbol hφ).comp (continuous_const.add
          (continuous_id.smul continuous_const))).continuousOn
      have hmem_ivt : y ∈ Set.Icc (dispersionSymbol E d β γ φ (p₀ + (0 : ℝ) • e))
          (dispersionSymbol E d β γ φ (p₀ + T • e)) := by
        rw [zero_smul, add_zero]
        exact ⟨hlt.le, hT_val⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc hT_pos.le hcont hmem_ivt
      exact ⟨p₀ + t • e, ht⟩

/-- **Exact Spectral Formula for `dim E ≥ 1`**: when `0 < Module.finrank ℝ E`, `d > 0`, and
`φ : E → ℝ` is integrable and even, the spectrum of `integroDiffPMap E d β γ φ hφ` equals the real
embedding of `Set.range (dispersionSymbol E d β γ φ)`. -/
theorem spectrum_integroDiffPMap_eq_ofReal_range {d β γ : ℝ} (hdim : 0 < Module.finrank ℝ E)
    (hd : 0 < d) {φ : E → ℝ} (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x) :
    (integroDiffPMap E d β γ φ hφ).spectrum =
      Complex.ofReal '' Set.range (dispersionSymbol E d β γ φ) := by
  obtain ⟨p₀, hp₀⟩ := exists_isMinOn_dispersionSymbol hd hφ
  rw [spectrum_integroDiffPMap_eq_ofReal_closure_range hd hφ h_even,
    range_dispersionSymbol_eq_Ici hdim hd hφ hp₀, isClosed_Ici.closure_eq]

end SpectralTheory

/-! ### Sharp Fourier-Symbol Criteria and Trial-Function Instability -/

section StabilityCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `dispersionSymbol E d β γ φ p ≥ 0` for all `p : E`, then `integroDiffPMap E d β γ φ hφ` is
right-half-plane spectrally stable. -/
theorem isRightHalfPlaneSpectrallyStable_integroDiffPMap_of_forall_nonneg {d β γ : ℝ} (hd : 0 < d)
    {φ : E → ℝ} (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x)
    (hnn : ∀ p : E, 0 ≤ dispersionSymbol E d β γ φ p) :
    IsRightHalfPlaneSpectrallyStable (integroDiffPMap E d β γ φ hφ) := by
  rw [isRightHalfPlaneSpectrallyStable_iff,
    spectrum_integroDiffPMap_eq_ofReal_closure_range hd hφ h_even]
  rintro _ ⟨r, hr, rfl⟩
  rw [Complex.ofReal_re]
  exact isClosed_Ici.closure_subset_iff.mpr (by rintro _ ⟨p, rfl⟩; exact hnn p) hr

/-- **Fourier-Positivity Spectral Stability Criterion**: if `0 ≤ β`, `0 ≤ γ`, and
`0 ≤ (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re` for almost every `p : E`, then
`integroDiffPMap E d β γ φ hφ` is right-half-plane spectrally stable. -/
theorem isRightHalfPlaneSpectrallyStable_integroDiffPMap_of_ae_re_bochnerFourier_nonneg
    {d β γ : ℝ} (hd : 0 < d) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {φ : E → ℝ} (hφ : Integrable φ volume)
    (h_even : ∀ x, φ (-x) = φ x)
    (hpos : ∀ᵐ p ∂(volume : Measure E), 0 ≤ (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re) :
    IsRightHalfPlaneSpectrallyStable (integroDiffPMap E d β γ φ hφ) := by
  refine isRightHalfPlaneSpectrallyStable_integroDiffPMap_of_forall_nonneg hd hφ h_even fun p ↦ ?_
  have hcont : Continuous fun q : E ↦ (bochnerFourier (fun x ↦ (φ x : ℂ)) q).re :=
    Complex.continuous_re.comp (Integrable.continuous_bochnerFourier hφ.ofReal)
  have hpt : 0 ≤ (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re := by
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {q : E | (bochnerFourier (fun x ↦ (φ x : ℂ)) q).re < 0} :=
      isOpen_lt hcont continuous_const
    have hvol_pos := hopen.measure_pos volume ⟨p, hlt⟩
    have hvol_zero : volume {q : E | (bochnerFourier (fun x ↦ (φ x : ℂ)) q).re < 0} = 0 := by
      rw [ae_iff] at hpos
      simpa [not_le] using hpos
    exact hvol_pos.ne' hvol_zero
  dsimp only [dispersionSymbol]
  have h1 : 0 ≤ d * ‖p‖ ^ 2 := by positivity
  have h2 : 0 ≤ γ * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re := by positivity
  linarith

private lemma schwartz_fourier_smul_fourierInv_apply (c : ℝ) (f : 𝓢(E, ℂ)) (x : E) :
    (𝓕 (c • 𝓕⁻ f)) x = (c : ℂ) * f x := by
  have hinv : 𝓕 (𝓕⁻ (f : E → ℂ)) = (f : E → ℂ) :=
    f.continuous.fourier_fourierInv_eq f.integrable (𝓕 f).integrable
  have hmap : 𝓕 (c • 𝓕⁻ f) = c • 𝓕 (𝓕⁻ f) := by
    simp
  rw [hmap, smul_apply, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hinv]
  simp only [Complex.real_smul]

/-- **Schwartz Trial-Function Negativity**: if `Ω : Set E` is nonempty and open and
`dispersionSymbol E d β γ φ p < 0` for all `p ∈ Ω`, then there exists a nonzero Schwartz function
`ψ : 𝓢(E, ℂ)` with `ψ.toLp 2 volume ∈ sobolevH2 E` and
`(⟪integroDiffPMap E d β γ φ hφ ⟨ψ.toLp 2 volume, hψ⟩, ψ.toLp 2 volume⟫_ℂ).re < 0`. -/
theorem exists_schwartz_re_inner_neg_of_neg_on_open {d β γ : ℝ} (hd : 0 < d) {φ : E → ℝ}
    (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hneg : ∀ p ∈ Ω, dispersionSymbol E d β γ φ p < 0) :
    ∃ (ψ : 𝓢(E, ℂ)) (hψ : ψ.toLp 2 (volume : Measure E) ∈ sobolevH2 E),
      ψ ≠ 0 ∧
        (⟪integroDiffPMap E d β γ φ hφ ⟨ψ.toLp 2 (volume : Measure E), hψ⟩,
          ψ.toLp 2 (volume : Measure E)⟫_ℂ).re < 0 := by
  obtain ⟨p₀, hp₀⟩ := hΩ_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ_open.mem_nhds hp₀)
  let b : ContDiffBump p₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal ∘ (b : E → ℝ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let χ : 𝓢(E, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap hb_cd
  let smulEquiv : E ≃L[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E (2 * Real.pi)
      (by positivity : (2 * Real.pi : ℝ) ≠ 0)).toContinuousLinearEquiv
  let χScaled : 𝓢(E, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ smulEquiv
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • χ)
  let ψ : 𝓢(E, ℂ) := 𝓕⁻ χScaled
  have hbf_ψ : Lp.bochnerPlancherelEquiv E ℂ (ψ.toLp 2 (volume : Measure E)) =
      χ.toLp 2 (volume : Measure E) := by
    have hc : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    have hfour_ψ : 𝓕 (ψ.toLp 2 (volume : Measure E)) = χScaled.toLp 2 (volume : Measure E) := by
      rw [SchwartzMap.toLp_fourier_eq]
      congr 1
      ext x
      have h1 : (𝓕 ((1 : ℝ) • 𝓕⁻ χScaled)) x = (1 : ℂ) * χScaled x :=
        schwartz_fourier_smul_fourierInv_apply (1 : ℝ) χScaled x
      simpa only [one_smul, Complex.ofReal_one, one_mul] using h1
    rw [LinearIsometryEquiv.congr_fun (Lp.bochnerPlancherelEquiv_def (E := E) (H := ℂ))
        (ψ.toLp 2 volume), LinearIsometryEquiv.trans_apply]
    change (Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ _) (𝓕 (ψ.toLp 2 volume)) = _
    rw [hfour_ψ]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc
        (χScaled.toLp 2 volume),
      (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp
        (χScaled.coeFn_toLp 2 volume),
      χ.coeFn_toLp 2 volume] with p h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]
    dsimp only [χScaled, smulEquiv]
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    dsimp only [Function.comp_apply]
    change |(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) •
      ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) • χ) ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • p)) =
      χ p
    rw [smul_smul, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul, smul_apply,
      abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    simp only [Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -((Module.finrank ℝ E : ℝ) / 2) + (Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hχ_p₀ : χ p₀ = 1 := by
    dsimp only [χ]
    rw [HasCompactSupport.toSchwartzMap_toFun]
    simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le)]
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hlp0 : χ.toLp 2 (volume : Measure E) = 0 := by
      have hψ0 : ψ.toLp 2 (volume : Measure E) = 0 := by
        rw [h0]
        refine Lp.ext ?_
        filter_upwards [SchwartzMap.coeFn_toLp (0 : 𝓢(E, ℂ)) 2 volume,
          Lp.coeFn_zero ℂ 2 volume] with p hp1 hp2
        rw [hp1, hp2]; rfl
      rw [← hbf_ψ, hψ0, map_zero]
    have hae0 : (χ : E → ℂ) =ᵐ[volume] 0 :=
      (χ.coeFn_toLp 2 volume).symm.trans ((Lp.ext_iff.mp hlp0).trans (Lp.coeFn_zero ℂ 2 volume))
    have hpt0 := congrFun ((Continuous.ae_eq_iff_eq volume χ.continuous continuous_zero).mp hae0) p₀
    rw [hχ_p₀, Pi.zero_apply] at hpt0
    exact one_ne_zero hpt0
  refine ⟨ψ, schwartz_mem_sobolevH2 ψ, hψ_ne, ?_⟩
  let ψH2 : sobolevH2 E := ⟨ψ.toLp 2 (volume : Measure E), schwartz_mem_sobolevH2 ψ⟩
  have hre_inner := re_inner_integroDiffPMap_eq_integral (d := d) (β := β) (γ := γ) hd hφ h_even ψH2
  change (⟪integroDiffPMap E d β γ φ hφ ψH2, (ψH2 : Lp ℂ 2 volume)⟫_ℂ).re < 0
  rw [hre_inner, hbf_ψ]
  have hint_eq : (∫ p : E, dispersionSymbol E d β γ φ p * ‖(χ.toLp 2 volume) p‖ ^ 2) =
      ∫ p : E, dispersionSymbol E d β γ φ p * ‖χ p‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [χ.coeFn_toLp 2 volume] with p hp; rw [hp]
  rw [hint_eq]
  have hint_pos : 0 < ∫ p : E, (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2 := by
    have hnn : ∀ p : E, 0 ≤ (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2 := fun p ↦ by
      by_cases hp_ball : p ∈ Metric.closedBall p₀ r
      · exact mul_nonneg (neg_nonneg.mpr (hneg p (hr_sub hp_ball)).le) (sq_nonneg _)
      · have hbp0 : b p = 0 := Function.notMem_support.mp (by
          rw [b.support_eq]; exact fun h ↦ hp_ball (Metric.ball_subset_closedBall h))
        have hχ0 : χ p = 0 := by
          dsimp only [χ]
          rw [HasCompactSupport.toSchwartzMap_toFun]
          simp [hbp0]
        simp [hχ0]
    have hint_g : Integrable (fun p : E ↦ (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2) volume := by
      have hcont_g : Continuous fun p : E ↦ (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2 := by
        have hd_cont := continuous_dispersionSymbol (d := d) (β := β) (γ := γ) hφ
        have hc := χ.continuous
        fun_prop
      have hsupp_g :
          HasCompactSupport (fun p : E ↦ (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport fun p hp ↦ ?_
        by_cases hbp0 : b p = 0
        · have hχ0 : χ p = 0 := by
            dsimp only [χ]; rw [HasCompactSupport.toSchwartzMap_toFun]; simp [hbp0]
          simp [Function.mem_support, hχ0] at hp
        · exact subset_tsupport _ (Function.mem_support.mpr hbp0)
      exact hcont_g.integrable_of_hasCompactSupport hsupp_g
    have hball_pos : 0 < (volume (Metric.ball p₀ (r / 2))).toReal :=
      ENNReal.toReal_pos
        (isOpen_ball.measure_pos volume ⟨p₀, Metric.mem_ball_self (half_pos hr_pos)⟩).ne'
        measure_ball_lt_top.ne
    have hlow : ∀ p ∈ Metric.ball p₀ (r / 2),
        (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2 = -dispersionSymbol E d β γ φ p := fun p hp ↦ by
      have hχ1 : χ p = 1 := by
        dsimp only [χ]
        rw [HasCompactSupport.toSchwartzMap_toFun]
        simp [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)]
      simp [hχ1]
    obtain ⟨p₁, hp₁_mem, hp₁_min⟩ :=
      (isCompact_closedBall p₀ (r / 2)).exists_isMinOn
        ⟨p₀, Metric.mem_closedBall_self (half_pos hr_pos).le⟩
        (continuous_dispersionSymbol (d := d) (β := β) (γ := γ) hφ).neg.continuousOn
    have hm_pos : 0 < -dispersionSymbol E d β γ φ p₁ :=
      neg_pos.mpr (hneg p₁ (hr_sub (Metric.closedBall_subset_closedBall (half_le_self hr_pos.le)
        hp₁_mem)))
    have hset_pos :
        0 < ∫ p in Metric.ball p₀ (r / 2), (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2 := by
      calc (0 : ℝ) < (volume (Metric.ball p₀ (r / 2))).toReal * (-dispersionSymbol E d β γ φ p₁) :=
            mul_pos hball_pos hm_pos
        _ = ∫ _ in Metric.ball p₀ (r / 2), -dispersionSymbol E d β γ φ p₁ := by simp [Measure.real]
        _ ≤ ∫ p in Metric.ball p₀ (r / 2), (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              hint_g.integrableOn measurableSet_ball fun p hp ↦ ?_
            rw [hlow p hp]
            exact isMinOn_iff.mp hp₁_min p (Metric.ball_subset_closedBall hp)
    exact hset_pos.trans_le (setIntegral_le_integral hint_g (.of_forall hnn))
  have hneg_eq : (∫ p : E, dispersionSymbol E d β γ φ p * ‖χ p‖ ^ 2) =
      -(∫ p : E, (-dispersionSymbol E d β γ φ p) * ‖χ p‖ ^ 2) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun p ↦ by ring)
  linarith

/-- **Pointwise Negativity Spectral Instability Criterion**: when `1 ≤ Module.finrank ℝ E`, `d > 0`,
and `φ : E → ℝ` is integrable and even, if `dispersionSymbol E d β γ φ p₀ < 0` at some `p₀ : E`,
then `integroDiffPMap E d β γ φ hφ` is right-half-plane spectrally unstable. -/
theorem isRightHalfPlaneSpectrallyUnstable_integroDiffPMap_of_exists_neg {d β γ : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hd : 0 < d) {φ : E → ℝ} (hφ : Integrable φ volume)
    (h_even : ∀ x, φ (-x) = φ x) (hneg : ∃ p₀ : E, dispersionSymbol E d β γ φ p₀ < 0) :
    IsRightHalfPlaneSpectrallyUnstable (integroDiffPMap E d β γ φ hφ) := by
  obtain ⟨p₀, hp₀⟩ := hneg
  rw [isRightHalfPlaneSpectrallyUnstable_iff]
  refine ⟨(dispersionSymbol E d β γ φ p₀ : ℂ), ?_, by rwa [Complex.ofReal_re]⟩
  rw [spectrum_integroDiffPMap_eq_ofReal_range hdim hd hφ h_even]
  exact ⟨dispersionSymbol E d β γ φ p₀, ⟨p₀, rfl⟩, rfl⟩

/-- **Exact Continuous-Symbol Stability Equivalence**: when `1 ≤ Module.finrank ℝ E`, `d > 0`, and
`φ : E → ℝ` is integrable and even, `integroDiffPMap E d β γ φ hφ` is right-half-plane spectrally
stable if and only if `dispersionSymbol E d β γ φ p ≥ 0` for all `p : E`. -/
theorem isRightHalfPlaneSpectrallyStable_integroDiffPMap_iff {d β γ : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hd : 0 < d) {φ : E → ℝ} (hφ : Integrable φ volume)
    (h_even : ∀ x, φ (-x) = φ x) :
    IsRightHalfPlaneSpectrallyStable (integroDiffPMap E d β γ φ hφ) ↔
      ∀ p : E, 0 ≤ dispersionSymbol E d β γ φ p := by
  refine ⟨fun hstab p ↦ ?_,
    isRightHalfPlaneSpectrallyStable_integroDiffPMap_of_forall_nonneg hd hφ h_even⟩
  have hmem : (dispersionSymbol E d β γ φ p : ℂ) ∈ (integroDiffPMap E d β γ φ hφ).spectrum := by
    rw [spectrum_integroDiffPMap_eq_ofReal_range hdim hd hφ h_even]
    exact ⟨dispersionSymbol E d β γ φ p, ⟨p, rfl⟩, rfl⟩
  have hre := (isRightHalfPlaneSpectrallyStable_iff _).mp hstab _ hmem
  rwa [Complex.ofReal_re] at hre

/-- **Exact Continuous-Symbol Instability Equivalence**: when `1 ≤ Module.finrank ℝ E`, `d > 0`, and
`φ : E → ℝ` is integrable and even, `integroDiffPMap E d β γ φ hφ` is right-half-plane spectrally
unstable if and only if there exists `p : E` with `dispersionSymbol E d β γ φ p < 0`. -/
theorem isRightHalfPlaneSpectrallyUnstable_integroDiffPMap_iff {d β γ : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hd : 0 < d) {φ : E → ℝ} (hφ : Integrable φ volume)
    (h_even : ∀ x, φ (-x) = φ x) :
    IsRightHalfPlaneSpectrallyUnstable (integroDiffPMap E d β γ φ hφ) ↔
      ∃ p : E, dispersionSymbol E d β γ φ p < 0 := by
  refine ⟨fun hunst ↦ ?_,
    isRightHalfPlaneSpectrallyUnstable_integroDiffPMap_of_exists_neg hdim hd hφ h_even⟩
  obtain ⟨z, hz_mem, hz_neg⟩ := (isRightHalfPlaneSpectrallyUnstable_iff _).mp hunst
  rw [spectrum_integroDiffPMap_eq_ofReal_range hdim hd hφ h_even] at hz_mem
  obtain ⟨r, ⟨p, rfl⟩, rfl⟩ := hz_mem
  rw [Complex.ofReal_re] at hz_neg
  exact ⟨p, hz_neg⟩

/-- **Nonnegative-Kernel Negative-Coupling Stability Threshold**: when `1 ≤ Module.finrank ℝ E`,
`d > 0`, `γ ≤ 0`, and `φ : E → ℝ` is nonnegative, even, and integrable,
`integroDiffPMap E d β γ φ hφ` is right-half-plane spectrally stable if and only if
`0 ≤ β + γ * ∫ x, φ x`. -/
theorem isRightHalfPlaneSpectrallyStable_integroDiffPMap_iff_of_nonneg_kernel {d β γ : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hd : 0 < d) (hγ : γ ≤ 0) {φ : E → ℝ}
    (hφ : Integrable φ volume) (h_even : ∀ x, φ (-x) = φ x) (hφ_nn : ∀ x, 0 ≤ φ x) :
    IsRightHalfPlaneSpectrallyStable (integroDiffPMap E d β γ φ hφ) ↔ 0 ≤ β + γ * ∫ x, φ x := by
  rw [isRightHalfPlaneSpectrallyStable_integroDiffPMap_iff hdim hd hφ h_even]
  have hzero : dispersionSymbol E d β γ φ 0 = β + γ * ∫ x, φ x := by
    have h0 := two_pi_rpow_mul_bochnerFourier_zero (fun x : E ↦ (φ x : ℂ))
    have h0_re := congrArg Complex.re h0
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      integral_complex_ofReal, Complex.ofReal_re] at h0_re
    dsimp only [dispersionSymbol]
    rw [norm_zero, zero_pow (by norm_num), mul_zero, zero_add, mul_assoc, h0_re]
  refine ⟨fun hall ↦ hzero ▸ hall 0, fun h0 p ↦ ?_⟩
  have hre_le : (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re ≤ ∫ x, φ x := by
    have hbf_re : (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re =
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x, Real.cos ⟪x, p⟫_ℝ * φ x := by
      rw [bochnerFourier_def, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hre_int := Complex.reCLM.integral_comp_comm
        (Integrable.mono (g := fun x : E ↦ (φ x : ℂ))
          (f := fun x : E ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (φ x : ℂ))
          hφ.ofReal
          ((by fun_prop : Continuous fun x : E ↦
              Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.mul
            hφ.ofReal.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [norm_mul, show -(⟪x, p⟫_ℝ : ℂ) * Complex.I =
              ((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]))
      rw [Complex.reCLM_apply] at hre_int
      simp only [smul_eq_mul]
      rw [← hre_int]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, show -(⟪x, p⟫_ℝ : ℂ) * Complex.I =
        ((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.mul_re,
        Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.cos_neg, add_zero]
    rw [hbf_re, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
    have hcos_int : Integrable (fun x : E ↦ Real.cos ⟪x, p⟫_ℝ * φ x) volume :=
      Integrable.mono' (g := fun x : E ↦ ‖φ x‖)
        (f := fun x : E ↦ Real.cos ⟪x, p⟫_ℝ * φ x)
        hφ.norm
        ((by fun_prop : Continuous fun x : E ↦ Real.cos ⟪x, p⟫_ℝ).aestronglyMeasurable.mul
          hφ.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
    refine integral_mono hcos_int hφ fun x ↦ ?_
    nlinarith [Real.cos_le_one ⟪x, p⟫_ℝ, hφ_nn x]
  dsimp only [dispersionSymbol]
  have hp_nn : 0 ≤ d * ‖p‖ ^ 2 := by positivity
  have hγ_ge : γ * ∫ x, φ x ≤ γ * ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (bochnerFourier (fun x ↦ (φ x : ℂ)) p).re) :=
    mul_le_mul_of_nonpos_left hre_le hγ
  linarith

end StabilityCriteria

end PaperLib.MeasureTheory
