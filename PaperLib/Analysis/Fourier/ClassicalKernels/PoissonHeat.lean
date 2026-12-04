/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import PaperLib.Analysis.UpperHalfSpaceCarleson.Defs
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.MeasureTheory.Function.Lp.Convolution

import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonSemigroup
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Classical Poisson and Heat Kernels

This module unifies the classical Poisson kernels on the unit disk and upper half-space with the
Euclidean heat kernel on `ℝ^d`, exposing canonical real-variable formulas, harmonicity and heat
equations, semigroup identities, Fourier transforms, approximate-identity convergence, and the
solution to the Dirichlet problem on the open unit disk.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FourierKernels.diskPoissonKernel`: the `2π`-periodic polar Poisson kernel
  `P_r(θ) = (1 - r^2) / (1 - 2 r cos θ + r^2)`.
* `PaperLib.FourierKernels.diskPoissonConvolution`: periodic convolution with `diskPoissonKernel`
  on `[-π, π]`.
* `PaperLib.FourierKernels.halfSpacePoissonKernel`: the upper half-space Poisson kernel on
  `ℝ^d × (0, ∞)`.
* `PaperLib.FourierKernels.euclidHeatKernel`: the Euclidean (Gauss–Weierstrass) heat kernel on
  `ℝ^d`.

## Main results

* `PaperLib.FourierKernels.diskPoissonKernel_pos`,
  `PaperLib.FourierKernels.diskPoissonKernel_bounds`,
  `PaperLib.FourierKernels.ofReal_diskPoissonKernel_eq_circlePoissonKernel`,
  `PaperLib.FourierKernels.diskPoissonKernel_hasSum`,
  `PaperLib.FourierKernels.diskPoissonKernel_eq_tsum`,
  `PaperLib.FourierKernels.intervalIntegral_diskPoissonKernel`,
  `PaperLib.FourierKernels.diskPoissonKernel_eq_complexPoissonKernel`,
  `PaperLib.FourierKernels.harmonicOnNhd_diskPoissonKernel_polar`,
  `PaperLib.FourierKernels.diskPoissonConvolution_tendstoUniformly`, and
  `PaperLib.FourierKernels.unitDisk_dirichlet_problem`: properties, Fourier series, harmonicity,
  approximate-identity convergence, and Dirichlet problem on the unit disk.
* `PaperLib.FourierKernels.halfSpacePoissonKernel_eq_measureTheory_poissonKernel`,
  `PaperLib.FourierKernels.halfSpacePoissonKernel_pos`,
  `PaperLib.FourierKernels.halfSpacePoissonKernel_scaling`,
  `PaperLib.FourierKernels.halfSpacePoissonKernel_integral_eq_one`,
  `PaperLib.FourierKernels.harmonicOnNhd_halfSpacePoissonKernel`,
  `PaperLib.FourierKernels.halfSpacePoissonKernel_semigroup`,
  `PaperLib.FourierKernels.fourier_halfSpacePoissonKernel`, and
  `PaperLib.FourierKernels.halfSpacePoissonKernel_one_apply`: upper half-space Poisson kernel
  harmonicity, semigroup law, Fourier transform, and 1D Cauchy formula.
* `PaperLib.FourierKernels.euclidHeatKernel_eq_tauCeti_heatKernel`,
  `PaperLib.FourierKernels.euclidHeatKernel_pos`,
  `PaperLib.FourierKernels.euclidHeatKernel_scaling`,
  `PaperLib.FourierKernels.contDiff_euclidHeatKernel`,
  `PaperLib.FourierKernels.euclidHeatKernel_integral_eq_one`,
  `PaperLib.FourierKernels.laplacian_euclidHeatKernel`,
  `PaperLib.FourierKernels.hasDerivAt_euclidHeatKernel`,
  `PaperLib.FourierKernels.euclidHeatKernel_chapman_kolmogorov`,
  `PaperLib.FourierKernels.fourier_euclidHeatKernel`,
  `PaperLib.FourierKernels.heatConvolution_tendstoUniformly`,
  `PaperLib.FourierKernels.heatConvolution_tendsto_lp`, and
  `PaperLib.FourierKernels.heatConvolution_tendsto_eLpNorm`: Euclidean heat kernel smoothness,
  heat equation, Chapman–Kolmogorov semigroup law, Fourier transform, and `C_b`/`L^p` convergence.

## References

* [E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean
  Spaces*][stein_weiss_1971] (1972), Princeton University Press, doi:10.1515/9781400883899,
  ISBN 9781400883899.
* [Y. Katznelson, *An Introduction to Harmonic Analysis*][katznelson_2004] (2004), Cambridge
  University Press, doi:10.1017/cbo9781139165372, ISBN 9780521838290.
* [P. L. Butzer and R. J. Nessel, *Fourier Analysis and Approximation*][butzer_nessel_1971] (1971),
  Birkhäuser, doi:10.1007/978-3-0348-7448-9, ISBN 9783034874502.
* [L. Grafakos, *Classical Fourier Analysis*][grafakos_cfa_2014] (2014), Graduate Texts in
  Mathematics, Springer, doi:10.1007/978-1-4939-1194-3, ISBN 9781493911936.

## Tags

Poisson kernel, heat kernel, Dirichlet problem, approximate identity, Fourier transform
-/

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal FourierTransform Convolution

namespace PaperLib.FourierKernels

public section

/-! ### 1. Disk Poisson Kernel -/

/-- The classical **Poisson kernel on the unit disk** in polar coordinates:
`P_r(θ) = (1 - r^2) / (1 - 2 r cos θ + r^2)`. -/
noncomputable def diskPoissonKernel (r θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

/-- Definitional formula for `PaperLib.FourierKernels.diskPoissonKernel`. -/
theorem diskPoissonKernel_def (r θ : ℝ) :
    diskPoissonKernel r θ = (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := by rfl

/-- At radius `r = 0`, the disk Poisson kernel is identically `1`. -/
@[simp, grind =] theorem diskPoissonKernel_zero_left (θ : ℝ) :
    diskPoissonKernel 0 θ = 1 := by
  simp [diskPoissonKernel]

/-- Evenness of the disk Poisson kernel: `P_r(-θ) = P_r(θ)`. -/
@[simp, grind =] theorem diskPoissonKernel_neg (r θ : ℝ) :
    diskPoissonKernel r (-θ) = diskPoissonKernel r θ := by
  simp [diskPoissonKernel, Real.cos_neg]

/-- `2π`-periodicity of the disk Poisson kernel in the angular variable. -/
@[simp, grind =] theorem diskPoissonKernel_periodic (r θ : ℝ) :
    diskPoissonKernel r (θ + 2 * Real.pi) = diskPoissonKernel r θ := by
  simp [diskPoissonKernel, Real.cos_add_two_pi]

/-- Value of the disk Poisson kernel at `θ = 0` when `r ≠ 1`. -/
theorem diskPoissonKernel_zero_right {r : ℝ} (hr : r ≠ 1) :
    diskPoissonKernel r 0 = (1 + r) / (1 - r) := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [diskPoissonKernel_def, Real.cos_zero]
  have hden : 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 := by ring
  rw [hden]
  field_simp [h1]
  ring

private theorem diskPoissonKernel_denom_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have hcos : r * Real.cos θ ≤ |r| := by
    calc r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
      _ = |r| * |Real.cos θ| := abs_mul _ _
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)
      _ = |r| := mul_one _
  have h1 : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  nlinarith [sq_abs r]

/-- Strict positivity of the disk Poisson kernel for `|r| < 1`. -/
theorem diskPoissonKernel_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < diskPoissonKernel r θ := by
  rw [diskPoissonKernel_def]
  have hnum : 0 < 1 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  exact div_pos hnum (diskPoissonKernel_denom_pos hr θ)

/-- Classical Harnack bounds `(1 - r) / (1 + r) ≤ P_r(θ) ≤ (1 + r) / (1 - r)` for `0 ≤ r < 1`. -/
theorem diskPoissonKernel_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (1 - r) / (1 + r) ≤ diskPoissonKernel r θ ∧ diskPoissonKernel r θ ≤ (1 + r) / (1 - r) := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hadd : 0 < 1 + r := by linarith
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hden_lo : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith
  have hden_hi : 1 - 2 * r * Real.cos θ + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hsub) hden_lo
  rw [diskPoissonKernel_def]
  constructor
  · rw [div_le_div_iff₀ hadd hden_pos]
    nlinarith
  · rw [div_le_div_iff₀ hden_pos hsub]
    nlinarith

/-- Continuity of `θ ↦ diskPoissonKernel r θ` for `|r| < 1`. -/
@[fun_prop]
theorem continuous_diskPoissonKernel {r : ℝ} (hr : |r| < 1) :
    Continuous (diskPoissonKernel r) := by
  have hfun : diskPoissonKernel r =
      fun θ ↦ (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := funext (diskPoissonKernel_def r)
  rw [hfun]
  exact continuous_const.div
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const)
    fun θ ↦ ne_of_gt (diskPoissonKernel_denom_pos hr θ)

/-- Bridge between `PaperLib.FourierKernels.diskPoissonKernel` and `AddCircle.circlePoissonKernel`
of period `2π`. -/
theorem ofReal_diskPoissonKernel_eq_circlePoissonKernel {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    (diskPoissonKernel r θ : ℂ) =
      AddCircle.circlePoissonKernel (T := 2 * Real.pi) r (θ : AddCircle (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [AddCircle.circlePoissonKernel_coe_eq hr θ, diskPoissonKernel_def]
  have h2pi : 2 * Real.pi ≠ 0 := ne_of_gt Real.two_pi_pos
  have harg : 2 * Real.pi * θ / (2 * Real.pi) = θ := mul_div_cancel_left₀ θ h2pi
  rw [harg]

/-- Fourier series representation `∑_{k ∈ ℤ} r^{|k|} e^{i k θ} = P_r(θ)` in `HasSum` form. -/
theorem diskPoissonKernel_hasSum {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasSum
      (fun k : ℤ ↦ ((r ^ k.natAbs : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
      (diskPoissonKernel r θ : ℂ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfourier : ∀ k : ℤ,
      fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := fun k ↦ by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [h2pi]
  have hsum := (AddCircle.summable_circlePoissonKernel_term (T := 2 * Real.pi) hr
    (θ : AddCircle (2 * Real.pi))).hasSum
  rw [← AddCircle.circlePoissonKernel_of_abs_lt_one hr,
    ← ofReal_diskPoissonKernel_eq_circlePoissonKernel hr] at hsum
  simpa only [hfourier] using hsum

/-- Fourier series evaluation `(diskPoissonKernel r θ : ℂ) = ∑' k : ℤ, r^{|k|} e^{i k θ}`. -/
theorem diskPoissonKernel_eq_tsum {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    (diskPoissonKernel r θ : ℂ) =
      ∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) :=
  (diskPoissonKernel_hasSum hr θ).tsum_eq.symm

/-- Normalization `(2π)⁻¹ ∫_{-π}^{π} P_r(θ) dθ = 1` for `|r| < 1`. -/
theorem intervalIntegral_diskPoissonKernel {r : ℝ} (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, diskPoissonKernel r θ = 1 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcirc := AddCircle.integral_circlePoissonKernel (T := 2 * Real.pi) hr
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)] at hcirc
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hend] at hcirc
  have hcongr :
      ∫ θ in (-Real.pi)..Real.pi,
        AddCircle.circlePoissonKernel (T := 2 * Real.pi) r (θ : AddCircle (2 * Real.pi)) =
      ∫ θ in (-Real.pi)..Real.pi, (diskPoissonKernel r θ : ℂ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    exact (ofReal_diskPoissonKernel_eq_circlePoissonKernel hr θ).symm
  rw [hcongr, intervalIntegral.integral_ofReal] at hcirc
  have hre := congr_arg Complex.re hcirc
  simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.one_re] using hre

/-- Agreement of the polar disk Poisson kernel `P_r(θ - φ)` with Mathlib's complex Poisson kernel
`poissonKernel 0 (r e^{iθ}) (e^{iφ})`. -/
theorem diskPoissonKernel_eq_complexPoissonKernel {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    diskPoissonKernel r (θ - φ) =
      poissonKernel 0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        (Complex.exp (Complex.I * (φ : ℂ))) := by
  rw [diskPoissonKernel_def, poissonKernel_def]
  simp only [sub_zero]
  have hexp_norm : ∀ α : ℝ, ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := fun α ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 -
      ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 1 - r ^ 2 := by
    rw [norm_mul, hexp_norm φ, hexp_norm θ, Complex.norm_of_nonneg hr]
    ring
  have hden : ‖Complex.exp (Complex.I * (φ : ℂ)) -
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      1 - 2 * r * Real.cos (θ - φ) + r ^ 2 := by
    have hfac : Complex.exp (Complex.I * (φ : ℂ)) -
        (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) *
          (1 - (r : ℂ) * Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ))) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Complex.exp (Complex.I * (φ : ℂ))) (r : ℂ),
        mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring_nf
    rw [hfac, norm_mul, hexp_norm φ, one_mul]
    have hexp : Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) =
        (Real.cos (θ - φ) : ℂ) + (Real.sin (θ - φ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.add_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
      zero_add, zero_sub]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ - φ)
  rw [hnum, hden]

/-- For each boundary angle `φ`, the complex Poisson kernel `z ↦ poissonKernel 0 z (e^{iφ})` is
harmonic on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_diskPoissonKernel_polar (φ : ℝ) :
    InnerProductSpace.HarmonicOnNhd
      (fun z : ℂ ↦ poissonKernel 0 z (Complex.exp (Complex.I * (φ : ℂ))))
      (Metric.ball (0 : ℂ) 1) := by
  set ζ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have heq : (fun z : ℂ ↦ poissonKernel 0 z ζ) =
      fun z : ℂ ↦ ((ζ + z) / (ζ - z)).re := by
    ext z
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    simp [herglotzRieszKernel_def]
  rw [heq]
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ (ζ + z) / (ζ - z)) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    have hne : ζ - z ≠ 0 := by
      intro h0
      have : ζ = z := sub_eq_zero.mp h0
      rw [this] at hζ_norm
      linarith
    exact (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hne
  intro z hz
  exact (han z hz).harmonicAt_re

/-- Periodic convolution with the disk Poisson kernel on `[-π, π]`:
`(P_r * f)(θ) = (2π)⁻¹ ∫_{-π}^{π} P_r(θ - φ) f(φ) dφ`. -/
noncomputable def diskPoissonConvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (f : ℝ → E) (θ : ℝ) : E :=
  (2 * Real.pi)⁻¹ • ∫ φ in (-Real.pi)..Real.pi, diskPoissonKernel r (θ - φ) • f φ

/-- Definitional formula for `PaperLib.FourierKernels.diskPoissonConvolution`. -/
theorem diskPoissonConvolution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (f : ℝ → E) (θ : ℝ) :
    diskPoissonConvolution r f θ =
      (2 * Real.pi)⁻¹ • ∫ φ in (-Real.pi)..Real.pi, diskPoissonKernel r (θ - φ) • f φ := by rfl

private theorem diskPoissonConvolution_eq_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} {f : ℝ → E} (hf_per : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    diskPoissonConvolution r f θ =
      (2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi, diskPoissonKernel r t • f (θ - t) := by
  rw [diskPoissonConvolution_def]
  congr 1
  have hper : Function.Periodic (fun t : ℝ ↦ diskPoissonKernel r t • f (θ - t)) (2 * Real.pi) := by
    intro t
    dsimp only
    have h1 : diskPoissonKernel r (t + 2 * Real.pi) = diskPoissonKernel r t :=
      diskPoissonKernel_periodic r t
    have h2 : f (θ - (t + 2 * Real.pi)) = f (θ - t) := by
      have : θ - (t + 2 * Real.pi) = (θ - t) - 2 * Real.pi := by ring
      rw [this, hf_per.sub_eq]
    rw [h1, h2]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ diskPoissonKernel r t • f (θ - t)) θ (a := -Real.pi) (b := Real.pi)
  have hsimp : (fun φ : ℝ ↦ diskPoissonKernel r (θ - φ) • f (θ - (θ - φ))) =
      fun φ : ℝ ↦ diskPoissonKernel r (θ - φ) • f φ := by
    ext φ; simp
  rw [hsimp] at hsub
  rw [hsub]
  have hshift := hper.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi)
  have hlen1 : θ - Real.pi + 2 * Real.pi = θ + Real.pi := by ring
  have hlen2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hlen1, hlen2] at hshift
  simpa [sub_neg_eq_add] using hshift

private theorem periodic_continuous_bounded_and_uniformContinuous {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f x‖ ≤ M) ∧ UniformContinuous f := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_refl 0, h2pi.le⟩
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne hf_cont.norm.continuousOn
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f x‖ ≤ M := by
    refine ⟨‖f x₀‖, norm_nonneg _, fun x ↦ ?_⟩
    set n : ℤ := ⌊x / (2 * Real.pi)⌋
    have hy_mem : x - (n : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := Int.floor_le (x / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (x / (2 * Real.pi))
      constructor
      · have : (n : ℝ) * (2 * Real.pi) ≤ x := (le_div_iff₀ h2pi).mp hfl
        linarith
      · have : x < ((n : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
        linarith
    have hfx : f x = f (x - (n : ℝ) * (2 * Real.pi)) := by
      have h := hf_per.int_mul n (x - (n : ℝ) * (2 * Real.pi))
      have : x - (n : ℝ) * (2 * Real.pi) + (n : ℝ) * (2 * Real.pi) = x := by ring
      rw [this] at h
      exact h
    rw [hfx]
    exact hx₀ hy_mem
  have huc : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    have hcomp2 : IsCompact (Set.Icc (-2 * Real.pi) (4 * Real.pi)) := isCompact_Icc
    have huc_comp := hcomp2.uniformContinuousOn_of_continuous hf_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc_comp
    obtain ⟨δ, hδ_pos, hδ⟩ := huc_comp ε hε
    refine ⟨min δ Real.pi, lt_min hδ_pos Real.pi_pos, fun x y hxy ↦ ?_⟩
    set n : ℤ := ⌊x / (2 * Real.pi)⌋
    set x' : ℝ := x - (n : ℝ) * (2 * Real.pi)
    set y' : ℝ := y - (n : ℝ) * (2 * Real.pi)
    have hfl := Int.floor_le (x / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (x / (2 * Real.pi))
    have hx'0 : 0 ≤ x' := by
      have : (n : ℝ) * (2 * Real.pi) ≤ x := (le_div_iff₀ h2pi).mp hfl
      linarith
    have hx'2 : x' ≤ 2 * Real.pi := by
      have : x < ((n : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
      linarith
    have hdist : dist x' y' = dist x y := by
      simp [Real.dist_eq, x', y']
    have hx'_mem : x' ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) := ⟨by linarith, by linarith⟩
    have hy'_mem : y' ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) := by
      have hlt_pi : |x' - y'| < Real.pi := by
        rw [← Real.dist_eq, hdist]
        exact lt_of_lt_of_le hxy (min_le_right _ _)
      have hab := abs_lt.mp hlt_pi
      exact ⟨by linarith, by linarith⟩
    have hfx : f x = f x' := by
      have h := hf_per.int_mul n x'
      have : x' + (n : ℝ) * (2 * Real.pi) = x := by simp [x']
      rw [this] at h
      exact h
    have hfy : f y = f y' := by
      have h := hf_per.int_mul n y'
      have : y' + (n : ℝ) * (2 * Real.pi) = y := by simp [y']
      rw [this] at h
      exact h
    rw [hfx, hfy]
    exact hδ x' hx'_mem y' hy'_mem (by rw [hdist]; exact lt_of_lt_of_le hxy (min_le_left _ _))
  exact ⟨hbd, huc⟩

/-- Uniform approximate-identity convergence of the disk Poisson convolution `P_r * f → f` as
`r → 1⁻` for every continuous `2π`-periodic Banach-space-valued function `f`. -/
theorem diskPoissonConvolution_tendstoUniformly {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    TendstoUniformly (fun r : ℝ ↦ diskPoissonConvolution r f) f
      (nhdsWithin 1 (Set.Iio 1)) := by
  obtain ⟨⟨M, hM0, hM⟩, huc⟩ := periodic_continuous_bounded_and_uniformContinuous hf_cont hf_per
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  set δ : ℝ := min δ₀ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos Real.pi_pos)
  have hδ_le_pi2 : δ ≤ Real.pi / 2 := min_le_right _ _
  have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_pos]
  have hcos_lt : Real.cos δ < 1 := by
    have h1 : Real.cos δ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_lt_pi.le⟩ hδ_pos
    simpa [Real.cos_zero] using h1
  have h1mcos : 0 < 1 - Real.cos δ := sub_pos.mpr hcos_lt
  -- Choose r₀ ∈ [1/2, 1) so that (2M + 1) * (1 - r^2) / (1 - cos δ) < ε / 2 for r ∈ (r₀, 1).
  have htend : Tendsto (fun r : ℝ ↦ (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h0 : (2 * M + 1) * ((1 - (1 : ℝ) ^ 2) / (1 - Real.cos δ)) = 0 := by ring
    rw [← h0]
    exact (continuous_const.mul
      (((continuous_const.sub (continuous_pow 2)).div_const _))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hev_small : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1),
      (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ)) < ε / 2 :=
    htend.eventually (gt_mem_nhds (half_pos hε))
  have hev_half : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), (1 / 2 : ℝ) < r :=
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hev_lt : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), r < 1 :=
    self_mem_nhdsWithin
  filter_upwards [hev_small, hev_half, hev_lt] with r hr_small hr_half hr_lt θ
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr_lt⟩
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [dist_comm, dist_eq_norm, diskPoissonConvolution_eq_shift hf_per]
  have hnorm_id : f θ =
      (2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi, diskPoissonKernel r t • f θ := by
    rw [intervalIntegral.integral_smul_const, smul_smul, intervalIntegral_diskPoissonKernel hr_abs,
      one_smul]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ diskPoissonKernel r t • f (θ - t))
      volume (-Real.pi) Real.pi :=
    ((continuous_diskPoissonKernel hr_abs).smul
      (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ diskPoissonKernel r t • f θ)
      volume (-Real.pi) Real.pi :=
    ((continuous_diskPoissonKernel hr_abs).smul continuous_const).intervalIntegrable _ _
  have hsub_eq :
      ((2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi, diskPoissonKernel r t • f (θ - t)) - f θ =
      (2 * Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi,
        diskPoissonKernel r t • (f (θ - t) - f θ) := by
    conv_lhs => rw [hnorm_id]
    rw [← smul_sub, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ (smul_sub _ _ _).symm
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le)]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hbound : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      ‖diskPoissonKernel r t • (f (θ - t) - f θ)‖ ≤
        diskPoissonKernel r t * (ε / 2) +
          (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ)) := by
    intro t ht
    have hP_pos : 0 < diskPoissonKernel r t := diskPoissonKernel_pos hr_abs t
    rw [norm_smul, Real.norm_of_nonneg hP_pos.le]
    by_cases htd : |t| < δ
    · have hdist : dist (θ - t) θ < δ₀ := by
        rw [Real.dist_eq]
        simpa [sub_sub_cancel_left, abs_neg] using lt_of_lt_of_le htd (min_le_left _ _)
      have hfd : ‖f (θ - t) - f θ‖ ≤ ε / 2 := by
        rw [← dist_eq_norm]
        exact (hδ₀ hdist).le
      have hterm_nonneg : 0 ≤ (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ)) := by
        have : 0 ≤ 1 - r ^ 2 := by nlinarith
        positivity
      nlinarith
    · push Not at htd
      have hcos_le : Real.cos t ≤ Real.cos δ := by
        have hab_le : |t| ≤ Real.pi := abs_le.mpr ht
        rw [← Real.cos_abs t]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_lt_pi.le⟩
          ⟨abs_nonneg t, hab_le⟩ htd
      have hden_ge : 1 - Real.cos δ ≤ 1 - 2 * r * Real.cos t + r ^ 2 := by
        nlinarith [sq_nonneg (1 - r)]
      have hP_le : diskPoissonKernel r t ≤ (1 - r ^ 2) / (1 - Real.cos δ) := by
        rw [diskPoissonKernel_def]
        have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left hnum h1mcos hden_ge
      have hf_diff : ‖f (θ - t) - f θ‖ ≤ 2 * M + 1 := by
        calc ‖f (θ - t) - f θ‖ ≤ ‖f (θ - t)‖ + ‖f θ‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ ≤ 2 * M + 1 := by linarith
      have h1 : diskPoissonKernel r t * ‖f (θ - t) - f θ‖ ≤
          (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ)) := by
        calc diskPoissonKernel r t * ‖f (θ - t) - f θ‖
            ≤ ((1 - r ^ 2) / (1 - Real.cos δ)) * (2 * M + 1) :=
              mul_le_mul hP_le hf_diff (norm_nonneg _)
                (div_nonneg (by nlinarith) h1mcos.le)
          _ = (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ)) := mul_comm _ _
      have h2 : 0 ≤ diskPoissonKernel r t * (ε / 2) := mul_nonneg hP_pos.le (half_pos hε).le
      linarith
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦ ‖diskPoissonKernel r t • (f (θ - t) - f θ)‖) volume (-Real.pi) Real.pi := by
    have hcont : Continuous (fun t : ℝ ↦ ‖diskPoissonKernel r t • (f (θ - t) - f θ)‖) :=
      ((continuous_diskPoissonKernel hr_abs).smul
        ((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm
    exact hcont.intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ diskPoissonKernel r t * (ε / 2) +
        (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ))) volume (-Real.pi) Real.pi :=
    (((continuous_diskPoissonKernel hr_abs).mul continuous_const).add
      continuous_const).intervalIntegrable _ _
  have hnorm_le :
      ‖∫ t in (-Real.pi)..Real.pi, diskPoissonKernel r t • (f (θ - t) - f θ)‖ ≤
        ∫ t in (-Real.pi)..Real.pi,
          (diskPoissonKernel r t * (ε / 2) +
            (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ))) := by
    calc ‖∫ t in (-Real.pi)..Real.pi, diskPoissonKernel r t • (f (θ - t) - f θ)‖
        ≤ ∫ t in (-Real.pi)..Real.pi, ‖diskPoissonKernel r t • (f (θ - t) - f θ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpi_le
      _ ≤ ∫ t in (-Real.pi)..Real.pi,
            (diskPoissonKernel r t * (ε / 2) +
              (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ))) := by
          refine intervalIntegral.integral_mono_on hpi_le hint_diff hint_rhs fun t ht ↦ ?_
          exact hbound t ht
  have hrhs_eval :
      (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          (diskPoissonKernel r t * (ε / 2) +
            (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ))) =
        ε / 2 + (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ)) := by
    have hint_a : IntervalIntegrable
        (fun t : ℝ ↦ diskPoissonKernel r t * (ε / 2)) volume (-Real.pi) Real.pi :=
      ((continuous_diskPoissonKernel hr_abs).mul continuous_const).intervalIntegrable _ _
    have hint_b : IntervalIntegrable
        (fun _ : ℝ ↦ (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ))) volume (-Real.pi) Real.pi :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint_a hint_b,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul]
    have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hlen, mul_add, ← mul_assoc, intervalIntegral_diskPoissonKernel hr_abs, one_mul,
      ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pi_pos), one_mul]
  calc (2 * Real.pi)⁻¹ *
        ‖∫ t in (-Real.pi)..Real.pi, diskPoissonKernel r t • (f (θ - t) - f θ)‖
      ≤ (2 * Real.pi)⁻¹ *
          ∫ t in (-Real.pi)..Real.pi,
            (diskPoissonKernel r t * (ε / 2) +
              (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ))) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr h2pi_pos.le)
    _ = ε / 2 + (2 * M + 1) * ((1 - r ^ 2) / (1 - Real.cos δ)) := hrhs_eval
    _ < ε := by linarith

/-- **Dirichlet problem on the open unit disk**: for continuous boundary data `g` on the unit
circle `Metric.sphere (0 : ℂ) 1`, the planar Poisson integral `TauCeti.planarPoissonIntegral g 0 1`
is harmonic on the open unit disk, attains the boundary values `g` continuously at every point of
the unit circle, and agrees in polar coordinates with
`PaperLib.FourierKernels.diskPoissonConvolution`. -/
theorem unitDisk_dirichlet_problem {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    let u := TauCeti.planarPoissonIntegral g 0 1
    InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) ∧
      (∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
        Filter.Tendsto u (nhdsWithin ζ (Metric.ball (0 : ℂ) 1)) (nhds (g ζ))) ∧
      (∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ θ : ℝ,
        u ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          diskPoissonConvolution r (fun φ ↦ g (Complex.exp (Complex.I * (φ : ℂ)))) θ) := by
  intro u
  have habs1 : |(1 : ℝ)| = 1 := abs_one
  have hg_int : CircleIntegrable g 0 1 := by
    rw [← habs1] at hg
    exact (hg.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
      simp [habs1]).intervalIntegrable _ _
  refine ⟨?_, ?_, ?_⟩
  · have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_int
    refine hharm.mono fun z hz ↦ ?_
    simp only [Set.mem_compl_iff, Metric.mem_sphere, Metric.mem_ball, habs1] at hz ⊢
    exact ne_of_lt hz
  · intro ζ hζ
    have hζ' : ζ ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by simpa [habs1] using hζ
    have hg' : ContinuousOn g (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by simpa [habs1] using hg
    simpa [habs1] using TauCeti.tendsto_planarPoissonIntegral hg' hζ'
  · intro r hr0 _ θ
    simp only [u, TauCeti.planarPoissonIntegral_def, Real.circleAverage, smul_eq_mul,
      diskPoissonConvolution_def]
    congr 1
    have hcm : ∀ φ : ℝ, circleMap (0 : ℂ) 1 φ = Complex.exp (Complex.I * (φ : ℂ)) := fun φ ↦ by
      simp [circleMap, mul_comm Complex.I]
    have heq : ∀ φ : ℝ,
        (_root_.poissonKernel 0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * g)
          (circleMap (0 : ℂ) 1 φ) =
        diskPoissonKernel r (θ - φ) * g (Complex.exp (Complex.I * (φ : ℂ))) := fun φ ↦ by
      simp only [Pi.mul_apply, hcm]
      rw [diskPoissonKernel_eq_complexPoissonKernel hr0 θ φ]
    simp only [heq]
    have hper : Function.Periodic
        (fun φ : ℝ ↦ diskPoissonKernel r (θ - φ) * g (Complex.exp (Complex.I * (φ : ℂ))))
        (2 * Real.pi) := by
      intro φ
      dsimp only
      have h1 : diskPoissonKernel r (θ - (φ + 2 * Real.pi)) = diskPoissonKernel r (θ - φ) := by
        have h := diskPoissonKernel_periodic r (θ - (φ + 2 * Real.pi))
        have harg : θ - (φ + 2 * Real.pi) + 2 * Real.pi = θ - φ := by ring
        rw [harg] at h
        exact h.symm
      have h2 : Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φ : ℂ)) := by
        have : Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * (φ : ℂ) + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [h1, h2]
    have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
    have h1 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [h1, h2] at hshift
    exact hshift

/-! ### 2. Upper Half-Space Poisson Kernel -/

/-- The classical **Poisson kernel on the upper half-space** `ℝ^d × (0, ∞)`:
`P_y(x) = (Γ((d+1)/2) / π^{(d+1)/2}) · y / (‖x‖^2 + y^2)^{(d+1)/2}`. -/
noncomputable def halfSpacePoissonKernel (d : ℕ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) * y /
    (‖x‖ ^ 2 + y ^ 2) ^ (((d : ℝ) + 1) / 2)

/-- Definitional formula for `PaperLib.FourierKernels.halfSpacePoissonKernel`. -/
theorem halfSpacePoissonKernel_def (d : ℕ) (y : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    halfSpacePoissonKernel d y x =
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) * y /
        (‖x‖ ^ 2 + y ^ 2) ^ (((d : ℝ) + 1) / 2) := by rfl

/-- Identification of `PaperLib.FourierKernels.halfSpacePoissonKernel` with
`MeasureTheory.poissonKernel` on `EuclideanSpace ℝ (Fin d)`. -/
theorem halfSpacePoissonKernel_eq_measureTheory_poissonKernel (d : ℕ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    halfSpacePoissonKernel d y x = MeasureTheory.poissonKernel y x := by
  rw [halfSpacePoissonKernel_def, MeasureTheory.poissonKernel_def, finrank_euclideanSpace_fin]
  rw [Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (by positivity : 0 ≤ ‖x‖ ^ 2 + y ^ 2)]
  ring

/-- Strict positivity of the upper half-space Poisson kernel for `y > 0`. -/
theorem halfSpacePoissonKernel_pos {d : ℕ} {y : ℝ} (hy : 0 < y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < halfSpacePoissonKernel d y x := by
  rw [halfSpacePoissonKernel_eq_measureTheory_poissonKernel]
  exact MeasureTheory.poissonKernel_pos hy x

/-- Evenness of the upper half-space Poisson kernel in the spatial variable. -/
@[simp, grind =] theorem halfSpacePoissonKernel_neg (d : ℕ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    halfSpacePoissonKernel d y (-x) = halfSpacePoissonKernel d y x := by
  rw [halfSpacePoissonKernel_eq_measureTheory_poissonKernel,
    halfSpacePoissonKernel_eq_measureTheory_poissonKernel]
  exact MeasureTheory.poissonKernel_neg y x

/-- Dilation scaling `P_y(x) = y^{-d} P_1(y⁻¹ • x)` for `y > 0`. -/
theorem halfSpacePoissonKernel_scaling {d : ℕ} {y : ℝ} (hy : 0 < y)
    (x : EuclideanSpace ℝ (Fin d)) :
    halfSpacePoissonKernel d y x = y ^ (-(d : ℝ)) * halfSpacePoissonKernel d 1 (y⁻¹ • x) := by
  simp only [halfSpacePoissonKernel_eq_measureTheory_poissonKernel]
  simpa [finrank_euclideanSpace_fin] using
    MeasureTheory.poissonKernel_scaling (E := EuclideanSpace ℝ (Fin d)) hy x

/-- Spatial continuity of `x ↦ halfSpacePoissonKernel d y x` for `y > 0`. -/
@[fun_prop]
theorem continuous_halfSpacePoissonKernel {d : ℕ} {y : ℝ} (hy : 0 < y) :
    Continuous (halfSpacePoissonKernel d y) := by
  have heq : halfSpacePoissonKernel d y = MeasureTheory.poissonKernel y :=
    funext (halfSpacePoissonKernel_eq_measureTheory_poissonKernel d y)
  rw [heq]
  exact MeasureTheory.continuous_poissonKernel hy

/-- Integrability of `x ↦ halfSpacePoissonKernel d y x` on `ℝ^d` for `y > 0`. -/
theorem integrable_halfSpacePoissonKernel {d : ℕ} {y : ℝ} (hy : 0 < y) :
    Integrable (halfSpacePoissonKernel d y) volume := by
  have heq : halfSpacePoissonKernel d y = MeasureTheory.poissonKernel y :=
    funext (halfSpacePoissonKernel_eq_measureTheory_poissonKernel d y)
  rw [heq]
  exact MeasureTheory.integrable_poissonKernel hy

/-- Unit mass normalization `∫_{ℝ^d} P_y(x) dx = 1` for `y > 0`. -/
theorem halfSpacePoissonKernel_integral_eq_one {d : ℕ} {y : ℝ} (hy : 0 < y) :
    ∫ x : EuclideanSpace ℝ (Fin d), halfSpacePoissonKernel d y x = 1 := by
  have heq : halfSpacePoissonKernel d y = MeasureTheory.poissonKernel y :=
    funext (halfSpacePoissonKernel_eq_measureTheory_poissonKernel d y)
  rw [heq]
  exact MeasureTheory.integral_poissonKernel hy

/-- Harmonicity of `(x, y) ↦ P_y(x)` on the open upper half-space `{z : ℝ^d × ℝ | 0 < z.2}`. -/
theorem harmonicOnNhd_halfSpacePoissonKernel {d : ℕ} :
    InnerProductSpace.HarmonicOnNhd
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ halfSpacePoissonKernel d z.snd z.fst)
      {z | 0 < z.snd} := by
  have heq :
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ halfSpacePoissonKernel d z.snd z.fst) =
      MeasureTheory.toUpperHalfSpace
        (fun (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) ↦ MeasureTheory.poissonKernel t x) := by
    ext z
    rw [MeasureTheory.toUpperHalfSpace_apply,
      halfSpacePoissonKernel_eq_measureTheory_poissonKernel]
  rw [heq]
  refine (MeasureTheory.harmonicOnNhd_poissonKernel_punctured
    (E := EuclideanSpace ℝ (Fin d))).mono fun z hz ↦ ?_
  intro h0
  have hz' : 0 < z.snd := hz
  have h2 : z.snd = 0 := by simp [h0]
  linarith

/-- Pointwise semigroup integral identity `∫ P_{y₁}(x - z) P_{y₂}(z) dz = P_{y₁ + y₂}(x)`. -/
theorem integral_halfSpacePoissonKernel_mul_halfSpacePoissonKernel {d : ℕ} {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      halfSpacePoissonKernel d y₁ (x - z) * halfSpacePoissonKernel d y₂ z =
      halfSpacePoissonKernel d (y₁ + y₂) x := by
  simp only [halfSpacePoissonKernel_eq_measureTheory_poissonKernel]
  exact MeasureTheory.integral_poissonKernel_mul_poissonKernel hy₁ hy₂ x

/-- Semigroup convolution identity `P_{y₁} ⋆ P_{y₂} = P_{y₁ + y₂}` for `y₁, y₂ > 0`. -/
theorem halfSpacePoissonKernel_semigroup {d : ℕ} {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    halfSpacePoissonKernel d y₁ ⋆ halfSpacePoissonKernel d y₂ =
      halfSpacePoissonKernel d (y₁ + y₂) := by
  ext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hswap :
      ∫ z : EuclideanSpace ℝ (Fin d),
        halfSpacePoissonKernel d y₁ z * halfSpacePoissonKernel d y₂ (x - z) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        halfSpacePoissonKernel d y₁ (x - z) * halfSpacePoissonKernel d y₂ z := by
    simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
      (fun z ↦ halfSpacePoissonKernel d y₁ (x - z) * halfSpacePoissonKernel d y₂ z) volume x
  rw [hswap]
  exact integral_halfSpacePoissonKernel_mul_halfSpacePoissonKernel hy₁ hy₂ x

/-- Fourier transform of the upper half-space Poisson kernel: `𝓕(P_y)(ξ) = e^{-2π y ‖ξ‖}`. -/
theorem fourier_halfSpacePoissonKernel {d : ℕ} {y : ℝ} (hy : 0 < y)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ (halfSpacePoissonKernel d y x : ℂ)) ξ =
      (Real.exp (-(2 * Real.pi * y * ‖ξ‖)) : ℂ) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (halfSpacePoissonKernel d y x : ℂ)) =
      fun x ↦ (MeasureTheory.poissonKernel y x : ℂ) :=
    funext fun x ↦ congr_arg Complex.ofReal
      (halfSpacePoissonKernel_eq_measureTheory_poissonKernel d y x)
  rw [heq]
  exact MeasureTheory.fourier_poissonKernel hy ξ

/-- Concrete 1D formula for the upper half-plane Poisson (Cauchy) kernel:
`P_y(x) = (y / π) / (x₀^2 + y^2)`. -/
theorem halfSpacePoissonKernel_one_apply (y : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    halfSpacePoissonKernel 1 y x = (y / Real.pi) / (x 0 ^ 2 + y ^ 2) := by
  rw [halfSpacePoissonKernel_def]
  have hexp : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp
  rw [hexp, Real.Gamma_one, Real.rpow_one, Real.rpow_one, hnorm]
  ring

/-! ### 3. Euclidean Heat Kernel -/

/-- The classical **Euclidean heat kernel** (Gaussian fundamental solution of `∂_t u = Δ u`) on
`ℝ^d`: `G_t(x) = (4π t)^{-d/2} exp(-‖x‖^2 / (4t))`. -/
noncomputable def euclidHeatKernel (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- Definitional formula for `PaperLib.FourierKernels.euclidHeatKernel`. -/
theorem euclidHeatKernel_def (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidHeatKernel d t x =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by rfl

/-- Identification of `PaperLib.FourierKernels.euclidHeatKernel` with `TauCeti.heatKernel` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem euclidHeatKernel_eq_tauCeti_heatKernel (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidHeatKernel d t x = TauCeti.heatKernel t x := by
  rw [euclidHeatKernel_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]

/-- Strict positivity of the Euclidean heat kernel for `t > 0`. -/
theorem euclidHeatKernel_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    0 < euclidHeatKernel d t x := by
  rw [euclidHeatKernel_eq_tauCeti_heatKernel]
  exact TauCeti.heatKernel_pos ht x

/-- Evenness of the Euclidean heat kernel in the spatial variable. -/
@[simp, grind =] theorem euclidHeatKernel_neg (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidHeatKernel d t (-x) = euclidHeatKernel d t x := by
  rw [euclidHeatKernel_eq_tauCeti_heatKernel, euclidHeatKernel_eq_tauCeti_heatKernel]
  exact TauCeti.heatKernel_neg t x

/-- Parabolic scaling `G_t(x) = (√t)⁻¹^d G_1((√t)⁻¹ • x)` for `t > 0`. -/
theorem euclidHeatKernel_scaling {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidHeatKernel d t x =
      (Real.sqrt t)⁻¹ ^ d * euclidHeatKernel d 1 ((Real.sqrt t)⁻¹ • x) := by
  simp only [euclidHeatKernel_eq_tauCeti_heatKernel]
  simpa [finrank_euclideanSpace_fin] using
    TauCeti.heatKernel_eq_mul_heatKernel_one_smul (E := EuclideanSpace ℝ (Fin d)) ht.le x

/-- Spatial `C^k` smoothness of the Euclidean heat kernel for every order `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_euclidHeatKernel (d : ℕ) (t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (euclidHeatKernel d t) := by
  have heq : euclidHeatKernel d t = TauCeti.heatKernel t :=
    funext (euclidHeatKernel_eq_tauCeti_heatKernel d t)
  rw [heq]
  exact TauCeti.contDiff_heatKernel t

/-- Integrability of `x ↦ euclidHeatKernel d t x` on `ℝ^d` for `t > 0`. -/
theorem integrable_euclidHeatKernel {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (euclidHeatKernel d t) volume := by
  have heq : euclidHeatKernel d t = TauCeti.heatKernel t :=
    funext (euclidHeatKernel_eq_tauCeti_heatKernel d t)
  rw [heq]
  exact TauCeti.integrable_heatKernel ht

/-- Unit mass normalization `∫_{ℝ^d} G_t(x) dx = 1` for `t > 0`. -/
theorem euclidHeatKernel_integral_eq_one {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin d), euclidHeatKernel d t x = 1 := by
  have heq : euclidHeatKernel d t = TauCeti.heatKernel t :=
    funext (euclidHeatKernel_eq_tauCeti_heatKernel d t)
  rw [heq]
  exact TauCeti.integral_heatKernel ht

/-- Explicit Laplacian formula `Δ_x G_t(x) = (‖x‖^2 / (4 t^2) - d / (2 t)) G_t(x)`. -/
theorem laplacian_euclidHeatKernel (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (euclidHeatKernel d t) x =
      (‖x‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)) * euclidHeatKernel d t x := by
  have heq : euclidHeatKernel d t = TauCeti.heatKernel t :=
    funext (euclidHeatKernel_eq_tauCeti_heatKernel d t)
  rw [heq]
  simpa [finrank_euclideanSpace_fin] using TauCeti.laplacian_heatKernel t x

/-- The Euclidean heat kernel satisfies the heat equation `∂_t G_t(x) = Δ_x G_t(x)` for `t > 0`. -/
theorem hasDerivAt_euclidHeatKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ euclidHeatKernel d s x)
      (Laplacian.laplacian (euclidHeatKernel d t) x) t := by
  have heq1 : (fun s ↦ euclidHeatKernel d s x) = fun s ↦ TauCeti.heatKernel s x :=
    funext fun s ↦ euclidHeatKernel_eq_tauCeti_heatKernel d s x
  have heq2 : euclidHeatKernel d t = TauCeti.heatKernel t :=
    funext (euclidHeatKernel_eq_tauCeti_heatKernel d t)
  rw [heq1, heq2]
  exact TauCeti.hasDerivAt_heatKernel ht x

/-- Chapman–Kolmogorov semigroup identity `G_s ⋆ G_t = G_{s + t}` for `s, t > 0`. -/
theorem euclidHeatKernel_chapman_kolmogorov {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    euclidHeatKernel d s ⋆ euclidHeatKernel d t = euclidHeatKernel d (s + t) := by
  have heq : ∀ u : ℝ, euclidHeatKernel d u = TauCeti.heatKernel u := fun u ↦
    funext (euclidHeatKernel_eq_tauCeti_heatKernel d u)
  rw [heq s, heq t, heq (s + t)]
  exact TauCeti.heatKernel_convolution_heatKernel hs ht

/-- Pointwise integral form of the Chapman–Kolmogorov semigroup identity:
`∫ G_s(x - y) G_t(y) dy = G_{s + t}(x)`. -/
theorem integral_euclidHeatKernel_mul_euclidHeatKernel {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      euclidHeatKernel d s (x - y) * euclidHeatKernel d t y =
      euclidHeatKernel d (s + t) x := by
  have hconv := congr_fun (euclidHeatKernel_chapman_kolmogorov (d := d) hs ht) x
  rw [convolution_def] at hconv
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
  have hswap :
      ∫ y : EuclideanSpace ℝ (Fin d),
        euclidHeatKernel d s y * euclidHeatKernel d t (x - y) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        euclidHeatKernel d s (x - y) * euclidHeatKernel d t y := by
    simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
      (fun y ↦ euclidHeatKernel d s (x - y) * euclidHeatKernel d t y) volume x
  rw [← hswap]
  exact hconv

/-- Fourier transform of the Euclidean heat kernel: `𝓕(G_t)(ξ) = e^{-4π^2 t ‖ξ‖^2}`. -/
theorem fourier_euclidHeatKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ (euclidHeatKernel d t x : ℂ)) ξ =
      (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (euclidHeatKernel d t x : ℂ)) =
      fun x ↦ (TauCeti.heatKernel t x : ℂ) :=
    funext fun x ↦ congr_arg Complex.ofReal (euclidHeatKernel_eq_tauCeti_heatKernel d t x)
  rw [heq]
  exact TauCeti.fourier_heatKernel ht ξ

/-- Uniform convergence `G_t ⋆ g → g` as `t → 0⁺` for every bounded uniformly continuous
Banach-space-valued function `g`. -/
theorem heatConvolution_tendstoUniformly {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) F)
    (hg : UniformContinuous g) :
    TendstoUniformly (fun t : ℝ ↦ euclidHeatKernel d t ⋆ ⇑g) g
      (nhdsWithin 0 (Set.Ioi 0)) := by
  have heq : (fun t : ℝ ↦ euclidHeatKernel d t ⋆ ⇑g) = fun t : ℝ ↦ TauCeti.heatKernel t ⋆ ⇑g := by
    ext t x
    congr 1
    exact funext (euclidHeatKernel_eq_tauCeti_heatKernel d t)
  rw [heq]
  exact TauCeti.tendstoUniformly_heatKernel_convolution g hg

/-- Strong `L^p` convergence `G_t ⋆ f → f` as `t → 0⁺` for `1 ≤ p < ∞` on `Lp`. -/
theorem heatConvolution_tendsto_lp {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Filter.Tendsto (fun t : ℝ ↦ TauCeti.convolutionLp hp (euclidHeatKernel d t) volume f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds f) := by
  have heq : (fun t : ℝ ↦ TauCeti.convolutionLp hp (euclidHeatKernel d t) volume f) =
      fun t : ℝ ↦ TauCeti.convolutionLp hp (TauCeti.heatKernel t) volume f := by
    ext t
    have hk : euclidHeatKernel d t = TauCeti.heatKernel t :=
      funext (euclidHeatKernel_eq_tauCeti_heatKernel d t)
    rw [hk]
  rw [heq]
  exact TauCeti.tendsto_convolutionLp_heatKernel hp f

/-- `L^p`-seminorm convergence `eLpNorm (G_t ⋆ f - f) p volume → 0` as `t → 0⁺` for any
`f ∈ L^p(ℝ^d; F)` with `1 ≤ p < ∞`. -/
theorem heatConvolution_tendsto_eLpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) :
    Filter.Tendsto (fun t : ℝ ↦ eLpNorm (euclidHeatKernel d t ⋆ f - f) p volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hlp := TauCeti.tendsto_convolutionLp_heatKernel hp (hf.toLp f)
  have hnorm : Filter.Tendsto
      (fun t : ℝ ↦ ‖TauCeti.convolutionLp hp (TauCeti.heatKernel t) volume (hf.toLp f) -
        hf.toLp f‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [tendsto_iff_norm_sub_tendsto_zero] using hlp
  have hofreal : Filter.Tendsto
      (fun t : ℝ ↦ ENNReal.ofReal
        ‖TauCeti.convolutionLp hp (TauCeti.heatKernel t) volume (hf.toLp f) - hf.toLp f‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  refine hofreal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  set tnn : NNReal := ⟨t, ht.le⟩
  have htnn : tnn ≠ 0 := by
    intro h0
    have : t = 0 := congr_arg NNReal.toReal h0
    exact ne_of_gt ht this
  have htnn_coe : (tnn : ℝ) = t := rfl
  have hsemi : TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d)) (F := F) hp tnn (hf.toLp f) =
      TauCeti.convolutionLp hp (TauCeti.heatKernel t) volume (hf.toLp f) := by
    have h := DFunLike.congr_fun
      (TauCeti.heatSemigroup_apply (E := EuclideanSpace ℝ (Fin d)) (F := F) hp htnn) (hf.toLp f)
    rwa [htnn_coe] at h
  have hae1 : (TauCeti.convolutionLp hp (TauCeti.heatKernel t) volume (hf.toLp f) :
      EuclideanSpace ℝ (Fin d) → F) =ᵐ[volume] TauCeti.heatKernel t ⋆ f := by
    have h := TauCeti.heatSemigroup_ae_eq_convolution hp htnn hf
    rwa [hsemi, htnn_coe] at h
  have hae2 : (hf.toLp f : EuclideanSpace ℝ (Fin d) → F) =ᵐ[volume] f := hf.coeFn_toLp
  have hae_sub :
      ((TauCeti.convolutionLp hp (TauCeti.heatKernel t) volume (hf.toLp f) - hf.toLp f :
        Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → F) =ᵐ[volume]
        euclidHeatKernel d t ⋆ f - f := by
    have hhk : euclidHeatKernel d t = TauCeti.heatKernel t :=
      funext (euclidHeatKernel_eq_tauCeti_heatKernel d t)
    rw [hhk]
    filter_upwards [Lp.coeFn_sub
      (TauCeti.convolutionLp hp (TauCeti.heatKernel t) volume (hf.toLp f)) (hf.toLp f),
      hae1, hae2] with x hx h1 h2
    rw [hx, Pi.sub_apply, Pi.sub_apply, h1, h2]
  have hfin : eLpNorm
      ((TauCeti.convolutionLp hp (TauCeti.heatKernel t) volume (hf.toLp f) - hf.toLp f :
        Lp F p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → F) p volume ≠ ∞ :=
    Lp.eLpNorm_ne_top _
  rw [Lp.norm_def, ENNReal.ofReal_toReal hfin, eLpNorm_congr_ae hae_sub]

/-! ### 4. Concrete Evaluation Witnesses -/

/-- Concrete 1D origin evaluation of the Euclidean heat kernel:
`G_t(0) = (4π t)^{-1/2}` for `t : ℝ`. -/
theorem euclidHeatKernel_one_zero (t : ℝ) :
    euclidHeatKernel 1 t 0 = (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
  rw [euclidHeatKernel_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, Real.exp_zero, mul_one, Nat.cast_one]
  congr 1
  ring

/-- Concrete evaluation of the disk Poisson kernel at `r = 1/2`, `θ = π`:
`P_{1/2}(π) = 1/3`. -/
theorem diskPoissonKernel_half_pi :
    diskPoissonKernel (1 / 2) Real.pi = 1 / 3 := by
  rw [diskPoissonKernel_def, Real.cos_pi]
  norm_num

end

end PaperLib.FourierKernels
