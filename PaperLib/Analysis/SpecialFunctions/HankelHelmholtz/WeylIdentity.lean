module

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
public import Mathlib.Analysis.Fourier.FourierTransform

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Macdonald–Hankel Connection and the 2D Weyl Identity

This module establishes the complex Macdonald–Hankel connection identities for orders `0` and `1`
on the open right half-plane `{w : ℂ | 0 < w.re}`, defines the vertical Helmholtz wavenumber and
plane-wave propagation and normal-derivative kernels, proves the screened Weyl integral identity
via Fubini, Gaussian integration, and analytic continuation, and deduces the physical-space Weyl
representation of `(i k / 2) (z / r) H_1^{(1)}(k r)` together with `L¹` integrability and exact
Fourier inversion.

## Main declarations

* `Complex.besselK_zero_eq_hankelH1`, `Complex.besselK_one_eq_hankelH1`: Macdonald–Hankel
  connections `K_0(w) = (π i / 2) H_0^{(1)}(i w)` and `K_1(w) = -(π / 2) H_1^{(1)}(i w)` on
  `{w : ℂ | 0 < w.re}`.
* `Complex.helmholtzVerticalWavenumber`, `Complex.helmholtzVerticalWavenumber_def`,
  `Complex.helmholtzVerticalWavenumber_sq`, `Complex.helmholtzVerticalWavenumber_of_abs_le`,
  `Complex.helmholtzVerticalWavenumber_of_abs_gt`,
  `Complex.helmholtzVerticalWavenumber_continuous`: vertical wavenumber
  `√(k^2 - α^2) + i √(α^2 - k^2)` and its branch and continuity properties.
* `Complex.helmholtzPropagatorSpectrum`, `Complex.helmholtzPropagatorSpectrum_def`,
  `Complex.helmholtzPropagatorSpectrum_of_abs_le`,
  `Complex.helmholtzPropagatorSpectrum_of_abs_gt`: plane-wave propagator symbol
  `exp (i γ_k(α) z)`.
* `Complex.helmholtzNormalDerivKernel`, `Complex.helmholtzNormalDerivKernel_def`,
  `Complex.helmholtzNormalDerivKernel_neg`: physical-space kernel
  `(i k / 2) (z / r) H_1^{(1)}(k r)` with `r = √(x^2 + z^2)`.
* `Complex.weyl_screened_besselK_integral`: screened Weyl integral identity on
  `{β : ℂ | 0 < β.re}`.
* `Complex.weyl_hankelH1_zDeriv_integral`, `Complex.integrable_helmholtzPropagatorSpectrum`,
  `Complex.integrable_helmholtzNormalDerivKernel`, `Complex.fourier_helmholtzNormalDerivKernel`:
  physical-space Weyl integral identity, `L¹` integrability of both sides, and forward Fourier
  transform identity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped FourierTransform Nat Real Topology

namespace Complex

/-! ### Macdonald–Hankel connection identities on `{w : ℂ | 0 < w.re}` -/

private lemma log_I_mul_ofReal {y : ℝ} (hy : 0 < y) :
    log (I * (y : ℂ)) = log (y : ℂ) + (Real.pi / 2 : ℝ) * I := by
  have hexp : exp ((Real.log y : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) = I * (y : ℂ) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hy, ofReal_div, ofReal_ofNat,
      exp_pi_div_two_mul_I]
    ring
  have him : ((Real.log y : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I).im = Real.pi / 2 := by
    simp
  rw [← hexp, log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]),
    ofReal_log hy.le]

private lemma besselJ_I_mul_ofReal (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselJ ν (I * (x : ℂ)) = exp (I * (Real.pi : ℂ) * ν / 2) * besselI ν (x : ℂ) := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hpow : (I * (x : ℂ) / 2) ^ ν = exp (I * (Real.pi : ℂ) * ν / 2) * ((x : ℂ) / 2) ^ ν := by
    rw [show I * (x : ℂ) / 2 = I * ((x / 2 : ℝ) : ℂ) by push_cast; ring]
    rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx2.ne')),
      log_I_mul_ofReal hx2, add_mul, exp_add, ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx2.ne')]
    push_cast; ring_nf
  have harg : -((I * (x : ℂ) / 2) ^ 2) = ((x : ℂ) / 2) ^ 2 := by
    rw [mul_div_assoc, mul_pow, I_sq]; ring
  rw [besselJ_def, besselI_def]
  dsimp only
  rw [hpow, harg, mul_assoc]

private lemma besselK_ofReal_eq_hankelH1 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {x : ℝ}
    (hx : 0 < x) :
    besselK ν (x : ℂ) =
      (Real.pi * I / 2) * exp (I * (Real.pi : ℂ) * (ν : ℂ) / 2) *
        hankelH1 (ν : ℂ) (I * (x : ℂ)) := by
  have hsinR : Real.sin (Real.pi * ν) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν0) (by nlinarith [Real.pi_pos])).ne'
  have hsinC : sin ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.mpr hsinR
  have hIx0 : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')
  have hx0 : 0 < ((x : ℂ)).re := by simpa using hx
  rw [hankelH1_eq_of_sin_ne_zero hIx0 hsinC, besselJ_I_mul_ofReal (-(ν : ℂ)) hx,
    besselJ_I_mul_ofReal (ν : ℂ) hx, besselK_eq_pi_div_two_mul_sin hsinR hx0]
  have he1 : exp (-I * (Real.pi : ℂ) * (ν : ℂ)) * exp (I * (Real.pi : ℂ) * (ν : ℂ) / 2) =
      exp (I * (Real.pi : ℂ) * -(ν : ℂ) / 2) := by
    rw [← exp_add]; congr 1; ring
  have he2 : exp (I * (Real.pi : ℂ) * (ν : ℂ) / 2) * exp (I * (Real.pi : ℂ) * -(ν : ℂ) / 2) =
      1 := by
    rw [← exp_add, show I * (Real.pi : ℂ) * (ν : ℂ) / 2 + I * Real.pi * -(ν : ℂ) / 2 = 0 by ring,
      exp_zero]
  have hnum : (Real.pi * I / 2) * exp (I * (Real.pi : ℂ) * (ν : ℂ) / 2) *
        (exp (I * (Real.pi : ℂ) * -(ν : ℂ) / 2) *
          (besselI (-(ν : ℂ)) (x : ℂ) - besselI (ν : ℂ) (x : ℂ))) =
      (Real.pi * I / 2) * (besselI (-(ν : ℂ)) (x : ℂ) - besselI (ν : ℂ) (x : ℂ)) := by
    linear_combination
      (Real.pi * I / 2) * (besselI (-(ν : ℂ)) (x : ℂ) - besselI (ν : ℂ) (x : ℂ)) * he2
  rw [← mul_assoc (exp (-I * (Real.pi : ℂ) * (ν : ℂ))) (exp (I * (Real.pi : ℂ) * (ν : ℂ) / 2)),
    he1, ← mul_sub, mul_div_assoc', hnum]
  field_simp [hsinC, I_ne_zero]

private lemma tendsto_real_besselK_order_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ν : ℝ ↦ Real.besselK ν x) (𝓝[>] 0) (𝓝 (Real.besselK 0 x)) := by
  simp_rw [Real.besselK_def]
  have hdom : Integrable (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh t)
      (volume.restrict (Ioi 0)) := by
    simpa only [IntegrableOn, one_mul, neg_mul] using
      Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hx
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh t)
    (Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable) ?_ hdom ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.cosh_le_cosh, abs_mul, abs_of_pos hν.1, abs_of_pos ht]
    exact mul_le_of_le_one_left ht.le hν.2.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hcont : Continuous fun ν : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma besselK_zero_eq_hankelH1_ofReal {x : ℝ} (hx : 0 < x) :
    besselK 0 (x : ℂ) = (Real.pi * I / 2) * hankelH1 0 (I * (x : ℂ)) := by
  have hIx0 : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')
  have hL : Tendsto (fun ν : ℝ ↦ besselK ν (x : ℂ)) (𝓝[>] 0) (𝓝 (besselK 0 (x : ℂ))) := by
    simp_rw [besselK_ofReal]
    exact (continuous_ofReal.tendsto _).comp (tendsto_real_besselK_order_zero hx)
  have hR : Tendsto (fun ν : ℝ ↦ (Real.pi * I / 2) * exp (I * (Real.pi : ℂ) * (ν : ℂ) / 2) *
      hankelH1 (ν : ℂ) (I * (x : ℂ))) (𝓝[>] 0)
      (𝓝 ((Real.pi * I / 2) * hankelH1 0 (I * (x : ℂ)))) := by
    have hcont : Continuous fun ν : ℝ ↦
        (Real.pi * I / 2) * exp (I * (Real.pi : ℂ) * (ν : ℂ) / 2) *
          hankelH1 (ν : ℂ) (I * (x : ℂ)) :=
      ((continuous_const.mul ((continuous_const.mul continuous_ofReal).div_const 2).cexp).mul
        ((differentiable_hankelH1_order hIx0).continuous.comp continuous_ofReal))
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
  exact (besselK_ofReal_eq_hankelH1 hν.1 hν.2 hx).symm

private lemma eqOn_rightHalfPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) :
    EqOn f g {z : ℂ | 0 < z.re} := by
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun n heq ↦ by
        have hre' := congrArg Complex.re heq; simp only [ofReal_re, one_re] at hre'
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) (htend.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

private lemma I_mul_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : I * w ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by simpa using hw.ne'))

/-- Macdonald–Hankel connection at order `0`: for `0 < w.re`,
`K_0(w) = (π i / 2) H_0^{(1)}(i w)`. -/
private theorem besselK_zero_eq_hankelH1 {w : ℂ} (hw : 0 < w.re) :
    besselK 0 w = (Real.pi * I / 2) * hankelH1 0 (I * w) := by
  have hR_ana : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Real.pi * I / 2) * hankelH1 0 (I * z))
      {z : ℂ | 0 < z.re} := fun z hz ↦
    analyticAt_const.mul ((analyticOnNhd_hankelH1 0 (I * z) (I_mul_mem_slitPlane hz)).comp
      (analyticAt_const.mul analyticAt_id))
  exact eqOn_rightHalfPlane_of_eqOn_pos (analyticOnNhd_besselK 0) hR_ana
    (fun _ hx ↦ besselK_zero_eq_hankelH1_ofReal hx) hw

/-- Macdonald–Hankel connection at order `1`: for `0 < w.re`,
`K_1(w) = -(π / 2) H_1^{(1)}(i w)`. -/
theorem besselK_one_eq_hankelH1 {w : ℂ} (hw : 0 < w.re) :
    besselK 1 w = -(Real.pi / 2) * hankelH1 1 (I * w) := by
  have hIw : I * w ∈ slitPlane := I_mul_mem_slitPlane hw
  have hev : besselK 0 =ᶠ[𝓝 w] fun z : ℂ ↦ (Real.pi * I / 2) * hankelH1 0 (I * z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with z hz
    exact besselK_zero_eq_hankelH1 hz
  have hdL : deriv (besselK 0) w = -besselK 1 w := by
    rw [deriv_besselK 0 hw]; simp
  have hdR : HasDerivAt (fun z : ℂ ↦ (Real.pi * I / 2) * hankelH1 0 (I * z))
      ((Real.pi * I / 2) * (-hankelH1 1 (I * w) * I)) w := by
    have hH := (hasDerivAt_hankelH1 0 hIw).comp w ((hasDerivAt_id' w).const_mul I)
    simp only [zero_div, zero_mul, zero_sub, zero_add] at hH
    exact ((hH.const_mul (Real.pi * I / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have heq := hdL.symm.trans (hev.deriv_eq.trans hdR.deriv)
  have hrhs : (Real.pi * I / 2) * (-hankelH1 1 (I * w) * I) =
      (Real.pi / 2) * hankelH1 1 (I * w) := by
    linear_combination -(Real.pi / 2) * hankelH1 1 (I * w) * I_sq
  rw [hrhs] at heq
  linear_combination -heq

/-! ### Vertical Helmholtz wavenumber and propagation kernels -/

/-- Vertical Helmholtz wavenumber `γ_k(α) = √(k^2 - α^2) + i √(α^2 - k^2)` choosing the physical
outgoing branch (`≥ 0` real part for propagating modes `|α| ≤ |k|`, positive imaginary part for
evanescent modes `|k| < |α|`). -/
def helmholtzVerticalWavenumber (k α : ℝ) : ℂ :=
  (Real.sqrt (k ^ 2 - α ^ 2) : ℂ) + I * (Real.sqrt (α ^ 2 - k ^ 2) : ℂ)

/-- Unfolding formula for `Complex.helmholtzVerticalWavenumber`. -/
theorem helmholtzVerticalWavenumber_def (k α : ℝ) :
    helmholtzVerticalWavenumber k α =
      (Real.sqrt (k ^ 2 - α ^ 2) : ℂ) + I * (Real.sqrt (α ^ 2 - k ^ 2) : ℂ) := by
  rfl

/-- Branch square identity `γ_k(α)^2 = k^2 - α^2`. -/
theorem helmholtzVerticalWavenumber_sq (k α : ℝ) :
    helmholtzVerticalWavenumber k α ^ 2 = (k : ℂ) ^ 2 - (α : ℂ) ^ 2 := by
  rw [helmholtzVerticalWavenumber_def]
  rcases le_or_gt (α ^ 2) (k ^ 2) with h | h
  · have h0 : Real.sqrt (α ^ 2 - k ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [h0, ofReal_zero, mul_zero, add_zero, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  · have h0 : Real.sqrt (k ^ 2 - α ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [h0, ofReal_zero, zero_add, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring

/-- Propagating-mode evaluation `γ_k(α) = √(k^2 - α^2)` for `|α| ≤ |k|`. -/
theorem helmholtzVerticalWavenumber_of_abs_le {k α : ℝ} (h : |α| ≤ |k|) :
    helmholtzVerticalWavenumber k α = (Real.sqrt (k ^ 2 - α ^ 2) : ℂ) := by
  have hsq : α ^ 2 ≤ k ^ 2 := sq_le_sq.mpr h
  have h0 : Real.sqrt (α ^ 2 - k ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  simp [helmholtzVerticalWavenumber_def, h0]

/-- Evanescent-mode evaluation `γ_k(α) = i √(α^2 - k^2)` for `|k| < |α|`. -/
theorem helmholtzVerticalWavenumber_of_abs_gt {k α : ℝ} (h : |k| < |α|) :
    helmholtzVerticalWavenumber k α = I * (Real.sqrt (α ^ 2 - k ^ 2) : ℂ) := by
  have hsq : k ^ 2 < α ^ 2 := sq_lt_sq.mpr h
  have h0 : Real.sqrt (k ^ 2 - α ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  simp [helmholtzVerticalWavenumber_def, h0]

/-- Continuity of `α ↦ helmholtzVerticalWavenumber k α` on `ℝ`. -/
@[fun_prop]
theorem helmholtzVerticalWavenumber_continuous (k : ℝ) :
    Continuous (helmholtzVerticalWavenumber k) := by
  unfold helmholtzVerticalWavenumber
  fun_prop

/-- Spectral Helmholtz half-plane propagator `exp (i γ_k(α) z)`. -/
def helmholtzPropagatorSpectrum (k z α : ℝ) : ℂ :=
  exp (I * helmholtzVerticalWavenumber k α * (z : ℂ))

/-- Unfolding formula for `Complex.helmholtzPropagatorSpectrum`. -/
theorem helmholtzPropagatorSpectrum_def (k z α : ℝ) :
    helmholtzPropagatorSpectrum k z α =
      exp (I * helmholtzVerticalWavenumber k α * (z : ℂ)) := by
  rfl

/-- Propagating-mode evaluation of `Complex.helmholtzPropagatorSpectrum` for `|α| ≤ |k|`. -/
@[simp]
theorem helmholtzPropagatorSpectrum_of_abs_le {k z α : ℝ} (h : |α| ≤ |k|) :
    helmholtzPropagatorSpectrum k z α =
      exp (I * (Real.sqrt (k ^ 2 - α ^ 2) : ℂ) * (z : ℂ)) := by
  rw [helmholtzPropagatorSpectrum_def, helmholtzVerticalWavenumber_of_abs_le h]

/-- Evanescent-mode evaluation of `Complex.helmholtzPropagatorSpectrum` for `|k| < |α|`. -/
@[simp]
theorem helmholtzPropagatorSpectrum_of_abs_gt {k z α : ℝ} (h : |k| < |α|) :
    helmholtzPropagatorSpectrum k z α =
      exp (-((Real.sqrt (α ^ 2 - k ^ 2) : ℂ) * (z : ℂ))) := by
  rw [helmholtzPropagatorSpectrum_def, helmholtzVerticalWavenumber_of_abs_gt h]
  congr 1; linear_combination (Real.sqrt (α ^ 2 - k ^ 2) : ℂ) * (z : ℂ) * I_sq

/-- Physical-space normal derivative of the 2D outgoing Helmholtz Green kernel:
`(i k / 2) (z / r) H_1^{(1)}(k r)` with `r = √(x^2 + z^2)`. -/
def helmholtzNormalDerivKernel (k z x : ℝ) : ℂ :=
  (I * (k : ℂ) / 2) * ((z : ℂ) / (Real.sqrt (x ^ 2 + z ^ 2) : ℂ)) *
    hankelH1 1 ((k * Real.sqrt (x ^ 2 + z ^ 2) : ℝ) : ℂ)

/-- Unfolding formula for `Complex.helmholtzNormalDerivKernel`. -/
theorem helmholtzNormalDerivKernel_def (k z x : ℝ) :
    helmholtzNormalDerivKernel k z x =
      (I * (k : ℂ) / 2) * ((z : ℂ) / (Real.sqrt (x ^ 2 + z ^ 2) : ℂ)) *
        hankelH1 1 ((k * Real.sqrt (x ^ 2 + z ^ 2) : ℝ) : ℂ) := by
  rfl

/-- Even symmetry `helmholtzNormalDerivKernel k z (-x) = helmholtzNormalDerivKernel k z x`. -/
@[simp]
theorem helmholtzNormalDerivKernel_neg (k z x : ℝ) :
    helmholtzNormalDerivKernel k z (-x) = helmholtzNormalDerivKernel k z x := by
  simp only [helmholtzNormalDerivKernel_def, neg_sq]

/-! ### Screened Weyl identity -/

private lemma exp_neg_sqrt_mul_eq_integral {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    Real.exp (-a * z) = (z / (2 * √Real.pi)) *
      ∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t)) := by
  have haz : 0 < a * z := mul_pos ha hz
  have hc : 0 < 2 * a / z := by positivity
  have hK := (Real.besselK_one_half haz).symm.trans
    ((Real.besselK_neg_left (1 / 2) (a * z)).symm.trans
      (Real.besselK_eq_basset_integral (-(1 / 2)) haz))
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ) - 1) * Real.exp (-(a * z / 2) * (u + u⁻¹))) 0 hc
  rw [mul_zero, smul_eq_mul] at hsub
  have hcongr : ∫ t in Ioi (0 : ℝ), (2 * a / z * t) ^ (-(1 / 2 : ℝ) - 1) *
        Real.exp (-(a * z / 2) * (2 * a / z * t + (2 * a / z * t)⁻¹)) =
      (2 * a / z) ^ (-(3 / 2 : ℝ)) *
        ∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num, Real.mul_rpow hc.le ht.le]
    have hexp : -(a * z / 2) * (2 * a / z * t + (2 * a / z * t)⁻¹) =
        -a ^ 2 * t - z ^ 2 / (4 * t) := by
      field_simp [ha.ne', hz.ne', ht.ne']; ring
    rw [hexp, mul_assoc]
  rw [hcongr] at hsub
  have hinv_eq : ∫ u in Ioi (0 : ℝ),
        u ^ (-(1 / 2 : ℝ) - 1) * Real.exp (-(a * z / 2) * (u + u⁻¹)) =
      (2 * a / z) * ((2 * a / z) ^ (-(3 / 2 : ℝ)) *
        ∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t))) := by
    calc ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ) - 1) * Real.exp (-(a * z / 2) * (u + u⁻¹))
        = (2 * a / z) * ((2 * a / z)⁻¹ *
            ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ) - 1) * Real.exp (-(a * z / 2) * (u + u⁻¹))) :=
          (mul_inv_cancel_left₀ hc.ne' _).symm
      _ = (2 * a / z) * ((2 * a / z) ^ (-(3 / 2 : ℝ)) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t))) := by
          rw [← hsub]
  rw [hinv_eq] at hK
  have hpow : (2 * a / z) * (2 * a / z) ^ (-(3 / 2 : ℝ)) = (2 * a / z) ^ (-(1 / 2 : ℝ)) := by
    calc (2 * a / z) * (2 * a / z) ^ (-(3 / 2 : ℝ))
        = (2 * a / z) ^ (1 : ℝ) * (2 * a / z) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = (2 * a / z) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hc _ _).symm
      _ = (2 * a / z) ^ (-(1 / 2 : ℝ)) := by norm_num
  have hsq : √(Real.pi / (2 * (a * z))) =
      1 / 2 * (2 * a / z) ^ (-(1 / 2 : ℝ)) * (2 * √Real.pi / z) := by
    rw [Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    rw [Real.sq_sqrt (by positivity)]
    rw [Real.sq_sqrt Real.pi_pos.le]
    field_simp [ha.ne', hz.ne']
  have hK' : Real.sqrt (Real.pi / (2 * (a * z))) * Real.exp (-(a * z)) =
      (1 / 2) * (2 * a / z) ^ (-(1 / 2 : ℝ)) *
        ∫ t in Ioi (0 : ℝ),
          t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t)) := by
    calc Real.sqrt (Real.pi / (2 * (a * z))) * Real.exp (-(a * z))
        = 1 / 2 * ((2 * a / z) * ((2 * a / z) ^ (-(3 / 2 : ℝ)) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t)))) := hK
      _ = (1 / 2) * ((2 * a / z) * (2 * a / z) ^ (-(3 / 2 : ℝ))) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t)) := by ring
      _ = (1 / 2) * (2 * a / z) ^ (-(1 / 2 : ℝ)) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t)) := by rw [hpow]
  have hpi : (2 * √Real.pi / z) ≠ 0 := by positivity
  have hexp_eq : Real.sqrt (Real.pi / (2 * (a * z))) * Real.exp (-(a * z)) =
      Real.sqrt (Real.pi / (2 * (a * z))) *
        ((z / (2 * √Real.pi)) *
          ∫ t in Ioi (0 : ℝ),
            t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t))) := by
    calc Real.sqrt (Real.pi / (2 * (a * z))) * Real.exp (-(a * z))
        = (1 / 2) * (2 * a / z) ^ (-(1 / 2 : ℝ)) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t)) := hK'
      _ = Real.sqrt (Real.pi / (2 * (a * z))) * ((z / (2 * √Real.pi)) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * Real.exp (-a ^ 2 * t - z ^ 2 / (4 * t))) := by
          rw [hsq]; field_simp [hpi, ha.ne', hz.ne']; ring_nf
  have hsqrt_pos : 0 < Real.sqrt (Real.pi / (2 * (a * z))) := Real.sqrt_pos.mpr (by positivity)
  simpa [neg_mul] using mul_left_cancel₀ hsqrt_pos.ne' hexp_eq

private lemma integrableOn_rpow_neg_two_mul_exp {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ) * Real.exp (-b ^ 2 * t - z ^ 2 / (4 * t)))
      (Ioi 0) := by
  have hc : 0 < 2 * b / z := by positivity
  have hbas := Real.integrableOn_bassetMacdonald (-1) (mul_pos hb hz)
  have heq_img : (fun t : ℝ ↦ (2 * b / z) * t) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ mul_pos hc ht,
      fun hu ↦ ⟨u / (2 * b / z), div_pos hu hc, mul_div_cancel₀ _ hc.ne'⟩⟩
  rw [← heq_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_id' t).const_mul (2 * b / z)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h)] at hbas
  have hbas' : IntegrableOn (fun t : ℝ ↦
      ((2 * b / z)⁻¹ * (2 * b / z) ^ (2 : ℝ)) *
        (|2 * b / z * 1| • ((2 * b / z * t) ^ (-1 - 1 : ℝ) *
          Real.exp (-(b * z / 2) * (2 * b / z * t + (2 * b / z * t)⁻¹))))) (Ioi 0) :=
    hbas.const_mul ((2 * b / z)⁻¹ * (2 * b / z) ^ (2 : ℝ))
  refine hbas'.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, mul_one, abs_of_pos hc, show (-1 - 1 : ℝ) = -2 by norm_num,
    Real.mul_rpow hc.le ht.le, Real.rpow_neg hc.le, Real.rpow_two]
  have hexp : -(b * z / 2) * (2 * b / z * t + (2 * b / z * t)⁻¹) =
      -b ^ 2 * t - z ^ 2 / (4 * t) := by
    field_simp [hb.ne', hz.ne', ht.ne']; ring
  rw [hexp]
  field_simp [hc.ne']

private lemma weyl_screened_besselK_integral_of_pos {β z : ℝ} (hβ : 0 < β) (hz : 0 < z)
    (x : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ α : ℝ, exp (I * (α : ℂ) * (x : ℂ) -
          (((α : ℂ) ^ 2 + (β : ℂ) ^ 2) ^ (1 / 2 : ℂ)) * (z : ℂ)) =
      ((β : ℂ) / (Real.pi : ℂ)) * ((z : ℂ) / (Real.sqrt (x ^ 2 + z ^ 2) : ℂ)) *
        besselK 1 ((β : ℂ) * (Real.sqrt (x ^ 2 + z ^ 2) : ℂ)) := by
  let r : ℝ := Real.sqrt (x ^ 2 + z ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = x ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  let G : ℝ → ℝ → ℂ := fun α t ↦
    ((t ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)) : ℝ) : ℂ) *
      exp (-(t : ℂ) * (α : ℂ) ^ 2 + I * (x : ℂ) * (α : ℂ))
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    have hpow : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ (-(3 / 2 : ℝ)))
        (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      continuousOn_snd.rpow_const fun _ hp ↦ Or.inl (ne_of_gt hp.2)
    have hexpR : ContinuousOn
        (fun q : ℝ × ℝ ↦ Real.exp (-β ^ 2 * q.2 - z ^ 2 / (4 * q.2)))
        (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      ContinuousOn.rexp ((continuousOn_const.mul continuousOn_snd).sub
        (continuousOn_const.div (continuousOn_const.mul continuousOn_snd)
          fun _ hp ↦ mul_ne_zero four_ne_zero (ne_of_gt hp.2)))
    have hre_part : ContinuousOn
        (fun q : ℝ × ℝ ↦
          ((q.2 ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * q.2 - z ^ 2 / (4 * q.2)) : ℝ) : ℂ))
        (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      continuous_ofReal.comp_continuousOn (hpow.mul hexpR)
    have him_part : Continuous (fun q : ℝ × ℝ ↦
        exp (-(q.2 : ℂ) * (q.1 : ℂ) ^ 2 + I * (x : ℂ) * (q.1 : ℂ))) := by fun_prop
    exact hre_part.mul him_part.continuousOn
  have hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    exact hG_cont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
  have hG_int : Integrable (Function.uncurry G)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hG_t : Integrable (fun α : ℝ ↦
          Real.exp (-t * α ^ 2) *
            (t ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)))) :=
        (integrable_exp_neg_mul_sq ht).mul_const _
      have hG_t' : Integrable (fun α : ℝ ↦
          (t ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t))) *
            Real.exp (-t * α ^ 2)) := by
        simpa [mul_comm] using hG_t
      have hG_m : AEStronglyMeasurable (fun α : ℝ ↦ G α t) volume :=
        (by fun_prop : Continuous (fun α : ℝ ↦ G α t)).aestronglyMeasurable
      refine (integrable_norm_iff hG_m).mp
        (hG_t'.congr' hG_m.norm (Eventually.of_forall fun α ↦ ?_))
      have hG_norm : ‖G α t‖ =
          (t ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t))) *
            Real.exp (-t * α ^ 2) := by
        dsimp only [G]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp,
          show (-(t : ℂ) * (α : ℂ) ^ 2 + I * (x : ℂ) * (α : ℂ)).re = -t * α ^ 2 by
            simp [← ofReal_pow]]
      rw [hG_norm, Real.norm_of_nonneg (by positivity)]
    · have hdom : IntegrableOn (fun t : ℝ ↦
          Real.sqrt Real.pi *
            (t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)))) (Ioi 0) :=
        (integrableOn_rpow_neg_two_mul_exp hβ hz).const_mul (Real.sqrt Real.pi)
      refine hdom.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry_apply_pair, G]
      have hnorm : ∀ α : ℝ, ‖((t ^ (-(3 / 2 : ℝ)) *
            Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)) : ℝ) : ℂ) *
            exp (-(t : ℂ) * (α : ℂ) ^ 2 + I * (x : ℂ) * (α : ℂ))‖ =
          (t ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t))) *
            Real.exp (-t * α ^ 2) :=
        fun α ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp,
            show (-(t : ℂ) * (α : ℂ) ^ 2 + I * (x : ℂ) * (α : ℂ)).re = -t * α ^ 2 by
              simp [← ofReal_pow]]
      simp_rw [hnorm, integral_const_mul, integral_gaussian]
      have hsqt : t ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.pi / t) =
          Real.sqrt Real.pi * t ^ (-2 : ℝ) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t, ← mul_div_assoc,
          mul_comm (t ^ _), mul_div_assoc, ← Real.rpow_sub ht]
        congr 1; norm_num
      calc Real.sqrt Real.pi * (t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)))
          = (Real.sqrt Real.pi * t ^ (-2 : ℝ)) *
              Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)) := by ring
        _ = (t ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.pi / t)) *
              Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)) := by rw [← hsqt]
        _ = (t ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t))) *
              Real.sqrt (Real.pi / t) := by ring
  have hswap := integral_integral_swap hG_int
  have hα_lhs : ∀ α : ℝ,
      exp (I * (α : ℂ) * (x : ℂ) -
          (((α : ℂ) ^ 2 + (β : ℂ) ^ 2) ^ (1 / 2 : ℂ)) * (z : ℂ)) =
        ((z / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), G α t := by
    intro α
    have ha : 0 < Real.sqrt (α ^ 2 + β ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hcpow : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
        (Real.sqrt (α ^ 2 + β ^ 2) : ℂ) := by
      rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
    have hint_cast :
        ((∫ t in Ioi (0 : ℝ),
            t ^ (-(3 / 2 : ℝ)) * Real.exp (-(α ^ 2 + β ^ 2) * t - z ^ 2 / (4 * t)) : ℝ) : ℂ) =
          ∫ t in Ioi (0 : ℝ),
            ((t ^ (-(3 / 2 : ℝ)) *
              Real.exp (-(α ^ 2 + β ^ 2) * t - z ^ 2 / (4 * t)) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hcpow, sub_eq_add_neg, exp_add,
      show -((Real.sqrt (α ^ 2 + β ^ 2) : ℂ) * (z : ℂ)) =
        ((-Real.sqrt (α ^ 2 + β ^ 2) * z : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, exp_neg_sqrt_mul_eq_integral ha hz, Real.sq_sqrt (by positivity),
      ofReal_mul, hint_cast, mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [G]
    simp only [ofReal_mul, ofReal_exp]
    rw [mul_left_comm, ← exp_add]
    have hexp_eq : I * (α : ℂ) * (x : ℂ) +
        ((-(α ^ 2 + β ^ 2) * t - z ^ 2 / (4 * t) : ℝ) : ℂ) =
        ((-β ^ 2 * t - z ^ 2 / (4 * t) : ℝ) : ℂ) +
          (-(t : ℂ) * (α : ℂ) ^ 2 + I * (x : ℂ) * (α : ℂ)) := by
      push_cast; ring
    rw [hexp_eq, exp_add, ← mul_assoc]
  have heval_inner : ∫ t in Ioi (0 : ℝ), ∫ α : ℝ, G α t =
      (Real.sqrt Real.pi : ℂ) *
        ∫ t in Ioi (0 : ℝ),
          ((t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [G]
    rw [integral_const_mul]
    have hq := integral_cexp_quadratic (b := -(t : ℂ)) (by simpa using ht) (I * (x : ℂ)) 0
    simp only [neg_neg, zero_sub] at hq
    have hq' : (∫ α : ℝ, exp (-(t : ℂ) * (α : ℂ) ^ 2 + I * (x : ℂ) * (α : ℂ))) =
        (Real.sqrt (Real.pi / t) : ℂ) * (Real.exp (-x ^ 2 / (4 * t)) : ℂ) := by
      have h1 : (∫ α : ℝ, exp (-(t : ℂ) * (α : ℂ) ^ 2 + I * (x : ℂ) * (α : ℂ))) =
          ∫ α : ℝ, exp (-(t : ℂ) * (α : ℂ) ^ 2 + (I * (x : ℂ)) * (α : ℂ) + 0) := by
        congr 1; ext α; congr 1; ring
      rw [h1, hq, ← ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
      congr 1
      rw [ofReal_exp, mul_pow, I_sq]
      congr 1; push_cast; field_simp [ht.ne']
    rw [hq']
    have hsqt : t ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.pi / t) =
        Real.sqrt Real.pi * t ^ (-2 : ℝ) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t, ← mul_div_assoc,
        mul_comm (t ^ _), mul_div_assoc, ← Real.rpow_sub ht]
      congr 1; norm_num
    have hexpr : Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)) * Real.exp (-x ^ 2 / (4 * t)) =
        Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) := by
      rw [← Real.exp_add, hrsq]; congr 1; ring
    have hre : (t ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t))) *
        (Real.sqrt (Real.pi / t) * Real.exp (-x ^ 2 / (4 * t))) =
        Real.sqrt Real.pi * (t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t))) := by
      calc (t ^ (-(3 / 2 : ℝ)) * Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t))) *
            (Real.sqrt (Real.pi / t) * Real.exp (-x ^ 2 / (4 * t)))
          = (t ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.pi / t)) *
              (Real.exp (-β ^ 2 * t - z ^ 2 / (4 * t)) * Real.exp (-x ^ 2 / (4 * t))) := by ring
        _ = (Real.sqrt Real.pi * t ^ (-2 : ℝ)) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) := by
            rw [hsqt, hexpr]
        _ = Real.sqrt Real.pi * (t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t))) := by
            ring
    simpa only [ofReal_mul] using congrArg ((↑) : ℝ → ℂ) hre
  have hbas_r : Real.besselK 1 (β * r) = (r / (4 * β)) *
      ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) := by
    have hbr : 0 < β * r := mul_pos hβ hr
    have hc : 0 < 2 * β / r := by positivity
    rw [← Real.besselK_neg_left 1 (β * r), Real.besselK_eq_basset_integral (-1) hbr]
    have hsub := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (-1 - 1 : ℝ) * Real.exp (-(β * r / 2) * (u + u⁻¹))) 0 hc
    rw [mul_zero, smul_eq_mul] at hsub
    have hcongr : ∫ t in Ioi (0 : ℝ), (2 * β / r * t) ^ (-1 - 1 : ℝ) *
          Real.exp (-(β * r / 2) * (2 * β / r * t + (2 * β / r * t)⁻¹)) =
        (2 * β / r) ^ (-2 : ℝ) *
          ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [show (-1 - 1 : ℝ) = -2 by norm_num, Real.mul_rpow hc.le ht.le]
      have hexp : -(β * r / 2) * (2 * β / r * t + (2 * β / r * t)⁻¹) =
          -β ^ 2 * t - r ^ 2 / (4 * t) := by
        field_simp [hβ.ne', hr.ne', ht.ne']; ring
      rw [hexp, mul_assoc]
    rw [hcongr] at hsub
    have hinv_eq : ∫ u in Ioi (0 : ℝ), u ^ (-1 - 1 : ℝ) * Real.exp (-(β * r / 2) * (u + u⁻¹)) =
        (2 * β / r) * ((2 * β / r) ^ (-2 : ℝ) *
          ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t))) := by
      calc ∫ u in Ioi (0 : ℝ), u ^ (-1 - 1 : ℝ) * Real.exp (-(β * r / 2) * (u + u⁻¹))
          = (2 * β / r) * ((2 * β / r)⁻¹ *
              ∫ u in Ioi (0 : ℝ), u ^ (-1 - 1 : ℝ) * Real.exp (-(β * r / 2) * (u + u⁻¹))) :=
            (mul_inv_cancel_left₀ hc.ne' _).symm
        _ = (2 * β / r) * ((2 * β / r) ^ (-2 : ℝ) *
              ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t))) := by
            rw [← hsub]
    have hcoeff : 1 / 2 * (2 * β / r) * (2 * β / r) ^ (-2 : ℝ) = r / (4 * β) := by
      rw [show (2 * β / r) ^ (-2 : ℝ) = ((2 * β / r) ^ 2)⁻¹ by
        rw [Real.rpow_neg hc.le]; norm_cast]
      field_simp [hβ.ne', hr.ne']
      ring
    rw [hinv_eq]
    calc 1 / 2 * ((2 * β / r) * ((2 * β / r) ^ (-2 : ℝ) *
            ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t))))
        = (1 / 2 * (2 * β / r) * (2 * β / r) ^ (-2 : ℝ)) *
            ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) := by ring
      _ = r / (4 * β) *
            ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) := by
          rw [hcoeff]
  have hint_r :
      ((∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ),
          ((t ^ (-2 : ℝ) * Real.exp (-β ^ 2 * t - r ^ 2 / (4 * t)) : ℝ) : ℂ) :=
    integral_ofReal.symm
  simp_rw [hα_lhs]
  rw [integral_const_mul, hswap, heval_inner, ← ofReal_mul, besselK_ofReal, hbas_r, ofReal_mul,
    hint_r]
  dsimp only [r]
  simp only [ofReal_mul, ofReal_div, ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrC : (Real.sqrt (x ^ 2 + z ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hβC : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  field_simp [hpi, hsqpi, hrC, hβC]
  ring_nf

private lemma re_cpow_half (w : ℂ) : (w ^ (1 / 2 : ℂ)).re = Real.sqrt ((‖w‖ + w.re) / 2) := by
  by_cases hw : w = 0
  · simp [hw]
  set u := w ^ (1 / 2 : ℂ)
  have hu2 : u ^ 2 = w := by simp [u]
  have hre_sq : u.re ^ 2 - u.im ^ 2 = w.re := by
    have h := congrArg Complex.re hu2
    simpa [sq, mul_re] using h
  have hnorm_sq : u.re ^ 2 + u.im ^ 2 = ‖w‖ := by
    have h := congrArg norm hu2
    rw [norm_pow, ← normSq_eq_norm_sq] at h
    simpa [normSq_apply, sq] using h
  have hsq_eq : u.re ^ 2 = (‖w‖ + w.re) / 2 := by linarith
  have hu_re_nonneg : 0 ≤ u.re := by
    rw [show u = exp (log w * (1 / 2 : ℂ)) from cpow_def_of_ne_zero hw (1 / 2 : ℂ)]
    have hmul : log w * (1 / 2 : ℂ) =
        ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * I := by
      rw [log]; push_cast; ring
    rw [hmul, exp_add_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
    simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, mul_zero, I_re,
      I_im, mul_one, add_zero, sub_self]
    have harg1 : -(Real.pi / 2) ≤ w.arg / 2 := by linarith [Real.pi_pos, neg_pi_lt_arg w]
    have harg2 : w.arg / 2 ≤ Real.pi / 2 := by linarith [arg_le_pi w]
    linarith [mul_nonneg (Real.exp_pos (Real.log ‖w‖ / 2)).le
      (Real.cos_nonneg_of_mem_Icc ⟨harg1, harg2⟩)]
  rw [← Real.sqrt_sq hu_re_nonneg, hsq_eq]

private lemma sq_add_sq_mem_slitPlane (α : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    (α : ℂ) ^ 2 + β ^ 2 ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr ?_
  by_cases him : β.im = 0
  · left
    simp [sq, mul_re, him]
    nlinarith [sq_nonneg α, hβ]
  · right
    simp only [add_im, ofReal_re, ofReal_im, sq, mul_im]
    rw [show α * 0 + 0 * α + (β.re * β.im + β.im * β.re) = 2 * β.re * β.im by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hβ.ne') him

private lemma norm_sq_add_sq_ge (α : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    β.re ^ 2 ≤ ‖(α : ℂ) ^ 2 + β ^ 2‖ := by
  have hfac : (α : ℂ) ^ 2 + β ^ 2 = ((α : ℂ) + I * β) * ((α : ℂ) - I * β) := by
    ring_nf; rw [I_sq]; ring
  have h1 : β.re ≤ ‖(α : ℂ) + I * β‖ := by
    have h := abs_im_le_norm ((α : ℂ) + I * β)
    simpa [abs_of_pos hβ] using h
  have h2 : β.re ≤ ‖(α : ℂ) - I * β‖ := by
    have h := abs_im_le_norm ((α : ℂ) - I * β)
    simpa [abs_neg, abs_of_pos hβ] using h
  rw [hfac, norm_mul, sq]
  exact mul_le_mul h1 h2 hβ.le (norm_nonneg _)

private lemma re_cpow_half_sq_add_sq_ge (α : ℝ) {β : ℂ} {M : ℝ} (hM : ‖β‖ ≤ M)
    (hα : Real.sqrt 2 * M ≤ |α|) :
    |α| / Real.sqrt 2 ≤ (((α : ℂ) ^ 2 + β ^ 2) ^ (1 / 2 : ℂ)).re := by
  rw [re_cpow_half]
  have hM0 : 0 ≤ M := (norm_nonneg β).trans hM
  have hre_ge : α ^ 2 / 2 ≤ ((α : ℂ) ^ 2 + β ^ 2).re := by
    have hre1 : -((‖β‖) ^ 2) ≤ (β ^ 2).re := by
      have h := neg_le_of_abs_le (abs_re_le_norm (β ^ 2))
      simpa [norm_pow] using h
    have hre2 : α ^ 2 - M ^ 2 ≤ ((α : ℂ) ^ 2 + β ^ 2).re := by
      have hβ2 : ‖β‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg β]) hM
      simp only [add_re, ← ofReal_pow, ofReal_re]
      linarith
    have hα2 : 2 * M ^ 2 ≤ α ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hα 2
      rw [mul_pow, Real.sq_sqrt zero_le_two, sq_abs] at hsq
      exact hsq
    linarith
  have hnorm_ge : ((α : ℂ) ^ 2 + β ^ 2).re ≤ ‖(α : ℂ) ^ 2 + β ^ 2‖ :=
    (le_abs_self _).trans (abs_re_le_norm _)
  have hdiv : α ^ 2 / 2 ≤ (‖(α : ℂ) ^ 2 + β ^ 2‖ + ((α : ℂ) ^ 2 + β ^ 2).re) / 2 := by
    linarith
  calc |α| / Real.sqrt 2
      = Real.sqrt (α ^ 2 / 2) := by
        rw [Real.sqrt_div (sq_nonneg α), Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt ((‖(α : ℂ) ^ 2 + β ^ 2‖ + ((α : ℂ) ^ 2 + β ^ 2).re) / 2) :=
        Real.sqrt_le_sqrt hdiv

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun α : ℝ ↦ Real.exp (-c * |α|)) := by
  have hpos : IntegrableOn (fun α : ℝ ↦ Real.exp (-c * α)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hIoi : IntegrableOn (fun α : ℝ ↦ Real.exp (-c * |α|)) (Ioi 0) :=
    hpos.congr_fun (fun α (hα : 0 < α) ↦ by rw [abs_of_pos hα]) measurableSet_Ioi
  have hIic : IntegrableOn (fun α : ℝ ↦ Real.exp (-c * |α|)) (Iic 0) := by
    have hIci : IntegrableOn (fun α : ℝ ↦ Real.exp (-c * |α|)) (Ici 0) :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def] using hIci
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma norm_weylIntegrand_le {M z : ℝ} (hz : 0 < z) (x α : ℝ) {β : ℂ}
    (hM : ‖β‖ ≤ M) :
    ‖exp (I * (α : ℂ) * (x : ℂ) - (((α : ℂ) ^ 2 + β ^ 2) ^ (1 / 2 : ℂ)) * (z : ℂ))‖ ≤
      Real.exp (z * M) * Real.exp (-(z / Real.sqrt 2) * |α|) := by
  have hre_nonneg : 0 ≤ (((α : ℂ) ^ 2 + β ^ 2) ^ (1 / 2 : ℂ)).re := by
    rw [re_cpow_half]; positivity
  rw [Complex.norm_exp, sub_re, show (I * (α : ℂ) * (x : ℂ)).re = 0 by simp, zero_sub,
    mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rcases le_or_gt (Real.sqrt 2 * M) |α| with hα | hα
  · have hge := re_cpow_half_sq_add_sq_ge α hM hα
    have hM0 : 0 ≤ M := (norm_nonneg β).trans hM
    have h1 : (z / Real.sqrt 2) * |α| ≤
        (((α : ℂ) ^ 2 + β ^ 2) ^ (1 / 2 : ℂ)).re * z := by
      calc (z / Real.sqrt 2) * |α| = (|α| / Real.sqrt 2) * z := by ring
        _ ≤ (((α : ℂ) ^ 2 + β ^ 2) ^ (1 / 2 : ℂ)).re * z :=
            mul_le_mul_of_nonneg_right hge hz.le
    linarith [mul_nonneg hz.le hM0]
  · have h2 : |α| / Real.sqrt 2 ≤ M := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      linarith [mul_comm M (Real.sqrt 2)]
    have h3 : (z / Real.sqrt 2) * |α| ≤ z * M := by
      calc (z / Real.sqrt 2) * |α| = z * (|α| / Real.sqrt 2) := by ring
        _ ≤ z * M := mul_le_mul_of_nonneg_left h2 hz.le
    linarith [mul_nonneg hre_nonneg hz.le]

private lemma analyticOnNhd_weylScreenedLHS {z : ℝ} (hz : 0 < z) (x : ℝ) :
    AnalyticOnNhd ℂ (fun β : ℂ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        ∫ α : ℝ, exp (I * (α : ℂ) * (x : ℂ) -
          (((α : ℂ) ^ 2 + β ^ 2) ^ (1 / 2 : ℂ)) * (z : ℂ)))
      {β : ℂ | 0 < β.re} := by
  let F : ℂ → ℝ → ℂ := fun β α ↦
    exp (I * (α : ℂ) * (x : ℂ) - (((α : ℂ) ^ 2 + β ^ 2) ^ (1 / 2 : ℂ)) * (z : ℂ))
  let F' : ℂ → ℝ → ℂ := fun β α ↦
    -(β * ((α : ℂ) ^ 2 + β ^ 2) ^ (-(1 / 2) : ℂ) * (z : ℂ)) * F β α
  have hopen : IsOpen {β : ℂ | 0 < β.re} := isOpen_lt continuous_const continuous_re
  have hdiff_pt : ∀ β₀ : ℂ, 0 < β₀.re → DifferentiableAt ℂ (fun β ↦ ∫ α : ℝ, F β α) β₀ := by
    intro β₀ hβ₀
    let r₀ : ℝ := β₀.re / 2
    have hr₀ : 0 < r₀ := half_pos hβ₀
    let M : ℝ := ‖β₀‖ + r₀
    let C : ℝ := M * (2 / β₀.re) * z * Real.exp (z * M)
    have hball_sub : ball β₀ r₀ ⊆ {β : ℂ | 0 < β.re} := by
      intro β hβ
      simp only [mem_ofPred_eq]
      have hre : ‖β - β₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hβ
      have habs : |β.re - β₀.re| < r₀ := (abs_re_le_norm (β - β₀)).trans_lt hre
      have hlo : -(β₀.re / 2) < β.re - β₀.re := (abs_lt.mp habs).1
      linarith
    have hF_meas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (F β) volume := by
      filter_upwards [hopen.mem_nhds hβ₀] with β hβ
      have hcont : Continuous (F β) := by
        refine Continuous.cexp
          (((continuous_const.mul continuous_ofReal).mul continuous_const).sub
            ((Continuous.cpow (by fun_prop) continuous_const fun α ↦
              sq_add_sq_mem_slitPlane α hβ).mul continuous_const))
      exact hcont.aestronglyMeasurable
    have hF_int : Integrable (F β₀) volume := by
      refine ((integrable_exp_neg_mul_abs (by positivity : 0 < z / Real.sqrt 2)).const_mul
        (Real.exp (z * ‖β₀‖))).mono' (hF_meas.self_of_nhds) ?_
      exact Eventually.of_forall fun α ↦ norm_weylIntegrand_le hz x α le_rfl
    have hF'_meas : AEStronglyMeasurable (F' β₀) volume := by
      have hcont : Continuous (F' β₀) := by
        refine ((continuous_const.mul (Continuous.cpow (by fun_prop) continuous_const fun α ↦
          sq_add_sq_mem_slitPlane α hβ₀)).mul continuous_const).neg.mul ?_
        exact Continuous.cexp
          (((continuous_const.mul continuous_ofReal).mul continuous_const).sub
            ((Continuous.cpow (by fun_prop) continuous_const fun α ↦
              sq_add_sq_mem_slitPlane α hβ₀).mul continuous_const))
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ α ∂volume, ∀ β ∈ ball β₀ r₀,
        ‖F' β α‖ ≤ C * Real.exp (-(z / Real.sqrt 2) * |α|) := by
      refine Eventually.of_forall fun α β hβ ↦ ?_
      have hβ_re : r₀ < β.re := by
        have hre : ‖β - β₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hβ
        have habs : |β.re - β₀.re| < r₀ := (abs_re_le_norm (β - β₀)).trans_lt hre
        have hlo : -(β₀.re / 2) < β.re - β₀.re := (abs_lt.mp habs).1
        dsimp only [r₀]
        linarith
      have hβ_pos : 0 < β.re := hr₀.trans hβ_re
      have hβ_norm : ‖β‖ ≤ M := by
        have hre : ‖β - β₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hβ
        calc ‖β‖ = ‖(β - β₀) + β₀‖ := by ring_nf
          _ ≤ ‖β - β₀‖ + ‖β₀‖ := norm_add_le _ _
          _ ≤ M := by dsimp only [M]; linarith
      have hw_ne : (α : ℂ) ^ 2 + β ^ 2 ≠ 0 := slitPlane_ne_zero (sq_add_sq_mem_slitPlane α hβ_pos)
      have hw_norm : r₀ ^ 2 ≤ ‖(α : ℂ) ^ 2 + β ^ 2‖ :=
        (pow_le_pow_left₀ hr₀.le hβ_re.le 2).trans (norm_sq_add_sq_ge α hβ_pos)
      have hpow_norm : ‖((α : ℂ) ^ 2 + β ^ 2) ^ (-(1 / 2) : ℂ)‖ ≤ 2 / β₀.re := by
        have hnorm_cpow : ‖((α : ℂ) ^ 2 + β ^ 2) ^ (-(1 / 2) : ℂ)‖ =
            (Real.sqrt ‖(α : ℂ) ^ 2 + β ^ 2‖)⁻¹ := by
          rw [cpow_def_of_ne_zero hw_ne, Complex.norm_exp,
            show (log ((α : ℂ) ^ 2 + β ^ 2) * (-(1 / 2) : ℂ)).re =
              Real.log ‖(α : ℂ) ^ 2 + β ^ 2‖ * (-(1 / 2)) by simp [log],
            ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne),
            Real.rpow_neg (norm_nonneg _), Real.sqrt_eq_rpow]
        rw [hnorm_cpow]
        have hsqrt_ge : r₀ ≤ Real.sqrt ‖(α : ℂ) ^ 2 + β ^ 2‖ := by
          rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt hw_norm
        calc (Real.sqrt ‖(α : ℂ) ^ 2 + β ^ 2‖)⁻¹
            ≤ r₀⁻¹ := inv_anti₀ hr₀ hsqrt_ge
          _ = 2 / β₀.re := by dsimp only [r₀]; ring
      have hF_bd := norm_weylIntegrand_le hz x α hβ_norm
      dsimp only [F']
      rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le]
      calc ‖β‖ * ‖((α : ℂ) ^ 2 + β ^ 2) ^ (-(1 / 2) : ℂ)‖ * z * ‖F β α‖
          ≤ M * (2 / β₀.re) * z * (Real.exp (z * M) * Real.exp (-(z / Real.sqrt 2) * |α|)) := by
            gcongr
        _ = C * Real.exp (-(z / Real.sqrt 2) * |α|) := by dsimp only [C]; ring
    have h_diff : ∀ᵐ α ∂volume, ∀ β ∈ ball β₀ r₀, HasDerivAt (F · α) (F' β α) β := by
      refine Eventually.of_forall fun α β hβ ↦ ?_
      have hβ_pos : 0 < β.re := hball_sub hβ
      have hsq : HasDerivAt (fun b : ℂ ↦ (α : ℂ) ^ 2 + b ^ 2) (2 * β) β := by
        simpa using (hasDerivAt_pow 2 β).const_add ((α : ℂ) ^ 2)
      have hcpow : HasDerivAt (fun b : ℂ ↦ ((α : ℂ) ^ 2 + b ^ 2) ^ (1 / 2 : ℂ))
          (β * ((α : ℂ) ^ 2 + β ^ 2) ^ (-(1 / 2) : ℂ)) β := by
        have hc := (hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ))
          (sq_add_sq_mem_slitPlane α hβ_pos)).hasDerivAt.comp β hsq
        refine hc.congr_deriv ?_
        rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring]; ring
      have hexp := ((hcpow.mul_const (z : ℂ)).const_sub (I * (α : ℂ) * (x : ℂ))).cexp
      refine hexp.congr_deriv ?_
      dsimp only [F', F]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds β₀ hr₀)
      hF_meas hF_int hF'_meas h_bound
      ((integrable_exp_neg_mul_abs (by positivity : 0 < z / Real.sqrt 2)).const_mul C)
      h_diff).2.differentiableAt
  have hdiff_on : DifferentiableOn ℂ (fun β : ℂ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ α : ℝ, F β α)
      {β : ℂ | 0 < β.re} :=
    fun β hβ ↦ ((hdiff_pt β hβ).const_mul (2 * (Real.pi : ℂ))⁻¹).differentiableWithinAt
  exact hdiff_on.analyticOnNhd hopen

/-- **Screened Weyl integral identity**: for `0 < β.re`, `0 < z`, and `x : ℝ`,
`(2π)⁻¹ ∫ exp (i α x - (α² + β²)^(1/2) z) dα = (β / π) (z / r) K₁(β r)` with `r = √(x² + z²)`. -/
theorem weyl_screened_besselK_integral {β : ℂ} (hβ : 0 < β.re) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ α : ℝ,
          exp (I * (α : ℂ) * (x : ℂ) - (((α : ℂ) ^ 2 + β ^ 2) ^ (1 / 2 : ℂ)) * (z : ℂ)) =
      (β / (Real.pi : ℂ)) * ((z : ℂ) / (Real.sqrt (x ^ 2 + z ^ 2) : ℂ)) *
        besselK 1 (β * (Real.sqrt (x ^ 2 + z ^ 2) : ℂ)) := by
  let r : ℝ := Real.sqrt (x ^ 2 + z ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hR_ana : AnalyticOnNhd ℂ
      (fun b : ℂ ↦ (b / (Real.pi : ℂ)) * ((z : ℂ) / (r : ℂ)) * besselK 1 (b * (r : ℂ)))
      {b : ℂ | 0 < b.re} := fun b hb ↦ by
    have hbr : 0 < (b * (r : ℂ)).re := by simpa [mul_re] using mul_pos hb hr
    have hmul_ana : AnalyticAt ℂ (fun y : ℂ ↦ y * (r : ℂ)) b :=
      (analyticAt_id (𝕜 := ℂ)).mul analyticAt_const
    have hK_ana : AnalyticAt ℂ (fun y : ℂ ↦ besselK 1 (y * (r : ℂ))) b :=
      AnalyticAt.comp (g := besselK 1) (f := fun y : ℂ ↦ y * (r : ℂ))
        (analyticOnNhd_besselK 1 (b * (r : ℂ)) hbr) hmul_ana
    exact ((analyticAt_id.div analyticAt_const (ofReal_ne_zero.mpr Real.pi_ne_zero)).mul
      analyticAt_const).mul hK_ana
  exact eqOn_rightHalfPlane_of_eqOn_pos (analyticOnNhd_weylScreenedLHS hz x) hR_ana
    (fun b hb ↦ weyl_screened_besselK_integral_of_pos hb hz x) hβ

/-! ### Physical-space `H₁⁽¹⁾` Weyl identity, integrability, and Fourier inversion -/

private lemma tendsto_cpow_half_sq_add_eps_sub_I_mul {k α : ℝ} (hk : 0 < k) (hα : |α| ≠ k) :
    Tendsto (fun ε : ℝ ↦ (((α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2) ^ (1 / 2 : ℂ)))
      (𝓝[>] 0) (𝓝 (-I * helmholtzVerticalWavenumber k α)) := by
  have him_neg : ∀ ε : ℝ, 0 < ε →
      (((α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2)).im < 0 := fun ε hε ↦ by
    have heq : (α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2 =
        ((α ^ 2 - k ^ 2 + ε ^ 2 : ℝ) : ℂ) + ((-2 * ε * k : ℝ) : ℂ) * I := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [heq]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      add_zero, zero_add]
    nlinarith
  have hlim_arg : Tendsto (fun ε : ℝ ↦ (α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2)
      (𝓝[>] 0) (𝓝 ((α ^ 2 - k ^ 2 : ℝ) : ℂ)) := by
    have hcont : Continuous fun ε : ℝ ↦ (α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2 := by fun_prop
    have h0 : (α : ℂ) ^ 2 + (((0 : ℝ) : ℂ) - I * (k : ℂ)) ^ 2 =
        ((α ^ 2 - k ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · have hc : 0 < k ^ 2 - α ^ 2 := by
      have hsq : α ^ 2 < k ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos hk] using hlt)
      linarith
    have hle : |α| ≤ |k| := by rw [abs_of_pos hk]; exact hlt.le
    rw [helmholtzVerticalWavenumber_of_abs_le hle]
    let w₀ : ℂ := ((-(k ^ 2 - α ^ 2) : ℝ) : ℂ)
    have hlim_within : Tendsto (fun ε : ℝ ↦ (α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2)
        (𝓝[>] 0) (𝓝[{z : ℂ | z.im < 0}] w₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hw_eq : w₀ = ((α ^ 2 - k ^ 2 : ℝ) : ℂ) := by
          dsimp only [w₀]; congr 1; ring
        rw [hw_eq]
        exact hlim_arg
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact him_neg ε hε
    have hlog : Tendsto (fun ε : ℝ ↦ log ((α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2))
        (𝓝[>] 0) (𝓝 (Real.log (k ^ 2 - α ^ 2) - Real.pi * I)) := by
      have hw_norm : Real.log ‖w₀‖ = Real.log (k ^ 2 - α ^ 2) := by
        simp only [w₀, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
      rw [← hw_norm]
      exact (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
        (show w₀.re < 0 by simp only [w₀, ofReal_re]; linarith)
        (show w₀.im = 0 by simp only [w₀, ofReal_im])).comp hlim_within
    have hexp_lim : Tendsto
        (fun ε : ℝ ↦ exp (log ((α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2) * (1 / 2 : ℂ)))
        (𝓝[>] 0) (𝓝 (exp ((Real.log (k ^ 2 - α ^ 2) - Real.pi * I) * (1 / 2 : ℂ)))) :=
      (hlog.mul_const (1 / 2 : ℂ)).cexp
    have hval : exp ((Real.log (k ^ 2 - α ^ 2) - Real.pi * I) * (1 / 2 : ℂ)) =
        -I * (Real.sqrt (k ^ 2 - α ^ 2) : ℂ) := by
      rw [sub_mul, exp_sub,
        show (Real.log (k ^ 2 - α ^ 2) : ℂ) * (1 / 2 : ℂ) =
          ((Real.log (k ^ 2 - α ^ 2) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_exp,
        show Real.exp (Real.log (k ^ 2 - α ^ 2) / 2) = Real.sqrt (k ^ 2 - α ^ 2) by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc]; ring_nf,
        show (Real.pi : ℂ) * I * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 * I by ring,
        exp_pi_div_two_mul_I, div_I]
      ring
    rw [hval] at hexp_lim
    refine hexp_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hne : (α : ℂ) ^ 2 + ((ε : ℂ) - I * (k : ℂ)) ^ 2 ≠ 0 :=
      fun h0 ↦ by have := him_neg ε hε; simp [h0] at this
    exact (cpow_def_of_ne_zero hne (1 / 2 : ℂ)).symm
  · have hc : 0 < α ^ 2 - k ^ 2 := by
      have hsq : k ^ 2 < α ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos hk] using hgt)
      linarith
    have hgt' : |k| < |α| := by rw [abs_of_pos hk]; exact hgt
    rw [helmholtzVerticalWavenumber_of_abs_gt hgt']
    have hval : -I * (I * (Real.sqrt (α ^ 2 - k ^ 2) : ℂ)) =
        ((α ^ 2 - k ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow hc.le, ← Real.sqrt_eq_rpow]
      ring_nf; rw [I_sq]; ring
    rw [hval]
    have hre_pos : 0 < ((α ^ 2 - k ^ 2 : ℝ) : ℂ).re := by simpa only [ofReal_re] using hc
    exact ((continuousAt_cpow_const (Or.inl hre_pos)).tendsto).comp hlim_arg

/-- **Physical-space 2D Weyl integral identity**: for `0 < k`, `0 < z`, and `x : ℝ`,
`𝓕⁻ (fun ξ ↦ helmholtzPropagatorSpectrum k z (2 * π * ξ)) x = (i k / 2) (z / r) H₁⁽¹⁾(k r)`
with `r = √(x² + z²)`. -/
theorem weyl_hankelH1_zDeriv_integral {k z : ℝ} (hk : 0 < k) (hz : 0 < z) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ helmholtzPropagatorSpectrum k z (2 * Real.pi * ξ)) x =
      helmholtzNormalDerivKernel k z x := by
  let r : ℝ := Real.sqrt (x ^ 2 + z ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let β : ℝ → ℂ := fun ε ↦ (ε : ℂ) - I * (k : ℂ)
  let G : ℝ → ℝ → ℂ := fun ε α ↦
    exp (I * (α : ℂ) * (x : ℂ) - (((α : ℂ) ^ 2 + (β ε) ^ 2) ^ (1 / 2 : ℂ)) * (z : ℂ))
  let G₀ : ℝ → ℂ := fun α ↦
    exp (I * (α : ℂ) * (x : ℂ) + I * helmholtzVerticalWavenumber k α * (z : ℂ))
  have hLHS : Tendsto (fun ε : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ α : ℝ, G ε α) (𝓝[>] 0)
      (𝓝 ((2 * (Real.pi : ℂ))⁻¹ * ∫ α : ℝ, G₀ α)) := by
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (bound := fun α : ℝ ↦ Real.exp (z * (1 + k)) * Real.exp (-(z / Real.sqrt 2) * |α|))
      ?_ ?_
      ((integrable_exp_neg_mul_abs (by positivity : 0 < z / Real.sqrt 2)).const_mul
        (Real.exp (z * (1 + k)))) ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hre : 0 < (β ε).re := by simpa [β] using hε
      have hcont : Continuous (G ε) := by
        refine Continuous.cexp
          (((continuous_const.mul continuous_ofReal).mul continuous_const).sub
            ((Continuous.cpow (by fun_prop) continuous_const fun α ↦
              sq_add_sq_mem_slitPlane α hre).mul continuous_const))
      exact hcont.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      refine Eventually.of_forall fun α ↦ ?_
      have hβ_bd : ‖β ε‖ ≤ 1 + k := by
        calc ‖(ε : ℂ) - I * (k : ℂ)‖
            ≤ ‖(ε : ℂ)‖ + ‖I * (k : ℂ)‖ := norm_sub_le _ _
          _ = |ε| + |k| := by simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 + k := by rw [abs_of_pos hε.1, abs_of_pos hk]; linarith [hε.2]
      exact norm_weylIntegrand_le hz x α hβ_bd
    · have hae : ∀ᵐ α ∂volume, |α| ≠ k := by
        have hfin : Set.Finite {α : ℝ | |α| = k} := by
          have hsub : {α : ℝ | |α| = k} ⊆ ({k, -k} : Set ℝ) := fun α hα ↦ by
            simp only [mem_ofPred_eq] at hα
            rcases abs_eq hk.le |>.mp hα with rfl | rfl <;> simp
          exact (Set.toFinite ({k, -k} : Set ℝ)).subset hsub
        exact ae_iff.mpr (by simpa [not_not] using hfin.measure_zero volume)
      filter_upwards [hae] with α hα
      have hpow := tendsto_cpow_half_sq_add_eps_sub_I_mul hk hα
      have hexp : Tendsto (fun ε : ℝ ↦
          I * (α : ℂ) * (x : ℂ) - (((α : ℂ) ^ 2 + (β ε) ^ 2) ^ (1 / 2 : ℂ)) * (z : ℂ))
          (𝓝[>] 0)
          (𝓝 (I * (α : ℂ) * (x : ℂ) + I * helmholtzVerticalWavenumber k α * (z : ℂ))) := by
        have h1 := (tendsto_const_nhds (x := I * (α : ℂ) * (x : ℂ))).sub (hpow.mul_const (z : ℂ))
        convert h1 using 2; ring
      exact hexp.cexp
  have hRHS : Tendsto (fun ε : ℝ ↦
      (β ε / (Real.pi : ℂ)) * ((z : ℂ) / (r : ℂ)) * besselK 1 (β ε * (r : ℂ)))
      (𝓝[>] 0) (𝓝 (helmholtzNormalDerivKernel k z x)) := by
    have hK_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (β ε / (Real.pi : ℂ)) * ((z : ℂ) / (r : ℂ)) * besselK 1 (β ε * (r : ℂ)) =
          (-(β ε) / 2) * ((z : ℂ) / (r : ℂ)) * hankelH1 1 (I * β ε * (r : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hre : 0 < (β ε * (r : ℂ)).re := by simpa [β, mul_re] using mul_pos hε hr
      rw [besselK_one_eq_hankelH1 hre]
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    rw [tendsto_congr' hK_eq]
    have hβ_lim : Tendsto β (𝓝[>] 0) (𝓝 (-I * (k : ℂ))) := by
      have hcont : Continuous β := continuous_ofReal.sub continuous_const
      simpa [β] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpref : Tendsto (fun ε : ℝ ↦ (-(β ε) / 2) * ((z : ℂ) / (r : ℂ))) (𝓝[>] 0)
        (𝓝 ((I * (k : ℂ) / 2) * ((z : ℂ) / (r : ℂ)))) := by
      have h1 := (hβ_lim.neg.div_const 2).mul_const ((z : ℂ) / (r : ℂ))
      convert h1 using 2; ring
    have harg : Tendsto (fun ε : ℝ ↦ I * β ε * (r : ℂ)) (𝓝[>] 0) (𝓝 ((k * r : ℝ) : ℂ)) := by
      have h1 := (hβ_lim.const_mul I).mul_const (r : ℂ)
      convert h1 using 2; push_cast; ring_nf; rw [I_sq]; ring
    have hH_cont : ContinuousAt (hankelH1 1) ((k * r : ℝ) : ℂ) :=
      ((differentiableOn_hankelH1 1).continuousOn.continuousAt
        (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.mpr (mul_pos hk hr))))
    have hlim := hpref.mul (hH_cont.tendsto.comp harg)
    simpa [helmholtzNormalDerivKernel_def, r] using hlim
  have heq_on : ∀ ε ∈ Ioi (0 : ℝ),
      (2 * (Real.pi : ℂ))⁻¹ * ∫ α : ℝ, G ε α =
        (β ε / (Real.pi : ℂ)) * ((z : ℂ) / (r : ℂ)) * besselK 1 (β ε * (r : ℂ)) :=
    fun ε (hε : 0 < ε) ↦ weyl_screened_besselK_integral (by simpa [β] using hε) hz x
  have heq_lim : (2 * (Real.pi : ℂ))⁻¹ * ∫ α : ℝ, G₀ α = helmholtzNormalDerivKernel k z x :=
    tendsto_nhds_unique hLHS
      (hRHS.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (heq_on ε hε).symm))
  rw [← heq_lim, Real.fourierInv_eq']
  have hsub := Measure.integral_comp_mul_left G₀ (2 * Real.pi)
  rw [abs_inv, abs_of_pos Real.two_pi_pos, real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat]
    at hsub
  rw [← hsub]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, helmholtzPropagatorSpectrum_def, G₀,
    ← exp_add]
  congr 1; push_cast; ring

/-- Global `L¹(ℝ)` integrability of the spectral propagator
`ξ ↦ helmholtzPropagatorSpectrum k z (2 * π * ξ)` for `0 < k` and `0 < z`. -/
theorem integrable_helmholtzPropagatorSpectrum {k z : ℝ} (hk : 0 < k) (hz : 0 < z) :
    Integrable (fun ξ : ℝ ↦ helmholtzPropagatorSpectrum k z (2 * Real.pi * ξ)) := by
  have hcont : Continuous (fun ξ : ℝ ↦ helmholtzPropagatorSpectrum k z (2 * Real.pi * ξ)) := by
    simp only [helmholtzPropagatorSpectrum_def]
    exact ((continuous_const.mul (helmholtzVerticalWavenumber_continuous k)).mul
      continuous_const).cexp.comp (continuous_const.mul continuous_id)
  refine ((integrable_exp_neg_mul_abs (mul_pos hz Real.pi_pos)).const_mul
    (Real.exp (z * k))).mono' hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ξ ↦ ?_
  have hexp_le : ∀ α : ℝ, ‖helmholtzPropagatorSpectrum k z α‖ ≤ 1 := fun α ↦ by
    rcases le_or_gt |α| |k| with h | h
    · rw [helmholtzPropagatorSpectrum_of_abs_le h, Complex.norm_exp]
      simp
    · rw [helmholtzPropagatorSpectrum_of_abs_gt h, Complex.norm_exp]
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
        Real.exp_le_one_iff, Left.neg_nonpos_iff]
      exact mul_nonneg (Real.sqrt_nonneg _) hz.le
  rw [← Real.exp_add]
  rcases le_or_gt (2 * k) |2 * Real.pi * ξ| with hbig | hsmall
  · have hgt : |k| < |2 * Real.pi * ξ| := by rw [abs_of_pos hk]; linarith
    rw [helmholtzPropagatorSpectrum_of_abs_gt hgt, Complex.norm_exp]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    refine Real.exp_le_exp.mpr ?_
    have hsq1 : (Real.pi * |ξ|) ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 - k ^ 2 := by
      have hk_le : k ≤ Real.pi * |ξ| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at hbig; linarith
      have h1 : (2 * Real.pi * ξ) ^ 2 = 4 * (Real.pi * |ξ|) ^ 2 := by
        rw [← sq_abs (2 * Real.pi * ξ), abs_mul, abs_of_pos Real.two_pi_pos]; ring
      nlinarith [sq_le_sq' (by linarith) hk_le]
    have hrt : Real.pi * |ξ| ≤ Real.sqrt ((2 * Real.pi * ξ) ^ 2 - k ^ 2) :=
      Real.le_sqrt_of_sq_le hsq1
    nlinarith [mul_nonneg hz.le hk.le]
  · refine (hexp_le _).trans (Real.one_le_exp ?_)
    have hξ : Real.pi * |ξ| ≤ k := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at hsmall; linarith
    nlinarith

/-- Global `L¹(ℝ)` integrability of the physical-space kernel `helmholtzNormalDerivKernel k z`
for `0 < k` and `0 < z`. -/
theorem integrable_helmholtzNormalDerivKernel {k z : ℝ} (hk : 0 < k) (hz : 0 < z) :
    Integrable (helmholtzNormalDerivKernel k z) := by
  have hr_pos : ∀ x : ℝ, 0 < Real.sqrt (x ^ 2 + z ^ 2) := fun x ↦
    Real.sqrt_pos.mpr (by positivity)
  have hcont : Continuous (helmholtzNormalDerivKernel k z) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hkr : ((k * Real.sqrt (x ^ 2 + z ^ 2) : ℝ) : ℂ) ∈ slitPlane :=
      ofReal_mem_slitPlane.mpr (mul_pos hk (hr_pos x))
    have hH : ContinuousAt (hankelH1 1) ((k * Real.sqrt (x ^ 2 + z ^ 2) : ℝ) : ℂ) :=
      (differentiableOn_hankelH1 1).continuousOn.continuousAt (isOpen_slitPlane.mem_nhds hkr)
    have hr_cont : ContinuousAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + z ^ 2)) x := by fun_prop
    have hr_ne : (Real.sqrt (x ^ 2 + z ^ 2) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (hr_pos x).ne'
    have hpref : ContinuousAt (fun y : ℝ ↦
        (I * (k : ℂ) / 2) * ((z : ℂ) / (Real.sqrt (y ^ 2 + z ^ 2) : ℂ))) x :=
      continuousAt_const.mul (continuousAt_const.div (continuous_ofReal.continuousAt.comp hr_cont)
        hr_ne)
    have hkr_cont : Continuous (fun y : ℝ ↦ ((k * Real.sqrt (y ^ 2 + z ^ 2) : ℝ) : ℂ)) := by
      fun_prop
    exact hpref.mul (ContinuousAt.comp (g := hankelH1 1)
      (f := fun y : ℝ ↦ ((k * Real.sqrt (y ^ 2 + z ^ 2) : ℝ) : ℂ)) hH hkr_cont.continuousAt)
  let R₀ : ℝ := max 1 (1 / k)
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-R₀) R₀))
  obtain ⟨C₁, hC₁, hH_bd⟩ := exists_norm_hankelH1Int_le_rpow_neg_half 1
  let M : ℝ := max (max M₀ 0 * (1 + R₀) ^ (3 / 2 : ℝ))
    ((k / 2) * z * C₁ * k ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ))
  have hint_dom : Integrable (fun x : ℝ ↦ M * (1 + ‖x‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)).const_mul M
  refine hint_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hxR : |x| ≤ R₀
  · have hmem : x ∈ Icc (-R₀) R₀ := abs_le.mp hxR
    have h1x : 1 + ‖x‖ ≤ 1 + R₀ := by rw [Real.norm_eq_abs]; linarith
    have hrpow : (1 + R₀) ^ (-(3 / 2 : ℝ)) ≤ (1 + ‖x‖) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1x (by norm_num)
    have h1R_pos : (0 : ℝ) < 1 + R₀ := by positivity
    calc ‖helmholtzNormalDerivKernel k z x‖
        ≤ max M₀ 0 := (hM₀ x hmem).trans (le_max_left _ _)
      _ = max M₀ 0 * (1 + R₀) ^ (3 / 2 : ℝ) * (1 + R₀) ^ (-(3 / 2 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add h1R_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ M * (1 + ‖x‖) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul (le_max_left _ _) hrpow (Real.rpow_nonneg (by positivity) _) (by positivity)
  · push Not at hxR
    have hx1 : 1 ≤ |x| := hR₀.trans hxR.le
    have hkx : 1 ≤ k * |x| := by
      have : 1 / k ≤ |x| := (le_max_right _ _).trans hxR.le
      rwa [div_le_iff₀ hk, mul_comm] at this
    set r : ℝ := Real.sqrt (x ^ 2 + z ^ 2)
    have hr : 0 < r := hr_pos x
    have hxr : |x| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
    have hkr : 1 ≤ k * r := hkx.trans (mul_le_mul_of_nonneg_left hxr hk.le)
    have h1x_r : 1 + ‖x‖ ≤ 2 * r := by
      rw [Real.norm_eq_abs]; linarith
    have hrpow_cmp :
        r ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + ‖x‖) ^ (-(3 / 2 : ℝ)) := by
      have h1 : (2 * r) ^ (-(3 / 2 : ℝ)) ≤ (1 + ‖x‖) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1x_r (by norm_num)
      rw [Real.mul_rpow zero_le_two hr.le, Real.rpow_neg zero_le_two] at h1
      calc r ^ (-(3 / 2 : ℝ))
          = (2 : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ * r ^ (-(3 / 2 : ℝ)) := by
              rw [mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + ‖x‖) ^ (-(3 / 2 : ℝ)) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hker : ‖helmholtzNormalDerivKernel k z x‖ =
        (k / 2) * (z / r) * ‖hankelH1Int 1 (k * r)‖ := by
      rw [helmholtzNormalDerivKernel_def, show (1 : ℂ) = ((1 : ℤ) : ℂ) from Int.cast_one.symm,
        hankelH1_intCast_ofReal 1 (mul_pos hk hr), norm_mul, norm_mul, norm_div, norm_mul,
        norm_I, one_mul, Complex.norm_ofNat, norm_div, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hk.le, Real.norm_of_nonneg hz.le,
        Real.norm_of_nonneg hr.le]
    rw [hker]
    have hH := hH_bd (k * r) hkr
    have hr_split : z / r * (k * r) ^ (-(1 / 2 : ℝ)) =
        z * k ^ (-(1 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) := by
      rw [Real.mul_rpow hk.le hr.le, div_eq_mul_inv, ← Real.rpow_neg_one r]
      have hpow : r ^ (-1 : ℝ) * r ^ (-(1 / 2 : ℝ)) = r ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hr]; congr 1; norm_num
      linear_combination z * k ^ (-(1 / 2 : ℝ)) * hpow
    calc (k / 2) * (z / r) * ‖hankelH1Int 1 (k * r)‖
        ≤ (k / 2) * (z / r) * (C₁ * (k * r) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = (k / 2) * z * C₁ * k ^ (-(1 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) := by
          linear_combination (k / 2) * C₁ * hr_split
      _ ≤ (k / 2) * z * C₁ * k ^ (-(1 / 2 : ℝ)) *
            ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 + ‖x‖) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ ≤ M * (1 + ‖x‖) ^ (-(3 / 2 : ℝ)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

/-- **Fourier transform of the 2D Weyl normal-derivative kernel**: for `0 < k`, `0 < z`, and
`ξ : ℝ`, `𝓕 (helmholtzNormalDerivKernel k z) ξ = helmholtzPropagatorSpectrum k z (2 π ξ)`. -/
theorem fourier_helmholtzNormalDerivKernel {k z : ℝ} (hk : 0 < k) (hz : 0 < z) (ξ : ℝ) :
    𝓕 (helmholtzNormalDerivKernel k z) ξ =
      helmholtzPropagatorSpectrum k z (2 * Real.pi * ξ) := by
  let f : ℝ → ℂ := fun η : ℝ ↦ helmholtzPropagatorSpectrum k z (2 * Real.pi * η)
  have hcont : Continuous f := by
    simp only [f, helmholtzPropagatorSpectrum_def]
    exact ((continuous_const.mul (helmholtzVerticalWavenumber_continuous k)).mul
      continuous_const).cexp.comp (continuous_const.mul continuous_id)
  have hf : Integrable f := integrable_helmholtzPropagatorSpectrum hk hz
  have hinv_eq : 𝓕⁻ f = helmholtzNormalDerivKernel k z :=
    funext (weyl_hankelH1_zDeriv_integral hk hz)
  have hf_int : Integrable (𝓕 f) := by
    have hcomp : 𝓕 f = helmholtzNormalDerivKernel k z := by
      ext w
      conv_lhs =>
        rw [← neg_neg w, ← Real.fourierInv_eq_fourier_neg, hinv_eq,
          helmholtzNormalDerivKernel_neg]
    rw [hcomp]
    exact integrable_helmholtzNormalDerivKernel hk hz
  have hinv := congrFun (hcont.fourier_fourierInv_eq hf hf_int) ξ
  simpa [f, hinv_eq] using hinv

end Complex

end

