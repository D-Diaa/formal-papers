module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Analytic.HilbertInequality
import PaperLib.NumberTheory.Harmonic.StieltjesConstant
import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.OscillatoryIntegral
import TauCeti.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues

/-!
# Hardy--Littlewood Critical-Line Mean Square Asymptotic for $\zeta(s)$

This module establishes the Hardy--Littlewood asymptotic formula for the mean square of the
Riemann zeta function on the critical line $\mathrm{Re}(s) = 1/2$, under standard Lean axioms
(zero `sorry`, zero external megatheorems):
$$
  \int_1^T \left|\zeta\left(\tfrac{1}{2} + i t\right)\right|^2 \, dt = T \log T + O(T)
  \qquad (T \to \infty).
$$

## Main declarations

* `NumberTheory.SelbergStieltjesApery.zetaCriticalMeanSquare`:
  the critical-line mean square $M_2(T) = \int_1^T \|\zeta(1/2 + i t)\|^2 \, dt$.
* `NumberTheory.SelbergStieltjesApery.zetaCriticalMeanSquare_strictMonoOn`:
  strict monotonicity of $M_2$ on $[1, \infty)$ via the identity theorem applied to
  $\zeta_1(s) = (s - 1)\zeta_0(s) + 1$.
* `NumberTheory.SelbergStieltjesApery.hasDerivAt_zetaCriticalMeanSquare`:
  differentiability $M_2'(T) = \|\zeta(1/2 + i T)\|^2$.
* `NumberTheory.SelbergStieltjesApery.zeta_criticalLine_dirichletPoly_approx`:
  uniform critical-line approximation of $\zeta(1/2 + i t)$ by Dirichlet polynomials of length
  $N \asymp T$ with error $O(T^{-1/2})$ via the Riemann--Siegel Fourier sine-integral expansion
  and van der Corput first-derivative oscillatory integral bounds.
* `NumberTheory.SelbergStieltjesApery.integral_dirichletPoly_half_dyadic_asymptotic`:
  dyadic mean square asymptotic $\int_T^{2T} |S_N(1/2 + i t)|^2 \, dt = T \log T + O(T)$
  via the Montgomery--Vaughan Hilbert inequality on dyadic frequency blocks.
* `NumberTheory.SelbergStieltjesApery.hardyLittlewood_criticalLine_meanSquare_asymptotic`:
  $M_2(T) - T \log T = O(T)$ as $T \to \infty$.
* `NumberTheory.SelbergStieltjesApery.zetaCriticalMeanSquare_isEquivalent`:
  $M_2(T) \sim T \log T$ as $T \to \infty$.
* `NumberTheory.SelbergStieltjesApery.integral_one_to_norm_zeta_two_sq_le` and
  `NumberTheory.SelbergStieltjesApery.not_criticalLine_meanSquare_asymptotic_at_two`:
  sharpness comparison at $\mathrm{Re}(s) = 2$, where the mean square is $O(T)$ rather than
  $T \log T + O(T)$.

Both `PaperLib.NumberTheory.LSeries.ZetaMeanSquare.VerticalMeanSquare` and
`PaperLib.NumberTheory.CriticalLineMoments.Defs` fail to compile in the current Lean
`v4.36.0` donor snapshot due to missing transitive `TauCeti` modules, so `zetaCriticalMeanSquare`
($\int_1^T |\zeta(1/2 + i t)|^2 \, dt$) is kept self-contained here under standard Lean axioms
(`0` external megatheorems).
-/

public section

namespace NumberTheory.SelbergStieltjesApery

open scoped BigOperators Topology Interval
open Filter MeasureTheory Set Asymptotics Complex

/-! ### 1. Definition, Derivative, and Strict Monotonicity of `zetaCriticalMeanSquare` -/

/-- The critical-line mean square integral
`∫ t in 1..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2`. -/
noncomputable def zetaCriticalMeanSquare (T : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2

/-- Unfolding lemma for `zetaCriticalMeanSquare`. -/
theorem zetaCriticalMeanSquare_def (T : ℝ) :
    zetaCriticalMeanSquare T =
      ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  rw [zetaCriticalMeanSquare]

/-- At `T = 1`, the critical-line mean square integral vanishes. -/
@[simp]
theorem zetaCriticalMeanSquare_one : zetaCriticalMeanSquare 1 = 0 := by
  simp [zetaCriticalMeanSquare]

private lemma criticalLine_ne_one (t : ℝ) :
    (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
  intro h; have hre := congrArg Complex.re h; simp at hre

private lemma continuous_norm_zeta_half_sq :
    Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
  have hline : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hzeta : Continuous (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_riemannZeta (criticalLine_ne_one t)).continuousAt.comp
        (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) hline.continuousAt
  exact (continuous_norm.comp hzeta).pow 2

/-- For `1 ≤ T`, the critical-line mean square `zetaCriticalMeanSquare T` is nonnegative. -/
theorem zetaCriticalMeanSquare_nonneg {T : ℝ} (hT : 1 ≤ T) :
    0 ≤ zetaCriticalMeanSquare T :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- The critical-line mean square is differentiable on `ℝ` with derivative
`‖riemannZeta (1 / 2 + T * I)‖ ^ 2`. -/
theorem hasDerivAt_zetaCriticalMeanSquare (T : ℝ) :
    HasDerivAt zetaCriticalMeanSquare
      (‖riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * Complex.I)‖ ^ 2) T :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_norm_zeta_half_sq.intervalIntegrable (1 : ℝ) T)
    continuous_norm_zeta_half_sq.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_norm_zeta_half_sq.continuousAt

/-- `zetaCriticalMeanSquare` is strictly increasing on `[1, ∞)`. -/
theorem zetaCriticalMeanSquare_strictMonoOn :
    StrictMonoOn zetaCriticalMeanSquare (Set.Ici (1 : ℝ)) := by
  intro a _ b _ hab
  have hsub : zetaCriticalMeanSquare b - zetaCriticalMeanSquare a =
      ∫ t in a..b, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [zetaCriticalMeanSquare_def, zetaCriticalMeanSquare_def]
    exact intervalIntegral.integral_interval_sub_left
      (continuous_norm_zeta_half_sq.intervalIntegrable (μ := volume) (1 : ℝ) b)
      (continuous_norm_zeta_half_sq.intervalIntegrable (μ := volume) (1 : ℝ) a)
  rw [← sub_pos, hsub]
  by_contra hle; push Not at hle
  have _hzero : ∫ t in a..b, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = 0 :=
    le_antisymm hle (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
  have hsupp : volume (Function.support
      (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ∩
      Set.Ioc a b) = 0 := by
    by_contra hpos
    have hlt := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (continuous_norm_zeta_half_sq.intervalIntegrable a b)).mpr
        ⟨hab, pos_iff_ne_zero.mpr hpos⟩
    linarith
  have hvanish : ∀ t ∈ Set.Ioo a b,
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0 := fun t ht ↦ by
    by_contra hne
    let f : ℝ → ℝ := fun u ↦ ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
    let U : Set ℝ := {u : ℝ | f u ≠ 0} ∩ Set.Ioo a b
    have hU_open : IsOpen U := (isOpen_ne.preimage continuous_norm_zeta_half_sq).inter isOpen_Ioo
    have hft : f t ≠ 0 := by simp only [f, ne_eq, sq_eq_zero_iff, norm_eq_zero]; exact hne
    have hU_pos : 0 < volume U := IsOpen.measure_pos volume hU_open ⟨t, ⟨hft, ht⟩⟩
    have hU_zero : volume U = 0 := measure_mono_null (fun u hu ↦ by
      dsimp only [U, f] at hu; exact ⟨hu.1, Set.Ioo_subset_Ioc_self hu.2⟩) hsupp
    exact hU_pos.ne' hU_zero
  let F : ℂ → ℂ := fun s ↦ (s - 1) * _root_.riemannZeta₀ s + 1
  have hF_eq : F = riemannZeta₁ := by ext s; simp [F, riemannZeta₁, add_comm]
  have hF_ana : AnalyticOnNhd ℂ F Set.univ :=
    hF_eq ▸ differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  let t₀ : ℝ := (a + b) / 2
  let z₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I
  let zseq : ℕ → ℂ := fun n ↦
    (1 / 2 : ℂ) + (((t₀ + (b - a) / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) * Complex.I
  have htend_nhds : Tendsto zseq atTop (𝓝[≠] z₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n h ↦ ?_⟩
    · have h1 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      have h0 : Tendsto (fun n : ℕ ↦ t₀ + (b - a) / (2 * ((n : ℝ) + 2))) atTop (𝓝 t₀) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
      have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
        fun_prop
      exact hcont.continuousAt.tendsto.comp h0
    · have him := congrArg Complex.im h
      dsimp only [zseq, z₀] at him
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero, add_zero] at him
      have hpos : 0 < (b - a) / (2 * ((n : ℝ) + 2)) := by positivity
      linarith
  have hzero_seq : ∀ n : ℕ, F (zseq n) = 0 := fun n ↦ by
    have ht_mem : t₀ + (b - a) / (2 * ((n : ℝ) + 2)) ∈ Set.Ioo a b := by
      have hpos : 0 < (b - a) / (2 * ((n : ℝ) + 2)) := by positivity
      have hle : (b - a) / (2 * ((n : ℝ) + 2)) < (b - a) / 2 := by gcongr; linarith
      dsimp only [t₀]; constructor <;> linarith
    have hmul := riemannZeta_eq_inv_sub_mul (criticalLine_ne_one (t₀ + (b - a) / (2 * ((n : ℝ) +
      2))))
    change riemannZeta (zseq n) = _ at hmul
    rw [hvanish _ ht_mem] at hmul
    have hsub_ne : zseq n - 1 ≠ 0 := by
      simpa [zseq] using sub_ne_zero.mpr (criticalLine_ne_one (t₀ + (b - a) / (2 * ((n : ℝ) + 2))))
    have h1 := congrArg ((zseq n - 1) * ·) hmul
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul] at h1
    rw [hF_eq]; exact h1.symm
  have h1 := hF_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z₀) (htend_nhds.frequently (Frequently.of_forall hzero_seq)) (Set.mem_univ 1)
  rw [hF_eq, riemannZeta₁_one] at h1; exact one_ne_zero h1

/-! ### 2. Critical-Line Dirichlet Polynomial Approximation -/

private lemma ofReal_sin_eq_exp_sub_exp (x : ℝ) :
    (Real.sin x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * ((-x : ℝ) : ℂ))) /
        (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin,
    show -(x : ℂ) * Complex.I = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
    mul_comm (x : ℂ) Complex.I]
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

private lemma cpow_neg_half_sub_one_mul_sin_eq {u t a : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) * (Real.sin (a * u) : ℂ) =
      (1 / (2 * Complex.I)) *
        (((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((a * u - t * Real.log u : ℝ) : ℂ)) -
          ((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((-a * u - t * Real.log u : ℝ) : ℂ))) := by
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hcpow : (u : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) =
      ((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-t * Real.log u : ℝ) : ℂ)) := by
    rw [show -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1 =
        ((-3 / 2 : ℝ) : ℂ) + ((-(t : ℂ)) * Complex.I) by push_cast; ring,
      Complex.cpow_add _ _ hu_ne, ← Complex.ofReal_cpow hu.le,
      Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu.le]
    congr 1; congr 1; push_cast; ring
  rw [hcpow, ofReal_sin_eq_exp_sub_exp]
  have hadd (c : ℝ) :
      Complex.exp (Complex.I * ((-t * Real.log u : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c * u : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((c * u - t * Real.log u : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul_sub :
      ((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-t * Real.log u : ℝ) : ℂ)) *
        ((Complex.exp (Complex.I * ((a * u : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((-(a * u) : ℝ) : ℂ))) / (2 * Complex.I)) =
      (1 / (2 * Complex.I)) *
        (((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((-t * Real.log u : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((a * u : ℝ) : ℂ))) -
          ((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((-t * Real.log u : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((-a) * u : ℝ) : ℂ)))) := by
    push_cast; ring
  rw [hmul_sub, hadd a, hadd (-a)]

private lemma contDiffOn_rpow_neg_three_halves_complex {a b : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (fun u : ℝ ↦ ((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) (Set.Icc a b) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn fun _ hu ↦
    (Real.contDiffAt_rpow_const_of_ne (ha.trans_le hu.1).ne').contDiffWithinAt

private lemma integral_norm_deriv_rpow_neg_three_halves_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, ‖deriv (fun x : ℝ ↦ ((x ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) u‖) ≤ a ^ (-3 / 2 : ℝ) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      ‖deriv (fun x : ℝ ↦ ((x ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) u‖ =
        (3 / 2 : ℝ) * u ^ (-5 / 2 : ℝ) := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := ha.trans_le hu.1
    have hd := (Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hu_pos.ne')).ofReal_comp
    rw [hd.deriv, Complex.norm_real, Real.norm_eq_abs,
      show (-3 / 2 - 1 : ℝ) = -5 / 2 by ring, abs_mul,
      abs_of_neg (by norm_num : (-3 / 2 : ℝ) < 0),
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    norm_num
  have hftc : (∫ u in a..b, (3 / 2 : ℝ) * u ^ (-5 / 2 : ℝ)) =
      -(b ^ (-3 / 2 : ℝ)) - -(a ^ (-3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(x ^ (-3 / 2 : ℝ))) (fun u hu ↦ ?_) ?_
    · rw [Set.uIcc_of_le hab] at hu
      have hu_pos : 0 < u := ha.trans_le hu.1
      convert (Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hu_pos.ne')).neg using 1
      rw [show (-3 / 2 - 1 : ℝ) = -5 / 2 by ring]; ring
    · refine ContinuousOn.intervalIntegrable_of_Icc hab fun u hu ↦ ?_
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const u (-5 / 2 : ℝ)
        (Or.inl (ha.trans_le hu.1).ne'))).continuousWithinAt
  rw [intervalIntegral.integral_congr hderiv, hftc]
  linarith [Real.rpow_nonneg (ha.trans_le hab).le (-3 / 2 : ℝ)]

private lemma contDiffOn_linear_sub_mul_log {a b c t : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 2 (fun u : ℝ ↦ c * u - t * Real.log u) (Set.Icc a b) :=
  (contDiff_const.mul contDiff_id).contDiffOn.sub fun _ hu ↦
    (contDiffAt_const.mul (Real.contDiffAt_log.mpr (ha.trans_le hu.1).ne')).contDiffWithinAt

private lemma deriv_linear_sub_mul_log {c t u : ℝ} (hu : 0 < u) :
    deriv (fun x : ℝ ↦ c * x - t * Real.log x) u = c - t / u := by
  have hd : HasDerivAt (fun x : ℝ ↦ c * x - t * Real.log x) (c - t * u⁻¹) u := by
    simpa [mul_one] using
      ((hasDerivAt_id u).const_mul c).fun_sub ((Real.hasDerivAt_log hu.ne').const_mul t)
  rw [hd.deriv, div_eq_mul_inv]

private lemma monotoneOn_deriv_linear_sub_mul_log {a b c t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    MonotoneOn (deriv (fun u : ℝ ↦ c * u - t * Real.log u)) (Set.Icc a b) := by
  intro u hu v hv huv
  have hu_pos : 0 < u := ha.trans_le hu.1
  rw [deriv_linear_sub_mul_log hu_pos, deriv_linear_sub_mul_log (ha.trans_le hv.1)]
  linarith [div_le_div_of_nonneg_left ht hu_pos huv]

private lemma norm_integral_cpow_mul_sin_Ioi_le {T : ℝ} {N : ℕ} (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc T (2 * T)) (k : ℕ) :
    ‖∫ u in Set.Ioi (N : ℝ),
        (u : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
          (Real.sin (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ)‖ ≤
      6 * T ^ (-3 / 2 : ℝ) / (Real.pi * ((k : ℝ) + 1)) := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let a_k : ℝ := 2 * Real.pi * ((k : ℝ) + 1)
  have ha_pos : 0 < a_k := by positivity
  have hs0 : 0 < s.re := by simp [s]
  have hs1 : s.re < 1 := by simp [s]; norm_num
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by linarith) hTN
  have hint_oi : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1) * (Real.sin (a_k * u) : ℂ)) (Set.Ioi (N : ℝ)) :=
    (PaperLib.RiemannSiegel.integrableOn_cpow_neg_sub_one_mul_sin_Ioi hs0 hs1 ha_pos).mono_set
      (Set.Ioi_subset_Ioi hN_pos.le)
  have htend : Tendsto (fun M : ℝ ↦ ∫ u in (N : ℝ)..M,
        (u : ℂ) ^ (-s - 1) * (Real.sin (a_k * u) : ℂ)) atTop
      (𝓝 (∫ u in Set.Ioi (N : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (a_k * u) : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint_oi tendsto_id
  refine le_of_tendsto htend.norm ?_
  filter_upwards [Filter.eventually_ge_atTop (N : ℝ)] with M hNM
  let g : ℝ → ℂ := fun u ↦ ((u ^ (-3 / 2 : ℝ) : ℝ) : ℂ)
  let φ₁ : ℝ → ℝ := fun u ↦ a_k * u - t * Real.log u
  let φ₂ : ℝ → ℝ := fun u ↦ -a_k * u - t * Real.log u
  have hg : ContDiffOn ℝ 1 g (Set.Icc (N : ℝ) M) :=
    contDiffOn_rpow_neg_three_halves_complex hN_pos
  have hM_bd : ∀ u ∈ Set.Icc (N : ℝ) M, ‖g u‖ ≤ T ^ (-3 / 2 : ℝ) := fun u hu ↦ by
    have hu_pos : 0 < u := hN_pos.trans_le hu.1
    rw [show ‖g u‖ = |u ^ (-3 / 2 : ℝ)| by simp [g, Complex.norm_real, Real.norm_eq_abs],
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (hTN.trans hu.1) (by norm_num)
  have hV_bd : (∫ u in (N : ℝ)..M, ‖deriv g u‖) ≤ T ^ (-3 / 2 : ℝ) :=
    (integral_norm_deriv_rpow_neg_three_halves_le hN_pos hNM).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith) hTN (by norm_num))
  have hδ : 0 < Real.pi * ((k : ℝ) + 1) := by positivity
  have ht_nn : 0 ≤ t := by linarith [ht.1]
  have hφ₁_lb : ∀ u ∈ Set.Icc (N : ℝ) M, Real.pi * ((k : ℝ) + 1) ≤ |deriv φ₁ u| := fun u hu ↦ by
    have hu_pos : 0 < u := hN_pos.trans_le hu.1
    rw [deriv_linear_sub_mul_log hu_pos]
    have htu : t / u ≤ 2 := (div_le_iff₀ hu_pos).mpr (by have := hTN.trans hu.1; linarith [ht.2])
    have _hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpi_k : 3 ≤ Real.pi * ((k : ℝ) + 1) := by nlinarith [Real.pi_gt_three]
    exact (by dsimp only [a_k]; linarith : Real.pi * ((k : ℝ) + 1) ≤ a_k - t / u).trans
      (le_abs_self _)
  have hφ₂_lb : ∀ u ∈ Set.Icc (N : ℝ) M, Real.pi * ((k : ℝ) + 1) ≤ |deriv φ₂ u| := fun u hu ↦ by
    have hu_pos : 0 < u := hN_pos.trans_le hu.1
    rw [deriv_linear_sub_mul_log hu_pos]
    have htu : 0 ≤ t / u := div_nonneg ht_nn hu_pos.le
    have _hneg_val : -a_k - t / u ≤ -(Real.pi * ((k : ℝ) + 1)) := by
      dsimp only [a_k]; linarith [Real.pi_pos]
    rw [abs_of_nonpos (by linarith)]; linarith
  have hosc₁ := PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_monotone_deriv
    hNM hδ hg hM_bd hV_bd (contDiffOn_linear_sub_mul_log hN_pos)
    (Or.inl (monotoneOn_deriv_linear_sub_mul_log hN_pos ht_nn)) hφ₁_lb
  have hosc₂ := PaperLib.RiemannSiegel.norm_integral_mul_exp_I_le_of_monotone_deriv
    hNM hδ hg hM_bd hV_bd (contDiffOn_linear_sub_mul_log hN_pos)
    (Or.inl (monotoneOn_deriv_linear_sub_mul_log hN_pos ht_nn)) hφ₂_lb
  have hcongr : ∫ u in (N : ℝ)..M, (u : ℂ) ^ (-s - 1) * (Real.sin (a_k * u) : ℂ) =
      (1 / (2 * Complex.I)) *
        ((∫ u in (N : ℝ)..M, g u * Complex.exp (Complex.I * (φ₁ u : ℂ))) -
          (∫ u in (N : ℝ)..M, g u * Complex.exp (Complex.I * (φ₂ u : ℂ)))) := by
    have hc (c : ℝ) : IntervalIntegrable
        (fun u : ℝ ↦ g u * Complex.exp (Complex.I * ((c * u - t * Real.log u : ℝ) : ℂ)))
        volume (N : ℝ) M :=
      (hg.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (contDiffOn_linear_sub_mul_log hN_pos).continuousOn)))).intervalIntegrable_of_Icc hNM
    rw [← intervalIntegral.integral_sub (hc a_k) (hc (-a_k)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hNM] at hu
    exact cpow_neg_half_sub_one_mul_sin_eq (hN_pos.trans_le hu.1)
  rw [hcongr, norm_mul, show ‖(1 / (2 * Complex.I) : ℂ)‖ = 1 / 2 by simp]
  have htri := (norm_sub_le _ _).trans (add_le_add hosc₁ hosc₂)
  calc (1 / 2 : ℝ) * ‖(∫ u in (N : ℝ)..M, g u * Complex.exp (Complex.I * (φ₁ u : ℂ))) -
        (∫ u in (N : ℝ)..M, g u * Complex.exp (Complex.I * (φ₂ u : ℂ)))‖
      ≤ (1 / 2 : ℝ) * ((4 * T ^ (-3 / 2 : ℝ) + 2 * T ^ (-3 / 2 : ℝ)) /
            (Real.pi * ((k : ℝ) + 1)) +
          (4 * T ^ (-3 / 2 : ℝ) + 2 * T ^ (-3 / 2 : ℝ)) / (Real.pi * ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
    _ = 6 * T ^ (-3 / 2 : ℝ) / (Real.pi * ((k : ℝ) + 1)) := by ring

/-- **Critical-line Dirichlet polynomial approximation**: uniformly for `1 ≤ T`,
`T ≤ N ≤ 3 * T`, and `t ∈ [T, 2T]`,
`‖ζ(1/2 + i t) - ∑_{n=1}^N n^{-(1/2 + i t)}‖ ≤ C * T^{-1/2}`. -/
theorem zeta_criticalLine_dirichletPoly_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ), 1 ≤ T → T ≤ (N : ℝ) → (N : ℝ) ≤ 3 * T →
      ∀ t ∈ Set.Icc T (2 * T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) -
          ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
            C * T ^ (-(1 / 2 : ℝ)) := by
  refine ⟨6, by norm_num, fun T N hT hTN hN3 t ht ↦ ?_⟩
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs0 : 0 < s.re := by simp [s]
  have hs1 : s.re < 1 := by simp [s]; norm_num
  have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hT_pos : 0 < T := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hT_pos hTN
  obtain ⟨_, hrep⟩ :=
    PaperLib.RiemannSiegel.riemannZeta_sub_sum_Icc_eq_tsum_sin_integral hs0 hs1 hN1
  have h1 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    have hnum : ‖(N : ℂ) ^ (1 - s)‖ ≤ (3 * T) ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos,
        show (1 - s).re = 1 / 2 by simp [s]; norm_num]
      exact Real.rpow_le_rpow hN_pos.le hN3 (by norm_num)
    have hden : T ≤ ‖s - 1‖ := by
      have him := Complex.abs_im_le_norm (s - 1)
      rw [show (s - 1).im = t by simp [s], abs_of_nonneg (by linarith [ht.1])] at him
      exact ht.1.trans him
    rw [norm_div]
    have hdiv_T : T ^ (1 / 2 : ℝ) / T = T ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT_pos]; norm_num
    have hpow_eq : (3 * T) ^ (1 / 2 : ℝ) / T = (3 : ℝ) ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hT_pos.le, mul_div_assoc, hdiv_T]
    have h3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (div_le_div₀ (by positivity) hnum hT_pos hden).trans
      (hpow_eq ▸ mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hT_pos.le _))
  have h2 : ‖(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, show (-s).re = -(1 / 2 : ℝ) by simp [s] ]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hT_pos hTN (by norm_num)) (by norm_num)
  let term : ℕ → ℂ := fun k ↦
    (s / (Real.pi * (k + 1 : ℂ))) *
      ∫ u in Set.Ioi (N : ℝ),
        (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (k + 1 : ℝ) * u) : ℂ)
  have hs_norm : ‖s‖ ≤ 3 * T := by
    have htri := norm_add_le (1 / 2 : ℂ) ((t : ℂ) * Complex.I)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one] at htri
    norm_num at htri
    rw [abs_of_nonneg (by linarith [ht.1])] at htri
    exact htri.trans (by linarith [ht.2])
  have hterm_bd : ∀ k : ℕ, ‖term k‖ ≤
      (18 / Real.pi ^ 2) * T ^ (-(1 / 2 : ℝ)) * (1 / ((k : ℝ) + 1) ^ 2) := fun k ↦ by
    have hpi_k : 0 < Real.pi * ((k : ℝ) + 1) := by positivity
    have hden_norm : ‖(Real.pi : ℂ) * (k + 1 : ℂ)‖ = Real.pi * ((k : ℝ) + 1) := by
      rw [show (Real.pi : ℂ) * (k + 1 : ℂ) = ((Real.pi * ((k : ℝ) + 1) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi_k]
    have hmul_bd : ‖term k‖ ≤
        (3 * T / (Real.pi * ((k : ℝ) + 1))) *
          (6 * T ^ (-3 / 2 : ℝ) / (Real.pi * ((k : ℝ) + 1))) := by
      dsimp only [term]; rw [norm_mul, norm_div, hden_norm]
      exact mul_le_mul (div_le_div_of_nonneg_right hs_norm hpi_k.le)
        (norm_integral_cpow_mul_sin_Ioi_le hT hTN ht k) (norm_nonneg _) (by positivity)
    have hT_pow : T * T ^ (-3 / 2 : ℝ) = T ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT_pos]; norm_num
    calc ‖term k‖ ≤ (3 * T / (Real.pi * ((k : ℝ) + 1))) *
          (6 * T ^ (-3 / 2 : ℝ) / (Real.pi * ((k : ℝ) + 1))) := hmul_bd
      _ = (18 / Real.pi ^ 2) * (T * T ^ (-3 / 2 : ℝ)) * (1 / ((k : ℝ) + 1) ^ 2) := by
          field_simp [Real.pi_ne_zero, show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      _ = (18 / Real.pi ^ 2) * T ^ (-(1 / 2 : ℝ)) * (1 / ((k : ℝ) + 1) ^ 2) := by rw [hT_pow]
  have hzeta2 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
    simpa [Finset.sum_range_one] using h
  have hbound_hasSum : HasSum
      (fun k : ℕ ↦ (18 / Real.pi ^ 2) * T ^ (-(1 / 2 : ℝ)) * (1 / ((k : ℝ) + 1) ^ 2))
      (3 * T ^ (-(1 / 2 : ℝ))) := by
    convert hzeta2.mul_left ((18 / Real.pi ^ 2) * T ^ (-(1 / 2 : ℝ))) using 1
    field_simp [Real.pi_ne_zero]; ring
  have h3 : ‖∑' k : ℕ, term k‖ ≤ 3 * T ^ (-(1 / 2 : ℝ)) := by
    have hsum_norm : Summable (fun k : ℕ ↦ ‖term k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hbound_hasSum.summable
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    rw [← hbound_hasSum.tsum_eq]
    exact Summable.tsum_le_tsum hterm_bd hsum_norm hbound_hasSum.summable
  change ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 6 * T ^ (-(1 / 2 : ℝ))
  rw [hrep]
  have hsub := norm_sub_le ((N : ℂ) ^ (1 - s) / (s - 1)) ((1 / 2 : ℂ) * (N : ℂ) ^ (-s))
  have hadd := norm_add_le ((N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s))
    (∑' k : ℕ, term k)
  change ‖(N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + ∑' k : ℕ, term k‖ ≤
    6 * T ^ (-(1 / 2 : ℝ))
  have hrpow_nonneg : 0 ≤ T ^ (-(1 / 2 : ℝ)) := by positivity
  linarith

/-! ### 3. Dyadic Mean Square of Critical-Line Dirichlet Polynomials -/

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx]
  norm_num [Real.rpow_neg_one]

private def dyadicBlock (N k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n ↦ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)

private lemma dyadicBlock_pairwiseDisjoint (N : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dyadicBlock N) := by
  intro j _ k _ hjk
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro n hn_j hn_k
  simp only [dyadicBlock, Finset.mem_filter] at hn_j hn_k
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have := Nat.pow_le_pow_right (by norm_num : 2 > 0) hlt; omega
  · have := Nat.pow_le_pow_right (by norm_num : 2 > 0) hgt; omega

private lemma biUnion_dyadicBlock_eq (N : ℕ) :
    (Finset.range (Nat.log 2 N + 1)).biUnion (dyadicBlock N) = Finset.Icc 1 N := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, dyadicBlock, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨_, _, h1, _⟩ ↦ h1, fun ⟨hn1, hnN⟩ ↦ ⟨Nat.log 2 n, ?_, ⟨hn1, hnN⟩, ?_⟩⟩
  · exact Nat.lt_succ_of_le (Nat.log_mono_right hnN)
  · exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two n⟩

private lemma dyadicBlock_card_le (N k : ℕ) : (dyadicBlock N k).card ≤ 2 ^ k := by
  have hsub : dyadicBlock N k ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := fun n hn ↦ by
    simp only [dyadicBlock, Finset.mem_filter] at hn; exact Finset.mem_Ico.mpr hn.2
  have hcard := Finset.card_le_card hsub
  rwa [Nat.card_Ico, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega] at hcard

private lemma sum_dyadicBlock_one_div_le (N k : ℕ) :
    ∑ n ∈ dyadicBlock N k, (1 : ℝ) / (n : ℝ) ≤ 1 := by
  have hle : ∀ n ∈ dyadicBlock N k, (1 : ℝ) / (n : ℝ) ≤ 1 / (2 : ℝ) ^ k := fun n hn ↦ by
    simp only [dyadicBlock, Finset.mem_filter] at hn
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn.2.1)
  calc ∑ n ∈ dyadicBlock N k, (1 : ℝ) / (n : ℝ)
      ≤ ∑ _n ∈ dyadicBlock N k, (1 : ℝ) / (2 : ℝ) ^ k := Finset.sum_le_sum hle
    _ = ((dyadicBlock N k).card : ℝ) * (1 / (2 : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (1 / (2 : ℝ) ^ k) := by gcongr; exact_mod_cast dyadicBlock_card_le N k
    _ = 1 := by field_simp

private lemma sum_dyadicBlock_rpow_neg_half_le (N k : ℕ) :
    ∑ n ∈ dyadicBlock N k, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt 2) ^ k := by
  have hle : ∀ n ∈ dyadicBlock N k,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := fun n hn ↦ by
    simp only [dyadicBlock, Finset.mem_filter] at hn
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn.2.1) (by norm_num)
  have hsq : (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k = (2 : ℝ) ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hpow_eq : (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2) ^ k := by
    have hinv : ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) = ((Real.sqrt 2) ^ k)⁻¹ := by
      rw [← hsq, ← sq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]
    rw [hinv, ← hsq, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  calc ∑ n ∈ dyadicBlock N k, (n : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ ∑ _n ∈ dyadicBlock N k, ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hle
    _ = ((dyadicBlock N k).card : ℝ) * ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := by
        gcongr; exact_mod_cast dyadicBlock_card_le N k
    _ = (Real.sqrt 2) ^ k := hpow_eq

private lemma isWellSpaced_log_of_lt_upper {S : Finset ℕ} {B : ℝ} (hB : 0 < B)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ B) :
    AnalyticNumberTheory.IsWellSpaced (fun n : ↥S ↦ Real.log (n : ℝ)) (1 / B) := by
  refine ⟨by positivity, fun m n hmn ↦ ?_⟩
  change (1 : ℝ) / B ≤ |Real.log (m.1 : ℝ) - Real.log (n.1 : ℝ)|
  have hm := hS m.1 m.2; have hn := hS n.1 n.2
  have hne : m.1 ≠ n.1 := fun h ↦ hmn (Subtype.ext h)
  wlog hlt : m.1 < n.1 generalizing m n
  · rw [abs_sub_comm]
    exact this n m hmn.symm hn hm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hm_pos : (0 : ℝ) < m.1 := by exact_mod_cast hm.1
  have hn_pos : (0 : ℝ) < n.1 := by exact_mod_cast hn.1
  have hlog : Real.log ((m.1 : ℝ) / n.1) ≤ (m.1 : ℝ) / n.1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
  rw [Real.log_div hm_pos.ne' hn_pos.ne'] at hlog
  have hmn_diff : (1 : ℝ) ≤ (n.1 : ℝ) - m.1 := by
    have hsub_nat : (1 : ℝ) ≤ ((n.1 - m.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n.1 - m.1)
    rwa [Nat.cast_sub hlt.le] at hsub_nat
  have h1 : (1 : ℝ) / B ≤ 1 / (n.1 : ℝ) := one_div_le_one_div_of_le hn_pos hn.2
  have h2 : 1 / (n.1 : ℝ) ≤ ((n.1 : ℝ) - m.1) / n.1 := div_le_div_of_nonneg_right hmn_diff hn_pos.le
  have h3 : ((n.1 : ℝ) - m.1) / n.1 = 1 - (m.1 : ℝ) / n.1 := by field_simp
  exact (by linarith : (1 : ℝ) / B ≤ Real.log (n.1 : ℝ) - Real.log (m.1 : ℝ)).trans
    (by rw [abs_sub_comm]; exact le_abs_self _)

private noncomputable def dirichletWeight (u : ℝ) (n : ℕ) : ℂ :=
  (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((u * Real.log n : ℝ) : ℂ))

private lemma norm_dirichletWeight {u : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ‖dirichletWeight u n‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [dirichletWeight]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    show -Complex.I * ((u * Real.log n : ℝ) : ℂ) = ((-(u * Real.log n) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_dirichletWeight_sq {u : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ‖dirichletWeight u n‖ ^ 2 = (1 : ℝ) / (n : ℝ) := by
  rw [norm_dirichletWeight hn, rpow_neg_half_sq (by positivity), one_div]

private lemma dirichletWeight_mul_conj_eq {u : ℝ} {m n : ℕ} :
    dirichletWeight u m * star (dirichletWeight u n) =
      ((((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (u : ℂ)) := by
  dsimp only [dirichletWeight]
  have hstar : (starRingEnd ℂ) (Complex.exp (-Complex.I * ((u * Real.log n : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((u * Real.log n : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring_nf
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, hstar]
  have hexp : Complex.exp (-Complex.I * ((u * Real.log m : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((u * Real.log n : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (u : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul :
      (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((u * Real.log m : ℝ) : ℂ)) *
          ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((u * Real.log n : ℝ) : ℂ))) =
        (((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ((u * Real.log m : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((u * Real.log n : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hmul, hexp]

private lemma cpow_neg_half_sub_I_mul_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) = dirichletWeight t n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  rw [show -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((-(t : ℂ)) * Complex.I) by push_cast; ring,
    Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hn_pos.le]
  dsimp only [dirichletWeight]; congr 1; congr 1; push_cast; ring

private noncomputable def hilbertLogSum (u : ℝ) (S₁ S₂ : Finset ℕ) : ℂ :=
  ∑ m ∈ S₁, ∑ n ∈ S₂, dirichletWeight u m * star (dirichletWeight u n) *
    (AnalyticNumberTheory.hilbertKernel (fun k : ℕ ↦ Real.log (k : ℝ)) m n : ℂ)

private lemma integral_dirichletPoly_norm_sq_eq {T : ℝ} {N : ℕ} :
    ∫ t in T..(2 * T),
        ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 =
      T * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) +
        (Complex.I * (hilbertLogSum (2 * T) (Finset.Icc 1 N) (Finset.Icc 1 N) -
          hilbertLogSum T (Finset.Icc 1 N) (Finset.Icc 1 N))).re := by
  let I := Finset.Icc 1 N
  let logK := AnalyticNumberTheory.hilbertKernel (fun k : ℕ ↦ Real.log (k : ℝ))
  let f : ℕ → ℕ → ℝ → ℂ := fun m n t ↦ dirichletWeight t m * star (dirichletWeight t n)
  have hf_cont : ∀ m n : ℕ, Continuous (f m n) := fun m n ↦
    (by fun_prop : Continuous fun t : ℝ ↦
      ((((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ))).congr
      fun t ↦ dirichletWeight_mul_conj_eq.symm
  have hnorm_sq_eq : ∀ t : ℝ,
      ((‖∑ n ∈ I, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ n ∈ I, f m n t := fun t ↦ by
    have hsum_eq : ∑ n ∈ I, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        ∑ n ∈ I, dirichletWeight t n :=
      Finset.sum_congr rfl fun n hn ↦ cpow_neg_half_sub_I_mul_eq (Finset.mem_Icc.mp hn).1 t
    rw [hsum_eq, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  have hint_norm : IntervalIntegrable
      (fun t : ℝ ↦ ∑ m ∈ I, ∑ n ∈ I, f m n t) volume T (2 * T) :=
    (continuous_finsetSum I fun m _ ↦
      continuous_finsetSum I fun n _ ↦ hf_cont m n).intervalIntegrable T (2 * T)
  have hre_int : ∫ t in T..(2 * T),
        ‖∑ n ∈ I, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 =
      (∫ t in T..(2 * T), ∑ m ∈ I, ∑ n ∈ I, f m n t).re := by
    have h1 := Complex.reCLM.intervalIntegral_comp_comm hint_norm
    dsimp only [Complex.reCLM_apply] at h1; rw [← h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h2 := congrArg Complex.re (hnorm_sq_eq t)
    rw [Complex.ofReal_re] at h2
    exact h2
  have hint_double : ∫ t in T..(2 * T), ∑ m ∈ I, ∑ n ∈ I, f m n t =
      ∑ m ∈ I, ∑ n ∈ I, ∫ t in T..(2 * T), f m n t := by
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      (continuous_finsetSum I fun n _ ↦ hf_cont m n).intervalIntegrable T (2 * T)]
    exact Finset.sum_congr rfl fun m _ ↦
      intervalIntegral.integral_finsetSum fun n _ ↦ (hf_cont m n).intervalIntegrable T (2 * T)
  have hterm_int : ∀ m ∈ I, ∀ n ∈ I,
      ∫ t in T..(2 * T), f m n t =
        (if m = n then ((T * ((1 : ℝ) / (m : ℝ)) : ℝ) : ℂ) else 0) +
          Complex.I * ((dirichletWeight (2 * T) m * star (dirichletWeight (2 * T) n) -
            dirichletWeight T m * star (dirichletWeight T n)) * (logK m n : ℂ)) := by
    intro m hm n hn
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    by_cases hmn : m = n
    · subst hmn
      simp only [ite_true, logK, AnalyticNumberTheory.hilbertKernel_self, Complex.ofReal_zero,
        mul_zero, add_zero]
      have hconst : ∀ t : ℝ, f m m t = (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ) := fun t ↦ by
        dsimp only [f]
        rw [dirichletWeight_mul_conj_eq, sub_self, Complex.ofReal_zero, mul_zero, zero_mul,
          Complex.exp_zero, mul_one, ← Real.rpow_add hm_pos,
          show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, one_div]
      simp_rw [hconst, intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
    · simp only [hmn, ite_false, zero_add]
      let c : ℂ := Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ)
      have hlog_ne : Real.log n - Real.log m ≠ 0 := fun heq ↦ by
        have hnm : (n : ℝ) = (m : ℝ) := by
          rw [← Real.exp_log hn_pos, ← Real.exp_log hm_pos, sub_eq_zero.mp heq]
        exact hmn (Nat.cast_injective hnm.symm)
      have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlog_ne)
      have hcongr : ∀ t : ℝ, f m n t =
          ((((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            Complex.exp (c * (t : ℂ)) := fun t ↦ dirichletWeight_mul_conj_eq
      simp_rw [hcongr, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc_ne]
      have hinv : c⁻¹ = Complex.I * (logK m n : ℂ) := by
        have hsub_ne : ((Real.log m - Real.log n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr fun h ↦ hlog_ne (by linarith)
        rw [show logK m n = (Real.log (m : ℝ) - Real.log (n : ℝ))⁻¹ from
          AnalyticNumberTheory.hilbertKernel_of_ne _ hmn,
          show c = -Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ) by
            dsimp only [c]; push_cast; ring, Complex.ofReal_inv]
        apply inv_eq_of_mul_eq_one_right
        field_simp [hsub_ne]; rw [Complex.I_sq]; ring
      have hnum (u : ℝ) :
          ((((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            Complex.exp (c * (u : ℂ)) = dirichletWeight u m * star (dirichletWeight u n) :=
        dirichletWeight_mul_conj_eq.symm
      rw [div_eq_mul_inv _ c, hinv]
      calc ((((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            ((Complex.exp (c * ((2 * T : ℝ) : ℂ)) - Complex.exp (c * (T : ℂ))) *
              (Complex.I * (logK m n : ℂ)))
          = Complex.I *
              ((((((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
                  Complex.exp (c * ((2 * T : ℝ) : ℂ)) -
                ((((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
                  Complex.exp (c * (T : ℂ))) * (logK m n : ℂ)) := by ring
        _ = _ := by rw [hnum (2 * T), hnum T]
  rw [hre_int, hint_double]
  have hdiag : (∑ m ∈ I, ∑ n ∈ I, if m = n then ((T * ((1 : ℝ) / (m : ℝ)) : ℝ) : ℂ) else 0) =
      ((T * (∑ n ∈ I, (1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hm h ] ]
    push_cast; rw [Finset.mul_sum]
  have hoff :
      (∑ m ∈ I, ∑ n ∈ I,
        Complex.I * ((dirichletWeight (2 * T) m * star (dirichletWeight (2 * T) n) -
          dirichletWeight T m * star (dirichletWeight T n)) * (logK m n : ℂ))) =
        Complex.I * (hilbertLogSum (2 * T) I I - hilbertLogSum T I I) := by
    dsimp only [hilbertLogSum, logK]; simp_rw [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  have hsum_split :
      (∑ m ∈ I, ∑ n ∈ I, ∫ t in T..(2 * T), f m n t) =
        ((T * (∑ n ∈ I, (1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) +
          Complex.I * (hilbertLogSum (2 * T) I I - hilbertLogSum T I I) := by
    rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hterm_int m hm n hn]
    simp_rw [Finset.sum_add_distrib]; rw [hdiag, hoff]
  rw [hsum_split]; simp [hilbertLogSum, I]

private lemma norm_hilbertLogSum_pair_le {u : ℝ} {S₁ S₂ : Finset ℕ} {B : ℝ} (hB : 0 < B)
    (hS₁ : ∀ n ∈ S₁, 1 ≤ n ∧ (n : ℝ) ≤ B) (hS₂ : ∀ n ∈ S₂, 1 ≤ n ∧ (n : ℝ) ≤ B)
    (hsum₁ : ∑ n ∈ S₁, (1 : ℝ) / (n : ℝ) ≤ 1) (hsum₂ : ∑ n ∈ S₂, (1 : ℝ) / (n : ℝ) ≤ 1) :
    ‖hilbertLogSum u S₁ S₂‖ ≤ Real.pi * B := by
  classical
  let U : Finset ℕ := S₁ ∪ S₂
  have hf_ws := isWellSpaced_log_of_lt_upper hB fun n hn ↦
    (Finset.mem_union.mp hn).elim (hS₁ n) (hS₂ n)
  let x : ↥U → ℂ := fun m ↦ if m.1 ∈ S₁ then dirichletWeight u m.1 else 0
  let y : ↥U → ℂ := fun n ↦ if n.1 ∈ S₂ then dirichletWeight u n.1 else 0
  let kerU : ↥U → ↥U → ℝ := AnalyticNumberTheory.hilbertKernel (fun z : ↥U ↦ Real.log (z.1 : ℝ))
  let kerN : ℕ → ℕ → ℝ := AnalyticNumberTheory.hilbertKernel (fun k : ℕ ↦ Real.log (k : ℝ))
  have hker : ∀ m n : ↥U, kerU m n = kerN m.1 n.1 := fun m n ↦ by
    by_cases hmn : m = n
    · subst hmn; simp [kerU, kerN]
    · exact (AnalyticNumberTheory.hilbertKernel_of_ne (fun z : ↥U ↦ Real.log (z.1 : ℝ)) hmn).trans
        (AnalyticNumberTheory.hilbertKernel_of_ne (fun k : ℕ ↦ Real.log (k : ℝ))
          (fun h ↦ hmn (Subtype.ext h))).symm
  have hsum_eq : hilbertLogSum u S₁ S₂ =
      ∑ m : ↥U, ∑ n : ↥U, x m * star (y n) * (kerU m n : ℂ) := by
    dsimp only [hilbertLogSum]; simp_rw [hker]
    have hf2 : U.filter (· ∈ S₂) = S₂ := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]; exact Finset.subset_union_right
    have hf1 : U.filter (· ∈ S₁) = S₁ := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]; exact Finset.subset_union_left
    have h1 : ∀ m ∈ U,
        (∑ n ∈ U, (if m ∈ S₁ then dirichletWeight u m else 0) *
            star (if n ∈ S₂ then dirichletWeight u n else 0) * (kerN m n : ℂ)) =
          if m ∈ S₁ then ∑ n ∈ S₂, dirichletWeight u m * star (dirichletWeight u n) *
            (kerN m n : ℂ) else 0 := fun m _ ↦ by
      by_cases hm : m ∈ S₁
      · simp only [hm, ite_true]
        rw [show (∑ n ∈ U, dirichletWeight u m *
            star (if n ∈ S₂ then dirichletWeight u n else 0) * (kerN m n : ℂ)) =
            ∑ n ∈ U, if n ∈ S₂ then dirichletWeight u m * star (dirichletWeight u n) *
              (kerN m n : ℂ) else 0 from Finset.sum_congr rfl fun n _ ↦ by
            by_cases hn : n ∈ S₂ <;> simp [hn],
          ← Finset.sum_filter, hf2]
      · simp [hm]
    have houter : (∑ m ∈ U, ∑ n ∈ U,
          (if m ∈ S₁ then dirichletWeight u m else 0) *
            star (if n ∈ S₂ then dirichletWeight u n else 0) * (kerN m n : ℂ)) =
        ∑ m ∈ S₁, ∑ n ∈ S₂, dirichletWeight u m * star (dirichletWeight u n) * (kerN m n : ℂ) := by
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, hf1]
    rw [← houter]
    conv_rhs =>
      rw [Finset.sum_coe_sort U fun m ↦ ∑ n : ↥U,
        (if m ∈ S₁ then dirichletWeight u m else 0) * star (y n) * (kerN m n.1 : ℂ)]
    exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_coe_sort U fun n ↦
      (if m ∈ S₁ then dirichletWeight u m else 0) *
        star (if n ∈ S₂ then dirichletWeight u n else 0) * (kerN m n : ℂ)).symm
  have hnorm_sum (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ B) (hSU : S ⊆ U) :
      ∑ m : ↥U, ‖if m.1 ∈ S then dirichletWeight u m.1 else 0‖ ^ 2 =
        ∑ m ∈ S, (1 : ℝ) / (m : ℝ) := by
    rw [Finset.sum_coe_sort U (fun m ↦ ‖if m ∈ S then dirichletWeight u m else 0‖ ^ 2)]
    have hite : ∀ m ∈ U, ‖if m ∈ S then dirichletWeight u m else 0‖ ^ 2 =
        if m ∈ S then (1 : ℝ) / (m : ℝ) else 0 := fun m _ ↦ by
      by_cases hm : m ∈ S
      · simp only [hm, ite_true]; exact norm_dirichletWeight_sq (hS m hm).1
      · simp [hm]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hSU]
  have hrpow₁ : (∑ n ∈ S₁, (1 : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum₁ (by norm_num)).trans_eq
      (Real.one_rpow _)
  have hrpow₂ : (∑ n ∈ S₂, (1 : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum₂ (by norm_num)).trans_eq
      (Real.one_rpow _)
  have hmv := AnalyticNumberTheory.norm_sum_hilbert_complex_conj_le hf_ws x y
  rw [hsum_eq]; refine hmv.trans ?_
  rw [show Real.pi / (1 / B) = Real.pi * B by field_simp,
    hnorm_sum S₁ hS₁ Finset.subset_union_left, hnorm_sum S₂ hS₂ Finset.subset_union_right]
  calc Real.pi * B * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) *
      (∑ n ∈ S₂, (1 : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.pi * B * 1 * 1 := by gcongr
    _ = Real.pi * B := by ring

private lemma norm_hilbertLogSum_dyadic_pair_le {u : ℝ} {N j k r : ℕ}
    (hjr : j + 1 ≤ r) (hkr : k + 1 ≤ r) :
    ‖hilbertLogSum u (dyadicBlock N j) (dyadicBlock N k)‖ ≤ Real.pi * (2 : ℝ) ^ r := by
  have hB : ∀ {i : ℕ}, i + 1 ≤ r → ∀ n ∈ dyadicBlock N i, 1 ≤ n ∧ (n : ℝ) ≤ (2 : ℝ) ^ r :=
    fun hir n hn ↦ by
      simp only [dyadicBlock, Finset.mem_filter, Finset.mem_Icc] at hn
      exact ⟨hn.1.1,
        by exact_mod_cast (hn.2.2.trans_le (Nat.pow_le_pow_right (by norm_num) hir)).le⟩
  exact norm_hilbertLogSum_pair_le (by positivity) (hB hjr) (hB hkr)
    (sum_dyadicBlock_one_div_le N j) (sum_dyadicBlock_one_div_le N k)

private lemma norm_hilbert_distant_blocks_le {u : ℝ} {N j k : ℕ} (hdist : j + 2 ≤ k ∨ k + 2 ≤ j) :
    ‖hilbertLogSum u (dyadicBlock N j) (dyadicBlock N k)‖ ≤
      (Real.log 2)⁻¹ * (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ k := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ m ∈ dyadicBlock N j, ∀ n ∈ dyadicBlock N k,
      ‖dirichletWeight u m * star (dirichletWeight u n) *
          (AnalyticNumberTheory.hilbertKernel (fun s : ℕ ↦ Real.log (s : ℝ)) m n : ℂ)‖ ≤
        (Real.log 2)⁻¹ * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := fun m hm n hn ↦ by
    simp only [dyadicBlock, Finset.mem_filter, Finset.mem_Icc] at hm hn
    have hm1 := hm.1.1; have hn1 := hn.1.1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hmn_ne : m ≠ n := by
      rcases hdist with hjk | hkj
      · have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : j + 1 ≤ k); omega
      · have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : k + 1 ≤ j); omega
    have hgap : Real.log 2 ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
      rcases hdist with hjk | hkj
      · have hpow : 2 * 2 ^ (j + 1) ≤ 2 ^ k := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hjk
        have h2_le : (2 : ℝ) ≤ (n : ℝ) / m :=
          (le_div_iff₀ hm_pos).mpr (by exact_mod_cast (by omega : 2 * m ≤ n))
        have hle := Real.log_le_log (by norm_num) h2_le
        rw [Real.log_div hn_pos.ne' hm_pos.ne'] at hle
        exact hle.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · have hpow : 2 * 2 ^ (k + 1) ≤ 2 ^ j := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hkj
        have h2_le : (2 : ℝ) ≤ (m : ℝ) / n :=
          (le_div_iff₀ hn_pos).mpr (by exact_mod_cast (by omega : 2 * n ≤ m))
        have hle := Real.log_le_log (by norm_num) h2_le
        rw [Real.log_div hm_pos.ne' hn_pos.ne'] at hle
        exact hle.trans (le_abs_self _)
    have hker_bd : ‖(AnalyticNumberTheory.hilbertKernel
        (fun s : ℕ ↦ Real.log (s : ℝ)) m n : ℂ)‖ ≤ (Real.log 2)⁻¹ := by
      rw [AnalyticNumberTheory.hilbertKernel_of_ne _ hmn_ne, Complex.norm_real,
        Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hlog2_pos hgap
    rw [norm_mul, norm_mul, norm_star, norm_dirichletWeight hm1, norm_dirichletWeight hn1]
    calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ‖(AnalyticNumberTheory.hilbertKernel (fun s : ℕ ↦ Real.log (s : ℝ)) m n : ℂ)‖
        ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log 2)⁻¹ := by gcongr
      _ = (Real.log 2)⁻¹ * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  dsimp only [hilbertLogSum]
  calc ‖∑ m ∈ dyadicBlock N j, ∑ n ∈ dyadicBlock N k,
        dirichletWeight u m * star (dirichletWeight u n) *
          (AnalyticNumberTheory.hilbertKernel (fun s : ℕ ↦ Real.log (s : ℝ)) m n : ℂ)‖
      ≤ ∑ m ∈ dyadicBlock N j, ∑ n ∈ dyadicBlock N k,
          ‖dirichletWeight u m * star (dirichletWeight u n) *
            (AnalyticNumberTheory.hilbertKernel (fun s : ℕ ↦ Real.log (s : ℝ)) m n : ℂ)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ m ∈ dyadicBlock N j, ∑ n ∈ dyadicBlock N k,
          (Real.log 2)⁻¹ * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
        Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hterm m hm n hn
    _ = ∑ m ∈ dyadicBlock N j,
          ((Real.log 2)⁻¹ * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
            ∑ n ∈ dyadicBlock N k, (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    _ = (Real.log 2)⁻¹ * (∑ m ∈ dyadicBlock N j, (m : ℝ) ^ (-(1 / 2 : ℝ))) *
          (∑ n ∈ dyadicBlock N k, (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (Real.log 2)⁻¹ * (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ k := by
        gcongr; exacts [sum_dyadicBlock_rpow_neg_half_le N j, sum_dyadicBlock_rpow_neg_half_le N k]

private lemma norm_hilbert_total_sum_le {u : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    ‖hilbertLogSum u (Finset.Icc 1 N) (Finset.Icc 1 N)‖ ≤
      (20 * Real.pi + 2 * (Real.log 2)⁻¹ / (Real.sqrt 2 - 1) ^ 2) * (N : ℝ) := by
  let K : ℕ := Nat.log 2 N + 1
  have hsplit : hilbertLogSum u (Finset.Icc 1 N) (Finset.Icc 1 N) =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        hilbertLogSum u (dyadicBlock N j) (dyadicBlock N k) := by
    dsimp only [hilbertLogSum, K]
    rw [← biUnion_dyadicBlock_eq N,
      Finset.sum_biUnion ((dyadicBlock_pairwiseDisjoint N).subset (Set.subset_univ _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun m _ ↦
        Finset.sum_biUnion ((dyadicBlock_pairwiseDisjoint N).subset (Set.subset_univ _)),
      Finset.sum_comm]
  have hS_bd : ∀ j k : ℕ,
      ‖hilbertLogSum u (dyadicBlock N j) (dyadicBlock N k)‖ ≤
        (if j = k then Real.pi * (2 : ℝ) ^ (j + 1) else 0) +
        (if k = j + 1 then Real.pi * (2 : ℝ) ^ (j + 2) else 0) +
        (if j = k + 1 then Real.pi * (2 : ℝ) ^ (k + 2) else 0) +
        (Real.log 2)⁻¹ * (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ k := fun j k ↦ by
    have _hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdist_nn : 0 ≤ (Real.log 2)⁻¹ * (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ k := by positivity
    by_cases hjk : j = k
    · subst hjk
      have hpair := norm_hilbertLogSum_dyadic_pair_le (u := u) (N := N)
        (j := j) (k := j) (r := j + 1) le_rfl le_rfl
      have hne : j ≠ j + 1 := by omega
      simp only [ite_true, hne, ite_false, add_zero]; linarith
    · by_cases hkj1 : k = j + 1
      · subst hkj1
        have hpair := norm_hilbertLogSum_dyadic_pair_le (u := u) (N := N)
          (j := j) (k := j + 1) (r := j + 2) (by omega) le_rfl
        have hne : j ≠ j + 1 + 1 := by omega
        simp only [hjk, ite_false, ite_true, hne, zero_add, add_zero]; linarith
      · by_cases hjk1 : j = k + 1
        · subst hjk1
          have hpair := norm_hilbertLogSum_dyadic_pair_le (u := u) (N := N)
            (j := k + 1) (k := k) (r := k + 2) le_rfl (by omega)
          have hne : k ≠ k + 1 + 1 := by omega
          simp only [hjk, ite_false, ite_true, hne, zero_add]; linarith
        · have hbd := norm_hilbert_distant_blocks_le (u := u) (N := N)
            (show j + 2 ≤ k ∨ k + 2 ≤ j by omega)
          simp only [hjk, hkj1, hjk1, ite_false, add_zero, zero_add]; exact hbd
  have hpow2_sum : ∑ j ∈ Finset.range K, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := by
    have hgeom := geom_sum_mul (2 : ℝ) K; linarith
  have hsum_diag : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
      if j = k then Real.pi * (2 : ℝ) ^ (j + 1) else 0) ≤ 2 * Real.pi * (2 : ℝ) ^ K := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hj h ] ]
    calc ∑ j ∈ Finset.range K, Real.pi * (2 : ℝ) ^ (j + 1)
        = 2 * Real.pi * ∑ j ∈ Finset.range K, (2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
      _ ≤ 2 * Real.pi * (2 : ℝ) ^ K := by gcongr
  have hsum_succ : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
      if k = j + 1 then Real.pi * (2 : ℝ) ^ (j + 2) else 0) ≤ 4 * Real.pi * (2 : ℝ) ^ K := by
    have hinner (j : ℕ) :
        (∑ k ∈ Finset.range K, if k = j + 1 then Real.pi * (2 : ℝ) ^ (j + 2) else 0) ≤
          Real.pi * (2 : ℝ) ^ (j + 2) := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity
    calc ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          (if k = j + 1 then Real.pi * (2 : ℝ) ^ (j + 2) else 0)
        ≤ ∑ j ∈ Finset.range K, Real.pi * (2 : ℝ) ^ (j + 2) :=
          Finset.sum_le_sum fun j _ ↦ hinner j
      _ = 4 * Real.pi * ∑ j ∈ Finset.range K, (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
      _ ≤ 4 * Real.pi * (2 : ℝ) ^ K := by gcongr
  have hsum_adj2 : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
      if j = k + 1 then Real.pi * (2 : ℝ) ^ (k + 2) else 0) ≤ 4 * Real.pi * (2 : ℝ) ^ K := by
    rw [Finset.sum_comm]; exact hsum_succ
  have hsum_dist : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
      (Real.log 2)⁻¹ * (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ k) ≤
        ((Real.log 2)⁻¹ / (Real.sqrt 2 - 1) ^ 2) * (2 : ℝ) ^ K := by
    have hsub_pos : 0 < Real.sqrt 2 - 1 :=
      sub_pos.mpr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
    have hgeom_sqrt : ∑ j ∈ Finset.range K, (Real.sqrt 2) ^ j ≤
        (Real.sqrt 2) ^ K / (Real.sqrt 2 - 1) := by
      rw [le_div_iff₀ hsub_pos, geom_sum_mul]; linarith
    have hsq : (∑ j ∈ Finset.range K, (Real.sqrt 2) ^ j) ^ 2 ≤
        (2 : ℝ) ^ K / (Real.sqrt 2 - 1) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)
        hgeom_sqrt 2
      rwa [div_pow, ← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt (by norm_num)] at h1
    have _hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          (Real.log 2)⁻¹ * (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ k
        = (Real.log 2)⁻¹ * (∑ j ∈ Finset.range K, (Real.sqrt 2) ^ j) ^ 2 := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
      _ ≤ (Real.log 2)⁻¹ * ((2 : ℝ) ^ K / (Real.sqrt 2 - 1) ^ 2) := by gcongr
      _ = ((Real.log 2)⁻¹ / (Real.sqrt 2 - 1) ^ 2) * (2 : ℝ) ^ K := by ring
  have h2K_le : (2 : ℝ) ^ K ≤ 2 * (N : ℝ) := by
    have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hK_pow : 2 ^ K = 2 * 2 ^ Nat.log 2 N := by dsimp only [K]; rw [pow_succ']
    exact_mod_cast (by omega : 2 ^ K ≤ 2 * N)
  rw [hsplit]
  have htri : ‖∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
      hilbertLogSum u (dyadicBlock N j) (dyadicBlock N k)‖ ≤
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        ‖hilbertLogSum u (dyadicBlock N j) (dyadicBlock N k)‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
  refine htri.trans ?_
  calc ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        ‖hilbertLogSum u (dyadicBlock N j) (dyadicBlock N k)‖
      ≤ ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          ((if j = k then Real.pi * (2 : ℝ) ^ (j + 1) else 0) +
          (if k = j + 1 then Real.pi * (2 : ℝ) ^ (j + 2) else 0) +
          (if j = k + 1 then Real.pi * (2 : ℝ) ^ (k + 2) else 0) +
          (Real.log 2)⁻¹ * (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ k) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hS_bd j k
    _ ≤ 2 * Real.pi * (2 : ℝ) ^ K + 4 * Real.pi * (2 : ℝ) ^ K + 4 * Real.pi * (2 : ℝ) ^ K +
          ((Real.log 2)⁻¹ / (Real.sqrt 2 - 1) ^ 2) * (2 : ℝ) ^ K := by
        simp only [Finset.sum_add_distrib]; gcongr
    _ = (10 * Real.pi + (Real.log 2)⁻¹ / (Real.sqrt 2 - 1) ^ 2) * (2 : ℝ) ^ K := by ring
    _ ≤ (10 * Real.pi + (Real.log 2)⁻¹ / (Real.sqrt 2 - 1) ^ 2) * (2 * (N : ℝ)) := by
        have _hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two; gcongr
    _ = (20 * Real.pi + 2 * (Real.log 2)⁻¹ / (Real.sqrt 2 - 1) ^ 2) * (N : ℝ) := by ring

/-- **Dyadic mean square asymptotic for critical-line Dirichlet polynomials**:
with $N = \lceil 2 T \rceil$ and $T \ge 2$,
$\left|\int_T^{2T} \left|\sum_{n=1}^N n^{-(1/2 + i t)}\right|^2 \, dt - T \log T\right| \le C T$. -/
theorem integral_dirichletPoly_half_dyadic_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      let N := Nat.ceil (2 * T)
      |(∫ t in T..(2 * T),
        ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2) -
          T * Real.log T| ≤ C * T := by
  let C₀ : ℝ := 20 * Real.pi + 2 * (Real.log 2)⁻¹ / (Real.sqrt 2 - 1) ^ 2
  have _hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨3 + 6 * C₀, by positivity, fun T hT ↦ ?_⟩
  dsimp only
  let N := Nat.ceil (2 * T)
  have hT_pos : 0 < T := by linarith
  have h2T_le_N : 2 * T ≤ (N : ℝ) := Nat.le_ceil (2 * T)
  have hN_lt : (N : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN_le_3T : (N : ℝ) ≤ 3 * T := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  rw [integral_dirichletPoly_norm_sq_eq]
  have hdiag : |T * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - T * Real.log T| ≤ 3 * T := by
    have h1 := Real.abs_sum_Icc_one_div_sub_log_le_one hN1
    have h2 : |Real.log (N : ℝ) - Real.log T| ≤ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hT_pos (by linarith))),
        ← Real.log_div (by linarith) hT_pos.ne']
      exact (Real.log_le_log (div_pos (by linarith) hT_pos)
        ((div_le_iff₀ hT_pos).mpr hN_le_3T)).trans
        ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    have hdiff : |(∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - Real.log T| ≤ 3 := by
      calc |(∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - Real.log T|
          = |((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - Real.log (N : ℝ)) +
              (Real.log (N : ℝ) - Real.log T)| := by ring_nf
        _ ≤ |(∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - Real.log (N : ℝ)| +
              |Real.log (N : ℝ) - Real.log T| := abs_add_le _ _
        _ ≤ 1 + 2 := add_le_add h1 h2
        _ = 3 := by norm_num
    rw [← mul_sub, abs_mul, abs_of_pos hT_pos]; nlinarith
  have hoff :
      |(Complex.I * (hilbertLogSum (2 * T) (Finset.Icc 1 N) (Finset.Icc 1 N) -
          hilbertLogSum T (Finset.Icc 1 N) (Finset.Icc 1 N))).re| ≤ 6 * C₀ * T := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have h1 := norm_hilbert_total_sum_le (u := 2 * T) hN1
    have h2 := norm_hilbert_total_sum_le (u := T) hN1
    have hC₀N : C₀ * (N : ℝ) ≤ 3 * C₀ * T := by nlinarith
    exact (norm_sub_le _ _).trans (by change ‖_‖ + ‖_‖ ≤ 6 * C₀ * T; linarith)
  calc |T * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) +
        (Complex.I * (hilbertLogSum (2 * T) (Finset.Icc 1 N) (Finset.Icc 1 N) -
          hilbertLogSum T (Finset.Icc 1 N) (Finset.Icc 1 N))).re - T * Real.log T|
      = |(T * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - T * Real.log T) +
          (Complex.I * (hilbertLogSum (2 * T) (Finset.Icc 1 N) (Finset.Icc 1 N) -
            hilbertLogSum T (Finset.Icc 1 N) (Finset.Icc 1 N))).re| := by ring_nf
    _ ≤ |T * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - T * Real.log T| +
          |(Complex.I * (hilbertLogSum (2 * T) (Finset.Icc 1 N) (Finset.Icc 1 N) -
            hilbertLogSum T (Finset.Icc 1 N) (Finset.Icc 1 N))).re| := abs_add_le _ _
    _ ≤ 3 * T + 6 * C₀ * T := add_le_add hdiag hoff
    _ = (3 + 6 * C₀) * T := by ring

/-! ### 4. Hardy--Littlewood Critical-Line Mean Square Asymptotic -/

private lemma integral_zeta_half_dyadic_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |(∫ t in T..(2 * T), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          T * Real.log T| ≤ C * T := by
  obtain ⟨C₁, hC₁, happrox⟩ := zeta_criticalLine_dirichletPoly_approx
  obtain ⟨C₂, hC₂, hpoly⟩ := integral_dirichletPoly_half_dyadic_asymptotic
  refine ⟨C₂ + 2 * C₁ ^ 2 + 1 + C₂, by positivity, fun T hT ↦ ?_⟩
  let N := Nat.ceil (2 * T)
  have hT1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have h2T_le_N : 2 * T ≤ (N : ℝ) := Nat.le_ceil (2 * T)
  have hN_lt : (N : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN_le_3T : (N : ℝ) ≤ 3 * T := by linarith
  have hTN : T ≤ (N : ℝ) := by linarith
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  let g : ℝ → ℝ := fun t ↦
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2
  have hg_cont : Continuous g := by
    have hsum_cont : Continuous (fun t : ℝ ↦
        ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
      refine continuous_finsetSum _ fun n hn ↦ ?_
      rw [show (fun t : ℝ ↦ (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) =
          fun t : ℝ ↦ dirichletWeight t n from
        funext (cpow_neg_half_sub_I_mul_eq (Finset.mem_Icc.mp hn).1)]
      dsimp only [dirichletWeight]; fun_prop
    exact (continuous_norm.comp hsum_cont).pow 2
  have hpt : ∀ t ∈ Set.Icc T (2 * T), |f t - g t| ≤ 2 * C₁ ^ 2 + T⁻¹ * g t := fun t ht ↦ by
    let z := riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
    let w := ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
    have hzw : ‖z - w‖ ≤ C₁ * T ^ (-(1 / 2 : ℝ)) := happrox T N hT1 hTN hN_le_3T t ht
    have habs : |‖z‖ - ‖w‖| ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
    have hsum : ‖z‖ + ‖w‖ ≤ ‖z - w‖ + 2 * ‖w‖ := by linarith [(abs_le.mp habs).2]
    have hsq_diff : |f t - g t| ≤ ‖z - w‖ ^ 2 + 2 * ‖z - w‖ * ‖w‖ := by
      dsimp only [f, g]
      rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
      calc |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖)
          ≤ ‖z - w‖ * (‖z - w‖ + 2 * ‖w‖) :=
            mul_le_mul habs hsum (add_nonneg (norm_nonneg z) (norm_nonneg w)) (norm_nonneg _)
        _ = ‖z - w‖ ^ 2 + 2 * ‖z - w‖ * ‖w‖ := by ring
    have hzw_sq : ‖z - w‖ ^ 2 ≤ C₁ ^ 2 * T⁻¹ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hzw 2
      rwa [mul_pow, rpow_neg_half_sq hT_pos.le] at h1
    have hzw_sq_le : C₁ ^ 2 * T⁻¹ ≤ C₁ ^ 2 := by nlinarith [inv_le_one_of_one_le₀ hT1, sq_nonneg C₁]
    have hsq_id : (T ^ (-(1 / 2 : ℝ)) * ‖w‖) ^ 2 = T⁻¹ * g t := by
      dsimp only [g]; rw [mul_pow, rpow_neg_half_sq hT_pos.le]
    have h2 : 2 * ‖z - w‖ * ‖w‖ ≤ 2 * C₁ * (T ^ (-(1 / 2 : ℝ)) * ‖w‖) := by
      calc 2 * ‖z - w‖ * ‖w‖ ≤ 2 * (C₁ * T ^ (-(1 / 2 : ℝ))) * ‖w‖ := by gcongr
        _ = 2 * C₁ * (T ^ (-(1 / 2 : ℝ)) * ‖w‖) := by ring
    have h2ab := two_mul_le_add_sq C₁ (T ^ (-(1 / 2 : ℝ)) * ‖w‖)
    linarith
  have hf_int := continuous_norm_zeta_half_sq.intervalIntegrable (μ := volume) T (2 * T)
  have hg_int := hg_cont.intervalIntegrable (μ := volume) T (2 * T)
  have hdiff_int : |(∫ t in T..(2 * T), f t) - (∫ t in T..(2 * T), g t)| ≤
      (2 * C₁ ^ 2) * T + T⁻¹ * (∫ t in T..(2 * T), g t) := by
    rw [← intervalIntegral.integral_sub hf_int hg_int]
    have hrhs_int : IntervalIntegrable (fun t : ℝ ↦ 2 * C₁ ^ 2 + T⁻¹ * g t) volume T (2 * T) :=
      intervalIntegrable_const.add (hg_int.const_mul T⁻¹)
    have hmono := intervalIntegral.integral_mono_on (by linarith : T ≤ 2 * T)
      (hf_int.sub hg_int).abs hrhs_int hpt
    have hcalc : ∫ t in T..(2 * T), (2 * C₁ ^ 2 + T⁻¹ * g t) =
        (2 * C₁ ^ 2) * T + T⁻¹ * (∫ t in T..(2 * T), g t) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hg_int.const_mul T⁻¹),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]; ring
    exact (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans (hmono.trans_eq hcalc)
  have hg_bd := hpoly T hT; dsimp only at hg_bd
  have hg_upper : ∫ t in T..(2 * T), g t ≤ T * Real.log T + C₂ * T := by
    linarith [(abs_le.mp hg_bd).2]
  have hTinv_g : T⁻¹ * (∫ t in T..(2 * T), g t) ≤ Real.log T + C₂ := by
    calc T⁻¹ * (∫ t in T..(2 * T), g t) ≤ T⁻¹ * (T * Real.log T + C₂ * T) :=
          mul_le_mul_of_nonneg_left hg_upper (by positivity)
      _ = Real.log T + C₂ := by field_simp [hT_pos.ne']
  have hlogT_le : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
  have hC2_le : C₂ ≤ C₂ * T := by nlinarith [hC₂.le]
  have hadd := abs_add_le ((∫ t in T..(2 * T), f t) - (∫ t in T..(2 * T), g t))
    ((∫ t in T..(2 * T), g t) - T * Real.log T)
  change |((∫ t in T..(2 * T), f t) - T * Real.log T)| ≤ (C₂ + 2 * C₁ ^ 2 + 1 + C₂) * T
  have hsum_id : (∫ t in T..(2 * T), f t) - T * Real.log T =
      ((∫ t in T..(2 * T), f t) - (∫ t in T..(2 * T), g t)) +
        ((∫ t in T..(2 * T), g t) - T * Real.log T) := by ring
  rw [hsum_id]; have _hbd2 : |(∫ t in T..(2 * T), g t) - T * Real.log T| ≤ C₂ * T := hg_bd
  linarith

private lemma sum_range_one_div_two_pow (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ (k + 1) = 1 - (1 : ℝ) / (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; field_simp; ring

private lemma sum_range_add_one_div_two_pow (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1) =
      2 - ((m : ℝ) + 2) / (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ']; field_simp; ring

/-- **Hardy--Littlewood critical-line mean square asymptotic**:
$\int_1^T \left|\zeta\left(\tfrac{1}{2} + i t\right)\right|^2 \, dt - T \log T = O(T)$
as $T \to \infty$. -/
theorem hardyLittlewood_criticalLine_meanSquare_asymptotic :
    (fun T : ℝ ↦ zetaCriticalMeanSquare T - T * Real.log T) =O[Filter.atTop] fun T : ℝ ↦ T := by
  obtain ⟨C₀, hC₀, hdyad⟩ := integral_zeta_half_dyadic_asymptotic
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  let I₁ : ℝ := ∫ t in (1 : ℝ)..4, f t
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  let C : ℝ := I₁ + C₀ + 4 + 2 * Real.log 2
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with T hT4
  have hT_pos : 0 < T := by linarith
  let m : ℕ := Nat.log 2 ⌊T / 2⌋₊
  have h2m_le : (2 : ℝ) ^ m ≤ T / 2 := by
    have hpow : 2 ^ m ≤ ⌊T / 2⌋₊ := Nat.pow_log_le_self 2 (by
      have hfl : 2 ≤ ⌊T / 2⌋₊ := Nat.le_floor (by linarith); omega)
    have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    rw [← hcast]; exact (Nat.cast_le.mpr hpow).trans (Nat.floor_le (by linarith))
  have hT_lt_2m1 : T / 2 < (2 : ℝ) ^ (m + 1) := by
    have hlt : ⌊T / 2⌋₊ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two ⌊T / 2⌋₊
    exact (Nat.lt_floor_add_one (T / 2)).trans_le (by exact_mod_cast hlt)
  have hbase_ge2 : 2 ≤ T / (2 : ℝ) ^ m := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hbase_lt4 : T / (2 : ℝ) ^ m < 4 := by
    rw [div_lt_iff₀ (by positivity)]; rw [pow_succ'] at hT_lt_2m1; linarith
  have htelesc : (∫ t in (1 : ℝ)..T, f t) =
      (∫ t in (1 : ℝ)..(T / (2 : ℝ) ^ m), f t) +
        ∑ k ∈ Finset.range m, ∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t := by
    have hsum : ∑ k ∈ Finset.range m, ∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t =
        ∫ t in (T / (2 : ℝ) ^ m)..T, f t := by
      have h0 := intervalIntegral.sum_integral_adjacent_intervals (f := f)
        (a := fun k : ℕ ↦ T / (2 : ℝ) ^ k) (n := m) fun _ _ ↦
          continuous_norm_zeta_half_sq.intervalIntegrable (μ := volume) _ _
      simp only [pow_zero, div_one] at h0
      have hneg : ∑ k ∈ Finset.range m, ∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t =
          - ∑ k ∈ Finset.range m, ∫ t in (T / (2 : ℝ) ^ k)..(T / (2 : ℝ) ^ (k + 1)), f t := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦
          intervalIntegral.integral_symm (T / (2 : ℝ) ^ k) (T / (2 : ℝ) ^ (k + 1))
      rw [hneg, h0, intervalIntegral.integral_symm, neg_neg]
    rw [hsum]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (continuous_norm_zeta_half_sq.intervalIntegrable (μ := volume) (1 : ℝ) (T / (2 : ℝ) ^ m))
      (continuous_norm_zeta_half_sq.intervalIntegrable (μ := volume) (T / (2 : ℝ) ^ m) T)).symm
  have hmain_sum :
      (∑ k ∈ Finset.range m, (T / (2 : ℝ) ^ (k + 1)) * Real.log (T / (2 : ℝ) ^ (k + 1))) -
          T * Real.log T =
        -(T / (2 : ℝ) ^ m) * Real.log T -
          T * Real.log 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) := by
    have hterm : ∀ k : ℕ,
        (T / (2 : ℝ) ^ (k + 1)) * Real.log (T / (2 : ℝ) ^ (k + 1)) =
          T * Real.log T * ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) -
            T * Real.log 2 * (((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) := fun k ↦ by
      rw [Real.log_div hT_pos.ne' (by positivity), Real.log_pow]; push_cast; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_range_one_div_two_pow m]; ring
  have hrew : zetaCriticalMeanSquare T - T * Real.log T =
      (∫ t in (1 : ℝ)..(T / (2 : ℝ) ^ m), f t) +
        (∑ k ∈ Finset.range m,
          ((∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t) -
            (T / (2 : ℝ) ^ (k + 1)) * Real.log (T / (2 : ℝ) ^ (k + 1)))) -
        (T / (2 : ℝ) ^ m) * Real.log T -
        T * Real.log 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) := by
    rw [zetaCriticalMeanSquare_def]; change (∫ t in (1 : ℝ)..T, f t) - T * Real.log T = _
    rw [htelesc]; simp_rw [Finset.sum_sub_distrib]; linarith
  have hbase_bd : |∫ t in (1 : ℝ)..(T / (2 : ℝ) ^ m), f t| ≤ I₁ := by
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (continuous_norm_zeta_half_sq.intervalIntegrable (μ := volume) (1 : ℝ) (T / (2 : ℝ) ^ m))
      (continuous_norm_zeta_half_sq.intervalIntegrable (μ := volume) (T / (2 : ℝ) ^ m) (4 : ℝ))
    have htail_nn : 0 ≤ ∫ t in (T / (2 : ℝ) ^ m)..4, f t :=
      intervalIntegral.integral_nonneg hbase_lt4.le fun _ _ ↦ sq_nonneg _
    dsimp only [I₁]; linarith
  have hdyad_sum_bd :
      |∑ k ∈ Finset.range m,
          ((∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t) -
            (T / (2 : ℝ) ^ (k + 1)) * Real.log (T / (2 : ℝ) ^ (k + 1)))| ≤ C₀ * T := by
    have hterm_bd : ∀ k ∈ Finset.range m,
        |(∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t) -
            (T / (2 : ℝ) ^ (k + 1)) * Real.log (T / (2 : ℝ) ^ (k + 1))| ≤
          C₀ * (T / (2 : ℝ) ^ (k + 1)) := fun k hk ↦ by
      have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hk)
      have htk_ge2 : 2 ≤ T / (2 : ℝ) ^ (k + 1) :=
        hbase_ge2.trans (div_le_div_of_nonneg_left hT_pos.le (by positivity) hpow_le)
      have h2tk : 2 * (T / (2 : ℝ) ^ (k + 1)) = T / (2 : ℝ) ^ k := by rw [pow_succ']; ring
      have hbd := hdyad (T / (2 : ℝ) ^ (k + 1)) htk_ge2
      rwa [h2tk] at hbd
    calc |∑ k ∈ Finset.range m,
          ((∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t) -
            (T / (2 : ℝ) ^ (k + 1)) * Real.log (T / (2 : ℝ) ^ (k + 1)))|
        ≤ ∑ k ∈ Finset.range m,
            |(∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t) -
              (T / (2 : ℝ) ^ (k + 1)) * Real.log (T / (2 : ℝ) ^ (k + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m, C₀ * (T / (2 : ℝ) ^ (k + 1)) := Finset.sum_le_sum hterm_bd
      _ = C₀ * T * ∑ k ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = C₀ * T * (1 - (1 : ℝ) / (2 : ℝ) ^ m) := by rw [sum_range_one_div_two_pow]
      _ ≤ C₀ * T * 1 := by gcongr; linarith [show (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ m by positivity]
      _ = C₀ * T := mul_one _
  have hlogT_bd : |(T / (2 : ℝ) ^ m) * Real.log T| ≤ 4 * T := by
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hlogT_le : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    rw [abs_of_nonneg (mul_nonneg (by linarith) hlogT_nn)]
    exact mul_le_mul hbase_lt4.le hlogT_le hlogT_nn (by norm_num)
  have hlog2_bd : |T * Real.log 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1))| ≤
      2 * Real.log 2 * T := by
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_le2 : ∑ k ∈ Finset.range m, ((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1) ≤ 2 := by
      rw [sum_range_add_one_div_two_pow]
      linarith [show (0 : ℝ) ≤ ((m : ℝ) + 2) / (2 : ℝ) ^ m by positivity]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hT_pos.le hlog2_nn) hsum_nn)]
    calc T * Real.log 2 * ∑ k ∈ Finset.range m, ((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)
        ≤ T * Real.log 2 * 2 := mul_le_mul_of_nonneg_left hsum_le2 (mul_nonneg hT_pos.le hlog2_nn)
      _ = 2 * Real.log 2 * T := by ring
  have hI1_le : I₁ ≤ I₁ * T := by nlinarith
  rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT_pos]
  let A := ∫ t in (1 : ℝ)..(T / (2 : ℝ) ^ m), f t
  let B := ∑ k ∈ Finset.range m,
    ((∫ t in (T / (2 : ℝ) ^ (k + 1))..(T / (2 : ℝ) ^ k), f t) -
      (T / (2 : ℝ) ^ (k + 1)) * Real.log (T / (2 : ℝ) ^ (k + 1)))
  let D := (T / (2 : ℝ) ^ m) * Real.log T
  let E := T * Real.log 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1))
  have htri1 : |A + B - D - E| ≤ |A + B - D| + |E| := abs_sub _ _
  have htri2 : |A + B - D| ≤ |A + B| + |D| := abs_sub _ _
  have htri3 : |A + B| ≤ |A| + |B| := abs_add_le _ _
  change |A + B - D - E| ≤ C * T; dsimp only [C]; linarith

/-- **Hardy--Littlewood critical-line mean square equivalence**:
`zetaCriticalMeanSquare T ~[Filter.atTop] T * Real.log T`. -/
theorem zetaCriticalMeanSquare_isEquivalent :
    zetaCriticalMeanSquare ~[Filter.atTop] fun T : ℝ ↦ T * Real.log T := by
  have hlog : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] Real.log :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr
      ((tendsto_norm_atTop_atTop).comp Real.tendsto_log_atTop))
  have hT_o : (fun T : ℝ ↦ T) =o[Filter.atTop] fun T : ℝ ↦ T * Real.log T := by
    simpa [mul_one] using (Asymptotics.isBigO_refl (fun T : ℝ ↦ T) Filter.atTop).mul_isLittleO hlog
  have herr_o : (fun T : ℝ ↦ zetaCriticalMeanSquare T - T * Real.log T) =o[Filter.atTop]
      fun T : ℝ ↦ T * Real.log T :=
    hardyLittlewood_criticalLine_meanSquare_asymptotic.trans_isLittleO hT_o
  exact (Asymptotics.IsEquivalent.refl.add_isLittleO herr_o).congr_left
    (Filter.Eventually.of_forall fun T ↦ by dsimp; ring)

/-! ### 5. Sharpness Comparison at $\mathrm{Re}(s) = 2$ -/

private lemma two_add_I_mul_ne_one (t : ℝ) : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
  intro h; have hre := congrArg Complex.re h; simp at hre

private lemma continuous_norm_zeta_two_sq :
    Continuous (fun t : ℝ ↦ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
  have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hzeta : Continuous (fun t : ℝ ↦ riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_riemannZeta (two_add_I_mul_ne_one t)).continuousAt.comp
        (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * Complex.I) hline.continuousAt
  exact (continuous_norm.comp hzeta).pow 2

/-- On the line $\mathrm{Re}(s) = 2$, the mean square grows at most linearly:
`∫ t in 1..T, ‖riemannZeta (2 + t * I)‖ ^ 2 ≤ 4 * (T - 1)` for `1 ≤ T`. -/
theorem integral_one_to_norm_zeta_two_sq_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 4 * (T - 1) := by
  have hle4 : ∀ t ∈ Set.Icc (1 : ℝ) T,
      ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ (4 : ℝ) := fun t _ ↦ by
    have hre : (2 : ℝ) ≤ ((2 : ℂ) + (t : ℂ) * Complex.I).re := by simp
    have hbd := TauCeti.norm_riemannZeta_le_two hre
    nlinarith [norm_nonneg (riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I))]
  calc
    ∫ t in (1 : ℝ)..T, ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ ∫ _t in (1 : ℝ)..T, (4 : ℝ) :=
          intervalIntegral.integral_mono_on hT
            (continuous_norm_zeta_two_sq.intervalIntegrable (1 : ℝ) T)
            intervalIntegrable_const hle4
    _ = 4 * (T - 1) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **Sharpness witness**: the Hardy--Littlewood $T \log T + O(T)$ asymptotic fails off the
critical line at $\mathrm{Re}(s) = 2$. -/
theorem not_criticalLine_meanSquare_asymptotic_at_two :
    ¬ ((fun T : ℝ ↦
        (∫ t in (1 : ℝ)..T, ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          T * Real.log T) =O[Filter.atTop] fun T : ℝ ↦ T) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hlog : ∀ᶠ T : ℝ in Filter.atTop, 4 + C < Real.log T :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (4 + C))
  obtain ⟨T, ⟨hT_bd, hT1⟩, hT_log⟩ :=
    ((hC.and (Filter.eventually_ge_atTop (1 : ℝ))).and hlog).exists
  have hT_pos : 0 < T := by linarith
  have hint_le := integral_one_to_norm_zeta_two_sq_le hT1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT_pos] at hT_bd
  have hmul_le : T * Real.log T ≤ T * (4 + C) := by linarith [(abs_le.mp hT_bd).1]
  have hdiv := le_of_mul_le_mul_left hmul_le hT_pos
  linarith

end NumberTheory.SelbergStieltjesApery
