module

public import PaperLib.Analysis.Approximation.FourierBarron.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay

/-!
# Derivative and Gradient Fourier Bridges for Barron Spaces

Extends `PaperLib.Analysis.Approximation.FourierBarron.Basic` with the classical spectral
derivative and gradient bridges connecting `FourierBarron.derivBarronConst` and
`FourierBarron.gradBarronConst` to Barron space membership `FourierBarron.MemBarronOn` and the
domain-adapted Barron constant `FourierBarron.barronConst`, proved under standard Lean axioms.

Because the formal density `(2π)^{-d/2} F(ω) / (i ω)` (or its multidimensional curl-free
counterpart) can have a non-integrable `‖ω‖⁻¹` singularity at `ω = 0` when `F(0) ≠ 0`, a finite
complex Borel representing measure cannot be constructed directly from the unregularized density.
Instead, for every frequency cutoff `ε ∈ (0, 1]`, we split the spectral integral into the outer
region `{‖ω‖ ≥ ε}` (where the curl-free spectral density lies in `L¹` with radial first moment
bounded by the derivative or gradient Barron constant) and the low-frequency ball `{‖ω‖ < ε}`.
Multiplying the smooth low-frequency remainder by a fixed smooth compactly supported bump equal to
`1` on `B` and inverting the resulting fixed Schwartz test functions yields an explicit `L¹`
remainder density whose radial first moment is `O(∫_{‖ω‖ < ε} ‖F(ω)‖ dω) → 0` as `ε → 0⁺`.

## Main declarations

* `FourierBarron.integrable_unitaryFourier_of_contDiff_hasCompactSupport`: `L¹` integrability of
  `unitaryFourier f` for smooth compactly supported functions `f`.
* `FourierBarron.integrable_norm_mul_unitaryFourier_of_contDiff_hasCompactSupport`: radial
  first-moment integrability of `unitaryFourier f` for smooth compactly supported functions `f`.
* `FourierBarron.inner_mul_unitaryFourier_fderiv_eq`: Fourier-side Schwarz curl-free identity
  `⟪ω, u⟫ * unitaryFourier (∂_v h) ω = ⟪ω, v⟫ * unitaryFourier (∂_u h) ω`.
* `FourierBarron.memBarronOn_and_barronConst_le_of_deriv`,
  `FourierBarron.memBarronOn_of_deriv`,
  `FourierBarron.barronConst_le_domainRadius_mul_derivBarronConst`: one-dimensional derivative
  Fourier bridge.
* `FourierBarron.memBarronOn_and_barronConst_le_of_grad`,
  `FourierBarron.memBarronOn_of_grad`,
  `FourierBarron.barronConst_le_domainRadius_mul_gradBarronConst`: multidimensional gradient
  Fourier bridge on any finite-dimensional real inner product space `V`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open Filter (Tendsto atTop)
open scoped FourierTransform Real RealInnerProductSpace Topology

namespace FourierBarron

section SmoothCompactSupportDecay

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma integrable_norm_pow_mul_fourier {f : V → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f) (p : ℕ) :
    Integrable (fun ξ : V ↦ ‖ξ‖ ^ p * ‖𝓕 f ξ‖) := by
  let d : ℕ := Module.finrank ℝ V
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hf hsupp (d + 1 + p)
  have hf_int : Integrable f := hf.continuous.integrable_of_hasCompactSupport hsupp
  have hdom : Integrable (fun ξ : V ↦ max C 0 * (1 + ‖ξ‖) ^ (-(((d + 1 : ℕ) : ℝ)))) volume :=
    (integrable_one_add_norm (E := V) (r := ((d + 1 : ℕ) : ℝ)) (by simp [d])).const_mul (max C 0)
  refine hdom.mono'
    ((continuous_norm.pow p).mul hf_int.continuous_fourier.norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hpos : (0 : ℝ) < (1 + ‖ξ‖) ^ (d + 1) := by positivity
  have hmul : (1 + ‖ξ‖) ^ (d + 1) * (‖ξ‖ ^ p * ‖𝓕 f ξ‖) ≤ C := by
    calc (1 + ‖ξ‖) ^ (d + 1) * (‖ξ‖ ^ p * ‖𝓕 f ξ‖)
        ≤ (1 + ‖ξ‖) ^ (d + 1) * ((1 + ‖ξ‖) ^ p * ‖𝓕 f ξ‖) := by gcongr; linarith
      _ = (1 + ‖ξ‖) ^ (d + 1 + p) * ‖𝓕 f ξ‖ := by rw [← mul_assoc, ← pow_add]
      _ ≤ C := hC ξ
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]
  calc ‖ξ‖ ^ p * ‖𝓕 f ξ‖ ≤ C / (1 + ‖ξ‖) ^ (d + 1) := (le_div_iff₀' hpos).2 hmul
    _ = C * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ := div_eq_mul_inv _ _
    _ ≤ max C 0 * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ := by gcongr; exact le_max_left C 0

/-- The unitary Fourier transform of any smooth compactly supported function on a
finite-dimensional real inner product space is integrable. -/
theorem integrable_unitaryFourier_of_contDiff_hasCompactSupport {f : V → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f) :
    Integrable (unitaryFourier f) := by
  have hf_int : Integrable f := hf.continuous.integrable_of_hasCompactSupport hsupp
  have hF_int : Integrable (𝓕 f) :=
    (integrable_norm_pow_mul_fourier hf hsupp 0).mono'
      hf_int.continuous_fourier.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by simp)
  rw [show unitaryFourier f =
      fun ω : V ↦ ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)) • 𝓕 f ((2 * π)⁻¹ • ω) from
    funext (unitaryFourier_def f)]
  exact (hF_int.comp_smul (by positivity : (2 * π : ℝ)⁻¹ ≠ 0)).smul _

/-- The radial first moment `ω ↦ ‖ω‖ * ‖unitaryFourier f ω‖` of any smooth compactly supported
function on a finite-dimensional real inner product space is integrable. -/
theorem integrable_norm_mul_unitaryFourier_of_contDiff_hasCompactSupport {f : V → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f) :
    Integrable (fun ω : V ↦ ‖ω‖ * ‖unitaryFourier f ω‖) := by
  have hF1_int : Integrable (fun ξ : V ↦ ‖ξ‖ * ‖𝓕 f ξ‖) := by
    simpa using integrable_norm_pow_mul_fourier hf hsupp 1
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hscale_nn : 0 ≤ (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by positivity
  have heq : (fun ω : V ↦ ‖ω‖ * ‖unitaryFourier f ω‖) =
      fun ω : V ↦ (2 * π) * (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        (‖(2 * π)⁻¹ • ω‖ * ‖𝓕 f ((2 * π)⁻¹ • ω)‖) := by
    ext ω
    rw [unitaryFourier_def, norm_smul, norm_smul, Real.norm_of_nonneg hscale_nn,
      Real.norm_of_nonneg (inv_nonneg.mpr hpi.le)]
    have hcancel : (2 * π) * (2 * π)⁻¹ = 1 := mul_inv_cancel₀ hpi.ne'
    calc ‖ω‖ * ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) * ‖𝓕 f ((2 * π)⁻¹ • ω)‖)
        = ((2 * π) * (2 * π)⁻¹) * (‖ω‖ * ((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
            ‖𝓕 f ((2 * π)⁻¹ • ω)‖)) := by rw [hcancel, one_mul]
      _ = (2 * π) * (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
            ((2 * π)⁻¹ * ‖ω‖ * ‖𝓕 f ((2 * π)⁻¹ • ω)‖) := by ring
  rw [heq]
  exact (hF1_int.comp_smul (inv_ne_zero hpi.ne')).const_mul _

end SmoothCompactSupportDecay

section SpectralBridgeEngine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma intervalIntegral_cexp_mul_I (a : ℝ) :
    (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I)) * ((a : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) - 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ Complex.exp ((u : ℂ) * (a : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) * ((a : ℂ) * Complex.I)) t := fun t ↦
    (Complex.hasDerivAt_exp _).comp t
      (by simpa [mul_assoc] using Complex.ofRealCLM.hasDerivAt.mul_const ((a : ℂ) * Complex.I))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_mul_const] at hftc
  simpa using hftc

private lemma norm_cexp_mul_I (t a : ℝ) :
    ‖Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I)‖ = 1 := by
  rw [show (t : ℂ) * (a : ℂ) * Complex.I = ((t * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_sub_one_le_two (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)

private lemma integrable_phase_sub_one_mul {φ : V → ℂ} (hφ : Integrable φ) (x : V) :
    Integrable (fun ω : V ↦ (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * φ ω) :=
  (hφ.norm.const_mul 2).mono'
    (((by fun_prop : Continuous fun ω : V ↦
        Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_cexp_sub_one_le_two ⟪ω, x⟫) (norm_nonneg _))

private lemma integrable_intervalIntegral_cexp_mul {F : V → ℂ} (hFc : Continuous F)
    (hF : Integrable F) (x : V) (c : ℂ) :
    Integrable (fun ω : V ↦
      (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) * (c * F ω)) := by
  have hcont_t : Continuous fun ω : V ↦
      ∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  refine (hF.norm.const_mul ‖c‖).mono'
    (hcont_t.aestronglyMeasurable.mul (continuous_const.mul hFc).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_mul]
  have hle1 : ‖∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)‖ ≤ 1 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦
      (norm_cexp_mul_I t ⟪ω, x⟫).le).trans (by norm_num)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ ‖c‖ * ‖F ω‖)

private lemma tendsto_setIntegral_ball_norm_zero [Nontrivial V] {F : V → ℂ} (hF : Integrable F) :
    Tendsto (fun n : ℕ ↦ ∫ ω in Metric.ball (0 : V) (1 / ((n : ℝ) + 1)), ‖F ω‖) atTop (𝓝 0) := by
  let G : ℕ → V → ℝ := fun n ω ↦
    (Metric.ball (0 : V) (1 / ((n : ℝ) + 1))).indicator (fun u ↦ ‖F u‖) ω
  have hbound : ∀ n, ∀ᵐ ω : V ∂volume, ‖G n ω‖ ≤ ‖F ω‖ := fun n ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [G]
      by_cases hω : ω ∈ Metric.ball (0 : V) (1 / ((n : ℝ) + 1))
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (norm_nonneg _)]
      · rw [Set.indicator_of_notMem hω, norm_zero]; exact norm_nonneg _
  have hlim : ∀ᵐ ω : V ∂volume, Tendsto (fun n ↦ G n ω) atTop (𝓝 0) := by
    have hae : ∀ᵐ ω : V ∂volume, ω ≠ 0 := by
      rw [ae_iff, show {ω : V | ¬ω ≠ 0} = {(0 : V)} by ext; simp]
      exact measure_singleton (0 : V)
    filter_upwards [hae] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖ω‖)
    refine tendsto_const_nhds.congr' (Filter.eventually_ge_atTop N |>.mono fun n hn ↦ ?_)
    have hnot : ω ∉ Metric.ball (0 : V) (1 / ((n : ℝ) + 1)) := by
      rw [Metric.mem_ball, dist_zero_right, not_lt, div_le_iff₀ (by positivity)]
      have hgt : 1 / ‖ω‖ < (n : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).mpr hn]
      linarith [(div_lt_iff₀ (norm_pos_iff.mpr hω)).mp hgt]
    dsimp only [G]; rw [Set.indicator_of_notMem hnot]
  have ht := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖F ω‖)
    (fun _ ↦ hF.norm.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet)
    hF.norm hbound hlim
  simp only [integral_zero] at ht
  exact ht.congr fun n ↦ integral_indicator Metric.isOpen_ball.measurableSet

/-- Substitute Fourier inversion into a radial FTC integral and swap `∫ t in 0..1` with `∫ ω`. -/
private lemma ftc_oscillatory_rep {m : ℕ} (v : Fin m → V) (gC : Fin m → V → ℂ)
    (hgc : ∀ j, Continuous (gC j)) (hgi : ∀ j, Integrable (gC j))
    (hFi : ∀ j, Integrable (unitaryFourier (gC j))) (x : V) :
    ∫ t in (0 : ℝ)..1, ∑ j : Fin m, (⟪x, v j⟫ : ℂ) * gC j (t • x) =
      (((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * ∫ ω : V,
        (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) *
          (∑ j : Fin m, (⟪x, v j⟫ : ℂ) * unitaryFourier (gC j) ω) := by
  let F : Fin m → V → ℂ := fun j ↦ unitaryFourier (gC j)
  let scale : ℝ := (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  have hFc : ∀ j, Continuous (F j) := fun j ↦ continuous_unitaryFourier (hgi j)
  have hinv_t : ∀ t : ℝ, ∑ j : Fin m, (⟪x, v j⟫ : ℂ) * gC j (t • x) =
      (scale : ℂ) * ∫ ω : V, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I) *
        (∑ j : Fin m, (⟪x, v j⟫ : ℂ) * F j ω) := fun t ↦ by
    have hterm : ∀ j : Fin m, (⟪x, v j⟫ : ℂ) * gC j (t • x) =
        (scale : ℂ) * ∫ ω : V, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I) *
          ((⟪x, v j⟫ : ℂ) * F j ω) := fun j ↦ by
      have hinv := integral_cexp_mul_unitaryFourier_eq (hgc j) (hgi j) (hFi j) (t • x)
      rw [Complex.real_smul] at hinv
      rw [← hinv, mul_left_comm, ← integral_const_mul]
      exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [F]; rw [smul_eq_mul, real_inner_smul_right]; push_cast; ring))
    have hint_each : ∀ j ∈ (Finset.univ : Finset (Fin m)), Integrable
        (fun ω : V ↦ Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I) *
          ((⟪x, v j⟫ : ℂ) * F j ω)) := fun j _ ↦
      ((hFi j).norm.const_mul |⟪x, v j⟫|).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_mul_I, one_mul])
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, ← integral_finsetSum _ hint_each]
    exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (Finset.mul_sum ..).symm))
  have hswap_int : Integrable
      (Function.uncurry fun (t : ℝ) (ω : V) ↦
        Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I) *
          (∑ j : Fin m, (⟪x, v j⟫ : ℂ) * F j ω))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume) := by
    have hc : Continuous fun p : ℝ × V ↦
        Complex.exp ((p.1 : ℂ) * (⟪p.2, x⟫ : ℂ) * Complex.I) *
          (∑ j : Fin m, (⟪x, v j⟫ : ℂ) * F j p.2) :=
      (by fun_prop : Continuous fun p : ℝ × V ↦
        Complex.exp ((p.1 : ℂ) * (⟪p.2, x⟫ : ℂ) * Complex.I)).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hFc j).comp continuous_snd))
    refine (Integrable.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
        (integrable_finsetSum Finset.univ fun j _ ↦ (hFi j).norm.const_mul |⟪x, v j⟫|)).mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry]
    rw [one_mul, norm_mul, norm_cexp_mul_I, one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  rw [intervalIntegral.integral_congr fun t _ ↦ hinv_t t, intervalIntegral.integral_const_mul,
    intervalIntegral_integral_swap hswap_int]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [intervalIntegral.integral_mul_const]))

/-- Unified low-frequency remainder representation: for a bounded `B ⊆ V` and direction `v : V`,
a fixed smooth cutoff produces an `L¹` density `q` with radial first moment bounded by
`C * ∫ ω in Metric.ball 0 ε, ‖F ω‖` that reproduces the low-frequency oscillatory integral on `B`.
-/
private lemma exists_lowFreq_density {B : Set V} (hBdd : Bornology.IsBounded B) (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {F : V → ℂ}, Continuous F → Integrable F → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ q : V → ℂ,
          Integrable q ∧ Integrable (fun ξ : V ↦ ‖ξ‖ * ‖q ξ‖) ∧
          (∫ ξ : V, ‖ξ‖ * ‖q ξ‖) ≤ C * ∫ ω in Metric.ball (0 : V) ε, ‖F ω‖ ∧
          ∀ x ∈ B,
            ∫ ξ : V, (Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) - 1) * q ξ =
              (((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
                ∫ ω in Metric.ball (0 : V) ε,
                  (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) *
                    ((⟪x, v⟫ : ℂ) * F ω) := by
  let R : ℝ := max (domainRadius B) 0 + 1
  let ψ : ContDiffBump (0 : V) :=
    { rIn := R, rOut := R + 1, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let φ : V → ℂ := fun x ↦ ((ψ x : ℝ) : ℂ) * ((⟪x, v⟫ : ℝ) : ℂ)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : V ↦ ((⟪x, v⟫ : ℝ) : ℂ)) := by
      rw [show (fun x : V ↦ ((⟪x, v⟫ : ℝ) : ℂ)) = fun x : V ↦ Complex.ofRealCLM (innerSL ℝ v x) by
        ext x; simp [real_inner_comm]]
      exact Complex.ofRealCLM.contDiff.comp (innerSL ℝ v).contDiff
    exact (Complex.ofRealCLM.contDiff.comp ψ.contDiff).mul h2
  have hφ_supp : HasCompactSupport φ :=
    (ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hφF_int := integrable_unitaryFourier_of_contDiff_hasCompactSupport hφ_smooth hφ_supp
  have hφF1_int :=
    integrable_norm_mul_unitaryFourier_of_contDiff_hasCompactSupport hφ_smooth hφ_supp
  have hφF_cont : Continuous (unitaryFourier φ) := continuous_unitaryFourier hφ_int
  have hφ_on_B : ∀ x ∈ B, φ x = (⟪x, v⟫ : ℂ) := fun x hx ↦ by
    have hmem : x ∈ Metric.closedBall (0 : V) ψ.rIn := by
      simp only [Metric.mem_closedBall, dist_zero_right, ψ, R]
      exact (norm_le_domainRadius hBdd hx).trans (by linarith [le_max_left (domainRadius B) 0])
    simp [φ, ψ.one_of_mem_closedBall hmem]
  let scale : ℝ := (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  let I₀ : ℝ := ∫ η : V, ‖unitaryFourier φ η‖
  let I₁ : ℝ := ∫ η : V, ‖η‖ * ‖unitaryFourier φ η‖
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have hφ_shift : ∀ (x ω : V) (t : ℝ),
      (scale : ℂ) * ∫ ξ : V, (Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) - 1) *
          unitaryFourier φ (ξ - t • ω) =
        Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I) * φ x := fun x ω t ↦ by
    have hu_int := hφF_int.comp_sub_right (t • ω)
    have h1_int : Integrable
        (fun ξ : V ↦ Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) * unitaryFourier φ (ξ - t • ω)) :=
      hu_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hzero : (scale : ℂ) * ∫ ξ : V, unitaryFourier φ (ξ - t • ω) = 0 := by
      rw [integral_sub_right_eq_self (unitaryFourier φ) (t • ω)]
      simpa [scale, φ, Complex.real_smul] using
        integral_cexp_mul_unitaryFourier_eq hφ_cont hφ_int hφF_int 0
    have hrew : (fun ξ : V ↦ Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) *
          unitaryFourier φ (ξ - t • ω)) =
        fun ξ : V ↦ Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I) *
          (Complex.exp ((⟪ξ - t • ω, x⟫ : ℂ) * Complex.I) * unitaryFourier φ (ξ - t • ω)) := by
      ext ξ; rw [← mul_assoc, ← Complex.exp_add]
      congr 2; rw [inner_sub_left, real_inner_smul_left]; push_cast; ring
    rw [show (fun ξ : V ↦ (Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) - 1) *
          unitaryFourier φ (ξ - t • ω)) =
        fun ξ : V ↦ Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) * unitaryFourier φ (ξ - t • ω) -
          unitaryFourier φ (ξ - t • ω) by ext ξ; ring,
      integral_sub h1_int hu_int, mul_sub, hzero, sub_zero, hrew, integral_const_mul,
      integral_sub_right_eq_self
        (fun η : V ↦ Complex.exp ((⟪η, x⟫ : ℂ) * Complex.I) * unitaryFourier φ η) (t • ω),
      mul_left_comm]
    simpa [scale, Complex.real_smul] using congrArg
      (fun z : ℂ ↦ Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I) * z)
      (integral_cexp_mul_unitaryFourier_eq hφ_cont hφ_int hφF_int x)
  refine ⟨scale ^ 2 * (I₁ + I₀), by positivity, fun {F} hFc hFi {ε} hε hε1 ↦ ?_⟩
  let ν : Measure (V × ℝ) :=
    (volume.restrict (Metric.ball (0 : V) ε)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))
  have hν_ae : ∀ᵐ p ∂ν, p.1 ∈ Metric.ball (0 : V) ε ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [show ν = (volume.prod volume).restrict (Metric.ball (0 : V) ε ×ˢ Set.Ioc (0 : ℝ) 1) from
      Measure.prod_restrict _ _]
    exact ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioc)
  have hF_ν : Integrable (fun p : V × ℝ ↦ ‖F p.1‖) ν := by
    simpa using Integrable.mul_prod hFi.norm.integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
  let K : V → (V × ℝ) → ℂ := fun ξ p ↦ F p.1 * unitaryFourier φ (ξ - p.2 • p.1)
  have hK_cont : Continuous (Function.uncurry K) := by
    change Continuous fun z : V × (V × ℝ) ↦ F z.2.1 * unitaryFourier φ (z.1 - z.2.2 • z.2.1)
    fun_prop
  have hK_int : Integrable (Function.uncurry K) (volume.prod ν) := by
    rw [integrable_prod_iff' hK_cont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun p ↦
      (hφF_int.comp_sub_right (p.2 • p.1)).const_mul (F p.1), ?_⟩
    rw [show (fun p : V × ℝ ↦ ∫ ξ : V, ‖Function.uncurry K (ξ, p)‖) =
        fun p : V × ℝ ↦ ‖F p.1‖ * I₀ by
      ext p; dsimp [Function.uncurry, K, I₀]; simp_rw [norm_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun η : V ↦ ‖unitaryFourier φ η‖)]]
    exact hF_ν.mul_const I₀
  let q : V → ℂ := fun ξ ↦ ((scale ^ 2 : ℝ) : ℂ) * ∫ p : V × ℝ, K ξ p ∂ν
  have hq_int : Integrable q := hK_int.integral_prod_left.const_mul _
  let M : V → (V × ℝ) → ℝ := fun ξ p ↦ ‖ξ‖ * ‖K ξ p‖
  have hM_nn : ∀ ξ p, 0 ≤ M ξ p := fun _ _ ↦ by dsimp [M]; positivity
  have hM_cont : Continuous (Function.uncurry M) := continuous_fst.norm.mul hK_cont.norm
  have hM_slice : ∀ p : V × ℝ, p.1 ∈ Metric.ball (0 : V) ε ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 →
      Integrable (fun ξ : V ↦ M ξ p) volume ∧
        (∫ ξ : V, M ξ p) ≤ ‖F p.1‖ * (I₁ + I₀) := fun p ⟨hp1, hp2⟩ ↦ by
    have hshift : ‖p.2 • p.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp2.1]
      have hball : ‖p.1‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hp1
      exact (mul_le_mul hp2.2 hball.le (norm_nonneg _) zero_le_one).trans (by linarith)
    have hpt : ∀ ξ : V, M ξ p ≤ ‖F p.1‖ *
        (‖ξ - p.2 • p.1‖ * ‖unitaryFourier φ (ξ - p.2 • p.1)‖ +
          ‖unitaryFourier φ (ξ - p.2 • p.1)‖) := fun ξ ↦ by
      have htri : ‖ξ‖ ≤ ‖ξ - p.2 • p.1‖ + 1 := by
        simpa [sub_add_cancel] using (norm_add_le (ξ - p.2 • p.1) (p.2 • p.1)).trans (by linarith)
      dsimp [M, K]; rw [norm_mul]
      calc ‖ξ‖ * (‖F p.1‖ * ‖unitaryFourier φ (ξ - p.2 • p.1)‖)
          ≤ (‖ξ - p.2 • p.1‖ + 1) * (‖F p.1‖ * ‖unitaryFourier φ (ξ - p.2 • p.1)‖) := by gcongr
        _ = ‖F p.1‖ * (‖ξ - p.2 • p.1‖ * ‖unitaryFourier φ (ξ - p.2 • p.1)‖ +
              ‖unitaryFourier φ (ξ - p.2 • p.1)‖) := by ring
    have hdom := ((hφF1_int.comp_sub_right (p.2 • p.1)).add
      (hφF_int.norm.comp_sub_right (p.2 • p.1))).const_mul ‖F p.1‖
    have hM_s : Integrable (fun ξ : V ↦ M ξ p) volume :=
      hdom.mono' (hM_cont.comp (Continuous.prodMk_left p)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (hM_nn ξ p)]; exact hpt ξ)
    refine ⟨hM_s, (integral_mono hM_s hdom hpt).trans_eq ?_⟩
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (hφF1_int.comp_sub_right _) (hφF_int.norm.comp_sub_right _),
      integral_sub_right_eq_self (fun η : V ↦ ‖η‖ * ‖unitaryFourier φ η‖),
      integral_sub_right_eq_self (fun η : V ↦ ‖unitaryFourier φ η‖)]
  have hM_int : Integrable (Function.uncurry M) (volume.prod ν) := by
    rw [integrable_prod_iff' hM_cont.aestronglyMeasurable]
    refine ⟨hν_ae.mono fun p hp ↦ (hM_slice p hp).1,
      (hF_ν.mul_const (I₁ + I₀)).mono'
        (hM_cont.norm.aestronglyMeasurable.prod_swap.integral_prod_right')
        (hν_ae.mono fun p hp ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
            integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
              Real.norm_of_nonneg (hM_nn ξ p))]
          exact (hM_slice p hp).2)⟩
  have hq_mom_le : ∀ ξ : V, ‖ξ‖ * ‖q ξ‖ ≤ scale ^ 2 * ∫ p : V × ℝ, M ξ p ∂ν := fun ξ ↦ by
    dsimp [q, M]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_left_comm,
      integral_const_mul]
    gcongr; exact norm_integral_le_integral_norm _
  have hq1_int : Integrable (fun ξ : V ↦ ‖ξ‖ * ‖q ξ‖) :=
    (hM_int.integral_prod_left.const_mul (scale ^ 2)).mono'
      (continuous_norm.aestronglyMeasurable.mul hq_int.norm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hq_mom_le ξ)
  have hq1_bound : (∫ ξ : V, ‖ξ‖ * ‖q ξ‖) ≤
      scale ^ 2 * (I₁ + I₀) * ∫ ω in Metric.ball (0 : V) ε, ‖F ω‖ := by
    calc ∫ ξ : V, ‖ξ‖ * ‖q ξ‖
        ≤ ∫ ξ : V, scale ^ 2 * ∫ p : V × ℝ, M ξ p ∂ν :=
          integral_mono hq1_int (hM_int.integral_prod_left.const_mul (scale ^ 2)) hq_mom_le
      _ = scale ^ 2 * ∫ p : V × ℝ, (∫ ξ : V, M ξ p) ∂ν := by
          rw [integral_const_mul, integral_integral_swap hM_int]
      _ ≤ scale ^ 2 * ∫ p : V × ℝ, ‖F p.1‖ * (I₁ + I₀) ∂ν :=
          mul_le_mul_of_nonneg_left
            (integral_mono_ae hM_int.integral_prod_right (hF_ν.mul_const (I₁ + I₀))
              (hν_ae.mono fun p hp ↦ (hM_slice p hp).2))
            (by positivity)
      _ = scale ^ 2 * (I₁ + I₀) * ∫ ω in Metric.ball (0 : V) ε, ‖F ω‖ := by
          rw [integral_prod_mul (fun ω : V ↦ ‖F ω‖) (fun _t : ℝ ↦ I₁ + I₀),
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; ring
  refine ⟨q, hq_int, hq1_int, hq1_bound, fun x hx ↦ ?_⟩
  let Kx : V → (V × ℝ) → ℂ := fun ξ p ↦ (Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) - 1) * K ξ p
  have hKx_int : Integrable (Function.uncurry Kx) (volume.prod ν) := by
    have hKx_cont : Continuous (Function.uncurry Kx) := by
      change Continuous fun z : V × (V × ℝ) ↦
        (Complex.exp ((⟪z.1, x⟫ : ℂ) * Complex.I) - 1) * K z.1 z.2
      fun_prop
    refine (hK_int.norm.const_mul 2).mono' hKx_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp [Function.uncurry, Kx]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_cexp_sub_one_le_two ⟪z.1, x⟫) (norm_nonneg _))
  calc ∫ ξ : V, (Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) - 1) * q ξ
      = ((scale ^ 2 : ℝ) : ℂ) * ∫ p : V × ℝ, (∫ ξ : V, Kx ξ p) ∂ν := by
          rw [← integral_integral_swap hKx_int, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          dsimp only [q, Kx]
          rw [← mul_assoc, mul_comm _ ((scale ^ 2 : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
    _ = (scale : ℂ) * ∫ p : V × ℝ,
          F p.1 * (Complex.exp ((p.2 : ℂ) * (⟪p.1, x⟫ : ℂ) * Complex.I) * φ x) ∂ν := by
          rw [show ((scale ^ 2 : ℝ) : ℂ) = (scale : ℂ) * (scale : ℂ) by push_cast; ring,
            mul_assoc, ← integral_const_mul]
          refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
          dsimp only
          have hpull : ∫ ξ : V, Kx ξ p = F p.1 * ∫ ξ : V,
              (Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) - 1) * unitaryFourier φ (ξ - p.2 • p.1) := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
              dsimp only [Kx, K]; ring)
          rw [hpull, mul_left_comm, hφ_shift x p.1 p.2]
    _ = (scale : ℂ) * ∫ ω in Metric.ball (0 : V) ε,
          (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) *
            ((⟪x, v⟫ : ℂ) * F ω) := by
          have hp_int : Integrable (fun p : V × ℝ ↦
              F p.1 * (Complex.exp ((p.2 : ℂ) * (⟪p.1, x⟫ : ℂ) * Complex.I) * φ x)) ν :=
            (hF_ν.mul_const ‖φ x‖).mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ by
              rw [norm_mul, norm_mul, norm_cexp_mul_I, one_mul])
          rw [integral_prod _ hp_int]
          refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
          dsimp only; rw [intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
            dsimp only; rw [hφ_on_B x hx]; ring)

/-- From an outer-region pointwise bound `‖g ω‖ ≤ scale * N ω / ‖ω‖` on `(Metric.ball 0 ε)ᶜ`
(and `g = 0` inside `Metric.ball 0 ε`), deduce `g ∈ L¹`, `‖ω‖ * ‖g ω‖ ∈ L¹`, and the first-moment
bound `∫ ω, ‖ω‖ * ‖g ω‖ ≤ scale * ∫ ω, N ω`. -/
private lemma outer_density_integrable_and_moment {g : V → ℂ} {N : V → ℝ} {scale ε : ℝ}
    (hscale : 0 < scale) (hε : 0 < ε) (hN_nn : ∀ ω, 0 ≤ N ω) (hN : Integrable N)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_zero : ∀ ω ∉ (Metric.ball (0 : V) ε)ᶜ, g ω = 0)
    (hg_raw : ∀ ω ∈ (Metric.ball (0 : V) ε)ᶜ, ‖g ω‖ ≤ scale * N ω / ‖ω‖) :
    Integrable g ∧ Integrable (fun ω : V ↦ ‖ω‖ * ‖g ω‖) ∧
      (∫ ω : V, ‖ω‖ * ‖g ω‖) ≤ scale * ∫ ω : V, N ω := by
  let S : Set V := (Metric.ball (0 : V) ε)ᶜ
  have hg_int : Integrable g := (hN.const_mul (scale / ε)).mono' hg_meas
    (Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ S
      · have hge : ε ≤ ‖ω‖ := by simpa [S, Metric.mem_ball, dist_zero_right] using hω
        have hnn := hN_nn ω
        calc ‖g ω‖ ≤ scale * N ω / ‖ω‖ := hg_raw ω hω
          _ = (scale / ‖ω‖) * N ω := by ring
          _ ≤ (scale / ε) * N ω := by gcongr
      · rw [hg_zero ω hω, norm_zero]; have hnn := hN_nn ω; positivity)
  have hg1_le : ∀ ω : V, ‖ω‖ * ‖g ω‖ ≤ scale * N ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · have hω_pos : 0 < ‖ω‖ :=
        hε.trans_le (by simpa [S, Metric.mem_ball, dist_zero_right] using hω)
      calc ‖ω‖ * ‖g ω‖ ≤ ‖ω‖ * (scale * N ω / ‖ω‖) := by gcongr; exact hg_raw ω hω
        _ = scale * N ω := by field_simp [hω_pos.ne']
    · rw [hg_zero ω hω, norm_zero, mul_zero]; have hnn := hN_nn ω; positivity
  have hg1_int : Integrable (fun ω : V ↦ ‖ω‖ * ‖g ω‖) := (hN.const_mul scale).mono'
    (continuous_norm.aestronglyMeasurable.mul hg_int.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hg1_le ω)
  exact ⟨hg_int, hg1_int, (integral_mono hg1_int (hN.const_mul scale) hg1_le).trans_eq
    (integral_const_mul _ _)⟩

/-- Unified spectral bridge engine: given continuous integrable spectral components `F j`
representing `h x - h 0` via the FTC oscillatory integral and outer-region densities on
`(Metric.ball 0 ε)ᶜ` with first moment at most `M`, deduces `MemBarronOn B h` and
`barronConst B h ≤ domainRadius B * M`. -/
private lemma memBarronOn_and_barronConst_le_of_spectral_family [Nontrivial V]
    {B : Set V} (hB : B.Nonempty) (hBdd : Bornology.IsBounded B) {h : V → ℝ}
    {m : ℕ} (v : Fin m → V) (F : Fin m → V → ℂ) (M : ℝ)
    (hFc : ∀ j, Continuous (F j)) (hFi : ∀ j, Integrable (F j))
    (hftc : ∀ x : V, ((h x - h 0 : ℝ) : ℂ) =
      (((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * ∫ ω : V,
        (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) *
          (∑ j : Fin m, (⟪x, v j⟫ : ℂ) * F j ω))
    (houter : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ g : V → ℂ,
        Integrable g ∧ Integrable (fun ω : V ↦ ‖ω‖ * ‖g ω‖) ∧ (∫ ω : V, ‖ω‖ * ‖g ω‖) ≤ M ∧
        ∀ x ∈ B, ∫ ω : V, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * g ω =
          (((2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ω in (Metric.ball (0 : V) ε)ᶜ,
              (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) *
                (∑ j : Fin m, (⟪x, v j⟫ : ℂ) * F j ω)) :
    MemBarronOn B h ∧ barronConst B h ≤ domainRadius B * M := by
  let scale : ℝ := (2 * π : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  choose Cj _ hlow_j using fun j : Fin m ↦ exists_lowFreq_density hBdd (v j)
  have hstep : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → MemBarronOn B h ∧ barronConst B h ≤
      domainRadius B * (M + ∑ j : Fin m, Cj j * ∫ ω in Metric.ball (0 : V) ε, ‖F j ω‖) := by
    intro ε hε hε1
    obtain ⟨g, hg_int, hg1_int, hg1_bound, hg_rep⟩ := houter hε hε1
    choose qj hqj_int hqj1_int hqj1_bound hqj_rep using fun j : Fin m ↦
      hlow_j j (hFc j) (hFi j) hε hε1
    let q : V → ℂ := fun ξ ↦ ∑ j : Fin m, qj j ξ
    have hq_int : Integrable q := integrable_finsetSum Finset.univ fun j _ ↦ hqj_int j
    have hq1_le : ∀ ξ : V, ‖ξ‖ * ‖q ξ‖ ≤ ∑ j : Fin m, ‖ξ‖ * ‖qj j ξ‖ := fun ξ ↦
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg ξ)).trans_eq (Finset.mul_sum ..)
    have hq1_int : Integrable (fun ξ : V ↦ ‖ξ‖ * ‖q ξ‖) :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hqj1_int j).mono'
        (continuous_norm.aestronglyMeasurable.mul hq_int.norm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hq1_le ξ)
    have hq1_bound : (∫ ξ : V, ‖ξ‖ * ‖q ξ‖) ≤
        ∑ j : Fin m, Cj j * ∫ ω in Metric.ball (0 : V) ε, ‖F j ω‖ :=
      ((integral_mono hq1_int (integrable_finsetSum _ fun j _ ↦ hqj1_int j) hq1_le).trans_eq
        (integral_finsetSum _ fun j _ ↦ hqj1_int j)).trans
        (Finset.sum_le_sum fun j _ ↦ hqj1_bound j)
    let dens : V → ℂ := fun ω ↦ g ω + q ω
    have hdens : Integrable dens := hg_int.add hq_int
    have hsum1 : Integrable (fun ω : V ↦ ‖ω‖ * ‖g ω‖ + ‖ω‖ * ‖q ω‖) := hg1_int.add hq1_int
    have hdens1_le : ∀ ω : V, ‖ω‖ * ‖dens ω‖ ≤ ‖ω‖ * ‖g ω‖ + ‖ω‖ * ‖q ω‖ := fun ω ↦
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg ω)).trans_eq (mul_add ..)
    have hdens1 : Integrable (fun ω : V ↦ ‖ω‖ * ‖dens ω‖) :=
      hsum1.mono' (continuous_norm.aestronglyMeasurable.mul hdens.norm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hdens1_le ω)
    have hrep : ∀ x ∈ B, ((h x - h 0 : ℝ) : ℂ) =
        ∫ ω : V, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * dens ω := fun x hx ↦ by
      have hterm_int : ∀ j : Fin m, Integrable (fun ω : V ↦
          (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) *
            ((⟪x, v j⟫ : ℂ) * F j ω)) := fun j ↦
        integrable_intervalIntegral_cexp_mul (hFc j) (hFi j) x (⟪x, v j⟫ : ℂ)
      have hinner_eq : ∫ ω : V, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * q ω =
          (scale : ℂ) * ∫ ω in Metric.ball (0 : V) ε,
            (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) *
              (∑ j : Fin m, (⟪x, v j⟫ : ℂ) * F j ω) := by
        rw [show (fun ω : V ↦ (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * q ω) =
            fun ω : V ↦ ∑ j : Fin m, (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * qj j ω by
          ext ω; dsimp only [q]; rw [Finset.mul_sum],
          integral_finsetSum _ fun j _ ↦ integrable_phase_sub_one_mul (hqj_int j) x,
          Finset.sum_congr rfl fun j _ ↦ hqj_rep j x hx, ← Finset.mul_sum,
          ← integral_finsetSum _ fun j _ ↦ (hterm_int j).integrableOn]
        exact congrArg _ (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ω _ ↦
          (Finset.mul_sum ..).symm)
      have hfull_int : Integrable (fun ω : V ↦
          (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) *
            (∑ j : Fin m, (⟪x, v j⟫ : ℂ) * F j ω)) := by
        simpa only [Finset.mul_sum] using integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j
      rw [show (fun ω : V ↦ (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * dens ω) =
          fun ω : V ↦ (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * g ω +
            (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * q ω by ext ω; dsimp only [dens]; ring,
        integral_add (integrable_phase_sub_one_mul hg_int x)
          (integrable_phase_sub_one_mul hq_int x),
        hg_rep x hx, hinner_eq, ← mul_add, add_comm (∫ ω in (Metric.ball (0 : V) ε)ᶜ, _),
        integral_add_compl Metric.isOpen_ball.measurableSet hfull_int, ← hftc x]
    obtain ⟨hμ, hmom⟩ := isBarronMeasure_withDensityᵥ hdens hdens1 hrep
    have hrad_nn : 0 ≤ domainRadius B := domainRadius_nonneg hB hBdd
    refine ⟨⟨_, hμ⟩, ?_⟩
    calc barronConst B h
        ≤ domainRadius B * ∫ ω : V, ‖ω‖ * ‖dens ω‖ := by
          rw [← hmom]; exact barronConst_le_domainRadius_mul_integral_norm hB hBdd hμ
      _ ≤ domainRadius B * ((∫ ω : V, ‖ω‖ * ‖g ω‖) + ∫ ω : V, ‖ω‖ * ‖q ω‖) := by
          rw [← integral_add hg1_int hq1_int]
          exact mul_le_mul_of_nonneg_left (integral_mono hdens1 hsum1 hdens1_le) hrad_nn
      _ ≤ domainRadius B *
            (M + ∑ j : Fin m, Cj j * ∫ ω in Metric.ball (0 : V) ε, ‖F j ω‖) := by gcongr
  refine ⟨(hstep zero_lt_one le_rfl).1, ?_⟩
  have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ j : Fin m,
      Cj j * ∫ ω in Metric.ball (0 : V) (1 / ((n : ℝ) + 1)), ‖F j ω‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _j : Fin m, (0 : ℝ) by simp]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ by
      simpa using tendsto_const_nhds.mul (tendsto_setIntegral_ball_norm_zero (hFi j))
  have hlim : Tendsto (fun n : ℕ ↦ domainRadius B * (M + ∑ j : Fin m,
      Cj j * ∫ ω in Metric.ball (0 : V) (1 / ((n : ℝ) + 1)), ‖F j ω‖))
      atTop (𝓝 (domainRadius B * M)) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hsum_lim)
  exact ge_of_tendsto' hlim fun n ↦
    (hstep (by positivity) (by rw [div_le_one (by positivity)]; linarith)).2

end SpectralBridgeEngine

section DerivativeBridge1D

/-- **One-dimensional derivative Fourier bridge**: if `B ⊆ ℝ` is nonempty and bounded and
`h : ℝ → ℝ` is differentiable with continuous integrable derivative `h'` whose unitary Fourier
transform is integrable, then `h ∈ Γ_B` and `barronConst B h ≤ domainRadius B * derivBarronConst h`.
-/
theorem memBarronOn_and_barronConst_le_of_deriv {B : Set ℝ} (hB : B.Nonempty)
    (hBdd : Bornology.IsBounded B) {h : ℝ → ℝ} (hdiff : Differentiable ℝ h)
    (hc' : Continuous (deriv h)) (hh' : Integrable (deriv h))
    (hF' : Integrable (unitaryFourier (fun x : ℝ ↦ ((deriv h x : ℝ) : ℂ)))) :
    MemBarronOn B h ∧ barronConst B h ≤ domainRadius B * derivBarronConst h := by
  let h'C : ℝ → ℂ := fun x ↦ ((deriv h x : ℝ) : ℂ)
  let F : ℝ → ℂ := unitaryFourier h'C
  let scale : ℝ := (2 * π : ℝ) ^ (-(1 : ℝ) / 2)
  have hh'C : Integrable h'C := Complex.ofRealCLM.integrable_comp hh'
  have hc'C : Continuous h'C := Complex.continuous_ofReal.comp hc'
  have hFc : Continuous F := continuous_unitaryFourier hh'C
  have hscale_pos : 0 < scale := by positivity
  refine memBarronOn_and_barronConst_le_of_spectral_family hB hBdd (m := 1)
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ F) (derivBarronConst h) (fun _ ↦ hFc) (fun _ ↦ hF')
    (fun x ↦ ?_) (fun {ε} hε _ ↦ ?_)
  · have hftc_r : h x - h 0 = ∫ t in (0 : ℝ)..1, deriv h (t * x) * x := by
      have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ h (u * x)) (deriv h (t * x) * x) t := fun t ↦
        (hdiff (t * x)).hasDerivAt.comp t (by simpa using (hasDerivAt_id t).mul_const x)
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)).symm
    rw [← ftc_oscillatory_rep (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ h'C)
      (fun _ ↦ hc'C) (fun _ ↦ hh'C) (fun _ ↦ hF') x, hftc_r, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp [h'C, RCLike.inner_apply, mul_comm]
  · let S : Set ℝ := (Metric.ball (0 : ℝ) ε)ᶜ
    have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.compl
    let g : ℝ → ℂ := S.indicator fun ω ↦ (scale : ℂ) * F ω / (Complex.I * (ω : ℂ))
    have hg_meas : AEStronglyMeasurable g volume := ((measurable_const.mul hFc.measurable).div
      (measurable_const.mul Complex.continuous_ofReal.measurable)).aestronglyMeasurable.indicator
      hS_meas
    obtain ⟨hg_int, hg1_int, hg1_le⟩ := outer_density_integrable_and_moment hscale_pos hε
      (fun _ ↦ norm_nonneg _) hF'.norm hg_meas (fun ω hω ↦ Set.indicator_of_notMem hω _)
      (fun ω hω ↦ by
        dsimp only [g]
        rw [Set.indicator_of_mem hω, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le])
    refine ⟨g, hg_int, hg1_int, by simpa [derivBarronConst_def, scale] using hg1_le, fun x _ ↦ ?_⟩
    rw [Module.finrank_self, Nat.cast_one, ← integral_indicator hS_meas, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [g]
    by_cases hω : ω ∈ S
    · have habs : ε ≤ |ω| := by
        simpa [S, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hω
      have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (hε.trans_le habs))
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have hI := intervalIntegral_cexp_mul_I (x * ω)
      conv_lhs at hI => rhs; rw [Complex.ofReal_mul]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, one_mul]
      rw [← hI, mul_div_assoc', div_eq_iff (mul_ne_zero Complex.I_ne_zero hω_ne)]
      dsimp only [scale]; ring
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, mul_zero]

/-- Membership corollary of the one-dimensional derivative Fourier bridge. -/
theorem memBarronOn_of_deriv {B : Set ℝ} (hB : B.Nonempty) (hBdd : Bornology.IsBounded B)
    {h : ℝ → ℝ} (hdiff : Differentiable ℝ h) (hc' : Continuous (deriv h))
    (hh' : Integrable (deriv h))
    (hF' : Integrable (unitaryFourier (fun x : ℝ ↦ ((deriv h x : ℝ) : ℂ)))) :
    MemBarronOn B h :=
  (memBarronOn_and_barronConst_le_of_deriv hB hBdd hdiff hc' hh' hF').1

/-- Barron constant bound corollary of the one-dimensional derivative Fourier bridge. -/
theorem barronConst_le_domainRadius_mul_derivBarronConst {B : Set ℝ} (hB : B.Nonempty)
    (hBdd : Bornology.IsBounded B) {h : ℝ → ℝ} (hdiff : Differentiable ℝ h)
    (hc' : Continuous (deriv h)) (hh' : Integrable (deriv h))
    (hF' : Integrable (unitaryFourier (fun x : ℝ ↦ ((deriv h x : ℝ) : ℂ)))) :
    barronConst B h ≤ domainRadius B * derivBarronConst h :=
  (memBarronOn_and_barronConst_le_of_deriv hB hBdd hdiff hc' hh' hF').2

end DerivativeBridge1D

section GradientBridgeND

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Fourier-side Schwarz curl-free identity**: for a `C^2` real function `h` on `V` with
integrable first and second Fréchet derivatives, the unitary Fourier transforms of its directional
derivatives satisfy `⟪ω, u⟫ * unitaryFourier (∂_v h) ω = ⟪ω, v⟫ * unitaryFourier (∂_u h) ω`. -/
theorem inner_mul_unitaryFourier_fderiv_eq {h : V → ℝ} (hc2 : ContDiff ℝ 2 h)
    (hh' : Integrable (fderiv ℝ h)) (hh'' : Integrable (fderiv ℝ (fderiv ℝ h))) (u v ω : V) :
    (⟪ω, u⟫ : ℂ) * unitaryFourier (fun x : V ↦ ((fderiv ℝ h x v : ℝ) : ℂ)) ω =
      (⟪ω, v⟫ : ℂ) * unitaryFourier (fun x : V ↦ ((fderiv ℝ h x u : ℝ) : ℂ)) ω := by
  let L : V → (V →L[ℝ] ℝ) →L[ℝ] ℂ := fun w ↦
    Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ w)
  let g : V → V → ℂ := fun w x ↦ L w (fderiv ℝ h x)
  have hdiff1 : Differentiable ℝ (fderiv ℝ h) :=
    (hc2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg_fderiv : ∀ w x : V, fderiv ℝ (g w) x = (L w).comp (fderiv ℝ (fderiv ℝ h) x) :=
    fun w x ↦ ((L w).hasFDerivAt.comp x (hdiff1 x).hasFDerivAt).fderiv
  have hg_fderiv_int : ∀ w : V, Integrable (fderiv ℝ (g w)) := fun w ↦ by
    have heq : fderiv ℝ (g w) = fun x : V ↦
        (ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) ℂ (L w)) (fderiv ℝ (fderiv ℝ h) x) := by
      ext x z; simp [hg_fderiv]
    rw [heq]; exact (ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) ℂ (L w)).integrable_comp hh''
  have h1 := unitaryFourier_fderiv_apply ((L v).integrable_comp hh')
    ((L v).differentiable.comp hdiff1) (hg_fderiv_int v) u ω
  have h2 := unitaryFourier_fderiv_apply ((L u).integrable_comp hh')
    ((L u).differentiable.comp hdiff1) (hg_fderiv_int u) v ω
  have hsymm : (fun x : V ↦ fderiv ℝ (g v) x u) = fun x : V ↦ fderiv ℝ (g u) x v := by
    ext x
    simp only [hg_fderiv, ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.apply_apply,
      Complex.ofRealCLM_apply]
    exact congrArg (fun r : ℝ ↦ (r : ℂ)) ((hc2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) u v)
  rw [hsymm, h2] at h1
  simp only [smul_eq_mul, mul_assoc] at h1
  exact mul_left_cancel₀ Complex.I_ne_zero h1.symm

/-- **Multidimensional gradient Fourier bridge**: if `B ⊆ V` is nonempty and bounded in a
finite-dimensional real inner product space `V`, and `h : V → ℝ` is `C^2` with integrable first
and second Fréchet derivatives and integrable partial-derivative unitary Fourier transforms, then
`h ∈ Γ_B` and `barronConst B h ≤ domainRadius B * gradBarronConst h`. -/
theorem memBarronOn_and_barronConst_le_of_grad {B : Set V} (hB : B.Nonempty)
    (hBdd : Bornology.IsBounded B) {h : V → ℝ} (hc2 : ContDiff ℝ 2 h)
    (hh' : Integrable (fderiv ℝ h)) (hh'' : Integrable (fderiv ℝ (fderiv ℝ h)))
    (hF' : ∀ j : Fin (Module.finrank ℝ V),
      Integrable (unitaryFourier
        (fun x : V ↦ ((fderiv ℝ h x (stdOrthonormalBasis ℝ V j) : ℝ) : ℂ)))) :
    MemBarronOn B h ∧ barronConst B h ≤ domainRadius B * gradBarronConst h := by
  by_cases hdim : Module.finrank ℝ V = 0
  · have hsub : Subsingleton V := (Module.finrank_zero_iff (R := ℝ) (M := V)).mp hdim
    have hμ0 : IsBarronMeasure B h (0 : ComplexMeasure V) :=
      ⟨by simp, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
    exact ⟨⟨0, hμ0⟩, (barronConst_le_of_isBarronMeasure hB hBdd hμ0).trans
      (by simpa using mul_nonneg (domainRadius_nonneg hB hBdd) (gradBarronConst_nonneg h))⟩
  · have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hdim)
    let d : ℕ := Module.finrank ℝ V
    let b := stdOrthonormalBasis ℝ V
    let gC : Fin d → V → ℂ := fun j x ↦ ((fderiv ℝ h x (b j) : ℝ) : ℂ)
    let F : Fin d → V → ℂ := fun j ↦ unitaryFourier (gC j)
    let scale : ℝ := (2 * π : ℝ) ^ (-(d : ℝ) / 2)
    have hscale_pos : 0 < scale := by positivity
    have hdiff1 : Differentiable ℝ h := hc2.differentiable (by norm_num)
    have hcont1 : Continuous (fderiv ℝ h) := (hc2.fderiv_right (m := 1) (by norm_num)).continuous
    have hgC_cont : ∀ j : Fin d, Continuous (gC j) := fun j ↦
      Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp hcont1)
    have hgC_int : ∀ j : Fin d, Integrable (gC j) := fun j ↦
      Complex.ofRealCLM.integrable_comp ((ContinuousLinearMap.apply ℝ ℝ (b j)).integrable_comp hh')
    have hFc : ∀ j : Fin d, Continuous (F j) := fun j ↦ continuous_unitaryFourier (hgC_int j)
    have hrepr : ∀ x : V, ∑ j : Fin d, ⟪x, b j⟫ • b j = x := fun x ↦ by
      simpa [real_inner_comm] using b.sum_repr' x
    have hparseval_inner : ∀ u x : V, ∑ j : Fin d, ⟪u, b j⟫ * ⟪x, b j⟫ = ⟪u, x⟫ := fun u x ↦ by
      conv_rhs => rw [← hrepr x]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm]
    have hparseval_norm_sq : ∀ ω : V, ∑ k : Fin d, ⟪ω, b k⟫ ^ 2 = ‖ω‖ ^ 2 := fun ω ↦ by
      simpa [sq, real_inner_self_eq_norm_sq] using hparseval_inner ω ω
    let N : V → ℝ := fun ω ↦ Real.sqrt (∑ j : Fin d, ‖F j ω‖ ^ 2)
    have hN_int : Integrable N :=
      (integrable_finsetSum Finset.univ fun j _ ↦ (hF' j).norm).mono'
        (Real.continuous_sqrt.comp
          (continuous_finsetSum _ fun j _ ↦ (hFc j).norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun j _ ↦ norm_nonneg _,
            Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ norm_nonneg _⟩)
    refine memBarronOn_and_barronConst_le_of_spectral_family hB hBdd
      b F (gradBarronConst h) hFc hF' (fun x ↦ ?_) (fun {ε} hε _ ↦ ?_)
    · have hftc_r : h x - h 0 = ∫ t in (0 : ℝ)..1, fderiv ℝ h (t • x) x := by
        have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ h (u • x)) (fderiv ℝ h (t • x) x) t :=
          fun t ↦ (hdiff1 (t • x)).hasFDerivAt.comp_hasDerivAt t
            (by simpa using (hasDerivAt_id t).smul_const x)
        have hint_t : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ h (t • x) x) volume 0 1 :=
          ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp
            (hcont1.comp (continuous_id.smul continuous_const))).intervalIntegrable 0 1
        simpa using
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_t).symm
      rw [← ftc_oscillatory_rep b gC hgC_cont hgC_int hF' x, hftc_r,
        ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hexp : fderiv ℝ h (t • x) x = ∑ j : Fin d, ⟪x, b j⟫ * fderiv ℝ h (t • x) (b j) := by
        conv_lhs => arg 2; rw [← hrepr x]
        rw [map_sum]; simp
      rw [hexp]; push_cast; rfl
    · let S : Set V := (Metric.ball (0 : V) ε)ᶜ
      have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.compl
      let g : V → ℂ := S.indicator fun ω ↦
        (scale : ℂ) * (∑ k : Fin d, (⟪ω, b k⟫ : ℂ) * F k ω) / (Complex.I * ((‖ω‖ : ℂ) ^ 2))
      have hcs : ∀ ω : V, ‖∑ k : Fin d, (⟪ω, b k⟫ : ℂ) * F k ω‖ ≤ ‖ω‖ * N ω := fun ω ↦ by
        have h1 : ‖∑ k : Fin d, (⟪ω, b k⟫ : ℂ) * F k ω‖ ≤ ∑ k : Fin d, |⟪ω, b k⟫| * ‖F k ω‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun k : Fin d ↦ |⟪ω, b k⟫|) (g := fun k : Fin d ↦ ‖F k ω‖)
        rw [show ∑ k : Fin d, |⟪ω, b k⟫| ^ 2 = ‖ω‖ ^ 2 by
          simp_rw [sq_abs]; exact hparseval_norm_sq ω] at hsq
        have hnn_l : 0 ≤ ∑ k : Fin d, |⟪ω, b k⟫| * ‖F k ω‖ := Finset.sum_nonneg fun _ _ ↦ by
          positivity
        have hnn_r : 0 ≤ ‖ω‖ * N ω := by positivity
        refine h1.trans ?_
        nlinarith [sq_nonneg (∑ k : Fin d, |⟪ω, b k⟫| * ‖F k ω‖ - ‖ω‖ * N ω),
          Real.sq_sqrt (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg ‖F k ω‖)]
      have hg_meas : AEStronglyMeasurable g volume :=
        ((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).measurable.mul
              (hFc k).measurable)).div
          (measurable_const.mul
            ((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const 2)))
          |>.aestronglyMeasurable.indicator hS_meas
      obtain ⟨hg_int, hg1_int, hg1_le⟩ := outer_density_integrable_and_moment hscale_pos hε
        (fun _ ↦ Real.sqrt_nonneg _) hN_int hg_meas (fun ω hω ↦ Set.indicator_of_notMem hω _)
        (fun ω hω ↦ by
          have hω_pos : 0 < ‖ω‖ :=
            hε.trans_le (by simpa [S, Metric.mem_ball, dist_zero_right] using hω)
          dsimp only [g]
          rw [Set.indicator_of_mem hω, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hscale_pos.le, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg ω)]
          calc scale * ‖∑ k : Fin d, (⟪ω, b k⟫ : ℂ) * F k ω‖ / ‖ω‖ ^ 2
              ≤ scale * (‖ω‖ * N ω) / ‖ω‖ ^ 2 := by gcongr; exact hcs ω
            _ = scale * N ω / ‖ω‖ := by field_simp [hω_pos.ne'])
      refine ⟨g, hg_int, hg1_int, by simpa [gradBarronConst_def, scale, N, F, gC, b] using hg1_le,
        fun x _ ↦ ?_⟩
      rw [← integral_indicator hS_meas, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [g]
      by_cases hω : ω ∈ S
      · have hω_ne : ((‖ω‖ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
          (hε.trans_le (by simpa [S, Metric.mem_ball, dist_zero_right] using hω)).ne')
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        have halg : (⟪ω, x⟫ : ℂ) * (∑ k : Fin d, (⟪ω, b k⟫ : ℂ) * F k ω) =
            ((‖ω‖ : ℂ) ^ 2) * (∑ j : Fin d, (⟪x, b j⟫ : ℂ) * F j ω) := by
          have hin : (⟪ω, x⟫ : ℂ) = ∑ j : Fin d, (⟪ω, b j⟫ : ℂ) * (⟪x, b j⟫ : ℂ) := by
            exact_mod_cast (hparseval_inner ω x).symm
          have hsq : ((‖ω‖ : ℂ) ^ 2) = ∑ k : Fin d, (⟪ω, b k⟫ : ℂ) ^ 2 := by
            exact_mod_cast (hparseval_norm_sq ω).symm
          rw [hin, hsq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          linear_combination (⟪x, b j⟫ : ℂ) * (⟪ω, b k⟫ : ℂ) *
            inner_mul_unitaryFourier_fderiv_eq hc2 hh' hh'' (b j) (b k) ω
        rw [← intervalIntegral_cexp_mul_I ⟪ω, x⟫, mul_div_assoc',
          div_eq_iff (mul_ne_zero Complex.I_ne_zero hω_ne)]
        linear_combination (scale : ℂ) * Complex.I *
          (∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * (⟪ω, x⟫ : ℂ) * Complex.I)) * halg
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, mul_zero]

/-- Membership corollary of the multidimensional gradient Fourier bridge. -/
theorem memBarronOn_of_grad {B : Set V} (hB : B.Nonempty) (hBdd : Bornology.IsBounded B)
    {h : V → ℝ} (hc2 : ContDiff ℝ 2 h) (hh' : Integrable (fderiv ℝ h))
    (hh'' : Integrable (fderiv ℝ (fderiv ℝ h)))
    (hF' : ∀ j : Fin (Module.finrank ℝ V),
      Integrable (unitaryFourier
        (fun x : V ↦ ((fderiv ℝ h x (stdOrthonormalBasis ℝ V j) : ℝ) : ℂ)))) :
    MemBarronOn B h :=
  (memBarronOn_and_barronConst_le_of_grad hB hBdd hc2 hh' hh'' hF').1

/-- Barron constant bound corollary of the multidimensional gradient Fourier bridge. -/
theorem barronConst_le_domainRadius_mul_gradBarronConst {B : Set V} (hB : B.Nonempty)
    (hBdd : Bornology.IsBounded B) {h : V → ℝ} (hc2 : ContDiff ℝ 2 h)
    (hh' : Integrable (fderiv ℝ h)) (hh'' : Integrable (fderiv ℝ (fderiv ℝ h)))
    (hF' : ∀ j : Fin (Module.finrank ℝ V),
      Integrable (unitaryFourier
        (fun x : V ↦ ((fderiv ℝ h x (stdOrthonormalBasis ℝ V j) : ℝ) : ℂ)))) :
    barronConst B h ≤ domainRadius B * gradBarronConst h :=
  (memBarronOn_and_barronConst_le_of_grad hB hBdd hc2 hh' hh'' hF').2

end GradientBridgeND

end FourierBarron
