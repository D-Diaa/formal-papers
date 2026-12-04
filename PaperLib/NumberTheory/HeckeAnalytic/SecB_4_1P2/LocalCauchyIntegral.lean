module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.DiracComb
public import Mathlib.Analysis.MellinInversion

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Local Cauchy Integrals and Mellin–Dirac Comb Explicit Formula

This module develops the Cauchy contour shift and Mellin–Dirac comb explicit formula for a single
unramified local Euler factor `L_v(s) = (1 - c * q ^ (-s))⁻¹` (`q > 1`, `‖c‖ = 1`, e.g.
`c = exp (-I * θ)`), for any strip-holomorphic test function `Φ` with quadratic vertical decay
`O((1 + t ^ 2)⁻¹)` on `Set.Icc d a` with `d < σ < a` — with no upper restriction `a ≤ 2`.

## Main definitions

* `HeckeAnalytic.localEulerLogDeriv`: the logarithmic derivative
  `-(Real.log q : ℂ) * c * (q : ℂ) ^ (-s) / (1 - c * (q : ℂ) ^ (-s))`.
* `HeckeAnalytic.localEulerPole`: the vertical arithmetic progression of simple poles
  `σ + ((2 * π * k - θ) / log q) * I` (`k : ℤ`) of `localEulerLogDeriv q (exp (-I * θ)) (s - σ)`.

## Main results

* `HeckeAnalytic.logDeriv_localEulerFactor`: identification of
  `logDeriv (localEulerFactor q c)` with `localEulerLogDeriv q c` for `0 < q` away from poles
  `1 - c * q ^ (-s) ≠ 0`.
* `HeckeAnalytic.residue_mul_localEulerLogDeriv`: each pole `s_k` is simple with residue
  `-Φ s_k` for `Φ * localEulerLogDeriv`.
* `HeckeAnalytic.localCauchy_line_shift`: asymptotic residue shift from `Re s = a > σ` to
  `Re s = d < σ` using avoiding horizontal heights `((±2π (N + 1/2) - θ) / log q)`.
* `HeckeAnalytic.localCauchy_right_line_unfolding` and
  `HeckeAnalytic.localCauchy_left_line_unfolding`: Fubini series unfolding in terms of
  `mellinInv`.
* `HeckeAnalytic.mellin_localEulerLogDeriv_right_line` and
  `HeckeAnalytic.mellin_localDiracComb_explicit_formula`: Mellin–Dirac comb explicit formula
  via `mellinInv_mellin_eq`, valid for all `d < σ < a`.
* `HeckeAnalytic.mellin_logGaussian_explicit_formula_witness`: non-vacuity witness on the
  log-Gaussian `x ↦ exp (-(log x) ^ 2)` with `a = 5 > 2`.
-/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace HeckeAnalytic

/-! ### 1. Local Logarithmic Derivative and Pole Structure -/

/-- The logarithmic derivative `-(log q) * c * q ^ (-s) / (1 - c * q ^ (-s))` of the local
Euler factor. -/
def localEulerLogDeriv (q : ℝ) (c s : ℂ) : ℂ :=
  -(Real.log q : ℂ) * c * (q : ℂ) ^ (-s) / (1 - c * (q : ℂ) ^ (-s))

/-- Definition of `localEulerLogDeriv`. -/
theorem localEulerLogDeriv_def (q : ℝ) (c s : ℂ) :
    localEulerLogDeriv q c s =
      -(Real.log q : ℂ) * c * (q : ℂ) ^ (-s) / (1 - c * (q : ℂ) ^ (-s)) :=
  rfl

/-- The `k`-th vertical pole `σ + ((2 * π * k - θ) / log q) * I` of the `σ`-shifted local
logarithmic derivative with phase `c = exp (-I * θ)`. -/
def localEulerPole (q θ σ : ℝ) (k : ℤ) : ℂ :=
  (σ : ℂ) + ((2 * Real.pi * (k : ℝ) - θ) / Real.log q : ℝ) * Complex.I

/-- Definition of `localEulerPole`. -/
theorem localEulerPole_def (q θ σ : ℝ) (k : ℤ) :
    localEulerPole q θ σ k =
      (σ : ℂ) + ((2 * Real.pi * (k : ℝ) - θ) / Real.log q : ℝ) * Complex.I := rfl

@[simp, grind =]
theorem localEulerPole_re (q θ σ : ℝ) (k : ℤ) : (localEulerPole q θ σ k).re = σ := by
  simp [localEulerPole]

@[simp, grind =]
theorem localEulerPole_im (q θ σ : ℝ) (k : ℤ) :
    (localEulerPole q θ σ k).im = (2 * Real.pi * (k : ℝ) - θ) / Real.log q := by
  simp [localEulerPole]

/-- Subtracting the real shift `σ` from `localEulerPole q θ σ k` gives `localEulerPole q θ 0 k`. -/
@[simp]
theorem localEulerPole_sub (q θ σ : ℝ) (k : ℤ) :
    localEulerPole q θ σ k - (σ : ℂ) = localEulerPole q θ 0 k := by simp [localEulerPole]

/-- For `1 < q`, the pole indexing `k ↦ localEulerPole q θ σ k` is injective. -/
theorem localEulerPole_injective {q : ℝ} (hq : 1 < q) (θ σ : ℝ) :
    Function.Injective (localEulerPole q θ σ) := by
  intro j k hjk
  have him : (localEulerPole q θ σ j).im = (localEulerPole q θ σ k).im :=
    congrArg Complex.im hjk
  simp only [localEulerPole_im] at him
  have hlog : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcast : (j : ℝ) = (k : ℝ) := by
    have h1 := congrArg (· * Real.log q) him
    rw [div_mul_cancel₀ _ hlog, div_mul_cancel₀ _ hlog] at h1
    exact mul_left_cancel₀ hpi (by linarith)
  exact Int.cast_injective hcast

private lemma ofReal_cpow_eq_exp_mul_log {q : ℝ} (hq : 0 < q) (z : ℂ) :
    (q : ℂ) ^ z = Complex.exp (z * (Real.log q : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
    ← Complex.ofReal_log hq.le, mul_comm]

private lemma hasDerivAt_one_sub_twist_cpow {q : ℝ} (hq : 0 < q) (c s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z))
      ((Real.log q : ℂ) * c * (q : ℂ) ^ (-s)) s := by
  have h1 : HasDerivAt (fun z : ℂ ↦ -z * (Real.log q : ℂ)) (-(Real.log q : ℂ)) s := by
    simpa using ((hasDerivAt_id s).neg.mul_const (Real.log q : ℂ))
  have h2 : HasDerivAt (fun z : ℂ ↦ (q : ℂ) ^ (-z))
      (-(Real.log q : ℂ) * (q : ℂ) ^ (-s)) s := by
    have he := h1.cexp
    simp only [← ofReal_cpow_eq_exp_mul_log hq] at he
    simpa [mul_comm] using he
  have h3 := (hasDerivAt_const s (1 : ℂ)).sub (h2.const_mul c)
  convert h3 using 1
  ring

private lemma differentiable_one_sub_twist_cpow {q : ℝ} (hq : 0 < q) (c : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z)) := fun s ↦
  (hasDerivAt_one_sub_twist_cpow hq c s).differentiableAt

/-- For `0 < q` and `1 - c * q ^ (-s) ≠ 0`,
`logDeriv (localEulerFactor q c) s = localEulerLogDeriv q c s`. -/
theorem logDeriv_localEulerFactor {q : ℝ} (hq : 0 < q) (c : ℂ) {s : ℂ}
    (hden : 1 - c * (q : ℂ) ^ (-s) ≠ 0) :
    logDeriv (localEulerFactor q c) s = localEulerLogDeriv q c s := by
  have hfun : localEulerFactor q c = (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z))⁻¹ :=
    funext (localEulerFactor_def q c)
  rw [hfun]
  have hd := (hasDerivAt_one_sub_twist_cpow hq c s).inv hden
  rw [logDeriv_apply, hd.deriv, Pi.inv_apply, localEulerLogDeriv_def]
  field_simp [hden]

private lemma exp_twist_cpow_eq {q : ℝ} (hq : 0 < q) (θ σ : ℝ) (s : ℂ) :
    Complex.exp (-Complex.I * (θ : ℂ)) * (q : ℂ) ^ ((σ : ℂ) - s) =
      Complex.exp (-Complex.I * (θ : ℂ) + ((σ : ℂ) - s) * (Real.log q : ℂ)) := by
  rw [ofReal_cpow_eq_exp_mul_log hq, ← Complex.exp_add]

/-- Characterization of the poles of the `σ`-shifted local logarithmic derivative:
`1 - exp (-I * θ) * q ^ (σ - s) = 0` iff `s = localEulerPole q θ σ k` for some `k : ℤ`. -/
theorem one_sub_exp_cpow_eq_zero_iff {q : ℝ} (hq : 1 < q) (θ σ : ℝ) (s : ℂ) :
    1 - Complex.exp (-Complex.I * (θ : ℂ)) * (q : ℂ) ^ ((σ : ℂ) - s) = 0 ↔
      ∃ k : ℤ, s = localEulerPole q θ σ k := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hlogC : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog
  rw [sub_eq_zero, eq_comm, exp_twist_cpow_eq hq0 θ σ s, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, Complex.ext ?_ ?_⟩
    · have h1 := congrArg Complex.re hm
      simp only [add_re, mul_re, neg_re, I_re, zero_mul, neg_zero, ofReal_re, I_im, mul_im,
        ofReal_im, mul_zero, sub_zero, zero_add, sub_re, intCast_re, intCast_im,
        re_ofNat, im_ofNat] at h1
      have hre : (σ - s.re) * Real.log q = 0 := by simpa using h1
      rcases mul_eq_zero.mp hre with h | h
      · simp [localEulerPole]; linarith
      · exact absurd h hlog
    · have h1 := congrArg Complex.im hm
      simp only [add_im, mul_im, neg_re, I_re, zero_mul, neg_zero, ofReal_re, neg_im, I_im,
        ofReal_im, sub_im, mul_re, intCast_re, intCast_im, im_ofNat, re_ofNat] at h1
      have hdiv : 2 * Real.pi * ((-m : ℤ) : ℝ) - θ = s.im * Real.log q := by
        push_cast; linarith
      simp only [localEulerPole_im, hdiv, mul_div_cancel_right₀ _ hlog]
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    simp only [localEulerPole, Int.cast_neg]
    push_cast
    field_simp [hlogC]
    ring

/-- At every pole `s_k = localEulerPole q θ σ k` lying in `U`, `s ↦ Φ s * localEulerLogDeriv ...`
is meromorphic at `s_k` with simple-pole residue `-Φ (localEulerPole q θ σ k)`. -/
theorem residue_mul_localEulerLogDeriv {q : ℝ} (hq : 1 < q) (θ σ : ℝ) {U : Set ℂ} (hU : IsOpen U)
    {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) (k : ℤ) (hkU : localEulerPole q θ σ k ∈ U) :
    MeromorphicAt (fun s ↦ Φ s * localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
        (s - (σ : ℂ))) (localEulerPole q θ σ k) ∧
      TauCeti.Contour.residue
        (fun s ↦ Φ s * localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ))) (s - (σ : ℂ)))
        (localEulerPole q θ σ k) = -Φ (localEulerPole q θ σ k) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  set c : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  set s₀ : ℂ := localEulerPole q θ σ k
  set g : ℂ → ℂ := fun z ↦ 1 - c * (q : ℂ) ^ ((σ : ℂ) - z)
  have hg_zero : g s₀ = 0 := (one_sub_exp_cpow_eq_zero_iff hq θ σ s₀).mpr ⟨k, rfl⟩
  have hcpow_one : c * (q : ℂ) ^ ((σ : ℂ) - s₀) = 1 := by
    have := hg_zero; dsimp only [g] at this; exact (sub_eq_zero.mp this).symm
  have hg_deriv : HasDerivAt g (Real.log q : ℂ) s₀ := by
    have hd := (hasDerivAt_one_sub_twist_cpow hq0 c (s₀ - (σ : ℂ))).comp s₀
      ((hasDerivAt_id s₀).sub_const (σ : ℂ))
    simp only [mul_one] at hd
    have hval : (Real.log q : ℂ) * c * (q : ℂ) ^ (-(s₀ - (σ : ℂ))) = (Real.log q : ℂ) := by
      rw [show -(s₀ - (σ : ℂ)) = (σ : ℂ) - s₀ by ring, mul_assoc, hcpow_one, mul_one]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp only [Function.comp_apply, g, id]
      rw [show -(z - (σ : ℂ)) = (σ : ℂ) - z by ring])
  have hslope : Tendsto (slope g s₀) (𝓝[≠] s₀) (𝓝 (Real.log q : ℂ)) := hg_deriv.tendsto_slope
  have hslope_ne : ∀ᶠ z in 𝓝[≠] s₀, slope g s₀ z ≠ 0 := hslope.eventually_ne hlog
  have hΦ_an : AnalyticAt ℂ Φ s₀ := (DifferentiableOn.analyticOnNhd hΦ hU) s₀ hkU
  have hΦ_ev : ∀ᶠ z in 𝓝[≠] s₀, DifferentiableAt ℂ Φ z :=
    (hΦ_an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono fun _ hz ↦
      hz.differentiableAt
  have hnum_diff :
      Differentiable ℂ (fun z : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ ((σ : ℂ) - z)) := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ ↦ ((σ : ℂ) - w) * (Real.log q : ℂ))
        (-(Real.log q : ℂ)) z := by
      simpa using ((hasDerivAt_const z (σ : ℂ)).sub (hasDerivAt_id z)).mul_const (Real.log q : ℂ)
    have heq : (fun w : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ ((σ : ℂ) - w)) =
        fun w : ℂ ↦ (-(Real.log q : ℂ) * c) * Complex.exp (((σ : ℂ) - w) * (Real.log q : ℂ)) := by
      ext w; rw [ofReal_cpow_eq_exp_mul_log hq0]
    rw [heq]
    exact (h1.cexp.const_mul _).differentiableAt
  have hg_diff : Differentiable ℂ g := by
    have hg_eq : g = (fun z : ℂ ↦ 1 - c * (q : ℂ) ^ (-z)) ∘ (fun z : ℂ ↦ z - (σ : ℂ)) := by
      ext z; simp only [Function.comp_apply, g]; rw [show -(z - (σ : ℂ)) = (σ : ℂ) - z by ring]
    rw [hg_eq]
    exact (differentiable_one_sub_twist_cpow hq0 c).comp (differentiable_id.sub_const _)
  have hg_ne_ev : ∀ᶠ z in 𝓝[≠] s₀, g z ≠ 0 := by
    filter_upwards [hslope_ne, self_mem_nhdsWithin] with z hz hne
    have hmul : g z = (z - s₀) * slope g s₀ z := by
      rw [slope_def_field, hg_zero, sub_zero, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
    rw [hmul]
    exact mul_ne_zero (sub_ne_zero.mpr hne) hz
  have hdiff_ev : ∀ᶠ z in 𝓝[≠] s₀,
      DifferentiableAt ℂ (fun s ↦ Φ s * localEulerLogDeriv q c (s - (σ : ℂ))) z := by
    filter_upwards [hΦ_ev, hg_ne_ev] with z hΦz hgz
    refine hΦz.mul ?_
    have heq : (fun s ↦ localEulerLogDeriv q c (s - (σ : ℂ))) =
        fun s ↦ (-(Real.log q : ℂ) * c * (q : ℂ) ^ ((σ : ℂ) - s)) / g s := by
      ext s; simp only [localEulerLogDeriv_def, g, show -(s - (σ : ℂ)) = (σ : ℂ) - s by ring]
    rw [heq]
    exact (hnum_diff z).div (hg_diff z) hgz
  have hlim : Tendsto (fun z ↦ (z - s₀) * (Φ z * localEulerLogDeriv q c (z - (σ : ℂ))))
      (𝓝[≠] s₀) (𝓝 (-Φ s₀)) := by
    have hnum_cont : Tendsto (fun z : ℂ ↦ Φ z * (-(Real.log q : ℂ) * c * (q : ℂ) ^ ((σ : ℂ) - z)))
        (𝓝[≠] s₀) (𝓝 (Φ s₀ * (-(Real.log q : ℂ)))) := by
      have hcont := (hΦ_an.continuousAt.mul (hnum_diff.continuous.continuousAt)).tendsto
      have hcont' : Tendsto (fun z : ℂ ↦ Φ z * (-(Real.log q : ℂ) * c * (q : ℂ) ^ ((σ : ℂ) - z)))
          (𝓝[≠] s₀) (𝓝 (Φ s₀ * (-(Real.log q : ℂ) * c * (q : ℂ) ^ ((σ : ℂ) - s₀)))) :=
        hcont.mono_left nhdsWithin_le_nhds
      rwa [mul_assoc, hcpow_one, mul_one] at hcont'
    have hdiv := hnum_cont.div hslope hlog
    have hval : Φ s₀ * (-(Real.log q : ℂ)) / (Real.log q : ℂ) = -Φ s₀ := by
      field_simp [hlog]
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hne
    have hne0 : z - s₀ ≠ 0 := sub_ne_zero.mpr hne
    simp only [Pi.div_apply, slope_def_field, hg_zero, sub_zero, localEulerLogDeriv_def,
      show -(z - (σ : ℂ)) = (σ : ℂ) - z by ring, g]
    field_simp [hne0]
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff_ev hlim
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim⟩

/-! ### 2. Avoiding Horizontal Heights and Contour Line-Shift Theorem -/

private def avoidingHeightPos (q θ : ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi * ((N : ℝ) + 1 / 2) - θ) / Real.log q

private def avoidingHeightNeg (q θ : ℝ) (N : ℕ) : ℝ :=
  (-2 * Real.pi * ((N : ℝ) + 1 / 2) - θ) / Real.log q

private lemma avoidingHeightNeg_lt_avoidingHeightPos {q : ℝ} (hq : 1 < q) (θ : ℝ) (N : ℕ) :
    avoidingHeightNeg q θ N < avoidingHeightPos q θ N := by
  have hlog : 0 < Real.log q := Real.log_pos hq
  dsimp only [avoidingHeightNeg, avoidingHeightPos]
  gcongr
  nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) N]

private lemma tendsto_avoidingHeightPos {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    Tendsto (avoidingHeightPos q θ) atTop atTop := by
  have hlog : 0 < Real.log q := Real.log_pos hq
  have h1 : Tendsto (fun N : ℕ ↦ 2 * Real.pi * ((N : ℝ) + 1 / 2) - θ) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).const_mul_atTop
      Real.two_pi_pos).atTop_add (tendsto_const_nhds (x := -θ))
  exact h1.atTop_div_const hlog

private lemma tendsto_avoidingHeightNeg {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    Tendsto (avoidingHeightNeg q θ) atTop atBot := by
  have hlog : 0 < Real.log q := Real.log_pos hq
  have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have h1 : Tendsto (fun N : ℕ ↦ -(2 * Real.pi * ((N : ℝ) + 1 / 2))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (h0.const_mul_atTop Real.two_pi_pos)
  have h2 : Tendsto (fun N : ℕ ↦ -2 * Real.pi * ((N : ℝ) + 1 / 2) - θ) atTop atBot := by
    simpa [sub_eq_add_neg, neg_mul] using h1.atBot_add (tendsto_const_nhds (x := -θ))
  exact h2.atBot_div_const hlog

private lemma norm_localEulerLogDeriv_on_avoiding {q : ℝ} (hq : 1 < q) (θ : ℝ)
    (N : ℕ) (x : ℝ) (bPos : Bool) :
    let T := if bPos then avoidingHeightPos q θ N else avoidingHeightNeg q θ N
    let s := (x : ℂ) + (T : ℂ) * Complex.I
    1 - Complex.exp (-Complex.I * (θ : ℂ)) * (q : ℂ) ^ (-s) =
      ((1 + q ^ (-x) : ℝ) : ℂ) ∧
    ‖localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ))) s‖ ≤ Real.log q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hlog_ne : Real.log q ≠ 0 := hlog_pos.ne'
  dsimp only
  set T : ℝ := if bPos then avoidingHeightPos q θ N else avoidingHeightNeg q θ N
  set s : ℂ := (x : ℂ) + (T : ℂ) * Complex.I
  have hexp_im : Complex.exp (-Complex.I * ((θ + T * Real.log q : ℝ) : ℂ)) = -1 := by
    have hval : θ + T * Real.log q = if bPos then 2 * Real.pi * ((N : ℝ) + 1 / 2)
        else -2 * Real.pi * ((N : ℝ) + 1 / 2) := by
      cases bPos <;>
        · simp only [T, avoidingHeightPos, avoidingHeightNeg, Bool.false_eq_true, ↓reduceIte]
          rw [div_mul_cancel₀ _ hlog_ne]; ring
    rw [hval]
    cases bPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have harg : -Complex.I * (((-2 * Real.pi * ((N : ℝ) + 1 / 2) : ℝ) : ℂ)) =
          ((N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) + (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    · simp only [↓reduceIte]
      have harg : -Complex.I * (((2 * Real.pi * ((N : ℝ) + 1 / 2) : ℝ) : ℂ)) =
          -((N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) + (-(Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one,
        one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have htwist : Complex.exp (-Complex.I * (θ : ℂ)) * (q : ℂ) ^ (-s) = -((q ^ (-x) : ℝ) : ℂ) := by
    rw [show -s = (0 : ℝ) - s by simp, exp_twist_cpow_eq hq0 θ 0 s]
    have hsplit : -Complex.I * (θ : ℂ) + ((0 : ℝ) - s) * (Real.log q : ℂ) =
        ((-x * Real.log q : ℝ) : ℂ) + -Complex.I * ((θ + T * Real.log q : ℝ) : ℂ) := by
      dsimp only [s]; push_cast; ring
    rw [hsplit, Complex.exp_add, hexp_im, mul_neg_one, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos hq0, mul_comm (-x)]
  have hden : 1 - Complex.exp (-Complex.I * (θ : ℂ)) * (q : ℂ) ^ (-s) =
      ((1 + q ^ (-x) : ℝ) : ℂ) := by
    rw [htwist]; push_cast; ring
  refine ⟨hden, ?_⟩
  rw [localEulerLogDeriv_def, hden, mul_assoc, htwist, norm_div, norm_mul, norm_neg, norm_neg,
    Complex.norm_real, Complex.norm_real, Complex.norm_real]
  have hpos_r : 0 < q ^ (-x) := Real.rpow_pos_of_pos hq0 (-x)
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hpos_r.le,
    Real.norm_of_nonneg (by linarith)]
  have hdiv_le : q ^ (-x) / (1 + q ^ (-x)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  calc Real.log q * q ^ (-x) / (1 + q ^ (-x))
      = Real.log q * (q ^ (-x) / (1 + q ^ (-x))) := by ring
    _ ≤ Real.log q * 1 := mul_le_mul_of_nonneg_left hdiv_le hlog_pos.le
    _ = Real.log q := mul_one _

private lemma norm_localEulerLogDeriv_vertical_le {q : ℝ} (hq : 1 < q) (c : ℂ) (hc : ‖c‖ = 1)
    {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    ‖localEulerLogDeriv q c ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.log q * q ^ (-x) / |1 - q ^ (-x)| := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog_nn : 0 ≤ Real.log q := (Real.log_pos hq).le
  set s : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
  have hnorm_cpow : ‖c * (q : ℂ) ^ (-s)‖ = q ^ (-x) := by
    rw [norm_mul, hc, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    simp [s]
  have hne_one : q ^ (-x) ≠ 1 := by
    intro heq
    have h0 : Real.exp ((-x) * Real.log q) = 1 := by
      rw [Real.rpow_def_of_pos hq0, mul_comm (Real.log q) (-x)] at heq
      exact heq
    have h1 : (-x) * Real.log q = 0 := Real.exp_injective (by simpa [Real.exp_zero] using h0)
    rcases mul_eq_zero.mp h1 with h | h
    · exact hx (by linarith)
    · exact (Real.log_pos hq).ne' h
  have hden_ge : |1 - q ^ (-x)| ≤ ‖1 - c * (q : ℂ) ^ (-s)‖ := by
    have h1 := abs_norm_sub_norm_le (1 : ℂ) (c * (q : ℂ) ^ (-s))
    rwa [norm_one, hnorm_cpow] at h1
  have hden_pos : 0 < |1 - q ^ (-x)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne_one))
  rw [localEulerLogDeriv_def, norm_div, mul_assoc, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hlog_nn, hnorm_cpow]
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge

private lemma continuousOn_localEulerLogDeriv_vertical {q : ℝ} (hq : 1 < q) (c : ℂ) (hc : ‖c‖ = 1)
    {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun t : ℝ ↦ localEulerLogDeriv q c ((x : ℂ) + (t : ℂ) * Complex.I)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnum : Continuous (fun t : ℝ ↦
      -(Real.log q : ℂ) * c * (q : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I))) := by
    refine Continuous.const_mul ?_ _
    exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne'))
  have hden : Continuous (fun t : ℝ ↦
      1 - c * (q : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I))) := by
    refine continuous_const.sub (Continuous.const_mul ?_ _)
    exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne'))
  have hden_ne : ∀ t : ℝ, 1 - c * (q : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 := by
    intro t h0
    have hnorm : ‖c * (q : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I))‖ = 1 := by
      rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, hc, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0] at hnorm
    simp only [neg_add, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, neg_zero, add_zero] at hnorm
    have h0' : Real.exp ((-x) * Real.log q) = 1 := by
      rw [Real.rpow_def_of_pos hq0, mul_comm (Real.log q) (-x)] at hnorm
      exact hnorm
    have hlog : (-x) * Real.log q = 0 := Real.exp_injective (by simpa [Real.exp_zero] using h0')
    rcases mul_eq_zero.mp hlog with h | h
    · exact hx (by linarith)
    · exact (Real.log_pos hq).ne' h
  change Continuous (fun t : ℝ ↦
    (-(Real.log q : ℂ) * c * (q : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I))) /
      (1 - c * (q : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I))))
  exact hnum.div hden hden_ne

private lemma integrable_vertical_mul_localEulerLogDeriv {q : ℝ} (hq : 1 < q) (c : ℂ)
    (hc : ‖c‖ = 1) {d x a : ℝ} (hdx : x ∈ Set.Icc d a) (hx0 : x ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    {M : ℝ} (hdecay : ∀ y ∈ Set.Icc d a, ∀ t : ℝ,
      ‖Φ ((y : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((x : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q c ((x : ℂ) + (t : ℂ) * Complex.I)) := by
  have hΦ_cont : Continuous (fun t : ℝ ↦ Φ ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hmem : (x : ℂ) + (t : ℂ) * Complex.I ∈ U := hstrip ⟨by simpa using hdx, trivial⟩
    have h1 := hΦ.continuousOn.continuousAt (hU.mem_nhds hmem)
    exact h1.comp (f := fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)
  have hcont : Continuous (fun t : ℝ ↦ Φ ((x : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q c ((x : ℂ) + (t : ℂ) * Complex.I)) :=
    hΦ_cont.mul (continuousOn_localEulerLogDeriv_vertical hq c hc hx0)
  set C : ℝ := Real.log q * q ^ (-x) / |1 - q ^ (-x)|
  refine (integrable_inv_one_add_sq.const_mul (|M| * C)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul]
  have h1 : ‖Φ ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |M| / (1 + t ^ 2) :=
    (hdecay x hdx t).trans (div_le_div_of_nonneg_right (le_abs_self M) (by positivity))
  have h2 := norm_localEulerLogDeriv_vertical_le hq c hc hx0 t
  have hC_nn : 0 ≤ C := by
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hlog : 0 ≤ Real.log q := (Real.log_pos hq).le
    have hp : 0 ≤ q ^ (-x) := (Real.rpow_pos_of_pos hq0 _).le
    positivity
  calc ‖Φ ((x : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖localEulerLogDeriv q c ((x : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (|M| / (1 + t ^ 2)) * C := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = |M| * C * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring

private lemma summable_pole_values {q : ℝ} (hq : 1 < q) (θ : ℝ) {d σ a : ℝ}
    (hd : d ≤ σ) (ha : σ ≤ a) {Φ : ℂ → ℂ} {M : ℝ}
    (hdecay : ∀ x ∈ Set.Icc d a, ∀ t : ℝ,
      ‖Φ ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    Summable (fun k : ℤ ↦ Φ (localEulerPole q θ σ k)) := by
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hlog_ne : Real.log q ≠ 0 := hlog_pos.ne'
  set A : ℝ := min 1 ((2 * Real.pi / Real.log q) ^ 2 / 2)
  have hA_pos : 0 < A := lt_min zero_lt_one (by
    have : 0 < 2 * Real.pi / Real.log q := div_pos Real.two_pi_pos hlog_pos; positivity)
  set B : ℝ := 1 + (θ / Real.log q) ^ 2
  set C : ℝ := |M| * B / A
  have hsum_int : Summable (fun k : ℤ ↦ C * (1 + (k : ℝ) ^ 2)⁻¹) := by
    have hinv_sum : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2)⁻¹) := by
      have hsq : Summable (fun k : ℤ ↦ 1 / (k : ℝ) ^ 2) :=
        Real.summable_one_div_int_pow.mpr one_lt_two
      have h0 : Summable (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
      refine (hsq.add h0).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      by_cases hk : k = 0
      · subst hk; norm_num
      · simp only [hk, ↓reduceIte, add_zero, one_div]
        exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)) (by linarith)
    exact hinv_sum.mul_left C
  refine Summable.of_norm (hsum_int.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  have hdec := hdecay σ ⟨hd, ha⟩ ((2 * Real.pi * (k : ℝ) - θ) / Real.log q)
  have hpole : localEulerPole q θ σ k =
      (σ : ℂ) + (((2 * Real.pi * (k : ℝ) - θ) / Real.log q : ℝ) : ℂ) * Complex.I := rfl
  rw [← hpole] at hdec
  set u : ℝ := (2 * Real.pi * (k : ℝ) - θ) / Real.log q
  set v : ℝ := θ / Real.log q
  have huv : u + v = (2 * Real.pi / Real.log q) * (k : ℝ) := by
    dsimp only [u, v]; field_simp [hlog_ne]; ring
  have hsq_ineq : (u + v) ^ 2 / 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have hprod : A * (1 + (k : ℝ) ^ 2) ≤ B * (1 + u ^ 2) := by
    have h1 : A * (1 + (k : ℝ) ^ 2) ≤ 1 + ((2 * Real.pi / Real.log q) ^ 2 / 2) * (k : ℝ) ^ 2 := by
      rw [mul_add, mul_one]
      exact add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    have h2 : 1 + ((2 * Real.pi / Real.log q) ^ 2 / 2) * (k : ℝ) ^ 2 ≤ 1 + u ^ 2 + v ^ 2 := by
      have hsq : ((2 * Real.pi / Real.log q) ^ 2 / 2) * (k : ℝ) ^ 2 = (u + v) ^ 2 / 2 := by
        rw [huv]; ring
      linarith
    have h3 : 1 + u ^ 2 + v ^ 2 ≤ B * (1 + u ^ 2) := by
      dsimp only [B]; nlinarith [sq_nonneg u, sq_nonneg v]
    exact h1.trans (h2.trans h3)
  have hu_pos : 0 < 1 + u ^ 2 := by positivity
  have hk_pos : 0 < 1 + (k : ℝ) ^ 2 := by positivity
  have hinv_le : (1 + u ^ 2)⁻¹ ≤ (B / A) * (1 + (k : ℝ) ^ 2)⁻¹ := by
    rw [div_mul_eq_mul_div, inv_le_iff_one_le_mul₀ hu_pos]
    calc (1 : ℝ) ≤ (B * (1 + u ^ 2)) / (A * (1 + (k : ℝ) ^ 2)) :=
          (one_le_div (mul_pos hA_pos hk_pos)).mpr hprod
      _ = (B * (1 + (k : ℝ) ^ 2)⁻¹ / A) * (1 + u ^ 2) := by field_simp
  calc ‖Φ (localEulerPole q θ σ k)‖
      ≤ M / (1 + u ^ 2) := hdec
    _ ≤ |M| / (1 + u ^ 2) := div_le_div_of_nonneg_right (le_abs_self M) hu_pos.le
    _ = |M| * (1 + u ^ 2)⁻¹ := div_eq_mul_inv _ _
    _ ≤ |M| * ((B / A) * (1 + (k : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg M)
    _ = C * (1 + (k : ℝ) ^ 2)⁻¹ := by dsimp only [C]; ring

private lemma tendsto_sum_Icc_of_summable {E : Type*} [NormedAddCommGroup E]
    {g : ℤ → E} (hg : Summable g) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k) atTop (𝓝 (∑' k : ℤ, g k)) := by
  have ht : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun k : ℤ ↦ k.natAbs), fun N hN k hk ↦ ?_⟩
    have hk_le : k.natAbs ≤ N := (Finset.le_sup hk).trans hN
    rw [Finset.mem_Icc]
    omega
  exact hg.hasSum.comp ht

private lemma analyticAt_localEulerLogDeriv_of_ne {q : ℝ} (hq : 0 < q) (c z : ℂ)
    (hden : 1 - c * (q : ℂ) ^ (-z) ≠ 0) :
    AnalyticAt ℂ (localEulerLogDeriv q c) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ -w * (Real.log q : ℂ)) z :=
    analyticAt_id.neg.mul analyticAt_const
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ (-w)) z := by
    have h2 : (fun w : ℂ ↦ -(Real.log q : ℂ) * c * (q : ℂ) ^ (-w)) =
        fun w : ℂ ↦ (-(Real.log q : ℂ) * c) * Complex.exp (-w * (Real.log q : ℂ)) := by
      ext w; rw [ofReal_cpow_eq_exp_mul_log hq]
    rw [h2]; exact analyticAt_const.mul h1.cexp
  exact hnum.div (Differentiable.analyticAt (differentiable_one_sub_twist_cpow hq c) z) hden

private lemma localCauchy_horiz_vanish {q : ℝ} (hq : 1 < q) (θ : ℝ) {d a M : ℝ}
    (hd : d ≤ a) {Φ : ℂ → ℂ} (hM : ∀ x ∈ Set.Icc d a, ∀ t : ℝ,
      ‖Φ ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) (bPos : Bool) :
    let c : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    let T : ℕ → ℝ := fun N ↦ if bPos then avoidingHeightPos q θ N else avoidingHeightNeg q θ N
    Tendsto (fun N : ℕ ↦
      ∫ x in d..a, Φ ((x : ℂ) + (T N : ℂ) * Complex.I) *
        localEulerLogDeriv q c ((x : ℂ) + (T N : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  intro c T
  have hT_abs : Tendsto (fun N : ℕ ↦ |T N|) atTop atTop := by
    cases bPos
    · exact tendsto_abs_atBot_atTop.comp (tendsto_avoidingHeightNeg hq θ)
    · exact tendsto_abs_atTop_atTop.comp (tendsto_avoidingHeightPos hq θ)
  have hbound_tend : Tendsto (fun N : ℕ ↦ |a - d| * (|M| * Real.log q / (1 + (T N) ^ 2)))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ ↦ 1 + (T N) ^ 2) atTop atTop := by
      have h2 : Tendsto (fun N : ℕ ↦ |T N| ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hT_abs
      simpa only [sq_abs] using tendsto_const_nhds.add_atTop h2
    simpa using ((tendsto_const_nhds (x := |M| * Real.log q)).div_atTop hsq).const_mul |a - d|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_))
  rw [mul_comm |a - d|]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx ↦ ?_)
  rw [Set.uIoc_of_le hd] at hx
  rw [norm_mul]
  have hΦ_le : ‖Φ ((x : ℂ) + (T N : ℂ) * Complex.I)‖ ≤ |M| / (1 + (T N) ^ 2) :=
    (hM x ⟨hx.1.le, hx.2⟩ (T N)).trans (div_le_div_of_nonneg_right (le_abs_self M) (by positivity))
  have hL_le := (norm_localEulerLogDeriv_on_avoiding hq θ N x bPos).2
  calc ‖Φ ((x : ℂ) + (T N : ℂ) * Complex.I)‖ *
        ‖localEulerLogDeriv q c ((x : ℂ) + (T N : ℂ) * Complex.I)‖
      ≤ (|M| / (1 + (T N) ^ 2)) * Real.log q :=
        mul_le_mul hΦ_le hL_le (norm_nonneg _) (by positivity)
    _ = |M| * Real.log q / (1 + (T N) ^ 2) := by ring

private lemma localCauchy_den_ne_of_not_poles {q : ℝ} (hq : 1 < q) (θ : ℝ) {d a : ℝ}
    (N : ℕ) :
    let c : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    let zN : ℂ := (d : ℂ) + (avoidingHeightNeg q θ N : ℂ) * Complex.I
    let wN : ℂ := (a : ℂ) + (avoidingHeightPos q θ N : ℂ) * Complex.I
    let SN : Finset ℂ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (localEulerPole q θ 0)
    ∀ z ∈ Complex.Rectangle zN wN, z ∉ SN → 1 - c * (q : ℂ) ^ (-z) ≠ 0 := by
  intro c zN wN SN z hz hz_not h0
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hTN_lt := avoidingHeightNeg_lt_avoidingHeightPos hq θ N
  obtain ⟨k, rfl⟩ := (one_sub_exp_cpow_eq_zero_iff hq θ 0 z).mp (by simpa [c] using h0)
  have hz_im' : (localEulerPole q θ 0 k).im ∈ Set.uIcc zN.im wN.im := hz.2
  have hz_im : zN.im = avoidingHeightNeg q θ N := by simp [zN]
  have hw_im : wN.im = avoidingHeightPos q θ N := by simp [wN]
  rw [hz_im, hw_im, Set.uIcc_of_le hTN_lt.le] at hz_im'
  simp only [localEulerPole_im, avoidingHeightNeg, avoidingHeightPos] at hz_im'
  have hk_lo : -2 * Real.pi * ((N : ℝ) + 1 / 2) - θ ≤ 2 * Real.pi * (k : ℝ) - θ :=
    (div_le_div_iff_of_pos_right hlog_pos).mp hz_im'.1
  have hk_hi : 2 * Real.pi * (k : ℝ) - θ ≤ 2 * Real.pi * ((N : ℝ) + 1 / 2) - θ :=
    (div_le_div_iff_of_pos_right hlog_pos).mp hz_im'.2
  have hk1 : -((N : ℝ) + 1 / 2) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk2 : (k : ℝ) ≤ (N : ℝ) + 1 / 2 := by nlinarith [Real.pi_pos]
  have hkl : -(N : ℤ) ≤ k := by
    by_contra hlt; push Not at hlt
    have : (k : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ -(N : ℤ) - 1)
    linarith
  have hku : k ≤ (N : ℤ) := by
    by_contra hlt; push Not at hlt
    have : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (N : ℤ) + 1 ≤ k)
    linarith
  exact hz_not (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hkl, hku⟩, rfl⟩)

private lemma localCauchy_rect_identity {q : ℝ} (hq : 1 < q) (θ : ℝ) {d a : ℝ}
    (hd : d < 0) (ha : 0 < a) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (N : ℕ) :
    let c : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    let G : ℂ → ℂ := fun s ↦ Φ s * localEulerLogDeriv q c s
    let Tpos := avoidingHeightPos q θ N
    let Tneg := avoidingHeightNeg q θ N
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in Tneg..Tpos, G ((a : ℂ) + (t : ℂ) * Complex.I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in Tneg..Tpos, G ((d : ℂ) + (t : ℂ) * Complex.I)) =
      -(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Φ (localEulerPole q θ 0 k)) -
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x in d..a, G ((x : ℂ) + (Tneg : ℂ) * Complex.I)) -
          (∫ x in d..a, G ((x : ℂ) + (Tpos : ℂ) * Complex.I))) := by
  classical
  intro c G Tpos Tneg
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  set zN : ℂ := (d : ℂ) + (Tneg : ℂ) * Complex.I
  set wN : ℂ := (a : ℂ) + (Tpos : ℂ) * Complex.I
  have hz_re : zN.re = d := by simp [zN]
  have hz_im : zN.im = Tneg := by simp [zN]
  have hw_re : wN.re = a := by simp [wN]
  have hw_im : wN.im = Tpos := by simp [wN]
  have hTN_lt : Tneg < Tpos := avoidingHeightNeg_lt_avoidingHeightPos hq θ N
  set IN : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  set SN : Finset ℂ := IN.image (localEulerPole q θ 0)
  set R_open : Set ℂ := Set.Ioo d a ×ℂ Set.Ioo Tneg Tpos
  set UN : Set ℂ := R_open ∪ (U ∩ {z : ℂ | 1 - c * (q : ℂ) ^ (-z) ≠ 0})
  have hUN_open : IsOpen UN :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).union
      (hU.inter (isOpen_ne.preimage (differentiable_one_sub_twist_cpow hq0 c).continuous))
  have hSN_open : ∀ s ∈ SN, s ∈ R_open := by
    intro s hs; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs; rw [Finset.mem_Icc] at hk
    change (localEulerPole q θ 0 k).re ∈ Set.Ioo d a ∧
      (localEulerPole q θ 0 k).im ∈ Set.Ioo Tneg Tpos
    simp only [localEulerPole_re, localEulerPole_im, Set.mem_Ioo,
      Tneg, Tpos, avoidingHeightNeg, avoidingHeightPos]
    have hk1 : -((N : ℝ) + 1 / 2) < (k : ℝ) := by
      have : -(N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    have hk2 : (k : ℝ) < (N : ℝ) + 1 / 2 := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
      linarith
    exact ⟨⟨hd, ha⟩, div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hlog_pos,
      div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hlog_pos⟩
  have hrect_sub_strip : Complex.Rectangle zN wN ⊆ Set.Icc d a ×ℂ Set.univ := fun z hz ↦ by
    have h1 := hz.1; rw [hz_re, hw_re, Set.uIcc_of_le (by linarith)] at h1; exact ⟨h1, trivial⟩
  have hden_ne_of_not_SN := localCauchy_den_ne_of_not_poles hq θ (d := d) (a := a) N
  have hG_an_off : ∀ z ∈ Complex.Rectangle zN wN, z ∉ SN → AnalyticAt ℂ G z := fun z hz hz_not ↦
    ((DifferentiableOn.analyticOnNhd hΦ hU) z (hstrip (hrect_sub_strip hz))).mul
      (analyticAt_localEulerLogDeriv_of_ne hq0 c z (hden_ne_of_not_SN z hz hz_not))
  have hRect_sub : Complex.Rectangle zN wN ⊆ UN := fun z hz ↦ by
    by_cases hzS : z ∈ SN
    · exact Or.inl (hSN_open z hzS)
    · exact Or.inr ⟨hstrip (hrect_sub_strip hz), hden_ne_of_not_SN z hz hzS⟩
  have hfront_off : ∀ z ∈ frontier (Complex.Rectangle zN wN), z ∉ SN := fun z hz hzS ↦
    Set.disjoint_left.mp disjoint_interior_frontier (by
      rw [Complex.interior_rectangle (by linarith [hz_re, hw_re])
        (by linarith [hz_im, hw_im]), hz_re, hw_re, hz_im, hw_im]
      exact hSN_open z hzS) hz
  have hG_diff : DifferentiableOn ℂ G (UN \ (SN : Set ℂ)) := fun z ⟨hzU, hznot⟩ ↦ by
    have hznot' : z ∉ SN := fun h ↦ hznot (Finset.mem_coe.mpr h)
    rcases hzU with hzopen | ⟨hz_in_U, hz_den⟩
    · refine (hG_an_off z ⟨?_, ?_⟩ hznot').differentiableAt.differentiableWithinAt
      · rw [hz_re, hw_re, Set.uIcc_of_le (by linarith)]; exact ⟨hzopen.1.1.le, hzopen.1.2.le⟩
      · rw [hz_im, hw_im, Set.uIcc_of_le hTN_lt.le]; exact ⟨hzopen.2.1.le, hzopen.2.2.le⟩
    · exact ((hΦ.differentiableAt (hU.mem_nhds hz_in_U)).mul
        (analyticAt_localEulerLogDeriv_of_ne hq0 c z
          hz_den).differentiableAt).differentiableWithinAt
  have hG_mero : ∀ s ∈ SN, s ∈ UN → MeromorphicAt G s := by
    intro s hs _; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    have hkU : localEulerPole q θ 0 k ∈ U :=
      hstrip ⟨by simp only [mem_preimage, localEulerPole_re, mem_Icc]
                 exact ⟨hd.le, ha.le⟩, trivial⟩
    simpa only [G, c, Complex.ofReal_zero, sub_zero] using
      (residue_mul_localEulerLogDeriv hq θ 0 hU hΦ k hkU).1
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hUN_open hG_diff
    hG_mero (Complex.isPiecewiseC1On_rectBoundary zN wN)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ hm ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t) (Finset.mem_coe.mp hm))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hbd_eq := Complex.integral_rectBoundary fun z hz ↦
    (hG_an_off z ((Complex.isClosed_rectangle zN wN).frontier_subset hz)
      (hfront_off z hz)).continuousAt.continuousWithinAt
  rw [hz_re, hw_re, hz_im, hw_im] at hbd_eq
  have hres_sum :
      (∑ s ∈ SN, TauCeti.Contour.windingNumber (Complex.rectBoundary zN wN) 0 4 s *
        TauCeti.Contour.residue G s) = - ∑ k ∈ IN, Φ (localEulerPole q θ 0 k) := by
    rw [Finset.sum_congr rfl fun s hs ↦ by
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one
        (by rw [hz_re, hw_re, hz_im, hw_im]; exact hSN_open s hs), one_mul]]
    dsimp only [SN]
    rw [Finset.sum_image (fun j _ k _ hjk ↦ localEulerPole_injective hq θ 0 hjk),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkU : localEulerPole q θ 0 k ∈ U :=
      hstrip ⟨by simp only [mem_preimage, localEulerPole_re, mem_Icc]
                 exact ⟨hd.le, ha.le⟩, trivial⟩
    simpa only [G, c, Complex.ofReal_zero, sub_zero] using
      (residue_mul_localEulerLogDeriv hq θ 0 hU hΦ k hkU).2
  have hcomb := hbd_eq.symm.trans hres_thm; rw [hres_sum] at hcomb; simp only [smul_eq_mul] at hcomb
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hI_simp : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hdiv := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * z) hcomb
  have hL_alg : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ x in d..a, G ((x : ℂ) + (Tneg : ℂ) * Complex.I)) -
        (∫ x in d..a, G ((x : ℂ) + (Tpos : ℂ) * Complex.I)) +
        Complex.I * (∫ t in Tneg..Tpos, G ((a : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in Tneg..Tpos, G ((d : ℂ) + (t : ℂ) * Complex.I))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x in d..a, G ((x : ℂ) + (Tneg : ℂ) * Complex.I)) -
          (∫ x in d..a, G ((x : ℂ) + (Tpos : ℂ) * Complex.I))) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in Tneg..Tpos, G ((a : ℂ) + (t : ℂ) * Complex.I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in Tneg..Tpos, G ((d : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [← hI_simp]; ring
  have hR_alg : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (2 * (Real.pi : ℂ) * Complex.I * (-∑ k ∈ IN, Φ (localEulerPole q θ 0 k))) =
      -∑ k ∈ IN, Φ (localEulerPole q θ 0 k) := by
    rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
  rw [hL_alg, hR_alg] at hdiv; linear_combination hdiv

private lemma localCauchy_line_shift_zero {q : ℝ} (hq : 1 < q) (θ : ℝ) {d a : ℝ}
    (hd : d < 0) (ha : 0 < a) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (hdecay : ∃ M : ℝ, ∀ x ∈ Set.Icc d a, ∀ t : ℝ,
      ‖Φ ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
        ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ ↦ Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
        ((d : ℂ) + (t : ℂ) * Complex.I)) ∧
    Summable (fun k : ℤ ↦ Φ (localEulerPole q θ 0 k)) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
            ((a : ℂ) + (t : ℂ) * Complex.I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
            ((d : ℂ) + (t : ℂ) * Complex.I)) =
      - ∑' k : ℤ, Φ (localEulerPole q θ 0 k) := by
  obtain ⟨M, hM⟩ := hdecay
  set c : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show c = Complex.exp (-Complex.I * (θ : ℂ)) from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have hint_a := integrable_vertical_mul_localEulerLogDeriv hq c hc_norm (x := a)
    ⟨hd.le.trans ha.le, le_rfl⟩ ha.ne' hU hstrip hΦ hM
  have hint_d := integrable_vertical_mul_localEulerLogDeriv hq c hc_norm (x := d)
    ⟨le_rfl, hd.le.trans ha.le⟩ hd.ne hU hstrip hΦ hM
  have hsum_poles := summable_pole_values hq θ hd.le ha.le hM
  refine ⟨hint_a, hint_d, hsum_poles, ?_⟩
  let G : ℂ → ℂ := fun s ↦ Φ s * localEulerLogDeriv q c s
  have hhoriz_top : Tendsto (fun N : ℕ ↦
      ∫ x in d..a, G ((x : ℂ) + (avoidingHeightPos q θ N : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [G, c] using localCauchy_horiz_vanish hq θ (hd.le.trans ha.le) hM true
  have hhoriz_bot : Tendsto (fun N : ℕ ↦
      ∫ x in d..a, G ((x : ℂ) + (avoidingHeightNeg q θ N : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [G, c] using localCauchy_horiz_vanish hq θ (hd.le.trans ha.le) hM false
  have hlhs_tend :=
    ((MeasureTheory.intervalIntegral_tendsto_integral hint_a
      (tendsto_avoidingHeightNeg hq θ) (tendsto_avoidingHeightPos hq θ)).const_mul
      ((2 * Real.pi : ℝ) : ℂ)⁻¹).sub
    ((MeasureTheory.intervalIntegral_tendsto_integral hint_d
      (tendsto_avoidingHeightNeg hq θ) (tendsto_avoidingHeightPos hq θ)).const_mul
      ((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hpoles_tend : Tendsto (fun N : ℕ ↦ -∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Φ (localEulerPole q θ 0 k)) atTop (𝓝 (-∑' k : ℤ, Φ (localEulerPole q θ 0 k))) :=
    (tendsto_sum_Icc_of_summable hsum_poles).neg
  have hhoriz_tend : Tendsto (fun N : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ x in d..a, G ((x : ℂ) + (avoidingHeightNeg q θ N : ℂ) * Complex.I)) -
        (∫ x in d..a, G ((x : ℂ) + (avoidingHeightPos q θ N : ℂ) * Complex.I))))
      atTop (𝓝 0) := by
    simpa using (hhoriz_bot.sub hhoriz_top).const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (avoidingHeightNeg q θ N)..(avoidingHeightPos q θ N),
        G ((a : ℂ) + (t : ℂ) * Complex.I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (avoidingHeightNeg q θ N)..(avoidingHeightPos q θ N),
        G ((d : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 (-∑' k : ℤ, Φ (localEulerPole q θ 0 k))) := by
    rw [← sub_zero (-∑' k : ℤ, Φ (localEulerPole q θ 0 k))]
    exact (hpoles_tend.sub hhoriz_tend).congr fun N ↦
      (localCauchy_rect_identity hq θ hd ha hU hstrip hΦ N).symm
  exact tendsto_nhds_unique hlhs_tend hrhs_tend

/-- **Cauchy line-shift formula across the vertical line of poles `Re s = σ`** (valid for all
`d < σ < a`, without any `a ≤ 2` restriction): for `Φ` holomorphic on an open neighborhood `U` of
the closed strip `Set.Icc d a ×ℂ Set.univ` with `O((1 + t ^ 2)⁻¹)` vertical decay, shifting the
vertical contour integral of `Φ(s) * localEulerLogDeriv q (exp (-I * θ)) (s - σ)` from `Re s = a`
to `Re s = d` picks up the sum of the residues `-Φ (localEulerPole q θ σ k)` over `k : ℤ`. -/
theorem localCauchy_line_shift {q : ℝ} (hq : 1 < q) (θ : ℝ) {d σ a : ℝ}
    (hd : d < σ) (ha : σ < a) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (hdecay : ∃ M : ℝ, ∀ x ∈ Set.Icc d a, ∀ t : ℝ,
      ‖Φ ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
        ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) ∧
    Integrable (fun t : ℝ ↦ Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
        ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) ∧
    Summable (fun k : ℤ ↦ Φ (localEulerPole q θ σ k)) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
            ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
            ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
      - ∑' k : ℤ, Φ (localEulerPole q θ σ k) := by
  let Ψ : ℂ → ℂ := fun w ↦ Φ ((σ : ℂ) + w)
  let U' : Set ℂ := (fun w : ℂ ↦ (σ : ℂ) + w) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hstrip' : Set.Icc (d - σ) (a - σ) ×ℂ Set.univ ⊆ U' := fun w ⟨hw_re, _⟩ ↦ by
    apply hstrip
    refine ⟨?_, trivial⟩
    simpa [add_re, ofReal_re] using ⟨by linarith [hw_re.1], by linarith [hw_re.2]⟩
  have hΨ_diff : DifferentiableOn ℂ Ψ U' :=
    hΦ.comp (differentiable_const (σ : ℂ) |>.add differentiable_id).differentiableOn
      fun _ hw ↦ hw
  obtain ⟨M, hM⟩ := hdecay
  have hΨ_decay : ∃ M : ℝ, ∀ x ∈ Set.Icc (d - σ) (a - σ), ∀ t : ℝ,
      ‖Ψ ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2) := by
    refine ⟨M, fun x hx t ↦ ?_⟩
    have hmem : σ + x ∈ Set.Icc d a := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [Ψ, Complex.ofReal_add, add_assoc] using hM (σ + x) hmem t
  have h0 := localCauchy_line_shift_zero hq θ (sub_lt_zero.mpr hd) (sub_pos.mpr ha)
    hU' hstrip' hΨ_diff hΨ_decay
  have harg_a (t : ℝ) :
      Ψ (((a - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
          (((a - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
          ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) := by
    dsimp only [Ψ]; push_cast; ring_nf
  have harg_d (t : ℝ) :
      Ψ (((d - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
          (((d - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q (Complex.exp (-Complex.I * (θ : ℂ)))
          ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) := by
    dsimp only [Ψ]; push_cast; ring_nf
  have hpole (k : ℤ) : Ψ (localEulerPole q θ 0 k) = Φ (localEulerPole q θ σ k) := by
    dsimp only [Ψ, localEulerPole]; simp
  simpa only [harg_a, harg_d, hpole] using h0

/-- Unit-modulus formulation of `localCauchy_line_shift` for any `c : ℂ` with `‖c‖ = 1`, taking
`θ = -Complex.arg c` so that `c = Complex.exp (-Complex.I * (θ : ℂ))`. -/
theorem localCauchy_line_shift_of_norm_eq_one {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ = 1)
    {d σ a : ℝ} (hd : d < σ) (ha : σ < a) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (hdecay : ∃ M : ℝ, ∀ x ∈ Set.Icc d a, ∀ t : ℝ,
      ‖Φ ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    let θ := -Complex.arg c
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q c ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) ∧
    Integrable (fun t : ℝ ↦ Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) ∧
    Summable (fun k : ℤ ↦ Φ (localEulerPole q θ σ k)) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q c ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
      - ∑' k : ℤ, Φ (localEulerPole q θ σ k) := by
  have hc_eq : Complex.exp (-Complex.I * ((-Complex.arg c : ℝ) : ℂ)) = c := by
    have hnorm := Complex.norm_mul_exp_arg_mul_I c
    rw [hc, Complex.ofReal_one, one_mul] at hnorm
    simpa [mul_comm] using hnorm
  simpa only [hc_eq] using localCauchy_line_shift hq (-Complex.arg c) hd ha hU hstrip hΦ hdecay

/-! ### 3. Dirichlet Series Unfolding and Mellin–Dirac Comb Formula -/

private lemma continuous_mul_cpow_vertical {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Continuous (fun t : ℝ ↦ (q : ℂ) ^ (-((x : ℂ) + (t : ℂ) * Complex.I))) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne'))

private lemma verticalIntegrable_mul_localEulerLogDeriv_shift {q : ℝ} (hq : 1 < q) {c : ℂ}
    (hc : ‖c‖ = 1) {x σ : ℝ} (hx : x ≠ σ) {Φ : ℂ → ℂ} (hΦ : Complex.VerticalIntegrable Φ x) :
    Integrable (fun t : ℝ ↦ Φ ((x : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q c ((x : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) := by
  have hL_cont : Continuous (fun t : ℝ ↦
      localEulerLogDeriv q c ((x : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) := by
    have heq : (fun t : ℝ ↦ localEulerLogDeriv q c ((x : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
        fun t : ℝ ↦ localEulerLogDeriv q c (((x - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      ext t; congr 1; push_cast; ring
    rw [heq]
    exact continuousOn_localEulerLogDeriv_vertical hq c hc (sub_ne_zero.mpr hx)
  refine (hΦ.norm.const_mul (Real.log q * q ^ (σ - x) / |1 - q ^ (σ - x)|)).mono'
    (hΦ.1.mul hL_cont.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  have heq : (x : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) =
      ((x - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  have hbd := norm_localEulerLogDeriv_vertical_le hq c hc (sub_ne_zero.mpr hx) t
  rw [← heq, neg_sub] at hbd
  rw [norm_mul, mul_comm (Real.log q * q ^ (σ - x) / |1 - q ^ (σ - x)|)]
  exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)

/-- **Right-line Dirichlet series unfolding (`a > σ`)**: for any vertically integrable `Φ` on
`Re s = a > σ`, Fubini interchanges the vertical integral with the geometric expansion of
`localEulerLogDeriv`, expressing the contour integral via `mellinInv a Φ (q ^ (m + 1))`. -/
theorem localCauchy_right_line_unfolding {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ = 1)
    {σ a : ℝ} (ha : σ < a) {Φ : ℂ → ℂ} (hΦ : Complex.VerticalIntegrable Φ a) :
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q c ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) ∧
    Summable (fun m : ℕ ↦ c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) *
      mellinInv a Φ (q ^ (m + 1))) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q c ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
      -(Real.log q : ℂ) * ∑' m : ℕ, c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) *
        mellinInv a Φ (q ^ (m + 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr_lt : q ^ (σ - a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr ha)
  have hr_nn : 0 ≤ q ^ (σ - a) := (Real.rpow_pos_of_pos hq0 _).le
  have hgeom_r : Summable (fun m : ℕ ↦ (q ^ (σ - a)) ^ (m + 1)) :=
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (q ^ (σ - a))).congr
      fun m ↦ by rw [mul_comm, ← pow_succ]
  have hΦ_norm : Integrable (fun t : ℝ ↦ ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖) := hΦ.norm
  have hint_prod := verticalIntegrable_mul_localEulerLogDeriv_shift hq hc ha.ne' hΦ
  let H : ℕ → ℝ → ℂ := fun m t ↦
    -(Real.log q : ℂ) * (c * (q : ℂ) ^ ((σ : ℂ) - ((a : ℂ) + (t : ℂ) * Complex.I))) ^ (m + 1) *
      Φ ((a : ℂ) + (t : ℂ) * Complex.I)
  have hH_norm (m : ℕ) (t : ℝ) :
      ‖H m t‖ = Real.log q * (q ^ (σ - a)) ^ (m + 1) * ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have hnorm_w : ‖c * (q : ℂ) ^ ((σ : ℂ) - ((a : ℂ) + (t : ℂ) * Complex.I))‖ = q ^ (σ - a) := by
      rw [norm_mul, hc, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
    dsimp only [H]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_pos hq).le,
      norm_pow, hnorm_w]
  have hH_cont_w (m : ℕ) : Continuous (fun t : ℝ ↦
      -(Real.log q : ℂ) *
        (c * (q : ℂ) ^ ((σ : ℂ) - ((a : ℂ) + (t : ℂ) * Complex.I))) ^ (m + 1)) := by
    refine Continuous.const_mul (Continuous.pow (Continuous.const_mul ?_ _) _) _
    have heq : (fun t : ℝ ↦ (q : ℂ) ^ ((σ : ℂ) - ((a : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ ↦ (q : ℂ) ^ (-(((a - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      ext t; congr 1; push_cast; ring
    rw [heq]; exact continuous_mul_cpow_vertical hq0 (a - σ)
  have hH_int (m : ℕ) : Integrable (H m) := by
    refine (hΦ_norm.const_mul (Real.log q * (q ^ (σ - a)) ^ (m + 1))).mono'
      ((hH_cont_w m).aestronglyMeasurable.mul hΦ.1) (Eventually.of_forall fun t ↦ ?_)
    rw [hH_norm m t]
  have hH_norm_sum : Summable (fun m : ℕ ↦ ∫ t : ℝ, ‖H m t‖) := by
    have heq : (fun m : ℕ ↦ ∫ t : ℝ, ‖H m t‖) =
        fun m : ℕ ↦ (Real.log q * ∫ t : ℝ, ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖) *
          (q ^ (σ - a)) ^ (m + 1) := by
      ext m; simp_rw [hH_norm m, MeasureTheory.integral_const_mul]; ring
    rw [heq]; exact hgeom_r.mul_left _
  have hpoint (t : ℝ) :
      Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q c ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) =
        ∑' m : ℕ, H m t := by
    set w : ℂ := c * (q : ℂ) ^ ((σ : ℂ) - ((a : ℂ) + (t : ℂ) * Complex.I))
    have hw_norm : ‖w‖ < 1 := by
      have : ‖w‖ = q ^ (σ - a) := by
        dsimp only [w]; rw [norm_mul, hc, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
      linarith
    have hgeom' : HasSum (fun m : ℕ ↦ -(Real.log q : ℂ) * w ^ (m + 1) *
        Φ ((a : ℂ) + (t : ℂ) * Complex.I))
        ((-(Real.log q : ℂ) * w * (1 - w)⁻¹) * Φ ((a : ℂ) + (t : ℂ) * Complex.I)) := by
      have h1 := ((hasSum_geometric_of_norm_lt_one hw_norm).mul_left
        (-(Real.log q : ℂ) * w)).mul_right (Φ ((a : ℂ) + (t : ℂ) * Complex.I))
      refine h1.congr_fun fun m ↦ ?_; rw [pow_succ']; ring
    have heq_lhs : Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q c ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) =
        (-(Real.log q : ℂ) * w * (1 - w)⁻¹) * Φ ((a : ℂ) + (t : ℂ) * Complex.I) := by
      dsimp only [w]
      simp only [localEulerLogDeriv_def, show -((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) =
        (σ : ℂ) - ((a : ℂ) + (t : ℂ) * Complex.I) by ring]; ring
    rw [heq_lhs, ← hgeom'.tsum_eq]
  have hterm_eq (m : ℕ) :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H m t =
        -(Real.log q : ℂ) * (c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) *
          mellinInv a Φ (q ^ (m + 1))) := by
    have hH_eq : (fun t : ℝ ↦ H m t) = fun t : ℝ ↦
        (-(Real.log q : ℂ) * c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ)) *
          (((q ^ (m + 1) : ℝ) : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) *
            Φ ((a : ℂ) + (t : ℂ) * Complex.I)) := by
      ext t; dsimp only [H]
      have hqm : 0 < q ^ (m + 1) := pow_pos hq0 (m + 1)
      have hcpow_pow : ((q : ℂ) ^ ((σ : ℂ) - ((a : ℂ) + (t : ℂ) * Complex.I))) ^ (m + 1) =
          (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) *
            ((q ^ (m + 1) : ℝ) : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [ofReal_cpow_eq_exp_mul_log hq0, ← Complex.exp_nat_mul,
          Real.rpow_def_of_pos hqm, Complex.ofReal_exp, ofReal_cpow_eq_exp_mul_log hqm,
          ← Complex.exp_add, Real.log_pow]
        congr 1; push_cast; ring
      rw [mul_pow, hcpow_pow]; ring
    rw [hH_eq, MeasureTheory.integral_const_mul]
    simp only [mellinInv, smul_eq_mul, one_div, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hsum_Hm : Summable (fun m : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H m t) :=
    (Summable.of_norm (hH_norm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_integral_le_integral_norm (H m)))).mul_left _
  have hsum_rhs : Summable (fun m : ℕ ↦ c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) *
      mellinInv a Φ (q ^ (m + 1))) := by
    have hlogC : -(Real.log q : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (Real.log_pos hq).ne')
    simpa only [inv_mul_cancel_left₀ hlogC] using
      (hsum_Hm.congr hterm_eq).mul_left (-(Real.log q : ℂ))⁻¹
  refine ⟨hint_prod, hsum_rhs, ?_⟩
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q c ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, ∑' m : ℕ, H m t := by
          congr 1; exact integral_congr_ae (Eventually.of_forall hpoint)
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑' m : ℕ, ∫ t : ℝ, H m t := by
          rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_norm_sum]
    _ = ∑' m : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H m t := tsum_mul_left.symm
    _ = ∑' m : ℕ, -(Real.log q : ℂ) * (c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) *
          mellinInv a Φ (q ^ (m + 1))) := tsum_congr hterm_eq
    _ = -(Real.log q : ℂ) * ∑' m : ℕ, c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) *
          mellinInv a Φ (q ^ (m + 1)) := tsum_mul_left

private lemma localCauchy_left_pointwise_hasSum {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ = 1)
    {d σ : ℝ} (hd : d < σ) (Φ : ℂ → ℂ) (t : ℝ) :
    Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) =
      (Real.log q : ℂ) * Φ ((d : ℂ) + (t : ℂ) * Complex.I) + ∑' m : ℕ,
        (Real.log q : ℂ) * (c⁻¹ * (q : ℂ) ^ (((d : ℂ) + (t : ℂ) * Complex.I) - (σ : ℂ))) ^ (m + 1) *
          Φ ((d : ℂ) + (t : ℂ) * Complex.I) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc; norm_num at hc
  set s : ℂ := (d : ℂ) + (t : ℂ) * Complex.I
  set w : ℂ := c * (q : ℂ) ^ ((σ : ℂ) - s)
  set u : ℂ := c⁻¹ * (q : ℂ) ^ (s - (σ : ℂ))
  have huw : u = w⁻¹ := by
    dsimp only [u, w]; rw [mul_inv, ← Complex.cpow_neg]; congr 2; ring
  have hu_norm : ‖u‖ < 1 := by
    have : ‖u‖ = q ^ (d - σ) := by
      dsimp only [u]; rw [norm_mul, norm_inv, hc, inv_one, one_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp [s]
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr hd)]
  have hw_ne_one : 1 - w ≠ 0 := fun h0 ↦ by
    have hnorm : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have h1 : ‖w‖ = q ^ (σ - d) := by
      dsimp only [w]; rw [norm_mul, hc, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp [s]
    linarith [Real.one_lt_rpow hq (sub_pos.mpr hd)]
  have hw_ne : w ≠ 0 := mul_ne_zero hc_ne (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne')))
  have hgeom' : HasSum (fun m : ℕ ↦ (Real.log q : ℂ) * u ^ (m + 1) * Φ s)
      (((Real.log q : ℂ) * u * (1 - u)⁻¹) * Φ s) := by
    have h1 := ((hasSum_geometric_of_norm_lt_one hu_norm).mul_left
      ((Real.log q : ℂ) * u)).mul_right (Φ s)
    refine h1.congr_fun fun m ↦ ?_; rw [pow_succ']; ring
  have halg : -(Real.log q : ℂ) * w / (1 - w) =
      (Real.log q : ℂ) + (Real.log q : ℂ) * u * (1 - u)⁻¹ := by
    rw [huw]
    have hu_ne_one : 1 - w⁻¹ ≠ 0 := fun h0 ↦ hw_ne_one (by
      have : w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      rw [← inv_inv w, this, inv_one, sub_self])
    field_simp [hw_ne, hw_ne_one, hu_ne_one]; grind
  have heq_lhs : Φ s * localEulerLogDeriv q c (s - (σ : ℂ)) =
      (Real.log q : ℂ) * Φ s + ((Real.log q : ℂ) * u * (1 - u)⁻¹) * Φ s := by
    have hld : localEulerLogDeriv q c (s - (σ : ℂ)) = -(Real.log q : ℂ) * w / (1 - w) := by
      simp only [localEulerLogDeriv_def, w, show -(s - (σ : ℂ)) = (σ : ℂ) - s by ring]; ring
    rw [hld, halg]; ring
  rw [heq_lhs, ← hgeom'.tsum_eq]

/-- **Left-line Dirichlet series unfolding (`d < σ`)**: for any vertically integrable `Φ` on
`Re s = d < σ`, expanding `(1 - c * q ^ (σ - s))⁻¹` in powers of `c⁻¹ * q ^ (s - σ)` expresses
the left contour integral via `mellinInv d Φ 1` and `mellinInv d Φ ((q ^ (m + 1))⁻¹)`. -/
theorem localCauchy_left_line_unfolding {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ = 1)
    {d σ : ℝ} (hd : d < σ) {Φ : ℂ → ℂ} (hΦ : Complex.VerticalIntegrable Φ d) :
    Integrable (fun t : ℝ ↦ Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
      localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) ∧
    Summable (fun m : ℕ ↦ c⁻¹ ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) *
      mellinInv d Φ ((q ^ (m + 1))⁻¹)) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
      (Real.log q : ℂ) * (mellinInv d Φ 1 +
        ∑' m : ℕ, c⁻¹ ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) *
          mellinInv d Φ ((q ^ (m + 1))⁻¹)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr_lt : q ^ (d - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr hd)
  have hr_nn : 0 ≤ q ^ (d - σ) := (Real.rpow_pos_of_pos hq0 _).le
  have hgeom_r : Summable (fun m : ℕ ↦ (q ^ (d - σ)) ^ (m + 1)) :=
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (q ^ (d - σ))).congr
      fun m ↦ by rw [mul_comm, ← pow_succ]
  have hΦ_norm : Integrable (fun t : ℝ ↦ ‖Φ ((d : ℂ) + (t : ℂ) * Complex.I)‖) := hΦ.norm
  have hint_prod := verticalIntegrable_mul_localEulerLogDeriv_shift hq hc hd.ne hΦ
  let H : ℕ → ℝ → ℂ := fun m t ↦
    (Real.log q : ℂ) * (c⁻¹ * (q : ℂ) ^ (((d : ℂ) + (t : ℂ) * Complex.I) - (σ : ℂ))) ^ (m + 1) *
      Φ ((d : ℂ) + (t : ℂ) * Complex.I)
  have hH_norm (m : ℕ) (t : ℝ) :
      ‖H m t‖ = Real.log q * (q ^ (d - σ)) ^ (m + 1) * ‖Φ ((d : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have hnorm_w : ‖c⁻¹ * (q : ℂ) ^ (((d : ℂ) + (t : ℂ) * Complex.I) - (σ : ℂ))‖ =
        q ^ (d - σ) := by
      rw [norm_mul, norm_inv, hc, inv_one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
    dsimp only [H]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_pos hq).le,
      norm_pow, hnorm_w]
  have hH_cont_w (m : ℕ) : Continuous (fun t : ℝ ↦
      (Real.log q : ℂ) *
        (c⁻¹ * (q : ℂ) ^ (((d : ℂ) + (t : ℂ) * Complex.I) - (σ : ℂ))) ^ (m + 1)) := by
    refine Continuous.const_mul (Continuous.pow (Continuous.const_mul ?_ _) _) _
    have heq : (fun t : ℝ ↦ (q : ℂ) ^ (((d : ℂ) + (t : ℂ) * Complex.I) - (σ : ℂ))) =
        fun t : ℝ ↦ (q : ℂ) ^ (-(((σ - d : ℝ) : ℂ) + (-t : ℝ) * Complex.I)) := by
      ext t; congr 1; push_cast; ring
    rw [heq]; exact (continuous_mul_cpow_vertical hq0 (σ - d)).comp continuous_neg
  have hH_int (m : ℕ) : Integrable (H m) := by
    refine (hΦ_norm.const_mul (Real.log q * (q ^ (d - σ)) ^ (m + 1))).mono'
      ((hH_cont_w m).aestronglyMeasurable.mul hΦ.1) (Eventually.of_forall fun t ↦ ?_)
    rw [hH_norm m t]
  have hH_norm_sum : Summable (fun m : ℕ ↦ ∫ t : ℝ, ‖H m t‖) := by
    have heq : (fun m : ℕ ↦ ∫ t : ℝ, ‖H m t‖) =
        fun m : ℕ ↦ (Real.log q * ∫ t : ℝ, ‖Φ ((d : ℂ) + (t : ℂ) * Complex.I)‖) *
          (q ^ (d - σ)) ^ (m + 1) := by
      ext m; simp_rw [hH_norm m, MeasureTheory.integral_const_mul]; ring
    rw [heq]; exact hgeom_r.mul_left _
  have hpoint (t : ℝ) :
      Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) =
        (Real.log q : ℂ) * Φ ((d : ℂ) + (t : ℂ) * Complex.I) + ∑' m : ℕ, H m t :=
    localCauchy_left_pointwise_hasSum hq hc hd Φ t
  have hterm_eq (m : ℕ) :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H m t =
        (Real.log q : ℂ) * (c⁻¹ ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) *
          mellinInv d Φ ((q ^ (m + 1))⁻¹)) := by
    have hH_eq : (fun t : ℝ ↦ H m t) = fun t : ℝ ↦
        ((Real.log q : ℂ) * c⁻¹ ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ)) *
          ((((q ^ (m + 1) : ℝ)⁻¹ : ℝ) : ℂ) ^ (-((d : ℂ) + (t : ℂ) * Complex.I)) *
            Φ ((d : ℂ) + (t : ℂ) * Complex.I)) := by
      ext t; dsimp only [H]
      have hqm : 0 < q ^ (m + 1) := pow_pos hq0 (m + 1)
      have hcpow_pow : ((q : ℂ) ^ ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) ^ (m + 1) =
          (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (((q ^ (m + 1) : ℝ)⁻¹ : ℝ) : ℂ) ^ (-((d : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [ofReal_cpow_eq_exp_mul_log hq0, ← Complex.exp_nat_mul,
          Real.rpow_def_of_pos hqm, Complex.ofReal_exp,
          ofReal_cpow_eq_exp_mul_log (inv_pos.mpr hqm), ← Complex.exp_add,
          Real.log_inv, Real.log_pow]
        congr 1; push_cast; ring
      rw [mul_pow, hcpow_pow]; ring
    rw [hH_eq, MeasureTheory.integral_const_mul]
    simp only [mellinInv, smul_eq_mul, one_div, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hsum_Hm : Summable (fun m : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H m t) :=
    (Summable.of_norm (hH_norm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_integral_le_integral_norm (H m)))).mul_left _
  have hsum_rhs : Summable (fun m : ℕ ↦ c⁻¹ ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) *
      mellinInv d Φ ((q ^ (m + 1))⁻¹)) := by
    have hlogC : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
    simpa only [inv_mul_cancel_left₀ hlogC] using
      (hsum_Hm.congr hterm_eq).mul_left (Real.log q : ℂ)⁻¹
  have htsum_int : Integrable (fun t : ℝ ↦ ∑' m : ℕ, H m t) := by
    have hmeas_tsum : AEStronglyMeasurable (fun t : ℝ ↦ ∑' m : ℕ, H m t) := by
      have heq_sum : (fun t : ℝ ↦ ∑' m : ℕ, H m t) = fun t : ℝ ↦
          Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
            localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) -
          (Real.log q : ℂ) * Φ ((d : ℂ) + (t : ℂ) * Complex.I) := by
        ext t; rw [hpoint t]; ring
      rw [heq_sum]; exact hint_prod.1.sub (hΦ.const_mul (Real.log q : ℂ)).1
    refine (hΦ_norm.const_mul (Real.log q * ∑' m : ℕ, (q ^ (d - σ)) ^ (m + 1))).mono'
      hmeas_tsum ?_
    filter_upwards with t
    have hsum_t : Summable (fun m : ℕ ↦ ‖H m t‖) := by
      simp_rw [hH_norm]; exact (hgeom_r.mul_left _).mul_right _
    refine (norm_tsum_le_tsum_norm hsum_t).trans_eq ?_
    simp_rw [hH_norm, tsum_mul_right, tsum_mul_left]
  have hmellin1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, (Real.log q : ℂ) *
      Φ ((d : ℂ) + (t : ℂ) * Complex.I) = (Real.log q : ℂ) * mellinInv d Φ 1 := by
    rw [MeasureTheory.integral_const_mul]
    simp only [mellinInv, smul_eq_mul, one_div, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.one_cpow, one_mul]; ring
  refine ⟨hint_prod, hsum_rhs, ?_⟩
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, ((Real.log q : ℂ) * Φ ((d : ℂ) + (t : ℂ) * Complex.I) + ∑' m : ℕ, H m t) := by
          congr 1; exact integral_congr_ae (Eventually.of_forall hpoint)
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((∫ t : ℝ, (Real.log q : ℂ) * Φ ((d : ℂ) + (t : ℂ) * Complex.I)) +
            ∫ t : ℝ, ∑' m : ℕ, H m t) := by
          rw [MeasureTheory.integral_add (hΦ.const_mul (Real.log q : ℂ)) htsum_int]
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, (Real.log q : ℂ) * Φ ((d : ℂ) + (t : ℂ) * Complex.I)) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑' m : ℕ, ∫ t : ℝ, H m t := by
          rw [mul_add, ← MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_norm_sum]
    _ = (Real.log q : ℂ) * mellinInv d Φ 1 +
          ∑' m : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H m t := by
          rw [hmellin1, tsum_mul_left]
    _ = (Real.log q : ℂ) * (mellinInv d Φ 1 +
          ∑' m : ℕ, c⁻¹ ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) *
            mellinInv d Φ ((q ^ (m + 1))⁻¹)) := by
          simp_rw [hterm_eq, tsum_mul_left, mul_add]

/-- **Right-line Mellin–Dirac comb formula** (valid for all `a > σ`): when `Φ` is the Mellin
transform `mellin f` satisfying Mellin inversion on `Re s = a > σ`, the vertical contour integral
equals `-(log q)` times the forward local Dirac comb of `f` on `q ^ (m + 1)`. -/
theorem mellin_localEulerLogDeriv_right_line {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ = 1)
    {σ a : ℝ} (ha : σ < a) {f : ℝ → ℂ} (hconv : MellinConvergent f a)
    (hvi : Complex.VerticalIntegrable (mellin f) a)
    (hf_cont : ∀ m : ℕ, ContinuousAt f (q ^ (m + 1))) :
    Summable (fun m : ℕ ↦ c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1))) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, mellin f ((a : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q c ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
      -(Real.log q : ℂ) *
        ∑' m : ℕ, c ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (m + 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨_, hsum, heq⟩ := localCauchy_right_line_unfolding hq hc ha hvi
  have hinv (m : ℕ) : mellinInv a (mellin f) (q ^ (m + 1)) = f (q ^ (m + 1)) :=
    mellinInv_mellin_eq a f (pow_pos hq0 (m + 1)) hconv hvi (hf_cont m)
  simp_rw [hinv] at hsum heq
  exact ⟨hsum, heq⟩

/-- **Left-line Mellin–Dirac comb formula** (`d < σ`): when `Φ = mellin f` satisfies Mellin
inversion on `Re s = d < σ`, the left vertical contour integral equals `(log q)` times the
backward local Dirac comb of `f` on `1` and `(q ^ (m + 1))⁻¹`. -/
theorem mellin_localEulerLogDeriv_left_line {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : ‖c‖ = 1)
    {d σ : ℝ} (hd : d < σ) {f : ℝ → ℂ} (hconv : MellinConvergent f d)
    (hvi : Complex.VerticalIntegrable (mellin f) d) (hf1 : ContinuousAt f 1)
    (hf_cont : ∀ m : ℕ, ContinuousAt f ((q ^ (m + 1))⁻¹)) :
    Summable (fun m : ℕ ↦ c⁻¹ ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) *
      f ((q ^ (m + 1))⁻¹)) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, mellin f ((d : ℂ) + (t : ℂ) * Complex.I) *
        localEulerLogDeriv q c ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
      (Real.log q : ℂ) * (f 1 +
        ∑' m : ℕ, c⁻¹ ^ (m + 1) * (((q ^ (m + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) *
          f ((q ^ (m + 1))⁻¹)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨_, hsum, heq⟩ := localCauchy_left_line_unfolding hq hc hd hvi
  have hinv1 : mellinInv d (mellin f) 1 = f 1 :=
    mellinInv_mellin_eq d f zero_lt_one hconv hvi hf1
  have hinv (m : ℕ) : mellinInv d (mellin f) ((q ^ (m + 1))⁻¹) = f ((q ^ (m + 1))⁻¹) :=
    mellinInv_mellin_eq d f (inv_pos.mpr (pow_pos hq0 (m + 1))) hconv hvi (hf_cont m)
  simp_rw [hinv1, hinv] at hsum heq
  exact ⟨hsum, heq⟩

private lemma verticalIntegrable_of_strip_decay {d x a : ℝ} (hx : x ∈ Set.Icc d a)
    {U : Set ℂ} (hU : IsOpen U) (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U)
    {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    {M : ℝ} (hdecay : ∀ y ∈ Set.Icc d a, ∀ t : ℝ,
      ‖Φ ((y : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    Complex.VerticalIntegrable Φ x := by
  have hcont : Continuous (fun t : ℝ ↦ Φ ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hmem : (x : ℂ) + (t : ℂ) * Complex.I ∈ U := hstrip ⟨by simpa using hx, trivial⟩
    have h1 := hΦ.continuousOn.continuousAt (hU.mem_nhds hmem)
    exact h1.comp (f := fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul |M|).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  have hle := (hdecay x hx t).trans (div_le_div_of_nonneg_right (le_abs_self M) (by positivity))
  simpa [div_eq_mul_inv] using hle

/-- **Mellin–Dirac comb explicit formula** (`d < σ < a`): combining `localCauchy_line_shift` with
Mellin inversion on `Re s = a` and `Re s = d` yields `(log q) * ∑' m : ℤ, c ^ m * (q ^ m) ^ σ *
f (q ^ m) = ∑' k : ℤ, mellin f (localEulerPole q θ σ k)`. -/
theorem mellin_localDiracComb_explicit_formula {q : ℝ} (hq : 1 < q) (θ : ℝ)
    {d σ a : ℝ} (hd : d < σ) (ha : σ < a) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U) {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hconv_a : MellinConvergent f a) (hconv_d : MellinConvergent f d)
    (hΦ_diff : DifferentiableOn ℂ (mellin f) U)
    (hΦ_decay : ∃ M : ℝ, ∀ x ∈ Set.Icc d a, ∀ t : ℝ,
      ‖mellin f ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    Summable (fun m : ℤ ↦ (Complex.exp (-Complex.I * (θ : ℂ))) ^ m *
      (((q ^ m : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ m)) ∧
    Summable (fun k : ℤ ↦ mellin f (localEulerPole q θ σ k)) ∧
    (Real.log q : ℂ) * ∑' m : ℤ, (Complex.exp (-Complex.I * (θ : ℂ))) ^ m *
        (((q ^ m : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ m) =
      ∑' k : ℤ, mellin f (localEulerPole q θ σ k) := by
  obtain ⟨M, hM⟩ := hΦ_decay
  have hq0 : 0 < q := zero_lt_one.trans hq
  set c : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show c = Complex.exp (-Complex.I * (θ : ℂ)) from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have hvi_a : Complex.VerticalIntegrable (mellin f) a :=
    verticalIntegrable_of_strip_decay ⟨(hd.trans ha).le, le_rfl⟩ hU hstrip hΦ_diff hM
  have hvi_d : Complex.VerticalIntegrable (mellin f) d :=
    verticalIntegrable_of_strip_decay ⟨le_rfl, (hd.trans ha).le⟩ hU hstrip hΦ_diff hM
  have hshift := localCauchy_line_shift hq θ hd ha hU hstrip hΦ_diff ⟨M, hM⟩
  have hright := mellin_localEulerLogDeriv_right_line hq hc_norm ha hconv_a hvi_a
    fun m ↦ hf_cont.continuousAt (Ioi_mem_nhds (pow_pos hq0 (m + 1)))
  have hleft := mellin_localEulerLogDeriv_left_line hq hc_norm hd hconv_d hvi_d
    (hf_cont.continuousAt (Ioi_mem_nhds zero_lt_one))
    fun m ↦ hf_cont.continuousAt (Ioi_mem_nhds (inv_pos.mpr (pow_pos hq0 (m + 1))))
  let g : ℤ → ℂ := fun m ↦ c ^ m * (((q ^ m : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ m)
  have hg_pos (n : ℕ) : g (n + 1 : ℤ) =
      c ^ (n + 1) * (((q ^ (n + 1) : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ (n + 1)) := by
    dsimp only [g]
    rw [show ((n : ℤ) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
  have hg_neg (n : ℕ) : g (-((n + 1 : ℕ) : ℤ)) =
      c⁻¹ ^ (n + 1) * (((q ^ (n + 1) : ℝ) ^ (-σ) : ℝ) : ℂ) * f ((q ^ (n + 1))⁻¹) := by
    dsimp only [g]
    rw [zpow_neg, zpow_natCast, inv_pow, zpow_neg, zpow_natCast,
      Real.inv_rpow (pow_pos hq0 (n + 1)).le, ← Real.rpow_neg (pow_pos hq0 (n + 1)).le]
  have hg_sum : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · rw [← summable_nat_add_iff 1]
      exact hright.1.congr fun n ↦ by simpa [Nat.cast_add, Nat.cast_one] using (hg_pos n).symm
    · rw [← summable_nat_add_iff 1]
      exact hleft.1.congr fun n ↦ by simpa [Nat.cast_add, Nat.cast_one] using (hg_neg n).symm
  have hg_tsum : ∑' m : ℤ, g m = f 1 + (∑' n : ℕ, g (n + 1 : ℤ)) +
      ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ)) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hg_sum]
    have hg0 : g 0 = f 1 := by simp [g]
    have hpn_pos : (∑' n : ℕ+, g n) = ∑' n : ℕ, g ((n : ℤ) + 1) := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ g (n : ℤ))]
      exact tsum_congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
    have hpn_neg : (∑' n : ℕ+, g (-n)) = ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ)) := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ g (-(n : ℤ)))]
    rw [hg0, hpn_pos, hpn_neg]
  have hcomb : -∑' k : ℤ, mellin f (localEulerPole q θ σ k) =
      -(Real.log q : ℂ) * ∑' m : ℤ, g m := by
    rw [← hshift.2.2.2, hright.2, hleft.2, hg_tsum]
    simp_rw [hg_pos, hg_neg]
    ring
  refine ⟨hg_sum, hshift.2.2.1, ?_⟩
  exact neg_inj.mp (by simpa [g] using hcomb.symm)

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness (`a = 5 > 2`) -/

private lemma mellin_logGaussian_eq (s : ℂ) :
    MellinConvergent (fun x : ℝ ↦ (Real.exp (-(Real.log x) ^ 2) : ℂ)) s ∧
    mellin (fun x : ℝ ↦ (Real.exp (-(Real.log x) ^ 2) : ℂ)) s =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2 / 4) := by
  let f : ℝ → ℂ := fun x ↦ (Real.exp (-(Real.log x) ^ 2) : ℂ)
  have hd : ∀ x ∈ univ, HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
    fun x _ ↦ mul_neg_one (Real.exp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have himg : Real.exp ∘ Neg.neg '' univ = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]
  have hinj : univ.InjOn (Real.exp ∘ Neg.neg) :=
    Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
  have hpt (u : ℝ) :
      Real.exp (-u) * ((Real.exp (-u) : ℂ) ^ (s - 1) * f (Real.exp (-u))) =
        Complex.exp ((-1 : ℂ) * (u : ℂ) ^ 2 + (-s) * (u : ℂ) + 0) := by
    dsimp only [f]
    rw [Real.log_exp, Complex.ofReal_exp, Complex.ofReal_exp]
    have hcpow : (Complex.exp (-u : ℂ)) ^ (s - 1) = Complex.exp (-(u : ℂ) * (s - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg)]
    rw [show ((-u : ℝ) : ℂ) = -(u : ℂ) by push_cast; ring, hcpow, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hint_q : Integrable (fun u : ℝ ↦
      Complex.exp ((-1 : ℂ) * (u : ℂ) ^ 2 + (-s) * (u : ℂ) + 0)) := by
    simpa [neg_one_mul] using integrable_cexp_quadratic (b := (1 : ℂ)) (by norm_num) (-s) 0
  have hconv : MellinConvergent f s := by
    rw [MellinConvergent, ← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hd hinj, integrableOn_univ]
    refine hint_q.congr (Eventually.of_forall fun u ↦ ?_)
    have hnorm : |(-Real.exp (-u))| = Real.exp (-u) := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    simp only [Function.comp_apply, Complex.real_smul, smul_eq_mul, hnorm]
    exact (hpt u).symm
  have hmellin_eq : mellin f s = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2 / 4) := by
    rw [mellin, ← himg, integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ hd hinj, Measure.restrict_univ]
    have heq : (fun x : ℝ ↦ |(-Real.exp (-x))| •
        ((Real.exp (-x) : ℂ) ^ (s - 1) • f (Real.exp (-x)))) =
        fun u : ℝ ↦ Complex.exp ((-1 : ℂ) * (u : ℂ) ^ 2 + (-s) * (u : ℂ) + 0) := by
      ext u
      have hnorm : |(-Real.exp (-u))| = Real.exp (-u) := by
        rw [abs_neg, abs_of_pos (Real.exp_pos _)]
      simp only [Complex.real_smul, smul_eq_mul, hnorm]
      exact hpt u
    change ∫ x : ℝ, |(-Real.exp (-x))| •
        ((Real.exp (-x) : ℂ) ^ (s - 1) • f (Real.exp (-x))) = _
    rw [heq, integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) (-s) 0]
    congr 1
    · norm_num
    · congr 1; ring
  exact ⟨hconv, hmellin_eq⟩

/-- **Intended-domain non-vacuity check** (valid for `a = 5 > 2`!): the log-Gaussian
`x ↦ exp (-(log x) ^ 2)` has an entire Mellin transform equal to `π ^ (1/2) * exp (s ^ 2 / 4)`
and satisfies every hypothesis of `mellin_localDiracComb_explicit_formula` jointly for
`q = 2`, `θ = π / 3`, `d = -1`, `σ = 0`, `a = 5`, with nonzero transform at `0`. -/
theorem mellin_logGaussian_explicit_formula_witness :
    let f : ℝ → ℂ := fun x ↦ (Real.exp (-(Real.log x) ^ 2) : ℂ)
    Differentiable ℂ (mellin f) ∧
    (∀ s : ℂ, mellin f s = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2 / 4)) ∧
    mellin f 0 ≠ 0 ∧
    (Real.log 2 : ℂ) * ∑' m : ℤ, (Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ))) ^ m *
        (((2 ^ m : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) * f (2 ^ m) =
      ∑' k : ℤ, mellin f (localEulerPole 2 (Real.pi / 3) 0 k) := by
  let f : ℝ → ℂ := fun x ↦ (Real.exp (-(Real.log x) ^ 2) : ℂ)
  have hf_eq : ∀ s : ℂ, mellin f s = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2 / 4) :=
    fun s ↦ (mellin_logGaussian_eq s).2
  have hf_cont : ContinuousOn f (Set.Ioi 0) := fun x hx ↦
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
      ((Real.continuousAt_log (mem_Ioi.mp hx).ne').pow 2).neg)).continuousWithinAt
  have hΦ_ent : Differentiable ℂ (mellin f) := by
    rw [show mellin f = fun s ↦ (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2 / 4) from
      funext hf_eq]
    exact Differentiable.const_mul (((differentiable_pow 2).div_const 4).cexp) _
  have hΦ_diff : DifferentiableOn ℂ (mellin f) Set.univ := hΦ_ent.differentiableOn
  have hΦ_decay : ∃ M : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 5, ∀ t : ℝ,
      ‖mellin f ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2) := by
    set C : ℝ := ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ * Real.exp ((25 : ℝ) / 4)
    refine ⟨4 * C, fun x hx t ↦ ?_⟩
    rw [hf_eq, norm_mul, Complex.norm_exp]
    have hre : (((x : ℂ) + (t : ℂ) * Complex.I) ^ 2 / 4).re = x ^ 2 / 4 - t ^ 2 / 4 := by
      simp [sq]; ring
    rw [hre, Real.exp_sub]
    have hx_sq : x ^ 2 ≤ 25 := by nlinarith [hx.1, hx.2]
    have hexp_x : Real.exp (x ^ 2 / 4) ≤ Real.exp (25 / 4) := Real.exp_le_exp.mpr (by linarith)
    have hexp_t : (1 + t ^ 2) / 4 ≤ Real.exp (t ^ 2 / 4) := by
      have h1 := Real.add_one_le_exp (t ^ 2 / 4); linarith
    have hinv_t : (Real.exp (t ^ 2 / 4))⁻¹ ≤ 4 / (1 + t ^ 2) := by
      rw [div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ = 4 * ((1 + t ^ 2) / 4) * (1 + t ^ 2)⁻¹ := by ring
        _ ≤ 4 * Real.exp (t ^ 2 / 4) * (1 + t ^ 2)⁻¹ := by gcongr
        _ = 4 * (1 + t ^ 2)⁻¹ * Real.exp (t ^ 2 / 4) := by ring
    calc ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ * (Real.exp (x ^ 2 / 4) / Real.exp (t ^ 2 / 4))
        ≤ ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ * (Real.exp (25 / 4) * (4 / (1 + t ^ 2))) := by
          gcongr
          rw [div_eq_mul_inv]
          exact mul_le_mul hexp_x hinv_t (by positivity) (by positivity)
      _ = (4 * C) / (1 + t ^ 2) := by dsimp only [C]; ring
  have hconv_5 : MellinConvergent f ((5 : ℝ) : ℂ) := by
    simpa [f] using (mellin_logGaussian_eq ((5 : ℝ) : ℂ)).1
  have hconv_m1 : MellinConvergent f ((-1 : ℝ) : ℂ) := by
    simpa [f] using (mellin_logGaussian_eq ((-1 : ℝ) : ℂ)).1
  have hmain := mellin_localDiracComb_explicit_formula (q := 2) (by norm_num) (Real.pi / 3)
    (d := -1) (σ := 0) (a := 5) (by norm_num) (by norm_num) isOpen_univ (subset_univ _)
    hf_cont hconv_5 hconv_m1 hΦ_diff hΦ_decay
  have hne0 : mellin f 0 ≠ 0 := by
    rw [hf_eq 0]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (Complex.exp_ne_zero _)
  exact ⟨hΦ_ent, hf_eq, hne0, hmain.2.2⟩

end HeckeAnalytic
