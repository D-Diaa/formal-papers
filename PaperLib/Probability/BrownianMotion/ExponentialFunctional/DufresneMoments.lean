module

public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Kernel

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.BrownianMotion.ExponentialFunctional.ExponentialTimeMellin
import PaperLib.Probability.BrownianMotion.ExponentialFunctional.KernelHolomorphy
import PaperLib.Probability.BrownianMotion.ExponentialFunctional.KernelLaplace
import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Recurrence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Dufresne's Complex Moment Formula for Exponential Functionals of Drifted Brownian Motion

This module proves Dufresne's complex moment theorem (Dufresne 2000, *Mathematical Finance* 10(4),
407–428, Theorem 4.1 and Corollary 4.2; Yor 1992, *Adv. Appl. Probab.* 24, 509–531) under standard
Lean axioms for Yor's exponential functional `expBrownianFunctional μ B t` across the sharp
convergence half-plane `Re(r) > -3 / 2`, and derives ergonomic specializations for real exponents
`p > -3 / 2`, rescaled moments `E[(A_t^(μ))^p]`, zero-drift moments `E[(2 A_t)^p]` and `E[A_t^p]`,
and concrete Wiener-space realizations.

The proof combines:
1. The exponential-time Laplace ODE and Mellin–Laplace identity for `r ∈ (-1, 0)`
   (`PaperLib.Probability.BrownianMotion.ExponentialFunctional.ExponentialTimeMellin`).
2. The spatial Laplace transform of `realDufresneKernel` and Lévy first-passage Laplace identity
   (`PaperLib.Probability.BrownianMotion.ExponentialFunctional.KernelLaplace`).
3. Lerch's uniqueness theorem for Laplace transforms
   (`PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness`), yielding the real moment
   identity for all `t > 0` and `r ∈ (-1, 0)`.
4. Entirety of `r ↦ E[(2 A_t^(μ))^r]` on `ℂ`, integrability and holomorphy of the Dufresne
   Gaussian integral on `{Re(r) > -3 / 2}`
   (`PaperLib.Probability.BrownianMotion.ExponentialFunctional.KernelHolomorphy`), and the
   identity theorem for holomorphic functions on the connected half-plane `{Re(r) > -3 / 2}`.

Unconditional base-case verifications (`r = 0` for all `μ : ℝ` and `(μ, r) = (0, 1)`) and
threshold-sharpness counterexamples (`Re(r) ≤ -3 / 2`) live in
`PaperLib.Probability.BrownianMotion.ExponentialFunctional.Kernel`.

## Main declarations

* `ProbabilityTheory.dufresne_complex_moment_expBrownianFunctional`: Dufresne's complex moment
  representation of `E[(2 A_t^(μ))^r]` for every `IsBrownianReal B P`, drift `μ : ℝ`, positive
  horizon `0 < t`, and complex exponent `r : ℂ` with `-3 / 2 < r.re`.
* `ProbabilityTheory.IsBrownianReal.integrable_cpow_two_mul_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.integrableOn_dufresneKernel`,
  `ProbabilityTheory.IsBrownianReal.dufresne_complex_moment_eq`:
  individual projections of `dufresne_complex_moment_expBrownianFunctional`.
* `ProbabilityTheory.IsBrownianReal.integrableOn_realDufresneKernel`,
  `ProbabilityTheory.integrableOn_realDufresneKernel_of_gt_neg_three_halves`: integrability of
  `y ↦ y * exp(-y² / (2 t)) * realDufresneKernel μ p y` on `(0, ∞)` for `-3 / 2 < p` and `0 < t`.
* `ProbabilityTheory.IsBrownianReal.dufresne_real_moment_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.dufresne_rpow_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.dufresne_zero_drift_real_moment_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.dufresne_zero_drift_rpow_expBrownianFunctional`,
  `ProbabilityTheory.dufresne_real_moment_gluedWienerProcess`:
  real-exponent moment representations for `E[(2 A_t^(μ))^p]` and `E[(A_t^(μ))^p]`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Dufresne's Complex Moment Theorem -/

private lemma dufresne_real_moment_of_Ioo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) :
    ∫ ω, (2 * expBrownianFunctional μ B t ω) ^ p ∂P =
      (Real.exp (-μ ^ 2 * (t : ℝ) / 2) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y := by
  let f : ℝ → ℝ := fun u ↦
    Real.exp (μ ^ 2 * u / 2) * ∫ ω, (2 * expBrownianFunctional μ B u.toNNReal ω) ^ p ∂P
  let g : ℝ → ℝ := fun u ↦
    (1 / Real.sqrt (2 * Real.pi * u ^ 3)) *
      ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * u)) * realDufresneKernel μ p y
  have hf_eq : ∀ u : ℝ,
      f u = Real.exp (μ ^ 2 * u / 2) *
        ((2 : ℝ) ^ p * negMomentExpBrownianFunctional μ B P (-p) u) := by
    intro u
    dsimp only [f]
    congr 1
    rw [negMomentExpBrownianFunctional_apply, neg_neg, ← integral_const_mul]
    congr 1; ext ω
    exact Real.mul_rpow zero_le_two (expBrownianFunctional_nonneg μ B u.toNNReal ω)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    have h1 : ContinuousOn (fun u : ℝ ↦ Real.exp (μ ^ 2 * u / 2) *
        ((2 : ℝ) ^ p * negMomentExpBrownianFunctional μ B P (-p) u)) (Ioi 0) :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (μ ^ 2 * u / 2)).continuousOn.mul
        (continuousOn_const.mul
          (hB.continuousOn_negMomentExpBrownianFunctional μ (by linarith : 0 < -p)))
    exact h1.congr fun u _ ↦ hf_eq u
  have hg_cont : ContinuousOn g (Ioi 0) := continuousOn_dufresneGaussianIntegral μ hp1
  let s₀ : ℝ := μ ^ 2 / 2 + 1
  have hγ_of_ge : ∀ {s : ℝ}, s₀ ≤ s →
      |μ| < Real.sqrt (2 * s) ∧ p < (Real.sqrt (2 * s) - μ) / 2 ∧
        (Real.sqrt (2 * s)) ^ 2 / 2 = s := by
    intro s hs
    have hs_pos : 0 < 2 * s := by dsimp only [s₀] at hs; nlinarith [sq_nonneg μ]
    have hsq : (Real.sqrt (2 * s)) ^ 2 = 2 * s := Real.sq_sqrt hs_pos.le
    have hγ_gt : |μ| < Real.sqrt (2 * s) := by
      have hlt : |μ| ^ 2 < (Real.sqrt (2 * s)) ^ 2 := by
        rw [sq_abs, hsq]; dsimp only [s₀] at hs; linarith
      nlinarith [abs_nonneg μ, Real.sqrt_nonneg (2 * s)]
    have hγp : p < (Real.sqrt (2 * s) - μ) / 2 := by linarith [le_abs_self μ]
    exact ⟨hγ_gt, hγp, by rw [hsq]; ring⟩
  have h0 := hγ_of_ge (le_refl s₀)
  have hf_int : IntegrableOn (fun u ↦ Real.exp (-(s₀ * u)) * f u) (Ioi 0) volume := by
    have h :=
      PaperLib.ProbabilityTheory.IsBrownianReal.integrableOn_exp_mul_rpow_expBrownianFunctional
        hB μ hp1 hp0 h0.1
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    have hs : (Real.sqrt (2 * s₀)) ^ 2 * u / 2 = s₀ * u := by
      calc (Real.sqrt (2 * s₀)) ^ 2 * u / 2 = ((Real.sqrt (2 * s₀)) ^ 2 / 2) * u := by ring
        _ = s₀ * u := by rw [h0.2.2]
    rw [hs]
  have hg_int : IntegrableOn (fun u ↦ Real.exp (-(s₀ * u)) * g u) (Ioi 0) volume := by
    have h := integrableOn_exp_mul_dufresneGaussianIntegral μ hp1 h0.1 h0.2.1
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    have hs : (Real.sqrt (2 * s₀)) ^ 2 * u / 2 = s₀ * u := by
      calc (Real.sqrt (2 * s₀)) ^ 2 * u / 2 = ((Real.sqrt (2 * s₀)) ^ 2 / 2) * u := by ring
        _ = s₀ * u := by rw [h0.2.2]
    rw [hs]
  have hlap : ∀ s ≥ s₀,
      ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * f u =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * g u := by
    intro s hs
    obtain ⟨hγ, hγp, hγsq⟩ := hγ_of_ge hs
    have hrew : ∀ u : ℝ, s * u = (Real.sqrt (2 * s)) ^ 2 * u / 2 := fun u ↦ by
      calc s * u = ((Real.sqrt (2 * s)) ^ 2 / 2) * u := by rw [hγsq]
        _ = (Real.sqrt (2 * s)) ^ 2 * u / 2 := by ring
    simp_rw [hrew]
    rw [PaperLib.ProbabilityTheory.IsBrownianReal.laplace_exp_mul_rpow_expBrownianFunctional
        hB μ hp1 hp0 hγ,
      laplace_dufresneGaussianIntegral μ hp1 hγ hγp]
  have heq := eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap
    (NNReal.coe_pos.mpr ht)
  dsimp only [f, g] at heq
  rw [Real.toNNReal_coe] at heq
  have hmul := congrArg (Real.exp (-μ ^ 2 * (t : ℝ) / 2) * ·) heq
  have hcancel : Real.exp (-μ ^ 2 * (t : ℝ) / 2) * Real.exp (μ ^ 2 * (t : ℝ) / 2) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  rw [← mul_assoc, hcancel, one_mul] at hmul
  rw [hmul]; ring

/-- **Dufresne's Complex Moment Formula** (Dufresne 2000, *Mathematical Finance* 10(4), 407–428,
Theorem 4.1 and Corollary 4.2; Yor 1992, *Adv. Appl. Probab.* 24, 509–531): for any standard
one-dimensional Brownian motion `IsBrownianReal B P`, drift `μ : ℝ`, positive horizon `0 < t`, and
complex exponent `r : ℂ` with `-3 / 2 < r.re`, the complex moment `E[(2 A_t^(μ))^r]` is integrable
and equals Dufresne's Gaussian integral against `dufresneKernel μ r`. -/
theorem dufresne_complex_moment_expBrownianFunctional.{u}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t)
    {r : ℂ} (hr : -3 / 2 < r.re) :
    Integrable (fun ω ↦ ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r) P ∧
      IntegrableOn (fun y : ℝ ↦ (y : ℂ) *
        Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
        dufresneKernel μ r y) (Ioi 0) volume ∧
      (∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r ∂P) =
        (Complex.exp (-((μ : ℂ) ^ 2 * ((t : ℝ) : ℂ)) / 2) /
          ((Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) : ℝ) : ℂ)) *
          ∫ y in Ioi (0 : ℝ),
            (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
              dufresneKernel μ r y := by
  refine ⟨
    PaperLib.ProbabilityTheory.IsBrownianReal.integrable_cpow_two_mul_expBrownianFunctional_all
      hB μ ht r,
    integrableOn_dufresneKernel_of_re_gt μ ht hr, ?_⟩
  let U : Set ℂ := {w : ℂ | -3 / 2 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (-3 / 2)).isPreconnected
  let F : ℂ → ℂ := fun w ↦ ∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ w ∂P
  let G : ℂ → ℂ := fun w ↦
    (Complex.exp (-((μ : ℂ) ^ 2 * ((t : ℝ) : ℂ)) / 2) /
      ((Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) : ℝ) : ℂ)) *
      ∫ y in Ioi (0 : ℝ),
        (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
          dufresneKernel μ w y
  have hF_an : AnalyticOnNhd ℂ F U :=
    (IsBrownianReal.differentiable_integral_cpow_two_mul_expBrownianFunctional
      hB μ ht).differentiableOn.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U :=
    ((differentiableOn_const _).mul (differentiableOn_integral_dufresneKernel μ ht)).analyticOnNhd
      hU_open
  have hFG_real : ∀ {p : ℝ}, -1 < p → p < 0 → F (p : ℂ) = G (p : ℂ) := by
    intro p hp1 hp0
    have hR := dufresne_real_moment_of_Ioo hB μ ht hp1 hp0
    have hlhs : F (p : ℂ) = ((∫ ω, (2 * expBrownianFunctional μ B t ω) ^ p ∂P : ℝ) : ℂ) := by
      dsimp only [F]
      have hpt (ω : Ω) : ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ (p : ℂ) =
          (((2 * expBrownianFunctional μ B t ω) ^ p : ℝ) : ℂ) :=
        (Complex.ofReal_cpow
          (mul_nonneg zero_le_two (expBrownianFunctional_nonneg μ B t ω)) p).symm
      simp_rw [hpt]; exact integral_ofReal
    have hrhs_int : (∫ y in Ioi (0 : ℝ),
        (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) * dufresneKernel μ (p : ℂ) y) =
        ((∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y : ℝ) : ℂ) := by
      have hcongr : EqOn
          (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
            dufresneKernel μ (p : ℂ) y)
          (fun y : ℝ ↦ ((y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) *
            realDufresneKernel μ p y : ℝ) : ℂ)) (Ioi 0) := by
        intro y hy; dsimp only
        rw [← ofReal_realDufresneKernel μ p (mem_Ioi.mp hy).le]; push_cast; rfl
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact integral_ofReal
    have hpref : Complex.exp (-((μ : ℂ) ^ 2 * ((t : ℝ) : ℂ)) / 2) /
        ((Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) : ℝ) : ℂ) =
        ((Real.exp (-μ ^ 2 * (t : ℝ) / 2) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) : ℝ) : ℂ) := by
      push_cast; congr 2; ring
    dsimp only [G]
    rw [hlhs, hrhs_int, hpref, ← Complex.ofReal_mul, hR]
  let z₀ : ℂ := ((-1 / 2 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ U := by
    change -3 / 2 < (((-1 / 2 : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, F w = G w := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [Metric.mem_nhdsWithin_iff] at hs
    obtain ⟨δ, hδ_pos, hδ⟩ := hs
    let ε : ℝ := min (δ / 2) (1 / 4)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hε_le : ε ≤ 1 / 4 := min_le_right _ _
    let p : ℝ := -1 / 2 + ε
    refine ⟨(p : ℂ), hδ ⟨?_, ?_⟩, hFG_real (by dsimp [p]; linarith) (by dsimp [p]; linarith)⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      dsimp only [p, z₀]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show -1 / 2 + ε - -1 / 2 = ε by ring, abs_of_pos hε_pos]
      exact hε_lt_δ
    · intro heq
      have hre := congrArg Complex.re heq
      dsimp only [p, z₀] at hre
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      linarith
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conn hz₀_mem hfreq hr

/-! ### 2. Complex and Real Moment Corollaries -/

/-- Complex `P`-integrability of `ω ↦ (2 * expBrownianFunctional μ B t ω)^r` on `-3 / 2 < r.re`. -/
theorem IsBrownianReal.integrable_cpow_two_mul_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {r : ℂ} (hr : -3 / 2 < r.re) :
    Integrable (fun ω ↦ ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r) P :=
  (dufresne_complex_moment_expBrownianFunctional hB μ ht hr).1

/-- Complex Lebesgue integrability of `y ↦ y * exp(-y² / (2 t)) * dufresneKernel μ r y` on `(0, ∞)`
for `-3 / 2 < r.re` and `0 < t`. -/
theorem IsBrownianReal.integrableOn_dufresneKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {r : ℂ} (hr : -3 / 2 < r.re) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) *
      Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
      dufresneKernel μ r y) (Ioi 0) volume :=
  (dufresne_complex_moment_expBrownianFunctional hB μ ht hr).2.1

/-- Dot-notation projection of Dufresne's complex moment identity on `-3 / 2 < r.re`. -/
theorem IsBrownianReal.dufresne_complex_moment_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {r : ℂ} (hr : -3 / 2 < r.re) :
    (∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r ∂P) =
      (Complex.exp (-((μ : ℂ) ^ 2 * ((t : ℝ) : ℂ)) / 2) /
        ((Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) : ℝ) : ℂ)) *
        ∫ y in Ioi (0 : ℝ),
          (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
            dufresneKernel μ r y :=
  (dufresne_complex_moment_expBrownianFunctional hB μ ht hr).2.2

/-- Real Lebesgue integrability of `y ↦ y * exp(-y² / (2 t)) * realDufresneKernel μ p y` on `(0, ∞)`
for `-3 / 2 < p` and `0 < t`. -/
theorem IsBrownianReal.integrableOn_realDufresneKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp : -3 / 2 < p) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y)
      (Ioi 0) volume := by
  have hpC : -3 / 2 < (p : ℂ).re := by simpa using hp
  have hintC := hB.integrableOn_dufresneKernel μ ht hpC
  have hre : IntegrableOn (fun y : ℝ ↦ Complex.reCLM ((y : ℂ) *
      Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) * dufresneKernel μ (p : ℂ) y))
      (Ioi 0) volume :=
    Complex.reCLM.integrable_comp hintC
  refine hre.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at hy; dsimp only
  have hcast : (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
      dufresneKernel μ (p : ℂ) y =
      ((y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y : ℝ) : ℂ) := by
    rw [← ofReal_realDufresneKernel μ p hy.le]; push_cast; rfl
  rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]

/-- Space-free real Lebesgue integrability of `y ↦ y * exp(-y² / (2 t)) * realDufresneKernel μ p y`
on `(0, ∞)` for `-3 / 2 < p` and `0 < t`, instantiated via `gluedWienerProcess`. -/
theorem integrableOn_realDufresneKernel_of_gt_neg_three_halves
    (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp : -3 / 2 < p) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y)
      (Ioi 0) volume :=
  isBrownianReal_gluedWienerProcess.integrableOn_realDufresneKernel μ ht hp

/-- **Dufresne's Real Moment Formula**: for any standard Brownian motion `IsBrownianReal B P`,
drift `μ : ℝ`, positive horizon `0 < t`, and real exponent `-3 / 2 < p`,
`E[(2 A_t^(μ))^p]` equals Dufresne's real Gaussian-weighted kernel integral. -/
theorem IsBrownianReal.dufresne_real_moment_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp : -3 / 2 < p) :
    ∫ ω, (2 * expBrownianFunctional μ B t ω) ^ p ∂P =
      (Real.exp (-μ ^ 2 * (t : ℝ) / 2) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y := by
  have hpC : -3 / 2 < (p : ℂ).re := by simpa using hp
  have hC := hB.dufresne_complex_moment_eq μ ht hpC
  have hlhs : (∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ (p : ℂ) ∂P) =
      ((∫ ω, (2 * expBrownianFunctional μ B t ω) ^ p ∂P : ℝ) : ℂ) := by
    have hpt (ω : Ω) : ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ (p : ℂ) =
        (((2 * expBrownianFunctional μ B t ω) ^ p : ℝ) : ℂ) :=
      (Complex.ofReal_cpow
        (mul_nonneg zero_le_two (expBrownianFunctional_nonneg μ B t ω)) p).symm
    simp_rw [hpt]; exact integral_ofReal
  have hrhs_int : (∫ y in Ioi (0 : ℝ),
      (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) * dufresneKernel μ (p : ℂ) y) =
      ((∫ y in Ioi (0 : ℝ),
        y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y : ℝ) : ℂ) := by
    have hcongr : EqOn
        (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
          dufresneKernel μ (p : ℂ) y)
        (fun y : ℝ ↦ ((y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) *
          realDufresneKernel μ p y : ℝ) : ℂ)) (Ioi 0) := by
      intro y hy; dsimp only
      rw [← ofReal_realDufresneKernel μ p (mem_Ioi.mp hy).le]; push_cast; rfl
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_ofReal
  have hpref : Complex.exp (-((μ : ℂ) ^ 2 * ((t : ℝ) : ℂ)) / 2) /
      ((Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) : ℝ) : ℂ) =
      ((Real.exp (-μ ^ 2 * (t : ℝ) / 2) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) : ℝ) : ℂ) := by
    push_cast; congr 2; ring
  rw [hlhs, hrhs_int, hpref, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

/-- **Rescaled Dufresne Real Moment Formula for `E[(A_t^(μ))^p]`**: for `IsBrownianReal B P`,
drift `μ : ℝ`, `0 < t`, and `-3 / 2 < p`, multiplying out `2^p` expresses `E[(A_t^(μ))^p]`
directly in terms of `realDufresneKernel μ p`. -/
theorem IsBrownianReal.dufresne_rpow_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp : -3 / 2 < p) :
    ∫ ω, (expBrownianFunctional μ B t ω) ^ p ∂P =
      ((2 : ℝ) ^ (-p) * Real.exp (-μ ^ 2 * (t : ℝ) / 2) /
        Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y := by
  have hm := hB.dufresne_real_moment_expBrownianFunctional μ ht hp
  have hpt : (fun ω ↦ (2 * expBrownianFunctional μ B t ω) ^ p) =
      fun ω ↦ (2 : ℝ) ^ p * (expBrownianFunctional μ B t ω) ^ p :=
    funext fun ω ↦ Real.mul_rpow zero_le_two (expBrownianFunctional_nonneg μ B t ω)
  rw [hpt, integral_const_mul] at hm
  have hcancel : (2 : ℝ) ^ (-p) * (2 : ℝ) ^ p = 1 := by
    rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
  have hmul := congrArg ((2 : ℝ) ^ (-p) * ·) hm
  rw [← mul_assoc, hcancel, one_mul] at hmul
  rw [hmul]; ring

/-- **Zero-drift Dufresne Real Moment Formula for `E[(2 A_t)^p]`** (`μ = 0`, `-3 / 2 < p`,
`0 < t`). -/
theorem IsBrownianReal.dufresne_zero_drift_real_moment_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp : -3 / 2 < p) :
    ∫ ω, (2 * expBrownianFunctional 0 B t ω) ^ p ∂P =
      (1 / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 p y := by
  simpa using hB.dufresne_real_moment_expBrownianFunctional 0 ht hp

/-- **Rescaled Zero-Drift Dufresne Real Moment Formula for `E[A_t^p]`** (`μ = 0`, `-3 / 2 < p`,
`0 < t`). -/
theorem IsBrownianReal.dufresne_zero_drift_rpow_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp : -3 / 2 < p) :
    ∫ ω, (expBrownianFunctional 0 B t ω) ^ p ∂P =
      ((2 : ℝ) ^ (-p) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 p y := by
  simpa using hB.dufresne_rpow_expBrownianFunctional 0 ht hp

/-- Concrete realization of Dufresne's real moment formula on the canonical Wiener gluing space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`. -/
theorem dufresne_real_moment_gluedWienerProcess
    (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp : -3 / 2 < p) :
    ∫ ω, (2 * expBrownianFunctional μ gluedWienerProcess t ω) ^ p ∂stdWienerInfinitePi =
      (Real.exp (-μ ^ 2 * (t : ℝ) / 2) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ p y :=
  isBrownianReal_gluedWienerProcess.dufresne_real_moment_expBrownianFunctional μ ht hp

end ProbabilityTheory
